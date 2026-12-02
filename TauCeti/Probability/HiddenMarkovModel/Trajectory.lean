/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.RecordLaw
import all TauCeti.Probability.HiddenMarkovModel.RecordLaw
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

/-!
# The pair trajectory of a hidden Markov model

A transition draws the next hidden state from the old state and then emits from the new state.
The Ionescu–Tulcea construction yields the probability law of the resulting infinite sequence.
Hidden states are countable with measurable singletons. Observations have any measurable space.

## Main statements

* `HMM.jointLaw_map_prefix` identifies the separate hidden and observation records of each finite
  prefix with the finite probability law obtained by first sampling the state record and then
  its independent emissions. This equality of measures holds for all measurable events.
* `HMM.jointLaw_prefix_apply` integrates the joint density over an observation event when the
  hidden record is fixed.
* `HMM.jointLaw_map_obs` gives the observation prefix density relative to the product reference.

## References

* R. van Handel, *Hidden Markov Models*, lecture notes (2008), Definition 1.6 and Lemma 1.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.HMM
variable {S Y : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace Y] (M : HMM S Y)

/-- The probability kernel of emissions conditional on a hidden state. -/
def emitKernel : Kernel S Y :=
  Kernel.ofFunOfCountable fun s ↦ M.ref.withDensity (fun y ↦ (M.dens s y : ℝ≥0∞))

instance : IsMarkovKernel M.emitKernel :=
  ⟨fun s ↦ ⟨by
    change M.ref.withDensity _ univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, M.lintegral_dens]⟩⟩

/-- The Markov transition kernel of the hidden states. -/
def transKernel : Kernel S S := Kernel.ofPMF M.trans

instance : IsMarkovKernel M.transKernel := by unfold transKernel; infer_instance

/-- Given the old pair, sample the next state and then emit from that new state. -/
def pairKernel : Kernel (S × Y) (S × Y) :=
  (M.transKernel.comap Prod.fst measurable_fst) ⊗ₖ
    (M.emitKernel.comap Prod.snd measurable_snd)

instance : IsMarkovKernel M.pairKernel := by unfold pairKernel; infer_instance

/-- The Ionescu–Tulcea law of the infinite hidden-state and observation pair process. -/
def jointLaw : Measure (ℕ → S × Y) :=
  TauCeti.Probability.markovChainLaw (M.init.toMeasure ⊗ₘ M.emitKernel) M.pairKernel

instance : IsProbabilityMeasure M.jointLaw := by unfold jointLaw; infer_instance

/-- The next-state singleton and observation event have the transition probability times
the emission probability in the new state. -/
theorem pairKernel_rectangle (z : S × Y) (s : S) {B : Set Y} (hB : MeasurableSet B) :
    M.pairKernel z ({s} ×ˢ B) = M.trans z.1 s * M.emitKernel s B := by
  rw [pairKernel, Kernel.compProd_apply_prod (measurableSet_singleton _) hB, lintegral_singleton]
  simp [transKernel, Kernel.comap_apply, mul_comm]

/-- Under the initial pair law a state singleton is weighted by its own emission law. -/
theorem initial_rectangle (s : S) {B : Set Y} (hB : MeasurableSet B) :
    (M.init.toMeasure ⊗ₘ M.emitKernel) ({s} ×ˢ B) = M.init s * M.emitKernel s B := by
  rw [Measure.compProd_apply_prod (measurableSet_singleton _) hB, lintegral_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact mul_comm _ _

private def box {n : ℕ} (x : Fin (n + 1) → S) (B : Fin (n + 1) → Set Y) :
    Set (Fin (n + 1) → S × Y) := univ.pi fun i ↦ {x i} ×ˢ B i

omit [Countable S] in
private theorem measurable_box {n : ℕ} (x : Fin (n + 1) → S) {B : Fin (n + 1) → Set Y}
    (hB : ∀ i, MeasurableSet (B i)) : MeasurableSet (box x B) :=
  MeasurableSet.univ_pi fun i ↦ (measurableSet_singleton _).prod (hB i)

private theorem prefix_box_zero (x : Fin 1 → S) (B : Fin 1 → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    (M.jointLaw.map (fun p (i : Fin 1) ↦ p i.val)) (box x B) =
      M.stateRecordMass x * ∏ i, M.emitKernel (x i) (B i) := by
  have he : (fun (p : ℕ → S × Y) (i : Fin 1) ↦ p i.val) =
      (fun z (_ : Fin 1) ↦ z) ∘ (fun p ↦ p 0) := by funext p i; simp
  have hpre : (fun z (_ : Fin 1) ↦ z) ⁻¹' box x B = {x 0} ×ˢ B 0 := by
    ext z
    simp [box]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), jointLaw,
    TauCeti.Probability.markovChainLaw_map_eval_zero,
    Measure.map_apply (by fun_prop) (measurable_box x hB), hpre, initial_rectangle M _ (hB _)]
  simp [stateRecordMass]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace Y] in
private theorem box_preimage {n : ℕ} (x : Fin (n + 2) → S) (B : Fin (n + 2) → Set Y) :
    (fun (p : ℕ → S × Y) (i : Fin (n + 2)) ↦ p i.val) ⁻¹' box x B =
      (fun p ↦ ((fun i : Fin (n + 1) ↦ p i.val), p (n + 1))) ⁻¹'
        (box (Fin.init x) (Fin.init B) ×ˢ ({x (Fin.last (n + 1))} ×ˢ B (Fin.last (n + 1)))) := by
  ext p
  simp only [Set.mem_preimage, box, Set.mem_univ_pi, Set.mem_prod, Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last (n + 1))⟩,
    fun h i ↦ Fin.lastCases h.2 (fun j ↦ h.1 j) i⟩

private theorem prefix_box_step {n : ℕ} (x : Fin (n + 2) → S) (B : Fin (n + 2) → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    (M.jointLaw.map (fun p (i : Fin (n + 2)) ↦ p i.val)) (box x B) =
      (M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ p i.val)) (box (Fin.init x) (Fin.init B)) *
        (M.trans (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) *
          M.emitKernel (x (Fin.last (n + 1))) (B (Fin.last (n + 1)))) := by
  let j := Fin.last (n + 1)
  let A := box (Fin.init x) (Fin.init B)
  have hA : MeasurableSet A := measurable_box _ fun i ↦ hB i.castSucc
  have hD := (measurableSet_singleton (x j)).prod (hB j)
  rw [Measure.map_apply (by fun_prop) (measurable_box x hB), box_preimage,
    ← Measure.map_apply (by fun_prop) (hA.prod hD), jointLaw,
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
    Measure.compProd_apply_prod hA hD]
  have hrow (z : Fin (n + 1) → S × Y) (hz : z ∈ A) :
      (M.pairKernel.comap (fun w : Fin (n + 1) → S × Y ↦ w (Fin.last n))
        (measurable_pi_apply _)) z ({x j} ×ˢ B j) =
        M.trans (x (Fin.last n).castSucc) (x j) * M.emitKernel (x j) (B j) := by
    have hzlast := (Set.mem_univ_pi.mp hz (Fin.last n)).1
    rw [Kernel.comap_apply, pairKernel_rectangle _ _ _ (hB j), (show _ = _ from hzlast)]
    rfl
  rw [setLIntegral_congr_fun hA hrow, setLIntegral_const, mul_comm]

private theorem prefix_box (n : ℕ) (x : Fin (n + 1) → S) (B : Fin (n + 1) → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    (M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ p i.val)) (box x B) =
      M.stateRecordMass x * ∏ i, M.emitKernel (x i) (B i) := by
  induction n with
  | zero => exact prefix_box_zero M x B hB
  | succ n ih =>
    rw [prefix_box_step M x B hB, ih (Fin.init x) (Fin.init B) (fun i ↦ hB i.castSucc)]
    simp only [stateRecordMass, Fin.prod_univ_castSucc, Fin.init, Fin.castSucc_zero,
      Fin.succ_last, Fin.succ_castSucc]
    ac_rfl

private theorem finiteRecord_box (n : ℕ) (x : Fin (n + 1) → S) (B : Fin (n + 1) → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    M.finiteRecordLaw n ({x} ×ˢ univ.pi B) =
      M.stateRecordMass x * ∏ i, M.emitKernel (x i) (B i) := by
  let W := univ.pi B
  have hW : MeasurableSet W := MeasurableSet.univ_pi hB
  have hE := (measurableSet_singleton x).prod hW
  rw [finiteRecordLaw, Measure.sum_apply _ hE, tsum_eq_single x]
  · rw [Measure.map_apply (by fun_prop) hE, Set.mk_preimage_prod_right (Set.mem_singleton x)]
    change (M.stateRecordMass x • Measure.pi (fun i ↦ M.emitKernel (x i))) (univ.pi B) = _
    rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  · intro y hy
    rw [Measure.map_apply (by fun_prop) hE,
      Set.mk_preimage_prod_right_eq_empty (Set.notMem_singleton_iff.mpr hy), measure_empty]

/-- Joint finite state and observation records extracted from a pair trajectory. -/
def records (n : ℕ) (p : ℕ → S × Y) : (Fin (n + 1) → S) × (Fin (n + 1) → Y) :=
  (fun i ↦ (p i.val).1, fun i ↦ (p i.val).2)

omit [Countable S] [MeasurableSingletonClass S] in
private theorem measurable_records (n : ℕ) : Measurable (records (S := S) (Y := Y) n) := by
  unfold records
  fun_prop

private theorem mapped_box (n : ℕ) (x : Fin (n + 1) → S) (B : Fin (n + 1) → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    (M.jointLaw.map (records n)) ({x} ×ˢ univ.pi B) = M.finiteRecordLaw n ({x} ×ˢ univ.pi B) := by
  rw [finiteRecord_box M n x B hB, ← prefix_box M n x B hB,
    Measure.map_apply (measurable_records n) ((measurableSet_singleton _).prod
      (MeasurableSet.univ_pi hB)), Measure.map_apply (by fun_prop) (measurable_box x hB)]
  congr 1
  ext p
  simp [records, box, funext_iff, forall_and]

/-- The prefix of the infinite pair process is exactly the independently constructed finite law. -/
theorem jointLaw_map_prefix (n : ℕ) : M.jointLaw.map (records n) = M.finiteRecordLaw n := by
  apply Measure.ext_prod_pi
  intro A hA B hB
  let W := univ.pi B
  let fiber (μ : Measure ((Fin (n + 1) → S) × (Fin (n + 1) → Y))) :=
    (μ.restrict (Prod.snd ⁻¹' W)).map Prod.fst
  have he (μ : Measure ((Fin (n + 1) → S) × (Fin (n + 1) → Y))) (D : Set (Fin (n + 1) → S))
      (hD : MeasurableSet D) : fiber μ D = μ (D ×ˢ W) := by
    dsimp only [fiber]
    rw [Measure.map_apply measurable_fst hD, Measure.restrict_apply (hD.preimage measurable_fst)]
    rfl
  have hf : fiber (M.jointLaw.map (records n)) = fiber (M.finiteRecordLaw n) :=
    Measure.ext_of_singleton fun x ↦ by
      rw [he _ _ (measurableSet_singleton _), he _ _ (measurableSet_singleton _)]
      exact mapped_box M n x B hB
  exact (he _ _ hA).symm.trans ((congrArg (fun μ ↦ μ A) hf).trans (he _ _ hA))

/-- The state-and-observation cylinder of an infinite HMM has the finite joint density. -/
theorem jointLaw_prefix_apply [SigmaFinite M.ref] {n : ℕ} (x : Fin (n + 1) → S)
    {B : Set (Fin (n + 1) → Y)} (hB : MeasurableSet B) :
    M.jointLaw (records n ⁻¹' ({x} ×ˢ B)) = ∫⁻ w in B,
      M.jointDensity (fun t ↦ x (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ M.ref) := by
  rw [← Measure.map_apply (measurable_records n) ((measurableSet_singleton x).prod hB),
    jointLaw_map_prefix, finiteRecordLaw_singleton_prod M x hB]

/-- The observation prefix of the infinite process has the forward likelihood as its density. -/
theorem jointLaw_map_obs [SigmaFinite M.ref] (n : ℕ) :
    M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).2) =
      (Measure.pi fun _ : Fin (n + 1) ↦ M.ref).withDensity
        (fun w ↦ M.likelihood (fun t ↦ w (Fin.clamp t n)) n) := by
  change M.jointLaw.map (Prod.snd ∘ records n) = _
  rw [← Measure.map_map measurable_snd (measurable_records n), jointLaw_map_prefix,
    finiteRecordLaw_map_snd]

end TauCeti.HMM
