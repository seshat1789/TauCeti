module

import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

public import TauCeti.Probability.HiddenMarkovModel.Posterior
public import Mathlib.Probability.Kernel.CondDistrib
import all TauCeti.Probability.HiddenMarkovModel.Trajectory
import all TauCeti.Probability.HiddenMarkovModel.Forward
import all TauCeti.Probability.HiddenMarkovModel.Filter

/-! # Smoothing via the conditional distribution of hidden record statistics -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.HMM
variable {S Y : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace Y] (M : HMM S Y)

private abbrev observed (n : ℕ) (p : ℕ → S × Y) (i : Fin (n + 1)) := (p i.val).2

variable {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]

/-- Joint density of a record and a prescribed value of a hidden-record statistic. -/
def statisticWeight (n : ℕ) (g : (Fin (n + 1) → S) → H) (h : H) (w : Fin (n + 1) → Y) :
    ℝ≥0∞ :=
  ∑' x : {x : Fin (n + 1) → S // g x = h},
    M.jointDensity (fun t ↦ x.val (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n

omit [Nonempty H] in
private theorem statistic_mass [SigmaFinite M.ref] (n : ℕ) (g : (Fin (n + 1) → S) → H) (h : H)
    {B : Set (Fin (n + 1) → Y)} (hB : MeasurableSet B) :
    M.jointLaw (observed n ⁻¹' B ∩ (fun p ↦ g ((records n p).1)) ⁻¹' {h}) =
      ∫⁻ w in B, M.statisticWeight n g h w
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ M.ref) := by
  classical
  let A := {x : Fin (n + 1) → S | g x = h}
  have hA : MeasurableSet A := (measurableSet_singleton h).preimage (measurable_of_countable g)
  have he : observed (S := S) n ⁻¹' B ∩ (fun p ↦ g ((records n p).1)) ⁻¹' {h} =
      records n ⁻¹' (A ×ˢ B) := by
    ext p
    exact and_comm
  rw [he, ← Measure.map_apply (by unfold records; fun_prop) (hA.prod hB), jointLaw_map_prefix,
    finiteRecordLaw_apply _ _ (hA.prod hB)]
  unfold statisticWeight
  rw [lintegral_tsum (fun x ↦ (M.measurable_jointDensity_clamp _ n).aemeasurable)]
  let F (x : Fin (n + 1) → S) := ∫⁻ w in B,
    M.jointDensity (fun t ↦ x (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ M.ref)
  refine Eq.trans ?_ (tsum_subtype A F).symm
  apply tsum_congr
  intro x
  by_cases hx : x ∈ A
  · rw [Set.mk_preimage_prod_right hx, Set.indicator_of_mem hx]
  · rw [Set.mk_preimage_prod_right_eq_empty hx, Set.indicator_of_notMem hx]
    simp

/-- Under the observation-prefix marginal, the conditional probability of a
hidden-record statistic equals its normalized sum of joint path densities. -/
theorem condDistrib_statistic_eq_weight [SigmaFinite M.ref] (n : ℕ)
    (g : (Fin (n + 1) → S) → H) (h : H) :
    ∀ᵐ w ∂(M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).2)),
      condDistrib (fun p : ℕ → S × Y ↦ g ((records n p).1)) (fun p (i : Fin (n + 1)) ↦ (p i.val).2)
        M.jointLaw w {h} =
      M.statisticWeight n g h w / M.likelihood (fun t ↦ w (Fin.clamp t n)) n := by
  let O := observed (S := S) (Y := Y) n
  let T := fun (p : ℕ → S × Y) ↦ g ((records n p).1)
  let L (w : Fin (n + 1) → Y) := M.likelihood (fun t ↦ w (Fin.clamp t n)) n
  let F (w : Fin (n + 1) → Y) := M.statisticWeight n g h w
  let μ := Measure.pi fun _ : Fin (n + 1) ↦ M.ref
  have hO : Measurable O := by unfold O observed; fun_prop
  have hT : Measurable T :=
    (measurable_of_countable g).comp (measurable_fst.comp (measurable_records n))
  have hL : Measurable L := M.measurable_likelihood_record n
  have hF : Measurable F := Measurable.tsum fun _ ↦ M.measurable_jointDensity_clamp _ n
  have hmap : M.jointLaw.map O = μ.withDensity L := M.jointLaw_map_obs n
  have hnorm : ∫⁻ w, L w ∂μ = 1 := by
    have hu := congrArg (fun ν : Measure (Fin (n + 1) → Y) ↦ ν univ) hmap
    rw [Measure.map_apply hO MeasurableSet.univ, Set.preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact hu.symm
  have hfinite := ae_lt_top hL (show ∫⁻ w, L w ∂μ ≠ ∞ by rw [hnorm]; simp)
  change (fun w ↦ condDistrib T O M.jointLaw w {h}) =ᵐ[M.jointLaw.map O] fun w ↦ F w / L w
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Kernel.measurable_coe _ (measurableSet_singleton _)) (hF.div hL) fun B hB _ ↦ ?_
  rw [setLIntegral_map hB (Kernel.measurable_coe _ (measurableSet_singleton _)) hO,
    setLIntegral_preimage_condDistrib hO hT.aemeasurable (measurableSet_singleton _) hB,
    M.statistic_mass n g h hB, hmap, setLIntegral_withDensity_eq_setLIntegral_mul μ hL
      (show Measurable (fun w ↦ F w / L w) from hF.div hL) hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hfinite] with w hw
  change F w = L w * (F w / L w)
  by_cases hz : L w = 0
  · have hf := tsum_eq_zero_iff.mp
      ((M.likelihood_eq_tsum_jointDensity (fun t ↦ w (Fin.clamp t n)) n).symm.trans hz)
    have hF0 : F w = 0 := tsum_eq_zero_iff.mpr fun x ↦ hf x.val
    simp [hz, hF0]
  · rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hz hw.ne, mul_one]

/-- The actual two-slice posterior sums the joint densities of exactly the compatible hidden
records and divides by the likelihood of all observations through the horizon. -/
theorem condDistrib_pair_eq_path_sum [Nonempty S] [SigmaFinite M.ref] (n : ℕ) (i : Fin n)
    (a b : S) :
    ∀ᵐ w ∂(M.jointLaw.map (fun p (j : Fin (n + 1)) ↦ (p j.val).2)),
      condDistrib (fun p : ℕ → S × Y ↦ ((p i.val).1, (p (i.val + 1)).1))
        (fun p (j : Fin (n + 1)) ↦ (p j.val).2) M.jointLaw w {(a,b)} =
        M.statisticWeight n (fun x ↦ (x i.castSucc, x i.succ)) (a,b) w /
          M.likelihood (fun t ↦ w (Fin.clamp t n)) n :=
  M.condDistrib_statistic_eq_weight n (fun x ↦ (x i.castSucc, x i.succ)) (a,b)

/-- The density of the next k observed symbols, starting in state s at time t. -/
def backward (y : ℕ → Y) : ℕ → ℕ → S → ℝ≥0∞
  | _, 0, _ => 1
  | t, k + 1, s => ∑' r, M.trans s r * (M.dens r (y (t + 1)) : ℝ≥0∞) * backward y (t + 1) k r

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
/-- Joining forward and backward weights at any cut recovers the full likelihood. -/
theorem tsum_forward_mul_backward (y : ℕ → Y) (k t : ℕ) :
    (∑' s, M.forward y t s * M.backward y t k s) = M.likelihood y (t + k) := by
  induction k generalizing t with
  | zero => simp [backward, likelihood_eq_tsum_forward]
  | succ k ih =>
    rw [show t + (k + 1) = t + 1 + k by omega, ← ih (t + 1)]
    simp only [backward, forward_succ, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    apply tsum_congr
    intro r
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro s
    ac_rfl

private def propagate (y : ℕ → Y) (t : ℕ) (F : S → ℝ≥0∞) (s : S) : ℝ≥0∞ :=
  ∑' r, M.trans s r * (M.dens r (y (t + 1)) : ℝ≥0∞) * F r

private def tailWeight (y : ℕ → Y) (t : ℕ) : ℕ → (S → ℝ≥0∞) → S → ℝ≥0∞
  | 0, F => F
  | k + 1, F => tailWeight y t k (M.propagate y (t + k) F)

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private theorem tailWeight_cons (y : ℕ → Y) (t k : ℕ) (F : S → ℝ≥0∞) :
    M.tailWeight y t (k + 1) F = M.propagate y t (M.tailWeight y (t + 1) k F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [tailWeight, ih, tailWeight]
    congr 3
    omega

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private theorem tailWeight_one (y : ℕ → Y) (t k : ℕ) :
    M.tailWeight y t k (fun _ ↦ 1) = M.backward y t k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [tailWeight_cons, ih]; rfl

private def prefixWeight (y : ℕ → Y) (n : ℕ) (i j : Fin (n + 1)) (a b : S)
    (F : S → ℝ≥0∞) := ∑' x : Fin (n + 1) → S,
  ({x : Fin (n + 1) → S | x i = a ∧ x j = b}).indicator
    (fun z ↦ recordWeight M y z * F (z (Fin.last n))) x

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private theorem prefixWeight_succ (y : ℕ → Y) (n : ℕ) (i j : Fin (n + 1)) (a b : S)
    (F : S → ℝ≥0∞) :
    M.prefixWeight y (n + 1) i.castSucc j.castSucc a b F =
      M.prefixWeight y n i j a b (M.propagate y n F) := by
  classical
  unfold prefixWeight
  rw [ENNReal.tsum_fin_succ_snoc, tsum_comm]
  apply tsum_congr
  intro x
  by_cases h : x i = a ∧ x j = b
  · simp [Set.indicator, Fin.snoc_castSucc, h, recordWeight_snoc, propagate,
      ← ENNReal.tsum_mul_left, mul_assoc]
  · simp [Set.indicator, Fin.snoc_castSucc, h]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private theorem prefixWeight_last (y : ℕ → Y) (t : ℕ) (a b : S) (F : S → ℝ≥0∞) :
    M.prefixWeight y (t + 1) (Fin.last t).castSucc (Fin.last (t + 1)) a b F =
      M.forward y t a * M.trans a b * M.dens b (y (t + 1)) * F b := by
  classical
  unfold prefixWeight
  rw [ENNReal.tsum_fin_succ_snoc, tsum_eq_single b]
  · simp only [Set.indicator, Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, and_true,
      recordWeight_snoc]
    rw [M.forward_eq_tsum_jointDensity, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_right]
    refine Eq.trans ?_ (tsum_subtype {x : Fin (t + 1) → S | x (Fin.last t) = a}
      (fun x ↦ recordWeight M y x * M.trans a b * M.dens b (y (t + 1)) * F b)).symm
    apply tsum_congr
    intro x
    by_cases h : x (Fin.last t) = a <;> simp [Set.indicator, h]
  · intro r hr
    simp [Set.indicator, hr]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private theorem prefixWeight_cut (y : ℕ → Y) (t k : ℕ) (a b : S) (F : S → ℝ≥0∞) :
    M.prefixWeight y (t + 1 + k) ⟨t, by omega⟩ ⟨t + 1, by omega⟩ a b F =
      M.forward y t a * M.trans a b * M.dens b (y (t + 1)) * M.tailWeight y (t + 1) k F b := by
  induction k generalizing F with
  | zero => exact M.prefixWeight_last y t a b F
  | succ k ih =>
    exact (M.prefixWeight_succ y (t + 1 + k) ⟨t, by omega⟩ ⟨t + 1, by omega⟩ a b F).trans
      (ih (M.propagate y (t + 1 + k) F))

/-- The probability weight of two adjacent hidden states given the full observation record.
The final k observations enter only through the backward weight from the second state. -/
def smoothPair (y : ℕ → Y) (t k : ℕ) (a b : S) : ℝ≥0∞ :=
  M.forward y t a * M.trans a b * M.dens b (y (t + 1)) * M.backward y (t + 1) k b /
    M.likelihood y (t + 1 + k)

/-- Two-slice forward-backward smoothing is the actual conditional probability under
the infinite pair trajectory. The horizon is t + 1 + k. -/
theorem condDistrib_pair_eq_smoothPair [Nonempty S] [SigmaFinite M.ref] (t k : ℕ) (a b : S) :
    let n := t + 1 + k
    ∀ᵐ w ∂(M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).2)),
      condDistrib (fun p : ℕ → S × Y ↦ ((p t).1, (p (t + 1)).1))
        (fun p (i : Fin (n + 1)) ↦ (p i.val).2) M.jointLaw w {(a,b)} =
        M.smoothPair (fun j ↦ w (Fin.clamp j n)) t k a b := by
  classical
  intro n
  let i : Fin n := ⟨t, by dsimp [n]; omega⟩
  filter_upwards [M.condDistrib_pair_eq_path_sum n i a b] with w hw
  rw [hw]
  unfold smoothPair
  congr 1
  let y := fun j ↦ w (Fin.clamp j n)
  have hc := M.prefixWeight_cut y t k a b (fun _ ↦ 1)
  rw [M.tailWeight_one] at hc
  refine Eq.trans ?_ hc
  unfold statisticWeight prefixWeight
  refine (tsum_subtype {x : Fin (n + 1) → S | (x i.castSucc, x i.succ) = (a,b)}
    (recordWeight M y)).trans ?_
  apply tsum_congr
  intro x
  simp [Set.indicator, recordWeight, Prod.mk.injEq, y, i, n]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private theorem prefixWeight_single_cut (y : ℕ → Y) (t k : ℕ) (a : S) (F : S → ℝ≥0∞) :
    M.prefixWeight y (t+k) ⟨t, by omega⟩ ⟨t, by omega⟩ a a F =
      M.forward y t a * M.tailWeight y t k F a := by
  classical
  induction k generalizing F with
  | zero =>
    change M.prefixWeight y t (Fin.last t) (Fin.last t) a a F = M.forward y t a * F a
    rw [M.forward_eq_tsum_jointDensity, ← ENNReal.tsum_mul_right]
    refine Eq.trans ?_ (tsum_subtype {x : Fin (t + 1) → S | x (Fin.last t) = a}
      (fun x ↦ recordWeight M y x * F a)).symm
    apply tsum_congr
    intro x
    by_cases h : x (Fin.last t) = a <;> simp [Set.indicator, h]
  | succ k ih =>
    exact (M.prefixWeight_succ y (t+k) ⟨t, by omega⟩ ⟨t, by omega⟩ a a F).trans
      (ih (M.propagate y (t+k) F))

/-- The state probability weight given observations through time t+k. -/
def smooth (y : ℕ → Y) (t k : ℕ) (a : S) : ℝ≥0∞ :=
  M.forward y t a * M.backward y t k a / M.likelihood y (t+k)

/-- The normalized forward-backward weight gives the conditional probability of an earlier
state under the infinite pair law. -/
theorem condDistrib_state_eq_smooth [Nonempty S] [SigmaFinite M.ref] (t k : ℕ) (a : S) :
    let n := t + k
    ∀ᵐ w ∂(M.jointLaw.map (fun p (i : Fin (n+1)) ↦ (p i.val).2)),
      condDistrib (fun p : ℕ → S × Y ↦ (p t).1)
        (fun p (i : Fin (n+1)) ↦ (p i.val).2) M.jointLaw w {a} =
        M.smooth (fun j ↦ w (Fin.clamp j n)) t k a := by
  classical
  intro n
  let i : Fin (n+1) := ⟨t, by dsimp [n]; omega⟩
  filter_upwards [M.condDistrib_statistic_eq_weight n (fun x ↦ x i) a] with w hw
  refine hw.trans ?_
  unfold smooth
  congr 1
  let y := fun j ↦ w (Fin.clamp j n)
  have hc := M.prefixWeight_single_cut y t k a (fun _ ↦ 1)
  rw [M.tailWeight_one] at hc
  refine Eq.trans ?_ hc
  unfold statisticWeight prefixWeight
  refine (tsum_subtype {x : Fin (n+1) → S | x i = a} (recordWeight M y)).trans ?_
  apply tsum_congr
  intro x
  simp [Set.indicator, recordWeight, y, i, n]

end TauCeti.HMM
