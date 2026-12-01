module

public import TauCeti.Probability.HiddenMarkovModel.Posterior
import all TauCeti.Probability.HiddenMarkovModel.Posterior
import all TauCeti.Probability.HiddenMarkovModel.Trajectory

/-! # Prediction conditional on a past observation record -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.HMM
variable {S Y : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace Y] (M : HMM S Y)

/-- The state coordinate at a given time. -/
abbrev hiddenAt (n : ℕ) (p : ℕ → S × Y) := (p n).1
/-- The observed prefix through the given time. -/
abbrev observationsThrough (n : ℕ) (p : ℕ → S × Y) (i : Fin (n + 1)) := (p i.val).2

private theorem next_mass (t k : ℕ) (r : S) {B : Set (Fin (t + 1) → Y)} (hB : MeasurableSet B) :
    M.jointLaw (observationsThrough t ⁻¹' B ∩ hiddenAt (t + k + 1) ⁻¹' {r}) =
      ∑' s, M.trans s r * M.jointLaw (observationsThrough t ⁻¹' B ∩ hiddenAt (t + k) ⁻¹' {s}) := by
  let n := t + k
  let A := (fun (z : Fin (n + 1) → S × Y) (i : Fin (t + 1)) ↦
    (z ⟨i.val, by dsimp [n]; omega⟩).2) ⁻¹' B
  have hA : MeasurableSet A := hB.preimage (by fun_prop)
  have hC := (measurableSet_singleton r).prod (MeasurableSet.univ : MeasurableSet (univ : Set Y))
  let C := ({r} : Set S) ×ˢ (univ : Set Y)
  have he : observationsThrough (S := S) t ⁻¹' B ∩ hiddenAt (t+k+1) ⁻¹' {r} =
      (fun p ↦ ((fun i : Fin (n+1) ↦ p i.val), p (n+1))) ⁻¹' (A ×ˢ C) := by
    ext p
    simp [A, C, hiddenAt, n]
  rw [he, ← Measure.map_apply (by fun_prop) (hA.prod hC), jointLaw,
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
    Measure.compProd_apply_prod hA hC]
  change (∫⁻ z in A, M.pairKernel (z (Fin.last n)) C
    ∂(M.jointLaw.map (fun p (i : Fin (n+1)) ↦ p i.val))) = _
  have hk : Measurable fun z : Fin (n+1) → S × Y ↦ M.pairKernel (z (Fin.last n)) C :=
    (M.pairKernel.measurable_coe (show MeasurableSet C from hC)).comp (measurable_pi_apply _)
  rw [setLIntegral_map (f := fun z ↦ M.pairKernel (z (Fin.last n)) C) hA hk
    (by fun_prop)]
  simp only [C, pairKernel_rectangle _ _ _ MeasurableSet.univ, measure_univ, mul_one]
  let μ := M.jointLaw.restrict (observationsThrough t ⁻¹' B)
  have hm : Measurable (hiddenAt (S := S) (Y := Y) n) := measurable_fst.comp (measurable_pi_apply _)
  change (∫⁻ p, M.trans (hiddenAt n p) r ∂μ) = _
  rw [← lintegral_map (measurable_of_countable (fun s ↦ M.trans s r)) hm, lintegral_countable']
  apply tsum_congr
  intro s
  rw [Measure.map_apply hm (measurableSet_singleton _), Measure.restrict_apply
    ((measurableSet_singleton _).preimage hm), inter_comm]
  rfl

/-- Conditional state probabilities propagate by the transition row while the observation
record being conditioned on stays fixed. -/
theorem condDistrib_state_predict_step [Nonempty S] (t k : ℕ) (r : S) :
    ∀ᵐ w ∂(M.jointLaw.map (observationsThrough t)),
      condDistrib (hiddenAt (t + k + 1)) (observationsThrough t) M.jointLaw w {r} =
        ∑' s, M.trans s r *
          condDistrib (hiddenAt (t+k)) (observationsThrough t) M.jointLaw w {s} := by
  have hO : Measurable (observationsThrough (S := S) (Y := Y) t) := by
    unfold observationsThrough
    fun_prop
  have hX (n : ℕ) : Measurable (hiddenAt (S := S) (Y := Y) n) :=
    measurable_fst.comp (measurable_pi_apply n)
  have hc (n : ℕ) (s : S) :=
    (condDistrib (hiddenAt n) (observationsThrough t) M.jointLaw).measurable_coe
    (measurableSet_singleton s)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hc _ r)
    (Measurable.tsum fun s ↦ measurable_const.mul (hc _ s)) fun B hB _ ↦ ?_
  rw [setLIntegral_map hB (hc _ r) hO,
    setLIntegral_preimage_condDistrib hO (hX _).aemeasurable (measurableSet_singleton _) hB,
    M.next_mass t k r hB, lintegral_tsum (f := fun s w ↦ M.trans s r *
      condDistrib (hiddenAt (t+k)) (observationsThrough t) M.jointLaw w {s})
        (fun s ↦ (measurable_const.mul (hc (t+k) s)).aemeasurable)]
  apply tsum_congr
  intro s
  rw [lintegral_const_mul _ (hc _ s), setLIntegral_map hB (hc _ s) hO,
    setLIntegral_preimage_condDistrib hO (hX _).aemeasurable (measurableSet_singleton _) hB]

/-- Conditional prediction at any future time propagates the filter by the k-step kernel. -/
theorem condDistrib_state_eq_predict [Nonempty S] [SigmaFinite M.ref] (t k : ℕ) (r : S) :
    ∀ᵐ w ∂(M.jointLaw.map (observationsThrough t)),
      condDistrib (hiddenAt (t+k)) (observationsThrough t) M.jointLaw w {r} =
        ∑' s, M.filter (fun j ↦ w (Fin.clamp j t)) t s * (M.transKernel ^ k) s {r} := by
  classical
  induction k generalizing r with
  | zero =>
    filter_upwards [M.condDistrib_state_eq_filter t r] with w hw
    rw [show M.transKernel ^ 0 = Kernel.id by rfl, tsum_eq_single r]
    · simpa [Kernel.id_apply] using hw
    · intro s hs
      simp [Kernel.id_apply, hs]
  | succ k ih =>
    filter_upwards [M.condDistrib_state_predict_step t k r, ae_all_iff.mpr ih] with w hw hall
    rw [← Nat.add_assoc, hw]
    have hrow (s : S) : (M.transKernel ^ (k + 1)) s {r} =
        ∑' u, M.trans u r * (M.transKernel ^ k) s {u} := by
      rw [Nat.add_comm k 1, Kernel.pow_add, pow_one,
        Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
        lintegral_countable']
      simp [transKernel]
    simp only [hall, hrow, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    apply tsum_congr
    intro s
    apply tsum_congr
    intro u
    ac_rfl

end TauCeti.HMM
