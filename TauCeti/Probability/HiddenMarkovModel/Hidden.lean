module

public import TauCeti.Probability.HiddenMarkovModel.Trajectory
public import Mathlib.Probability.Kernel.CondDistrib
import all TauCeti.Probability.HiddenMarkovModel.Trajectory

/-! # Hidden trajectories and conditionally independent emissions -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.HMM
variable {S Y : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace Y] (M : HMM S Y)

/-- Integrating out all emissions leaves the initial mass times the transition masses. -/
theorem jointLaw_state_atom {n : ℕ} (x : Fin (n + 1) → S) :
    M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).1) {x} = M.stateRecordMass x := by
  change M.jointLaw.map (Prod.fst ∘ records n) {x} = _
  rw [← Measure.map_map measurable_fst (measurable_records n), jointLaw_map_prefix,
    Measure.map_apply measurable_fst (measurableSet_singleton _)]
  rw [show (Prod.fst ⁻¹' {x} : Set (_ × (Fin (n + 1) → Y))) = {x} ×ˢ univ by ext; simp]
  simpa using finiteRecord_box M n x (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)

/-- The hidden sequence has the Markov path law with the HMM initial and transition weights. -/
theorem jointLaw_map_states :
    M.jointLaw.map (fun p n ↦ (p n).1) =
      TauCeti.Probability.markovChainLaw M.init.toMeasure M.transKernel := by
  apply HasLaw.map_eq
  apply (TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _
    (X := fun n (p : ℕ → S × Y) ↦ (p n).1)
    (fun i ↦ (measurable_fst.comp (measurable_pi_apply i)).aemeasurable)).2
  intro n x
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simpa [TauCeti.Probability.prefixLaw, stateRecordMass,
    transKernel] using M.jointLaw_state_atom x

/-- The state at time n has the n-step transition law applied to the initial distribution. -/
theorem jointLaw_map_state (n : ℕ) :
    M.jointLaw.map (fun p ↦ (p n).1) = (M.transKernel ^ n) ∘ₘ M.init.toMeasure := by
  rw [← Measure.markovChainLaw_map_eval, ← M.jointLaw_map_states,
    Measure.map_map (measurable_pi_apply n) (by fun_prop)]
  rfl

/-- Given a finite state record, draw its observations independently from the emission rows. -/
def recordEmissionKernel (n : ℕ) : Kernel (Fin (n + 1) → S) (Fin (n + 1) → Y) :=
  Kernel.ofFunOfCountable fun x ↦ Measure.pi fun i ↦ M.emitKernel (x i)

instance (n : ℕ) : IsMarkovKernel (M.recordEmissionKernel n) where
  isProbabilityMeasure x := by change IsProbabilityMeasure (Measure.pi _); infer_instance

/-- The joint prefix is the hidden-prefix law composed with independent emissions. -/
theorem jointLaw_map_prefix_compProd (n : ℕ) :
    M.jointLaw.map (records n) =
      M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).1) ⊗ₘ M.recordEmissionKernel n := by
  ext B hB
  rw [jointLaw_map_prefix, finiteRecordLaw, Measure.sum_apply _ hB, Measure.compProd_apply hB,
    lintegral_countable']
  apply tsum_congr
  intro x
  rw [Measure.map_apply (by fun_prop) hB, M.jointLaw_state_atom]
  change (M.stateRecordMass x • Measure.pi _) _ = _ * M.stateRecordMass x
  rw [smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The observation record conditional on the hidden prefix has the product emission law. -/
theorem condDistrib_observations_given_states [StandardBorelSpace Y] [Nonempty Y] (n : ℕ) :
    condDistrib (fun p (i : Fin (n + 1)) ↦ (p i.val).2) (fun p (i : Fin (n + 1)) ↦ (p i.val).1)
      M.jointLaw =ᵐ[M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).1)]
        M.recordEmissionKernel n := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.val))
    (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.val))
  exact M.jointLaw_map_prefix_compProd n

end TauCeti.HMM
