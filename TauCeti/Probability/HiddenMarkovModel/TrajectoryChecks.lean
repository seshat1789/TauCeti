module

public import TauCeti.Probability.HiddenMarkovModel.Trajectory
public import TauCeti.Examples.Probability.HiddenMarkovModel.Forward
import all TauCeti.Probability.HiddenMarkovModel.Trajectory
import all TauCeti.Examples.Probability.HiddenMarkovModel.Forward
import Mathlib.Tactic.NormNum

/-! # Independent checks of HMM trajectory probabilities -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.Examples.HMMForward

private theorem emission_singleton (s y : Fin 2) : model.emitKernel s {y} = noisy s y := by
  change model.ref.withDensity (fun z ↦ (model.dens s z : ℝ≥0∞)) {y} = _
  rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
  simp [model]

private theorem initial_atom (s y : Fin 2) :
    (model.init.toMeasure ⊗ₘ model.emitKernel) {(s, y)} = fair s * noisy s y := by
  rw [← singleton_prod_singleton, HMM.initial_rectangle _ _ (measurableSet_singleton _),
    emission_singleton]
  simp [model]

private theorem transition_atom (z : Fin 2 × Fin 2) (s y : Fin 2) :
    model.pairKernel z {(s, y)} = noisy z.1 s * noisy s y := by
  rw [← singleton_prod_singleton, HMM.pairKernel_rectangle _ _ _ (measurableSet_singleton _),
    emission_singleton]
  simp [model]

/-- From (0,0), a transition to state 1 and emission 0 has mass 1/16; emission 1 has 3/16. -/
theorem pairKernel_next_emission :
    model.pairKernel (0, 0) {(1, 0)} = ENNReal.ofReal (1 / 16) ∧
    model.pairKernel (0, 0) {(1, 1)} = ENNReal.ofReal (3 / 16) := by
  norm_num [transition_atom, noisy, PMF.ofFintype_apply, ← ENNReal.ofReal_mul]

/-- A direct evaluation using the generic Markov chain singleton formula, independently of
the prefix identification and finite-record density formulas. -/
theorem jointLaw_three_pair_atom :
    (model.jointLaw.map (fun p (i : Fin 3) ↦ p i.val)) {fun i ↦ ((0 : Fin 2), obs i.val)} =
      ENNReal.ofReal (81 / 2048) := by
  rw [HMM.jointLaw, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton _ _ 2]
  norm_num [initial_atom, transition_atom, Fin.prod_univ_two, fair, noisy, obs,
    PMF.ofFintype_apply, ← ENNReal.ofReal_mul]

/-- The probability of the same observed word after summing out the hidden record. -/
theorem jointLaw_observed_atom :
    model.jointLaw (HMM.records 2 ⁻¹' (Prod.snd ⁻¹' {fun i : Fin 3 ↦ obs i.val})) =
      ENNReal.ofReal (15 / 128) := by
  have hm : Measurable (HMM.records (S := Fin 2) (Y := Fin 2) 2) := by
    unfold HMM.records
    fun_prop
  rw [← Measure.map_apply hm (measurable_snd (measurableSet_singleton _)),
    HMM.jointLaw_map_prefix, ← Measure.map_apply measurable_snd (measurableSet_singleton _)]
  exact finiteRecordLaw_two_state.2

/-- Time-zero impossible emissions and forbidden transitions remain null in the actual
infinite trajectory. -/
theorem jointLaw_zero_cylinders :
    frozen.jointLaw (HMM.records 0 ⁻¹' ({fun _ : Fin 1 ↦ (0 : Fin 2)} ×ˢ
      {fun _ : Fin 1 ↦ (1 : Fin 2)})) = 0 ∧
    frozen.jointLaw (HMM.records 1 ⁻¹' ({(id : Fin 2 → Fin 2)} ×ˢ {(id : Fin 2 → Fin 2)})) = 0 := by
  have hm (n : ℕ) : Measurable (HMM.records (S := Fin 2) (Y := Fin 2) n) := by
    unfold HMM.records
    fun_prop
  constructor <;>
    rw [← Measure.map_apply (hm _) ((measurableSet_singleton _).prod (measurableSet_singleton _)),
      HMM.jointLaw_map_prefix]
  · exact finiteRecordLaw_zero_cases.1
  · exact finiteRecordLaw_zero_cases.2

end TauCeti.Examples.HMMForward
