module

public import TauCeti.Probability.HiddenMarkovModel.Posterior
public import TauCeti.Probability.HiddenMarkovModel.FilterChecks
public import TauCeti.Probability.HiddenMarkovModel.TrajectoryChecks
import all TauCeti.Probability.HiddenMarkovModel.TrajectoryChecks
import all TauCeti.Probability.HiddenMarkovModel.FilterChecks
import all TauCeti.Probability.HiddenMarkovModel.Posterior
import Mathlib.Tactic.NormNum

/-! # The conditional law on a positive observation atom -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.Examples.HMMForward

/-- On the observed word 001 the actual conditional law has terminal probabilities 2/5 and 3/5. -/
theorem condDistrib_observed_word :
    let O := fun (p : ℕ → Fin 2 × Fin 2) (i : Fin 3) ↦ (p i.val).2
    let T := fun (p : ℕ → Fin 2 × Fin 2) ↦ (p 2).1
    let w := fun i : Fin 3 ↦ obs i.val
    condDistrib T O model.jointLaw w {0} = ENNReal.ofReal (2 / 5) ∧
    condDistrib T O model.jointLaw w {1} = ENNReal.ofReal (3 / 5) := by
  intro O T w
  have hm : Measurable O := by unfold O; fun_prop
  have hpos : (model.jointLaw.map O) {w} ≠ 0 := by
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    change model.jointLaw (HMM.records 2 ⁻¹' (Prod.snd ⁻¹' {w})) ≠ 0
    rw [jointLaw_observed_atom]
    norm_num
  have he (s : Fin 2) : condDistrib T O model.jointLaw w {s} = model.filter obs 2 s := by
    have ha := model.condDistrib_state_eq_filter 2 s
    have ha' : condDistrib T O model.jointLaw w {s} =
        model.filter (fun t ↦ w (Fin.clamp t 2)) 2 s := by
      by_contra hn
      apply hpos
      apply measure_mono_null _ (ae_iff.mp ha)
      exact singleton_subset_iff.mpr hn
    exact ha'.trans (HMM.filter_congr model
      (fun t ht ↦ by simp [w, Fin.clamp, Nat.min_eq_left ht]) s)
  obtain ⟨_, _, _, _, h0, h1, _⟩ := filter_normalizer_two_state
  exact ⟨(he 0).trans h0, (he 1).trans h1⟩

end TauCeti.Examples.HMMForward

