module

public import TauCeti.Probability.HiddenMarkovModel.Filter
public import TauCeti.Examples.Probability.HiddenMarkovModel.Forward
import all TauCeti.Probability.HiddenMarkovModel.Filter
import all TauCeti.Examples.Probability.HiddenMarkovModel.Forward
import Mathlib.Tactic.NormNum

/-! # Exact filtering of the noisy and frozen two-state HMMs -/

public section
noncomputable section
open scoped ENNReal
namespace TauCeti.Examples.HMMForward

/-- All six normalized weights and three predictive likelihoods in the roadmap example. -/
theorem filter_normalizer_two_state :
    model.filter obs 0 0 = ENNReal.ofReal (3 / 4) ∧
    model.filter obs 0 1 = ENNReal.ofReal (1 / 4) ∧
    model.filter obs 1 0 = ENNReal.ofReal (5 / 6) ∧
    model.filter obs 1 1 = ENNReal.ofReal (1 / 6) ∧
    model.filter obs 2 0 = ENNReal.ofReal (2 / 5) ∧
    model.filter obs 2 1 = ENNReal.ofReal (3 / 5) ∧
    model.normalizer obs 0 = ENNReal.ofReal (1 / 2) ∧
    model.normalizer obs 1 = ENNReal.ofReal (9 / 16) ∧
    model.normalizer obs 2 = ENNReal.ofReal (5 / 12) := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := forward_likelihood_two_state
  simp only [HMM.normalizer, HMM.filter, tsum_fintype, Fin.sum_univ_two, a, b, c, d, e, f, g, h, i]
  norm_num [model, obs, fair, noisy, PMF.ofFintype_apply, ← ENNReal.ofReal_div_of_pos,
    ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]

/-- After an impossible initial emission, the next filter and normalizer stay at zero. -/
theorem filter_zero_propagates :
    frozen.filter (fun _ ↦ 1) 1 = 0 ∧ frozen.normalizer (fun _ ↦ 1) 1 = 0 := by
  have hz : frozen.likelihood (fun _ ↦ 1) 0 = 0 := by
    norm_num [HMM.likelihood_eq_tsum_forward, tsum_fintype, Fin.sum_univ_two,
      frozen, PMF.pure_apply]
  have h0 := frozen.filter_of_zero _ hz
  have hn : frozen.normalizer (fun _ ↦ 1) 1 = 0 := by simp [HMM.normalizer, h0]
  have hz1 := frozen.normalizer_mul_likelihood (fun _ ↦ 1) (n := 0) (by simp [hz])
  exact ⟨frozen.filter_of_zero _ (by simpa [hz] using hz1.symm), hn⟩

end TauCeti.Examples.HMMForward
