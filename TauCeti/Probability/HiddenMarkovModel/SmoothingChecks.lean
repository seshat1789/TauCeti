module

public import TauCeti.Probability.HiddenMarkovModel.Prediction
public import TauCeti.Probability.HiddenMarkovModel.Smoothing
public import TauCeti.Probability.HiddenMarkovModel.PosteriorChecks
import all TauCeti.Probability.HiddenMarkovModel.Smoothing
import all TauCeti.Examples.Probability.HiddenMarkovModel.Forward
import Mathlib.Tactic.NormNum

/-! # Exact two-slice smoothing in the roadmap model -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.Examples.HMMForward

/-- All four two-slice posterior entries for positions 0 and 1 given the observations 001. -/
theorem smoothPair_two_state :
    model.smoothPair obs 0 1 0 0 = ENNReal.ofReal (27/40) ∧
    model.smoothPair obs 0 1 0 1 = ENNReal.ofReal (1/8) ∧
    model.smoothPair obs 0 1 1 0 = ENNReal.ofReal (3/40) ∧
    model.smoothPair obs 0 1 1 1 = ENNReal.ofReal (1/8) := by
  obtain ⟨a,b,_,_,_,_,_,_,h⟩ := forward_likelihood_two_state
  simp only [HMM.smoothPair, HMM.backward, Nat.reduceAdd, h, a, b, tsum_fintype, Fin.sum_univ_two]
  norm_num [model, obs, noisy, PMF.ofFintype_apply, ← ENNReal.ofReal_div_of_pos,
    ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

/-- After observing 00 the predicted probability of state zero at time two is 2/3. -/
theorem predict_two_state :
    (∑' s, model.filter obs 1 s * (model.transKernel ^ 1) s {(0 : Fin 2)}) =
      ENNReal.ofReal (2/3) := by
  obtain ⟨_,_,a,b,_⟩ := filter_normalizer_two_state
  simp only [pow_one, HMM.transKernel, Kernel.ofPMF_apply_singleton, tsum_fintype,
    Fin.sum_univ_two, a, b]
  norm_num [model, noisy, PMF.ofFintype_apply, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

/-- The state-zero probability at time zero moves from 3/4 after 0 to 4/5 after 001. -/
theorem smoothing_changes_past :
    model.filter obs 0 0 = ENNReal.ofReal (3/4) ∧
    model.smooth obs 0 2 0 = ENNReal.ofReal (4/5) := by
  refine ⟨filter_normalizer_two_state.1, ?_⟩
  obtain ⟨a,_,_,_,_,_,_,_,h⟩ := forward_likelihood_two_state
  simp only [HMM.smooth, HMM.backward, Nat.reduceAdd, h, a, tsum_fintype, Fin.sum_univ_two]
  norm_num [model, obs, noisy, PMF.ofFintype_apply, ← ENNReal.ofReal_div_of_pos,
    ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

end TauCeti.Examples.HMMForward
