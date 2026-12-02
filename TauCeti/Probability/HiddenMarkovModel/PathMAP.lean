/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.PathPosterior
public import TauCeti.Probability.HiddenMarkovModel.Backtracking

/-!
# Viterbi paths maximize the conditional probability of a hidden cylinder
-/

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Nonempty S] [MeasurableSpace Y] (M : HMM S Y)

/-- Almost surely, every backtracking choice maximizes the posterior probability of its
hidden prefix, simultaneously over all competing prefixes. -/
theorem ae_isViterbiPath_maximizes_condDistrib (n : ℕ) :
    ∀ᵐ w ∂(M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).2)),
      ∀ x : Fin (n + 1) → S, M.IsViterbiPath (fun t ↦ w (Fin.clamp t n)) n
        (fun t ↦ x (Fin.clamp t n)) → ∀ z : Fin (n + 1) → S,
        let κ := condDistrib (fun p : ℕ → S × Y ↦ fun t ↦ (p t).1)
          (fun p (i : Fin (n + 1)) ↦ (p i.val).2) M.jointLaw w
        κ {a | ∀ i : Fin (n + 1), a i.val = z i} ≤ κ {a | ∀ i : Fin (n + 1), a i.val = x i} := by
  filter_upwards [M.condDistrib_states_cylinder n] with w hw
  intro x hx z
  dsimp only
  rw [hw z, hw x]
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left (hx.isGreatest.2 ⟨fun t ↦ z (Fin.clamp t n), rfl⟩) _

end TauCeti.HMM
