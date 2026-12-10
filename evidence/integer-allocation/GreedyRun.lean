import GreedyStep
import Mathlib.Data.Fintype.Lattice

/-! # Optimality along a run of largest-gain allocations -/

open Finset

namespace IntegerAllocation

/-- In a nonempty finite family, some stratum attains the largest next-draw gain. -/
theorem exists_max_gain {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → ℝ) (n : ι → ℕ) :
    ∃ k, ∀ j, (a j) ^ 2 / ((n j : ℝ) * (n j + 1)) ≤ (a k) ^ 2 / ((n k : ℝ) * (n k + 1)) :=
  Finite.exists_max _

/-- Starting at the floors, any sequence of largest-gain choices stays feasible and minimizes
the allocation cost at each successive budget. Ties may be decided independently at each step. -/
theorem optimal_greedy_run {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (l : ι → ℕ)
    (n : ℕ → ι → ℕ) (pick : ℕ → ι) (start : n 0 = l)
    (step : ∀ t, n (t + 1) = Function.update (n t) (pick t) (n t (pick t) + 1))
    (hz : ∀ i, l i = 0 → a i = 0)
    (best : ∀ t j, (a j) ^ 2 / ((n t j : ℝ) * (n t j + 1)) ≤
      (a (pick t)) ^ 2 / ((n t (pick t) : ℝ) * (n t (pick t) + 1))) (t : ℕ) :
    (∀ i, l i ≤ n t i) ∧ (∑ i, n t i) = (∑ i, l i) + t ∧
      ∀ m : ι → ℕ, (∀ i, l i ≤ m i) → (∑ i, n t i) = ∑ i, m i →
        ∑ i, (a i) ^ 2 / (n t i : ℝ) ≤ ∑ i, (a i) ^ 2 / (m i : ℝ) := by
  induction t with
  | zero =>
    rw [start]
    refine ⟨fun _ ↦ le_rfl, by simp, (optimal_iff_one_draw a l l (fun _ ↦ le_rfl) hz).2 ?_⟩
    intro i j hi
    exact (Nat.lt_irrefl _ hi).elim
  | succ t ih =>
    obtain ⟨hf, hb, ho⟩ := ih
    rw [step]
    refine ⟨?_, ?_, optimal_update_of_max_gain a l (n t) (pick t) hf hz ho (best t)⟩
    · intro i
      by_cases h : i = pick t
      · subst i
        simpa using (hf (pick t)).trans (Nat.le_succ _)
      · simpa [Function.update_of_ne h] using hf i
    · have h (i : ι) : Function.update (n t) (pick t) (n t (pick t) + 1) i =
          n t i + if i = pick t then 1 else 0 := by
        by_cases he : i = pick t <;> simp [he]
      simp [h, sum_add_distrib, hb, Nat.add_assoc]

end IntegerAllocation
