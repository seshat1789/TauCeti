import OptimalIntegerAllocation

/-! # A largest-marginal-gain step preserves optimality -/

open Finset

namespace IntegerAllocation

/-- Adding a draw at any stratum of maximal marginal gain preserves fixed-budget optimality. -/
theorem optimal_update_of_max_gain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (l n : ι → ℕ) (k : ι) (hn : ∀ i, l i ≤ n i)
    (hz : ∀ i, l i = 0 → a i = 0)
    (hopt : ∀ m : ι → ℕ, (∀ i, l i ≤ m i) → (∑ i, n i) = ∑ i, m i →
      ∑ i, (a i)^2 / (n i : ℝ) ≤ ∑ i, (a i)^2 / (m i : ℝ))
    (hk : ∀ j, (a j)^2 / ((n j : ℝ) * (n j + 1)) ≤
      (a k)^2 / ((n k : ℝ) * (n k + 1))) :
    let n' := Function.update n k (n k + 1)
    ∀ m : ι → ℕ, (∀ i, l i ≤ m i) → (∑ i, n' i) = ∑ i, m i →
      ∑ i, (a i)^2 / (n' i : ℝ) ≤ ∑ i, (a i)^2 / (m i : ℝ) := by
  intro n'
  have hn' (i : ι) : l i ≤ n' i := by
    by_cases h : i = k
    · subst i
      simpa [n'] using (hn k).trans (Nat.le_succ _)
    · simpa [n', h] using hn i
  apply (optimal_iff_one_draw a l n' hn' hz).mpr
  intro i j hi hij
  have hold := (optimal_iff_one_draw a l n hn hz).mp hopt
  by_cases hik : i = k
  · subst i
    simpa [n', Ne.symm hij, mul_comm] using hk j
  have hi' : l i < n i := by simpa [n', hik] using hi
  by_cases hjk : j = k
  · subst j
    have hg := ProbabilityTheory.neyman_add_gain_le_remove_cost
      (Nat.lt_succ_of_le (hn k)) (hz k)
    rw [show n' i = n i by simp [n', hik]]
    apply le_trans _ (hold i k hi' hik)
    simpa [n', mul_comm] using hg
  · simpa [n', hik, hjk] using hold i j hi' hij

end IntegerAllocation
