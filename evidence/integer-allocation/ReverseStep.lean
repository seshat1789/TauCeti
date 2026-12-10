import OptimalIntegerAllocation

/-! # Reversing an optimal integer allocation by one draw -/

open Finset

namespace IntegerAllocation

/-- Removing a draw of minimum eligible removal cost preserves optimality. The same
stratum maximizes the marginal gain at the predecessor, so adding it back is a greedy step. -/
theorem optimal_pred_of_min_cost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (l n : ι → ℕ) (k : ι) (hn : ∀ i, l i ≤ n i)
    (hz : ∀ i, l i = 0 → a i = 0) (hk : l k < n k)
    (hopt : ∀ m : ι → ℕ, (∀ i, l i ≤ m i) → (∑ i, n i) = ∑ i, m i →
      ∑ i, (a i)^2 / (n i : ℝ) ≤ ∑ i, (a i)^2 / (m i : ℝ))
    (hmin : ∀ i, l i < n i → (a k)^2 / ((n k : ℝ) * (n k - 1)) ≤
      (a i)^2 / ((n i : ℝ) * (n i - 1))) :
    let m := Function.update n k (n k - 1)
    (∀ i, l i ≤ m i) ∧
    (∀ j, (a j)^2 / ((m j : ℝ) * (m j + 1)) ≤ (a k)^2 / ((m k : ℝ) * (m k + 1))) ∧
    ∀ q : ι → ℕ, (∀ i, l i ≤ q i) → (∑ i, m i) = ∑ i, q i →
      ∑ i, (a i)^2 / (m i : ℝ) ≤ ∑ i, (a i)^2 / (q i : ℝ) := by
  intro m
  have hn1 : 1 ≤ n k := by omega
  have hm (i : ι) : l i ≤ m i := by
    by_cases h : i = k
    · subst i
      simpa [m] using (show l k ≤ n k - 1 by omega)
    · simpa [m, h] using hn i
  have price : (a k)^2 / ((m k : ℝ) * (m k + 1)) =
      (a k)^2 / ((n k : ℝ) * (n k - 1)) := by
    simp [m, Nat.cast_sub hn1, mul_comm]
  have holds := (optimal_iff_one_draw a l n hn hz).mp hopt
  have maxgain (j : ι) : (a j)^2 / ((m j : ℝ) * (m j + 1)) ≤
      (a k)^2 / ((m k : ℝ) * (m k + 1)) := by
    by_cases h : j = k
    · subst j
      exact le_rfl
    · rw [price]
      simpa [m, h] using holds k j hk (Ne.symm h)
  refine ⟨hm, maxgain, (optimal_iff_one_draw a l m hm hz).mpr ?_⟩
  intro i j hi _
  apply (maxgain j).trans
  by_cases h : i = k
  · subst i
    exact ProbabilityTheory.neyman_add_gain_le_remove_cost hi (hz k)
  · rw [price, show m i = n i by simp [m, h]]
    exact hmin i (by simpa [m, h] using hi)

end IntegerAllocation
