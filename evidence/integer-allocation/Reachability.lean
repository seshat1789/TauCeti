import ReverseStep
import Mathlib.Data.Fintype.Lattice

/-! # Reaching a specified optimum by choosing among tied gains -/

open Finset

namespace IntegerAllocation

/-- Allocations reachable from the floor by finitely many maximum-gain choices. -/
inductive GreedyReachable {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (l : ι → ℕ) :
    (ι → ℕ) → Prop
  | floor : GreedyReachable a l l
  | step {n : ι → ℕ} (h : GreedyReachable a l n) (k : ι)
      (best : ∀ j, (a j)^2 / ((n j : ℝ) * (n j + 1)) ≤
        (a k)^2 / ((n k : ℝ) * (n k + 1))) :
      GreedyReachable a l (Function.update n k (n k + 1))

/-- Given a fixed-budget optimum, a sequence of greedy tie choices reaches it. -/
theorem reachable_of_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (l n : ι → ℕ) (hz : ∀ i, l i = 0 → a i = 0)
    (hf : ∀ i, l i ≤ n i)
    (ho : ∀ m : ι → ℕ, (∀ i, l i ≤ m i) → (∑ i, n i) = ∑ i, m i →
      ∑ i, (a i)^2 / (n i : ℝ) ≤ ∑ i, (a i)^2 / (m i : ℝ)) :
    GreedyReachable a l n := by
  classical
  by_cases he : n = l
  · subst n
    exact .floor
  have hd : ∃ i, l i < n i := by
    by_contra! h
    exact he (funext fun i ↦ (h i).antisymm (hf i))
  let D := {i : ι // l i < n i}
  have : Nonempty D := ⟨⟨hd.choose, hd.choose_spec⟩⟩
  obtain ⟨k, hk⟩ := Finite.exists_min (fun i : D ↦ (a i)^2 / ((n i : ℝ) * (n i - 1)))
  let m := Function.update n k.val (n k - 1)
  have hm (i : ι) : l i ≤ m i := by
    by_cases h : i = k.val
    · subst i
      simpa [m] using Nat.le_sub_one_of_lt k.property
    simpa [m, h] using hf i
  have hpos : 0 < n k := lt_of_le_of_lt (Nat.zero_le _) k.property
  have hback : Function.update m k.val (m k + 1) = n := by
    funext i
    by_cases h : i = k.val
    · subst i
      simp [m, Nat.sub_add_cancel hpos]
    simp [m, h]
  have hsmall : (∑ i, m i) < ∑ i, n i := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases h : i = k.val <;> simp [m, h]
    · exact ⟨k, mem_univ _, by simpa [m] using Nat.sub_lt hpos (by decide : 0 < 1)⟩
  obtain ⟨_, hbest, hmo⟩ := optimal_pred_of_min_cost a l n k hf hz k.property ho
    (fun i hi ↦ hk ⟨i, hi⟩)
  rw [← hback]
  exact .step (reachable_of_optimal a l m hz hm hmo) k hbest
termination_by ∑ i, n i

end IntegerAllocation
