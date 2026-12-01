import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Reading interval and terminal-line multiplicities from rank tables

The terminal rank table counts cut pairs below a pair of indices. Ordinary ranks
count intervals born before one index and alive at another, plus the surviving
terminal contribution, which depends only on the starting index.
-/
namespace ChainRanks
open Finset

def cutRank (counts : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ a ∈ range i, ∑ b ∈ range j, counts a b

theorem recover_cut (counts : ℕ → ℕ → ℤ) (i j : ℕ) :
    cutRank counts (i+1) (j+1) - cutRank counts i (j+1) -
        cutRank counts (i+1) j + cutRank counts i j = counts i j := by
  simp only [cutRank, sum_range_succ]
  ring

def intervalRank (counts : ℕ → ℕ → ℤ) (terminal : ℕ → ℤ) (m i j : ℕ) : ℤ :=
  (∑ a ∈ range i, ∑ b ∈ Ico j m, counts a b) + terminal i

theorem recover_interval (counts : ℕ → ℕ → ℤ) (terminal : ℕ → ℤ) (m i j : ℕ)
    (hj : j < m) :
    intervalRank counts terminal m (i+1) j - intervalRank counts terminal m i j -
        intervalRank counts terminal m (i+1) (j+1) + intervalRank counts terminal m i (j+1) =
      counts i j := by
  simp only [intervalRank, sum_range_succ]
  have h := Finset.sum_eq_sum_Ico_succ_bot hj (f := counts i)
  omega

theorem same_cutRank_iff (c d : ℕ → ℕ → ℤ) : cutRank c = cutRank d ↔ c = d := by
  constructor
  · intro h
    funext i j
    rw [← recover_cut c i j,h,recover_cut d i j]
  · rintro rfl
    rfl

#print axioms recover_cut
#print axioms recover_interval
#print axioms same_cutRank_iff
end ChainRanks
