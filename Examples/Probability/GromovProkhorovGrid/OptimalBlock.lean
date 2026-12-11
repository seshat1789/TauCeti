/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

/-!
# Arithmetic of optimal grid blocks
-/

namespace ClosedGrid

/-- After clearing denominators the radius of a block of length j + 1 and its
omitted mass have respective numerators (n + 1) j and 2n(n - j). -/
def cost (n j : ℕ) := max ((n + 1) * j) (2 * n * (n - j))

/-- The selected block minimizes the maximum of the two integer numerators. -/
theorem optimal_block (n j : ℕ) (hj : j ≤ n) :
    cost n ((2 * n + 1) / 3) ≤ cost n j := by
  let k := (2 * n + 1) / 3
  change cost n k ≤ cost n j
  have hk : 3 * k ≤ 2 * n + 1 := by dsimp [k]; omega
  have hk' : 2 * n + 1 < 3 * (k + 1) := by dsimp [k]; omega
  have hkn : k ≤ n := by omega
  unfold cost
  rcases lt_trichotomy j k with h | h | h
  · have hjk : j + 1 ≤ k := h
    have H : (n + 1) * k ≤ 2 * n * (n - j) := by
      have ha := Nat.sub_add_cancel hj
      have hb := Nat.mul_le_mul_left n hk
      have hc := Nat.mul_le_mul_left (2 * n) hjk
      nlinarith
    exact max_le (H.trans (le_max_right ..))
      ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h.le _)).trans (le_max_right ..))
  · subst j; rfl
  · have hkj : k + 1 ≤ j := h
    have H : 2 * n * (n - k) ≤ (n + 1) * j := by
      have ha := Nat.sub_add_cancel hkn
      have hb := Nat.mul_le_mul_left n (show 2 * n ≤ 3 * k + 1 by omega)
      have hc := Nat.mul_le_mul_left (n + 1) hkj
      nlinarith
    exact max_le ((Nat.mul_le_mul_left _ h.le).trans (le_max_left ..))
      (H.trans (le_max_left ..))

/-- Three residue classes of the grid size give the exact optimal numerator. -/
theorem optimal_cost_residues (m : ℕ) :
    cost (3 * m) ((2 * (3 * m)+1) / 3) = 2 * m * (3 * m + 1) ∧
    cost (3 * m + 1) ((2 * (3 * m + 1)+1) / 3) = (3 * m + 2) * (2 * m + 1) ∧
    cost (3 * m + 2) ((2 * (3 * m + 2)+1) / 3) = 2 * (3 * m + 2) * (m + 1) := by
  rw [show (2 * (3 * m)+1) / 3 = 2 * m by omega,
    show (2 * (3 * m + 1)+1) / 3 = 2 * m + 1 by omega,
    show (2 * (3 * m + 2)+1) / 3 = 2 * m + 1 by omega]
  unfold cost
  rw [show 3 * m - 2 * m = m by omega, show 3 * m + 1 - (2 * m + 1) = m by omega,
    show 3 * m + 2 - (2 * m + 1) = m + 1 by omega]
  constructor
  · rw [max_eq_left (by nlinarith)]; exact Nat.mul_comm _ _
  constructor
  · rw [max_eq_left (by nlinarith)]
  · rw [max_eq_right (by nlinarith)]



/-- A nonempty collection of integer grid indices has at most one more
element than its span. The consecutive block between its extrema contains it. -/
theorem card_le_span (s : Finset ℕ) (hs : s.Nonempty) :
    s.card ≤ s.max' hs - s.min' hs + 1 := by
  have h : s ⊆ Finset.Icc (s.min' hs) (s.max' hs) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩
  have hl := s.min'_le _ (s.max'_mem hs)
  have hc := Finset.card_le_card h
  rw [Nat.card_Icc] at hc
  omega

end ClosedGrid

