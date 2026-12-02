/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Viterbi

/-!
# Viterbi paths and backtracking

Select a terminal state of maximal score and follow maximizing predecessor choices backwards.
Any tie-breaking rule produces a path of maximal joint density, even when that density vanishes.
-/

public section
noncomputable section
namespace TauCeti.HMM

open scoped ENNReal

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y) (y : ℕ → Y)

/-- Every predecessor maximizes the incoming transition score and the final state maximizes
the terminal score. Ties are allowed in both choices. -/
def IsViterbiPath (n : ℕ) (x : ℕ → S) : Prop :=
  (∀ s, M.viterbi y n s ≤ M.viterbi y n (x n)) ∧ ∀ t < n, ∀ s,
    M.viterbi y t s * M.trans s (x (t + 1)) ≤ M.viterbi y t (x t) * M.trans (x t) (x (t + 1))

/-- Reconstruct the path ending in a given state by following its predecessor table backwards.
The values beyond the requested horizon have no effect on any path score. -/
def backtrack (pred : ℕ → S → S) : ℕ → S → ℕ → S
  | 0, s => fun _ ↦ s
  | n + 1, s => Function.update (backtrack pred n (pred n s)) (n + 1) s

@[simp] theorem backtrack_terminal (pred : ℕ → S → S) (n : ℕ) (s : S) :
    backtrack pred n s n = s := by cases n <;> simp [backtrack]

theorem backtrack_predecessor (pred : ℕ → S → S) (n : ℕ) (s : S) (t : ℕ) (ht : t < n) :
    backtrack pred n s t = pred t (backtrack pred n s (t + 1)) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases h : t = n
    · subst t
      simp [backtrack]
    · simpa only [backtrack, Function.update_of_ne (show t ≠ n + 1 by omega),
        Function.update_of_ne (show t + 1 ≠ n + 1 by omega)] using ih (pred n s) (by omega)

/-- Backtracking with any maximizing predecessor table recovers a Viterbi path. -/
theorem isViterbiPath_backtrack (pred : ℕ → S → S) (n : ℕ) (s : S)
    (hs : ∀ r, M.viterbi y n r ≤ M.viterbi y n s)
    (hp : ∀ t < n, ∀ r i, M.viterbi y t i * M.trans i r ≤
      M.viterbi y t (pred t r) * M.trans (pred t r) r) :
    M.IsViterbiPath y n (backtrack pred n s) := by
  refine ⟨by simpa only [backtrack_terminal] using hs, fun t ht i ↦ ?_⟩
  rw [backtrack_predecessor pred n s t ht]
  exact hp t ht _ i

/-- Viterbi backtracking has a solution on every nonempty finite state space. -/
theorem exists_isViterbiPath [Finite S] [Nonempty S] (n : ℕ) :
    ∃ x, M.IsViterbiPath y n x := by
  obtain ⟨s, hs⟩ := Finite.exists_max (M.viterbi y n)
  have hp (t : ℕ) (r : S) := Finite.exists_max fun i ↦ M.viterbi y t i * M.trans i r
  exact ⟨_, M.isViterbiPath_backtrack y (fun t r ↦ (hp t r).choose) n s hs
    (fun t _ r ↦ (hp t r).choose_spec)⟩

private theorem jointDensity_eq_of_predecessors (n : ℕ) (x : ℕ → S)
    (hp : ∀ t < n, ∀ s, M.viterbi y t s * M.trans s (x (t + 1)) ≤
      M.viterbi y t (x t) * M.trans (x t) (x (t + 1))) :
    M.jointDensity x y n = M.viterbi y n (x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jointDensity_succ, ih (fun t ht ↦ hp t (by omega)), viterbi_succ]
    rw [le_antisymm (iSup_le (hp n (by omega)))
      (le_iSup (fun i ↦ M.viterbi y n i * M.trans i (x (n + 1))) (x n))]

/-- A backtracked path reaches the supremum of all terminal scores. -/
theorem IsViterbiPath.jointDensity_eq_iSup {n : ℕ} {x : ℕ → S} (h : M.IsViterbiPath y n x) :
    M.jointDensity x y n = ⨆ s, M.viterbi y n s := by
  rw [M.jointDensity_eq_of_predecessors y n x h.2]
  exact le_antisymm (le_iSup _ _) (iSup_le h.1)

/-- A backtracked path maximizes joint density, including when every path has score zero. -/
theorem IsViterbiPath.isGreatest {n : ℕ} {x : ℕ → S} (h : M.IsViterbiPath y n x) :
    IsGreatest (Set.range fun z ↦ M.jointDensity z y n) (M.jointDensity x y n) := by
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [h.jointDensity_eq_iSup]
  exact (M.jointDensity_le_viterbi y z n).trans (le_iSup _ _)

private theorem le_of_mul_right_le {a b c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (h : a * c ≤ b * c) : a ≤ b := by
  simpa only [mul_assoc, ENNReal.mul_inv_cancel hc hc', mul_one] using mul_le_mul_left h c⁻¹

private theorem predecessors_of_jointDensity_eq (n : ℕ) (x : ℕ → S)
    (hpos : M.jointDensity x y n ≠ 0) (heq : M.jointDensity x y n = M.viterbi y n (x n)) :
    ∀ t < n, ∀ s, M.viterbi y t s * M.trans s (x (t + 1)) ≤
      M.viterbi y t (x t) * M.trans (x t) (x (t + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [jointDensity_succ] at hpos heq
    rw [viterbi_succ] at heq
    have hden := right_ne_zero_of_mul hpos
    have htr := right_ne_zero_of_mul (left_ne_zero_of_mul hpos)
    have hpre := left_ne_zero_of_mul (left_ne_zero_of_mul hpos)
    have hsup := le_of_mul_right_le hden ENNReal.coe_ne_top heq.ge
    have hle (s : S) := (le_iSup (fun i ↦ M.viterbi y n i * M.trans i (x (n + 1))) s).trans hsup
    have hp := le_of_mul_right_le htr (PMF.apply_ne_top _ _) (hle (x n))
    have he := (M.jointDensity_le_viterbi y x n).antisymm hp
    intro t ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
    · exact ih hpre he t h
    · simpa only [he] using hle

/-- Every maximizer of strictly positive joint density obeys the backtracking rule. -/
theorem isViterbiPath_of_isGreatest {n : ℕ} {x : ℕ → S}
    (hg : IsGreatest (Set.range fun z ↦ M.jointDensity z y n) (M.jointDensity x y n))
    (hpos : 0 < M.jointDensity x y n) : M.IsViterbiPath y n x := by
  have hb (s : S) : M.viterbi y n s ≤ M.jointDensity x y n := by
    rw [M.viterbi_eq_iSup_jointDensity]
    exact iSup_le fun z ↦ hg.2 ⟨z.val, rfl⟩
  have he := (M.jointDensity_le_viterbi y x n).antisymm (hb (x n))
  exact ⟨fun s ↦ (hb s).trans_eq he, M.predecessors_of_jointDensity_eq y n x hpos.ne' he⟩

end TauCeti.HMM
