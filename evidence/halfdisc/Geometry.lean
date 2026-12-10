import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Complex

/-- Every finite set of centers leaves a positive diameter segment surviving all small excisions. -/
theorem exists_unexcised_diameter (S : Finset ℂ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧ ∀ ε x : ℝ, 0 < ε → ε < x → x ≤ d →
      ∀ z ∈ S, ε < ‖(x : ℂ) - z‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, le_rfl, by simp⟩
  | @insert z S _ ih =>
    obtain ⟨d, hd, hd', hS⟩ := ih
    by_cases hz : z = 0
    · refine ⟨d, hd, hd', ?_⟩
      intro ε x he hx hxd s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · simpa [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (he.trans hx)] using hx
      · exact hS ε x he hx hxd s hs
    · refine ⟨min d (‖z‖ / 2), lt_min hd (by positivity), (min_le_left ..).trans hd', ?_⟩
      intro ε x he hx hxd s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · have hz' := hxd.trans (min_le_right d (‖s‖ / 2))
        have ht := norm_sub_norm_le s (x : ℂ)
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (he.trans hx)] at ht
        linarith
      · exact hS ε x he hx (hxd.trans (min_le_left ..)) s hs

#print axioms exists_unexcised_diameter