import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Basic
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
import Mathlib.Tactic

open MeasureTheory Set Complex Filter TauCeti.Contour
open scoped Interval Topology

namespace HalfDiscCertificate
noncomputable section
open Classical

def trunc (S : Finset ℂ) (ε t : ℝ) : ℂ :=
  if ∃ z ∈ S, ‖halfDiscBoundary 1 t - z‖ ≤ ε then 0 else
    Complex.exp (halfDiscBoundary 1 t)⁻¹ * deriv (halfDiscBoundary 1) t

private theorem deriv_cast (t : ℝ) : deriv (fun s : ℝ ↦ (s : ℂ)) t = 1 :=
  Complex.ofRealCLM.hasDerivAt.deriv

private theorem neg_norm_le_re (z : ℂ) : -‖z‖ ≤ z.re := (abs_le.mp (Complex.abs_re_le_norm z)).1

theorem trunc_diameter (S : Finset ℂ) {ε t : ℝ} (ht : t < 1)
    (h : ∀ z ∈ S, ε < ‖(t : ℂ) - z‖) : (trunc S ε t).re = Real.exp t⁻¹ := by
  have he : ¬ ∃ z ∈ S, ‖(t : ℂ) - z‖ ≤ ε := by
    rintro ⟨z, hz, hz'⟩
    exact (h z hz).not_ge hz'
  rw [trunc, halfDiscBoundary_of_le ht.le, ite_eq_right he, deriv_halfDiscBoundary_of_lt_radius ht]
  simp [deriv_cast, ← Complex.ofReal_inv, ← Complex.ofReal_exp]

def C : ℝ := Real.exp 1 + ‖Complex.exp (halfDiscBoundary 1 1)⁻¹ * deriv (halfDiscBoundary 1) 1‖

theorem trunc_ge (S : Finset ℂ) (ε t : ℝ) : -C ≤ (trunc S ε t).re := by
  have hc : 0 ≤ C := add_nonneg (Real.exp_pos _).le (norm_nonneg _)
  rw [trunc]
  split_ifs with h
  · simpa using hc
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [halfDiscBoundary_of_le ht.le, deriv_halfDiscBoundary_of_lt_radius ht]
    simpa [deriv_cast, ← Complex.ofReal_inv, ← Complex.ofReal_exp] using (neg_nonpos.mpr hc).trans (Real.exp_pos t⁻¹).le
  · unfold C
    linarith [neg_norm_le_re (Complex.exp (halfDiscBoundary 1 1)⁻¹ *
      deriv (halfDiscBoundary 1) 1), Real.exp_pos 1]
  · have hnorm : ‖halfDiscBoundary 1 t‖ = 1 := by
      simp [halfDiscBoundary_of_lt ht, norm_circleMap_zero]
    have hd : ‖deriv (halfDiscBoundary 1) t‖ = 1 := by
      simp [deriv_halfDiscBoundary_of_lt ht, deriv_circleMap, norm_circleMap_zero]
    have hre : ((halfDiscBoundary 1 t)⁻¹).re ≤ 1 := by
      simpa [hnorm] using Complex.re_le_norm ((halfDiscBoundary 1 t)⁻¹)
    have hnorm' : ‖Complex.exp (halfDiscBoundary 1 t)⁻¹ * deriv (halfDiscBoundary 1) t‖ ≤ Real.exp 1 := by
      rw [norm_mul, hd, mul_one, Complex.norm_exp]
      exact Real.exp_le_exp.mpr hre
    unfold C
    linarith [neg_norm_le_re (Complex.exp (halfDiscBoundary 1 t)⁻¹ *
      deriv (halfDiscBoundary 1) t), norm_nonneg (Complex.exp (halfDiscBoundary 1 1)⁻¹ *
      deriv (halfDiscBoundary 1) 1)]
end
end HalfDiscCertificate
