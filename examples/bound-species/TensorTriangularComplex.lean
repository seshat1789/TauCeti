import TensorTriangular
import Mathlib.Analysis.Complex.Basic

open scoped QuadraticTriangular
open QuadraticTriangular
noncomputable section
namespace SpeciesTensor

example : Algebra ℝ (ℝ × ℂ) ℂ ≃ₐ[ℝ] Triangular ℝ ℂ := tensorTriangularEquiv ℝ ℂ

example : (arrowIdeal ℝ (ℝ × ℂ) ℂ)^2 = ⊥ := triangular_arrowIdeal_sq ℝ ℂ

/-- The extension field acts on the right, whereas its diagonal idempotent on the left
annihilates the arrow. Testing with the imaginary unit detects the two orientations. -/
example : arrow ℝ (ℝ × ℂ) ℂ 1 * base ℝ (ℝ × ℂ) ℂ (0,Complex.I) = arrow ℝ (ℝ × ℂ) ℂ Complex.I ∧
    base ℝ (ℝ × ℂ) ℂ (0,Complex.I) * arrow ℝ (ℝ × ℂ) ℂ 1 = 0 := by
  constructor
  · rw [← arrow_right]
    simp
  · rw [← arrow_left]
    simp

end SpeciesTensor
