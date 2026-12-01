import AverageSection
import AverageQuotient
import PerfectField
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open TensorProduct Complex

namespace SpeciesPresentation.Tests

noncomputable section

private def twisted : ℂ →ₗ[ℝ] ℂ × ℂ := LinearMap.id.prod Complex.conjAe.toLinearMap

example : (LinearMap.fst ℝ ℂ ℂ).comp twisted = LinearMap.id := rfl

example : twisted (I * 1) ≠ I • twisted 1 := by
  intro h
  have hh := congrArg (fun z : ℂ × ℂ => z.2.im) h
  simp [twisted] at hh
  norm_num at hh

/-- The non-complex-linear graph section can be averaged into a section linear for
both regular complex actions. -/
example : ∃ s : ℂ →ₗ[ℝ] ℂ × ℂ, (∀ z, (s z).1 = z) ∧
    (∀ (a z : ℂ), s (a • z) = a • s z) ∧ ∀ (a : ℂᵐᵒᵖ) z, s (a • z) = a • s z := by
  obtain ⟨e,he⟩ := HochschildLift.exists_separabilityIdempotent_field ℝ ℂ
  exact exists_bimodule_section_of_linear he (LinearMap.fst ℝ ℂ ℂ)
    (fun _ _ => rfl) (fun _ _ => rfl) twisted (fun _ => rfl)

#print axioms exists_quotient_section

end
end SpeciesPresentation.Tests

