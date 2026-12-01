import HereditaryTriangularModules
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import TauCeti.RingTheory.GlobalDimension

/-!
# The left global dimension of the triangular algebra is one

Checked against the project definition on the revision linked in the accompanying README.
The upper bound quantifies all left modules in the universe of the field extension.
-/

section
open CategoryTheory
namespace QuadraticTriangular.LeftResolution
universe u
variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]

/-- Convert an algebraic length-one projective resolution into Mathlib's categorical
projective-dimension bound. -/
theorem dimension_le_one (D : LeftResolution R M) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  let S := ModuleCat.shortComplexOfCompEqZero D.i D.p D.exact.linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S D.exact D.injective D.surjective
  exact (hS.hasProjectiveDimensionLT_X₃_iff 0
    (inferInstanceAs (Projective (ModuleCat.of R D.P₀)))).mpr
    (projective_iff_hasProjectiveDimensionLT_one.mp (inferInstanceAs (Projective (ModuleCat.of R D.P₁))))

end QuadraticTriangular.LeftResolution
end

section
open CategoryTheory Module ModuleCat
namespace QuadraticTriangular
universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- Every left module over the triangular field algebra has projective dimension at most one. -/
theorem projectiveDimensionLE_one (M : Type u) [AddCommGroup M] [Module (Triangular K L) M] :
    HasProjectiveDimensionLE (ModuleCat.of (Triangular K L) M) 1 :=
  (leftResolution K L M).dimension_le_one

/-- The projective dimension of the extension-only simple module attains the upper bound. -/
theorem projectiveDimension_extension_simple :
    projectiveDimension (ModuleCat.of (Triangular K L) (Model K L (0 : L →ₗ[K] (Fin 0 → K)))) = 1 := by
  let R := Triangular K L
  let U := Model K L (0 : L →ₗ[K] (Fin 0 → K))
  apply le_antisymm
  · exact (projectiveDimension_le_iff (ModuleCat.of R U) 1).mpr (projectiveDimensionLE_one K L U)
  · apply (projectiveDimension_ge_iff (ModuleCat.of R U) 1).mpr
    intro h
    exact not_projective_extension_simple K L
      ((IsProjective.iff_projective U).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr h))

/-- The left global dimension of the triangular algebra is exactly one for every field extension. -/
theorem triangular_globalDimension_eq_one : TauCeti.globalDimension.{u} (Triangular K L) = 1 := by
  apply le_antisymm
  · exact (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE
      (ModuleCat.{u} (Triangular K L)) 1).mpr (fun M ↦ projectiveDimensionLE_one K L M)
  · rw [← projectiveDimension_extension_simple K L]
    exact Abelian.projectiveDimension_le_globalDimension _

/-- Every finite extension produces a left Artinian ring of global dimension one. -/
theorem triangular_artinian_globalDimension [FiniteDimensional K L] :
    IsArtinianRing (Triangular K L) ∧ TauCeti.globalDimension.{u} (Triangular K L) = 1 :=
  ⟨isArtinianRing_triangular K L, triangular_globalDimension_eq_one K L⟩

#print axioms projectiveDimensionLE_one
#print axioms projectiveDimension_extension_simple
#print axioms triangular_globalDimension_eq_one
#print axioms triangular_artinian_globalDimension

end QuadraticTriangular
end
