import FirstIdealLayer
import Mathlib.LinearAlgebra.Isomorphisms

namespace SpeciesPresentation
open MulOpposite
variable {K S A : Type*} [Field K] [Ring S] [Ring A] [Algebra K S] [Algebra K A]
variable (s t : S →ₐ[K] A) (I : Ideal A) [I.IsTwoSided]

abbrev squareInIdeal := ((I^2).restrictScalars K).comap (I.restrictScalars K).subtype

private def linearLayer : (I.restrictScalars K) →ₗ[K] FirstIdealLayer s I := layerMap s I

private theorem linearLayer_kernel : (linearLayer s I).ker = squareInIdeal (K := K) I := by
  ext x
  change layerMap s I x = 0 ↔ (x : A) ∈ I^2
  rw [← (IdealModule.incl_injective (squareCoeff s I) _).eq_iff, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The subquotient I/I² identifies canonically with the kernel of A/I² → A/I. -/
noncomputable def canonicalLayerEquiv :
    ((I.restrictScalars K) ⧸ squareInIdeal (K := K) I) ≃ₗ[K] FirstIdealLayer s I :=
  (Submodule.quotEquivOfEq _ _ (linearLayer_kernel s I).symm).trans
    ((linearLayer s I).quotKerEquivOfSurjective (layerMap_surjective s I))

@[simp] theorem canonicalLayerEquiv_mk (a : I.restrictScalars K) :
    canonicalLayerEquiv s I (Submodule.Quotient.mk a) = layerMap s I a := by
  rw [canonicalLayerEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

/-- Changing the coefficient lift identifies the two underlying layers pointwise. -/
def changeLayer : FirstIdealLayer s I ≃ₗ[K] FirstIdealLayer t I :=
  LinearEquiv.refl K _

private theorem difference_mem (h : (Ideal.Quotient.mkₐ K I).comp s = (Ideal.Quotient.mkₐ K I).comp t)
    (b : S) : s b - t b ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, sub_eq_zero]
  exact AlgHom.congr_fun h b

/-- Left multiplication on I/I² depends only on the coefficient map modulo I. -/
theorem changeLayer_left (h : (Ideal.Quotient.mkₐ K I).comp s = (Ideal.Quotient.mkₐ K I).comp t)
    (b : S) (x : FirstIdealLayer s I) : changeLayer s t I (b • x) = b • changeLayer s t I x := by
  obtain ⟨v,rfl⟩ := layerMap_surjective s I x
  apply IdealModule.incl_injective (squareCoeff t I) _
  change Ideal.Quotient.mk (I^2) (s b) * Ideal.Quotient.mk (I^2) (IdealModule.incl s I v) =
    Ideal.Quotient.mk (I^2) (t b) * Ideal.Quotient.mk (I^2) (IdealModule.incl s I v)
  rw [← sub_eq_zero, ← sub_mul, ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Submodule.pow_succ I, Submodule.pow_one]
  exact Ideal.mul_mem_mul (difference_mem s t I h b) (IdealModule.incl_mem s I v)

/-- Right multiplication on I/I² depends only on the coefficient map modulo I. -/
theorem changeLayer_right (h : (Ideal.Quotient.mkₐ K I).comp s = (Ideal.Quotient.mkₐ K I).comp t)
    (b : Sᵐᵒᵖ) (x : FirstIdealLayer s I) : changeLayer s t I (b • x) = b • changeLayer s t I x := by
  obtain ⟨v,rfl⟩ := layerMap_surjective s I x
  apply IdealModule.incl_injective (squareCoeff t I) _
  change Ideal.Quotient.mk (I^2) (IdealModule.incl s I v) * Ideal.Quotient.mk (I^2) (s b.unop) =
    Ideal.Quotient.mk (I^2) (IdealModule.incl s I v) * Ideal.Quotient.mk (I^2) (t b.unop)
  rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Submodule.pow_succ I, Submodule.pow_one]
  exact Ideal.mul_mem_mul (IdealModule.incl_mem s I v) (difference_mem s t I h b.unop)

#print axioms canonicalLayerEquiv
#print axioms changeLayer_left
#print axioms changeLayer_right
end SpeciesPresentation
