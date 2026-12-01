import IdealActions

/-!
# The first layer of a two-sided ideal

Realize I/I² as the kernel of A/I² → A/I. The construction carries both
actions of a coefficient algebra S through any specified algebra map S → A.
-/
namespace SpeciesPresentation
open MulOpposite
variable {K S A : Type*} [Field K] [Ring S] [Ring A] [Algebra K S] [Algebra K A]
variable (s : S →ₐ[K] A) (I : Ideal A) [I.IsTwoSided]

def squareDown : (A ⧸ I^2) →ₐ[K] A ⧸ I :=
  Ideal.Quotient.factorₐ K (by simpa only [Submodule.pow_one] using
    (Ideal.pow_le_pow_right (I := I) (show 1 ≤ 2 by decide)))

def squareCoeff : S →ₐ[K] (A ⧸ I^2) := (Ideal.Quotient.mkₐ K (I^2)).comp s

abbrev FirstIdealLayer := IdealModule (squareCoeff s I) (RingHom.ker (squareDown (K := K) I).toRingHom)

abbrev layerIncl := IdealModule.incl (squareCoeff s I) (RingHom.ker (squareDown (K := K) I).toRingHom)

def layerMap : IdealModule s I →ₗ[K] FirstIdealLayer s I where
  toFun x := IdealModule.ofMem _ _ (Ideal.Quotient.mk (I^2) (IdealModule.incl s I x))
    (show Ideal.Quotient.mk I (IdealModule.incl s I x) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (IdealModule.incl_mem s I x))
  map_add' x y := IdealModule.incl_injective _ _ (by
    change Ideal.Quotient.mk (I^2) (_ + _) = _ + _
    rw [map_add]
    rfl)
  map_smul' k x := IdealModule.incl_injective _ _ (by
    change Ideal.Quotient.mkₐ K (I^2) (k • _) = k • _
    rw [map_smul]
    rfl)

@[simp] theorem layerIncl_map (x : IdealModule s I) :
    layerIncl s I (layerMap s I x) = Ideal.Quotient.mk (I^2) (IdealModule.incl s I x) := rfl

theorem layerMap_surjective : Function.Surjective (layerMap s I) := by
  intro y
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (layerIncl s I y)
  have hzero := IdealModule.incl_mem (squareCoeff s I) (RingHom.ker (squareDown (K := K) I).toRingHom) y
  change squareDown (K := K) I (layerIncl s I y) = 0 at hzero
  rw [← ha] at hzero
  exact ⟨IdealModule.ofMem s I a (Ideal.Quotient.eq_zero_iff_mem.mp hzero),
    IdealModule.incl_injective _ _ ha⟩

theorem layerMap_left (b : S) (x : IdealModule s I) :
    layerMap s I (b • x) = b • layerMap s I x := by
  apply IdealModule.incl_injective (squareCoeff s I) _
  change Ideal.Quotient.mk (I^2) (s b * IdealModule.incl s I x) = _ * _
  rw [map_mul]
  rfl

theorem layerMap_right (b : Sᵐᵒᵖ) (x : IdealModule s I) :
    layerMap s I (b • x) = b • layerMap s I x := by
  apply IdealModule.incl_injective (squareCoeff s I) _
  change Ideal.Quotient.mk (I^2) (IdealModule.incl s I x * s b.unop) = _ * _
  rw [map_mul]
  rfl

theorem layerIncl_mul (x y : FirstIdealLayer s I) : layerIncl s I x * layerIncl s I y = 0 := by
  obtain ⟨a,rfl⟩ := layerMap_surjective s I x
  obtain ⟨b,rfl⟩ := layerMap_surjective s I y
  rw [layerIncl_map,layerIncl_map,← map_mul,Ideal.Quotient.eq_zero_iff_mem,Submodule.pow_succ,Submodule.pow_one]
  exact Ideal.mul_mem_mul (IdealModule.incl_mem s I a) (IdealModule.incl_mem s I b)

end SpeciesPresentation
