import TensorFirstOrder
import TriangularCorners

open scoped QuadraticTriangular
open QuadraticTriangular
namespace SpeciesTensor

variable (K L : Type*) [Field K] [Field L] [_root_.Algebra K L]

/-- In a two-vertex species with one directed arrow space, two arrows cannot compose. -/
theorem triangular_arrow_mul (x y : L) :
    arrow K (K × L) L x * arrow K (K × L) L y = 0 := by
  let e : K × L := (1,0)
  have hl : base K (K × L) L e * arrow K (K × L) L y = arrow K (K × L) L y := by
    rw [← arrow_left]
    simp [e]
  have hr : arrow K (K × L) L x * base K (K × L) L e = 0 := by
    rw [← arrow_right]
    simp [e]
  calc
    _ = arrow K (K × L) L x * (base K (K × L) L e * arrow K (K × L) L y) := by rw [hl]
    _ = 0 := by rw [← mul_assoc, hr, zero_mul]

private def triangularInverse : Triangular K L →ₐ[K] Algebra K (K × L) L :=
  TrivSqZeroExt.lift (base K (K × L) L) (arrow K (K × L) L) (triangular_arrow_mul K L)
    (arrow_left K (K × L) L) (arrow_right K (K × L) L)

private theorem triangular_leftInverse :
    (triangularInverse K L).comp (firstOrder K (K × L) L) = AlgHom.id K _ := by
  apply hom_ext
  · intro s
    rw [AlgHom.comp_apply, firstOrder_base]
    change base K (K × L) L s + arrow K (K × L) L 0 = base K (K × L) L s
    simp
  · intro v
    rw [AlgHom.comp_apply, firstOrder_arrow]
    change base K (K × L) L 0 + arrow K (K × L) L v = arrow K (K × L) L v
    simp

/-- The untruncated relative tensor algebra is the upper triangular algebra. -/
noncomputable def tensorTriangularEquiv : Algebra K (K × L) L ≃ₐ[K] Triangular K L :=
  AlgEquiv.ofBijective (firstOrder K (K × L) L)
    ⟨Function.LeftInverse.injective (f := firstOrder K (K × L) L) (g := triangularInverse K L)
      (AlgHom.congr_fun (triangular_leftInverse K L)), firstOrder_surjective K (K × L) L⟩

@[simp] theorem tensorTriangularEquiv_base (s : K × L) :
    tensorTriangularEquiv K L (base K (K × L) L s) = entry K L s.1 0 s.2 :=
  firstOrder_base ..

@[simp] theorem tensorTriangularEquiv_arrow (v : L) :
    tensorTriangularEquiv K L (arrow K (K × L) L v) = entry K L 0 v 0 :=
  firstOrder_arrow ..

theorem triangular_arrowIdeal_sq : (arrowIdeal K (K × L) L)^2 = ⊥ := by
  rw [← ker_firstOrder]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (tensorTriangularEquiv K L).injective

#print axioms triangular_arrowIdeal_sq
#print axioms tensorTriangularEquiv
end SpeciesTensor
