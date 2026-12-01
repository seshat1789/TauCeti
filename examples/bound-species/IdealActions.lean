import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# A two-sided ideal as a bimodule along an algebra homomorphism

The map defining both actions need not have central image.
-/
namespace SpeciesPresentation
open MulOpposite
variable {K S A : Type*} [Field K] [Ring S] [Ring A] [Algebra K S] [Algebra K A]

/-- The ideal with its two actions obtained by restriction along the indicated map. -/
def IdealModule (_s : S →ₐ[K] A) (I : Ideal A) := ↥I

namespace IdealModule
variable (s : S →ₐ[K] A) (I : Ideal A)

instance : AddCommGroup (IdealModule s I) := inferInstanceAs (AddCommGroup ↥I)
instance : Module K (IdealModule s I) := inferInstanceAs (Module K ↥(I.restrictScalars K))

def incl : IdealModule s I →ₗ[K] A := (I.restrictScalars K).subtype

def ofMem (x : A) (hx : x ∈ I) : IdealModule s I := ⟨x,hx⟩

@[simp] theorem incl_ofMem (x : A) (hx : x ∈ I) : incl s I (ofMem s I x hx) = x := rfl

theorem incl_mem (x : IdealModule s I) : incl s I x ∈ I := x.property
theorem incl_injective : Function.Injective (incl s I) := Subtype.val_injective

instance : Module S (IdealModule s I) := Module.compHom ↥I s.toRingHom

@[simp] theorem incl_left (a : S) (x : IdealModule s I) : incl s I (a • x) = s a * incl s I x := rfl

instance : IsScalarTower K S (IdealModule s I) where
  smul_assoc k a x := incl_injective s I (by simp)

variable [I.IsTwoSided]

instance : Module Sᵐᵒᵖ (IdealModule s I) where
  smul a x := ofMem s I (incl s I x * s a.unop) (I.mul_mem_right _ (incl_mem s I x))
  one_smul x := incl_injective s I (by change incl s I x * s 1 = incl s I x; simp)
  mul_smul a b x := incl_injective s I (by
    change incl s I x * s (b.unop * a.unop) = (incl s I x * s b.unop) * s a.unop
    rw [map_mul,mul_assoc])
  smul_zero a := incl_injective s I (by change (0:A) * _ = 0; rw [zero_mul])
  smul_add a x y := incl_injective s I (by
    change (incl s I x + incl s I y) * s a.unop = incl s I x * s a.unop + incl s I y * s a.unop
    rw [add_mul])
  add_smul a b x := incl_injective s I (by change _ * s (a.unop+b.unop) = _ * _ + _ * _; rw [map_add,mul_add])
  zero_smul x := incl_injective s I (by change _ * s 0 = 0; rw [map_zero,mul_zero])

@[simp] theorem incl_right (a : Sᵐᵒᵖ) (x : IdealModule s I) :
    incl s I (a • x) = incl s I x * s a.unop := rfl

instance : IsScalarTower K Sᵐᵒᵖ (IdealModule s I) where
  smul_assoc k a x := incl_injective s I (by simp)

instance : SMulCommClass S Sᵐᵒᵖ (IdealModule s I) where
  smul_comm a b x := incl_injective s I (by simp [mul_assoc])

instance : SMulCommClass K Sᵐᵒᵖ (IdealModule s I) where
  smul_comm k a x := incl_injective s I (by simp)

end IdealModule
end SpeciesPresentation
