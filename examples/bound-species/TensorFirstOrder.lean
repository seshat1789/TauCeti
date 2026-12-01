import Tensor
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace SpeciesTensor
open MulOpposite TrivSqZeroExt

variable (K S V : Type*) [Field K] [Ring S] [_root_.Algebra K S] [AddCommGroup V]
  [Module K V] [Module S V] [Module Sᵐᵒᵖ V]

def augmentation : Algebra K S V →ₐ[K] S :=
  lift (AlgHom.id K S) (0 : V →ₗ[K] S) (by simp) (by simp)

abbrev arrowIdeal := RingHom.ker (augmentation K S V).toRingHom

theorem arrow_mem (v : V) : arrow K S V v ∈ arrowIdeal K S V := by
  change augmentation K S V (arrow K S V v) = 0
  simp [augmentation]

variable [SMulCommClass S Sᵐᵒᵖ V] [IsScalarTower K S V] [IsScalarTower K Sᵐᵒᵖ V]

def firstOrder : Algebra K S V →ₐ[K] TrivSqZeroExt S V :=
  lift (inlAlgHom K S V) ((inrHom S V).restrictScalars K)
    (fun s v ↦ (inl_mul_inr s v).symm) (fun s v ↦ (inr_mul_inl s v).symm)

@[simp] theorem firstOrder_base (s : S) : firstOrder K S V (base K S V s) = inl s :=
  lift_base .. 

@[simp] theorem firstOrder_arrow (v : V) : firstOrder K S V (arrow K S V v) = inr v :=
  lift_arrow ..

theorem firstOrder_surjective : Function.Surjective (firstOrder K S V) := by
  intro x
  exact ⟨base K S V x.fst + arrow K S V x.snd, by apply TrivSqZeroExt.ext <;> simp⟩

private abbrev q := Ideal.Quotient.mkₐ K ((arrowIdeal K S V)^2)

omit [SMulCommClass S Sᵐᵒᵖ V] [IsScalarTower K S V] [IsScalarTower K Sᵐᵒᵖ V] in
private theorem arrow_pair (x y : V) : q K S V (arrow K S V x) * q K S V (arrow K S V y) = 0 := by
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Submodule.pow_succ (arrowIdeal K S V), Submodule.pow_one]
  exact Ideal.mul_mem_mul (arrow_mem K S V x) (arrow_mem K S V y)

private def fromFirst : TrivSqZeroExt S V →ₐ[K] (Algebra K S V ⧸ (arrowIdeal K S V)^2) :=
  TrivSqZeroExt.lift ((q K S V).comp (base K S V)) ((q K S V).toLinearMap.comp (arrow K S V))
    (arrow_pair K S V)
    (fun s v ↦ by change q K S V (arrow K S V (s • v)) = _; rw [arrow_left, map_mul]; rfl)
    (fun s v ↦ by change q K S V (arrow K S V (op s • v)) = _; rw [arrow_right, map_mul]; rfl)

private theorem fromFirst_comp : (fromFirst K S V).comp (firstOrder K S V) = q K S V := by
  apply hom_ext
  · intro s
    rw [AlgHom.comp_apply, firstOrder_base]
    change q K S V (base K S V s) + q K S V (arrow K S V 0) = _
    simp
  · intro v
    rw [AlgHom.comp_apply, firstOrder_arrow]
    change q K S V (base K S V 0) + q K S V (arrow K S V v) = _
    simp

theorem ker_firstOrder : RingHom.ker (firstOrder K S V).toRingHom = (arrowIdeal K S V)^2 := by
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q K S V x = 0
    rw [← fromFirst_comp, AlgHom.comp_apply, show firstOrder K S V x = 0 from hx, map_zero]
  · rw [Submodule.pow_succ (arrowIdeal K S V), Submodule.pow_one, Ideal.mul_le]
    have h : (fstHom K S V).comp (firstOrder K S V) = augmentation K S V := by
      apply hom_ext <;> intro x <;> simp [augmentation]
    intro x hx y hy
    have hfst (z : Algebra K S V) (hz : z ∈ arrowIdeal K S V) : (firstOrder K S V z).fst = 0 :=
      (AlgHom.congr_fun h z).trans hz
    change firstOrder K S V (x*y) = 0
    rw [map_mul]
    apply TrivSqZeroExt.ext <;> simp [hfst x hx, hfst y hy]

/-- The arrow-ideal square gives exactly the first-order trivial extension. -/
noncomputable def truncationEquiv : (Algebra K S V ⧸ (arrowIdeal K S V)^2) ≃ₐ[K] TrivSqZeroExt S V :=
  (Ideal.quotientEquivAlgOfEq K (ker_firstOrder K S V).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (firstOrder_surjective K S V))

#print axioms ker_firstOrder
end SpeciesTensor
