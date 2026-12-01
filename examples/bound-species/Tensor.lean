import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.LinearAlgebra.Prod

namespace SpeciesTensor
open MulOpposite
variable (K S V : Type*) [Field K] [Ring S] [_root_.Algebra K S] [AddCommGroup V] [Module K V]
  [Module S V] [Module Sᵐᵒᵖ V]

private abbrev rawBase (s : S) := TensorAlgebra.ι K (s, (0 : V))
private abbrev rawArrow (v : V) := TensorAlgebra.ι K ((0 : S), v)

/-- The relative tensor relations, in the ordinary tensor algebra on the sum of generators. -/
inductive Rel : TensorAlgebra K (S × V) → TensorAlgebra K (S × V) → Prop
  | unit : Rel (rawBase K S V 1) 1
  | mul (s t : S) : Rel (rawBase K S V (s*t)) (rawBase K S V s * rawBase K S V t)
  | left (s : S) (v : V) : Rel (rawArrow K S V (s • v)) (rawBase K S V s * rawArrow K S V v)
  | right (s : S) (v : V) : Rel (rawArrow K S V (op s • v)) (rawArrow K S V v * rawBase K S V s)

abbrev Algebra := RingQuot (Rel K S V)

private abbrev proj := RingQuot.mkAlgHom K (Rel K S V)

def arrow : V →ₗ[K] Algebra K S V :=
  (proj K S V).toLinearMap ∘ₗ TensorAlgebra.ι K ∘ₗ LinearMap.inr K S V

def base : S →ₐ[K] Algebra K S V :=
  AlgHom.ofLinearMap ((proj K S V).toLinearMap ∘ₗ TensorAlgebra.ι K ∘ₗ LinearMap.inl K S V)
    ((RingQuot.mkAlgHom_rel K (Rel.unit (K:=K) (S:=S) (V:=V))).trans (map_one _))
    (fun s t ↦ (RingQuot.mkAlgHom_rel K (Rel.mul (K:=K) (V:=V) s t)).trans (map_mul _ _ _))

theorem arrow_left (s : S) (v : V) : arrow K S V (s • v) = base K S V s * arrow K S V v :=
  (RingQuot.mkAlgHom_rel K (Rel.left (K:=K) s v)).trans (map_mul _ _ _)

theorem arrow_right (s : S) (v : V) : arrow K S V (op s • v) = arrow K S V v * base K S V s :=
  (RingQuot.mkAlgHom_rel K (Rel.right (K:=K) s v)).trans (map_mul _ _ _)

variable {K S V} {B : Type*} [Ring B] [_root_.Algebra K B]
variable (σ : S →ₐ[K] B) (v : V →ₗ[K] B)
  (hl : ∀ s x, v (s • x) = σ s * v x) (hr : ∀ s x, v (op s • x) = v x * σ s)

/-- Extend an algebra map on the base and a compatible linear map on the arrows. -/
def lift : Algebra K S V →ₐ[K] B :=
  RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K (σ.toLinearMap.coprod v), by
    intro x y h
    cases h <;> simp [rawBase, rawArrow, LinearMap.coprod_apply, hl, hr]⟩

@[simp] theorem lift_base (s : S) : lift σ v hl hr (base K S V s) = σ s := by
  change TensorAlgebra.lift K (σ.toLinearMap.coprod v) (TensorAlgebra.ι K (s, (0 : V))) = _
  simp [LinearMap.coprod_apply]

@[simp] theorem lift_arrow (x : V) : lift σ v hl hr (arrow K S V x) = v x := by
  change TensorAlgebra.lift K (σ.toLinearMap.coprod v) (TensorAlgebra.ι K ((0 : S), x)) = _
  simp [LinearMap.coprod_apply]

theorem hom_ext {f g : Algebra K S V →ₐ[K] B}
    (hs : ∀ s, f (base K S V s) = g (base K S V s))
    (hv : ∀ x, f (arrow K S V x) = g (arrow K S V x)) : f = g := by
  apply RingQuot.ringQuot_ext' K
  apply TensorAlgebra.hom_ext
  apply LinearMap.ext
  rintro ⟨s,x⟩
  have h : (s,x) = (s,(0 : V)) + (0,x) := by simp
  change f (proj K S V (TensorAlgebra.ι K (s,x))) = g (proj K S V (TensorAlgebra.ι K (s,x)))
  rw [h]
  simp only [map_add]
  exact congrArg₂ (· + ·) (hs s) (hv x)

end SpeciesTensor
