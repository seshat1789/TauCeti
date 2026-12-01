import TauCeti.RingTheory.SeparabilityIdempotent
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

open TensorProduct MulOpposite

namespace HochschildLift

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private def envelope : A ⊗[K] A ≃ₗ[K] A ⊗[K] Aᵐᵒᵖ :=
  TensorProduct.congr (LinearEquiv.refl K A) (opLinearEquiv K)

private theorem envelope_eval (e : A ⊗[K] A) :
    AlgHom.mulLeftRight K A (envelope e) 1 = LinearMap.mul' K A e := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [envelope]
  | add x y hx hy => simp [hx, hy]

private theorem envelope_left (a : A) (e : A ⊗[K] A) :
    envelope ((a ⊗ₜ[K] (1 : A)) * e) = (a ⊗ₜ[K] (1 : Aᵐᵒᵖ)) * envelope e := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [envelope, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [mul_add,hx,hy]

private theorem envelope_right (a : A) (e : A ⊗[K] A) :
    envelope (e * ((1 : A) ⊗ₜ[K] a)) = ((1 : A) ⊗ₜ[K] op a) * envelope e := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [envelope, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [add_mul,mul_add,hx,hy]

/-- Pull a scalar-valued projection fixing the unit back through the enveloping algebra. -/
theorem exists_separabilityIdempotent_of_envelope [Nontrivial A]
    (h : Function.Bijective (AlgHom.mulLeftRight K A)) :
    ∃ e, TauCeti.IsSeparabilityIdempotent K A e := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:A) ≠ 0)
  let p := (Algebra.linearMap K A).comp f
  obtain ⟨t,ht⟩ := h.surjective p
  let e : A ⊗[K] A := envelope.symm t
  have he : AlgHom.mulLeftRight K A (envelope e) = p := by simpa [e] using ht
  refine ⟨e, ⟨?_,fun a => ?_⟩⟩
  · rw [← envelope_eval,he]
    change algebraMap K A (f 1) = 1
    rw [hf,map_one]
  · apply envelope.injective
    rw [envelope_left,envelope_right]
    apply h.injective
    rw [map_mul,map_mul, he]
    ext x
    simp only [mul_apply_eq_comp]
    simp only [AlgHom.mulLeftRight_apply, unop_one, mul_one, one_mul, unop_op]
    exact (Algebra.commutes (f x) a).symm

end HochschildLift


