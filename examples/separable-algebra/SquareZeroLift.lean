import SquareZeroCorrection
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Module.Projective

open TensorProduct

namespace HochschildLift

variable {K S B C : Type*} [Field K] [Ring S] [Ring B] [Ring C]
  [Algebra K S] [Algebra K B] [Algebra K C]

/-- Over a field the ambient linear lift needed by the square-zero correction always exists. -/
theorem squareZero_lift (e : S ⊗[K] S) (he₁ : LinearMap.mul' K S e = 1)
    (he : ∀ a : S, (a ⊗ₜ[K] (1 : S)) * e = e * ((1 : S) ⊗ₜ[K] a))
    (q : B →ₐ[K] C) (hq : Function.Surjective q)
    (hI : ∀ x y : B, q x = 0 → q y = 0 → x*y = 0) (σ : S →ₐ[K] C) :
    ∃ s : S →ₐ[K] B, q.comp s = σ := by
  obtain ⟨l,hl⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let f := l.comp σ.toLinearMap
  have hf a : q (f a) = σ a := LinearMap.congr_fun hl (σ a)
  exact squareZero_lift_of_linear f q σ hf hI e he₁ he

/-- A homomorphism from a separable algebra lifts across a surjective unital algebra
homomorphism whose kernel ideal has square zero. -/
theorem squareZero_lift_ker_sq (e : S ⊗[K] S) (he₁ : LinearMap.mul' K S e = 1)
    (he : ∀ a : S, (a ⊗ₜ[K] (1 : S)) * e = e * ((1 : S) ⊗ₜ[K] a))
    (q : B →ₐ[K] C) (hq : Function.Surjective q)
    (hsq : (RingHom.ker q.toRingHom)^2 = ⊥) (σ : S →ₐ[K] C) :
    ∃ s : S →ₐ[K] B, q.comp s = σ := by
  apply squareZero_lift e he₁ he q hq _ σ
  intro x y hx hy
  let I := RingHom.ker q.toRingHom
  have h : x*y ∈ I*I := Ideal.mul_mem_mul (show x ∈ I from hx) (show y ∈ I from hy)
  have hs : I * I = ⊥ := by
    change I^(1+1) = ⊥ at hsq
    rw [Submodule.pow_succ, Submodule.pow_one] at hsq
    exact hsq
  rw [hs] at h
  exact h

end HochschildLift
