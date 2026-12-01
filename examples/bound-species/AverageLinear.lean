import TauCeti.RingTheory.SeparabilityIdempotent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Tower

open TensorProduct

namespace SpeciesPresentation

variable {K S M N : Type*} [CommRing K] [Ring S] [Algebra K S]
  [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]

variable (ρ : S →ₐ[K] Module.End K M) (τ : S →ₐ[K] Module.End K N) (f : M →ₗ[K] N)

/-- Average a linear map by a tensor acting on the two sides. -/
def average : (S ⊗[K] S) →ₗ[K] (M →ₗ[K] N) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun x y => (τ x).comp (f.comp (ρ y)))
    (by intro a b c; ext m; simp)
    (by intro a b c; ext m; simp)
    (by intro a b c; ext m; simp)
    (by intro a b c; ext m; simp))

@[simp] theorem average_tmul (x y : S) (m : M) :
    average ρ τ f (x ⊗ₜ[K] y) m = τ x (f (ρ y m)) := rfl

private theorem average_left (a : S) (e : S ⊗[K] S) (m : M) :
    average ρ τ f ((a ⊗ₜ[K] 1) * e) m = τ a (average ρ τ f e m) := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_apply_eq_comp]
  | add x y hx hy => simp [mul_add,hx,hy]

private theorem average_right (a : S) (e : S ⊗[K] S) (m : M) :
    average ρ τ f (e * (1 ⊗ₜ[K] a)) m = average ρ τ f e (ρ a m) := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_apply_eq_comp]
  | add x y hx hy => simp [add_mul,hx,hy]

theorem average_equivariant {e : S ⊗[K] S} (he : TauCeti.IsSeparabilityIdempotent K S e)
    (a : S) (m : M) : average ρ τ f e (ρ a m) = τ a (average ρ τ f e m) := by
  rw [← average_right, ← he.tmul_one_mul_eq_mul_one_tmul, average_left]

theorem average_section (q : N →ₗ[K] M) (hq : ∀ a n, q (τ a n) = ρ a (q n))
    (hf : ∀ m, q (f m) = m) {e : S ⊗[K] S} (he : TauCeti.IsSeparabilityIdempotent K S e)
    (m : M) : q (average ρ τ f e m) = m := by
  suffices H : ∀ z : S ⊗[K] S, q (average ρ τ f z m) = ρ (LinearMap.mul' K S z) m by
    simpa [he.mul'_eq_one] using H e
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [hq,hf,mul_apply_eq_comp]
  | add x y hx hy => simp [hx,hy]

theorem average_preserves_commuting (u : Module.End K M) (v : Module.End K N)
    (hu : ∀ a m, ρ a (u m) = u (ρ a m)) (hv : ∀ a n, τ a (v n) = v (τ a n))
    (hf : ∀ m, f (u m) = v (f m)) (e : S ⊗[K] S) (m : M) :
    average ρ τ f e (u m) = v (average ρ τ f e m) := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [hu,hf,hv]
  | add x y hx hy => simp [hx,hy]

end SpeciesPresentation
