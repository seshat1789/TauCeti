import AverageBimodule
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Quotient.Basic

open TensorProduct MulOpposite

namespace SpeciesPresentation

variable {K S M N : Type*} [Field K] [Ring S] [Algebra K S]
  [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]

/-- A surjective equivariant map for commuting left and right representations of a
separable algebra has a simultaneous equivariant section. -/
theorem exists_equivariant_section {e : S ⊗[K] S} (he : TauCeti.IsSeparabilityIdempotent K S e)
    (l : S →ₐ[K] Module.End K M) (l' : S →ₐ[K] Module.End K N)
    (r : Sᵐᵒᵖ →ₐ[K] Module.End K M) (r' : Sᵐᵒᵖ →ₐ[K] Module.End K N)
    (hc : ∀ a b m, r b (l a m) = l a (r b m)) (hc' : ∀ a b n, r' b (l' a n) = l' a (r' b n))
    (q : N →ₗ[K] M) (hq : Function.Surjective q)
    (hqL : ∀ a n, q (l' a n) = l a (q n)) (hqR : ∀ a n, q (r' a n) = r a (q n)) :
    ∃ s : M →ₗ[K] N, (∀ m, q (s m) = m) ∧ (∀ a m, s (l a m) = l' a (s m)) ∧
        ∀ a m, s (r a m) = r' a (s m) := by
  obtain ⟨f,hf⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let g := average l l' f e
  have hg := average_section l l' f q hqL (fun m => LinearMap.congr_fun hf m) he
  let z := oppositeTensor e
  have hz := separability_opposite he
  refine ⟨average r r' g z, average_section r r' g q hqR hg hz, ?_, average_equivariant r r' g hz⟩
  intro a
  exact average_preserves_commuting r r' g (l a) (l' a) (hc a) (hc' a)
    (average_equivariant l l' f he a) z

variable (P : Submodule K M)
variable {T : Type*} [Ring T] [Algebra K T] (ρ : T →ₐ[K] Module.End K M)
variable (hP : ∀ a, ∀ x ∈ P, ρ a x ∈ P)

/-- The representation induced on the quotient by an invariant subspace. -/
def quotientAction : T →ₐ[K] Module.End K (M ⧸ P) where
  toFun a := P.mapQ P (ρ a) (hP a)
  map_zero' := by ext x; simp
  map_one' := by ext x; simp
  map_add' a b := by ext x; simp
  map_mul' a b := by ext x; simp [mul_apply_eq_comp]
  commutes' a := by ext x; simp

@[simp] theorem quotientAction_mk (a : T) (x : M) :
    quotientAction P ρ hP a (P.mkQ x) = P.mkQ (ρ a x) := rfl

variable (l : S →ₐ[K] Module.End K M) (r : Sᵐᵒᵖ →ₐ[K] Module.End K M)

/-- Split a quotient by a stable subspace. All equivariance identities are expressed
on representatives, so consumers need only supply the two actions on the ambient space. -/
theorem exists_quotient_section {e : S ⊗[K] S} (he : TauCeti.IsSeparabilityIdempotent K S e)
    (hc : ∀ a b m, r b (l a m) = l a (r b m))
    (hl : ∀ a, ∀ x ∈ P, l a x ∈ P) (hr : ∀ b, ∀ x ∈ P, r b x ∈ P) :
    ∃ s : (M ⧸ P) →ₗ[K] M, (∀ x, P.mkQ (s x) = x) ∧
      (∀ a m, s (P.mkQ (l a m)) = l a (s (P.mkQ m))) ∧
        ∀ b m, s (P.mkQ (r b m)) = r b (s (P.mkQ m)) := by
  have hcomm a b (x : M ⧸ P) :
      quotientAction P r hr b (quotientAction P l hl a x) =
        quotientAction P l hl a (quotientAction P r hr b x) := by
    obtain ⟨m,rfl⟩ := P.mkQ_surjective x
    exact congrArg P.mkQ (hc a b m)
  obtain ⟨s,hs,hsL,hsR⟩ := exists_equivariant_section he (quotientAction P l hl) l
    (quotientAction P r hr) r hcomm hc P.mkQ P.mkQ_surjective (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨s,hs,fun a m => hsL a (P.mkQ m),fun b m => hsR b (P.mkQ m)⟩

end SpeciesPresentation

