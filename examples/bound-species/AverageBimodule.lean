import AverageLinear

open TensorProduct MulOpposite

namespace SpeciesPresentation

variable {K S : Type*} [CommRing K] [Ring S] [Algebra K S]

/-- Reverse tensor factors and pass to the opposite algebra. -/
def oppositeTensor : S ⊗[K] S ≃ₗ[K] Sᵐᵒᵖ ⊗[K] Sᵐᵒᵖ :=
  (TensorProduct.comm K S S).trans (TensorProduct.congr (opLinearEquiv K) (opLinearEquiv K))

@[simp] theorem oppositeTensor_tmul (x y : S) :
    oppositeTensor (x ⊗ₜ[K] y) = op y ⊗ₜ[K] op x := rfl

theorem separability_opposite {e : S ⊗[K] S} (he : TauCeti.IsSeparabilityIdempotent K S e) :
    TauCeti.IsSeparabilityIdempotent K Sᵐᵒᵖ (oppositeTensor e) where
  mul'_eq_one := by
    suffices h : ∀ z : S ⊗[K] S, LinearMap.mul' K Sᵐᵒᵖ (oppositeTensor z) = op (LinearMap.mul' K S z) by
      simpa [he.mul'_eq_one] using h e
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => simp [hx,hy]
  tmul_one_mul_eq_mul_one_tmul a := by
    have hl (z : S ⊗[K] S) :
        oppositeTensor (z * (1 ⊗ₜ[K] a.unop)) = (a ⊗ₜ[K] 1) * oppositeTensor z := by
      induction z using TensorProduct.inductionOn with
      | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => simp [mul_add,add_mul,hx,hy]
    have hr (z : S ⊗[K] S) :
        oppositeTensor ((a.unop ⊗ₜ[K] 1) * z) = oppositeTensor z * (1 ⊗ₜ[K] a) := by
      induction z using TensorProduct.inductionOn with
      | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => simp [mul_add,add_mul,hx,hy]
    rw [← hl, ← hr, he.tmul_one_mul_eq_mul_one_tmul]

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
  [Module S M] [Module S N] [Module Sᵐᵒᵖ M] [Module Sᵐᵒᵖ N]
  [IsScalarTower K S M] [IsScalarTower K S N] [IsScalarTower K Sᵐᵒᵖ M] [IsScalarTower K Sᵐᵒᵖ N]
  [SMulCommClass S Sᵐᵒᵖ M] [SMulCommClass S Sᵐᵒᵖ N]

/-- A linear section of a bimodule map can be replaced by one respecting both actions. -/
theorem exists_bimodule_section_of_linear {e : S ⊗[K] S} (he : TauCeti.IsSeparabilityIdempotent K S e)
    (q : N →ₗ[K] M) (hqL : ∀ (a : S) n, q (a • n) = a • q n)
    (hqR : ∀ (a : Sᵐᵒᵖ) n, q (a • n) = a • q n)
    (f : M →ₗ[K] N) (hf : ∀ m, q (f m) = m) :
    ∃ s : M →ₗ[K] N, (∀ m, q (s m) = m) ∧ (∀ (a : S) m, s (a • m) = a • s m) ∧
        ∀ (a : Sᵐᵒᵖ) m, s (a • m) = a • s m := by
  let l := Algebra.lsmul K K M (A := S)
  let l' := Algebra.lsmul K K N (A := S)
  let r := Algebra.lsmul K K M (A := Sᵐᵒᵖ)
  let r' := Algebra.lsmul K K N (A := Sᵐᵒᵖ)
  let g := average l l' f e
  have hg := average_section l l' f q hqL hf he
  let z := oppositeTensor e
  have hz := separability_opposite he
  refine ⟨average r r' g z, average_section r r' g q hqR hg hz, ?_, average_equivariant r r' g hz⟩
  intro a
  exact average_preserves_commuting r r' g (l a) (l' a)
    (fun b m => smul_comm a b m |>.symm) (fun b n => smul_comm a b n |>.symm)
    (average_equivariant l l' f he a) z

end SpeciesPresentation
