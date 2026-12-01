import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.NoncommRing

open TensorProduct

namespace HochschildLift

variable {K S B C : Type*} [CommRing K] [Ring S] [Ring B] [Ring C]
  [Algebra K S] [Algebra K B] [Algebra K C]

variable (f : S →ₗ[K] B)

private def defect (x a : S) : B := f x * f a - f (x*a)

private def defectRight (a : S) : S →ₗ[K] B :=
  ((LinearMap.mul K B).flip (f a)).comp f - f.comp ((LinearMap.mul K S).flip a)

private def correction (a : S) : S ⊗[K] S →ₗ[K] B :=
  (LinearMap.mul' K B).comp (TensorProduct.map f (defectRight f a))

private theorem correction_tmul (x y a : S) :
    correction f a (x ⊗ₜ[K] y) = f x * defect f y a := rfl

private def correctionMap (e : S ⊗[K] S) : S →ₗ[K] B where
  toFun a := correction f a e
  map_add' a b := by
    induction e using TensorProduct.inductionOn with
    | tmul x y => simp [correction_tmul,defect,map_add,mul_add,mul_sub]; abel
    | add x y hx hy => simp only [map_add,hx,hy]; abel
  map_smul' c a := by
    induction e using TensorProduct.inductionOn with
    | tmul x y =>
      simp [correction_tmul, defect]
      rw [← smul_sub, mul_smul_comm]
    | add x y hx hy => simp only [map_add,hx,hy,smul_add]

variable (q : B →ₐ[K] C) (σ : S →ₐ[K] C) (hf : ∀ a, q (f a) = σ a)
include hf

private theorem defect_kernel (a b : S) : q (defect f a b) = 0 := by
  simp [defect,hf]

private theorem correction_kernel (e : S ⊗[K] S) (a : S) : q (correction f a e) = 0 := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [correction_tmul,defect_kernel f q σ hf]
  | add x y hx hy => simp [hx,hy]

variable (hI : ∀ x y : B, q x = 0 → q y = 0 → x*y = 0)
include hI

private theorem product_on_kernel (x y : S) (k : B) (hk : q k = 0) :
    f x * (f y * k) = f (x*y) * k := by
  have h := hI (defect f x y) k (defect_kernel f q σ hf x y) hk
  unfold defect at h
  rw [sub_mul, sub_eq_zero, mul_assoc] at h
  exact h

private theorem left_transport (e : S ⊗[K] S) (a b : S) :
    correction f b (((a ⊗ₜ[K] (1 : S))) * e) = f a * correction f b e := by
  induction e using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,correction_tmul]
    exact (product_on_kernel f q σ hf hI a x _ (defect_kernel f q σ hf y b)).symm
  | add x y hx hy => simp only [mul_add,map_add,hx,hy]

omit hf hI in
private theorem cocycle (y a b : S) :
    defect f (y*a) b + defect f y a * f b - defect f y (a*b) = f y * defect f a b := by
  unfold defect
  rw [mul_assoc y a b]
  noncomm_ring

private theorem defect_transport (e : S ⊗[K] S) (a b : S) :
    correction f b (e * ((1 : S) ⊗ₜ[K] a)) + correction f a e * f b - correction f (a*b) e =
      f (LinearMap.mul' K S e) * defect f a b := by
  induction e using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,correction_tmul,LinearMap.mul'_apply]
    rw [← product_on_kernel f q σ hf hI x y _ (defect_kernel f q σ hf a b), ← cocycle f y a b]
    noncomm_ring
  | add x y hx hy =>
    simp only [add_mul,map_add] at *
    rw [← hx, ← hy]
    abel

/-- A linear lift of the structure map from a separable algebra can be corrected to a
unital algebra map when the quotient map has square-zero kernel. -/
theorem squareZero_lift_of_linear (e : S ⊗[K] S) (he₁ : LinearMap.mul' K S e = 1)
    (he : ∀ a : S, (a ⊗ₜ[K] (1 : S)) * e = e * ((1 : S) ⊗ₜ[K] a)) :
    ∃ s : S →ₐ[K] B, q.comp s = σ := by
  let t := correctionMap f e
  let s := f - t
  have hqt a : q (t a) = 0 := correction_kernel f q σ hf e a
  have hqs a : q (s a) = σ a := by
    change q (f a - t a) = σ a
    rw [map_sub,hf,hqt,sub_zero]
  have hunit (k : B) (hk : q k = 0) : f 1 * k = k := by
    have h := hI (f 1 - 1) k (by simp [hf]) hk
    rwa [sub_mul,one_mul,sub_eq_zero] at h
  have hmul a b : s (a*b) = s a * s b := by
    have h := defect_transport f q σ hf hI e a b
    rw [← he a, left_transport f q σ hf hI, he₁, hunit _ (defect_kernel f q σ hf a b)] at h
    change f a * t b + t a * f b - t (a*b) = f a * f b - f (a*b) at h
    change f (a*b) - t (a*b) = (f a - t a) * (f b - t b)
    rw [sub_mul,mul_sub,mul_sub,hI _ _ (hqt a) (hqt b),sub_zero]
    have hh : f (a*b) = f a * f b - (f a * t b + t a * f b - t (a*b)) := by rw [h]; abel
    rw [hh]
    abel
  have hone : s 1 = 1 := by
    have hz := hI (1-s 1) (1-s 1) (by simp [hqs]) (by simp [hqs])
    have hi : s 1 * s 1 = s 1 := by simpa using (hmul 1 1).symm
    rw [sub_mul,one_mul,mul_sub,mul_one,hi,sub_self,sub_zero,sub_eq_zero] at hz
    exact hz.symm
  refine ⟨AlgHom.ofLinearMap s hone hmul, ?_⟩
  ext a
  exact hqs a

end HochschildLift
