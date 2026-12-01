import TauCeti.RingTheory.SeparabilityIdempotent
import Mathlib.LinearAlgebra.Pi

open TensorProduct
namespace HochschildLift

variable {K A B : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [Semiring B] [Algebra K B]

theorem separability_transport (F : A ≃ₐ[K] B) {e : A ⊗[K] A}
    (h : TauCeti.IsSeparabilityIdempotent K A e) :
    TauCeti.IsSeparabilityIdempotent K B (Algebra.TensorProduct.map F.toAlgHom F.toAlgHom e) := by
  let T := Algebra.TensorProduct.map F.toAlgHom F.toAlgHom
  have hm (z : A ⊗[K] A) : LinearMap.mul' K B (T z) = F (LinearMap.mul' K A z) := by
    induction z using TensorProduct.inductionOn with

    | tmul a b => simp [T]
    | add x y hx hy => simp [map_add, hx, hy]
  refine ⟨(hm e).trans (by rw [h.mul'_eq_one, map_one]), ?_⟩
  intro b
  simpa [T] using congrArg T (h.tmul_one_mul_eq_mul_one_tmul (F.symm b))

section Pi
variable {ι : Type*} [DecidableEq ι] {D : ι → Type*}
  [∀ i, Semiring (D i)] [∀ i, Algebra K (D i)]

private def block (i : ι) := TensorProduct.map (LinearMap.single K D i) (LinearMap.single K D i)

private theorem block_mul (i : ι) (z : D i ⊗[K] D i) :
    LinearMap.mul' K (∀ i, D i) (block i z) = Pi.single i (LinearMap.mul' K (D i) z) := by
  induction z using TensorProduct.inductionOn with

  | tmul a b => simp [block, ← Pi.single_mul_left]
  | add x y hx hy => simp [map_add, hx, hy, Pi.single_add]

private theorem block_left (i : ι) (a : ∀ i, D i) (z : D i ⊗[K] D i) :
    (a ⊗ₜ[K] 1) * block i z = block i (((a i) ⊗ₜ[K] 1) * z) := by
  induction z using TensorProduct.inductionOn with

  | tmul x y => simp [block, Algebra.TensorProduct.tmul_mul_tmul, Pi.single_mul_right]
  | add x y hx hy => simp [mul_add, hx, hy]

private theorem block_right (i : ι) (a : ∀ i, D i) (z : D i ⊗[K] D i) :
    block i z * (1 ⊗ₜ[K] a) = block i (z * (1 ⊗ₜ[K] a i)) := by
  induction z using TensorProduct.inductionOn with

  | tmul x y => simp [block, Algebra.TensorProduct.tmul_mul_tmul, Pi.single_mul_left]
  | add x y hx hy => simp [add_mul, hx, hy]

theorem separability_pi [Fintype ι] (e : ∀ i, D i ⊗[K] D i)
    (h : ∀ i, TauCeti.IsSeparabilityIdempotent K (D i) (e i)) :
    ∃ z, TauCeti.IsSeparabilityIdempotent K (∀ i, D i) z := by
  refine ⟨∑ i, block i (e i), ?_, fun a ↦ ?_⟩
  · ext j
    simp [block_mul, (h _).mul'_eq_one, Finset.sum_apply]
  · simp only [Finset.mul_sum, Finset.sum_mul, block_left, block_right,
      (h _).tmul_one_mul_eq_mul_one_tmul]

end Pi
/-- Every finite product of matrix algebras admits a separability element; a matrix
block with empty index is the zero algebra, so it is allowed as well. -/
theorem separability_matrix_product (K : Type*) [CommSemiring K] {ι : Type*} [Finite ι]
    (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] :
    ∃ e, TauCeti.IsSeparabilityIdempotent K (∀ i, Matrix (d i) (d i) K) e := by
  classical
  let := Fintype.ofFinite ι
  have h (i : ι) : ∃ e, TauCeti.IsSeparabilityIdempotent K (Matrix (d i) (d i) K) e := by
    cases isEmpty_or_nonempty (d i) with
    | inl he =>
      refine ⟨0, ?_, fun _ ↦ by simp⟩
      ext j
      exact he.false j |>.elim
    | inr he => exact ⟨_, TauCeti.isSeparabilityIdempotent_matrix_sum_single K he.some⟩
  choose e he using h
  exact separability_pi e he

end HochschildLift
