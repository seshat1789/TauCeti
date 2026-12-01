import CompleteLifting
import SquareZeroLift

/-! # A separability element gives sections of complete target algebras -/

namespace HochschildLift

universe u v
open TensorProduct
variable {K : Type v} [Field K] {B A : Type u} [Ring B] [Ring A] [Algebra K B] [Algebra K A]

theorem section_of_separable_complete_kernel (e : B ⊗[K] B) (h₁ : LinearMap.mul' K B e = 1)
    (he : ∀ b : B, (b ⊗ₜ[K] 1) * e = e * (1 ⊗ₜ[K] b))
    (q : A →ₐ[K] B) (hq : Function.Surjective q)
    (hc : CompletePowerQuotients K (RingHom.ker q.toRingHom)) :
    ∃ F : B →ₐ[K] A, q.comp F = AlgHom.id K B := by
  apply section_of_complete_kernel _ q hq hc
  intro X Y _ _ _ _ p hp hsq f
  exact squareZero_lift_ker_sq e h₁ he p hp hsq f

end HochschildLift
