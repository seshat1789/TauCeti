import NilpotentLifting
import SquareZeroLift

open HochschildLift

universe u
variable {K S A B : Type u} [Field K] [Ring S] [Ring A] [Ring B]
  [Algebra K S] [Algebra K A] [Algebra K B]
open scoped TensorProduct

example (e : S ⊗[K] S) (h₁ : LinearMap.mul' K S e = 1)
    (he : ∀ a : S, (a ⊗ₜ[K] 1) * e = e * (1 ⊗ₜ[K] a))
    (q : A →ₐ[K] B) (hq : Function.Surjective q)
    (hk : (RingHom.ker q.toRingHom)^3 = ⊥) (σ : S →ₐ[K] B) :
    ∃ t : S →ₐ[K] A, q.comp t = σ := by
  apply lift_of_nilpotent_kernel _ q hq ⟨3,hk⟩ σ
  intro X Y _ _ _ _ p hp hsq f
  exact squareZero_lift_ker_sq e h₁ he p hp hsq f

#print axioms HochschildLift.square_zero_pow_transition
#print axioms HochschildLift.lift_of_nilpotent_kernel
