import Counterexample
import SquareZeroLift

/-! # The imperfect-field example prevents a separability element -/

open TensorProduct
namespace InseparableExample

theorem no_separability_element :
    ¬ ∃ e : residue param ⊗[Base] residue param, LinearMap.mul' Base _ e = 1 ∧
      ∀ a : residue param, (a ⊗ₜ[Base] (1 : residue param)) * e =
        e * ((1 : residue param) ⊗ₜ[Base] a) := by
  rintro ⟨e, he₁, he⟩
  obtain ⟨s, hs⟩ := HochschildLift.squareZero_lift_ker_sq e he₁ he
    (quotient param) (quotient_surjective param) (kernel_square_zero param) (AlgHom.id Base _)
  exact concrete_nonsplit ⟨s, fun x ↦ AlgHom.congr_fun hs x⟩

end InseparableExample
