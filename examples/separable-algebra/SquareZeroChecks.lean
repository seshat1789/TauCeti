import SquareZeroLift
import Mathlib.Algebra.TrivSqZeroExt.Basic

open TensorProduct

namespace HochschildLiftTest

abbrev D := TrivSqZeroExt ℚ ℚ
def f : ℚ →ₗ[ℚ] D where
  toFun a := (a,a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

example : f 1 ≠ 1 := fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)

def q := TrivSqZeroExt.fstHom ℚ ℚ ℚ

private theorem kernel_product (x y : D) (hx : q x = 0) (hy : q y = 0) : x*y = 0 := by
  change x.fst = 0 at hx
  change y.fst = 0 at hy
  ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hx, hy]

example : ∃ s : ℚ →ₐ[ℚ] D, q.comp s = AlgHom.id ℚ ℚ ∧ ∀ a : ℚ, s a = (a,0) := by
  obtain ⟨s,hs⟩ := HochschildLift.squareZero_lift_of_linear f q (AlgHom.id ℚ ℚ)
    (fun _ => rfl) kernel_product ((1:ℚ) ⊗ₜ[ℚ] (1:ℚ)) (by simp) (by
      intro a
      simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      simpa using (TensorProduct.smul_tmul (R := ℚ) a (1:ℚ) (1:ℚ)))
  exact ⟨s,hs,fun a => s.commutes a⟩

#print axioms HochschildLift.squareZero_lift_of_linear
#print axioms HochschildLift.squareZero_lift
#print axioms HochschildLift.squareZero_lift_ker_sq
end HochschildLiftTest


