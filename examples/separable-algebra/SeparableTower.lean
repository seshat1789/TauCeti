import TauCeti.RingTheory.SeparabilityIdempotent

open TensorProduct
namespace HochschildLift

variable {K F A : Type*} [CommSemiring K] [CommSemiring F] [Semiring A]
  [Algebra K F] [Algebra F A] [Algebra K A] [IsScalarTower K F A]

private abbrev image (e : F ⊗[K] F) : A ⊗[K] A :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom K F A) (IsScalarTower.toAlgHom K F A) e

private def sandwich (c : A ⊗[K] A) : A →+ A →+ A ⊗[K] A where
  toFun a := {
    toFun := fun b ↦ (a ⊗ₜ[K] 1) * c * (1 ⊗ₜ[K] b)
    map_zero' := by simp
    map_add' := by simp [tmul_add, mul_add] }
  map_zero' := by ext b; simp
  map_add' a d := by ext b; simp [add_tmul, add_mul]

private theorem balanced {e : F ⊗[K] F} (he : TauCeti.IsSeparabilityIdempotent K F e)
    (r : F) (a b : A) :
    sandwich (image e) (r • a) b = sandwich (image e) a (r • b) := by
  let x := algebraMap F A r
  have hc : (x ⊗ₜ[K] 1) * image e = image e * (1 ⊗ₜ[K] x) := by
    simpa [image, x] using congrArg (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K F A)
      (IsScalarTower.toAlgHom K F A)) (he.tmul_one_mul_eq_mul_one_tmul r)
  have hl : ((r • a) ⊗ₜ[K] (1 : A)) = (a ⊗ₜ[K] (1 : A)) * (x ⊗ₜ[K] (1 : A)) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def, x, Algebra.commutes]
  have hr : ((1 : A) ⊗ₜ[K] (r • b)) = ((1 : A) ⊗ₜ[K] x) * ((1 : A) ⊗ₜ[K] b) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def, x]
  change ((r • a) ⊗ₜ[K] 1) * image e * (1 ⊗ₜ[K] b) = (a ⊗ₜ[K] 1) * image e * (1 ⊗ₜ[K] (r • b))
  rw [hl, hr, mul_assoc (a ⊗ₜ[K] 1) _ (image e), hc]
  simp only [mul_assoc]

private def insertAdd {e : F ⊗[K] F} (he : TauCeti.IsSeparabilityIdempotent K F e) :
    A ⊗[F] A →+ A ⊗[K] A := TensorProduct.liftAddHom _ (balanced he)

/-- Insert the intermediate separability element between the two tensor factors. -/
def separableTowerMap {e : F ⊗[K] F} (he : TauCeti.IsSeparabilityIdempotent K F e) :
    A ⊗[F] A →ₗ[K] A ⊗[K] A where
  __ := insertAdd he
  map_smul' r z := by
    change insertAdd he (r • z) = r • insertAdd he z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [smul_tmul']
      change ((r • a) ⊗ₜ[K] 1) * image e * (1 ⊗ₜ[K] b) = r • ((a ⊗ₜ[K] 1) * image e * (1 ⊗ₜ[K] b))
      rw [← smul_tmul', smul_mul_assoc, smul_mul_assoc]
    | add z w hz hw => simp [smul_add, hz, hw]

@[simp] theorem separableTowerMap_tmul {e : F ⊗[K] F} (he : TauCeti.IsSeparabilityIdempotent K F e)
    (a b : A) : separableTowerMap he (a ⊗ₜ[F] b) = (a ⊗ₜ[K] 1) * image e * (1 ⊗ₜ[K] b) := rfl
private theorem sandwich_mul (a b : A) (z : F ⊗[K] F) :
    LinearMap.mul' K A ((a ⊗ₜ[K] 1) * image z * (1 ⊗ₜ[K] b)) =
      a * algebraMap F A (LinearMap.mul' K F z) * b := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [image, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add z w hz hw => simp [image, mul_add, add_mul, ← hz, ← hw]

theorem separableTowerMap_mul {e : F ⊗[K] F} (he : TauCeti.IsSeparabilityIdempotent K F e)
    (z : A ⊗[F] A) : LinearMap.mul' K A (separableTowerMap he z) = LinearMap.mul' F A z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [sandwich_mul, he.mul'_eq_one]
  | add z w hz hw => simp [hz, hw]

private theorem insert_left {e : F ⊗[K] F} (he : TauCeti.IsSeparabilityIdempotent K F e)
    (a : A) (z : A ⊗[F] A) :
    separableTowerMap he ((a ⊗ₜ[F] 1) * z) = (a ⊗ₜ[K] 1) * separableTowerMap he z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, separableTowerMap_tmul]
    rw [← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add z w hz hw => simp [mul_add, hz, hw]

private theorem insert_right {e : F ⊗[K] F} (he : TauCeti.IsSeparabilityIdempotent K F e)
    (a : A) (z : A ⊗[F] A) :
    separableTowerMap he (z * (1 ⊗ₜ[F] a)) = separableTowerMap he z * (1 ⊗ₜ[K] a) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, separableTowerMap_tmul]
    rw [mul_assoc _ (1 ⊗ₜ[K] y), Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add z w hz hw => simp [add_mul, hz, hw]

/-- Separability elements compose along towers with commutative intermediate algebra. -/
theorem separability_tower {e : F ⊗[K] F} (he : TauCeti.IsSeparabilityIdempotent K F e)
    {z : A ⊗[F] A} (hz : TauCeti.IsSeparabilityIdempotent F A z) :
    TauCeti.IsSeparabilityIdempotent K A (separableTowerMap he z) where
  mul'_eq_one := (separableTowerMap_mul he z).trans hz.mul'_eq_one
  tmul_one_mul_eq_mul_one_tmul a := by
    rw [← insert_left, ← insert_right, hz.tmul_one_mul_eq_mul_one_tmul]

#print axioms separability_tower

end HochschildLift
