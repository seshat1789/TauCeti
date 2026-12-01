import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Module MulOpposite

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The diagonal acts on the upper corner on the left through `K`. -/
scoped instance diagonalLeft : Module (K × L) L :=
  ((algebraMap K L).comp (RingHom.fst K L)).toModule

/-- The diagonal acts on the upper corner on the right through `L`. -/
scoped instance diagonalRight : Module (K × L)ᵐᵒᵖ L :=
  ((RingHom.snd K L).fromOpposite fun _ _ => Commute.all _ _).toModule

@[simp] theorem diagonalLeft_apply (a : K × L) (x : L) : a • x = algebraMap K L a.1 * x := rfl
omit [Algebra K L] in
@[simp] theorem diagonalRight_apply (a : (K × L)ᵐᵒᵖ) (x : L) : a • x = (unop a).2 * x := rfl

scoped instance diagonalComm : SMulCommClass (K × L) (K × L)ᵐᵒᵖ L where
  smul_comm a b x := by simp only [diagonalLeft_apply, diagonalRight_apply, mul_left_comm]

scoped instance leftTower : IsScalarTower K (K × L) L where
  smul_assoc r a z := by simp [Algebra.smul_def, mul_assoc]

scoped instance rightTower : IsScalarTower K (K × L)ᵐᵒᵖ L where
  smul_assoc r a z := by simp [Algebra.smul_def, mul_assoc, mul_left_comm]

/-- The triangular algebra with diagonal fields `K, L` and upper corner `L`. -/
abbrev Triangular := TrivSqZeroExt (K × L) L

abbrev entry (r : K) (z s : L) : Triangular K L := ((r,s),z)
abbrev firstId : Triangular K L := entry K L 1 0 0
abbrev secondScalar (s : L) : Triangular K L := entry K L 0 0 s
abbrev secondId : Triangular K L := secondScalar K L 1
abbrev upper : Triangular K L := entry K L 0 1 0

theorem mul_entry (r r' : K) (z s z' s' : L) :
    entry K L r z s * entry K L r' z' s' =
      entry K L (r*r') (algebraMap K L r*z' + s'*z) (s*s') := rfl

omit [Algebra K L] in
theorem first_add_second : firstId K L + secondId K L = 1 := by
  change entry K L (1+0) (0+0) (0+1) = entry K L 1 0 1
  simp

@[simp] theorem first_sq : firstId K L * firstId K L = firstId K L := by simp [firstId, mul_entry]
@[simp] theorem second_mul (r s : L) : secondScalar K L r * secondScalar K L s = secondScalar K L (r*s) := by
  simp [secondScalar, mul_entry]
omit [Algebra K L] in
@[simp] theorem second_add (r s : L) : secondScalar K L (r+s) = secondScalar K L r + secondScalar K L s := by
  change entry K L 0 0 (r+s) = entry K L (0+0) (0+0) (r+s)
  simp
omit [Algebra K L] in
@[simp] theorem second_zero : secondScalar K L 0 = 0 := rfl
@[simp] theorem first_second (s : L) : firstId K L * secondScalar K L s = 0 := by
  simp [firstId, secondScalar, mul_entry]
@[simp] theorem second_first (s : L) : secondScalar K L s * firstId K L = 0 := by
  simp [firstId, secondScalar, mul_entry]
@[simp] theorem first_upper : firstId K L * upper K L = upper K L := by simp [firstId, upper, mul_entry]
@[simp] theorem upper_secondId : upper K L * secondId K L = upper K L := by simp [upper, secondId, secondScalar, mul_entry]

theorem algebraMap_second_mul (r : K) (s : L) :
    algebraMap K (Triangular K L) r * secondScalar K L s = secondScalar K L (r • s) := by
  change entry K L r 0 (algebraMap K L r) * secondScalar K L s = _
  simp [secondScalar, mul_entry, Algebra.smul_def]

theorem first_mul_entry (r : K) (z s : L) :
    firstId K L * entry K L r z s = algebraMap K (Triangular K L) r * firstId K L + upper K L * secondScalar K L z := by
  change firstId K L * entry K L r z s = entry K L r 0 (algebraMap K L r) * firstId K L + _
  simp [firstId, upper, secondScalar, mul_entry, entry]
  change entry K L r z 0 = entry K L (r+0) (0+z) (0+0)
  simp

theorem second_mul_entry (r : K) (z s : L) : secondId K L * entry K L r z s = secondScalar K L s := by
  simp [secondId, secondScalar, mul_entry]

variable (M : Type*) [AddCommGroup M] [Module (Triangular K L) M] [Module K M] [IsScalarTower K (Triangular K L) M]

/-- The `K`-linear fixed subspace of a diagonal idempotent. -/
def vertex (e : Triangular K L) : Submodule K M where
  carrier := {x | e • x = x}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := (smul_add e x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' c x hx := ((Algebra.lsmul K K M e).map_smul c x).trans (congrArg (c • ·) hx)

abbrev firstVertex := vertex K L M (firstId K L)
abbrev secondVertex := vertex K L M (secondId K L)

/-- The second vertex carries the larger field. -/
instance secondModule : Module L (secondVertex K L M) where
  smul s w := ⟨secondScalar K L s • (w : M), by
    change secondId K L • (secondScalar K L s • (w : M)) = _
    rw [← mul_smul, secondId, second_mul, one_mul]⟩
  one_smul w := Subtype.ext w.property
  mul_smul r s w := Subtype.ext (by
    change secondScalar K L (r*s) • (w:M) = secondScalar K L r • secondScalar K L s • (w:M)
    rw [← second_mul, mul_smul])
  smul_zero r := Subtype.ext (smul_zero _)
  smul_add r x y := Subtype.ext (smul_add _ _ _)
  add_smul r s x := Subtype.ext (by
    change secondScalar K L (r+s) • (x:M) = secondScalar K L r • (x:M) + secondScalar K L s • (x:M)
    rw [second_add, add_smul])
  zero_smul w := Subtype.ext (by change secondScalar K L 0 • (w:M) = _; rw [second_zero, zero_smul]; rfl)

@[simp] theorem secondVertex_smul_val (s : L) (w : secondVertex K L M) :
    ((s • w : secondVertex K L M) : M) = secondScalar K L s • (w : M) := rfl

instance secondVertexTower : IsScalarTower K L (secondVertex K L M) where
  smul_assoc r s w := Subtype.ext (by
    change secondScalar K L (r • s) • (w:M) = r • (secondScalar K L s • (w:M))
    rw [← algebraMap_second_mul, mul_smul, IsScalarTower.algebraMap_smul])

instance secondFinite [FiniteDimensional K M] : FiniteDimensional L (secondVertex K L M) :=
  Module.Finite.of_restrictScalars_finite K L (secondVertex K L M)

/-- The corner of a left module points from the `L`-vertex to the `K`-vertex. -/
def cornerArrow : secondVertex K L M →ₗ[K] firstVertex K L M where
  toFun w := ⟨upper K L • (w : M), by
    change firstId K L • (upper K L • (w:M)) = _
    rw [← mul_smul, first_upper]⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' c w := Subtype.ext ((Algebra.lsmul K K M (upper K L)).map_smul c (w:M))

end QuadraticTriangular
