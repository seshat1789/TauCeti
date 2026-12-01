import RepresentationBound
import SpeciesVerticesActions
import Mathlib.Algebra.Algebra.Pi

/-!
# Vertex spaces and arrow operators for a division-vertex representation

The coefficient idempotents split the underlying vector space. An arrow in the
corner e_j V e_i acts from vertex space i to vertex space j. Both constructions
use the actual generator action of the representation.
-/
namespace SpeciesTensor.GeneratorAction
open MulOpposite SpeciesPresentation
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {D : ι → Type*}
  [∀ i, DivisionRing (D i)] [∀ i, _root_.Algebra K (D i)]
  {M V : Type*} [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V]
  [Module (∀ i, D i) V] [Module (∀ i, D i)ᵐᵒᵖ V]
  (a : GeneratorAction K (∀ i, D i) V M)

private abbrev e (i : ι) : ∀ i, D i := Pi.single i 1
abbrev vertexSpace (i : ι) := LinearMap.range (a.coefficients (e i))

omit [Fintype ι] in
private theorem e_mul (i j : ι) : e (D := D) i * e j = if i=j then e i else 0 := by
  by_cases h : i=j
  · subst j
    simp [e,← Pi.single_mul_left]
  · simp [e,← Pi.single_mul_left,h]

omit [Fintype ι] in
private theorem project_vertex (i j : ι) (m : a.vertexSpace j) :
    a.coefficients (e i) (m : M) = if i=j then (m : M) else 0 := by
  obtain ⟨x,hx⟩ := m.property
  rw [← hx, ← mul_apply_eq_comp, ← map_mul, e_mul]
  split <;> simp_all

/-- Every representation of a finite product of vertex division algebras splits into
its vertex spaces. The inverse map adds their inclusions. -/
noncomputable def vertexSpaceEquiv : M ≃ₗ[K] ∀ i, a.vertexSpace i where
  toFun m i := ⟨a.coefficients (e i) m,m,rfl⟩
  invFun v := ∑ i, (v i : M)
  left_inv m := by
    change (∑ i, a.coefficients (e i) m) = m
    rw [← LinearMap.sum_apply, ← map_sum, show (∑ i, e (D := D) i) = 1 by ext j; simp [e,Finset.sum_apply]]
    simp
  right_inv v := by
    funext j
    apply Subtype.ext
    change a.coefficients (e j) (∑ i, (v i : M)) = (v j : M)
    rw [map_sum]
    simp [project_vertex]
  map_add' m n := by ext i; exact map_add _ _ _
  map_smul' k m := by ext i; exact map_smul _ _ _

omit [Fintype ι] in
private def vertexScalar (i : ι) (d : D i) (m : a.vertexSpace i) : a.vertexSpace i :=
  ⟨a.coefficients (Pi.single i d) (m : M), _, by
    change (a.coefficients (e i)) (a.coefficients (Pi.single i d) (m : M)) = _
    rw [← mul_apply_eq_comp, ← map_mul, ← Pi.single_mul_left, Pi.single_eq_same, one_mul]⟩

/-- The vertex space is a left vector space over its own division algebra. -/
instance vertexModule (i : ι) : Module (D i) (a.vertexSpace i) where
  smul := a.vertexScalar i
  one_smul m := Subtype.ext (by
    change (a.coefficients (e i)) (m : M) = (m : M)
    simpa using a.project_vertex i i m)
  mul_smul d b m := Subtype.ext (by
    change a.coefficients (Pi.single i (d*b)) (m : M) =
      a.coefficients (Pi.single i d) (a.coefficients (Pi.single i b) (m : M))
    rw [← mul_apply_eq_comp, ← map_mul, ← Pi.single_mul_left, Pi.single_eq_same])
  smul_add d m n := Subtype.ext (map_add (a.coefficients (Pi.single i d)) (m : M) (n : M))
  smul_zero d := Subtype.ext (map_zero (a.coefficients (Pi.single i d)))
  add_smul d b m := Subtype.ext (by
    change a.coefficients (Pi.single i (d+b)) (m : M) = _ + _
    rw [Pi.single_add, map_add]
    rfl)
  zero_smul m := Subtype.ext (by
    change a.coefficients (Pi.single i 0) (m : M) = 0
    simp)

variable [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V]
  [SMulCommClass K (∀ i, D i) V] [SMulCommClass K (∀ i, D i)ᵐᵒᵖ V]

omit [Fintype ι] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V] in
/-- The operator of a projected arrow is its target projection times the original
operator times its source projection. -/
theorem arrow_corner (ij : ι × ι) (v : V) :
    a.arrows (cornerProj (K := K) D V ij v) = a.coefficients (e ij.1) *
      (a.arrows v * a.coefficients (e ij.2)) := by
  change a.arrows (e (D := D) ij.1 • (op (e (D := D) ij.2) • v)) = _
  rw [a.left_action, a.right_action]

omit [Fintype ι] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V] in
/-- A corner arrow gives an operator between its indicated source and target vertex spaces. -/
def cornerOperator (ij : ι × ι) (v : vertexCorner (K := K) D V ij) :
    a.vertexSpace ij.2 →ₗ[K] a.vertexSpace ij.1 :=
  ((a.arrows (v : V)).comp (a.vertexSpace ij.2).subtype).codRestrict _ (fun m ↦ by
    obtain ⟨w,hw⟩ := v.property
    refine ⟨(a.arrows w * a.coefficients (e ij.2)) (m : M),?_⟩
    change _ = a.arrows (v : V) (m : M)
    rw [← hw,a.arrow_corner]
    rfl)

omit [Fintype ι] in
/-- The corner operator respects the target division algebra. -/
theorem cornerOperator_left (ij : ι × ι) (d : D ij.1) (v : vertexCorner (K := K) D V ij)
    (m : a.vertexSpace ij.2) : a.cornerOperator ij (d • v) m = d • a.cornerOperator ij v m := by
  apply Subtype.ext
  change a.arrows (Pi.single ij.1 d • (v : V)) (m : M) = a.coefficients (Pi.single ij.1 d) (a.arrows (v : V) m)
  rw [a.left_action,mul_apply_eq_comp]

omit [Fintype ι] in
/-- The right action on an arrow moves to the left action on its input vector. -/
theorem cornerOperator_right (ij : ι × ι) (d : D ij.2) (v : vertexCorner (K := K) D V ij)
    (m : a.vertexSpace ij.2) : a.cornerOperator ij (op d • v) m = a.cornerOperator ij v (d • m) := by
  apply Subtype.ext
  change a.arrows (op (Pi.single ij.2 d) • (v : V)) (m : M) = a.arrows (v : V) (a.coefficients (Pi.single ij.2 d) m)
  rw [a.right_action,mul_apply_eq_comp]

#print axioms vertexSpaceEquiv
#print axioms cornerOperator
#print axioms cornerOperator_left
#print axioms cornerOperator_right
end SpeciesTensor.GeneratorAction
