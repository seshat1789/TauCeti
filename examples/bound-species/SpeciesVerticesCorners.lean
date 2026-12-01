import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Idempotents

namespace SpeciesPresentation
open MulOpposite
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (D : ι → Type*)
  [∀ i, DivisionRing (D i)] (V : Type*) [AddCommGroup V] [Module K V]
  [Module (∀ i, D i) V] [Module (∀ i, D i)ᵐᵒᵖ V] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V]
  [SMulCommClass K (∀ i, D i) V] [SMulCommClass K (∀ i, D i)ᵐᵒᵖ V]

private abbrev vertex (j : ι) : ∀ i, D i := Pi.single j 1

/-- Projection to the corner with left vertex j and right vertex i. -/
def cornerProj (p : ι × ι) : V →ₗ[K] V where
  toFun x := vertex D p.1 • (op (vertex D p.2) • x)
  map_add' _ _ := by simp [smul_add]
  map_smul' k x := by simp [smul_comm k]

omit [Fintype ι] in
private theorem vertex_mul (i j : ι) :
    vertex D i * vertex D j = if i = j then vertex D i else 0 := by
  by_cases h : i = j
  · subst j
    simp [vertex, ← Pi.single_mul_left]
  · simp [vertex, ← Pi.single_mul_left, h]

omit [Fintype ι] in
theorem cornerProj_comp (p q : ι × ι) (x : V) :
    cornerProj (K := K) D V p (cornerProj (K := K) D V q x) =
      if p = q then cornerProj (K := K) D V p x else 0 := by
  change vertex D p.1 • (op (vertex D p.2) • (vertex D q.1 • (op (vertex D q.2) • x))) = _
  rw [← smul_comm (vertex D q.1) (op (vertex D p.2)), ← mul_smul, ← mul_smul, ← op_mul,
    vertex_mul, vertex_mul]
  rcases p with ⟨j,i⟩
  rcases q with ⟨l,k⟩
  by_cases hj : j = l <;> by_cases hi : k = i <;> simp_all [cornerProj]
  grind

omit [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V] in
theorem sum_cornerProj (x : V) : ∑ p, cornerProj (K := K) D V p x = x := by
  have h : ∑ i, vertex D i = 1 := by ext j; simp [vertex, Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  change ∑ j, ∑ i, vertex D j • (op (vertex D i) • x) = x
  simp_rw [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, h, op_one, one_smul]


abbrev vertexCorner (p : ι × ι) := LinearMap.range (cornerProj (K := K) D V p)

/-- A bimodule over a finite product decomposes into all its ordered vertex corners. -/
def vertexCornerEquiv : V ≃ₗ[K] ∀ p : ι × ι, vertexCorner (K := K) D V p where
  toFun x p := ⟨cornerProj (K := K) D V p x, x, rfl⟩
  invFun v := ∑ p, (v p : V)
  left_inv := sum_cornerProj D V
  right_inv v := by
    funext p
    apply Subtype.ext
    change cornerProj (K := K) D V p (∑ q, (v q : V)) = (v p : V)
    rw [map_sum, Fintype.sum_eq_single p]
    · obtain ⟨x,hx⟩ := (v p).property
      rw [← hx, cornerProj_comp, ite_eq_left rfl]
    · intro q hq
      obtain ⟨x,hx⟩ := (v q).property
      rw [← hx, cornerProj_comp, ite_eq_right (Ne.symm hq)]
  map_add' _ _ := by ext p; exact map_add _ _ _
  map_smul' _ _ := by ext p; exact map_smul _ _ _

#print axioms vertexCornerEquiv
end SpeciesPresentation
