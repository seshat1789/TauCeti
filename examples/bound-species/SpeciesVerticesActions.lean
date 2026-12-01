import SpeciesVerticesCorners

namespace SpeciesPresentation
open MulOpposite
variable {K ι : Type*} [Field K] [DecidableEq ι] (D : ι → Type*) [∀ i, DivisionRing (D i)]
  (V : Type*) [AddCommGroup V] [Module K V] [Module (∀ i, D i) V] [Module (∀ i, D i)ᵐᵒᵖ V]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V]
  [SMulCommClass K (∀ i, D i) V] [SMulCommClass K (∀ i, D i)ᵐᵒᵖ V]
  (p : ι × ι)

private abbrev C := vertexCorner (K := K) D V p

omit [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V] in
private theorem fixedL (a : C D V p (K := K)) : Pi.single p.1 (1 : D p.1) • (a : V) = a := by
  obtain ⟨x,hx⟩ := a.property
  rw [← hx]
  change Pi.single p.1 (1 : D p.1) • (Pi.single p.1 (1 : D p.1) • (op (Pi.single p.2 (1 : D p.2)) • x)) = _
  rw [← mul_smul, ← Pi.single_mul_left, Pi.single_eq_same, mul_one]
  rfl

private theorem fixedR (a : C D V p (K := K)) : op (Pi.single p.2 (1 : D p.2)) • (a : V) = a := by
  obtain ⟨x,hx⟩ := a.property
  rw [← hx]
  change op (Pi.single p.2 (1 : D p.2)) • (Pi.single p.1 (1 : D p.1) • (op (Pi.single p.2 1) • x)) = _
  rw [← smul_comm (Pi.single p.1 (1 : D p.1)), ← mul_smul, ← op_mul, ← Pi.single_mul_left,
    Pi.single_eq_same, mul_one]
  rfl

private def actL (d : D p.1) (a : C D V p (K := K)) : C D V p (K := K) :=
  ⟨Pi.single p.1 d • (a : V), ⟨Pi.single p.1 d • (a : V), by
    change Pi.single p.1 (1 : D p.1) • (op (Pi.single p.2 (1 : D p.2)) • (Pi.single p.1 d • (a : V))) = _
    rw [← smul_comm (Pi.single p.1 d), fixedR, ← mul_smul, ← Pi.single_mul_left,
      Pi.single_eq_same, one_mul]⟩⟩

private def actR (d : (D p.2)ᵐᵒᵖ) (a : C D V p (K := K)) : C D V p (K := K) :=
  ⟨op (Pi.single p.2 d.unop) • (a : V), ⟨op (Pi.single p.2 d.unop) • (a : V), by
    change Pi.single p.1 (1 : D p.1) • (op (Pi.single p.2 (1 : D p.2)) • (op (Pi.single p.2 d.unop) • (a : V))) = _
    rw [← mul_smul, ← op_mul, ← Pi.single_mul_left, Pi.single_eq_same, mul_one, smul_comm, fixedL]⟩⟩

/-- The left vertex division ring acts on its corner. -/
instance vertexCornerLeft : Module (D p.1) (C D V p (K := K)) where
  smul := actL D V p
  one_smul a := Subtype.ext (fixedL D V p a)
  mul_smul d e a := Subtype.ext (by
    change Pi.single p.1 (d*e) • (a : V) = Pi.single p.1 d • (Pi.single p.1 e • (a : V))
    rw [← mul_smul, ← Pi.single_mul_left, Pi.single_eq_same])
  smul_zero d := Subtype.ext (smul_zero (Pi.single p.1 d))
  smul_add d a b := Subtype.ext (smul_add (Pi.single p.1 d) (a : V) (b : V))
  add_smul d e a := Subtype.ext (by change Pi.single p.1 (d+e) • (a : V) = _; rw [Pi.single_add, add_smul]; rfl)
  zero_smul a := Subtype.ext (by change Pi.single p.1 0 • (a : V) = 0; simp)

/-- The right vertex division ring acts through its opposite. -/
instance vertexCornerRight : Module (D p.2)ᵐᵒᵖ (C D V p (K := K)) where
  smul := actR D V p
  one_smul a := Subtype.ext (fixedR D V p a)
  mul_smul d e a := Subtype.ext (by
    change op (Pi.single p.2 (e.unop*d.unop)) • (a : V) = op (Pi.single p.2 d.unop) • (op (Pi.single p.2 e.unop) • (a : V))
    rw [← mul_smul, ← op_mul, ← Pi.single_mul_left, Pi.single_eq_same])
  smul_zero d := Subtype.ext (smul_zero (op (Pi.single p.2 d.unop)))
  smul_add d a b := Subtype.ext (smul_add (op (Pi.single p.2 d.unop)) (a : V) (b : V))
  add_smul d e a := Subtype.ext (by change op (Pi.single p.2 (d.unop+e.unop)) • (a : V) = _; rw [Pi.single_add, op_add, add_smul]; rfl)
  zero_smul a := Subtype.ext (by change op (Pi.single p.2 0) • (a : V) = 0; simp)

/-- The left and right vertex actions commute. -/
instance vertexCornerBimodule : SMulCommClass (D p.1) (D p.2)ᵐᵒᵖ (C D V p (K := K)) where
  smul_comm d e a := Subtype.ext (smul_comm (Pi.single p.1 d) (op (Pi.single p.2 e.unop)) (a : V))

example : Module (D p.1) (vertexCorner (K := K) D V p) := inferInstance
example : Module (D p.2)ᵐᵒᵖ (vertexCorner (K := K) D V p) := inferInstance
example : SMulCommClass (D p.1) (D p.2)ᵐᵒᵖ (vertexCorner (K := K) D V p) := inferInstance

#print axioms vertexCornerBimodule
end SpeciesPresentation
