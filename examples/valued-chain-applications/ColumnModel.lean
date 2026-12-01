import ModuleCorners
import ChainSplittingCuts
import OrdinaryIntervalsModel
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace TerminalChainAlgebra
open Matrix
variable (K L : Type*) [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- A column flag through a chosen final row. Rows beyond the chosen cutoff are zero. -/
structure ColumnShape (n : ℕ) where
  stop : Vertex n
  row : Vertex n → Submodule K L
  mono : ∀ {i j}, i ≤ j → j ≤ stop → row i ≤ row j
  dead : ∀ i, stop < i → row i = ⊥
  terminal : Fin.last n ≤ stop → row (Fin.last n) = ⊤

namespace ColumnShape
variable (F : ColumnShape K L n)
abbrev Carrier := ↥(Submodule.pi Set.univ F.row)

private def act (A : Ring K L n) (x : F.Carrier) : F.Carrier :=
  ⟨fun i ↦ if i ≤ F.stop then A.val.mulVec x.val i else 0, by
    intro i _
    by_cases h : i ≤ F.stop
    · simp only [ite_eq_left h, Matrix.mulVec, dotProduct]
      apply Submodule.sum_mem
      intro j _
      by_cases hj : j ≤ i
      · by_cases hi : i = Fin.last n
        · subst i
          simp [F.terminal h]
        · obtain ⟨c,hc⟩ := Algebra.mem_bot.mp (A.property.2 i j hi)
          rw [← hc, ← Algebra.smul_def]
          exact (F.row i).smul_mem _ (F.mono hj h (x.property j trivial))
      · simp [A.property.1 i j (lt_of_not_ge hj)]
    · simp [h]⟩

instance columnModule : Module (Ring K L n) F.Carrier where
  smul := F.act K L
  one_smul x := by
    ext i
    change (if i ≤ F.stop then (1 : Matrix _ _ L).mulVec x.val i else 0) = x.val i
    by_cases h : i ≤ F.stop
    · simp [h]
    · have hx : x.val i ∈ F.row i := x.property i trivial
      rw [F.dead i (lt_of_not_ge h)] at hx
      simp [h, show x.val i = 0 from hx]
  mul_smul A B x := by
    ext i
    change (if i ≤ F.stop then (A.val * B.val).mulVec x.val i else 0) =
      if i ≤ F.stop then A.val.mulVec (F.act K L B x).val i else 0
    by_cases h : i ≤ F.stop
    · rw [ite_eq_left h, ite_eq_left h, ← Matrix.mulVec_mulVec]
      change (∑ j, A.val i j * B.val.mulVec x.val j) = ∑ j, A.val i j * (F.act K L B x).val j
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≤ F.stop
      · simp [act, hj]
      · simp [A.property.1 i j (lt_of_le_of_lt h (lt_of_not_ge hj))]
    · simp [h]
  smul_zero A := by
    ext i
    change (if i ≤ F.stop then A.val.mulVec 0 i else 0) = 0
    simp
  smul_add A x y := by
    ext i
    change (if i ≤ F.stop then A.val.mulVec (x.val + y.val) i else 0) =
      (F.act K L A x).val i + (F.act K L A y).val i
    by_cases h : i ≤ F.stop <;> simp [act, h, Matrix.mulVec_add]
  add_smul A B x := by
    ext i
    change (if i ≤ F.stop then (A.val + B.val).mulVec x.val i else 0) =
      (F.act K L A x).val i + (F.act K L B x).val i
    by_cases h : i ≤ F.stop <;> simp [act, h, Matrix.add_mulVec]
  zero_smul x := by
    ext i
    change (if i ≤ F.stop then (0 : Matrix _ _ L).mulVec x.val i else 0) = 0
    simp

instance columnTower : IsScalarTower K (Ring K L n) F.Carrier where
  smul_assoc c A x := by
    ext i
    change (if i ≤ F.stop then (c • A.val).mulVec x.val i else 0) =
      c • (if i ≤ F.stop then A.val.mulVec x.val i else 0)
    by_cases h : i ≤ F.stop <;> simp [h, Matrix.smul_mulVec]

theorem entry_action (i j : Vertex n) (h : j ≤ i) (c : L) (hc) (x : F.Carrier)
    (k : Vertex n) :
    ((entry K L n i j h c hc • x : F.Carrier).val k) =
      if k ≤ F.stop then (Pi.single i (c * x.val j) : Vertex n → L) k else 0 := by
  change (if k ≤ F.stop then (Matrix.single i j c).mulVec x.val k else 0) = _
  rw [Matrix.single_mulVec_eq]
  by_cases e : k = i <;> simp [e, Pi.single_eq_of_ne]

theorem cornerMap_value {i j : Vertex n} (h : i ≤ j) (x : corner K L n F.Carrier i) :
    (cornerMap K L n F.Carrier h x).val.val j =
      if j ≤ F.stop then x.val.val i else 0 := by
  change ((entry K L n j i h 1 _ • x.val : F.Carrier).val j) = _
  rw [entry_action]
  simp

private def singleColumn (i : Vertex n) (v : F.row i) : F.Carrier :=
  ⟨Pi.single i v.val, fun j _ ↦ by
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]⟩

private theorem fixed_single (i : Vertex n) (v : F.row i) :
    singleColumn K L F i v ∈ corner K L n F.Carrier i := by
  change entry K L n i i le_rfl 1 _ • singleColumn K L F i v = _
  ext j
  rw [entry_action]
  by_cases h : j ≤ F.stop
  · simp [singleColumn,h]
  · have hz : (singleColumn K L F i v).val j = 0 := by
      have hh : (singleColumn K L F i v).val j ∈ F.row j :=
        (singleColumn K L F i v).property j trivial
      rwa [F.dead j (lt_of_not_ge h)] at hh
    simp [h,hz]

/-- Evaluation and insertion of a single supported coordinate identify each diagonal corner. -/
noncomputable def cornerEval (i : Vertex n) :
    corner K L n F.Carrier i ≃ₗ[K] F.row i where
  toFun x := ⟨x.val.val i, x.val.property i trivial⟩
  invFun v := ⟨singleColumn K L F i v, fixed_single K L F i v⟩
  left_inv x := by
    apply Subtype.ext
    ext j
    have hv := congrArg (fun u : F.Carrier ↦ u.val j) x.property
    change (entry K L n i i le_rfl 1 _ • x.val : F.Carrier).val j = x.val.val j at hv
    rw [entry_action] at hv
    by_cases h : j ≤ F.stop
    · simpa [singleColumn,h] using hv
    · by_cases e : j = i
      · subst j; simp [singleColumn]
      · simp [singleColumn, Pi.single_eq_of_ne e, h] at hv ⊢
        exact hv
  right_inv v := Subtype.ext (by simp [singleColumn])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ColumnShape
end TerminalChainAlgebra
