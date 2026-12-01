import ColumnModel

namespace TerminalChainAlgebra
open TerminalFlags
variable (K L : Type*) [Field K] [Field L] [Algebra K L] {n : ℕ}

private def row (ab : IntervalEnds n) (i : Vertex n) : Submodule K L :=
  if ab.val.1.castSucc ≤ i ∧ i ≤ ab.val.2.castSucc then (Algebra.linearMap K L).range else ⊥

def ordinaryShape (ab : IntervalEnds n) : ColumnShape K L n where
  stop := ab.val.2.castSucc
  row := row K L ab
  mono {i j} hij hj := by
    by_cases h : ab.val.1.castSucc ≤ i ∧ i ≤ ab.val.2.castSucc
    · simp [row,h,h.1.trans hij,hj]
    · simp [row,h]
  dead i hi := by simp [row,not_le_of_gt hi]
  terminal h := ((not_le_of_gt (Fin.castSucc_lt_last _)) h).elim

private theorem row_eq (ab : IntervalEnds n) (i : Fin n) :
    (ordinaryShape K L ab).row i.castSucc =
      (ordinarySpace K ab i).map (Algebra.linearMap K L) := by
  by_cases h : ab.val.1 ≤ i ∧ i ≤ ab.val.2
  · simp [ordinaryShape,row,ordinarySpace,h]
  · simp [ordinaryShape,row,ordinarySpace,h]

private noncomputable def rowEquiv (ab : IntervalEnds n) (i : Fin n) :
    ordinarySpace K ab i ≃ₗ[K] (ordinaryShape K L ab).row i.castSucc :=
  ((ordinarySpace K ab i).equivMapOfInjective (Algebra.linearMap K L)
    (FaithfulSMul.algebraMap_injective K L)).trans (LinearEquiv.ofEq _ _ (row_eq K L ab i).symm)

private theorem rowEquiv_val (ab : IntervalEnds n) (i : Fin n) (x : ordinarySpace K ab i) :
    (rowEquiv K L ab i x).val = algebraMap K L x.val := rfl

end TerminalChainAlgebra
namespace TerminalChainAlgebra
open TerminalFlags
variable (K L : Type*) [Field K] [Field L] [Algebra K L] {n : ℕ}

private noncomputable def ordinaryNode (ab : IntervalEnds n) (i : Fin n) :=
  ((ordinaryShape K L ab).cornerEval K L i.castSucc).trans (rowEquiv K L ab i).symm

private theorem ordinaryNode_val (ab : IntervalEnds n) (i : Fin n)
    (x : corner K L n ((ordinaryShape K L ab).Carrier) i.castSucc) :
    algebraMap K L (ordinaryNode K L ab i x).val = x.val.val i.castSucc := by
  rw [← rowEquiv_val K L ab i]
  simp [ordinaryNode,ColumnShape.cornerEval]

/-- Every ordinary interval is the extracted raw chain of a concrete left path-algebra module. -/
theorem ordinaryModule_iso (ab : IntervalEnds n) :
    Nonempty (RawIso L (moduleChain K L n ((ordinaryShape K L ab).Carrier)) (ordinaryChain K L ab)) := by
  let F := ordinaryShape K L ab
  have ht : F.row (Fin.last n) = ⊥ := F.dead _ (Fin.castSucc_lt_last _)
  let : Subsingleton (corner K L n F.Carrier (Fin.last n)) :=
    ⟨fun x y ↦ (F.cornerEval K L _).injective (Subtype.ext (by
      have hzero (z : F.row (Fin.last n)) : z.val = 0 := by
        have hz : (z : L) ∈ (⊥ : Submodule K L) := ht ▸ z.property
        exact hz
      rw [hzero,hzero]))⟩
  refine ⟨⟨LinearEquiv.ofSubsingleton _ _,ordinaryNode K L ab,fun _ _ ↦ Subsingleton.elim _ _, ?_⟩⟩
  intro i j h x
  apply Subtype.ext
  apply FaithfulSMul.algebraMap_injective K L
  rw [ordinaryNode_val]
  change ((cornerMap K L n F.Carrier (Fin.castSucc_le_castSucc_iff.mpr h) x).val.val j.castSucc) =
    algebraMap K L ((ordinaryNode K L ab i x).val * (if ab.val.1 ≤ j ∧ j ≤ ab.val.2 then 1 else 0))
  rw [ColumnShape.cornerMap_value]
  change (if j.castSucc ≤ ab.val.2.castSucc then x.val.val i.castSucc else 0) = _
  rw [map_mul,ordinaryNode_val]
  by_cases hj : j ≤ ab.val.2
  · by_cases ha : ab.val.1 ≤ j
    · simp [hj,ha]
    · have hnot : ¬ab.val.1 ≤ i := fun hi ↦ ha (hi.trans h)
      have hzero := (ordinaryNode K L ab i x).property
      have hval : (ordinaryNode K L ab i x).val = 0 := by simpa [ordinarySpace,hnot] using hzero
      have he := ordinaryNode_val K L ab i x
      simp [hval] at he
      simp [hj,ha,he.symm]
  · simp [hj]

#print axioms ordinaryModule_iso
end TerminalChainAlgebra

