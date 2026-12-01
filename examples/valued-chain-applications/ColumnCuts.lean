import ColumnModel

namespace TerminalChainAlgebra
open TerminalFlags
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  {n : ℕ}

noncomputable def cutShape (c : Cuts n) : ColumnShape K L n where
  stop := Fin.last n
  row i := if h : i.val < n then cutSpace K L c ⟨i.val,h⟩ else ⊤
  mono {i j} hij _ := by
    by_cases hj : j.val < n
    · have hi : i.val < n := lt_of_le_of_lt hij hj
      simp only [dite_eq_left hi, dite_eq_left hj]
      intro x hx
      exact ((cutChain K L c).forward (i := ⟨i.val,hi⟩) (j := ⟨j.val,hj⟩) hij ⟨x,hx⟩).property
    · simp [hj]
  dead i hi := ((not_lt_of_ge (Fin.le_last i)) hi).elim
  terminal _ := by simp

variable (c : Cuts n)
local notation "F" => cutShape K L c
local notation "M" => ColumnShape.Carrier K L (cutShape K L c)

private theorem cutRow (i : Fin n) : (cutShape K L c).row i.castSucc = cutSpace K L c i := by
  simp [cutShape, i.isLt]

private def nodeLinear (i : Fin n) : corner K L n M i.castSucc →ₗ[K] cutSpace K L c i where
  toFun x := ⟨x.val.val i.castSucc, cutRow K L c i ▸ x.val.property i.castSucc trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def nodeEq (i : Fin n) :
    corner K L n M i.castSucc ≃ₗ[K] cutSpace K L c i :=
  LinearEquiv.ofBijective (nodeLinear K L c i) ⟨fun x y h ↦
    ((cutShape K L c).cornerEval K L i.castSucc).injective (Subtype.ext (congrArg (fun v : cutSpace K L c i ↦ v.val) h)), by
      intro y
      obtain ⟨x,h⟩ := ((cutShape K L c).cornerEval K L i.castSucc).surjective
        ⟨y.val,(cutRow K L c i).symm ▸ y.property⟩
      exact ⟨x,Subtype.ext (congrArg (fun v : (cutShape K L c).row i.castSucc ↦ v.val) h)⟩⟩

private def terminalLinear : corner K L n M (Fin.last n) →ₗ[L] L where
  toFun x := x.val.val (Fin.last n)
  map_add' _ _ := rfl
  map_smul' r x := by
    change (entry K L n (Fin.last n) (Fin.last n) le_rfl r _ • x.val : M).val (Fin.last n) = _
    rw [ColumnShape.entry_action]
    simp [cutShape]

noncomputable def cutTerminalEquiv : corner K L n M (Fin.last n) ≃ₗ[L] L :=
  LinearEquiv.ofBijective (terminalLinear K L c) ⟨fun x y h ↦
    ((cutShape K L c).cornerEval K L (Fin.last n)).injective (Subtype.ext h), by
      intro y
      obtain ⟨x,h⟩ := ((cutShape K L c).cornerEval K L (Fin.last n)).surjective
        ⟨y,by simp [cutShape]⟩
      exact ⟨x,congrArg Subtype.val h⟩⟩

/-- Each canonical nonzero-terminal cut representation is the vertex representation
of an actual finite column module over the Artinian path matrix algebra. -/
theorem cutModule_iso :
    Nonempty (RawIso L (moduleChain K L n M) (cutChain K L c)) := by
  refine ⟨⟨cutTerminalEquiv K L c,nodeEq K L c,?_,?_⟩⟩
  · intro i x
    change x.val.val i.castSucc =
      (cornerMap K L n M (Fin.le_last i.castSucc) x).val.val (Fin.last n)
    rw [ColumnShape.cornerMap_value]
    simp [cutShape]
  · intro i j h x
    apply Subtype.ext
    change (cornerMap K L n M (Fin.castSucc_le_castSucc_iff.mpr h) x).val.val j.castSucc =
      x.val.val i.castSucc
    rw [ColumnShape.cornerMap_value]
    simp [cutShape, Fin.le_last]

instance cutFinite : FiniteDimensional K M := by
  change FiniteDimensional K ↥(Submodule.pi Set.univ (cutShape K L c).row)
  infer_instance

#print axioms cutModule_iso

end TerminalChainAlgebra
