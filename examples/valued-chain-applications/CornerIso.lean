import FullCornerHom
import RawChainIsomorphism

namespace TerminalChainAlgebra
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)
variable {M N : Type*} [AddCommGroup M] [Module (Ring K L n) M] [Module K M]
  [IsScalarTower K (Ring K L n) M] [AddCommGroup N] [Module (Ring K L n) N] [Module K N]
  [IsScalarTower K (Ring K L n) N]

def restrictCorner (F : M →ₗ[Ring K L n] N) (i : Vertex n) : corner K L n M i →ₗ[K] corner K L n N i where
  toFun x := ⟨F x.val, by
    change unitPath K L n (le_refl i) • F x.val = F x.val
    rw [← F.map_smul, x.property]⟩
  map_add' x y := Subtype.ext (F.map_add _ _)
  map_smul' c x := Subtype.ext ((F.restrictScalars K).map_smul c x.val)

def restrictTerminal (F : M →ₗ[Ring K L n] N) :
    corner K L n M (Fin.last n) →ₗ[L] corner K L n N (Fin.last n) where
  toAddHom := (restrictCorner K L n F _).toAddHom
  map_smul' c x := Subtype.ext (F.map_smul (terminalScalar K L n c) x.val)

def ofModuleMap (F : M →ₗ[Ring K L n] N) : CornerHom K L n (M := M) (N := N) where
  terminal := restrictTerminal K L n F
  node i := restrictCorner K L n F i.castSucc
  comm_term _ x := Subtype.ext (F.map_smul _ x.val)
  comm_arrows _ x := Subtype.ext (F.map_smul _ x.val)

theorem lift_ofModuleMap (F : M →ₗ[Ring K L n] N) : (ofModuleMap K L n F).lift K L n = F := by
  apply linearMap_ext_corners K L n
  intro i x
  rw [CornerHom.lift_corner]
  induction i using Fin.lastCases with
  | last => simp [CornerHom.atVertex,ofModuleMap,restrictTerminal,restrictCorner]
  | cast j => simp [CornerHom.atVertex,ofModuleMap,restrictCorner]

open TerminalFlags in
theorem nonempty_rawIso_iff :
    Nonempty (RawIso L (moduleChain K L n M) (moduleChain K L n N)) ↔
      Nonempty (M ≃ₗ[Ring K L n] N) := by
  classical
  constructor
  · rintro ⟨e⟩
    let H : CornerHom K L n (M := M) (N := N) :=
      ⟨e.terminal.toLinearMap,fun i ↦ (e.node i).toLinearMap,fun i x ↦ (e.comm_term i x).symm,e.comm_arrows⟩
    have bij (i) : Function.Bijective (H.atVertex K L n i) := by
      induction i using Fin.lastCases with
      | last => simpa [CornerHom.atVertex,H] using e.terminal.bijective
      | cast j => simpa [CornerHom.atVertex,H] using (e.node j).bijective
    let E := (cornerDecomposition K L n M).toEquiv.trans
      ((Equiv.piCongrRight (fun i ↦ Equiv.ofBijective _ (bij i))).trans
        (cornerDecomposition K L n N).symm.toEquiv)
    exact ⟨LinearEquiv.ofBijective (H.lift K L n) (show Function.Bijective E from E.bijective)⟩
  · rintro ⟨e⟩
    let ec (i) : corner K L n M i ≃ₗ[K] corner K L n N i :=
      LinearEquiv.ofLinearMap (restrictCorner K L n e.toLinearMap i) (restrictCorner K L n e.symm.toLinearMap i)
        (by apply LinearMap.ext; intro x; apply Subtype.ext; exact e.apply_symm_apply x.val)
        (by apply LinearMap.ext; intro x; apply Subtype.ext; exact e.symm_apply_apply x.val)
    let et : corner K L n M (Fin.last n) ≃ₗ[L] corner K L n N (Fin.last n) :=
      LinearEquiv.ofLinearMap (restrictTerminal K L n e.toLinearMap) (restrictTerminal K L n e.symm.toLinearMap)
        (by apply LinearMap.ext; intro x; apply Subtype.ext; exact e.apply_symm_apply x.val)
        (by apply LinearMap.ext; intro x; apply Subtype.ext; exact e.symm_apply_apply x.val)
    exact ⟨⟨et,fun i ↦ ec i.castSucc,fun i x ↦ ((ofModuleMap K L n e.toLinearMap).comm_term i x).symm,
      (ofModuleMap K L n e.toLinearMap).comm_arrows⟩⟩

#print axioms nonempty_rawIso_iff
end TerminalChainAlgebra

