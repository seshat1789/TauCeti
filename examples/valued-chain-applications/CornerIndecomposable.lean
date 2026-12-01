import CornerIso
import TauCeti.RingTheory.KrullSchmidt.Indecomposable

namespace TerminalChainAlgebra
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)
variable (M : Type*) [AddCommGroup M] [Module (Ring K L n) M] [Module K M]
  [IsScalarTower K (Ring K L n) M]

private theorem nontrivial_corners :
    Nontrivial M ↔ Nontrivial (corner K L n M (Fin.last n)) ∨
      ∃ i : Fin n, Nontrivial (corner K L n M i.castSucc) := by
  classical
  constructor
  · intro hm
    by_contra! h
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    apply hx
    apply (cornerDecomposition K L n M).injective
    funext i
    have hs : Subsingleton (corner K L n M i) := by
      induction i using Fin.lastCases with
      | last => exact h.1
      | cast j => exact h.2 j
    exact hs.elim _ _
  · intro h
    rcases h with ht | ⟨j,hj⟩
    · exact Function.Injective.nontrivial (f := ((↑) : corner K L n M (Fin.last n) → M)) Subtype.val_injective
    · exact Function.Injective.nontrivial (f := ((↑) : corner K L n M j.castSucc → M)) Subtype.val_injective

private theorem eq_of_lift_corners (H : CornerHom K L n (M := M) (N := M))
    (hf : H.lift K L n = 0 ∨ H.lift K L n = LinearMap.id) :
    (H.terminal = 0 ∧ ∀ i,H.node i = 0) ∨ (H.terminal = LinearMap.id ∧ ∀ i,H.node i = LinearMap.id) := by
  have ht (x : corner K L n M (Fin.last n)) : H.lift K L n x.val = (H.terminal x).val := by
    simpa [CornerHom.atVertex] using H.lift_corner K L n (Fin.last n) x
  have hn (i : Fin n) (x : corner K L n M i.castSucc) :
      H.lift K L n x.val = (H.node i x).val := by
    simpa [CornerHom.atVertex] using H.lift_corner K L n i.castSucc x
  rcases hf with h | h
  · left
    exact ⟨LinearMap.ext fun x ↦ Subtype.ext (by simpa [h] using (ht x).symm),
      fun i ↦ LinearMap.ext fun x ↦ Subtype.ext (by simpa [h] using (hn i x).symm)⟩
  · right
    exact ⟨LinearMap.ext fun x ↦ Subtype.ext (by simpa [h] using (ht x).symm),
      fun i ↦ LinearMap.ext fun x ↦ Subtype.ext (by simpa [h] using (hn i x).symm)⟩

theorem indecomposable_iff :
    TauCeti.IsIndecomposableModule (Ring K L n) M ↔ (moduleChain K L n M).ValuedIndecomp L := by
  rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem,
    TerminalFlags.RawChain.ValuedIndecomp, nontrivial_corners K L n M]
  apply and_congr_right
  intro _
  constructor
  · intro h a p ha hp hta hpa
    let H : CornerHom K L n (M := M) (N := M) := ⟨a,p,fun i x ↦ (hta i x).symm,fun h x ↦ (hpa _ _ h x).symm⟩
    apply eq_of_lift_corners K L n M H
    apply h
    apply linearMap_ext_corners K L n
    intro i x
    change H.lift K L n (H.lift K L n x.val) = H.lift K L n x.val
    rw [H.lift_corner, H.lift_corner]
    apply congrArg Subtype.val
    induction i using Fin.lastCases with
    | last => simpa [H,CornerHom.atVertex] using ha x
    | cast j => simpa [H,CornerHom.atVertex] using hp j x
  · intro h F hF
    let H := ofModuleMap K L n F
    have hid (z : M) : F (F z) = F z := LinearMap.congr_fun hF z
    have hda (x : corner K L n M (Fin.last n)) : H.terminal (H.terminal x) = H.terminal x :=
      Subtype.ext (hid x.val)
    have hdn (i : Fin n) (x : corner K L n M i.castSucc) : H.node i (H.node i x) = H.node i x :=
      Subtype.ext (hid x.val)
    rcases h H.terminal H.node hda hdn (fun i z ↦ (H.comm_term i z).symm)
      (fun i j t z ↦ (H.comm_arrows t z).symm) with ⟨ha,hp⟩ | ⟨ha,hp⟩
    · left
      apply linearMap_ext_corners K L n
      intro i x
      induction i using Fin.lastCases with
      | last => exact congrArg Subtype.val (LinearMap.congr_fun ha x)
      | cast j => exact congrArg Subtype.val (LinearMap.congr_fun (hp j) x)
    · right
      apply linearMap_ext_corners K L n
      intro i x
      induction i using Fin.lastCases with
      | last => exact congrArg Subtype.val (LinearMap.congr_fun ha x)
      | cast j => exact congrArg Subtype.val (LinearMap.congr_fun (hp j) x)

#print axioms indecomposable_iff
end TerminalChainAlgebra


