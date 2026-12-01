import CornerMorphisms
import PathGenerators

namespace TerminalChainAlgebra
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)
variable {M N : Type*} [AddCommGroup M] [Module (Ring K L n) M] [Module K M]
  [IsScalarTower K (Ring K L n) M] [AddCommGroup N] [Module (Ring K L n) N] [Module K N]
  [IsScalarTower K (Ring K L n) N]

/-- A morphism of the two extracted raw chains, including linearity over the terminal field. -/
structure CornerHom where
  terminal : corner K L n M (Fin.last n) →ₗ[L] corner K L n N (Fin.last n)
  node : ∀ i : Fin n, corner K L n M i.castSucc →ₗ[K] corner K L n N i.castSucc
  comm_term : ∀ i x, terminal ((moduleChain K L n M).into i x) =
    (moduleChain K L n N).into i (node i x)
  comm_arrows : ∀ {i j : Fin n} (h : i ≤ j) x,
    node j ((moduleChain K L n M).forward h x) = (moduleChain K L n N).forward h (node i x)

variable (H : CornerHom K L n (M := M) (N := N))

def CornerHom.atVertex (i : Vertex n) : corner K L n M i →ₗ[K] corner K L n N i :=
  Fin.lastCases (H.terminal.restrictScalars K) H.node i

theorem CornerHom.at_path {i j : Vertex n} (h : i ≤ j) (x : corner K L n M i) :
    H.atVertex K L n j (cornerMap K L n M h x) =
      cornerMap K L n N h (H.atVertex K L n i x) := by
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      have hM : cornerMap K L n M h x = x := Subtype.ext x.property
      rw [hM]
      symm
      exact Subtype.ext (H.atVertex K L n _ x).property
    | cast i => simpa [CornerHom.atVertex, moduleChain] using H.comm_term i x
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) h).elim
    | cast i => simpa [CornerHom.atVertex, moduleChain] using H.comm_arrows (Fin.castSucc_le_castSucc_iff.mp h) x

noncomputable def CornerHom.lift : M →ₗ[Ring K L n] N where
  toAddHom := (glueCorners K L n (H.atVertex K L n)).toAddHom
  map_smul' A x := commute_all K L n _ (glue_path K L n _ (H.at_path K L n))
    (glue_terminal K L n _ (by intro c z; simp [CornerHom.atVertex])) A x

theorem CornerHom.lift_corner (i : Vertex n) (x : corner K L n M i) :
    H.lift K L n x.val = (H.atVertex K L n i x).val := glue_corner K L n _ _ _

omit [Module K N] [IsScalarTower K (Ring K L n) N] in
/-- Component data determine a linear module map uniquely. -/
theorem linearMap_ext_corners {f g : M →ₗ[Ring K L n] N}
    (h : ∀ i (x : corner K L n M i), f x.val = g x.val) : f = g := by
  ext x
  have he : x = ∑ i, (cornerDecomposition K L n M x i).val :=
    ((cornerDecomposition K L n M).symm_apply_apply x).symm
  rw [he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i _

end TerminalChainAlgebra

