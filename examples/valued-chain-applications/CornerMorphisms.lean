import CornerDecomposition

namespace TerminalChainAlgebra
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)
variable {M N : Type*} [AddCommGroup M] [Module (Ring K L n) M] [Module K M]
  [IsScalarTower K (Ring K L n) M] [AddCommGroup N] [Module (Ring K L n) N] [Module K N]
  [IsScalarTower K (Ring K L n) N]

variable (g : ∀ i, corner K L n M i →ₗ[K] corner K L n N i)

/-- The unique candidate for the underlying linear map with prescribed diagonal components. -/
noncomputable def glueCorners : M →ₗ[K] N :=
  (cornerDecomposition K L n N).symm.toLinearMap.comp (LinearMap.pi fun i ↦
    (g i).comp ((LinearMap.proj i).comp (cornerDecomposition K L n M).toLinearMap))

theorem glue_component (x : M) (i : Vertex n) :
    cornerDecomposition K L n N (glueCorners K L n g x) i =
      g i (cornerDecomposition K L n M x i) := by
  simp [glueCorners]

theorem component_at (i : Vertex n) (x : corner K L n M i) :
    cornerDecomposition K L n M x.val i = x := Subtype.ext x.property

theorem component_other {i j : Vertex n} (h : i ≠ j) (x : corner K L n M j) :
    cornerDecomposition K L n M x.val i = 0 := by
  apply Subtype.ext
  change unitPath K L n (le_refl i) • (x : M) = 0
  conv_lhs => arg 2; rw [← x.property]
  rw [← mul_smul, diagonal_orthogonal K L n h, zero_smul]

theorem glue_corner (i : Vertex n) (x : corner K L n M i) :
    glueCorners K L n g x.val = (g i x).val := by
  apply (cornerDecomposition K L n N).injective
  funext j
  rw [glue_component]
  by_cases h : j = i
  · subst j
    rw [component_at,component_at]
  · rw [component_other K L n h, component_other K L n h, map_zero]

private theorem path_component {i j : Vertex n} (h : i ≤ j) (z : M) :
    (cornerMap K L n M h (cornerDecomposition K L n M z i)).val = unitPath K L n h • z := by
  change unitPath K L n h • (unitPath K L n (le_refl i) • z) = _
  rw [← mul_smul,unitPath_comp]

private theorem scalar_component (c : L) (z : M) :
    (c • cornerDecomposition K L n M z (Fin.last n)).val = terminalScalar K L n c • z := by
  change terminalScalar K L n c • (terminalScalar K L n 1 • z) = _
  rw [← mul_smul,scalar_mul,mul_one]

theorem glue_path
    (hnat : ∀ {i j : Vertex n} (h : i ≤ j) x,
      g j (cornerMap K L n M h x) = cornerMap K L n N h (g i x))
    {i j : Vertex n} (h : i ≤ j) (x : M) :
    glueCorners K L n g (unitPath K L n h • x) = unitPath K L n h • glueCorners K L n g x := by
  rw [← path_component K L n h x, glue_corner, hnat,
    ← path_component K L n h (glueCorners K L n g x), glue_component]

theorem glue_terminal
    (hlin : ∀ c : L, ∀ x : corner K L n M (Fin.last n),
      g _ (c • x) = c • g _ x) (c : L) (x : M) :
    glueCorners K L n g (terminalScalar K L n c • x) = terminalScalar K L n c • glueCorners K L n g x := by
  rw [← scalar_component K L n c x, glue_corner, hlin,
    ← scalar_component K L n c (glueCorners K L n g x), glue_component]

end TerminalChainAlgebra
