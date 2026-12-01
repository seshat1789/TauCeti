import CornerDecomposition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open TerminalChainAlgebra

private abbrev R := TerminalChainAlgebra.Ring ℝ ℂ 2
private noncomputable def e₀ : corner ℝ ℂ 2 R (0 : Vertex 2) :=
  ⟨unitPath ℝ ℂ 2 (le_refl 0), unitPath_comp ℝ ℂ 2 (le_refl 0) (le_refl 0)⟩

/-- The composite 0→1→2 on the regular module is the nonzero (2,0) matrix unit. -/
example :
    let g := moduleChain ℝ ℂ 2 R
    let x := g.into 1 (g.forward (show (0 : Fin 2) ≤ 1 by decide) e₀)
    (x.val.val 2 0) = 1 := by
  change (((unitPath ℝ ℂ 2 (show (1 : Vertex 2) ≤ 2 by decide)) *
    (unitPath ℝ ℂ 2 (show (0 : Vertex 2) ≤ 1 by decide) *
      unitPath ℝ ℂ 2 (le_refl 0)) : R).val 2 0) = 1
  rw [unitPath_comp,unitPath_comp]
  exact Matrix.single_apply_same _ _ _

example (c : ℂ) : ((terminalScalar ℝ ℂ 2 c : R).val 2 2) = c :=
  Matrix.single_apply_same _ _ _

example : IsArtinianRing R := artinian_pathAlgebra ℝ ℂ 2
example : FiniteDimensional ℝ R := finite_pathAlgebra ℝ ℂ 2
example (A : R) : (cornerDecomposition ℝ ℂ 2 R).symm ((cornerDecomposition ℝ ℂ 2 R) A) = A :=
  LinearEquiv.symm_apply_apply _ _

#print axioms TerminalChainAlgebra.moduleChain
#print axioms TerminalChainAlgebra.cornerDecomposition


