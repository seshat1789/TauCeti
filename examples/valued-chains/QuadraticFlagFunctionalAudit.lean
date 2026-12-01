import QuadraticFlagFunctional
import Mathlib.Analysis.Complex.Basic
open Module
local instance : Algebra.IsQuadraticExtension ℝ ℂ where
  finrank_eq_two' := Complex.finrank_real_complex
example : TerminalFlags.SeparatesSubspaces ℝ ℂ (Fin 3 → ℂ) :=
  TerminalFlags.quadratic_separates_subspaces ℝ ℂ _
#print axioms TerminalFlags.quadratic_separates_subspaces

