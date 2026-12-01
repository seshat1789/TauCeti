import ForkIsomorphism
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace ValuedFork
open LinearMap Module
local instance : Algebra.IsQuadraticExtension ℝ ℂ where finrank_eq_two' := Complex.finrank_real_complex
/-- The non-equioriented real/complex fork ℝ ← ℂ → ℂ, with real part and identity,
is indecomposable. Its reflected first vertex is the imaginary axis. -/
example : ForkIndecomp ℂ Complex.reLm (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
  apply (fork_indecomp_iff (K := ℝ) (L := ℂ) _ _).2
  exact ⟨fun r ↦ ⟨(r : ℂ),rfl⟩,Function.injective_id,finrank_self ℂ⟩

/-- Adding an extra copy to the real sink splits off a simple summand. -/
example : ¬ ForkIndecomp ℂ (Complex.reLm.prod 0 : ℂ →ₗ[ℝ] ℝ × ℝ) (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
  intro h
  obtain ⟨z,hz⟩ := ((fork_indecomp_iff (K := ℝ) (L := ℂ) _ _).1 h).1 (0,1)
  exact zero_ne_one (congrArg Prod.snd hz)

end ValuedFork
