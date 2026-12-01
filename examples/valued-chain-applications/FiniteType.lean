import ModuleShapes

/-!
# Classification for modules specified only over the matrix ring

Restriction along the structure map supplies the base-field vector space.
Finite generation over the matrix ring implies finite dimension over the base field.
-/
namespace TerminalChainAlgebra
open TerminalFlags
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  (n : ℕ)
local notation "R" => Ring K L n

theorem existsUnique_finitelyGenerated (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : TauCeti.IsIndecomposableModule R M) :
    ∃! s : ChainShape n, Nonempty (M ≃ₗ[R] ShapeModule K L s) := by
  let : Module K M := Module.compHom M (algebraMap K R)
  let : IsScalarTower K R M := IsScalarTower.of_compHom K R M
  let : Module.Finite K M := Module.Finite.trans R M
  exact existsUnique_shapeModule K L M h

theorem shape_finitelyGenerated (s : ChainShape n) : Module.Finite R (ShapeModule K L s) :=
  Module.Finite.of_restrictScalars_finite K R _

example : Fintype.card (ChainShape 2) = 9 := by rw [card_chain_shapes]; decide
example : Fintype.card (ChainShape 3) = 16 := by rw [card_chain_shapes]; decide

#print axioms existsUnique_finitelyGenerated
#print axioms shape_finitelyGenerated
end TerminalChainAlgebra
