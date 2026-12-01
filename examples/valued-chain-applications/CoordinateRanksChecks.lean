import CoordinateRanks

namespace QuadraticChainRanks
open Module Submodule
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

/-- Three terminal lines with cuts (0,1), (0,1), (1,1) have cumulative rank two at (0,1). -/
example :
    let a : Fin 3 → ℕ := ![0,0,1]
    let b : Fin 3 → ℕ := fun _ ↦ 1
    finrank L (span L (productImage K L a b 0 : Set (Fin 3 → L)) ⊓
      QuadraticSpecies.scalarCore K L (productImage K L a b 1) : Submodule L (Fin 3 → L)) = 2 := by
  intro a b
  rw [finrank_span_inf_core_productImage K L a b (by decide)]
  decide

/-- At stage zero, a product of four terminal-only summands already has rank four. -/
example :
    let a : Fin 4 → ℕ := fun _ ↦ 0
    finrank L (span L (productImage K L a a 0 : Set (Fin 4 → L)) ⊓
      QuadraticSpecies.scalarCore K L (productImage K L a a 0) : Submodule L (Fin 4 → L)) = 4 := by
  intro a
  rw [finrank_span_inf_core_productImage K L a a (fun _ ↦ le_rfl)]
  decide

end QuadraticChainRanks
