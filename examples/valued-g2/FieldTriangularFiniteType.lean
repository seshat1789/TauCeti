import FieldSpeciesFiniteType
import CubicTriangularModules

/-!
# Finite type for left modules over the triangular field algebra

AI-assisted contribution to the valued-species question in TauCetiReviewSite issue 1261.
-/

section

open Module CubicSpecies
namespace CubicTriangular
universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Finite representation type for actual finite compatible left modules over the triangular
algebra with scalar fields K,L and upper corner L. -/
theorem finite_module_classes_iff :
    Finite (ModuleClasses K L) ↔ finrank K L ≤ 3 := by
  let e : ModuleClasses K L ≃ IndecomposableClasses K L true := moduleClassEquivArrows
  rw [← finite_classes_iff K L true]
  exact ⟨fun _ ↦ Finite.of_equiv _ e, fun _ ↦ Finite.of_equiv _ e.symm⟩

theorem module_classes_infinite (hd : 4 ≤ finrank K L) : Infinite (ModuleClasses K L) := by
  constructor
  intro h
  have hsmall := (finite_module_classes_iff K L).mp h
  omega

theorem card_module_classes_degree_one (hd : finrank K L = 1) : Nat.card (ModuleClasses K L) = 3 :=
  (Nat.card_congr (moduleClassEquivArrows (K := K) (L := L))).trans (card_classes_degree_one hd true)

theorem card_module_classes_degree_two (hd : finrank K L = 2) : Nat.card (ModuleClasses K L) = 4 :=
  (Nat.card_congr (moduleClassEquivArrows (K := K) (L := L))).trans (card_classes_degree_two hd true)

end CubicTriangular

end
