import FieldSpeciesFiniteType
import Mathlib.FieldTheory.Finite.GaloisField
import FieldTriangularFiniteType

/-!
# Finite and infinite type over fields of two through thirty-two elements

AI-assisted contribution to the valued-species question in TauCetiReviewSite issue 1261.
-/

section

namespace CubicSpecies.SmallChecks

abbrev K := ZMod 2
abbrev L := GaloisField 2 2

private theorem degOne : Module.finrank K K = 1 := Module.finrank_self K
private theorem degTwo : Module.finrank K L = 2 := GaloisField.finrank 2 (by decide)

example (o : Bool) : Nat.card (IndecomposableClasses K K o) = 3 :=
  card_classes_degree_one degOne o

example (o : Bool) : Nat.card (IndecomposableClasses K L o) = 4 :=
  card_classes_degree_two degTwo o

example (o : Bool) : classDimensions ((classEquivFinThree degOne o).symm 2) = (1,1) :=
  classEquivFinThree_dimensions degOne o 2

example (o : Bool) : classDimensions ((classEquivFinFour degTwo o).symm 3) = (2,1) :=
  classEquivFinFour_dimensions degTwo o 3

example (o : Bool) : ¬ ExistsAt K K o 2 1 := by
  rw [(classifySmall K K 1 degOne (by decide) (by decide) o 2 1).1]
  simp [SmallRoot]

example (o : Bool) : ExistsAt K L o 2 1 :=
  (classifySmall K L 2 degTwo (by decide) (by decide) o 2 1).1.mpr (Or.inr (Or.inr (Or.inr rfl)))

example (o : Bool) : ¬ ExistsAt K L o 1 2 := by
  rw [(classifySmall K L 2 degTwo (by decide) (by decide) o 1 2).1]
  simp [SmallRoot]

#print axioms CubicSpecies.classifySmall
#print axioms CubicSpecies.card_classes_degree_one
#print axioms CubicSpecies.card_classes_degree_two
#print axioms CubicSpecies.classEquivFinThree_dimensions
#print axioms CubicSpecies.classEquivFinFour_dimensions

end CubicSpecies.SmallChecks

end

section

namespace CubicSpecies.HigherDegreeChecks

abbrev K := ZMod 2
abbrev L := GaloisField 2 4
abbrev E := GaloisField 2 5

example : ExistsAt K L false 40 21 ∧ ExistsAt K L true 44 21 := by
  exact quartic_dimension_families K L (GaloisField.finrank 2 (by decide)) 10

example (o : Bool) : Infinite (IndecomposableClasses K L o) :=
  infinite_classes_of_four_le K L (by rw [GaloisField.finrank 2 (by decide)]) o

example (o : Bool) : Infinite (IndecomposableClasses K E o) :=
  infinite_classes_of_four_le K E (by rw [GaloisField.finrank 2 (by decide)]; decide) o

#print axioms CubicSpecies.unbounded_extension_dimensions
#print axioms CubicSpecies.infinite_classes_of_four_le
#print axioms CubicSpecies.quartic_dimension_families

end CubicSpecies.HigherDegreeChecks

end

section

namespace CubicTriangular.CutoffChecks

abbrev K := ZMod 2
abbrev L₂ := GaloisField 2 2
abbrev L₃ := GaloisField 2 3
abbrev L₄ := GaloisField 2 4

example : Nat.card (ModuleClasses K K) = 3 :=
  card_module_classes_degree_one K K (Module.finrank_self K)

example : Nat.card (ModuleClasses K L₂) = 4 :=
  card_module_classes_degree_two K L₂ (GaloisField.finrank 2 (by decide))

example : Nat.card (ModuleClasses K L₃) = 6 :=
  card_module_classes (GaloisField.finrank 2 (by decide))

example : Infinite (ModuleClasses K L₄) :=
  module_classes_infinite K L₄ (by rw [GaloisField.finrank 2 (by decide)])

#print axioms CubicSpecies.finite_classes_iff
#print axioms CubicTriangular.finite_module_classes_iff
#print axioms CubicTriangular.module_classes_infinite
#print axioms CubicTriangular.card_module_classes_degree_one
#print axioms CubicTriangular.card_module_classes_degree_two

end CubicTriangular.CutoffChecks

end
