import ChainSplittingValued
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Artinian.Algebra

namespace TerminalChainAlgebra
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)

abbrev Vertex := Fin (n+1)
local notation "last" => Fin.last n

/-- Lower triangular path matrices with ordinary rows over K and terminal row over L. -/
def pathAlgebra : Subalgebra K (Matrix (Vertex n) (Vertex n) L) where
  carrier := {A | (∀ i j, i < j → A i j = 0) ∧
    ∀ i j, i ≠ last → A i j ∈ (⊥ : Subalgebra K L)}
  zero_mem' := ⟨by simp, by simp⟩
  one_mem' := ⟨fun i j h ↦ by simp [h.ne], fun i j _ ↦ by
    by_cases h : i = j <;> simp [Matrix.one_apply,h]⟩
  add_mem' {A B} hA hB := ⟨fun i j h ↦ by simp [hA.1 i j h,hB.1 i j h],fun i j h ↦
    (⊥ : Subalgebra K L).add_mem (hA.2 i j h) (hB.2 i j h)⟩
  mul_mem' {A B} hA hB := by
    constructor
    · intro i j hij
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h : i < k
      · simp [hA.1 i k h]
      · simp [hB.1 k j (lt_of_le_of_lt (le_of_not_gt h) hij)]
    · intro i j hi
      rw [Matrix.mul_apply]
      apply Subalgebra.sum_mem
      intro k _
      by_cases hk : k = last
      · subst k
        simp [hA.1 i last (lt_of_le_of_ne (Fin.le_last _) hi)]
      · exact (⊥ : Subalgebra K L).mul_mem (hA.2 i k hi) (hB.2 k j hk)
  algebraMap_mem' c := by
    constructor
    · intro i j h
      simp [Matrix.algebraMap_matrix_apply,h.ne]
    · intro i j _
      by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply,h]

abbrev Ring := ↥(pathAlgebra K L n)

instance finite_pathAlgebra [FiniteDimensional K L] : FiniteDimensional K (Ring K L n) := by
  let : FiniteDimensional K (Matrix (Vertex n) (Vertex n) L) := by
    change Module.Finite K (Vertex n → Vertex n → L)
    infer_instance
  exact Module.Finite.of_injective (pathAlgebra K L n).val.toLinearMap Subtype.val_injective

instance artinian_pathAlgebra [FiniteDimensional K L] : IsArtinianRing (Ring K L n) := by
  exact isArtinian_of_tower K (inferInstance : IsArtinian K (Ring K L n))

/-- The path from j to i with coefficient c; ordinary rows require a base-field coefficient. -/
def entry (i j : Vertex n) (h : j ≤ i) (c : L) (hc : i ≠ last → c ∈ (⊥ : Subalgebra K L)) :
    Ring K L n := ⟨Matrix.single i j c, by
  constructor
  · intro r s hrs
    rw [Matrix.single_apply_of_ne]
    rintro ⟨rfl,rfl⟩
    exact (not_lt_of_ge h) hrs
  · intro r s hr
    by_cases he : i = r ∧ j = s
    · obtain ⟨rfl,rfl⟩ := he
      simpa using hc hr
    · simp [he]⟩

def unitPath {i j : Vertex n} (h : j ≤ i) : Ring K L n := entry K L n i j h 1 (by simp)

theorem unitPath_comp {i j k : Vertex n} (h : i ≤ j) (h' : j ≤ k) :
    unitPath K L n h' * unitPath K L n h = unitPath K L n (h.trans h') := by
  apply Subtype.ext
  change Matrix.single k j (1 : L) * Matrix.single j i 1 = Matrix.single k i 1
  simp

end TerminalChainAlgebra



