import Core
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace QuadraticChainRanks
open Module Submodule
variable (K L : Type*) [Field K] [Field L] [Algebra K L] {ι : Type*}

/-- Coordinate images at stage t of the cut (a,b), including equality a=b. -/
noncomputable def cutImage (a b t : ℕ) : Submodule K L :=
  if b ≤ t then ⊤ else if a ≤ t then (Algebra.linearMap K L).range else ⊥

/-- The actual image subspace of a finite product of terminal cut lines. -/
noncomputable def productImage (a b : ι → ℕ) (t : ℕ) : Submodule K (ι → L) :=
  Submodule.pi Set.univ fun q ↦ cutImage K L (a q) (b q) t

/-- Vectors supported on the selected coordinates. -/
def coordinates (P : ι → Prop) : Submodule L (ι → L) where
  carrier := {x | ∀ q, ¬ P q → x q = 0}
  zero_mem' := by simp
  add_mem' hx hy q h := by simp [hx q h, hy q h]
  smul_mem' c x hx q h := by simp [hx q h]

variable (a b : ι → ℕ) (hab : ∀ q, a q ≤ b q)
include hab in
theorem span_productImage [Fintype ι] (t : ℕ) :
    span L (productImage K L a b t : Set (ι → L)) = coordinates L (fun q ↦ a q ≤ t) := by
  classical
  refine le_antisymm (span_le.mpr ?_) ?_
  · intro x hx q h
    have hu := hx q (Set.mem_univ q)
    have hb : ¬ b q ≤ t := fun ht ↦ h ((hab q).trans ht)
    simpa [cutImage, h, hb] using hu
  · intro x hx
    rw [← Finset.univ_sum_single x]
    apply Submodule.sum_mem
    intro q _
    by_cases h : a q ≤ t
    · have h1 : Pi.single q (1 : L) ∈ productImage K L a b t := by
        intro j _
        by_cases e : j = q
        · subst j
          by_cases h' : b q ≤ t
          · simp [cutImage, h']
          · simp [cutImage, h', h]
        · simp [Pi.single_eq_of_ne e]
      have he : x q • Pi.single q (1 : L) = Pi.single q (x q) := by
        ext j
        by_cases e : j = q <;> simp [e, Pi.single_eq_of_ne]
      exact he ▸ (Submodule.smul_mem _ (x q) (subset_span h1))
    · have hz := hx q h
      simp [hz]

theorem core_productImage [Algebra.IsQuadraticExtension K L] (t : ℕ) :
    QuadraticSpecies.scalarCore K L (productImage K L a b t) =
      coordinates L (fun q ↦ b q ≤ t) := by
  classical
  apply le_antisymm
  · intro x hx q h
    by_contra hn
    have hs : Function.Surjective (algebraMap K L) := by
      intro c
      have hh := hx (c / x q) q (Set.mem_univ q)
      change (c / x q) * x q ∈ cutImage K L (a q) (b q) t at hh
      rw [div_mul_cancel₀ _ hn] at hh
      by_cases ha : a q ≤ t
      · simpa [cutImage, h, ha, LinearMap.mem_range] using hh
      · have : c = 0 := by simpa [cutImage, h, ha] using hh
        exact ⟨0,by simp [this]⟩
    have hdim := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap K L).injective,hs⟩
    rw [Algebra.IsQuadraticExtension.finrank_eq_two K L] at hdim
    contradiction
  · intro x hx c q _
    by_cases h : b q ≤ t
    · simp [cutImage, h]
    · have hz := hx q h
      change c * x q ∈ cutImage K L (a q) (b q) t
      simp [hz]

/-- Restriction to selected coordinates is an equivalence with the supported vectors. -/
noncomputable def coordinatesEquiv (P : ι → Prop) :
    coordinates L P ≃ₗ[L] ({q // P q} → L) := by
  classical
  exact
    { toFun := fun x q ↦ x.val q
      invFun := fun f ↦ ⟨fun q ↦ if h : P q then f ⟨q,h⟩ else 0,
        fun q h ↦ by simp [h]⟩
      left_inv := fun x ↦ by
        ext q
        by_cases h : P q
        · simp [h]
        · simp [h, x.property q h]
      right_inv := fun f ↦ by ext q; simp [q.property]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

include hab in
/-- The extension dimension of the intersection counts exactly the cuts which have first
appeared by stage i and become full by stage j. -/
theorem finrank_span_inf_core_productImage [Algebra.IsQuadraticExtension K L] [Fintype ι]
    (i j : ℕ) :
    finrank L (span L (productImage K L a b i : Set (ι → L)) ⊓
      QuadraticSpecies.scalarCore K L (productImage K L a b j) : Submodule L (ι → L)) =
      Fintype.card {q // a q ≤ i ∧ b q ≤ j} := by
  classical
  rw [span_productImage K L a b hab, core_productImage]
  have he : coordinates L (fun q ↦ a q ≤ i) ⊓ coordinates L (fun q ↦ b q ≤ j) =
      coordinates L (fun q ↦ a q ≤ i ∧ b q ≤ j) := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩ q h
      by_cases ha : a q ≤ i
      · exact hy q (fun hb ↦ h ⟨ha,hb⟩)
      · exact hx q ha
    · intro hx
      exact ⟨fun q h ↦ hx q (fun hc ↦ h hc.1),fun q h ↦ hx q (fun hc ↦ h hc.2)⟩
  rw [he, (coordinatesEquiv L _).finrank_eq, Module.finrank_pi]

/-- Beyond all second cuts, the product image is the full terminal space as a base subspace. -/
theorem productImage_terminal (m : ℕ) (hm : ∀ q, b q ≤ m) : productImage K L a b m = ⊤ := by
  ext x
  simp [productImage, cutImage, hm]

#print axioms finrank_span_inf_core_productImage

end QuadraticChainRanks
