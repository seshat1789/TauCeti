import CubicSpeciesClassification
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite type for two-vertex species over a finite field extension

AI-assisted contribution to the valued-species question in TauCetiReviewSite issue 1261.
-/

section

open Module

namespace CubicSpecies

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- At degree one the last two pairs coincide, and at degree two they are distinct. -/
def SmallRoot (d a b : ℕ) : Prop :=
  (a,b) = (1,0) ∨ (a,b) = (0,1) ∨ (a,b) = (1,1) ∨ (a,b) = (d,1)

private theorem extBound (E : ∀ o, VertexReflection K L o false) {o}
    (X : IndecRep K L o) (ha : 0 < X.a) : X.b ≤ X.a := by
  obtain ⟨_,hs⟩ : _ ∧ X.b + _ = X.a := (E o).dimension X ha
  omega

/-- In degrees at most two, reflecting at the base vertex of a mixed root with a>b
gives a vector (c,b) with c<b. The extension reflection forces c=0. -/
private theorem shortRoot (d : ℕ) (hd : d ≤ 2) (B : ∀ o, BaseReflectionAt K L d o)
    (E : ∀ o, VertexReflection K L o false) {o} (X : IndecRep K L o) : SmallRoot d X.a X.b := by
  by_cases ha : X.a = 0
  · have hb := (extensionAxis K L o X.b).1.mp ⟨X,ha,rfl⟩
    exact Or.inr (Or.inl (Prod.ext ha hb))
  by_cases hb : X.b = 0
  · have h := (baseAxis K L o X.a).1.mp ⟨X,rfl,hb⟩
    exact Or.inl (Prod.ext h hb)
  have he := extBound E X (by omega)
  by_cases eq : X.a = X.b
  · let h : 0 < X.a := by omega
    let Y := (E o).reflect X h
    obtain ⟨h₁,h₂⟩ : Y.a = X.a ∧ X.b + Y.b = X.a := (E o).dimension X h
    have hu := (baseAxis K L (!o) X.a).1.mp ⟨Y,h₁,by omega⟩
    exact Or.inr (Or.inr (Or.inl (Prod.ext hu (by omega))))
  · let h : 0 < X.b := by omega
    let Y := (B o).reflect X h
    obtain ⟨h₁,h₂⟩ : Y.b = X.b ∧ X.a + Y.a = d*X.b := (B o).dimension X h
    have bound := Nat.mul_le_mul_right X.b hd
    have hy : Y.a = 0 := by
      by_contra hn
      have := extBound E Y (by omega)
      omega
    have hu := (extensionAxis K L (!o) X.b).1.mp ⟨Y,hy,h₁⟩
    rw [hu,mul_one,hy,add_zero] at h₂
    exact Or.inr (Or.inr (Or.inr (Prod.ext h₂ hu)))

private theorem smallExists (d : ℕ) (B : ∀ o, BaseReflectionAt K L d o)
    (E : ∀ o, VertexReflection K L o false) (o : Bool) (a b : ℕ) (h : SmallRoot d a b) :
    ExistsAt K L o a b := by
  rcases h with h | h | h | h <;> injection h with ha hb <;> subst a <;> subst b
  · exact (baseAxis K L o 1).1.mpr rfl
  · exact (extensionAxis K L o 1).1.mpr rfl
  · obtain ⟨X,ha,hb⟩ := (baseAxis K L (!o) 1).1.mpr rfl
    let hn : 0 < X.a := by omega
    let Y := (E (!o)).reflect X hn
    obtain ⟨h₁,h₂⟩ : Y.a = X.a ∧ X.b + Y.b = X.a := (E (!o)).dimension X hn
    have h : ExistsAt K L (!(!o)) 1 1 := ⟨Y,by omega,by omega⟩
    simpa only [Bool.not_not] using h
  · obtain ⟨X,ha,hb⟩ := (extensionAxis K L (!o) 1).1.mpr rfl
    let hn : 0 < X.b := by omega
    let Y := (B (!o)).reflect X hn
    obtain ⟨h₁,h₂⟩ : Y.b = X.b ∧ X.a + Y.a = d*X.b := (B (!o)).dimension X hn
    rw [ha,hb,zero_add,mul_one] at h₂
    have h : ExistsAt K L (!(!o)) d 1 := ⟨Y,h₂,h₁.trans hb⟩
    simpa only [Bool.not_not] using h

private theorem smallUnique (d : ℕ) (B : ∀ o, BaseReflectionAt K L d o)
    (E : ∀ o, VertexReflection K L o false) (o : Bool) (a b : ℕ) (h : SmallRoot d a b) :
    AtMostOne K L o a b := by
  rcases h with h | h | h | h <;> injection h with ha hb <;> subst a <;> subst b
  · exact (baseAxis K L o 1).2
  · exact (extensionAxis K L o 1).2
  · intro X Y xa xb ya yb
    have hx : 0 < X.a := by omega
    have hy : 0 < Y.a := by omega
    obtain ⟨h₁,h₂⟩ : _ ∧ X.b + _ = X.a := (E o).dimension X hx
    obtain ⟨h₃,h₄⟩ : _ ∧ Y.b + _ = Y.a := (E o).dimension Y hy
    exact (E o).detects X Y hx hy ((baseAxis K L (!o) 1).2 _ _ (h₁.trans xa)
      (by omega) (h₃.trans ya) (by omega))
  · intro X Y xa xb ya yb
    have hx : 0 < X.b := by omega
    have hy : 0 < Y.b := by omega
    obtain ⟨h₁,h₂⟩ : _ ∧ X.a + _ = d*X.b := (B o).dimension X hx
    obtain ⟨h₃,h₄⟩ : _ ∧ Y.a + _ = d*Y.b := (B o).dimension Y hy
    rw [xb,mul_one] at h₂
    rw [yb,mul_one] at h₄
    exact (B o).detects X Y hx hy ((extensionAxis K L (!o) 1).2 _ _ (by omega)
      (h₁.trans xb) (by omega) (h₃.trans yb))

/-- The complete dimension-vector classification at degrees one and two. -/
theorem classifySmall (K L : Type u) [Field K] [Field L] [Algebra K L]
    (d : ℕ) (hc : finrank K L = d) (hpos : 0 < d) (hd : d ≤ 2) (o : Bool) (a b : ℕ) :
    (ExistsAt K L o a b ↔ SmallRoot d a b) ∧ AtMostOne K L o a b := by
  let : FiniteDimensional K L := Module.finite_of_finrank_pos (hc ▸ hpos)
  obtain ⟨φ,hφ⟩ := ValuedReflection.exists_nonzero_functional K L
  let E := extensionReflection φ hφ
  let B : ∀ o, BaseReflectionAt K L d o := hc ▸ baseReflectionAt K L
  refine ⟨⟨fun ⟨X,ha,hb⟩ => ha ▸ hb ▸ shortRoot d hd B E X, smallExists d B E o a b⟩, ?_⟩
  intro X Y xa xb ya yb
  exact smallUnique d B E o _ _ (xa ▸ xb ▸ shortRoot d hd B E X) X Y xa xb ya yb

end CubicSpecies

end

section

open Module

namespace CubicSpecies

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Row i in the three- or four-row root list is the corresponding row of the cubic list. -/
def shortRootAt {n : ℕ} (h : n ≤ 6) (i : Fin n) : ℕ × ℕ := rootAt (i.castLE h)

private theorem shortRootAt_injective {n : ℕ} (h : n ≤ 6) : Function.Injective (shortRootAt h) := by
  intro i j ij
  have hh := (show Function.Injective rootAt by decide) ij
  exact Fin.ext (congrArg (fun x : Fin 6 => x.val) hh)

private theorem rootListOne (a b : ℕ) :
    SmallRoot 1 a b ↔ ∃ i : Fin 3, shortRootAt (by decide) i = (a,b) := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨2,h.symm⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> simp_all [SmallRoot,shortRootAt,rootAt,Prod.ext_iff]
    omega

private theorem rootListTwo (a b : ℕ) :
    SmallRoot 2 a b ↔ ∃ i : Fin 4, shortRootAt (by decide) i = (a,b) := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> simp_all [SmallRoot,shortRootAt,rootAt,Prod.ext_iff]
    omega

/-- An irredundant list of the dimensions of indecomposables enumerates their isomorphism
classes if each dimension pair determines at most one class. -/
private noncomputable def enumerate {n : ℕ} (o : Bool) (R : Fin n → ℕ × ℕ)
    (inj : Function.Injective R)
    (h : ∀ a b, (ExistsAt K L o a b ↔ ∃ i, R i = (a,b)) ∧ AtMostOne K L o a b) :
    {e : Fin n ≃ IndecomposableClasses K L o // ∀ i, classDimensions (e i) = R i} := by
  classical
  have he (i : Fin n) := (h (R i).1 (R i).2).1.mpr ⟨i,rfl⟩
  choose X hx using he
  let f (i : Fin n) : IndecomposableClasses K L o := Quotient.mk _ (X i)
  have dim (i) : classDimensions (f i) = R i := Prod.ext (hx i).1 (hx i).2
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,dim⟩
  · intro i j eq
    exact inj ((dim i).symm.trans ((congrArg classDimensions eq).trans (dim j)))
  · intro q
    induction q using Quotient.inductionOn with
    | _ Y =>
      obtain ⟨i,hi⟩ := (h Y.a Y.b).1.mp ⟨Y,rfl,rfl⟩
      exact ⟨i, Quotient.sound ((h Y.a Y.b).2 (X i) Y ((hx i).1.trans (congrArg Prod.fst hi))
        ((hx i).2.trans (congrArg Prod.snd hi)) rfl rfl)⟩

private noncomputable def enumOne (hc : finrank K L = 1) (o : Bool) :=
  enumerate (K := K) (L := L) o (shortRootAt (by decide : 3 ≤ 6)) (shortRootAt_injective _) fun a b =>
    let h := classifySmall K L 1 hc (by decide) (by decide) o a b
    ⟨h.1.trans (rootListOne a b),h.2⟩

private noncomputable def enumTwo (hc : finrank K L = 2) (o : Bool) :=
  enumerate (K := K) (L := L) o (shortRootAt (by decide : 4 ≤ 6)) (shortRootAt_injective _) fun a b =>
    let h := classifySmall K L 2 hc (by decide) (by decide) o a b
    ⟨h.1.trans (rootListTwo a b),h.2⟩

noncomputable def classEquivFinThree (hc : finrank K L = 1) (o : Bool) :
    IndecomposableClasses K L o ≃ Fin 3 := (enumOne hc o).val.symm

noncomputable def classEquivFinFour (hc : finrank K L = 2) (o : Bool) :
    IndecomposableClasses K L o ≃ Fin 4 := (enumTwo hc o).val.symm

theorem classEquivFinThree_dimensions (hc : finrank K L = 1) (o : Bool) (i : Fin 3) :
    classDimensions ((classEquivFinThree hc o).symm i) = shortRootAt (by decide) i :=
  (enumOne hc o).property i

theorem classEquivFinFour_dimensions (hc : finrank K L = 2) (o : Bool) (i : Fin 4) :
    classDimensions ((classEquivFinFour hc o).symm i) = shortRootAt (by decide) i :=
  (enumTwo hc o).property i

theorem card_classes_degree_one (hc : finrank K L = 1) (o : Bool) :
    Nat.card (IndecomposableClasses K L o) = 3 := by
  rw [Nat.card_congr (classEquivFinThree hc o), Nat.card_fin]

theorem card_classes_degree_two (hc : finrank K L = 2) (o : Bool) :
    Nat.card (IndecomposableClasses K L o) = 4 := by
  rw [Nat.card_congr (classEquivFinFour hc o), Nat.card_fin]

end CubicSpecies

end

section

open Module
namespace CubicSpecies
universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- In degree at least four, one full pair of source reflections preserves the dimension
inequality and strictly increases the extension-field dimension. -/
private theorem larger_forward (hd : 4 ≤ finrank K L) (X : IndecRep K L false)
    (hx : X.a + 2 ≤ 2 * X.b) :
    ∃ Z : IndecRep K L false, Z.a + 2 ≤ 2 * Z.b ∧ X.b + 2 ≤ Z.b := by
  have hb : 0 < X.b := by omega
  obtain ⟨Y,hb',ha'⟩ := exists_base_source_reflection K L X hb
  have h4 : 4 * X.b ≤ finrank K L * X.b := Nat.mul_le_mul_right _ hd
  have hpos : 0 < Y.a := by omega
  obtain ⟨φ,hφ⟩ := ValuedReflection.exists_nonzero_functional K L
  let R := extensionReflection φ hφ true
  let Z := R.reflect Y hpos
  have hZ : Z.a = Y.a ∧ Y.b + Z.b = Y.a := R.dimension Y hpos
  exact ⟨Z,by omega,by omega⟩

/-- Arbitrarily large extension-field vertex spaces occur among finite indecomposables
in both orientations, including over finite base fields and inseparable extensions. -/
theorem unbounded_extension_dimensions (hd : 4 ≤ finrank K L) (o : Bool) (n : ℕ) :
    ∃ X : IndecRep K L o, n ≤ X.b := by
  have grow (k : ℕ) : ∃ X : IndecRep K L false, X.a + 2 ≤ 2 * X.b ∧ k ≤ X.b := by
    induction k with
    | zero =>
      obtain ⟨X,ha,hb⟩ := ((extensionAxis K L false 1).1).mpr rfl
      exact ⟨X,by omega,by omega⟩
    | succ k ih =>
      obtain ⟨X,hx,hb⟩ := ih
      obtain ⟨Y,hy,hb'⟩ := larger_forward K L hd X hx
      exact ⟨Y,hy,by omega⟩
  obtain ⟨X,hx,hb⟩ := grow n
  cases o with
  | false => exact ⟨X,hb⟩
  | true =>
    obtain ⟨Y,hy,-⟩ := exists_base_source_reflection K L X (by omega)
    exact ⟨Y,hy ▸ hb⟩

/-- A degree of four already forces infinitely many distinct isomorphism classes. -/
theorem infinite_classes_of_four_le (hd : 4 ≤ finrank K L) (o : Bool) :
    Infinite (IndecomposableClasses K L o) := by
  constructor
  intro hfinite
  let b (c : IndecomposableClasses K L o) := (classDimensions c).2
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  obtain ⟨X,hX⟩ := unbounded_extension_dimensions K L hd o (B+1)
  have hb : X.b ≤ B := hB ⟨Quotient.mk _ X, rfl⟩
  omega

/-- At the affine boundary the forward source-reflection sequence has dimensions
`(4n,2n+1)`; the intervening reverse terms have dimensions `(4n+4,2n+1)`. -/
theorem quartic_dimension_families (hd : finrank K L = 4) (n : ℕ) :
    ExistsAt K L false (4*n) (2*n+1) ∧ ExistsAt K L true (4*n+4) (2*n+1) := by
  have forward (k : ℕ) : ExistsAt K L false (4*k) (2*k+1) := by
    induction k with
    | zero => exact (extensionAxis K L false 1).1.mpr rfl
    | succ k ih =>
      obtain ⟨X,ha,hb⟩ := ih
      obtain ⟨Y,hy,hs⟩ := exists_base_source_reflection K L X (by omega)
      rw [hd] at hs
      obtain ⟨φ,hφ⟩ := ValuedReflection.exists_nonzero_functional K L
      let R := extensionReflection φ hφ true
      have hpos : 0 < Y.a := by omega
      let Z := R.reflect Y hpos
      have hz : Z.a = Y.a ∧ Y.b + Z.b = Y.a := R.dimension Y hpos
      exact ⟨Z,by omega,by omega⟩
  refine ⟨forward n,?_⟩
  obtain ⟨X,ha,hb⟩ := forward n
  obtain ⟨Y,hy,hs⟩ := exists_base_source_reflection K L X (by omega)
  rw [hd] at hs
  exact ⟨Y,by omega,hy.trans hb⟩

end CubicSpecies

end

section

open Module
namespace CubicSpecies
universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- In the two-vertex species with vertex fields K,L and connecting bimodule L, the finite
indecomposable representations have finitely many isomorphism classes exactly in degrees
one, two and three. The statement covers either orientation. -/
theorem finite_classes_iff (o : Bool) :
    Finite (IndecomposableClasses K L o) ↔ finrank K L ≤ 3 := by
  constructor
  · intro h
    by_contra! hlarge
    have hinf := infinite_classes_of_four_le K L hlarge o
    exact hinf.not_finite h
  · intro h
    have hp : 0 < finrank K L := Module.finrank_pos
    have hd : finrank K L = 1 ∨ finrank K L = 2 ∨ finrank K L = 3 := by omega
    rcases hd with h1 | h2 | h3
    · exact Finite.of_equiv _ (classEquivFinThree h1 o).symm
    · exact Finite.of_equiv _ (classEquivFinFour h2 o).symm
    · exact Finite.of_equiv _ (classEquivFinSix K L h3 o).symm

end CubicSpecies

end
