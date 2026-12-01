import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import SpeciesBaseReflection
import SpeciesExtensionReflection
import SpeciesReflectionIndecomposables

/-!
# The six indecomposable types of a cubic field species

AI-assisted contribution to the valued-species question in TauCetiReviewSite issue 1261.
-/

section

namespace CubicSpecies

/-- Dimensions are listed in the order (base-field vertex, extension-field vertex). -/
def PositiveRoot (a b : ℕ) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨
  (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2)

theorem extension_reflection_roots (a b c : ℕ) (hc : b+c = a) :
    PositiveRoot a b ↔ PositiveRoot a c := by unfold PositiveRoot; omega

theorem base_reflection_roots (a b c : ℕ) (hc : a+c = 3*b) :
    PositiveRoot a b ↔ PositiveRoot c b := by unfold PositiveRoot; omega

/-- Six alternating surjective sink reflections of a nonzero cubic species cannot all exist. -/
theorem six_steps_impossible (a b c d e f g h : ℕ)
    (h₁ : b+c = a) (h₂ : a+d = 3*c) (h₃ : c+e = d)
    (h₄ : d+f = 3*e) (h₅ : e+g = f) (h₆ : f+h = 3*g) :
    a = 0 ∧ b = 0 := by omega

end CubicSpecies

end

section

namespace CubicSpecies

/-- Dimension-fibre data for the two orientations of a cubic species.  Existence and uniqueness
are kept separate so that uniqueness does not need a choice of representatives. -/
structure ReflectionFibres where
  existsAt : Bool → ℕ → ℕ → Prop
  atMostOne : Bool → ℕ → ℕ → Prop
  uniqueOfEmpty : ∀ o a b, ¬ existsAt o a b → atMostOne o a b
  baseAxis : ∀ o a, (existsAt o a 0 ↔ a = 1) ∧ atMostOne o a 0
  extensionAxis : ∀ o b, (existsAt o 0 b ↔ b = 1) ∧ atMostOne o 0 b
  extensionBound : ∀ o a b, 0 < a → existsAt o a b → b ≤ a
  baseBound : ∀ o a b, 0 < b → existsAt o a b → a ≤ 3*b
  extensionStep : ∀ o a b c, 0 < a → b+c = a →
    (existsAt o a b ↔ existsAt (!o) a c) ∧ (atMostOne (!o) a c → atMostOne o a b)
  baseStep : ∀ o a b c, 0 < b → a+c = 3*b →
    (existsAt o a b ↔ existsAt (!o) c b) ∧ (atMostOne (!o) c b → atMostOne o a b)

/-- A cubic species satisfying the reflection and endpoint laws has exactly one isomorphism
class of indecomposable representations at each positive root and none at other dimensions. -/
theorem ReflectionFibres.classify (D : ReflectionFibres) (o : Bool) (a b : ℕ) :
    (D.existsAt o a b ↔ PositiveRoot a b) ∧ D.atMostOne o a b := by
  suffices general : ∀ n o a b, a+b = n →
      (D.existsAt o a b ↔ PositiveRoot a b) ∧ D.atMostOne o a b from general _ o a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro o a b hn
    by_cases ha : a = 0
    · subst a
      obtain ⟨existsAxis, uniqueAxis⟩ := D.extensionAxis o b
      exact ⟨existsAxis.trans (by unfold PositiveRoot; omega), uniqueAxis⟩
    by_cases hb : b = 0
    · subst b
      obtain ⟨existsAxis, uniqueAxis⟩ := D.baseAxis o a
      exact ⟨existsAxis.trans (by unfold PositiveRoot; omega), uniqueAxis⟩
    by_cases reduceL : a < 2*b
    · by_cases bound : b ≤ a
      · let c := a-b
        have hc : b+c = a := by dsimp [c]; omega
        obtain ⟨existsStep, uniqueStep⟩ := D.extensionStep o a b c (by omega) hc
        obtain ⟨existsSmaller, uniqueSmaller⟩ := ih (a+c) (by omega) (!o) a c rfl
        exact ⟨existsStep.trans (existsSmaller.trans (extension_reflection_roots a b c hc).symm),
          uniqueStep uniqueSmaller⟩
      · have empty : ¬ D.existsAt o a b := fun e => bound (D.extensionBound o a b (by omega) e)
        have noRoot : ¬ PositiveRoot a b := by unfold PositiveRoot; omega
        exact ⟨iff_of_false empty noRoot, D.uniqueOfEmpty o a b empty⟩
    · by_cases bound : a ≤ 3*b
      · let c := 3*b-a
        have hc : a+c = 3*b := by dsimp [c]; omega
        obtain ⟨existsStep, uniqueStep⟩ := D.baseStep o a b c (by omega) hc
        obtain ⟨existsSmaller, uniqueSmaller⟩ := ih (c+b) (by omega) (!o) c b rfl
        exact ⟨existsStep.trans (existsSmaller.trans (base_reflection_roots a b c hc).symm),
          uniqueStep uniqueSmaller⟩
      · have empty : ¬ D.existsAt o a b := fun e => bound (D.baseBound o a b (by omega) e)
        have noRoot : ¬ PositiveRoot a b := by unfold PositiveRoot; omega
        exact ⟨iff_of_false empty noRoot, D.uniqueOfEmpty o a b empty⟩

end CubicSpecies

end

section

open Module QuadraticSpecies SpeciesReflection

namespace CubicSpecies

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

abbrev DirectedMap (o : Bool) (V W : Type u) [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] : Type u :=
  match o with
  | false => V →ₗ[K] W
  | true => W →ₗ[K] V

def DirectedIndecomp (o : Bool) (V W : Type u) [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W] :
    DirectedMap K o V W → Prop :=
  match o with
  | false => ForwardIndecomp K L
  | true => ReverseIndecomp K L

/-- A finite indecomposable species representation. The Boolean is false for an arrow V → W
and true for an arrow W → V. The base-field vertex V precedes the extension-field vertex W. -/
structure IndecRep (o : Bool) where
  V : Type u
  W : Type u
  [addV : AddCommGroup V]
  [modV : Module K V]
  [finiteV : FiniteDimensional K V]
  [addW : AddCommGroup W]
  [modKW : Module K W]
  [modLW : Module L W]
  [towerW : IsScalarTower K L W]
  [finiteW : FiniteDimensional L W]
  arrow : DirectedMap K o V W
  indecomp : DirectedIndecomp K L o V W arrow

attribute [instance] IndecRep.addV IndecRep.modV IndecRep.finiteV IndecRep.addW
  IndecRep.modKW IndecRep.modLW IndecRep.towerW IndecRep.finiteW

namespace IndecRep

variable {K L}
noncomputable abbrev a {o} (X : IndecRep K L o) := finrank K X.V
noncomputable abbrev b {o} (X : IndecRep K L o) := finrank L X.W

def Iso : {o : Bool} → IndecRep K L o → IndecRep K L o → Prop
  | false, X, Y => ArrowIsomorphic K L X.arrow Y.arrow
  | true, X, Y => ReverseArrowIsomorphic K L X.arrow Y.arrow

end IndecRep

def ExistsAt (o : Bool) (a b : ℕ) : Prop :=
  ∃ X : IndecRep K L o, X.a = a ∧ X.b = b

def AtMostOne (o : Bool) (a b : ℕ) : Prop :=
  ∀ X Y : IndecRep K L o, X.a = a → X.b = b → Y.a = a → Y.b = b → X.Iso Y

/-- One-sided reflection: the reflected object has the dimension of the opposite vertex
encoded by the equation, and an isomorphism of reflected objects lifts back. -/
structure VertexReflection (o : Bool) (atBase : Bool) where
  reflect (X : IndecRep K L o) (nonzero : 0 < (if atBase then X.b else X.a)) : IndecRep K L (!o)
  dimension (X : IndecRep K L o) (h) :
    let Y := reflect X h
    if atBase then Y.b = X.b ∧ X.a + Y.a = 3*X.b else Y.a = X.a ∧ X.b + Y.b = X.a
  detects (X Y : IndecRep K L o) (hx hy) :
    (reflect X hx).Iso (reflect Y hy) → X.Iso Y

end CubicSpecies

end

section

namespace CubicSpecies

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- Reflection at the base vertex with the degree of the field extension explicit. -/
structure BaseReflectionAt (degree : ℕ) (o : Bool) where
  reflect (X : IndecRep K L o) (nonzero : 0 < X.b) : IndecRep K L (!o)
  dimension (X : IndecRep K L o) (h) :
    let Y := reflect X h
    Y.b = X.b ∧ X.a + Y.a = degree * X.b
  detects (X Y : IndecRep K L o) (hx hy) :
    (reflect X hx).Iso (reflect Y hy) → X.Iso Y

end CubicSpecies

end

section

open Module QuadraticSpecies SpeciesReflection

namespace CubicSpecies

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private theorem zeroProduct {S E X Y : Type u} [Field S] [AddCommGroup E] [Module S E]
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    [Subsingleton E] (e : E ≃ₗ[S] X × Y) : Subsingleton X ∧ Subsingleton Y := by
  let : Subsingleton (X × Y) := e.surjective.subsingleton
  exact ⟨(show Function.Surjective (Prod.fst : X × Y → X) from Prod.fst_surjective).subsingleton,
    (show Function.Surjective (Prod.snd : X × Y → Y) from Prod.snd_surjective).subsingleton⟩

private theorem fieldProduct {S X Y : Type u} [Field S] [AddCommGroup X] [Module S X]
    [AddCommGroup Y] [Module S Y] (e : S ≃ₗ[S] X × Y) : Subsingleton X ∨ Subsingleton Y := by
  let : FiniteDimensional S (X × Y) := Module.Finite.equiv e
  let : FiniteDimensional S X := Module.Finite.of_surjective (LinearMap.fst S X Y) Prod.fst_surjective
  let : FiniteDimensional S Y := Module.Finite.of_surjective (LinearMap.snd S X Y) Prod.snd_surjective
  have h := e.finrank_eq
  rw [Module.finrank_self, Module.finrank_prod] at h
  by_cases hx : finrank S X = 0
  · exact Or.inl (Module.finrank_zero_iff.mp hx)
  · exact Or.inr (Module.finrank_zero_iff.mp (show finrank S Y = 0 by omega))

variable (K L) {W V : Type u} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V]

omit [IsScalarTower K L W] in
private theorem zeroOrientation :
    ForwardIndecomp K L (0 : V →ₗ[K] W) ↔ ReverseIndecomp K L (0 : W →ₗ[K] V) := by
  constructor
  · rintro ⟨hn,hs⟩
    refine ⟨hn, ?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
    obtain ⟨A,B,-⟩ := h
    exact hs X Y P Q 0 0 ⟨B,A, by simp⟩
  · rintro ⟨hn,hs⟩
    refine ⟨hn, ?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
    obtain ⟨A,B,-⟩ := h
    exact hs X Y P Q 0 0 ⟨B,A, by simp⟩

private theorem pureK (Z : Type u) [AddCommGroup Z] [Module K Z] [Module L Z] [IsScalarTower K L Z]
    [Subsingleton Z] : ForwardIndecomp K L (0 : K →ₗ[K] Z) := by
  refine ⟨Or.inr inferInstance, ?_⟩
  intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
  obtain ⟨A,B,-⟩ := h
  obtain ⟨hx,hy⟩ := zeroProduct B
  exact (fieldProduct A).imp (fun hp => ⟨hx,hp⟩) (fun hq => ⟨hy,hq⟩)

private theorem pureL (Z : Type u) [AddCommGroup Z] [Module K Z] [Subsingleton Z] :
    ForwardIndecomp K L (0 : Z →ₗ[K] L) := by
  refine ⟨Or.inl inferInstance, ?_⟩
  intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
  obtain ⟨A,B,-⟩ := h
  obtain ⟨hp,hq⟩ := zeroProduct A
  exact (fieldProduct B).imp (fun hx => ⟨hx,hp⟩) (fun hy => ⟨hy,hq⟩)

private theorem baseSimple (o : Bool) : ExistsAt K L o 1 0 := by
  let Z := Fin 0 → L
  have hz : finrank L Z = 0 := Module.finrank_zero_of_subsingleton
  cases o
  · exact ⟨{ V := K, W := Z, arrow := 0, indecomp := pureK K L Z }, Module.finrank_self K, hz⟩
  · exact ⟨{ V := K, W := Z, arrow := 0, indecomp := (zeroOrientation K L).mp (pureK K L Z) },
      Module.finrank_self K,hz⟩

private theorem extensionSimple (o : Bool) : ExistsAt K L o 0 1 := by
  let Z := Fin 0 → K
  have hz : finrank K Z = 0 := Module.finrank_zero_of_subsingleton
  cases o
  · exact ⟨{ V := Z, W := L, arrow := 0, indecomp := pureL K L Z }, hz, Module.finrank_self L⟩
  · exact ⟨{ V := Z, W := L, arrow := 0, indecomp := (zeroOrientation K L).mp (pureL K L Z) },
      hz, Module.finrank_self L⟩

private theorem pureIso {o : Bool} (X Y : IndecRep K L o) (ha : X.a = Y.a) (hb : X.b = Y.b)
    (h : X.a = 0 ∨ X.b = 0) : X.Iso Y := by
  let A := LinearEquiv.ofFinrankEq X.V Y.V ha
  let B := LinearEquiv.ofFinrankEq X.W Y.W hb
  cases o with
  | false =>
    refine ⟨A,B,?_⟩
    rcases h with h | h
    · let : Subsingleton X.V := Module.finrank_zero_iff.mp h
      intro v
      rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero, map_zero]
    · let : Subsingleton Y.W := Module.finrank_zero_iff.mp (hb ▸ h)
      exact fun _ => Subsingleton.elim _ _
  | true =>
    refine ⟨B,A,?_⟩
    rcases h with h | h
    · let : Subsingleton Y.V := Module.finrank_zero_iff.mp (ha ▸ h)
      exact fun _ => Subsingleton.elim _ _
    · let : Subsingleton X.W := Module.finrank_zero_iff.mp h
      intro w
      rw [Subsingleton.elim w 0, map_zero, map_zero, map_zero, map_zero]

theorem baseAxis (o : Bool) (a : ℕ) : (ExistsAt K L o a 0 ↔ a = 1) ∧ AtMostOne K L o a 0 := by
  refine ⟨⟨?_,fun h => h ▸ baseSimple K L o⟩, fun X Y h₁ h₂ h₃ h₄ =>
    pureIso K L X Y (h₁.trans h₃.symm) (h₂.trans h₄.symm) (Or.inr h₂)⟩
  rintro ⟨X,rfl,hb⟩
  let : Subsingleton X.W := Module.finrank_zero_iff.mp hb
  cases o with
  | true => exact reverse_target_dim_one K L X.arrow X.indecomp
  | false =>
    have h : X.arrow = 0 := Subsingleton.elim _ _
    have hi := X.indecomp
    change ForwardIndecomp K L X.arrow at hi
    rw [h] at hi
    exact reverse_target_dim_one K L _ ((zeroOrientation K L).mp hi)

theorem extensionAxis (o : Bool) (b : ℕ) :
    (ExistsAt K L o 0 b ↔ b = 1) ∧ AtMostOne K L o 0 b := by
  refine ⟨⟨?_,fun h => h ▸ extensionSimple K L o⟩, fun X Y h₁ h₂ h₃ h₄ =>
    pureIso K L X Y (h₁.trans h₃.symm) (h₂.trans h₄.symm) (Or.inl h₁)⟩
  rintro ⟨X,ha,rfl⟩
  let : Subsingleton X.V := Module.finrank_zero_iff.mp ha
  cases o with
  | false => exact forward_target_dim_one K L X.arrow X.indecomp
  | true =>
    have h : X.arrow = 0 := Subsingleton.elim _ _
    have hi := X.indecomp
    change ReverseIndecomp K L X.arrow at hi
    rw [h] at hi
    exact forward_target_dim_one K L _ ((zeroOrientation K L).mpr hi)

end CubicSpecies

end

section

namespace CubicSpecies

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private theorem extensionExists (E : ∀ o, VertexReflection K L o false)
    (o : Bool) (a b c : ℕ) (ha : 0 < a) (hc : b+c = a) :
    ExistsAt K L o a b → ExistsAt K L (!o) a c := by
  rintro ⟨X,hx,hb⟩
  have hn : 0 < X.a := hx ▸ ha
  let Y := (E o).reflect X hn
  obtain ⟨hy,hs⟩ : Y.a = X.a ∧ X.b + Y.b = X.a := (E o).dimension X hn
  exact ⟨Y, hy.trans hx, by omega⟩

private theorem baseExists (B : ∀ o, VertexReflection K L o true)
    (o : Bool) (a b c : ℕ) (hb : 0 < b) (hc : a+c = 3*b) :
    ExistsAt K L o a b → ExistsAt K L (!o) c b := by
  rintro ⟨X,ha,hx⟩
  have hn : 0 < X.b := hx ▸ hb
  let Y := (B o).reflect X hn
  obtain ⟨hy,hs⟩ : Y.b = X.b ∧ X.a + Y.a = 3*X.b := (B o).dimension X hn
  exact ⟨Y, by omega, hy.trans hx⟩

theorem classify_of_vertexReflections (B : ∀ o, VertexReflection K L o true)
    (E : ∀ o, VertexReflection K L o false)
    (baseAxis : ∀ o a, (ExistsAt K L o a 0 ↔ a = 1) ∧ AtMostOne K L o a 0)
    (extensionAxis : ∀ o b, (ExistsAt K L o 0 b ↔ b = 1) ∧ AtMostOne K L o 0 b)
    (o : Bool) (a b : ℕ) : (ExistsAt K L o a b ↔ PositiveRoot a b) ∧ AtMostOne K L o a b := by
  let D : ReflectionFibres := {
    existsAt := ExistsAt K L
    atMostOne := AtMostOne K L
    uniqueOfEmpty := fun _ _ _ h X _ ha hb _ _ => (h ⟨X,ha,hb⟩).elim
    baseAxis := baseAxis
    extensionAxis := extensionAxis
    extensionBound := by
      rintro o a b ha ⟨X,hx,hb⟩
      obtain ⟨_,hs⟩ : _ ∧ X.b + _ = X.a := (E o).dimension X (hx ▸ ha)
      omega
    baseBound := by
      rintro o a b hb ⟨X,ha,hx⟩
      obtain ⟨_,hs⟩ : _ ∧ X.a + _ = 3*X.b := (B o).dimension X (hx ▸ hb)
      omega
    extensionStep := by
      intro o a b c ha hc
      refine ⟨⟨extensionExists E o a b c ha hc, ?_⟩, ?_⟩
      · simpa only [Bool.not_not] using extensionExists E (!o) a c b ha (by omega)
      · intro uq X Y hxa hxb hya hyb
        have hx : 0 < X.a := hxa ▸ ha
        have hy : 0 < Y.a := hya ▸ ha
        obtain ⟨h₁,h₂⟩ : _ ∧ X.b + _ = X.a := (E o).dimension X hx
        obtain ⟨h₃,h₄⟩ : _ ∧ Y.b + _ = Y.a := (E o).dimension Y hy
        exact (E o).detects X Y hx hy (uq _ _ (h₁.trans hxa) (by omega) (h₃.trans hya) (by omega))
    baseStep := by
      intro o a b c hb hc
      refine ⟨⟨baseExists B o a b c hb hc, ?_⟩, ?_⟩
      · simpa only [Bool.not_not] using baseExists B (!o) c b a hb (by omega)
      · intro uq X Y hxa hxb hya hyb
        have hx : 0 < X.b := hxb ▸ hb
        have hy : 0 < Y.b := hyb ▸ hb
        obtain ⟨h₁,h₂⟩ : _ ∧ X.a + _ = 3*X.b := (B o).dimension X hx
        obtain ⟨h₃,h₄⟩ : _ ∧ Y.a + _ = 3*Y.b := (B o).dimension Y hy
        exact (B o).detects X Y hx hy (uq _ _ (by omega) (h₁.trans hxb) (by omega) (h₃.trans hyb)) }
  exact D.classify o a b

end CubicSpecies

end

section

open Module QuadraticSpecies

namespace CubicSpecies

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

namespace IndecRep

theorem iso_refl {o : Bool} (X : IndecRep K L o) : X.Iso X := by
  cases o <;> exact ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun _ => rfl⟩

theorem iso_symm {o : Bool} {X Y : IndecRep K L o} (h : X.Iso Y) : Y.Iso X := by
  cases o <;> obtain ⟨A,B,h⟩ := h <;> refine ⟨A.symm,B.symm,fun y => ?_⟩ <;>
    obtain ⟨x,rfl⟩ := A.surjective y <;> rw [A.symm_apply_apply, ← h, B.symm_apply_apply]

theorem iso_trans {o : Bool} {X Y Z : IndecRep K L o} (h : X.Iso Y) (h' : Y.Iso Z) : X.Iso Z := by
  cases o <;> obtain ⟨A,B,h⟩ := h <;> obtain ⟨C,D,h'⟩ := h' <;>
    exact ⟨A.trans C,B.trans D,fun x => (congrArg D (h x)).trans (h' (A x))⟩

theorem iso_dimensions {o : Bool} {X Y : IndecRep K L o} (h : X.Iso Y) :
    (X.a,X.b) = (Y.a,Y.b) := by
  cases o <;> obtain ⟨A,B,-⟩ := h
  · exact Prod.ext A.finrank_eq B.finrank_eq
  · exact Prod.ext B.finrank_eq A.finrank_eq

end IndecRep

def isoSetoid (K L : Type u) [Field K] [Field L] [Algebra K L] (o : Bool) :
    Setoid (IndecRep K L o) where
  r := IndecRep.Iso
  iseqv := ⟨IndecRep.iso_refl, IndecRep.iso_symm, IndecRep.iso_trans⟩

/-- Isomorphism classes of finite indecomposables, with the orientation fixed. -/
abbrev IndecomposableClasses (K L : Type u) [Field K] [Field L] [Algebra K L] (o : Bool) :=
  Quotient (isoSetoid K L o)

noncomputable def classDimensions {o : Bool} : IndecomposableClasses K L o → ℕ × ℕ :=
  Quotient.lift (fun X => (X.a,X.b)) (fun _ _ h => IndecRep.iso_dimensions h)

noncomputable def classEquivRootsOfClassification (o : Bool) (hc : ∀ a b,
    (ExistsAt K L o a b ↔ PositiveRoot a b) ∧ AtMostOne K L o a b) :
    IndecomposableClasses K L o ≃ {p : ℕ × ℕ // PositiveRoot p.1 p.2} := by
  let f (C : IndecomposableClasses K L o) : {p : ℕ × ℕ // PositiveRoot p.1 p.2} :=
    ⟨classDimensions C, Quotient.inductionOn C (fun X => (hc X.a X.b).1.mp ⟨X,rfl,rfl⟩)⟩
  apply Equiv.ofBijective f
  constructor
  · intro C D
    induction C using Quotient.inductionOn with
    | _ X =>
      induction D using Quotient.inductionOn with
      | _ Y =>
        intro h
        have hd : (X.a,X.b) = (Y.a,Y.b) := congrArg Subtype.val h
        exact Quotient.sound ((hc Y.a Y.b).2 X Y (congrArg Prod.fst hd) (congrArg Prod.snd hd) rfl rfl)
  · rintro ⟨⟨a,b⟩,hp⟩
    obtain ⟨X,ha,hb⟩ := (hc a b).1.mpr hp
    exact ⟨Quotient.mk _ X, Subtype.ext (Prod.ext ha hb)⟩

/-- The order lists the two simple roots first and then the roots with both vertices nonzero. -/
def rootAt : Fin 6 → ℕ × ℕ
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (1,1)
  | 3 => (2,1)
  | 4 => (3,1)
  | 5 => (3,2)

theorem rootAt_positive (i : Fin 6) : PositiveRoot (rootAt i).1 (rootAt i).2 := by
  fin_cases i <;> simp [rootAt,PositiveRoot]

noncomputable def sixRoots : Fin 6 ≃ {p : ℕ × ℕ // PositiveRoot p.1 p.2} := by
  apply Equiv.ofBijective (fun i => ⟨rootAt i,rootAt_positive i⟩)
  constructor
  · intro i j h
    have d : rootAt i = rootAt j := congrArg Subtype.val h
    exact (show Function.Injective rootAt by decide) d
  · rintro ⟨⟨a,b⟩,h⟩
    rcases h with h | h | h | h | h | h
    · exact ⟨0, Subtype.ext (Prod.ext h.1.symm h.2.symm)⟩
    · exact ⟨1, Subtype.ext (Prod.ext h.1.symm h.2.symm)⟩
    · exact ⟨2, Subtype.ext (Prod.ext h.1.symm h.2.symm)⟩
    · exact ⟨3, Subtype.ext (Prod.ext h.1.symm h.2.symm)⟩
    · exact ⟨4, Subtype.ext (Prod.ext h.1.symm h.2.symm)⟩
    · exact ⟨5, Subtype.ext (Prod.ext h.1.symm h.2.symm)⟩

end CubicSpecies

end

section

open Module Submodule QuadraticSpecies SpeciesReflection

namespace CubicSpecies

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

private noncomputable def kernelRep (X : IndecRep K L true) (h : 0 < X.b) : IndecRep K L false := by
  let _ := FiniteDimensional.trans K L X.W
  have : Nontrivial X.W := Module.nontrivial_of_finrank_pos h
  exact { V := LinearMap.ker X.arrow, W := X.W, arrow := kernelArrow K X.arrow,
          indecomp := (kernel_reflection_indecomp_iff K L X.arrow
            (reverse_surjective K L X.arrow X.indecomp)).mp X.indecomp }

private noncomputable def quotientRep (X : IndecRep K L false) (h : 0 < X.b) : IndecRep K L true := by
  let _ := FiniteDimensional.trans K L X.W
  have : Nontrivial X.W := Module.nontrivial_of_finrank_pos h
  let q := quotientArrow K X.arrow
  refine { V := X.W ⧸ LinearMap.range X.arrow, W := X.W, arrow := q, indecomp := ?_ }
  obtain ⟨A,B,sq⟩ := kernel_quotient_iso K L X.arrow (forward_injective K L X.arrow X.indecomp)
  apply (kernel_reflection_indecomp_iff K L q (Submodule.mkQ_surjective _)).mpr
  refine ⟨Or.inl inferInstance, ?_⟩
  intro Y Z P Q _ _ _ _ _ _ _ _ _ _ _ _ p r hp
  obtain ⟨C,D,hs⟩ := hp
  apply X.indecomp.2 Y Z P Q p r
  refine ⟨A.symm.trans C, B.symm.trans D, fun x ↦ ?_⟩
  have hx := sq (A.symm x)
  rw [A.apply_symm_apply] at hx
  change D (B.symm (X.arrow x)) = _
  rw [← hx,B.symm_apply_apply]
  exact hs _

/-- The source reflection and its dimension law for an extension of arbitrary finite degree. -/
theorem exists_base_source_reflection (X : IndecRep K L false) (hb : 0 < X.b) :
    ∃ Y : IndecRep K L true, Y.b = X.b ∧ X.a + Y.a = finrank K L * X.b := by
  let _ := FiniteDimensional.trans K L X.W
  have : Nontrivial X.W := Module.nontrivial_of_finrank_pos hb
  have hd := (LinearMap.range X.arrow).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj (forward_injective K L X.arrow X.indecomp),
    ← Module.finrank_mul_finrank K L X.W, Nat.add_comm] at hd
  exact ⟨quotientRep K L X hb,rfl,hd⟩

/-- Reflection at the base vertex of a finite field extension in either orientation. -/
noncomputable def baseReflectionAt (o : Bool) : BaseReflectionAt K L (finrank K L) o := by
  cases o with
  | true =>
    refine ⟨kernelRep K L, ?_, ?_⟩
    · intro X h
      have : Nontrivial X.W := Module.nontrivial_of_finrank_pos h
      have hd := kernelArrow_dimension K L X.arrow (reverse_surjective K L X.arrow X.indecomp)
      rw [Nat.add_comm] at hd
      exact ⟨rfl, hd⟩
    · intro X Y hx hy hi
      have : Nontrivial X.W := Module.nontrivial_of_finrank_pos hx
      have : Nontrivial Y.W := Module.nontrivial_of_finrank_pos hy
      exact (kernel_reflection_iso_iff K L X.arrow Y.arrow
        (reverse_surjective K L X.arrow X.indecomp) (reverse_surjective K L Y.arrow Y.indecomp)).mpr hi
  | false =>
    refine ⟨quotientRep K L, ?_, ?_⟩
    · intro X h
      let _ := FiniteDimensional.trans K L X.W
      have : Nontrivial X.W := Module.nontrivial_of_finrank_pos h
      have hd := (LinearMap.range X.arrow).finrank_quotient_add_finrank
      rw [LinearMap.finrank_range_of_inj (forward_injective K L X.arrow X.indecomp),
        ← Module.finrank_mul_finrank K L X.W, Nat.add_comm] at hd
      exact ⟨rfl, hd⟩
    · intro X Y hx hy hi
      have : Nontrivial X.W := Module.nontrivial_of_finrank_pos hx
      have : Nontrivial Y.W := Module.nontrivial_of_finrank_pos hy
      obtain ⟨A,B,sq⟩ := (kernel_reflection_iso_iff K L (quotientArrow K X.arrow) (quotientArrow K Y.arrow)
        (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _)).mp hi
      obtain ⟨C,D,hs⟩ := kernel_quotient_iso K L X.arrow (forward_injective K L X.arrow X.indecomp)
      obtain ⟨E,F,ht⟩ := kernel_quotient_iso K L Y.arrow (forward_injective K L Y.arrow Y.indecomp)
      refine ⟨(C.symm.trans A).trans E,(D.symm.trans B).trans F,fun x ↦ ?_⟩
      have h := hs (C.symm x)
      rw [C.apply_symm_apply] at h
      change F (B (D.symm (X.arrow x))) = _
      rw [← h,D.symm_apply_apply,sq,ht]
      rfl

/-- The cubic specialization, compatible with the cubic classification interface. -/
noncomputable def baseReflection (hc : finrank K L = 3) (o : Bool) : VertexReflection K L o true where
  reflect := (baseReflectionAt K L o).reflect
  dimension X h := by simpa only [hc, ite_true] using (baseReflectionAt K L o).dimension X h
  detects := (baseReflectionAt K L o).detects

end CubicSpecies

end

section

open Module TensorProduct Submodule ValuedReflection QuadraticSpecies SpeciesReflection

namespace CubicSpecies

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable (φ : L →ₗ[K] K) (hφ : φ ≠ 0)

omit [FiniteDimensional K L] in
private theorem forward_spans (X : IndecRep K L false) (hx : 0 < X.a) :
    Function.Surjective (X.arrow.liftBaseChange L) := by
  have : Nontrivial X.V := (Module.finrank_pos_iff (R := K)).mp hx
  rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange]
  exact forward_span_eq_top K L X.arrow X.indecomp

private theorem reverse_adj_inj (X : IndecRep K L true) (hx : 0 < X.a) :
    Function.Injective (adjoint φ hφ X.arrow) := by
  have : Nontrivial X.V := (Module.finrank_pos_iff (R := K)).mp hx
  exact reverseIndecomp_adjoint_injective φ hφ X.arrow X.indecomp

private noncomputable def forwardReflect (hφ : φ ≠ 0) (X : IndecRep K L false) (hx : 0 < X.a) : IndecRep K L true where
  V := X.V
  W := LinearMap.ker (X.arrow.liftBaseChange L)
  arrow := (extensionSink φ (V := X.V) (W := X.W) X.arrow : ↥(LinearMap.ker (X.arrow.liftBaseChange L)) →ₗ[K] X.V)
  indecomp := by
    change ReverseIndecomp K L (V := X.V) (W := ↥(LinearMap.ker (X.arrow.liftBaseChange L))) _
    exact (extension_reflection_indecomp_iff φ X.arrow hφ (forward_spans X hx)).mp X.indecomp

private noncomputable def reverseReflect (X : IndecRep K L true) (hx : 0 < X.a) : IndecRep K L false where
  V := X.V
  W := (L ⊗[K] X.V) ⧸ LinearMap.range (adjoint φ hφ X.arrow)
  arrow := extensionSource φ hφ X.arrow
  indecomp := (extension_reflection_indecomp_iff φ _ hφ (extensionSource_spans φ hφ X.arrow)).mpr
    (reverseIndecomp_of_iso (extensionSink_extensionSource_iso φ hφ X.arrow (reverse_adj_inj φ hφ X hx)) X.indecomp)

/-- Reflection at the extension-field vertex for either orientation. -/
noncomputable def extensionReflection (o : Bool) : VertexReflection K L o false := by
  cases o
  · exact {
      reflect := forwardReflect φ hφ
      dimension := fun X hx ↦ ⟨rfl, (Nat.add_comm ..).trans (extensionSink_finrank X.arrow (forward_spans X hx))⟩
      detects := fun X Y hx hy ↦ (extension_reflects_iso φ X.arrow Y.arrow hφ
        (forward_spans X hx) (forward_spans Y hy)).mpr }
  · refine {
      reflect := reverseReflect φ hφ
      dimension := fun X hx ↦ ⟨rfl, (Nat.add_comm ..).trans
        (extensionSource_finrank φ hφ X.arrow (reverse_adj_inj φ hφ X hx))⟩
      detects := ?_ }
    intro X Y hx hy h
    let x := extensionSource φ hφ X.arrow
    let y := extensionSource φ hφ Y.arrow
    have e := (extension_reflects_iso φ x y hφ (extensionSource_spans φ hφ X.arrow)
      (extensionSource_spans φ hφ Y.arrow)).mp h
    have ex := extensionSink_extensionSource_iso φ hφ X.arrow (reverse_adj_inj φ hφ X hx)
    have ey := extensionSink_extensionSource_iso φ hφ Y.arrow (reverse_adj_inj φ hφ Y hy)
    exact reverseIso_trans (reverseIso_symm ex) (reverseIso_trans e ey)

end CubicSpecies

end

section

/-!
# Finite indecomposables for the two-vertex species of a cubic field extension

For either orientation the base and extension dimensions give a bijection from isomorphism
classes to the six positive roots of G₂.  Decomposition is tested against arbitrary binary
direct sums of species representations.  The cubic field extension need not be separable.
-/

open Module

namespace CubicSpecies

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- At each positive root there is precisely one isomorphism class of indecomposables. -/
theorem classify (hc : finrank K L = 3) (o : Bool) (a b : ℕ) :
    (ExistsAt K L o a b ↔ PositiveRoot a b) ∧ AtMostOne K L o a b := by
  let : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hc
  obtain ⟨φ,hφ⟩ := ValuedReflection.exists_nonzero_functional K L
  exact classify_of_vertexReflections (baseReflection K L hc)
    (extensionReflection φ hφ) (baseAxis K L) (extensionAxis K L) o a b

/-- The bijection sends each isomorphism class to its vertex dimensions. -/
noncomputable def classEquivRoots (hc : finrank K L = 3) (o : Bool) :
    IndecomposableClasses K L o ≃ {p : ℕ × ℕ // PositiveRoot p.1 p.2} :=
  classEquivRootsOfClassification o (classify K L hc o)

theorem classEquivRoots_dimensions (hc : finrank K L = 3) (o : Bool)
    (C : IndecomposableClasses K L o) :
    (classEquivRoots K L hc o C).val = classDimensions C := rfl

/-- In particular, both orientations have exactly six isomorphism classes. -/
noncomputable def classEquivFinSix (hc : finrank K L = 3) (o : Bool) :
    IndecomposableClasses K L o ≃ Fin 6 := (classEquivRoots K L hc o).trans sixRoots.symm

theorem card_classes (hc : finrank K L = 3) (o : Bool) :
    Nat.card (IndecomposableClasses K L o) = 6 := by
  rw [Nat.card_congr (classEquivFinSix K L hc o), Nat.card_fin]

end CubicSpecies

end
