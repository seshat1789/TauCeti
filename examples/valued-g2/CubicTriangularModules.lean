import QuadraticTriangularModules
import CubicSpeciesClassification
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite indecomposable modules over the cubic triangular algebra

For a degree-three field extension `L/K`, a finite left module for the triangular algebra
with diagonal fields `K,L` and upper corner `L` is determined among indecomposables by
the pair of dimensions of its diagonal idempotent spaces. The six possible pairs are the
positive roots of G₂. The direct-product test concerns triangular-linear isomorphisms of
actual modules. Taking the upper corner recovers the reverse species arrow. Vertex
projections prove that every factor of a finite representation is finite dimensional.

The final regression computes the corner dimensions of the first-vertex simple module
over the triangular algebra for `𝔽₂ ⊂ 𝔽₈`. Developed with OpenAI Codex.
-/

open Module QuadraticSpecies SpeciesReflection QuadraticTriangular

namespace CubicTriangular

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable {W V : Type u} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [FiniteDimensional L W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem model_zero_iff (g : W →ₗ[K] V) :
    finrank K (Model K L g) = 0 ↔ Subsingleton W ∧ Subsingleton V := by
  have : FiniteDimensional K W := Module.Finite.trans L W
  change finrank K (V × W) = 0 ↔ _
  rw [Module.finrank_prod, Nat.add_eq_zero_iff, Module.finrank_zero_iff, Module.finrank_zero_iff, and_comm]

private theorem finite_left {F E A B : Type u} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (e : E ≃ₗ[F] A × B) : FiniteDimensional F A :=
  Module.Finite.of_surjective ((LinearMap.fst F A B).comp e.toLinearMap)
    (fun x ↦ ⟨e.symm (x,0), congrArg Prod.fst (e.apply_symm_apply _)⟩)

private theorem finite_right {F E A B : Type u} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (e : E ≃ₗ[F] A × B) : FiniteDimensional F B :=
  finite_left (e.trans (LinearEquiv.prodComm F A B))

variable (M : Type u) [AddCommGroup M] [Module (Triangular K L) M] [Module K M]
  [IsScalarTower K (Triangular K L) M] [FiniteDimensional K M]

omit [FiniteDimensional K M] in
/-- The actual module product test coincides with the arbitrary binary species decomposition test.
Projection through the vertex isomorphisms gives finite-dimensionality of every summand. -/
theorem moduleIndecomp_iff_arrow (g : W →ₗ[K] V) (E : M ≃ₗ[Triangular K L] Model K L g) :
    ModuleIndecomposable K L M ↔ ReverseIndecomp K L g := by
  have hdim := (E.restrictScalars K).finrank_eq
  have hn : 0 < finrank K M ↔ Nontrivial W ∨ Nontrivial V := by
    rw [hdim, Nat.pos_iff_ne_zero, ne_eq, model_zero_iff, not_and_or,
      not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial]
  constructor
  · rintro ⟨hm,hs⟩
    refine ⟨hn.mp hm,?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
    obtain ⟨A,B,sq⟩ := h
    have : FiniteDimensional L X := finite_left A
    have : FiniteDimensional L Y := finite_right A
    have : FiniteDimensional K P := finite_left B
    have : FiniteDimensional K Q := finite_right B
    have : FiniteDimensional K X := Module.Finite.trans L X
    have : FiniteDimensional K Y := Module.Finite.trans L Y
    let J := modelEquiv K L g (p.prodMap q) A B sq
    have hz := hs (Model K L p) (Model K L q) ⟨(E.trans J).trans (modelProdEquiv K L p q)⟩
    exact hz.imp (model_zero_iff p).mp (model_zero_iff q).mp
  · rintro ⟨hr,hs⟩
    refine ⟨hn.mpr hr,?_⟩
    intro P Q _ _ _ _ _ _ _ _ _ _ ⟨D⟩
    let p := cornerArrow K L P
    let q := cornerArrow K L Q
    let EP := moduleEquivCornerModel K L P
    let EQ := moduleEquivCornerModel K L Q
    let J := ((E.symm.trans D).trans (EP.prodCongr EQ)).trans (modelProdEquiv K L p q).symm
    have h := (model_isomorphic_iff K L g (p.prodMap q)).mp ⟨J⟩
    have hz := hs _ _ _ _ p q h
    rw [(EP.restrictScalars K).finrank_eq, (EQ.restrictScalars K).finrank_eq]
    exact hz.imp (model_zero_iff p).mpr (model_zero_iff q).mpr

theorem moduleIndecomp_iff_corner :
    ModuleIndecomposable K L M ↔ ReverseIndecomp K L (V := firstVertex K L M) (W := secondVertex K L M)
      (cornerArrow K L M) :=
  moduleIndecomp_iff_arrow M (cornerArrow K L M) (moduleEquivCornerModel K L M)

end CubicTriangular

open Module QuadraticSpecies SpeciesReflection QuadraticTriangular CubicSpecies

namespace CubicTriangular

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- A finite left module over the triangular algebra, tested for actual product decompositions. -/
structure IndecModule where
  carrier : Type u
  [add : AddCommGroup carrier]
  [act : Module (Triangular K L) carrier]
  [base : Module K carrier]
  [tower : IsScalarTower K (Triangular K L) carrier]
  [finite : FiniteDimensional K carrier]
  indecomp : ModuleIndecomposable K L carrier

attribute [instance] IndecModule.add IndecModule.act IndecModule.base IndecModule.tower IndecModule.finite

variable {K L}

abbrev IndecModule.Iso (M N : IndecModule K L) := Nonempty (M.carrier ≃ₗ[Triangular K L] N.carrier)

def moduleSetoid : Setoid (IndecModule K L) where
  r := IndecModule.Iso
  iseqv := ⟨fun _ ↦ ⟨LinearEquiv.refl _ _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

abbrev ModuleClasses (K L : Type u) [Field K] [Field L] [Algebra K L] :=
  Quotient (moduleSetoid (K := K) (L := L))

variable [FiniteDimensional K L]

/-- Taking the upper corner produces the reverse species representation of an actual module. -/
def IndecModule.corner (M : IndecModule K L) : IndecRep K L true where
  V := firstVertex K L M.carrier
  W := secondVertex K L M.carrier
  arrow := cornerArrow K L M.carrier
  indecomp := (moduleIndecomp_iff_corner M.carrier).mp M.indecomp

/-- An indecomposable species representation realized as an actual triangular module. -/
noncomputable def IndecModule.ofArrow (X : IndecRep K L true) : IndecModule K L := by
  have : FiniteDimensional K X.W := Module.Finite.trans L X.W
  exact {
    carrier := Model K L X.arrow
    indecomp := (moduleIndecomp_iff_arrow (Model K L X.arrow) X.arrow (LinearEquiv.refl _ _)).mpr X.indecomp }

/-- The two corner constructions are inverse on isomorphism classes. -/
noncomputable def moduleClassEquivArrows :
    ModuleClasses K L ≃ IndecomposableClasses K L true := by
  let f : ModuleClasses K L → IndecomposableClasses K L true :=
    Quotient.map IndecModule.corner (fun M N h ↦ (module_equiv_iff_corner K L M.carrier N.carrier).mp h)
  apply Equiv.ofBijective f
  constructor
  · intro M N
    induction M using Quotient.inductionOn with
    | _ M =>
      induction N using Quotient.inductionOn with
      | _ N =>
        intro h
        exact Quotient.sound ((module_equiv_iff_corner K L M.carrier N.carrier).mpr (Quotient.exact h))
  · intro X
    induction X using Quotient.inductionOn with
    | _ X =>
      exact ⟨Quotient.mk _ (IndecModule.ofArrow X), Quotient.sound (cornerModelIso K L X.arrow)⟩

omit [FiniteDimensional K L] in
/-- Each cubic triangular-module class is classified by its two idempotent vertex dimensions. -/
noncomputable def moduleClassEquivRoots (hc : finrank K L = 3) :
    ModuleClasses K L ≃ {p : ℕ × ℕ // PositiveRoot p.1 p.2} := by
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hc
  exact moduleClassEquivArrows.trans (classEquivRoots K L hc true)

omit [FiniteDimensional K L] in
theorem moduleClassEquivRoots_dimensions (hc : finrank K L = 3) (M : IndecModule K L) :
    (moduleClassEquivRoots hc (Quotient.mk _ M)).val =
      (finrank K (firstVertex K L M.carrier), finrank L (secondVertex K L M.carrier)) := rfl

omit [FiniteDimensional K L] in
noncomputable def moduleClassEquivFinSix (hc : finrank K L = 3) :
    ModuleClasses K L ≃ Fin 6 := (moduleClassEquivRoots hc).trans sixRoots.symm

omit [FiniteDimensional K L] in
theorem card_module_classes (hc : finrank K L = 3) : Nat.card (ModuleClasses K L) = 6 := by
  rw [Nat.card_congr (moduleClassEquivFinSix hc), Nat.card_fin]

omit [FiniteDimensional K L] in
theorem moduleIso_iff_corner_dimensions (hc : finrank K L = 3) (M N : IndecModule K L) :
    M.Iso N ↔ (finrank K (firstVertex K L M.carrier), finrank L (secondVertex K L M.carrier)) =
      (finrank K (firstVertex K L N.carrier), finrank L (secondVertex K L N.carrier)) := by
  constructor
  · intro h
    exact congrArg (fun c : ModuleClasses K L ↦ (moduleClassEquivRoots hc c).val)
      (Quotient.sound h : Quotient.mk _ M = Quotient.mk _ N)
  · intro h
    apply Quotient.exact (s := moduleSetoid)
    apply (moduleClassEquivRoots hc).injective
    exact Subtype.ext h

omit [FiniteDimensional K L] in
/-- Each of the six roots has an actual module representative with exactly that dimension vector. -/
noncomputable def representative (hc : finrank K L = 3) (p : {q : ℕ × ℕ // PositiveRoot q.1 q.2}) :
    IndecModule K L := ((moduleClassEquivRoots hc).symm p).out

omit [FiniteDimensional K L] in
theorem representative_dimensions (hc : finrank K L = 3) (p : {q : ℕ × ℕ // PositiveRoot q.1 q.2}) :
    let M := representative hc p
    (finrank K (firstVertex K L M.carrier), finrank L (secondVertex K L M.carrier)) = p.val := by
  dsimp only
  rw [← moduleClassEquivRoots_dimensions hc (representative hc p)]
  change ((moduleClassEquivRoots hc) (Quotient.mk _ ((moduleClassEquivRoots hc).symm p).out)).val = _
  rw [Quotient.out_eq, Equiv.apply_symm_apply]

end CubicTriangular

open Module QuadraticTriangular CubicTriangular

namespace CubicTriangular.Tests

abbrev K := ZMod 2
abbrev L := GaloisField 2 3
noncomputable abbrev W := (⊥ : Submodule L L)

/-- The upper-triangular module on the first coordinate alone. -/
private noncomputable abbrev g : W →ₗ[K] K := 0

private theorem simple_dim : finrank K (Model K L g) = 1 := by
  change finrank K (K × W) = 1
  rw [Module.finrank_prod, Module.finrank_self, (Module.finrank_zero_iff (R := K) (M := W)).mpr inferInstance, add_zero]

private theorem simple_indec : ModuleIndecomposable K L (Model K L g) := by
  refine ⟨by rw [simple_dim]; decide, ?_⟩
  intro P Q _ _ _ _ _ _ _ _ _ _ ⟨e⟩
  have h := (e.restrictScalars K).finrank_eq
  rw [simple_dim, Module.finrank_prod] at h
  omega

private noncomputable def simple : IndecModule K L where
  carrier := Model K L g
  indecomp := simple_indec

example : (moduleClassEquivRoots (GaloisField.finrank 2 (n := 3) (by decide)) (Quotient.mk _ simple)).val = (1,0) := by
  rw [moduleClassEquivRoots_dimensions]
  exact Prod.ext ((modelFirstEquiv K L g).finrank_eq.trans (Module.finrank_self K))
    ((modelSecondEquiv K L g).finrank_eq.trans ((Module.finrank_zero_iff (R := L) (M := W)).mpr inferInstance))

example : Nat.card (ModuleClasses K L) = 6 :=
  card_module_classes (GaloisField.finrank 2 (n := 3) (by decide))

#print axioms CubicTriangular.moduleIndecomp_iff_corner
#print axioms CubicTriangular.moduleClassEquivFinSix
#print axioms CubicTriangular.representative_dimensions
#print axioms CubicTriangular.moduleIso_iff_corner_dimensions

end CubicTriangular.Tests
