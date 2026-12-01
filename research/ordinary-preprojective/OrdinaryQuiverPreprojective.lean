import TauCeti.RepresentationTheory.Quiver.Preprojective.Basic
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Map
import TauCeti.RepresentationTheory.Quiver.Zigzag.Orientation
import TauCeti.Combinatorics.Quiver.UnderlyingGraph
import TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.FiniteDimensional

/-!
# Ordinary finite quiver presentations of preprojective algebras

This file transports the signed relation through the path-algebra equivalence supplied
by Tau Ceti. For a finite connected quiver, the ordinary preprojective algebra over a
field is finite-dimensional exactly when its Tits form is positive definite.
-/

namespace OrdinaryPreprojective

section

open TauCeti _root_.Quiver TauCeti.PathAlgebra
variable (k : Type*) [CommRing k] {Q R : Type*} [Quiver Q] [Quiver R]
  [Fintype Q] [Fintype R] [∀ i j : Q, Fintype (i ⟶ j)] [∀ i j : R, Fintype (i ⟶ j)]

/-- Reindex the defining signed sum along arbitrary bijections on vertices and arrow fibers. -/
theorem map_relator (f : Q ⥤q R) (hv : Function.Bijective f.obj)
    (ha : ∀ i j, Function.Bijective (@Prefunctor.map _ _ _ _ f i j)) :
    mapAlgHom k f.symmetrify hv (preprojectiveRelator k Q) = preprojectiveRelator k R := by
  classical
  simp only [preprojectiveRelator_def, map_sum, map_sub]
  refine Fintype.sum_bijective _ hv _ _ fun i ↦ ?_
  refine Fintype.sum_bijective _ hv _ _ fun j ↦ ?_
  refine Fintype.sum_bijective _ (ha i j) _ _ fun a ↦ ?_
  simp only [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem,
    ← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul]
  rw [mapAlgHom_ofArrow k f.symmetrify hv (Symmetrify.of.map a),
    mapAlgHom_ofArrow k f.symmetrify hv (reverse (Symmetrify.of.map a))]
  rfl

/-- Descend a doubled path-algebra isomorphism which respects the signed global relator. -/
noncomputable def quotientCongr
    (e : pathAlgebra k (Symmetrify Q) ≃ₐ[k] pathAlgebra k (Symmetrify R))
    (h : e (preprojectiveRelator k Q) = preprojectiveRelator k R) :
    preprojectiveAlgebra k Q ≃ₐ[k] preprojectiveAlgebra k R :=
  AlgEquiv.ofAlgHom
    (preprojectiveLift ((preprojectiveMk k R).comp e.toAlgHom) (by simp [h]))
    (preprojectiveLift ((preprojectiveMk k Q).comp e.symm.toAlgHom) (by simp [← h]))
    (AlgHom.ext fun y ↦ by
      obtain ⟨x,rfl⟩ := preprojectiveMk_surjective k R y
      simp)
    (AlgHom.ext fun y ↦ by
      obtain ⟨x,rfl⟩ := preprojectiveMk_surjective k Q y
      simp)

end

section

open TauCeti TauCeti.DoubledQuiver _root_.Quiver TauCeti.PathAlgebra
variable {Q : Type*} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

abbrev SimpleFibers (Q : Type*) [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] :=
  ∀ i j : Q, Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) ≤ 1

variable (h : SimpleFibers Q)
private abbrev G := TauCeti.Quiver.underlyingGraph Q

/-- Select the dart if the original quiver has an arrow in that direction. -/
def presentationOrientation : Orientation (G (Q := Q)) where
  carrier := {d | Nonempty (d.fst ⟶ d.snd)}
  symm_mem_iff_notMem d := by
    change Nonempty (d.snd ⟶ d.fst) ↔ ¬ Nonempty (d.fst ⟶ d.snd)
    have hc := h d.fst d.snd
    constructor
    · intro hr hf
      have := Fintype.card_pos_iff.mpr hf
      have := Fintype.card_pos_iff.mpr hr
      omega
    · intro hn
      exact (TauCeti.Quiver.underlyingGraph_adj.mp d.adj).2.resolve_left hn

private abbrev O := OrientedQuiver (G (Q := Q)) (presentationOrientation h)
private abbrev vertex := OrientedQuiver.vertex (G (Q := Q)) (presentationOrientation h)

private noncomputable def arrows (i j : Q) : (i ⟶ j) ≃ (vertex h i ⟶ vertex h j) where
  toFun a := OrientedQuiver.arrow _ _ (TauCeti.Quiver.underlyingGraph_adj_of_hom a (by
    rintro rfl
    have := Fintype.card_pos_iff.mpr (Nonempty.intro a)
    have := h i i
    omega)) ⟨a⟩
  invFun a := Classical.choice (show Nonempty (i ⟶ j) from a.property)
  left_inv a := by
    have : Subsingleton (i ⟶ j) := Fintype.card_le_one_iff_subsingleton.mp (by have := h i j; omega)
    exact Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

private noncomputable def forward : Q ⥤q O h where
  obj := vertex h
  map := (arrows h _ _)

private noncomputable def backward : O h ⥤q Q where
  obj := (OrientedQuiver.vertexEquiv _ _).symm
  map := (arrows h _ _).symm

omit [Fintype Q] in
private theorem fb : (forward h).symmetrify.comp (backward h).symmetrify = Prefunctor.id _ := by
  apply Prefunctor.ext (F := (forward h).symmetrify.comp (backward h).symmetrify) (G := Prefunctor.id _) (fun _ ↦ rfl)
  intro x y a
  cases a with
  | inl a => exact congrArg Sum.inl ((arrows h _ _).symm_apply_apply a)
  | inr a => exact congrArg Sum.inr ((arrows h _ _).symm_apply_apply a)

omit [Fintype Q] in
private theorem bf : (backward h).symmetrify.comp (forward h).symmetrify = Prefunctor.id _ := by
  apply Prefunctor.ext (F := (backward h).symmetrify.comp (forward h).symmetrify) (G := Prefunctor.id _) (fun _ ↦ rfl)
  intro x y a
  cases a with
  | inl a => exact congrArg Sum.inl ((arrows h _ _).apply_symm_apply a)
  | inr a => exact congrArg Sum.inr ((arrows h _ _).apply_symm_apply a)

/-- The ordinary preprojective algebra is unchanged by replacing its simple arrow
fibers with the corresponding darts of the underlying graph, over any commutative ring. -/
noncomputable def presentationEquiv (k : Type*) [CommRing k] :
    preprojectiveAlgebra k Q ≃ₐ[k] preprojectiveAlgebra k (OrientedQuiver _ (presentationOrientation h)) := by
  apply quotientCongr k (mapAlgEquiv k (forward h).symmetrify (backward h).symmetrify (fb h) (bf h))
  rw [mapAlgEquiv_apply]
  apply map_relator
  intro i j
  exact (arrows h i j).bijective

end

section

open TauCeti TauCeti.Quiver

variable (k : Type*) [Field k] {Q : Type*} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- A Dynkin presentation with at most one arrow between each pair, in both
directions combined, gives a finite-dimensional preprojective algebra. -/
theorem finite_of_dynkin (h : SimpleFibers Q) {t : DynkinType}
    (e : underlyingGraph Q ≃g diagramGraph t.cartanMatrix) :
    FiniteDimensional k (preprojectiveAlgebra k Q) := by
  let := finiteDimensional_preprojectiveAlgebra_of_iso k e (presentationOrientation h)
  exact (presentationEquiv h k).symm.toLinearEquiv.finiteDimensional

/-- For an arbitrary finite connected ordinary quiver, including quivers with
loops and parallel arrows, its preprojective algebra is finite-dimensional
over any field exactly when its Tits form is positive definite. -/
theorem finite_iff_posDef (hc : (underlyingGraph Q).Connected) :
    FiniteDimensional k (preprojectiveAlgebra k Q) ↔ (titsForm Q).PosDef := by
  classical
  refine ⟨fun hf ↦ by_contra fun hn ↦ not_module_finite_preprojectiveAlgebra_of_not_posDef_titsForm k hn hf, ?_⟩
  intro hp
  have h := card_hom_add_card_hom_le_one_of_titsForm_posDef Q hp
  obtain ⟨_, _, _, ⟨e⟩⟩ := (SimpleGraph.posDef_graphCartanMatrix_iff hc).mp
    ((titsForm_posDef_iff_posDef_graphCartanMatrix Q h).mp hp)
  exact finite_of_dynkin k h e

end

end OrdinaryPreprojective
