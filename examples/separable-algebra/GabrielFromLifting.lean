/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The final Morita composition follows TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Presentation.
The vertex lifts here come from a single Hochschild algebra section.
-/
import SplitSemisimpleSection
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Presentation
import Mathlib.LinearAlgebra.Matrix.Unique

open TensorProduct TauCeti
namespace HochschildLift
universe u v
variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Over any field, a split basic quotient gives a bound-quiver presentation. The section
of the entire radical quotient supplies the complete family of vertex idempotents. -/
theorem split_basic_presentation {n : ℕ} (E : (A ⧸ Ring.jacobson A) ≃ₐ[k] (Fin n → k)) :
    ∃ (_ : Quiver.{0} (Fin n)) (_ : ∀ i j : Fin n, Fintype (i ⟶ j))
      (F : pathAlgebra k (Fin n) →ₐ[k] A),
      Function.Surjective F ∧ IsAdmissibleIdeal (RingHom.ker F.toRingHom) := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨z,hz⟩ := separability_pi (D := fun _ : Fin n ↦ k)
    (fun _ ↦ (1:k) ⊗ₜ[k] (1:k)) (fun _ ↦ TauCeti.isSeparabilityIdempotent_one_tmul_one k)
  obtain ⟨s,hs⟩ := radical_quotient_section k A (separability_transport E.symm hz)
  let vertex (i : Fin n) : A := s (E.symm (Pi.single i 1))
  have hv : CompleteOrthogonalIdempotents vertex :=
    ((CompleteOrthogonalIdempotents.single fun _ : Fin n ↦ k).map E.symm.toRingHom).map s.toRingHom
  have hq (i : Fin n) : Ideal.Quotient.mk (Ring.jacobson A) (vertex i) = E.symm (Pi.single i 1) :=
    AlgHom.congr_fun hs _
  have hn (i : Fin n) : vertex i ≠ 0 := by
    intro h
    have h' := hq i
    rw [h, map_zero] at h'
    have hp : (Pi.single i (1:k)) = 0 := E.symm.injective (h'.symm.trans (map_zero _).symm)
    simpa using congrFun hp i
  have hspan : Submodule.span k (Set.range fun i ↦ Ideal.Quotient.mk (Ring.jacobson A) (vertex i)) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    have hy : y = ∑ i, E y i • Ideal.Quotient.mk (Ring.jacobson A) (vertex i) := by
      apply E.injective
      ext j
      simp [hq, Finset.sum_apply, Pi.single_apply]
    rw [hy]
    exact Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  obtain ⟨q,arrows,F,hF,hI,_,_,_⟩ := hv.exists_surjective_pathAlgebra_isAdmissibleIdeal_ker hn hspan
  exact ⟨q,arrows,F,hF,hI⟩

/-- A finite-dimensional basic algebra over an algebraically closed field has split basic
radical quotient. The proof uses the reducedness of that quotient to collapse each matrix block. -/
theorem isBasic_split_quotient [IsAlgClosed k] (hA : TauCeti.IsBasic A) :
    ∃ n, Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[k] (Fin n → k)) := by
  obtain ⟨hss,hred⟩ := hA
  obtain ⟨n,d,hd,⟨E⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (A ⧸ Ring.jacobson A)
  have hsub : ∀ i, Subsingleton (Fin (d i)) := by
    simpa only [isReduced_pi_iff, Matrix.isReduced_iff_subsingleton] using
      isReduced_of_injective E.symm E.symm.injective
  have scalar (i : Fin n) : Function.Bijective (Algebra.ofId k (Matrix (Fin (d i)) (Fin (d i)) k)) := by
    constructor
    · exact (algebraMap k _).injective
    · intro M
      refine ⟨M 0 0, ?_⟩
      ext p q
      rw [Subsingleton.elim p 0, Subsingleton.elim q 0]
      simp [Algebra.ofId, Matrix.algebraMap_eq_diagonal]
  exact ⟨n, ⟨E.trans (AlgEquiv.piCongrRight fun i ↦ (AlgEquiv.ofBijective _ (scalar i)).symm)⟩⟩

open scoped ModuleCat.Algebra in
/-- The project statement of Gabriel's theorem obtained using Hochschild lifting,
the existing arrow-layer construction and the existing full-corner Morita equivalence. -/
theorem gabriel_from_hochschild (k : Type v) (A : Type u) [Field k] [IsAlgClosed k]
    [Ring A] [Algebra k A] [FiniteDimensional k A] :
    ∃ (Q : Type) (_ : Quiver.{0} Q) (_ : Finite Q) (_ : ∀ i j : Q, Finite (i ⟶ j))
      (I : Ideal (pathAlgebra k Q)) (_ : I.IsTwoSided),
      IsAdmissibleIdeal I ∧ IsMoritaEquivalent k A (pathAlgebra k Q ⧸ I) := by
  have := IsSemiperfectRing.of_finite k A
  obtain ⟨e,he,hfull,hB⟩ := IsSemiperfectRing.exists_isIdempotentElem_full_isBasic_corner A
  obtain ⟨n,⟨E⟩⟩ := isBasic_split_quotient (k := k) hB
  obtain ⟨hQ,harr,F,hF,hI⟩ := split_basic_presentation E
  obtain ⟨⟨T⟩⟩ : IsMoritaEquivalent k he.Corner (pathAlgebra k (Fin n) ⧸ RingHom.ker F.toRingHom) :=
    .of_algEquiv k (Ideal.quotientKerAlgEquivOfSurjective hF).symm
  exact ⟨Fin n,hQ,inferInstance,fun _ _ ↦ inferInstance,RingHom.ker F.toRingHom,inferInstance,hI,
    ⟨⟨{ eqv := (he.cornerEquivalence hfull).trans T.eqv
        linear := he.cornerFunctor.instLinearComp T.eqv.functor }⟩⟩⟩

#print axioms split_basic_presentation
#print axioms isBasic_split_quotient
#print axioms gabriel_from_hochschild

end HochschildLift
