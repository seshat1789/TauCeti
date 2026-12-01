import TensorArrowIdeal
import SplitFirstOrder
import AverageSection
import TauCeti.Algebra.Algebra.Subalgebra.Nilpotent

/-!
# A bound tensor presentation from a separable quotient

The coefficient subalgebra and the chosen representatives of the first ideal layer
give the two families of generators. Reduction modulo the ideal square identifies
the first-order map. Nilpotence then gives surjectivity and the lower bound on
the ideal of relations.
-/
open MulOpposite TensorProduct
namespace SpeciesPresentation
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable (I : Ideal A) [I.IsTwoSided] (s : (A ⧸ I) →ₐ[K] A)

structure LayerLift where
  rep : FirstIdealLayer s I →ₗ[K] IdealModule s I
  section_rep : ∀ x, layerMap s I (rep x) = x
  left : ∀ (a : A ⧸ I) x, rep (a • x) = a • rep x
  right : ∀ (a : (A ⧸ I)ᵐᵒᵖ) x, rep (a • x) = a • rep x

theorem exists_layerLift {e : (A ⧸ I) ⊗[K] (A ⧸ I)}
    (he : TauCeti.IsSeparabilityIdempotent K (A ⧸ I) e) : Nonempty (LayerLift I s) := by
  obtain ⟨f,h,hL,hR⟩ := exists_bimodule_section he (layerMap s I) (layerMap_surjective s I)
    (layerMap_left s I) (layerMap_right s I)
  exact ⟨⟨f,h,hL,hR⟩⟩

namespace LayerLift
variable {I s} (r : LayerLift I s)
abbrev TensorRing := SpeciesTensor.Algebra K (A ⧸ I) (FirstIdealLayer s I)
abbrev arrows := SpeciesTensor.arrowIdeal K (A ⧸ I) (FirstIdealLayer s I)

noncomputable def realization : TensorRing (I := I) (s := s) →ₐ[K] A :=
  SpeciesTensor.lift s ((IdealModule.incl s I).comp r.rep)
    (fun a x ↦ by change IdealModule.incl s I (r.rep (a • x)) = _; rw [r.left]; rfl)
    (fun a x ↦ by change IdealModule.incl s I (r.rep (op a • x)) = _; rw [r.right]; rfl)

@[simp] theorem realization_base (a : A ⧸ I) :
    r.realization (SpeciesTensor.base K _ (FirstIdealLayer s I) a) = s a := SpeciesTensor.lift_base ..

@[simp] theorem realization_arrow (x : FirstIdealLayer s I) :
    r.realization (SpeciesTensor.arrow K _ (FirstIdealLayer s I) x) = IdealModule.incl s I (r.rep x) :=
  SpeciesTensor.lift_arrow ..

theorem reduction_square :
    (Ideal.Quotient.mkₐ K (I^2)).comp r.realization =
    (squareRealization I s).comp (SpeciesTensor.firstOrder K (A ⧸ I) (FirstIdealLayer s I)) := by
  apply SpeciesTensor.hom_ext
  · intro a
    calc
      _ = Ideal.Quotient.mkₐ K (I^2) (s a) := congrArg _ (r.realization_base a)
      _ = squareRealization I s (TrivSqZeroExt.inl a) := by
        change _ = squareCoeff s I a + layerIncl s I 0
        rw [map_zero,add_zero]
        rfl
      _ = _ := congrArg (squareRealization I s) (SpeciesTensor.firstOrder_base K (A ⧸ I) (FirstIdealLayer s I) a).symm
  · intro x
    calc
      _ = Ideal.Quotient.mk (I^2) (IdealModule.incl s I (r.rep x)) := congrArg _ (r.realization_arrow x)
      _ = squareRealization I s (TrivSqZeroExt.inr x) := by
        change _ = squareCoeff s I 0 + layerIncl s I x
        rw [← layerIncl_map,r.section_rep,map_zero,zero_add]
      _ = _ := congrArg (squareRealization I s) (SpeciesTensor.firstOrder_arrow K (A ⧸ I) (FirstIdealLayer s I) x).symm

/-- Every power of the arrow ideal maps into the corresponding power of I. -/
theorem arrow_pow_le_comap (n : ℕ) :
    arrows (I := I) (s := s)^n ≤ (I^n).comap r.realization.toRingHom := by
  have h : arrows (I := I) (s := s) ≤ I.comap r.realization.toRingHom := by
    apply (SpeciesTensor.arrowIdeal_le_iff K (A ⧸ I) (FirstIdealLayer s I) _).mpr
    intro x
    change r.realization (SpeciesTensor.arrow K _ _ x) ∈ I
    rw [realization_arrow]
    exact IdealModule.incl_mem s I _
  induction n with
  | zero => simp [Submodule.pow_zero,Ideal.one_eq_top]
  | succ n ih =>
    rw [Submodule.pow_succ (arrows (I := I) (s := s)),Ideal.mul_le]
    intro a ha b hb
    change r.realization (a*b) ∈ I^(n+1)
    rw [map_mul,Submodule.pow_succ]
    exact Ideal.mul_mem_mul (ih ha) (h hb)

theorem arrow_pow_le_ker {n : ℕ} (hn : I^n = ⊥) :
    arrows (I := I) (s := s)^n ≤ RingHom.ker r.realization.toRingHom := by
  intro x hx
  have h := r.arrow_pow_le_comap n hx
  change r.realization x ∈ I^n at h
  rwa [hn,Ideal.mem_bot] at h

variable (hs : (Ideal.Quotient.mkₐ K I).comp s = AlgHom.id K (A ⧸ I))
include hs

theorem surjective (hnil : IsNilpotent I) : Function.Surjective r.realization := by
  apply r.realization.surjective_of_nilpotent_ideal I hnil
  · intro a
    exact ⟨SpeciesTensor.base K _ _ a, by simpa using AlgHom.congr_fun hs a⟩
  · intro a ha
    let b := IdealModule.ofMem s I a ha
    let x := layerMap s I b
    let rep := IdealModule.incl s I (r.rep x)
    refine Submodule.mem_sup.mpr ⟨rep,⟨SpeciesTensor.arrow K _ _ x,r.realization_arrow x⟩,a-rep,?_,by abel⟩
    have h := congrArg (layerIncl s I) (r.section_rep x)
    change Ideal.Quotient.mk (I^2) rep = Ideal.Quotient.mk (I^2) a at h
    exact Ideal.Quotient.eq.mp h.symm

theorem ker_le_arrow_sq : RingHom.ker r.realization.toRingHom ≤ arrows (I := I) (s := s)^2 := by
  rw [← SpeciesTensor.ker_firstOrder]
  intro x hx
  change SpeciesTensor.firstOrder K (A ⧸ I) (FirstIdealLayer s I) x = 0
  apply (squareRealization_bijective I s hs).injective
  rw [map_zero,← show (Ideal.Quotient.mkₐ K (I^2)) (r.realization x) =
    squareRealization I s (SpeciesTensor.firstOrder K _ _ x) from AlgHom.congr_fun r.reduction_square x]
  rw [show r.realization x = 0 from hx,map_zero]

end LayerLift
end SpeciesPresentation
