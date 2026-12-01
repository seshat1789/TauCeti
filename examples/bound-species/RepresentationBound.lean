import RepresentationAction

/-!
# Representations satisfying the relations

For any two-sided ideal of relations, the actions of the quotient on a fixed vector space
correspond to generator actions for which every relation acts by zero. Intertwining maps
are tested solely on coefficients and arrows.
-/
namespace SpeciesTensor
open GeneratorAction
variable {K S V : Type*} [Field K] [Ring S] [_root_.Algebra K S] [AddCommGroup V]
  [Module K V] [Module S V] [Module Sᵐᵒᵖ V]
variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable (R : Ideal (Algebra K S V)) [R.IsTwoSided]

private abbrev q := Ideal.Quotient.mkₐ K R

private theorem realize_restrict (f : Algebra K S V →ₐ[K] Module.End K M) :
    (restrict f).realize = f := representationEquiv.left_inv f

/-- Generator description of the actions of a bound tensor algebra on a fixed vector space. -/
def boundRepresentationEquiv : ((Algebra K S V ⧸ R) →ₐ[K] Module.End K M) ≃
    {a : GeneratorAction K S V M // ∀ x ∈ R, a.realize x = 0} where
  toFun f := ⟨restrict (f.comp (q R)),fun x hx ↦ by
    rw [realize_restrict, AlgHom.comp_apply]
    change f (Ideal.Quotient.mk R x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]⟩
  invFun a := Ideal.Quotient.liftₐ R a.1.realize a.2
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    rw [Ideal.Quotient.liftₐ_comp, realize_restrict]
  right_inv a := by
    apply Subtype.ext
    change restrict ((Ideal.Quotient.liftₐ R a.1.realize a.2).comp (q R)) = a.1
    rw [Ideal.Quotient.liftₐ_comp]
    exact representationEquiv.right_inv a.1

/-- Morphisms of bound tensor representations are exactly simultaneous intertwiners of
the coefficient and arrow operators. -/
theorem bound_intertwines_iff (F : (Algebra K S V ⧸ R) →ₐ[K] Module.End K M)
    (G : (Algebra K S V ⧸ R) →ₐ[K] Module.End K N) (f : M →ₗ[K] N) :
    (∀ y m, f (F y m) = G y (f m)) ↔
      (∀ s m, f (F (q R (base K S V s)) m) = G (q R (base K S V s)) (f m)) ∧
      (∀ v m, f (F (q R (arrow K S V v)) m) = G (q R (arrow K S V v)) (f m)) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ h _,fun _ ↦ h _⟩,fun h y ↦ ?_⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (intertwines_iff_generators (F.comp (q R)) (G.comp (q R)) f).2 h x

#print axioms boundRepresentationEquiv
#print axioms bound_intertwines_iff
end SpeciesTensor
