import ForkIsomorphism
namespace ValuedFork
open Module LinearMap
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

abbrev DimPair := {p : Fin 3 × Fin 3 // p.1 ≤ p.2}

/-- Canonical ordinary spaces of dimensions zero, one and two inside the terminal field. -/
def axis (i : Fin 3) : Submodule K L := if i=0 then ⊥ else if i=1 then K ∙ (1 : L) else ⊤

theorem axis_finrank (i : Fin 3) : finrank K (axis K L i) = i.val := by
  fin_cases i
  · exact Submodule.finrank_eq_zero.mpr rfl
  · exact finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)
  · exact (finrank_top K L).trans (Algebra.IsQuadraticExtension.finrank_eq_two K L)

omit [Algebra.IsQuadraticExtension K L] in
theorem axis_mono : Monotone (axis K L) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [axis]

private def incl (d : DimPair) : axis K L d.val.1 →ₗ[K] axis K L d.val.2 :=
  Submodule.inclusion (axis_mono K L d.property)

omit [Algebra.IsQuadraticExtension K L] in
private theorem retract_exists (d : DimPair) :
    ∃ r : axis K L d.val.2 →ₗ[K] axis K L d.val.1, r.comp (incl K L d) = LinearMap.id :=
  (incl K L d).exists_leftInverse_of_injective (ker_eq_bot.mpr (by
    intro x y he
    exact Subtype.ext (congrArg (fun z : axis K L d.val.2 ↦ (z : L)) he)))

/-- The arrow onto the sink retracts the smaller canonical space from the larger. -/
noncomputable def modelLeft (d : DimPair) := (retract_exists K L d).choose

def modelRight (d : DimPair) := (axis K L d.val.2).subtype

theorem model_indecomp (d : DimPair) : ForkIndecomp L (modelLeft K L d) (modelRight K L d) := by
  apply (fork_indecomp_iff (L := L) _ _).2
  exact ⟨fun x ↦ ⟨incl K L d x,LinearMap.congr_fun (retract_exists K L d).choose_spec x⟩,
    Subtype.val_injective,finrank_self L⟩

variable {A B T : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup T] [Module K T] [Module L T] [IsScalarTower K L T] [FiniteDimensional L T] [Nontrivial T]

theorem existsUnique_nonzero (f : B →ₗ[K] A) (t : B →ₗ[K] T) (hi : ForkIndecomp L f t) :
    ∃! d : DimPair, Nonempty (ForkIso L f t (modelLeft K L d) (modelRight K L d)) := by
  obtain ⟨sf,it,ht⟩ := (fork_indecomp_iff f t).1 hi
  let : FiniteDimensional K T := Module.Finite.trans L T
  let : FiniteDimensional K B := FiniteDimensional.of_injective t it
  have ab := LinearMap.finrank_le_finrank_of_surjective sf
  have bt := LinearMap.finrank_le_finrank_of_injective it
  have mul := Module.finrank_mul_finrank K L T
  rw [ht,Algebra.IsQuadraticExtension.finrank_eq_two,mul_one] at mul
  let d : DimPair := ⟨(⟨finrank K A,by omega⟩,⟨finrank K B,by omega⟩),ab⟩
  refine ⟨d,(forkIso_iff _ _ _ _ hi (model_indecomp K L d)).2 ⟨(axis_finrank K L d.val.1).symm,(axis_finrank K L d.val.2).symm⟩,?_⟩
  rintro c ⟨e⟩
  apply Subtype.ext
  exact Prod.ext (Fin.ext ((axis_finrank K L c.val.1).symm.trans e.sink.finrank_eq.symm))
    (Fin.ext ((axis_finrank K L c.val.2).symm.trans e.mid.finrank_eq.symm))

#print axioms existsUnique_nonzero
end ValuedFork
