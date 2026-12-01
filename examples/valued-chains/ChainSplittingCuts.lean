import ChainSplittingClassification
import RawChainIsomorphism

namespace TerminalFlags
open Module LinearMap
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  {m : ℕ}

private theorem flagExists (c : Cuts m) :
    ∃ F : Fin m → Submodule K L, Monotone F ∧ ∀ i, finrank K (F i) = ((profileEquivCuts.symm c).1 i : ℕ) :=
  exists_flag_of_profile (Algebra.IsQuadraticExtension.finrank_eq_two K L) _ (profileEquivCuts.symm c).2

noncomputable def cutSpace (c : Cuts m) := (flagExists K L c).choose

theorem cutSpace_finrank (c : Cuts m) (i : Fin m) :
    finrank K (cutSpace K L c i) = ((profileEquivCuts.symm c).1 i : ℕ) :=
  (flagExists K L c).choose_spec.2 i

/-- The actual raw chain attached to a cut has the prescribed image flag in the field line. -/
noncomputable def cutChain (c : Cuts m) : RawChain K L (fun i ↦ cutSpace K L c i) where
  into i := (cutSpace K L c i).subtype
  forward h := Submodule.inclusion ((flagExists K L c).choose_spec.1 h)
  compat _ _ := rfl
  forward_refl _ _ := rfl
  forward_trans _ _ _ := rfl

theorem cutChain_indecomp (c : Cuts m) : (cutChain K L c).ValuedIndecomp L :=
  (RawChain.valuedIndecomp_iff _).2 ⟨fun _ ↦ Subtype.val_injective,finrank_self L⟩

theorem cutChain_iso_iff (c d : Cuts m) :
    Nonempty (RawIso L (cutChain K L c) (cutChain K L d)) ↔ c = d := by
  refine ⟨fun ⟨e⟩ ↦ ?_,fun h ↦ ?_⟩
  · apply profileEquivCuts.symm.injective
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact (cutSpace_finrank K L c i).symm.trans ((e.node i).finrank_eq.trans (cutSpace_finrank K L d i))
  · subst d
    exact ⟨⟨LinearEquiv.refl _ _,fun _ ↦ LinearEquiv.refl _ _,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩⟩

variable {T : Type*} [AddCommGroup T] [Module K T] [Module L T] [IsScalarTower K L T]
  [FiniteDimensional L T] [Nontrivial T] {V : Fin m → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Each indecomposable with nonzero terminal vertex is isomorphic to exactly one actual cut model. -/
theorem existsUnique_cutChain (g : RawChain K T V) (hg : g.ValuedIndecomp L) :
    ∃! c : Cuts m, Nonempty (RawIso L g (cutChain K L c)) := by
  obtain ⟨hinj,ht⟩ := (g.valuedIndecomp_iff (L := L)).1 hg
  let e := (nonempty_linearEquiv_of_finrank_eq_one ht).some.symm
  have hT : finrank K T = 2 := (e.restrictScalars K).finrank_eq.trans (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  let : FiniteDimensional K T := (e.restrictScalars K).symm.finiteDimensional
  let (i : Fin m) : FiniteDimensional K (V i) := FiniteDimensional.of_injective (g.into i) (hinj i)
  have dimle (i : Fin m) := LinearMap.finrank_le_finrank_of_injective (hinj i)
  let d : Profile m := ⟨fun i ↦ ⟨finrank K (V i),by have := dimle i; omega⟩,by
    intro i j h
    apply Fin.mk_le_mk.mpr
    apply LinearMap.finrank_le_finrank_of_injective (f := g.forward h)
    intro x y he
    exact hinj i ((g.compat h x).symm.trans ((congrArg (g.into j) he).trans (g.compat h y)))⟩
  refine ⟨profileEquivCuts d,?_,?_⟩
  · apply (rawIso_iff_finrank_of_terminal_lines g _ (Algebra.IsQuadraticExtension.finrank_eq_two K L) ht
      (finrank_self L) hinj (fun _ ↦ Subtype.val_injective)).2
    intro i
    rw [cutSpace_finrank,Equiv.symm_apply_apply]
  · rintro c ⟨u⟩
    apply profileEquivCuts.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact (cutSpace_finrank K L c i).symm.trans (u.node i).finrank_eq.symm

#print axioms cutChain_indecomp
#print axioms cutChain_iso_iff
#print axioms existsUnique_cutChain
end TerminalFlags
