import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Tower

/-!
# A chain of base-field vertices terminating at a single quadratic-field line

For injective arrows, identify every preceding vertex with its image in the terminal
line. This gives a nested family of base-field subspaces of the quadratic extension.
Two such flags are equivalent by a terminal field-linear isomorphism exactly when
their base-field dimension functions agree.
-/
namespace TerminalFlags
open Module Submodule
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [LinearOrder ι]

private theorem eq_of_same_dim {F : ι → Submodule K L} (h : Monotone F) {i j : ι}
    (he : finrank K (F i) = finrank K (F j)) : F i = F j := by
  rcases le_total i j with hij | hji
  · exact Submodule.eq_of_le_of_finrank_le (h hij) he.ge
  · exact (Submodule.eq_of_le_of_finrank_le (h hji) he.le).symm

private theorem line_equiv {U W : Submodule K L} (hu : finrank K U = 1) (hw : finrank K W = 1) :
    ∃ e : L ≃ₗ[L] L, U.map (e.restrictScalars K).toLinearMap = W := by
  have hU : U ≠ ⊥ := fun h ↦ (by omega : finrank K U ≠ 0) (Submodule.finrank_eq_zero.mpr h)
  have hW : W ≠ ⊥ := fun h ↦ (by omega : finrank K W ≠ 0) (Submodule.finrank_eq_zero.mpr h)
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  let e := LinearEquiv.smulOfUnit (M := L) (Units.mk0 (y/x) (div_ne_zero hy0 hx0))
  have hxy : e x = y := by
    change (y/x)*x=y
    exact div_mul_cancel₀ _ hx0
  refine ⟨e,?_⟩
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hu hx hx0,
    eq_span_singleton_of_mem_of_finrank_eq_one hw hy hy0, Submodule.map_span]
  simp [hxy]

/-- In a quadratic field line, the ordered dimensions completely classify nested
families of base-field subspaces under a single terminal field-linear isomorphism. -/
theorem equivalent_iff_finrank (degree : finrank K L = 2)
    {F G : ι → Submodule K L} (hF : Monotone F) (hG : Monotone G) :
    (∃ e : L ≃ₗ[L] L, ∀ i, (F i).map (e.restrictScalars K).toLinearMap = G i) ↔
      ∀ i, finrank K (F i) = finrank K (G i) := by
  refine ⟨fun ⟨e,h⟩ i ↦ ?_,fun h ↦ ?_⟩
  · rw [← h i]
    exact ((e.restrictScalars K).submoduleMap (F i)).finrank_eq
  have extreme (e : L ≃ₗ[L] L) (i : ι) (h1 : finrank K (F i) ≠ 1) :
      (F i).map (e.restrictScalars K).toLinearMap = G i := by
    have hle := Submodule.finrank_le (F i)
    have hcases : finrank K (F i) = 0 ∨ finrank K (F i) = finrank K L := by omega
    rcases hcases with h0 | h2
    · have hF0 := Submodule.finrank_eq_zero.mp h0
      have hG0 := Submodule.finrank_eq_zero.mp ((h i).symm.trans h0)
      simp [hF0,hG0]
    · have hFt := Submodule.eq_top_of_finrank_eq h2
      have hGt := Submodule.eq_top_of_finrank_eq ((h i).symm.trans h2)
      rw [hFt,hGt,Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (e.restrictScalars K).surjective
  by_cases hl : ∃ i, finrank K (F i) = 1
  · obtain ⟨i,hi⟩ := hl
    obtain ⟨e,he⟩ := line_equiv hi ((h i).symm.trans hi)
    refine ⟨e,fun j ↦ ?_⟩
    by_cases hj : finrank K (F j) = 1
    · have hf := eq_of_same_dim hF (hj.trans hi.symm)
      have hg := eq_of_same_dim hG (((h j).symm.trans hj).trans ((h i).symm.trans hi).symm)
      rw [hf,hg,he]
    · exact extreme e j hj
  · exact ⟨LinearEquiv.refl L L,fun j ↦ extreme _ j (fun hj ↦ hl ⟨j,hj⟩)⟩

#print axioms equivalent_iff_finrank

omit [FiniteDimensional K L] in
/-- Every monotone dimension profile with values 0, 1, 2 occurs in a quadratic field line. -/
theorem exists_flag_of_profile (degree : finrank K L = 2) (d : ι → Fin 3) (hd : Monotone d) :
    ∃ F : ι → Submodule K L, Monotone F ∧ ∀ i, finrank K (F i) = (d i : ℕ) := by
  let family (u : Fin 3) : Submodule K L :=
    if u=0 then ⊥ else if u=1 then K ∙ (1 : L) else ⊤
  have hmono : Monotone family := by
    intro x y le
    fin_cases x <;> fin_cases y <;> simp_all [family]
  refine ⟨family ∘ d,hmono.comp hd,fun i ↦ ?_⟩
  change finrank K (family (d i)) = (d i : ℕ)
  generalize d i = u
  fin_cases u <;> simp [family,Submodule.finrank_eq_zero.mpr rfl,finrank_span_singleton,degree]

/-- An endomorphism of an inclusion flag has a map on each vertex and a terminal
field-linear map, with the commuting square into the terminal line at every vertex. -/
structure Endomorphism (F : ι → Submodule K L) where
  terminal : L →ₗ[L] L
  vertex : ∀ i, F i →ₗ[K] F i
  commute : ∀ i x, (vertex i x : L) = terminal x

omit [FiniteDimensional K L] [LinearOrder ι] in
/-- A flag ending in one field line has no nontrivial idempotent endomorphism, so
no nontrivial direct-sum decomposition can induce such a projection. -/
theorem endomorphism_idempotent {F : ι → Submodule K L} (a : Endomorphism F)
    (h : ∀ x, a.terminal (a.terminal x) = a.terminal x) :
    (a.terminal = 0 ∧ ∀ i, a.vertex i = 0) ∨ (a.terminal = LinearMap.id ∧ ∀ i, a.vertex i = LinearMap.id) := by
  have act (x : L) : a.terminal x = x * a.terminal 1 := by
    calc a.terminal x = a.terminal (x • (1 : L)) := by simp
         _ = _ := a.terminal.map_smul x 1
  have hc : a.terminal 1 * (a.terminal 1 - 1) = 0 := by
    rw [mul_sub,mul_one,← act, h,sub_self]
  rcases mul_eq_zero.mp hc with hz | ho
  · have term : a.terminal = 0 := LinearMap.ext fun x ↦ by simp [act x,hz]
    exact Or.inl ⟨term,fun i ↦ LinearMap.ext fun x ↦ Subtype.ext (by simp [a.commute,term])⟩
  · have ho' := sub_eq_zero.mp ho
    have term : a.terminal = LinearMap.id := LinearMap.ext fun x ↦ by simp [act x,ho']
    exact Or.inr ⟨term,fun i ↦ LinearMap.ext fun x ↦ Subtype.ext (by simp [a.commute,term])⟩

#print axioms exists_flag_of_profile
#print axioms endomorphism_idempotent
end TerminalFlags
