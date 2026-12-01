import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Unimodular
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Representations of a two-vertex species over a quadratic field extension

Given a quadratic extension `K ⊂ L`, take vertex spaces `V` over `K` and `W` over `L`, and a
`K`-linear arrow `V → W`. Two such arrows are isomorphic when changes of basis over the respective
vertex fields give a commuting square. For finite-dimensional vertex spaces the proofs give the
four block multiplicities, their uniqueness, and a test for indecomposability against direct sums.
The reverse orientation has its own four-block normal form classified by the kernel and its `L`-linear span. The examples include
two equal-real-rank maps into `ℂ × ℂ` and decomposability tests over the field of four elements.

The representation-theory question was raised at
https://github.com/TauCetiProject/TauCetiReviewSite/issues/1261. For the valued Dynkin theorem see
C. M. Ringel, *The root posets*, Sanya lectures, p. 4. Developed with OpenAI Codex.
-/

open Module

namespace ValuedB2

variable {K V V' W W' : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- In coordinates adapted to the kernel, a linear map is projection to its range. -/
private theorem exists_ker_prod_range (f : V →ₗ[K] W) :
    ∃ B : V ≃ₗ[K] LinearMap.ker f × LinearMap.range f,
      ∀ v, (B v).2 = f.rangeRestrict v := by
  obtain ⟨q, hq⟩ := (LinearMap.ker f).exists_isCompl
  let p := (LinearMap.ker f).projectionOnto q hq
  exact ⟨LinearMap.equivProdOfSurjectiveOfIsCompl p f.rangeRestrict
    (Submodule.range_projectionOnto hq) (LinearMap.range_rangeRestrict f)
    (by simpa only [p, Submodule.ker_projectionOnto, LinearMap.ker_rangeRestrict] using hq.symm),
    fun _ ↦ rfl⟩

/-- A commuting square with invertible horizontal maps carries the range of its first arrow
onto the range of its second arrow. -/
theorem map_range_eq_of_intertwines (f : V →ₗ[K] W) (g : V' →ₗ[K] W')
    (E : W ≃ₗ[K] W') (A : V ≃ₗ[K] V') (h : ∀ v, E (f v) = g (A v)) :
    (LinearMap.range f).map E.toLinearMap = LinearMap.range g := by
  have heq : E.toLinearMap.comp f = g.comp A.toLinearMap := LinearMap.ext h
  rw [← LinearMap.range_comp, heq, A.range_comp]

/-- For finite-dimensional sources of equal dimension, any equivalence on targets that
carries one arrow's range onto the other's lifts to a commuting square of equivalences. -/
theorem exists_equiv_of_map_range_eq [FiniteDimensional K V] [FiniteDimensional K V']
    (f : V →ₗ[K] W) (g : V' →ₗ[K] W') (E : W ≃ₗ[K] W')
    (hd : finrank K V = finrank K V')
    (h : (LinearMap.range f).map E.toLinearMap = LinearMap.range g) :
    ∃ A : V ≃ₗ[K] V', ∀ v, E (f v) = g (A v) := by
  let R := (E.submoduleMap (LinearMap.range f)).trans (LinearEquiv.ofEq _ _ h)
  have hr := R.finrank_eq
  have hk : finrank K (LinearMap.ker f) = finrank K (LinearMap.ker g) := by
    have hf := f.finrank_range_add_finrank_ker
    have hg := g.finrank_range_add_finrank_ker
    omega
  let C := LinearEquiv.ofFinrankEq (LinearMap.ker f) (LinearMap.ker g) hk
  obtain ⟨B, hB⟩ := exists_ker_prod_range f
  obtain ⟨D, hD⟩ := exists_ker_prod_range g
  let A := (B.trans (C.prodCongr R)).trans D.symm
  refine ⟨A, fun v ↦ ?_⟩
  have hv : D (A v) = (C.prodCongr R) (B v) := D.apply_symm_apply _
  have hs := congrArg Prod.snd hv
  change (D (A v)).2 = R (B v).2 at hs
  rw [hD, hB] at hs
  exact congrArg Subtype.val hs.symm

end ValuedB2

open Module Submodule Set

namespace QuadraticSpecies

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  {W : Type*} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]

/-- The largest `L`-subspace contained in a given `K`-subspace. -/
def scalarCore (U : Submodule K W) : Submodule L W where
  carrier := {x | ∀ c : L, c • x ∈ U}
  zero_mem' := by simp
  add_mem' hx hy c := by simpa only [smul_add] using U.add_mem (hx c) (hy c)
  smul_mem' c x hx a := by simpa only [smul_smul] using hx (a*c)

private theorem scalarCore_le (U : Submodule K W) : (scalarCore K L U).restrictScalars K ≤ U := by
  intro x hx
  simpa only [one_smul] using hx (1 : L)

private theorem expand_scalar (B : Basis (Fin 2) K L) (h₀ : B 0 = 1) (c : L) (x : W) :
    c • x = B.repr c 0 • x + B 1 • (B.repr c 1 • x) := by
  have h := B.sum_repr c
  rw [Fin.sum_univ_two, h₀] at h
  calc
    c • x = (B.repr c 0 • (1 : L) + B.repr c 1 • B 1) • x := congrArg (· • x) h.symm
    _ = _ := by rw [add_smul, smul_assoc, one_smul, smul_assoc, smul_comm (B.repr c 1) (B 1)]

private theorem mem_scalarCore (B : Basis (Fin 2) K L) (h₀ : B 0 = 1) (U : Submodule K W)
    {x : W} (hx : x ∈ U) (ht : B 1 • x ∈ U) : x ∈ scalarCore K L U := by
  intro c
  rw [expand_scalar K L B h₀, smul_comm (B 1) (B.repr c 1)]
  exact U.add_mem (U.smul_mem _ hx) (U.smul_mem _ ht)

private theorem independent_mod_core (B : Basis (Fin 2) K L) (h₀ : B 0 = 1)
    {ι : Type*} [Fintype ι] (v : ι → W) (hv : LinearIndependent K v)
    (T : Submodule K W) (H : Submodule L W) (hm : ∀ i, v i ∈ T)
    (ht : ∀ x ∈ T, ∀ y ∈ T, x + B 1 • y ∈ H → x = 0 ∧ y = 0) :
    LinearIndependent L (fun i => H.mkQ (v i)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc i
  let a := ∑ j, B.repr (c j) 0 • v j
  let b := ∑ j, B.repr (c j) 1 • v j
  have ha : a ∈ T := Submodule.sum_mem _ (fun j _ => T.smul_mem _ (hm j))
  have hb : b ∈ T := Submodule.sum_mem _ (fun j _ => T.smul_mem _ (hm j))
  have hsum : a + B 1 • b = ∑ j, c j • v j := by
    dsimp only [a, b]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (expand_scalar K L B h₀ (c j) (v j)).symm
  have hmem : a + B 1 • b ∈ H := by
    rw [hsum, ← Submodule.Quotient.mk_eq_zero]
    change H.mkQ (∑ j, c j • v j) = 0
    simpa using hc
  obtain ⟨ha0, hb0⟩ := ht a ha b hb hmem
  have he := B.sum_repr (c i)
  rw [Fin.sum_univ_two, hv (fun j => B.repr (c j) 0) ha0 i,
    hv (fun j => B.repr (c j) 1) hb0 i, zero_smul, zero_smul, add_zero] at he
  exact he.symm

private theorem span_carriers {F E ι : Type*} [Field F] [AddCommGroup E] [Module F E]
    (S : Submodule F E) (b : Basis ι F S) : span F (range fun i => (b i : E)) = S := by
  have h := congrArg (Submodule.map S.subtype) b.span_eq
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, S.range_subtype] at h

/-- A subspace over the smaller field admits axes of two kinds. Both kinds together are
independent over `L`, and the two ranks determine how many axes there are of each kind. -/
theorem exists_axes [Algebra.IsQuadraticExtension K L] [FiniteDimensional L W] (U : Submodule K W) :
    ∃ (k t : ℕ) (a : Fin k → W) (b : Fin t → W), LinearIndependent L (Sum.elim a b) ∧
      (span L (range a)).restrictScalars K ⊔ span K (range b) = U ∧
      finrank K U = 2*k+t ∧ finrank L (span L (U : Set W)) = k+t := by
  classical
  have : FiniteDimensional K W := FiniteDimensional.trans K L W
  obtain ⟨B, h₀⟩ := Module.Free.isUnimodular_one.exists_basis_zero_eq (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  let H := scalarCore K L U
  have hHU : H.restrictScalars K ≤ U := scalarCore_le K L U
  obtain ⟨T, hd, hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq hHU
  have hTU : T ≤ U := hs ▸ le_sup_right
  have htot : ∀ x ∈ T, ∀ y ∈ T, x + B 1 • y ∈ H → x = 0 ∧ y = 0 := by
    intro x hx y hy hxy
    have hsum : x + B 1 • y ∈ U := hHU hxy
    have hby : B 1 • y ∈ U := by simpa using U.sub_mem hsum (hTU hx)
    have hyH := mem_scalarCore K L B h₀ U (hTU hy) hby
    have hy0 := Submodule.disjoint_def.mp hd y hyH hy
    have hxH : x ∈ H := by simpa [hy0] using hxy
    exact ⟨Submodule.disjoint_def.mp hd x hxH hx, hy0⟩
  let A := finBasis L H
  let C := finBasis K T
  let a := fun i => (A i : W)
  let b := fun i => (C i : W)
  have hbi : LinearIndependent K b := C.linearIndependent.map' T.subtype T.ker_subtype
  have hq := independent_mod_core K L B h₀ b hbi T H (fun i => (C i).property) htot
  have hi : LinearIndependent L (Sum.elim a b) := A.linearIndependent.sumElim_of_quotient b hq
  have ha : span L (range a) = H := span_carriers H A
  have hb : span K (range b) = T := span_carriers T C
  refine ⟨_, _, a, b, hi, by rw [ha, hb, hs], ?_, ?_⟩
  · have hdim := Submodule.finrank_sup_add_finrank_inf_eq (H.restrictScalars K) T
    rw [hs, hd.eq_bot, finrank_bot, add_zero] at hdim
    rw [hdim, ((H.restrictScalarsEquiv K).restrictScalars K).finrank_eq,
      ← Module.finrank_mul_finrank K L H, Algebra.IsQuadraticExtension.finrank_eq_two K L]
  · let S := span L (range (Sum.elim a b))
    have hspan : span L (U : Set W) = S := by
      apply le_antisymm
      · apply span_le.mpr
        change U ≤ S.restrictScalars K
        rw [← hs, ← ha, ← hb]
        refine sup_le (Submodule.restrictScalars_mono K (span_le.mpr ?_)) (span_le.mpr ?_)
        · rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
        · rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
      · apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        cases i with
        | inl i => exact Submodule.subset_span (hHU (A i).property)
        | inr i => exact Submodule.subset_span (hTU (C i).property)
    rw [hspan, show finrank L S = _ from finrank_span_eq_card hi]
    simp

end QuadraticSpecies

open Module Submodule Set

namespace QuadraticSpecies

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
variable {W W' : Type*} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W] [FiniteDimensional L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W'] [FiniteDimensional L W']

/-- Matching independent lists extends to a linear equivalence of equal-dimensional spaces. -/
private theorem match_axes {ι : Type*} {v : ι → W} {w : ι → W'} (hdim : finrank L W = finrank L W')
    (hv : LinearIndependent L v) (hw : LinearIndependent L w) :
    ∃ e : W ≃ₗ[L] W', ∀ i, e (v i) = w i := by
  let e₀ := LinearEquiv.ofFinrankEq W W' hdim
  have hv' : LinearIndependent L (fun i => e₀ (v i)) :=
    hv.map' e₀.toLinearMap (LinearMap.ker_eq_bot.mpr e₀.injective)
  let f := (Basis.span hv').equiv (Basis.span hw) (Equiv.refl ι)
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨e₀.trans e, fun i => ?_⟩
  change e (e₀ (v i)) = w i
  have h := (he (Basis.span hv' i)).symm
  simpa only [f, Basis.equiv_apply, Equiv.refl_apply, Basis.coe_span_apply] using h

private theorem map_span_axes {F E E' ι : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup E'] [Module F E'] (e : E ≃ₗ[F] E') (v : ι → E) (w : ι → E') (h : ∀ i, e (v i) = w i) :
    (span F (range v)).map e.toLinearMap = span F (range w) := by
  rw [Submodule.map_span, ← Set.range_comp]
  exact congrArg (fun f : ι → E' => span F (range f)) (funext h)

/-- The two subspace ranks and the ambient dimension classify base-field subspaces up to extension-field linear isomorphism. -/
theorem subspace_orbit_iff (U : Submodule K W) (U' : Submodule K W') :
    (∃ e : W ≃ₗ[L] W', U.map (e.restrictScalars K).toLinearMap = U') ↔
      finrank L W = finrank L W' ∧ finrank K U = finrank K U' ∧
        finrank L (span L (U : Set W)) = finrank L (span L (U' : Set W')) := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.finrank_eq, ((e.restrictScalars K).finrank_map_eq U).symm, ?_⟩
    have hs : (span L (U : Set W)).map e.toLinearMap =
        span L ((U.map (e.restrictScalars K).toLinearMap : Submodule K W') : Set W') := by
      rw [Submodule.map_span]
      rfl
    rw [← hs]
    exact (e.finrank_map_eq _).symm
  · rintro ⟨hambient, hr, hc⟩
    obtain ⟨k,t,a,b,hi,hU,hr₁,hc₁⟩ := exists_axes K L U
    obtain ⟨k',t',a',b',hi',hU',hr₂,hc₂⟩ := exists_axes K L U'
    obtain rfl : k = k' := by omega
    obtain rfl : t = t' := by omega
    obtain ⟨e, he⟩ := match_axes L hambient hi hi'
    have ha := map_span_axes e a a' (fun i => he (Sum.inl i))
    have hb := map_span_axes (e.restrictScalars K) b b' (fun i => he (Sum.inr i))
    change (span K (range b)).map (e.toLinearMap.restrictScalars K) = span K (range b') at hb
    refine ⟨e, ?_⟩
    change U.map (e.toLinearMap.restrictScalars K) = U'
    rw [← hU, ← hU', Submodule.map_sup, ← Submodule.restrictScalars_map, ha, hb]

variable {V V' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

/-- Isomorphism of representations of the species with vertex fields `K, L` and bimodule `L`. -/
def ArrowIsomorphic (f : V →ₗ[K] W) (g : V' →ₗ[K] W') : Prop :=
  ∃ (A : V ≃ₗ[K] V') (E : W ≃ₗ[L] W'), ∀ v, E (f v) = g (A v)

/-- Vertex dimensions, the base-field rank, and the extension-field span rank determine the isomorphism class. -/
theorem arrow_isomorphic_iff (f : V →ₗ[K] W) (g : V' →ₗ[K] W') :
    ArrowIsomorphic K L f g ↔ finrank K V = finrank K V' ∧ finrank L W = finrank L W' ∧
      finrank K (LinearMap.range f) = finrank K (LinearMap.range g) ∧
      finrank L (span L (LinearMap.range f : Set W)) = finrank L (span L (LinearMap.range g : Set W')) := by
  constructor
  · rintro ⟨A, E, h⟩
    have he := ValuedB2.map_range_eq_of_intertwines f g (E.restrictScalars K) A h
    exact ⟨A.finrank_eq, (subspace_orbit_iff K L _ _).mp ⟨E, he⟩⟩
  · rintro ⟨hV, hW, hr, hc⟩
    obtain ⟨E, he⟩ := (subspace_orbit_iff K L _ _).mpr ⟨hW, hr, hc⟩
    obtain ⟨A, hA⟩ := ValuedB2.exists_equiv_of_map_range_eq f g (E.restrictScalars K) hV he
    exact ⟨A, E, hA⟩

end QuadraticSpecies

open Module

namespace QuadraticSpecies

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

abbrev CanonicalSource (k s d : ℕ) := (Fin k → K) × (Fin s → K) × (Fin d → L)
abbrev CanonicalTarget (b s d : ℕ) := (Fin b → L) × (Fin s → L) × (Fin d → L)

private noncomputable def canonicalLive (b s d : ℕ) :
    ((Fin s → K) × (Fin d → L)) →ₗ[K] CanonicalTarget L b s d where
  toFun p := (0, fun i ↦ algebraMap K L (p.1 i), p.2)
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp [Algebra.smul_def]

noncomputable def canonicalArrow (k b s d : ℕ) :
    CanonicalSource K L k s d →ₗ[K] CanonicalTarget L b s d :=
  (canonicalLive K L b s d).comp (LinearMap.snd K _ _)

@[simp] theorem canonicalArrow_apply (k b s d : ℕ) (p : CanonicalSource K L k s d) :
    canonicalArrow K L k b s d p = (0, fun i ↦ algebraMap K L (p.2.1 i), p.2.2) := rfl

/-- The extension degree affects the source dimension and the base-field image rank.
The extension-field span is generated by the last two target blocks. -/
theorem canonicalArrow_ranks [Algebra.IsQuadraticExtension K L] (k b s d : ℕ) :
    finrank K (CanonicalSource K L k s d) = k + s + 2 * d ∧
    finrank L (CanonicalTarget L b s d) = b + s + d ∧
    finrank K (LinearMap.range (canonicalArrow K L k b s d)) = s + 2 * d ∧
    finrank L (Submodule.span L
      (LinearMap.range (canonicalArrow K L k b s d) : Set (CanonicalTarget L b s d))) = s + d := by
  classical
  have dims (n : ℕ) : finrank K (Fin n → L) = 2 * n := by
    simp [Module.finrank_pi_fintype, Algebra.IsQuadraticExtension.finrank_eq_two K L, Nat.mul_comm]
  have hinj : Function.Injective (canonicalLive K L b s d) := by
    intro p q h
    apply Prod.ext
    · funext i
      exact (algebraMap K L).injective (congrArg (fun z : CanonicalTarget L b s d ↦ z.2.1 i) h)
    · exact congrArg (fun z : CanonicalTarget L b s d ↦ z.2.2) h
  have hr : LinearMap.range (canonicalArrow K L k b s d) = LinearMap.range (canonicalLive K L b s d) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (fun x ↦ ⟨(0, x), rfl⟩))
  let S := Submodule.span L (LinearMap.range (canonicalArrow K L k b s d) : Set (CanonicalTarget L b s d))
  let J := LinearMap.inr L (Fin b → L) ((Fin s → L) × (Fin d → L))
  have hspan : S = LinearMap.range J := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨⟨y, z⟩, rfl⟩
      let e (i : Fin s) := canonicalArrow K L k b s d (0, Pi.single i 1, 0)
      have he (i : Fin s) : e i ∈ S := Submodule.subset_span ⟨_, rfl⟩
      have hz : canonicalArrow K L k b s d (0, 0, z) ∈ S := Submodule.subset_span ⟨_, rfl⟩
      have hsum : (∑ i, y i • e i) ∈ S := S.sum_mem (fun i _ ↦ S.smul_mem (y i) (he i))
      convert S.add_mem hsum hz using 1
      ext <;> simp [J, e, Pi.single_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, apply_ite]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [CanonicalSource, Module.finrank_prod, dims, Nat.add_assoc]
  · simp [CanonicalTarget, Module.finrank_prod, Nat.add_assoc]
  · rw [hr, LinearMap.finrank_range_of_inj hinj]
    simp [Module.finrank_prod, dims]
  · change finrank L S = _
    rw [hspan, LinearMap.finrank_range_of_inj (f := J) LinearMap.inr_injective]
    simp [Module.finrank_prod]

end QuadraticSpecies

open Module Submodule

namespace QuadraticSpecies

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
variable {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W] [FiniteDimensional L W]

/-- Numerical constraints for a base-field linear arrow with extension-field target. -/
theorem rank_bounds (f : V →ₗ[K] W) :
    let U := LinearMap.range f
    let r := finrank K U
    let c := finrank L (span L (U : Set W))
    r ≤ finrank K V ∧ c ≤ finrank L W ∧ c ≤ r ∧ r ≤ 2 * c := by
  dsimp only
  obtain ⟨k,t,_,_,_,_,hr,hc⟩ := exists_axes K L (LinearMap.range f)
  have hdim := f.finrank_range_add_finrank_ker
  exact ⟨by omega, Submodule.finrank_le _, by omega, by omega⟩

/-- The unique four block multiplicities can be read directly from the vertex dimensions and ranks. -/
theorem isomorphic_canonical_iff (f : V →ₗ[K] W) (k b s d : ℕ) :
    let r := finrank K (LinearMap.range f)
    let c := finrank L (span L (LinearMap.range f : Set W))
    ArrowIsomorphic K L f (canonicalArrow K L k b s d) ↔
      k = finrank K V - r ∧ b = finrank L W - c ∧ s = 2 * c - r ∧ d = r - c := by
  dsimp only
  obtain ⟨hV, hW, hR, hC⟩ := canonicalArrow_ranks K L k b s d
  rw [arrow_isomorphic_iff K L, hV, hW, hR, hC]
  obtain ⟨hr, hc, hcr, hrc⟩ := rank_bounds K L f
  omega

/-- Every finite-dimensional arrow is isomorphic to exactly one multiplicity tuple. -/
theorem existsUnique_canonical (f : V →ₗ[K] W) :
    ∃! q : ℕ × ℕ × ℕ × ℕ, ArrowIsomorphic K L f (canonicalArrow K L q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let r := finrank K (LinearMap.range f)
  let c := finrank L (span L (LinearMap.range f : Set W))
  refine ⟨(finrank K V - r, finrank L W - c, 2 * c - r, r - c),
    (isomorphic_canonical_iff K L _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨k, b, s, d⟩ h
  obtain ⟨hk, hb, hs, hd⟩ := (isomorphic_canonical_iff K L _ _ _ _ _).mp h
  exact Prod.ext hk (Prod.ext hb (Prod.ext hs hd))

end QuadraticSpecies

open Module Submodule

namespace QuadraticSpecies

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
variable {V V' W W' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W] [FiniteDimensional L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W'] [FiniteDimensional L W']

omit [Algebra K L] [Algebra.IsQuadraticExtension K L] [IsScalarTower K L W] [IsScalarTower K L W'] in
/-- All four arrow invariants are additive under a binary direct sum. -/
theorem prodMap_ranks (f : V →ₗ[K] W) (g : V' →ₗ[K] W') :
    finrank K (V × V') = finrank K V + finrank K V' ∧
    finrank L (W × W') = finrank L W + finrank L W' ∧
    finrank K (LinearMap.range (f.prodMap g)) =
      finrank K (LinearMap.range f) + finrank K (LinearMap.range g) ∧
    finrank L (span L (LinearMap.range (f.prodMap g) : Set (W × W'))) =
      finrank L (span L (LinearMap.range f : Set W)) +
      finrank L (span L (LinearMap.range g : Set W')) := by
  refine ⟨Module.finrank_prod .., Module.finrank_prod .., ?_, ?_⟩
  · rw [LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  · rw [LinearMap.range_prodMap]
    change finrank L (span L ((LinearMap.range f : Set W) ×ˢ (LinearMap.range g : Set W'))) = _
    rw [Submodule.span_prod_eq L (LinearMap.range f).zero_mem (LinearMap.range g).zero_mem,
      (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- A sum of coordinate models has componentwise-added multiplicities. -/
theorem canonicalArrow_prodMap_isomorphic (k b s d k' b' s' d' : ℕ) :
    ArrowIsomorphic K L ((canonicalArrow K L k b s d).prodMap (canonicalArrow K L k' b' s' d'))
      (canonicalArrow K L (k+k') (b+b') (s+s') (d+d')) := by
  apply (arrow_isomorphic_iff K L _ _).mpr
  obtain ⟨p₁,p₂,p₃,p₄⟩ := prodMap_ranks K L (canonicalArrow K L k b s d) (canonicalArrow K L k' b' s' d')
  obtain ⟨a₁,a₂,a₃,a₄⟩ := canonicalArrow_ranks K L k b s d
  obtain ⟨b₁,b₂,b₃,b₄⟩ := canonicalArrow_ranks K L k' b' s' d'
  obtain ⟨c₁,c₂,c₃,c₄⟩ := canonicalArrow_ranks K L (k+k') (b+b') (s+s') (d+d')
  exact ⟨by omega, by omega, by omega, by omega⟩

end QuadraticSpecies

open Module Submodule

namespace QuadraticSpecies

universe u v

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
variable {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W] [FiniteDimensional L W]

/-- A nonzero arrow admitting no direct sum decomposition into two nonzero finite arrows.
It suffices to test small summands since every finite arrow has a small canonical model. -/
def ArrowIndecomposable (f : V →ₗ[K] W) : Prop :=
  0 < finrank K V + finrank L W ∧
  ∀ (A : Type (max u v)) (B : Type v) (C : Type (max u v)) (D : Type v) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [Module L B] [IsScalarTower K L B] [FiniteDimensional L B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup D] [Module K D] [Module L D] [IsScalarTower K L D] [FiniteDimensional L D]
    (p : A →ₗ[K] B) (q : C →ₗ[K] D), ArrowIsomorphic K L f (p.prodMap q) →
    finrank K A + finrank L B = 0 ∨ finrank K C + finrank L D = 0

private theorem split_blocks (k b s d : ℕ) (h : 2 ≤ k+b+s+d) :
    ∃ i j l m i' j' l' m' : ℕ, k = i+i' ∧ b = j+j' ∧ s = l+l' ∧ d = m+m' ∧
      0 < i+j+l+m ∧ 0 < i'+j'+l'+m' := by
  by_cases hk : 0 < k
  · exact ⟨1,0,0,0,k-1,b,s,d, by omega⟩
  by_cases hb : 0 < b
  · exact ⟨0,1,0,0,k,b-1,s,d, by omega⟩
  by_cases hs : 0 < s
  · exact ⟨0,0,1,0,k,b,s-1,d, by omega⟩
  exact ⟨0,0,0,1,k,b,s,d-1, by omega⟩

/-- Precisely the four single-block isomorphism classes are indecomposable. -/
theorem indecomposable_iff_single_block (f : V →ₗ[K] W) (k b s d : ℕ)
    (hf : ArrowIsomorphic K L f (canonicalArrow K L k b s d)) :
    ArrowIndecomposable K L f ↔ k+b+s+d = 1 := by
  obtain ⟨fv, fw, fr, fc⟩ := (arrow_isomorphic_iff K L _ _).mp hf
  obtain ⟨cv, cw, cr, cc⟩ := canonicalArrow_ranks K L k b s d
  constructor
  · rintro ⟨hn, hj⟩
    by_contra hn1
    have htwo : 2 ≤ k+b+s+d := by omega
    obtain ⟨i,j,l,m,i',j',l',m',rfl,rfl,rfl,rfl,ha,hb⟩ := split_blocks _ _ _ _ htwo
    have hp := canonicalArrow_prodMap_isomorphic K L i j l m i' j' l' m'
    obtain ⟨av, aw, ar, ac⟩ := (arrow_isomorphic_iff K L _ _).mp hp
    have hzero := hj _ _ _ _ (canonicalArrow K L i j l m) (canonicalArrow K L i' j' l' m')
      ((arrow_isomorphic_iff K L _ _).mpr ⟨fv.trans av.symm, fw.trans aw.symm,
        fr.trans ar.symm, fc.trans ac.symm⟩)
    obtain ⟨v₁,w₁,-,-⟩ := canonicalArrow_ranks K L i j l m
    obtain ⟨v₂,w₂,-,-⟩ := canonicalArrow_ranks K L i' j' l' m'
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    intro A B C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q hpq
    obtain ⟨pv,pw,pr,-⟩ := (arrow_isomorphic_iff K L _ _).mp hpq
    obtain ⟨dv,dw,dr,-⟩ := prodMap_ranks K L p q
    obtain ⟨p₁,p₂,-,p₄⟩ := rank_bounds K L p
    obtain ⟨q₁,q₂,-,q₄⟩ := rank_bounds K L q
    omega

end QuadraticSpecies

open Module Submodule

namespace QuadraticSpecies

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
variable {W W' V V' : Type*}
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W] [FiniteDimensional L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W'] [FiniteDimensional L W']
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

/-- A commuting square for arrows from the extension-field vertex to the base-field vertex. -/
def ReverseArrowIsomorphic (f : W →ₗ[K] V) (g : W' →ₗ[K] V') : Prop :=
  ∃ (A : W ≃ₗ[L] W') (B : V ≃ₗ[K] V'), ∀ w, B (f w) = g (A w)

/-- In the reverse orientation it is the kernel, as a base-field subspace of the
extension-field source, whose two dimensions complete the vertex invariants. -/
theorem reverseArrow_isomorphic_iff (f : W →ₗ[K] V) (g : W' →ₗ[K] V') :
    ReverseArrowIsomorphic K L f g ↔ finrank L W = finrank L W' ∧ finrank K V = finrank K V' ∧
      finrank K (LinearMap.ker f) = finrank K (LinearMap.ker g) ∧
      finrank L (span L (LinearMap.ker f : Set W)) = finrank L (span L (LinearMap.ker g : Set W')) := by
  constructor
  · rintro ⟨A, B, sq⟩
    have hk : (LinearMap.ker f).map (A.restrictScalars K).toLinearMap = LinearMap.ker g := by
      ext w'
      constructor
      · rintro ⟨w, hw, rfl⟩
        change g (A w) = 0
        rw [← sq, LinearMap.mem_ker.mp hw, map_zero]
      · intro hw
        refine ⟨A.symm w', ?_, A.apply_symm_apply _⟩
        apply LinearMap.mem_ker.mpr
        apply B.injective
        rw [sq, A.apply_symm_apply, LinearMap.mem_ker.mp hw, map_zero]
    obtain ⟨ha, hr, hs⟩ := (subspace_orbit_iff K L _ _).mp ⟨A, hk⟩
    exact ⟨ha, B.finrank_eq, hr, hs⟩
  · rintro ⟨ha, hb, hr, hs⟩
    obtain ⟨A, hk⟩ := (subspace_orbit_iff K L _ _).mpr ⟨ha, hr, hs⟩
    let Q := Submodule.Quotient.equiv (LinearMap.ker f) (LinearMap.ker g) (A.restrictScalars K) hk
    let R := (f.quotKerEquivRange.symm.trans Q).trans g.quotKerEquivRange
    let B₀ := LinearEquiv.ofFinrankEq V V' hb
    let D := B₀.submoduleMap (LinearMap.range f)
    obtain ⟨E, hE⟩ := Submodule.exists_linearEquiv_restrict_eq (D.symm.trans R)
    refine ⟨A, B₀.trans E, fun w ↦ ?_⟩
    let x := f.quotKerEquivRange (Submodule.Quotient.mk w)
    have h := (hE (D x)).symm
    change E (B₀ (f w)) = g (A w)
    change E (B₀ (f w)) = (R (D.symm (D x)) : V') at h
    rw [D.symm_apply_apply] at h
    rw [h]
    change (g.quotKerEquivRange (Q (f.quotKerEquivRange.symm (f.quotKerEquivRange _))) : V') = _
    rw [f.quotKerEquivRange.symm_apply_apply]
    rfl

end QuadraticSpecies

open Module Submodule

namespace QuadraticSpecies

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

private noncomputable def reverseBasis : Basis (Fin 2) K L :=
  (Module.Free.isUnimodular_one.exists_basis_zero_eq
    (Algebra.IsQuadraticExtension.finrank_eq_two K L)).choose

private theorem reverseBasis_zero : reverseBasis K L 0 = 1 :=
  (Module.Free.isUnimodular_one.exists_basis_zero_eq
    (Algebra.IsQuadraticExtension.finrank_eq_two K L)).choose_spec

/-- The second coordinate in a basis starting with 1. Its kernel is the base field,
including for inseparable extensions in characteristic two. -/
noncomputable def reverseCoordinate : L →ₗ[K] K := (reverseBasis K L).coord 1

private theorem reverseCoordinate_algebraMap (x : K) :
    reverseCoordinate K L (algebraMap K L x) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, ← reverseBasis_zero K L, map_smul]
  simp [reverseCoordinate, Basis.coord_apply]

private theorem reverseCoordinate_kernel {x : L} (hx : reverseCoordinate K L x = 0) :
    ∃ c : K, algebraMap K L c = x := by
  let B := reverseBasis K L
  have h := B.sum_repr x
  change B.repr x 1 = 0 at hx
  rw [Fin.sum_univ_two, hx, zero_smul, add_zero, show B 0 = 1 from reverseBasis_zero K L] at h
  exact ⟨_, (Algebra.algebraMap_eq_smul_one _).trans h⟩

/-- The four multiplicities count target-only, source-only, coordinate, and identity blocks. -/
noncomputable def reverseCanonical (k b s d : ℕ) :
    CanonicalTarget L d s b →ₗ[K] CanonicalSource K L k s d where
  toFun w := (0, fun i ↦ reverseCoordinate K L (w.2.1 i), w.1)
  map_add' x y := by ext <;> simp
  map_smul' c w := by ext <;> simp

private theorem reverseCanonical_ker (k b s d : ℕ) :
    LinearMap.ker (reverseCanonical K L k b s d) = LinearMap.range (canonicalArrow K L 0 d s b) := by
  ext w
  constructor
  · intro hw
    change (0, fun i ↦ reverseCoordinate K L (w.2.1 i), w.1) = (0 : CanonicalSource K L k s d) at hw
    have hz : w.1 = 0 := congrArg Prod.snd (congrArg Prod.snd hw)
    have hc (i : Fin s) : reverseCoordinate K L (w.2.1 i) = 0 :=
      congrArg (fun z : CanonicalSource K L k s d ↦ z.2.1 i) hw
    choose c hc using fun i => reverseCoordinate_kernel K L (hc i)
    exact ⟨(0,c,w.2.2), Prod.ext hz.symm (Prod.ext (funext hc) rfl)⟩
  · rintro ⟨x,rfl⟩
    change (0, fun i ↦ reverseCoordinate K L (algebraMap K L (x.2.1 i)), 0) =
      (0 : CanonicalSource K L k s d)
    simp [reverseCoordinate_algebraMap]
    rfl

theorem reverseCanonical_ranks (k b s d : ℕ) :
    finrank L (CanonicalTarget L d s b) = d+s+b ∧
    finrank K (CanonicalSource K L k s d) = k+s+2*d ∧
    finrank K (LinearMap.ker (reverseCanonical K L k b s d)) = s+2*b ∧
    finrank L (span L (LinearMap.ker (reverseCanonical K L k b s d) : Set (CanonicalTarget L d s b))) = s+b := by
  rw [reverseCanonical_ker]
  obtain ⟨_,hw,hr,hc⟩ := canonicalArrow_ranks K L 0 d s b
  exact ⟨hw, (canonicalArrow_ranks K L k b s d).1, hr, hc⟩

variable {W V : Type*} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [FiniteDimensional L W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem reverse_rank_bounds (f : W →ₗ[K] V) :
    let r := finrank K (LinearMap.ker f)
    let c := finrank L (span L (LinearMap.ker f : Set W))
    c ≤ finrank L W ∧ c ≤ r ∧ r ≤ 2*c ∧ 2*finrank L W ≤ finrank K V + r := by
  dsimp only
  obtain ⟨k,t,_,_,_,_,hr,hc⟩ := exists_axes K L (LinearMap.ker f)
  have he := Module.finrank_mul_finrank K L W
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K L] at he
  have : FiniteDimensional K W := Module.Finite.trans L W
  have h := f.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_le (LinearMap.range f)
  exact ⟨Submodule.finrank_le _, by omega, by omega, by omega⟩

theorem reverse_isomorphic_canonical_iff (f : W →ₗ[K] V) (k b s d : ℕ) :
    let r := finrank K (LinearMap.ker f)
    let c := finrank L (span L (LinearMap.ker f : Set W))
    ReverseArrowIsomorphic K L f (reverseCanonical K L k b s d) ↔
      k = finrank K V + r - 2*finrank L W ∧ b = r-c ∧ s = 2*c-r ∧ d = finrank L W-c := by
  dsimp only
  obtain ⟨hw,hv,hr,hc⟩ := reverseCanonical_ranks K L k b s d
  rw [reverseArrow_isomorphic_iff, hw,hv,hr,hc]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := reverse_rank_bounds K L f
  omega

theorem reverse_existsUnique_canonical (f : W →ₗ[K] V) :
    ∃! q : ℕ × ℕ × ℕ × ℕ, ReverseArrowIsomorphic K L f (reverseCanonical K L q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let r := finrank K (LinearMap.ker f)
  let c := finrank L (span L (LinearMap.ker f : Set W))
  refine ⟨(finrank K V+r-2*finrank L W,r-c,2*c-r,finrank L W-c),
    (reverse_isomorphic_canonical_iff K L _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩, ?_⟩
  rintro ⟨k,b,s,d⟩ h
  obtain ⟨hk,hb,hs,hd⟩ := (reverse_isomorphic_canonical_iff K L _ _ _ _ _).mp h
  exact Prod.ext hk (Prod.ext hb (Prod.ext hs hd))

end QuadraticSpecies

open Module Submodule

namespace QuadraticSpecies

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
variable {V V' W W' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W] [FiniteDimensional L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W'] [FiniteDimensional L W']

/-- All four arrow invariants are additive under a binary direct sum. -/
theorem reverseProdMap_ranks (f : W →ₗ[K] V) (g : W' →ₗ[K] V') :
    finrank L (W × W') = finrank L W + finrank L W' ∧
    finrank K (V × V') = finrank K V + finrank K V' ∧
    finrank K (LinearMap.ker (f.prodMap g)) =
      finrank K (LinearMap.ker f) + finrank K (LinearMap.ker g) ∧
    finrank L (span L (LinearMap.ker (f.prodMap g) : Set (W × W'))) =
      finrank L (span L (LinearMap.ker f : Set W)) +
      finrank L (span L (LinearMap.ker g : Set W')) := by
  have : FiniteDimensional K W := Module.Finite.trans L W
  have : FiniteDimensional K W' := Module.Finite.trans L W'
  refine ⟨Module.finrank_prod .., Module.finrank_prod .., ?_, ?_⟩
  · rw [LinearMap.ker_prodMap, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  · rw [LinearMap.ker_prodMap]
    change finrank L (span L ((LinearMap.ker f : Set W) ×ˢ (LinearMap.ker g : Set W'))) = _
    rw [Submodule.span_prod_eq L (LinearMap.ker f).zero_mem (LinearMap.ker g).zero_mem,
      (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- A sum of coordinate models has componentwise-added multiplicities. -/
theorem reverseCanonical_prodMap_isomorphic (k b s d k' b' s' d' : ℕ) :
    ReverseArrowIsomorphic K L ((reverseCanonical K L k b s d).prodMap (reverseCanonical K L k' b' s' d'))
      (reverseCanonical K L (k+k') (b+b') (s+s') (d+d')) := by
  apply (reverseArrow_isomorphic_iff K L _ _).mpr
  obtain ⟨p₁,p₂,p₃,p₄⟩ := reverseProdMap_ranks K L (reverseCanonical K L k b s d) (reverseCanonical K L k' b' s' d')
  obtain ⟨a₁,a₂,a₃,a₄⟩ := reverseCanonical_ranks K L k b s d
  obtain ⟨b₁,b₂,b₃,b₄⟩ := reverseCanonical_ranks K L k' b' s' d'
  obtain ⟨c₁,c₂,c₃,c₄⟩ := reverseCanonical_ranks K L (k+k') (b+b') (s+s') (d+d')
  exact ⟨by omega, by omega, by omega, by omega⟩


universe u v

section

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
variable {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W] [FiniteDimensional L W]

/-- A nonzero arrow admitting no direct sum decomposition into two nonzero finite arrows.
It suffices to test small summands since every finite arrow has a small canonical model. -/
def ReverseArrowIndecomposable (f : W →ₗ[K] V) : Prop :=
  0 < finrank K V + finrank L W ∧
  ∀ (A : Type (max u v)) (B : Type v) (C : Type (max u v)) (D : Type v) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [Module L B] [IsScalarTower K L B] [FiniteDimensional L B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup D] [Module K D] [Module L D] [IsScalarTower K L D] [FiniteDimensional L D]
    (p : B →ₗ[K] A) (q : D →ₗ[K] C), ReverseArrowIsomorphic K L f (p.prodMap q) →
    finrank K A + finrank L B = 0 ∨ finrank K C + finrank L D = 0

/-- Precisely the four single-block isomorphism classes are indecomposable. -/
theorem reverseIndecomposable_iff_single_block (f : W →ₗ[K] V) (k b s d : ℕ)
    (hf : ReverseArrowIsomorphic K L f (reverseCanonical K L k b s d)) :
    ReverseArrowIndecomposable K L f ↔ k+b+s+d = 1 := by
  obtain ⟨fv, fw, fr, fc⟩ := (reverseArrow_isomorphic_iff K L _ _).mp hf
  obtain ⟨cv, cw, cr, cc⟩ := reverseCanonical_ranks K L k b s d
  constructor
  · rintro ⟨hn, hj⟩
    by_contra hn1
    have htwo : 2 ≤ k+b+s+d := by omega
    obtain ⟨i,j,l,m,i',j',l',m',rfl,rfl,rfl,rfl,ha,hb⟩ := split_blocks _ _ _ _ htwo
    have hp := reverseCanonical_prodMap_isomorphic K L i j l m i' j' l' m'
    obtain ⟨av, aw, ar, ac⟩ := (reverseArrow_isomorphic_iff K L _ _).mp hp
    have hzero := hj _ _ _ _ (reverseCanonical K L i j l m) (reverseCanonical K L i' j' l' m')
      ((reverseArrow_isomorphic_iff K L _ _).mpr ⟨fv.trans av.symm, fw.trans aw.symm,
        fr.trans ar.symm, fc.trans ac.symm⟩)
    obtain ⟨v₁,w₁,-,-⟩ := reverseCanonical_ranks K L i j l m
    obtain ⟨v₂,w₂,-,-⟩ := reverseCanonical_ranks K L i' j' l' m'
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    intro A B C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q hpq
    obtain ⟨pv,pw,pr,-⟩ := (reverseArrow_isomorphic_iff K L _ _).mp hpq
    obtain ⟨dv,dw,dr,-⟩ := reverseProdMap_ranks K L p q
    obtain ⟨p₁,p₂,p₃,p₄⟩ := reverse_rank_bounds K L p
    obtain ⟨q₁,q₂,q₃,q₄⟩ := reverse_rank_bounds K L q
    omega

end

end QuadraticSpecies

open Complex Module

namespace ValuedB2

/-- A real plane embedded as a complex coordinate line. -/
noncomputable def complexLineArrow : ℂ →ₗ[ℝ] ℂ × ℂ := LinearMap.inl ℝ ℂ ℂ

/-- A real plane whose two real axes are distinct complex coordinate axes. -/
noncomputable def realAxesArrow : ℂ →ₗ[ℝ] ℂ × ℂ :=
  (ofRealCLM.toLinearMap.comp reCLM.toLinearMap).prod
    (ofRealCLM.toLinearMap.comp imCLM.toLinearMap)

theorem complexLineArrow_ranks :
    finrank ℝ (LinearMap.range complexLineArrow) = 2 ∧
      finrank ℂ (Submodule.span ℂ (LinearMap.range complexLineArrow : Set (ℂ × ℂ))) = 1 := by
  have hr : Submodule.span ℂ (LinearMap.range complexLineArrow : Set (ℂ × ℂ)) =
      LinearMap.range (LinearMap.inl ℂ ℂ ℂ) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro _ ⟨z, rfl⟩
      exact Submodule.subset_span (show LinearMap.inl ℂ ℂ ℂ z ∈ LinearMap.range complexLineArrow
        from ⟨z, rfl⟩)
  exact ⟨(LinearMap.finrank_range_of_inj (f := LinearMap.inl ℝ ℂ ℂ) LinearMap.inl_injective).trans
      Complex.finrank_real_complex, by
    rw [hr, LinearMap.finrank_range_of_inj (f := LinearMap.inl ℂ ℂ ℂ) LinearMap.inl_injective,
      Module.finrank_self]⟩

theorem realAxesArrow_ranks :
    finrank ℝ (LinearMap.range realAxesArrow) = 2 ∧
      finrank ℂ (Submodule.span ℂ (LinearMap.range realAxesArrow : Set (ℂ × ℂ))) = 2 := by
  have hinj : Function.Injective realAxesArrow := by
    intro x y h
    apply Complex.ext
    · exact congrArg (fun w : ℂ × ℂ ↦ w.1.re) h
    · exact congrArg (fun w : ℂ × ℂ ↦ w.2.re) h
  let S := Submodule.span ℂ (LinearMap.range realAxesArrow : Set (ℂ × ℂ))
  have h₁ : ((1, 0) : ℂ × ℂ) ∈ S := by
    apply Submodule.subset_span
    refine ⟨1, ?_⟩
    change ((↑(1 : ℂ).re, ↑(1 : ℂ).im) : ℂ × ℂ) = _
    simp
  have h₂ : ((0, 1) : ℂ × ℂ) ∈ S := by
    apply Submodule.subset_span
    refine ⟨I, ?_⟩
    change ((↑I.re, ↑I.im) : ℂ × ℂ) = _
    simp
  have htop : S = ⊤ := by
    apply top_unique
    rintro ⟨x, y⟩ _
    simpa using S.add_mem (S.smul_mem x h₁) (S.smul_mem y h₂)
  refine ⟨(LinearMap.finrank_range_of_inj hinj).trans Complex.finrank_real_complex, ?_⟩
  change finrank ℂ S = 2
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self]

/-- The two arrows have the same real rank but no commuting square with a real source
equivalence and a complex target equivalence. -/
theorem not_equiv_complexLineArrow_realAxesArrow :
    ¬ ∃ (A : ℂ ≃ₗ[ℝ] ℂ) (E : (ℂ × ℂ) ≃ₗ[ℂ] ℂ × ℂ),
        ∀ v, E (complexLineArrow v) = realAxesArrow (A v) := by
  rintro ⟨A, E, h⟩
  have hr := map_range_eq_of_intertwines complexLineArrow realAxesArrow (E.restrictScalars ℝ) A h
  have hs : E '' (LinearMap.range complexLineArrow : Set (ℂ × ℂ)) =
      (LinearMap.range realAxesArrow : Set (ℂ × ℂ)) :=
    congrArg (fun U : Submodule ℝ (ℂ × ℂ) ↦ (U : Set (ℂ × ℂ))) hr
  have hd := E.finrank_map_eq (Submodule.span ℂ (LinearMap.range complexLineArrow : Set (ℂ × ℂ)))
  rw [Submodule.map_span, show E.toLinearMap '' (LinearMap.range complexLineArrow : Set (ℂ × ℂ)) =
      (LinearMap.range realAxesArrow : Set (ℂ × ℂ)) from hs, realAxesArrow_ranks.2,
    complexLineArrow_ranks.2] at hd
  contradiction

end ValuedB2

open Module

namespace QuadraticSpecies.RealExamples

local instance : Algebra.IsQuadraticExtension ℝ ℂ where
  finrank_eq_two' := Complex.finrank_real_complex

/-- `z ↦ (z,0)` is the full complex block plus a missed target coordinate. -/
theorem complex_line_blocks : ArrowIsomorphic ℝ ℂ ValuedB2.complexLineArrow (canonicalArrow ℝ ℂ 0 1 0 1) := by
  apply (isomorphic_canonical_iff ℝ ℂ _ _ _ _ _).mpr
  rw [ValuedB2.complexLineArrow_ranks.1, ValuedB2.complexLineArrow_ranks.2,
    Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self]
  decide

/-- `z ↦ (Re z, Im z)` is the direct sum of two real-inclusion blocks. -/
theorem real_axes_blocks : ArrowIsomorphic ℝ ℂ ValuedB2.realAxesArrow (canonicalArrow ℝ ℂ 0 0 2 0) := by
  apply (isomorphic_canonical_iff ℝ ℂ _ _ _ _ _).mpr
  rw [ValuedB2.realAxesArrow_ranks.1, ValuedB2.realAxesArrow_ranks.2,
    Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self]
  decide

end QuadraticSpecies.RealExamples

namespace QuadraticSpecies
namespace CharacteristicTwoCheck

abbrev K := ZMod 2
abbrev L := GaloisField 2 2

local instance : Algebra.IsQuadraticExtension K L where
  finrank_eq_two' := GaloisField.finrank 2 (by decide)

private theorem canonical_self (k b s d : ℕ) :
    ArrowIsomorphic K L (canonicalArrow K L k b s d) (canonicalArrow K L k b s d) :=
  ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun _ => rfl⟩

example : ArrowIndecomposable K L (canonicalArrow K L 0 0 0 1) :=
  (indecomposable_iff_single_block K L _ 0 0 0 1 (canonical_self ..)).mpr rfl

example : ¬ ArrowIndecomposable K L (canonicalArrow K L 0 0 1 1) := by
  rw [indecomposable_iff_single_block K L _ 0 0 1 1 (canonical_self ..)]
  decide


end CharacteristicTwoCheck
end QuadraticSpecies

namespace QuadraticSpecies
namespace ReverseCharacteristicTwoCheck

abbrev K := ZMod 2
abbrev L := GaloisField 2 2

local instance : Algebra.IsQuadraticExtension K L where
  finrank_eq_two' := GaloisField.finrank 2 (by decide)

example : ReverseArrowIndecomposable K L (reverseCanonical K L 0 0 1 0) :=
  (reverseIndecomposable_iff_single_block K L _ 0 0 1 0
    ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun _ => rfl⟩).mpr rfl

example : ¬ ReverseArrowIndecomposable K L (reverseCanonical K L 0 0 1 1) := by
  rw [reverseIndecomposable_iff_single_block K L _ 0 0 1 1
    ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun _ => rfl⟩]
  decide


end ReverseCharacteristicTwoCheck
end QuadraticSpecies

#print axioms QuadraticSpecies.exists_axes
#print axioms QuadraticSpecies.subspace_orbit_iff
#print axioms QuadraticSpecies.arrow_isomorphic_iff
#print axioms QuadraticSpecies.canonicalArrow_ranks
#print axioms QuadraticSpecies.isomorphic_canonical_iff
#print axioms QuadraticSpecies.existsUnique_canonical
#print axioms QuadraticSpecies.prodMap_ranks
#print axioms QuadraticSpecies.canonicalArrow_prodMap_isomorphic
#print axioms QuadraticSpecies.indecomposable_iff_single_block
#print axioms QuadraticSpecies.reverseArrow_isomorphic_iff
#print axioms QuadraticSpecies.reverse_existsUnique_canonical
#print axioms QuadraticSpecies.reverseIndecomposable_iff_single_block
#print axioms QuadraticSpecies.RealExamples.complex_line_blocks
#print axioms QuadraticSpecies.RealExamples.real_axes_blocks
#print axioms ValuedB2.not_equiv_complexLineArrow_realAxesArrow
