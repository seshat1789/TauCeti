import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import QuadraticSpeciesClassification

/-!
# Reflection by kernels and quotients at the base-field vertex

AI-assisted contribution to the valued-species question in TauCetiReviewSite issue 1261.
-/

section

open Module Submodule

namespace SpeciesReflection

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable {W W' V V' : Type*}
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev kernelArrow (g : W →ₗ[K] V) := (LinearMap.ker g).subtype
abbrev quotientArrow (i : V →ₗ[K] W) := (LinearMap.range i).mkQ

/-- A reverse square, with its extension-field component listed first. -/
def ReverseHom (g : W →ₗ[K] V) (g' : W' →ₗ[K] V') :=
  {p : (W →ₗ[L] W') × (V →ₗ[K] V') // ∀ w, p.2 (g w) = g' (p.1 w)}

/-- A forward square, with its extension-field component listed first. -/
def ForwardHom (i : V →ₗ[K] W) (i' : V' →ₗ[K] W') :=
  {p : (W →ₗ[L] W') × (V →ₗ[K] V') // ∀ v, p.1 (i v) = i' (p.2 v)}

variable (g : W →ₗ[K] V) (g' : W' →ₗ[K] V')

/-- Restrict the extension-linear component of a square to the two kernels. -/
def reflectHom (p : ReverseHom K L g g') :
    ForwardHom K L (kernelArrow K g) (kernelArrow K g') :=
  ⟨(p.1.1, ((p.1.1.restrictScalars K).comp (kernelArrow K g)).codRestrict _ (fun x ↦ by
    change g' (p.1.1 x) = 0
    rw [← p.property, LinearMap.mem_ker.mp x.property, map_zero])), fun _ ↦ rfl⟩

/-- Descend the square through the quotient by the kernel of the surjective arrow. -/
noncomputable def unreflectHom (hg : Function.Surjective g)
    (p : ForwardHom K L (kernelArrow K g) (kernelArrow K g')) : ReverseHom K L g g' := by
  let T := g'.comp (p.1.1.restrictScalars K)
  have hk : LinearMap.ker g ≤ LinearMap.ker T := by
    intro w hw
    change g' (p.1.1 w) = 0
    have h := p.property ⟨w, hw⟩
    change p.1.1 w = (p.1.2 ⟨w, hw⟩ : W') at h
    rw [h]
    exact (p.1.2 ⟨w, hw⟩).property
  let Q := g.quotKerEquivOfSurjective hg
  refine ⟨(p.1.1, ((LinearMap.ker g).liftQ T hk).comp Q.symm.toLinearMap), fun w ↦ ?_⟩
  change (LinearMap.ker g).liftQ T hk (Q.symm (Q (Submodule.Quotient.mk w))) = _
  rw [Q.symm_apply_apply]
  rfl

/-- Reflection at the base vertex gives a bijection on all commuting squares.
Only the source object's arrow must be surjective for this Hom-set statement. -/
noncomputable def reflectionHomEquiv (hg : Function.Surjective g) :
    ReverseHom K L g g' ≃ ForwardHom K L (kernelArrow K g) (kernelArrow K g') where
  toFun := reflectHom K L g g'
  invFun := unreflectHom K L g g' hg
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply LinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := hg v
      exact ((unreflectHom K L g g' hg (reflectHom K L g g' p)).property w).trans (p.property w).symm
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply LinearMap.ext
      intro x
      exact Subtype.ext (p.property x)

theorem kernelArrow_dimension [FiniteDimensional K L] [FiniteDimensional L W] [FiniteDimensional K V]
    (hg : Function.Surjective g) :
    finrank K (LinearMap.ker g) + finrank K V = finrank K L * finrank L W := by
  let _ := FiniteDimensional.trans K L W
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top] at h
  rw [Module.finrank_mul_finrank K L W]
  omega

end SpeciesReflection

end

section

open Module Submodule QuadraticSpecies

namespace SpeciesReflection

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable {W W' V V' : Type*}
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

omit [Algebra K L] [IsScalarTower K L W] in
theorem quotient_kernel_iso (g : W →ₗ[K] V) (hg : Function.Surjective g) :
    ReverseArrowIsomorphic K L (quotientArrow K (kernelArrow K g)) g := by
  let Q := (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype (LinearMap.ker g))).trans
    (g.quotKerEquivOfSurjective hg)
  exact ⟨LinearEquiv.refl L W, Q, fun _ ↦ rfl⟩

omit [Algebra K L] [IsScalarTower K L W] in
theorem kernel_quotient_iso (i : V →ₗ[K] W) (hi : Function.Injective i) :
    ArrowIsomorphic K L (kernelArrow K (quotientArrow K i)) i := by
  let A := (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (LinearMap.range i))).trans
    (LinearEquiv.ofInjective i hi).symm
  refine ⟨A, LinearEquiv.refl L W, fun x ↦ ?_⟩
  let y := (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (LinearMap.range i))) x
  exact (congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply y)).symm

omit [Algebra K L] [IsScalarTower K L W] [IsScalarTower K L W'] in
theorem kernel_product_iso (g : W →ₗ[K] V) (g' : W' →ₗ[K] V') :
    ArrowIsomorphic K L (kernelArrow K (g.prodMap g'))
      ((kernelArrow K g).prodMap (kernelArrow K g')) := by
  let A := (LinearEquiv.ofEq _ _ (LinearMap.ker_prodMap g g')).trans (Submodule.prodEquiv _ _)
  exact ⟨A, LinearEquiv.refl L _, fun _ ↦ rfl⟩

theorem kernel_reflection_iso_iff (g : W →ₗ[K] V) (g' : W' →ₗ[K] V')
    (hg : Function.Surjective g) (hg' : Function.Surjective g') :
    ReverseArrowIsomorphic K L g g' ↔ ArrowIsomorphic K L (kernelArrow K g) (kernelArrow K g') := by
  constructor
  · rintro ⟨A, B, sq⟩
    have hk : (LinearMap.ker g).map (A.restrictScalars K).toLinearMap = LinearMap.ker g' := by
      ext w'
      constructor
      · rintro ⟨w, hw, rfl⟩
        change g' (A w) = 0
        rw [← sq, LinearMap.mem_ker.mp hw, map_zero]
      · intro hw
        refine ⟨A.symm w', ?_, A.apply_symm_apply _⟩
        apply LinearMap.mem_ker.mpr
        apply B.injective
        rw [sq, A.apply_symm_apply, LinearMap.mem_ker.mp hw, map_zero]
    exact ⟨((A.restrictScalars K).submoduleMap _).trans (LinearEquiv.ofEq _ _ hk), A, fun _ ↦ rfl⟩
  · rintro ⟨B, A, sq⟩
    have hk := ValuedB2.map_range_eq_of_intertwines (kernelArrow K g) (kernelArrow K g')
      (A.restrictScalars K) B sq
    simp only [kernelArrow, Submodule.range_subtype] at hk
    let Q := Submodule.Quotient.equiv _ _ (A.restrictScalars K) hk
    let E := ((g.quotKerEquivOfSurjective hg).symm.trans Q).trans (g'.quotKerEquivOfSurjective hg')
    refine ⟨A, E, fun w ↦ ?_⟩
    change g'.quotKerEquivOfSurjective hg' (Q ((g.quotKerEquivOfSurjective hg).symm
      (g.quotKerEquivOfSurjective hg (Submodule.Quotient.mk w)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

end SpeciesReflection

end

section

open QuadraticSpecies

namespace SpeciesReflection

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
variable {W W' W'' V V' V'' : Type u}
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
  [AddCommGroup W''] [Module K W''] [Module L W''] [IsScalarTower K L W'']
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup V''] [Module K V'']

omit [Algebra K L] [IsScalarTower K L W] [IsScalarTower K L W'] [IsScalarTower K L W''] in
private theorem ftrans {i : V →ₗ[K] W} {j : V' →ₗ[K] W'} {k : V'' →ₗ[K] W''}
    (h : ArrowIsomorphic K L i j) (h' : ArrowIsomorphic K L j k) : ArrowIsomorphic K L i k := by
  obtain ⟨A,B,sq⟩ := h
  obtain ⟨C,D,sq'⟩ := h'
  exact ⟨A.trans C, B.trans D, fun x ↦ (congrArg D (sq x)).trans (sq' _)⟩

omit [Algebra K L] [IsScalarTower K L W] [IsScalarTower K L W'] in
private theorem fsymm {i : V →ₗ[K] W} {j : V' →ₗ[K] W'} (h : ArrowIsomorphic K L i j) :
    ArrowIsomorphic K L j i := by
  obtain ⟨A,B,sq⟩ := h
  refine ⟨A.symm,B.symm,fun x ↦ ?_⟩
  apply B.injective
  rw [B.apply_symm_apply, sq, A.apply_symm_apply]

omit [Algebra K L] [IsScalarTower K L W] [IsScalarTower K L W'] [IsScalarTower K L W''] in
private theorem fprod {i : V →ₗ[K] W} {j : V' →ₗ[K] W'}
    {P Q : Type u} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] [Module L Q]
    {p : V'' →ₗ[K] W''} {q : P →ₗ[K] Q} (h : ArrowIsomorphic K L i j) (h' : ArrowIsomorphic K L p q) :
    ArrowIsomorphic K L (i.prodMap p) (j.prodMap q) := by
  obtain ⟨A,B,sq⟩ := h
  obtain ⟨C,D,sq'⟩ := h'
  exact ⟨A.prodCongr C,B.prodCongr D,fun x ↦ Prod.ext (sq x.1) (sq' x.2)⟩

/-- On surjective reverse arrows, a summand is zero precisely when its extension-field vertex
is zero. Quantification includes all binary product decompositions, even outside the epi locus. -/
def ReverseIndecomposable (g : W →ₗ[K] V) : Prop :=
  Nontrivial W ∧ ∀ (X Y P Q : Type u) [AddCommGroup X] [Module K X] [Module L X] [IsScalarTower K L X]
    [AddCommGroup Y] [Module K Y] [Module L Y] [IsScalarTower K L Y]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (p : X →ₗ[K] P) (q : Y →ₗ[K] Q),
    ReverseArrowIsomorphic K L g (p.prodMap q) → Subsingleton X ∨ Subsingleton Y

/-- On injective forward arrows, a summand is zero precisely when its extension-field vertex
is zero. The same extension-field vertex survives reflection. -/
def ForwardIndecomposable (i : V →ₗ[K] W) : Prop :=
  Nontrivial W ∧ ∀ (X Y P Q : Type u) [AddCommGroup X] [Module K X] [Module L X] [IsScalarTower K L X]
    [AddCommGroup Y] [Module K Y] [Module L Y] [IsScalarTower K L Y]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (p : P →ₗ[K] X) (q : Q →ₗ[K] Y),
    ArrowIsomorphic K L i (p.prodMap q) → Subsingleton X ∨ Subsingleton Y

theorem kernel_indecomposable_iff (g : W →ₗ[K] V) (hg : Function.Surjective g) :
    ReverseIndecomposable K L g ↔ ForwardIndecomposable K L (kernelArrow K g) := by
  constructor
  · rintro ⟨hn, hind⟩
    refine ⟨hn, ?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
    obtain ⟨A,B,sq⟩ := h
    have hinj : Function.Injective (p.prodMap q) := by
      intro x y heq
      obtain ⟨x,rfl⟩ := A.surjective x
      obtain ⟨y,rfl⟩ := A.surjective y
      apply congrArg A
      apply Subtype.ext
      apply B.injective
      exact (sq x).trans (heq.trans (sq y).symm)
    have hp : Function.Injective p := fun x y h ↦ congrArg Prod.fst
      (hinj (a₁ := (x,0)) (a₂ := (y,0)) (Prod.ext h rfl))
    have hq : Function.Injective q := fun x y h ↦ congrArg Prod.snd
      (hinj (a₁ := (0,x)) (a₂ := (0,y)) (Prod.ext rfl h))
    let rp := quotientArrow K p
    let rq := quotientArrow K q
    have epi : Function.Surjective (rp.prodMap rq) :=
      (Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _)
    apply hind X Y _ _ rp rq
    apply (kernel_reflection_iso_iff K L g _ hg epi).mpr
    apply ftrans K L (show ArrowIsomorphic K L (kernelArrow K g) (p.prodMap q) from ⟨A,B,sq⟩)
    apply ftrans K L (fprod K L (fsymm K L (kernel_quotient_iso K L p hp))
      (fsymm K L (kernel_quotient_iso K L q hq)))
    exact fsymm K L (kernel_product_iso K L rp rq)
  · rintro ⟨hn, hind⟩
    refine ⟨hn, ?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
    obtain ⟨A,B,sq⟩ := h
    have epi : Function.Surjective (p.prodMap q) := by
      intro y
      obtain ⟨w, hw⟩ := hg (B.symm y)
      exact ⟨A w, (sq w).symm.trans ((congrArg B hw).trans (B.apply_symm_apply y))⟩
    apply hind X Y _ _ (kernelArrow K p) (kernelArrow K q)
    exact ftrans K L ((kernel_reflection_iso_iff K L g _ hg epi).mp ⟨A,B,sq⟩)
      (kernel_product_iso K L p q)

end SpeciesReflection

end

section

open QuadraticSpecies

namespace SpeciesReflection

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
variable {W V : Type u} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V]

/-- A nonzero reverse species representation whose every binary decomposition has a zero summand. -/
def ReverseIndecomp (g : W →ₗ[K] V) : Prop :=
  (Nontrivial W ∨ Nontrivial V) ∧ ∀ (X Y P Q : Type u)
    [AddCommGroup X] [Module K X] [Module L X] [IsScalarTower K L X]
    [AddCommGroup Y] [Module K Y] [Module L Y] [IsScalarTower K L Y]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (p : X →ₗ[K] P) (q : Y →ₗ[K] Q), ReverseArrowIsomorphic K L g (p.prodMap q) →
    (Subsingleton X ∧ Subsingleton P) ∨ (Subsingleton Y ∧ Subsingleton Q)

/-- A nonzero forward species representation whose every binary decomposition has a zero summand. -/
def ForwardIndecomp (i : V →ₗ[K] W) : Prop :=
  (Nontrivial W ∨ Nontrivial V) ∧ ∀ (X Y P Q : Type u)
    [AddCommGroup X] [Module K X] [Module L X] [IsScalarTower K L X]
    [AddCommGroup Y] [Module K Y] [Module L Y] [IsScalarTower K L Y]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (p : P →ₗ[K] X) (q : Q →ₗ[K] Y), ArrowIsomorphic K L i (p.prodMap q) →
    (Subsingleton X ∧ Subsingleton P) ∨ (Subsingleton Y ∧ Subsingleton Q)

omit [IsScalarTower K L W] in
theorem reverseIndecomp_epi (g : W →ₗ[K] V) (hg : Function.Surjective g) :
    ReverseIndecomp K L g ↔ ReverseIndecomposable K L g := by
  constructor
  · rintro ⟨hn,hs⟩
    refine ⟨hn.elim id (fun _ ↦ hg.nontrivial), ?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
    exact (hs X Y P Q p q h).imp And.left And.left
  · rintro ⟨hn,hs⟩
    refine ⟨Or.inl hn, ?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
    obtain ⟨A,B,sq⟩ := h
    have ep : Function.Surjective (p.prodMap q) := fun y ↦ by
      obtain ⟨w, hw⟩ := hg (B.symm y)
      exact ⟨A w, (sq w).symm.trans ((congrArg B hw).trans (B.apply_symm_apply y))⟩
    rcases hs X Y P Q p q ⟨A,B,sq⟩ with hx | hy
    · left
      have hp : Function.Surjective p := fun x ↦ by
        obtain ⟨y,h⟩ := ep (x,0)
        exact ⟨y.1, congrArg Prod.fst h⟩
      exact ⟨hx,hp.subsingleton⟩
    · right
      have hq : Function.Surjective q := fun x ↦ by
        obtain ⟨y,h⟩ := ep (0,x)
        exact ⟨y.2, congrArg Prod.snd h⟩
      exact ⟨hy,hq.subsingleton⟩

omit [IsScalarTower K L W] in
theorem forwardIndecomp_mono (i : V →ₗ[K] W) (hi : Function.Injective i) :
    ForwardIndecomp K L i ↔ ForwardIndecomposable K L i := by
  constructor
  · rintro ⟨hn,hs⟩
    refine ⟨hn.elim id (fun _ ↦ hi.nontrivial), ?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
    exact (hs X Y P Q p q h).imp And.left And.left
  · rintro ⟨hn,hs⟩
    refine ⟨Or.inl hn, ?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q h
    obtain ⟨A,B,sq⟩ := h
    have mono : Function.Injective (p.prodMap q) := by
      intro x y heq
      obtain ⟨x,rfl⟩ := A.surjective x
      obtain ⟨y,rfl⟩ := A.surjective y
      exact congrArg A (hi (B.injective ((sq x).trans (heq.trans (sq y).symm))))
    rcases hs X Y P Q p q ⟨A,B,sq⟩ with hx | hy
    · left
      have hp : Function.Injective p := fun x y h ↦ congrArg Prod.fst
        (mono (a₁ := (x,0)) (a₂ := (y,0)) (Prod.ext h rfl))
      exact ⟨hx,hp.subsingleton⟩
    · right
      have hq : Function.Injective q := fun x y h ↦ congrArg Prod.snd
        (mono (a₁ := (0,x)) (a₂ := (0,y)) (Prod.ext rfl h))
      exact ⟨hy,hq.subsingleton⟩

/-- Kernel reflection preserves and detects indecomposability in the entire species category. -/
theorem kernel_reflection_indecomp_iff (g : W →ₗ[K] V) (hg : Function.Surjective g) :
    ReverseIndecomp K L g ↔ ForwardIndecomp K L (kernelArrow K g) :=
  (reverseIndecomp_epi K L g hg).trans ((kernel_indecomposable_iff K L g hg).trans
    (forwardIndecomp_mono K L _ (Submodule.subtype_injective _)).symm)

end SpeciesReflection

end

section

open Module Submodule QuadraticSpecies

namespace SpeciesReflection

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
variable {W V : Type u} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V]

/-- A target subspace containing the image splits off a source-zero complement. For an
indecomposable arrow, any nonzero summand on the source or retained target forces fullness. -/
theorem forward_target_eq_top (f : V →ₗ[K] W) (hf : ForwardIndecomp K L f)
    (P : Submodule L W) (hP : ∀ v, f v ∈ P) (hn : Nontrivial V ∨ Nontrivial P) : P = ⊤ := by
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  let Z := (⊥ : Submodule K V)
  let i : V →ₗ[K] P := f.codRestrict (P.restrictScalars K) hP
  let z : Z →ₗ[K] Q := 0
  have iso : ArrowIsomorphic K L f (i.prodMap z) := by
    refine ⟨LinearEquiv.prodUnique.symm,(P.prodEquivOfIsCompl Q hQ).symm,fun v ↦ ?_⟩
    exact P.prodEquivOfIsCompl_symm_apply_left Q hQ (i v)
  rcases hf.2 P Q V Z i z iso with ⟨h₁,h₂⟩ | ⟨h₁,-⟩
  · rcases hn with h | h <;> exact False.elim (not_nontrivial _ h)
  · have hb : Q = ⊥ := Submodule.eq_bot_of_subsingleton
    simpa [hb] using hQ.sup_eq_top

theorem forward_span_eq_top (f : V →ₗ[K] W) (hf : ForwardIndecomp K L f) [Nontrivial V] :
    span L (LinearMap.range f : Set W) = ⊤ :=
  forward_target_eq_top K L f hf _ (fun x ↦ subset_span ⟨x,rfl⟩) (Or.inl inferInstance)

/-- A base-field target complement splits from a reverse arrow with no source on that summand. -/
theorem reverse_target_eq_top (g : W →ₗ[K] V) (hg : ReverseIndecomp K L g)
    (P : Submodule K V) (hP : ∀ w, g w ∈ P) (hn : Nontrivial W ∨ Nontrivial P) : P = ⊤ := by
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  let Z := (⊥ : Submodule L W)
  let i : W →ₗ[K] P := g.codRestrict P hP
  let z : Z →ₗ[K] Q := 0
  have iso : ReverseArrowIsomorphic K L g (i.prodMap z) := by
    refine ⟨LinearEquiv.prodUnique.symm,(P.prodEquivOfIsCompl Q hQ).symm,fun w ↦ ?_⟩
    exact P.prodEquivOfIsCompl_symm_apply_left Q hQ (i w)
  rcases hg.2 W Z P Q i z iso with ⟨h₁,h₂⟩ | ⟨-,h₂⟩
  · rcases hn with h | h <;> exact False.elim (not_nontrivial _ h)
  · have hb : Q = ⊥ := Submodule.eq_bot_of_subsingleton
    simpa [hb] using hQ.sup_eq_top

theorem reverse_surjective (g : W →ₗ[K] V) (hg : ReverseIndecomp K L g) [Nontrivial W] :
    Function.Surjective g :=
  LinearMap.range_eq_top.mp (reverse_target_eq_top K L g hg _ (fun x ↦ ⟨x,rfl⟩) (Or.inl inferInstance))

end SpeciesReflection

end

section

open Module Submodule QuadraticSpecies

namespace SpeciesReflection

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
variable {W V : Type u} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V]

theorem forward_target_dim_one (f : V →ₗ[K] W) (hf : ForwardIndecomp K L f) [Subsingleton V] :
    finrank L W = 1 := by
  have hw : Nontrivial W := hf.1.resolve_right (not_nontrivial V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let P := L ∙ w
  have hd : finrank L P = 1 := finrank_span_singleton hw
  have hp := forward_target_eq_top K L f hf P (fun v ↦ by
    rw [Subsingleton.elim v 0, map_zero]
    exact P.zero_mem) (Or.inr (Module.nontrivial_of_finrank_pos (R := L) (by omega : 0 < finrank L P)))
  rwa [hp, finrank_top] at hd

theorem reverse_target_dim_one (g : W →ₗ[K] V) (hg : ReverseIndecomp K L g) [Subsingleton W] :
    finrank K V = 1 := by
  have hv : Nontrivial V := hg.1.resolve_left (not_nontrivial W)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let P := K ∙ v
  have hd : finrank K P = 1 := finrank_span_singleton hv
  have hp := reverse_target_eq_top K L g hg P (fun w ↦ by
    rw [Subsingleton.elim w 0, map_zero]
    exact P.zero_mem) (Or.inr (Module.nontrivial_of_finrank_pos (R := K) (by omega : 0 < finrank K P)))
  rwa [hp, finrank_top] at hd

/-- Splitting off the kernel at the base-field source forces injectivity for every
indecomposable forward arrow with nonzero extension-field target. -/
theorem forward_injective (f : V →ₗ[K] W) (hf : ForwardIndecomp K L f) [Nontrivial W] :
    Function.Injective f := by
  obtain ⟨P,hP⟩ := (LinearMap.ker f).exists_isCompl
  let Z := (⊥ : Submodule L W)
  let A := P.prodEquivOfIsCompl (LinearMap.ker f) hP.symm
  let i := f.comp P.subtype
  let z : LinearMap.ker f →ₗ[K] Z := 0
  have iso : ArrowIsomorphic K L f (i.prodMap z) := by
    refine ⟨A.symm,LinearEquiv.prodUnique.symm,fun x ↦ ?_⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := A.surjective x
    rw [A.symm_apply_apply]
    apply Prod.ext
    · change f ((a : V) + (b : V)) = f a
      rw [map_add, LinearMap.mem_ker.mp b.property, add_zero]
    · exact Subsingleton.elim _ _
  rcases hf.2 W Z P (LinearMap.ker f) i z iso with ⟨hw,-⟩ | ⟨-,hk⟩
  · exact False.elim (not_nontrivial W inferInstance)
  · exact LinearMap.ker_eq_bot.mp Submodule.eq_bot_of_subsingleton

end SpeciesReflection

end
