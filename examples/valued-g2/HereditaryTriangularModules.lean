import QuadraticTriangularModules
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Hereditary triangular algebras over a field extension

Let `K ⊂ L` be a field extension. A left module over the triangular algebra with diagonal
fields `K,L` and upper-right bimodule `L` is projective exactly when its corner map is
injective. Hence every submodule of an arbitrary projective left module is projective.
For a finite field extension the ring is also left Artinian.

For an arrow `g : W →ₗ[K] V`, the length-one projective resolution has middle module with
coordinates `(v,z,w) : (V × W) × W`. Its quotient map sends these to `(v + g z,w)`, and its
kernel map sends `t` to `(-g t,t,0)`. Restriction of scalars and the vertex decomposition give
the corresponding resolution for any left module, without a finite-generation assumption.
The extension-only simple module is a nonprojective example.

The construction uses the public module/corner description from `QuadraticTriangularModules`.
The motivating hereditary Artinian species question is TauCetiReviewSite #1261.
Developed with OpenAI Codex (gpt-6.2-astra).
-/

section

namespace QuadraticTriangular

universe u

/-- A projective resolution of length at most one, in algebraic module coordinates. -/
structure LeftResolution (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] where
  P₁ : Type u
  P₀ : Type u
  [add₁ : AddCommGroup P₁]
  [mod₁ : Module R P₁]
  [projective₁ : Module.Projective R P₁]
  [add₀ : AddCommGroup P₀]
  [mod₀ : Module R P₀]
  [projective₀ : Module.Projective R P₀]
  i : P₁ →ₗ[R] P₀
  p : P₀ →ₗ[R] M
  injective : Function.Injective i
  exact : Function.Exact i p
  surjective : Function.Surjective p

attribute [instance] LeftResolution.add₁ LeftResolution.mod₁ LeftResolution.projective₁
  LeftResolution.add₀ LeftResolution.mod₀ LeftResolution.projective₀

end QuadraticTriangular

end

section

open Module

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable {W W' V V' : Type*}
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
variable (f : W →ₗ[K] V) (g : W' →ₗ[K] V')

/-- A square of vertex maps gives a homomorphism of triangular modules. -/
def squareMap (A : W →ₗ[L] W') (B : V →ₗ[K] V') (sq : ∀ w, B (f w) = g (A w)) :
    Model K L f →ₗ[Triangular K L] Model K L g where
  toFun x := Model.ofPair K L g (B x.1, A x.2)
  map_add' x y := Prod.ext (B.map_add _ _) (A.map_add _ _)
  map_smul' a p := by
    obtain ⟨⟨r,s⟩,z⟩ := a
    obtain ⟨v,w⟩ := p
    change (B (r • v + f (z • w)), A (s • w)) = (r • B v + g (z • A w), s • A w)
    simp [sq]

variable (p : Model K L f →ₗ[Triangular K L] Model K L g)

/-- Base-vertex component of a triangular-linear homomorphism in coordinates. -/
def targetMap : V →ₗ[K] V' where
  toFun v := (p (v,0)).1
  map_add' x y := by
    have h := congrArg Prod.fst
      (p.map_add (Model.ofPair K L f (x,0)) (Model.ofPair K L f (y,0)))
    change (p (x+y,(0 : W)+0)).1 = (p (x,0)).1 + (p (y,0)).1 at h
    simpa only [add_zero] using h
  map_smul' c v := by
    have h := (p.restrictScalars K).map_smul c (Model.ofPair K L f (v,0))
    have hh := congrArg Prod.fst h
    change (p (c • v,c • (0 : W))).1 = c • (p (v,0)).1 at hh
    simpa only [smul_zero,RingHom.id_apply] using hh

/-- Extension-vertex component of a triangular-linear homomorphism in coordinates. -/
def sourceMap : W →ₗ[L] W' where
  toFun w := (p (0,w)).2
  map_add' x y := by
    have h := congrArg Prod.snd
      (p.map_add (Model.ofPair K L f (0,x)) (Model.ofPair K L f (0,y)))
    change (p ((0 : V)+0,x+y)).2 = (p (0,x)).2 + (p (0,y)).2 at h
    simpa only [add_zero] using h
  map_smul' c w := by
    have h := p.map_smul (secondScalar K L c) (Model.ofPair K L f (0,w))
    have hh := congrArg Prod.snd h
    change (p ((0 : K) • (0 : V) + f ((0 : L) • w), c • w)).2 = c • (p (0,w)).2 at hh
    simpa using hh

theorem hom_coordinates (x : Model K L f) :
    p x = Model.ofPair K L g (targetMap K L f g p x.1,sourceMap K L f g p x.2) := by
  obtain ⟨v,w⟩ := x
  have h₁ := p.map_smul (firstId K L) (Model.ofPair K L f (v,w))
  have h₂ := p.map_smul (secondId K L) (Model.ofPair K L f (v,w))
  apply Prod.ext
  · have h := congrArg Prod.fst h₁
    change (p (Model.ofPair K L f ((1 : K) • v + f ((0 : L) • w), (0 : L) • w))).1 =
      (1 : K) • (p (v,w)).1 + g ((0 : L) • (p (v,w)).2) at h
    change (p (v,w)).1 = (p (Model.ofPair K L f (v,0))).1
    simpa using h.symm
  · have h := congrArg Prod.snd h₂
    change (p (Model.ofPair K L f ((0 : K) • v + f ((0 : L) • w), (1 : L) • w))).2 =
      (1 : L) • (p (v,w)).2 at h
    change (p (v,w)).2 = (p (Model.ofPair K L f (0,w))).2
    simpa using h.symm

theorem hom_square (w : W) :
    targetMap K L f g p (f w) = g (sourceMap K L f g p w) := by
  have h := congrArg Prod.fst (p.map_smul (upper K L) (Model.ofPair K L f (0,w)))
  change (p (Model.ofPair K L f ((0 : K) • 0 + f ((1 : L) • w), (0 : L) • w))).1 =
    (0 : K) • _ + g ((1 : L) • _) at h
  change (p (Model.ofPair K L f (f w,0))).1 = g (p (Model.ofPair K L f (0,w))).2
  simpa [Model.toPair] using h

end QuadraticTriangular

end

section

open Module

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable {W W' V V' : Type*}
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
variable (f : W →ₗ[K] V) (g : W' →ₗ[K] V')

/-- If the target arrow is injective, any componentwise surjective square admits a section. -/
theorem square_section (hf : Function.Injective f) (A : W' →ₗ[L] W) (B : V' →ₗ[K] V)
    (sq : ∀ w, B (g w) = f (A w)) (hA : Function.Surjective A) (hB : Function.Surjective B) :
    ∃ (C : W →ₗ[L] W') (D : V →ₗ[K] V'),
      (∀ w, D (f w) = g (C w)) ∧ (∀ w, A (C w) = w) ∧ (∀ v, B (D v) = v) := by
  obtain ⟨C,hC⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  obtain ⟨D₀,hD⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hB)
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hc w : A (C w) = w := LinearMap.congr_fun hC w
  have hd v : B (D₀ v) = v := LinearMap.congr_fun hD v
  have hs w : r (f w) = w := LinearMap.congr_fun hr w
  let D := D₀.comp (LinearMap.id - f.comp r) + (g.comp (C.restrictScalars K)).comp r
  refine ⟨C,D,?_,hc,?_⟩
  · intro w
    change D₀ (f w - f (r (f w))) + g (C (r (f w))) = _
    simp [hs]
  · intro v
    change B (D₀ (v - f (r v)) + g (C (r v))) = v
    rw [map_add, hd, sq, hc, sub_add_cancel]

/-- Every triangular-linear epimorphism onto a model with injective arrow splits. -/
theorem model_epi_splits (hf : Function.Injective f)
    (p : Model K L g →ₗ[Triangular K L] Model K L f) (hp : Function.Surjective p) :
    ∃ s : Model K L f →ₗ[Triangular K L] Model K L g, p.comp s = LinearMap.id := by
  let A := sourceMap K L g f p
  let B := targetMap K L g f p
  have hA (w : W) : ∃ w', A w' = w := by
    obtain ⟨x,hx⟩ := hp (Model.ofPair K L f (0,w))
    exact ⟨x.2, congrArg Prod.snd ((hom_coordinates K L g f p x).symm.trans hx)⟩
  have hB (v : V) : ∃ v', B v' = v := by
    obtain ⟨x,hx⟩ := hp (Model.ofPair K L f (v,0))
    exact ⟨x.1, congrArg Prod.fst ((hom_coordinates K L g f p x).symm.trans hx)⟩
  obtain ⟨C,D,sq,ac,bd⟩ := square_section K L f g hf A B (hom_square K L g f p) hA hB
  refine ⟨squareMap K L f g C D sq,?_⟩
  apply LinearMap.ext
  rintro ⟨v,w⟩
  change p (Model.ofPair K L g (D v,C w)) = (v,w)
  rw [hom_coordinates K L g f p]
  exact Prod.ext (bd v) (ac w)

/-- A surjection from an arbitrary compatible left module splits onto an injective-corner model. -/
theorem epi_splits (hf : Function.Injective f) (M : Type*) [AddCommGroup M]
    [Module (Triangular K L) M] [Module K M] [IsScalarTower K (Triangular K L) M]
    (p : M →ₗ[Triangular K L] Model K L f) (hp : Function.Surjective p) :
    ∃ s : Model K L f →ₗ[Triangular K L] M, p.comp s = LinearMap.id := by
  let e := moduleEquivCornerModel K L M
  let q := p.comp e.symm.toLinearMap
  obtain ⟨s,hs⟩ := model_epi_splits K L f (cornerArrow K L M) hf q (hp.comp e.symm.surjective)
  exact ⟨e.symm.toLinearMap.comp s, hs⟩

private theorem epi_splits_any (hf : Function.Injective f) (M : Type*) [AddCommGroup M]
    [Module (Triangular K L) M] (p : M →ₗ[Triangular K L] Model K L f) (hp : Function.Surjective p) :
    ∃ s : Model K L f →ₗ[Triangular K L] M, p.comp s = LinearMap.id := by
  let : Module K M := Module.restrictScalars K (Triangular K L) M
  let : IsScalarTower K (Triangular K L) M := IsScalarTower.restrictScalars K (Triangular K L) M
  exact epi_splits K L f hf M p hp

/-- Over arbitrary fields and in arbitrary dimension, a model with an injective corner is
projective as a left module over the triangular algebra. -/
theorem projective_model_of_injective (hf : Function.Injective f) :
    Module.Projective (Triangular K L) (Model K L f) := by
  apply Module.Projective.of_lifting_property''
  intro p hp
  exact epi_splits_any K L f hf _ p hp

end QuadraticTriangular

end

section

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable {W V : Type*} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V]

/-- A model is projective exactly if its corner is injective. For necessity, a section of
the canonical epimorphism to the model embeds its arrow into a coordinate inclusion. -/
theorem projective_model_iff (g : W →ₗ[K] V) :
    Module.Projective (Triangular K L) (Model K L g) ↔ Function.Injective g := by
  refine ⟨?_, projective_model_of_injective K L g⟩
  intro hproj
  let j := LinearMap.inr K V W
  let B := (LinearMap.id : V →ₗ[K] V).coprod g
  let p := squareMap K L j g (LinearMap.id : W →ₗ[L] W) B (fun w => by simp [B,j])
  have hp : Function.Surjective p := by
    rintro ⟨v,w⟩
    refine ⟨((v,0),w),?_⟩
    change (v + g 0,w) = (v,w)
    simp
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have snd (w : W) : sourceMap K L g j s w = w :=
    congrArg Prod.snd (LinearMap.congr_fun hs (Model.ofPair K L g (0,w)))
  intro x y heq
  have hx := hom_square K L g j s x
  have hy := hom_square K L g j s y
  rw [heq,hy,snd,snd] at hx
  exact (congrArg Prod.snd hx).symm

/-- The extension-only simple module is a nonprojective example, already over a degree-one
extension. -/
theorem not_projective_extension_simple :
    ¬ Module.Projective (Triangular K L) (Model K L (0 : L →ₗ[K] (Fin 0 → K))) := by
  intro h
  have hi := (projective_model_iff K L _).mp h
  exact zero_ne_one (hi (show (0 : L →ₗ[K] (Fin 0 → K)) 0 = 0 from rfl) :
    (0 : L) = 1)

end QuadraticTriangular

end

section

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Projectivity of an arbitrary compatible left module can be read from its corner map. -/
theorem projective_iff_corner_injective (M : Type*) [AddCommGroup M] [Module (Triangular K L) M]
    [Module K M] [IsScalarTower K (Triangular K L) M] :
    Module.Projective (Triangular K L) M ↔ Function.Injective (cornerArrow K L M) := by
  let e := moduleEquivCornerModel K L M
  constructor
  · intro h
    exact (projective_model_iff K L _).mp (Module.Projective.of_equiv e)
  · intro h
    let : Module.Projective (Triangular K L) (Model K L (cornerArrow K L M)) :=
      (projective_model_iff K L _).mpr h
    exact Module.Projective.of_equiv e.symm

/-- A submodule of an arbitrary projective left module is projective, stated for any
injective linear map into a projective left module. No finiteness is needed. -/
theorem projective_of_injective_into_projective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (Triangular K L) M] [Module (Triangular K L) N] [Module.Projective (Triangular K L) N]
    (p : M →ₗ[Triangular K L] N) (hp : Function.Injective p) : Module.Projective (Triangular K L) M := by
  let : Module K M := Module.restrictScalars K (Triangular K L) M
  let : IsScalarTower K (Triangular K L) M := IsScalarTower.restrictScalars K (Triangular K L) M
  let : Module K N := Module.restrictScalars K (Triangular K L) N
  let : IsScalarTower K (Triangular K L) N := IsScalarTower.restrictScalars K (Triangular K L) N
  have hn := (projective_iff_corner_injective K L N).mp inferInstance
  apply (projective_iff_corner_injective K L M).mpr
  let a (w : secondVertex K L M) : secondVertex K L N :=
    ⟨p w.val,(p.map_smul (secondId K L) w.val).symm.trans (congrArg p w.property)⟩
  intro x y he
  have hm : upper K L • (x : M) = upper K L • (y : M) := congrArg Subtype.val he
  have h : cornerArrow K L N (a x) = cornerArrow K L N (a y) := Subtype.ext
    ((p.map_smul (upper K L) x.val).symm.trans ((congrArg p hm).trans (p.map_smul (upper K L) y.val)))
  exact Subtype.ext (hp (congrArg Subtype.val (hn h)))

theorem projective_submodule {M : Type*} [AddCommGroup M] [Module (Triangular K L) M]
    [Module.Projective (Triangular K L) M] (S : Submodule (Triangular K L) M) :
    Module.Projective (Triangular K L) S :=
  projective_of_injective_into_projective K L S.subtype S.subtype_injective

end QuadraticTriangular

end

section

namespace QuadraticTriangular

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
variable {W V : Type u} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V]

/-- For an arbitrary arrow g the projective cover used by the resolution has vertex spaces
V × W and W with the second-coordinate inclusion. The kernel has vertices W and zero. -/
noncomputable def modelResolution (g : W →ₗ[K] V) : LeftResolution (Triangular K L) (Model K L g) := by
  let Z := (⊥ : Submodule L W)
  let k : Z →ₗ[K] W := 0
  let j := LinearMap.inr K V W
  let D := (-g).prod (LinearMap.id : W →ₗ[K] W)
  let B := (LinearMap.id : V →ₗ[K] V).coprod g
  let i := squareMap K L k j (0 : Z →ₗ[L] W) D (fun z => by simp [k])
  let p := squareMap K L j g (LinearMap.id : W →ₗ[L] W) B (fun w => by simp [B,j])
  let : Module.Projective (Triangular K L) (Model K L k) :=
    projective_model_of_injective K L k (fun _ _ _ => Subsingleton.elim _ _)
  let : Module.Projective (Triangular K L) (Model K L j) :=
    projective_model_of_injective K L j (fun _ _ h => congrArg Prod.snd h)
  refine { P₁ := Model K L k, P₀ := Model K L j, i := i, p := p,
           injective := ?_, exact := ?_, surjective := ?_ }
  · intro x y he
    exact Prod.ext (congrArg (fun t : Model K L j => t.1.2) he) (Subsingleton.elim _ _)
  · rintro ⟨⟨v,z⟩,w⟩
    change (v + g z,w) = (0,0) ↔ ∃ t : Model K L k, ((-g t.1,t.1), (0 : W)) = ((v,z),w)
    constructor
    · intro h
      have hv : v + g z = 0 := congrArg Prod.fst h
      exact ⟨(z,0),Prod.ext (Prod.ext (eq_neg_of_add_eq_zero_left hv).symm rfl) (congrArg Prod.snd h).symm⟩
    · rintro ⟨⟨t,_⟩,h⟩
      have hv : -g t = v := congrArg (fun q : (V × W) × W => q.1.1) h
      have hz : t = z := congrArg (fun q : (V × W) × W => q.1.2) h
      exact Prod.ext (by rw [← hz, ← hv, neg_add_cancel]) (congrArg Prod.snd h).symm
  · rintro ⟨v,w⟩
    refine ⟨((v,0),w),?_⟩
    change (v + g 0,w) = (v,w)
    simp

/-- Every left module has a length-one projective resolution. Scalars from the base field
are supplied by restriction along its algebra map to the triangular algebra. -/
noncomputable def leftResolution (M : Type u) [AddCommGroup M] [Module (Triangular K L) M] :
    LeftResolution (Triangular K L) M := by
  let : Module K M := Module.restrictScalars K (Triangular K L) M
  let : IsScalarTower K (Triangular K L) M := IsScalarTower.restrictScalars K (Triangular K L) M
  let e := moduleEquivCornerModel K L M
  let S := modelResolution K L (cornerArrow K L M)
  refine { P₁ := S.P₁, P₀ := S.P₀, i := S.i, p := e.symm.toLinearMap.comp S.p,
           injective := S.injective, exact := ?_, surjective := e.symm.surjective.comp S.surjective }
  intro x
  change e.symm (S.p x) = 0 ↔ x ∈ Set.range S.i
  rw [← e.symm.map_zero, e.symm.injective.eq_iff]
  exact S.exact x

end QuadraticTriangular

end

section

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Over a finite extension, the triangular algebra is finite-dimensional over the base field. -/
theorem finite_triangular : Module.Finite K (Triangular K L) :=
  Module.Finite.equiv (LinearEquiv.refl K ((K × L) × L) : ((K × L) × L) ≃ₗ[K] Triangular K L)

/-- Every descending chain of left ideals in the triangular algebra stabilizes. -/
theorem isArtinianRing_triangular : IsArtinianRing (Triangular K L) := by
  let : FiniteDimensional K (Triangular K L) := finite_triangular K L
  exact isArtinian_of_tower K (inferInstance : IsArtinian K (Triangular K L))

end QuadraticTriangular

end

section

namespace QuadraticTriangular.HereditaryChecks

abbrev K := ZMod 2
abbrev L := GaloisField 2 3
abbrev T := Triangular K L

example : IsArtinianRing T := isArtinianRing_triangular K L

/-- The projectivity theorem applies to an infinitely generated column. -/
example : Module.Projective T (Model K L (LinearMap.id : (ℕ →₀ L) →ₗ[K] (ℕ →₀ L))) :=
  projective_model_of_injective K L _ Function.injective_id

/-- The simple module on the larger-field vertex requires the first syzygy. -/
example : ¬ Module.Projective T (Model K L (0 : L →ₗ[K] (Fin 0 → K))) :=
  not_projective_extension_simple K L

/-- The resolution has an algebraically exact middle on a countably generated regular module. -/
example : Function.Exact (leftResolution K L (ℕ →₀ T)).i (leftResolution K L (ℕ →₀ T)).p :=
  (leftResolution K L (ℕ →₀ T)).exact

/-- Every left ideal of this finite Artinian algebra is projective. -/
example (I : Ideal T) : Module.Projective T I := projective_submodule K L I

#print axioms QuadraticTriangular.projective_submodule
#print axioms QuadraticTriangular.isArtinianRing_triangular
#print axioms QuadraticTriangular.projective_model_iff
#print axioms QuadraticTriangular.modelResolution
#print axioms QuadraticTriangular.leftResolution
#print axioms QuadraticTriangular.not_projective_extension_simple

end QuadraticTriangular.HereditaryChecks

end
