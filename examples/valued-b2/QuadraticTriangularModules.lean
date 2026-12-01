import QuadraticSpeciesClassification
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite left modules over the quadratic triangular algebra

The diagonal fields are `K, L` and the upper corner is `L`. The action of the upper matrix unit
sends the `L`-vertex to the `K`-vertex in a left module. The two diagonal idempotents give inverse
coordinate constructions for arbitrary left modules. For `[Algebra.IsQuadraticExtension K L]`,
the reverse-arrow classification yields exactly four indecomposable finite left modules and
the unique multiplicities of every finite module. The final regression uses `𝔽₂ ⊂ 𝔽₄`.

The real/complex specialization uses the diagonal and upper-corner coordinates of
`TauCeti.Examples.RepresentationTheory.ArtinAlgebra.RealComplexTriangular`. The reporter's
question is https://github.com/TauCetiProject/TauCetiReviewSite/issues/1261.
Developed with OpenAI Codex.
-/

open Module MulOpposite

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The diagonal acts on the upper corner on the left through `K`. -/
scoped instance diagonalLeft : Module (K × L) L :=
  ((algebraMap K L).comp (RingHom.fst K L)).toModule

/-- The diagonal acts on the upper corner on the right through `L`. -/
scoped instance diagonalRight : Module (K × L)ᵐᵒᵖ L :=
  ((RingHom.snd K L).fromOpposite fun _ _ => Commute.all _ _).toModule

@[simp] theorem diagonalLeft_apply (a : K × L) (x : L) : a • x = algebraMap K L a.1 * x := rfl
omit [Algebra K L] in
@[simp] theorem diagonalRight_apply (a : (K × L)ᵐᵒᵖ) (x : L) : a • x = (unop a).2 * x := rfl

scoped instance diagonalComm : SMulCommClass (K × L) (K × L)ᵐᵒᵖ L where
  smul_comm a b x := by simp only [diagonalLeft_apply, diagonalRight_apply, mul_left_comm]

scoped instance leftTower : IsScalarTower K (K × L) L where
  smul_assoc r a z := by simp [Algebra.smul_def, mul_assoc]

scoped instance rightTower : IsScalarTower K (K × L)ᵐᵒᵖ L where
  smul_assoc r a z := by simp [Algebra.smul_def, mul_assoc, mul_left_comm]

/-- The triangular algebra with diagonal fields `K, L` and upper corner `L`. -/
abbrev Triangular := TrivSqZeroExt (K × L) L

abbrev entry (r : K) (z s : L) : Triangular K L := ((r,s),z)
abbrev firstId : Triangular K L := entry K L 1 0 0
abbrev secondScalar (s : L) : Triangular K L := entry K L 0 0 s
abbrev secondId : Triangular K L := secondScalar K L 1
abbrev upper : Triangular K L := entry K L 0 1 0

theorem mul_entry (r r' : K) (z s z' s' : L) :
    entry K L r z s * entry K L r' z' s' =
      entry K L (r*r') (algebraMap K L r*z' + s'*z) (s*s') := rfl

omit [Algebra K L] in
theorem first_add_second : firstId K L + secondId K L = 1 := by
  change entry K L (1+0) (0+0) (0+1) = entry K L 1 0 1
  simp

@[simp] theorem first_sq : firstId K L * firstId K L = firstId K L := by simp [firstId, mul_entry]
@[simp] theorem second_mul (r s : L) : secondScalar K L r * secondScalar K L s = secondScalar K L (r*s) := by
  simp [secondScalar, mul_entry]
omit [Algebra K L] in
@[simp] theorem second_add (r s : L) : secondScalar K L (r+s) = secondScalar K L r + secondScalar K L s := by
  change entry K L 0 0 (r+s) = entry K L (0+0) (0+0) (r+s)
  simp
omit [Algebra K L] in
@[simp] theorem second_zero : secondScalar K L 0 = 0 := rfl
@[simp] theorem first_second (s : L) : firstId K L * secondScalar K L s = 0 := by
  simp [firstId, secondScalar, mul_entry]
@[simp] theorem second_first (s : L) : secondScalar K L s * firstId K L = 0 := by
  simp [firstId, secondScalar, mul_entry]
@[simp] theorem first_upper : firstId K L * upper K L = upper K L := by simp [firstId, upper, mul_entry]
@[simp] theorem upper_secondId : upper K L * secondId K L = upper K L := by simp [upper, secondId, secondScalar, mul_entry]

theorem algebraMap_second_mul (r : K) (s : L) :
    algebraMap K (Triangular K L) r * secondScalar K L s = secondScalar K L (r • s) := by
  change entry K L r 0 (algebraMap K L r) * secondScalar K L s = _
  simp [secondScalar, mul_entry, Algebra.smul_def]

theorem first_mul_entry (r : K) (z s : L) :
    firstId K L * entry K L r z s = algebraMap K (Triangular K L) r * firstId K L + upper K L * secondScalar K L z := by
  change firstId K L * entry K L r z s = entry K L r 0 (algebraMap K L r) * firstId K L + _
  simp [firstId, upper, secondScalar, mul_entry, entry]
  change entry K L r z 0 = entry K L (r+0) (0+z) (0+0)
  simp

theorem second_mul_entry (r : K) (z s : L) : secondId K L * entry K L r z s = secondScalar K L s := by
  simp [secondId, secondScalar, mul_entry]

variable (M : Type*) [AddCommGroup M] [Module (Triangular K L) M] [Module K M] [IsScalarTower K (Triangular K L) M]

/-- The `K`-linear fixed subspace of a diagonal idempotent. -/
def vertex (e : Triangular K L) : Submodule K M where
  carrier := {x | e • x = x}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := (smul_add e x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' c x hx := ((Algebra.lsmul K K M e).map_smul c x).trans (congrArg (c • ·) hx)

abbrev firstVertex := vertex K L M (firstId K L)
abbrev secondVertex := vertex K L M (secondId K L)

/-- The second vertex carries the larger field. -/
instance secondModule : Module L (secondVertex K L M) where
  smul s w := ⟨secondScalar K L s • (w : M), by
    change secondId K L • (secondScalar K L s • (w : M)) = _
    rw [← mul_smul, secondId, second_mul, one_mul]⟩
  one_smul w := Subtype.ext w.property
  mul_smul r s w := Subtype.ext (by
    change secondScalar K L (r*s) • (w:M) = secondScalar K L r • secondScalar K L s • (w:M)
    rw [← second_mul, mul_smul])
  smul_zero r := Subtype.ext (smul_zero _)
  smul_add r x y := Subtype.ext (smul_add _ _ _)
  add_smul r s x := Subtype.ext (by
    change secondScalar K L (r+s) • (x:M) = secondScalar K L r • (x:M) + secondScalar K L s • (x:M)
    rw [second_add, add_smul])
  zero_smul w := Subtype.ext (by change secondScalar K L 0 • (w:M) = _; rw [second_zero, zero_smul]; rfl)

@[simp] theorem secondVertex_smul_val (s : L) (w : secondVertex K L M) :
    ((s • w : secondVertex K L M) : M) = secondScalar K L s • (w : M) := rfl

instance secondVertexTower : IsScalarTower K L (secondVertex K L M) where
  smul_assoc r s w := Subtype.ext (by
    change secondScalar K L (r • s) • (w:M) = r • (secondScalar K L s • (w:M))
    rw [← algebraMap_second_mul, mul_smul, IsScalarTower.algebraMap_smul])

instance secondFinite [FiniteDimensional K M] : FiniteDimensional L (secondVertex K L M) :=
  Module.Finite.of_restrictScalars_finite K L (secondVertex K L M)

/-- The corner of a left module points from the `L`-vertex to the `K`-vertex. -/
def cornerArrow : secondVertex K L M →ₗ[K] firstVertex K L M where
  toFun w := ⟨upper K L • (w : M), by
    change firstId K L • (upper K L • (w:M)) = _
    rw [← mul_smul, first_upper]⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' c w := Subtype.ext ((Algebra.lsmul K K M (upper K L)).map_smul c (w:M))

end QuadraticTriangular

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable {M N : Type*} [AddCommGroup M] [Module (Triangular K L) M] [Module K M]
  [IsScalarTower K (Triangular K L) M]
  [AddCommGroup N] [Module (Triangular K L) N] [Module K N] [IsScalarTower K (Triangular K L) N]

/-- Restrict a module isomorphism to the fixed space of a triangular element. -/
def vertexEquiv (E : M ≃ₗ[Triangular K L] N) (e : Triangular K L) :
    vertex K L M e ≃ₗ[K] vertex K L N e where
  toFun x := ⟨E x, (E.map_smul e (x : M)).symm.trans (congrArg E x.property)⟩
  invFun y := ⟨E.symm y, (E.symm.map_smul e (y : N)).symm.trans (congrArg E.symm y.property)⟩
  left_inv x := Subtype.ext (E.symm_apply_apply (x : M))
  right_inv y := Subtype.ext (E.apply_symm_apply (y : N))
  map_add' x y := Subtype.ext (E.map_add (x : M) (y : M))
  map_smul' c x := Subtype.ext ((E.restrictScalars K).map_smul c (x : M))

/-- The restriction to the second vertex respects every scalar in the extension field. -/
def secondVertexEquiv (E : M ≃ₗ[Triangular K L] N) :
    secondVertex K L M ≃ₗ[L] secondVertex K L N where
  toEquiv := (vertexEquiv K L E (secondId K L)).toEquiv
  map_add' x y := Subtype.ext (E.map_add (x : M) (y : M))
  map_smul' c x := Subtype.ext (E.map_smul (secondScalar K L c) (x : M))

/-- A triangular-module equivalence restricts to a commuting square of the two vertices. -/
theorem cornerIsoOfModuleEquiv (E : M ≃ₗ[Triangular K L] N) :
    QuadraticSpecies.ReverseArrowIsomorphic K L (cornerArrow K L M) (cornerArrow K L N) := by
  refine ⟨secondVertexEquiv K L E, vertexEquiv K L E (firstId K L), fun w ↦ ?_⟩
  exact Subtype.ext (E.map_smul (upper K L) (w : M))

end QuadraticTriangular

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable {W V : Type*} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V]

/-- The arrow is a parameter of the carrier, so its triangular action is unambiguous. -/
def Model (K _L : Type*) [Field K] {W V : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] (_f : W →ₗ[K] V) := V × W

variable (f : W →ₗ[K] V)

def Model.ofPair : V × W → Model K L f := id
def Model.toPair : Model K L f → V × W := id

instance : AddCommGroup (Model K L f) := inferInstanceAs (AddCommGroup (V × W))
instance : Module K (Model K L f) := inferInstanceAs (Module K (V × W))

instance [FiniteDimensional K V] [FiniteDimensional K W] : FiniteDimensional K (Model K L f) :=
  inferInstanceAs (FiniteDimensional K (V × W))

private def act (a : Triangular K L) (p : Model K L f) : Model K L f :=
  (a.1.1 • (Model.toPair K L f p).1 + f (a.2 • (Model.toPair K L f p).2),
    a.1.2 • (Model.toPair K L f p).2)

instance modelModule : Module (Triangular K L) (Model K L f) where
  smul := act K L f
  one_smul p := by
    obtain ⟨v, w⟩ := p
    change ((1 : K) • v + f ((0 : L) • w), (1 : L) • w) = (v, w)
    simp
  mul_smul a a' p := by
    obtain ⟨⟨r,s⟩,z⟩ := a
    obtain ⟨⟨r',s'⟩,z'⟩ := a'
    obtain ⟨v,w⟩ := p
    change ((r*r') • v + f ((algebraMap K L r*z' + s'*z) • w), (s*s') • w) =
      (r • (r' • v + f (z' • w)) + f (z • (s' • w)), s • (s' • w))
    rw [mul_comm s' z, add_smul, mul_smul, mul_smul, map_add, algebraMap_smul,
      map_smul, smul_add, mul_smul, mul_smul, add_assoc]
  smul_zero a := by
    change (a.1.1 • (0 : V) + f (a.2 • (0 : W)), a.1.2 • (0 : W)) = (0,0)
    simp
  smul_add a p q := by
    obtain ⟨v,w⟩ := p
    obtain ⟨v',w'⟩ := q
    change (a.1.1 • (v+v') + f (a.2 • (w+w')), a.1.2 • (w+w')) =
      ((a.1.1 • v + f (a.2 • w)) + (a.1.1 • v' + f (a.2 • w')), a.1.2 • w + a.1.2 • w')
    simp [smul_add, add_add_add_comm]
  add_smul a a' p := by
    obtain ⟨v,w⟩ := p
    change ((a.1.1+a'.1.1) • v + f ((a.2+a'.2) • w), (a.1.2+a'.1.2) • w) =
      ((a.1.1 • v + f (a.2 • w)) + (a'.1.1 • v + f (a'.2 • w)), a.1.2 • w + a'.1.2 • w)
    simp [add_smul, add_add_add_comm]
  zero_smul p := by
    obtain ⟨v,w⟩ := p
    change ((0 : K) • v + f ((0 : L) • w), (0 : L) • w) = (0,0)
    simp

@[simp] theorem model_smul_apply (r : K) (z s : L) (p : Model K L f) :
    Model.toPair K L f (entry K L r z s • p) =
      (r • (Model.toPair K L f p).1 + f (z • (Model.toPair K L f p).2),
        s • (Model.toPair K L f p).2) := rfl

@[simp] theorem model_upper_apply (p : Model K L f) :
    Model.toPair K L f (upper K L • p) = (f (Model.toPair K L f p).2, 0) := by
  simp [upper, model_smul_apply]

instance modelTower : IsScalarTower K (Triangular K L) (Model K L f) where
  smul_assoc r a p := by
    obtain ⟨⟨t,s⟩,z⟩ := a
    obtain ⟨v,w⟩ := p
    change ((r*t) • v + f ((r • z) • w), (r • s) • w) =
      (r • (t • v + f (z • w)), r • (s • w))
    rw [smul_assoc r z w, smul_assoc r s w, map_smul, smul_add, mul_smul]

variable {W' V' : Type*} [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
  [AddCommGroup V'] [Module K V'] (g : W' →ₗ[K] V')

/-- A commuting square acts by its two vertex equivalences on the coordinate module. -/
def modelEquiv (A : W ≃ₗ[L] W') (B : V ≃ₗ[K] V') (h : ∀ w, B (f w) = g (A w)) :
    Model K L f ≃ₗ[Triangular K L] Model K L g where
  toEquiv := B.toEquiv.prodCongr A.toEquiv
  map_add' p q := by
    change (B (_ + _), A (_ + _)) = (_,_) + (_,_)
    exact Prod.ext (B.map_add _ _) (A.map_add _ _)
  map_smul' a p := by
    obtain ⟨⟨r,s⟩,z⟩ := a
    obtain ⟨v,w⟩ := p
    change (B (r • v + f (z • w)), A (s • w)) =
      (r • B v + g (z • A w), s • A w)
    simp [h]

/-- Reverse-arrow isomorphisms induce isomorphisms of the corresponding left modules. -/
theorem modelEquiv_of_reverseArrowIsomorphic (h : QuadraticSpecies.ReverseArrowIsomorphic K L f g) :
    Nonempty (Model K L f ≃ₗ[Triangular K L] Model K L g) := by
  obtain ⟨A, B, sq⟩ := h
  exact ⟨modelEquiv K L f g A B sq⟩

end QuadraticTriangular

open Module

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable (M : Type*) [AddCommGroup M] [Module (Triangular K L) M] [Module K M] [IsScalarTower K (Triangular K L) M]

private theorem first_kills_second (w : secondVertex K L M) : firstId K L • (w:M) = 0 := by
  calc
    _ = firstId K L • (secondId K L • (w:M)) := congrArg (firstId K L • ·) w.property.symm
    _ = _ := by rw [← mul_smul, secondId, first_second, zero_smul]

private theorem second_kills_first (v : firstVertex K L M) : secondId K L • (v:M) = 0 := by
  calc
    _ = secondId K L • (firstId K L • (v:M)) := congrArg (secondId K L • ·) v.property.symm
    _ = _ := by rw [← mul_smul, secondId, second_first, zero_smul]

omit [Module K M] [IsScalarTower K (Triangular K L) M] in
private theorem scalar_after_second (s : L) (x : M) :
    secondScalar K L s • (secondId K L • x) = secondScalar K L s • x := by
  rw [← mul_smul, secondId, second_mul, mul_one]

/-- Decompose every left module over the triangular algebra into its two vertices and corner arrow. -/
def moduleEquivCornerModel : M ≃ₗ[Triangular K L] Model K L (cornerArrow K L M) where
  toFun x := Model.ofPair K L _ (
    ⟨firstId K L • x, by change firstId K L • (firstId K L • x) = _; rw [← mul_smul, first_sq]⟩,
    ⟨secondId K L • x, by change secondId K L • (secondId K L • x) = _; rw [← mul_smul, secondId, second_mul, one_mul]⟩)
  invFun p := ((Model.toPair K L _ p).1 : M) + ((Model.toPair K L _ p).2 : M)
  left_inv x := by change firstId K L • x + secondId K L • x = x; rw [← add_smul, first_add_second, one_smul]
  right_inv p := by
    rcases p with ⟨v,w⟩
    apply Prod.ext
    · apply Subtype.ext
      change firstId K L • ((v:M) + (w:M)) = (v:M)
      rw [smul_add, v.property, first_kills_second, add_zero]
    · apply Subtype.ext
      change secondId K L • ((v:M) + (w:M)) = (w:M)
      rw [smul_add, second_kills_first, w.property, zero_add]
  map_add' x y := Prod.ext (Subtype.ext (smul_add _ _ _)) (Subtype.ext (smul_add _ _ _))
  map_smul' a x := by
    rcases a with ⟨⟨r,s⟩,z⟩
    apply Prod.ext
    · apply Subtype.ext
      change firstId K L • (entry K L r z s • x) =
        r • (firstId K L • x) + upper K L • (secondScalar K L z • (secondId K L • x))
      rw [scalar_after_second, ← mul_smul, first_mul_entry, add_smul, mul_smul, IsScalarTower.algebraMap_smul, mul_smul]
    · apply Subtype.ext
      change secondId K L • (entry K L r z s • x) = secondScalar K L s • (secondId K L • x)
      rw [scalar_after_second, ← mul_smul, second_mul_entry]

variable (N : Type*) [AddCommGroup N] [Module (Triangular K L) N] [Module K N] [IsScalarTower K (Triangular K L) N]

/-- The two corner arrows detect and construct isomorphisms of actual triangular-algebra modules. -/
theorem module_equiv_iff_corner : Nonempty (M ≃ₗ[Triangular K L] N) ↔
    QuadraticSpecies.ReverseArrowIsomorphic K L (cornerArrow K L M) (cornerArrow K L N) := by
  constructor
  · rintro ⟨e⟩
    exact cornerIsoOfModuleEquiv K L e
  · intro h
    obtain ⟨e⟩ := modelEquiv_of_reverseArrowIsomorphic K L _ _ h
    exact ⟨((moduleEquivCornerModel K L M).trans e).trans (moduleEquivCornerModel K L N).symm⟩

/-- For a quadratic extension, four dimensions classify all finite-dimensional left modules. -/
theorem module_equiv_iff_dimensions [Algebra.IsQuadraticExtension K L] [FiniteDimensional K M] [FiniteDimensional K N] :
    Nonempty (M ≃ₗ[Triangular K L] N) ↔
      finrank L (secondVertex K L M) = finrank L (secondVertex K L N) ∧
      finrank K (firstVertex K L M) = finrank K (firstVertex K L N) ∧
      finrank K (LinearMap.ker (cornerArrow K L M)) = finrank K (LinearMap.ker (cornerArrow K L N)) ∧
      finrank L (Submodule.span L (LinearMap.ker (cornerArrow K L M) : Set (secondVertex K L M))) =
        finrank L (Submodule.span L (LinearMap.ker (cornerArrow K L N) : Set (secondVertex K L N))) := by
  rw [module_equiv_iff_corner, QuadraticSpecies.reverseArrow_isomorphic_iff]

end QuadraticTriangular

namespace QuadraticTriangular

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable {W V : Type*} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V] (f : W →ₗ[K] V)

/-- The first coordinate identifies the first idempotent's fixed space with the base vertex. -/
def modelFirstEquiv : firstVertex K L (Model K L f) ≃ₗ[K] V where
  toFun x := (Model.toPair K L f x).1
  invFun v := ⟨Model.ofPair K L f (v,0), by
    change ((1 : K) • v + f ((0 : L) • (0 : W)), (0 : L) • (0 : W)) = (v,0)
    simp⟩
  left_inv x := by
    apply Subtype.ext
    have h := congrArg (Model.toPair K L f) x.property
    change ((1 : K) • _ + f ((0 : L) • _), (0 : L) • _) = _ at h
    change ((Model.toPair K L f x).1, (0 : W)) = Model.toPair K L f x
    simpa using h
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The extension field acts on the second fixed space by the ordinary scalar action on W. -/
def modelSecondEquiv : secondVertex K L (Model K L f) ≃ₗ[L] W where
  toFun x := (Model.toPair K L f x).2
  invFun w := ⟨Model.ofPair K L f (0,w), by
    change ((0 : K) • (0 : V) + f ((0 : L) • w), (1 : L) • w) = (0,w)
    simp⟩
  left_inv x := by
    apply Subtype.ext
    have h := congrArg (Model.toPair K L f) x.property
    change ((0 : K) • _ + f ((0 : L) • _), (1 : L) • _) = _ at h
    change ((0 : V), (Model.toPair K L f x).2) = Model.toPair K L f x
    simpa using h
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem model_corner_apply (w : secondVertex K L (Model K L f)) :
    modelFirstEquiv K L f (cornerArrow K L (Model K L f) w) = f (modelSecondEquiv K L f w) :=
  congrArg Prod.fst (model_upper_apply K L f (w : Model K L f))

/-- Taking the upper corner recovers the arrow used to construct the coordinate module. -/
theorem cornerModelIso :
    QuadraticSpecies.ReverseArrowIsomorphic K L (cornerArrow K L (Model K L f)) f :=
  ⟨modelSecondEquiv K L f, modelFirstEquiv K L f, model_corner_apply K L f⟩

variable {W' V' : Type*} [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
  [AddCommGroup V'] [Module K V'] (g : W' →ₗ[K] V')

theorem model_isomorphic_iff :
    Nonempty (Model K L f ≃ₗ[Triangular K L] Model K L g) ↔
      QuadraticSpecies.ReverseArrowIsomorphic K L f g := by
  constructor
  · rintro ⟨E⟩
    obtain ⟨A, B, sq⟩ := cornerIsoOfModuleEquiv K L E
    let P := modelSecondEquiv K L f
    let Q := modelFirstEquiv K L f
    let P' := modelSecondEquiv K L g
    let Q' := modelFirstEquiv K L g
    refine ⟨(P.symm.trans A).trans P', (Q.symm.trans B).trans Q', fun w ↦ ?_⟩
    have h := model_corner_apply K L f (P.symm w)
    change Q _ = f (P (P.symm w)) at h
    rw [P.apply_symm_apply] at h
    change Q' (B (Q.symm (f w))) = g (P' (A (P.symm w)))
    rw [← h, Q.symm_apply_apply, sq]
    exact model_corner_apply K L g _
  · exact modelEquiv_of_reverseArrowIsomorphic K L f g

/-- Forming a coordinate module takes a binary direct sum of arrows to the
ordinary product of their triangular modules. -/
def modelProdEquiv :
    Model K L (f.prodMap g) ≃ₗ[Triangular K L] Model K L f × Model K L g where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end QuadraticTriangular

open Module QuadraticSpecies

namespace QuadraticTriangular

universe u v
variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

/-- A left triangular module with prescribed target-only, source-only, coordinate and identity blocks. -/
abbrev CanonicalModule (k b s d : ℕ) := Model K L (reverseCanonical K L k b s d)

variable (M : Type*) [AddCommGroup M] [Module (Triangular K L) M] [Module K M]
  [IsScalarTower K (Triangular K L) M] [FiniteDimensional K M]

omit [FiniteDimensional K M] in
theorem module_equiv_canonical_iff (k b s d : ℕ) :
    Nonempty (M ≃ₗ[Triangular K L] CanonicalModule K L k b s d) ↔
    ReverseArrowIsomorphic K L (cornerArrow K L M) (reverseCanonical K L k b s d) := by
  rw [← model_isomorphic_iff]
  let e := moduleEquivCornerModel K L M
  exact ⟨fun ⟨h⟩ ↦ ⟨e.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨e.trans h⟩⟩

theorem module_existsUnique_canonical :
    ∃! q : ℕ × ℕ × ℕ × ℕ, Nonempty (M ≃ₗ[Triangular K L] CanonicalModule K L q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  obtain ⟨q,hq,hu⟩ := reverse_existsUnique_canonical K L (cornerArrow K L M)
  exact ⟨q, (module_equiv_canonical_iff K L M ..).mpr hq,
    fun p hp ↦ hu p ((module_equiv_canonical_iff K L M ..).mp hp)⟩

private theorem canonical_dimension (k b s d : ℕ) :
    finrank K (CanonicalModule K L k b s d) = k+s+2*d+2*(d+s+b) := by
  change finrank K (CanonicalSource K L k s d × CanonicalTarget L d s b) = _
  rw [Module.finrank_prod]
  obtain ⟨hw,hv,_,_⟩ := reverseCanonical_ranks K L k b s d
  have he := Module.finrank_mul_finrank K L (CanonicalTarget L d s b)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K L, hw] at he
  omega

private theorem canonical_product (k b s d k' b' s' d' : ℕ) :
    Nonempty ((CanonicalModule K L k b s d × CanonicalModule K L k' b' s' d') ≃ₗ[Triangular K L]
      CanonicalModule K L (k+k') (b+b') (s+s') (d+d')) := by
  obtain ⟨e⟩ := (model_isomorphic_iff K L _ _).mpr
    (reverseCanonical_prodMap_isomorphic K L k b s d k' b' s' d')
  exact ⟨(modelProdEquiv K L _ _).symm.trans e⟩

/-- A nonzero finite module for which every product decomposition has a zero-dimensional
factor. Test modules live in the universe of the algebra, which contains all canonical models. -/
def ModuleIndecomposable : Prop :=
  0 < finrank K M ∧ ∀ (P Q : Type (max u v))
    [AddCommGroup P] [Module (Triangular K L) P] [Module K P] [IsScalarTower K (Triangular K L) P] [FiniteDimensional K P]
    [AddCommGroup Q] [Module (Triangular K L) Q] [Module K Q] [IsScalarTower K (Triangular K L) Q] [FiniteDimensional K Q],
    Nonempty (M ≃ₗ[Triangular K L] P × Q) → finrank K P = 0 ∨ finrank K Q = 0

private theorem split_nontrivial (k b s d : ℕ) (h : 2 ≤ k+b+s+d) :
    ∃ i j l m i' j' l' m' : ℕ, k = i+i' ∧ b = j+j' ∧ s = l+l' ∧ d = m+m' ∧
      0 < i+j+l+m ∧ 0 < i'+j'+l'+m' := by
  by_cases hk : 0 < k
  · exact ⟨1,0,0,0,k-1,b,s,d, by omega⟩
  by_cases hb : 0 < b
  · exact ⟨0,1,0,0,k,b-1,s,d, by omega⟩
  by_cases hs : 0 < s
  · exact ⟨0,0,1,0,k,b,s-1,d, by omega⟩
  exact ⟨0,0,0,1,k,b,s,d-1, by omega⟩

theorem moduleIndecomposable_iff_single_block (k b s d : ℕ)
    (h : Nonempty (M ≃ₗ[Triangular K L] CanonicalModule K L k b s d)) :
    ModuleIndecomposable K L M ↔ k+b+s+d = 1 := by
  obtain ⟨e⟩ := h
  have hm := (e.restrictScalars K).finrank_eq
  rw [canonical_dimension] at hm
  constructor
  · rintro ⟨hn,hj⟩
    by_contra hn1
    obtain ⟨i,j,l,m,i',j',l',m',rfl,rfl,rfl,rfl,ha,hb⟩ :=
      split_nontrivial k b s d (by omega)
    obtain ⟨p⟩ := canonical_product K L i j l m i' j' l' m'
    have hz := hj _ _ ⟨e.trans p.symm⟩
    rw [canonical_dimension, canonical_dimension] at hz
    omega
  · intro hn
    refine ⟨by omega, ?_⟩
    intro P Q _ _ _ _ _ _ _ _ _ _ ⟨g⟩
    obtain ⟨⟨i,j,l,m⟩, ⟨p⟩, _⟩ := module_existsUnique_canonical K L P
    obtain ⟨⟨i',j',l',m'⟩, ⟨q⟩, _⟩ := module_existsUnique_canonical K L Q
    obtain ⟨t⟩ := canonical_product K L i j l m i' j' l' m'
    have hsum := (g.trans (p.prodCongr q)).trans t
    obtain ⟨x, _, hu⟩ := module_existsUnique_canonical K L M
    have hc := (hu (k,b,s,d) ⟨e⟩).trans (hu (i+i',j+j',l+l',m+m') ⟨hsum⟩).symm
    simp only [Prod.mk.injEq] at hc
    have hp := (p.restrictScalars K).finrank_eq
    have hq := (q.restrictScalars K).finrank_eq
    change finrank K P = finrank K (CanonicalModule K L i j l m) at hp
    change finrank K Q = finrank K (CanonicalModule K L i' j' l' m') at hq
    rw [canonical_dimension] at hp hq
    omega

end QuadraticTriangular

namespace QuadraticTriangular.NormalFormTests

abbrev K := ZMod 2
abbrev L := GaloisField 2 2

local instance : Algebra.IsQuadraticExtension K L where
  finrank_eq_two' := GaloisField.finrank 2 (by decide)

private theorem test_criterion (k b s d : ℕ) :
    ModuleIndecomposable K L (CanonicalModule K L k b s d) ↔ k+b+s+d = 1 :=
  moduleIndecomposable_iff_single_block K L _ k b s d ⟨LinearEquiv.refl _ _⟩

example : ¬ ModuleIndecomposable K L (CanonicalModule K L 0 0 0 0) := by
  rw [test_criterion]
  decide

example : ModuleIndecomposable K L (CanonicalModule K L 0 0 1 0) :=
  (test_criterion ..).mpr rfl

example : ¬ ModuleIndecomposable K L (CanonicalModule K L 0 0 1 1) := by
  rw [test_criterion]
  decide


end QuadraticTriangular.NormalFormTests

#print axioms QuadraticTriangular.moduleEquivCornerModel
#print axioms QuadraticTriangular.cornerIsoOfModuleEquiv
#print axioms QuadraticTriangular.modelProdEquiv
#print axioms QuadraticTriangular.module_equiv_iff_corner
#print axioms QuadraticTriangular.module_equiv_iff_dimensions
#print axioms QuadraticTriangular.module_equiv_canonical_iff
#print axioms QuadraticTriangular.module_existsUnique_canonical
#print axioms QuadraticTriangular.moduleIndecomposable_iff_single_block
