import TerminalFlags

/-!
# Maps between inclusion flags and actual injective chains

For a chain of base-field spaces, remember the composites into its terminal
extension-field line. The ranges form a flag. An equivalence on those ranges
lifts uniquely to equivalences of the preceding vertices. The resulting maps
intertwine all the arrows of the original chain.
-/
namespace TerminalFlags
open Module
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [LinearOrder ι]
  {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]

/-- Every arrow of the chain commutes with the composites to the terminal line. -/
structure Chain (K L : Type*) [Field K] [Field L] [Algebra K L] {ι : Type*} [LinearOrder ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] where
  into : ∀ i, M i →ₗ[K] L
  injective : ∀ i, Function.Injective (into i)
  forward : ∀ {i j : ι}, i ≤ j → M i →ₗ[K] M j
  compat : ∀ {i j : ι} (h : i ≤ j) (x : M i), into j (forward h x) = into i x

variable (f : Chain K L M) (g : Chain K L N)

theorem Chain.range_mono : Monotone fun i ↦ LinearMap.range (f.into i) := by
  rintro i j h x ⟨y,rfl⟩
  exact ⟨f.forward h y,f.compat h y⟩

/-- An isomorphism of the two chains includes its action at each vertex and the
terminal line; its squares with all connecting arrows commute. -/
structure ChainIso (f : Chain K L M) (g : Chain K L N) where
  last : L ≃ₗ[L] L
  atVertex : ∀ i, M i ≃ₗ[K] N i
  atLast : ∀ i x, g.into i (atVertex i x) = last (f.into i x)
  atArrow : ∀ {i j : ι} (h : i ≤ j) x,
    atVertex j (f.forward h x) = g.forward h (atVertex i x)

private noncomputable def identifyRange (i : ι) := LinearEquiv.ofInjective (f.into i) (f.injective i)

/-- Two injective chains ending in a one-dimensional quadratic-field space are
isomorphic exactly when their dimensions agree at every base-field vertex. -/
theorem chainIso_iff_finrank [FiniteDimensional K L] (degree : finrank K L = 2) :
    Nonempty (ChainIso f g) ↔ ∀ i, finrank K (M i) = finrank K (N i) := by
  refine ⟨fun ⟨e⟩ i ↦ (e.atVertex i).finrank_eq,fun h ↦ ?_⟩
  have hr (i : ι) : finrank K (LinearMap.range (f.into i)) = finrank K (LinearMap.range (g.into i)) :=
    (identifyRange f i).finrank_eq.symm.trans ((h i).trans (identifyRange g i).finrank_eq)
  obtain ⟨e,he⟩ := (equivalent_iff_finrank degree f.range_mono g.range_mono).2 hr
  let node (i : ι) : M i ≃ₗ[K] N i := (identifyRange f i).trans <|
    ((e.restrictScalars K).submoduleMap (LinearMap.range (f.into i))).trans <|
    (LinearEquiv.ofEq _ _ (he i)).trans (identifyRange g i).symm
  have commute (i : ι) (x : M i) : g.into i (node i x) = e (f.into i x) := by
    change ((identifyRange g i) ((identifyRange g i).symm _ ) : L) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨⟨e,node,commute,?_⟩⟩
  intro i j hij x
  apply g.injective j
  rw [commute, f.compat, g.compat, commute]

#print axioms chainIso_iff_finrank
end TerminalFlags
