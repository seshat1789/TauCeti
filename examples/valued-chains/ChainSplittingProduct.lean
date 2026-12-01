import ChainSplitting

namespace TerminalFlags.RawChain
open LinearMap
variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
  {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (g : RawChain K T V)

/-- The connecting map restricted to the eventual kernels. -/
def kerForward {i j : Fin n} (h : i ≤ j) : ker (g.into i) →ₗ[K] ker (g.into j) :=
  ((g.forward h).comp (ker (g.into i)).subtype).codRestrict _ (fun x ↦ by
    change g.into j (g.forward h x) = 0
    rw [g.compat, x.property])

private noncomputable def splitAt (i : Fin n) (s : g.SectionAt i) :
    V i ≃ₗ[K] ker (g.into i) × range (g.into i) where
  toFun x := (⟨x - s.val ((g.into i).rangeRestrict x), by simp [mem_ker, s.property]⟩, (g.into i).rangeRestrict x)
  invFun x := x.1.val + s.val x.2
  left_inv x := sub_add_cancel _ _
  right_inv x := by
    have e : (g.into i).rangeRestrict (x.1.val + s.val x.2) = x.2 := by
      apply Subtype.ext
      change g.into i (_ + _) = _
      rw [map_add, x.1.property, s.property, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change x.1.val + s.val x.2 - s.val ((g.into i).rangeRestrict _) = _
      rw [e,add_sub_cancel_right]
    · exact e
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - s.val ((g.into i).rangeRestrict (x+y)) = _
      simp only [map_add, Prod.fst_add, Submodule.coe_add]
      abel
    · exact map_add _ _ _
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      change c • x - s.val ((g.into i).rangeRestrict (c • x)) = c • (x - _)
      simp [smul_sub]
    · exact map_smul _ _ _

/-- At every vertex the decomposition intertwines the original arrows with the product of
the eventual-kernel arrows and the actual inclusions of the terminal image flag.
At the terminal vertex the splitting is the identity on the terminal space. -/
theorem exists_split : ∃ e : ∀ i, V i ≃ₗ[K] ker (g.into i) × range (g.into i),
    (∀ i x, ((e i x).2 : T) = g.into i x) ∧
    ∀ {i j} (h : i ≤ j) x,
      e j (g.forward h x) = (g.kerForward h (e i x).1, g.inc h (e i x).2) := by
  obtain ⟨s,hs⟩ := g.exists_sections
  refine ⟨fun i ↦ g.splitAt i (s i),fun _ _ ↦ rfl,?_⟩
  intro i j h x
  have he : (g.into j).rangeRestrict (g.forward h x) = g.inc h ((g.into i).rangeRestrict x) :=
    Subtype.ext (g.compat h x)
  apply Prod.ext
  · apply Subtype.ext
    change g.forward h x - (s j).val ((g.into j).rangeRestrict (g.forward h x)) =
      g.forward h (x - (s i).val ((g.into i).rangeRestrict x))
    rw [he,hs,map_sub]
  · exact he

/-- For a field-line terminal vertex, the second factor is directly a chain in the
injective-chain API, with unchanged terminal line. -/
def imageChain {L : Type*} [Field L] [Algebra K L] (f : RawChain K L V) :
    Chain K L (fun i ↦ range (f.into i)) where
  into i := (range (f.into i)).subtype
  injective _ := Subtype.val_injective
  forward h := f.inc h
  compat _ _ := rfl

#print axioms exists_split
end TerminalFlags.RawChain
