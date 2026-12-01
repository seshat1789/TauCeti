import ChainSplittingProduct

namespace TerminalFlags.RawChain
open LinearMap
variable {K T : Type*} (L : Type*) [Field K] [Field L] [AddCommGroup T]
  [Module K T] [Module L T]
  {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (g : RawChain K T V)

/-- A nonzero representation whose every commuting idempotent family is zero or identity.
The map on the terminal vertex is linear over the extension field. -/
def ValuedIndecomp : Prop :=
  (Nontrivial T ∨ ∃ i, Nontrivial (V i)) ∧
  ∀ (a : T →ₗ[L] T) (p : ∀ i, V i →ₗ[K] V i),
    (∀ x, a (a x) = a x) → (∀ i x, p i (p i x) = p i x) →
    (∀ i x, g.into i (p i x) = a (g.into i x)) →
    (∀ i j (h : i ≤ j) x, g.forward h (p i x) = p j (g.forward h x)) →
    (a = 0 ∧ ∀ i, p i = 0) ∨ (a = LinearMap.id ∧ ∀ i, p i = LinearMap.id)

theorem valuedIndecomp_zero_iff [Subsingleton T] :
    g.ValuedIndecomp L ↔ (∃ i, ∃ x : V i, x ≠ 0) ∧
      ∀ (p : ∀ i, V i →ₗ[K] V i), (∀ i x, p i (p i x) = p i x) →
      (∀ i j (h : i ≤ j) x, g.forward h (p i x) = p j (g.forward h x)) →
      (∀ i, p i = 0) ∨ ∀ i, p i = LinearMap.id := by
  constructor
  · rintro ⟨hn,hi⟩
    refine ⟨?_,fun p hp hc ↦ ?_⟩
    · obtain hn | ⟨i,hi⟩ := hn
      · exact (not_nontrivial T hn).elim
      · exact ⟨i, exists_ne (0 : V i)⟩
    · exact (hi 0 p (fun _ ↦ rfl) hp (fun _ _ ↦ Subsingleton.elim _ _) hc).imp And.right And.right
  · rintro ⟨⟨i,x,hx⟩,hi⟩
    refine ⟨Or.inr ⟨i,⟨x,0,hx⟩⟩,fun a p _ hp _ hc ↦ ?_⟩
    exact (hi p hp hc).imp (fun h ↦ ⟨Subsingleton.elim _ _,h⟩) (fun h ↦ ⟨Subsingleton.elim _ _,h⟩)

theorem injective_of_valuedIndecomp [Nontrivial T] (hind : g.ValuedIndecomp L) :
    ∀ i, Function.Injective (g.into i) := by
  obtain ⟨s,hs⟩ := g.exists_sections
  let p (i) := LinearMap.id (R := K) (M := V i) - (s i).val.comp (g.into i).rangeRestrict
  have pe (i) (x : V i) : p i x = x - (s i).val ((g.into i).rangeRestrict x) := rfl
  have zero (i) (x : V i) : g.into i (p i x) = 0 := by
    rw [pe, map_sub, (s i).property]
    exact sub_self _
  obtain h | h := hind.2 0 p (fun _ ↦ rfl) (fun i x ↦ by
    rw [pe i (p i x), show (g.into i).rangeRestrict (p i x) = 0 from Subtype.ext (zero i x),map_zero,sub_zero])
    zero (fun i j h x ↦ by
      have he : (g.into j).rangeRestrict (g.forward h x) = g.inc h ((g.into i).rangeRestrict x) :=
        Subtype.ext (g.compat h x)
      rw [pe, pe, he, hs, map_sub])
  · intro i x y hxy
    have e (z : V i) := sub_eq_zero.mp ((pe i z).symm.trans (LinearMap.congr_fun (h.2 i) z))
    exact (e x).trans ((congrArg (s i).val (Subtype.ext hxy)).trans (e y).symm)
  · obtain ⟨x,hx⟩ := exists_ne (0 : T)
    exact (hx (LinearMap.congr_fun h.1 x).symm).elim

#print axioms injective_of_valuedIndecomp
end TerminalFlags.RawChain
