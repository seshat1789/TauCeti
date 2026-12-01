import ChainSplittingValued
import OrdinaryIntervalsCount

open Module
namespace TerminalFlags.RawChain

variable {K L T : Type*} [Field K] [Field L] [AddCommGroup T] [Module K T]
  [Module L T] [Subsingleton T] {n : ℕ} {M : Fin n → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

/-- The nonzero terminal-zero indecomposable chains are exactly the ordinary intervals. -/
theorem valuedIndecomp_iff_ordinaryInterval (g : RawChain K T M) :
    g.ValuedIndecomp L ↔ ∃ a b, Nonempty (OrdinaryInterval g.forward a b) := by
  rw [g.valuedIndecomp_zero_iff L]
  constructor
  · rintro ⟨hne, hind⟩
    exact exists_ordinary_interval g.forward g.forward_refl g.forward_trans hne hind
  · rintro ⟨a,b,⟨I⟩⟩
    have hne := I.nonzero a le_rfl I.ordered
    refine ⟨⟨a,I.vec a,hne⟩, ?_⟩
    intro p hp hnat
    obtain ⟨c,hc⟩ := I.spans a le_rfl I.ordered (p a (I.vec a))
    have hh := hp a (I.vec a)
    rw [← hc,map_smul,← hc,smul_smul] at hh
    have hid : c*c = c := (smul_left_injective K hne) hh
    have hact (i) (ha : a ≤ i) (hb : i ≤ b) : p i (I.vec i) = c • I.vec i := by
      have hv := I.natural a i ha le_rfl hb
      rw [← hv, ← hnat, ← hc, map_smul]
    have hall (i) (z : M i) : p i z = c • z := by
      by_cases h : a ≤ i ∧ i ≤ b
      · obtain ⟨d,rfl⟩ := I.spans i h.1 h.2 z
        rw [map_smul,hact i h.1 h.2,smul_comm]
      · simp [I.outside i h z]
    have hor : c = 1 ∨ c = 0 := by
      by_cases h : c = 0
      · exact Or.inr h
      · exact Or.inl ((mul_eq_left₀ h).1 hid)
    rcases hor with hc1 | hc0
    · right
      intro i
      ext z
      simpa [hc1] using hall i z
    · left
      intro i
      ext z
      simpa [hc0] using hall i z

#print axioms valuedIndecomp_iff_ordinaryInterval
end TerminalFlags.RawChain


