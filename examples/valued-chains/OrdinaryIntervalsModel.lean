import OrdinaryIntervalsIso

namespace TerminalFlags

abbrev IntervalEnds (n : ℕ) := {ab : Fin n × Fin n // ab.1 ≤ ab.2}

variable (K L : Type*) [Field K] [Field L] [Algebra K L] {n : ℕ}

def ordinarySpace (ab : IntervalEnds n) (i : Fin n) : Submodule K K :=
  if ab.val.1 ≤ i ∧ i ≤ ab.val.2 then ⊤ else ⊥

private def generator (ab : IntervalEnds n) (i : Fin n) : ordinarySpace K ab i :=
  ⟨if ab.val.1 ≤ i ∧ i ≤ ab.val.2 then 1 else 0, by
    by_cases h : ab.val.1 ≤ i ∧ i ≤ ab.val.2 <;> simp [ordinarySpace,h]⟩

private theorem coe_zero_outside {ab : IntervalEnds n} {i : Fin n}
    (h : ¬ (ab.val.1 ≤ i ∧ i ≤ ab.val.2)) (x : ordinarySpace K ab i) : (x : K) = 0 := by
  simpa [ordinarySpace,h] using x.property

/-- Canonical ordinary interval with the zero space at the terminal vertex. -/
def ordinaryChain (ab : IntervalEnds n) :
    RawChain K (⊥ : Submodule L L) (fun i ↦ ordinarySpace K ab i) where
  into _ := 0
  forward {i j} _ := (ordinarySpace K ab i).subtype.smulRight (generator K ab j)
  compat _ _ := rfl
  forward_refl i x := by
    apply Subtype.ext
    by_cases h : ab.val.1 ≤ i ∧ i ≤ ab.val.2
    · simp [generator,h]
    · simp [generator,h,coe_zero_outside K h x]
  forward_trans {i j k} hij hjk x := by
    apply Subtype.ext
    by_cases hi : ab.val.1 ≤ i ∧ i ≤ ab.val.2
    · by_cases hk : ab.val.1 ≤ k ∧ k ≤ ab.val.2
      · have hj : ab.val.1 ≤ j ∧ j ≤ ab.val.2 := ⟨hi.1.trans hij,hjk.trans hk.2⟩
        simp [generator,hj,hk]
      · simp [generator,hk]
    · simp [generator,coe_zero_outside K hi x]

/-- The selected generators exhibit the canonical raw chain as its specified interval. -/
def ordinaryChain_interval (ab : IntervalEnds n) :
    OrdinaryInterval (ordinaryChain K L ab).forward ab.val.1 ab.val.2 where
  ordered := ab.property
  vec := generator K ab
  nonzero i ha hb h := by
    have := congrArg Subtype.val h
    simp [generator,ha,hb] at this
  spans i ha hb x := ⟨x.val, Subtype.ext (by simp [generator,ha,hb])⟩
  outside _ h x := Subtype.ext (coe_zero_outside K h x)
  natural _ _ _ ha hb := by
    apply Subtype.ext
    rename_i i j hij
    have hi := hij.trans hb
    have hj := ha.trans hij
    simp [ordinaryChain,generator,ha,hb,hi,hj]

theorem ordinaryChain_indecomp (ab : IntervalEnds n) : (ordinaryChain K L ab).ValuedIndecomp L :=
  (RawChain.valuedIndecomp_iff_ordinaryInterval _).2 ⟨_,_,⟨ordinaryChain_interval K L ab⟩⟩

theorem ordinaryChain_iso_iff (ab cd : IntervalEnds n) :
    Nonempty (RawIso L (ordinaryChain K L ab) (ordinaryChain K L cd)) ↔ ab = cd := by
  rw [ordinaryInterval_rawIso_iff (ordinaryChain_interval K L ab) (ordinaryChain_interval K L cd)]
  exact ⟨fun h ↦ Subtype.ext (Prod.ext h.1 h.2),fun h ↦ h ▸ ⟨rfl,rfl⟩⟩

theorem existsUnique_ordinaryChain {T : Type*} [AddCommGroup T] [Module K T] [Module L T]
    [Subsingleton T] {M : Fin n → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (g : RawChain K T M) (hg : g.ValuedIndecomp L) :
    ∃! ab : IntervalEnds n, Nonempty (RawIso L g (ordinaryChain K L ab)) := by
  obtain ⟨a,b,⟨I⟩⟩ := (RawChain.valuedIndecomp_iff_ordinaryInterval g).1 hg
  let ab : IntervalEnds n := ⟨(a,b),I.ordered⟩
  refine ⟨ab,(ordinaryInterval_rawIso_iff I (ordinaryChain_interval K L ab)).2 ⟨rfl,rfl⟩,?_⟩
  intro cd h
  have he := (ordinaryInterval_rawIso_iff I (ordinaryChain_interval K L cd)).1 h
  exact Subtype.ext (Prod.ext he.1.symm he.2.symm)

#print axioms existsUnique_ordinaryChain
end TerminalFlags

