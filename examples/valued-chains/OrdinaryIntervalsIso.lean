import OrdinaryIntervalsValued
import RawChainIsomorphism

namespace TerminalFlags

variable {K L T U : Type*} [Field K] [Field L] [AddCommGroup T] [Module K T] [Module L T]
  [AddCommGroup U] [Module K U] [Module L U] [Subsingleton T] [Subsingleton U]
  {n : ℕ} {V W : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] {f : RawChain K T V} {g : RawChain K U W}
  {a b c d : Fin n}

private noncomputable def axisEquiv {F : ∀ {i j : Fin n}, i ≤ j → V i →ₗ[K] V j}
    (I : OrdinaryInterval F a b) {i : Fin n} (ha : a ≤ i) (hb : i ≤ b) : K ≃ₗ[K] V i :=
  LinearEquiv.ofBijective ((LinearMap.id : K →ₗ[K] K).smulRight (I.vec i))
    ⟨smul_left_injective K (I.nonzero i ha hb), I.spans i ha hb⟩

private noncomputable def intervalNode (I : OrdinaryInterval f.forward a b)
    (J : OrdinaryInterval g.forward a b) (i : Fin n) : V i ≃ₗ[K] W i := by
  classical
  by_cases h : a ≤ i ∧ i ≤ b
  · exact (axisEquiv I h.1 h.2).symm.trans (axisEquiv J h.1 h.2)
  · letI : Subsingleton (V i) := ⟨fun x y ↦ (I.outside i h x).trans (I.outside i h y).symm⟩
    letI : Subsingleton (W i) := ⟨fun x y ↦ (J.outside i h x).trans (J.outside i h y).symm⟩
    exact LinearEquiv.ofSubsingleton _ _

omit [Subsingleton T] [Subsingleton U] in
private theorem intervalNode_vec (I : OrdinaryInterval f.forward a b)
    (J : OrdinaryInterval g.forward a b) {i : Fin n} (h : a ≤ i ∧ i ≤ b) :
    intervalNode I J i (I.vec i) = J.vec i := by
  have hI : axisEquiv I h.1 h.2 1 = I.vec i := one_smul K _
  have hJ : axisEquiv J h.1 h.2 1 = J.vec i := one_smul K _
  rw [← hI, ← hJ]
  simp [intervalNode,h]

/-- Terminal-zero interval chains are isomorphic precisely when their endpoint pairs agree. -/
theorem ordinaryInterval_rawIso_iff (I : OrdinaryInterval f.forward a b)
    (J : OrdinaryInterval g.forward c d) :
    Nonempty (RawIso L f g) ↔ a = c ∧ b = d := by
  classical
  constructor
  · rintro ⟨e⟩
    have supp (i) : (a ≤ i ∧ i ≤ b) ↔ c ≤ i ∧ i ≤ d := by
      rw [← I.support_iff, ← J.support_iff]
      constructor
      · rintro ⟨x,hx⟩
        exact ⟨e.node i x, (e.node i).map_ne_zero_iff.mpr hx⟩
      · rintro ⟨x,hx⟩
        exact ⟨(e.node i).symm x, (e.node i).symm.map_ne_zero_iff.mpr hx⟩
    exact ⟨le_antisymm ((supp c).2 ⟨le_rfl,J.ordered⟩).1 ((supp a).1 ⟨le_rfl,I.ordered⟩).1,
      le_antisymm ((supp b).1 ⟨I.ordered,le_rfl⟩).2 ((supp d).2 ⟨J.ordered,le_rfl⟩).2⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨LinearEquiv.ofSubsingleton _ _, intervalNode I J, fun _ _ ↦ Subsingleton.elim _ _, ?_⟩⟩
    intro i j h x
    by_cases hi : a ≤ i ∧ i ≤ b
    · by_cases hj : a ≤ j ∧ j ≤ b
      · obtain ⟨k,rfl⟩ := I.spans i hi.1 hi.2 x
        simp [I.natural i j h hi.1 hj.2, J.natural i j h hi.1 hj.2, intervalNode_vec I J hi,
          intervalNode_vec I J hj]
      · exact (J.outside j hj _).trans (J.outside j hj _).symm
    · simp [I.outside i hi x]

#print axioms ordinaryInterval_rawIso_iff
end TerminalFlags


