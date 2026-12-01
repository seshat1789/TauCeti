import ForkIsomorphism
import OrdinaryIntervalsModel
namespace ValuedFork
open LinearMap Module TerminalFlags
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {T : Type*} [AddCommGroup T] [Module K T] [Module L T] [Subsingleton T]
  {V : Fin 2 → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

abbrev edge (g : RawChain K T V) := g.forward (show (0 : Fin 2) ≤ 1 by decide)

omit [Algebra K L] in
/-- Reading an ordinary two-vertex interval as a fork turns the old second
vertex into the sink; both maps to the terminal space are zero. -/
theorem zero_raw_iff (g : RawChain K T V) :
    ForkIndecomp L (edge g) (g.into 0) ↔ g.ValuedIndecomp L := by
  rw [g.valuedIndecomp_zero_iff L]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨?_,fun p hp hc ↦ ?_⟩
    · rcases hn with ha | hb | ht
      · exact ⟨1,exists_ne 0⟩
      · exact ⟨0,exists_ne 0⟩
      · exact (not_nontrivial T ht).elim
    · let z : ForkHom L (edge g) (g.into 0) (edge g) (g.into 0) :=
        ⟨(p 1,p 0,0),fun x ↦ (hc 0 1 (by decide) x).symm,fun _ ↦ Subsingleton.elim _ _⟩
      obtain ⟨b,h1,h0,_⟩ := h z (hp 1) (hp 0) (fun _ ↦ rfl)
      cases b
      · exact Or.inl (fun i ↦ by fin_cases i; exact h0;exact h1)
      · exact Or.inr (fun i ↦ by fin_cases i; exact h0;exact h1)
  · rintro ⟨⟨i,x,hx⟩,h⟩
    refine ⟨?_,fun z hz hm _ ↦ ?_⟩
    · fin_cases i
      · exact Or.inr (Or.inl ⟨x,0,hx⟩)
      · exact Or.inl ⟨x,0,hx⟩
    · let p (i : Fin 2) : V i →ₗ[K] V i := Fin.cases z.val.2.1 (fun j ↦ by
          have e : j = 0 := Subsingleton.elim _ _
          subst j
          exact z.val.1) i
      have hp (i) (x) : p i (p i x) = p i x := by fin_cases i;exact hm x;exact hz x
      have hc (i j : Fin 2) (hij : i ≤ j) x : g.forward hij (p i x) = p j (g.forward hij x) := by
        fin_cases i <;> fin_cases j
        · rw [g.forward_refl,g.forward_refl]
        · exact (z.property.1 x).symm
        · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
        · rw [g.forward_refl,g.forward_refl]
      rcases h p hp hc with h0 | h1
      · exact ⟨false,h0 1,h0 0,Subsingleton.elim _ _⟩
      · exact ⟨true,h1 1,h1 0,Subsingleton.elim _ _⟩

variable {U : Type*} [AddCommGroup U] [Module K U] [Module L U] [Subsingleton U]
  {W : Fin 2 → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

omit [Algebra K L] [Subsingleton T] in
theorem zero_iso_iff (f : RawChain K T V) (g : RawChain K U W) :
    Nonempty (ForkIso L (edge f) (f.into 0) (edge g) (g.into 0)) ↔ Nonempty (RawIso L f g) := by
  constructor
  · rintro ⟨e⟩
    let node (i : Fin 2) : V i ≃ₗ[K] W i := Fin.cases e.mid (fun j ↦ by
      have eq : j = 0 := Subsingleton.elim _ _
      subst j
      exact e.sink) i
    refine ⟨⟨e.term,node,fun _ _ ↦ Subsingleton.elim _ _,?_⟩⟩
    intro i j h x
    fin_cases i <;> fin_cases j
    · rw [f.forward_refl,g.forward_refl]
    · exact e.left_sq x
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
    · rw [f.forward_refl,g.forward_refl]
  · rintro ⟨e⟩
    exact ⟨⟨e.node 1,e.node 0,e.terminal,e.comm_arrows (show (0 : Fin 2) ≤ 1 by decide),fun _ ↦ Subsingleton.elim _ _⟩⟩

universe v
variable {A B : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
theorem existsUnique_zero (f : B →ₗ[K] A) (t : B →ₗ[K] T) (hi : ForkIndecomp L f t) :
    ∃! ab : IntervalEnds 2, Nonempty (ForkIso L f t (edge (ordinaryChain K L ab)) ((ordinaryChain K L ab).into 0)) := by
  let G := pairChain f (0 : A →ₗ[K] T)
  have he : G.into 0 = t := Subsingleton.elim _ _
  have hind : G.ValuedIndecomp L := (zero_raw_iff G).1 (he.symm ▸ hi)
  obtain ⟨ab,h,hu⟩ := existsUnique_ordinaryChain K L G hind
  refine ⟨ab,?_,?_⟩
  · rw [← he]
    exact (zero_iso_iff G _).2 h
  · intro cd hc
    apply hu cd
    apply (zero_iso_iff G _).1
    rwa [he]

#print axioms existsUnique_zero
end ValuedFork
