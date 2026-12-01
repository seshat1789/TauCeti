import RawChainIsomorphism
import ChainSplittingValued

namespace TerminalFlags.RawIso
variable {K L T U S : Type*} [Field K] [Field L] [AddCommGroup T] [Module K T] [Module L T]
  [AddCommGroup U] [Module K U] [Module L U] [AddCommGroup S] [Module K S] [Module L S]
  {n : ℕ} {V W Z : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
  {f : RawChain K T V} {g : RawChain K U W} {h : RawChain K S Z}

def inverse (e : RawIso L f g) : RawIso L g f where
  terminal := e.terminal.symm
  node i := (e.node i).symm
  comm_term i x := e.terminal.injective (by simpa using (e.comm_term i ((e.node i).symm x)).symm)
  comm_arrows {i j} hij x := (e.node j).injective (by simpa using (e.comm_arrows hij ((e.node i).symm x)).symm)

def compIso (e : RawIso L f g) (d : RawIso L g h) : RawIso L f h where
  terminal := e.terminal.trans d.terminal
  node i := (e.node i).trans (d.node i)
  comm_term i x := by simp [d.comm_term,e.comm_term]
  comm_arrows hij x := by simp [d.comm_arrows,e.comm_arrows]

theorem indecomp_of_iso (e : RawIso L f g) (hg : g.ValuedIndecomp L) : f.ValuedIndecomp L := by
  obtain ⟨hn,hh⟩ := hg
  constructor
  · rcases hn with ht | ⟨i,hi⟩
    · exact Or.inl (e.terminal.symm.injective.nontrivial)
    · exact Or.inr ⟨i,(e.node i).symm.injective.nontrivial⟩
  intro a p ha hp ht hc
  let A := e.terminal.toLinearMap.comp (a.comp e.terminal.symm.toLinearMap)
  let P (i) := (e.node i).toLinearMap.comp ((p i).comp (e.node i).symm.toLinearMap)
  have hA (z) : A (A z) = A z := by simp [A,ha]
  have hP (i z) : P i (P i z) = P i z := by simp [P,hp]
  have hT (i z) : g.into i (P i z) = A (g.into i z) := by
    change g.into i (e.node i (p i ((e.node i).symm z))) = e.terminal (a (e.terminal.symm (g.into i z)))
    rw [e.comm_term, ht]
    exact congrArg (fun y ↦ e.terminal (a y)) (e.inverse.comm_term i z)
  have hC (i j) (t : i ≤ j) (z) : g.forward t (P i z) = P j (g.forward t z) := by
    change g.forward t (e.node i (p i ((e.node i).symm z))) = e.node j (p j ((e.node j).symm (g.forward t z)))
    rw [← e.comm_arrows, hc]
    exact congrArg (fun y ↦ e.node j (p j y)) (e.inverse.comm_arrows t z).symm
  rcases hh A P hA hP hT hC with ⟨h0,hp0⟩ | ⟨h1,hp1⟩
  · left
    constructor
    · ext z
      apply e.terminal.injective
      simpa [A] using LinearMap.congr_fun h0 (e.terminal z)
    · intro i
      ext z
      apply (e.node i).injective
      simpa [P] using LinearMap.congr_fun (hp0 i) (e.node i z)
  · right
    constructor
    · ext z
      apply e.terminal.injective
      simpa [A] using LinearMap.congr_fun h1 (e.terminal z)
    · intro i
      ext z
      apply (e.node i).injective
      simpa [P] using LinearMap.congr_fun (hp1 i) (e.node i z)

end TerminalFlags.RawIso

