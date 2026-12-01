import ForkIndecomp
import ChainSplittingClassification
namespace ValuedFork
open LinearMap TerminalFlags Module
universe v
variable {K L : Type*} [Field K] [Field L] {A B : Type v} {T : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup T] [Module K T] [Module L T]

abbrev Pair (A B : Type v) (i : Fin 2) : Type v := Fin.cases (motive := fun _ ↦ Type v) A (fun _ ↦ B) i
instance pairAdd (i : Fin 2) : AddCommGroup (Pair A B i) := Fin.cases (motive := fun j ↦ AddCommGroup (Pair A B j)) (inferInstanceAs (AddCommGroup A)) (fun _ ↦ inferInstanceAs (AddCommGroup B)) i
instance pairModule (i : Fin 2) : Module K (Pair A B i) := Fin.cases (motive := fun j ↦ Module K (Pair A B j)) (inferInstanceAs (Module K A)) (fun _ ↦ inferInstanceAs (Module K B)) i

private def pairForward (f : A →ₗ[K] B) (i j : Fin 2) (_h : i ≤ j) :
    Pair A B i →ₗ[K] Pair A B j := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact LinearMap.id
  · exact f
  · exact 0
  · exact LinearMap.id

def pairChain (f : A →ₗ[K] B) (t : B →ₗ[K] T) : RawChain K T (Pair A B) where
  into := Fin.cases (t.comp f) (fun _ ↦ t)
  forward {i j} h := pairForward f i j h
  compat {i j} h x := by fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (by assumption))
  forward_refl i x := by fin_cases i <;> rfl
  forward_trans {i j k} h h' x := by fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (by assumption))

theorem chain_indecomp_raw (f : A →ₗ[K] B) (t : B →ₗ[K] T) :
    ChainIndecomp L f t ↔ (pairChain f t).ValuedIndecomp L := by
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨?_,fun a p ha hp hc hn' ↦ ?_⟩
    · rcases hn with h | h | h
      · exact Or.inr ⟨0,h⟩
      · exact Or.inr ⟨1,h⟩
      · exact Or.inl h
    · let z : ChainHom L f t f t := ⟨(p 0,p 1,a),fun x ↦ (hn' 0 1 (by decide) x).symm,fun x ↦ (hc 1 x).symm⟩
      obtain ⟨b,h0,h1,ht⟩ := h z (hp 0) (hp 1) ha
      cases b
      · exact Or.inl ⟨ht,fun i ↦ by fin_cases i; exact h0; exact h1⟩
      · exact Or.inr ⟨ht,fun i ↦ by fin_cases i; exact h0; exact h1⟩
  · rintro ⟨hn,h⟩
    refine ⟨?_,fun z hz hm ht ↦ ?_⟩
    · rcases hn with hn | ⟨i,hi⟩
      · exact Or.inr (Or.inr hn)
      · fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
    · let p (i : Fin 2) : Pair A B i →ₗ[K] Pair A B i := Fin.cases z.val.1 (fun _ ↦ z.val.2.1) i
      have hp (i) (x) : p i (p i x) = p i x := by fin_cases i; exact hz x; exact hm x
      have hc (i) (x) : (pairChain f t).into i (p i x) = z.val.2.2 ((pairChain f t).into i x) := by
        fin_cases i
        · exact (congrArg t (z.property.1 x).symm).trans (z.property.2 _).symm
        · exact (z.property.2 x).symm
      have hh (i j : Fin 2) (hij : i ≤ j) x : (pairChain f t).forward hij (p i x) = p j ((pairChain f t).forward hij x) := by
        fin_cases i <;> fin_cases j <;> first | rfl | exact (z.property.1 x).symm | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (by assumption))
      rcases h z.val.2.2 p ht hp hc hh with h | h
      · exact ⟨false,h.2 0,h.2 1,h.1⟩
      · exact ⟨true,h.2 0,h.2 1,h.1⟩

theorem fork_classification {A : Type*} [AddCommGroup A] [Module K A] [Algebra K L] [IsScalarTower K L T] [Algebra.IsQuadraticExtension K L]
    [FiniteDimensional L T] [Nontrivial T] (f : B →ₗ[K] A) (t : B →ₗ[K] T) (hf : Function.Surjective f) :
    ForkIndecomp L f t ↔ Function.Injective t ∧ finrank L T = 1 := by
  rw [reflect_indecomp_iff f t hf, chain_indecomp_raw, RawChain.valuedIndecomp_iff]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ h 1, fun h i ↦ by
    fin_cases i
    · exact h.comp Subtype.val_injective
    · exact h⟩

#print axioms fork_classification
end ValuedFork
