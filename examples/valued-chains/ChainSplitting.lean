import InjectiveChain
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace TerminalFlags
open LinearMap
structure RawChain (K : Type*) [Field K] (T : Type*) [AddCommGroup T] [Module K T]
    {ι : Type*} [LinearOrder ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] where
  into : ∀ i, M i →ₗ[K] T
  forward : ∀ {i j : ι}, i ≤ j → M i →ₗ[K] M j
  compat : ∀ {i j : ι} (h : i ≤ j) (x : M i), into j (forward h x) = into i x
  forward_refl : ∀ i x, forward (le_refl i) x = x
  forward_trans : ∀ {i j k : ι} (h : i ≤ j) (h' : j ≤ k) x, forward h' (forward h x) = forward (h.trans h') x

namespace RawChain
variable {K T ι : Type*} [Field K] [AddCommGroup T] [Module K T] [LinearOrder ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] (f : RawChain K T M)

def inc {i j : ι} (h : i ≤ j) : range (f.into i) →ₗ[K] range (f.into j) :=
  Submodule.inclusion (by rintro x ⟨y,rfl⟩; exact ⟨f.forward h y, f.compat h y⟩)

abbrev SectionAt (i : ι) := {s : range (f.into i) →ₗ[K] M i // ∀ x, f.into i (s x) = x}

private noncomputable def someSection (i : ι) : f.SectionAt i := by
  let hs := (f.into i).rangeRestrict.exists_rightInverse_of_surjective (f.into i).range_rangeRestrict
  exact ⟨hs.choose,fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hs.choose_spec x)⟩

private theorem extendSection {i j : ι} (h : i ≤ j) (s : f.SectionAt i) :
    ∃ t : f.SectionAt j, ∀ x, t.val (f.inc h x) = f.forward h (s.val x) := by
  obtain ⟨r,hr⟩ := (f.inc h).exists_leftInverse_of_injective (ker_eq_bot.mpr (fun _ _ he ↦ Subtype.ext (congrArg (fun z : range (f.into j) ↦ (z : T)) he)))
  let t := f.someSection j
  let d := (f.forward h).comp s.val - t.val.comp (f.inc h)
  refine ⟨⟨t.val + d.comp r, ?_⟩, ?_⟩
  · intro x
    change f.into j (t.val x + (f.forward h (s.val (r x)) - t.val (f.inc h (r x)))) = _
    rw [map_add, map_sub, t.property, t.property, f.compat, s.property]
    change (x : T) + ((r x : T) - (r x : T)) = _
    simp
  · intro x
    change t.val (f.inc h x) + (f.forward h (s.val (r (f.inc h x))) - t.val (f.inc h (r (f.inc h x)))) = _
    rw [show r (f.inc h x) = x from LinearMap.congr_fun hr x]
    abel

variable {n : ℕ} {V : Fin (n+1) → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

private noncomputable def sections (g : RawChain K T V) (i : Fin (n+1)) : g.SectionAt i :=
  Fin.induction (g.someSection 0) (fun j s ↦ (g.extendSection (Fin.castSucc_le_succ j) s).choose) i

private theorem sections_step (g : RawChain K T V) (j : Fin n) (x) :
    (g.sections j.succ).val (g.inc (Fin.castSucc_le_succ j) x) =
      g.forward (Fin.castSucc_le_succ j) ((g.sections j.castSucc).val x) := by
  simpa only [sections, Fin.induction_succ] using
    (g.extendSection (Fin.castSucc_le_succ j) (g.sections j.castSucc)).choose_spec x

theorem exists_sections {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (g : RawChain K T V) : ∃ s : ∀ i, g.SectionAt i,
      ∀ {i j} (h : i ≤ j) x, (s j).val (g.inc h x) = g.forward h ((s i).val x) := by
  cases n with
  | zero => exact ⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩
  | succ n =>
    refine ⟨g.sections, ?_⟩
    intro i j
    induction j using Fin.induction generalizing i with
    | zero =>
      intro h x
      obtain rfl : i = 0 := le_antisymm h (Fin.zero_le _)
      exact (g.forward_refl _ _).symm
    | succ j ih =>
      intro h x
      rcases eq_or_lt_of_le h with rfl | hl
      · exact (g.forward_refl _ _).symm
      · have hij : i ≤ j.castSucc := Nat.le_of_lt_succ (show i.val < j.val+1 from hl)
        rw [← g.forward_trans hij (Fin.castSucc_le_succ j), ← ih hij]
        exact g.sections_step j (g.inc hij x)
end RawChain
end TerminalFlags
