import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module
namespace TerminalFlags

variable {K : Type*} [Field K] {n : ℕ} {M : Fin n → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

/-- Ordinary interval coordinates on the original chain: every vertex in the support has a
chosen basis vector, forward maps preserve these vectors, and all outside vertices vanish. -/
structure OrdinaryInterval (F : ∀ {i j : Fin n}, i ≤ j → M i →ₗ[K] M j) (a b : Fin n) where
  ordered : a ≤ b
  vec : ∀ i, M i
  nonzero : ∀ i, a ≤ i → i ≤ b → vec i ≠ 0
  spans : ∀ i, a ≤ i → i ≤ b → ∀ x : M i, ∃ c : K, c • vec i = x
  outside : ∀ i, ¬ (a ≤ i ∧ i ≤ b) → ∀ x : M i, x = 0
  natural : ∀ i j (h : i ≤ j), a ≤ i → j ≤ b → F h (vec i) = vec j

/-- An ordinary finite chain with only trivial idempotent endomorphisms is a single interval
as soon as some vertex is nonzero. No dimension bound on the vertex spaces is required. -/
theorem exists_ordinary_interval
    (F : ∀ {i j : Fin n}, i ≤ j → M i →ₗ[K] M j)
    (hrefl : ∀ i x, F (le_refl i) x = x)
    (htrans : ∀ {i j k : Fin n} (h : i ≤ j) (h' : j ≤ k) x, F h' (F h x) = F (h.trans h') x)
    (hne : ∃ i, ∃ x : M i, x ≠ 0)
    (hind : ∀ (p : ∀ i, M i →ₗ[K] M i),
      (∀ i x, p i (p i x) = p i x) →
      (∀ i j (h : i ≤ j) x, F h (p i x) = p j (F h x)) →
      (∀ i, p i = 0) ∨ ∀ i, p i = LinearMap.id) :
    ∃ a b, Nonempty (OrdinaryInterval F a b) := by
  classical
  let s := Finset.univ.filter (fun i ↦ ∃ x : M i, x ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let b := s.max' hs
  have hb : ∃ x : M b, x ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hafter (i) (h : ¬ i ≤ b) (x : M i) : x = 0 := by
    by_contra hx
    exact h (s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩))
  let t := Finset.univ.filter (fun i ↦ ∃ (h : i ≤ b) (x : M i), F h x ≠ 0)
  have ht : t.Nonempty := by
    obtain ⟨x, hx⟩ := hb
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, x, by simpa [hrefl] using hx⟩⟩
  let a := t.min' ht
  obtain ⟨hab, x, hx⟩ := (Finset.mem_filter.mp (t.min'_mem ht)).2
  have hbefore {i} (h : i ≤ b) (hi : ¬ a ≤ i) (z : M i) : F h z = 0 := by
    by_contra hz
    exact hi (t.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, z, hz⟩))
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  let v (i) : M i := if h : a ≤ i then F h x else 0
  let p (i) : M i →ₗ[K] M i :=
    if h : i ≤ b then (f.comp (F h)).smulRight (v i) else 0
  have hnormal (i) (ha : a ≤ i) (hb : i ≤ b) : f (F hb (v i)) = 1 := by
    simpa [v, ha, htrans] using hf
  have hv (i j) (h : i ≤ j) (ha : a ≤ i) : F h (v i) = v j := by
    simp [v, ha, ha.trans h, htrans]
  have hid (i) (z : M i) : p i (p i z) = p i z := by
    by_cases h : i ≤ b
    · by_cases ha : a ≤ i
      · simp [p, h, hnormal i ha h]
      · simp [p, h, v, ha]
    · simp [p, h]
  have hnat (i j) (h : i ≤ j) (z : M i) : F h (p i z) = p j (F h z) := by
    by_cases hj : j ≤ b
    · have hi := h.trans hj
      by_cases ha : a ≤ i
      · simp [p, hi, hj, hv i j h ha, htrans]
      · simp [p, hi, hj, v, ha, htrans, hbefore hi ha z]
    · rw [hafter j hj (F h (p i z)), hafter j hj (p j (F h z))]
  rcases hind p hid hnat with hz | ho
  · have hfix : p b (F hab x) = F hab x := by simpa [p, v, hrefl, hf] using (dite_eq_left hab : (if h : a ≤ b then F h x else 0) = _)
    exact (hx (by simpa [hz] using hfix.symm)).elim
  · refine ⟨a, b, ⟨⟨hab, v, ?_, ?_, ?_, ?_⟩⟩⟩
    · intro i ha hb h0
      simpa [h0] using hnormal i ha hb
    · intro i ha hb z
      refine ⟨f (F hb z), ?_⟩
      have he : p i z = z := by rw [ho]; rfl
      simpa [p, hb] using he


    · intro i hi z
      have hp : p i z = 0 := by
        by_cases hb : i ≤ b
        · have ha : ¬ a ≤ i := fun ha ↦ hi ⟨ha,hb⟩
          simp [p,hb,v,ha]
        · simp [p,hb]
      simpa [ho] using hp
    · intro i j h ha _
      exact hv i j h ha

end TerminalFlags

