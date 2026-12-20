module

public import Labs.BarkerBox
public import Labs.Golay

/-!
# Golay array pairs in any dimension

A Golay array pair with sides `σ = [s₁, …, s_d]` is two binary arrays whose aperiodic correlations add to
zero at every nonzero lag. Listing the first two dimensions column by column (`merge`, as for Barker
arrays) gives a Golay pair with sides `[s₁ s₂, s₃, …]`: the merged correlation at a lag is the sum of two
original ones, each pair-sum zero. Repeating down to one dimension gives a Golay sequence pair of length
`s₁ ⋯ s_d`, so no prime `≡ 3 (mod 4)` divides the size of a Golay array pair (Eliahou–Kervaire–Saffari
in one dimension).
-/

@[expose] public section

open Finset Labs.BarkerBox

namespace Labs.GolayBox

/-- A Golay array pair with sides `σ`. -/
def IsGolayBox (σ : List ℕ) (a b : List ℤ → ℤ) : Prop :=
  IsBinaryBox σ a ∧ IsBinaryBox σ b ∧
    ∀ u, inLag σ u → u ≠ List.replicate σ.length 0 → BarkerBox.corr σ a u + BarkerBox.corr σ b u = 0

lemma golay_zero {σ : List ℕ} {a b : List ℤ → ℤ} (h : IsGolayBox σ a b) {u : List ℤ}
    (hu : u.length = σ.length) (hne : u ≠ List.replicate σ.length 0) : BarkerBox.corr σ a u + BarkerBox.corr σ b u = 0 := by
  by_cases hl : inLag σ u
  · exact h.2.2 u hl hne
  · rw [corr_out a hu (by simpa using hl), corr_out b hu (by simpa using hl), add_zero]

lemma merge_binary {s t : ℕ} {σ : List ℕ} {a : List ℤ → ℤ} (hs : 0 < s)
    (ha : IsBinaryBox (s :: t :: σ) a) : IsBinaryBox ((s * t) :: σ) (merge s a) := by
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  intro l hl
  rcases l with _ | ⟨p, m⟩
  · simp [inBox] at hl
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_mul] at hl
  have hp := Int.emod_add_mul_ediv p s
  have hr0 := Int.emod_nonneg p hs'.ne'
  have hrs := Int.emod_lt_of_pos p hs'
  have hY := (box_iff (t := t) (Y := p / s) hr0 hrs).mp (by rw [hp]; exact ⟨hl.1.1, hl.1.2⟩)
  show a ((p % s) :: (p / s) :: m) = 1 ∨ a ((p % s) :: (p / s) :: m) = -1
  apply ha
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hr0, hrs⟩, hY, hl.2⟩

/-- **Merging keeps a Golay pair.** -/
theorem merge_golay {s t : ℕ} {σ : List ℕ} {a b : List ℤ → ℤ} (hs : 0 < s)
    (h : IsGolayBox (s :: t :: σ) a b) : IsGolayBox ((s * t) :: σ) (merge s a) (merge s b) := by
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  refine ⟨merge_binary hs h.1, merge_binary hs h.2.1, fun u hu hne ↦ ?_⟩
  rcases u with _ | ⟨w, v⟩
  · simp [inLag] at hu
  simp only [inLag, Bool.and_eq_true, decide_eq_true_eq] at hu
  have hv := length_of_inLag σ v hu.2
  have hp := Int.emod_add_mul_ediv w s
  have hr0 := Int.emod_nonneg w hs'.ne'
  have hrs := Int.emod_lt_of_pos w hs'
  set x := w % s
  set y := w / s
  rw [← hp, corr_merge s t σ a hr0 hrs y v, corr_merge s t σ b hr0 hrs y v]
  have hl : ∀ z : ℤ, ∀ z', (z :: z' :: v).length = (s :: t :: σ).length := fun _ _ => by simp [hv]
  have hne2 : (x - s) :: (y + 1) :: v ≠ List.replicate (s :: t :: σ).length 0 := by
    simp only [List.length_cons, List.replicate_succ, ne_eq, List.cons.injEq]; omega
  have hne1 : x :: y :: v ≠ List.replicate (s :: t :: σ).length 0 := by
    simp only [List.length_cons, List.replicate_succ, ne_eq, List.cons.injEq]
    rintro ⟨h1, h2, h3⟩
    apply hne
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq]
    exact ⟨by rw [← hp, h1, h2]; ring, h3⟩
  have e1 := golay_zero h (hl _ _) hne1
  have e2 := golay_zero h (hl _ _) hne2
  linarith

lemma reduce : ∀ (τ : List ℕ) (s : ℕ) (a b : List ℤ → ℤ), (∀ x ∈ s :: τ, 0 < x) →
    IsGolayBox (s :: τ) a b → ∃ a' b', IsGolayBox [(s :: τ).prod] a' b'
  | [], s, a, b, _, h => ⟨a, b, by simpa using h⟩
  | t :: τ, s, a, b, hp, h => by
    have hs : 0 < s := hp s (by simp)
    have ht : 0 < t := hp t (by simp)
    obtain ⟨a', b', h'⟩ := reduce τ (s * t) (merge s a) (merge s b)
      (fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.mul_pos hs ht
        · exact hp x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (merge_golay hs h)
    exact ⟨a', b', by simpa [List.prod_cons, mul_assoc] using h'⟩

lemma corr_one (L : ℕ) (a : List ℤ → ℤ) (k : ℕ) :
    BarkerBox.corr [L] a [(k : ℤ)] = Labs.corr L (fun i ↦ a [(i : ℤ)]) k := by
  simp only [BarkerBox.corr, boxSum, BarkerBox.ext, inBox, vadd, List.zipWith_cons_cons, List.zipWith_nil_left,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold Labs.corr
  have hterm : ∀ i ∈ range L, ((if 0 ≤ (i : ℤ) ∧ (i : ℤ) < L then a [(i : ℤ)] else 0) *
      if 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < L then a [(i : ℤ) + k] else 0) =
      if i < L - k then a [(i : ℤ)] * a [((i + k : ℕ) : ℤ)] else 0 := by
    intro i hi
    rw [mem_range] at hi
    rw [if_pos ⟨by omega, by omega⟩]
    by_cases hk : i < L - k
    · rw [if_pos ⟨by omega, by omega⟩, if_pos hk]; push_cast; rfl
    · rw [if_neg (by omega), if_neg hk, mul_zero]
  rw [sum_congr rfl hterm, ← sum_filter, show (range L).filter (· < L - k) = range (L - k) by
    ext i; simp only [mem_filter, mem_range]; omega]

/-- **Golay array pairs.** If a Golay array pair has sides `σ`, all positive, then no prime `≡ 3 (mod 4)`
divides `s₁ ⋯ s_d`. -/
theorem golay_box_prime {σ : List ℕ} {a b : List ℤ → ℤ} (hσ : ∀ s ∈ σ, 0 < s) (hne : σ ≠ [])
    (h : IsGolayBox σ a b) {p : ℕ} (hp : p.Prime) (hpd : p ∣ σ.prod) : p % 4 ≠ 3 := by
  obtain ⟨s, τ, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨a', b', h'⟩ := reduce τ s a b hσ h
  set L := (s :: τ).prod
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (fun h0 ↦ by
    have := hσ 0 h0; omega))
  have hsign : ∀ c : List ℤ → ℤ, IsBinaryBox [L] c → IsSign L (fun i ↦ c [(i : ℤ)]) := by
    intro c hc i hi
    exact hc [(i : ℤ)] (by simp [inBox]; omega)
  refine Labs.Golay.golay_prime (hsign a' h'.1) (hsign b' h'.2.1) hL (fun k hk1 hkL ↦ ?_) hp hpd
  rw [← corr_one, ← corr_one]
  exact h'.2.2 [(k : ℤ)] (by simp [inLag, abs_lt]; omega) (by simp; omega)

end Labs.GolayBox
