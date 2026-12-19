module

public import Labs.BarkerLength

/-!
# Golay pairs have even length and `2L = S_a² + S_b²`

For a Golay pair `(a, b)` of length `L`, `(∑ a)² + (∑ b)² = 2L + 2 ∑_{k ≥ 1} (C_a(k) + C_b(k)) = 2L`, so `L` is a
sum of two squares. Modulo 4, `C_k ≡ (L - k) + P_k - 1` with `P_k` the product of the terms, so
`P_a(k) P_b(k) = (-1)^{L-k}`; neighbouring lags give `a_j a_{L-1-j} b_j b_{L-1-j} = -1` for every `j`, which
fails at the middle of an odd length (Golay 1961).
-/

@[expose] public section

open Finset

namespace Labs.Gen

/-- **`2L = S_a² + S_b²`** for a Golay pair. -/
theorem golay_sq_sum {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) :
    (∑ i ∈ range L, a i) ^ 2 + (∑ i ∈ range L, b i) ^ 2 = 2 * L := by
  rw [sq_sum_eq, sq_sum_eq, sum_sq_sign ha, sum_sq_sign hb]
  have : ∑ k ∈ range (L - 1), corr L a (k + 1) + ∑ k ∈ range (L - 1), corr L b (k + 1) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun k hk ↦ hg _ (by omega) (by simp at hk; omega)
  linarith

/-- **Golay pairs have even length** (Golay 1961): a Golay pair of length `L ≥ 2` has `L` even. -/
theorem golay_even {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b) (hL : 2 ≤ L)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) : L % 2 = 0 := by
  open Labs.OddBarker in
  by_contra hodd
  set A : ℕ → ℤ := fun k ↦ a (k - 1) with hA
  set B : ℕ → ℤ := fun k ↦ b (k - 1) with hB
  have sA : Sgn L A := fun k hk1 hk ↦ ha _ (by omega)
  have sB : Sgn L B := fun k hk1 hk ↦ hb _ (by omega)
  have hC : ∀ (s : ℕ → ℤ) u, C L (fun k ↦ s (k - 1)) u = corr L s u := by
    intro s u
    unfold C corr
    exact sum_congr rfl fun i _ ↦ by simp only [Nat.add_sub_cancel, show i + 1 + u - 1 = i + u by omega]
  -- `P_a(u) P_b(u) = (-1)^(L-u)` for `1 ≤ u < L`
  have hPP : ∀ u, 1 ≤ u → u < L → P L A u * P L B u = (-1) ^ (L - u) := by
    intro u hu1 hu
    have h1 := C_mod sA u
    have h2 := C_mod sB u
    have h0 := hg u hu1 hu
    rw [hA, hC] at h1; rw [hB, hC] at h2
    rcases Nat.even_or_odd (L - u) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hpow : (-1 : ℤ) ^ (L - u) = 1 := by rw [ht, ← two_mul, pow_mul]; norm_num
      rw [hpow]; rw [ht] at h1 h2; push_cast at h1 h2
      rcases P_pm sA u with p | p <;> rcases P_pm sB u with q | q <;> rw [p] at h1 ⊢ <;> rw [q] at h2 ⊢ <;>
        omega
    · have hpow : (-1 : ℤ) ^ (L - u) = -1 := by rw [ht, pow_succ, pow_mul]; norm_num
      rw [hpow]; rw [ht] at h1 h2; push_cast at h1 h2
      rcases P_pm sA u with p | p <;> rcases P_pm sB u with q | q <;> rw [p] at h1 ⊢ <;> rw [q] at h2 ⊢ <;>
        omega
  obtain ⟨r, hr⟩ : ∃ r, L = 2 * r + 1 := ⟨L / 2, by omega⟩
  have hm1 := P_mul_succ sA (u := r) (by omega)
  have hm2 := P_mul_succ sB (u := r) (by omega)
  have e1 := hPP r (by omega) (by omega)
  have e2 := hPP (r + 1) (by omega) (by omega)
  rw [show L - r = r + 1 by omega] at hm1 hm2
  have hsa := Labs.OddBarker.pm_sq (sA (r + 1) (by omega) (by omega))
  have hsb := Labs.OddBarker.pm_sq (sB (r + 1) (by omega) (by omega))
  have hpar : ((-1 : ℤ) ^ (L - r)) * (-1) ^ (L - (r + 1)) = -1 := by
    rw [← pow_add, show L - r + (L - (r + 1)) = 2 * r + 1 by omega, pow_succ, pow_mul]; norm_num
  have : (P L A r * P L B r) * (P L A (r + 1) * P L B (r + 1)) = 1 := by
    rw [show (P L A r * P L B r) * (P L A (r + 1) * P L B (r + 1)) =
      (P L A r * P L A (r + 1)) * (P L B r * P L B (r + 1)) by ring, hm1, hm2]
    linear_combination (A (r + 1) * A (r + 1)) * hsb + hsa
  rw [e1, e2, hpar] at this
  norm_num at this

end Labs.Gen
