module

public import Labs.Gen.Mod8All
public import Labs.OddBarker

/-!
# The length of a Barker sequence

Every Barker sequence has length in `{1, 2, 3, 4, 5, 7, 11, 13}` or of the form `4t²`. Odd lengths are
`Labs.OddBarker.odd_barker_seq`; for `N ≡ 2 (mod 4)` the floor `E ≥ (3N - 4)/2` excludes every `N ≥ 6`; for
`N ≡ 0 (mod 4)` the lags pair off, `C_{N-k} = -C_k`, so `(∑ s_i)² = N + 2 ∑ C_k = N` (Turyn and Storer).
-/

@[expose] public section

open Finset

namespace Labs.Gen

variable {N : ℕ} {s : ℕ → ℤ}

/-- For `N ≡ 0 (mod 4)` the off-peak lags of a Barker sequence pair off: `C_{N-k} = -C_k`. -/
lemma barker_pair (hs : IsSign N s) (hN : N % 4 = 0) (hb : ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) : corr N s (N - k) = - corr N s k := by
  have h1 := corr_mod_two hs (k := k) hk.le
  have h2 := corr_mod_two hs (k := N - k) (by omega)
  have h3 := pair_mod_four hs (k := k) hk.le
  rw [show N - (N - k) = k by omega] at h2
  have b1 := hb k hk1 hk
  have b2 := hb (N - k) (by omega) (by omega)
  rw [abs_le] at b1 b2
  have hNk : ((N - k : ℕ) : ℤ) = N - k := by omega
  rw [hNk] at h1
  push_cast at h2
  omega

/-- **Even Barker sequences are squares** (Turyn and Storer). For `N ≡ 0 (mod 4)`, a Barker sequence has
`(∑ s_i)² = N`. -/
theorem barker_sq_sum (hs : IsSign N s) (hN : N % 4 = 0)
    (hb : ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1) : (∑ i ∈ range N, s i) ^ 2 = N := by
  rw [sq_sum_eq, sum_sq_sign hs]
  have hT : ∑ k ∈ range (N - 1), corr N s (k + 1) = 0 := by
    have hr := Finset.sum_range_reflect (fun k => corr N s (k + 1)) (N - 1)
    have : ∑ j ∈ range (N - 1), corr N s (N - 1 - 1 - j + 1) =
        ∑ j ∈ range (N - 1), - corr N s (j + 1) :=
      Finset.sum_congr rfl fun j hj => by
        simp only [mem_range] at hj
        rw [show N - 1 - 1 - j + 1 = N - (j + 1) by omega, barker_pair hs hN hb (by omega) (by omega)]
    rw [this, Finset.sum_neg_distrib] at hr
    linarith
  rw [hT]; ring

/-- **The length of a Barker sequence.** A Barker sequence of length `N` has
`N ∈ {1, 2, 3, 4, 5, 7, 11, 13}` or `N = 4t²` for some `t`. -/
theorem barker_length (hs : IsSign N s) (hb : ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1) :
    N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 11 ∨ N = 13 ∨ ∃ t : ℕ, N = 4 * t ^ 2 := by
  rcases Nat.even_or_odd N with he | ho
  · rcases Nat.mod_two_eq_zero_or_one (N / 2) with h0 | h1
    · -- `N ≡ 0 (mod 4)`
      have hN : N % 4 = 0 := by obtain ⟨a, ha⟩ := he; omega
      have hsq := barker_sq_sum hs hN hb
      set S := ∑ i ∈ range N, s i
      have hS : Even S.natAbs := by
        have : (S.natAbs) ^ 2 = N := by
          have := congrArg Int.natAbs hsq
          rw [Int.natAbs_pow] at this; simpa using this
        rw [← Nat.even_pow' two_ne_zero, this]; exact he
      obtain ⟨t, ht⟩ := hS
      right; right; right; right; right; right; right
      refine ⟨t, ?_⟩
      have : (S.natAbs : ℤ) ^ 2 = N := by rw [Int.natAbs_sq]; exact hsq
      have h2 : ((S.natAbs : ℕ) : ℤ) = 2 * t := by rw [ht]; push_cast; ring
      rw [h2] at this
      have : ((N : ℕ) : ℤ) = ((4 * t ^ 2 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    · -- `N ≡ 2 (mod 4)`: the floor `(3N - 4)/2` exceeds `N/2` from `N = 6`
      have hN : N % 4 = 2 := by obtain ⟨a, ha⟩ := he; omega
      have hfl := energy_ge_of_two_mod_four hs hN
      have heq := (energy_eq_half_iff hs).mpr hb
      rw [heq] at hfl
      have : N ≤ 2 := by
        have : (3 * N / 2 - 2 : ℕ) ≤ N / 2 := by exact_mod_cast hfl
        omega
      right; left; omega
  · rcases Labs.OddBarker.odd_barker_seq hs ho hb with h | h | h | h | h | h
    · left; exact h
    · right; right; left; exact h
    · right; right; right; left; exact h
    · right; right; right; right; left; exact h
    · right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; left; exact h

end Labs.Gen
