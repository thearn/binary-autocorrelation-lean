module

public import Labs.Gen.Mod16
public import Labs.Skew

/-!
# Skew-symmetric sequences modulo 16

For a skew-symmetric sequence of length `N = 2c + 1` with `c` even (`N ≡ 1 (mod 4)`), reflection through the
centre sends each odd position `i` to the odd position `2c - i` with the sign `(-1)^(c + i) = -1`, so the
odd-position sum vanishes. The odd-length congruence `energy_mod_sixteen_odd` then makes the energy modulo 16
a function of the sum `S = S₀` alone. At the record lengths `N = 121, 125` this splits the cut by `S mod 8`.
-/

@[expose] public section

open Finset

namespace Labs.Gen

/-- For `c` even, the odd positions of a skew-symmetric sequence of length `2c + 1` sum to zero. -/
lemma sumOdd_skew {c : ℕ} {s : ℕ → ℤ} (h : IsSkew c s) (hc : c % 2 = 0) : sumOdd (2 * c + 1) s = 0 := by
  have hr : sumOdd (2 * c + 1) s = - sumOdd (2 * c + 1) s := by
    unfold sumOdd
    conv_lhs => rw [← sum_range_reflect]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show 2 * c + 1 - 1 - i = 2 * c - i by omega, skew_reflect h (by omega : i ≤ 2 * c)]
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
    · simp only [show ¬ (2 * c - i) % 2 = 1 by omega, show ¬ i % 2 = 1 by omega, ite_false]; simp
    · simp only [show (2 * c - i) % 2 = 1 by omega, hi2, ite_true]
      obtain ⟨a, ha⟩ : ∃ a, c + i = 2 * a + 1 := ⟨(c + i) / 2, by omega⟩
      rw [ha, pow_succ, pow_mul]; simp
  linarith

lemma sum_eq_sumEven_skew {c : ℕ} {s : ℕ → ℤ} (h : IsSkew c s) (hc : c % 2 = 0) :
    ∑ i ∈ range (2 * c + 1), s i = sumEven (2 * c + 1) s := by
  rw [sum_eq_even_add_odd, sumOdd_skew h hc, add_zero]

/-- **Skew-symmetric sequences of length `N ≡ 1 (mod 4)`: the energy modulo 16 depends only on the sum.** -/
theorem energy_mod_sixteen_skew {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s)
    (hc : c % 2 = 0) :
    (16 : ℤ) ∣ energy (2 * c + 1) s - energy (2 * c + 1) (fun _ => 1) -
      ((∑ i ∈ range (2 * c + 1), s i) ^ 2 - ((c + 1 : ℕ) : ℤ) ^ 2) + ((c : ℕ) : ℤ) ^ 2 -
      2 * (2 * (c : ℤ) - 2) * (c : ℤ) := by
  have h16 := energy_mod_sixteen_odd hs (by omega)
  rw [sumOdd_skew h hc, ← sum_eq_sumEven_skew h hc] at h16
  rw [show (2 * c + 1 + 1) / 2 = c + 1 by omega, show (2 * c + 1) / 2 = c by omega] at h16
  push_cast at h16
  obtain ⟨k, hk⟩ := h16
  exact ⟨k, by push_cast; linear_combination hk⟩

/-- **N = 125**: a skew-symmetric sequence has `E ≡ S² + 5 (mod 16)`. -/
theorem energy_mod_sixteen_skew125 {s : ℕ → ℤ} (hs : IsSign 125 s) (h : IsSkew 62 s) :
    energy 125 s % 16 = ((∑ i ∈ range 125, s i) ^ 2 + 5) % 16 := by
  have h16 := energy_mod_sixteen_skew hs h (by norm_num)
  have h1 := six_energy_one 125 (by norm_num)
  norm_num at h16 h1
  have h1' : energy 125 (fun _ => 1) = 643250 := by linarith
  rw [h1'] at h16
  generalize (∑ i ∈ range 125, s i) ^ 2 = a at h16 ⊢
  omega

/-- **N = 121**: a skew-symmetric sequence has `E ≡ S² + 11 (mod 16)`. -/
theorem energy_mod_sixteen_skew121 {s : ℕ → ℤ} (hs : IsSign 121 s) (h : IsSkew 60 s) :
    energy 121 s % 16 = ((∑ i ∈ range 121, s i) ^ 2 + 11) % 16 := by
  have h16 := energy_mod_sixteen_skew hs h (by norm_num)
  have h1 := six_energy_one 121 (by norm_num)
  norm_num at h16 h1
  have h1' : energy 121 (fun _ => 1) = 583220 := by linarith
  rw [h1'] at h16
  generalize (∑ i ∈ range 121, s i) ^ 2 = a at h16 ⊢
  omega

lemma sq_mod16 (S : ℤ) : S ^ 2 % 16 = (S % 8) ^ 2 % 16 := by
  have e : S ^ 2 = (S % 8) ^ 2 + 16 * (4 * (S / 8) ^ 2 + (S / 8) * (S % 8)) := by
    have := Int.emod_add_mul_ediv S 8
    nth_rewrite 1 [← this]; ring
  rw [e, Int.add_mul_emod_self_left]

/-- **The cut at `N = 125` by the class of the sum.** Against the record `846`, a skew-symmetric sequence
with `S ≡ ±1 (mod 8)` that beats it has `E ≤ 838`, and one with `S ≡ ±3 (mod 8)` has `E ≤ 830`. -/
theorem skew125_cut {s : ℕ → ℤ} (hs : IsSign 125 s) (h : IsSkew 62 s) (hE : energy 125 s < 846) :
    ((∑ i ∈ range 125, s i) % 8 = 1 ∨ (∑ i ∈ range 125, s i) % 8 = 7 → energy 125 s ≤ 838) ∧
    ((∑ i ∈ range 125, s i) % 8 = 3 ∨ (∑ i ∈ range 125, s i) % 8 = 5 → energy 125 s ≤ 830) := by
  have h16 := energy_mod_sixteen_skew125 hs h
  have hq := sq_mod16 (∑ i ∈ range 125, s i)
  generalize ∑ i ∈ range 125, s i = S at h16 hq ⊢
  constructor <;> intro hS <;> rcases hS with hS | hS <;> rw [hS] at hq <;> norm_num at hq <;> omega

/-- **The cut at `N = 121` by the class of the sum.** Against the record `844`, a skew-symmetric sequence
with `S ≡ ±1 (mod 8)` that beats it has `E ≤ 828`, and one with `S ≡ ±3 (mod 8)` has `E ≤ 836`. -/
theorem skew121_cut {s : ℕ → ℤ} (hs : IsSign 121 s) (h : IsSkew 60 s) (hE : energy 121 s < 844) :
    ((∑ i ∈ range 121, s i) % 8 = 1 ∨ (∑ i ∈ range 121, s i) % 8 = 7 → energy 121 s ≤ 828) ∧
    ((∑ i ∈ range 121, s i) % 8 = 3 ∨ (∑ i ∈ range 121, s i) % 8 = 5 → energy 121 s ≤ 836) := by
  have h16 := energy_mod_sixteen_skew121 hs h
  have hq := sq_mod16 (∑ i ∈ range 121, s i)
  generalize ∑ i ∈ range 121, s i = S at h16 hq ⊢
  constructor <;> intro hS <;> rcases hS with hS | hS <;> rw [hS] at hq <;> norm_num at hq <;> omega

end Labs.Gen
