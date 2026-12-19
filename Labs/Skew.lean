module

public import Mathlib

/-
Skew-symmetric sequences: the odd-lag autocorrelations vanish and the energy is fixed modulo 8.

A sequence of odd length N = 2c + 1 is skew-symmetric when s (c + j) = (-1)^j s (c - j) for j <= c. Then every
odd-lag autocorrelation is zero (`corr_odd_eq_zero`); every even-lag one is a sum of an odd number of signs, hence
odd, hence its square is 1 modulo 8; so the energy is c modulo 8 (`energy_skew_mod_eight`). The search uses this to
cut a node as soon as its bound exceeds the largest energy of that residue below the incumbent.
-/

@[expose] public section

open Finset

namespace Labs

/-- The aperiodic autocorrelation of `s` (length `N`) at lag `k`: `C_k = sum_{i < N - k} s_i s_{i+k}`. -/
def corr (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range (N - k), s i * s (i + k)

/-- The energy (merit-factor numerator) `E = sum_{k=1}^{N-1} C_k^2`. -/
def energy (N : ℕ) (s : ℕ → ℤ) : ℤ := ∑ k ∈ range (N - 1), corr N s (k + 1) ^ 2

/-- `s` is a ±1 sequence on positions `0 .. N-1`. -/
def IsSign (N : ℕ) (s : ℕ → ℤ) : Prop := ∀ i < N, s i = 1 ∨ s i = -1

/-- Skew symmetry about the centre `c` (length `2c + 1`): `s (c + j) = (-1)^j s (c - j)` for `j <= c`. -/
def IsSkew (c : ℕ) (s : ℕ → ℤ) : Prop := ∀ j ≤ c, s (c + j) = (-1) ^ j * s (c - j)

/-- Reflection through the centre: `s (2c - m) = (-1)^(c + m) s m` for `m <= 2c`. -/
lemma skew_reflect {c : ℕ} {s : ℕ → ℤ} (h : IsSkew c s) {m : ℕ} (hm : m ≤ 2 * c) :
    s (2 * c - m) = (-1) ^ (c + m) * s m := by
  rcases le_total m c with hmc | hcm
  · have := h (c - m) (Nat.sub_le c m)
    rw [show c + (c - m) = 2 * c - m by omega, show c - (c - m) = m by omega] at this
    rw [this]; congr 1
    rw [show c + m = (c - m) + 2 * m by omega, pow_add, pow_mul]; simp
  · have := h (m - c) (by omega)
    rw [show c + (m - c) = m by omega, show c - (m - c) = 2 * c - m by omega] at this
    rw [this, ← mul_assoc, ← pow_add, show c + m + (m - c) = 2 * m by omega, pow_mul]; simp

/-- Every odd-lag autocorrelation of a skew-symmetric sequence of length `2c + 1` vanishes. -/
theorem corr_odd_eq_zero {c : ℕ} {s : ℕ → ℤ} (h : IsSkew c s) {k : ℕ} (hk : Odd k) :
    corr (2 * c + 1) s k = 0 := by
  unfold corr
  set n := 2 * c + 1 - k
  have hrefl : ∑ i ∈ range n, s i * s (i + k) = ∑ i ∈ range n, s (n - 1 - i) * s (n - 1 - i + k) :=
    (sum_range_reflect (fun i => s i * s (i + k)) n).symm
  have hterm : ∀ i ∈ range n, s (n - 1 - i) * s (n - 1 - i + k) = -(s i * s (i + k)) := by
    intro i hi
    rw [mem_range] at hi
    have hk1 : 1 ≤ k := hk.pos
    have e1 : n - 1 - i = 2 * c - (i + k) := by omega
    have e2 : n - 1 - i + k = 2 * c - i := by omega
    rw [e2, e1, skew_reflect h (by omega), skew_reflect h (by omega)]
    have : ((-1 : ℤ) ^ (c + (i + k)) * (-1) ^ (c + i)) = -1 := by
      rw [← pow_add, show c + (i + k) + (c + i) = 2 * (c + i) + k by omega, pow_add, pow_mul]
      simp [hk.neg_one_pow]
    linear_combination (s (i + k) * s i) * this
  rw [sum_congr rfl hterm, sum_neg_distrib] at hrefl
  linarith

/-- A sum of `n` signs has the parity of `n`. -/
lemma sum_signs_mod_two (n : ℕ) (f : ℕ → ℤ) (hf : ∀ i < n, f i = 1 ∨ f i = -1) :
    (∑ i ∈ range n, f i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Int.add_emod, ih (fun i hi => hf i (by omega))]
    rcases hf n (by omega) with h | h <;> rw [h] <;> push_cast <;> omega

/-- An odd integer squares to 1 modulo 8. -/
lemma odd_sq_mod_eight (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- Every even-lag autocorrelation (lag `0 < k <= 2c`) of a sign sequence of length `2c + 1` is odd. -/
lemma corr_even_odd {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) {k : ℕ} (hk : Even k) (hk2 : k ≤ 2 * c) :
    corr (2 * c + 1) s k % 2 = 1 := by
  unfold corr
  rw [sum_signs_mod_two]
  · obtain ⟨r, rfl⟩ := hk; omega
  · intro i hi
    rcases hs i (by omega) with h1 | h1 <;> rcases hs (i + k) (by omega) with h2 | h2 <;> simp [h1, h2]

/-- **The mod-8 lemma.** A skew-symmetric sign sequence of length `2c + 1` has energy `E = c (mod 8)`. -/
theorem energy_skew_mod_eight {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    energy (2 * c + 1) s % 8 = (c : ℤ) % 8 := by
  unfold energy
  rw [show 2 * c + 1 - 1 = 2 * c by omega]
  have key : ∀ j ≤ c, (∑ k ∈ range (2 * j), corr (2 * c + 1) s (k + 1) ^ 2) % 8 = (j : ℤ) % 8 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ]
      have h0 : corr (2 * c + 1) s (2 * j + 1) = 0 := corr_odd_eq_zero h ⟨j, rfl⟩
      have h1 := odd_sq_mod_eight _ (corr_even_odd hs (k := 2 * j + 1 + 1) ⟨j + 1, by ring⟩ (by omega))
      rw [h0]
      push_cast
      omega
  exact key c le_rfl

/-- **Even lags modulo 4.** Every even-lag autocorrelation (`2 <= k <= 2c`) of a skew-symmetric sign sequence of
length `N = 2c + 1` is congruent to `N` modulo 4: the terms pair up under the reflection `i -> 2c - k - i`, and the
unpaired middle term is `(-1)^(k/2)`. -/
theorem corr_even_mod_four {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) {k : ℕ}
    (hk : Even k) (hk2 : k ≤ 2 * c) : corr (2 * c + 1) s k % 4 = (2 * c + 1 : ℤ) % 4 := by
  obtain ⟨hh, rfl⟩ := hk
  unfold corr
  -- n = 2c + 1 - 2h terms; the middle one is at i = c - h
  set n := 2 * c + 1 - (hh + hh)
  have hn : n = 2 * (c - hh) + 1 := by omega
  rw [hn]
  -- split range (2m+1) = [0, m) ∪ {m} ∪ (m, 2m]
  set m := c - hh
  have hsplit : ∑ i ∈ range (2 * m + 1), s i * s (i + (hh + hh))
      = ∑ i ∈ range m, s i * s (i + (hh + hh)) + s m * s (m + (hh + hh))
        + ∑ i ∈ range m, s (2 * m - i) * s (2 * m - i + (hh + hh)) := by
    rw [show 2 * m + 1 = (m + 1) + m by ring, sum_range_add, sum_range_succ]
    congr 1
    rw [← sum_range_reflect]
    apply sum_congr rfl; intro i hi; rw [mem_range] at hi
    congr 2 <;> omega
  rw [hsplit]
  have hpair : ∀ i ∈ range m, s (2 * m - i) * s (2 * m - i + (hh + hh)) = s i * s (i + (hh + hh)) := by
    intro i hi; rw [mem_range] at hi
    have e1 : 2 * m - i = 2 * c - (i + (hh + hh)) := by omega
    have e2 : 2 * m - i + (hh + hh) = 2 * c - i := by omega
    rw [e2, e1, skew_reflect h (by omega), skew_reflect h (by omega)]
    have : ((-1 : ℤ) ^ (c + (i + (hh + hh))) * (-1) ^ (c + i)) = 1 := by
      rw [← pow_add, show c + (i + (hh + hh)) + (c + i) = 2 * (c + i + hh) by ring, pow_mul]; simp
    linear_combination (s (i + (hh + hh)) * s i) * this
  rw [sum_congr rfl hpair]
  -- the middle term: s m * s (2c - m) = (-1)^(c + m) = (-1)^hh
  have hmid : s m * s (m + (hh + hh)) = (-1) ^ hh := by
    have e : m + (hh + hh) = 2 * c - m := by omega
    rw [e, skew_reflect h (by omega)]
    have hsq : s m * s m = 1 := by rcases hs m (by omega) with h1 | h1 <;> simp [h1]
    have : ((-1 : ℤ) ^ (c + m)) = (-1) ^ hh := by
      rw [show c + m = 2 * m + hh by omega, pow_add, pow_mul]; simp
    rw [this]; linear_combination ((-1 : ℤ) ^ hh) * hsq
  rw [hmid]
  have hpar := sum_signs_mod_two m (fun i => s i * s (i + (hh + hh))) (fun i hi => by
    rcases hs i (by omega) with h1 | h1 <;> rcases hs (i + (hh + hh)) (by omega) with h2 | h2 <;> simp [h1, h2])
  have hmdef : (m : ℤ) = c - hh := by omega
  rcases Nat.even_or_odd hh with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : ((-1 : ℤ) ^ hh) = 1 := by rw [hr, show r + r = 2 * r by ring, pow_mul]; simp
    rw [this]; omega
  · have : ((-1 : ℤ) ^ hh) = -1 := by rw [hr, pow_succ, pow_mul]; simp
    rw [this]; omega

/-- Non-vacuity: the skew-symmetric sequence `+ + -` (c = 1) satisfies the hypotheses. -/
theorem skew_example : IsSign 3 (fun i => if i = 2 then -1 else 1) ∧ IsSkew 1 (fun i => if i = 2 then -1 else 1) := by
  refine ⟨fun i hi => by interval_cases i <;> simp, fun j hj => by interval_cases j <;> simp⟩

end Labs
