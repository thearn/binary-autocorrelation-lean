module

public import Labs.Skew

/-!
# The skew energy as a sum of squares of quarter-offsets

For a skew-symmetric sign sequence of length `N = 2c + 1`, every even-lag correlation is `C_k = r + 4 m_k` with
`r = ±1 ≡ N (mod 4)`, and every odd-lag correlation vanishes. Then `C_k² = 2 r C_k - 1 + 16 m_k²` lag by lag, so
`E = 2 r ∑_k C_k - c + 16 ∑ m_k²` exactly. Modulo 64 only the parities of the `m_k` matter: `16 m² ≡ 16 [m odd]`.
-/

@[expose] public section

open Finset

namespace Labs

/-- The residue `r = ±1` of `2c + 1` modulo 4. -/
def skewR (c : ℕ) : ℤ := if c % 2 = 0 then 1 else -1

/-- The quarter-offset `m = (x - r) / 4`. -/
def quarter (r x : ℤ) : ℤ := (x - r) / 4

lemma sq_quarter {x r : ℤ} (hr : r ^ 2 = 1) (h : (4 : ℤ) ∣ x - r) :
    x ^ 2 = 2 * r * x - 1 + 16 * quarter r x ^ 2 := by
  obtain ⟨m, hm⟩ := h
  have hx : x = r + 4 * m := by linarith
  have hq : quarter r x = m := by unfold quarter; rw [hm]; omega
  rw [hq, hx]; nlinarith [hr]

lemma skewR_sq (c : ℕ) : skewR c ^ 2 = 1 := by unfold skewR; split_ifs <;> norm_num

lemma dvd_sub_skewR {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) {k : ℕ}
    (hk : Even k) (hk2 : k ≤ 2 * c) : (4 : ℤ) ∣ corr (2 * c + 1) s k - skewR c := by
  have := corr_even_mod_four hs h hk hk2
  unfold skewR
  split_ifs with hc <;> omega

/-- **The skew energy, exactly.** For a skew-symmetric sign sequence of length `2c + 1`, with `r = ±1 ≡ 2c + 1
(mod 4)` and `m_j = (C_{2j+2} - r) / 4`: `E = 2 r ∑_k C_k - c + 16 ∑_j m_j²`. -/
theorem energy_skew_squares (c : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    energy (2 * c + 1) s = 2 * skewR c * ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c +
      16 * ∑ j ∈ range c, quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) ^ 2 := by
  unfold energy
  rw [show 2 * c + 1 - 1 = 2 * c by omega]
  have key : ∀ j ≤ c, ∑ k ∈ range (2 * j), corr (2 * c + 1) s (k + 1) ^ 2 =
      2 * skewR c * ∑ k ∈ range (2 * j), corr (2 * c + 1) s (k + 1) - j +
        16 * ∑ i ∈ range j, quarter (skewR c) (corr (2 * c + 1) s (2 * i + 2)) ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_succ, sum_range_succ, ih (by omega)]
      have h0 : corr (2 * c + 1) s (2 * j + 1) = 0 := corr_odd_eq_zero h ⟨j, rfl⟩
      have h1 := sq_quarter (skewR_sq c)
        (dvd_sub_skewR hs h (k := 2 * j + 1 + 1) ⟨j + 1, by ring⟩ (by omega))
      rw [h0, show 2 * j + 1 + 1 = 2 * j + 2 by ring] at *
      rw [h1]
      push_cast
      ring
  exact key c le_rfl

/-- **The skew energy modulo 64**: `E ≡ 2 r ∑_k C_k - c + 16 · #{j < c : m_j odd} (mod 64)`. -/
theorem energy_skew_mod_sixtyfour (c : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    (64 : ℤ) ∣ energy (2 * c + 1) s - (2 * skewR c * ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c +
      16 * ((range c).filter fun j ↦ quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) % 2 = 1).card) := by
  rw [energy_skew_squares c hs h, card_filter]
  push_cast
  have : ∀ m : ℤ, (4 : ℤ) ∣ m ^ 2 - (if m % 2 = 1 then 1 else 0) := by
    intro m
    split_ifs with hm
    · obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
      exact ⟨t ^ 2 + t, by rw [ht]; ring⟩
    · obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
      exact ⟨t ^ 2, by rw [ht]; ring⟩
  have hsum : (4 : ℤ) ∣ ∑ j ∈ range c, (quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) ^ 2 -
      if quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) % 2 = 1 then 1 else 0) :=
    Finset.dvd_sum fun j _ ↦ this _
  rw [Finset.sum_sub_distrib] at hsum
  obtain ⟨t, ht⟩ := hsum
  refine ⟨t, ?_⟩
  push_cast at ht ⊢
  linear_combination 16 * ht

lemma sum_corr_skew (c : ℕ) {s : ℕ → ℤ} (h : IsSkew c s) :
    ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) = ∑ j ∈ range c, corr (2 * c + 1) s (2 * j + 2) := by
  have key : ∀ j, ∑ k ∈ range (2 * j), corr (2 * c + 1) s (k + 1) =
      ∑ i ∈ range j, corr (2 * c + 1) s (2 * i + 2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih,
        corr_odd_eq_zero h ⟨j, rfl⟩, show 2 * j + 1 + 1 = 2 * j + 2 by ring]
      ring
  exact key c

lemma four_quarter {x r : ℤ} (h : (4 : ℤ) ∣ x - r) : 4 * quarter r x = x - r := by
  obtain ⟨m, hm⟩ := h; unfold quarter; rw [hm]; omega

/-- **An integer floor for the skew energy.** With `T = ∑_k C_k` (all lags), `E ≥ 2 r T - c + 4 |T - c r|`:
the quarter-offsets are integers, so `m² ≥ |m|`, and they sum to `(T - c r) / 4`. -/
theorem energy_skew_floor (c : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    2 * skewR c * ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c +
      4 * |∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c * skewR c| ≤ energy (2 * c + 1) s := by
  rw [energy_skew_squares c hs h]
  have hm : ∀ j ∈ range c, |quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2))| ≤
      quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) ^ 2 := by
    intro j _
    set m := quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2))
    rcases abs_cases m with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith
  have hsum : 4 * ∑ j ∈ range c, quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) =
      ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c * skewR c := by
    rw [sum_corr_skew c h, Finset.mul_sum]
    rw [show ((c : ℤ) * skewR c) = ∑ _j ∈ range c, skewR c by simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ four_quarter (dvd_sub_skewR hs h ⟨j + 1, by ring⟩ ?_)
    have := Finset.mem_range.mp hj; omega
  have habs : |∑ j ∈ range c, quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2))| ≤
      ∑ j ∈ range c, quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
  rw [← hsum, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
  linarith

lemma sq_ge_secant (m q : ℤ) : (2 * q + 1) * |m| - q * (q + 1) ≤ m ^ 2 := by
  have h : 0 ≤ (|m| - q) * (|m| - q - 1) := by
    rcases le_or_gt (|m| - q) 0 with h | h
    · nlinarith
    · nlinarith
  nlinarith [sq_abs m]

/-- **The balanced integer floor.** For every `q ≥ 0`, with `T = ∑_k C_k`,
`E ≥ 2 r T - c + 4 (2q + 1) |T - c r| - 16 c q (q + 1)`; `q = 0` is `energy_skew_floor`, and
`q = ⌊|T - c r| / (4c)⌋` gives the least `∑ m²` over integers with the given sum. -/
theorem energy_skew_floor_balanced (c q : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    2 * skewR c * ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c +
      4 * (2 * q + 1) * |∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c * skewR c| -
        16 * c * q * (q + 1) ≤ energy (2 * c + 1) s := by
  rw [energy_skew_squares c hs h]
  have hsum : 4 * ∑ j ∈ range c, quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) =
      ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c * skewR c := by
    rw [sum_corr_skew c h, Finset.mul_sum]
    rw [show ((c : ℤ) * skewR c) = ∑ _j ∈ range c, skewR c by simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ four_quarter (dvd_sub_skewR hs h ⟨j + 1, by ring⟩ ?_)
    have := Finset.mem_range.mp hj; omega
  set m := fun j ↦ quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2))
  have hsec : ∑ j ∈ range c, ((2 * (q : ℤ) + 1) * |m j| - q * (q + 1)) ≤ ∑ j ∈ range c, m j ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ sq_ge_secant (m j) q
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsec
  have habs : |∑ j ∈ range c, m j| ≤ ∑ j ∈ range c, |m j| := Finset.abs_sum_le_sum_abs _ _
  rw [← hsum, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
  have hq : (0 : ℤ) ≤ 2 * q + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left habs hq]

lemma corr_succ_len (s : ℕ → ℤ) {N k : ℕ} (hk : k ≤ N) :
    corr (N + 1) s k = corr N s k + s (N - k) * s N := by
  unfold corr
  rw [show N + 1 - k = N - k + 1 by omega, sum_range_succ, show N - k + k = N by omega]

/-- **The sum of all correlations.** `2 ∑_{k=1}^{N} C_k = S² - ∑ s_i²` for any sequence. -/
theorem two_sum_corr (N : ℕ) (s : ℕ → ℤ) :
    2 * ∑ k ∈ range N, corr N s (k + 1) = (∑ i ∈ range N, s i) ^ 2 - ∑ i ∈ range N, s i ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hlast : corr (N + 1) s (N + 1) = 0 := by unfold corr; simp
    rw [sum_range_succ (fun k ↦ corr (N + 1) s (k + 1)), hlast, add_zero]
    have h1 : ∑ k ∈ range N, corr (N + 1) s (k + 1) =
        ∑ k ∈ range N, corr N s (k + 1) + s N * ∑ i ∈ range N, s i := by
      rw [← sum_range_reflect (fun i ↦ s i) N, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      rw [corr_succ_len s (by omega : k + 1 ≤ N), show N - (k + 1) = N - 1 - k by omega]
      ring
    rw [h1, sum_range_succ, sum_range_succ]
    linear_combination ih

lemma sum_sq_of_sign {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) : ∑ i ∈ range N, s i ^ 2 = N := by
  rw [show (N : ℤ) = ∑ _i ∈ range N, (1 : ℤ) by simp]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rcases hs i (Finset.mem_range.mp hi) with h | h <;> rw [h] <;> norm_num

/-- **The integer floor in terms of the sum `S`.** For a skew-symmetric sign sequence of length `N = 2c + 1`,
`2 E ≥ 2 r (S² - N) - 2c + 4 |S² - N - 2 c r|`, with `r = ±1 ≡ N (mod 4)`. -/
theorem energy_skew_floor_sum (c : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    2 * skewR c * ((∑ i ∈ range (2 * c + 1), s i) ^ 2 - (2 * c + 1)) - 2 * c +
      4 * |(∑ i ∈ range (2 * c + 1), s i) ^ 2 - (2 * c + 1) - 2 * c * skewR c| ≤
        2 * energy (2 * c + 1) s := by
  have hT := two_sum_corr (2 * c + 1) s
  rw [sum_sq_of_sign hs, sum_range_succ, show 2 * c + 1 = 2 * c + 1 by rfl] at hT
  have hl : corr (2 * c + 1) s (2 * c + 1) = 0 := by unfold corr; simp
  rw [hl, add_zero] at hT
  have hf := energy_skew_floor c hs h
  set T := ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1)
  have e : (∑ i ∈ range (2 * c + 1), s i) ^ 2 - (2 * c + 1) - 2 * c * skewR c = 2 * (T - c * skewR c) := by
    push_cast at hT ⊢; linarith
  have e2 : (∑ i ∈ range (2 * c + 1), s i) ^ 2 - (2 * c + 1) = 2 * T := by push_cast at hT ⊢; linarith
  rw [e, e2, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
  linarith

/-- **The record cut**: a skew-symmetric sequence of length 121 with energy below 844 has `|S| < 23` (so `|S| ≤ 21`, `S` being odd). -/
theorem skew121_sum_le {s : ℕ → ℤ} (hs : IsSign 121 s) (h : IsSkew 60 s) (hE : energy 121 s < 844) :
    |∑ i ∈ range 121, s i| < 23 := by
  have hf := energy_skew_floor_sum 60 hs h
  have ha := le_abs_self ((∑ i ∈ range (2 * 60 + 1), s i) ^ 2 - (2 * 60 + 1) - 2 * 60 * skewR 60)
  simp only [show 2 * 60 + 1 = 121 by rfl, skewR, show (60 : ℕ) % 2 = 0 by rfl, ite_true] at hf ha
  set S := ∑ i ∈ range 121, s i
  rw [abs_lt]
  push_cast at hf ha
  constructor <;> by_contra hc <;> push_neg at hc <;> nlinarith

/-- **The record cut**: a skew-symmetric sequence of length 125 with energy below 846 has `|S| < 23` (so `|S| ≤ 21`, `S` being odd). -/
theorem skew125_sum_le {s : ℕ → ℤ} (hs : IsSign 125 s) (h : IsSkew 62 s) (hE : energy 125 s < 846) :
    |∑ i ∈ range 125, s i| < 23 := by
  have hf := energy_skew_floor_sum 62 hs h
  have ha := le_abs_self ((∑ i ∈ range (2 * 62 + 1), s i) ^ 2 - (2 * 62 + 1) - 2 * 62 * skewR 62)
  simp only [show 2 * 62 + 1 = 125 by rfl, skewR, show (62 : ℕ) % 2 = 0 by rfl, ite_true] at hf ha
  set S := ∑ i ∈ range 125, s i
  rw [abs_lt]
  push_cast at hf ha
  constructor <;> by_contra hc <;> push_neg at hc <;> nlinarith

end Labs
