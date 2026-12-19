module

public import Labs.Gen.SkewMod16

/-!
# Skew-symmetric sequences modulo 32

A skew-symmetric sequence of centre `c + 1` is a skew-symmetric sequence `t` of centre `c` with one new
end pair `a = s 0`, `b = s (2c + 2) = (-1)^(c+1) a`. At an even lag `k ≤ 2c` the new pair adds `2 a t_{k-1}`
to the correlation, so `E(s) - E(t) = 4c + 1 + 4a ∑_{k even} t_{k-1} C_k`. Since every even-lag correlation
is `N (mod 4)` and `∑_k C_k = (S² - N)/2`, this is `4c + 1 + 4aN S₁ + 2(S² - N) - 4cN (mod 32)`, and the
odd-position sum `S₁` is `0` or `S` by the parity of `c`. Induction on `c` gives
`E ≡ 3S² + 5c - 3` for `c` even and `E ≡ S² + c - 1` for `c` odd, modulo 32.
-/

@[expose] public section

open Finset

namespace Labs.Gen

/-- For `c` odd, the even positions of a skew-symmetric sequence of length `2c + 1` sum to zero. -/
lemma sumEven_skew {c : ℕ} {s : ℕ → ℤ} (h : IsSkew c s) (hc : c % 2 = 1) : sumEven (2 * c + 1) s = 0 := by
  have hr : sumEven (2 * c + 1) s = - sumEven (2 * c + 1) s := by
    unfold sumEven
    conv_lhs => rw [← sum_range_reflect]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show 2 * c + 1 - 1 - i = 2 * c - i by omega, skew_reflect h (by omega : i ≤ 2 * c)]
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
    · simp only [show (2 * c - i) % 2 = 0 by omega, hi2, ite_true]
      obtain ⟨a, ha⟩ : ∃ a, c + i = 2 * a + 1 := ⟨(c + i) / 2, by omega⟩
      rw [ha, pow_succ, pow_mul]; simp
    · simp only [show ¬ (2 * c - i) % 2 = 0 by omega, show ¬ i % 2 = 0 by omega, ite_false]; simp
  linarith

/-- Correlations of a sequence with one new end pair. -/
lemma corr_ext (s : ℕ → ℤ) {N k : ℕ} (hk : k ≤ N) :
    corr (N + 2) s k = s 0 * s k + corr N (fun i => s (i + 1)) k + s (N + 1 - k) * s (N + 1) := by
  unfold corr
  rw [show N + 2 - k = (N - k) + 1 + 1 by omega, sum_range_succ', sum_range_succ]
  have e1 : (N - k) + 1 + k = N + 1 := by omega
  have e2 : N - k + 1 = N + 1 - k := by omega
  rw [show (0 : ℕ) + k = k by simp, e2, show N + 1 - k + k = N + 1 by omega]
  have : ∑ i ∈ range (N - k), s (i + 1) * s (i + 1 + k) = ∑ i ∈ range (N - k), s (i + 1) * s (i + k + 1) :=
    sum_congr rfl fun i _ => by rw [show i + 1 + k = i + k + 1 by omega]
  rw [this]; ring

lemma corr_last (s : ℕ → ℤ) (N : ℕ) : corr (N + 2) s (N + 1) = s 0 * s (N + 1) := by
  unfold corr; rw [show N + 2 - (N + 1) = 1 by omega]; simp

lemma corr_len (s : ℕ → ℤ) (N : ℕ) : corr N s N = 0 := by unfold corr; simp

lemma sq_one_of_sign {x : ℤ} (h : x = 1 ∨ x = -1) : x ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> norm_num

/-- **The extension step modulo 32.** -/
lemma skew_step {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 3) s) (h : IsSkew (c + 1) s) :
    (32 : ℤ) ∣ energy (2 * c + 3) s - energy (2 * c + 1) (fun i => s (i + 1)) -
      (4 * c + 1 + 4 * s 0 * (2 * c + 1) * sumOdd (2 * c + 1) (fun i => s (i + 1)) +
        2 * ((∑ i ∈ range (2 * c + 1), s (i + 1)) ^ 2 - (2 * c + 1)) - 4 * c * (2 * c + 1)) := by
  set t : ℕ → ℤ := fun i => s (i + 1) with ht
  set a := s 0 with ha
  have hts : IsSign (2 * c + 1) t := fun i hi => hs (i + 1) (by omega)
  have htk : IsSkew c t := by
    intro j hj
    have := h j (by omega)
    simp only [ht]
    rw [show c + j + 1 = c + 1 + j by omega, this, show c + 1 - j = c - j + 1 by omega]
  have ha1 : a ^ 2 = 1 := sq_one_of_sign (hs 0 (by omega))
  have hb : s (2 * c + 2) = (-1) ^ (c + 1) * a := by
    have := h (c + 1) le_rfl
    rwa [show c + 1 + (c + 1) = 2 * c + 2 by omega, Nat.sub_self] at this
  -- each lag k + 1 ≤ 2c + 1
  have hlag : ∀ k < 2 * c + 1, corr (2 * c + 3) s (k + 1) =
      corr (2 * c + 1) t (k + 1) + (1 + (-1) ^ (k + 1)) * a * t k := by
    intro k hk
    rw [show 2 * c + 3 = (2 * c + 1) + 2 by omega, corr_ext s (by omega : k + 1 ≤ 2 * c + 1)]
    have hr := skew_reflect htk (by omega : k ≤ 2 * c)
    simp only [ht] at hr
    rw [show 2 * c + 1 + 1 - (k + 1) = 2 * c - k + 1 by omega, hr, show 2 * c + 1 + 1 = 2 * c + 2 by omega, hb]
    have : ((-1 : ℤ) ^ (c + k)) * (-1) ^ (c + 1) = (-1) ^ (k + 1) := by
      rw [← pow_add, show c + k + (c + 1) = 2 * c + (k + 1) by omega, pow_add, pow_mul]; simp
    simp only [ht, ha]
    linear_combination (s 0 * s (k + 1)) * this
  have hsq : ∀ k < 2 * c + 1, corr (2 * c + 3) s (k + 1) ^ 2 =
      corr (2 * c + 1) t (k + 1) ^ 2 + (1 + (-1) ^ (k + 1)) * (2 * a * t k * corr (2 * c + 1) t (k + 1) + 2) := by
    intro k hk
    rw [hlag k hk]
    have ht1 : t k ^ 2 = 1 := sq_one_of_sign (hts k hk)
    have hσ : ((-1 : ℤ) ^ (k + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination ((1 + (-1) ^ (k + 1)) ^ 2 * t k ^ 2) * ha1 + ((1 + (-1) ^ (k + 1)) ^ 2) * ht1 + hσ
  set N : ℤ := 2 * (c : ℤ) + 1 with hN
  set C : ℕ → ℤ := fun k => corr (2 * c + 1) t (k + 1) with hC
  set σ : ℕ → ℤ := fun k => 1 + (-1) ^ (k + 1) with hσ
  -- the energy of the extension
  have hE : energy (2 * c + 3) s = energy (2 * c + 1) t +
      ∑ k ∈ range (2 * c + 1), σ k * (2 * a * t k * C k + 2) + 1 := by
    unfold energy
    rw [show 2 * c + 3 - 1 = 2 * c + 1 + 1 by omega, sum_range_succ,
      show 2 * c + 1 + 1 = (2 * c + 1) + 1 by rfl, show 2 * c + 3 = (2 * c + 1) + 2 by omega, corr_last,
      sum_congr rfl fun k hk => hsq k (mem_range.mp hk), sum_add_distrib,
      show 2 * c + 1 - 1 = 2 * c by omega]
    rw [show 2 * c + 1 + 1 = 2 * c + 2 by omega, hb]
    rw [sum_range_succ (fun k => corr (2 * c + 1) t (k + 1) ^ 2), corr_len, show 2 * c + 1 = 2 * c + 1 by rfl]
    have hp : ((-1 : ℤ) ^ (c + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have : (a * ((-1) ^ (c + 1) * a)) ^ 2 = 1 := by
      linear_combination (a ^ 2 * ((-1 : ℤ) ^ (c + 1)) ^ 2 + ((-1 : ℤ) ^ (c + 1)) ^ 2) * ha1 + hp
    rw [this]; simp only [hσ, hC]; ring
  -- per lag, modulo 32
  have hterm : ∀ k ∈ range (2 * c + 1), (32 : ℤ) ∣ σ k * (2 * a * t k * C k) -
      (σ k * (2 * a * N * t k) + 2 * (σ k * C k - σ k * N)) := by
    intro k hk
    rw [mem_range] at hk
    rcases Nat.even_or_odd (k + 1) with he | ho
    · have h4 := corr_even_mod_four hts htk he (by obtain ⟨r, hr⟩ := he; omega)
      have hσ2 : σ k = 2 := by simp only [hσ, he.neg_one_pow]; norm_num
      obtain ⟨q, hq⟩ : ∃ q, C k - N = 4 * q := ⟨(C k - N) / 4, by simp only [hC, hN]; omega⟩
      rw [hσ2]
      have hat : a * t k = 1 ∨ a * t k = -1 := by
        rcases hts k hk with h1 | h1 <;> rcases hs 0 (by omega) with h0 | h0 <;> simp [ha, h0, h1]
      rcases hat with hat | hat
      · exact ⟨0, by linear_combination (4 * (C k - N)) * hat⟩
      · exact ⟨-q, by linear_combination (4 * (C k - N)) * hat + (-8 : ℤ) * hq⟩
    · have hσ0 : σ k = 0 := by simp only [hσ, ho.neg_one_pow]; norm_num
      rw [hσ0]; simp
  have hσs : ∀ n, ∑ k ∈ range (2 * n + 1), σ k = 2 * n := by
    intro n
    induction n with
    | zero => simp [hσ]
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih]
      have h1 : (-1 : ℤ) ^ (2 * n + 1 + 1) = 1 := by rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]; simp
      have h2 : (-1 : ℤ) ^ (2 * n + 1 + 1 + 1) = -1 := by rw [pow_succ, h1]; simp
      simp only [hσ, h1, h2]; push_cast; ring
  have hσt : ∑ k ∈ range (2 * c + 1), σ k * t k = 2 * sumOdd (2 * c + 1) t := by
    unfold sumOdd; rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases Nat.even_or_odd k with he | ho
    · have : ¬ k % 2 = 1 := by obtain ⟨r, hr⟩ := he; omega
      simp only [hσ, this, ite_false, pow_succ, he.neg_one_pow]; ring
    · have : k % 2 = 1 := by obtain ⟨r, hr⟩ := ho; omega
      simp only [hσ, this, ite_true, pow_succ, ho.neg_one_pow]; ring
  have hσC : ∑ k ∈ range (2 * c + 1), σ k * C k = 2 * ∑ k ∈ range (2 * c), C k := by
    have hC0 : C (2 * c) = 0 := corr_len t _
    rw [sum_range_succ (fun k => σ k * C k), hC0, mul_zero, add_zero, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases Nat.even_or_odd (k + 1) with he | ho
    · simp only [hσ, he.neg_one_pow]; ring
    · have : C k = 0 := corr_odd_eq_zero htk ho
      rw [this]; ring
  have hsq_sum := sq_sum_eq (2 * c + 1) t
  rw [show 2 * c + 1 - 1 = 2 * c by omega] at hsq_sum
  have ht2 : ∑ i ∈ range (2 * c + 1), t i ^ 2 = 2 * c + 1 := by
    rw [sum_congr rfl fun i hi => sq_one_of_sign (hts i (mem_range.mp hi))]; simp
  rw [ht2] at hsq_sum
  obtain ⟨m, hm⟩ := dvd_sum hterm
  have e : ∀ k ∈ range (2 * c + 1), σ k * (2 * a * N * t k) + 2 * (σ k * C k - σ k * N) =
      (2 * a * N) * (σ k * t k) + 2 * (σ k * C k) - (2 * N) * σ k := fun k _ => by ring
  rw [sum_sub_distrib, sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, hσt, hσC, hσs] at hm
  have e2 : ∑ k ∈ range (2 * c + 1), σ k * (2 * a * t k * C k + 2) =
      ∑ k ∈ range (2 * c + 1), σ k * (2 * a * t k * C k) + 2 * ∑ k ∈ range (2 * c + 1), σ k := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [hE, e2, hσs]
  refine ⟨m, ?_⟩
  simp only [hC] at hsq_sum hm
  linear_combination hm - 2 * hsq_sum

/-- The residue of the energy modulo 32: `3S² + 5c - 3` for `c` even, `S² + c - 1` for `c` odd. -/
def skewRes (c : ℕ) (S : ℤ) : ℤ := if c % 2 = 0 then 3 * S ^ 2 + 5 * c - 3 else S ^ 2 + c - 1

lemma odd_sq_eight {S : ℤ} (hS : S % 2 = 1) : ∃ w, S ^ 2 = 8 * w + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, S = 2 * m + 1 := ⟨S / 2, by omega⟩
  rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨2 * r ^ 2 + r, by ring⟩
  · exact ⟨2 * r ^ 2 + 3 * r + 1, by ring⟩

lemma sum_odd_of_sign {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) :
    (∑ i ∈ range N, s i) % 2 = (N : ℤ) % 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have := ih (fun i hi => hs i (by omega))
    rcases hs N (by omega) with h | h <;> rw [h] <;> push_cast <;> omega

/-- **Skew-symmetric sequences modulo 32.** A skew-symmetric sign sequence of length `2c + 1` with sum `S` has
`E ≡ 3S² + 5c - 3 (mod 32)` for `c` even and `E ≡ S² + c - 1 (mod 32)` for `c` odd. -/
theorem energy_mod_thirtytwo_skew (c : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    (32 : ℤ) ∣ energy (2 * c + 1) s - skewRes c (∑ i ∈ range (2 * c + 1), s i) := by
  induction c generalizing s with
  | zero =>
    have h1 := sq_one_of_sign (hs 0 (by omega))
    unfold energy skewRes; simp only [show 2 * 0 + 1 = 1 by rfl, Nat.zero_mod, ite_true, sum_range_one]
    simp only [Nat.sub_self, range_zero, sum_empty]
    exact ⟨0, by push_cast; linear_combination (-3 : ℤ) * h1⟩
  | succ c ih =>
    rw [show 2 * (c + 1) + 1 = 2 * c + 3 by omega] at hs ⊢
    set t : ℕ → ℤ := fun i => s (i + 1) with ht
    have hts : IsSign (2 * c + 1) t := fun i hi => hs (i + 1) (by omega)
    have htk : IsSkew c t := by
      intro j hj
      have := h j (by omega)
      simp only [ht]
      rw [show c + j + 1 = c + 1 + j by omega, this, show c + 1 - j = c - j + 1 by omega]
    obtain ⟨k1, hk1⟩ := ih hts htk
    obtain ⟨k2, hk2⟩ := skew_step hs h
    have hb : s (2 * c + 2) = (-1) ^ (c + 1) * s 0 := by
      have := h (c + 1) le_rfl
      rwa [show c + 1 + (c + 1) = 2 * c + 2 by omega, Nat.sub_self] at this
    have hsum : ∑ i ∈ range (2 * c + 3), s i = s 0 + (∑ i ∈ range (2 * c + 1), t i) + s (2 * c + 2) := by
      rw [show 2 * c + 3 = 2 * c + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ']
      simp only [ht]; ring_nf
    set S := ∑ i ∈ range (2 * c + 1), t i with hS
    have hSodd : S % 2 = 1 := by have := sum_odd_of_sign hts; push_cast at this; omega
    obtain ⟨w, hw⟩ := odd_sq_eight hSodd
    have ha := hs 0 (by omega)
    rw [hsum, hb]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · -- c even: S₁ = 0, b = -a
      have h1 := sumOdd_skew htk hc
      obtain ⟨d, rfl⟩ : ∃ d, c = 2 * d := ⟨c / 2, by omega⟩
      have hp : (-1 : ℤ) ^ (2 * d + 1) = -1 := by rw [pow_succ, pow_mul]; simp
      rw [h1] at hk2
      simp only [skewRes, show (2 * d + 1) % 2 = 1 by omega, show ¬ (2 * d + 1) % 2 = 0 by omega,
        show (2 * d) % 2 = 0 by omega, ite_true, ite_false] at hk1 ⊢
      rw [hp]
      refine ⟨k2 + k1 + w - d ^ 2, ?_⟩
      push_cast at hk1 hk2 ⊢
      linear_combination hk2 + hk1 + (4 : ℤ) * hw
    · -- c odd: S₀ = 0 so S₁ = S, b = a
      have h0 := sumEven_skew htk hc
      have h1 : sumOdd (2 * c + 1) t = S := by rw [hS, sum_eq_even_add_odd, h0, zero_add]
      obtain ⟨d, rfl⟩ : ∃ d, c = 2 * d + 1 := ⟨c / 2, by omega⟩
      have hp : (-1 : ℤ) ^ (2 * d + 1 + 1) = 1 := by rw [show 2 * d + 1 + 1 = 2 * (d + 1) by omega, pow_mul]; simp
      rw [h1] at hk2
      simp only [skewRes, show (2 * d + 1 + 1) % 2 = 0 by omega, show ¬ (2 * d + 1) % 2 = 0 by omega,
        ite_true, ite_false] at hk1 ⊢
      rw [hp]
      obtain ⟨m, hm⟩ : ∃ m, S = 2 * m + 1 := ⟨S / 2, by omega⟩
      rcases ha with ha | ha <;> rw [ha] at hk2 ⊢
      · refine ⟨k2 + k1 + m * d - d ^ 2 - d - 1, ?_⟩
        push_cast at hk1 hk2 ⊢
        linear_combination hk2 + hk1 + (16 * (d : ℤ)) * hm
      · refine ⟨k2 + k1 - m * d - d ^ 2 - 2 * d - 1, ?_⟩
        push_cast at hk1 hk2 ⊢
        linear_combination hk2 + hk1 + (-16 * (d : ℤ)) * hm

lemma sq_mod32 (S : ℤ) : S ^ 2 % 32 = (S % 16) ^ 2 % 32 := by
  have e : S ^ 2 = (S % 16) ^ 2 + 32 * (8 * (S / 16) ^ 2 + (S / 16) * (S % 16)) := by
    have := Int.emod_add_mul_ediv S 16
    nth_rewrite 1 [← this]; ring
  rw [e, Int.add_mul_emod_self_left]

/-- **The cut at `N = 121` by the sum modulo 16**, against the record `844`. -/
theorem skew121_cut32 {s : ℕ → ℤ} (hs : IsSign 121 s) (h : IsSkew 60 s) (hE : energy 121 s < 844) :
    ((∑ i ∈ range 121, s i) % 16 = 1 ∨ (∑ i ∈ range 121, s i) % 16 = 15 → energy 121 s ≤ 812) ∧
    ((∑ i ∈ range 121, s i) % 16 = 3 ∨ (∑ i ∈ range 121, s i) % 16 = 13 → energy 121 s ≤ 836) ∧
    ((∑ i ∈ range 121, s i) % 16 = 5 ∨ (∑ i ∈ range 121, s i) % 16 = 11 → energy 121 s ≤ 820) ∧
    ((∑ i ∈ range 121, s i) % 16 = 7 ∨ (∑ i ∈ range 121, s i) % 16 = 9 → energy 121 s ≤ 828) := by
  obtain ⟨k, hk⟩ := energy_mod_thirtytwo_skew 60 hs h
  have hq := sq_mod32 (∑ i ∈ range 121, s i)
  simp only [skewRes, show 60 % 2 = 0 by norm_num, ite_true] at hk
  norm_num at hk
  generalize (∑ i ∈ range 121, s i) = S at hk hq ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hS <;> rcases hS with hS | hS <;> rw [hS] at hq <;> norm_num at hq <;> omega

/-- **The cut at `N = 125` by the sum modulo 16**, against the record `846`. -/
theorem skew125_cut32 {s : ℕ → ℤ} (hs : IsSign 125 s) (h : IsSkew 62 s) (hE : energy 125 s < 846) :
    ((∑ i ∈ range 125, s i) % 16 = 1 ∨ (∑ i ∈ range 125, s i) % 16 = 15 → energy 125 s ≤ 822) ∧
    ((∑ i ∈ range 125, s i) % 16 = 3 ∨ (∑ i ∈ range 125, s i) % 16 = 13 → energy 125 s ≤ 814) ∧
    ((∑ i ∈ range 125, s i) % 16 = 5 ∨ (∑ i ∈ range 125, s i) % 16 = 11 → energy 125 s ≤ 830) ∧
    ((∑ i ∈ range 125, s i) % 16 = 7 ∨ (∑ i ∈ range 125, s i) % 16 = 9 → energy 125 s ≤ 838) := by
  obtain ⟨k, hk⟩ := energy_mod_thirtytwo_skew 62 hs h
  have hq := sq_mod32 (∑ i ∈ range 125, s i)
  simp only [skewRes, show 62 % 2 = 0 by norm_num, ite_true] at hk
  norm_num at hk
  generalize (∑ i ∈ range 125, s i) = S at hk hq ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hS <;> rcases hS with hS | hS <;> rw [hS] at hq <;> norm_num at hq <;> omega

end Labs.Gen
