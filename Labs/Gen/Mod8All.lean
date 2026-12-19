module

public import Labs.Gen.Floor

/-
The energy modulo 8 for every length. For a lag of odd length `C_k^2 = 1 (mod 8)`, and for one of even length
`C_k^2 = 2 C_k (mod 8)`, so `E = floor(N/2) + 2 T (mod 8)` with `T` the sum of the even-length lags. The
identity `(∑ s_i)^2 = N + 2 ∑_k C_k`, applied to `s` and to its alternation `(-1)^i s_i` (whose lags are
`(-1)^k C_k`), gives `T` from the sums `S₀` and `S₁` of `s` over the even and the odd positions:

* `N` even: `E = N/2 - N + S₀^2 + S₁^2 (mod 8)` (`energy_mod_eight_even`);
* `N` odd: `E = (N - 1)/2 + 2 S₀ S₁ (mod 8)` (`energy_mod_eight_odd`).

For `N = 2 (mod 4)` both `S₀` and `S₁` are odd and this is `energy_mod_eight`. Otherwise the class of `E` modulo 8
is fixed by `S₀ mod 4` (and `S₁ mod 4`): the residue `floor(N/2) mod 4` splits into two classes `4` apart, told
apart by a linear function of the signs.
-/

@[expose] public section

open Finset

namespace Labs.Gen

variable {N : ℕ} {s : ℕ → ℤ}

/-- Sum of `s` over the even positions below `N`. -/
def sumEven (N : ℕ) (s : ℕ → ℤ) : ℤ := ∑ i ∈ range N, if i % 2 = 0 then s i else 0

/-- Sum of `s` over the odd positions below `N`. -/
def sumOdd (N : ℕ) (s : ℕ → ℤ) : ℤ := ∑ i ∈ range N, if i % 2 = 1 then s i else 0

lemma corr_succ_len (s : ℕ → ℤ) {k : ℕ} (hk : k < N) :
    corr (N + 1) s (k + 1) = corr N s (k + 1) + s (N - (k + 1)) * s N := by
  unfold corr
  rw [show N + 1 - (k + 1) = N - (k + 1) + 1 by omega, sum_range_succ,
    show N - (k + 1) + (k + 1) = N by omega]

/-- `(∑ s_i)^2 = ∑ s_i^2 + 2 ∑_{k ≥ 1} C_k`, for any integer sequence. -/
theorem sq_sum_eq (N : ℕ) (s : ℕ → ℤ) :
    (∑ i ∈ range N, s i) ^ 2 = ∑ i ∈ range N, s i ^ 2 + 2 * ∑ k ∈ range (N - 1), corr N s (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hsplit : ∑ k ∈ range (N + 1 - 1), corr (N + 1) s (k + 1) =
        ∑ k ∈ range (N - 1), corr N s (k + 1) + s N * ∑ i ∈ range N, s i := by
      rw [show N + 1 - 1 = N by omega]
      rw [sum_congr rfl fun k hk => corr_succ_len s (mem_range.mp hk), sum_add_distrib]
      congr 1
      · rw [show N = N - 1 + 1 by omega, sum_range_succ]
        have : corr (N - 1 + 1) s (N - 1 + 1) = 0 := by unfold corr; simp
        rw [this, add_zero]
        rfl
      · rw [mul_sum, ← sum_range_reflect]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [show N - (N - 1 - j + 1) = j by omega]; ring
    rw [hsplit, sum_range_succ, sum_range_succ, add_sq, ih]
    ring

lemma corr_alt (N : ℕ) (s : ℕ → ℤ) (k : ℕ) :
    corr N (fun i => (-1) ^ i * s i) k = (-1) ^ k * corr N s k := by
  unfold corr
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : ((-1 : ℤ) ^ i * (-1) ^ (i + k)) = (-1) ^ k := by
    rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1) ^ i * s i * ((-1) ^ (i + k) * s (i + k))
      = ((-1 : ℤ) ^ i * (-1) ^ (i + k)) * (s i * s (i + k)) := by ring
    _ = _ := by rw [this]

lemma sum_eq_even_add_odd (N : ℕ) (s : ℕ → ℤ) : ∑ i ∈ range N, s i = sumEven N s + sumOdd N s := by
  unfold sumEven sumOdd
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

lemma sum_alt_eq (N : ℕ) (s : ℕ → ℤ) :
    ∑ i ∈ range N, (-1) ^ i * s i = sumEven N s - sumOdd N s := by
  unfold sumEven sumOdd
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [(Nat.even_iff.mpr h).neg_one_pow]; simp [h]
  · rw [(Nat.odd_iff.mpr h).neg_one_pow]; simp [h]

lemma sum_sq_sign (hs : IsSign N s) : ∑ i ∈ range N, s i ^ 2 = N := by
  rw [sum_congr rfl fun i hi => (show s i ^ 2 = 1 by
    rcases hs i (mem_range.mp hi) with h | h <;> rw [h] <;> norm_num)]
  simp

lemma sum_sq_alt (hs : IsSign N s) : ∑ i ∈ range N, ((-1 : ℤ) ^ i * s i) ^ 2 = (N : ℤ) := by
  have h1 : ∀ i : ℕ, ((-1 : ℤ) ^ i * s i) ^ 2 = s i ^ 2 := by
    intro i
    have : ((-1 : ℤ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, this, one_mul]
  simp only [h1]
  exact sum_sq_sign hs

/-- Per lag: `16 ∣ 2 C^2 - 2 (m mod 2) - 2 C (1 + (-1)^m)` when `C = m (mod 2)`. -/
lemma term16 (C : ℤ) (m : ℕ) (h : C % 2 = (m : ℤ) % 2) :
    (16 : ℤ) ∣ 2 * C ^ 2 - 2 * ((m : ℤ) % 2) - 2 * C * (1 + (-1) ^ m) := by
  rw [Int.dvd_iff_emod_eq_zero]
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_one_pow]
    have hm : (m : ℤ) % 2 = 0 := by
      obtain ⟨r, rfl⟩ := he; push_cast; omega
    rw [hm]
    have hc : C % 16 = 0 ∨ C % 16 = 2 ∨ C % 16 = 4 ∨ C % 16 = 6 ∨ C % 16 = 8 ∨ C % 16 = 10 ∨
        C % 16 = 12 ∨ C % 16 = 14 := by omega
    rcases hc with hc | hc | hc | hc | hc | hc | hc | hc <;>
      simp [pow_two, Int.sub_emod, Int.mul_emod, hc]
  · rw [ho.neg_one_pow]
    have hm : (m : ℤ) % 2 = 1 := by
      obtain ⟨r, rfl⟩ := ho; push_cast; omega
    rw [hm]
    have hc : C % 16 = 1 ∨ C % 16 = 3 ∨ C % 16 = 5 ∨ C % 16 = 7 ∨ C % 16 = 9 ∨ C % 16 = 11 ∨
        C % 16 = 13 ∨ C % 16 = 15 := by omega
    rcases hc with hc | hc | hc | hc | hc | hc | hc | hc <;>
      simp [pow_two, Int.sub_emod, Int.mul_emod, hc]

lemma count_odd_lags (N : ℕ) :
    ∑ k ∈ range (N - 1), ((N - (k + 1) : ℕ) : ℤ) % 2 = ((N / 2 : ℕ) : ℤ) := by
  have hr : ∑ k ∈ range (N - 1), ((N - (k + 1) : ℕ) : ℤ) % 2 =
      ∑ j ∈ range (N - 1), (((j + 1 : ℕ) : ℤ) % 2) := by
    rw [← sum_range_reflect]; apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    congr 2; omega
  rw [hr, sum_odd_count]
  congr 1
  omega

/-- The master congruence: `2E = 2 floor(N/2) + (S^2 - N) + (-1)^N (S'^2 - N) (mod 16)`, with `S` the sum of `s` and
`S'` the sum of its alternation. -/
theorem energy_mod_sixteen_two (hs : IsSign N s) :
    (16 : ℤ) ∣ 2 * energy N s - 2 * ((N / 2 : ℕ) : ℤ) -
      (((sumEven N s + sumOdd N s) ^ 2 - N) + (-1) ^ N * ((sumEven N s - sumOdd N s) ^ 2 - N)) := by
  have hterm : ∀ k ∈ range (N - 1), (16 : ℤ) ∣ 2 * corr N s (k + 1) ^ 2 -
      2 * (((N - (k + 1) : ℕ) : ℤ) % 2) -
      2 * corr N s (k + 1) * (1 + (-1) ^ (N - (k + 1))) := fun k hk =>
    term16 _ _ (corr_mod_two hs (by rw [mem_range] at hk; omega))
  have hsum := Finset.dvd_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, count_odd_lags] at hsum
  have hE : ∑ k ∈ range (N - 1), corr N s (k + 1) ^ 2 = energy N s := rfl
  rw [hE] at hsum
  -- the lag sums
  have hS := sq_sum_eq N s
  have hS' := sq_sum_eq N (fun i => (-1) ^ i * s i)
  rw [sum_sq_sign hs, sum_eq_even_add_odd] at hS
  rw [sum_sq_alt hs, sum_alt_eq] at hS'
  simp only [corr_alt] at hS'
  have hsplit : ∑ k ∈ range (N - 1), 2 * corr N s (k + 1) * (1 + (-1) ^ (N - (k + 1))) =
      2 * ∑ k ∈ range (N - 1), corr N s (k + 1) +
        (-1) ^ N * (2 * ∑ k ∈ range (N - 1), (-1) ^ (k + 1) * corr N s (k + 1)) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hpow : ((-1 : ℤ) ^ (N - (k + 1))) = (-1) ^ N * (-1) ^ (k + 1) := by
      have : ((-1 : ℤ) ^ (N - (k + 1))) * (-1) ^ (k + 1) = (-1) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc ((-1 : ℤ) ^ (N - (k + 1))) = ((-1 : ℤ) ^ (N - (k + 1))) * ((-1) ^ (k + 1) * (-1) ^ (k + 1)) := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
        _ = _ := by rw [← mul_assoc, this]
    rw [hpow]; ring
  rw [hsplit] at hsum
  have e1 : 2 * ∑ k ∈ range (N - 1), corr N s (k + 1) = (sumEven N s + sumOdd N s) ^ 2 - N := by
    linarith
  have e2 : 2 * ∑ k ∈ range (N - 1), (-1) ^ (k + 1) * corr N s (k + 1) =
      (sumEven N s - sumOdd N s) ^ 2 - N := by linarith
  rw [e1, e2] at hsum
  convert hsum using 1

/-- **The energy modulo 8, even length.** `E = N/2 - N + S₀^2 + S₁^2 (mod 8)`. -/
theorem energy_mod_eight_even (hs : IsSign N s) (hN : N % 2 = 0) :
    energy N s % 8 = (((N / 2 : ℕ) : ℤ) - N + sumEven N s ^ 2 + sumOdd N s ^ 2) % 8 := by
  have h := energy_mod_sixteen_two hs
  rw [(Nat.even_iff.mpr hN).neg_one_pow, one_mul] at h
  have e : ((sumEven N s + sumOdd N s) ^ 2 - N) + ((sumEven N s - sumOdd N s) ^ 2 - N) =
      2 * (sumEven N s ^ 2 + sumOdd N s ^ 2 - N) := by ring
  rw [e] at h
  generalize sumEven N s ^ 2 = a at h ⊢
  generalize sumOdd N s ^ 2 = b at h ⊢
  omega

/-- **The energy modulo 8, odd length.** `E = (N - 1)/2 + 2 S₀ S₁ (mod 8)`. -/
theorem energy_mod_eight_odd (hs : IsSign N s) (hN : N % 2 = 1) :
    energy N s % 8 = (((N / 2 : ℕ) : ℤ) + 2 * sumEven N s * sumOdd N s) % 8 := by
  have h := energy_mod_sixteen_two hs
  rw [(Nat.odd_iff.mpr hN).neg_one_pow] at h
  have e : ((sumEven N s + sumOdd N s) ^ 2 - N) + (-1) * ((sumEven N s - sumOdd N s) ^ 2 - N) =
      2 * (2 * sumEven N s * sumOdd N s) := by ring
  rw [e] at h
  generalize 2 * sumEven N s * sumOdd N s = a at h ⊢
  omega

/-- The largest integer below `best` congruent to `r` modulo 8. -/
def estarMod8 (r best : ℤ) : ℤ := (best - 1) - ((best - 1 - r) % 8)

/-- **The cut rule by class, odd length.** A ±1 sequence of odd length whose energy exceeds the largest value below
`best` in its own class `(N - 1)/2 + 2 S₀ S₁ (mod 8)` has energy at least `best`. -/
theorem le_of_estarMod8_lt_odd (hs : IsSign N s) (hN : N % 2 = 1) {best : ℤ}
    (h : estarMod8 (((N / 2 : ℕ) : ℤ) + 2 * sumEven N s * sumOdd N s) best < energy N s) :
    best ≤ energy N s := by
  have := energy_mod_eight_odd hs hN
  unfold estarMod8 at h
  generalize 2 * sumEven N s * sumOdd N s = a at h this
  omega

/-- **The cut rule by class, even length.** -/
theorem le_of_estarMod8_lt_even (hs : IsSign N s) (hN : N % 2 = 0) {best : ℤ}
    (h : estarMod8 (((N / 2 : ℕ) : ℤ) - N + sumEven N s ^ 2 + sumOdd N s ^ 2) best < energy N s) :
    best ≤ energy N s := by
  have := energy_mod_eight_even hs hN
  unfold estarMod8 at h
  generalize sumEven N s ^ 2 = a at h this
  generalize sumOdd N s ^ 2 = b at h this
  omega

lemma sign_odd (hs : IsSign N s) {i : ℕ} (hi : i < N) : s i % 2 = 1 := by
  rcases hs i hi with h | h <;> rw [h] <;> norm_num

/-- `S₁` is a sum of `floor(N/2)` signs. -/
lemma sumOdd_mod_two (hs : IsSign N s) : sumOdd N s % 2 = ((N / 2 : ℕ) : ℤ) % 2 := by
  induction N with
  | zero => simp [sumOdd]
  | succ N ih =>
    have hs' : IsSign N s := fun i hi => hs i (by omega)
    have h1 := ih hs'
    have hN := sign_odd hs (i := N) (by omega)
    unfold sumOdd at h1 ⊢
    rw [sum_range_succ]
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · simp only [h, show (0 : ℕ) ≠ 1 by norm_num, ite_false, add_zero]
      rw [h1, show (N + 1) / 2 = N / 2 by omega]
    · simp only [h, ite_true]
      rw [show (N + 1) / 2 = N / 2 + 1 by omega]
      push_cast
      omega

/-- At `N = 67`, `best = 241`: the class of `E` modulo 8 is `1` or `5` as `S₀ = 0` or `2 (mod 4)`, so a completion
needs `E ≤ 233` or `E ≤ 237` to beat the record (against `estar4 67 241 = 237` for both). -/
theorem class67 (hs : IsSign 67 s) :
    (sumEven 67 s % 4 = 0 → energy 67 s % 8 = 1) ∧ (sumEven 67 s % 4 = 2 → energy 67 s % 8 = 5) := by
  have h := energy_mod_eight_odd hs (by norm_num)
  have hodd := sumOdd_mod_two hs
  norm_num at h hodd
  obtain ⟨v, hv⟩ : ∃ v, sumOdd 67 s = 2 * v + 1 := ⟨sumOdd 67 s / 2, by omega⟩
  constructor
  · intro h0
    obtain ⟨u, hu⟩ : ∃ u, sumEven 67 s = 4 * u := ⟨sumEven 67 s / 4, by omega⟩
    rw [hu, hv, show 2 * (4 * u) * (2 * v + 1) = 8 * (u * (2 * v + 1)) by ring] at h
    generalize u * (2 * v + 1) = w at h
    omega
  · intro h0
    obtain ⟨u, hu⟩ : ∃ u, sumEven 67 s = 4 * u + 2 := ⟨sumEven 67 s / 4, by omega⟩
    rw [hu, hv, show 2 * (4 * u + 2) * (2 * v + 1) = 4 + 8 * (2 * u * v + u + v) by ring] at h
    generalize 2 * u * v + u + v = w at h
    omega

theorem estarMod8_67 : estarMod8 1 241 = 233 ∧ estarMod8 5 241 = 237 := by decide

end Labs.Gen
