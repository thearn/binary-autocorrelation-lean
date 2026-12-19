module

public import Labs.Golay

/-!
# The energy of a Golay concatenation and the Rudin–Shapiro merit factor

For a Golay pair `(a, b)` of length `L`, the concatenations `a | b` and `a | -b` are a Golay pair of
length `2L`, and `E(a | b) = L² - 2 E(a)`. With `S = A + X^L B` the polynomial of `a | b`,
`S S̄ = A B̄ + X^L (A Ā + B B̄) + X^{2L} B Ā`, the middle term is `2L X^{2L-1}`, and the sum of the squared
coefficients of `A B̄` equals `∑ C_a(k) C_b(k)` over all lags, since `(A B̄)(B Ā) = (A Ā)(B B̄)`. For the
Rudin–Shapiro sequences of length `2^m` this gives `6 E = 4^m - (-2)^m`, so the merit factor
`N² / (2E) = 3 · 4^m / (4^m - (-2)^m)` tends to 3 (Littlewood).
-/

@[expose] public section

open Polynomial Finset

namespace Labs.Golay

lemma corr_eq_zero_of_le {N k : ℕ} (s : ℕ → ℤ) (h : N ≤ k) : corr N s k = 0 := by
  unfold corr; rw [show N - k = 0 by omega]; simp

/-- The distance from `m` to the centre `c`. -/
def dist (m c : ℕ) : ℕ := if c ≤ m then m - c else c - m

lemma coeff_pol_mul_rpol (L : ℕ) (a b : ℕ → ℤ) (m : ℕ) :
    (pol ℤ L a * rpol ℤ L b).coeff m =
      ∑ i ∈ range L, ∑ j ∈ range L, if i + (L - 1 - j) = m then a i * b j else 0 := by
  rw [pol, rpol, sum_mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [finsetSum_coeff]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Int.cast_id]
  rw [show C (a i) * X ^ i * (C (b j) * X ^ (L - 1 - j)) =
      C (a i * b j) * X ^ (i + (L - 1 - j)) by rw [C_mul, pow_add]; ring, coeff_C_mul_X_pow]
  by_cases h : i + (L - 1 - j) = m
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

/-- The coefficients of `A B̄` and `B Ā` are mirror images about `L - 1`. -/
lemma coeff_swap (L : ℕ) (a b : ℕ → ℤ) {m : ℕ} (hm : m ≤ 2 * L - 2) :
    (pol ℤ L b * rpol ℤ L a).coeff (2 * L - 2 - m) = (pol ℤ L a * rpol ℤ L b).coeff m := by
  rw [coeff_pol_mul_rpol, coeff_pol_mul_rpol, sum_comm]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hi hj
  by_cases h : i + (L - 1 - j) = m
  · rw [if_pos h, if_pos (by omega), mul_comm]
  · rw [if_neg h, if_neg (by omega)]

lemma coeff_self (L : ℕ) (s : ℕ → ℤ) (m : ℕ) :
    (pol ℤ L s * rpol ℤ L s).coeff m = corr L s (dist m (L - 1)) := by
  rw [pol_mul_rpol, coeff_add, finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Int.cast_id]
  unfold dist
  have h1 : ∀ m, (∑ k ∈ range L, if m = L - 1 + k then corr L s k else 0) =
      if L - 1 ≤ m then corr L s (m - (L - 1)) else 0 := by
    intro m
    by_cases hm : L - 1 ≤ m
    · rw [if_pos hm]
      by_cases hl : m - (L - 1) < L
      · rw [sum_eq_single (m - (L - 1))]
        · rw [if_pos (by omega)]
        · intro b _ hb; rw [if_neg (by omega)]
        · intro h; exact absurd (mem_range.mpr hl) h
      · rw [corr_eq_zero_of_le s (by omega)]
        exact sum_eq_zero fun k hk ↦ by rw [mem_range] at hk; rw [if_neg (by omega)]
    · rw [if_neg hm]
      exact sum_eq_zero fun k hk ↦ by rw [if_neg (by omega)]
  have h2 : ∀ m, (∑ k ∈ range (L - 1), if m = L - 2 - k then corr L s (k + 1) else 0) =
      if L - 1 ≤ m then 0 else corr L s (L - 1 - m) := by
    intro m
    by_cases hm : L - 1 ≤ m
    · rw [if_pos hm]
      exact sum_eq_zero fun k hk ↦ by rw [mem_range] at hk; rw [if_neg (by omega)]
    · rw [if_neg hm, sum_eq_single (L - 2 - m)]
      · rw [if_pos (by omega), show L - 2 - m + 1 = L - 1 - m by omega]
      · intro b hb hne; rw [mem_range] at hb; rw [if_neg (by omega)]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
  rw [h1, h2]
  split_ifs <;> simp

/-- Summing a function of the distance to the centre over `[0, 2N - 1)`. -/
lemma sum_dist {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 1 ≤ N) (f : ℕ → M) :
    ∑ m ∈ range (2 * N - 1), f (dist m (N - 1)) = f 0 + 2 • ∑ k ∈ range (N - 1), f (k + 1) := by
  rw [show 2 * N - 1 = (N - 1) + (1 + (N - 1)) by omega, sum_range_add, sum_range_add, sum_range_one,
    two_nsmul]
  have h1 : ∑ m ∈ range (N - 1), f (dist m (N - 1)) = ∑ k ∈ range (N - 1), f (k + 1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk; unfold dist; rw [if_neg (by omega)]; congr 1; omega
  have h2 : ∑ k ∈ range (N - 1), f (dist (N - 1 + (1 + k)) (N - 1)) = ∑ k ∈ range (N - 1), f (k + 1) :=
    sum_congr rfl fun k _ ↦ by unfold dist; rw [if_pos (by omega)]; congr 1; omega
  have h0 : dist (N - 1 + 0) (N - 1) = 0 := by unfold dist; simp
  rw [h1, h0, h2]; abel

/-- `C_{a|b}` from `C_a`, `C_b` and the cross terms: the polynomial of the concatenation. -/
def cat (L : ℕ) (a b : ℕ → ℤ) : ℕ → ℤ := fun i ↦ if i < L then a i else b (i - L)

lemma pol_cat (L : ℕ) (a b : ℕ → ℤ) : pol ℤ (2 * L) (cat L a b) = pol ℤ L a + X ^ L * pol ℤ L b := by
  rw [pol, two_mul, sum_range_add, pol, pol, mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi ↦ by rw [cat, if_pos (mem_range.mp hi)]
  · exact sum_congr rfl fun i _ ↦ by
      rw [cat, if_neg (by omega), show L + i - L = i by omega, pow_add]; ring

lemma rpol_cat (L : ℕ) (a b : ℕ → ℤ) :
    rpol ℤ (2 * L) (cat L a b) = rpol ℤ L b + X ^ L * rpol ℤ L a := by
  rw [rpol, two_mul, sum_range_add, rpol, rpol, mul_sum, add_comm]
  congr 1
  · exact sum_congr rfl fun i _ ↦ by
      rw [cat, if_neg (by omega), show L + i - L = i by omega, show L + L - 1 - (L + i) = L - 1 - i by omega]
  · exact sum_congr rfl fun i hi ↦ by
      rw [mem_range] at hi
      rw [cat, if_pos hi, show L + L - 1 - i = L + (L - 1 - i) by omega, pow_add]; ring

/-- A Golay pair: `A Ā + B B̄ = 2L X^{L-1}`. -/
lemma golay_poly {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) :
    pol ℤ L a * rpol ℤ L a + pol ℤ L b * rpol ℤ L b = C (2 * (L : ℤ)) * X ^ (L - 1) := by
  ext m
  rw [coeff_add, coeff_self, coeff_self, coeff_C_mul_X_pow]
  by_cases hm : m = L - 1
  · rw [if_pos hm, hm]; unfold dist; simp only [le_refl, if_true, Nat.sub_self]
    rw [corr_zero_sign ha, corr_zero_sign hb]; ring
  · rw [if_neg hm]
    have hd : 1 ≤ dist m (L - 1) := by unfold dist; split_ifs <;> omega
    by_cases hl : dist m (L - 1) < L
    · exact hg _ hd hl
    · rw [corr_eq_zero_of_le a (by omega), corr_eq_zero_of_le b (by omega), add_zero]

lemma natDegree_cross_le (L : ℕ) (a b : ℕ → ℤ) {m : ℕ} (hm : 2 * L - 2 < m) :
    (pol ℤ L a * rpol ℤ L b).coeff m = 0 := by
  rw [coeff_pol_mul_rpol]
  exact sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ by
    rw [mem_range] at hi hj; rw [if_neg (by omega)]

/-- **The cross energy.** For a Golay pair, `∑_m (A B̄)_m² = L² - 2 E(a)`. -/
lemma cross_energy {L : ℕ} (hL : 1 ≤ L) {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) :
    ∑ m ∈ range (2 * L - 1), (pol ℤ L a * rpol ℤ L b).coeff m ^ 2 = L ^ 2 - 2 * energy L a := by
  set D := 2 * L - 2
  have hc1 : ((pol ℤ L a * rpol ℤ L b) * (pol ℤ L b * rpol ℤ L a)).coeff D =
      ∑ m ∈ range (2 * L - 1), (pol ℤ L a * rpol ℤ L b).coeff m ^ 2 := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show D.succ = 2 * L - 1 by omega]
    exact sum_congr rfl fun m hm ↦ by
      rw [mem_range] at hm; rw [coeff_swap L a b (by omega)]; ring
  have hc2 : ((pol ℤ L a * rpol ℤ L a) * (pol ℤ L b * rpol ℤ L b)).coeff D =
      ∑ m ∈ range (2 * L - 1), corr L a (dist m (L - 1)) * corr L b (dist m (L - 1)) := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show D.succ = 2 * L - 1 by omega]
    exact sum_congr rfl fun m hm ↦ by
      rw [mem_range] at hm
      rw [coeff_self, coeff_self]; congr 2; unfold dist; split_ifs <;> omega
  have hring : (pol ℤ L a * rpol ℤ L b) * (pol ℤ L b * rpol ℤ L a) =
      (pol ℤ L a * rpol ℤ L a) * (pol ℤ L b * rpol ℤ L b) := by ring
  rw [← hc1, hring, hc2, sum_dist hL (fun k ↦ corr L a k * corr L b k), corr_zero_sign ha,
    corr_zero_sign hb, energy, nsmul_eq_mul, mul_sum, mul_sum]
  rw [show (L : ℤ) ^ 2 - ∑ k ∈ range (L - 1), 2 * corr L a (k + 1) ^ 2 =
      (L : ℤ) * L + ∑ k ∈ range (L - 1), ((2 : ℕ) : ℤ) * (corr L a (k + 1) * corr L b (k + 1)) by
    rw [sq, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun k hk ↦ by
      rw [mem_range] at hk
      have := hg (k + 1) (by omega) (by omega)
      rw [show corr L b (k + 1) = -corr L a (k + 1) by linarith]; push_cast; ring]

lemma sum_sq_self {N : ℕ} (hN : 1 ≤ N) {s : ℕ → ℤ} (hs : IsSign N s) :
    ∑ m ∈ range (2 * N - 1), (pol ℤ N s * rpol ℤ N s).coeff m ^ 2 = N ^ 2 + 2 * energy N s := by
  simp only [coeff_self]
  rw [sum_dist hN (fun k ↦ corr N s k ^ 2), corr_zero_sign hs, energy, nsmul_eq_mul]
  push_cast; ring

lemma pol_neg (L : ℕ) (b : ℕ → ℤ) : pol ℤ L (fun i ↦ -b i) = -pol ℤ L b := by
  simp [pol, ← sum_neg_distrib]

lemma rpol_neg (L : ℕ) (b : ℕ → ℤ) : rpol ℤ L (fun i ↦ -b i) = -rpol ℤ L b := by
  simp [rpol, ← sum_neg_distrib]

lemma isSign_cat {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b) :
    IsSign (2 * L) (cat L a b) := by
  intro i hi; unfold cat; split_ifs with h
  · exact ha i h
  · exact hb _ (by omega)

/-- **The energy of a Golay concatenation**: `E(a | b) = L² - 2 E(a)`. -/
theorem energy_cat {L : ℕ} (hL : 1 ≤ L) {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) :
    energy (2 * L) (cat L a b) = L ^ 2 - 2 * energy L a := by
  set U := pol ℤ L a * rpol ℤ L b
  set W := pol ℤ L b * rpol ℤ L a
  have hS : pol ℤ (2 * L) (cat L a b) * rpol ℤ (2 * L) (cat L a b) =
      U + C (2 * (L : ℤ)) * X ^ (2 * L - 1) + X ^ (2 * L) * W := by
    rw [pol_cat, rpol_cat]
    have h := golay_poly ha hb hg
    have : X ^ L * (C (2 * (L : ℤ)) * X ^ (L - 1)) = C (2 * (L : ℤ)) * X ^ (2 * L - 1) := by
      rw [show 2 * L - 1 = L + (L - 1) by omega, pow_add]; ring
    rw [← this, ← h]; ring
  have hsum := sum_sq_self (N := 2 * L) (by omega) (isSign_cat ha hb)
  rw [hS, show 2 * (2 * L) - 1 = (2 * L - 1) + (1 + (2 * L - 1)) by omega, sum_range_add, sum_range_add,
    sum_range_one] at hsum
  have e1 : ∀ m ∈ range (2 * L - 1), (U + C (2 * (L : ℤ)) * X ^ (2 * L - 1) + X ^ (2 * L) * W).coeff m ^ 2 =
      U.coeff m ^ 2 := by
    intro m hm; rw [mem_range] at hm
    rw [coeff_add, coeff_add, coeff_C_mul_X_pow, if_neg (by omega), coeff_X_pow_mul', if_neg (by omega)]
    ring
  have e2 : (U + C (2 * (L : ℤ)) * X ^ (2 * L - 1) + X ^ (2 * L) * W).coeff (2 * L - 1 + 0) ^ 2 =
      (2 * L : ℤ) ^ 2 := by
    rw [coeff_add, coeff_add, coeff_C_mul_X_pow, if_pos (by omega), coeff_X_pow_mul', if_neg (by omega),
      natDegree_cross_le L a b (by omega)]
    ring
  have e3 : ∀ j ∈ range (2 * L - 1),
      (U + C (2 * (L : ℤ)) * X ^ (2 * L - 1) + X ^ (2 * L) * W).coeff (2 * L - 1 + (1 + j)) ^ 2 =
        W.coeff j ^ 2 := by
    intro j hj; rw [mem_range] at hj
    rw [coeff_add, coeff_add, coeff_C_mul_X_pow, if_neg (by omega), coeff_X_pow_mul', if_pos (by omega),
      natDegree_cross_le L a b (by omega), show 2 * L - 1 + (1 + j) - 2 * L = j by omega]
    ring
  have hW : ∑ j ∈ range (2 * L - 1), W.coeff j ^ 2 = ∑ m ∈ range (2 * L - 1), U.coeff m ^ 2 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mem_range] at hm
    rw [show 2 * L - 1 - 1 - m = 2 * L - 2 - m by omega, coeff_swap L a b (by omega)]
  rw [sum_congr rfl e1, e2, sum_congr rfl e3, hW, cross_energy hL ha hb hg] at hsum
  push_cast at hsum
  linarith

/-- `(a | b, a | -b)` is again a Golay pair. -/
theorem golay_cat {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) :
    ∀ k, 1 ≤ k → k < 2 * L →
      corr (2 * L) (cat L a b) k + corr (2 * L) (cat L a (fun i ↦ -b i)) k = 0 := by
  intro k hk1 hk
  have hP : pol ℤ (2 * L) (cat L a b) * rpol ℤ (2 * L) (cat L a b) +
      pol ℤ (2 * L) (cat L a (fun i ↦ -b i)) * rpol ℤ (2 * L) (cat L a (fun i ↦ -b i)) =
        C (4 * (L : ℤ)) * X ^ (2 * L - 1) := by
    rw [pol_cat, rpol_cat, pol_cat, rpol_cat, pol_neg, rpol_neg]
    have h := golay_poly ha hb hg
    have : X ^ L * (C (2 * (L : ℤ)) * X ^ (L - 1)) * 2 = C (4 * (L : ℤ)) * X ^ (2 * L - 1) := by
      rw [show 2 * L - 1 = L + (L - 1) by omega, pow_add, show (4 * (L : ℤ)) = 2 * L * 2 by ring, C_mul]
      simp; ring
    rw [← this, ← h]; ring
  have := congrArg (fun f ↦ f.coeff (2 * L - 1 + k)) hP
  simp only [coeff_add, coeff_self, coeff_C_mul_X_pow] at this
  rw [if_neg (by omega)] at this
  unfold dist at this
  rw [if_pos (by omega), show 2 * L - 1 + k - (2 * L - 1) = k by omega] at this
  exact this

/-- The Rudin–Shapiro pairs: `(1, 1)`, then `(a | b, a | -b)`. -/
noncomputable def rs (m : ℕ) : (ℕ → ℤ) × (ℕ → ℤ) :=
  Nat.rec (motive := fun _ ↦ (ℕ → ℤ) × (ℕ → ℤ)) (fun _ ↦ 1, fun _ ↦ 1)
    (fun m p ↦ (cat (2 ^ m) p.1 p.2, cat (2 ^ m) p.1 (fun i ↦ -p.2 i))) m

lemma rs_golay (m : ℕ) : IsSign (2 ^ m) (rs m).1 ∧ IsSign (2 ^ m) (rs m).2 ∧
    ∀ k, 1 ≤ k → k < 2 ^ m → corr (2 ^ m) (rs m).1 k + corr (2 ^ m) (rs m).2 k = 0 := by
  induction m with
  | zero =>
    refine ⟨fun _ _ ↦ Or.inl rfl, fun _ _ ↦ Or.inl rfl, fun k hk1 hk ↦ by simp at hk; omega⟩
  | succ m ih =>
    obtain ⟨ha, hb, hg⟩ := ih
    have hnb : IsSign (2 ^ m) (fun i ↦ -(rs m).2 i) := fun i hi ↦ by
      rcases hb i hi with h | h <;> simp [h]
    rw [pow_succ, mul_comm]
    exact ⟨isSign_cat ha hb, isSign_cat ha hnb, golay_cat ha hb hg⟩

/-- **The Rudin–Shapiro energy** (Littlewood). The first Rudin–Shapiro sequence of length `N = 2^m` has
`6 E = 4^m - (-2)^m`, so its merit factor `N² / (2E) = 3 · 4^m / (4^m - (-2)^m)` tends to 3. -/
theorem rs_energy (m : ℕ) : 6 * energy (2 ^ m) (rs m).1 = 4 ^ m - (-2) ^ m := by
  induction m with
  | zero => simp [energy]
  | succ m ih =>
    obtain ⟨ha, hb, hg⟩ := rs_golay m
    have h := energy_cat (L := 2 ^ m) Nat.one_le_two_pow ha hb hg
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring]
    change 6 * energy (2 * 2 ^ m) (cat (2 ^ m) (rs m).1 (rs m).2) = _
    rw [h]; push_cast
    have h4 : ((2 : ℤ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pow_succ, pow_succ]
    linear_combination 6 * h4 + (-2) * ih

/-- Iterated Golay concatenation from a seed pair `(a, b)` of length `L`: length `2^m L`. -/
noncomputable def iter (L : ℕ) (a b : ℕ → ℤ) (m : ℕ) : (ℕ → ℤ) × (ℕ → ℤ) :=
  Nat.rec (motive := fun _ ↦ (ℕ → ℤ) × (ℕ → ℤ)) (a, b)
    (fun m p ↦ (cat (2 ^ m * L) p.1 p.2, cat (2 ^ m * L) p.1 (fun i ↦ -p.2 i))) m

lemma iter_golay {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) (m : ℕ) :
    IsSign (2 ^ m * L) (iter L a b m).1 ∧ IsSign (2 ^ m * L) (iter L a b m).2 ∧
    ∀ k, 1 ≤ k → k < 2 ^ m * L →
      corr (2 ^ m * L) (iter L a b m).1 k + corr (2 ^ m * L) (iter L a b m).2 k = 0 := by
  induction m with
  | zero => simpa [iter] using ⟨ha, hb, hg⟩
  | succ m ih =>
    obtain ⟨ha', hb', hg'⟩ := ih
    have hnb : IsSign (2 ^ m * L) (fun i ↦ -(iter L a b m).2 i) := fun i hi ↦ by
      rcases hb' i hi with h | h <;> simp [h]
    rw [show 2 ^ (m + 1) * L = 2 * (2 ^ m * L) by ring]
    exact ⟨isSign_cat ha' hb', isSign_cat ha' hnb, golay_cat ha' hb' hg'⟩

/-- **Iterated Golay concatenation.** From any Golay pair `(a, b)` of length `L ≥ 1`, the first sequence
after `m` doublings has `6 E = L² (4^m - (-2)^m) + 6 (-2)^m E(a)`: its merit factor tends to 3 whatever
the seed. -/
theorem iter_energy {L : ℕ} (hL : 1 ≤ L) {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) (m : ℕ) :
    6 * energy (2 ^ m * L) (iter L a b m).1 =
      (L : ℤ) ^ 2 * (4 ^ m - (-2) ^ m) + 6 * (-2) ^ m * energy L a := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    obtain ⟨ha', hb', hg'⟩ := iter_golay ha hb hg m
    have h := energy_cat (L := 2 ^ m * L) (Nat.one_le_iff_ne_zero.mpr (by positivity)) ha' hb' hg'
    rw [show 2 ^ (m + 1) * L = 2 * (2 ^ m * L) by ring]
    change 6 * energy (2 * (2 ^ m * L)) (cat (2 ^ m * L) (iter L a b m).1 (iter L a b m).2) = _
    rw [h]; push_cast
    have h4 : ((2 : ℤ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pow_succ, pow_succ]
    linear_combination 6 * (L : ℤ) ^ 2 * h4 + (-2) * ih

end Labs.Golay
