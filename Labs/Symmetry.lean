module

public import Labs.Skew

/-
The two symmetries the search removes: negation s -> -s and alternation s_i -> (-1)^i s_i. Both keep a sequence
skew-symmetric and keep its energy, so the search may fix s_0 = +1 (negation) and s_1 = s_0 (alternation flips the
sign of s_0 s_1) without losing any energy value (`wlog_first_two`).
-/

@[expose] public section

open Finset

namespace Labs

/-- Alternation `s_i -> (-1)^i s_i`. -/
def alt (s : ℕ → ℤ) : ℕ → ℤ := fun i => (-1) ^ i * s i

lemma corr_neg (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : corr N (fun i => -s i) k = corr N s k := by
  unfold corr; apply sum_congr rfl; intro i _; ring

lemma energy_neg (N : ℕ) (s : ℕ → ℤ) : energy N (fun i => -s i) = energy N s := by
  unfold energy; simp only [corr_neg]

lemma corr_alt (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : corr N (alt s) k = (-1) ^ k * corr N s k := by
  unfold corr alt; rw [mul_sum]; apply sum_congr rfl; intro i _
  rw [pow_add]; ring_nf; rw [show ((-1 : ℤ) ^ (i * 2)) = 1 by rw [mul_comm, pow_mul]; simp]; ring

lemma energy_alt (N : ℕ) (s : ℕ → ℤ) : energy N (alt s) = energy N s := by
  unfold energy; apply sum_congr rfl; intro k _
  rw [corr_alt, mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]; simp

lemma skew_neg {c : ℕ} {s : ℕ → ℤ} (h : IsSkew c s) : IsSkew c (fun i => -s i) := by
  intro j hj; show -s (c + j) = (-1) ^ j * -s (c - j); rw [h j hj]; ring

lemma skew_alt {c : ℕ} {s : ℕ → ℤ} (h : IsSkew c s) : IsSkew c (alt s) := by
  intro j hj; unfold alt; rw [h j hj]
  have e1 : (-1 : ℤ) ^ (c + j) * (-1) ^ j = (-1) ^ c := by
    rw [← pow_add, show c + j + j = c + 2 * j by ring, pow_add, pow_mul]; simp
  have e2 : (-1 : ℤ) ^ j * (-1) ^ (c - j) = (-1) ^ c := by rw [← pow_add, show j + (c - j) = c by omega]
  linear_combination (s (c - j)) * e1 - (s (c - j)) * e2

lemma sign_neg {N : ℕ} {s : ℕ → ℤ} (h : IsSign N s) : IsSign N (fun i => -s i) := by
  intro i hi; rcases h i hi with h1 | h1 <;> simp [h1]

lemma sign_alt {N : ℕ} {s : ℕ → ℤ} (h : IsSign N s) : IsSign N (alt s) := by
  intro i hi; unfold alt; rcases h i hi with h1 | h1 <;> rcases neg_one_pow_eq_or ℤ i with h2 | h2 <;> simp [h1, h2]

/-- **The symmetry reduction.** Every skew-symmetric sign sequence of length `2c + 1 >= 2` has a skew-symmetric sign
sequence of the same energy with `s_0 = s_1 = +1`. -/
theorem wlog_first_two {c : ℕ} (hc : 1 ≤ c) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    ∃ s' : ℕ → ℤ, IsSign (2 * c + 1) s' ∧ IsSkew c s' ∧ s' 0 = 1 ∧ s' 1 = 1 ∧
      energy (2 * c + 1) s' = energy (2 * c + 1) s := by
  -- first make s_1 = s_0 by alternation if needed, then s_0 = 1 by negation if needed
  obtain ⟨t, ht, htk, h01, hE⟩ : ∃ t : ℕ → ℤ, IsSign (2 * c + 1) t ∧ IsSkew c t ∧ t 1 = t 0 ∧
      energy (2 * c + 1) t = energy (2 * c + 1) s := by
    by_cases e : s 1 = s 0
    · exact ⟨s, hs, h, e, rfl⟩
    · refine ⟨alt s, sign_alt hs, skew_alt h, ?_, energy_alt _ _⟩
      unfold alt
      rcases hs 0 (by omega) with a | a <;> rcases hs 1 (by omega) with b | b <;> simp_all
  rcases ht 0 (by omega) with a | a
  · exact ⟨t, ht, htk, a, by rw [h01, a], hE⟩
  · refine ⟨fun i => -t i, sign_neg ht, skew_neg htk, by simp [a], by simp [h01, a], by rw [energy_neg, hE]⟩

end Labs
