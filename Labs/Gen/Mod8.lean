module

public import Labs.Gen.Node

/-
The energy modulo 8 when N = 2 (mod 4): every odd lag has C_k^2 = 1 (mod 8), and for an even lag the pair
congruence C_k + C_{N-k} = 2 (mod 4) puts exactly one of C_k, C_{N-k} in each class 0, 2 (mod 4), so their squares
sum to 4 (mod 8). Summing over the reflection k <-> N - k gives E = 3N/2 - 2 (mod 8) for every ±1 sequence, a
residue class one level finer than `energy_mod_four`, and the cut rule `le_of_estar8_lt` with threshold `estar8`.
-/

@[expose] public section

open Finset

namespace Labs.Gen

variable {N : ℕ} {s : ℕ → ℤ}

lemma sq_mod_eight_cases (x : ℤ) :
    (x % 4 = 0 ∧ x ^ 2 % 8 = 0) ∨ (x % 4 = 2 ∧ x ^ 2 % 8 = 4) ∨ (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by
    omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h] <;> omega

/-- For `N = 2 (mod 4)` and `0 < k < N`: `C_k^2 + C_{N-k}^2 = 2` (k odd) or `4` (k even) modulo 8, termwise. -/
lemma pair_sq_mod_eight (hs : IsSign N s) (hN : N % 4 = 2) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) :
    corr N s k ^ 2 % 8 + corr N s (N - k) ^ 2 % 8 = if (k % 2 = 1) then 2 else 4 := by
  have h1 := corr_mod_two hs (k := k) (by omega)
  have h2 := corr_mod_two hs (k := N - k) (by omega)
  have h3 := pair_mod_four hs (k := k) (by omega)
  rw [show N - (N - k) = k by omega] at h2
  rcases sq_mod_eight_cases (corr N s k) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases sq_mod_eight_cases (corr N s (N - k)) with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
    split_ifs with hko <;> omega

lemma sum_pair_weights (n : ℕ) :
    ∑ j ∈ range n, (if ((j + 1) % 2 = 1) then (2 : ℤ) else 4) = 2 * (((n + 1) / 2 : ℕ) : ℤ) + 4 * ((n / 2 : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; split_ifs <;> push_cast <;> omega

/-- **The energy modulo 8.** For `N = 2 (mod 4)`, `E = 3N/2 - 2 (mod 8)` for every ±1 sequence of length `N`. -/
theorem energy_mod_eight (hs : IsSign N s) (hN : N % 4 = 2) :
    energy N s % 8 = ((3 * N / 2 - 2 : ℕ) : ℤ) % 8 := by
  unfold energy
  rw [Finset.sum_int_mod]
  set U := ∑ j ∈ range (N - 1), corr N s (j + 1) ^ 2 % 8 with hU
  have hR : U = ∑ j ∈ range (N - 1), corr N s (N - (j + 1)) ^ 2 % 8 := by
    rw [hU, ← sum_range_reflect]; apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    congr 3; omega
  have h2U : 2 * U = ∑ j ∈ range (N - 1), (if ((j + 1) % 2 = 1) then (2 : ℤ) else 4) := by
    rw [two_mul]; nth_rewrite 2 [hR]; rw [hU, ← sum_add_distrib]
    apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    exact pair_sq_mod_eight hs hN (by omega) (by omega)
  rw [sum_pair_weights] at h2U
  rw [show N - 1 + 1 = N by omega] at h2U
  push_cast at h2U ⊢
  omega

/-- The largest energy below `best` in the residue `3N/2 - 2 (mod 8)` (for `N = 2 (mod 4)`). -/
def estar8 (N : ℕ) (best : ℤ) : ℤ := (best - 1) - ((best - 1 - (((3 * N / 2 - 2 : ℕ) : ℤ) % 8)) % 8)

/-- **The cut rule mod 8.** For `N = 2 (mod 4)`, a ±1 sequence whose energy exceeds `estar8 N best` has energy at
least `best`. -/
theorem le_of_estar8_lt (hs : IsSign N s) (hN : N % 4 = 2) {best : ℤ} (h : estar8 N best < energy N s) :
    best ≤ energy N s := by
  have := energy_mod_eight hs hN
  unfold estar8 at h
  omega

/-- At `N = 70`, `best = 295`: the threshold is 287 (against `estar4 70 295 = 291`). -/
theorem estar8_70 : estar8 70 295 = 287 := by decide
theorem estar4_70 : estar4 70 295 = 291 := by decide

end Labs.Gen
