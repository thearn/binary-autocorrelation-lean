module

public import Labs.Gen.Mod8

/-
Energy floors. Every lag is a sum of `N - k` signs, so `C_k^2 ≥ 1` when `N - k` is odd and the energy is at least
`floor(N/2)`, with equality exactly when every `|C_k| ≤ 1`, that is for Barker sequences (`energy_ge_half`,
`energy_eq_half_iff`). For `N = 2 (mod 4)` the pair congruence `C_k + C_{N-k} = 2 (mod 4)` does better: at an even
lag both values are even and not both zero, so `C_k^2 + C_{N-k}^2 ≥ 4`, and summing over the reflection
`k <-> N - k` gives `E ≥ (3N - 4)/2` (`energy_ge_of_two_mod_four`). The bound is attained at
`N = 2, 6, 10, 14, 18` (`floor_attained`).
-/

@[expose] public section

open Finset

namespace Labs.Gen

variable {N : ℕ} {s : ℕ → ℤ}

lemma one_le_sq_of_odd {x : ℤ} (h : x % 2 = 1) : 1 ≤ x ^ 2 := by
  rcases (show x ≤ -1 ∨ 1 ≤ x by omega) with h | h <;> nlinarith

lemma four_le_sq {x : ℤ} (h : x % 2 = 0) (h0 : x ≠ 0) : 4 ≤ x ^ 2 := by
  rcases (show x ≤ -2 ∨ 2 ≤ x by omega) with h | h <;> nlinarith

/-- For `N = 2 (mod 4)` and `0 < k < N`: `C_k^2 + C_{N-k}^2 ≥ 2` (k odd) or `≥ 4` (k even). -/
lemma pair_sq_ge (hs : IsSign N s) (hN : N % 4 = 2) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) :
    (if (k % 2 = 1) then (2 : ℤ) else 4) ≤ corr N s k ^ 2 + corr N s (N - k) ^ 2 := by
  have h1 := corr_mod_two hs (k := k) (by omega)
  have h2 := corr_mod_two hs (k := N - k) (by omega)
  have h3 := pair_mod_four hs (k := k) (by omega)
  rw [show N - (N - k) = k by omega] at h2
  split_ifs with hko
  · have a := one_le_sq_of_odd (x := corr N s k) (by push_cast [Nat.cast_sub hk.le] at h1; omega)
    have b := one_le_sq_of_odd (x := corr N s (N - k)) (by omega)
    linarith
  · have e1 : corr N s k % 2 = 0 := by push_cast [Nat.cast_sub hk.le] at h1; omega
    have e2 : corr N s (N - k) % 2 = 0 := by omega
    by_cases z : corr N s k = 0
    · have := four_le_sq e2 (by omega)
      nlinarith [sq_nonneg (corr N s k)]
    · have := four_le_sq e1 z
      nlinarith [sq_nonneg (corr N s (N - k))]

/-- Twice the energy is the sum of the reflected pairs. -/
lemma two_mul_energy (N : ℕ) (s : ℕ → ℤ) :
    2 * energy N s = ∑ j ∈ range (N - 1), (corr N s (j + 1) ^ 2 + corr N s (N - (j + 1)) ^ 2) := by
  unfold energy
  rw [sum_add_distrib, two_mul]
  congr 1
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  congr 2
  omega

/-- **The energy floor for `N = 2 (mod 4)`**: `E ≥ (3N - 4)/2` for every ±1 sequence of length `N`. -/
theorem energy_ge_of_two_mod_four (hs : IsSign N s) (hN : N % 4 = 2) :
    ((3 * N / 2 - 2 : ℕ) : ℤ) ≤ energy N s := by
  have h := two_mul_energy N s
  have hw : ∑ j ∈ range (N - 1), (if ((j + 1) % 2 = 1) then (2 : ℤ) else 4) ≤
      ∑ j ∈ range (N - 1), (corr N s (j + 1) ^ 2 + corr N s (N - (j + 1)) ^ 2) :=
    sum_le_sum fun j hj => pair_sq_ge hs hN (by omega) (by rw [mem_range] at hj; omega)
  rw [sum_pair_weights, show N - 1 + 1 = N by omega] at hw
  push_cast at hw ⊢
  omega

/-- Each lag contributes at least its parity: `C_k^2 ≥ (N - k) mod 2`. -/
lemma parity_le_sq (hs : IsSign N s) {k : ℕ} (hk : k ≤ N) :
    (((N - k) % 2 : ℕ) : ℤ) ≤ corr N s k ^ 2 := by
  have h := corr_mod_two hs hk
  rcases Nat.mod_two_eq_zero_or_one (N - k) with h0 | h1
  · rw [h0]; push_cast; positivity
  · rw [h1]; push_cast; exact one_le_sq_of_odd (by rw [h]; omega)

lemma sum_parity (N : ℕ) : ∑ j ∈ range (N - 1), (((N - (j + 1)) % 2 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) := by
  rw [← sum_range_reflect]
  have : ∀ j ∈ range (N - 1), (((N - (N - 1 - 1 - j + 1)) % 2 : ℕ) : ℤ) = (((j + 1) % 2 : ℕ) : ℤ) :=
    fun j hj => by rw [mem_range] at hj; congr 2; omega
  rw [sum_congr rfl this]
  have g : ∀ n, ∑ j ∈ range n, (((j + 1) % 2 : ℕ) : ℤ) = (((n + 1) / 2 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; omega
  rw [g]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · congr 1; omega

/-- **The parity floor**: `E ≥ floor(N/2)`. -/
theorem energy_ge_half (hs : IsSign N s) : ((N / 2 : ℕ) : ℤ) ≤ energy N s := by
  rw [← sum_parity N]
  exact sum_le_sum fun j hj => parity_le_sq hs (by rw [mem_range] at hj; omega)

/-- Equality in the parity floor holds exactly for Barker sequences. -/
theorem energy_eq_half_iff (hs : IsSign N s) :
    energy N s = ((N / 2 : ℕ) : ℤ) ↔ ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1 := by
  rw [← sum_parity N]
  unfold energy
  have hle : ∀ j ∈ range (N - 1), (((N - (j + 1)) % 2 : ℕ) : ℤ) ≤ corr N s (j + 1) ^ 2 :=
    fun j hj => parity_le_sq hs (by rw [mem_range] at hj; omega)
  constructor
  · intro h k hk1 hk
    have heq := (sum_eq_sum_iff_of_le hle).1 h.symm (k - 1) (by rw [mem_range]; omega)
    rw [show k - 1 + 1 = k by omega] at heq
    rcases Nat.mod_two_eq_zero_or_one (N - k) with h0 | h1
    · rw [h0] at heq; push_cast at heq
      have : corr N s k = 0 := by simpa using heq.symm
      rw [this]; simp
    · rw [h1] at heq; push_cast at heq
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (corr N s k + 1), sq_nonneg (corr N s k - 1)]
  · intro h
    refine le_antisymm ?_ (sum_le_sum hle)
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    have hb := h (j + 1) (by omega) (by omega)
    have hp := corr_mod_two hs (k := j + 1) (by omega)
    rw [abs_le] at hb
    rcases Nat.mod_two_eq_zero_or_one (N - (j + 1)) with h0 | h1
    · rw [h0]; push_cast
      have : corr N s (j + 1) = 0 := by omega
      rw [this]; simp
    · rw [h1]; push_cast
      nlinarith

/-! ### The floor for `N = 2 (mod 4)` is attained at `N = 2, 6, 10, 14, 18` -/

/-- A ±1 sequence from a list of signs, as `true = +1`. -/
def ofBits (l : List Bool) : ℕ → ℤ := fun i => if l.getD i true then 1 else -1

def w2 : List Bool := [true, false]
def w6 : List Bool := [true, false, true, false, false, false]
def w10 : List Bool := [true, false, true, false, true, true, false, false, false, false]
def w14 : List Bool := [true, false, false, true, true, false, false, true, false, true, false, false,
  false, false]
def w18 : List Bool := [true, false, true, false, false, true, false, true, true, true, true, true, false,
  false, true, true, false, false]

theorem isSign_ofBits (l : List Bool) (N : ℕ) : IsSign N (ofBits l) := by
  intro i _
  unfold ofBits
  split_ifs <;> simp

theorem floor_attained :
    energy 2 (ofBits w2) = 1 ∧ energy 6 (ofBits w6) = 7 ∧ energy 10 (ofBits w10) = 13 ∧
      energy 14 (ofBits w14) = 19 ∧ energy 18 (ofBits w18) = 25 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Labs.Gen
