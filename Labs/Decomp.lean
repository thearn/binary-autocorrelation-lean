module

public import Mathlib

/-
The box model of a node, derived from the sequence: the coefficients the kernel builds are the right ones.

A node of the skew-symmetric search fixes the signs at positions i < mm and their mirrors 2c - i (the set positions);
the middle mm <= i <= 2c - mm is free, and by skew symmetry its right half is tied to its left half:
s (2c - j) = mu_j s_j with mu_j = (-1)^(c - j). For an even lag 2 <= k <= 2c this file proves
  |C_k - (c0_k + sv_k + sum_{j = mm}^{c} a_kj s_j)| <= Q_k                                  (`decomp`)
with, writing P for the sequence with its free positions zeroed,
  c0_k  = sum_i P_i P_{i+k}                                       (set-set products)
  a_kj  = P_{j-k} + P_{j+k} + [j != c] mu_j (P_{2c-j-k} + P_{2c-j+k})   (the kernel's apply_pos, centre lane direct)
  sv_k  = (-1)^(k/2) if j* = c - k/2 is free, else 0            (the one free-free product that is a square)
  Q_k   = max(0, 2c + 1 - 2 mm - k) - [j* free]                  (the other free-free products)
These are the hypotheses `Node.Completion.hq` of `Labs.Box` with x_t(s) = c0 + sv + sum_j a_tj s_j. The centre-lane
fault of the first N = 121 run was a wrong a_kc (the mirror term added at j = c); the `[j != c]` here is the fix.
Indices are integers so that j - k may be negative (P is zero outside 0 <= i <= 2c).
-/

@[expose] public section

open Finset

namespace Labs.Decomp

/-- Position `i` is in the free middle of a node of depth `mm`: `mm <= i < 2c + 1 - mm`. -/
def free (c mm i : ℤ) : Prop := mm ≤ i ∧ i < 2 * c + 1 - mm

/-- Position `i` is in the sequence: `0 <= i < 2c + 1`. -/
def inR (c i : ℤ) : Prop := 0 ≤ i ∧ i < 2 * c + 1

instance (c mm i : ℤ) : Decidable (free c mm i) := inferInstanceAs (Decidable (_ ∧ _))
instance (c i : ℤ) : Decidable (inR c i) := inferInstanceAs (Decidable (_ ∧ _))

/-- The set part of the sequence: `s_i` at set positions, `0` at free positions and outside. -/
def P (c mm : ℤ) (s : ℤ → ℤ) (i : ℤ) : ℤ := if inR c i ∧ ¬ free c mm i then s i else 0

/-- The free part: `s_i` at free positions, `0` elsewhere. -/
def F (c mm : ℤ) (s : ℤ → ℤ) (i : ℤ) : ℤ := if free c mm i then s i else 0

/-- The skew sign `mu_j = (-1)^(c - j)`. -/
def mu (c j : ℤ) : ℤ := if (c - j) % 2 = 0 then 1 else -1

/-- The autocorrelation at lag `k` (integer indices). -/
def corrZ (c : ℤ) (s : ℤ → ℤ) (k : ℤ) : ℤ := ∑ i ∈ Ico 0 (2 * c + 1 - k), s i * s (i + k)

/-- The set-set sum `c0_k`. -/
def c0 (c mm : ℤ) (s : ℤ → ℤ) (k : ℤ) : ℤ := ∑ i ∈ Ico 0 (2 * c + 1 - k), P c mm s i * P c mm s (i + k)

/-- The kernel's coefficient `a_kj` of the free sign `s_j`, `mm <= j <= c`. -/
def coef (c mm : ℤ) (s : ℤ → ℤ) (k j : ℤ) : ℤ :=
  P c mm s (j - k) + P c mm s (j + k) + if j ≠ c then mu c j * (P c mm s (2 * c - j - k) + P c mm s (2 * c - j + k)) else 0

/-- The constant `sv_k` from the free-free product at `j* = c - k/2` and its mirror. -/
def sv (c mm k : ℤ) : ℤ := if mm ≤ c - k / 2 then (if (k / 2) % 2 = 0 then 1 else -1) else 0

/-- The bound `Q_k` on the remaining free-free products. -/
def Qb (c mm k : ℤ) : ℤ := max 0 (2 * c + 1 - 2 * mm - k) - if mm ≤ c - k / 2 then 1 else 0

section
variable {c mm : ℤ} {s : ℤ → ℤ}

lemma s_split (_hmm : 0 ≤ mm) {i : ℤ} (h : inR c i) : s i = P c mm s i + F c mm s i := by
  unfold P F; by_cases hf : free c mm i <;> simp [hf, h]

lemma P_out {i : ℤ} (h : ¬ inR c i) : P c mm s i = 0 := by unfold P; simp [h]

lemma F_out (hmm : 0 ≤ mm) {i : ℤ} (h : ¬ inR c i) : F c mm s i = 0 := by
  unfold F; rw [if_neg]; intro hf; unfold free at hf; unfold inR at h; omega

lemma F_nonfree {i : ℤ} (h : ¬ free c mm i) : F c mm s i = 0 := by unfold F; simp [h]

/-- The linear part: the set-free products of lag `k` are `sum_j a_kj s_j`. -/
lemma linear (hmm : 0 ≤ mm) (hmc : mm ≤ c) (hskew : ∀ i, inR c i → s (2 * c - i) = mu c i * s i)
    {k : ℤ} (hk2 : 2 ≤ k) (hkc : k ≤ 2 * c) :
    ∑ i ∈ Ico 0 (2 * c + 1 - k), (P c mm s i * F c mm s (i + k) + F c mm s i * P c mm s (i + k))
      = ∑ j ∈ Icc mm c, coef c mm s k j * s j := by
  rw [sum_add_distrib]
  set n := 2 * c + 1
  -- first piece: shift so that the free factor is at i
  have hA : ∑ i ∈ Ico 0 (n - k), P c mm s i * F c mm s (i + k)
      = ∑ i ∈ Ico 0 n, F c mm s i * P c mm s (i - k) := by
    have e1 : ∑ i ∈ Ico 0 (n - k), P c mm s i * F c mm s (i + k)
        = ∑ i ∈ Ico (-k) n, P c mm s i * F c mm s (i + k) := by
      apply sum_subset
      · intro i hi; simp only [mem_Ico] at hi ⊢; omega
      · intro i hi hni
        simp only [mem_Ico] at hi hni
        rcases lt_or_ge i 0 with h | h
        · rw [P_out (by unfold inR; omega), zero_mul]
        · rw [F_out hmm (by unfold inR; omega), mul_zero]
    have e2 : ∑ i ∈ Ico (-k) n, P c mm s i * F c mm s (i + k)
        = ∑ i ∈ Ico 0 (n + k), P c mm s (i - k) * F c mm s i := by
      have := sum_Ico_add' (fun i => P c mm s (i - k) * F c mm s i) (-k) n k
      simp only [add_sub_cancel_right, neg_add_cancel] at this
      exact this
    have e3 : ∑ i ∈ Ico 0 (n + k), P c mm s (i - k) * F c mm s i
        = ∑ i ∈ Ico 0 n, P c mm s (i - k) * F c mm s i := by
      symm; apply sum_subset
      · intro i hi; simp only [mem_Ico] at hi ⊢; omega
      · intro i hi hni
        simp only [mem_Ico] at hi hni
        rw [F_out hmm (by unfold inR; omega), mul_zero]
    rw [e1, e2, e3]; apply sum_congr rfl; intro i _; ring
  have hB : ∑ i ∈ Ico 0 (n - k), F c mm s i * P c mm s (i + k)
      = ∑ i ∈ Ico 0 n, F c mm s i * P c mm s (i + k) := by
    apply sum_subset
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intro i hi hni
      simp only [mem_Ico] at hi hni
      rw [P_out (by unfold inR; omega), mul_zero]
  rw [hA, hB, ← sum_add_distrib]
  -- restrict to the free middle, where F = s
  have hM : ∑ i ∈ Ico 0 n, (F c mm s i * P c mm s (i - k) + F c mm s i * P c mm s (i + k))
      = ∑ i ∈ Ico mm (n - mm), s i * (P c mm s (i - k) + P c mm s (i + k)) := by
    symm
    rw [show ∑ i ∈ Ico 0 n, (F c mm s i * P c mm s (i - k) + F c mm s i * P c mm s (i + k))
        = ∑ i ∈ Ico 0 n, F c mm s i * (P c mm s (i - k) + P c mm s (i + k)) from
        sum_congr rfl (fun i _ => by ring)]
    rw [← sum_subset (s₁ := Ico mm (n - mm)) (s₂ := Ico 0 n)]
    · apply sum_congr rfl; intro i hi
      simp only [mem_Ico] at hi
      unfold F; rw [if_pos (by unfold free; omega)]
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intro i _ hni
      simp only [mem_Ico] at hni
      rw [F_nonfree (by unfold free; omega), zero_mul]
  rw [hM]
  -- split at the centre and fold the right half onto the left
  rw [← Ico_union_Ico_eq_Ico (show mm ≤ c + 1 by omega) (show c + 1 ≤ n - mm by omega),
    sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
  have hR : ∑ i ∈ Ico (c + 1) (n - mm), s i * (P c mm s (i - k) + P c mm s (i + k))
      = ∑ j ∈ Ico mm c, mu c j * s j * (P c mm s (2 * c - j - k) + P c mm s (2 * c - j + k)) := by
    apply sum_nbij' (fun i => 2 * c - i) (fun j => 2 * c - j)
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intro j hj; simp only [mem_Ico] at hj ⊢; omega
    · intro i _; ring
    · intro j _; ring
    · intro i hi
      simp only [mem_Ico] at hi
      have := hskew (2 * c - i) (by unfold inR; omega)
      rw [show 2 * c - (2 * c - i) = i by ring] at this
      rw [this, show 2 * c - (2 * c - i) - k = i - k by ring, show 2 * c - (2 * c - i) + k = i + k by ring]
  rw [hR]
  -- the right-hand side, split the same way
  rw [show Icc mm c = Ico mm (c + 1) by ext; simp only [mem_Icc, mem_Ico]; omega]
  unfold coef
  simp only [add_mul, sum_add_distrib]
  have hins : Ico mm (c + 1) = insert c (Ico mm c) := by ext x; simp only [mem_Ico, mem_insert]; omega
  rw [show ∑ x ∈ Ico mm (c + 1), (if x ≠ c then mu c x * (P c mm s (2 * c - x - k) + P c mm s (2 * c - x + k)) else 0) * s x
      = ∑ x ∈ Ico mm c, (if x ≠ c then mu c x * (P c mm s (2 * c - x - k) + P c mm s (2 * c - x + k)) else 0) * s x by
    rw [hins, sum_insert (by simp)]; simp]
  have hite : ∑ j ∈ Ico mm c, (if j ≠ c then mu c j * (P c mm s (2 * c - j - k) + P c mm s (2 * c - j + k)) else 0) * s j
      = ∑ j ∈ Ico mm c, mu c j * s j * (P c mm s (2 * c - j - k) + P c mm s (2 * c - j + k)) := by
    apply sum_congr rfl; intro j hj
    simp only [mem_Ico] at hj
    rw [if_pos (by omega)]; ring
  rw [hite]
  have hL : ∑ i ∈ Ico mm (c + 1), s i * (P c mm s (i - k) + P c mm s (i + k))
      = ∑ j ∈ Ico mm (c + 1), P c mm s (j - k) * s j + ∑ j ∈ Ico mm (c + 1), P c mm s (j + k) * s j := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  rw [hL]

/-- The free-free part: within `Q_k` of the constant `sv_k`. -/
lemma freefree (hmm : 0 ≤ mm) (hsign : ∀ i, inR c i → s i = 1 ∨ s i = -1)
    (hskew : ∀ i, inR c i → s (2 * c - i) = mu c i * s i) {k : ℤ} (hk2 : 2 ≤ k) (hkc : k ≤ 2 * c)
    (hke : k % 2 = 0) :
    |∑ i ∈ Ico 0 (2 * c + 1 - k), F c mm s i * F c mm s (i + k) - sv c mm k| ≤ Qb c mm k := by
  set R := Ico mm (2 * c + 1 - mm - k)
  have hFF : ∑ i ∈ Ico 0 (2 * c + 1 - k), F c mm s i * F c mm s (i + k) = ∑ i ∈ R, s i * s (i + k) := by
    rw [← sum_subset (s₁ := R) (s₂ := Ico 0 (2 * c + 1 - k))]
    · apply sum_congr rfl; intro i hi
      simp only [R, mem_Ico] at hi
      unfold F; rw [if_pos (by unfold free; omega), if_pos (by unfold free; omega)]
    · intro i hi; simp only [R, mem_Ico] at hi ⊢; omega
    · intro i hi hni
      simp only [R, mem_Ico] at hi hni
      by_cases h1 : mm ≤ i
      · rw [F_nonfree (i := i + k) (by unfold free; omega), mul_zero]
      · rw [F_nonfree (i := i) (by unfold free; omega), zero_mul]
  rw [hFF]
  have hterm : ∀ i ∈ R, |s i * s (i + k)| ≤ 1 := by
    intro i hi
    simp only [R, mem_Ico] at hi
    rcases hsign i (by unfold inR; omega) with h1 | h1 <;>
      rcases hsign (i + k) (by unfold inR; omega) with h2 | h2 <;> simp [h1, h2]
  have hcard : (#R : ℤ) = max 0 (2 * c + 1 - 2 * mm - k) := by
    simp only [R, Int.card_Ico]; omega
  have habs : ∀ T ⊆ R, |∑ i ∈ T, s i * s (i + k)| ≤ #T := by
    intro T hT
    calc |∑ i ∈ T, s i * s (i + k)| ≤ ∑ i ∈ T, |s i * s (i + k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ T, (1 : ℤ) := sum_le_sum fun i hi => hterm i (hT hi)
      _ = #T := by simp
  unfold sv Qb
  by_cases hj : mm ≤ c - k / 2
  · simp only [if_pos hj]
    set js := c - k / 2
    have hjs : js ∈ R := by simp only [R, mem_Ico]; omega
    rw [← add_sum_erase R _ hjs]
    have hpair : s js * s (js + k) = if (k / 2) % 2 = 0 then 1 else -1 := by
      have e : js + k = 2 * c - js := by omega
      rw [e, hskew js (by unfold inR; omega)]
      have hsq : s js * s js = 1 := by rcases hsign js (by unfold inR; omega) with h | h <;> simp [h]
      have hmu : mu c js = if (k / 2) % 2 = 0 then 1 else -1 := by
        unfold mu; rw [show c - js = k / 2 by omega]
      rw [← hmu]; linear_combination (mu c js) * hsq
    rw [hpair]
    have h1 := habs (R.erase js) (erase_subset _ _)
    have h2 : (#(R.erase js) : ℤ) = #R - 1 := by rw [card_erase_of_mem hjs]; have := card_pos.mpr ⟨js, hjs⟩; omega
    rw [h2, hcard] at h1
    have : (if (k / 2) % 2 = 0 then (1 : ℤ) else -1) + ∑ x ∈ R.erase js, s x * s (x + k)
        - (if (k / 2) % 2 = 0 then 1 else -1) = ∑ x ∈ R.erase js, s x * s (x + k) := by ring
    rw [this]; exact h1
  · simp only [if_neg hj, sub_zero]
    rw [← hcard]; exact habs R subset_rfl

/-- **The decomposition.** For a skew-symmetric sign sequence, a node of depth `0 <= mm <= c` and an even lag
`2 <= k <= 2c`: `|C_k - (c0_k + sv_k + sum_{j=mm}^{c} a_kj s_j)| <= Q_k`. -/
theorem decomp (hmm : 0 ≤ mm) (hmc : mm ≤ c) (hsign : ∀ i, inR c i → s i = 1 ∨ s i = -1)
    (hskew : ∀ i, inR c i → s (2 * c - i) = mu c i * s i) {k : ℤ} (hk2 : 2 ≤ k) (hkc : k ≤ 2 * c)
    (hke : k % 2 = 0) :
    |corrZ c s k - (c0 c mm s k + sv c mm k + ∑ j ∈ Icc mm c, coef c mm s k j * s j)| ≤ Qb c mm k := by
  have hsplit : corrZ c s k = c0 c mm s k
      + ∑ i ∈ Ico 0 (2 * c + 1 - k), (P c mm s i * F c mm s (i + k) + F c mm s i * P c mm s (i + k))
      + ∑ i ∈ Ico 0 (2 * c + 1 - k), F c mm s i * F c mm s (i + k) := by
    unfold corrZ c0
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i hi
    simp only [mem_Ico] at hi
    rw [s_split hmm (s := s) (show inR c i by unfold inR; omega),
      s_split hmm (s := s) (show inR c (i + k) by unfold inR; omega)]
    ring
  rw [hsplit, linear hmm hmc hskew hk2 hkc]
  have := freefree hmm hsign hskew hk2 hkc hke
  have e : c0 c mm s k + ∑ j ∈ Icc mm c, coef c mm s k j * s j
      + ∑ i ∈ Ico 0 (2 * c + 1 - k), F c mm s i * F c mm s (i + k)
      - (c0 c mm s k + sv c mm k + ∑ j ∈ Icc mm c, coef c mm s k j * s j)
      = ∑ i ∈ Ico 0 (2 * c + 1 - k), F c mm s i * F c mm s (i + k) - sv c mm k := by ring
  rw [e]; exact this

end

end Labs.Decomp
