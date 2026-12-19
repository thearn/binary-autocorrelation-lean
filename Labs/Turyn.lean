module

public import Labs.RudinShapiro

/-!
# Turyn's product of Golay pairs

From Golay pairs `(a, b)` of length `m` and `(c, d)` of length `n`, with `p = (c + d)/2`, `q = (c - d)/2`
(entries in `{0, ±1}`, exactly one nonzero at each place), the sequences of length `mn`
`e_{ni+j} = a_i p_j + b_i q_j` and `f_{ni+j} = b_{m-1-i} p_j - a_{m-1-i} q_j` are a Golay pair (Turyn
1974). In polynomials, `E = A(Xⁿ) P + B(Xⁿ) Q` and `F = B̄(Xⁿ) P - Ā(Xⁿ) Q`, and
`E Ē + F F̄ = (A Ā + B B̄)(Xⁿ) (P P̄ + Q Q̄) = 2m X^{n(m-1)} · n X^{n-1}`. Starting from the pairs of
lengths 1, 2, 10 and 26, Golay pairs exist at every length `2^x 10^y 26^z`.
-/

@[expose] public section

open Polynomial Finset

namespace Labs.Golay

/-- A Golay pair of length `L`. -/
def IsGolay (L : ℕ) (a b : ℕ → ℤ) : Prop :=
  IsSign L a ∧ IsSign L b ∧ ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0

lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∀ m, ∑ k ∈ range (m * n), g k = ∑ i ∈ range m, ∑ j ∈ range n, g (n * i + j)
  | 0 => by simp
  | m + 1 => by
    rw [show (m + 1) * n = m * n + n by ring, sum_range_add, sum_range_mul_split n g m, sum_range_succ]
    congr 1
    exact sum_congr rfl fun j _ ↦ by rw [mul_comm m n]

lemma div_mod_idx {n i j : ℕ} (hj : j < n) : (n * i + j) / n = i ∧ (n * i + j) % n = j := by
  have hn : 0 < n := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

lemma rev_idx {m n i j : ℕ} (hi : i < m) (hj : j < n) :
    m * n - 1 - (n * i + j) = n * (m - 1 - i) + (n - 1 - j) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = i + 1 + t := ⟨m - 1 - i, by omega⟩
  rw [show i + 1 + t - 1 - i = t by omega, show (i + 1 + t) * n = n * i + n * t + n by ring]
  generalize n * i = A; generalize n * t = B
  omega

/-- The product sequence `k ↦ x (k / n) * y (k % n)`. -/
def kron (n : ℕ) (x y : ℕ → ℤ) (k : ℕ) : ℤ := x (k / n) * y (k % n)

lemma pol_kron (m n : ℕ) (x y : ℕ → ℤ) :
    pol ℤ (m * n) (kron n x y) = expand ℤ n (pol ℤ m x) * pol ℤ n y := by
  rw [pol, sum_range_mul_split n _ m, pol, pol, map_sum, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨h1, h2⟩ := div_mod_idx (i := i) (mem_range.mp hj)
  rw [kron, h1, h2]
  simp only [map_mul, expand_C, expand_X, Int.cast_mul, Int.cast_id, map_pow, C_mul, pow_add, pow_mul]
  ring

lemma rpol_kron (m n : ℕ) (x y : ℕ → ℤ) :
    rpol ℤ (m * n) (kron n x y) = expand ℤ n (rpol ℤ m x) * rpol ℤ n y := by
  rw [rpol, sum_range_mul_split n _ m, rpol, rpol, map_sum, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨h1, h2⟩ := div_mod_idx (i := i) (mem_range.mp hj)
  rw [kron, h1, h2, rev_idx (mem_range.mp hi) (mem_range.mp hj)]
  simp only [map_mul, expand_C, expand_X, Int.cast_mul, Int.cast_id, map_pow, C_mul, pow_add, pow_mul]
  ring

lemma pol_add (L : ℕ) (x y : ℕ → ℤ) : pol ℤ L (fun i ↦ x i + y i) = pol ℤ L x + pol ℤ L y := by
  simp only [pol, Int.cast_add, Int.cast_id, C_add, add_mul, sum_add_distrib]

lemma rpol_add (L : ℕ) (x y : ℕ → ℤ) : rpol ℤ L (fun i ↦ x i + y i) = rpol ℤ L x + rpol ℤ L y := by
  simp only [rpol, Int.cast_add, Int.cast_id, C_add, add_mul, sum_add_distrib]

lemma pol_smul2 (L : ℕ) (x : ℕ → ℤ) : pol ℤ L (fun i ↦ 2 * x i) = 2 * pol ℤ L x := by
  simp only [pol, Int.cast_mul, Int.cast_id, C_mul, mul_sum]
  exact sum_congr rfl fun i _ ↦ by simp; ring

lemma rpol_smul2 (L : ℕ) (x : ℕ → ℤ) : rpol ℤ L (fun i ↦ 2 * x i) = 2 * rpol ℤ L x := by
  simp only [rpol, Int.cast_mul, Int.cast_id, C_mul, mul_sum]
  exact sum_congr rfl fun i _ ↦ by simp; ring

/-- Reversal of a sequence of length `m`. -/
def rev (m : ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ := x (m - 1 - i)

lemma pol_rev (m : ℕ) (x : ℕ → ℤ) : pol ℤ m (rev m x) = rpol ℤ m x := by
  rw [pol, rpol, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [rev, show m - 1 - (m - 1 - i) = i by omega]

lemma rpol_rev (m : ℕ) (x : ℕ → ℤ) : rpol ℤ m (rev m x) = pol ℤ m x := by
  rw [pol, rpol, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [rev, show m - 1 - (m - 1 - i) = i by omega]

/-- Turyn's first sequence. -/
def turynE (m n : ℕ) (a b c d : ℕ → ℤ) (k : ℕ) : ℤ :=
  a (k / n) * ((c (k % n) + d (k % n)) / 2) + b (k / n) * ((c (k % n) - d (k % n)) / 2)

/-- Turyn's second sequence. -/
def turynF (m n : ℕ) (a b c d : ℕ → ℤ) (k : ℕ) : ℤ :=
  b (m - 1 - k / n) * ((c (k % n) + d (k % n)) / 2) - a (m - 1 - k / n) * ((c (k % n) - d (k % n)) / 2)

/-- From a polynomial identity back to complementary correlations. -/
lemma golay_of_poly {L : ℕ} {a b : ℕ → ℤ}
    (hP : pol ℤ L a * rpol ℤ L a + pol ℤ L b * rpol ℤ L b = C (2 * (L : ℤ)) * X ^ (L - 1)) :
    ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0 := by
  intro k hk1 hk
  have := congrArg (fun f ↦ f.coeff (L - 1 + k)) hP
  simp only [coeff_add, coeff_self, coeff_C_mul_X_pow] at this
  rw [if_neg (by omega)] at this
  unfold dist at this
  rw [if_pos (by omega), show L - 1 + k - (L - 1) = k by omega] at this
  exact this

/-- **Turyn's product of Golay pairs.** -/
theorem turyn_product {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {a b c d : ℕ → ℤ} (h1 : IsGolay m a b)
    (h2 : IsGolay n c d) : IsGolay (m * n) (turynE m n a b c d) (turynF m n a b c d) := by
  obtain ⟨ha, hb, hab⟩ := h1
  obtain ⟨hc, hd, hcd⟩ := h2
  set p : ℕ → ℤ := fun j ↦ (c j + d j) / 2
  set q : ℕ → ℤ := fun j ↦ (c j - d j) / 2
  have hpq : ∀ j < n, (2 * p j = c j + d j ∧ 2 * q j = c j - d j) ∧
      ((p j = 0 ∧ (q j = 1 ∨ q j = -1)) ∨ (q j = 0 ∧ (p j = 1 ∨ p j = -1))) := by
    intro j hj
    rcases hc j hj with h | h <;> rcases hd j hj with h' | h' <;> simp [p, q, h, h']
  have hE : turynE m n a b c d = fun k ↦ kron n a p k + kron n b q k := rfl
  have hF : turynF m n a b c d = fun k ↦ kron n (rev m b) p k - kron n (rev m a) q k := rfl
  -- signs
  have hsign : ∀ k < m * n, (turynE m n a b c d k = 1 ∨ turynE m n a b c d k = -1) ∧
      (turynF m n a b c d k = 1 ∨ turynF m n a b c d k = -1) := by
    intro k hk
    have hkn : k % n < n := Nat.mod_lt _ (by omega)
    have hkm : k / n < m := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hk
    have hA := ha _ hkm; have hB := hb _ hkm
    have hlt : m - 1 - k / n < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hm Nat.one_pos)
    have hA' := ha (m - 1 - k / n) hlt; have hB' := hb (m - 1 - k / n) hlt
    obtain ⟨-, hz⟩ := hpq _ hkn
    have e1 : turynE m n a b c d k = a (k / n) * p (k % n) + b (k / n) * q (k % n) := rfl
    have f1 : turynF m n a b c d k = b (m - 1 - k / n) * p (k % n) - a (m - 1 - k / n) * q (k % n) := rfl
    rw [e1, f1]
    generalize p (k % n) = P at hz ⊢
    generalize q (k % n) = Q at hz ⊢
    rcases hz with ⟨h0, h1 | h1⟩ | ⟨h0, h1 | h1⟩ <;> rw [h0, h1] <;>
      rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hA' with hA' | hA' <;>
        rcases hB' with hB' | hB' <;> simp [hA, hB, hA', hB']
  refine ⟨fun k hk ↦ (hsign k hk).1, fun k hk ↦ (hsign k hk).2, golay_of_poly ?_⟩
  -- the polynomial identity
  have gab := golay_poly ha hb hab
  have gcd := golay_poly hc hd hcd
  have hP2 : 2 * pol ℤ n p = pol ℤ n c + pol ℤ n d := by
    rw [← pol_smul2, ← pol_add]
    unfold pol; exact sum_congr rfl fun j hj ↦ by dsimp only; rw [(hpq j (mem_range.mp hj)).1.1]
  have hQ2 : 2 * pol ℤ n q = pol ℤ n c - pol ℤ n d := by
    rw [← pol_smul2, sub_eq_add_neg, ← pol_neg, ← pol_add]
    unfold pol; exact sum_congr rfl fun j hj ↦ by dsimp only; rw [(hpq j (mem_range.mp hj)).1.2]; ring_nf
  have hP2' : 2 * rpol ℤ n p = rpol ℤ n c + rpol ℤ n d := by
    rw [← rpol_smul2, ← rpol_add]
    unfold rpol; exact sum_congr rfl fun j hj ↦ by dsimp only; rw [(hpq j (mem_range.mp hj)).1.1]
  have hQ2' : 2 * rpol ℤ n q = rpol ℤ n c - rpol ℤ n d := by
    rw [← rpol_smul2, sub_eq_add_neg, ← rpol_neg, ← rpol_add]
    unfold rpol; exact sum_congr rfl fun j hj ↦ by dsimp only; rw [(hpq j (mem_range.mp hj)).1.2]; ring_nf
  have hpq_id : pol ℤ n p * rpol ℤ n p + pol ℤ n q * rpol ℤ n q = C (n : ℤ) * X ^ (n - 1) := by
    have h4 : (4 : ℤ[X]) * (pol ℤ n p * rpol ℤ n p + pol ℤ n q * rpol ℤ n q) =
        4 * (C (n : ℤ) * X ^ (n - 1)) := by
      have : (4 : ℤ[X]) * (pol ℤ n p * rpol ℤ n p + pol ℤ n q * rpol ℤ n q) =
          (2 * pol ℤ n p) * (2 * rpol ℤ n p) + (2 * pol ℤ n q) * (2 * rpol ℤ n q) := by ring
      rw [this, hP2, hQ2, hP2', hQ2']
      have : (pol ℤ n c + pol ℤ n d) * (rpol ℤ n c + rpol ℤ n d) +
          (pol ℤ n c - pol ℤ n d) * (rpol ℤ n c - rpol ℤ n d) =
            2 * (pol ℤ n c * rpol ℤ n c + pol ℤ n d * rpol ℤ n d) := by ring
      rw [this, gcd, C_mul, show (C (2 : ℤ)) = 2 from rfl]; ring
    exact mul_left_cancel₀ (by norm_num) h4
  have epol : pol ℤ (m * n) (turynE m n a b c d) =
      expand ℤ n (pol ℤ m a) * pol ℤ n p + expand ℤ n (pol ℤ m b) * pol ℤ n q := by
    rw [hE, pol_add, pol_kron, pol_kron]
  have erpol : rpol ℤ (m * n) (turynE m n a b c d) =
      expand ℤ n (rpol ℤ m a) * rpol ℤ n p + expand ℤ n (rpol ℤ m b) * rpol ℤ n q := by
    rw [hE, rpol_add, rpol_kron, rpol_kron]
  have fpol : pol ℤ (m * n) (turynF m n a b c d) =
      expand ℤ n (rpol ℤ m b) * pol ℤ n p - expand ℤ n (rpol ℤ m a) * pol ℤ n q := by
    rw [hF, show (fun k ↦ kron n (rev m b) p k - kron n (rev m a) q k) =
      fun k ↦ kron n (rev m b) p k + -kron n (rev m a) q k from funext fun k ↦ by ring, pol_add,
      pol_neg, pol_kron, pol_kron, pol_rev, pol_rev]; ring
  have frpol : rpol ℤ (m * n) (turynF m n a b c d) =
      expand ℤ n (pol ℤ m b) * rpol ℤ n p - expand ℤ n (pol ℤ m a) * rpol ℤ n q := by
    rw [hF, show (fun k ↦ kron n (rev m b) p k - kron n (rev m a) q k) =
      fun k ↦ kron n (rev m b) p k + -kron n (rev m a) q k from funext fun k ↦ by ring, rpol_add,
      rpol_neg, rpol_kron, rpol_kron, rpol_rev, rpol_rev]; ring
  rw [epol, erpol, fpol, frpol]
  have hx : expand ℤ n (pol ℤ m a) * expand ℤ n (rpol ℤ m a) +
      expand ℤ n (pol ℤ m b) * expand ℤ n (rpol ℤ m b) = C (2 * (m : ℤ)) * X ^ (n * (m - 1)) := by
    rw [← map_mul, ← map_mul, ← map_add, gab]; simp [pow_mul, map_ofNat]
  have key : (expand ℤ n (pol ℤ m a) * pol ℤ n p + expand ℤ n (pol ℤ m b) * pol ℤ n q) *
      (expand ℤ n (rpol ℤ m a) * rpol ℤ n p + expand ℤ n (rpol ℤ m b) * rpol ℤ n q) +
      (expand ℤ n (rpol ℤ m b) * pol ℤ n p - expand ℤ n (rpol ℤ m a) * pol ℤ n q) *
      (expand ℤ n (pol ℤ m b) * rpol ℤ n p - expand ℤ n (pol ℤ m a) * rpol ℤ n q) =
      (expand ℤ n (pol ℤ m a) * expand ℤ n (rpol ℤ m a) +
        expand ℤ n (pol ℤ m b) * expand ℤ n (rpol ℤ m b)) *
      (pol ℤ n p * rpol ℤ n p + pol ℤ n q * rpol ℤ n q) := by ring
  rw [key, hx, hpq_id, show m * n - 1 = n * (m - 1) + (n - 1) by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring_nf; omega]
  rw [pow_add, show (2 * ((m * n : ℕ) : ℤ)) = 2 * m * n by push_cast; ring, C_mul, C_mul, C_mul]
  ring

/-- Golay pairs of lengths `1, 2, 10, 26` (Golay 1961). -/
def base (L : ℕ) : List ℤ × List ℤ :=
  match L with
  | 2 => ([1, 1], [1, -1])
  | 10 => ([1, 1, -1, 1, -1, 1, -1, -1, 1, 1], [1, 1, -1, 1, 1, 1, 1, 1, -1, -1])
  | 26 => ([1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1],
      [1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1])
  | _ => ([1], [1])

lemma base_golay (L : ℕ) (hL : L = 1 ∨ L = 2 ∨ L = 10 ∨ L = 26) :
    IsGolay L (fun i ↦ (base L).1.getD i 1) (fun i ↦ (base L).2.getD i 1) := by
  rcases hL with rfl | rfl | rfl | rfl <;>
    exact ⟨by unfold IsSign; decide +kernel, by unfold IsSign; decide +kernel,
      fun k hk1 hk ↦ by interval_cases k <;> decide +kernel⟩

/-- Lengths with a Golay pair. -/
def HasGolay (L : ℕ) : Prop := ∃ a b : ℕ → ℤ, IsGolay L a b

lemma hasGolay_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h1 : HasGolay m) (h2 : HasGolay n) :
    HasGolay (m * n) := by
  obtain ⟨a, b, hab⟩ := h1
  obtain ⟨c, d, hcd⟩ := h2
  exact ⟨_, _, turyn_product hm hn hab hcd⟩

lemma hasGolay_pow {L : ℕ} (hL : 1 ≤ L) (h : HasGolay L) : ∀ e, HasGolay (L ^ e)
  | 0 => ⟨_, _, by simpa using base_golay 1 (Or.inl rfl)⟩
  | e + 1 => by
    rw [pow_succ]
    exact hasGolay_mul (Nat.one_le_pow _ _ hL) hL (hasGolay_pow hL h e) h

/-- **Golay pairs exist at every length `2^x 10^y 26^z`** (Turyn 1974). -/
theorem golay_exists (x y z : ℕ) : ∃ a b : ℕ → ℤ, IsGolay (2 ^ x * 10 ^ y * 26 ^ z) a b := by
  have h2 := hasGolay_pow (by norm_num) ⟨_, _, base_golay 2 (by norm_num)⟩ x
  have h10 := hasGolay_pow (by norm_num) ⟨_, _, base_golay 10 (by norm_num)⟩ y
  have h26 := hasGolay_pow (by norm_num) ⟨_, _, base_golay 26 (by norm_num)⟩ z
  exact hasGolay_mul (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num)))
    (Nat.one_le_pow _ _ (by norm_num))
    (hasGolay_mul (Nat.one_le_pow _ _ (by norm_num)) (Nat.one_le_pow _ _ (by norm_num)) h2 h10) h26

end Labs.Golay
