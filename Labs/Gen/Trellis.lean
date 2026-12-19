module

public import Labs.Gen.Node

/-
The mod-4 trellis certificate of a general node (`src/trellis.py`, `certificate`; TRELLIS in the kernel).

With z_i = (1 - s_i)/2 and S_r = sum_{j < r} (z_j + z_{N-1-j}), every lag satisfies N - k - C_k = 2 S_k (mod 4)
and S_k = S_{N-k} (mod 2) (`corr_class`, `S_pair`). The free block s_m .. s_{N-m-1} is itself a sequence of length
F = N - 2m whose lag-u autocorrelation is the free-free part q_u (`qff_eq`), with chain S_{m+r} - S_m (`S_blk`). So
once the parities P_{t+1} = S_{m+t+1} mod 2 (t < F/2) are fixed, the class mod 4 of every lag and of every free-free
part is fixed; P moves by one free pair at a time. For every multiplier vector lambda, Fenchel-Young on each lag over
its class (`PsiValid`), the class bound on lambda q (`bonus_le`) and the pair bound on the free signs give a lower
bound whose minimum over the chain is a 2-state min-plus recursion (`dpMin`). `trellis_le`: the value is at most the
energy of every completion.
-/

@[expose] public section

open Finset

namespace Labs.Gen

/-! Index bookkeeping. -/

/-- Sums over `1 .. n-1` grouped in pairs `(t + 1, n - 1 - t)`, `t < n / 2` (one term when the two coincide). -/
lemma pair_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ i ∈ range (n - 1), g (i + 1) =
      ∑ t ∈ range (n / 2), (g (t + 1) + if t + 1 = n - 1 - t then 0 else g (n - 1 - t)) := by
  induction n using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | n + 3 =>
      have e1 := ih (n + 1) (by omega) (fun x => g (x + 1))
      rw [show n + 3 - 1 = (n + 1) + 1 by omega, sum_range_succ', sum_range_succ]
      rw [show (n + 3) / 2 = (n + 1) / 2 + 1 by omega, sum_range_succ']
      rw [show n + 1 - 1 = n by omega] at e1
      have e2 : ∑ t ∈ range ((n + 1) / 2), (g (t + 1 + 1) + if t + 1 + 1 = n + 1 + 1 - (t + 1) then 0
          else g (n + 1 + 1 - (t + 1))) = ∑ t ∈ range ((n + 1) / 2), (g (t + 1 + 1) +
          if t + 1 = n - t then 0 else g (n - t + 1)) := by
        apply sum_congr rfl; intro t ht; rw [mem_range] at ht
        congr 1
        by_cases h : t + 1 = n - t
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega), show n + 1 + 1 - (t + 1) = n - t + 1 by omega]
      rw [e2, ← e1]
      have h0 : ¬ (0 + 1 = n + 1 + 1 - 0) := by omega
      rw [if_neg h0, show n + 1 + 1 - 0 = n + 1 + 1 by omega]
      abel

/-- Sums over `0 .. n-1` grouped in pairs `(t, n - 1 - t)`, `t < n / 2`, and the middle term when `n` is odd. -/
lemma pair_sum0 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ range n, f j = ∑ t ∈ range (n / 2), (f t + f (n - 1 - t)) + if n % 2 = 1 then f (n / 2) else 0 := by
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have e1 := ih n (by omega) (fun x => f (x + 1))
      rw [sum_range_succ, sum_range_succ', e1, show (n + 2) / 2 = n / 2 + 1 by omega, sum_range_succ']
      have e2 : ∑ t ∈ range (n / 2), (f (t + 1) + f (n + 2 - 1 - (t + 1))) =
          ∑ t ∈ range (n / 2), (f (t + 1) + f (n - 1 - t + 1)) := by
        apply sum_congr rfl; intro t ht; rw [mem_range] at ht
        rw [show n + 2 - 1 - (t + 1) = n - 1 - t + 1 by omega]
      rw [e2, show (n + 2) % 2 = n % 2 by omega, show n / 2 + 1 = (n / 2) + 1 from rfl,
        show n + 2 - 1 - 0 = n + 1 by omega]
      abel

/-- `range (N - 1)` as lags `1 .. m`, the `F - 1` chain lags `m + 1 .. N - m - 1`, and `N - m .. N - 1`. -/
lemma split3 {M : Type*} [AddCommMonoid M] {N m : ℕ} (h : 2 * m + 2 ≤ N) (f : ℕ → M) :
    ∑ i ∈ range (N - 1), f (i + 1) =
      ∑ i ∈ range m, f (i + 1) + ∑ i ∈ range (N - 2 * m - 1), f (m + (i + 1)) + ∑ i ∈ range m, f (N - m + i) := by
  rw [show N - 1 = (m + (N - 2 * m - 1)) + m by omega, sum_range_add, sum_range_add]
  have e1 : ∀ i, f (m + i + 1) = f (m + (i + 1)) := fun i => by rw [add_assoc]
  have e2 : ∀ i, f (m + (N - 2 * m - 1) + i + 1) = f (N - m + i) := fun i => by congr 1; omega
  simp only [e1, e2]

/-! The chain identity. -/

/-- `z_i = (1 - s_i) / 2`, the bit of sign `s_i`. -/
def zz (s : ℕ → ℤ) (i : ℕ) : ℤ := (1 - s i) / 2

/-- The chain: `S_r = sum_{j < r} (z_j + z_{N-1-j})`. -/
def S (N : ℕ) (s : ℕ → ℤ) (r : ℕ) : ℤ := ∑ j ∈ range r, (zz s j + zz s (N - 1 - j))

variable {N m : ℕ} {s u : ℕ → ℤ}

lemma zz_spec (hs : IsSign N s) {i : ℕ} (hi : i < N) : s i = 1 - 2 * zz s i ∧ (zz s i = 0 ∨ zz s i = 1) := by
  unfold zz; rcases hs i hi with h | h <;> rw [h] <;> norm_num

lemma tail_rev (f : ℕ → ℤ) {k N : ℕ} (hk : k ≤ N) :
    ∑ i ∈ range (N - k), f i + ∑ j ∈ range k, f (N - 1 - j) = ∑ i ∈ range N, f i := by
  conv_rhs => rw [show N = (N - k) + k by omega, sum_range_add]
  congr 1
  rw [← sum_range_reflect (fun i => f (N - k + i)) k]
  apply sum_congr rfl; intro j hj; rw [mem_range] at hj; congr 1; omega

lemma head_shift (f : ℕ → ℤ) {k N : ℕ} (hk : k ≤ N) :
    ∑ i ∈ range (N - k), f (i + k) + ∑ j ∈ range k, f j = ∑ i ∈ range N, f i := by
  conv_rhs => rw [show N = k + (N - k) by omega, sum_range_add]
  rw [add_comm]; congr 1; apply sum_congr rfl; intro i _; rw [add_comm]

/-- **The chain identity.** `N - k - C_k = 2 S_k (mod 4)`. -/
theorem corr_class (hs : IsSign N s) {k : ℕ} (hk : k ≤ N) :
    (((N - k : ℕ) : ℤ) - corr N s k) % 4 = (2 * S N s k) % 4 := by
  have e1 : corr N s k = ∑ i ∈ range (N - k),
      (1 - 2 * (zz s i + zz s (i + k)) + 4 * (zz s i * zz s (i + k))) := by
    unfold corr; apply sum_congr rfl; intro i hi; rw [mem_range] at hi
    rw [(zz_spec hs (by omega : i < N)).1, (zz_spec hs (by omega : i + k < N)).1]; ring
  have h1 := tail_rev (zz s) hk
  have h2 := head_shift (zz s) hk
  rw [e1]; unfold S
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at h1 h2 ⊢
  omega

/-- `S_k + S_{N-k} = 2 sum_i z_i`, so `S_k = S_{N-k} (mod 2)`. -/
theorem S_pair {k : ℕ} (hk : k ≤ N) : S N s k + S N s (N - k) = 2 * ∑ i ∈ range N, zz s i := by
  unfold S
  have h1 := tail_rev (zz s) hk
  have h2 : ∑ j ∈ range (N - k), zz s (N - 1 - j) = ∑ i ∈ range (N - k), zz s (i + k) := by
    rw [← sum_range_reflect (fun i => zz s (i + k)) (N - k)]
    apply sum_congr rfl; intro j hj; rw [mem_range] at hj; congr 1; omega
  have h3 := head_shift (zz s) hk
  simp only [sum_add_distrib]
  linarith

/-! The free block as a sequence. -/

/-- The free block `s_m, ..., s_{N-m-1}` as a sequence from 0. -/
def blk (m : ℕ) (s : ℕ → ℤ) : ℕ → ℤ := fun j => s (m + j)

lemma sign_blk (hs : IsSign N s) : IsSign (N - 2 * m) (blk m s) := by
  intro j hj; exact hs (m + j) (by omega)

/-- The free-free part of lag `u < F` is the block's autocorrelation. -/
theorem qff_eq (h2m : 2 * m ≤ N) {k : ℕ} (hk : k ≤ N - 2 * m) : qff N m s k = corr (N - 2 * m) (blk m s) k := by
  unfold qff corr blk
  rw [show N - k = (m + (N - 2 * m - k)) + m by omega, sum_range_add, sum_range_add]
  have z1 : ∑ i ∈ range m, Ft N m s i * Ft N m s (i + k) = 0 := by
    apply sum_eq_zero; intro i hi; rw [mem_range] at hi; simp [Ft, IsFree, show ¬ m ≤ i by omega]
  have z3 : ∑ j ∈ range m, Ft N m s (m + (N - 2 * m - k) + j) * Ft N m s (m + (N - 2 * m - k) + j + k) = 0 := by
    apply sum_eq_zero; intro j hj; simp [Ft, IsFree]; intro _ _; omega
  rw [z1, z3, zero_add, add_zero]
  apply sum_congr rfl; intro j hj; rw [mem_range] at hj
  have f1 : IsFree N m (m + j) := by unfold IsFree; omega
  have f2 : IsFree N m (m + (j + k)) := by unfold IsFree; omega
  simp [Ft, f1, f2, add_assoc]

/-- The free-free part of a lag `u >= F` is zero. -/
theorem qff_zero {k : ℕ} (hk : N - 2 * m ≤ k) : qff N m s k = 0 := by
  unfold qff; apply sum_eq_zero; intro i hi; rw [mem_range] at hi
  unfold Ft IsFree
  by_cases h1 : m ≤ i ∧ i + m < N
  · rw [if_pos h1, if_neg (by omega), mul_zero]
  · rw [if_neg h1, zero_mul]

/-- The block's chain is `S_{m+r} - S_m`. -/
theorem S_blk (h2m : 2 * m ≤ N) {r : ℕ} (hr : r ≤ N - 2 * m) :
    S (N - 2 * m) (blk m s) r = S N s (m + r) - S N s m := by
  unfold S
  rw [sum_range_add]
  simp only [add_sub_cancel_left]
  apply sum_congr rfl; intro j hj; rw [mem_range] at hj
  unfold zz blk; simp only [show m + (N - 2 * m - 1 - j) = N - 1 - (m + j) by omega]

/-- The number of free-free products of lag `k` is `F - k`. -/
theorem Qc_eq (h2m : 2 * m ≤ N) (k : ℕ) : Qc N m k = N - 2 * m - k := by
  unfold Qc
  rw [show (range (N - k)).filter (fun i => IsFree N m i ∧ IsFree N m (i + k)) = Ico m (N - m - k) by
    ext i; rw [mem_filter, mem_range, mem_Ico]; unfold IsFree; omega]
  simp; omega

/-! The class bound on a free-free term. -/

/-- The bonus over `-|l| Q` that the class of `q` mod 4 allows in `l q`: `(Q - q)/2 = d (mod 2)`, `|q| <= Q`. -/
noncomputable def bonus (l : ℝ) (d Q : ℤ) : ℝ :=
  if d % 2 = 0 then 2 * max l 0 * ((Q % 2 : ℤ) : ℝ) else if 0 ≤ l then 2 * l * (1 - ((Q % 2 : ℤ) : ℝ)) else -2 * l

theorem bonus_le (l : ℝ) {q Q d : ℤ} (hq : |q| ≤ Q) (hc : (Q - q) % 4 = (2 * d) % 4) :
    -|l| * Q + bonus l d Q ≤ l * q := by
  have hq1 := (abs_le.mp hq).1
  have hq2 := (abs_le.mp hq).2
  unfold bonus
  by_cases hd : d % 2 = 0
  · rw [if_pos hd]
    have hlo : -Q + 2 * (Q % 2) ≤ q := by omega
    rcases le_total 0 l with hl | hl
    · rw [abs_of_nonneg hl, max_eq_left hl]
      have : ((-Q + 2 * (Q % 2) : ℤ) : ℝ) ≤ q := by exact_mod_cast hlo
      push_cast at this; nlinarith
    · rw [abs_of_nonpos hl, max_eq_right hl]
      have : (q : ℝ) ≤ Q := by exact_mod_cast hq2
      nlinarith
  · rw [if_neg hd]
    rcases le_or_gt 0 l with hl | hl
    · rw [if_pos hl, abs_of_nonneg hl]
      have hlo : -Q + 2 * (1 - Q % 2) ≤ q := by omega
      have : ((-Q + 2 * (1 - Q % 2) : ℤ) : ℝ) ≤ q := by exact_mod_cast hlo
      push_cast at this; nlinarith
    · rw [if_neg (not_le.mpr hl), abs_of_neg hl]
      have hhi : q ≤ Q - 2 := by omega
      have : (q : ℝ) ≤ ((Q - 2 : ℤ) : ℝ) := by exact_mod_cast hhi
      push_cast at this; nlinarith

/-! The certificate. -/

/-- `psi` bounds `l C - C^2` over the class `r mod 4` outside `(-b, b)`: the conjugate the trellis subtracts. -/
def PsiValid (ψ : ℝ → ℤ → ℤ → ℝ) : Prop :=
  ∀ (l : ℝ) (r b C : ℤ), C % 4 = r % 4 → b ≤ |C| → l * C - (C : ℝ) ^ 2 ≤ ψ l r b

/-- Non-vacuity of `PsiValid`: `l^2 / 4`, the maximum of `l C - C^2` over all reals, is a valid conjugate. -/
theorem psi_quad_valid : PsiValid (fun l _ _ => l ^ 2 / 4) := by
  intro l r b C _ _
  nlinarith [sq_nonneg ((C : ℝ) - l / 2)]

/-- `psi_star` of `trellis.py`: the best of the class point `c0` nearest `l / 2` (when `|c0| >= b`) and the class
points `cp >= b` and `cm <= -b` nearest the boundary. (The candidates `c0 -+ 4` of `trellis.py` never exceed this.) -/
noncomputable def psiCode (l : ℝ) (r b : ℤ) : ℝ :=
  max (if b ≤ |r + 4 * ⌊(l / 2 - r + 2) / 4⌋| then
        l * ((r + 4 * ⌊(l / 2 - r + 2) / 4⌋ : ℤ) : ℝ) - (((r + 4 * ⌊(l / 2 - r + 2) / 4⌋ : ℤ) : ℝ)) ^ 2
      else l * ((r + 4 * (-((r - b) / 4)) : ℤ) : ℝ) - (((r + 4 * (-((r - b) / 4)) : ℤ) : ℝ)) ^ 2)
    (max (l * ((r + 4 * (-((r - b) / 4)) : ℤ) : ℝ) - (((r + 4 * (-((r - b) / 4)) : ℤ) : ℝ)) ^ 2)
      (l * ((r + 4 * ((-b - r) / 4)) : ℤ) - (((r + 4 * ((-b - r) / 4) : ℤ) : ℝ)) ^ 2))

/-- **`psi_star` is a valid conjugate.** -/
theorem psiCode_valid : PsiValid psiCode := by
  intro l r b C hC hb
  unfold psiCode
  generalize hc0 : r + 4 * ⌊(l / 2 - r + 2) / 4⌋ = c0
  generalize hcp : r + 4 * (-((r - b) / 4)) = cp
  generalize hcm : r + 4 * ((-b - r) / 4) = cm
  have hfl := Int.floor_le ((l / 2 - r + 2) / 4)
  have hlt := Int.lt_floor_add_one ((l / 2 - r + 2) / 4)
  have e0 : (c0 : ℝ) = r + 4 * (⌊(l / 2 - r + 2) / 4⌋ : ℝ) := by rw [← hc0]; push_cast; ring
  have h0a : (c0 : ℝ) ≤ l / 2 + 2 := by rw [e0]; linarith
  have h0b : l / 2 - 2 < (c0 : ℝ) := by rw [e0]; linarith
  have hcl : (C - c0) % 4 = 0 := by rw [← hc0]; omega
  -- every class point is no better than c0
  have key0 : l * C - (C : ℝ) ^ 2 ≤ l * c0 - (c0 : ℝ) ^ 2 := by
    by_cases h : C = c0
    · rw [h]
    · have h4 : 4 ≤ |C - c0| := by
        rcases abs_cases (C - c0) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
      have h4r : (4 : ℝ) ≤ |(C : ℝ) - c0| := by exact_mod_cast h4
      have hd : |(c0 : ℝ) - l / 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ht : |(C : ℝ) - c0| ≤ |(C : ℝ) - l / 2| + |(c0 : ℝ) - l / 2| := by
        have := abs_sub_le (C : ℝ) (l / 2) c0; rwa [abs_sub_comm (l / 2) (c0 : ℝ)] at this
      have h2 : 2 ≤ |(C : ℝ) - l / 2| := by linarith
      have hsq : (2 : ℝ) ^ 2 ≤ |(C : ℝ) - l / 2| ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      have hsq0 : |(c0 : ℝ) - l / 2| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs] at hsq hsq0
      nlinarith
  by_cases hf : b ≤ |c0|
  · rw [if_pos hf]; exact le_max_of_le_left key0
  · rw [if_neg hf]
    have hc0b := abs_lt.mp (lt_of_not_ge hf)
    rcases le_or_gt 0 C with hCp | hCn
    · have hCb : b ≤ C := by rw [abs_of_nonneg hCp] at hb; exact hb
      have hcpC : cp ≤ C := by rw [← hcp]; omega
      have hcp4 : c0 + 4 ≤ cp := by rw [← hcp]; omega
      have r1 : (cp : ℝ) ≤ C := by exact_mod_cast hcpC
      have r2 : ((c0 + 4 : ℤ) : ℝ) ≤ cp := by exact_mod_cast hcp4
      push_cast at r2
      have : l * C - (C : ℝ) ^ 2 ≤ l * cp - (cp : ℝ) ^ 2 := by nlinarith
      exact le_max_of_le_right (le_max_of_le_left this)
    · have hCb : C ≤ -b := by rw [abs_of_neg hCn] at hb; linarith
      have hcmC : C ≤ cm := by rw [← hcm]; omega
      have hcm4 : cm ≤ c0 - 4 := by rw [← hcm]; omega
      have r1 : (C : ℝ) ≤ cm := by exact_mod_cast hcmC
      have r2 : (cm : ℝ) ≤ ((c0 - 4 : ℤ) : ℝ) := by exact_mod_cast hcm4
      push_cast at r2
      have : l * C - (C : ℝ) ^ 2 ≤ l * cm - (cm : ℝ) ^ 2 := by nlinarith
      exact le_max_of_le_right (le_max_of_le_right this)

/-- The bit of a Boolean. -/
def bit (P : Bool) : ℤ := if P then 1 else 0

/-- The 2-state min-plus recursion: `dpv t P` is the least cost of the stages `0 .. t` ending in state `P` from
`P0`; a stage changes the state iff its free pair differs (`w true`). -/
noncomputable def dpv (w s : Bool → ℕ → ℝ) (P0 : Bool) : ℕ → Bool → ℝ
  | 0, P => w (xor P0 P) 0 + s P 0
  | t + 1, P => min (dpv w s P0 t false + w (xor false P) (t + 1)) (dpv w s P0 t true + w (xor true P) (t + 1))
      + s P (t + 1)

/-- The minimum over the chain of `H` stages. -/
noncomputable def dpMin (w s : Bool → ℕ → ℝ) (P0 : Bool) (H : ℕ) : ℝ :=
  if H = 0 then 0 else min (dpv w s P0 (H - 1) false) (dpv w s P0 (H - 1) true)

/-- The chain of a choice sequence `d`: `P_0 = P0`, `P_{t+1} = P_t xor d_t`. -/
def chain (P0 : Bool) (d : ℕ → Bool) : ℕ → Bool
  | 0 => P0
  | t + 1 => xor (chain P0 d t) (d t)

lemma dpv_le (w s : Bool → ℕ → ℝ) (P0 : Bool) (d : ℕ → Bool) (t : ℕ) :
    dpv w s P0 t (chain P0 d (t + 1)) ≤ ∑ i ∈ range (t + 1), (w (d i) i + s (chain P0 d (i + 1)) i) := by
  induction t with
  | zero =>
    simp only [dpv, chain, zero_add, range_one, sum_singleton]
    cases P0 <;> cases d 0 <;> simp
  | succ t ih =>
    rw [sum_range_succ]
    simp only [dpv]
    have hx : xor (chain P0 d (t + 1)) (chain P0 d (t + 1 + 1)) = d (t + 1) := by
      show xor (chain P0 d (t + 1)) (xor (chain P0 d (t + 1)) (d (t + 1))) = d (t + 1)
      cases chain P0 d (t + 1) <;> cases d (t + 1) <;> rfl
    have : min (dpv w s P0 t false + w (xor false (chain P0 d (t + 1 + 1))) (t + 1))
        (dpv w s P0 t true + w (xor true (chain P0 d (t + 1 + 1))) (t + 1)) ≤
        dpv w s P0 t (chain P0 d (t + 1)) + w (d (t + 1)) (t + 1) := by
      rw [← hx]; cases chain P0 d (t + 1)
      · exact min_le_left _ _
      · exact min_le_right _ _
    linarith

/-- **The recursion is a lower bound.** The minimum is at most the cost of any chain. -/
theorem dpMin_le (w s : Bool → ℕ → ℝ) (P0 : Bool) (d : ℕ → Bool) (H : ℕ) :
    dpMin w s P0 H ≤ ∑ i ∈ range H, (w (d i) i + s (chain P0 d (i + 1)) i) := by
  unfold dpMin
  split_ifs with h
  · simp [h]
  · obtain ⟨t, rfl⟩ : ∃ t, H = t + 1 := ⟨H - 1, by omega⟩
    have := dpv_le w s P0 d t
    simp only [add_tsub_cancel_right]
    cases hc : chain P0 d (t + 1) <;> rw [hc] at this
    · exact le_trans (min_le_left _ _) this
    · exact le_trans (min_le_right _ _) this

/-- `g_j = sum_k lambda_k coef_kj` over lags `1 .. N-1`. -/
noncomputable def gco (N m : ℕ) (u : ℕ → ℤ) (lam : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range (N - 1), lam (i + 1) * coef N m u (i + 1) j

/-- The parity `P_m` of the chain at the node, from the exact lag `N - m`. -/
def Pm (N m : ℕ) (u : ℕ → ℤ) : Bool := decide (((m : ℤ) - cfix N m u (N - m)) % 4 / 2 = 1)

/-- Stage `t` in state `P` (`P = P_{m+t+1}`): the lags `m + 1 + t` and `N - m - 1 - t` and the free-free parts of
lags `t + 1` and `F - 1 - t` (one of each when they coincide). -/
noncomputable def stage (N m : ℕ) (u : ℕ → ℤ) (lam : ℕ → ℝ) (b : ℕ → ℤ) (ψ : ℝ → ℤ → ℤ → ℝ)
    (P : Bool) (t : ℕ) : ℝ :=
  -ψ (lam (m + (t + 1))) ((N : ℤ) - (m + (t + 1) : ℕ) - 2 * bit P) (b (m + (t + 1)))
  - (if t + 1 = N - 2 * m - 1 - t then 0 else
      ψ (lam (N - m - 1 - t)) ((N : ℤ) - (N - m - 1 - t : ℕ) - 2 * bit P) (b (N - m - 1 - t)))
  + bonus (lam (t + 1)) (bit (xor P (Pm N m u))) ((N - 2 * m - (t + 1) : ℕ) : ℤ)
  + (if t + 1 = N - 2 * m - 1 - t then 0 else
      bonus (lam (N - 2 * m - 1 - t)) (bit (xor P (Pm N m u))) ((N - 2 * m - (N - 2 * m - 1 - t) : ℕ) : ℤ))

/-- The cost of free pair `t` when its two signs agree (`false`) or differ (`true`). -/
noncomputable def wpair (N m : ℕ) (u : ℕ → ℤ) (lam : ℕ → ℝ) (d : Bool) (t : ℕ) : ℝ :=
  -|gco N m u lam (m + t) + (if d then -1 else 1) * gco N m u lam (N - 1 - m - t)|

/-- The part of the certificate that does not depend on the chain. -/
noncomputable def outer (N m : ℕ) (u : ℕ → ℤ) (lam : ℕ → ℝ) (b : ℕ → ℤ) (ψ : ℝ → ℤ → ℤ → ℝ) : ℝ :=
  ∑ i ∈ range (N - 1), (lam (i + 1) * cfix N m u (i + 1) - |lam (i + 1)| * Qc N m (i + 1))
  - ∑ i ∈ range m, ψ (lam (i + 1)) ((N : ℤ) - cfix N m u (N - (i + 1))) (b (i + 1))
  - ∑ i ∈ range m, ψ (lam (N - m + i)) (cfix N m u (N - m + i)) (b (N - m + i))
  - (if (N - 2 * m) % 2 = 1 then |gco N m u lam (m + (N - 2 * m) / 2)| else 0)

/-- **The trellis value** of the node for multipliers `lam`, per-lag bounds `b` and conjugate `psi`. -/
noncomputable def trellis (N m : ℕ) (u : ℕ → ℤ) (lam : ℕ → ℝ) (b : ℕ → ℤ) (ψ : ℝ → ℤ → ℤ → ℝ) : ℝ :=
  outer N m u lam b ψ + dpMin (wpair N m u lam) (stage N m u lam b ψ) (Pm N m u) ((N - 2 * m) / 2)

/-- `P_m`, read from the exact lag `N - m`, is the parity of the chain at `m`. -/
lemma Pm_eq (hs : IsSign N s) (hA : Agree N m s u) (h2m : 2 * m ≤ N) : Pm N m u = decide (S N s m % 2 = 1) := by
  have hc := corr_far hA (k := m) le_rfl h2m
  have h1 := corr_class hs (k := N - m) (by omega)
  have h2 := S_pair (s := s) (N := N) (k := m) (by omega)
  rw [show N - (N - m) = m by omega, hc] at h1
  unfold Pm
  simp only [decide_eq_decide]
  omega

/-- The true chain: from `P_m`, the parity changes at free pair `t` iff its two signs differ. -/
lemma chain_eq (hs : IsSign N s) (hA : Agree N m s u) (hF : 2 * m + 2 ≤ N) {t : ℕ} (ht : t ≤ (N - 2 * m) / 2) :
    chain (Pm N m u) (fun t => decide (s (m + t) ≠ s (N - 1 - m - t))) t = decide (S N s (m + t) % 2 = 1) := by
  induction t with
  | zero => simp [chain, Pm_eq hs hA (by omega)]
  | succ t ih =>
    have ih' := ih (by omega)
    simp only [chain, ih']
    have hS : S N s (m + (t + 1)) = S N s (m + t) + zz s (m + t) + zz s (N - 1 - m - t) := by
      unfold S; rw [show m + (t + 1) = (m + t) + 1 by omega, sum_range_succ,
        show N - 1 - (m + t) = N - 1 - m - t by omega]; ring
    obtain ⟨e1, z1⟩ := zz_spec hs (i := m + t) (by omega)
    obtain ⟨e2, z2⟩ := zz_spec hs (i := N - 1 - m - t) (by omega)
    by_cases a : S N s (m + t) % 2 = 1 <;> by_cases c : s (m + t) = s (N - 1 - m - t) <;>
      simp [a, c] <;> omega

/-- **The trellis certificate.** For a node at depth `m` with at least two free signs, any multipliers, any
per-lag bounds `b_k <= |C_k|` and any valid conjugate `psi`, the trellis value is at most the energy of every
completion. -/
theorem trellis_le (hs : IsSign N s) (hA : Agree N m s u) (hF : 2 * m + 2 ≤ N) {lam : ℕ → ℝ} {b : ℕ → ℤ}
    {ψ : ℝ → ℤ → ℤ → ℝ} (hψ : PsiValid ψ) (hb : ∀ k, 1 ≤ k → k < N → b k ≤ |corr N s k|) :
    trellis N m u lam b ψ ≤ energy N s := by
  have h2m : 2 * m ≤ N := by omega
  -- the true choices and chain
  let d : ℕ → Bool := fun t => decide (s (m + t) ≠ s (N - 1 - m - t))
  let P : ℕ → Bool := fun t => decide (S N s (m + t) % 2 = 1)
  have fy : ∀ k, 1 ≤ k → k < N → ∀ r : ℤ, corr N s k % 4 = r % 4 →
      lam k * corr N s k - ψ (lam k) r (b k) ≤ (corr N s k : ℝ) ^ 2 := by
    intro k hk1 hk2 r hr; have := hψ (lam k) r (b k) (corr N s k) hr (hb k hk1 hk2); linarith
  -- (1) the energy, lag by lag: C_k^2 - lam_k C_k >= -psi_k
  have hE : (energy N s : ℝ) = ∑ i ∈ range (N - 1), ((corr N s (i + 1) : ℝ)) ^ 2 := by
    unfold energy; push_cast; rfl
  have hsplit := split3 hF (fun k => (corr N s k : ℝ) ^ 2 - lam k * corr N s k)
  beta_reduce at hsplit
  have hp1 : ∑ i ∈ range m, -ψ (lam (i + 1)) ((N : ℤ) - cfix N m u (N - (i + 1))) (b (i + 1)) ≤
      ∑ i ∈ range m, ((corr N s (i + 1) : ℝ) ^ 2 - lam (i + 1) * corr N s (i + 1)) := by
    apply sum_le_sum; intro i hi; rw [mem_range] at hi
    have hp := pair_mod_four hs (k := i + 1) (by omega)
    rw [corr_far hA (k := i + 1) (by omega) h2m] at hp
    have := fy (i + 1) (by omega) (by omega) ((N : ℤ) - cfix N m u (N - (i + 1))) (by omega)
    linarith
  have hp3 : ∑ i ∈ range m, -ψ (lam (N - m + i)) (cfix N m u (N - m + i)) (b (N - m + i)) ≤
      ∑ i ∈ range m, ((corr N s (N - m + i) : ℝ) ^ 2 - lam (N - m + i) * corr N s (N - m + i)) := by
    apply sum_le_sum; intro i hi; rw [mem_range] at hi
    have hc := corr_far hA (k := m - i) (by omega) h2m
    rw [show N - (m - i) = N - m + i by omega] at hc
    have := fy (N - m + i) (by omega) (by omega) (cfix N m u (N - m + i)) (by rw [hc])
    linarith
  have hcl1 : ∀ t < (N - 2 * m) / 2,
      corr N s (m + (t + 1)) % 4 = ((N : ℤ) - (m + (t + 1) : ℕ) - 2 * bit (P (t + 1))) % 4 := by
    intro t ht
    have h1 := corr_class hs (k := m + (t + 1)) (by omega)
    push_cast [Nat.cast_sub (show m + (t + 1) ≤ N by omega)] at h1 ⊢
    by_cases a : S N s (m + (t + 1)) % 2 = 1 <;> simp [P, bit, a] <;> omega
  have hcl2 : ∀ t < (N - 2 * m) / 2,
      corr N s (N - m - 1 - t) % 4 = ((N : ℤ) - (N - m - 1 - t : ℕ) - 2 * bit (P (t + 1))) % 4 := by
    intro t ht
    have h1 := corr_class hs (k := N - m - 1 - t) (by omega)
    have h2 := S_pair (s := s) (N := N) (k := m + (t + 1)) (by omega)
    rw [show N - (m + (t + 1)) = N - m - 1 - t by omega] at h2
    push_cast [Nat.cast_sub (show N - m - 1 - t ≤ N by omega)] at h1 ⊢
    by_cases a : S N s (m + (t + 1)) % 2 = 1 <;> simp [P, bit, a] <;> omega
  have hp2 : ∑ t ∈ range ((N - 2 * m) / 2),
      (-ψ (lam (m + (t + 1))) ((N : ℤ) - (m + (t + 1) : ℕ) - 2 * bit (P (t + 1))) (b (m + (t + 1)))
        - (if t + 1 = N - 2 * m - 1 - t then 0 else
          ψ (lam (N - m - 1 - t)) ((N : ℤ) - (N - m - 1 - t : ℕ) - 2 * bit (P (t + 1))) (b (N - m - 1 - t)))) ≤
      ∑ i ∈ range (N - 2 * m - 1), ((corr N s (m + (i + 1)) : ℝ) ^ 2 - lam (m + (i + 1)) * corr N s (m + (i + 1))) := by
    have hps := pair_sum (N - 2 * m) (fun x => ((corr N s (m + x) : ℝ) ^ 2 - lam (m + x) * corr N s (m + x)))
    beta_reduce at hps
    rw [hps]
    apply sum_le_sum; intro t ht; rw [mem_range] at ht
    rw [show m + (N - 2 * m - 1 - t) = N - m - 1 - t by omega]
    have a1 := fy (m + (t + 1)) (by omega) (by omega) _ (hcl1 t ht)
    split_ifs with hc
    · linarith
    · have a2 := fy (N - m - 1 - t) (by omega) (by omega) _ (hcl2 t ht)
      linarith
  -- (2) sum_k lam_k C_k = sum lam c + sum_j g_j F_j + sum lam q
  have hX : ∑ i ∈ range (N - 1), lam (i + 1) * (corr N s (i + 1) : ℝ) =
      ∑ i ∈ range (N - 1), lam (i + 1) * (cfix N m u (i + 1) : ℝ) +
      ∑ j ∈ range N, gco N m u lam j * (Ft N m s j : ℝ) +
      ∑ i ∈ range (N - 1), lam (i + 1) * (qff N m s (i + 1) : ℝ) := by
    have e : ∀ i ∈ range (N - 1), lam (i + 1) * (corr N s (i + 1) : ℝ) = lam (i + 1) * (cfix N m u (i + 1) : ℝ)
        + ∑ j ∈ range N, lam (i + 1) * (coef N m u (i + 1) j : ℝ) * (Ft N m s j : ℝ)
        + lam (i + 1) * (qff N m s (i + 1) : ℝ) := by
      intro i hi; rw [mem_range] at hi
      rw [decomp hA (k := i + 1) (by omega)]; push_cast
      rw [mul_add, mul_add, mul_sum]; congr 2; apply sum_congr rfl; intro j _; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib]
    congr 2
    unfold gco; rw [sum_comm]; apply sum_congr rfl; intro j _; rw [sum_mul]
  -- (3) the free-free parts: lam q >= -|lam| Qc, plus the class bonus on lags 1 .. F-1
  have hh0 : ∀ k, 0 ≤ lam k * (qff N m s k : ℝ) + |lam k| * (Qc N m k : ℝ) := by
    intro k
    have h := qff_le (m := m) hs k
    have h' : |(qff N m s k : ℝ)| ≤ (Qc N m k : ℝ) := by exact_mod_cast h
    have e := abs_mul (lam k) (qff N m s k : ℝ)
    have n := neg_abs_le (lam k * qff N m s k)
    have := mul_le_mul_of_nonneg_left h' (abs_nonneg (lam k))
    linarith
  have hbon : ∀ t < (N - 2 * m) / 2, ∀ v, (v = t + 1 ∨ v = N - 2 * m - 1 - t) →
      bonus (lam v) (bit (xor (P (t + 1)) (Pm N m u))) ((N - 2 * m - v : ℕ) : ℤ) ≤
        lam v * (qff N m s v : ℝ) + |lam v| * (Qc N m v : ℝ) := by
    intro t ht v hv
    have hqe := qff_eq (s := s) h2m (k := v) (by omega)
    have hcl := corr_class (sign_blk (m := m) hs) (k := v) (by omega)
    have hSb1 := S_blk (s := s) h2m (r := t + 1) (by omega)
    have hSb2 := S_blk (s := s) h2m (r := N - 2 * m - (t + 1)) (by omega)
    have hSp := S_pair (N := N - 2 * m) (s := blk m s) (k := t + 1) (by omega)
    have hQ := Qc_eq (N := N) (m := m) h2m v
    have hql := qff_le (m := m) hs v
    rw [hQ] at hql ⊢
    have hPm := Pm_eq hs hA h2m
    have key := bonus_le (lam v) (q := qff N m s v) (Q := ((N - 2 * m - v : ℕ) : ℤ))
      (d := bit (xor (P (t + 1)) (Pm N m u))) hql ?_
    · push_cast at key ⊢; linarith
    · rw [hqe, hPm]
      rcases hv with rfl | rfl
      · by_cases a : S N s (m + (t + 1)) % 2 = 1 <;> by_cases c : S N s m % 2 = 1 <;> simp [P, a, c, bit] <;> omega
      · rw [show N - 2 * m - 1 - t = N - 2 * m - (t + 1) by omega] at hcl ⊢
        by_cases a : S N s (m + (t + 1)) % 2 = 1 <;> by_cases c : S N s m % 2 = 1 <;> simp [P, a, c, bit] <;> omega
  have hQs : ∑ i ∈ range (N - 1), -(|lam (i + 1)| * (Qc N m (i + 1) : ℝ)) +
      ∑ t ∈ range ((N - 2 * m) / 2),
        (bonus (lam (t + 1)) (bit (xor (P (t + 1)) (Pm N m u))) ((N - 2 * m - (t + 1) : ℕ) : ℤ)
        + (if t + 1 = N - 2 * m - 1 - t then 0 else
          bonus (lam (N - 2 * m - 1 - t)) (bit (xor (P (t + 1)) (Pm N m u)))
            ((N - 2 * m - (N - 2 * m - 1 - t) : ℕ) : ℤ))) ≤
      ∑ i ∈ range (N - 1), lam (i + 1) * (qff N m s (i + 1) : ℝ) := by
    have e : ∑ i ∈ range (N - 1), lam (i + 1) * (qff N m s (i + 1) : ℝ) =
        ∑ i ∈ range (N - 1), -(|lam (i + 1)| * (Qc N m (i + 1) : ℝ)) + ∑ i ∈ range (N - 1),
          (lam (i + 1) * (qff N m s (i + 1) : ℝ) + |lam (i + 1)| * (Qc N m (i + 1) : ℝ)) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intros; ring
    have sub : ∑ i ∈ range (N - 2 * m - 1),
          (lam (i + 1) * (qff N m s (i + 1) : ℝ) + |lam (i + 1)| * (Qc N m (i + 1) : ℝ)) ≤
        ∑ i ∈ range (N - 1), (lam (i + 1) * (qff N m s (i + 1) : ℝ) + |lam (i + 1)| * (Qc N m (i + 1) : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun i _ _ => hh0 (i + 1))
    have hps := pair_sum (N - 2 * m) (fun k => lam k * (qff N m s k : ℝ) + |lam k| * (Qc N m k : ℝ))
    beta_reduce at hps
    have hb2 : ∑ t ∈ range ((N - 2 * m) / 2),
        (bonus (lam (t + 1)) (bit (xor (P (t + 1)) (Pm N m u))) ((N - 2 * m - (t + 1) : ℕ) : ℤ)
        + (if t + 1 = N - 2 * m - 1 - t then 0 else
          bonus (lam (N - 2 * m - 1 - t)) (bit (xor (P (t + 1)) (Pm N m u)))
            ((N - 2 * m - (N - 2 * m - 1 - t) : ℕ) : ℤ))) ≤
        ∑ t ∈ range ((N - 2 * m) / 2), ((lam (t + 1) * (qff N m s (t + 1) : ℝ) + |lam (t + 1)| * (Qc N m (t + 1) : ℝ))
          + if t + 1 = N - 2 * m - 1 - t then 0 else (lam (N - 2 * m - 1 - t) * (qff N m s (N - 2 * m - 1 - t) : ℝ)
            + |lam (N - 2 * m - 1 - t)| * (Qc N m (N - 2 * m - 1 - t) : ℝ))) := by
      apply sum_le_sum; intro t ht; rw [mem_range] at ht
      have a1 := hbon t ht (t + 1) (Or.inl rfl)
      split_ifs
      · linarith
      · have a2 := hbon t ht (N - 2 * m - 1 - t) (Or.inr rfl); linarith
    linarith
  -- (4) the free signs, in pairs
  have hG : ∑ t ∈ range ((N - 2 * m) / 2), wpair N m u lam (d t) t
      - (if (N - 2 * m) % 2 = 1 then |gco N m u lam (m + (N - 2 * m) / 2)| else 0) ≤
      ∑ j ∈ range N, gco N m u lam j * (Ft N m s j : ℝ) := by
    have e1 : ∑ j ∈ range N, gco N m u lam j * (Ft N m s j : ℝ) =
        ∑ j ∈ range (N - 2 * m), gco N m u lam (m + j) * (s (m + j) : ℝ) := by
      have h1 := sum_range_add (fun j => gco N m u lam j * (Ft N m s j : ℝ)) (m + (N - 2 * m)) m
      have h2 := sum_range_add (fun j => gco N m u lam j * (Ft N m s j : ℝ)) m (N - 2 * m)
      rw [show m + (N - 2 * m) + m = N by omega] at h1
      rw [h1, h2]
      have z1 : ∑ j ∈ range m, gco N m u lam j * (Ft N m s j : ℝ) = 0 := by
        apply sum_eq_zero; intro j hj; rw [mem_range] at hj; simp [Ft, IsFree, show ¬ m ≤ j by omega]
      have z3 : ∑ j ∈ range m, gco N m u lam (m + (N - 2 * m) + j) * (Ft N m s (m + (N - 2 * m) + j) : ℝ) = 0 := by
        apply sum_eq_zero; intro j hj; simp [Ft, IsFree]; intro _ h; omega
      rw [z1, z3, zero_add, add_zero]
      apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      have f1 : IsFree N m (m + j) := by unfold IsFree; omega
      simp [Ft, f1]
    rw [e1, pair_sum0 (N - 2 * m) (fun j => gco N m u lam (m + j) * (s (m + j) : ℝ))]
    have hpair : ∀ t ∈ range ((N - 2 * m) / 2), wpair N m u lam (d t) t ≤
        gco N m u lam (m + t) * (s (m + t) : ℝ) +
          gco N m u lam (m + (N - 2 * m - 1 - t)) * (s (m + (N - 2 * m - 1 - t)) : ℝ) := by
      intro t ht; rw [mem_range] at ht
      rw [show m + (N - 2 * m - 1 - t) = N - 1 - m - t by omega]
      have a := abs_le.mp (le_refl |gco N m u lam (m + t) + 1 * gco N m u lam (N - 1 - m - t)|)
      have c := abs_le.mp (le_refl |gco N m u lam (m + t) + -1 * gco N m u lam (N - 1 - m - t)|)
      unfold wpair
      rcases hs (m + t) (by omega) with h1 | h1 <;> rcases hs (N - 1 - m - t) (by omega) with h2 | h2 <;>
        simp only [d, h1, h2] <;> norm_num at a c ⊢ <;> linarith
    have hmid : -(if (N - 2 * m) % 2 = 1 then |gco N m u lam (m + (N - 2 * m) / 2)| else 0) ≤
        (if (N - 2 * m) % 2 = 1 then gco N m u lam (m + (N - 2 * m) / 2) * (s (m + (N - 2 * m) / 2) : ℝ) else 0) := by
      split_ifs
      · have a := abs_le.mp (le_refl |gco N m u lam (m + (N - 2 * m) / 2)|)
        rcases hs (m + (N - 2 * m) / 2) (by omega) with h | h <;> rw [h] <;> push_cast <;> linarith
      · simp
    have := sum_le_sum hpair
    beta_reduce
    linarith
  -- (5) the chain and the recursion
  have hdp := dpMin_le (wpair N m u lam) (stage N m u lam b ψ) (Pm N m u) d ((N - 2 * m) / 2)
  have hst : ∑ i ∈ range ((N - 2 * m) / 2),
      (wpair N m u lam (d i) i + stage N m u lam b ψ (chain (Pm N m u) d (i + 1)) i) =
      ∑ t ∈ range ((N - 2 * m) / 2), wpair N m u lam (d t) t +
      ∑ t ∈ range ((N - 2 * m) / 2),
        (-ψ (lam (m + (t + 1))) ((N : ℤ) - (m + (t + 1) : ℕ) - 2 * bit (P (t + 1))) (b (m + (t + 1)))
          - (if t + 1 = N - 2 * m - 1 - t then 0 else
            ψ (lam (N - m - 1 - t)) ((N : ℤ) - (N - m - 1 - t : ℕ) - 2 * bit (P (t + 1))) (b (N - m - 1 - t)))) +
      ∑ t ∈ range ((N - 2 * m) / 2),
        (bonus (lam (t + 1)) (bit (xor (P (t + 1)) (Pm N m u))) ((N - 2 * m - (t + 1) : ℕ) : ℤ)
        + (if t + 1 = N - 2 * m - 1 - t then 0 else
          bonus (lam (N - 2 * m - 1 - t)) (bit (xor (P (t + 1)) (Pm N m u)))
            ((N - 2 * m - (N - 2 * m - 1 - t) : ℕ) : ℤ))) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro t ht; rw [mem_range] at ht
    rw [chain_eq hs hA hF (t := t + 1) (by omega)]
    unfold stage; ring
  have hsub : ∑ i ∈ range (N - 1), (((corr N s (i + 1) : ℝ)) ^ 2 - lam (i + 1) * corr N s (i + 1)) =
      ∑ i ∈ range (N - 1), ((corr N s (i + 1) : ℝ)) ^ 2 - ∑ i ∈ range (N - 1), lam (i + 1) * (corr N s (i + 1) : ℝ) :=
    sum_sub_distrib _ _
  have hlin : ∑ i ∈ range (N - 1), (lam (i + 1) * (cfix N m u (i + 1) : ℝ) - |lam (i + 1)| * (Qc N m (i + 1) : ℝ)) =
      ∑ i ∈ range (N - 1), lam (i + 1) * (cfix N m u (i + 1) : ℝ) +
      ∑ i ∈ range (N - 1), -(|lam (i + 1)| * (Qc N m (i + 1) : ℝ)) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intros; ring
  have hneg1 := sum_neg_distrib (s := range m) (f := fun i => ψ (lam (i + 1)) ((N : ℤ) - cfix N m u (N - (i + 1))) (b (i + 1)))
  have hneg3 := sum_neg_distrib (s := range m) (f := fun i => ψ (lam (N - m + i)) (cfix N m u (N - m + i)) (b (N - m + i)))
  unfold trellis outer
  rw [hE]
  linarith

end Labs.Gen
