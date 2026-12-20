module

public import Mathlib

/-
Challenge statements for low autocorrelation binary sequences (LABS):
skew-symmetric and general autocorrelation/energy congruences, the parity energy floors and their
equality cases in one and two dimensions (the Barker array theorem), Fenchel-Young lag bounds,
and the Fenchel-dual box and free-product transfer (MB) branch-and-bound certificates.

All statements use only Mathlib types and definitions.
-/

@[expose] public section

open Finset

namespace LabsChallenge

/-- Aperiodic autocorrelation of `s` (length `N`) at lag `k`: `C_k = ∑_{i < N - k} s_i s_{i+k}`. -/
def corr (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range (N - k), s i * s (i + k)

/-- Energy (merit-factor numerator) `E = ∑_{k=1}^{N-1} C_k^2`. -/
def energy (N : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ k ∈ range (N - 1), corr N s (k + 1) ^ 2

/-- `s` is a ±1 sequence on `0 .. N - 1`. -/
def IsSign (N : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ i < N, s i = 1 ∨ s i = -1

/-- Sum of `s` over the even positions below `N`. -/
def sumEven (N : ℕ) (s : ℕ → ℤ) : ℤ := ∑ i ∈ range N, if i % 2 = 0 then s i else 0

/-- Sum of `s` over the odd positions below `N`. -/
def sumOdd (N : ℕ) (s : ℕ → ℤ) : ℤ := ∑ i ∈ range N, if i % 2 = 1 then s i else 0


/-- Skew symmetry about center `c` (length `2c + 1`): `s (c + j) = (-1)^j s (c - j)` for `j ≤ c`. -/
def IsSkew (c : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ j ≤ c, s (c + j) = (-1) ^ j * s (c - j)

/-- Per-lag penalty `phi(x) = max(|x| - Q, b)^2`. -/
noncomputable def phi (Q b x : ℝ) : ℝ :=
  max (|x| - Q) b ^ 2

/-- For `b ≥ 0` and `Q + b ≥ 0`, this is the convex conjugate `sup_x (l x - phi Q b x)` of `phi Q b`;
for other parameters it is used only through the Fenchel-Young bound `young`. -/
noncomputable def phiStar (Q b l : ℝ) : ℝ :=
  if |l| ≤ 2 * b then |l| * (Q + b) - b ^ 2 else |l| * Q + l ^ 2 / 4

/-- Sign function `sgn(x) = 1` for `x ≥ 0`, `-1` for `x < 0`. -/
noncomputable def sgn (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- The `s × t` array `a` (rows `i < s`, columns `j < t`) extended by zero to integer indices. -/
def arrayExt (s t : ℕ) (a : ℕ → ℕ → ℤ) (i j : ℤ) : ℤ :=
  if 0 ≤ i ∧ i < s ∧ 0 ≤ j ∧ j < t then a i.toNat j.toNat else 0

/-- Two-dimensional aperiodic autocorrelation `C(u, v) = ∑_{i,j} a_{i,j} a_{i+u, j+v}`. -/
def arrayCorr (s t : ℕ) (a : ℕ → ℕ → ℤ) (u v : ℤ) : ℤ :=
  ∑ i ∈ range s, ∑ j ∈ range t, arrayExt s t a i j * arrayExt s t a (i + u) (j + v)

/-- `a` is a ±1 array of size `s × t`. -/
def IsBinaryArray (s t : ℕ) (a : ℕ → ℕ → ℤ) : Prop :=
  ∀ i < s, ∀ j < t, a i j = 1 ∨ a i j = -1

/-- A Barker array: a ±1 array whose off-peak aperiodic autocorrelations all have absolute value at
most one. -/
def IsBarkerArray (s t : ℕ) (a : ℕ → ℕ → ℤ) : Prop :=
  IsBinaryArray s t a ∧
    ∀ u v : ℤ, |u| < s → |v| < t → (u, v) ≠ (0, 0) → |arrayCorr s t a u v| ≤ 1

/-- Energy of an array: the sum of the squared off-peak correlations over all shifts. -/
def arrayEnergy (s t : ℕ) (a : ℕ → ℕ → ℤ) : ℤ :=
  ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t,
    if (u, v) = (0, 0) then 0 else arrayCorr s t a u v ^ 2

/-- Every odd-lag autocorrelation of a skew-symmetric sequence of length `2c + 1` vanishes. -/
theorem corr_odd_eq_zero {c : ℕ} {s : ℕ → ℤ} (h : IsSkew c s) {k : ℕ} (hk : Odd k) :
    corr (2 * c + 1) s k = 0 := by
  sorry

/-- Every even-lag autocorrelation of a skew-symmetric ±1 sequence of length `2c + 1` satisfies
`C_k ≡ 2c + 1 (mod 4)`. -/
theorem corr_even_mod_four {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) {k : ℕ}
    (hk : Even k) (hk2 : k ≤ 2 * c) :
    corr (2 * c + 1) s k % 4 = (2 * c + 1 : ℤ) % 4 := by
  sorry

/-- **Lag parity.** For a sign sequence, `C_k ≡ N - k (mod 2)` for `k ≤ N`. -/
theorem corr_mod_two {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) {k : ℕ} (hk : k ≤ N) :
    corr N s k % 2 = ((N - k : ℕ) : ℤ) % 2 := by
  sorry

/-- **The pair congruence** behind the node pair bound of the record searches: `C_k + C_{N-k} ≡ N (mod 4)` for
`k ≤ N`. With `C_k` in a known range of fixed parity at a search node, it bounds `C_k² + C_{N-k}²` below by the
least `a² + b²` over the two ranges with `a + b ≡ N (mod 4)`. -/
theorem pair_mod_four {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) {k : ℕ} (hk : k ≤ N) :
    (corr N s k + corr N s (N - k)) % 4 = (N : ℤ) % 4 := by
  sorry

/-- Energy of a skew-symmetric ±1 sequence of length `2c + 1` satisfies `E ≡ c (mod 8)`. -/
theorem energy_skew_mod_eight {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    energy (2 * c + 1) s % 8 = (c : ℤ) % 8 := by
  sorry

/-- Energy of any ±1 sequence of length `N` satisfies `E ≡ ⌊N / 2⌋ (mod 4)`. -/
theorem energy_mod_four {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) :
    energy N s % 4 = ((N / 2 : ℕ) : ℤ) % 4 := by
  sorry

/-- Energy of any ±1 sequence of length `N ≡ 2 (mod 4)` satisfies `E ≡ 3N/2 - 2 (mod 8)`. -/
theorem energy_mod_eight {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 4 = 2) :
    energy N s % 8 = ((3 * N / 2 - 2 : ℕ) : ℤ) % 8 := by
  sorry

/-- **The energy modulo 8, every even length.** With `S₀`, `S₁` the sums of `s` over the even and the odd
positions, `E ≡ N/2 - N + S₀² + S₁² (mod 8)`. -/
theorem energy_mod_eight_even {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 2 = 0) :
    energy N s % 8 = (((N / 2 : ℕ) : ℤ) - N + sumEven N s ^ 2 + sumOdd N s ^ 2) % 8 := by
  sorry

/-- **The energy modulo 8, every odd length.** `E ≡ (N - 1)/2 + 2 S₀ S₁ (mod 8)`. -/
theorem energy_mod_eight_odd {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 2 = 1) :
    energy N s % 8 = (((N / 2 : ℕ) : ℤ) + 2 * sumEven N s * sumOdd N s) % 8 := by
  sorry

/-- At `N = 67` the class of `E` modulo 8 is `1` when `S₀ ≡ 0 (mod 4)` and `5` when `S₀ ≡ 2 (mod 4)`. -/
theorem energy_class_67 {s : ℕ → ℤ} (hs : IsSign 67 s) :
    (sumEven 67 s % 4 = 0 → energy 67 s % 8 = 1) ∧ (sumEven 67 s % 4 = 2 → energy 67 s % 8 = 5) := by
  sorry

/-- **The energy modulo 16, every odd length.** With `n₀ = (N + 1)/2` and `n₁ = (N - 1)/2` the numbers of even
and odd positions, `E(s) ≡ E(1) + (S₀² - n₀²) + (S₁² - n₁²) + 2 (N - 3) (n₁ - S₁) (mod 16)`: modulo 16 the energy
of an odd-length ±1 sequence depends only on `S₀` and `S₁`. -/
theorem energy_mod_sixteen_odd {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 2 = 1) :
    (16 : ℤ) ∣ energy N s - energy N (fun _ => 1) -
      (sumEven N s ^ 2 - (((N + 1) / 2 : ℕ) : ℤ) ^ 2) - (sumOdd N s ^ 2 - ((N / 2 : ℕ) : ℤ) ^ 2) -
      2 * ((N : ℤ) - 3) * (((N / 2 : ℕ) : ℤ) - sumOdd N s) := by
  sorry

/-- At `N = 67`, `E ≡ S₀² + S₁² (mod 16)`. -/
theorem energy_mod_sixteen_67 {s : ℕ → ℤ} (hs : IsSign 67 s) :
    energy 67 s % 16 = (sumEven 67 s ^ 2 + sumOdd 67 s ^ 2) % 16 := by
  sorry

/-- **Skew-symmetric, `N ≡ 1 (mod 4)`: the energy modulo 16 depends only on the sum.** For `c` even the odd
positions cancel in pairs, and `E ≡ E(1) + S² - (c + 1)² - c² + 2 (2c - 2) c (mod 16)` with `S = ∑ s_i`. -/
theorem energy_mod_sixteen_skew {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s)
    (hc : c % 2 = 0) :
    (16 : ℤ) ∣ energy (2 * c + 1) s - energy (2 * c + 1) (fun _ => 1) -
      ((∑ i ∈ range (2 * c + 1), s i) ^ 2 - ((c + 1 : ℕ) : ℤ) ^ 2) + ((c : ℕ) : ℤ) ^ 2 -
      2 * (2 * (c : ℤ) - 2) * (c : ℤ) := by
  sorry

/-- At `N = 121` against the record 844: `E ≤ 828` if `S ≡ ±1 (mod 8)`, `E ≤ 836` if `S ≡ ±3 (mod 8)`. -/
theorem skew121_cut {s : ℕ → ℤ} (hs : IsSign 121 s) (h : IsSkew 60 s) (hE : energy 121 s < 844) :
    ((∑ i ∈ range 121, s i) % 8 = 1 ∨ (∑ i ∈ range 121, s i) % 8 = 7 → energy 121 s ≤ 828) ∧
    ((∑ i ∈ range 121, s i) % 8 = 3 ∨ (∑ i ∈ range 121, s i) % 8 = 5 → energy 121 s ≤ 836) := by
  sorry

/-- At `N = 125` against the record 846: `E ≤ 838` if `S ≡ ±1 (mod 8)`, `E ≤ 830` if `S ≡ ±3 (mod 8)`. -/
theorem skew125_cut {s : ℕ → ℤ} (hs : IsSign 125 s) (h : IsSkew 62 s) (hE : energy 125 s < 846) :
    ((∑ i ∈ range 125, s i) % 8 = 1 ∨ (∑ i ∈ range 125, s i) % 8 = 7 → energy 125 s ≤ 838) ∧
    ((∑ i ∈ range 125, s i) % 8 = 3 ∨ (∑ i ∈ range 125, s i) % 8 = 5 → energy 125 s ≤ 830) := by
  sorry

/-- The residue of the skew-symmetric energy modulo 32: `3S² + 5c - 3` for `c` even, `S² + c - 1` for `c` odd. -/
def skewRes (c : ℕ) (S : ℤ) : ℤ := if c % 2 = 0 then 3 * S ^ 2 + 5 * c - 3 else S ^ 2 + c - 1

/-- **Skew-symmetric sequences modulo 32.** A skew-symmetric sign sequence of length `2c + 1` with sum `S` has
energy `≡ 3S² + 5c - 3` (`c` even) or `≡ S² + c - 1` (`c` odd) modulo 32. -/
theorem energy_mod_thirtytwo_skew (c : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    (32 : ℤ) ∣ energy (2 * c + 1) s - skewRes c (∑ i ∈ range (2 * c + 1), s i) := by
  sorry

/-- At `N = 121` against 844, by `S mod 16`: `E ≤ 812, 836, 820, 828` for `S ≡ ±1, ±3, ±5, ±7`. -/
theorem skew121_cut32 {s : ℕ → ℤ} (hs : IsSign 121 s) (h : IsSkew 60 s) (hE : energy 121 s < 844) :
    ((∑ i ∈ range 121, s i) % 16 = 1 ∨ (∑ i ∈ range 121, s i) % 16 = 15 → energy 121 s ≤ 812) ∧
    ((∑ i ∈ range 121, s i) % 16 = 3 ∨ (∑ i ∈ range 121, s i) % 16 = 13 → energy 121 s ≤ 836) ∧
    ((∑ i ∈ range 121, s i) % 16 = 5 ∨ (∑ i ∈ range 121, s i) % 16 = 11 → energy 121 s ≤ 820) ∧
    ((∑ i ∈ range 121, s i) % 16 = 7 ∨ (∑ i ∈ range 121, s i) % 16 = 9 → energy 121 s ≤ 828) := by
  sorry

/-- At `N = 125` against 846, by `S mod 16`: `E ≤ 822, 814, 830, 838` for `S ≡ ±1, ±3, ±5, ±7`. -/
theorem skew125_cut32 {s : ℕ → ℤ} (hs : IsSign 125 s) (h : IsSkew 62 s) (hE : energy 125 s < 846) :
    ((∑ i ∈ range 125, s i) % 16 = 1 ∨ (∑ i ∈ range 125, s i) % 16 = 15 → energy 125 s ≤ 822) ∧
    ((∑ i ∈ range 125, s i) % 16 = 3 ∨ (∑ i ∈ range 125, s i) % 16 = 13 → energy 125 s ≤ 814) ∧
    ((∑ i ∈ range 125, s i) % 16 = 5 ∨ (∑ i ∈ range 125, s i) % 16 = 11 → energy 125 s ≤ 830) ∧
    ((∑ i ∈ range 125, s i) % 16 = 7 ∨ (∑ i ∈ range 125, s i) % 16 = 9 → energy 125 s ≤ 838) := by
  sorry

/-- The residue `r = ±1` of `2c + 1` modulo 4. -/
def skewR (c : ℕ) : ℤ := if c % 2 = 0 then 1 else -1

/-- The quarter-offset `m = (x - r) / 4`. -/
def quarter (r x : ℤ) : ℤ := (x - r) / 4

/-- **The skew energy, exactly.** For a skew-symmetric sign sequence of length `2c + 1`, with `r = ±1 ≡ 2c + 1
(mod 4)` and `m_j = (C_{2j+2} - r) / 4`: `E = 2 r ∑_k C_k - c + 16 ∑_j m_j²`. -/
theorem energy_skew_squares (c : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    energy (2 * c + 1) s = 2 * skewR c * ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c +
      16 * ∑ j ∈ range c, quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) ^ 2 := by
  sorry

/-- **The skew energy modulo 64**: `E ≡ 2 r ∑_k C_k - c + 16 · #{j < c : m_j odd} (mod 64)`. -/
theorem energy_skew_mod_sixtyfour (c : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    (64 : ℤ) ∣ energy (2 * c + 1) s - (2 * skewR c * ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c +
      16 * ((range c).filter fun j ↦ quarter (skewR c) (corr (2 * c + 1) s (2 * j + 2)) % 2 = 1).card) := by
  sorry

/-- **The sum of all correlations.** `2 ∑_{k=1}^{N} C_k = S² - ∑ s_i²` for any sequence. -/
theorem two_sum_corr (N : ℕ) (s : ℕ → ℤ) :
    2 * ∑ k ∈ range N, corr N s (k + 1) = (∑ i ∈ range N, s i) ^ 2 - ∑ i ∈ range N, s i ^ 2 := by
  sorry

/-- **The integer floor in terms of the sum `S`.** For a skew-symmetric sign sequence of length `N = 2c + 1`,
`2 E ≥ 2 r (S² - N) - 2c + 4 |S² - N - 2 c r|`, with `r = ±1 ≡ N (mod 4)`. -/
theorem energy_skew_floor_sum (c : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    2 * skewR c * ((∑ i ∈ range (2 * c + 1), s i) ^ 2 - (2 * c + 1)) - 2 * c +
      4 * |(∑ i ∈ range (2 * c + 1), s i) ^ 2 - (2 * c + 1) - 2 * c * skewR c| ≤
        2 * energy (2 * c + 1) s := by
  sorry

/-- **The record cut**: a skew-symmetric sequence of length 121 with energy below 844 has `|S| < 23` (so `|S| ≤ 21`, `S` being odd). -/
theorem skew121_sum_le {s : ℕ → ℤ} (hs : IsSign 121 s) (h : IsSkew 60 s) (hE : energy 121 s < 844) :
    |∑ i ∈ range 121, s i| < 23 := by
  sorry

/-- **The record cut**: a skew-symmetric sequence of length 125 with energy below 846 has `|S| < 23` (so `|S| ≤ 21`, `S` being odd). -/
theorem skew125_sum_le {s : ℕ → ℤ} (hs : IsSign 125 s) (h : IsSkew 62 s) (hE : energy 125 s < 846) :
    |∑ i ∈ range 125, s i| < 23 := by
  sorry

/-- **The balanced integer floor.** For every `q ≥ 0`, with `T = ∑_k C_k`,
`E ≥ 2 r T - c + 4 (2q + 1) |T - c r| - 16 c q (q + 1)`; `q = 0` is `energy_skew_floor`, and
`q = ⌊|T - c r| / (4c)⌋` gives the least `∑ m²` over integers with the given sum. -/
theorem energy_skew_floor_balanced (c q : ℕ) {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (h : IsSkew c s) :
    2 * skewR c * ∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c +
      4 * (2 * q + 1) * |∑ k ∈ range (2 * c), corr (2 * c + 1) s (k + 1) - c * skewR c| -
        16 * c * q * (q + 1) ≤ energy (2 * c + 1) s := by
  sorry

/-- The mirror-pair positions of a length-`N` sequence: `i' = min(i, N - 1 - i)` with
`i' + [N/2 even] ≡ 1` or `2 (mod 4)`. -/
def mirrorPos (N i : ℕ) : Prop :=
  (min i (N - 1 - i) + (N / 2 + 1) % 2) % 4 = 1 ∨ (min i (N - 1 - i) + (N / 2 + 1) % 2) % 4 = 2

instance (N i : ℕ) : Decidable (mirrorPos N i) := by unfold mirrorPos; infer_instance

/-- The product of `s` over the mirror-pair positions. -/
def mirrorProd (N : ℕ) (s : ℕ → ℤ) : ℤ := ∏ i ∈ (range N).filter (mirrorPos N), s i

/-- **The energy modulo 16, every even length.** With `m = N/2` and `P` the product of `s` over the
mirror-pair positions, `E(s) ≡ E(1) + (S₀² - m²) + (S₁² - m²) + 4 (1 - P) (mod 16)`. -/
theorem energy_mod_sixteen_even {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 2 = 0) :
    (16 : ℤ) ∣ energy N s - energy N (fun _ => 1) - (sumEven N s ^ 2 - ((N / 2 : ℕ) : ℤ) ^ 2) -
      (sumOdd N s ^ 2 - ((N / 2 : ℕ) : ℤ) ^ 2) - 4 * (1 - mirrorProd N s) := by
  sorry

/-- At `N = 70`, `E ≡ S₀² + S₁² + 5 + 4 (1 - P) (mod 16)`. -/
theorem energy_mod_sixteen_70 {s : ℕ → ℤ} (hs : IsSign 70 s) :
    energy 70 s % 16 = (sumEven 70 s ^ 2 + sumOdd 70 s ^ 2 + 5 + 4 * (1 - mirrorProd 70 s)) % 16 := by
  sorry

/-- Fenchel-Young inequality for `phi` and `phiStar`. -/
theorem young (Q b x l : ℝ) (hb : 0 ≤ b) :
    l * x - phiStar Q b l ≤ phi Q b x := by
  sorry

/-- Fenchel-dual box certificate: for any multipliers `lam`, any completion with `|s_j| ≤ 1`,
`|C_t - (xc_t + ∑_j A_{tj} s_j)| ≤ Q_t`, and `b_t ≤ |C_t|` has energy at least the dual value. -/
theorem box_dual_certificate {T F : Type*} [Fintype T] [Fintype F]
    (xc Q b lam : T → ℝ) (A : T → F → ℝ) (s : F → ℝ) (C : T → ℝ)
    (hb0 : ∀ t, 0 ≤ b t) (hs : ∀ j, |s j| ≤ 1)
    (hQ : ∀ t, |C t - (xc t + ∑ j, A t j * s j)| ≤ Q t) (hb : ∀ t, b t ≤ |C t|) :
    ∑ t, (lam t * xc t - phiStar (Q t) (b t) (lam t)) - ∑ j, |∑ t, lam t * A t j| ≤ ∑ t, C t ^ 2 := by
  sorry

/-- Free-product transfer (MB) certificate: for any ±1 free signs `s`, multipliers `lam`, and
edge transfers `nu` with `|nu t e| ≤ |lam t|`, the transferred dual bounds `∑_t C_t^2`. -/
theorem mb_dual_certificate {T F : Type*} [Fintype T] [Fintype F] [DecidableEq F]
    (xc b lam : T → ℝ) (A : T → F → ℝ) (E : T → Finset (F × F))
    (nu : T → F × F → ℝ) (s : F → ℝ) (C : T → ℝ)
    (hb0 : ∀ t, 0 ≤ b t) (hnu : ∀ t, ∀ e ∈ E t, |nu t e| ≤ |lam t|)
    (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hC : ∀ t, C t = xc t + ∑ j, A t j * s j + ∑ e ∈ E t, s e.1 * s e.2)
    (hb : ∀ t, b t ≤ |C t|) :
    ∑ t, (lam t * xc t - |lam t| * (#(E t) : ℝ) - phiStar 0 (b t) (lam t))
      - ∑ j, |(∑ t, lam t * A t j) +
          ∑ t, ∑ e ∈ E t, nu t e * ((if e.1 = j then 1 else 0) + sgn (lam t) * (if e.2 = j then 1 else 0))|
      ≤ ∑ t, C t ^ 2 := by
  sorry

/-- The parity floor: `E ≥ ⌊N/2⌋` for every ±1 sequence of length `N`. -/
theorem energy_ge_half {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) :
    ((N / 2 : ℕ) : ℤ) ≤ energy N s := by
  sorry

/-- Equality in the parity floor holds exactly for Barker sequences. -/
theorem energy_eq_half_iff {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) :
    energy N s = ((N / 2 : ℕ) : ℤ) ↔ ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1 := by
  sorry

/-- For `N ≡ 2 (mod 4)`, `E ≥ (3N - 4)/2` for every ±1 sequence of length `N`. -/
theorem energy_ge_of_two_mod_four {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 4 = 2) :
    ((3 * N / 2 - 2 : ℕ) : ℤ) ≤ energy N s := by
  sorry

/-- The bound `(3N - 4)/2` is attained at `N = 2, 6, 10, 14, 18`. -/
theorem two_mod_four_floor_attained (N : ℕ) (hN : N = 2 ∨ N = 6 ∨ N = 10 ∨ N = 14 ∨ N = 18) :
    ∃ s : ℕ → ℤ, IsSign N s ∧ energy N s = ((3 * N / 2 - 2 : ℕ) : ℤ) := by
  sorry

/-- **The Barker array theorem** (conjectured by Alquaddoomi and Scholtz, proved by Davis, Jedwab
and Smith): an `s × t` Barker array with `s, t > 1` is `2 × 2`. -/
theorem barker_array {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 1 < s) (ht : 1 < t) (ha : IsBarkerArray s t a) :
    s = 2 ∧ t = 2 := by
  sorry

/-- A `2 × 2` Barker array exists. -/
theorem barker_array_two_two : ∃ a : ℕ → ℕ → ℤ, IsBarkerArray 2 2 a := by
  sorry

/-- The two-dimensional parity floor: `E ≥ st - (st mod 2)` for every ±1 array of size `s × t`. -/
theorem arrayEnergy_ge {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 0 < s) (ht : 0 < t) (hb : IsBinaryArray s t a) :
    (s * t : ℤ) - (s * t) % 2 ≤ arrayEnergy s t a := by
  sorry

/-- Equality in the two-dimensional floor holds exactly for Barker arrays. -/
theorem arrayEnergy_eq_iff {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 0 < s) (ht : 0 < t)
    (hb : IsBinaryArray s t a) :
    arrayEnergy s t a = (s * t : ℤ) - (s * t) % 2 ↔ IsBarkerArray s t a := by
  sorry

/-- For `s, t > 1`, every ±1 array of size `s × t` other than `2 × 2` has
`E ≥ st - (st mod 2) + 4`. -/
theorem arrayEnergy_ge_add_four {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 1 < s) (ht : 1 < t)
    (h22 : ¬ (s = 2 ∧ t = 2)) (hb : IsBinaryArray s t a) :
    (s * t : ℤ) - (s * t) % 2 + 4 ≤ arrayEnergy s t a := by
  sorry

/-- **The energy of a binary array modulo 16, from four sums.** For an `s × t` ±1 array, `E/2 (mod 8)` is
a function of the sums of `a_{ij}`, `(-1)^i a_{ij}`, `(-1)^j a_{ij}` and `(-1)^{i+j} a_{ij}`: with `O` the
number of nonzero lags `(u, v)` whose overlap `(s - |u|)(t - |v|)` is odd,
`2E ≡ 2O + 3(S² - st) + (-1)^s (S_r² - st) + (-1)^t (S_c² - st) - (-1)^(s+t) (S_rc² - st) (mod 32)`. -/
theorem arrayEnergy_mod_thirtytwo {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 0 < s) (ht : 0 < t)
    (hb : IsBinaryArray s t a) :
    2 * arrayEnergy s t a ≡
      2 * ((Ioo (-(s : ℤ)) s ×ˢ Ioo (-(t : ℤ)) t).filter
          (fun x => x ≠ (0, 0) ∧ Odd (((s : ℤ) - |x.1|) * ((t : ℤ) - |x.2|)))).card +
        3 * ((∑ i ∈ range s, ∑ j ∈ range t, a i j) ^ 2 - s * t) +
        (-1) ^ s * ((∑ i ∈ range s, ∑ j ∈ range t, (-1) ^ i * a i j) ^ 2 - s * t) +
        (-1) ^ t * ((∑ i ∈ range s, ∑ j ∈ range t, (-1) ^ j * a i j) ^ 2 - s * t) -
        (-1) ^ (s + t) * ((∑ i ∈ range s, ∑ j ∈ range t, (-1) ^ (i + j) * a i j) ^ 2 - s * t) [ZMOD 32] := by
  sorry

/-! ### Barker sequences of odd length -/

/-- **Odd Barker lengths** (Turyn and Storer, 1961). A Barker sequence of odd length `N` (every
`|C_k| ≤ 1` for `0 < k < N`) has `N ∈ {1, 3, 5, 7, 11, 13}`. -/
theorem barker_odd {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) (hN : Odd N)
    (hb : ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1) :
    N = 1 ∨ N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 11 ∨ N = 13 := by
  sorry

/-- **Odd Barker sequences are skew-symmetric** (Turyn and Storer, 1961). A Barker sequence of length
`2c + 1` satisfies `s (c + j) = (-1)^j s (c - j)` for every `j ≤ c`. -/
theorem barker_skew {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s)
    (hb : ∀ k, 1 ≤ k → k < 2 * c + 1 → |corr (2 * c + 1) s k| ≤ 1) : IsSkew c s := by
  sorry

/-- For odd `N`, a Barker sequence of length `N` exists exactly when `N ∈ {1, 3, 5, 7, 11, 13}`. -/
theorem barker_odd_iff {N : ℕ} (hN : Odd N) :
    (∃ s : ℕ → ℤ, IsSign N s ∧ ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1) ↔
      N = 1 ∨ N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 11 ∨ N = 13 := by
  sorry

/-- **The length of a Barker sequence** (Turyn and Storer, 1961). A Barker sequence of length `N` has
`N ∈ {1, 2, 3, 4, 5, 7, 11, 13}` or `N = 4t²` for some `t`: for `N ≡ 0 (mod 4)` the lags pair off as
`C_{N-k} = -C_k`, so `(∑ s_i)² = N`. -/
theorem barker_length {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s)
    (hb : ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1) :
    N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 11 ∨ N = 13 ∨ ∃ t : ℕ, N = 4 * t ^ 2 := by
  sorry

/-- For `N ≡ 0 (mod 4)` a Barker sequence has `(∑ s_i)² = N`. -/
theorem barker_sq_sum {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 4 = 0)
    (hb : ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1) : (∑ i ∈ range N, s i) ^ 2 = N := by
  sorry

/-- **Golay lengths** (Eliahou, Kervaire and Saffari 1990). If two `±1` sequences `a, b` of length `L ≥ 1`
are a Golay pair, `C_a(k) + C_b(k) = 0` for every `1 ≤ k < L`, then no prime `p ≡ 3 (mod 4)` divides `L`. -/
theorem golay_prime {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b) (hL : 1 ≤ L)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) {p : ℕ} (hp : p.Prime) (hpL : p ∣ L) :
    p % 4 ≠ 3 := by
  sorry

/-- **Turyn's product** (1974). Golay pairs of lengths `m` and `n` give a Golay pair of length `mn`. -/
theorem golay_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h1 : ∃ a b : ℕ → ℤ, IsSign m a ∧ IsSign m b ∧ ∀ k, 1 ≤ k → k < m → corr m a k + corr m b k = 0)
    (h2 : ∃ c d : ℕ → ℤ, IsSign n c ∧ IsSign n d ∧ ∀ k, 1 ≤ k → k < n → corr n c k + corr n d k = 0) :
    ∃ e f : ℕ → ℤ, IsSign (m * n) e ∧ IsSign (m * n) f ∧
      ∀ k, 1 ≤ k → k < m * n → corr (m * n) e k + corr (m * n) f k = 0 := by
  sorry

/-- **Golay pairs exist at every length `2^x 10^y 26^z`** (Turyn 1974), from the pairs of lengths 2, 10 and 26
(Golay 1961) and Turyn's product. With `golay_prime`, these lengths contain no prime `≡ 3 (mod 4)`, as they
must. -/
theorem golay_exists (x y z : ℕ) :
    ∃ a b : ℕ → ℤ, IsSign (2 ^ x * 10 ^ y * 26 ^ z) a ∧ IsSign (2 ^ x * 10 ^ y * 26 ^ z) b ∧
      ∀ k, 1 ≤ k → k < 2 ^ x * 10 ^ y * 26 ^ z →
        corr (2 ^ x * 10 ^ y * 26 ^ z) a k + corr (2 ^ x * 10 ^ y * 26 ^ z) b k = 0 := by
  sorry

/-- **`2L = S_a² + S_b²`** for a Golay pair, so its length is a sum of two squares. -/
theorem golay_sq_sum {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) :
    (∑ i ∈ range L, a i) ^ 2 + (∑ i ∈ range L, b i) ^ 2 = 2 * L := by
  sorry

/-- **Golay pairs have even length** (Golay 1961): a Golay pair of length `L ≥ 2` has `L` even. -/
theorem golay_even {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b) (hL : 2 ≤ L)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) : L % 2 = 0 := by
  sorry

/-- **Integer complementary pairs** (Eliahou, Kervaire and Saffari 1990, for ternary pairs). If integer
sequences of length `L ≥ 1` have `C_a(k) + C_b(k) = 0` for every `1 ≤ k < L`, a prime `p` divides the weight
`C_a(0) + C_b(0) = ∑ a_i² + ∑ b_i²`, and `p` divides none of `a_0, a_{L-1}, b_0, b_{L-1}`, then
`p ≢ 3 (mod 4)`. For ternary pairs with end entries `±1` the weight has no prime factor `≡ 3 (mod 4)`. -/
theorem complementary_prime {L : ℕ} {a b : ℕ → ℤ} (hL : 1 ≤ L)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) {p : ℕ} (hp : p.Prime)
    (hW : (p : ℤ) ∣ corr L a 0 + corr L b 0) (ha0 : ¬ (p : ℤ) ∣ a 0) (haL : ¬ (p : ℤ) ∣ a (L - 1))
    (hb0 : ¬ (p : ℤ) ∣ b 0) (hbL : ¬ (p : ℤ) ∣ b (L - 1)) : p % 4 ≠ 3 := by
  sorry

/-- **The primes of a Barker length.** A Barker sequence of length `N > 13` has `N = 4t²` where no prime
factor of `t` is `≡ 3 (mod 4)`: its even- and odd-indexed halves are a Golay pair of length `2t²`. -/
theorem barker_length_primes {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s)
    (hb : ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1) (hN : 13 < N) :
    ∃ t : ℕ, N = 4 * t ^ 2 ∧ ∀ p : ℕ, p.Prime → p ∣ t → p % 4 ≠ 3 := by
  sorry

/-- The concatenation `a | b` of two sequences of length `L`. -/
def cat (L : ℕ) (a b : ℕ → ℤ) : ℕ → ℤ := fun i ↦ if i < L then a i else b (i - L)

/-- The Rudin–Shapiro pairs of length `2^m`: `(1, 1)`, then `(a | b, a | -b)`. -/
noncomputable def rs (m : ℕ) : (ℕ → ℤ) × (ℕ → ℤ) :=
  Nat.rec (motive := fun _ ↦ (ℕ → ℤ) × (ℕ → ℤ)) (fun _ ↦ 1, fun _ ↦ 1)
    (fun m p ↦ (cat (2 ^ m) p.1 p.2, cat (2 ^ m) p.1 (fun i ↦ -p.2 i))) m

/-- **Golay concatenation.** For a Golay pair `(a, b)` of length `L ≥ 1`, `(a | b, a | -b)` is a Golay
pair of length `2L` and `E(a | b) = L² - 2 E(a)`. -/
theorem golay_cat_energy {L : ℕ} (hL : 1 ≤ L) {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) :
    (∀ k, 1 ≤ k → k < 2 * L →
      corr (2 * L) (cat L a b) k + corr (2 * L) (cat L a (fun i ↦ -b i)) k = 0) ∧
    energy (2 * L) (cat L a b) = L ^ 2 - 2 * energy L a := by
  sorry

/-- **The Rudin–Shapiro energy** (Littlewood). The first Rudin–Shapiro sequence of length `N = 2^m` has
`6 E = 4^m - (-2)^m`, so its merit factor `N² / (2E) = 3 · 4^m / (4^m - (-2)^m)` tends to 3. -/
theorem rs_energy (m : ℕ) : 6 * energy (2 ^ m) (rs m).1 = 4 ^ m - (-2) ^ m := by
  sorry

/-- Iterated Golay concatenation from a seed pair `(a, b)` of length `L`: length `2^m L`. -/
noncomputable def iter (L : ℕ) (a b : ℕ → ℤ) (m : ℕ) : (ℕ → ℤ) × (ℕ → ℤ) :=
  Nat.rec (motive := fun _ ↦ (ℕ → ℤ) × (ℕ → ℤ)) (a, b)
    (fun m p ↦ (cat (2 ^ m * L) p.1 p.2, cat (2 ^ m * L) p.1 (fun i ↦ -p.2 i))) m

/-- **Iterated Golay concatenation.** From any Golay pair `(a, b)` of length `L ≥ 1`, the first sequence
after `m` doublings has `6 E = L² (4^m - (-2)^m) + 6 (-2)^m E(a)`: its merit factor tends to 3 whatever
the seed. -/
theorem iter_energy {L : ℕ} (hL : 1 ≤ L) {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) (m : ℕ) :
    6 * energy (2 ^ m * L) (iter L a b m).1 =
      (L : ℤ) ^ 2 * (4 ^ m - (-2) ^ m) + 6 * (-2) ^ m * energy L a := by
  sorry

/-- The Legendre sequence of a prime `p`: `1` at multiples of `p`, the quadratic character elsewhere. -/
noncomputable def legendreSeq (p : ℕ) [Fact p.Prime] (i : ℕ) : ℤ :=
  if ((i : ℕ) : ZMod p) = 0 then 1 else quadraticChar (ZMod p) (i : ZMod p)

/-- **Legendre sequences.** For an odd prime `p` and `0 < k < p`, the aperiodic correlations of the
Legendre sequence satisfy `C_k + C_{p-k} = -1 + χ(k) + χ(-k)` (its periodic autocorrelation). -/
theorem legendre_corr {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p) :
    corr p (legendreSeq p) k + corr p (legendreSeq p) (p - k) =
      -1 + quadraticChar (ZMod p) (k : ZMod p) + quadraticChar (ZMod p) (-(k : ZMod p)) := by
  sorry

/-- For `p ≡ 3 (mod 4)` the Legendre sequence has `C_k + C_{p-k} = -1` at every lag `0 < k < p`. -/
theorem legendre_corr_three {p : ℕ} [Fact p.Prime] (h3 : p % 4 = 3) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p) :
    corr p (legendreSeq p) k + corr p (legendreSeq p) (p - k) = -1 := by
  sorry

/-- The Legendre sequence of `p` rotated by `r`: `i ↦ legendreSeq p (i + r)`. -/
noncomputable def legendreRot (p : ℕ) [Fact p.Prime] (r i : ℕ) : ℤ :=
  if ((i + r : ℕ) : ZMod p) = 0 then 1 else quadraticChar (ZMod p) ((i + r : ℕ) : ZMod p)

/-- **Rotated Legendre sequences.** For an odd prime `p`, any rotation `r` and `0 < k < p`, the aperiodic
correlations satisfy `C_k + C_{p-k} = -1 + χ(k) + χ(-k)`. -/
theorem legendre_rot_corr {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p) :
    corr p (legendreRot p r) k + corr p (legendreRot p r) (p - k) =
      -1 + quadraticChar (ZMod p) (k : ZMod p) + quadraticChar (ZMod p) (-(k : ZMod p)) := by
  sorry

/-- The sign `(-1)^{tr x}` of the absolute trace of `x ∈ F`. -/
noncomputable def sgnTr {F : Type*} [Field F] [Fintype F] [Algebra (ZMod (ringChar F)) F] (x : F) : ℤ :=
  if Algebra.trace (ZMod (ringChar F)) F x = 0 then 1 else -1

/-- The m-sequence of `α`: `s_i = (-1)^{tr(α^i)}`. -/
noncomputable def mseq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod (ringChar F)) F] (α : F)
    (i : ℕ) : ℤ :=
  sgnTr (α ^ i)

/-- **m-sequences.** For a finite field `F` of characteristic `2` with `N + 1` elements and `α` of
multiplicative order `N` (a generator of `Fˣ`), the m-sequence `s_i = (-1)^{tr(α^i)}` of length `N` has
`C_k + C_{N-k} = -1` for every `0 < k < N`: two-level periodic autocorrelation. -/
theorem mseq_corr {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod (ringChar F)) F]
    (h2 : ringChar F = 2) {α : F} (hα : orderOf α = Fintype.card F - 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < Fintype.card F - 1) :
    corr (Fintype.card F - 1) (mseq α) k + corr (Fintype.card F - 1) (mseq α) (Fintype.card F - 1 - k) =
      -1 := by
  sorry

/-- The `±1` sequence of `D ⊆ ℤ/v`: `-1` on `D`, `1` off it. -/
def dseq {v : ℕ} [NeZero v] (D : Finset (ZMod v)) (i : ℕ) : ℤ := if (i : ZMod v) ∈ D then -1 else 1

/-- **Difference-set sequences.** If `D ⊆ ℤ/v` is a cyclic `(v, k, λ)` difference set (`|D| = k` and
`|D ∩ (D - t)| = λ` for every `t ≠ 0`), its `±1` sequence of length `v` has `C_t + C_{v-t} = v - 4(k - λ)`
for every `0 < t < v`. Paley difference sets give Legendre sequences and Singer difference sets give
m-sequences. -/
theorem dseq_corr {v : ℕ} [NeZero v] (D : Finset (ZMod v)) (k l : ℕ) (hk : D.card = k)
    (hl : ∀ t : ZMod v, t ≠ 0 → (D.filter (fun u ↦ u + t ∈ D)).card = l) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t < v) :
    corr v (dseq D) t + corr v (dseq D) (v - t) = v - 4 * ((k : ℤ) - l) := by
  sorry

/-- The periodic correlation of `s : G → ℤ` over a finite abelian group `G` at the shift `t`. -/
def pcorr {G : Type*} [AddCommGroup G] [Fintype G] (s : G → ℤ) (t : G) : ℤ := ∑ u, s u * s (u + t)

/-- **Perfect binary arrays have order `4u²`.** If a `±1` function on a finite abelian group `G` with
`|G| > 1` has periodic correlation `0` at every nonzero shift (a perfect binary array; in `ℤ/v` a
circulant Hadamard matrix, in `ℤ/a × ℤ/b` a perfect binary array), then `|G| = 4u²`. -/
theorem perfect_card {G : Type*} [AddCommGroup G] [Fintype G] (s : G → ℤ)
    (hs : ∀ u, s u = 1 ∨ s u = -1) (hp : ∀ t, t ≠ 0 → pcorr s t = 0) (hG : 1 < Fintype.card G) :
    ∃ u : ℕ, Fintype.card G = 4 * u ^ 2 := by
  sorry

/-- **The `S`-class cut at `N = 121` is sharp in the modulus.** Modulo 32 the skew energy is a function of
the sum `S` (`energy_mod_thirtytwo_skew`); modulo 64 it is not: no `f` has `E ≡ f(S) (mod 64)` for every
skew-symmetric sign sequence of length 121. -/
theorem skew121_no_mod64 : ¬ ∃ f : ℤ → ℤ, ∀ s : ℕ → ℤ, IsSign 121 s → IsSkew 60 s →
    (64 : ℤ) ∣ energy 121 s - f (∑ i ∈ range 121, s i) := by
  sorry

/-- **The `S`-class cut at `N = 125` is sharp in the modulus.** Modulo 32 the skew energy is a function of
the sum `S` (`energy_mod_thirtytwo_skew`); modulo 64 it is not: no `f` has `E ≡ f(S) (mod 64)` for every
skew-symmetric sign sequence of length 125. -/
theorem skew125_no_mod64 : ¬ ∃ f : ℤ → ℤ, ∀ s : ℕ → ℤ, IsSign 125 s → IsSkew 62 s →
    (64 : ℤ) ∣ energy 125 s - f (∑ i ∈ range 125, s i) := by
  sorry

/-- **The class cut at `N = 67` is sharp in the modulus.** Modulo 16 the energy is `S₀² + S₁²` in the even
and odd sums (`energy_mod_sixteen_67`); modulo 32 it is not a function of `(S₀, S₁)`. -/
theorem general67_no_mod32 : ¬ ∃ f : ℤ → ℤ → ℤ, ∀ s : ℕ → ℤ, IsSign 67 s →
    (32 : ℤ) ∣ energy 67 s - f (sumEven 67 s) (sumOdd 67 s) := by
  sorry

/-- At `N = 68` the energy modulo 32 is not a function of `S₀`, `S₁` and the mirror product `P`
(`energy_mod_sixteen_even` gives it modulo 16). -/
theorem general68_no_mod32 : ¬ ∃ f : ℤ → ℤ → ℤ → ℤ, ∀ s : ℕ → ℤ, IsSign 68 s →
    (32 : ℤ) ∣ energy 68 s - f (sumEven 68 s) (sumOdd 68 s) (mirrorProd 68 s) := by
  sorry

/-- At `N = 69` the energy modulo 32 is not a function of `(S₀, S₁)` (`energy_mod_sixteen_odd` gives it
modulo 16). -/
theorem general69_no_mod32 : ¬ ∃ f : ℤ → ℤ → ℤ, ∀ s : ℕ → ℤ, IsSign 69 s →
    (32 : ℤ) ∣ energy 69 s - f (sumEven 69 s) (sumOdd 69 s) := by
  sorry

/-- At `N = 70` the energy modulo 32 is not a function of `S₀`, `S₁` and the mirror product `P`
(`energy_mod_sixteen_even` gives it modulo 16). -/
theorem general70_no_mod32 : ¬ ∃ f : ℤ → ℤ → ℤ → ℤ, ∀ s : ℕ → ℤ, IsSign 70 s →
    (32 : ℤ) ∣ energy 70 s - f (sumEven 70 s) (sumOdd 70 s) (mirrorProd 70 s) := by
  sorry

/-- At `N = 71` the energy modulo 32 is not a function of `(S₀, S₁)` (`energy_mod_sixteen_odd` gives it
modulo 16). -/
theorem general71_no_mod32 : ¬ ∃ f : ℤ → ℤ → ℤ, ∀ s : ℕ → ℤ, IsSign 71 s →
    (32 : ℤ) ∣ energy 71 s - f (sumEven 71 s) (sumOdd 71 s) := by
  sorry

/-! ### Barker arrays in any dimension

Arrays are functions on coordinate lists; `boxSum σ f` sums `f` over the box with sides `σ`. -/

/-- `l` lies in the box with sides `σ`. -/
def inBox : List ℕ → List ℤ → Bool
  | [], [] => true
  | s :: σ, i :: l => decide (0 ≤ i) && decide (i < s) && inBox σ l
  | _, _ => false

/-- `u` is a lag of the box: `|u_k| < s_k`. -/
def inLag : List ℕ → List ℤ → Bool
  | [], [] => true
  | s :: σ, x :: u => decide (|x| < s) && inLag σ u
  | _, _ => false

/-- The sum of `f` over the box with sides `σ`. -/
def boxSum : List ℕ → (List ℤ → ℤ) → ℤ
  | [], f => f []
  | s :: σ, f => ∑ i ∈ range s, boxSum σ (fun l => f ((i : ℤ) :: l))

/-- `a` extended by zero outside the box. -/
def boxExt (σ : List ℕ) (a : List ℤ → ℤ) (l : List ℤ) : ℤ := if inBox σ l then a l else 0

/-- Coordinatewise sum. -/
def vadd (l u : List ℤ) : List ℤ := List.zipWith (· + ·) l u

/-- Aperiodic autocorrelation at the lag `u`. -/
def boxCorr (σ : List ℕ) (a : List ℤ → ℤ) (u : List ℤ) : ℤ :=
  boxSum σ (fun l => boxExt σ a l * boxExt σ a (vadd l u))

/-- `a` is binary on the box. -/
def IsBinaryBox (σ : List ℕ) (a : List ℤ → ℤ) : Prop := ∀ l, inBox σ l → a l = 1 ∨ a l = -1

/-- A Barker array with sides `σ`. -/
def IsBarkerBox (σ : List ℕ) (a : List ℤ → ℤ) : Prop :=
  IsBinaryBox σ a ∧ ∀ u, inLag σ u → u ≠ List.replicate σ.length 0 → |boxCorr σ a u| ≤ 1

/-- The `st × ⋯` array whose entry `r + s Y` is the `s × t × ⋯` entry `(r, Y)`. -/
def merge (s : ℕ) (a : List ℤ → ℤ) : List ℤ → ℤ
  | p :: l => a ((p % s) :: (p / s) :: l)
  | [] => a []


/-- **Merging two dimensions** (Jedwab and Parker, 2007): listing each `s × t` slice column by column
turns an `s × t × s₁ × ⋯` Barker array into an `st × s₁ × ⋯` Barker array. -/
theorem barkerBox_merge {s t : ℕ} {σ : List ℕ} {a : List ℤ → ℤ} (hs : 0 < s)
    (ha : IsBarkerBox (s :: t :: σ) a) : IsBarkerBox ((s * t) :: σ) (merge s a) := by
  sorry

/-- **No Barker arrays in three or more dimensions** (conjectured by Dymond, 1992; proved by Jedwab and
Parker, 2007): an array with at least three sides, all greater than one, is not a Barker array. -/
theorem no_barker_box {σ : List ℕ} {a : List ℤ → ℤ} (hlen : 3 ≤ σ.length) (hσ : ∀ s ∈ σ, 1 < s) :
    ¬ IsBarkerBox σ a := by
  sorry

/-- A Golay array pair with sides `σ`: two binary arrays whose correlations add to zero at every nonzero
lag. -/
def IsGolayBox (σ : List ℕ) (a b : List ℤ → ℤ) : Prop :=
  IsBinaryBox σ a ∧ IsBinaryBox σ b ∧
    ∀ u, inLag σ u → u ≠ List.replicate σ.length 0 → boxCorr σ a u + boxCorr σ b u = 0

/-- **Merging two dimensions keeps a Golay array pair**: listing each `s × t` slice column by column
turns an `s × t × ⋯` Golay pair into an `st × ⋯` one. -/
theorem golayBox_merge {s t : ℕ} {σ : List ℕ} {a b : List ℤ → ℤ} (hs : 0 < s)
    (h : IsGolayBox (s :: t :: σ) a b) : IsGolayBox ((s * t) :: σ) (merge s a) (merge s b) := by
  sorry

/-- **Golay array pairs in any dimension**: if a Golay array pair has sides `s₁, …, s_d` (all positive,
`d ≥ 1`), then no prime `≡ 3 (mod 4)` divides `s₁ ⋯ s_d`. -/
theorem golay_box_prime {σ : List ℕ} {a b : List ℤ → ℤ} (hσ : ∀ s ∈ σ, 0 < s) (hne : σ ≠ [])
    (h : IsGolayBox σ a b) {p : ℕ} (hp : p.Prime) (hpd : p ∣ σ.prod) : p % 4 ≠ 3 := by
  sorry

/-- **The size of a Golay array pair is even** once it is at least 2 (sides positive, `d ≥ 1`). -/
theorem golay_box_even {σ : List ℕ} {a b : List ℤ → ℤ} (hσ : ∀ s ∈ σ, 0 < s) (hne : σ ≠ [])
    (h : IsGolayBox σ a b) (h2 : 2 ≤ σ.prod) : σ.prod % 2 = 0 := by
  sorry

/-- **Golay array pairs exist with any sides `2^x 10^y 26^z`**, in every dimension: a Golay sequence pair of
length `m` and a Golay array pair with sides `σ` give one with sides `m :: σ`, from the empty box up. With
`golay_box_prime`, no side list whose product has a prime factor `≡ 3 (mod 4)` admits one. -/
theorem golay_box_exists (σ : List ℕ) (h : ∀ s ∈ σ, ∃ x y z : ℕ, s = 2 ^ x * 10 ^ y * 26 ^ z) :
    ∃ A B : List ℤ → ℤ, IsGolayBox σ A B := by
  sorry

/-- The sum of `f` over the lags `|u_k| < s_k`. -/
def lagSum : List ℕ → (List ℤ → ℤ) → ℤ
  | [], f => f []
  | s :: σ, f => ∑ x ∈ Ioo (-(s : ℤ)) s, lagSum σ (fun u => f (x :: u))

/-- The overlap `∏ (s_k - |u_k|)` of the box with its shift by `u`. -/
def boxOverlap : List ℕ → List ℤ → ℤ
  | [], [] => 1
  | s :: σ, x :: u => ((s : ℤ) - |x|) * boxOverlap σ u
  | _, _ => 0

/-- The off-peak energy `∑_{u ≠ 0} C(u)²`. -/
def boxEnergy (σ : List ℕ) (a : List ℤ → ℤ) : ℤ :=
  lagSum σ (fun u => if u = List.replicate σ.length 0 then 0 else boxCorr σ a u ^ 2)

/-- The number of nonzero lags whose overlap is odd. -/
def oddLags (σ : List ℕ) : ℤ :=
  lagSum σ (fun u => if u ≠ List.replicate σ.length 0 ∧ Odd (boxOverlap σ u) then 1 else 0)

/-- The energy floor in every dimension: the off-peak energy of a binary array is at least the
number of nonzero lags with odd overlap. -/
theorem boxEnergy_ge {σ : List ℕ} {a : List ℤ → ℤ} (hb : IsBinaryBox σ a) :
    oddLags σ ≤ boxEnergy σ a := by
  sorry

/-- Equality in the floor holds exactly for Barker arrays. -/
theorem boxEnergy_eq_iff {σ : List ℕ} {a : List ℤ → ℤ} (hb : IsBinaryBox σ a) :
    boxEnergy σ a = oddLags σ ↔ IsBarkerBox σ a := by
  sorry

/-- With at least three sides, all greater than one, the energy is at least the floor plus three. -/
theorem boxEnergy_ge_add_three {σ : List ℕ} {a : List ℤ → ℤ} (hb : IsBinaryBox σ a)
    (hlen : 3 ≤ σ.length) (hσ : ∀ s ∈ σ, 1 < s) : oddLags σ + 3 ≤ boxEnergy σ a := by
  sorry

end LabsChallenge
