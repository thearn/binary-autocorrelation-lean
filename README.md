# binary-autocorrelation-lean

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000063.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000063)

A Lean 4 formalization of congruences, energy floors, nonexistence theorems and dual lower bounds for binary
sequences and binary arrays with low autocorrelation.

Throughout, `s ∈ {-1, 1}^N` is a sign sequence with aperiodic autocorrelations
`C_k = ∑_{i < N-k} s_i s_{i+k}` and energy `E = ∑_{k=1}^{N-1} C_k²`.

**Contents**

- [Why these bounds matter](#why-these-bounds-matter)
- [Results at a glance](#results-at-a-glance)
- [1. Energy congruences](#1-energy-congruences)
- [2. Energy floors and Barker sequences](#2-energy-floors-and-barker-sequences)
- [3. Golay pairs and classical sequences](#3-golay-pairs-and-classical-sequences)
- [4. Barker and Golay arrays](#4-barker-and-golay-arrays)
- [5. Dual certificates for branch and bound](#5-dual-certificates-for-branch-and-bound)
- [Building](#building)
- [Background and what is new](#background-and-what-is-new)

## Why these bounds matter

The low-autocorrelation binary sequence problem (LABS) asks for the sequence of length `N` with the least
energy, or equivalently the largest merit factor `N²/(2E)`. The problem comes from pulse compression in radar
and sonar and from synchronization codes. In statistical physics it is a spin glass without disorder, the
Bernasconi model; Packebusch and Mertens (2016) survey the exact searches.

LABS is also a benchmark for quantum optimization. Shaydulin et al. (Science Advances 2024, arXiv:2308.02342)
compare the scaling of QAOA, in noiseless simulations up to 40 qubits, with that of branch-and-bound solvers,
the best exact classical method. They report evidence of a better quantum scaling but do not demonstrate a
hardware speedup.

Exact optima are known only up to moderate `N`: the largest published are `N = 66` for general sequences and
`N = 119` for skew-symmetric ones (Packebusch and Mertens 2016). The exact searches behind them are branch and
bound, pruned by lower bounds on the energy; the congruences, energy floors and dual certificates proved here
are bounds of that kind. The lengths used as examples below (`N = 67`–`71`, and skew-symmetric `N = 121, 125`)
are the next lengths beyond those published optima, with the best known energies as thresholds.

## Results at a glance

| Family | Main statements | Compared theorems (examples) |
|---|---|---|
| Congruences, general sequences | `E` mod 4, 8 and 16 from the even- and odd-position sums | `energy_mod_eight_odd`, `energy_mod_sixteen_odd`, `energy_mod_sixteen_even` |
| Congruences, skew-symmetric sequences | `E` mod 8 and 32; exact sum-of-squares form; mod 64; integer floor; cuts at `N = 121, 125` | `energy_mod_thirtytwo_skew`, `energy_skew_squares`, `skew121_sum_le` |
| Sharpness | at `N = 67`–`71` the position sums do not fix `E` mod 32; at skew `N = 121, 125` the sum does not fix `E` mod 64 | `skew121_no_mod64`, `general67_no_mod32` |
| Energy floors | `E ≥ ⌊N/2⌋`; `E ≥ (3N - 4)/2` for `N ≡ 2 (mod 4)` | `energy_ge_half`, `energy_ge_of_two_mod_four` |
| Barker sequences | odd lengths `1, 3, 5, 7, 11, 13`; every length in `{1, 2, 3, 4, 5, 7, 11, 13}` or `4t²`, and for `N > 13` no prime `≡ 3 (mod 4)` divides `t` | `barker_odd`, `barker_length_primes` |
| Golay pairs | no prime `≡ 3 (mod 4)` in the length; existence at `2^x 10^y 26^z`; even length | `golay_prime`, `golay_exists`, `golay_even` |
| Classical sequences | Rudin–Shapiro energy; Legendre, m-sequence and difference-set identities; perfect binary arrays on groups of order > 1 have order `4u²` | `rs_energy`, `legendre_corr`, `dseq_corr`, `perfect_card` |
| Arrays | Barker arrays with all sides > 1: only `2 × 2` in two dimensions, none in three or more; Golay array pairs; array floors and mod-16 law | `barker_array`, `no_barker_box`, `golay_box_exists`, `arrayEnergy_mod_thirtytwo` |
| Dual certificates | Fenchel–Young, box dual and free-product transfer bounds | `young`, `box_dual_certificate`, `mb_dual_certificate` |

Every theorem named below is a compared declaration (`comparator.json`) unless it is marked as a library lemma.

## 1. Energy congruences

### General sequences

Let `S₀` and `S₁` be the sums of the signs at even and at odd positions.

- **Parity and mod 4.** `C_k ≡ N - k (mod 2)` (`corr_mod_two`) and `C_k + C_{N-k} ≡ N (mod 4)`
  (`pair_mod_four`), the congruence behind the node pair bound used in exact searches. `E ≡ ⌊N/2⌋ (mod 4)`
  (`energy_mod_four`).
- **Mod 8.** `E ≡ N/2 - N + S₀² + S₁²` for even `N` (`energy_mod_eight_even`) and `E ≡ (N - 1)/2 + 2 S₀ S₁` for
  odd `N` (`energy_mod_eight_odd`). For `N ≡ 2 (mod 4)` this is the constant `3N/2 - 2` (`energy_mod_eight`).
  At `N = 67`, `E ≡ 1 (mod 8)` when `S₀ ≡ 0 (mod 4)` and `E ≡ 5` when `S₀ ≡ 2 (mod 4)` (`energy_class_67`).
- **Mod 16, odd `N`.** With `n₀ = (N + 1)/2` and `n₁ = (N - 1)/2`,
  `E ≡ E(1) + (S₀² - n₀²) + (S₁² - n₁²) + 2 (N - 3)(n₁ - S₁)` (`energy_mod_sixteen_odd`), where `E(1)` is the
  energy of the all-ones sequence.
- **Mod 16, even `N`.** The sums need one more parity. With `m = N/2` and `P` the product of `s_i` over the
  mirror-pair positions (those with `i' = min(i, N - 1 - i)` satisfying `i' + [m even] ≡ 1, 2 (mod 4)`),
  `E ≡ E(1) + (S₀² - m²) + (S₁² - m²) + 4 (1 - P)` (`energy_mod_sixteen_even`).

*Proof idea (mod 16).* Write `s_i = 1 - 2 z_i`, so that `C_k = (N - k) - 2 L_k + 4 M_k` with `L_k` linear in the
bits and `M_k` the correlation of the bits; then `C_k² ≡ (N - k)² - 4 (N - k) L_k + 4 L_k² + 8 (N - k) M_k`. The
off-diagonal Gram coefficients of `∑_k L_k²` are even for odd `N` and odd for even `N`. The `M` terms give
`4 (w₀² + w₁²) - 4 w` or `8 w₀ w₁` through `(∑ z)² = ∑ z² + 2 ∑_k M_k` and its alternation. The linear
coefficient depends only on the parity of the position (odd `N`) or on `i' mod 4` (even `N`, through
`i'(i' + 3 - 2m)`), which is where `P` comes from.

### Skew-symmetric sequences

A skew-symmetric sequence (`IsSkew c s`) has odd length `N = 2c + 1` and `s_{c+j} = (-1)^j s_{c-j}`.

- **Odd lags vanish** (`corr_odd_eq_zero`), even lags satisfy `C_k ≡ 2c + 1 (mod 4)` (`corr_even_mod_four`),
  and `E ≡ c (mod 8)` (`energy_skew_mod_eight`). Modulo 16 this also follows from the general odd-length law
  (`energy_mod_sixteen_skew`).
- **Mod 32, from the sum alone.** With `S = ∑ s_i`, `E ≡ 3S² + 5c - 3` for `c` even and `E ≡ S² + c - 1` for
  `c` odd (`energy_mod_thirtytwo_skew`).
- **Exact sum of squares.** Write each even-lag correlation as `C_k = r + 4 m_k` with `r = ±1 ≡ N (mod 4)`.
  Then `C_k² = 2 r C_k - 1 + 16 m_k²` lag by lag, so `E = 2r ∑_k C_k - c + 16 ∑ m_k²` (`energy_skew_squares`).
  With `2 ∑_k C_k = S² - N` (`two_sum_corr`, any sign sequence) this reads

  `E = r (S² - N) - c + 16 ∑ m_k²`.

  The mod-32 law is the parity of `∑ m_k`, which `S` fixes. Modulo 64 what is left is the number of odd `m_k`,
  modulo 4 (`energy_skew_mod_sixtyfour`).
- **Integer energy floor.** The `m_k` are integers, so `m² ≥ |m|`, which gives
  `2E ≥ 2r (S² - N) - 2c + 4 |S² - N - 2cr|` (`energy_skew_floor_sum`). For `c > 0` this is strictly above the
  Cauchy–Schwarz bound `E ≥ (S² - N)² / (4c)` when `0 < |∑ m_k| < c`, and equal to it when `|∑ m_k|` is `0` or
  `c`. More generally the secant bound `m² ≥ (2q + 1)|m| - q(q + 1)` gives, for every integer `q ≥ 0` and with
  `T = ∑_k C_k`, `E ≥ 2rT - c + 4(2q + 1)|T - cr| - 16c q(q + 1)` (`energy_skew_floor_balanced`). For `c > 0` and
  `q = ⌊|∑ m_k| / c⌋` this is the least possible `∑ m²` for the given sum.
- **A new cut at `N = 121, 125`.** A skew-symmetric sequence with `E < 844` at `N = 121`, or `E < 846` at
  `N = 125`, has `|S| ≤ 21` (`skew121_sum_le`, `skew125_sum_le`). Cauchy–Schwarz allows `|S| = 23`.

*Proof idea (mod 32).* Induction on `c`. A skew sequence of centre `c + 1` is one of centre `c` with a new end
pair `(a, (-1)^(c+1) a)`, which adds `2a s_{k-1}` to each even-lag correlation, so
`ΔE = 4c + 1 + 4a ∑_{k even} s_{k-1} C_k`. Modulo 32 this needs only `C_k ≡ N (mod 4)` at even lags,
`∑_k C_k = (S² - N)/2`, and the odd-position sum, which is `0` or `S` according to the parity of `c` (library
lemmas `sumOdd_skew`, `sumEven_skew`).

### Use at the example lengths

An exhaustive search to improve the best known energy runs with one threshold, the largest admissible energy below it. The congruence
classes split that threshold:

| `N` | best known `E` | one class (mod 4 or 8) | by class (mod 16, or mod 32 for skew) | theorem |
|---|---|---|---|---|
| 67 | 241 | 237 | 225, 229, 233, 237 | `energy_mod_sixteen_67` |
| 68 | 250 | 246 | 234, 238, 242, 246 | `energy_mod_sixteen_even` |
| 70 | 295 | 287 | 279, 287 | `energy_mod_sixteen_70` |
| 121 skew | 844 | 836 | 812, 820, 828, 836 | `skew121_cut32` |
| 125 skew | 846 | 838 | 814, 822, 830, 838 | `skew125_cut32` |

At `N = 67` the class is `S₀² + S₁² (mod 16)`. At `N = 121, 125` it is `S mod 16`; `skew121_cut` and
`skew125_cut` give the coarser split by `S mod 8`.

The worst class keeps the old threshold, so the split can tighten a search only where the class is already
fixed, near the leaves. This README makes no claim about the resulting speed-up.

### Where the congruences stop

The next binary digit is not determined by the same statistics: modulo 32 for general sequences, the even and
odd sums (with the mirror product for even `N`) do not fix `E` at `N = 67`–`71`, and modulo 64 for skew
sequences the sum `S` does not fix `E` at `N = 121, 125`. Nothing is claimed about higher moduli. The proofs
are explicit pairs of sequences whose energies are checked by kernel evaluation (`Labs.Sharp`):

- **Skew, mod 64.** At each of `N = 121, 125` two skew sequences with the same sum have energies `32` apart
  modulo 64 (`skew121_no_mod64`: `S = 1`, `E = 5740, 9228`; `skew125_no_mod64`: `S = 5`, `E = 11134, 8798`).
  What does fix the skew energy modulo 64 is `S` together with the number of odd `m_k` (above).
- **General, mod 32.** At every `N = 67`–`71` (`general67_no_mod32` to `general71_no_mod32`) two sequences with
  the same `(S₀, S₁)`, and for even `N` the same mirror product `P`, have energies `16` apart modulo 32 (at
  `N = 67`: `(S₀, S₁) = (-2, 5)`, `E = 1693, 2573`).

Exhaustive counts at small lengths agree (`scripts/residue_statistics.py`; not Lean claims):

- the sums over positions `i ≡ r (mod m)`, for any `m ≤ 16`, determine the skew energy modulo 32 (already for
  `m = 1`) but never modulo 64 (`N = 21, 25`), even with classes modulo 4 or 8 (`N ≤ 27`);
- for general sequences at `N = 19` the even and odd sums determine `E` modulo 16, and no `m ≤ 16` determines
  it modulo 32 (no function of the class sums modulo 2, 4 or 8 fixes it, `N ≤ 21`);
- as a Boolean function of the free spins, the next binary digit has algebraic degree 4 (skew, mod 64,
  `N = 17`–`29`; general, mod 32, `N = 6`–`21`), against 2 for the digits used here. It stays determined only
  when at most the middle 2 (skew) or 8 (general) spins are free.

## 2. Energy floors and Barker sequences

**Floors.** `E ≥ ⌊N/2⌋` (`energy_ge_half`), with equality exactly when every off-peak `|C_k| ≤ 1`, that is, for
Barker sequences (`energy_eq_half_iff`). For `N ≡ 2 (mod 4)`, `E ≥ (3N - 4)/2` (`energy_ge_of_two_mod_four`):
at an even lag `C_k` and `C_{N-k}` are even with `C_k + C_{N-k} ≡ 2 (mod 4)`, so they cannot both vanish. This
bound is attained at `N = 2, 6, 10, 14, 18` (`two_mod_four_floor_attained`).

**Odd Barker lengths.** A Barker sequence of odd length has `N ∈ {1, 3, 5, 7, 11, 13}` (`barker_odd`, Turyn and
Storer 1961), and each of these lengths occurs (`barker_odd_iff`). Every odd Barker sequence is skew-symmetric
(`barker_skew`), so the Barker sequences are the odd-length floor of the skew class whose congruences give the
cuts at `N = 121` and `125`.

*Proof idea.* `Labs.OddBarker` follows Schmidt and Willms (2015), working with the products `d_k = A_k A_{k+1}`
of neighbours:

1. the ends mirror each other, `d_{N-k} = -d_k`, from `C_k + C_{N-k} ≡ N (mod 4)`;
2. products double, `d_k = d_{2k}`, from a signed sum `∑ (-1)^i x_i ≡ (m mod 2) + ∏ x - 1 (mod 4)`;
3. with `A_1 = A_2 = 1`, `p` the first run length and `q` the first sign change off the multiples of `p`, both
   are odd and `2q - 3 ≤ N`;
4. one summation by parts over `C_{N-v+1} - C_{N-v-1}` (`v = p + q`) gives `-8A_q - 2A_v + 2A_{v+1} = 0` unless
   `N ≤ p + q + 1`;
5. the few remaining `(p, q, N)` leave `N = 7, 11, 13`.

For skew-symmetry, the mirror relation gives `s_{c-j} s_{c+j} = s_0 s_{2c} (-1)^{c-j}`, and
`s_0 s_{2c} ≡ 1 - 2c (mod 4)` forces `s_0 s_{2c} = (-1)^c`, so `s_{c+j} = (-1)^j s_{c-j}`.

**All Barker lengths.** A Barker sequence has `N ∈ {1, 2, 3, 4, 5, 7, 11, 13}` or `N = 4t²` (`barker_length`).
For `N ≡ 2 (mod 4)` the floor above exceeds `N/2` from `N = 6` on. For `N ≡ 0 (mod 4)` each odd lag pairs with
`N - k` as `C_{N-k} = -C_k` and the even lags vanish, so `(∑ s_i)² = N` (`barker_sq_sum`). The even- and
odd-indexed halves of such a sequence form a Golay pair of length `N/2`, so with the Golay prime theorem below a
Barker length `N > 13` is `4t²` with no prime factor `≡ 3 (mod 4)` in `t` (`barker_length_primes`).

## 3. Golay pairs and classical sequences

A Golay pair is two `±1` sequences `a, b` of length `L` with `C_a(k) + C_b(k) = 0` for `1 ≤ k < L`.

**No prime `≡ 3 (mod 4)` in the length** (`golay_prime`, Eliahou, Kervaire and Saffari 1990). Over `𝔽_p` the
polynomials satisfy `A Ā + B B̄ = 0`. After dividing out `gcd(A, B)`, coprimality gives `A₁ ∣ B̄₁` and
`B̄₁ ∣ A₁`, so `B̄₁ = u A₁` with `u` constant and `u² = -1`, impossible for `p ≡ 3 (mod 4)`.

The same proof covers integer complementary pairs (`complementary_prime`): if `C_a(k) + C_b(k) = 0` for
`1 ≤ k < L`, and a prime `p` divides the weight `∑ a_i² + ∑ b_i²` but none of the four end entries, then
`p ≢ 3 (mod 4)`. For ternary pairs (entries `0, ±1`, ends `±1`) the weight therefore has no prime factor
`≡ 3 (mod 4)`, the form Gysin and Seberry (2001) cite from Eliahou, Kervaire and Saffari.

**Existence at lengths `2^x 10^y 26^z`** (`golay_exists`, Turyn 1974). Turyn's product (`golay_mul`,
`Labs.Turyn`) takes pairs `(a, b)` of length `m` and `(c, d)` of length `n`, sets `p = (c + d)/2`,
`q = (c - d)/2` (one of them zero at each place), and
`e_{ni+j} = a_i p_j + b_i q_j`, `f_{ni+j} = b_{m-1-i} p_j - a_{m-1-i} q_j`. In polynomials,
`E Ē + F F̄ = (A Ā + B B̄)(Xⁿ)(P P̄ + Q Q̄) = 2mn X^{mn-1}`. The pairs of lengths 2, 10 and 26 (Golay 1961) are
checked by kernel evaluation.

**Sums and parity.** A Golay pair has `S_a² + S_b² = 2L` (`golay_sq_sum`) and, for `L ≥ 2`, even length
(`golay_even`, Golay 1961): modulo 4 the term products satisfy `P_a(k) P_b(k) = (-1)^{L-k}`, so neighbouring
lags give `a_j a_{L-1-j} b_j b_{L-1-j} = -1` for every `j`, impossible at the middle of an odd length.

**Concatenation and Rudin–Shapiro.** For a Golay pair `(a, b)` of length `L`, `(a | b, a | -b)` is a Golay pair
of length `2L` with `E(a | b) = L² - 2E(a)` (`golay_cat_energy`). In `ℤ[X]`,
`S S̄ = A B̄ + 2L X^{2L-1} + X^{2L} B Ā`, and the squared coefficients of `A B̄` sum to
`∑_k C_a(k) C_b(k) = L² - 2E(a)` because `(A B̄)(B Ā) = (A Ā)(B B̄)`.

- Rudin–Shapiro sequences of length `N = 2^m` (`rs_energy`, Littlewood 1966): `6E = 4^m - (-2)^m`, so for `m ≥ 1`
  the merit factor `N²/(2E) = 3 · 4^m/(4^m - (-2)^m)` tends to 3.
- From any seed Golay pair of length `L` (`iter_energy`), `m` doublings give
  `6E = L²(4^m - (-2)^m) + 6(-2)^m E(a)`, so the merit factor tends to 3 whatever the seed.

**Legendre sequences** (`legendre_corr`). For an odd prime `p` and `0 < k < p`, the Legendre sequence
(`s_0 = 1`, `s_i = χ(i)`) has `C_k + C_{p-k} = -1 + χ(k) + χ(-k)`, its periodic autocorrelation, from the
character sum `∑_u χ(u) χ(u + k) = ∑_{u ≠ 0} χ(1 + k/u) = -1`. For `p ≡ 3 (mod 4)` this is `-1` at every lag
(`legendre_corr_three`). The same holds for every rotation `i ↦ s_{i+r}` (`legendre_rot_corr`), which covers
the shifted Legendre sequences used as merit-factor seeds.

**m-sequences** (`mseq_corr`). For a finite field `F` of characteristic 2 with `N + 1` elements and `α` of
order `N`, the sequence `s_i = (-1)^{tr(α^i)}` has `C_k + C_{N-k} = -1` for every `0 < k < N`. The product
`s_i s_{i+k}` is the additive character `(-1)^{tr x}` at `x = α^i (1 + α^k)`, which runs over `Fˣ` as `i` runs
over `0, …, N - 1`, and the nontrivial character sums to `-1` there.

**Difference sets** (`dseq_corr`). For `D ⊆ ℤ/v` with `|D| = k` and `|D ∩ (D - t)| = λ` at every `t ≠ 0`, the
sequence that is `-1` on `D` and `1` off it has `C_t + C_{v-t} = v - 4(k - λ)` for `0 < t < v`, from
`s_u s_{u+t} = 1 - 2[u ∈ D] - 2[u + t ∈ D] + 4[u ∈ D][u + t ∈ D]`. The m-sequences, and the Legendre sequences
of primes `p ≡ 3 (mod 4)` with their rotations (Paley difference sets), are cases of this; for `p ≡ 1 (mod 4)`
the Legendre formula above stands on its own.

**Perfect binary arrays** (`perfect_card`). The same expansion works over any finite abelian group. A `±1`
function whose periodic correlations vanish at every nonzero shift (a perfect binary array; in `ℤ/v`, a
circulant Hadamard matrix), on a finite abelian group of order greater than one, lives on a group of order
`4u²`: summing the correlations gives `(∑ s)² = |G|`, and each correlation is `≡ |G| (mod 4)`. This is the
group form of the `4t²` in `barker_length`.

## 4. Barker and Golay arrays

For an array `a` with entries `±1`, the correlation at lag `u` is `C(u) = ∑_i a_i a_{i+u}`, and a Barker array
has `|C(u)| ≤ 1` at every nonzero lag.

**Two dimensions** (Davis, Jedwab and Smith 2007). An `s × t` Barker array with `s, t > 1` is `2 × 2`
(`barker_array`), and one exists (`barker_array_two_two`). In energy form, the off-peak energy is at least
`st - (st mod 2)` (`arrayEnergy_ge`), with equality exactly for Barker arrays (`arrayEnergy_eq_iff`), and at
least `st - (st mod 2) + 4` when `s, t > 1` and the size is not `2 × 2` (`arrayEnergy_ge_add_four`).

**Three or more dimensions** (Jedwab and Parker 2007). With at least three sides, all greater than one, no
Barker array exists (`no_barker_box`). For arrays on coordinate lists (`IsBarkerBox`), listing each `s × t`
slice column by column turns an `s × t × s₁ × ⋯` Barker array into an `st × s₁ × ⋯` one (`barkerBox_merge`).
At the lag `x + s y` (`0 ≤ x < s`) the merged correlation is `C(x, y, v) + C(x - s, y + 1, v)`; the overlaps
`t - |y|` and `t - |y + 1|` differ by one, so one of the two correlations has even overlap and is zero. Merging
down to two dimensions leaves a Barker array whose first side is at least 4, which `barker_array` excludes.

**Energy floors in every dimension** (`boxEnergy_ge`, `boxEnergy_eq_iff`, `boxEnergy_ge_add_three`). The
off-peak energy of a binary array of any dimension is at least the number of nonzero lags with odd overlap
`∏ (s_k - |u_k|)`, with equality exactly for Barker arrays, and at least that number plus three when there are
three or more sides, all greater than one.

**Golay array pairs** (`IsGolayBox`: two binary arrays whose correlations add to zero at every nonzero lag).

- The same merge works (`golayBox_merge`): each of the two merged correlations is a pair-sum of zero. Merging
  down to one dimension gives a Golay sequence pair of length `s₁ ⋯ s_d`, so no prime `≡ 3 (mod 4)` divides the
  size of a Golay array pair of any dimension (`golay_box_prime`; `golay_prime` is the case `d = 1`), and the
  size is even once it is at least 2 (`golay_box_even`).
- Conversely, Golay array pairs exist with any sides `2^x 10^y 26^z`, in every dimension (`golay_box_exists`).
  A Golay sequence pair `(a, b)` of length `m` and a Golay array pair `(C, D)` with sides `σ` give one with
  sides `m :: σ`: with `p = (a + b)/2` and `q = (a - b)/2` (entries in `{0, ±1}`, disjoint supports),
  `A(i, l) = p_i C(l) + q_i D(l)` and `B(i, l) = p_{m-1-i} D(l) - q_{m-1-i} C(l)`. Correlations of products
  factor, reversing `p` and `q` cancels the cross terms, and the pair-sum at lag `(u, v)` is
  `(c_p + c_q)(u) · (C_C + C_D)(v)`. The induction starts from the empty box; this is Turyn's product one
  dimension up.
- This condition is sufficient; the formalization does not prove it necessary. The necessary condition proved
  here is `golay_box_prime`. A Golay pair at the product length is not enough: an exhaustive search
  (`scripts/golay_array_search.py`, not a Lean claim) unmerges every Golay sequence pair of length 10, 20 and
  26 and finds no Golay array pair of size 2 × 5, 4 × 5 or 2 × 13 (nor their transposes), but 512 of size
  2 × 10. Every size found has each side a Golay length, as in `golay_box_exists`.

**The array energy modulo 16** (`arrayEnergy_mod_thirtytwo`). For an `s × t` array the energy `E` (over all
nonzero lags, so even) is determined modulo 16 by four sums `S`, `S_r`, `S_c`, `S_rc` of `a_{ij}`,
`(-1)^i a_{ij}`, `(-1)^j a_{ij}` and `(-1)^{i+j} a_{ij}`. With `O` the number of nonzero lags whose overlap
`(s - |u|)(t - |v|)` is odd,

`2E ≡ 2O + 3(S² - st) + (-1)^s (S_r² - st) + (-1)^t (S_c² - st) - (-1)^(s+t) (S_rc² - st) (mod 32)`.

The proof is the one-dimensional one in two variables: the identity `S_χ² = ∑_{u,v} χ(u, v) C(u, v)` for each
of the four characters, `C(u, v) ≡ (s - |u|)(t - |v|) (mod 2)`, a per-lag congruence
`2C² ≡ 2ε + 4C(1 - ε) (mod 16)` (`ε` the overlap parity), and the pairing `C(-u, -v) = C(u, v)` for the last
factor of 2. The even-overlap indicator `1 - (1 - (-1)^{s+u})(1 - (-1)^{t+v})/4` is a combination of the four
characters. For `s = 1` it is the mod-8 law for sequences. Sampling suggests (not proved) that the four sums
also fix `E` modulo 32 when `st` is odd, or `s = 2` and `t` is odd, and not otherwise.

## 5. Dual certificates for branch and bound

- **Fenchel–Young** (`young`): `l x - phiStar(l) ≤ phi(x)` for the per-lag penalty `phi(x) = max(|x| - Q, b)²`,
  proved for every `b ≥ 0`. `phiStar` is the exact convex conjugate of `phi` only when also `Q + b ≥ 0`;
  otherwise it is just an upper bound, used through `young`.
- **Box dual certificate** (`box_dual_certificate`): a lower bound on `∑_t C_t²` over every completion of a
  partial sign assignment, for arbitrary multipliers.
- **Free-product transfer** (`mb_dual_certificate`): a variant that moves weight from quadratic free-sign
  products onto linear terms. It assumes each lag is affine in the free signs plus a sum of free-sign products,
  `C_t = x_t + ∑_j A_{tj} s_j + ∑_{(j, j') ∈ E_t} s_j s_{j'}`, with per-lag floors `0 ≤ b_t ≤ |C_t|` and
  transfer weights `|ν_{t,e}| ≤ |λ_t|`.

## Building

`lake build` builds Challenge, Solution and the library (`Labs/`) on Lean v4.37.0-rc2 with Mathlib `a7bad5ae`.
All compared theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # Challenge, Solution and the library
lake comparator --config comparator.json    # the registry's check: Solution proves Challenge's statements
```

The two scripts in `scripts/` need Python 3 with numpy. They are the exhaustive checks quoted above, not Lean
claims.

## Background and what is new

**Prior results formalized here.** Skew-symmetric sequences of odd length and the vanishing of their odd-lag
autocorrelations are due to Golay (1972); `corr_odd_eq_zero` proves the vanishing for any integer-valued
skew-symmetric sequence, without the `±1` condition. The mod-4 and mod-8 congruences for skew sequences follow
from `s_i² = 1` by elementary counting, in the tradition of Turyn and Storer (1961). The odd Barker theorem is
Turyn and Storer's, proved here along Schmidt and Willms. The Golay results are Golay's, Turyn's and Eliahou,
Kervaire and Saffari's. The Barker array theorem was conjectured by Alquaddoomi and Scholtz (1989) and proved by
Davis, Jedwab and Smith (2007); `barker_array` follows their proof, arranged as one row lemma (library lemma
`Labs.BarkerArray.row_facts`) applied to the array and to its transpose, with Dmitriev's bound
`|∑_j a_j ζ^j| ≤ t - |∑_j a_j|` (for a primitive `t`-th root `ζ`) used for every odd `t`. The theorem in three
or more dimensions is Jedwab and Parker's.

**What we have not found stated.**

- The general mod-8 form. It uses that an even `C` has `C² ≡ 2C (mod 8)` and an odd one `C² ≡ 1`, and the
  identity `(∑ s_i)² = N + 2 ∑_k C_k` applied to `s` and to its alternation `(-1)^i s_i`.
- The mod-16 forms, for odd and even length, and the skew-symmetric form modulo 32. (arXiv:2106.03377, "On the
  skew-symmetric binary sequences and the merit factor problem", gives exact energy changes under flips of
  skew-symmetric sequences, with terms that depend on individual signs.)

No priority is claimed for the other congruences, nor for the energy floors, which follow from the same
congruences.

**Dual certificates.** The box and free-product transfer certificates are lower bounds for pruning a
branch-and-bound search for the minimum energy, a problem surveyed by Mertens (1996) and Packebusch and Mertens
(2016). They adapt standard box and convex-conjugate bounds, and the affine (McCormick 1976) lower bounds for a
product of two signs, to this problem; whether these certificates have appeared before is unknown.
