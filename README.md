# binary-autocorrelation-lean

Lean 4 formalization of autocorrelation congruences, energy floors and Fenchel-dual lower bounds for
binary sequences `s ∈ {-1, 1}^N`, with aperiodic autocorrelations `C_k = ∑_{i < N-k} s_i s_{i+k}` and
energy `E = ∑_{k=1}^{N-1} C_k²`, and of the Barker array theorem for binary arrays in two and in more dimensions.

The low-autocorrelation binary sequence problem (LABS) asks for the sequence of length `N` with the least
energy, equivalently the largest merit factor `N²/(2E)`. It comes from pulse compression in radar and sonar and
from synchronization codes, and in statistical physics it is a spin glass without disorder (the Bernasconi
model; Packebusch and Mertens 2016 survey the exact searches). It is also a benchmark for quantum
optimization: Shaydulin et al. (Science Advances 2024, arXiv:2308.02342) compare the scaling of QAOA in
noiseless simulations up to 40 qubits with that of branch-and-bound solvers, the best exact classical method,
and report evidence of a better quantum scaling. They do not demonstrate a hardware speedup. Exact optima are
known only up to moderate `N`, and every exact claim, classical or quantum, rests on a search pruned by bounds
of the kind proved here: energy congruences, energy floors and dual certificates. The record lengths below
(`N = 67`-`71`, and skew `N = 121, 125`) are those of current exact searches.

## Results

1. **Skew-symmetric sequences** (length `2c + 1`, `s_{c+j} = (-1)^j s_{c-j}`): odd-lag
   autocorrelations vanish (`corr_odd_eq_zero`), even-lag ones satisfy `C_k ≡ 2c + 1 (mod 4)`
   (`corr_even_mod_four`), and `E ≡ c (mod 8)` (`energy_skew_mod_eight`). For every sign sequence `C_k ≡ N - k (mod 2)`
   (`corr_mod_two`) and `C_k + C_{N-k} ≡ N (mod 4)` (`pair_mod_four`), the congruence behind the node pair bound
   of the record searches. Modulo 32 the energy is a
   function of the sum `S = ∑ s_i` alone: `E ≡ 3S² + 5c - 3` for `c` even and `E ≡ S² + c - 1` for `c` odd
   (`energy_mod_thirtytwo_skew`). The proof is an induction on `c`: a skew sequence of centre `c + 1` is
   one of centre `c` with a new end pair `(a, (-1)^(c+1) a)`, which adds `2a s_{k-1}` to each even-lag
   correlation, so `ΔE = 4c + 1 + 4a ∑_{k even} s_{k-1} C_k`; modulo 32 this needs only `C_k ≡ N (mod 4)`
   at even lags, `∑_k C_k = (S² - N)/2` and the odd-position sum, which is `0` or `S` by the parity of `c`
   (`sumOdd_skew`, `sumEven_skew`). The modulo-16 shadow of this also follows from result 2
   (`energy_mod_sixteen_skew`). Modulo 64 no such statement holds, even with the sums over position
   classes modulo 4 or 8 (exhaustive check, `N ≤ 27`).
   **The skew energy as a sum of squares.** Writing each even-lag correlation as `C_k = r + 4 m_k`, with
   `r = ±1 ≡ N (mod 4)`, gives `C_k² = 2 r C_k - 1 + 16 m_k²` lag by lag, so
   `E = 2 r ∑_k C_k - c + 16 ∑ m_k²` exactly (`energy_skew_squares`), and with `2 ∑_k C_k = S² - N`
   (`two_sum_corr`, any sign sequence) `E = r (S² - N) - c + 16 ∑ m_k²`. The mod-32 theorem is the parity of
   `∑ m_k`, which `S` fixes; modulo 64 what is left is the number of `m_k` that are odd, modulo 4
   (`energy_skew_mod_sixtyfour`). The `m_k` are integers, so `m² ≥ |m|` and
   `2E ≥ 2r (S² - N) - 2c + 4 |S² - N - 2cr|` (`energy_skew_floor_sum`). For `c > 0` this is strictly above
   Cauchy-Schwarz, `E ≥ (S² - N)² / (4c)`, when `0 < |∑ m_k| < c`, and equal to it when `|∑ m_k|` is `0` or `c`.
   The secant bound `m² ≥ (2q + 1)|m| - q(q + 1)` for integers gives, for every `q ≥ 0`,
   `E ≥ 2rT - c + 4(2q + 1)|T - cr| - 16c q(q + 1)` with `T = ∑_k C_k` (`energy_skew_floor_balanced`); at
   `q = ⌊|∑ m_k| / c⌋` this is the least `∑ m²` over integers with the given sum. At the record lengths this is a new cut on the sum:
   a skew-symmetric sequence with `E < 844` at `N = 121`, or `E < 846` at `N = 125`, has `|S| ≤ 21`
   (`skew121_sum_le`, `skew125_sum_le`); Cauchy-Schwarz allows `|S| = 23`.
2. **The energy modulo 16, every length.** With `S₀` and `S₁` the sums of the signs at even and at odd
   positions:
   - `E ≡ ⌊N/2⌋ (mod 4)` (`energy_mod_four`), and for `N ≡ 2 (mod 4)`, `E ≡ 3N/2 - 2 (mod 8)`
     (`energy_mod_eight`);
   - modulo 8, `E ≡ N/2 - N + S₀² + S₁²` for even `N` (`energy_mod_eight_even`) and
     `E ≡ (N - 1)/2 + 2 S₀ S₁` for odd `N` (`energy_mod_eight_odd`);
   - modulo 16, for odd `N`, `E ≡ E(1) + (S₀² - n₀²) + (S₁² - n₁²) + 2 (N - 3) (n₁ - S₁)` with
     `n₀ = (N + 1)/2`, `n₁ = (N - 1)/2` (`energy_mod_sixteen_odd`);
   - modulo 16, for even `N`, the sums need one more parity: with `m = N/2` and `P` the product of `s_i`
     over the mirror-pair positions (those with `i' = min(i, N - 1 - i)` satisfying
     `i' + [m even] ≡ 1, 2 (mod 4)`), `E ≡ E(1) + (S₀² - m²) + (S₁² - m²) + 4 (1 - P)`
     (`energy_mod_sixteen_even`).

   Both mod-16 proofs write `s_i = 1 - 2 z_i`, so that `C_k = (N - k) - 2 L_k + 4 M_k` with `L_k` linear and
   `M_k` the correlation of the bits, and `C_k² ≡ (N - k)² - 4 (N - k) L_k + 4 L_k² + 8 (N - k) M_k`. The off-
   diagonal Gram coefficients of `∑_k L_k²` are even for odd `N` and odd for even `N`; the `M` terms give
   `4 (w₀² + w₁²) - 4 w` or `8 w₀ w₁` through `(∑ z)² = ∑ z² + 2 ∑_k M_k` and its alternation; and the linear
   coefficient is a function of the position's parity (odd `N`) or of `i' mod 4` (even `N`, through
   `i'(i' + 3 - 2m)`), which is where `P` comes from. Modulo 32 none of this continues for general
   sequences: the fifth binary digit of `E` has degree 4 over `GF(2)` in the bits (`N ≤ 15`), and no
   function of the class sums modulo 2, 4 or 8 fixes it (`N ≤ 21`).

   *Record lengths.* Every exhaustive run uses one threshold, the largest admissible energy below the
   record. The classes split it:

   | `N` | record | one class (mod 4 or 8) | by class (mod 16, or mod 32 for skew) | theorem |
   |---|---|---|---|---|
   | 67 | 241 | 237 | 225, 229, 233, 237 | `energy_mod_sixteen_67` |
   | 68 | 250 | 246 | 234, 238, 242, 246 | `energy_mod_sixteen_even` |
   | 70 | 295 | 287 | 279, 287 | `energy_mod_sixteen_70` |
   | 121 skew | 844 | 836 | 812, 820, 828, 836 | `skew121_cut32` |
   | 125 skew | 846 | 838 | 814, 822, 830, 838 | `skew125_cut32` |

   At `N = 67` the class is `S₀² + S₁² (mod 16)`; at `N = 121, 125` it is `S mod 16`
   (`skew121_cut`, `skew125_cut` give the coarser split by `S mod 8`). The worst class keeps the old
   threshold, so the split speeds a search up only where the class is fixed, near the leaves: in a model
   branch and bound it removed 1-11% of nodes, at no cost per node. For even `N` the mirror-product bit adds
   little over the modulo-8 split: 20% at `N = 24`, 0-5% at `N = 26`-`34` and none at `N = 36, 38`.

   The moduli stop there. Modulo 64 the skew energy is not a function of `S`: at each length two skew
   sequences with the same sum have energies `32` apart modulo `64` (`skew121_no_mod64`: `S = 1`,
   `E = 5740, 9228`; `skew125_no_mod64`: `S = 5`, `E = 11134, 8798`; energies checked by kernel evaluation in
   `Labs.Sharp`). An exhaustive count (`scripts/residue_statistics.py`, not a Lean claim) finds the same
   boundary for coarse statistics generally: the sums over positions `i ≡ r (mod m)`, `m ≤ 16`, determine
   the skew energy modulo 32 (already for `m = 1`, the sum `S`) but, for no `m ≤ 16`, modulo 64 (`N = 21, 25`); for
   general sequences at `N = 19` the even and odd sums (`m = 2`, and so every `m ≤ 16` that is even) determine the
   energy modulo 16, and no `m ≤ 16` determines it modulo 32. As Boolean functions of the free spins, the next binary digit has algebraic degree
   4 (skew, modulo 64, `N = 17`-`29`) and 4 (general, modulo 32, `N = 6`-`21`), against 2 for the digits
   used here; it stays determined only when at most the middle 2 (skew) or 8 (general) spins are free.
   The same holds at every general record length `N = 67`–`71` (`general67_no_mod32` to `general71_no_mod32`):
   two sequences with the same `(S₀, S₁)`, and for even `N` the same mirror product `P`, have energies `16`
   apart modulo `32` (at `N = 67`, `(S₀, S₁) = (-2, 5)` and `E = 1693, 2573`).
   So at these lengths and moduli the listed statistics do not determine the energy residue for every
   admissible sequence. (For skew sequences, what does fix it modulo 64 is in result 1: `S` together with the
   number of odd quarter-offsets `m_k`, modulo 4.)
3. **Energy floors**: `E ≥ ⌊N/2⌋` (`energy_ge_half`), with equality exactly when every off-peak
   `|C_k| ≤ 1`, that is for Barker sequences (`energy_eq_half_iff`). For `N ≡ 2 (mod 4)`,
   `E ≥ (3N - 4)/2` (`energy_ge_of_two_mod_four`): at an even lag `C_k` and `C_{N-k}` are even with
   `C_k + C_{N-k} ≡ 2 (mod 4)`, so not both vanish. The bound is attained at `N = 2, 6, 10, 14, 18`
   (`two_mod_four_floor_attained`).
   For odd `N` the floor is reached only at `N = 1, 3, 5, 7, 11, 13`: a Barker sequence of odd length has
   one of these lengths (`barker_odd`, Turyn and Storer 1961), and each occurs (`barker_odd_iff`). The
   proof (`Labs.OddBarker`) follows Schmidt and Willms (2015), in the products `d_k = A_k A_{k+1}` of
   neighbours: the ends mirror each other, `d_{N-k} = -d_k`, from `C_k + C_{N-k} ≡ N (mod 4)`; products
   double, `d_k = d_{2k}`, from a signed sum `∑ (-1)^i x_i ≡ (m mod 2) + ∏ x - 1 (mod 4)`; with `A_1 = A_2 = 1`,
   `p` the first run length and `q` the first sign change off the multiples of `p`, both are odd and
   `2q - 3 ≤ N`; one summation by parts over `C_{N-v+1} - C_{N-v-1}` (`v = p + q`) gives
   `-8A_q - 2A_v + 2A_{v+1} = 0` unless `N ≤ p + q + 1`; and the few remaining `(p, q, N)` leave
   `N = 7, 11, 13`.
   Every odd Barker sequence is skew-symmetric (`barker_skew`): from the same mirror relation,
   `s_{c-j} s_{c+j} = s_0 s_{2c} (-1)^{c-j}`, and `s_0 s_{2c} ≡ 1 - 2c (mod 4)` gives `s_0 s_{2c} = (-1)^c`, so
   `s_{c+j} = (-1)^j s_{c-j}` (`IsSkew c s`). The Barker sequences are therefore the odd-length floor of
   the skew class whose congruences (results 1 and 2) give the skew cuts at `N = 121` and `125`.
   For every length (`barker_length`): a Barker sequence has `N ∈ {1, 2, 3, 4, 5, 7, 11, 13}` or
   `N = 4t²`. For `N ≡ 2 (mod 4)` the floor above exceeds `N/2` from `N = 6`; for `N ≡ 0 (mod 4)` each odd
   lag pairs with `N - k` as `C_{N-k} = -C_k` and the even lags vanish, so `(∑ s_i)² = N` (`barker_sq_sum`).
   Golay pairs (`golay_prime`, Eliahou, Kervaire and Saffari 1990): if `±1` sequences `a, b` of length `L`
   have `C_a(k) + C_b(k) = 0` for `1 ≤ k < L`, no prime `p ≡ 3 (mod 4)` divides `L`. Over `𝔽_p` the
   polynomials satisfy `A Ā + B B̄ = 0`; after dividing out `gcd(A, B)`, coprimality gives `A₁ ∣ B̄₁` and
   `B̄₁ ∣ A₁`, so `B̄₁ = u A₁` with `u` constant and `u² = -1`. The even- and odd-indexed halves of a Barker
   sequence of length `N ≡ 0 (mod 4)` are a Golay pair of length `N/2`, so a Barker length `N > 13` is
   `4t²` with no prime factor `≡ 3 (mod 4)` in `t` (`barker_length_primes`).
   Conversely, Golay pairs exist at every length `2^x 10^y 26^z` (`golay_exists`, Turyn 1974). Turyn's
   product (`golay_mul`, `Labs.Turyn`) takes pairs `(a, b)` of length `m` and `(c, d)` of length `n`, sets
   `p = (c + d)/2`, `q = (c - d)/2` (one of them zero at each place) and
   `e_{ni+j} = a_i p_j + b_i q_j`, `f_{ni+j} = b_{m-1-i} p_j - a_{m-1-i} q_j`; in polynomials
   `E Ē + F F̄ = (A Ā + B B̄)(Xⁿ) (P P̄ + Q Q̄) = 2mn X^{mn-1}`. The pairs of lengths 2, 10 and 26 (Golay 1961)
   are checked by kernel evaluation.
   A Golay pair also has `S_a² + S_b² = 2L` (`golay_sq_sum`) and, for `L ≥ 2`, even length (`golay_even`,
   Golay 1961): modulo 4 the term products satisfy `P_a(k) P_b(k) = (-1)^{L-k}`, so neighbouring lags give
   `a_j a_{L-1-j} b_j b_{L-1-j} = -1` for every `j`, impossible at the middle of an odd length.
   The same proof covers integer complementary pairs (`complementary_prime`): if `C_a(k) + C_b(k) = 0` for
   `1 ≤ k < L`, a prime `p` divides the weight `∑ a_i² + ∑ b_i²` and none of the four end entries, then
   `p ≢ 3 (mod 4)`. For ternary pairs (entries `0, ±1`, ends `±1`) the weight has no prime factor
   `≡ 3 (mod 4)`, the form Gysin and Seberry (2001) cite from Eliahou, Kervaire and Saffari.
   Golay concatenation (`golay_cat_energy`): for a Golay pair `(a, b)` of length `L`, `(a | b, a | -b)` is
   a Golay pair of length `2L` and `E(a | b) = L² - 2E(a)`. In `ℤ[X]`, `S S̄ = A B̄ + 2L X^{2L-1} + X^{2L} B Ā`,
   and the squared coefficients of `A B̄` sum to `∑_k C_a(k) C_b(k) = L² - 2E(a)` because
   `(A B̄)(B Ā) = (A Ā)(B B̄)`. For the Rudin–Shapiro sequences of length `N = 2^m` (`rs_energy`,
   Littlewood 1966): `6E = 4^m - (-2)^m`, so the merit factor `N²/(2E) = 3 · 4^m/(4^m - (-2)^m)` tends to 3.
   From any seed Golay pair of length `L` (`iter_energy`), `m` doublings give
   `6E = L²(4^m - (-2)^m) + 6(-2)^m E(a)`, so the merit factor tends to 3 whatever the seed.
   Legendre sequences (`legendre_corr`): for an odd prime `p` and `0 < k < p`, the Legendre sequence
   (`s_0 = 1`, `s_i = χ(i)`) has `C_k + C_{p-k} = -1 + χ(k) + χ(-k)`, its periodic autocorrelation, from the
   character sum `∑_u χ(u) χ(u + k) = ∑_{u ≠ 0} χ(1 + k/u) = -1`. For `p ≡ 3 (mod 4)` this is `-1` at every
   lag (`legendre_corr_three`). The same holds for every rotation `i ↦ s_{i+r}` (`legendre_rot_corr`), which
   covers the shifted Legendre sequences used as merit-factor seeds.
   m-sequences (`mseq_corr`): for a finite field `F` of characteristic 2 with `N + 1` elements and `α` of
   order `N`, the sequence `s_i = (-1)^{tr(α^i)}` has `C_k + C_{N-k} = -1` for every `0 < k < N`. The product
   `s_i s_{i+k}` is the additive character `(-1)^{tr x}` at `x = α^i (1 + α^k)`, which runs over `Fˣ` as `i`
   runs over `0, …, N - 1`, and the nontrivial character sums to `-1` there.
   The m-sequences, and the Legendre sequences of primes `p ≡ 3 (mod 4)` with their rotations (Paley difference
   sets), are cases of difference-set sequences (`dseq_corr`); for `p ≡ 1 (mod 4)` the Legendre formula above
   stands on its own: for `D ⊆ ℤ/v` with `|D| = k` and
   `|D ∩ (D - t)| = λ` at every `t ≠ 0`, the sequence `-1` on `D`, `1` off it, has
   `C_t + C_{v-t} = v - 4(k - λ)`, from `s_u s_{u+t} = 1 - 2[u ∈ D] - 2[u + t ∈ D] + 4[u ∈ D][u + t ∈ D]`.
   The same expansion over any finite abelian group gives `perfect_card`: a `±1` function whose periodic
   correlations vanish at every nonzero shift (a perfect binary array, a circulant Hadamard matrix in `ℤ/v`)
   on a finite abelian group of order greater than one lives on a group of order `4u²`, since summing the correlations gives `(∑ s)² = |G|` and each correlation
   is `≡ |G| (mod 4)`. This is the group form of the `4t²` in `barker_length`.
4. **Barker arrays**: for an `s × t` array `a` with entries `±1` and two-dimensional correlations
   `C(u, v) = ∑_{i,j} a_{i,j} a_{i+u,j+v}`, a Barker array (`|C(u, v)| ≤ 1` off the origin) with
   `s, t > 1` is `2 × 2` (`barker_array`), and one exists (`barker_array_two_two`). In energy form:
   the off-peak energy is at least `st - (st mod 2)` (`arrayEnergy_ge`), with equality exactly for
   Barker arrays (`arrayEnergy_eq_iff`), and at least `st - (st mod 2) + 4` for `s, t > 1` and any size
   other than `2 × 2` (`arrayEnergy_ge_add_four`).
   With at least three sides, all greater than one, there are none (`no_barker_box`, Jedwab and Parker
   2007). For arrays on
   coordinate lists (`IsBarkerBox`), listing each `s × t` slice column by column turns an
   `s × t × s₁ × ⋯` Barker array into an `st × s₁ × ⋯` one (`barkerBox_merge`): at the lag `x + s y`
   (`0 ≤ x < s`) the merged correlation is `C(x, y, v) + C(x - s, y + 1, v)`, and since the overlaps
   `t - |y|` and `t - |y + 1|` differ by one, one of the two correlations has even overlap and is zero.
   Merging down to two dimensions leaves a Barker array whose first side is at least `4`, which
   `barker_array` excludes.
   The same merge works for Golay array pairs (`IsGolayBox`: two binary arrays whose correlations add to
   zero at every nonzero lag). Each of the two merged correlations is a pair-sum of zero, so the merged
   arrays are again a Golay pair (`golayBox_merge`). Merging down to one dimension gives a Golay sequence
   pair of length `s₁ ⋯ s_d`, so no prime `≡ 3 (mod 4)` divides the size of a Golay array pair of any
   dimension (`golay_box_prime`), with `golay_prime` as the case `d = 1`.
   The same reduction and `golay_even` make the size `s₁ ⋯ s_d` even once it is at least 2 (`golay_box_even`).
   Conversely, Golay array pairs exist with any sides `2^x 10^y 26^z`, in every dimension
   (`golay_box_exists`). A Golay sequence pair `(a, b)` of length `m` and a Golay array pair `(C, D)` with sides
   `σ` give one with sides `m :: σ`: with `p = (a + b)/2` and `q = (a - b)/2` (entries in `{0, ±1}`, disjoint
   supports), `A(i, l) = p_i C(l) + q_i D(l)` and `B(i, l) = p_{m-1-i} D(l) - q_{m-1-i} C(l)`. Correlations of
   products factor, reversing `p` and `q` cancels the cross terms, and the pair-sum at lag `(u, v)` is
   `(c_p + c_q)(u) · (C_C + C_D)(v)`. The induction starts from the empty box. This is Turyn's product one
   dimension up. The condition is sufficient; this entry does not prove it necessary. The necessary condition
   proved here is `golay_box_prime` (no prime `≡ 3 (mod 4)` divides the product of the sides).
   A Golay pair at the product length is not enough either. An exhaustive search (`scripts/golay_array_search.py`,
   not a Lean claim) unmerges every Golay sequence pair of length 10, 20 and 26 and finds no Golay array pair of
   size 2 × 5, 4 × 5 or 2 × 13 (nor their transposes). It finds 512 of size 2 × 10. Every size found has each side
   a Golay length, as in `golay_box_exists`.
   In energy form (`boxEnergy_ge`, `boxEnergy_eq_iff`, `boxEnergy_ge_add_three`): the off-peak energy
   of a binary array of any dimension is at least the number of nonzero lags with odd overlap
   `∏ (s_k - |u_k|)`, with equality exactly for Barker arrays, and at least that number plus three when
   there are three or more sides, all greater than one.
   The energy congruences extend to arrays. The energy `E` (over all nonzero lags, so even) is
   determined modulo 16 by four sums, `S`, `S_r`, `S_c`, `S_rc` of `a_{ij}`, `(-1)^i a_{ij}`, `(-1)^j a_{ij}` and
   `(-1)^{i+j} a_{ij}`: with `O` the number of nonzero lags whose overlap `(s - |u|)(t - |v|)` is odd,
   `2E ≡ 2O + 3(S² - st) + (-1)^s (S_r² - st) + (-1)^t (S_c² - st) - (-1)^(s+t) (S_rc² - st) (mod 32)`
   (`arrayEnergy_mod_thirtytwo`). The proof is the one-dimensional one in two variables: the identity
   `S_χ² = ∑_{u,v} χ(u, v) C(u, v)` for each of the four characters, `C(u, v) ≡ (s - |u|)(t - |v|) (mod 2)`, a
   per-lag congruence `2C² ≡ 2ε + 4C(1 - ε) (mod 16)` (`ε` the overlap parity), and the pairing
   `C(-u, -v) = C(u, v)` to gain the last factor of 2; the even-overlap indicator is
   `1 - (1 - (-1)^{s+u})(1 - (-1)^{t+v})/4`, a combination of the four characters. For `s = 1` it is the mod-8
   law of result 2. Sampling suggests (not proved) that the four sums also fix `E` modulo 32 when `st` is odd or
   `s = 2` and `t` is odd, as they do for odd lengths in one dimension, and not otherwise.
5. **Dual certificates for branch and bound**: the Fenchel-Young bound `l x - phiStar(l) ≤ phi(x)` for the
   per-lag penalty `phi(x) = max(|x| - Q, b)²` (`young`, proved for every `b ≥ 0`; `phiStar` is the exact convex
   conjugate of `phi` only when also `Q + b ≥ 0`, and otherwise just an upper bound used through `young`), a lower bound on `∑_t C_t²` over every
   completion of a partial sign assignment for arbitrary multipliers (`box_dual_certificate`), and a
   free-product transfer variant that moves weight from quadratic free-sign products onto linear
   terms (`mb_dual_certificate`). The latter assumes each lag is affine in the free signs plus a sum of
   free-sign products, `C_t = x_t + ∑_j A_{tj} s_j + ∑_{(j, j') ∈ E_t} s_j s_{j'}`, with per-lag floors
   `0 ≤ b_t ≤ |C_t|` and transfer weights `|ν_{t,e}| ≤ |λ_t|`.

## Building

`lake build` builds Challenge, Solution and the library (`Labs/`) on Lean v4.37.0-rc2 with Mathlib
`a7bad5ae`. All selected theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

```bash
lake exe cache get          # prebuilt Mathlib
lake build                  # Challenge, Solution and the library
lake comparator --config comparator.json   # the registry's check: Solution proves Challenge's statements
```

The two scripts in `scripts/` need Python 3 with numpy; they are exhaustive checks quoted above, not
Lean claims.

## Background and what is new

Skew-symmetric sequences of odd length and the vanishing of their odd-lag autocorrelations are due to
Golay (1972); `corr_odd_eq_zero` proves the vanishing for any integer-valued skew-symmetric sequence,
without the ±1 condition. The mod-4 and mod-8 congruences follow from `s_i² = 1` by elementary
counting, in the tradition of Turyn and Storer (1961). The general mod-8 form uses that an even `C`
has `C² ≡ 2C (mod 8)` and an odd one `C² ≡ 1`, and the identity `(∑ s_i)² = N + 2 ∑_k C_k` applied to
`s` and to its alternation `(-1)^i s_i`; we have not found it stated. The mod-16 form writes `s_i = 1 - 2 z_i`, so that
`C_k = (N - k) - 2 L_k + 4 M_k` with `L_k` linear and `M_k` the correlation of the bits; for odd `N` the
Gram coefficients of `∑_k L_k²` are even off the diagonal, so modulo 16 only linear terms and the
same-class pairs of `∑_k M_k` survive; we have not found it stated either, nor the even-length form or
the skew-symmetric form modulo 32 (arXiv:2106.03377, "On the skew-symmetric binary sequences and the merit factor problem", gives exact energy changes under
flips of skew-symmetric sequences, with terms that depend on individual signs). No priority is claimed for the
other congruences, nor for the energy
floors, which follow from the same congruences. The Barker array theorem was conjectured by Alquaddoomi
and Scholtz (1989) and proved by Davis, Jedwab and Smith (2007); `barker_array` follows their proof,
arranged as one row lemma (`Labs.BarkerArray.row_facts`) applied to the array and to its transpose,
with Dmitriev's bound `|∑_j a_j ζ^j| ≤ t - |∑_j a_j|` (for a primitive `t`-th root `ζ`) used for every
odd `t`. The box and
free-product transfer dual certificates are lower bounds for pruning a branch-and-bound search for
the minimum energy, a problem surveyed by Mertens (1996) and Packebusch and Mertens (2016). They adapt
standard box and convex-conjugate bounds and the affine (McCormick, 1976) lower bounds for a product
of two signs to this problem; whether these certificates have appeared before is unknown.
