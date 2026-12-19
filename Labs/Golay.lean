module

public import Labs.BarkerLength

/-!
# Golay pairs and the primes of a Barker length

A binary Golay pair of length `L` has `C_a(k) + C_b(k) = 0` for `1 ≤ k < L`. With `A = ∑ a_i X^i` and its
reverse, `A Ā + B B̄ = 2L X^{L-1}`, so for a prime `p ∣ L` the reductions satisfy `A Ā + B B̄ = 0` in
`𝔽_p[X]`. Dividing out `gcd(A, B)` leaves coprime `A₁, B₁` with `A₁ Ā₁ = -B₁ B̄₁`, so `A₁ ∣ B̄₁` and
`B̄₁ ∣ A₁`; hence `B̄₁ = u A₁` for a constant `u`, and `u² = -1`. So `p ≢ 3 (mod 4)` (Eliahou, Kervaire
and Saffari 1990). The even and odd halves of a Barker sequence of length `N ≡ 0 (mod 4)` are a Golay
pair of length `N/2`, so `N = 4t²` with no prime factor `≡ 3 (mod 4)` in `t`.
-/

@[expose] public section

open Polynomial Finset

namespace Labs.Golay

section field

variable {F : Type*} [Field F]

lemma reverse_reverse_of_coeff_zero {f : F[X]} (hf : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have ht : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hf)
  have hd : f.reverse.natDegree = f.natDegree := by rw [reverse_natDegree, ht, Nat.sub_zero]
  ext n
  rw [coeff_reverse, coeff_reverse, hd, revAt_invol]

lemma coeff_zero_of_dvd {f g : F[X]} (h : f ∣ g) (hg : g.coeff 0 ≠ 0) : f.coeff 0 ≠ 0 := by
  obtain ⟨c, rfl⟩ := h
  intro h0; apply hg; rw [mul_coeff_zero, h0, zero_mul]

/-- **The polynomial core.** Over a field, `A Ā + B B̄ = 0` with `A(0), B(0) ≠ 0` forces `-1` to be a
square. -/
theorem isSquare_neg_one {A B : F[X]} (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0)
    (h : A * A.reverse + B * B.reverse = 0) : IsSquare (-1 : F) := by
  classical
  have hB0 : B ≠ 0 := fun h0 ↦ hB (by rw [h0, coeff_zero])
  set g := GCDMonoid.gcd A B
  have hgA : g ∣ A := GCDMonoid.gcd_dvd_left A B
  have hgB : g ∣ B := GCDMonoid.gcd_dvd_right A B
  set A1 := A / g
  set B1 := B / g
  have hA1 : A = g * A1 := (EuclideanDomain.mul_div_cancel' (fun h0 ↦ hB0 (by
    rw [h0] at hgB; exact zero_dvd_iff.mp hgB)) hgA).symm
  have hB1 : B = g * B1 := (EuclideanDomain.mul_div_cancel' (fun h0 ↦ hB0 (by
    rw [h0] at hgB; exact zero_dvd_iff.mp hgB)) hgB).symm
  have hcop : IsCoprime A1 B1 := isCoprime_div_gcd_div_gcd hB0
  have hg0 : g.coeff 0 ≠ 0 := coeff_zero_of_dvd hgA hA
  have hA10 : A1.coeff 0 ≠ 0 := coeff_zero_of_dvd ⟨g, by rw [hA1, mul_comm]⟩ hA
  have hB10 : B1.coeff 0 ≠ 0 := coeff_zero_of_dvd ⟨g, by rw [hB1, mul_comm]⟩ hB
  have hgne : g * g.reverse ≠ 0 := mul_ne_zero (fun h0 ↦ hg0 (by rw [h0, coeff_zero]))
    (fun h0 ↦ hg0 (by rw [reverse_eq_zero] at h0; rw [h0, coeff_zero]))
  have key : A1 * A1.reverse = -(B1 * B1.reverse) := by
    rw [hA1, hB1, reverse_mul_of_domain, reverse_mul_of_domain] at h
    have : (g * g.reverse) * (A1 * A1.reverse + B1 * B1.reverse) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hgne
    · exact eq_neg_of_add_eq_zero_left h0
  -- `A₁ ∣ B̄₁` and `B₁ ∣ Ā₁`
  have h1 : A1 ∣ B1.reverse := by
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨-A1.reverse, by linear_combination key⟩
  have h2 : B1 ∣ A1.reverse := by
    apply hcop.symm.dvd_of_dvd_mul_left
    exact ⟨-B1.reverse, by linear_combination key⟩
  have h2' : B1.reverse ∣ A1 := by
    obtain ⟨c, hc⟩ := h2
    refine ⟨c.reverse, ?_⟩
    rw [← reverse_mul_of_domain, ← hc, reverse_reverse_of_coeff_zero hA10]
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h1 h2'
  -- `B̄₁ = A₁ u` with `u` a nonzero constant
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hBr : B1.reverse = A1 * C a := by rw [← hu, ← hau]
  have hB1' : B1 = A1.reverse * C a := by
    rw [← reverse_reverse_of_coeff_zero hB10, hBr, reverse_mul_of_domain, reverse_C]
  have hne : A1 * A1.reverse ≠ 0 := mul_ne_zero (fun h0 ↦ hA10 (by rw [h0, coeff_zero]))
    (fun h0 ↦ hA10 (by rw [reverse_eq_zero] at h0; rw [h0, coeff_zero]))
  have : (A1 * A1.reverse) * C (1 + a * a) = 0 := by
    rw [C_add, C_mul, C_1]
    have := key
    rw [hBr, hB1'] at this
    linear_combination this
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hne
  · rw [C_eq_zero] at h0
    exact ⟨a, by linear_combination -h0⟩

/-- The square `[0, L)²` as two triangles: `i = j + k` and `j = i + k + 1`. -/
lemma sum_square {M : Type*} [AddCommMonoid M] (L : ℕ) (g : ℕ → ℕ → M) :
    ∑ i ∈ range L, ∑ j ∈ range L, g i j =
      ∑ k ∈ range L, ∑ j ∈ range (L - k), g (j + k) j +
        ∑ k ∈ range (L - 1), ∑ i ∈ range (L - 1 - k), g i (i + k + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have e1 : ∑ k ∈ range (L + 1), ∑ j ∈ range (L + 1 - k), g (j + k) j =
        ∑ k ∈ range L, ∑ j ∈ range (L - k), g (j + k) j + ∑ j ∈ range (L + 1), g L j := by
      have : ∀ k ∈ range (L + 1), ∑ j ∈ range (L + 1 - k), g (j + k) j =
          ∑ j ∈ range (L - k), g (j + k) j + g L (L - k) := by
        intro k hk; rw [mem_range] at hk
        rw [show L + 1 - k = L - k + 1 by omega, sum_range_succ, show L - k + k = L by omega]
      rw [sum_congr rfl this, sum_add_distrib, sum_range_succ (fun k ↦ ∑ j ∈ range (L - k), _),
        Nat.sub_self, range_zero, sum_empty, add_zero]
      congr 1
      exact sum_range_reflect (fun j ↦ g L j) (L + 1)
    have e2 : ∑ k ∈ range (L + 1 - 1), ∑ i ∈ range (L + 1 - 1 - k), g i (i + k + 1) =
        ∑ k ∈ range (L - 1), ∑ i ∈ range (L - 1 - k), g i (i + k + 1) + ∑ i ∈ range L, g i L := by
      rw [show L + 1 - 1 = L by omega]
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · simp
      have : ∀ k ∈ range L, ∑ i ∈ range (L - k), g i (i + k + 1) =
          ∑ i ∈ range (L - 1 - k), g i (i + k + 1) + g (L - 1 - k) L := by
        intro k hk; rw [mem_range] at hk
        rw [show L - k = L - 1 - k + 1 by omega, sum_range_succ, show L - 1 - k + k + 1 = L by omega]
      rw [sum_congr rfl this, sum_add_distrib]
      congr 1
      · rw [show L = L - 1 + 1 by omega, sum_range_succ, show L - 1 + 1 - 1 = L - 1 by omega]
        simp
      · exact sum_range_reflect (fun i ↦ g i L) L
    rw [e1, e2, sum_range_succ (fun i ↦ ∑ j ∈ range (L + 1), g i j)]
    have : ∑ x ∈ range L, ∑ j ∈ range (L + 1), g x j =
        ∑ x ∈ range L, ∑ j ∈ range L, g x j + ∑ x ∈ range L, g x L := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun x _ ↦ sum_range_succ _ _
    rw [this, ih]
    abel

variable (R : Type*) [CommRing R]

/-- `A = ∑_{i < L} s_i X^i` over `R`. -/
noncomputable def pol (L : ℕ) (s : ℕ → ℤ) : R[X] := ∑ i ∈ range L, C ((s i : R)) * X ^ i

/-- The reversed polynomial `∑_{i < L} s_i X^{L-1-i}`. -/
noncomputable def rpol (L : ℕ) (s : ℕ → ℤ) : R[X] :=
  ∑ i ∈ range L, C ((s i : R)) * X ^ (L - 1 - i)

/-- `A Ā` collects the correlations: `∑_k C_k X^{L-1+k} + ∑_{k ≥ 1} C_k X^{L-1-k}`. -/
lemma pol_mul_rpol (L : ℕ) (s : ℕ → ℤ) :
    pol R L s * rpol R L s =
      ∑ k ∈ range L, C ((corr L s k : ℤ) : R) * X ^ (L - 1 + k) +
        ∑ k ∈ range (L - 1), C ((corr L s (k + 1) : ℤ) : R) * X ^ (L - 2 - k) := by
  rw [pol, rpol, sum_mul_sum,
    sum_square L (fun i j ↦ C ((s i : R)) * X ^ i * (C ((s j : R)) * X ^ (L - 1 - j)))]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    rw [corr, Int.cast_sum, map_sum, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [show L - 1 + k = j + k + (L - 1 - j) by omega, pow_add]
    push_cast; rw [C_mul]; ring
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    rw [corr, show L - (k + 1) = L - 1 - k by omega, Int.cast_sum, map_sum, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [show L - 2 - k = i + (L - 1 - (i + k + 1)) by omega, pow_add,
      show i + (k + 1) = i + k + 1 by omega]
    push_cast; rw [C_mul]; ring

lemma coeff_pol (L : ℕ) (s : ℕ → ℤ) (n : ℕ) :
    (pol R L s).coeff n = if n < L then ((s n : ℤ) : R) else 0 := by
  simp only [pol, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]; simp [mem_range]

/-- The reverse of `A` is `Ā` when the last term is nonzero. -/
lemma reverse_pol (L : ℕ) (s : ℕ → ℤ) (hL : 1 ≤ L) (hs : ((s (L - 1) : ℤ) : R) ≠ 0) :
    (pol R L s).reverse = rpol R L s := by
  have hd : (pol R L s).natDegree = L - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [coeff_pol, if_neg (by
        have : L - 1 < n := by exact_mod_cast hn
        omega)]
    · rw [coeff_pol, if_pos (by omega)]; exact hs
  ext n
  rw [coeff_reverse, hd, coeff_pol]
  simp only [rpol, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hn : n ≤ L - 1
  · rw [revAt_le hn]
    rw [sum_eq_single (L - 1 - n)]
    · rw [if_pos (by omega), if_pos (by omega)]
    · intro b hb hne; rw [mem_range] at hb; rw [if_neg (by omega)]
    · intro h; rw [mem_range] at h; omega
  · rw [revAt_eq_self_of_lt (by omega)]
    rw [if_neg (by omega)]
    exact (sum_eq_zero fun i hi ↦ by rw [mem_range] at hi; rw [if_neg (by omega)]).symm

end field

lemma corr_zero_sign {L : ℕ} {s : ℕ → ℤ} (hs : IsSign L s) : corr L s 0 = L := by
  unfold corr
  rw [Nat.sub_zero, show (L : ℤ) = ∑ _i ∈ range L, (1 : ℤ) by simp]
  exact sum_congr rfl fun i hi ↦ by
    rcases hs i (mem_range.mp hi) with h | h <;> simp [h]

lemma cast_sign_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ} (hx : x = 1 ∨ x = -1) : ((x : ℤ) : ZMod p) ≠ 0 := by
  rcases hx with rfl | rfl <;> simp

/-- **Golay lengths** (Eliahou, Kervaire and Saffari 1990). If two `±1` sequences of length `L ≥ 1` have
`C_a(k) + C_b(k) = 0` for every `1 ≤ k < L`, then no prime `p ≡ 3 (mod 4)` divides `L`. -/
theorem golay_prime {L : ℕ} {a b : ℕ → ℤ} (ha : IsSign L a) (hb : IsSign L b) (hL : 1 ≤ L)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) {p : ℕ} (hp : p.Prime) (hpL : p ∣ L) :
    p % 4 ≠ 3 := by
  haveI := Fact.mk hp
  have hz : ∀ k, k < L → (((corr L a k + corr L b k : ℤ)) : ZMod p) = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [corr_zero_sign ha, corr_zero_sign hb]
      push_cast
      rw [(ZMod.natCast_eq_zero_iff L p).mpr hpL]; ring
    · rw [hg k hk0 hk]; simp
  have h : pol (ZMod p) L a * (pol (ZMod p) L a).reverse + pol (ZMod p) L b * (pol (ZMod p) L b).reverse = 0 := by
    rw [reverse_pol (ZMod p) L a hL (cast_sign_ne_zero (ha _ (by omega))),
      reverse_pol (ZMod p) L b hL (cast_sign_ne_zero (hb _ (by omega))), pol_mul_rpol, pol_mul_rpol]
    have e : ∀ (u v : ℤ) (e : ℕ), C ((u : ℤ) : ZMod p) * X ^ e + C ((v : ℤ) : ZMod p) * X ^ e =
        C (((u + v : ℤ)) : ZMod p) * X ^ e := by
      intro u v e; push_cast; rw [C_add]; ring
    rw [add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
    simp only [e]
    rw [sum_eq_zero fun k hk ↦ by rw [hz k (mem_range.mp hk), C_0, zero_mul],
      sum_eq_zero fun k hk ↦ by rw [hz (k + 1) (by have := mem_range.mp hk; omega), C_0, zero_mul],
      add_zero]
  have hA : (pol (ZMod p) L a).coeff 0 ≠ 0 := by
    rw [coeff_pol, if_pos (by omega)]; exact cast_sign_ne_zero (ha 0 (by omega))
  have hB : (pol (ZMod p) L b).coeff 0 ≠ 0 := by
    rw [coeff_pol, if_pos (by omega)]; exact cast_sign_ne_zero (hb 0 (by omega))
  exact ZMod.exists_sq_eq_neg_one_iff.mp (isSquare_neg_one hA hB h)

/-- **Integer complementary pairs** (Eliahou, Kervaire and Saffari 1990, stated for ternary pairs). If
integer sequences of length `L ≥ 1` have `C_a(k) + C_b(k) = 0` for every `1 ≤ k < L`, a prime `p` divides the
weight `C_a(0) + C_b(0) = ∑ a_i² + ∑ b_i²`, and `p` divides none of the end entries `a_0, a_{L-1}, b_0,
b_{L-1}`, then `p ≢ 3 (mod 4)`. Binary Golay pairs are the case of weight `2L`. -/
theorem complementary_prime {L : ℕ} {a b : ℕ → ℤ} (hL : 1 ≤ L)
    (hg : ∀ k, 1 ≤ k → k < L → corr L a k + corr L b k = 0) {p : ℕ} (hp : p.Prime)
    (hW : (p : ℤ) ∣ corr L a 0 + corr L b 0) (ha0 : ¬ (p : ℤ) ∣ a 0) (haL : ¬ (p : ℤ) ∣ a (L - 1))
    (hb0 : ¬ (p : ℤ) ∣ b 0) (hbL : ¬ (p : ℤ) ∣ b (L - 1)) : p % 4 ≠ 3 := by
  haveI := Fact.mk hp
  have hc : ∀ x : ℤ, ¬ (p : ℤ) ∣ x → ((x : ℤ) : ZMod p) ≠ 0 := fun x hx h0 ↦
    hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0)
  have hz : ∀ k, k < L → (((corr L a k + corr L b k : ℤ)) : ZMod p) = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hW
    · rw [hg k hk0 hk]; simp
  have h : pol (ZMod p) L a * (pol (ZMod p) L a).reverse + pol (ZMod p) L b * (pol (ZMod p) L b).reverse = 0 := by
    rw [reverse_pol (ZMod p) L a hL (hc _ haL), reverse_pol (ZMod p) L b hL (hc _ hbL), pol_mul_rpol,
      pol_mul_rpol]
    have e : ∀ (u v : ℤ) (e : ℕ), C ((u : ℤ) : ZMod p) * X ^ e + C ((v : ℤ) : ZMod p) * X ^ e =
        C (((u + v : ℤ)) : ZMod p) * X ^ e := by
      intro u v e; push_cast; rw [C_add]; ring
    rw [add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
    simp only [e]
    rw [sum_eq_zero fun k hk ↦ by rw [hz k (mem_range.mp hk), C_0, zero_mul],
      sum_eq_zero fun k hk ↦ by rw [hz (k + 1) (by have := mem_range.mp hk; omega), C_0, zero_mul],
      add_zero]
  have hA : (pol (ZMod p) L a).coeff 0 ≠ 0 := by
    rw [coeff_pol, if_pos (by omega)]; exact hc _ ha0
  have hB : (pol (ZMod p) L b).coeff 0 ≠ 0 := by
    rw [coeff_pol, if_pos (by omega)]; exact hc _ hb0
  exact ZMod.exists_sq_eq_neg_one_iff.mp (isSquare_neg_one hA hB h)

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (2 * m), f i = ∑ j ∈ range m, f (2 * j) + ∑ j ∈ range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      sum_range_succ]
    abel

/-- The lag-`2k` correlation of `s` (length `2L`) is the sum of those of its even and odd halves. -/
lemma corr_even_halves (L : ℕ) (s : ℕ → ℤ) (k : ℕ) :
    corr (2 * L) s (2 * k) = corr L (fun j ↦ s (2 * j)) k + corr L (fun j ↦ s (2 * j + 1)) k := by
  unfold corr
  rw [show 2 * L - 2 * k = 2 * (L - k) by omega, sum_range_two_mul]
  congr 1 <;> refine sum_congr rfl fun j _ ↦ ?_ <;> ring_nf

/-- **The primes of a Barker length.** A Barker sequence of length `N > 13` has `N = 4t²` where no prime
factor of `t` is `≡ 3 (mod 4)`: its even and odd halves are a Golay pair of length `N/2 = 2t²`. -/
theorem barker_length_primes {N : ℕ} {s : ℕ → ℤ} (hs : IsSign N s)
    (hb : ∀ k, 1 ≤ k → k < N → |corr N s k| ≤ 1) (hN : 13 < N) :
    ∃ t : ℕ, N = 4 * t ^ 2 ∧ ∀ p : ℕ, p.Prime → p ∣ t → p % 4 ≠ 3 := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, N = 4 * t ^ 2 := by
    rcases Labs.Gen.barker_length hs hb with h | h | h | h | h | h | h | h <;> first | omega | exact h
  refine ⟨t, ht, fun p hp hpt ↦ ?_⟩
  set L := 2 * t ^ 2
  have hNL : N = 2 * L := by rw [ht]; ring
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · omega
    · have : 0 < t ^ 2 := by positivity
      omega
  have hsa : IsSign L (fun j ↦ s (2 * j)) := fun j hj ↦ hs _ (by omega)
  have hsb : IsSign L (fun j ↦ s (2 * j + 1)) := fun j hj ↦ hs _ (by omega)
  refine golay_prime hsa hsb hL (fun k hk1 hkL ↦ ?_) hp (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) 2)
  rw [← corr_even_halves, ← hNL]
  have h1 := hb (2 * k) (by omega) (by omega)
  have h2 := Labs.Gen.corr_mod_two hs (k := 2 * k) (by omega)
  have h3 : ((N - 2 * k : ℕ) : ℤ) % 2 = 0 := by
    rw [show N - 2 * k = 2 * (L - k) by omega]; push_cast; omega
  rw [abs_le] at h1
  omega

end Labs.Golay
