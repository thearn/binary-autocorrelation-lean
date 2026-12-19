module

public import Labs.Gen.Mod8All

/-
The energy modulo 16 for odd length. Write `s_i = 1 - 2 z_i` with `z_i ∈ {0, 1}`. Then
`C_k = n - 2 L_k + 4 M_k` with `n = N - k`, `L_k = ∑_{i<n} (z_i + z_{i+k}) = ∑_i c_{ik} z_i` and `M_k` the lag-`k`
correlation of `z`, so `C_k² = n² - 4 n L_k + 4 L_k² + 8 n M_k (mod 16)`. For odd `N` the Gram coefficients
`∑_k c_{ik} c_{jk}` (`i ≠ j`) are even, so `∑_k L_k²` is linear in `z` modulo 4, and the `M` terms add up to
`4 (w₀² + w₁²) - 4 w` through `sq_sum_eq` and its alternation. What is left is linear in `z` with a coefficient
depending only on the parity of the position, and it combines with `S_c = n_c - 2 w_c` into

`E(s) = E(1) + (S₀² - n₀²) + (S₁² - n₁²) + 2 (N - 3) (n₁ - S₁) (mod 16)` (`energy_mod_sixteen_odd`),

with `n₀ = (N + 1)/2`, `n₁ = (N - 1)/2` the numbers of even and odd positions: modulo 16 the energy of an
odd-length sequence is a function of `S₀` and `S₁` only.
-/

@[expose] public section

open Finset

namespace Labs.Gen

variable {N : ℕ}

/-- How often position `i` enters `L_k`: once for `k ≤ N - 1 - i`, once for `k ≤ i`. -/
def cc (N i k : ℕ) : ℤ := (if k ≤ N - 1 - i then 1 else 0) + (if k ≤ i then 1 else 0)

/-- The linear part of a lag in the bits. -/
def lin (N : ℕ) (z : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range (N - k), (z i + z (i + k))

lemma lin_eq (z : ℕ → ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    lin N z k = ∑ i ∈ range N, cc N i k * z i := by
  unfold lin cc
  simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  congr 1
  · rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext i; simp only [mem_range, mem_filter]; omega
  · rw [← sum_filter]
    have : (range N).filter (fun i => k ≤ i) = (range (N - k)).map (addRightEmbedding k) := by
      ext i
      simp only [mem_filter, mem_range, mem_map, addRightEmbedding_apply]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨i - k, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [this, sum_map]
    rfl

/-- The lag in bits: `C_k = (N - k) - 2 L_k + 4 M_k`. -/
lemma corr_bits (z : ℕ → ℤ) (k : ℕ) :
    corr N (fun i => 1 - 2 * z i) k = ((N - k : ℕ) : ℤ) - 2 * lin N z k + 4 * corr N z k := by
  unfold corr lin
  rw [mul_sum, mul_sum]
  have : ∀ i, (1 - 2 * z i) * (1 - 2 * z (i + k)) = 1 - 2 * (z i + z (i + k)) + 4 * (z i * z (i + k)) :=
    fun i => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]

lemma sum_ind_mul {p q : ℕ} (hp : p ≤ N - 1) :
    ∑ j ∈ range (N - 1), ((if j + 1 ≤ p then (1 : ℤ) else 0) * (if j + 1 ≤ q then 1 else 0)) =
      (min p q : ℕ) := by
  have : ∀ j, ((if j + 1 ≤ p then (1 : ℤ) else 0) * (if j + 1 ≤ q then 1 else 0)) =
      if j < min p q then 1 else 0 := by
    intro j
    by_cases h1 : j + 1 ≤ p <;> by_cases h2 : j + 1 ≤ q <;> simp only [h1, h2, ite_true, ite_false] <;>
      split_ifs <;> first | rfl | omega
  simp only [this]
  rw [sum_boole]
  congr 1
  rw [show (range (N - 1)).filter (fun j => j < min p q) = range (min p q) by
    ext j; simp only [mem_filter, mem_range]; omega]
  simp

/-- The Gram coefficients of the bits in `∑_k L_k²`. -/
lemma gram {i l : ℕ} (hi : i < N) (hl : l < N) :
    ∑ j ∈ range (N - 1), cc N i (j + 1) * cc N l (j + 1) =
      ((min (N - 1 - i) (N - 1 - l) + min (N - 1 - i) l + min i (N - 1 - l) + min i l : ℕ) : ℤ) := by
  unfold cc
  simp only [add_mul, mul_add, sum_add_distrib]
  rw [sum_ind_mul (by omega), sum_ind_mul (by omega), sum_ind_mul (by omega), sum_ind_mul (by omega)]
  push_cast; ring

lemma gram_even (hN : N % 2 = 1) {i l : ℕ} (hi : i < N) (hl : l < N) :
    (2 : ℤ) ∣ ∑ j ∈ range (N - 1), cc N i (j + 1) * cc N l (j + 1) := by
  rw [gram hi hl]
  have : (min (N - 1 - i) (N - 1 - l) + min (N - 1 - i) l + min i (N - 1 - l) + min i l) % 2 = 0 := by
    omega
  exact_mod_cast Nat.dvd_of_mod_eq_zero this

lemma gram_diag {i : ℕ} (hi : i < N) :
    ∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1) = (N : ℤ) - 1 + 2 * (min i (N - 1 - i) : ℕ) := by
  rw [gram hi hi]
  have : min (N - 1 - i) (N - 1 - i) + min (N - 1 - i) i + min i (N - 1 - i) + min i i =
      (N - 1) + 2 * min i (N - 1 - i) := by omega
  rw [this]; push_cast [show 1 ≤ N by omega]; ring

/-- Off the diagonal a symmetric form with even coefficients is `0 (mod 4)`. -/
lemma offdiag_four (h : ℕ → ℕ → ℤ) (hs : ∀ i l, h i l = h l i) (he : ∀ i l, i < N → l < N → 2 ∣ h i l) :
    (4 : ℤ) ∣ ∑ i ∈ range N, ∑ l ∈ range N, (if i = l then 0 else h i l) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (fun i l hi hl => he i l (by omega) (by omega))
    rw [sum_range_succ]
    simp only [sum_range_succ]
    rw [sum_add_distrib]
    simp only [ite_true]
    have hrow : ∑ x ∈ range N, (if N = x then (0 : ℤ) else h N x) = ∑ x ∈ range N, h x N := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      split_ifs with h
      · omega
      · rw [hs]
    have hcol : ∑ x ∈ range N, (if x = N then (0 : ℤ) else h x N) = ∑ x ∈ range N, h x N := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      split_ifs with h
      · omega
      · rfl
    rw [hrow, hcol]
    have h2 : (2 : ℤ) ∣ ∑ x ∈ range N, h x N :=
      dvd_sum fun x hx => he x N (by rw [mem_range] at hx; omega) (by omega)
    obtain ⟨c, hc⟩ := h2
    obtain ⟨d, hd⟩ := ih'
    exact ⟨d + c, by rw [hd, hc]; ring⟩

/-- `F t = ∑_{k ≤ t} (N - k)`, as it enters the linear coefficient. -/
lemma sum_lag_ind {t : ℕ} (ht : t ≤ N - 1) :
    2 * ∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) * (if j + 1 ≤ t then 1 else 0) =
      2 * (t : ℤ) * ((N : ℤ) - 1) - (t : ℤ) * ((t : ℤ) - 1) := by
  have e : ∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) * (if j + 1 ≤ t then 1 else 0) =
      ∑ j ∈ range t, ((N - (j + 1) : ℕ) : ℤ) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext j; simp only [mem_filter, mem_range]; omega
  rw [e]
  clear e
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, mul_add, ih (by omega)]
    push_cast [show t + 1 ≤ N by omega]
    ring

/-- The linear coefficient `D_i = ∑_k (N - k) c_{ik}`: `2 D_i = N (N - 1) + 2 i (N - 1 - i)`. -/
lemma lin_coeff {i : ℕ} (hi : i < N) :
    2 * ∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) * cc N i (j + 1) =
      (N : ℤ) * ((N : ℤ) - 1) + 2 * (i : ℤ) * ((N : ℤ) - 1 - i) := by
  unfold cc
  simp only [mul_add, sum_add_distrib, mul_add]
  rw [sum_lag_ind (by omega), sum_lag_ind (by omega)]
  push_cast [show i ≤ N - 1 by omega, show 1 ≤ N by omega]
  ring

/-- The bit coefficient modulo 4: `e₀ = (9 - N)/2` at even and `e₁ = (N - 3)/2` at odd positions. -/
def ecoef (N i : ℕ) : ℤ := if i % 2 = 0 then 4 - ((N : ℤ) - 1) / 2 else ((N : ℤ) - 1) / 2 - 1

lemma coeff_mod_four (hN : N % 2 = 1) {i : ℕ} (hi : i < N) :
    (4 : ℤ) ∣ (∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)) -
      (∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) * cc N i (j + 1)) - ecoef N i := by
  have hG := gram_diag (N := N) hi
  have hD := lin_coeff (N := N) hi
  set G := ∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)
  set D := ∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) * cc N i (j + 1)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, N = 2 * r + 1 := ⟨N / 2, by omega⟩
  have hmin : ∃ q : ℤ, 2 * ((min i (N - 1 - i) : ℕ) : ℤ) = 2 * (i : ℤ) + 4 * q := by
    refine ⟨(((min i (N - 1 - i) : ℕ) : ℤ) - i) / 2, ?_⟩
    have : ((min i (N - 1 - i) : ℕ) : ℤ) % 2 = (i : ℤ) % 2 := by
      rcases Nat.le_total i (N - 1 - i) with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h]; push_cast [show i ≤ N - 1 by omega, show 1 ≤ N by omega]; omega
    omega
  obtain ⟨q, hq⟩ := hmin
  unfold ecoef
  subst hr
  rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp only [show (t + t) % 2 = 0 by omega, ite_true]
    push_cast at hG hD hq ⊢
    have hdiv : ((2 * (r : ℤ) + 1) - 1) / 2 = r := by omega
    rw [hdiv]
    have e : 2 * D = (2 * r + 1) * (2 * r) + 8 * ((t : ℤ) * (r - t)) := by rw [hD]; ring
    have e2 : (r : ℤ) * (r - 1) = 2 * ((r : ℤ) * (r - 1) / 2) := by
      have : (r : ℤ) * (r - 1) % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one (r : ℤ) with h | h <;>
          simp [Int.mul_emod, Int.sub_emod, h]
      omega
    have e3 : (2 * r + 1 : ℤ) * (2 * r) = 4 * (r * (r - 1)) + 6 * r := by ring
    rw [e3] at e
    generalize (t : ℤ) * (r - t) = u at e
    generalize (r : ℤ) * (r - 1) = v at e e2
    omega
  · simp only [show (2 * t + 1) % 2 = 1 by omega, show ¬ (1 = 0) by omega, ite_false]
    push_cast at hG hD hq ⊢
    have hdiv : ((2 * (r : ℤ) + 1) - 1) / 2 = r := by omega
    rw [hdiv]
    have e : 2 * D = (2 * r + 1) * (2 * r) + 2 * ((2 * t + 1) * (2 * r - 2 * t - 1)) := by rw [hD]; ring
    have e4 : (2 * (t : ℤ) + 1) * (2 * r - 2 * t - 1) = 4 * (t * r - t * t - t) + 2 * r - 1 := by ring
    have e2 : (r : ℤ) * (r - 1) = 2 * ((r : ℤ) * (r - 1) / 2) := by
      have : (r : ℤ) * (r - 1) % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one (r : ℤ) with h | h <;>
          simp [Int.mul_emod, Int.sub_emod, h]
      omega
    have e3 : (2 * r + 1 : ℤ) * (2 * r) = 4 * (r * (r - 1)) + 6 * r := by ring
    rw [e3, e4] at e
    generalize (t : ℤ) * r - t * t - t = u at e
    generalize (r : ℤ) * (r - 1) = v at e e2
    omega

lemma energy_one (N : ℕ) : energy N (fun _ => 1) = ∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) ^ 2 := by
  unfold energy corr; simp

lemma bit_sq {z : ℕ → ℤ} (hz : ∀ i < N, z i = 0 ∨ z i = 1) {i : ℕ} (hi : i < N) : z i * z i = z i := by
  rcases hz i hi with h | h <;> rw [h] <;> norm_num

/-- `∑_k L_k² = ∑_i G_ii z_i (mod 4)` for odd `N`. -/
lemma sum_lin_sq (hN : N % 2 = 1) {z : ℕ → ℤ} (hz : ∀ i < N, z i = 0 ∨ z i = 1) :
    (4 : ℤ) ∣ ∑ j ∈ range (N - 1), lin N z (j + 1) ^ 2 -
      ∑ i ∈ range N, (∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)) * z i := by
  set G : ℕ → ℕ → ℤ := fun i l => ∑ j ∈ range (N - 1), cc N i (j + 1) * cc N l (j + 1) with hG
  have hexp : ∑ j ∈ range (N - 1), lin N z (j + 1) ^ 2 =
      ∑ i ∈ range N, ∑ l ∈ range N, G i l * (z i * z l) := by
    have : ∀ j ∈ range (N - 1), lin N z (j + 1) ^ 2 =
        ∑ i ∈ range N, ∑ l ∈ range N, cc N i (j + 1) * cc N l (j + 1) * (z i * z l) := by
      intro j hj; rw [mem_range] at hj
      rw [lin_eq z (by omega) (by omega), sq, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [hG, sum_mul]
  have hsplit : ∀ i ∈ range N, ∑ l ∈ range N, G i l * (z i * z l) =
      G i i * z i + ∑ l ∈ range N, (if i = l then 0 else G i l * (z i * z l)) := by
    intro i hi; rw [mem_range] at hi
    have : ∀ l, G i l * (z i * z l) = (if i = l then G i l * (z i * z l) else 0) +
        (if i = l then 0 else G i l * (z i * z l)) := fun l => by split_ifs <;> simp
    rw [sum_congr rfl fun l _ => this l, sum_add_distrib, sum_ite_eq]
    simp only [mem_range.mpr hi, ite_true]
    rw [bit_sq hz hi]
  rw [hexp, sum_congr rfl hsplit, sum_add_distrib]
  have hoff := offdiag_four (N := N) (fun i l => G i l * (z i * z l))
    (fun i l => by simp only [hG]; rw [sum_congr rfl fun j _ => mul_comm (cc N i (j + 1)) _]; ring)
    (fun i l hi hl => Dvd.dvd.mul_right (gram_even hN hi hl) _)
  simpa [hG] using hoff

/-- The `M` terms: `8 ∑_k (N - k) M_k = 4 (w₀² + w₁²) - 4 w (mod 16)` for odd `N`. -/
lemma sum_quad_part (hN : N % 2 = 1) {z : ℕ → ℤ} (hz : ∀ i < N, z i = 0 ∨ z i = 1) :
    (16 : ℤ) ∣ 8 * ∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) * corr N z (j + 1) -
      (4 * (sumEven N z ^ 2 + sumOdd N z ^ 2) - 4 * (sumEven N z + sumOdd N z)) := by
  have hterm : ∀ j ∈ range (N - 1), (16 : ℤ) ∣ 8 * (((N - (j + 1) : ℕ) : ℤ) * corr N z (j + 1)) -
      4 * (1 + (-1) ^ (j + 1)) * corr N z (j + 1) := by
    intro j hj; rw [mem_range] at hj
    rcases Nat.even_or_odd (j + 1) with he | ho
    · rw [he.neg_one_pow]
      obtain ⟨q, hq⟩ : ∃ q : ℕ, N - (j + 1) = 2 * q + 1 := ⟨(N - (j + 1)) / 2, by
        obtain ⟨a, ha⟩ := he; omega⟩
      rw [hq]; push_cast
      exact ⟨q * corr N z (j + 1), by ring⟩
    · rw [ho.neg_one_pow]
      obtain ⟨q, hq⟩ : ∃ q : ℕ, N - (j + 1) = 2 * q := ⟨(N - (j + 1)) / 2, by
        obtain ⟨a, ha⟩ := ho; omega⟩
      rw [hq]; push_cast
      exact ⟨q * corr N z (j + 1), by ring⟩
  have h1 := dvd_sum hterm
  rw [sum_sub_distrib, ← mul_sum] at h1
  have hS := sq_sum_eq N z
  have hS' := sq_sum_eq N (fun i => (-1) ^ i * z i)
  simp only [corr_alt] at hS'
  have hzz : ∑ i ∈ range N, z i ^ 2 = ∑ i ∈ range N, z i :=
    sum_congr rfl fun i hi => by rw [sq, bit_sq hz (mem_range.mp hi)]
  have hzz' : ∑ i ∈ range N, ((-1 : ℤ) ^ i * z i) ^ 2 = ∑ i ∈ range N, z i := by
    rw [← hzz]; refine sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
  rw [hzz, sum_eq_even_add_odd] at hS
  rw [hzz', sum_alt_eq, sum_eq_even_add_odd] at hS'
  have hsplit : ∑ j ∈ range (N - 1), 4 * (1 + (-1) ^ (j + 1)) * corr N z (j + 1) =
      2 * (2 * ∑ j ∈ range (N - 1), corr N z (j + 1)) +
        2 * (2 * ∑ j ∈ range (N - 1), (-1) ^ (j + 1) * corr N z (j + 1)) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hsplit] at h1
  have e : 2 * (2 * ∑ j ∈ range (N - 1), corr N z (j + 1)) +
      2 * (2 * ∑ j ∈ range (N - 1), (-1) ^ (j + 1) * corr N z (j + 1)) =
      4 * (sumEven N z ^ 2 + sumOdd N z ^ 2) - 4 * (sumEven N z + sumOdd N z) := by
    nlinarith [hS, hS']
  rw [e] at h1
  exact h1

/-- **The energy modulo 16 in bits**, odd `N`: with `s = 1 - 2 z`,
`E(s) = E(1) + 4 ∑_i e_i z_i + 4 (w₀² + w₁²) - 4 w (mod 16)`. -/
theorem energy_bits_mod16 (hN : N % 2 = 1) {z : ℕ → ℤ} (hz : ∀ i < N, z i = 0 ∨ z i = 1) :
    (16 : ℤ) ∣ energy N (fun i => 1 - 2 * z i) - energy N (fun _ => 1) -
      4 * ∑ i ∈ range N, ecoef N i * z i -
      (4 * (sumEven N z ^ 2 + sumOdd N z ^ 2) - 4 * (sumEven N z + sumOdd N z)) := by
  set n : ℕ → ℤ := fun j => ((N - (j + 1) : ℕ) : ℤ) with hn
  -- per lag
  have hlag : ∀ j ∈ range (N - 1), (16 : ℤ) ∣ corr N (fun i => 1 - 2 * z i) (j + 1) ^ 2 -
      (n j ^ 2 - 4 * (n j * lin N z (j + 1)) + 4 * lin N z (j + 1) ^ 2 +
        8 * (n j * corr N z (j + 1))) := by
    intro j _
    rw [corr_bits]
    exact ⟨-(lin N z (j + 1) * corr N z (j + 1)) + corr N z (j + 1) ^ 2, by simp only [hn]; ring⟩
  have h1 := dvd_sum hlag
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h1
  have hE : ∑ j ∈ range (N - 1), corr N (fun i => 1 - 2 * z i) (j + 1) ^ 2 =
      energy N (fun i => 1 - 2 * z i) := rfl
  rw [hE, ← energy_one] at h1
  -- the linear part
  have hnl : ∑ j ∈ range (N - 1), n j * lin N z (j + 1) =
      ∑ i ∈ range N, (∑ j ∈ range (N - 1), n j * cc N i (j + 1)) * z i := by
    have : ∀ j ∈ range (N - 1), n j * lin N z (j + 1) =
        ∑ i ∈ range N, n j * cc N i (j + 1) * z i := by
      intro j hj; rw [mem_range] at hj
      rw [lin_eq z (by omega) (by omega), mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl this, sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_mul]
  rw [hnl] at h1
  have hsq := sum_lin_sq hN hz
  have hM := sum_quad_part hN hz
  have hc : (16 : ℤ) ∣ 4 * (∑ i ∈ range N, (∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)) * z i) -
      4 * (∑ i ∈ range N, (∑ j ∈ range (N - 1), n j * cc N i (j + 1)) * z i) -
      4 * ∑ i ∈ range N, ecoef N i * z i := by
    rw [← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
    have : ∀ i ∈ range N, (4 : ℤ) ∣ (∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)) * z i -
        (∑ j ∈ range (N - 1), n j * cc N i (j + 1)) * z i - ecoef N i * z i := by
      intro i hi
      have := coeff_mod_four hN (mem_range.mp hi)
      rw [← sub_mul, ← sub_mul]
      exact Dvd.dvd.mul_right this _
    obtain ⟨c, hc⟩ := dvd_sum this
    exact ⟨c, by rw [hc]; ring⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := hsq
  obtain ⟨c, hc'⟩ := hM
  obtain ⟨d, hd⟩ := hc
  refine ⟨a + b + c + d, ?_⟩
  simp only [hn] at ha hb hc' hd ⊢
  linear_combination ha + 4 * hb + hc' + hd

lemma count_even (N : ℕ) : ∑ i ∈ range N, (if i % 2 = 0 then (1 : ℤ) else 0) = (((N + 1) / 2 : ℕ) : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    split_ifs with h <;> push_cast <;> omega

lemma count_odd (N : ℕ) : ∑ i ∈ range N, (if i % 2 = 1 then (1 : ℤ) else 0) = ((N / 2 : ℕ) : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    split_ifs with h <;> push_cast <;> omega

lemma sumEven_bits (z : ℕ → ℤ) :
    sumEven N (fun i => 1 - 2 * z i) = (((N + 1) / 2 : ℕ) : ℤ) - 2 * sumEven N z := by
  unfold sumEven
  rw [← count_even, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> ring

lemma sumOdd_bits (z : ℕ → ℤ) :
    sumOdd N (fun i => 1 - 2 * z i) = ((N / 2 : ℕ) : ℤ) - 2 * sumOdd N z := by
  unfold sumOdd
  rw [← count_odd, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> ring

lemma sum_ecoef (z : ℕ → ℤ) :
    ∑ i ∈ range N, ecoef N i * z i =
      (4 - ((N : ℤ) - 1) / 2) * sumEven N z + (((N : ℤ) - 1) / 2 - 1) * sumOdd N z := by
  unfold ecoef sumEven sumOdd
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

lemma corr_congr {s s' : ℕ → ℤ} (h : ∀ i < N, s i = s' i) (k : ℕ) : corr N s k = corr N s' k := by
  unfold corr
  exact sum_congr rfl fun i hi => by rw [mem_range] at hi; rw [h i (by omega), h (i + k) (by omega)]

lemma energy_congr {s s' : ℕ → ℤ} (h : ∀ i < N, s i = s' i) : energy N s = energy N s' := by
  unfold energy; simp only [corr_congr h]

lemma sumEven_congr {s s' : ℕ → ℤ} (h : ∀ i < N, s i = s' i) : sumEven N s = sumEven N s' := by
  unfold sumEven; exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma sumOdd_congr {s s' : ℕ → ℤ} (h : ∀ i < N, s i = s' i) : sumOdd N s = sumOdd N s' := by
  unfold sumOdd; exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

/-- **The energy modulo 16, odd length.** With `S₀`, `S₁` the sums over the even and the odd positions and
`n₀ = (N + 1)/2`, `n₁ = (N - 1)/2` their sizes,
`E(s) = E(1) + (S₀² - n₀²) + (S₁² - n₁²) + 2 (N - 3) (n₁ - S₁) (mod 16)`. -/
theorem energy_mod_sixteen_odd {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 2 = 1) :
    (16 : ℤ) ∣ energy N s - energy N (fun _ => 1) -
      (sumEven N s ^ 2 - (((N + 1) / 2 : ℕ) : ℤ) ^ 2) - (sumOdd N s ^ 2 - ((N / 2 : ℕ) : ℤ) ^ 2) -
      2 * ((N : ℤ) - 3) * (((N / 2 : ℕ) : ℤ) - sumOdd N s) := by
  set z : ℕ → ℤ := fun i => (1 - s i) / 2 with hzdef
  have hz : ∀ i < N, z i = 0 ∨ z i = 1 := by
    intro i hi; rcases hs i hi with h | h <;> simp [hzdef, h]
  have hss : ∀ i < N, s i = (fun i => 1 - 2 * z i) i := by
    intro i hi; rcases hs i hi with h | h <;> simp [hzdef, h]
  rw [energy_congr hss, sumEven_congr hss, sumOdd_congr hss, sumEven_bits, sumOdd_bits]
  obtain ⟨k, hk⟩ := energy_bits_mod16 hN hz
  rw [sum_ecoef] at hk
  obtain ⟨r, hr⟩ : ∃ r : ℕ, N = 2 * r + 1 := ⟨N / 2, by omega⟩
  have h1 : (((N + 1) / 2 : ℕ) : ℤ) = r + 1 := by rw [hr]; push_cast; omega
  have h2 : ((N / 2 : ℕ) : ℤ) = r := by rw [hr]; push_cast; omega
  have h3 : ((N : ℤ) - 1) / 2 = r := by rw [hr]; push_cast; omega
  have h4 : (N : ℤ) = 2 * r + 1 := by rw [hr]; push_cast; ring
  rw [h1, h2]
  rw [h3] at hk
  refine ⟨k + sumEven N z, ?_⟩
  rw [h4]
  linear_combination hk

lemma six_energy_one (N : ℕ) (hN : 1 ≤ N) :
    6 * energy N (fun _ => 1) = ((N : ℤ) - 1) * N * (2 * N - 1) := by
  rw [energy_one]
  have e : ∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) ^ 2 = ∑ m ∈ range (N - 1), ((m + 1 : ℕ) : ℤ) ^ 2 := by
    rw [← sum_range_reflect]; refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj; congr 2; omega
  rw [e]
  clear e
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [add_tsub_cancel_right]
  clear hN
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- **At `N = 67`, `E ≡ S₀² + S₁² (mod 16)`.** -/
theorem energy_mod_sixteen_67 {s : ℕ → ℤ} (hs : IsSign 67 s) :
    energy 67 s % 16 = (sumEven 67 s ^ 2 + sumOdd 67 s ^ 2) % 16 := by
  have h := energy_mod_sixteen_odd hs (by norm_num)
  have h1 := six_energy_one 67 (by norm_num)
  norm_num at h h1
  have h1' : energy 67 (fun _ => 1) = 98021 := by linarith
  rw [h1'] at h
  generalize sumEven 67 s ^ 2 = a at h ⊢
  generalize sumOdd 67 s = b at h ⊢
  generalize b ^ 2 = c at h ⊢
  omega

/-- The largest integer below `best` congruent to `r` modulo 16. -/
def estarMod16 (r best : ℤ) : ℤ := (best - 1) - ((best - 1 - r) % 16)

/-- **The cut rule at `N = 67` by the class of `S₀² + S₁²` modulo 16.** -/
theorem le_of_estarMod16_lt_67 {s : ℕ → ℤ} (hs : IsSign 67 s) {best : ℤ}
    (h : estarMod16 (sumEven 67 s ^ 2 + sumOdd 67 s ^ 2) best < energy 67 s) : best ≤ energy 67 s := by
  have := energy_mod_sixteen_67 hs
  unfold estarMod16 at h
  generalize sumEven 67 s ^ 2 + sumOdd 67 s ^ 2 = a at h this
  omega

/-- Against the record `241` at `N = 67` the four classes give thresholds `225, 229, 233, 237`. -/
theorem estarMod16_67 : estarMod16 1 241 = 225 ∧ estarMod16 5 241 = 229 ∧ estarMod16 9 241 = 233 ∧
    estarMod16 13 241 = 237 := by decide

end Labs.Gen
