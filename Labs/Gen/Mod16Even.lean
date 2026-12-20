module

public import Labs.Gen.Mod16

/-!
# The energy modulo 16 for even length

The bit expansion of `Mod16` holds for every length. For even `N` every off-diagonal Gram coefficient
`∑_k c_{ik} c_{lk}` is odd, so `∑_k L_k² = ∑_i G_ii z_i + w² - w (mod 4)`; the `M` terms give `8 w₀ w₁`; and
the linear coefficient is `G_ii - D_i = i'(i' + 3 - 2m) (mod 4)` with `i' = min(i, N - 1 - i)`, `m = N/2`, a
function of `i' mod 4`. What is left is one parity: the product of `s_i` over the positions whose `i' mod 4`
lies in a fixed pair of residues, mirror-symmetric in the sequence.
-/

@[expose] public section

open Finset

namespace Labs.Gen

variable {N : ℕ}

/-- For even `N` every off-diagonal Gram coefficient is odd. -/
lemma gram_odd (hN : N % 2 = 0) {i l : ℕ} (hi : i < N) (hl : l < N) :
    (2 : ℤ) ∣ ∑ j ∈ range (N - 1), cc N i (j + 1) * cc N l (j + 1) - 1 := by
  rw [gram hi hl]
  have : (min (N - 1 - i) (N - 1 - l) + min (N - 1 - i) l + min i (N - 1 - l) + min i l) % 2 = 1 := by
    omega
  obtain ⟨q, hq⟩ : ∃ q, min (N - 1 - i) (N - 1 - l) + min (N - 1 - i) l + min i (N - 1 - l) + min i l =
      2 * q + 1 := ⟨_ / 2, (Nat.div_add_mod _ 2).symm.trans (by rw [this])⟩
  rw [hq]; exact ⟨q, by push_cast; ring⟩

lemma sum_bits_sq {z : ℕ → ℤ} (hz : ∀ i < N, z i = 0 ∨ z i = 1) :
    ∑ i ∈ range N, ∑ l ∈ range N, (if i = l then 0 else z i * z l) =
      (∑ i ∈ range N, z i) ^ 2 - ∑ i ∈ range N, z i := by
  rw [sq, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have : ∀ l, z i * z l = (if i = l then 0 else z i * z l) + (if i = l then z i * z l else 0) :=
    fun l => by split_ifs <;> simp
  rw [sum_congr rfl fun l _ => this l, sum_add_distrib, sum_ite_eq]
  simp only [hi, ite_true, bit_sq hz (mem_range.mp hi)]
  ring

/-- `∑_k L_k² = ∑_i G_ii z_i + w² - w (mod 4)` for even `N`. -/
lemma sum_lin_sq_even (hN : N % 2 = 0) {z : ℕ → ℤ} (hz : ∀ i < N, z i = 0 ∨ z i = 1) :
    (4 : ℤ) ∣ ∑ j ∈ range (N - 1), lin N z (j + 1) ^ 2 -
      ∑ i ∈ range N, (∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)) * z i -
      ((∑ i ∈ range N, z i) ^ 2 - ∑ i ∈ range N, z i) := by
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
      G i i * z i + ∑ l ∈ range N, (if i = l then 0 else (G i l - 1) * (z i * z l)) +
        ∑ l ∈ range N, (if i = l then 0 else z i * z l) := by
    intro i hi; rw [mem_range] at hi
    have : ∀ l, G i l * (z i * z l) = (if i = l then G i l * (z i * z l) else 0) +
        (if i = l then 0 else (G i l - 1) * (z i * z l)) + (if i = l then 0 else z i * z l) :=
      fun l => by split_ifs <;> ring
    rw [sum_congr rfl fun l _ => this l, sum_add_distrib, sum_add_distrib, sum_ite_eq]
    simp only [mem_range.mpr hi, ite_true]
    rw [bit_sq hz hi]
  rw [hexp, sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, sum_bits_sq hz]
  have hoff := offdiag_four (N := N) (fun i l => (G i l - 1) * (z i * z l))
    (fun i l => by simp only [hG]; rw [sum_congr rfl fun j _ => mul_comm (cc N i (j + 1)) _]; ring)
    (fun i l hi hl => Dvd.dvd.mul_right (gram_odd hN hi hl) _)
  obtain ⟨k, hk⟩ := hoff
  exact ⟨k, by simp only [hG] at hk ⊢; linear_combination hk⟩

lemma sum_quad_part_even (hN : N % 2 = 0) {z : ℕ → ℤ} (hz : ∀ i < N, z i = 0 ∨ z i = 1) :
    (16 : ℤ) ∣ 8 * ∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) * corr N z (j + 1) -
      8 * (sumEven N z * sumOdd N z) := by
  have hterm : ∀ j ∈ range (N - 1), (16 : ℤ) ∣ 8 * (((N - (j + 1) : ℕ) : ℤ) * corr N z (j + 1)) -
      4 * (1 - (-1) ^ (j + 1)) * corr N z (j + 1) := by
    intro j hj; rw [mem_range] at hj
    rcases Nat.even_or_odd (j + 1) with he | ho
    · rw [he.neg_one_pow]
      obtain ⟨q, hq⟩ : ∃ q : ℕ, N - (j + 1) = 2 * q := ⟨(N - (j + 1)) / 2, by
        obtain ⟨a, ha⟩ := he; omega⟩
      rw [hq]; push_cast
      exact ⟨q * corr N z (j + 1), by ring⟩
    · rw [ho.neg_one_pow]
      obtain ⟨q, hq⟩ : ∃ q : ℕ, N - (j + 1) = 2 * q + 1 := ⟨(N - (j + 1)) / 2, by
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
  have hsplit : ∑ j ∈ range (N - 1), 4 * (1 - (-1) ^ (j + 1)) * corr N z (j + 1) =
      2 * (2 * ∑ j ∈ range (N - 1), corr N z (j + 1)) -
        2 * (2 * ∑ j ∈ range (N - 1), (-1) ^ (j + 1) * corr N z (j + 1)) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hsplit] at h1
  have e : 2 * (2 * ∑ j ∈ range (N - 1), corr N z (j + 1)) -
      2 * (2 * ∑ j ∈ range (N - 1), (-1) ^ (j + 1) * corr N z (j + 1)) =
      8 * (sumEven N z * sumOdd N z) := by
    nlinarith [hS, hS']
  rw [e] at h1
  exact h1

/-- The mirror-pair positions: `i' = min(i, N - 1 - i)` with `i' + [N/2 even] ≡ 1, 2 (mod 4)`. -/
def mirrorPos (N i : ℕ) : Prop :=
  (min i (N - 1 - i) + (N / 2 + 1) % 2) % 4 = 1 ∨ (min i (N - 1 - i) + (N / 2 + 1) % 2) % 4 = 2

instance (N i : ℕ) : Decidable (mirrorPos N i) := by unfold mirrorPos; infer_instance

/-- The bit coefficient modulo 4 for even `N` (`m = N/2`). -/
def ecoefE (N i : ℕ) : ℤ :=
  3 * ((N / 2 : ℕ) : ℤ) - 1 - 2 * ((N / 2 : ℕ) : ℤ) ^ 2 + 2 * (if (N / 2) % 2 = 0 then 1 else 0) +
    2 * (if mirrorPos N i then 1 else 0)

lemma coeff_mod_four_even (hN : N % 2 = 0) {i : ℕ} (hi : i < N) :
    (4 : ℤ) ∣ (∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)) -
      (∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) * cc N i (j + 1)) - ecoefE N i := by
  have hG := gram_diag (N := N) hi
  have hD := lin_coeff (N := N) hi
  set G := ∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)
  set D := ∑ j ∈ range (N - 1), ((N - (j + 1) : ℕ) : ℤ) * cc N i (j + 1)
  set I := min i (N - 1 - i) with hI
  have hsym : (i : ℤ) * ((N : ℤ) - 1 - i) = (I : ℤ) * ((N : ℤ) - 1 - I) := by
    rcases le_total i (N - 1 - i) with h | h
    · rw [hI, Nat.min_eq_left h]
    · rw [hI, Nat.min_eq_right h]; push_cast [show i ≤ N - 1 by omega, show 1 ≤ N by omega]; ring
  rw [mul_assoc, hsym] at hD
  obtain ⟨m, hm⟩ : ∃ m, N = 2 * m := ⟨N / 2, by omega⟩
  have hm2 : N / 2 = m := by omega
  obtain ⟨u, v, hv, huv⟩ : ∃ u v, v < 4 ∧ I = 4 * u + v := ⟨I / 4, I % 4, by omega, by omega⟩
  obtain ⟨r, p, hp, hrp⟩ : ∃ r p, p < 2 ∧ m = 2 * r + p := ⟨m / 2, m % 2, by omega, by omega⟩
  have hτ : (if mirrorPos N i then (1 : ℤ) else 0) =
      if (v + (1 - p)) % 4 = 1 ∨ (v + (1 - p)) % 4 = 2 then 1 else 0 := by
    by_cases h : mirrorPos N i
    · rw [if_pos h, if_pos]; unfold mirrorPos at h; rw [← hI] at h; omega
    · rw [if_neg h, if_neg]; unfold mirrorPos at h; rw [← hI] at h; omega
  have hme : (if (N / 2) % 2 = 0 then (1 : ℤ) else 0) = 1 - p := by
    split_ifs with h
    · have : p = 0 := by omega
      subst this; simp
    · have : p = 1 := by omega
      subst this; simp
  unfold ecoefE
  rw [hτ, hme, hm2]
  suffices h8 : (8 : ℤ) ∣ 2 * G - 2 * D - 2 * (3 * (m : ℤ) - 1 - 2 * (m : ℤ) ^ 2 + 2 * (1 - (p : ℤ)) +
      2 * (if (v + (1 - p)) % 4 = 1 ∨ (v + (1 - p)) % 4 = 2 then 1 else 0)) by
    obtain ⟨k, hk⟩ := h8; exact ⟨k, by linarith⟩
  rw [hD, hG, huv, hm, hrp]
  push_cast
  rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  interval_cases v <;> interval_cases p <;> norm_num <;> push_cast <;>
    generalize (u : ZMod 8) = U <;> generalize (r : ZMod 8) = R <;> revert U R <;> decide

/-- **The energy modulo 16 in bits**, even `N`: with `s = 1 - 2 z`,
`E(s) = E(1) + 4 ∑_i e_i z_i + 4 (w² - w) + 8 w₀ w₁ (mod 16)`. -/
theorem energy_bits_mod16_even (hN : N % 2 = 0) {z : ℕ → ℤ} (hz : ∀ i < N, z i = 0 ∨ z i = 1) :
    (16 : ℤ) ∣ energy N (fun i => 1 - 2 * z i) - energy N (fun _ => 1) -
      4 * ∑ i ∈ range N, ecoefE N i * z i -
      4 * ((∑ i ∈ range N, z i) ^ 2 - ∑ i ∈ range N, z i) - 8 * (sumEven N z * sumOdd N z) := by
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
  have hsq := sum_lin_sq_even hN hz
  have hM := sum_quad_part_even hN hz
  have hc : (16 : ℤ) ∣ 4 * (∑ i ∈ range N, (∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)) * z i) -
      4 * (∑ i ∈ range N, (∑ j ∈ range (N - 1), n j * cc N i (j + 1)) * z i) -
      4 * ∑ i ∈ range N, ecoefE N i * z i := by
    rw [← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
    have : ∀ i ∈ range N, (4 : ℤ) ∣ (∑ j ∈ range (N - 1), cc N i (j + 1) * cc N i (j + 1)) * z i -
        (∑ j ∈ range (N - 1), n j * cc N i (j + 1)) * z i - ecoefE N i * z i := by
      intro i hi
      have := coeff_mod_four_even hN (mem_range.mp hi)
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

/-- The product of `s` over the mirror-pair positions. -/
def mirrorProd (N : ℕ) (s : ℕ → ℤ) : ℤ := ∏ i ∈ (range N).filter (mirrorPos N), s i

lemma prod_bits {A : Finset ℕ} {z : ℕ → ℤ} (hz : ∀ i ∈ A, z i = 0 ∨ z i = 1) :
    ∃ r, ∏ i ∈ A, (1 - 2 * z i) = 1 - 2 * ∑ i ∈ A, z i + 4 * r := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a A ha ih =>
    obtain ⟨r, hr⟩ := ih fun i hi => hz i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, hr]
    rcases hz a (mem_insert_self a A) with h | h <;> rw [h]
    · exact ⟨r, by ring⟩
    · exact ⟨-r + ∑ i ∈ A, z i, by ring⟩

lemma sum_ecoefE (z : ℕ → ℤ) :
    ∑ i ∈ range N, ecoefE N i * z i =
      (3 * ((N / 2 : ℕ) : ℤ) - 1 - 2 * ((N / 2 : ℕ) : ℤ) ^ 2 + 2 * (if (N / 2) % 2 = 0 then 1 else 0)) *
        ∑ i ∈ range N, z i + 2 * ∑ i ∈ (range N).filter (mirrorPos N), z i := by
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold ecoefE; split_ifs <;> ring

/-- **The energy modulo 16, every even length.** With `m = N/2` and `P` the product of `s` over the
mirror-pair positions, `E(s) ≡ E(1) + (S₀² - m²) + (S₁² - m²) + 4 (1 - P) (mod 16)`. -/
theorem energy_mod_sixteen_even {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 2 = 0) :
    (16 : ℤ) ∣ energy N s - energy N (fun _ => 1) - (sumEven N s ^ 2 - ((N / 2 : ℕ) : ℤ) ^ 2) -
      (sumOdd N s ^ 2 - ((N / 2 : ℕ) : ℤ) ^ 2) - 4 * (1 - mirrorProd N s) := by
  set z : ℕ → ℤ := fun i => (1 - s i) / 2 with hzdef
  have hz : ∀ i < N, z i = 0 ∨ z i = 1 := by
    intro i hi; rcases hs i hi with h | h <;> simp [hzdef, h]
  have hss : ∀ i < N, s i = (fun i => 1 - 2 * z i) i := by
    intro i hi; rcases hs i hi with h | h <;> simp [hzdef, h]
  have hP : mirrorProd N s = ∏ i ∈ (range N).filter (mirrorPos N), (1 - 2 * z i) := by
    unfold mirrorProd
    exact prod_congr rfl fun i hi => hss i (mem_range.mp (mem_filter.mp hi).1)
  obtain ⟨r, hr⟩ := prod_bits (A := (range N).filter (mirrorPos N)) (z := z)
    fun i hi => hz i (mem_range.mp (mem_filter.mp hi).1)
  rw [hP, hr, energy_congr hss, sumEven_congr hss, sumOdd_congr hss, sumEven_bits, sumOdd_bits]
  obtain ⟨k, hk⟩ := energy_bits_mod16_even hN hz
  rw [sum_ecoefE, sum_eq_even_add_odd] at hk
  obtain ⟨m, hm⟩ : ∃ m, N = 2 * m := ⟨N / 2, by omega⟩
  have h1 : (((N + 1) / 2 : ℕ) : ℤ) = m := by rw [hm]; congr 1; omega
  have h2 : ((N / 2 : ℕ) : ℤ) = m := by rw [hm]; congr 1; omega
  rw [h1, h2]
  rw [h2, show N / 2 = m by omega] at hk
  set T := ∑ i ∈ (range N).filter (mirrorPos N), z i
  set w0 := sumEven N z
  set w1 := sumOdd N z
  obtain ⟨q, p, hp, hqp⟩ : ∃ q p, p < 2 ∧ m = 2 * q + p := ⟨m / 2, m % 2, by omega, by omega⟩
  interval_cases p
  · simp only [show (2 * q + 0) % 2 = 0 by omega, hqp, ite_true] at hk
    refine ⟨k + (w0 + w1) * (2 * q - 2 * q ^ 2) + w0 * w1 + r, ?_⟩
    rw [hqp]; push_cast at hk ⊢
    linear_combination hk
  · simp only [show ¬ (2 * q + 1) % 2 = 0 by omega, hqp, ite_false] at hk
    refine ⟨k - (w0 + w1) * (2 * q ^ 2) + w0 * w1 + r, ?_⟩
    rw [hqp]; push_cast at hk ⊢
    linear_combination hk

/-- **The cut rule for even length.** A sequence whose class threshold lies below its energy has energy at least
`best`: the energy is congruent modulo 16 to `E(1) + S₀² + S₁² - 2m² + 4 (1 - P)`. -/
theorem le_of_estarMod16_lt_even {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 2 = 0) {best : ℤ}
    (h : estarMod16 (energy N (fun _ => 1) + sumEven N s ^ 2 + sumOdd N s ^ 2 - 2 * ((N / 2 : ℕ) : ℤ) ^ 2 +
      4 * (1 - mirrorProd N s)) best < energy N s) : best ≤ energy N s := by
  obtain ⟨k, hk⟩ := energy_mod_sixteen_even hs hN
  unfold estarMod16 at h
  have hk' : energy N s - (energy N (fun _ => 1) + sumEven N s ^ 2 + sumOdd N s ^ 2 -
      2 * ((N / 2 : ℕ) : ℤ) ^ 2 + 4 * (1 - mirrorProd N s)) = 16 * k := by linear_combination hk
  generalize energy N (fun _ => 1) + sumEven N s ^ 2 + sumOdd N s ^ 2 - 2 * ((N / 2 : ℕ) : ℤ) ^ 2 +
    4 * (1 - mirrorProd N s) = a at h hk'
  omega

/-- **The cut rule for odd length.** -/
theorem le_of_estarMod16_lt_odd {s : ℕ → ℤ} (hs : IsSign N s) (hN : N % 2 = 1) {best : ℤ}
    (h : estarMod16 (energy N (fun _ => 1) + (sumEven N s ^ 2 - (((N + 1) / 2 : ℕ) : ℤ) ^ 2) +
      (sumOdd N s ^ 2 - ((N / 2 : ℕ) : ℤ) ^ 2) + 2 * ((N : ℤ) - 3) * (((N / 2 : ℕ) : ℤ) - sumOdd N s)) best <
      energy N s) : best ≤ energy N s := by
  obtain ⟨k, hk⟩ := energy_mod_sixteen_odd hs hN
  unfold estarMod16 at h
  have hk' : energy N s - (energy N (fun _ => 1) + (sumEven N s ^ 2 - (((N + 1) / 2 : ℕ) : ℤ) ^ 2) +
      (sumOdd N s ^ 2 - ((N / 2 : ℕ) : ℤ) ^ 2) + 2 * ((N : ℤ) - 3) * (((N / 2 : ℕ) : ℤ) - sumOdd N s)) =
      16 * k := by linear_combination hk
  generalize energy N (fun _ => 1) + (sumEven N s ^ 2 - (((N + 1) / 2 : ℕ) : ℤ) ^ 2) +
    (sumOdd N s ^ 2 - ((N / 2 : ℕ) : ℤ) ^ 2) + 2 * ((N : ℤ) - 3) * (((N / 2 : ℕ) : ℤ) - sumOdd N s) = a at h hk'
  omega

/-- **N = 70**: `E ≡ S₀² + S₁² + 5 + 4 (1 - P) (mod 16)`, so against the record 295 a better sequence has
`E ≤ 279` when `S₀² + S₁² + 4 (1 - P) ≡ 2 (mod 16)` and `E ≤ 287` otherwise. -/
theorem energy_mod_sixteen_70 {s : ℕ → ℤ} (hs : IsSign 70 s) :
    energy 70 s % 16 = (sumEven 70 s ^ 2 + sumOdd 70 s ^ 2 + 5 + 4 * (1 - mirrorProd 70 s)) % 16 := by
  have h16 := energy_mod_sixteen_even hs (by norm_num)
  have h1 := six_energy_one 70 (by norm_num)
  norm_num at h16 h1
  have h1' : energy 70 (fun _ => 1) = 111895 := by linarith
  rw [h1'] at h16
  obtain ⟨k, hk⟩ := h16
  generalize sumEven 70 s ^ 2 = a at hk ⊢
  generalize sumOdd 70 s ^ 2 = b at hk ⊢
  generalize mirrorProd 70 s = c at hk ⊢
  omega

end Labs.Gen
