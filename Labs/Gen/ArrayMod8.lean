module

public import Labs.BarkerArray

/-!
# The energy of a binary array modulo 8 (of half the energy)

For an `s × t` binary array with full-plane off-peak energy `E = ∑_{(u,v) ≠ 0} C(u, v)²`, `E/2` modulo 8
is a function of the four sums `S_χ = ∑ χ(i, j) a_{ij}` over the characters `χ = 1, (-1)^i, (-1)^j,
(-1)^{i+j}`: with `σ = (-1)^s`, `τ = (-1)^t` and `O` the number of nonzero lags with odd overlap,
`2E ≡ 2O + 3(S² - st) + σ(S_r² - st) + τ(S_c² - st) - στ(S_rc² - st) (mod 32)`.
The one-dimensional mod-8 laws are the case `s = 1`.
-/

@[expose] public section

open Finset

namespace Labs.BarkerArray

/-- The sign character `(-1)^x` on `ℤ`. -/
def sgn (x : ℤ) : ℤ := if Even x then 1 else -1

lemma sgn_add (x y : ℤ) : sgn (x + y) = sgn x * sgn y := by
  unfold sgn
  by_cases hx : Even x <;> by_cases hy : Even y <;> simp [hx, hy, Int.even_add] <;> tauto

lemma sgn_mul_self (x : ℤ) : sgn x * sgn x = 1 := by unfold sgn; split_ifs <;> norm_num

lemma sgn_neg (x : ℤ) : sgn (-x) = sgn x := by unfold sgn; simp [even_neg]

/-- A shifted window sum: for `f` vanishing outside `[0, n)` and `0 ≤ i < n`,
`∑_{k < n} f k = ∑_{|u| < n} f (i + u)`. -/
lemma sum_window (n : ℕ) (f : ℤ → ℤ) (hf : ∀ x : ℤ, (x < 0 ∨ (n : ℤ) ≤ x) → f x = 0) {i : ℤ}
    (hi : 0 ≤ i ∧ i < n) : ∑ k ∈ range n, f k = ∑ u ∈ Ioo (-(n : ℤ)) n, f (i + u) := by
  have h1 : ∑ u ∈ Ioo (-(n : ℤ)) n, f (i + u) = ∑ x ∈ (Ioo (-(n : ℤ)) n).map (addLeftEmbedding i), f x := by
    rw [Finset.sum_map]; rfl
  rw [h1, Finset.map_add_left_Ioo]
  have h2 : ∑ k ∈ range n, f k = ∑ x ∈ Ico (0 : ℤ) n, f x := by
    have : Ico (0 : ℤ) n = (range n).map Nat.castEmbedding := by
      ext x; simp only [mem_map, mem_range, Nat.castEmbedding_apply, mem_Ico]
      constructor
      · intro hx; exact ⟨x.toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [this, Finset.sum_map]; rfl
  rw [h2]
  refine Finset.sum_subset (fun x hx => by simp only [mem_Ico, mem_Ioo] at hx ⊢; omega) fun x _ hx => ?_
  simp only [mem_Ico, not_and_or, not_le, not_lt] at hx
  exact hf x (by omega)

/-- **The character identity.** For multiplicative characters `c`, `d` with values `±1`,
`(∑_{i,j} c(i) d(j) a_{ij})² = ∑_{|u| < s, |v| < t} c(u) d(v) C(u, v)`. -/
theorem char_sq (s t : ℕ) (a : ℕ → ℕ → ℤ) (c d : ℤ → ℤ) (hc : ∀ x y, c (x + y) = c x * c y)
    (hc2 : ∀ x, c x * c x = 1) (hd : ∀ x y, d (x + y) = d x * d y) (hd2 : ∀ x, d x * d x = 1) :
    (∑ i ∈ range s, ∑ j ∈ range t, c i * d j * E s t a i j) ^ 2 =
      ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t, c u * d v * corr s t a u v := by
  rw [sq, Finset.sum_mul]
  have key : ∀ i ∈ range s, ∀ j ∈ range t,
      c i * d j * E s t a i j * (∑ k ∈ range s, ∑ l ∈ range t, c k * d l * E s t a k l) =
      ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t,
        c u * d v * (E s t a i j * E s t a (i + u) (j + v)) := by
    intro i hi j hj
    simp only [mem_range] at hi hj
    rw [sum_window s (fun k => ∑ l ∈ range t, c k * d l * E s t a k l) (fun x hx => by
      refine Finset.sum_eq_zero fun l _ => ?_; rw [E_row_out hx]; ring) (i := i) ⟨by omega, by omega⟩]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_window t (fun l => c (i + u) * d l * E s t a (i + u) l) (fun x hx => by
      rw [E_col_out hx]; ring) (i := j) ⟨by omega, by omega⟩]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hc, hd]
    have h1 := hc2 (i : ℤ); have h2 := hd2 (j : ℤ)
    linear_combination (c u * d v * E s t a i j * E s t a (i + u) (j + v)) * (c i * c i * h2 + h1)
  rw [Finset.sum_congr rfl fun i hi => (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun j hj => key i hi j hj)]
  calc _ = ∑ i ∈ range s, ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ j ∈ range t, ∑ v ∈ Ioo (-(t : ℤ)) t,
        c u * d v * (E s t a i j * E s t a (i + u) (j + v)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ i ∈ range s, ∑ j ∈ range t, ∑ v ∈ Ioo (-(t : ℤ)) t,
        c u * d v * (E s t a i j * E s t a (i + u) (j + v)) := Finset.sum_comm
    _ = ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ i ∈ range s, ∑ v ∈ Ioo (-(t : ℤ)) t, ∑ j ∈ range t,
        c u * d v * (E s t a i j * E s t a (i + u) (j + v)) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t, ∑ i ∈ range s, ∑ j ∈ range t,
        c u * d v * (E s t a i j * E s t a (i + u) (j + v)) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [corr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- **Pairing.** A sum over the window of a function symmetric under `(u, v) ↦ (-u, -v)`, vanishing at
the origin and divisible by `m` everywhere, is divisible by `2m`. -/
lemma two_mul_dvd_sum_symm (s t : ℕ) (f : ℤ → ℤ → ℤ) (m : ℤ) (hm : m ≠ 0)
    (hf : ∀ u v, -(s : ℤ) < u → u < s → -(t : ℤ) < v → v < t → m ∣ f u v)
    (hsym : ∀ u v, f (-u) (-v) = f u v) (h0 : f 0 0 = 0) :
    2 * m ∣ ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t, f u v := by
  rw [← Finset.sum_product']
  set k : ℤ × ℤ → ℤ := fun x => f x.1 x.2 / m
  have hk : ∀ x ∈ Ioo (-(s : ℤ)) s ×ˢ Ioo (-(t : ℤ)) t, f x.1 x.2 = m * k x := fun x hx => by
    simp only [mem_product, mem_Ioo] at hx
    exact (Int.mul_ediv_cancel' (hf x.1 x.2 hx.1.1 hx.1.2 hx.2.1 hx.2.2)).symm
  rw [Finset.sum_congr rfl hk, ← Finset.mul_sum, mul_comm 2 m]
  refine mul_dvd_mul_left m ?_
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  refine Finset.sum_involution (fun x _ => -x) (fun x _ => ?_) (fun x _ hx => ?_) (fun x hx => ?_)
    (fun x _ => neg_neg x)
  · have : k (-x) = k x := by simp only [k, Prod.fst_neg, Prod.snd_neg, hsym]
    rw [this]
    generalize ((k x : ℤ) : ZMod 2) = z
    revert z; decide
  · intro hneg
    apply hx
    have : x = 0 := by
      have := congrArg (fun y => y + x) hneg
      simp only [neg_add_cancel] at this
      have h2 : (2 : ℤ) • x = 0 := by rw [two_smul]; exact this.symm
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [this]; simp [k, h0]
  · simp only [mem_product, mem_Ioo] at hx ⊢
    simp only [Prod.fst_neg, Prod.snd_neg]; omega

/-- The per-lag congruence: for `C ≡ ε (mod 2)` with `ε ∈ {0, 1}`,
`2 C² ≡ 2 ε + 4 C (1 - ε) (mod 16)`. -/
lemma lag16 (C ε : ℤ) (hε : ε = 0 ∨ ε = 1) (h : 2 ∣ C - ε) : 16 ∣ 2 * C ^ 2 - 2 * ε - 4 * C * (1 - ε) := by
  obtain ⟨c, hc⟩ := h
  have hC : C = 2 * c + ε := by linarith
  subst hC
  rcases hε with rfl | rfl
  · obtain ⟨r, hr⟩ := Int.even_mul_pred_self c
    exact ⟨r, by linear_combination 8 * hr⟩
  · obtain ⟨r, hr⟩ := Int.even_mul_succ_self c
    exact ⟨r, by linear_combination 8 * hr⟩

/-- The overlap parity of the lag `(u, v)`: `1` when `(s - |u|)(t - |v|)` is odd. -/
def ovOdd (s t : ℕ) (u v : ℤ) : ℤ := if Even (((s : ℤ) + u) * ((t : ℤ) + v)) then 0 else 1

lemma ovOdd_cases (s t : ℕ) (u v : ℤ) : ovOdd s t u v = 0 ∨ ovOdd s t u v = 1 := by
  unfold ovOdd; split_ifs <;> simp

lemma ovOdd_neg (s t : ℕ) (u v : ℤ) : ovOdd s t (-u) (-v) = ovOdd s t u v := by
  unfold ovOdd
  have e : ∀ (n : ℕ) (x : ℤ), Even ((n : ℤ) + -x) ↔ Even ((n : ℤ) + x) := fun n x => by
    rw [← sub_eq_add_neg, Int.even_sub, Int.even_add]
  simp only [Int.even_mul, e]

lemma corr_ovOdd {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a) {u v : ℤ} (hu : |u| ≤ s) (hv : |v| ≤ t) :
    2 ∣ corr s t a u v - ovOdd s t u v := by
  have h := corr_parity ha hu hv
  have h2 : (2 : ℤ) ∣ (s - |u|) * (t - |v|) - ovOdd s t u v := by
    unfold ovOdd
    have eu : Even ((s : ℤ) - |u|) ↔ Even ((s : ℤ) + u) := by
      rcases abs_choice u with h | h <;> rw [h]
      · rw [Int.even_sub, Int.even_add]
      · rw [sub_neg_eq_add]
    have ev : Even ((t : ℤ) - |v|) ↔ Even ((t : ℤ) + v) := by
      rcases abs_choice v with h | h <;> rw [h]
      · rw [Int.even_sub, Int.even_add]
      · rw [sub_neg_eq_add]
    split_ifs with hE
    · rw [sub_zero, even_iff_two_dvd.symm, Int.even_mul, eu, ev, ← Int.even_mul]; exact hE
    · rw [Int.even_mul, ← eu, ← ev, ← Int.even_mul, Int.not_even_iff_odd] at hE
      obtain ⟨r, hr⟩ := hE
      exact ⟨r, by rw [hr]; ring⟩
  have := dvd_add h h2
  convert this using 1; ring

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma ovOdd_sgn (s t : ℕ) (u v : ℤ) :
    (1 - sgn s * sgn u) * (1 - sgn t * sgn v) = 4 * ovOdd s t u v := by
  rw [← sgn_add, ← sgn_add]
  unfold ovOdd sgn
  by_cases h1 : Even ((s : ℤ) + u) <;> by_cases h2 : Even ((t : ℤ) + v) <;>
    simp [h1, h2, Int.even_mul] <;> norm_num

lemma corr_zero {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a) : corr s t a 0 0 = s * t := by
  unfold corr
  rw [show (s * t : ℤ) = ∑ i ∈ range s, ∑ j ∈ range t, (1 : ℤ) by simp]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hi hj
  simp only [add_zero]
  rcases E_sign ha (i := i) (j := j) (by omega) with h | h <;> rw [h] <;> norm_num

/-- Removing the origin from a window sum. -/
lemma sum_off_origin {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (g : ℤ → ℤ → ℤ) :
    ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t, (if (u, v) = (0, 0) then 0 else g u v) =
      ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t, g u v - g 0 0 := by
  have h : ∀ u v, (if (u, v) = ((0 : ℤ), (0 : ℤ)) then 0 else g u v) =
      g u v - (if u = 0 then (if v = 0 then g 0 0 else 0) else 0) := by
    intro u v
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv]
  simp_rw [h, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0 : ℤ) (by simp only [mem_Ioo]; omega)
    (fun u _ hu => by simp [hu])]
  simp only [if_true]
  rw [Finset.sum_ite_eq' (Ioo (-(t : ℤ)) t), if_pos (by simp only [mem_Ioo]; omega)]

/-- The twisted sums `∑_{(u,v) ≠ 0} c(u) d(v) C(u, v) = S_χ² - st`. -/
lemma twisted_sum {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a)
    (c d : ℤ → ℤ) (hc : ∀ x y, c (x + y) = c x * c y) (hc2 : ∀ x, c x * c x = 1)
    (hd : ∀ x y, d (x + y) = d x * d y) (hd2 : ∀ x, d x * d x = 1) :
    ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t,
      (if (u, v) = (0, 0) then 0 else c u * d v * corr s t a u v) =
      (∑ i ∈ range s, ∑ j ∈ range t, c i * d j * E s t a i j) ^ 2 - s * t := by
  have hc0 : c 0 = 1 := by have := hc 0 0; have := hc2 0; simp only [add_zero] at *; nlinarith
  have hd0 : d 0 = 1 := by have := hd 0 0; have := hd2 0; simp only [add_zero] at *; nlinarith
  rw [sum_off_origin hs ht, char_sq s t a c d hc hc2 hd hd2, hc0, hd0, corr_zero ha]; ring

/-- **The energy of a binary array modulo 32 (of twice the energy).** With `S`, `S_r`, `S_c`, `S_rc` the
sums of `a_{ij}`, `(-1)^i a_{ij}`, `(-1)^j a_{ij}`, `(-1)^{i+j} a_{ij}`, `σ = (-1)^s`, `τ = (-1)^t` and `O` the
number of nonzero lags with odd overlap,
`2E ≡ 2O + 3(S² - st) + σ(S_r² - st) + τ(S_c² - st) - στ(S_rc² - st) (mod 32)`. -/
theorem energy_mod_thirtytwo {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a) :
    32 ∣ 2 * (∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t,
        (if (u, v) = (0, 0) then 0 else corr s t a u v ^ 2)) -
      (2 * (∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t,
          (if (u, v) = (0, 0) then 0 else ovOdd s t u v)) +
        3 * ((∑ i ∈ range s, ∑ j ∈ range t, 1 * 1 * E s t a i j) ^ 2 - s * t) +
        sgn s * ((∑ i ∈ range s, ∑ j ∈ range t, sgn i * 1 * E s t a i j) ^ 2 - s * t) +
        sgn t * ((∑ i ∈ range s, ∑ j ∈ range t, 1 * sgn j * E s t a i j) ^ 2 - s * t) -
        sgn s * sgn t * ((∑ i ∈ range s, ∑ j ∈ range t, sgn i * sgn j * E s t a i j) ^ 2 - s * t)) := by
  have one_add : ∀ x y : ℤ, (fun _ : ℤ => (1 : ℤ)) (x + y) = (fun _ => (1 : ℤ)) x * (fun _ => (1 : ℤ)) y :=
    fun _ _ => by simp
  have one_sq : ∀ x : ℤ, (fun _ : ℤ => (1 : ℤ)) x * (fun _ => (1 : ℤ)) x = 1 := fun _ => by simp
  rw [← twisted_sum hs ht ha _ _ one_add one_sq one_add one_sq,
    ← twisted_sum hs ht ha _ _ sgn_add sgn_mul_self one_add one_sq,
    ← twisted_sum hs ht ha _ _ one_add one_sq sgn_add sgn_mul_self,
    ← twisted_sum hs ht ha _ _ sgn_add sgn_mul_self sgn_add sgn_mul_self]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  show (2 * 16 : ℤ) ∣ _
  refine two_mul_dvd_sum_symm s t _ 16 (by norm_num) (fun u v hu1 hu2 hv1 hv2 => ?_) (fun u v => ?_) ?_
  · split_ifs with h0
    · simp
    · have hp := corr_ovOdd ha (u := u) (v := v) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      have hl := lag16 _ _ (ovOdd_cases s t u v) hp
      have ho := ovOdd_sgn s t u v
      convert hl using 1
      linear_combination (corr s t a u v) * ho
  · have hneg : ((-u, -v) = ((0 : ℤ), (0 : ℤ))) ↔ ((u, v) = ((0 : ℤ), (0 : ℤ))) := by
      simp only [Prod.mk.injEq, neg_eq_zero]
    simp only [hneg, corr_neg, ovOdd_neg, sgn_neg]
  · simp

lemma sgn_natCast (n : ℕ) : sgn n = (-1) ^ n := by
  unfold sgn
  rcases Nat.even_or_odd n with h | h
  · rw [if_pos (by exact_mod_cast h), h.neg_one_pow]
  · rw [if_neg (by rw [Int.not_even_iff_odd]; exact_mod_cast h), h.neg_one_pow]

lemma ovOdd_eq (s t : ℕ) {u v : ℤ} :
    ovOdd s t u v = if Odd (((s : ℤ) - |u|) * ((t : ℤ) - |v|)) then 1 else 0 := by
  have eu : Even ((s : ℤ) - |u|) ↔ Even ((s : ℤ) + u) := by
    rcases abs_choice u with h | h <;> rw [h]
    · rw [Int.even_sub, Int.even_add]
    · rw [sub_neg_eq_add]
  have ev : Even ((t : ℤ) - |v|) ↔ Even ((t : ℤ) + v) := by
    rcases abs_choice v with h | h <;> rw [h]
    · rw [Int.even_sub, Int.even_add]
    · rw [sub_neg_eq_add]
  unfold ovOdd
  have : Even (((s : ℤ) + u) * ((t : ℤ) + v)) ↔ ¬ Odd (((s : ℤ) - |u|) * ((t : ℤ) - |v|)) := by
    rw [Int.not_odd_iff_even, Int.even_mul, Int.even_mul, eu, ev]
  by_cases h : Odd (((s : ℤ) - |u|) * ((t : ℤ) - |v|))
  · rw [if_neg (by rw [this]; exact not_not.mpr h), if_pos h]
  · rw [if_pos (this.mpr h), if_neg h]

/-- `energy_mod_thirtytwo` with `(-1)^i` for the characters and the odd-overlap lags counted. -/
theorem energy_mod_thirtytwo' {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a) :
    2 * energy s t a ≡
      2 * ((Ioo (-(s : ℤ)) s ×ˢ Ioo (-(t : ℤ)) t).filter
          (fun x => x ≠ (0, 0) ∧ Odd (((s : ℤ) - |x.1|) * ((t : ℤ) - |x.2|)))).card +
        3 * ((∑ i ∈ range s, ∑ j ∈ range t, a i j) ^ 2 - s * t) +
        (-1) ^ s * ((∑ i ∈ range s, ∑ j ∈ range t, (-1) ^ i * a i j) ^ 2 - s * t) +
        (-1) ^ t * ((∑ i ∈ range s, ∑ j ∈ range t, (-1) ^ j * a i j) ^ 2 - s * t) -
        (-1) ^ (s + t) * ((∑ i ∈ range s, ∑ j ∈ range t, (-1) ^ (i + j) * a i j) ^ 2 - s * t) [ZMOD 32] := by
  have h := energy_mod_thirtytwo hs ht ha
  have hE : ∀ (w : ℕ → ℕ → ℤ), (∑ i ∈ range s, ∑ j ∈ range t, w i j * E s t a i j) =
      ∑ i ∈ range s, ∑ j ∈ range t, w i j * a i j := fun w =>
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      simp only [mem_range] at hi hj; rw [E_nat hi hj]
  simp only [hE] at h
  simp only [sgn_natCast, one_mul, mul_one] at h
  have hO : (∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t,
      (if (u, v) = (0, 0) then 0 else ovOdd s t u v)) =
      (((Ioo (-(s : ℤ)) s ×ˢ Ioo (-(t : ℤ)) t).filter
        (fun x => x ≠ (0, 0) ∧ Odd (((s : ℤ) - |x.1|) * ((t : ℤ) - |x.2|)))).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ovOdd_eq]
    by_cases h0 : x = (0, 0)
    · simp [h0, Prod.ext_iff]
    · have : ¬ ((x.1, x.2) = ((0 : ℤ), (0 : ℤ))) := by simpa using h0
      rw [if_neg this]
      by_cases ho : Odd (((s : ℤ) - |x.1|) * ((t : ℤ) - |x.2|)) <;> simp [ho, h0]
  rw [hO] at h
  have hst : ((-1 : ℤ) ^ s) * (-1) ^ t = (-1) ^ (s + t) := (pow_add _ _ _).symm
  have hij : ∀ i j : ℕ, ((-1 : ℤ) ^ i) * (-1) ^ j = (-1) ^ (i + j) := fun i j => (pow_add _ _ _).symm
  simp only [hst, hij] at h
  exact (Int.modEq_iff_dvd.mpr h).symm

end Labs.BarkerArray
