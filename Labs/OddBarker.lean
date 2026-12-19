module

public import Mathlib

/-!
# Barker sequences of odd length (Turyn and Storer)

A Barker sequence of odd length `n` has `n ∈ {1, 3, 5, 7, 11, 13}`. The proof follows Schmidt and
Willms (2015), written with the products `d k = A k * A (k + 1)` of neighbouring entries: the ends of
the sequence mirror each other (`d (n - k) = - d k`), the products double (`d k = d (2 k)`), and an
Abel summation over two correlations bounds the length by the first two run lengths.

Indices are `1, …, n`; `C u = ∑_{k = 1}^{n - u} A k A (k + u)`.
-/

@[expose] public section

open Finset

namespace Labs.OddBarker

/-- Entries `1, …, n` are `±1`. -/
def Sgn (n : ℕ) (A : ℕ → ℤ) : Prop := ∀ k, 1 ≤ k → k ≤ n → A k = 1 ∨ A k = -1

/-- The aperiodic autocorrelation at shift `u`, indices from `1`. -/
def C (n : ℕ) (A : ℕ → ℤ) (u : ℕ) : ℤ := ∑ i ∈ range (n - u), A (i + 1) * A (i + 1 + u)

/-- A Barker sequence: `|C u| ≤ 1` for `0 < u < n`. -/
def Bark (n : ℕ) (A : ℕ → ℤ) : Prop := Sgn n A ∧ ∀ u, 1 ≤ u → u < n → |C n A u| ≤ 1

/-! ### Sums and products of signs modulo 4 -/

lemma pm_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

lemma pm_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by rcases hx with rfl | rfl <;> norm_num

lemma pm_mod {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := pm_sq hx

/-- Two signs congruent modulo 4 are equal. -/
lemma pm_eq {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (h : x % 4 = y % 4) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

lemma pm_prod {m : ℕ} {f : ℕ → ℤ} (hf : ∀ i < m, f i = 1 ∨ f i = -1) :
    ∏ i ∈ range m, f i = 1 ∨ ∏ i ∈ range m, f i = -1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ]
    exact pm_mul (ih fun i hi => hf i (by omega)) (hf m (by omega))

/-- `∑ x ≡ m + ∏ x - 1 (mod 4)` for `m` signs. -/
lemma sum_mod_four {m : ℕ} {f : ℕ → ℤ} (hf : ∀ i < m, f i = 1 ∨ f i = -1) :
    (∑ i ∈ range m, f i) % 4 = ((m : ℤ) + ∏ i ∈ range m, f i - 1) % 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have hP := pm_prod (m := m) fun i hi => hf i (by omega)
    rcases hf m (by omega) with h | h <;> rw [h] <;> rcases hP with hp | hp <;> rw [hp] at h1 ⊢ <;>
      push_cast <;> omega

/-- The signed version: `∑ (-1)^i x_i ≡ (m mod 2) + ∏ x - 1 (mod 4)`. -/
lemma alt_sum_mod_four {m : ℕ} {f : ℕ → ℤ} (hf : ∀ i < m, f i = 1 ∨ f i = -1) :
    (∑ i ∈ range m, (-1) ^ i * f i) % 4 = (((m % 2 : ℕ) : ℤ) + ∏ i ∈ range m, f i - 1) % 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have hP := pm_prod (m := m) fun i hi => hf i (by omega)
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm : m % 2 = 0 := by omega
      have hm' : (m + 1) % 2 = 1 := by omega
      rw [hm] at h1; rw [hm', Even.neg_one_pow ⟨r, hr⟩, one_mul]
      rcases hf m (by omega) with h | h <;> rw [h] <;> rcases hP with hp | hp <;> rw [hp] at h1 ⊢ <;>
        push_cast at h1 ⊢ <;> omega
    · have hm : m % 2 = 1 := by omega
      have hm' : (m + 1) % 2 = 0 := by omega
      rw [hm] at h1; rw [hm', Odd.neg_one_pow ⟨r, hr⟩]
      rcases hf m (by omega) with h | h <;> rw [h] <;> rcases hP with hp | hp <;> rw [hp] at h1 ⊢ <;>
        push_cast at h1 ⊢ <;> omega

/-! ### Correlations modulo 4 -/

/-- The product of the terms of `C u`. -/
def P (n : ℕ) (A : ℕ → ℤ) (u : ℕ) : ℤ := ∏ i ∈ range (n - u), A (i + 1) * A (i + 1 + u)

variable {n : ℕ} {A : ℕ → ℤ}

lemma term_pm (hA : Sgn n A) {u i : ℕ} (hi : i < n - u) : A (i + 1) * A (i + 1 + u) = 1 ∨
    A (i + 1) * A (i + 1 + u) = -1 :=
  pm_mul (hA _ (by omega) (by omega)) (hA _ (by omega) (by omega))

lemma P_pm (hA : Sgn n A) (u : ℕ) : P n A u = 1 ∨ P n A u = -1 :=
  pm_prod fun i hi => term_pm hA hi

lemma C_mod (hA : Sgn n A) (u : ℕ) : C n A u % 4 = (((n - u : ℕ) : ℤ) + P n A u - 1) % 4 :=
  sum_mod_four fun i hi => term_pm hA hi

lemma C_zero (hA : Sgn n A) : C n A 0 = n := by
  unfold C
  rw [Finset.sum_congr rfl fun i hi => by rw [add_zero, pm_sq (hA (i + 1) (by omega)
    (by simp at hi; omega))]]
  simp

lemma mul_mod_four {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (x * y) % 4 = (x + y - 1) % 4 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

lemma sum_A_mod (hA : Sgn n A) : (∑ i ∈ range n, A (i + 1)) % 2 = (n : ℤ) % 2 := by
  have h := sum_mod_four (m := n) (f := fun i => A (i + 1)) fun i hi => hA _ (by omega) (by omega)
  have hP := pm_prod (m := n) (f := fun i => A (i + 1)) fun i hi => hA _ (by omega) (by omega)
  rcases hP with hp | hp <;> rw [hp] at h <;> omega

/-- `C u + C (n - u) ≡ n (mod 4)`. -/
lemma C_add_mod (hA : Sgn n A) {u : ℕ} (hu : u ≤ n) :
    (C n A u + C n A (n - u)) % 4 = (n : ℤ) % 4 := by
  have key : ∀ v, v ≤ n → C n A v % 4 =
      ((∑ i ∈ range (n - v), A (i + 1)) + (∑ i ∈ range (n - v), A (i + 1 + v)) - ((n - v : ℕ) : ℤ)) % 4 := by
    intro v hv
    unfold C
    have : ∑ i ∈ range (n - v), A (i + 1) + ∑ i ∈ range (n - v), A (i + 1 + v) - ((n - v : ℕ) : ℤ) =
        ∑ i ∈ range (n - v), (A (i + 1) + A (i + 1 + v) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp
    rw [this, Finset.sum_int_mod, Finset.sum_int_mod (f := fun i => A (i + 1) + A (i + 1 + v) - 1)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    exact mul_mod_four (hA _ (by omega) (by omega)) (hA _ (by omega) (by omega))
  have h1 := key u hu
  have h2 := key (n - u) (by omega)
  rw [show n - (n - u) = u by omega] at h2
  have e1 : ∑ i ∈ range n, A (i + 1) = ∑ i ∈ range (n - u), A (i + 1) + ∑ i ∈ range u, A (i + 1 + (n - u)) := by
    conv_lhs => rw [show n = (n - u) + u by omega]
    rw [Finset.sum_range_add]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring_nf
  have e2 : ∑ i ∈ range n, A (i + 1) = ∑ i ∈ range u, A (i + 1) + ∑ i ∈ range (n - u), A (i + 1 + u) := by
    conv_lhs => rw [show n = u + (n - u) by omega]
    rw [Finset.sum_range_add]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring_nf
  have hS := sum_A_mod hA
  have hnu : ((n - u : ℕ) : ℤ) + (u : ℤ) = n := by omega
  omega

/-- Odd shifts of an odd-length Barker sequence vanish. -/
lemma C_odd (hB : Bark n A) (hn : Odd n) {u : ℕ} (hu : Odd u) (h1 : 1 ≤ u) (h2 : u < n) :
    C n A u = 0 := by
  have h := C_mod hB.1 u
  have hb := hB.2 u h1 h2
  rw [abs_le] at hb
  obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb'⟩ := hu
  have : ((n - u : ℕ) : ℤ) = 2 * a - 2 * b := by omega
  rcases P_pm hB.1 u with hp | hp <;> rw [hp, this] at h <;> omega

/-- Even shifts (`0` included) are `≡ n (mod 4)`. -/
lemma C_even (hB : Bark n A) (hn : Odd n) {u : ℕ} (hu : Even u) (h2 : u < n) :
    C n A u % 4 = (n : ℤ) % 4 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · rw [C_zero hB.1]
  have h := C_add_mod hB.1 h2.le
  have hodd : Odd (n - u) := by
    obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hu; exact ⟨a - b, by omega⟩
  rw [C_odd hB hn (u := n - u) hodd (by omega) (by omega), add_zero] at h
  exact h

/-- The product of the terms of `C u`, modulo 4. -/
lemma P_mod (hB : Bark n A) (hn : Odd n) {u : ℕ} (h2 : u < n) :
    P n A u % 4 = (if u % 2 = 1 then 1 + (u : ℤ) - n else (u : ℤ) + 1) % 4 := by
  have h := C_mod hB.1 u
  have hnu : ((n - u : ℕ) : ℤ) = n - u := by omega
  rw [hnu] at h
  split_ifs with hu
  · have := C_odd hB hn (Nat.odd_iff.mpr hu) (by omega) h2
    rw [this] at h; omega
  · have := C_even hB hn (Nat.even_iff.mpr (by omega)) h2
    omega

lemma P_mul_succ (hA : Sgn n A) {u : ℕ} (hu : u + 2 ≤ n) :
    P n A u * P n A (u + 1) = A (u + 1) * A (n - u) := by
  obtain ⟨m, hm⟩ : ∃ m, n - u = m + 1 := ⟨n - u - 1, by omega⟩
  have hm' : n - (u + 1) = m := by omega
  unfold P
  rw [hm, hm', Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_range_succ (fun i => A (i + 1)),
    prod_range_succ' (fun i => A (i + 1 + u))]
  have hX := pm_prod (m := m) (f := fun i => A (i + 1)) fun i hi => hA _ (by omega) (by omega)
  have hY := pm_prod (m := m) (f := fun i => A (i + 1 + (u + 1))) fun i hi => hA _ (by omega) (by omega)
  have e : ∏ i ∈ range m, A (i + 1 + 1 + u) = ∏ i ∈ range m, A (i + 1 + (u + 1)) :=
    Finset.prod_congr rfl fun i _ => by ring_nf
  rw [e, show m + 1 = n - u by omega, zero_add, add_comm 1 u]
  have hX2 := pm_sq hX; have hY2 := pm_sq hY
  linear_combination (A (n - u) * A (u + 1)) *
    ((∏ i ∈ range m, A (i + 1 + (u + 1))) * (∏ i ∈ range m, A (i + 1 + (u + 1))) * hX2 + hY2)

/-! ### The two ends mirror each other -/

/-- **End products.** `A k A (n + 1 - k) ≡ 2k - n (mod 4)`. -/
lemma ends (hB : Bark n A) (hn : Odd n) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    (A k * A (n + 1 - k)) % 4 = (2 * (k : ℤ) - n) % 4 := by
  have hA := hB.1
  have main : ∀ k, 1 ≤ k → k + 1 ≤ n → (A k * A (n + 1 - k)) % 4 = (2 * (k : ℤ) - n) % 4 := by
    intro k hk1 hk
    obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
    have h := P_mul_succ hA (u := u) (by omega)
    rw [show n + 1 - (u + 1) = n - u by omega, ← h]
    have h1 := P_mod hB hn (u := u) (by omega)
    have h2 := P_mod hB hn (u := u + 1) (by omega)
    rw [mul_mod_four (P_pm hA u) (P_pm hA (u + 1))]
    push_cast at h1 h2 ⊢
    split_ifs at h1 h2 <;> omega
  rcases lt_or_eq_of_le hk with hlt | rfl
  · exact main k hk1 (by omega)
  · rcases Nat.lt_or_ge 1 k with h1 | h1
    · have := main 1 le_rfl (by omega)
      rw [show k + 1 - 1 = k by omega] at this
      rw [show k + 1 - k = 1 by omega, mul_comm]
      obtain ⟨a, ha⟩ := hn
      omega
    · have : k = 1 := by omega
      subst this
      rw [show 1 + 1 - 1 = 1 by omega, pm_sq (hA 1 le_rfl le_rfl)]; norm_num

/-- The product of neighbours `d k = A k A (k + 1)`. -/
def d (A : ℕ → ℤ) (k : ℕ) : ℤ := A k * A (k + 1)

lemma d_pm (hA : Sgn n A) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) : d A k = 1 ∨ d A k = -1 :=
  pm_mul (hA k hk1 (by omega)) (hA (k + 1) (by omega) hk)

/-- **Mirror.** `d (n - k) = - d k` for `1 ≤ k ≤ n - 1`. -/
lemma mirror (hB : Bark n A) (hn : Odd n) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) :
    d A (n - k) = - d A k := by
  have hA := hB.1
  have e1 := ends hB hn (k := k) hk1 (by omega)
  have e2 := ends hB hn (k := k + 1) (by omega) hk
  have hx := pm_mul (hA k hk1 (by omega)) (hA (n + 1 - k) (by omega) (by omega))
  have hy := pm_mul (hA (k + 1) (by omega) hk) (hA (n + 1 - (k + 1)) (by omega) (by omega))
  have hprod : (A k * A (n + 1 - k)) * (A (k + 1) * A (n + 1 - (k + 1))) = -1 := by
    apply pm_eq (pm_mul hx hy) (by norm_num)
    rw [mul_mod_four hx hy]
    obtain ⟨a, ha⟩ := hn
    generalize A k * A (n + 1 - k) = x at e1 hx ⊢
    generalize A (k + 1) * A (n + 1 - (k + 1)) = y at e2 hy ⊢
    push_cast at e2
    omega
  have hdk := pm_sq (d_pm hA hk1 hk)
  unfold d at hdk ⊢
  rw [show n - k + 1 = n + 1 - k by omega, show n + 1 - (k + 1) = n - k by omega] at *
  linear_combination (A k * A (k + 1)) * hprod - (A (n - k) * A (n + 1 - k)) * hdk

/-! ### Doubling -/

lemma E_alt (hB : Bark n A) (hn : Odd n) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n) :
    A j * A (n + 1 - j) = A 1 * A n * (-1) ^ (j - 1) := by
  have hA := hB.1
  have hx := pm_mul (hA j hj1 hj) (hA (n + 1 - j) (by omega) (by omega))
  have h1 := pm_mul (hA 1 le_rfl (by omega)) (hA n (by omega) le_rfl)
  have e := ends hB hn hj1 hj
  have e1 := ends hB hn (k := 1) le_rfl (by omega)
  rw [show n + 1 - 1 = n by omega] at e1
  rcases Nat.even_or_odd (j - 1) with hp | hp
  · rw [hp.neg_one_pow, mul_one]
    apply pm_eq hx h1
    obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hp
    push_cast at e e1; omega
  · rw [hp.neg_one_pow, mul_neg_one]
    apply pm_eq hx (by rcases h1 with h | h <;> rw [h] <;> norm_num)
    obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hp
    push_cast at e e1; omega

/-- `∏_{k = 1}^{2r + 1} A k = A (r + 1)`. -/
lemma Q_eq (hB : Bark n A) (hn : Odd n) {r : ℕ} (hr : 2 * r + 3 ≤ n) :
    ∏ i ∈ range (2 * r + 1), A (i + 1) = A (r + 1) := by
  have hA := hB.1
  set L := n - (2 * r + 1)
  have hL : n - L = 2 * r + 1 := by omega
  -- the correlation at `L` is `A 1 A n`
  have hCL : C n A L = A 1 * A n := by
    have hev : Even L := by obtain ⟨a, ha⟩ := hn; exact ⟨a - r, by omega⟩
    have hm := C_even hB hn hev (by omega)
    have hb := hB.2 L (by omega) (by omega)
    have e1 := ends hB hn (k := 1) le_rfl (by omega)
    rw [show n + 1 - 1 = n by omega] at e1
    have h1 := pm_mul (hA 1 le_rfl (by omega)) (hA n (by omega) le_rfl)
    rw [abs_le] at hb
    obtain ⟨a, ha⟩ := hn
    rcases h1 with h | h <;> rw [h] at e1 ⊢ <;> omega
  set f : ℕ → ℤ := fun i => A (i + 1) * A (2 * r + 1 - i) with hfdef
  set g : ℕ → ℤ := fun i => (-1) ^ i * f i with hgdef
  have hpar : ∀ a b : ℕ, (a + b) % 2 = 0 → ((-1 : ℤ) ^ a) = (-1) ^ b := by
    intro a b hab
    have h : ((-1 : ℤ) ^ a) * (-1) ^ b = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow (Nat.even_iff.mpr hab)
    have hb : ((-1 : ℤ) ^ b) * (-1) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℤ) ^ b * h - (-1 : ℤ) ^ a * hb
  have hterm : ∀ i < 2 * r + 1, A (i + 1) * A (i + 1 + L) = A 1 * A n * g i := by
    intro i hi
    have hj := E_alt hB hn (j := 2 * r + 1 - i) (by omega) (by omega)
    have hsq := pm_sq (hA (2 * r + 1 - i) (by omega) (by omega))
    rw [show n + 1 - (2 * r + 1 - i) = i + 1 + L by omega,
      hpar (2 * r + 1 - i - 1) i (by omega)] at hj
    simp only [hgdef, hfdef]
    linear_combination (A (i + 1) * A (2 * r + 1 - i)) * hj - (A (i + 1) * A (i + 1 + L)) * hsq
  have hsum : ∑ i ∈ range (2 * r + 1), g i = 1 := by
    have h1 : C n A L = A 1 * A n * ∑ i ∈ range (2 * r + 1), g i := by
      unfold C; rw [hL, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => hterm i (by simpa using hi)
    have hsq := pm_sq (pm_mul (hA 1 le_rfl (by omega)) (hA n (by omega) le_rfl))
    rw [hCL] at h1
    linear_combination (-(A 1 * A n)) * h1 - (∑ i ∈ range (2 * r + 1), g i - 1) * hsq
  have hsym : ∀ t ≤ 2 * r, g (2 * r - t) = g t := by
    intro t ht
    simp only [hgdef, hfdef]
    rw [hpar (2 * r - t) t (by omega), show 2 * r - t + 1 = 2 * r + 1 - t by omega,
      show 2 * r + 1 - (2 * r - t) = t + 1 by omega]
    ring
  have hmid : g r = (-1) ^ r := by
    simp only [hgdef, hfdef]
    rw [show 2 * r + 1 - r = r + 1 by omega, pm_sq (hA (r + 1) (by omega) (by omega)), mul_one]
  have hsplit : ∑ i ∈ range (2 * r + 1), g i = 2 * ∑ i ∈ range r, g i + (-1) ^ r := by
    rw [show 2 * r + 1 = (r + 1) + r by omega, Finset.sum_range_add, Finset.sum_range_succ, hmid]
    have : ∑ i ∈ range r, g (r + 1 + i) = ∑ i ∈ range r, g i := by
      rw [← Finset.sum_range_reflect g r]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [mem_range] at hi
        rw [show r + 1 + i = 2 * r - (r - 1 - i) by omega, hsym _ (by omega)]
    rw [this]; ring
  have hf : ∀ i < r, f i = 1 ∨ f i = -1 := fun i hi =>
    pm_mul (hA _ (by omega) (by omega)) (hA _ (by omega) (by omega))
  have halt := alt_sum_mod_four hf
  have hS : ∑ i ∈ range r, (-1) ^ i * f i = ∑ i ∈ range r, g i := rfl
  rw [hS] at halt
  have hPf : ∏ i ∈ range r, f i = 1 := by
    apply pm_eq (pm_prod hf) (Or.inl rfl)
    rw [hsplit] at hsum
    rcases Nat.even_or_odd r with hr2 | hr2
    · rw [hr2.neg_one_pow] at hsum
      have : r % 2 = 0 := Nat.even_iff.mp hr2
      rw [this] at halt
      rcases pm_prod hf with h | h <;> rw [h] at halt ⊢ <;> push_cast at halt <;> omega
    · rw [hr2.neg_one_pow] at hsum
      have : r % 2 = 1 := Nat.odd_iff.mp hr2
      rw [this] at halt
      rcases pm_prod hf with h | h <;> rw [h] at halt ⊢ <;> push_cast at halt <;> omega
  rw [show 2 * r + 1 = (r + 1) + r by omega, Finset.prod_range_add, Finset.prod_range_succ]
  have : ∏ i ∈ range r, A (r + 1 + i + 1) = ∏ i ∈ range r, A (2 * r + 1 - i) := by
    rw [← Finset.prod_range_reflect (fun i => A (r + 1 + i + 1)) r]
    exact Finset.prod_congr rfl fun i hi => by
      simp only [mem_range] at hi; congr 1; omega
  rw [this]
  have hP2 : (∏ i ∈ range r, A (i + 1)) * ∏ i ∈ range r, A (2 * r + 1 - i) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact hPf
  linear_combination A (r + 1) * hP2

/-- **Doubling.** `d k = d (2 k)` for `1 ≤ k` and `2k + 3 ≤ n`. -/
lemma doubling (hB : Bark n A) (hn : Odd n) {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k + 3 ≤ n) :
    d A k = d A (2 * k) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h1 := Q_eq hB hn (r := r) (by omega)
  have h2 := Q_eq hB hn (r := r + 1) (by omega)
  rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by ring, Finset.prod_range_succ,
    Finset.prod_range_succ, h1] at h2
  have hsq := pm_sq (hB.1 (r + 1) (by omega) (by omega))
  unfold d
  rw [show 2 * r + 2 + 1 = 2 * r + 1 + 1 + 1 by ring] at h2
  rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring]
  linear_combination (-A (r + 1)) * h2 + (A (2 * r + 1 + 1) * A (2 * r + 1 + 1 + 1)) * hsq

/-! ### Runs: the first run length `p` and the first boundary `q` off the multiples of `p` -/

/-- The setting of Schmidt and Willms: `A 1 = A 2 = 1`, the first sign change after `p`, and `q` the
first sign change (or the end `n`) at a position not divisible by `p`. -/
structure Runs (n : ℕ) (A : ℕ → ℤ) (p q : ℕ) : Prop where
  bark : Bark n A
  odd : Odd n
  n7 : 7 ≤ n
  a1 : A 1 = 1
  p2 : 2 ≤ p
  pn : p + 1 ≤ n
  dp : d A p = -1
  before : ∀ k, 1 ≤ k → k < p → d A k = 1
  pq : p < q
  qn : q ≤ n
  ndvd : ¬ p ∣ q
  qend : q = n ∨ d A q = -1
  bdry : ∀ k, 1 ≤ k → k < q → d A k = -1 → p ∣ k

variable {p q : ℕ}

lemma same_of_d (hA : Sgn n A) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) (h : d A k = 1) :
    A (k + 1) = A k := by
  have := pm_sq (hA k hk1 (by omega)); unfold d at h
  linear_combination A k * h - A (k + 1) * this

lemma flip_of_d (hA : Sgn n A) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) (h : d A k = -1) :
    A (k + 1) = - A k := by
  have := pm_sq (hA k hk1 (by omega)); unfold d at h
  linear_combination A k * h - A (k + 1) * this

lemma Runs.first (R : Runs n A p q) : ∀ k, 1 ≤ k → k ≤ p → A k = 1 := by
  intro k hk1 hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact R.a1
    · rw [same_of_d R.bark.1 hk0 (by have := R.pn; omega) (R.before k hk0 (by omega)), ih hk0 (by omega)]

lemma Runs.after (R : Runs n A p q) : A (p + 1) = -1 := by
  rw [flip_of_d R.bark.1 (by have := R.p2; omega) R.pn R.dp, R.first p (by have := R.p2; omega) le_rfl]

lemma Runs.mirror (R : Runs n A p q) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) :
    d A (n - k) = - d A k := Labs.OddBarker.mirror R.bark R.odd hk1 hk

lemma Runs.doubling (R : Runs n A p q) {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k + 3 ≤ n) :
    d A k = d A (2 * k) := Labs.OddBarker.doubling R.bark R.odd hk1 hk

/-- `n ≥ 2p - 1`: the alternating tail of length `p` cannot overlap the first run. -/
lemma Runs.long (R : Runs n A p q) : 2 * p ≤ n + 1 := by
  by_contra h
  have hp2 := R.p2; have hpn := R.pn
  have h1 := R.mirror (k := p - 1) (by omega) (by omega)
  rw [R.before (p - 1) (by omega) (by omega), R.before (n - (p - 1)) (by omega) (by omega)] at h1
  norm_num at h1

lemma Runs.p_odd (R : Runs n A p q) : Odd p := by
  have hl := R.long; have := R.n7; have hp2 := R.p2
  rcases Nat.even_or_odd p with ⟨r, hr⟩ | h
  · exfalso
    have h1 := R.doubling (k := r) (by omega) (by omega)
    rw [show 2 * r = p by omega, R.dp, R.before r (by omega) (by omega)] at h1
    norm_num at h1
  · exact h

lemma Runs.p3 (R : Runs n A p q) : 3 ≤ p := by
  obtain ⟨r, hr⟩ := R.p_odd; have := R.p2; omega

lemma dvd_gap {p a b : ℕ} (ha : p ∣ a) (hb : p ∣ b) (hab : a < b) (hb' : b < a + p) : False := by
  have := Nat.dvd_sub hb ha
  have := Nat.le_of_dvd (by omega) this
  omega

/-- `n ≥ 2q - 3`: the head and the mirrored tail overlap in at most three places. -/
lemma Runs.qlong (R : Runs n A p q) : 2 * q ≤ n + 3 := by
  by_contra h
  have hp3 := R.p3; have hpq := R.pq; have hqn := R.qn
  have hit : ∀ j, n - q + 1 ≤ j → j + 1 ≤ q → p ∣ j ∨ p ∣ n - j := by
    intro j hj1 hj2
    have hm := R.mirror (k := j) (by omega) (by omega)
    rcases d_pm R.bark.1 (k := j) (by omega) (by omega) with h1 | h1
    · right; exact R.bdry (n - j) (by omega) (by omega) (by rw [hm, h1])
    · left; exact R.bdry j (by omega) (by omega) h1
  have h0 := hit (n - q + 1) le_rfl (by omega)
  have h1 := hit (n - q + 2) (by omega) (by omega)
  have h2 := hit (n - q + 3) (by omega) (by omega)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  all_goals first
    | exact dvd_gap h0 h1 (by omega) (by omega)
    | exact dvd_gap h0 h2 (by omega) (by omega)
    | exact dvd_gap h1 h2 (by omega) (by omega)
    | exact dvd_gap h1 h0 (by omega) (by omega)
    | exact dvd_gap h2 h0 (by omega) (by omega)
    | exact dvd_gap h2 h1 (by omega) (by omega)

lemma Runs.q_odd (R : Runs n A p q) : Odd q := by
  rcases R.qend with h | h
  · rw [h]; exact R.odd
  have hl := R.qlong; have := R.n7; have hp3 := R.p3; have hpq := R.pq
  rcases Nat.even_or_odd q with ⟨r, hr⟩ | ho
  · exfalso
    have hodd := R.odd; obtain ⟨a, ha⟩ := hodd
    have h1 := R.doubling (k := r) (by omega) (by omega)
    rw [show 2 * r = q by omega, h] at h1
    have hd := R.bdry r (by omega) (by omega) h1
    exact R.ndvd (by rw [show q = r * 2 by omega]; exact Dvd.dvd.mul_right hd 2)
  · exact ho

/-! ### The key lemma: `n ≤ p + q + 1` -/

lemma C_even_val (hB : Bark n A) (hn : Odd n) {L : ℕ} (hev : Even L) (h1 : 1 ≤ L) (h2 : L < n) :
    C n A L = A 1 * A n := by
  have hA := hB.1
  have hm := C_even hB hn hev h2
  have hb := hB.2 L h1 h2
  have e1 := ends hB hn (k := 1) le_rfl (by omega)
  rw [show n + 1 - 1 = n by omega] at e1
  have hc := pm_mul (hA 1 le_rfl (by omega)) (hA n (by omega) le_rfl)
  rw [abs_le] at hb
  obtain ⟨a, ha⟩ := hn
  rcases hc with h | h <;> rw [h] at e1 ⊢ <;> omega

/-- `F u = ∑_{k = 1}^{u - 1} (-1)^k A k A (u - k)`. -/
def F (A : ℕ → ℤ) (u : ℕ) : ℤ := ∑ j ∈ range (u - 1), (-1) ^ (j + 1) * A (j + 1) * A (u - 1 - j)

lemma neg_one_pow_par {a b : ℕ} (hab : (a + b) % 2 = 0) : ((-1 : ℤ) ^ a) = (-1) ^ b := by
  have h : ((-1 : ℤ) ^ a) * (-1) ^ b = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow (Nat.even_iff.mpr hab)
  have hb : ((-1 : ℤ) ^ b) * (-1) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-1 : ℤ) ^ b * h - (-1 : ℤ) ^ a * hb

/-- For even `u` with `2 ≤ u < n`, `C (n - u + 1) = - A 1 A n F u`, so `F u = -1`. -/
lemma F_even (hB : Bark n A) (hn : Odd n) {u : ℕ} (hu : Even u) (h2 : 2 ≤ u) (hun : u + 1 ≤ n) :
    F A u = -1 := by
  have hA := hB.1
  set L := n - u + 1
  have hev : Even L := by obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hu; exact ⟨a - b + 1, by omega⟩
  have hC := C_even_val hB hn hev (by omega) (by omega)
  have hterm : ∀ i < u - 1, A (i + 1) * A (i + 1 + L) =
      -(A 1 * A n) * ((-1) ^ (i + 1) * A (i + 1) * A (u - 1 - i)) := by
    intro i hi
    have hj := E_alt hB hn (j := u - 1 - i) (by omega) (by omega)
    have hsq := pm_sq (hA (u - 1 - i) (by omega) (by omega))
    rw [show n + 1 - (u - 1 - i) = i + 1 + L by omega,
      neg_one_pow_par (a := u - 1 - i - 1) (b := i) (by obtain ⟨b, hb⟩ := hu; omega)] at hj
    rw [pow_succ]
    linear_combination (A (i + 1) * A (u - 1 - i)) * hj - (A (i + 1) * A (i + 1 + L)) * hsq
  have h1 : C n A L = -(A 1 * A n) * F A u := by
    unfold C F; rw [show n - L = u - 1 by omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => hterm i (by simpa using hi)
  have hsq := pm_sq (pm_mul (hA 1 le_rfl (by omega)) (hA n (by omega) le_rfl))
  rw [hC] at h1
  linear_combination (A 1 * A n) * h1 - (F A u + 1) * hsq

/-- Summation by parts. -/
lemma abel (a ψ : ℕ → ℤ) (N : ℕ) :
    ∑ j ∈ range N, a (j + 1) * (ψ (j + 1) - ψ j) + ∑ j ∈ range N, (a (j + 1) - a j) * ψ j =
      a N * ψ N - a 0 * ψ 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, sum_range_succ]; linear_combination ih

/-- **Schmidt–Willms, Lemma 4.** `n ≤ p + q + 1`. -/
lemma Runs.short (R : Runs n A p q) : n ≤ p + q + 1 := by
  by_contra hcon
  have hA := R.bark.1
  have hp3 := R.p3; have hpq := R.pq; have hqn := R.qn
  have hpo := R.p_odd; have hqo := R.q_odd
  have hv : n ≥ p + q + 3 := by
    obtain ⟨a, ha⟩ := R.odd; obtain ⟨b, hb⟩ := hpo; obtain ⟨c, hc⟩ := hqo; omega
  set v := p + q with hvdef
  have hdq : d A q = -1 := R.qend.resolve_left (by omega)
  have hq1 : A (q + 1) = - A q := flip_of_d hA (by omega) (by omega) hdq
  have hAq := hA q (by omega) (by omega)
  have hA1 := R.a1
  have hA2 : A 2 = 1 := R.first 2 (by omega) (by omega)
  have hAp : A p = 1 := R.first p (by omega) le_rfl
  have hAp1 := R.after
  have hvev : Even v := by obtain ⟨b, hb⟩ := hpo; obtain ⟨c, hc⟩ := hqo; exact ⟨b + c + 1, by omega⟩
  have hF1 := F_even R.bark R.odd hvev (by omega) (by omega)
  have hF2 := F_even R.bark R.odd (u := v + 2) (by obtain ⟨b, hb⟩ := hvev; exact ⟨b + 1, by omega⟩)
    (by omega) (by omega)
  -- expand `F (v + 2)`
  have hF2' : F A (v + 2) = ∑ j ∈ range (v - 1), (-1) ^ (j + 1) * A (j + 1) * A (v + 1 - j) +
      A v - A (v + 1) := by
    unfold F
    rw [show v + 2 - 1 = (v - 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      show v - 1 + 1 + 1 - (v - 1) = 2 by omega, show v - 1 + 1 + 1 - (v - 1 + 1) = 1 by omega,
      show v - 1 + 1 + 1 = v + 1 by omega, show v - 1 + 1 = v by omega, hA1, hA2]
    have e1 : ((-1 : ℤ) ^ v) = 1 := hvev.neg_one_pow
    have e2 : ((-1 : ℤ) ^ (v + 1)) = -1 := by rw [pow_succ, e1]; norm_num
    rw [e1, e2]
    ring
  set ψ : ℕ → ℤ := fun j => (-1) ^ j * (A (v - j) - A (v - j + 1)) with hψ
  have hstep : ∀ j < v - 1, (-1) ^ (j + 1) * A (j + 1) * A (v - 1 - j) -
      (-1) ^ (j + 1) * A (j + 1) * A (v + 1 - j) = A (j + 1) * (ψ (j + 1) - ψ j) := by
    intro j hj
    simp only [hψ]
    rw [show v - (j + 1) = v - 1 - j by omega, show v - 1 - j + 1 = v - j by omega,
      show v - j + 1 = v + 1 - j by omega, pow_succ]
    ring
  have hdiff : F A v - F A (v + 2) = ∑ j ∈ range (v - 1), A (j + 1) * (ψ (j + 1) - ψ j) - A v + A (v + 1) := by
    rw [hF2']; unfold F
    rw [show ∑ j ∈ range (v - 1), A (j + 1) * (ψ (j + 1) - ψ j) =
      ∑ j ∈ range (v - 1), ((-1) ^ (j + 1) * A (j + 1) * A (v - 1 - j) -
        (-1) ^ (j + 1) * A (j + 1) * A (v + 1 - j)) from
      (Finset.sum_congr rfl fun j hj => hstep j (by simpa using hj)).symm, Finset.sum_sub_distrib]
    ring
  have hab := abel A ψ (v - 1)
  have hψN : ψ (v - 1) = 0 := by
    simp only [hψ]; rw [show v - (v - 1) = 1 by omega, show 1 + 1 = 2 by rfl, hA1, hA2]; ring
  have hψp : ψ p = -2 * A q := by
    simp only [hψ]; rw [show v - p = q by omega, hq1, hpo.neg_one_pow]; ring
  have hψq : ψ q = -2 := by
    simp only [hψ]; rw [show v - q = p by omega, hAp, hAp1, hqo.neg_one_pow]; ring
  -- the boundary terms
  have hT : ∀ j < v - 1, (A (j + 1) - A j) * ψ j =
      (if j = 0 then (A 1 - A 0) * ψ 0 else 0) + (if j = p then 4 * A q else 0) +
        (if j = q then 4 * A q else 0) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [show (0 : ℕ) ≠ p by omega, show (0 : ℕ) ≠ q by omega]
    rw [if_neg (by omega)]
    rcases lt_trichotomy j p with hjp | rfl | hjp
    · rw [if_neg (by omega), if_neg (by omega), R.first (j + 1) (by omega) (by omega),
        R.first j hj0 (by omega)]; ring
    · rw [if_pos rfl, if_neg (by omega), hAp1, hAp, hψp]; ring
    rcases lt_trichotomy j q with hjq | rfl | hjq
    · rw [if_neg (by omega), if_neg (by omega)]
      rcases d_pm hA (k := j) hj0 (by omega) with hd | hd
      · rw [same_of_d hA hj0 (by omega) hd]; ring
      · have hpj := R.bdry j hj0 hjq hd
        have hd2 : d A (v - j) = 1 := by
          rcases d_pm hA (k := v - j) (by omega) (by omega) with h | h
          · exact h
          · exfalso
            have h3 := R.bdry (v - j) (by omega) (by omega) h
            apply R.ndvd
            have := Nat.dvd_add h3 hpj
            rw [show v - j + j = p + q by omega] at this
            exact (Nat.dvd_add_right (dvd_refl p)).mp this
        have : ψ j = 0 := by
          simp only [hψ]; rw [same_of_d hA (k := v - j) (by omega) (by omega) hd2]; ring
        rw [this]; ring
    · rw [if_neg (by omega), if_pos rfl, hq1, hψq]; ring
    · rw [if_neg (by omega), if_neg (by omega)]
      have : ψ j = 0 := by
        simp only [hψ]
        rw [R.first (v - j) (by omega) (by omega), R.first (v - j + 1) (by omega) (by omega)]; ring
      rw [this]; ring
  have hsumT : ∑ j ∈ range (v - 1), (A (j + 1) - A j) * ψ j = (A 1 - A 0) * ψ 0 + 8 * A q := by
    rw [Finset.sum_congr rfl fun j hj => hT j (by simpa using hj), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [mem_range, show 0 < v - 1 by omega, show p < v - 1 by omega,
      show q < v - 1 by omega, if_true]
    ring
  have hψ0 : ψ 0 = A v - A (v + 1) := by simp only [hψ]; simp
  rw [hsumT, hψN, hψ0, hA1] at hab
  have hfin : -8 * A q - 2 * A v + 2 * A (v + 1) = 0 := by
    have := hdiff; rw [hF1, hF2] at this; linear_combination -hab - this
  have hAv := hA v (by omega) (by omega)
  have hAv1 := hA (v + 1) (by omega) (by omega)
  rcases hAq with h | h <;> rcases hAv with h' | h' <;> rcases hAv1 with h'' | h'' <;>
    rw [h, h', h''] at hfin <;> norm_num at hfin

/-! ### The cases -/

lemma Runs.cases (R : Runs n A p q) : n = 7 ∨ n = 11 ∨ n = 13 := by
  have hA := R.bark.1
  have hl := R.qlong; have hs := R.short; have hp3 := R.p3; have hpq := R.pq
  have hpo := R.p_odd; have hqo := R.q_odd; have hno := R.odd
  obtain ⟨a, ha⟩ := hpo; obtain ⟨b, hb⟩ := hqo; obtain ⟨c, hc⟩ := hno
  have hcase : q = p + 2 ∨ q = p + 4 := by omega
  rcases hcase with hq | hq
  · have hn : n = 2 * p + 1 ∨ n = 2 * p + 3 := by omega
    have hd1 := R.doubling (k := p - 1) (by omega) (by omega)
    rw [R.before (p - 1) (by omega) (by omega), show 2 * (p - 1) = 2 * p - 2 by omega] at hd1
    have hm := R.mirror (k := 2 * p - 2) (by omega) (by omega)
    rw [← hd1] at hm
    rcases hn with hn | hn
    · rw [show n - (2 * p - 2) = 3 by omega] at hm
      have h3 := R.bdry 3 (by omega) (by omega) hm
      have := Nat.le_of_dvd (by omega) h3
      left; omega
    · rw [show n - (2 * p - 2) = 5 by omega] at hm
      rcases Nat.lt_or_ge 3 p with hp | hp
      · have h5 := R.bdry 5 (by omega) (by omega) hm
        have := Nat.le_of_dvd (by omega) h5
        have hp5 : p = 5 := by
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5 with h | h <;> omega
        right; right; omega
      · exfalso
        have hp' : p = 3 := by omega
        subst hp'
        have hd3 := R.doubling (k := 3) (by omega) (by omega)
        rw [R.dp] at hd3
        have hm6 := R.mirror (k := 6) (by omega) (by omega)
        rw [show n - 6 = 3 by omega, R.dp, ← hd3] at hm6
        norm_num at hm6
  · have hn : n = 2 * p + 5 := by omega
    have hm := R.mirror (k := q - 2) (by omega) (by omega)
    rw [show n - (q - 2) = q - 1 by omega] at hm
    have hd2 : d A (q - 2) = 1 := by
      rcases d_pm hA (k := q - 2) (by omega) (by omega) with h | h
      · exact h
      · exfalso
        have := R.bdry (q - 2) (by omega) (by omega) h
        rw [show q - 2 = p + 2 by omega] at this
        have h2 := (Nat.dvd_add_right (dvd_refl p)).mp this
        have := Nat.le_of_dvd (by omega) h2; omega
    rw [hd2] at hm
    have := R.bdry (q - 1) (by omega) (by omega) hm
    rw [show q - 1 = p + 3 by omega] at this
    have h3 := (Nat.dvd_add_right (dvd_refl p)).mp this
    have := Nat.le_of_dvd (by omega) h3
    right; left; omega

/-! ### Building the runs -/

lemma runs_exist (hB : Bark n A) (hn : Odd n) (h7 : 7 ≤ n) (h1 : A 1 = 1) (h2 : A 2 = 1) :
    ∃ p q, Runs n A p q := by
  classical
  have hA := hB.1
  have hd1 : d A 1 = 1 := by unfold d; rw [h1, h2]; norm_num
  have hdn : d A (n - 1) = -1 := by rw [mirror hB hn (k := 1) le_rfl (by omega), hd1]
  have hex : ∃ k, 1 ≤ k ∧ k + 1 ≤ n ∧ d A k = -1 := ⟨n - 1, by omega, by omega, hdn⟩
  set p := Nat.find hex with hpdef
  obtain ⟨hp1, hpn, hdp⟩ := Nat.find_spec hex
  have hbefore : ∀ k, 1 ≤ k → k < p → d A k = 1 := by
    intro k hk1 hk
    have := Nat.find_min hex hk
    rcases d_pm hA (k := k) hk1 (by omega) with h | h
    · exact h
    · exact absurd ⟨hk1, by omega, h⟩ this
  have hp2 : 2 ≤ p := by
    by_contra h
    have : p = 1 := by omega
    rw [← hpdef, this, hd1] at hdp; norm_num at hdp
  have hexq : ∃ k, p < k ∧ k ≤ n ∧ (k = n ∨ d A k = -1) ∧ ¬ p ∣ k := by
    by_cases hpn' : p ∣ n
    · refine ⟨n - 1, ?_, by omega, Or.inr hdn, ?_⟩
      · by_contra h
        have : p = n - 1 := by omega
        have := (Nat.dvd_sub hpn' (this ▸ dvd_refl p : p ∣ n - 1))
        rw [show n - (n - 1) = 1 by omega] at this
        have := Nat.le_of_dvd one_pos this; omega
      · intro h
        have := Nat.dvd_sub hpn' h
        rw [show n - (n - 1) = 1 by omega] at this
        have := Nat.le_of_dvd one_pos this; omega
    · exact ⟨n, by omega, le_rfl, Or.inl rfl, hpn'⟩
  set q := Nat.find hexq with hqdef
  obtain ⟨hpq, hqn, hqend, hndvd⟩ := Nat.find_spec hexq
  refine ⟨p, q, ⟨hB, hn, h7, h1, hp2, hpn, hdp, hbefore, hpq, hqn, hndvd, hqend, ?_⟩⟩
  intro k hk1 hk hdk
  rcases lt_trichotomy k p with h | rfl | h
  · rw [hbefore k hk1 h] at hdk; norm_num at hdk
  · exact dvd_refl _
  · by_contra hnd
    exact Nat.find_min hexq hk ⟨h, by omega, Or.inr hdk, hnd⟩

/-! ### Normalising `A 1 = A 2 = 1` -/

/-- `A k ↦ A 1 · c^(k+1) · A k` with `c = A 1 A 2` keeps every `|C u|` and makes `A 1 = A 2 = 1`. -/
def norm (A : ℕ → ℤ) (k : ℕ) : ℤ := A 1 * (A 1 * A 2) ^ (k + 1) * A k

lemma norm_C (hA : Sgn n A) (h2 : 2 ≤ n) (u : ℕ) : C n (norm A) u = (A 1 * A 2) ^ u * C n A u := by
  have hc := pm_sq (pm_mul (hA 1 le_rfl (by omega)) (hA 2 (by omega) h2))
  have ha := pm_sq (hA 1 le_rfl (by omega))
  unfold C norm
  rw [Finset.mul_sum]
  set c := A 1 * A 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : c ^ (i + 1 + 1) * c ^ (i + 1 + u + 1) = c ^ u := by
    rw [← pow_add, show i + 1 + 1 + (i + 1 + u + 1) = u + 2 * (i + 2) by ring, pow_add, pow_mul, sq,
      hc, one_pow, mul_one]
  linear_combination (A (i + 1) * A (i + 1 + u) * (A 1 * A 1)) * e +
    (c ^ u * A (i + 1) * A (i + 1 + u)) * ha

lemma norm_bark (hB : Bark n A) (h2 : 2 ≤ n) : Bark n (norm A) := by
  have hA := hB.1
  have hc := pm_mul (hA 1 le_rfl (by omega)) (hA 2 (by omega) h2)
  refine ⟨fun k hk1 hk => ?_, fun u hu1 hu => ?_⟩
  · unfold norm
    exact pm_mul (pm_mul (hA 1 le_rfl (by omega)) (by
      rcases hc with h | h <;> rw [h] <;> simp [neg_one_pow_eq_or])) (hA k hk1 hk)
  · rw [norm_C hA h2, abs_mul, abs_pow]
    have : |A 1 * A 2| = 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
    rw [this, one_pow, one_mul]; exact hB.2 u hu1 hu

lemma norm_one (hA : Sgn n A) (h2 : 2 ≤ n) : norm A 1 = 1 ∧ norm A 2 = 1 := by
  unfold norm
  rcases hA 1 le_rfl (by omega) with h | h <;> rcases hA 2 (by omega) h2 with h' | h' <;>
    rw [h, h'] <;> norm_num

/-- **Turyn and Storer (1961).** A Barker sequence of odd length `n` has `n ∈ {1, 3, 5, 7, 11, 13}`. -/
theorem odd_barker (hB : Bark n A) (hn : Odd n) : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 := by
  rcases Nat.lt_or_ge n 7 with h | h
  · obtain ⟨a, ha⟩ := hn; omega
  obtain ⟨h1, h2⟩ := norm_one hB.1 (by omega)
  obtain ⟨p, q, R⟩ := runs_exist (norm_bark hB (by omega)) hn h h1 h2
  rcases R.cases with h | h | h <;> omega

/-! ### In the library's terms (indices from `0`) -/

/-- Turyn–Storer for `s : ℕ → ℤ` on `0, …, N - 1`. -/
theorem odd_barker_seq {N : ℕ} {s : ℕ → ℤ} (hs : ∀ i < N, s i = 1 ∨ s i = -1) (hN : Odd N)
    (hb : ∀ k, 1 ≤ k → k < N → |∑ i ∈ range (N - k), s i * s (i + k)| ≤ 1) :
    N = 1 ∨ N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 11 ∨ N = 13 := by
  refine odd_barker (A := fun k => s (k - 1)) ⟨fun k hk1 hk => hs _ (by omega), fun u hu1 hu => ?_⟩ hN
  have := hb u hu1 hu
  unfold C
  convert this using 3 with i _
  simp only [Nat.add_sub_cancel, show i + 1 + u - 1 = i + u by omega]

/-- The Barker sequences `[+]`, `[+ + -]`, `[+ + + - +]`, `[+ + + - - + -]`, `[+ + + - - - + - - + -]`
and `[+ + + + + - - + + - + - +]`. -/
def barkerSeq (N : ℕ) (i : ℕ) : ℤ :=
  ((match N with
    | 3 => [1, 1, -1]
    | 5 => [1, 1, 1, -1, 1]
    | 7 => [1, 1, 1, -1, -1, 1, -1]
    | 11 => [1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1]
    | 13 => [1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1]
    | _ => [1]) : List ℤ).getD i 1

lemma barkerSeq_ok (N : ℕ) (hN : N = 1 ∨ N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 11 ∨ N = 13) :
    (∀ i < N, barkerSeq N i = 1 ∨ barkerSeq N i = -1) ∧
      ∀ k, 1 ≤ k → k < N → |∑ i ∈ range (N - k), barkerSeq N i * barkerSeq N (i + k)| ≤ 1 := by
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, fun k hk1 hk => by interval_cases k <;> decide⟩

/-- **Odd Barker lengths.** For odd `N`, a Barker sequence of length `N` exists exactly when
`N ∈ {1, 3, 5, 7, 11, 13}`. -/
theorem odd_barker_iff {N : ℕ} (hN : Odd N) :
    (∃ s : ℕ → ℤ, (∀ i < N, s i = 1 ∨ s i = -1) ∧
      ∀ k, 1 ≤ k → k < N → |∑ i ∈ range (N - k), s i * s (i + k)| ≤ 1) ↔
      N = 1 ∨ N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 11 ∨ N = 13 :=
  ⟨fun ⟨_, hs, hb⟩ => odd_barker_seq hs hN hb, fun h => ⟨barkerSeq N, barkerSeq_ok N h⟩⟩

/-- **Odd Barker sequences are skew-symmetric.** A Barker sequence of length `2c + 1` (on `0, …, 2c`) has
`s (c + j) = (-1)^j s (c - j)` for every `j ≤ c`: `E_alt` gives `s_{c-j} s_{c+j} = s_0 s_{2c} (-1)^{c-j}`,
and `ends` at `k = 1` gives `s_0 s_{2c} = (-1)^c`. -/
theorem barker_skew_seq {c : ℕ} {s : ℕ → ℤ} (hs : ∀ i < 2 * c + 1, s i = 1 ∨ s i = -1)
    (hb : ∀ k, 1 ≤ k → k < 2 * c + 1 → |∑ i ∈ range (2 * c + 1 - k), s i * s (i + k)| ≤ 1) :
    ∀ j ≤ c, s (c + j) = (-1) ^ j * s (c - j) := by
  set A : ℕ → ℤ := fun k => s (k - 1) with hAdef
  have hB : Bark (2 * c + 1) A := ⟨fun k hk1 hk => hs _ (by omega), fun u hu1 hu => by
    have := hb u hu1 hu
    unfold C
    convert this using 3 with i _
    simp only [hAdef, Nat.add_sub_cancel, show i + 1 + u - 1 = i + u by omega]⟩
  have hn : Odd (2 * c + 1) := ⟨c, rfl⟩
  intro j hj
  have hE := E_alt hB hn (j := c + 1 - j) (by omega) (by omega)
  have he := ends hB hn (k := 1) le_rfl (by omega)
  simp only [hAdef] at hE he
  rw [show c + 1 - j - 1 = c - j by omega, show 2 * c + 1 + 1 - (c + 1 - j) - 1 = c + j by omega,
    show 2 * c + 1 - 1 = 2 * c by omega] at hE
  rw [show 1 - 1 = 0 by rfl, show 2 * c + 1 + 1 - 1 - 1 = 2 * c by omega] at he
  have h0 := hs 0 (by omega)
  have h2c := hs (2 * c) (by omega)
  have hends : s 0 * s (2 * c) = (-1) ^ c := by
    have hp : s 0 * s (2 * c) = 1 ∨ s 0 * s (2 * c) = -1 := pm_mul h0 h2c
    rcases Nat.even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [show (-1 : ℤ) ^ c = 1 by rw [hr, ← two_mul, pow_mul]; norm_num]
      rcases hp with hp | hp
      · exact hp
      · rw [hp] at he; push_cast at he; omega
    · rw [show (-1 : ℤ) ^ c = -1 by rw [hr, pow_succ, pow_mul]; norm_num]
      rcases hp with hp | hp
      · rw [hp] at he; push_cast at he; omega
      · exact hp
  have hcj := hs (c - j) (by omega)
  have hsq := pm_sq hcj
  rw [show 1 - 1 = 0 by rfl] at hE
  have hpar : ((-1 : ℤ) ^ c) * (-1) ^ (c - j) = (-1) ^ j := by
    rw [← pow_add]; exact neg_one_pow_par (by omega)
  calc s (c + j) = s (c - j) * (s (c - j) * s (c + j)) := by linear_combination (-s (c + j)) * hsq
    _ = (-1) ^ j * s (c - j) := by rw [hE, hends, ← hpar]; ring

end Labs.OddBarker
