module

public import Mathlib

/-
The Barker array conjecture of Alquaddoomi and Scholtz (1989), after the proof of Davis, Jedwab and
Smith (Proc. Amer. Math. Soc. 135 (2007) 2011-2018): an `s × t` binary array whose two-dimensional
aperiodic autocorrelations `C(u, v)` all have absolute value at most one off the origin, with
`s, t > 1`, has `s = t = 2`.

Route (the paper's, arranged around one lemma used for an array and its transpose):
* parity: `C(u, v) ≡ (s - |u|)(t - |v|) (mod 2)`, so a Barker array has `C(u, v) = 0` at even
  overlaps and `C(u, v) = ±1` at odd ones (`corr_eq_zero_of_even`, `corr_sq_of_odd`);
* the column-periodic correlation `P(u, v) = C(u, v) + C(u, v - t)` (`perCorr_eq`) has a residue mod 4
  independent of `v` (`perCorr_mod_four`, Lemma 1.3 of the paper);
* hence `P(u, ·)` is constant for `u ≠ 0`, and `P(0, ·)` is constant off `v = 0` (`main_constancy`);
* evaluating the rows at a primitive `t`-th root `ζ`, `X_i = ∑_j a_ij ζ^j`, the sequence `X` has
  aperiodic autocorrelation `∑_v P(u, v) ζ^{-v}` (`rowCorr_eq`), zero off the origin, so one `X_I`
  carries all of `C_X(0) = st - c` (`exists_single`);
* `‖X_I‖ ≤ t`, `< t` when `t > 2`, `≤ t - 1` when `t` is odd, compared with the same identity for the
  transpose, leave only `2 × 2`; arrays with two rows and an odd number of columns are excluded
  directly (`not_two_odd`).
-/

@[expose] public section

open Finset Complex

namespace Labs.BarkerArray

/-! ### Definitions -/

/-- The `s × t` array `a` extended by zero to integer indices. -/
def E (s t : ℕ) (a : ℕ → ℕ → ℤ) (i j : ℤ) : ℤ :=
  if 0 ≤ i ∧ i < s ∧ 0 ≤ j ∧ j < t then a i.toNat j.toNat else 0

/-- Two-dimensional aperiodic autocorrelation `C(u, v) = ∑_{i,j} a_{ij} a_{i+u, j+v}`. -/
def corr (s t : ℕ) (a : ℕ → ℕ → ℤ) (u v : ℤ) : ℤ :=
  ∑ i ∈ range s, ∑ j ∈ range t, E s t a i j * E s t a (i + u) (j + v)

/-- `a` is a binary `s × t` array. -/
def IsBinary (s t : ℕ) (a : ℕ → ℕ → ℤ) : Prop :=
  ∀ i < s, ∀ j < t, a i j = 1 ∨ a i j = -1

/-- `a` is an `s × t` Barker array. -/
def IsBarkerArray (s t : ℕ) (a : ℕ → ℕ → ℤ) : Prop :=
  IsBinary s t a ∧ ∀ u v : ℤ, |u| < s → |v| < t → (u, v) ≠ (0, 0) → |corr s t a u v| ≤ 1

/-- The transpose. -/
def tr (a : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun j i => a i j

/-! ### The extended array -/

theorem E_of_not {s t : ℕ} {a : ℕ → ℕ → ℤ} {i j : ℤ} (h : ¬ (0 ≤ i ∧ i < s ∧ 0 ≤ j ∧ j < t)) :
    E s t a i j = 0 := by
  simp [E, h]

theorem E_row_out {s t : ℕ} {a : ℕ → ℕ → ℤ} {i j : ℤ} (h : i < 0 ∨ (s : ℤ) ≤ i) : E s t a i j = 0 :=
  E_of_not (by omega)

theorem E_col_out {s t : ℕ} {a : ℕ → ℕ → ℤ} {i j : ℤ} (h : j < 0 ∨ (t : ℤ) ≤ j) : E s t a i j = 0 :=
  E_of_not (by omega)

theorem E_nat {s t : ℕ} {a : ℕ → ℕ → ℤ} {i j : ℕ} (hi : i < s) (hj : j < t) :
    E s t a i j = a i j := by
  simp [E, hi, hj]

theorem E_sign {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a) {i j : ℤ}
    (h : 0 ≤ i ∧ i < s ∧ 0 ≤ j ∧ j < t) : E s t a i j = 1 ∨ E s t a i j = -1 := by
  simp only [E, h, and_self, ite_true]
  exact ha _ (by omega) _ (by omega)

theorem E_cases {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a) (i j : ℤ) :
    E s t a i j = 0 ∨ E s t a i j = 1 ∨ E s t a i j = -1 := by
  by_cases h : 0 ≤ i ∧ i < s ∧ 0 ≤ j ∧ j < t
  · exact Or.inr (E_sign ha h)
  · exact Or.inl (E_of_not h)

theorem E_tr {s t : ℕ} {a : ℕ → ℕ → ℤ} (i j : ℤ) : E t s (tr a) j i = E s t a i j := by
  unfold E tr
  split_ifs <;> first | rfl | omega

theorem isBinary_tr {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a) : IsBinary t s (tr a) :=
  fun j hj i hi => ha i hi j hj

/-! ### Shifts and symmetry -/

/-- Shifting the summation index of a function of two indices that vanishes unless both lie in
`[0, n)`. -/
theorem sum_shift (n : ℕ) (h : ℤ → ℤ → ℤ)
    (hh : ∀ x y : ℤ, (x < 0 ∨ (n : ℤ) ≤ x ∨ y < 0 ∨ (n : ℤ) ≤ y) → h x y = 0) (u : ℤ) :
    ∑ i ∈ range n, h i (i + u) = ∑ j ∈ range n, h (j - u) j := by
  refine Finset.sum_bij_ne_zero (fun i _ _ => (i + u).toNat) ?_ ?_ ?_ ?_
  · intro i hi hne
    simp only [mem_range] at hi ⊢
    by_contra hc
    exact hne (hh _ _ (by omega))
  · intro i₁ _ h₁ i₂ _ h₂ heq
    have a₁ : 0 ≤ (i₁ : ℤ) + u := by
      by_contra hc; exact h₁ (hh _ _ (by omega))
    have a₂ : 0 ≤ (i₂ : ℤ) + u := by
      by_contra hc; exact h₂ (hh _ _ (by omega))
    have := congrArg (fun n : ℕ => (n : ℤ)) heq
    simp only [Int.toNat_of_nonneg a₁, Int.toNat_of_nonneg a₂] at this
    omega
  · intro j hj hne
    simp only [mem_range] at hj
    have a : 0 ≤ (j : ℤ) - u ∧ (j : ℤ) - u < n := by
      by_contra hc; exact hne (hh _ _ (by omega))
    refine ⟨((j : ℤ) - u).toNat, by simp only [mem_range]; omega, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg a.1]; simpa using hne
    · rw [Int.toNat_of_nonneg a.1]; simp
  · intro i hi hne
    have a : 0 ≤ (i : ℤ) + u := by
      by_contra hc; exact hne (hh _ _ (by omega))
    rw [Int.toNat_of_nonneg a]; simp

/-- `C(-u, -v) = C(u, v)`. -/
theorem corr_neg (s t : ℕ) (a : ℕ → ℕ → ℤ) (u v : ℤ) :
    corr s t a (-u) (-v) = corr s t a u v := by
  unfold corr
  have outer : ∑ i ∈ range s, ∑ j ∈ range t, E s t a i j * E s t a (i + u) (j + v) =
      ∑ i ∈ range s, ∑ j ∈ range t, E s t a (i - u) j * E s t a i (j + v) :=
    sum_shift s (fun x y => ∑ j ∈ range t, E s t a x j * E s t a y (j + v))
      (fun x y hxy => Finset.sum_eq_zero fun j _ => by
        rcases hxy with h | h | h | h
        · rw [E_row_out (i := x) (Or.inl h), zero_mul]
        · rw [E_row_out (i := x) (Or.inr h), zero_mul]
        · rw [E_row_out (i := y) (Or.inl h), mul_zero]
        · rw [E_row_out (i := y) (Or.inr h), mul_zero]) u
  rw [outer]
  refine Finset.sum_congr rfl fun i _ => ?_
  have inner : ∑ j ∈ range t, E s t a ((i : ℤ) - u) j * E s t a i (j + v) =
      ∑ j ∈ range t, E s t a ((i : ℤ) - u) (j - v) * E s t a i j :=
    sum_shift t (fun x y => E s t a ((i : ℤ) - u) x * E s t a i y)
      (fun x y hxy => by
        rcases hxy with h | h | h | h
        · rw [E_col_out (j := x) (Or.inl h), zero_mul]
        · rw [E_col_out (j := x) (Or.inr h), zero_mul]
        · rw [E_col_out (j := y) (Or.inl h), mul_zero]
        · rw [E_col_out (j := y) (Or.inr h), mul_zero]) v
  rw [inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]; ring_nf

/-- `C_{aᵀ}(v, u) = C_a(u, v)`. -/
theorem corr_tr (s t : ℕ) (a : ℕ → ℕ → ℤ) (u v : ℤ) :
    corr t s (tr a) v u = corr s t a u v := by
  unfold corr
  rw [Finset.sum_comm]
  simp only [E_tr]

theorem isBarkerArray_tr {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) :
    IsBarkerArray t s (tr a) := by
  refine ⟨isBinary_tr ha.1, fun v u hv hu hne => ?_⟩
  rw [corr_tr]
  exact ha.2 u v hu hv (by intro h; apply hne; simp_all)

/-- Outside the window every correlation vanishes. -/
theorem corr_col_far {s t : ℕ} {a : ℕ → ℕ → ℤ} {u v : ℤ} (hv : (t : ℤ) ≤ |v|) :
    corr s t a u v = 0 := by
  unfold corr
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  simp only [mem_range] at hj
  rw [E_col_out (i := (i : ℤ) + u) (j := (j : ℤ) + v)
    (by rcases abs_cases v with ⟨h, _⟩ | ⟨h, _⟩ <;> omega), mul_zero]

/-! ### Parity -/

/-- `1` if `i + u ∈ [0, n)`. -/
def ind (n : ℕ) (u : ℤ) (i : ℤ) : ℤ := if 0 ≤ i + u ∧ i + u < n then 1 else 0

/-- The number of `i ∈ [0, n)` with `i + u ∈ [0, n)`. -/
def ov (n : ℕ) (u : ℤ) : ℤ := ∑ i ∈ range n, ind n u i

theorem ov_eq (n : ℕ) (u : ℤ) (hu : |u| ≤ n) : ov n u = n - |u| := by
  unfold ov ind
  rw [Finset.sum_boole]
  rcases abs_cases u with ⟨h, h0⟩ | ⟨h, h0⟩
  · rw [h]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, u = m := ⟨u.toNat, (Int.toNat_of_nonneg h0).symm⟩
    have : (range n).filter (fun i : ℕ => 0 ≤ (i : ℤ) + m ∧ (i : ℤ) + m < n) = range (n - m) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]; omega
  · rw [h]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, u = -m := ⟨(-u).toNat, by omega⟩
    subst hm
    have : (range n).filter (fun i : ℕ => 0 ≤ (i : ℤ) + -(m : ℤ) ∧ (i : ℤ) + -(m : ℤ) < n) =
        Ico m n := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]; omega

/-- `C(u, v) ≡ (s - |u|)(t - |v|) (mod 2)` inside the window. -/
theorem corr_parity {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a) {u v : ℤ} (hu : |u| ≤ s)
    (hv : |v| ≤ t) : (2 : ℤ) ∣ corr s t a u v - (s - |u|) * (t - |v|) := by
  rw [← ov_eq s u hu, ← ov_eq t v hv, ov, ov, Finset.sum_mul_sum, corr, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j hj => ?_
  simp only [mem_range] at hi hj
  have h1 := E_sign ha (i := i) (j := j) (by omega)
  unfold ind
  by_cases hr : 0 ≤ (i : ℤ) + u ∧ (i : ℤ) + u < s
  · by_cases hc : 0 ≤ (j : ℤ) + v ∧ (j : ℤ) + v < t
    · have h2 := E_sign ha (i := i + u) (j := j + v) (by omega)
      simp only [hr, hc, and_self, ite_true]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
    · rw [E_col_out (i := (i : ℤ) + u) (j := (j : ℤ) + v) (by omega)]; simp [hc]
  · rw [E_row_out (i := (i : ℤ) + u) (j := (j : ℤ) + v) (by omega)]; simp [hr]

theorem corr_eq_zero_of_even {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) {u v : ℤ}
    (hu : |u| < s) (hv : |v| < t) (hne : (u, v) ≠ (0, 0)) (he : Even ((s - |u|) * (t - |v|))) :
    corr s t a u v = 0 := by
  have hb := ha.2 u v hu hv hne
  have hp := corr_parity ha.1 hu.le hv.le
  obtain ⟨k, hk⟩ := he
  rw [abs_le] at hb
  omega

theorem corr_sq_of_odd {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) {u v : ℤ}
    (hu : |u| < s) (hv : |v| < t) (hne : (u, v) ≠ (0, 0)) (ho : Odd ((s - |u|) * (t - |v|))) :
    corr s t a u v = 1 ∨ corr s t a u v = -1 := by
  have hb := ha.2 u v hu hv hne
  have hp := corr_parity ha.1 hu.le hv.le
  obtain ⟨k, hk⟩ := ho
  rw [abs_le] at hb
  omega

/-! ### The column-periodic correlation -/

/-- `P(u, v) = ∑_{i,j} a_{ij} a_{i+u, (j+v) mod t}`. -/
def perCorr (s t : ℕ) (a : ℕ → ℕ → ℤ) (u : ℤ) (v : ℕ) : ℤ :=
  ∑ i ∈ range s, ∑ j ∈ range t, E s t a i j * E s t a (i + u) (((j + v) % t : ℕ) : ℤ)

theorem perCorr_eq (s t : ℕ) (a : ℕ → ℕ → ℤ) (u : ℤ) {v : ℕ} (hv : v < t) :
    perCorr s t a u v = corr s t a u v + corr s t a u ((v : ℤ) - t) := by
  unfold perCorr corr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  rw [← mul_add]
  congr 1
  by_cases hlt : j + v < t
  · rw [Nat.mod_eq_of_lt hlt, E_col_out (j := (j : ℤ) + ((v : ℤ) - t)) (by omega)]
    push_cast; ring_nf
  · have hm : (j + v) % t = j + v - t := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, E_col_out (j := (j : ℤ) + v) (by omega)]
    push_cast [show t ≤ j + v by omega]; ring_nf

theorem perCorr_zero (s t : ℕ) (a : ℕ → ℕ → ℤ) (u : ℤ) (ht : 0 < t) :
    perCorr s t a u 0 = corr s t a u 0 := by
  rw [perCorr_eq s t a u ht]
  simp only [Nat.cast_zero]
  rw [corr_col_far (v := (0 : ℤ) - t) (by simp), add_zero]

/-- A rotation of `range t`. -/
theorem prod_range_rotate {M : Type*} [CommMonoid M] (g : ℕ → M) {t v : ℕ} (hv : v < t) :
    ∏ j ∈ range t, g ((j + v) % t) = ∏ j ∈ range t, g j := by
  refine Finset.prod_nbij' (fun j => (j + v) % t) (fun j => (j + (t - v)) % t) ?_ ?_ ?_ ?_ ?_
  · intro j _; simpa using Nat.mod_lt (j + v) (by omega : 0 < t)
  · intro j _; simpa using Nat.mod_lt (j + (t - v)) (by omega : 0 < t)
  · intro j hj
    have hj' : j < t := by simpa using hj
    show ((j + v) % t + (t - v)) % t = j
    rw [Nat.mod_add_mod, show j + v + (t - v) = j + t by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj']
  · intro j hj
    have hj' : j < t := by simpa using hj
    show ((j + (t - v)) % t + v) % t = j
    rw [Nat.mod_add_mod, show j + (t - v) + v = j + t by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj']
  · intro j _; rfl

theorem sum_range_rotate {M : Type*} [AddCommMonoid M] (g : ℕ → M) {t v : ℕ} (hv : v < t) :
    ∑ j ∈ range t, g ((j + v) % t) = ∑ j ∈ range t, g j :=
  prod_range_rotate (M := Multiplicative M) g hv

/-- A sum of `±1` values is determined mod 4 by the number of terms and their product. -/
theorem sum_sign_mod_four {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℤ)
    (hf : ∀ x ∈ S, f x = 1 ∨ f x = -1) :
    (4 : ℤ) ∣ ∑ x ∈ S, f x - S.card + 1 - ∏ x ∈ S, f x ∧
      (∏ x ∈ S, f x = 1 ∨ ∏ x ∈ S, f x = -1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    obtain ⟨h4, hp⟩ := ih fun y hy => hf y (mem_insert_of_mem hy)
    rw [sum_insert hx, prod_insert hx, card_insert_of_notMem hx]
    push_cast
    rcases hf x (mem_insert_self x S) with h | h <;> rcases hp with hp | hp <;>
      rw [h, hp] <;> rw [hp] at h4 <;> exact ⟨by omega, by norm_num⟩

/-- Lemma 1.3 of the paper: `P(u, v) ≡ P(u, v') (mod 4)`. -/
theorem perCorr_mod_four {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBinary s t a) (u : ℤ) {v v' : ℕ}
    (hv : v < t) (hv' : v' < t) : perCorr s t a u v % 4 = perCorr s t a u v' % 4 := by
  set R := (range s).filter (fun i : ℕ => 0 ≤ (i : ℤ) + u ∧ (i : ℤ) + u < s) with hR
  have key : ∀ w < t, perCorr s t a u w =
      ∑ x ∈ R ×ˢ range t, E s t a x.1 x.2 * E s t a (x.1 + u) (((x.2 + w) % t : ℕ) : ℤ) := by
    intro w hw
    rw [Finset.sum_product, perCorr, hR, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact Finset.sum_eq_zero fun j _ => by
        rw [E_row_out (i := (i : ℤ) + u) (by omega), mul_zero]
  have sgn : ∀ w < t, ∀ x ∈ R ×ˢ range t,
      E s t a x.1 x.2 * E s t a (x.1 + u) (((x.2 + w) % t : ℕ) : ℤ) = 1 ∨
      E s t a x.1 x.2 * E s t a (x.1 + u) (((x.2 + w) % t : ℕ) : ℤ) = -1 := by
    intro w hw x hx
    simp only [hR, mem_product, mem_filter, mem_range] at hx
    have h1 := E_sign ha (i := x.1) (j := x.2) (by omega)
    have h2 := E_sign ha (i := x.1 + u) (j := (((x.2 + w) % t : ℕ) : ℤ))
      (by have := Nat.mod_lt (x.2 + w) (by omega : 0 < t); omega)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have prod_eq : ∀ w < t, ∏ x ∈ R ×ˢ range t,
      E s t a x.1 x.2 * E s t a (x.1 + u) (((x.2 + w) % t : ℕ) : ℤ) =
      ∏ x ∈ R ×ˢ range t, E s t a x.1 x.2 * E s t a (x.1 + u) x.2 := by
    intro w hw
    rw [Finset.prod_product, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact prod_range_rotate (fun j => E s t a (i + u) (j : ℤ)) hw
  obtain ⟨h1, -⟩ := sum_sign_mod_four _ _ (sgn v hv)
  obtain ⟨h2, -⟩ := sum_sign_mod_four _ _ (sgn v' hv')
  rw [prod_eq v hv] at h1
  rw [prod_eq v' hv'] at h2
  rw [key v hv, key v' hv']
  omega

/-! ### Constancy of the column-periodic correlation -/

theorem abs_natCast_sub {v t : ℕ} (hv : v < t) : |(v : ℤ) - t| = t - v := by
  rw [abs_of_neg (by omega)]; ring

theorem corr_eq_zero_of_mod {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) {u v : ℤ}
    (hu : |u| < s) (hv : |v| < t) (hne : (u, v) ≠ (0, 0))
    (h : (s - |u|) % 2 = 0 ∨ (t - |v|) % 2 = 0) : corr s t a u v = 0 :=
  corr_eq_zero_of_even ha hu hv hne (by
    rw [Int.even_mul]
    rcases h with h | h
    · exact Or.inl ⟨(s - |u|) / 2, by omega⟩
    · exact Or.inr ⟨(t - |v|) / 2, by omega⟩)

/-- The wrapped half of `P(u, v)` is bounded by one. -/
theorem abs_corr_wrap_le {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) {u : ℤ}
    (hu : |u| < s) {v : ℕ} (hv : v < t) : |corr s t a u ((v : ℤ) - t)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · rw [corr_col_far (by rw [abs_natCast_sub hv]; omega)]; simp
  · exact ha.2 u _ hu (by rw [abs_natCast_sub hv]; omega)
      (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem perCorr_abs_le {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) {u : ℤ}
    (hu : |u| < s) {v : ℕ} (hv : v < t) (hne : (u, (v : ℤ)) ≠ (0, 0)) :
    |perCorr s t a u v| ≤ 2 := by
  rw [perCorr_eq s t a u hv]
  have h1 := ha.2 u v hu (by rw [abs_of_nonneg (by omega)]; omega) hne
  have h2 := abs_corr_wrap_le ha hu hv
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- For `u ≠ 0`, `P(u, ·)` is constant. -/
theorem perCorr_const {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) {u : ℤ}
    (hu : |u| < s) (hu0 : u ≠ 0) {v : ℕ} (hv : v < t) : perCorr s t a u v = perCorr s t a u 0 := by
  have h4 := perCorr_mod_four ha.1 u hv (show 0 < t by omega)
  have h0 : |perCorr s t a u 0| ≤ 1 := by
    rw [perCorr_zero s t a u (by omega)]
    exact ha.2 u 0 hu (by simp; omega) (by simp [hu0])
  have h2 := perCorr_abs_le ha hu hv (by simp [hu0])
  rw [abs_le] at h0 h2
  omega

/-- For `1 ≤ v < t`, `P(0, v) = P(0, 1)`. -/
theorem perCorr_zero_row {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) (hs : 0 < s)
    {v : ℕ} (hv1 : 1 ≤ v) (hv : v < t) : perCorr s t a 0 v = perCorr s t a 0 1 := by
  have ht : 1 < t := by omega
  have h0 : |(0 : ℤ)| < s := by simp; omega
  have h4 := perCorr_mod_four ha.1 0 hv ht
  have b1 := perCorr_abs_le ha h0 ht (by simp)
  have bv := perCorr_abs_le ha h0 hv (by simp; omega)
  have small : |perCorr s t a 0 1| ≤ 1 ∨ t = 2 := by
    by_cases htp : t % 2 = 1
    · left
      rw [perCorr_eq s t a 0 ht,
        corr_eq_zero_of_mod ha h0 (by simp; omega) (by simp) (Or.inr (by simp; omega)), zero_add]
      exact abs_corr_wrap_le ha h0 ht
    · by_cases ht2 : t = 2
      · exact Or.inr ht2
      left
      have h2t : 2 < t := by omega
      have hp2 : perCorr s t a 0 2 = 0 := by
        rw [perCorr_eq s t a 0 h2t,
          corr_eq_zero_of_mod ha h0 (by simp; omega) (by simp) (Or.inr (by simp; omega)),
          corr_eq_zero_of_mod ha h0 (by rw [abs_of_neg (by omega)]; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (Or.inr (by rw [abs_of_neg (by omega)]; omega))]
        simp
      have h42 := perCorr_mod_four ha.1 0 ht h2t
      rw [hp2] at h42
      rw [abs_le] at b1 ⊢
      omega
  rcases small with h | h
  · rw [abs_le] at h bv; omega
  · obtain rfl : v = 1 := by omega
    rfl

theorem corr_zero_zero {s t : ℕ} {a : ℕ → ℕ → ℤ} (hb : IsBinary s t a) :
    corr s t a 0 0 = s * t := by
  unfold corr
  simp only [add_zero]
  have : ∀ i ∈ range s, ∑ j ∈ range t, E s t a (i : ℤ) (j : ℤ) * E s t a (i : ℤ) (j : ℤ) = t := by
    intro i hi
    have : ∀ j ∈ range t, E s t a (i : ℤ) (j : ℤ) * E s t a (i : ℤ) (j : ℤ) = 1 := fun j hj => by
      simp only [mem_range] at hi hj
      rcases E_sign hb (i := i) (j := j) (by omega) with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl this]; simp
  rw [Finset.sum_congr rfl this]; simp

/-- `P(0, 1) = 0` when the number of rows is even. -/
theorem perCorr_zero_one_of_even {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a)
    (hs : 0 < s) (ht : 1 < t) (he : s % 2 = 0) : perCorr s t a 0 1 = 0 := by
  have h0 : |(0 : ℤ)| < s := by simp; omega
  rw [perCorr_eq s t a 0 ht,
    corr_eq_zero_of_mod ha h0 (by simp; omega) (by simp) (Or.inl (by simp; omega)),
    corr_eq_zero_of_mod ha h0 (by rw [abs_of_neg (by omega)]; omega)
      (by intro h; simp only [Prod.mk.injEq] at h; omega) (Or.inl (by simp; omega))]
  simp

/-- `P(0, 1) ≤ 1` when the number of columns is odd. -/
theorem perCorr_zero_one_le_of_odd {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a)
    (hs : 0 < s) (ht : 1 < t) (ho : t % 2 = 1) : perCorr s t a 0 1 ≤ 1 := by
  have h0 : |(0 : ℤ)| < s := by simp; omega
  rw [perCorr_eq s t a 0 ht,
    corr_eq_zero_of_mod ha h0 (by simp; omega) (by simp) (Or.inr (by simp; omega)), zero_add]
  exact (abs_le.1 (abs_corr_wrap_le ha h0 ht)).2

/-! ### Rows evaluated at a root of unity (Lemma 2.1 of the paper) -/

/-- `X_i = ∑_j a_{ij} ζ^j`. -/
noncomputable def row (s t : ℕ) (a : ℕ → ℕ → ℤ) (ζ : ℂ) (i : ℤ) : ℂ :=
  ∑ j ∈ range t, (E s t a i j : ℂ) * ζ ^ j

/-- `C_X(u) = ∑_i X_i conj X_{i+u}`. -/
noncomputable def rowCorr (s t : ℕ) (a : ℕ → ℕ → ℤ) (ζ : ℂ) (u : ℕ) : ℂ :=
  ∑ i ∈ range s, row s t a ζ i * starRingEnd ℂ (row s t a ζ ((i + u : ℕ) : ℤ))

theorem row_of_le {s t : ℕ} {a : ℕ → ℕ → ℤ} {ζ : ℂ} {i : ℕ} (hi : s ≤ i) :
    row s t a ζ i = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [E_row_out (by omega)]; simp

theorem pow_mod_eq {M : Type*} [Monoid M] {x : M} {t : ℕ} (h : x ^ t = 1) (n : ℕ) :
    x ^ (n % t) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n t]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem rowCorr_eq {s t : ℕ} (a : ℕ → ℕ → ℤ) {ζ : ℂ} (hζ : ζ ^ t = 1) (hn : ‖ζ‖ = 1) (u : ℕ) :
    rowCorr s t a ζ u = ∑ v ∈ range t, (perCorr s t a u v : ℂ) * (starRingEnd ℂ ζ) ^ v := by
  set ω := starRingEnd ℂ ζ with hω
  have hζω : ζ * ω = 1 := by
    rw [hω, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hωt : ω ^ t = 1 := by rw [hω, ← map_pow, hζ, map_one]
  have key : ∀ j v : ℕ, ζ ^ j * ω ^ ((j + v) % t) = ω ^ v := by
    intro j v
    rw [pow_mod_eq hωt, pow_add, ← mul_assoc, ← mul_pow, hζω, one_pow, one_mul]
  unfold rowCorr
  simp only [perCorr, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  unfold row
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← sum_range_rotate _ (mem_range.1 hj)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [map_mul, map_pow, map_intCast, Nat.cast_add]
  rw [Nat.add_comm v j]
  linear_combination ((E s t a (i : ℤ) (j : ℤ) : ℂ) *
    (E s t a ((i : ℤ) + u) (((j + v) % t : ℕ) : ℤ) : ℂ)) * key j v

theorem conj_primitive {ζ : ℂ} {t : ℕ} (hζ : IsPrimitiveRoot ζ t) :
    IsPrimitiveRoot (starRingEnd ℂ ζ) t :=
  hζ.map_of_injective (starRingEnd ℂ).injective

/-- `C_X(u) = 0` for `u ≥ 1`. -/
theorem rowCorr_eq_zero {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ t) (ht : 1 < t) {u : ℕ} (hu : 1 ≤ u) : rowCorr s t a ζ u = 0 := by
  by_cases hus : u < s
  · rw [rowCorr_eq a hζ.pow_eq_one (hζ.norm'_eq_one (by omega))]
    have hc : ∀ v ∈ range t, (perCorr s t a u v : ℂ) * (starRingEnd ℂ ζ) ^ v =
        (perCorr s t a u 0 : ℂ) * (starRingEnd ℂ ζ) ^ v := fun v hv => by
      rw [perCorr_const ha (by rw [abs_of_nonneg (by omega)]; omega) (by omega) (mem_range.1 hv)]
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, (conj_primitive hζ).geom_sum_eq_zero ht,
      mul_zero]
  · unfold rowCorr
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [row_of_le (i := i + u) (by omega), map_zero, mul_zero]

/-- `C_X(0) = st - P(0, 1)`. -/
theorem rowCorr_zero {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) (hs : 0 < s) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ t) (ht : 1 < t) :
    rowCorr s t a ζ 0 = s * t - perCorr s t a 0 1 := by
  rw [rowCorr_eq a hζ.pow_eq_one (hζ.norm'_eq_one (by omega))]
  have hg := (conj_primitive hζ).geom_sum_eq_zero ht
  set ω := starRingEnd ℂ ζ
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [Finset.sum_range_succ'] at hg ⊢
  have hc : ∀ v ∈ range m, (perCorr s (m + 1) a ((0 : ℕ) : ℤ) (v + 1) : ℂ) * ω ^ (v + 1) =
      (perCorr s (m + 1) a 0 1 : ℂ) * ω ^ (v + 1) := fun v hv => by
    rw [Nat.cast_zero, perCorr_zero_row ha hs (by omega) (by simp at hv; omega)]
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, Nat.cast_zero, perCorr_zero s (m + 1) a 0 (by omega),
    corr_zero_zero ha.1]
  have hsum : ∑ v ∈ range m, ω ^ (v + 1) = -1 := by
    rw [pow_zero] at hg; linear_combination hg
  rw [hsum]; push_cast; ring

/-! ### One row carries everything (Lemma 2.2 of the paper) -/

/-- A complex sequence supported on `[0, s)` whose aperiodic autocorrelations vanish off the origin
has at most one nonzero term. -/
theorem exists_single (s : ℕ) (Y : ℕ → ℂ) (hY : ∀ i, s ≤ i → Y i = 0)
    (h : ∀ u, 1 ≤ u → ∑ i ∈ range s, Y i * starRingEnd ℂ (Y (i + u)) = 0) :
    ∃ I, ∀ i, i ≠ I → Y i = 0 := by
  by_cases hz : ∀ i, Y i = 0
  · exact ⟨0, fun i _ => hz i⟩
  push Not at hz
  obtain ⟨i₀, hi₀⟩ := hz
  set S := (range s).filter (fun i => Y i ≠ 0) with hS
  have memS : ∀ i, Y i ≠ 0 → i ∈ S := fun i hi => by
    simp only [hS, mem_filter, mem_range]
    exact ⟨by by_contra hc; exact hi (hY i (by omega)), hi⟩
  have hne : S.Nonempty := ⟨i₀, memS i₀ hi₀⟩
  have hYS : ∀ i ∈ S, Y i ≠ 0 := fun i hi => (mem_filter.1 hi).2
  have hIJ : S.min' hne = S.max' hne := by
    by_contra hc
    have hlt : S.min' hne < S.max' hne := lt_of_le_of_ne (S.min'_le_max' hne) hc
    have hu := h (S.max' hne - S.min' hne) (by omega)
    rw [Finset.sum_eq_single (S.min' hne)] at hu
    · rw [show S.min' hne + (S.max' hne - S.min' hne) = S.max' hne by omega] at hu
      exact mul_ne_zero (hYS _ (S.min'_mem hne))
        ((map_ne_zero _).2 (hYS _ (S.max'_mem hne))) hu
    · intro i _ hi
      by_cases hyi : Y i = 0
      · rw [hyi, zero_mul]
      · have h1 : S.min' hne < i := lt_of_le_of_ne (S.min'_le i (memS i hyi)) (Ne.symm hi)
        have h2 : Y (i + (S.max' hne - S.min' hne)) = 0 := by
          by_contra hc'
          have := S.le_max' _ (memS _ hc')
          omega
        rw [h2, map_zero, mul_zero]
    · intro hI
      exact absurd (mem_filter.1 (S.min'_mem hne)).1 hI
  refine ⟨S.min' hne, fun i hi => ?_⟩
  by_contra hc
  have h1 := S.min'_le i (memS i hc)
  have h2 := S.le_max' i (memS i hc)
  omega

/-- Some row satisfies `‖X_I‖² = st - P(0, 1)`. -/
theorem exists_row {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) (hs : 0 < s) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ t) (ht : 1 < t) :
    ∃ I : ℕ, ‖row s t a ζ I‖ ^ 2 = (s * t : ℝ) - perCorr s t a 0 1 := by
  obtain ⟨I, hI⟩ := exists_single s (fun n => row s t a ζ n) (fun i hi => row_of_le hi)
    (fun u hu => rowCorr_eq_zero ha hζ ht hu)
  refine ⟨I, ?_⟩
  have h0 := rowCorr_zero ha hs hζ ht
  unfold rowCorr at h0
  simp only [Nat.add_zero] at h0
  rw [Finset.sum_eq_single I (fun i _ hi => by rw [hI i hi, zero_mul])
    (fun hI' => by rw [row_of_le (by simpa using hI'), zero_mul])] at h0
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h0
  exact_mod_cast h0

/-! ### Bounds on a row -/

theorem norm_pair_lt {ζ : ℂ} (hn : ‖ζ‖ = 1) (h1 : ζ ≠ 1) (h2 : ζ ≠ -1) {b0 b1 : ℤ}
    (hb0 : b0 = 1 ∨ b0 = -1) (hb1 : b1 = 1 ∨ b1 = -1) : ‖(b0 : ℂ) + b1 * ζ‖ < 2 := by
  have hns : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq ζ
    rw [hn, Complex.normSq_apply] at this; nlinarith
  have hre : ζ.re ^ 2 < 1 := by
    by_contra hc
    push Not at hc
    have him : ζ.im = 0 := by nlinarith [sq_nonneg ζ.im]
    have : (ζ.re - 1) * (ζ.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact h1 (Complex.ext (by simp; linarith) (by simp [him]))
    · exact h2 (Complex.ext (by simp; linarith) (by simp [him]))
  have hr := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hre)
  have hsq : ‖(b0 : ℂ) + b1 * ζ‖ ^ 2 < 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> push_cast <;> nlinarith
  nlinarith [norm_nonneg ((b0 : ℂ) + b1 * ζ)]

/-- For a sign sequence `b` of length `t > 1` and a primitive `t`-th root `ζ`:
`‖∑ b_j ζ^j‖ ≤ t`; `≤ t - 1` when `t` is odd (Dmitriev's argument); `< t` when `t ≥ 3`. -/
theorem norm_sign_sum_le {ζ : ℂ} {t : ℕ} (hζ : IsPrimitiveRoot ζ t) (ht : 1 < t) (b : ℕ → ℤ)
    (hb : ∀ j < t, b j = 1 ∨ b j = -1) :
    ‖∑ j ∈ range t, (b j : ℂ) * ζ ^ j‖ ≤ t ∧
      (t % 2 = 1 → ‖∑ j ∈ range t, (b j : ℂ) * ζ ^ j‖ ≤ t - 1) ∧
      (3 ≤ t → ‖∑ j ∈ range t, (b j : ℂ) * ζ ^ j‖ < t) := by
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hS : ∑ j ∈ range t, ζ ^ j = 0 := hζ.geom_sum_eq_zero ht
  have term : ∀ (c : ℤ) (j : ℕ), ‖(c : ℂ) * ζ ^ j‖ = |(c : ℝ)| := by
    intro c j
    rw [norm_mul, norm_pow, hn, one_pow, mul_one, Complex.norm_intCast]
  set X := ∑ j ∈ range t, (b j : ℂ) * ζ ^ j with hX
  set R := ∑ j ∈ range t, b j with hR
  have up : ‖X‖ ≤ R + t := by
    have e : X = ∑ j ∈ range t, ((b j + 1 : ℤ) : ℂ) * ζ ^ j := by
      simp only [hX, Int.cast_add, Int.cast_one, add_mul, one_mul, Finset.sum_add_distrib, hS,
        add_zero]
    have : ∑ j ∈ range t, ((b j + 1 : ℤ) : ℝ) = R + t := by
      push_cast; rw [Finset.sum_add_distrib]; simp [hR]
    rw [e, ← this]
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [term]
    rcases hb j (mem_range.1 hj) with h | h <;> rw [h] <;> norm_num
  have dn : ‖X‖ ≤ t - R := by
    have e : X = -∑ j ∈ range t, ((1 - b j : ℤ) : ℂ) * ζ ^ j := by
      simp only [hX, Int.cast_sub, Int.cast_one, sub_mul, one_mul, Finset.sum_sub_distrib, hS,
        zero_sub, neg_neg]
    have : ∑ j ∈ range t, ((1 - b j : ℤ) : ℝ) = t - R := by
      push_cast; rw [Finset.sum_sub_distrib]; simp [hR]
    rw [e, norm_neg, ← this]
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [term]
    rcases hb j (mem_range.1 hj) with h | h <;> rw [h] <;> norm_num
  refine ⟨by linarith, fun ho => ?_, fun h3 => ?_⟩
  · have par : (2 : ℤ) ∣ R - t := by
      have : R - t = ∑ j ∈ range t, (b j - 1) := by
        rw [Finset.sum_sub_distrib]; simp [hR]
      rw [this]
      exact Finset.dvd_sum fun j hj => by
        rcases hb j (mem_range.1 hj) with h | h <;> rw [h] <;> norm_num
    rcases (show 1 ≤ R ∨ R ≤ -1 by omega) with h | h
    · have : (1 : ℝ) ≤ R := by exact_mod_cast h
      linarith
    · have : (R : ℝ) ≤ -1 := by exact_mod_cast h
      linarith
  · have h1 : ζ ≠ 1 := hζ.ne_one (by omega)
    have h2 : ζ ≠ -1 := fun h => by
      have := Nat.le_of_dvd (by norm_num) (hζ.dvd_of_pow_eq_one 2 (by rw [h]; norm_num))
      omega
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    have e : X = ∑ j ∈ range m, (b (j + 2) : ℂ) * ζ ^ (j + 2) + ((b 0 : ℂ) + (b 1 : ℂ) * ζ) := by
      rw [hX, Finset.sum_range_succ', Finset.sum_range_succ']; simp; ring
    have hm : ‖∑ j ∈ range m, (b (j + 2) : ℂ) * ζ ^ (j + 2)‖ ≤ m := by
      refine (norm_sum_le_of_le (range m) (n := fun _ => (1 : ℝ)) fun j hj => ?_).trans
        (by simp)
      rw [term]
      rcases hb (j + 2) (by simp at hj; omega) with h | h <;> rw [h] <;> norm_num
    have hp := norm_pair_lt hn h1 h2 (hb 0 (by omega)) (hb 1 (by omega))
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
      _ < (m : ℝ) + 2 := by linarith
      _ = ((m + 2 : ℕ) : ℝ) := by push_cast; ring

/-- What a Barker array's rows give: a number `x ≥ 0` with `x² = st - P(0, 1)` and the bounds of
`norm_sign_sum_le`. -/
theorem row_facts {s t : ℕ} {a : ℕ → ℕ → ℤ} (ha : IsBarkerArray s t a) (hs : 0 < s)
    (ht : 1 < t) : ∃ x : ℝ, 0 ≤ x ∧ x ^ 2 = s * t - perCorr s t a 0 1 ∧ x ≤ t ∧
      (t % 2 = 1 → x ≤ t - 1) ∧ (3 ≤ t → x < t) := by
  have hζ := Complex.isPrimitiveRoot_exp t (by omega)
  obtain ⟨I, hI⟩ := exists_row ha hs hζ ht
  refine ⟨_, norm_nonneg _, hI, ?_⟩
  by_cases hIs : I < s
  · have e : row s t a (Complex.exp (2 * Real.pi * Complex.I / t)) I =
        ∑ j ∈ range t, (a I j : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / t)) ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [E_nat hIs (mem_range.1 hj)]
    rw [e]
    exact norm_sign_sum_le hζ ht (a I) (fun j hj => ha.1 I hIs j hj)
  · rw [row_of_le (by omega), norm_zero]
    have : (1 : ℝ) < t := by exact_mod_cast ht
    exact ⟨by positivity, fun _ => by linarith, fun _ => by linarith⟩

/-! ### The theorem -/

/-- **The Barker array conjecture** (Alquaddoomi–Scholtz 1989; proved by Davis, Jedwab and Smith,
2007): an `s × t` Barker array with `s, t > 1` is `2 × 2`. -/
theorem barker_array {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 1 < s) (ht : 1 < t)
    (ha : IsBarkerArray s t a) : s = 2 ∧ t = 2 := by
  have hb := isBarkerArray_tr ha
  obtain ⟨x, hx0, hx, hxt, hxo, hx3⟩ := row_facts ha (by omega) ht
  obtain ⟨y, hy0, hy, hys, hyo, hy3⟩ := row_facts hb (by omega) hs
  set c₀ := perCorr s t a 0 1
  set c₁ := perCorr t s (tr a) 0 1
  have g0 : c₀ ≤ 2 := (abs_le.1 (perCorr_abs_le ha (by simp; omega) ht (by simp))).2
  have g1 : c₁ ≤ 2 := (abs_le.1 (perCorr_abs_le hb (by simp; omega) hs (by simp))).2
  have e0 : s % 2 = 0 → c₀ = 0 := perCorr_zero_one_of_even ha (by omega) ht
  have e1 : t % 2 = 0 → c₁ = 0 := perCorr_zero_one_of_even hb (by omega) hs
  have o0 : t % 2 = 1 → c₀ ≤ 1 := perCorr_zero_one_le_of_odd ha (by omega) ht
  have o1 : s % 2 = 1 → c₁ ≤ 1 := perCorr_zero_one_le_of_odd hb (by omega) hs
  have A : (s : ℤ) * t - c₀ ≤ (t : ℤ) ^ 2 := by
    have : (s : ℝ) * t - c₀ ≤ (t : ℝ) ^ 2 := by rw [← hx]; nlinarith
    exact_mod_cast this
  have Ao : t % 2 = 1 → (s : ℤ) * t - c₀ ≤ ((t : ℤ) - 1) ^ 2 := fun h => by
    have := hxo h
    have : (s : ℝ) * t - c₀ ≤ ((t : ℝ) - 1) ^ 2 := by rw [← hx]; nlinarith
    exact_mod_cast this
  have A3 : 3 ≤ t → (s : ℤ) * t - c₀ < (t : ℤ) ^ 2 := fun h => by
    have := hx3 h
    have : (s : ℝ) * t - c₀ < (t : ℝ) ^ 2 := by rw [← hx]; nlinarith
    exact_mod_cast this
  have B : (t : ℤ) * s - c₁ ≤ (s : ℤ) ^ 2 := by
    have : (t : ℝ) * s - c₁ ≤ (s : ℝ) ^ 2 := by rw [← hy]; nlinarith
    exact_mod_cast this
  have Bo : s % 2 = 1 → (t : ℤ) * s - c₁ ≤ ((s : ℤ) - 1) ^ 2 := fun h => by
    have := hyo h
    have : (t : ℝ) * s - c₁ ≤ ((s : ℝ) - 1) ^ 2 := by rw [← hy]; nlinarith
    exact_mod_cast this
  have B3 : 3 ≤ s → (t : ℤ) * s - c₁ < (s : ℤ) ^ 2 := fun h => by
    have := hy3 h
    have : (t : ℝ) * s - c₁ < (s : ℝ) ^ 2 := by rw [← hy]; nlinarith
    exact_mod_cast this
  have hs' : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have ht' : (2 : ℤ) ≤ t := by exact_mod_cast ht
  rcases Nat.mod_two_eq_zero_or_one s with ps | ps <;>
    rcases Nat.mod_two_eq_zero_or_one t with pt | pt
  · -- both even
    have h0 := e0 ps
    have h1 := e1 pt
    rw [h0] at A A3
    rw [h1] at B B3
    have hst : (s : ℤ) = t := by
      have : (s : ℤ) ≤ t := by nlinarith
      have : (t : ℤ) ≤ s := by nlinarith
      omega
    by_cases h3 : 3 ≤ t
    · have := A3 h3
      rw [hst] at this; nlinarith
    · omega
  · -- s even, t odd
    have h0 := e0 ps
    have := Ao pt
    rw [h0] at this
    rcases le_or_gt ((t : ℤ) - 1) s with h | h
    · nlinarith
    · nlinarith
  · -- s odd, t even
    have h1 := e1 pt
    have := Bo ps
    rw [h1] at this
    rcases le_or_gt ((s : ℤ) - 1) t with h | h
    · nlinarith
    · nlinarith
  · -- both odd
    have := Ao pt
    have := Bo ps
    have := o0 pt
    have := o1 ps
    rcases le_total (s : ℤ) t with h | h
    · nlinarith
    · nlinarith

/-! ### The two-dimensional energy floor -/

/-- The sum of the squared off-peak correlations of an `s × t` array. -/
def energy (s t : ℕ) (a : ℕ → ℕ → ℤ) : ℤ :=
  ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t,
    if (u, v) = (0, 0) then 0 else corr s t a u v ^ 2

/-- `1` if `n - |u|` is odd, else `0`. -/
def oddInd (n : ℕ) (u : ℤ) : ℤ := if (n - |u|) % 2 = 1 then 1 else 0

theorem sum_Icc_odd (p : ℤ) : ∀ m : ℕ,
    ∑ u ∈ Icc (-(m : ℤ)) m, (if (p + u) % 2 = 1 then (1 : ℤ) else 0) =
      m + if (p + m) % 2 = 1 then 1 else 0
  | 0 => by simp only [Nat.cast_zero, neg_zero, Icc_self, sum_singleton, add_zero, zero_add]
  | m + 1 => by
    have e : Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m : ℤ) + 1)) (insert ((m : ℤ) + 1) (Icc (-(m : ℤ)) m)) := by
      ext u; simp only [mem_insert, mem_Icc]; push_cast; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), sum_Icc_odd p m]
    push_cast
    split_ifs <;> omega

theorem sum_oddInd (n : ℕ) : ∑ u ∈ Ioo (-(n : ℤ)) n, oddInd n u = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have e : Ioo (-(n : ℤ)) n = Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) := by
    ext u; simp only [mem_Ioo, mem_Icc]; omega
  rw [e]
  have h : ∀ u ∈ Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
      oddInd n u = if ((n : ℤ) + u) % 2 = 1 then 1 else 0 := by
    intro u _
    unfold oddInd
    rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> split_ifs <;> omega
  rw [sum_congr rfl h, sum_Icc_odd]
  split_ifs <;> omega

/-- Removing the peak from a double sum over the window. -/
theorem sum_offPeak {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (g : ℤ → ℤ → ℤ) :
    ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t, (if (u, v) = (0, 0) then 0 else g u v) =
      ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t, g u v - g 0 0 := by
  rw [← Finset.sum_product' (f := fun u v => if (u, v) = ((0 : ℤ), (0 : ℤ)) then 0 else g u v),
    ← Finset.sum_product' (f := g)]
  have h : ∀ x ∈ Ioo (-(s : ℤ)) s ×ˢ Ioo (-(t : ℤ)) t,
      (if (x.1, x.2) = ((0 : ℤ), (0 : ℤ)) then 0 else g x.1 x.2) =
        g x.1 x.2 - if x = (0, 0) then g x.1 x.2 else 0 := by
    intro x _; split_ifs <;> simp_all
  rw [sum_congr rfl h, sum_sub_distrib, Finset.sum_ite_eq']
  simp only [mem_product, mem_Ioo]
  split_ifs with h
  · rfl
  · omega

/-- The parity floor `st - (st mod 2)` as a sum of indicators. -/
theorem floor_eq {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t,
      (if (u, v) = (0, 0) then 0 else oddInd s u * oddInd t v) = s * t - (s * t) % 2 := by
  rw [sum_offPeak hs ht, ← Finset.sum_mul_sum, sum_oddInd, sum_oddInd]
  unfold oddInd
  simp only [abs_zero, sub_zero]
  rcases Int.emod_two_eq_zero_or_one (s : ℤ) with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one (t : ℤ) with h2 | h2 <;>
    simp [h1, h2, Int.mul_emod]

theorem ind_le_sq {s t : ℕ} {a : ℕ → ℕ → ℤ} (hb : IsBinary s t a) {u v : ℤ} (hu : |u| < s)
    (hv : |v| < t) : oddInd s u * oddInd t v ≤ corr s t a u v ^ 2 := by
  have hp := corr_parity hb hu.le hv.le
  unfold oddInd
  split_ifs with h1 h2
  · obtain ⟨k, hk⟩ := hp
    have : corr s t a u v % 2 = 1 := by
      have hodd : ((s - |u|) * (t - |v|)) % 2 = 1 := by
        rw [Int.mul_emod, h1, h2]; norm_num
      omega
    rcases (show corr s t a u v ≤ -1 ∨ 1 ≤ corr s t a u v by omega) with h | h <;> nlinarith
  all_goals nlinarith [sq_nonneg (corr s t a u v)]

/-- Where `|C| ≥ 2` the term exceeds its parity by at least four. -/
theorem ind_add_four_le_sq {s t : ℕ} {a : ℕ → ℕ → ℤ} (hb : IsBinary s t a) {u v : ℤ}
    (hu : |u| < s) (hv : |v| < t) (hbig : ¬ |corr s t a u v| ≤ 1) :
    oddInd s u * oddInd t v + 4 ≤ corr s t a u v ^ 2 := by
  have hp := corr_parity hb hu.le hv.le
  rw [abs_le, not_and_or] at hbig
  push Not at hbig
  unfold oddInd
  split_ifs with h1 h2
  · obtain ⟨k, hk⟩ := hp
    have hodd : ((s - |u|) * (t - |v|)) % 2 = 1 := by rw [Int.mul_emod, h1, h2]; norm_num
    rcases hbig with h | h
    · have : corr s t a u v ≤ -3 := by omega
      nlinarith
    · have : 3 ≤ corr s t a u v := by omega
      nlinarith
  all_goals rcases hbig with h | h <;> nlinarith

/-- **The two-dimensional parity floor**: `E ≥ st - (st mod 2)`. -/
theorem energy_ge {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 0 < s) (ht : 0 < t) (hb : IsBinary s t a) :
    (s * t : ℤ) - (s * t) % 2 ≤ energy s t a := by
  rw [← floor_eq hs ht]
  unfold energy
  refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
  simp only [mem_Ioo] at hu hv
  split_ifs
  · exact le_rfl
  · exact ind_le_sq hb (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩)

/-- An array that is not Barker exceeds the floor by at least four. -/
theorem energy_ge_add_four {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 0 < s) (ht : 0 < t)
    (hb : IsBinary s t a) (hn : ¬ IsBarkerArray s t a) :
    (s * t : ℤ) - (s * t) % 2 + 4 ≤ energy s t a := by
  obtain ⟨u₀, v₀, hu₀, hv₀, hne₀, hbig⟩ : ∃ u v : ℤ, |u| < s ∧ |v| < t ∧ (u, v) ≠ (0, 0) ∧
      ¬ |corr s t a u v| ≤ 1 := by
    by_contra hc
    push Not at hc
    exact hn ⟨hb, fun u v hu hv hne => hc u v hu hv hne⟩
  rw [← floor_eq hs ht]
  unfold energy
  set T : ℤ → ℤ → ℤ := fun u v => if (u, v) = (0, 0) then 0 else corr s t a u v ^ 2 with hT
  set F : ℤ → ℤ → ℤ := fun u v => if (u, v) = (0, 0) then 0 else oddInd s u * oddInd t v with hF
  have hD : ∀ u ∈ Ioo (-(s : ℤ)) s, ∀ v ∈ Ioo (-(t : ℤ)) t, 0 ≤ T u v - F u v := by
    intro u hu v hv
    simp only [mem_Ioo] at hu hv
    simp only [hT, hF]
    split_ifs
    · simp
    · linarith [ind_le_sq hb (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩)
        (u := u) (v := v)]
  have mu : u₀ ∈ Ioo (-(s : ℤ)) s := by rw [mem_Ioo]; exact abs_lt.1 hu₀
  have mv : v₀ ∈ Ioo (-(t : ℤ)) t := by rw [mem_Ioo]; exact abs_lt.1 hv₀
  have h4 : 4 ≤ T u₀ v₀ - F u₀ v₀ := by
    simp only [hT, hF, hne₀, ite_false]
    linarith [ind_add_four_le_sq hb hu₀ hv₀ hbig]
  have hsum : 4 ≤ ∑ u ∈ Ioo (-(s : ℤ)) s, ∑ v ∈ Ioo (-(t : ℤ)) t, (T u v - F u v) :=
    h4.trans ((single_le_sum (f := fun v => T u₀ v - F u₀ v) (hD u₀ mu) mv).trans
      (single_le_sum (f := fun u => ∑ v ∈ Ioo (-(t : ℤ)) t, (T u v - F u v))
        (fun u hu => sum_nonneg (hD u hu)) mu))
  simp only [sum_sub_distrib] at hsum
  linarith

/-- **The energy form of the Barker array theorem.** For `s, t > 1` an `s × t` binary array other
than `2 × 2` has `E ≥ st - (st mod 2) + 4`. -/
theorem energy_ge_add_four_of_ne {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 1 < s) (ht : 1 < t)
    (h22 : ¬ (s = 2 ∧ t = 2)) (hb : IsBinary s t a) :
    (s * t : ℤ) - (s * t) % 2 + 4 ≤ energy s t a :=
  energy_ge_add_four (by omega) (by omega) hb fun ha => h22 (barker_array hs ht ha)

/-- Equality in the floor holds exactly for Barker arrays. -/
theorem energy_eq_iff {s t : ℕ} {a : ℕ → ℕ → ℤ} (hs : 0 < s) (ht : 0 < t) (hb : IsBinary s t a) :
    energy s t a = (s * t : ℤ) - (s * t) % 2 ↔ IsBarkerArray s t a := by
  constructor
  · intro h
    by_contra hn
    have := energy_ge_add_four hs ht hb hn
    omega
  · intro ha
    rw [← floor_eq hs ht]
    unfold energy
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    simp only [mem_Ioo] at hu hv
    have hu' : |u| < s := abs_lt.2 ⟨by omega, by omega⟩
    have hv' : |v| < t := abs_lt.2 ⟨by omega, by omega⟩
    split_ifs with h0
    · rfl
    · have hp := corr_parity hb hu'.le hv'.le
      have hc := ha.2 u v hu' hv' h0
      rw [abs_le] at hc
      unfold oddInd
      split_ifs with h1 h2
      · have hodd : ((s - |u|) * (t - |v|)) % 2 = 1 := by rw [Int.mul_emod, h1, h2]; norm_num
        obtain ⟨k, hk⟩ := hp
        rcases (show corr s t a u v = 1 ∨ corr s t a u v = -1 by omega) with e | e <;>
          rw [e] <;> norm_num
      all_goals
        have hev : ((s - |u|) * (t - |v|)) % 2 = 0 := by
          rw [Int.mul_emod]
          rcases Int.emod_two_eq_zero_or_one ((s : ℤ) - |u|) with x | x <;>
            rcases Int.emod_two_eq_zero_or_one ((t : ℤ) - |v|) with y | y <;> rw [x, y] <;> omega
        obtain ⟨k, hk⟩ := hp
        have : corr s t a u v = 0 := by omega
        rw [this]; norm_num

/-- The `2 × 2` Barker array `[[1, 1], [1, -1]]`. -/
def a22 : ℕ → ℕ → ℤ := fun i j => if i = 1 ∧ j = 1 then -1 else 1

theorem isBarkerArray_a22 : IsBarkerArray 2 2 a22 := by
  refine ⟨fun i hi j hj => by unfold a22; split_ifs <;> simp, fun u v hu hv hne => ?_⟩
  have hu' := abs_lt.1 hu
  have hv' := abs_lt.1 hv
  push_cast at hu' hv'
  obtain ⟨hu1, hu2⟩ := hu'
  obtain ⟨hv1, hv2⟩ := hv'
  interval_cases u <;> interval_cases v <;> first | exact absurd rfl hne | decide

end Labs.BarkerArray
