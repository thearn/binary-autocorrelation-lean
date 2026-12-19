module

public import Labs.GolayBox
public import Labs.Turyn
public import Labs.GolayEven

/-!
# Golay array pairs exist at every side `2^x 10^y 26^z`

A Golay sequence pair `(a, b)` of length `m` and a Golay array pair `(C, D)` with sides `σ` give a Golay array
pair with sides `m :: σ`: with `p = (a + b)/2` and `q = (a - b)/2` (entries in `{0, ±1}`, disjoint supports),
`A(i, l) = p_i C(l) + q_i D(l)` and `B(i, l) = p_{m-1-i} D(l) - q_{m-1-i} C(l)`. The correlations of a product
`x(i) X(l)` factor, the cross terms cancel after reversing `p` and `q`, and the sum is
`(c_p + c_q)(u) · (C_C + C_D)(v)`, zero at every nonzero lag. Starting from the empty box, Golay arrays exist
for every list of sides with Golay pairs, in particular (Turyn) every list of sides `2^x 10^y 26^z`.
-/

@[expose] public section

open Finset Labs.BarkerBox

namespace Labs.GolayBoxExists

/-- `x` on `[0, m)`, zero elsewhere. -/
def e1 (m : ℕ) (x : ℤ → ℤ) (i : ℤ) : ℤ := if 0 ≤ i ∧ i < m then x i else 0

/-- Aperiodic cross-correlation of two sequences on `[0, m)`. -/
def c1 (m : ℕ) (x y : ℤ → ℤ) (u : ℤ) : ℤ := ∑ i ∈ range m, e1 m x (i : ℤ) * e1 m y ((i : ℤ) + u)

/-- The product array `x(i) X(l)`. -/
def tens (x : ℤ → ℤ) (X : List ℤ → ℤ) (l : List ℤ) : ℤ := x (l.headD 0) * X l.tail

/-- Aperiodic cross-correlation of two arrays. -/
def xcorr (σ : List ℕ) (a c : List ℤ → ℤ) (u : List ℤ) : ℤ :=
  boxSum σ (fun l => ext σ a l * ext σ c (vadd l u))

/-- Reversal on `[0, m)`. -/
def rv (m : ℕ) (x : ℤ → ℤ) (i : ℤ) : ℤ := x (m - 1 - i)

lemma ext_tens (m : ℕ) (σ : List ℕ) (x : ℤ → ℤ) (X : List ℤ → ℤ) (i : ℤ) (l : List ℤ) :
    ext (m :: σ) (tens x X) (i :: l) = e1 m x i * ext σ X l := by
  unfold BarkerBox.ext e1 tens
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq, List.headD_cons, List.tail_cons]
  by_cases h1 : 0 ≤ i ∧ i < m <;> by_cases h2 : inBox σ l = true <;> simp_all

lemma xcorr_tens (m : ℕ) (σ : List ℕ) (x y : ℤ → ℤ) (X Y : List ℤ → ℤ) (u : ℤ) (v : List ℤ) :
    xcorr (m :: σ) (tens x X) (tens y Y) (u :: v) = c1 m x y u * xcorr σ X Y v := by
  unfold xcorr c1
  simp only [boxSum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ l : List ℤ, ext (m :: σ) (tens x X) ((i : ℤ) :: l) *
      ext (m :: σ) (tens y Y) (vadd ((i : ℤ) :: l) (u :: v)) =
      (e1 m x i * e1 m y (i + u)) * (ext σ X l * ext σ Y (vadd l v)) := by
    intro l
    rw [show vadd ((i : ℤ) :: l) (u :: v) = ((i : ℤ) + u) :: vadd l v by simp [vadd], ext_tens, ext_tens]
    ring
  simp_rw [this]
  exact boxSum_mul_left _ _ _

lemma ext_add (σ : List ℕ) (f g : List ℤ → ℤ) (l : List ℤ) :
    ext σ (fun l => f l + g l) l = ext σ f l + ext σ g l := by
  unfold BarkerBox.ext; split_ifs <;> simp

lemma xcorr_add_left (σ : List ℕ) (f g c : List ℤ → ℤ) (u : List ℤ) :
    xcorr σ (fun l => f l + g l) c u = xcorr σ f c u + xcorr σ g c u := by
  unfold xcorr
  simp_rw [ext_add, add_mul]
  exact boxSum_add _ _ _

lemma xcorr_add_right (σ : List ℕ) (f g c : List ℤ → ℤ) (u : List ℤ) :
    xcorr σ c (fun l => f l + g l) u = xcorr σ c f u + xcorr σ c g u := by
  unfold xcorr
  simp_rw [ext_add, mul_add]
  exact boxSum_add _ _ _

/-! ### One-dimensional correlations -/

lemma e1_neg (m : ℕ) (x : ℤ → ℤ) (k : ℤ) : e1 m (fun i => -x i) k = -e1 m x k := by
  unfold e1; split_ifs <;> simp

lemma c1_neg_left (m : ℕ) (x y : ℤ → ℤ) (u : ℤ) : c1 m (fun i => -x i) y u = -c1 m x y u := by
  unfold c1; simp_rw [e1_neg, neg_mul, Finset.sum_neg_distrib]

lemma c1_neg_right (m : ℕ) (x y : ℤ → ℤ) (u : ℤ) : c1 m x (fun i => -y i) u = -c1 m x y u := by
  unfold c1; simp_rw [e1_neg, mul_neg, Finset.sum_neg_distrib]

lemma e1_rv (m : ℕ) (x : ℤ → ℤ) (k : ℤ) : e1 m (rv m x) k = e1 m x (m - 1 - k) := by
  unfold e1 rv
  by_cases h : 0 ≤ k ∧ k < m
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

lemma e1_sum (m : ℕ) (x : ℤ → ℤ) (k : ℤ) :
    e1 m x k = ∑ i ∈ range m, if (i : ℤ) = k then e1 m x i else 0 := by
  by_cases h : 0 ≤ k ∧ k < m
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg (by exact_mod_cast hb)]
    · intro hj; simp at hj; omega
  · rw [show e1 m x k = 0 by unfold e1; rw [if_neg h]]
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    rw [mem_range] at hi
    rw [if_neg (by omega)]

/-- Shifting the lag from one factor to the other. -/
lemma shift (m : ℕ) (x y : ℤ → ℤ) (u : ℤ) :
    ∑ i ∈ range m, e1 m x (i : ℤ) * e1 m y ((i : ℤ) + u) =
      ∑ j ∈ range m, e1 m x ((j : ℤ) - u) * e1 m y (j : ℤ) := by
  have h1 : ∀ i : ℕ, e1 m x (i : ℤ) * e1 m y ((i : ℤ) + u) =
      ∑ j ∈ range m, if (j : ℤ) = (i : ℤ) + u then e1 m x i * e1 m y j else 0 := by
    intro i
    rw [e1_sum m y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2 : ∀ j : ℕ, e1 m x ((j : ℤ) - u) * e1 m y (j : ℤ) =
      ∑ i ∈ range m, if (j : ℤ) = (i : ℤ) + u then e1 m x i * e1 m y j else 0 := by
    intro j
    rw [e1_sum m x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (i : ℤ) = (j : ℤ) - u
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), zero_mul]
  simp_rw [h1, h2]
  exact Finset.sum_comm

lemma c1_swap (m : ℕ) (x y : ℤ → ℤ) (u : ℤ) : c1 m x y u = c1 m y x (-u) := by
  unfold c1
  rw [shift]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, sub_eq_add_neg]

lemma c1_rev (m : ℕ) (x y : ℤ → ℤ) (u : ℤ) : c1 m (rv m x) (rv m y) u = c1 m y x u := by
  unfold c1
  simp_rw [e1_rv]
  have hr := Finset.sum_range_reflect (fun j : ℕ => e1 m x (j : ℤ) * e1 m y ((j : ℤ) - u)) m
  have hc : ∀ i ∈ range m, e1 m x ((m : ℤ) - 1 - i) * e1 m y ((m : ℤ) - 1 - ((i : ℤ) + u)) =
      e1 m x ((m - 1 - i : ℕ) : ℤ) * e1 m y (((m - 1 - i : ℕ) : ℤ) - u) := by
    intro i hi
    rw [mem_range] at hi
    have : ((m - 1 - i : ℕ) : ℤ) = (m : ℤ) - 1 - i := by omega
    rw [this]; congr 2; ring
  rw [Finset.sum_congr rfl hc, hr, shift m y x u]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

/-- A sequence on `ℕ` read on `ℤ`. -/
def za (a : ℕ → ℤ) (i : ℤ) : ℤ := a i.toNat

lemma c1_corr (m : ℕ) (a : ℕ → ℤ) (k : ℕ) : c1 m (za a) (za a) (k : ℤ) = Labs.corr m a k := by
  unfold c1 Labs.corr
  have hterm : ∀ i ∈ range m, e1 m (za a) (i : ℤ) * e1 m (za a) ((i : ℤ) + k) =
      if i < m - k then a i * a (i + k) else 0 := by
    intro i hi
    rw [mem_range] at hi
    unfold e1 za
    rw [if_pos ⟨by omega, by omega⟩]
    by_cases hk : i < m - k
    · rw [if_pos ⟨by omega, by omega⟩, if_pos hk]
      congr 2 <;> omega
    · rw [if_neg (by omega), if_neg hk, mul_zero]
  rw [sum_congr rfl hterm, ← sum_filter, show (range m).filter (· < m - k) = range (m - k) by
    ext i; simp only [mem_filter, mem_range]; omega]

/-- Half sum and half difference of two sign sequences. -/
def hp (x y : ℤ → ℤ) (i : ℤ) : ℤ := (x i + y i) / 2

def hq (x y : ℤ → ℤ) (i : ℤ) : ℤ := (x i - y i) / 2

lemma pq_pt (m : ℕ) {x y : ℤ → ℤ} (hx : ∀ i : ℤ, 0 ≤ i → i < m → x i = 1 ∨ x i = -1)
    (hy : ∀ i : ℤ, 0 ≤ i → i < m → y i = 1 ∨ y i = -1) (i j : ℤ) :
    2 * (e1 m (hp x y) i * e1 m (hp x y) j + e1 m (hq x y) i * e1 m (hq x y) j) =
      e1 m x i * e1 m x j + e1 m y i * e1 m y j := by
  unfold e1 hp hq
  by_cases hi : 0 ≤ i ∧ i < m <;> by_cases hj : 0 ≤ j ∧ j < m <;> simp only [hi, hj, if_true, if_false,
    mul_zero, zero_mul, add_zero]
  rcases hx i hi.1 hi.2 with h1 | h1 <;> rcases hy i hi.1 hi.2 with h2 | h2 <;>
    rcases hx j hj.1 hj.2 with h3 | h3 <;> rcases hy j hj.1 hj.2 with h4 | h4 <;> simp [h1, h2, h3, h4]

lemma c1_pq (m : ℕ) {x y : ℤ → ℤ} (hx : ∀ i : ℤ, 0 ≤ i → i < m → x i = 1 ∨ x i = -1)
    (hy : ∀ i : ℤ, 0 ≤ i → i < m → y i = 1 ∨ y i = -1) (u : ℤ) :
    2 * (c1 m (hp x y) (hp x y) u + c1 m (hq x y) (hq x y) u) = c1 m x x u + c1 m y y u := by
  unfold c1
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => pq_pt m hx hy _ _

/-! ### The product construction -/

/-- `A(i, l) = p_i C(l) + q_i D(l)`. -/
def boxA (x y : ℤ → ℤ) (C D : List ℤ → ℤ) : List ℤ → ℤ :=
  fun l => tens (hp x y) C l + tens (hq x y) D l

/-- `B(i, l) = p_{m-1-i} D(l) - q_{m-1-i} C(l)`. -/
def boxB (m : ℕ) (x y : ℤ → ℤ) (C D : List ℤ → ℤ) : List ℤ → ℤ :=
  fun l => tens (rv m (hp x y)) D l + tens (fun i => -rv m (hq x y) i) C l

lemma corr_sum (m : ℕ) (σ : List ℕ) (x y : ℤ → ℤ) (C D : List ℤ → ℤ) (u : ℤ) (v : List ℤ) :
    BarkerBox.corr (m :: σ) (boxA x y C D) (u :: v) + BarkerBox.corr (m :: σ) (boxB m x y C D) (u :: v) =
      (c1 m (hp x y) (hp x y) u + c1 m (hq x y) (hq x y) u) *
        (BarkerBox.corr σ C v + BarkerBox.corr σ D v) := by
  show xcorr _ _ _ _ + xcorr _ _ _ _ = _ * (xcorr _ _ _ _ + xcorr _ _ _ _)
  unfold boxA boxB
  simp only [xcorr_add_left, xcorr_add_right, xcorr_tens, c1_neg_left, c1_neg_right, c1_rev, neg_neg]
  ring

lemma binA (m : ℕ) (σ : List ℕ) {x y : ℤ → ℤ} (hx : ∀ i : ℤ, 0 ≤ i → i < m → x i = 1 ∨ x i = -1)
    (hy : ∀ i : ℤ, 0 ≤ i → i < m → y i = 1 ∨ y i = -1) {C D : List ℤ → ℤ} (hC : IsBinaryBox σ C)
    (hD : IsBinaryBox σ D) : IsBinaryBox (m :: σ) (boxA x y C D) := by
  intro l hl
  rcases l with _ | ⟨i, l⟩
  · simp [inBox] at hl
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hl
  unfold boxA tens hp hq
  simp only [List.headD_cons, List.tail_cons]
  rcases hx i hl.1.1 hl.1.2 with h1 | h1 <;> rcases hy i hl.1.1 hl.1.2 with h2 | h2 <;>
    rcases hC l hl.2 with h3 | h3 <;> rcases hD l hl.2 with h4 | h4 <;> simp [h1, h2, h3, h4]

lemma binB (m : ℕ) (σ : List ℕ) {x y : ℤ → ℤ} (hx : ∀ i : ℤ, 0 ≤ i → i < m → x i = 1 ∨ x i = -1)
    (hy : ∀ i : ℤ, 0 ≤ i → i < m → y i = 1 ∨ y i = -1) {C D : List ℤ → ℤ} (hC : IsBinaryBox σ C)
    (hD : IsBinaryBox σ D) : IsBinaryBox (m :: σ) (boxB m x y C D) := by
  intro l hl
  rcases l with _ | ⟨i, l⟩
  · simp [inBox] at hl
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hl
  unfold boxB tens rv hp hq
  simp only [List.headD_cons, List.tail_cons]
  have h0 : 0 ≤ (m : ℤ) - 1 - i := by omega
  have h1' : (m : ℤ) - 1 - i < m := by omega
  rcases hx _ h0 h1' with h1 | h1 <;> rcases hy _ h0 h1' with h2 | h2 <;>
    rcases hC l hl.2 with h3 | h3 <;> rcases hD l hl.2 with h4 | h4 <;> simp [h1, h2, h3, h4]

lemma sign_za {m : ℕ} {a : ℕ → ℤ} (ha : IsSign m a) : ∀ i : ℤ, 0 ≤ i → i < m → za a i = 1 ∨ za a i = -1 :=
  fun i h0 h1 => ha i.toNat (by omega)

/-- **Product with a sequence pair.** A Golay sequence pair of length `m ≥ 1` and a Golay array pair with sides
`σ` give a Golay array pair with sides `m :: σ`. -/
theorem golay_cons {m : ℕ} {σ : List ℕ} {a b : ℕ → ℤ} {C D : List ℤ → ℤ} (hab : Labs.Golay.IsGolay m a b)
    (hCD : Labs.GolayBox.IsGolayBox σ C D) :
    Labs.GolayBox.IsGolayBox (m :: σ) (boxA (za a) (za b) C D) (boxB m (za a) (za b) C D) := by
  have hx := sign_za hab.1
  have hy := sign_za hab.2.1
  refine ⟨binA m σ hx hy hCD.1 hCD.2.1, binB m σ hx hy hCD.1 hCD.2.1, fun w hw hne => ?_⟩
  rcases w with _ | ⟨u, v⟩
  · simp [inLag] at hw
  simp only [inLag, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hv := length_of_inLag σ v hw.2
  rw [corr_sum]
  by_cases hv0 : v = List.replicate σ.length 0
  · have hu : u ≠ 0 := by
      rintro rfl; apply hne; simp [hv0, List.replicate_succ]
    have key : c1 m (za a) (za a) u + c1 m (za b) (za b) u = 0 := by
      rcases lt_or_gt_of_ne hu with hneg | hpos
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, -u = k := ⟨(-u).toNat, by omega⟩
        rw [c1_swap m (za a), c1_swap m (za b), hk, c1_corr, c1_corr]
        exact hab.2.2 k (by omega) (by have := abs_lt.mp hw.1; omega)
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, u = k := ⟨u.toNat, by omega⟩
        rw [hk, c1_corr, c1_corr]
        exact hab.2.2 k (by omega) (by have := abs_lt.mp hw.1; omega)
    have h2 := c1_pq m hx hy u
    rw [key] at h2
    have : c1 m (hp (za a) (za b)) (hp (za a) (za b)) u + c1 m (hq (za a) (za b)) (hq (za a) (za b)) u = 0 := by
      omega
    rw [this, zero_mul]
  · rw [Labs.GolayBox.golay_zero hCD hv hv0, mul_zero]

/-- **Golay array pairs from sequence pairs.** If every side in `σ` has a Golay sequence pair, a Golay array pair
with sides `σ` exists. -/
theorem golay_box_of : ∀ σ : List ℕ, (∀ s ∈ σ, Labs.Golay.HasGolay s) →
    ∃ A B : List ℤ → ℤ, Labs.GolayBox.IsGolayBox σ A B
  | [], _ => ⟨fun _ => 1, fun _ => 1, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun u hu hne => by
      rcases u with _ | ⟨x, u⟩
      · exact absurd rfl hne
      · simp [inLag] at hu⟩
  | s :: σ, h => by
    obtain ⟨a, b, hab⟩ := h s List.mem_cons_self
    obtain ⟨C, D, hCD⟩ := golay_box_of σ fun t ht => h t (List.mem_cons_of_mem _ ht)
    exact ⟨_, _, golay_cons hab hCD⟩

/-- **Golay array pairs exist with any sides `2^x 10^y 26^z`**, in every dimension. -/
theorem golay_box_exists (σ : List ℕ) (h : ∀ s ∈ σ, ∃ x y z : ℕ, s = 2 ^ x * 10 ^ y * 26 ^ z) :
    ∃ A B : List ℤ → ℤ, Labs.GolayBox.IsGolayBox σ A B :=
  golay_box_of σ fun s hs => by
    obtain ⟨x, y, z, rfl⟩ := h s hs
    exact Labs.Golay.golay_exists x y z

end Labs.GolayBoxExists

namespace Labs.GolayBoxExists

/-- **The size of a Golay array pair is even** once it is at least 2: merging to one dimension gives a Golay
sequence pair of length `s₁ ⋯ s_d`, and `golay_even` applies. -/
theorem golay_box_even {σ : List ℕ} {a b : List ℤ → ℤ} (hσ : ∀ s ∈ σ, 0 < s) (hne : σ ≠ [])
    (h : Labs.GolayBox.IsGolayBox σ a b) (h2 : 2 ≤ σ.prod) : σ.prod % 2 = 0 := by
  obtain ⟨s, τ, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨a', b', h'⟩ := Labs.GolayBox.reduce τ s a b hσ h
  set L := (s :: τ).prod
  have hsign : ∀ c : List ℤ → ℤ, IsBinaryBox [L] c → IsSign L (fun i ↦ c [(i : ℤ)]) := by
    intro c hc i hi
    exact hc [(i : ℤ)] (by simp [inBox]; omega)
  refine Labs.Gen.golay_even (hsign a' h'.1) (hsign b' h'.2.1) h2 (fun k hk1 hkL ↦ ?_)
  rw [← Labs.GolayBox.corr_one, ← Labs.GolayBox.corr_one]
  exact h'.2.2 [(k : ℤ)] (by simp [inLag, abs_lt]; omega) (by simp; omega)

end Labs.GolayBoxExists
