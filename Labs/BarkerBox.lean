module

public import Labs.BarkerArray

/-!
# There are no Barker arrays of dimension three or more

Jedwab and Parker (Des. Codes Cryptogr. 2007): an `s × t × s₁ × ⋯` Barker array gives an `st × s₁ × ⋯`
one by listing each `s × t` slice column by column. The correlation of the merged array at the lag
`x + s y` (`0 ≤ x < s`) is `C(x, y, v) + C(x - s, y + 1, v)`; the overlaps `t - |y|` and `t - |y + 1|`
differ by one, so one of the two correlations is even and hence zero. Merging down to two dimensions
and the Barker array theorem leave only `2 × 2`, which a third side `> 1` rules out.

Arrays are functions on coordinate lists, with the box of sides `σ` and sums over it by recursion.
-/

@[expose] public section

open Finset

namespace Labs.BarkerBox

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
def ext (σ : List ℕ) (a : List ℤ → ℤ) (l : List ℤ) : ℤ := if inBox σ l then a l else 0

/-- Coordinatewise sum. -/
def vadd (l u : List ℤ) : List ℤ := List.zipWith (· + ·) l u

/-- Aperiodic autocorrelation at the lag `u`. -/
def corr (σ : List ℕ) (a : List ℤ → ℤ) (u : List ℤ) : ℤ :=
  boxSum σ (fun l => ext σ a l * ext σ a (vadd l u))

/-- `a` is binary on the box. -/
def IsBinaryBox (σ : List ℕ) (a : List ℤ → ℤ) : Prop := ∀ l, inBox σ l → a l = 1 ∨ a l = -1

/-- A Barker array with sides `σ`. -/
def IsBarkerBox (σ : List ℕ) (a : List ℤ → ℤ) : Prop :=
  IsBinaryBox σ a ∧ ∀ u, inLag σ u → u ≠ List.replicate σ.length 0 → |corr σ a u| ≤ 1

/-! ### Box sums -/

lemma boxSum_congr (σ : List ℕ) {f g : List ℤ → ℤ} (h : ∀ l, inBox σ l → f l = g l) :
    boxSum σ f = boxSum σ g := by
  induction σ generalizing f g with
  | nil => exact h [] rfl
  | cons s σ ih =>
    refine Finset.sum_congr rfl fun i hi => ih fun l hl => h _ ?_
    simp only [mem_range] at hi
    simp [inBox, hl]; omega

lemma boxSum_add (σ : List ℕ) (f g : List ℤ → ℤ) :
    boxSum σ (fun l => f l + g l) = boxSum σ f + boxSum σ g := by
  induction σ generalizing f g with
  | nil => rfl
  | cons s σ ih => simp only [boxSum]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => ih _ _

lemma boxSum_mul_left (σ : List ℕ) (c : ℤ) (f : List ℤ → ℤ) :
    boxSum σ (fun l => c * f l) = c * boxSum σ f := by
  induction σ generalizing f with
  | nil => rfl
  | cons s σ ih => simp only [boxSum]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => ih _

lemma boxSum_dvd (σ : List ℕ) {f : List ℤ → ℤ} {d : ℤ} (h : ∀ l, inBox σ l → d ∣ f l) :
    d ∣ boxSum σ f := by
  induction σ generalizing f with
  | nil => exact h [] rfl
  | cons s σ ih =>
    refine Finset.dvd_sum fun i hi => ih fun l hl => h _ ?_
    simp only [mem_range] at hi
    simp [inBox, hl]; omega

lemma boxSum_zero (σ : List ℕ) {f : List ℤ → ℤ} (h : ∀ l, inBox σ l → f l = 0) : boxSum σ f = 0 := by
  have := boxSum_mul_left σ 0 f
  rw [zero_mul] at this
  rw [← this]; exact boxSum_congr σ fun l hl => by rw [h l hl, zero_mul]

lemma length_of_inBox : ∀ (σ : List ℕ) (l : List ℤ), inBox σ l → l.length = σ.length
  | [], [], _ => rfl
  | s :: σ, i :: l, h => by
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [length_of_inBox σ l h.2]
  | [], _ :: _, h => by simp [inBox] at h
  | _ :: _, [], h => by simp [inBox] at h

/-! ### Parity -/

/-- The product of the overlaps `#{i < s_k : 0 ≤ i + u_k < s_k}`. -/
def ovProd : List ℕ → List ℤ → ℤ
  | [], [] => 1
  | s :: σ, x :: u => Labs.BarkerArray.ov s x * ovProd σ u
  | _, _ => 0

lemma boxSum_ind : ∀ (σ : List ℕ) (u : List ℤ), u.length = σ.length →
    boxSum σ (fun l => if inBox σ (vadd l u) then 1 else 0) = ovProd σ u
  | [], [], _ => rfl
  | s :: σ, x :: u, hu => by
    have hu' : u.length = σ.length := by simpa using hu
    simp only [boxSum, ovProd, Labs.BarkerArray.ov, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ m : List ℤ, (if inBox (s :: σ) (vadd ((i : ℤ) :: m) (x :: u)) then (1 : ℤ) else 0) =
        Labs.BarkerArray.ind s x i * (if inBox σ (vadd m u) then 1 else 0) := by
      intro m
      simp only [vadd, List.zipWith_cons_cons, inBox, Bool.and_eq_true, decide_eq_true_eq,
        Labs.BarkerArray.ind]
      by_cases h1 : 0 ≤ (i : ℤ) + x ∧ (i : ℤ) + x < s
      · simp only [h1, true_and, and_self, if_true, one_mul]
        rfl
      · rw [if_neg h1, zero_mul, if_neg]; tauto
    simp_rw [this]
    rw [boxSum_mul_left, boxSum_ind σ u hu']
  | [], _ :: _, hu => by simp at hu
  | _ :: _, [], hu => by simp at hu

lemma corr_parity {σ : List ℕ} {a : List ℤ → ℤ} (hb : IsBinaryBox σ a) {u : List ℤ}
    (hu : u.length = σ.length) : (2 : ℤ) ∣ corr σ a u - ovProd σ u := by
  rw [← boxSum_ind σ u hu, corr]
  have hneg : boxSum σ (fun l => -(if inBox σ (vadd l u) then (1 : ℤ) else 0)) =
      -boxSum σ (fun l => if inBox σ (vadd l u) then (1 : ℤ) else 0) := by
    rw [← neg_one_mul, ← boxSum_mul_left]; exact boxSum_congr σ fun l _ => by ring
  rw [sub_eq_add_neg, ← hneg, ← boxSum_add]
  refine boxSum_dvd σ fun l hl => ?_
  unfold ext
  rw [if_pos hl]
  by_cases h2 : inBox σ (vadd l u)
  · rw [if_pos h2, if_pos h2]
    rcases hb l hl with h | h <;> rcases hb _ h2 with h' | h' <;> rw [h, h'] <;> norm_num
  · simp only [h2, if_false, Bool.false_eq_true]; norm_num

lemma inLag_of_inBox : ∀ (σ : List ℕ) (l u : List ℤ), inBox σ l → inBox σ (vadd l u) →
    u.length = σ.length → inLag σ u
  | [], [], [], _, _, _ => rfl
  | s :: σ, i :: l, x :: u, h1, h2, hu => by
    simp only [vadd, List.zipWith_cons_cons, inBox, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    simp only [inLag, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨abs_lt.mpr ⟨by omega, by omega⟩, inLag_of_inBox σ l u h1.2 h2.2 (by simpa using hu)⟩
  | [], _ :: _, _, h1, _, _ => by simp [inBox] at h1
  | _ :: _, [], _, h1, _, _ => by simp [inBox] at h1
  | [], [], _ :: _, _, _, hu => by simp at hu
  | _ :: _, _ :: _, [], _, _, hu => by simp at hu

lemma corr_out {σ : List ℕ} (a : List ℤ → ℤ) {u : List ℤ} (hu : u.length = σ.length)
    (h : inLag σ u = false) : corr σ a u = 0 := by
  refine boxSum_zero σ fun l hl => ?_
  unfold ext
  have : inBox σ (vadd l u) = false := by
    by_contra h2; simp only [Bool.not_eq_false] at h2
    rw [inLag_of_inBox σ l u hl h2 hu] at h; exact Bool.noConfusion h
  simp [this]

lemma barker_le {σ : List ℕ} {a : List ℤ → ℤ} (ha : IsBarkerBox σ a) {u : List ℤ}
    (hu : u.length = σ.length) (hne : u ≠ List.replicate σ.length 0) : |corr σ a u| ≤ 1 := by
  by_cases h : inLag σ u
  · exact ha.2 u h hne
  · rw [corr_out a hu (by simpa using h)]; norm_num

lemma barker_zero_of_even {σ : List ℕ} {a : List ℤ → ℤ} (ha : IsBarkerBox σ a) {u : List ℤ}
    (hu : u.length = σ.length) (hne : u ≠ List.replicate σ.length 0) (he : Even (ovProd σ u)) :
    corr σ a u = 0 := by
  have hb := barker_le ha hu hne
  have hp := corr_parity ha.1 hu
  obtain ⟨k, hk⟩ := he
  rw [abs_le] at hb
  omega

/-! ### Listing the first two dimensions column by column -/

/-- The `st × ⋯` array whose entry `r + s Y` is the `s × t × ⋯` entry `(r, Y)`. -/
def merge (s : ℕ) (a : List ℤ → ℤ) : List ℤ → ℤ
  | p :: l => a ((p % s) :: (p / s) :: l)
  | [] => a []

lemma box_iff {s t : ℕ} {r Y : ℤ} (hr0 : 0 ≤ r) (hrs : r < s) :
    (0 ≤ r + s * Y ∧ r + s * Y < s * t) ↔ (0 ≤ Y ∧ Y < t) := by
  have hs : (0 : ℤ) < s := by omega
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h; push_neg at h; nlinarith
    · by_contra h; push_neg at h; nlinarith
  · rintro ⟨h1, h2⟩
    exact ⟨by positivity, by nlinarith⟩

lemma ext_merge (s t : ℕ) (σ : List ℕ) (a : List ℤ → ℤ) {r : ℤ} (hr0 : 0 ≤ r) (hrs : r < s) (Y : ℤ)
    (m : List ℤ) : ext ((s * t) :: σ) (merge s a) ((r + s * Y) :: m) = ext (s :: t :: σ) a (r :: Y :: m) := by
  have hs : (s : ℤ) ≠ 0 := by omega
  have hmod : (r + s * Y) % s = r := by
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrs]
  have hdiv : (r + s * Y) / s = Y := by
    rw [Int.add_mul_ediv_left _ _ hs, Int.ediv_eq_zero_of_lt hr0 hrs, zero_add]
  unfold ext
  simp only [inBox, merge, hmod, hdiv, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_mul]
  have := box_iff (t := t) (Y := Y) hr0 hrs
  by_cases h : 0 ≤ Y ∧ Y < t
  · have h' := this.mpr h
    simp only [h, h', hr0, hrs, true_and, and_self]
  · have h' : ¬ (0 ≤ r + s * Y ∧ r + s * Y < s * t) := fun h2 => h (this.mp h2)
    rw [if_neg (by tauto), if_neg (by tauto)]

lemma ext_lo (s t : ℕ) (σ : List ℕ) (a : List ℤ → ℤ) {r : ℤ} (hr : r < 0) (Y : ℤ) (m : List ℤ) :
    ext (s :: t :: σ) a (r :: Y :: m) = 0 := by
  unfold ext; simp [inBox]; intro h; omega

lemma ext_hi (s t : ℕ) (σ : List ℕ) (a : List ℤ → ℤ) {r : ℤ} (hr : (s : ℤ) ≤ r) (Y : ℤ)
    (m : List ℤ) : ext (s :: t :: σ) a (r :: Y :: m) = 0 := by
  unfold ext; simp [inBox]; intro _ h; omega

/-- A shifted merged entry is one of two original entries. -/
lemma ext_merge_shift (s t : ℕ) (σ : List ℕ) (a : List ℤ → ℤ) {i x : ℤ} (hi0 : 0 ≤ i) (his : i < s)
    (hx0 : 0 ≤ x) (hxs : x < s) (j y : ℤ) (m : List ℤ) :
    ext ((s * t) :: σ) (merge s a) ((i + s * j + (x + s * y)) :: m) =
      ext (s :: t :: σ) a ((i + x) :: (j + y) :: m) +
        ext (s :: t :: σ) a ((i + (x - s)) :: (j + (y + 1)) :: m) := by
  by_cases h : i + x < s
  · rw [show i + s * j + (x + s * y) = (i + x) + s * (j + y) by ring,
      ext_merge s t σ a (by omega) h, ext_lo s t σ a (r := i + (x - s)) (by omega), add_zero]
  · rw [show i + s * j + (x + s * y) = (i + (x - s)) + s * (j + (y + 1)) by ring,
      ext_merge s t σ a (by omega) (by omega), ext_hi s t σ a (r := i + x) (by omega), zero_add]

lemma sum_blocks (G : ℕ → ℤ) (s t : ℕ) :
    ∑ p ∈ range (s * t), G p = ∑ j ∈ range t, ∑ i ∈ range s, G (i + s * j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, show s * (t + 1) = s * t + s by ring, Finset.sum_range_add]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

/-- **The merged correlation.** At `w = x + s y` with `0 ≤ x < s`,
`C'(w, v) = C(x, y, v) + C(x - s, y + 1, v)`. -/
lemma corr_merge (s t : ℕ) (σ : List ℕ) (a : List ℤ → ℤ) {x : ℤ} (hx0 : 0 ≤ x) (hxs : x < s)
    (y : ℤ) (v : List ℤ) :
    corr ((s * t) :: σ) (merge s a) ((x + s * y) :: v) =
      corr (s :: t :: σ) a (x :: y :: v) + corr (s :: t :: σ) a ((x - s) :: (y + 1) :: v) := by
  simp only [corr, boxSum]
  rw [sum_blocks (fun p => boxSum σ (fun l => ext ((s * t) :: σ) (merge s a) ((p : ℤ) :: l) *
    ext ((s * t) :: σ) (merge s a) (vadd ((p : ℤ) :: l) ((x + s * y) :: v)))) s t, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hi hj
  rw [← boxSum_add]
  refine boxSum_congr σ fun l _ => ?_
  simp only [vadd, List.zipWith_cons_cons]
  have e1 : ((i + s * j : ℕ) : ℤ) = (i : ℤ) + s * (j : ℤ) := by push_cast; ring
  rw [e1, ext_merge_shift s t σ a (by omega) (by omega) hx0 hxs, ext_merge s t σ a (by omega)
    (by omega)]
  ring

/-! ### Merging keeps the Barker property -/

lemma ov_out (n : ℕ) {u : ℤ} (h : (n : ℤ) ≤ |u|) : Labs.BarkerArray.ov n u = 0 := by
  unfold Labs.BarkerArray.ov Labs.BarkerArray.ind
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [mem_range] at hi
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rcases abs_cases u with ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega

/-- Neighbouring overlaps: one of `t - |y|`, `t - |y + 1|` is even. -/
lemma ov_adj (t : ℕ) (y : ℤ) : Even (Labs.BarkerArray.ov t y * Labs.BarkerArray.ov t (y + 1)) := by
  by_cases h1 : |y| < t
  · by_cases h2 : |y + 1| < t
    · rw [Labs.BarkerArray.ov_eq t y h1.le, Labs.BarkerArray.ov_eq t (y + 1) h2.le]
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy, abs_of_nonneg (by omega)]
        have := Int.even_mul_succ_self ((t : ℤ) - (y + 1))
        convert this using 1; ring
      · rw [abs_of_neg hy, abs_of_nonpos (by omega)]
        have := Int.even_mul_succ_self ((t : ℤ) + y)
        convert this using 1; ring
    · rw [ov_out t (u := y + 1) (by omega), mul_zero]; exact ⟨0, by ring⟩
  · rw [ov_out t (u := y) (by omega), zero_mul]; exact ⟨0, by ring⟩

lemma length_of_inLag : ∀ (σ : List ℕ) (u : List ℤ), inLag σ u → u.length = σ.length
  | [], [], _ => rfl
  | s :: σ, x :: u, h => by
    simp only [inLag, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [length_of_inLag σ u h.2]
  | [], _ :: _, h => by simp [inLag] at h
  | _ :: _, [], h => by simp [inLag] at h

/-- **Jedwab–Parker.** Listing the `s × t` slices column by column turns an `s × t × ⋯` Barker array
into an `st × ⋯` one. -/
theorem merge_barker {s t : ℕ} {σ : List ℕ} {a : List ℤ → ℤ} (hs : 0 < s)
    (ha : IsBarkerBox (s :: t :: σ) a) : IsBarkerBox ((s * t) :: σ) (merge s a) := by
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  constructor
  · intro l hl
    rcases l with _ | ⟨p, m⟩
    · simp [inBox] at hl
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_mul] at hl
    have hp := Int.emod_add_mul_ediv p s
    have hr0 := Int.emod_nonneg p hs'.ne'
    have hrs := Int.emod_lt_of_pos p hs'
    have hY := (box_iff (t := t) (Y := p / s) hr0 hrs).mp (by rw [hp]; exact ⟨hl.1.1, hl.1.2⟩)
    show a ((p % s) :: (p / s) :: m) = 1 ∨ a ((p % s) :: (p / s) :: m) = -1
    apply ha.1
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hr0, hrs⟩, hY, hl.2⟩
  · intro u hu hne
    rcases u with _ | ⟨w, v⟩
    · simp [inLag] at hu
    simp only [inLag, Bool.and_eq_true, decide_eq_true_eq] at hu
    have hv := length_of_inLag σ v hu.2
    have hp := Int.emod_add_mul_ediv w s
    have hr0 := Int.emod_nonneg w hs'.ne'
    have hrs := Int.emod_lt_of_pos w hs'
    set x := w % s
    set y := w / s
    rw [← hp, corr_merge s t σ a hr0 hrs y v]
    have hl : ∀ z : ℤ, ∀ z', (z :: z' :: v).length = (s :: t :: σ).length := fun _ _ => by simp [hv]
    have hne2 : (x - s) :: (y + 1) :: v ≠ List.replicate (s :: t :: σ).length 0 := by
      simp only [List.length_cons, List.replicate_succ, ne_eq, List.cons.injEq]; omega
    have hne1 : x :: y :: v ≠ List.replicate (s :: t :: σ).length 0 := by
      simp only [List.length_cons, List.replicate_succ, ne_eq, List.cons.injEq]
      rintro ⟨h1, h2, h3⟩
      apply hne
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq]
      exact ⟨by rw [← hp, h1, h2]; ring, h3⟩
    rcases Int.even_mul.mp (ov_adj t y) with h | h
    · rw [barker_zero_of_even ha (hl _ _) hne1 (by
        simp only [ovProd]; exact (h.mul_right _).mul_left _), zero_add]
      exact barker_le ha (hl _ _) hne2
    · rw [barker_zero_of_even ha (hl _ _) hne2 (by
        simp only [ovProd]; exact (h.mul_right _).mul_left _), add_zero]
      exact barker_le ha (hl _ _) hne1

/-! ### Down to two dimensions -/

/-- The two sides left after merging the first two dimensions repeatedly. -/
def lastTwo : ℕ → ℕ → List ℕ → ℕ × ℕ
  | s, t, [] => (s, t)
  | s, t, u :: τ => lastTwo (s * t) u τ

lemma reduce : ∀ (τ : List ℕ) (s t : ℕ) (a : List ℤ → ℤ), 0 < s → (∀ x ∈ t :: τ, 0 < x) →
    IsBarkerBox (s :: t :: τ) a → ∃ b, IsBarkerBox [(lastTwo s t τ).1, (lastTwo s t τ).2] b
  | [], s, t, a, _, _, ha => ⟨a, ha⟩
  | u :: τ, s, t, a, hs, hp, ha => by
    have ht : 0 < t := hp t (by simp)
    exact reduce τ (s * t) u (merge s a) (Nat.mul_pos hs ht)
      (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (merge_barker hs ha)

lemma lastTwo_fst : ∀ (τ : List ℕ) (s t : ℕ), (∀ x ∈ t :: τ, 0 < x) → s ≤ (lastTwo s t τ).1
  | [], s, t, _ => le_rfl
  | u :: τ, s, t, hp => by
    have ht : 0 < t := hp t (by simp)
    exact le_trans (Nat.le_mul_of_pos_right s ht)
      (lastTwo_fst τ (s * t) u fun x hx => hp x (List.mem_cons_of_mem _ hx))

lemma lastTwo_snd : ∀ (τ : List ℕ) (s t : ℕ), (lastTwo s t τ).2 ∈ t :: τ
  | [], s, t => by simp [lastTwo]
  | u :: τ, s, t => List.mem_cons_of_mem _ (lastTwo_snd τ (s * t) u)

lemma E_eq (S T : ℕ) (b : List ℤ → ℤ) (p q : ℤ) :
    Labs.BarkerArray.E S T (fun i j => b [(i : ℤ), (j : ℤ)]) p q = ext [S, T] b [p, q] := by
  unfold Labs.BarkerArray.E ext
  simp only [inBox, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : 0 ≤ p ∧ p < S ∧ 0 ≤ q ∧ q < T
  · rw [if_pos h, if_pos ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩, Int.toNat_of_nonneg h.1,
      Int.toNat_of_nonneg h.2.2.1]
  · rw [if_neg h, if_neg (by tauto)]

lemma to_array {S T : ℕ} {b : List ℤ → ℤ} (hb : IsBarkerBox [S, T] b) :
    Labs.BarkerArray.IsBarkerArray S T (fun i j => b [(i : ℤ), (j : ℤ)]) := by
  constructor
  · intro i hi j hj
    exact hb.1 [(i : ℤ), (j : ℤ)] (by simp [inBox]; omega)
  · intro u v hu hv hne
    have : Labs.BarkerArray.corr S T (fun i j => b [(i : ℤ), (j : ℤ)]) u v = corr [S, T] b [u, v] := by
      simp only [Labs.BarkerArray.corr, corr, boxSum, E_eq, vadd, List.zipWith_cons_cons,
        List.zipWith_nil_left]
    rw [this]
    apply hb.2
    · simp [inLag, hu, hv]
    · simp only [List.length_cons, List.length_nil, List.replicate_succ, List.replicate_zero, ne_eq,
        List.cons.injEq, and_true]
      intro ⟨h1, h2⟩; exact hne (by rw [h1, h2])

/-- **No Barker arrays in three or more dimensions** (Jedwab–Parker, 2007): an array with at least
three sides, all `> 1`, is never a Barker array. -/
theorem no_barker_box {σ : List ℕ} {a : List ℤ → ℤ} (hlen : 3 ≤ σ.length) (hσ : ∀ s ∈ σ, 1 < s) :
    ¬ IsBarkerBox σ a := by
  intro ha
  match σ, hlen, hσ, ha with
  | s :: t :: u :: τ, _, hσ, ha =>
    have hp : ∀ x ∈ t :: u :: τ, 0 < x := fun x hx => by
      have := hσ x (List.mem_cons_of_mem _ hx); omega
    have hs := hσ s (by simp)
    have ht := hσ t (by simp)
    obtain ⟨b, hb⟩ := reduce (u :: τ) s t a (by omega) hp ha
    have h1 : s * t ≤ (lastTwo s t (u :: τ)).1 :=
      lastTwo_fst τ (s * t) u (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    have h2 : 1 < (lastTwo s t (u :: τ)).2 := hσ _ (List.mem_cons_of_mem _ (lastTwo_snd _ s t))
    have h3 : 4 ≤ s * t := by nlinarith
    have := Labs.BarkerArray.barker_array (by omega) h2 (to_array hb)
    omega

/-! ### The energy form -/

/-- The sum of `f` over the lags `|u_k| < s_k`. -/
def lagSum : List ℕ → (List ℤ → ℤ) → ℤ
  | [], f => f []
  | s :: σ, f => ∑ x ∈ Ioo (-(s : ℤ)) s, lagSum σ (fun u => f (x :: u))

/-- The off-peak energy `∑_{u ≠ 0} C(u)²`. -/
def boxEnergy (σ : List ℕ) (a : List ℤ → ℤ) : ℤ :=
  lagSum σ (fun u => if u = List.replicate σ.length 0 then 0 else corr σ a u ^ 2)

/-- The number of nonzero lags whose overlap is odd. -/
def oddLags (σ : List ℕ) : ℤ :=
  lagSum σ (fun u => if u ≠ List.replicate σ.length 0 ∧ Odd (ovProd σ u) then 1 else 0)

lemma lagSum_le (σ : List ℕ) {f g : List ℤ → ℤ} (h : ∀ u, inLag σ u → f u ≤ g u) :
    lagSum σ f ≤ lagSum σ g := by
  induction σ generalizing f g with
  | nil => exact h [] rfl
  | cons s σ ih =>
    refine Finset.sum_le_sum fun x hx => ih fun u hu => h _ ?_
    simp only [mem_Ioo] at hx
    simp only [inLag, Bool.and_eq_true, decide_eq_true_eq, hu, and_true]
    exact abs_lt.mpr hx

/-- If `f ≤ g` on the lags and `f u₀ + c ≤ g u₀` at one lag, the sums differ by at least `c`. -/
lemma lagSum_le_add (σ : List ℕ) {f g : List ℤ → ℤ} (h : ∀ u, inLag σ u → f u ≤ g u) {u₀ : List ℤ}
    (h0 : inLag σ u₀) {c : ℤ} (hc : f u₀ + c ≤ g u₀) : lagSum σ f + c ≤ lagSum σ g := by
  induction σ generalizing f g u₀ with
  | nil =>
    rcases u₀ with _ | ⟨x, u⟩
    · exact hc
    · simp [inLag] at h0
  | cons s σ ih =>
    rcases u₀ with _ | ⟨x, u⟩
    · simp [inLag] at h0
    simp only [inLag, Bool.and_eq_true, decide_eq_true_eq] at h0
    have hx : x ∈ Ioo (-(s : ℤ)) s := by rw [mem_Ioo]; exact abs_lt.mp h0.1
    have hle : ∀ y ∈ Ioo (-(s : ℤ)) s, lagSum σ (fun u => f (y :: u)) ≤ lagSum σ (fun u => g (y :: u)) :=
      fun y hy => lagSum_le σ fun u hu => h _ (by
        simp only [mem_Ioo] at hy
        simp only [inLag, Bool.and_eq_true, decide_eq_true_eq, hu, and_true]; exact abs_lt.mpr hy)
    have hx' := ih (f := fun u => f (x :: u)) (g := fun u => g (x :: u)) (fun u hu => h _ (by
      simp only [inLag, Bool.and_eq_true, decide_eq_true_eq, hu, and_true]; exact h0.1)) h0.2 hc
    simp only [lagSum]
    rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx]
    have := Finset.sum_le_sum fun y (hy : y ∈ (Ioo (-(s : ℤ)) s).erase x) =>
      hle y (Finset.mem_of_mem_erase hy)
    linarith

lemma term_le {σ : List ℕ} {a : List ℤ → ℤ} (hb : IsBinaryBox σ a) {u : List ℤ} (hu : inLag σ u) :
    (if u ≠ List.replicate σ.length 0 ∧ Odd (ovProd σ u) then (1 : ℤ) else 0) ≤
      (if u = List.replicate σ.length 0 then 0 else corr σ a u ^ 2) := by
  have hp := corr_parity hb (length_of_inLag σ u hu)
  by_cases h0 : u = List.replicate σ.length 0
  · simp [h0]
  · rw [if_neg h0]
    by_cases ho : Odd (ovProd σ u)
    · rw [if_pos ⟨h0, ho⟩]
      have : corr σ a u ≠ 0 := by
        intro hc; rw [hc] at hp; obtain ⟨k, hk⟩ := ho; omega
      have := sq_pos_of_ne_zero this
      omega
    · rw [if_neg (by tauto)]; positivity

/-- The energy floor: `E ≥` the number of nonzero lags with odd overlap. -/
theorem oddLags_le_energy {σ : List ℕ} {a : List ℤ → ℤ} (hb : IsBinaryBox σ a) :
    oddLags σ ≤ boxEnergy σ a :=
  lagSum_le σ fun u hu => term_le hb hu

/-- A binary array that is not Barker has energy at least the floor plus three. -/
theorem energy_ge_add_three {σ : List ℕ} {a : List ℤ → ℤ} (hb : IsBinaryBox σ a)
    (hn : ¬ IsBarkerBox σ a) : oddLags σ + 3 ≤ boxEnergy σ a := by
  have : ∃ u, inLag σ u ∧ u ≠ List.replicate σ.length 0 ∧ 1 < |corr σ a u| := by
    by_contra h; push_neg at h; exact hn ⟨hb, h⟩
  obtain ⟨u, hu, h0, h1⟩ := this
  refine lagSum_le_add σ (fun u hu => term_le hb hu) hu ?_
  have hp := corr_parity hb (length_of_inLag σ u hu)
  rw [if_neg h0]
  have h2 : 2 ≤ |corr σ a u| := by omega
  have h4 : 4 ≤ corr σ a u ^ 2 := by nlinarith [sq_abs (corr σ a u), abs_nonneg (corr σ a u)]
  by_cases ho : Odd (ovProd σ u)
  · rw [if_pos ⟨h0, ho⟩]
    have hodd : Odd (corr σ a u) := by
      obtain ⟨k, hk⟩ := ho; obtain ⟨m, hm⟩ := hp; exact ⟨m + k, by omega⟩
    have h3 : 3 ≤ |corr σ a u| := by
      obtain ⟨k, hk⟩ := hodd
      rcases abs_cases (corr σ a u) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    nlinarith [sq_abs (corr σ a u), abs_nonneg (corr σ a u)]
  · rw [if_neg (by tauto)]; linarith

/-- Equality in the floor holds exactly for Barker arrays. -/
theorem energy_eq_iff {σ : List ℕ} {a : List ℤ → ℤ} (hb : IsBinaryBox σ a) :
    boxEnergy σ a = oddLags σ ↔ IsBarkerBox σ a := by
  constructor
  · intro h; by_contra hn; have := energy_ge_add_three hb hn; omega
  · intro ha
    apply le_antisymm _ (oddLags_le_energy hb)
    refine lagSum_le σ fun u hu => ?_
    have hp := corr_parity hb (length_of_inLag σ u hu)
    by_cases h0 : u = List.replicate σ.length 0
    · simp [h0]
    rw [if_neg h0]
    have hle := ha.2 u hu h0
    by_cases ho : Odd (ovProd σ u)
    · rw [if_pos ⟨h0, ho⟩]
      nlinarith [sq_abs (corr σ a u), abs_nonneg (corr σ a u)]
    · rw [if_neg (by tauto)]
      have hev : Even (ovProd σ u) := Int.not_odd_iff_even.mp ho
      rw [barker_zero_of_even ha (length_of_inLag σ u hu) h0 hev]; norm_num

/-- **In three or more dimensions the floor is never reached**: an array with at least three sides,
all `> 1`, has energy at least the number of odd-overlap lags plus three. -/
theorem energy_ge_add_three_of_three {σ : List ℕ} {a : List ℤ → ℤ} (hb : IsBinaryBox σ a)
    (hlen : 3 ≤ σ.length) (hσ : ∀ s ∈ σ, 1 < s) : oddLags σ + 3 ≤ boxEnergy σ a :=
  energy_ge_add_three hb (no_barker_box hlen hσ)

lemma lagSum_congr (σ : List ℕ) {f g : List ℤ → ℤ} (h : ∀ u, inLag σ u → f u = g u) :
    lagSum σ f = lagSum σ g :=
  le_antisymm (lagSum_le σ fun u hu => (h u hu).le) (lagSum_le σ fun u hu => (h u hu).ge)

/-- The overlap `∏ (s_k - |u_k|)`. -/
def overlap : List ℕ → List ℤ → ℤ
  | [], [] => 1
  | s :: σ, x :: u => ((s : ℤ) - |x|) * overlap σ u
  | _, _ => 0

lemma ovProd_eq_overlap : ∀ (σ : List ℕ) (u : List ℤ), inLag σ u → ovProd σ u = overlap σ u
  | [], [], _ => rfl
  | s :: σ, x :: u, h => by
    simp only [inLag, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [ovProd, overlap, Labs.BarkerArray.ov_eq s x h.1.le, ovProd_eq_overlap σ u h.2]
  | [], _ :: _, h => by simp [inLag] at h
  | _ :: _, [], h => by simp [inLag] at h

lemma oddLags_eq (σ : List ℕ) :
    oddLags σ = lagSum σ (fun u => if u ≠ List.replicate σ.length 0 ∧ Odd (overlap σ u) then 1 else 0) :=
  lagSum_congr σ fun u hu => by rw [ovProd_eq_overlap σ u hu]

end Labs.BarkerBox
