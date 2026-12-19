module

public import Labs.Box
public import Labs.Skew

/-
A node of the general search (any length N, no skew symmetry) and the cuts that use only its set signs.

A node of depth m sets the outer signs s_i, i < m or i >= N - m; the free signs are s_i, m <= i < N - m. For every
lag, C_k = cfix_k + sum_j coef_kj s_j + q_k with cfix the set-set products, coef the set-free coefficients and q the
free-free products (`decomp`), |q_k| <= Qc_k (`qff_le`) and |C_k - cfix_k| <= fc_k, the number of terms touching a
free position (`touch_le`). With C_k = N - k (mod 2) (`corr_mod_two`) and C_k + C_{N-k} = N (mod 4) (`pair_mod_four`)
this gives the kernel's per-lag bound `lagLB` (`lagLB_le`). The energy is floor(N/2) mod 4 (`energy_mod_four`), so a
lower bound above `estar4` proves E >= best (`le_of_estar4_lt`). The box certificate of `Labs.Box` applies to the
node (`boxNode`, `box_cut`).
-/

@[expose] public section

open Finset

namespace Labs.Gen

/-- `i` is free at depth `m`: `m <= i < N - m`. -/
def IsFree (N m i : ℕ) : Prop := m ≤ i ∧ i + m < N

instance (N m i : ℕ) : Decidable (IsFree N m i) := by unfold IsFree; infer_instance

/-- The set part: `u_i` at set positions `i < N`, else 0. -/
def Pt (N m : ℕ) (u : ℕ → ℤ) (i : ℕ) : ℤ := if i < N ∧ ¬ IsFree N m i then u i else 0

/-- The free part: `s_i` at free positions, else 0. -/
def Ft (N m : ℕ) (s : ℕ → ℤ) (i : ℕ) : ℤ := if IsFree N m i then s i else 0

/-- The set-set part of lag `k`. -/
def cfix (N m : ℕ) (u : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range (N - k), Pt N m u i * Pt N m u (i + k)

/-- The coefficient of the free sign `s_j` in lag `k`: `u_{j-k} + u_{j+k}` over set positions. -/
def coef (N m : ℕ) (u : ℕ → ℤ) (k j : ℕ) : ℤ := (if k ≤ j then Pt N m u (j - k) else 0) + Pt N m u (j + k)

/-- The free-free part of lag `k`. -/
def qff (N m : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range (N - k), Ft N m s i * Ft N m s (i + k)

/-- The number of free-free products in lag `k`. -/
def Qc (N m k : ℕ) : ℕ := #((range (N - k)).filter (fun i => IsFree N m i ∧ IsFree N m (i + k)))

/-- The number of products in lag `k` touching a free position. -/
def fc (N m k : ℕ) : ℕ := #((range (N - k)).filter (fun i => IsFree N m i ∨ IsFree N m (i + k)))

/-- `s` agrees with the set signs `u` at the node's set positions. -/
def Agree (N m : ℕ) (s u : ℕ → ℤ) : Prop := ∀ i < N, ¬ IsFree N m i → s i = u i

variable {N m : ℕ} {s u : ℕ → ℤ}

lemma split_pos (hA : Agree N m s u) {i : ℕ} (hi : i < N) : s i = Pt N m u i + Ft N m s i := by
  unfold Pt Ft; by_cases h : IsFree N m i <;> simp [h, hi, hA i hi]

/-- **Decomposition of a lag.** `C_k = cfix_k + sum_{j < N} coef_kj F_j + q_k`, `F_j` the free part. -/
theorem decomp (hA : Agree N m s u) {k : ℕ} (hk : k ≤ N) :
    corr N s k = cfix N m u k + ∑ j ∈ range N, coef N m u k j * Ft N m s j + qff N m s k := by
  have e1 : corr N s k = ∑ i ∈ range (N - k), (Pt N m u i + Ft N m s i) * (Pt N m u (i + k) + Ft N m s (i + k)) := by
    unfold corr; apply sum_congr rfl; intro i hi; rw [mem_range] at hi
    rw [← split_pos hA (by omega), ← split_pos hA (by omega)]
  -- the two set-free sums, moved onto the free index j
  have e2 : ∑ i ∈ range (N - k), Pt N m u i * Ft N m s (i + k)
      = ∑ j ∈ range N, (if k ≤ j then Pt N m u (j - k) else 0) * Ft N m s j := by
    have hs := Finset.sum_range_add (fun j => (if k ≤ j then Pt N m u (j - k) else 0) * Ft N m s j) k (N - k)
    rw [show k + (N - k) = N by omega] at hs
    rw [hs]
    have h0 : ∑ x ∈ range k, (if k ≤ x then Pt N m u (x - k) else 0) * Ft N m s x = 0 := by
      apply sum_eq_zero; intro x hx; rw [mem_range] at hx; simp [show ¬ k ≤ x by omega]
    rw [h0, zero_add]; apply sum_congr rfl; intro i _
    simp [show k + i - k = i by omega, add_comm]
  have e3 : ∑ i ∈ range (N - k), Ft N m s i * Pt N m u (i + k) = ∑ j ∈ range N, Pt N m u (j + k) * Ft N m s j := by
    have hs := Finset.sum_range_add (fun j => Pt N m u (j + k) * Ft N m s j) (N - k) k
    rw [show N - k + k = N by omega] at hs
    rw [hs]
    have h0 : ∑ x ∈ range k, Pt N m u (N - k + x + k) * Ft N m s (N - k + x) = 0 := by
      apply sum_eq_zero; intro x _; simp [Pt, show ¬ (N - k + x + k < N) by omega]
    rw [h0, add_zero]; apply sum_congr rfl; intro i _; ring
  unfold cfix qff coef
  rw [e1]
  simp only [add_mul, mul_add, sum_add_distrib]
  rw [e2, e3]
  ring

/-- The free-free part is at most the number of free-free products. -/
theorem qff_le (hs : IsSign N s) (k : ℕ) : |qff N m s k| ≤ Qc N m k := by
  unfold qff Qc
  rw [card_eq_sum_ones, sum_filter]; push_cast
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i hi; rw [mem_range] at hi
  unfold Ft
  by_cases h1 : IsFree N m i <;> by_cases h2 : IsFree N m (i + k) <;> simp [h1, h2]
  rcases hs i (by unfold IsFree at h1; omega) with a | a <;>
    rcases hs (i + k) (by unfold IsFree at h2; omega) with b | b <;> simp [a, b]

/-- `|C_k - cfix_k|` is at most the number of products touching a free position. -/
theorem touch_le (hs : IsSign N s) (hA : Agree N m s u) {k : ℕ} (hk : k ≤ N) :
    |corr N s k - cfix N m u k| ≤ fc N m k := by
  unfold corr cfix fc
  rw [card_eq_sum_ones, sum_filter, ← sum_sub_distrib]; push_cast
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i hi; rw [mem_range] at hi
  have hi1 : i < N := by omega
  have hi2 : i + k < N := by omega
  by_cases h1 : IsFree N m i <;> by_cases h2 : IsFree N m (i + k)
  · simp only [h1, h2, or_self, ite_true]
    simp [Pt, h1, h2]; rcases hs i hi1 with a | a <;> rcases hs (i + k) hi2 with b | b <;> simp [a, b]
  · simp only [h1, h2, true_or, ite_true]
    simp [Pt, h1, h2, hi1, hi2]; rcases hs i hi1 with a | a <;> rcases hs (i + k) hi2 with b | b <;> simp [a, b]
  · simp only [h1, h2, or_true, ite_true]
    simp [Pt, h1, h2, hi1, hi2]; rcases hs i hi1 with a | a <;> rcases hs (i + k) hi2 with b | b <;> simp [a, b]
  · simp only [h1, h2, or_self, ite_false]
    simp [Pt, h1, h2, hi1, hi2, hA i hi1 h1, hA (i + k) hi2 h2]

/-- Each lag is a sum of `N - k` signs: `C_k = N - k (mod 2)`. -/
theorem corr_mod_two (hs : IsSign N s) {k : ℕ} (hk : k ≤ N) : corr N s k % 2 = ((N - k : ℕ) : ℤ) % 2 := by
  unfold corr
  rw [sum_signs_mod_two (N - k) (fun i => s i * s (i + k))]
  intro i hi
  rcases hs i (by omega) with a | a <;> rcases hs (i + k) (by omega) with b | b <;> simp [a, b]

/-- **The pair congruence.** `C_k + C_{N-k} = N (mod 4)` for `k <= N`. -/
theorem pair_mod_four (hs : IsSign N s) {k : ℕ} (hk : k ≤ N) :
    (corr N s k + corr N s (N - k)) % 4 = (N : ℤ) % 4 := by
  -- s_i s_j = s_i + s_j - 1 (mod 4) for signs
  have hprod : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (4 : ℤ) ∣ a * b - (a + b - 1) := by
    intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have hC : ∀ k' ≤ N, (4 : ℤ) ∣ corr N s k' - (∑ i ∈ range (N - k'), (s i + s (i + k')) - ((N - k' : ℕ) : ℤ)) := by
    intro k' hk'
    have : corr N s k' - (∑ i ∈ range (N - k'), (s i + s (i + k')) - ((N - k' : ℕ) : ℤ))
        = ∑ i ∈ range (N - k'), (s i * s (i + k') - (s i + s (i + k') - 1)) := by
      unfold corr; simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [this]; apply dvd_sum; intro i hi; rw [mem_range] at hi
    exact hprod _ _ (hs i (by omega)) (hs (i + k') (by omega))
  have hS1 : ∑ i ∈ range (N - k), s i + ∑ i ∈ range (N - (N - k)), s (i + (N - k)) = ∑ i ∈ range N, s i := by
    rw [show N - (N - k) = k by omega]
    conv_rhs => rw [show N = (N - k) + k by omega, sum_range_add]
    congr 1; apply sum_congr rfl; intro i _; rw [add_comm]
  have hS2 : ∑ i ∈ range (N - k), s (i + k) + ∑ i ∈ range (N - (N - k)), s i = ∑ i ∈ range N, s i := by
    rw [show N - (N - k) = k by omega]
    conv_rhs => rw [show N = k + (N - k) by omega, sum_range_add]
    rw [add_comm]; congr 1; apply sum_congr rfl; intro i _; rw [add_comm]
  have hpar := sum_signs_mod_two N s (fun i hi => hs i hi)
  have h1 := hC k hk
  have h2 := hC (N - k) (by omega)
  simp only [sum_add_distrib] at h1 h2
  have hNk : ((N - k : ℕ) : ℤ) + ((N - (N - k) : ℕ) : ℤ) = N := by push_cast [Nat.cast_sub hk]; omega
  omega

/-- The kernel's per-lag bound (`plain_bound`, and `bz` in the kernel). -/
def lagLB (N m : ℕ) (u : ℕ → ℤ) (k : ℕ) : ℤ :=
  max (max (|cfix N m u k| - fc N m k) (((N - k : ℕ) : ℤ) % 2))
    (if k ≤ m then min (((N : ℤ) - cfix N m u (N - k)) % 4) (4 - ((N : ℤ) - cfix N m u (N - k)) % 4) else 0)

/-- At depth `m` with `2m <= N`, a lag `N - k >= N - m` has set products only. -/
lemma corr_far (hA : Agree N m s u) {k : ℕ} (hkm : k ≤ m) (h2m : 2 * m ≤ N) :
    corr N s (N - k) = cfix N m u (N - k) := by
  unfold corr cfix; apply sum_congr rfl; intro i hi; rw [mem_range] at hi
  have hi1 : ¬ IsFree N m i := by unfold IsFree; omega
  have hi2 : ¬ IsFree N m (i + (N - k)) := by unfold IsFree; omega
  simp [Pt, hi1, hi2, show i < N by omega, show i + (N - k) < N by omega, hA i (by omega) hi1,
    hA (i + (N - k)) (by omega) hi2]

lemma min_class_le (x r : ℤ) (h : x % 4 = r % 4) : min (r % 4) (4 - r % 4) ≤ |x| := by
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] <;> omega

/-- **The per-lag bound.** `lagLB_k <= |C_k|` for every completion of the node. -/
theorem lagLB_le (hs : IsSign N s) (hA : Agree N m s u) (h2m : 2 * m ≤ N) {k : ℕ} (hk : k ≤ N) :
    lagLB N m u k ≤ |corr N s k| := by
  unfold lagLB
  refine max_le (max_le ?_ ?_) ?_
  · have := touch_le hs hA hk
    have := abs_sub_abs_le_abs_sub (cfix N m u k) (corr N s k)
    rw [abs_sub_comm] at this; linarith [abs_sub_comm (corr N s k) (cfix N m u k)]
  · have := corr_mod_two hs hk
    rcases abs_cases (corr N s k) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  · split_ifs with hkm
    · have hp := pair_mod_four hs hk
      rw [corr_far hA hkm h2m] at hp
      exact min_class_le _ _ (by omega)
    · exact abs_nonneg _

lemma sq_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h] <;> omega

lemma sum_odd_count (n : ℕ) : ∑ j ∈ range n, (((j + 1 : ℕ) : ℤ) % 2) = ((n + 1) / 2 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; omega

/-- **The energy modulo 4.** `E = floor(N/2) (mod 4)` for every ±1 sequence of length `N`. -/
theorem energy_mod_four (hs : IsSign N s) : energy N s % 4 = ((N / 2 : ℕ) : ℤ) % 4 := by
  unfold energy
  rw [Finset.sum_int_mod]
  have h : ∀ k ∈ range (N - 1), corr N s (k + 1) ^ 2 % 4 = ((N - (k + 1) : ℕ) : ℤ) % 2 := by
    intro k hk; rw [mem_range] at hk; rw [sq_mod_four, corr_mod_two hs (by omega)]
  rw [sum_congr rfl h]
  have hr : ∑ k ∈ range (N - 1), ((N - (k + 1) : ℕ) : ℤ) % 2 = ∑ j ∈ range (N - 1), (((j + 1 : ℕ) : ℤ) % 2) := by
    rw [← sum_range_reflect]; apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    congr 2; omega
  rw [hr, sum_odd_count]
  congr 2
  omega

/-- The largest energy below `best` of the residue `floor(N/2) mod 4` (`estar_of` in the code). -/
def estar4 (N : ℕ) (best : ℤ) : ℤ := (best - 1) - ((best - 1 - (((N / 2 : ℕ) : ℤ) % 4)) % 4)

/-- **The cut rule.** A ±1 sequence whose energy exceeds `estar4 N best` has energy at least `best`. -/
theorem le_of_estar4_lt (hs : IsSign N s) {best : ℤ} (h : estar4 N best < energy N s) : best ≤ energy N s := by
  have := energy_mod_four hs
  unfold estar4 at h
  omega

/-! The box certificate on a general node. -/

/-- The free positions of the node, as an index type. -/
abbrev FreeIdx (N m : ℕ) := {j : Fin N // IsFree N m j.val}

/-- The box node of `Labs.Box` built from the set signs: lags `t + 1`, `t < N - 1`; affine part `cfix + coef . y`;
free-free bound `Qc`; per-lag bound `b`. -/
noncomputable def boxNode (N m : ℕ) (u : ℕ → ℤ) (b : Fin (N - 1) → ℝ) : Node (Fin (N - 1)) (FreeIdx N m) where
  xc t := cfix N m u (t.val + 1)
  A t j := coef N m u (t.val + 1) j.val.val
  Q t := Qc N m (t.val + 1)
  b := b

lemma free_sum (k : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range N, f j * Ft N m s j = ∑ j : FreeIdx N m, f j.val.val * s j.val.val := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => f j * Ft N m s j)]
  unfold Ft
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) _)

/-- The completion of `boxNode` given by a ±1 sequence agreeing with the set signs, when `b` is a valid per-lag
bound. -/
noncomputable def completionOf (hs : IsSign N s) (hA : Agree N m s u) {b : Fin (N - 1) → ℝ}
    (hb : ∀ t : Fin (N - 1), b t ≤ |(corr N s (t.val + 1) : ℝ)|) : (boxNode N m u b).Completion where
  s j := s j.val.val
  C t := corr N s (t.val + 1)
  hs j := by rcases hs j.val.val j.val.isLt with h | h <;> simp [h]
  hq t := by
    have hd := decomp hA (k := t.val + 1) (by omega)
    have hf := free_sum (N := N) (s := s) (m := m) (t.val + 1) (fun j => coef N m u (t.val + 1) j)
    have hq := qff_le (m := m) hs (t.val + 1)
    simp only [boxNode, Node.x]
    have : (corr N s (t.val + 1) : ℝ) - ((cfix N m u (t.val + 1) : ℝ) +
        ∑ j : FreeIdx N m, (coef N m u (t.val + 1) j.val.val : ℝ) * (s j.val.val : ℝ)) = (qff N m s (t.val + 1) : ℝ) := by
      rw [hf] at hd; rw [hd]; push_cast; ring
    rw [this]; exact_mod_cast hq
  hb := hb

lemma energy_eq_sum (s : ℕ → ℤ) : (energy N s : ℝ) = ∑ t : Fin (N - 1), ((corr N s (t.val + 1) : ℝ)) ^ 2 := by
  unfold energy; push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun k => ((corr N s (k + 1) : ℝ)) ^ 2)]

/-- **The box certificate at a general node.** For any `y` and multipliers `lambda`, and any per-lag bound `b >= 0`
valid for the completion, the box value less the Fenchel-Young slacks is at most the energy. -/
theorem box_cert (hs : IsSign N s) (hA : Agree N m s u) {b : Fin (N - 1) → ℝ} (hb0 : ∀ t, 0 ≤ b t)
    (hb : ∀ t : Fin (N - 1), b t ≤ |(corr N s (t.val + 1) : ℝ)|) (y : FreeIdx N m → ℝ) (lam : Fin (N - 1) → ℝ) :
    (boxNode N m u b).fw y lam - ∑ t, fySlack ((boxNode N m u b).Q t) ((boxNode N m u b).b t)
      ((boxNode N m u b).x y t) (lam t) ≤ energy N s := by
  rw [energy_eq_sum]
  exact (boxNode N m u b).fw_certificate hb0 y lam (completionOf hs hA hb)

/-- The kernel's per-lag bound is a valid `b` (as reals). -/
lemma lagLB_valid (hs : IsSign N s) (hA : Agree N m s u) (h2m : 2 * m ≤ N) (t : Fin (N - 1)) :
    ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ) ≤ |(corr N s (t.val + 1) : ℝ)| := by
  have := lagLB_le hs hA h2m (k := t.val + 1) (by omega)
  have h0 := abs_nonneg (corr N s (t.val + 1))
  rw [← Int.cast_abs]; exact_mod_cast max_le this h0

/-- **Box cut.** If the value `v` the kernel compares is within `err` of the box certificate (any `y`, `lambda`, the
kernel's per-lag bound) and `v - err > estar4 N best`, every completion of the node has energy at least `best`. -/
theorem box_cut (hs : IsSign N s) (hA : Agree N m s u) (h2m : 2 * m ≤ N) (y : FreeIdx N m → ℝ)
    (lam : Fin (N - 1) → ℝ) {best : ℤ} {v err : ℝ}
    (herr : |v - ((boxNode N m u (fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))).fw y lam -
      ∑ t, fySlack ((boxNode N m u (fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))).Q t)
        ((boxNode N m u (fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))).b t)
        ((boxNode N m u (fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))).x y t) (lam t))| ≤ err)
    (hv : (estar4 N best : ℝ) < v - err) : best ≤ energy N s := by
  have hc := box_cert hs hA (b := fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))
    (fun t => by exact_mod_cast le_max_right _ _) (lagLB_valid hs hA h2m) y lam
  have h1 := (abs_le.mp herr).2
  apply le_of_estar4_lt hs
  have : (estar4 N best : ℝ) < energy N s := by linarith
  exact_mod_cast this

end Labs.Gen
