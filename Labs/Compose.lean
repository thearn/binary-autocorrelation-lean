module

public import Labs.Cut
public import Labs.Decomp
public import Labs.Chain

/-
The cut, end to end: from the node's set values to "no completion of the node beats the incumbent".

The kernel sees a node only through the signs at its set positions (a prefix and its mirror). `nodeOf` builds the box
model of `Labs.Box` from those values u alone: x_t(y) = c0 + sv + sum_j a_tj y_j with the coefficients of
`Labs.Decomp`. `completion_of` shows that every skew-symmetric sign sequence agreeing with u at the set positions is a
completion of that node (`Labs.Decomp.decomp` gives `hq`), so `subtree_cut` applies one certificate to the whole
subtree. The chain term b is an input here, with the hypothesis that it bounds |C_t| below for every such sequence;
`Labs.Chain` proves this for the kernel's chain term.
-/

@[expose] public section

open Finset

namespace Labs

/-- The sequence on integer indices (`s i` for `i >= 0`). -/
def toZ (s : ℕ → ℤ) : ℤ → ℤ := fun i => s i.toNat

lemma toZ_sign {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) {i : ℤ} (h : Decomp.inR c i) :
    toZ s i = 1 ∨ toZ s i = -1 := by
  unfold Decomp.inR at h; exact hs i.toNat (by omega)

/-- Skew symmetry in the mirror form of `Labs.Decomp`. -/
lemma toZ_skew {c : ℕ} {s : ℕ → ℤ} (hk : IsSkew c s) {i : ℤ} (h : Decomp.inR c i) :
    toZ s (2 * c - i) = Decomp.mu c i * toZ s i := by
  unfold Decomp.inR at h
  unfold toZ Decomp.mu
  have hi : (2 * (c : ℤ) - i).toNat = 2 * c - i.toNat := by omega
  rw [hi, skew_reflect hk (by omega), neg_one_pow_eq_ite]
  congr 1
  by_cases he : Even (c + i.toNat)
  · rw [if_pos he, if_pos]; obtain ⟨r, hr⟩ := he; omega
  · rw [if_neg he, if_neg]; intro h2; apply he; exact ⟨(c + i.toNat) / 2, by omega⟩

/-- The lag on integer indices is the lag of `Labs.Skew`. -/
lemma corrZ_eq {c : ℕ} (s : ℕ → ℤ) (k : ℕ) (hk : k ≤ 2 * c) :
    Decomp.corrZ c (toZ s) k = corr (2 * c + 1) s k := by
  unfold Decomp.corrZ corr toZ
  apply sum_nbij' (fun i : ℤ => i.toNat) (fun i : ℕ => (i : ℤ))
  · intro i hi; simp only [mem_Ico, mem_range, coe_range, coe_Ico, Set.mem_Ico, Set.mem_Iio] at hi ⊢; omega
  · intro i hi; simp only [mem_Ico, mem_range, coe_range, coe_Ico, Set.mem_Ico, Set.mem_Iio] at hi ⊢; omega
  · intro i hi; simp only [mem_Ico, mem_range, coe_range, coe_Ico, Set.mem_Ico, Set.mem_Iio] at hi ⊢; omega
  · intro i _; simp
  · intro i hi; simp only [mem_Ico, mem_range, coe_range, coe_Ico, Set.mem_Ico, Set.mem_Iio] at hi
    congr 2; omega

/-- The free signs of a node of depth `mm`: positions `mm .. c`. -/
abbrev FreeIdx (c mm : ℕ) := {j : ℤ // j ∈ Icc (mm : ℤ) c}

/-- The box model of the node whose set positions carry the values `u` (any sequence: only its values at set
positions are read), with chain terms `b`; lag `t` is `k = 2t + 2`. -/
noncomputable def nodeOf (c mm : ℕ) (u : ℤ → ℤ) (b : Fin c → ℝ) : Node (Fin c) (FreeIdx c mm) where
  xc t := (Decomp.c0 c mm u (2 * t + 2) + Decomp.sv c mm (2 * t + 2) : ℤ)
  A t j := (Decomp.coef c mm u (2 * t + 2) j : ℤ)
  Q t := (Decomp.Qb c mm (2 * t + 2) : ℤ)
  b := b

lemma P_congr {c mm : ℕ} {u v : ℤ → ℤ} (h : ∀ i, Decomp.inR c i → ¬ Decomp.free c mm i → v i = u i) (i : ℤ) :
    Decomp.P c mm v i = Decomp.P c mm u i := by
  unfold Decomp.P; split_ifs with hi
  · exact h i hi.1 hi.2
  · rfl

/-- Every skew-symmetric sign sequence that agrees with `u` at the set positions, and whose lags the chain terms
bound below, is a completion of `nodeOf c mm u b`, with `C_t = C_{2t+2}`. -/
noncomputable def completion_of {c mm : ℕ} (hmc : mm ≤ c) {u : ℤ → ℤ} {b : Fin c → ℝ} {s : ℕ → ℤ}
    (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s)
    (hu : ∀ i, Decomp.inR c i → ¬ Decomp.free c mm i → toZ s i = u i)
    (hb : ∀ t : Fin c, b t ≤ |(corr (2 * c + 1) s (2 * t + 2) : ℝ)|) : (nodeOf c mm u b).Completion where
  s j := (toZ s j.1 : ℝ)
  C t := (corr (2 * c + 1) s (2 * t + 2) : ℝ)
  hs j := by
    have hj := j.2; simp only [mem_Icc] at hj
    rcases toZ_sign hs (i := j.1) (by unfold Decomp.inR; omega) with h | h <;> simp [h]
  hq t := by
    have hd := Decomp.decomp (c := (c : ℤ)) (mm := (mm : ℤ)) (s := toZ s) (by omega) (by omega)
      (fun i hi => toZ_sign hs hi) (fun i hi => toZ_skew hk hi) (k := 2 * (t : ℤ) + 2) (by omega)
      (by have := t.2; omega) (by omega)
    have hP : ∀ i, Decomp.P c mm (toZ s) i = Decomp.P c mm u i := P_congr hu
    have hc0 : Decomp.c0 c mm (toZ s) (2 * t + 2) = Decomp.c0 c mm u (2 * t + 2) := by
      unfold Decomp.c0; simp only [hP]
    have hcoef : ∀ j, Decomp.coef c mm (toZ s) (2 * t + 2) j = Decomp.coef c mm u (2 * t + 2) j := by
      intro j; unfold Decomp.coef; simp only [hP]
    have hcz : Decomp.corrZ c (toZ s) (2 * (t : ℤ) + 2) = corr (2 * c + 1) s (2 * t + 2) := by
      have := corrZ_eq (c := c) s (2 * t + 2) (by have := t.2; omega); push_cast at this; exact this
    rw [hc0, hcz] at hd
    simp only [hcoef] at hd
    unfold Node.x nodeOf
    rw [show ∑ j : FreeIdx c mm, ((Decomp.coef c mm u (2 * ↑↑t + 2) ↑j : ℤ) : ℝ) * (toZ s ↑j : ℝ)
        = ((∑ j ∈ Icc (mm : ℤ) c, Decomp.coef c mm u (2 * ↑↑t + 2) j * toZ s j : ℤ) : ℝ) by
      push_cast; exact sum_coe_sort (Icc (mm : ℤ) c) (fun j => (Decomp.coef c mm u (2 * ↑↑t + 2) j : ℝ) * (toZ s j : ℝ))]
    push_cast at hd ⊢
    exact_mod_cast hd
  hb := hb

/-- **The cut for a whole subtree.** Let `u` carry the set signs of a node of depth `mm <= c`, `b` its chain terms,
and `v` the kernel's value at any `y`, `lambda`, within `err` of the certificate of `nodeOf c mm u b`. If
`v - err > estar best c`, then every skew-symmetric sign sequence of length `2c + 1` that agrees with `u` at the set
positions (and whose even lags the chain terms bound below) has energy at least `best`. -/
theorem subtree_cut {c mm : ℕ} (hmc : mm ≤ c) (u : ℤ → ℤ) (b : Fin c → ℝ) (hb0 : ∀ t, 0 ≤ b t)
    (y : FreeIdx c mm → ℝ) (lam : Fin c → ℝ) (best : ℤ) (v err : ℝ)
    (hv : |v - ((nodeOf c mm u b).fw y lam
        - ∑ t, fySlack ((nodeOf c mm u b).Q t) ((nodeOf c mm u b).b t) ((nodeOf c mm u b).x y t) (lam t))| ≤ err)
    (hcut : (estar best c : ℝ) < v - err)
    (s : ℕ → ℤ) (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s)
    (hu : ∀ i, Decomp.inR c i → ¬ Decomp.free c mm i → toZ s i = u i)
    (hb : ∀ t : Fin c, b t ≤ |(corr (2 * c + 1) s (2 * t + 2) : ℝ)|) :
    best ≤ energy (2 * c + 1) s :=
  node_cut_err hs hk (nodeOf c mm u b) hb0 (completion_of hmc hs hk hu hb) (fun t => rfl) y lam best v err hv hcut

/-- The kernel's chain terms of the node with set values `u`, lag `t` being `k = 2t + 2`. -/
noncomputable def chainTerms (c mm : ℕ) (u : ℤ → ℤ) : Fin c → ℝ :=
  fun t => (Decomp.chainTerm c mm u (2 * t + 2) : ℝ)

lemma chainTerms_le {c mm : ℕ} (hmc : mm ≤ c) {u : ℤ → ℤ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s)
    (hk : IsSkew c s) (hu : ∀ i, Decomp.inR c i → ¬ Decomp.free c mm i → toZ s i = u i) (t : Fin c) :
    chainTerms c mm u t ≤ |(corr (2 * c + 1) s (2 * t + 2) : ℝ)| := by
  have ht := t.2
  have hcz : Decomp.corrZ c (toZ s) (2 * (t : ℤ) + 2) = corr (2 * c + 1) s (2 * t + 2) := by
    have := corrZ_eq (c := c) s (2 * t + 2) (by omega); push_cast at this; exact this
  have h4 := corr_even_mod_four hs hk (k := 2 * t + 2) ⟨t + 1, by ring⟩ (by omega)
  have := Decomp.chainTerm_le (c := c) (mm := mm) (toZ s) u (by omega) (by omega)
    (fun i hi => toZ_sign hs hi) hu (k := 2 * (t : ℤ) + 2) (by omega) (by omega) (by rw [hcz]; push_cast at h4 ⊢; exact h4)
  rw [hcz] at this
  unfold chainTerms
  rw [← Int.cast_abs]; exact_mod_cast this

/-- **The kernel's cut for a whole subtree.** Let `u` carry the set signs of a node of depth `mm <= c`, with the
kernel's chain terms, and `v` the kernel's value at any `y`, `lambda`, within `err` of the certificate. If
`v - err > estar best c`, every skew-symmetric sign sequence of length `2c + 1` agreeing with `u` at the set positions
has energy at least `best`. The same holds for the cheap test `sum_t b_t^2 >= best` (`subtree_chain_cut`). -/
theorem subtree_cut_kernel {c mm : ℕ} (hmc : mm ≤ c) (u : ℤ → ℤ)
    (y : FreeIdx c mm → ℝ) (lam : Fin c → ℝ) (best : ℤ) (v err : ℝ)
    (hv : |v - ((nodeOf c mm u (chainTerms c mm u)).fw y lam
        - ∑ t, fySlack ((nodeOf c mm u (chainTerms c mm u)).Q t) ((nodeOf c mm u (chainTerms c mm u)).b t)
            ((nodeOf c mm u (chainTerms c mm u)).x y t) (lam t))| ≤ err)
    (hcut : (estar best c : ℝ) < v - err)
    (s : ℕ → ℤ) (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s)
    (hu : ∀ i, Decomp.inR c i → ¬ Decomp.free c mm i → toZ s i = u i) :
    best ≤ energy (2 * c + 1) s :=
  subtree_cut hmc u _ (fun t => by unfold chainTerms; exact_mod_cast (Decomp.lagterm_pos _ _ _).le)
    y lam best v err hv hcut s hs hk hu (chainTerms_le hmc hs hk hu)

/-- **The cheap test.** If the chain terms alone give `sum_t b_t^2 >= best`, every skew-symmetric sign sequence
agreeing with `u` at the set positions has energy at least `best` (the kernel's `E >= best` test, and at a leaf, where
the chain term is the exact |C_k|, its energy check). -/
theorem subtree_chain_cut {c mm : ℕ} (hmc : mm ≤ c) (u : ℤ → ℤ) (best : ℤ)
    (hcut : (best : ℝ) ≤ ∑ t, chainTerms c mm u t ^ 2)
    (s : ℕ → ℤ) (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s)
    (hu : ∀ i, Decomp.inR c i → ¬ Decomp.free c mm i → toZ s i = u i) :
    best ≤ energy (2 * c + 1) s := by
  have hE : (energy (2 * c + 1) s : ℝ) = ∑ t : Fin c, (corr (2 * c + 1) s (2 * t + 2) : ℝ) ^ 2 := by
    rw [energy_eq_even hk, ← Fin.sum_univ_eq_sum_range (fun t => corr (2 * c + 1) s (2 * t + 2) ^ 2)]
    push_cast; rfl
  have : ∑ t, chainTerms c mm u t ^ 2 ≤ ∑ t : Fin c, (corr (2 * c + 1) s (2 * t + 2) : ℝ) ^ 2 :=
    sum_le_sum fun t _ => by
      rw [← sq_abs ((corr (2 * c + 1) s (2 * t + 2) : ℝ))]
      exact pow_le_pow_left₀ (by unfold chainTerms; exact_mod_cast (Decomp.lagterm_pos _ _ _).le)
        (chainTerms_le hmc hs hk hu t) 2
  exact_mod_cast (show (best : ℝ) ≤ energy (2 * c + 1) s by rw [hE]; linarith)

/-- One lag of a completion: the simple range `|C - c0| <= f`, oddness and `C = N (mod 4)`, in the ℕ indexing. -/
lemma simple_lag {c mm : ℕ} (hmc : mm ≤ c) {u : ℤ → ℤ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s)
    (hu : ∀ i, Decomp.inR c i → ¬ Decomp.free c mm i → toZ s i = u i) (t : Fin c) :
    |corr (2 * c + 1) s (2 * t + 2) - Decomp.c0 c mm u (2 * t + 2)| ≤ Decomp.nTouch c mm (2 * t + 2) ∧
    corr (2 * c + 1) s (2 * t + 2) % 2 = 1 ∧ corr (2 * c + 1) s (2 * t + 2) % 4 = (2 * c + 1 : ℤ) % 4 := by
  have ht := t.2
  have hcz : Decomp.corrZ c (toZ s) (2 * (t : ℤ) + 2) = corr (2 * c + 1) s (2 * t + 2) := by
    have := corrZ_eq (c := c) s (2 * t + 2) (by omega); push_cast at this; exact this
  have h4 := corr_even_mod_four hs hk (k := 2 * t + 2) ⟨t + 1, by ring⟩ (by omega)
  have hr := (Decomp.simple_range (c := c) (mm := mm) (toZ s) u (by omega) (fun i hi => toZ_sign hs hi) hu
    (k := 2 * (t : ℤ) + 2) (by omega)).1
  rw [hcz] at hr
  push_cast at h4
  exact ⟨hr, by omega, h4⟩

/-- **The frontier's test** (skew_bb.c): if `sum_t max(|c0_t| - f_t, 1)^2 >= best`, every skew-symmetric sign
sequence agreeing with `u` at the set positions has energy at least `best`. -/
theorem subtree_frontier_cut {c mm : ℕ} (hmc : mm ≤ c) (u : ℤ → ℤ) (best : ℤ)
    (hcut : best ≤ ∑ t : Fin c, max (|Decomp.c0 c mm u (2 * t + 2)| - Decomp.nTouch c mm (2 * t + 2)) 1 ^ 2)
    (s : ℕ → ℤ) (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s)
    (hu : ∀ i, Decomp.inR c i → ¬ Decomp.free c mm i → toZ s i = u i) :
    best ≤ energy (2 * c + 1) s := by
  rw [energy_eq_even hk, ← Fin.sum_univ_eq_sum_range (fun t => corr (2 * c + 1) s (2 * t + 2) ^ 2)]
  refine le_trans hcut (sum_le_sum fun t _ => ?_)
  obtain ⟨hr, hodd, _⟩ := simple_lag hmc hs hk hu t
  rw [← sq_abs (corr (2 * c + 1) s (2 * t + 2))]
  exact pow_le_pow_left₀ (le_trans (by norm_num) (le_max_right _ _)) (Decomp.frontier_term_le hr hodd) 2

/-- **The deepen pass's test** (skew_bits.deepen): if `sum_t deepenTerm^2 >= best`, every skew-symmetric sign
sequence agreeing with `u` at the set positions has energy at least `best`. -/
theorem subtree_deepen_cut {c mm : ℕ} (hmc : mm ≤ c) (u : ℤ → ℤ) (best : ℤ)
    (hcut : best ≤ ∑ t : Fin c,
      Decomp.deepenTerm (Decomp.c0 c mm u (2 * t + 2)) (Decomp.nTouch c mm (2 * t + 2)) (2 * c + 1) ^ 2)
    (s : ℕ → ℤ) (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s)
    (hu : ∀ i, Decomp.inR c i → ¬ Decomp.free c mm i → toZ s i = u i) :
    best ≤ energy (2 * c + 1) s := by
  rw [energy_eq_even hk, ← Fin.sum_univ_eq_sum_range (fun t => corr (2 * c + 1) s (2 * t + 2) ^ 2)]
  refine le_trans hcut (sum_le_sum fun t _ => ?_)
  obtain ⟨hr, hodd, h4⟩ := simple_lag hmc hs hk hu t
  have hle := Decomp.deepenTerm_le (r := 2 * c + 1) hr (by rw [h4]) hodd
  have hpos : 0 ≤ Decomp.deepenTerm (Decomp.c0 c mm u (2 * t + 2)) (Decomp.nTouch c mm (2 * t + 2)) (2 * c + 1) := by
    unfold Decomp.deepenTerm; split_ifs <;> omega
  rw [← sq_abs (corr (2 * c + 1) s (2 * t + 2))]
  exact pow_le_pow_left₀ hpos hle 2

end Labs
