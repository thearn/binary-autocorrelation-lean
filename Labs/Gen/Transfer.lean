module

public import Labs.Transfer
public import Labs.Gen.Node

/-
The transfer certificate (`Labs.PNode.mb_certificate`) on a general node: lag `t + 1`'s free-free products are the
pairs of free positions `(i, i + t + 1)` (`pairs`), whose sum is `qff` (`pairs_sum`) and whose number is `Qc`
(`pairs_card`). `mb_cut` is the kernel's cut with the transfer, in the form of `box_cut`.
-/

@[expose] public section

open Finset

namespace Labs.Gen

variable {N m : ℕ} {s u : ℕ → ℤ}

/-- The free-free products of lag `k`: pairs of free positions `(i, i + k)`. -/
def pairs (N m k : ℕ) : Finset (FreeIdx N m × FreeIdx N m) :=
  univ.filter (fun e => e.2.val.val = e.1.val.val + k)

/-- The general node with its product lists. -/
noncomputable def pnode (N m : ℕ) (u : ℕ → ℤ) (b : Fin (N - 1) → ℝ) : PNode (Fin (N - 1)) (FreeIdx N m) where
  xc t := cfix N m u (t.val + 1)
  A t j := coef N m u (t.val + 1) j.val.val
  E t := pairs N m (t.val + 1)
  b := b

lemma pairs_inner (f : ℕ → ℤ) (k : ℕ) (a : FreeIdx N m) :
    ∑ e ∈ (pairs N m k).filter (fun e => e.1 = a), f e.2.val.val = f (a.val.val + k) * (if IsFree N m (a.val.val + k) ∧ a.val.val + k < N then 1 else 0) := by
  by_cases h : IsFree N m (a.val.val + k) ∧ a.val.val + k < N
  · have : (pairs N m k).filter (fun e => e.1 = a) = {(a, ⟨⟨a.val.val + k, h.2⟩, h.1⟩)} := by
      ext ⟨x, y⟩; simp only [pairs, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩; refine ⟨rfl, ?_⟩; apply Subtype.ext; apply Fin.ext; simp [h1]
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rw [this, sum_singleton]; simp [h]
  · have : (pairs N m k).filter (fun e => e.1 = a) = ∅ := by
      ext ⟨x, y⟩; simp only [pairs, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2; subst h2; exact h ⟨by rw [← h1]; exact y.property, by rw [← h1]; exact y.val.isLt⟩
    rw [this, sum_empty]; simp [h]

/-- The products of lag `k` sum to the free-free part `qff`. -/
theorem pairs_sum (k : ℕ) (hk : k ≤ N) :
    ∑ e ∈ pairs N m k, s e.1.val.val * s e.2.val.val = qff N m s k := by
  rw [← sum_fiberwise (pairs N m k) (fun e => e.1) (fun e => s e.1.val.val * s e.2.val.val)]
  have h1 : ∀ a : FreeIdx N m, ∑ e ∈ (pairs N m k).filter (fun e => e.1 = a), s e.1.val.val * s e.2.val.val
      = s a.val.val * Ft N m s (a.val.val + k) := by
    intro a
    rw [sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2]), ← mul_sum, pairs_inner (fun i => s i) k a]
    congr 1; unfold Ft
    by_cases h : IsFree N m (a.val.val + k)
    · have : a.val.val + k < N := by unfold IsFree at h; omega
      simp [h, this]
    · simp [h]
  rw [sum_congr rfl (fun a _ => h1 a)]
  have h2 := free_sum (N := N) (m := m) (s := s) k (fun i => Ft N m s (i + k))
  rw [show (∑ a : FreeIdx N m, s a.val.val * Ft N m s (a.val.val + k))
      = ∑ j : FreeIdx N m, Ft N m s (j.val.val + k) * s j.val.val from sum_congr rfl (fun _ _ => mul_comm _ _), ← h2]
  unfold qff
  have hs := Finset.sum_range_add (fun j => Ft N m s (j + k) * Ft N m s j) (N - k) k
  rw [show N - k + k = N by omega] at hs
  rw [hs]
  have h0 : ∑ x ∈ range k, Ft N m s (N - k + x + k) * Ft N m s (N - k + x) = 0 := by
    apply sum_eq_zero; intro x _; simp [Ft, IsFree, show ¬ (N - k + x + k + m < N) by omega]
  rw [h0, add_zero]; apply sum_congr rfl; intro i _; ring

/-- The completion of `pnode` given by a ±1 sequence agreeing with the set signs, when `b` is a valid bound. -/
noncomputable def pcompletion (hs : IsSign N s) (hA : Agree N m s u) {b : Fin (N - 1) → ℝ}
    (hb : ∀ t : Fin (N - 1), b t ≤ |(corr N s (t.val + 1) : ℝ)|) : (pnode N m u b).Completion where
  s j := s j.val.val
  C t := corr N s (t.val + 1)
  hs j := by rcases hs j.val.val j.val.isLt with h | h <;> simp [h]
  hC t := by
    have hd := decomp (N := N) (k := t.val + 1) hA (show t.val + 1 ≤ N by have := t.isLt; omega)
    have hf := free_sum (N := N) (s := s) (m := m) (t.val + 1) (fun j => coef N m u (t.val + 1) j)
    have hp := pairs_sum (N := N) (m := m) (s := s) (t.val + 1) (by have := t.isLt; omega)
    rw [hf, ← hp] at hd
    simp only [pnode]; rw [hd]; push_cast; ring
  hb := hb

/-- **The transfer certificate at a general node.** For any multipliers and any transfer within them, and any
per-lag bound `b >= 0` valid for the completion, `mbDual` is at most the energy. -/
theorem mb_cert (hs : IsSign N s) (hA : Agree N m s u) {b : Fin (N - 1) → ℝ} (hb0 : ∀ t, 0 ≤ b t)
    (hb : ∀ t : Fin (N - 1), b t ≤ |(corr N s (t.val + 1) : ℝ)|) (lam : Fin (N - 1) → ℝ)
    (nu : Fin (N - 1) → FreeIdx N m × FreeIdx N m → ℝ)
    (hnu : ∀ t, ∀ e ∈ pairs N m (t.val + 1), |nu t e| ≤ |lam t|) :
    (pnode N m u b).mbDual lam nu ≤ energy N s := by
  rw [energy_eq_sum]
  exact (pnode N m u b).mb_certificate hb0 lam nu hnu (pcompletion hs hA hb)

/-- The number of products of lag `k` is `Qc`. -/
theorem pairs_card (k : ℕ) (hk : k ≤ N) : (#(pairs N m k) : ℕ) = Qc N m k := by
  have h := pairs_sum (N := N) (m := m) (s := fun _ => 1) k hk
  simp only [mul_one, sum_const, nsmul_eq_mul, mul_one] at h
  unfold qff Ft at h; unfold Qc
  rw [← Int.natCast_inj, h, card_eq_sum_ones, sum_filter]; push_cast
  apply sum_congr rfl; intro i _; split_ifs <;> simp_all

/-- **Transfer cut.** If the kernel's value `v` is within `err` of the transfer certificate (any multipliers, any
transfer within them, the kernel's per-lag bound) and `v - err > estar4 N best`, every completion has energy at least
`best`. -/
theorem mb_cut (hs : IsSign N s) (hA : Agree N m s u) (h2m : 2 * m ≤ N) (lam : Fin (N - 1) → ℝ)
    (nu : Fin (N - 1) → FreeIdx N m × FreeIdx N m → ℝ)
    (hnu : ∀ t, ∀ e ∈ pairs N m (t.val + 1), |nu t e| ≤ |lam t|) {best : ℤ} {v err : ℝ}
    (herr : |v - (pnode N m u (fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))).mbDual lam nu| ≤ err)
    (hv : (estar4 N best : ℝ) < v - err) : best ≤ energy N s := by
  have hc := mb_cert hs hA (b := fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))
    (fun t => by exact_mod_cast le_max_right _ _) (lagLB_valid hs hA h2m) lam nu hnu
  have h1 := (abs_le.mp herr).2
  apply le_of_estar4_lt hs
  have : (estar4 N best : ℝ) < energy N s := by linarith
  exact_mod_cast this

end Labs.Gen
