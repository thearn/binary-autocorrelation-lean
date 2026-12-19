module

public import Labs.Legendre

/-!
# m-sequences: `C_k + C_{N-k} = -1`

For a finite field `F` of characteristic `2` with `N + 1` elements and a generator `α` of `Fˣ`, the
m-sequence `s_i = (-1)^{tr(α^i)}` has periodic autocorrelation `-1` at every nonzero lag: `s_i s_{i+k}` is
the character `ψ(x) = (-1)^{tr x}` at `α^i (1 + α^k)`, and `i ↦ α^i (1 + α^k)` runs over `Fˣ`, where the
nontrivial character sums to `-ψ(0) = -1`.
-/

@[expose] public section

open Finset

namespace Labs.MSequence

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod (ringChar F)) F]

lemma zmod_two_add (q : ℕ) (hq : q = 2) (a b : ZMod q) : a + b = 0 ↔ (a = 0 ↔ b = 0) := by
  subst hq; revert a b; decide

/-- The sign `(-1)^{tr x}` of the absolute trace. -/
noncomputable def sgnTr (x : F) : ℤ := if Algebra.trace (ZMod (ringChar F)) F x = 0 then 1 else -1

/-- The sign of the trace as an additive character. -/
noncomputable def psi (h2 : ringChar F = 2) : AddChar F ℤ where
  toFun := sgnTr
  map_zero_eq_one' := by simp [sgnTr]
  map_add_eq_mul' := by
    intro a b
    have key := zmod_two_add (ringChar F) h2 (Algebra.trace (ZMod (ringChar F)) F a)
      (Algebra.trace (ZMod (ringChar F)) F b)
    unfold sgnTr
    rw [map_add]
    by_cases ha : Algebra.trace (ZMod (ringChar F)) F a = 0 <;>
      by_cases hb : Algebra.trace (ZMod (ringChar F)) F b = 0 <;> simp_all

lemma psi_apply (h2 : ringChar F = 2) (x : F) : psi h2 x = sgnTr x := rfl

lemma psi_ne_one (h2 : ringChar F = 2) : psi h2 ≠ 1 := by
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero (α := F))
  rw [one_mul] at hb
  intro h
  have := congrArg (fun χ : AddChar F ℤ ↦ χ b) h
  simp only [psi_apply, AddChar.one_apply, sgnTr, if_neg hb] at this
  norm_num at this

lemma sum_psi_nonzero (h2 : ringChar F = 2) : ∑ x ∈ univ.erase (0 : F), psi h2 x = -1 := by
  have h := AddChar.sum_eq_zero_of_ne_one (psi_ne_one h2)
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F)), AddChar.map_zero_eq_one] at h
  linarith

/-- The m-sequence of a generator `α`: `s_i = (-1)^{tr(α^i)}`. -/
noncomputable def mseq (α : F) (i : ℕ) : ℤ := sgnTr (α ^ i)

lemma periodic_sum (h2 : ringChar F = 2) {α : F} (hα : orderOf α = Fintype.card F - 1) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card F - 1) :
    ∑ i ∈ range (Fintype.card F - 1), mseq α i * mseq α (i + k) = -1 := by
  set N := Fintype.card F - 1 with hN
  have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hNpos : 0 < N := by omega
  have hα0 : α ≠ 0 := by
    intro h0; rw [h0, orderOf_eq_zero_iff'.mpr] at hα
    · omega
    · intro n hn h; rw [zero_pow hn.ne'] at h; exact zero_ne_one h
  set c : F := 1 + α ^ k
  have hc : c ≠ 0 := by
    intro h0
    have h20 : (2 : F) = 0 := by
      have := ringChar.Nat.cast_ringChar (R := F); rw [h2] at this; exact_mod_cast this
    have hk2 : α ^ k = 1 := by linear_combination h0 - h20
    have := orderOf_le_of_pow_eq_one (by omega) hk2
    omega
  have hterm : ∀ i, mseq α i * mseq α (i + k) = psi h2 (α ^ i * c) := by
    intro i
    simp only [mseq, ← psi_apply h2, ← AddChar.map_add_eq_mul]
    congr 1; simp only [c]; ring
  simp_rw [hterm]
  rw [← sum_psi_nonzero h2]
  have hmul : ∀ x : F, x ≠ 0 ↔ x * c ≠ 0 := fun x ↦ ⟨fun h ↦ mul_ne_zero h hc, fun h h0 ↦ h (by
    rw [h0, zero_mul])⟩
  refine Finset.sum_nbij (fun i ↦ α ^ i * c) (fun i _ ↦ ?_) (fun i hi j hj hij ↦ ?_) ?_ fun _ _ ↦ rfl
  · simp only [mem_erase, mem_univ, and_true]; exact mul_ne_zero (pow_ne_zero _ hα0) hc
  · simp only [coe_range, Set.mem_Iio] at hi hj
    have := mul_right_cancel₀ hc hij
    exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hα]; exact hi) (by rw [Set.mem_Iio, hα]; exact hj) this
  · have hinj : Set.InjOn (fun i ↦ α ^ i * c) (range N : Set ℕ) := by
      intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      have := mul_right_cancel₀ hc (show α ^ i * c = α ^ j * c from hij)
      exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hα]; exact hi) (by rw [Set.mem_Iio, hα]; exact hj)
        this
    have himg : (range N).image (fun i ↦ α ^ i * c) = univ.erase 0 := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        simp only [mem_erase, mem_univ, and_true]; exact mul_ne_zero (pow_ne_zero _ hα0) hc
      · rw [card_image_of_injOn hinj, card_range, card_erase_of_mem (mem_univ _), card_univ]
    intro y hy
    have hy' : y ∈ (range N).image (fun i ↦ α ^ i * c) := by rw [himg]; exact_mod_cast hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy'
    exact ⟨i, by simpa using hi, rfl⟩

lemma sum_zmod_val (n : ℕ) [NeZero n] (G : ℕ → ℤ) : ∑ u : ZMod n, G u.val = ∑ i ∈ range n, G i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  exact Fin.sum_univ_eq_sum_range G (m + 1)

/-- **m-sequences.** For a finite field `F` of characteristic `2` with `N + 1` elements and `α` of
multiplicative order `N`, the m-sequence `s_i = (-1)^{tr(α^i)}` of length `N` has `C_k + C_{N-k} = -1`
for every `0 < k < N`. -/
theorem mseq_corr (h2 : ringChar F = 2) {α : F} (hα : orderOf α = Fintype.card F - 1) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card F - 1) :
    corr (Fintype.card F - 1) (mseq α) k + corr (Fintype.card F - 1) (mseq α) (Fintype.card F - 1 - k) =
      -1 := by
  set N := Fintype.card F - 1 with hN
  haveI : NeZero N := ⟨by omega⟩
  have hmod : ∀ i, mseq α (i % N) = mseq α i := fun i ↦ by
    unfold mseq; rw [← hα, pow_mod_orderOf]
  have hf : (fun i : ℕ ↦ (fun u : ZMod N ↦ mseq α u.val) (i : ZMod N)) = mseq α := by
    funext i; simp only [ZMod.val_natCast, hmod]
  have := Labs.Legendre.corr_add_corr_periodic (n := N) (fun u : ZMod N ↦ mseq α u.val) hk.le
  rw [hf] at this
  rw [this, ← periodic_sum h2 hα hk1 hk]
  rw [← sum_zmod_val N (fun i ↦ mseq α i * mseq α (i + k))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, hmod]

end Labs.MSequence
