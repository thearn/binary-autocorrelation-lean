module

public import Mathlib

/-!
# Perfect binary arrays over finite abelian groups

A `±1` function `s` on a finite abelian group `G` is perfect when its periodic correlations
`P_t = ∑_u s_u s_{u+t}` vanish for `t ≠ 0`. Summing over `t` gives `(∑ s)² = P_0 = |G|`. With `D = {s = -1}`,
`P_t = |G| - 2|D Δ (D - t)|` and `|D Δ (D - t)| = 2|D| - 2|D ∩ (D - t)|` is even, so `P_t ≡ |G| (mod 4)`; a
nonzero shift then forces `4 ∣ |G|`. Hence `|G| = 4u²`. In `ℤ/v` these are the circulant Hadamard matrices
(Menon difference sets); a Barker sequence of even length gives one.
-/

@[expose] public section

open Finset

namespace Labs.Perfect

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The periodic correlation of `s` at the shift `t`. -/
def pcorr (s : G → ℤ) (t : G) : ℤ := ∑ u, s u * s (u + t)

lemma sum_pcorr (s : G → ℤ) : ∑ t, pcorr s t = (∑ u, s u) ^ 2 := by
  unfold pcorr
  rw [sum_comm, sq, sum_mul]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft u) _ _ fun t ↦ rfl

lemma pcorr_zero (s : G → ℤ) (hs : ∀ u, s u = 1 ∨ s u = -1) : pcorr s 0 = Fintype.card G := by
  unfold pcorr
  rw [show (Fintype.card G : ℤ) = ∑ _u : G, (1 : ℤ) by simp]
  exact sum_congr rfl fun u _ ↦ by rcases hs u with h | h <;> simp [h]

lemma pcorr_mod_four (s : G → ℤ) (hs : ∀ u, s u = 1 ∨ s u = -1) (t : G) :
    (pcorr s t - Fintype.card G) % 4 = 0 := by
  classical
  set D := univ.filter (fun u ↦ s u = -1)
  have hval : ∀ u, s u = 1 - 2 * (if u ∈ D then 1 else 0) := by
    intro u; rcases hs u with h | h <;> simp [D, h]
  have hterm : ∀ u, s u * s (u + t) = 1 - 2 * (if u ∈ D then 1 else 0) - 2 * (if u + t ∈ D then 1 else 0)
      + 4 * (if u ∈ D ∧ u + t ∈ D then 1 else 0) := by
    intro u; rw [hval u, hval (u + t)]
    by_cases h1 : u ∈ D <;> by_cases h2 : u + t ∈ D <;> simp [h1, h2]
  unfold pcorr
  simp_rw [hterm]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have h2 : ∑ u : G, (if u + t ∈ D then (1 : ℤ) else 0) = ∑ u : G, (if u ∈ D then (1 : ℤ) else 0) :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ fun u ↦ rfl
  rw [h2, show ∑ _u : G, (1 : ℤ) = Fintype.card G by simp]
  omega

/-- **Perfect binary arrays.** If a `±1` function on a finite abelian group `G` with `|G| > 1` has
periodic correlation `0` at every nonzero shift, then `|G| = 4u²` for some `u`. -/
theorem perfect_card (s : G → ℤ) (hs : ∀ u, s u = 1 ∨ s u = -1) (hp : ∀ t, t ≠ 0 → pcorr s t = 0)
    (hG : 1 < Fintype.card G) : ∃ u : ℕ, Fintype.card G = 4 * u ^ 2 := by
  classical
  have hsq : (∑ u, s u) ^ 2 = Fintype.card G := by
    rw [← sum_pcorr, ← add_sum_erase _ _ (mem_univ (0 : G)), pcorr_zero s hs,
      sum_eq_zero fun t ht ↦ hp t (ne_of_mem_erase ht), add_zero]
  obtain ⟨t, ht⟩ : ∃ t : G, t ≠ 0 := by
    by_contra h; simp only [not_exists, not_not] at h
    have : Fintype.card G ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by rw [h a, h b]
    omega
  have h4 := pcorr_mod_four s hs t
  rw [hp t ht] at h4
  set S := ∑ u, s u
  have hS : (2 : ℤ) ∣ S := by
    rcases Int.even_or_odd S with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by omega⟩
    · exfalso; rw [hk] at hsq
      have : ((2 * k + 1) ^ 2 : ℤ) % 4 = 1 := by ring_nf; omega
      omega
  obtain ⟨k, hk⟩ := hS
  refine ⟨k.natAbs, ?_⟩
  have : ((Fintype.card G : ℕ) : ℤ) = ((4 * k.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast; rw [sq_abs, ← hsq, hk]; ring
  exact_mod_cast this

end Labs.Perfect
