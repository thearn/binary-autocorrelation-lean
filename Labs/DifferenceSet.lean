module

public import Labs.Legendre

/-!
# Sequences from cyclic difference sets

For `D ⊆ ℤ/v` let `s_i = -1` on `D` and `1` off it. Expanding `s_u s_{u+t} = 1 - 2[u ∈ D] - 2[u + t ∈ D] +
4[u ∈ D][u + t ∈ D]` gives the periodic correlation `v - 4|D| + 4|D ∩ (D - t)|`. For a `(v, k, λ)` difference
set (every nonzero shift meets `D` in `λ` points) this is `v - 4(k - λ)` at every nonzero lag, so
`C_t + C_{v-t} = v - 4(k - λ)`. Paley difference sets give the Legendre sequences of primes `≡ 3 (mod 4)`
and Singer difference sets the m-sequences.
-/

@[expose] public section

open Finset

namespace Labs.DifferenceSet

variable {v : ℕ} [NeZero v]

/-- The `±1` sequence of `D ⊆ ℤ/v`: `-1` on `D`, `1` off it. -/
def dseq (D : Finset (ZMod v)) (i : ℕ) : ℤ := if (i : ZMod v) ∈ D then -1 else 1

lemma periodic (D : Finset (ZMod v)) (t : ZMod v) :
    ∑ u : ZMod v, (if u ∈ D then (-1 : ℤ) else 1) * (if u + t ∈ D then -1 else 1) =
      v - 4 * D.card + 4 * (D.filter (fun u ↦ u + t ∈ D)).card := by
  have hterm : ∀ u : ZMod v, (if u ∈ D then (-1 : ℤ) else 1) * (if u + t ∈ D then -1 else 1) =
      1 - 2 * (if u ∈ D then 1 else 0) - 2 * (if u + t ∈ D then 1 else 0) +
        4 * (if u ∈ D ∧ u + t ∈ D then 1 else 0) := by
    intro u; by_cases h1 : u ∈ D <;> by_cases h2 : u + t ∈ D <;> simp [h1, h2] <;> norm_num
  simp_rw [hterm]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have h1 : ∑ u : ZMod v, (if u ∈ D then (1 : ℤ) else 0) = D.card := by
    rw [sum_boole, Finset.filter_mem_eq_inter, univ_inter]
  have h2 : ∑ u : ZMod v, (if u + t ∈ D then (1 : ℤ) else 0) = D.card := by
    rw [← h1]
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ fun u ↦ rfl
  have h3 : ∑ u : ZMod v, (if u ∈ D ∧ u + t ∈ D then (1 : ℤ) else 0) =
      (D.filter (fun u ↦ u + t ∈ D)).card := by
    rw [sum_boole]; congr 2; ext u; simp
  rw [h1, h2, h3]; simp [ZMod.card]; ring

/-- **Difference-set sequences.** If `D ⊆ ℤ/v` is a cyclic `(v, k, λ)` difference set, i.e. `|D| = k` and
`|D ∩ (D - t)| = λ` for every `t ≠ 0`, then its `±1` sequence of length `v` has `C_t + C_{v-t} = v - 4(k - λ)`
for every `0 < t < v`. -/
theorem dseq_corr (D : Finset (ZMod v)) (k l : ℕ) (hk : D.card = k)
    (hl : ∀ t : ZMod v, t ≠ 0 → (D.filter (fun u ↦ u + t ∈ D)).card = l) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t < v) :
    corr v (dseq D) t + corr v (dseq D) (v - t) = v - 4 * ((k : ℤ) - l) := by
  have ht0 : (t : ZMod v) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have := Labs.Legendre.corr_add_corr_periodic (n := v)
    (fun u : ZMod v ↦ if u ∈ D then (-1 : ℤ) else 1) ht.le
  rw [show (fun i : ℕ ↦ (fun u : ZMod v ↦ if u ∈ D then (-1 : ℤ) else 1) (i : ZMod v)) = dseq D from rfl]
    at this
  rw [this, periodic, hk, hl _ ht0]; ring

end Labs.DifferenceSet
