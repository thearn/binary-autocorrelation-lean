module

public import Mathlib

/-
The node bound of the LABS search: why the lifted eigenvalue bound is valid for every completion.

At a node the free signs are lifted to a vector z indexed by monomials (1, y_i, y_i y_j); every entry of z is +1 or
-1. The energy of a completion is E = e + z' Q z for an integer e and a matrix Q built from the node. A matrix Z whose
entries sum to zero over every class of off-diagonal positions on which z_a z_b takes one value satisfies
z' Z z = trace Z (`quad_eq_trace`). If Q - Z - t I is positive semidefinite, then z' Q z >= trace Z + m t, where m is
the length of z (`lifted_bound`). Nothing about how Z was found enters: any Z with the class property gives a bound.

Also: the energy of any sequence is congruent to floor(N / 2) modulo 4 when every C_k has the parity of N - k
(`sum_sq_mod_four`), which lets a real bound be rounded up to the next admissible integer.
-/

@[expose] public section

open Matrix Finset

namespace Labs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a sign vector, a matrix whose off-diagonal entries sum to zero over each class on which `z a * z b` is
constant has quadratic form equal to its trace. -/
theorem quad_eq_trace {κ : Type*} [DecidableEq κ] (Z : Matrix ι ι ℝ) (z : ι → ℝ) (hz : ∀ a, z a * z a = 1)
    (cls : ι → ι → κ) (g : κ → ℝ) (hcls : ∀ a b, a ≠ b → z a * z b = g (cls a b))
    (hsum : ∀ c : κ, ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2 ∧ cls p.1 p.2 = c), Z p.1 p.2 = 0) :
    z ⬝ᵥ (Z *ᵥ z) = Z.trace := by
  classical
  have hexp : z ⬝ᵥ (Z *ᵥ z) = ∑ p : ι × ι, Z p.1 p.2 * (z p.1 * z p.2) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not univ (fun p : ι × ι => p.1 = p.2)]
  have hdiag : ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => p.1 = p.2), Z p.1 p.2 * (z p.1 * z p.2) = Z.trace := by
    rw [Matrix.trace]
    have : (univ : Finset (ι × ι)).filter (fun p => p.1 = p.2) = (univ : Finset ι).image (fun a => (a, a)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro rfl
        exact ⟨a, rfl, rfl⟩
      · rintro ⟨x, rfl, rfl⟩
        rfl
    rw [this, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [hz a]
  have hoff : ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => ¬ p.1 = p.2), Z p.1 p.2 * (z p.1 * z p.2) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ι × ι => cls p.1 p.2)
      (t := ((univ : Finset (ι × ι)).filter (fun p => ¬ p.1 = p.2)).image fun p => cls p.1 p.2)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hrw : ∀ p ∈ ((univ : Finset (ι × ι)).filter (fun p => ¬ p.1 = p.2)).filter (fun p => cls p.1 p.2 = c),
        Z p.1 p.2 * (z p.1 * z p.2) = g c * Z p.1 p.2 := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      rw [hcls p.1 p.2 hp.1, hp.2]
      ring
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum]
    have := hsum c
    rw [Finset.filter_filter]
    simp only [ne_eq] at this
    rw [this, mul_zero]
  rw [hdiag, hoff, add_zero]

omit [DecidableEq ι] in
/-- **The node bound.** If `z` is a sign vector, `z' Z z = trace Z`, and `Q - Z - t I` is positive semidefinite (as a
quadratic form), then `z' Q z >= trace Z + m t` with `m` the length of `z`. -/
theorem lifted_bound (Q Z : Matrix ι ι ℝ) (z : ι → ℝ) (t : ℝ) (hz : ∀ a, z a * z a = 1)
    (hZ : z ⬝ᵥ (Z *ᵥ z) = Z.trace)
    (hpsd : ∀ x : ι → ℝ, t * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((Q - Z) *ᵥ x)) :
    Z.trace + (Fintype.card ι : ℝ) * t ≤ z ⬝ᵥ (Q *ᵥ z) := by
  have hzz : z ⬝ᵥ z = (Fintype.card ι : ℝ) := by
    simp [dotProduct, hz]
  have h := hpsd z
  rw [Matrix.sub_mulVec, dotProduct_sub, hZ, hzz] at h
  linarith

/-- A sum of squares of integers, the k-th of which has the parity of `p k`, is congruent modulo 4 to the number of
odd `p k`: an odd square is 1 and an even square is 0 modulo 4. -/
theorem sum_sq_mod_four {n : ℕ} (C p : Fin n → ℤ) (hpar : ∀ k, C k % 2 = p k % 2) :
    (∑ k, C k ^ 2) % 4 = (∑ k, p k % 2) % 4 := by
  have hk : ∀ k, C k ^ 2 % 4 = p k % 2 := by
    intro k
    have h := hpar k
    rcases Int.emod_two_eq_zero_or_one (C k) with h0 | h1
    · obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h0
      rw [hm, ← h, h0]
      have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      rw [this, Int.mul_emod_right]
    · have hodd : C k = 2 * (C k / 2) + 1 := by omega
      rw [← h, h1, hodd]
      have : (2 * (C k / 2) + 1) ^ 2 = 4 * ((C k / 2) ^ 2 + C k / 2) + 1 := by ring
      rw [this]
      omega
  rw [Finset.sum_int_mod, Finset.sum_congr rfl (fun k _ => hk k)]

end Labs
