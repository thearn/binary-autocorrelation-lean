module

public import Labs.Gen.Node

/-
The pair bound (A. Czegel, arXiv:2611.22688, Thm 8): at a node, each lag lies in the range c_k +- f_k
(`touch_le`), has the parity of N - k (`corr_mod_two`), and C_k + C_{N-k} = N (mod 4) (`pair_mod_four`). So for
every completion the pair (C_k, C_{N-k}) is a point of the finite set `pairSet`, and any lower bound on
a^2 + b^2 over that set bounds C_k^2 + C_{N-k}^2. The kernel's PAIRB stage computes that minimum from the points
nearest zero in each class (src/general_gpu3.py); here the bound is stated for any v below the set's values.
-/

@[expose] public section

open Finset

namespace Labs.Gen

variable {N m : ℕ} {s u : ℕ → ℤ}

/-- The values (a, b) the pair (C_k, C_{N-k}) can take at the node: within the ranges, with the parities of
N - k and k, and a + b = N (mod 4). -/
def pairSet (N m : ℕ) (u : ℕ → ℤ) (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (cfix N m u k - fc N m k) (cfix N m u k + fc N m k)) ×ˢ
    (Icc (cfix N m u (N - k) - fc N m (N - k)) (cfix N m u (N - k) + fc N m (N - k)))).filter
    (fun p => p.1 % 2 = ((N - k : ℕ) : ℤ) % 2 ∧ p.2 % 2 = ((k : ℕ) : ℤ) % 2 ∧ (p.1 + p.2) % 4 = (N : ℤ) % 4)

/-- Every completion's pair of lags lies in `pairSet`. -/
theorem pair_mem (hs : IsSign N s) (hA : Agree N m s u) {k : ℕ} (hk : k ≤ N) :
    (corr N s k, corr N s (N - k)) ∈ pairSet N m u k := by
  have h1 := touch_le hs hA hk
  have h2 := touch_le hs hA (k := N - k) (by omega)
  have p1 := corr_mod_two hs hk
  have p2 := corr_mod_two hs (k := N - k) (by omega)
  have q := pair_mod_four hs hk
  rw [show N - (N - k) = k by omega] at p2
  unfold pairSet
  simp only [mem_filter, mem_product, mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, p1, p2, q⟩ <;>
    [have := abs_le.mp h1; have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h2] <;> linarith [this.1, this.2]

/-- **The pair bound.** If `v <= a^2 + b^2` for every point of `pairSet`, then `v <= C_k^2 + C_{N-k}^2` for every
completion of the node. -/
theorem pair_bound (hs : IsSign N s) (hA : Agree N m s u) {k : ℕ} (hk : k ≤ N) {v : ℤ}
    (hv : ∀ p ∈ pairSet N m u k, v ≤ p.1 ^ 2 + p.2 ^ 2) : v ≤ corr N s k ^ 2 + corr N s (N - k) ^ 2 :=
  hv _ (pair_mem hs hA hk)

end Labs.Gen
