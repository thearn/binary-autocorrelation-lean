module

public import Labs.Skew
public import Labs.Box

/-
The cut rule: from a certified real bound at a node to "no completion beats the incumbent".

A skew-symmetric energy is `c (mod 8)` (`Labs.energy_skew_mod_eight`) and equals the sum of the squares of its
even-lag autocorrelations (`energy_eq_even`). With `estar` the largest integer of that residue below `best`, a node
whose certified bound exceeds `estar` has no completion of energy below `best` (`node_cut`). The kernel compares a
floating-point value with `estar + 1/2`; if that value is within `err < 1/2` of the exact certificate the same
conclusion holds (`node_cut_float`).
-/

@[expose] public section

open Finset

namespace Labs

/-- The largest integer below `best` that is congruent to `r` modulo 8 (the kernel's `estar`). -/
def estar (best r : ℤ) : ℤ := (best - 1) - ((best - 1 - r) % 8)

/-- An integer of residue `r` above `estar best r` is at least `best`. -/
theorem le_of_estar_lt (E best r : ℤ) (hE : E % 8 = r % 8) (h : estar best r < E) : best ≤ E := by
  unfold estar at h; omega

/-- The energy of a skew-symmetric sequence of length `2c + 1` is the sum of its even-lag squares. -/
theorem energy_eq_even {c : ℕ} {s : ℕ → ℤ} (h : IsSkew c s) :
    energy (2 * c + 1) s = ∑ t ∈ range c, corr (2 * c + 1) s (2 * t + 2) ^ 2 := by
  unfold energy
  rw [show 2 * c + 1 - 1 = 2 * c by omega]
  have key : ∀ j, ∑ k ∈ range (2 * j), corr (2 * c + 1) s (k + 1) ^ 2
      = ∑ t ∈ range j, corr (2 * c + 1) s (2 * t + 2) ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih,
        corr_odd_eq_zero h ⟨j, rfl⟩]
      ring_nf
  exact key c

/-- **The cut at a node.** Let `s` be a skew-symmetric sign sequence of length `2c + 1` that completes a node `M`
whose lags are the even lags `2t + 2`. If, for any `y` and `lambda`, the certificate exceeds `estar best c`, then
the energy of `s` is at least `best`. -/
theorem node_cut {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s) {F : Type*} [Fintype F]
    (M : Node (Fin c) F) (hb0 : ∀ t, 0 ≤ M.b t) (comp : M.Completion)
    (hC : ∀ t : Fin c, comp.C t = corr (2 * c + 1) s (2 * t + 2)) (y : F → ℝ) (lam : Fin c → ℝ) (best : ℤ)
    (hcut : (estar best c : ℝ) < M.fw y lam - ∑ t, fySlack (M.Q t) (M.b t) (M.x y t) (lam t)) :
    best ≤ energy (2 * c + 1) s := by
  have hcert := M.fw_certificate hb0 y lam comp
  have hE : (energy (2 * c + 1) s : ℝ) = ∑ t, comp.C t ^ 2 := by
    rw [energy_eq_even hk, ← Fin.sum_univ_eq_sum_range (fun t => corr (2 * c + 1) s (2 * t + 2) ^ 2)]
    push_cast; simp [hC]
  have hlt : estar best c < energy (2 * c + 1) s := by
    have : (estar best c : ℝ) < energy (2 * c + 1) s := by rw [hE]; linarith
    exact_mod_cast this
  exact le_of_estar_lt _ _ _ (energy_skew_mod_eight hs hk) hlt

/-- **The cut in floating point.** If the kernel's value `v` satisfies `v >= estar + 1/2` and lies within
`err < 1/2` of the exact certificate, the conclusion of `node_cut` holds. -/
theorem node_cut_float {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s) {F : Type*} [Fintype F]
    (M : Node (Fin c) F) (hb0 : ∀ t, 0 ≤ M.b t) (comp : M.Completion)
    (hC : ∀ t : Fin c, comp.C t = corr (2 * c + 1) s (2 * t + 2)) (y : F → ℝ) (lam : Fin c → ℝ) (best : ℤ)
    (v err : ℝ) (herr : err < 1 / 2)
    (hv : |v - (M.fw y lam - ∑ t, fySlack (M.Q t) (M.b t) (M.x y t) (lam t))| ≤ err)
    (hcut : (estar best c : ℝ) + 1 / 2 ≤ v) :
    best ≤ energy (2 * c + 1) s := by
  refine node_cut hs hk M hb0 comp hC y lam best ?_
  have := (abs_le.mp hv).2
  linarith

/-- **The cut with a per-node error bound.** If the kernel's value `v` lies within `err` of the exact certificate and
`v - err > estar`, the conclusion of `node_cut` holds (the certified-cut kernel, `src/skew_cert.py`). -/
theorem node_cut_err {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s) {F : Type*} [Fintype F]
    (M : Node (Fin c) F) (hb0 : ∀ t, 0 ≤ M.b t) (comp : M.Completion)
    (hC : ∀ t : Fin c, comp.C t = corr (2 * c + 1) s (2 * t + 2)) (y : F → ℝ) (lam : Fin c → ℝ) (best : ℤ)
    (v err : ℝ) (hv : |v - (M.fw y lam - ∑ t, fySlack (M.Q t) (M.b t) (M.x y t) (lam t))| ≤ err)
    (hcut : (estar best c : ℝ) < v - err) :
    best ≤ energy (2 * c + 1) s := by
  refine node_cut hs hk M hb0 comp hC y lam best ?_
  have := (abs_le.mp hv).2
  linarith

/-- N = 121 (c = 60), best = 844: `estar = 836`, so the kernel's threshold is 836.5. -/
example : estar 844 60 = 836 := by decide

end Labs
