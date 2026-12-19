module

public import Labs.Cut
public import Labs.Gen.Trellis

/-
The lattice box certificate of a skew-symmetric node (track 4, `track4/src/skew_ilp.py`, LAT).

Every even-lag autocorrelation of a skew-symmetric sequence of length `N = 2c + 1` is `N (mod 4)`
(`corr_even_mod_four`). The box certificate (`Box.lean`) bounds each lag's `lam C - C^2` over all reals with
`|C| >= b`; here it is bounded over the class `r + 4Z` with `|C| >= b` only, by any valid conjugate `psi`
(`Gen.PsiValid`, e.g. `Gen.psiCode`, the nearest class point to `lam / 2` and the boundary points). For every
multiplier vector `lam` the value
  sum_t (lam_t xc_t - |lam_t| Q_t - psi(lam_t, r, b_t)) - sum_j |g_j|
is at most the energy of every completion (`fw_certificate_lat`). The kernel's value is the box value at its
multipliers plus `sum_t (D_lat - D_cont)`, which equals this value with its own `psi` (the best of five class-point
candidates, a superset of `psiCode`'s, so at least `psiCode` and valid by `psiValid_mono`).
-/

@[expose] public section

open Finset

namespace Labs

/-- A conjugate above a valid one is valid. -/
theorem psiValid_mono {ψ ψ' : ℝ → ℤ → ℤ → ℝ} (h : Gen.PsiValid ψ) (hle : ∀ l r b, ψ l r b ≤ ψ' l r b) :
    Gen.PsiValid ψ' := fun l r b C hC hb => le_trans (h l r b C hC hb) (hle l r b)

namespace Node

variable {T F : Type*} [Fintype T] [Fintype F]

/-- **The lattice box certificate.** If every completion's lag values are integers of the class `r (mod 4)` and
the per-lag bounds are integers, then for every `lam` and every valid conjugate the lattice value is at most
`sum_t C_t^2`. -/
theorem fw_certificate_lat (M : Node T F) (lam : T → ℝ) (c : M.Completion) {ψ : ℝ → ℤ → ℤ → ℝ}
    (hψ : Gen.PsiValid ψ) (r : ℤ) (bi : T → ℤ) (hbi : ∀ t, M.b t = bi t) (Ci : T → ℤ)
    (hCi : ∀ t, c.C t = Ci t) (hcls : ∀ t, Ci t % 4 = r % 4) :
    ∑ t, (lam t * M.xc t - |lam t| * M.Q t - ψ (lam t) r (bi t)) - ∑ j, |M.g lam j| ≤ ∑ t, c.C t ^ 2 := by
  -- each lag: lam x_t(s) - |lam| Q_t - psi <= lam C_t - psi <= C_t^2
  have hlag : ∀ t, lam t * M.x c.s t - |lam t| * M.Q t - ψ (lam t) r (bi t) ≤ c.C t ^ 2 := by
    intro t
    have hb : bi t ≤ |Ci t| := by
      have h := c.hb t
      rw [hbi t, hCi t] at h
      exact_mod_cast h
    have hp := hψ (lam t) r (bi t) (Ci t) (hcls t) hb
    rw [← hCi t] at hp
    have hq := c.hq t
    have hm : -(|lam t| * M.Q t) ≤ lam t * (c.C t - M.x c.s t) := by
      have h1 := abs_mul (lam t) (c.C t - M.x c.s t)
      have h2 : |lam t| * |c.C t - M.x c.s t| ≤ |lam t| * M.Q t :=
        mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      have h3 := neg_abs_le (lam t * (c.C t - M.x c.s t))
      linarith
    nlinarith
  have hsum := sum_le_sum (fun t (_ : t ∈ univ) => hlag t)
  have hx : ∑ t, lam t * M.x c.s t = ∑ t, lam t * M.xc t + ∑ j, M.g lam j * c.s j := by
    simp only [x, g, mul_add, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm]; congr 1; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro t _; ring
  have hgs : ∀ j, -|M.g lam j| ≤ M.g lam j * c.s j := by
    intro j
    have := abs_mul (M.g lam j) (c.s j)
    have h2 : |M.g lam j| * |c.s j| ≤ |M.g lam j| := by
      nlinarith [c.hs j, abs_nonneg (M.g lam j)]
    have := neg_abs_le (M.g lam j * c.s j)
    linarith
  have hg := sum_le_sum (fun j (_ : j ∈ univ) => hgs j)
  simp only [sum_sub_distrib, sum_neg_distrib] at hsum hg ⊢
  linarith

end Node

/-- **The lattice cut with a per-node error bound.** At a node of a skew-symmetric sequence of length `2c + 1`
(lags `2t + 2`) with integer per-lag bounds, if the kernel's value `v` lies within `err` of the lattice value for
some multipliers and a valid conjugate at the class `2c + 1`, and `v - err > estar`, the energy is at least
`best`. -/
theorem node_cut_lat {c : ℕ} {s : ℕ → ℤ} (hs : IsSign (2 * c + 1) s) (hk : IsSkew c s) {F : Type*} [Fintype F]
    (M : Node (Fin c) F) (comp : M.Completion)
    (hC : ∀ t : Fin c, comp.C t = corr (2 * c + 1) s (2 * t + 2)) (lam : Fin c → ℝ) (best : ℤ)
    {ψ : ℝ → ℤ → ℤ → ℝ} (hψ : Gen.PsiValid ψ) (bi : Fin c → ℤ) (hbi : ∀ t, M.b t = bi t) (v err : ℝ)
    (hv : |v - (∑ t, (lam t * M.xc t - |lam t| * M.Q t - ψ (lam t) (2 * c + 1) (bi t))
      - ∑ j, |M.g lam j|)| ≤ err)
    (hcut : (estar best c : ℝ) < v - err) :
    best ≤ energy (2 * c + 1) s := by
  have hcert := M.fw_certificate_lat lam comp hψ (2 * c + 1) bi hbi
    (fun t => corr (2 * c + 1) s (2 * t + 2)) hC
    (fun t => corr_even_mod_four hs hk ⟨t + 1, by ring⟩ (by omega))
  have hE : (energy (2 * c + 1) s : ℝ) = ∑ t, comp.C t ^ 2 := by
    rw [energy_eq_even hk, ← Fin.sum_univ_eq_sum_range (fun t => corr (2 * c + 1) s (2 * t + 2) ^ 2)]
    push_cast; simp [hC]
  have hlt : estar best c < energy (2 * c + 1) s := by
    have h1 := (abs_le.mp hv).2
    have : (estar best c : ℝ) < energy (2 * c + 1) s := by rw [hE]; linarith
    exact_mod_cast this
  exact le_of_estar_lt _ _ _ (energy_skew_mod_eight hs hk) hlt

/-- Non-vacuity: `psiCode` is a valid conjugate, so `node_cut_lat` applies with the code's conjugate. -/
example : Gen.PsiValid Gen.psiCode := Gen.psiCode_valid

end Labs
