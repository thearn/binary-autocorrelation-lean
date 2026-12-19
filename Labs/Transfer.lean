module

public import Labs.Box

/-
The box certificate with a transfer along the free-free products (round 8, "MB").

At a node every lag is C_t = x_t(s) + sum_{e in E_t} s_{e.1} s_{e.2}, with x_t(s) = xc_t + sum_j A_tj s_j and E_t the
lag's free-free products. The box certificate (`Labs.Node.fw_certificate`) bounds each product sum by its count,
|q_t| <= #E_t. For ±1 signs each product has the exact bounds
  lambda s_i s_j >= -|lambda| + nu (s_i + sgn(lambda) s_j)      for every |nu| <= |lambda|          (`edge_le`),
so the products' weight can move onto the linear part. For any multipliers lambda and any transfer nu with
|nu_{t,e}| <= |lambda_t| (`mb_certificate`):
  sum_t C_t^2 >= sum_t (lambda_t xc_t - |lambda_t| #E_t - phi*_t(lambda_t)) - sum_j |g_j + h_j|,
g_j = sum_t lambda_t A_tj and h_j = sum_{t, e in E_t} nu_{t,e} ([e.1 = j] + sgn(lambda_t) [e.2 = j]). With nu = 0 this
is the box certificate's dual form with Q_t = #E_t (`mbDual_zero`). Validity holds for any lambda and nu inside the
bound: how nu was chosen (one sweep, several, any order, rounded) never affects it.
-/

@[expose] public section

open Finset

namespace Labs

variable {T F : Type*} [Fintype T] [Fintype F] [DecidableEq F]

/-- **One product.** For signs `a, b` and `|nu| <= |l|`: `-|l| + nu (a + sgn(l) b) <= l a b`. -/
theorem edge_le {a b l nu : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hnu : |nu| ≤ |l|) :
    -|l| + nu * (a + sgn l * b) ≤ l * a * b := by
  have hn := abs_le.mp hnu
  unfold sgn
  by_cases hl : 0 ≤ l
  · rw [abs_of_nonneg hl] at hn ⊢; simp only [hl, ite_true]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> nlinarith [hn.1, hn.2]
  · rw [abs_of_neg (not_le.mp hl)] at hn ⊢; simp only [hl, ite_false]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> nlinarith [hn.1, hn.2]

/-- The conjugate with a product bound `Q` is the one without plus `|l| Q`. -/
lemma phiStar_Q (Q b l : ℝ) : phiStar Q b l = |l| * Q + phiStar 0 b l := by
  unfold phiStar; split_ifs <;> ring

/-- A node with its free-free products listed: lag `t` is `xc_t + sum_j A_tj s_j + sum_{e in E_t} s_e.1 s_e.2`, and
`b_t` bounds `|C_t|` below. -/
structure PNode (T F : Type*) where
  xc : T → ℝ
  A : T → F → ℝ
  E : T → Finset (F × F)
  b : T → ℝ

namespace PNode

/-- A completion: ±1 free signs and lag values given by the node's formula, each at least `b_t` in size. -/
structure Completion (M : PNode T F) where
  s : F → ℝ
  C : T → ℝ
  hs : ∀ j, s j = 1 ∨ s j = -1
  hC : ∀ t, C t = M.xc t + ∑ j, M.A t j * s j + ∑ e ∈ M.E t, s e.1 * s e.2
  hb : ∀ t, M.b t ≤ |C t|

/-- `g_j = sum_t lambda_t A_tj`. -/
def g (M : PNode T F) (lam : T → ℝ) (j : F) : ℝ := ∑ t, lam t * M.A t j

/-- The transfer's weight on sign `j`: `sum_{t, e in E_t} nu_{t,e} ([e.1 = j] + sgn(lambda_t) [e.2 = j])`. -/
noncomputable def h (M : PNode T F) (lam : T → ℝ) (nu : T → F × F → ℝ) (j : F) : ℝ :=
  ∑ t, ∑ e ∈ M.E t, nu t e * ((if e.1 = j then 1 else 0) + sgn (lam t) * (if e.2 = j then 1 else 0))

/-- The certificate: `sum_t (lambda_t xc_t - |lambda_t| #E_t - phi*_t(lambda_t)) - sum_j |g_j + h_j|`. -/
noncomputable def mbDual (M : PNode T F) (lam : T → ℝ) (nu : T → F × F → ℝ) : ℝ :=
  ∑ t, (lam t * M.xc t - |lam t| * (#(M.E t) : ℝ) - phiStar 0 (M.b t) (lam t)) - ∑ j, |M.g lam j + M.h lam nu j|

/-- **The transfer certificate.** For any multipliers `lambda` and any transfer `nu` with `|nu_{t,e}| <= |lambda_t|`,
`mbDual` is at most `sum_t C_t^2` of every completion. -/
theorem mb_certificate (M : PNode T F) (hb0 : ∀ t, 0 ≤ M.b t) (lam : T → ℝ) (nu : T → F × F → ℝ)
    (hnu : ∀ t, ∀ e ∈ M.E t, |nu t e| ≤ |lam t|) (c : M.Completion) : M.mbDual lam nu ≤ ∑ t, c.C t ^ 2 := by
  -- each lag: lambda C - phi*(lambda) <= C^2
  have hlag : ∀ t, lam t * c.C t - phiStar 0 (M.b t) (lam t) ≤ c.C t ^ 2 := by
    intro t
    have hy := young 0 (M.b t) (c.C t) (lam t) (hb0 t)
    have : phi 0 (M.b t) (c.C t) = c.C t ^ 2 := by
      unfold phi; rw [sub_zero, max_eq_left (c.hb t), sq_abs]
    linarith
  -- each product: lambda s s >= -|lambda| + nu (s + sgn s)
  have hprod : ∀ t, ∑ e ∈ M.E t, (-|lam t| + nu t e * (c.s e.1 + sgn (lam t) * c.s e.2))
      ≤ lam t * ∑ e ∈ M.E t, c.s e.1 * c.s e.2 := by
    intro t; rw [mul_sum]; apply sum_le_sum; intro e he
    have := edge_le (c.hs e.1) (c.hs e.2) (hnu t e he); linarith
  -- the transfer moved onto the signs
  have hmove : ∑ t, ∑ e ∈ M.E t, nu t e * (c.s e.1 + sgn (lam t) * c.s e.2) = ∑ j, M.h lam nu j * c.s j := by
    unfold h; simp only [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro t _
    rw [sum_comm]; apply sum_congr rfl; intro e _
    simp only [mul_assoc, ← mul_sum, mul_add, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
  have hlin : ∑ t, lam t * ∑ j, M.A t j * c.s j = ∑ j, M.g lam j * c.s j := by
    unfold g; simp only [mul_sum, sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro t _; ring
  -- each sign: (g + h) s >= -|g + h|
  have hs : ∀ j, -|M.g lam j + M.h lam nu j| ≤ (M.g lam j + M.h lam nu j) * c.s j := by
    intro j; rcases c.hs j with h1 | h1 <;> rw [h1]
    · simp only [mul_one]; exact neg_abs_le _
    · have := le_abs_self (M.g lam j + M.h lam nu j); linarith
  have S1 := sum_le_sum (fun t (_ : t ∈ univ) => hlag t)
  have S2 := sum_le_sum (fun t (_ : t ∈ univ) => hprod t)
  have S3 := sum_le_sum (fun j (_ : j ∈ univ) => hs j)
  have hC : ∑ t, lam t * c.C t = ∑ t, lam t * M.xc t + ∑ t, lam t * ∑ j, M.A t j * c.s j
      + ∑ t, lam t * ∑ e ∈ M.E t, c.s e.1 * c.s e.2 := by
    simp only [c.hC, mul_add, sum_add_distrib]
  have hE : ∀ t, ∑ e ∈ M.E t, (-|lam t| + nu t e * (c.s e.1 + sgn (lam t) * c.s e.2))
      = -(|lam t| * (#(M.E t) : ℝ)) + ∑ e ∈ M.E t, nu t e * (c.s e.1 + sgn (lam t) * c.s e.2) := by
    intro t; rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  simp only [hE, sum_add_distrib, sum_neg_distrib] at S2
  rw [hmove] at S2
  simp only [add_mul, sum_add_distrib, sum_neg_distrib, sum_sub_distrib] at S1 S3
  unfold mbDual; simp only [sum_sub_distrib]
  linarith [hlin]

/-- **With no transfer it is the box certificate**: `mbDual lambda 0` is the box's dual value with `Q_t = #E_t`. -/
theorem mbDual_zero (M : PNode T F) (lam : T → ℝ) :
    M.mbDual lam 0 = ∑ t, (lam t * M.xc t - phiStar (#(M.E t) : ℝ) (M.b t) (lam t)) - ∑ j, |M.g lam j| := by
  unfold mbDual h
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  congr 1; apply sum_congr rfl; intro t _; rw [phiStar_Q (#(M.E t) : ℝ)]; ring

/-- The hypotheses can hold: one lag, one product of one sign with itself, `b = 0`. -/
def witness : PNode Unit Unit := ⟨fun _ => 0, fun _ _ => 0, fun _ => {((), ())}, fun _ => 0⟩

/-- A completion of `witness` (s = 1, C = 1). -/
noncomputable def witnessCompletion : witness.Completion where
  s _ := 1
  C _ := 1
  hs _ := Or.inl rfl
  hC _ := by simp [witness]
  hb _ := by simp [witness]

end PNode

end Labs
