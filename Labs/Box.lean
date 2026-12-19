module

public import Mathlib

/-
The box bound of a search node and its certificate.

At a node with free signs y (indexed by `F`) every even lag `t` (indexed by `T`) has
  C_t = x_t(y) + q_t(y),   x_t(y) = xc_t + sum_j A_tj y_j,   |q_t(y)| <= Q_t,
and a lower bound `b_t >= 0` on |C_t| over every completion (the chain term). Each lag then contributes at least
  phi(x) = max(|x| - Q_t, b_t)^2
to the energy. The search evaluates, at an iterate y and multipliers lambda,
  sum_t phi(x_t(y)) - sum_j (g_j y_j + |g_j|),   g_j = sum_t lambda_t A_tj        (the Frank-Wolfe form)
and cuts the node when this exceeds a threshold. `fw_certificate` proves that for any y and any lambda this value
minus the Fenchel-Young slack of each lag is at most the energy of every completion; `young_rule` proves the slack
is zero for the kernel's lambda (lambda_t = 2 (|x| - Q) sign x when |x| - Q > b, else 0), so the Frank-Wolfe form
itself is a lower bound (`fw_certificate_rule`). Nothing requires y to be a minimiser, or even to lie in the box:
how y was found (step size, iteration count, rounding of y) never affects validity.
-/

@[expose] public section

open Finset

namespace Labs

/-- A lag's term `phi(x) = max(|x| - Q, b)^2`. -/
noncomputable def phi (Q b x : ℝ) : ℝ := max (|x| - Q) b ^ 2

/-- Its convex conjugate: `|l| (Q + b) - b^2` for `|l| <= 2b`, else `|l| Q + l^2 / 4`. -/
noncomputable def phiStar (Q b l : ℝ) : ℝ := if |l| ≤ 2 * b then |l| * (Q + b) - b ^ 2 else |l| * Q + l ^ 2 / 4

/-- The sign the kernel uses (`copysignf(1, x)`): any choice with `sgn x * x = |x|`. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- The kernel's multiplier: `2 (|x| - Q) sgn x` when `|x| - Q > b`, else `0`. -/
noncomputable def lamRule (Q b x : ℝ) : ℝ := if |x| - Q > b then 2 * (|x| - Q) * sgn x else 0

/-- The Fenchel-Young slack `phi(x) + phi*(l) - l x` (zero exactly when `l` is a subgradient at `x`). -/
noncomputable def fySlack (Q b x l : ℝ) : ℝ := phi Q b x + phiStar Q b l - l * x

/-- Fenchel-Young: `l x' - phi*(l) <= phi(x')` for every `x'` and `l`, when `b >= 0`. -/
theorem young (Q b x l : ℝ) (hb : 0 ≤ b) : l * x - phiStar Q b l ≤ phi Q b x := by
  unfold phi phiStar
  have hlx : l * x ≤ |l| * |x| := by rw [← abs_mul]; exact le_abs_self _
  set m := max (|x| - Q) b with hm
  have hm1 : |x| - Q ≤ m := le_max_left _ _
  have hm2 : b ≤ m := le_max_right _ _
  have hl0 : 0 ≤ |l| := abs_nonneg l
  split_ifs with hl
  · nlinarith [mul_le_mul_of_nonneg_left hm1 hl0]
  · rcases le_total (|x| - Q) b with h | h
    · have : m = b := max_eq_right h
      nlinarith [mul_le_mul_of_nonneg_left h hl0, sq_nonneg (b - |l| / 2), sq_abs l]
    · have : m = |x| - Q := max_eq_left h
      nlinarith [sq_nonneg (|x| - Q - |l| / 2), sq_abs l]

/-- The slack is never negative. -/
theorem fySlack_nonneg (Q b x l : ℝ) (hb : 0 ≤ b) : 0 ≤ fySlack Q b x l := by
  have := young Q b x l hb; unfold fySlack; linarith

/-- The kernel's multiplier has zero slack: it is a subgradient of `phi` at `x`. -/
theorem young_rule (Q b x : ℝ) (hb : 0 ≤ b) : fySlack Q b x (lamRule Q b x) = 0 := by
  have hs : sgn x * x = |x| := by
    unfold sgn; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.mp h)]
  have hsa : |sgn x| = 1 := by unfold sgn; split_ifs <;> simp
  unfold fySlack lamRule phi phiStar
  split_ifs with h1 h2 h2
  · exfalso
    rw [abs_mul, abs_mul, hsa] at h2
    have : |(2:ℝ)| * |(|x| - Q)| = 2 * (|x| - Q) := by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by linarith)]
    linarith
  · rw [max_eq_left (le_of_lt h1), abs_mul, abs_mul, hsa,
      abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by linarith : (0:ℝ) < |x| - Q)]
    have : 2 * (|x| - Q) * sgn x * x = 2 * (|x| - Q) * |x| := by rw [mul_assoc, hs]
    rw [this]; ring_nf; rw [show sgn x ^ 2 = 1 by unfold sgn; split_ifs <;> norm_num]; ring
  · rw [max_eq_right (not_lt.mp h1)]; simp
  · exfalso; simp at h2; linarith

variable {T F : Type*} [Fintype T] [Fintype F]

/-- The data of one node: the affine part `x_t(y) = xc_t + sum_j A_tj y_j`, the bound `Q_t` on the free-free
products and the chain term `b_t` of every lag. -/
structure Node (T F : Type*) where
  xc : T → ℝ
  A : T → F → ℝ
  Q : T → ℝ
  b : T → ℝ

namespace Node

/-- The affine part of lag `t` at `y`. -/
def x (M : Node T F) (y : F → ℝ) (t : T) : ℝ := M.xc t + ∑ j, M.A t j * y j

/-- `g_j = sum_t lambda_t A_tj`, the gradient of `sum_t phi(x_t(y))` pulled back to the free signs. -/
def g (M : Node T F) (lam : T → ℝ) (j : F) : ℝ := ∑ t, lam t * M.A t j

/-- The value the kernel compares with the threshold: `sum_t phi(x_t(y)) - sum_j (g_j y_j + |g_j|)`. -/
noncomputable def fw (M : Node T F) (y : F → ℝ) (lam : T → ℝ) : ℝ :=
  ∑ t, phi (M.Q t) (M.b t) (M.x y t) - ∑ j, (M.g lam j * y j + |M.g lam j|)

/-- A completion of the node: free signs `s` (each in [-1, 1]; the true ones are ±1) with lag values `C` such that
`C_t - x_t(s)` is a free-free sum of size at most `Q_t` and `|C_t| >= b_t`. -/
structure Completion (M : Node T F) where
  s : F → ℝ
  C : T → ℝ
  hs : ∀ j, |s j| ≤ 1
  hq : ∀ t, |C t - M.x s t| ≤ M.Q t
  hb : ∀ t, M.b t ≤ |C t|

omit [Fintype T] in
/-- Each lag of a completion contributes at least `phi` at its affine part. -/
lemma phi_le_sq (M : Node T F) (c : M.Completion) (hb0 : ∀ t, 0 ≤ M.b t) (t : T) :
    phi (M.Q t) (M.b t) (M.x c.s t) ≤ c.C t ^ 2 := by
  unfold phi
  have h1 : |M.x c.s t| - M.Q t ≤ |c.C t| := by
    have := c.hq t
    have := abs_sub_abs_le_abs_sub (M.x c.s t) (c.C t)
    rw [abs_sub_comm] at this; linarith
  have hmax : max (|M.x c.s t| - M.Q t) (M.b t) ≤ |c.C t| := max_le h1 (c.hb t)
  have h0 : 0 ≤ max (|M.x c.s t| - M.Q t) (M.b t) := le_trans (hb0 t) (le_max_right _ _)
  calc max (|M.x c.s t| - M.Q t) (M.b t) ^ 2 ≤ |c.C t| ^ 2 := pow_le_pow_left₀ h0 hmax 2
    _ = c.C t ^ 2 := sq_abs _

/-- **The box certificate, any multipliers.** For every `y` and every `lambda`, the Frank-Wolfe value less the
Fenchel-Young slacks is at most `sum_t C_t^2` of every completion. -/
theorem fw_certificate (M : Node T F) (hb0 : ∀ t, 0 ≤ M.b t) (y : F → ℝ) (lam : T → ℝ) (c : M.Completion) :
    M.fw y lam - ∑ t, fySlack (M.Q t) (M.b t) (M.x y t) (lam t) ≤ ∑ t, c.C t ^ 2 := by
  -- the dual value: sum_t (lam_t xc_t - phi*(lam_t)) - sum_j |g_j|
  have hdual : M.fw y lam - ∑ t, fySlack (M.Q t) (M.b t) (M.x y t) (lam t)
      = ∑ t, (lam t * M.xc t - phiStar (M.Q t) (M.b t) (lam t)) - ∑ j, |M.g lam j| := by
    unfold fw fySlack
    have hx : ∀ z : F → ℝ, ∑ t, lam t * M.x z t = ∑ t, lam t * M.xc t + ∑ j, M.g lam j * z j := by
      intro z
      simp only [x, g, mul_add, sum_add_distrib, mul_sum, sum_mul]
      rw [sum_comm]; congr 1; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro t _; ring
    have := hx y
    simp only [sum_sub_distrib, sum_add_distrib] at this ⊢
    linarith
  rw [hdual]
  -- each lag: lam_t x_t(s) - phi*(lam_t) <= phi(x_t(s)) <= C_t^2
  have hlag : ∀ t, lam t * M.x c.s t - phiStar (M.Q t) (M.b t) (lam t) ≤ c.C t ^ 2 := fun t =>
    le_trans (young _ _ _ _ (hb0 t)) (M.phi_le_sq c hb0 t)
  have hsum := sum_le_sum (fun t (_ : t ∈ univ) => hlag t)
  have hx : ∑ t, lam t * M.x c.s t = ∑ t, lam t * M.xc t + ∑ j, M.g lam j * c.s j := by
    simp only [x, g, mul_add, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm]; congr 1; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro t _; ring
  -- each free sign: g_j s_j >= -|g_j| since |s_j| <= 1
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

/-- **The box certificate, the kernel's multipliers.** With `lambda_t` given by `lamRule` at `x_t(y)`, the
Frank-Wolfe value itself is at most `sum_t C_t^2` of every completion, for every `y`. -/
theorem fw_certificate_rule (M : Node T F) (hb0 : ∀ t, 0 ≤ M.b t) (y : F → ℝ) (c : M.Completion) :
    M.fw y (fun t => lamRule (M.Q t) (M.b t) (M.x y t)) ≤ ∑ t, c.C t ^ 2 := by
  have := M.fw_certificate hb0 y (fun t => lamRule (M.Q t) (M.b t) (M.x y t)) c
  simp only [young_rule _ _ _ (hb0 _), sum_const_zero, sub_zero] at this
  exact this

/-- The cheap test before the box: `sum_t b_t^2 <= sum_t C_t^2` for every completion. -/
theorem chain_le (M : Node T F) (hb0 : ∀ t, 0 ≤ M.b t) (c : M.Completion) :
    ∑ t, M.b t ^ 2 ≤ ∑ t, c.C t ^ 2 :=
  sum_le_sum fun t _ => by
    rw [← sq_abs (c.C t)]; exact pow_le_pow_left₀ (hb0 t) (c.hb t) 2

end Node

end Labs

namespace Labs.Node

/-- Non-vacuity: a node with one lag and one free sign, `C = x(s) = s` with `Q = 0`, `b = 1`, has a completion. -/
def witnessNode : Node Unit Unit := ⟨fun _ => 0, fun _ _ => 1, fun _ => 0, fun _ => 1⟩

/-- The completion `s = 1`, `C = 1` of `witnessNode`. -/
noncomputable def witnessCompletion : witnessNode.Completion where
  s := fun _ => 1
  C := fun _ => 1
  hs := fun _ => by simp
  hq := fun _ => by simp [witnessNode, Node.x]
  hb := fun _ => by simp [witnessNode]

end Labs.Node
