module

public import Labs.Skew

/-!
# Legendre sequences: the correlations at `k` and `p - k` sum to `-1 + χ(k) + χ(-k)`

The Legendre sequence of an odd prime `p` is `s_0 = 1`, `s_i = χ(i)` (the quadratic character) for
`0 < i < p`. Its periodic autocorrelation `C_k + C_{p-k}` is `-1 + χ(k) + χ(-k)`: the character part
`∑_u χ(u) χ(u + k)` is `∑_{u ≠ 0} χ(1 + k/u) = -1`, and the `s_0 = 1` correction adds `χ(k) + χ(-k)`.
For `p ≡ 3 (mod 4)`, `χ(-1) = -1`, so `C_k + C_{p-k} = -1` for every `0 < k < p`.
-/

@[expose] public section

open Finset

namespace Labs.Legendre

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Jacobsthal sum: `∑_u χ(u) χ(u + k) = -1` for `k ≠ 0`. -/
lemma sum_quadraticChar_mul_add (hF : ringChar F ≠ 2) {k : F} (hk : k ≠ 0) :
    ∑ u, quadraticChar F u * quadraticChar F (u + k) = -1 := by
  have hterm : ∀ u, quadraticChar F u * quadraticChar F (u + k) =
      quadraticChar F (1 + k * u⁻¹) - if u = 0 then 1 else 0 := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · rw [if_neg hu, sub_zero, ← map_mul,
        show u * (u + k) = u ^ 2 * (1 + k * u⁻¹) by field_simp, map_mul,
        quadraticChar_sq_one' hu, one_mul]
  have hbij : ∑ u, quadraticChar F (1 + k * u⁻¹) = ∑ w, quadraticChar F w := by
    let e : F ≃ F := ((Function.Involutive.toPerm _ inv_involutive).trans (Equiv.mulLeft₀ k hk)).trans
      (Equiv.addLeft 1)
    exact Fintype.sum_equiv e _ _ (fun u ↦ rfl)
  rw [sum_congr rfl fun u _ ↦ hterm u, sum_sub_distrib, hbij, quadraticChar_sum_zero hF]
  simp

variable {p : ℕ} [hp : Fact p.Prime]

/-- The Legendre sequence of `p`: `1` at multiples of `p`, the quadratic character elsewhere. -/
noncomputable def legendreSeq (p : ℕ) [Fact p.Prime] (i : ℕ) : ℤ :=
  if ((i : ℕ) : ZMod p) = 0 then 1 else quadraticChar (ZMod p) (i : ZMod p)

/-- The sequence as a function on `ℤ/p`. -/
noncomputable def leg (u : ZMod p) : ℤ := if u = 0 then 1 else quadraticChar (ZMod p) u

lemma leg_eq (u : ZMod p) : leg u = quadraticChar (ZMod p) u + if u = 0 then 1 else 0 := by
  unfold leg; split_ifs with h <;> simp [h]

lemma periodic (hp2 : p ≠ 2) {k : ZMod p} (hk : k ≠ 0) :
    ∑ u, leg u * leg (u + k) = -1 + quadraticChar (ZMod p) k + quadraticChar (ZMod p) (-k) := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  simp only [leg_eq, add_mul, mul_add, sum_add_distrib]
  rw [sum_quadraticChar_mul_add hc hk]
  have h1 : ∑ u : ZMod p, quadraticChar (ZMod p) u * (if u + k = 0 then 1 else 0) =
      quadraticChar (ZMod p) (-k) := by
    rw [sum_eq_single (-k)]
    · simp
    · intro b _ hb; rw [if_neg (by intro h; exact hb (by linear_combination h))]; simp
    · simp
  have h2 : ∑ u : ZMod p, (if u = 0 then (1 : ℤ) else 0) * quadraticChar (ZMod p) (u + k) =
      quadraticChar (ZMod p) k := by
    rw [sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h3 : ∑ u : ZMod p, (if u = 0 then (1 : ℤ) else 0) * (if u + k = 0 then 1 else 0) = 0 :=
    sum_eq_zero fun u _ ↦ by by_cases hu : u = 0 <;> simp [hu, hk]
  rw [h1, h2, h3]; ring

lemma isSign_legendreSeq : IsSign p (legendreSeq p) := by
  intro i _
  unfold legendreSeq
  split_ifs with h
  · left; rfl
  · rcases quadraticChar_dichotomy h with h' | h'
    · left; exact h'
    · right; exact h'

/-- **Periodic split.** For a sequence of length `n` read off a function on `ℤ/n`, `C_k + C_{n-k}` is the
periodic correlation `∑_u f(u) f(u + k)`. -/
lemma corr_add_corr_periodic {n : ℕ} [NeZero n] (f : ZMod n → ℤ) {k : ℕ} (hk : k ≤ n) :
    corr n (fun i ↦ f i) k + corr n (fun i ↦ f i) (n - k) = ∑ u, f u * f (u + k) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hsum : ∀ g : ZMod n → ℤ, ∑ u, g u = ∑ i ∈ range n, g (i : ZMod n) := by
    intro g
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g (i : ZMod (m + 1)))]
    exact sum_congr rfl fun i _ ↦ by congr 1; exact (Fin.cast_val_eq_self i).symm
  rw [hsum (fun u ↦ f u * f (u + k))]
  unfold corr
  rw [show n - (n - k) = k by omega, show range n = range (n - k + k) by rw [Nat.sub_add_cancel hk],
    sum_range_add]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    push_cast; ring_nf
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
    have h0 : ((n - k : ℕ) : ZMod n) + (k : ZMod n) = 0 := by
      rw [← Nat.cast_add, show n - k + k = n by omega, ZMod.natCast_self]
    push_cast at h0 ⊢
    congr 2
    · ring
    · linear_combination -h0

/-- The Legendre sequence rotated by `r`: `i ↦ leg(i + r)`. -/
noncomputable def legendreRot (p : ℕ) [Fact p.Prime] (r i : ℕ) : ℤ := leg (p := p) ((i : ZMod p) + (r : ZMod p))

/-- **Rotated Legendre sequences.** For an odd prime `p`, any rotation `r` and `0 < k < p`,
`C_k + C_{p-k} = -1 + χ(k) + χ(-k)`. Rotation `0` is the Legendre sequence itself. -/
theorem legendre_rot_corr (hp2 : p ≠ 2) (r : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p) :
    corr p (legendreRot p r) k + corr p (legendreRot p r) (p - k) =
      -1 + quadraticChar (ZMod p) (k : ZMod p) + quadraticChar (ZMod p) (-(k : ZMod p)) := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have := corr_add_corr_periodic (n := p) (fun u ↦ leg (u + (r : ZMod p))) hk.le
  rw [show legendreRot p r = fun i : ℕ ↦ leg (p := p) ((i : ZMod p) + (r : ZMod p)) from rfl, this,
    ← periodic hp2 hk0]
  exact Fintype.sum_equiv (Equiv.addRight (r : ZMod p)) _ _ fun u ↦ by simp [add_right_comm]

/-- **Legendre sequences.** For an odd prime `p` and `0 < k < p`, the aperiodic correlations of the
Legendre sequence satisfy `C_k + C_{p-k} = -1 + χ(k) + χ(-k)`. -/
theorem legendre_corr (hp2 : p ≠ 2) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p) :
    corr p (legendreSeq p) k + corr p (legendreSeq p) (p - k) =
      -1 + quadraticChar (ZMod p) (k : ZMod p) + quadraticChar (ZMod p) (-(k : ZMod p)) := by
  have h := legendre_rot_corr hp2 0 hk1 hk
  rwa [show legendreRot p 0 = legendreSeq p by funext i; simp [legendreRot, legendreSeq, leg]] at h

/-- For `p ≡ 3 (mod 4)` the Legendre sequence has `C_k + C_{p-k} = -1` at every lag `0 < k < p`. -/
theorem legendre_corr_three (h3 : p % 4 = 3) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p) :
    corr p (legendreSeq p) k + corr p (legendreSeq p) (p - k) = -1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendre_corr hp2 hk1 hk, show -(k : ZMod p) = -1 * k by ring, map_mul]
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]; omega
  rw [this]; ring

end Labs.Legendre
