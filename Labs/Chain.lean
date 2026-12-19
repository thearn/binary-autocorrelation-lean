module

public import Labs.Decomp

/-
The chain term (Packebusch & Mertens 2016): a lower bound on |C_k| over every completion of a node, from the signs at
its set positions alone. With integer indices as in `Labs.Decomp`:

* the terms s_i s_{i+k} that touch a free position sum to U = C_k - c0_k (`touch_sum`);
* they split by the residue chains i = j + q k (`chain_split`);
* in one chain the touching terms are consecutive, from the last set element before the free block to the first set
  element after it; when both exist (a closed chain) their product telescopes to the product of those two set signs
  (`chain_prod`);
* a sum of n signs with product p lies in [-n + 2[p != (-1)^n], n - 2[p = -1]] and has the parity of n
  (`signs_bounds`).

Hence C_k lies in [c0 + umin, c0 + umax] with the parity of the ends (`chain_range`), and with C_k = N (mod 4)
(`Labs.corr_even_mod_four`) the kernel's least |C| in that range is a lower bound (`lagterm_le`).
-/

@[expose] public section

open Finset

namespace Labs.Decomp

section signs
variable {ι : Type*} [DecidableEq ι]

/-- A sum of signs over `S`: `sum = #S - 2m` and `prod = (-1)^m` for some `m <= #S` (the number of minus signs). -/
lemma signs_sum_prod (S : Finset ι) (t : ι → ℤ) (ht : ∀ i ∈ S, t i = 1 ∨ t i = -1) :
    ∃ m : ℕ, m ≤ #S ∧ ∑ i ∈ S, t i = #S - 2 * m ∧ ∏ i ∈ S, t i = (-1) ^ m := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨m, hm, hs, hp⟩ := ih (fun i hi => ht i (mem_insert_of_mem hi))
    rw [sum_insert ha, prod_insert ha, card_insert_of_notMem ha, hs, hp]
    rcases ht a (mem_insert_self a S) with h | h
    · exact ⟨m, by omega, by rw [h]; push_cast; ring, by rw [h]; ring⟩
    · exact ⟨m + 1, by omega, by rw [h]; push_cast; ring, by rw [h, pow_succ]; ring⟩

/-- The range of a sum of signs with known product. -/
theorem signs_bounds (S : Finset ι) (t : ι → ℤ) (ht : ∀ i ∈ S, t i = 1 ∨ t i = -1) :
    ∑ i ∈ S, t i ≤ #S - (if ∏ i ∈ S, t i = -1 then 2 else 0) ∧
    -(#S : ℤ) + (if ∏ i ∈ S, t i = (-1) ^ #S then 0 else 2) ≤ ∑ i ∈ S, t i ∧
    (∑ i ∈ S, t i + #S) % 2 = 0 := by
  obtain ⟨m, hm, hs, hp⟩ := signs_sum_prod S t ht
  rw [hs, hp]
  refine ⟨?_, ?_, by omega⟩
  · split_ifs with h
    · have : m ≠ 0 := by rintro rfl; simp at h
      omega
    · omega
  · split_ifs with h
    · omega
    · have : m ≠ #S := by rintro rfl; exact h rfl
      omega

end signs

/-- Telescoping along a chain: `prod_{q in [a, a + n)} s(x_q) s(x_{q+1}) = s(x_a) s(x_{a+n})` for `n >= 1` when the
inner signs square to 1. -/
lemma telescope (s : ℤ → ℤ) (x : ℤ → ℤ) (a : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ q, a < q → q < a + n → s (x q) * s (x q) = 1) :
    ∏ q ∈ Ico a (a + n), s (x q) * s (x (q + 1)) = s (x a) * s (x (a + n)) := by
  induction n, hn using Nat.le_induction with
  | base => rw [show Ico a (a + ((1 : ℕ) : ℤ)) = {a} by ext q; simp only [mem_Ico, mem_singleton]; omega]; simp
  | succ n hn ih =>
    rw [show Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + n) (Ico a (a + n)) by
        ext q; simp only [mem_Ico, mem_insert]; push_cast; omega,
      prod_insert (by simp), ih (fun q h1 h2 => h q h1 (by push_cast; omega))]
    have := h (a + n) (by omega) (by push_cast; omega)
    rw [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
    linear_combination (s (x a) * s (x (a + n + 1))) * this

/-- A term `s_i s_{i+k}` touches the free middle when one of its positions is free. -/
def touch (c mm k i : ℤ) : Prop := free c mm i ∨ free c mm (i + k)

instance (c mm k i : ℤ) : Decidable (touch c mm k i) := inferInstanceAs (Decidable (_ ∨ _))

/-- `C_k = c0_k + U` with `U` the sum of the touching terms. -/
lemma touch_sum {c mm : ℤ} (s : ℤ → ℤ) (hmm : 0 ≤ mm) {k : ℤ} (hk : 0 ≤ k) :
    corrZ c s k = c0 c mm s k + ∑ i ∈ Ico 0 (2 * c + 1 - k), (if touch c mm k i then s i * s (i + k) else 0) := by
  unfold corrZ c0
  rw [← sum_add_distrib]; apply sum_congr rfl; intro i hi
  simp only [mem_Ico] at hi
  unfold P touch
  by_cases h1 : free c mm i <;> by_cases h2 : free c mm (i + k)
  all_goals simp only [h1, h2, true_or, or_true, or_self, if_true, if_false, not_true_eq_false, and_false,
    and_true, zero_mul, mul_zero, zero_add, add_zero, not_false_eq_true]
  all_goals first
    | rfl
    | (rw [if_pos (by unfold inR; omega), if_pos (by unfold inR; omega)])

/-- Splitting a sum over `[0, M)` into the residue chains `j + q k`, `0 <= j < k`. -/
lemma chain_split (g : ℤ → ℤ) {k : ℤ} (hk : 0 < k) (M : ℤ) :
    ∑ i ∈ Ico 0 M, g i = ∑ j ∈ Ico 0 k, ∑ q ∈ (Ico 0 M).filter (fun q => j + q * k < M), g (j + q * k) := by
  rw [← sum_fiberwise_of_maps_to (s := Ico 0 M) (t := Ico 0 k) (g := fun i => i % k)
    (fun i _ => by simp only [mem_Ico]; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hk⟩)]
  apply sum_congr rfl; intro j hj
  simp only [mem_Ico] at hj
  apply sum_nbij' (fun i => i / k) (fun q => j + q * k)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi ⊢
    have h1 := Int.emod_add_mul_ediv i k
    have h2 : 0 ≤ i / k := Int.ediv_nonneg (by omega) (by omega)
    have h3 : i / k ≤ i := Int.ediv_le_self k (by omega)
    refine ⟨⟨h2, by omega⟩, by rw [← hi.2]; linarith [mul_comm k (i / k)]⟩
  · intro q hq
    simp only [mem_filter, mem_Ico] at hq ⊢
    have : 0 ≤ q * k := mul_nonneg hq.1.1 (by omega)
    refine ⟨⟨by omega, hq.2⟩, ?_⟩
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    have h1 := Int.emod_add_mul_ediv i k
    rw [← hi.2]; linarith [mul_comm k (i / k)]
  · intro q hq
    simp only [mem_filter, mem_Ico] at hq
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    have h1 := Int.emod_add_mul_ediv i k
    congr 1; rw [← hi.2]; linarith [mul_comm k (i / k)]

section chain
variable (c mm k j : ℤ)

/-- The free elements of chain `j` (indices `q` of positions `j + q k`). -/
def freeQ : Finset ℤ := (Ico 0 (2 * c + 1)).filter (fun q => free c mm (j + q * k))

/-- The touching terms of chain `j` (indices `q` of terms `s_{j+qk} s_{j+(q+1)k}`). -/
def touchQ : Finset ℤ :=
  ((Ico 0 (2 * c + 1 - k)).filter (fun q => j + q * k < 2 * c + 1 - k)).filter (fun q => touch c mm k (j + q * k))

/-- First and last free element of the chain (when it has one). -/
noncomputable def q1 : ℤ := if h : (freeQ c mm k j).Nonempty then (freeQ c mm k j).min' h else 0
noncomputable def q2 : ℤ := if h : (freeQ c mm k j).Nonempty then (freeQ c mm k j).max' h else 0

/-- The chain is closed: it has free elements, and set elements before and after them. -/
def closed : Prop := (freeQ c mm k j).Nonempty ∧ 1 ≤ q1 c mm k j ∧ j + (q2 c mm k j + 1) * k < 2 * c + 1

/-- The product of the two set signs around the free block of a closed chain. -/
noncomputable def ends (u : ℤ → ℤ) : ℤ := u (j + (q1 c mm k j - 1) * k) * u (j + (q2 c mm k j + 1) * k)

/-- The least and greatest sum of the chain's touching terms (the 2016 chain bound). -/
noncomputable def cmin (u : ℤ → ℤ) : ℤ := by
  classical exact if closed c mm k j then -(#(touchQ c mm k j) : ℤ)
    + (if ends c mm k j u = (-1) ^ #(touchQ c mm k j) then 0 else 2) else -(#(touchQ c mm k j) : ℤ)
noncomputable def cmax (u : ℤ → ℤ) : ℤ := by
  classical exact if closed c mm k j then (#(touchQ c mm k j) : ℤ) - (if ends c mm k j u = -1 then 2 else 0)
    else (#(touchQ c mm k j) : ℤ)

variable {c mm k j}

lemma free_char (hmm : 0 ≤ mm) (hk : 0 < k) (hj : 0 ≤ j) (hjk : j < k) (hne : (freeQ c mm k j).Nonempty) (q : ℤ) :
    free c mm (j + q * k) ↔ q1 c mm k j ≤ q ∧ q ≤ q2 c mm k j := by
  unfold q1 q2; rw [dif_pos hne, dif_pos hne]
  constructor
  · intro hf
    have hq : q ∈ freeQ c mm k j := by
      unfold freeQ; rw [mem_filter, mem_Ico]
      unfold free at hf
      refine ⟨⟨?_, ?_⟩, hf⟩
      · by_contra h; have : q * k ≤ -k := by nlinarith
        omega
      · by_contra h; have : (2 * c + 1) * k ≤ q * k := by nlinarith
        nlinarith
    exact ⟨min'_le _ _ hq, le_max' _ _ hq⟩
  · rintro ⟨h1, h2⟩
    have hmem : ∀ q, q ∈ freeQ c mm k j → free c mm (j + q * k) := fun q hq => by
      unfold freeQ at hq; exact (mem_filter.mp hq).2
    have m1 := hmem _ (min'_mem _ hne); have m2 := hmem _ (max'_mem _ hne)
    unfold free at m1 m2 ⊢
    have a1 : (freeQ c mm k j).min' hne * k ≤ q * k := mul_le_mul_of_nonneg_right h1 (by omega)
    have a2 : q * k ≤ (freeQ c mm k j).max' hne * k := mul_le_mul_of_nonneg_right h2 (by omega)
    omega

/-- **One chain.** The sum of the touching terms of chain `j` lies in `[cmin, cmax]` and has the parity of `cmin`,
for every sign sequence that agrees with `u` at the set positions. -/
theorem chain_bound (s u : ℤ → ℤ) (hmm : 0 ≤ mm) (hmc : mm ≤ c) (hk : 0 < k) (hj : 0 ≤ j) (hjk : j < k)
    (hsign : ∀ i, inR c i → s i = 1 ∨ s i = -1) (hu : ∀ i, inR c i → ¬ free c mm i → s i = u i) :
    let U := ∑ q ∈ touchQ c mm k j, s (j + q * k) * s (j + q * k + k)
    cmin c mm k j u ≤ U ∧ U ≤ cmax c mm k j u ∧ (U - cmin c mm k j u) % 2 = 0 := by
  intro U
  have hterm : ∀ q ∈ touchQ c mm k j, s (j + q * k) * s (j + q * k + k) = 1 ∨ s (j + q * k) * s (j + q * k + k) = -1 := by
    intro q hq
    unfold touchQ at hq; simp only [mem_filter, mem_Ico] at hq
    have h0 : 0 ≤ j + q * k := by nlinarith
    rcases hsign (j + q * k) (by unfold inR; omega) with a | a <;>
      rcases hsign (j + q * k + k) (by unfold inR; omega) with b | b <;> simp [a, b]
  obtain ⟨bmax, bmin, bpar⟩ := signs_bounds (touchQ c mm k j) (fun q => s (j + q * k) * s (j + q * k + k)) hterm
  unfold cmin cmax
  by_cases hcl : closed c mm k j
  · simp only [if_pos hcl]
    obtain ⟨hne, hq1, hq2⟩ := hcl
    have hfc := free_char hmm hk hj hjk hne
    have hab : q1 c mm k j ≤ q2 c mm k j := by unfold q1 q2; rw [dif_pos hne, dif_pos hne]; exact min'_le_max' _ hne
    set a := q1 c mm k j; set b := q2 c mm k j
    -- the touching terms are exactly q in [a - 1, b]
    have hT : touchQ c mm k j = Ico (a - 1) (b + 1) := by
      ext q; unfold touchQ; simp only [mem_filter, mem_Ico]; unfold touch
      rw [show j + q * k + k = j + (q + 1) * k by ring, hfc q, hfc (q + 1)]
      constructor
      · rintro ⟨_, h⟩; omega
      · intro h
        have e1 : (q + 1) * k ≤ (b + 1) * k := mul_le_mul_of_nonneg_right (by omega) (by omega)
        have e2 : 0 ≤ q * k := mul_nonneg (by omega) (by omega)
        refine ⟨⟨⟨by omega, by nlinarith⟩, by nlinarith⟩, by omega⟩
    -- their product telescopes to the two set signs around the block
    have hcard : (#(touchQ c mm k j) : ℤ) = b - a + 2 := by rw [hT, Int.card_Ico]; omega
    have hprod : ∏ q ∈ touchQ c mm k j, s (j + q * k) * s (j + q * k + k) = ends c mm k j u := by
      rw [hT]
      have ht := telescope s (fun q => j + q * k) (a - 1) (b - a + 2).toNat (by omega) (by
        intro q h1 h2
        have hf : free c mm (j + q * k) := (hfc q).mpr ⟨by omega, by omega⟩
        unfold free at hf
        rcases hsign (j + q * k) (by unfold inR; omega) with e | e <;> simp [e])
      rw [show a - 1 + ((b - a + 2).toNat : ℤ) = b + 1 by omega] at ht
      rw [show ∏ q ∈ Ico (a - 1) (b + 1), s (j + q * k) * s (j + q * k + k)
          = ∏ q ∈ Ico (a - 1) (b + 1), s (j + q * k) * s (j + (q + 1) * k) from
          prod_congr rfl (fun q _ => by rw [show j + q * k + k = j + (q + 1) * k by ring])]
      rw [ht]; unfold ends
      have ea : ¬ free c mm (j + (a - 1) * k) := by rw [hfc]; omega
      have eb : ¬ free c mm (j + (b + 1) * k) := by rw [hfc]; omega
      have ia : inR c (j + (a - 1) * k) := by
        unfold inR; have : 0 ≤ (a - 1) * k := mul_nonneg (by omega) (by omega)
        have : (a - 1) * k ≤ (b + 1) * k := mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have ib : inR c (j + (b + 1) * k) := by
        unfold inR; have : 0 ≤ (b + 1) * k := mul_nonneg (by omega) (by omega)
        omega
      rw [hu _ ia ea, hu _ ib eb]
    rw [hprod] at bmax bmin
    exact ⟨bmin, bmax, by omega⟩
  · simp only [if_neg hcl]
    refine ⟨?_, ?_, by omega⟩
    · split_ifs at bmin <;> omega
    · split_ifs at bmax <;> omega

end chain

/-- The chain bounds of lag `k`, summed over the residues `0 <= j < k`. -/
noncomputable def umin (c mm k : ℤ) (u : ℤ → ℤ) : ℤ := ∑ j ∈ Ico 0 k, cmin c mm k j u
noncomputable def umax (c mm k : ℤ) (u : ℤ → ℤ) : ℤ := ∑ j ∈ Ico 0 k, cmax c mm k j u

lemma P_congr' {c mm : ℤ} {s u : ℤ → ℤ} (hu : ∀ i, inR c i → ¬ free c mm i → s i = u i) (i : ℤ) :
    P c mm s i = P c mm u i := by
  unfold P; split_ifs with hi
  · exact hu i hi.1 hi.2
  · rfl

/-- **The chain range.** For every sign sequence agreeing with `u` at the set positions, and `1 <= k <= 2c`:
`c0 + umin <= C_k <= c0 + umax`, with `C_k = c0 + umin (mod 2)`. -/
theorem chain_range {c mm : ℤ} (s u : ℤ → ℤ) (hmm : 0 ≤ mm) (hmc : mm ≤ c)
    (hsign : ∀ i, inR c i → s i = 1 ∨ s i = -1) (hu : ∀ i, inR c i → ¬ free c mm i → s i = u i)
    {k : ℤ} (hk : 0 < k) (hkc : k ≤ 2 * c) :
    c0 c mm u k + umin c mm k u ≤ corrZ c s k ∧ corrZ c s k ≤ c0 c mm u k + umax c mm k u ∧
    (corrZ c s k - (c0 c mm u k + umin c mm k u)) % 2 = 0 := by
  have hc0 : c0 c mm s k = c0 c mm u k := by unfold c0; simp only [P_congr' hu]
  have hU : corrZ c s k = c0 c mm u k
      + ∑ j ∈ Ico 0 k, ∑ q ∈ touchQ c mm k j, s (j + q * k) * s (j + q * k + k) := by
    rw [touch_sum s hmm (by omega), hc0, chain_split _ hk]
    congr 1; apply sum_congr rfl; intro j _
    unfold touchQ; simp only [sum_filter]
  have hb : ∀ j ∈ Ico 0 k, _ := fun j hj => by
    simp only [mem_Ico] at hj
    exact chain_bound (c := c) (mm := mm) (k := k) (j := j) s u hmm hmc hk hj.1 hj.2 hsign hu
  rw [hU]; unfold umin umax
  refine ⟨?_, ?_, ?_⟩
  · have := sum_le_sum (fun j hj => (hb j hj).1); linarith
  · have := sum_le_sum (fun j hj => (hb j hj).2.1); linarith
  · rw [show c0 c mm u k + ∑ j ∈ Ico 0 k, ∑ q ∈ touchQ c mm k j, s (j + q * k) * s (j + q * k + k)
        - (c0 c mm u k + ∑ j ∈ Ico 0 k, cmin c mm k j u)
        = ∑ j ∈ Ico 0 k, (∑ q ∈ touchQ c mm k j, s (j + q * k) * s (j + q * k + k) - cmin c mm k j u) by
      rw [sum_sub_distrib]; ring]
    apply Int.emod_emod_of_dvd _ (by norm_num : (2 : ℤ) ∣ 2) |>.symm.trans ?_
    rw [Int.emod_emod_of_dvd _ (by norm_num : (2 : ℤ) ∣ 2)]
    apply Int.emod_eq_zero_of_dvd
    apply dvd_sum; intro j hj
    exact Int.dvd_of_emod_eq_zero (hb j hj).2.2

lemma umax_sub_umin (c mm k : ℤ) (u : ℤ → ℤ) : (umax c mm k u - umin c mm k u) % 2 = 0 := by
  unfold umax umin
  rw [← sum_sub_distrib]
  apply Int.emod_eq_zero_of_dvd; apply dvd_sum; intro j _
  apply Int.dvd_of_emod_eq_zero
  unfold cmax cmin; split_ifs <;> omega

/-- The kernel's `lagterm`: the least `|C|` with `C` in `[lo, hi]` and `C = r (mod 4)` (ends moved by 2 when they
have the wrong residue; 4096 when none is left). -/
def lagterm (lo hi r : ℤ) : ℤ :=
  let lo' := if (lo - r) % 4 ≠ 0 then lo + 2 else lo
  let hi' := if (hi - r) % 4 ≠ 0 then hi - 2 else hi
  if lo' > hi' then 4096 else if lo' > 0 then lo' else if hi' < 0 then -hi' else 1

lemma lagterm_pos (lo hi r : ℤ) : 0 < lagterm lo hi r := by
  unfold lagterm; simp only; split_ifs <;> omega

/-- `lagterm` is a lower bound on `|C|` for every odd-residue `C` in the range with the parity of its ends. -/
theorem lagterm_le {lo hi r C : ℤ} (h1 : lo ≤ C) (h2 : C ≤ hi) (hp : (C - lo) % 2 = 0)
    (hq : (hi - lo) % 2 = 0) (hr : r % 2 = 1) (hC : C % 4 = r % 4) : lagterm lo hi r ≤ |C| := by
  unfold lagterm; simp only
  rcases abs_cases C with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> split_ifs <;> omega

/-- The kernel's chain term of lag `k` at a node with set values `u`. -/
noncomputable def chainTerm (c mm : ℤ) (u : ℤ → ℤ) (k : ℤ) : ℤ :=
  lagterm (c0 c mm u k + umin c mm k u) (c0 c mm u k + umax c mm k u) (2 * c + 1)

/-- **The chain term is a lower bound.** For every sign sequence agreeing with `u` at the set positions whose lag `k`
satisfies `C_k = N (mod 4)`: `chainTerm <= |C_k|`. -/
theorem chainTerm_le {c mm : ℤ} (s u : ℤ → ℤ) (hmm : 0 ≤ mm) (hmc : mm ≤ c)
    (hsign : ∀ i, inR c i → s i = 1 ∨ s i = -1) (hu : ∀ i, inR c i → ¬ free c mm i → s i = u i)
    {k : ℤ} (hk : 0 < k) (hkc : k ≤ 2 * c) (h4 : corrZ c s k % 4 = (2 * c + 1) % 4) :
    chainTerm c mm u k ≤ |corrZ c s k| := by
  obtain ⟨h1, h2, hp⟩ := chain_range s u hmm hmc hsign hu hk hkc
  have hq := umax_sub_umin c mm k u
  exact lagterm_le h1 h2 hp (by omega) (by omega) h4

/-- The number of terms of lag `k` that touch a free position (the kernels' `f = (N - k) - known`). -/
def nTouch (c mm k : ℤ) : ℕ := #((Ico 0 (2 * c + 1 - k)).filter (fun i => touch c mm k i))

/-- **The simple bound** (the frontier and the deepen pass): `|C_k - c0_k| <= f`, `C_k - c0_k = f (mod 2)`. -/
theorem simple_range {c mm : ℤ} (s u : ℤ → ℤ) (hmm : 0 ≤ mm) (hsign : ∀ i, inR c i → s i = 1 ∨ s i = -1)
    (hu : ∀ i, inR c i → ¬ free c mm i → s i = u i) {k : ℤ} (hk : 0 ≤ k) :
    |corrZ c s k - c0 c mm u k| ≤ nTouch c mm k ∧ (corrZ c s k - c0 c mm u k + nTouch c mm k) % 2 = 0 := by
  have hc0 : c0 c mm s k = c0 c mm u k := by unfold c0; simp only [P_congr' hu]
  rw [touch_sum s hmm hk, hc0, add_sub_cancel_left, ← sum_filter]
  have hterm : ∀ i ∈ (Ico 0 (2 * c + 1 - k)).filter (fun i => touch c mm k i),
      s i * s (i + k) = 1 ∨ s i * s (i + k) = -1 := by
    intro i hi; simp only [mem_filter, mem_Ico] at hi
    rcases hsign i (by unfold inR; omega) with a | a <;> rcases hsign (i + k) (by unfold inR; omega) with b | b <;>
      simp [a, b]
  obtain ⟨m, hm, hs, _⟩ := signs_sum_prod _ _ hterm
  unfold nTouch; rw [hs]
  exact ⟨by rw [abs_le]; constructor <;> omega, by omega⟩

/-- The frontier's term `max(|c| - f, 1)` (skew_bb.c `bound`) is at most `|C_k|` for every odd `C_k`. -/
theorem frontier_term_le {C c f : ℤ} (h : |C - c| ≤ f) (hodd : C % 2 = 1) : max (|c| - f) 1 ≤ |C| := by
  rw [abs_le] at h
  rcases abs_cases C with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases c with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rw [ha, hb] <;> apply max_le <;> omega

/-- The deepen pass's term (skew_bits.deepen): with `lo = c - f`, `hi = c + f`, the least value of residue `r`
modulo 4 at or above `lo` when `lo > 0`, the negative of the greatest at or below `hi` when `hi < 0`, else 1. -/
def deepenTerm (c f r : ℤ) : ℤ :=
  if c - f > 0 then (c - f) + (r - (c - f)) % 4 else if c + f < 0 then -((c + f) - ((c + f) - r) % 4) else 1

theorem deepenTerm_le {C c f r : ℤ} (h : |C - c| ≤ f) (hr : C % 4 = r % 4) (hodd : C % 2 = 1) :
    deepenTerm c f r ≤ |C| := by
  rw [abs_le] at h
  unfold deepenTerm
  rcases abs_cases C with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> split_ifs <;> omega

end Labs.Decomp
