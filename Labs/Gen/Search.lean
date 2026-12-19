module

public import Labs.Gen.Symmetry
public import Labs.Gen.Trellis

/-
The general search and what its run proves.

A node (depth m, set signs u) is settled for `best` when every completion has energy at least `best`. A node is
settled when one of its certificates exceeds `estar4 N best`: the chain of per-lag bounds (`settled_chain`), the box
certificate (`settled_box`) or the trellis certificate (`settled_trellis`); or when its four children, which set
s_m and s_{N-1-m}, are all settled (`settled_split`). If every row kept by the symmetry filter at the root depth is
settled, no sequence has energy below `best` (`no_better`). `labs67`: for N = 67 and best = 241, the statement the
record run's tree of cuts establishes (`kernel` in claims-general.yaml), with a sequence of energy 241 (`seq67`), so
241 is the least energy at length 67 once the run's cuts are granted.
-/

@[expose] public section

open Finset

namespace Labs.Gen

/-- Every completion of the node has energy at least `best`. -/
def Settled (N : ℕ) (best : ℤ) (m : ℕ) (u : ℕ → ℤ) : Prop :=
  ∀ s, IsSign N s → Agree N m s u → best ≤ energy N s

/-- The child of a node that sets `s_m = a` and `s_{N-1-m} = b`. -/
def child (N m : ℕ) (u : ℕ → ℤ) (a b : ℤ) : ℕ → ℤ := fun i => if i = m then a else if i = N - 1 - m then b else u i

variable {N m : ℕ} {u : ℕ → ℤ} {best : ℤ}

/-- **Branching.** A node with at least two free signs is settled when its four children are. -/
theorem settled_split (h : 2 * m + 2 ≤ N)
    (hc : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → Settled N best (m + 1) (child N m u a b)) :
    Settled N best m u := by
  intro s hs hA
  refine hc (s m) (s (N - 1 - m)) (hs m (by omega)) (hs _ (by omega)) s hs ?_
  intro i hi hnf
  unfold child
  by_cases e1 : i = m
  · subst e1; simp
  · by_cases e2 : i = N - 1 - m
    · subst e2; simp [e1]
    · simp only [e1, e2, if_false]
      apply hA i hi
      unfold IsFree at hnf ⊢; omega

lemma lagLB_nonneg (N m : ℕ) (u : ℕ → ℤ) (k : ℕ) : 0 ≤ lagLB N m u k := by
  unfold lagLB
  exact le_trans (Int.emod_nonneg _ (by norm_num)) (le_trans (le_max_right _ _) (le_max_left _ _))

/-- **Chain cut** (the kernel's `E > pthr`). -/
theorem settled_chain (h2m : 2 * m ≤ N)
    (hcut : estar4 N best < ∑ i ∈ range (N - 1), lagLB N m u (i + 1) ^ 2) : Settled N best m u := by
  intro s hs hA
  apply le_of_estar4_lt hs
  refine lt_of_lt_of_le hcut ?_
  unfold energy
  apply sum_le_sum; intro i hi; rw [mem_range] at hi
  rw [← sq_abs (corr N s (i + 1))]
  exact pow_le_pow_left₀ (lagLB_nonneg N m u (i + 1)) (lagLB_le hs hA h2m (by omega)) 2

/-- **Box cut.** `v` is the value the kernel compares, within `err` of the box certificate at some `y`, `lambda`. -/
theorem settled_box (h2m : 2 * m ≤ N) (y : FreeIdx N m → ℝ) (lam : Fin (N - 1) → ℝ) {v err : ℝ}
    (herr : |v - ((boxNode N m u (fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))).fw y lam -
      ∑ t, fySlack ((boxNode N m u (fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))).Q t)
        ((boxNode N m u (fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))).b t)
        ((boxNode N m u (fun t => ((max (lagLB N m u (t.val + 1)) 0 : ℤ) : ℝ))).x y t) (lam t))| ≤ err)
    (hv : (estar4 N best : ℝ) < v - err) : Settled N best m u :=
  fun _ hs hA => box_cut hs hA h2m y lam herr hv

/-- **Trellis cut.** `v` is within `err` of the trellis value with the kernel's per-lag bounds and a valid
conjugate. -/
theorem settled_trellis (hF : 2 * m + 2 ≤ N) {lam : ℕ → ℝ} {ψ : ℝ → ℤ → ℤ → ℝ} (hψ : PsiValid ψ) {v err : ℝ}
    (herr : |v - trellis N m u lam (fun k => max (lagLB N m u k) 0) ψ| ≤ err)
    (hv : (estar4 N best : ℝ) < v - err) : Settled N best m u := by
  intro s hs hA
  apply le_of_estar4_lt hs
  have hb : ∀ k, 1 ≤ k → k < N → max (lagLB N m u k) 0 ≤ |corr N s k| := fun k _ hk =>
    max_le (lagLB_le hs hA (by omega) (by omega)) (abs_nonneg _)
  have ht := trellis_le (lam := lam) hs hA hF hψ hb
  have h1 := (abs_le.mp herr).2
  have : (estar4 N best : ℝ) < energy N s := by linarith
  exact_mod_cast this

/-- **The search proves the bound.** If every row kept by the symmetry filter at depth `d` is settled, every ±1
sequence of length `N` has energy at least `best`. -/
theorem no_better {d : ℕ} (hd : 2 ≤ d) (hdN : 2 * d ≤ N)
    (hroot : ∀ r : ℕ → ℤ, IsSign N r → Kept N d r → Kept N 2 r → Settled N best d r) :
    ∀ s, IsSign N s → best ≤ energy N s := by
  intro s hs
  obtain ⟨g, hsg, hE, hk, hk2⟩ := orbit_cover hd hdN hs
  rw [← hE]
  exact hroot _ hsg hk hk2 _ hsg (fun _ _ _ => rfl)

/-- The root hypothesis of `no_better` is no stronger than its conclusion. -/
theorem settled_of_all (h : ∀ s, IsSign N s → best ≤ energy N s) : Settled N best m u :=
  fun s hs _ => h s hs

/-! The record at N = 67. -/

/-- A sequence of length 67 with energy 241 (Packebusch and Mertens 2016, `data/optimal-sequences-pm2016.json`). -/
def seq67L : List ℤ :=
  [1,1,1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1,-1,1,1,1,-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1,1,1,-1,1,1,
   -1,-1,1,-1,-1,1,1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1]

/-- `seq67L` as a sequence. -/
def seq67 : ℕ → ℤ := fun i => seq67L.getD i 0

theorem seq67_sign : IsSign 67 seq67 := by
  intro i hi
  interval_cases i <;> simp [seq67, seq67L]

set_option maxRecDepth 100000 in
/-- The energy of `seq67`, by evaluation. -/
theorem seq67_energy : energy 67 seq67 = 241 := by
  decide

/-- The cut threshold at N = 67 for best 241: E = 1 (mod 4), so E < 241 means E <= 237. -/
theorem estar4_67 : estar4 67 241 = 237 := by decide

/-- Non-vacuity: `seq67` is a ±1 sequence that completes its own depth-11 row. -/
theorem node67 : IsSign 67 seq67 ∧ Agree 67 11 seq67 seq67 := ⟨seq67_sign, fun _ _ _ => rfl⟩

/-- **N = 67.** If every row kept at depth 11 is settled for 241 (what the record run's cuts establish), no sequence
of length 67 has energy below 241, and `seq67` has energy 241: 241 is the least energy at length 67. -/
theorem labs67 (hroot : ∀ r : ℕ → ℤ, IsSign 67 r → Kept 67 11 r → Kept 67 2 r → Settled 67 241 11 r) :
    (∀ s, IsSign 67 s → 241 ≤ energy 67 s) ∧ ∃ s, IsSign 67 s ∧ energy 67 s = 241 :=
  ⟨no_better (by norm_num) (by norm_num) hroot, seq67, seq67_sign, seq67_energy⟩

/-- The known sequence of length 69 with energy 274 (the 2004 table's first listed sequence, expanded). -/
def seq69L : List ℤ :=
  [1,1,1,1,1,1,1,1,1,1,1,-1,1,-1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1,1,1,1,-1]

/-- `seq69L` as a sequence. -/
def seq69 : ℕ → ℤ := fun i => seq69L.getD i 0

theorem seq69_sign : IsSign 69 seq69 := by
  intro i hi
  interval_cases i <;> simp [seq69, seq69L]

set_option maxRecDepth 100000 in
/-- The energy of `seq69`, by evaluation. -/
theorem seq69_energy : energy 69 seq69 = 274 := by
  decide

/-- The cut threshold at N = 69 for best 274: E = 2 (mod 4), so E < 274 means E <= 270. -/
theorem estar4_69 : estar4 69 274 = 270 := by decide

/-- **N = 69.** If every row kept at depth 11 is settled for 274 (what the record run's cuts establish), no sequence
of length 69 has energy below 274, and `seq69` has energy 274: 274 is the least energy at length 69. -/
theorem labs69 (hroot : ∀ r : ℕ → ℤ, IsSign 69 r → Kept 69 11 r → Kept 69 2 r → Settled 69 274 11 r) :
    (∀ s, IsSign 69 s → 274 ≤ energy 69 s) ∧ ∃ s, IsSign 69 s ∧ energy 69 s = 274 :=
  ⟨no_better (by norm_num) (by norm_num) hroot, seq69, seq69_sign, seq69_energy⟩

/-- The known sequence of length 68 with energy 250 (the 2004 table's first listed sequence, expanded). -/
def seq68L : List ℤ :=
  [1,1,1,1,1,1,1,1,1,1,-1,1,-1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1,1,1,1,-1]

/-- `seq68L` as a sequence. -/
def seq68 : ℕ → ℤ := fun i => seq68L.getD i 0

theorem seq68_sign : IsSign 68 seq68 := by
  intro i hi
  interval_cases i <;> simp [seq68, seq68L]

set_option maxRecDepth 100000 in
/-- The energy of `seq68`, by evaluation. -/
theorem seq68_energy : energy 68 seq68 = 250 := by
  decide

/-- The cut threshold at N = 68 for best 250: E = 2 (mod 4), so E < 250 means E <= 246. -/
theorem estar4_68 : estar4 68 250 = 246 := by decide

/-- **N = 68.** If every row kept at depth 11 is settled for 250 (what the record run's cuts establish), no sequence
of length 68 has energy below 250, and `seq68` has energy 250: 250 is the least energy at length 68. -/
theorem labs68 (hroot : ∀ r : ℕ → ℤ, IsSign 68 r → Kept 68 11 r → Kept 68 2 r → Settled 68 250 11 r) :
    (∀ s, IsSign 68 s → 250 ≤ energy 68 s) ∧ ∃ s, IsSign 68 s ∧ energy 68 s = 250 :=
  ⟨no_better (by norm_num) (by norm_num) hroot, seq68, seq68_sign, seq68_energy⟩

/-- The known sequence of length 70 with energy 295 (the 2004 table's first listed sequence, expanded). -/
def seq70L : List ℤ :=
  [1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1,-1,1,1,1,1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1,-1,1,1]

/-- `seq70L` as a sequence. -/
def seq70 : ℕ → ℤ := fun i => seq70L.getD i 0

theorem seq70_sign : IsSign 70 seq70 := by
  intro i hi
  interval_cases i <;> simp [seq70, seq70L]

set_option maxRecDepth 100000 in
/-- The energy of `seq70`, by evaluation. -/
theorem seq70_energy : energy 70 seq70 = 295 := by
  decide

/-- **N = 70.** If every row kept at depth 11 is settled for 295 (what the record run's cuts establish, at the mod-4
threshold `estar4 70 295 = 291`, `estar4_70` in Mod8.lean), no sequence of length 70 has energy below 295, and
`seq70` has energy 295: 295 is the least energy at length 70. -/
theorem labs70 (hroot : ∀ r : ℕ → ℤ, IsSign 70 r → Kept 70 11 r → Kept 70 2 r → Settled 70 295 11 r) :
    (∀ s, IsSign 70 s → 295 ≤ energy 70 s) ∧ ∃ s, IsSign 70 s ∧ energy 70 s = 295 :=
  ⟨no_better (by norm_num) (by norm_num) hroot, seq70, seq70_sign, seq70_energy⟩

/-- The known sequence of length 71 with energy 275 (the 2004 table's first listed sequence, expanded). -/
def seq71L : List ℤ :=
  [1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1,-1,1,1,1,1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1,-1,1,-1,-1,1,1,1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1,-1,1,1,-1]

/-- `seq71L` as a sequence. -/
def seq71 : ℕ → ℤ := fun i => seq71L.getD i 0

theorem seq71_sign : IsSign 71 seq71 := by
  intro i hi
  interval_cases i <;> simp [seq71, seq71L]

set_option maxRecDepth 100000 in
/-- The energy of `seq71`, by evaluation. -/
theorem seq71_energy : energy 71 seq71 = 275 := by
  decide

/-- The cut threshold at N = 71 for best 275: E = 3 (mod 4), so E < 275 means E <= 271. -/
theorem estar4_71 : estar4 71 275 = 271 := by decide

/-- **N = 71.** If every row kept at depth 11 is settled for 275 (what the record run's cuts establish), no sequence
of length 71 has energy below 275, and `seq71` has energy 275: 275 is the least energy at length 71. -/
theorem labs71 (hroot : ∀ r : ℕ → ℤ, IsSign 71 r → Kept 71 11 r → Kept 71 2 r → Settled 71 275 11 r) :
    (∀ s, IsSign 71 s → 275 ≤ energy 71 s) ∧ ∃ s, IsSign 71 s ∧ energy 71 s = 275 :=
  ⟨no_better (by norm_num) (by norm_num) hroot, seq71, seq71_sign, seq71_energy⟩

end Labs.Gen
