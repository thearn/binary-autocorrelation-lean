module

public import Labs.Cut

/-
Track 4: the skew-symmetric records, stated.

`SkewOptimal c E` says every skew-symmetric sign sequence of length `2c + 1` has energy at least `E`. The exhaustive
search (track4/results/skew125: 60 parts of the depth-22 frontier, run_box from frozen/r1/src, every node cut by
`node_cut_float` at `estar best c + 1/2`) supplies the computational half for N = 125: no completion below 846.
Knauer's sequence (track4/data/knauer-2004.txt) attains 846, so 846 is the skew optimum at N = 125.
The search is not replayed in Lean; this file fixes what was searched for and the kernel's threshold.
-/

@[expose] public section

namespace Labs

/-- Every skew-symmetric sign sequence of length `2c + 1` has energy at least `E`. -/
def SkewOptimal (c : ℕ) (E : ℤ) : Prop :=
  ∀ s : ℕ → ℤ, IsSign (2 * c + 1) s → IsSkew c s → E ≤ energy (2 * c + 1) s

/-- The N = 125 claim (c = 62): the statement the search settles. -/
def skew125 : Prop := SkewOptimal 62 846

/-- N = 125 (c = 62), best = 846: `estar = 838`, so the kernel's threshold is 838.5. -/
example : estar 846 62 = 838 := by decide

/-- Non-vacuity: the claim is about sequences that exist (+1, +1, -1 is skew at c = 1, with energy 1). -/
example : ¬ SkewOptimal 1 3 := by
  intro h
  have := h (fun i => if i = 2 then -1 else 1) skew_example.1 skew_example.2
  revert this; decide

end Labs
