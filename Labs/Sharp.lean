module

public import Labs.Skew

/-!
# The skew cuts stop at modulus 32

The skew energy modulo 32 is a function of the sum `S` (`energy_mod_thirtytwo_skew`). Modulo 64 it is not: at
`N = 121` and `N = 125` two skew-symmetric sequences with the same sum have energies differing by `32` modulo
`64`. So no congruence of the energy modulo 64 in terms of `S` alone exists at these lengths, and the
`S`-class cuts `skew121_cut32` and `skew125_cut32` are the strongest of their kind. The energies are checked
by kernel evaluation. Likewise at `N = 67` the general energy modulo 16 is `S₀² + S₁²` in the even and odd
sums, and modulo 32 it is not a function of `(S₀, S₁)`.
-/

@[expose] public section

open Finset

namespace Labs.Sharp

/-- The skew-symmetric sequence of length `2c + 1` with first half `h` (`s_0, …, s_c`). -/
def skewOf (c : ℕ) (h : List ℤ) (i : ℕ) : ℤ :=
  if i ≤ c then h.getD i 1 else (-1) ^ (i - c) * h.getD (2 * c - i) 1

/-- First half of a skew sequence of length 121, sum 1, energy 5740. -/
def h121a : List ℤ := [1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1]

/-- First half of a skew sequence of length 121, sum 1, energy 9228. -/
def h121b : List ℤ := [1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1]

lemma sign121a : ∀ i < 121, skewOf 60 h121a i = 1 ∨ skewOf 60 h121a i = -1 := by decide +kernel
lemma sign121b : ∀ i < 121, skewOf 60 h121b i = 1 ∨ skewOf 60 h121b i = -1 := by decide +kernel
lemma skew121a : IsSkew 60 (skewOf 60 h121a) := by unfold IsSkew; decide +kernel
lemma skew121b : IsSkew 60 (skewOf 60 h121b) := by unfold IsSkew; decide +kernel
lemma sum121a : ∑ i ∈ range 121, skewOf 60 h121a i = 1 := by decide +kernel
lemma sum121b : ∑ i ∈ range 121, skewOf 60 h121b i = 1 := by decide +kernel
lemma energy121a : ∑ k ∈ range (121 - 1), (∑ i ∈ range (121 - (k + 1)),
    skewOf 60 h121a i * skewOf 60 h121a (i + (k + 1))) ^ 2 = 5740 := by decide +kernel
lemma energy121b : ∑ k ∈ range (121 - 1), (∑ i ∈ range (121 - (k + 1)),
    skewOf 60 h121b i * skewOf 60 h121b (i + (k + 1))) ^ 2 = 9228 := by decide +kernel

/-- First half of a skew sequence of length 125, sum 5, energy 11134. -/
def h125a : List ℤ := [1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1]

/-- First half of a skew sequence of length 125, sum 5, energy 8798. -/
def h125b : List ℤ := [1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1]

lemma sign125a : ∀ i < 125, skewOf 62 h125a i = 1 ∨ skewOf 62 h125a i = -1 := by decide +kernel
lemma sign125b : ∀ i < 125, skewOf 62 h125b i = 1 ∨ skewOf 62 h125b i = -1 := by decide +kernel
lemma skew125a : IsSkew 62 (skewOf 62 h125a) := by unfold IsSkew; decide +kernel
lemma skew125b : IsSkew 62 (skewOf 62 h125b) := by unfold IsSkew; decide +kernel
lemma sum125a : ∑ i ∈ range 125, skewOf 62 h125a i = 5 := by decide +kernel
lemma sum125b : ∑ i ∈ range 125, skewOf 62 h125b i = 5 := by decide +kernel
lemma energy125a : ∑ k ∈ range (125 - 1), (∑ i ∈ range (125 - (k + 1)),
    skewOf 62 h125a i * skewOf 62 h125a (i + (k + 1))) ^ 2 = 11134 := by decide +kernel
lemma energy125b : ∑ k ∈ range (125 - 1), (∑ i ∈ range (125 - (k + 1)),
    skewOf 62 h125b i * skewOf 62 h125b (i + (k + 1))) ^ 2 = 8798 := by decide +kernel

/-- A sign sequence of length 67 with even and odd sums `-2, 5` and energy 1693. -/
def g67a : List ℤ := [-1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1]

lemma gsign67a : ∀ i < 67, g67a.getD i 1 = 1 ∨ g67a.getD i 1 = -1 := by decide +kernel
lemma geven67a : ∑ i ∈ range 67, (if i % 2 = 0 then g67a.getD i 1 else 0) = -2 := by decide +kernel
lemma godd67a : ∑ i ∈ range 67, (if i % 2 = 1 then g67a.getD i 1 else 0) = 5 := by decide +kernel
lemma genergy67a : ∑ k ∈ range (67 - 1), (∑ i ∈ range (67 - (k + 1)),
    g67a.getD i 1 * g67a.getD (i + (k + 1)) 1) ^ 2 = 1693 := by decide +kernel

/-- A sign sequence of length 67 with even and odd sums `-2, 5` and energy 2573. -/
def g67b : List ℤ := [-1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1]

lemma gsign67b : ∀ i < 67, g67b.getD i 1 = 1 ∨ g67b.getD i 1 = -1 := by decide +kernel
lemma geven67b : ∑ i ∈ range 67, (if i % 2 = 0 then g67b.getD i 1 else 0) = -2 := by decide +kernel
lemma godd67b : ∑ i ∈ range 67, (if i % 2 = 1 then g67b.getD i 1 else 0) = 5 := by decide +kernel
lemma genergy67b : ∑ k ∈ range (67 - 1), (∑ i ∈ range (67 - (k + 1)),
    g67b.getD i 1 * g67b.getD (i + (k + 1)) 1) ^ 2 = 2573 := by decide +kernel

/-- A sign sequence of length 68 with key (0, 2, -1) and energy 1842. -/
def g68a : List ℤ := [-1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1]

lemma gsign68a : ∀ i < 68, g68a.getD i 1 = 1 ∨ g68a.getD i 1 = -1 := by decide +kernel
lemma geven68a : ∑ i ∈ range 68, (if i % 2 = 0 then g68a.getD i 1 else 0) = 0 := by decide +kernel
lemma godd68a : ∑ i ∈ range 68, (if i % 2 = 1 then g68a.getD i 1 else 0) = 2 := by decide +kernel
lemma genergy68a : ∑ k ∈ range (68 - 1), (∑ i ∈ range (68 - (k + 1)),
    g68a.getD i 1 * g68a.getD (i + (k + 1)) 1) ^ 2 = 1842 := by decide +kernel

/-- A sign sequence of length 68 with key (0, 2, -1) and energy 1890. -/
def g68b : List ℤ := [-1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1]

lemma gsign68b : ∀ i < 68, g68b.getD i 1 = 1 ∨ g68b.getD i 1 = -1 := by decide +kernel
lemma geven68b : ∑ i ∈ range 68, (if i % 2 = 0 then g68b.getD i 1 else 0) = 0 := by decide +kernel
lemma godd68b : ∑ i ∈ range 68, (if i % 2 = 1 then g68b.getD i 1 else 0) = 2 := by decide +kernel
lemma genergy68b : ∑ k ∈ range (68 - 1), (∑ i ∈ range (68 - (k + 1)),
    g68b.getD i 1 * g68b.getD (i + (k + 1)) 1) ^ 2 = 1890 := by decide +kernel

/-- A sign sequence of length 69 with key (3, 4) and energy 1922. -/
def g69a : List ℤ := [-1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1]

lemma gsign69a : ∀ i < 69, g69a.getD i 1 = 1 ∨ g69a.getD i 1 = -1 := by decide +kernel
lemma geven69a : ∑ i ∈ range 69, (if i % 2 = 0 then g69a.getD i 1 else 0) = 3 := by decide +kernel
lemma godd69a : ∑ i ∈ range 69, (if i % 2 = 1 then g69a.getD i 1 else 0) = 4 := by decide +kernel
lemma genergy69a : ∑ k ∈ range (69 - 1), (∑ i ∈ range (69 - (k + 1)),
    g69a.getD i 1 * g69a.getD (i + (k + 1)) 1) ^ 2 = 1922 := by decide +kernel

/-- A sign sequence of length 69 with key (3, 4) and energy 3090. -/
def g69b : List ℤ := [-1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1]

lemma gsign69b : ∀ i < 69, g69b.getD i 1 = 1 ∨ g69b.getD i 1 = -1 := by decide +kernel
lemma geven69b : ∑ i ∈ range 69, (if i % 2 = 0 then g69b.getD i 1 else 0) = 3 := by decide +kernel
lemma godd69b : ∑ i ∈ range 69, (if i % 2 = 1 then g69b.getD i 1 else 0) = 4 := by decide +kernel
lemma genergy69b : ∑ k ∈ range (69 - 1), (∑ i ∈ range (69 - (k + 1)),
    g69b.getD i 1 * g69b.getD (i + (k + 1)) 1) ^ 2 = 3090 := by decide +kernel

/-- A sign sequence of length 70 with key (-3, -5, 1) and energy 2071. -/
def g70a : List ℤ := [1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1]

lemma gsign70a : ∀ i < 70, g70a.getD i 1 = 1 ∨ g70a.getD i 1 = -1 := by decide +kernel
lemma geven70a : ∑ i ∈ range 70, (if i % 2 = 0 then g70a.getD i 1 else 0) = -3 := by decide +kernel
lemma godd70a : ∑ i ∈ range 70, (if i % 2 = 1 then g70a.getD i 1 else 0) = -5 := by decide +kernel
lemma genergy70a : ∑ k ∈ range (70 - 1), (∑ i ∈ range (70 - (k + 1)),
    g70a.getD i 1 * g70a.getD (i + (k + 1)) 1) ^ 2 = 2071 := by decide +kernel

/-- A sign sequence of length 70 with key (-3, -5, 1) and energy 2791. -/
def g70b : List ℤ := [-1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1]

lemma gsign70b : ∀ i < 70, g70b.getD i 1 = 1 ∨ g70b.getD i 1 = -1 := by decide +kernel
lemma geven70b : ∑ i ∈ range 70, (if i % 2 = 0 then g70b.getD i 1 else 0) = -3 := by decide +kernel
lemma godd70b : ∑ i ∈ range 70, (if i % 2 = 1 then g70b.getD i 1 else 0) = -5 := by decide +kernel
lemma genergy70b : ∑ k ∈ range (70 - 1), (∑ i ∈ range (70 - (k + 1)),
    g70b.getD i 1 * g70b.getD (i + (k + 1)) 1) ^ 2 = 2791 := by decide +kernel

/-- A sign sequence of length 71 with key (-2, 5) and energy 3391. -/
def g71a : List ℤ := [1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1]

lemma gsign71a : ∀ i < 71, g71a.getD i 1 = 1 ∨ g71a.getD i 1 = -1 := by decide +kernel
lemma geven71a : ∑ i ∈ range 71, (if i % 2 = 0 then g71a.getD i 1 else 0) = -2 := by decide +kernel
lemma godd71a : ∑ i ∈ range 71, (if i % 2 = 1 then g71a.getD i 1 else 0) = 5 := by decide +kernel
lemma genergy71a : ∑ k ∈ range (71 - 1), (∑ i ∈ range (71 - (k + 1)),
    g71a.getD i 1 * g71a.getD (i + (k + 1)) 1) ^ 2 = 3391 := by decide +kernel

/-- A sign sequence of length 71 with key (-2, 5) and energy 4527. -/
def g71b : List ℤ := [1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1]

lemma gsign71b : ∀ i < 71, g71b.getD i 1 = 1 ∨ g71b.getD i 1 = -1 := by decide +kernel
lemma geven71b : ∑ i ∈ range 71, (if i % 2 = 0 then g71b.getD i 1 else 0) = -2 := by decide +kernel
lemma godd71b : ∑ i ∈ range 71, (if i % 2 = 1 then g71b.getD i 1 else 0) = 5 := by decide +kernel
lemma genergy71b : ∑ k ∈ range (71 - 1), (∑ i ∈ range (71 - (k + 1)),
    g71b.getD i 1 * g71b.getD (i + (k + 1)) 1) ^ 2 = 4527 := by decide +kernel

end Labs.Sharp
