/-
Adapted from Green24/SharpHighDefs.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.Defs

/-!
# Interfaces for the interior high-price comparison

As `a` varies, the second parity's contribution, and hence `allowance`,
remain fixed. `Edge` controls the boundary in total mass and gap, `PairStep`
reduces the number of positive entries, and `Single` controls the last entry.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples.Hi

noncomputable section

/-- Fixed masses for the high-price comparison. -/
structure Data (b c d : Tri) (y v w : ℝ) : Prop where
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  split : b = c + d
  total : tot b = y
  hy : 0 < y
  hw : 0 ≤ w
  hwv : w ≤ v
  hz : v + w ≤ y

/-- The closed domain on which the mixed score is needed. -/
structure Inside (a b : Tri) (y : ℝ) : Prop where
  ha : 0 ≤ a
  ht : tot a ≤ y / 2
  hg : 0 ≤ gap a b (tot a) y

def score (a b c d : Tri) (y v w : ℝ) : ℝ :=
  mix a c d v w - 2 * tot a * (v+w) + tot a * (v+w)/1000000 - gap a b (tot a) y

def allowance (b c d : Tri) (y v w : ℝ) : ℝ :=
  max 0 (2*y*(v+w) - (v+w)^2 - (v+w)^2/1000000 - mix b d c v w)

def Edge (b c d : Tri) (y v w : ℝ) : Prop :=
  ∀ {a : Tri}, Inside a b y → (tot a = y/2 ∨ gap a b (tot a) y = 0) →
    score a b c d y v w ≤ allowance b c d y v w

/-- Score when the varying triple is `(s,0,0)`, `p=b₀`, `c=c₁`, `d=d₁`. -/
def arcVal (p y c d v w s : ℝ) : ℝ :=
  3 * (phi s v d + phi s w c) - 2*s*(v+w) - (s*y - 3*(s*p)/2 - 3*s^2/4)

/-- Endpoints suffice unless the vertex is in both triangle branches. -/
def Arc : Prop :=
  ∀ {p y c d v w s U M m : ℝ}, 0 ≤ c → 0 ≤ d → 0 ≤ v → 0 ≤ w → 0 ≤ s → s ≤ U →
    3*m = 3*(p+c+d) - (v+w) - 2*y →
    arcVal p y c d v w 0 ≤ M → arcVal p y c d v w U ≤ M →
    (0 ≤ m → m ≤ U → |v-d| ≤ m → m ≤ v+d → |w-c| ≤ m → m ≤ w+c →
      3*(m^2 - (v-d)^2 - (w-c)^2)/4 ≤ M) →
    arcVal p y c d v w s ≤ M

/-- Interior comparison with only the zeroth entry allowed to be nonzero. -/
def Single : Prop :=
  ∀ {a b c d : Tri} {y v w : ℝ}, Data b c d y v w → Edge b c d y v w →
    Inside a b y → a 1 = 0 → a 2 = 0 → score a b c d y v w ≤ allowance b c d y v w

/-- Vary entries zero and one by equal amounts while keeping entry two fixed. -/
def PairStep : Prop :=
  ∀ {a b c d : Tri} {y v w : ℝ}, Data b c d y v w → Edge b c d y v w →
    Inside a b y →
    (∀ {u : Tri}, Inside u b y → u 2 = a 2 → (u 0 = 0 ∨ u 1 = 0) →
      score u b c d y v w ≤ allowance b c d y v w) →
    score a b c d y v w ≤ allowance b c d y v w

end

end TruthMines.Results.AffineTriples.Hi
