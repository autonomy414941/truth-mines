/-
Adapted from Green24/SharpGateDefs.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.Defs

/-!
# Clipping a quadratic at three intervals

The boundary problem reduces to an excess as a function of the middle
length. It is a concave quadratic plus three squared distances. Here `W`
is the total mass, `x` the smaller parity mass, and `T` a centered sum of
squares of the differences of the three pairs of outer lengths.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples.GateClip

noncomputable section

def center (W x : ℝ) : ℝ := (2*W - 3*x + W/250000)/5

def peak (W x T : ℝ) : ℝ := (5 * (center W x)^2 - x^2 - 3*T)/4

def base (k q z : ℝ) : ℝ := k - 5*(z-q)^2/4

/-- Squared distance from `z` to `[l,u]` when `l ≤ u`. -/
def cut (l u z : ℝ) : ℝ := (max (l-z) 0)^2 + (max (z-u) 0)^2

def excess (k q l₀ u₀ l₁ u₁ l₂ u₂ z : ℝ) : ℝ :=
  base k q z + 3*(cut l₀ u₀ z + cut l₁ u₁ z + cut l₂ u₂ z)/4

/-- `C` bounds the excess when just one clipping correction is retained. -/
def Single (k q l u W C : ℝ) : Prop :=
  ∀ ⦃z : ℝ⦄, 0 ≤ z → z ≤ W → base k q z + 3*cut l u z/4 ≤ C

/-- The two sufficient regimes: large minority or spread at zero minority. -/
def Regime (W x T C : ℝ) : Prop :=
  (5*W ≤ 16*x ∧ 2*W*x - W*x/250000 - 5*x^2 - 4*C ≤ T) ∨ (x = 0 ∧ 271*W^2 ≤ 1000*T)

/-- One-cut estimate using the geometric constraints on this interval. -/
def Estimate : Prop :=
  ∀ {W x T C l u : ℝ}, 0 ≤ x → 2*x ≤ W → 0 ≤ T → 0 ≤ C → Regime W x T C →
    0 ≤ l → l ≤ u → 3*(l-x/3)^2 ≤ 2*T →
    (u ≤ center W x → (499/100*center W x - 3*u)^2 ≤ 2*T) →
    Single (peak W x T) (center W x) l u W C

/-- Three one-cut estimates and the endpoints control the three-cut excess. -/
def Combine : Prop :=
  ∀ {k q l₀ u₀ l₁ u₁ l₂ u₂ W C : ℝ},
    Single k q l₀ u₀ W C → Single k q l₁ u₁ W C → Single k q l₂ u₂ W C →
    excess k q l₀ u₀ l₁ u₁ l₂ u₂ 0 ≤ C → excess k q l₀ u₀ l₁ u₁ l₂ u₂ W ≤ C →
    ∀ {z : ℝ}, 0 ≤ z → z ≤ W → excess k q l₀ u₀ l₁ u₁ l₂ u₂ z ≤ C

end

end TruthMines.Results.AffineTriples.GateClip
