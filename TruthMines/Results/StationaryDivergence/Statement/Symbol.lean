module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus

/-! # The stationary principal symbol

Work in a signed orthonormal five-frame. The spacelike Killing vector
is parallel to the last frame member at the test point. All indexed
quantities below are covariant, except for the output of the connection
variation. No assumption about the background Weyl tensor is used. -/
@[expose] public noncomputable section
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StationaryDivergence

abbrev I := Fin 5
abbrev Cov := I → ℝ
abbrev Two := I → Cov

def ε (i : I) : ℝ := if i = 0 then -1 else 1

def pair (k l : Cov) : ℝ := ∑ i, ε i * k i * l i

def tr (h : Two) : ℝ := ∑ i, ε i * h i i

def row (k : Cov) (h : Two) : Cov := fun j => ∑ i, ε i * k i * h i j

/-- Infinitesimal coordinate action at principal level, without a half. -/
def gauge (k u : Cov) : Two := fun i j => k i * u j + k j * u i

/-- Principal connection variation on a symmetric two-tensor. -/
def connVar (k : Cov) (h : Two) (a i j : I) : ℝ :=
   ε a * (k i * h j a + k j * h i a - k a * h i j) / 2

/-- The principal symbol of the Ricci tensor, with the curvature and
contraction order of Core. The two connection product terms in Riemann
are lower order under variation. -/
def ric (k : Cov) (h : Two) : Two :=
  Coordinate.ricci (fun (_ : Unit) a b i j =>
    k i * connVar k h a j b - k j * connVar k h a i b) ()

/-- De Donder gauge covector. -/
def waveGauge (k : Cov) (h : Two) : Cov :=
  fun i => row k h i - k i * tr h / 2

/-- In the ergoregion an invariant phase has no last component. -/
def isRay (k : Cov) : Prop := k ≠ 0 ∧ k 4 = 0 ∧ pair k k = 0

def symmetric (h : Two) : Prop := ∀ i j, h i j = h j i

/-- A physical amplitude may be represented in transverse traceless gauge. -/
structure TT (k : Cov) (h : Two) : Prop where
  symm : symmetric h
  trace : tr h = 0
  transverse : row k h = 0

/-- The order-one invariant on a stationary wave is half this two-form,
times the length of the spacelike Killing value. -/
def spin (k : Cov) (h : Two) : Two := fun i j => k i * h j 4 - k j * h i 4

end TruthMines.Results.StationaryDivergence
