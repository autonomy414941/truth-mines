module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

/-!
# Statements for the Rectilinear Crossing Number `cr_bar(K_n)`

Defines planar general position, convex position, the rectilinear crossing count `cr_bar(S)`, and
`RectilinearCrossingUpperBound`, together with the seven settled upper-bound claims for
`n ∈ {70, 74, 78, 85, 94, 96, 98}`.
-/

@[expose] public section

namespace TruthMines.Results.RectilinearCrossingNumber

abbrev Point := ℝ × ℝ

/-- Signed area (times 2) of the triangle `(p, q, r)`. -/
def orient (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- A finite planar point set is in general position when no three distinct points are collinear. -/
def GeneralPosition (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0

/-- Convex position of a finite planar point set. -/
def InConvexPosition (T : Finset Point) : Prop :=
  ∀ p ∈ T, p ∉ convexHull ℝ (T.erase p : Set Point)

/-- The rectilinear crossing number `cr_bar(S)` of a general-position set `S`, defined as the
number of 4-element subsets of `S` in convex position. -/
noncomputable def rectilinearCrossingCount (S : Finset Point) : ℕ := by
  classical
  exact ((S.powersetCard 4).filter InConvexPosition).card

/-- `RectilinearCrossingUpperBound n c` states that there exists an `n`-point general-position
planar configuration with at most `c` rectilinear crossings. -/
def RectilinearCrossingUpperBound (n c : ℕ) : Prop :=
  ∃ S : Finset Point, GeneralPosition S ∧ S.card = n ∧ rectilinearCrossingCount S ≤ c

def Claim.rectilinearCrossingBound70 : Prop :=
  RectilinearCrossingUpperBound 70 339235

def Claim.rectilinearCrossingBound74 : Prop :=
  RectilinearCrossingUpperBound 74 426372

def Claim.rectilinearCrossingBound78 : Prop :=
  RectilinearCrossingUpperBound 78 529257

def Claim.rectilinearCrossingBound85 : Prop :=
  RectilinearCrossingUpperBound 85 752963

def Claim.rectilinearCrossingBound94 : Prop :=
  RectilinearCrossingUpperBound 94 1136549

def Claim.rectilinearCrossingBound96 : Prop :=
  RectilinearCrossingUpperBound 96 1238547

def Claim.rectilinearCrossingBound98 : Prop :=
  RectilinearCrossingUpperBound 98 1347486

end TruthMines.Results.RectilinearCrossingNumber
