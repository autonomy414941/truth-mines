module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Statements for Explicit and General Planar Erdős–Szekeres Upper Bounds (`ES(n)`)

Declares the planar general-position, convex-position, and `ErdosSzekeresForcing` vocabulary
together with all seventeen settled headline claims (`ES(9) ≤ 1278` through `ES(16) ≤ 17412932`
and the general shifted L-walk, overlapping shift-block, and 2D block-compressed upper bounds).
-/

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

/-- A point in the Euclidean plane `ℝ × ℝ`. -/
abbrev Point : Type := ℝ × ℝ

/-- Signed twice-area orientation determinant of an ordered triple of planar points.
Positive values correspond to counterclockwise (cup) turns; negative values to clockwise (cap)
turns when `p.1 < q.1 < r.1`. -/
def orient (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- A finite planar point set is in general position when no three distinct points are collinear. -/
def GeneralPosition (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → orient p q r ≠ 0

/-- A finite planar point set is in convex position when its vertices are convexly independent
over `ℝ` in the standard Mathlib sense (`ConvexIndependent ℝ`). -/
def InConvexPosition (T : Finset Point) : Prop :=
  ConvexIndependent ℝ (fun x : (T : Set Point) => (x : Point))

/-- `S` contains `n` points forming the vertices of a convex `n`-gon. -/
def HasConvexNGon (n : ℕ) (S : Finset Point) : Prop :=
  ∃ T ⊆ S, T.card = n ∧ InConvexPosition T

/-- `ErdosSzekeresForcing n N` asserts that every general-position planar set of at least `N`
points contains `n` points in convex position. -/
def ErdosSzekeresForcing (n N : ℕ) : Prop :=
  ∀ S : Finset Point, GeneralPosition S → N ≤ S.card → HasConvexNGon n S

/-- **Hereditary-Cycle Sharpened Explicit Nonagon Upper Bound (`ES(9) ≤ 1278`)**:
every general-position set of `1278` points in `ℝ²` contains `9` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `1508` by `230` points and `1384` by `106`
points). -/
def NonagonErdosSzekeresUpperBound1278 : Prop :=
  ErdosSzekeresForcing 9 1278

def Claim.nonagonErdosSzekeresUpperBound1278_proved : Prop :=
  NonagonErdosSzekeresUpperBound1278

/-- **Hereditary-Cycle Sharpened Explicit Decagon Upper Bound (`ES(10) ≤ 5144`)**:
every general-position set of `5144` points in `ℝ²` contains `10` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `5645` by `501` points and `5325` by `181`
points). -/
def DecagonErdosSzekeresUpperBound5144 : Prop :=
  ErdosSzekeresForcing 10 5144

def Claim.decagonErdosSzekeresUpperBound5144_proved : Prop :=
  DecagonErdosSzekeresUpperBound5144

/-- **Hereditary-Cycle Sharpened Explicit Hendecagon Upper Bound (`ES(11) ≤ 19992`)**:
every general-position set of `19992` points in `ℝ²` contains `11` points in convex position
(breaking the `20000` threshold: improving Nassajian Mojarrad & Vlachos 2016's `21309` by `1317`
points and `20409` by `417` points). -/
def HendecagonErdosSzekeresUpperBound19992 : Prop :=
  ErdosSzekeresForcing 11 19992

def Claim.hendecagonErdosSzekeresUpperBound19992_proved : Prop :=
  HendecagonErdosSzekeresUpperBound19992

/-- **Direct-Projective Nonagon Upper Bound (`ES(9) ≤ 1384`)** (retained catalog entry; sharpened
further to `1278` by `NonagonErdosSzekeresUpperBound1278`). -/
def NonagonErdosSzekeresUpperBound1384 : Prop :=
  ErdosSzekeresForcing 9 1384

def Claim.nonagonErdosSzekeresUpperBound1384_proved : Prop :=
  NonagonErdosSzekeresUpperBound1384

/-- **Direct-Projective Decagon Upper Bound (`ES(10) ≤ 5325`)** (retained catalog entry; sharpened
further to `5144` by `DecagonErdosSzekeresUpperBound5144`). -/
def DecagonErdosSzekeresUpperBound5325 : Prop :=
  ErdosSzekeresForcing 10 5325

def Claim.decagonErdosSzekeresUpperBound5325_proved : Prop :=
  DecagonErdosSzekeresUpperBound5325

/-- **Explicit 11-Gon Upper Bound (`ES(11) ≤ 20409`)** (retained catalog entry; sharpened further
to `19992` by `HendecagonErdosSzekeresUpperBound19992`). -/
def HendecagonErdosSzekeresUpperBound20409 : Prop :=
  ErdosSzekeresForcing 11 20409

def Claim.hendecagonErdosSzekeresUpperBound20409_proved : Prop :=
  HendecagonErdosSzekeresUpperBound20409

/-- **Explicit 12-Gon Upper Bound (`ES(12) ≤ 78561`)**:
every general-position set of `78561` points in `ℝ²` contains `12` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `80940` by `2379` points and `80830` by `2269`
points). -/
def DodecagonErdosSzekeresUpperBound78561 : Prop :=
  ErdosSzekeresForcing 12 78561

def Claim.dodecagonErdosSzekeresUpperBound78561_proved : Prop :=
  DodecagonErdosSzekeresUpperBound78561

/-- **Explicit 13-Gon Upper Bound (`ES(13) ≤ 303296`)**:
every general-position set of `303296` points in `ℝ²` contains `13` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `308960` by `5664` points and `308102` by `4806`
points). -/
def TridecagonErdosSzekeresUpperBound303296 : Prop :=
  ErdosSzekeresForcing 13 303296

def Claim.tridecagonErdosSzekeresUpperBound303296_proved : Prop :=
  TridecagonErdosSzekeresUpperBound303296

/-- **Sharpened Explicit 14-Gon Upper Bound (`ES(14) ≤ 1172186`)**:
every general-position set of `1172186` points in `ℝ²` contains `14` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `1184120` by `11934` points and `1174542` by `2356`
points). -/
def Claim.erdos_szekeres_14_le_1172186 : Prop :=
  ErdosSzekeresForcing 14 1172186

def TetradecagonErdosSzekeresUpperBound1172186 : Prop :=
  ErdosSzekeresForcing 14 1172186

def Claim.tetradecagonErdosSzekeresUpperBound1172186_proved : Prop :=
  TetradecagonErdosSzekeresUpperBound1172186

/-- **Explicit 14-Gon Upper Bound (`ES(14) ≤ 1174542`)** (retained catalog entry; sharpened further
to `1172186` by `TetradecagonErdosSzekeresUpperBound1172186`). -/
def TetradecagonErdosSzekeresUpperBound1174542 : Prop :=
  ErdosSzekeresForcing 14 1174542

def Claim.tetradecagonErdosSzekeresUpperBound1174542_proved : Prop :=
  TetradecagonErdosSzekeresUpperBound1174542

/-- **Explicit 15-Gon Upper Bound (`ES(15) ≤ 4511665`)**:
every general-position set of `4511665` points in `ℝ²` contains `15` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `4553656` by `41991` points and `4525662` by
`13997` points). -/
def PentadecagonErdosSzekeresUpperBound4511665 : Prop :=
  ErdosSzekeresForcing 15 4511665

def Claim.pentadecagonErdosSzekeresUpperBound4511665_proved : Prop :=
  PentadecagonErdosSzekeresUpperBound4511665

/-- **Explicit 16-Gon Upper Bound (`ES(16) ≤ 17412932`)**:
every general-position set of `17412932` points in `ℝ²` contains `16` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `17562158` by `149226` points and `17462674` by
`49742` points). -/
def HexadecagonErdosSzekeresUpperBound17412932 : Prop :=
  ErdosSzekeresForcing 16 17412932

def Claim.hexadecagonErdosSzekeresUpperBound17412932_proved : Prop :=
  HexadecagonErdosSzekeresUpperBound17412932

/-- **Shifted L-Walk + Overlapping Shift-Block General Erdős–Szekeres Upper Bound (`n ≥ 9`)**:
for every `n ≥ 9`, every general-position planar point set of size
`C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - ((n - 2) * C(2n - 10, n - 2) + C(n - 6, 2) - 1) / C(n - 6, 2) - ((2n - 10).choose (n - 3) + (n - 7)) / (n - 6)`
contains `n` points in convex position, strictly improving
`OverlappingShiftGeneralErdosSzekeresUpperBound` for every integer `n ≥ 9` by simultaneously
compressing `C_n` via shifted L-walk hereditary convex cycles and `D_n` via overlapping `4`-cap
shift blocks. -/
def ShiftedLWalkGeneralErdosSzekeresUpperBound : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) / (n - 6).choose 2 -
        ((2 * n - 10).choose (n - 3) + (n - 7)) / (n - 6))

def Claim.shiftedLWalkGeneralErdosSzekeresUpperBound_proved : Prop :=
  ShiftedLWalkGeneralErdosSzekeresUpperBound

/-- **Overlapping Shift-Block General Erdős–Szekeres Upper Bound (`n ≥ 8`)** (retained catalog
entry; sharpened for all `n ≥ 9` by `ShiftedLWalkGeneralErdosSzekeresUpperBound`). -/
def OverlappingShiftGeneralErdosSzekeresUpperBound : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) / (n - 6).choose 2)

def Claim.overlappingShiftGeneralErdosSzekeresUpperBound_proved : Prop :=
  OverlappingShiftGeneralErdosSzekeresUpperBound

/-- **Explicit Nonagon Upper Bound (`ES(9) ≤ 1443`)** (retained catalog entry; sharpened further to
`1278` by `NonagonErdosSzekeresUpperBound1278`). -/
def NonagonErdosSzekeresUpperBound1443 : Prop :=
  ErdosSzekeresForcing 9 1443

def Claim.nonagonErdosSzekeresUpperBound1443_proved : Prop :=
  NonagonErdosSzekeresUpperBound1443

/-- **2D Antitone Block-Compressed General Erdős–Szekeres Upper Bound (`n ≥ 7`)** (retained catalog
entry; sharpened for all `n ≥ 9` by `ShiftedLWalkGeneralErdosSzekeresUpperBound`). -/
def BlockCompressed2DGeneralErdosSzekeresUpperBound : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 7) / 3 + (n - 2)).choose (n - 2) * (n - 2))

def Claim.blockCompressed2DGeneralErdosSzekeresUpperBound_proved : Prop :=
  BlockCompressed2DGeneralErdosSzekeresUpperBound

end TruthMines.Results.PlanarHappyEndingProblem
