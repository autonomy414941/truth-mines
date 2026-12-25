module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Statements for Heilbronn Triangle Bounds in the Unit Square and Unit Disk

Defines planar triangle area (`Plane`, `triangleArea`, `signedArea`, `triangleAreas`), the unit
square and unit disk Heilbronn numbers (`heilbronnNumber`, `diskHeilbronnNumber`,
`diskConvexHeilbronnNumber`, `diskConvexPositionValue`), Beyleveld's algebraic `recordArea`,
the seven-point centered equilateral pair (`UnitQuarterTurn`, `centeredTrianglePair`), and the
headline claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HeilbronnTriangle

abbrev Plane := EuclideanSpace ℝ (Fin 2)

local instance planeRankTwoStmt : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩

def unitSquare : Set Plane := {p | ∀ i, p i ∈ Set.Icc 0 1}

/-- Unsigned triangle area from the Euclidean area form in the standard orientation. -/
noncomputable def triangleArea (p q r : Plane) : ℝ :=
  |(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.areaForm (q - p) (r - p)| / 2

/-- Areas of all triangles with three distinct vertices in a finite configuration. -/
def triangleAreas (S : Finset Plane) : Set ℝ :=
  {v | ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ triangleArea p q r = v}

/-- The Heilbronn number of the unit square for configurations of cardinality `n`. -/
noncomputable def heilbronnNumber (n : ℕ) : ℝ :=
  sSup {v | ∃ S : Finset Plane, S.card = n ∧ ↑S ⊆ unitSquare ∧ IsLeast (triangleAreas S) v}

def areaPolynomial (t : ℝ) : ℝ := 320 * t ^ 3 + 768 * t ^ 2 - 60 * t + 1

/-- The smallest positive root of the cubic for the minimum triangle area. -/
noncomputable def recordArea : ℝ := sInf {t | 0 < t ∧ areaPolynomial t = 0}

/-- Signed Euclidean triangle area. -/
noncomputable def signedArea (p q r : Plane) : ℝ :=
  ((q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)) / 2

/-- Vertices `v : Fin h → Plane` in strictly counterclockwise convex position. -/
def IsCCWConvexPolygon {h : ℕ} (v : Fin h → Plane) : Prop :=
  ∀ i j k : Fin h, i < j → j < k → 0 < signedArea (v i) (v j) (v k)

/-- The closed unit disk in `Plane`. -/
def unitDisk : Set Plane := {p | ‖p‖ ≤ 1}

/-- Construct a planar point from explicit Cartesian coordinates. -/
def mkPlane (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

/-- The Heilbronn number of the closed unit disk for `n`-point configurations. -/
noncomputable def diskHeilbronnNumber (n : ℕ) : ℝ :=
  sSup {v | ∃ S : Finset Plane, S.card = n ∧ ↑S ⊆ unitDisk ∧ IsLeast (triangleAreas S) v}

/-- The convex-position Heilbronn number of the closed unit disk for `n` vertices in
counterclockwise convex position. -/
noncomputable def diskConvexHeilbronnNumber (n : ℕ) : ℝ :=
  sSup {v | ∃ f : Fin n → Plane, IsCCWConvexPolygon f ∧ (∀ i, f i ∈ unitDisk) ∧
    IsLeast (triangleAreas (Finset.univ.image f)) v}

/-- The minimum triangle area of an inscribed regular `n`-gon in the unit circle:
`2 sin(2π / n) sin²(π / n)`. -/
noncomputable def diskConvexPositionValue (n : ℕ) : ℝ :=
  2 * Real.sin (2 * Real.pi / n) * Real.sin (Real.pi / n) ^ 2

/-- An ordered pair of unit vectors at a positive right angle. -/
def UnitQuarterTurn (x y : Plane) : Prop :=
  ‖x‖ = 1 ∧ y 0 = -x 1 ∧ y 1 = x 0

/-- Two inscribed equilateral triangles differing by 30 degrees, plus the center. -/
noncomputable def centeredTrianglePair : Fin 7 → Plane :=
  ![mkPlane 1 0, mkPlane (Real.sqrt 3 / 2) (1 / 2), mkPlane (-1 / 2) (Real.sqrt 3 / 2),
    mkPlane (-Real.sqrt 3 / 2) (1 / 2), mkPlane (-1 / 2) (-Real.sqrt 3 / 2),
    mkPlane 0 (-1), mkPlane 0 0]

/-- Fourteen-point Beyleveld configuration in the closed unit square attaining `recordArea`. -/
def BeyleveldMinimum : Prop :=
  ∃ S : Finset Plane, S.card = 14 ∧ ↑S ⊆ unitSquare ∧ IsLeast (triangleAreas S) recordArea

def Claim.beyleveldMinimum_proved : Prop :=
  BeyleveldMinimum

/-- Exact algebraic lower bound for the unit-square Heilbronn number at fourteen points. -/
def Claim.recordArea_le_heilbronnNumber : Prop :=
  recordArea ≤ heilbronnNumber 14

/-- Exact formula for the convex-position Heilbronn number of the closed unit disk (`n ≥ 3`). -/
def Claim.diskConvexHeilbronnNumber_eq : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → diskConvexHeilbronnNumber n = diskConvexPositionValue n

/-- Exact three-point Heilbronn number of the closed unit disk. -/
def Claim.diskHeilbronnNumber_three : Prop :=
  diskHeilbronnNumber 3 = 3 * Real.sqrt 3 / 4

/-- Exact four-point Heilbronn number of the closed unit disk. -/
def Claim.diskHeilbronnNumber_four : Prop :=
  diskHeilbronnNumber 4 = 1

/-- Exact five-point Heilbronn number of the closed unit disk. -/
def UnitDiskHeilbronnFive : Prop :=
  diskHeilbronnNumber 5 = Real.sqrt (50 - 10 * Real.sqrt 5) / 8

def Claim.unitDiskHeilbronnFive_proved : Prop :=
  UnitDiskHeilbronnFive

/-- Exact six-point Heilbronn number of the closed unit disk. -/
def UnitDiskHeilbronnSix : Prop :=
  diskHeilbronnNumber 6 = Real.sqrt 3 / 4

def Claim.unitDiskHeilbronnSix_proved : Prop :=
  UnitDiskHeilbronnSix

/-- Strict phase transition at `n = 8` in the closed unit disk. -/
def Claim.diskConvexHeilbronnNumber_eight_lt_diskHeilbronnNumber_eight : Prop :=
  diskConvexHeilbronnNumber 8 < diskHeilbronnNumber 8

/-- Sharp `1/4` bound and rigidity for the alternating seven-point disk orientation. -/
def Claim.disk_alternating_bound : Prop :=
  ∀ {p a b c d e f : Plane} {m : ℝ}, 0 < m →
    a ∈ unitDisk → b ∈ unitDisk → c ∈ unitDisk →
    d ∈ unitDisk → e ∈ unitDisk → f ∈ unitDisk →
    m ≤ signedArea p a b → m ≤ signedArea p e b →
    m ≤ signedArea p e f → m ≤ signedArea p c f →
    m ≤ signedArea p c d → m ≤ signedArea p a d →
    m ≤ signedArea p e a → m ≤ signedArea p f b →
    m ≤ signedArea p c e → m ≤ signedArea p d f →
    m ≤ signedArea p a c → m ≤ signedArea p b d →
    m ≤ signedArea p f a → m ≤ signedArea p b c →
    m ≤ signedArea p d e →
    m ≤ 1 / 4 ∧ (m = 1 / 4 →
      (∀ i, a i + c i + e i = 0) ∧ (∀ i, b i + d i + f i = 0) ∧
      p = 0 ∧ UnitQuarterTurn b c ∧ UnitQuarterTurn d e ∧ UnitQuarterTurn f a)

/-- Uniqueness up to isometry of the rigid seven-point centered equilateral pair. -/
def Claim.centeredTrianglePair_unique : Prop :=
  ∀ {p a b c d e f : Plane},
    (∀ i, a i + c i + e i = 0) → p = 0 →
    UnitQuarterTurn b c → UnitQuarterTurn d e → UnitQuarterTurn f a →
    0 < signedArea p a c →
    ∃ R : Plane → Plane, Isometry R ∧ Function.Surjective R ∧ R 0 = 0 ∧
      ∀ i : Fin 7, R (![a, b, c, d, e, f, p] i) = centeredTrianglePair i

/-- Attainment of minimum triangle area `1/4` over all 35 triples by `centeredTrianglePair`. -/
def Claim.centeredTrianglePair_minimum : Prop :=
  Function.Injective centeredTrianglePair ∧
  IsLeast (triangleAreas (Finset.univ.image centeredTrianglePair)) (1 / 4)

/-- Strict gap between `1/4` and the convex-position seven-point optimum in the unit disk. -/
def Claim.quarter_lt_diskConvexPositionValue_seven : Prop :=
  1 / 4 < diskConvexPositionValue 7

end TruthMines.Results.HeilbronnTriangle
