import Init.Grind

/-!
Exact integer coefficient replay for the projective substitution in
Tomar §7.3. Each affine row is a pair (constant, coefficient of the
fourth mass), so the first seven equations are identically zero in
the fourth mass. The last four equations do not involve masses.
This file does not claim to formalize the surrounding geometric proof.
-/

namespace QuarterPriorArt

abbrev Affine := Int × Int
def add (a b : Affine) : Affine := (a.1 + b.1, a.2 + b.2)
def smul (a : Int) (x : Affine) : Affine := (a * x.1, a * x.2)
def zero : Affine := (0, 0)
def sum (xs : List Affine) : Affine := xs.foldl add zero

abbrev J := Fin 4
def labels : List J := [0, 1, 2, 3]

def mass (i : J) : Affine :=
  if i == 3 then (0, 4) else if i == 2 then (1, 0) else (4, 0)

def xi (i : J) : Int :=
  if i == 0 then 1 else if i == 1 then -1 else 0

def p (i j : J) : Int :=
  if i == j || i == 3 || j == 3 then 0
  else if i == 2 || j == 2 then -2 else 1

def a (i j : J) : Int :=
  p i j * p i j * (xi i - xi j)

def zRow (i : J) : Affine :=
  sum ((labels.filter (· != i)).map fun j =>
    smul (p i j * p i j * p i j * (xi i - xi j)) (mass j))

def wDriftRow (i : J) : Affine :=
  -- The chosen drift parameter is zero.
  sum ((labels.filter (· != i)).map fun j =>
    let prod := ((labels.filter fun k => k != i && k != j).map
      fun k => xi i - xi k).foldl (· * ·) 1
    smul (p i j * prod) (mass j))

def triangleRow (i j k : J) : Int :=
  a j k * a k i + a i j * a k i + a i j * a j k

theorem tomarProjectiveWitness :
    labels.map zRow = [zero, zero, zero, zero] ∧
    ([0, 1, 2] : List J).map wDriftRow = [zero, zero, zero] ∧
    [triangleRow 0 1 2, triangleRow 0 1 3, triangleRow 0 2 3,
      triangleRow 1 2 3] = [0, 0, 0, 0] := by decide

theorem allowableChart : (p 0 1, (4 : Int), (-4 : Int)) = (1, 4, -4) := by
  decide

def changChenNo7PoleFactor (m1 m2 m3 : Int) : Int :=
  let s := m1*m2 + m2*m3 + m3*m1
  s*s - 4*m1*m2*m3*(m1+m2+m3)

theorem changChenNo7Quarter : changChenNo7PoleFactor 4 4 1 = 0 := by
  decide

-- All displayed inequalities are the rational comparisons after cubing.
theorem physicalJensenGap : (2 : Int) * 11^3 < 3 * 10^3 := by decide
theorem boundedCornerGap : (81 : Int) * 10^3 < 4^3 * 11^3 := by decide
theorem twoQuarterTailsGap : (2 : Int)^3 * 10^3 < 4^2 * 11^3 := by decide

end QuarterPriorArt

#print axioms QuarterPriorArt.tomarProjectiveWitness
#print axioms QuarterPriorArt.changChenNo7Quarter
#print axioms QuarterPriorArt.boundedCornerGap
