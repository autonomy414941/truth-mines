import TruthMines.FanSubfieldObstruction.GlynnInterpolation
import TruthMines.FanSubfieldObstruction.NrcSecantData

/-!
# Lifts of the full normal rational ten-arc on a conjugate secant

The denominator of the height has two conjugate poles. The parameter multiplies
the constant numerator, so every normalized six-point minor is affine linear
in this parameter. Five-point interpolation computes its two coefficients.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary

def delta : F9 := ⟨1, 1⟩
def node : Fin 9 → F9 := fin9ToF9

def base (u : Fin 10) : Fin 5 → F9 :=
  if h : u.val < 9 then
    let x := node ⟨u.val,h⟩
    ![1,x,x^2,x^3,x^4]
  else ![0,0,0,0,1]

def direction (which : Bool) (u : Fin 10) : F9 :=
  if h : u.val < 9 then
    let x := node ⟨u.val,h⟩
    (if which then 1 else x) / (x^2 - delta)
  else 0

variable {K : Type*} [Field K]

def height (φ : F9 →+* K) (t : K) (u : Fin 10) : K :=
  φ (direction false u) + t * φ (direction true u)

def lift (φ : F9 →+* K) (t : K) : Fin 11 → Fin 6 → K :=
  Fin.cons (Pi.single 0 1) (fun u => Fin.cons (height φ t u) (fun j => φ (base u j)))

private def decode (x : Nat) : F9 := fin9ToF9 (Fin.ofNat 9 x)
def point (u : Fin 10) (j : Fin 5) := decode (Data.point (5*u.val+j.val))
def dir (u : Fin 10) (b : Bool) := decode (Data.direction (2*u.val+b.toNat))

/-- Coefficients of the pivot height minus its five-point interpolant. -/
def slope (d : Fin 252) (p : Fin 10) (which : Bool) : F9 :=
  decode (Data.slopes (20*d.val+2*p.val+which.toNat))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem point_eq : ∀ u j, point u j = base u j := by decide +kernel
theorem dir_eq : ∀ u b, dir u b = direction b u := by decide +kernel

def minor (d : Fin 252) : Matrix (Fin 5) (Fin 5) F9 := fun i => point (label d i)
private def inverse (d : Fin 252) : Matrix (Fin 5) (Fin 5) F9 :=
  fun i j => decode (Data.inverse (25*d.val+5*i.val+j.val))

def weights (d : Fin 252) (p : Fin 10) (i : Fin 5) : F9 :=
  point p 0 * inverse d 0 i +
  point p 1 * inverse d 1 i +
  point p 2 * inverse d 2 i +
  point p 3 * inverse d 3 i +
  point p 4 * inverse d 4 i

private theorem weights_eq_vecMul (d : Fin 252) (p : Fin 10) :
    weights d p = vecMul (point p) (inverse d) := by
  funext i
  simp [weights, vecMul, dotProduct, Fin.sum_univ_five]

private def invMinorEntry (d : Fin 252) (i j : Fin 5) : F9 :=
  inverse d i 0 * minor d 0 j +
  inverse d i 1 * minor d 1 j +
  inverse d i 2 * minor d 2 j +
  inverse d i 3 * minor d 3 j +
  inverse d i 4 * minor d 4 j

private theorem invMinorEntry_ok_0 : ∀ (d : Fin 252) (j : Fin 5),
    invMinorEntry d 0 j = (if (0 : Fin 5) = j then 1 else 0) := by decide +kernel
private theorem invMinorEntry_ok_1 : ∀ (d : Fin 252) (j : Fin 5),
    invMinorEntry d 1 j = (if (1 : Fin 5) = j then 1 else 0) := by decide +kernel
private theorem invMinorEntry_ok_2 : ∀ (d : Fin 252) (j : Fin 5),
    invMinorEntry d 2 j = (if (2 : Fin 5) = j then 1 else 0) := by decide +kernel
private theorem invMinorEntry_ok_3 : ∀ (d : Fin 252) (j : Fin 5),
    invMinorEntry d 3 j = (if (3 : Fin 5) = j then 1 else 0) := by decide +kernel
private theorem invMinorEntry_ok_4 : ∀ (d : Fin 252) (j : Fin 5),
    invMinorEntry d 4 j = (if (4 : Fin 5) = j then 1 else 0) := by decide +kernel

theorem inverse_ok (d : Fin 252) : inverse d * minor d = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
  fin_cases i
  · exact invMinorEntry_ok_0 d j
  · exact invMinorEntry_ok_1 d j
  · exact invMinorEntry_ok_2 d j
  · exact invMinorEntry_ok_3 d j
  · exact invMinorEntry_ok_4 d j

theorem weights_ok (d : Fin 252) (p : Fin 10) (j : Fin 5) :
    (∑ i, weights d p i * point (label d i) j) = point p j := by
  have he : vecMul (weights d p) (minor d) = point p := by
    rw [weights_eq_vecMul, vecMul_vecMul, inverse_ok, vecMul_one]
  simpa [vecMul, dotProduct, minor] using congrFun he j

private def evalWeightsDir (d : Fin 252) (p : Fin 10) (b : Bool) : F9 :=
  weights d p 0 * dir (label d 0) b +
  weights d p 1 * dir (label d 1) b +
  weights d p 2 * dir (label d 2) b +
  weights d p 3 * dir (label d 3) b +
  weights d p 4 * dir (label d 4) b

private theorem evalWeightsDir_p0 : ∀ (b : Bool) (d : Fin 252), slope d 0 b = dir 0 b - evalWeightsDir d 0 b := by decide +kernel
private theorem evalWeightsDir_p1 : ∀ (b : Bool) (d : Fin 252), slope d 1 b = dir 1 b - evalWeightsDir d 1 b := by decide +kernel
private theorem evalWeightsDir_p2 : ∀ (b : Bool) (d : Fin 252), slope d 2 b = dir 2 b - evalWeightsDir d 2 b := by decide +kernel
private theorem evalWeightsDir_p3 : ∀ (b : Bool) (d : Fin 252), slope d 3 b = dir 3 b - evalWeightsDir d 3 b := by decide +kernel
private theorem evalWeightsDir_p4 : ∀ (b : Bool) (d : Fin 252), slope d 4 b = dir 4 b - evalWeightsDir d 4 b := by decide +kernel
private theorem evalWeightsDir_p5 : ∀ (b : Bool) (d : Fin 252), slope d 5 b = dir 5 b - evalWeightsDir d 5 b := by decide +kernel
private theorem evalWeightsDir_p6 : ∀ (b : Bool) (d : Fin 252), slope d 6 b = dir 6 b - evalWeightsDir d 6 b := by decide +kernel
private theorem evalWeightsDir_p7 : ∀ (b : Bool) (d : Fin 252), slope d 7 b = dir 7 b - evalWeightsDir d 7 b := by decide +kernel
private theorem evalWeightsDir_p8 : ∀ (b : Bool) (d : Fin 252), slope d 8 b = dir 8 b - evalWeightsDir d 8 b := by decide +kernel
private theorem evalWeightsDir_p9 : ∀ (b : Bool) (d : Fin 252), slope d 9 b = dir 9 b - evalWeightsDir d 9 b := by decide +kernel

theorem slope_ok (d : Fin 252) (p : Fin 10) (b : Bool) :
    slope d p b = dir p b - ∑ i, weights d p i * dir (label d i) b := by
  rw [Fin.sum_univ_five]
  fin_cases p
  · exact evalWeightsDir_p0 b d
  · exact evalWeightsDir_p1 b d
  · exact evalWeightsDir_p2 b d
  · exact evalWeightsDir_p3 b d
  · exact evalWeightsDir_p4 b d
  · exact evalWeightsDir_p5 b d
  · exact evalWeightsDir_p6 b d
  · exact evalWeightsDir_p7 b d
  · exact evalWeightsDir_p8 b d
  · exact evalWeightsDir_p9 b d

end TruthMines.FanSubfieldObstruction.NrcSecant
