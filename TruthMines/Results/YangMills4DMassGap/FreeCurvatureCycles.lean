/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

/-! # Free 4D curvature covariance and the connected Wick cycle evaluation

The plane order is (01,02,03,12,13,23), and the Hodge matrix is
the actual Euclidean Hodge star in this oriented basis. The connected
cycle expressions use the covariance of three independent colors.
This is a separated free-field computation, not an interacting
Wilson ultraviolet comparison. -/

@[expose] public section

set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace TruthMines.Results.YangMills4DMassGap

noncomputable section

abbrev FourVector := Fin 4 → ℝ
abbrev PlaneMatrix := Matrix (Fin 6) (Fin 6) ℝ

def planeFirst : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def planeSecond : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

/-- Square of the Euclidean length used by the free propagator. -/
def freeDistanceSq (x : FourVector) : ℝ := ∑ i,x i ^ 2

/-- The inversion-reflection numerator, before division by |x|². -/
def freeInversionNumerator (x : FourVector) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (if i=j then freeDistanceSq x else 0)-2*x i*x j

/-- Matrix of exterior square minors of the reflection numerator. -/
def curvatureNumerator (x : FourVector) : PlaneMatrix :=
  fun i j =>
    freeInversionNumerator x (planeFirst i) (planeFirst j) *
      freeInversionNumerator x (planeSecond i) (planeSecond j) -
    freeInversionNumerator x (planeFirst i) (planeSecond j) *
      freeInversionNumerator x (planeSecond i) (planeFirst j)

/-- Per-color off-diagonal field-strength covariance, with the literal
π² |x|⁴ normalization of the inversion matrix on two-forms. -/
def freeCurvatureCovariance (x : FourVector) : PlaneMatrix :=
  (Real.pi^2 * (freeDistanceSq x)^4)⁻¹ • curvatureNumerator x

def euclideanHodgeTwo : PlaneMatrix :=
  !![0,0,0,0,0,1;
     0,0,0,0,-1,0;
     0,0,0,1,0,0;
     0,0,1,0,0,0;
     0,-1,0,0,0,0;
     1,0,0,0,0,0]

theorem euclideanHodgeTwo_sq :
    euclideanHodgeTwo * euclideanHodgeTwo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [euclideanHodgeTwo,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

set_option maxHeartbeats 1200000 in
theorem hodge_curvatureNumerator_anticommute (x : FourVector) :
    euclideanHodgeTwo * curvatureNumerator x =
      -(curvatureNumerator x * euclideanHodgeTwo) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [euclideanHodgeTwo,curvatureNumerator,freeInversionNumerator,
      planeFirst,planeSecond,freeDistanceSq,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem hodge_freeCurvatureCovariance_anticommute (x : FourVector) :
    euclideanHodgeTwo * freeCurvatureCovariance x =
      -(freeCurvatureCovariance x * euclideanHodgeTwo) := by
  rw [freeCurvatureCovariance,Matrix.mul_smul,Matrix.smul_mul,
    hodge_curvatureNumerator_anticommute,smul_neg]

theorem trace_hodge_odd_product (A B C : PlaneMatrix)
    (hA : euclideanHodgeTwo*A=-(A*euclideanHodgeTwo))
    (hB : euclideanHodgeTwo*B=-(B*euclideanHodgeTwo))
    (hC : euclideanHodgeTwo*C=-(C*euclideanHodgeTwo)) :
    Matrix.trace (A*B*C) = 0 := by
  have h : euclideanHodgeTwo*(A*B*C) = -((A*B*C)*euclideanHodgeTwo) := by
    calc
      _ = (euclideanHodgeTwo*A)*B*C := by simp only [mul_assoc]
      _ = (-(A*euclideanHodgeTwo))*B*C := by rw [hA]
      _ = -(A*(euclideanHodgeTwo*B))*C := by simp only [mul_assoc,neg_mul]
      _ = (A*B*euclideanHodgeTwo)*C := by rw [hB]; simp only [mul_assoc,mul_neg,neg_neg]
      _ = (A*B)*(euclideanHodgeTwo*C) := by rw [mul_assoc (A*B)]
      _ = -((A*B*C)*euclideanHodgeTwo) := by rw [hC,mul_neg,← mul_assoc]
  have ht : Matrix.trace (euclideanHodgeTwo*(A*B*C)*euclideanHodgeTwo) =
      Matrix.trace (A*B*C) := by
    rw [Matrix.trace_mul_comm (euclideanHodgeTwo*(A*B*C)) euclideanHodgeTwo,
      ← mul_assoc, euclideanHodgeTwo_sq,one_mul]
  rw [h,neg_mul,mul_assoc,euclideanHodgeTwo_sq,mul_one,Matrix.trace_neg] at ht
  linarith

/-- The two oriented three-cycles, with the connected Wick color and
leg-assignment factor 3·2². -/
def freeConnectedCycle3 (x : Fin 3 → FourVector) : ℝ :=
  let C i j := freeCurvatureCovariance (x i-x j)
  12*(Matrix.trace (C 0 1*C 1 2*C 2 0)+Matrix.trace (C 0 2*C 2 1*C 1 0))

/-- The six oriented four-cycles, with the connected Wick factor 3·2³. -/
def freeConnectedCycle4 (x : Fin 4 → FourVector) : ℝ :=
  let C i j := freeCurvatureCovariance (x i-x j)
  24*(Matrix.trace (C 0 1*C 1 2*C 2 3*C 3 0)+
      Matrix.trace (C 0 1*C 1 3*C 3 2*C 2 0)+
      Matrix.trace (C 0 2*C 2 1*C 1 3*C 3 0)+
      Matrix.trace (C 0 2*C 2 3*C 3 1*C 1 0)+
      Matrix.trace (C 0 3*C 3 1*C 1 2*C 2 0)+
      Matrix.trace (C 0 3*C 3 2*C 2 1*C 1 0))

theorem freeConnectedCycle3_zero (x : Fin 3 → FourVector) :
    freeConnectedCycle3 x=0 := by
  simp only [freeConnectedCycle3, trace_hodge_odd_product _ _ _
    (hodge_freeCurvatureCovariance_anticommute _)
    (hodge_freeCurvatureCovariance_anticommute _)
    (hodge_freeCurvatureCovariance_anticommute _),add_zero,mul_zero]

def collinearPlaneReflection : PlaneMatrix := Matrix.diagonal ![-1,-1,-1,1,1,1]

def timeLine (s : ℝ) : FourVector := ![s,0,0,0]

theorem timeLine_sub (s t : ℝ) : timeLine s-timeLine t=timeLine (s-t) := by
  funext i
  fin_cases i <;> simp [timeLine]

theorem numerator_timeLine (s : ℝ) :
    curvatureNumerator (timeLine s) = s^4 • collinearPlaneReflection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [curvatureNumerator,freeInversionNumerator,freeDistanceSq,timeLine,
      planeFirst,planeSecond,collinearPlaneReflection,Fin.sum_univ_succ,Matrix.diagonal] <;> ring

theorem covariance_timeLine (s : ℝ) (hs : s≠0) :
    freeCurvatureCovariance (timeLine s) =
      (Real.pi^2 * s^4)⁻¹ • collinearPlaneReflection := by
  rw [freeCurvatureCovariance,numerator_timeLine,smul_smul]
  congr 1
  simp [freeDistanceSq,timeLine,Fin.sum_univ_succ]
  field_simp [Real.pi_ne_zero,hs]

theorem trace_collinear_four (a b c d : ℝ) :
    Matrix.trace ((a • collinearPlaneReflection)*(b • collinearPlaneReflection)*
      (c • collinearPlaneReflection)*(d • collinearPlaneReflection)) = 6*a*b*c*d := by
  have h : collinearPlaneReflection * collinearPlaneReflection = 1 := by
    rw [collinearPlaneReflection,Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal,Matrix.one_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul,smul_smul]
  rw [h,one_mul,h,Matrix.trace_smul,Matrix.trace_one]
  norm_num
  ring

private theorem freeCycle4_timeLine_aux (r : ℝ) (hr : 0<r) (i j k l : Fin 4)
    (hij : i≠j) (hjk : j≠k) (hkl : k≠l) (hli : l≠i) :
    let x := fun i : Fin 4 => timeLine ((i.val:ℝ)*r)
    let C := fun i j => freeCurvatureCovariance (x i-x j)
    Matrix.trace (C i j*C j k*C k l*C l i)=
      6*((Real.pi^2*((i.val:ℝ)*r-(j.val:ℝ)*r)^4)⁻¹)*
        ((Real.pi^2*((j.val:ℝ)*r-(k.val:ℝ)*r)^4)⁻¹)*
        ((Real.pi^2*((k.val:ℝ)*r-(l.val:ℝ)*r)^4)⁻¹)*
        ((Real.pi^2*((l.val:ℝ)*r-(i.val:ℝ)*r)^4)⁻¹) := by
  have hn (i j : Fin 4) (h : i≠j) : (i.val:ℝ)*r-(j.val:ℝ)*r≠0 := by
    rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (fun he=>h (Fin.ext he)))) hr.ne'
  dsimp only
  rw [timeLine_sub,timeLine_sub,timeLine_sub,timeLine_sub,
    covariance_timeLine _ (hn i j hij),covariance_timeLine _ (hn j k hjk),
    covariance_timeLine _ (hn k l hkl),covariance_timeLine _ (hn l i hli),trace_collinear_four]

/-- The exact separated four-cycle value. The three unoriented edge
products are 3, 4 and 12 in units of r. -/
theorem freeConnectedCycle4_collinear (r : ℝ) (hr : 0<r) :
    freeConnectedCycle4 (fun i=>timeLine ((i.val:ℝ)*r)) =
      169/(36*Real.pi^8*r^16) := by
  dsimp only [freeConnectedCycle4]
  rw [freeCycle4_timeLine_aux r hr 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
    freeCycle4_timeLine_aux r hr 0 1 3 2 (by decide) (by decide) (by decide) (by decide),
    freeCycle4_timeLine_aux r hr 0 2 1 3 (by decide) (by decide) (by decide) (by decide),
    freeCycle4_timeLine_aux r hr 0 2 3 1 (by decide) (by decide) (by decide) (by decide),
    freeCycle4_timeLine_aux r hr 0 3 1 2 (by decide) (by decide) (by decide) (by decide),
    freeCycle4_timeLine_aux r hr 0 3 2 1 (by decide) (by decide) (by decide) (by decide)]
  norm_num
  field_simp [Real.pi_ne_zero,hr.ne']
  ring

theorem freeConnectedCycle4_collinear_pos (r : ℝ) (hr : 0<r) :
    0<freeConnectedCycle4 (fun i=>timeLine ((i.val:ℝ)*r)) := by
  rw [freeConnectedCycle4_collinear r hr]
  positivity

end
end TruthMines.Results.YangMills4DMassGap