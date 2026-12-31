/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPBeltCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Ricci numerator computation on the regular angular belt

Every matrix entry below is a polynomial numerator in the two chart
coordinates and the fixed parameters. The denominator, inverse, lowered
connection and Ricci identities are checked by Lean's ring normalization.
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open RefBeltJet
def mpBelt : Set E := {x | 0 < x 2 ∧ x 2 < 1}
lemma mpBelt_open : IsOpen mpBelt :=
  (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : E => x 2))).inter
    (isOpen_lt (by fun_prop : Continuous (fun x : E => x 2)) continuous_const)
def mpBeltGDen (a b : ℝ) : RefBeltJet mpBelt :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  (K 4)*z*(z-(K 1))*(a*z-a-b*z)
def mpBeltIDen (a b : ℝ) : RefBeltJet mpBelt :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  a*b*z*(a+b)^2*(z-(K 1))*(a*z-a-b*z)
def mpBeltCDen (a b : ℝ) : RefBeltJet mpBelt :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  (K 2)*z*(z-(K 1))*(a*z-a-b*z)^3
def mpBeltGNum (a b : ℝ) : Matrix I I (RefBeltJet mpBelt) :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  !![-a*b*r^2*z*(a+b)*(z-(K 1)), -z*(a+b)*(z-(K 1))*(a*z-a-b*z)^2, (K 0), b*r*z^2*(a+b)*(z-(K 1))*(a*z-(K 2)*a-b*z), -a*r*z*(a+b)*(z-(K 1))^2*(a*z-a-b*z-b);
    -z*(a+b)*(z-(K 1))*(a*z-a-b*z)^2, (K 0), (K 0), (K 0), (K 0);
    (K 0), (K 0), (a+b)*(a*z-a-b*z)^2, (K 0), (K 0);
    b*r*z^2*(a+b)*(z-(K 1))*(a*z-(K 2)*a-b*z), (K 0), (K 0), -b*z^2*(a+b)*(a+b*z)*(z-(K 1)), a*b*z^2*(a+b)*(z-(K 1))^2;
    -a*r*z*(a+b)*(z-(K 1))^2*(a*z-a-b*z-b), (K 0), (K 0), a*b*z^2*(a+b)*(z-(K 1))^2, -a*z*(a+b)*(z-(K 1))^2*(a*z-a-b)]
def mpBeltINum (a b : ℝ) : Matrix I I (RefBeltJet mpBelt) :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  !![(K 0), -(K 4)*a*b*z*(a+b)*(z-(K 1)), (K 0), (K 0), (K 0);
    -(K 4)*a*b*z*(a+b)*(z-(K 1)), -(K 4)*a*b*r^2*z*(a+b)*(z-(K 1)), (K 0), (K 4)*a*b*r*z*(a+b)*(z-(K 1)), (K 4)*a*b*r*z*(a+b)*(z-(K 1));
    (K 0), (K 0), (K 4)*a*b*z^2*(a+b)*(z-(K 1))^2, (K 0), (K 0);
    (K 0), (K 4)*a*b*r*z*(a+b)*(z-(K 1)), (K 0), -(K 4)*a*(z-(K 1))*(a*z-a-b)*(a*z-a-b*z), -(K 4)*a*b*z*(z-(K 1))*(a*z-a-b*z);
    (K 0), (K 4)*a*b*r*z*(a+b)*(z-(K 1)), (K 0), -(K 4)*a*b*z*(z-(K 1))*(a*z-a-b*z), -(K 4)*b*z*(a+b*z)*(a*z-a-b*z)]
set_option maxHeartbeats 1000000 in
def mpBeltCNum0 (a b : ℝ) : Matrix I I (RefBeltJet mpBelt) :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  !![-(K 2)*a*b*r*z*(z-(K 1))*(a*z-a-b*z), (K 0), z*(a-b)*(z-(K 1))*(a*z-a-b*z)^2, b*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), -a*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b);
    (K 0), (K 0), (K 0), (K 0), (K 0);
    z*(a-b)*(z-(K 1))*(a*z-a-b*z)^2, (K 0), (K 0), (K 0), (K 0);
    b*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), (K 0), (K 0), (K 0), (K 0);
    -a*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b), (K 0), (K 0), (K 0), (K 0)]

set_option maxHeartbeats 1000000 in
def mpBeltCNum1 (a b : ℝ) : Matrix I I (RefBeltJet mpBelt) :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  !![-(K 2)*a*b*r^3*z*(z-(K 1))*(a*z-a-b*z), -r*z*(a-b)*(z-(K 1))*(a*z-a-b*z)*(a*z^2-(K 2)*a*z+a-b*z^2), (K 0), b*r^2*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), -a*r^2*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b);
    -r*z*(a-b)*(z-(K 1))*(a*z-a-b*z)*(a*z^2-(K 2)*a*z+a-b*z^2), (K 0), z*(a-b)*(z-(K 1))*(a*z-a-b*z)^2, -b*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), a*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b);
    (K 0), z*(a-b)*(z-(K 1))*(a*z-a-b*z)^2, (K 0), (K 0), (K 0);
    b*r^2*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), -b*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), (K 0), (K 0), (K 0);
    -a*r^2*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b), a*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b), (K 0), (K 0), (K 0)]

set_option maxHeartbeats 1000000 in
def mpBeltCNum2 (a b : ℝ) : Matrix I I (RefBeltJet mpBelt) :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  !![-a*b*r^2*z^2*(a-b)*(z-(K 1))^2, z^2*(a-b)*(z-(K 1))^2*(a*z-a-b*z)^2, (K 0), -b*r*z^2*(z-(K 1))^2*(a^2*z^2-(K 2)*a^2*z+(K 2)*a^2-(K 2)*a*b*z^2+(K 2)*a*b*z+b^2*z^2), a*r*z^2*(z-(K 1))^2*(a^2*z^2-(K 2)*a^2*z+a^2-(K 2)*a*b*z^2+(K 2)*a*b*z+b^2*z^2+b^2);
    z^2*(a-b)*(z-(K 1))^2*(a*z-a-b*z)^2, (K 0), (K 0), (K 0), (K 0);
    (K 0), (K 0), -(a*z-a-b*z)^2*(a*z^2-(K 2)*a*z+a-b*z^2), (K 0), (K 0);
    -b*r*z^2*(z-(K 1))^2*(a^2*z^2-(K 2)*a^2*z+(K 2)*a^2-(K 2)*a*b*z^2+(K 2)*a*b*z+b^2*z^2), (K 0), (K 0), b*z^2*(z-(K 1))^2*(-a^2+a*b*z^2-(K 2)*a*b*z-b^2*z^2), -a*b*z^2*(z-(K 1))^2*(a*z^2-(K 2)*a*z+a-b*z^2);
    a*r*z^2*(z-(K 1))^2*(a^2*z^2-(K 2)*a^2*z+a^2-(K 2)*a*b*z^2+(K 2)*a*b*z+b^2*z^2+b^2), (K 0), (K 0), -a*b*z^2*(z-(K 1))^2*(a*z^2-(K 2)*a*z+a-b*z^2), a*z^2*(z-(K 1))^2*(a^2*z^2-(K 2)*a^2*z+a^2-a*b*z^2+a*b+b^2)]

set_option maxHeartbeats 1000000 in
def mpBeltCNum3 (a b : ℝ) : Matrix I I (RefBeltJet mpBelt) :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  !![(K 2)*a*b*r^2*z*(z-(K 1))*(a*z-a-b*z), z*(z-(K 1))*(a*z-a-b*z)^3, -(K 2)*a*r*(z-(K 1))*(a*z-a-b*z)^2, -b*r*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), a*r*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b);
    z*(z-(K 1))*(a*z-a-b*z)^3, (K 0), (K 0), (K 0), (K 0);
    -(K 2)*a*r*(z-(K 1))*(a*z-a-b*z)^2, (K 0), (K 0), -(a+b*z)*(z-(K 1))*(a*z-a-b*z)^2, a*(z-(K 1))^2*(a*z-a-b*z)^2;
    -b*r*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), (K 0), -(a+b*z)*(z-(K 1))*(a*z-a-b*z)^2, (K 0), (K 0);
    a*r*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b), (K 0), a*(z-(K 1))^2*(a*z-a-b*z)^2, (K 0), (K 0)]

set_option maxHeartbeats 1000000 in
def mpBeltCNum4 (a b : ℝ) : Matrix I I (RefBeltJet mpBelt) :=
  let a := K (U:=mpBelt) a
  let b := K (U:=mpBelt) b
  let r := R (U:=mpBelt)
  let z := Z (U:=mpBelt)
  !![(K 2)*a*b*r^2*z*(z-(K 1))*(a*z-a-b*z), z*(z-(K 1))*(a*z-a-b*z)^3, -(K 2)*b*r*z*(a*z-a-b*z)^2, -b*r*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), a*r*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b);
    z*(z-(K 1))*(a*z-a-b*z)^3, (K 0), (K 0), (K 0), (K 0);
    -(K 2)*b*r*z*(a*z-a-b*z)^2, (K 0), (K 0), -b*z^2*(a*z-a-b*z)^2, z*(a*z-a-b)*(a*z-a-b*z)^2;
    -b*r*z^2*(z-(K 1))*(a*z-(K 2)*a-b*z)*(a*z-a-b*z), (K 0), -b*z^2*(a*z-a-b*z)^2, (K 0), (K 0);
    a*r*z*(z-(K 1))^2*(a*z-a-b*z)*(a*z-a-b*z-b), (K 0), z*(a*z-a-b)*(a*z-a-b*z)^2, (K 0), (K 0)]

def mpBeltCNum (a b : ℝ) (i : I) : Matrix I I (RefBeltJet mpBelt) :=
  ![mpBeltCNum0 a b, mpBeltCNum1 a b, mpBeltCNum2 a b, mpBeltCNum3 a b, mpBeltCNum4 a b] i

def mpBeltMetric (a b : ℝ) : MetricField :=
  RefBelt.metric (mpBeltGNum a b) (mpBeltGDen a b)

set_option maxRecDepth 2048 in
lemma mpBelt_inverse_numerator (a b : ℝ) (x : E) :
    RefBelt.matrixNumerator (mpBeltGNum a b) x *
      RefBelt.matrixNumerator (mpBeltINum a b) x =
      ((mpBeltGDen a b).f x*(mpBeltIDen a b).f x) • (1 : Matrix I I ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mpBeltGNum,mpBeltINum,mpBeltGDen,mpBeltIDen,RefBelt.matrixNumerator,
      Matrix.mul_apply,Fin.sum_univ_five,Matrix.one_apply] <;> ring
  all_goals simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma mpBelt_lowered_numerator (a b : ℝ) (x : E) (k i j : I) :
    RefBelt.loweredIdentity (mpBeltGNum a b) (mpBeltGDen a b)
      (mpBeltCNum a b) (mpBeltCDen a b) x k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [RefBelt.loweredIdentity,RefBeltJet.derivNum,mpBeltGNum,mpBeltGDen,
      mpBeltCNum,mpBeltCNum0,mpBeltCNum1,mpBeltCNum2,mpBeltCNum3,mpBeltCNum4,mpBeltCDen,Fin.sum_univ_five,e,Pi.single_apply] <;> ring
  all_goals simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma mpBelt_ricci_numerator (a b : ℝ) (x : E) (i j : I) :
    RefBelt.ricciNumerator (mpBeltCNum a b) (mpBeltCDen a b) x i j=0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [RefBelt.ricciNumerator,RefBeltJet.derivNum,mpBeltCNum,mpBeltCNum0,mpBeltCNum1,mpBeltCNum2,mpBeltCNum3,mpBeltCNum4,mpBeltCDen,
      Fin.sum_univ_five,e,Pi.single_apply] <;> ring
  all_goals simp

lemma mpBelt_denominators {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : E} (hx : x∈mpBelt) :
    (mpBeltGDen a b).f x≠0 ∧ (mpBeltIDen a b).f x≠0 ∧ (mpBeltCDen a b).f x≠0 := by
  have h1 : 0 < x 2 := hx.1
  have h2 : x 2 < 1 := hx.2
  have hu : a*x 2-a-b*x 2<0 := by
    nlinarith [mul_pos ha (sub_pos.mpr h2),mul_pos hb h1]
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hz := h1.ne'
  have hz1 : x 2-1≠0 := sub_ne_zero.mpr h2.ne
  have hU := hu.ne
  have hL : a+b≠0 := (add_pos ha hb).ne'
  simp only [mpBeltGDen,mpBeltIDen,mpBeltCDen,f_K,f_R,f_Z,f_add,f_sub,f_mul,f_pow,f_neg,f_nat]
  refine ⟨?_,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz) hz1) hU
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hb') hz)
      (pow_ne_zero 2 hL)) hz1) hU
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz) hz1) (pow_ne_zero 3 hU)

lemma mpBelt_det_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : E} (hx : x∈mpBelt) :
    (mpBeltMetric a b x).det≠0 :=
  RefBelt.metric_det_ne (mpBeltGNum a b) (mpBeltGDen a b) (mpBeltINum a b) (mpBeltIDen a b)
    (fun _ hy=>(mpBelt_denominators ha hb hy).1)
    (fun _ hy=>(mpBelt_denominators ha hb hy).2.1)
    (fun y _=>mpBelt_inverse_numerator a b y) hx

theorem mpBelt_ricci_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : E} (hx : x∈mpBelt) (i j : I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (mpBeltMetric a b))) x i j=0 :=
  RefBelt.ricci_eq_zero (mpBeltGNum a b) (mpBeltGDen a b) (mpBeltCNum a b) (mpBeltCDen a b)
    mpBelt_open (fun _ hy=>(mpBelt_denominators ha hb hy).1)
    (fun _ hy=>(mpBelt_denominators ha hb hy).2.2)
    (fun _ hy=>mpBelt_det_ne ha hb hy)
    (fun y _=>mpBelt_lowered_numerator a b y)
    (fun y _=>mpBelt_ricci_numerator a b y) hx i j

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
