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
def ringBelt : Set E := {x | -1 < x 2 ∧ x 2 < 1}
lemma ringBelt_open : IsOpen ringBelt :=
  (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : E => x 2))).inter
    (isOpen_lt (by fun_prop : Continuous (fun x : E => x 2)) continuous_const)
def ringBeltGDen (ell : ℝ) : RefBeltJet ringBelt :=
  let ell := K (U:=ringBelt) ell
  let r := R (U:=ringBelt)
  let z := Z (U:=ringBelt)
  (K 2)*(z-(K 1))*(z+(K 1))*(z^2+(K 1))
def ringBeltIDen (ell : ℝ) : RefBeltJet ringBelt :=
  let ell := K (U:=ringBelt) ell
  let r := R (U:=ringBelt)
  let z := Z (U:=ringBelt)
  (K 2)*ell^2*(z-(K 1))*(z+(K 1))*(z^2+(K 1))
def ringBeltCDen (ell : ℝ) : RefBeltJet ringBelt :=
  let ell := K (U:=ringBelt) ell
  let r := R (U:=ringBelt)
  let z := Z (U:=ringBelt)
  (K 2)*(z-(K 1))*(z+(K 1))*(z^2+(K 1))^3
def ringBeltGNum (ell : ℝ) : Matrix I I (RefBeltJet ringBelt) :=
  let ell := K (U:=ringBelt) ell
  let r := R (U:=ringBelt)
  let z := Z (U:=ringBelt)
  !![-r^2*(z-(K 1))*(z+(K 1))*(z^4+(K 6)*z^2-(K 3)), (z-(K 1))*(z+(K 1))*(z^2+(K 1))^2, (K 0), -(K 4)*r*(z-(K 1))^2*(z+(K 1))^2, (K 0);
    (z-(K 1))*(z+(K 1))*(z^2+(K 1))^2, (K 0), (K 0), (K 0), (K 0);
    (K 0), (K 0), -(z^2+(K 1))^2, (K 0), (K 0);
    -(K 4)*r*(z-(K 1))^2*(z+(K 1))^2, (K 0), (K 0), -(K 4)*(z-(K 1))^2*(z+(K 1))^2, (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 2)*ell^2*(z-(K 1))*(z+(K 1))*(z^2+(K 1))]
def ringBeltINum (ell : ℝ) : Matrix I I (RefBeltJet ringBelt) :=
  let ell := K (U:=ringBelt) ell
  let r := R (U:=ringBelt)
  let z := Z (U:=ringBelt)
  !![(K 0), (K 4)*ell^2*(z-(K 1))*(z+(K 1)), (K 0), (K 0), (K 0);
    (K 4)*ell^2*(z-(K 1))*(z+(K 1)), (K 4)*ell^2*r^2*(z-(K 1))*(z+(K 1)), (K 0), -(K 4)*ell^2*r*(z-(K 1))*(z+(K 1)), (K 0);
    (K 0), (K 0), -(K 4)*ell^2*(z-(K 1))^2*(z+(K 1))^2, (K 0), (K 0);
    (K 0), -(K 4)*ell^2*r*(z-(K 1))*(z+(K 1)), (K 0), -ell^2*(z^2+(K 1))^2, (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 2)*(z-(K 1))*(z+(K 1))*(z^2+(K 1))]
def ringBeltCNum (ell : ℝ) (i : I) : Matrix I I (RefBeltJet ringBelt) :=
  let ell := K (U:=ringBelt) ell
  let r := R (U:=ringBelt)
  let z := Z (U:=ringBelt)
  ![!![(K 2)*r*(z-(K 1))*(z+(K 1))*(z^2+(K 1))*(z^4+(K 6)*z^2-(K 3)), (K 0), (K 2)*z*(z-(K 1))*(z+(K 1))*(z^2+(K 1))^2, (K 4)*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1)), (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 0);
    (K 2)*z*(z-(K 1))*(z+(K 1))*(z^2+(K 1))^2, (K 0), (K 0), (K 0), (K 0);
    (K 4)*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1)), (K 0), (K 0), (K 0), (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 0)],
  !![(K 2)*r^3*(z-(K 1))*(z+(K 1))*(z^2+(K 1))*(z^4+(K 6)*z^2-(K 3)), -(K 2)*r*(z-(K 1))*(z+(K 1))*(z^2+(K 1))*(z^4+(K 4)*z^2-(K 1)), (K 0), (K 4)*r^2*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1)), (K 0);
    -(K 2)*r*(z-(K 1))*(z+(K 1))*(z^2+(K 1))*(z^4+(K 4)*z^2-(K 1)), (K 0), (K 2)*z*(z-(K 1))*(z+(K 1))*(z^2+(K 1))^2, -(K 4)*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1)), (K 0);
    (K 0), (K 2)*z*(z-(K 1))*(z+(K 1))*(z^2+(K 1))^2, (K 0), (K 0), (K 0);
    (K 4)*r^2*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1)), -(K 4)*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1)), (K 0), (K 0), (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 0)],
  !![-(K 2)*r^2*z*(z-(K 1))^2*(z+(K 1))^2*(z^2-(K 2)*z+(K 3))*(z^2+(K 2)*z+(K 3)), (K 2)*z*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1))^2, (K 0), -(K 16)*r*z*(z-(K 1))^2*(z+(K 1))^2, (K 0);
    (K 2)*z*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1))^2, (K 0), (K 0), (K 0), (K 0);
    (K 0), (K 0), -(K 4)*z*(z^2+(K 1))^2, (K 0), (K 0);
    -(K 16)*r*z*(z-(K 1))^2*(z+(K 1))^2, (K 0), (K 0), -(K 16)*z*(z-(K 1))^2*(z+(K 1))^2, (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 0)],
  !![-(K 2)*r^2*(z-(K 1))*(z+(K 1))*(z^2+(K 1))*(z^4+(K 6)*z^2-(K 3)), (z-(K 1))*(z+(K 1))*(z^2+(K 1))^3, -(K 2)*r*z*(z^2-(K 3))*(z^2+(K 1))^2, -(K 4)*r*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1)), (K 0);
    (z-(K 1))*(z+(K 1))*(z^2+(K 1))^3, (K 0), (K 0), (K 0), (K 0);
    -(K 2)*r*z*(z^2-(K 3))*(z^2+(K 1))^2, (K 0), (K 0), (K 4)*z*(z^2+(K 1))^2, (K 0);
    -(K 4)*r*(z-(K 1))^2*(z+(K 1))^2*(z^2+(K 1)), (K 0), (K 4)*z*(z^2+(K 1))^2, (K 0), (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 0)],
  !![(K 0), (K 0), (K 0), (K 0), (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 0);
    (K 0), (K 0), (K 0), (K 0), (K 0)]] i

def ringBeltMetric (ell : ℝ) : MetricField :=
  RefBelt.metric (ringBeltGNum ell) (ringBeltGDen ell)

set_option maxRecDepth 2048 in
lemma ringBelt_inverse_numerator (ell : ℝ) (x : E) :
    RefBelt.matrixNumerator (ringBeltGNum ell) x *
      RefBelt.matrixNumerator (ringBeltINum ell) x =
      ((ringBeltGDen ell).f x*(ringBeltIDen ell).f x) • (1 : Matrix I I ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ringBeltGNum,ringBeltINum,ringBeltGDen,ringBeltIDen,RefBelt.matrixNumerator,
      Matrix.mul_apply,Fin.sum_univ_five,Matrix.one_apply] <;> ring
  all_goals simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma ringBelt_lowered_numerator (ell : ℝ) (x : E) (k i j : I) :
    RefBelt.loweredIdentity (ringBeltGNum ell) (ringBeltGDen ell)
      (ringBeltCNum ell) (ringBeltCDen ell) x k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [RefBelt.loweredIdentity,RefBeltJet.derivNum,ringBeltGNum,ringBeltGDen,
      ringBeltCNum,ringBeltCDen,Fin.sum_univ_five,e,Pi.single_apply] <;> ring
  all_goals simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma ringBelt_ricci_numerator (ell : ℝ) (x : E) (i j : I) :
    RefBelt.ricciNumerator (ringBeltCNum ell) (ringBeltCDen ell) x i j=0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [RefBelt.ricciNumerator,RefBeltJet.derivNum,ringBeltCNum,ringBeltCDen,
      Fin.sum_univ_five,e,Pi.single_apply] <;> ring
  all_goals simp

lemma ringBelt_denominators {ell : ℝ} (he : ell≠0) {x : E} (hx : x∈ringBelt) :
    (ringBeltGDen ell).f x≠0 ∧ (ringBeltIDen ell).f x≠0 ∧ (ringBeltCDen ell).f x≠0 := by
  have h1 : -1 < x 2 := hx.1
  have h2 : x 2 < 1 := hx.2
  have h3 : x 2-1≠0 := sub_ne_zero.mpr h2.ne
  have h4 : x 2+1≠0 := by linarith
  have h5 : x 2^2+1≠0 := by positivity
  simp only [ringBeltGDen,ringBeltIDen,ringBeltCDen,f_K,f_R,f_Z,f_add,f_sub,f_mul,f_pow,f_neg,f_nat]
  refine ⟨?_,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h3) h4) h5
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 he)) h3) h4) h5
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h3) h4) (pow_ne_zero 3 h5)

lemma ringBelt_det_ne {ell : ℝ} (he : ell≠0) {x : E} (hx : x∈ringBelt) :
    (ringBeltMetric ell x).det≠0 :=
  RefBelt.metric_det_ne (ringBeltGNum ell) (ringBeltGDen ell) (ringBeltINum ell) (ringBeltIDen ell)
    (fun _ hy=>(ringBelt_denominators he hy).1)
    (fun _ hy=>(ringBelt_denominators he hy).2.1)
    (fun y _=>ringBelt_inverse_numerator ell y) hx

theorem ringBelt_ricci_zero {ell : ℝ} (he : ell≠0) {x : E} (hx : x∈ringBelt) (i j : I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (ringBeltMetric ell))) x i j=0 :=
  RefBelt.ricci_eq_zero (ringBeltGNum ell) (ringBeltGDen ell) (ringBeltCNum ell) (ringBeltCDen ell)
    ringBelt_open (fun _ hy=>(ringBelt_denominators he hy).1)
    (fun _ hy=>(ringBelt_denominators he hy).2.2)
    (fun _ hy=>ringBelt_det_ne he hy)
    (fun y _=>ringBelt_lowered_numerator ell y)
    (fun y _=>ringBelt_ricci_numerator ell y) hx i j

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
