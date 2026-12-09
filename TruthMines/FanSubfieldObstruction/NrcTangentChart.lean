import TruthMines.FanSubfieldObstruction.NrcSecantChart
import TruthMines.FanSubfieldObstruction.NrcTangentData

/-!
# Interpolation chart on the rational-tangent model line at infinity

On the model rational-tangent line, the nine affine labels carry height `x^5`
and the point at infinity carries the parameter `t`. Quartic interpolation on
each five-set expresses every six-point determinant ratio as an affine-linear
function of `t` over the nine-element field.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Constant (`x^5` on `GF(9)`) and parameter (`δ_∞`) directions of the infinity tangent line. -/
def tangentDirection (which : Bool) (u : Fin 10) : F9 :=
  if h : u.val < 9 then
    if which then 0 else (node ⟨u.val, h⟩) ^ 5
  else
    if which then 1 else 0

private def tangentPoly (d : Fin 252) (which : Bool) (k : Fin 5) : F9 :=
  fin9ToF9 (Fin.ofNat 9 (TangentData.interpolant (10 * d.val + 5 * which.toNat + k.val)))

/-- Five-point interpolation residuals for `tangentDirection` on every five-set and label. -/
def tangentSlope (d : Fin 252) (p : Fin 10) (which : Bool) : F9 :=
  fin9ToF9 (Fin.ofNat 9 (TangentData.slopes (20 * d.val + 2 * p.val + which.toNat)))

private def evalTangentPoly (d : Fin 252) (which : Bool) (u : Fin 10) : F9 :=
  tangentPoly d which 0 * base u 0 +
  tangentPoly d which 1 * base u 1 +
  tangentPoly d which 2 * base u 2 +
  tangentPoly d which 3 * base u 3 +
  tangentPoly d which 4 * base u 4

private theorem sum_tangentPoly_eq (d : Fin 252) (which : Bool) (u : Fin 10) :
    (∑ k : Fin 5, tangentPoly d which k * base u k) = evalTangentPoly d which u := by
  rw [Fin.sum_univ_five]
  rfl

private theorem tangentPoly_eval_ok : ∀ (which : Bool) (d : Fin 252) (i : Fin 5),
    evalTangentPoly d which (label d i) = tangentDirection which (label d i) := by
  intro b
  cases b <;> decide +kernel

private theorem tangentPoly_ok (which : Bool) (d : Fin 252) (i : Fin 5) :
    (∑ k : Fin 5, tangentPoly d which k * base (label d i) k) =
      tangentDirection which (label d i) := by
  rw [sum_tangentPoly_eq]
  exact tangentPoly_eval_ok which d i

private theorem tangentSlope_eval_poly : ∀ (which : Bool) (d : Fin 252) (p : Fin 10),
    tangentSlope d p which =
      tangentDirection which p - evalTangentPoly d which p := by
  intro b
  cases b <;> decide +kernel

private theorem tangentSlope_poly (which : Bool) (d : Fin 252) (p : Fin 10) :
    tangentSlope d p which =
      tangentDirection which p - ∑ k : Fin 5, tangentPoly d which k * base p k := by
  rw [sum_tangentPoly_eq]
  exact tangentSlope_eval_poly which d p

theorem tangentSlope_ok (d : Fin 252) (p : Fin 10) (which : Bool) :
    tangentSlope d p which =
      tangentDirection which p -
        ∑ i : Fin 5, weights d p i * tangentDirection which (label d i) := by
  rw [tangentSlope_poly]
  congr 1
  calc
    (∑ k : Fin 5, tangentPoly d which k * base p k)
      = ∑ k : Fin 5, tangentPoly d which k *
          ∑ i : Fin 5, weights d p i * base (label d i) k := by
        refine sum_congr rfl fun k _ => ?_
        simpa only [point_eq] using
          congrArg (tangentPoly d which k * ·) (weights_ok d p k).symm
    _ = ∑ i : Fin 5, weights d p i *
          ∑ k : Fin 5, tangentPoly d which k * base (label d i) k := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    _ = ∑ i : Fin 5, weights d p i * tangentDirection which (label d i) := by
        refine sum_congr rfl fun i _ =>
          congrArg (weights d p i * ·) (tangentPoly_ok which d i)

variable {K : Type*} [Field K]

/-- Height function on the model rational-tangent line at infinity. -/
def tangentHeight (φ : F9 →+* K) (t : K) (u : Fin 10) : K :=
  φ (tangentDirection false u) + t * φ (tangentDirection true u)

/-- Eleven-point lift along the model rational-tangent line at infinity. -/
def tangentLift (φ : F9 →+* K) (t : K) : Fin 11 → Fin 6 → K :=
  normalLift φ (tangentHeight φ t)

theorem tangent_center_det_ne (φ : F9 →+* K) (t : K) (d : Fin 252) :
    detRow (tangentLift φ t) 0 (row d).val ≠ 0 :=
  height_center_det_ne φ (tangentHeight φ t) d

private theorem tangent_specialized_residual (φ : F9 →+* K) (t : K) (d : Fin 252) (p : Fin 10) :
    tangentHeight φ t p - ∑ i : Fin 5, φ (weights d p i) * tangentHeight φ t (label d i) =
      φ (tangentSlope d p false) + t * φ (tangentSlope d p true) := by
  simp [tangentHeight, tangentSlope_ok, Fin.sum_univ_succ]
  ring

theorem tangent_slope_eq (φ : F9 →+* K) (t : K) (d : Fin 252) (p : Fin 10) :
    detRow (tangentLift φ t) p.succ (row d).val / detRow (tangentLift φ t) 0 (row d).val =
      φ (tangentSlope d p false) + t * φ (tangentSlope d p true) :=
  (height_slope_eq φ (tangentHeight φ t) d p).trans (tangent_specialized_residual φ t d p)

end TruthMines.FanSubfieldObstruction.NrcSecant
