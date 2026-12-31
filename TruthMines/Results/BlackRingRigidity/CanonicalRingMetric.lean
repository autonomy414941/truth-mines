/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ReferenceData
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The canonical balanced Emparan--Reall C-metric

The ordinary (t, ξ, η, φ̃, ψ̃) chart of hep-th/0402149,
equations (3.1)--(3.7), with the normalized angular periods used
by the fixed Cartesian reference. This chart is only used away
from its coordinate poles; the Cartesian statement remains global.
-/

@[expose] public noncomputable section

open Set Matrix
namespace TruthMines.Results.BlackRingRigidity
namespace RingModel

def lam (ν : ℝ) := 2*ν/(1+ν^2)

def F (ν z : ℝ) := 1+lam ν*z

def G (ν z : ℝ) := (1-z^2)*(1+ν*z)

def scaleSq (ν : ℝ) := (1+ν^2)/(1-ν)

def angleScaleSq (ν : ℝ) := 1/(1+ν^2)

def cross (ν : ℝ) :=
  ν*(1+ν)*Real.sqrt (2*(1+ν))/((1-ν)*(1+ν^2))

theorem lam_pos {ν : ℝ} (hν : 0 < ν) : 0 < lam ν := by
  unfold lam
  positivity

theorem lam_lt_one {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) : lam ν < 1 := by
  unfold lam
  apply (div_lt_one (by positivity : 0 < 1+ν^2)).mpr
  nlinarith [sq_pos_of_pos (sub_pos.mpr hν1)]

theorem F_latitude_pos {ν ξ : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (hξ : -1 < ξ) :
    0 < F ν ξ := by
  unfold F
  nlinarith [mul_lt_mul_of_pos_left hξ (lam_pos hν), lam_lt_one hν hν1]

theorem G_latitude_pos {ν ξ : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hξ1 : -1 < ξ) (hξ2 : ξ < 1) : 0 < G ν ξ := by
  unfold G
  have h1 : 0 < 1-ξ^2 := by nlinarith [mul_pos (sub_pos.mpr hξ2) (by linarith : 0<1+ξ)]
  have h2 : 0 < 1+ν*ξ := by nlinarith [mul_lt_mul_of_pos_left hξ1 hν]
  exact mul_pos h1 h2

theorem cross_sq {ν : ℝ} (hν : 0 < ν) :
    cross ν ^ 2 = 2*ν^2*(1+ν)^3/((1-ν)^2*(1+ν^2)^2) := by
  unfold cross
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

/-- The time--ring-angle block and the three orthogonal coordinates. -/
def sparseMetric (a b c dx dy az : ℝ) : Matrix I I ℝ :=
  !![a,0,0,0,b; 0,dx,0,0,0; 0,0,dy,0,0; 0,0,0,az,0; b,0,0,0,c]

theorem sparseMetric_det (a b c dx dy az : ℝ) :
    (sparseMetric a b c dx dy az).det = dx*dy*az*(a*c-b^2) := by
  simp [sparseMetric, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_two, Fin.succAbove]
  ring

def timeTime (ν ξ η : ℝ) := -F ν η/F ν ξ
def timeRing (ν ξ η : ℝ) := cross ν*(1+η)/F ν ξ
def ringRing (ν ξ η : ℝ) :=
  -(cross ν)^2*(1+η)^2/(F ν ξ*F ν η) -
    scaleSq ν*angleScaleSq ν*F ν ξ*G ν η/((ξ-η)^2*F ν η)
def latLat (ν ξ η : ℝ) := scaleSq ν*F ν ξ/((ξ-η)^2*G ν ξ)
def radialRadial (ν ξ η : ℝ) := -scaleSq ν*F ν ξ/((ξ-η)^2*G ν η)
def azAz (ν ξ η : ℝ) := scaleSq ν*angleScaleSq ν*G ν ξ/(ξ-η)^2

def canonical (ν ξ η : ℝ) : Matrix I I ℝ :=
  sparseMetric (timeTime ν ξ η) (timeRing ν ξ η) (ringRing ν ξ η)
    (latLat ν ξ η) (radialRadial ν ξ η) (azAz ν ξ η)

def metric (ν : ℝ) : MetricField := fun x => canonical ν (x 1) (x 2)

/-- The determinant of the time--ring-angle block, in which the squared
spin contribution cancels exactly. -/
theorem block_delta {ν ξ η : ℝ} (hFξ : F ν ξ ≠ 0) (hFη : F ν η ≠ 0)
    (hξη : ξ-η ≠ 0) :
    timeTime ν ξ η*ringRing ν ξ η-(timeRing ν ξ η)^2 =
      scaleSq ν*angleScaleSq ν*G ν η/(ξ-η)^2 := by
  unfold timeTime ringRing timeRing
  field_simp [hFξ,hFη,hξη]
  ring

theorem canonical_det_raw {ν ξ η : ℝ} (hFξ : F ν ξ ≠ 0)
    (hFη : F ν η ≠ 0) (hGξ : G ν ξ ≠ 0) (hGη : G ν η ≠ 0)
    (hξη : ξ-η ≠ 0) :
    (canonical ν ξ η).det =
      -(scaleSq ν)^4*(angleScaleSq ν)^2*(F ν ξ)^2/(ξ-η)^8 := by
  rw [canonical,sparseMetric_det,block_delta hFξ hFη hξη]
  unfold latLat radialRadial azAz
  field_simp [hFξ,hGξ,hGη,hξη]
  ring

theorem canonical_det_balanced {ν ξ η : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hξ1 : -1 < ξ) (hξ2 : ξ < 1) (hη : η < -1)
    (hFη : F ν η ≠ 0) (hGη : G ν η ≠ 0) :
    (canonical ν ξ η).det =
      -(1+2*ν*ξ+ν^2)^2/((1-ν)^4*(ξ-η)^8) := by
  have hFξ := (F_latitude_pos hν hν1 hξ1).ne'
  have hGξ := (G_latitude_pos hν hν1 hξ1 hξ2).ne'
  have hξη : ξ-η ≠ 0 := (by linarith : 0 < ξ-η).ne'
  rw [canonical_det_raw hFξ hFη hGξ hGη hξη]
  unfold scaleSq angleScaleSq F lam
  field_simp [(sub_pos.mpr hν1).ne',hξη,show 1+ν^2≠0 by positivity]
  ring

end RingModel
end TruthMines.Results.BlackRingRigidity
