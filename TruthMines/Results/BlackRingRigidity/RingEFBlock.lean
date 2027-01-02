/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingEFPolynomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two angular directions and the ingoing radial block of the
balanced canonical metric. The determinant computation uses a genuine
Schur complement before cancelling the horizon factor. -/

@[expose] public noncomputable section
namespace TruthMines.Results.BlackRingRigidity.RingModel

theorem F_raw (ν z : ℝ) : F ν z=rawF ν z/(1+ν^2) := by
  unfold F lam rawF
  field_simp [show 1+ν^2≠0 by positivity]
  ring

theorem ringRing_factor {ν ξ η : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hFξ : F ν ξ ≠ 0) (hFη : F ν η ≠ 0) (hξη : ξ-η ≠ 0) :
    ringRing ν ξ η =
      -psiPositivePoly ν ξ η*(1+η)/((1-ν)^2*rawF ν ξ*(ξ-η)^2) := by
  have hrawξ : rawF ν ξ ≠ 0 := by
    intro h
    exact hFξ (by rw [F_raw,h,zero_div])
  have hrawη : rawF ν η ≠ 0 := by
    intro h
    exact hFη (by rw [F_raw,h,zero_div])
  have h1ν := (sub_pos.mpr hν1).ne'
  have hν2 : 1+ν^2≠0 := by positivity
  unfold ringRing
  rw [cross_sq hν,F_raw,F_raw]
  unfold scaleSq angleScaleSq G
  field_simp [hrawξ,hrawη,h1ν,hν2,hξη]
  unfold rawF psiPositivePoly
  ring

def etaEtaEF (ν ξ η : ℝ) :=
    radialRadial ν ξ η + timeTime ν ξ η*(efBt ν η)^2 +
      2*timeRing ν ξ η*efBt ν η*efBψ ν η + ringRing ν ξ η*(efBψ ν η)^2

def timeEtaEF (ν ξ η : ℝ) :=
    timeTime ν ξ η*efBt ν η+timeRing ν ξ η*efBψ ν η

def psiEtaEF (ν ξ η : ℝ) :=
    timeRing ν ξ η*efBt ν η+ringRing ν ξ η*efBψ ν η

theorem ef_spatial_block_det (ν ξ η : ℝ) :
    ringRing ν ξ η*etaEtaEF ν ξ η-(psiEtaEF ν ξ η)^2 =
      ringRing ν ξ η*radialRadial ν ξ η +
        (efBt ν η)^2*(timeTime ν ξ η*ringRing ν ξ η-(timeRing ν ξ η)^2) := by
  unfold etaEtaEF psiEtaEF
  ring

theorem efBt_sq {ν η : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    (efBt ν η)^2 =
      2*ν^6*(η+1)^2/((1-ν)^5*(1+ν*η)^2) := by
  unfold efBt
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hne₁ := (sub_pos.mpr hν1).ne'
  have hne₂ := (sub_neg.mpr hν1).ne
  by_cases hη : 1+ν*η=0
  · simp [hη]
  · field_simp [hne₁,hne₂,hη]
    ring

theorem ef_spatial_block_det_factor {ν ξ η : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hFξ : F ν ξ ≠ 0) (hFη : F ν η ≠ 0) (hGη : G ν η ≠ 0) (hξη : ξ-η ≠ 0)
    (hη : η < -1) :
    ringRing ν ξ η*etaEtaEF ν ξ η-(psiEtaEF ν ξ η)^2 =
      -detPositivePoly ν ξ η/((1-ν)^6*(η-1)*(ξ-η)^4) := by
  have hη₁ : η-1 ≠ 0 := by linarith
  have hη₂ : η+1 ≠ 0 := by linarith
  have hη3 : 1+ν*η ≠ 0 := by
    intro h
    exact hGη (by simp [G,h])
  have hrawξ : rawF ν ξ ≠ 0 := by
    intro h
    exact hFξ (by rw [F_raw,h,zero_div])
  rw [ef_spatial_block_det,block_delta hFξ hFη hξη,
    ringRing_factor hν hν1 hFξ hFη hξη,efBt_sq hν hν1]
  unfold radialRadial scaleSq angleScaleSq
  rw [F_raw]
  unfold G
  have hfact : 1-η^2 = -(η-1)*(η+1) := by ring
  rw [hfact]
  have hη3' : 1+η*ν≠0 := by simpa [mul_comm] using hη3
  field_simp [(sub_pos.mpr hν1).ne',hrawξ,hξη,hη₁,hη₂,hη3,hη3',show 1+ν^2≠0 by positivity]
  unfold psiPositivePoly detPositivePoly
  ring

theorem ef_psi_pos {ν ξ η : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hξ₁ : -1 < ξ) (hξ₂ : ξ < 1) (hη : η < -1)
    (hFη : F ν η ≠ 0) : 0 < ringRing ν ξ η := by
  have hf := F_latitude_pos hν hν1 hξ₁
  have hraw : 0 < rawF ν ξ := by
    unfold rawF
    nlinarith [mul_lt_mul_of_pos_left hξ₁ hν,sq_pos_of_pos (sub_pos.mpr hν1)]
  rw [ringRing_factor hν hν1 hf.ne' hFη (by linarith : 0<ξ-η).ne']
  exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr
    (psiPositivePoly_pos hν hν1 hξ₁.le hξ₂.le hη.le)) (by linarith))
      (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hν1)) hraw) (sq_pos_of_pos (by linarith)))

theorem ef_spatial_block_det_pos {ν ξ η : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hξ₁ : -1 < ξ) (hξ₂ : ξ < 1) (hη : η < -1)
    (hFη : F ν η ≠ 0) (hGη : G ν η ≠ 0) :
    0 < ringRing ν ξ η*etaEtaEF ν ξ η-(psiEtaEF ν ξ η)^2 := by
  have hf := F_latitude_pos hν hν1 hξ₁
  rw [ef_spatial_block_det_factor hν hν1 hf.ne' hFη hGη
    (by linarith : 0<ξ-η).ne' hη]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (detPositivePoly_pos hν hν1 hξ₁.le hξ₂.le hη.le))
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hν1) _) (by linarith))
      (pow_pos (by linarith : 0<ξ-η) _))

/-- Positive definiteness of the actual two-dimensional spatial block,
proved by completing the square, without imposing any frame normalization. -/
theorem ef_spatial_block_pos {ν ξ η u v : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hξ₁ : -1 < ξ) (hξ₂ : ξ < 1) (hη : η < -1)
    (hFη : F ν η ≠ 0) (hGη : G ν η ≠ 0) (hn : u≠0 ∨ v≠0) :
    0 < etaEtaEF ν ξ η*u^2+2*psiEtaEF ν ξ η*u*v+ringRing ν ξ η*v^2 := by
  let C := ringRing ν ξ η
  let A := etaEtaEF ν ξ η
  let B := psiEtaEF ν ξ η
  have hc : 0<C := ef_psi_pos hν hν1 hξ₁ hξ₂ hη hFη
  have hd : 0<C*A-B^2 := ef_spatial_block_det_pos hν hν1 hξ₁ hξ₂ hη hFη hGη
  change 0<A*u^2+2*B*u*v+C*v^2
  have he : A*u^2+2*B*u*v+C*v^2 =
      C*(v+B/C*u)^2+(C*A-B^2)/C*u^2 := by
    field_simp [hc.ne']
    ring
  rw [he]
  rcases hn with hu | hv
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (div_pos hd hc) (sq_pos_of_ne_zero hu))
  · by_cases hu : u=0
    · simp [hu,mul_pos hc (sq_pos_of_ne_zero hv)]
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (div_pos hd hc) (sq_pos_of_ne_zero hu))

end TruthMines.Results.BlackRingRigidity.RingModel
