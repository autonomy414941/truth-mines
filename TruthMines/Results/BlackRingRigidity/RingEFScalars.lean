/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingEFBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coefficients in the ordinary ingoing chart, expressed using the
pole-free polynomials of the frozen Cartesian reference. -/

@[expose] public noncomputable section
namespace TruthMines.Results.BlackRingRigidity.RingModel

def polarBx (ν ξ : ℝ) := (1+ν*ξ)/(1-ν)
def polarQx (ν ξ : ℝ) := ν^2/((1-ν)*(1+ν*ξ))
def polarBy (ν ξ η : ℝ) := -psiPositivePoly ν ξ η/((1-ν)^2*(η-1)*rawF ν ξ)
def polarQy (ν ξ η : ℝ) := radialQuotient ν ξ η/((1-ν)^4*(1+ν)*(η-1)^2*rawF ν ξ)

def psiCrossPoly (ν ξ η : ℝ) :=
  (ν^2+1)*(η-1)+2*ν*(ξ^2-2*ξ+η)

theorem psiCrossPoly_identity (ν ξ η : ℝ) :
    2*ν*(1+ν)^2*(ξ-η)^2-psiPositivePoly ν ξ η =
      (1-ν)*(1+ν*η)*psiCrossPoly ν ξ η := by
  unfold psiCrossPoly psiPositivePoly
  ring

theorem sqrt_ratio {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    Real.sqrt (2/(1-ν)) =
      Real.sqrt (2*(1+ν))/Real.sqrt (1-ν^2) := by
  have hγ := sub_pos.mpr hν1
  have hβ : 0<1-ν^2 := by nlinarith [mul_pos hγ (by linarith : 0<1+ν)]
  have hA : 0<2*(1+ν) := by positivity
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by positivity : 0≤2/(1-ν)),
    Real.sq_sqrt hA.le,Real.sq_sqrt hβ.le]
  field_simp [hγ.ne',hβ.ne']
  ring

theorem latLat_polar {ν ξ η : ℝ} (hν : 0<ν) (hν1 : ν<1)
    (hξ₁ : -1<ξ) (hξ₂ : ξ<1) (hξη : ξ-η≠0) :
    latLat ν ξ η = (polarBx ν ξ/(1-ξ^2)+polarQx ν ξ)/(ξ-η)^2 := by
  have hG1 : 0<1-ξ^2 := by nlinarith [mul_pos (by linarith : 0<1+ξ) (sub_pos.mpr hξ₂)]
  have hG2 : 0<1+ν*ξ := by nlinarith [mul_lt_mul_of_pos_left hξ₁ hν]
  unfold latLat scaleSq G polarBx polarQx
  rw [F_raw]
  unfold rawF
  field_simp [(sub_pos.mpr hν1).ne',hG1.ne',hG2.ne',hξη,show 1+ν^2≠0 by positivity]
  ring

theorem azAz_polar {ν ξ η : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    azAz ν ξ η = polarBx ν ξ*(1-ξ^2)/(ξ-η)^2 := by
  unfold azAz polarBx scaleSq angleScaleSq G
  by_cases hξη : ξ-η=0
  · simp [hξη]
  · field_simp [(sub_pos.mpr hν1).ne',hξη,show 1+ν^2≠0 by positivity]

theorem ringRing_polar {ν ξ η : ℝ} (hν : 0<ν) (hν1 : ν<1)
    (hFξ : F ν ξ≠0) (hFη : F ν η≠0) (hξη : ξ-η≠0) (hη : η< -1) :
    ringRing ν ξ η = polarBy ν ξ η*(η^2-1)/(ξ-η)^2 := by
  rw [ringRing_factor hν hν1 hFξ hFη hξη]
  have hf : rawF ν ξ≠0 := by
    intro h
    exact hFξ (by rw [F_raw,h,zero_div])
  unfold polarBy
  field_simp [(sub_pos.mpr hν1).ne',hf,hξη,show η-1≠0 by linarith]
  ring

theorem timeEtaEF_factor {ν ξ η : ℝ} (hν : 0<ν) (hν1 : ν<1)
    (hFξ : F ν ξ≠0) (hH : 1+ν*η≠0) :
    timeEtaEF ν ξ η =
      Real.sqrt (2/(1-ν))*ν^3*(η+1)/((ν-1)*rawF ν ξ) := by
  have hf : rawF ν ξ≠0 := by
    intro h
    exact hFξ (by rw [F_raw,h,zero_div])
  have hβ : 0<1-ν^2 := by nlinarith [mul_pos (sub_pos.mpr hν1) (by linarith : 0<1+ν)]
  unfold timeEtaEF timeTime timeRing cross efBt efBψ
  simp only [F_raw,sqrt_ratio hν hν1]
  field_simp [(sub_pos.mpr hν1).ne',(sub_neg.mpr hν1).ne,hH,hf,
    (Real.sqrt_pos_of_pos hβ).ne',show 1+ν^2≠0 by positivity]
  unfold rawF
  ring

theorem psiEtaEF_factor {ν ξ η : ℝ} (hν : 0<ν) (hν1 : ν<1)
    (hFξ : F ν ξ≠0) (hFη : F ν η≠0) (hH : 1+ν*η≠0) (hξη : ξ-η≠0) :
    psiEtaEF ν ξ η =
      ν^3*(η+1)^2*psiCrossPoly ν ξ η/
        (Real.sqrt (1-ν^2)*(1-ν)^2*rawF ν ξ*(ξ-η)^2) := by
  have hf : rawF ν ξ≠0 := by
    intro h
    exact hFξ (by rw [F_raw,h,zero_div])
  have hβ : 0<1-ν^2 := by nlinarith [mul_pos (sub_pos.mpr hν1) (by linarith : 0<1+ν)]
  rw [psiEtaEF,ringRing_factor hν hν1 hFξ hFη hξη]
  unfold timeRing cross efBt efBψ
  rw [F_raw,sqrt_ratio hν hν1]
  field_simp [(sub_pos.mpr hν1).ne',(sub_neg.mpr hν1).ne,hH,hf,hξη,
    (Real.sqrt_pos_of_pos hβ).ne',show 1+ν^2≠0 by positivity]
  rw [Real.sq_sqrt (by positivity : 0≤(1+ν)*2)]
  linear_combination (η+1)^2*(1-ν)*psiCrossPoly_identity ν ξ η

theorem efBψ_sq {ν η : ℝ} (hν : 0<ν) (hν1 : ν<1) (hH : 1+ν*η≠0) :
    (efBψ ν η)^2 = ν^6*(η+1)^2/((1-ν)^3*(1+ν)*(1+ν*η)^2) := by
  have hb : 0<1-ν^2 := by nlinarith [mul_pos (sub_pos.mpr hν1) (by linarith : 0<1+ν)]
  unfold efBψ
  rw [div_pow,mul_pow,mul_pow,neg_sq,div_pow,one_pow,Real.sq_sqrt hb.le]
  field_simp [(sub_pos.mpr hν1).ne',(sub_neg.mpr hν1).ne,hH,hb.ne',show 1+ν≠0 by positivity]
  ring

theorem ef_mixed_spin {ν ξ η : ℝ} (hν : 0<ν) (hν1 : ν<1)
    (hFξ : F ν ξ≠0) (hH : 1+ν*η≠0) :
    2*timeRing ν ξ η*efBt ν η*efBψ ν η =
      4*ν^7*(1+ν)*(η+1)^3/((1-ν)^5*rawF ν ξ*(1+ν*η)^2) := by
  have hf : rawF ν ξ≠0 := by
    intro h
    exact hFξ (by rw [F_raw,h,zero_div])
  have hb : 0<1-ν^2 := by nlinarith [mul_pos (sub_pos.mpr hν1) (by linarith : 0<1+ν)]
  unfold timeRing cross efBt efBψ
  rw [sqrt_ratio hν hν1,F_raw]
  field_simp [(sub_pos.mpr hν1).ne',(sub_neg.mpr hν1).ne,hH,hf,
    (Real.sqrt_pos_of_pos hb).ne',show 1+ν^2≠0 by positivity]
  rw [Real.sq_sqrt (by positivity : 0≤2*(1+ν)),Real.sq_sqrt hb.le]
  ring

theorem etaEtaEF_polar {ν ξ η : ℝ} (hν : 0<ν) (hν1 : ν<1)
    (hFξ : F ν ξ≠0) (hFη : F ν η≠0) (hH : 1+ν*η≠0)
    (hξη : ξ-η≠0) (hη : η< -1) :
    etaEtaEF ν ξ η = (polarBy ν ξ η/(η^2-1)+polarQy ν ξ η)/(ξ-η)^2 := by
  have hf : rawF ν ξ≠0 := by
    intro h
    exact hFξ (by rw [F_raw,h,zero_div])
  have hη₁ : η-1≠0 := by linarith
  have hη₂ : η+1≠0 := by linarith
  have hηs : η^2-1≠0 := by
    nlinarith [mul_pos (by linarith : 0< -1-η) (by linarith : 0<1-η)]
  have hγ := (sub_pos.mpr hν1).ne'
  let denom := (1-ν)^5*(1+ν)*rawF ν ξ*(ξ-η)^2*(η^2-1)*(1+ν*η)^2
  have he : etaEtaEF ν ξ η=etaNumerator ν ξ η/denom := by
    unfold etaEtaEF
    rw [ringRing_factor hν hν1 hFξ hFη hξη,efBt_sq hν hν1,efBψ_sq hν hν1 hH,
      ef_mixed_spin hν hν1 hFξ hH]
    unfold radialRadial scaleSq G timeTime etaNumerator denom
    simp only [F_raw]
    have hηs' : 1-η^2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hηs))
    field_simp [hγ,hf,hξη,hηs,hηs',hH,show 1+ν≠0 by positivity,show 1+ν^2≠0 by positivity]
    ring
  rw [he]
  unfold polarBy polarQy denom
  have hfactor : η^2-1=(η-1)*(η+1) := by ring
  rw [hfactor]
  field_simp [hγ,hf,hξη,hη₁,hη₂,hH,show 1+ν≠0 by positivity]
  linear_combination -radialQuotient_identity ν ξ η

end TruthMines.Results.BlackRingRigidity.RingModel
