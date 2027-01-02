/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.CanonicalRingMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The strict all-spin cubic sign in the actual ergoregion.
The endpoint at the stationary limit is handled separately so the
half-open substitution does not lose that level. -/

@[expose] public noncomputable section
namespace TruthMines.Results.BlackRingRigidity

def ergoregionCubic (ν η : ℝ) :=
  4*ν^2*η^3+(3*ν^3+5*ν)*η^2+(2*ν^2+2)*η+ν-ν^3

theorem ergoregionCubic_derivative_factor (ν η : ℝ) :
    ergoregionCubic ν η =
      2*ν*RingModel.G ν η -
        (1+2*ν*η+ν^2)*(ν-2*η-3*ν*η^2) := by
  unfold ergoregionCubic RingModel.G
  ring

def ergoregionCertificate (s u : ℝ) : ℝ :=
    16*s^2 +
    16*s^2*u +
    48*s^3 +
    48*s^3*u +
    24*s^3*u^2 +
    8*s^3*u^3 +
    52*s^4 +
    52*s^4*u +
    36*s^4*u^2 +
    12*s^4*u^3 +
    24*s^5 +
    24*s^5*u +
    18*s^5*u^2 +
    6*s^5*u^3 +
    4*s^6 +
    4*s^6*u +
    3*s^6*u^2 +
    s^6*u^3

theorem ergoregionCertificate_identity {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    -4*(1+s)^5*(1+u)^3 *
      ergoregionCubic (1/(1+s))
        ((-(1+s)+u*(-((1+s)^2+1)/(2*(1+s))))/(1+u)) =
      ergoregionCertificate s u := by
  unfold ergoregionCubic ergoregionCertificate
  have hS : 1+s ≠ 0 := by positivity
  have hU : 1+u ≠ 0 := by positivity
  field_simp [hS,hU]
  ring

theorem ergoregionCertificate_pos {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    0 < ergoregionCertificate s u := by
  unfold ergoregionCertificate
  positivity

theorem ergoregionCubic_neg {ν η : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hη1 : -1/ν ≤ η) (hη2 : η ≤ -(1+ν^2)/(2*ν)) :
    ergoregionCubic ν η < 0 := by
  let B := -(1+ν^2)/(2*ν)
  let A := -1/ν
  have hB : B < -1 := by
    dsimp [B]
    apply (div_lt_iff₀ (by positivity : 0<2*ν)).mpr
    nlinarith [sq_pos_of_pos (sub_pos.mpr hν1)]
  have hBA : A < B := by
    dsimp [A,B]
    have hh : 0 < 1-ν^2 := by nlinarith [mul_pos (sub_pos.mpr hν1) (by linarith : 0<1+ν)]
    rw [div_lt_div_iff₀ hν (by positivity : 0<2*ν)]
    nlinarith [mul_pos hν hh]
  rcases eq_or_lt_of_le hη2 with he | hl
  · change η=B at he
    subst η
    have hH : 1+2*ν*B+ν^2=0 := by dsimp [B]; field_simp [hν.ne']; ring
    have hG : RingModel.G ν B < 0 := by
      unfold RingModel.G
      apply mul_neg_of_neg_of_pos
      · nlinarith [mul_pos (by linarith : 0 < -1-B) (by linarith : 0 < 1-B)]
      · nlinarith [mul_pos (sub_pos.mpr hBA) hν,show ν*A = -1 by
          dsimp [A]; field_simp [hν.ne']]
    rw [ergoregionCubic_derivative_factor,hH,zero_mul,sub_zero]
    exact mul_neg_of_pos_of_neg (by positivity) hG
  · let s := (1-ν)/ν
    let u := (η-A)/(B-η)
    have hs : 0 < s := div_pos (sub_pos.mpr hν1) hν
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hη1) (sub_nonneg.mpr hl.le)
    have eS : 1+s=ν⁻¹ := by dsimp [s]; field_simp [hν.ne']; ring
    have eA : -(1+s)=A := by rw [eS]; simp [A,div_eq_mul_inv]
    have eB : -((1+s)^2+1)/(2*(1+s))=B := by
      rw [eS]
      dsimp [B]
      field_simp [hν.ne']
    have eU : (A+u*B)/(1+u)=η := by
      apply (div_eq_iff (by positivity : 1+u≠0)).mpr
      have hd : 0 < B-η := sub_pos.mpr hl
      have hEq : u*(B-η)=η-A := div_mul_cancel₀ _ hd.ne'
      linear_combination hEq
    have h := ergoregionCertificate_pos hs hu
    rw [← ergoregionCertificate_identity hs hu,eA,eB,eU,eS,one_div,inv_inv] at h
    have hp : 0 < 4*(ν⁻¹)^5*(1+u)^3 := by positivity
    by_contra! hn
    have hh := mul_nonneg hp.le hn
    nlinarith only [h,hh]

end TruthMines.Results.BlackRingRigidity
