/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.CanonicalRingMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive polynomial certificates for the spatial reference block

The supplied exact integer-polynomial certificate is rendered here as
Lean ring identities and strict inequalities. The latitude endpoint
ξ = -1 is handled directly by the leading coefficient of the cleared
latitude polynomial, rather than relying on a strict inequality under
a limit.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.BlackRingRigidity
namespace RingModel

def psiPositivePoly (ν ξ η : ℝ) : ℝ :=
    1 + (-1)*η + (-1)*ν +
    ν*η^2 + 4*ν*ξ + (-4)*ν*ξ*η +
    ν^2 + 3*ν^2*η^2 + (-4)*ν^2*ξ +
    (-4)*ν^2*ξ*η + 6*ν^2*ξ^2 + (-2)*ν^2*ξ^2*η +
    (-1)*ν^3 + 2*ν^3*η + 3*ν^3*η^2 +
    (-8)*ν^3*ξ*η + 2*ν^3*ξ^2 + 2*ν^3*ξ^2*η +
    (-1)*ν^4*η + ν^4*η^2

def detPositivePoly (ν ξ η : ℝ) : ℝ :=
    1 + (-1)*η + (-4)*ν +
    2*ν*η + 2*ν*η^2 + 4*ν*ξ +
    (-4)*ν*ξ*η + 7*ν^2 + ν^2*η +
    (-2)*ν^2*η^2 + (-2)*ν^2*η^3 + (-16)*ν^2*ξ +
    4*ν^2*ξ*η + 4*ν^2*ξ*η^2 + 6*ν^2*ξ^2 +
    (-2)*ν^2*ξ^2*η + (-8)*ν^3 + (-4)*ν^3*η +
    (-4)*ν^3*η^2 + 2*ν^3*η^3 + 2*ν^3*η^4 +
    24*ν^3*ξ + 8*ν^3*ξ*η + (-4)*ν^3*ξ*η^2 +
    (-4)*ν^3*ξ*η^3 + (-16)*ν^3*ξ^2 + 2*ν^3*ξ^2*η +
    2*ν^3*ξ^2*η^2 + 7*ν^4 + ν^4*η +
    4*ν^4*η^2 + 4*ν^4*η^3 + (-2)*ν^4*η^4 +
    (-2)*ν^4*η^5 + (-16)*ν^4*ξ + (-8)*ν^4*ξ*η +
    (-8)*ν^4*ξ*η^2 + 4*ν^4*ξ*η^3 + 4*ν^4*ξ*η^4 +
    12*ν^4*ξ^2 + 4*ν^4*ξ^2*η + (-2)*ν^4*ξ^2*η^2 +
    (-2)*ν^4*ξ^2*η^3 + (-4)*ν^5 + 2*ν^5*η +
    2*ν^5*η^2 + (-4)*ν^5*η^3 + (-4)*ν^5*η^4 +
    2*ν^5*η^5 + 2*ν^5*η^6 + 4*ν^5*ξ +
    (-4)*ν^5*ξ*η + 8*ν^5*ξ*η^2 + 8*ν^5*ξ*η^3 +
    (-4)*ν^5*ξ*η^4 + (-4)*ν^5*ξ*η^5 + (-4)*ν^5*ξ^2*η +
    (-4)*ν^5*ξ^2*η^2 + 2*ν^5*ξ^2*η^3 + 2*ν^5*ξ^2*η^4 +
    ν^6 + (-1)*ν^6*η

def psiCertificate (s t u : ℝ) : ℝ :=
    32 + 32*u + 8*u^2 +
    32*t*u + 16*t*u^2 + 8*t^2*u^2 +
    64*s + 56*s*u + 12*s*u^2 +
    48*s*t*u + 24*s*t*u^2 + 12*s*t^2*u^2 +
    48*s^2 + 36*s^2*u + 6*s^2*u^2 +
    16*s^2*t + 32*s^2*t*u + 12*s^2*t*u^2 +
    4*s^2*t^2*u + 6*s^2*t^2*u^2 + 16*s^3 +
    10*s^3*u + s^3*u^2 + 16*s^3*t +
    12*s^3*t*u + 2*s^3*t*u^2 + 2*s^3*t^2*u +
    s^3*t^2*u^2 + 2*s^4 + s^4*u +
    4*s^4*t + 2*s^4*t*u + 2*s^4*t^2 +
    s^4*t^2*u

def detCertificate (s t u : ℝ) : ℝ :=
    32*u^2 + 64*u^3 + 48*u^4 +
    16*u^5 + 2*u^6 + 32*t*u^3 +
    48*t*u^4 + 24*t*u^5 + 4*t*u^6 +
    8*t^2*u^4 + 8*t^2*u^5 + 2*t^2*u^6 +
    32*s*u + 96*s*u^2 + 112*s*u^3 +
    64*s*u^4 + 18*s*u^5 + 2*s*u^6 +
    32*s*t*u^2 + 80*s*t*u^3 + 72*s*t*u^4 +
    28*s*t*u^5 + 4*s*t*u^6 + 8*s*t^2*u^3 +
    16*s*t^2*u^4 + 10*s*t^2*u^5 + 2*s*t^2*u^6 +
    32*s^2 + 96*s^2*u + 112*s^2*u^2 +
    64*s^2*u^3 + 18*s^2*u^4 + 2*s^2*u^5 +
    32*s^2*t*u + 80*s^2*t*u^2 + 72*s^2*t*u^3 +
    28*s^2*t*u^4 + 4*s^2*t*u^5 + 8*s^2*t^2*u^2 +
    16*s^2*t^2*u^3 + 10*s^2*t^2*u^4 + 2*s^2*t^2*u^5 +
    64*s^3 + 104*s^3*u + 64*s^3*u^2 +
    18*s^3*u^3 + 2*s^3*u^4 + 64*s^3*t*u +
    72*s^3*t*u^2 + 28*s^3*t*u^3 + 4*s^3*t*u^4 +
    16*s^3*t^2*u^2 + 10*s^3*t^2*u^3 + 2*s^3*t^2*u^4 +
    48*s^4 + 52*s^4*u + 18*s^4*u^2 +
    2*s^4*u^3 + 16*s^4*t + 48*s^4*t*u +
    28*s^4*t*u^2 + 4*s^4*t*u^3 + 4*s^4*t^2*u +
    10*s^4*t^2*u^2 + 2*s^4*t^2*u^3 + 16*s^5 +
    12*s^5*u + 2*s^5*u^2 + 16*s^5*t +
    16*s^5*t*u + 4*s^5*t*u^2 + 4*s^5*t^2*u +
    2*s^5*t^2*u^2 + 2*s^6 + s^6*u +
    4*s^6*t + 2*s^6*t*u + 2*s^6*t^2 +
    s^6*t^2*u

def psiAxisCertificate (s u : ℝ) : ℝ :=
    8*u^2 + 12*s*u^2 + 4*s^2*u +
    6*s^2*u^2 + 2*s^3*u + s^3*u^2 +
    2*s^4 + s^4*u

def detAxisCertificate (s u : ℝ) : ℝ :=
    8*u^4 + 8*u^5 + 2*u^6 +
    8*s*u^3 + 16*s*u^4 + 10*s*u^5 +
    2*s*u^6 + 8*s^2*u^2 + 16*s^2*u^3 +
    10*s^2*u^4 + 2*s^2*u^5 + 16*s^3*u^2 +
    10*s^3*u^3 + 2*s^3*u^4 + 4*s^4*u +
    10*s^4*u^2 + 2*s^4*u^3 + 4*s^5*u +
    2*s^5*u^2 + 2*s^6 + s^6*u

theorem psiPositivePoly_factor (ν ξ η : ℝ) :
    -2*ν^2*(1+ν)^3*(1+η)^2*(ξ-η)^2 -
      (1-ν)*(1+ν^2+2*ν*ξ)^2*((1-η^2)*(1+ν*η)) =
      (1+ν^2+2*ν*η)*(-1-η)*psiPositivePoly ν ξ η := by
  unfold psiPositivePoly
  ring

theorem detPositivePoly_factor (ν ξ η : ℝ) :
    (1-ν)^3*psiPositivePoly ν ξ η +
      2*ν^6*(1+η)^3*(1-η)^2*(ξ-η)^2 =
      (1+ν*η)*detPositivePoly ν ξ η := by
  unfold psiPositivePoly detPositivePoly
  ring

theorem psi_certificate_identity {s t u : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (1+s)^4*(1+t)^2*psiPositivePoly (1/(1+s)) ((1-t)/(1+t)) (-1-u) =
      psiCertificate s t u := by
  unfold psiPositivePoly psiCertificate
  have hS : 1+s ≠ 0 := by positivity
  have hT : 1+t ≠ 0 := by positivity
  field_simp [hS,hT]
  ring

theorem psi_axis_certificate_identity {s u : ℝ} (hs : 0 < s) :
    (1+s)^4*psiPositivePoly (1/(1+s)) (-1) (-1-u) =
      psiAxisCertificate s u := by
  unfold psiPositivePoly psiAxisCertificate
  have hS : 1+s ≠ 0 := by positivity
  field_simp [hS]
  ring

theorem psi_certificate_pos {s t u : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 < psiCertificate s t u := by
  unfold psiCertificate
  positivity

theorem psi_axis_certificate_pos {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    0 < psiAxisCertificate s u := by
  unfold psiAxisCertificate
  positivity

theorem psiPositivePoly_pos {ν ξ η : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hξ1 : -1 ≤ ξ) (hξ2 : ξ ≤ 1) (hη : η ≤ -1) : 0 < psiPositivePoly ν ξ η := by
  let s := (1-ν)/ν
  let u := -1-η
  have hs : 0 < s := div_pos (sub_pos.mpr hν1) hν
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have eν : 1/(1+s)=ν := by
    dsimp [s]
    field_simp [hν.ne']
    ring
  have eη : -1-u=η := by dsimp [u]; ring
  rcases eq_or_lt_of_le hξ1 with he | hl
  · have hp := psi_axis_certificate_pos hs hu
    rw [← psi_axis_certificate_identity hs] at hp
    have hh := pos_of_mul_pos_right hp (by positivity : 0 ≤ (1+s)^4)
    simpa only [eν,he,eη] using hh
  · let t := (1-ξ)/(1+ξ)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hξ2) (by linarith)
    have eξ : (1-t)/(1+t)=ξ := by
      dsimp [t]
      field_simp [show 1+ξ≠0 by linarith]
      ring
    have hp := psi_certificate_pos hs ht hu
    rw [← psi_certificate_identity hs ht] at hp
    have hh := pos_of_mul_pos_right hp (by positivity : 0 ≤ (1+s)^4*(1+t)^2)
    rwa [eν,eξ,eη] at hh

theorem det_certificate_identity {s t u : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (1+s)^6*(1+t)^2*detPositivePoly (1/(1+s)) ((1-t)/(1+t)) (-1-u) =
      detCertificate s t u := by
  unfold detPositivePoly detCertificate
  have hS : 1+s ≠ 0 := by positivity
  have hT : 1+t ≠ 0 := by positivity
  field_simp [hS,hT]
  ring

theorem det_axis_certificate_identity {s u : ℝ} (hs : 0 < s) :
    (1+s)^6*detPositivePoly (1/(1+s)) (-1) (-1-u) =
      detAxisCertificate s u := by
  unfold detPositivePoly detAxisCertificate
  have hS : 1+s ≠ 0 := by positivity
  field_simp [hS]
  ring

theorem det_certificate_pos {s t u : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 < detCertificate s t u := by
  unfold detCertificate
  positivity

theorem det_axis_certificate_pos {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    0 < detAxisCertificate s u := by
  unfold detAxisCertificate
  positivity

theorem detPositivePoly_pos {ν ξ η : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hξ1 : -1 ≤ ξ) (hξ2 : ξ ≤ 1) (hη : η ≤ -1) : 0 < detPositivePoly ν ξ η := by
  let s := (1-ν)/ν
  let u := -1-η
  have hs : 0 < s := div_pos (sub_pos.mpr hν1) hν
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have eν : 1/(1+s)=ν := by
    dsimp [s]
    field_simp [hν.ne']
    ring
  have eη : -1-u=η := by dsimp [u]; ring
  rcases eq_or_lt_of_le hξ1 with he | hl
  · have hp := det_axis_certificate_pos hs hu
    rw [← det_axis_certificate_identity hs] at hp
    have hh := pos_of_mul_pos_right hp (by positivity : 0 ≤ (1+s)^6)
    simpa only [eν,he,eη] using hh
  · let t := (1-ξ)/(1+ξ)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hξ2) (by linarith)
    have eξ : (1-t)/(1+t)=ξ := by
      dsimp [t]
      field_simp [show 1+ξ≠0 by linarith]
      ring
    have hp := det_certificate_pos hs ht hu
    rw [← det_certificate_identity hs ht] at hp
    have hh := pos_of_mul_pos_right hp (by positivity : 0 ≤ (1+s)^6*(1+t)^2)
    rwa [eν,eξ,eη] at hh

end RingModel
end TruthMines.Results.BlackRingRigidity
