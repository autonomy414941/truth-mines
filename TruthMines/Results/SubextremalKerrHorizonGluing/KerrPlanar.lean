module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KillingTensors

/-!
# The conformal pushforward separates exactly the tracefree part
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


def diagonal (a m d x y z : ℝ) :=
  (1/2:ℝ)*((a^2*x + 2*a*m*y + m^2*z) - (m^2*x + 2*m*d*y + d^2*z))

def mixed (a m d x y z : ℝ) :=
  a*m*x + (a*d + m^2)*y + m*d*z

lemma conformal_identity (a m d x y z u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (h : a*d - m^2 ≠ 0) :
    let g := u*v*(a^2+m^2)
    let f := u*v*(m*(a+d))
    let k := u*v*(m^2+d^2)
    let D := u^2*v^2*(a*d-m^2)^2
    let t := k/D*x + 2*(-f/D)*y + g/D*z
    let w := diagonal (d/(a*d-m^2)) (-m/(a*d-m^2)) (a/(a*d-m^2)) x y z
    let r := mixed (d/(a*d-m^2)) (-m/(a*d-m^2)) (a/(a*d-m^2)) x y z
    x - 1/2*t*g = (a^2-m^2)*w + 2*a*m*r ∧
    y - 1/2*t*f = (a*m-m*d)*w + (a*d+m^2)*r ∧
    z - 1/2*t*k = (m^2-d^2)*w + 2*m*d*r := by
  dsimp only [diagonal,mixed]
  generalize he : a*d - m^2 = q at h ⊢
  refine ⟨?_,?_,?_⟩ <;> field_simp [hu,hv,h] <;> rw [← he] <;> ring

def kTrace (b : ℝ) (p : Pt2) (x y z : ℝ) :=
  unitKerrHorInv22 b p*x + 2*unitKerrHorInv23 b p*y + unitKerrHorInv33 b p*z

def kDiff (b : ℝ) (p : Pt2) :=
  diagonal (dThetaFwdInv11 b p) (dThetaFwdInv12 b p) (dThetaFwdInv22 b p)

def kMixed (b : ℝ) (p : Pt2) :=
  mixed (dThetaFwdInv11 b p) (dThetaFwdInv12 b p) (dThetaFwdInv22 b p)

theorem conformal_vanish {b : ℝ} {p : Pt2} {x y z : ℝ}
    (hw : kDiff b p x y z = 0) (hr : kMixed b p x y z = 0) :
    x - 1/2*kTrace b p x y z*unitKerrHorG22 b p = 0 ∧
    y - 1/2*kTrace b p x y z*unitKerrHorG23 b p = 0 ∧
    z - 1/2*kTrace b p x y z*unitKerrHorG33 b p = 0 := by
  obtain ⟨hg,hf,hk,hd⟩ := unitKerrHorG_eq_conf_dTheta b p
  have he := conformal_identity (dThetaFwd11 b p) (dThetaFwd12 b p) (dThetaFwd22 b p)
    x y z (thetaConfFactor b p) (4/(1+normSq2 (thetaFwd b p))^2)
    (thetaConfFactor_pos b p).ne'
    (div_ne_zero (by norm_num) (pow_ne_zero 2 (one_add_normSq2_ne_zero _)))
    (det_dThetaFwd_pos b p).ne'
  simp only [kDiff,kMixed,dThetaFwdInv11,dThetaFwdInv12,dThetaFwdInv22,dThetaFwdDet] at hw hr
  simp only [hw,hr,mul_zero,add_zero] at he
  unfold kTrace unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
  rw [hg,hf,hk,hd]
  exact he

end TruthMines.SubextremalKerrHorizonGluing.Correction
