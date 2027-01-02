/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingPullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Cartesian Jacobian factors into the two planar polar frames,
the exact two-variable level change, and a determinant-one shear. -/

@[expose] public noncomputable section
open Set Matrix
namespace TruthMines.Results.BlackRingRigidity.RingModel

def planarJac (x : E) : Matrix I I ℝ :=
  !![1,0,0,0,0;0,2*x 1,2*x 2,0,0;0,0,0,2*x 3,2*x 4;
     0,-x 2/u1 x,x 1/u1 x,0,0;0,0,0,-x 4/u2 x,x 3/u2 x]

def levelJac (x : E) : Matrix I I ℝ :=
  let d := 2/sigma0 x
  let t := (1/sigma0 x)^2
  !![1,0,0,0,0;0,-d*ringU x*t,-2*d*u1 x*t,0,0;
     0,2*d*u2 x*t,-d*ringU x*t,0,0;0,0,0,1,0;0,0,0,0,1]

def shearJac (ν : ℝ) (x : E) : Matrix I I ℝ :=
  !![1,0,efBt ν (ringEta x),0,0;0,1,0,0,0;0,0,1,0,0;
     0,0,0,1,0;0,0,efBψ ν (ringEta x),0,1]

theorem planarJac_det {x : E} (h1 : u1 x≠0) (h2 : u2 x≠0) : (planarJac x).det = -4 := by
  simp [planarJac,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove]
  field_simp [h1,h2]
  unfold u1 u2
  ring

theorem levelJac_det {x : E} (hσ : 0<sigma0 x) :
    (levelJac x).det=4/(sigma0 x)^4 := by
  simp [levelJac,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove]
  field_simp [hσ.ne']
  linear_combination -4*sigma0_sq_ringU x

theorem shearJac_det (ν : ℝ) (x : E) : (shearJac ν x).det=1 := by
  simp [shearJac,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove]

theorem chartJac_factor {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈slit ν) :
    chartJac ν x=shearJac ν x*levelJac x*planarJac x := by
  apply Matrix.ext
  intro j i
  obtain ⟨hi0,hi1,hi2,hi3,hi4⟩ := chartJac_entry hν hx i
  fin_cases j
  · change chartJac ν x 0 i = (shearJac ν x*levelJac x*planarJac x) 0 i
    rw [hi0]
    fin_cases i <;> simp [shearJac,levelJac,planarJac,Matrix.mul_apply,Fin.sum_univ_five,
      scaledDEta,ringDu1,ringDu2,e,Pi.single_apply] <;> ring
  · change chartJac ν x 1 i = (shearJac ν x*levelJac x*planarJac x) 1 i
    rw [hi1]
    fin_cases i <;> simp [shearJac,levelJac,planarJac,Matrix.mul_apply,Fin.sum_univ_five,
      scaledDXi,ringDu1,ringDu2,e,Pi.single_apply] <;> ring
  · change chartJac ν x 2 i = (shearJac ν x*levelJac x*planarJac x) 2 i
    rw [hi2]
    fin_cases i <;> simp [shearJac,levelJac,planarJac,Matrix.mul_apply,Fin.sum_univ_five,
      scaledDEta,ringDu1,ringDu2,e,Pi.single_apply] <;> ring
  · change chartJac ν x 3 i = (shearJac ν x*levelJac x*planarJac x) 3 i
    rw [hi3]
    fin_cases i <;> simp [shearJac,levelJac,planarJac,Matrix.mul_apply,Fin.sum_univ_five,
      ringOm1,e,Pi.single_apply]
  · change chartJac ν x 4 i = (shearJac ν x*levelJac x*planarJac x) 4 i
    rw [hi4]
    fin_cases i <;> simp [shearJac,levelJac,planarJac,Matrix.mul_apply,Fin.sum_univ_five,
      scaledDEta,ringDu1,ringDu2,ringOm2,e,Pi.single_apply] <;> ring

theorem chartJac_det {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈slit ν) :
    (chartJac ν x).det= -(2/sigma0 x)^4 := by
  rw [chartJac_factor hν hx,Matrix.det_mul,Matrix.det_mul,shearJac_det,
    levelJac_det hx.1,planarJac_det (u1_pos_of_slit hx).ne' (u2_pos_of_slit hx).ne']
  have hσ : 0<sigma0 x := hx.1
  field_simp [hσ.ne']
  ring

theorem reference_det_slit {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈slit ν) :
    (reference ν x).det= -(rawF ν (ringXi x))^2/(1-ν)^4 := by
  have hp := congrArg Matrix.det (chart_pullback hν hν1 hx)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,chartJac_det hν hx] at hp
  change (-(2/sigma0 x)^4)* (canonical ν (ringXi x) (ringEta x)).det *
     (-(2/sigma0 x)^4)=(reference ν x).det at hp
  obtain ⟨hξ₁,hξ₂⟩ := strict_latitude hx
  have hη := strict_eta hx
  have hb := chart_mapsTo hν hν1 hx
  have hGη : G ν (ringEta x)≠0 := hb.2.2.2.1
  rw [canonical_det_balanced hν hν1 hξ₁ hξ₂ hη hx.2.2.2.2 hGη,ringXi_eta_diff] at hp
  have hσ : 0<sigma0 x := hx.1
  rw [← hp]
  unfold rawF
  field_simp [hσ.ne',(sub_pos.mpr hν1).ne']

end TruthMines.Results.BlackRingRigidity.RingModel
