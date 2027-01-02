/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularTrialJets
import Mathlib.Tactic

/-! # The normalized pointwise regular residual and actual target

The four scalar rows are those of the bordered equation before
correction, in the order r, a, q-a, W. The identities below restore
the exact physical factors of the native unregularized residuals. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F:RegularTrialFields)

def trialTarget (Λ J:ℝ):TargetBackground where
  ρ:=F.rho
  p:=F.logAxial
  q:=F.conformalLogField
  Y:=F.twist J
  Λ:=Λ

def angularScalarRow (μ:ℝ)(i j:ℕ)(ν:ℝ)(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  μ⁻¹^2*(orbD 0 (orbD 0 f) p+i*cotX p*orbD 0 f p)+
    orbD 1 (orbD 1 f) p+j*cotY p*orbD 1 f p-ν*f p

def trialSpinDensity (μ J:ℝ)(p:OrbitPlane):ℝ:=
  μ⁻¹^2*(F.Bx p)^2+(F.By J p)^2

def regularTrialRow (μ Λ J:ℝ)(k:Fin 4)(p:OrbitPlane):ℝ:=
  let N:=F.trialSpinDensity μ J p
  let lam:=Λ*Real.exp (2*F.b p)
  ![angularScalarRow μ 2 2 0 F.r p+conformalDot μ F.r F.r p-(μ⁻¹^2+1)+2*lam,
    angularScalarRow μ 1 1 0 F.a p+cotY p*orbD 1 F.r p+conformalDot μ F.r F.a p-1+2*N+lam,
    angularScalarRow μ 0 0 0 F.b p+cotY p*orbD 1 F.a p-μ⁻¹^2*cotX p*orbD 0 F.a p-
      cotY p*orbD 1 F.r p+conformalDot μ F.a F.a p-conformalDot μ F.r F.a p-N,
    angularScalarRow μ 1 5 4 F.W p+
      conformalDot μ F.r F.W p-4*conformalDot μ F.a F.W p+
      (6*J+4*Real.cos p.2*F.W p)*(orbD 1 F.r p-4*orbD 1 F.a p)/Real.sin p.2] k

theorem trialTarget_potential (Λ J:ℝ)(p:OrbitPlane):
    targetPotential (F.trialTarget Λ J) p=Λ*Real.exp (2*F.b p):=by
  unfold targetPotential trialTarget conformalLogField
  congr 2
  ring

theorem trialTarget_spinDensity (μ Λ J:ℝ){p:OrbitPlane}(hp:p∈Exterior):
    targetTwistEnergy μ (F.trialTarget Λ J) p=F.trialSpinDensity μ J p:=by
  have sy:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have av:0<F.axial p:=F.axial_pos hp
  have e:Real.exp (-4*F.logAxial p)=(F.axial p)⁻¹^4:=by
    unfold logAxial
    rw [show -4*Real.log (F.axial p)= -((4:ℕ)*Real.log (F.axial p)) by norm_num,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log av,inv_pow]
  unfold targetTwistEnergy targetGradientDot trialTarget trialSpinDensity Bx By
  rw [e]
  simp only [Fin.sum_univ_two,d0,d1]
  change (1/4:ℝ)*(F.axial p)⁻¹^4*
    ((μ⁻¹*orbD 0 (F.twist J) p)*(μ⁻¹*orbD 0 (F.twist J) p)+
      orbD 1 (F.twist J) p*orbD 1 (F.twist J) p)=_
  rw [(F.twist_rates J p).1,(F.twist_rates J p).2]
  unfold axial sineExp sineCoord
  simp only [show (1:Fin 2) ≠ 0 by decide, ite_false]
  rw [show Real.exp (-2*F.a p)=(Real.exp (F.a p))⁻¹^2 by
    rw [show -2*F.a p= -((2:ℕ)*F.a p) by norm_num,Real.exp_neg,Real.exp_nat_mul,inv_pow]]
  field_simp [sy,Real.exp_ne_zero _]
  ring

private theorem lap_eq (μ:ℝ){f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:ContDiffAt ℝ ∞ f p):
    laplacian μ f p=conformalLaplacian μ f p:=by
  rw [laplacian_eq_dsum μ hf]
  rfl

private theorem dot_eq (μ:ℝ)(f g:OrbitPlane→ℝ)(p:OrbitPlane):
    targetGradientDot μ f g p=conformalDot μ f g p:=(dot_eq_dsum μ f g p).symm

private theorem dot_orbD (μ:ℝ)(f g:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot μ f g p=μ⁻¹^2*(orbD 0 f p*orbD 0 g p)+orbD 1 f p*orbD 1 g p:=rfl

private theorem lap_orbD (μ:ℝ)(f:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalLaplacian μ f p=μ⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p:=rfl

private theorem raw_lap_add (μ:ℝ){f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (fs:ContDiffAt ℝ ∞ f p)(gs:ContDiffAt ℝ ∞ g p):
    laplacian μ (fun q=>f q+g q) p=laplacian μ f p+laplacian μ g p:=by
  have H(i:Fin 2):d μ i (fun q=>f q+g q)=ᶠ[𝓝 p] fun q=>d μ i f q+d μ i g q:=by
    have f₁:ContDiffAt ℝ 1 f p:=fs.of_le (by simp)
    have Ef : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 f q := f₁.eventually (by simp)
    have g₁:ContDiffAt ℝ 1 g p:=gs.of_le (by simp)
    have Eg : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 g q := g₁.eventually (by simp)
    filter_upwards [Ef,Eg] with q fq gq
    exact d_sumTwo μ i (fq.differentiableAt (by simp)) (gq.differentiableAt (by simp))
  have D(i:Fin 2):d μ i (d μ i (fun q=>f q+g q)) p=d μ i (d μ i f) p+d μ i (d μ i g) p:=by
    rw [d_local_eq μ i (H i)]
    exact d_sumTwo μ i ((d_smoothAt μ i fs).differentiableAt (by simp)) ((d_smoothAt μ i gs).differentiableAt (by simp))
  unfold laplacian divergence
  simp only [Fin.sum_univ_two,D]
  ring

/-- Exact off-shell identification with the four raw residuals. -/
theorem trialTarget_rawResidual (μ Λ J:ℝ){p:OrbitPlane}(hp:p∈Exterior):
    residualAt μ (F.trialTarget Λ J) 0 p=F.rho p*F.regularTrialRow μ Λ J 0 p ∧
    residualAt μ (F.trialTarget Λ J) 1 p=F.rho p*F.regularTrialRow μ Λ J 1 p ∧
    residualAt μ (F.trialTarget Λ J) 3 p=F.regularTrialRow μ Λ J 2 p+F.regularTrialRow μ Λ J 1 p ∧
    residualAt μ (F.trialTarget Λ J) 2 p=
      ((1/2:ℝ)*F.rho p*Real.exp (-2*F.a p)*(Real.sin p.2)^2)*F.regularTrialRow μ Λ J 3 p:=by
  let A:=F.trialTarget Λ J
  have ρs:ContDiffAt ℝ ∞ A.ρ p:=F.rho_smooth.contDiffAt
  have ps:ContDiffAt ℝ ∞ A.p p:=F.logAxial_smoothOn.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have qs:ContDiffAt ℝ ∞ A.q p:=F.conformalLogField_smoothOn.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have Ys:ContDiffAt ℝ ∞ A.Y p:=(F.twist_smooth J).contDiffAt
  have R0:orbD 0 F.rho p=F.rho p*(orbD 0 F.r p+cotX p):=(F.trial_rho_sameDir hp 0).1
  have R1:orbD 1 F.rho p=F.rho p*(orbD 1 F.r p+cotY p):=(F.trial_rho_sameDir hp 1).1
  have R00:orbD 0 (orbD 0 F.rho) p=F.rho p*(orbD 0 (orbD 0 F.r) p+
      (orbD 0 F.r p)^2+2*cotX p*orbD 0 F.r p-1):=(F.trial_rho_sameDir hp 0).2
  have R11:orbD 1 (orbD 1 F.rho) p=F.rho p*(orbD 1 (orbD 1 F.r) p+
      (orbD 1 F.r p)^2+2*cotY p*orbD 1 F.r p-1):=(F.trial_rho_sameDir hp 1).2
  have a0:orbD 0 F.logAxial p=orbD 0 F.a p:=by simpa using F.orbD_logAxial hp 0
  have a1:orbD 1 F.logAxial p=orbD 1 F.a p+cotY p:=F.orbD_logAxial hp 1
  have a00:=(F.trial_logAxial_second hp).1
  have a11:=(F.trial_logAxial_second hp).2
  have sy:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have syID:(cotY p)^2-1/(Real.sin p.2)^2= -1:=by
    unfold cotY
    field_simp [sy]
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  have lapρ:=lap_eq μ ρs
  have lapp:=lap_eq μ ps
  have lapY:=lap_eq μ Ys
  have lam:=F.trialTarget_potential Λ J p
  have N:=F.trialTarget_spinDensity μ Λ J hp
  change targetPotential A p=_ at lam
  change targetTwistEnergy μ A p=_ at N
  have aP:laplacian μ A.p p=μ⁻¹^2*orbD 0 (orbD 0 F.a) p+
      orbD 1 (orbD 1 F.a) p-1/(Real.sin p.2)^2:=by
    rw [lapp]
    change μ⁻¹^2*orbD 0 (orbD 0 F.logAxial) p+orbD 1 (orbD 1 F.logAxial) p=_
    rw [a00,a11];ring
  have qP:laplacian μ A.q p=laplacian μ A.p p+laplacian μ F.b p:=
    raw_lap_add μ ps F.b_smooth.contDiffAt
  have dP:targetGradientDot μ A.p A.p p=
      μ⁻¹^2*(orbD 0 F.a p)^2+(orbD 1 F.a p+cotY p)^2:=by
    rw [dot_eq]
    change μ⁻¹^2*(orbD 0 F.logAxial p*orbD 0 F.logAxial p)+orbD 1 F.logAxial p*orbD 1 F.logAxial p=_
    rw [a0,a1];ring
  constructor
  · change laplacian μ A.ρ p+2*targetPotential A p*A.ρ p=_
    rw [lapρ,lam]
    change μ⁻¹^2*orbD 0 (orbD 0 F.rho) p+orbD 1 (orbD 1 F.rho) p+
      2*(Λ*Real.exp (2*F.b p))*F.rho p=_
    rw [R00,R11]
    simp only [regularTrialRow,Matrix.cons_val_zero,angularScalarRow,dot_orbD]
    ring
  constructor
  · change targetDivergence μ A p+A.ρ p*(2*(∑i,(targetB μ A i p)^2)+targetPotential A p)=_
    rw [targetDivergence_expand μ A ρs ps,←targetTwistEnergy_eq_sum_B μ A p,N,lam,aP,dot_eq]
    change μ⁻¹^2*(orbD 0 F.rho p*orbD 0 F.logAxial p)+orbD 1 F.rho p*orbD 1 F.logAxial p+_+_=_
    rw [R0,R1,a0,a1]
    simp only [A,trialTarget,regularTrialRow,Matrix.cons_val_one,Matrix.cons_val_zero,angularScalarRow,dot_orbD]
    ring_nf at syID ⊢
    linear_combination F.rho p*syID
  constructor
  · change (laplacian μ A.q p+(∑i,(d μ i A.p p)^2))+((∑i,(targetB μ A i p)^2)+targetPotential A p)=_
    rw [qP,aP,lap_eq μ F.b_smooth.contDiffAt,←targetTwistEnergy_eq_sum_B μ A p,N,lam]
    have D:(∑i,(d μ i A.p p)^2)=targetGradientDot μ A.p A.p p:=by
      unfold targetGradientDot
      simp only [pow_two]
    rw [D,dP]
    simp [regularTrialRow,angularScalarRow,lap_orbD,dot_orbD]
    ring_nf at syID ⊢
    linarith
  · let e:ℝ:=(1/2:ℝ)*Real.exp (-2*A.p p)
    have eB:(∑i,d μ i A.p p*targetB μ A i p)=e*targetGradientDot μ A.p A.Y p:=by
      unfold e targetGradientDot
      simp only [Fin.sum_univ_two,targetB_eq]
      ring
    change (∑i,d μ i (fun q=>A.ρ q*targetB μ A i q) p)-
      2*A.ρ p*(∑i,d μ i A.p p*targetB μ A i p)=_
    rw [targetTwist_flux_expand μ A ρs ps Ys,eB,lapY,dot_eq,dot_eq]
    have E:Real.exp (-2*A.p p)=(Real.sin p.2)⁻¹^2*Real.exp (-2*F.a p):=by
      change Real.exp (-2*Real.log (F.axial p))=_
      rw [show -2*Real.log (F.axial p)= -((2:ℕ)*Real.log (F.axial p)) by norm_num,
        Real.exp_neg,Real.exp_nat_mul,Real.exp_log (F.axial_pos hp)]
      unfold axial sineExp sineCoord
      simp only [show (1:Fin 2) ≠ 0 by decide, ite_false]
      rw [show Real.exp (-2*F.a p)=(Real.exp (F.a p))⁻¹^2 by
        rw [show -2*F.a p= -((2:ℕ)*F.a p) by norm_num,Real.exp_neg,Real.exp_nat_mul,inv_pow]]
      field_simp [sy,Real.exp_ne_zero _]
    dsimp only [e]
    rw [E]
    -- The actual quartic twist derivative factors remove the apparent
    -- pole of the exponential and leave the regular W row.
    have Y0:=(F.twist_rates J p).1
    have Y1:=(F.twist_rates J p).2
    have Y00:=(F.trial_twist_second J hp).1
    have Y11:orbD 1 (orbD 1 (F.twist J)) p=
        3*cotY p*orbD 1 (F.twist J) p+
          (Real.sin p.2)^4*(orbD 1 (orbD 1 F.W) p+5*cotY p*orbD 1 F.W p-4*F.W p):=by
      linarith only [(F.trial_twist_second J hp).2]
    simp only [A,trialTarget,dot_orbD,lap_orbD]
    change _=_
    rw [R0,R1,a0,a1,Y00,Y11,Y0,Y1]
    unfold regularTrialRow angularScalarRow twistRegularPolar
    simp [dot_orbD]
    unfold cotX cotY
    have sx:Real.sin p.1≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
    field_simp [sy,sx]
    ring

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
