/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderCornerCorrection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraintNoether
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import Mathlib.Tactic

/-! # Literal finite-regularity corner forcing

Restoring the sine and positive density factors of the two actual
corner matrix rows gives precisely the complex constraint forcing.
Only genuine first derivatives of the finite Hölder fields are used.
The fixed corner cutoff itself is smooth; no smoothness of the trial
fields beyond their finite Hölder order is presumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped ContDiff Topology NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem finiteSineExp_rate {f:OrbitPlane→ℝ} {p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(i j:OrbitSlot):
    orbD j (sineExp i f) p=
      (if j=i then cosineCoord i p else 0)*Real.exp (f p)+
      sineCoord i p*(Real.exp (f p)*orbD j f p):=by
  have de:orbD j (fun q=>Real.exp (f q)) p=Real.exp (f p)*orbD j f p:=by
    change fderiv ℝ (fun q=>Real.exp (f q)) p (planarBasis j)=_
    rw [hf.hasFDerivAt.exp.fderiv]
    rfl
  change orbD j (fun q=>sineCoord i q*Real.exp (f q)) p=_
  rw [orbD_mul_at ((sineCoord_smooth i).differentiable (by simp) p) hf.exp,
    sineCoord_first,de]

namespace FiniteRegularTrialFields

variable {m:ℕ}{α:ℝ≥0}(F:FiniteRegularTrialFields m α)

private theorem cornerRho_rates (hm:3≤m)(p:OrbitPlane):
    orbD 0 F.rho p=Real.sin p.2*Real.exp (F.r p)*
      (Real.cos p.1+Real.sin p.1*orbD 0 F.r p)∧
    orbD 1 F.rho p=Real.sin p.1*Real.exp (F.r p)*
      (Real.cos p.2+Real.sin p.2*orbD 1 F.r p):=by
  have hr: DifferentiableAt ℝ (F.r:OrbitPlane→ℝ) p :=
    (field_contDiff_four hm F.r).differentiable (by norm_num) p
  have hH:DifferentiableAt ℝ F.H p:=(F.H_contDiff hm).differentiable (by norm_num) p
  have si:DifferentiableAt ℝ (sineCoord 1) p:=(sineCoord_smooth 1).differentiable (by simp) p
  have H:F.H=sineExp 0 F.r:=rfl
  change orbD 0 (fun q=>sineCoord 1 q*F.H q) p=_∧
    orbD 1 (fun q=>sineCoord 1 q*F.H q) p=_
  rw [orbD_mul_at si hH,orbD_mul_at si hH,sineCoord_first,sineCoord_first,
    H,finiteSineExp_rate hr,finiteSineExp_rate hr]
  simp [sineExp,sineCoord,cosineCoord]
  constructor <;> ring

private theorem cornerLogAxial_rates (hm:3≤m){p:OrbitPlane}(hp:p∈Exterior):
    orbD 0 F.logAxial p=orbD 0 F.a p∧
    orbD 1 F.logAxial p=Real.cos p.2/Real.sin p.2+orbD 1 F.a p:=by
  have ha:DifferentiableAt ℝ (F.a:OrbitPlane→ℝ) p:=
    (field_contDiff_four hm F.a).differentiable (by norm_num) p
  have hA:DifferentiableAt ℝ F.axial p:=(F.axial_contDiff hm).differentiable (by norm_num) p
  have hs:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have nz:F.axial p≠0:=(F.axial_pos hp).ne'
  change orbD 0 (fun q=>Real.log (F.axial q)) p=_∧
    orbD 1 (fun q=>Real.log (F.axial q)) p=_
  rw [orbD_log_at hA nz,orbD_log_at hA nz]
  change orbD 0 (sineExp 1 F.a) p / sineExp 1 F.a p=_∧
    orbD 1 (sineExp 1 F.a) p / sineExp 1 F.a p=_
  rw [finiteSineExp_rate ha,finiteSineExp_rate ha]
  simp [sineExp,sineCoord,cosineCoord]
  constructor <;> field_simp [hs,Real.exp_ne_zero _]

/-- The native finite-regularity complex forcing, written using the
same two real rows as its smooth counterpart. -/
theorem cornerConstraintForcing_rows (hm:3≤m)(μ:ℝ)(E G:OrbitPlane→ℝ)
    {p:OrbitPlane}(hp:p∈Exterior):
    (F.constraintForcing μ E G p).re=
      Real.sin p.2*Real.exp (F.r p)*
        ((-μ⁻¹/4)*(Real.cos p.1+Real.sin p.1*orbD 0 F.r p)*G p+
          (μ⁻¹/2)*(Real.sin p.1*orbD 0 F.a p)*E p)∧
    (F.constraintForcing μ E G p).im=
      Real.sin p.1*Real.exp (F.r p)*
        ((1/4:ℝ)*(Real.cos p.2+Real.sin p.2*orbD 1 F.r p)*G p+
          (-1/2:ℝ)*(Real.cos p.2+Real.sin p.2*orbD 1 F.a p)*E p):=by
  have dz (f:OrbitPlane→ℝ):
      dzConformal μ (fun q=>(f q:ℂ)) p=
        (1/2:ℂ)*((μ⁻¹*orbD 0 f p:ℝ)-Complex.I*(orbD 1 f p:ℝ)):=by
    rw [dzConformal_ofReal];push_cast;rfl
  have hs:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  obtain ⟨al,ar⟩:=F.cornerLogAxial_rates hm hp
  obtain ⟨rl,rr⟩:=F.cornerRho_rates hm p
  unfold constraintForcing
  rw [dz,dz,al,ar,rl,rr]
  have half:(1/2:ℂ)=((1/2:ℝ):ℂ):=by norm_num
  rw [half]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,rho,H]
  constructor <;> norm_num <;> field_simp [hs] <;> ring

end FiniteRegularTrialFields

namespace HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "Z" => (Fin 4→EvenPeriodic2 (m+2) α)×ℝ
variable {F₀:RegularTrialFields}{μ₀:ℝ}{i:Fin 4}(D:HolderCornerFixedData F₀ μ₀ i)

private theorem holderCornerRHS_rates (ha:α≤1)(z:Z)(p:OrbitPlane):
    Real.sin p.2*Real.exp (z.1 0 p)*holderCornerRHSx (m:=m) D ha z p=
      -(orbD 1 (cornerCutoff i D.ε) p)/2∧
    Real.sin p.1*Real.exp (z.1 0 p)*holderCornerRHSy (m:=m) D ha z p=
      z.2*orbD 0 (cornerCutoff i D.ε) p/2:=by
  obtain ⟨hX,hY⟩:=F₀.actualCorrectionRHS_rates (i:=i) D.ε_pos 1 p
  constructor
  · rw [holderCornerRHSx_apply,D.rhsXCore_apply,Real.exp_neg,←hX]
    field_simp [Real.exp_ne_zero _]
  · rw [holderCornerRHSy_apply,D.rhsYCore_apply,Real.exp_neg]
    calc
      _=z.2*(Real.sin p.1*Real.exp (F₀.r p)*F₀.actualCorrectionRHSy 1 i D.ε p):=by
        field_simp [Real.exp_ne_zero _]
      _=_:=by rw [hY]; norm_num; ring

/-- Each actual variable corner correction is precisely the complex
dbar forcing of the corresponding fixed cutoff, for the true finite
trial fields. This identity only needs the unit domain; the intended
positive inverse modulus is in particular allowed. -/
theorem holderCornerCorrection_forcing (hm:3≤m)(ha:α≤1){z:Z}
    (hz:z∈holderCornerDomain (m:=m) D ha){p:OrbitPlane}(hp:p∈Exterior):
    (⟨z.1 0,z.1 1,z.1 2,z.1 3⟩:FiniteRegularTrialFields m α).constraintForcing z.2⁻¹
      (fun q=>holderCornerCorrectionE (m:=m) D ha z q)
      (fun q=>holderCornerCorrectionG (m:=m) D ha z q) p=
    dbarConformal z.2⁻¹ (fun q=>Complex.I*(cornerCutoff i D.ε q:ℂ)) p:=by
  let F:FiniteRegularTrialFields m α:=⟨z.1 0,z.1 1,z.1 2,z.1 3⟩
  let E:OrbitPlane→ℝ:=fun q=>holderCornerCorrectionE (m:=m) D ha z q
  let G:OrbitPlane→ℝ:=fun q=>holderCornerCorrectionG (m:=m) D ha z q
  change F.constraintForcing z.2⁻¹ E G p=_
  obtain ⟨a,b,c,d⟩:=holderCornerMatrix_apply (m:=m) ha z p
  obtain ⟨rowX,rowY⟩:=holderCornerCorrection_rows (m:=m) D ha hz p
  obtain ⟨rateX,rateY⟩:=holderCornerRHS_rates (m:=m) D ha z p
  obtain ⟨A,B⟩:=F.cornerConstraintForcing_rows hm z.2⁻¹ E G hp
  rw [inv_inv] at A
  have a':holderCornerMatrix (m:=m) ha z 0 0 p=
      (-z.2/4)*(Real.cos p.1+Real.sin p.1*orbD 0 F.r p):=a
  have b':holderCornerMatrix (m:=m) ha z 0 1 p=
      (z.2/2)*(Real.sin p.1*orbD 0 F.a p):=b
  have c':holderCornerMatrix (m:=m) ha z 1 0 p=
      (1/4:ℝ)*(Real.cos p.2+Real.sin p.2*orbD 1 F.r p):=c
  have d':holderCornerMatrix (m:=m) ha z 1 1 p=
      (-1/2:ℝ)*(Real.cos p.2+Real.sin p.2*orbD 1 F.a p):=d
  rw [←a',←b'] at A
  rw [←c',←d'] at B
  -- The row identities restore their original sine/density factors.
  have hx:(F.constraintForcing z.2⁻¹ E G p).re=-(orbD 1 (cornerCutoff i D.ε) p)/2:=by
    rw [A]
    change Real.sin p.2*Real.exp (z.1 0 p)*(holderCornerMatrix (m:=m) ha z 0 0 p*
      holderCornerCorrectionG (m:=m) D ha z p+holderCornerMatrix (m:=m) ha z 0 1 p*
      holderCornerCorrectionE (m:=m) D ha z p)=_
    rw [rowX,rateX]
  have hy:(F.constraintForcing z.2⁻¹ E G p).im=z.2*orbD 0 (cornerCutoff i D.ε) p/2:=by
    rw [B]
    change Real.sin p.1*Real.exp (z.1 0 p)*(holderCornerMatrix (m:=m) ha z 1 0 p*
      holderCornerCorrectionG (m:=m) D ha z p+holderCornerMatrix (m:=m) ha z 1 1 p*
      holderCornerCorrectionE (m:=m) D ha z p)=_
    rw [rowY,rateY]
  have fs:ContDiff ℝ ∞ (cornerCutoff i D.ε):=(cornerCutoff_signed i D.ε D.ε_pos.ne').smooth
  rw [dbarConformal_const_mul z.2⁻¹ Complex.I (ComplexDiffAt.ofReal (fs.differentiable (by simp) p)),
    dbarConformal_ofReal,←Complex.ofReal_inv,inv_inv]
  apply Complex.ext
  · rw [hx]
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    change -(orbD 1 (cornerCutoff i D.ε) p)/2=-(2⁻¹*orbD 1 (cornerCutoff i D.ε) p)
    ring
  · rw [hy]
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    change z.2*orbD 0 (cornerCutoff i D.ε) p/2=2⁻¹*(z.2*orbD 0 (cornerCutoff i D.ε) p)
    ring

end HolderCoefficients
end TruthMines.Results.KerrDeSitterUniqueness
