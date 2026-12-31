/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularCornerForcingMatrix
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # Actual smooth periodic corner corrections

A fixed small cosine-coordinate neighborhood of a corner contains
the cutoff's support. A second cutoff extends the reciprocal safely
through the zeros of the determinant away from that neighborhood.
The two exact forcing rows survive this extension. The returned
cutoff and both forcing components belong to the reflected smooth
class of the original orbit equations. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F:RegularTrialFields)

private theorem even_comp {f:OrbitPlane→ℝ}(hf:SignedPeriodic f 1 1)
    {g:ℝ→ℝ}(gs:ContDiff ℝ ∞ g):SignedPeriodic (fun p=>g (f p)) 1 1 where
  smooth:=gs.comp hf.smooth
  px:=fun p=>by dsimp only; rw [hf.px]
  py:=fun p=>by dsimp only; rw [hf.py]
  signX:=fun x y=>by rw [hf.signX,one_mul,one_mul]
  signY:=fun x y=>by rw [hf.signY,one_mul,one_mul]

private theorem even_reflected {f:OrbitPlane→ℝ}(h:SignedPeriodic f 1 1):IsReflectedEven2D f:=by
  intro x y
  have X:=h.px (-x,y)
  have Y:=h.py (x,-y)
  change f (-x+2*Real.pi,y+0)=f (-x,y) at X
  change f (x+0,-y+2*Real.pi)=f (x,-y) at Y
  rw [add_zero,show -x+2*Real.pi=2*Real.pi-x by ring] at X
  rw [add_zero,show -y+2*Real.pi=2*Real.pi-y by ring] at Y
  refine ⟨by simpa using h.signX x y,?_,by simpa using h.signY x y,?_⟩
  · rw [X,h.signX,one_mul]
  · rw [Y,h.signY,one_mul]

private theorem even_pos_all {f:OrbitPlane→ℝ}(h:SignedPeriodic f 1 1)
    (hp:∀p∈closedOrbitRect2,0<f p)(p:OrbitPlane):0<f p:=by
  have R:=even_reflected h
  obtain ⟨x,hx,ex⟩:=reflected_fold (f:=fun x=>f (x,p.2))
    (fun x=>(R x p.2).1) (fun x=>(R x p.2).2.1) p.1
  obtain ⟨y,hy,ey⟩:=reflected_fold (f:=fun y=>f (x,y))
    (fun y=>(R x y).2.2.1) (fun y=>(R x y).2.2.2) p.2
  have H:=hp (x,y) ⟨hx,hy⟩
  rw [ey,ex] at H
  exact H

def cornerCosDistance (i:Fin 4)(p:OrbitPlane):ℝ:=
  (Real.cos p.1-Real.cos (cornerPoint i).1)^2+
  (Real.cos p.2-Real.cos (cornerPoint i).2)^2

theorem cornerCosDistance_signed (i:Fin 4):SignedPeriodic (cornerCosDistance i) 1 1:=by
  have X:SignedPeriodic (fun p=>Real.cos p.1) 1 1:=cosY_signed.swap
  have Y:=cosY_signed
  change SignedPeriodic (fun p=>(Real.cos p.1-Real.cos (cornerPoint i).1)^2+
    (Real.cos p.2-Real.cos (cornerPoint i).2)^2) 1 1
  simpa only [one_pow] using ((X.sub (SignedPeriodic.const (Real.cos (cornerPoint i).1))).pow 2).add
    ((Y.sub (SignedPeriodic.const (Real.cos (cornerPoint i).2))).pow 2)

theorem cornerCosDistance_zero_iff (i:Fin 4){p:OrbitPlane}(hp:p∈closedOrbitRect2):
    cornerCosDistance i p=0↔p=cornerPoint i:=by
  constructor
  · intro H
    unfold cornerCosDistance at H
    have X:Real.cos p.1=Real.cos (cornerPoint i).1:=by nlinarith
    have Y:Real.cos p.2=Real.cos (cornerPoint i).2:=by nlinarith
    exact Prod.ext (Real.strictAntiOn_cos.injOn hp.1 (cornerPoint_mem i).1 X)
      (Real.strictAntiOn_cos.injOn hp.2 (cornerPoint_mem i).2 Y)
  · intro H; simp [H,cornerCosDistance]

private theorem cornerCosDistance_other (i j:Fin 4)(h:i≠j):
    4≤cornerCosDistance i (cornerPoint j):=by
  fin_cases i <;> fin_cases j <;> simp_all [cornerCosDistance,cornerPoint] <;> norm_num

/-- A single small cutoff size works near a true nonsingular corner
of the entire fixed compact rectangle. -/
theorem exists_cornerSize {μ:ℝ}(hμ:μ≠0)(i:Fin 4):
    ∃ ε:ℝ,0<ε∧ε≤1∧∀p∈closedOrbitRect2,
      cornerCosDistance i p<2*ε→F.correctionDet μ p≠0:=by
  let K:=closedOrbitRect2∩{p:OrbitPlane|F.correctionDet μ p=0}
  have C:IsCompact K:=(isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (F.correctionDet_signed μ).smooth.continuous continuous_const)
  by_cases hk:K.Nonempty
  · obtain ⟨q,hq,hmin⟩:=C.exists_isMinOn hk (cornerCosDistance_signed i).smooth.continuous.continuousOn
    have D:0<cornerCosDistance i q:=by
      by_contra! H
      have eq:cornerCosDistance i q=0:=le_antisymm H (by unfold cornerCosDistance;positivity)
      have eqQ: q=cornerPoint i:=(cornerCosDistance_zero_iff i hq.1).1 eq
      exact F.correctionDet_corner_ne hμ i (eqQ ▸ hq.2)
    refine ⟨min 1 (cornerCosDistance i q/3),by positivity,min_le_left _ _,fun p hp hdist hdet=>?_⟩
    have M:cornerCosDistance i q≤cornerCosDistance i p:=hmin (show p∈K from ⟨hp,hdet⟩)
    have hε:=min_le_right (1:ℝ) (cornerCosDistance i q/3)
    linarith
  · refine ⟨1,zero_lt_one,le_rfl,fun p hp _ hdet=>hk ⟨p,hp,hdet⟩⟩

def cornerCutoffArgument (i:Fin 4)(ε:ℝ)(p:OrbitPlane):ℝ:=2-3*cornerCosDistance i p/ε
def cornerCutoff (i:Fin 4)(ε:ℝ)(p:OrbitPlane):ℝ:=
  Real.smoothTransition (cornerCutoffArgument i ε p)
def cornerGuard (i:Fin 4)(ε:ℝ)(p:OrbitPlane):ℝ:=
  Real.smoothTransition (2-cornerCosDistance i p/ε)

theorem cornerCutoffArgument_signed (i:Fin 4)(ε:ℝ)(hε:ε≠0):
    SignedPeriodic (cornerCutoffArgument i ε) 1 1:=by
  have H:=((SignedPeriodic.const 3).mul (cornerCosDistance_signed i)).div
    (SignedPeriodic.const ε) (fun _=>hε)
  have H':SignedPeriodic (fun p=>3*cornerCosDistance i p/ε) 1 1:=by simpa using H
  change SignedPeriodic (fun p=>2-3*cornerCosDistance i p/ε) 1 1
  exact (SignedPeriodic.const 2).sub H'

theorem cornerCutoff_signed (i:Fin 4)(ε:ℝ)(hε:ε≠0):
    SignedPeriodic (cornerCutoff i ε) 1 1:=
  even_comp (cornerCutoffArgument_signed i ε hε) Real.smoothTransition.contDiff

theorem cornerGuard_signed (i:Fin 4)(ε:ℝ)(hε:ε≠0):
    SignedPeriodic (cornerGuard i ε) 1 1:=by
  have H:SignedPeriodic (fun p=>cornerCosDistance i p/ε) 1 1:=by
    simpa using (cornerCosDistance_signed i).div (SignedPeriodic.const ε) (fun _=>hε)
  exact even_comp ((SignedPeriodic.const 2).sub H) Real.smoothTransition.contDiff

theorem cornerCutoff_values (i j:Fin 4){ε:ℝ}(hε:0<ε)(hε1:ε≤1):
    cornerCutoff i ε (cornerPoint j)=(if i=j then 1 else 0):=by
  by_cases h:i=j
  · subst j
    simp [cornerCutoff,cornerCutoffArgument,cornerCosDistance,Real.smoothTransition.one_of_one_le]
  · rw [ite_eq_right h]
    unfold cornerCutoff cornerCutoffArgument
    apply Real.smoothTransition.zero_of_nonpos
    have Hd:=cornerCosDistance_other i j h
    apply sub_nonpos.mpr
    apply (le_div_iff₀ hε).2
    linarith

def correctedDenominator (μ:ℝ)(i:Fin 4)(ε:ℝ)(p:OrbitPlane):ℝ:=
  (F.correctionDet μ p)^2+(1-cornerGuard i ε p)^2

theorem correctedDenominator_signed (μ:ℝ)(i:Fin 4)(ε:ℝ)(hε:ε≠0):
    SignedPeriodic (F.correctedDenominator μ i ε) 1 1:=by
  change SignedPeriodic (fun p=>(F.correctionDet μ p)^2+(1-cornerGuard i ε p)^2) 1 1
  simpa only [one_pow] using ((F.correctionDet_signed μ).pow 2).add
    (((SignedPeriodic.const 1).sub (cornerGuard_signed i ε hε)).pow 2)

theorem correctedDenominator_pos {μ:ℝ}{i:Fin 4}{ε:ℝ}(hε:0<ε)
    (hd:∀p∈closedOrbitRect2,cornerCosDistance i p<2*ε→F.correctionDet μ p≠0)
    (p:OrbitPlane):0<F.correctedDenominator μ i ε p:=by
  apply even_pos_all (F.correctedDenominator_signed μ i ε hε.ne') _ p
  intro q hq
  by_cases h:cornerCosDistance i q<2*ε
  · unfold correctedDenominator
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hd q hq h)) (sq_nonneg _)
  · have g0:cornerGuard i ε q=0:=by
      unfold cornerGuard
      apply Real.smoothTransition.zero_of_nonpos
      apply sub_nonpos.mpr
      exact (le_div_iff₀ hε).2 (le_of_not_gt h)
    simp [correctedDenominator,g0]
    positivity

def actualCorrectionRHSx (i:Fin 4)(ε:ℝ)(p:OrbitPlane):ℝ:=
  -(deriv Real.smoothTransition (cornerCutoffArgument i ε p))*
    (6/ε*(Real.cos p.2-Real.cos (cornerPoint i).2))/(2*Real.exp (F.r p))
def actualCorrectionRHSy (μ:ℝ)(i:Fin 4)(ε:ℝ)(p:OrbitPlane):ℝ:=
  μ⁻¹*deriv Real.smoothTransition (cornerCutoffArgument i ε p)*
    (6/ε*(Real.cos p.1-Real.cos (cornerPoint i).1))/(2*Real.exp (F.r p))

def cornerCorrectionG (μ:ℝ)(i:Fin 4)(ε:ℝ)(p:OrbitPlane):ℝ:=
  (F.actualCorrectionRHSx i ε p*F.correction11 p-
    F.correction01 μ p*F.actualCorrectionRHSy μ i ε p)*
      F.correctionDet μ p/F.correctedDenominator μ i ε p
def cornerCorrectionE (μ:ℝ)(i:Fin 4)(ε:ℝ)(p:OrbitPlane):ℝ:=
  (F.correction00 μ p*F.actualCorrectionRHSy μ i ε p-
    F.actualCorrectionRHSx i ε p*F.correction10 p)*
      F.correctionDet μ p/F.correctedDenominator μ i ε p

private theorem transition_deriv_zero {z:ℝ}(hz:z<0):deriv Real.smoothTransition z=0:=by
  have H:Real.smoothTransition=ᶠ[𝓝 z] fun _=>0:=
    Filter.eventually_of_mem (Iio_mem_nhds hz) (fun w hw=>Real.smoothTransition.zero_of_nonpos hw.le)
  rw [H.deriv_eq]
  simp

theorem cornerCorrection_rows {μ:ℝ}{i:Fin 4}{ε:ℝ}(hε:0<ε)
    (hd:∀p∈closedOrbitRect2,cornerCosDistance i p<2*ε→F.correctionDet μ p≠0)
    (p:OrbitPlane):
    F.correction00 μ p*F.cornerCorrectionG μ i ε p+
      F.correction01 μ p*F.cornerCorrectionE μ i ε p=F.actualCorrectionRHSx i ε p ∧
    F.correction10 p*F.cornerCorrectionG μ i ε p+
      F.correction11 p*F.cornerCorrectionE μ i ε p=F.actualCorrectionRHSy μ i ε p:=by
  by_cases h:cornerCosDistance i p≤ε
  · have H:cornerGuard i ε p=1:=by
      unfold cornerGuard
      apply Real.smoothTransition.one_of_one_le
      have H:cornerCosDistance i p/ε≤1:=(div_le_iff₀ hε).2 (by simpa using h)
      linarith
    have nz: F.correctionDet μ p≠0:=by
      have P:=F.correctedDenominator_pos hε hd p
      simp [correctedDenominator,H] at P
      exact (sq_pos_iff.mp P)
    unfold cornerCorrectionG cornerCorrectionE
    simp only [correctedDenominator,H,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero]
    constructor <;> field_simp [nz] <;> unfold correctionDet <;> ring
  · have harg:cornerCutoffArgument i ε p<0:=by
      unfold cornerCutoffArgument
      have D:1<cornerCosDistance i p/ε:=(lt_div_iff₀ hε).2 (by simpa using lt_of_not_ge h)
      rw [mul_div_assoc]
      linarith
    have Z:=transition_deriv_zero harg
    have X:F.actualCorrectionRHSx i ε p=0:=by simp [actualCorrectionRHSx,Z]
    have Y:F.actualCorrectionRHSy μ i ε p=0:=by simp [actualCorrectionRHSy,Z]
    simp [cornerCorrectionG,cornerCorrectionE,X,Y]

private theorem correctionRHSSigned {i:Fin 4}{ε:ℝ}(hε:ε≠0)(μ:ℝ):
    SignedPeriodic (F.actualCorrectionRHSx i ε) 1 1 ∧
      SignedPeriodic (F.actualCorrectionRHSy μ i ε) 1 1:=by
  have sd:=even_comp (cornerCutoffArgument_signed i ε hε)
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  have cosX:SignedPeriodic (fun p=>Real.cos p.1) 1 1:=cosY_signed.swap
  have X:=cosX.sub (SignedPeriodic.const (Real.cos (cornerPoint i).1))
  have Y:=cosY_signed.sub (SignedPeriodic.const (Real.cos (cornerPoint i).2))
  have N:SignedPeriodic (fun p=>Real.exp (F.r p)) 1 1:=
    even_comp (SignedPeriodic.of_reflected F.r_smooth F.r_reflected) Real.contDiff_exp
  have D:SignedPeriodic (fun p=>2*Real.exp (F.r p)) 1 1:=by
    simpa only [one_mul] using (SignedPeriodic.const 2).mul N
  have Dn(p:OrbitPlane):2*Real.exp (F.r p)≠0:=by positivity
  have SD:SignedPeriodic (fun p=> -(deriv Real.smoothTransition (cornerCutoffArgument i ε p))) 1 1:=
    even_comp sd contDiff_id.neg
  constructor
  · change SignedPeriodic (fun p=>-(deriv Real.smoothTransition (cornerCutoffArgument i ε p))*
        (6/ε*(Real.cos p.2-Real.cos (cornerPoint i).2))/(2*Real.exp (F.r p))) 1 1
    simpa only [one_mul,div_one] using (SD.mul ((SignedPeriodic.const (6/ε)).mul Y)).div D Dn
  · change SignedPeriodic (fun p=>μ⁻¹*deriv Real.smoothTransition (cornerCutoffArgument i ε p)*
        (6/ε*(Real.cos p.1-Real.cos (cornerPoint i).1))/(2*Real.exp (F.r p))) 1 1
    simpa only [one_mul,div_one] using (((SignedPeriodic.const μ⁻¹).mul sd).mul
      ((SignedPeriodic.const (6/ε)).mul X)).div D Dn

theorem cornerCorrection_signed {μ:ℝ}{i:Fin 4}{ε:ℝ}(hε:0<ε)
    (hd:∀p∈closedOrbitRect2,cornerCosDistance i p<2*ε→F.correctionDet μ p≠0):
    SignedPeriodic (F.cornerCorrectionG μ i ε) 1 1 ∧
    SignedPeriodic (F.cornerCorrectionE μ i ε) 1 1:=by
  obtain ⟨X,Y⟩:=F.correctionRHSSigned (i:=i) hε.ne' μ
  obtain ⟨A,B,C,D⟩:=F.correctionCoefficients_signed μ
  have det:=F.correctionDet_signed μ
  have den:=F.correctedDenominator_signed μ i ε hε.ne'
  have dn(p:OrbitPlane):F.correctedDenominator μ i ε p≠0:=
    (F.correctedDenominator_pos hε hd p).ne'
  constructor
  · change SignedPeriodic (fun p=>(F.actualCorrectionRHSx i ε p*F.correction11 p-
       F.correction01 μ p*F.actualCorrectionRHSy μ i ε p)*F.correctionDet μ p/
       F.correctedDenominator μ i ε p) 1 1
    simpa only [one_mul,div_one] using ((((X.mul D).sub (B.mul Y)).mul det).div den dn)
  · change SignedPeriodic (fun p=>(F.correction00 μ p*F.actualCorrectionRHSy μ i ε p-
       F.actualCorrectionRHSx i ε p*F.correction10 p)*F.correctionDet μ p/
       F.correctedDenominator μ i ε p) 1 1
    simpa only [one_mul,div_one] using ((((A.mul Y).sub (X.mul C)).mul det).div den dn)

private theorem cornerDistance_rates (i:Fin 4)(p:OrbitPlane):
    orbD 0 (cornerCosDistance i) p= -2*(Real.cos p.1-Real.cos (cornerPoint i).1)*Real.sin p.1 ∧
    orbD 1 (cornerCosDistance i) p= -2*(Real.cos p.2-Real.cos (cornerPoint i).2)*Real.sin p.2:=by
  let f:=fun q:OrbitPlane=>Real.cos q.1-Real.cos (cornerPoint i).1
  let g:=fun q:OrbitPlane=>Real.cos q.2-Real.cos (cornerPoint i).2
  have cosX:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.cos q.1):=cosineCoord_smooth 0
  have cosY:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.cos q.2):=cosineCoord_smooth 1
  have fs:ContDiff ℝ ∞ f:=cosX.sub contDiff_const
  have gs:ContDiff ℝ ∞ g:=cosY.sub contDiff_const
  have a (j:OrbitSlot):orbD j f p=orbD j (fun q:OrbitPlane=>Real.cos q.1) p:=by
    unfold f
    rw [orbD_sub cosX contDiff_const]
    simp [orbD]
  have b (j:OrbitSlot):orbD j g p=orbD j (fun q:OrbitPlane=>Real.cos q.2) p:=by
    unfold g
    rw [orbD_sub cosY contDiff_const]
    simp [orbD]
  change orbD 0 (fun q=>f q^2+g q^2) p=_ ∧ orbD 1 (fun q=>f q^2+g q^2) p=_
  rw [orbD_add (fs.pow 2) (gs.pow 2),orbD_add (fs.pow 2) (gs.pow 2),
    orbD_pow fs 2,orbD_pow gs 2,orbD_pow fs 2,orbD_pow gs 2,a,a,b,b]
  rw [show orbD 0 (fun q:OrbitPlane=>Real.cos q.1) p= -Real.sin p.1 from cosineCoord_first 0 0 p,
    show orbD 1 (fun q:OrbitPlane=>Real.cos q.1) p=0 from cosineCoord_first 0 1 p,
    show orbD 0 (fun q:OrbitPlane=>Real.cos q.2) p=0 from cosineCoord_first 1 0 p,
    show orbD 1 (fun q:OrbitPlane=>Real.cos q.2) p= -Real.sin p.2 from cosineCoord_first 1 1 p]
  dsimp [f,g]
  constructor <;> ring

private theorem argument_rate (i:Fin 4)(ε:ℝ)(_hε:ε≠0)(p:OrbitPlane)(j:OrbitSlot):
    orbD j (cornerCutoffArgument i ε) p= -3/ε*orbD j (cornerCosDistance i) p:=by
  have H:=(((cornerCosDistance_signed i).smooth.differentiable (by simp) p).hasFDerivAt.const_mul (-3/ε)).const_add 2
  have D:HasFDerivAt (cornerCutoffArgument i ε) ((-3/ε:ℝ) • fderiv ℝ (cornerCosDistance i) p) p:=by
    convert H using 1
    funext q
    unfold cornerCutoffArgument
    ring
  unfold orbD
  rw [D.fderiv]
  simp [div_eq_mul_inv]

theorem actualCorrectionRHS_rates {i:Fin 4}{ε:ℝ}(hε:0<ε)(μ:ℝ)(p:OrbitPlane):
    Real.sin p.2*Real.exp (F.r p)*F.actualCorrectionRHSx i ε p=
      -(orbD 1 (cornerCutoff i ε) p)/2 ∧
    Real.sin p.1*Real.exp (F.r p)*F.actualCorrectionRHSy μ i ε p=
      μ⁻¹*orbD 0 (cornerCutoff i ε) p/2:=by
  have ds:ContDiff ℝ ∞ (cornerCutoffArgument i ε):=(cornerCutoffArgument_signed i ε hε.ne').smooth
  have C := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp)
    (cornerCutoffArgument i ε p)).hasDerivAt.comp_hasFDerivAt p
      ((ds.differentiable (by simp) p).hasFDerivAt)
  change HasFDerivAt (cornerCutoff i ε) _ p at C
  have rate (j:OrbitSlot):orbD j (cornerCutoff i ε) p=
      deriv Real.smoothTransition (cornerCutoffArgument i ε p)*
      orbD j (cornerCutoffArgument i ε) p:=by
    unfold orbD
    rw [C.fderiv]
    simp
  rw [rate 0,rate 1,argument_rate i ε hε.ne',argument_rate i ε hε.ne',
    (cornerDistance_rates i p).1,(cornerDistance_rates i p).2]
  unfold actualCorrectionRHSx actualCorrectionRHSy
  constructor <;> field_simp [hε.ne',Real.exp_ne_zero _] <;> ring

theorem actualCornerForcing_eq {μ:ℝ}{i:Fin 4}{ε:ℝ}(hε:0<ε)
    (hd:∀p∈closedOrbitRect2,cornerCosDistance i p<2*ε→F.correctionDet μ p≠0)
    {p:OrbitPlane}(hp:p∈Exterior):
    F.constraintForcing μ (F.cornerCorrectionE μ i ε) (F.cornerCorrectionG μ i ε) p=
      dbarConformal μ (fun q=>Complex.I*(cornerCutoff i ε q:ℂ)) p:=by
  have fs:ContDiff ℝ ∞ (cornerCutoff i ε):=(cornerCutoff_signed i ε hε.ne').smooth
  rw [dbarConformal_const_mul μ Complex.I (ComplexDiffAt.ofReal (fs.differentiable (by simp) p)),
    dbarConformal_ofReal]
  have ⟨A,B⟩:=F.constraintForcing_rows μ (F.cornerCorrectionE μ i ε)
    (F.cornerCorrectionG μ i ε) hp
  rw [(F.cornerCorrection_rows hε hd p).1,(F.actualCorrectionRHS_rates hε μ p).1] at A
  rw [(F.cornerCorrection_rows hε hd p).2,(F.actualCorrectionRHS_rates hε μ p).2] at B
  apply Complex.ext
  · rw [A]
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    change -(orbD 1 (cornerCutoff i ε) p)/2=-(2⁻¹*orbD 1 (cornerCutoff i ε) p)
    ring
  · rw [B]
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    change μ⁻¹*orbD 0 (cornerCutoff i ε) p/2=2⁻¹*(μ⁻¹*orbD 0 (cornerCutoff i ε) p)
    ring

/-- The compactly selected cutoff and both actual correction fields
satisfy the precise reflected smooth condition of the original
nonlinear system, the four corner values, and the off-shell forcing
equation on the true open rectangle. -/
theorem exists_actualCornerForcing {μ:ℝ}(hμ:μ≠0)(i:Fin 4):
    ∃ f E G:OrbitPlane→ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ G ∧
      IsReflectedEven2D f ∧ IsReflectedEven2D E ∧ IsReflectedEven2D G ∧
      (∀j:Fin 4,f (cornerPoint j)=(if i=j then 1 else 0)) ∧
      ∀p∈Exterior,F.constraintForcing μ E G p=dbarConformal μ (fun q=>Complex.I*(f q:ℂ)) p:=by
  obtain ⟨ε,hε,hε1,hd⟩:=F.exists_cornerSize hμ i
  obtain ⟨G,E⟩:=F.cornerCorrection_signed hε hd
  have f:=cornerCutoff_signed i ε hε.ne'
  exact ⟨cornerCutoff i ε,F.cornerCorrectionE μ i ε,F.cornerCorrectionG μ i ε,
    f.smooth,E.smooth,G.smooth,even_reflected f,even_reflected E,even_reflected G,
    fun j=>cornerCutoff_values i j hε hε1,fun p hp=>F.actualCornerForcing_eq hε hd hp⟩

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
