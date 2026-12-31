/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPDifferential
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPBeltVacuum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Actual angular belt map for every positive spin pair

The radial coordinate is rescaled by the positive horizon calibration
and the two angle coordinates by the two constant components of the
horizon generator. This leaves exactly the rational belt metric whose
Ricci tensor was computed in the preceding file.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology Real
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def mpAngle1 (a b : ℝ) : ℝ := Real.sqrt (a*b)/(2*a)
def mpAngle2 (a b : ℝ) : ℝ := Real.sqrt (a*b)/(2*b)

def mpGammaZ (a b z : ℝ) : ℝ := (a+b)*(a*(1-z)+b*z)/4

def mpPolar (a b : ℝ) (w : E) : E :=
  ![0,Real.sqrt (w 2)*Real.cos (mpAngle1 a b*w 3),
    Real.sqrt (w 2)*Real.sin (mpAngle1 a b*w 3),
    Real.sqrt (1-w 2)*Real.cos (mpAngle2 a b*w 4),
    Real.sqrt (1-w 2)*Real.sin (mpAngle2 a b*w 4)]

def mpChart (a b : ℝ) (w : E) : E :=
  embed4 (w 0) (fun k => (1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w k.succ)

def mpChartDom (a b : ℝ) : Set E :=
  mpBelt ∩ {w | 0<1+mpGammaZ a b (w 2)*w 1}

lemma mpChartDom_open (a b : ℝ) : IsOpen (mpChartDom a b) :=
  mpBelt_open.inter (isOpen_lt continuous_const (by unfold mpGammaZ; fun_prop))

lemma mpGammaZ_pos {a b z : ℝ} (ha : 0<a) (hb : 0<b) (hz₁ : 0≤z) (hz₂ : z≤1) :
    0<mpGammaZ a b z := by
  unfold mpGammaZ
  have hu : 0<a*(1-z)+b*z := by
    by_cases hz : z=0
    · simpa [hz] using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sub_nonneg.mpr hz₂))
        (mul_pos hb (lt_of_le_of_ne hz₁ (Ne.symm hz)))
  positivity

lemma mpAngle1_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<mpAngle1 a b := by
  unfold mpAngle1
  positivity

lemma mpAngle2_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<mpAngle2 a b := by
  unfold mpAngle2
  positivity

lemma mpAngle_square {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    mpAngle1 a b^2=b/(4*a) ∧ mpAngle1 a b*mpAngle2 a b=1/4 ∧ mpAngle2 a b^2=a/(4*b) := by
  unfold mpAngle1 mpAngle2
  have h := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  field_simp [ha.ne',hb.ne']
  constructor
  · nlinarith
  · constructor <;> nlinarith

lemma mpPolar_norm {a b : ℝ} {w : E} (hw : w∈mpBelt) :
    mpPolar a b w 1^2+mpPolar a b w 2^2=w 2 ∧
    mpPolar a b w 3^2+mpPolar a b w 4^2=1-w 2 := by
  constructor
  · simp only [mpPolar,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,mul_pow,
      Real.sq_sqrt hw.1.le]
    linear_combination w 2*Real.cos_sq_add_sin_sq (mpAngle1 a b*w 3)
  · simp only [mpPolar,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr hw.2.le)]
    linear_combination (1-w 2)*Real.cos_sq_add_sin_sq (mpAngle2 a b*w 4)

lemma mpChart_rho {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) :
    rho4 (mpChart a b w)=1+mpGammaZ a b (w 2)*w 1 := by
  have hn := mpPolar_norm (a:=a) (b:=b) hw.1
  have hp : (0:ℝ)<1+mpGammaZ a b (w 2)*w 1 := hw.2
  unfold rho4
  change Real.sqrt (((1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w 1)^2+
    ((1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w 2)^2+
    ((1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w 3)^2+
    ((1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w 4)^2)=_
  rw [show ((1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w 1)^2+
      ((1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w 2)^2+
      ((1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w 3)^2+
      ((1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w 4)^2 =
        (1+mpGammaZ a b (w 2)*w 1)^2 by
      linear_combination (1+mpGammaZ a b (w 2)*w 1)^2*(hn.1+hn.2)]
  exact Real.sqrt_sq hp.le

lemma mpChart_mapsTo (a b : ℝ) : MapsTo (mpChart a b) (mpChartDom a b) mpPositiveDomain :=
  fun w hw => by change 0<rho4 (mpChart a b w); rw [mpChart_rho hw]; exact hw.2

lemma mpChart_N {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) :
    mpN (mpChart a b w)=mpPolar a b w := by
  ext i
  refine Fin.cases ?_ (fun k=>?_) i
  · rfl
  · rw [mpN_spatial,mpChart_rho hw]
    change ((1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w k.succ)/_=_
    exact mul_div_cancel_left₀ _ hw.2.ne'

lemma mpChart_Gamma {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) :
    mpGamma a b (mpChart a b w)=mpGammaZ a b (w 2) := by
  have hn := mpPolar_norm (a:=a) (b:=b) hw.1
  unfold mpGamma mpU mpY1 mpY2 mpGammaZ
  rw [mpChart_N hw,hn.1,hn.2]

lemma mpPolar_smooth (a b : ℝ) : ContDiffOn ℝ ∞ (mpPolar a b) mpBelt := by
  have h1 : ContDiffOn ℝ ∞ (fun w : E=>Real.sqrt (w 2)) mpBelt :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun w:E=>w 2) mpBelt).sqrt fun _ hy=>hy.1.ne'
  have h2 : ContDiffOn ℝ ∞ (fun w : E=>Real.sqrt (1-w 2)) mpBelt :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun w:E=>1-w 2) mpBelt).sqrt fun _ hy=>(sub_pos.mpr hy.2).ne'
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun _ : E => (0:ℝ)) mpBelt
    exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun w:E=>Real.sqrt (w 2)*Real.cos (mpAngle1 a b*w 3)) mpBelt
    exact h1.mul (by fun_prop)
  · change ContDiffOn ℝ ∞ (fun w:E=>Real.sqrt (w 2)*Real.sin (mpAngle1 a b*w 3)) mpBelt
    exact h1.mul (by fun_prop)
  · change ContDiffOn ℝ ∞ (fun w:E=>Real.sqrt (1-w 2)*Real.cos (mpAngle2 a b*w 4)) mpBelt
    exact h2.mul (by fun_prop)
  · change ContDiffOn ℝ ∞ (fun w:E=>Real.sqrt (1-w 2)*Real.sin (mpAngle2 a b*w 4)) mpBelt
    exact h2.mul (by fun_prop)

lemma mpChart_smooth (a b : ℝ) : ContDiffOn ℝ ∞ (mpChart a b) (mpChartDom a b) := by
  apply contDiffOn_pi.2
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · change ContDiffOn ℝ ∞ (fun w : E=>w 0) (mpChartDom a b)
    fun_prop
  · change ContDiffOn ℝ ∞ (fun w : E=>(1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w k.succ) (mpChartDom a b)
    apply ContDiffOn.mul (by unfold mpGammaZ; fun_prop)
    exact (contDiffOn_pi.1 (mpPolar_smooth a b) k.succ).mono (fun _ h=>h.1)

lemma refD_loc {U : Set E} (hU : IsOpen U) {f g : E→ℝ}
    (h : ∀ y∈U, f y=g y) {x : E} (hx : x∈U) (i : I) : D i f x=D i g x := by
  apply Coordinate.partialAlong_congr_nhds
  filter_upwards [hU.mem_nhds hx] with y hy
  exact h y hy

def mpChartJ (a b : ℝ) (w : E) : Matrix I I ℝ := Coordinate.jacobian e refProj (mpChart a b) w

lemma mpChartJ_time (a b : ℝ) (w : E) (i : I) : mpChartJ a b w 0 i=e i 0 :=
  refD_coord i 0 w

lemma mpChartJ_dN {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) (k i : I) :
    mpCov (mpDN (mpChart a b w) k) (fun l=>mpChartJ a b w l i)=
      D i (fun z=>mpPolar a b z k) w := by
  have hx := mpChart_mapsTo a b hw
  have he : mpDN (mpChart a b w) k=(fun l=>D l (fun y=>mpN y k) (mpChart a b w)) := by
    funext l; exact (mpN_partial hx l k).symm
  rw [he]
  unfold mpChartJ
  rw [refD_chain (mpChartDom_open a b) mpPositiveDomain_open
    (mpChart_smooth a b) (mpChart_mapsTo a b) (mpN_smooth k) hw i]
  exact refD_loc (mpChartDom_open a b) (fun y hy=>congrFun (mpChart_N hy) k) hw i

lemma mpChartJ_dR {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) (i : I) :
    mpCov (mpN (mpChart a b w)) (fun l=>mpChartJ a b w l i)=
      D i (fun z=>mpGammaZ a b (z 2)*z 1) w := by
  have hx := mpChart_mapsTo a b hw
  have he : mpN (mpChart a b w)=(fun l=>D l mpSignedRad (mpChart a b w)) := by
    funext l; exact (mpSignedRad_partial hx l).symm
  rw [he]
  unfold mpChartJ
  have hs : ContDiffOn ℝ ∞ mpSignedRad mpPositiveDomain := mpRho4_smooth.sub contDiffOn_const
  rw [refD_chain (mpChartDom_open a b) mpPositiveDomain_open
    (mpChart_smooth a b) (mpChart_mapsTo a b) hs hw i]
  apply refD_loc (mpChartDom_open a b) _ hw i
  intro y hy
  unfold mpSignedRad
  rw [mpChart_rho hy]
  ring

lemma mpChartJ_dGamma {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) (i : I) :
    mpCov (mpDGamma a b (mpChart a b w)) (fun l=>mpChartJ a b w l i)=
      D i (fun z=>mpGammaZ a b (z 2)) w := by
  have hx := mpChart_mapsTo a b hw
  have he : mpDGamma a b (mpChart a b w)=(fun l=>D l (mpGamma a b) (mpChart a b w)) := by
    funext l; exact (mpGamma_partial hx a b l).symm
  rw [he]
  unfold mpChartJ
  rw [refD_chain (mpChartDom_open a b) mpPositiveDomain_open
    (mpChart_smooth a b) (mpChart_mapsTo a b) (mpGamma_smooth a b) hw i]
  exact refD_loc (mpChartDom_open a b) (fun y hy=>mpChart_Gamma hy) hw i

lemma mpGammaZ_partial (a b : ℝ) (w : E) (i : I) :
    D i (fun z=>mpGammaZ a b (z 2)) w=(a+b)*(b-a)/4*e i 2 := by
  have d := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) 2 w
  have h := ((d.const_sub 1).const_mul a).fun_add (d.const_mul b)
  have h' := h.const_mul ((a+b)/4)
  have he : (fun z:E=>mpGammaZ a b (z 2))=
      fun z:E=>((a+b)/4)*(a*(1-z 2)+b*z 2) := by funext z; unfold mpGammaZ; ring
  rw [he,D,Coordinate.partialAlong,h'.fderiv]
  simp only [_root_.smul_apply,_root_.add_apply,_root_.neg_apply,smul_eq_mul]
  change (a+b)/4*(a*(-e i 2)+b*e i 2)=_
  ring

lemma mpRescaledR_partial (a b : ℝ) (w : E) (i : I) :
    D i (fun z=>mpGammaZ a b (z 2)*z 1) w=
      mpGammaZ a b (w 2)*e i 1+(a+b)*(b-a)/4*w 1*e i 2 := by
  unfold D
  rw [Coordinate.partialAlong_mul e
      (by unfold mpGammaZ; fun_prop) (by fun_prop)]
  change D i (fun z=>mpGammaZ a b (z 2)) w*w 1 + mpGammaZ a b (w 2)*D i (fun z=>z 1) w=_
  rw [mpGammaZ_partial,refD_coord]
  ring

def mpPolarRate (a b : ℝ) (w : E) (k i : I) : ℝ :=
  ![0,
    e i 2*(Real.cos (mpAngle1 a b*w 3)/(2*Real.sqrt (w 2)))-
      e i 3*(mpAngle1 a b*Real.sqrt (w 2)*Real.sin (mpAngle1 a b*w 3)),
    e i 2*(Real.sin (mpAngle1 a b*w 3)/(2*Real.sqrt (w 2)))+
      e i 3*(mpAngle1 a b*Real.sqrt (w 2)*Real.cos (mpAngle1 a b*w 3)),
    -e i 2*(Real.cos (mpAngle2 a b*w 4)/(2*Real.sqrt (1-w 2)))-
      e i 4*(mpAngle2 a b*Real.sqrt (1-w 2)*Real.sin (mpAngle2 a b*w 4)),
    -e i 2*(Real.sin (mpAngle2 a b*w 4)/(2*Real.sqrt (1-w 2)))+
      e i 4*(mpAngle2 a b*Real.sqrt (1-w 2)*Real.cos (mpAngle2 a b*w 4))] k

lemma mpPolar_partial {a b : ℝ} {w : E} (hw : w∈mpBelt) (k i : I) :
    D i (fun z=>mpPolar a b z k) w=mpPolarRate a b w k i := by
  have hd (j : I) := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) j w
  have h1 := (hd 2).sqrt hw.1.ne'
  have h2 := ((hd 2).const_sub 1).sqrt (sub_pos.mpr hw.2).ne'
  have hcos1 := (Real.hasDerivAt_cos (mpAngle1 a b*w 3)).comp_hasFDerivAt w
    ((hd 3).const_mul (mpAngle1 a b))
  have hsin1 := (Real.hasDerivAt_sin (mpAngle1 a b*w 3)).comp_hasFDerivAt w
    ((hd 3).const_mul (mpAngle1 a b))
  have hcos2 := (Real.hasDerivAt_cos (mpAngle2 a b*w 4)).comp_hasFDerivAt w
    ((hd 4).const_mul (mpAngle2 a b))
  have hsin2 := (Real.hasDerivAt_sin (mpAngle2 a b*w 4)).comp_hasFDerivAt w
    ((hd 4).const_mul (mpAngle2 a b))
  fin_cases k
  · exact Coordinate.partialAlong_const e i 0 w
  · change (fderiv ℝ (fun z:E=>Real.sqrt (z 2)*Real.cos (mpAngle1 a b*z 3)) w) (e i)=_
    have hd' := (h1.fun_mul hcos1).fderiv
    simp only [Function.comp_def] at hd'
    rw [hd']
    simp [mpPolarRate]
    ring
  · change (fderiv ℝ (fun z:E=>Real.sqrt (z 2)*Real.sin (mpAngle1 a b*z 3)) w) (e i)=_
    have hd' := (h1.fun_mul hsin1).fderiv
    simp only [Function.comp_def] at hd'
    rw [hd']
    simp [mpPolarRate]
    ring
  · change (fderiv ℝ (fun z:E=>Real.sqrt (1-z 2)*Real.cos (mpAngle2 a b*z 4)) w) (e i)=_
    have hd' := (h2.fun_mul hcos2).fderiv
    simp only [Function.comp_def] at hd'
    rw [hd']
    simp [mpPolarRate]
    ring
  · change (fderiv ℝ (fun z:E=>Real.sqrt (1-z 2)*Real.sin (mpAngle2 a b*z 4)) w) (e i)=_
    have hd' := (h2.fun_mul hsin2).fderiv
    simp only [Function.comp_def] at hd'
    rw [hd']
    simp [mpPolarRate]
    ring

lemma mpPolarRate_pair1 {a b : ℝ} {w : E} (hw : w∈mpBelt) (i j : I) :
    mpPolarRate a b w 1 i*mpPolarRate a b w 1 j+
      mpPolarRate a b w 2 i*mpPolarRate a b w 2 j=
    e i 2*e j 2/(4*w 2)+mpAngle1 a b^2*w 2*e i 3*e j 3 := by
  have hs := Real.sqrt_pos.mpr hw.1
  have hsq := Real.sq_sqrt hw.1.le
  have hc := Real.cos_sq_add_sin_sq (mpAngle1 a b*w 3)
  simp only [mpPolarRate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  calc
    _ = e i 2*e j 2/(4*(Real.sqrt (w 2))^2)*
        (Real.cos (mpAngle1 a b*w 3)^2+Real.sin (mpAngle1 a b*w 3)^2)+
        mpAngle1 a b^2*(Real.sqrt (w 2))^2*e i 3*e j 3*
          (Real.cos (mpAngle1 a b*w 3)^2+Real.sin (mpAngle1 a b*w 3)^2) := by
      field_simp [hs.ne']; ring
    _ = _ := by rw [hsq,hc]; ring

lemma mpPolarRate_pair2 {a b : ℝ} {w : E} (hw : w∈mpBelt) (i j : I) :
    mpPolarRate a b w 3 i*mpPolarRate a b w 3 j+
      mpPolarRate a b w 4 i*mpPolarRate a b w 4 j=
    e i 2*e j 2/(4*(1-w 2))+mpAngle2 a b^2*(1-w 2)*e i 4*e j 4 := by
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hw.2)
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hw.2.le)
  have hc := Real.cos_sq_add_sin_sq (mpAngle2 a b*w 4)
  simp only [mpPolarRate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  calc
    _ = e i 2*e j 2/(4*(Real.sqrt (1-w 2))^2)*
        (Real.cos (mpAngle2 a b*w 4)^2+Real.sin (mpAngle2 a b*w 4)^2)+
        mpAngle2 a b^2*(Real.sqrt (1-w 2))^2*e i 4*e j 4*
          (Real.cos (mpAngle2 a b*w 4)^2+Real.sin (mpAngle2 a b*w 4)^2) := by
      field_simp [hs.ne']; ring
    _ = _ := by rw [hsq,hc]; ring

lemma mpPolarRate_area1 {a b : ℝ} {w : E} (hw : w∈mpBelt) (i : I) :
    mpPolar a b w 1*mpPolarRate a b w 2 i-mpPolar a b w 2*mpPolarRate a b w 1 i=
      mpAngle1 a b*w 2*e i 3 := by
  have hs := Real.sqrt_pos.mpr hw.1
  have hc := Real.cos_sq_add_sin_sq (mpAngle1 a b*w 3)
  simp only [mpPolar,mpPolarRate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  calc
    _ = (Real.sqrt (w 2))^2*mpAngle1 a b*e i 3*
      (Real.cos (mpAngle1 a b*w 3)^2+Real.sin (mpAngle1 a b*w 3)^2) := by ring
    _ = _ := by rw [Real.sq_sqrt (by linarith [hw.1,hw.2]),hc]; ring

lemma mpPolarRate_area2 {a b : ℝ} {w : E} (hw : w∈mpBelt) (i : I) :
    mpPolar a b w 3*mpPolarRate a b w 4 i-mpPolar a b w 4*mpPolarRate a b w 3 i=
      mpAngle2 a b*(1-w 2)*e i 4 := by
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hw.2)
  have hc := Real.cos_sq_add_sin_sq (mpAngle2 a b*w 4)
  simp only [mpPolar,mpPolarRate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  calc
    _ = (Real.sqrt (1-w 2))^2*mpAngle2 a b*e i 4*
      (Real.cos (mpAngle2 a b*w 4)^2+Real.sin (mpAngle2 a b*w 4)^2) := by ring
    _ = _ := by rw [Real.sq_sqrt (by linarith [hw.1,hw.2]),hc]; ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
