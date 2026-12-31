/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metric identification on the regular angular belt

The covector pullback and all angular Gram entries are evaluated at the
actual Cartesian chart image. The radial rescaling cancels the gradient
of the horizon calibration in the mixed term.
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def mpBeltU (a b z : ℝ) : ℝ := a*(1-z)+b*z
def mpBeltP (a b z : ℝ) : ℝ := (a+b)*b*z*(mpBeltU a b z+a*z)/(4*mpBeltU a b z)
def mpBeltQ (a b z : ℝ) : ℝ := (a+b)*a*(1-z)*(mpBeltU a b z+b*(1-z))/(4*mpBeltU a b z)
def mpBeltT (a b z : ℝ) : ℝ := (a+b)*a*b*z*(1-z)/(4*mpBeltU a b z)
def mpBeltH (a b z : ℝ) : ℝ := (a+b)*mpBeltU a b z/(4*z*(1-z))

def mpBeltExplicit (a b : ℝ) (w : E) : Matrix I I ℝ :=
  let r := w 1
  let z := w 2
  let G := mpGammaZ a b z
  let H := mpBeltH a b z
  let P := mpBeltP a b z
  let Q := mpBeltQ a b z
  let T := mpBeltT a b z
  !![r^2*(P+2*T+Q-G),G,0,r*(P+T),r*(Q+T);
     G,0,0,0,0;
     0,0,H,0,0;
     r*(P+T),0,0,P,T;
     r*(Q+T),0,0,T,Q]

lemma mpBeltU_pos {a b z : ℝ} (ha : 0<a) (hb : 0<b) (hz : 0<z) (hz' : z<1) :
    0<mpBeltU a b z :=
  add_pos (mul_pos ha (sub_pos.mpr hz')) (mul_pos hb hz)

lemma mpBeltMetric_explicit {a b : ℝ} (ha : 0<a) (hb : 0<b) {w : E} (hw : w∈mpBelt) :
    mpBeltMetric a b w=mpBeltExplicit a b w := by
  have hU := mpBeltU_pos ha hb hw.1 hw.2
  have hU' : a*w 2-a-b*w 2≠0 := by
    unfold mpBeltU at hU
    linarith
  have hz : w 2≠0 := hw.1.ne'
  have hz' : w 2-1≠0 := sub_ne_zero.mpr hw.2.ne
  have hUe : a*(1-w 2)+b*w 2≠0 := hU.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mpBeltMetric,RefBelt.metric,mpBeltGNum,mpBeltGDen,mpBeltExplicit,
      mpBeltP,mpBeltQ,mpBeltT,mpBeltH,mpGammaZ,mpBeltU] <;>
    field_simp [hz,hz',hU',hUe,show 1-w 2≠0 from (sub_pos.mpr hw.2).ne']
  all_goals ring_nf
  all_goals
    have hn1 : -a+a*w 2-b*w 2= -(mpBeltU a b (w 2)) := by unfold mpBeltU;ring
    have hn2 : -a+a*w 2-w 2*b= -(mpBeltU a b (w 2)) := by unfold mpBeltU;ring
    have hn3 : w 2*a-w 2*b-a= -(mpBeltU a b (w 2)) := by unfold mpBeltU;ring
    have hp : -(w 2*a)+w 2*b+a=mpBeltU a b (w 2) := by unfold mpBeltU;ring
    simp only [hn1,hn2,hn3,hp,inv_neg]
    field_simp [hU.ne']
  all_goals first | (simp only [mpBeltU] <;> ring) | ring

lemma mpCov_H_difference (a b : ℝ) (x w : E) :
    mpCov (mpH a b x) w=(mpCov (mpKFlat a b x) w-mpCov (mpDGamma a b x) w)/mpGamma a b x := by
  unfold mpCov mpH
  simp only [sub_div,sub_mul,Finset.sum_sub_distrib,div_mul_eq_mul_div,Finset.sum_div]

lemma mpCov_KFlat_split (a b : ℝ) (x w : E) :
    mpCov (mpKFlat a b x) w=((a+b)*Real.sqrt (a*b)/(2*mpU a b x))*
      ((mpU a b x+a)*mpCov (mpW1 x) w+(mpU a b x+b)*mpCov (mpW2 x) w) := by
  simp only [mpCov,mpKFlat,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mpChartU {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) :
    mpU a b (mpChart a b w)=mpBeltU a b (w 2) := by
  have hn := mpPolar_norm (a:=a) (b:=b) hw.1
  unfold mpU mpY1 mpY2 mpBeltU
  rw [mpChart_N hw,hn.1,hn.2]

lemma mpChartJ_w1 {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) (i : I) :
    mpCov (mpW1 (mpChart a b w)) (fun k=>mpChartJ a b w k i)=mpAngle1 a b*w 2*e i 3 := by
  rw [mpCov_mpW1,mpChartJ_dN hw,mpChartJ_dN hw,mpChart_N hw,
    mpPolar_partial hw.1,mpPolar_partial hw.1]
  exact mpPolarRate_area1 hw.1 i

lemma mpChartJ_w2 {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) (i : I) :
    mpCov (mpW2 (mpChart a b w)) (fun k=>mpChartJ a b w k i)=mpAngle2 a b*(1-w 2)*e i 4 := by
  rw [mpCov_mpW2,mpChartJ_dN hw,mpChartJ_dN hw,mpChart_N hw,
    mpPolar_partial hw.1,mpPolar_partial hw.1]
  exact mpPolarRate_area2 hw.1 i

lemma mpChartJ_KFlat {a b : ℝ} (ha : 0<a) (hb : 0<b) {w : E} (hw : w∈mpChartDom a b) (i : I) :
    mpCov (mpKFlat a b (mpChart a b w)) (fun k=>mpChartJ a b w k i)=
      (mpBeltP a b (w 2)+mpBeltT a b (w 2))*e i 3+
      (mpBeltQ a b (w 2)+mpBeltT a b (w 2))*e i 4 := by
  rw [mpCov_KFlat_split,mpChartJ_w1 hw,mpChartJ_w2 hw,mpChartU hw]
  unfold mpAngle1 mpAngle2 mpBeltP mpBeltQ mpBeltT
  have hU := mpBeltU_pos ha hb hw.1.1 hw.1.2
  field_simp [ha.ne',hb.ne',hU.ne']
  ring_nf
  rw [Real.sq_sqrt (mul_nonneg ha.le hb.le)]
  unfold mpBeltU
  ring

lemma mpChartKK {a b : ℝ} {w : E} (hw : w∈mpChartDom a b) :
    mpKK a b (mpChart a b w)=mpBeltP a b (w 2)+2*mpBeltT a b (w 2)+mpBeltQ a b (w 2) := by
  have hn := mpPolar_norm (a:=a) (b:=b) hw.1
  unfold mpKK mpBeltP mpBeltQ mpBeltT mpY1 mpY2
  rw [mpChartU hw,mpChart_N hw,hn.1,hn.2]
  ring

lemma mpChartJ_H {a b : ℝ} (ha : 0<a) (hb : 0<b) {w : E} (hw : w∈mpChartDom a b) (i : I) :
    mpCov (mpH a b (mpChart a b w)) (fun k=>mpChartJ a b w k i)=
      ((mpBeltP a b (w 2)+mpBeltT a b (w 2))*e i 3+
      (mpBeltQ a b (w 2)+mpBeltT a b (w 2))*e i 4-
      (a+b)*(b-a)/4*e i 2)/mpGammaZ a b (w 2) := by
  rw [mpCov_H_difference,mpChartJ_KFlat ha hb hw,mpChartJ_dGamma hw,mpGammaZ_partial,mpChart_Gamma hw]

lemma mpChart_pullback {a b : ℝ} (ha : 0<a) (hb : 0<b) {w : E} (hw : w∈mpChartDom a b) :
    mpBeltMetric a b w=(mpChartJ a b w).transpose * referenceMP a b (mpChart a b w) * mpChartJ a b w := by
  have hU := mpBeltU_pos ha hb hw.1.1 hw.1.2
  have hΓ := mpGammaZ_pos ha hb hw.1.1.le hw.1.2.le
  have hangle := mpAngle_square ha hb
  ext i j
  rw [Coordinate.pullback_entry,mpBeltMetric_explicit ha hb hw.1]
  change _=form (referenceMP a b (mpChart a b w)) (fun l=>mpChartJ a b w l i) (fun l=>mpChartJ a b w l j)
  rw [referenceMP_form,mpChartJ_time,mpChartJ_time,mpChartJ_dR hw,mpChartJ_dR hw,
    mpRescaledR_partial,mpRescaledR_partial,mpChartJ_H ha hb hw,mpChartJ_H ha hb hw]
  simp_rw [mpChartJ_dN hw,mpPolar_partial hw.1]
  rw [mpPolarRate_pair1 hw.1,mpPolarRate_pair2 hw.1]
  simp_rw [mpCov_mpAW,mpChartJ_w1 hw,mpChartJ_w2 hw]
  unfold mpSignedRad mpF
  rw [mpChart_rho hw,mpChartKK hw,mpChart_Gamma hw,mpChartU hw]
  rw [show 1+mpGammaZ a b (w 2)*w 1-1=mpGammaZ a b (w 2)*w 1 by ring]
  have hc := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  fin_cases i <;> fin_cases j <;>
    norm_num [mpBeltExplicit,e,Pi.single_apply,mpBeltP,mpBeltQ,mpBeltT,mpBeltH]
  all_goals first | simp only [mpAngle1,mpAngle2] | skip
  all_goals field_simp [ha.ne',hb.ne',hΓ.ne',hU.ne',hw.1.1.ne',(sub_pos.mpr hw.1.2).ne']
  all_goals ring_nf
  all_goals first | (simp only [hc,mpGammaZ,mpBeltU] <;> ring) | ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
