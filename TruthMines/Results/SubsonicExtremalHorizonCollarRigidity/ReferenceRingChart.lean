/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingRotation
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPChart
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingBeltVacuum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Genuine regular angular chart of the twisted NHEK ring

The local angle change is `azimuth = θ - b ψ`, with radial coordinate
`r = Γ(z) R`. No global angle or trivialization is assumed. The
resulting metric is exactly the rational NHEK product belt.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def ringGammaZ (z : ℝ) : ℝ := (1+z^2)/2
def ringPolar (b : ℝ) (w : E) : RE3 :=
  ![Real.sqrt (1-w 2^2)*Real.cos (w 3-b*w 4),
    Real.sqrt (1-w 2^2)*Real.sin (w 3-b*w 4),w 2]
def ringPolarCircle (w : E) : RE2 := ![Real.cos (w 4),Real.sin (w 4)]
def ringChart (b : ℝ) (w : E) : E :=
  embed4 (w 0) (ringTube (1+ringGammaZ (w 2)*w 1) (ringPolar b w) (ringPolarCircle w))

def ringChartDom : Set E := ringBelt ∩ {w | |ringGammaZ (w 2)*w 1|<1/2}

lemma ringGammaZ_pos (z : ℝ) : 0<ringGammaZ z := by unfold ringGammaZ;positivity

lemma ringChartDom_open : IsOpen ringChartDom :=
  ringBelt_open.inter (isOpen_lt (by unfold ringGammaZ;fun_prop) continuous_const)

lemma ringPolar_norm (b : ℝ) {w : E} (hw : w∈ringBelt) :
    ringPolar b w 0^2+ringPolar b w 1^2+ringPolar b w 2^2=1 := by
  have h : 0≤1-w 2^2 := by nlinarith [hw.1,hw.2]
  simp only [ringPolar,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,mul_pow,
    Real.sq_sqrt h]
  linear_combination (1-w 2^2)*Real.cos_sq_add_sin_sq (w 3-b*w 4)

lemma ringPolarCircle_norm (w : E) : ringPolarCircle w 0^2+ringPolarCircle w 1^2=1 :=
  Real.cos_sq_add_sin_sq _

lemma ringChart_R {b : ℝ} {w : E} (hw : w∈ringChartDom) :
    ringR (ringChart b w)=1+ringGammaZ (w 2)*w 1 := by
  have hb := abs_lt.mp (show |ringGammaZ (w 2)*w 1|<1/2 from hw.2)
  unfold ringR ringChart
  rw [proj4_embed4]
  exact ringTube_rho2 (by linarith [hb.1]) (by linarith [hb.2]) (ringPolar_norm b hw.1) (ringPolarCircle_norm w)

lemma ringChart_P {b : ℝ} {w : E} (hw : w∈ringChartDom) :
    ringP (ringChart b w)=2+(1+ringGammaZ (w 2)*w 1)*w 2 := by
  have hb := abs_lt.mp (show |ringGammaZ (w 2)*w 1|<1/2 from hw.2)
  unfold ringP ringChart
  rw [proj4_embed4,ringTube_rho34 (by linarith [hb.1]) (by linarith [hb.2])
    (ringPolar_norm b hw.1) (ringPolarCircle_norm w)]
  rfl

lemma ringChart_N {b : ℝ} {w : E} (hw : w∈ringChartDom) :
    ringN (ringChart b w)=ringPolar b w := by
  have hb := abs_lt.mp (show |ringGammaZ (w 2)*w 1|<1/2 from hw.2)
  unfold ringN ringChart
  rw [proj4_embed4]
  exact (ringTube_units (by linarith [hb.1]) (by linarith [hb.2]) (ringPolar_norm b hw.1) (ringPolarCircle_norm w)).1

lemma ringChart_mapsTo (b : ℝ) : MapsTo (ringChart b) ringChartDom ringFullDomain := by
  intro w hw
  have hr := ringChart_R (b:=b) hw
  have hb := abs_lt.mp (show |ringGammaZ (w 2)*w 1|<1/2 from hw.2)
  change 1/2<ringR (ringChart b w) ∧ ringR (ringChart b w)<3/2
  rw [hr]
  exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

lemma ringChart_gamma {b : ℝ} {w : E} (hw : w∈ringChartDom) :
    ringGam (ringChart b w)=ringGammaZ (w 2) := by
  rw [ringGam,ringChart_N hw]
  rfl

lemma ringChart_sinSq {b : ℝ} {w : E} (hw : w∈ringChartDom) :
    ringSinSq (ringChart b w)=1-w 2^2 := by
  unfold ringSinSq
  rw [ringChart_N hw]
  have h := ringPolar_norm b hw.1
  change ringPolar b w 0^2+ringPolar b w 1^2+w 2^2=1 at h
  linarith

lemma ringPolar_smooth (b : ℝ) : ContDiffOn ℝ ∞ (ringPolar b) ringBelt := by
  have hs : ContDiffOn ℝ ∞ (fun w:E=>Real.sqrt (1-w 2^2)) ringBelt :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun w:E=>1-w 2^2) ringBelt).sqrt
      (fun _ hy=>by nlinarith [hy.1,hy.2])
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun w:E=>Real.sqrt (1-w 2^2)*Real.cos (w 3-b*w 4)) ringBelt
    exact hs.mul (by fun_prop)
  · change ContDiffOn ℝ ∞ (fun w:E=>Real.sqrt (1-w 2^2)*Real.sin (w 3-b*w 4)) ringBelt
    exact hs.mul (by fun_prop)
  · change ContDiffOn ℝ ∞ (fun w : E=>w 2) ringBelt
    fun_prop

lemma ringChart_smooth (b : ℝ) : ContDiffOn ℝ ∞ (ringChart b) ringChartDom := by
  have hn (i : Fin 3) : ContDiffOn ℝ ∞ (fun w=>ringPolar b w i) ringChartDom :=
    (contDiffOn_pi.1 (ringPolar_smooth b) i).mono (fun _ h=>h.1)
  have hR : ContDiffOn ℝ ∞ (fun w:E=>1+ringGammaZ (w 2)*w 1) ringChartDom := by unfold ringGammaZ;fun_prop
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun w:E=>w 0) ringChartDom;fun_prop
  · change ContDiffOn ℝ ∞ (fun w=>(1+ringGammaZ (w 2)*w 1)*ringPolar b w 0) ringChartDom
    exact hR.mul (hn 0)
  · change ContDiffOn ℝ ∞ (fun w=>(1+ringGammaZ (w 2)*w 1)*ringPolar b w 1) ringChartDom
    exact hR.mul (hn 1)
  · change ContDiffOn ℝ ∞ (fun w=>(2+(1+ringGammaZ (w 2)*w 1)*ringPolar b w 2)*Real.cos (w 4)) ringChartDom
    exact (contDiffOn_const.add (hR.mul (hn 2))).mul (by fun_prop)
  · change ContDiffOn ℝ ∞ (fun w=>(2+(1+ringGammaZ (w 2)*w 1)*ringPolar b w 2)*Real.sin (w 4)) ringChartDom
    exact (contDiffOn_const.add (hR.mul (hn 2))).mul (by fun_prop)

def ringChartJ (b : ℝ) (w : E) : Matrix I I ℝ := Coordinate.jacobian e refProj (ringChart b) w

lemma ringChartJ_time (b : ℝ) (w : E) (i : I) : ringChartJ b w 0 i=e i 0 := refD_coord i 0 w

lemma ringChartJ_dR {b : ℝ} {w : E} (hw : w∈ringChartDom) (i : I) :
    mpCov (ringDR (ringChart b w)) (fun k=>ringChartJ b w k i)=
      D i (fun y=>1+ringGammaZ (y 2)*y 1) w := by
  have hx := ringChart_mapsTo b hw
  have he : ringDR (ringChart b w)=(fun l=>D l ringR (ringChart b w)) := by
    funext l;exact (ringR_partial hx l).symm
  rw [he]
  unfold ringChartJ
  rw [refD_chain ringChartDom_open ringFullDomain_open (ringChart_smooth b) (ringChart_mapsTo b) ringR_smooth hw i]
  exact refD_loc ringChartDom_open (fun _ hy=>ringChart_R hy) hw i

lemma ringChartJ_dN1 {b : ℝ} {w : E} (hw : w∈ringChartDom) (i : I) :
    mpCov (ringDN1 (ringChart b w)) (fun k=>ringChartJ b w k i)=D i (fun y=>ringPolar b y 0) w := by
  have hx := ringChart_mapsTo b hw
  have he : ringDN1 (ringChart b w)=(fun l=>D l (fun y=>ringN y 0) (ringChart b w)) := by
    funext l;exact (ringN_partial1 hx l).symm
  rw [he]
  unfold ringChartJ
  rw [refD_chain ringChartDom_open ringFullDomain_open (ringChart_smooth b) (ringChart_mapsTo b) (ringN_smooth 0) hw i]
  exact refD_loc ringChartDom_open (fun _ hy=>congrFun (ringChart_N hy) 0) hw i

lemma ringChartJ_dN2 {b : ℝ} {w : E} (hw : w∈ringChartDom) (i : I) :
    mpCov (ringDN2 (ringChart b w)) (fun k=>ringChartJ b w k i)=D i (fun y=>ringPolar b y 1) w := by
  have hx := ringChart_mapsTo b hw
  have he : ringDN2 (ringChart b w)=(fun l=>D l (fun y=>ringN y 1) (ringChart b w)) := by
    funext l;exact (ringN_partial2 hx l).symm
  rw [he]
  unfold ringChartJ
  rw [refD_chain ringChartDom_open ringFullDomain_open (ringChart_smooth b) (ringChart_mapsTo b) (ringN_smooth 1) hw i]
  exact refD_loc ringChartDom_open (fun _ hy=>congrFun (ringChart_N hy) 1) hw i

lemma ringChartJ_dN3 {b : ℝ} {w : E} (hw : w∈ringChartDom) (i : I) :
    mpCov (ringDN3 (ringChart b w)) (fun k=>ringChartJ b w k i)=e i 2 := by
  have hx := ringChart_mapsTo b hw
  have he : ringDN3 (ringChart b w)=(fun l=>D l (fun y=>ringN y 2) (ringChart b w)) := by
    funext l;exact (ringN_partial3 hx l).symm
  rw [he]
  unfold ringChartJ
  rw [refD_chain ringChartDom_open ringFullDomain_open (ringChart_smooth b) (ringChart_mapsTo b) (ringN_smooth 2) hw i]
  rw [refD_loc ringChartDom_open (fun _ hy=>congrFun (ringChart_N hy) 2) hw i]
  exact refD_coord i 2 w

def ringPolarRate (b : ℝ) (w : E) (i : I) : RE3 :=
  ![-w 2/Real.sqrt (1-w 2^2)*Real.cos (w 3-b*w 4)*e i 2-
      Real.sqrt (1-w 2^2)*Real.sin (w 3-b*w 4)*(e i 3-b*e i 4),
    -w 2/Real.sqrt (1-w 2^2)*Real.sin (w 3-b*w 4)*e i 2+
      Real.sqrt (1-w 2^2)*Real.cos (w 3-b*w 4)*(e i 3-b*e i 4),
    e i 2]

lemma ringPolar_partial {b : ℝ} {w : E} (hw : w∈ringBelt) (i : I) (k : Fin 3) :
    D i (fun y=>ringPolar b y k) w=ringPolarRate b w i k := by
  have hs : 0<1-w 2^2 := by nlinarith [hw.1,hw.2]
  have d (j : I) := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) j w
  have h := ((((d 2).pow 2).const_sub 1)).sqrt hs.ne'
  have hangle := (d 3).fun_sub ((d 4).const_mul b)
  have hsin := (Real.hasDerivAt_sin (w 3-b*w 4)).comp_hasFDerivAt w hangle
  have hcos := (Real.hasDerivAt_cos (w 3-b*w 4)).comp_hasFDerivAt w hangle
  fin_cases k
  · change (fderiv ℝ (fun y:E=>Real.sqrt (1-y 2^2)*Real.cos (y 3-b*y 4)) w) (e i)=_
    have hd := (h.fun_mul hcos).fderiv
    simp only [Function.comp_def] at hd
    rw [hd]
    simp [ringPolarRate]
    ring
  · change (fderiv ℝ (fun y:E=>Real.sqrt (1-y 2^2)*Real.sin (y 3-b*y 4)) w) (e i)=_
    have hd := (h.fun_mul hsin).fderiv
    simp only [Function.comp_def] at hd
    rw [hd]
    simp [ringPolarRate]
    ring
  · exact refD_coord i 2 w

lemma ringPolarRate_gram {b : ℝ} {w : E} (hw : w∈ringBelt) (i j : I) :
    ringPolarRate b w i 0*ringPolarRate b w j 0+
      ringPolarRate b w i 1*ringPolarRate b w j 1+e i 2*e j 2=
      e i 2*e j 2/(1-w 2^2)+(1-w 2^2)*(e i 3-b*e i 4)*(e j 3-b*e j 4) := by
  have hs : 0<1-w 2^2 := by nlinarith [hw.1,hw.2]
  have hr := Real.sqrt_pos.mpr hs
  have hc := Real.cos_sq_add_sin_sq (w 3-b*w 4)
  simp only [ringPolarRate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  field_simp [hr.ne',hs.ne']
  rw [Real.sq_sqrt hs.le]
  linear_combination (w 2^2*e i 2*e j 2*(1-w 2^2)+(1-w 2^2)^3*(e i 3-b*e i 4)*(e j 3-b*e j 4))*hc

lemma ringPolarRate_area {b : ℝ} {w : E} (hw : w∈ringBelt) (i : I) :
    ringPolar b w 0*ringPolarRate b w i 1-ringPolar b w 1*ringPolarRate b w i 0=
      (1-w 2^2)*(e i 3-b*e i 4) := by
  have hs : 0<1-w 2^2 := by nlinarith [hw.1,hw.2]
  have hr := Real.sqrt_pos.mpr hs
  have hc := Real.cos_sq_add_sin_sq (w 3-b*w 4)
  simp only [ringPolar,ringPolarRate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  calc
    _ = (Real.sqrt (1-w 2^2))^2*(Real.cos (w 3-b*w 4)^2+Real.sin (w 3-b*w 4)^2)*(e i 3-b*e i 4) := by
      field_simp [hr.ne'];ring
    _ = _ := by rw [Real.sq_sqrt hs.le,hc];ring

lemma ringChartJ_w {b : ℝ} {w : E} (hw : w∈ringChartDom) (i : I) :
    mpCov (ringW (ringChart b w)) (fun k=>ringChartJ b w k i)=(1-w 2^2)*(e i 3-b*e i 4) := by
  rw [ringW_cov,ringChartJ_dN1 hw,ringChartJ_dN2 hw,ringChart_N hw,
    ringPolar_partial hw.1,ringPolar_partial hw.1]
  exact ringPolarRate_area hw.1 i

lemma ringChartJ_dPsi {b : ℝ} {w : E} (hw : w∈ringChartDom) (i : I) :
    mpCov (ringDPsi (ringChart b w)) (fun k=>ringChartJ b w k i)=e i 4 := by
  let P := fun y : E=>2+(1+ringGammaZ (y 2)*y 1)*y 2
  have hd : DifferentiableAt ℝ P w := by unfold P ringGammaZ;fun_prop
  have hθ := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) 4 w
  have hc := (Real.hasDerivAt_cos (w 4)).comp_hasFDerivAt w hθ
  have hs := (Real.hasDerivAt_sin (w 4)).comp_hasFDerivAt w hθ
  have h3 : ringChartJ b w 3 i=D i P w*Real.cos (w 4)-P w*Real.sin (w 4)*e i 4 := by
    change D i (fun y=>P y*Real.cos (y 4)) w=_
    unfold D Coordinate.partialAlong
    have hh := (hd.hasFDerivAt.fun_mul hc).fderiv
    simp only [Function.comp_def] at hh
    rw [hh]
    simp [D,Coordinate.partialAlong]
    ring
  have h4 : ringChartJ b w 4 i=D i P w*Real.sin (w 4)+P w*Real.cos (w 4)*e i 4 := by
    change D i (fun y=>P y*Real.sin (y 4)) w=_
    unfold D Coordinate.partialAlong
    have hh := (hd.hasFDerivAt.fun_mul hs).fderiv
    simp only [Function.comp_def] at hh
    rw [hh]
    simp [D,Coordinate.partialAlong]
    ring
  have hp : 0<P w := by
    change 0<2+(1+ringGammaZ (w 2)*w 1)*w 2
    rw [← ringChart_P hw]; exact ringP_pos (ringChart_mapsTo b hw)
  have ha : ringChart b w 3=P w*Real.cos (w 4) := rfl
  have hb : ringChart b w 4=P w*Real.sin (w 4) := rfl
  rw [ringDPsi_cov,ha,hb,h3,h4]
  have hnorm : (P w*Real.cos (w 4))^2+(P w*Real.sin (w 4))^2=P w^2 := by
    linear_combination P w^2*Real.cos_sq_add_sin_sq (w 4)
  have hnum : P w*Real.cos (w 4)*(D i P w*Real.sin (w 4)+P w*Real.cos (w 4)*e i 4)-
      P w*Real.sin (w 4)*(D i P w*Real.cos (w 4)-P w*Real.sin (w 4)*e i 4)=P w^2*e i 4 := by
    calc
      _ = P w^2*(Real.cos (w 4)^2+Real.sin (w 4)^2)*e i 4 := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hnorm,hnum]
  field_simp [hp.ne']

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
