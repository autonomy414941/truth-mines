/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScaledMetric
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRadialFrameGram
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicDividedJetFlatness

/-!
# Smooth coefficients of the boosted parallel frame

The actual radially parallel frame is expressed in the rescaled
coordinate frame. The only apparent singularities are its first
radial divisions and the double division of the time-vector radial
component. The affine-null connection and the initial frame imply
exactly these zeros. Here the smooth extension and its equality
with the literal off-horizon frame change are proved using the
regular signed radial quotients.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S:HorizonShell4} (c:NormalChart4 S)

def liftedRadialFrame (F:ℝ→E→FrameColumns) (z:E) : FrameColumns :=
  F (z 1) (radialScale 0 z)

lemma liftedRadialFrame_smooth {F:ℝ→E→FrameColumns} {U:Set E} {R:ℝ}
    (hF:ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-R) R×ˢ U)) :
    ContDiffOn ℝ ∞ (liftedRadialFrame F) (radialCylinder U R) := by
  have hs:ContDiff ℝ ∞ (radialScale 0 : E→E) :=
    radialScale_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hr : ContDiff ℝ ∞ (fun z:E=>z 1) := (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff
  exact hF.comp ((hr.prodMk hs).contDiffOn) (fun z hz=>⟨abs_lt.mp hz.2,hz.1⟩)

lemma liftedRadialFrame_horizon {F:ℝ→E→FrameColumns} {U:Set E} {R:ℝ}
    (hF:∀ z∈U,F 0 z=e) {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) :
    liftedRadialFrame F z=e := by
  unfold liftedRadialFrame
  rw [hr,hF _ hz.1]

/-- Coordinate components of a vector relative to the actual scaled
chart frame; used only away from radius zero. -/
def scaledCoordinateComponents (Γ:E4→ℝ) (z:E) (w:E) (j:I) : ℝ :=
  if j=0 then z 1/c.chartCalibration Γ z*w 0
  else if j=1 then -w 1/z 1+∑ a:Fin 3,
    D (angularIndex a) (c.chartCalibration Γ) z/c.chartCalibration Γ z*w (angularIndex a)
  else w j

def parallelScale (Γ:E4→ℝ) (z:E) (i:I) : ℝ :=
  if i=0 then c.chartCalibration Γ z/z 1 else if i=1 then z 1 else 1

/-- Smooth coefficient candidate, with every singular power replaced
by the actual signed radial division. -/
def regularParallelComponents (Γ:E4→ℝ) (F:E→FrameColumns) (z:E) (i j:I) : ℝ :=
  let r:=z 1
  let G:=c.chartCalibration Γ z
  let d:=fun a:Fin 3=>D (angularIndex a) (c.chartCalibration Γ) z
  if i=0 then
    if j=0 then F z 0 0
    else if j=1 then -G*radialDivision (radialDivision (fun y=>F y 0 1)) z+
      ∑ a:Fin 3,d a*radialDivision (fun y=>F y 0 (angularIndex a)) z
    else G*radialDivision (fun y=>F y 0 j) z
  else if i=1 then
    if j=0 then r^2/G*F z 1 0
    else if j=1 then -F z 1 1+∑ a:Fin 3,r*d a/G*F z 1 (angularIndex a)
    else r*F z 1 j
  else
    if j=0 then r/G*F z i 0
    else if j=1 then -radialDivision (fun y=>F y i 1) z+
      ∑ a:Fin 3,d a/G*F z i (angularIndex a)
    else F z i j

/-- Every rescaled frame coefficient extends smoothly, using the
true coordinate normalization at radius zero and a positive
calibration. -/
theorem regularParallelComponents_smooth {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:ContDiffOn ℝ ∞ F (radialCylinder U R)) (i j:I) :
    ContDiffOn ℝ ∞ (fun z=>c.regularParallelComponents Γ F z i j) (radialCylinder U R) := by
  let W:=radialCylinder U R
  let G:=c.chartCalibration Γ
  let r:=fun z:E=>z 1
  have hG : ContDiffOn ℝ ∞ G W := c.chartCalibration_smooth hg.smooth_Γ hsub
  have hGn : ∀ z∈W,G z≠0 := fun z hz=>(c.chartCalibration_pos hg hsub hz).ne'
  have hr : ContDiffOn ℝ ∞ r W := (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn
  have hd (a:Fin 3) : ContDiffOn ℝ ∞ (D (angularIndex a) G) W :=
    D_smooth (radialCylinder_open hU R) hG _
  have hf (i j:I) : ContDiffOn ℝ ∞ (fun z=>F z i j) W :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hF i) j
  have hq (i j:I) : ContDiffOn ℝ ∞ (radialDivision (fun z=>F z i j)) W :=
    radialDivision_smooth hU (hf i j)
  have hqq : ContDiffOn ℝ ∞ (radialDivision (radialDivision (fun z=>F z 0 1))) W :=
    radialDivision_smooth hU (hq 0 1)
  unfold regularParallelComponents
  split
  · split
    · exact hf _ _
    · split
      · exact (hG.neg.mul hqq).add (ContDiffOn.sum fun a _=>(hd a).mul (hq 0 (angularIndex a)))
      · exact hG.mul (hq 0 j)
  · split
    · split
      · exact ((hr.pow 2).div hG hGn).mul (hf 1 0)
      · split
        · exact (hf 1 1).neg.add (ContDiffOn.sum fun a _=>
            (((hr.mul (hd a)).div hG hGn).mul (hf 1 (angularIndex a))))
        · exact hr.mul (hf 1 j)
    · split
      · exact (hr.div hG hGn).mul (hf i 0)
      · split
        · exact (hq i 1).neg.add (ContDiffOn.sum fun a _=>
            ((hd a).div hG hGn).mul (hf i (angularIndex a)))
        · exact hf i j

/-- Away from radius zero the regular expression is exactly the
literal boosted-frame change of basis, with no approximate model. -/
theorem regularParallelComponents_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:ContDiffOn ℝ ∞ F (radialCylinder U R))
    (h0:∀ z∈radialCylinder U R,z 1=0→ F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→ D 1 (fun y=>F y 0 1) z=0)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i j:I) :
    c.regularParallelComponents Γ F z i j=
      c.scaledCoordinateComponents Γ z (c.parallelScale Γ z i • F z i) j := by
  have hG: c.chartCalibration Γ z≠0 := (c.chartCalibration_pos hg hsub hz).ne'
  have hf (i j:I) : ContDiffOn ℝ ∞ (fun z=>F z i j) (radialCylinder U R) :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hF i) j
  have hzero (i j:I) (hij:i≠j) : ∀ y∈radialCylinder U R,y 1=0→F y i j=0 := by
    intro y hy h
    rw [h0 y hy h]
    simp [e,hij,Ne.symm hij]
  have hq (i j:I) (hij:i≠j) : radialDivision (fun y=>F y i j) z=F z i j/z 1 := by
    have he:=radialDivision_eq hU (hf i j) hz
    rw [hzero i j hij _ (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩) (by simp),sub_zero] at he
    exact (eq_div_iff_mul_eq hr).2 (by linarith only [he])
  have hqq : radialDivision (radialDivision (fun y=>F y 0 1)) z=F z 0 1/(z 1)^2 :=
    (eq_div_iff_mul_eq (pow_ne_zero _ hr)).2 (by
      have h := (radialDivision_twice hU (hf 0 1) (hzero 0 1 (by decide)) h1).2 z hz
      linarith only [h])
  unfold regularParallelComponents scaledCoordinateComponents parallelScale
  by_cases hi:i=0
  · subst i
    by_cases hj:j=0
    · subst j; simp [hr,hG]; field_simp [hr,hG]
    by_cases hj':j=1
    · subst j
      simp only [show (0:I)=0 by rfl,show (0:I)≠1 by decide,show (1:I)≠0 by decide,show (1:I)=1 by rfl,ite_true,ite_false,Pi.smul_apply,smul_eq_mul,hqq]
      have hsum (a:Fin 3) : D (angularIndex a) (c.chartCalibration Γ) z*
          radialDivision (fun y=>F y 0 (angularIndex a)) z=
          D (angularIndex a) (c.chartCalibration Γ) z/c.chartCalibration Γ z*
            (c.chartCalibration Γ z/z 1*F z 0 (angularIndex a)) := by
        rw [hq 0 (angularIndex a) (by fin_cases a <;> decide)]
        field_simp [hr,hG] <;> ring
      simp_rw [hsum]
      congr 1
      field_simp [hr] <;> ring
    · simp only [if_pos rfl,hj,hj',ite_true,ite_false,Pi.smul_apply,smul_eq_mul]
      rw [hq 0 j (Ne.symm hj)]
      ring
  · by_cases hi':i=1
    · subst i
      simp only [hi,ite_false,ite_true,Pi.smul_apply,smul_eq_mul]
      by_cases hj:j=0
      · subst j; simp; ring
      by_cases hj':j=1
      · subst j; simp only [show (1:I)≠0 from by decide,ite_false,ite_true]
        have he : -(z 1*F z 1 1)/z 1=-F z 1 1 := by field_simp [hr]
        rw [he]
        congr 1
        exact Finset.sum_congr rfl fun _ _=>by ring
      · simp [hj,hj']
    · by_cases hj:j=0
      · subst j; simp [hi,hi']
      by_cases hj':j=1
      · subst j
        simp only [hi,hi',ite_false,show (1:I)≠0 from by decide,ite_true,one_smul]
        rw [hq i 1 hi']
        ring
      · simp [hi,hi',hj,hj']

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

