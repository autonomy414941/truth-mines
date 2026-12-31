/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCoordinates
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicBoostedRadialGauge
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTransportDifferentiation

/-!
# Actual constant brackets of the scaled affine frame

The calibration is independent of generator and affine radius. The
angular fields in the blown-up chart include its exact radial
correction, so their mutual bracket vanishes by equality of the
mixed derivatives of the logarithmic calibration. The sole
nonzero bracket is the radial derivative with the scaled
generator. This result is an identity of actual vector fields
off the horizon, not an imposed frame structure.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma D_quotient {U:Set E} (hU:IsOpen U) {f g:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hg0:∀ z∈U,g z≠0) {z:E} (hz:z∈U) (i:I) :
    D i (fun y=>f y/g y) z=(D i f z*g z-f z*D i g z)/(g z)^2 := by
  let q:E→ℝ:=fun y=>f y/g y
  have hfd: DifferentiableAt ℝ f z:=(hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hgd: DifferentiableAt ℝ g z:=(hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hi:DifferentiableAt ℝ (fun y=>(g y)⁻¹) z :=
    (differentiableAt_inv (𝕜:=ℝ) (hg0 z hz)).comp z hgd
  have hqd:DifferentiableAt ℝ q z:=by
    simpa only [q,div_eq_mul_inv] using hfd.fun_mul hi
  have he:(fun y=>q y*g y)=ᶠ[𝓝 z] f:=by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact div_mul_cancel₀ _ (hg0 y hy)
  have hh:=D_congr_nhds he i
  rw [show D i (fun y=>q y*g y) z=D i q z*g z+q z*D i g z from
    Coordinate.partialAlong_mul e hqd hgd i] at hh
  have heq:(D i q z*g z+q z*D i g z)*g z=D i f z*g z := congrArg (fun x:ℝ=>x*g z) hh
  change D i q z=(D i f z*g z-f z*D i g z)/(g z)^2
  apply (eq_div_iff (pow_ne_zero _ (hg0 z hz))).mpr
  have hq:q z*g z=f z:=div_mul_cancel₀ _ (hg0 z hz)
  calc
    _=(D i q z*g z+q z*D i g z)*g z-(q z*g z)*D i g z:=by ring
    _=_:=by rw [heq,hq]

lemma D_radius_coordinate (i:I) (z:E) : D i (fun y:E=>y 1) z=e i 1 := by
  unfold D Coordinate.partialAlong
  change fderiv ℝ (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ) z (e i)=_
  rw [ContinuousLinearMap.fderiv]
  rfl

def scaledStructure (i j:I) : E :=
  if i=1 ∧ j=0 then e 0 else if i=0 ∧ j=1 then -(e 0) else 0

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

theorem chartScaledFrame_bracket {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i j:I) :
    cylBracket (fun y=>c.chartScaledFrame Γ y i) (fun y=>c.chartScaledFrame Γ y j) z=
      ∑ l:I,scaledStructure i j l • c.chartScaledFrame Γ z l := by
  let W:=radialCylinder U R
  let G:=c.chartCalibration Γ
  let r:E→ℝ:=fun y=>y 1
  let q:I→E→ℝ:=fun j y=>D j G y/G y
  let T:E→ℝ:=fun y=>G y/r y
  have ho:=radialCylinder_open hU R
  have hG:ContDiffOn ℝ ∞ G W:=c.chartCalibration_smooth hg.smooth_Γ hsub
  have hG0:∀ y∈W,G y≠0:=fun y hy=>(c.chartCalibration_pos hg hsub hy).ne'
  have hGd(y:E)(hy:y∈W):DifferentiableAt ℝ G y:=
    (hG.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have hGtime:∀ y∈W,D 0 G y=0:=fun y hy=>c.chartCalibration_time_derivative Γ y (hGd y hy)
  have hGrad:∀ y∈W,D 1 G y=0:=fun y hy=>c.chartCalibration_radial_derivative Γ y (hGd y hy)
  have hqsm(j:I):ContDiffOn ℝ ∞ (q j) W:=(D_smooth ho hG j).div hG hG0
  have hqD(a b:I):D a (q b) z=(D a (D b G) z*G z-D b G z*D a G z)/(G z)^2 :=
    D_quotient ho (D_smooth ho hG b) hG hG0 hz a
  have hqcomm(a b:I):D a (q b) z=D b (q a) z := by
    rw [hqD,hqD,D_commute ho hG hz a b]
    ring
  have hqtime(j:I):D 0 (q j) z=0 := by
    rw [hqD,D_commute ho hG hz 0 j,D_const_on_open ho hGtime hz j,hGtime z hz]
    ring
  have hqrad(j:I):D 1 (q j) z=0 := by
    rw [hqD,D_commute ho hG hz 1 j,D_const_on_open ho hGrad hz j,hGrad z hz]
    ring
  have hrsm:ContDiffOn ℝ ∞ r W:=(ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn
  let W':=W∩{y:E|r y≠0}
  have hW':IsOpen W':=ho.inter (isOpen_ne.preimage (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hz':z∈W':=⟨hz,hr⟩
  have hTsm:ContDiffOn ℝ ∞ T W':=(hG.mono inter_subset_left).div
    (hrsm.mono inter_subset_left) (fun _ hy=>hy.2)
  have hTD(a:I):D a T z=(D a G z*r z-G z*e a 1)/(r z)^2 := by
    have h:=D_quotient hW' (hG.mono inter_subset_left) (hrsm.mono inter_subset_left)
      (fun _ hy=>hy.2) hz' a
    rw [D_radius_coordinate] at h
    exact h
  have hrd:DifferentiableAt ℝ r z:=(hrsm.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hqd(j:I):DifferentiableAt ℝ (q j) z:=
    ((hqsm j).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hprodD (a b:I):D a (fun y=>r y*q b y) z=e a 1*q b z+r z*D a (q b) z := by
    rw [show D a (fun y=>r y*q b y) z=D a r z*q b z+r z*D a (q b) z from
      Coordinate.partialAlong_mul e hrd (hqd b) a,D_radius_coordinate]
  have hf (j a:I) (y:E):c.chartScaledFrame Γ y j a=
      if j=0 then T y*e 0 a else if j=1 then -r y*e 1 a
      else e j a+(r y*q j y)*e 1 a := by
    by_cases h0:j=0
    · subst j; simp [chartScaledFrame,T,r,G,Pi.smul_apply,smul_eq_mul]
    · by_cases h1:j=1
      · subst j; simp [chartScaledFrame,r,Pi.smul_apply,smul_eq_mul]
      · simp [chartScaledFrame,h0,h1,Pi.add_apply,Pi.smul_apply,smul_eq_mul,r,q,G]
        simp only [div_eq_mul_inv];ring
        exact Or.inl trivial
  have hfD (a j b:I):D a (fun y=>c.chartScaledFrame Γ y j b) z=
      if j=0 then D a T z*e 0 b else if j=1 then -(e a 1)*e 1 b
      else (e a 1*q j z+r z*D a (q j) z)*e 1 b := by
    by_cases h0:j=0
    · subst j
      change D a (fun y=>c.chartScaledFrame Γ y 0 b) z=D a T z*e 0 b
      rw [show (fun y=>c.chartScaledFrame Γ y 0 b)=(fun y=>T y*e 0 b) by funext y;simpa using hf 0 b y]
      rw [show D a (fun y=>T y*e 0 b) z=D a T z*e 0 b+T z*D a (fun _ :E=>e 0 b) z from
        Coordinate.partialAlong_mul e ((hTsm.contDiffAt (hW'.mem_nhds hz')).differentiableAt (by simp))
          (differentiableAt_const _) a,show D a (fun _ :E=>e 0 b) z=0 from Coordinate.partialAlong_const e a _ z]
      ring
    · by_cases h1:j=1
      · subst j
        simp only [h0,if_false,if_true]
        rw [show (fun y=>c.chartScaledFrame Γ y 1 b)=(fun y=> -r y*e 1 b) by funext y;simpa using hf 1 b y]
        have hn:DifferentiableAt ℝ (fun y=> -r y) z:=hrd.neg
        rw [show D a (fun y=> -r y*e 1 b) z=D a (fun y=> -r y) z*e 1 b+(-r z)*D a (fun _ :E=>e 1 b) z from
          Coordinate.partialAlong_mul e hn (differentiableAt_const _) a,
          show D a (fun _ :E=>e 1 b) z=0 from Coordinate.partialAlong_const e a _ z]
        have hdneg:D a (fun y=> -r y) z= -D a r z:=by
          unfold D Coordinate.partialAlong
          change fderiv ℝ (-r) z (e a)=_
          rw [hrd.hasFDerivAt.neg.fderiv]
          rfl
        rw [hdneg,D_radius_coordinate]
        ring
      · simp only [h0,h1,if_false]
        rw [show (fun y=>c.chartScaledFrame Γ y j b)=(fun y=>e j b+(r y*q j y)*e 1 b) by
          funext y; simpa only [h0,h1,if_false] using hf j b y]
        have hprod: DifferentiableAt ℝ (fun y=>r y*q j y) z:=hrd.mul (hqd j)
        rw [show D a (fun y=>e j b+r y*q j y*e 1 b) z=
          D a (fun _ :E=>e j b) z+D a (fun y=>r y*q j y*e 1 b) z from
          Coordinate.partialAlong_add e (differentiableAt_const _) (hprod.mul (differentiableAt_const _)) a,
          show D a (fun _ :E=>e j b) z=0 from Coordinate.partialAlong_const e a _ z]
        rw [show D a (fun y=>r y*q j y*e 1 b) z=D a (fun y=>r y*q j y) z*e 1 b+
          r z*q j z*D a (fun _ :E=>e 1 b) z from
          Coordinate.partialAlong_mul e hprod (differentiableAt_const _) a,
          show D a (fun _ :E=>e 1 b) z=0 from Coordinate.partialAlong_const e a _ z,hprodD]
        ring
  funext b
  change (∑ a:I,c.chartScaledFrame Γ z i a*D a (fun y=>c.chartScaledFrame Γ y j b) z)-
    (∑ a:I,c.chartScaledFrame Γ z j a*D a (fun y=>c.chartScaledFrame Γ y i b) z)=_
  simp_rw [hfD,hf]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,scaledStructure]
  simp_rw [hf]
  have hGv:=hGtime z hz
  have hGr:=hGrad z hz
  have hgn:=hG0 z hz
  change z 1≠0 at hr
  have hr':r z≠0:=hr
  fin_cases i <;> fin_cases j <;> fin_cases b <;>
    simp [Fin.sum_univ_five,e,Pi.single_apply,hTD,hqtime,hqrad,hGv,hGr,hf,T] <;>
    try rw [hqcomm] <;> try ring
  all_goals
    try dsimp only [q]
    field_simp [hr',hgn] <;> ring

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

