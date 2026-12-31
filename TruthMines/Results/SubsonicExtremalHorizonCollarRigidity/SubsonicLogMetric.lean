/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCoordinates
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonSubsonicUniformBoundChart
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.NoncommRing

/-!
# The genuine metric in signed logarithmic coordinates

The diagonal change between the coordinate basis and the scaled
cylindrical basis is explicit. The true pulled-back metric, determinant,
inverse and vacuum equation follow from the concrete normal-chart
coordinate map, on each signed side of the horizon.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

variable {S:HorizonShell4} (c:NormalChart4 S)

def logBasisScale (z:E) (i:I) : ℝ := if i=0 then Real.exp (z 1) else 1
def logBasisInvScale (z:E) (i:I) : ℝ := if i=0 then Real.exp (-z 1) else 1

lemma logBasisScale_mul_inv (z:E) (i:I) :
    logBasisScale z i*logBasisInvScale z i=1 := by
  by_cases h:i=0
  · simp [logBasisScale,logBasisInvScale,h,←Real.exp_add]
  · simp [logBasisScale,logBasisInvScale,h]

lemma logBasisInvScale_pos (z:E) (i:I) : 0<logBasisInvScale z i := by
  unfold logBasisInvScale
  split <;> positivity

/-- The actual logarithmic coordinate metric expressed through the
scaled Gram matrix. No limiting replacement is made. -/
def chartLogMetric (g:MetricField) (Γ:E4→ℝ) (sgn:ℝ) (z:E) : Matrix I I ℝ :=
  Matrix.diagonal (logBasisInvScale z) *
    c.chartScaledBlock g Γ (c.chartAffineFromLog Γ sgn z) *
    Matrix.diagonal (logBasisInvScale z)

theorem chartLogDomain_open {Γ:E4→ℝ} (hΓ:ContDiffOn ℝ ∞ Γ S.U_shell)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U)
    (hsub:radialCylinder U R⊆c.spacetimeDomain) :
    IsOpen (c.chartLogDomain Γ U R) := by
  let V:={z:E|radialScale 0 z∈U}
  have hV:IsOpen V:=chartLogGamma_open hU
  have hsm := (c.chartLogGamma_smooth hΓ hR hsub).continuousOn.mul
    (Real.continuous_exp.comp (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous.neg).continuousOn
  exact hsm.isOpen_inter_preimage hV isOpen_Iio

lemma chartScaledBlock_det {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) :
    (c.chartScaledBlock g Γ z).det =
      -(c.chartCalibration Γ z)^2*(c.angularMetric g z).det := by
  unfold chartScaledBlock
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,gncBlockMat5_det]
  simp [Fin.prod_univ_five]
  ring

lemma chartScaledBlock_det_neg {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) :
    (c.chartScaledBlock g Γ z).det<0 := by
  rw [c.chartScaledBlock_det hg hsub hz]
  have hQ:0<(c.angularMetric g z).det :=
    (c.angularMetric_posDef hg.toGaussianNullVacuumData4 (hsub hz)).det_pos
  have hΓ:=c.chartCalibration_pos hg hsub hz
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hΓ)) hQ

lemma chartLogMetric_det (g:MetricField) (Γ:E4→ℝ) (sgn:ℝ) (z:E) :
    (c.chartLogMetric g Γ sgn z).det=
      Real.exp (-2*z 1)*(c.chartScaledBlock g Γ (c.chartAffineFromLog Γ sgn z)).det := by
  unfold chartLogMetric
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  simp [Fin.prod_univ_five,logBasisInvScale]
  rw [show -(2*z 1)= -z 1+ -z 1 by ring,Real.exp_add]
  ring

lemma chartLogMetric_det_neg {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    (c.chartLogMetric g Γ sgn z).det<0 := by
  rw [c.chartLogMetric_det]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (c.chartScaledBlock_det_neg hg hsub
    (c.chartAffineFromLog_maps hg hR hsub htrans hs hz))

lemma chartLogMetric_smooth {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (i j:I) :
    ContDiffOn ℝ ∞ (fun z=>c.chartLogMetric g Γ sgn z i j) (c.chartLogDomain Γ U R) := by
  have hF:ContDiffOn ℝ ∞ (c.chartAffineFromLog Γ sgn) (c.chartLogDomain Γ U R) :=
    (c.chartAffineFromLog_smooth hg.smooth_Γ hR hsub sgn).mono (fun _ hz=>hz.1)
  have hC:ContDiffOn ℝ ∞ (fun z=>c.chartScaledBlock g Γ (c.chartAffineFromLog Γ sgn z) i j) (c.chartLogDomain Γ U R) := (c.chartScaledBlock_smooth hg hU hsub i j).comp hF
    (fun _ hz=>c.chartAffineFromLog_maps hg hR hsub htrans hs hz)
  have hd (i:I) : ContDiff ℝ ∞ (fun z:E=>logBasisInvScale z i) := by
    by_cases hi:i=0
    · subst i
      change ContDiff ℝ ∞ (fun z:E=>Real.exp (-z 1))
      exact Real.contDiff_exp.comp ((ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.neg)
    · simpa only [logBasisInvScale,hi,if_false] using (contDiff_const : ContDiff ℝ ∞ (fun _ :E=>(1:ℝ)))
  simpa only [chartLogMetric,Matrix.diagonal_mul,Matrix.mul_diagonal] using
    ((hd i).contDiffOn.mul hC).mul (hd j).contDiffOn

/-- Exact inverse in the cylindrical scaled basis. -/
lemma chartLogMetric_inverse {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    (c.chartLogMetric g Γ sgn z)⁻¹=
      Matrix.diagonal (logBasisScale z)*
        (c.chartScaledBlock g Γ (c.chartAffineFromLog Γ sgn z))⁻¹*
        Matrix.diagonal (logBasisScale z) := by
  let A:=Matrix.diagonal (logBasisInvScale z)
  let B:=Matrix.diagonal (logBasisScale z)
  let M:=c.chartScaledBlock g Γ (c.chartAffineFromLog Γ sgn z)
  have hM:M.det≠0:=(c.chartScaledBlock_det_neg hg hsub
    (c.chartAffineFromLog_maps hg hR hsub htrans hs hz)).ne
  have hAB:A*B=1 := by
    unfold A B
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_comm (logBasisInvScale z _) _,logBasisScale_mul_inv,Matrix.diagonal_one]
  have hBA:B*A=1 := by
    unfold A B
    rw [Matrix.diagonal_mul_diagonal]
    simp only [logBasisScale_mul_inv,Matrix.diagonal_one]
  apply Matrix.inv_eq_right_inv
  change A*M*A*(B*M⁻¹*B)=1
  calc
    _= A*M*(A*B)*M⁻¹*B := by noncomm_ring
    _= A*(M*M⁻¹)*B := by rw [hAB,mul_one]; noncomm_ring
    _=1 := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),mul_one,hAB]

/-- The scaled expression equals the actual pullback by the true
logarithmic-coordinate map. -/
theorem chartLogMetric_pullback {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    let J:=Coordinate.jacobian e (fun i=>ContinuousLinearMap.proj i)
      (c.chartAffineFromLog Γ sgn) z
    c.chartLogMetric g Γ sgn z=Jᵀ*c.metric g (c.chartAffineFromLog Γ sgn z)*J := by
  intro J
  let w:=c.chartAffineFromLog Γ sgn z
  have hw:=c.chartAffineFromLog_maps hg hR hsub htrans hs hz
  have hΓ:=c.chartLogDomain_gamma_pos hg hR hsub hz
  have hs0:sgn≠0 := by rcases hs with rfl|rfl <;> norm_num
  have hr:w 1≠0 := by
    unfold w
    rw [c.chartAffineFromLog_radial]
    exact mul_ne_zero (mul_ne_zero hs0 hΓ.ne') (Real.exp_pos _).ne'
  have hf : DifferentiableAt ℝ (c.chartAffineFromLog Γ sgn) z :=
    ((c.chartAffineFromLog_smooth hg.smooth_Γ hR hsub sgn).contDiffAt
      ((chartLogGamma_open hU).mem_nhds hz.1)).differentiableAt (by simp)
  have hJ (a i:I) : J a i=fderiv ℝ (c.chartAffineFromLog Γ sgn) z (e i) a := by
    unfold J Coordinate.jacobian Coordinate.partialAlong
    change fderiv ℝ ((ContinuousLinearMap.proj a:E→L[ℝ]ℝ) ∘ c.chartAffineFromLog Γ sgn) z (e i)=_
    rw [fderiv_comp z (ContinuousLinearMap.proj a:E→L[ℝ]ℝ).differentiableAt hf,
      ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  have hframe (i:I) : fderiv ℝ (c.chartAffineFromLog Γ sgn) z (e i)=
      logBasisInvScale z i • c.chartScaledFrame Γ w i := by
    have h:=c.chartAffineFromLog_frame hg hR hU hsub htrans hs hz i
    change fderiv ℝ (c.chartAffineFromLog Γ sgn) z (logBasisScale z i • e i)=_ at h
    rw [map_smul] at h
    rw [←h,smul_smul,mul_comm (logBasisInvScale z i),logBasisScale_mul_inv,one_smul]
  ext i j
  rw [Coordinate.pullback_entry]
  simp_rw [hJ]
  change (c.chartLogMetric g Γ sgn z) i j=
    form (c.metric g w) (fderiv ℝ (c.chartAffineFromLog Γ sgn) z (e i))
      (fderiv ℝ (c.chartAffineFromLog Γ sgn) z (e j))
  rw [hframe i,hframe j,form_smul_left,form_symm (c.metric_symmetric hg.toGaussianNullVacuumData4 (hsub hw)),
    form_smul_left,form_symm (c.metric_symmetric hg.toGaussianNullVacuumData4 (hsub hw)),
    ←c.chartScaledBlock_is_gram hg hU hsub hw hr]
  simp only [chartLogMetric,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem chartLogMetric_vacuum {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) (i j:I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (c.chartLogMetric g Γ sgn))) z i j=0 := by
  let π:I→E→L[ℝ]ℝ:=fun i=>ContinuousLinearMap.proj i
  have hframe:∀ u:E,u=∑ a:I,π a u • e a:=fun u=>(sum_e u).symm
  have hg' := hg.toGaussianNullVacuumData4
  have hm:MapsTo (c.chartAffineFromLog Γ sgn) (c.chartLogDomain Γ U R) c.spacetimeDomain :=
    fun x hx=>hsub (c.chartAffineFromLog_maps hg hR hsub htrans hs hx)
  have hF := (c.chartAffineFromLog_smooth hg.smooth_Γ hR hsub sgn).mono
    (show c.chartLogDomain Γ U R⊆{x:E|radialScale 0 x∈U} from fun _ hx=>hx.1)
  have h:=Coordinate.ricci_pullback e π hframe
    (c.chartLogDomain_open hg.smooth_Γ hR hU hsub) c.spacetimeDomain_open hF hm
    (c.metric_smooth hg') (fun _ hx=>c.metric_symmetric hg' hx)
    (c.chartLogMetric_smooth hg hR hU hsub htrans hs)
    (fun _ hx=>c.chartLogMetric_pullback hg hR hU hsub htrans hs hx)
    (fun _ hx=>(c.chartLogMetric_det_neg hg hR hsub htrans hs hx).ne)
    (fun _ hx=>c.metric_det_ne_zero hg' hx) hz i j
  change Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (c.chartLogMetric g Γ sgn))) z i j=_ at h
  rw [h]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  have hv:=c.metric_vacuum hg' (hm hz) a b
  change Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (c.metric g)))
    (c.chartAffineFromLog Γ sgn z) a b=0 at hv
  change Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (c.metric g)))
    (c.chartAffineFromLog Γ sgn z) a b * _ * _=0
  rw [hv]
  ring


end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
