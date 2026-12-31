/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularFrameInverse
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicBoostedRadialGauge
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogMetric
import Mathlib.Tactic.NoncommRing

/-!
# The regular transported frame and its actual Gram

All frame changes are built from the affine parallel ODE. The
boosted frame has precisely the fixed null-angular reference
Gram, with time-radius pairing Γ. The smooth matrix expressing it
in the coordinate cylindrical frame has nonzero determinant even
at zero affine radius, so the inverse is truly a regular
coefficient field.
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

def scaledFrameMatrix (Γ:E4→ℝ) (z:E) : Matrix I I ℝ :=
  fun a i=>c.chartScaledFrame Γ z i a

def regularReferenceGram (g:MetricField) (Γ:E4→ℝ) (z:E) : Matrix I I ℝ :=
  let d:I→ℝ:=fun i=>if i=1 then c.chartCalibration Γ z else 1
  Matrix.diagonal d * gncBlockMat5 0 0 (c.angularMetric g (radialScale 0 z))*Matrix.diagonal d

lemma scaledFrameMatrix_gram {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) :
    (c.scaledFrameMatrix Γ z)ᵀ*c.metric g z*c.scaledFrameMatrix Γ z=
      c.chartScaledBlock g Γ z := by
  ext i j
  rw [Coordinate.pullback_entry]
  exact (c.chartScaledBlock_is_gram hg hU hsub hz hr i j).symm

lemma boostedParallelFrame_factor {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:ContDiffOn ℝ ∞ F (radialCylinder U R))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) :
    c.boostedParallelFrame Γ F z=c.scaledFrameMatrix Γ z*c.regularParallelBasis Γ F z := by
  ext a i
  have h:=congrFun (c.scaledCoordinateComponents_reconstruct Γ hr
    (c.chartCalibration_pos hg hsub hz).ne' (c.parallelScale Γ z i • F z i)) a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simp only [boostedParallelFrame,scaledFrameMatrix,regularParallelBasis,Matrix.mul_apply,
    c.regularParallelComponents_eq hg hU hsub hF h0 h1 hz hr]
  rw [←h]
  exact Finset.sum_congr rfl fun j _=>mul_comm _ _

lemma regularReferenceGram_det {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) :
    (c.regularReferenceGram g Γ z).det≠0 := by
  have hG:0<c.chartCalibration Γ z:=c.chartCalibration_pos hg hsub hz
  have hQ:0<(c.angularMetric g (radialScale 0 z)).det :=
    (c.angularMetric_posDef hg.toGaussianNullVacuumData4
      (hsub (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩))).det_pos
  unfold regularReferenceGram
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,gncBlockMat5_det]
  simp only [Fin.prod_univ_five,show (0:I)≠1 by decide,show (2:I)≠1 by decide,
    show (3:I)≠1 by decide,show (4:I)≠1 by decide,if_true,if_false,one_mul,mul_one]
  exact mul_ne_zero (mul_ne_zero hG.ne' (neg_ne_zero.mpr hQ.ne')) hG.ne'

lemma regularReferenceGram_smooth {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hsub:radialCylinder U R⊆c.spacetimeDomain) (i j:I) :
    ContDiffOn ℝ ∞ (fun z=>c.regularReferenceGram g Γ z i j) (radialCylinder U R) := by
  have hG:=c.chartCalibration_smooth hg.smooth_Γ hsub
  have hs:ContDiff ℝ ∞ (radialScale 0:E→E):=
    radialScale_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hQ (a b:Fin 3):ContDiffOn ℝ ∞ (fun z=>c.angularMetric g (radialScale 0 z) a b)
      (radialCylinder U R) :=
    (c.metric_smooth hg.toGaussianNullVacuumData4 (angularIndex a) (angularIndex b)).comp
      hs.contDiffOn (fun _ hz=>hsub (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩))
  fin_cases i <;> fin_cases j <;>
    simp [regularReferenceGram,Matrix.diagonal_mul,Matrix.mul_diagonal,gncBlockMat5] <;>
    first | exact hG | exact hQ _ _ | exact contDiffOn_const

/-- The full boosted Gram follows from the genuine transported
affine frame; the two boost factors cancel in its null pair. -/
theorem boostedParallelFrame_gram {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:ℝ→E→FrameColumns}
    (hinit:∀ y∈U,F 0 y=e)
    (hdom:∀ r∈Ioo (-R) R,∀ y∈U,y+r •e 1∈c.spacetimeDomain)
    (hder:∀ r∈Ioo (-R) R,∀ y∈U,∀ i a:I,
      HasDerivAt (fun s=>F s y i a) (-∑ b:I,c.Γc g (y+r • e 1) a 1 b*F r y i b) r)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) :
    (c.boostedParallelFrame Γ (liftedRadialFrame F) z)ᵀ*c.metric g z*
      c.boostedParallelFrame Γ (liftedRadialFrame F) z=c.regularReferenceGram g Γ z := by
  let y:=radialScale 0 z
  let A:Matrix I I ℝ:=F (z 1) y
  let σ:=Matrix.diagonal (c.parallelScale Γ z)
  have hy:y∈U:=hz.1
  have hz0:y+z 1 • e 1=z:=radialScale_add_self z
  have hw:=abs_lt.mp hz.2
  have hGram:=c.radialParallel_gram hg.toGaussianNullVacuumData4 hR
    (fun r hr=>hdom r hr y hy) (fun r hr=>hder r hr y hy) (hinit y hy) hw
  change A*c.metric g (y+z 1•e 1)*Aᵀ=c.metric g y at hGram
  rw [hz0] at hGram
  have hB:c.boostedParallelFrame Γ (liftedRadialFrame F) z=Aᵀ*σ := by
    ext a i
    simp [boostedParallelFrame,liftedRadialFrame,A,y,σ,Matrix.mul_diagonal,mul_comm]
    exact Or.inl rfl
  have hσ:σᵀ=σ:=Matrix.diagonal_transpose _
  rw [hB,Matrix.transpose_mul,hσ,Matrix.transpose_transpose]
  calc
    _=σ*(A*c.metric g z*Aᵀ)*σ := by noncomm_ring
    _=σ*c.metric g y*σ := by rw [hGram]
    _=_ := by
      have hyD:y∈c.spacetimeDomain:=hsub (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩)
      have hy0:y 1=0:=by simp [y]
      have he : c.metric g y=gncBlockMat5 0 0 (c.angularMetric g y) := by
        rw [c.metric_eq_GN hg.toGaussianNullVacuumData4 hyD,
          c.metric_horizon_time_time hg.toGaussianNullVacuumData4 hyD hy0]
        congr 1
        funext a
        exact c.metric_horizon_time_angular hg.toGaussianNullVacuumData4 hyD hy0 a
      rw [he]
      have hΓ:0<c.chartCalibration Γ z:=c.chartCalibration_pos hg hsub hz
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [σ,parallelScale,regularReferenceGram,Matrix.diagonal_mul,Matrix.mul_diagonal,
          gncBlockMat5,y,hr,hΓ.ne'] <;>
        try field_simp [hr,hΓ.ne'] <;> ring

/-- The smooth regular frame coefficients and their inverse are
nondegenerate at every point of the full affine cylinder. -/
theorem actualRegularParallelBasis_det {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:ℝ→E→FrameColumns}
    (hF:ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-R) R×ˢ U))
    (hinit:∀ y∈U,F 0 y=e)
    (hdom:∀ r∈Ioo (-R) R,∀ y∈U,y+r •e 1∈c.spacetimeDomain)
    (hder:∀ r∈Ioo (-R) R,∀ y∈U,∀ i a:I,
      HasDerivAt (fun s=>F s y i a) (-∑ b:I,c.Γc g (y+r • e 1) a 1 b*F r y i b) r)
    {z:E} (hz:z∈radialCylinder U R) :
    (c.regularParallelBasis Γ (liftedRadialFrame F) z).det≠0 := by
  let P:=c.regularParallelBasis Γ (liftedRadialFrame F)
  let G:=c.chartScaledBlock g Γ
  let M:=c.regularReferenceGram g Γ
  have hFs:=liftedRadialFrame_smooth hF
  have h0:∀ z∈radialCylinder U R,z 1=0→liftedRadialFrame F z=e :=
    fun z hz hr=>liftedRadialFrame_horizon hinit hz hr
  have h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>liftedRadialFrame F y 0 1) z=0 :=
    fun z hz hr=>c.liftedRadialFrame_time_radial_zero hg.toGaussianNullVacuumData4 hU hsub hF hinit hder hz hr
  apply regularParallelBasis_det_ne_zero hU
    (fun i j=>(c.regularParallelBasis_smooth hg hU hsub hFs i j).continuousOn)
    (fun i j=>(c.chartScaledBlock_smooth hg hU hsub i j).continuousOn)
    (fun i j=>(c.regularReferenceGram_smooth hg hsub i j).continuousOn)
    (fun z hz=>c.regularReferenceGram_det hg hsub hz) _ hz
  intro x hx hr
  have hB:=c.boostedParallelFrame_factor hg hU hsub hFs h0 h1 hx hr
  have hM:=c.boostedParallelFrame_gram hg hR hsub hinit hdom hder hx hr
  rw [hB,Matrix.transpose_mul] at hM
  change _*c.chartScaledBlock g Γ x*_ = c.regularReferenceGram g Γ x
  rw [←c.scaledFrameMatrix_gram hg hU hsub hx hr]
  calc
    _=(c.scaledFrameMatrix Γ x*c.regularParallelBasis Γ (liftedRadialFrame F) x)ᵀ*
      c.metric g x*(c.scaledFrameMatrix Γ x*c.regularParallelBasis Γ (liftedRadialFrame F) x) := by
        rw [Matrix.transpose_mul];noncomm_ring
    _=_ := by rw [Matrix.transpose_mul];exact hM

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
