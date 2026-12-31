/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularParallelComponents
public import TruthMines.Core.Analysis.MatrixSmoothness.Basic

/-!
# The regular frame change is invertible across the horizon

The off-horizon boosted frame change has a proved smooth extension.
Its entire Gram identity extends by continuity, with the true
nondegenerate reference Gram at the horizon. This proves
nonsingularity of the smooth extension and its inverse rather than
postulating uniform control of an inverse coefficient array.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S:HorizonShell4} (c:NormalChart4 S)

lemma scaledCoordinateComponents_reconstruct (Γ:E4→ℝ) {z:E}
    (hr:z 1≠0) (hΓ:c.chartCalibration Γ z≠0) (w:E) :
    (∑ j:I,c.scaledCoordinateComponents Γ z w j • c.chartScaledFrame Γ z j)=w := by
  funext i
  fin_cases i <;>
    simp [scaledCoordinateComponents,chartScaledFrame,Fin.sum_univ_five,
      Fin.sum_univ_three,angularIndex,e,Pi.single_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp [hr,hΓ] <;> ring

def regularParallelBasis (Γ:E4→ℝ) (F:E→FrameColumns) (z:E) : Matrix I I ℝ :=
  fun j i=>c.regularParallelComponents Γ F z i j

theorem regularParallelBasis_smooth {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:ContDiffOn ℝ ∞ F (radialCylinder U R)) (j i:I) :
    ContDiffOn ℝ ∞ (fun z=>c.regularParallelBasis Γ F z j i) (radialCylinder U R) :=
  c.regularParallelComponents_smooth hg hU hsub hF i j

/-- A smooth identity holding at all nonzero radii of an open
cylinder also holds at its actual radius-zero points. -/
lemma radialCylinder_eq_of_punctured {U:Set E} {R:ℝ}
    (hU:IsOpen U) {f g:E→ℝ}
    (hf:ContinuousOn f (radialCylinder U R)) (hg:ContinuousOn g (radialCylinder U R))
    (he:∀ z∈radialCylinder U R,z 1≠0→f z=g z) {z:E}
    (hz:z∈radialCylinder U R) : f z=g z := by
  by_cases hr:z 1=0
  · have hOpen:=radialCylinder_open hU R
    have hline : Continuous (fun t:ℝ=>z+t • e 1) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ),z+t • e 1∈radialCylinder U R :=
      hline.continuousAt.tendsto.eventually (by simpa using hOpen.mem_nhds hz)
    have hne : ∀ᶠ t in 𝓝[≠] (0:ℝ),t≠0 := self_mem_nhdsWithin
    have hev : ∀ᶠ t in 𝓝[≠] (0:ℝ),f (z+t • e 1)=g (z+t • e 1) := by
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,hne] with t ht ht0
      exact he _ ht (by simpa [hr,e] using ht0)
    have hline' : Tendsto (fun t:ℝ=>z+t • e 1) (𝓝 0) (𝓝 z) := by
      simpa only [zero_smul,add_zero] using (hline.continuousAt (x:=0)).tendsto
    have hf' : Tendsto (fun t:ℝ=>f (z+t • e 1)) (𝓝[≠] 0) (𝓝 (f z)) :=
      ((hf.continuousAt (hOpen.mem_nhds hz)).tendsto.comp hline').mono_left
        nhdsWithin_le_nhds
    have hg' : Tendsto (fun t:ℝ=>g (z+t • e 1)) (𝓝[≠] 0) (𝓝 (g z)) :=
      ((hg.continuousAt (hOpen.mem_nhds hz)).tendsto.comp hline').mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique hf' (hg'.congr' (hev.mono fun _ h=>h.symm))
  · exact he z hz hr

/-- Full Gram preservation implies invertibility of the smooth
coefficient extension, also at axes and at radius zero. The
hypotheses of this internal lemma are the actual Gram identity and
the genuine reference frame determinant. -/
theorem regularParallelBasis_det_ne_zero
    {U:Set E} {R:ℝ} (hU:IsOpen U)
    {P G M:MetricField}
    (hP:∀ i j,ContinuousOn (fun z=>P z i j) (radialCylinder U R))
    (hG:∀ i j,ContinuousOn (fun z=>G z i j) (radialCylinder U R))
    (hM:∀ i j,ContinuousOn (fun z=>M z i j) (radialCylinder U R))
    (hdM:∀ z∈radialCylinder U R,(M z).det≠0)
    (hGram:∀ z∈radialCylinder U R,z 1≠0→(P z).transpose*G z*P z=M z)
    {z:E} (hz:z∈radialCylinder U R) :
    (P z).det≠0 := by
  have he:(P z).transpose*G z*P z=M z := by
    ext i j
    apply radialCylinder_eq_of_punctured hU (f:=fun y=>((P y)ᵀ*G y*P y) i j) (g:=fun y=>M y i j)
    · simp only [Matrix.mul_apply,Matrix.transpose_apply]
      exact continuousOn_finset_sum univ fun a _=>
        (continuousOn_finset_sum univ fun b _=>(hP b i).mul (hG b a)).mul (hP a j)
    · exact hM i j
    · intro y hy hr
      exact congrFun (congrFun (hGram y hy hr) i) j
    · exact hz
  intro hd
  have he':=congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hd,zero_mul,zero_mul] at he'
  exact hdM z hz he'.symm

lemma regularMatrix_inverse_smooth {U:Set E} (hU:IsOpen U) {P:MetricField}
    (hP:∀ i j,ContDiffOn ℝ ∞ (fun z=>P z i j) U)
    (hdP:∀ z∈U,(P z).det≠0) (i j:I) :
    ContDiffOn ℝ ∞ (fun z=>(P z)⁻¹ i j) U := by
  intro z hz
  exact (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
    (fun i j=>(hP i j).contDiffAt (hU.mem_nhds hz)) (hdP z hz) i j).contDiffWithinAt

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
