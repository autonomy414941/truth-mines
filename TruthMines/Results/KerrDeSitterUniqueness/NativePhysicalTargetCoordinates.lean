/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetSemilinearEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorConductivity2D
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

/-! # Actual physical target, in Euclidean coordinates

The fixed physical anisotropy is removed by the genuine horizon
coordinate map and the existing Euclidean plane map. The coordinate
partials and the Mathlib Laplacian then agree with the native
first- and second-order target operators. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- The actual normalized orbit point in the physical interior
Euclidean coordinates. -/
def physicalTargetPoint (S : Space) (z : E₂) : OrbitPlane :=
  horizonOrbit S false (euclideanPlane z)

theorem physicalTargetPoint_smooth (S : Space) :
    ContDiff ℝ ∞ (physicalTargetPoint S) :=
  (horizonOrbit_smooth S false).comp euclideanPlane.contDiff

theorem physicalTargetPoint_mem_exterior (S : Space) {z : E₂} (hz : z ∈ interiorDomain2 S) :
    physicalTargetPoint S z ∈ Exterior := by
  have h : euclideanPlane z ∈ Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi := hz
  change ((euclideanPlane z).1/S.μ,(euclideanPlane z).2) ∈ Exterior
  exact ⟨⟨div_pos h.1.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [h.1.2])⟩,h.2⟩

/-- Pull a native scalar field to physical Euclidean space. -/
def physicalTargetScalar (S : Space) (f : OrbitPlane → ℝ) (z : E₂) : ℝ :=
  f (physicalTargetPoint S z)

theorem physicalTargetScalar_smoothOn (S : Space) (f : OrbitPlane → ℝ)
    (hf : ContDiffOn ℝ ∞ f Exterior) :
    ContDiffOn ℝ ∞ (physicalTargetScalar S f) (interiorDomain2 S) :=
  hf.comp (physicalTargetPoint_smooth S).contDiffOn (fun _ hz ↦ physicalTargetPoint_mem_exterior S hz)

theorem physicalTargetScalar_partial (S : Space) {f : OrbitPlane → ℝ} {z : E₂}
    (hf : DifferentiableAt ℝ f (physicalTargetPoint S z)) (i : Fin 2) :
    partialDeriv i (physicalTargetScalar S f) z = d S.μ i f (physicalTargetPoint S z) := by
  have hfd : DifferentiableAt ℝ (f∘horizonOrbit S false) (euclideanPlane z) :=
    (hf.hasFDerivAt.comp (euclideanPlane z) (horizonOrbit_hasFDerivAt S false _)).differentiableAt
  change partialDeriv i ((f∘horizonOrbit S false)∘euclideanPlane) z = _
  rw [plane_partial hfd i,horizonOrbitD S false i hf]
  have h01 : i = 0 ∨ i = 1 := by omega
  rcases h01 with rfl | rfl
  · change S.μ⁻¹ * fderiv ℝ f (physicalTargetPoint S z) (planarBasis 0) =
      fderiv ℝ f (physicalTargetPoint S z) ((S.μ⁻¹,0):OrbitPlane)
    rw [show ((S.μ⁻¹,0):OrbitPlane) = S.μ⁻¹ • planarBasis 0 by ext <;> simp [planarBasis],
      map_smul,smul_eq_mul]
  · change (1:ℝ) * fderiv ℝ f (physicalTargetPoint S z) (planarBasis 1) =
      fderiv ℝ f (physicalTargetPoint S z) (planarBasis 1)
    exact one_mul _

theorem physicalTargetScalar_partial_partial (S : Space) (f : OrbitPlane → ℝ)
    (hf : ContDiffOn ℝ ∞ f Exterior) {z : E₂} (hz : z ∈ interiorDomain2 S) (i : Fin 2) :
    partialDeriv i (partialDeriv i (physicalTargetScalar S f)) z =
      d S.μ i (d S.μ i f) (physicalTargetPoint S z) := by
  have hO : IsOpen Exterior := isOpen_Ioo.prod isOpen_Ioo
  have he : partialDeriv i (physicalTargetScalar S f) =ᶠ[𝓝 z]
      physicalTargetScalar S (d S.μ i f) := by
    filter_upwards [(interiorDomain2_open S).mem_nhds hz] with w hw
    have hfd := hf.contDiffAt (hO.mem_nhds (physicalTargetPoint_mem_exterior S hw))
    exact physicalTargetScalar_partial S (hfd.differentiableAt (by simp)) i
  have hfs := hf.contDiffAt (hO.mem_nhds (physicalTargetPoint_mem_exterior S hz))
  have hds := d_smoothAt S.μ i hfs
  unfold partialDeriv at *
  rw [he.fderiv_eq]
  exact physicalTargetScalar_partial S (hds.differentiableAt (by simp)) i

/-- The genuine Euclidean Laplacian is the sum of the two second
standard coordinate derivatives for smooth real scalar fields. -/
theorem euclidean_laplacian_eq_partial_sum {f : E₂ → ℝ} {z : E₂}
    (hf : ContDiffAt ℝ ∞ f z) :
    Δ f z = ∑ i : Fin 2, partialDeriv i (partialDeriv i f) z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z := (hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
  unfold partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const (stdBasis i))]
  simp [ContinuousLinearMap.flip_apply]

/-- No formal partial-derivative proxy: the Mathlib Euclidean
Laplacian is the native anisotropic target Laplacian under the
actual physical coordinate map. -/
theorem physicalTargetScalar_laplacian (S : Space) (f : OrbitPlane → ℝ)
    (hf : ContDiffOn ℝ ∞ f Exterior) {z : E₂} (hz : z ∈ interiorDomain2 S) :
    Δ (physicalTargetScalar S f) z = laplacian S.μ f (physicalTargetPoint S z) := by
  rw [euclidean_laplacian_eq_partial_sum
    ((physicalTargetScalar_smoothOn S f hf).contDiffAt ((interiorDomain2_open S).mem_nhds hz))]
  unfold laplacian divergence
  exact Finset.sum_congr rfl fun i _ ↦ physicalTargetScalar_partial_partial S f hf hz i

/-- The four actual scalar coordinate fields in their physical order. -/
def targetComponent (A : TargetBackground) (j : Fin 4) : OrbitPlane → ℝ :=
  ![A.ρ,A.p,A.q,A.Y] j

theorem actualTargetComponent_smoothOn (S : Space) (T : GlobalTwist S) (j : Fin 4) :
    ContDiffOn ℝ ∞ (targetComponent (actualTargetBackground S T) j) Exterior := by
  fin_cases j
  · exact (nativeRegularFields S T).rho_smooth.contDiffOn
  · exact (nativeRegularFields S T).logAxial_smoothOn
  · exact (nativeRegularFields S T).conformalLogField_smoothOn
  · exact T.smooth.contDiffOn

/-- The canonical coordinate packing CLM into Euclidean four-space. -/
def packTarget : (Fin 4 → ℝ) →L[ℝ] E₄ :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap.toContinuousLinearMap

theorem packTarget_apply (v : Fin 4 → ℝ) (j : Fin 4) : packTarget v j = v j := rfl

/-- The actual native (ρ,p,q,Y) as a genuine Euclidean vector field. -/
def actualPhysicalTarget (S : Space) (T : GlobalTwist S) (z : E₂) : E₄ :=
  packTarget (fun j ↦ physicalTargetScalar S (targetComponent (actualTargetBackground S T) j) z)

theorem actualPhysicalTarget_apply (S : Space) (T : GlobalTwist S) (z : E₂) (j : Fin 4) :
    actualPhysicalTarget S T z j =
      physicalTargetScalar S (targetComponent (actualTargetBackground S T) j) z := rfl

/-- Literal four-coordinate formula of the actual target. -/
theorem actualPhysicalTarget_eq (S : Space) (T : GlobalTwist S) (z : E₂) :
    actualPhysicalTarget S T z = WithLp.toLp 2
      ![(actualTargetBackground S T).ρ (physicalTargetPoint S z),
        (actualTargetBackground S T).p (physicalTargetPoint S z),
        (actualTargetBackground S T).q (physicalTargetPoint S z),
        (actualTargetBackground S T).Y (physicalTargetPoint S z)] := by
  ext j
  fin_cases j <;> rfl

theorem actualPhysicalTarget_smoothOn (S : Space) (T : GlobalTwist S) :
    ContDiffOn ℝ ∞ (actualPhysicalTarget S T) (interiorDomain2 S) := by
  have H : ContDiffOn ℝ ∞ (fun z j ↦ physicalTargetScalar S
      (targetComponent (actualTargetBackground S T) j) z) (interiorDomain2 S) :=
    contDiffOn_pi.mpr fun j ↦ physicalTargetScalar_smoothOn S _ (actualTargetComponent_smoothOn S T j)
  exact packTarget.contDiff.comp_contDiffOn H

theorem actualPhysicalTarget_rho_pos (S : Space) (T : GlobalTwist S)
    {z : E₂} (hz : z ∈ interiorDomain2 S) : 0 < actualPhysicalTarget S T z 0 := by
  change 0 < (nativeRegularFields S T).rho (physicalTargetPoint S z)
  rw [nativeRegularFields_rho]
  exact mul_pos (U_pos S (physicalTargetPoint_mem_exterior S hz)) (V_pos S (physicalTargetPoint_mem_exterior S hz))

/-- Each actual component's derivative is obtained by projecting
the derivative of the full Euclidean target field. -/
theorem actualPhysicalTarget_fderiv_coord (S : Space) (T : GlobalTwist S)
    {z : E₂} (hz : z ∈ interiorDomain2 S) (i : Fin 2) (j : Fin 4) :
    (fderiv ℝ (actualPhysicalTarget S T) z (stdBasis i)) j =
      d S.μ i (targetComponent (actualTargetBackground S T) j) (physicalTargetPoint S z) := by
  let u := actualPhysicalTarget S T
  let l := EuclideanSpace.proj (𝕜:=ℝ) j
  have hu := ((actualPhysicalTarget_smoothOn S T).contDiffAt ((interiorDomain2_open S).mem_nhds hz)).differentiableAt (by simp)
  have hD := (l.hasFDerivAt.comp z hu.hasFDerivAt).fderiv
  have hcomp : l∘u = physicalTargetScalar S (targetComponent (actualTargetBackground S T) j) := rfl
  have hO : IsOpen Exterior := isOpen_Ioo.prod isOpen_Ioo
  have hs := (actualTargetComponent_smoothOn S T j).contDiffAt
    (hO.mem_nhds (physicalTargetPoint_mem_exterior S hz))
  have H := physicalTargetScalar_partial S (hs.differentiableAt (by simp)) i
  unfold partialDeriv at H
  rw [← hcomp,hD,ContinuousLinearMap.comp_apply] at H
  exact H

/-- Project the true vector Laplacian to any of the four scalar
native target Laplacians. -/
theorem actualPhysicalTarget_laplacian_coord (S : Space) (T : GlobalTwist S)
    {z : E₂} (hz : z ∈ interiorDomain2 S) (j : Fin 4) :
    (Δ (actualPhysicalTarget S T) z) j =
      laplacian S.μ (targetComponent (actualTargetBackground S T) j) (physicalTargetPoint S z) := by
  let u := actualPhysicalTarget S T
  let l := EuclideanSpace.proj (𝕜:=ℝ) j
  have hu : ContDiffAt ℝ 2 u z :=
    ((actualPhysicalTarget_smoothOn S T).contDiffAt ((interiorDomain2_open S).mem_nhds hz)).of_le (by simp)
  have H := hu.laplacian_CLM_comp_left (l:=l)
  have hcomp : l∘u = physicalTargetScalar S (targetComponent (actualTargetBackground S T) j) := rfl
  rw [hcomp,physicalTargetScalar_laplacian S _ (actualTargetComponent_smoothOn S T j) hz] at H
  exact H.symm

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
