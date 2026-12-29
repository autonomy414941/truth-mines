/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.MyersPerryRigidity.Continuation
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWaveSource5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportPhysical5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFlatTensors5

/-! Direct applications of the already verified dimension-five IK system.
The metric is always the coordinate pullback of the actual vacuum input.
No analytic continuation or flatness theorem is presumed here. -/
@[expose] public noncomputable section
open Set Matrix
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.TensorPull5
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKTransportExpr5
open scoped ContDiff
namespace TruthMines.Results.MyersPerryRigidity

variable {g : MetricField} {U : Set E} {S : Set Vec5} {Z L : VecField5} {A : Sym2Field5}

/-- The full 625-component curvature wave equation, in an actual
invertible frame. It uses the previously verified contraction RHS. -/
theorem Gauge.wave (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A)
    (F : Matrix I I ℝ) (hF : F.det ≠ 0) {x : Vec5} (hx : x ∈ S) :
    let m := g ∘ coords
    frameTensor F (nativeTensorWave5 m (ikTensorField13_5 (ikModifiedCurvature5 m Z A)) x) =
      ikFrameWaveRHS5 (transformIKFrameWaveData5 F (nativeIKFrameWaveData5 m Z A x)) :=
  nativeIKFrameWave_eq5 F hF h.toIK d.openSet hs d.field d.auxiliary d.skew hx

/-- All six geodesic transport equations in the same frame. The scalar
weight is arbitrary; taking the constant one recovers unweighted transport.
Its true directional derivative is included, not a new premise. -/
theorem Gauge.transport (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A)
    {n : ℕ} (q : IKTransportEquation5 n) (F : Matrix I I ℝ) (hF : F.det ≠ 0)
    (w : Vec5 → ℝ) {x : Vec5} (hx : x ∈ S) (hw : DifferentiableAt ℝ w x)
    (k : I) (i : Fin n → I) :
    let m := g ∘ coords
    frameTensor F (fun s j => w x * nativeIKTransportDerivative5 m L x n
      (fun z => scaleIKTransportData5 (w z) (nativeIKTransportData5 m Z L A z) q.tag) s j) k i =
      eval (scaleIKTransportData5 (w x) (transformIKTransportData5 F
        (nativeIKTransportData5 m Z L A x))) (q.rhs (nativeIKRadialRate5 L w x)) k i := by
  have v := h.toIK
  exact nativeIKTransport_frame_eq5 q F hF w d.openSet
    (fun i j => (v.smooth i j).mono hs) d.field d.geodesics d.auxiliary
    (fun y hy => (v.lorentzian y (hs hy)).isSymm)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne)
    d.affine d.transverse d.ode hx hw k i

/-- Once the genuine deformation and skew auxiliary jets are flat,
the actual IK tensors are flat. Establishing those initial jets is a
separate open geometric proof obligation for the null tube. -/
theorem Gauge.flatTensors (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) {H : Set Vec5} (hH : H ⊆ S)
    (hπ : ∀ i j, AmbientFlat5 S H (fun z => lieDerivMetric5 Z (g ∘ coords) z i j))
    (hA : ∀ i j, AmbientFlat5 S H (fun z => A z i j)) :
    let m := g ∘ coords
    (∀ i j, AmbientFlat5 S H (fun z => ikDeformB5 m Z A z i j)) ∧
    (∀ i j, AmbientFlat5 S H (fun z => ikDeformBdot5 m Z L A z i j)) ∧
    (∀ i j k, AmbientFlat5 S H (fun z => ikCurlP5 m Z A z i j k)) ∧
    (∀ i j k l, AmbientFlat5 S H (fun z => ikModifiedCurvature5 m Z A z i j k l)) := by
  have v := h.toIK
  exact ik_tensors_flat5 d.openSet hH (fun i j => (v.smooth i j).mono hs)
    d.field d.geodesics (fun y hy => (v.lorentzian y (hs hy)).isSymm)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne) hπ hA

end TruthMines.Results.MyersPerryRigidity
