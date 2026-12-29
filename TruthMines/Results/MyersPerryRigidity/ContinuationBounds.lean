/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.MyersPerryRigidity.ContinuationIK
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWaveBound5

/-! Pointwise bounds for the verified actual equations. Uniform
coefficient bounds on the chosen compact tube and the conversion
of the wave operator to scalar principal part are separate geometric
steps; this module does not assert an integrated Carleman estimate. -/
@[expose] public noncomputable section
open Set Matrix
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.TensorPull5
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKTransportExpr5
namespace TruthMines.Results.MyersPerryRigidity

variable {g : MetricField} {U : Set E} {S : Set Vec5} {Z L : VecField5} {A : Sym2Field5}

/-- The 625 genuine wave components obey the existing dimension-five
contraction bound once their actual frame coefficients are bounded. -/
theorem Gauge.waveComponentBound (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A)
    (F : Matrix I I ℝ) (hF : F.det ≠ 0) {x : Vec5} (hx : x ∈ S) :
    let m := g ∘ coords
    let data := transformIKFrameWaveData5 F (nativeIKFrameWaveData5 m Z A x)
    ∀ {C D : ℝ}, 1 ≤ C → 0 ≤ D →
      (∀ p q, |data.invMetric p q| ≤ C) →
      (∀ k i, |data.R k i| ≤ C) →
      (∀ k i, |data.dR k i| ≤ C) →
      (∀ k i, |data.ddR k i| ≤ C) →
      (∀ k i, |data.B k i| ≤ D) →
      (∀ k i, |data.dB k i| ≤ D) →
      (∀ k i, |data.P k i| ≤ D) →
      (∀ k i, |data.dP k i| ≤ D) →
      (∀ k i, |data.W k i| ≤ D) →
      ∀ (k : I) (i : Fin 3 → I),
        |frameTensor F (nativeTensorWave5 m (ikTensorField13_5 (ikModifiedCurvature5 m Z A)) x) k i| ≤
          100000*C^3*D := by
  dsimp only
  intro C D hC hD hG hR hdR hddR hB hdB hP hdP hW k i
  rw [Gauge.wave h hs d F hF hx]
  exact ikFrameWaveRHS_abs_le5 _ hC hD hG hR hdR hddR hB hdB hP hdP hW k i

/-- The corresponding pointwise bound for each of the six genuine
covariant transport equations, with the actual scalar-weight rate.
Taking a constant scalar weight equal to one removes radial scaling. -/
theorem Gauge.transportComponentBound
    (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A)
    {n : ℕ} (q : IKTransportEquation5 n) (F : Matrix I I ℝ) (hF : F.det ≠ 0)
    (w : Vec5 → ℝ) {x : Vec5} (hx : x ∈ S) (hw : DifferentiableAt ℝ w x) :
    let m := g ∘ coords
    let data : IKTransportData5 := scaleIKTransportData5 (w x) (transformIKTransportData5 F
      (nativeIKTransportData5 m Z L A x))
    ∀ {C D : ℝ}, 1 ≤ C → 0 ≤ D →
      |nativeIKRadialRate5 L w x| ≤ C →
      (∀ {j : ℕ} (t : IKTransportTag5 j) k i, |@data j t k i| ≤ fieldBound C D t) →
      ∀ (k : I) (i : Fin n → I),
        |frameTensor F (fun s j => w x * nativeIKTransportDerivative5 m L x n
          (fun z => scaleIKTransportData5 (w z) (nativeIKTransportData5 m Z L A z) q.tag) s j) k i| ≤
          100000*C^3*D := by
  dsimp only
  intro C D hC hD hrate hd k i
  rw [Gauge.transport h hs d q F hF w hx hw k i]
  exact q.rhs_abs_le _ hC hD hrate hd k i

end TruthMines.Results.MyersPerryRigidity
