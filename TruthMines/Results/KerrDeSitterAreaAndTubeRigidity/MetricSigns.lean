module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Metric
import Mathlib.Tactic

/-! # Signs of the regular metric factors -/
@[expose] public section
noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist

theorem kdsXi_pos {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : ℝ) : 0 < kdsXi Λ a := by
  unfold kdsXi
  have h : 0 ≤ (Λ / 3) * a ^ 2 := by positivity
  linarith

theorem kdsSigma_pos {a : ℝ} {p : OrbitPlane} (hr : 0 < p.1) : 0 < kdsSigma a p := by
  unfold kdsSigma
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (by positivity)

theorem kdsDeltaU_pos {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : ℝ) (p : OrbitPlane) : 0 < kdsDeltaU Λ a p := by
  unfold kdsDeltaU
  have h : 0 ≤ (Λ / 3) * a ^ 2 * p.2 ^ 2 := by positivity
  linarith

theorem kdsPolarB_pos {p : OrbitPlane} (hu : p.2 ^ 2 < 1) : 0 < kdsPolarB p := by
  unfold kdsPolarB; linarith

/-- Exact manifestly positive identity `A = Σ (r² + a²) Ξ + 2 M r a² (1 - u²)`,
showing `A > 0` across all ergoregions regardless of the sign of `Δ_r`. -/
theorem kdsMetricA_eq_pos_form (Λ M a : ℝ) (p : OrbitPlane) :
    kdsMetricA Λ M a p =
      kdsSigma a p * (p.1 ^ 2 + a ^ 2) * kdsXi Λ a +
        2 * M * p.1 * a ^ 2 * kdsPolarB p := by
  unfold kdsMetricA kdsSigma kdsXi kdsDeltaU kdsPolarB kdsDeltaR
  ring

theorem kdsMetricA_pos {Λ M a : ℝ} {p : OrbitPlane}
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hr : 0 < p.1) (hu : p.2 ^ 2 < 1) :
    0 < kdsMetricA Λ M a p := by
  rw [kdsMetricA_eq_pos_form]
  have h1 : 0 < kdsSigma a p * (p.1 ^ 2 + a ^ 2) * kdsXi Λ a := by
    have hSig := kdsSigma_pos (a := a) hr
    have hr2 : 0 < p.1 ^ 2 + a ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg a)
    have hXi := kdsXi_pos hΛ a
    positivity
  have h2 : 0 ≤ 2 * M * p.1 * a ^ 2 * kdsPolarB p := by
    have hb := (kdsPolarB_pos hu).le
    positivity
  linarith

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist
