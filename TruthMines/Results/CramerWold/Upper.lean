module

public import TruthMines.Results.CramerWold.Comparison

/-!
# Quantitative Cramér–Wold with a dimension-free constant
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} [NeZero d] {B q : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- At every moment order above one the exponent is the compact-support exponent.
The frequency and projection comparisons use the root mean square over directions. -/
theorem finite_moment (hB : 0 < B) (hq : 1 < q)
    (hi : Integrable (fun x : Space d => ‖x‖^q) μ)
    (hj : Integrable (fun x : Space d => ‖x‖^q) ν)
    (ha : ∫ x, ‖x‖^q ∂μ ≤ B^q) (hb : ∫ x, ‖x‖^q ∂ν ≤ B^q) :
    transport μ ν ≤ 83016 * B^(1-exponent d) * (lossFactor q * discrepancy μ ν)^exponent d ∧
    0 ≤ discrepancy μ ν ∧ discrepancy μ ν ≤ rms μ ν ∧ rms μ ν ≤ peak μ ν := by
  have hμ := (Tails.of_moment (by linarith : 0 < q) hi ha).first hq
  have hν := (Tails.of_moment (by linarith : 0 < q) hj hb).first hq
  have hs := discrepancy_spec hμ hν
  exact ⟨spectral_moment hB hq hi hj ha hb hs,hs.nn,discrepancy_le hμ hν,rms_peak hμ hν⟩

/-- A direct max-sliced bound for the usual moment class. -/
theorem max_sliced (hB : 0 < B) (hq : 1 < q)
    (hi : Integrable (fun x : Space d => ‖x‖^q) μ)
    (hj : Integrable (fun x : Space d => ‖x‖^q) ν)
    (ha : ∫ x, ‖x‖^q ∂μ ≤ B^q) (hb : ∫ x, ‖x‖^q ∂ν ≤ B^q) :
    transport μ ν ≤ 83016 * B^(1-exponent d) * (lossFactor q * peak μ ν)^exponent d := by
  obtain ⟨hu,hn,hr,hp⟩ := finite_moment hB hq hi hj ha hb
  have hl := zero_le_one.trans (loss_ge hq)
  exact hu.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hl hn)
    (mul_le_mul_of_nonneg_left (hr.trans hp) hl) (exponent_pos d).le) (by positivity))

/-- The tail condition alone suffices at the price of a larger factor near q = 1. -/
theorem weak_moment (hB : 0 < B) (hq : 1 < q)
    (hμ : Tails μ q (B^q)) (hν : Tails ν q (B^q)) :
    transport μ ν ≤ 83016 * lossFactor q * B^(1-exponent d) * discrepancy μ ν ^ exponent d ∧
    0 ≤ discrepancy μ ν ∧ discrepancy μ ν ≤ rms μ ν ∧ rms μ ν ≤ peak μ ν := by
  have hi := hμ.first hq
  have hj := hν.first hq
  have hs := discrepancy_spec hi hj
  exact ⟨spectral_weak hB hq hμ hν hs,hs.nn,discrepancy_le hi hj,rms_peak hi hj⟩

theorem max_sliced_weak (hB : 0 < B) (hq : 1 < q)
    (hμ : Tails μ q (B^q)) (hν : Tails ν q (B^q)) :
    transport μ ν ≤ 83016 * lossFactor q * B^(1-exponent d) * peak μ ν ^ exponent d := by
  obtain ⟨hu,hn,hr,hp⟩ := weak_moment hB hq hμ hν
  have hl := zero_le_one.trans (loss_ge hq)
  exact hu.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hn (hr.trans hp) (exponent_pos d).le) (by positivity))

end TruthMines.CramerWold
