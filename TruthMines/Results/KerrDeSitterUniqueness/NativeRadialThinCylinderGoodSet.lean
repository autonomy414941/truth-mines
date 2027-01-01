/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialThinCylinder
import Mathlib.Tactic

/-! # Positive-measure good set on the true thin cylinder

The ordinary integral bound of order ε³ controls the discarded set
relative to the actual three-dimensional volume π ε² R.
-/

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- If a nonnegative scalar has sufficiently small integral on the thin
cylinder, then at least half of its actual Haar volume has value at most
L/2. -/
theorem radialThinCylinder_good_set {ε R L N : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hL : 0 < L) (hN : 0 ≤ N)
    (hεsmall : ε ≤ L * R / (4 * (N + 1)))
    (u : E₃ → ℝ) (hum : Measurable u) (hu0 : ∀ z, 0 ≤ u z)
    (hI : IntegrableOn u (radialThinCylinder ε (-R/2) (R/2)) volume)
    (hMass : (∫ z in radialThinCylinder ε (-R/2) (R/2), u z) ≤
      Real.pi * N * ε^3) :
    let K := radialThinCylinder ε (-R/2) (R/2)
    let Kgood := K ∩ {z | u z ≤ L/2}
    MeasurableSet Kgood ∧ Kgood ⊆ K ∧
      (Real.pi * ε^2 * R)/2 ≤ volume.real Kgood := by
  dsimp only
  let K := radialThinCylinder ε (-R/2) (R/2)
  let μ := (volume : Measure E₃).restrict K
  let G : Set E₃ := {z | u z ≤ L/2}
  let A : Set E₃ := {z | L/2 ≤ u z}
  have hK : MeasurableSet K := radialThinCylinder_measurable _ _ _
  have hG : MeasurableSet G := measurableSet_le hum measurable_const
  have hfin : volume K < ∞ := by
    unfold K
    rw [radialThinCylinder_eq,
      radialSplit_measurePreserving.measure_preimage
        (measurableSet_ball.prod measurableSet_Icc).nullMeasurableSet,
      Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin.ne
  have hvol : μ.real univ = Real.pi * ε^2 * R := by
    rw [show μ = (volume : Measure E₃).restrict K from rfl,
      measureReal_restrict_apply_univ, radialThinCylinder_volume hε (by linarith)]
    ring
  have hmark : (L/2) * μ.real A ≤ Real.pi * N * ε^3 :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hu0) hI (L/2)).trans hMass
  have hsmall : ε * (4 * (N+1)) ≤ L*R :=
    (le_div_iff₀ (by linarith : 0 < 4*(N+1))).mp hεsmall
  have hsmall' : 4 * N * ε ≤ L*R := by nlinarith
  have hmass' : Real.pi * N * ε^3 ≤ (L/2) * (Real.pi * ε^2 * R/2) := by
    have H := mul_le_mul_of_nonneg_left hsmall' (by positivity : 0 ≤ Real.pi * ε^2/4)
    nlinarith
  have hbad : μ.real A ≤ Real.pi * ε^2 * R/2 :=
    le_of_mul_le_mul_left (hmark.trans hmass') (by linarith)
  have hcover : G ∪ A = univ := by
    ext z
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true, G, A]
    exact le_total _ _
  have hsum := measureReal_union_le (μ := μ) G A
  rw [hcover, hvol] at hsum
  have he : μ.real G = volume.real (K ∩ G) := by
    change ((volume : Measure E₃).restrict K).real G = _
    rw [measureReal_restrict_apply hG, inter_comm]
  rw [he] at hsum
  exact ⟨hK.inter hG, inter_subset_left, by linarith⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
