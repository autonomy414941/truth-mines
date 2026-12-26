module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Sine
public import TruthMines.Results.WilsonThinSlope.FlatValues


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

/-- The leading scalar at unit radial normalization. -/
def radial (t : ℝ) (u : X) : ℝ :=
  ∑ i, (u i * Real.sinc (t*u i/2))^2

def dispersion (p : X) : ℝ := ∑ i, (2 * Real.sin (p i / 2))^2

def extended (p : X) : Prop := ∀ i, |p i| ≤ 3*π/2

lemma radial_zero (u : X) : radial 0 u = ‖u‖^2 := by
  simp [radial, Fin.sum_univ_four, norm_sq_four]

lemma dispersion_radial (t : ℝ) (u : X) :
    dispersion (t • u) = t^2 * radial t u := by
  simp only [dispersion, radial, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [two_sin_half]
  ring

lemma radial_lower {c : ℝ} (h : 0 < c)
    (hc : ∀ x, |x| ≤ 3 * π / 4 → c ≤ Real.sinc x)
    {t : ℝ} {u : X} (hu : ‖u‖ = 1) (ht : extended (t • u)) :
    c^2 ≤ radial t u := by
  calc
    _ = ∑ i, u i ^ 2 * c^2 := by
      rw [← Finset.sum_mul, Fin.sum_univ_four, ← norm_sq_four, hu, one_pow, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hl := ht i
      simp only [PiLp.smul_apply, smul_eq_mul] at hl
      have hj := hc (t*u i/2) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
      rw [mul_pow]
      gcongr

lemma radial_pos {t : ℝ} {u : X} (hu : ‖u‖ = 1) (ht : extended (t • u)) :
    0 < radial t u := by
  obtain ⟨c,h,_,hc⟩ := sinc_floor
  exact (pow_pos h _).trans_le (radial_lower h hc hu ht)

lemma extended_zone {k : X} (hk : k ∈ zone) : extended k := by
  intro i
  linarith [hk i, Real.pi_pos]

lemma dispersion_pos {p : X} (he : extended p) (hp : p ≠ 0) : 0 < dispersion p := by
  have ht : extended (‖p‖ • direction p) := by rwa [radial_direction]
  conv_rhs => rw [← radial_direction p, dispersion_radial]
  exact mul_pos (pow_pos (norm_pos_iff.mpr hp) _) (radial_pos (direction_unit hp) ht)

lemma norm_zone {k : X} (hk : k ∈ zone) : ‖k‖ ≤ 2 * π := by
  have h (i : Axis) : k i ^ 2 ≤ π ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hk i) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_four]
  nlinarith [h 0,h 1,h 2,h 3]

lemma compact_zone : IsCompact zone := by
  refine (isCompact_closedBall (0 : X) (2*π)).of_isClosed_subset ?_ ?_
  · rw [show zone = ⋂ i : Axis, {k : X | |k i| ≤ π} by ext; simp [zone]]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · intro k hk
    simpa [Metric.mem_closedBall] using norm_zone hk

lemma strength_grad (k : X) :
    strength (grad ‖k‖ k) = dispersion k / ‖k‖^2 := by
  simp only [strength, dispersion, Finset.sum_div, grad, line, jet]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [div_pow, phase_norm_sq]

end

end TruthMines.Results.WilsonThinSlope
