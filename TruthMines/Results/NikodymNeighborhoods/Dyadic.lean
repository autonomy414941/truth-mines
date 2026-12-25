module

public import TruthMines.Results.NikodymNeighborhoods.Average
public import TruthMines.Results.NikodymNeighborhoods.Moments

/-!
# From incidence moments to divergence at dyadic radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

namespace Family

variable {z : Plane → ℝ} (F : Family z) {ε δ : ℝ}

/-- The elementary inequality t ≤ 1 + t² avoids any finiteness
assumption on the area. -/
theorem incidence_bound (ε δ : ℝ) (c : ℝ≥0∞) :
    c * (∫⁻ u, F.count ε δ u) ≤
      area z ε δ + (c*c) * ∫⁻ u, F.count ε δ u * F.count ε δ u := by
  let A := thickening δ (truncated z ε)
  have ha : MeasurableSet A := isOpen_thickening.measurableSet
  have hh : area z ε δ = ∫⁻ u, A.indicator (fun _ => (1:ℝ≥0∞)) u := by
    rw [lintegral_indicator_const ha,one_mul]
    rfl
  have hm := F.count_measurable ε δ
  have hsq : Measurable (fun u => F.count ε δ u * F.count ε δ u) := hm.mul hm
  rw [hh, ← lintegral_const_mul c hm, ← lintegral_const_mul _ hsq,
    ← lintegral_add_left (measurable_const.indicator ha)]
  apply lintegral_mono
  intro u
  dsimp only
  by_cases hu : u ∈ A
  · rw [indicator_of_mem hu,mul_mul_mul_comm]
    rcases le_total (c * F.count ε δ u) 1 with h|h
    · exact h.trans le_self_add
    exact (le_mul_of_one_le_left' h).trans le_add_self
  simp [F.count_zero ε δ hu]

include F in
theorem dyadic {R : ℝ} (hR : 0 < R) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (R/n) ≤ area z ε (dyad n) := by
  let a := F.coefficient ε
  have ha : 0 < a := F.coefficient_pos ε he'
  let η := a^2/(4*R)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [F.small_pairs hη he he'.le, eventually_gt_atTop 0] with n hn hn0
  have hd := dyad_pos n
  let c := 2*R/(n*dyad n*a)
  have hc : 0 < c := by unfold c; positivity
  have h1 : ENNReal.ofReal (R/n) + ENNReal.ofReal (R/n) =
      ENNReal.ofReal c * (∫⁻ u, F.count ε (dyad n) u) := by
    rw [F.first_moment ε _ he'.le, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    change _ = ENNReal.ofReal (c * (a * dyad n))
    congr 1
    unfold c
    field_simp
    ring
  have h2 : (ENNReal.ofReal c * ENNReal.ofReal c) *
      (∫⁻ u, F.count ε (dyad n) u * F.count ε (dyad n) u) ≤ ENNReal.ofReal (R/n) := by
    rw [F.second_moment]
    apply (mul_le_mul_right hn _).trans
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    unfold η c
    field_simp
    ring
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (R/n)) ENNReal.ofReal_ne_top
  rw [h1]
  exact (F.incidence_bound _ _ _).trans (add_le_add le_rfl h2)

end Family

end TruthMines.Results.NikodymNeighborhoods
