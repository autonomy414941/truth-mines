module

public import TruthMines.Results.MorreyFlatRowSupport.TreeMoments
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! Transport a weighted matrix to any prescribed point on its determinant
zero line by adding exactly one flat-plane leaf. This is an actual split,
not a relaxation of the admissible class. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

open Filter Topology

/-- Evaluation of the signed area of two rows. -/
def area (p q : Row) : ℝ := p 0 * q 1 - p 1 * q 0

theorem area_eq_det (p q : Row) : area p q = (rows p q).det := by
  simp [area, rows, Matrix.det_fin_two]

@[simp] theorem first_rows (p q : Row) : rows p q 0 = p := rfl
@[simp] theorem second_rows (p q : Row) : rows p q 1 = q := rfl

/-- Correcting second row of the added flat atom. -/
def correctionRow (w m : ℝ) (q z : Row) : Row := z + (w/(m-w)) • (z-q)

/-- First row after dilution while preserving the weighted first-row moment. -/
def transportedFirst (w m : ℝ) (p₀ p : Row) : Row := p₀ + (w/m) • (p-p₀)

/-- The correcting second row remains in any open admissible domain for all
sufficiently large new masses. -/
theorem eventually_correctionRow {K : Set Row} (hK : IsOpen K) {z : Row}
    (hz : z ∈ K) (w : ℝ) (q : Row) :
    ∀ᶠ m : ℝ in atTop, correctionRow w m q z ∈ K := by
  have ht : Tendsto (fun m : ℝ => m-w) atTop atTop :=
    by simpa only [id_eq,sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-w) tendsto_id
  have hr : Tendsto (fun m : ℝ => w/(m-w)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := w)).mul (tendsto_inv_atTop_zero.comp ht)
  have hm : Tendsto (fun m : ℝ => correctionRow w m q z) atTop (𝓝 z) := by
    simpa [correctionRow] using
      (tendsto_const_nhds (x := z)).add (hr.smul (tendsto_const_nhds (x := z-q)))
  exact hm (hK.mem_nhds hz)

/-- Opposite small positive and negative steps satisfy any given condition valid near zero. -/
theorem signed_near_zero {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ t : ℝ, 0 < t ∧ P t ∧ P (-t) := by
  obtain ⟨e,he,hb⟩ := Metric.mem_nhds_iff.mp (show {t : ℝ | P t} ∈ 𝓝 0 from h)
  have hp := half_pos he
  have hl := half_lt_self he
  refine ⟨e/2,hp,hb ?_,hb ?_⟩
  · simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hp] using hl
  · simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hp] using hl

end TruthMines.Results.MorreyFlatRowSupport
end
