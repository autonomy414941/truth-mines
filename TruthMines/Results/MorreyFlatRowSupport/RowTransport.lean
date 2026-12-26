module

public import TruthMines.Results.MorreyFlatRowSupport.TreeMoments
import Mathlib.Analysis.SpecificLimits.Basic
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

@[simp] theorem first_rows (p q : Row) : rows p q 0 = p := by simp [rows]
@[simp] theorem second_rows (p q : Row) : rows p q 1 = q := by simp [rows]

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
    tendsto_atTop_add_const_right _ (-w) tendsto_id
  have hr : Tendsto (fun m : ℝ => w/(m-w)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := w)).mul (tendsto_inv_atTop_zero.comp ht)
  have hm : Tendsto (fun m : ℝ => correctionRow w m q z) atTop (𝓝 z) := by
    simpa [correctionRow] using
      (tendsto_const_nhds (x := z)).add (hr.smul (tendsto_const_nhds (x := z-q)))
  exact hm (hK.mem_nhds hz)

/-- Geometric transport of an existing genuine splitting tree. -/
theorem transport_tree {P K : Set Row} (hP : Convex ℝ P) {p₀ p q z : Row}
    (hp₀ : p₀ ∈ P) (hp : p ∈ P) (hz : z ∈ K) {w m : ℝ}
    (hw : 0 < w) (hm : w < m) (hy : correctionRow w m q z ∈ K)
    (hzero : area (p-p₀) (q-z) = 0) {μ : AtomicMass}
    (hμ : FiniteLaminate (rowCylinder P K) w (rows p q) μ) :
    FiniteLaminate (rowCylinder P K) (w + (m-w)) (rows (transportedFirst w m p₀ p) z)
      (μ + Finsupp.single (rows p₀ (correctionRow w m q z)) (m-w)) := by
  have hm₀ : 0 < m := hw.trans hm
  have hmw : m-w ≠ 0 := ne_of_gt (sub_pos.mpr hm)
  have hu : 0 ≤ w/m := div_nonneg hw.le hm₀.le
  have huv : w/m ≤ 1 := (div_le_one hm₀).mpr hm.le
  have ht : transportedFirst w m p₀ p ∈ P := by
    have e : transportedFirst w m p₀ p = (1-w/m) • p₀ + (w/m) • p := by
      unfold transportedFirst
      module
    rw [e]
    exact hP hp₀ hp (sub_nonneg.mpr huv) hu (by ring)
  apply FiniteLaminate.join hμ
    (.leaf _ (by simpa [rowCylinder] using And.intro hp₀ hy) _ (sub_pos.mpr hm))
  · simp only [Matrix.det_fin_two, Matrix.sub_apply, first_rows, second_rows,
      correctionRow, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h := hzero
    simp only [area, Pi.sub_apply] at h
    linear_combination (1+w/(m-w)) * h
  · simpa [rowCylinder] using And.intro ht hz
  · ext i j
    fin_cases i <;>
      simp [rows, transportedFirst, correctionRow, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul] <;> field_simp <;> ring

end TruthMines.Results.MorreyFlatRowSupport
end
