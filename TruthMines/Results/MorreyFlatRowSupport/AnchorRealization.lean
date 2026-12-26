module

public import TruthMines.Results.MorreyFlatRowSupport.CrossingPair
public import TruthMines.Results.MorreyFlatRowSupport.AnchorSelection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Positivity

/-! Every nonflat atom changes determinant sign at its second row; a
strict sign of another atom there persists. Only two signs are needed at
a time, so no transversality or regularity of integrands is involved. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

open Filter Topology

private def turn (p : Row) : Row := ![-p 1,p 0]

private theorem turn_pos {p : Row} (h : p ≠ 0) : 0 < area p (turn p) := by
  have hn : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra! e
    apply h
    ext i
    fin_cases i <;> simp_all
  simp [area,turn]
  rcases hn with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (p 0), sq_nonneg (p 1)]

private theorem lineValue_center_shift (b : Row) (w : ℝ) (p q : Row) (t : ℝ) :
    lineValue b w p q (q + t • turn (p-b)) = -(w*t) * area (p-b) (turn (p-b)) := by
  simp only [lineValue,area,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem continuous_lineValue (b : Row) (w : ℝ) (p q : Row) :
    Continuous (lineValue b w p q) := by
  unfold lineValue area
  fun_prop

/-- In both signs, one can perturb the anchor inside *any* open set K while
preserving any other continuous strict test inequality there. -/
theorem anchor_both_signs {K : Set Row} (hK : IsOpen K) {b p q : Row}
    (hp : p ≠ b) (hq : q ∈ K) {w : ℝ} (hw : 0 < w)
    (U : Set Row) (hU : IsOpen U) (hu : q ∈ U) :
    (∃ z ∈ K ∩ U, 0 < lineValue b w p q z) ∧
    (∃ z ∈ K ∩ U, lineValue b w p q z < 0) := by
  have good : ∀ᶠ t : ℝ in 𝓝 0, q + t • turn (p-b) ∈ K ∩ U := by
    have h : Continuous (fun t : ℝ => q + t • turn (p-b)) := by fun_prop
    have hq' : q + (0:ℝ) • turn (p-b) ∈ K ∩ U := by simpa using And.intro hq hu
    exact h.continuousAt ((hK.inter hU).mem_nhds hq')
  have pos := turn_pos (sub_ne_zero.mpr hp)
  constructor
  · obtain ⟨t,ht,hg⟩ := ((self_mem_nhdsWithin : Set.Iio (0:ℝ) ∈ 𝓝[<] 0).and
      (good.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨_,hg,?_⟩
    rw [lineValue_center_shift]
    have htn : t < 0 := ht
    exact mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hw htn)) pos
  · obtain ⟨t,ht,hg⟩ := ((self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0).and
      (good.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨_,hg,?_⟩
    rw [lineValue_center_shift]
    have htp : 0 < t := ht
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hw htp)) pos

end TruthMines.Results.MorreyFlatRowSupport
end
