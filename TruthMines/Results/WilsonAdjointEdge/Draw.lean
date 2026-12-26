module
public import TruthMines.Results.WilsonAdjointEdge.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Free energy of samples and existence of a shift beating a prescribed quotient. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice

variable {f : X → ℝ}

theorem draw_cont (hf : Continuous f) (z : Grid) : Continuous fun x => draw f x z :=
  (hf.comp (continuous_id.add continuous_const)).abs

theorem draw_step_cont (hf : Continuous f) (s : Finset Grid) (i : Fin 4) :
    Continuous fun x => ∑ z ∈ edges s i, (draw f x (z + step i) - draw f x z)^2 :=
  continuous_finsetSum _ fun z _ => ((draw_cont hf _).sub (draw_cont hf z)).pow 2

theorem draw_step_le (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (s : Finset Grid) (i : Fin 4) :
    (∫ x in cell 0, ∑ z ∈ edges s i, (draw f x (z + step i) - draw f x z)^2) ≤
      ∫ x, (fderiv ℝ f x (basis i))^2 := by
  let G := fun x => (f (x + basis i) - f x)^2
  have hg : Continuous G := ((hf.continuous.comp
    (continuous_id.add continuous_const)).sub hf.continuous).pow 2
  have hi : Integrable G := diff_int hf.continuous hs _
  have hh : Continuous (fun x => ∑ z ∈ edges s i, G (x+point z)) :=
    continuous_finsetSum _ fun z _ => hg.comp (continuous_id.add continuous_const)
  apply le_trans _ (step_mass_le hf hs i)
  apply le_trans _ (setIntegral_le_integral (s := ⋃ z ∈ edges s i, cell z) hi
    (Eventually.of_forall fun x => sq_nonneg _))
  rw [← shift_sum hg hi (edges s i)]
  apply integral_mono (cell_int (draw_step_cont hf.continuous s i)) (cell_int hh)
  intro x
  apply Finset.sum_le_sum
  intro z _
  simp only [draw, point_add, point_step, ← add_assoc, G]
  exact sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _)

theorem draw_energy (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (s : Finset Grid) :
    (∫ x in cell 0, free s (draw f x)) ≤ gradEnergy f := by
  rw [grad_partials hf hs]
  unfold free
  rw [integral_finsetSum _ (fun i _ => cell_int (draw_step_cont hf.continuous s i))]
  exact Finset.sum_le_sum fun i _ => draw_step_le hf hs s i

theorem choose_sample (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    {E : ℝ} (h : gradEnergy f < E * sqMass f)
    (s : Finset Grid) (ht : ∀ x ∈ cell 0, Outside s (draw f x)) :
    ∃ b : Grid → ℝ, Outside s b ∧ (∀ z, 0 ≤ b z) ∧ free s b < E * sizeSq s b := by
  have hu : Continuous fun x => sizeSq s (draw f x) :=
    continuous_finsetSum _ fun z _ => (draw_cont hf.continuous z).pow 2
  have hv : Continuous fun x => free s (draw f x) :=
    continuous_finsetSum _ fun i _ => draw_step_cont hf.continuous s i
  by_contra! hn
  have hle : (∫ x in cell 0, E * sizeSq s (draw f x)) ≤
      ∫ x in cell 0, free s (draw f x) := by
    apply integral_mono_ae ((cell_int hu).const_mul E) (cell_int hv)
    filter_upwards [ae_restrict_mem (cell_meas 0)] with x hx
    exact hn (draw f x) (ht _ hx) (fun _ => abs_nonneg _)
  rw [integral_const_mul, shifted_mass hf.continuous hs _ ht] at hle
  exact (h.trans_le (hle.trans (draw_energy hf hs s))).false

def scaleVec (a : ℝ) (b : Grid → ℝ) := fun z => a * b z

theorem normalize_grid {s : Finset Grid} {b : Grid → ℝ} {E : ℝ}
    (hE : 0 < E) (hs : Outside s b) (hn : ∀ z, 0 ≤ b z) (h : free s b < E * sizeSq s b) :
    ∃ g : Grid → ℝ, Outside s g ∧ (∀ z, 0 ≤ g z) ∧ sizeSq s g = 1 ∧ free s g ≤ E := by
  have hf : 0 ≤ free s b := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 < sizeSq s b := pos_of_mul_pos_right (hf.trans_lt h) hE.le
  let a := (Real.sqrt (sizeSq s b))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have he : a^2 * sizeSq s b = 1 := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨scaleVec a b, fun z hz => by rw [scaleVec,hs z hz,mul_zero],
    fun z => mul_nonneg ha.le (hn z), ?_, ?_⟩
  · simpa only [sizeSq,scaleVec,mul_pow,Finset.mul_sum] using he
  · have he' : free s (scaleVec a b) = a^2 * free s b := by
      simp only [scaleVec,free,← mul_sub, mul_pow, Finset.mul_sum]
    rw [he']
    apply (mul_le_mul_of_nonneg_left h.le (sq_nonneg a)).trans
    rw [mul_left_comm, he,mul_one]

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
