module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Integrating the potential inequalities

A layer is expressed entirely in indicators of bounded intervals. The
shifted potential has exactly the same integral as the original one.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open MeasureTheory Finset

def pulse (x u : ℝ) : ℝ := if 0 ≤ u ∧ u < x then 1 else 0

def layer {C : Type} [Fintype C] (L D : ℝ) (p x h : C → ℝ) (u : ℝ) : ℝ :=
  (∑ i, p i * pulse (x i) u) + (∑ i, h i * pulse (x i) u) -
    (∑ i, h i * (pulse (x i + D) u - pulse D u)) - L * pulse D u

private def Area (g : ℝ → ℝ) (a : ℝ) : Prop :=
  Integrable g ∧ (∫ x, g x) = a

private theorem Area.pulse_area {x : ℝ} (hx : 0 ≤ x) : Area (pulse x) x := by
  have he : pulse x = (Set.Ico 0 x).indicator (1 : ℝ → ℝ) := by
    funext u
    simp [Set.indicator, pulse]
  rw [he]
  refine ⟨(integrable_indicator_iff measurableSet_Ico).mpr ?_, ?_⟩
  · exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  · rw [integral_indicator_one measurableSet_Ico, Measure.real, Real.volume_Ico,
      sub_zero, ENNReal.toReal_ofReal hx]

variable {f g : ℝ → ℝ} {a b : ℝ}

private theorem Area.mul (hf : Area f a) (c : ℝ) : Area (fun x => c * f x) (c*a) :=
  ⟨hf.1.const_mul _, by rw [integral_const_mul, hf.2]⟩

private theorem Area.add (hf : Area f a) (hg : Area g b) :
    Area (fun x => f x + g x) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem Area.sub (hf : Area f a) (hg : Area g b) :
    Area (fun x => f x - g x) (a-b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private theorem Area.sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ} {A : ι → ℝ}
    (h : ∀ i, Area (F i) (A i)) : Area (fun x => ∑ i, F i x) (∑ i, A i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact sum_congr rfl fun i _ => (h i).2

variable {C V : Type} [Fintype C] [Fintype V]

private theorem layer_area (L : ℝ) {D : ℝ} (hd : 0 ≤ D) (p x h : C → ℝ)
    (hx : ∀ i, 0 ≤ x i) : Area (layer L D p x h) ((∑ i, p i * x i) - L * D) := by
  have hD := Area.pulse_area hd
  have shift (i : C) : Area (fun u => pulse (x i + D) u - pulse D u) (x i) := by
    simpa only [add_sub_cancel_right] using
      (Area.pulse_area (add_nonneg (hx i) hd)).sub hD
  have ha := Area.sum fun i => (Area.pulse_area (hx i)).mul (p i)
  have hb := Area.sum fun i => (Area.pulse_area (hx i)).mul (h i)
  have hc := Area.sum fun i => (shift i).mul (h i)
  have hall := ((ha.add hb).sub hc).sub (hD.mul L)
  rw [add_sub_cancel_right] at hall
  exact hall

theorem integrate_layers (L : ℝ) (D : V → ℝ) (p : C → ℝ) (x h : V → C → ℝ)
    (hd : ∀ v, 0 ≤ D v) (hx : ∀ v i, 0 ≤ x v i)
    (hbound : ∀ u : ℝ, 0 ≤ u → ∑ v, layer L (D v) p (x v) (h v) u ≤ 0) :
    ∑ v, ((∑ i, p i * x v i) - L * D v) ≤ 0 := by
  have ha := Area.sum fun v => layer_area L (hd v) p (x v) (h v) (hx v)
  rw [← ha.2]
  apply integral_nonpos
  intro u
  rcases le_or_gt 0 u with hu | hu
  · exact hbound u hu
  · simp [layer, pulse, hu.not_ge]

end TruthMines.MetricVoting.GroupScores
