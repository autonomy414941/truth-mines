module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourSpan
import Mathlib.Tactic

/-!
# The matched Wilson pressure derivative

A supporting affine function with continuous slope determines the
derivative. Apply this to both matched Wilson tori. No period-dependent
constant is discarded by normalizing an observed density.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore

open _root_.MeasureTheory WilsonCorner MatchedAspect WilsonShapeTwo
open Filter Topology

theorem derivative {F g : ℝ → ℝ} (h : AdaptiveSecant.Supports F g)
    (hc : Continuous g) (x : ℝ) : HasDerivAt F (g x) x := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hc.continuousWithinAt (s := Set.Iio x)) tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hlt : y < x := hy
      rw [slope_def_field,le_div_iff_of_neg (sub_neg.mpr hlt)]
      linarith only [h y x]
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hlt : y < x := hy
    rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr hlt)]
    linarith only [h x y]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hc.continuousWithinAt (s := Set.Ioi x))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hlt : x < y := hy
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hlt)]
      linarith only [h x y]
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hlt : x < y := hy
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hlt)]
    linarith only [h y x]

def short (s : ℕ) : Fin 4 → ℕ := Fin.cons (3*s) (axes (4*s) (4*s) (4*s))

scoped instance short_pos (s : ℕ) [NeZero s] (i : Fin 4) : NeZero (short s i) := by
  have := NeZero.ne s
  fin_cases i
  · change NeZero (3*s)
    infer_instance
  all_goals change NeZero (4*s);infer_instance

theorem short_count (s : ℕ) [NeZero s] :
    Fintype.card (Plaquette4D (short s)) = 1152*s^4 := by
  rw [Wegner.card_plaquette4D]
  unfold Site4D
  rw [Fintype.card_pi,Fin.prod_univ_four]
  simp only [ZMod.card]
  change 6*(3*s*(4*s)*(4*s)*(4*s)) = 1152*s^4
  ring

def plaquetteMean (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (b : ℝ) :=
  (∑ p, wilsonExpectation 2 L b (u p)) / (Fintype.card (Plaquette4D L) : ℝ)

def change (s : ℕ) [NeZero s] (b : ℝ) :=
  plaquetteMean (short s) b - plaquetteMean (longShape s) b

theorem matched (s : ℕ) [NeZero s] (x : ℝ) :
    logRatio s x = 2 * AdaptiveSecant.pressure 2 (short s) x -
      AdaptiveSecant.pressure 2 (longShape s) x := by
  rw [logRatio, ratio, Real.log_div (pow_pos (box_pos _ _ _ _ _ _) 2).ne'
    (box_pos _ _ _ _ _ _).ne', Real.log_pow]
  push_cast
  rfl

theorem exact_response (s : ℕ) [NeZero s] (b : ℝ) :
    HasDerivAt (logRatio s) (2304 * (s:ℝ)^4 * change s b) b := by
  have small := derivative (AdaptiveSecant.supported 2 (short s))
    (AdaptiveSecant.slope_continuous _ _) b
  have big := derivative (AdaptiveSecant.supported 2 (longShape s))
    (AdaptiveSecant.slope_continuous _ _) b
  have h := (small.const_mul 2).sub big
  rw [funext (matched s)]
  refine h.congr_deriv ?_
  rw [DeletedSpin.slope_eq,DeletedSpin.slope_eq,change,plaquetteMean,plaquetteMean,
    long_count,short_count]
  push_cast
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  field_simp
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore
