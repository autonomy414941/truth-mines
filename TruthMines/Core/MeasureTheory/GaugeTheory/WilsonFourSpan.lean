module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonDeletedSpin
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourCap
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinTable
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonAdaptiveWindow

/-!
# Bounds on pressure slope changes from the genuine Wilson faces

The lower estimate uses even periods for reflection. Only the upper
estimate uses the conditional four-link integral.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open _root_.MeasureTheory SU2WilsonBessel WilsonCorner AdaptiveSecant MatchedAspect

variable {L : Fin 4 → ℕ} [∀ d, NeZero (L d)]

theorem deleted_nonneg {b : ℝ} (hb : 0 ≤ b) (p : Plaquette4D L)
    (heven : Even (L p.1.2.1)) (h4 : 4 ≤ L p.1.2.1) (j : ℕ) :
    0 ≤ deleted b p (character j) := by
  rw [deleted_exp]
  refine (plaquette hb p heven h4 j).trans_eq (congrArg _ (funext fun U => ?_))
  simp only [test,spinCharacter,u,halfTrace]
  rw [div_mul_eq_mul_div,mul_div_assoc]

theorem slope_eq (L : Fin 4 → ℕ) [∀ d, NeZero (L d)] (b : ℝ) :
    slope 2 L b = (∑ p, wilsonExpectation 2 L b (u p)) - (Fintype.card (Plaquette4D L) : ℝ) := by
  have hs : slope 2 L b = wilsonExpectation 2 L b fun U => -wilsonAction 1 U := by
    simp only [AdaptiveSecant.slope,AdaptiveSecant.tilt,wilsonExpectation,mul_comm (boltzmannWeight b _)]
  have he (U : GaugeConfig 2 L) : -wilsonAction 1 U =
      (∑ p : Plaquette4D L, u p U) - (Fintype.card (Plaquette4D L) : ℝ) := by
    simp [wilsonAction, Finset.sum_sub_distrib, u, halfTrace]
  have hf (p : Plaquette4D L) : Integrable (u p) (wilsonMeasure 2 L b) :=
    (continuous_u p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun U => ∑ p, u p U) (wilsonMeasure 2 L b) :=
    integrable_finsetSum _ fun p _ => hf p
  rw [hs, ← integral_wilsonMeasure]
  simp_rw [he]
  rw [integral_sub hi (integrable_const _), integral_finsetSum _ (fun p _ => hf p)]
  simp [integral_wilsonMeasure]

theorem even_long (s : ℕ) [NeZero s] (i : Fin 4) :
    4 ≤ longShape s i ∧ Even (longShape s i) := by
  have h := NeZero.ne s
  fin_cases i
  · change 4 ≤ 2 * (3*s) ∧ Even (2 * (3*s))
    exact ⟨by omega,⟨3*s,by omega⟩⟩
  all_goals
    change 4 ≤ 4*s ∧ Even (4*s)
    exact ⟨by omega,⟨2*s,by omega⟩⟩

theorem change_span (s : ℕ) [NeZero s] {a b l c : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 4)
    (hl : l ≤ normalizedRatio 1 a ∧ normalizedRatio 1 a ≤ 1/2)
    (hc : |c| ≤ 1) (hn : 2*b ≤ ((k+2+1 : ℕ) : ℝ)) (hs : score b c k ≤ 0) :
    longSlope s b - longSlope s a ≤ (c-l) * (2304 * (s:ℝ)^4) := by
  have hh (d) := (even_long s d).1
  have hL (d) : 3 ≤ longShape s d := le_trans (by decide) (hh d)
  have hu (p : Plaquette4D (longShape s)) : wilsonExpectation 2 _ b (u p) ≤ c :=
    upper_mean p hb hc hn hs (moment_bound hL hb.le p)
  have hd (p : Plaquette4D (longShape s)) : l ≤ wilsonExpectation 2 _ a (u p) :=
    hl.1.trans (lower_mean p ha hl.2 (by nlinarith [hl.2])
      (deleted_nonneg ha.le p (even_long s _).2 (hh _)))
  unfold longSlope
  rw [slope_eq,slope_eq,sub_sub_sub_cancel_right,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun p _ => sub_le_sub (hu p) (hd p)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, long_count,nsmul_eq_mul]
  push_cast
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
