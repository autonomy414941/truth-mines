module
public import TruthMines.Results.WilsonAdjointEdge.Labelling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A finite union bound over the possible starts, targets and direction labels. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Gibbs

variable {L : ℕ+}

def alphabet (r : ℝ) := 128 / r^2
def testRate (B r : ℝ) := Real.exp (12*B) * (3*(5*r)^2)
def price (B r : ℝ) := Real.log (alphabet r) + 4 * Real.log (testRate B r)

def codes (A Y : Finset (Vertex L)) (a : Finset Spin) (r : ℝ) : Set (Config L) :=
  ⋃ c : Code Y a, hits (stars A) c (5*r)

def candidate (A Y : Finset (Vertex L)) (a : Finset Spin) (r x y : ℝ) :=
  if x ≤ A.card ∧ (Y.card : ℝ) ≤ A.card+y then codes A Y a r else ∅

def rare (s : Finset (Vertex L)) (a : Finset Spin) (r x y : ℝ) : Set (Config L) :=
  ⋃ A ∈ s.powerset, ⋃ Y ∈ s.powerset, candidate A Y a r x y

theorem candidate_meas (A Y : Finset (Vertex L)) (a : Finset Spin) (r x y : ℝ) :
    MeasurableSet (candidate A Y a r x y) := by
  unfold candidate
  split
  · exact MeasurableSet.iUnion fun _ => hits_meas _ _ _
  · exact MeasurableSet.empty

theorem rare_meas (s : Finset (Vertex L)) (a : Finset Spin) (r x y : ℝ) :
    MeasurableSet (rare s a r x y) := by
  exact MeasurableSet.biUnion s.powerset.countable_toSet fun _ _ =>
    MeasurableSet.biUnion s.powerset.countable_toSet fun _ _ => candidate_meas _ _ _ _ _ _

variable {a : Finset Spin} {r β B x y : ℝ}

theorem codes_upper (A Y : Finset (Vertex L)) (hr : 0 < r) (hr' : 5*r ≤ 1)
    (ha : (a.card : ℝ) ≤ alphabet r) (hs : Spread r a) (hb : β ∈ Icc 0 B) :
    (wilsonMeasure 2 (Period L) β).real (codes A Y a r) ≤
      (alphabet r)^Y.card * (testRate B r)^(A.card * 4) := by
  apply le_trans (measureReal_iUnion_fintype_le _)
  have h := Finset.sum_le_sum (s := Finset.univ) fun c _ =>
    (hits_prob hs (stars A) (c : Code Y a) (show 0 < 5*r by positivity) hr' hb).2
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, code_card, stars_card,
    Nat.cast_pow] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ha _)
    (by positivity)

theorem candidate_upper (A Y : Finset (Vertex L)) (hr : 0 < r) (hr' : 5*r ≤ 1)
    (ha : (a.card : ℝ) ≤ alphabet r) (hs : Spread r a) (hb : β ∈ Icc 0 B)
    (hc : price B r ≤ 0) :
    (wilsonMeasure 2 (Period L) β).real (candidate A Y a r x y) ≤
      Real.exp (price B r*x + Real.log (alphabet r)*y) := by
  unfold candidate
  split
  next h =>
    apply le_trans (codes_upper A Y hr hr' ha hs hb)
    have hn : 1 ≤ alphabet r := by
      rw [alphabet, le_div_iff₀ (by positivity)]
      nlinarith
    have hn' : 0 < alphabet r := zero_lt_one.trans_le hn
    have ht' : 0 < testRate B r := by unfold testRate; positivity
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left h.2 (Real.log_nonneg hn)
    have h2 := mul_le_mul_of_nonpos_left h.1 hc
    unfold price at h2 ⊢
    linarith
  next => simpa using (Real.exp_pos (price B r*x + Real.log (alphabet r)*y)).le

theorem rare_upper (s : Finset (Vertex L)) (hr : 0 < r) (hr' : 5*r ≤ 1)
    (ha : (a.card : ℝ) ≤ alphabet r) (hs : Spread r a) (hb : β ∈ Icc 0 B)
    (hc : price B r ≤ 0) :
    (wilsonMeasure 2 (Period L) β).real (rare s a r x y) ≤
      2^s.card * (2^s.card * Real.exp (price B r*x + Real.log (alphabet r)*y)) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_trans (Finset.sum_le_sum fun A _ =>
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun Y _ => candidate_upper (x := x) (y := y) A Y hr hr' ha hs hb hc))
  simp

end Gibbs

end
end
end TruthMines.Results.WilsonAdjointEdge
