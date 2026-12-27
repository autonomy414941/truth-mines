module

public import TruthMines.Results.RingSpinMoments.RadialCone
public import TruthMines.Results.RingSpinMoments.TwoAngles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! No signed angular projection is proportional to its shift-square projection. -/
@[expose] public noncomputable section
open PowerSeries Matrix
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {r : RingData} {H : SymmetricField} {B : MatFn} {x d : FieldFn} {n : Vec}

lemma RingEnd.no_ratio (h : RingEnd r H B x d) (ε : Bool) :
    ¬ Ratio (jet (direction ε) x) (jet (direction ε) d) := by
  apply r.not_ratio derivative (jet_w_ne ε) r.axis_ne
    (jet_ne_of_start h.scale _) (jet_w_diff_ne ε) (h.axis (direction_null ε))
  have hs := h.slope ε
  dsimp only at hs
  rw [jet_euler] at hs
  rw [jet_w_diff, jet_w]
  linear_combination -2 * X * hs

lemma RingEnd.no_angle (h : RingEnd r H B x d) (τ ε : Bool) (k : ℂ) :
    jet (direction ε) (evaluate H.coeffs (angular (sign τ)) (angular (sign τ))) ≠
      k • jet (direction ε) (evaluate B (angular (sign τ)) (angular (sign τ))) := by
  intro he
  exact h.no_ratio ε (h.angle_ratio (direction_null ε) (sign_sq τ) he)

lemma angular_jet (τ ε : Bool) (i : Axis) :
    jet (direction ε) (angular (sign τ) i) = tangent τ ε i • (X : Series) := by
  fin_cases i <;> simp [angular,jet_coord,direction,tangent,Algebra.smul_def,mul_assoc]

lemma coord_jet (n : Vec) (i : Axis) : jet n (coord i) = n i • (X : Series) := by
  rw [jet_coord,Algebra.smul_def]
  rfl

lemma evaluate_jet (T : MatFn) {v y : Moving} {a b : Vec}
    (hv : ∀ i, jet n (v i) = a i • (X : Series))
    (hy : ∀ i, jet n (y i) = b i • (X : Series)) :
    jet n (evaluate T v y) = X^2 * jet n (pair T a b) := by
  simp only [evaluate,pair,map_sum,map_mul,AlgHom.commutes,hv,hy, Finset.mul_sum,
    Algebra.smul_def]
  iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma pair_flip (T : MatFn) (hs : ∀ i j, T i j = T j i) (a b : Vec) :
    pair T a b = pair T b a := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,hs j i]

lemma pair_combine (T : MatFn) (hs : ∀ i j, T i j = T j i) (a b : Vec) (r c : ℂ) :
    pair T (r • a + c • b) (r • a + c • b) =
      r^2 • pair T a a + (r*c) • pair T a b + (r*c) • pair T a b + c^2 • pair T b b := by
  have he : pair T (r • a + c • b) (r • a + c • b) =
      r^2 • pair T a a + (r*c) • pair T a b + (r*c) • pair T b a + c^2 • pair T b b := by
    simp only [pair, Pi.add_apply,Pi.smul_apply,smul_eq_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib,← mul_smul,← add_smul]
    iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
    congr 1
    ring
  rw [he,pair_flip T hs b a]

end Kelvin

end TruthMines.Results.RingSpinMoments
