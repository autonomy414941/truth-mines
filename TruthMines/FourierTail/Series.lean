module

public import TruthMines.FourierTail.Mixture
public import TruthMines.FourierTransport.Blocks

/-!
# Characteristic functions of the countable mixtures
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

variable {d : ℕ} {a b : ℝ} {M : Budget a b} {t g : ℕ → ℝ}
  (P Q : ℕ → Measure (Space d)) [∀ i, IsProbabilityMeasure (P i)]
  [∀ i, IsProbabilityMeasure (Q i)]

namespace Admissible

variable (A : Admissible M d t g)
include A

lemma pieces_finite : IsFiniteMeasure (pieces g P) :=
  ⟨by rw [A.pieces_mass P]; exact ENNReal.ofReal_lt_top⟩

lemma pieces_char (ξ : Space d) :
    HasSum (fun i => increment g i • charFun (P i) ξ) (charFun (pieces g P) ξ) := by
  have := A.pieces_finite P
  have he := hasSum_integral_measure (Sharp.exp_int (pieces g P) ξ)
  simpa only [pieces,integral_smul_measure,ENNReal.toReal_ofReal (A.positive _),
    charFun_apply] using he

lemma mix_char (ξ : Space d) :
    charFun (mix g P) ξ - charFun (mix g Q) ξ =
      charFun (pieces g P) ξ - charFun (pieces g Q) ξ := by
  have := A.pieces_finite P
  have := A.pieces_finite Q
  let R := ENNReal.ofReal (1 - ∑' i, increment g i) • Measure.dirac (0:Space d)
  have : IsFiniteMeasure R := ⟨by
    unfold R
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have he := Sharp.exp_int R ξ
  simp only [mix,charFun_apply]
  rw [integral_add_measure (Sharp.exp_int (pieces g P) ξ) he,
    integral_add_measure (Sharp.exp_int (pieces g Q) ξ) he,add_sub_add_right_eq_sub]

lemma mix_error (ξ : Space d) {D : ℝ}
    (h : ∀ N : ℕ, ∑ i ∈ range (N+1), increment g i * error (P i) (Q i) ξ ≤ D) :
    error (mix g P) (mix g Q) ξ ≤ D := by
  rw [error,A.mix_char P Q]
  apply le_of_tendsto (((A.pieces_char P ξ).sub (A.pieces_char Q ξ)).tendsto_sum_nat.norm)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => ?_)).trans (h N))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (A.positive i)]
  exact le_rfl

end Admissible

end TruthMines.FourierTail
