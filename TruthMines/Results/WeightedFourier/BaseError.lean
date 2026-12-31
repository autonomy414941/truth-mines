module

public import TruthMines.Results.WeightedFourier.Assembly

/-!
# A frequency bound for mixtures with layer-dependent masses
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples FourierTransport.Sharp Finset

variable {d n N : ℕ} [NeZero d] {p D : ℝ} {M P : ℕ → Law d} {t : ℕ → ℝ}

lemma base_char (M : ℕ → Law d) (N : ℕ) (hp : 0 < p) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (ξ : Space d) :
    charFun (base M p t N) ξ =
      (∑ i ∈ range N, mass p i • (t i • charFun (move i (M i)).μ ξ +
        (ENNReal.ofReal (1-t i)).toReal • (1:ℂ))) + residue p N • (1:ℂ) := by
  let A (i : ℕ) := diracMixture (move i (M i)).μ (t i)
  have inst (i : ℕ) : IsProbabilityMeasure (A i) := diracMixture_prob (ht i)
  simp only [charFun_apply,base]
  rw [layers_integral A (N := N) hp (fun i _ => exp_int (A i) ξ)]
  simp only [inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold A
  rw [diracMixture_integral (exp_int (move i (M i)).μ ξ) (ht i).1]
  simp only [inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

lemma base_diff (M P : ℕ → Law d) (N : ℕ) (hp : 0 < p) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (ξ : Space d) :
    charFun (base M p t N) ξ - charFun (base P p t N) ξ =
      ∑ i ∈ range N, (mass p i * t i) •
        (charFun (move i (M i)).μ ξ - charFun (move i (P i)).μ ξ) := by
  rw [base_char M N hp ht,base_char P N hp ht,add_sub_add_right_eq_sub,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← smul_sub,add_sub_add_right_eq_sub,← smul_sub,smul_smul]

lemma base_error (M P : ℕ → Law d) (N : ℕ) (hp : 0 < p) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (ξ : Space d) : error (base M p t N) (base P p t N) ξ ≤
      ∑ i ∈ range N, mass p i * t i *
        ‖charFun (move i (M i)).μ ξ - charFun (move i (P i)).μ ξ‖ := by
  rw [error,base_diff M P N hp ht]
  refine (norm_sum_le ..).trans_eq (sum_congr rfl fun i _ => ?_)
  rw [norm_smul,
    Real.norm_of_nonneg (mul_nonneg (mass_pos_of_pos hp i).le (ht i).1)]

lemma law_uniform (hp : 0 < p) (h : Uniform (base M p t N) (base P p t N) p D) :
    Uniform (law M p t N) (law P p t N) p D := by
  refine ⟨h.1,fun ξ => ?_⟩
  unfold error law shrink
  rw [charFun_map_smul,charFun_map_smul]
  refine (h.2 ((6:ℝ)⁻¹ • ξ)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le) h.1)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

end TruthMines.WeightedFourier
