module

public import TruthMines.Results.MomentSlicing.Statement
public import TruthMines.Results.MomentSlicing.Separation

/-!
# Optimizing the radius
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d m : ℕ} {q M S : ℝ}

lemma mix_eq (m : ℕ) (hq : 1 < q) : critical m q + (q-1) * mix m q = q := by
  rw [critical_mix,← add_mul,mix,show (m+1:ℝ)+(q-1) = q+m by ring,
    mul_div_cancel₀ _ (by linarith [Nat.cast_nonneg (α := ℝ) m])]

lemma absolute_ge : 1 ≤ absolute :=
  one_le_mul_of_one_le_of_one_le (by norm_num) global_ge

lemma balance_radius {K p : ℝ} (hq : p < q) (hK : 0 < K) (hM : 0 < M) (hS : 0 < S) :
    let L := (M/(K*S)) ^ (q-p)⁻¹
    K * (S / L^p) = M / L^q := by
  intro L
  have hL : 0 < L := by unfold L; positivity
  have he : L^(q-p) = M/(K*S) := Real.rpow_inv_rpow (by positivity) (by linarith)
  rw [Real.rpow_sub hL,div_eq_div_iff (by positivity) (by positivity)] at he
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),mul_comm]
  exact he

lemma optimize_radius {K p s a : ℝ} (hq : p < q) (hK : 0 < K) (hM : 0 < M)
    (hS : 0 < S) (he : s + (q-p)*a = q) :
    M * ((M/(K*S)) ^ (q-p)⁻¹)^(s-q) = K^a * M^(1-a) * S^a := by
  have hi : (q-p)⁻¹ * (s-q) = -a := by
    rw [inv_mul_eq_div,div_eq_iff (by linarith : q-p ≠ 0)]
    linarith
  rw [← Real.rpow_mul (by positivity),hi,Real.rpow_neg (by positivity),
    Real.div_rpow hM.le (by positivity),Real.mul_rpow hK.le hS.le,
    Real.rpow_sub hM,Real.rpow_one]
  field_simp

lemma optimal_balance (m : ℕ) (hq : 1 < q) (hM : 0 < M) (hS : 0 < S) :
    Balanced m q M S (optimum m q M S) := by
  have he := balance_radius hq (by positivity : 0 < (64:ℝ)^(m+1)) hM hS
  dsimp only at he
  rw [Real.rpow_one] at he
  exact he.le

lemma optimized (m : ℕ) (hq : 1 < q) (hM : 0 < M) (hS : 0 < S) :
    globalConstant ^ critical m q * lossFactor q * M * (optimum m q M S)^(critical m q-q) =
      budget m q M S := by
  have hc : ((64:ℝ)^(m+1)) ^ mix m q = 64 ^ critical m q := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 64),critical_mix]
    push_cast
    rfl
  rw [mul_assoc _ M, optimum, optimize_radius hq (by positivity) hM hS (mix_eq m hq),
    hc,budget,absolute,Real.mul_rpow (by norm_num) (zero_le_one.trans global_ge)]
  ring

end TruthMines.MomentSlicing
