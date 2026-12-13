module

public import TruthMines.MomentSlicing.Separation

/-!
# Optimizing the radius
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

variable {d m : ℕ} {q M S : ℝ}

lemma Weak.zero {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Weak μ f q 0) (hn : ∀ x, 0 ≤ f x) : f =ᵐ[μ] 0 := by
  have he (n : ℕ) : ∀ᵐ x ∂μ, f x < 1 / (n+1 : ℝ) := by
    rw [ae_iff]
    simp only [not_lt]
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    exact nonpos_of_mul_nonpos_right (h _ (by positivity)) (by positivity)
  filter_upwards [ae_all_iff.mpr he] with x hx
  refine le_antisymm (le_of_not_gt fun h' => ?_) (hn x)
  obtain ⟨n,hlt⟩ := exists_nat_one_div_lt h'
  exact (hx n).not_ge hlt.le

lemma Tails.point {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (h : Tails μ q 0) : μ = Measure.dirac 0 := by
  have he : id =ᵐ[μ] fun _ => (0 : Space d) := by
    filter_upwards [Weak.zero h (fun _ => norm_nonneg _)] with x hx
    exact norm_eq_zero.mp hx
  simpa [Measure.map_const] using Measure.map_congr he

lemma mix_pos (m : ℕ) (hq : 1 < q) : 0 < mix m q := by
  have : 0 < q := by linarith
  unfold mix
  positivity

lemma mix_lt (hm : 0 < m) (hq : 1 < q) : mix m q < 1 := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  exact (div_lt_one (by linarith : 0 < q+m)).mpr (by linarith)

def optimum (m : ℕ) (q M S : ℝ) := (M/(64^(m+1)*S)) ^ (q-1)⁻¹

def absolute := 64 * globalConstant

lemma absolute_ge : 1 ≤ absolute :=
  one_le_mul_of_one_le_of_one_le (by norm_num) global_ge

def budget (m : ℕ) (q M S : ℝ) :=
  absolute ^ critical m q * lossFactor q * M^(1-mix m q) * S^mix m q

lemma optimal_balance (m : ℕ) (hq : 1 < q) (hM : 0 < M) (hS : 0 < S) :
    Balanced m q M S (optimum m q M S) := by
  let L := optimum m q M S
  have hL : 0 < L := by unfold L optimum; positivity
  have he : L^(q-1) = M/(64^(m+1)*S) :=
    Real.rpow_inv_rpow (by positivity) (by linarith)
  rw [Real.rpow_sub hL,Real.rpow_one,div_eq_div_iff (by positivity) (by positivity)] at he
  change 64^(m+1) * (S / L) ≤ M / L^q
  rw [← mul_div_assoc,div_le_div_iff₀ hL (by positivity),mul_comm]
  exact he.le

lemma optimized (m : ℕ) (hq : 1 < q) (hM : 0 < M) (hS : 0 < S) :
    globalConstant ^ critical m q * lossFactor q * M * (optimum m q M S)^(critical m q-q) =
      budget m q M S := by
  have he : (q-1)⁻¹ * (critical m q-q) = -mix m q := by
    rw [inv_mul_eq_div,div_eq_iff (by linarith : q-1 ≠ 0)]
    linarith [mix_eq m hq]
  have hc : ((64:ℝ)^(m+1)) ^ mix m q = 64 ^ critical m q := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 64),critical_mix]
    push_cast
    rfl
  rw [optimum,← Real.rpow_mul (by positivity),he,Real.rpow_neg (by positivity),
    Real.div_rpow hM.le (by positivity),Real.mul_rpow (by positivity) hS.le,hc,
    budget,absolute,Real.mul_rpow (by norm_num) (zero_le_one.trans global_ge),
    Real.rpow_sub hM,Real.rpow_one]
  field_simp

end TruthMines.MomentSlicing
