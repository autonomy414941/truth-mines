module

public import TruthMines.Results.HybridDensity.Transfer
public import TruthMines.Results.HybridDensity.Box
public import TruthMines.Results.HybridDensity.WeightSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # A uniform interval bound for the coefficients of the mollified product -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity Finset

variable {d : ℕ} {F : Family d} {a A B L : ℝ}

theorem shift_parameters (hL : 0 < L) (t : ℝ) :
    1 ≤ 1 + |t| ∧ 0 < (1 + |t|) / L ∧ |t / L| ≤ (1 + |t|) / L ∧
      (1 + |t|) / L * L ≤ 1 + |t| := by
  refine ⟨le_add_of_nonneg_right (abs_nonneg _), by positivity, ?_,
    (div_mul_cancel₀ _ hL.ne').le⟩
  rw [abs_div,abs_of_pos hL]
  exact div_le_div_of_nonneg_right (by linarith) hL.le

private theorem linear_cs (F : Family d) (N : ℕ) (v : ℝ) {h : ℝ} (hh : 0 < h)
    {y : ℕ → ℂ} {D : ℝ} (hy : ∀ n ∈ Icc 1 N, ‖y n‖ ≤ D / n) :
    ‖∑ n ∈ Icc 1 N, shifted F v n * y n‖^2 ≤
      (∑ n ∈ Icc 1 N, localEnergy F h v n) * ((∑ n ∈ Icc 1 N, weight h n / n) * D^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  rw [Finset.sum_mul (Icc 1 N) (fun n : ℕ => weight h n / (n:ℝ)) (D^2)]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun n _ => localEnergy_nonneg F hh v n)
    (fun n _ => mul_nonneg (div_nonneg (weight_pos hh n).le (Nat.cast_nonneg n)) (sq_nonneg D))
    (fun n hn => ?_)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hw := weight_pos hh n
  rw [norm_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hy n hn) 2)
    (sq_nonneg _)).trans (le_of_eq ?_)
  simp only [localEnergy,ArithmeticFunction.coe_mk]
  field_simp

theorem linear_bound (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    (ha : 0 < a) (hB : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, Real.log N ≤ B * L →
      ∀ (y : ℕ → ℂ) (D : ℝ), 0 ≤ D → (∀ n ∈ Icc 1 N, ‖y n‖ ≤ D / n) →
        ‖∑ n ∈ Icc 1 N, coeff F ha L n * y n‖ ≤ K * D := by
  obtain ⟨C,m,hC,hc⟩ := energy_polynomial hf hF hA hB
  obtain ⟨E,hE,he⟩ := weight_mass B
  obtain ⟨Z,hZ,hz⟩ := transfer (d := d) ha (m+1)
  have hc' : 0 < C := by linarith
  have he' : 0 < E := by linarith
  have hz' : 0 < Z := by linarith
  refine ⟨max 1 (Real.sqrt (Z * (C*E))),le_max_left _ _,
    fun L hL N hN y D hD hy => ?_⟩
  have hL0 : 0 < L := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hD)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc Z]
  refine hz F L hL0 (Icc 1 N) y _ (by positivity) (fun t => ?_)
  obtain ⟨hu,hh,hv,hl⟩ := shift_parameters hL0 t
  have hi := hc _ _ _ _ hu hL0 hh hv hl N hN
  have hj := he _ _ _ hu hL hh hl N hN
  refine (linear_cs F N (t/L) hh hy).trans ?_
  calc
    _ ≤ C * (1 + |t|)^m * (E * (1+|t|) * D^2) :=
      mul_le_mul hi (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
        (mul_nonneg (sum_nonneg fun n _ => div_nonneg (weight_pos hh n).le
          (by positivity)) (sq_nonneg _)) (by positivity)
    _ = _ := by rw [pow_succ]; ring

end TruthMines.Results.HybridDensity.LogFree
