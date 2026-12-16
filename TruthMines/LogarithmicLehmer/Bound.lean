module

public import TruthMines.LogarithmicLehmer.Outer

/-!
# A finite proof of the square-norm bound for outer division
-/

@[expose] public noncomputable section

namespace TruthMines.LogarithmicLehmer

open scoped Classical ComplexConjugate
open Finset Polynomial

abbrev Series := PowerSeries ℂ

open PowerSeries (constantCoeff)

def energy (F : Series) (N : ℕ) := ∑ i ∈ range N, ‖PowerSeries.coeff i F‖^2

variable {R P Y : ℂ[X]} {N : ℕ}

theorem Starts.agree (h : Starts N P) (F : Series) {i : ℕ} (hi : i ≤ N) :
    PowerSeries.coeff i ((P : Series) * F) = PowerSeries.coeff i F := by
  calc
    _ = PowerSeries.coeff i (((1 : ℂ[X]):Series) * F) := by
      rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
      refine sum_congr rfl fun j hj => ?_
      have he := Finset.mem_antidiagonal.mp hj
      have hh : j.1 ≤ N := by omega
      rw [coeff_coe,h j.1 hh,coeff_coe]
    _ = _ := by simp

theorem Approx.bound (hr : Approx R) (F : Series) (he : ↑R * F = ↑Y)
    (hy : ∀ z : ℂ, ‖z‖ = 1 → ‖Y.eval z‖ ≤ ‖R.eval z‖) (N : ℕ) : energy F N ≤ 1 := by
  by_contra! h
  obtain ⟨P,⟨U,hu⟩,hp,hb⟩ := hr N ((1+energy F N)/2) (by linarith)
  have heq : ↑P * F = ↑(Y*U) := by
    rw [hu,Polynomial.coe_mul,Polynomial.coe_mul,mul_right_comm,he]
  have le : energy F N ≤ squares P := by
    calc
      _ = ∑ n ∈ range N, ‖(Y*U).coeff n‖ ^ 2 := by
        refine sum_congr rfl fun n hn => ?_
        rw [← hp.agree F (mem_range.mp hn).le,heq,coeff_coe]
      _ ≤ squares (Y*U) := prefix_sq _ _
      _ ≤ _ := squares_mono (fun z hz => by
        rw [hu,eval_mul,eval_mul,norm_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right (hy z hz) (norm_nonneg _))
  linarith

def divide (R Y : ℂ[X]) : Series := (↑R : Series)⁻¹ * ↑Y

theorem divide_mul (h : R.coeff 0 ≠ 0) (Y : ℂ[X]) : ↑R * divide R Y = ↑Y := by
  rw [divide,← mul_assoc,PowerSeries.mul_inv_cancel _ (by rwa [constantCoeff_coe]),one_mul]

theorem scaled_bound (hr : Approx R) (h : R.coeff 0 ≠ 0)
    (hy : ∀ z : ℂ, ‖z‖ = 1 → ‖Y.eval z‖ ≤ ‖R.eval z‖) (N : ℕ) :
    energy (PowerSeries.C (R.coeff 0) * divide R Y) N ≤ ‖R.coeff 0‖^2 := by
  have he := hr.bound _ (divide_mul h Y) hy N
  simp only [energy,PowerSeries.coeff_C_mul,norm_mul,mul_pow,← mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) he

end TruthMines.LogarithmicLehmer
