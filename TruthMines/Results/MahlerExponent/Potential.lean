module

public import TruthMines.Results.MahlerExponent.Spacing
public import TruthMines.Core.NumberTheory.MahlerMeasure.LogarithmicKernel

/-!
# Bounding the diagonal and off-diagonal logarithmic energies
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


open Real
open Core.NumberTheory.MahlerMeasure.LogKernel (kernel cost kernel_chord kernel_self
  size_one size_pos)
open Core.NumberTheory.MahlerMeasure

def time (d : ℕ) : ℝ := 1/(d+1:ℝ)
theorem time_pos (d : ℕ) : 0 < time d := by unfold time; positivity

variable {d : ℕ} {T : ℝ} {p : Polynomial ℤ}

private theorem diagonal (d : ℕ) (x : ℂ) :
    kernel (LogKernel.point (time d) x) (LogKernel.point (time d) x) ≤ log (d+2:ℝ) := by
  simpa only [time, add_assoc, one_add_one_eq_two] using
    kernel_self (D := (d : ℝ) + 1) (by positivity) x

def smooth (z : Fin d → ℂ) (i : Fin d) := LogKernel.point (time d) (z i)
def potential (z : Fin d → ℂ) := LogKernel.energy univ (smooth z) (smooth z)

theorem potential_sum {z : Fin d → ℂ} (hi : Function.Injective z) :
    potential z ≤ 2*d*(∑ i, cost (z i)) + d^2*time d - spacing z + d*log (d+2:ℝ) := by
  have hh (i j : Fin d) : kernel (smooth z i) (smooth z j) ≤
      cost (z i) + cost (z j) + time d - log ‖z i - z j‖ +
      (if j = i then log (d+2:ℝ) else 0) := by
    by_cases he : j = i
    · subst j
      simp only [sub_self, norm_zero, log_zero, sub_zero, ite_true]
      exact (diagonal d _).trans (le_add_of_nonneg_left
        (add_nonneg (add_nonneg (log_nonneg (size_one _)) (log_nonneg (size_one _)))
          (time_pos d).le))
    · rw [ite_eq_right he, add_zero]
      have h := kernel_chord (time_pos d).le (time_pos d).le (hi.ne (Ne.symm he))
      rw [show (time d + time d) / 2 = time d by ring] at h
      exact h
  have hs : spacing z = ∑ i, ∑ j, log ‖z i - z j‖ := by
    apply sum_congr rfl
    intro i _
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp
  refine (sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) fun j _ => hh i j)).trans_eq ?_
  rw [hs]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
  ring

theorem potential_bound (P : RootData d T p) (hz : univ.val.map P.z = (overC p).roots)
    (hi : Function.Injective P.z) :
    potential P.z ≤ d * (1 + 4*log T + log (d+2:ℝ)) := by
  have hcost : ∑ i, cost (P.z i) ≤ log T := by
    have h := log_le_log (prod_pos fun i _ => size_pos (P.z i)) P.budget
    rwa [log_prod (fun i _ => (size_pos (P.z i)).ne')] at h
  have he : (d:ℝ)^2 * time d ≤ d := by
    unfold time
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    nlinarith
  linarith only [he, potential_sum hi, spacing_lower P hz hi,
    mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) d)]

end TruthMines.Results.MahlerExponent
