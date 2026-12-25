module

public import TruthMines.Results.AngularLehmer.Statement
public import TruthMines.Results.AngularLehmer.Dilation

/-!
# Two square-sum estimates, with the smaller support on either side
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

def act (K : ℕ → ℕ → ℝ) (s : Finset ℕ) (u : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ s, K i j * u j

theorem mass_pos (s : Finset ℕ) (u : ℕ → ℝ) : 0 ≤ mass s u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) (u : ℕ → ℝ) : mass s u ≤ mass t u :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem schur {R : ℕ} (hR : 1 ≤ R) (s t : Finset ℕ) (u : ℕ → ℝ) :
    mass t (act (near R) s u) ≤ level R ^ 2 * mass s u := by
  have hn := zero_le_one.trans (level_one hR)
  have row (i : ℕ) : (act (near R) s u i)^2 ≤ level R * ∑ j ∈ s, near R i j * u j ^ 2 := by
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (f := near R i) (g := fun j => near R i j * u j ^ 2)
      (fun j _ => near_nonneg ..) (fun j _ => mul_nonneg (near_nonneg ..) (sq_nonneg _))
      (fun _ _ => le_of_eq (by ring))) ?_
    exact mul_le_mul_of_nonneg_right (near_row s R i)
      (sum_nonneg fun _ _ => mul_nonneg (near_nonneg ..) (sq_nonneg _))
  refine le_trans (sum_le_sum (s := t) (fun i _ => row i)) ?_
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn
  rw [mass,mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (near_col t R j) (sq_nonneg _)

/-- Total squared size of the entries. -/
def tailWeight (R : ℕ) (s t : Finset ℕ) := ∑ i ∈ t, ∑ j ∈ s, far R i j ^ 2

theorem tail_input (R : ℕ) (s t : Finset ℕ) :
    tailWeight R s t ≤ s.card * (2 / ((R : ℝ)+1)) := by
  unfold tailWeight
  rw [sum_comm]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s _ _ (fun j _ => far_col t R j)

theorem tail_output (R : ℕ) (s t : Finset ℕ) :
    tailWeight R s t ≤ t.card * (2 / ((R : ℝ)+1)) := by
  simpa only [nsmul_eq_mul,tailWeight] using sum_le_card_nsmul t _ _ (fun i _ => far_row s R i)

theorem tail (R : ℕ) (s t : Finset ℕ) (u : ℕ → ℝ) :
    mass t (act (far R) s u) ≤ tailWeight R s t * mass s u := by
  rw [tailWeight,sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq s (far R i) u

theorem act_nonneg {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (s : Finset ℕ) {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (i : ℕ) :
    0 ≤ act K s u i := sum_nonneg fun j _ => mul_nonneg (hK i j) (hu j)

theorem act_add (K : ℕ → ℕ → ℝ) (s : Finset ℕ) (u v : ℕ → ℝ) (i : ℕ) :
    act K s (fun j => u j + v j) i = act K s u i + act K s v i := by
  simp only [act,mul_add,sum_add_distrib]

theorem act_split (R : ℕ) (s : Finset ℕ) (u : ℕ → ℝ) (i : ℕ) :
    ∑ j ∈ s, (ratio i j : ℝ)⁻¹ * u j = act (near R) s u i + act (far R) s u i := by
  simp only [act,← sum_add_distrib,← add_mul,near_far]

theorem combine {u v w : ℕ → ℝ} {s : Finset ℕ}
    (hu : ∀ i ∈ s, 0 ≤ u i) (h : ∀ i ∈ s, u i ≤ v i + w i) :
    mass s u ≤ 2 * mass s v + 2 * mass s w := by
  unfold mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => by
    nlinarith only [sq_nonneg (v i - w i),pow_le_pow_left₀ (hu i hi) (h i hi) 2]

end TruthMines.Results.AngularLehmer
