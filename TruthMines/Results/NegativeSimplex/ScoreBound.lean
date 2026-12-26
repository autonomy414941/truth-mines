module

public import TruthMines.Results.NegativeSimplex.Entries
public import TruthMines.Results.NegativeSimplex.Maximum

/-!
# Bounding the second Gaussian chaos of the winner
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

theorem score_bound {N B M U : ℝ} (hn : 3 ≤ N) (hb : 0 ≤ B)
    (hbm : M ≤ B) (hfour : B^2 ≤ 3*N) (hv : B*(B-M) ≤ 16)
    (hu : U = M/(1-N⁻¹)) :
    N^2*(B-1)^2/((N-1)*(N-2)) ≤ U^2 - 2*U + 67 := by
  have hn₁ : 0 < N-1 := by linarith
  have hn₂ : 0 < N-2 := by linarith
  have hn₀ : 0 < N := by linarith
  have hf : (B-1)^2 ≤ 3*N := by
    rcases le_total B 1 with h|h <;> nlinarith
  have hw : N^2/((N-1)*(N-2)) ≤ 1 + 11/N := by
    field_simp
    nlinarith [sq_nonneg (N-3)]
  have he : N^2*(B-1)^2/((N-1)*(N-2)) ≤ (B-1)^2 + 33 := by
    calc
      _ = N^2/((N-1)*(N-2)) * (B-1)^2 := by ring
      _ ≤ (1+11/N)*(B-1)^2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ 11/N by positivity)
        rw [show 11/N*(3*N) = 33 by field_simp; ring] at h
        linarith
  have hm : M^2 - 2*M ≤ U^2 - 2*U + 1 := by
    have hu' : U*N-U = M*N := by
      have hh : 0 < 1-N⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
      have hh' := (eq_div_iff hh.ne').mp hu
      field_simp at hh'
      linarith
    have ht : 0 ≤ (2*N-1)*U^2 - 2*N*U + N^2 := by
      nlinarith [sq_nonneg (U-N), mul_nonneg hn₁.le (sq_nonneg U)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn₀)
    linarith only [ht, congrArg (fun z => z^2) hu', congrArg (fun z => N*z) hu']
  nlinarith [sq_nonneg (B-M)]
