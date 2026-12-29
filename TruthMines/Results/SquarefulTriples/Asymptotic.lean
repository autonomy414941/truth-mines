module

public import TruthMines.Results.SquarefulTriples.Constant

/-!
# Primitive squareful triples with a power-saving error

The constant is a convergent sum of the limits for the individual
squarefree-part labels. The same power saving controls the sum of
the absolute errors across all labels.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

variable {δ : ℝ}

lemma variation_zero (hδ : 0 < δ) (hd : δ < 1/288) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      Summable (fun f : Form => |(#(f.fiber B) : ℝ) - f.coefficient * √B|) ∧
      (∑' f : Form, |(#(f.fiber B) : ℝ) - f.coefficient * √B|) ≤ K * B^(1/2-δ) := by
  have h (B : ℝ) : error 0 B = fun f : Form => |(#(f.fiber B) : ℝ) - f.coefficient * √B| := by
    funext f
    simp [error]
  simpa only [h] using variation (le_refl 0) hδ (by linarith)

theorem power_saving (hδ : 0 < δ) (hd : δ < 1/288) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(triples B) : ℝ) - constant * √B| ≤ K * B^(1/2-δ) := by
  obtain ⟨K,hK,h⟩ := variation_zero hδ hd
  refine ⟨K,hK,?_⟩
  intro B hB
  have he := (fiber_card B).sub (summable_coefficient.hasSum.mul_right (√B))
  rw [constant,← he.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans ?_
  simpa only [Real.norm_eq_abs] using (h B hB).2

lemma limit_of_saving {N : ℝ → ℝ} {c K : ℝ} (hδ : 0 < δ)
    (h : ∀ B : ℝ, 1 ≤ B → |N B - c * √B| ≤ K * B ^ (1 / 2 - δ)) :
    Tendsto (fun B => N B / √B) atTop (𝓝 c) := by
  have he := TruthMines.Core.NumberTheory.Campana.limit_of_saving
    (N := N) (c := c) (K := K) (e := 1 / 2) hδ
    (fun B hB => by simpa only [← Real.sqrt_eq_rpow] using h B hB)
  simpa only [← Real.sqrt_eq_rpow] using he

theorem label_limit (f : Form) :
    Tendsto (fun B : ℝ => (#(f.fiber B) : ℝ) / √B) atTop (𝓝 f.coefficient) := by
  obtain ⟨K,_,h⟩ := variation_zero (show (0 : ℝ) < 1/300 by norm_num) (by norm_num)
  apply limit_of_saving (K := K) (δ := 1/300) (by norm_num)
  intro B hB
  exact ((h B hB).1.le_tsum f (fun _ _ => abs_nonneg _)).trans (h B hB).2

theorem asymptotic :
    Tendsto (fun B : ℝ => (#(triples B) : ℝ) / √B) atTop (𝓝 constant) := by
  obtain ⟨_,_,h⟩ := power_saving (show (0 : ℝ) < 1/300 by norm_num) (by norm_num)
  exact limit_of_saving (by norm_num : (0 : ℝ) < 1/300) h

end SquarefulTriples
