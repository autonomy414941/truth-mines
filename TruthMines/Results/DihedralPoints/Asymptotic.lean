module

public import TruthMines.Results.DihedralPoints.Constant

/-!
# Campana points of signature (2,2,k) with k-full sum

The leading term is positive for every k ≥ 2. We sum the weighted
absolute error at weight zero to obtain a power-saving remainder.
-/

@[expose] public section

open Filter Finset TruthMines.Core.NumberTheory.Campana Real
open scoped Topology

noncomputable section

namespace DihedralPoints

variable {k : ℕ} {δ : ℝ}

lemma variation_zero (hk : 2 ≤ k) (hδ : 0 < δ) (hd : heightPower k * δ < gain k) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      Summable (fun f : Form => |(#(slice k B f) : ℝ) - coefficient k f * B^(1/(k : ℝ))|) ∧
      (∑' f : Form, |(#(slice k B f) : ℝ) - coefficient k f * B^(1/(k : ℝ))|) ≤
        K * B^(1/(k : ℝ)-δ) := by
  have h (B : ℝ) : error k 0 B =
      fun f : Form => |(#(slice k B f) : ℝ) - coefficient k f * B^(1/(k : ℝ))| := by
    funext f
    simp [error]
  simpa only [h] using variation hk (le_refl 0) hδ (by linarith)

theorem power_saving (hk : 2 ≤ k) (hδ : 0 < δ) (hd : heightPower k * δ < gain k) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(triples k B) : ℝ) - constant k * B^(1/(k : ℝ))| ≤ K * B^(1/(k : ℝ)-δ) := by
  obtain ⟨K,hK,h⟩ := variation_zero hk hδ hd
  refine ⟨K,hK,?_⟩
  intro B hB
  have he := (slice_card k B).sub ((summable_coefficient hk).hasSum.mul_right (B^(1/(k : ℝ))))
  rw [constant,← he.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans ?_
  simpa only [Real.norm_eq_abs] using (h B hB).2

theorem asymptotic (hk : 2 ≤ k) :
    Tendsto (fun B : ℝ => (#(triples k B) : ℝ) / B^(1/(k : ℝ))) atTop (𝓝 (constant k)) := by
  obtain ⟨δ,hδ,he⟩ := choose_saving (show 0 < k by omega) (gain_pos (by omega))
  obtain ⟨_,_,h⟩ := power_saving hk hδ (by linarith)
  exact limit_of_saving hδ h

end DihedralPoints
