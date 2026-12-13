import TruthMines.DihedralPoints.Constant

/-!
# Campana points of signature (2,2,k) with k-full sum

The leading term is positive for every k ≥ 2. In addition to a
power-saving remainder we obtain a limiting distribution of the
three canonical coefficients.
-/

open Filter Finset SquarefulTriples Real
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

lemma limit_of_saving {N : ℝ → ℝ} {c K e : ℝ} (hδ : 0 < δ)
    (h : ∀ B : ℝ, 1 ≤ B → |N B - c * B^e| ≤ K * B^(e-δ)) :
    Tendsto (fun B => N B / B^e) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := (tendsto_rpow_neg_atTop hδ).const_mul K
  rw [mul_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
  have hb := zero_lt_one.trans_le hB
  have hs : 0 < B^e := by positivity
  rw [Real.norm_eq_abs,div_sub' hs.ne',mul_comm (B^e) c,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine (h B hB).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add hb,sub_eq_add_neg,add_comm e]

theorem label_limit (hk : 2 ≤ k) (f : Form) :
    Tendsto (fun B : ℝ => (#(slice k B f) : ℝ) / B^(1/(k : ℝ))) atTop (𝓝 (coefficient k f)) := by
  obtain ⟨δ,hδ,he⟩ := choose_saving (show 0 < k by omega) (gain_pos (by omega))
  obtain ⟨K,_,h⟩ := variation_zero hk hδ (by linarith)
  apply limit_of_saving (K := K) hδ
  intro B hB
  exact ((h B hB).1.le_tsum f (fun _ _ => abs_nonneg _)).trans (h B hB).2

theorem asymptotic (hk : 2 ≤ k) :
    Tendsto (fun B : ℝ => (#(triples k B) : ℝ) / B^(1/(k : ℝ))) atTop (𝓝 (constant k)) := by
  obtain ⟨δ,hδ,he⟩ := choose_saving (show 0 < k by omega) (gain_pos (by omega))
  obtain ⟨_,_,h⟩ := power_saving hk hδ (by linarith)
  exact limit_of_saving hδ h

end DihedralPoints
