module

public import TruthMines.Results.DihedralPoints.Samples

/-!
# Counting integral lifts by primitive samples
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset
open scoped Classical

noncomputable section

namespace DihedralPoints

variable {f : Form} {k A : ℕ} {F : O f} {X : ℝ}

def regularLifts (k : ℕ) (B : ℝ) (F : O f) := (lifts k B F).filter Regular

lemma sample_count (hk : 0 < k) (hF : Admissible k F A) (hX : 0 < X) :
    ∑ i ∈ charts k F, #(samples k F A X i) = #(regularLifts k (X^(2*k)) F) := by
  rw [← card_sigma]
  apply card_bij (fun p _ => vector k F p.1 p.2)
  · rintro ⟨i,u⟩ h
    obtain ⟨hi,hu⟩ := mem_sigma.mp h
    exact mem_filter.mpr (vector_lift hk hF hX ((mem_charts hF.ne_zero).mp hi) hu)
  · rintro ⟨i,u⟩ h ⟨j,w⟩ g he
    obtain ⟨hi,hu⟩ := mem_sigma.mp h
    obtain ⟨hj,hw⟩ := mem_sigma.mp g
    have hh := vector_inj hF hX ((mem_charts hF.ne_zero).mp hi) hu
      ((mem_charts hF.ne_zero).mp hj) hw he
    change i = j ∧ u = w at hh
    obtain ⟨rfl,rfl⟩ := hh
    rfl
  · intro v hv
    obtain ⟨hl,hr⟩ := mem_filter.mp hv
    obtain ⟨i,hi,w,hw,e⟩ := vector_surj hk hF hX hl hr
    exact ⟨⟨i,w⟩,mem_sigma.mpr ⟨hi,hw⟩,e⟩

lemma sample_error (hk : 0 < k) (hF : Admissible k F A) (hX : 0 < X) :
    |(#(lifts k (X^(2*k)) F) : ℝ) -
      ∑ i ∈ charts k F, (#(samples k F A X i) : ℝ)| ≤
        (2 * (denom f F : ℝ) + 1)^2 := by
  have ht : regularLifts k (X^(2*k)) F ⊆ lifts k (X^(2*k)) F := filter_subset ..
  have hl : lifts k (X^(2*k)) F ⊆ regularLifts k (X^(2*k)) F ∪ box f (denom f F) := by
    intro v hv
    by_cases h : Regular v
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
    exact mem_union_right _ (((mem_lifts hk hF).mp hv).axis hk hF.ne_zero h)
  have he := (card_le_card hl).trans (card_union_le _ _)
  rw [← Nat.cast_sum,sample_count hk hF hX,abs_of_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card ht))),sub_le_iff_le_add']
  exact_mod_cast he.trans (Nat.add_le_add_left (card_box ..) _)

end DihedralPoints
