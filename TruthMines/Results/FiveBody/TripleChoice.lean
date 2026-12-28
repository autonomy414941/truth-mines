module

public import TruthMines.Results.FiveBody.TripleChart

/-!
# Exhaustion of the configurations of a small triple
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

omit [Fintype ι] in
lemma canonical_small (p : Fin 5 ≃ ι) {x : Config ι} (r : Fin 3 ≃ Fin 3) (hr : canonical r)
    (hd : diameter x (p 0) (p 1) (p 2) ≤ D) :
    diameter x (reorder p r 0) (reorder p r 1) (reorder p r 2) ≤ D := by
  simp only [diameter,max_le_iff] at hd ⊢
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hd
  rcases hr with rfl|rfl|rfl
  · exact ⟨⟨h₁,h₂⟩,h₃⟩
  · exact ⟨⟨h₂,h₁⟩,(norm_sub_rev (x (p 1)) (x (p 2))).le.trans h₃⟩
  · exact ⟨⟨(norm_sub_rev (x (p 1)) (x (p 2))).le.trans h₃,
      (norm_sub_rev (x (p 0)) (x (p 2))).le.trans h₂⟩,
      (norm_sub_rev (x (p 0)) (x (p 1))).le.trans h₁⟩

omit [Fintype ι] in
lemma primary_or_crossed (hg : 2 ≤ G)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hd : diameter (q t) (p 0) (p 1) (p 2) ≤ G/v^2/2) :
    Crossed hm G v q u t ∨
    (Primary p G v (q t) ∧ ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ G/v^2) := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (show
    (‖q t (p 1)-q t (p 0)‖ ≤ G/v^2/2 ∧ ‖q t (p 2)-q t (p 0)‖ ≤ G/v^2/2) ∧
    ‖q t (p 2)-q t (p 1)‖ ≤ G/v^2/2 by simpa only [diameter,max_le_iff] using hd)
  by_cases hh : Matched v (q t) (p 0) (p 1)
  · exact Or.inr ⟨⟨hh,h₁.trans (half_le_self (div_nonneg (by linarith) (sq_nonneg _)))⟩,
      triple_offset hm p q u t h₁ h₂⟩
  left
  have he : 1/v^2 < ‖q t (p 1)-q t (p 0)‖ := lt_of_not_ge fun h => hh (Or.inl h)
  have he₁ : 1/v^2 < ‖q t (p 2)-q t (p 0)‖ := he.trans_le (System.closest_iff.mp hc).1
  have he₂ : 1/v^2 < ‖q t (p 2)-q t (p 1)‖ := he.trans_le (System.closest_iff.mp hc).2
  have h₀₁ := p.injective.ne (by decide : (0:Fin 5) ≠ 1)
  have h₀₂ := p.injective.ne (by decide : (0:Fin 5) ≠ 2)
  have h₁₂ := p.injective.ne (by decide : (1:Fin 5) ≠ 2)
  have hn : ¬ (Alone (1/v^2) (q t) (p 0) ∧ Alone (1/v^2) (q t) (p 1)) :=
    fun h => hh (Or.inr h)
  rcases not_and_or.mp hn with h|h
  · unfold Alone at h
    push Not at h
    obtain ⟨j,hj,hx⟩ := h
    have hj₁ : j ≠ p 1 := by rintro rfl; exact hx.not_ge he.le
    have hj₂ : j ≠ p 2 := by rintro rfl; exact hx.not_ge he₁.le
    exact crossed_of_partner hm p hg hj h₀₁ hj₁ h₀₂ hj₂ h₁₂ hx h₁ h₂
  · unfold Alone at h
    push Not at h
    obtain ⟨j,hj,hx⟩ := h
    rw [norm_sub_rev] at he h₁
    have hj₀ : j ≠ p 0 := by rintro rfl; exact hx.not_ge he.le
    have hj₂ : j ≠ p 2 := by rintro rfl; exact hx.not_ge he₂.le
    exact crossed_of_partner hm p hg hj h₀₁.symm hj₀ h₁₂ hj₂ h₀₂ hx h₁ h₃

omit [Fintype ι] in
theorem triple_choice (hm : ∀ i, 0 < M i) (hg : 2 ≤ G)
    (hd : diameter (q t) (p 0) (p 1) (p 2) ≤ G/v^2/2) :
    Crossed hm G v q u t ∨ ∃ r : Fin 3 ≃ Fin 3,
      Primary (reorder p r) G v (q t) ∧
      ‖((labeled q u (reorder p r)).y (labelMasses M hm (reorder p r))).q t‖ ≤ G/v^2 := by
  obtain ⟨r,hc,_,hr⟩ := choose_closest hm p q u t
  exact (primary_or_crossed hg hc (canonical_small p r hr hd)).imp_right fun hh => ⟨r,hh⟩

end TruthMines.FiveBody
