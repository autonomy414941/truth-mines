module

public import TruthMines.Results.AffineTriples.SharpPair

/-! # The final ternary step with a unit budget per pair -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

private theorem forward {X Y : ISet} {u : ℝ} (h : Bill X Y u)
    (hx : (10:ℝ)^82 ≤ wt X) (hy : Y.Nonempty) (hxy : wt Y ≤ wt X) :
    u ≤ -(10:ℝ)^60 ∨
      (wt X ≤ 2*wt Y ∧ u ≤ 1 ∧ u - defect X/2 - defect Y/2 ≤
        2 - 3*missing Y/2 - defect Y/2) := by
  obtain ⟨d,e,hd,he,_,_,rfl⟩ := h
  have hr := extra_up he hxy
  rcases tight_shift X (by linarith only [hx]) Y hy d hd with h | ⟨hb,U,hw,hD,hm⟩
  · exact Or.inl (by linarith only [hr,h,missing_nonneg Y])
  · have g := reverse_credit U (hw.symm ▸ hx)
    exact Or.inr ⟨hb,by linarith only [hm,hr,missing_nonneg U,missing_nonneg Y],
      by linarith only [g,hm,hr,hD]⟩

private theorem empty_pay {X : ISet} {u : ℝ} (h : Bill X ∅ u) :
    u ≤ -defect X/2 := by
  obtain ⟨d,e,hd,he,_,_,rfl⟩ := h
  rw [extra_empty]
  have h := extra_up (X := ∅) (Y := X) he (by rw [wt_empty]; exact wt_nonneg X)
  linarith only [h, missing_nonneg ∅]

private theorem sorted_exact {X A B C : ISet} {u v w : ℝ}
    (hu : Bill A B u) (hv : Bill A C v) (hw : Bill B C w)
    (h₁ : wt B ≤ wt A) (h₂ : wt C ≤ wt B)
    (hs : wt A < wt X) (ht : wt X = wt A + wt B + wt C)
    (he : -defect X = u + v + w) (hx : (10:ℝ)^84 ≤ wt X) :
    -defect X ≤ 3 := by
  have ha : (10:ℝ)^82 ≤ wt A := by linarith only [ht,hx,h₁,h₂]
  have hn : B.Nonempty := by
    have hh : 0 < wt B := by linarith only [ht,h₂,hs]
    unfold wt at hh
    exact card_pos.mp (by exact_mod_cast hh)
  have hc := h₂.trans h₁
  have vc := hv.bounded hc
  have wc := hw.bounded h₂
  unfold ceiling at vc wc
  rcases forward hu ha hn h₁ with h | ⟨hh,hg,hab⟩
  · linarith only [he,h,vc,wc]
  have hb : (10:ℝ)^82 ≤ wt B := by linarith only [ht,hx,h₂,hh]
  rcases C.eq_empty_or_nonempty with h₀ | h₀
  · subst C
    linarith only [he,hab,empty_pay hv,empty_pay hw,reverse_credit B hb]
  · have h₃ : v ≤ 1 := by
      rcases forward hv ha h₀ hc with h | h
      · linarith only [h]
      · exact h.2.1
    have h₄ : w ≤ 1 := by
      rcases forward hw hb h₀ h₂ with h | h
      · linarith only [h]
      · exact h.2.1
    linarith only [he,hg,h₃,h₄]

/-- The diagonal-inclusive count has excess at most one over the exact
quadratic for every sufficiently large integer set. -/
theorem sharp_defect (X : ISet) (hx : (10:ℝ)^84 ≤ wt X) : -defect X ≤ 3 := by
  induction X using WellFounded.induction (measure diam).wf with
  | h X ih =>
    by_cases H : ∀ i, wt (third X i) < wt X
    · refine sort_bills (estimates _).1 (estimates _).1 (estimates _).1
        (H 0) (H 1) (H 2) (third_bill X 0 1 (by decide)) (third_bill X 0 2 (by decide))
        (third_bill X 1 2 (by decide)) (third_total X) (defect_thirds X) ?_
      intro A B C u v w _ hu hv hw h₁ h₂ hs ht he
      exact sorted_exact hu hv hw h₁ h₂ hs ht he hx
    · push Not at H
      obtain ⟨i,hi⟩ := H
      have hcard : 1 < X.card := by
        have h' : (1:ℝ) < X.card := by change 1 < wt X; linarith only [hx]
        exact_mod_cast h'
      obtain ⟨_,hd,hh,_⟩ := third_descent X i hcard hi
      rw [hh]
      exact ih _ hd (hx.trans hi)

end TruthMines.Results.AffineTriples
