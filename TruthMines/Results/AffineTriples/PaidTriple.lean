module

public import TruthMines.Results.AffineTriples.PaidPair

/-! # The absolute deficit bound at a genuine three-way split -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

private theorem sorted_bills {X A B C : ISet} {u v w : ℝ} (hb : GoodD B)
    (hu : Bill A B u) (hv : Bill A C v) (hw : Bill B C w)
    (h₁ : wt B ≤ wt A) (h₂ : wt C ≤ wt B)
    (hs : wt A < wt X) (ht : wt X = wt A + wt B + wt C)
    (he : -defect X = u + v + w) : GoodD X := by
  have hn : 1 ≤ wt B := by
    have hh : 0 < wt B := by linarith only [h₂,hs,ht]
    unfold wt at hh
    exact wt_pos (card_pos.mp (by exact_mod_cast hh))
  have h₃ := h₂.trans h₁
  refine ⟨?_,fun _ => ?_⟩
  · rcases le_total (wt B) ((10:ℝ)^16) with h | h
    · have h' : w ≤ moderate := by unfold moderate; linarith only [hw.linear h₂,h]
      linarith only [hu.saving h₁ hn,hv.bounded h₃,h',he]
    · linarith only [hu.large h₁ h,hv.bounded h₃,hw.with_reverse h₂ hb,he]
  · linarith only [hu.linear h₁,hv.linear h₃,hw.linear h₂,he,ht,hn,wt_nonneg C]

/-- At most one of the two lower neighbors of the largest class can consume
its full allowance. Sort just the three masses and use both directions. -/
theorem sort_bills {X A B C : ISet} {u v w : ℝ} {P : Prop}
    (da : GoodD A) (db : GoodD B) (dc : GoodD C)
    (ha : wt A < wt X) (hb : wt B < wt X) (hc : wt C < wt X)
    (ab : Bill A B u) (ac : Bill A C v) (bc : Bill B C w)
    (ht : wt X = wt A + wt B + wt C)
    (he : -defect X = u + v + w)
    (resolve : ∀ {L M N : ISet} {s t r : ℝ}, GoodD M →
      Bill L M s → Bill L N t → Bill M N r →
      wt M ≤ wt L → wt N ≤ wt M → wt L < wt X →
      wt X = wt L + wt M + wt N → -defect X = s + t + r → P) : P := by
  rcases le_total (wt B) (wt A) with h₁ | h₁
  · rcases le_total (wt C) (wt B) with h₂ | h₂
    · exact resolve db ab ac bc h₁ h₂ ha
        (by linarith only [ht]) (by linarith only [he])
    rcases le_total (wt C) (wt A) with h₃ | h₃
    · exact resolve dc ac ab bc.flip h₃ h₂ ha
        (by linarith only [ht]) (by linarith only [he])
    · exact resolve da ac.flip bc.flip ab h₃ h₁ hc
        (by linarith only [ht]) (by linarith only [he])
  · rcases le_total (wt C) (wt A) with h₂ | h₂
    · exact resolve da ab.flip bc ac h₁ h₂ hb
        (by linarith only [ht]) (by linarith only [he])
    rcases le_total (wt C) (wt B) with h₃ | h₃
    · exact resolve dc bc ab.flip ac.flip h₃ h₂ hb
        (by linarith only [ht]) (by linarith only [he])
    · exact resolve db bc.flip ac.flip ab.flip h₃ h₁ hc
        (by linarith only [ht]) (by linarith only [he])

theorem combine_bills {X A B C : ISet} {u v w : ℝ}
    (da : GoodD A) (db : GoodD B) (dc : GoodD C)
    (ha : wt A < wt X) (hb : wt B < wt X) (hc : wt C < wt X)
    (ab : Bill A B u) (ac : Bill A C v) (bc : Bill B C w)
    (ht : wt X = wt A + wt B + wt C)
    (he : -defect X = u + v + w) : GoodD X :=
  sort_bills da db dc ha hb hc ab ac bc ht he (fun hb => sorted_bills hb)

end TruthMines.Results.AffineTriples
