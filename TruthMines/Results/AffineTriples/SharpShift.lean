module

public import TruthMines.Results.AffineTriples.Tight

/-! # Uniform shifted rounding for large endpoint sets -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

private theorem tight_mono {X Y : ISet} {q d e : ℤ} (h : slice X 2 q = X)
    (hd : d=2*e) (hy : Y.Nonempty) (hz : wt Y ≤ wt X)
    (hw : (10:ℝ)^80 ≤ wt X)
    (ih : (lowerSet Y 2 q).Nonempty → Tight (lowerSet X 2 q) (lowerSet Y 2 q) e) :
    Tight X Y d := by
  have hh := all_one_half Y h hd
  rcases (lowerSet Y 2 q).eq_empty_or_nonempty with h₀ | h₁
  · rw [h₀] at hh
    rw [show hits (lowerSet X 2 q) ∅ (lowerSet X 2 q) e = 0 by simp [hits,triples]] at hh
    have H := (estimates X).1.1
    unfold ceiling at H
    left
    rw [extra,budget_small hz,hh]
    have hmul := mul_le_mul_of_nonneg_left hz (wt_nonneg Y)
    have hmul' := mul_le_mul_of_nonneg_left (wt_pos hy) (wt_nonneg X)
    linarith only [H,hw,hmul,hmul']
  · have h₃ : wt (lowerSet X 2 q) = wt X :=
      (wt_lower X (by decide : (2:ℤ) ≠ 0) q).trans (congrArg wt h)
    have h₄ : defect (lowerSet X 2 q) = defect X := by
      have hh' := defect_lift (lowerSet X 2 q) (by decide : (2:ℤ) ≠ 0) q
      rw [lift_lower,h] at hh'
      exact hh'.symm
    have h₅ : wt (lowerSet Y 2 q) ≤ wt Y := by
      rw [wt_lower Y (by decide : (2:ℤ) ≠ 0)]
      exact Nat.cast_le.mpr (card_filter_le _ _)
    apply (ih h₁).transfer h₃ h₅ h₄
    rw [extra, extra, hh, h₃,h₄]
    linarith only [budget_mono (W := wt X) h₅]

private theorem tight_normal (X Y : ISet) (d : ℤ) (hd : d%3 ≠ 0) (he : d%4 = 0)
    (hw : (10:ℝ)^80 ≤ wt X) (hy : Y.Nonempty)
    (ih : ∀ A, diam A < diam X → (10:ℝ)^80 ≤ wt A →
      ∀ B, B.Nonempty → ∀ e : ℤ, e%3 ≠ 0 → Tight A B e) :
    Tight X Y d := by
  rcases le_total (wt X) (wt Y) with hz | hz
  · right
    exact ⟨by linarith only [hw,hz],X,rfl,rfl,by linarith only [extra_up hd hz]⟩
  obtain ⟨p,q,hop,hxy⟩ := order_halves X
  rcases (slice X 2 p).eq_empty_or_nonempty with hp | hp
  · have h := single_half hop hp
    have hcard : 1 < X.card := by
      have h' : (1:ℝ) < X.card := by change 1 < wt X; linarith only [hw]
      exact_mod_cast h'
    obtain ⟨_,hg⟩ := half_descent h hcard
    refine tight_mono h (e := d/2) (by omega) hy hz hw ?_
    have hw' : (10:ℝ)^80 ≤ wt (lowerSet X 2 q) := by
      rw [wt_lower X (by decide : (2:ℤ) ≠ 0),h]
      exact hw
    exact fun hn => ih _ hg hw' _ hn _ (by omega)
  rcases le_total (2*(wt X - wt Y)) (3 * wt (slice X 2 p)) with hl | hl
  · exact tight_low hop (turn_mod hd) rfl he hw hy (wt_pos hp) hxy hz hl
  · have g := high_step hop (turn_mod hd) rfl he (wt_pos hp) hxy (wt_pos hy) hl
      (estimates _).1 (estimates _).1 (estimates _).1 ((estimates _).2 _ _ hd)
    exact Or.inl (g.2 hw)

theorem tight_shift (X : ISet) (hw : (10:ℝ)^80 ≤ wt X) (Y : ISet) (hy : Y.Nonempty)
    (d : ℤ) (hd : d%3 ≠ 0) : Tight X Y d := by
  induction X using WellFounded.induction (measure diam).wf generalizing Y d with
  | h X ih =>
    let B := liftSet Y 1 (-d)
    have hb : B.Nonempty := hy.image _
    have ht := tight_normal X B (4*d) (by omega) (by omega) hw hb ih
    have e : liftSet X 1 0 = X := by simp [liftSet]
    have f : liftSet B 1 d = Y := by simp [B,liftSet,image_image,Function.comp_def]
    have eg := extra_lift X B (by decide : (1:ℤ) ≠ 0)
      (i := 0) (j := d) (d := d) (e := 4*d) (by omega)
    rw [e,f] at eg
    exact ht.transfer rfl (wt_lift Y (by decide : (1:ℤ) ≠ 0) (-d)).le rfl eg.le

end TruthMines.Results.AffineTriples
