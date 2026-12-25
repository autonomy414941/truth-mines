module

public import TruthMines.Results.AffineTriples.Thirds
public import TruthMines.Results.AffineTriples.HighStep
public import TruthMines.Results.AffineTriples.LowStep

/-! # Simultaneous induction on cardinality and diameter -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

def Estimates (X : ISet) :=
  GoodD X ∧ ∀ (Y : ISet) (d : ℤ), d % 3 ≠ 0 → GoodE X Y d

def Earlier (A X : ISet) :=
  A.card < X.card ∨ (A.card = X.card ∧ diam A < diam X)

private theorem bill_of {A B : ISet} (a : Estimates A) (b : Estimates B)
    {d e : ℤ} (hd : d%3 ≠ 0) (he : e%3 ≠ 0) :
    Bill A B (extra A B d + extra B A e) :=
  ⟨d,e,hd,he,a.2 B d hd,b.2 A e he,rfl⟩

private theorem base_D {X : ISet} (h : X.card ≤ 1) : GoodD X := by
  have hw : wt X ≤ 1 := by unfold wt; exact_mod_cast h
  have hg : -defect X/2 ≤ 1 := by
    unfold defect
    nlinarith only [cap_ends X X X 0,hw,wt_nonneg X]
  exact ⟨hg.trans (by unfold ceiling; norm_num),fun hx => by linarith only [hg,wt_pos hx]⟩

private theorem obtain_D (X : ISet) (ih : ∀ A, Earlier A X → Estimates A) : GoodD X := by
  rcases le_or_gt X.card 1 with h | h
  · exact base_D h
  by_cases H : ∀ i, wt (third X i) < wt X
  · have g (i : ℤ) := ih (third X i) (Or.inl (Nat.cast_lt (α := ℝ) |>.mp (H i)))
    exact combine_bills (g 0).1 (g 1).1 (g 2).1 (H 0) (H 1) (H 2)
      (bill_of (g 0) (g 1) (d := 1) (e := -1) (by decide) (by decide))
      (bill_of (g 0) (g 2) (d := 2) (e := -2) (by decide) (by decide))
      (bill_of (g 1) (g 2) (d := 1) (e := -1) (by decide) (by decide))
      (third_total X) (defect_thirds X)
  · push Not at H
    obtain ⟨i,hi⟩ := H
    obtain ⟨hc,hd,_,imp⟩ := third_descent X i h hi
    exact imp (ih _ (Or.inr ⟨hc,hd⟩)).1

private theorem normalized_E (X : ISet) (ih : ∀ A, Earlier A X → Estimates A)
    (hD : GoodD X) (Y : ISet) (d : ℤ) (hd : d%3 ≠ 0) (he : d%4 = 0) : GoodE X Y d := by
  rcases le_total (wt X) (wt Y) with hz | hz
  · exact goodE_up hd hz
  rcases Y.eq_empty_or_nonempty with hy | hy
  · subst Y
    exact goodE_empty X d hD
  rcases le_or_gt X.card 1 with h | h
  · have hw : wt X ≤ 1 := by unfold wt; exact_mod_cast h
    exact goodE_up hd (hw.trans (wt_pos hy))
  obtain ⟨p,q,hop,hxy⟩ := order_halves X
  rcases (slice X 2 p).eq_empty_or_nonempty with hp | hp
  · have e := single_half hop hp
    obtain ⟨hc,hdiam⟩ := half_descent e h
    have H := ih (lowerSet X 2 q) (Or.inr ⟨hc,hdiam⟩)
    exact half_transfer e (e := d/2) (by omega) hz (H.2 _ _ (by omega))
  have hx := wt_pos hp
  have ha := ih (slice X 2 p) (.inl (strictly_smaller hop.rev (hx.trans hxy)))
  have hb := ih (slice X 2 q) (.inl (strictly_smaller hop hx))
  rcases le_total (2*(wt X - wt Y)) (3 * wt (slice X 2 p)) with hl | hl
  · exact low_step hop (turn_mod hd) rfl he hx hxy hz hl hD ha.1 hb.1
  · exact (high_step hop (turn_mod hd) rfl he hx hxy (wt_pos hy) hl hD ha.1 hb.1
      (hb.2 _ d hd)).1

/-- Translate the middle set so the shift is zero modulo four and retains
its residue modulo three. -/
private theorem step (X : ISet) (ih : ∀ A, Earlier A X → Estimates A) : Estimates X := by
  have hD := obtain_D X ih
  refine ⟨hD,fun Y d hd => ?_⟩
  have e : liftSet X 1 0 = X := by simp [liftSet]
  have f : liftSet (liftSet Y 1 (-d)) 1 d = Y := by
    simp [liftSet,image_image,Function.comp_def]
  have H := normalized_E X ih hD (liftSet Y 1 (-d)) (4*d) (by omega) (by omega)
  have G := goodE_lift _ _ (by decide : (1:ℤ) ≠ 0)
    (i := 0) (j := d) (d := d) (by omega) H
  rwa [e,f] at G

/-- The uniform bounds for every integer set, including the empty set. -/
theorem estimates (X : ISet) : Estimates X := by
  have wf := InvImage.wf (fun A : ISet => (A.card,diam A))
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  induction X using WellFounded.induction wf with
  | h X ih =>
    apply step X
    intro A h
    apply ih
    rcases h with h | ⟨hc,hd⟩
    · exact Prod.Lex.left _ _ h
    · change Prod.Lex (· < ·) (· < ·) (A.card,diam A) (X.card,diam X)
      rw [hc]
      exact Prod.Lex.right _ hd

end TruthMines.Results.AffineTriples
