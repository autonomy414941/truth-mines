module

public import TruthMines.Results.AffineTriples.Defect

/-! # Quantitative induction bounds for one set and a shifted pair -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

noncomputable section

/-- This threshold is chosen to make all comparisons elementary.
Sharp numerical constants are not needed for a bounded remainder. -/
def cutoff : ℝ := 10^22
def moderate : ℝ := 10^25
def ceiling : ℝ := 10^56

/-- Linear control supplies a reserve at small sets. The absolute bound
is used when the other residue class is absent or very small. -/
def GoodD (X : ISet) : Prop :=
  -defect X / 2 ≤ ceiling ∧ (X.Nonempty → -defect X / 2 ≤ 100 * wt X - 25)

/-- A large excess is possible in the induction only with a small partner.
It is then charged a fixed amount per pair of elements. -/
def Charge (W Z E : ℝ) : Prop :=
  E ≤ 100*W ∧ (E ≤ moderate ∨
    (E + W*Z/100000000000000 ≤ 100*W ∧ E + W*Z/100000000000000 ≤ ceiling))

def GoodE (X Y : ISet) (d : ℤ) := Charge (wt X) (wt Y) (extra X Y d)

theorem GoodD.linear {A : ISet} (h : GoodD A) : -defect A/2 ≤ 100 * wt A := by
  rcases A.eq_empty_or_nonempty with h₀ | h₁
  · subst A
    simp [defect, hits, triples]
  · linarith only [h.2 h₁]

theorem Charge.plain {W Z E : ℝ} (h : E ≤ 100*W) (g : E ≤ moderate) :
    Charge W Z E := ⟨h,Or.inl g⟩

theorem Charge.cheap {W Z E : ℝ} (hw : 0 ≤ W) (he : E ≤ 0) : Charge W Z E :=
  .plain (he.trans (by positivity)) (he.trans (by unfold moderate; positivity))

theorem Charge.empty {W E : ℝ} (hl : E ≤ 100*W) (hc : E ≤ ceiling) : Charge W 0 E :=
  ⟨hl,Or.inr (by simp [hl,hc])⟩

theorem Charge.of_small {W Z E : ℝ} (hw : W ≤ cutoff) (h : E ≤ 100*W) :
    Charge W Z E := by
  refine .plain h ?_
  unfold cutoff at hw
  unfold moderate
  linarith only [h,hw]

theorem extra_empty (X : ISet) (d : ℤ) : extra X ∅ d = -defect X/2 := by
  rw [extra, wt_empty, budget_small (wt_nonneg X)]
  simp [hits, triples]
  ring

theorem goodE_empty (X : ISet) (d : ℤ) (h : GoodD X) : GoodE X ∅ d := by
  rw [GoodE, extra_empty, wt_empty]
  exact Charge.empty h.linear h.1

theorem goodE_up {X Y : ISet} {d : ℤ} (hd : d%3 ≠ 0) (h : wt X ≤ wt Y) : GoodE X Y d :=
  Charge.cheap (wt_nonneg _) (by linarith only [extra_up hd h, missing_nonneg X])

end

end TruthMines.Results.AffineTriples
