module

public import TruthMines.Results.Sandglass.Vertex
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Core.InformationTheory.SubsetEntropy

/-!
# Extending a test of pairs of knots to the continuous square

After the entropy and insertion-cost bounds on an interval, the
remaining dependence on that coordinate is convex. The quadratic
coefficient is a positive multiple of the other entropy height.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

namespace Grid

open TruthMines.Core.InformationTheory.Grid

def score (a b : Vertex) :=
  (0.576*a.x + 0.212*a.x^2)*b.h + (0.576*b.x + 0.212*b.x^2)*a.h -
  0.488*(a.x*b.g + b.x*a.g) + 0.090619*((1-a.x)*b.x + (1-b.x)*a.x) +
  0.578565*(odds*a.x*b.x) - 0.092649*(1+odds*a.x*b.x)

theorem score_swap (a b : Vertex) : score a b = score b a := by
  unfold score
  ring

/-- Multiply the inequality by 7 · 10⁶ · scale³. -/
def test (a b : Knot) : Bool :=
  (7000*((576*scale+212*a.x)*a.x*b.h + (576*scale+212*b.x)*b.x*a.h) +
    7*90619*scale^2*(a.x+b.x) + 13*578565*scale*a.x*b.x).ble
  (7000*488*scale*(a.x*b.g + b.x*a.g) + 14*90619*scale*a.x*b.x +
    92649*scale*(7*scale^2+13*a.x*b.x))

theorem test_valid {a b : Knot} (h : test a b = true) : score a.v b.v ≤ 0 := by
  rw [test,Nat.ble_eq] at h
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hh
  have hs := scale_pos
  simp only [score,Knot.v,odds,TruthMines.Core.InformationTheory.Grid.val]
  field_simp
  linarith only [hh]

theorem interpolate {a b : Knot} {l : Line} (ha : a.good = true) (hb : b.good = true)
    (hl : l.good = true) (hla : l.fits a = true) (hlb : l.fits b = true)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hax : a.v.x ≤ x) (hxb : x ≤ b.v.x)
    (c : Vertex) (hc : 0 ≤ c.x) (hh : 0 ≤ c.h)
    (hac : score a.v c ≤ 0) (hbc : score b.v c ≤ 0) : score (point x) c ≤ 0 := by
  have mix : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t=1 ∧ s*a.v.x+t*b.v.x = x := by
    rcases hax.eq_or_lt with he|hlt
    · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by simpa using he⟩
    have hr : 0 < b.v.x-a.v.x := sub_pos.mpr (hlt.trans_le hxb)
    exact ⟨(b.v.x-x)/(b.v.x-a.v.x),(x-a.v.x)/(b.v.x-a.v.x),
      div_nonneg (sub_nonneg.mpr hxb) hr.le,div_nonneg (sub_nonneg.mpr hlt.le) hr.le,
      by field_simp; ring,by field_simp; ring⟩
  obtain ⟨s,t,hs,ht,hst,he⟩ := mix
  have hH : binEntropy x ≤ s*a.v.h + t*b.v.h := by
    refine (l.majorant hl hx hx1).trans (le_trans (le_of_eq ?_)
      (add_le_add (mul_le_mul_of_nonneg_left (Line.fitted hla ha) hs)
        (mul_le_mul_of_nonneg_left (Line.fitted hlb hb) ht)))
    unfold Line.eval
    linear_combination -TruthMines.Core.InformationTheory.Grid.val l.z * hst + (TruthMines.Core.InformationTheory.Grid.val l.z-TruthMines.Core.InformationTheory.Grid.val l.o)*he
  have hG : s*a.v.g + t*b.v.g ≤ phi (odds*x) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (Knot.lower ha) hs)
      (mul_le_mul_of_nonneg_left (Knot.lower hb) ht)).trans ?_
    have h₁ := mul_nonneg odds_pos.le (val_nonneg a.x)
    have h₂ := mul_nonneg odds_pos.le (val_nonneg b.x)
    refine (phi_mix h₁ h₂ hs ht hst).trans_eq (congrArg phi ?_)
    change s*(odds*a.v.x) + t*(odds*b.v.x) = odds*x
    linear_combination odds*he
  have h2 : x^2 ≤ s*a.v.x^2+t*b.v.x^2 := by
    linarith only [mul_nonneg hs (sq_nonneg (a.v.x-x)),mul_nonneg ht (sq_nonneg (b.v.x-x)),
      congrArg (· * x) he,congrArg (· * x^2) hst]
  have hsc := mul_nonpos_of_nonneg_of_nonpos hs hac
  have htc := mul_nonpos_of_nonneg_of_nonpos ht hbc
  simp only [score,point] at hsc htc ⊢
  linear_combination
    hsc + htc + (0.576*c.x+0.212*c.x^2)*hH + (0.488*c.x)*hG + (0.212*c.h)*h2 -
    (0.090619*c.x - 0.092649)*hst -
    (0.576*c.h-0.488*c.g+0.090619*(1-2*c.x)+(0.578565-0.092649)*odds*c.x)*he

end Grid

end TruthMines.Sandglass
