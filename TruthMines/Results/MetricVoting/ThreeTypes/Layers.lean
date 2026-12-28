module

public import TruthMines.Results.MetricVoting.ThreeTypes.Bias
public import TruthMines.Results.MetricVoting.ThreeTypes.Paired
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite tests control every bias -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes.Ballots.Pass

open Finset
open scoped Classical

variable {C : Type} [Fintype C] {a D : Vec} {p : Lottery C} {L A B H : ℝ}
  {v w d : I} {E : Ballots C} {i : C} {x : C → ℝ} {f : I → C → ℝ}

private theorem layers (pass : E.Pass a L p) (tr : Three v w d)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (hl : 0 ≤ L)
    (bias : Bias E.P x D f) (zero : x i = 0) (ne : E.X d ≠ i)
    (na : 0 ≤ A) (ab : A ≤ B) (bh : B ≤ H) (hi : ∀ j, x j ≤ H)
    (hv : ∀ j k, E.P v j ≤ E.P v k → x j - x k ≤ A)
    (hw : ∀ j k, E.P w j ≤ E.P w k → x j - x k ≤ B) :
    expect p (fun j => ∑ r, a r * f r j) ≤ L*(a v*A+a w*B+a d*H) := by
  let δ := min A (H-B)
  have dn : 0 ≤ δ := le_min na (sub_nonneg.mpr bh)
  have da : 0 ≤ A-δ := sub_nonneg.mpr (min_le_left _ _)
  have dd : 0 ≤ H-B-δ := sub_nonneg.mpr (min_le_right _ _)
  have h : expect p (fun j => ∑ r, a r * f r j) ≤
      A*expect p (E.single a i) + (B-A)*expect p (E.single a (E.X v)) +
      δ*expect p (E.second a d i) + (H-B-δ)*expect p (E.pair a d) := by
    unfold expect single second pair
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => sum_le_sum fun r _ => ?_
    have he := E.pointwise tr bias zero na ab bh hi hv hw r j
    unfold δ
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (p.nonneg j) (ha r))]
  rw [tr.sum] at hs
  have joint := pass.joint tr ha ((tr.sum a).trans hs) hl i ne
  linarith only [h,mul_le_mul_of_nonneg_left (pass.one ha hl i) da,
    mul_le_mul_of_nonneg_left (pass.leaders v) (sub_nonneg.mpr ab),
    mul_le_mul_of_nonneg_left joint dn,mul_le_mul_of_nonneg_left (pass.pairs d) dd,
    congrArg (fun q : ℝ => q*L*B) hs]

private theorem sorted (d : I) (D : Vec) : ∃ v w, Three v w d ∧ D v ≤ D w := by
  obtain ⟨i,hi⟩ := exists_ne d
  obtain ⟨j,hj⟩ := Three.third hi
  rcases le_total (D i) (D j) with h|h
  · exact ⟨i,j,hj.rot.rot.swap,h⟩
  exact ⟨j,i,hj.rot.rot,h⟩

theorem good (pass : E.Pass a L p)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (hl : 0 ≤ L) :
    Good E.P a L p := by
  intro x D f bias
  obtain ⟨i,hi⟩ := bias.zero
  obtain ⟨q,_,hmax⟩ := univ.exists_max_image x ⟨i,mem_univ _⟩
  have top (j : C) := hmax j (mem_univ _)
  by_cases eq : q = i
  · refine le_trans (b:=0) ?_ (mul_nonneg hl (sum_nonneg fun r _ => mul_nonneg (ha r) (bias.dn r)))
    refine sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (p.nonneg j)
      (sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (ha r) ?_)
    exact ((bias.suffix r j j le_rfl).trans (top j)).trans_eq (eq ▸ hi)
  obtain ⟨d,hd⟩ := E.split q i eq
  have ne : E.X d ≠ i := fun e => hd.not_ge (e ▸ E.top d q)
  have xd : x q ≤ D d := by simpa [hi] using bias.drop d q i hd.le
  obtain ⟨v,w,tr,le⟩ := sorted d D
  have cut (r : I) (j k : C) (h : E.P r j ≤ E.P r k) :
      x j - x k ≤ min (D r) (x q) :=
    le_min (bias.drop r j k h) ((sub_le_self _ (bias.nn _)).trans (top _))
  have low := pass.layers tr ha hs hl bias hi ne (le_min (bias.dn v) (bias.nn q))
    (min_le_min_right _ le) (min_le_right (D w) _) top (cut v) (cut w)
  rw [tr.sum (fun r => a r * D r)]
  exact low.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (ha v))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (ha w)))
      (mul_le_mul_of_nonneg_left xd (ha d))) hl)

end TruthMines.MetricVoting.ThreeTypes.Ballots.Pass
