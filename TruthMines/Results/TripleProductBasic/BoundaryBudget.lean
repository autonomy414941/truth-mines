/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.EnvelopeRate
public import TruthMines.Results.TripleProductBasic.FrequencyFibers

/-!
# Changing the allocation at the first boundary

If the original auxiliary order is too large, use the frame whose
box is already filled. This keeps every exponent nonnegative.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

variable {v} {P : Parameters} {R t : ℝ} {s : Label} {n : ℤ} {r : Raw}

private lemma reallocate {x : Base} (hx : x ∈ members s) (hy : upperBound x ≤ n)
    (hr : r.Usable) (he : label r.point = s) :
    ∃ y : Base, (label y).k = s.k ∧ (size y.T : ℤ) ≤ n ∧ size y.T ≤ size r.1.l := by
  by_cases hl : (size r.1.l : ℤ) ≤ n
  · refine ⟨auxiliary r,?_,hl,le_rfl⟩
    rw [← auxiliary_eq r hr,he]
  · have ht := (upper_iff.mp hy).1
    exact ⟨x,by rw [(mem_members.mp hx).2],ht,by omega⟩

private lemma time_bound (ha : r.anchor) (hd : r.point.dominant (orderAt r.point n))
    {y : Base} (he : (label y).k = (label r.point).k) :
    r.1.length + (orderAt r.point n).natAbs ≤ 16 * ((orderAt y n).toNat + y.mass) := by
  have h₁ := r.anchor_bound ha
  have h₂ := r.mass ha.1
  have h₃ := charge_bound (r.integral ha.1) hd
  have h₄ : degreeAt r.point (orderAt r.point n) = degreeAt y (orderAt y n) := by
    rw [charge_order,charge_order,charge,charge,he]
  unfold degreeAt at h₃ h₄
  unfold Table.length
  omega

public lemma boundary_budget (hc : P.cone (rootQ v)) (hR : 0 < R)
    (ht : 0 < t) (ht' : t < 1) (hb : Rate v P R t)
    (hn : lower s ≤ n) (hw : ∃ x ∈ members s, upperBound x ≤ n)
    (ha : r.anchor) (he : label r.point = s) :
    P.budget v R r.point (orderAt r.point n) * rootQ v ^ (-(size r.1.l : ℤ)) ≤
      t ^ r.1.length * t ^ (orderAt r.point n).natAbs := by
  obtain ⟨x,hx,hy⟩ := hw
  obtain ⟨y,hk,hn',hl⟩ := reallocate hx hy ha.1 he
  have hd := (dominant_order (r.integral ha.1)).mpr (by rwa [he] : lower (label r.point) ≤ n)
  have hp : 0 ≤ orderAt y n := sub_nonneg.mpr hn'
  have hs := root_pos v
  have hq : 0 ≤ P.budget v R r.point (orderAt r.point n) := by
    unfold Parameters.budget
    exact mul_nonneg (zpow_nonneg (by positivity) _) (prod_nonneg (fun _ _ => by positivity))
  have hk' : (label y).k = (label r.point).k := by rwa [he]
  apply (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (rootQ_pos v).le
    (show -(size r.1.l : ℤ) ≤ -(size y.T : ℤ) by omega)) hq).trans
  rw [budget_same hc hR hk'.symm]
  apply (budget_small hR ht hb _ hp).trans
  rw [← pow_add,← pow_mul]
  exact pow_le_pow_of_le_one ht.le ht'.le (time_bound ha hd hk')

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
