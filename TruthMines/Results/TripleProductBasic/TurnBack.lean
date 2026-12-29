/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrameRotation

/-!
# The action on the entire tensor, including all zero corners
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

variable {v} {r : Rotation v} {w w' : Angles v} {s : Triple v} {ε : LocalField v}

private lemma other_corner (ha : aligned r) (T κ : Levels) (w : Angles v) (d : LocalField v)
    {a : Corner} (ht : a ≠ top) (hs : ∀ i, a ≠ tip i) :
    (turn v (coordinates v T κ w d) r).2 a = 0 := by
  have hz (b : Corner) (h : ∃ j, b j = 1 ∧ a j = 0) :
      tensorMatrix v r b a = 0 := by
    obtain ⟨j,hb,hj⟩ := h
    rw [tensorMatrix,Matrix.of_apply]
    apply prod_eq_zero (mem_univ j)
    rw [hb,hj,ha j]
  have ht' : tensorMatrix v r top a = 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
    exact hz _ ⟨j,rfl,by change a j ≠ 1 at hj; omega⟩
  have he (i : B) : tensorMatrix v r (tip i) a = 0 := by
    apply hz
    by_contra! hn
    have hh (j) (hj : j ≠ i) : a j = 1 := by
      have h := hn j (ite_eq_right hj)
      omega
    by_cases hi : a i = 1
    · apply ht
      exact funext fun j => if h : j = i then h.symm ▸ hi else hh j h
    · apply hs i
      funext j
      rw [tip]
      split
      · subst j
        omega
      · exact hh _ ‹_›
  simp only [turn_tensor,ht',he,mul_zero,sum_const_zero,add_zero]

public lemma restore_coordinates (ha : aligned r)
    (he : epsilon r = ε) (u : Angles v)
    (hr : ∀ i, (r.1 i).val.val 0 0 = 1 ∧ (r.1 i).val.val 0 1 = s i ∧
      ((r.1 i).val.val 1 1)⁻¹ = (u i).val.val)
    (hw : ∀ i, (w' i).val.val = ε * (u i).val.val * (w i).val.val)
    (T κ : Levels) (d : LocalField v) :
    turn v (coordinates v T κ w d) r = coordinates v T κ w'
      (ε*d + ∑ i, entry v (κ i) (w' i) * s i) := by
  apply Prod.ext
  · funext i j
    rw [turn_row]
    fin_cases j
    · change ((r.1 i)⁻¹).val.val 0 0 * _ = power v (T i)
      rw [inverse_first ha i (hr i).1,one_mul]
    · have hh : ((r.1 i)⁻¹).val.val 1 0 = 0 := ha.inv i
      change ((r.1 i)⁻¹).val.val 1 0 * _ = 0
      rw [hh,zero_mul]
  · funext a
    by_cases ht : a = top
    · subst a
      rw [ha.top_value,he,coordinate_top]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [(hr i).2.1,(hr i).2.2,entry,entry,hw]
      ring
    by_cases hs : ∃ i, a = tip i
    · obtain ⟨i,rfl⟩ := hs
      rw [ha.tip_value,he,coordinate_tip,ratio,(hr i).1,(hr i).2.2,entry,entry,hw]
      ring
    · push Not at hs
      rw [other_corner ha _ _ _ _ ht hs]
      simp [coordinates,ht,hs]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
