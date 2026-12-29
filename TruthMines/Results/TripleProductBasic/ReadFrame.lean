/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ReadBundle

/-!
# Inverting the frame construction and recovering the upper action
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Realization of arbitrary integral row translations and angular parameters
-/

section

variable {v}

private lemma one_matrix (u : Angular v) {s : LocalField v} (hs : ‖s‖ ≤ 1) :
    ∃ a : ↥(finitePlaceIntegralSubgroup 2 v), a.val.val 1 0 = 0 ∧ a.val.val 0 0 = 1 ∧
      a.val.val 0 1 = s ∧ a.val.val 1 1 = u.val.val⁻¹ := by
  let t : Fin 2 → (LocalField v)ˣ := ![1,u.val⁻¹]
  have ht : Gn.diag t ∈ finitePlaceIntegralSubgroup 2 v := by
    apply compact_diagonal
    intro i
    fin_cases i
    · exact norm_one
    · change ‖(u.val⁻¹).val‖ = 1
      rw [Units.val_inv_eq_inv_val,norm_inv,(Place.mem_subgroup_fin v _).mp u.property,inv_one]
  have hu : line v s ∈ finitePlaceIntegralSubgroup 2 v :=
    compact_root (by decide : (0 : Fin 2) ≠ 1) hs
  refine ⟨⟨_,Subgroup.mul_mem _ ht hu⟩,?_⟩
  have he (i j) : (Gn.diag t * line v s).val i j =
      (t i).val * Matrix.transvection (0 : Fin 2) 1 s i j :=
    Matrix.diagonal_mul _ _ _ _
  simp [he,t,Matrix.transvection,Units.val_inv_eq_inv_val]

public lemma frame_rotation (u : Angles v) {ε : LocalField v} (he : ‖ε‖ = 1)
    {s : Triple v} (hs : ∀ i, ‖s i‖ ≤ 1) :
    ∃ r : Rotation v, aligned r ∧ epsilon r = ε ∧
      ∀ i, (r.1 i).val.val 0 0 = 1 ∧ (r.1 i).val.val 0 1 = s i ∧
        ((r.1 i).val.val 1 1)⁻¹ = (u i).val.val := by
  choose a ha hb hc hd using fun i => one_matrix (u i) (hs i)
  obtain ⟨z,hz⟩ := unit_angle ε he
  let r : Rotation v := (a,z * ∏ i, u i)
  refine ⟨r,ha,?_,fun i => ⟨hb i,hc i,by simp only [r,hd,inv_inv]⟩⟩
  have hq : (∏ i, u i).val.val = ∏ i, (u i).val.val := by
    simp only [Fin.prod_univ_three,Subgroup.coe_mul,Units.val_mul]
  have hn : (∏ i, (u i).val.val) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => Units.ne_zero _
  simp only [epsilon,r,Subgroup.coe_mul,Units.val_mul,hz,hq,hd,prod_inv_distrib,
    mul_inv_cancel_right₀ hn]

public lemma inverse_first {r : Rotation v} (ha : aligned r) (i : B)
    (hh : (r.1 i).val.val 0 0 = 1) : ((r.1 i)⁻¹).val.val 0 0 = 1 := by
  have ht : ((r.1 i)⁻¹).val.val * (r.1 i).val.val = 1 :=
    congrArg (fun z : FinitePlaceGL 2 v => z.val) (inv_mul_cancel (r.1 i).val)
  have he := congrArg (fun M => M 0 0) ht
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,ha i,hh,mul_one,mul_zero,add_zero,
    Matrix.one_apply_eq] using he

end

/-!
## The action on the entire tensor, including all zero corners
-/

section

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

end

/-!
## The compact root tests force support and row periodicity

The vanishing at a nonintegral index is forced by the conductor,
including at residue characteristic two.
-/

section

variable {v} {F : Bundle v} {f : Section v} {ξ : Scale v} (hl : Lifts ξ f F)
include hl

public lemma simple_action (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v)
    {s t : Triple v} (hs : ∀ i, ‖s i‖ ≤ 1) (ht : ∀ i, ‖t i‖ ≤ 1) :
    phase v ξ (-(∑ i, power v ((x.T i : ℤ) - 2*x.a i - x.b i) * s i)) *
      f x w (fun i => y i + power v ((x.a i : ℤ) - x.b i) * t i) d = f x w y d := by
  choose a k he h₁ h₂ using fun i => compact_shift (x.diagonal i) (hs i) (ht i)
  let u : Uppers v := fun i => Upper.translate (y i)
  have hm : matrixTuple (u*a) x.diagonal 1 = matrixTuple u x.diagonal k := by
    funext i
    simp only [matrixTuple,Pi.mul_apply,Subgroup.coe_mul,Pi.one_apply,Subgroup.coe_one,
      mul_one,mul_assoc,he]
  have hc : TruthMines.Results.TripleProductBasic.charge v ξ x.T (u*a) =
      phase v ξ (-(∑ i, power v ((x.T i : ℤ) - 2*x.a i - x.b i) * s i)) := by
    simp only [TruthMines.Results.TripleProductBasic.charge,u,Pi.mul_apply,Upper.first,
      Upper.translate_first,zero_add,h₁,← mul_assoc,← power_add]
    have hi (i) : (x.T i : ℤ) + (x.diagonal i 0 - x.diagonal i 1) =
        (x.T i : ℤ) - 2*x.a i - x.b i := by
      simp [Base.diagonal]
      ring
    simp only [hi]
  have hf := hl.at_point x w d (u*a) 1
  rw [hm,hl.at_point,hc] at hf
  have hy : lastRoot u = y := funext fun i => Upper.translate_second _
  have ha : lastRoot (u*a) = fun i => y i + power v ((x.a i : ℤ) - x.b i) * t i := by
    funext i
    rw [lastRoot,Pi.mul_apply,Upper.second,h₂]
    exact congrArg (· + _) (Upper.translate_second _)
  rw [ha,hy] at hf
  simpa only [u,TruthMines.Results.TripleProductBasic.charge,Upper.translate_first,mul_zero,sum_const_zero,
    neg_zero,AddChar.map_zero_eq_one,one_mul] using hf.symm

public lemma periodic (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v)
    {t : Triple v} (ht : ∀ i, ‖t i‖ ≤ 1) :
    f x w (fun i => y i + power v ((x.a i : ℤ) - x.b i) * t i) d = f x w y d := by
  simpa using simple_action hl x w y d (s := 0) (by simp) ht

public lemma forced {x : Base} {w : Angles v} {y : Triple v} {d : LocalField v}
    (h : f x w y d ≠ 0) : x.integral := by
  intro i
  by_contra hh
  let l := power v ((x.T i : ℤ) - 2*x.a i - x.b i)
  have hn : 1 < ‖-l‖ * v.step ^ (0 : ℤ) := by
    rw [norm_neg,zpow_zero,mul_one]
    unfold l
    rw [norm_power,← zpow_zero v.step]
    exact lt_of_not_ge (by rw [step_cmp]; omega)
  obtain ⟨z,hz,hne⟩ := detect_outside v ξ hn
  let s : Triple v := Pi.single i z
  have hs (j : B) : ‖s j‖ ≤ 1 := by
    by_cases he : j = i
    · simpa [s,he] using (mem_lattice_iff v _ _).mp hz
    · simp [s,he]
  have ht := simple_action hl x w y d hs (t := 0) (by simp)
  have he : (∑ j, power v ((x.T j : ℤ) - 2*x.a j - x.b j) * s j) = l*z := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [s,l]
    · intro j _ hj
      simp [s,hj]
  apply hne
  apply mul_right_cancel₀ h
  simpa only [he,Pi.zero_apply,mul_zero,add_zero,one_mul,neg_mul] using ht

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
