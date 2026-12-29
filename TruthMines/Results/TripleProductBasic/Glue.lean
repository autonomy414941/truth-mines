/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Alignment
import Mathlib.Tactic.FinCases

/-!
# Gluing the physical section on the open orbit
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Compatibility of the tensor and matrix changes of frame

Normalize the first column to the specified power of the
uniformizer. The shear parameter has opposite signs in the last
tensor coordinate and in the two lower matrix rows.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

variable {r : Rotation v} {T κ T' κ' : Levels} {w w' : Angles v} {d d' : LocalField v}

public lemma frame_levels
    (h : turn v (coordinates v T κ w d) r = coordinates v T' κ' w' d') :
    aligned r ∧ T = T' ∧ κ = κ' := by
  have hr := aligned_of_row (r := r) (T := T) (κ := κ) (w := w) (d := d) (by
    intro i; rw [h]; rfl)
  have hu : Function.Injective (fun n : ℤ => v.step ^ (-n)) :=
    fun a b he => neg_injective ((zpow_right_strictMono₀ v.one_lt_step).injective he)
  refine ⟨hr,funext fun i => hu ?_,funext fun i => hu ?_⟩
  · dsimp only
    rw [← hr.row_norm T κ w d i,h]
    exact norm_power v _
  · dsimp only
    rw [← hr.tip_norm T κ w d i,h,coordinate_tip,norm_entry]

public lemma frame_first (h : turn v (coordinates v T κ w d) r = coordinates v T κ w' d')
    (i : B) : (r.1 i).val.val 0 0 = 1 := by
  have he := congrArg (fun a : Ambient v => a.1 i 0)
    (show turn v (coordinates v T κ w' d') r⁻¹ = coordinates v T κ w d by
      rw [← h,turn_mul,mul_inv_cancel,turn_one])
  change (turn v (coordinates v T κ w' d') r⁻¹).1 i 0 = power v (T i) at he
  rw [turn_row,Prod.fst_inv,Pi.inv_apply,inv_inv] at he
  exact mul_right_cancel₀ (show power v (T i) ≠ 0 from Units.ne_zero _) (he.trans (one_mul _).symm)

public lemma block_shear (hr : aligned r) (i : B) (ha : (r.1 i).val.val 0 0 = 1)
    (u : Angular v) (hu : u.val.val = ((r.1 i).val.val 1 1)⁻¹) :
    (block v r i)⁻¹ = shear v (-(r.1 i).val.val 0 1) * Gn.diag ![1,1,u.val] := by
  rw [inv_eq_iff_eq_inv,_root_.mul_inv_rev,← map_inv]
  let t : B → (LocalField v)ˣ := ![1,1,u.val]⁻¹
  have h₂ : (t 2).val = (r.1 i).val.val 1 1 := by
    change (u.val⁻¹).val = _
    rw [Units.val_inv_eq_inv_val,hu,inv_inv]
  have h₁ : (t 1).val = 1 := rfl
  have h₀ : (t 0).val = 1 := rfl
  have hb (a b : Fin 2) := block_lower r i a b
  have hc (a : Fin 2) := block_left r i a
  have hz : (shear v (-(r.1 i).val.val 0 1))⁻¹ = shear v ((r.1 i).val.val 0 1) := by
    apply Units.ext
    change Matrix.transvection (1 : B) 2 (- -((r.1 i).val.val 0 1)) = _
    rw [neg_neg]
    rfl
  rw [hz]
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  change (block v r i).val a b =
    (Matrix.diagonal (fun j => (t j).val) * Matrix.transvection (1 : B) 2 ((r.1 i).val.val 0 1)) a b
  rw [Matrix.diagonal_mul]
  induction a using Fin.cases <;> induction b using Fin.cases
  · simp [block_first,h₀,Matrix.transvection]
  · rename_i j
    fin_cases j <;> simp [block_first,h₀,Matrix.transvection]
  · rename_i j
    rw [hc]
    fin_cases j <;> simp [Matrix.transvection]
  · rename_i j l
    rw [hb]
    fin_cases j <;> fin_cases l <;> simp [Matrix.transvection,ha,hr i,h₁,h₂]

end Geometry

end

/-!
## Descent of the section under changes of frame

At negative row or fiber orders use zero. On the integral part the
Plücker factor and the simultaneous shear action are compatible
with every overlap.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

@[expose] public def prolong (F : Bundle v) (T κ : Levels) (w : Angles v)
    (d : LocalField v) (g : Groups v) : ℂ :=
  if 0 ≤ T ∧ 0 ≤ κ then
    (rootQ v : ℂ) ^ (-(∑ i, κ i)) * F (fun i => (T i).toNat) (fun i => (κ i).toNat) w d g
  else 0

public lemma unit_angle (a : LocalField v) (ha : ‖a‖ = 1) :
    ∃ u : Angular v, u.val.val = a := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; simp)
  exact ⟨⟨Units.mk0 _ hn,(Place.mem_subgroup_fin v _).mpr ha⟩,rfl⟩

private lemma transition {F : Bundle v} (hf : frameInvariant v F)
    {T κ : Levels} {w w' : Angles v} {d d' : LocalField v} {r : Rotation v}
    (he : turn v (coordinates v T κ w d) r = coordinates v T κ w' d') (g : Groups v) :
    prolong F T κ w' d' ((block v r)⁻¹ * g) = prolong F T κ w d g := by
  unfold prolong
  by_cases h : 0 ≤ T ∧ 0 ≤ κ
  swap
  · rw [ite_eq_right h,ite_eq_right h]
  rw [ite_eq_left h,ite_eq_left h]
  have hr := (frame_levels he).1
  have ha := frame_first he
  choose u hu using fun i => unit_angle (ratio r i) (hr.ratio_norm i)
  let s : Triple v := fun i => (r.1 i).val.val 0 1
  have hu' (i : B) : (u i).val.val = ((r.1 i).val.val 1 1)⁻¹ := by
    rw [hu,ratio,ha,one_mul]
  have hw (i : B) : (w' i).val.val = epsilon r * (u i).val.val * (w i).val.val := by
    have ht := hr.tip_value T κ w d i
    rw [he,coordinate_tip,entry,entry] at ht
    apply mul_left_cancel₀ (show power v (κ i) ≠ 0 from Units.ne_zero _)
    rw [ht,hu]
    ac_rfl
  have hd : d' = epsilon r*d +
      ∑ i, entry v (((κ i).toNat) : ℤ) (w' i) * s i := by
    have ht := hr.top_value T κ w d
    rw [he,coordinate_top] at ht
    rw [ht]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Int.toNat_of_nonneg (h.2 i),entry,entry,hw,hu']
    dsimp only [s]
    ac_rfl
  have hg : (block v r)⁻¹ * g = (fun i => shear v (-s i) * Gn.diag ![1,1,(u i).val] * g i) := by
    funext i
    rw [Pi.mul_apply,Pi.inv_apply,block_shear hr i (ha i) (u i) (hu' i)]
  rw [hg,hd,hf _ _ w w' d g (epsilon r) u s hr.epsilon_norm
    (fun i => ⟨finitePlaceIntegralEntryNorm v (r.1 i).property 0 1,hw i⟩)]

public lemma overlap {F : Bundle v} (hf : frameInvariant v F)
    {T κ T' κ' : Levels} {w w' : Angles v} {d d' : LocalField v} {r r' : Rotation v}
    (he : turn v (coordinates v T κ w d) r = turn v (coordinates v T' κ' w' d') r')
    (g : Groups v) :
    prolong F T κ w d (block v r * g) = prolong F T' κ' w' d' (block v r' * g) := by
  have he' : turn v (coordinates v T κ w d) (r*r'⁻¹) = coordinates v T' κ' w' d' := by
    rw [← turn_mul,he,turn_mul,mul_inv_cancel,turn_one]
  obtain ⟨_,rfl,rfl⟩ := frame_levels he'
  have hh := transition hf he' (block v r * g)
  rw [block_mul,block_inv,_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at hh
  exact hh.symm

end Geometry

end

/-!
## A well-defined physical section on the open orbit

We give the value on every frame, extend by zero off the orbit
and prove compact invariance for arbitrary rotations.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

@[expose] public def Extends (F : Bundle v) (b : Physical v) : Prop :=
  (∀ T κ w d r g, b (turn v (coordinates v T κ w d) r) g =
    prolong F T κ w d (block v r * g)) ∧
  ∀ p g, p ∉ openOrbit v → b p g = 0

public lemma extension {F : Bundle v} (hf : frameInvariant v F) : ∃ b, Extends F b := by
  have he (p : Ambient v) (g : Groups v) : ∃ z : ℂ,
      (∀ T κ w d r, p = turn v (coordinates v T κ w d) r →
        z = prolong F T κ w d (block v r * g)) ∧
      (p ∉ openOrbit v → z = 0) := by
    by_cases hp : p ∈ openOrbit v
    · obtain ⟨T,κ,w,d,r,h⟩ := hp
      exact ⟨_,fun _ _ _ _ _ h' => overlap hf (h.symm.trans h') g,
        fun hn => (hn ⟨T,κ,w,d,r,h⟩).elim⟩
    · exact ⟨0,fun T κ w d r h => (hp ⟨T,κ,w,d,r,h⟩).elim,fun _ => rfl⟩
  choose b hb using he
  exact ⟨b,fun _ _ _ _ _ g => (hb _ g).1 _ _ _ _ _ rfl,fun p g => (hb p g).2⟩

namespace Extends

variable {F : Bundle v} {b : Physical v} (h : Extends F b)
include h

public lemma physical : normalized v b = F := by
  funext T κ w d g
  rw [normalized]
  rw [← turn_one (coordinates v _ _ w d),h.1,block_one,one_mul,prolong]
  have hp (t : Orders) : (0 : Levels) ≤ (fun i => (t i : ℤ)) := fun i => Int.natCast_nonneg _
  have hn : (rootQ v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
  simp only [ite_eq_left (And.intro (hp T) (hp κ)),Int.toNat_natCast,_root_.zpow_neg,
    mul_inv_cancel_left₀ (zpow_ne_zero _ hn)]

public lemma compact (hr : compactRight v F) : physicalCompact v b := by
  intro p s g k
  by_cases hp : p ∈ openOrbit v
  swap
  · have hn : turn v p s ∉ openOrbit v := by
      rintro ⟨T,κ,w,d,r,he⟩
      apply hp
      exact ⟨T,κ,w,d,r*s⁻¹,by rw [← turn_mul,← he,turn_mul,mul_inv_cancel,turn_one]⟩
    rw [h.2 _ _ hn,h.2 _ _ hp]
  obtain ⟨T,κ,w,d,r,rfl⟩ := hp
  rw [turn_mul,h.1,h.1,block_mul]
  have he : block v r * block v s * (fun i => (block v s i)⁻¹ * g i * (k i).val) =
      (fun i => (block v r * g) i * (k i).val) := by
    funext i
    simp only [Pi.mul_apply]
    group
  rw [he,prolong,prolong,hr]

end Extends

end Geometry

end

end TruthMines.Results.TripleProductBasic
