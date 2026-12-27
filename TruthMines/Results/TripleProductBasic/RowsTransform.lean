/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LastTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The three remaining additive integrations

On a ray the Fourier cutoffs implement exactly the three lower
bounds on the degree. On a single level we just get the volume.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (χ : Scale v)
open scoped Classical

public lemma phase_sum (a : Triple v) (s : Finset B) :
    phase v χ (∑ i ∈ s, a i) = ∏ i ∈ s, phase v χ (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih]

private lemma box_transform (J : Orders) (ξ : Triple v) :
    (∫ y in box v J, phase v χ (∑ i, ξ i * y i) ∂tensorHaar v) =
      if ∀ i, ‖ξ i‖ * v.step ^ J i ≤ 1 then ∏ i, q v ^ J i else 0 := by
  rw [tensorHaar,box,Measure.restrict_pi_pi]
  simp_rw [phase_sum]
  rw [integral_fintype_prod_eq_prod (fun i t => phase v χ (ξ i*t))]
  simp only [ball_transform,zpow_natCast]
  split
  next h => simp only [ite_eq_left (h _)]
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.mpr hi))

private lemma box_volume (J : Orders) :
    (∫ _ in box v J, (1 : ℂ) ∂tensorHaar v) = ∏ i, q v ^ J i := by
  obtain ⟨a⟩ := scale_exists v
  have h := box_transform v a J 0
  simp only [Pi.zero_apply,norm_zero,zero_mul,Finset.sum_const_zero,AddChar.map_zero_eq_one,
    zero_le_one,implies_true,ite_true] at h
  exact h

private lemma ray_cutoff (x : Base) (w : Angles v) (p : ℤ) (z : Angular v) (J : Orders) :
    (∀ i, ‖entry v p z * fiber v x w i‖ * v.step ^ J i ≤ 1) ↔
      ∀ i, (J i : ℤ) ≤ p + x.κ i := by
  apply forall_congr'
  intro i
  rw [norm_mul,norm_entry,norm_fiber,← zpow_natCast,← zpow_add₀ v.step_pos.ne',
    ← zpow_add₀ v.step_pos.ne',← zpow_zero v.step,step_cmp]
  omega

namespace Raw

variable (r : Raw) (A : Weights) (p : ℤ) (z : Angular v) (w : Angles v)

private lemma integrate_residual :
    (∫ y in box v r.J, r.residual v χ p z w y ∂tensorHaar v) =
      if r.emits p then ∏ i, q v ^ r.J i else 0 := by
  by_cases he : r.early
  · simp only [residual,emits,ite_eq_left he,level]
    by_cases hp : p = (r.1.n : ℤ) - r.shift
    · subst p
      simp only [ite_true,box_volume]
    · have hn : p ≠ r.level := hp
      rw [setIntegral_const,ite_eq_right hp]
      change _ • (if p = r.level then (1 : ℂ) else 0) = _
      rw [ite_eq_right hn,smul_zero]
  · simp only [residual,emits,ite_eq_right he,guard]
    by_cases hp : 0 ≤ p
    · simp only [hp,ite_true,box_transform,ray_cutoff,true_and]
    · simp only [hp,ite_false,false_and,integral_zero]

@[expose] public def outputValue (A : Weights) (p : ℤ) : ℂ :=
  if r.emits p then r.amplitude v A * ∏ i, q v ^ r.J i else 0

public lemma rows_value :
    (∫ y, r.last v χ A p z w y ∂tensorHaar v) = r.outputValue v A p := by
  rw [last_eq,integral_const_mul,integral_indicator (box_measurable v _),integrate_residual,
    outputValue]
  split <;> simp

end Raw

end TruthMines.Results.TripleProductBasic
