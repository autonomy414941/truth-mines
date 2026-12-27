module

public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import TruthMines.Results.RingSpinMoments.EndCalculus
public import TruthMines.Results.RingSpinMoments.DivDiff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The diagonal angular coefficient determines the radial scale in the null direction. -/
@[expose] public noncomputable section
open Polynomial Filter
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {r : RingData} {H : SymmetricField} {B : MatFn} {x d : FieldFn} {n : Vec}

lemma jet_ne_of_start {f : FieldFn} (hf : value 0 f ≠ 0) (n : Vec) : jet n f ≠ 0 := by
  intro he
  apply hf
  rw [← constant_jet n,he,map_zero]

lemma RingEnd.H_ne (h : RingEnd r H B x d) (n : Vec) :
    r.H (jet n x) (jet n x) ≠ 0 := by
  rw [← RingData.map_H]
  apply jet_ne_of_start
  rw [RingData.map_H,h.infinity]
  exact r.H_start

lemma RingEnd.lapse_ne (h : RingEnd r H B x d) (n : Vec) :
    r.lapseFactor (jet n x) (jet n x) ≠ 0 := by
  rw [← RingData.map_lapseFactor]
  apply jet_ne_of_start
  rw [RingData.map_lapseFactor,h.infinity]
  exact r.lapse_start

lemma Null.other (hn : Null n) (x d : FieldFn) : jet n (x-t*d) = jet n x := by
  rw [map_sub,map_mul,hn.jet_t,zero_mul,sub_zero]

lemma RingEnd.axis (h : RingEnd r H B x d) (hn : Null n) :
    jet n w * (jet n d)^2 = algebraMap ℂ Series r.axisFactor * aeval (jet n x) r.G := by
  have he := (show Near _ _ from h.angles 0).jet_eq n
  rw [eval_angle] at he
  simp only [map_mul,map_add,map_sub,map_pow,map_zero, RingData.map_H,
    RingData.map_fStar,hn.jet_t,zero_mul,mul_zero,add_zero,sub_zero,zero_pow
      (by decide : 2 ≠ 0),sub_self,r.f_diag] at he
  apply mul_left_cancel₀ (mul_ne_zero (h.H_ne n) (h.H_ne n))
  linear_combination he

lemma RingEnd.shift_angle (h : RingEnd r H B x d) (hn : Null n) (s : ℂ) :
    Ratio (jet n x) (jet n d * jet n (evaluate B (angular s) (angular s))) := by
  have he := (show Near _ _ from h.shift s).jet_eq n
  simp only [map_mul,RingData.map_lapseFactor,RingData.map_H,RingData.map_shiftSq,
    hn.other] at he
  have hb : Ratio (jet n x) (r.H (jet n x) (jet n x)) := by
    rw [r.H_diag]
    exact Ratio.polynomial _ _
  apply (r.shift_ratio s _).remove ((r.lapse_ratio _).mul hb)
    (mul_ne_zero (h.lapse_ne n) (h.H_ne n))
  linear_combination -he

end Kelvin

end TruthMines.Results.RingSpinMoments
