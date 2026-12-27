/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PhysicalCharacter
public import TruthMines.Results.TripleProductBasic.MatrixSupport

/-!
# Recovering the bundle from an arbitrary integral spherical section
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

variable {v} {b : Physical v} {χ : Scale v}

public structure PhysicalData (χ : Scale v) (b : Physical v) : Prop where
  regular : physicalSmooth v b
  compact : physicalCompact v b
  support : physicalSupport v b
  character : physicalRadical v χ b

public lemma turn_value (hb : physicalCompact v b) (p : Ambient v)
    (r : Rotation v) (g : Groups v) : b (turn v p r) g = b p (block v r * g) := by
  have he := hb p r (block v r * g) 1
  simpa only [Pi.mul_apply,inv_mul_cancel_left,Pi.one_apply,Subgroup.coe_one,mul_one] using he

public lemma nonnegative_orders (hb : physicalSupport v b) {T κ : Levels}
    {w : Angles v} {d : LocalField v} {g : Groups v} (h : b (coordinates v T κ w d) g ≠ 0) :
    0 ≤ T ∧ 0 ≤ κ := by
  obtain ⟨_,ht,hk,_⟩ := hb _ _ h
  constructor
  · intro i
    have ha : ‖power v (T i)‖ ≤ 1 := ht i 0
    rw [norm_power,← zpow_zero v.step,step_cmp] at ha
    exact neg_nonpos.mp ha
  · intro i
    have ha := hk (tip i)
    rw [coordinate_tip,norm_entry,← zpow_zero v.step,step_cmp] at ha
    exact neg_nonpos.mp ha

public lemma read_extension (hb : physicalSupport v b) (hc : physicalCompact v b) :
    Extends (normalized v b) b := by
  constructor
  · intro T κ w d r g
    rw [turn_value hc,prolong]
    split
    next h =>
      have hn : (rootQ v : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
      simp only [normalized,Int.toNat_of_nonneg (h.1 _),Int.toNat_of_nonneg (h.2 _),
        _root_.zpow_neg,inv_mul_cancel_left₀ (zpow_ne_zero _ hn)]
    next h =>
      by_contra hn
      exact h (nonnegative_orders hb hn)
  · intro p g hp
    by_contra hn
    exact hp (hb _ _ hn).1

public lemma read_right (hc : physicalCompact v b) : compactRight v (normalized v b) := by
  intro T κ w d g k
  rw [normalized,normalized]
  have ht := hc (coordinates v (fun i => T i) (fun i => κ i) w d) 1 g k
  simp only [turn_one,block_one,Pi.one_apply,inv_one,one_mul] at ht
  rw [ht]

public lemma read_radical (hr : physicalRadical v χ b) :
    radical v (opposite v χ) (normalized v b) := by
  intro T κ w d g u hu
  rw [normalized,hr _ _ _ hu,normalized,TruthMines.Results.TripleProductBasic.charge,
    inverse_phase,mul_left_comm]
  simp only [coordinates,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    zero_mul,add_zero]
  rfl

public lemma read_model (hb : physicalSupport v b) : integralModel v (normalized v b) := by
  intro T κ w d g hn
  rw [normalized] at hn
  obtain ⟨_,_,ha,hg⟩ := hb _ _ (right_ne_zero_of_mul hn)
  exact ⟨by simpa only [coordinate_top] using ha top,hg⟩

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
