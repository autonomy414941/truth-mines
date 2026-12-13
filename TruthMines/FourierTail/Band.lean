module

public import TruthMines.FourierTail.Growth
public import TruthMines.WeightedFourier.Band

/-!
# Decay away from a cell's frequency band
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

open WeightedFourier

variable {a b x t σ u : ℝ} {M : Budget a b}

lemma Budget.shrink (M : Budget a b) (hx : 0 < x) (hu : 0 < u) (hs : u ≤ 1) :
    M.value (u*x) ≤ M.value x * u^a := by
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx a)
  refine (M.lower (mul_pos hu hx) (mul_le_of_le_one_left hx.le hs)).trans_eq ?_
  rw [Real.mul_rpow hu.le hx.le,mul_assoc]

lemma Budget.localize (M : Budget a b) (ht : 0 < t) (hx : 0 < x)
    (hs : 0 < σ) (ha : σ ≤ a) (hb : σ ≤ 1) :
    M.value t⁻¹ * min 1 ((t*x)^(⌈b⌉₊+1)) ≤ M.value x * band 1 ((t*x)^σ) := by
  have hp := mul_pos ht hx
  have hσ := Real.rpow_pos_of_pos hp σ
  have h1 := M.pos (inv_pos.mpr ht)
  have h2 := M.pos hx
  rcases le_total (t*x) 1 with h|h
  · have he := M.grow hx (one_le_inv₀ hp |>.mpr h)
    rw [show x * (t*x)⁻¹ = t⁻¹ by field_simp,Real.inv_rpow hp.le] at he
    have hl := low hσ (Real.rpow_le_one hp.le h hs.le)
    rw [one_mul] at hl
    have hn : b + σ ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact add_le_add (Nat.le_ceil b) hb
    rw [hl]
    have hg := Real.rpow_le_rpow_of_exponent_ge hp h hn
    rw [Real.rpow_natCast] at hg
    refine le_trans (mul_le_mul he ((min_le_right ..).trans hg)
      (by positivity) (by positivity)) ?_
    rw [Real.rpow_add hp]
    exact le_of_eq (by field_simp)
  have he := M.gain (inv_pos.mpr ht) h
  rw [inv_mul_cancel_left₀ ht.ne'] at he
  rw [high zero_lt_one (Real.one_le_rpow h hs.le),← mul_div_assoc,mul_one]
  refine (mul_le_of_le_one_right h1.le (min_le_left ..)).trans ((le_div_iff₀ hσ).mpr ?_)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h ha) h1.le).trans he

end TruthMines.FourierTail
