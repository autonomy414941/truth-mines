/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Rapid
public import TruthMines.Results.TripleProductBasic.ShellCover

/-!
# Summability of the squared norm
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

/-!
## Uniform cost of a fixed integral chart level
-/

section

@[expose] public def unitCost (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (factor n ^ 2) * Q v (-(n : ℤ))

@[expose] public def cellCost (n : ℕ) : ℝ≥0∞ :=
  (lengthBound n ^ 3 : ℕ) • unitCost v n

public lemma cost_zero : 1 ≤ cellCost v 0 := by
  have hn : 1 ≤ lengthBound 0 := by rw [length_eq]; omega
  have hf : 1 ≤ factor 0 := one_le_mul_of_one_le_of_one_le constant_one
    (one_le_pow₀ (by exact_mod_cast hn))
  rw [cellCost,unitCost,Nat.cast_zero,neg_zero,Q_zero,mul_one,nsmul_eq_mul]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (one_le_pow₀ hn (n := 3)))
    (ENNReal.one_le_ofReal.mpr (one_le_pow₀ hf))

variable {v} {f : Section v} {x : Base}

public lemma cost_support (hu : supported v f) (h : term v f x ≠ 0) : x.integral := by
  by_contra hn
  have hz (z : Free v) : f x 1 z.1 z.2 = 0 :=
    Classical.byContradiction fun hh => hn (hu _ _ _ _ hh).1
  apply h
  simp only [term,energyAt,hz,energy_zero,lintegral_zero,mul_zero]

public lemma covered (hu : supported v f) (hd : decay v f) (hx : 0 < x.mass) (z : Free v) :
    energyAt v f x z ≤ ∑ J ∈ widths (saving x), cover v x J z := by
  by_cases hn : f x 1 z.1 z.2 = 0
  · rw [energyAt,hn,energy_zero]
    exact bot_le
  obtain ⟨hi,hz,hw⟩ := support_width hu hn
  apply le_trans _ (single_le_sum_of_canonicallyOrdered
    (f := fun J => cover v x J z) (width_choice hi _ hw))
  rw [cover,Set.indicator_of_mem hz]
  exact energy_decay hd hx z

public lemma term_le (hu : supported v f) (ht : standard v f) (hd : decay v f) (x : Base) :
    term v f x ≤ cellCost v (saving x) := by
  by_cases h : term v f x = 0
  · rw [h]; exact bot_le
  by_cases hx : x.mass = 0
  · have hs : saving x = 0 := ite_eq_left hx
    have he : x = origin := HC.zero_mass hx (cost_support hu h)
    rw [hs,he,origin_mass hu ht]
    exact cost_zero v
  apply le_trans (b := Q v (-cost x) *
    (∫⁻ z, ∑ J ∈ widths (saving x), cover v x J z ∂freeMeasure v))
  · exact mul_le_mul_right (lintegral_mono (covered hu hd (Nat.pos_of_ne_zero hx))) _
  rw [lintegral_finsetSum _ (fun J _ => cover_measurable v x J),mul_sum]
  simp only [cover_integral,sum_const,widths_card,cellCost,unitCost,le_refl]

end

/-!
## The twelve integral parameters in each saving range
-/

section

@[expose] public def levelsAt (n : ℕ) : Finset Base :=
  let a := widths n
  ((a ×ˢ a) ×ˢ (a ×ˢ a)).image fun w => ⟨w.1.1,w.1.2,w.2.1,w.2.2⟩

public lemma level_count (n : ℕ) : (levelsAt n).card ≤ lengthBound n ^ 12 := by
  refine card_image_le.trans ?_
  simp only [card_product,widths_card]
  exact le_of_eq (by ring)

public lemma level_listed {x : Base} (hi : x.integral) : x ∈ levelsAt (saving x) := by
  have h (a : Orders) (ha : ∀ i, a i ≤ x.mass) : a ∈ widths (saving x) :=
    Fintype.mem_piFinset.mpr fun i => mem_range.mpr ((ha i).trans_lt (saving_bound x))
  exact mem_image.mpr ⟨((x.T,x.κ),(x.a,x.b)),mem_product.mpr
    ⟨mem_product.mpr ⟨h _ fun i => (entries hi i).1,h _ fun i => (entries hi i).2.1⟩,
      mem_product.mpr ⟨h _ fun i => (entries hi i).2.2.1,h _ fun i => (entries hi i).2.2.2⟩⟩,rfl⟩

@[expose] public def packetCost (n : ℕ) : ℝ≥0∞ :=
  (lengthBound n ^ 12 : ℕ) • cellCost v n

variable {v} {f : Section v}

public lemma packet_le (hu : supported v f) (ht : standard v f) (hd : decay v f) (n : ℕ) :
    (∑' x, if saving x = n then term v f x else 0) ≤ packetCost v n := by
  have hs (x : Base) (hx : x ∉ levelsAt n) :
      (if saving x = n then term v f x else 0) = 0 := by
    split
    next he =>
      subst n
      by_contra hn
      exact hx (level_listed (cost_support hu hn))
    next => rfl
  rw [tsum_eq_sum hs]
  apply le_trans (b := ∑ _x ∈ levelsAt n, cellCost v n)
  · refine sum_le_sum fun x _ => ?_
    split
    next he => exact he ▸ term_le hu ht hd x
    next => exact bot_le
  rw [sum_const,packetCost,nsmul_eq_mul,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (level_count n)) _

public lemma total_le (hu : supported v f) (ht : standard v f) (hd : decay v f) :
    (∑' x, term v f x) ≤ ∑' n, packetCost v n := by
  refine le_trans ?_ (ENNReal.tsum_le_tsum (packet_le hu ht hd))
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum fun x => by simp only [tsum_ite_eq',le_refl]

end

/-!
## Summability and the lower bound for the squared norm
-/

section

@[expose] public def series (n : ℕ) : ℝ :=
  (profileConstant ^ 2 * 960 ^ 107) * ((n + 1 : ℝ) ^ 107 * (v.asIdeal.absNorm : ℝ)⁻¹ ^ n)

public lemma packet_series (n : ℕ) : packetCost v n = ENNReal.ofReal (series v n) := by
  have he : series v n =
      (↑(lengthBound n ^ 12 : ℕ) : ℝ) * ((↑(lengthBound n ^ 3 : ℕ) : ℝ) *
        (factor n ^ 2 * (v.asIdeal.absNorm : ℝ) ^ (-(n : ℤ)))) := by
    rw [series,zpow_neg,zpow_natCast,inv_pow,factor,length_eq]
    push_cast
    generalize (n : ℝ) + 1 = u
    ring
  rw [he,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
    packetCost,cellCost,unitCost,Q,nsmul_eq_mul,nsmul_eq_mul]

private lemma shifted_series (k : ℕ) (C : ℝ) {q : ℝ} (h : 1 < q) :
    Summable (fun n : ℕ => C * ((n + 1 : ℝ) ^ k * q⁻¹ ^ n)) := by
  have hq := zero_lt_one.trans h
  have hh : ‖q⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_pos.mpr hq).le]
    exact inv_lt_one_of_one_lt₀ h
  have he : (fun n : ℕ => C * ((n + 1 : ℝ) ^ k * q⁻¹ ^ n)) =
      (fun n : ℕ => C * (((↑(n+1 : ℕ) : ℝ) ^ k * q⁻¹ ^ (n+1)) * q)) := by
    funext n
    simp only [Nat.cast_add,Nat.cast_one,pow_succ,mul_assoc,inv_mul_cancel₀ hq.ne',mul_one]
  rw [he]
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ k * q⁻¹ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hh
  exact (((summable_nat_add_iff 1).mpr hs).mul_right q).mul_left C

public lemma series_summable : Summable (series v) :=
  shifted_series 107 (profileConstant ^ 2 * 960 ^ 107) (residue_gt v)

variable {v} {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
  (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
  (hs : smooth v f) (hu : supported v f) (ht : standard v f)

include hb hf hs hu ht

public lemma generator_finite (hd : decay v f) : squareNorm v (generator v b) < ⊤ := by
  rw [generator_norm hb hf hs]
  refine (total_le hu ht hd).trans_lt ?_
  simp_rw [packet_series]
  exact (series_summable v).tsum_ofReal_lt_top

end

end Fourier

end TruthMines.Results.TripleProductBasic
