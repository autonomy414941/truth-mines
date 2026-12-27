/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ShellCover
public import TruthMines.Results.TripleProductBasic.Rapid

/-!
# Uniform cost of a fixed integral chart level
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

@[expose] public def unitCost (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (factor n ^ 2) * Q v (-(n : ℤ))

@[expose] public def cellCost (n : ℕ) : ℝ≥0∞ :=
  (lengthBound n ^ 3 : ℕ) • unitCost v n

public lemma cost_zero : 1 ≤ cellCost v 0 := by
  have hn : 1 ≤ lengthBound 0 := by unfold lengthBound; omega
  have hf : 1 ≤ factor 0 := one_le_mul_of_one_le_of_one_le (by norm_num)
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

end Fourier

end TruthMines.Results.TripleProductBasic
