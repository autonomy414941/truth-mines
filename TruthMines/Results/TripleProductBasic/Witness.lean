/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Eigenfunctions

/-!
# Nonempty cones and nonvanishing

The fiber and tensor arguments can be taken on a common real
ray scaled by a bound for the nine inverse Satake roots.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Finset
open scoped Classical

variable {χ : Scale v} {P : Parameters} {α : Satake} {W : Functions v}

public lemma cone_witness (α : Satake) :
    ∃ P : Parameters, (∀ i j, P.D i j = (α i j : ℂ)⁻¹) ∧ P.integralCone (rootQ v) := by
  let D : Roots := fun i j => (α i j : ℂ)⁻¹
  let R := ‖D‖ + 1
  let t : ℝ := 1/16
  have hR : 0 < R := by unfold R; positivity
  have ht : 0 < t := by unfold t; norm_num
  let X := t ^ 6 / R ^ 3
  let Y := t ^ 4 / R
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  let P : Parameters := ⟨X,fun _ => Y,D⟩
  refine ⟨P,fun _ _ => rfl,fun _ => Complex.ofReal_ne_zero.mpr hY.ne',‖D‖,R,t,1/2,
    norm_nonneg _,lt_add_one _,?_,ht,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · intro i j
    exact (norm_le_pi_norm (D i) j).trans (norm_le_pi_norm D i)
  · norm_num [t]
  · change ‖(X : ℂ)‖ * _ = _
    rw [Complex.norm_of_nonneg hX.le,div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  · intro i
    change ‖(Y : ℂ)‖ * _ ≤ _
    rw [Complex.norm_of_nonneg hY.le,div_mul_cancel₀ _ hR.ne']
    norm_num [t]
  · intro i
    have hs := root_positive v
    have he : ‖P.Z (rootQ v) i‖ * rootQ v * R ^ 2 = t ^ 2 := by
      rw [Parameters.Z]
      change ‖(X : ℂ) * (Y : ℂ) ^ 2 / ((rootQ v : ℂ) * ∏ _ : B, (Y : ℂ))‖ * _ * _ = _
      rw [prod_const,card_univ,show Fintype.card B = 3 from rfl,norm_div,norm_mul,norm_mul,
        norm_pow,norm_pow,Complex.norm_of_nonneg hX.le,Complex.norm_of_nonneg hY.le,
        Complex.norm_of_nonneg hs.le]
      unfold X Y
      field_simp
    rw [he]
    norm_num [t]

public lemma nonzero_product {S : ℂ} (A : Weights) (hc : P.cone S) : P.euler S A ≠ 0 := by
  obtain ⟨_,_,ρ,R,hρ,hr,hD,hx,hy,hz⟩ := hc
  have he : P.Envelope S R := ⟨hρ.trans_lt hr,hx,hy,hz⟩
  rw [← P.prod_letter]
  apply prod_ne_zero_iff.mpr
  intro a _
  apply inv_ne_zero
  apply sub_ne_zero.mpr
  intro h
  have hn := Parameters.small_letter A he (fun i j => (hD i j).trans hr.le) a
  rw [← h,norm_one] at hn
  exact lt_irrefl _ hn

end TruthMines.Results.TripleProductBasic
