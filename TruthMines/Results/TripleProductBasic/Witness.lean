/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Absolute
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Normalized Whittaker inputs and a nonempty cone
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Existence of the normalized Whittaker inputs

Order each triple by absolute value before applying the Core
spherical integral. The denominator for this ordering never
vanishes and the Hecke spectrum is invariant under reordering.
-/

section

open CasselmanAlgebra

private lemma sorted_nonzero (a : B → ℂˣ)
    (h : Monotone fun i => ‖(a i : ℂ)‖) : casselmanShalikaEuler v a ≠ 0 := by
  have hq : 1 < ‖(v.asIdeal.absNorm : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [casselmanShalikaEuler_eq_denominator,denominator]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  rw [rootFactor]
  apply sub_ne_zero.mpr
  intro he
  have hj : 0 < ‖(a p.2 : ℂ)‖ := norm_pos_iff.mpr (a p.2).ne_zero
  have hu := (div_le_one hj).mpr (h (mem_positiveRootPairs.mp hp).le)
  have hh := congrArg norm he
  rw [norm_one,norm_mul,norm_inv,norm_div] at hh
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _)) hu).trans_lt
    (inv_lt_one_of_one_lt₀ hq) |>.ne hh.symm

private lemma same_spectrum (a : B → ℂˣ) (σ : Equiv.Perm B) (r : ℕ) :
    minusculeEulerCoefficient (a ∘ σ) r = minusculeEulerCoefficient a r := by
  have he : SatakeParameter.ofInducingValues (a ∘ σ) = SatakeParameter.ofInducingValues a := by
    have hp := Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm a)
    unfold SatakeParameter.ofInducingValues
    congr 1
  rw [minusculeEulerCoefficient,minusculeEulerCoefficient,he]

private lemma normalized_input (χ : Scale v) (a : B → ℂˣ) :
    ∃ W : FinitePlaceGL 3 v → ℂ,
      (IsSphericalWhittaker v (conductorScaledCharacter v χ.val) W ∧
        HasMinusculeEigenvalues v a W) ∧ W 1 = 1 := by
  let σ := Tuple.sort (fun i => ‖(a i : ℂ)‖)
  let b := a ∘ σ
  have hn : casselmanShalikaEuler v b ≠ 0 :=
    sorted_nonzero v b (Tuple.monotone_sort (fun i => ‖(a i : ℂ)‖))
  let ψ := conductorScaledCharacter v (n := 3) χ.val
  have hψ : IsConductorZero v ψ := conductorScaledCharacter_isConductorZero v _ χ.property
  let W := sphericalWhittaker v b ψ hψ.smoothGeneric
  have hW := sphericalWhittaker_isSpherical v b ψ hψ.smoothGeneric
  have hE := sphericalWhittaker_hasMinusculeEigenvalues v b ψ hψ.smoothGeneric
  have h₁ : W 1 ≠ 0 := by rwa [show W 1 = _ from sphericalWhittaker_at_one v b ψ hψ]
  refine ⟨fun g => W g / W 1,⟨⟨?_,?_⟩,?_⟩,div_self h₁⟩
  · intro u g
    exact (congrArg (· / W 1) (hW.left u g)).trans (mul_div_assoc _ _ _)
  · intro k g
    exact congrArg (· / W 1) (hW.right k g)
  · intro I g
    rw [← Finset.sum_div]
    have he := hE I g
    unfold b at he
    rw [same_spectrum] at he
    exact (congrArg (· / W 1) he).trans (mul_div_assoc _ _ _)

public lemma normalized_inputs (χ : Scale v) (α : Satake) :
    ∃ W : Functions v, unramified v χ α W ∧ ∀ i, W i 1 = 1 := by
  choose W hs hw using fun i => normalized_input v χ (α i)
  exact ⟨W,hs,hw⟩

end

/-!
## Nonempty cones and nonvanishing

The fiber and tensor arguments can be taken on a common real
ray scaled by a bound for the nine inverse Satake roots.
-/

section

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

end

end TruthMines.Results.TripleProductBasic
