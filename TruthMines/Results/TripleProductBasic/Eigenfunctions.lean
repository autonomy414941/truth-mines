/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Absolute
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Existence of the normalized Whittaker inputs

Order each triple by absolute value before applying the Core
spherical integral. The denominator for this ordering never
vanishes and the Hecke spectrum is invariant under reordering.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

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

end TruthMines.Results.TripleProductBasic
