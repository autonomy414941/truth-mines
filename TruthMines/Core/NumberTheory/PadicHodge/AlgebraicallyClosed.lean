module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import TruthMines.Core.NumberTheory.Arith.Local.Adic
public import TruthMines.Core.NumberTheory.PadicHodge.Tilt

/-!
# The ring of integers of a complete algebraically closed extension of `ℚ_p`

Let `C` be a complete, algebraically closed, ultrametric extension of `ℚ_p`, for instance `ℂ_p`,
and let `𝒪 = integers C`, which is `p`-adically complete by `Arith.Local.Adic`. This file verifies
the other hypotheses of the theory of `B_dR⁺` for `𝒪`: `𝒪[1/p] = C`, the Frobenius of `𝒪 / p` is
surjective, and every element of `𝒪`, in particular `p`, is an untilt.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal
open TruthMines.Core.NumberTheory.Arith.Local (integers charZero isUnit_iff_norm norm_p
  norm_p_integers_lt_one)

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C]

instance fact_not_isUnit_integers : Fact ¬IsUnit (p : integers C) :=
  ⟨fun h => (norm_p_integers_lt_one p C).ne (isUnit_iff_norm.1 h)⟩

/-- `𝒪[1/p] = C`. -/
instance isLocalizationAway_integers : IsLocalization.Away (p : integers C) C := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : C) ≠ 0 := by
    have := charZero p C
    exact_mod_cast hp.ne_zero
  refine IsLocalization.Away.mk (S := C) (p : integers C) ?_ (fun x => ?_) (fun a b h => ?_)
  · simpa using hp0
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖x‖ * (p : ℝ)⁻¹ ^ n ≤ 1 := by
      have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).const_mul ‖x‖
      rw [mul_zero] at this
      exact (this.eventually_le_const one_pos).exists
    refine ⟨n, ⟨x * (p : C) ^ n, ?_⟩, ?_⟩
    · change ‖x * (p : C) ^ n‖ ≤ 1
      rwa [norm_mul, norm_pow, norm_p]
    · simp only [map_natCast]
      rfl
  · exact ⟨0, by simpa using Subtype.coe_injective h⟩

section AlgClosed

variable [IsAlgClosed C]

omit [NormedAlgebra ℚ_[p] C] in
/-- Every element of `𝒪` has a `p`-th root in `𝒪`. -/
theorem exists_pow_eq_integers (x : integers C) : ∃ y : integers C, y ^ p = x := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : C) hp.pos
  refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
  change ‖y‖ ≤ 1
  have : ‖y‖ ^ p ≤ 1 := by
    rw [← norm_pow, hy]
    exact x.prop
  exact (pow_le_one_iff_of_nonneg (norm_nonneg y) hp.ne_zero).1 this

theorem frobenius_modP_surjective :
    Function.Surjective (frobenius (ModP (integers C) p) p) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy⟩ := exists_pow_eq_integers p C x
  exact ⟨Ideal.Quotient.mk _ y, by rw [frobenius_def, ← map_pow, hy]⟩

/-- Every element of `𝒪` is the untilt of an element of the tilt. -/
theorem untilt_surjective [CompleteSpace C] :
    Function.Surjective (PreTilt.untilt : PreTilt (integers C) p →* integers C) := by
  intro x
  choose root hroot using exists_pow_eq_integers p C
  let f (n : ℕ) : integers C := root^[n] x
  have hf (n : ℕ) : f (n + 1) ^ p = f n := by
    simp only [f, Function.iterate_succ_apply']
    exact hroot _
  obtain ⟨z, hz⟩ := exists_coeff_eq_of_roots f hf
  exact ⟨z, by rw [← untiltRoot_zero, untiltRoot_eq_of_coeff_eq hf hz]; rfl⟩

end AlgClosed

end TruthMines.Core.NumberTheory.PadicHodge
