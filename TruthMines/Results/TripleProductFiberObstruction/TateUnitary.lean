/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.TateConjugation

/-!
# Modulus of the spectral factor

At the central point the algebraic Tate variable is fixed by duality.
Combine shellwise conjugation with the actual Tate functional equation.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open scoped ComplexConjugate

variable (E : Extension) [FiniteDimensional ℚ_[19] E]

omit [FiniteDimensional ℚ_[19] E] in
private lemma half_real : conj ((resCard E : ℂ)^(-(1/2 : ℂ))) =
    (resCard E : ℂ)^(-(1/2 : ℂ)) := by
  have h := Complex.ofReal_cpow (x := (resCard E : ℝ)) (by positivity) (-(1/2))
  push_cast at h
  rw [← h, Complex.conj_ofReal]

private lemma half_dual (X : ℂˣ) (hX : (X : ℂ) = (resCard E : ℂ)^(-(1/2 : ℂ))) :
    dualX E X = X := by
  apply Units.ext
  rw [val_dualX, ← div_eq_mul_inv, div_eq_iff X.ne_zero, hX, ← Complex.cpow_add _ _
    (resCard_ne_zero E), show -(1/2 : ℂ) + -(1/2) = -1 by norm_num,
    Complex.cpow_neg, Complex.cpow_one]

variable {ψ : AddChar E ℂ} {θ : SmoothChar E}

private lemma central_conj (hψ : IsLevelOneChar E ψ)
    (hθ : ∀ t : Eˣ, ‖(θ.toHom t : ℂ)‖ = 1) (hr : θ.IsRamified)
    (X : ℂˣ) (hX : (X : ℂ) = (resCard E : ℂ)^(-(1/2 : ℂ))) :
    conj (tateGammaRam E ψ X θ) =
      (θ.toHom (-1) : ℂ) * tateGammaRam E ψ X θ⁻¹ := by
  obtain ⟨m,hm,h⟩ := θ.smooth'
  have hi (u : Eˣ) (hu : (u : E) - 1 ∈ idealPow E (m : ℤ)) : (θ⁻¹).toHom u = 1 := by
    change (θ.toHom u)⁻¹ = 1
    rw [h u hu,inv_one]
  rw [tateGammaRam_eq_sum_Icc E hψ X hr hm h,
    tateGammaRam_eq_sum_Icc E hψ X hr.inv hm hi, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_zpow₀, hX, half_real E, integral_conj E hψ hθ]
  ring

private lemma central_unit (hψ : IsLevelOneChar E ψ)
    (hθ : ∀ t : Eˣ, ‖(θ.toHom t : ℂ)‖ = 1) (hr : θ.IsRamified)
    (X : ℂˣ) (hX : (X : ℂ) = (resCard E : ℂ)^(-(1/2 : ℂ))) :
    ‖tateGammaRam E ψ X θ‖ = 1 := by
  have he := tateGammaRam_reciprocity E hψ X hr
  rw [half_dual E X hX] at he
  have hn := congrArg norm (central_conj E hψ hθ hr X hX)
  rw [RCLike.norm_conj, norm_mul, hθ, one_mul] at hn
  have hu := congrArg norm he
  rw [norm_mul, hθ, ← hn, ← sq] at hu
  exact (sq_eq_one_iff.mp hu).resolve_right (by linarith [norm_nonneg (tateGammaRam E ψ X θ)])

public theorem tate_unitary (hψ : IsLevelOneChar E ψ)
    (hθ : ∀ t : Eˣ, ‖(θ.toHom t : ℂ)‖ = 1) (hr : θ.IsRamified) :
    ‖tateGamma E ψ (1/2) θ‖ = 1 := by
  rw [tateGamma_of_isRamified E ψ _ hr]
  exact central_unit E hψ hθ hr _ rfl

end TruthMines.Results.TripleProductFiberObstruction
