/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.NormTwist

/-!
# Dependence of the actual Tate integral on the unramified parameter

At depth zero the only shell is the unit group. At positive depth use
the local Fourier classification of smooth characters and the single-shell
calculation in SelfDualConverseSharpness. On that shell a twist through
valuation pulls out of the Haar integral. No bound on wild depth is needed.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness

variable (E : Extension) [FiniteDimensional ℚ_[19] E]

private lemma unram_trivial (z : Circle) (u : Eˣ)
    (hu : (u : E) - 1 ∈ idealPow E 1) : (unramChar E z).toHom u = 1 :=
  unit_twist z (u := u) (norm_one_of_norm_sub_one_lt ((mem_idealPow_one_iff E).mp hu))

public lemma unram_preserves {θ : SmoothChar E} (hr : θ.IsRamified) (z : Circle) :
    (θ * unramChar E z).IsRamified := by
  obtain ⟨u,hu,h⟩ := hr
  refine ⟨u,hu,?_⟩
  change θ.toHom u * (unramChar E z).toHom u ≠ 1
  rwa [unit_twist z hu,mul_one]

variable {ψ : AddChar E ℂ}

private lemma twist_integrand (θ : SmoothChar E) (l : ℤ) (z : Circle) (w : E) :
    indShell E l w * ψ w * ((θ * unramChar E z)⁻¹).evalM w =
    (z : ℂ) ^ (-l) * (indShell E l w * ψ w * (θ⁻¹).evalM w) := by
  by_cases hs : indShell E l w = 0
  · simp [hs]
  obtain ⟨hw,hord⟩ := ordInt_eq_of_indShell_ne_zero E hs
  let u := Units.mk0 w hw
  have hu : (θ * unramChar E z).toHom u = θ.toHom u * Circle.toUnits z ^ l := by
    change θ.toHom u * Circle.toUnits z ^ ordInt E u = _
    rw [show ordInt E u = l from hord]
  have hi : ((θ * unramChar E z)⁻¹).evalM w = (z : ℂ) ^ (-l) * (θ⁻¹).evalM w := by
    change ((θ * unramChar E z)⁻¹).evalM (u : E) =
      (z : ℂ) ^ (-l) * (θ⁻¹).evalM (u : E)
    rw [SmoothChar.evalM_inv_unit, SmoothChar.evalM_inv_unit, hu, mul_inv_rev, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, zpow_neg]
    rfl
  rw [hi]
  ring

private lemma twist_shell (hψ : IsLevelOneChar E ψ) (θ : SmoothChar E) (l : ℤ) (z : Circle) :
    psiShellIntegral E ψ (θ * unramChar E z) l = (z : ℂ)^(-l) * psiShellIntegral E ψ θ l := by
  unfold psiShellIntegral
  simp_rw [twist_integrand E θ l z]
  exact haarIntegral_const_mul E _ (isBruhatSchwartz_psiShell E ψ hψ θ l)

public lemma tame_shell (hψ : IsLevelOneChar E ψ) (X : ℂˣ) {θ : SmoothChar E}
    (hr : θ.IsRamified) (h : ∀ u : Eˣ, (u : E) - 1 ∈ idealPow E 1 → θ.toHom u = 1) :
    tateGammaRam E ψ X θ = psiShellIntegral E ψ θ 0 := by
  rw [tateGammaRam_eq_sum_Icc E hψ X hr (m := 1) le_rfl h]
  simp

private lemma common_shell (hψ : IsLevelOneChar E ψ) {θ : SmoothChar E}
    (hr : θ.IsRamified) :
    ∃ n : ℕ, ∀ (X : ℂˣ) (z : Circle),
      tateGammaRam E ψ X (θ * unramChar E z) =
        (z : ℂ)^n * tateGammaRam E ψ X θ := by
  rcases SmoothChar.exists_depth_zero_or_representsAtIntDepth E hψ θ with h|⟨n,c,h⟩
  · refine ⟨0, fun X z => ?_⟩
    have hu (u : Eˣ) (ha : (u : E) - 1 ∈ idealPow E 1) :
        (θ * unramChar E z).toHom u = 1 := by
      change θ.toHom u * (unramChar E z).toHom u = 1
      rw [h u ha,unram_trivial E z u ha,one_mul]
    rw [tame_shell E hψ X (unram_preserves E hr z) hu, tame_shell E hψ X hr h, twist_shell E hψ]
    simp
  · refine ⟨n, fun X z => ?_⟩
    have hz := representsAtIntDepth_mul_of_triv_proP E h (unram_trivial E z)
    rw [tateGammaRam_eq_single_shell E hψ X hz, tateGammaRam_eq_single_shell E hψ X h,
      twist_shell E hψ, neg_neg, zpow_natCast, zpow_natCast]
    ring

public theorem tate_phase (hψ : IsLevelOneChar E ψ) {θ : SmoothChar E}
    (hr : θ.IsRamified) :
    ∃ n : ℕ, ∀ (s : ℂ) (z : Circle),
      tateGamma E ψ s (θ * unramChar E z) = (z : ℂ)^n * tateGamma E ψ s θ := by
  obtain ⟨n, hn⟩ := common_shell E hψ hr
  refine ⟨n, fun s z => ?_⟩
  rw [tateGamma_of_isRamified E ψ s (unram_preserves E hr z),
    tateGamma_of_isRamified E ψ s hr, hn]

end TruthMines.Results.TripleProductFiberObstruction
