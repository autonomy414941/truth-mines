/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.SymbolShift

/-!
# The unramified channel of the actual Hankel operation

With the level-one additive character the inducing character and all
its unramified twists have their unique contributing shell at zero.
The multiplier is constant even when the side coordinates vary.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open TruthMines.Results.SelfDualConverseSharpness

private lemma plane_constant (D : InducingData) (dual : Bool) :
    ∃ a : ℂ, ∀ (z t : Circle),
      planeGamma D dual ((1 : BaseChar) * unramChar ground t)⁻¹ (1/2) z = a := by
  let h : ground ≤ D.E := bot_le
  let ψ := traceAddChar h D.ψ
  let θ := twisted D dual (1 : BaseChar)⁻¹
  have hψ := isLevelOneChar_traceAddChar h (is_tame D) D.level
  have hr : θ.IsRamified := ramified D _ _
  have ht (w : Circle) (u : D.Eˣ) (hu : (u : D.E) - 1 ∈ idealPow D.E 1) :
      (θ * unramChar D.E w).toHom u = 1 := by
    have hn := (mem_idealPow_one_iff D.E).mp hu
    have h1 := D.on_principal u hn
    change (if dual then D.θ⁻¹ else D.θ).toHom u * (1 : ℂˣ)⁻¹ *
      (unramChar D.E w).toHom u = 1
    rw [unit_twist w (norm_one_of_norm_sub_one_lt hn),inv_one,mul_one,mul_one]
    cases dual
    · exact h1
    · exact inv_eq_one.mpr h1
  refine ⟨tameLanglandsLambda h D.ψ * psiShellIntegral D.E ψ θ 0,?_⟩
  intro z t
  rw [shift_char]
  unfold planeGamma inducingLine
  dsimp only
  rw [norm_twist D, tateGamma_of_isRamified _ _ _ (unram_preserves D.E hr _),
    tame_shell D.E hψ _ (unram_preserves D.E hr _) (ht _),twist_shell D.E hψ,neg_zero,
    zpow_zero,one_mul]

public lemma constant_symbol (D : InducingData) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ (p : Label) (z : Torus), symbol D Angular.char p (1,z) = a := by
  obtain ⟨a,ha⟩ := plane_constant D true
  obtain ⟨b,hb⟩ := plane_constant D false
  simp only [plain] at ha hb
  have he (p : Label) (z : Torus) :
      symbol D Angular.char p (1,z) = a*a*(a*a)*(b*b) := by
    change hankelMultiplier _ _ _ _ ((1 : BaseChar) * _) = _
    rw [plain]
    simp only [hankelMultiplier,gamma,ha,hb]
  refine ⟨_,?_,he⟩
  rw [← he 1 1,← norm_ne_zero_iff]
  have hn : ‖symbol D Angular.char 1 (1,1)‖ = 1 :=
    multiplier_norm D _ _ _ _ _ (Angular.unitary _)
  rw [hn]
  exact one_ne_zero

end TruthMines.Results.TripleProductFiberObstruction.Chart
