/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.TateUnitary
public import TruthMines.Results.TripleProductFiberObstruction.Characters

/-!
# Absolute value of the contracted Hankel multiplier
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local

private lemma lambda_norm (D : InducingData) :
    ‖tameLanglandsLambda (show ground ≤ D.E from bot_le) D.ψ‖ = 1 := by
  let h : ground ≤ D.E := bot_le
  have e : ramIdxRel h = 1 := by
    have a := ramIdxRel_mul_relIndex_inertia h
    rw [Subgroup.relIndex_eq_one.mpr (le_unram_iff.mp (show ground ≤ unram 19 from bot_le)),
      Subgroup.relIndex_eq_one.mpr (le_unram_iff.mp D.unram), mul_one] at a
    exact a
  unfold tameLanglandsLambda
  simp [e,odd_one]

private lemma base_norm (D : InducingData) (dual : Bool) (χ : BaseChar)
    (hχ : ∀ t : groundˣ, ‖(χ.toHom t : ℂ)‖ = 1) (t : D.Eˣ) :
    ‖((twisted D dual χ).toHom t : ℂ)‖ = 1 := by
  let h : ground ≤ D.E := bot_le
  have he : ‖(D.θ.toHom t : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := 5) _ (by decide)
    rw [← Units.val_pow_eq_pow_val,D.order]
    rfl
  change ‖(((if dual then D.θ⁻¹ else D.θ).toHom t * (χ.normPullback h).toHom t : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul,norm_mul,SmoothChar.normPullback_toHom_apply,hχ,mul_one]
  cases dual
  · exact he
  · change ‖((D.θ.toHom t)⁻¹ : ℂˣ).val‖ = 1
    rw [Units.val_inv_eq_inv_val,norm_inv,he,inv_one]

private lemma plane_norm (D : InducingData) (z : Circle) (dual : Bool) (χ : BaseChar)
    (hχ : ∀ t : groundˣ, ‖(χ.toHom t : ℂ)‖ = 1) :
    ‖planeGamma D dual χ (1/2) z‖ = 1 := by
  let h : ground ≤ D.E := bot_le
  have hψ := isLevelOneChar_traceAddChar h (is_tame D) D.level
  obtain ⟨n,hn⟩ := tate_phase D.E hψ (ramified D dual χ)
  unfold planeGamma inducingLine
  dsimp only
  rw [norm_twist D,hn,norm_mul,lambda_norm,norm_mul,norm_pow,Circle.norm_coe,
    tate_unitary D.E hψ (base_norm D dual χ hχ) (ramified D dual χ)]
  simp

private lemma gamma_norm (D : InducingData) (z : Twists) (dual : Bool) (χ : BaseChar)
    (hχ : ∀ t : groundˣ, ‖(χ.toHom t : ℂ)‖ = 1) :
    ‖gamma D z dual χ⁻¹ (1/2)‖ = 1 := by
  have hi (t : groundˣ) : ‖((χ⁻¹).toHom t : ℂ)‖ = 1 := by
    change ‖((χ.toHom t)⁻¹ : ℂˣ).val‖ = 1
    rw [Units.val_inv_eq_inv_val,norm_inv,hχ,inv_one]
  unfold gamma
  rw [norm_mul,plane_norm _ _ _ _ hi,plane_norm _ _ _ _ hi,one_mul]

private lemma unram_norm (a : Circle) (t : groundˣ) :
    ‖((unramChar ground a).toHom t : ℂ)‖ = 1 := by
  change ‖((Circle.toUnits a ^ ordInt ground t : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_zpow_eq_zpow_val,norm_zpow]
  change ‖(a : ℂ)‖ ^ ordInt ground t = 1
  rw [Circle.norm_coe, one_zpow]

public theorem multiplier_norm (D : InducingData) (z : Twists) (a b c : Circle) (χ : BaseChar)
    (hχ : ∀ t : groundˣ, ‖(χ.toHom t : ℂ)‖ = 1) :
    ‖hankelMultiplier D z (unramChar ground a) (unramChar ground b)
      (χ * unramChar ground c)‖ = 1 := by
  have h (t : groundˣ) : ‖((χ * unramChar ground c).toHom t : ℂ)‖ = 1 := by
    change ‖((χ.toHom t * (unramChar ground c).toHom t : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul,norm_mul,hχ,unram_norm,one_mul]
  unfold hankelMultiplier
  rw [norm_mul,norm_mul,gamma_norm _ _ _ _ (unram_norm a),gamma_norm _ _ _ _ (unram_norm b),
    gamma_norm _ _ _ _ h,one_mul, one_mul]

end TruthMines.Results.TripleProductFiberObstruction
