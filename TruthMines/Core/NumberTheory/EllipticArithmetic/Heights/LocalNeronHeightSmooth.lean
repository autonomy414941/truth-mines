module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightCompletion
public import TruthMines.Core.NumberTheory.Arith.Place.Padic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.SmoothReductionGroup
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.SmoothSpecialization
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic

/-!
# Local Néron height on the smooth reduction subgroup

We prove the smooth-reduction formula of Silverman, *The Arithmetic of
Elliptic Curves*, Appendix C.18, Theorem 18.3(b), on the native smooth-reduction
subgroup, with the rational p-adic specialization for every prime.
A smooth affine reduction cannot annihilate both duplication
quartics, and in the infinity residue class the normalized numerator is a
unit. The genuine subgroup law keeps every doubling iterate in these
cases, so the Tate correction vanishes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve IsLocalRing Polynomial
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers norm_coe_le_one residue_eq_zero_iff_norm)
open scoped Padic Classical

noncomputable section

section NativeSmoothHeight

private theorem evalPhi_two {A : Type*} [CommRing A] (W : WeierstrassCurve A) (x : A) :
    (W.Φ 2).eval x = x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ := by
  simp [WeierstrassCurve.Φ_two]

private theorem evalPsiTwoSq {A : Type*} [CommRing A] (W : WeierstrassCurve A) (x : A) :
    W.Ψ₂Sq.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  simp [WeierstrassCurve.Ψ₂Sq]

private theorem map_evalPhi_two {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (W : WeierstrassCurve A) (x : A) :
    f ((W.Φ 2).eval x) = ((W.map f).Φ 2).eval (f x) := by
  have h₂ : f (2 : A) = 2 := map_ofNat f 2
  simp [h₂]

private theorem map_evalPsiTwoSq {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (W : WeierstrassCurve A) (x : A) :
    f (W.Ψ₂Sq.eval x) = (W.map f).Ψ₂Sq.eval (f x) := by
  simp [evalPsiTwoSq]

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [IsDiscreteValuationRing (integers K)]
local notation "O" => integers K
local notation "ρ" => residue O

private theorem affineDuplQuarticRadius_eq_one (W : WeierstrassCurve K) [W.IsMinimal O] (X Y : O)
    (h : (W.reduction O).toAffine.Nonsingular (ρ X) (ρ Y)) :
    max ‖(W.Φ 2).eval (X : K)‖ ‖W.Ψ₂Sq.eval (X : K)‖ = 1 := by
  let M := W.integralModel O
  let f := algebraMap O K
  let G := (M.Φ 2).eval X
  let F := M.Ψ₂Sq.eval X
  have hM : M.map f = W := baseChange_integralModel_eq O W
  have hG : (G : K) = (W.Φ 2).eval (X : K) := by
    change f ((M.Φ 2).eval X) = (W.Φ 2).eval (f X)
    rw [map_evalPhi_two, hM]
  have hF : (F : K) = W.Ψ₂Sq.eval (X : K) := by
    change f (M.Ψ₂Sq.eval X) = W.Ψ₂Sq.eval (f X)
    rw [map_evalPsiTwoSq, hM]
  rw [← hG, ← hF]
  have hGred : ρ G = ((W.reduction O).Φ 2).eval (ρ X) :=
    map_evalPhi_two (ρ) M X
  have hFred : ρ F = (W.reduction O).Ψ₂Sq.eval (ρ X) :=
    map_evalPsiTwoSq (ρ) M X
  refine le_antisymm (max_le (norm_coe_le_one G) (norm_coe_le_one F)) ?_
  obtain hden | hnum := Affine.den_duplication_ne_zero_or_num_duplication_ne_zero h
  · have hunit : ‖(F : K)‖ = 1 := (valuationInteger_norm_eq_one_iff_residue_ne_zero F).mpr
      (by simpa only [hFred, evalPsiTwoSq] using hden)
    exact hunit.symm.le.trans (le_max_right _ _)
  · have hunit : ‖(G : K)‖ = 1 := (valuationInteger_norm_eq_one_iff_residue_ne_zero G).mpr
      (by simpa only [hGred, evalPhi_two] using hnum)
    exact hunit.symm.le.trans (le_max_left _ _)

private theorem logDuplicationRatio_smoothAffine_eq_zero (W : WeierstrassCurve K) [W.IsMinimal O] (X Y : O)
    (h : W.toAffine.Nonsingular (X : K) (Y : K))
    (hR : (W.reduction O).toAffine.Nonsingular (ρ X) (ρ Y)) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W
      (Affine.Point.some (X : K) (Y : K) h) = 0 := by
  rw [logDuplicationRatio_some]
  change Real.log (max ‖(X : K)^4 - W.b₄ * (X : K)^2 - 2*W.b₆*(X : K) - W.b₈‖
    ‖4*(X : K)^3 + W.b₂*(X : K)^2 + 2*W.b₄*(X : K) + W.b₆‖) -
    4 * Real.log (max ‖(X : K)‖ 1) = 0
  rw [← evalPhi_two W (X : K), ← evalPsiTwoSq W (X : K),
    affineDuplQuarticRadius_eq_one W X Y hR, max_eq_right (norm_coe_le_one X), Real.log_one]
  ring

private theorem logDuplicationRatio_normX_gt_one_eq_zero (W : WeierstrassCurve K)
    [W.IsMinimal O] {x y : K} (h : W.toAffine.Nonsingular x y) (hx : 1 < ‖x‖) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W (Affine.Point.some x y h) = 0 := by
  let M := W.integralModel O
  let f := algebraMap O K
  have hM : M.map f = W := baseChange_integralModel_eq O W
  have hn : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  have hZnorm : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
  let Z : O := ⟨x⁻¹, mem_integers.mpr hZnorm.le⟩
  have hZ : f Z = x⁻¹ := rfl
  have hZr : ρ Z = 0 := (residue_eq_zero_iff_norm (x := Z)).mpr hZnorm
  let G : O := 1 - M.b₄ * Z ^ 2 - 2 * M.b₆ * Z ^ 3 - M.b₈ * Z ^ 4
  let F : O := 4 * Z + M.b₂ * Z ^ 2 + 2 * M.b₄ * Z ^ 3 + M.b₆ * Z ^ 4
  have hf₂ : f (2 : O) = 2 := map_ofNat f 2
  have hf₄ : f (4 : O) = 4 := map_ofNat f 4
  have hG : f G = 1 - W.b₄ * (x⁻¹)^2 - 2 * W.b₆ * (x⁻¹)^3 - W.b₈ * (x⁻¹)^4 := by
    rw [← hM]
    simp [G, hZ, hf₂]
  have hF : f F = 4 * x⁻¹ + W.b₂ * (x⁻¹)^2 + 2 * W.b₄ * (x⁻¹)^3 + W.b₆ * (x⁻¹)^4 := by
    rw [← hM]
    simp [F, hZ, hf₂, hf₄]
  have hg : (W.Φ 2).eval x = x^4 * f G := by
    rw [evalPhi_two, hG]
    field_simp [hn]
  have hf : W.Ψ₂Sq.eval x = x^4 * f F := by
    rw [evalPsiTwoSq, hF]
    field_simp [hn]
  have hgr : ρ G = 1 := by simp [G, hZr]
  have hg₁ : ‖f G‖ = 1 := (valuationInteger_norm_eq_one_iff_residue_ne_zero G).mpr (by simp [hgr])
  have hf₁ : ‖f F‖ ≤ 1 := norm_coe_le_one F
  rw [logDuplicationRatio_some]
  change Real.log (max ‖x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈‖
      ‖4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆‖) -
        4 * Real.log (max ‖x‖ 1) = 0
  rw [← evalPhi_two W x, ← evalPsiTwoSq W x, hg, hf, norm_mul, norm_mul,
    ← mul_max_of_nonneg _ _ (norm_nonneg _), hg₁, max_eq_left hf₁, mul_one,
    max_eq_left hx.le, norm_pow, Real.log_pow]
  push_cast
  ring

/-- Genuine smooth specialization makes the local distortion vanish. -/
theorem logDuplicationRatio_eq_zero_of_nativeSmoothSpecializes (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal O]
    (P : W.toAffine.Point) (hP : ∃ Q, nativeSmoothSpecializes W P Q) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W P = 0 := by
  rcases hP with ⟨Q, hQ⟩
  match P, Q with
  | 0, _ => exact logDuplicationRatio_zero (NormedField.toAbsoluteValue K) W
  | .some x y h, 0 =>
    have hInf : nativeProjectiveSpecializesInfinity W (Affine.Point.some x y h) := hQ
    have hy : 1 < ‖y‖ := (reduces_infinity_affine_iff.mp
      ((nativeProjectiveSpecializesInfinity_iff W _).mp hInf)).1
    have hx : 1 < ‖x‖ := by
      by_contra! hbad
      exact (not_lt_of_ge (norm_y_le_one_of_integral_x W (normIntegral_of_isIntegral W) h.1 hbad)) hy
    exact logDuplicationRatio_normX_gt_one_eq_zero W h hx
  | .some x y h, .some xbar ybar hR =>
    obtain ⟨X, Y, hx, hy, hxbar, hybar⟩ := hQ
    cases hx
    cases hy
    cases hxbar
    cases hybar
    exact logDuplicationRatio_smoothAffine_eq_zero W X Y h hR





private theorem localNeronHeight_eq_of_subgroup_with_zero_ratio (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (E₀ : AddSubgroup W.toAffine.Point)
    (hE₀ : ∀ P ∈ E₀, logDuplicationRatio (NormedField.toAbsoluteValue K) W P = 0)
    {x y : K} (h : W.toAffine.Nonsingular x y)
    (hP : Affine.Point.some x y h ∈ E₀) :
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y h, by simp⟩ =
      (1 / 2 : ℝ) * Real.log (max 1 ‖x‖) - Real.log ‖W.Δ‖ / 12 := by
  have ht (n : ℕ) : localTateSeriesTerm (NormedField.toAbsoluteValue K) W
      (Affine.Point.some x y h) n = 0 := by
    rw [localTateSeriesTerm, hE₀ _ (E₀.nsmul_mem hP _), mul_zero]
  rw [localNeronHeight, localNumberFieldNeronTateHeight_eq_half_logPos_of_tateSeries_zero _ _ _ ht]
  simp [Real.posLog_eq_log_max_one, norm_nonneg]


/-- On a subgroup consisting of smoothly specializing points, the local
correction vanishes identically along every doubling orbit. -/
theorem localNeronHeight_eq_of_smoothSubgroup (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (E₀ : AddSubgroup W.toAffine.Point)
    (hE₀ : ∀ P ∈ E₀, ∃ Q, nativeSmoothSpecializes W P Q)
    {x y : K} (h : W.toAffine.Nonsingular x y) (hP : Affine.Point.some x y h ∈ E₀) :
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y h, by simp⟩ =
      (1 / 2 : ℝ) * Real.log (max 1 ‖x‖) - Real.log ‖W.Δ‖ / 12 :=
  localNeronHeight_eq_of_subgroup_with_zero_ratio W E₀
    (fun P hP ↦ logDuplicationRatio_eq_zero_of_nativeSmoothSpecializes W P (hE₀ P hP)) h hP

end NativeSmoothHeight

section RationalPadicSpecialization
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "O" => integers K

theorem logDuplicationRatio_smooth_eq_zero (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal O]
    (P : W.toAffine.Point) (hP : P ∈ padicNativeSmoothReductionSubgroup W) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W P = 0 :=
  logDuplicationRatio_eq_zero_of_nativeSmoothSpecializes W P hP

/-- Silverman's smooth-reduction formula on the actual `E₀`, in the
discriminant normalization. An affine point is automatically nonidentity. -/
theorem padic_localNeronHeight_eq_of_smooth (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hP : Affine.Point.some x y h ∈ padicNativeSmoothReductionSubgroup W) :
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y h, by simp⟩ =
      (1 / 2 : ℝ) * Real.log (max 1 ‖x‖) - Real.log ‖W.Δ‖ / 12 :=
  localNeronHeight_eq_of_subgroup_with_zero_ratio W (padicNativeSmoothReductionSubgroup W)
    (logDuplicationRatio_smooth_eq_zero W) h hP

/-- The finite-place term over the rationals is computable directly on the
actual p-adic smooth reduction subgroup, in the same normalization as the
all-place formula. The supplied local model is the scalar extension of the
rational equation; admissible local changes use \`localNeronHeight_variableChange\`. -/
theorem rat_localNeronHeight_eq_of_padic_smooth (v : PPlace ℚ p)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] [(W.baseChange K).IsMinimal O]
    {P : W.toAffine.Point} (h₀ : P ≠ 0) {x y : K}
    (h : (W.baseChange K).toAffine.Nonsingular x y)
    (he : baseChangePointHom K W P = Affine.Point.some x y h)
    (hs : Affine.Point.some x y h ∈ padicNativeSmoothReductionSubgroup (W.baseChange K)) :
    localNeronHeight v.place.abv W ⟨P, h₀⟩ =
      (1 / 2 : ℝ) * Real.log (max 1 ‖x‖) - Real.log ‖(W.baseChange K).Δ‖ / 12 := by
  have hv (t : ℚ) : (NormedField.toAbsoluteValue K) (algebraMap ℚ K t) = v.place.abv t := by
    exact (v.abv_ratCast t).symm
  rw [← localNeronHeight_baseChange_eq v.place.abv (NormedField.toAbsoluteValue K) hv]
  convert padic_localNeronHeight_eq_of_smooth (W.baseChange K) h hs using 2
  exact Subtype.ext he

end RationalPadicSpecialization

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
