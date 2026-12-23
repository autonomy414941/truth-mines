module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.CompactifiedAffineX
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.InfinityChart
import Mathlib.Tactic.LinearCombination

/-!
# The usual projective chart at the identity

The affine chart has its ordinary coordinate topology. At the identity the
one-point compactification topology agrees with the projective chart
(z,w)=(-x/y,-1/y), including over real and complex local fields.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology WeierstrassCurve
open scoped Classical Topology

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

variable {F : Type*} [NontriviallyNormedField F] (W : WeierstrassCurve F)

private theorem exists_large_x_lower_y (T : ℝ) (hT : 0 ≤ T) :
    ∃ R ≥ (1 : ℝ), ∀ {x y : F}, W.toAffine.Equation x y → R < ‖x‖ → T * ‖x‖ < ‖y‖ := by
  let B := T ^ 2 + ‖W.a₁‖ * T + ‖W.a₃‖ * T + ‖W.a₂‖ + ‖W.a₄‖ + ‖W.a₆‖
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro x y he hx
  by_contra! hy
  let r := ‖x‖
  let s := ‖y‖
  have h₁ : 1 ≤ r := (le_max_left _ _).trans hx.le
  have hr : 0 < r := zero_lt_one.trans_le h₁
  have hrr : r ≤ r ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hr.le h₁
  have hrr₁ : 1 ≤ r ^ 2 := h₁.trans hrr
  let f := y ^ 2 + W.a₁ * x * y + W.a₃ * y
  have hX : x ^ 3 = f - W.a₂ * x ^ 2 - W.a₄ * x - W.a₆ := by
    have hEq := (Affine.equation_iff x y).mp he
    unfold f
    linear_combination -hEq
  have hTriangle : ‖f - W.a₂ * x ^ 2 - W.a₄ * x - W.a₆‖ ≤
      ‖y ^ 2‖ + ‖W.a₁ * x * y‖ + ‖W.a₃ * y‖ +
        ‖W.a₂ * x ^ 2‖ + ‖W.a₄ * x‖ + ‖W.a₆‖ := by
    unfold f
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hBound : r ^ 3 ≤
      s ^ 2 + ‖W.a₁‖ * r * s + ‖W.a₃‖ * s + ‖W.a₂‖ * r ^ 2 + ‖W.a₄‖ * r + ‖W.a₆‖ := by
    simpa only [r, s, norm_mul, norm_pow, ← hX] using hTriangle
  have hYSq : s ^ 2 ≤ T ^ 2 * r ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hProduct : ‖W.a₁‖ * r * s ≤ (‖W.a₁‖ * T) * r ^ 2 := by
    calc
      _ ≤ ‖W.a₁‖ * r * (T * r) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by ring
  have hY : ‖W.a₃‖ * s ≤ (‖W.a₃‖ * T) * r ^ 2 := by
    calc
      _ ≤ ‖W.a₃‖ * (T * r) := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = (‖W.a₃‖ * T) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrr (by positivity)
  have hXlin := mul_le_mul_of_nonneg_left hrr (norm_nonneg W.a₄)
  have hConst := le_mul_of_one_le_right (norm_nonneg W.a₆) hrr₁
  have hMain : r ^ 3 ≤ B * r ^ 2 := by
    have hS := add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hYSq hProduct) hY) (le_refl (‖W.a₂‖ * r ^ 2))) hXlin) hConst
    exact hBound.trans (hS.trans (le_of_eq (by dsimp [B]; ring)))
  have hRB : r ≤ B := (mul_le_mul_iff_of_pos_right (pow_pos hr 2)).mp (by
    nlinarith only [hMain])
  exact hx.not_ge (hRB.trans (le_max_right _ _))

variable [W.IsElliptic]
local notation "G" => W.toAffine.Point

local instance : TopologicalSpace G := nativePointAffineCompactificationTopology W

private theorem nativePoint_eventually_affine_norm_x_gt [ProperSpace F] (R : ℝ) :
    ∀ᶠ P in 𝓝 (0 : G), P ≠ 0 → R < ‖(nativeAffineCoordinates W P).1‖ := by
  let B := Metric.closedBall (0 : F) R
  have hB : IsClosed B ∧ IsCompact B := ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  have hC : ContinuousAt (nativePointCompactifiedX W) (0 : G) :=
    (nativePointCompactifiedX_continuous W).continuousAt
  have h₀ : nativePointCompactifiedX W (0 : G) = OnePoint.infty := rfl
  rw [ContinuousAt, h₀] at hC
  filter_upwards [hC.eventually (OnePoint.hasBasis_nhds_infty.mem_of_mem hB)] with P hP hNZ
  cases P with
  | zero => exact (hNZ rfl).elim
  | some x y he =>
    change R < ‖x‖
    change (↑x : OnePoint F) ∈ OnePoint.some '' Bᶜ ∪ {OnePoint.infty} at hP
    rcases hP with ⟨u, hu, heq⟩ | hP
    · have hux : u = x := OnePoint.coe_injective heq
      subst u
      simpa only [B, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hu
    · simp at hP

private theorem nativePoint_eventually_large_y [ProperSpace F] (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ P in 𝓝 (0 : G), P ≠ 0 →
      1 ≤ ‖(nativeAffineCoordinates W P).1‖ ∧
        T * ‖(nativeAffineCoordinates W P).1‖ < ‖(nativeAffineCoordinates W P).2‖ := by
  obtain ⟨R, hR, hS⟩ := exists_large_x_lower_y W T hT
  filter_upwards [nativePoint_eventually_affine_norm_x_gt W R] with P hP hn
  cases P with
  | zero => exact (hn rfl).elim
  | some x y he => exact ⟨hR.trans (hP hn).le, hS he.1 (hP hn)⟩

/-- Convergence to the identity follows from convergence of the reciprocal
y-coordinate in the projective chart containing the identity. -/
theorem nativePoint_tendsto_zero_of_nativeW {β : Type*} {l : Filter β} {P : β → G}
    (hY : ∀ᶠ i in l, P i ≠ 0 → (nativeAffineCoordinates W (P i)).2 ≠ 0)
    (hRec : Tendsto (fun i ↦ nativeW W (P i)) l (𝓝 0)) :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    Tendsto P l (𝓝 (0 : G)) := by
  apply (nativePointAffineCompactification_isInducing W).tendsto_nhds_iff.mpr
  change Tendsto (fun i ↦ nativePointAffineCompactificationEquiv W (P i)) l
    (𝓝 (OnePoint.infty : OnePoint (NativeAffineLocus W)))
  refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr ?_
  intro S hS
  let yNorm (Q : NativeAffineLocus W) : ℝ := ‖Q.val.2‖
  have hyNorm : Continuous yNorm := by unfold yNorm; fun_prop
  obtain ⟨C, hC⟩ := hS.2.bddAbove_image hyNorm.continuousOn
  have hCpos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hNorm : Tendsto (fun i ↦ ‖nativeW W (P i)‖) l (𝓝 0) := by
    simpa only [norm_zero] using hRec.norm
  filter_upwards [hY, hNorm.eventually (Iio_mem_nhds (inv_pos.mpr hCpos))] with i hi hSmall
  cases hP : P i with
  | zero => exact Or.inr rfl
  | some x y he =>
    let Q : NativeAffineLocus W := ⟨(x, y), he.1⟩
    have hy : y ≠ 0 := by
      simpa only [hP, nativeAffineCoordinates] using hi (by rw [hP]; simp)
    have hSmall' : ‖y‖⁻¹ < (max C 1)⁻¹ := by
      simpa [hP, nativeW, norm_inv] using hSmall
    have hOut : Q ∉ S := fun hQ ↦
      hSmall'.not_ge (inv_anti₀ (norm_pos_iff.mpr hy)
        ((hC (Set.mem_image_of_mem yNorm hQ)).trans (le_max_left _ _)))
    exact Or.inl ⟨Q, hOut, rfl⟩

/-- At the identity the compactification topology is exactly convergence
in the projective chart. Together with the affine convergence criterion
and continuity of ordinary affine coordinates, this identifies the
compactification topology with the usual coordinate topology on the curve. -/
theorem nativePoint_tendsto_zero_iff_infinityCoordinates [ProperSpace F]
    {β : Type*} {l : Filter β} {P : β → G} :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    Tendsto P l (𝓝 (0 : G)) ↔
      (∀ᶠ i in l, P i ≠ 0 → (nativeAffineCoordinates W (P i)).2 ≠ 0) ∧
        Tendsto (fun i ↦ (nativeZ W (P i), nativeW W (P i))) l (𝓝 (0, 0)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hY, hc⟩ ↦ nativePoint_tendsto_zero_of_nativeW W hY hc.snd_nhds⟩
  have hY : ∀ᶠ i in l, P i ≠ 0 → (nativeAffineCoordinates W (P i)).2 ≠ 0 := by
    filter_upwards [h.eventually (nativePoint_eventually_large_y W 1 zero_le_one)] with i hi hn
    have hp : 0 ≤ 1 * ‖(nativeAffineCoordinates W (P i)).1‖ := by positivity
    exact norm_pos_iff.mp (hp.trans_lt (hi hn).2)
  refine ⟨hY, Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)⟩
  filter_upwards [h.eventually (nativePoint_eventually_large_y W ε⁻¹ (inv_nonneg.mpr hε.le))]
    with i hi
  cases hP : P i with
  | zero => simpa [hP, nativeZ, nativeW] using hε
  | some x y he =>
    have hN : (Affine.Point.some x y he : G) ≠ 0 := by simp
    rw [hP] at hi
    obtain ⟨hx, hy⟩ := hi hN
    change 1 ≤ ‖x‖ at hx
    change ε⁻¹ * ‖x‖ < ‖y‖ at hy
    have hyPos : 0 < ‖y‖ := (mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg _)).trans_lt hy
    have hX : ‖x‖ < ε * ‖y‖ := by
      have hStep := mul_lt_mul_of_pos_left hy hε
      rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hStep
    have hz : ‖-(x / y)‖ < ε := by
      rw [norm_neg, norm_div]
      exact (div_lt_iff₀ hyPos).mpr (by simpa only [mul_comm] using hX)
    have hw : ‖-y⁻¹‖ < ε := by
      rw [norm_neg, norm_inv, ← one_div]
      exact (div_lt_iff₀ hyPos).mpr (by simpa only [mul_comm] using hx.trans_lt hX)
    simpa [hP, nativeZ, nativeW, Prod.dist_eq, dist_zero_right, max_lt_iff] using And.intro hz hw

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end

end
