-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ThetaSigma
public import Mathlib.Analysis.Complex.Liouville

/-!
# Surjectivity of the complex Tate parametrization

This is the previously verified complex-coordinate surjectivity argument:
if the meromorphic X-coordinate omitted a value, its reciprocal difference
would extend to an entire function periodic under the genuine period pair.
The native compact-range theorem and Liouville force it to be constant,
contradicting its zero at a pole. The existing cubic and parity identities
then give surjectivity onto the actual affine Weierstrass point type.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.AlgebraicGeometry.Hodge (pairPeriodLattice isClosed_pairPeriodLattice
  isCompact_range_of_periodic_pairPeriodLattice)

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

/-- **Complex Surjectivity of `XE`**:
For every `x₀ : ℂ`, there exists `z ∉ pairPeriodLattice ω₁ (ω₁ * τ)` with
`XE ω₁ (cexp (2 * π * I * τ)) z = x₀`. -/
theorem exists_XE_eq_of_not_mem {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (x₀ : ℂ) :
    ∃ z ∉ pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ)),
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z = x₀ := by
  classical
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  by_contra hno
  have hno' : ∀ z ∉ Λ, XE ω₁ q z ≠ x₀ := fun z hz h ↦ hno ⟨z, hz, h⟩
  let g : ℂ → ℂ := fun z ↦ if z ∈ Λ then 0 else (XE ω₁ q z - x₀)⁻¹
  have hper : ∀ z : ℂ, ∀ lam ∈ Λ, g (z + lam) = g z := by
    intro z lam hlam
    have hiff : z + lam ∈ Λ ↔ z ∈ Λ :=
      ⟨fun h ↦ by simpa using Λ.add_mem h (Λ.neg_mem hlam),
       fun h ↦ Λ.add_mem h hlam⟩
    dsimp only [g]
    by_cases hz : z ∈ Λ
    · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz]
    · rw [ite_eq_right (mt hiff.mp hz), ite_eq_right hz, XE_add_period hω₁ τ z hlam]
  have hd0 : HasDerivAt g 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hg0 : g 0 = 0 := ite_eq_left (Λ.zero_mem)
    have hX := tendsto_sq_mul_XE_zero hω₁ hq1
    have hid0 : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun t : ℂ ↦ t ^ 2 * XE ω₁ q t - x₀ * t ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have h0 : Tendsto (fun t : ℂ ↦ x₀ * t ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 (x₀ * 0 ^ 2)) :=
        (hid0.pow 2).const_mul x₀
      have h1 := hX.sub h0
      simpa using h1
    have hquot : Tendsto (fun t : ℂ ↦ t / (t ^ 2 * XE ω₁ q t - x₀ * t ^ 2))
        (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hdiv := Filter.Tendsto.div hid0 hden one_ne_zero
      rwa [zero_div] at hdiv
    refine hquot.congr' ?_
    filter_upwards [eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ,
      self_mem_nhdsWithin] with t ht_Λ ht_ne
    have ht_ne' : t ≠ 0 := ht_ne
    have hsub_ne : XE ω₁ q t - x₀ ≠ 0 := sub_ne_zero.mpr (hno' t ht_Λ)
    change t / (t ^ 2 * XE ω₁ q t - x₀ * t ^ 2) = t⁻¹ • (g (0 + t) - g 0)
    rw [zero_add, hg0, sub_zero]
    dsimp only [g]
    have ht_Λ' : t ∉ Λ := ht_Λ
    rw [ite_eq_right ht_Λ', smul_eq_mul]
    field_simp [ht_ne', hsub_ne]
  have hg_diff : Differentiable ℂ g := by
    intro z₀
    by_cases hz₀ : z₀ ∈ Λ
    · have hsub_d : HasDerivAt (fun z : ℂ ↦ z - z₀) 1 z₀ := by
        simpa using (hasDerivAt_id z₀).sub_const z₀
      have hd0' : HasDerivAt g 0 ((fun z : ℂ ↦ z - z₀) z₀) := by
        dsimp only; rw [sub_self]; exact hd0
      have hd_shift : HasDerivAt (g ∘ fun z : ℂ ↦ z - z₀) (0 * 1) z₀ :=
        HasDerivAt.comp (h := fun z : ℂ ↦ z - z₀) z₀ hd0' hsub_d
      have heq : g = (g ∘ fun z : ℂ ↦ z - z₀) := by
        ext z
        dsimp only [Function.comp_apply]
        have hp := hper (z - z₀) z₀ hz₀
        rwa [sub_add_cancel] at hp
      rw [heq]
      exact hd_shift.differentiableAt
    · have hopen : IsOpen ((Λ : Set ℂ)ᶜ) := (isClosed_pairPeriodLattice (ω₁ : ℂ) (Complex.ofReal_ne_zero.mpr hω₁.ne') τ).isOpen_compl
      have hd_inv : DifferentiableAt ℂ (fun z : ℂ ↦ (XE ω₁ q z - x₀)⁻¹) z₀ :=
        ((((differentiableOn_XE hω₁ τ).differentiableAt (hopen.mem_nhds hz₀)).sub_const x₀).inv
          (sub_ne_zero.mpr (hno' z₀ hz₀)))
      refine hd_inv.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz₀] with z hz
      dsimp only [g]
      exact ite_eq_right hz
  obtain ⟨z, hz⟩ := (eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ).exists
  have hz' : z ∉ Λ := hz
  have hcompact := isCompact_range_of_periodic_pairPeriodLattice
    (ω₁ : ℂ) (Complex.ofReal_ne_zero.mpr hω₁.ne') τ g hg_diff.continuous hper
  have heq0 := hg_diff.apply_eq_apply_of_bounded hcompact.isBounded z 0
  have hg0 : g 0 = 0 := ite_eq_left (Λ.zero_mem)
  have hgz : g z ≠ 0 := by
    dsimp only [g]
    rw [ite_eq_right hz']
    exact inv_ne_zero (sub_ne_zero.mpr (hno' _ hz'))
  exact hgz (heq0.trans hg0)

/-- Surjectivity of `ellipticParamPoint hω₁ τ hA hB` onto all complex affine points of
`shortWeierstrassCurve A B`. -/
theorem ellipticParamPoint_surjective {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    [(shortWeierstrassCurve A B).IsElliptic]
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    (P : (shortWeierstrassCurve A B).toAffine.Point) :
    ∃ z : ℂ, ellipticParamPoint hω₁ τ hA hB z = P := by
  cases P with
  | zero =>
    exact ⟨0, (ellipticParamPoint_eq_zero_iff hω₁ τ hA hB 0).mpr ((pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ))).zero_mem)⟩
  | some x₀ y₀ hns₀ =>
    set q := cexp (2 * Real.pi * I * (τ : ℂ))
    set Λ := pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ))
    have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    obtain ⟨z, hz_not, hXz⟩ := exists_XE_eq_of_not_mem hω₁ τ x₀
    have hYz_sq : YE ω₁ q z ^ 2 = y₀ ^ 2 := by
      rw [YE_sq_eq_cubic hω₁ τ hA hB hz_not, hXz, shortCurve_eq_of_affine hns₀.1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYz_sq with hY | hYneg
    · refine ⟨z, ?_⟩
      obtain ⟨_, hpt⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA hB hz_not
      rw [hpt]
      dsimp [q] at hY
      simp [hXz, hY]
    · have hnz_not : -z ∉ Λ := fun hmem ↦ hz_not (by change z ∈ Λ; simpa using Λ.neg_mem hmem)
      refine ⟨-z, ?_⟩
      obtain ⟨_, hpt⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA hB hnz_not
      rw [hpt]
      have hXn : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (-z) = x₀ := by rw [XE_neg, hXz]
      have hYn : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (-z) = y₀ := by
        dsimp [q] at hq1 hYneg
        rw [YE_neg ω₁ hq1 z, hYneg, neg_neg]
      simp [hXn, hYn]

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve
