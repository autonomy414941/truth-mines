module

public import TruthMines.Results.FewDistances.ThreeDistance64.RatioReduction
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Packing in an arbitrary three-dimensional norm and actual group caps -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear coordinates for a three-dimensional norm; not an isometry. -/
noncomputable def chartThree (h : Module.finrank ℝ E = 3) : (Fin 3 → ℝ) ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofFinrankEq ((Module.finrank_fin_fun ℝ).trans h.symm)

/-- The grouping cap in the normalized strict regime, in the original
normed space rather than a coordinate model. -/
theorem card_le27_of_medium_diameter (S : Finset E) (h : Module.finrank ℝ E = 3)
    {b c : ℝ} (hb : 2 < b) (hc : b < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c ‖x-y‖)
    (hm : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ b) :
    S.card ≤ 27 := by
  classical
  let e := chartThree h
  let U := S.image e.symm
  have hpal : ∀ x ∈ U, ∀ y ∈ U, InPalette b c (pulledDist e x y) := by
    intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
    simpa only [pulledDist, map_sub, ContinuousLinearEquiv.apply_symm_apply] using hp x' hx' y' hy'
  have hd : ∀ x ∈ U, ∀ y ∈ U, pulledDist e x y ≤ b := by
    intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
    simpa only [pulledDist, map_sub, ContinuousLinearEquiv.apply_symm_apply] using hm x' hx' y' hy'
  simpa only [U, Finset.card_image_of_injective S e.symm.injective] using
    diameter_b_card_le27 e U hb hc hpal hd

/-- In dimension three any equilateral family has at most eight marks. -/
theorem equilateral_card_le_eight (S : Finset E) (h : Module.finrank ℝ E = 3)
    {r : ℝ} (hr : 0 < r)
    (heq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x-y‖ = r) :
    S.card ≤ 8 := by
  classical
  let e := chartThree h
  let f (x : E) := (r⁻¹ : ℝ) • e.symm x
  have hf : Function.Injective f := by
    intro x y hxy
    apply e.symm.injective
    have H := congrArg (fun z : Fin 3 → ℝ => r • z) hxy
    simpa [f, smul_smul, mul_inv_cancel₀ hr.ne'] using H
  have hnorm (x y : E) : pulledDist e (f x) (f y) = ‖x-y‖ / r := by
    simp only [pulledDist, f, map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le),
      div_eq_mul_inv, mul_comm]
  let T := S.image f
  have hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ pulledDist e x y := by
    intro x hx y hy hxy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
    rw [hnorm, heq x' hx' y' hy' (fun hxy' => hxy (congrArg f hxy')), div_self hr.ne']
  have hlim : ∀ x ∈ T, ∀ y ∈ T, pulledDist e x y ≤ 1 := by
    intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
    rw [hnorm]
    by_cases hxy : x' = y'
    · simp [hxy]
    · rw [heq x' hx' y' hy' hxy, div_self hr.ne']
  have hp := ordinary_packing_card e T (L := 1) (by norm_num) hsep hlim
  rw [show T = S.image f from rfl, Finset.card_image_of_injective S hf] at hp
  norm_num at hp
  exact_mod_cast hp

end TruthMines.FewDistances.ThreeDistance64
