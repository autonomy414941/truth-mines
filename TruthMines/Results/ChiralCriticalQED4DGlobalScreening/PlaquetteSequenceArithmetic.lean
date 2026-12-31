/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ModelFiniteLawFacts

/-! # Volume growth and the exact finite-to-infinite energy constants -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Filter Topology Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem siteCard_tendsto_atTop (L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hL : ∀ μ,Tendsto (fun n ↦ L n μ) atTop atTop) :
    Tendsto (fun n ↦ Fintype.card (Site4D (L n))) atTop atTop := by
  apply tendsto_atTop_mono _ (hL 0)
  intro n
  let f (z : ZMod (L n 0)) : Site4D (L n) := Function.update 0 0 z
  have hf : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h 0
  have h := Fintype.card_le_of_injective f hf
  rw [ZMod.card] at h
  exact h

theorem siteCard_inv_tendsto (L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hL : ∀ μ,Tendsto (fun n ↦ L n μ) atTop atTop) :
    Tendsto (fun n ↦ (Fintype.card (Site4D (L n)):ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (siteCard_tendsto_atTop L hL))

theorem siteCard_ratio_tendsto (L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hL : ∀ μ,Tendsto (fun n ↦ L n μ) atTop atTop) :
    Tendsto (fun n ↦ (Fintype.card (Site4D (L n)):ℝ)/((Fintype.card (Site4D (L n)):ℝ)-1)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub (siteCard_inv_tendsto L hL)) (by norm_num)
  simp only [sub_zero,div_one] at h
  apply h.congr'
  filter_upwards with n
  have hn : (Fintype.card (Site4D (L n)):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  change 1/(1-(Fintype.card (Site4D (L n)):ℝ)⁻¹)=_
  rw [show 1-(Fintype.card (Site4D (L n)):ℝ)⁻¹=
      ((Fintype.card (Site4D (L n)):ℝ)-1)/(Fintype.card (Site4D (L n)):ℝ) by field_simp]
  rw [div_div_eq_mul_div,one_mul]

theorem wilsonMaxwellLowerBound_tendsto (L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hL : ∀ μ,Tendsto (fun n ↦ L n μ) atTop atTop) (Nf : ℕ) :
    Tendsto (fun n ↦ wilsonUniformMaxwellRatioLowerBound (L n) Nf) atTop
      (𝓝 (wilsonInfiniteVolumeMaxwellLowerBound Nf)) := by
  unfold wilsonUniformMaxwellRatioLowerBound wilsonInfiniteVolumeMaxwellLowerBound
  have h := siteCard_ratio_tendsto L hL
  have h' := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (-1:ℝ))).sub (((tendsto_const_nhds (x := 16*Real.log 18/3)).mul h).mul
      (tendsto_const_nhds (x := (Nf:ℝ)))))
  simpa [Function.comp_def] using h'

theorem staggeredMaxwellLowerBound_tendsto (L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hL : ∀ μ,Tendsto (fun n ↦ L n μ) atTop atTop) (Nf : ℕ) :
    Tendsto (fun n ↦ staggeredUniformMaxwellRatioLowerBound (L n) Nf) atTop
      (𝓝 (staggeredInfiniteVolumeMaxwellLowerBound Nf)) := by
  unfold staggeredUniformMaxwellRatioLowerBound staggeredInfiniteVolumeMaxwellLowerBound
  have h := siteCard_ratio_tendsto L hL
  have h' := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (-1:ℝ))).sub (((tendsto_const_nhds (x := 4*Real.log 2/3)).mul h).mul
      (tendsto_const_nhds (x := (Nf:ℝ)))))
  simpa [Function.comp_def] using h'

theorem plaquetteVarianceLowerBound_mono (e e' : ℝ) (he : 0<e) (hle : e≤e') :
    plaquetteVarianceLowerBound e≤plaquetteVarianceLowerBound e' := by
  unfold plaquetteVarianceLowerBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have h : 8*Real.pi/e'≤8*Real.pi/e :=
    div_le_div_of_nonneg_left (by positivity) he hle
  have hmax : max (2:ℝ) (8*Real.pi/e')≤max 2 (8*Real.pi/e) := max_le_max le_rfl h
  have hsq := pow_le_pow_left₀ (show (0:ℝ)≤max 2 (8*Real.pi/e') by positivity) hmax 2
  linarith

theorem eventual_positiveHalf_upper (K : ℕ→Fin 4→ℕ)
    (hK : ∀ μ,Tendsto (fun n ↦ K n μ) atTop atTop) (supp : Finset SiteZ4) (α : Fin 4) :
    ∀ᶠ n in atTop,∀ x∈supp,x α<(2*K n α:ℤ) := by
  classical
  apply (Filter.eventually_all_finset supp).mpr
  intro x _
  have ht : Tendsto (fun n ↦ (K n α:ℤ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (hK α)
  have h := ht.eventually_ge_atTop (max 0 (x α)+1)
  filter_upwards [h] with n hn
  have hx : x α<(K n α:ℤ) := by have hh : x α≤max 0 (x α) := le_max_right _ _; omega
  have hn0 : 0≤(K n α:ℤ) := by positivity
  linarith

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
