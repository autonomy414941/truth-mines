/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.MPHorizonLapseClosure

/-!
# Exact final geometric reduction

Once the genuine generator derivative of the metric vanishes on the
two-sided subcollar, translation invariance follows on each full real
generator line. The given traveling-wave isometry then supplies
the genuine rotational isometry. The all-spin MP specialization is
obtained from the already proved automatic lapse comparison. This
module is an internal implication, not an assertion that the
singular continuation has been proved.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

/-- True generator derivative zero gives all translations, with
the original metric and original generator time flow. -/
theorem vTranslationFlow_isometry_of_D0_zero
    {S:HorizonShell4} {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {ε:ℝ} (hε:ε≤S.r₀)
    (hzero:∀ x∈S.collar ε,∀ i j:I,D 0 (fun y=>g y i j) x=0) :
    ∀ s:ℝ,∀ x∈S.collar ε,∀ u v:E,
      form (g (HorizonShell4.vTranslationFlow s x))
        (fderiv ℝ (HorizonShell4.vTranslationFlow s) x u)
        (fderiv ℝ (HorizonShell4.vTranslationFlow s) x v)=form (g x) u v := by
  intro s x hx u v
  simp only [HorizonShell4.vTranslationFlow_fderiv,ContinuousLinearMap.id_apply]
  have he:g (HorizonShell4.vTranslationFlow s x)=g x := by
    ext i j
    let F:=fun t:ℝ=>g (NormalChart4.generatorLine (proj4 x) t) i j
    have hF (t:ℝ):HasDerivAt F 0 t := by
      have ht:NormalChart4.generatorLine (proj4 x) t∈S.collar ε := by
        change proj4 (embed4 t (proj4 x))∈S.U_shell∧|S.r_fn (proj4 (embed4 t (proj4 x)))|<ε
        simpa only [HorizonShell4.collar,Set.mem_setOf_eq,proj4_embed4] using hx
      have hd : DifferentiableAt ℝ (fun y=>g y i j) (NormalChart4.generatorLine (proj4 x) t) :=
        ((hg.smooth i j).contDiffAt ((S.collar_isOpen S.r₀).mem_nhds (S.collar_mono hε ht))).differentiableAt (by simp)
      have hh:=hd.hasFDerivAt.comp_hasDerivAt t (NormalChart4.generatorLine_hasDerivAt (proj4 x) t)
      rw [show fderiv ℝ (fun y=>g y i j) (NormalChart4.generatorLine (proj4 x) t) (e 0)=0 from
        hzero _ ht i j] at hh
      exact hh
    have hh:=is_const_of_deriv_eq_zero (fun t=>(hF t).differentiableAt)
      (fun t=>(hF t).deriv) (x 0+s) (x 0)
    change g (embed4 (x 0+s) (proj4 x)) i j=g (embed4 (x 0) (proj4 x)) i j at hh
    simpa only [HorizonShell4.vTranslationFlow,embed4_proj4] using hh
  rw [he]

theorem rotFlow5_isometry_of_translation
    {S:HorizonShell4} {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hΩ:Ω≠0) (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {ε:ℝ} (hε:ε≤S.r₀)
    (htime:∀ s:ℝ,∀ x∈S.collar ε,∀ u v:E,
      form (g (HorizonShell4.vTranslationFlow s x))
        (fderiv ℝ (HorizonShell4.vTranslationFlow s) x u)
        (fderiv ℝ (HorizonShell4.vTranslationFlow s) x v)=form (g x) u v) :
    ∀ θ:ℝ,∀ x∈S.collar ε,∀ u v:E,
      form (g (S.rotFlow5 θ x))
        (fderiv ℝ (S.rotFlow5 θ) x u)
        (fderiv ℝ (S.rotFlow5 θ) x v)=form (g x) u v := by
  intro θ x hx u v
  let s:=θ/Ω
  let T:=S.stationaryFlow Ω s
  let V:=HorizonShell4.vTranslationFlow (-s)
  have heq : V∘T=S.rotFlow5 θ := by
    funext y
    unfold V T HorizonShell4.vTranslationFlow HorizonShell4.stationaryFlow HorizonShell4.rotFlow5
    simp only [Function.comp_apply]
    have hs : s*Ω=θ:=div_mul_cancel₀ _ hΩ
    rw [proj4_embed4,embed4_zero_coord,add_neg_cancel_right,hs]
  have hT : DifferentiableAt ℝ T x :=
    ((S.contDiffOn_stationaryFlow Ω s ε).contDiffAt ((S.collar_isOpen ε).mem_nhds hx)).differentiableAt (by simp)
  have hV : DifferentiableAt ℝ V (T x) := by
    unfold V
    rw [HorizonShell4.vTranslationFlow_eq_add]
    exact differentiableAt_id.add_const _
  have hd : fderiv ℝ (S.rotFlow5 θ) x =
      (fderiv ℝ V (T x)).comp (fderiv ℝ T x) := by
    rw [←heq,fderiv_comp x hV hT]
  rw [hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,←heq,Function.comp_apply]
  exact (htime (-s) (T x) (S.stationaryFlow_mapsTo Ω s ε hx)
    (fderiv ℝ T x u) (fderiv ℝ T x v)).trans
    (hg.stationary_isometry s x (S.collar_mono hε hx) u v)

/-- Internal final bridge from the full generator-derivative result
to the unchanged frozen smooth rigidity statement. -/
theorem smoothCollarRigidity_of_time_zero
    (h:∀ (S:HorizonShell4) (Ω δ:ℝ) (g:MetricField) (Γ:E4→ℝ) (k:E4→E4),
      Ω≠0→SubsonicExtremalCollarVacuum S Ω g Γ k δ→
        ∃ ε:ℝ,0<ε∧ε≤S.r₀∧∀ x∈S.collar ε,∀ i j:I,D 0 (fun y=>g y i j) x=0) :
    Claim.smoothCollarRigidity := by
  intro S Ω δ g Γ k hΩ hg
  obtain ⟨ε,he,hε,hzero⟩:=h S Ω δ g Γ k hΩ hg
  have htime:=vTranslationFlow_isometry_of_D0_zero hg hε hzero
  exact ⟨ε,he,hε,rotFlow5_isometry_of_translation hΩ hg hε htime,htime⟩

/-- The frozen all-spin MP rigidity case is a literal specialization
of the general subsonic theorem, with automatic lapse matching. -/
theorem extremalMyersPerryCollarRigidity_of_smooth
    (h:Claim.smoothCollarRigidity) :
    Claim.extremalMyersPerryCollarRigidity := by
  intro a b Ω r₀ g ha hb hΩ hg
  obtain ⟨ε,he,hε,hrot,_⟩:=h (mpShell r₀ hg.rad_pos hg.rad_lt_one) Ω
    (mpMargin a b) g (mpCalGamma a b) (mpCalK a b) hΩ (mpExtremal_to_subsonic ha hb hΩ hg)
  have hε':ε≤r₀:=hε
  refine ⟨ε,he,hε',?_⟩
  intro θ x hx u v
  have hx':x∈(mpShell r₀ hg.rad_pos hg.rad_lt_one).collar ε := by
    rw [mpShell_collar hg.rad_pos hg.rad_lt_one hε'];exact hx
  have hh:=hrot θ x hx' u v
  rw [mpShell_flow5 hg.rad_pos hg.rad_lt_one] at hh
  exact hh

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
