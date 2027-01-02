/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticRepeatedLocal
import all TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundarySpectrum
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Tactic.Ring

/-! # Local unit eigenline product equations through the horizons

The repeated-spectrum frame identities transfer to any actual local
unit section by its true sign germ. Continuity across the dense
interior then gives the same equations on a neighborhood meeting
the horizon, without a global choice of unit section. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

theorem staticWeylRepeatedOpenSet_eq_univ (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    staticWeylRepeatedOpenSet S hgap = univ := by
  have h : {q | staticWeylDiscriminant S hgap q = 0} = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨E,_,_,_,_,hd,_,_,_⟩ := staticWeylValues_eigenbasis S hgap q
    change staticWeylDiscriminant S hgap q = 0
    rw [hd, staticWeylValues_repeated S hgap q]
    simp
  rw [staticWeylRepeatedOpenSet,h,interior_univ]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem staticCovariant_neg (S : CompactOrientedStaticDeSitterTriple M)
    (X : Fld) {p : M} (hX : MDifferentiableAt I3 I3.tangent (T% X) p) :
    S.cov (-X) p = - S.cov X p := by
  have he : (-X) = (fun _ : M => (-1:ℝ)) • X := by
    funext q
    change -X q = (-1:ℝ) • X q
    simp
  rw [he, S.cov.isCovariantDerivativeOnUniv.leibniz hX mdifferentiableAt_const]
  simp [mvfderiv_const]

/-- Actual arbitrary local unit section, positive-lapse point.
No globally smooth eigenframe or orientation is assumed. -/
theorem staticRepeated_unitLine_interior (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) (hV : 0 < S.V p) (u : TangentSpace I3 p) :
    let r := staticWeylScale S hgap
    S.cov nu p u = (S.g.form p (nu p) u / r p) • riemannianGrad S.g r p -
      (mvfderiv I3 r p (nu p) / r p) • u ∧
    mvfderiv I3 (S.V*r) p u = mvfderiv I3 (S.V*r) p (nu p)*S.g.form p (nu p) u := by
  have hrp : p ∈ staticWeylStrictSet S hgap ∪ staticWeylRepeatedOpenSet S hgap := by
    rw [staticWeylRepeatedOpenSet_eq_univ S hgap, union_univ]
    trivial
  obtain ⟨A,hA,hpa,F,hF⟩ := staticWeyl_exists_regular_frame S hgap hrp
  let r := staticWeylScale S hgap
  have hD := F.repeated_covariant hgap hF hA hpa hV u
  have hL := F.repeated_lapse_scale hgap hF hA hpa hV u
  have hν := (hn p hp).contMDiffAt (hU.mem_nhds hp)
  have hE := (F.smooth 0 p hpa).contMDiffAt (hA.mem_nhds hpa)
  have hBoth : ∀ᶠ q in 𝓝 p, S.g.form q (F.e 0 q) (F.e 0 q)=1 ∧
      S.g.form q (nu q) (nu q)=1 ∧
      (∀ u, staticWeyl3 S q (F.e 0 q) u=staticWeylLargest S hgap q*S.g.form q (F.e 0 q) u) ∧
      (∀ u, staticWeyl3 S q (nu q) u=staticWeylLargest S hgap q*S.g.form q (nu q) u) := by
    filter_upwards [hU.mem_nhds hp,hA.mem_nhds hpa] with q hq hqA
    refine ⟨by simpa using F.orthonormal q hqA 0 0,(he q hq).1, ?_, (he q hq).2⟩
    intro u
    rw [F.eigen q hqA 0 u, hF q hqA 0,staticWeylValues_zero]
  rcases staticWeyl_unit_sections_eventually_sign S hgap p (F.e 0) nu hE hν hBoth with hs|hs
  · have hcov := S.cov.isCovariantDerivativeOn.congr_of_eventuallyEq
      (hν.mdifferentiableAt (by simp)) (hE.mdifferentiableAt (by simp)) Filter.univ_mem hs
    change S.cov nu p u = _ ∧ _ = _
    rw [hcov, hs.self_of_nhds]
    exact ⟨hD,hL⟩
  · have hE' : MDifferentiableAt I3 I3.tangent (T% (-F.e 0)) p :=
      (hE.neg_section).mdifferentiableAt (by simp)
    have hcov := S.cov.isCovariantDerivativeOn.congr_of_eventuallyEq
      (hν.mdifferentiableAt (by simp)) hE' Filter.univ_mem hs
    rw [staticCovariant_neg S (F.e 0) (hE.mdifferentiableAt (by simp))] at hcov
    have hs0 : nu p = -F.e 0 p := hs.self_of_nhds
    change S.cov nu p u = _ ∧ _ = _
    rw [hcov,hs0,neg_apply]
    constructor
    · rw [hD]
      simp [map_neg, neg_apply, neg_div,neg_smul]
      abel
    · simpa only [map_neg,neg_apply,neg_mul_neg] using hL

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem eq_at_of_dense_interior {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {A : Set M} (hA : IsOpen A) {p : M} (hp : p ∈ A) {f g : M → Z}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (he : ∀ q ∈ A ∩ I3.interior M, f q = g q) : f p = g p := by
  have hd : Dense (I3.interior M) := (admissibleModel_halfSpace (m := 2) (N := M)).dense_interior
  have hcl : p ∈ closure (A ∩ I3.interior M) := by
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨q,hqW,hqi⟩ := mem_closure_iff_nhds.mp (hd p) (W∩A)
      (Filter.inter_mem hW (hA.mem_nhds hp))
    exact ⟨q,hqW.1,hqW.2,hqi⟩
  have : (𝓝[A ∩ I3.interior M] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  refine tendsto_nhds_unique_of_eventuallyEq (hf.continuousWithinAt (s := A ∩ I3.interior M))
    (hg.continuousWithinAt (s := A ∩ I3.interior M)) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact he q hq

/-- The actual conformal-line derivative equation on the entire native
closed shell, for every smooth local unit section. -/
theorem staticRepeated_unitLine_covariant (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) (u : TangentSpace I3 p) :
    let r := staticWeylScale S hgap
    S.cov nu p u = (S.g.form p (nu p) u / r p) • riemannianGrad S.g r p -
      (mvfderiv I3 r p (nu p) / r p) • u := by
  let X : Fld := extend Euc3 u
  have hUev : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  obtain ⟨A,hs,hA,hpa⟩ := mem_nhds_iff.mp
    (hUev.and (static_extend_eventually_smooth u))
  have hAU : A ⊆ U := fun q hq => (hs hq).1
  have hX : ContMDiffOn I3 I3.tangent ∞ (T% X) A :=
    fun q hq => (hs hq).2.contMDiffWithinAt
  have hν := (hn p hp).contMDiffAt (hU.mem_nhds hp)
  have hx := (hX p hpa).contMDiffAt (hA.mem_nhds hpa)
  let r := staticWeylScale S hgap
  let B := riemannianGrad S.g r
  let g := S.g.pairField nu X
  let d := fun q => mvfderiv I3 r q (nu q)
  let L : Fld := r • along S.cov X nu
  let R : Fld := g • B - d • X
  have hr := staticWeylScale_smooth S hgap p
  have hB := staticGrad_smoothAt S.g r hr
  have hg : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ g p :=
    (Bundle.contMDiffAt_section p).mp ((S.g.smooth_form p).clm_bundle_apply₂ hν hx)
  have hd : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ d p := staticScalarRate_smoothAt r nu hr hν
  have hL : ContMDiffAt I3 I3.tangent ∞ (T% L) p := hr.smul_section
    ((CurvatureHessian.along_contMDiffOn S.cov S.cov_smooth hA X nu hX (hn.mono hAU)
      p hpa).contMDiffAt (hA.mem_nhds hpa))
  have hR : ContMDiffAt I3 I3.tangent ∞ (T% R) p :=
    (hg.smul_section hB).sub_section (hd.smul_section hx)
  have hEq (q : M) (hq : q ∈ A ∩ I3.interior M) : L q = R q := by
    have hv := S.V_pos_interior q hq.2
    have heq := (staticRepeated_unitLine_interior S hgap hU nu hn he
      (hAU hq.1) hv (X q)).1
    have hqR : r q ≠ 0 := (staticWeylScale_pos S hgap q).ne'
    change r q • S.cov nu q (X q) = g q • B q - d q • X q
    rw [heq,smul_sub,smul_smul,smul_smul]
    change (r q * (g q / r q)) • B q - (r q * (d q / r q)) • X q = _
    have h₁ : r q * (g q / r q) = g q := by field_simp [hqR]
    have h₂ : r q * (d q / r q) = d q := by field_simp [hqR]
    rw [h₁,h₂]
  let e := chartAt HalfSpace3 p
  have hE : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpE : p ∈ e.source := mem_chart_source HalfSpace3 p
  have hL' := staticChartVectorCoord_smoothAt e hE hpE L hL
  have hR' := staticChartVectorCoord_smoothAt e hE hpE R hR
  have hh := eq_at_of_dense_interior hA hpa hL'.continuousAt hR'.continuousAt
    (fun q hq => by unfold staticChartVectorCoord; rw [hEq q hq])
  have hLR : L p = R p := (chartCoordEquiv hE hpE).injective hh
  have h0 : r p • S.cov nu p u = S.g.form p (nu p) u • B p - d p • u := by
    change r p • S.cov nu p (X p) = S.g.form p (nu p) (X p) • B p - d p • X p at hLR
    rw [show X p=u from extend_apply_self Euc3 u] at hLR
    exact hLR
  have hr0 : r p ≠ 0 := (staticWeylScale_pos S hgap p).ne'
  change S.cov nu p u = (S.g.form p (nu p) u / r p) • B p - (d p / r p) • u
  calc
    _ = (r p)⁻¹ • (r p • S.cov nu p u) := by rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
    _ = _ := by rw [h0,smul_sub,smul_smul,smul_smul]; simp [div_eq_mul_inv,mul_comm]

/-- The actual scaled lapse is constant in all tangent directions
perpendicular to the local unit eigenline, also at the true horizons. -/
theorem staticRepeated_unitLine_lapse_scale (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) (u : TangentSpace I3 p) :
    let r := staticWeylScale S hgap
    mvfderiv I3 (S.V*r) p u = mvfderiv I3 (S.V*r) p (nu p)*S.g.form p (nu p) u := by
  let X : Fld := extend Euc3 u
  have hUev : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  obtain ⟨A,hs,hA,hpa⟩ := mem_nhds_iff.mp
    (hUev.and (static_extend_eventually_smooth u))
  have hAU : A ⊆ U := fun q hq => (hs hq).1
  have hν := (hn p hp).contMDiffAt (hU.mem_nhds hp)
  have hx : ContMDiffAt I3 I3.tangent ∞ (T% X) p := (hs hpa).2
  let r := staticWeylScale S hgap
  let f := S.V*r
  have hf : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ f p :=
    (S.V_smooth p).smul (staticWeylScale_smooth S hgap p)
  have hl := staticScalarRate_smoothAt f X hf hx
  have hn' := staticScalarRate_smoothAt f nu hf hν
  have hg : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (S.g.pairField nu X) p :=
    (Bundle.contMDiffAt_section p).mp ((S.g.smooth_form p).clm_bundle_apply₂ hν hx)
  have hR : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞
      (fun q => mvfderiv I3 f q (nu q) * S.g.form q (nu q) (X q)) p := hn'.smul hg
  have hh := eq_at_of_dense_interior hA hpa hl.continuousAt hR.continuousAt
    (fun q hq => (staticRepeated_unitLine_interior S hgap hU nu hn he (hAU hq.1)
      (S.V_pos_interior q hq.2) (X q)).2)
  change mvfderiv I3 f p (X p) = _ at hh
  rw [show X p = u from extend_apply_self Euc3 u] at hh
  exact hh

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
