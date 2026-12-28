/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingChart4Hessian5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma radialRay_mem (S : CompactT2HorizonShell3) {q : Vec4}
    (hq : q∈S.crossSectionSet3) {r : ℝ} (hr : r∈Ioo (-S.r₀) S.r₀) :
    radialRay S r q∈S.U_shell := S.ray_mem q hq.1 hq.2 r hr

lemma retractSection_radialRay (S : CompactT2HorizonShell3) {q : Vec4}
    (hq : q∈S.crossSectionSet3) {r : ℝ} (hr : r∈Ioo (-S.r₀) S.r₀) :
    retractSection S (radialRay S r q)=q := by
  unfold retractSection radialRay
  have hr' : S.r_fn (q+r • S.gradR4 q)=r := S.ray_r_fn q hq.1 hq.2 r hr
  rw [hr',S.gradR4_ray_eq hq.1 hq.2 hr,add_sub_cancel_right]

lemma radialConstant_normal_deriv (S : CompactT2HorizonShell3) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell)
    (hr : ∀ q∈S.U_shell, f (retractSection S q)=f q)
    {q : Vec4} (hq : q∈S.U_shell) :
    fderiv ℝ f q (S.gradR4 q)=0 := by
  let p := retractSection S q
  let r := S.r_fn q
  have hp : p∈S.crossSectionSet3 := retractSection_mem S hq
  have hr0 : r∈Ioo (-S.r₀) S.r₀ := abs_lt.mp (S.r_bounds q hq)
  have hqeq : radialRay S r p=q := S.retract_ray_eq q hq
  have hn : S.gradR4 q=S.gradR4 p := by
    rw [←hqeq]
    exact S.gradR4_ray_eq hp.1 hp.2 hr0
  have hd := ((hf.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp))
  have ht : HasDerivAt (fun t : ℝ => radialRay S t p) (S.gradR4 p) r := by
    unfold radialRay
    have h := (hasDerivAt_id r).smul_const (S.gradR4 p)
    rw [one_smul] at h
    exact h.const_add p
  have hd' : DifferentiableAt ℝ f (radialRay S r p) := by rwa [hqeq]
  have hh := hd'.hasFDerivAt.comp_hasDerivAt r ht
  have hev : (fun t : ℝ => f (radialRay S t p))=ᶠ[𝓝 r] fun _ => f p := by
    filter_upwards [isOpen_Ioo.mem_nhds hr0] with t ht
    rw [←hr _ (radialRay_mem S hp ht),retractSection_radialRay S hp ht]
  have hz := (hasDerivAt_const r (f p)).congr_of_eventuallyEq hev
  have he := hh.unique hz
  change fderiv ℝ f (radialRay S r p) (S.gradR4 p)=0 at he
  rwa [hqeq,←hn] at he

lemma covHess4_intrinsic {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {f : Vec4→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell)
    (hr : ∀ q∈S.U_shell, f (retractSection S q)=f q)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    covHess (S.sectionChartMetric3 g) (f ∘ sectionChartPoint S) x a b =
      ∑ i : Fin 4, ∑ j : Fin 4, covHess4 (ambientSectionMetric S g) f (sectionChartPoint S x) i j*
        sectionChartTangent S x a i*sectionChartTangent S x b j := by
  let F := collarBeltChart4 S
  let w := embedBelt3_4CLM x
  let h := fun z => f (F z)
  have hw : w∈collarBelt4Box S := embedBelt3_4_mem S hx
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) h (collarBelt4Box S) :=
    hf.comp (collarBeltChart4_smooth S) (collarBeltChart4_maps S)
  have he : (f ∘ sectionChartPoint S)=fun z => h (embedBelt3_4CLM z) := by
    funext z
    change f (sectionChartPoint S z)=f (F (embedBelt3_4CLM z))
    rw [show F (embedBelt3_4CLM z)=sectionChartPoint S z from collarBeltChart4_section S z]
  have h0 : pderiv4 0 h w=0 := by
    have hd := ((hf.contDiffAt (S.isOpen_shell.mem_nhds (sectionChartPoint_mem S hx).1)).differentiableAt (by simp))
    have hF := ((collarBeltChart4_smooth S).contDiffAt
      ((isOpen_collarBelt4Box S).mem_nhds hw)).differentiableAt (by simp)
    have heq : F w=sectionChartPoint S x := collarBeltChart4_section S x
    have hd' : DifferentiableAt ℝ f (F w) := by rw [heq]; exact hd
    have hh := hd'.hasFDerivAt.comp w hF.hasFDerivAt
    change HasFDerivAt h _ w at hh
    unfold pderiv4 Coordinate.partialAlong
    rw [hh.fderiv,ContinuousLinearMap.comp_apply]
    change fderiv ℝ f (F w) (chart4Col S w 0)=0
    rw [heq,chart4Col_zero S hx]
    exact radialConstant_normal_deriv S hf hr (sectionChartPoint_mem S hx).1
  have hfirst (c : Fin 3) :
      pderiv3 c (f ∘ sectionChartPoint S) x=pderiv4 c.succ h w := by
    rw [he,pderiv3_comp_embedBelt4 (isOpen_collarBelt4Box S) hs hw]
  have hsecond :
      pderiv3 a (pderiv3 b (f ∘ sectionChartPoint S)) x=
        pderiv4 a.succ (pderiv4 b.succ h) w := by
    have hev : pderiv3 b (f ∘ sectionChartPoint S)=ᶠ[𝓝 x]
        fun z => pderiv4 b.succ h (embedBelt3_4CLM z) := by
      filter_upwards [isOpen_beltDomain3.mem_nhds hx] with z hz
      rw [he,pderiv3_comp_embedBelt4 (isOpen_collarBelt4Box S) hs (embedBelt3_4_mem S hz)]
    change fderiv ℝ (pderiv3 b (f ∘ sectionChartPoint S)) x (basisVec3 a)=_
    rw [hev.fderiv_eq]
    exact pderiv3_comp_embedBelt4 (isOpen_collarBelt4Box S)
      (pderiv4_smooth (isOpen_collarBelt4Box S) hs b.succ) hw a
  have hcov : covHess (S.sectionChartMetric3 g) (f ∘ sectionChartPoint S) x a b=
      covHess4 (chart4PullbackMetric S g) h w a.succ b.succ := by
    unfold covHess covDerivCovec3 covHess4
    rw [hsecond]
    conv_rhs => rw [Fin.sum_univ_succ,h0,mul_zero,zero_add]
    simp_rw [show ∀ c : Fin 3, Coordinate.christoffel pderiv4 (chart4PullbackMetric S g) w c.succ a.succ b.succ=christoffel3 (S.sectionChartMetric3 g) x c a b from fun c => chart4PullbackChristoffel_tangent D hx a b c,hfirst]
  rw [hcov,covHess4_chart_pullback D hf hx]
  have hj (k : Fin 4) (c : Fin 3) : chart4Jac S w k c.succ=sectionChartTangent S x c k := by
    rw [←chart4Col_coord S hw,chart4Col_tangent S hx]
  change (∑ i : Fin 4, ∑ j : Fin 4, covHess4 (ambientSectionMetric S g) f (sectionChartPoint S x) i j *
    chart4Jac S w i a.succ * chart4Jac S w j b.succ)=_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hj,hj]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
