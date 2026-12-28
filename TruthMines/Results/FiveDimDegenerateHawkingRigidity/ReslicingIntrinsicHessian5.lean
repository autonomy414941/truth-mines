/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingChart4Frame5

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

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
