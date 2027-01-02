/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticCoupledSourceJets
public import TruthMines.Core.Analysis.HolderSpaces.AffinePullback
import Mathlib.Tactic

/-! Quantitative smooth target composition on a fixed compact range.
The target extension is chosen once, before all bounded Hölder
input fields, and the input jet and Lipschitz bounds come from the
actual common bounded Hölder norm. This supplies the reciprocal
and positive potential compositions without uncontrolled choices
of a compact cutoff depending on the field. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable {n m:ℕ} {α:ℝ≥0}

/-- A genuine fixed compact target extension and a common actual
input norm yield a common bounded Hölder output norm. The equality
is asserted only on the real set where the input values lie in
the given target compact set. -/
theorem exists_boundedHolder_smooth_postcomp_on_fixed_range_uniform
    (hm:0<m)(hα:α≤1)
    {A:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][FiniteDimensional ℝ A]
    {K V:Set A}(hK:IsCompact K)(hV:IsOpen V)(hKV:K⊆V)
    (F:A→ℝ)(hF:ContDiffOn ℝ ∞ F V){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(J:BoundedHolder (Euclidean n) A m α),‖J‖≤N→
      ∀S:Set (Euclidean n),MapsTo (J:Euclidean n→A) S K→
        ∃G:BoundedHolder (Euclidean n) ℝ m α,
          EqOn (G:Euclidean n→ℝ) (F∘J) S∧‖G‖≤C:=by
  obtain ⟨Fext,hFt,hFc,hFe⟩:=exists_compact_smooth_extension hK hV hKV
    (fun p hp=>hF.contDiffAt (hV.mem_nhds hp))
  let FB:BoundedHolder A ℝ m α:=BoundedHolder.ofFun Fext
    (hasBoundedHolder_of_compactSupport hα hFt hFc)
  have hFB:(FB:A→ℝ)=Fext:=BoundedHolder.coe_ofFun _ _
  let D:=max 1 (2*N)
  have hD:1≤D:=le_max_left _ _
  let L:ℝ≥0:=N.toNNReal
  have hL:(L:ℝ)=N:=Real.coe_toNNReal _ hN
  obtain ⟨C,hC,hcomp⟩:=HolderJetBoundsOn.exists_comp_bound
    (E:=Euclidean n) (F:=A) (G:=ℝ) m α D L hD
  refine ⟨C*(2*‖FB‖),by positivity,?_⟩
  intro J hJ S hMap
  have hJN:2*‖J‖≤D:=(mul_le_mul_of_nonneg_left hJ (by norm_num)).trans (le_max_right _ _)
  have hJ':HolderJetBoundsOn m α D (J:Euclidean n→A) univ:=by
    have H:=HolderJetBoundsOn.ofBoundedHolder J hα
    refine ⟨H.smooth,fun j hj x hx=>(H.norm_le j hj x hx).trans hJN,?_⟩
    intro j hj x hx y hy
    exact (H.norm_sub_le j hj x hx y hy).trans
      (mul_le_mul_of_nonneg_right hJN (Real.rpow_nonneg dist_nonneg _))
  have hLip:LipschitzWith L (J:Euclidean n→A):=by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (J.contDiff.differentiable (by exact_mod_cast hm.ne'))
    intro x
    rw [←NNReal.coe_le_coe,coe_nnnorm,←norm_iteratedFDeriv_one,hL]
    exact (((J.norm_le_iff ‖J‖₊).1 le_rfl).1 1 (by omega) x).trans hJ
  have hFBJ:HolderJetBoundsOn m α (2*‖FB‖) Fext univ:=by
    rw [←hFB]
    exact HolderJetBoundsOn.ofBoundedHolder FB hα
  have H:=hcomp hJ' hLip.lipschitzOnWith (mapsTo_univ _ _) (by positivity) hFBJ
  let G:=ofJetBounds H (by positivity)
  refine ⟨G,?_,norm_ofJetBounds_le H (by positivity)⟩
  intro x hx
  change G x=F (J x)
  rw [show G x=Fext (J x) from congrFun (coe_ofJetBounds _ _) x]
  exact (hFe (J x) (hMap hx)).eq_of_nhds

/-- A positive reciprocal on a fixed, explicitly positive range.
No positivity of the target field away from the admitted source
set is assumed. -/
theorem positive_boundedHolder_reciprocal_fixed_range_uniform (hm:0<m)(hα:α≤1)
    {a b N:ℝ}(ha:0<a)(hN:0≤N):
    ∃C≥0,∀g:BoundedHolder (Euclidean n) ℝ m α,‖g‖≤N→
      ∀S:Set (Euclidean n),(∀z∈S,g z∈Icc a b)→
        ∃G:BoundedHolder (Euclidean n) ℝ m α,
          EqOn (G:Euclidean n→ℝ) (fun z=>(g z)⁻¹) S∧‖G‖≤C:=by
  have hV:ContDiffOn ℝ ∞ (fun x:ℝ=>x⁻¹) (Ioi 0):=by
    have H:ContDiffOn ℝ ∞ (fun x:ℝ=>1/x) (Ioi 0):=
      contDiffOn_const.div contDiffOn_id (fun x hx=>(show 0<x from hx).ne')
    simpa only [one_div] using H
  exact exists_boundedHolder_smooth_postcomp_on_fixed_range_uniform hm hα
    (K:=Icc a b) (V:=Ioi 0) isCompact_Icc isOpen_Ioi
    (fun x hx=>ha.trans_le hx.1) _ hV hN

/-- The exponential potential on a fixed admitted two-sided
conformal range. The constant is independent of the conformal
field and of the source set. -/
theorem boundedHolder_exponential_fixed_range_uniform (hm:0<m)(hα:α≤1)
    (factor:ℝ){a b N:ℝ}(hN:0≤N):
    ∃C≥0,∀u:BoundedHolder (Euclidean n) ℝ m α,‖u‖≤N→
      ∀S:Set (Euclidean n),(∀z∈S,u z∈Icc a b)→
        ∃F:BoundedHolder (Euclidean n) ℝ m α,
          EqOn (F:Euclidean n→ℝ) (fun z=>factor*Real.exp (2*u z)) S∧‖F‖≤C:=by
  let F:ℝ→ℝ:=fun x=>factor*Real.exp (2*x)
  have hF:ContDiff ℝ ∞ F:=contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  exact exists_boundedHolder_smooth_postcomp_on_fixed_range_uniform hm hα
    (K:=Icc a b) isCompact_Icc isOpen_univ (subset_univ _) F hF.contDiffOn hN

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
