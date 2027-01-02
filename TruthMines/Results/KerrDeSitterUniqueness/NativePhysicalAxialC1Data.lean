/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualPhysicalDensityC1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedDensityC1Holder
import Mathlib.Tactic

/-! Actual local log derivative data, isometric restriction of
classical C1 Holder estimates, and the complementary logarithm.
All normalization constants disappear only from derivatives, never
from a pointwise value of the original lapse. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem physicalDensity_log_derivative_data {q:E₂→ℝ}{c:E₂}{r K:ℝ}{C L α:ℝ≥0}
    (qs:ContDiff ℝ ∞ q)(hc:0<q c)(hK:0<K)
    (H:NormalizedDensityC1DataAt (densityNormalizedAt q c) c r K C L α):
    (∀z∈closedBall c r,0<q z∧‖fderiv ℝ (fun x=>Real.log (q x)) z‖≤L)∧
    HolderOnWith L α (fderiv ℝ (fun x=>Real.log (q x))) (closedBall c r):=by
  have hp(z:E₂)(hz:z∈closedBall c r):0<q z:=
    (div_pos_iff_of_pos_right hc).mp ((inv_pos.mpr hK).trans_le (H.positive_range z hz).1)
  have he(z:E₂)(hz:z∈closedBall c r):
      fderiv ℝ (fun x=>Real.log (densityNormalizedAt q c x)) z=
        fderiv ℝ (fun x=>Real.log (q x)) z:=
    densityNormalizedAt_log_derivative (qs.differentiable (by simp) z) hc (hp z hz)
  refine ⟨fun z hz=>⟨hp z hz,?_⟩,?_⟩
  · rw [←he z hz]
    exact (H.log_value_gradient z hz).2
  · intro x hx y hy
    rw [←he x hx,←he y hy]
    exact H.log_derivative_holder x hx y hy

theorem physicalC1_section {n:ℕ}(s:E₂→L[ℝ]Euclidean n)(hiso:∀z,‖s z‖=‖z‖)
    {u:Euclidean n→ℝ}{r:ℝ}{C α:ℝ≥0}(hu:ContDiff ℝ ∞ u)
    (hb:∀z∈closedBall 0 r,|u z|≤C∧‖fderiv ℝ u z‖≤C)
    (hh:HolderOnWith C α (fderiv ℝ u) (closedBall 0 r)):
    (∀z∈closedBall 0 r,|(u∘s) z|≤C∧‖fderiv ℝ (u∘s) z‖≤C)∧
    HolderOnWith C α (fderiv ℝ (u∘s)) (closedBall 0 r):=by
  have hs:‖s‖≤1:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x=>by rw [hiso,one_mul])
  have hsec(z:E₂)(hz:z∈closedBall 0 r):s z∈closedBall 0 r:=by
    rw [mem_closedBall,dist_zero_right,hiso]
    simpa only [mem_closedBall,dist_zero_right] using hz
  refine ⟨?_,?_⟩
  · intro z hz
    refine ⟨(hb _ (hsec z hz)).1,?_⟩
    rw [((hu.differentiable (by simp) (s z)).hasFDerivAt.comp z s.hasFDerivAt).fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hs)).trans (hb _ (hsec z hz)).2
  · have H:=section_derivative_holder s hs hiso (u:=u) (c:=(0:E₂))
      (fun z _=>hu.differentiable (by simp) z) (by simpa using hh)
    simpa using H

/-- Signed meridian data for the actual axial and complementary
lapse fields. Value of ell is intentionally not bounded, since
positive time normalization changes that value by a constant. -/
structure PhysicalAxialC1Data (q v:E₂→ℝ)(r:ℝ)(K:ℝ≥0):Prop where
  q_pos:∀z∈closedBall 0 r,0<q z
  v_value_gradient:∀z∈closedBall 0 r,|v z|≤K∧‖fderiv ℝ v z‖≤K
  v_derivative_holder:HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ v) (closedBall 0 r)
  log_gradient:∀z∈closedBall 0 r,‖fderiv ℝ (fun x=>Real.log (q x)) z‖≤K
  log_derivative_holder:HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ (fun x=>Real.log (q x))) (closedBall 0 r)
  ell_gradient:∀z∈closedBall 0 r,‖fderiv ℝ (fun x=>Real.log (q x)-v x) z‖≤K
  ell_derivative_holder:HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ (fun x=>Real.log (q x)-v x)) (closedBall 0 r)

private theorem holder_raise_constant {α C D:ℝ≥0}{s:Set E₂}{f:E₂→(E₂→L[ℝ]ℝ)}
    (hCD:C≤D)(h:HolderOnWith C α f s):HolderOnWith D α f s:=by
  intro x hx y hy
  exact (h x hx y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hCD) zero_le)

theorem physicalAxialC1Data_of_bounds {q v:E₂→ℝ}{r:ℝ}{C L:ℝ≥0}
    (hr:r≤1/2)(qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)
    (hq:∀z∈closedBall 0 r,0<q z∧‖fderiv ℝ (fun x=>Real.log (q x)) z‖≤L)
    (hQ:HolderOnWith L (15/16:ℝ≥0) (fderiv ℝ (fun x=>Real.log (q x))) (closedBall 0 r))
    (hv:∀z∈closedBall 0 r,|v z|≤C∧‖fderiv ℝ v z‖≤C)
    (hV:HolderOnWith C (4/5:ℝ≥0) (fderiv ℝ v) (closedBall 0 r)):
    PhysicalAxialC1Data q v r (C+L):=by
  let qlog:=fun x=>Real.log (q x)
  let ell:=fun x=>qlog x-v x
  have hC:C≤C+L:=le_add_of_nonneg_right zero_le
  have hL:L≤C+L:=le_add_of_nonneg_left zero_le
  have hQ':HolderOnWith L (4/5:ℝ≥0) (fderiv ℝ qlog) (closedBall 0 r):=by
    apply holder_of_dist
    intro x hx y hy
    by_cases he:x=y
    · subst y;simp
    · have hd:dist x y≤1:=smallBall_diam_one hr hx hy
      have H:=hQ.dist_le hx hy
      have hα:((4/5:ℝ≥0):ℝ)=4/5:=by norm_num
      have hα':((15/16:ℝ≥0):ℝ)=15/16:=by norm_num
      rw [hα'] at H
      rw [hα]
      exact H.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hd (by norm_num)) L.coe_nonneg)
  have hD(z:E₂)(hz:z∈closedBall 0 r):
      fderiv ℝ ell z=fderiv ℝ qlog z-fderiv ℝ v z:=by
    have hqlog : DifferentiableAt ℝ qlog z :=
      ((qs.differentiable (by simp) z).hasFDerivAt.log (hq z hz).1.ne').differentiableAt
    exact (hqlog.hasFDerivAt.sub (vs.differentiable (by simp) z).hasFDerivAt).fderiv
  refine ⟨fun z hz=>(hq z hz).1,
    fun z hz=>⟨(hv z hz).1.trans (by exact_mod_cast hC),(hv z hz).2.trans (by exact_mod_cast hC)⟩,
    holder_raise_constant hC hV,fun z hz=>(hq z hz).2.trans (by exact_mod_cast hL),
    holder_raise_constant hL hQ',?_,?_⟩
  · intro z hz
    change ‖fderiv ℝ ell z‖≤_
    rw [hD z hz,NNReal.coe_add]
    exact (norm_sub_le _ _).trans (by linarith [(hq z hz).2,(hv z hz).2])
  · apply holder_of_dist
    intro x hx y hy
    change dist (fderiv ℝ ell x) (fderiv ℝ ell y)≤_
    rw [dist_eq_norm,hD x hx,hD y hy,
      show fderiv ℝ qlog x-fderiv ℝ v x-(fderiv ℝ qlog y-fderiv ℝ v y)=
        (fderiv ℝ qlog x-fderiv ℝ qlog y)-(fderiv ℝ v x-fderiv ℝ v y) from by abel]
    have Q:=hQ'.dist_le hx hy
    have V:=hV.dist_le hx hy
    rw [dist_eq_norm] at Q V
    calc
      _≤‖fderiv ℝ qlog x-fderiv ℝ qlog y‖+‖fderiv ℝ v x-fderiv ℝ v y‖:=norm_sub_le _ _
      _≤(L:ℝ)*dist x y^((4/5:ℝ≥0):ℝ)+(C:ℝ)*dist x y^((4/5:ℝ≥0):ℝ):=add_le_add Q V
      _=_:=by rw [NNReal.coe_add];ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
