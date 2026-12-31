/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonCollar
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseNormalFlowMinimum
import Mathlib.Tactic

/-! # A compact ordinary interior strip of the marginal collar

At any positive regular time the genuine logarithmic normal
family can be recentered, and its meridional label rescaled to
the unit interval. The actual smoothness and true normal equations
then hold on the compact meridian including both reflected axes. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

private theorem smooth_planeD {φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (h:ContDiffAt ℝ ∞ φ z)(i:OrbitSlot):ContDiffAt ℝ ∞ (planeD i φ) z:=
  ((h.fst.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).prodMk
    ((h.snd.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)

private theorem contDiffAt_planeD_comp {φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}
    (h:ContDiffAt ℝ ∞ φ z)(i:OrbitSlot):ContinuousAt (planeD i φ) z:=
  (smooth_planeD h i).continuousAt

private theorem recentered_planeD1 {φ:OrbitPlane→OrbitPlane}{z:OrbitPlane}{a b:ℝ}
    (h:ContDiffAt ℝ ∞ φ (a*z.1,b+z.2)):
    planeD 1 (fun w=>φ (a*w.1,b+w.2)) z=planeD 1 φ (a*z.1,b+z.2):=by
  have R:ContDiffAt ℝ ∞ (fun w:OrbitPlane=>(a*w.1,b+w.2)) z:=
    (contDiffAt_const.mul contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd)
  have P:ContDiffAt ℝ ∞ (fun w=>φ (a*w.1,b+w.2)) z:=h.comp z R
  have D:=planeD_time_section (h.differentiableAt (by simp))
  have E:=D.scomp z.2 ((hasDerivAt_id z.2).const_add b)
  change HasDerivAt (fun t=>φ (a*z.1,b+t)) (1•planeD 1 φ (a*z.1,b+z.2)) z.2 at E
  rw [one_smul] at E
  exact (planeD_time_section (P.differentiableAt (by simp))).unique E

private theorem closed_strip_eq {A:Type*}[TopologicalSpace A][T2Space A]
    {f g:OrbitPlane→A}{r:ℝ}
    (fc:∀z∈Icc 0 1×ˢIoo (-r) r,ContinuousAt f z)
    (gc:∀z∈Icc 0 1×ˢIoo (-r) r,ContinuousAt g z)
    (eq:∀z∈Ioo 0 1×ˢIoo (-r) r,f z=g z):
    ∀z∈Icc 0 1×ˢIoo (-r) r,f z=g z:=by
  intro z hz
  have F:ContinuousOn (fun s=>f (s,z.2)) (Icc 0 1):=by
    intro s hs
    have h:ContinuousAt (fun s:ℝ=>(s,z.2)) s:=
      (continuous_id.prodMk continuous_const).continuousAt
    have hf:Tendsto f (𝓝 (s,z.2)) (𝓝 (f (s,z.2))):=fc (s,z.2) ⟨hs,hz.2⟩
    have H:ContinuousAt (f ∘ (fun s:ℝ=>(s,z.2))) s:=hf.comp h
    exact H.continuousWithinAt
  have G:ContinuousOn (fun s=>g (s,z.2)) (Icc 0 1):=by
    intro s hs
    have h:ContinuousAt (fun s:ℝ=>(s,z.2)) s:=
      (continuous_id.prodMk continuous_const).continuousAt
    have hf:Tendsto g (𝓝 (s,z.2)) (𝓝 (g (s,z.2))):=gc (s,z.2) ⟨hs,hz.2⟩
    have H:ContinuousAt (g ∘ (fun s:ℝ=>(s,z.2))) s:=hf.comp h
    exact H.continuousWithinAt
  have E:EqOn (fun s=>f (s,z.2)) (fun s=>g (s,z.2)) (Ioo 0 1):=
    fun s hs=>eq (s,z.2) ⟨hs,hz.2⟩
  exact E.of_subset_closure F G Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one]) hz.1

namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

def leafHalfWidth (t₀:ℝ):ℝ:=(Real.log F.δ/marginalKappa S x-Real.log t₀/marginalKappa S x)/2

def leafLogParameter (_F:MarginalHorizonGraph S x d)(t₀:ℝ)(z:OrbitPlane):OrbitPlane:=
  (Real.pi*z.1,Real.log t₀/marginalKappa S x+z.2)

def leafRegularParameter (t₀:ℝ)(z:OrbitPlane):OrbitPlane:=F.logTimePoint (F.leafLogParameter t₀ z)

def interiorLeafFlow (t₀:ℝ)(z:OrbitPlane):OrbitPlane:=F.normalFlow (F.leafLogParameter t₀ z)

def interiorLeaf (t₀ s:ℝ):OrbitPlane:=F.interiorLeafFlow t₀ (s,0)

theorem leafHalfWidth_pos {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ):0<F.leafHalfWidth t₀:=by
  unfold leafHalfWidth
  have h:Real.log t₀/marginalKappa S x<Real.log F.δ/marginalKappa S x:=
    (div_lt_div_iff_of_pos_right (marginalKappa_pos S x)).2 (Real.log_lt_log ht.1 ht.2)
  linarith

theorem leafParameter_mem {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀)):
    (F.leafRegularParameter t₀ z).1∈Icc 0 Real.pi ∧
      (F.leafRegularParameter t₀ z).2∈Ioo 0 F.δ:=by
  have h:=hz.2.2
  unfold leafHalfWidth at h
  have h':(F.leafLogParameter t₀ z).2<Real.log F.δ/marginalKappa S x:=by
    change Real.log t₀/marginalKappa S x+z.2<_
    have hp:=F.leafHalfWidth_pos ht
    unfold leafHalfWidth at hp
    linarith
  refine ⟨⟨mul_nonneg Real.pi_pos.le hz.1.1,by change Real.pi*z.1≤Real.pi;simpa using mul_le_mul_of_nonneg_left hz.1.2 Real.pi_pos.le⟩,
    Real.exp_pos _,?_⟩
  change Real.exp (marginalKappa S x*(F.leafLogParameter t₀ z).2)<F.δ
  rw [←Real.log_lt_log_iff (Real.exp_pos _) F.δ_pos,Real.log_exp]
  simpa [mul_comm] using (lt_div_iff₀ (marginalKappa_pos S x)).mp h'

theorem leafParameter_source {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀)):
    F.leafRegularParameter t₀ z∈graphProjectionDomain F.δ:=by
  obtain ⟨h1,h2⟩:=F.leafParameter_mem ht hz
  exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,(neg_lt_zero.mpr F.δ_pos).trans h2.1,h2.2⟩

theorem leafLogParameter_inner {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀)):
    F.leafLogParameter t₀ z∈F.logTimeDomain:=by
  have hp:=hz.2.2
  unfold leafHalfWidth at hp
  refine ⟨⟨mul_pos Real.pi_pos hz.1.1,by change Real.pi*z.1<Real.pi;simpa using mul_lt_mul_of_pos_left hz.1.2 Real.pi_pos⟩,?_⟩
  change Real.log t₀/marginalKappa S x+z.2<_
  have h:=F.leafHalfWidth_pos ht
  unfold leafHalfWidth at h
  linarith

theorem leafRegularParameter_smooth (t₀:ℝ):
    ContDiff ℝ ∞ (F.leafRegularParameter t₀):=by
  unfold leafRegularParameter logTimePoint leafLogParameter
  exact (contDiff_const.mul contDiff_fst).prodMk
    ((contDiff_const.mul (contDiff_const.add contDiff_snd)).exp)

theorem interiorLeafFlow_regular {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀)):
    ContDiffAt ℝ ∞ (F.interiorLeafFlow t₀) z:=
  (F.physical_regular (F.source_sub (F.leafParameter_source ht hz))).comp z
    ((F.leafRegularParameter_smooth t₀).contDiffAt)

theorem leafFlow_closed {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀))(hx:x=0∨x=Real.pi):
    F.interiorLeafFlow t₀ z∈closedOrbitRect2:=
  F.physical_closed (F.leafParameter_mem ht hz).1 (F.leafParameter_mem ht hz).2 hx

theorem leafFlow_inward {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀))(hx:x=0∨x=Real.pi):
    (F.interiorLeafFlow t₀ z).1∈Ioo 0 Real.pi:=
  F.physical_inward (F.leafParameter_mem ht hz).1 (F.leafParameter_mem ht hz).2 hx

theorem leafFlow_tangent {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀)):
    planeD 0 (F.interiorLeafFlow t₀) z=Real.pi•planeD 0 F.physical (F.leafRegularParameter t₀ z):=by
  have D:=planeD_space_section ((F.physical_regular (F.source_sub (F.leafParameter_source ht hz))).differentiableAt (by simp))
  have h1:HasDerivAt (fun s:ℝ=>Real.pi*s) Real.pi z.1:=by
    simpa only [id_eq,mul_one] using (hasDerivAt_id z.1).const_mul Real.pi
  have E:=D.scomp z.1 h1
  exact (planeD_space_section ((F.interiorLeafFlow_regular ht hz).differentiableAt (by simp))).unique E

theorem leafFlow_tangent_nonzero {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀)):
    planeD 0 (F.interiorLeafFlow t₀) z≠0:=by
  rw [F.leafFlow_tangent ht hz,F.physical_s_direction (F.leafParameter_source ht hz)]
  intro e
  have H:=congrArg Prod.snd e
  have j:0<orbitD 0 (graphCharY F.X) (F.leafRegularParameter t₀ z):=
    (F.project_pos _ (F.source_proj_closed (F.leafParameter_source ht hz))).1
  exact (mul_pos Real.pi_pos j).ne' (by simpa [physicalSpan] using H)

theorem leafFlow_time {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀)):
    planeD 1 (F.interiorLeafFlow t₀) z=planeD 1 F.normalFlow (F.leafLogParameter t₀ z):=
  recentered_planeD1 (F.normalFlow_regular (F.leafLogParameter_inner ht hz))

theorem leafFlow_affine {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀))(hx:x=0∨x=Real.pi):
    planeD 1 (planeD 1 (F.interiorLeafFlow t₀)) z=
      conformalAcceleration S.μ (fun p=>S.a p-Real.log (S.U p))
        (F.interiorLeafFlow t₀ z) (planeD 1 (F.interiorLeafFlow t₀) z):=by
  let g:=F.interiorLeafFlow t₀
  let G:=F.normalFlow
  let Q:=F.leafLogParameter t₀
  have e:planeD 1 g=ᶠ[𝓝 z] fun w=>planeD 1 G (Q w):=
    (show ∀ᶠ w in 𝓝 z,w∈Ioo 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀) from
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz).mono (fun w hw=>F.leafFlow_time ht hw)
  have R:=F.normalFlow_regular (F.leafLogParameter_inner ht hz)
  have P:=F.interiorLeafFlow_regular ht
    (show z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀) from ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
  have qR:ContDiffAt ℝ ∞ Q z:=
    (contDiffAt_const.mul contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd)
  have E:planeD 1 (planeD 1 g) z=planeD 1 (fun w=>planeD 1 G (Q w)) z:=by
    have h:ContDiffAt ℝ ∞ (fun w=>planeD 1 G (Q w)) z:=(smooth_planeD R 1).comp z qR
    rw [planeD_eq_fderiv 1 ((smooth_planeD P 1).differentiableAt (by simp)),
      planeD_eq_fderiv 1 (h.differentiableAt (by simp)),e.fderiv_eq]
  rw [show planeD 1 (planeD 1 (F.interiorLeafFlow t₀)) z=planeD 1 (planeD 1 G) (Q z) from
    E.trans (recentered_planeD1 (smooth_planeD R 1)),
    F.normalFlow_affine (F.leafLogParameter_inner ht hz) hx,F.leafFlow_time ht hz]
  rfl

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
