/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedNativeFlow
import Mathlib.Tactic

/-! Continuity of the actual local product up to the two polar
parameters. Positivity of the meridian metric follows from the
nonzero actual tangent, without dividing by the vanishing axial
radius at either pole. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem closed_unit_interval_eqOn {f g:ℝ→ℝ}
    (hf:ContinuousOn f (Icc 0 1))(hg:ContinuousOn g (Icc 0 1))
    (he:EqOn f g (Ioo 0 1)):EqOn f g (Icc 0 1):=by
  intro s hs
  have hcl:s∈closure (Ioo (0:ℝ) 1):=by rw [closure_Ioo (by norm_num:(0:ℝ)≠1)];exact hs
  let :(𝓝[Ioo (0:ℝ) 1] s).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hcl
  have F:Tendsto f (𝓝[Ioo (0:ℝ) 1] s) (𝓝 (f s)):=(hf s hs).mono Ioo_subset_Icc_self
  have G:Tendsto g (𝓝[Ioo (0:ℝ) 1] s) (𝓝 (g s)):=(hg s hs).mono Ioo_subset_Icc_self
  have E:f=ᶠ[𝓝[Ioo (0:ℝ) 1] s] g:=
    (show ∀ᶠ t in 𝓝[Ioo (0:ℝ) 1] s,t∈Ioo (0:ℝ) 1 from self_mem_nhdsWithin).mono (fun _ ht=>he ht)
  exact tendsto_nhds_unique (F.congr' E) G

variable {η Λ J a0 A:ℝ}{G:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A}

/-- All local invariants are literal at the two polar parameters,
in addition to the positive principal points. -/
theorem ActualTranslatedCylinderLocalMinimumFlow.closed_product_coefficients
    (L:ActualTranslatedCylinderLocalMinimumFlow G)(hη:0<η)(ha0:0≤a0)
    {t:ℝ}(ht:t∈Ioo (-L.δ) L.δ){s:ℝ}(hs:s∈Icc 0 1):
    let φ:=L.φ
    let U:=G.v 0
    let V:=translatedCylinderAxial G.v
    let Y:=translatedCylinderTwist J G.v
    let σ:=G.v 2
    let H:=infiniteTubeMetric (σ∘microscopicEuclidean) φ
    0<H (s,t) 0 0∧H (s,t) 0 0=H (s,0) 0 0∧
    V (microscopicEuclidean (φ (s,t)))=V (microscopicEuclidean (φ (s,0)))∧
    Y (microscopicEuclidean (φ (s,t)))=Y (microscopicEuclidean (φ (s,0)))∧
    U (microscopicEuclidean (φ (s,t)))=
      U (microscopicEuclidean (φ (s,0)))*infiniteTubeTimeFactor U φ t∧
    infiniteLapseFlowDensity σ U V Y φ (s,t)=infiniteLapseFlowDensity σ U V Y φ (s,0):=by
  intro φ U V Y σ H
  let O:=nativeCornerStrip (-η) (Real.pi+η)
  let C:=Icc (0:ℝ) 1×ˢIoo (-L.δ) L.δ
  let T:=L.tube_data hη ha0
  let d:=fun z:OrbitPlane=>planeD 0 φ z
  let ell:=infiniteLapseFlowDensity σ U V Y φ
  have p(z:OrbitPlane)(hz:z∈C):microscopicEuclidean (φ z)∈O:=(L.signed_image hz).2
  have pullc {f:E₂→ℝ}(fs:ContDiffOn ℝ ∞ f O){q:ℝ}(hq:q∈Ioo (-L.δ) L.δ):
      ContinuousOn (fun r:ℝ=>f (microscopicEuclidean (φ (r,q)))) (Icc 0 1):=by
    intro r hr
    have B:ContinuousAt (fun z:OrbitPlane=>microscopicEuclidean (φ z)) (r,q):=
      ContinuousAt.comp (f:=φ) (x:=(r,q)) microscopicEuclidean_smooth.continuous.continuousAt
        (L.family.regular (r,q) ⟨hr,hq⟩).continuousAt
    have A:ContinuousAt (fun z:OrbitPlane=>f (microscopicEuclidean (φ z))) (r,q):=
      ContinuousAt.comp (f:=fun z:OrbitPlane=>microscopicEuclidean (φ z)) (x:=(r,q))
        (fs.contDiffAt (T.open_set.mem_nhds (p (r,q) ⟨hr,hq⟩))).continuousAt B
    have sec:ContinuousAt (fun x:ℝ=>(x,q)) r:=(continuous_id.prodMk continuous_const).continuousAt
    exact (ContinuousAt.comp (f:=fun x:ℝ=>(x,q)) (x:=r) A sec).continuousWithinAt
  have dc{q:ℝ}(hq:q∈Ioo (-L.δ) L.δ):ContinuousOn (fun r:ℝ=>d (r,q)) (Icc 0 1):=by
    intro r hr
    have Hc:ContinuousAt d (r,q):=(planeD_regular ((L.family.regular (r,q) ⟨hr,hq⟩).of_le (by norm_num)) 0).continuousAt
    have sec:ContinuousAt (fun x:ℝ=>(x,q)) r:=(continuous_id.prodMk continuous_const).continuousAt
    exact (ContinuousAt.comp (f:=fun x:ℝ=>(x,q)) (x:=r) Hc sec).continuousWithinAt
  have hzero:(0:ℝ)∈Ioo (-L.δ) L.δ:=⟨neg_lt_zero.mpr L.family.time_pos,L.family.time_pos⟩
  have metc{q:ℝ}(hq:q∈Ioo (-L.δ) L.δ):ContinuousOn (fun r:ℝ=>H (r,q) 0 0) (Icc 0 1):=by
    have E:(fun r:ℝ=>H (r,q) 0 0)=fun r:ℝ=>Real.exp (2*σ (microscopicEuclidean (φ (r,q))))*
        ((d (r,q)).1^2+(d (r,q)).2^2):=by
      funext r
      simp [H,infiniteTubeMetric,conformalAreaPair,flatAreaPair_apply,d,pow_two]
    rw [E]
    have Sg:ContinuousOn (fun r:ℝ=>2*σ (microscopicEuclidean (φ (r,q)))) (Icc 0 1):=
      continuousOn_const.mul (pullc T.sigma_smooth hq)
    exact (Real.continuous_exp.comp_continuousOn Sg).mul (((dc hq).fst.pow 2).add ((dc hq).snd.pow 2))
  have lc{q:ℝ}(hq:q∈Ioo (-L.δ) L.δ):ContinuousOn (fun r:ℝ=>ell (r,q)) (Icc 0 1):=by
    have E:(fun r:ℝ=>ell (r,q))=fun r:ℝ=>|V (microscopicEuclidean (φ (r,q)))*Real.exp (σ (microscopicEuclidean (φ (r,q))))| *
        Real.sqrt ((d (r,q)).1^2+(d (r,q)).2^2):=by
      funext r
      simp [ell,infiniteLapseFlowDensity,areaSpeed,completionDensity,infiniteLapseComparisonFields,d]
    rw [E]
    exact (((pullc T.axial_smooth hq).mul (Real.continuous_exp.comp_continuousOn (pullc T.sigma_smooth hq))).abs).mul
      (Real.continuous_sqrt.comp_continuousOn (((dc hq).fst.pow 2).add ((dc hq).snd.pow 2)))
  have inside(r:ℝ)(hr:r∈Ioo 0 1):
      H (r,t) 0 0=H (r,0) 0 0∧
      V (microscopicEuclidean (φ (r,t)))=V (microscopicEuclidean (φ (r,0)))∧
      Y (microscopicEuclidean (φ (r,t)))=Y (microscopicEuclidean (φ (r,0)))∧
      U (microscopicEuclidean (φ (r,t)))=U (microscopicEuclidean (φ (r,0)))*infiniteTubeTimeFactor U φ t∧
      ell (r,t)=ell (r,0):=by
    obtain ⟨_,_,_,hU,hG,_,_,_,hV,hY⟩:=L.product_coefficients hη ha0
      (show (r,t)∈infiniteTubeOpen L.δ from ⟨hr,ht⟩)
    exact ⟨hG,hV,hY,hU,(L.rigidity (r,t) ⟨hr,ht⟩).1⟩
  have pos:0<H (s,t) 0 0:=
    conformalAreaPair_positive (μ:=1) (by norm_num) (σ∘microscopicEuclidean) (φ (s,t)) (planeD 0 φ (s,t))
      (L.family.tangent_nonzero (s,t) ⟨hs,ht⟩)
  exact ⟨pos,
    closed_unit_interval_eqOn (metc ht) (metc hzero) (fun r hr=>(inside r hr).1) hs,
    closed_unit_interval_eqOn (pullc T.axial_smooth ht) (pullc T.axial_smooth hzero) (fun r hr=>(inside r hr).2.1) hs,
    closed_unit_interval_eqOn (pullc T.twist_smooth ht) (pullc T.twist_smooth hzero) (fun r hr=>(inside r hr).2.2.1) hs,
    closed_unit_interval_eqOn (pullc T.lapse_smooth ht) ((pullc T.lapse_smooth hzero).mul continuousOn_const)
      (fun r hr=>(inside r hr).2.2.2.1) hs,
    closed_unit_interval_eqOn (lc ht) (lc hzero) (fun r hr=>(inside r hr).2.2.2.2) hs⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
