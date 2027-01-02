/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0EdgeSliceModulus
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistUniformDecay
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularCenteredMoments
import Mathlib.Tactic

/-! # Actual L1 boundary trace of the positive static limit

The retained regular fields, in the first-density gauge, converge
on every interior slice. The twist correction disappears by the
actual uniform decay theorem. Uniform convergence of the signed
density derivative gives the true logarithmic endpoint trace.
The original trace-to-slice modulus survives by Fatou's lemma,
without making any assertion of pointwise boundary regularity.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeCornerD0Normalized_edgePotential_interior_eq
    (S:Space)(T:GlobalTwist S)(left north upper:Bool)(r0 B t:ℝ)
    (hD:0<nativeCornerDensityMoment S T left north r0 t){z:E₂}
    (hz:logCornerMap S.μ left north r0 (cornerShiftEquiv t z)∈Exterior):
    nativeCornerD0NormalizedEdgePotential S T left north upper r0 B t z=
      nativeCornerD0NormalizedSigma S T left north r0 t z+
      (if upper then nativeCornerD0NormalizedP S T left north r0 t z
        else Real.log (nativeCornerD0NormalizedDensity S T left north r0 t z)-
          nativeCornerD0NormalizedP S T left north r0 t z-
          logCornerAxisCorrection S T left north r0 B (cornerShiftEquiv t z)):=by
  cases upper
  · rw [nativeCornerD0Normalized_log_eq S T left north r0 t hD hz]
    simp [nativeCornerD0NormalizedEdgePotential,cornerRetainedOrbitW,nativeCornerD0NormalizedSigma,
      nativeCornerD0NormalizedA,nativeCornerD0NormalizedP,nativeCornerShiftedRawP,
      cornerNormalizedPull,logCornerW_eq,logCornerAxisCorrection]
    ring
  · simp [nativeCornerD0NormalizedEdgePotential,cornerRetainedOrbitW,nativeCornerD0NormalizedSigma,
      nativeCornerD0NormalizedP,nativeCornerShiftedRawP,cornerNormalizedPull,logCornerw_eq]
    ring

/-- The actual interior slice of the regular plus conformal limiting
field, with the regular field selected by the inward edge. -/
def cornerStaticEdgeSlice (v p σ:E₂→ℝ)(upper:Bool)(s y:ℝ):ℝ :=
  let z:=cornerEdgeSlicePoint upper s y
  σ z+(if upper then p z else Real.log (v z)-p z)

private theorem cornerEdgeSlicePoint_interior (upper:Bool)(s:ℝ){y:ℝ}
    (hy:y∈Ioc 0 (Real.pi/8)):
    cornerEdgeSlicePoint upper s y∈nativeCornerStrip 0 (Real.pi/2):=by
  change 0<cornerNormalOffset upper+cornerNormalSign upper*y∧
    cornerNormalOffset upper+cornerNormalSign upper*y<Real.pi/2
  cases upper <;> simp [cornerNormalOffset,cornerNormalSign] <;>
    constructor <;> linarith [hy.1,hy.2,Real.pi_pos]

set_option maxHeartbeats 600000 in
/-- The genuine L1 trace modulus for the positive static limiting
regular plus conformal field (on either actual edge). -/
theorem nativeCornerD0Normalized_static_edge_slice_L1
    {Λ r0 δ B d Mmax Dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hDstar:0<Dstar)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (v p σ:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hp:ContinuousOn p (nativeCornerStrip 0 (Real.pi/2)))(hσ:ContinuousOn σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hlimq:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
      TendstoUniformlyOn q v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K)
    (hlimp:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K)
    {m:ℝ}(hm:0<m)(hInward:∀s:ℝ,∀upper:Bool,m≤cornerInwardDerivative v upper s)
    {a b:ℝ}(hab:a<b)(upper:Bool):
    ∃N≥0,∀y∈Ioc 0 (Real.pi/8),
      IntegrableOn (fun s=>|cornerStaticEdgeSlice v p σ upper s y-
        Real.log (cornerInwardDerivative v upper s)|) (Icc a b)∧
      (∫s in Icc a b,|cornerStaticEdgeSlice v p σ upper s y-
        Real.log (cornerInwardDerivative v upper s)|)≤((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ):=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
  let W:=fun n=>nativeCornerD0EdgeSlice (S n) (T n) left north upper r0 B (t n)
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  let P:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
  let C:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
  let G:=fun s=>Real.log (cornerInwardDerivative v upper s)
  have hUV:U⊆V:=by intro z hz;change -(Real.pi/2)<z 1∧z 1<Real.pi;exact
    ⟨by linarith [hz.1,Real.pi_pos],by linarith [hz.2,Real.pi_pos]⟩
  have hDpos:∀ᶠ n in atTop,0<nativeCornerDensityMoment (S n) (T n) left north r0 (t n):=
    (tendsto_order.1 hD).1 0 hDstar
  have hed:=nativeCornerD0Normalized_edge_trace_uniform_limit hr hry hDstar left north S T t ht hclass hD
    v (fun K hK hKV=>(hlimq K hK hKV).2) hm hInward a b upper
  have htrace(s:ℝ)(hs:s∈Icc a b):Tendsto (fun n=>W n (s,0)) atTop (𝓝 (G s)):=by
    simpa [W,nativeCornerD0EdgeSlice,cornerEdgeSlicePoint,G] using hed.tendsto_at hs
  obtain ⟨t₀,_,N,hN,HN⟩:=nativeCornerD0Normalized_edge_slice_modulus
    hr hry hrδ hδ hδπ hB hd hMmax hab
  refine ⟨N,hN,?_⟩
  intro y hy
  let z:=fun s=>cornerEdgeSlicePoint upper s y
  have hz(s:ℝ):z s∈U:=cornerEdgeSlicePoint_interior upper s hy
  have hzc:Continuous z:=microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hpoint(s:ℝ):Tendsto (fun n=>W n (s,y)) atTop (𝓝 (cornerStaticEdgeSlice v p σ upper s y)):=by
    let x:=z s
    have hx:x∈U:=hz s
    have hqv:Tendsto (fun n=>q n x) atTop (𝓝 (v x)):=
      (hlimq {x} isCompact_singleton (singleton_subset_iff.mpr (hUV hx))).1.tendsto_at (mem_singleton x)
    have hpl:Tendsto (fun n=>P n x) atTop (𝓝 (p x)):=
      (hlimp {x} isCompact_singleton (singleton_subset_iff.mpr hx)).1.tendsto_at (mem_singleton x)
    have hcl:Tendsto (fun n=>C n x) atTop (𝓝 (σ x)):=
      (hlimp {x} isCompact_singleton (singleton_subset_iff.mpr hx)).2.tendsto_at (mem_singleton x)
    let bval:=fun n=>logCornerB (S n) (T n) left north r0 (cornerShiftEquiv (t n) x)
    let corr:=fun n=>logCornerAxisCorrection (S n) (T n) left north r0 B (cornerShiftEquiv (t n) x)
    have hbval:Tendsto bval atTop (𝓝 0):=by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨t₁,_,H₁⟩:=nativeCorner_twist_uniform_decay hΛ hr hry hrδ hδ hδπ hB hd hMmax
        left north (ε:=ε/2) (by positivity)
      filter_upwards [hclass,ht.eventually_ge_atTop (t₁-s)] with n hc htn
      have E:cornerShiftEquiv (t n) x=(t n+s,x 1):=by rw [cornerShiftEquiv_apply];rfl
      have H:=H₁ (S n) (T n) (t n+s) (by linarith) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
        (x 1) ⟨hx.1.le,hx.2.le⟩
      rw [Real.dist_eq,sub_zero]
      exact (show |bval n|≤ε/2 by unfold bval;rw [E];exact H).trans_lt (by linarith)
    have hsq:Tendsto (fun n=>bval n^2) atTop (𝓝 (0:ℝ)):=by simpa using hbval.pow 2
    have hcorr:Tendsto corr atTop (𝓝 0):=by
      have h1:Tendsto (fun n=>1+bval n^2) atTop (𝓝 (1:ℝ)):=by
        simpa using (tendsto_const_nhds (x:=(1:ℝ))).add hsq
      have hlog: Tendsto (fun n=>Real.log (1+bval n^2)) atTop (𝓝 0):=by
        simpa [Function.comp_def] using (Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp h1
      simpa [corr,bval,logCornerAxisCorrection] using hlog.add (tendsto_const_nhds.mul hsq :
        Tendsto (fun n=>axisSquareEta B*bval n^2) atTop (𝓝 (axisSquareEta B*0)))
    have heq:∀ᶠ n in atTop,W n (s,y)=C n x+
        (if upper then P n x else Real.log (q n x)-P n x-corr n):=by
      filter_upwards [hclass,hDpos,ht.eventually_ge_atTop (-s)] with n hc hnD htn
      have hrx:r0<(S n).μ*Real.pi:=by linarith [hc.2.1,mul_pos (S n).μ_pos Real.pi_pos]
      have hry':r0<Real.pi:=by linarith [Real.pi_pos]
      have he:logCornerMap (S n).μ left north r0 (cornerShiftEquiv (t n) x)∈Exterior:=by
        apply logCornerMap_interior (S n).μ_pos hr hrx hry'
        · rw [cornerShiftEquiv_apply]
          change 0≤t n+s
          linarith
        · rw [cornerShiftEquiv_apply]
          exact hx
      exact nativeCornerD0Normalized_edgePotential_interior_eq (S n) (T n) left north upper r0 B (t n) hnD he
    have hlogq:Tendsto (fun n=>Real.log (q n x)) atTop (𝓝 (Real.log (v x))):=
      (Real.continuousAt_log (hpos x hx).ne').tendsto.comp hqv
    have hmain:Tendsto (fun n=>C n x+(if upper then P n x else Real.log (q n x)-P n x-corr n))
        atTop (𝓝 (cornerStaticEdgeSlice v p σ upper s y)):=by
      cases upper
      · simpa [cornerStaticEdgeSlice,x,z] using hcl.add ((hlogq.sub hpl).sub hcorr)
      · simpa [cornerStaticEdgeSlice,x,z] using hcl.add hpl
    exact hmain.congr' (heq.mono fun n hn=>hn.symm)
  let g:=fun s=>|cornerStaticEdgeSlice v p σ upper s y-G s|
  have hvc:ContinuousOn v U:=hv.continuousOn.mono hUV
  have hsl:ContinuousOn (fun s=>cornerStaticEdgeSlice v p σ upper s y) (Icc a b):=by
    have hmap:MapsTo z (Icc a b) U:=fun s _=>hz s
    have hv₁:=((hvc.log fun x hx=>(hpos x hx).ne').comp hzc.continuousOn hmap)
    have hp₁:=hp.comp hzc.continuousOn hmap
    have hc₁:=hσ.comp hzc.continuousOn hmap
    cases upper
    · exact hc₁.add (hv₁.sub hp₁)
    · exact hc₁.add hp₁
  have hGc:ContinuousOn G (Icc a b):=by
    let w:=fun s:ℝ=>microscopicEuclidean (s,cornerNormalOffset upper)
    have hwc:Continuous w:=microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have hwV:MapsTo w (Icc a b) V:=by
      intro s _
      change -(Real.pi/2)<cornerNormalOffset upper∧cornerNormalOffset upper<Real.pi
      cases upper <;> simp [cornerNormalOffset] <;> linarith [Real.pi_pos]
    have hder:ContinuousOn (partialDeriv 1 v) V:=
      (hv.continuousOn_fderiv_of_isOpen (nativeCornerStrip_open _ _) le_rfl).clm_apply continuousOn_const
    have H:ContinuousOn (fun s=>cornerInwardDerivative v upper s) (Icc a b):=
      continuousOn_const.mul (hder.comp hwc.continuousOn hwV)
    exact H.log (fun s _=>(hm.trans_le (hInward s upper)).ne')
  have hgc:ContinuousOn g (Icc a b):=(hsl.sub hGc).abs
  have hin:∀ᶠ n in atTop,IntegrableOn (fun s=>|W n (s,y)-W n (s,0)|) (Icc a b)∧
      (∫s in Icc a b,|W n (s,y)-W n (s,0)|)≤((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ):=by
    filter_upwards [hclass,ht.eventually_ge_atTop t₀] with n hc htn
    exact HN (S n) (T n) left north upper (t n) htn hc.2.1 hc.2.2.1 hc.2.2.2 y
      ⟨hy.1.le,hy.2⟩
  have hconv:∀ᵐ s ∂(volume.restrict (Icc a b)),Tendsto (fun n=>|W n (s,y)-W n (s,0)|) atTop (𝓝 (g s)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with s hs
    exact ((hpoint s).sub (htrace s hs)).abs
  exact centered_fatou_bound (μ:=volume.restrict (Icc a b))
    (mul_nonneg (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) hy.1.le) _) (Real.rpow_nonneg hN _))
    (fun _ _=>abs_nonneg _) (fun _=>abs_nonneg _) (hgc.aestronglyMeasurable measurableSet_Icc) hin hconv

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
