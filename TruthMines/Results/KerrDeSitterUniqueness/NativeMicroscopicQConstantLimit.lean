/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodicBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeightedHarmonicLiouville
import Mathlib.Tactic

/-! # Actual oriented Q has a constant local limit

The actual superharmonic disk bounds pass to a single analytic
harmonic function by exhaustion. Actual orientation and periodicity
are preserved under local L1 convergence. The product/Euclidean
measure equivalence transfers the full-period weighted estimate,
and the native weighted-cylinder Liouville theorem makes the
limit constant. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff Interval Matrix
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem l1_disk_translate {u:ℕ→E₂→ℝ}{h:E₂→ℝ}
    (hI:∀R:ℝ,0<R→∀ᶠ n in atTop,IntegrableOn (fun x=>|u n x-h x|) (ball 0 R))
    (hL:∀R:ℝ,0<R→Tendsto (fun n=>∫x in ball (0:E₂) R,|u n x-h x|) atTop (𝓝 0))
    (τ:E₂){R:ℝ}(hR:0<R):
    (∀ᶠ n in atTop,IntegrableOn (fun x=>|u n (x+τ)-h (x+τ)|) (ball 0 R))∧
    Tendsto (fun n=>∫x in ball (0:E₂) R,|u n (x+τ)-h (x+τ)|) atTop (𝓝 0):=by
  let e: E₂≃ᵐ E₂:=MeasurableEquiv.addRight τ
  have ep:MeasurePreserving e volume volume:=measurePreserving_add_right volume τ
  let U:Set E₂:=ball 0 R
  let V:=e '' U
  have hV:MeasurableSet V:=(e.measurableEmbedding.measurableSet_image).2 measurableSet_ball
  have hSub:V⊆ball 0 (R+‖τ‖+1):=by
    rintro y ⟨x,hx,rfl⟩
    change x+τ∈ball 0 (R+‖τ‖+1)
    rw [mem_ball,dist_zero_right] at *
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hr:0<R+‖τ‖+1:=by positivity
  have eqP:e ⁻¹' V=U:=e.injective.preimage_image _
  have intEq(n:ℕ):(∫x in V,|u n x-h x|)=∫x in U,|u n (x+τ)-h (x+τ)|:=by
    calc
      _=∫x in V,|u n x-h x| ∂Measure.map e volume:=by rw [ep.map_eq]
      _=_:=by rw [setIntegral_map_equiv,eqP]; rfl
  refine ⟨?_,?_⟩
  · filter_upwards [hI _ hr] with n hn
    exact (ep.integrableOn_image e.measurableEmbedding).1 (hn.mono_set hSub)
  · rw [show (fun n=>∫x in ball (0:E₂) R,|u n (x+τ)-h (x+τ)|)=
      (fun n=>∫x in V,|u n x-h x|) from funext fun n=>(intEq n).symm]
    exact l1_integral_tendsto_subset hV hSub (hI _ hr) (hL _ hr)

/-- Eventual genuine Q periodicity on every fixed Euclidean disk,
using the actual transverse centre and small aspect. -/
private theorem oriented_Q_eventual_period
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {a b u v:ℝ}(ha:0<a)(hb:b<Real.pi)(hu:a<u)(hv:v<b)
    (hc:∀n,c n∈Icc u v)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    {R:ℝ}(_hR:0<R):
    ∀ᶠ n in atTop,∀z∈ball (0:E₂) R,
      orientedMicroscopicQ (S n) (T n) (c n) (z+(2:ℝ)•stdBasis 0)=
        orientedMicroscopicQ (S n) (T n) (c n) z:=by
  have hδ:0<min (u-a) (b-v):=lt_min (sub_pos.mpr hu) (sub_pos.mpr hv)
  have hs:Tendsto (fun n=>(S n).μ*Real.pi*R) atTop (𝓝 0):=by simpa using hlim.mul_const R
  filter_upwards [hs.eventually (gt_mem_nhds hδ)] with n hn
  intro z hz
  have ep:=mul_pos (S n).μ_pos Real.pi_pos
  have r0:‖z‖<R:=by simpa only [mem_ball,dist_zero_right] using hz
  have Y:(z 1)∈Icc (-R) R:=abs_le.mp ((microscopic_coordinate_abs_le z 1).trans r0.le)
  have hy:c n+((S n).μ*Real.pi)*(z 1)∈Ioo 0 Real.pi:=by
    have h1:=mul_le_mul_of_nonneg_left Y.1 ep.le
    have h2:=mul_le_mul_of_nonneg_left Y.2 ep.le
    have A:=hn.le.trans (min_le_left _ _)
    have B:=hn.le.trans (min_le_right _ _)
    exact ⟨by linarith [(hc n).1],by linarith [(hc n).2]⟩
  have e0:microscopicEuclidean (z 0,z 1)=z:=microscopicEuclidean_leftInv z
  have e1:microscopicEuclidean (z 0+2,z 1)=z+(2:ℝ)•stdBasis 0:=by
    ext i
    fin_cases i <;> simp [microscopicEuclidean,stdBasis]
  rw [←e1,←e0]
  exact orientedMicroscopicQ_periodic (S n) (T n) (c n) (z 0) (z 1) hy

/-- A local L1 limit of the actual oriented Q sequence is periodic in
its first Cartesian coordinate. No pointwise convergence of the
sequence is required. -/
private theorem oriented_Q_limit_periodic
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {a b u v:ℝ}(ha:0<a)(hb:b<Real.pi)(hu:a<u)(hv:v<b)
    (hc:∀n,c n∈Icc u v)(hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    {h:E₂→ℝ}(hC:Continuous h)
    (hI:∀R:ℝ,0<R→∀ᶠ n in atTop,IntegrableOn
      (fun x=>|orientedMicroscopicQ (S n) (T n) (c n) x-h x|) (ball 0 R))
    (hL:∀R:ℝ,0<R→Tendsto (fun n=>∫x in ball (0:E₂) R,
      |orientedMicroscopicQ (S n) (T n) (c n) x-h x|) atTop (𝓝 0)):
    ∀x y:ℝ,h (microscopicEuclidean (x+2,y))=h (microscopicEuclidean (x,y)):=by
  let q:ℕ→E₂→ℝ:=fun n=>orientedMicroscopicQ (S n) (T n) (c n)
  let τ:E₂:=(2:ℝ)•stdBasis 0
  have H(R:ℝ)(hR:0<R):EqOn h (fun z=>h (z+τ)) (ball 0 R):=by
    obtain ⟨i,L⟩:=l1_disk_translate (u:=q) hI hL τ hR
    have hp:=oriented_Q_eventual_period S T c ha hb hu hv hc hlim hR
    have E:∀ᶠ n in atTop,EqOn (fun x=>|q n (x+τ)-h (x+τ)|)
        (fun x=>|q n x-h (x+τ)|) (ball 0 R):=by
      filter_upwards [hp] with n hn
      intro x hx
      change |q n (x+τ)-h (x+τ)|=|q n x-h (x+τ)|
      rw [show q n (x+τ)=q n x from hn x hx]
    have ii:∀ᶠ n in atTop,IntegrableOn (fun x=>|q n x-h (x+τ)|) (ball 0 R):=by
      filter_upwards [i,E] with n hn he
      exact hn.congr_fun he measurableSet_ball
    have LL:Tendsto (fun n=>∫x in ball (0:E₂) R,|q n x-h (x+τ)|) atTop (𝓝 0):=
      L.congr' (E.mono fun _ H=>setIntegral_congr_fun measurableSet_ball H)
    exact harmonic_disk_overlap_eq hC.continuousOn
      (hC.comp (continuous_id.add continuous_const)).continuousOn
      (hI R hR) ii (hL R hR) LL
  intro x y
  let z:=microscopicEuclidean (x,y)
  have hz:z∈ball 0 (‖z‖+1):=by rw [mem_ball,dist_zero_right];linarith
  have e1:microscopicEuclidean (x+2,y)=z+τ:=by
    ext i
    fin_cases i <;> simp [z,τ,microscopicEuclidean,stdBasis]
  rw [e1]
  exact (H (‖z‖+1) (by positivity) hz).symm

/-- The actual local disk limit transfers to the product-coordinate
exhaustion rectangles, retaining their absolute-error integrability. -/
private theorem microscopic_Q_transfer_rect
    {q:ℕ→E₂→ℝ}{h:E₂→ℝ}
    (hI:∀R:ℝ,0<R→∀ᶠ n in atTop,IntegrableOn (fun x=>|q n x-h x|) (ball 0 R))
    (hL:∀R:ℝ,0<R→Tendsto (fun n=>∫x in ball (0:E₂) R,|q n x-h x|) atTop (𝓝 0))
    (m:ℕ):
    (∀ᶠ n in atTop,IntegrableOn (fun p=>|q n (microscopicEuclidean p)-h (microscopicEuclidean p)|)
      (microscopicExhaustionRect m) volume)∧
    Tendsto (fun n=>∫p in microscopicExhaustionRect m,
      |q n (microscopicEuclidean p)-h (microscopicEuclidean p)|) atTop (𝓝 0):=by
  let U:=microscopicExhaustionRect m
  let V:=microscopicMeasureEquiv '' U
  have hm:MeasurableSet U:=measurableSet_Icc.prod measurableSet_Icc
  have hV:MeasurableSet V:=(microscopicMeasureEquiv.measurableEmbedding.measurableSet_image).2 hm
  have e:microscopicEuclidean ⁻¹' V=U:=microscopicMeasureEquiv.injective.preimage_image _
  have hSub:V⊆ball (0:E₂) ((m:ℝ)+3):=by
    rintro z ⟨p,hp,rfl⟩
    change microscopicEuclidean p∈ball 0 ((m:ℝ)+3)
    rw [mem_ball,dist_zero_right]
    have H1:|p.1|≤2:=abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2⟩
    have H2:|p.2|≤(m:ℝ):=abs_le.mpr hp.2
    exact (microscopicEuclidean_norm_le p).trans_lt (by linarith)
  have hr:0<(m:ℝ)+3:=by positivity
  have intEq(n:ℕ):(∫x in V,|q n x-h x|)=
      ∫p in U,|q n (microscopicEuclidean p)-h (microscopicEuclidean p)|:=by
    rw [microscopicEuclidean_integral,e]
  refine ⟨?_,?_⟩
  · filter_upwards [hI _ hr] with n hn
    have I:=(microscopicEuclidean_integrableOn (fun x=>|q n x-h x|) V).1 (hn.mono_set hSub)
    rwa [e] at I
  · rw [show (fun n=>∫p in U,|q n (microscopicEuclidean p)-h (microscopicEuclidean p)|)=
      (fun n=>∫x in V,|q n x-h x|) from funext fun n=>(intEq n).symm]
    exact l1_integral_tendsto_subset hV hSub (hI _ hr) (hL _ hr)

/-- The actual oriented Q has a **single constant** local limit,
both in Euclidean area and on every fixed central unit line.
Only the native same-centre weighted bounds are used. -/
theorem orientedMicroscopicQ_constant_limit
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {a b u v C:ℝ}(ha:0<a)(hab:a≤b)(hb:b<Real.pi)(hu:a<u)(hv:v<b)
    (hc:∀n,c n∈Icc u v)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    (hBound:∀n,(∫p in microscopicRect (S n) (c n) a b 2,microscopicWeight p.2*
      (|microscopicP (S n) (T n) (c n) (microscopicEuclidean p)|+
        |microscopicQ (S n) (T n) (c n) (microscopicEuclidean p)|))≤C)
    (hSource:∀n,(∫p in microscopicRect (S n) (c n) a b 2,microscopicWeight p.2*
      microscopicSource (S n) (T n) (c n) (microscopicEuclidean p))≤C*((S n).μ*Real.pi)^2):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃qInf:ℝ,∀R:ℝ,0<R→
      (∀ᶠ n in atTop,IntegrableOn
        (fun x=>|orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) x-qInf|) (ball 0 R))∧
      Tendsto (fun n=>∫x in ball (0:E₂) R,
        |orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) x-qInf|) atTop (𝓝 0)∧
      ∀e:E₂,‖e‖=1→
        (∀ᶠ n in atTop,IntegrableOn (fun t:ℝ=>
          |orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (t•e)-qInf|) (Ioo (-R) R))∧
        Tendsto (fun n=>∫t in Ioo (-R) R,
          |orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (t•e)-qInf|) atTop (𝓝 0):=by
  let q:ℕ→E₂→ℝ:=fun n=>orientedMicroscopicQ (S n) (T n) (c n)
  have hlocal(R:ℝ)(hR:0<R):∃M:ℝ,0≤M∧∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball 0 (3*R))∧
      (∫y in ball (0:E₂) (2*R),|q n y|)≤M∧
      ∀y∈ball (0:E₂) (3*R),Laplacian.laplacian (q n) y≤0:=by
    obtain ⟨M,hM,hev⟩:=orientedMicroscopicQ_disk_bounds S T c ha hab hb hu hv hc hlim hBound hSource hR
    exact ⟨M,hM,hev.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1⟩⟩
  have hsource(R:ℝ)(hR:0<R):
      Tendsto (fun n=>∫y in ball (0:E₂) (2*R),-Laplacian.laplacian (q n) y) atTop (𝓝 0):=by
    obtain ⟨M,hM,hev⟩:=orientedMicroscopicQ_disk_bounds S T c ha hab hb hu hv hc hlim hBound hSource hR
    have hU:Tendsto (fun n=>M*((S n).μ*Real.pi)^2) atTop (𝓝 0):=by
      simpa using (hlim.pow 2).const_mul M
    apply squeeze_zero' _ (hev.mono fun _ h=>h.2.2.2) hU
    filter_upwards [hev] with n hn
    exact setIntegral_nonneg measurableSet_ball (fun z hz=>neg_nonneg.mpr
      (hn.2.2.1 z (ball_subset_ball (by linarith) hz)))
  obtain ⟨ψ,hψ,h,haH,hhH,H⟩:=exists_global_analytic_harmonic_limit q hlocal hsource
  have hSmooth:ContDiff ℝ ∞ h:=contDiff_iff_contDiffAt.2 fun z=>(haH z (mem_univ _)).contDiffAt
  let SS:=S∘ψ
  let TT:∀n,GlobalTwist (SS n):=fun n=>T (ψ n)
  let cc:=c∘ψ
  let Q:=h∘microscopicEuclidean
  have hi(R:ℝ)(hR:0<R):∀ᶠ n in atTop,IntegrableOn (fun x=>|q (ψ n) x-h x|) (ball 0 R):=(H R hR).1
  have hL(R:ℝ)(hR:0<R):Tendsto (fun n=>∫x in ball (0:E₂) R,|q (ψ n) x-h x|) atTop (𝓝 0):=(H R hR).2.1
  have hlim':Tendsto (fun n=>(SS n).μ*Real.pi) atTop (𝓝 0):=hlim.comp hψ.tendsto_atTop
  have hper:∀x y,Q (x+2,y)=Q (x,y):=
    oriented_Q_limit_periodic SS TT cc ha hb hu hv (fun n=>hc (ψ n)) hlim' hSmooth.continuous hi hL
  have Qs:ContDiff ℝ ∞ Q:=hSmooth.comp microscopicEuclidean_smooth
  have Ql:∀m:ℕ,IntegrableOn Q (microscopicExhaustionRect m) volume:=
    fun m=>Qs.continuous.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have W:=orientedMicroscopicQ_weighted_limit_integrable SS TT cc ha hab hb hu hv
    (fun n=>hc (ψ n)) hlim' (fun n=>hBound (ψ n)) Q Qs.continuous.measurable Ql
    (fun m=>(microscopic_Q_transfer_rect hi hL m).1) (fun m=>(microscopic_Q_transfer_rect hi hL m).2)
  obtain ⟨qInf,hQ⟩:=weighted_periodic_harmonic_constant Qs hper
    (microscopicEuclidean_harmonic_lap hSmooth hhH) W
  have he(z:E₂):h z=qInf:=by
    have H:=hQ (euclideanPlane z)
    change h (microscopicEuclidean (euclideanPlane z))=qInf at H
    rwa [microscopicEuclidean_leftInv] at H
  refine ⟨ψ,hψ,qInf,?_⟩
  intro R hR
  have hh:=H R hR
  simpa only [he] using hh

end RadialLift
end TruthMines.Results.KerrDeSitterUniqueness
