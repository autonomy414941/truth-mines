/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0EdgeSliceLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularCenteredMoments
import Mathlib.Tactic

/-! # Continuous trace from an ordinary L1 slice modulus

If a continuous extension already exists on the closed rectangle,
the actual L1 trace identifies its edge values. The continuity of
that extension is an explicit premise, not a regularity conclusion.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem rectangle_continuous_trace_of_L1_modulus {a b r N:ℝ}
    (hab:a<b)(hr:0<r)(_hN:0≤N)(F:OrbitPlane→ℝ)(G:ℝ→ℝ)
    (hF:ContinuousOn F (Icc a b×ˢIcc 0 r))(hG:ContinuousOn G (Icc a b))
    (hmod:∀y∈Ioc 0 r,IntegrableOn (fun s=>|F (s,y)-G s|) (Icc a b)∧
      (∫s in Icc a b,|F (s,y)-G s|)≤((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ)):
    ∀s∈Icc a b,F (s,0)=G s:=by
  let K:=Icc a b×ˢIcc 0 r
  let y:=fun n:ℕ=>r*(1/((n:ℝ)+1))
  let f:=fun n s=>|F (s,y n)-G s|
  let g:=fun s=>|F (s,0)-G s|
  have hy(n:ℕ):y n∈Ioc 0 r:=by
    refine ⟨by dsimp [y];positivity,?_⟩
    exact mul_le_of_le_one_right hr.le ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hylim:Tendsto y atTop (𝓝 0):=by
    simpa [y] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul r
  have hBlim:Tendsto (fun n=>((b-a)*y n)^(1/3:ℝ)*N^(2/3:ℝ)) atTop (𝓝 0):=by
    have H:Tendsto (fun n=>(b-a)*y n) atTop (𝓝 0):=by simpa using hylim.const_mul (b-a)
    have J:Tendsto (fun n=>((b-a)*y n)^(1/3:ℝ)) atTop (𝓝 0):=by
      simpa [Function.comp_def,Real.zero_rpow (show (1/3:ℝ)≠0 by norm_num)] using
        (Real.continuousAt_rpow_const 0 (1/3:ℝ) (Or.inr (by norm_num))).tendsto.comp H
    simpa using J.mul (tendsto_const_nhds (x:=N^(2/3:ℝ)))
  have hgC:ContinuousOn g (Icc a b):=by
    have H:ContinuousOn (fun s:ℝ=>F (s,0)) (Icc a b):=
      hF.comp ((continuous_id.prodMk continuous_const).continuousOn)
        (fun s hs=>⟨hs,le_rfl,hr.le⟩)
    exact (H.sub hG).abs
  have hconv:∀ᵐ s ∂(volume.restrict (Icc a b)),Tendsto (fun n=>f n s) atTop (𝓝 (g s)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with s hs
    have hx:(s,0)∈K:=⟨hs,le_rfl,hr.le⟩
    have hxlim:Tendsto (fun n=>((s,y n):OrbitPlane)) atTop (𝓝[K] (s,0)):=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds (x:=s)).prodMk_nhds hylim,
        Eventually.of_forall fun n=>⟨hs,(hy n).1.le,(hy n).2⟩⟩
    have H:=((hF (s,0) hx).tendsto).comp hxlim
    exact (H.sub (tendsto_const_nhds (x:=G s))).abs
  have hbound (ε:ℝ)(hε:0<ε):(∫s in Icc a b,g s)≤ε:=by
    have hI:∀ᶠ n in atTop,IntegrableOn (f n) (Icc a b)∧(∫s in Icc a b,f n s)≤ε:=by
      filter_upwards [(tendsto_order.1 hBlim).2 ε hε] with n hn
      exact ⟨(hmod (y n) (hy n)).1,((hmod (y n) (hy n)).2).trans hn.le⟩
    exact (centered_fatou_bound (μ:=volume.restrict (Icc a b)) hε.le
      (fun _ _=>abs_nonneg _) (fun _=>abs_nonneg _) (hgC.aestronglyMeasurable measurableSet_Icc)
      hI hconv).2
  have hzero:(∫s in Icc a b,g s)=0:=by
    apply le_antisymm _ (integral_nonneg fun _=>abs_nonneg _)
    by_contra! H
    have E:=hbound ((∫s in Icc a b,g s)/2) (by positivity)
    linarith
  have hgI:IntegrableOn g (Icc a b):=hgC.integrableOn_compact isCompact_Icc
  have hae:g=ᵐ[volume.restrict (Icc a b)] fun _=>0:=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>abs_nonneg _) hgI).mp hzero
  have hAE:g=ᵐ[volume.restrict (Ioo a b)] fun _=>0:=
    ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae
  have hopen:EqOn g (fun _=>0) (Ioo a b):=
    Measure.eqOn_open_of_ae_eq hAE isOpen_Ioo (hgC.mono Ioo_subset_Icc_self) continuousOn_const
  have hclosed:EqOn g (fun _=>0) (Icc a b):=
    hopen.of_subset_closure hgC continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  intro s hs
  exact sub_eq_zero.mp (abs_eq_zero.mp (hclosed hs))

/-- Pointwise identification of the actual limiting regular plus
conformal trace, if a continuous extension is independently known. -/
theorem cornerStaticEdgeSlice_trace_of_continuous_extension {a b r N:ℝ}
    (hab:a<b)(hr:0<r)(hrπ:r≤Real.pi/8)(hN:0≤N)
    (v p σ:E₂→ℝ)(upper:Bool)(F:OrbitPlane→ℝ)
    (hF:ContinuousOn F (Icc a b×ˢIcc 0 r))
    (hG:ContinuousOn (fun s=>Real.log (cornerInwardDerivative v upper s)) (Icc a b))
    (heq:∀s∈Icc a b,∀y∈Ioc 0 r,F (s,y)=cornerStaticEdgeSlice v p σ upper s y)
    (hmod:∀y∈Ioc 0 (Real.pi/8),
      IntegrableOn (fun s=>|cornerStaticEdgeSlice v p σ upper s y-
        Real.log (cornerInwardDerivative v upper s)|) (Icc a b)∧
      (∫s in Icc a b,|cornerStaticEdgeSlice v p σ upper s y-
        Real.log (cornerInwardDerivative v upper s)|)≤((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ)):
    ∀s∈Icc a b,F (s,0)=Real.log (cornerInwardDerivative v upper s):=by
  apply rectangle_continuous_trace_of_L1_modulus hab hr hN F _ hF hG
  intro y hy
  have H:=hmod y ⟨hy.1,hy.2.trans hrπ⟩
  have hE:(fun s=>|F (s,y)-Real.log (cornerInwardDerivative v upper s)|)=ᵐ[volume.restrict (Icc a b)]
      fun s=>|cornerStaticEdgeSlice v p σ upper s y-Real.log (cornerInwardDerivative v upper s)|:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with s hs
    rw [heq s hs y hy]
  exact ⟨H.1.congr hE.symm,(integral_congr_ae hE).le.trans H.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
