/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleThreeHalvesBound
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleThreeHalvesBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import Mathlib.Tactic

/-! # Genuine L1 normal trace modulus from a three-halves moment

FTC along each actual normal segment and true product integration
give the L1 derivative mass in the rectangle of height d. Holder on
that genuine finite measure gives the precise volume factor.
The compact germ extension preserves both actual traces and normal
derivatives, so only local smoothness is required.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

/-- Actual normal L1 trace modulus on any bounded product rectangle.
The smooth germ and true three-halves moment on the original
rectangle are explicit inputs. Degenerate width or height is allowed;
no convergence or boundary regularity is inferred. -/
theorem rectangle_trace_L1_modulus_of_threeHalves
    {Ω:Set OrbitPlane}(hΩ:IsOpen Ω){a b r N:ℝ}(hab:a≤b)(_hr:0≤r)(_hN:0≤N)
    (u:OrbitPlane→ℝ)(hu:ContDiffOn ℝ ∞ u Ω)(hsub:rect a b r⊆Ω)
    (hI:IntegrableOn (fun p=>|orbD 1 u p|^(3/2:ℝ)) (rect a b r))
    (hM:(∫p in rect a b r,|orbD 1 u p|^(3/2:ℝ))≤N) :
    ∀d∈Icc 0 r,
      IntegrableOn (fun s:ℝ=>|u (s,d)-u (s,0)|) (Icc a b)∧
      (∫s in Icc a b,|u (s,d)-u (s,0)|)≤
        (((b-a)*d)^(1/3:ℝ))*N^(2/3:ℝ):=by
  let K:=rect a b r
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨g,hg,_,he⟩:=exists_compact_smooth_extension hK hΩ hsub
    (fun z hz=>hu.contDiffAt (hΩ.mem_nhds hz))
  have e(z:OrbitPlane)(hz:z∈K):g z=u z:=(he z hz).eq_of_nhds
  have eD(z:OrbitPlane)(hz:z∈K):orbD 1 g z=orbD 1 u z:=by
    unfold orbD
    rw [(he z hz).fderiv_eq]
  have eM:EqOn (fun z=>|orbD 1 g z|^(3/2:ℝ))
      (fun z=>|orbD 1 u z|^(3/2:ℝ)) K:=by
    intro z hz
    change |orbD 1 g z|^(3/2:ℝ)=|orbD 1 u z|^(3/2:ℝ)
    rw [eD z hz]
  have iG:IntegrableOn (fun z=>|orbD 1 g z|^(3/2:ℝ)) K:=hI.congr_fun eM.symm hK.measurableSet
  have mG:(∫z in K,|orbD 1 g z|^(3/2:ℝ))≤N:=by
    rwa [setIntegral_congr_fun hK.measurableSet eM]
  intro d hd
  let Kd:=rect a b d
  have hKd:Kd⊆K:=fun z hz=>⟨hz.1,hz.2.1,hz.2.2.trans hd.2⟩
  let F:=fun z:OrbitPlane=>|orbD 1 g z|
  have hF:Continuous F:=(orbD_smooth hg 1).continuous.abs
  let T:=fun s:ℝ=>|g (s,d)-g (s,0)|
  let J:=fun s:ℝ=>∫y in Icc 0 d,F (s,y)
  have hT:Continuous T:=
    ((hg.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (hg.continuous.comp (continuous_id.prodMk continuous_const))).abs
  have hJ:Continuous J:=continuous_parametric_integral_of_continuous
    (f:=fun s y=>F (s,y)) hF isCompact_Icc
  have hpoint(s:ℝ)(_hs:s∈Icc a b):T s≤J s:=
    line_oscillation ((orbD_smooth hg 1).continuous.comp (continuous_const.prodMk continuous_id))
      (fun y=>sliceY_hasDeriv hg s y) ⟨hd.1,le_rfl⟩ ⟨le_rfl,hd.1⟩
  have htrace:(∫s in Icc a b,T s)≤∫z in Kd,F z:=by
    calc
      _≤∫s in Icc a b,J s:=setIntegral_mono_on (intI hT a b) (intI hJ a b)
        measurableSet_Icc hpoint
      _=_:=(fubiniR hF a b d).symm
  have hmoment:(∫z in Kd,F z^(3/2:ℝ))≤N:=
    (setIntegral_mono_set iG (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall hKd)).trans mG
  have hnonneg:0≤(∫z in Kd,F z^(3/2:ℝ)):=integral_nonneg fun z=>Real.rpow_nonneg (abs_nonneg _) _
  have hbulk:(∫z in Kd,F z)≤(((b-a)*d)^(1/3:ℝ))*N^(2/3:ℝ):=by
    refine (bulk_holder hF (fun z=>abs_nonneg _) hab hd.1).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnonneg hmoment (by norm_num))
      (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hab) hd.1) _)
  have et(s:ℝ)(hs:s∈Icc a b):T s=|u (s,d)-u (s,0)|:=by
    dsimp [T]
    rw [e (s,d) ⟨hs,hd⟩,e (s,0) ⟨hs,le_rfl,hd.1.trans hd.2⟩]
  refine ⟨(intI hT a b).congr_fun et measurableSet_Icc,?_⟩
  rw [←setIntegral_congr_fun measurableSet_Icc et]
  exact htrace.trans hbulk

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
end
