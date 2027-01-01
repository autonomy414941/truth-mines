/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerNormalizedWindows
import Mathlib.Tactic

/-! # Normalized angular gradient on actual selected corner unit windows

Packing the strip coordinates and translating the logarithmic time
preserve ordinary Lebesgue measure. The angular derivative of the
normalized conformal factor is controlled by the full planar gradient.
Subtracting any constant leaves this estimate unchanged.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Every fixed unit window of the translated normalized conformal
factor has angular gradient mass at most two, eventually along the
escaping sequence. No growth assumption on the normalizations is
needed, and the subtracted constants are arbitrary. -/
theorem nativeCornerEscaping_sigmaUnitGradient
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)(c:ℕ→ℝ):
    let u : ℕ→OrbitPlane→ℝ := fun n p=>
      nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t n (cornerProductChart 0 p)-c n
    ∀s:ℝ,∀ᶠ n in atTop,
      (∫p in NativeStrip.rect s (s+1) (Real.pi/2),|orbD 1 (u n) p|)≤2 := by
  dsimp only
  intro s
  filter_upwards [tendsto_atTop.1 ht (-s)] with n hn
  let M:=nativeCornerSequenceNormalization S T r0 δ B d n
  let sigma:=logCornerSigma (S n) left north r0
  let f:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t n
  let F:OrbitPlane→ℝ:=fun z=>Real.sqrt (conformalDot 1 sigma sigma z)
  let u:OrbitPlane→ℝ:=fun p=>f (cornerProductChart 0 p)-c n
  let A:=NativeStrip.rect s (s+1) (Real.pi/2)
  let D:=Icc (t n+s) (t n+s+1)×ˢ Icc 0 (Real.pi/2)
  let e:OrbitPlane≃ᵐOrbitPlane:=(cornerProductChart 0).trans (cornerShiftEquiv (t n))
  change (∫p in A,|orbD 1 u p|)≤2
  have hM:0<M:=(by norm_num : (0:ℝ)<1).trans_le
    (nativeCornerSequenceNormalization_ge_one S T r0 δ B d n)
  have hsigma:ContDiff ℝ ∞ sigma:=logCornerSigma_smooth_reflected _ _ _ hr
  have hf:ContDiff ℝ ∞ f:=nativeCornerNormalizedSigmaFamily_smooth S T left north hr δ B d t n
  have hu:ContDiff ℝ ∞ u:=(hf.comp (cornerProductChart_smooth 0)).sub contDiff_const
  have hA:MeasurableSet A:=measurableSet_Icc.prod measurableSet_Icc
  have iU:IntegrableOn (fun p=>|orbD 1 u p|) A volume:=
    (orbD_smooth hu 1).continuous.abs.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨hF,_,hBnd⟩,_,_⟩:=nativeLogCorner_normalized_window_bounds
    (S n) (T n) left north hr (hparam n).1 hry hrδ hδ hδπ hB hd (hparam n).2
    (a:=t n+s) (b:=t n+s+1) (by linarith) (by linarith)
  change IntegrableOn F D volume at hF
  change (∫p in D,F p)/M≤(⌈t n+s+1-(t n+s)⌉₊:ℝ)+1 at hBnd
  rw [show t n+s+1-(t n+s)=1 by ring] at hBnd
  norm_num at hBnd
  have he:MeasurePreserving e volume volume:=
    (cornerShiftEquiv_preserving (t n)).comp (cornerProductChart_preserving 0)
  have hpre:e ⁻¹' D=A:=by
    ext p
    change cornerShiftEquiv (t n) (cornerProductChart 0 p)∈D ↔ p∈A
    rw [cornerShiftEquiv_apply,(cornerProductChart_coords 0 p).1,(cornerProductChart_coords 0 p).2,zero_add]
    change (t n+p.1∈Icc (t n+s) (t n+s+1) ∧ p.2∈Icc 0 (Real.pi/2)) ↔
      p.1∈Icc s (s+1) ∧ p.2∈Icc 0 (Real.pi/2)
    constructor <;> rintro ⟨hp,hq⟩ <;> exact ⟨⟨by linarith [hp.1],by linarith [hp.2]⟩,hq⟩
  have iF:IntegrableOn (fun p=>F (e p)/M) A volume:=by
    rw [←hpre]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).mpr (hF.div_const M)
  have hI:(∫p in A,F (e p)/M)=(∫p in D,F p)/M:=by
    rw [integral_div]
    congr 1
    conv_rhs => rw [←he.map_eq,setIntegral_map_equiv,hpre]
  have hpoint(p:OrbitPlane):|orbD 1 u p|≤F (e p)/M:=by
    change |orbD 1 (fun q=>f (cornerProductChart 0 q)-c n) p|≤_
    rw [orbD_sub (F:=fun q=>f (cornerProductChart 0 q)) (H:=fun _=>c n)
      (hf.comp (cornerProductChart_smooth 0)) contDiff_const p 1,
      show orbD 1 (fun _:OrbitPlane=>c n) p=0 by simp [orbD],sub_zero]
    change |orbD 1 (f∘cornerProductChart 0) p|≤_
    rw [cornerProductChart_orbD 0 (hf.differentiable (by simp) _) 1]
    calc
      _≤‖planarGradient f (cornerProductChart 0 p)‖:=by
        simpa [planarGradient] using
          microscopic_coordinate_abs_le (planarGradient f (cornerProductChart 0 p)) 1
      _=F (e p)/M:=cornerNormalizedPull_planarGradient_norm hM (t n)
        (hsigma.differentiable (by simp) _)
  calc
    _≤∫p in A,F (e p)/M:=setIntegral_mono_on iU iF hA (fun p _=>hpoint p)
    _=(∫p in D,F p)/M:=hI
    _≤2:=hBnd

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
