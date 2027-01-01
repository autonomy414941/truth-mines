/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannInteriorCritical
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannHorizonLap

/-! # Positive maxima cannot lie in the true orbit interior

The ordinary local maximum conditions are taken in the genuine
open rectangle and applied to the actual positive logarithm. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

theorem nativeBusemann_interior_localMax_impossible (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0){p:OrbitPlane}(hp:p∈Exterior)(hpos:0<nativeBusemannF S T p)
    (hm:IsLocalMax (nativeBusemannF S T) p):False:=by
  let f:=Real.log∘nativeBusemannF S T
  let F:=nativeAreaFields S T
  have hs:=nativeBusemannF_smoothAt_band S T hp.2
  have hl:IsLocalMax f p:=by
    filter_upwards [hm,hs.continuousAt.tendsto.eventually (lt_mem_nhds hpos)] with z hz hzp
    exact Real.log_le_log hzp hz
  have hf:ContDiffAt ℝ 2 f p:=(hs.log hpos.ne').of_le (by simp)
  have h0(i:Fin 2):orbitD i f p=0:=by
    unfold orbitD
    rw [hl.fderiv_eq_zero]
    rfl
  have h2(i:Fin 2):orbitD i (orbitD i f) p≤0:=
    TruthMines.Results.KerrDeSitterUniqueness.Comparison.directionalSecond_nonpos_of_localMax
      (v:=planarBasis i) hf hl
  have hn:Bochner.lap S.μ F.k (Bochner.logDensity F) f p≤0:=by
    unfold Bochner.lap
    change Bochner.scale F.k p*
      (S.μ⁻¹^2*orbitD 0 (orbitD 0 f) p+orbitD 1 (orbitD 1 f) p+
        (S.μ⁻¹^2*(orbitD 0 (Bochner.logDensity F) p*orbitD 0 f p)+
          orbitD 1 (Bochner.logDensity F) p*orbitD 1 f p))≤0
    rw [h0 0,h0 1,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h2 0)) (h2 1))
  exact hn.not_gt (nativeBusemannLogLap_critical_positive S T hJ hp hpos h0)

theorem nativeBusemann_interior_max_impossible (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0){p:OrbitPlane}(hp:p∈Exterior)(hpos:0<nativeBusemannF S T p)
    (hm:IsMaxOn (nativeBusemannF S T) closedOrbitRect2 p):False:=by
  have hl:IsLocalMax (nativeBusemannF S T) p:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    exact hm ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
  exact nativeBusemann_interior_localMax_impossible S T hJ hp hpos hl

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
