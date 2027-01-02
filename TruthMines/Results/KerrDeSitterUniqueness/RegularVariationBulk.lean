/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularLinearizedVariation
import Mathlib.Tactic

/-! # Polar extension of the general linearized bulk square

The extended current is smooth all the way to both axes. The
only singular target-coordinate expression is multiplied by the
vanishing polar factor of the radius variation, exactly as for
the translated solution. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ:ℝ)(F:RegularTrialFields)(L:RegularVariation)

def regularVariationC1 (J:ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  d μ i L.P p+2*translationRegularB μ F J i p*L.Z p

def regularVariationC2 (J:ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  d μ i L.Z p-2*translationRegularB μ F J i p*L.P p

def regularVariationFlux (J:ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  L.P p*(F.rho p*regularVariationC1 μ F L J i p)+
  L.Z p*(F.rho p*regularVariationC2 μ F L J i p)+
  polarWeightedDp μ F L.vRad i p*L.P p+
  L.v p*translationRegularB μ F J i p*L.Z p+
  (1/2:ℝ)*(L.v p*d μ i L.s p-L.s p*d μ i L.v p)

theorem regularVariationFlux_smooth (J:ℝ)(i:Fin 2):
    ContDiff ℝ ∞ (regularVariationFlux μ F L J i):=by
  have B:=translationRegularB_smooth μ F J i
  have C1:ContDiff ℝ ∞ (regularVariationC1 μ F L J i):=
    (regularVariation_d_smooth μ i L.P_smooth).add ((contDiff_const.mul B).mul L.Z_smooth)
  have C2:ContDiff ℝ ∞ (regularVariationC2 μ F L J i):=
    (regularVariation_d_smooth μ i L.Z_smooth).sub ((contDiff_const.mul B).mul L.P_smooth)
  unfold regularVariationFlux
  exact ((((L.P_smooth.mul (F.rho_smooth.mul C1)).add (L.Z_smooth.mul (F.rho_smooth.mul C2))).add
    ((polarWeightedDp_smooth μ F L.vRad_smooth i).mul L.P_smooth)).add
      ((L.v_smooth.mul B).mul L.Z_smooth)).add
    (contDiff_const.mul ((L.v_smooth.mul (regularVariation_d_smooth μ i L.s_smooth)).sub
      (L.s_smooth.mul (regularVariation_d_smooth μ i L.v_smooth))))

theorem regularVariationFlux_eq (Λ J:ℝ)(i:Fin 2){p:OrbitPlane}(hp:p∈Exterior):
    regularVariationFlux μ F L J i p=
      bulkFlux μ (L.fields (regularTargetBackground F Λ J)) i p:=by
  have B0: B μ (L.fields (regularTargetBackground F Λ J)) i p=
    translationRegularB μ F J i p:=(translation_fields_regular μ F Λ J hp).2.2.2.2 i
  unfold regularVariationFlux regularVariationC1 regularVariationC2 bulkFlux flux1 flux2 flux3 C1 C2 T
  rw [B0,polarWeightedDp_eq μ F L.vRad i hp]
  simp only [RegularVariation.fields,regularTargetBackground,RegularVariation.v]
  ring

theorem regularVariationFlux_axis (J:ℝ){p:OrbitPlane}(hy:Real.sin p.2=0)
    (hS:L.s p=2*L.P p):
    regularVariationFlux μ F L J 1 p=0:=by
  have hρ:F.rho p=0:=by simp [RegularTrialFields.rho,hy]
  have v0:L.v p=0:=by simp [RegularVariation.v,hy]
  have hvs:d μ 1 L.v p=Real.cos p.2*L.vRad p:=by
    change d μ 1 (fun q=>Real.sin q.2*L.vRad q) p=_
    have H:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=Real.contDiff_sin.comp contDiff_snd
    rw [d_product μ 1 (H.differentiable (by simp) p) (L.vRad_smooth.differentiable (by simp) p),
      hy,zero_mul,add_zero,d1]
    change orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p*L.vRad p=_
    rw [show orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2 from sineCoord_first 1 1 p]
  unfold regularVariationFlux polarWeightedDp
  simp only [Fin.isValue,one_ne_zero,ite_false,hy,zero_mul,zero_add,hρ,mul_zero,add_zero,v0,hvs,hS]
  ring

theorem nativeVariationFlux_horizon (S:Space)(Q:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hs:L.s (x,y)=0):
    regularVariationFlux S.μ (nativeRegularFields S Q) L Q.J 0 (x,y)=
      (1/2:ℝ)*L.v (x,y)*d S.μ 0 L.s (x,y):=by
  let G:=nativeRegularFields S Q
  have hx0:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  have hρ:G.rho (x,y)=0:=by simp [RegularTrialFields.rho,RegularTrialFields.H,hx0]
  have a0:orbD 0 G.a (x,y)=0:=reflected_derivativeX_zero G.a_smooth G.a_reflected hx0
  have w0:orbD 0 G.W (x,y)=0:=reflected_derivativeX_zero G.W_smooth G.W_reflected hx0
  have d0a:d S.μ 0 G.a (x,y)=0:=by rw [d0]; change S.μ⁻¹*orbD 0 G.a (x,y)=0; rw [a0,mul_zero]
  have B0:translationRegularB S.μ G Q.J 0 (x,y)=0:=by
    simp [translationRegularB,translationRegularZ,RegularTrialFields.Bx,w0]
  change regularVariationFlux S.μ G L Q.J 0 (x,y)=_
  unfold regularVariationFlux polarWeightedDp
  simp only [Fin.isValue,ite_true,hρ,zero_mul,mul_zero,zero_add,add_zero,d0a,B0,hs,sub_zero]
  ring

def nativeVariationDiv (S:Space)(Q:GlobalTwist S):OrbitPlane→ℝ:=
  divergence S.μ (regularVariationFlux S.μ (nativeRegularFields S Q) L Q.J)

theorem nativeVariationDiv_continuous (S:Space)(Q:GlobalTwist S):
    Continuous (nativeVariationDiv L S Q):=by
  unfold nativeVariationDiv divergence
  simp only [Fin.sum_univ_two]
  exact (regularVariation_d_smooth S.μ 0
    (regularVariationFlux_smooth S.μ (nativeRegularFields S Q) L Q.J 0)).continuous.add
    (regularVariation_d_smooth S.μ 1
    (regularVariationFlux_smooth S.μ (nativeRegularFields S Q) L Q.J 1)).continuous

theorem nativeVariation_div_energy (S:Space)(Q:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)
    (he:EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p):
    nativeVariationDiv L S Q p=energyDensity S.μ (L.fields (actualTargetBackground S Q)) p:=by
  let G:=nativeRegularFields S Q
  let A:=actualTargetBackground S Q
  let V:=L.fields A
  have ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have ρs:ContDiffAt ℝ ∞ V.ρ p:=G.rho_smooth.contDiffAt
  have ps:ContDiffAt ℝ ∞ V.p p:=G.logAxial_smoothOn.contDiffAt (ho.mem_nhds hp)
  have Ys:ContDiffAt ℝ ∞ V.Y p:=Q.smooth.contDiffAt
  have hρ:0<V.ρ p:=by
    change 0<G.rho p
    rw [nativeRegularFields_rho]
    exact mul_pos (U_pos S hp) (V_pos S hp)
  have H:=bulk_divergence_identity S.μ V hρ (ρs.of_le (by simp)) (ps.of_le (by simp))
    (Ys.of_le (by simp)) (L.P_smooth.contDiffAt.of_le (by simp)) (L.Z_smooth.contDiffAt.of_le (by simp))
    (L.s_smooth.contDiffAt.of_le (by simp)) (L.v_smooth.contDiffAt.of_le (by simp)) he
  rw [←H]
  unfold nativeVariationDiv divergence
  apply Finset.sum_congr rfl
  intro i _
  apply d_local_eq S.μ i
  filter_upwards [ho.mem_nhds hp] with q hq
  rw [regularVariationFlux_eq S.μ G L S.Λ Q.J i hq]
  rw [←actualTargetBackground_eq_regular]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
