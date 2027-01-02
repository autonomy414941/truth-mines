/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonRadialEquation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialEuclidean
import Mathlib.Tactic

/-! # The actual nonsingular three-dimensional twist equation

The cylindrical divergence identified from the physical vacuum
equations is the actual Euclidean scalar conductivity divergence.
The coefficients and solution are smooth across the radial axis;
continuity gives the field equation there, and the canonical scalar
strong unique continuation theorem applies to the genuine lift.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def horizonCylinder3 (S:Space):Set E₃:=radialSplit ⁻¹' horizonCylinder S

theorem horizonCylinder3_open (S:Space):IsOpen (horizonCylinder3 S):=
  (horizonCylinder_open S).preimage radialSplit.continuous

theorem horizonCylinder3_convex (S:Space):Convex ℝ (horizonCylinder3 S):=by
  have H:horizonCylinder (E:=E₂) S=Metric.ball (0:E₂) (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi:=by
    ext p
    simp [horizonCylinder,Metric.mem_ball,dist_zero_right]
  unfold horizonCylinder3
  rw [H]
  exact ((convex_ball _ _).prod (convex_Ioo _ _)).linear_preimage radialSplit.toLinearMap

theorem horizonCylinder3_mem (S:Space)(z:E₃):
    z∈horizonCylinder3 S ↔ ‖radialProj z‖<S.μ*Real.pi ∧ z 2∈Ioo (0:ℝ) Real.pi:=Iff.rfl

def horizonConductivity3 (S:Space)(right:Bool):E₃→ℝ:=lift3 (horizonConductivity S right)

def horizonTwist3 (S:Space)(Q:GlobalTwist S)(right:Bool):E₃→ℝ:=lift3 (horizonTwist S Q right)

theorem horizonConductivity3_smoothOn (S:Space)(right:Bool):
    ContDiffOn ℝ ∞ (horizonConductivity3 S right) (horizonCylinder3 S):=by
  have E:horizonConductivity3 S right=(horizonConductivityLift (E:=E₂) S right)∘radialSplit:=rfl
  rw [E]
  apply (horizonConductivityLift_smoothOn (E:=E₂) S right).comp
    radialSplit.contDiff.contDiffOn
  exact fun _ hp=>hp

theorem horizonConductivity3_pos (S:Space)(right:Bool){z:E₃}(hz:z∈horizonCylinder3 S):
    0<horizonConductivity3 S right z:=horizonConductivityLift_pos S right (p:=radialSplit z) hz

theorem horizonTwist3_smooth (S:Space)(Q:GlobalTwist S)(right:Bool):
    ContDiff ℝ ∞ (horizonTwist3 S Q right):=
  lift3_smooth (horizonTwist_smooth S Q right) (horizonTwist_even S Q right)

theorem horizonConductivity3_equation_away (S:Space)(Q:GlobalTwist S)(right:Bool)
    {z:E₃}(hz:z∈horizonCylinder3 S)(ha:radialProj z≠0):
    conductivityDiv (horizonConductivity3 S right) (horizonTwist3 S Q right) z=0:=by
  let a:=horizonConductivity S right
  let u:=horizonTwist S Q right
  let p:=radialPoint z
  have H:‖radialProj z‖<S.μ*Real.pi∧z 2∈Ioo (0:ℝ) Real.pi:=(horizonCylinder3_mem S z).mp hz
  have hx:p.1∈Ioo 0 (S.μ*Real.pi):=⟨norm_pos_iff.mpr ha,H.1⟩
  have hy:p.2∈Ioo (0:ℝ) Real.pi:=H.2
  obtain ⟨g,gs,ge,gfac⟩:=even_normal_derivative_quotient (horizonTwist_smooth S Q right)
    (horizonTwist_even S Q right)
  let b:=fun q=>a q*g q
  let c:=fun q=>a q*orbD 1 u q
  have bs:ContDiffAt ℝ ∞ b p:=(horizonConductivityProfile_smoothAt S right hy).mul gs.contDiffAt
  have cs:ContDiffAt ℝ ∞ c p:=(horizonConductivityProfile_smoothAt S right hy).mul
    (orbD_smooth (horizonTwist_smooth S Q right) 1).contDiffAt
  have rd:DifferentiableAt ℝ radialPoint z:=(radialPoint_hasFDerivAt ha).differentiableAt
  have b3:DifferentiableAt ℝ (lift3 b) z:=(bs.differentiableAt (by simp)).comp z rd
  have c3:DifferentiableAt ℝ (lift3 c) z:=(cs.differentiableAt (by simp)).comp z rd
  have flux(i:Fin 3){w:E₃}(hw:radialProj w≠0):
      horizonConductivity3 S right w*partialDeriv i (horizonTwist3 S Q right) w=
      if i=2 then lift3 c w else w i*lift3 b w:=by
    have D:=lift3_partial hw ((horizonTwist_smooth S Q right).differentiable (by simp) _) i
    change lift3 a w*partialDeriv i (lift3 u) w=_
    rw [D]
    by_cases hi:i=2
    · rw [ite_eq_left hi,ite_eq_left hi]
      rfl
    · rw [ite_eq_right hi,ite_eq_right hi,gfac (radialPoint w)]
      change a (radialPoint w)*(w i/‖radialProj w‖*(‖radialProj w‖*g (radialPoint w)))=
        w i*(a (radialPoint w)*g (radialPoint w))
      field_simp [(norm_pos_iff.mpr hw).ne']
  have near:∀ᶠ w in 𝓝 z,radialProj w≠0:=
    ((isClosed_singleton (X:=E₂) (x:=0)).isOpen_compl.preimage radialProj.continuous).mem_nhds ha
  have h0:(fun w=>horizonConductivity3 S right w*partialDeriv 0 (horizonTwist3 S Q right) w)=ᶠ[𝓝 z]
      fun w=>w 0*lift3 b w:=by
    filter_upwards [near] with w hw
    simpa using flux 0 hw
  have h1:(fun w=>horizonConductivity3 S right w*partialDeriv 1 (horizonTwist3 S Q right) w)=ᶠ[𝓝 z]
      fun w=>w 1*lift3 b w:=by
    filter_upwards [near] with w hw
    simpa using flux 1 hw
  have h2:(fun w=>horizonConductivity3 S right w*partialDeriv 2 (horizonTwist3 S Q right) w)=ᶠ[𝓝 z]
      lift3 c:=by
    filter_upwards [near] with w hw
    simpa using flux 2 hw
  unfold conductivityDiv
  simp only [Fin.sum_univ_three]
  rw [partial_eq_germ 0 h0,partial_eq_germ 1 h1,partial_eq_germ 2 h2,
    partial_coordinate_product 0 0 b3,partial_coordinate_product 1 1 b3,
    lift3_partial ha (bs.differentiableAt (by simp)) 0,
    lift3_partial ha (bs.differentiableAt (by simp)) 1,
    lift3_partial ha (cs.differentiableAt (by simp)) 2]
  have E:=radialFluxEquation S Q right gs gfac hx hy
  change 2*b p+p.1*orbD 0 b p+orbD 1 c p=0 at E
  have R:‖radialProj z‖^2=(z 0)^2+(z 1)^2:=radialNorm_sq z
  simp [stdBasis,lift3]
  -- The remaining equality is the exact weighted radial equation.
  change b p+z 0*(z 0/‖radialProj z‖*orbD 0 b p)+
      (b p+z 1*(z 1/‖radialProj z‖*orbD 0 b p))+orbD 1 c p=0
  change 2*b p+‖radialProj z‖*orbD 0 b p+orbD 1 c p=0 at E
  have r0:‖radialProj z‖≠0:=(norm_pos_iff.mpr ha).ne'
  field_simp [r0]
  linear_combination ‖radialProj z‖*E - orbD 0 b p*R

theorem horizonConductivity3_equation (S:Space)(Q:GlobalTwist S)(right:Bool)
    {z:E₃}(hz:z∈horizonCylinder3 S):
    conductivityDiv (horizonConductivity3 S right) (horizonTwist3 S Q right) z=0:=by
  by_cases ha:radialProj z=0
  · let U:=horizonCylinder3 S
    let a:=horizonConductivity3 S right
    let u:=horizonTwist3 S Q right
    let D:=conductivityDiv a u
    have ho:IsOpen U:=horizonCylinder3_open S
    have AS:ContDiffOn ℝ ∞ a U:=horizonConductivity3_smoothOn S right
    have US:ContDiff ℝ ∞ u:=horizonTwist3_smooth S Q right
    have fs:∀i:Fin 3,ContDiffOn ℝ ∞ (fun z=>a z*partialDeriv i u z) U:=fun i=>
      AS.mul (((US.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).contDiffOn)
    have H:ContinuousOn D U:=by
      unfold D conductivityDiv partialDeriv
      apply continuousOn_finsetSum
      intro i _
      exact (((fs i).fderiv_of_isOpen ho (m:=∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    let path:ℝ→E₃:=fun t=>z+t•stdBasis (0:Fin 3)
    have pathc:Continuous path:=continuous_const.add (continuous_id.smul continuous_const)
    have path0:path 0=z:=by simp [path]
    have T:Tendsto path (𝓝[>] (0:ℝ)) (𝓝 z):=by
      rw [←path0]
      exact pathc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrad:∀t>0,radialProj (path t)≠0:=by
      intro t ht hp
      have A:=(radialAxis_zero_iff z).mp ha
      have B:=((radialAxis_zero_iff (path t)).mp hp).1
      change (path t) 0=0 at B
      simp [path,A.1,stdBasis] at B
      linarith
    have E:∀ᶠ t in 𝓝[>] (0:ℝ),D (path t)=0:=by
      filter_upwards [T.eventually (ho.mem_nhds hz),self_mem_nhdsWithin] with t ht ht0
      exact horizonConductivity3_equation_away S Q right ht (hrad t ht0)
    have T0:Tendsto (D∘path) (𝓝[>] (0:ℝ)) (𝓝 (D z)):=
      (H.continuousAt (ho.mem_nhds hz)).tendsto.comp T
    have T1:Tendsto (D∘path) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)):=
      tendsto_const_nhds.congr' (E.mono fun _ h=>h.symm)
    exact tendsto_nhds_unique T0 T1
  · exact horizonConductivity3_equation_away S Q right hz ha

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
