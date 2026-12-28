module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonSurfaceGravity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # D1: Frozen four-dimensional Einstein hypothesis to reduced data

The twist potential, Komar normalization, Dirichlet Coulomb gauge,
surface gravity, and all six scalar/constraint Einstein equations
are produced from the actual smooth reflected metric. No assertion
of Petrov type D or of the final uniqueness theorem is used. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

theorem native_smooth_conformal (S:Space)(T:GlobalTwist S)(L:GlobalCoulomb S T):
    SmoothTwoHorizonConformalEinstein S.μ S.Λ S.U S.V S.a T.Y L.lam:=by
  let Kx:OrbitPlane→ℝ:=fun p=>Real.sin p.2*jX S p
  have sx:ContDiff ℝ ∞ Kx:=(Real.contDiff_sin.comp contDiff_snd).mul (jX_signed S).smooth
  have sy:ContDiff ℝ ∞ (jY S):=(jY_signed S).smooth
  refine ⟨S.μ_pos.ne',S.Λ_pos,univ,S.u₀,S.v₀,L.profile,Kx,jY S,
    isOpen_univ,subset_univ _,(S.u₀_smooth.of_le (by simp)).contDiffOn,
    (S.v₀_smooth.of_le (by simp)).contDiffOn,(S.a_smooth.of_le (by simp)).contDiffOn,
    (L.profileSmooth.of_le (by simp)).contDiffOn,(sx.of_le (by simp)).contDiffOn,
    (sy.of_le (by simp)).contDiffOn,(T.smooth.of_le (by simp)).contDiffOn,
    (fun p hp=>uProfile_pos S p),(fun p hp=>vProfile_pos S p),
    (fun p hp=>rfl),(fun p hp=>rfl),(fun p hp=>L.factor p),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,S.strut_free_axes⟩
  · intro p hp
    change orbD 0 T.Y p/S.V p^2=Real.sin p.1*Real.sin p.2*Kx p
    rw [twist_regularX S T hp]
    unfold Kx
    ring
  · intro p hp
    exact twist_regularY S T hp
  · intro y _
    exact ⟨reflected_derivativeX_zero S.a_smooth S.a_reflected (by simp),
      reflected_derivativeX_zero S.a_smooth S.a_reflected (by simp)⟩
  · intro x _
    exact ⟨reflected_derivativeY_zero S.a_smooth S.a_reflected (by simp),
      reflected_derivativeY_zero S.a_smooth S.a_reflected (by simp)⟩
  · intro y _
    exact ⟨reflected_derivativeX_zero S.v₀_smooth S.v₀_reflected (by simp),
      reflected_derivativeX_zero S.v₀_smooth S.v₀_reflected (by simp)⟩
  · intro x _
    exact ⟨reflected_derivativeY_zero S.u₀_smooth S.u₀_reflected (by simp),
      reflected_derivativeY_zero S.u₀_smooth S.u₀_reflected (by simp)⟩
  · exact fun p hp=>scalar_V S T hp
  · exact fun p hp=>scalar_U S T hp
  · exact fun p hp=>scalar_Y S T hp
  · exact fun p hp=>scalar_A S T hp
  · exact fun p hp=>virasoro_real S T hp
  · exact fun p hp=>virasoro_imag S T hp
  · exact L.equation

theorem ricci_to_reducedConformalRouthianPackage (S:TwoHorizonStationaryAxisymmetricDeSitterSpacetime4):
    Nonempty (ReducedConformalRouthianPackage S):=by
  obtain ⟨T⟩:=globalTwist_exists S
  obtain ⟨L⟩:=globalCoulomb_exists S T
  let κb:=surfaceGravityProfile S (0,0)
  let κc:=surfaceGravityProfile S (Real.pi,0)
  have kb:0<κb:=surfaceGravityProfile_pos S _
  have kc:0<κc:=surfaceGravityProfile_pos S _
  have Ab:0<S.horizonAreaLeft:=horizonArea_pos S 0
  have Ac:0<S.horizonAreaRight:=horizonArea_pos S Real.pi
  refine ⟨{
    J:=T.J
    κ_b:=κb
    κ_c:=κc
    m_b:=κb*S.horizonAreaLeft/(4*Real.pi)
    m_c:=κc*S.horizonAreaRight/(4*Real.pi)
    Y:=T.Y
    lam:=L.lam
    komar_const:=T.komar
    twist_dy:=?_
    twist_dx:=?_
    twist_axes:=fun x _=>⟨T.axisLeft x,T.axisRight x⟩
    κ_b_pos:=kb
    κ_c_pos:=kc
    m_b_pos:=div_pos (mul_pos kb Ab) (by positivity)
    m_c_pos:=div_pos (mul_pos kc Ac) (by positivity)
    m_b_eq:=rfl
    m_c_eq:=rfl
    smooth_conformal:=native_smooth_conformal S T L
  }⟩
  · intro p hp
    change orbD 1 T.Y p=-(S.μ⁻¹*S.V p^3/S.U p)*orbD 0 S.drag p
    rw [twist_dy_eq S T hp];unfold weight;ring
  · intro p hp
    change S.μ⁻¹*orbD 0 T.Y p=(S.V p^3/S.U p)*orbD 1 S.drag p
    rw [twist_dx_eq S T hp]
    unfold weight
    field_simp [S.μ_pos.ne']

end TruthMines.Results.KerrDeSitterUniqueness
