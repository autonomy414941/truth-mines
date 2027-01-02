module

public import TruthMines.Results.KerrDeSitterUniqueness.CanonicalModelFlux
import Mathlib.Tactic

/-! # Existence of a canonical model at every strictly interior spin
and ordered nonzero horizon flux ratio

The proof is an intermediate-value argument in the actual radial
quartic, followed by the genuine four-dimensional realization. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
namespace TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux

def spinCurve(q x:ℝ):ℝ:=spinScalar x (negativeRootRatio q x)

theorem spinCurve_contOn {q:ℝ}(q0:0<q)(q1:q<1):
    ContinuousOn (spinCurve q) (Icc (xmin q) 1):=by
  let z:=negativeRootRatio q
  let D:=Icc (xmin q) (1:ℝ)
  let p:=fun x=>prodWeight x (z x)
  let B:=fun x=>quadWeight x (z x)
  let m:=fun x=>massWeight x (z x)
  let t:=fun x=>scaleT x (z x)
  have cz:Continuous z:=curve_cont q
  have cp:Continuous p:=by unfold p prodWeight;fun_prop
  have cb:Continuous B:=by unfold B quadWeight;fun_prop
  have cm:Continuous m:=by unfold m massWeight;fun_prop
  have p0:∀ x∈D,0≤p x:=fun x hx=>
    prodWeight_nonneg ((xmin_spec q0 q1).1.le.trans hx.1) (ratio_spec q0 q1 hx).1
  have bp:∀ x∈D,0<B x:=fun x hx=>
    quadWeight_pos ((xmin_spec q0 q1).1.le.trans hx.1) (ratio_spec q0 q1 hx).1
  have ct:ContinuousOn t D:=by
    change ContinuousOn (fun x=>2/(B x+Real.sqrt ((B x)^2+4*p x))) D
    apply continuousOn_const.div
    · exact (cb.continuousOn.add (Real.continuous_sqrt.comp_continuousOn
        ((cb.pow 2).continuousOn.add (continuousOn_const.mul cp.continuousOn))))
    · intro x hx
      exact (add_pos_of_pos_of_nonneg (bp x hx) (Real.sqrt_nonneg _)).ne'
  have ep:∀ x∈D,0<t x:=fun x hx=>scale_pos ((xmin_spec q0 q1).1.le.trans hx.1)
    (ratio_spec q0 q1 hx).1
  change ContinuousOn (fun x=>(3/2)*(t x)^2*m x*Real.sqrt (t x*p x)/(1+(t x)^2*p x)^2) D
  apply ContinuousOn.div
  · exact ((continuousOn_const.mul (ct.pow 2)).mul cm.continuousOn).mul
      (Real.continuous_sqrt.comp_continuousOn (ct.mul cp.continuousOn))
  · exact (continuousOn_const.add ((ct.pow 2).mul cp.continuousOn)).pow 2
  · intro x hx
    exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (p0 x hx))))

theorem canonical_positive_parameter_exists (Λ J q:ℝ)(hΛ:0<Λ)(hJ:0<J)
    (hMax:Λ*J<(1/4:ℝ)*Real.sqrt (2*Real.sqrt 3-3))(q0:0<q)(q1:q<1):
    ∃M:SubextremalKerrDeSitterParams,M.Λ=Λ∧M.komarAngularMomentum=J∧
      rootFluxRatio (M.r_b/M.r_c) (M.r_m/M.r_c)=q:=by
  let f:=spinCurve q
  let a:=xmin q
  have ha:a<1:=(xmin_spec q0 q1).2.1
  have left:f a=0:=by unfold f a spinCurve;rw [ratio_at_min q0 q1,spin_at_zero]
  have right:f 1=(1/4:ℝ)*Real.sqrt (2*Real.sqrt 3-3):=by
    unfold f spinCurve;rw [ratio_at_one q1,spin_at_triple]
  have hj:Λ*J∈Icc (f a) (f 1):=by rw [left,right];exact ⟨(mul_pos hΛ hJ).le,hMax.le⟩
  obtain ⟨x,hx,eq⟩:=intermediate_value_Icc ha.le (spinCurve_contOn q0 q1) hj
  change f x=Λ*J at eq
  have xi:x∈Ioo a 1:=by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · intro h
      rw [←h,left] at eq
      exact (mul_pos hΛ hJ).ne' eq.symm
    · intro h
      rw [h,right] at eq
      exact hMax.ne eq.symm
  let z:=negativeRootRatio q x
  have hz:0≤z:=(ratio_spec q0 q1 hx).1
  have hzx:z<x:=ratio_lt q0 q1 ⟨hx.1,xi.2⟩
  let M:=parameterModel Λ x z hΛ hz hzx xi.2
  have spin:=model_spin Λ x z hΛ hz hzx xi.2
  have e:Λ*M.komarAngularMomentum=Λ*J:=spin.trans eq
  have r0:radiusC Λ x z≠0:=(radius_pos hΛ (hz.trans hzx.le) hz).ne'
  have rb:M.r_b/M.r_c=x:=by change x*radiusC Λ x z/radiusC Λ x z=x;field_simp [r0]
  have rm:M.r_m/M.r_c=z:=by change z*radiusC Λ x z/radiusC Λ x z=z;field_simp [r0]
  refine ⟨M,rfl,mul_left_cancel₀ hΛ.ne' e,?_⟩
  rw [rb,rm]
  exact fixed_ratio q0 q1 ⟨hx.1,xi.2⟩

/-- Change only the sign of rotation, preserving all radial roots. -/
def reverseSpin(M:SubextremalKerrDeSitterParams):SubextremalKerrDeSitterParams where
  Λ:=M.Λ
  M:=M.M
  a:= -M.a
  r_m:=M.r_m
  r_b:=M.r_b
  r_c:=M.r_c
  Λ_pos:=M.Λ_pos
  M_pos:=M.M_pos
  r_m_nonneg:=M.r_m_nonneg
  r_m_lt_r_b:=M.r_m_lt_r_b
  r_b_lt_r_c:=M.r_b_lt_r_c
  root_m:=by simpa [kdsDeltaRScalar] using M.root_m
  root_b:=by simpa [kdsDeltaRScalar] using M.root_b
  root_c:=by simpa [kdsDeltaRScalar] using M.root_c

theorem reverse_spin(M:SubextremalKerrDeSitterParams):
    (reverseSpin M).komarAngularMomentum= -M.komarAngularMomentum:=by
  unfold SubextremalKerrDeSitterParams.komarAngularMomentum kdsXiScalar reverseSpin
  simp [mul_neg,neg_div]

theorem canonical_parameter_exists (Λ J q:ℝ)(hΛ:0<Λ)(hJ:J≠0)
    (hMax:Λ*|J| <(1/4:ℝ)*Real.sqrt (2*Real.sqrt 3-3))(q0:0<q)(q1:q<1):
    ∃M:SubextremalKerrDeSitterParams,M.Λ=Λ∧M.komarAngularMomentum=J∧
      rootFluxRatio (M.r_b/M.r_c) (M.r_m/M.r_c)=q:=by
  obtain ⟨M,l,s,r⟩:=canonical_positive_parameter_exists Λ |J| q hΛ (abs_pos.mpr hJ) hMax q0 q1
  rcases lt_or_gt_of_ne hJ with neg|pos
  · refine ⟨reverseSpin M,l,?_,r⟩
    rw [reverse_spin,s,abs_of_neg neg,neg_neg]
  · exact ⟨M,l,s.trans (abs_of_pos pos),r⟩

theorem canonical_ordered_flux_model (Λ J q:ℝ)(hΛ:0<Λ)(hJ:J≠0)
    (hMax:Λ*|J| <(1/4:ℝ)*Real.sqrt (2*Real.sqrt 3-3))(q0:0<q)(q1:q<1):
    ∃S:Space,∃M:SubextremalKerrDeSitterParams,
      S.Λ=Λ∧actualRatio S=q∧
      (∀ x∈Ioo 0 Real.pi,S.komarAngularMomentumSlice x=J)∧
      Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M):=by
  obtain ⟨M,l,s,r⟩:=canonical_parameter_exists Λ J q hΛ hJ hMax q0 q1
  obtain ⟨C⟩:=radialClock_exists M
  obtain ⟨D⟩:=ModelRealization.Kerr.angleClock_exists M
  let h:=ModelRealization.Kerr.model_einstein M C D
  let S:=ModelRealization.Kerr.realized M C D h
  refine ⟨S,M,l,?_,?_,⟨ModelRealization.Kerr.equivariantIsometry M C D h⟩⟩
  · exact (CanonicalFlux.Kerr.actual_model_ratio M C D).trans r
  · intro x hx
    exact (ModelRealization.Kerr.komar M C D h hx).trans s

end TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux
