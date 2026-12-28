module

public import TruthMines.Results.KerrDeSitterUniqueness.CanonicalFluxExistence
import Mathlib.Tactic

/-! # Confluent model curve and zero-spin endpoint

The intermediate-value argument stays on the genuine Kerr--Nariai
parameter interval; the ultracold value is used only as a real endpoint.
The realization theorems then supply actual Einstein metrics and Komar
charges. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
namespace TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux

def ultracoldP : ℝ := Real.sqrt (2*Real.sqrt 3-3)
def nariaiSpinCurve(s:ℝ):ℝ:=3*s*(1-s^2)/(3-s^2)^2

theorem ultracoldP_spec:
    0<ultracoldP ∧ ultracoldP^2=2*Real.sqrt 3-3 ∧ ultracoldP^2<1 ∧
      (ultracoldP^2)^2+6*ultracoldP^2=3:=by
  have sq:(Real.sqrt 3)^2=3:=Real.sq_sqrt (by norm_num)
  have ps:0≤Real.sqrt 3:=Real.sqrt_nonneg _
  have x:3/2<Real.sqrt 3:=by nlinarith
  have y:Real.sqrt 3<2:=by nlinarith
  have h:0<2*Real.sqrt 3-3:=by linarith
  refine ⟨Real.sqrt_pos.mpr h,Real.sq_sqrt h.le,?_,?_⟩
  · unfold ultracoldP
    rw [Real.sq_sqrt h.le]
    linarith
  · unfold ultracoldP
    rw [Real.sq_sqrt h.le]
    nlinarith

theorem nariaiSpinCurve_contOn:
    ContinuousOn nariaiSpinCurve (Icc 0 ultracoldP):=by
  unfold nariaiSpinCurve
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro s hs
    have h: s^2≤ultracoldP^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (add_nonneg hs.1 ultracoldP_spec.1.le)]
    exact pow_ne_zero 2 (by linarith [ultracoldP_spec.2.2.1])

theorem nariaiSpinCurve_zero:nariaiSpinCurve 0=0:=by norm_num [nariaiSpinCurve]

theorem nariaiSpinCurve_endpoint:nariaiSpinCurve ultracoldP=ultracoldP/4:=by
  have d:3-ultracoldP^2≠0:=by linarith [ultracoldP_spec.2.2.1]
  have h:(3-ultracoldP^2)^2=12*(1-ultracoldP^2):=by
    linarith [show (3-ultracoldP^2)^2=(ultracoldP^2)^2-6*ultracoldP^2+9 by ring,
      ultracoldP_spec.2.2.2]
  unfold nariaiSpinCurve
  field_simp [d]
  rw [h]
  ring

theorem canonical_nariai_parameter_exists (Λ J:ℝ)(hΛ:0<Λ)(hJ:0≤J)
    (hMax:Λ*J<(1/4:ℝ)*ultracoldP):
    ∃Q:KerrNariaiParams,Q.Λ=Λ ∧ Q.komarAngularMomentum=J:=by
  have hj:Λ*J∈Icc (nariaiSpinCurve 0) (nariaiSpinCurve ultracoldP):=by
    rw [nariaiSpinCurve_zero,nariaiSpinCurve_endpoint]
    exact ⟨mul_nonneg hΛ.le hJ,by linarith⟩
  obtain ⟨s,hs,e⟩:=intermediate_value_Icc ultracoldP_spec.1.le nariaiSpinCurve_contOn hj
  have hlt:s<ultracoldP:=by
    refine lt_of_le_of_ne hs.2 ?_
    intro e'
    rw [e',nariaiSpinCurve_endpoint] at e
    linarith
  have sq:s^2<ultracoldP^2:=by
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos_of_nonneg_of_pos hs.1 ultracoldP_spec.1)]
  let Q:KerrNariaiParams:=⟨Λ,s,hΛ,hs.1,ultracoldP_spec.2.1 ▸ sq⟩
  refine ⟨Q,rfl,mul_left_cancel₀ hΛ.ne' ?_⟩
  change Λ*(3*s*(1-s^2)/(Λ*(3-s^2)^2))=Λ*J
  have d:3-s^2≠0:=by linarith [ultracoldP_spec.2.2.1]
  rw [←e]
  unfold nariaiSpinCurve
  field_simp [hΛ.ne',d]

theorem canonical_equal_flux_model (Λ J:ℝ)(hΛ:0<Λ)(hJ:0≤J)
    (hMax:Λ*J<(1/4:ℝ)*ultracoldP):
    ∃S:Space,∃Q:KerrNariaiParams,S.Λ=Λ ∧ actualRatio S=1 ∧
      (∀x∈Ioo 0 Real.pi,S.komarAngularMomentumSlice x=J) ∧
      Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q):=by
  obtain ⟨Q,l,j⟩:=canonical_nariai_parameter_exists Λ J hΛ hJ hMax
  obtain ⟨C⟩:=ModelRealization.Nariai.angleClock_exists Q
  let h:=ModelRealization.Nariai.model_einstein Q C
  exact ⟨ModelRealization.Nariai.realized Q C h,Q,l,CanonicalFlux.Nariai.actual_model_ratio Q C,
    fun x hx=>(ModelRealization.Nariai.komar Q C h hx).trans j,
    ⟨ModelRealization.Nariai.equivariantIsometry Q C h⟩⟩

theorem canonical_zero_parameter_exists (Λ q:ℝ)(hΛ:0<Λ)(q0:0<q)(q1:q<1):
    ∃ M:SubextremalKerrDeSitterParams, M.Λ=Λ ∧ M.komarAngularMomentum=0 ∧
      rootFluxRatio (M.r_b/M.r_c) (M.r_m/M.r_c)=q:=by
  let x:=xmin q
  have xp:0<x:=(xmin_spec q0 q1).1
  have hx:x<1:=(xmin_spec q0 q1).2.1
  let M:=parameterModel Λ x 0 hΛ (le_refl 0) xp hx
  have e:=model_spin Λ x 0 hΛ (le_refl 0) xp hx
  rw [spin_at_zero] at e
  have ez:Λ*M.komarAngularMomentum=Λ*0:=by simpa only [mul_zero] using e
  refine ⟨M,rfl,mul_left_cancel₀ hΛ.ne' ez,?_⟩
  have r0:radiusC Λ x 0≠0:=(radius_pos hΛ xp.le (le_refl 0)).ne'
  have rb:M.r_b/M.r_c=x:=by change x*radiusC Λ x 0/radiusC Λ x 0=x;field_simp [r0]
  have rm:M.r_m/M.r_c=0:=by change 0*radiusC Λ x 0/radiusC Λ x 0=0;simp
  rw [rb,rm]
  have er:=fixed_ratio q0 q1 ⟨le_refl x,hx⟩
  change rootFluxRatio (xmin q) (negativeRootRatio q (xmin q))=q at er
  rw [ratio_at_min q0 q1] at er
  exact er

end TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux
