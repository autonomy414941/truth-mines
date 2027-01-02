/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentSignedArea
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationNariaiProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.CanonicalConfluentFlux
import Mathlib.Tactic

/-! # Identification of the actual confluent Kerr–Nariai parameters

The upper critical area is the native Nariai area. Its physical mass
and radius, squared signed angular parameter, xi and radial double-root
coefficient are the genuine values in the frozen native normalization.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels
variable {Λ J : ℝ} (K : FixedSpinAreaLevels Λ J)
local notation "H" => fixedSpinAreaMassSq Λ J

theorem strictSpinCeiling (K : FixedSpinAreaLevels Λ J) :
    Λ*|J|<(1/4:ℝ)*CanonicalFlux.ultracoldP := by
  have h := ColdArea.spinPolynomial_anti
    ⟨le_rfl,ColdArea.criticalArea_mem.2.le⟩
    ⟨K.n_mem.1.le,K.n_mem.2.le⟩ K.n_mem.1
  rw [K.n_eq,ColdArea.spinPolynomial_at_critical] at h
  apply (sq_lt_sq₀ (mul_nonneg K.lambdaPos.le (abs_nonneg _))
    (mul_nonneg (by norm_num) CanonicalFlux.ultracoldP_spec.1.le)).mp
  rw [mul_pow,sq_abs,mul_pow,CanonicalFlux.ultracoldP_spec.2.1]
  unfold ColdArea.peakSpinSquared at h
  linarith

theorem nariai_parameter_exists (K : FixedSpinAreaLevels Λ J) : ∃ Q : KerrNariaiParams,Q.Λ=Λ ∧ Q.komarAngularMomentum=|J| :=
  CanonicalFlux.canonical_nariai_parameter_exists Λ |J| K.lambdaPos (abs_nonneg _) K.strictSpinCeiling

theorem nariai_parameter_pos (K : FixedSpinAreaLevels Λ J) (Q : KerrNariaiParams) (hj:Q.komarAngularMomentum=|J|) :
    0<Q.s_p := by
  refine lt_of_le_of_ne Q.s_p_nonneg ?_
  intro h
  have e:=hj
  simp [KerrNariaiParams.komarAngularMomentum,←h] at e
  exact K.spinNe (abs_eq_zero.mp e.symm)

theorem nariai_upper_area (Q : KerrNariaiParams) (hl:Q.Λ=Λ)
    (hj:Q.komarAngularMomentum=|J|) :
    K.n=3*(1-Q.s_p^2)/(Λ*(3-Q.s_p^2)) := by
  let p:=Q.s_p
  let z:=3*(1-p^2)/(3-p^2)
  have hp:=K.nariai_parameter_pos Q hj
  have hp1 := Nariai.spinSq_lt_one Q
  have hd : 0<3-p^2 := by linarith
  have hz0 : 0<z := div_pos (mul_pos (by norm_num) (sub_pos.mpr hp1)) hd
  have hz1 : z<1 := by
    apply (div_lt_iff₀ hd).2
    nlinarith [sq_pos_of_pos hp]
  have hcrit : ColdArea.criticalArea<z := by
    apply (lt_div_iff₀ hd).2
    have h := Q.sub_ultracold
    have e : 0<(2*sqrt 3-3-p^2)*(3+sqrt 3) :=
      mul_pos (sub_pos.mpr h) (by positivity)
    unfold ColdArea.criticalArea
    nlinarith only [e,sq_sqrt (by norm_num:0≤(3:ℝ))]
  have hJ : Λ*|J|=3*p*(1-p^2)/(3-p^2)^2 := by
    rw [←hj]
    unfold KerrNariaiParams.komarAngularMomentum
    rw [hl]
    change Λ*(3*p*(1-p^2)/(Λ*(3-p^2)^2))=_
    field_simp [K.lambdaPos.ne',hd.ne']
  have hJ2 : (Λ*J)^2=(3*p*(1-p^2)/(3-p^2)^2)^2 := by
    calc
      _=(Λ*|J|)^2 := by rw [mul_pow,mul_pow,sq_abs]
      _=_ := congrArg (fun x:ℝ=>x^2) hJ
  have hzEq : ColdArea.spinPolynomial z=4*(Λ*J)^2 := by
    rw [hJ2]
    unfold ColdArea.spinPolynomial z
    field_simp [hd.ne']
    ring
  have e : Λ*K.n=z := ColdArea.spinPolynomial_anti.injOn
    ⟨K.n_mem.1.le,K.n_mem.2.le⟩ ⟨hcrit.le,hz1.le⟩ (K.n_eq.trans hzEq.symm)
  apply mul_left_cancel₀ K.lambdaPos.ne'
  rw [e]
  change 3*(1-p^2)/(3-p^2)=Λ*(3*(1-p^2)/(Λ*(3-p^2)))
  field_simp [K.lambdaPos.ne',hd.ne']

namespace MassBranches.SeparationInverse
variable {K} {B:K.MassBranches} (S:B.SeparationInverse)

theorem signedMidpoint_zero_pos : 0<S.signedMidpoint 0 := by
  have h := S.signedInner_pos B.signedDomain_zero
  have h' := S.signedInner_lt_leftmost B.signedDomain_zero
  simpa using h.trans h'

theorem signedMidpoint_zero_radius :
    S.signedMidpoint 0=fixedSpinRadius Λ (sqrt (H K.n)) K.n := by
  simp [signedMidpoint,S.signedLevel_zero,MassBranches.blackRadius,MassBranches.cosmRadius,
    B.endpoint_n_black,B.endpoint_n_cosm]

theorem signed_zero_factor_coefficient :
    (Λ/3)*(S.signedMidpoint 0-S.signedInner 0)*(3*S.signedMidpoint 0+S.signedInner 0)=
      6*(Λ/3)*(S.signedMidpoint 0)^2+(Λ/3)*(S.signedAngular 0)^2-1 := by
  let s:=S.signedMidpoint 0
  have h0:=S.signed_quartic_factor B.signedDomain_zero s
  have h1:=S.signed_quartic_factor B.signedDomain_zero (s+1)
  have h2:=S.signed_quartic_factor B.signedDomain_zero (s-1)
  unfold kdsDeltaRScalar at h0 h1 h2
  change (Λ/3)*(s-S.signedInner 0)*(3*s+S.signedInner 0)=
      6*(Λ/3)*s^2+(Λ/3)*(S.signedAngular 0)^2-1
  linear_combination (h1+h2-2*h0)/2

theorem nariai_match (Q : KerrNariaiParams) (hl:Q.Λ=Λ) (hj:Q.komarAngularMomentum=|J|) :
    S.signedMidpoint 0=sqrt (Nariai.radiusSq Q) ∧
    (S.signedAngular 0)^2=Q.s_p^2*Nariai.radiusSq Q ∧
    kdsXiScalar Λ (S.signedAngular 0)=Nariai.xi Q ∧
    (Λ/3)*(S.signedMidpoint 0-S.signedInner 0)*(3*S.signedMidpoint 0+S.signedInner 0)=
      Nariai.factorB Q := by
  let p:=Q.s_p
  let r:=sqrt (Nariai.radiusSq Q)
  let m:=r*(3+p^2)/(3-p^2)^2
  have hp:=K.nariai_parameter_pos Q hj
  have hp1 : p^2<1 := Nariai.spinSq_lt_one Q
  have hΛ:=K.lambdaPos
  have hd : 0<3-p^2 := by linarith
  have hd' : 0<3+p^2 := by positivity
  have hr : 0<r := sqrt_pos.mpr (Nariai.radiusSq_pos Q)
  have hm : 0<m := by unfold m; positivity
  have hR : r^2=3*(1-p^2)/(Λ*(3+p^2)) := by
    unfold r
    rw [sq_sqrt (Nariai.radiusSq_pos Q).le]
    unfold Nariai.radiusSq
    rw [hl]
  have hN : K.n=3*(1-p^2)/(Λ*(3-p^2)) := K.nariai_upper_area Q hl hj
  have hJ : |J|=m*p*r := by
    rw [←hj]
    unfold KerrNariaiParams.komarAngularMomentum
    rw [hl,show m*p*r=p*r^2*(3+p^2)/(3-p^2)^2 by unfold m; ring,hR]
    change 3*p*(1-p^2)/(Λ*(3-p^2)^2)=_
    field_simp [hΛ.ne',hd.ne',hd'.ne']
  have hJ2 : J^2=m^2*(p*r)^2 := by
    calc
      J^2=|J|^2 := (sq_abs J).symm
      _=_ := by rw [hJ]; ring
  have hmass : 2*m*r=K.n*(1-(Λ/3)*K.n) := by
    rw [show 2*m*r=2*r^2*(3+p^2)/(3-p^2)^2 by unfold m; ring,hR,hN]
    field_simp [hΛ.ne',hd.ne',hd'.ne']
    ring
  have harea : r^2=K.n-(1-(Λ/3)*K.n)*(p*r)^2 := by
    rw [mul_pow,hR,hN]
    field_simp [hΛ.ne',hd.ne',hd'.ne']
    ring
  have hH : H K.n=m^2 := by
    unfold fixedSpinAreaMassSq
    rw [hJ2]
    have e1 : K.n*(1-(Λ/3)*K.n)^2/4=m^2*r^2/K.n := by
      apply mul_right_cancel₀ K.n_pos.ne'
      calc
        _=(K.n*(1-(Λ/3)*K.n))^2/4 := by ring
        _=m^2*r^2 := by rw [←hmass]; ring
        _=_ := by field_simp [K.n_pos.ne']
    rw [e1]
    calc
      _=m^2*(r^2+(1-(Λ/3)*K.n)*(p*r)^2)/K.n := by ring
      _=m^2 := by rw [show r^2+(1-(Λ/3)*K.n)*(p*r)^2=K.n by linarith only [harea]]
                  field_simp [K.n_pos.ne']
  have hm0 : sqrt (H K.n)=m := by rw [hH,Real.sqrt_sq hm.le]
  have hs : S.signedMidpoint 0=r := by
    rw [S.signedMidpoint_zero_radius,hm0]
    unfold fixedSpinRadius
    rw [←hmass]
    field_simp [hm.ne']
  have ha : (S.signedAngular 0)^2=p^2*(Nariai.radiusSq Q) := by
    unfold signedAngular signedPhysicalMass fixedSpinAngular
    rw [S.signedLevel_zero,hm0,div_pow,hJ2,mul_pow]
    rw [show r^2=Nariai.radiusSq Q by exact sq_sqrt (Nariai.radiusSq_pos Q).le]
    field_simp [hm.ne']
  have hxi : kdsXiScalar Λ (S.signedAngular 0)=Nariai.xi Q := by
    unfold kdsXiScalar
    rw [ha,Nariai.xi_eq]
    unfold Nariai.radiusSq
    rw [hl]
    change 1+Λ/3*(p^2*(3*(1-p^2)/(Λ*(3+p^2))))=(3-p^2)*(1+p^2)/(3+p^2)
    field_simp [hΛ.ne',hd'.ne']
    ring
  have hB : (Λ/3)*(S.signedMidpoint 0-S.signedInner 0)*(3*S.signedMidpoint 0+S.signedInner 0)
      =Nariai.factorB Q := by
    rw [S.signed_zero_factor_coefficient,hs,ha,hR]
    unfold Nariai.radiusSq Nariai.factorB
    rw [hl]
    change 6*(Λ/3)*(3*(1-p^2)/(Λ*(3+p^2)))+
      Λ/3*(p^2*(3*(1-p^2)/(Λ*(3+p^2))))-1=(3-6*p^2-(p^2)^2)/(3+p^2)
    field_simp [hΛ.ne',hd'.ne']
    ring
  exact ⟨hs,ha,hxi,hB⟩

theorem nariai_match_exists :
    ∃ Q : KerrNariaiParams,Q.Λ=Λ ∧ Q.komarAngularMomentum=|J| ∧
      S.signedMidpoint 0=sqrt (Nariai.radiusSq Q) ∧
      (S.signedAngular 0)^2=Q.s_p^2*Nariai.radiusSq Q ∧
      kdsXiScalar Λ (S.signedAngular 0)=Nariai.xi Q ∧
      (Λ/3)*(S.signedMidpoint 0-S.signedInner 0)*(3*S.signedMidpoint 0+S.signedInner 0)=
        Nariai.factorB Q := by
  obtain ⟨Q,hl,hj⟩:=K.nariai_parameter_exists
  exact ⟨Q,hl,hj,S.nariai_match Q hl hj⟩

end MassBranches.SeparationInverse
end FixedSpinAreaLevels
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
