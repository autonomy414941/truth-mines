module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterHorizonKomar
import Mathlib.Tactic

/-! # Exact area and oriented angular momentum of the reconstructed nonconfluent model -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)
namespace RotatingCarterModel
variable (H:RotatingCarterModel S P Q)

theorem horizon_area_formula (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0){x:ℝ}(hx:x=0∨x=Real.pi):
    2*Real.pi*areaCoord S x Real.pi=
      4*Real.pi*((H.radius S P Q x)^2+H.model.a^2)/(H.xi S P Q):=by
  have e:=H.horizon_area_length_formula S P Q hD ht hp hJ x hx
  unfold radius
  rw [H.spin_square S P Q]
  field_simp [(H.xi_pos S P Q).ne']
  linear_combination 2*e

theorem constructed_model_invariants (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0):
    S.horizonAreaLeft≠S.horizonAreaRight ∧
    min S.horizonAreaLeft S.horizonAreaRight=H.model.blackHoleArea ∧
    max S.horizonAreaLeft S.horizonAreaRight=H.model.cosmologicalArea ∧
    (if S.horizonAreaLeft<S.horizonAreaRight then H.model.komarAngularMomentum
      else -H.model.komarAngularMomentum)=P.J:=by
  have e0:S.horizonAreaLeft=2*Real.pi*areaCoord S 0 Real.pi:=by
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaLeft areaCoord
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have eπ:S.horizonAreaRight=2*Real.pi*areaCoord S Real.pi Real.pi:=by
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaRight areaCoord
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [H.horizon_area_formula S P Q hD ht hp hJ (Or.inl rfl)] at e0
  rw [H.horizon_area_formula S P Q hD ht hp hJ (Or.inr rfl)] at eπ
  have ab: H.model.blackHoleArea<H.model.cosmologicalArea:=by
    unfold SubextremalKerrDeSitterParams.blackHoleArea SubextremalKerrDeSitterParams.cosmologicalArea
    have rb:0<H.model.r_b:=H.model.r_m_nonneg.trans_lt H.model.r_m_lt_r_b
    have rc:=rb.trans H.model.r_b_lt_r_c
    apply (div_lt_div_iff_of_pos_right (H.xi_pos S P Q)).2
    apply mul_lt_mul_of_pos_left _ (by positivity : 0<4*Real.pi)
    nlinarith [mul_pos (sub_pos.mpr H.model.r_b_lt_r_c) (add_pos rc rb)]
  have j:=H.reconstructed_signed_komar S P Q hD ht hp hJ
  have rd:=Q.radial_endpoint_difference S P ht hp
  have len:=axisLength_positive S 0
  rcases lt_or_gt_of_ne hT with neg|pos
  · have h:Q.radialCoordinate S P Real.pi<Q.radialCoordinate S P 0:=
      sub_neg.mp (rd.symm ▸ mul_neg_of_pos_of_neg len neg)
    have lo:=H.low
    have hi:=H.high
    rw [min_eq_right h.le] at lo
    rw [max_eq_left h.le] at hi
    change H.model.r_b=H.radius S P Q Real.pi at lo
    change H.model.r_c=H.radius S P Q 0 at hi
    rw [←hi] at e0
    rw [←lo] at eπ
    change S.horizonAreaLeft=H.model.cosmologicalArea at e0
    change S.horizonAreaRight=H.model.blackHoleArea at eπ
    rw [e0,eπ]
    have sn:Q.radialSign S P= -1:=ite_eq_right (not_lt_of_ge neg.le)
    rw [sn] at j
    simp [ab.ne',ab.le,not_lt_of_ge ab.le,min_eq_right ab.le,max_eq_left ab.le,j]
  · have h:Q.radialCoordinate S P 0<Q.radialCoordinate S P Real.pi:=
      sub_pos.mp (rd.symm ▸ mul_pos len pos)
    have lo:=H.low
    have hi:=H.high
    rw [min_eq_left h.le] at lo
    rw [max_eq_right h.le] at hi
    change H.model.r_b=H.radius S P Q 0 at lo
    change H.model.r_c=H.radius S P Q Real.pi at hi
    rw [←lo] at e0
    rw [←hi] at eπ
    change S.horizonAreaLeft=H.model.blackHoleArea at e0
    change S.horizonAreaRight=H.model.cosmologicalArea at eπ
    rw [e0,eπ]
    have sn:Q.radialSign S P=1:=ite_eq_left pos
    rw [sn] at j
    simp [ab,ab.ne,min_eq_left ab.le,max_eq_right ab.le,j]

end RotatingCarterModel

theorem classify_nonconfluent_rotating (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0):
    ∃M:SubextremalKerrDeSitterParams,Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M) ∧
      M.Λ=S.Λ ∧ S.horizonAreaLeft≠S.horizonAreaRight ∧
      min S.horizonAreaLeft S.horizonAreaRight=M.blackHoleArea ∧
      max S.horizonAreaLeft S.horizonAreaRight=M.cosmologicalArea ∧
      (if S.horizonAreaLeft<S.horizonAreaRight then M.komarAngularMomentum else -M.komarAngularMomentum)=P.J:=by
  obtain ⟨H⟩:=Q.rotating_carter_model S P hD ht hp hJ hT
  exact ⟨H.model,H.actual_BL_isometry S P Q hD ht hp hJ hT,H.cosmological,
    H.constructed_model_invariants S P Q hD ht hp hJ hT⟩

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
