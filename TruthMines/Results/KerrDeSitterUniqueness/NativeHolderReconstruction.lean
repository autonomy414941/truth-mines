/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAuxiliaryElimination
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAffineFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBaseZero
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularSpaceReconstruction
import Mathlib.Tactic

/-! # Reconstruction from the actual Holder branch

Once the four finite-Hölder profiles have their genuine smooth
representatives, the zero bordered residual yields all literal reduced
Einstein equations, both axis conditions and the corner-regular complex
constraint. The existing off-shell reconstruction gives a frozen
spacetime with the prescribed charges and area. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α

def smoothRegularFields (u:Fin 4→X)(hs:∀i,ContDiff ℝ ∞ (u i:OrbitPlane→ℝ)):
    RegularTrialFields where
  r:=u 0
  a:=u 1
  b:=u 2
  W:=u 3
  r_smooth:=hs 0
  a_smooth:=hs 1
  b_smooth:=hs 2
  W_smooth:=hs 3
  r_reflected:=evenPeriodic_reflected (u 0)
  a_reflected:=evenPeriodic_reflected (u 1)
  b_reflected:=evenPeriodic_reflected (u 2)
  W_reflected:=evenPeriodic_reflected (u 3)

theorem holderZero_reconstruct_chart (hα:0<α)(ha:α≤1)(Λ J:ℝ)(hΛ:0<Λ)(r₀:X)
    (u:Fin 4→X){k:ℝ}(hk:0<k)(area:ℝ)
    (hs:∀i,ContDiff ℝ ∞ (u i:OrbitPlane→ℝ))
    (hR:holderRegularResidual hα ha Λ J (u,k)=0)
    (hB:holderBoundaryRows ha r₀ (u,area)=0)
    (hQ:∀p∈closedOrbitRect2,
      (⟨u 0,u 1,u 2,u 3⟩:FiniteRegularTrialFields m α).regularConstraint k⁻¹ J p=0):
    ∃ S:Space,S.μ=k⁻¹∧S.Λ=Λ∧
      S.u₀=(fun p=>Real.exp (u 0 p-u 1 p))∧S.v₀=(fun p=>Real.exp (u 1 p))∧
      S.a=(u 2:OrbitPlane→ℝ)∧
      (∀x∈Ioo (0:ℝ) Real.pi,S.komarAngularMomentumSlice x=J)∧
      S.horizonAreaLeft=area∧
      S.horizonAreaRight=holderHorizonArea ha Real.pi (u 1) (u 2)∧
      ∃ T:GlobalTwist S,T.J=J∧nativeHolderFields (n:=m+2) ha S T=u:=by
  let F:=smoothRegularFields u hs
  let A:FiniteRegularTrialFields m α:=⟨u 0,u 1,u 2,u 3⟩
  have row(p:OrbitPlane)(hp:p∈Exterior)(i:Fin 4):A.finiteRegularTrialRow k⁻¹ Λ J i p=0:=by
    have H:=holderRegularResidual_eval_finite hα ha u k⁻¹ Λ J hp i
    rw [inv_inv,hR] at H
    exact H.symm
  have r(p:OrbitPlane)(hp:p∈Exterior):
      routhianELk k⁻¹ Λ F.rho F.conformalLogField F.routhianTargetLog p=0:=by
    change routhianELk k⁻¹ Λ A.rho A.conformalLogField A.routhianTargetLog p=0
    rw [(A.finite_routhian_rows hα ha k⁻¹ Λ J hp).1,row p hp 0]
    ring
  have a(p:OrbitPlane)(hp:p∈Exterior):
      routhianELu k⁻¹ Λ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p=0:=by
    change routhianELu k⁻¹ Λ A.rho A.conformalLogField A.routhianTargetLog (A.twist J) p=0
    rw [(A.finite_routhian_rows hα ha k⁻¹ Λ J hp).2.1,row p hp 1]
    ring
  have y(p:OrbitPlane)(hp:p∈Exterior):
      routhianELY k⁻¹ F.rho F.routhianTargetLog (F.twist J) p=0:=by
    change routhianELY k⁻¹ A.rho A.routhianTargetLog (A.twist J) p=0
    rw [(A.finite_routhian_rows hα ha k⁻¹ Λ J hp).2.2.1,row p hp 3]
    ring
  have c(p:OrbitPlane)(hp:p∈Exterior):
      routhianConstraintC k⁻¹ Λ F.conformalLogField F.routhianTargetLog (F.twist J) p=0:=by
    change routhianConstraintC k⁻¹ Λ A.conformalLogField A.routhianTargetLog (A.twist J) p=0
    rw [(A.finite_routhian_rows hα ha k⁻¹ Λ J hp).2.2.2,row p hp 2,row p hp 1]
    ring
  have north:F.a (Real.pi/2,0)-F.b (Real.pi/2,0)=0:=by
    have e:=congrFun hB 0
    change evenEval (Real.pi/2,0) (u 1-u 2)=0 at e
    simpa [F,smoothRegularFields,EvenPeriodic2.sub_apply] using e
  have south:F.a (Real.pi/2,Real.pi)-F.b (Real.pi/2,Real.pi)=0:=by
    have e:=congrFun hB 1
    change evenEval (Real.pi/2,Real.pi) (u 1-u 2)=0 at e
    simpa [F,smoothRegularFields,EvenPeriodic2.sub_apply] using e
  have left:holderHorizonArea ha 0 (u 1) (u 2)=area:=by
    have e:=congrFun hB 3
    change holderHorizonArea ha 0 (u 1) (u 2)-area=0 at e
    exact sub_eq_zero.mp e
  obtain ⟨S,hμ,hΛ',hU,hV,hA,hdx,hdy,hJ,hL,hR'⟩:=
    F.reconstruct_space k⁻¹ Λ J (inv_pos.mpr hk) hΛ r a y c hQ north south
  refine ⟨S,hμ,hΛ',hU,hV,hA,hJ,?_,?_,?_⟩
  · rw [←left,holderHorizonArea_apply]
    exact hL
  · rw [holderHorizonArea_apply]
    exact hR'


  · obtain ⟨T⟩:=globalTwist_exists S
    have mid:Real.pi/2∈Ioo (0:ℝ) Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    have hTJ:T.J=J:=(T.komar _ mid).symm.trans (hJ _ mid)
    refine ⟨T,hTJ,?_⟩
    have hUl:S.U=F.lapse:=by
      funext p
      change Real.sin p.1*S.u₀ p=Real.sin p.1*Real.exp (F.r p-F.a p)
      rw [hU]
    have hVl:S.V=F.axial:=by
      funext p
      change Real.sin p.2*S.v₀ p=Real.sin p.2*Real.exp (F.a p)
      rw [hV]
    have hD:=F.reconstruction_dual k⁻¹ J (inv_pos.mpr hk) S.drag S.drag_smooth hdx hdy
    have hdY(p:OrbitPlane)(hp:p∈Exterior):orbD 1 T.Y p=orbD 1 (F.twist J) p:=by
      have H:orbD 1 (F.twist J) p=-(k⁻¹⁻¹*(F.axial p^3/F.lapse p))*orbD 0 S.drag p:=
        (hD p hp).2
      rw [twist_dy_eq S T hp,hμ]
      unfold weight
      rw [hUl,hVl,←H]
    have hY(p:OrbitPlane)(hp:p∈Exterior):T.Y p=F.twist J p:=by
      let g:ℝ→ℝ:=fun t=>T.Y (p.1,t)-F.twist J (p.1,t)
      have gd(t:ℝ):HasDerivAt g
          (orbD 1 T.Y (p.1,t)-orbD 1 (F.twist J) (p.1,t)) t:=
        (sliceY_hasDeriv T.smooth p.1 t).sub (sliceY_hasDeriv (F.twist_smooth J) p.1 t)
      have gz:EqOn (deriv g) 0 (Ioo (0:ℝ) Real.pi):=by
        intro t ht
        rw [(gd t).deriv,hdY (p.1,t) ⟨hp.1,ht⟩,sub_self]
        rfl
      obtain ⟨K,hK⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
        (convex_Ioo (0:ℝ) Real.pi).isPreconnected
        (fun t _=>(gd t).differentiableAt.differentiableWithinAt) gz
      have hKc:EqOn g (fun _=>K) (Icc (0:ℝ) Real.pi):=by
        apply (show EqOn g (fun _=>K) (Ioo (0:ℝ) Real.pi) from hK).of_subset_closure
          (fun t _=>(gd t).continuousAt.continuousWithinAt)
          continuousOn_const Ioo_subset_Icc_self
        rw [closure_Ioo Real.pi_pos.ne]
      have g0:g 0=0:=by
        unfold g
        rw [T.axisLeft,hTJ]
        simp [RegularTrialFields.twist,referenceTwist]
        ring
      have K0:K=0:=(hKc (show (0:ℝ)∈Icc (0:ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)).symm.trans g0
      have e:=hK p.2 hp.2
      rw [K0] at e
      exact sub_eq_zero.mp e
    funext i
    apply sub_eq_zero.mp
    apply zero_of_exterior
    intro p hp
    rw [EvenPeriodic2.sub_apply]
    obtain ⟨hr,ha0,hb0,hw⟩:=nativeHolderFields_values (n:=m+2) ha S T p
    fin_cases i
    · change nativeHolderFields (n:=m+2) ha S T 0 p-u 0 p=0
      rw [hr]
      change Real.log (S.u₀ p)+Real.log (S.v₀ p)-u 0 p=0
      rw [hU,hV,Real.log_exp,Real.log_exp]
      change u 0 p-u 1 p+u 1 p-u 0 p=0
      ring
    · change nativeHolderFields (n:=m+2) ha S T 1 p-u 1 p=0
      rw [ha0]
      change Real.log (S.v₀ p)-u 1 p=0
      rw [hV,Real.log_exp]
      change u 1 p-u 1 p=0
      ring
    · change nativeHolderFields (n:=m+2) ha S T 2 p-u 2 p=0
      rw [hb0]
      change S.a p-u 2 p=0
      rw [hA]
      change u 2 p-u 2 p=0
      ring
    · change nativeHolderFields (n:=m+2) ha S T 3 p-u 3 p=0
      rw [hw]
      have H:=congrFun (nativeRegularFields_twist S T) p
      rw [hTJ,hY p hp] at H
      change referenceTwist J p+Real.sin p.2^4*(nativeRegularFields S T).W p=
        referenceTwist J p+Real.sin p.2^4*(u 3 p) at H
      have hW:=mul_left_cancel₀ (pow_ne_zero 4 (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne')
        (add_left_cancel H)
      exact sub_eq_zero.mpr hW

/-- The original reconstruction statement is the projection of the
actual chart-preserving reconstruction. -/
theorem holderZero_reconstruct (hα:0<α)(ha:α≤1)(Λ J:ℝ)(hΛ:0<Λ)(r₀:X)
    (u:Fin 4→X){k:ℝ}(hk:0<k)(area:ℝ)
    (hs:∀i,ContDiff ℝ ∞ (u i:OrbitPlane→ℝ))
    (hR:holderRegularResidual hα ha Λ J (u,k)=0)
    (hB:holderBoundaryRows ha r₀ (u,area)=0)
    (hQ:∀p∈closedOrbitRect2,
      (⟨u 0,u 1,u 2,u 3⟩:FiniteRegularTrialFields m α).regularConstraint k⁻¹ J p=0):
    ∃ S:Space,S.μ=k⁻¹∧S.Λ=Λ∧
      S.u₀=(fun p=>Real.exp (u 0 p-u 1 p))∧S.v₀=(fun p=>Real.exp (u 1 p))∧
      S.a=(u 2:OrbitPlane→ℝ)∧
      (∀x∈Ioo (0:ℝ) Real.pi,S.komarAngularMomentumSlice x=J)∧
      S.horizonAreaLeft=area∧
      S.horizonAreaRight=holderHorizonArea ha Real.pi (u 1) (u 2):=by
  obtain ⟨S,hμ,hΛ',hU,hV,hA,hJ,hL,hR,_⟩:=
    holderZero_reconstruct_chart hα ha Λ J hΛ r₀ u hk area hs hR hB hQ
  exact ⟨S,hμ,hΛ',hU,hV,hA,hJ,hL,hR⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
