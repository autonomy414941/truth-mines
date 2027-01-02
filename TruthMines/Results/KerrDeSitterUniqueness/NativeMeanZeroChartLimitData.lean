/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderConstraintSequenceLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderNonlinearPromotion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAreaBranchBounds
import Mathlib.Tactic

/-! A strongly convergent sequence of actual normalized chart
points with positive limiting reciprocal modulus has genuine
smooth limit profiles and all exact scalar, boundary and
regularized constraint identities. The physical area limits
are also retained. No precompactness premise is hidden. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

local notation "X" => EvenPeriodic2 5 (1/2:ℝ≥0)

theorem halfHolderPos : (0:ℝ≥0)<1/2:=by norm_num
theorem halfHolderLtOne : (1/2:ℝ≥0)<1:=by norm_num

/-- Exact area functionals on the normalized chart. -/
def chartArea (x:ℝ): (Fin 4→X)→ℝ:=
  (fun z:X×X=>holderHorizonArea halfHolderLtOne.le x z.1 z.2) ∘
    (fun u:Fin 4→X=>(u 1,u 2))

set_option backward.isDefEq.respectTransparency true in
theorem chartArea_continuous (x:ℝ):Continuous (chartArea x):=by
  have H:Continuous (fun z:X×X=>holderHorizonArea halfHolderLtOne.le x z.1 z.2):=
    (holderHorizonArea_smooth (m:=5) (α:=(1/2:ℝ≥0)) halfHolderLtOne.le x).continuous
  have H1:Continuous (fun u:Fin 4→X=>u 1):=continuous_apply 1
  have H2:Continuous (fun u:Fin 4→X=>u 2):=continuous_apply 2
  have hpair:Continuous (fun u:Fin 4→X=>(u 1,u 2)):=H1.prodMk H2
  unfold chartArea
  exact H.comp hpair

theorem meanZeroHolderChart_areas (S:Space)(T:GlobalTwist S):
    chartArea 0 (meanZeroHolderChart S T).1=S.horizonAreaLeft ∧
      chartArea Real.pi (meanZeroHolderChart S T).1=S.horizonAreaRight:=by
  have H:=nativeHolderArea_eq_areas (n:=5) (α:=(1/2:ℝ≥0)) halfHolderLtOne.le
    (meanZeroNormalize S) (meanZeroTwist S T)
  change chartArea 0 (meanZeroHolderChart S T).1=(meanZeroNormalize S).horizonAreaLeft ∧
      chartArea Real.pi (meanZeroHolderChart S T).1=(meanZeroNormalize S).horizonAreaRight at H
  exact H

theorem meanZeroHolderChart_boundary_zero (S:Space)(T:GlobalTwist S):
    holderBoundaryRows halfHolderLtOne.le (0:X)
      ((meanZeroHolderChart S T).1,chartArea 0 (meanZeroHolderChart S T).1)=0:=by
  let U:Fin 4→X:=(meanZeroHolderChart S T).1
  have H:=nativeHolderBoundaryRows_zero (m:=3) (α:=(1/2:ℝ≥0)) halfHolderLtOne.le
    (meanZeroNormalize S) (meanZeroTwist S T)
  change holderBoundaryRows halfHolderLtOne.le (U 0) (U,(meanZeroNormalize S).horizonAreaLeft)=0 at H
  have hA:chartArea 0 U=(meanZeroNormalize S).horizonAreaLeft:=
    (meanZeroHolderChart_areas S T).1
  rw [←hA] at H
  have hmean:rectangleIntegralCLM (U 0)=0:=meanZeroHolderChart_mean S T
  change holderBoundaryRows halfHolderLtOne.le (0:X) (U,chartArea 0 U)=0
  funext i
  fin_cases i
  · exact congrFun H 0
  · exact congrFun H 1
  · change rectangleIntegralCLM (U 0-0)=0
    rw [sub_zero,hmean]
  · exact congrFun H 3

/-- All literal regular equations and physical area limits at a
strong actual normalized-chart limit, for the fixed charge class. -/
theorem meanZeroHolderChart_limit_data {Λ J:ℝ}
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (hΛ:∀n,(S n).Λ=Λ)(hJ:∀n,(T n).J=J)
    (u:Fin 4→X){k:ℝ}(hk:0<k)
    (hlim:Tendsto (fun n=>meanZeroHolderChart (S n) (T n)) atTop (𝓝 (u,k))):
    holderRegularResidual halfHolderPos halfHolderLtOne.le Λ J (u,k)=0 ∧
    holderBoundaryRows halfHolderLtOne.le (0:X) (u,chartArea 0 u)=0 ∧
    (∀p∈closedOrbitRect2,(chartTrial (m:=3) u).regularConstraint k⁻¹ J p=0) ∧
    (∀i,ContDiff ℝ ∞ (u i:OrbitPlane→ℝ)) ∧
    rectangleIntegralCLM (u 0)=0 ∧
    Tendsto (fun n=>(S n).horizonAreaLeft) atTop (𝓝 (chartArea 0 u)) ∧
    Tendsto (fun n=>(S n).horizonAreaRight) atTop (𝓝 (chartArea Real.pi u)):=by
  let z:=fun n=>meanZeroHolderChart (S n) (T n)
  let un:=fun n=>(z n).1
  let kn:=fun n=>(z n).2
  have hU:Tendsto un atTop (𝓝 u):=continuous_fst.continuousAt.tendsto.comp hlim
  have hK:Tendsto kn atTop (𝓝 k):=continuous_snd.continuousAt.tendsto.comp hlim
  have hRn(n:ℕ):holderRegularResidual halfHolderPos halfHolderLtOne.le Λ J (z n)=0:=by
    have H:=nativeHolderRegularResidual_zero (m:=3) halfHolderPos halfHolderLtOne.le
      (meanZeroNormalize (S n)) (meanZeroTwist (S n) (T n))
    change holderRegularResidual halfHolderPos halfHolderLtOne.le (S n).Λ (T n).J (z n)=0 at H
    rwa [hΛ n,hJ n] at H
  have hR:holderRegularResidual halfHolderPos halfHolderLtOne.le Λ J (u,k)=0:=by
    have H:=(holderRegularResidual_smooth (m:=3) halfHolderPos halfHolderLtOne.le Λ J).continuous.continuousAt.tendsto.comp hlim
    have he:(fun n=>holderRegularResidual halfHolderPos halfHolderLtOne.le Λ J (z n))=fun _=>0:=
      funext hRn
    change Tendsto (fun n=>holderRegularResidual halfHolderPos halfHolderLtOne.le Λ J (z n)) atTop _ at H
    rw [he] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  have hAL:Tendsto (fun n=>chartArea 0 (un n)) atTop (𝓝 (chartArea 0 u)):=
    (chartArea_continuous 0).continuousAt.tendsto.comp hU
  have hAR:Tendsto (fun n=>chartArea Real.pi (un n)) atTop (𝓝 (chartArea Real.pi u)):=
    (chartArea_continuous Real.pi).continuousAt.tendsto.comp hU
  have hB:holderBoundaryRows halfHolderLtOne.le (0:X) (u,chartArea 0 u)=0:=by
    have H:=(holderBoundaryRows_smooth halfHolderLtOne.le (0:X)).continuous.continuousAt.tendsto.comp
      (hU.prodMk_nhds hAL)
    have he:(fun n=>holderBoundaryRows halfHolderLtOne.le (0:X) (un n,chartArea 0 (un n)))=fun _=>0:=
      funext (fun n=>meanZeroHolderChart_boundary_zero (S n) (T n))
    change Tendsto (fun n=>holderBoundaryRows halfHolderLtOne.le (0:X) (un n,chartArea 0 (un n))) atTop _ at H
    rw [he] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  have hQ(p:OrbitPlane)(hp:p∈closedOrbitRect2):(chartTrial (m:=3) u).regularConstraint k⁻¹ J p=0:=by
    have H:=chartConstraint_tendsto (m:=3) un u kn k J hU hK p
    have hzero(n:ℕ):(chartTrial (m:=3) (un n)).regularConstraint (kn n)⁻¹ J p=0:=by
      have G:=nativeChart_constraint_zero (m:=3) halfHolderLtOne.le
        (meanZeroNormalize (S n)) (meanZeroTwist (S n) (T n)) p hp
      change (chartTrial (m:=3) (un n)).regularConstraint (S n).μ (T n).J p=0 at G
      change (chartTrial (m:=3) (un n)).regularConstraint ((S n).μ⁻¹)⁻¹ J p=0
      rw [inv_inv,←hJ n]
      exact G
    rw [show (fun n=>(chartTrial (m:=3) (un n)).regularConstraint (kn n)⁻¹ J p)=fun _=>0
      from funext hzero] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  have hs(i:Fin 4):ContDiff ℝ ∞ (u i:OrbitPlane→ℝ):=
    holderRegularResidual_contDiff_infty (m:=3) halfHolderPos halfHolderLtOne Λ J hk u hR i
  have hmean:rectangleIntegralCLM (u 0)=0:=by
    have H:=congrFun hB 2
    change rectangleIntegralCLM (u 0-0)=0 at H
    rwa [sub_zero] at H
  refine ⟨hR,hB,hQ,hs,hmean,?_,?_⟩
  · have he(n:ℕ):chartArea 0 (un n)=(S n).horizonAreaLeft:=
      (meanZeroHolderChart_areas (S n) (T n)).1
    simpa only [he] using hAL
  · have he(n:ℕ):chartArea Real.pi (un n)=(S n).horizonAreaRight:=
      (meanZeroHolderChart_areas (S n) (T n)).2
    simpa only [he] using hAR

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
