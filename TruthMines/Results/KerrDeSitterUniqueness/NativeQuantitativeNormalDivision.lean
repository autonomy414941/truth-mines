/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeLocalHolder
public import TruthMines.Core.Analysis.HolderSpaces.AffineAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The finite-order normal derivative quotient in an actual signed
Euclidean chart. The literal integral of the second normal derivative
along a contraction has the expected loss of two derivatives. The
probability average preserves genuine Hölder jets, and a fixed local
cutoff reduces local jet bounds to the bounded Hölder estimate. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n m:ℕ}

private def divisionIntervalMeasure:Measure ℝ:=volume.restrict (Icc 0 1)

private instance:IsProbabilityMeasure divisionIntervalMeasure where
  measure_univ:=by rw [divisionIntervalMeasure,Measure.restrict_apply_univ,Real.volume_Icc];norm_num

def divisionClamp (t:ℝ):ℝ:=min 1 (max 0 t)

private theorem divisionClamp_nonneg(t:ℝ):0≤divisionClamp t:=
  le_min zero_le_one (le_max_left _ _)

private theorem divisionClamp_le_one(t:ℝ):divisionClamp t≤1:=min_le_left _ _

private theorem divisionClamp_eq(t:ℝ)(ht:t∈Icc (0:ℝ) 1):divisionClamp t=t:=by
  rw [divisionClamp,max_eq_right ht.1,min_eq_right ht.2]

/-- The actual linear normal-coordinate contraction. Its clipping is
irrelevant on the integration interval. -/
def normalDivisionScale(i:Fin n)(t:ℝ):Euclidean n→L[ℝ]Euclidean n:=
  ContinuousLinearMap.id ℝ (Euclidean n)+(divisionClamp t-1)•
    ((EuclideanSpace.proj i).smulRight (stdBasis i))

theorem normalDivisionScale_apply (i:Fin n)(t:ℝ)(z:Euclidean n):
    normalDivisionScale i t z=z+(divisionClamp t-1)•(z i•stdBasis i):=by
  rfl

private theorem normalDivisionScale_continuous(i:Fin n):
    Continuous (normalDivisionScale i):=by
  have h:Continuous divisionClamp:=continuous_const.min (continuous_const.max continuous_id)
  exact continuous_const.add ((h.sub continuous_const).smul continuous_const)

private theorem normalDivisionScale_coord(i j:Fin n)(t:ℝ)(z:Euclidean n):
    normalDivisionScale i t z j=if j=i then divisionClamp t*z i else z j:=by
  rw [normalDivisionScale_apply]
  by_cases he:j=i
  · subst j
    simp [stdBasis]
    ring
  · simp [stdBasis,he]

private theorem normalDivisionScale_norm_le(i:Fin n)(t:ℝ):‖normalDivisionScale i t‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  have H:‖normalDivisionScale i t z‖^2≤‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro j _
    rw [normalDivisionScale_coord]
    by_cases he:j=i
    · subst j
      simp only [Real.norm_eq_abs,sq_abs]
      have hc:divisionClamp t^2≤1:=by
        rw [pow_two]
        exact (mul_le_mul (divisionClamp_le_one t) (divisionClamp_le_one t)
          (divisionClamp_nonneg t) zero_le_one).trans_eq (one_mul _)
      calc
        (divisionClamp t*z i)^2=divisionClamp t^2*(z i)^2:=by ring
        _≤1*(z i)^2:=mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _=(z i)^2:=one_mul _
    · simp [he]
  rw [one_mul]
  nlinarith [norm_nonneg (normalDivisionScale i t z),norm_nonneg z]

private theorem normalDivisionScale_center(i:Fin n)(t:ℝ)(c:Euclidean n)(hc:c i=0):
    normalDivisionScale i t c=c:=by
  rw [normalDivisionScale_apply,hc,zero_smul,smul_zero,add_zero]

private theorem normalDivisionScale_mem(i:Fin n)(t:ℝ)(c z:Euclidean n)(hc:c i=0)
    {R:ℝ}(hz:z∈closedBall c R):normalDivisionScale i t z∈closedBall c R:=by
  rw [mem_closedBall,dist_eq_norm,←normalDivisionScale_center i t c hc,←map_sub]
  calc
    _≤‖normalDivisionScale i t‖*‖z-c‖:=(normalDivisionScale i t).le_opNorm _
    _≤1*‖z-c‖:=mul_le_mul_of_nonneg_right (normalDivisionScale_norm_le i t) (norm_nonneg _)
    _≤R:=by rw [one_mul,←dist_eq_norm];exact mem_closedBall.mp hz

private def doubleDirectional {α:ℝ≥0}(i:Fin n):
    BoundedHolder (Euclidean n) ℝ (m+2) α →L[ℝ] BoundedHolder (Euclidean n) ℝ m α:=
  (BoundedHolder.directionalCLM (stdBasis i)).comp (BoundedHolder.directionalCLM (stdBasis i))

private theorem doubleDirectional_apply {α:ℝ≥0}(i:Fin n)
    (u:BoundedHolder (Euclidean n) ℝ (m+2) α)(z:Euclidean n):
    doubleDirectional i u z=partialDeriv i (partialDeriv i u) z:=by
  rw [doubleDirectional,ContinuousLinearMap.comp_apply,BoundedHolder.directionalCLM_apply]
  have h:(BoundedHolder.directionalCLM (stdBasis i) u:Euclidean n→ℝ)=partialDeriv i u:=
    funext (BoundedHolder.directionalCLM_apply (stdBasis i) u)
  rw [h]
  rfl

private theorem doubleDirectional_norm_le {α:ℝ≥0}(i:Fin n):
    ‖(doubleDirectional (m:=m) (α:=α) i)‖≤1:=by
  unfold doubleDirectional
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _≤‖stdBasis i‖*‖stdBasis i‖:=mul_le_mul
      (BoundedHolder.norm_directionalCLM_le (stdBasis i))
      (BoundedHolder.norm_directionalCLM_le (stdBasis i)) (norm_nonneg _) (norm_nonneg _)
    _=1:=by rw [norm_stdBasis,one_mul]

/-- A bounded Hölder representative of precisely the FTC normal
average; all jet norms have the order loss two and a constant
independent of the function and of the tangential position. -/
@[no_expose] def normalDerivativeAverage {α:ℝ≥0}(i:Fin n)(hα:0<α)(hα₁:α≤1)
    (u:BoundedHolder (Euclidean n) ℝ (m+2) α):BoundedHolder (Euclidean n) ℝ m α:=
  affineAverageHolder (E:=Euclidean n) (F:=Euclidean n) (G:=ℝ)
    (b:=fun _:ℝ=>0) divisionIntervalMeasure (normalDivisionScale_continuous i) continuous_const (normalDivisionScale_norm_le i) hα hα₁ (doubleDirectional i u)

theorem normalDerivativeAverage_norm_le {α:ℝ≥0}(i:Fin n)(hα:0<α)(hα₁:α≤1)
    (u:BoundedHolder (Euclidean n) ℝ (m+2) α):
    ‖normalDerivativeAverage i hα hα₁ u‖≤2*‖u‖:=by
  let D:BoundedHolder (Euclidean n) ℝ (m+2) α →L[ℝ] BoundedHolder (Euclidean n) ℝ m α:=
    doubleDirectional i
  have hD:‖D‖≤1:=doubleDirectional_norm_le (m:=m) (α:=α) i
  have hDu:‖D u‖≤‖u‖:=by
    calc
      _≤‖D‖*‖u‖:=D.le_opNorm u
      _≤1*‖u‖:=mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      _=‖u‖:=one_mul _
  calc
    ‖normalDerivativeAverage i hα hα₁ u‖≤2*‖D u‖:=
      norm_affineAverageHolder_le divisionIntervalMeasure (normalDivisionScale_continuous i)
        (b:=fun _ :ℝ=>0) continuous_const (normalDivisionScale_norm_le i) hα hα₁ (D u)
    _≤2*‖u‖:=mul_le_mul_of_nonneg_left hDu (by norm_num)

theorem normalDerivativeAverage_integral {α:ℝ≥0}(i:Fin n)(hα:0<α)(hα₁:α≤1)
    (u:BoundedHolder (Euclidean n) ℝ (m+2) α)(z:Euclidean n):
    normalDerivativeAverage i hα hα₁ u z=
      ∫t in (0:ℝ)..1,partialDeriv i (partialDeriv i u) (normalDivisionScale i t z):=by
  rw [normalDerivativeAverage,affineAverageHolder_apply,divisionIntervalMeasure,
    intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  change doubleDirectional i u (normalDivisionScale i t z+0)=_
  rw [add_zero,doubleDirectional_apply]

private theorem normalDivisionScale_path(i:Fin n)(z:Euclidean n)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
    normalDivisionScale i t z=(z-z i•stdBasis i)+t•(z i•stdBasis i):=by
  rw [normalDivisionScale_apply,divisionClamp_eq _ ht,sub_smul,one_smul]
  abel

/-- The exact fundamental-theorem identity, including the plane
where the normal coordinate vanishes. -/
theorem normalDerivativeAverage_factor {α:ℝ≥0}(i:Fin n)(hα:0<α)(hα₁:α≤1)
    (u:BoundedHolder (Euclidean n) ℝ (m+2) α)(z:Euclidean n):
    partialDeriv i u z-partialDeriv i u (normalDivisionScale i 0 z)=
      z i*normalDerivativeAverage i hα hα₁ u z:=by
  let f:=BoundedHolder.directionalCLM (stdBasis i) u
  have hF:(f:Euclidean n→ℝ)=partialDeriv i u:=funext (BoundedHolder.directionalCLM_apply _ _)
  have hdiff:Differentiable ℝ (f:Euclidean n→ℝ):=f.contDiff.differentiable (by simp)
  let γ:ℝ→Euclidean n:=fun t=>(z-z i•stdBasis i)+t•(z i•stdBasis i)
  have hDer:∀t∈uIcc (0:ℝ) 1,
      HasDerivAt (fun s=>f (γ s)) (z i*partialDeriv i (partialDeriv i u) (γ t)) t:=by
    intro t _
    have hΓ:HasDerivAt γ (z i•stdBasis i) t:=
      by simpa only [γ,one_smul] using ((hasDerivAt_id' t).smul_const (z i•stdBasis i)).const_add (z-z i•stdBasis i)
    have H:HasDerivAt (fun s=>f (γ s))
        (fderiv ℝ (f:Euclidean n→ℝ) (γ t) (z i•stdBasis i)) t:=
      (hdiff _).hasFDerivAt.comp_hasDerivAt t hΓ
    rw [map_smul,smul_eq_mul] at H
    simpa only [hF,partialDeriv] using H
  have hC:Continuous (fun t=>z i*partialDeriv i (partialDeriv i u) (γ t)):=by
    have hB:Continuous (partialDeriv i (partialDeriv i u)):=
      (show (doubleDirectional i u:Euclidean n→ℝ)=partialDeriv i (partialDeriv i u) from
        funext (doubleDirectional_apply i u)) ▸ (doubleDirectional i u).contDiff.continuous
    exact continuous_const.mul (hB.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hDer (hC.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul,hF] at H
  have hγ₀:γ 0=normalDivisionScale i 0 z:=(normalDivisionScale_path i z 0 (by simp)).symm
  have hγ₁:γ 1=z:=by dsimp [γ];simp
  rw [hγ₀,hγ₁] at H
  rw [normalDerivativeAverage_integral,←H]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change partialDeriv i (partialDeriv i u) (γ t)=partialDeriv i (partialDeriv i u) (normalDivisionScale i t z)
  rw [normalDivisionScale_path i z t ht]

/-- The local finite-order form of normal division. The inputs are
actual local jets and the actual zero normal derivative on the
central hyperplane, not a hypothesis on a quotient. Its uniform
norm ceiling is chosen before the original local field. -/
theorem exists_local_normalDerivativeQuotient_uniform {α H:ℝ≥0}(hα:0<α)(hα₁:α≤1)
    (i:Fin n){R B:ℝ}(hR:0<R)(c:Euclidean n)(hc:c i=0)(hB:0≤B):
    ∃N≥0,∀u:Euclidean n→ℝ,ContDiffOn ℝ (m+2:ℕ) u (ball c (2*R))→
      (∀j≤m+2,∀z∈closedBall c (3*R/2),‖iteratedFDeriv ℝ j u z‖≤B)→
      HolderOnWith H α (iteratedFDeriv ℝ (m+2) u) (closedBall c (3*R/2))→
      (∀z∈closedBall c R,z i=0→partialDeriv i u z=0)→
      ∃G:BoundedHolder (Euclidean n) ℝ m α,‖G‖≤N∧
        (∀z∈closedBall c R,partialDeriv i u z=z i*G z)∧
        (∀z∈closedBall c R,G z=∫t in (0:ℝ)..1,
          partialDeriv i (partialDeriv i u) (normalDivisionScale i t z)):=by
  obtain ⟨M,hM,HM⟩:=exists_local_boundedHolder_representative_uniform (k:=m+2) (H:=H) hα₁ hR c hB
  refine ⟨2*M,by positivity,?_⟩
  intro u hu hb hH hz0
  obtain ⟨A,hA,hAnorm⟩:=HM u hu hb hH
  let G:=normalDerivativeAverage i hα hα₁ A
  have hEq(z:Euclidean n)(hz:z∈ball c (5*R/4)):
      (A:Euclidean n→ℝ)=ᶠ[𝓝 z]u:=by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hA (ball_subset_closedBall hw)
  have hD(z:Euclidean n)(hz:z∈closedBall c R):
      partialDeriv i A z=partialDeriv i u z:=by
    unfold partialDeriv
    rw [(hEq z (closedBall_subset_ball (by linarith) hz)).fderiv_eq]
  have hDD(z:Euclidean n)(hz:z∈closedBall c R):
      partialDeriv i (partialDeriv i A) z=partialDeriv i (partialDeriv i u) z:=by
    have E:partialDeriv i (A:Euclidean n→ℝ)=ᶠ[𝓝 z]partialDeriv i u:=by
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith: R<5*R/4) hz)] with w hw
      unfold partialDeriv
      rw [(hEq w hw).fderiv_eq]
    change fderiv ℝ (partialDeriv i A) z (stdBasis i)=fderiv ℝ (partialDeriv i u) z (stdBasis i)
    rw [E.fderiv_eq]
  refine ⟨G,(normalDerivativeAverage_norm_le i hα hα₁ A).trans (by gcongr),?_,?_⟩
  · intro z hz
    have hZ:=normalDivisionScale_mem i 0 c z hc hz
    have hZi:normalDivisionScale i 0 z i=0:=by
      rw [normalDivisionScale_coord,ite_eq_left rfl];simp [divisionClamp]
    have H:=normalDerivativeAverage_factor i hα hα₁ A z
    rw [hD z hz,hD _ hZ,hz0 _ hZ hZi,sub_zero] at H
    exact H
  · intro z hz
    rw [show G z=normalDerivativeAverage i hα hα₁ A z from rfl,normalDerivativeAverage_integral]
    apply intervalIntegral.integral_congr
    intro t _
    exact hDD _ (normalDivisionScale_mem i t c z hc hz)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
