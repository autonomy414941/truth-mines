/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslationStrict
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Positive Jacobi fields exclude negative constant tests

A positive solution on the open polar interval need not initially be
assumed nonzero at the axes. Regularized reciprocal tests of the
genuine Jacobi residual give the ground-state sign by dominated
convergence, without a boundary division or a spectral axiom.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem sqrt_reg_gt_abs (ε D:ℝ)(hε:0<ε):
    |D|<Real.sqrt (D^2+ε):=by
  have h:0<Real.sqrt (D^2+ε):=Real.sqrt_pos.2 (by positivity)
  have H:=Real.sq_sqrt (show 0≤D^2+ε by positivity)
  by_contra! h'
  have hsq:=(sq_le_sq₀ h.le (abs_nonneg D)).2 h'
  rw [sq_abs,H] at hsq
  linarith

def jacobiReciprocalTest (D:ℝ→ℝ)(ε:ℝ)(y:ℝ):ℝ:=
  2/(Real.sqrt ((D y)^2+ε)+D y)

theorem jacobiReciprocalTest_pos (D:ℝ→ℝ){ε:ℝ}(hε:0<ε)(y:ℝ):
    0<jacobiReciprocalTest D ε y:=by
  unfold jacobiReciprocalTest
  exact div_pos (by norm_num) (by linarith [sqrt_reg_gt_abs ε (D y) hε,neg_abs_le (D y)])

theorem jacobiReciprocalTest_smooth {D:ℝ→ℝ}(ds:ContDiff ℝ ∞ D){ε:ℝ}(hε:0<ε):
    ContDiff ℝ ∞ (jacobiReciprocalTest D ε):=by
  unfold jacobiReciprocalTest
  exact contDiff_const.div ((((ds.pow 2).add contDiff_const).sqrt (fun y=>ne_of_gt (by positivity))).add
    ds) (fun y=>ne_of_gt (by linarith [sqrt_reg_gt_abs ε (D y) hε,neg_abs_le (D y)]))

theorem jacobiReciprocalTest_product_bound {D:ℝ→ℝ}{ε:ℝ}(hε:0<ε){y:ℝ}(hy:0≤D y):
    0≤D y*jacobiReciprocalTest D ε y∧D y*jacobiReciprocalTest D ε y≤1:=by
  refine ⟨mul_nonneg hy (jacobiReciprocalTest_pos D hε y).le,?_⟩
  have H:=sqrt_reg_gt_abs ε (D y) hε
  rw [abs_of_nonneg hy] at H
  unfold jacobiReciprocalTest
  rw [←mul_div_assoc,div_le_one (by linarith)]
  linarith

theorem jacobiReciprocalTest_derivative_product_nonpos {D:ℝ→ℝ}(ds:ContDiff ℝ ∞ D)
    {ε:ℝ}(hε:0<ε){y:ℝ}(hy:0≤D y):
    deriv D y*deriv (jacobiReciprocalTest D ε) y≤0:=by
  let s:=Real.sqrt ((D y)^2+ε)
  have hs:0<s:=Real.sqrt_pos.2 (by positivity)
  have hd:HasDerivAt D (deriv D y) y:=(ds.differentiable (by simp) y).hasDerivAt
  have hbase:=((hd.pow 2).add_const ε)
  have hroot:HasDerivAt (fun t=>Real.sqrt ((D t)^2+ε)) (D y*deriv D y/s) y:=by
    have HH:=(Real.hasDerivAt_sqrt (show (D y)^2+ε≠0 by positivity)).comp y hbase
    have HH':HasDerivAt (fun t=>Real.sqrt ((D t)^2+ε)) (1/(2*s)*(2*D y*deriv D y)) y:=by
      simpa [s,Function.comp_def] using HH
    convert HH' using 1
    field_simp [hs.ne']
  have denpos:0<s+D y:=add_pos_of_pos_of_nonneg hs hy
  have Hd:= (hasDerivAt_const y (2:ℝ)).div (hroot.add hd) denpos.ne'
  change HasDerivAt (jacobiReciprocalTest D ε) ((0*(s+D y)-2*(D y*deriv D y/s+deriv D y))/(s+D y)^2) y at Hd
  rw [Hd.deriv]
  have M:deriv D y*(0*(s+D y)-2*(D y*deriv D y/s+deriv D y))/(s+D y)^2=
      -(2*(D y/s+1)*(deriv D y)^2)/(s+D y)^2:=by
    ring
  rw [←mul_div_assoc,M]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem positiveJacobi_constantIndex_nonneg (S:Space)(x:ℝ){D:ℝ→ℝ}
    (ds:ContDiff ℝ ∞ D)(hD:∀y∈Ioo (0:ℝ) Real.pi,0<D y)
    (hker:∀y∈Icc (0:ℝ) Real.pi,graphJacobiResidual S x D y=0):
    0≤horizonGraphIndex S x (fun _=>1):=by
  let W:=graphJacobiWeight S x
  let Q:=graphJacobiPotential S x
  have Wc:Continuous W:=(graphJacobiWeight_smooth S x).continuous
  have Qc:Continuous Q:=(graphJacobiPotential_smooth S x).continuous
  have Dnn:∀y∈Icc (0:ℝ) Real.pi,0≤D y:=by
    have C:∀y∈closure (Ioo (0:ℝ) Real.pi),0≤D y:=
      closure_minimal (show Ioo (0:ℝ) Real.pi⊆D ⁻¹' Ici 0 from fun y hy=>(hD y hy).le)
        (isClosed_Ici.preimage ds.continuous)
    rwa [closure_Ioo Real.pi_pos.ne] at C
  have Wnn(y:ℝ)(hy:y∈Icc (0:ℝ) Real.pi):0≤W y:=by
    change 0≤S.V (x,y)*Real.exp (S.a (x,y))
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
      (vProfile_pos S (x,y)).le) (Real.exp_pos _).le
  have Iε(ε:ℝ)(hε:0<ε):
      0≤∫y in (0:ℝ)..Real.pi,Q y*(D y*jacobiReciprocalTest D ε y):=by
    let e:=jacobiReciprocalTest D ε
    have es:ContDiff ℝ ∞ e:=jacobiReciprocalTest_smooth ds hε
    have J:=graphJacobiBilinear_eq_residual S x ds es
    have Z:(∫y in (0:ℝ)..Real.pi,graphJacobiResidual S x D y*e y)=0:=by
      calc _=∫y in (0:ℝ)..Real.pi,(0:ℝ):=by
            apply intervalIntegral.integral_congr
            intro y hy
            change graphJacobiResidual S x D y*e y=0
            rw [hker y (by simpa [uIcc_of_le Real.pi_pos.le] using hy),zero_mul]
        _=0:=intervalIntegral.integral_zero
    rw [Z] at J
    have i1:IntervalIntegrable (fun y=>W y*deriv D y*deriv e y) volume 0 Real.pi:=
      ((Wc.mul (contDiff_infty_iff_deriv.mp ds).2.continuous).mul
        (contDiff_infty_iff_deriv.mp es).2.continuous).intervalIntegrable _ _
    have i2:IntervalIntegrable (fun y=>Q y*D y*e y) volume 0 Real.pi:=
      ((Qc.mul ds.continuous).mul es.continuous).intervalIntegrable _ _
    unfold graphJacobiBilinear at J
    change (∫y in (0:ℝ)..Real.pi,W y*deriv D y*deriv e y+Q y*D y*e y)=0 at J
    rw [intervalIntegral.integral_add i1 i2] at J
    have N:(∫y in (0:ℝ)..Real.pi,W y*deriv D y*deriv e y)≤0:=by
      have N':0≤∫y in (0:ℝ)..Real.pi,-(W y*deriv D y*deriv e y):=by
        apply intervalIntegral.integral_nonneg Real.pi_pos.le
        intro y hy
        rw [mul_assoc]
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Wnn y hy)
          (jacobiReciprocalTest_derivative_product_nonpos ds hε (Dnn y hy)))
      rwa [intervalIntegral.integral_neg,neg_nonneg] at N'
    have E:(∫y in (0:ℝ)..Real.pi,Q y*(D y*e y))=
      ∫y in (0:ℝ)..Real.pi,Q y*D y*e y:=by simp_rw [mul_assoc]
    change 0≤∫y in (0:ℝ)..Real.pi,Q y*(D y*e y)
    rw [E]
    linarith
  let ε:=fun n:ℕ=>1/((n:ℝ)+1)
  have εpos(n:ℕ):0<ε n:=by dsimp [ε];positivity
  have εlim:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have E:Tendsto (fun n:ℕ=>∫y in (0:ℝ)..Real.pi,Q y*(D y*jacobiReciprocalTest D (ε n) y))
    atTop (𝓝 (∫y in (0:ℝ)..Real.pi,Q y)):=by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y=>‖Q y‖)
      ?_ ?_ (Qc.norm.intervalIntegrable _ _) ?_
    · exact Eventually.of_forall fun n=>(Qc.mul (ds.continuous.mul
        (jacobiReciprocalTest_smooth ds (εpos n)).continuous)).aestronglyMeasurable
    · exact Eventually.of_forall fun n=>ae_of_all _ fun y hy=>by
        rw [uIoc_of_le Real.pi_pos.le] at hy
        have H:=jacobiReciprocalTest_product_bound (εpos n) (Dnn y (Ioc_subset_Icc_self hy))
        rw [norm_mul,Real.norm_eq_abs (D y*jacobiReciprocalTest D (ε n) y),abs_of_nonneg H.1]
        exact mul_le_of_le_one_right (norm_nonneg _) H.2
    · filter_upwards [(volume : Measure ℝ).ae_ne Real.pi] with y hyπ hy
      rw [uIoc_of_le Real.pi_pos.le] at hy
      have hy':y∈Ioo (0:ℝ) Real.pi:=⟨hy.1,lt_of_le_of_ne hy.2 hyπ⟩
      have pos:=hD y hy'
      have T:Tendsto (fun n:ℕ=>Real.sqrt ((D y)^2+ε n)) atTop (𝓝 (D y)):=by
        have K:=Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.add εlim : Tendsto (fun n:ℕ=>(D y)^2+ε n) atTop (𝓝 ((D y)^2+0)))
        simpa [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_pos pos] using K
      have K:Tendsto (fun n:ℕ=>2/(Real.sqrt ((D y)^2+ε n)+D y)) atTop (𝓝 (2/(D y+D y))):=
        tendsto_const_nhds.div (T.add tendsto_const_nhds) (show D y+D y≠0 by positivity)
      have H:Tendsto (fun n:ℕ=>Q y*(D y*jacobiReciprocalTest D (ε n) y)) atTop
          (𝓝 (Q y*(D y*(2/(D y+D y))))) :=tendsto_const_nhds.mul (tendsto_const_nhds.mul K)
      have R:Q y*(D y*(2/(D y+D y)))=Q y:=by field_simp [pos.ne'];ring
      rwa [R] at H
  rw [graphIndex_constant_test]
  exact ge_of_tendsto' E (fun n=>Iε (ε n) (εpos n))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
