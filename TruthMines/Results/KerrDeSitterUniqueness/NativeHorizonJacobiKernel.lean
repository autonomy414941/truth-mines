/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonTrial
public import TruthMines.Results.KerrDeSitterUniqueness.ColdAreaBranches
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic

/-! # The marginal horizon Jacobi field

The native graph second variation is nonnegative on all smooth tests.
If the optimized positive test is a null direction, polarization and
integration by parts give the actual homogeneous Jacobi equation on
the entire closed meridian. This is the precise marginal case for the
lapse-flow splitting argument. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

def graphJacobiWeight (S:Space)(x y:ℝ):ℝ:=meridianDensity S (x,y)
def graphJacobiPotential (S:Space)(x y:ℝ):ℝ:=
  S.μ⁻¹^2*orbD 0 (orbD 0 (meridianDensity S)) (x,y)
def graphJacobiBilinear (S:Space)(x:ℝ)(d e:ℝ→ℝ):ℝ:=
  ∫y in (0:ℝ)..Real.pi,
    graphJacobiWeight S x y*deriv d y*deriv e y+
    graphJacobiPotential S x y*d y*e y

def graphJacobiResidual (S:Space)(x:ℝ)(d:ℝ→ℝ)(y:ℝ):ℝ:=
  graphJacobiPotential S x y*d y-
    deriv (fun t=>graphJacobiWeight S x t*deriv d t) y

theorem graphJacobiWeight_smooth (S:Space)(x:ℝ):ContDiff ℝ ∞ (graphJacobiWeight S x):=
  (meridianDensity_smooth S).comp (contDiff_const.prodMk contDiff_id)

theorem graphJacobiPotential_smooth (S:Space)(x:ℝ):ContDiff ℝ ∞ (graphJacobiPotential S x):=
  contDiff_const.mul ((orbD_smooth (orbD_smooth (meridianDensity_smooth S) 0) 0).comp
    (contDiff_const.prodMk contDiff_id))

theorem graphJacobiWeight_poles (S:Space)(x:ℝ):
    graphJacobiWeight S x 0=0∧graphJacobiWeight S x Real.pi=0:=by
  simp [graphJacobiWeight,meridianDensity,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]

theorem graphJacobiResidual_smooth (S:Space)(x:ℝ){d:ℝ→ℝ}(ds:ContDiff ℝ ∞ d):
    ContDiff ℝ ∞ (graphJacobiResidual S x d):=
  ((graphJacobiPotential_smooth S x).mul ds).sub
    (contDiff_infty_iff_deriv.mp ((graphJacobiWeight_smooth S x).mul
      (contDiff_infty_iff_deriv.mp ds).2)).2

private theorem graphJacobiIndex_expansion (S:Space)(x t:ℝ){d e:ℝ→ℝ}
    (ds:ContDiff ℝ ∞ d)(es:ContDiff ℝ ∞ e):
    horizonGraphIndex S x (fun y=>d y+t*e y)=
      horizonGraphIndex S x d+2*t*graphJacobiBilinear S x d e+t^2*horizonGraphIndex S x e:=by
  let W:=graphJacobiWeight S x
  let Q:=graphJacobiPotential S x
  let A:=fun y=>W y*(deriv d y)^2+Q y*(d y)^2
  let B:=fun y=>W y*deriv d y*deriv e y+Q y*d y*e y
  let C:=fun y=>W y*(deriv e y)^2+Q y*(e y)^2
  have dc:Continuous (deriv d):=(contDiff_infty_iff_deriv.mp ds).2.continuous
  have ec:Continuous (deriv e):=(contDiff_infty_iff_deriv.mp es).2.continuous
  have wc:Continuous W:=(graphJacobiWeight_smooth S x).continuous
  have qc:Continuous Q:=(graphJacobiPotential_smooth S x).continuous
  have Ac:Continuous A:=(wc.mul (dc.pow 2)).add (qc.mul (ds.continuous.pow 2))
  have Bc:Continuous B:=((wc.mul dc).mul ec).add ((qc.mul ds.continuous).mul es.continuous)
  have Cc:Continuous C:=(wc.mul (ec.pow 2)).add (qc.mul (es.continuous.pow 2))
  have dE (y:ℝ):deriv (fun z=>d z+t*e z) y=deriv d y+t*deriv e y:=
    (((ds.differentiable (by simp) y).hasDerivAt).add
      (((es.differentiable (by simp) y).hasDerivAt).const_mul t)).deriv
  change (∫y in (0:ℝ)..Real.pi,W y*(deriv (fun z=>d z+t*e z) y)^2+Q y*(d y+t*e y)^2) =
    (∫y in (0:ℝ)..Real.pi,A y)+2*t*(∫y in (0:ℝ)..Real.pi,B y)+t^2*(∫y in (0:ℝ)..Real.pi,C y)
  calc _=∫y in (0:ℝ)..Real.pi,(A y+(2*t)*B y)+t^2*C y:=by
        apply intervalIntegral.integral_congr
        intro y _
        dsimp only
        rw [dE]
        dsimp [A,B,C]
        ring
      _ = _ :=by
        have Bt:IntervalIntegrable (fun y=>2*t*B y) volume 0 Real.pi:=
          (continuous_const.mul Bc).intervalIntegrable _ _
        have Ct:IntervalIntegrable (fun y=>t^2*C y) volume 0 Real.pi:=
          (continuous_const.mul Cc).intervalIntegrable _ _
        rw [intervalIntegral.integral_add ((Ac.intervalIntegrable _ _).add Bt) Ct,
          intervalIntegral.integral_add (Ac.intervalIntegrable _ _) Bt,
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem graphJacobi_null_bilinear (S:Space){x:ℝ}(hx:minimumHorizon S x)
    {d e:ℝ→ℝ}(ds:ContDiff ℝ ∞ d)(es:ContDiff ℝ ∞ e)
    (hd:horizonGraphIndex S x d=0):graphJacobiBilinear S x d e=0:=by
  let A:=graphJacobiBilinear S x d e
  let B:=horizonGraphIndex S x e
  let q:=fun t:ℝ=>2*t*A+t^2*B
  have H(t:ℝ):0≤q t:=by
    have ts:ContDiff ℝ ∞ (fun y=>d y+t*e y):=ds.add (contDiff_const.mul es)
    have T:=horizonGraphIndex_nonneg S hx ts
    rw [graphJacobiIndex_expansion S x t ds es,hd,zero_add] at T
    exact T
  have q0:q 0=0:=by simp [q]
  have hm:IsLocalMin q 0:=Filter.Eventually.of_forall (fun t=>q0.symm ▸ H t)
  have D:HasDerivAt q (2*A) 0:=by
    have D:=(((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const A).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const B)
    change HasDerivAt ((fun y=>2*y*A)+(fun y=>y^2*B)) (2*A) 0
    simpa [id_eq,Pi.pow_apply] using D
  have E:=hm.deriv_eq_zero
  rw [D.deriv] at E
  linarith

theorem graphJacobiBilinear_eq_residual (S:Space)(x:ℝ){d e:ℝ→ℝ}
    (ds:ContDiff ℝ ∞ d)(es:ContDiff ℝ ∞ e):
    graphJacobiBilinear S x d e=∫y in (0:ℝ)..Real.pi,graphJacobiResidual S x d y*e y:=by
  let W:=graphJacobiWeight S x
  let Q:=graphJacobiPotential S x
  let u:=fun y=>W y*deriv d y
  have us:ContDiff ℝ ∞ u:=(graphJacobiWeight_smooth S x).mul
    (contDiff_infty_iff_deriv.mp ds).2
  have uc:Continuous (deriv u):=(contDiff_infty_iff_deriv.mp us).2.continuous
  have ec:Continuous (deriv e):=(contDiff_infty_iff_deriv.mp es).2.continuous
  have I:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a:=0) (b:=Real.pi)
    (fun y _=>(us.differentiable (by simp) y).hasDerivAt)
    (fun y _=>(es.differentiable (by simp) y).hasDerivAt)
    (uc.intervalIntegrable _ _) (ec.intervalIntegrable _ _)
  have u0:u 0=0:=by simp [u,W,(graphJacobiWeight_poles S x).1]
  have uπ:u Real.pi=0:=by simp [u,W,(graphJacobiWeight_poles S x).2]
  rw [uπ,u0,zero_mul,zero_mul,sub_self,zero_sub] at I
  have L:Continuous (fun y=>Q y*d y*e y):=
    (((graphJacobiPotential_smooth S x).continuous.mul ds.continuous).mul es.continuous)
  have A:Continuous (fun y=>u y*deriv e y):=us.continuous.mul ec
  have B:Continuous (fun y=>deriv u y*e y):=uc.mul es.continuous
  change (∫y in (0:ℝ)..Real.pi,u y*deriv e y+Q y*d y*e y)=
    ∫y in (0:ℝ)..Real.pi,(Q y*d y-deriv u y)*e y
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_add (A.intervalIntegrable _ _) (L.intervalIntegrable _ _),I,
    intervalIntegral.integral_sub (L.intervalIntegrable _ _) (B.intervalIntegrable _ _)]
  ring

/-- Equality in the native nonnegative second variation forces the
actual differential equation, including its regular values at the
two polar endpoints. -/
theorem graphJacobi_null_residual (S:Space){x:ℝ}(hx:minimumHorizon S x)
    {d:ℝ→ℝ}(ds:ContDiff ℝ ∞ d)(hd:horizonGraphIndex S x d=0):
    ∀y∈Icc (0:ℝ) Real.pi,graphJacobiResidual S x d y=0:=by
  let e:=graphJacobiResidual S x d
  have es:=graphJacobiResidual_smooth S x ds
  have H:=graphJacobi_null_bilinear S hx ds es hd
  rw [graphJacobiBilinear_eq_residual S x ds es] at H
  change (∫y in (0:ℝ)..Real.pi,e y*e y)=0 at H
  intro y hy
  by_contra! hn
  have pos: (0:ℝ)<e y*e y:=mul_self_pos.mpr hn
  have T:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.pi_pos
    continuousOn_const ((es.continuous.mul es.continuous).continuousOn)
    (fun t _=>mul_self_nonneg (e t)) ⟨y,hy,pos⟩
  change (∫ _ in (0:ℝ)..Real.pi,(0:ℝ)) < (∫y in (0:ℝ)..Real.pi,e y*e y) at T
  rw [intervalIntegral.integral_zero,H] at T
  exact (lt_irrefl 0) T

/-- Failure of strict positivity of any optimized trial supplies a
positive marginal Jacobi field on the original meridian. -/
theorem positiveGraphJacobi_of_non_strict (S:Space){x:ℝ}(hx:minimumHorizon S x)
    {c:ℝ}(hc:0≤c)(hn:horizonGraphIndex S x (nativeAreaTrial S x c)≤0):
    ∃ d:ℝ→ℝ,ContDiff ℝ ∞ d∧(∀y,0<d y)∧
      ∀y∈Icc (0:ℝ) Real.pi,graphJacobiResidual S x d y=0:=by
  have ds:=nativeAreaTrial_smooth S x hc
  have eq:=le_antisymm hn (horizonGraphIndex_nonneg S hx ds)
  refine ⟨nativeAreaTrial S x c,ds,?_,graphJacobi_null_residual S hx ds eq⟩
  intro y
  unfold nativeAreaTrial
  exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (StableAreaTest.shape_pos hc _))

end TruthMines.Results.KerrDeSitterUniqueness
