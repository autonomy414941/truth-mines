module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ReflectedNormalDistance
import Mathlib.Tactic

/-! # Both coordinate half-spaces for the genuine short normal rays.
A single scalar-coordinate argument works in the two orbit directions;
at a corner it can be applied twice to obtain the quadrant. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def planeCoordinate (i:OrbitSlot):Plane→L[ℝ] ℝ:=
  if i=0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

def inverseCoordinateWeight (μ:ℝ)(i:OrbitSlot):ℝ:=if i=0 then μ⁻¹^2 else 1

theorem inverseCoordinateWeight_nonneg (μ:ℝ)(i:OrbitSlot):0 ≤ inverseCoordinateWeight μ i:=by
  unfold inverseCoordinateWeight;split <;> positivity

namespace ConformalNormalChart
variable {μ:ℝ}{a:Plane→ℝ}{p:Plane}{hm:μ≠0}{ha:ContDiff ℝ ∞ a}
variable (N:ConformalNormalChart hm a ha p)

theorem radial_arc_coordinate_halfspace {v:Plane}(hv:v∈N.exp.source)(hv2:(2:ℝ)•v∈N.exp.source)
    (i:OrbitSlot){edge L B C:ℝ}(L0:0≤L)(B0:0≤B)(C0:0≤C)
    {left:Bool}(pSide:if left then edge≤planeCoordinate i p else planeCoordinate i p≤edge)
    (qSide:if left then edge≤planeCoordinate i (N.exp v) else planeCoordinate i (N.exp v)≤edge)
    (tiny:2*(2*L*C+(μ^2+1)*inverseCoordinateWeight μ i*C^2*B)<1)
    (derivBound:∀t∈Icc (0:ℝ) 1,‖fderiv ℝ a (N.exp (t•v))‖≤L)
    (normalBound:∀t∈Icc (0:ℝ) 1,
      |orbitD i a (N.exp (t•v))|≤B*|planeCoordinate i (N.exp (t•v))-edge|)
    (velocityBound:∀t∈Icc (0:ℝ) 1,‖deriv (fun s:ℝ=>N.exp (s•v)) t‖≤C):
    ∀t∈Icc (0:ℝ) 1,if left then edge≤planeCoordinate i (N.exp (t•v)) else planeCoordinate i (N.exp (t•v))≤edge:=by
  let γ:=fun t:ℝ=>N.exp (t•v)
  let x:=fun t:ℝ=>planeCoordinate i (γ t)-edge
  let u:=fun t:ℝ=>planeCoordinate i (deriv γ t)
  let z:=fun t:ℝ=> -(2*directional (deriv γ t) a (γ t))*u t+
    (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)*inverseCoordinateWeight μ i*orbitD i a (γ t)
  obtain ⟨reg,energy⟩:=N.radial_arc_regular_energy hv
  have dx(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt x (u t) t:=by
    have H:HasDerivAt (fun s=>planeCoordinate i (γ s)) (planeCoordinate i (deriv γ t)) t:=
      (planeCoordinate i).hasFDerivAt.comp_hasDerivAt t ((reg t ht).differentiableAt (by norm_num)).hasDerivAt
    exact H.sub_const edge
  have du(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt u (z t) t:=by
    have A:=N.radial_arc_acceleration hv2 t ht
    dsimp only at A
    have H:=(planeCoordinate i).hasFDerivAt.comp_hasDerivAt t A
    change HasDerivAt u _ t at H
    convert H using 1
    unfold z u
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have comp:planeCoordinate i (μ⁻¹^2*orbitD 0 a (γ t),orbitD 1 a (γ t))=
        inverseCoordinateWeight μ i*orbitD i a (γ t):=by fin_cases i <;> simp [planeCoordinate,inverseCoordinateWeight]
    rw [comp];ring
  have W0:=inverseCoordinateWeight_nonneg μ i
  have eqn(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      |z t|≤(2*L*C+(μ^2+1)*inverseCoordinateWeight μ i*C^2*B)*(|u t|+|x t|):=by
    have d:=derivBound t ht
    have vb:=velocityBound t ht
    let w:=deriv γ t
    have w1:|w.1|≤C:=(le_max_left _ _ : |w.1|≤max |w.1| |w.2|).trans (by simpa [Prod.norm_def,w,γ] using vb)
    have w2:|w.2|≤C:=(le_max_right _ _ : |w.2|≤max |w.1| |w.2|).trans (by simpa [Prod.norm_def,w,γ] using vb)
    have dw:|directional w a (γ t)|≤L*C:=by
      change ‖fderiv ℝ a (γ t) w‖≤_
      exact ((fderiv ℝ a (γ t)).le_opNorm w).trans (mul_le_mul d vb (norm_nonneg _) L0)
    have Q:μ^2*w.1^2+w.2^2≤(μ^2+1)*C^2:=by
      have A:=(sq_le_sq₀ (abs_nonneg _) C0).2 w1
      have B:=(sq_le_sq₀ (abs_nonneg _) C0).2 w2
      rw [sq_abs] at A B
      nlinarith only [mul_le_mul_of_nonneg_left A (sq_nonneg μ),B]
    have Q0:0≤μ^2*w.1^2+w.2^2:=by positivity
    have Q':(μ^2*w.1^2+w.2^2)*inverseCoordinateWeight μ i≤(μ^2+1)*inverseCoordinateWeight μ i*C^2:=by
      have H:=mul_le_mul_of_nonneg_right Q W0
      nlinarith only [H]
    have H:=abs_add_le (-(2*directional w a (γ t))*u t)
      ((μ^2*w.1^2+w.2^2)*inverseCoordinateWeight μ i*orbitD i a (γ t))
    change |z t|≤_
    refine H.trans ?_
    rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),
      abs_mul (a:=(μ^2*w.1^2+w.2^2)*inverseCoordinateWeight μ i),
      abs_of_nonneg (mul_nonneg Q0 W0)]
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dw (by norm_num:0≤(2:ℝ))) (abs_nonneg (u t))
    have h2:=mul_le_mul Q' (normalBound t ht) (abs_nonneg _) (by positivity)
    nlinarith only [h1,h2,mul_nonneg (show 0≤2*L*C by positivity) (abs_nonneg (x t)),
      mul_nonneg (show 0≤(μ^2+1)*inverseCoordinateWeight μ i*C^2*B by positivity) (abs_nonneg (u t))]
  cases left with
  | true =>
    simp only [Bool.true_eq,if_true] at pSide qSide ⊢
    have x0:0≤x 0:=by simpa only [x,γ,zero_smul,N.base,sub_nonneg] using pSide
    have x1:0≤x 1:=by simpa only [x,γ,one_smul,sub_nonneg] using qSide
    intro t ht
    exact sub_nonneg.mp (short_reflected_coordinate_nonnegative (by positivity) tiny dx du eqn x0 x1 t ht)
  | false =>
    simp only [Bool.false_eq_true,if_false] at pSide qSide ⊢
    have x0:0≤ -x 0:=by simpa only [x,γ,zero_smul,N.base,neg_nonneg,sub_nonpos] using pSide
    have x1:0≤ -x 1:=by simpa only [x,γ,one_smul,neg_nonneg,sub_nonpos] using qSide
    have H:=short_reflected_coordinate_nonnegative (f:=fun t=>-x t) (u:=fun t=>-u t) (v:=fun t=>-z t)
      (by positivity) tiny (fun t ht=>(dx t ht).neg) (fun t ht=>(du t ht).neg)
      (fun t ht=>by simpa only [abs_neg] using eqn t ht) x0 x1
    intro t ht
    exact sub_nonpos.mp (neg_nonneg.mp (H t ht))

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
