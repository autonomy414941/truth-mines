module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalFocusing
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.FlowGaussPair
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NormalRadius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! # Local angle of the genuine optical normal

The angle is constructed from the actual smooth unit vector using a
stereographic coordinate, with a different chart at the antipodal
point. Thus the moving frame condition needed for focusing does not
ask for a globally single-valued angle. -/
@[expose] public noncomputable section
open Filter Set
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open Comparison
local notation "Plane" => (ℝ × ℝ)

private theorem unit_circle_halfangle {x y:ℝ}(unit:x^2+y^2=1)(pos:0<1+x):
    Real.cos (2*Real.arctan (y/(1+x)))=x ∧ Real.sin (2*Real.arctan (y/(1+x)))=y := by
  let t:=y/(1+x)
  have Q:0<1+t^2:=by positivity
  have S:Real.sqrt (1+t^2)^2=1+t^2:=Real.sq_sqrt Q.le
  have nz:Real.sqrt (1+t^2)≠0:=(Real.sqrt_pos.2 Q).ne'
  have eq1:(1+t^2)*x=1-t^2:=by
    dsimp [t];field_simp [pos.ne'];linear_combination (x+1)*unit
  have eq2:(1+t^2)*y=2*t:=by
    dsimp [t];field_simp [pos.ne'];linear_combination y*unit
  constructor
  · change Real.cos (2*Real.arctan t)=x
    rw [Real.cos_two_mul,Real.cos_arctan]
    field_simp [nz];nlinarith only [S,eq1]
  · change Real.sin (2*Real.arctan t)=y
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    field_simp [nz];rw [S,eq2]

/-- A local smooth real angle represents any smooth unit vector in
the ordinary plane. The two stereographic charts cover the circle. -/
theorem smooth_local_unit_angle {a b:Plane→ℝ} {q:Plane}
    (ha:ContDiffAt ℝ 2 a q)(hb:ContDiffAt ℝ 2 b q)
    (unit:∀ᶠ p in 𝓝 q,a p^2+b p^2=1):
    ∃θ:Plane→ℝ,ContDiffAt ℝ 2 θ q ∧
      (∀ᶠ p in 𝓝 q,Real.cos (θ p)=a p ∧ Real.sin (θ p)=b p) := by
  have u:=unit.self_of_nhds
  by_cases h:0<1+a q
  · let θ:=fun p=>2*Real.arctan (b p/(1+a p))
    refine ⟨θ,contDiffAt_const.mul ((hb.div (contDiffAt_const.add ha) h.ne').arctan),?_⟩
    have ne:∀ᶠ p in 𝓝 q,0<1+a p:=
      (continuousAt_const.add ha.continuousAt).tendsto.eventually (eventually_gt_nhds h)
    filter_upwards [unit,ne] with p hp hn
    exact unit_circle_halfangle hp hn
  · have h':0<1-a q:=by nlinarith only [u,not_lt.mp h,sq_nonneg (b q)]
    let θ:=fun p=>Real.pi+2*Real.arctan (-b p/(1-a p))
    refine ⟨θ,contDiffAt_const.add (contDiffAt_const.mul ((hb.neg.div (contDiffAt_const.sub ha) h'.ne').arctan)),?_⟩
    have ne:∀ᶠ p in 𝓝 q,0<1-a p:=
      (continuousAt_const.sub ha.continuousAt).tendsto.eventually (eventually_gt_nhds h')
    filter_upwards [unit,ne] with p hp hn
    have U:(-a p)^2+(-b p)^2=1:=by simpa using hp
    have P:0<1+(-a p):=by linarith
    have ⟨A,B⟩:=unit_circle_halfangle U P
    have e:1+(-a p)=1-a p:=by ring
    rw [e] at A B
    change Real.cos (Real.pi+2*Real.arctan (-b p/(1-a p)))=a p ∧
      Real.sin (Real.pi+2*Real.arctan (-b p/(1-a p)))=b p
    rw [Real.cos_add,Real.sin_add,Real.cos_pi,Real.sin_pi,A,B]
    constructor <;> ring

/-- The actual smooth optical unit vector has the local frame used in
the signed curvature identity. -/
theorem smooth_optical_normal_angle {μ:ℝ}(hm:μ≠0){k:Plane→ℝ}{W:Plane→Plane}{q:Plane}
    (hk:ContDiffAt ℝ 2 k q)(hW:ContDiffAt ℝ 2 W q)
    (unit:∀ᶠ p in 𝓝 q,conformalAreaPair μ k p (W p) (W p)=1):
    ∃θ:Plane→ℝ,ContDiffAt ℝ 2 θ q ∧
      (∀ᶠ p in 𝓝 q,(W p).1=normalFrame μ k θ p 0 ∧ (W p).2=normalFrame μ k θ p 1) := by
  let a:=fun p=>Real.exp (k p)*(W p).2
  let b:=fun p=>-(μ*Real.exp (k p)*(W p).1)
  have ha:ContDiffAt ℝ 2 a q:=hk.exp.mul hW.snd
  have hb:ContDiffAt ℝ 2 b q:=(((contDiffAt_const (c:=μ)).mul hk.exp).mul hW.fst).neg
  have U:∀ᶠ p in 𝓝 q,a p^2+b p^2=1:=by
    filter_upwards [unit] with p hp
    rw [pair_eval] at hp
    dsimp [a,b]
    rw [show Real.exp (2*k p)=Real.exp (k p)^2 by rw [pow_two,←Real.exp_add,two_mul]] at hp
    nlinarith only [hp]
  obtain ⟨θ,hθ,E⟩:=smooth_local_unit_angle ha hb U
  refine ⟨θ,hθ,?_⟩
  filter_upwards [E] with p hp
  have exp:Real.exp (-k p)*Real.exp (k p)=1:=by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  constructor
  · change (W p).1=-(Real.exp (-k p)*Real.sin (θ p))/μ
    rw [hp.2]
    dsimp [b]
    calc (W p).1 = (Real.exp (-k p)*Real.exp (k p))*(W p).1:=by rw [exp,one_mul]
         _ = _ :=by field_simp [hm] <;> ring
  · change (W p).2=Real.exp (-k p)*Real.cos (θ p)
    rw [hp.1]
    dsimp [a];linear_combination -(W p).2*exp

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
