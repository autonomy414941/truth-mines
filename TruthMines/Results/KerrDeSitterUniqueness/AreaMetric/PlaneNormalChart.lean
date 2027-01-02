module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NormalRadius
import Mathlib.Tactic

/-! # Native Gauss normal chart on a smooth conformal orbit plane

The chart, its radial actual geodesics, and the connection are supplied
by the existing intrinsic Gauss theorem for the actual positive metric.
The scalar comparison modules use ordinary coordinate derivatives on
the same underlying model plane. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Metric
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "I₂" => 𝓘(ℝ,Plane)

structure ConformalNormalChart {μ : ℝ} (hm : μ≠0) (a : Plane→ℝ)
    (ha : ContDiff ℝ ∞ a) (p : Plane) where
  D : CovariantDerivative I₂ Plane (TangentSpace I₂ : Plane→Type)
  compatible : (conformalRiemannianMetric hm a ha).Compatible D
  torsionFree : D.torsion=0
  exp : OpenPartialHomeomorph Plane Plane
  r : ℝ
  positive : 0<r
  source : exp.source=ball 0 r
  base : exp 0=p
  smooth : ContDiffOn ℝ ∞ exp exp.source
  smoothLog : ContDiffOn ℝ ∞ exp.symm exp.target
  derivative : fderiv ℝ exp 0=ContinuousLinearMap.id ℝ Plane
  radial : ∀ v∈exp.source, ∃ γ : ℝ→Plane,
    IsGeodesicOn D γ (Ioo (-2:ℝ) 2) ∧ γ 0=p ∧
    (curveVelocity (I:=I₂) γ 0 : Plane)=v ∧ γ 1=exp v ∧
    ∀ t∈Icc (-1:ℝ) 1, γ t=exp (t•v)
  gauss : ∀ v∈exp.source, ∀ w:Plane,
    conformalAreaPair μ a (exp v) (fderiv ℝ exp v v) (fderiv ℝ exp v w) =
      conformalAreaPair μ a p v w

theorem exists_conformalNormalChart {μ : ℝ} (hm : μ≠0) (a : Plane→ℝ)
    (ha : ContDiff ℝ ∞ a) (p : Plane) : Nonempty (ConformalNormalChart hm a ha p) := by
  obtain ⟨D,exp,r,compat,tor,_,hr,hsrc,base,sm,si,der,rad,gauss,_,_⟩:=
    intrinsic_gauss_lemma (conformalRiemannianMetric hm a ha) p
  refine ⟨⟨D,compat,tor,exp,r,hr,hsrc,base,sm.contDiffOn,si.contDiffOn,?_,rad,?_⟩⟩
  · rw [mfderiv_eq_fderiv] at der
    exact der
  · intro v hv w
    have G:=gauss v hv (1:ℝ) w
    simp only [one_smul,mfderiv_eq_fderiv] at G
    exact G

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
