module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedCurvature
import Mathlib.Tactic

/-! # All components of the physical area-metric Ricci equation (R1) -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Manifold Topology ContDiff Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedChart

local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

def direction : Slot → OrbitPlane × ℝ
  | .inl i => (planarBasis i,0)
  | .inr _ => (0,1)

theorem entry_metric (μ : ℝ) (F : Fields) (y : OrbitPlane) (i j : Slot) :
    entry (conformalBase μ F.k) (orbitRadius F) y i j =
      warpedMetric μ F y (direction i) (direction j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j => fin_cases i <;> fin_cases j <;>
        simp [entry,conformalBase,CircularNative.sym2,warpedMetric,areaMetric,direction,planarBasis,areaScale] <;> ring
    | inr j => simp [entry,warpedMetric,areaMetric,direction]
  | inr i => cases j <;> simp [entry,warpedMetric,areaMetric,direction]

def horizontalForm (w : OrbitSlot→ℝ) : Slot→ℝ := Sum.elim w (fun _=>0)

/-- The full coordinate tensor for the three-dimensional warped area
metric, including its mixed and angular components. No positivity or
curvature bound on this metric is an input. -/
theorem ricci_identity {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (solve : F.Solves μ Λ Ω) (twist : ∀ i, orbitD i shift (proj (c p)) =
      F.lapse (proj (c p))/F.axial (proj (c p))*starRotation μ F.axial F.twist (proj (c p)) i)
    (i j : Slot) :
    let y:=proj (c p)
    let w:=horizontalForm (fun k=>orbitD k (logRadius F) y)
    let J:=horizontalForm (rotationComponent F y)
    ricci (conformalBase μ F.k) (orbitRadius F) y i j =
      2*w i*w j+J i*J j/2+2*Λ/(F.axial y)^2*entry (conformalBase μ F.k) (orbitRadius F) y j i := by
  let y:=proj (c p)
  have HN:=P.regular.isOpen.mem_nhds P.interior
  have U : ContDiffAt ℝ 2 F.lapse y:=solve.Ureg.contDiffAt HN
  have V : ContDiffAt ℝ 2 F.axial y:=solve.Vreg.contDiffAt HN
  have A : ContDiffAt ℝ 2 F.conformal y:=solve.Areg.contDiffAt HN
  obtain ⟨u,v⟩:=solve.positive y P.interior
  have Dr : ContDiffAt ℝ 2 (orbitRadius F) y:=U.mul V
  have nr : orbitRadius F y≠0:=mul_ne_zero u.ne' v.ne'
  have Dk : DifferentiableAt ℝ F.k y:=(A.add (V.log v.ne')).differentiableAt (by norm_num)
  dsimp only
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [ricci_horizontal Dr nr]
      exact horizontal_area_Ricci hm P solve twist i j
    | inr j => cases j; simp [ricci_horizontal_angular,horizontalForm,entry]
  | inr i =>
    cases i
    cases j with
    | inl j => simp [ricci_angular_horizontal,horizontalForm,entry]
    | inr j =>
      cases j
      have R:=radius_areaLap P.regular.isOpen solve P.interior
      change conformalLaplacian μ (orbitRadius F) y/Real.exp (2*F.k y)=_ at R
      rw [ricci_angular hm.ne' Dk Dr nr]
      change -(orbitRadius F y)*conformalLaplacian μ (orbitRadius F) y/Real.exp (2*F.k y) =
        2*0*0+0*0/2+2*Λ/(F.axial y)^2*((orbitRadius F y)^2)
      rw [mul_div_assoc,R]
      ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedChart
