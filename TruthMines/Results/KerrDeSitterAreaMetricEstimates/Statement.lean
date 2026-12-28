module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.CircularGeometry
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.AreaDistance

/-! # Smallest-horizon meridian area and angular momentum
The hypotheses describe a smooth reflected elementary-flat circular
orbit rectangle with the cosmological reduced equations and actual
vacuum Ricci curvature on an adapted four-dimensional manifold.
The area distance is the true intrinsic length infimum, not Euclidean.
The theorem obtains the exact smaller meridian distance and its sharp
area-spin consequence without assuming stability of either horizon.
It does not assert general four-dimensional stationary uniqueness. -/
@[expose] public noncomputable section

open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

universe u

/-- True distance minimality and the resulting sharp area-spin bound on
the smaller horizon of the same circular vacuum geometry. -/
def Claim.horizonMeridianAreaSpin : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X],
  ∀ {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift u v a:Plane→ℝ}
    {μ Λ J:ℝ}(_hm:0<μ)(_hΛ:0<Λ)
    (_S:F.Solves μ Λ Ωπ)(_shiftEq:F.IsShift μ shift Ωπ)
    (_every:∀q∈Ωπ,∃p:X,proj (c p)=q∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (_us:ContDiff ℝ ∞ u)(_vs:ContDiff ℝ ∞ v)(_as:ContDiff ℝ ∞ a)
    (_ys:ContDiff ℝ ∞ F.twist)(_ss:ContDiff ℝ ∞ shift)
    (_U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(_V:∀q:Plane,F.axial q=Real.sin q.2*v q)(_A:F.conformal=a)
    (_uvp:∀q∈Dπ,0<u q∧0<v q)
    (_ur:∀x y,u (-x,y)=u (x,y)∧u (2*Real.pi-x,y)=u (x,y)∧u (x,-y)=u (x,y)∧u (x,2*Real.pi-y)=u (x,y))
    (_vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y)∧v (x,2*Real.pi-y)=v (x,y))
    (_ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y))
    (_yr:∀x y,F.twist (-x,y)=F.twist (x,y)∧F.twist (2*Real.pi-x,y)=F.twist (x,y))
    (_sr:∀x y,shift (-x,y)=shift (x,y)∧shift (2*Real.pi-x,y)=shift (x,y))
    (_strut0:∀x∈Ioo 0 Real.pi,v (x,0)=Real.exp (a (x,0)))
    (_strutπ:∀x∈Ioo 0 Real.pi,v (x,Real.pi)=Real.exp (a (x,Real.pi)))
    (_Yaxis:∀x∈Icc 0 Real.pi,F.twist (x,0)= -4*J∧F.twist (x,Real.pi)=4*J),
    let Ab := 2*Real.pi*(∫ y in (0:ℝ)..Real.pi, completionDensity F (0,y))
    let Ac := 2*Real.pi*(∫ y in (0:ℝ)..Real.pi, completionDensity F (Real.pi,y))
    0 < Ab ∧ 0 < Ac ∧
    (areaDistance μ F Dπ (0,0) (0,Real.pi)).toReal = min Ab Ac/(2*Real.pi) ∧
    (let A := min Ab Ac/(4*Real.pi)
     Λ*A≤1 ∧ 4*J^2≤A^2*(1-Λ*A)*(1-Λ*A/3))

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
