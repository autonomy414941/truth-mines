module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.CircularGeometry
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.AreaDistance
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.CurvatureCoefficients

/-! # Area-metric estimates for the circular cosmological Einstein system

The hypotheses describe a smooth reflected and elementary-flat rectangular
orbit model with positive cosmological constant, the cosmological Routhian
equations and shift relation, and actual vacuum Einstein Ricci curvature in
an adapted spacetime chart over every interior orbit point.
The area distance is the infimum of lengths in the true area metric, not the
background Euclidean distance. The slow-rotation cone is an a priori
estimate, not an assertion of Petrov type D or a proof of the global
four-dimensional black-hole uniqueness conjecture. The scalar reduced equations
and genuine chart Ricci equation are both supplied as compatible hypotheses;
the full four-dimensional-to-reduced bridge is not a claim of this package. -/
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

/-- All-angular-momentum estimates and the resulting quantitative
slow-rotation curvature cone in the same circular vacuum geometry. -/
def Claim.areaMetricEstimates : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X],
  ∀ {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift u v a:Plane→ℝ}
    {μ Λ J:ℝ}(hm:0<μ)(hΛ:0<Λ)
    (S:F.Solves μ Λ Ωπ)(shiftEq:F.IsShift μ shift Ωπ)
    (every:∀q∈Ωπ,∃p:X,proj (c p)=q∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (ys:ContDiff ℝ ∞ F.twist)(ss:ContDiff ℝ ∞ shift)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)(A:F.conformal=a)
    (uvp:∀q∈Dπ,0<u q∧0<v q)
    (ur:∀x y,u (-x,y)=u (x,y)∧u (2*Real.pi-x,y)=u (x,y)∧u (x,-y)=u (x,y)∧u (x,2*Real.pi-y)=u (x,y))
    (vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y)∧v (x,2*Real.pi-y)=v (x,y))
    (ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y))
    (yr:∀x y,F.twist (-x,y)=F.twist (x,y)∧F.twist (2*Real.pi-x,y)=F.twist (x,y))
    (sr:∀x y,shift (-x,y)=shift (x,y)∧shift (2*Real.pi-x,y)=shift (x,y))
    (strut0:∀x∈Ioo 0 Real.pi,v (x,0)=Real.exp (a (x,0)))
    (strutπ:∀x∈Ioo 0 Real.pi,v (x,Real.pi)=Real.exp (a (x,Real.pi)))
    (Yaxis:∀x∈Icc 0 Real.pi,F.twist (x,0)= -4*J∧F.twist (x,Real.pi)=4*J),
    let Ab := 2*Real.pi*(∫ y in (0:ℝ)..Real.pi, completionDensity F (0,y))
    let Ac := 2*Real.pi*(∫ y in (0:ℝ)..Real.pi, completionDensity F (Real.pi,y))
    0 < Ab ∧ 0 < Ac ∧
    (areaDistance μ F Dπ (0,0) (0,Real.pi)).toReal = min Ab Ac/(2*Real.pi) ∧
    (let A := min Ab Ac/(4*Real.pi)
     Λ*A≤1 ∧ 4*J^2≤A^2*(1-Λ*A)*(1-Λ*A/3)) ∧
    (∀ p∈Ωπ,
      let d := min (areaDistance μ F Dπ (0,0) p).toReal
        (areaDistance μ F Dπ (0,Real.pi) p).toReal
      d^2*energy μ F p ≤ 24 ∧ (0.0296:ℝ)*Real.sqrt Λ*d ≤ F.axial p ∧
      (F.axial p)^2 ≤ 2156*d ∧ F.axial p ≤ (2156/(0.0296:ℝ))/Real.sqrt Λ ∧
      Real.sqrt ((conformalDot μ F.twist F.twist p/(F.axial p)^4)/
        Real.exp (2*F.conformal p)) ≤
        (1.3e22:ℝ)*|J|/(Λ^2*Real.sqrt Λ*(min Ab Ac)^4)) ∧
    (|J| ≤ (10:ℝ)^(-23:ℤ)*Λ^3*(min Ab Ac)^4 →
      ∃ C:ℝ, ∀ z∈Ωπ,
        let σ := fun q:Plane => C-Real.log (F.lapse q)-Real.log (F.axial q)
        let n := Λ/3+(1/4:ℝ)*(Real.exp (-2*F.conformal z)*conformalDot μ σ σ z)
        let spinSq := Real.exp (-2*F.conformal z)*(conformalDot μ F.twist F.twist z/(F.axial z)^4)
        let e := Λ/3 + Real.exp (-2*F.conformal z)*
          (conformalDot μ F.lapse F.axial z/(F.lapse z*F.axial z)+
            (conformalDot μ F.twist F.twist z/(F.axial z)^4)/4)
        let r := fun q:Plane => Real.log (F.axial q)-Real.log (F.lapse q)
        let L := -physicalWirtinger μ F.conformal σ z
        let Sz := physicalWirtinger μ F.conformal r z
        let jz := physicalWirtingerTwist μ F z
        0 ≤ σ z ∧ 0 < n ∧ Λ*σ z/(3*n) ≤ 8.34 ∧
        spinSq/4 ≤ (507/40000:ℝ)*n ∧ -(127/100:ℝ)*n ≤ e ∧
        Complex.normSq Sz ≤ (227/100:ℝ)*n+Complex.normSq jz ∧
        (6/5:ℝ)*n ≤ unboostedDiagonal n Sz jz ∧
        (6/5:ℝ)*n ≤ unboostedSecond n Sz jz ∧
        n^2/4 ≤ unboostedDiagonal n Sz jz*unboostedSecond n Sz jz-
          Complex.normSq (unboostedCross L Sz jz))

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
