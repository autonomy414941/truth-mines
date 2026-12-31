module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAxialAlongNearest
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NearestAxisRay
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeEnergyDistanceBound
import Mathlib.Tactic

/-! # All four area-metric estimates at arbitrary angular momentum.
The smooth reflected profiles and strut-free metric are the native
geometric inputs. The proof uses the true vacuum Einstein identities,
global distance comparison, and actual geodesic index form. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem native_all_j_area_metric_estimates {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift u v a:Plane→ℝ}
    {μ Λ:ℝ}(hm:0<μ)(hΛ:0<Λ)
    (S:F.Solves μ Λ Ωπ)(shiftEq:F.IsShift μ shift Ωπ)
    (every:∀z∈Ωπ,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)(ys:ContDiff ℝ ∞ F.twist)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)(A:F.conformal=a)
    (vp:∀p∈Dπ,0<v p)
    (vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y)∧v (x,2*Real.pi-y)=v (x,y))
    (ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y))
    (yr:∀x y,F.twist (-x,y)=F.twist (x,y)∧F.twist (2*Real.pi-x,y)=F.twist (x,y))
    (strut0:∀x∈Ioo 0 Real.pi,v (x,0)=Real.exp (a (x,0)))
    (strutπ:∀x∈Ioo 0 Real.pi,v (x,Real.pi)=Real.exp (a (x,Real.pi)))
    {p:Plane}(hp:p∈Ωπ):
    let d:=nearestRodDistance μ F p
    d^2*energy μ F p≤24 ∧
      (0.0296:ℝ)*Real.sqrt Λ*d≤F.axial p∧(F.axial p)^2≤2156*d∧
      F.axial p≤(2156/(0.0296:ℝ))/Real.sqrt Λ := by
  have E(z:Plane)(hz:z∈Ωπ): (nearestRodDistance μ F z)^2*energy μ F z≤24:=
    native_global_energy_distance_bound hm hΛ.le S shiftEq every vs as ys V A vp vr
      (fun x y=>⟨(ar x y).1,(ar x y).2.1⟩) yr hz
  have Vs:ContDiff ℝ ∞ F.axial:=by rw [funext V];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have Us:ContDiff ℝ ∞ F.lapse:=by rw [funext U];exact (Real.contDiff_sin.comp contDiff_fst).mul us
  have As:ContDiff ℝ ∞ F.conformal:=by rw [A];exact as
  have hF:Continuous (completionDensity F):=Vs.continuous.mul (Real.continuous_exp.comp As.continuous)
  have hk:ContDiffOn ℝ ∞ F.k Ωπ:=As.contDiffOn.add
    (Vs.contDiffOn.log (fun z hz=>(S.positive z hz).2.ne'))
  have hρ:ContDiff ℝ ∞ (orbitRadius F):=Us.mul Vs
  obtain ⟨ray⟩:=native_nearest_axis_ray hm vs as V A vp vr ar strut0 strutπ hp
  exact ⟨E p hp,native_axial_bounds_along_nearest hm hΛ ray.length_pos S shiftEq every
    hF.continuousOn hk hρ.contDiffOn Vs.contDiffOn E hp ray.endpoint ray.continuous ray.regular ray.interior
    ray.nearest ray.unit ray.acceleration ray.minimizing ray.normalization⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
