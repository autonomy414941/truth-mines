module
public import TruthMines.Results.MyersPerryRigidity.ShellIntegration
public import TruthMines.Results.MyersPerryRigidity.HorizonTube

/-! Time translation commutes with ordinary derivatives in the fixed
Cartesian frame. Apply this directly to the metric and the two currents. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity



open Multiplier Filter Topology TruthMines.Core.Geometry.Lorentzian

/-- Value unchanged by any constant time translation. -/
def TimeInvariant {A : Type*} (U : Set Vec5) (f : Vec5 → A) : Prop :=
  ∀ x ∈ U, ∀ t, f (translate t x) = f x

namespace TimeInvariant

variable {U V : Set Vec5} {g : MetricField} {m : Sym2Field5}
  {u v R σ ψ M : Scalar} {L : VecField5}

theorem restrict {A : Type*} {f : Vec5 → A} (hf : TimeInvariant U f) (hi : V ⊆ U) :
    TimeInvariant V f := fun x hx => hf x (hi hx)

theorem metric {G : Set E} (h : StationaryVacuum g G) (hi : U ⊆ coords ⁻¹' G) :
    TimeInvariant U (g ∘ coords) := by
  intro x hx t
  simp only [Function.comp_apply,coords_translate,h.stationary t _ (hi hx)]

theorem mul (hu : TimeInvariant U u) (hv : TimeInvariant U v) :
    TimeInvariant U (fun x => u x * v x) := by
  intro x hx t
  simp only [hu x hx t,hv x hx t]

theorem pd (hu : TimeInvariant U u) (ho : IsOpen U) (i : I) :
    TimeInvariant U (pderiv5 i u) := by
  intro x hx t
  have he : (fun y => u (y + t • basisVec5 0)) =ᶠ[𝓝 x] u := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact hu y hy t
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hd
  exact DFunLike.congr_fun hd _

theorem gamma (hm : TimeInvariant U m) (ho : IsOpen U) :
    TimeInvariant U (christoffel5 m) := by
  intro x hx t
  have hp (i j k : I) := pd (u := fun y => m y j k)
    (fun y hy a => by simp only [hm y hy a]) ho i x hx t
  funext i j k
  simp only [christoffel5,Coordinate.christoffel,hp,hm x hx t]

theorem box (hm : TimeInvariant U m) (hu : TimeInvariant U u) (ho : IsOpen U) :
    TimeInvariant U (scalarBox m u) := by
  intro x hx t
  have hp (i : I) := hu.pd ho i x hx t
  have hq (i j : I) := ((hu.pd ho j).pd ho i) x hx t
  simp only [scalarBox,hp,hq,hm.gamma ho x hx t,hm x hx t]

theorem pairing (hm : TimeInvariant U m) (hu : TimeInvariant U u)
    (hv : TimeInvariant U v) (ho : IsOpen U) : TimeInvariant U (pair m u v) := by
  intro x hx t
  have hp (i : I) := hu.pd ho i x hx t
  have hq (i : I) := hv.pd ho i x hx t
  simp only [pair,grad,hp,hq,hm x hx t]

theorem wave (hm : TimeInvariant U m) (hr : TimeInvariant U R)
    (hs : TimeInvariant U σ) (hp : TimeInvariant U ψ) (hM : TimeInvariant U M)
    (hv : TimeInvariant U v) (ho : IsOpen U) :
    TimeInvariant U (current m R σ ψ M v) := by
  intro x hx t
  have ha (i : I) := hr.pd ho i x hx t
  have hb (i : I) := hp.pd ho i x hx t
  have hc (i : I) := hv.pd ho i x hx t
  funext i
  simp only [current,weighted,nativeScalarFlux5,nativeMetricDensity5,momentum,normalCoeff,
    hm.pairing hr hv ho x hx t,hm.pairing hv hv ho x hx t,ha,hb,hc,hm x hx t,hs x hx t,
    hp x hx t,hM x hx t,hv x hx t]

theorem transport (hm : TimeInvariant U m) (hl : TimeInvariant U L)
    (hr : TimeInvariant U R) (hs : TimeInvariant U σ) (hv : TimeInvariant U v)
    (ho : IsOpen U) : TimeInvariant U (transportCurrent m L R σ v) := by
  intro x hx t
  have ha (i : I) := hr.pd ho i x hx t
  funext i
  simp only [transportCurrent,driftFlux,drift,nativeMetricDensity5,along,
    ha,hm x hx t,hs x hx t,hv x hx t,hl x hx t]

end TimeInvariant

end TruthMines.Results.MyersPerryRigidity
