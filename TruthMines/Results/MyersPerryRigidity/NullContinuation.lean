module
public import TruthMines.Results.MyersPerryRigidity.AuxiliaryJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the signed normal gauge and deformation jets to an actual
exterior Killing field. No extension of the isometry into s < 0 is used. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
open Multiplier

variable {g : MetricField} {G : Set E} {V H K : Set Vec5} {Z L : VecField5}
  {A : Sym2Field5} {s f : Scalar}

theorem Gauge.tests_flat (h : StationaryVacuum g G) (hi : V ⊆ coords ⁻¹' G)
    (d : Gauge (g ∘ coords) V Z L A)
    (hz : stationaryOn Z V) (hl : stationaryOn L V) (ha : TimeInvariant V A)
    (hh : H ⊆ V)
    (hπ : ∀ i j, AmbientFlat5 V H (fun x => lieDerivMetric5 Z (g ∘ coords) x i j))
    (hA : ∀ i j, AmbientFlat5 V H (fun x => A x i j)) :
    (Components.ofGauge (g ∘ coords) Z L A).every
      (fun u => AmbientFlat5 V H u ∧ TimeInvariant V u) := by
  obtain ⟨hw,ht⟩ := d.flatFields h hi hh hπ hA
  obtain ⟨hw',_,ht'⟩ := d.stationaryFields h hi hz hl ha
  exact ⟨fun i => ⟨hw i,hw' i⟩,fun i => ⟨ht i,ht' i⟩⟩

/-- The input is a stationary gauge on the signed tube. The PDE supplies
the exterior symmetry from flatness of the deformation and only zeroth
order data for A. H is the initial face of the rays. -/
theorem Gauge.null_collar (h : StationaryVacuum g G) (hi : V ⊆ coords ⁻¹' G)
    (d : Gauge (g ∘ coords) V Z L A) (hv : ∀ t, MapsTo (translate t) V V)
    (hz : stationaryOn Z V) (hl : stationaryOn L V) (ha : TimeInvariant V A)
    (P : NormalRays V H s L) (hh : H ⊆ V)
    (hs : ContDiffOn ℝ ∞ s V) (hts : TimeInvariant V s) (hs₀ : ∀ x ∈ H, s x = 0)
    (hd : ∀ x ∈ V, along L s x = 1)
    (hf : ContDiffOn ℝ ∞ f V) (he : EqOn (pair (g ∘ coords) s s) (fun x => s x * f x) V)
    (hk : IsCompact K) (hne : K.Nonempty) (hkv : K ⊆ V)
    (hK : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ strip V s 0 t, x 0 = 0 → x ∈ K)
    (hface : ∀ x ∈ K, s x = 0 → Horizon.onFace (g ∘ coords) s f x)
    (hπ : ∀ i j, AmbientFlat5 V H (fun x => lieDerivMetric5 Z (g ∘ coords) x i j))
    (hA : ∀ x ∈ H, A x = 0) :
    ∃ p : ℝ, 0 < p ∧ IsKillingField5 Z (g ∘ coords) (strip V s 0 p) := by
  have M := patch h d.openSet hi
  obtain ⟨t,ht,hK⟩ := hK
  obtain ⟨δ,hδ,hu⟩ := Horizon.unbounded M (TimeInvariant.metric h hi) hv hk hne hkv hs hts
    hf he hface d.geodesics hl (fun _ hx => hd _ (hkv hx))
  let r := min δ t
  have hr : 0 < r := lt_min hδ ht
  let p := r/2
  have hp : 0 < p := half_pos hr
  have hpr : p < r := half_lt_self hr
  have hK' : ∀ x ∈ strip V s 0 r, x 0 = 0 → x ∈ K :=
    fun x hx => hK x ⟨hx.1,hx.2.1,hx.2.2.trans_le (min_le_right _ _)⟩
  have hs' := d.auxiliary_flat M P hh hs hs₀ hd hπ hA
  refine ⟨p,hp,d.propagate h hi hv hz hl ha hs hts hk hkv hpr hK' ?_⟩
  apply hu r p (min_le_left _ _) hp hpr hK'
  apply Components.cut_every (d.tests_flat h hi hz hl ha hh hπ hs')
  rintro u ⟨hu',htu⟩
  have hu₀ := AmbientFlat5.mul_left d.openSet hh (smooth_outerCut hs p r) hu'
  refine ⟨hu₀.1,?_,?_,?_⟩
  · intro x hx τ
    simp only [outerCut,hts x hx.1 τ,htu x hx.1 τ]
  · intro x hx hx'
    filter_upwards [outer_zero M hs hpr (hkv hx) hx'] with y hy
    exact mul_eq_zero_of_left hy _
  · intro n
    obtain ⟨q,hq,hq'⟩ := P.powers M hh d.geodesics hu₀ (n+3)
    refine ⟨q,hq,fun x hx => ?_⟩
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hq' hx.1

end TruthMines.Results.MyersPerryRigidity
