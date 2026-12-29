module
public import TruthMines.Results.MyersPerryRigidity.NullContinuation
public import TruthMines.Results.MyersPerryRigidity.ProductRestriction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Derive the signed factorization and the horizon Carleman data
from normal geodesics with normalized defining gradient. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
namespace SignedTube

variable {g : MetricField} {G : Set E} {Z L : VecField5} {A : Sym2Field5}
  (T : SignedTube)

/-- Derivative along the chart lines. -/
def travels (L : VecField5) : Prop :=
  ∀ p ∈ horizon, ∀ s ∈ Ioo (-T.width) T.width,
    HasDerivAt (fun s => T.chart (s,p)) (L (T.chart (s,p))) s

theorem unit_speed (hL : T.travels L) {x : Vec5} (hx : x ∈ T.region) :
    along L T.param x = 1 := by
  have hd := hL _ (T.base hx) _ (T.valid hx)
  have hm := T.coordinates (show (T.param x,T.foot x) ∈ Ioo (-T.width) T.width ×ˢ horizon from
    ⟨T.valid hx,T.base hx⟩)
  have hp := (T.param_smooth.contDiffAt
    (T.open_region.mem_nhds hm)).differentiableAt (by simp)
  have he := hp.hasFDerivAt.comp_hasDerivAt (T.param x) hd
  have hv : T.param ∘ (fun s => T.chart (s,T.foot x)) =ᶠ[𝓝 (T.param x)] id := by
    filter_upwards [isOpen_Ioo.mem_nhds (T.valid hx)] with s hs
    exact T.read hs (T.base hx)
  have he' := (he.congr_of_eventuallyEq hv.symm).unique (hasDerivAt_id _)
  rw [T.recover_point hx,evaluate] at he'
  exact he'
theorem factor (h : StationaryVacuum g G) (hu : T.region ⊆ Optics.region G)
    {x : Vec5} (hx : x ∈ horizon) :
    vector (g ∘ coords) T.param x = radial T.param x • vector (g ∘ coords) radius x := by
  have M := patch h T.open_region (hu.trans inter_subset_left)
  have hz : ∀ y, radius y = 1 → T.param y = 0 := fun _ h => T.param_zero h
  ext i
  change grad (g ∘ coords) T.param x i = radial T.param x * grad (g ∘ coords) radius x i
  simp only [grad,proportional hx (diff M (T.contains hx) T.param_smooth) hz,cov,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring


theorem null_param (h : StationaryVacuum g G) (hu : T.region ⊆ Optics.region G)
    {x : Vec5} (hx : x ∈ horizon) : pair (g ∘ coords) T.param T.param x = 0 := by
  have M := patch h T.open_region (hu.trans inter_subset_left)
  have hs := T.param_smooth
  have hy := T.contains hx
  have hz : ∀ y, radius y = 1 → T.param y = 0 := fun _ h => T.param_zero h
  rw [← pair_vector,Horizon.normal_direction M hy hs hz hx,T.factor h hu hx,map_smul,pair_vector]
  rw [show pair (g ∘ coords) radius radius x = 0 from Optics.null h hx,smul_zero,mul_zero]

/-- Smooth division uses the signed rays on both sides, before proving
Killing on any nonempty open set. -/
theorem divide (h : StationaryVacuum g G) (hu : T.region ⊆ Optics.region G)
    (hL : ContDiffOn ℝ ∞ L T.region) (P : NormalRays T.region horizon T.param L) :
    ∃ f : Scalar, ContDiffOn ℝ ∞ f T.region ∧
      EqOn (pair (g ∘ coords) T.param T.param) (fun x => T.param x * f x) T.region := by
  have M := patch h T.open_region (hu.trans inter_subset_left)
  have hc := cd_pair M T.param_smooth T.param_smooth
  exact ⟨_,P.smooth_moment 0 (Transport.cd_along M hL hc),
    fun _ hx => P.initial_moment M hL hc (fun _ hy => T.null_param h hu hy) hx⟩

/-- The choice of compact section, defining factor and uniform width
has been discharged. The only jets to establish are those of π. -/
theorem positive_strip (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords))
    (hu : T.region ⊆ Optics.region G) (d : Gauge (g ∘ coords) T.region Z L A)
    (hz : stationaryOn Z T.region) (hl : stationaryOn L T.region)
    (ha : TimeInvariant T.region A) (hL : T.travels L)
    (hn : ∀ y ∈ horizon, let m := g ∘ coords
      vector m T.param y 0 ≠ 0 ∧
      covDerivVec5 m (vector m T.param) (vector m T.param) y = vector m T.param y)
    (hπ : ∀ i j, AmbientFlat5 T.region horizon (fun x => lieDerivMetric5 Z (g ∘ coords) x i j))
    (hA : ∀ x ∈ horizon, A x = 0) :
    ∃ p : ℝ, 0 < p ∧ IsKillingField5 Z (g ∘ coords) (strip T.region T.param 0 p) := by
  obtain ⟨K,hk,hne,hkv,t,ht,hK⟩ := T.compact_part
  obtain ⟨P⟩ := NormalRays.of_product T.open_region T.param_smooth
    (fun _ hx => abs_lt.mpr (T.valid hx)) T.foot_smooth (fun _ hx => T.base hx)
    T.smooth_chart T.coordinates T.zero (fun _ hx => T.recover_point hx) hL
  obtain ⟨f,hf,he⟩ := T.divide h hu d.geodesics P
  refine d.null_collar h (hu.trans inter_subset_left) T.stable hz hl ha P T.contains
    T.param_smooth (fun _ hx => T.time_param hx) (fun _ hx => T.param_zero hx)
    (fun _ hx => T.unit_speed hL hx) hf he hk hne hkv ⟨t,ht,?_⟩ ?_ hπ hA
  · intro x hx
    exact hK x ⟨hx.1,by rw [abs_of_pos hx.2.1]; exact hx.2.2⟩
  · intro x hx h₀
    exact Horizon.face_of_normalized h hi T.open_region hu T.contains T.param_smooth
      hf he (fun _ hy => T.face hy) hn (hkv hx) h₀

end SignedTube

end TruthMines.Results.MyersPerryRigidity
