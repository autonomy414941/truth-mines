module
public import TruthMines.Results.MyersPerryRigidity.WeightSelection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cut off toward the outer edge only, keeping the full angular section.
The fixed cutoff does not depend on the Carleman weight. -/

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
namespace Multiplier

def outerCut (R : Scalar) (p r : ℝ) (x : Vec5) : ℝ :=
  Real.smoothTransition (((p+r)/2 - R x) / ((p+r)/2 - p))

variable {R : Scalar} {p r : ℝ} {V K U : Set Vec5} {m : Sym2Field5}

theorem smooth_outerCut (hr : ContDiffOn ℝ ∞ R V) (p r : ℝ) :
    ContDiffOn ℝ ∞ (outerCut R p r) V :=
  Real.smoothTransition.contDiff.comp_contDiffOn
    ((contDiffOn_const.sub hr).div_const _)

theorem inner_one (hp : p < r) {x : Vec5} (hx : R x < p) :
    outerCut R p r x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem outer_zero (h : Patch m V) (hr : ContDiffOn ℝ ∞ R V) (hp : p < r)
    {x : Vec5} (hx : x ∈ V) (hu : r ≤ R x) : ∀ᶠ y in 𝓝 x, outerCut R p r y = 0 := by
  have he := hr.continuousOn.continuousAt (h.ho.mem_nhds hx)
  filter_upwards [he.eventually (Ioi_mem_nhds (show (p+r)/2 < R x by linarith))] with y hy
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (by linarith))

namespace Components

def ofGauge (m : Sym2Field5) (Z L : VecField5) (A : Sym2Field5) : Components :=
  ⟨waveField m Z A,transportField m Z L A⟩

def cutoff (F : Components) (R : Scalar) (p r : ℝ) : Components :=
  ⟨fun i x => outerCut R p r x * F.wave i x,
   fun i x => outerCut R p r x * F.drift i x⟩

theorem Smooth.cutoff {F : Components} (hs : F.Smooth V) (hr : ContDiffOn ℝ ∞ R V)
    (p r : ℝ) : (F.cutoff R p r).Smooth V :=
  ⟨fun i => (smooth_outerCut hr p r).mul (hs.wave i),
   fun i => (smooth_outerCut hr p r).mul (hs.drift i)⟩

theorem cut_every {F : Components} {P Q : Scalar → Prop}
    (h : F.every P) (hcut : ∀ u, P u → Q (fun x => outerCut R p r x * u x)) :
    (F.cutoff R p r).every Q :=
  ⟨fun i => hcut _ (h.1 i),fun i => hcut _ (h.2 i)⟩

theorem drift_zero {F : Components} {x : Vec5} (he : F.size x = 0) (i : TransportSlot) :
    F.drift i x = 0 := by
  have hi : |F.drift i x| ≤ ∑ j, |F.drift j x| :=
    Finset.single_le_sum (f := fun j => |F.drift j x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  apply abs_nonpos_iff.mp
  rw [← he]
  exact hi.trans (le_add_of_nonneg_left (by positivity))

end Components

end Multiplier

open Multiplier
variable {g : MetricField} {G : Set E} {V K : Set Vec5} {Z L : VecField5} {A : Sym2Field5}
  {R : Scalar} {q p r : ℝ}

theorem Gauge.tests (h : StationaryVacuum g G) (hi : V ⊆ coords ⁻¹' G)
    (d : Gauge (g ∘ coords) V Z L A)
    (hz : stationaryOn Z V) (hl : stationaryOn L V) (ha : TimeInvariant V A) :
    (Components.ofGauge (g ∘ coords) Z L A).every
      (fun u => ContDiffOn ℝ ∞ u V ∧ TimeInvariant V u) := by
  obtain ⟨hw,ht⟩ := d.smoothFields h hi
  obtain ⟨hw',_,ht'⟩ := d.stationaryFields h hi hz hl ha
  exact ⟨fun i => ⟨hw i,hw' i⟩,fun i => ⟨ht i,ht' i⟩⟩

/-- The only geometry needed here is the stationary domain, smooth
gauge, defining function and the compact time-zero section. -/
theorem Gauge.propagate (h : StationaryVacuum g G) (hi : V ⊆ coords ⁻¹' G)
    (d : Gauge (g ∘ coords) V Z L A) (hv : ∀ t, MapsTo (translate t) V V)
    (hz : stationaryOn Z V) (hl : stationaryOn L V) (ha : TimeInvariant V A)
    (hR : ContDiffOn ℝ ∞ R V) (ht : TimeInvariant V R)
    (hk : IsCompact K) (hkv : K ⊆ V) (hp : p < r)
    (hK : ∀ x ∈ strip V R q r, x 0 = 0 → x ∈ K)
    (he : ((Components.ofGauge (g ∘ coords) Z L A).cutoff R p r).unboundedEstimates
      (g ∘ coords) (strip V R q r) (strip V R q p) R L) :
    IsKillingField5 Z (g ∘ coords) (strip V R q p) := by
  let F := (Components.ofGauge (g ∘ coords) Z L A).cutoff R p r
  have H := patch h d.openSet hi
  have Hs : (Components.ofGauge (g ∘ coords) Z L A).Smooth V := by
    obtain ⟨hw,ht'⟩ := d.smoothFields h hi
    exact ⟨hw,ht'⟩
  have ho := strip.isOpen H hR q p
  have h₁ (i) : EqOn (F.wave i) (waveField (g ∘ coords) Z A i) (strip V R q p) := by
    intro x hx
    simp only [F,Components.cutoff,Components.ofGauge,inner_one hp hx.2.2,one_mul]
  have h₂ (i) : EqOn (F.drift i) (transportField (g ∘ coords) Z L A i) (strip V R q p) := by
    intro x hx
    simp only [F,Components.cutoff,Components.ofGauge,inner_one hp hx.2.2,one_mul]
  have hb := Components.source_bound h hi d hk hkv ho h₁ h₂
  have hsub : strip V R q p ⊆ strip V R q r :=
    fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans hp⟩
  have hh := Components.vanish H hk hkv (strip.isOpen H hR q r) (fun _ hx => hx.1)
    ho hsub hK hR d.geodesics (Hs.cutoff hR p r) hb he
  apply d.killing_of_B_zero h hi (fun _ hx => hx.1)
  intro x hx i j
  let I₀ : TransportSlot := (none,.inl (i,j))
  have hX : embed04CLM (spatialProj45CLM x) ∈ strip V R q p := by
    rw [Optics.embed_spatial]
    exact strip.stable ht hv _ hx
  have ht' := (d.stationaryFields h hi hz hl ha).2.2 I₀
  have he' := Components.drift_zero (hh _ hX) I₀
  change F.drift I₀ (embed04CLM (spatialProj45CLM x)) = 0 at he'
  rw [h₂ I₀ hX,Optics.embed_spatial,ht' x hx.1] at he'
  exact he'

end TruthMines.Results.MyersPerryRigidity
