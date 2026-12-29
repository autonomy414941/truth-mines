module
public import TruthMines.Results.MyersPerryRigidity.OuterCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass to the actual gauges. On the known side of a regular level
the original Killing and zero auxiliary data force all slots to vanish. -/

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

variable {g : MetricField} {G : Set E} {V K B : Set Vec5} {Z L : VecField5} {A : Sym2Field5}
  {R : Scalar} {q p r : ℝ}

theorem Gauge.restrict {m : Sym2Field5} (d : Gauge m V Z L A)
    (ho : IsOpen B) (hi : B ⊆ V) : Gauge m B Z L A :=
  ⟨ho,d.field.mono hi,d.geodesics.mono hi,fun i j => (d.auxiliary i j).mono hi,
    fun x hx => d.skew x (hi hx),fun x hx => d.affine x (hi hx),
    fun x hx => d.transverse x (hi hx),fun x hx => d.ode x (hi hx)⟩

theorem open_flat {u : Scalar} (ho : IsOpen B) (hu : ∀ x ∈ B, u x = 0) :
    AmbientFlat5 B B u := by
  refine ⟨(contDiffOn_const (c := (0:ℝ))).congr (fun x hx => hu x hx),?_⟩
  intro x hx J
  induction J generalizing x with
  | nil => exact hu _ hx
  | cons i J ih =>
    have he : EqOn (iterPderiv5 J u) (fun _ => 0) B := fun x h => ih x h
    rw [iterPderiv5,pd_congr ho hx he]
    simp [pderiv5,Coordinate.partialAlong]

theorem Gauge.zero_known (h : StationaryVacuum g G) (hi : V ⊆ coords ⁻¹' G)
    (d : Gauge (g ∘ coords) V Z L A) (ho : IsOpen B) (hb : B ⊆ V)
    (hk : IsKillingField5 Z (g ∘ coords) B) (ha : ∀ x ∈ B, A x = 0) :
    (Components.ofGauge (g ∘ coords) Z L A).every (fun u => ∀ x ∈ B, u x = 0) := by
  obtain ⟨hw,ht⟩ := (d.restrict ho hb).flatFields h (hb.trans hi) (Subset.refl B)
    (fun i j => open_flat ho (fun x hx => hk x hx i j))
    (fun i j => open_flat ho (fun x hx => by simp [ha x hx]))
  exact ⟨fun i x hx => (hw i).2 x hx [],fun i x hx => (ht i).2 x hx []⟩

theorem Gauge.every_on_known (h : StationaryVacuum g G) (hi : V ⊆ coords ⁻¹' G)
    (d : Gauge (g ∘ coords) V Z L A) (hz : stationaryOn Z V)
    (hl : stationaryOn L V) (ha : TimeInvariant V A)
    (ho : IsOpen B) (hb : B ⊆ V)
    (hk : IsKillingField5 Z (g ∘ coords) B) (hB : ∀ x ∈ B, A x = 0) :
    (Components.ofGauge (g ∘ coords) Z L A).every
      (fun u => (ContDiffOn ℝ ∞ u V ∧ TimeInvariant V u) ∧ ∀ x ∈ B, u x = 0) := by
  obtain ⟨hw,ht⟩ := d.tests h hi hz hl ha
  obtain ⟨hw',ht'⟩ := d.zero_known h hi ho hb hk hB
  exact ⟨fun i => ⟨hw i,hw' i⟩,fun i => ⟨ht i,ht' i⟩⟩

/-- Regular continuation on the entire section. No rotational symmetry
of the candidate, of the level function or of a background is required. -/
theorem Gauge.regular (h : StationaryVacuum g G) (hi : V ⊆ coords ⁻¹' G)
    (d : Gauge (g ∘ coords) V Z L A) (hv : ∀ t, MapsTo (translate t) V V)
    (hz : stationaryOn Z V) (hl : stationaryOn L V) (ha : TimeInvariant V A)
    (hR : ContDiffOn ℝ ∞ R V) (ht : TimeInvariant V R)
    (hk : IsCompact K) (hne : K.Nonempty) (hkv : K ⊆ V) (hq : q < p) (hp : p < r)
    (hK : ∀ x ∈ strip V R q r, x 0 = 0 → x ∈ K)
    (hd : ∀ x ∈ K, 0 < along L R x)
    (ho : IsOpen B) (hb : B ⊆ V) (hb' : ∀ x ∈ K, R x ≤ q → x ∈ B)
    (hZ : IsKillingField5 Z (g ∘ coords) B) (hB : ∀ x ∈ B, A x = 0)
    {γ : Scalar} {β c : ℝ} (hg : ContDiffOn ℝ ∞ γ V)
    (htg : TimeInvariant V γ) (hβ : 0 < β) (hc : 0 < c)
    (hchoice : ∀ x ∈ K, 0 < Regular.cubic (g ∘ coords) R γ β x ∧
      ∀ l : ℝ, 0 ≤ l → ∀ v : Scalar, pderiv5 0 v x = 0 →
        Regular.sigma R β l x * (c * ‖vector (g ∘ coords) v x‖^2) ≤
          principal (g ∘ coords) R (Regular.sigma R β l) (Regular.mu R γ β l) v x) :
    IsKillingField5 Z (g ∘ coords) (strip V R q p) := by
  have H := patch h d.openSet hi
  apply d.propagate h hi hv hz hl ha hR ht hk hkv hp hK
  apply Regular.unbounded H (TimeInvariant.metric h hi) hk hne hkv hR ht hg htg hβ hc
    hchoice d.geodesics hl hd q p r hq hp hK
  apply Components.cut_every (d.every_on_known h hi hz hl ha ho hb hZ hB)
  rintro u ⟨⟨hu,htu⟩,he⟩
  refine ⟨(smooth_outerCut hR p r).mul hu,?_,?_⟩
  · intro x hx t
    simp only [outerCut,ht x hx.1 t,htu x hx.1 t]
  · intro x hx he'
    rcases he' with hq|hr
    · filter_upwards [ho.mem_nhds (hb' x hx hq)] with y hy
      exact mul_eq_zero_of_right _ (he y hy)
    · filter_upwards [outer_zero H hR hp (hkv hx) hr] with y hy
      exact mul_eq_zero_of_left hy _

end TruthMines.Results.MyersPerryRigidity
