module

public import DirectSCC.Flow.Shell
public import Anchor

/-! # Vacuum volume obstruction for the frozen SCC development predicate -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open MeasureTheory ManifoldDivergence GeodesicExponential
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {a : VacuumInitialData Vec3 S}
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {G : LorentzianMetric I₄ M} {T : TimeOrientation G}
  {m : SpacelikeMarking G Vec3 S}

def MetricVolume (G : LorentzianMetric I₄ M) (ν : Measure M) : Prop :=
  ∀ (c : OpenPartialHomeomorph M Vec4), c ∈ IsManifold.maximalAtlas I₄ ∞ M →
    ∀ s ⊆ c.source, MeasurableSet s → ν s = chartMeasure G.toPseudoRiemannianMetric c s

def delay (T : TimeOrientation G) (p q : M) : ℝ := (timeSeparation T p q).toReal

/-- No compactness of the spacetime is needed for its canonical volume. -/
theorem development_volume (h : IsGloballyHyperbolicVacuumDevelopment4 a G T m) :
    ∃! ν : Measure M, MetricVolume G ν := by
  obtain ⟨D,met,tor,reg,_⟩ := h.is_vacuum
  let g : Geometry Vec4 M := ⟨G,T,D,reg,met,tor⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨ν,hν⟩ := g.volume_exists p
  exact ⟨ν,hν,fun _ h' => g.volume_unique p h' hν⟩

variable {P Q : Set M} {ν : Measure M} {p : M} {L W : ℝ}

/-- On the exact development type in the flagship statement, a closed region
of time diameter at most W reached with delay at least L has small four-volume
compared with any finite-volume region containing its causal past from p. -/
theorem development_comparison (h : IsGloballyHyperbolicVacuumDevelopment4 a G T m)
    (hν : MetricVolume G ν) (hq : IsClosed Q) (hl0 : 0 < L) (hw0 : 0 ≤ W)
    (hl : ∀ q ∈ Q, L ≤ delay T p q) (hw : ∀ x ∈ Q, ∀ y ∈ Q, delay T x y ≤ W)
    (hi : ∀ x, T.Causal p x → (∃ q ∈ Q, T.Causal x q) → x ∈ P) (hP : ν P ≠ ⊤) :
    (ν Q).toReal ≤ (1 - (L / (L + W)) ^ 4) * (ν P).toReal ∧
      L * (ν Q).toReal ≤ 4 * W * (ν P).toReal := by
  obtain ⟨D,met,tor,reg,flat⟩ := h.is_vacuum
  let g : Geometry Vec4 M := ⟨G,T,D,reg,met,tor⟩
  have hg : g.GH := ⟨h.strongly_causal,h.compact_diamonds⟩
  exact ⟨g.shell_volume hν flat hg hq hl0 hw0 hl hw (g.slice_subset hi) hP,
    g.volume_delay hν flat hg hq hl0 hw0 hl hw hi hP⟩

/-- A fixed positive outflow per unit time and a uniformly advancing clock
force at least quadratic growth of the volume budget. -/
theorem quadratic_cost (h : IsGloballyHyperbolicVacuumDevelopment4 a G T m)
    (hν : MetricVolume G ν) (hq : IsClosed Q) {b c t : ℝ} (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) (hw0 : 0 ≤ W)
    (hl : ∀ q ∈ Q, b * t ≤ delay T p q) (hw : ∀ x ∈ Q, ∀ y ∈ Q, delay T x y ≤ W)
    (hi : ∀ x, T.Causal p x → (∃ q ∈ Q, T.Causal x q) → x ∈ P)
    (hP : ν P ≠ ⊤) (hQ : c * t ≤ (ν Q).toReal) :
    0 < b * c * t^2 ∧ b * c * t^2 ≤ 4 * W * (ν P).toReal := by
  refine ⟨mul_pos (mul_pos hb hc) (sq_pos_of_pos ht),?_⟩
  have h1 := (development_comparison h hν hq (mul_pos hb ht) hw0 hl hw hi hP).2
  calc
    _ = b * t * (c * t) := by ring
    _ ≤ b * t * (ν Q).toReal := mul_le_mul_of_nonneg_left hQ (mul_pos hb ht).le
    _ ≤ _ := h1

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
