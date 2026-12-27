module

public import DirectSCC.Blueshift.Amplification

/-! # Compact initial footprint or unbounded normalized null frequency -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M]
  [IsManifold 𝓘(ℝ,Vec4) ∞ M] [T2Space M]
local notation "TM" => TangentBundle 𝓘(ℝ,Vec4) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable {G : LorentzianMetric 𝓘(ℝ,Vec4) M} {T : TimeOrientation G}
  {g : Geometry Vec4 M} {F : Vec3 → M} {x : ℝ → M} {p : M} {z w : Vec3} {k n : Vec4}
  {s t b : ℝ}

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S]
  [IsManifold 𝓘(ℝ,Vec3) ∞ S] {E : AsymptoticallyFlatStructure3 S}
  {d : AsymptoticallyFlatVacuumData3 E} {m : SpacelikeMarking G Vec3 S}
variable [SecondCountableTopology M] [ConnectedSpace M]

omit [T2Space S] in
lemma compact_hull (E : AsymptoticallyFlatStructure3 S) {A : Set S}
    (h : ∀ i : Fin E.numEnds, ∃ r : ℝ, ∀ z : Vec3,
      (E.endChart i).symm z ∈ A → ‖z‖ ≤ r) :
    ∃ K, IsCompact K ∧ A ⊆ K := by
  choose r hr using h
  let ann (i : Fin E.numEnds) :=
    {z : Vec3 | E.R₀ + 1 ≤ ‖z‖} ∩ Metric.closedBall 0 (r i)
  have ha (i : Fin E.numEnds) : IsCompact (ann i) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  refine ⟨E.core ∪ ⋃ i, (E.endChart i).symm '' ann i,
    E.isCompact_core.union (isCompact_iUnion fun i =>
      (ha i).image_of_continuousOn ((E.endChart i).continuousOn_symm.mono
        fun _ hy => in_chart i hy.1)), ?_⟩
  intro p hp
  by_cases hc : p ∈ E.core
  · exact Or.inl hc
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp (E.compl_core_subset hc)
  change E.R₀ + 1 < ‖z‖ at hz
  exact Or.inr (mem_iUnion.mpr ⟨i,z,⟨hz.le,
    by simpa [Metric.mem_closedBall] using hr i z hp⟩,rfl⟩)

def pastBounded (T : TimeOrientation G) (m : SpacelikeMarking G Vec3 S)
    (x : ℝ → M) : Prop :=
  ∃ K, IsCompact K ∧ ∀ t ∈ Ioo (0:ℝ) 1, foot T m (x t) ⊆ K

omit [T2Space S] [SecondCountableTopology M] [ConnectedSpace M] [T2Space M] in
theorem past_iff (E : AsymptoticallyFlatStructure3 S) :
    pastBounded T m x ↔ ∀ i : Fin E.numEnds, ¬ distant T (position E m i) x := by
  constructor
  · rintro ⟨K,hK,h⟩ i hi
    obtain ⟨r,hr⟩ := end_bounded i hK
    obtain ⟨t,ht,z,hz,hc⟩ := hi r
    exact hz.not_ge (hr z (h t ht hc))
  intro h
  let A := {p | ∃ t ∈ Ioo (0:ℝ) 1, p ∈ foot T m (x t)}
  have hh (i : Fin E.numEnds) : ∃ r : ℝ, ∀ z : Vec3,
      (E.endChart i).symm z ∈ A → ‖z‖ ≤ r := by
    obtain ⟨r,hr⟩ := not_forall.mp (h i)
    refine ⟨r,?_⟩
    rintro z ⟨t,ht,hc⟩
    exact le_of_not_gt fun hz => hr ⟨t,ht,z,hz,hc⟩
  obtain ⟨K,hK,h'⟩ := compact_hull E hh
  exact ⟨K,hK,fun t ht _ hp => h' ⟨t,ht,hp⟩⟩

theorem obstruction {m' : SpacelikeMarking g.G Vec3 S}
    (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData g.G g.T m')
    (hx : g.T.IsFutureTimelikeCurveOn (Ioo 0 1) x) :
    pastBounded g.T m' x ∨
      ∃ i : Fin E.numEnds, distant g.T (position E m' i) x ∧ failureOfBound g m' i x := by
  rw [past_iff E]
  by_cases h : ∀ i, ¬ distant g.T (position E m' i) x
  · exact Or.inl h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Or.inr ⟨i,not_not.mp hi,amplify D hx (not_not.mp hi)⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
