module

public import DirectSCC.Blueshift.Strip

/-! # A local alternative on every weak extension of the canonical development -/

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

def alternatives (g : Geometry Vec4 M) (m : SpacelikeMarking g.G Vec3 S)
    (E : AsymptoticallyFlatStructure3 S) (C : Collar g.G g.T) : Prop :=
  ∀ U, Patch U (labels C) → ∃ V, Patch V U ∧
    (boundedStrip C m V ∨ ∃ (i : Fin E.numEnds) (A : Set Vec3),
      IsGδ A ∧ A ⊆ V ∧ V ⊆ closure A ∧ ∀ z ∈ A,
      distant g.T (position E m i) (observer C z) ∧ infiniteGain g m i (observer C z))

variable {m' : SpacelikeMarking g.G Vec3 S}

theorem refine_boundary (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData g.G g.T m')
    (C : Collar g.G g.T) : alternatives g m' E C := by
  intro U hu
  let O := fun i : Fin E.numEnds => catches C m' i
  obtain ⟨V,hv,h⟩ := choose_patch O Finset.univ hu.free hu.inhabited
  have hi := hv.inside.trans hu.inside
  refine ⟨V,hv,?_⟩
  by_cases hb : ∀ i, ∃ n, Disjoint V (O i n)
  · exact Or.inl (common_bound C m' E hi hb)
  obtain ⟨i,hn⟩ := not_forall.mp hb
  have hd := (h i (Finset.mem_univ i)).resolve_left hn
  obtain ⟨A,ha,hav,hva,he⟩ := residual_patch (O i) (open_catches C m' i) hv.free hd
  refine Or.inr ⟨i,A,ha,hav,hva,?_⟩
  intro z hz
  have hh := hears_end C m' i (he z hz)
  exact ⟨hh,gain_obstruction D (timelike C (hi (hav hz))) hh⟩

variable [SecondCountableTopology S] [ConnectedSpace S]

/-- Necessary on the actual bad set. The collar contains the metric
derivative budget. The dichotomy holds after shrinking *any* open patch.
The exceptional complement of a dense Gδ need not be volume-null. -/
theorem bad_boundary (h : d ∈ bad E) :
    ∃ C : Collar (actual d).G (actual d).T,
      (labels C).Nonempty ∧ alternatives (actual d) (mark d) E C := by
  obtain ⟨C⟩ := bad_subset E h
  exact ⟨C,Metric.nonempty_ball.mpr C.width,refine_boundary (g := actual d) (d := d)
    (existence d.toVacuumInitialData).toDevelopment C⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
