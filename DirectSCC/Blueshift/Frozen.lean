module

public import DirectSCC.Blueshift.Footprint
public import DirectSCC.Goal
public import DirectSCC.Tests

/-! # A necessary radiometric alternative on the frozen bad set -/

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

/-- Pick the connection supplied by the vacuum equation of the development.
All metric and time orientation projections are definitionally unchanged. -/
def physical (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData G T m) :
    Geometry Vec4 M :=
  ⟨G,T,D.is_vacuum.choose,D.is_vacuum.choose_spec.2.choose_spec.choose,
    D.is_vacuum.choose_spec.1,D.is_vacuum.choose_spec.2.choose⟩

variable [SecondCountableTopology S] [ConnectedSpace S]

abbrev actual (d : AsymptoticallyFlatVacuumData3 E) :=
  physical (d := d) (existence d.toVacuumInitialData).toDevelopment

abbrev mark (d : AsymptoticallyFlatVacuumData3 E) :
    SpacelikeMarking (actual d).G Vec3 S :=
  (model d.toVacuumInitialData).marking

theorem bad_observer (h : d ∈ bad E) :
    ∃ x, Intrinsic (actual d).T x ∧
      (pastBounded (actual d).T (mark d) x ∨
        ∃ i : Fin E.numEnds, distant (actual d).T (position E (mark d) i) x ∧
          failureOfBound (actual d) (mark d) i x) := by
  obtain ⟨x,hx⟩ := intrinsic h
  exact ⟨x,hx,obstruction (g := actual d) (d := d)
    (existence d.toVacuumInitialData).toDevelopment hx.future⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
