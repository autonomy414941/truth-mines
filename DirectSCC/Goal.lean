module

public import DirectSCC.Canonical
public import DirectSCC.Collar

/-! # An intrinsic sufficient estimate on the data of the frozen problem -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {a : VacuumInitialData Vec3 S}
variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]

def hasCollar (E : AsymptoticallyFlatStructure3 S) : Set (AsymptoticallyFlatVacuumData3 E) :=
  {d | Nonempty (Collar (model d.toVacuumInitialData).metric (model d.toVacuumInitialData).orient)}

theorem bad_subset (E : AsymptoticallyFlatStructure3 S) : bad E ⊆ hasCollar E :=
  fun d hd => collar (model d.toVacuumInitialData).compactDiamonds hd

/-- A sufficient category estimate involving only the original smooth spacetimes. -/
theorem suffice
    (h : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ConnectedSpace X] [ChartedSpace Vec3 X] [IsManifold I₃ ∞ X]
      (E : AsymptoticallyFlatStructure3 X),
      letI := weightedSmoothTopology3 E
      ∃ U : Set (AsymptoticallyFlatVacuumData3 E), IsGδ U ∧ Dense U ∧ Disjoint U (hasCollar E)) :
    Claim.strong_cosmic_censorship_4d_vacuum := by
  apply target_iff.mpr
  intro X ts h2 hs hc cs hi E
  obtain ⟨U,hU,hD,hf⟩ := h X E
  exact ⟨U,hU,hD,hf.mono_right (bad_subset E)⟩

end Direct
end TruthMines.Results.StrongCosmicCensorship
