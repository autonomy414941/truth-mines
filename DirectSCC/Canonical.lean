module

public import DirectSCC.Equivalence
public import TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment

/-! # A single bad set in the exact weighted data space -/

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

open TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment

/-- An auxiliary choice made for discussing the bad subset. All
representatives give exactly the same subset by `canonical_iff`. -/
def model (a : VacuumInitialData Vec3 S) : Dev a :=
  Classical.choose (choquet_bruhat_geroch_mghd_exists a)

theorem model_maximal (a : VacuumInitialData Vec3 S) :
    IsMaximalDevelopment.{0,0,0,0,0} (model a) :=
  Classical.choose_spec (choquet_bruhat_geroch_mghd_exists a)

theorem model_universal (a : VacuumInitialData Vec3 S) : Universal (model a) := by
  intro H
  obtain ⟨e, he, _⟩ := choquet_bruhat_geroch_mghd_extends (model_maximal a) H
  exact ⟨e, compare he⟩

theorem existence (a : VacuumInitialData Vec3 S) :
    IsMaximalGloballyHyperbolicVacuumDevelopment4 a (model a).metric
      (model a).orient (model a).marking :=
  (universal_iff _).mp (model_universal a)

theorem canonical_iff (a : VacuumInitialData Vec3 S) :
    HasC0W12InextendibleMaximalVacuumDevelopment4 a ↔
      ¬IsFutureC0W12LocExtendible4 (model a).metric (model a).orient :=
  one_iff _ (model_maximal a) (model_universal a)

def bad (E : AsymptoticallyFlatStructure3 S) : Set (AsymptoticallyFlatVacuumData3 E) :=
  {d | IsFutureC0W12LocExtendible4 (model d.toVacuumInitialData).metric
    (model d.toVacuumInitialData).orient}

theorem bad_iff {E : AsymptoticallyFlatStructure3 S} (d : AsymptoticallyFlatVacuumData3 E) :
    d ∈ bad E ↔ ¬HasC0W12InextendibleMaximalVacuumDevelopment4 d.toVacuumInitialData :=
  ((canonical_iff _).not.trans not_not).symm

/-- Quantifier-free in the maximal development. No separability or Baire
hypothesis about the weighted data space. -/
theorem target_iff :
    Claim.strong_cosmic_censorship_4d_vacuum ↔
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ConnectedSpace X] [ChartedSpace Vec3 X] [IsManifold I₃ ∞ X]
      (E : AsymptoticallyFlatStructure3 X),
      letI := weightedSmoothTopology3 E
      ∃ U : Set (AsymptoticallyFlatVacuumData3 E), IsGδ U ∧ Dense U ∧ Disjoint U (bad E) := by
  constructor
  · intro h X ts h2 hs hc cs hi E
    obtain ⟨U,hU,hD,hf⟩ := h X E
    exact ⟨U,hU,hD, Set.disjoint_left.mpr fun d hd hb => ((bad_iff d).mp hb) (hf d hd)⟩
  · intro h X ts h2 hs hc cs hi E
    obtain ⟨U,hU,hD,hf⟩ := h X E
    exact ⟨U,hU,hD, fun d hd => (canonical_iff _).mpr fun hb =>
      (Set.disjoint_left.mp hf) hd hb⟩

end Direct
end TruthMines.Results.StrongCosmicCensorship
