module

public import DirectSCC.Transport
public import DirectSCC.Onto
public import DirectSCC.Tests

/-! # Elimination of the quantifier over all universal developments -/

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

/-- A single core maximal development with the comparison property
suffices for both quantifiers in the exact conjecture. -/
theorem one_iff (D : Dev a) (hm : IsMaximalDevelopment.{0,0,0,0,0} D)
    (hu : Universal D) :
    HasC0W12InextendibleMaximalVacuumDevelopment4 a ↔
      ¬IsFutureC0W12LocExtendible4 D.metric D.orient := by
  constructor
  · intro hf
    exact hf.2 D.M D.top D.t2 D.secondCountable D.connected D.charted D.manifold
      D.metric D.orient D.marking ((universal_iff D).mp hu)
  intro h
  refine ⟨⟨D.M, D.top, D.t2, D.secondCountable, D.connected, D.charted, D.manifold,
    D.metric, D.orient, D.marking, (universal_iff D).mp hu⟩, ?_⟩
  intro M ts h2 sc hc cs hi g T m hmax he
  let H := package hmax.toDevelopment
  have hu' : Universal H := (universal_iff H).mpr hmax
  obtain ⟨e, hcmp⟩ := hu' D
  exact h (hcmp.pull (hcmp.onto hm) he)

theorem necessary (D : Dev a) (hm : IsMaximalDevelopment.{0,0,0,0,0} D)
    (hu : Universal D) (h : ¬HasC0W12InextendibleMaximalVacuumDevelopment4 a) :
    ∃ x, Intrinsic D.orient x :=
  intrinsic (not_not.mp (mt (one_iff D hm hu).mpr h))

end Direct
end TruthMines.Results.StrongCosmicCensorship
