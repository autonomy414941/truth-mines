module

public import TruthMines.Results.VacuumCumulativeContinuation.ClockBridge

/-! # Transport of maximality and the marked cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCumulativeContinuation

namespace Atlas

open TruthMines.VacuumShrinkingEndContinuation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {P : Presentation X} {S₀ : Set X}

theorem embedding_iff {D : VacuumDevelopment4 X} {G : VacuumDevelopment4 Y} {ι : X → Y} :
    embedding (present D) (present G) ι ↔ IsTimeOrientedIsometricEmbedding4 D G ι := by
  constructor
  · rintro ⟨o,h⟩
    refine ⟨o,fun e he f hf => (h e he f hf).1.1,fun e he f hf => (h e he f hf).1.2,
      ?_,fun e he f hf q hq => ((h e he f hf).2 q hq).2⟩
    intro e he f hf q hq a b
    exact congrArg (fun m : Mat => m a b) ((h e he f hf).2 q hq).1
  intro h
  refine ⟨h.openEmbedding,?_⟩
  intro e he f hf
  exact ⟨⟨h.contDiff_charts e he f hf,h.orient_charts e he f hf⟩,
    fun q hq => ⟨Matrix.ext (h.isometric_charts e he f hf q hq),
      h.time_oriented_charts e he f hf q hq⟩⟩

section

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]

theorem maximal_dev (h : maximal P S₀) :
    IsMaximalVacuumDevelopment4 (asDevelopment P h.1) := by
  intro Y _ _ _ _ G ι e he
  apply h.2 Y (present G) ι (embedding_iff.mpr e)
  change ι '' S₀ = G.cauchySlice at he
  rw [he]
  exact present_cauchy _

theorem present_maximal {D : VacuumDevelopment4 X} (h : IsMaximalVacuumDevelopment4 D) :
    maximal (present D) D.cauchySlice := by
  refine ⟨present_cauchy _,?_⟩
  intro Y _ _ _ _ Q ι e hc
  exact h Y (asDevelopment Q hc) ι (embedding_iff.mp e) rfl

end

variable {R Λ : ℝ} {Φ : V → X}

def Window.toCone (W : Window P S₀ R Λ Φ) (h : cauchy P S₀) :
    ShrinkingVacuumEndWindow4 (asDevelopment P h) R Λ Φ where
  chart := W.chart
  compatible_chart := (compatible_iff P).mp W.ok
  cone_subset_target := W.domain
  eq_symm_on_target := W.agreement
  δ_base := W.δ
  δ_base_pos := W.pos
  base_subset_target := W.margin
  base_acausal := fun _ hp _ hq e => W.acausal _ hp _ hq ((reaches_iff P h).mpr e)
  base_in_causal_future := by
    intro q hq
    rcases W.future q hq with h'|⟨p,hp,v⟩
    · exact Or.inl h'
    exact Or.inr ⟨p,hp,(reaches_iff P h).mp v⟩
  t_future_increasing := W.temporal
  spatial_posDef := W.positive
  lapse_bounds := W.clock
  spatial_metric_bounds := W.lengths
  shift_norm_le := W.drift
  lateral_outflow := W.side

def fromCone {D : VacuumDevelopment4 X} (W : ShrinkingVacuumEndWindow4 D R Λ Φ) :
    Window (present D) D.cauchySlice R Λ Φ where
  chart := W.chart
  ok := (compatible_iff _).mpr W.compatible_chart
  domain := W.cone_subset_target
  agreement := W.eq_symm_on_target
  δ := W.δ_base
  pos := W.δ_base_pos
  margin := W.base_subset_target
  acausal := fun _ hp _ hq e =>
    W.base_acausal _ hp _ hq ((reaches_iff (present D) (present_cauchy D)).mp e)
  future := by
    intro q hq
    rcases W.base_in_causal_future q hq with h'|⟨p,hp,v⟩
    · exact Or.inl h'
    exact Or.inr ⟨p,hp,(reaches_iff (present D) (present_cauchy D)).mpr v⟩
  temporal := W.t_future_increasing
  positive := W.spatial_posDef
  clock := W.lapse_bounds
  lengths := W.spatial_metric_bounds
  drift := W.shift_norm_le
  side := W.lateral_outflow

end Atlas

end TruthMines.Results.VacuumCumulativeContinuation
