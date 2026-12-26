module

public import DirectSCC.Native
public import TruthMines.StrongCosmicCensorship.BoundaryChart

/-! # The genuine first-exit graph on an arbitrary extension -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
  {G : LorentzianMetric I₄ M} {T : TimeOrientation G}
  {G' : ContinuousLorentzianMetric4 N} {ι : M → N}

abbrev continuousForm (g : ContinuousLorentzianMetric4 N) :
    TruthMines.StrongCosmicCensorship.ContinuousLorentzianMetric4 N :=
  ⟨g.form, g.continuous_form, g.symmetric, g.nondegenerate, g.index_one⟩

abbrev orientation (T : TimeOrientation G) :
    TruthMines.StrongCosmicCensorship.TimeOrientation4 G :=
  ⟨T.field, T.continuous, T.timelike⟩

lemma diamonds [T2Space M]
    (h : ∀ x y, IsCompact (T.causalDiamond x y)) :
    TruthMines.StrongCosmicCensorship.HasCompactCausalDiamonds4 G (orientation T) := by
  intro x y
  refine (h x y).of_isClosed_subset isClosed_closure (closure_minimal ?_ (h x y).isClosed)
  rintro z ⟨β,hβ,hx,hy,hneg,s,hs,rfl⟩
  let p : SmoothCurvePiece I₄ x y :=
    { start := 0, finish := 1, ordered := zero_lt_one, curve := β,
      start_eq := hx, finish_eq := hy, smooth := fun _ _ => hβ.contMDiffAt }
  apply p.causal_between _ hs
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := hneg t ht
  refine ⟨⟨ht₁.le, ht₂.le⟩, ?_⟩
  change curveVelocity (I := I₄) β t ≠ 0
  have hv : G.form (β t) (curveVelocity (I := I₄) β t) (curveVelocity (I := I₄) β t) < 0 := ht₁
  intro h0
  rw [h0,map_zero] at hv
  exact lt_irrefl _ hv

variable [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]

abbrev Graph (G : LorentzianMetric I₄ M) (T : TimeOrientation G)
    (g : ContinuousLorentzianMetric4 N) (ι : M → N) (z : N) :=
  TruthMines.StrongCosmicCensorship.FirstExitGraphChart4 G (orientation T) (continuousForm g) ι z

theorem graph [T2Space M] (h : ∀ x y, IsCompact (T.causalDiamond x y))
    (hi : IsProperC0W12LocExtension4 G G' ι) {z : N} (hz : z ∈ futureBoundary4 G T G' ι) :
    Nonempty (Graph G T G' ι z) :=
  TruthMines.StrongCosmicCensorship.exists_firstExitGraphChart4
    ⟨hi.smooth_emb, hi.injective, hi.isOpenMap, hi.proper_range, hi.isometry⟩ (diamonds h) hz

end Direct
end TruthMines.Results.StrongCosmicCensorship
