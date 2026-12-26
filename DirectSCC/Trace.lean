module

public import Anchor
public import TruthMines.Results.NullFaceAttachment.Statement
import TruthMines.Results.NullFaceAttachment.Solution

/-! # Checking the exact first-exit quantifiers of the weighted conjecture -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.WeakNullPatchEnergy
open TruthMines.Results.NullFaceAttachment

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
  [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
  {G : LorentzianMetric I₄ M} {T : TimeOrientation G}
  {G' : ContinuousLorentzianMetric4 N} {ι : M → N} {γ : ℝ → N}


abbrev readForm (H : ContinuousLorentzianMetric4 N) :
    AsymptoticallyKasnerInextendibility.ContinuousLorentzianMetric4 N :=
  ⟨H.form, H.continuous_form, H.symmetric, H.nondegenerate, H.index_one⟩

theorem proper (h : IsProperC0W12LocExtension4 G G' ι) :
    AsymptoticallyKasnerInextendibility.IsProperC0Extension4 G (readForm G') ι :=
  ⟨h.smooth_emb, h.injective, h.isOpenMap, h.proper_range, h.isometry⟩

theorem weak (h : IsProperC0W12LocExtension4 G G' ι) :
    BlackHoleCauchyHorizonInextendibility.HasWeakChartDerivativesInLpLoc4 2 (readForm G') :=
  h.weak_w12

/-- The terminal part of a curve stays in the open patch, approaching
the centre of the missing face. -/
def reachesFace (x : ℝ → M) (Φ : OpenPartialHomeomorph Event M) : Prop :=
  (∀ᶠ s in 𝓝[<] (1:ℝ), x s ∈ Φ.target) ∧
    Tendsto (fun s => Φ.symm (x s)) (𝓝[<] 1) (𝓝 0)

theorem finite (h : IsProperC0W12LocExtension4 G G' ι)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ)
    (ht : G'.form (γ 1) (curveVelocity (I := I₄) γ 1) (curveVelocity (I := I₄) γ 1) < 0)
    (ho : γ 1 ∉ range ι) {x : ℝ → M} (hx : ∀ᶠ s in 𝓝[<] (1:ℝ), ι (x s) = γ s)
    {g : Optical} {Φ : OpenPartialHomeomorph Event M}
    (hg : g.admissible) (hp : OpticalPatch g G Φ) (hf : reachesFace x Φ) :
    joins Φ ι (γ 1) ∧ g.finitePatch := by
  have hr : Reaches Φ (readForm G') ι γ := by
    refine ⟨hγ, ht, ho, (fun s => Φ.symm (x s)), hf.2, ?_⟩
    filter_upwards [hx, hf.1] with s hs hs'
    exact ⟨Φ.map_target hs', by rw [Φ.right_inv hs', hs]⟩
  obtain ⟨hj, he⟩ := (null_face_in_spacetime (proper h) hp hr).2 hg
  exact ⟨hj, he (weak h)⟩

end Direct
end TruthMines.Results.StrongCosmicCensorship
