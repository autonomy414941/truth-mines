module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Local isometries of genuine Lorentzian manifolds

The two smooth manifolds can have different underlying types or model charts.
A local isometry preserves the bilinear form on the actual tangent bundles;
this is not an isometry for some auxiliary positive distance function.
-/
@[expose] public section
open Bundle Filter
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
noncomputable section
variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A smooth diffeomorphism between open neighborhoods carrying one
Lorentzian metric to the other on every tangent fibre. -/
def IsLocalIsometry (G : LorentzianMetric I M) (G' : LorentzianMetric J N)
    (F : OpenPartialHomeomorph M N) : Prop :=
  ContMDiffOn I J ∞ (F : M → N) F.source ∧ ContMDiffOn J I ∞ (F.symm : N → M) F.target ∧
    ∀ x ∈ F.source, ∀ v w : TangentSpace I x,
      G'.form (F x) (mfderiv I J F x v) (mfderiv I J F x w) = G.form x v w

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Equality of germs gives equality on the actual tangent bundle, not only
equality of representatives in a pair of coordinate spaces. -/
theorem tangentMap_congr_germ {f g : M → N} {p : M} (ag : f =ᶠ[𝓝 p] g)
    (w : TangentSpace I p) :
    tangentMap I J f ⟨p,w⟩ = tangentMap I J g ⟨p,w⟩ := by
  have atp : f p = g p := ag.self_of_nhds
  refine TotalSpace.ext atp ?_
  rw [tangentMap, atp, tangentMap, ag.mfderiv_eq (I := I) (I' := J)]
  rfl

end
end TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
