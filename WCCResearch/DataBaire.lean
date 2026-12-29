module
public import WCCResearch.ConstraintLimits
public import WCCResearch.PositiveLimit
public import WCCResearch.GDeltaEmbedding

/-!
# The actual vacuum constraint data form a completely metrizable Baire space

There is no smallness, parity, fixed gauge, reference cut or asymptotic
expansion assumption. In particular, comeagreness can be tested using the
ordinary Baire category filter at the precise topology of the specification.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open TopologicalSpace

theorem constraints_of_positive_limit {j : Jets} (h : j ∈ closure (range jet))
    (hp : positive j) : (readMetric h hp).SatisfiesVacuumConstraints (readK j) := by
  obtain ⟨a,ha⟩ := sequence_in_range h
  obtain ⟨C,hc,ht⟩ := AtlasConnection.existsCompatibleTorsionFree (readMetric h hp)
  let s : Slice Space := ⟨readMetric h hp,C,hc,ht,readK j,readK_smooth h⟩
  choose f hg hk he using fun n => slice_of_datum (a n).datum
  have hpos (n : ℕ) : ∀ p : Space, ∀ v : TangentSpace 𝓘(ℝ,Space) p,
      v ≠ 0 → 0 < (f n).g.form p v v := by
    rw [hg n]
    exact (a n).datum.positive
  apply s.constraints
  apply equations_limit _ he hpos
  intro p
  obtain ⟨h1,h2⟩ := convergence ha p
  have ef : (fun n => modelField (f n).g) = (fun n => firstField (a n).datum) := by
    funext n
    rw [hg]
    rfl
  have ek : (fun n => (f n).field) = (fun n => secondField (a n).datum) := by
    funext n x
    unfold Slice.field
    rw [hk]
    rfl
  have c1 : ConvAt (fun n => modelField (f n).g) (modelField s.g) p := by
    rw [ef]
    exact h1
  have c2 : ConvAt (fun n => (f n).field) s.field p := by
    rw [ek]
    exact h2
  exact ⟨⟨c1.val,c1.deriv.val,c1.deriv.deriv.val⟩,c2.val,c2.deriv.val⟩

theorem range_jet : range jet = closure (range jet) ∩ {j | positive j} := by
  apply Subset.antisymm
  · rintro _ ⟨a,rfl⟩
    exact ⟨subset_closure (mem_range_self a),positive_jet a⟩
  · rintro j ⟨h,hp⟩
    exact mem_of_constraints h hp (constraints_of_positive_limit h hp)

theorem range_jet_gdelta : IsGδ (range jet) := by
  rw [range_jet]
  exact isClosed_closure.isGδ.inter positive_gdelta

instance data_complete : IsCompletelyMetrizableSpace Data :=
  complete_of_embedding_gdelta embedding_jet range_jet_gdelta

theorem data_baire : BaireSpace Data := inferInstance

theorem residual_iff (W : Set Data) :
    W ∈ residual Data ↔ ∃ G : Set Data, IsGδ G ∧ Dense G ∧ ∀ a ∈ G, a ∈ W := by
  rw [mem_residual]
  constructor
  · rintro ⟨G,hg,hδ,hd⟩
    exact ⟨G,hδ,hd,fun _ ha => hg ha⟩
  · rintro ⟨G,hδ,hd,hg⟩
    exact ⟨G,fun _ ha => hg _ ha,hδ,hd⟩

theorem claim_iff_residual :
    Claim.weakCosmicCensorship ↔ {a : Data | censored a} ∈ residual Data :=
  (residual_iff _).symm

end Weighted
end TruthMines.Results.WeakCosmicCensorship
