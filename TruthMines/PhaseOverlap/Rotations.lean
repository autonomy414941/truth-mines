module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Averaging over the real orthogonal group

Use the operator norm topology. The group is compact in finite
dimension, and its action on ordered orthonormal pairs is transitive
by two reflections.
-/

@[expose] public section

open Set Metric MeasureTheory Real Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "O" => E ≃ₗᵢ[ℝ] E

def op (u : O) : E →L[ℝ] E := u.toLinearIsometry.toContinuousLinearMap

scoped instance : TopologicalSpace (O) := TopologicalSpace.induced op inferInstance

private lemma embed : IsEmbedding (op (E := E)) :=
  ⟨IsInducing.induced _, fun _ _ h => LinearIsometryEquiv.ext
    (fun x => congrArg (fun T : E →L[ℝ] E => T x) h)⟩

scoped instance : T2Space (O) := embed.t2Space

lemma continuous_action : Continuous (fun p : (O) × E => p.1 p.2) :=
  (embed.continuous.comp continuous_fst).clm_apply continuous_snd

variable [FiniteDimensional ℝ E]

scoped instance : SecondCountableTopology (O) := embed.secondCountableTopology

scoped instance : CompactSpace (O) := by
  constructor
  rw [embed.isCompact_iff, image_univ, isCompact_iff_isClosed_bounded]
  have he : range (op (E := E)) = ⋂ x : E, {T : E →L[ℝ] E | ‖T x‖ = ‖x‖} := by
    ext T
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl⟩ x
      exact u.norm_map x
    intro ht
    let L : E →ₗᵢ[ℝ] E := ⟨T.toLinearMap, ht⟩
    exact ⟨L.toLinearIsometryEquiv rfl, rfl⟩
  refine ⟨he ▸ isClosed_iInter (fun x => isClosed_eq (by fun_prop) continuous_const), ?_⟩
  refine (isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
  rintro T ⟨u, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => (u.norm_map x).le.trans_eq
    (one_mul _).symm

scoped instance : IsTopologicalGroup (O) where
  continuous_mul := by
    rw [embed.isInducing.continuous_iff]
    exact (embed.continuous.comp continuous_fst).mul (embed.continuous.comp continuous_snd)
  continuous_inv := by
    rw [embed.isInducing.continuous_iff]
    convert ContinuousLinearMap.adjoint.continuous.comp (embed (E := E)).continuous using 1
    ext1 u
    exact u.adjoint_eq_symm.symm

scoped instance : MeasurableSpace (O) := borel (O)

scoped instance : BorelSpace (O) := ⟨rfl⟩

def rotations (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Measure (E ≃ₗᵢ[ℝ] E) :=
  Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure (rotations E) :=
  ⟨Measure.haarMeasure_self⟩

instance : (rotations E).IsMulLeftInvariant := by unfold rotations; infer_instance

/-- An orthonormal pair, with the order retained. -/
def Good (p : E × E) : Prop := ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1,p.2⟫ = 0

def act (u : O) (p : E × E) : E × E := (u p.1, u p.2)

omit [FiniteDimensional ℝ E] in
lemma transitive {p q : E × E} (hp : Good p) (hq : Good q) :
    ∃ u : O, act u p = q := by
  let u := (ℝ ∙ (p.1 - q.1))ᗮ.reflection
  have he : u p.1 = q.1 := Submodule.reflection_sub (hp.1.trans hq.1.symm)
  let v := (ℝ ∙ (u p.2 - q.2))ᗮ.reflection
  have hf : v (u p.2) = q.2 := Submodule.reflection_sub
    ((u.norm_map _).trans (hp.2.1.trans hq.2.1.symm))
  have ho : ⟪q.1, u p.2⟫ = 0 := by rw [← he, u.inner_map_map, hp.2.2]
  have hv : v q.1 = q.1 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, inner_sub_right,
      ho, hq.2.2, sub_zero]
  exact ⟨v * u, Prod.ext (show v (u p.1) = q.1 by rw [he, hv]) hf⟩

end TruthMines.PhaseOverlap.Frame
