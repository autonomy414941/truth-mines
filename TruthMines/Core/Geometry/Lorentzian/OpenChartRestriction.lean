module

public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity

/-!
# A general smooth chart and its coordinate fields on an open submanifold

This concerns every member of the maximal atlas, not just a preferred chart
from the original atlas. The differential of the actual open inclusion
carries each restricted coordinate vector to its original tangent vector.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.AtlasChart
set_option autoImplicit false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

section

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "J₀" => 𝓘(ℝ,F)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem subtypeRestr_smooth {O : TopologicalSpace.Opens M} (ne : Nonempty O)
    (e : OpenPartialHomeomorph M N) (sf : ContMDiffOn I₀ J₀ ∞ (e : M → N) e.source) :
    ContMDiffOn I₀ J₀ ∞ (e.subtypeRestr ne : O → N) (e.subtypeRestr ne).source := by
  intro p hp
  have q : p.val ∈ e.source := by simpa only [OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hp
  exact (contMDiffAt_subtype_iff.mpr (sf.contMDiffAt (e.open_source.mem_nhds q))).contMDiffWithinAt

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem subtypeRestr_inverse_smooth {O : TopologicalSpace.Opens M} (ne : Nonempty O)
    (e : OpenPartialHomeomorph M N) (si : ContMDiffOn J₀ I₀ ∞ (e.symm : N → M) e.target) :
    ContMDiffOn J₀ I₀ ∞ ((e.subtypeRestr ne).symm : N → O) (e.subtypeRestr ne).target := by
  intro z hz
  let u := e.subtypeRestr ne
  have h : (Subtype.val : O → M) ∘ (u.symm : N → O) =ᶠ[𝓝 z] (e.symm : N → M) :=
    Filter.mem_of_superset (u.open_target.mem_nhds hz) fun _ hy => e.subtypeRestr_symm_apply ne hy
  have d := si.contMDiffAt (e.open_target.mem_nhds (e.subtypeRestr_target_subset ne hz))
  exact ((ContMDiffAt.subtypeVal_comp_iff O u.symm z).mp (d.congr_of_eventuallyEq h)).contMDiffWithinAt

end

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem restrict_maximal {O : TopologicalSpace.Opens M} (ne : Nonempty O)
    (u : OpenPartialHomeomorph M E) (hu : u ∈ IsManifold.maximalAtlas I₀ ∞ M) :
    u.subtypeRestr ne ∈ IsManifold.maximalAtlas I₀ ∞ O := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact subtypeRestr_smooth ne u fun _ h => (contMDiffAt_of_mem_maximalAtlas hu h).contMDiffWithinAt
  · exact subtypeRestr_inverse_smooth ne u fun _ h => (contMDiffAt_symm_of_mem_maximalAtlas hu h).contMDiffWithinAt

theorem restrict_field {O : TopologicalSpace.Opens M} (ne : Nonempty O)
    (u : OpenPartialHomeomorph M E) (hu : u ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {p : O} (hp : p.val ∈ u.source) (v : E) :
    mfderiv I₀ I₀ (Subtype.val : O → M) p (field (u.subtypeRestr ne) v p) =
      field u v p.val := by
  let e := u.subtypeRestr ne
  have pe : p ∈ e.source := by
    simpa [e,OpenPartialHomeomorph.subtypeRestr_source] using hp
  have s := contMDiffAt_of_mem_maximalAtlas hu hp
  let w := field e v p
  have chain := mfderiv_comp_apply (g := (u : M → E)) (f := (Subtype.val : O → M)) p
    (s.mdifferentiableAt (by simp)) ((contMDiff_subtype_val (I := I₀) (n := ∞) (U := O)).contMDiffAt.mdifferentiableAt (by simp)) w
  apply (deriv_invertible u hu hp).injective
  change mfderiv I₀ I₀ (u : M → E) p.val (mfderiv I₀ I₀ (Subtype.val : O → M) p w) = _
  rw [←chain]
  exact (push_field e (restrict_maximal ne u hu) v pe).trans (push_field u hu v hp).symm

end TruthMines.Core.Geometry.Lorentzian.AtlasChart
