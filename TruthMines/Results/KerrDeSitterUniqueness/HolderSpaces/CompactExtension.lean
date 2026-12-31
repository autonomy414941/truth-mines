/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.LocalBounds
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.AffinePullback
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Localizing an actual smooth map near a compact set

A genuine compactly supported extension agrees with the map on an open
neighborhood of the relevant compact set. It therefore preserves all
actual ambient jets there.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Metric Filter Function
open scoped ContDiff NNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth cutoff supported inside the prescribed open neighborhood,
identically one on a neighborhood of the compact set. -/
theorem exists_compact_neighborhood_cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) := by
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ,hχ,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (s := thickening δ K) (t := cthickening (δ/2) K)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hs : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport,hsupp]
    exact closure_thickening_subset_cthickening _ _
  have hc : HasCompactSupport χ :=
    (hK.cthickening (r := δ)).of_isClosed_subset isClosed_closure hs
  refine ⟨χ,hχ,hc,hs.trans hsub,?_⟩
  intro x hx
  have hne : thickening (δ/2) K ∈ 𝓝 x :=
    isOpen_thickening.mem_nhds (self_subset_thickening (half_pos hδ) K hx)
  filter_upwards [hne] with y hy
  exact (hone y).1 (thickening_subset_cthickening _ _ hy)

/-- A smooth map on a neighborhood of a compact set has a global
compactly supported smooth extension with the same germ at every
point of the compact set. -/
theorem exists_compact_smooth_extension {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : E → F} (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ,hχ,hc,hs,hone⟩ := exists_compact_neighborhood_cutoff hK hU hKU
  let g : E → F := χ • f
  refine ⟨g,?_,hc.smul_right,?_⟩
  · apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf x hx)
    · have hnot : x ∉ tsupport χ := fun h => hx (hs h)
      have hne : (tsupport χ)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hnot
      apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
      filter_upwards [hne] with y hy
      have hz : χ y = 0 := notMem_support.mp fun h => hy (subset_closure h)
      change χ y • f y = 0
      rw [hz,zero_smul]
  · intro x hx
    filter_upwards [hone x hx] with y hy
    change χ y • f y = f y
    rw [hy,one_smul]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ E] in
/-- Fixed globally bounded smooth coefficients give uniform bounded
Hölder composition. This includes all the compact chart extensions. -/
theorem exists_compactMap_Holder_bound (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1)
    {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BoundedHolder F G m α,
      ∃ v : BoundedHolder E G m α, (v : E → G) = (u : F → G) ∘ φ ∧ ‖v‖ ≤ C*‖u‖ := by
  obtain ⟨B,hB,hj⟩ := hs.exists_bound_iteratedFDeriv hφ (m+1)
  have hb := Real.coe_toNNReal B hB
  have hl : LipschitzWith B.toNNReal φ := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hφ.differentiable (by simp))
    intro x
    rw [← NNReal.coe_le_coe,coe_nnnorm,hb,← norm_iteratedFDeriv_one]
    exact hj 1 (by omega) x
  let v := BoundedHolder.ofFun φ (hasBoundedHolder_of_derivative_bound hα
    (hφ.of_le (by simp)) B.toNNReal (by simpa only [hb] using hj))
  have hv : (v : E → F) = φ := BoundedHolder.coe_ofFun _ _
  let D := max 1 (2*‖v‖)
  have hD : 1 ≤ D := le_max_left _ _
  have hφ' : HolderJetBoundsOn m α D φ univ := by
    rw [← hv]
    have hh := HolderJetBoundsOn.ofBoundedHolder v hα
    refine ⟨hh.smooth,fun j hj x hx => (hh.norm_le j hj x hx).trans (le_max_right _ _),?_⟩
    intro j hj x hx y hy
    exact (hh.norm_sub_le j hj x hx y hy).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨K,hK,hcomp⟩ := HolderJetBoundsOn.exists_comp_bound
    (E := E) (F := F) (G := G) m α D B.toNNReal hD
  refine ⟨2*K,by positivity,?_⟩
  intro u
  have h := hcomp hφ' hl.lipschitzOnWith (mapsTo_univ _ _) (by positivity)
    (HolderJetBoundsOn.ofBoundedHolder u hα)
  exact ⟨ofJetBounds h (by positivity),coe_ofJetBounds _ _,
    (norm_ofJetBounds_le _ _).trans_eq (by ring)⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
