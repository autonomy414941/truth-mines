/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.CompactExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Splitting a compact smooth coefficient over two open charts -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two-way smooth localization of an actual coefficient. Both pieces
retain compact support inside the original support, so subsequent
chart localizations do not enlarge it. -/
theorem exists_cutoff_split {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hcover : tsupport χ ⊆ U ∪ V) :
    ∃ χU χV : E → ℝ, ContDiff ℝ ∞ χU ∧ ContDiff ℝ ∞ χV ∧
      HasCompactSupport χU ∧ HasCompactSupport χV ∧ tsupport χU ⊆ tsupport χ ∩ U ∧
      tsupport χV ⊆ tsupport χ ∩ V ∧ (∀ x, χ x = χU x+χV x) := by
  let K := tsupport χ \ V
  have hK : IsCompact K := hc.diff hV
  have hKU : K ⊆ U := by
    intro x hx
    exact (hcover hx.1).resolve_right hx.2
  obtain ⟨η,hη,_,hηsupp,hone⟩ := exists_compact_neighborhood_cutoff hK hU hKU
  let χU := χ*η
  let χV := χ*(1-η)
  refine ⟨χU,χV,hχ.mul hη,hχ.mul (contDiff_const.sub hη),hc.mul_right,hc.mul_right,?_,?_,?_⟩
  · exact subset_inter (tsupport_mul_subset_left) ((tsupport_mul_subset_right).trans hηsupp)
  · have hleft : tsupport χV ⊆ tsupport χ := tsupport_mul_subset_left
    intro x hx
    refine ⟨hleft hx,?_⟩
    by_contra hxV
    have hxK : x ∈ K := ⟨hleft hx,hxV⟩
    have hz : χV =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hone x hxK] with y hy
      change χ y*(1-η y) = 0
      rw [hy,sub_self,mul_zero]
    have hnot : x ∉ tsupport χV := by
      rw [tsupport,mem_closure_iff_frequently]
      exact Filter.not_frequently.mpr (hz.mono fun y hy => notMem_support.mpr hy)
    exact hnot hx
  · intro x
    change χ x = χ x*η x+χ x*(1-η x)
    ring

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
