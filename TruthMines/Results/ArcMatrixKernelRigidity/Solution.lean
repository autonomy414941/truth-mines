module

public import TruthMines.Results.ArcMatrixKernelRigidity.Statement
import TruthMines.Results.ArcMatrixKernelRigidity.Main

/-!
# Proofs for Arc Matrix Kernel Rigidity, H4*(5), and Projected-NRC Obstructions
-/

set_option autoImplicit false

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.Results.ArcMatrixKernelRigidity

open Matrix TruthMines.ArcMatrixKernelRigidity

/-- Complete normal-rational-curve characterization of rank deficiency in Chowdhury's lifted
arc matrix `M_v^{↑1}` on eight-arcs in `PG(4, K)` in characteristic three, together with
unconditional full row rank on all eight-arcs outside characteristics two and three. -/
public theorem eightArcChowdhuryKernelRigidity : Claim.eightArcChowdhuryKernelRigidity := by
  refine ⟨fun K _ _ v hv => ?_, fun K _ h2 h3 v hv y hy C => ?_⟩
  · have hv' : IsArc v := (isArc_iff_core_isArc (by decide) v).mpr hv
    rw [← h4star5_char_three_exact_characterization hv']
    constructor
    · rintro ⟨y, ⟨C, hne⟩, hmul⟩
      exact ⟨y, ⟨C.val, C.property, hne⟩,
        (inChowdhuryLeftKernel_iff_core_chowdhury v y).mpr hmul⟩
    · rintro ⟨y, ⟨C, hC, hne⟩, hker⟩
      exact ⟨y, ⟨⟨C, hC⟩, hne⟩,
        (inChowdhuryLeftKernel_iff_core_chowdhury v y).mp hker⟩
  · have hv' : IsArc v := (isArc_iff_core_isArc (by decide) v).mpr hv
    have hker : InChowdhuryLeftKernel v 1 y :=
      (inChowdhuryLeftKernel_iff_core_chowdhury v y).mpr hy
    exact h4star5_full_row_rank_outside_char_two_three h2 h3 hv' hker C.val C.property

/-- Refutation of proposed three-defect normal-rational-curve stratification for rank-deficient
`M_v^{↑1}` on twelve-arcs in `PG(6, F)`. -/
public theorem projectedNrcDefectStratificationThree_refuted :
    Claim.projectedNrcDefectStratificationThree_refuted := by
  intro hconj
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨v, hv, hker, hno⟩ := refutation_of_conjecture_D3
  obtain ⟨f, hf⟩ := hconj (GaloisField 3 12) v hv hker
  exact hno f hf

/-- Cayley–Bacharach degree-`e` hypersurface form relations induce left-kernel vectors of
Chowdhury's arc matrix `M_v^{↑e}` in all characteristics and vanish identically on projective
`m`-arcs throughout `r + 2 ≤ m ≤ e (r + 1) + 1`. -/
public theorem formRelationChowdhuryKernelsAndArcVanishing :
    Claim.formRelationChowdhuryKernelsAndArcVanishing := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ m r e v he hePos c hc
    exact formRelation_product_mem_chowdhuryLeftKernel v he hePos hc
  · intro K _ m r e v he c hc
    exact formRelation_minor_mem_chowdhuryLeftKernel v he hc
  · intro K _ m r e v hv hmr hm c hc
    exact formRelation_eq_zero_of_isArc v hv hmr hm hc
  · intro K _ r hr v hv c hc
    exact formRelation_eq_zero_at_h4star_level hr v hv hc

/-- Universal double-projection of Chowdhury left-kernel vectors into projected Chowdhury and
Fan kernels. -/
public theorem universal_chowdhury_double_projection.{u_1} :
    Claim.universal_chowdhury_double_projection.{u_1} :=
  @TruthMines.ArcMatrixKernelRigidity.universal_chowdhury_double_projection

end TruthMines.Results.ArcMatrixKernelRigidity
