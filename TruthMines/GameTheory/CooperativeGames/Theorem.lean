/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.GameTheory.CooperativeGames.Statement
import TruthMines.GameTheory.CooperativeGames.Proof.Basic
import TruthMines.GameTheory.CooperativeGames.Proof.ShapleyValue
import TruthMines.GameTheory.CooperativeGames.Proof.CoreAndConvexGames

set_option autoImplicit false

/-!
# Theorems on Cooperative Games with Transferable Utility
-/

universe u v

namespace TruthMines.GameTheory.CooperativeGames

public theorem tuGame_vector_space_evaluation_laws :
    Claim.tuGame_vector_space_evaluation_laws.{u, v} := by
  intro N _ _
  exact
    ⟨fun h => TUGame.ext h,
     TUGame.coe_mk,
     TUGame.apply_empty,
     TUGame.zero_apply,
     TUGame.add_apply,
     TUGame.neg_apply,
     TUGame.sub_apply,
     TUGame.smul_apply,
     fun s f S => TUGame.sum_apply s f S⟩

public theorem core_bounds_convexity_and_compactness :
    Claim.core_bounds_convexity_and_compactness.{u} := by
  intro N _ _
  exact
    ⟨mem_core_iff,
     le_of_mem_core,
     mem_core_le_sub_sum_singletons,
     mem_core_le_sub_erase,
     fun v => ⟨convex_core v, isClosed_core v, isCompact_core v⟩⟩

public theorem unanimity_basis_and_mobius_inversion :
    Claim.unanimity_basis_and_mobius_inversion.{u, v} := by
  intro N _ _
  exact
    ⟨unanimityGame_empty,
     fun {_T} hT S => unanimityGame_apply_of_nonempty hT S,
     harsanyiDividend_empty,
     harsanyiDividend_zero,
     harsanyiDividend_add,
     harsanyiDividend_sub,
     harsanyiDividend_smul,
     fun s f T => harsanyiDividend_sum s f T,
     sum_harsanyiDividend_eq,
     fun {_T} hT U => harsanyiDividend_unanimityGame hT U,
     eq_sum_harsanyiDividend_smul_unanimityGame,
     fun v c hv {_T} hT => eq_harsanyiDividend_of_eq_sum v c hv hT,
     linearIndependent_unanimityGame⟩

public theorem marginal_vector_telescoping_laws :
    Claim.marginal_vector_telescoping_laws.{u} := by
  refine ⟨?_, ?_⟩
  · intro N _ σ
    exact
      ⟨mem_initialSegment,
       mem_predecessors,
       notMem_predecessors σ,
       initialSegment_zero σ,
       initialSegment_card σ,
       fun k => ⟨predecessors_apply σ k, notMem_initialSegment_apply σ k⟩⟩
  · intro N _ _
    exact
      ⟨insert_initialSegment,
       fun v σ =>
        ⟨marginalVector_apply v σ,
         fun hm => sum_marginalVector_initialSegment v σ hm,
         sum_marginalVector v σ⟩⟩

public theorem shapley_value_canonical_formulas :
    Claim.shapley_value_canonical_formulas.{u, v} := by
  intro N _ _
  exact
    ⟨shapleyValue_zero,
     shapleyValue_add,
     shapleyValue_smul,
     fun s f i => shapleyValue_sum s f i,
     shapleyValue_eq_avg_marginalVector,
     fun {_T} hT i => shapleyValue_unanimityGame hT i,
     shapleyValue_eq_sum_harsanyiDividend,
     satisfiesMarginality_of_isStronglyMonotone,
     isEfficient_shapleyValue,
     isSymmetric_shapleyValue,
     satisfiesNullPlayer_shapleyValue,
     isAdditive_shapleyValue,
     isStronglyMonotone_shapleyValue,
     satisfiesMarginality_shapleyValue⟩

public theorem shapley_axiomatization :
    Claim.shapley_axiomatization.{u} := by
  intro N _ _ ψ
  exact shapley_axiomatization_proof ψ

public theorem young_monotonicity_axiomatizations :
    Claim.young_monotonicity_axiomatizations.{u} := by
  intro N _ _ ψ
  exact ⟨young_axiomatization_marginality ψ, young_axiomatization_strongMonotonicity ψ⟩

public theorem bondareva_shapley_core_nonemptiness :
    Claim.bondareva_shapley_core_nonemptiness.{u} := by
  intro N _ _ v
  exact bondareva_shapley v

public theorem convex_game_marginal_core_characterization :
    Claim.convex_game_marginal_core_characterization.{u} := by
  intro N _ _ v
  exact
    ⟨isConvexGame_iff_marginal_mono v,
     marginalVector_mem_core_of_isConvex,
     isConvexGame_iff_forall_marginalVector_mem_core v,
     fun hv => ⟨core_nonempty_of_isConvex hv, isBalancedGame_of_isConvex hv,
       shapleyValue_mem_core_of_isConvex hv⟩⟩

public theorem convex_game_core_convex_hull_marginal_vectors :
    Claim.convex_game_core_convex_hull_marginal_vectors.{u} := by
  intro N _ _ v hv
  exact core_eq_convexHull_marginalVector hv

end TruthMines.GameTheory.CooperativeGames
