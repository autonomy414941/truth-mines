/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Dynamics.ErgodicTheorems.Statement
import TruthMines.Dynamics.ErgodicTheorems.Proof.MaximalErgodic
import TruthMines.Dynamics.ErgodicTheorems.Proof.BirkhoffErgodic

/-!
# Maximal, Pointwise, and $L^1$ Mean Ergodic Theorems

Public theorem gateway exporting proofs of the propositions declared in
`TruthMines.Dynamics.ErgodicTheorems.Statement`.
-/

set_option autoImplicit false

namespace TruthMines.Dynamics.ErgodicTheorems

universe u

public theorem maximal_partial_sum_algebraic_laws :
    Claim.maximal_partial_sum_algebraic_laws.{u} :=
  ⟨fun T f a n x => birkhoffSum_sub_const T f a n x,
   fun hn x => ⟨zero_lt_birkhoffSum_sub_const_iff hn x, zero_le_birkhoffSum_sub_const_iff hn x⟩,
   fun T f n x =>
     ⟨nonnegMaxBirkhoffSum_zero T f x,
      nonnegMaxBirkhoffSum_succ T f n x,
      nonnegMaxBirkhoffSum_nonneg T f n x,
      fun hk => birkhoffSum_le_nonnegMaxBirkhoffSum T f hk x,
      fun c => nonnegMaxBirkhoffSum_le_iff T f n x c,
      fun hx => nonnegMaxBirkhoffSum_le_add_comp T f hx,
      fun hx => nonnegMaxBirkhoffSum_eq_zero_of_forall_le T f hx⟩,
   fun T f x => ⟨limsup_birkhoffAverage_comp T f x, liminf_birkhoffAverage_comp T f x⟩⟩

public theorem measure_preserving_average_and_invariants_laws :
    Claim.measure_preserving_average_and_invariants_laws.{u} :=
  ⟨fun hT =>
     ⟨fun hf => integral_comp_measurePreserving hT hf,
      fun hA hAT => measurePreserving_restrict_of_preimage_ae_eq hT hA hAT,
      fun hfg => ae_forall_birkhoffAverage_eq_of_ae_eq hT hfg,
      fun hf n =>
        ⟨integrable_birkhoffSum hT hf n,
         integrable_birkhoffAverage hT hf n,
         integrable_nonnegMaxBirkhoffSum hT hf n,
         integral_birkhoffSum hT hf n,
         fun hn => integral_birkhoffAverage hT hf hn,
         integral_abs_birkhoffAverage_le hT hf n⟩⟩,
   fun μ _ T => ⟨isFiniteMeasure_trim_invariants μ T, sigmaFinite_trim_invariants μ T⟩,
   fun μ T f => condExp_invariants_comp μ T f⟩

public theorem maximal_ergodic_finite_sandwich :
    Claim.maximal_ergodic_finite_sandwich.{u} :=
  fun hT _ hf n _ hA hsub hsup => hopf_maximal_ergodic_fin_of_subset hT hf n hA hsub hsup

public theorem maximal_ergodic :
    Claim.maximal_ergodic.{u} :=
  fun hT _ hf =>
    ⟨fun n => hopf_maximal_ergodic_fin hT hf n,
     fun n => hopf_maximal_ergodic_fin_nonneg hT hf n,
     hopf_maximal_ergodic hT hf,
     hopf_maximal_ergodic_nonneg hT hf⟩

public theorem maximal_ergodic_invariant_thresholds :
    Claim.maximal_ergodic_invariant_thresholds.{u} :=
  ⟨fun hT _ _ hA hAT hf => hopf_maximal_ergodic_invariant_set hT hA hAT hf,
   fun hT _ _ hA hAT hAfin hf =>
     ⟨fun a =>
        ⟨hopf_maximal_ergodic_threshold_gt_sub hT hA hAT hAfin hf a,
         hopf_maximal_ergodic_threshold_gt hT hA hAT hAfin hf a⟩,
      fun b =>
        ⟨hopf_maximal_ergodic_threshold_lt_sub hT hA hAT hAfin hf b,
         hopf_maximal_ergodic_threshold_lt hT hA hAT hAfin hf b⟩⟩⟩

public theorem pointwise_ergodic_condExp :
    Claim.pointwise_ergodic_condExp.{u} :=
  fun hT _ hf => birkhoff_pointwise_ergodic hT hf

public theorem mean_ergodic_L1_condExp :
    Claim.mean_ergodic_L1_condExp.{u} :=
  fun hT _ hf => ⟨birkhoff_L1_ergodic hT hf, birkhoff_eLpNorm_one_ergodic hT hf⟩

public theorem ergodic_space_average_convergence :
    Claim.ergodic_space_average_convergence.{u} :=
  ⟨fun hT _ hf =>
     ⟨condExp_invariants_ae_eq_const_of_ergodic hT hf,
      ae_tendsto_birkhoffAverage_const_of_ergodic hT hf,
      tendsto_L1_birkhoffAverage_const_of_ergodic hT hf⟩,
   fun hT _ hf => ae_tendsto_birkhoffAverage_integral_of_ergodic hT hf⟩

public theorem ergodic_visit_frequency :
    Claim.ergodic_visit_frequency.{u} :=
  ⟨fun hT _ hs =>
     ⟨ae_tendsto_birkhoffAverage_indicator_of_ergodic hT hs,
      ae_tendsto_visitFrequency_of_ergodic hT hs⟩,
   fun hT _ hs => ae_tendsto_visitFrequency_prob_of_ergodic hT hs⟩

end TruthMines.Dynamics.ErgodicTheorems
