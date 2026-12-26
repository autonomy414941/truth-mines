module

public import TruthMines.Results.CholletBipartiteCorrelations.Statement
import TruthMines.Results.CholletBipartiteCorrelations.Main

/-!
# Solutions for Bipartite Self-Conjugate Permanent Inequalities
-/

set_option autoImplicit false

namespace TruthMines.Results.CholletBipartiteCorrelations

public theorem strongSelfConjugatePermanentBipartite :
    Claim.strongSelfConjugatePermanentBipartite := by
  intro n A hA hbip
  exact ⟨strong_self_conjugate_permanent_ineq_proof hA hbip,
    strong_self_conjugate_permanent_zero_of_diag_zero_proof hA,
    bipartite_correlation_log_gap_proof hA hbip,
    strong_self_conjugate_permanent_eq_iff_proof hA hbip⟩

public theorem cholletSelfConjugatePermanentBipartite :
    Claim.cholletSelfConjugatePermanentBipartite :=
  fun _ _ hA hbip => chollet_self_conjugate_permanent_ineq_proof hA hbip

public theorem strong_self_conjugate_permanent_ineq.{u} :
    Claim.strong_self_conjugate_permanent_ineq.{u} :=
  fun hA hbip => strong_self_conjugate_permanent_ineq_proof hA hbip

public theorem strong_self_conjugate_permanent_zero_of_diag_zero.{u} :
    Claim.strong_self_conjugate_permanent_zero_of_diag_zero.{u} :=
  fun hA hzero => strong_self_conjugate_permanent_zero_of_diag_zero_proof hA hzero

public theorem bipartite_correlation_log_gap.{u} :
    Claim.bipartite_correlation_log_gap.{u} :=
  fun hA hbip hpos => bipartite_correlation_log_gap_proof hA hbip hpos

public theorem strong_self_conjugate_permanent_eq_iff.{u} :
    Claim.strong_self_conjugate_permanent_eq_iff.{u} :=
  fun hA hbip hpos => strong_self_conjugate_permanent_eq_iff_proof hA hbip hpos

public theorem chollet_self_conjugate_permanent_ineq.{u} :
    Claim.chollet_self_conjugate_permanent_ineq.{u} :=
  fun hA hbip => chollet_self_conjugate_permanent_ineq_proof hA hbip

end TruthMines.Results.CholletBipartiteCorrelations
