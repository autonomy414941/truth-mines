module

public import TruthMines.Results.PropertyD.Statement
import TruthMines.Results.PropertyD.Necessity
import TruthMines.Results.PropertyD.SimpleProducts
import TruthMines.Results.PropertyD.SolvableEscape
import TruthMines.Results.PropertyD.PerfectSemidirect
import TruthMines.Results.PropertyD.QuotientCenterlessProd

/-!
# Solution for Property D in Finite Groups
-/

set_option autoImplicit false

namespace TruthMines.Results.PropertyD

public theorem dasProblem7_1 : Claim.dasProblem7_1 :=
  fun _ hn => das_problem_7_1 hn

public theorem propertyDOrderCharacterization : Claim.propertyDOrderCharacterization :=
  fun _ hn => hasPropertyD_noncyclic_order_iff hn

public theorem simpleProductPropertyDCharacterization.{u, v} :
    Claim.simpleProductPropertyDCharacterization.{u, v} :=
  fun _ _ _ _ _ _ hsimple hnonab =>
    hasPropertyD_pi_nonabelian_simple_iff hsimple hnonab

public theorem alternatingTripleNotPropertyD : Claim.alternatingTripleNotPropertyD :=
  fun _ hm => alternating_triple_not_hasPropertyD hm

public theorem quasisimplePropertyDCharacterization.{u} :
    Claim.quasisimplePropertyDCharacterization.{u} :=
  fun _ _ _ hperf hsimple => hasPropertyD_quasisimple_iff hperf hsimple

public theorem centralExtSimpleProductPropertyDCharacterization.{u, v, w} :
    Claim.centralExtSimpleProductPropertyDCharacterization.{u, v, w} :=
  fun _ _ _ _ _ _ _ _ _ hsimple hnonab e =>
    hasPropertyD_central_ext_pi_simple_iff hsimple hnonab e

public theorem solvablePropertyDEscapesDasCriteria : Claim.solvablePropertyDEscapesDasCriteria := by
  obtain ⟨G, hGrp, hFin, _, hsolv, hD, h1, h2, h3, h4⟩ :=
    exists_solvable_propertyD_escaping_all_das_criteria
  exact ⟨G, hGrp, hFin, hsolv, hD, h1, h2, h3, h4⟩

public theorem centerlessNonSemisimplePerfectPropertyDFamily :
    Claim.centerlessNonSemisimplePerfectPropertyDFamily :=
  fun n hn hodd => exists_centerless_nonsemisimple_perfect_propertyD n hn hodd

public theorem quotientCenterlessProdPropertyDCharacterization.{u, v} :
    Claim.quotientCenterlessProdPropertyDCharacterization.{u, v} :=
  fun _ _ _ _ _ _ hG => hasPropertyD_prod_iff_of_everyQuotientCenterless hG

public theorem nonMonolithicPerfectPropertyDFamily : Claim.nonMonolithicPerfectPropertyDFamily :=
  fun n m hn hnm hodd_n hodd_m =>
    exists_nonmonolithic_perfect_propertyD_family n m hn hnm hodd_n hodd_m

end TruthMines.Results.PropertyD
