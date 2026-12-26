module

public import TruthMines.Results.GaussGroupFunction.Statement
import TruthMines.Results.GaussGroupFunction.MainTheorems

/-!
# Solutions for the Group-Theoretical Gauss Function

Assembles the seven settled classification and lower-bound claims from
`TruthMines.Results.GaussGroupFunction.Statement`.
-/

set_option autoImplicit false

public section

namespace TruthMines.Results.GaussGroupFunction

/-- Proof of `Claim.pGroupGaussFunLtThreeClassification`. -/
theorem pGroupGaussFunLtThreeClassification.{u} :
    Claim.pGroupGaussFunLtThreeClassification.{u} :=
  fun _ hp _ _ _ hP =>
    ⟨pgroup_gaussFun_lt_three_classification hp hP, pgroup_gaussFun_not_three hp hP⟩

/-- Proof of `Claim.nilpotentGaussFunLtThreeClassification`. -/
theorem nilpotentGaussFunLtThreeClassification.{u} :
    Claim.nilpotentGaussFunLtThreeClassification.{u} :=
  fun _ _ _ _ =>
    ⟨nilpotent_gaussFun_lt_three_classification, nilpotent_gaussFun_values_below_three⟩

/-- Proof of `Claim.allSylowCyclicGaussFunBelowFourClassification`. -/
theorem allSylowCyclicGaussFunBelowFourClassification.{u} :
    Claim.allSylowCyclicGaussFunBelowFourClassification.{u} :=
  fun _ _ _ hG =>
    ⟨allSylowCyclic_gaussFun_no_gap_lt_four hG,
     allSylowCyclic_gaussFun_lt_three_classification hG,
     allSylowCyclic_gaussFun_eq_three_classification hG⟩

/-- Proof of `Claim.coprimeSemidirectNontrivialActionGtThree`. -/
theorem coprimeSemidirectNontrivialActionGtThree.{u} :
    Claim.coprimeSemidirectNontrivialActionGtThree.{u} :=
  fun _ _ _ _ hp K P _ _ _ hP hPnc hinf hsup hcop hact =>
    coprime_semidirect_nontrivial_action_gt_three hp K P hP hPnc hinf hsup hcop hact

/-- Proof of `Claim.cyclicMaximalSylowTwoGaussFunGeThree`. -/
theorem cyclicMaximalSylowTwoGaussFunGeThree.{u} :
    Claim.cyclicMaximalSylowTwoGaussFunGeThree.{u} :=
  fun _ _ _ P =>
    ⟨automatic_normal_two_complement_twoPowMulTwo_or_modular P,
     no_normal_two_complement_cyclicMaximal_sylowTwo_ge_three P,
     dihedral_quaternion_semidihedral_sylowTwo_ge_three P⟩

/-- Proof of `Claim.evenNonabelianSimpleGaussFunGeThree`. -/
theorem evenNonabelianSimpleGaussFunGeThree.{u} :
    Claim.evenNonabelianSimpleGaussFunGeThree.{u} :=
  ⟨fun _ _ _ T _ _ hnonab heven => even_simple_subgroup_ge_three T hnonab heven,
   fun _ _ _ _ hnonab heven => even_nonabelian_simple_ge_three hnonab heven⟩

/-- Proof of `Claim.supersolvableAbelianOddSylowGaussFunLtThreeClassification`. -/
theorem supersolvableAbelianOddSylowGaussFunLtThreeClassification.{u} :
    Claim.supersolvableAbelianOddSylowGaussFunLtThreeClassification.{u} :=
  ⟨fun _ _ _ hG hAb =>
     ⟨supersolvable_abelianOddSylow_gaussFun_lt_three_classification hG hAb,
      supersolvable_abelianOddSylow_gaussFun_values_below_three hG hAb⟩,
   fun _ _ _ hG hCF => supersolvable_cubeFreeOdd_gaussFun_lt_three_classification hG hCF,
   fun _ _ _ => supersolvable_and_abelianOddSylow_and_gaussFun_lt_three_characterization⟩

end TruthMines.Results.GaussGroupFunction

end
