module

public import TruthMines.Results.BiTwistedConjugacyUpperBound.Statement
import TruthMines.Results.BiTwistedConjugacyUpperBound.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.BiTwistedConjugacyUpperBound

universe u

public theorem biTwistedConjugacyUpperBoundClassification_proved :
    Claim.biTwistedConjugacyUpperBoundClassification_proved :=
  ⟨fun _ _ _ hG =>
    ⟨attains_biTwisted_upperBound_iff hG,
     attains_biTwisted_upperBound_rat_iff_nat_aux hG,
     attains_biTwisted_upperBound_imp_cyclicImage_self hG⟩,
   fun _ _ _ _ hG φ ψ => abelian_not_attains_primePair_bound hG φ ψ⟩

public theorem biTwisted_upperBound_prop_rat :
    Claim.biTwisted_upperBound_prop_rat.{u} :=
  fun hG φ ψ => biTwisted_upperBound_prop_rat_aux hG φ ψ

public theorem attains_biTwisted_upperBound_rat_iff_nat :
    Claim.attains_biTwisted_upperBound_rat_iff_nat.{u} :=
  fun hG => attains_biTwisted_upperBound_rat_iff_nat_aux hG

public theorem attains_biTwisted_upperBound_rat_iff :
    Claim.attains_biTwisted_upperBound_rat_iff.{u} :=
  fun hG => attains_biTwisted_upperBound_rat_iff_aux hG

public theorem attains_biTwisted_upperBound_div_iff :
    Claim.attains_biTwisted_upperBound_div_iff.{u} :=
  fun hG => attains_biTwisted_upperBound_div_iff_aux hG

public theorem abelian_not_attains_biTwisted_bound :
    Claim.abelian_not_attains_biTwisted_bound.{u} :=
  by intro _ _ _ hG φ ψ _ _ hp hpq hple; exact abelian_not_attains_biTwisted_bound_aux hG φ ψ hp hpq hple

end TruthMines.Results.BiTwistedConjugacyUpperBound
