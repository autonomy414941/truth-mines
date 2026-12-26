module

public import TruthMines.Results.OddPerfectPrimeMultiplicity.Statement
import TruthMines.Results.OddPerfectPrimeMultiplicity.MultiplicityBounds

/-!
# Solutions for Linear Prime Multiplicity Lower Bounds on Odd Perfect Numbers
-/

set_option autoImplicit false

namespace TruthMines.Results.OddPerfectPrimeMultiplicity

public theorem odd_perfect_multiplicity_bound : Claim.odd_perfect_multiplicity_bound :=
  fun hN => odd_perfect_multiplicity_bound_proof hN

public theorem odd_perfect_not_dvd_three_multiplicity_bound :
    Claim.odd_perfect_not_dvd_three_multiplicity_bound :=
  fun hN h3 => odd_perfect_not_dvd_three_multiplicity_bound_proof hN h3

public theorem odd_perfect_nonunit_euler_bound : Claim.odd_perfect_nonunit_euler_bound :=
  fun hN he => odd_perfect_nonunit_euler_bound_proof hN he

public theorem odd_perfect_not_dvd_three_nonunit_euler_bound :
    Claim.odd_perfect_not_dvd_three_nonunit_euler_bound :=
  fun hN h3 he => odd_perfect_not_dvd_three_nonunit_euler_bound_proof hN h3 he

public theorem odd_perfect_multiplicity_rat_bound : Claim.odd_perfect_multiplicity_rat_bound :=
  fun hN => odd_perfect_multiplicity_rat_bound_proof hN

public theorem odd_perfect_not_dvd_three_rat_bound : Claim.odd_perfect_not_dvd_three_rat_bound :=
  fun hN h3 => odd_perfect_not_dvd_three_rat_bound_proof hN h3

public theorem odd_perfect_strictly_improves_clayton_hansen :
    Claim.odd_perfect_strictly_improves_clayton_hansen :=
  odd_perfect_strictly_improves_clayton_hansen_proof

public theorem odd_perfect_not_dvd_three_strictly_improves_clayton_hansen :
    Claim.odd_perfect_not_dvd_three_strictly_improves_clayton_hansen :=
  odd_perfect_not_dvd_three_strictly_improves_clayton_hansen_proof

public theorem oddPerfectLinearMultiplicityBounds : Claim.oddPerfectLinearMultiplicityBounds :=
  ⟨fun _ hN => odd_perfect_multiplicity_bound_proof hN,
   fun _ hN h3 => odd_perfect_not_dvd_three_multiplicity_bound_proof hN h3,
   fun _ hN he => odd_perfect_nonunit_euler_bound_proof hN he,
   fun _ hN h3 he => odd_perfect_not_dvd_three_nonunit_euler_bound_proof hN h3 he,
   fun _ hN => odd_perfect_multiplicity_rat_bound_proof hN,
   fun _ hN h3 => odd_perfect_not_dvd_three_rat_bound_proof hN h3,
   odd_perfect_strictly_improves_clayton_hansen_proof,
   odd_perfect_not_dvd_three_strictly_improves_clayton_hansen_proof⟩

end TruthMines.Results.OddPerfectPrimeMultiplicity
