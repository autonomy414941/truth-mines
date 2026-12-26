module

public import TruthMines.Results.GeneralizedSidon.Statement
import TruthMines.Results.GeneralizedSidon.LowerBounds

/-!
# Solutions for Shorter Templates for Generalized Sidon Sets
-/

set_option autoImplicit false

namespace TruthMines.Results.GeneralizedSidon

public theorem template : Claim.template := fun g hg => template_aux g hg

public theorem template_improvement : Claim.template_improvement :=
  fun hg hr => template_improvement_aux hg hr

public theorem template_improvement_scaled : Claim.template_improvement_scaled :=
  fun hg hr hh hd hle => template_improvement_scaled_aux hg hr hh hd hle

public theorem template_12 : Claim.template_12 := template_12_aux

public theorem template_14 : Claim.template_14 := template_14_aux

public theorem template_16 : Claim.template_16 := template_16_aux

public theorem lift_at_prime : Claim.lift_at_prime :=
  fun hAw hAr hp => lift_at_prime_aux hAw hAr hp

public theorem lower_at_prime : Claim.lower_at_prime :=
  fun hg hp => lower_at_prime_aux hg hp

public theorem uniform_arbitrarily_large : Claim.uniform_arbitrarily_large :=
  fun hg N₀ => uniform_arbitrarily_large_aux hg N₀

public theorem even_arbitrarily_large : Claim.even_arbitrarily_large :=
  fun hg he N₀ => even_arbitrarily_large_aux hg he N₀

public theorem lift_eventually : Claim.lift_eventually := by
  intro hprime g w A hw hAw hAr k
  exact lift_eventually_aux hprime hw hAw hAr k

public theorem lower_eventually : Claim.lower_eventually := by
  intro hprime g hg k
  exact lower_eventually_aux hprime hg k

end TruthMines.Results.GeneralizedSidon
