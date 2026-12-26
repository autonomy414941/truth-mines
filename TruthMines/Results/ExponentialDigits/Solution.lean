module

public import TruthMines.Results.ExponentialDigits.Statement
import TruthMines.Results.ExponentialDigits.Disjoint
import TruthMines.Results.ExponentialDigits.Joint
import TruthMines.Results.ExponentialDigits.Digits

/-!
# Solution: Digit complexity and algebraic disjointness for exponentials of algebraic numbers
-/

noncomputable section

namespace TruthMines.Results.ExponentialDigits

open TruthMines.ExponentialDigits

public theorem product_field : Claim.product_field :=
  TruthMines.ExponentialDigits.product_field

public theorem exp_mem : Claim.exp_mem :=
  TruthMines.ExponentialDigits.exp_mem

public theorem combined_disjoint : Claim.combined_disjoint :=
  TruthMines.ExponentialDigits.combined_disjoint

public theorem lindemann_weierstrass_over_combined : Claim.lindemann_weierstrass_over_combined :=
  fun ha => TruthMines.ExponentialDigits.lindemann_weierstrass_over_combined ha

public theorem exponential_complexity_growth : Claim.exponential_complexity_growth :=
  fun hb hx ha => TruthMines.ExponentialDigits.exponential_complexity_growth hb hx ha

public theorem exponential_prefix_distance : Claim.exponential_prefix_distance :=
  fun hb hx ha K C => TruthMines.ExponentialDigits.exponential_prefix_distance hb hx ha K C

public theorem e_complexity_growth : Claim.e_complexity_growth :=
  fun hb => TruthMines.ExponentialDigits.e_complexity_growth hb

end TruthMines.Results.ExponentialDigits
