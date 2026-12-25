module

public import TruthMines.Results.OddFuglede.Statement
import TruthMines.Results.OddFuglede.Quadratic

/-!
# Solution: Large-Prime and Quadratic-Prime Extensions for Odd Spectral Sizes
-/

namespace TruthMines.Results.OddFuglede

public theorem shared_adjoin : Claim.shared_adjoin :=
  fun hℓ hp ho hu hc hr hlt ih n => Shared.adjoin_aux hℓ hp ho hu hc hr hlt ih n

public theorem odd_extension_iff : Claim.odd_extension_iff :=
  fun hp ho hR hlt a n => odd_extension_iff_aux hp ho hR hlt a n

public theorem odd_spectral_to_tile : Claim.odd_spectral_to_tile :=
  fun hq hr hqo hro hne e T => odd_spectral_to_tile_aux hq hr hqo hro hne e T

public theorem quadratic_pow_dvd_card : Claim.quadratic_pow_dvd_card :=
  fun {_ _ _ _} hp ho hR_odd hR_cop hR_lt {_ _} hs hk_odd hk_gt =>
    quadratic_pow_dvd_card_aux hp ho hR_odd hR_cop hR_lt hs hk_odd hk_gt

public theorem quadratic_extension_iff : Claim.quadratic_extension_iff :=
  fun hp ho hR_odd hR_cop hR_lt hk₀_odd hk₀_gt a n =>
    quadratic_extension_iff_aux hp ho hR_odd hR_cop hR_lt hk₀_odd hk₀_gt a n

public theorem quadratic_spectral_to_tile : Claim.quadratic_spectral_to_tile :=
  fun hq hr hqo hro hne e_base hk₀ e_quad T hT =>
    quadratic_spectral_to_tile_aux hq hr hqo hro hne e_base hk₀ e_quad T hT

public theorem quadratic_step_spectral_to_tile : Claim.quadratic_step_spectral_to_tile :=
  fun hbase hR_odd hp hpo hcop hlt T hT_odd hT_gt =>
    quadratic_step_spectral_to_tile_aux hbase hR_odd hp hpo hcop hlt T hT_odd hT_gt

public theorem quadratic_example_73_405 : Claim.quadratic_example_73_405 :=
  fun a n => quadratic_example_73_405_aux a n

end TruthMines.Results.OddFuglede
