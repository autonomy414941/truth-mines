module

public import TruthMines.Results.NormFormCampanaManin.Statement
import TruthMines.Results.NormFormCampanaManin.Main

namespace TruthMines.Results.NormFormCampanaManin

public theorem weak_campana_log_manin_power_saving :
    Claim.weak_campana_log_manin_power_saving :=
  fun {_K _E _ι} _ _ _ _ _ _ _ _ hd ω {_m} hm {_S} hS_fin hS_bad =>
    weak_campana_log_manin_power_saving_impl hd ω hm hS_fin hS_bad

public theorem weak_campana_log_manin_asymptotic :
    Claim.weak_campana_log_manin_asymptotic :=
  fun {_K _E _ι} _ _ _ _ _ _ _ _ hd ω {_m} hm {_S} hS_fin hS_bad =>
    weak_campana_log_manin_asymptotic_impl hd ω hm hS_fin hS_bad

public theorem powerful_values_norm_form_power_saving :
    Claim.powerful_values_norm_form_power_saving :=
  fun {_E _ι} _ _ _ _ _ hd ωℤ {_m} hm =>
    powerful_values_norm_form_power_saving_impl hd ωℤ hm

public theorem powerful_values_norm_form_asymptotic :
    Claim.powerful_values_norm_form_asymptotic :=
  fun {_E _ι} _ _ _ _ _ hd ωℤ {_m} hm =>
    powerful_values_norm_form_asymptotic_impl hd ωℤ hm

end TruthMines.Results.NormFormCampanaManin
