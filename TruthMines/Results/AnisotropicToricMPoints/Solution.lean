module

public import TruthMines.Results.AnisotropicToricMPoints.Statement
import TruthMines.Results.AnisotropicToricMPoints.Main

namespace TruthMines.Results.AnisotropicToricMPoints

public theorem anisotropic_toric_quasi_campana_manin_power_saving :
    Claim.anisotropic_toric_quasi_campana_manin_power_saving :=
  fun {_K _E _M _R} _ _ _ _ _ _ _ ρ h_aniso _ _ _ fan {_m} hm_pos hm_gal h_nef
      {_M_mult} hM {_S} hS_fin hS_bad =>
    anisotropic_toric_quasi_campana_manin_power_saving_impl
      ρ h_aniso fan hm_pos hm_gal h_nef hM hS_fin hS_bad

public theorem anisotropic_toric_quasi_campana_manin_asymptotic :
    Claim.anisotropic_toric_quasi_campana_manin_asymptotic :=
  fun {_K _E _M _R} _ _ _ _ _ _ _ ρ h_aniso _ _ _ fan {_m} hm_pos hm_gal h_nef
      {_M_mult} hM {_S} hS_fin hS_bad =>
    anisotropic_toric_quasi_campana_manin_asymptotic_impl
      ρ h_aniso fan hm_pos hm_gal h_nef hM hS_fin hS_bad

public theorem anisotropic_toric_campana_manin_power_saving :
    Claim.anisotropic_toric_campana_manin_power_saving :=
  fun {_K _E _M _R} _ _ _ _ _ _ _ ρ h_aniso _ _ _ fan {_m} hm_pos hm_gal h_nef
      {_S} hS_fin hS_bad =>
    anisotropic_toric_campana_manin_power_saving_impl
      ρ h_aniso fan hm_pos hm_gal h_nef hS_fin hS_bad

public theorem anisotropic_toric_darmon_manin_power_saving :
    Claim.anisotropic_toric_darmon_manin_power_saving :=
  fun {_K _E _M _R} _ _ _ _ _ _ _ ρ h_aniso _ _ _ fan {_m} hm_pos hm_gal h_nef
      {_S} hS_fin hS_bad =>
    anisotropic_toric_darmon_manin_power_saving_impl
      ρ h_aniso fan hm_pos hm_gal h_nef hS_fin hS_bad

public theorem anisotropic_toric_weak_campana_manin_power_saving :
    Claim.anisotropic_toric_weak_campana_manin_power_saving :=
  fun {_K _E _M _R} _ _ _ _ _ _ _ ρ h_aniso _ _ _ fan {_m} hm_pos hm_gal h_nef
      {_S} hS_fin hS_bad =>
    anisotropic_toric_weak_campana_manin_power_saving_impl
      ρ h_aniso fan hm_pos hm_gal h_nef hS_fin hS_bad

public theorem blownUpP3_cyclotomic5_logFano_jump_witness :
    Claim.blownUpP3_cyclotomic5_logFano_jump_witness :=
  blownUpP3_cyclotomic5_logFano_jump_witness_impl

end TruthMines.Results.AnisotropicToricMPoints
