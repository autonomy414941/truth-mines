module

public import TruthMines.Results.VectorGroupMPoints.Statement
import TruthMines.Results.VectorGroupMPoints.Main

namespace TruthMines.Results.VectorGroupMPoints

public theorem finrank_vectorGroupPoint :
    Claim.finrank_vectorGroupPoint :=
  fun {_F _E _R} _ _ _ _ _ _ _ V =>
    finrank_vectorGroupPoint_impl V

public theorem vectorPicardRank_eq_boundaryOrbitCount :
    Claim.vectorPicardRank_eq_boundaryOrbitCount :=
  fun {_F _E _R} _ _ _ _ _ V =>
    vectorPicardRank_eq_boundaryOrbitCount_impl V

public theorem vector_group_quasi_campana_manin_power_saving :
    Claim.vector_group_quasi_campana_manin_power_saving :=
  fun {_F _E _R} _ _ _ _ _ _ _ _ _ V {_m} hm_pos hm_gal {_lam} {_a} h_pol
      {_M_mult} hM {_S} hS_fin hS_bad =>
    vector_group_quasi_campana_manin_power_saving_impl
      V hm_pos hm_gal h_pol hM hS_fin hS_bad

public theorem vector_group_quasi_campana_manin_asymptotic :
    Claim.vector_group_quasi_campana_manin_asymptotic :=
  fun {_F _E _R} _ _ _ _ _ _ _ _ _ V {_m} hm_pos hm_gal {_lam} {_a} h_pol
      {_M_mult} hM {_S} hS_fin hS_bad =>
    vector_group_quasi_campana_manin_asymptotic_impl
      V hm_pos hm_gal h_pol hM hS_fin hS_bad

public theorem vector_group_campana_manin_power_saving :
    Claim.vector_group_campana_manin_power_saving :=
  fun {_F _E _R} _ _ _ _ _ _ _ _ _ V {_m} hm_pos hm_gal {_lam} {_a} h_pol
      {_S} hS_fin hS_bad =>
    vector_group_campana_manin_power_saving_impl
      V hm_pos hm_gal h_pol hS_fin hS_bad

public theorem vector_group_darmon_manin_power_saving :
    Claim.vector_group_darmon_manin_power_saving :=
  fun {_F _E _R} _ _ _ _ _ _ _ _ _ V {_m} hm_pos hm_gal {_lam} {_a} h_pol
      {_S} hS_fin hS_bad =>
    vector_group_darmon_manin_power_saving_impl
      V hm_pos hm_gal h_pol hS_fin hS_bad

public theorem vector_group_weak_campana_manin_power_saving :
    Claim.vector_group_weak_campana_manin_power_saving :=
  fun {_F _E _R} _ _ _ _ _ _ _ _ _ V {_m} hm_pos hm_gal {_lam} {_a} h_pol
      {_S} hS_fin hS_bad =>
    vector_group_weak_campana_manin_power_saving_impl
      V hm_pos hm_gal h_pol hS_fin hS_bad

public theorem nonsplit_multiprojective_vector_jump_witness :
    Claim.nonsplit_multiprojective_vector_jump_witness :=
  nonsplit_multiprojective_vector_jump_witness_impl

end TruthMines.Results.VectorGroupMPoints
