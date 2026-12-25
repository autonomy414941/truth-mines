module

public import TruthMines.Results.MorreyAnisotropicDM.Statement
import TruthMines.Results.MorreyAnisotropicDM.Basic
import TruthMines.Results.MorreyAnisotropicDM.AlgebraicFoundations
import TruthMines.Results.MorreyAnisotropicDM.QCImpRC
import TruthMines.Results.MorreyAnisotropicDM.HeatFlow
import TruthMines.Results.MorreyAnisotropicDM.ConeSeparation

/-!
# Proofs of Headline Claims for Divergence/Curl-Anisotropic Dacorogna–Marcellini Energies

This module proves every `Claim.<name>` defined in
`TruthMines.Results.MorreyAnisotropicDM.Statement`.
-/

namespace TruthMines.Results.MorreyAnisotropicDM

public theorem rankOneConvex_anisoDM_iff : Claim.rankOneConvex_anisoDM_iff :=
  fun {_} hα γ =>
    ⟨rankOneConvex_anisoDM_imp_threshold hα, fun hbd =>
      Quasiconvex.rankOneConvex (continuous_anisoDM _ γ)
        (threshold_imp_quasiconvex_anisoDM hα hbd)⟩

public theorem quasiconvex_anisoDM_iff : Claim.quasiconvex_anisoDM_iff :=
  fun {_} hα γ =>
    ⟨fun hqc => rankOneConvex_anisoDM_imp_threshold hα
      (Quasiconvex.rankOneConvex (continuous_anisoDM _ γ) hqc),
     threshold_imp_quasiconvex_anisoDM hα⟩

public theorem quasiconvex_anisoDM_iff_rankOneConvex :
    Claim.quasiconvex_anisoDM_iff_rankOneConvex :=
  fun {_} hα γ =>
    (quasiconvex_anisoDM_iff hα γ).trans (rankOneConvex_anisoDM_iff hα γ).symm

public theorem quasiconvex_not_polyconvex_at_sharp_boundary :
    Claim.quasiconvex_not_polyconvex_at_sharp_boundary := by
  intro α hα
  obtain ⟨hgt, heq⟩ := one_sub_abs_lt_sharpGammaPlus hα
  have hle : |α| ≤ 1 := le_of_lt hα
  exact ⟨(quasiconvex_anisoDM_iff hle _).mpr (le_of_eq heq),
    (rankOneConvex_anisoDM_iff hle _).mpr (le_of_eq heq),
    not_polyconvex_anisoDM hle (Or.inl hgt)⟩

public theorem not_in_biGL2_isotropic_plus_polyconvex_cone :
    Claim.not_in_biGL2_isotropic_plus_polyconvex_cone :=
  fun {_} hα hα0 => not_in_biGL2_isotropic_plus_polyconvex_cone_proof hα hα0

end TruthMines.Results.MorreyAnisotropicDM
