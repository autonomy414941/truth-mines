module

public import TruthMines.Results.TreewidthHomomorphismBounds.Statement
import TruthMines.Results.TreewidthHomomorphismBounds.TreewidthHomEquivalence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TreewidthHomomorphismBounds

public theorem coloredKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le :
    Claim.coloredKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le :=
  fun {_ _} hk {_ _ _ _} G₁ G₂ h₁ h₂ =>
    coloredKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le_aux hk G₁ G₂ h₁ h₂

public theorem coloredPureKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le :
    Claim.coloredPureKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le :=
  fun {_ _} hk {_ _ _ _} G₁ G₂ h₁ h₂ =>
    coloredPureKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le_aux hk G₁ G₂ h₁ h₂

public theorem kwlDistinguishable_iff_exists_treewidth_hom_ne_le :
    Claim.kwlDistinguishable_iff_exists_treewidth_hom_ne_le :=
  fun {_ _} hk {_ _ _ _} G₁ G₂ h₁ h₂ =>
    kwlDistinguishable_iff_exists_treewidth_hom_ne_le_aux hk G₁ G₂ h₁ h₂

public theorem pureKwlDistinguishable_iff_exists_treewidth_hom_ne_le :
    Claim.pureKwlDistinguishable_iff_exists_treewidth_hom_ne_le :=
  fun {_ _} hk {_ _ _ _} G₁ G₂ h₁ h₂ =>
    pureKwlDistinguishable_iff_exists_treewidth_hom_ne_le_aux hk G₁ G₂ h₁ h₂

end TruthMines.Results.TreewidthHomomorphismBounds
