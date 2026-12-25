module

public import TruthMines.Results.MooreGraphDegree57.Statement
import TruthMines.Results.MooreGraphDegree57.NonabelianAutomorphisms

/-!
# Solution: Degree-57 Moore Graph Automorphism, Spectral, and Geodetic Obstructions
-/

set_option autoImplicit false

public section

namespace TruthMines.Results.MooreGraphDegree57

theorem mooreGraphDegree57NoAbelianOrder135 :
    Claim.mooreGraphDegree57NoAbelianOrder135 :=
  fun _ _ _ _ _ hG =>
    ⟨fun _ _ _ _ hA φ hφ => hG.no_commGroup_card_135_injective hA φ hφ,
     fun g => hG.orderOf_aut_ne_135 g⟩

theorem mooreGraphDegree57BrauerAndNonabelianExclusions :
    Claim.mooreGraphDegree57BrauerAndNonabelianExclusions :=
  fun _ _ _ _ _ hG =>
    ⟨hG.odd_natCard_aut,
     fun _ hg7 => ⟨hG.order7_brauer_displacement hg7, hG.order7_a0_unconditional hg7⟩,
     fun _ hg11 => hG.order11_brauer_displacement hg11,
     fun _ hg13 => hG.order13_brauer_displacement hg13,
     fun _ hg19 => hG.order19_brauer_displacement hg19,
     fun _ hg55 => hG.order55_fixSet_card hg55,
     fun g =>
       ⟨hG.no_involution g, hG.orderOf_aut_ne_21 g, hG.orderOf_aut_ne_39 g,
        hG.orderOf_aut_ne_49 g, hG.orderOf_aut_ne_57 g, hG.orderOf_aut_ne_75 g,
        hG.orderOf_aut_ne_147 g, hG.orderOf_aut_ne_171 g, hG.orderOf_aut_ne_275 g,
        hG.orderOf_aut_ne_375 g⟩,
     fun _ _ _ hH hexp φ hφ => hG.no_group_card_171_exponent_57_injective hH hexp φ hφ,
     fun _ _ φ hφ _ hx => hG.no_order49_in_group_injective φ hφ hx,
     fun _ _ _ hH φ hφ => hG.card_75_sylow3_count_eq_25 hH φ hφ,
     fun _ _ _ hH φ hφ => hG.card_375_sylow3_count_eq_25 hH φ hφ,
     fun _ _ _ hA φ hφ => hG.no_commGroup_card_275_injective hA φ hφ,
     fun _ _ _ hH ⟨_, hy⟩ φ hφ => hG.no_group_card_275_with_order25_injective hH hy φ hφ⟩

theorem mooreGraphDegree57SpectralAndGeodeticBounds :
    Claim.mooreGraphDegree57SpectralAndGeodeticBounds :=
  ⟨fun _ _ _ _ _ _ hG => hG.degree_mem,
   fun _ _ _ _ _ hG =>
     ⟨fun g => hG.a1_le_500 g,
      fun g _ _ hm hgm htm => hG.a0_a1_pow_coprime g hm hgm htm,
      fun _ hg3 => hG.order3_fixSet_petersen hg3,
      fun g hg5 => by
        rcases hG.order5_fixSet_card hg5 with h0 | ⟨h5, _⟩ | h50
        · exact Or.inl h0
        · exact Or.inr (Or.inl h5)
        · exact Or.inr (Or.inr h50)⟩⟩

end TruthMines.Results.MooreGraphDegree57
