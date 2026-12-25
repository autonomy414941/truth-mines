module

public import TruthMines.Results.ChvatalToughnessRelaxations.Statement
import TruthMines.Results.ChvatalToughnessRelaxations.ChordalTwinSunResistanceRecord

set_option autoImplicit false

namespace TruthMines.Results.ChvatalToughnessRelaxations

public theorem chordal13Over8MinusEpsToughNonRNTheorem_proved :
    Claim.chordal13Over8MinusEpsToughNonRNTheorem_proved := by
  intro ε hε
  obtain ⟨l, hl2, hchord, htough, hnoRN⟩ := chordal_13_div_8_minus_eps_tough_non_RN hε
  exact ⟨l, hl2, hchord, htough, hnoRN,
    (not_isFractionalHamiltonianCycle_twinSunJoinGraph (l := l) (by omega)).2⟩

public theorem multiPortSunJoin13Over8CeilingObstruction_proved :
    Claim.multiPortSunJoin13Over8CeilingObstruction_proved := by
  intro p r sp l m hsp_pos hsp_lt hr hm hl
  obtain ⟨h1, h2⟩ := multiPortSunJoin_toughness_ceiling_obstruction hsp_pos hsp_lt hr hm hl
  exact ⟨isChordalGraph_multiPortSunJoinGraph p r sp l m, h1, h2⟩

end TruthMines.Results.ChvatalToughnessRelaxations
