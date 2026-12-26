module

public import TruthMines.Results.LacunarySeries.Statement
import TruthMines.Results.LacunarySeries.Derivatives
import TruthMines.Results.LacunarySeries.Independence
import TruthMines.Results.LacunarySeries.Ideal
import TruthMines.Results.LacunarySeries.Realization.Theorem
import TruthMines.Results.LacunarySeries.Resonance.Ideal
import TruthMines.Results.LacunarySeries.Resonance.Jets
import TruthMines.Results.LacunarySeries.Resonance.Common

/-!
# Solution: Algebraic independence, relation ideals, realization, and resonance for Hadamard gap series
-/

noncomputable section

namespace TruthMines.Results.LacunarySeries

open TruthMines.LacunarySeries

public theorem algebraicIndependent_derivatives : Claim.algebraicIndependent_derivatives :=
  fun σ hα h hs hu hne hc =>
    TruthMines.LacunarySeries.algebraicIndependent_derivatives σ hα h hs hu hne hc

public theorem algebraicIndependent_moments : Claim.algebraicIndependent_moments :=
  fun σ hα h hs hu hne hc =>
    TruthMines.LacunarySeries.algebraicIndependent_moments σ hα h hs hu hne hc

public theorem affine_iff : Claim.affine_iff :=
  fun hz hu hb I c a => TruthMines.LacunarySeries.affine_iff hz hu hb I c a

public theorem alphabet_relation_ideal : Claim.alphabet_relation_ideal :=
  fun hz hu hb => TruthMines.LacunarySeries.alphabet_relation_ideal hz hu hb

public theorem realize : Claim.realize :=
  fun hb hc => TruthMines.LacunarySeries.Realization.realize hb hc

public theorem weighted_relation_ideal : Claim.weighted_relation_ideal :=
  fun hz hu hq hd hsep => TruthMines.LacunarySeries.Resonance.weighted_relation_ideal hz hu hq hd hsep

public theorem derivative_relation_ideal : Claim.derivative_relation_ideal :=
  fun hz hu hb hsep => TruthMines.LacunarySeries.Resonance.derivative_relation_ideal hz hu hb hsep

public theorem derivatives_iff : Claim.derivatives_iff :=
  fun hz hu hb hsep => TruthMines.LacunarySeries.Resonance.derivatives_iff hz hu hb hsep

public theorem common_affine : Claim.common_affine :=
  fun hz hu hb I c => TruthMines.LacunarySeries.Resonance.common_affine hz hu hb I c

public theorem common_derivatives_iff : Claim.common_derivatives_iff :=
  fun hz hu hb => TruthMines.LacunarySeries.Resonance.common_derivatives_iff hz hu hb

end TruthMines.Results.LacunarySeries
