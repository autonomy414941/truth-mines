module

public import TruthMines.Results.ZetaMultiplicity.Statement
import TruthMines.Results.ZetaMultiplicity.Density
import TruthMines.Results.ZetaMultiplicity.AllMultiplicities
import TruthMines.Results.ZetaMultiplicity.CriticalOrders
import TruthMines.Results.ZetaMultiplicity.ProjectiveZeros
import TruthMines.Results.ZetaMultiplicity.OrbitOrders
import TruthMines.Results.ZetaMultiplicity.ProjectiveSpecialOrders

/-!
# Proofs for High Multiplicities of Dedekind Zeta Zeros
-/

namespace TruthMines.Results.ZetaMultiplicity

public theorem split_density : Claim.split_density :=
  fun ρ hρ hq => TruthMines.ZetaMultiplicity.Split.density ρ hρ hq

public theorem split_unbounded : Claim.split_unbounded :=
  fun ρ hρ hq T => TruthMines.ZetaMultiplicity.Split.unbounded ρ hρ hq T

public theorem split_high_zeros : Claim.split_high_zeros :=
  fun ρ hρ hq T => TruthMines.ZetaMultiplicity.Split.high_zeros ρ hρ hq T

public theorem split_constituent_density : Claim.split_constituent_density :=
  fun ρ hρ H i => TruthMines.ZetaMultiplicity.Split.constituent_density ρ hρ H i

public theorem zeta_specification : Claim.zeta_specification :=
  fun K _ _ => TruthMines.ZetaMultiplicity.zeta_specification K

public theorem split_frequent_constituent : Claim.split_frequent_constituent :=
  fun ρ hρ H i _ hZ => TruthMines.ZetaMultiplicity.Split.frequent_constituent ρ hρ H i hZ

public theorem odd_projective_square : Claim.odd_projective_square :=
  fun ρ hρ hq _ hZ => TruthMines.ZetaMultiplicity.Odd.projective_square ρ hρ hq hZ

public theorem odd_projective_ternary : Claim.odd_projective_ternary :=
  fun ρ hρ _ hq _ hZ => TruthMines.ZetaMultiplicity.Odd.projective_ternary ρ hρ hq hZ

public theorem odd_frequent_irreducible : Claim.odd_frequent_irreducible :=
  fun ρ hρ _ _ hq hf i _ hZ =>
    TruthMines.ZetaMultiplicity.Odd.frequent_irreducible ρ hρ hq hf i hZ

public theorem split_field_orders : Claim.split_field_orders :=
  fun ρ hρ _ _ _ hf hq hr hd he hZ =>
    TruthMines.ZetaMultiplicity.Split.field_orders ρ hρ hf hq hr hd he hZ

public theorem wreath_permutation_orders : Claim.wreath_permutation_orders :=
  fun ρ hρ hp hn hZ =>
    TruthMines.ZetaMultiplicity.Wreath.permutation_orders ρ hρ hp hn hZ

public theorem odd_regular_orders : Claim.odd_regular_orders :=
  fun ρ hρ hq hl _ hZ => TruthMines.ZetaMultiplicity.Odd.regular_orders ρ hρ hq hl hZ

public theorem odd_dihedral_fixed_orders : Claim.odd_dihedral_fixed_orders :=
  fun ρ hρ _ _ hq => TruthMines.ZetaMultiplicity.Odd.dihedral_fixed_orders ρ hρ hq

public theorem odd_tetrahedral_orders : Claim.odd_tetrahedral_orders :=
  fun ρ hρ _ _ hq => TruthMines.ZetaMultiplicity.Odd.tetrahedral_orders ρ hρ hq

end TruthMines.Results.ZetaMultiplicity
