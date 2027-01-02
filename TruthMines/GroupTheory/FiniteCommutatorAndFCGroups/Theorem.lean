/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Statement

import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof.SchurBaer
import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof.DietzmannFC
import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof.NeumannBFC
import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof.HallConverse

set_option autoImplicit false

namespace TruthMines.GroupTheory.FiniteCommutatorAndFCGroups

public theorem baer_finite_lower_central_of_finite_upper_central_index.{u} :
    Claim.baer_finite_lower_central_of_finite_upper_central_index.{u} :=
  Proof.baer_finite_lower_central_of_finite_upper_central_index

public theorem dietzmann_finite_closure_of_finite_normal_periodic_subset.{u} :
    Claim.dietzmann_finite_closure_of_finite_normal_periodic_subset.{u} :=
  Proof.dietzmann_finite_closure_of_finite_normal_periodic_subset

public theorem fc_group_torsion_and_commutator_structure.{u} :
    Claim.fc_group_torsion_and_commutator_structure.{u} :=
  Proof.fc_group_torsion_and_commutator_structure

public theorem neumann_bfc_theorem.{u} :
    Claim.neumann_bfc_theorem.{u} :=
  Proof.neumann_bfc_theorem

public theorem hall_finite_upper_central_index_of_finite_lower_central.{u} :
    Claim.hall_finite_upper_central_index_of_finite_lower_central.{u} :=
  Proof.hall_finite_upper_central_index_of_finite_lower_central

end TruthMines.GroupTheory.FiniteCommutatorAndFCGroups
