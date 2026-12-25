module

public import TruthMines.Results.BondyLongestCycle.Statement
import TruthMines.Results.BondyLongestCycle.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.BondyLongestCycle

universe u

public theorem localBondyLongestCycleFour_proved :
    Claim.localBondyLongestCycleFour_proved := by
  intro _ _ _ _ _ _ _ _ hSys hDeg hOrder
  exact local_bondy_longest_cycle_four_aux hSys hDeg hOrder

public theorem globalBondyLongestCycleFour_proved :
    Claim.globalBondyLongestCycleFour_proved := by
  intro _ _ _ _ _ _ hConn hOrder hLong
  exact global_bondy_longest_cycle_four_minDegree_aux hConn hOrder hLong

public theorem local_bondy_longest_cycle_four :
    Claim.local_bondy_longest_cycle_four.{u} := by
  intro _ _ _ _ _ _ _ _ hSys hDeg hOrder
  exact local_bondy_longest_cycle_four_aux hSys hDeg hOrder

public theorem local_bondy_longest_cycle_four_path :
    Claim.local_bondy_longest_cycle_four_path.{u} := by
  intro _ _ _ _ _ _ _ _ hSys hDeg hOrder _ hPath
  exact local_bondy_longest_cycle_four_path_aux hSys hDeg hOrder hPath

public theorem global_bondy_longest_cycle_four :
    Claim.global_bondy_longest_cycle_four.{u} := by
  intro _ _ _ _ _ _ _ hConn hDeg hOrder hLong
  exact global_bondy_longest_cycle_four_aux hConn hDeg hOrder hLong

public theorem global_bondy_longest_cycle_four_maxPathVertices :
    Claim.global_bondy_longest_cycle_four_maxPathVertices.{u} := by
  intro _ _ _ _ _ _ _ hConn hDeg hOrder hLong
  exact global_bondy_longest_cycle_four_maxPathVertices_aux hConn hDeg hOrder hLong

public theorem global_bondy_longest_cycle_four_minDegree :
    Claim.global_bondy_longest_cycle_four_minDegree.{u} := by
  intro _ _ _ _ _ _ hConn hOrder hLong
  exact global_bondy_longest_cycle_four_minDegree_aux hConn hOrder hLong

end TruthMines.Results.BondyLongestCycle
