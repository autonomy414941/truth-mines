module

public import TruthMines.Results.Evasiveness10Vertices.Statement
import TruthMines.Results.Evasiveness10Vertices.EngstromOrbits
import TruthMines.Results.Evasiveness10Vertices.TwoK5CoreProof
import TruthMines.Results.Evasiveness10Vertices.Level1Proof

/-!
# Proofs for Ten-Vertex Graph Complex Evasiveness (Fixed-Point Values and Engström Orbits)
-/

namespace TruthMines.Results.Evasiveness10Vertices

private theorem ofMask_twoK5 : ofMask 210553219741031217439442641236 = twoK5 := by
  funext a b
  revert a b
  decide +kernel

private theorem ofMask_k55 : ofMask 422962444173711663718899996330 = k55 := by
  funext a b
  revert a b
  decide +kernel

public theorem tau_moves_circ_two : Claim.tau_moves_circ_two :=
  tau_moves_circ_two_proof

public theorem tau_moves_circ_four : Claim.tau_moves_circ_four :=
  tau_moves_circ_four_proof

public theorem pentagons_cover : Claim.pentagons_cover :=
  pentagons_cover_proof

public theorem rho_keeps : Claim.rho_keeps :=
  rho_keeps_proof

public theorem tau_keeps : Claim.tau_keeps :=
  tau_keeps_proof

public theorem keeps_circ_one : Claim.keeps_circ_one :=
  keeps_circ_one_proof

public theorem no_edge_from_circ_one_to_circ_three : Claim.no_edge_from_circ_one_to_circ_three :=
  no_edge_from_circ_one_to_circ_three_proof

public theorem twoK5_face_and_k55_not_face : Claim.twoK5_face_and_k55_not_face := by
  intro Δ hΔ hE
  have h := twoK5Core.decided_values twoK5CoreConditions twoK5CoreConditions_eq
    twoK5CoreTrees twoK5CoreDecided twoK5CoreDecided_eq twoK5Core_checked hΔ hE
  have h1 := h (48541196103660935219628250662, true) (by decide)
  have h2 := h (584974467811081945938714386904, false) (by decide)
  have e1 : mapsOnto 8975624130 210553219741031217439442641236
      48541196103660935219628250662 = true := by decide +kernel
  have e2 : mapsOnto 8975624130 422962444173711663718899996330
      584974467811081945938714386904 = true := by decide +kernel
  rw [← ofMask_twoK5, ← ofMask_k55, face_of_mapsOnto hΔ e1, face_of_mapsOnto hΔ e2]
  exact ⟨h1, h2⟩

public theorem twoK5Core_size : Claim.twoK5Core_size := by
  unfold Claim.twoK5Core_size
  decide

public theorem level1_values : Claim.level1_values := by
  intro Δ hΔ hE
  exact level1.decided_values level1Conditions level1Conditions_eq level1Trees
    level1Decided level1Decided_eq level1_checked hΔ hE

public theorem level1_size : Claim.level1_size := by
  unfold Claim.level1_size
  decide +kernel

end TruthMines.Results.Evasiveness10Vertices
