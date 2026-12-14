module

public import TruthMines.EdgeInducibility55.Canon8DataTables
public import TruthMines.EdgeInducibility55.Canon8DataWit7
public import TruthMines.EdgeInducibility55.Canon8DataWit8A0
public import TruthMines.EdgeInducibility55.Canon8DataWit8A1
public import TruthMines.EdgeInducibility55.Canon8DataWit8B0
public import TruthMines.EdgeInducibility55.Canon8DataWit8B1

/-!
# Assembled `4 → 5 → 6 → 7 → 8` Canonization Certificate (`Canon8Cert`)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EdgeInducibility55

def canon8Cert : Canon8Cert where
  g4    := c8_g4
  g5    := c8_g5
  g6    := c8_g6
  orb7  := c8_orb7
  orb8  := c8_orb8
  wit4  := c8_wit4
  wit5  := c8_wit5
  wit6  := c8_wit6
  wit7  := c8_wit7
  wit8A := .node c8_wit8A_L c8_wit8A_R
  wit8B := .node c8_wit8B_L c8_wit8B_R
  wit8C := c8_wit8C

theorem canon8Cert_valid : canon8Cert.valid = true := by
  have hT := c8_tables_valid
  simp only [Bool.and_eq_true] at hT
  rcases hT with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h12⟩
  have h9 := c8_wit7_valid
  have h10 : PTree.checkBounded (fun idx w =>
      checkWitnessEntry 8 true 6178 c8_orb8 (c8_orb7.lookup 0 (idx / 128) + (idx % 128) * 2097152) w)
      15 (.node c8_wit8A_L c8_wit8A_R) 0 1 = true := by
    simp [PTree.checkBounded, c8_wit8A_L_valid, c8_wit8A_R_valid]
  have h11 : PTree.checkBounded (fun k w =>
      let idx := 32768 + k
      checkWitnessEntry 8 true 6178 c8_orb8 (c8_orb7.lookup 0 (idx / 128) + (idx % 128) * 2097152) w)
      15 (.node c8_wit8B_L c8_wit8B_R) 0 1 = true := by
    simp [PTree.checkBounded, c8_wit8B_L_valid, c8_wit8B_R_valid]
  unfold Canon8Cert.valid canon8Cert
  dsimp only
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩

end TruthMines.EdgeInducibility55
