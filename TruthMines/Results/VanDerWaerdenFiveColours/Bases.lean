module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette
public meta import Lean.Elab.Term

/-!
# Four-colour bases at lengths 14 to 16

Recheck the character inputs of Kim, arXiv:2610.32000, §5. In order of
increasing length, the primitive roots used for the binary, cubic and
quartic characters are (3,6,6), (2,11,6) and (2,2,2).
-/

namespace TruthMines.Results.VanDerWaerdenFiveColours

open TruthMines.Core.Combinatorics.VanDerWaerden

export TruthMines.Core.Combinatorics.VanDerWaerden (table)

@[expose] public section

export TruthMines.Core.Combinatorics.VanDerWaerden (rows)

private noncomputable def binary14 := rows (by_elab return table 239873 2 3)
private noncomputable def binary15 := rows (by_elab return table 608789 2 2)
private noncomputable def binary16 := rows (by_elab return table 1091339 2 2)

private def cubic14 := rows (by_elab return table 2551 3 6)
private def cubic15 := rows (by_elab return table 4201 3 11)
private def cubic16 := rows (by_elab return table 6949 3 2)

private def quarticShort := rows (by_elab return table 229 4 6)
private def quartic16 := rows (by_elab return table 1301 4 2)

private theorem four_of_blocks {m p q k : ℕ} (base : Avoids 2 m k)
    (three : Polychromatic p 3 k) (four : Polychromatic q 4 k) (hp : 0 < p) (hq : 0 < q) :
    Avoids 4 (q * (p * m)) k :=
  four.inflate (three.inflate (r := 3) base 1 hp (by decide) (by decide) (by decide))
    1 hq (by decide) (by decide) (by decide)

theorem cubic_block_14 : Polychromatic 2551 3 14 :=
  plain (check_sound (g := 6) (n := 12) (w := cubic14)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem quartic_block_14 : Polychromatic 229 4 14 :=
  plain (check_sound (g := 6) (n := 8) (w := quarticShort)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem four_colours_14 : Avoids 4 1821674584650 14 := by
  have base : Avoids 2 3118350 14 :=
    binary_base (check_sound (p := 239873) (g := 3) (n := 18) (w := binary14)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  exact four_of_blocks base cubic_block_14 quartic_block_14 (by decide) (by decide)

theorem four_colours_15 : Avoids 4 8199418382363 15 := by
  have base : Avoids 2 8523047 15 :=
    binary_base (check_sound (p := 608789) (g := 2) (n := 20) (w := binary15)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  have three : Polychromatic 4201 3 15 :=
    plain (check_sound (g := 11) (n := 13) (w := cubic15)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  have four : Polychromatic 229 4 15 :=
    plain (check_sound (g := 6) (n := 8) (w := quarticShort)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  exact four_of_blocks base three four (by decide) (by decide)

theorem four_colours_16 : Avoids 4 147996201625814 16 := by
  have base : Avoids 2 16370086 16 :=
    binary_base (check_sound (p := 1091339) (g := 2) (n := 21) (w := binary16)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  have three : Polychromatic 6949 3 16 :=
    plain (check_sound (g := 2) (n := 13) (w := cubic16)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  have four : Polychromatic 1301 4 16 :=
    plain (check_sound (g := 2) (n := 11) (w := quartic16)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  exact four_of_blocks base three four (by decide) (by decide)

end

end TruthMines.Results.VanDerWaerdenFiveColours
