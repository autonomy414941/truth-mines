module

public import TruthMines.VanDerWaerdenSeventeen.Blocks
public meta import Lean.Elab.Term

/-!
# Four-colour bases at lengths fourteen to sixteen

Recheck the character inputs of Kim, arXiv:2610.32000, §5. In order of
increasing length, the primitive roots used for the binary, cubic and
quartic characters are (3,6,6), (2,11,6) and (2,2,2).
-/

namespace TruthMines.VanDerWaerdenFiveColours

open VanDerWaerdenSeventeen

public meta def table (p h u : Nat) : Lean.Expr :=
  Lean.toExpr ((List.range h).map fun c => residueRow p h c u)

@[expose] public section

def rows (l : List ℕ) (c : ℕ) : ℕ := l[c]?.getD 0

private noncomputable def binaryFourteen := rows (by_elab return table 239873 2 3)
private noncomputable def binaryFifteen := rows (by_elab return table 608789 2 2)
private noncomputable def binarySixteen := rows (by_elab return table 1091339 2 2)

private def cubicFourteen := rows (by_elab return table 2551 3 6)
private def cubicFifteen := rows (by_elab return table 4201 3 11)
private def cubicSixteen := rows (by_elab return table 6949 3 2)

private def quarticShort := rows (by_elab return table 229 4 6)

private theorem four_of_blocks {m p q k : ℕ} (base : Avoids 2 m k)
    (three : Polychromatic p 3 k) (four : Polychromatic q 4 k) (hp : 0 < p) (hq : 0 < q) :
    Avoids 4 (q*(p*m)) k :=
  four.inflate (three.inflate (r := 3) base 1 hp (by decide) (by decide) (by decide))
    1 hq (by decide) (by decide) (by decide)

theorem cubic_block_fourteen : Polychromatic 2551 3 14 :=
  plain (check_sound (g := 6) (n := 12) (w := cubicFourteen)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem quartic_block_fourteen : Polychromatic 229 4 14 :=
  plain (check_sound (g := 6) (n := 8) (w := quarticShort)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem four_colours_fourteen : Avoids 4 1821674584650 14 := by
  have base : Avoids 2 3118350 14 :=
    binary_base (check_sound (p := 239873) (g := 3) (n := 18) (w := binaryFourteen)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  exact four_of_blocks base cubic_block_fourteen quartic_block_fourteen (by decide) (by decide)

theorem four_colours_fifteen : Avoids 4 8199418382363 15 := by
  have base : Avoids 2 8523047 15 :=
    binary_base (check_sound (p := 608789) (g := 2) (n := 20) (w := binaryFifteen)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  have three : Polychromatic 4201 3 15 :=
    plain (check_sound (g := 11) (n := 13) (w := cubicFifteen)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  have four : Polychromatic 229 4 15 :=
    plain (check_sound (g := 6) (n := 8) (w := quarticShort)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  exact four_of_blocks base three four (by decide) (by decide)

theorem four_colours_sixteen : Avoids 4 147996201625814 16 := by
  have base : Avoids 2 16370086 16 :=
    binary_base (check_sound (p := 1091339) (g := 2) (n := 21) (w := binarySixteen)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  have three : Polychromatic 6949 3 16 :=
    plain (check_sound (g := 2) (n := 13) (w := cubicSixteen)
      (by decide) (by decide +kernel))
      (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  have four : Polychromatic 1301 4 16 :=
    plain (check_sound (n := 11) (w := quartic)
      (by decide) (by decide +kernel)) quartic_generator (by decide)
  exact four_of_blocks base three four (by decide) (by decide)

end

end TruthMines.VanDerWaerdenFiveColours
