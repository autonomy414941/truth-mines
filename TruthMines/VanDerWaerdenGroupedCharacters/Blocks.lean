module

public import TruthMines.VanDerWaerdenGroupedCharacters.Sums
public import TruthMines.VanDerWaerdenFiveColours.Bases

/-!
# Three two-prime blocks

Each row set comes from powers of the indicated primitive root, grouped
by the exponent modulo the number of labels. Add the indices for the two
primes, using index zero at a zero residue.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenGroupedCharacters

open VanDerWaerdenSeventeen
open VanDerWaerdenFiveColours (rows table)

private def leftCubic := rows (by_elab return table 547 3 2)
private def rightCubic := rows (by_elab return table 211 3 29)
private def leftQuintic := rows (by_elab return table 71 5 7)
private def rightQuintic := rows (by_elab return table 11 5 8)
private def leftLarge := rows (by_elab return table 241 5 7)
private def rightLarge := rows (by_elab return table 31 5 17)

theorem cubic_twenty_two : Polychromatic 115417 3 22 :=
  sum_block (p := 547) (q := 211) (by decide) (by decide)
    (check_sound (n := 10) (g := 2) (w := leftCubic) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 8) (g := 29) (w := rightCubic) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

theorem quintic_twenty_five : Polychromatic 781 5 25 :=
  sum_block (p := 71) (q := 11) (by decide) (by decide)
    (check_sound (n := 7) (g := 7) (w := leftQuintic) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 4) (g := 8) (w := rightQuintic) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

theorem quintic_twenty_eight : Polychromatic 7471 5 28 :=
  sum_block (p := 241) (q := 31) (by decide) (by decide)
    (check_sound (n := 8) (g := 7) (w := leftLarge) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 5) (g := 17) (w := rightLarge) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

/- Remaining input blocks from Kim, §5. -/

private noncomputable def quarticShort := rows (by_elab return table 4021 4 2)
private noncomputable def cubicLong := rows (by_elab return table 576727 3 3)
private noncomputable def quarticLong := rows (by_elab return table 18149 4 2)

theorem quartic_twenty_two : Polychromatic 4021 4 22 :=
  plain (check_sound (n := 12) (g := 2) (w := quarticShort) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem cubic_twenty_five : Polychromatic 576727 3 25 :=
  plain (check_sound (n := 20) (g := 3) (w := cubicLong) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem quartic_twenty_five : Polychromatic 18149 4 25 :=
  plain (check_sound (n := 15) (g := 2) (w := quarticLong) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

end TruthMines.VanDerWaerdenGroupedCharacters
