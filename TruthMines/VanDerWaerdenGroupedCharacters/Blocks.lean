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

open VanDerWaerden17
open VanDerWaerdenFiveColours (rows table)

private def leftCubic22 := rows (by_elab return table 547 3 2)
private def rightCubic22 := rows (by_elab return table 211 3 29)
private def leftQuintic25 := rows (by_elab return table 71 5 7)
private def rightQuintic25 := rows (by_elab return table 11 5 8)
private def leftQuintic28 := rows (by_elab return table 241 5 7)
private def rightQuintic28 := rows (by_elab return table 31 5 17)

theorem cubic_22 : Polychromatic 115417 3 22 :=
  sum_block (p := 547) (q := 211) (by decide) (by decide)
    (check_sound (n := 10) (g := 2) (w := leftCubic22) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 8) (g := 29) (w := rightCubic22) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

theorem quintic_25 : Polychromatic 781 5 25 :=
  sum_block (p := 71) (q := 11) (by decide) (by decide)
    (check_sound (n := 7) (g := 7) (w := leftQuintic25) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 4) (g := 8) (w := rightQuintic25) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

theorem quintic_28 : Polychromatic 7471 5 28 :=
  sum_block (p := 241) (q := 31) (by decide) (by decide)
    (check_sound (n := 8) (g := 7) (w := leftQuintic28) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 5) (g := 17) (w := rightQuintic28) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

/- Remaining input blocks from Kim, §5. -/

private noncomputable def quartic22 := rows (by_elab return table 4021 4 2)
private noncomputable def cubic25 := rows (by_elab return table 576727 3 3)
private noncomputable def quartic25 := rows (by_elab return table 18149 4 2)

theorem quartic_22 : Polychromatic 4021 4 22 :=
  plain (check_sound (n := 12) (g := 2) (w := quartic22) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem cubic_25 : Polychromatic 576727 3 25 :=
  plain (check_sound (n := 20) (g := 3) (w := cubic25) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem quartic_25 : Polychromatic 18149 4 25 :=
  plain (check_sound (n := 15) (g := 2) (w := quartic25) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

end TruthMines.VanDerWaerdenGroupedCharacters
