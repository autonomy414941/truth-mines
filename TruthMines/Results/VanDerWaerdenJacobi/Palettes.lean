module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette
public meta import Lean.Elab.Term

/-!
# Character blocks for the multicolour bounds

The plain blocks are from Kim, arXiv:2610.32000, §5. At lengths 27 and 28 we
also use a five-label block of period 3155 (`twist_block` on the character of
order five modulo 631).
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerdenJacobi

open TruthMines.Core.Combinatorics.VanDerWaerden

export TruthMines.Core.Combinatorics.VanDerWaerden (twist_block)

private noncomputable def cubic20 := rows (by_elab return table 77431 3 3)

theorem cubic_20 : Polychromatic 77431 3 20 :=
  plain (check_sound (p := 77431) (g := 3) (n := 17) (w := cubic20)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quartic20 := rows (by_elab return table 2789 4 2)

theorem quartic_20 : Polychromatic 2789 4 20 :=
  plain (check_sound (p := 2789) (g := 2) (n := 12) (w := quartic20)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quintic20 := rows (by_elab return table 631 5 3)

theorem quintic_20 : Polychromatic 631 5 20 :=
  plain (check_sound (p := 631) (g := 3) (n := 10) (w := quintic20)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def cubic24 := rows (by_elab return table 246187 3 2)

theorem cubic_24 : Polychromatic 246187 3 24 :=
  plain (check_sound (p := 246187) (g := 2) (n := 18) (w := cubic24)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quartic24 := rows (by_elab return table 11093 4 2)

theorem quartic_24 : Polychromatic 11093 4 24 :=
  plain (check_sound (p := 11093) (g := 2) (n := 14) (w := quartic24)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quintic24 := rows (by_elab return table 701 5 2)

theorem quintic_24 : Polychromatic 701 5 24 :=
  plain (check_sound (p := 701) (g := 2) (n := 10) (w := quintic24)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def cubic28 := rows (by_elab return table 1376317 3 11)

theorem cubic_28 : Polychromatic 1376317 3 28 :=
  plain (check_sound (p := 1376317) (g := 11) (n := 21) (w := cubic28)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quartic28 := rows (by_elab return table 37049 4 6)

theorem quartic_28 : Polychromatic 37049 4 28 :=
  plain (check_sound (p := 37049) (g := 6) (n := 16) (w := quartic28)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem quintic_27 : Polychromatic 3155 5 27 :=
  twist_block (check_sound (p := 631) (g := 3) (n := 10) (w := quintic20)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (by decide) (by decide) (by decide)

private noncomputable def sextic27 := rows (by_elab return table 1447 6 3)

theorem sextic_27 : Polychromatic 1447 6 27 :=
  plain (check_sound (p := 1447) (g := 3) (n := 11) (w := sextic27)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

end TruthMines.Results.VanDerWaerdenJacobi
