module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette
public import TruthMines.VanDerWaerden17.Windows

/-!
# Dilation of covered windows

Primitive-root certificates for the length-17 primes `2899861`, `5557`, `1301`, and `61`, built on
`TruthMines.Core.Combinatorics.VanDerWaerden.Palette`.
-/

@[expose] public section

namespace TruthMines.VanDerWaerden17

export TruthMines.Core.Combinatorics.VanDerWaerden (Generator certify)

namespace Generator
export TruthMines.Core.Combinatorics.VanDerWaerden.Generator (power)
end Generator

namespace Windows
export TruthMines.Core.Combinatorics.VanDerWaerden.Windows (progression)
end Windows

theorem binary_generator : Generator 2899861 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem cubic_generator : Generator 5557 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem quartic_generator : Generator 1301 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem quintic_generator : Generator 61 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

end TruthMines.VanDerWaerden17
