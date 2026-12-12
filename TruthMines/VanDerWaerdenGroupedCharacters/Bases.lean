module

public import TruthMines.VanDerWaerdenGroupedCharacters.Checks
public import TruthMines.VanDerWaerdenGroupedCharacters.Generators
public import TruthMines.VanDerWaerdenGroupedCharacters.SquareWords
public import TruthMines.VanDerWaerden17.Blocks

/-!
# Binary bases at lengths 22 and 25

Verify the two lengths in Kim, §5, Table 1, using quadratic residues
at primes 122954173 and 1138900957. Each kernel reduction checks up to
2^22 starting positions. Separate reductions bound the memory needed for
the intermediate bit strings.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenGroupedCharacters

open VanDerWaerden17

private theorem more {f : ℕ → Bool} {n : ℕ} (h : f n = true) (prev : allBelow f n = true) :
    allBelow f (n+1) = true := by rw [allBelow, h, prev, Bool.and_true]

private theorem checks_22 :
    allBelow (test 122954173 5 22 22 squares22) 30 = true := by
  iterate 30 (refine more ?_ ?_; · decide +kernel)
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checks_25 :
    allBelow (test 1138900957 2 25 22 squares25) 272 = true := by
  iterate 272 (refine more ?_ ?_; · decide +kernel)
  rfl

theorem binary_22 : Avoids 2 2582037634 22 :=
  binary_base (windows_of_tests (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) checks_22) generator_22 (by decide)

theorem binary_25 : Avoids 2 27333622969 25 :=
  binary_base (windows_of_tests (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) checks_25) generator_25 (by decide)

end TruthMines.VanDerWaerdenGroupedCharacters
