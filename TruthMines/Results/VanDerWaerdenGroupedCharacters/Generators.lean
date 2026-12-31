module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette
public import TruthMines.Core.NumberTheory.ModPow

/-!
# Primitive roots for the binary inputs

Use modular exponentiation from `TruthMines.Core.NumberTheory.ModPow` for the order checks,
including the test at exponent 1,138,900,956.
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerdenGroupedCharacters

open TruthMines.Core.Combinatorics.VanDerWaerden

private theorem generator {p u : ℕ} (h : 0 < u ∧ u < p) (hp : p < 2^31)
    (e : TruthMines.Core.NumberTheory.modPowNat p u 31 (p-1) = 1)
    (test : (p-1).primeFactorsList.all (fun q => TruthMines.Core.NumberTheory.modPowNat p u 31 ((p-1)/q) != 1) = true) :
    Generator p u := by
  apply certify h
  · rwa [← TruthMines.Core.NumberTheory.modPowNat_eq p u 31 _ (by omega : p-1 < 2^31)]
  · refine List.all_eq_true.mpr fun q hq => ?_
    have le := Nat.div_le_self (p-1) q
    rw [← TruthMines.Core.NumberTheory.modPowNat_eq p u 31 _ (by omega : (p-1)/q < 2^31)]
    exact List.all_eq_true.mp test q hq

theorem generator_22 : Generator 122954173 5 :=
  generator (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem generator_25 : Generator 1138900957 2 :=
  generator (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end TruthMines.Results.VanDerWaerdenGroupedCharacters
