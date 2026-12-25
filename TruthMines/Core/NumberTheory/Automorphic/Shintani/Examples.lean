module

import TruthMines.Core.NumberTheory.Automorphic.Shintani.FinitePlaceNorm
import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteMatrixConjDescent
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Shintani descent in characteristic two and extension degree two -/

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

open Matrix

-- This example has extension degree divisible by the residue characteristic.
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

example : Quotient (residueTwistedSetoid (ZMod 2) (GaloisField 2 2) 2) ≃
    ConjClasses (GeneralLinearGroup (Fin 2) (ZMod 2)) :=
  residueShintaniNorm (ZMod 2) (GaloisField 2 2) 2

example (X : GeneralLinearGroup (Fin 2) (GaloisField 2 2)) :
    (Nat.card {Y // (residueTwistedSetoid (ZMod 2) (GaloisField 2 2) 2).r X Y} : ℚ) /
      Nat.card (GeneralLinearGroup (Fin 2) (GaloisField 2 2)) =
      (Nat.card (residueShintaniNorm (ZMod 2) (GaloisField 2 2) 2 (Quotient.mk _ X)).carrier : ℚ) /
        Nat.card (GeneralLinearGroup (Fin 2) (ZMod 2)) :=
  residueShintaniNorm_normalized_class_sizes 2 X

example (X : GeneralLinearGroup (Fin 2) (GaloisField 2 2))
    (Y : GeneralLinearGroup (Fin 2) (ZMod 2))
    (h : IsConj (twistedNorm (glFrobenius (ZMod 2) (GaloisField 2 2) 2)
      (Module.finrank (ZMod 2) (GaloisField 2 2)) X)
      (GeneralLinearGroup.map (algebraMap (ZMod 2) (GaloisField 2 2)) Y)) :
    residueShintaniNorm (ZMod 2) (GaloisField 2 2) 2 (Quotient.mk _ X) = ConjClasses.mk Y :=
  residueShintaniNorm_eq_mk_of_isConj X Y h

end TruthMines.Core.NumberTheory.Automorphic.Shintani
