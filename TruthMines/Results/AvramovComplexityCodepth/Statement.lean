module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import TruthMines.Core.RingTheory.LocalHomological.Betti
public import Mathlib.Basic.Real.Basic

@[expose] public section

universe u

namespace TruthMines.Results.AvramovComplexityCodepth

open IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological

/-- The standard polynomial complexity bound for a sequence of Betti numbers.
Complexity zero means finite projective dimension for a finite local module;
complexity at most d+1 means growth bounded by a polynomial of degree d. -/
def complexityLE (b : ℕ → ℕ) : ℕ → Prop
  | 0 => ∃ N : ℕ, ∀ n ≥ N, b n = 0
  | d + 1 => ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (b n : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d

/-- Avramov, Infinite Free Resolutions (1998), Problem 4.3.4, p. 41:
finite complexity implies complexity at most embedding dimension minus depth.
The Betti numbers are defined by the actual residue-field Tor functor in
TruthMines.Core.RingTheory.LocalHomological. The witness for the ordinary natural-valued depth avoids
any convention for the difference with infinite depth. -/
def Claim.complexity_le_codepth : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    (∃ d : ℕ, complexityLE (betti R M) d) →
      ∃ t : ℕ, IsLocalRing.depth (ModuleCat.of R R) = t ∧
        t ≤ Module.finrank (ResidueField R) (CotangentSpace R) ∧
        complexityLE (betti R M) (Module.finrank (ResidueField R) (CotangentSpace R) - t)

end TruthMines.Results.AvramovComplexityCodepth
