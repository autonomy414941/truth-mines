module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Lexicographic
public import Mathlib.Data.Fin.VecNotation

/-!
# Statements for failure of lexicographic multiplicativity in the graph spectrum

Declares `contexts`, `ctx`, `base`, and the headline theorems
`Claim.strict_blowup` and `Claim.roberson`, answering Roberson's question
(Fritz, arXiv:1901.01090, Problem 6.10).
-/

@[expose] public noncomputable section

open scoped Classical
open TruthMines.Core.Combinatorics.GraphSpectrum

namespace TruthMines.Results.LexicographicSpectrum

def contexts : Fin 18 → Fin 9 × Fin 9 :=
  ![(0,1), (0,4), (0,2), (0,6), (1,4), (1,7),
    (1,3), (2,3), (2,5), (2,6), (3,5), (3,7),
    (4,8), (4,5), (5,8), (6,7), (6,8), (7,8)]

def ctx (x : Fin 18) (b : Bool) : Fin 9 :=
  if b then (contexts x).1 else (contexts x).2

def base : Graph where
  V := Fin 18
  D := {
    Adj := fun x y => x ≠ y ∧ ∃ i j, ctx x i = ctx y j
    symm := ⟨by rintro x y ⟨h,i,j,e⟩; exact ⟨h.symm,j,i,e.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

/-- The same explicit 18-vertex graph works for all sufficiently large
blow-ups. The point may depend on the multiplicity. -/
def Claim.strict_blowup : Prop :=
  ∀ (d : ℕ), 512 ^ 16 ≤ d →
    ∃ f : Graph → ℝ, Spectral Graph.Small f ∧
      f (lex base (.clique d)) < f base * f (.clique d)

/-- A two-vertex inner clique already suffices. -/
def Claim.roberson : Prop :=
  ∃ (f : Graph → ℝ) (G : Graph), Spectral Graph.Small f ∧ G.Small ∧
    f (lex G (.clique 2)) < f G * f (.clique 2)

end TruthMines.Results.LexicographicSpectrum
