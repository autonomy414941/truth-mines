module

public import Mathlib.Computability.TuringMachine.Computable

/-!
# The `NEXP` versus `coNEXP` problem: formal statement

A language `L ⊆ {0,1}*` is in `NEXP` when membership has certificates of length at most
`2 ^ p(|x|)` for a polynomial `p`, checked by a deterministic Turing machine in time polynomial in
the length of the encoded pair `(x, w)`.  This is the certificate form of
`⋃ₖ NTIME(2 ^ (n ^ k))`: a nondeterministic machine guesses `w` and runs the checker, and conversely
a computation path of length `2 ^ (n ^ k)` is a certificate that a checker replays in time
polynomial in its length.

The machine model is Mathlib's `Turing.FinTM2` with step-counted polynomial time
(`Turing.TM2ComputableInPolyTime`).

This file only states the problem.  `NEXPNeCoNEXP` is the open conjecture; nothing here proves or
refutes it.
-/

@[expose] public section

namespace TruthMines.NexpVsCoNexp

open Turing

/-- A pair `(x, w)` over the alphabet `Option Bool`: the bits of `x`, a separator, the bits of
`w`. -/
def pairEncoding (p : List Bool × List Bool) : List (Option Bool) :=
  p.1.map some ++ none :: p.2.map some

/-- A single output bit. -/
def bitEncoding (b : Bool) : List Bool := [b]

/-- `L` has exponentially long certificates checked in polynomial time in the length of the pair.
This is membership in `NEXP`. -/
def InNEXP (L : Set (List Bool)) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime pairEncoding bitEncoding V) ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ V (x, w) = true

/-- The class `NEXP`. -/
def NEXP : Set (Set (List Bool)) := {L | InNEXP L}

/-- The class `coNEXP` of complements of `NEXP` languages. -/
def coNEXP : Set (Set (List Bool)) := {L | InNEXP Lᶜ}

/-- The conjecture `NEXP ≠ coNEXP`. -/
def NEXPNeCoNEXP : Prop := NEXP ≠ coNEXP

/-- The two classes are equal exactly when `NEXP` is closed under complement. -/
theorem nexp_eq_coNEXP_iff : NEXP = coNEXP ↔ ∀ L, InNEXP L → InNEXP Lᶜ := by
  constructor
  · intro h L hL
    have : L ∈ coNEXP := h ▸ hL
    exact this
  · intro h
    ext L
    refine ⟨fun hL => h L hL, fun hL => ?_⟩
    have := h Lᶜ hL
    rwa [compl_compl] at this

/-- The conjecture says that some `NEXP` language has its complement outside `NEXP`. -/
theorem nexpNeCoNEXP_iff : NEXPNeCoNEXP ↔ ∃ L, InNEXP L ∧ ¬ InNEXP Lᶜ := by
  unfold NEXPNeCoNEXP
  rw [Ne, nexp_eq_coNEXP_iff]
  constructor
  · intro h
    by_contra hne
    exact h fun L hL => by
      by_contra hc
      exact hne ⟨L, hL, hc⟩
  · rintro ⟨L, hL, hc⟩ h
    exact hc (h L hL)

end TruthMines.NexpVsCoNexp
