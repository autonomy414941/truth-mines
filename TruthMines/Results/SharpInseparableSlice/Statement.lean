/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.SliceRank
public import TruthMines.Results.SharpInseparableSlice.Statement.Rectangular
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exponential imperfection-degree dependence of slice-rank descent

We use the native vanishing-box definition of ordinary slice rank and
its common-box extension to a linear space of multilinear forms.
The coefficient field and its algebraic closure are the actual fields.
The geometric constant is the Lebesgue volume of a lower tail in the
unit cube, not a finite-dimensional formal substitute for that volume.
-/

@[expose] public section

namespace TruthMines.Results.SharpInseparableSlice

open Finset Module MeasureTheory Core.Algebra.SliceRank
open scoped Classical

noncomputable section

/-- The genuine subfield of $p$-th powers in a field of characteristic $p$. -/
def powerSubfield (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : Subfield K :=
  (⊤ : Subfield K).map (frobenius K p)

/-- All forms in the same linear space vanish on the same box of subspaces. -/
def HasCommonCover {K I : Type} [Field K] [Fintype I] {d : ℕ}
    (W : Submodule K ((Fin d → I) → K)) (n : ℕ) : Prop :=
  ∃ U : Box (Fin d) I K, (∀ T ∈ W, Vanishes T U) ∧ cost U ≤ n

theorem commonCover_exists {K I : Type} [Field K] [Fintype I] {d : ℕ} [NeZero d]
    (W : Submodule K ((Fin d → I) → K)) : ∃ n, HasCommonCover W n := by
  refine ⟨_, ⊥, ?_, le_rfl⟩
  intro T _ x hx
  have h : x = 0 := funext fun i => Submodule.mem_bot K |>.mp (hx i)
  simp [form,h]

/-- Slice rank of a linear space of multilinear forms in the ordinary
simultaneous vanishing-box sense. -/
def commonRank {K I : Type} [Field K] [Fintype I] {d : ℕ} [NeZero d]
    (W : Submodule K ((Fin d → I) → K)) : ℕ :=
  Nat.find (commonCover_exists W)

/-- Actual extension of the space of forms along the coefficient-field map. -/
def changeSpace {K I : Type} [Field K] {d : ℕ} (L : Type) [Field L] [Algebra K L]
    (W : Submodule K ((Fin d → I) → K)) : Submodule L ((Fin d → I) → L) :=
  Submodule.span L ((change L) '' (W : Set ((Fin d → I) → K)))

/-- Ordinary Lebesgue volume of the part of the $r$-dimensional unit cube
whose coordinate sum is at most $r/d$. -/
def tailVolume (d r : ℕ) : ℝ :=
  (volume {x : Fin r → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧
    (∑ i, x i) ≤ (r : ℝ) / (d : ℝ)}).toReal

/-- The quantitative dependence of ordinary slice-rank descent on the
imperfection degree, including simultaneous vanishing for arbitrary spaces
of forms and a matching-order lower bound already on a single form.
The lower assertion quantifies every real constant below the specified
factor, so that no attainment of a supremum is asserted. -/
def Claim.main : Prop :=
  ∀ (K : Type) [Field K] (p r d : ℕ) [Fact p.Prime] [CharP K p] [NeZero d],
    3 ≤ d → finrank (powerSubfield K p) K = p ^ r →
    0 < tailVolume d r ∧
    (∀ (I : Type) [Fintype I] (W : Submodule K ((Fin d → I) → K)),
      (commonRank W : ℝ) ≤ ((d : ℝ) / tailVolume d r) *
        (commonRank (changeSpace (AlgebraicClosure K) W) : ℝ)) ∧
    (∀ c : ℝ, c < 1 / ((d : ℝ) * tailVolume d r) →
      ∃ (N : ℕ) (T : (Fin d → Fin N) → K), 0 < N ∧
        0 < sliceRank (change (AlgebraicClosure K) T) ∧
        c * (sliceRank (change (AlgebraicClosure K) T) : ℝ) < (sliceRank T : ℝ))

/-- The same upper bound in arbitrary rectangular formats, using the
actual finite input dimensions in each distinct slot. -/
def Claim.rectangular : Prop :=
  ∀ (K : Type) [Field K] (p r d : ℕ) [Fact p.Prime] [CharP K p] [NeZero d],
    3 ≤ d → finrank (powerSubfield K p) K = p ^ r →
    ∀ (I : Fin d → Type) [∀ i,Fintype (I i)]
      (W : Submodule K ((∀ i,I i) → K)),
      (Rectangular.rank W : ℝ) ≤ ((d : ℝ) / tailVolume d r) *
        (Rectangular.rank (Rectangular.changeSpace (AlgebraicClosure K) W) : ℝ)

end

end TruthMines.Results.SharpInseparableSlice
