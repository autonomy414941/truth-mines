-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module

public import TruthMines.Core.NumberTheory.Arith.Diophantine.Defs

/-!
# Further measures with the normalizations of P1, P2 and P4

In particular the branch bounds, which are uniform over varying root choices,
including varying equations with algebraic coefficients of given size bounds.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.Arith

open MvPolynomial

variable {ι : Type*}

/-- Partial evaluation leaving the last (here `none`) variable free. -/
def evalLast (x : ι → ℂ) (f : MvPolynomial (Option ι) qbar) : Polynomial ℂ :=
  aeval (fun i ↦ Option.elim i Polynomial.X (fun j ↦ Polynomial.C (x j))) f

/-- A root of the nonzero specialization. -/
def RootChoice (x : ι → ℂ) (f : MvPolynomial (Option ι) qbar) (y : ℂ) : Prop :=
  evalLast x f ≠ 0 ∧ (evalLast x f).IsRoot y

/-! ## P1: D-height -/

/-- Integer version as in P1 eq:intro-height. -/
def HasFiniteIntMeasure {K : Type*} [NormedField K] [Algebra ℤ K] (x : ι → K) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, ((2 : ℕ) : ℝ) ≤ H → ∀ f : MvPolynomial ι ℤ,
    f.totalDegree ≤ d → (∀ i, ‖f.coeff i‖ ≤ H) → aeval x f ≠ 0 →
    H ^ (-C) ≤ ‖aeval x f‖

def InBox (d e : ℕ) (B : ℝ) (f : MvPolynomial ι qbar) : Prop :=
  f.totalDegree ≤ d ∧
    ∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ e ∧ height (f.coeff i) ≤ B

def BoxBound (x : ι → ℂ) (d e : ℕ) (B C : ℝ) : Prop :=
  ∀ f : MvPolynomial ι qbar, InBox d e B f → aeval x f ≠ 0 →
    Real.exp (-C * B) ≤ ‖aeval x f‖ ∧ ‖aeval x f‖ ≤ Real.exp (C * B)

/-- Both bounds for a fixed tuple. -/
def HasFiniteBoxMeasure (x : ι → ℂ) : Prop :=
  ∀ d e : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → BoxBound x d e B C

/-- Both bounds with `s` successive root choices allowed; all the polynomials
satisfy the same bounds (individual degrees and heights). -/
def HasFiniteBranchMeasure (x : ι → ℂ) : Prop :=
  ∀ d e s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    ∀ y : Fin s → ℂ,
      (∀ i : Fin s, ∃ f : MvPolynomial (Option (ι ⊕ Fin i.val)) qbar, InBox d e B f ∧
        RootChoice (Sum.elim x (fun j : Fin i.val ↦ y (Fin.castLE i.isLt.le j))) f (y i)) →
      BoxBound (Sum.elim x y) d e B C

/-! ## P2: univariate -/

/-- Growing with the degree, in one variable (P2 eq:univariate). -/
def HasQuasiUnivariateMeasure (x : ℂ) : Prop :=
  ∃ C : ℝ, 2 ≤ C ∧ ∀ f : Polynomial qbar, Polynomial.aeval x f ≠ 0 →
    -Real.logb 2 ‖Polynomial.aeval x f‖ ≤
      (2 : ℝ) ^ (C * Real.logb 2
        (2 + (f.natDegree : ℝ) + (jointDegree f.coeff : ℝ) +
          affineHeight f.coeff / Real.log 2) ^ C)

/-! ## P4: growing with branches -/

def HasBranchSize (B : ℝ) (f : MvPolynomial ι qbar) : Prop :=
  (f.totalDegree : ℝ) ≤ B ∧ (jointDegree f.coeff : ℝ) ≤ B ∧
    affineHeight f.coeff / Real.log 2 ≤ B

/-- P4 cor:branches. Here we only ask *separately* per polynomial for
the degree bound on its coefficient field. -/
def HasGrowingBranchMeasure (x : ι → ℂ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 2 ≤ J →
    ∀ (f : MvPolynomial (ι ⊕ Fin b) qbar), HasBranchSize (J ^ a) f →
      ∀ u : Fin b → ℂ, (∀ i, ∃ g, HasBranchSize (J ^ a) g ∧ RootChoice x g (u i)) →
        aeval (Sum.elim x u) f ≠ 0 →
          (2 : ℝ) ^ (-((2 : ℝ) ^ (J ^ C))) ≤ ‖aeval (Sum.elim x u) f‖

lemma hasGrowingMeasure_iff_pos {ι : Type*} (x : ι → ℂ) :
    HasGrowingMeasure x ↔
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι ℤ,
      (f.totalDegree : ℝ) ≤ J → (∀ i, ‖f.coeff i‖ ≤ (2 : ℝ)^J) → aeval x f ≠ 0 →
      (2 : ℝ) ^ (-((2 : ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖ := by
  refine ⟨?_, fun ⟨C, _, h⟩ ↦ ⟨C, h⟩⟩
  rintro ⟨C, h⟩
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun J hJ f hd hb hf ↦
    le_trans ?_ (h J hJ f hd hb hf)⟩
  have : 1 ≤ J := le_trans (by norm_num) hJ
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le this (le_max_left ..))))

end TruthMines.Core.NumberTheory.Arith
