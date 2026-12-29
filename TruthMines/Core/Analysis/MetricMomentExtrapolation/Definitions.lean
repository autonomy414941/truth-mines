/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public noncomputable section

namespace TruthMines.Core.Analysis.MetricMomentExtrapolation

open scoped BigOperators

universe u

/-- The random walk of a finite regular graph (allowing nonnegative real
conductances, parallel edges and holding probabilities). -/
def SymmetricStochastic {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  A ∈ Matrix.rowStochastic ℝ (Fin n) ∧ Matrix.IsSymm A

theorem SymmetricStochastic.nonneg {n : ℕ} {A : Fin n → Fin n → ℝ}
    (h : SymmetricStochastic A) (i j : Fin n) : 0 ≤ A i j :=
  Matrix.nonneg_of_mem_rowStochastic h.1

theorem SymmetricStochastic.sum_row {n : ℕ} {A : Fin n → Fin n → ℝ}
    (h : SymmetricStochastic A) (i : Fin n) : ∑ j, A i j = 1 :=
  Matrix.sum_row_of_mem_rowStochastic h.1 i

theorem SymmetricStochastic.apply_symm {n : ℕ} {A : Fin n → Fin n → ℝ}
    (h : SymmetricStochastic A) (i j : Fin n) : A i j = A j i :=
  h.2.apply j i

/-- The native row-stochastic and symmetric conditions recover exactly the
entrywise hypotheses of the finite nonlinear Poincare inequality. -/
theorem symmetricStochastic_iff_entries {n : ℕ} {A : Fin n → Fin n → ℝ} :
    SymmetricStochastic A ↔
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, A i j = A j i) ∧ ∀ i, ∑ j, A i j = 1 := by
  constructor
  · intro h
    exact ⟨h.nonneg, h.apply_symm, h.sum_row⟩
  · rintro ⟨hn, hs, hr⟩
    exact ⟨Matrix.mem_rowStochastic_iff_sum.mpr ⟨hn, hr⟩,
      Matrix.IsSymm.ext (fun i j => hs j i)⟩

/-- Mean over an independent uniform vertex pair. -/
def pairMean {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, f i j) / (n : ℝ)^2

/-- Mean over one step of the symmetric stochastic random walk started at
a uniform vertex. -/
def stepMean {n : ℕ} (A f : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, A i j * f i j) / (n : ℝ)

/-- The nonlinear Poincaré inequality of ADTT Definition 1.1, stated
without the infimum convention to also handle constant maps. -/
def Poincare {n : ℕ} (A : Fin n → Fin n → ℝ) (X : Type u)
    [PseudoMetricSpace X] (p C : ℝ) : Prop :=
  ∀ x : Fin n → X,
    pairMean (fun i j => dist (x i) (x j) ^ p) ≤
      C * stepMean A (fun i j => dist (x i) (x j) ^ p)

/-- Constants independent of graph degree, Cheeger expansion and target geometry.
The comparison constants use only the exponent ratio when the smaller
exponent is at most one. -/
def downConst (t : ℝ) : ℝ :=
  max 8 ((4/3 : ℝ)^t * ((6 : ℝ)^(t-1) + (3 : ℝ)^t))

theorem downConst_nonneg (t : ℝ) : 0 ≤ downConst t :=
  le_trans (by norm_num) (le_max_left _ _)

def upConst (t : ℝ) : ℝ :=
  (3 : ℝ)^(t-1) * (2 * (((2 : ℝ)^(2*t-2) * t)^t) + 1)

def downBound (p q C : ℝ) : ℝ :=
  if p ≤ 1 then downConst (q/p) * C else upConst p * (downConst q * C)^p

def upBound (p q C : ℝ) : ℝ :=
  if p ≤ 1 then upConst (q/p) * C^(q/p) else upConst q * (downConst p * C)^q

end TruthMines.Core.Analysis.MetricMomentExtrapolation
