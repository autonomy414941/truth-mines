module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section

namespace TruthMines.Results.UniversalMetricMomentExtrapolation

open scoped BigOperators

universe u

/-- The random walk of a finite regular graph (allowing nonnegative real
conductances, parallel edges and holding probabilities). -/
def SymmetricStochastic {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i j, A i j = A j i) ∧
  ∀ i, ∑ j, A i j = 1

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

/-- Constants depending solely on the exponent ratio, not on graph degree,
Cheeger expansion, or target geometry. -/
def downConst (t : ℝ) : ℝ :=
  max 8 ((4/3 : ℝ)^t * ((6 : ℝ)^(t-1) + (3 : ℝ)^t))

def upConst (t : ℝ) : ℝ :=
  (3 : ℝ)^(t-1) * (2 * (((2 : ℝ)^(2*t-2) * t)^t) + 1)

def downBound (p q C : ℝ) : ℝ :=
  if p ≤ 1 then downConst (q/p) * C else upConst p * (downConst q * C)^p

def upBound (p q C : ℝ) : ℝ :=
  if p ≤ 1 then upConst (q/p) * C^(q/p) else upConst q * (downConst p * C)^q

/-- Degree- and expansion-independent quantitative moment extrapolation
for arbitrary pseudometric targets and every positive real exponent.
In the range 0 < p ≤ 1, the two powers match the best-known powers in ADTT
Theorem 1.2 / Remark 1.3, answering Tomar open question (6). -/
def Claim.universalMetricMomentComparison : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Fin n → Fin n → ℝ), SymmetricStochastic A →
  ∀ (X : Type u) [PseudoMetricSpace X], ∀ p q : ℝ, 0 < p → p ≤ q →
  ∀ C : ℝ, 0 ≤ C →
    (Poincare A X q C → Poincare A X p (downBound p q C)) ∧
    (Poincare A X p C → Poincare A X q (upBound p q C))

end TruthMines.Results.UniversalMetricMomentExtrapolation
