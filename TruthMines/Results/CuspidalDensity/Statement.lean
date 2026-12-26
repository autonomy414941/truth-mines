module

public import TruthMines.Results.CuspidalDensity.Statement.Modes
public import Mathlib.Analysis.Analytic.Order

/-!
# Zero density for families with positive semidefinite Euler logarithms

The comparison is with Pascadi and Thorner, arXiv:2508.14888v3,
Theorem 1.3 and Lemma 4.6. The family may change with the scale, including
the coefficients, auxiliary vector and archimedean data. There is no
assumption about the number of members, estimates of large values or
locations of zeros. The pole in the pair function is allowed only on
the diagonal.

In the standard cuspidal application over a fixed number field of
degree d, with rank n >= 2, conductor bound Q and height bound H, use
T = QH, T^p = Q^n H^(d n^2 / 2), T^e = Q H^(d n). The standard
functional equations and Rankin--Selberg bounds verify the analytic hypotheses on paper.
The Lean result is the analytic family theorem. In particular it
requires no theorem on zeros of Dirichlet L-functions.
-/

@[expose] public section

namespace TruthMines.Results.CuspidalDensity

open Complex Filter

/-- The target f is an ordinary entire L-function. The pair function g is
the continuation after multiplication by s - 1. The target uses the
same mode space as the pairs, with a common auxiliary vector. -/
structure Family (I : Type) where
  q : Scale
  u : I → ℕ → ℂ
  v : ℕ → ℂ
  f : I → ℂ → ℂ
  g : I → I → ℂ → ℂ

/-- Positive diagonal series bound at 1 + δ. Equivalently, exponentiating
four times the diagonal logarithm still gives a subpower bound. -/
def Small (q : Scale) (u : ℕ → ℂ) (δ T : ℝ) : Prop :=
  Summable (diagonalTerm q u δ) ∧ (∑' a, diagonalTerm q u δ a) ≤ T ^ δ

/-- The growth exponents p and e are measured in base T. The estimates
are the right-hand absolute convergence and ordinary strip bounds for
the family and its pair correlations. M absorbs polynomial growth away
from the relevant ordinates. -/
structure Family.Valid {I : Type} (B : Family I) (T p e δ H : ℝ) (M : ℕ) : Prop where
  rows : ∀ i, Small B.q (B.u i) δ T
  column : Small B.q B.v δ T
  entire : ∀ i, Differentiable ℂ (B.f i)
  regular : ∀ i j, Differentiable ℂ (B.g i j)
  target : ∀ i (s : ℂ), 1 < s.re → HasSum (pairTerm B.q (B.u i) B.v s) (B.f i s)
  pairs : ∀ i j (s : ℂ), 1 < s.re →
    HasSum (pairTerm B.q (B.u i) (B.u j) s) (B.g i j s / (s - 1))
  off : ∀ i j, i ≠ j → B.g i j 1 = 0
  residue : ∀ i, ‖B.g i i 1‖ ≤ T ^ δ
  strip : ∀ i (w : ℂ) (t : ℝ), 1/8 ≤ w.re → w.re ≤ 4 → |t| ≤ H →
    ‖B.f i w‖ ≤ T ^ (e / 2 + δ) * (1 + |w.im - t|) ^ M
  cross : ∀ i j (w : ℂ) (t : ℝ), δ ≤ w.re → w.re ≤ 4 → |t| ≤ 2 * H →
    ‖B.g i j w‖ ≤ (1 + ‖w - 1‖) * T ^ (p + δ) * (1 + |w.im - t|) ^ M

/-- A rapidly decreasing weight on a right strip. The exponent e is
the conductor exponent of the target. Thus each of the two weights
costs at most the square root of the conductor to the power Re w,
up to the small loss and polynomial growth in the height shift t. -/
def TestBound (V : ℂ → ℂ) (T e δ R t : ℝ) (M : ℕ) : Prop :=
  DifferentiableOn ℂ V {w | δ ≤ w.re ∧ w.re ≤ R} ∧
  ∀ w : ℂ, δ ≤ w.re → w.re ≤ R →
    ‖V w‖ ≤ T ^ (e / 2 * w.re + δ) * (1 + |t|) ^ M / (1 + |w.im|) ^ 2

/-- A weighted functional equation on a finite strip, centered at
s = 1/2 + i(γ+t). The regularized completion H takes the value f s at
zero. On the right it is U times the ordinary function, and its
conjugate reflection is V times the same function. The weights can
absorb conductor powers, gamma ratios and the root number. -/
def FunctionalEquation (f : ℂ → ℂ) (s : ℂ) (T e δ R t : ℝ) (M : ℕ) : Prop :=
  ∃ H U V : ℂ → ℂ, H 0 = f s ∧
    DifferentiableOn ℂ H {w | -R ≤ w.re ∧ w.re ≤ R} ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, -R ≤ w.re → w.re ≤ R →
      ‖H w‖ ≤ C / (1 + |w.im|) ^ 2) ∧
    TestBound U T e δ R t M ∧ TestBound V T e δ R t M ∧
    ∀ w : ℂ, δ ≤ w.re → w.re ≤ R →
      H w = U w * f (s+w) ∧ star (H (-star w)) = V w * f (s+w)

/-- Functional equations for every target and ordinate. The coefficients
and shifts can vary freely between rows. -/
def Family.Reflects {I : Type} (B : Family I) (T e δ R H : ℝ) (M : ℕ) : Prop :=
  ∀ (i : I) (γ t : ℝ), |γ| ≤ H →
    FunctionalEquation (B.f i) (1/2 + ((γ+t : ℝ) : ℂ)*Complex.I) T e δ R t M

/-- A density bound with an arbitrary additive loss. The real part varies
from any fixed point to the right of the center through the edge. The
sum counts actual analytic orders over all members and all heights up to
H, tested on arbitrary finite subcollections. -/
def Claim.cuspidalDensity : Prop :=
  ∀ A σ₀ ε : ℝ, 1 ≤ A → 1 / 2 < σ₀ → 0 < ε →
    ∃ δ R : ℝ, 0 < δ ∧ δ ≤ ε ∧ 2 ≤ R ∧ ∀ M : ℕ, ∀ᶠ T : ℝ in atTop,
      ∀ (I : Type) (B : Family I) (p e H : ℝ),
      0 ≤ p → p ≤ A → 0 ≤ e → e ≤ A → 1 ≤ H → B.Valid T p e δ H M →
      B.Reflects T e δ R H M →
      ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 1 → ∀ Z : Finset (I × ℂ),
        (∀ z ∈ Z, |z.2.im| ≤ H ∧ σ ≤ z.2.re ∧ z.2.re ≤ 1) →
        (∑ z ∈ Z, (analyticOrderNatAt (B.f z.1) z.2 : ℝ)) ≤
          T ^ ((2 * p / (2 * σ - 1) + e) * (1 - σ) + ε)

end TruthMines.Results.CuspidalDensity
