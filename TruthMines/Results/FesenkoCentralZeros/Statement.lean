module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Completion
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Analytic.Order

/-!
# Central annihilation for the squared arithmetic-surface zeta integral
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField

/-- Z is the pole-cleared Dedekind zeta function (s-1) ζ_K(s).
Near 1/2 isolate the completed factors with sign -1, each
with multiplicity two. G includes their inverse archimedean factors. -/
def PairedFactors (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) (D : ℕ) : Prop :=
  Differentiable ℂ Z ∧
  (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
  ∃ (G : ℂ → ℂ) (φ : Fin D → ℂ → ℂ),
    AnalyticAt ℂ G (1/2) ∧
    (∀ i, AnalyticAt ℂ (φ i) (1/2) ∧ ∀ t, φ i (1-t) = -φ i t) ∧
    ∀ᶠ t in 𝓝 (1/2 : ℂ), Z t = G t * ∏ i, (φ i t)^2

/-- Germ in Fesenko's first calculation for h rational sections and
J extra split fibre components. F is the completed Hasse–Weil L-function.
The holomorphic multiplier U allows both the factor ζ_K(s-1)^2
and its removal. It also absorbs the factors from the completions,
the exponential and (s/2-1)^(-2h), and the regularized component factors. -/
def surfaceIntegral (h J : ℕ) (Z F U : ℂ → ℂ) (s : ℂ) : ℂ :=
  U s * (Z s * (Z (s/2))^h / ((s - 1)^(J+1) * F s))^2

/-- Every such germ vanishes to order at least 2 D h when the signed
factor count times the horizontal count exceeds the conductor and component cost. -/
def Claim.centralAnnihilation : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (A : ℝ) (b D h J : ℕ) (F Z U : ℂ → ℂ),
    0 < A → A ≤ 2^b →
    IsCompletion W A F → PairedFactors K Z D → AnalyticAt ℂ U 1 →
    2*b + 4*Module.finrank ℚ K + J < D*h →
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 1 ∧ ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      surfaceIntegral h J Z F U s = (s - 1)^(2*D*h) * H s

end TruthMines.Results.FesenkoCentralZeros
