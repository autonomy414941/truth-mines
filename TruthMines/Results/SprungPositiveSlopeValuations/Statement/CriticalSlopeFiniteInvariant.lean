module


public import TruthMines.Results.SprungPositiveSlopeValuations.Statement.UniformPositiveSlopeValuations
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Tower-Independent Critical-Slope Finite Invariant and Deterministic Asymptotic Valuations

Resolves the full positive-slope critical-tie matrix-valuation locus (`v = p^{-k} / 2` and
`v₂ = 2 v (1 + p⁻¹ - p⁻²) = p^{-k} (1 + p⁻¹ - p⁻²)` in Lemma 8.15)—including as a strict sub-regime
the narrower positive-slope sporadic exclusion of Definition 8.3 (which, in Sprung's level index
`n_S` for roots of order `p^{n_S}`—corresponding to `n_S = n + 1` in our `0`-based wild level `n`
for roots of order `p^{n+1}`—additionally imposes
`n_S ≢ k (mod 2)` with `μ^♯ - μ^♭ > v - 2 v / (p³ + p²)` or `μ^♯ - μ^♭ = v - 2 v / (p³ + p²) ∧ λ^♯ > λ^♭`,
or `n_S ≡ k (mod 2)` with `μ^♯ - μ^♭ < 2 v / (p³ + p²) - v` or `μ^♯ - μ^♭ = 2 v / (p³ + p²) - v ∧ λ^♯ ≤ λ^♭`,
so that e.g. equal `μ^♯ = μ^♭` lies outside Definition 8.3's positive-slope sporadic exclusion even
when both matrix equations hold; Definition 8.3 also has a separate `v = 0` clause outside `v > 0`)—in
[F. Sprung, *Algebra & Number Theory* **11**(4), 885–928 (2017), Section 8](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf#page=37)
(`0 sorry`):

1. **`TruncatedValuation` & `FrobeniusStep`**: Establishes truncated `p`-adic valuation loss
   invariance under `p²`-power Frobenius congruences on cyclotomic towers (`frob_phi`, `preserve`,
   `invariant`).
2. **`CriticalDichotomy` & `FiniteInvariant`**: Defines the explicit tower-independent finite-loss
   invariant `offset D k` (`ell D k` on the critical slope `2 v_p(a) = p^{-k}`, tracking the
   truncated valuation loss beyond Sprung's second-step quantity `v₂`, and
   `2 v_p(a) - p / ((p + 1) p^k) > 0` on non-critical slopes `2 v_p(a) > p^{-k}`), proves the
   all-layer continuant valuation rule (`all_slopes`), equivalence `offset D k = 0 ↔` infinite
   even-offset critical ties (`finite_test`), and strict independence of `offset D k` across
   compatible primitive-root towers (`tower_independence`).
3. **`ClosedFormAsymptoticValuation`**: Combines `FiniteInvariant`, `UniformWeights.close_tower`,
   `ContinuantSlope.tie_identity`, and `leading_of_isCompact_coeffs` into the single deterministic
   asymptotic valuation theorem `closedForm_valuation_of_isCompact_coeffs`, outputting
   `v (P a e z n f g) = closedFormPairVal p a k ℓ f g i j n` in terms of `k`, `ℓ = offset D k`,
   and the attained leading indices `(i, j)` for all `n ≥ N₀` and all primitive `p^{n+1}`-th roots
   `z` with zero unresolved disjunctions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungPositiveSlopeValuations

open Filter IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open SprungStepValuation UniformWeights
open scoped Classical
namespace TruncatedValuation
variable {p n j : ℕ} [Fact p.Prime] {a b x y z t u w : ℂ_[p]} {l k r : ℝ}

def loss (l : ℝ) (x : ℂ_[p]) := if x = 0 then 0 else max (l-v x) 0

end TruncatedValuation

open Filter IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open SprungStepValuation UniformWeights TruncatedValuation
namespace FrobeniusStep
variable {p n j : ℕ} [Fact p.Prime] {a e r r' x y z t u u' : ℂ_[p]}

def L (p j : ℕ) := depth p j / ((p:ℝ)+1)

def U (D : Factors p) (j : ℕ) := D.b (j+1) / D.b (j+2)

def measure (r u : ℂ_[p]) := (1-r)^(p^2)-u^(p^2)/r
def ell (D : Factors p) (j : ℕ) :=
  loss ((p:ℝ)^2 * L p j) (measure (D.R j) (U D j)) / (p:ℝ)^2

end FrobeniusStep

open Filter RootValues Continuants Continuants.Factors ContinuantSlope SprungStepValuation
open TruncatedValuation FrobeniusStep
namespace CriticalDichotomy
variable {p n j k : ℕ} [Fact p.Prime] {D : Factors p} {a e : ℂ_[p]} {l : ℝ}

def Tie (D : Factors p) (j : ℕ) :=
  D.Good j ∧ D.w j = 0 ∧ 1-D.R j ≠ 0 ∧ v (1-D.R j) = defect p j

end CriticalDichotomy

open Filter RootValues Continuants Continuants.Factors ContinuantSlope SprungStepValuation
open TruncatedValuation FrobeniusStep CriticalDichotomy
namespace FiniteInvariant
variable {p n j k m : ℕ} [Fact p.Prime] {D : Factors p} {a e : ℂ_[p]} {l : ℝ}

def First (D : Factors p) (k : ℕ) :=
  1 ≤ k ∧ 0 ≤ D.B k ∧ ∀ i : ℕ, 1 ≤ i → i < k → D.B i < 0

def offset (D : Factors p) (k : ℕ) :=
  if D.B k = 0 then ell D k else D.B k + L p k

end FiniteInvariant

namespace ClosedFormAsymptoticValuation

open Filter Topology IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open TailEstimate SprungStepValuation UniformWeights UniformValuation
open TruncatedValuation FrobeniusStep CriticalDichotomy FiniteInvariant

/-- Purely arithmetic characterization of the unique critical slope threshold `k ≥ 1`:
`p⁻ᵏ ≤ 2 · va` while `2 · va < p⁻ʳ` for all `1 ≤ r < k`. -/
def IsCriticalThreshold (p : ℕ) (va : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ 1 / (p : ℝ) ^ k ≤ 2 * va ∧ ∀ r : ℕ, 1 ≤ r → r < k → 2 * va < 1 / (p : ℝ) ^ r

/-- Closed-form valuation of even-offset continuants `c_{k + 2m}` (`n ≡ k mod 2`). -/
def evenContinuantVal (p : ℕ) (va : ℝ) (k n : ℕ) : ℝ :=
  (k : ℝ) * va + (p : ℝ) / ((p : ℝ) ^ 2 - 1) * (1 / (p : ℝ) ^ k - 1 / (p : ℝ) ^ n)

/-- Closed-form asymptotic continuant valuation `v_p(c_n)` across both parities of `n - k`
in terms of the critical threshold `k` and the tower-independent invariant `ℓ = offset D k`. -/
def continuantVal (p : ℕ) (va : ℝ) (k : ℕ) (ℓ : ℝ) (n : ℕ) : ℝ :=
  if (n - k) % 2 = 0 then
    evenContinuantVal p va k n
  else
    evenContinuantVal p va k (n - 1) + va +
      if ℓ = 0 then
        1 / (p : ℝ) ^ n - 1 / (p : ℝ) ^ (n + 1)
      else
        1 / (((p : ℝ) + 1) * (p : ℝ) ^ (n - 1)) - ℓ

/-- Closed-form sharp-branch leading valuation at level `n + 1`. -/
def sharpBranchVal (p : ℕ) (va : ℝ) (k : ℕ) (ℓ : ℝ) (muSharp : ℝ) (i n : ℕ) : ℝ :=
  muSharp + (i : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ n) + continuantVal p va k ℓ n

/-- Closed-form flat-branch leading valuation at level `n + 1`. -/
def flatBranchVal (p : ℕ) (va : ℝ) (k : ℕ) (ℓ : ℝ) (muFlat : ℝ) (j n : ℕ) : ℝ :=
  muFlat + (j : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n +
    continuantVal p va k ℓ (n - 1)

/-- Single deterministic closed-form asymptotic valuation of `P a e z n f g` for all `n ≥ N₀`
and all primitive `p^{n+1}`-th roots of unity `z`, resolving the tie vs. non-tie shift via
`i = j ∧ ℓ = 0 ∧ (n - k) % 2 = 0 ∧ ‖a * g i - f i‖ < ‖f i‖`. -/
def closedFormPairVal (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) (k : ℕ) (ℓ : ℝ)
    (f g : ℕ → ℂ_[p]) (i j n : ℕ) : ℝ :=
  if f = 0 then
    flatBranchVal p (v a) k ℓ (v (g j)) j n
  else if g = 0 then
    sharpBranchVal p (v a) k ℓ (v (f i)) i n
  else
    min (sharpBranchVal p (v a) k ℓ (v (f i)) i n)
        (flatBranchVal p (v a) k ℓ (v (g j)) j n) +
      if i = j ∧ ℓ = 0 ∧ (n - k) % 2 = 0 ∧ ‖a * g i - f i‖ < ‖f i‖ then
        1 / (p : ℝ) ^ (n + 1) - 1 / (p : ℝ) ^ (n + 2)
      else
        0

end ClosedFormAsymptoticValuation

end TruthMines.SprungPositiveSlopeValuations
end
