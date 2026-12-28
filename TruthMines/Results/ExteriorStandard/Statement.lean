module

public import TruthMines.Results.SymmetricTensor.Statement

/-!
# Zero exclusion for symmetric powers against degree-five exterior-square lifts and lift-free higher-rank partners

Effective zero-free intervals without exceptional Landau–Siegel zeros in two
settings beyond `GL₂` tensor transfers (`TruthMines.Results.SymmetricTensor`)
and degree-four symplectic spinor transfers (`TruthMines.Results.SymplecticSpinor`):

1. **Degree-five exterior-square / genus-two Siegel standard lifts
   (`Claim.exteriorStandard`, all symmetric powers `m ≥ 3`):**
   Every tempered degree-four symplectic parameter of trivial symplectic
   multiplier has unramified reciprocal-pair traces `|s₁|, |s₂| ≤ 2`, so its
   reduced degree-five exterior-square (standard `PGSp₄ ≃ SO₅`) trace
   `w = 1 + s₁ s₂` in `Λ²(Σ) = 1 ⊞ W₅` (Kim, J. Amer. Math. Soc. 16 (2003),
   139–183, Theorem 5.3.1; Weissauer, Lecture Notes in Math. 1968 (2009);
   Pitale–Saha–Schmidt, Mem. Amer. Math. Soc. 232 (2014), no. 1090; Böcherer–Heim,
   Math. Z. 254 (2006), 485–503) satisfies `-3 ≤ w ≤ 5` at every unramified
   prime power, even though `W₅` has no known automorphic exterior-square or
   symmetric-square lift on `GL₁₀` or `GL₁₅`. On `[-3, 5]`, `w` satisfies the
   sharp cubic envelope `(19 - 2 w) w² ≤ 225` (ratio `225 / 19 ≈ 11.842 < 16 = (3 + 1)²`).
   `Claim.exteriorStandard` excludes real zeros on `[-10⁻²² / L, 0]` uniformly
   for every `m ≥ 3` with arbitrary unbounded real `GL₂` traces `a`, using even
   symmetric powers through `U_{2m+56}` and mixed `w U_k` traces through
   `U_{m+12}` at budget `L / (m + 1)`. The threshold `m ≥ 3` is sharp for this
   companion cone: for `m ∈ {1, 2}`, `(m + 1)² ≤ 9 < 225 / 19` and antipodal
   Sato–Tate measures setting `w = ±|V_m(a)| ∈ [-3, 3] ⊂ [-3, 5]` annihilate
   `U_k(a)` and `w U_k(a)` for all `k ≥ 1` while forcing `E[z] = -1`.

2. **Lift-free higher-rank partners (`Claim.liftFreeBounded`, all `m ≥ 1` with
   `0 ≤ Q ≤ ((m + 1) / 2)²` and zero mixed companions):**
   Compare Thorner, IMRN 2025 (arXiv:2404.06482v2), Thorner–Zhao,
   arXiv:2601.04189v1, and Wattanawanichkul, arXiv:2504.05606v3, Theorem 1.3,
   where self-dual convolutions against a general higher-rank cuspidal partner
   `Π'` on `GL_d` lack known functorial lifts `Λ²(Π')` or `Sym²(Π')` to supply
   mixed companions. Using only the diagonal companion `Q` (pole `1`), the
   single-form `GL₂` even symmetric powers `U_k(a)` through `U_{12m+6}` at
   budget `L / (m + 1)`, and no mixed companions between `a` and `Q`,
   `Claim.liftFreeBounded` excludes real zeros on
   `[-1 / (10²⁰ (m + 1)¹⁴ L), 0]` whenever `0 ≤ Q ≤ ((m + 1) / 2)²` (covering
   arbitrary-rank regular algebraic self-dual cuspidal representations `Π'` of
   `GL_d(𝔸_F)` via Caraiani, Duke Math. J. 161 (2012), 2311–2413, for every
   `d ≥ 2` and `m ≥ 2 d - 1` with unconditional target entirety by unequal
   degrees `m + 1 ≥ 2 d > d`).

We use the disk coordinate `w_disk = 200 (s - 1)` and pole-cleared
representations from `TruthMines.Results.Fourfold`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ExteriorStandard

open Fourfold SymmetricTensor

variable {ι : Type}

/-- Analytic system for `Symᵐ(π) × (W₅ ⊗ ξ)` against a degree-five
exterior-square / standard parameter `w` bounded in `[-3, 5]` (such as
`w = 1 + s₁ s₂` for `|s₁|, |s₂| ≤ 2`), with arbitrary real `GL₂` trace `a`. -/
def ExteriorSystem (m : ℕ) (L : ℝ) (μ : ℝ → ι → ℝ)
    (a w z : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ μ u j) ∧
  (∀ j, -3 ≤ w j ∧ w j ≤ 5) ∧
  (∀ j, z j ^ 2 ≤ P m a j * w j ^ 2) ∧
  Represents L μ z 0 f ∧
  Companion L μ (fun j => w j ^ 2) 1 ∧
  (∀ k ≤ 2 * m + 56,
    Companion (L / (m + 1)) μ (U a k) (if k = 0 then 1 else 0)) ∧
  ∀ k ≤ m + 12,
    Companion (L / (m + 1)) μ (w * U a k) 0

/-- Uniform zero exclusion for `Symᵐ(π) × (W₅ ⊗ ξ)` across every degree `m ≥ 3`. -/
def Claim.exteriorStandard : Prop :=
  ∀ {ι : Type} {m : ℕ} {L : ℝ} {μ : ℝ → ι → ℝ}
    {a w z : ι → ℝ} {f : ℂ → ℂ},
    3 ≤ m → 1 ≤ L → ExteriorSystem m L μ a w z f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 22 * L) → f (-(h : ℂ)) ≠ 0

/-- Lift-free analytic system for `Symᵐ(π) × (Π' ⊗ ξ)` against any partner with
squared trace `0 ≤ Q ≤ ((m + 1) / 2)²` and arbitrary real `GL₂` trace `a`,
requiring no mixed companions between `a` and `Q`. -/
def LiftFreeSystem (m : ℕ) (L : ℝ) (μ : ℝ → ι → ℝ)
    (a Q z : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ μ u j) ∧
  (∀ j, 0 ≤ Q j ∧ Q j ≤ ((m + 1 : ℝ) / 2) ^ 2) ∧
  (∀ j, z j ^ 2 ≤ P m a j * Q j) ∧
  Represents L μ z 0 f ∧
  Companion L μ Q 1 ∧
  ∀ k ≤ 12 * m + 6,
    Companion (L / (m + 1)) μ (U a k) (if k = 0 then 1 else 0)

/-- Uniform lift-free zero exclusion for `Symᵐ(π) × (Π' ⊗ ξ)` across every `m ≥ 1`
whenever `0 ≤ Q ≤ ((m + 1) / 2)²` (in particular `m ≥ 2 d - 1` for any tempered
degree-`d` partner). -/
def Claim.liftFreeBounded : Prop :=
  ∀ {ι : Type} {m : ℕ} {L : ℝ} {μ : ℝ → ι → ℝ}
    {a Q z : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ m → 1 ≤ L → LiftFreeSystem m L μ a Q z f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 20 * ((m : ℝ) + 1) ^ 14 * L) → f (-(h : ℂ)) ≠ 0

end TruthMines.Results.ExteriorStandard
