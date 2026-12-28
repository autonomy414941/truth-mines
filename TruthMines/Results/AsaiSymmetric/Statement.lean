module

public import TruthMines.Results.SymmetricTensor.Statement

/-!
# Zero exclusion for symmetric powers against quadratic Asai transfers

Effective zero-free intervals without exceptional Landau–Siegel zeros for
Rankin–Selberg convolutions `L(s, Symᵐ(π) × (Π₄ ⊗ ξ))` against self-dual
cuspidal degree-four quadratic Asai transfers
`Π₄ = As⁺_{E/F}(π') ⊗ χ⁻¹` (`ω_{π'}|_{𝔸_F^×} = χ²`) attached to non-dihedral
tempered cuspidal representations `π'` of `GL₂(𝔸_E)` over quadratic extensions
`E / F` with `π'^σ ≁ π'` (Ramakrishnan, Duke Math. J. 114 (2002), 235–298;
Krishnamurthy, J. Reine Angew. Math. 564 (2003), 161–222; Anandavardhanan–Rajan,
Math. Ann. 348 (2010), 941–963, including parallel-weight-one Sasaki–Asai
transfers of odd icosahedral `(1, 2)`-signature `S₅`-quintic Galois
representations by Sasaki, Invent. Math. 215 (2019), 593–671).

Compare Thorner, IMRN 2025 (arXiv:2404.06482v2), Thorner–Zhao,
arXiv:2601.04189v1, Proposition 1.1 and Theorem 1.3, Wattanawanichkul,
arXiv:2504.05606v3, Theorem 1.3, `TruthMines.Results.SymmetricTensor`, and
`TruthMines.Results.SymplecticSpinor`. Unlike `GL₂ × GL₂` tensor transfers over
a single field (`(2 - A) Q ≤ 4`) or `GSp₄` symplectic spinor transfers
(`4 (3 - 2 w) Q ≤ 27`), the self-Rankin–Selberg square of `Π₄` decomposes as
`1_F ⊞ Λ²(Π₄) ⊞ (As⁺_{E/F}(Ad(π')) ⊗ ·)`, where the degree-six exterior square
`Λ²(Π₄) ≃ Ind_E^F(Ad(π'))` is unconditionally automorphic (either cuspidal of
degree six or an isobaric sum of two cuspidal degree-three representations),
whereas the degree-nine factor has no known automorphy in general. At unramified
prime powers `(v, k)` of `F`, tensor induction separates into two `Gal(E/F)`
coset regimes for reciprocal-pair traces `|b₁|, |b₂| ≤ 2`:

* on the trivial `Gal(E/F)`-coset (`coset = false`, covering all split primes of
  `E / F` and all even exponents `k` of inert primes, where Frobenius lies in
  `W_{E_w}` with `b₁ = b₂ = √(b_w + 2)`), `Q = (b₁ b₂)² ∈ [0, 16]` and
  `A = tr(Λ² Π₄) = b₁² + b₂² - 2 ∈ [-2, 6]`;
* on the nontrivial `Gal(E/F)`-coset (`coset = true`, covering all odd exponents
  `k` of inert primes of `E / F`, where tensor induction has eigenvalues
  `±{γ, γ⁻¹, 1, -1}` with `b₁ = γ + γ⁻¹`), `Q = b₁² ∈ [0, 4]` while `A = 0`,
  violating both `(2 - A) Q ≤ 4` (reaching `8`) and `4 (3 - 2 w) Q ≤ 27`.

Across both coset regimes simultaneously, `(Q, A)` obeys the sharp linear
envelope `0 ≤ Q ≤ 2 A + 4`. `Claim.asaiSymmetric` excludes real zeros on
`[-10⁻¹⁸ / L, 0]` uniformly across every symmetric-power degree `m ≥ 2` with
arbitrary unbounded real `GL₂` traces `a`, requiring even symmetric powers only
through `U_{2m+14}` at budget `L / (m + 1)` and only five fixed exterior-square
companions `A · U_k` (`0 ≤ k ≤ 4`, independent of `m`) at full budget `L`. The
degree threshold `m ≥ 2` is sharp across the entire symmetric-power tower: at
`m = 1`, setting `coset ≡ true` (`A ≡ 0`) and `b₁ = -a` on the Sato–Tate measure
satisfies all companion bounds with zero error while achieving `E[z] = -1`.

We use the disk coordinate `w = 200 (s - 1)` and pole-cleared representations
from `TruthMines.Results.Fourfold`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.AsaiSymmetric

open Fourfold SymmetricTensor

variable {ι : Type}

/-- Squared degree-four quadratic Asai trace at an unramified prime power:
`b₁²` on the nontrivial `Gal(E/F)`-coset (`coset j = true`, odd powers of inert
primes, where tensor induction has eigenvalues `±{γ, γ⁻¹, 1, -1}` with
`b₁ = γ + γ⁻¹`), and `(b₁ b₂)²` on the trivial `Gal(E/F)`-coset
(`coset j = false`, split primes and even powers of inert primes). -/
def asaiSq (coset : ι → Bool) (b₁ b₂ : ι → ℝ) (j : ι) : ℝ :=
  if coset j then b₁ j ^ 2 else (b₁ j * b₂ j) ^ 2

/-- Degree-six exterior-square trace `tr(Λ² Π₄) = tr(Ind_E^F(Ad(π')))` at an
unramified prime power: `0` on the nontrivial `Gal(E/F)`-coset (`coset j = true`,
where pairwise products of `±{γ, γ⁻¹, 1, -1}` are `{1, -1, γ, -γ, γ⁻¹, -γ⁻¹}`),
and `b₁² + b₂² - 2` on the trivial `Gal(E/F)`-coset (`coset j = false`). -/
def asaiExterior (coset : ι → Bool) (b₁ b₂ : ι → ℝ) (j : ι) : ℝ :=
  if coset j then 0 else b₁ j ^ 2 + b₂ j ^ 2 - 2

/-- Analytic trace system for `Symᵐ(π) × (Π₄ ⊗ ξ)` against a tempered quadratic
Asai parameter `(coset, b₁, b₂)`, with arbitrary unbounded real `GL₂` trace `a`
and five fixed exterior-square companions `0 ≤ k ≤ 4` independent of `m`. -/
def AsaiSystem (m : ℕ) (L : ℝ) (μ : ℝ → ι → ℝ)
    (coset : ι → Bool) (a b₁ b₂ z : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ μ u j) ∧
  (∀ j, |b₁ j| ≤ 2 ∧ |b₂ j| ≤ 2) ∧
  (∀ j, z j ^ 2 ≤ P m a j * asaiSq coset b₁ b₂ j) ∧
  Represents L μ z 0 f ∧
  Companion L μ (asaiSq coset b₁ b₂) 1 ∧
  (∀ k ≤ 2 * m + 14,
    Companion (L / (m + 1)) μ (U a k) (if k = 0 then 1 else 0)) ∧
  ∀ k ≤ 4,
    Companion L μ (asaiExterior coset b₁ b₂ * U a k) 0

/-- Uniform zero exclusion for `Symᵐ(π) × (Π₄ ⊗ ξ)` across every degree `m ≥ 2`. -/
def Claim.asaiSymmetric : Prop :=
  ∀ {ι : Type} {m : ℕ} {L : ℝ} {μ : ℝ → ι → ℝ}
    {coset : ι → Bool} {a b₁ b₂ z : ι → ℝ} {f : ℂ → ℂ},
    2 ≤ m → 1 ≤ L → AsaiSystem m L μ coset a b₁ b₂ z f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 18 * L) → f (-(h : ℂ)) ≠ 0

end TruthMines.Results.AsaiSymmetric
