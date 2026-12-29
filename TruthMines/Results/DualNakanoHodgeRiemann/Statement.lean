/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Hodge.CovectorWedge
public import TruthMines.Core.Geometry.Hodge.HodgeCovectorWedge
public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeWeights
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.ContinuousOn

/-!
# Negative Resolution of Chen's Question 6.2 and Hodge–Riemann Positivity of Dual-Nakano Determinants on `ℂ⁴`

Dinh and Nguyên ([*On the Lefschetz and Hodge–Riemann theorems*, *Illinois J. Math.* **57**(1)
(2013), 121–144, Definition 2.1 and Problem 2.3](https://doi.org/10.1215/ijm/1403534489))
introduced the pointwise Hodge–Riemann cone of constant real `(k, k)`-forms on `ℂⁿ` and asked
whether `det M` lies in the Hodge–Riemann cone for every Griffiths-positive Hermitian `k × k`
matrix `M = (α_{ab})` of constant `(1, 1)`-forms on `ℂⁿ`.

Zhangchi Chen ([*Nakano-positive determinants outside the Hodge–Riemann cone*,
`arXiv:2609.07964v2` (September 2026)](https://arxiv.org/abs/2609.07964)) proved that for every
`n ≥ 4` and `2 ≤ k ≤ n - 2`, there exist Nakano-positive (and, by transposition, dual
Nakano-positive) Hermitian `k × k` matrices `M` of constant `(1, 1)`-forms on `ℂⁿ` whose
determinant has singular Lefschetz operator `L^{1, n - k - 1}_{det M}` (Theorem A), whereas under
the simultaneous diagonalizability (SD) condition `M = ∑_j B_j V_j`, `det M` is Hodge–Riemann in
every bidegree `p + q = n - k` with `min(p, q) ≤ 1` (Theorem B and Corollary 1.3). Because the
counterexamples of Theorem A fail dual Nakano positivity in the minimal open case `(k, n) = (2, 4)`,
Chen posed:

* **Question 6.2 (`arXiv:2609.07964v2`, p. 16)**: *Does there exist a Hermitian `2 × 2` matrix `M`
  of constant `(1, 1)`-forms on `ℂ⁴` that is both Nakano positive and dual Nakano positive and for
  which `L^{1, 1}_{det M}` is singular?*

This module specifies two theorems resolving Question 6.2 in the negative and establishing full
membership in the Dinh–Nguyên Hodge–Riemann cone without simultaneous diagonalizability:

1. **`Claim.question_6_2_negative`**: No Hermitian `2 × 2` matrix `M` of constant `(1, 1)`-forms
   on `ℂ⁴` that is both Nakano positive and dual Nakano positive has singular Lefschetz map
   `L^{1, 1}_{det M} : V^{1, 1} → V^{3, 3}`.
2. **`Claim.det_isHodgeRiemann_of_nakano_and_dualNakano`**: For every Hermitian `2 × 2` matrix `M`
   of constant `(1, 1)`-forms on `ℂ⁴` that is both Nakano positive and dual Nakano positive and
   every positive definite (Kähler) constant `(1, 1)`-form `ω` on `ℂ⁴`, `det M` is Hodge–Riemann
   with respect to `ω` in the sense of Dinh–Nguyên (`Definition 2.1`) across all bidegrees
   `p + q = 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.DualNakanoHodgeRiemann

open Complex Set
open scoped BigOperators
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann

noncomputable section

/-- The complex vector space `V^{p, q}` of constant `(p, q)`-forms on `ℂⁿ`
(`arXiv:2609.07964v2`, §1, p. 2), realized as the `i (p - q)` weight eigenspace of the
infinitesimal complex-structure operator `K` inside native real alternating `(p + q)`-covectors
`Alt (p + q) (Fin n → ℂ)`. -/
def BidegreeForms (n p q : ℕ) : Submodule ℂ (Alt (p + q) (Fin n → ℂ)) where
  carrier := {α | K α = weight (p + q) p • α}
  zero_mem' := by
    change K (0 : Alt (p + q) (Fin n → ℂ)) = weight (p + q) p • (0 : Alt (p + q) (Fin n → ℂ))
    rw [map_zero]
    ext v
    change (0 : ℂ) = weight (p + q) p * 0
    exact (mul_zero _).symm
  add_mem' := by
    intro a b ha hb
    change K (a + b) = weight (p + q) p • (a + b)
    rw [map_add, ha, hb, smul_add]
  smul_mem' := by
    intro c a ha
    change K (c • a) = weight (p + q) p • (c • a)
    rw [map_smul, ha, smul_comm c (weight (p + q) p)]

/-- Complex conjugation `ᾱ` of a constant differential `d`-form on `ℂⁿ`. -/
def conjForm {n d : ℕ} (α : Alt d (Fin n → ℂ)) : Alt d (Fin n → ℂ) where
  toAlternatingMap := Complex.conjCLE.toLinearEquiv.toLinearMap.compAlternatingMap α.toAlternatingMap
  cont := Complex.conjCLE.continuous.comp α.cont

/-- A constant differential `d`-form `α` on `ℂⁿ` is real if `ᾱ = α`. -/
def IsRealForm {n d : ℕ} (α : Alt d (Fin n → ℂ)) : Prop :=
  conjForm α = α

/-- A constant `(1, 1)`-form `ω` on `ℂⁿ` is positive definite (a linear Kähler form,
`arXiv:2609.07964v2`, §1 and §2.1, pp. 1, 5) if it is a real `(1, 1)`-form whose associated
Hermitian form `ξ ↦ ω(ξ, i ξ)` is strictly positive on `ℂⁿ \ {0}`. -/
def IsPositive11Form (n : ℕ) (ω : Alt 2 (Fin n → ℂ)) : Prop :=
  ω ∈ BidegreeForms n 1 1 ∧ IsRealForm ω ∧
    ∀ ξ : Fin n → ℂ, ξ ≠ 0 → 0 < (ω ![ξ, Complex.I • ξ]).re

/-- A `k × k` matrix `M = (α_{ab})` of constant `2`-forms on `ℂⁿ` is a Hermitian matrix of
constant `(1, 1)`-forms (`arXiv:2609.07964v2`, §1 and §2.2, pp. 2, 5) if every entry `M a b` has
bidegree `(1, 1)` and `conjForm (M a b) = M b a`. -/
def IsHermitian11Matrix (n k : ℕ) (M : Matrix (Fin k) (Fin k) (Alt 2 (Fin n → ℂ))) : Prop :=
  (∀ a b : Fin k, M a b ∈ BidegreeForms n 1 1) ∧
  (∀ a b : Fin k, conjForm (M a b) = M b a)

/-- The sesquilinear pairing `(ξ, η) ↦ α(ξ, i η) - i α(ξ, η)` extracting the Hermitian coefficient
tensor `∑_{μ, ν} A_{μ ν̄} ξ_μ η̄_ν` of a constant `(1, 1)`-form
`α = (i / 2) ∑_{μ, ν} A_{μ ν̄} dz_μ ∧ dz̄_ν` (`arXiv:2609.07964v2`, §2.2, eq. (2), p. 5). -/
def formSesquilinear {n : ℕ} (α : Alt 2 (Fin n → ℂ)) (ξ η : Fin n → ℂ) : ℂ :=
  α ![ξ, Complex.I • η] - Complex.I * α ![ξ, η]

/-- Nakano positivity of a `k × k` matrix `M` of constant `(1, 1)`-forms on `ℂⁿ`
(`arXiv:2609.07964v2`, §2.2, p. 5; Nakano 1955):
`∑_{a, b, μ, ν} A_{a b̄ μ ν̄} u_{a μ} ū_{b ν} > 0` for every nonzero `u ∈ ℂᵏ ⊗ ℂⁿ`. -/
def IsNakanoPositive (n k : ℕ) (M : Matrix (Fin k) (Fin k) (Alt 2 (Fin n → ℂ))) : Prop :=
  ∀ u : Fin k → Fin n → ℂ, u ≠ 0 →
    0 < (∑ a : Fin k, ∑ b : Fin k, formSesquilinear (M a b) (u a) (u b)).re

/-- Dual Nakano positivity of a `k × k` matrix `M` of constant `(1, 1)`-forms on `ℂⁿ`
(`arXiv:2609.07964v2`, §2.2, p. 5; Finski 2022, §2.1): the transpose `Mᵀ` is Nakano positive,
equivalently `∑_{a, b, μ, ν} A_{b ā μ ν̄} u_{a μ} ū_{b ν} > 0` for every nonzero `u ∈ ℂᵏ ⊗ ℂⁿ`. -/
def IsDualNakanoPositive (n k : ℕ) (M : Matrix (Fin k) (Fin k) (Alt 2 (Fin n → ℂ))) : Prop :=
  IsNakanoPositive n k M.transpose

/-- The determinant `(2, 2)`-form `det M = α₀₀ ∧ α₁₁ - α₀₁ ∧ α₁₀` of a `2 × 2` matrix `M` of
constant `(1, 1)`-forms on `ℂⁿ` (`arXiv:2609.07964v2`, §2.2, p. 6). -/
def det2x2 {n : ℕ} (M : Matrix (Fin 2) (Fin 2) (Alt 2 (Fin n → ℂ))) : Alt 4 (Fin n → ℂ) :=
  wedgeCovector (M 0 0) (M 1 1) - wedgeCovector (M 0 1) (M 1 0)

/-- Iterated exterior power `ω^m` of a constant `2`-form `ω` on `ℂⁿ`, valued in
`Alt (m + m) (Fin n → ℂ)`. -/
def formPow11 {n : ℕ} (ω : Alt 2 (Fin n → ℂ)) : (m : ℕ) → Alt (m + m) (Fin n → ℂ)
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (1 : ℂ)
  | m + 1 =>
      cast (congrArg (fun d => Alt d (Fin n → ℂ)) (by omega : 2 + (m + m) = (m + 1) + (m + 1)))
        (wedgeCovector ω (formPow11 ω m))

/-- The pointwise Lefschetz operator `L^{p, q}_Ω : V^{p, q} → V^{p + k, q + k}` (`α ↦ α ∧ Ω`)
associated to a `(k, k)`-form `Ω ∈ V^{k, k}` on `ℂⁿ` (`arXiv:2609.07964v2`, §1, p. 2; when
`p + q = n - k`, the target `V^{p + k, q + k}` is `V^{n - q, n - p}`). -/
def lefschetzMap (n k p q : ℕ) (Ω : Alt (k + k) (Fin n → ℂ))
    (hΩ : Ω ∈ BidegreeForms n k k) :
    BidegreeForms n p q →ₗ[ℂ] BidegreeForms n (p + k) (q + k) :=
  let hdeg : (p + q) + (k + k) = (p + k) + (q + k) := by omega
  { toFun := fun α =>
      ⟨cast (congrArg (fun d => Alt d (Fin n → ℂ)) hdeg) (wedgeCovector α.1 Ω), by
        have hcastK : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (w : Alt m₁ (Fin n → ℂ)),
            K (cast (congrArg (fun d => Alt d (Fin n → ℂ)) h) w) =
              cast (congrArg (fun d => Alt d (Fin n → ℂ)) h) (K w) := by
          intro m₁ m₂ h w
          subst h
          rfl
        have hαrot := (hodgeWeight_iff_rotationCharacter α.1 p).1 α.2
        have hΩrot := (hodgeWeight_iff_rotationCharacter Ω k).1 hΩ
        have hwrot : K (wedgeCovector α.1 Ω) =
            weight ((p + q) + (k + k)) (p + k) • wedgeCovector α.1 Ω := by
          apply (hodgeWeight_iff_rotationCharacter (wedgeCovector α.1 Ω) (p + k)).2
          intro v t
          rw [wedgeCovector_rotation α.1 Ω t
            (Complex.exp (t • weight (p + q) p)) (Complex.exp (t • weight (k + k) k))
            (fun w => hαrot w t) (fun w => hΩrot w t) v, ← Complex.exp_add]
          congr 2
          simp only [weight, Complex.real_smul]
          push_cast
          ring
        change K (cast (congrArg (fun d => Alt d (Fin n → ℂ)) hdeg) (wedgeCovector α.1 Ω)) =
          weight ((p + k) + (q + k)) (p + k) •
            cast (congrArg (fun d => Alt d (Fin n → ℂ)) hdeg) (wedgeCovector α.1 Ω)
        rw [hcastK hdeg, hwrot, covector_cast_csmul hdeg]
        exact congrArg
          (fun z : ℂ => z • cast (congrArg (fun d => Alt d (Fin n → ℂ)) hdeg) (wedgeCovector α.1 Ω))
          (congrArg (fun m => weight m (p + k)) hdeg)⟩
    map_add' := fun α β => by
      apply Subtype.ext
      exact (congrArg (cast (congrArg (fun d => Alt d (Fin n → ℂ)) hdeg))
        (wedgeCovector_add_left α.1 β.1 Ω)).trans
        (covector_cast_add hdeg (wedgeCovector α.1 Ω) (wedgeCovector β.1 Ω))
    map_smul' := fun c α => by
      dsimp only [RingHom.id_apply]
      apply Subtype.ext
      exact (congrArg (cast (congrArg (fun d => Alt d (Fin n → ℂ)) hdeg))
        (wedgeCovector_csmul_left c α.1 Ω)).trans
        (covector_cast_csmul hdeg c (wedgeCovector α.1 Ω)) }

/-- A constant `(k, k)`-form `Ω` on `ℂⁿ` is Lefschetz for bidegree `(p, q)` (with `p + q + k = n`)
if `Ω` is a real `(k, k)`-form and `L^{p, q}_Ω : V^{p, q} → V^{n - q, n - p}` is a linear
isomorphism (`arXiv:2609.07964v2`, Definition 2.1, p. 5; Dinh–Nguyên 2013, Definition 2.1). -/
def IsLefschetzForm (n k p q : ℕ) (Ω : Alt (k + k) (Fin n → ℂ)) : Prop :=
  p + q + k = n ∧
  ∃ hΩ : Ω ∈ BidegreeForms n k k,
    IsRealForm Ω ∧ Function.Bijective (lefschetzMap n k p q Ω hΩ)

/-- Exterior product `Ω ∧ ω^{2 r}` valued in `Alt ((k + 2 * r) + (k + 2 * r)) (Fin n → ℂ)`,
appearing in Dinh–Nguyên's definition of the Hodge–Riemann cone (`arXiv:2609.07964v2`,
Definition 2.1, p. 5). -/
def wedgeRefEvenPow {n k : ℕ} (Ω : Alt (k + k) (Fin n → ℂ)) (ω : Alt 2 (Fin n → ℂ)) (r : ℕ) :
    Alt ((k + 2 * r) + (k + 2 * r)) (Fin n → ℂ) :=
  cast (congrArg (fun d => Alt d (Fin n → ℂ))
      (by omega : (k + k) + ((2 * r) + (2 * r)) = (k + 2 * r) + (k + 2 * r)))
    (wedgeCovector Ω (formPow11 ω (2 * r)))

/-- Dinh–Nguyên Hodge–Riemann property for a specific bidegree `(p, q)` with `p + q = n - k`
relative to a positive reference `(1, 1)`-form `ω` (`arXiv:2609.07964v2`, Definition 2.1, p. 5;
Dinh–Nguyên 2013, Definition 2.1): there exists a continuous path `t ↦ Ω t` (`t ∈ [0, 1]`) of
real `(k, k)`-forms with `Ω 0 = Ω` and `Ω 1 = ω^k` such that `Ω t ∧ ω^{2 r}` is Lefschetz for
`(p - r, q - r)` for every `0 ≤ r ≤ min p q` and every `t ∈ [0, 1]`. -/
def IsHodgeRiemannForBidegree (n k p q : ℕ) (ω : Alt 2 (Fin n → ℂ))
    (Ω : Alt (k + k) (Fin n → ℂ)) : Prop :=
  p + q + k = n ∧
  ∃ Ωpath : ℝ → Alt (k + k) (Fin n → ℂ),
    ContinuousOn Ωpath (Icc (0 : ℝ) 1) ∧
    Ωpath 0 = Ω ∧
    Ωpath 1 = formPow11 ω k ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Ωpath t ∈ BidegreeForms n k k ∧ IsRealForm (Ωpath t)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℕ, r ≤ min p q →
      IsLefschetzForm n (k + 2 * r) (p - r) (q - r) (wedgeRefEvenPow (Ωpath t) ω r)

/-- A constant `(k, k)`-form `Ω` on `ℂⁿ` belongs to the Dinh–Nguyên Hodge–Riemann cone relative to
a positive reference `(1, 1)`-form `ω` (`arXiv:2609.07964v2`, Definition 2.1, p. 5) if it is
Hodge–Riemann for every bidegree `(p, q)` with `p + q = n - k`. -/
def IsHodgeRiemannForm (n k : ℕ) (ω : Alt 2 (Fin n → ℂ))
    (Ω : Alt (k + k) (Fin n → ℂ)) : Prop :=
  ∀ p q : ℕ, p + q + k = n → IsHodgeRiemannForBidegree n k p q ω Ω

/-- **Negative Resolution of Zhangchi Chen's Open Question 6.2 (`arXiv:2609.07964v2`, p. 16)**:
There does not exist a Hermitian `2 × 2` matrix `M` of constant `(1, 1)`-forms on `ℂ⁴` that is
both Nakano positive and dual Nakano positive and for which `L^{1, 1}_{det M}` is singular. -/
def Claim.question_6_2_negative : Prop :=
  ¬ ∃ M : Matrix (Fin 2) (Fin 2) (Alt 2 (Fin 4 → ℂ)),
      IsHermitian11Matrix 4 2 M ∧
      IsNakanoPositive 4 2 M ∧
      IsDualNakanoPositive 4 2 M ∧
      ¬ IsLefschetzForm 4 2 1 1 (det2x2 M)

/-- **Full Hodge–Riemann Cone Membership of Dual-Nakano `2 × 2` Determinants on `ℂ⁴`**
(advancing Dinh–Nguyên, *Illinois J. Math.* **57** (2013), Problem 2.3 and Z. Chen,
`arXiv:2609.07964v2`, Theorem B, Corollary 1.3, and Question 6.2 without simultaneous
diagonalizability):
For every Hermitian `2 × 2` matrix `M` of constant `(1, 1)`-forms on `ℂ⁴` that is both Nakano
positive and dual Nakano positive and every positive definite constant `(1, 1)`-form `ω` on `ℂ⁴`,
`det M` belongs to the Dinh–Nguyên Hodge–Riemann cone relative to `ω` across all bidegrees
`p + q = 2`. -/
def Claim.det_isHodgeRiemann_of_nakano_and_dualNakano : Prop :=
  ∀ (M : Matrix (Fin 2) (Fin 2) (Alt 2 (Fin 4 → ℂ)))
    (ω : Alt 2 (Fin 4 → ℂ)),
    IsHermitian11Matrix 4 2 M →
    IsNakanoPositive 4 2 M →
    IsDualNakanoPositive 4 2 M →
    IsPositive11Form 4 ω →
    IsHodgeRiemannForm 4 2 ω (det2x2 M)

end

end TruthMines.Results.DualNakanoHodgeRiemann
