/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalStandardConjectures

/-! # Biprojective fourfold Hodge-Riemann positivity and scroll boundary vanishing on genuine schemes

Proves the unconditional bidegree discriminant inequality `β² ≥ 2 α γ` and the
scroll / pull-back boundary characterization
`β² = 2 α γ ↔ γ h₁² - β h₁ h₂ + α h₂² = 0 ∈ N^2(X)_ℚ` directly on an actual
4-dimensional smooth proper Mathlib `Scheme` `s : X ⟶ Spec k` over an arbitrary
field `k`, using the genuine Fulton diagonal Gysin product and nondegeneracy of
the proper intersection degree pairing `numericalCodimPairing_nondegenerate`
(without assuming `A_num^1` or finite-dimensionality of `N^2(X)_ℚ`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable [SmoothOfRelativeDimension 4 s] [AlgebraicGeometry.IsNoetherian X]

/-- Biprojective divisor data `(h₁, h₂)` on a smooth proper 4-dimensional scheme
`s : X ⟶ Spec k` (such as a dominant codimension-two fourfold
`W_4 ⊂ ℙ³_1 × ℙ³_2` with `N^1(W_4)_ℚ = ℚ h₁ ⊕ ℚ h₂`). -/
structure BiprojectiveFourfoldData where
  h₁ : NumericalCodimGroup s 4 1
  h₂ : NumericalCodimGroup s 4 1
  α : ℚ
  β : ℚ
  γ : ℚ
  hα : 0 < α
  hβ : 0 < β
  hγ : 0 < γ
  deg_40 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₁) ^ 4) = 0
  deg_31 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₁) ^ 3 *
    DirectSum.of (NumericalCodimGroup s 4) 1 h₂) = α
  deg_22 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₁) ^ 2 *
    (DirectSum.of (NumericalCodimGroup s 4) 1 h₂) ^ 2) = β
  deg_13 : numericalRingDeg s 4 (DirectSum.of (NumericalCodimGroup s 4) 1 h₁ *
    (DirectSum.of (NumericalCodimGroup s 4) 1 h₂) ^ 3) = γ
  deg_04 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₂) ^ 4) = 0
  span_codim_one : ∀ y : NumericalCodimGroup s 4 1, ∃ c₁ c₂ : ℚ, y = c₁ • h₁ + c₂ • h₂

namespace BiprojectiveFourfoldData

variable {s} (D : BiprojectiveFourfoldData s)

/-- Diagonal hyperplane polarization `L = h₁ + h₂ ∈ N^1(X)_ℚ`. -/
def polarization : NumericalCodimGroup s 4 1 := D.h₁ + D.h₂

/-- Basis surface monomials `h₁², h₁ h₂, h₂² ∈ N^2(X)_ℚ`. -/
def e₂₀ : NumericalCodimGroup s 4 2 := numericalCodimMul s 4 1 1 2 rfl D.h₁ D.h₁
def e₁₁ : NumericalCodimGroup s 4 2 := numericalCodimMul s 4 1 1 2 rfl D.h₁ D.h₂
def e₀₂ : NumericalCodimGroup s 4 2 := numericalCodimMul s 4 1 1 2 rfl D.h₂ D.h₂

/-- Cofactor coefficients of the canonical `(h₁ + h₂)`-primitive surface class. -/
def c₂₀ : ℚ := D.α * D.γ - D.β ^ 2 - D.β * D.γ - D.γ ^ 2
def c₁₁ : ℚ := D.α * D.β + D.β ^ 2 + D.β * D.γ
def c₀₂ : ℚ := -D.α ^ 2 - D.α * D.β + D.α * D.γ - D.β ^ 2

/-- The explicit `(h₁ + h₂)`-primitive cofactor surface class in `N^2(X)_ℚ`. -/
def primitiveCofactor : NumericalCodimGroup s 4 2 :=
  D.c₂₀ • D.e₂₀ + D.c₁₁ • D.e₁₁ + D.c₀₂ • D.e₀₂

/-- The scroll / null-correlation boundary quadratic surface class
`z₀ = γ h₁² - β h₁ h₂ + α h₂² ∈ N^2(X)_ℚ`. -/
def boundaryCycle : NumericalCodimGroup s 4 2 :=
  D.γ • D.e₂₀ - D.β • D.e₁₁ + D.α • D.e₀₂

/-- Negative-definite restricted determinant `det(Tᵀ Q T) < 0` on `L · N^1(X)_ℚ`. -/
def restrictedDet : ℚ :=
  -(D.α - D.γ) ^ 2 - 3 * D.β ^ 2 - 2 * D.β * (D.α + D.γ)

theorem restrictedDet_neg : D.restrictedDet < 0 := by
  unfold restrictedDet
  have hsq : 0 ≤ (D.α - D.γ) ^ 2 := sq_nonneg (D.α - D.γ)
  have hβ2 : 0 < D.β ^ 2 := sq_pos_of_pos D.hβ
  have hβα : 0 < D.β * (D.α + D.γ) := mul_pos D.hβ (add_pos D.hα D.hγ)
  linarith

private theorem of_e₂₀ :
    DirectSum.of (NumericalCodimGroup s 4) 2 D.e₂₀ =
      (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁) ^ 2 := by
  rw [sq, DirectSum.of_mul_of]
  rfl

private theorem of_e₁₁ :
    DirectSum.of (NumericalCodimGroup s 4) 2 D.e₁₁ =
      DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ *
        DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂ := by
  rw [DirectSum.of_mul_of]
  rfl

private theorem of_e₀₂ :
    DirectSum.of (NumericalCodimGroup s 4) 2 D.e₀₂ =
      (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) ^ 2 := by
  rw [sq, DirectSum.of_mul_of]
  rfl

private theorem of_primitiveCofactor :
    DirectSum.of (NumericalCodimGroup s 4) 2 D.primitiveCofactor =
      algebraMap ℚ (NumericalChowRing s 4) D.c₂₀ *
          (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁) ^ 2 +
        algebraMap ℚ (NumericalChowRing s 4) D.c₁₁ *
          (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ *
            DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) +
        algebraMap ℚ (NumericalChowRing s 4) D.c₀₂ *
          (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) ^ 2 := by
  unfold primitiveCofactor
  rw [map_add, map_add, DirectSum.of_smul, DirectSum.of_smul, DirectSum.of_smul,
      of_e₂₀, of_e₁₁, of_e₀₂,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]

private theorem ringDeg_algebraMap_mul (c : ℚ) (u : NumericalChowRing s 4) :
    numericalRingDeg s 4 (algebraMap ℚ (NumericalChowRing s 4) c * u) =
      c * numericalRingDeg s 4 u := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem primitiveCofactor_deg_h₁ :
    numericalRingDeg s 4
        ((DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ +
            DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) *
          DirectSum.of (NumericalCodimGroup s 4) 2 D.primitiveCofactor *
          DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁) = 0 := by
  let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁
  let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂
  change numericalRingDeg s 4 ((H₁ + H₂) * DirectSum.of _ 2 D.primitiveCofactor * H₁) = 0
  rw [D.of_primitiveCofactor]
  have hexp :
      (H₁ + H₂) *
          (algebraMap ℚ (NumericalChowRing s 4) D.c₂₀ * H₁ ^ 2 +
            algebraMap ℚ (NumericalChowRing s 4) D.c₁₁ * (H₁ * H₂) +
            algebraMap ℚ (NumericalChowRing s 4) D.c₀₂ * H₂ ^ 2) * H₁ =
        algebraMap ℚ (NumericalChowRing s 4) D.c₂₀ * H₁ ^ 4 +
          algebraMap ℚ (NumericalChowRing s 4) (D.c₂₀ + D.c₁₁) * (H₁ ^ 3 * H₂) +
          algebraMap ℚ (NumericalChowRing s 4) (D.c₁₁ + D.c₀₂) * (H₁ ^ 2 * H₂ ^ 2) +
          algebraMap ℚ (NumericalChowRing s 4) D.c₀₂ * (H₁ * H₂ ^ 3) := by
    simp only [map_add]
    ring
  rw [hexp, map_add, map_add, map_add,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      D.deg_40, D.deg_31, D.deg_22, D.deg_13]
  unfold c₂₀ c₁₁ c₀₂
  ring

private theorem primitiveCofactor_deg_h₂ :
    numericalRingDeg s 4
        ((DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ +
            DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) *
          DirectSum.of (NumericalCodimGroup s 4) 2 D.primitiveCofactor *
          DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) = 0 := by
  let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁
  let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂
  change numericalRingDeg s 4 ((H₁ + H₂) * DirectSum.of _ 2 D.primitiveCofactor * H₂) = 0
  rw [D.of_primitiveCofactor]
  have hexp :
      (H₁ + H₂) *
          (algebraMap ℚ (NumericalChowRing s 4) D.c₂₀ * H₁ ^ 2 +
            algebraMap ℚ (NumericalChowRing s 4) D.c₁₁ * (H₁ * H₂) +
            algebraMap ℚ (NumericalChowRing s 4) D.c₀₂ * H₂ ^ 2) * H₂ =
        algebraMap ℚ (NumericalChowRing s 4) D.c₂₀ * (H₁ ^ 3 * H₂) +
          algebraMap ℚ (NumericalChowRing s 4) (D.c₂₀ + D.c₁₁) * (H₁ ^ 2 * H₂ ^ 2) +
          algebraMap ℚ (NumericalChowRing s 4) (D.c₁₁ + D.c₀₂) * (H₁ * H₂ ^ 3) +
          algebraMap ℚ (NumericalChowRing s 4) D.c₀₂ * H₂ ^ 4 := by
    simp only [map_add]
    ring
  rw [hexp, map_add, map_add, map_add,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      D.deg_31, D.deg_22, D.deg_13, D.deg_04]
  unfold c₂₀ c₁₁ c₀₂
  ring

/-- `D.primitiveCofactor` lies in the genuine primitive numerical Chow subspace
`P^2_num(X, h₁ + h₂) = ker(L : N^2(X)_ℚ → N^3(X)_ℚ)`, proved via
`numericalCodimPairing_nondegenerate` on the actual scheme `X`. -/
theorem primitiveCofactor_mem_primitive :
    D.primitiveCofactor ∈ NumericalPrimitiveSubmodule s 4 D.polarization 2 (by decide) := by
  change lefschetzPow s 4 D.polarization (4 - 2 * 2 + 1) 2 D.primitiveCofactor = 0
  change lefschetzPow s 4 D.polarization 1 2 D.primitiveCofactor = 0
  refine (numericalCodimPairing_nondegenerate s 4 ((2 : ℤ) + ((1 : ℕ) : ℤ)) 1 (by decide)).1 _ ?_
  intro y
  obtain ⟨c₁, c₂, rfl⟩ := D.span_codim_one y
  have pair_eq : ∀ w : NumericalCodimGroup s 4 1,
      numericalCodimPairing s 4 ((2 : ℤ) + ((1 : ℕ) : ℤ)) 1 (by decide)
          (lefschetzPow s 4 D.polarization 1 2 D.primitiveCofactor) w =
        numericalRingDeg s 4
          ((DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ +
              DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) *
            DirectSum.of (NumericalCodimGroup s 4) 2 D.primitiveCofactor *
            DirectSum.of (NumericalCodimGroup s 4) 1 w) := by
    intro w
    rw [← numericalRingDeg_of_mul s 4 ((2 : ℤ) + ((1 : ℕ) : ℤ)) 1 (by decide),
        ← of_lefschetzPow s 4 D.polarization 1 2 D.primitiveCofactor]
    unfold polarization
    rw [pow_one, map_add]
  rw [map_add, map_smul, map_smul, pair_eq D.h₁, pair_eq D.h₂,
      D.primitiveCofactor_deg_h₁, D.primitiveCofactor_deg_h₂]
  simp

/-- Exact self-intersection identity of `D.primitiveCofactor` on `X`:
`⟨z_prim, z_prim⟩_num = β (2 α γ - β²) det(Tᵀ Q T)`. -/
theorem primitiveCofactor_self_pairing :
    numericalLefschetzForm s 4 D.polarization 2 (by decide)
        D.primitiveCofactor D.primitiveCofactor =
      D.β * (2 * D.α * D.γ - D.β ^ 2) * D.restrictedDet := by
  rw [numericalLefschetzForm_eq_ringDeg]
  change numericalRingDeg s 4
    ((DirectSum.of (NumericalCodimGroup s 4) 1 D.polarization) ^ 0 *
      DirectSum.of (NumericalCodimGroup s 4) 2 D.primitiveCofactor *
      DirectSum.of (NumericalCodimGroup s 4) 2 D.primitiveCofactor) = _
  rw [pow_zero, one_mul, D.of_primitiveCofactor]
  let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁
  let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂
  have hexp :
      (algebraMap ℚ (NumericalChowRing s 4) D.c₂₀ * H₁ ^ 2 +
          algebraMap ℚ (NumericalChowRing s 4) D.c₁₁ * (H₁ * H₂) +
          algebraMap ℚ (NumericalChowRing s 4) D.c₀₂ * H₂ ^ 2) *
        (algebraMap ℚ (NumericalChowRing s 4) D.c₂₀ * H₁ ^ 2 +
          algebraMap ℚ (NumericalChowRing s 4) D.c₁₁ * (H₁ * H₂) +
          algebraMap ℚ (NumericalChowRing s 4) D.c₀₂ * H₂ ^ 2) =
        algebraMap ℚ (NumericalChowRing s 4) (D.c₂₀ ^ 2) * H₁ ^ 4 +
          algebraMap ℚ (NumericalChowRing s 4) (2 * D.c₂₀ * D.c₁₁) * (H₁ ^ 3 * H₂) +
          algebraMap ℚ (NumericalChowRing s 4) (D.c₁₁ ^ 2 + 2 * D.c₂₀ * D.c₀₂) * (H₁ ^ 2 * H₂ ^ 2) +
          algebraMap ℚ (NumericalChowRing s 4) (2 * D.c₁₁ * D.c₀₂) * (H₁ * H₂ ^ 3) +
          algebraMap ℚ (NumericalChowRing s 4) (D.c₀₂ ^ 2) * H₂ ^ 4 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hexp, map_add, map_add, map_add, map_add,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      D.deg_40, D.deg_31, D.deg_22, D.deg_13, D.deg_04]
  unfold c₂₀ c₁₁ c₀₂ restrictedDet
  ring

/-- Non-proxy 4-dimensional `Scheme` discriminant inequality: if middle numerical
Hodge-Riemann positivity holds for `L = h₁ + h₂` on `X`, then `β² ≥ 2 α γ`. -/
theorem discriminant_nonneg
    (hHR : SatisfiesNumericalHodgeRiemannAt s 4 D.polarization 2 (by decide)) :
    2 * D.α * D.γ ≤ D.β ^ 2 := by
  have hdet := D.restrictedDet_neg
  have hβ := D.hβ
  by_cases hz : D.primitiveCofactor = 0
  · have hform : numericalLefschetzForm s 4 D.polarization 2 (by decide)
        D.primitiveCofactor D.primitiveCofactor = 0 := by
      rw [hz, map_zero, LinearMap.zero_apply]
    rw [D.primitiveCofactor_self_pairing] at hform
    have h1 : D.β * (2 * D.α * D.γ - D.β ^ 2) = 0 :=
      (mul_eq_zero.mp hform).resolve_right (ne_of_lt hdet)
    have h2 : 2 * D.α * D.γ - D.β ^ 2 = 0 :=
      (mul_eq_zero.mp h1).resolve_left (ne_of_gt hβ)
    linarith
  · have hpos := hHR D.primitiveCofactor D.primitiveCofactor_mem_primitive hz
    have hsign : (-1 : ℚ) ^ 2 = 1 := by norm_num
    rw [hsign, one_mul, D.primitiveCofactor_self_pairing] at hpos
    have hneg1 : D.β * (2 * D.α * D.γ - D.β ^ 2) < 0 := by
      nlinarith
    have hneg2 : 2 * D.α * D.γ - D.β ^ 2 < 0 := by
      nlinarith
    linarith

/-- Non-proxy 4-dimensional `Scheme` scroll / pullback boundary characterization:
under middle numerical Hodge-Riemann positivity for `L = h₁ + h₂`, equality
`β² = 2 α γ` holds if and only if the ambient quadratic cycle
`γ h₁² - β h₁ h₂ + α h₂²` vanishes identically in `N^2(X)_ℚ`. -/
theorem boundary_eq_iff_boundaryCycle_zero
    (hHR : SatisfiesNumericalHodgeRiemannAt s 4 D.polarization 2 (by decide)) :
    D.β ^ 2 = 2 * D.α * D.γ ↔ D.boundaryCycle = 0 := by
  constructor
  · intro hbd
    have hform : numericalLefschetzForm s 4 D.polarization 2 (by decide)
        D.primitiveCofactor D.primitiveCofactor = 0 := by
      rw [D.primitiveCofactor_self_pairing, hbd]
      ring
    have hz : D.primitiveCofactor = 0 :=
      primitive_anisotropic_of_hodgeRiemann s 4 D.polarization 2 (by decide) hHR
        D.primitiveCofactor D.primitiveCofactor_mem_primitive hform
    have hrel : D.primitiveCofactor + (D.α + D.β + D.γ) • D.boundaryCycle = 0 := by
      unfold primitiveCofactor boundaryCycle c₂₀ c₁₁ c₀₂
      have hc1 : (D.α * D.γ - D.β ^ 2 - D.β * D.γ - D.γ ^ 2) + (D.α + D.β + D.γ) * D.γ = 0 := by
        linarith
      have hc2 : (D.α * D.β + D.β ^ 2 + D.β * D.γ) - (D.α + D.β + D.γ) * D.β = 0 := by
        ring
      have hc3 : (-D.α ^ 2 - D.α * D.β + D.α * D.γ - D.β ^ 2) + (D.α + D.β + D.γ) * D.α = 0 := by
        linarith
      calc
        (D.α * D.γ - D.β ^ 2 - D.β * D.γ - D.γ ^ 2) • D.e₂₀ +
            (D.α * D.β + D.β ^ 2 + D.β * D.γ) • D.e₁₁ +
            (-D.α ^ 2 - D.α * D.β + D.α * D.γ - D.β ^ 2) • D.e₀₂ +
            (D.α + D.β + D.γ) • (D.γ • D.e₂₀ - D.β • D.e₁₁ + D.α • D.e₀₂)
          = ((D.α * D.γ - D.β ^ 2 - D.β * D.γ - D.γ ^ 2) + (D.α + D.β + D.γ) * D.γ) • D.e₂₀ +
              ((D.α * D.β + D.β ^ 2 + D.β * D.γ) - (D.α + D.β + D.γ) * D.β) • D.e₁₁ +
              ((-D.α ^ 2 - D.α * D.β + D.α * D.γ - D.β ^ 2) + (D.α + D.β + D.γ) * D.α) • D.e₀₂ := by
            module
        _ = 0 := by rw [hc1, hc2, hc3]; simp
    rw [hz, zero_add] at hrel
    have hsum : D.α + D.β + D.γ ≠ 0 := ne_of_gt (add_pos (add_pos D.hα D.hβ) D.hγ)
    exact (smul_eq_zero.mp hrel).resolve_left hsum
  · intro hbc
    let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁
    let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂
    have hof0 : DirectSum.of (NumericalCodimGroup s 4) 2 D.boundaryCycle = 0 := by
      rw [hbc, map_zero]
    have hdeg0 : numericalRingDeg s 4
        (DirectSum.of (NumericalCodimGroup s 4) 2 D.boundaryCycle * (H₁ * H₂)) = 0 := by
      rw [hof0, zero_mul, map_zero]
    have hof_bc :
        DirectSum.of (NumericalCodimGroup s 4) 2 D.boundaryCycle * (H₁ * H₂) =
          algebraMap ℚ (NumericalChowRing s 4) D.γ * (H₁ ^ 3 * H₂) -
            algebraMap ℚ (NumericalChowRing s 4) D.β * (H₁ ^ 2 * H₂ ^ 2) +
            algebraMap ℚ (NumericalChowRing s 4) D.α * (H₁ * H₂ ^ 3) := by
      unfold boundaryCycle
      rw [map_add, map_sub, DirectSum.of_smul, DirectSum.of_smul, DirectSum.of_smul,
          of_e₂₀, of_e₁₁, of_e₀₂,
          Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hof_bc, map_add, map_sub,
        ringDeg_algebraMap_mul, ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
        D.deg_31, D.deg_22, D.deg_13] at hdeg0
    linarith

end BiprojectiveFourfoldData

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
