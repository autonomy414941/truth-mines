/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalStandardConjectures

/-! # Biprojective fourfold Hodge-Riemann positivity and scroll boundary vanishing on genuine schemes

Under middle numerical Hodge-Riemann positivity (`SatisfiesNumericalHodgeRiemannAt` at
codimension `2`), proves the sharpened bidegree discriminant inequality `β² ≥ 2 α γ`
(stronger than ordinary nef Khovanskii-Teissier log-concavity `β² ≥ α γ`), the
scroll / pull-back boundary characterization
`β² = 2 α γ ↔ γ h₁² - β h₁ h₂ + α h₂² = 0 ∈ N^2(X)_ℚ`, and the
linear independence of `Sym²(span{h₁, h₂})` whenever `β² ≠ 2 α γ` directly on
an actual 4-dimensional smooth proper Mathlib `Scheme` `s : X ⟶ Spec k` over an
arbitrary field `k`, using the genuine Fulton diagonal Gysin product and
nondegeneracy of `numericalCodimPairing` (without assuming `A_num^1` or
finite-dimensionality of `N^2(X)_ℚ`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

section QuarticRingIdentities
variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem quartic_expand_h₁ (c₂₀ c₁₁ c₀₂ : ℚ) (H₁ H₂ : R) :
    (H₁ + H₂) *
        (algebraMap ℚ R c₂₀ * H₁ ^ 2 +
          algebraMap ℚ R c₁₁ * (H₁ * H₂) +
          algebraMap ℚ R c₀₂ * H₂ ^ 2) * H₁ =
      algebraMap ℚ R c₂₀ * H₁ ^ 4 +
        algebraMap ℚ R (c₂₀ + c₁₁) * (H₁ ^ 3 * H₂) +
        algebraMap ℚ R (c₁₁ + c₀₂) * (H₁ ^ 2 * H₂ ^ 2) +
        algebraMap ℚ R c₀₂ * (H₁ * H₂ ^ 3) := by
  simp only [map_add]
  ring

private theorem quartic_expand_h₂ (c₂₀ c₁₁ c₀₂ : ℚ) (H₁ H₂ : R) :
    (H₁ + H₂) *
        (algebraMap ℚ R c₂₀ * H₁ ^ 2 +
          algebraMap ℚ R c₁₁ * (H₁ * H₂) +
          algebraMap ℚ R c₀₂ * H₂ ^ 2) * H₂ =
      algebraMap ℚ R c₂₀ * (H₁ ^ 3 * H₂) +
        algebraMap ℚ R (c₂₀ + c₁₁) * (H₁ ^ 2 * H₂ ^ 2) +
        algebraMap ℚ R (c₁₁ + c₀₂) * (H₁ * H₂ ^ 3) +
        algebraMap ℚ R c₀₂ * H₂ ^ 4 := by
  simp only [map_add]
  ring

private theorem quartic_expand_sq (c₂₀ c₁₁ c₀₂ : ℚ) (H₁ H₂ : R) :
    (algebraMap ℚ R c₂₀ * H₁ ^ 2 +
        algebraMap ℚ R c₁₁ * (H₁ * H₂) +
        algebraMap ℚ R c₀₂ * H₂ ^ 2) *
      (algebraMap ℚ R c₂₀ * H₁ ^ 2 +
        algebraMap ℚ R c₁₁ * (H₁ * H₂) +
        algebraMap ℚ R c₀₂ * H₂ ^ 2) =
      algebraMap ℚ R (c₂₀ ^ 2) * H₁ ^ 4 +
        algebraMap ℚ R (2 * c₂₀ * c₁₁) * (H₁ ^ 3 * H₂) +
        algebraMap ℚ R (c₁₁ ^ 2 + 2 * c₂₀ * c₀₂) * (H₁ ^ 2 * H₂ ^ 2) +
        algebraMap ℚ R (2 * c₁₁ * c₀₂) * (H₁ * H₂ ^ 3) +
        algebraMap ℚ R (c₀₂ ^ 2) * H₂ ^ 4 := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private theorem quartic_expand_bc (γ β α : ℚ) (H₁ H₂ : R) :
    (algebraMap ℚ R γ * H₁ ^ 2 -
        algebraMap ℚ R β * (H₁ * H₂) +
        algebraMap ℚ R α * H₂ ^ 2) * (H₁ * H₂) =
      algebraMap ℚ R γ * (H₁ ^ 3 * H₂) -
        algebraMap ℚ R β * (H₁ ^ 2 * H₂ ^ 2) +
        algebraMap ℚ R α * (H₁ * H₂ ^ 3) := by
  ring

private theorem quartic_expand_m₂₀ (a₁ a₂ a₃ : ℚ) (H₁ H₂ : R) :
    (algebraMap ℚ R a₁ * H₁ ^ 2 +
        algebraMap ℚ R a₂ * (H₁ * H₂) +
        algebraMap ℚ R a₃ * H₂ ^ 2) * H₁ ^ 2 =
      algebraMap ℚ R a₁ * H₁ ^ 4 +
        algebraMap ℚ R a₂ * (H₁ ^ 3 * H₂) +
        algebraMap ℚ R a₃ * (H₁ ^ 2 * H₂ ^ 2) := by
  ring

private theorem quartic_expand_m₁₁ (a₁ a₂ a₃ : ℚ) (H₁ H₂ : R) :
    (algebraMap ℚ R a₁ * H₁ ^ 2 +
        algebraMap ℚ R a₂ * (H₁ * H₂) +
        algebraMap ℚ R a₃ * H₂ ^ 2) * (H₁ * H₂) =
      algebraMap ℚ R a₁ * (H₁ ^ 3 * H₂) +
        algebraMap ℚ R a₂ * (H₁ ^ 2 * H₂ ^ 2) +
        algebraMap ℚ R a₃ * (H₁ * H₂ ^ 3) := by
  ring

private theorem quartic_expand_m₀₂ (a₁ a₂ a₃ : ℚ) (H₁ H₂ : R) :
    (algebraMap ℚ R a₁ * H₁ ^ 2 +
        algebraMap ℚ R a₂ * (H₁ * H₂) +
        algebraMap ℚ R a₃ * H₂ ^ 2) * H₂ ^ 2 =
      algebraMap ℚ R a₁ * (H₁ ^ 2 * H₂ ^ 2) +
        algebraMap ℚ R a₂ * (H₁ * H₂ ^ 3) +
        algebraMap ℚ R a₃ * H₂ ^ 4 := by
  ring

private theorem smul_comb_three {M : Type*} [AddCommGroup M] [Module ℚ M]
    (a₁ a₂ a₃ m b₁ b₂ b₃ : ℚ) (e₁ e₂ e₃ : M) :
    (a₁ • e₁ + a₂ • e₂ + a₃ • e₃) + m • (b₁ • e₁ - b₂ • e₂ + b₃ • e₃) =
      (a₁ + m * b₁) • e₁ + (a₂ - m * b₂) • e₂ + (a₃ + m * b₃) • e₃ := by
  simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]
  abel

end QuarticRingIdentities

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

local notation "c₂" => ((2 : ℕ) : ℤ)

/-- Diagonal hyperplane polarization `L = h₁ + h₂ ∈ N^1(X)_ℚ`. -/
def polarization : NumericalCodimGroup s 4 1 := D.h₁ + D.h₂

/-- Basis surface monomials `h₁², h₁ h₂, h₂² ∈ N^2(X)_ℚ`. -/
def e₂₀ : NumericalCodimGroup s 4 (c₂) := numericalCodimMul s 4 1 1 (c₂) rfl D.h₁ D.h₁
def e₁₁ : NumericalCodimGroup s 4 (c₂) := numericalCodimMul s 4 1 1 (c₂) rfl D.h₁ D.h₂
def e₀₂ : NumericalCodimGroup s 4 (c₂) := numericalCodimMul s 4 1 1 (c₂) rfl D.h₂ D.h₂

/-- Cofactor coefficients of the canonical `(h₁ + h₂)`-primitive surface class. -/
def c₂₀ : ℚ := D.α * D.γ - D.β ^ 2 - D.β * D.γ - D.γ ^ 2
def c₁₁ : ℚ := D.α * D.β + D.β ^ 2 + D.β * D.γ
def c₀₂ : ℚ := -D.α ^ 2 - D.α * D.β + D.α * D.γ - D.β ^ 2

/-- The explicit `(h₁ + h₂)`-primitive cofactor surface class in `N^2(X)_ℚ`. -/
def primitiveCofactor : NumericalCodimGroup s 4 (c₂) :=
  D.c₂₀ • D.e₂₀ + D.c₁₁ • D.e₁₁ + D.c₀₂ • D.e₀₂

/-- The scroll / null-correlation boundary quadratic surface class
`z₀ = γ h₁² - β h₁ h₂ + α h₂² ∈ N^2(X)_ℚ`. -/
def boundaryCycle : NumericalCodimGroup s 4 (c₂) :=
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
    DirectSum.of (NumericalCodimGroup s 4) (c₂) D.e₂₀ =
      (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁) ^ 2 := by
  rw [sq, DirectSum.of_mul_of]
  exact (of_numericalCodimMul_eq s 4 1 1 (c₂) rfl D.h₁ D.h₁).symm

private theorem of_e₁₁ :
    DirectSum.of (NumericalCodimGroup s 4) (c₂) D.e₁₁ =
      DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ *
        DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂ := by
  rw [DirectSum.of_mul_of]
  exact (of_numericalCodimMul_eq s 4 1 1 (c₂) rfl D.h₁ D.h₂).symm

private theorem of_e₀₂ :
    DirectSum.of (NumericalCodimGroup s 4) (c₂) D.e₀₂ =
      (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) ^ 2 := by
  rw [sq, DirectSum.of_mul_of]
  exact (of_numericalCodimMul_eq s 4 1 1 (c₂) rfl D.h₂ D.h₂).symm

private theorem of_linear_comb (a₁ a₂ a₃ : ℚ) :
    DirectSum.of (NumericalCodimGroup s 4) (c₂) (a₁ • D.e₂₀ + a₂ • D.e₁₁ + a₃ • D.e₀₂) =
      algebraMap ℚ (NumericalChowRing s 4) a₁ *
          (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁) ^ 2 +
        algebraMap ℚ (NumericalChowRing s 4) a₂ *
          (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ *
            DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) +
        algebraMap ℚ (NumericalChowRing s 4) a₃ *
          (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) ^ 2 := by
  rw [map_add, map_add, DirectSum.of_smul, DirectSum.of_smul, DirectSum.of_smul,
      of_e₂₀, of_e₁₁, of_e₀₂,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]

private theorem of_primitiveCofactor :
    DirectSum.of (NumericalCodimGroup s 4) (c₂) D.primitiveCofactor =
      algebraMap ℚ (NumericalChowRing s 4) D.c₂₀ *
          (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁) ^ 2 +
        algebraMap ℚ (NumericalChowRing s 4) D.c₁₁ *
          (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ *
            DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) +
        algebraMap ℚ (NumericalChowRing s 4) D.c₀₂ *
          (DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) ^ 2 :=
  D.of_linear_comb D.c₂₀ D.c₁₁ D.c₀₂

private theorem ringDeg_algebraMap_mul (c : ℚ) (u : NumericalChowRing s 4) :
    numericalRingDeg s 4 (algebraMap ℚ (NumericalChowRing s 4) c * u) =
      c * numericalRingDeg s 4 u := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem primitiveCofactor_deg_h₁ :
    numericalRingDeg s 4
        ((DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ +
            DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) *
          DirectSum.of (NumericalCodimGroup s 4) (c₂) D.primitiveCofactor *
          DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁) = 0 := by
  rw [D.of_primitiveCofactor, quartic_expand_h₁, map_add, map_add, map_add,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      D.deg_40, D.deg_31, D.deg_22, D.deg_13]
  unfold c₂₀ c₁₁ c₀₂
  ring

private theorem primitiveCofactor_deg_h₂ :
    numericalRingDeg s 4
        ((DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ +
            DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) *
          DirectSum.of (NumericalCodimGroup s 4) (c₂) D.primitiveCofactor *
          DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) = 0 := by
  rw [D.of_primitiveCofactor, quartic_expand_h₂, map_add, map_add, map_add,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      D.deg_31, D.deg_22, D.deg_13, D.deg_04]
  unfold c₂₀ c₁₁ c₀₂
  ring

theorem hr24 : 2 * 2 ≤ 4 := by omega

/-- `D.primitiveCofactor` lies in the genuine primitive numerical Chow subspace
`P^2_num(X, h₁ + h₂) = ker(L : N^2(X)_ℚ → N^3(X)_ℚ)`, proved via
`numericalCodimPairing_nondegenerate` on the actual scheme `X`. -/
theorem primitiveCofactor_mem_primitive :
    D.primitiveCofactor ∈ NumericalPrimitiveSubmodule s 4 D.polarization 2 hr24 := by
  unfold NumericalPrimitiveSubmodule
  rw [LinearMap.mem_ker]
  have hm : 4 - 2 * 2 + 1 = 1 := rfl
  rw [hm]
  refine (numericalCodimPairing_nondegenerate s 4 ((c₂) + ((1 : ℕ) : ℤ)) 1 rfl).1 _ ?_
  intro y
  obtain ⟨c₁, c₂', rfl⟩ := D.span_codim_one y
  have pair_eq : ∀ w : NumericalCodimGroup s 4 1,
      numericalCodimPairing s 4 ((c₂) + ((1 : ℕ) : ℤ)) 1 rfl
          (lefschetzPow s 4 D.polarization 1 (c₂) D.primitiveCofactor) w =
        numericalRingDeg s 4
          ((DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁ +
              DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂) *
            DirectSum.of (NumericalCodimGroup s 4) (c₂) D.primitiveCofactor *
            DirectSum.of (NumericalCodimGroup s 4) 1 w) := by
    intro w
    rw [← numericalRingDeg_of_mul s 4 ((c₂) + ((1 : ℕ) : ℤ)) 1 rfl,
        ← of_lefschetzPow s 4 D.polarization 1 (c₂) D.primitiveCofactor]
    unfold polarization
    rw [pow_one, map_add]
  rw [map_add, map_smul, map_smul, pair_eq D.h₁, pair_eq D.h₂,
      D.primitiveCofactor_deg_h₁, D.primitiveCofactor_deg_h₂]
  simp

/-- Exact self-intersection identity of `D.primitiveCofactor` on `X`:
`⟨z_prim, z_prim⟩_num = β (2 α γ - β²) det(Tᵀ Q T)`. -/
theorem primitiveCofactor_self_pairing :
    numericalLefschetzForm s 4 D.polarization 2 hr24
        D.primitiveCofactor D.primitiveCofactor =
      D.β * (2 * D.α * D.γ - D.β ^ 2) * D.restrictedDet := by
  rw [numericalLefschetzForm_eq_ringDeg]
  have hm0 : 4 - 2 * 2 = 0 := rfl
  rw [hm0, pow_zero, one_mul, D.of_primitiveCofactor, quartic_expand_sq,
      map_add, map_add, map_add, map_add,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
      D.deg_40, D.deg_31, D.deg_22, D.deg_13, D.deg_04]
  unfold c₂₀ c₁₁ c₀₂ restrictedDet
  ring

/-- Non-proxy 4-dimensional `Scheme` discriminant inequality: if middle numerical
Hodge-Riemann positivity holds for `L = h₁ + h₂` on `X`, then `β² ≥ 2 α γ`. -/
theorem discriminant_nonneg
    (hHR : SatisfiesNumericalHodgeRiemannAt s 4 D.polarization 2 hr24) :
    2 * D.α * D.γ ≤ D.β ^ 2 := by
  have hdet := D.restrictedDet_neg
  have hβ := D.hβ
  by_cases hz : D.primitiveCofactor = 0
  · have hform : numericalLefschetzForm s 4 D.polarization 2 hr24
        D.primitiveCofactor D.primitiveCofactor = 0 :=
      (congrArg (fun v ↦ numericalLefschetzForm s 4 D.polarization 2 hr24 v D.primitiveCofactor) hz).trans
        (by rw [map_zero, LinearMap.zero_apply])
    rw [D.primitiveCofactor_self_pairing] at hform
    have h1 : D.β * (2 * D.α * D.γ - D.β ^ 2) = 0 :=
      (mul_eq_zero.mp hform).resolve_right (ne_of_lt hdet)
    have h2 : 2 * D.α * D.γ - D.β ^ 2 = 0 :=
      (mul_eq_zero.mp h1).resolve_left (ne_of_gt hβ)
    linarith
  · have hpos := hHR D.primitiveCofactor D.primitiveCofactor_mem_primitive hz
    have hsign : (-1 : ℚ) ^ 2 = 1 := by norm_num
    rw [hsign, one_mul, D.primitiveCofactor_self_pairing] at hpos
    by_contra hlt
    have hlt' : D.β ^ 2 < 2 * D.α * D.γ := lt_of_not_ge hlt
    have hdiff : 0 < 2 * D.α * D.γ - D.β ^ 2 := sub_pos.mpr hlt'
    have hprod1 : 0 < D.β * (2 * D.α * D.γ - D.β ^ 2) := mul_pos hβ hdiff
    have hprod2 : D.β * (2 * D.α * D.γ - D.β ^ 2) * D.restrictedDet < 0 :=
      mul_neg_of_pos_of_neg hprod1 hdet
    exact lt_asymm hpos hprod2

/-- Non-proxy 4-dimensional `Scheme` scroll / pullback boundary characterization:
under middle numerical Hodge-Riemann positivity for `L = h₁ + h₂`, equality
`β² = 2 α γ` holds if and only if the ambient quadratic cycle
`γ h₁² - β h₁ h₂ + α h₂²` vanishes identically in `N^2(X)_ℚ`. -/
theorem boundary_eq_iff_boundaryCycle_zero
    (hHR : SatisfiesNumericalHodgeRiemannAt s 4 D.polarization 2 hr24) :
    D.β ^ 2 = 2 * D.α * D.γ ↔ D.boundaryCycle = 0 := by
  constructor
  · intro hbd
    have hform : numericalLefschetzForm s 4 D.polarization 2 hr24
        D.primitiveCofactor D.primitiveCofactor = 0 := by
      rw [D.primitiveCofactor_self_pairing, hbd]
      ring
    have hz : D.primitiveCofactor = 0 :=
      primitive_anisotropic_of_hodgeRiemann s 4 D.polarization 2 hr24 hHR
        D.primitiveCofactor D.primitiveCofactor_mem_primitive hform
    have hrel : D.primitiveCofactor + (D.α + D.β + D.γ) • D.boundaryCycle = 0 := by
      unfold primitiveCofactor boundaryCycle c₂₀ c₁₁ c₀₂
      rw [smul_comb_three]
      have hc1 : (D.α * D.γ - D.β ^ 2 - D.β * D.γ - D.γ ^ 2) + (D.α + D.β + D.γ) * D.γ = 0 := by
        linarith
      have hc2 : (D.α * D.β + D.β ^ 2 + D.β * D.γ) - (D.α + D.β + D.γ) * D.β = 0 := by
        ring
      have hc3 : (-D.α ^ 2 - D.α * D.β + D.α * D.γ - D.β ^ 2) + (D.α + D.β + D.γ) * D.α = 0 := by
        linarith
      rw [hc1, hc2, hc3, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    rw [hz, zero_add] at hrel
    have hsum : D.α + D.β + D.γ ≠ 0 := ne_of_gt (add_pos (add_pos D.hα D.hβ) D.hγ)
    exact (smul_eq_zero.mp hrel).resolve_left hsum
  · intro hbc
    let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁
    let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂
    have hof0 : DirectSum.of (NumericalCodimGroup s 4) (c₂) D.boundaryCycle = 0 := by
      rw [hbc, map_zero]
    have hdeg0 : numericalRingDeg s 4
        (DirectSum.of (NumericalCodimGroup s 4) (c₂) D.boundaryCycle * (H₁ * H₂)) = 0 := by
      rw [hof0, zero_mul, map_zero]
    have hof_bc :
        DirectSum.of (NumericalCodimGroup s 4) (c₂) D.boundaryCycle * (H₁ * H₂) =
          algebraMap ℚ (NumericalChowRing s 4) D.γ * (H₁ ^ 3 * H₂) -
            algebraMap ℚ (NumericalChowRing s 4) D.β * (H₁ ^ 2 * H₂ ^ 2) +
            algebraMap ℚ (NumericalChowRing s 4) D.α * (H₁ * H₂ ^ 3) := by
      unfold boundaryCycle
      rw [map_add, map_sub, DirectSum.of_smul, DirectSum.of_smul, DirectSum.of_smul,
          of_e₂₀, of_e₁₁, of_e₀₂,
          Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      exact quartic_expand_bc D.γ D.β D.α H₁ H₂
    rw [hof_bc, map_add, map_sub,
        ringDeg_algebraMap_mul, ringDeg_algebraMap_mul, ringDeg_algebraMap_mul,
        D.deg_31, D.deg_22, D.deg_13] at hdeg0
    linarith

/-- Biprojective `Sym² NS` injection theorem on a genuine 4-dimensional
smooth proper `Scheme`: whenever `β² ≠ 2 α γ` (in particular throughout the
strict-inequality cone `2 α γ < β²`), the three divisor-product surface
monomials `h₁², h₁ h₂, h₂²` are `ℚ`-linearly independent in `N^2(X)_ℚ`. -/
theorem sym2_divisors_independent_of_discriminant_ne
    (hdisc : D.β ^ 2 ≠ 2 * D.α * D.γ) (a₁ a₂ a₃ : ℚ)
    (hzero : a₁ • D.e₂₀ + a₂ • D.e₁₁ + a₃ • D.e₀₂ = 0) :
    a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
  let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁
  let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂
  let Z := DirectSum.of (NumericalCodimGroup s 4) (c₂) (a₁ • D.e₂₀ + a₂ • D.e₁₁ + a₃ • D.e₀₂)
  have hZ0 : Z = 0 := by
    dsimp only [Z]
    rw [hzero, map_zero]
  have hZ_exp :
      Z = algebraMap ℚ (NumericalChowRing s 4) a₁ * H₁ ^ 2 +
          algebraMap ℚ (NumericalChowRing s 4) a₂ * (H₁ * H₂) +
          algebraMap ℚ (NumericalChowRing s 4) a₃ * H₂ ^ 2 :=
    D.of_linear_comb a₁ a₂ a₃
  have eq1 : a₂ * D.α + a₃ * D.β = 0 := by
    have hd : numericalRingDeg s 4 (Z * H₁ ^ 2) = 0 := by
      rw [hZ0, zero_mul, map_zero]
    rw [hZ_exp, quartic_expand_m₂₀, map_add, map_add, ringDeg_algebraMap_mul,
        ringDeg_algebraMap_mul, ringDeg_algebraMap_mul, D.deg_40, D.deg_31, D.deg_22] at hd
    linarith
  have eq2 : a₁ * D.α + a₂ * D.β + a₃ * D.γ = 0 := by
    have hd : numericalRingDeg s 4 (Z * (H₁ * H₂)) = 0 := by
      rw [hZ0, zero_mul, map_zero]
    rw [hZ_exp, quartic_expand_m₁₁, map_add, map_add, ringDeg_algebraMap_mul,
        ringDeg_algebraMap_mul, ringDeg_algebraMap_mul, D.deg_31, D.deg_22, D.deg_13] at hd
    linarith
  have eq3 : a₁ * D.β + a₂ * D.γ = 0 := by
    have hd : numericalRingDeg s 4 (Z * H₂ ^ 2) = 0 := by
      rw [hZ0, zero_mul, map_zero]
    rw [hZ_exp, quartic_expand_m₀₂, map_add, map_add, ringDeg_algebraMap_mul,
        ringDeg_algebraMap_mul, ringDeg_algebraMap_mul, D.deg_22, D.deg_13, D.deg_04] at hd
    linarith
  have hprod : (D.β ^ 2 - 2 * D.α * D.γ) * a₂ = 0 := by
    calc
      (D.β ^ 2 - 2 * D.α * D.γ) * a₂
        = D.β * (a₁ * D.α + a₂ * D.β + a₃ * D.γ) -
            D.α * (a₁ * D.β + a₂ * D.γ) -
            D.γ * (a₂ * D.α + a₃ * D.β) := by ring
      _ = 0 := by rw [eq1, eq2, eq3]; ring
  have hsub : D.β ^ 2 - 2 * D.α * D.γ ≠ 0 := sub_ne_zero.mpr hdisc
  have ha₂ : a₂ = 0 := (mul_eq_zero.mp hprod).resolve_left hsub
  have hβne : D.β ≠ 0 := ne_of_gt D.hβ
  have ha₁ : a₁ = 0 := by
    rw [ha₂, zero_mul, add_zero] at eq3
    exact (mul_eq_zero.mp eq3).resolve_right hβne
  have ha₃ : a₃ = 0 := by
    rw [ha₂, zero_mul, zero_add] at eq1
    exact (mul_eq_zero.mp eq1).resolve_right hβne
  exact ⟨ha₁, ha₂, ha₃⟩

end BiprojectiveFourfoldData

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
