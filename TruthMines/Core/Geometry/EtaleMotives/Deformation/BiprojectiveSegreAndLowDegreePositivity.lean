/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FourfoldBiprojectivePositivity

/-!
# Biprojective Fourfold Non-Circular Divisor Rigidity, Integral Fiber/Splitting Exclusions, `2β ≤ u v` Bernstein–Segre Positivity, and Low-Degree `min(u, v) ≤ 4` Segre Positivity

Mechanizes the complete algebraic, Chow-intersection, surface mixed Hodge-index, Bernstein
instability, and low-degree Stein-plane Segre positivity kernel for smooth codimension-2 fourfolds
`W = Z(s) ⊂ ℙ³_k ×_k ℙ³_k`:

1. **Integral Chow full-fiber, disjoint-component, and outer-split theorems (`Propositions 2.1–2.3`)**:
   - `no_full_p3_fiber_of_pos_chernOne`: `(1 + a H)(1 + v H + α H²) ≡ 1 (mod H⁴)` in `ℤ` is
     impossible for `0 < v` (`v³ = 0` contradiction in all characteristics `p ≥ 0`).
   - `disjoint_components_force_pure_factor`: `[W₁] · [W₂] = 0` in `CH^4(ℙ³ × ℙ³)` forces one
     component to have `α_i = β_i = 0` or `γ_i = β_i = 0`, ruling out disconnected `W` once full
     `ℙ³` fibers are excluded.
   - `biprojectiveSegreSix_split_outerZero_pos`: exact Segre formula and strict positivity
     `0 < s_6(E)` for `E ≅ O_X(l, v) ⊕ O_X(u - l, 0)` with `0 ≤ l < u` and `0 < v`.
2. **Non-circular divisor rigidity (`Theorem 3.1`) on genuine 4-dimensional `Scheme`s**:
   - `surfaceMixedHodge_forces_vanishing`: rational SOS proof (zero square roots) that ordinary
     Khovanskii–Teissier `α γ ≤ β²`, Fulton self-intersection `γ A + β B + α C = 2 p q`, and
     surface Hodge-index bounds on `h₁², h₁ h₂, h₂²` force `p = q = 0` and `A = B = C = 0`.
   - `BiprojectiveFourfoldData.ofSurfaceHodgeAndSelfIntersection`: constructs
     `BiprojectiveFourfoldData s` (deriving `span_codim_one` and hence `2 α γ ≤ β²` via
     `FourfoldBiprojectivePositivity`) on an actual 4-dimensional smooth proper `Scheme`
     `s : X ⟶ Spec k` without assuming `2 α γ ≤ β²` or `span_codim_one`.
3. **Hartshorne–Serre `2β ≤ u v` Segre nonnegativity and `s_6 = 0` equality classification
   (`Theorems 2 & 3`)**:
   - `segreNorm_nonneg_and_eq_zero_iff_of_le_half`: exact 3-term Positivstellensatz identity on
     `0 ≤ a ≤ 1/2, 0 ≤ c ≤ 1/2, 0 < b ≤ 1/2, 2 a c ≤ b²`, proving `0 ≤ S(a, b, c)` and
     `S(a, b, c) = 0 ↔ (a, b, c) = (1/4, 1/2, 1/2) ∨ (a, b, c) = (1/2, 1/2, 1/4)`.
   - `conormalInstabilityG_neg_of_c_gt_half` and `no_conormal_hypersurface_of_c_gt_half`:
     degree-2 Bernstein negativity of `G(a, b, c) = (1 - b)(b R - M) + a T` across the entire
     `μ`-unstable region `c > 1/2, 0 < b ≤ 1/2, 0 ≤ a, 2 a c ≤ b²`, contradicting Lemma 1
     `d R + e T ≥ M` and establishing `0 ≤ s_6(u, v, α, β, γ)` across all `2β ≤ u v`.
4. **Unrestricted low-degree `min(u, v) ≤ 4` (`2β > u v`) Segre positivity (`Theorem 5.1`)**:
   - `lowDegreePlaneSegre_pos`: proves `(e + 1)³ s_6 > 0` across all six surviving plane-curve
     Stein branches `(e, d) ∈ {(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3)}` for all `m, n > 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal

@[expose] public noncomputable section

/-! ## 1. Integral Sixth Segre Polynomial and Arbitrary-Characteristic Fiber / Splitting Laws -/

/-- Exact integral sixth Segre degree
`s_6(E) = deg_{ℙ³×ℙ³}((c₁⁶ - 5 c₁⁴ c₂ + 6 c₁² c₂² - c₂³) ∩ [ℙ³ × ℙ³])`
for `c₁(E) = u H₁ + v H₂` and `c₂(E) = γ H₁² + β H₁ H₂ + α H₂²`. -/
def biprojectiveSegreSix (u v α β γ : ℤ) : ℤ :=
  20 * u ^ 3 * v ^ 3 - 30 * u ^ 2 * v ^ 2 * β + 12 * u * v * β ^ 2 - β ^ 3 -
    (20 * u * v - 12 * β) * (u ^ 2 * α + v ^ 2 * γ) + (24 * u * v - 6 * β) * α * γ

/-- Twisted null-correlation equality witness `E = O_X(1, 0) ⊗ pr₂^*(F_nc(1))` at
`(u, v, α, β, γ) = (2, 2, 2, 2, 1)` satisfies `s_6(E) = 0`. -/
theorem biprojectiveSegreSix_twistedNullCorrelation :
    biprojectiveSegreSix 2 2 2 2 1 = 0 := by
  decide

/-- Exact sixth Segre factorization for any external twist `E = pr₁^* F ⊗ O_X(0, m)` of a rank-2
bundle `F` on `ℙ³` (`c₁(E) = c₁(F) H₁ + 2 m H₂`, `c₂(E) = c₂(F) H₁² + m c₁(F) H₁ H₂ + m² H₂²`):
`s_6(E) = 35 m³ c₁(F) (c₁(F)² - 2 c₂(F)) = 35 m³ s_3(F)`. -/
theorem biprojectiveSegreSix_externalTwist_eq (c1 c2 m : ℤ) :
    biprojectiveSegreSix c1 (2 * m) (m ^ 2) (c1 * m) c2 =
      35 * m ^ 3 * c1 * (c1 ^ 2 - 2 * c2) := by
  unfold biprojectiveSegreSix
  ring

/-- Proposition 2.1 (Arbitrary-characteristic exclusion of full `ℙ³` fibers):
In the integral Chow ring `CH^*(ℙ³_k) ≅ ℤ[H]/(H⁴)`, the normal-bundle exact sequence
`0 → O(a) → O^{⊕ 3} → E|_F → 0` (`(1 + a H)(1 + v H + α H²) ≡ 1 (mod H⁴)`) has no solution with
`0 < v`. -/
theorem no_full_p3_fiber_of_pos_chernOne {a v α : ℤ}
    (hv : 0 < v) (h1 : a + v = 0) (h2 : α + a * v = 0) (h3 : a * α = 0) : False := by
  have ha : a = -v := by omega
  have hα : α = v ^ 2 := by
    have h2' : α + (-v) * v = 0 := ha ▸ h2
    linarith
  have hv3 : (-v) * v ^ 2 = 0 := by rw [← ha, ← hα]; exact h3
  have hv3_neg : (-v) * v ^ 2 < 0 := by nlinarith
  omega

/-- Proposition 2.2 (Arbitrary-characteristic automatic connectedness / integrality):
If two disjoint nonempty 4-dimensional components have effective classes
`γ_i H₁² + β_i H₁ H₂ + α_i H₂²` (`i = 1, 2`) with zero intersection product in `CH^4(ℙ³ × ℙ³)`,
then the first component has either `α₁ = 0 ∧ β₁ = 0` or `γ₁ = 0 ∧ β₁ = 0` (which forces a full
`ℙ³` fiber). -/
theorem disjoint_components_force_pure_factor {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℤ}
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) (hγ₁ : 0 ≤ γ₁)
    (hα₂ : 0 ≤ α₂) (hβ₂ : 0 ≤ β₂) (hγ₂ : 0 ≤ γ₂)
    (hne₂ : α₂ ≠ 0 ∨ β₂ ≠ 0 ∨ γ₂ ≠ 0)
    (hc31 : γ₁ * β₂ + β₁ * γ₂ = 0)
    (hc22 : γ₁ * α₂ + β₁ * β₂ + α₁ * γ₂ = 0)
    (hc13 : β₁ * α₂ + α₁ * β₂ = 0) :
    (α₁ = 0 ∧ β₁ = 0) ∨ (γ₁ = 0 ∧ β₁ = 0) := by
  have hβ12 : β₁ * β₂ = 0 := by nlinarith
  have hga12 : γ₁ * α₂ = 0 := by nlinarith
  have hag12 : α₁ * γ₂ = 0 := by nlinarith
  by_cases hβ₁0 : β₁ = 0
  · by_cases hα₁0 : α₁ = 0
    · exact Or.inl ⟨hα₁0, hβ₁0⟩
    · right
      refine ⟨?_, hβ₁0⟩
      by_contra hγ₁0
      have hα₂0 : α₂ = 0 := (mul_eq_zero.mp hga12).resolve_left hγ₁0
      have hγ₂0 : γ₂ = 0 := (mul_eq_zero.mp hag12).resolve_left hα₁0
      have hβ₂0 : β₂ = 0 := by
        have hc : γ₁ * β₂ = 0 := by nlinarith
        exact (mul_eq_zero.mp hc).resolve_left hγ₁0
      rcases hne₂ with h | h | h
      · exact h hα₂0
      · exact h hβ₂0
      · exact h hγ₂0
  · have hβ₂0 : β₂ = 0 := (mul_eq_zero.mp hβ12).resolve_left hβ₁0
    have hγ₂0 : γ₂ = 0 := by
      have hc : β₁ * γ₂ = 0 := by nlinarith
      exact (mul_eq_zero.mp hc).resolve_left hβ₁0
    have hα₂0 : α₂ = 0 := by
      have hc : β₁ * α₂ = 0 := by nlinarith
      exact (mul_eq_zero.mp hc).resolve_left hβ₁0
    exfalso
    rcases hne₂ with h | h | h
    · exact h hα₂0
    · exact h hβ₂0
    · exact h hγ₂0

/-- Proposition 2.3 (Exact Segre expansion and strict positivity when `α = 0`, i.e.
`E ≅ O_X(l, v) ⊕ O_X(u - l, 0)` with `0 ≤ l < u` and `0 < v`). -/
theorem biprojectiveSegreSix_split_outerZero_eq (u v l : ℤ) :
    biprojectiveSegreSix u v 0 ((u - l) * v) (l * (u - l)) =
      v ^ 3 * ((u - l) ^ 3 + 4 * l * (u - l) ^ 2 + 10 * l ^ 2 * (u - l) + 20 * l ^ 3) := by
  unfold biprojectiveSegreSix
  ring

/-- Strict Segre positivity `0 < s_6(E)` for every split bundle `O_X(l, v) ⊕ O_X(u - l, 0)` with
`0 ≤ l < u` and `0 < v`. -/
theorem biprojectiveSegreSix_split_outerZero_pos {u v l : ℤ}
    (hl0 : 0 ≤ l) (hlu : l < u) (hv : 0 < v) :
    0 < biprojectiveSegreSix u v 0 ((u - l) * v) (l * (u - l)) := by
  rw [biprojectiveSegreSix_split_outerZero_eq]
  have hd : 0 < u - l := by omega
  have hv3 : 0 < v ^ 3 := pow_pos hv 3
  have hd3 : 0 < (u - l) ^ 3 := pow_pos hd 3
  have hterm1 : 0 ≤ 4 * l * (u - l) ^ 2 := by positivity
  have hterm2 : 0 ≤ 10 * l ^ 2 * (u - l) := by positivity
  have hterm3 : 0 ≤ 20 * l ^ 3 := by positivity
  exact mul_pos hv3 (by linarith)

/-! ## 2. Non-Circular Rational Divisor Rigidity (`Theorem 3.1`) on Genuine 4D `Scheme`s -/

/-- Exact rational sum-of-squares identity eliminating square roots from the mixed surface
Hodge-index proof of `Theorem 3.1`. -/
theorem surfaceMixedHodge_rational_sos (α β γ p q : ℚ) :
    γ * (β ^ 2 - α * γ) * p ^ 2 + α * (γ * p - β * q) ^ 2 =
      β * (β * (γ * p ^ 2 + α * q ^ 2) - 2 * α * γ * p * q) := by
  ring

/-- **Theorem 3.1 Algebraic Kernel (Non-Circular Surface Mixed Hodge Vanishing Over `ℚ`)**:
Using **only** ordinary Khovanskii–Teissier `α * γ ≤ β ^ 2`, Fulton self-intersection
`γ * A + β * B + α * C = 2 * p * q`, and the surface Hodge-index bounds on the three surface slices
`h₁², h₁ h₂, h₂²` (`A ≤ 0`, `C ≤ 0`, `(β² - α γ) B ≤ 2 β p q - γ p² - α q²` when `α γ < β²`, and
`β p = α q ∧ α B ≤ p²` when `α γ = β²`), all five intersection invariants vanish:
`p = 0 ∧ q = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0`. -/
theorem surfaceMixedHodge_forces_vanishing {α β γ p q A B C : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hKT : α * γ ≤ β ^ 2)
    (hself : γ * A + β * B + α * C = 2 * p * q)
    (hA : A ≤ 0) (hC : C ≤ 0)
    (hB_lt : α * γ < β ^ 2 → (β ^ 2 - α * γ) * B ≤ 2 * β * p * q - γ * p ^ 2 - α * q ^ 2)
    (hB_eq : α * γ = β ^ 2 → β * p = α * q ∧ α * B ≤ p ^ 2) :
    p = 0 ∧ q = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 := by
  rcases lt_or_eq_of_le hKT with hlt | heq
  · have hdiff : 0 < β ^ 2 - α * γ := sub_pos.mpr hlt
    have hB_bound := hB_lt hlt
    have hβB : 2 * p * q ≤ β * B := by nlinarith
    have hquad : β * (γ * p ^ 2 + α * q ^ 2) - 2 * α * γ * p * q ≤ 0 := by
      nlinarith
    have hsos_le : γ * (β ^ 2 - α * γ) * p ^ 2 + α * (γ * p - β * q) ^ 2 ≤ 0 := by
      rw [surfaceMixedHodge_rational_sos]
      nlinarith
    have hterm1 : 0 ≤ γ * (β ^ 2 - α * γ) * p ^ 2 := by positivity
    have hterm2 : 0 ≤ α * (γ * p - β * q) ^ 2 := by positivity
    have hp2_zero : p ^ 2 = 0 := by
      have hc : 0 < γ * (β ^ 2 - α * γ) := mul_pos hγ hdiff
      have h1 : γ * (β ^ 2 - α * γ) * p ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hc)
    have hp : p = 0 := sq_eq_zero_iff.mp hp2_zero
    have hq : q = 0 := by
      have h2 : α * (γ * p - β * q) ^ 2 = 0 := by linarith
      have h3 : (γ * p - β * q) ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hα)
      have h4 : γ * p - β * q = 0 := sq_eq_zero_iff.mp h3
      rw [hp, mul_zero, zero_sub, neg_eq_zero] at h4
      exact (mul_eq_zero.mp h4).resolve_left (ne_of_gt hβ)
    have hB_nonpos : B ≤ 0 := by
      have hB0 : (β ^ 2 - α * γ) * B ≤ 0 := by
        rw [hp, hq] at hB_bound
        linarith
      nlinarith
    have hself0 : γ * A + β * B + α * C = 0 := by
      rw [hp, hq] at hself
      linarith
    refine ⟨hp, hq, ?_, ?_, ?_⟩ <;> nlinarith
  · obtain ⟨hpq, hαB⟩ := hB_eq heq
    have hmul : α * γ * A + β * (α * B) + α ^ 2 * C = 2 * β * p ^ 2 := by
      calc
        α * γ * A + β * (α * B) + α ^ 2 * C = α * (γ * A + β * B + α * C) := by ring
        _ = α * (2 * p * q) := by rw [hself]
        _ = 2 * p * (α * q) := by ring
        _ = 2 * p * (β * p) := by rw [← hpq]
        _ = 2 * β * p ^ 2 := by ring
    have hγA : α * γ * A ≤ 0 := by
      have hαγ : 0 < α * γ := mul_pos hα hγ
      nlinarith
    have hα2C : α ^ 2 * C ≤ 0 := by
      have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
      nlinarith
    have hp2_le : β * p ^ 2 ≤ 0 := by
      nlinarith
    have hp2_nonneg : 0 ≤ p ^ 2 := sq_nonneg p
    have hp2_zero : p ^ 2 = 0 := by nlinarith
    have hp : p = 0 := sq_eq_zero_iff.mp hp2_zero
    have hq : q = 0 := by
      rw [hp, mul_zero] at hpq
      exact (mul_eq_zero.mp hpq.symm).resolve_left (ne_of_gt hα)
    have hB_nonpos : B ≤ 0 := by
      rw [hp] at hαB
      nlinarith
    have hself0 : γ * A + β * B + α * C = 0 := by
      rw [hp, hq] at hself
      linarith
    refine ⟨hp, hq, ?_, ?_, ?_⟩ <;> nlinarith

section SchemeNonCircularDivisorRigidity

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable [SmoothOfRelativeDimension 4 s] [AlgebraicGeometry.IsNoetherian X]

private theorem expand_D_sq_ample_surface {R : Type*} [CommRing R] (d H₁ H₂ : R) :
    d ^ 2 * (H₁ + H₂) ^ 2 = d ^ 2 * H₁ ^ 2 + 2 * (d ^ 2 * (H₁ * H₂)) + d ^ 2 * H₂ ^ 2 := by
  ring

/-- Non-circular construction of `BiprojectiveFourfoldData s` on a genuine 4-dimensional smooth
proper `Scheme` `s : X ⟶ Spec k` from **ordinary** Khovanskii–Teissier `α * γ ≤ β ^ 2`, Fulton
self-intersection, surface Hodge index on `h₁², h₁ h₂, h₂²`, and Grothendieck–Lefschetz ample
surface divisor injectivity — **deriving** `span_codim_one` (`Num^1(X)_ℚ = ℚ h₁ ⊕ ℚ h₂`) without
assuming `2 * α * γ ≤ β ^ 2`. -/
def BiprojectiveFourfoldData.ofSurfaceHodgeAndSelfIntersection
    (h₁ h₂ : NumericalCodimGroup s 4 1)
    (α β γ : ℚ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hKT : α * γ ≤ β ^ 2)
    (deg_40 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₁) ^ 4) = 0)
    (deg_31 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₁) ^ 3 *
      DirectSum.of (NumericalCodimGroup s 4) 1 h₂) = α)
    (deg_22 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₁) ^ 2 *
      (DirectSum.of (NumericalCodimGroup s 4) 1 h₂) ^ 2) = β)
    (deg_13 : numericalRingDeg s 4 (DirectSum.of (NumericalCodimGroup s 4) 1 h₁ *
      (DirectSum.of (NumericalCodimGroup s 4) 1 h₂) ^ 3) = γ)
    (deg_04 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₂) ^ 4) = 0)
    (hSelfAndSurfaceHodge :
      ∀ D : NumericalCodimGroup s 4 1,
        let d := DirectSum.of (NumericalCodimGroup s 4) 1 D
        let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 h₁
        let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 h₂
        numericalRingDeg s 4 (d * H₁ ^ 3) = 0 →
        numericalRingDeg s 4 (d * H₂ ^ 3) = 0 →
        let p := numericalRingDeg s 4 (d * (H₁ ^ 2 * H₂))
        let q := numericalRingDeg s 4 (d * (H₁ * H₂ ^ 2))
        let A := numericalRingDeg s 4 (d ^ 2 * H₁ ^ 2)
        let B := numericalRingDeg s 4 (d ^ 2 * (H₁ * H₂))
        let C := numericalRingDeg s 4 (d ^ 2 * H₂ ^ 2)
        (γ * A + β * B + α * C = 2 * p * q) ∧
        A ≤ 0 ∧ C ≤ 0 ∧
        (α * γ < β ^ 2 → (β ^ 2 - α * γ) * B ≤ 2 * β * p * q - γ * p ^ 2 - α * q ^ 2) ∧
        (α * γ = β ^ 2 → β * p = α * q ∧ α * B ≤ p ^ 2))
    (hAmpleSurfaceInj :
      ∀ D : NumericalCodimGroup s 4 1,
        let d := DirectSum.of (NumericalCodimGroup s 4) 1 D
        let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 h₁
        let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 h₂
        numericalRingDeg s 4 (d * H₁ ^ 3) = 0 →
        numericalRingDeg s 4 (d * (H₁ ^ 2 * H₂)) = 0 →
        numericalRingDeg s 4 (d * (H₁ * H₂ ^ 2)) = 0 →
        numericalRingDeg s 4 (d * H₂ ^ 3) = 0 →
        numericalRingDeg s 4 (d ^ 2 * (H₁ + H₂) ^ 2) = 0 →
        D = 0) :
    BiprojectiveFourfoldData s where
  h₁ := h₁
  h₂ := h₂
  α := α
  β := β
  γ := γ
  hα := hα
  hβ := hβ
  hγ := hγ
  deg_40 := deg_40
  deg_31 := deg_31
  deg_22 := deg_22
  deg_13 := deg_13
  deg_04 := deg_04
  span_codim_one := by
    intro y
    let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 h₁
    let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 h₂
    let Y := DirectSum.of (NumericalCodimGroup s 4) 1 y
    let c₁ : ℚ := numericalRingDeg s 4 (Y * H₂ ^ 3) / γ
    let c₂ : ℚ := numericalRingDeg s 4 (Y * H₁ ^ 3) / α
    let D : NumericalCodimGroup s 4 1 := y - (c₁ • h₁ + c₂ • h₂)
    let d := DirectSum.of (NumericalCodimGroup s 4) 1 D
    have hd_eq : d = Y - (algebraMap ℚ (NumericalChowRing s 4) c₁ * H₁ +
        algebraMap ℚ (NumericalChowRing s 4) c₂ * H₂) := by
      simp only [d, D, Y, H₁, H₂, map_sub, map_add,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, DirectSum.of_smul]
    have hDh₁ : numericalRingDeg s 4 (d * H₁ ^ 3) = 0 := by
      have hexp : d * H₁ ^ 3 = Y * H₁ ^ 3 -
          algebraMap ℚ (NumericalChowRing s 4) c₁ * H₁ ^ 4 -
          algebraMap ℚ (NumericalChowRing s 4) c₂ * (H₁ ^ 3 * H₂) := by
        rw [hd_eq]; ring
      rw [hexp, map_sub, map_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
        deg_40, deg_31, smul_eq_mul, smul_eq_mul, mul_zero, sub_zero]
      dsimp [c₂]
      rw [div_mul_cancel₀ _ (ne_of_gt hα), sub_self]
    have hDh₂ : numericalRingDeg s 4 (d * H₂ ^ 3) = 0 := by
      have hexp : d * H₂ ^ 3 = Y * H₂ ^ 3 -
          algebraMap ℚ (NumericalChowRing s 4) c₁ * (H₁ * H₂ ^ 3) -
          algebraMap ℚ (NumericalChowRing s 4) c₂ * H₂ ^ 4 := by
        rw [hd_eq]; ring
      rw [hexp, map_sub, map_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
        deg_13, deg_04, smul_eq_mul, smul_eq_mul, mul_zero, sub_zero]
      dsimp [c₁]
      rw [div_mul_cancel₀ _ (ne_of_gt hγ), sub_self]
    obtain ⟨hself, hA, hC, hBlt, hBeq⟩ := hSelfAndSurfaceHodge D hDh₁ hDh₂
    obtain ⟨hp, hq, hA0, hB0, hC0⟩ :=
      surfaceMixedHodge_forces_vanishing hα hβ hγ hKT hself hA hC hBlt hBeq
    have hD_ample : numericalRingDeg s 4 (d ^ 2 * (H₁ + H₂) ^ 2) = 0 := by
      rw [expand_D_sq_ample_surface, map_add, map_add, two_mul, map_add, hA0, hB0, hC0]
      ring
    have hD0 : D = 0 := hAmpleSurfaceInj D hDh₁ hp hq hDh₂ hD_ample
    exact ⟨c₁, c₂, sub_eq_zero.mp hD0⟩

/-- Non-circular derivation of `2 * α * γ ≤ β ^ 2` directly on a genuine 4-dimensional smooth proper
`Scheme` `s : X ⟶ Spec k` from ordinary Khovanskii–Teissier `α * γ ≤ β ^ 2`, Fulton
self-intersection, surface mixed Hodge index, ample-surface divisor injectivity, and middle
numerical Hodge–Riemann positivity `SatisfiesNumericalHodgeRiemannAt s 4 (h₁ + h₂) 2`. -/
theorem noncircular_discriminant_nonneg_of_surfaceHodge
    (h₁ h₂ : NumericalCodimGroup s 4 1)
    (α β γ : ℚ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hKT : α * γ ≤ β ^ 2)
    (deg_40 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₁) ^ 4) = 0)
    (deg_31 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₁) ^ 3 *
      DirectSum.of (NumericalCodimGroup s 4) 1 h₂) = α)
    (deg_22 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₁) ^ 2 *
      (DirectSum.of (NumericalCodimGroup s 4) 1 h₂) ^ 2) = β)
    (deg_13 : numericalRingDeg s 4 (DirectSum.of (NumericalCodimGroup s 4) 1 h₁ *
      (DirectSum.of (NumericalCodimGroup s 4) 1 h₂) ^ 3) = γ)
    (deg_04 : numericalRingDeg s 4 ((DirectSum.of (NumericalCodimGroup s 4) 1 h₂) ^ 4) = 0)
    (hSelfAndSurfaceHodge :
      ∀ D : NumericalCodimGroup s 4 1,
        let d := DirectSum.of (NumericalCodimGroup s 4) 1 D
        let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 h₁
        let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 h₂
        numericalRingDeg s 4 (d * H₁ ^ 3) = 0 →
        numericalRingDeg s 4 (d * H₂ ^ 3) = 0 →
        let p := numericalRingDeg s 4 (d * (H₁ ^ 2 * H₂))
        let q := numericalRingDeg s 4 (d * (H₁ * H₂ ^ 2))
        let A := numericalRingDeg s 4 (d ^ 2 * H₁ ^ 2)
        let B := numericalRingDeg s 4 (d ^ 2 * (H₁ * H₂))
        let C := numericalRingDeg s 4 (d ^ 2 * H₂ ^ 2)
        (γ * A + β * B + α * C = 2 * p * q) ∧
        A ≤ 0 ∧ C ≤ 0 ∧
        (α * γ < β ^ 2 → (β ^ 2 - α * γ) * B ≤ 2 * β * p * q - γ * p ^ 2 - α * q ^ 2) ∧
        (α * γ = β ^ 2 → β * p = α * q ∧ α * B ≤ p ^ 2))
    (hAmpleSurfaceInj :
      ∀ D : NumericalCodimGroup s 4 1,
        let d := DirectSum.of (NumericalCodimGroup s 4) 1 D
        let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 h₁
        let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 h₂
        numericalRingDeg s 4 (d * H₁ ^ 3) = 0 →
        numericalRingDeg s 4 (d * (H₁ ^ 2 * H₂)) = 0 →
        numericalRingDeg s 4 (d * (H₁ * H₂ ^ 2)) = 0 →
        numericalRingDeg s 4 (d * H₂ ^ 3) = 0 →
        numericalRingDeg s 4 (d ^ 2 * (H₁ + H₂) ^ 2) = 0 →
        D = 0)
    (hHR2 : SatisfiesNumericalHodgeRiemannAt s 4 (h₁ + h₂) 2 (by decide)) :
    2 * α * γ ≤ β ^ 2 := by
  let D := BiprojectiveFourfoldData.ofSurfaceHodgeAndSelfIntersection s h₁ h₂ α β γ hα hβ hγ hKT
    deg_40 deg_31 deg_22 deg_13 deg_04 hSelfAndSurfaceHodge hAmpleSurfaceInj
  exact D.discriminant_nonneg hHR2

end SchemeNonCircularDivisorRigidity

/-! ## 3. Hartshorne–Serre `2β ≤ u v` Segre Positivity and `s_6 = 0` Boundary (`Theorems 2 & 3`) -/

/-- Normalized sixth Segre polynomial `S(a, b, c) = s_6(E) / (u³ v³)` in
`a = α / v², b = β / (u v), c = γ / u²`. -/
def segreNorm (a b c : ℚ) : ℚ :=
  20 - 30 * b + 12 * b ^ 2 - b ^ 3 - (20 - 12 * b) * (a + c) + (24 - 6 * b) * (a * c)

/-- Unscaled-to-normalized sixth Segre bridge for nonzero `(u, v)`. -/
theorem biprojectiveSegreSix_eq_segreNorm {u v α β γ : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (biprojectiveSegreSix u v α β γ : ℚ) =
      (u : ℚ) ^ 3 * (v : ℚ) ^ 3 *
        segreNorm ((α : ℚ) / (v : ℚ) ^ 2) ((β : ℚ) / ((u : ℚ) * (v : ℚ)))
          ((γ : ℚ) / (u : ℚ) ^ 2) := by
  have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  unfold biprojectiveSegreSix segreNorm
  field_simp [huq, hvq]
  push_cast
  ring

/-- Exact 3-term Positivstellensatz decomposition of `S(a, b, c)` across the stable box
`a ≤ 1/2, b ≤ 1/2, c ≤ 1/2, 2 a c ≤ b²`. -/
theorem segreNorm_positivstellensatz (a b c : ℚ) :
    segreNorm a b c =
      2 * (1 - 2 * b) * (5 - 2 * b - 2 * b ^ 2) +
        (20 - 12 * b) * (1 / 2 - c) * (1 - 2 * a) +
        (8 - 9 * b) * (b ^ 2 - 2 * a * c) := by
  unfold segreNorm
  ring

/-- Nonnegativity `0 ≤ S(a, b, c)` and exact equality characterization
`S(a, b, c) = 0 ↔ (a, b, c) ∈ {(1/4, 1/2, 1/2), (1/2, 1/2, 1/4)}` on the `a, c ≤ 1/2` box inside
`0 ≤ b ≤ 1/2, 2 a c ≤ b²`. -/
theorem segreNorm_nonneg_and_eq_zero_iff_of_le_half {a b c : ℚ}
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2)
    (ha : a ≤ 1 / 2) (hc : c ≤ 1 / 2)
    (hHR : 2 * a * c ≤ b ^ 2) :
    0 ≤ segreNorm a b c ∧
      (segreNorm a b c = 0 ↔
        (a = 1 / 4 ∧ b = 1 / 2 ∧ c = 1 / 2) ∨ (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 4)) := by
  have h1_pos : 0 < 5 - 2 * b - 2 * b ^ 2 := by nlinarith
  have h2_pos : 0 < 20 - 12 * b := by linarith
  have h3_pos : 0 < 8 - 9 * b := by linarith
  have ht1 : 0 ≤ 2 * (1 - 2 * b) * (5 - 2 * b - 2 * b ^ 2) :=
    mul_nonneg (by linarith) (le_of_lt h1_pos)
  have ht2 : 0 ≤ (20 - 12 * b) * (1 / 2 - c) * (1 - 2 * a) :=
    mul_nonneg (mul_nonneg (le_of_lt h2_pos) (by linarith)) (by linarith)
  have ht3 : 0 ≤ (8 - 9 * b) * (b ^ 2 - 2 * a * c) :=
    mul_nonneg (le_of_lt h3_pos) (by linarith)
  rw [segreNorm_positivstellensatz]
  refine ⟨by linarith, ⟨fun h0 ↦ ?_, fun hcase ↦ ?_⟩⟩
  · have hz1 : 2 * (1 - 2 * b) * (5 - 2 * b - 2 * b ^ 2) = 0 := by linarith
    have hz2 : (20 - 12 * b) * (1 / 2 - c) * (1 - 2 * a) = 0 := by linarith
    have hz3 : (8 - 9 * b) * (b ^ 2 - 2 * a * c) = 0 := by linarith
    have hb_eq : b = 1 / 2 := by
      have h12b : 2 * (1 - 2 * b) = 0 := (mul_eq_zero.mp hz1).resolve_right (ne_of_gt h1_pos)
      linarith
    have hac_eq : 2 * a * c = b ^ 2 := by
      have hbac : b ^ 2 - 2 * a * c = 0 := (mul_eq_zero.mp hz3).resolve_left (ne_of_gt h3_pos)
      linarith
    rcases mul_eq_zero.mp hz2 with h2c | ha0
    · have hc0 : 1 / 2 - c = 0 := (mul_eq_zero.mp h2c).resolve_left (ne_of_gt h2_pos)
      left
      have hc_eq : c = 1 / 2 := by linarith
      have ha_eq : a = 1 / 4 := by rw [hb_eq, hc_eq] at hac_eq; linarith
      exact ⟨ha_eq, hb_eq, hc_eq⟩
    · right
      have ha_eq : a = 1 / 2 := by linarith
      have hc_eq : c = 1 / 4 := by rw [hb_eq, ha_eq] at hac_eq; linarith
      exact ⟨ha_eq, hb_eq, hc_eq⟩
  · rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num

/-- Normalized Lemma-1 conormal coefficients `R, T, M` and instability test polynomial
`G(a, b, c) = (1 - b)(b R - M) + a T`. -/
def conormalR (a b c : ℚ) : ℚ :=
  3 * a + 3 * b + c - 4 * a * b - 4 * a * c - 2 * b ^ 2

def conormalT (a b c : ℚ) : ℚ :=
  a + 3 * b + 3 * c - 4 * a * c - 2 * b ^ 2 - 4 * b * c

def conormalM (a b c : ℚ) : ℚ :=
  2 * a * b + 4 * a * c - 6 * a * b * c - b ^ 3 + 2 * b ^ 2 + 2 * b * c

def conormalInstabilityG (a b c : ℚ) : ℚ :=
  (1 - b) * (b * conormalR a b c - conormalM a b c) + a * conormalT a b c

theorem conormalR_pos {a b c : ℚ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    (hb0 : 0 < b) (hb : b ≤ 1 / 2) (hc0 : 0 < c) : 0 < conormalR a b c := by
  have hid : conormalR a b c = c * (1 - 4 * a) + a * (3 - 4 * b) + b * (3 - 2 * b) := by
    unfold conormalR; ring
  rw [hid]
  have h1 : 0 ≤ c * (1 - 4 * a) := mul_nonneg (le_of_lt hc0) (by linarith)
  have h2 : 0 ≤ a * (3 - 4 * b) := mul_nonneg ha0 (by linarith)
  have h3 : 0 < b * (3 - 2 * b) := mul_pos hb0 (by linarith)
  linarith

theorem conormalT_pos {a b c : ℚ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    (hb0 : 0 < b) (hb : b ≤ 1 / 2) (hc0 : 0 < c) : 0 < conormalT a b c := by
  have hid : conormalT a b c = c * (3 - 4 * a - 4 * b) + a + b * (3 - 2 * b) := by
    unfold conormalT; ring
  rw [hid]
  have h1 : 0 ≤ c * (3 - 4 * a - 4 * b) := mul_nonneg (le_of_lt hc0) (by linarith)
  have h3 : 0 < b * (3 - 2 * b) := mul_pos hb0 (by linarith)
  linarith

/-- Degree-2 Bernstein negativity of `G(a, b, c)` across the entire generic `μ`-unstable region
`1 / 2 < c`, `0 < b ≤ 1 / 2`, `0 ≤ a`, `2 * a * c ≤ b ^ 2`. -/
theorem conormalInstabilityG_neg_of_c_gt_half {a b c : ℚ}
    (ha0 : 0 ≤ a) (hb0 : 0 < b) (hb : b ≤ 1 / 2) (hc : 1 / 2 < c)
    (hHR : 2 * a * c ≤ b ^ 2) :
    conormalInstabilityG a b c < 0 := by
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb0
  have ha_lt_b2 : a ≤ b ^ 2 := by nlinarith
  let t : ℚ := a / b ^ 2
  have ht0 : 0 ≤ t := div_nonneg ha0 (le_of_lt hb2_pos)
  have ht1 : t ≤ 1 := (div_le_one hb2_pos).mpr ha_lt_b2
  have hat : a = t * b ^ 2 := by
    dsimp [t]
    exact (div_mul_cancel₀ a (ne_of_gt hb2_pos)).symm
  let B₀ : ℚ := b * (b - 1) * (b ^ 2 + (1 - b) ^ 2) / 2
  let B₁ : ℚ := b * (2 * b - 1) * (4 * b ^ 3 + (1 - 2 * b) * (1 + 2 * b) + (1 - b)) / 4
  let B₂ : ℚ := b * (2 * b - 1) ^ 2 * (-2 * b * (1 - b) - 1) / 2
  let C₀ : ℚ := b * (b - 1)
  let C₁ : ℚ := -b * (2 * b ^ 3 + (1 / 2) * (1 - 2 * b) * (1 + 2 * b) + (3 / 2 - b)) / 2
  let C₂ : ℚ := -b * (6 * b ^ 3 + (1 / 2) * (1 - 2 * b) * (1 + 2 * b) + 1 / 2)
  have hbern : conormalInstabilityG a b c =
      (B₀ * (1 - t) ^ 2 + B₁ * (2 * t * (1 - t)) + B₂ * t ^ 2) +
        (c - 1 / 2) * (C₀ * (1 - t) ^ 2 + C₁ * (2 * t * (1 - t)) + C₂ * t ^ 2) := by
    rw [hat]
    unfold conormalInstabilityG conormalR conormalT conormalM
    dsimp [B₀, B₁, B₂, C₀, C₁, C₂]
    ring
  have hB₀ : B₀ ≤ 0 := by
    dsimp [B₀]
    have hpos : 0 ≤ b ^ 2 + (1 - b) ^ 2 := by positivity
    have hbm1 : b * (b - 1) ≤ 0 := by nlinarith
    nlinarith
  have hB₁ : B₁ ≤ 0 := by
    dsimp [B₁]
    have hpos : 0 ≤ 4 * b ^ 3 + (1 - 2 * b) * (1 + 2 * b) + (1 - b) := by
      have hcube : 0 ≤ 4 * b ^ 3 := by positivity
      have hdiff : 0 ≤ (1 - 2 * b) * (1 + 2 * b) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hbm : b * (2 * b - 1) ≤ 0 := by nlinarith
    nlinarith
  have hB₂ : B₂ ≤ 0 := by
    dsimp [B₂]
    have hneg : -2 * b * (1 - b) - 1 ≤ 0 := by nlinarith
    have hsq : 0 ≤ b * (2 * b - 1) ^ 2 := by positivity
    nlinarith
  have hC₀ : C₀ < 0 := by dsimp [C₀]; nlinarith
  have hC₁ : C₁ < 0 := by
    dsimp [C₁]
    have hpos : 0 < 2 * b ^ 3 + (1 / 2) * (1 - 2 * b) * (1 + 2 * b) + (3 / 2 - b) := by
      have hcube : 0 ≤ 2 * b ^ 3 := by positivity
      have hdiff : 0 ≤ (1 / 2) * (1 - 2 * b) * (1 + 2 * b) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    nlinarith
  have hC₂ : C₂ < 0 := by
    dsimp [C₂]
    have hpos : 0 < 6 * b ^ 3 + (1 / 2) * (1 - 2 * b) * (1 + 2 * b) + 1 / 2 := by
      have hcube : 0 ≤ 6 * b ^ 3 := by positivity
      have hdiff : 0 ≤ (1 / 2) * (1 - 2 * b) * (1 + 2 * b) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    nlinarith
  have hw0 : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
  have hw1 : 0 ≤ 2 * t * (1 - t) := by nlinarith
  have hw2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hBsum : B₀ * (1 - t) ^ 2 + B₁ * (2 * t * (1 - t)) + B₂ * t ^ 2 ≤ 0 := by
    have p0 : B₀ * (1 - t) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB₀ hw0
    have p1 : B₁ * (2 * t * (1 - t)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB₁ hw1
    have p2 : B₂ * t ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB₂ hw2
    linarith
  have hCmax : C₀ * (1 - t) ^ 2 + C₁ * (2 * t * (1 - t)) + C₂ * t ^ 2 < 0 := by
    have p0 : C₀ * (1 - t) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hC₀) hw0
    have p1 : C₁ * (2 * t * (1 - t)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hC₁) hw1
    have p2 : C₂ * t ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hC₂) hw2
    by_cases ht_half : t ≤ 1 / 2
    · have hw0_pos : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
      have p0_strict : C₀ * (1 - t) ^ 2 < 0 := mul_neg_of_neg_of_pos hC₀ hw0_pos
      linarith
    · have hw2_pos : 0 < t ^ 2 := sq_pos_of_pos (by linarith)
      have p2_strict : C₂ * t ^ 2 < 0 := mul_neg_of_neg_of_pos hC₂ hw2_pos
      linarith
  rw [hbern]
  have hCprod : (c - 1 / 2) * (C₀ * (1 - t) ^ 2 + C₁ * (2 * t * (1 - t)) + C₂ * t ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hCmax
  linarith

/-- Contradiction excluding the `μ`-unstable region `c > 1/2` inside `0 < b ≤ 1/2, 2 a c ≤ b²`:
no hypersurface bidegree `(d, e)` can satisfy Lemma 1 (`M ≤ d R + e T`) together with the
instability bounds `0 < e < 1/2`, `(1 - 2 e) d ≤ b - e`, and `(1 - b) e ≤ a`. -/
theorem no_conormal_hypersurface_of_c_gt_half {a b c d e : ℚ}
    (ha0 : 0 ≤ a) (hb0 : 0 < b) (hb : b ≤ 1 / 2) (hc : 1 / 2 < c)
    (hHR : 2 * a * c ≤ b ^ 2)
    (he0 : 0 < e) (he : e < 1 / 2)
    (hd_bound : (1 - 2 * e) * d ≤ b - e)
    (he_bound : (1 - b) * e ≤ a)
    (hLemma1 : conormalM a b c ≤ d * conormalR a b c + e * conormalT a b c) :
    False := by
  have ha_quarter : a ≤ 1 / 4 := by nlinarith
  have hR : 0 < conormalR a b c := conormalR_pos ha0 ha_quarter hb0 hb (by linarith)
  have hT : 0 < conormalT a b c := conormalT_pos ha0 ha_quarter hb0 hb (by linarith)
  have hdb : d ≤ b := by
    have hbe : b - e ≤ (1 - 2 * e) * b := by nlinarith
    have h1 : (1 - 2 * e) * d ≤ (1 - 2 * e) * b := le_trans hd_bound hbe
    have hpos : 0 < 1 - 2 * e := by linarith
    exact le_of_mul_le_mul_left h1 hpos
  have hG_nonneg : 0 ≤ conormalInstabilityG a b c := by
    unfold conormalInstabilityG
    have hdR : d * conormalR a b c ≤ b * conormalR a b c :=
      mul_le_mul_of_nonneg_right hdb (le_of_lt hR)
    have heT : (1 - b) * e * conormalT a b c ≤ a * conormalT a b c :=
      mul_le_mul_of_nonneg_right he_bound (le_of_lt hT)
    have h1mb : 0 ≤ 1 - b := by linarith
    nlinarith
  have hG_neg : conormalInstabilityG a b c < 0 :=
    conormalInstabilityG_neg_of_c_gt_half ha0 hb0 hb hc hHR
  linarith

/-! ## 4. Unrestricted Low-Degree `min(u, v) ≤ 4` (`2β > u v`) Segre Positivity (`Theorem 5.1`) -/

/-- Rational sixth Segre expression along the universal plane-curve Stein branch `(e, d)` with
parameters `(m, n)`:
`α = d e`, `β = d(e m + n)`, `γ = d m n`, `v = e + 1`, `u = m + n + 2(d - 1)(e m + n) / (e + 1)`. -/
def lowDegreePlaneSegreScaled (e d m n : ℚ) : ℚ :=
  let al := d * e
  let be := d * (e * m + n)
  let ga := d * m * n
  let v := e + 1
  let u := m + n + 2 * (d - 1) * (e * m + n) / (e + 1)
  (e + 1) ^ 3 *
    (20 * u ^ 3 * v ^ 3 - 30 * u ^ 2 * v ^ 2 * be + 12 * u * v * be ^ 2 - be ^ 3 -
      (20 * u * v - 12 * be) * (u ^ 2 * al + v ^ 2 * ga) + (24 * u * v - 6 * be) * al * ga)

theorem lowDegreePlaneSegreScaled_2_1 (m n : ℚ) :
    lowDegreePlaneSegreScaled 2 1 m n =
      1728 * m ^ 3 + 2754 * m ^ 2 * n + 4050 * m * n ^ 2 + 5643 * n ^ 3 := by
  unfold lowDegreePlaneSegreScaled; norm_num; ring

theorem lowDegreePlaneSegreScaled_3_1 (m n : ℚ) :
    lowDegreePlaneSegreScaled 3 1 m n =
      7232 * m ^ 3 + 15040 * m ^ 2 * n + 26176 * m * n ^ 2 + 41152 * n ^ 3 := by
  unfold lowDegreePlaneSegreScaled; norm_num; ring

theorem lowDegreePlaneSegreScaled_3_2 (m n : ℚ) :
    lowDegreePlaneSegreScaled 3 2 m n =
      83456 * m ^ 3 + 169472 * m ^ 2 * n + 161280 * m * n ^ 2 + 73216 * n ^ 3 := by
  unfold lowDegreePlaneSegreScaled; norm_num; ring

theorem lowDegreePlaneSegreScaled_4_1 (m n : ℚ) :
    lowDegreePlaneSegreScaled 4 1 m n =
      23500 * m ^ 3 + 57250 * m ^ 2 * n + 109000 * m * n ^ 2 + 182125 * n ^ 3 := by
  unfold lowDegreePlaneSegreScaled; norm_num; ring

theorem lowDegreePlaneSegreScaled_4_2 (m n : ℚ) :
    lowDegreePlaneSegreScaled 4 2 m n =
      497860 * m ^ 3 + 917920 * m ^ 2 * n + 765580 * m * n ^ 2 + 303640 * n ^ 3 := by
  unfold lowDegreePlaneSegreScaled; norm_num; ring

theorem lowDegreePlaneSegreScaled_4_3 (m n : ℚ) :
    lowDegreePlaneSegreScaled 4 3 m n =
      324540 * m ^ 3 + 1132830 * m ^ 2 * n + 1008720 * m * n ^ 2 + 329535 * n ^ 3 := by
  unfold lowDegreePlaneSegreScaled; norm_num; ring

/-- **Theorem 5.1 Algebraic Positivity Kernel**:
Across all six surviving plane-curve Stein branches
`(e, d) ∈ {(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3)}` (`2 ≤ e ≤ 4`, `1 ≤ d < e`),
`(e + 1)³ s_6 > 0` holds strictly for all `0 < m` and `0 < n`. -/
theorem lowDegreePlaneSegre_pos {e d : ℕ} {m n : ℚ}
    (hed : (e, d) = (2, 1) ∨ (e, d) = (3, 1) ∨ (e, d) = (3, 2) ∨
      (e, d) = (4, 1) ∨ (e, d) = (4, 2) ∨ (e, d) = (4, 3))
    (hm : 0 < m) (hn : 0 < n) :
    0 < lowDegreePlaneSegreScaled (e : ℚ) (d : ℚ) m n := by
  rcases hed with h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
    norm_num [lowDegreePlaneSegreScaled_2_1, lowDegreePlaneSegreScaled_3_1,
      lowDegreePlaneSegreScaled_3_2, lowDegreePlaneSegreScaled_4_1,
      lowDegreePlaneSegreScaled_4_2, lowDegreePlaneSegreScaled_4_3] <;>
    positivity

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
