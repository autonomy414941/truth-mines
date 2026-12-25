module

public import TruthMines.Core.AlgebraicGeometry.DeRham.KaehlerGaussManin
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic de Rham Cohomology and Katz–Oda Gauss–Manin Connection for Punctured Cyclic Covers

For a field `K` of characteristic zero, a parameter `τ ∈ K \ {0, 1}`, and exponents `N > 0`,
`e₀, e₁, eτ : ℕ`, we construct the punctured 4-branch cyclic cover coordinate algebra
`CyclicCurveRing K τ N e₀ e₁ eτ = (K[x][(x(x-1)(x-τ))⁻¹])[y] ⧸ (y^N - x^{e₀}(x-1)^{e₁}(x-τ)^{eτ})`
over `ℙ¹ \ {0, 1, τ, ∞}` and prove:

1. `cyclicKaehlerEquiv`: `Ω[CyclicCurveRing K τ N e₀ e₁ eτ ⁄ K] ≃ₗ[S_cyc] S_cyc` globally via `dx`.
2. `cyclicGMConnection`: the lift-independent Katz–Oda Gauss–Manin connection on
   `AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ)`.
3. `cyclicCharIncl`, `cyclicCharProj`, `cyclicCharProj_comp_incl`, `cyclicCharIncl_horizontal`,
   and `cyclicCharProj_horizontal`: for each character `0 < i < N`, a `∇_GM`-horizontal
   `K`-linear direct-summand retract (`proj ∘ incl = id`) between `AlgebraicDeRhamH1` and the
   twisted algebraic de Rham cohomology `TwistedDeRhamH1`.
4. `twistedDeRhamBasisEquiv`, `twistedDeRhamBasisEquiv_horizontal`, and
   `cyclicCharDirectSummand_gaussManin`: for every non-integral character `0 < i < N` with
   `0 < (e_j * i) % N`, the `i`-th eigenspace is a rank-2 horizontal direct summand of
   `AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ)` with basis `{[w_i dx], [x w_i dx]}`
   and Gauss hypergeometric Katz–Oda Gauss–Manin connection matrix `hypergeomGM2x2`.

## Scope

This module formalizes the punctured affine cyclic cover over `ℙ¹ \ {0, 1, τ, ∞}` and proves
the horizontal direct-summand retract (`proj ∘ incl = id`) and rank-2 Gauss hypergeometric
connection for non-integral characters `0 < i < N`. Full direct-sum completeness over all
`0 ≤ i < N` (including the trivial character `i = 0`) and a Hodge filtration on `CyclicCurveRing`
are not claimed here.

## References

- P. Deligne and G. D. Mostow, *Monodromy of hypergeometric functions and non-lattice integral
  monodromy*, Publ. Math. IHÉS **63** (1986), §2.
- N. M. Katz, *Rigid Local Systems*, Annals of Mathematics Studies **139**, Princeton Univ. Press,
  1996.
- N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199–213.
-/

namespace TruthMines.Core.AlgebraicGeometry.DeRham

open Polynomial KaehlerDifferential

@[expose] public noncomputable section

/-! ## 1. Universal Lifting of `Derivation ℤ` to `IsLocalization` and Punctured `ℙ¹ \ {0, 1, τ, ∞}` -/

/-- Any `ℤ`-derivation `dR : Derivation ℤ R R` lifts uniquely to a localization `S` at a submonoid
`M ≤ nonZeroDivisors R` via the quotient rule. -/
def localizationDeriv {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors R) (dR : Derivation ℤ R R) :
    { dS : Derivation ℤ S S //
      (∀ r : R, dS (algebraMap R S r) = algebraMap R S (dR r)) ∧
      (∀ (z : S) (r : R) (s : M),
        z * algebraMap R S s.1 = algebraMap R S r →
        dS z * algebraMap R S s.1 + z * algebraMap R S (dR s.1) = algebraMap R S (dR r)) } := by
  let φ := algebraMap R S
  have hinj : Function.Injective φ := IsLocalization.injective S hM
  let D : S → S := fun z =>
    let p := (IsLocalization.surj M z).choose
    (φ (dR p.1) - z * φ (dR p.2.1)) * ↑(IsLocalization.map_units S p.2).unit⁻¹
  have hchar : ∀ (z : S) (r : R) (s : M), z * φ s.1 = φ r →
      D z * φ s.1 + z * φ (dR s.1) = φ (dR r) := by
    intro z r s hz
    let p := (IsLocalization.surj M z).choose
    have hp : z * φ p.2.1 = φ p.1 := (IsLocalization.surj M z).choose_spec
    have heq_S : φ (p.1 * s.1) = φ (r * p.2.1) := by
      rw [map_mul, map_mul, ← hp, ← hz]
      ring
    have heq_R : p.1 * s.1 = r * p.2.1 := hinj heq_S
    have hd_R := congrArg dR heq_R
    rw [dR.leibniz, dR.leibniz] at hd_R
    simp only [smul_eq_mul] at hd_R
    have hd_S := congrArg φ hd_R
    simp only [map_add, map_mul, ← hp, ← hz] at hd_S
    have hD_mul : D z * φ p.2.1 = φ (dR p.1) - z * φ (dR p.2.1) := by
      let u := (IsLocalization.map_units S p.2).unit
      change ((φ (dR p.1) - z * φ (dR p.2.1)) * ↑u⁻¹) * (u : S) = _
      rw [mul_assoc, Units.inv_mul, mul_one]
    have hmul_p : (D z * φ s.1 + z * φ (dR s.1)) * φ p.2.1 = φ (dR r) * φ p.2.1 := by
      calc (D z * φ s.1 + z * φ (dR s.1)) * φ p.2.1
          = (D z * φ p.2.1) * φ s.1 + z * φ p.2.1 * φ (dR s.1) := by ring
        _ = (φ (dR p.1) - z * φ (dR p.2.1)) * φ s.1 + z * φ p.2.1 * φ (dR s.1) := by rw [hD_mul]
        _ = φ (dR r) * φ p.2.1 := by linear_combination hd_S
    exact (IsLocalization.map_units S p.2).mul_right_cancel hmul_p
  have hmap : ∀ r : R, D (φ r) = φ (dR r) := by
    intro r
    have h1 := hchar (φ r) r 1 (by simp)
    simpa using h1
  have hadd : ∀ z₁ z₂ : S, D (z₁ + z₂) = D z₁ + D z₂ := by
    intro z₁ z₂
    rcases IsLocalization.surj M z₁ with ⟨⟨r₁, s₁⟩, h₁⟩
    rcases IsLocalization.surj M z₂ with ⟨⟨r₂, s₂⟩, h₂⟩
    dsimp only [] at h₁ h₂
    have h12 : (z₁ + z₂) * φ (s₁ * s₂).1 = φ (r₁ * s₂.1 + r₂ * s₁.1) := by
      rw [Submonoid.coe_mul, map_mul, map_add, map_mul, map_mul]
      change (z₁ + z₂) * (φ s₁.1 * φ s₂.1) = φ r₁ * φ s₂.1 + φ r₂ * φ s₁.1
      rw [← h₁, ← h₂]
      ring
    have hc12 := hchar (z₁ + z₂) (r₁ * s₂.1 + r₂ * s₁.1) (s₁ * s₂) h12
    have hc1 := hchar z₁ r₁ s₁ h₁
    have hc2 := hchar z₂ r₂ s₂ h₂
    have heq : D (z₁ + z₂) * φ (s₁ * s₂).1 = (D z₁ + D z₂) * φ (s₁ * s₂).1 := by
      have hd_mul : φ (dR (s₁ * s₂).1) = φ s₁.1 * φ (dR s₂.1) + φ s₂.1 * φ (dR s₁.1) := by
        rw [Submonoid.coe_mul, dR.leibniz]
        simp only [smul_eq_mul, map_add, map_mul]
      have hd_rhs : φ (dR (r₁ * s₂.1 + r₂ * s₁.1)) =
          φ r₁ * φ (dR s₂.1) + φ s₂.1 * φ (dR r₁) +
          (φ r₂ * φ (dR s₁.1) + φ s₁.1 * φ (dR r₂)) := by
        rw [map_add, dR.leibniz, dR.leibniz]
        simp only [smul_eq_mul, map_add, map_mul]
      rw [hd_mul, hd_rhs] at hc12
      change D (z₁ + z₂) * φ (s₁ * s₂).1 + (z₁ + z₂) * (φ s₁.1 * φ (dR s₂.1) + φ s₂.1 * φ (dR s₁.1)) =
        φ r₁ * φ (dR s₂.1) + φ s₂.1 * φ (dR r₁) +
          (φ r₂ * φ (dR s₁.1) + φ s₁.1 * φ (dR r₂)) at hc12
      rw [← h₁, ← h₂] at hc12
      rw [Submonoid.coe_mul, map_mul] at hc12 ⊢
      linear_combination hc12 - φ s₂.1 * hc1 - φ s₁.1 * hc2
    exact (IsLocalization.map_units S (s₁ * s₂)).mul_right_cancel heq
  have hmul : ∀ z₁ z₂ : S, D (z₁ * z₂) = z₁ * D z₂ + z₂ * D z₁ := by
    intro z₁ z₂
    rcases IsLocalization.surj M z₁ with ⟨⟨r₁, s₁⟩, h₁⟩
    rcases IsLocalization.surj M z₂ with ⟨⟨r₂, s₂⟩, h₂⟩
    dsimp only [] at h₁ h₂
    have h12 : (z₁ * z₂) * φ (s₁ * s₂).1 = φ (r₁ * r₂) := by
      rw [Submonoid.coe_mul, map_mul, map_mul]
      change (z₁ * z₂) * (φ s₁.1 * φ s₂.1) = φ r₁ * φ r₂
      rw [← h₁, ← h₂]
      ring
    have hc12 := hchar (z₁ * z₂) (r₁ * r₂) (s₁ * s₂) h12
    have hc1 := hchar z₁ r₁ s₁ h₁
    have hc2 := hchar z₂ r₂ s₂ h₂
    have heq : D (z₁ * z₂) * φ (s₁ * s₂).1 = (z₁ * D z₂ + z₂ * D z₁) * φ (s₁ * s₂).1 := by
      have hd_mul : φ (dR (s₁ * s₂).1) = φ s₁.1 * φ (dR s₂.1) + φ s₂.1 * φ (dR s₁.1) := by
        rw [Submonoid.coe_mul, dR.leibniz]
        simp only [smul_eq_mul, map_add, map_mul]
      have hd_rhs : φ (dR (r₁ * r₂)) = φ r₁ * φ (dR r₂) + φ r₂ * φ (dR r₁) := by
        rw [dR.leibniz]
        simp only [smul_eq_mul, map_add, map_mul]
      rw [hd_mul, hd_rhs] at hc12
      change D (z₁ * z₂) * φ (s₁ * s₂).1 + (z₁ * z₂) * (φ s₁.1 * φ (dR s₂.1) + φ s₂.1 * φ (dR s₁.1)) =
        φ r₁ * φ (dR r₂) + φ r₂ * φ (dR r₁) at hc12
      rw [← h₁, ← h₂] at hc12
      rw [Submonoid.coe_mul, map_mul] at hc12 ⊢
      linear_combination hc12 - z₁ * φ s₁.1 * hc2 - z₂ * φ s₂.1 * hc1
    exact (IsLocalization.map_units S (s₁ * s₂)).mul_right_cancel heq
  let dAdd : S →+ S :=
    { toFun := D
      map_zero' := by simpa using hmap 0
      map_add' := hadd }
  let dS : Derivation ℤ S S :=
    Derivation.mk' dAdd.toIntLinearMap fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, smul_eq_mul]
      exact hmul a b
  exact ⟨dS, hmap, hchar⟩

/-- The branch locus polynomial `b(x) = x (x - 1) (x - τ) ∈ K[X]`. -/
def branchPoly {K : Type*} [CommRing K] (τ : K) : K[X] :=
  X * (X - 1) * (X - C τ)

theorem branchPoly_ne_zero {K : Type*} [Field K] (τ : K) :
    branchPoly τ ≠ 0 := by
  unfold branchPoly
  refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) (Polynomial.X_sub_C_ne_zero τ)
  simpa using Polynomial.X_sub_C_ne_zero (1 : K)

theorem powers_branchPoly_le_nonZeroDivisors {K : Type*} [Field K] (τ : K) :
    Submonoid.powers (branchPoly τ) ≤ nonZeroDivisors K[X] := by
  rintro _ ⟨n, rfl⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact pow_ne_zero n (branchPoly_ne_zero τ)

/-- Coordinate ring `K[x, (x(x-1)(x-τ))⁻¹]` of `ℙ¹ \ {0, 1, τ, ∞}`. -/
def PuncturedBaseRing (K : Type*) [CommRing K] (τ : K) : Type _ :=
  Localization.Away (branchPoly τ)

instance instCommRingPuncturedBase (K : Type*) [CommRing K] (τ : K) :
    CommRing (PuncturedBaseRing K τ) :=
  inferInstanceAs (CommRing (Localization.Away (branchPoly τ)))

instance instAlgebraPolyPuncturedBase (K : Type*) [CommRing K] (τ : K) :
    Algebra K[X] (PuncturedBaseRing K τ) :=
  inferInstanceAs (Algebra K[X] (Localization.Away (branchPoly τ)))

instance instAlgebraBasePuncturedBase (K : Type*) [CommRing K] (τ : K) :
    Algebra K (PuncturedBaseRing K τ) :=
  inferInstanceAs (Algebra K (Localization.Away (branchPoly τ)))

instance instIsScalarTowerPuncturedBase (K : Type*) [CommRing K] (τ : K) :
    IsScalarTower K K[X] (PuncturedBaseRing K τ) :=
  inferInstanceAs (IsScalarTower K K[X] (Localization.Away (branchPoly τ)))

instance instIsLocalizationAwayPuncturedBase (K : Type*) [CommRing K] (τ : K) :
    IsLocalization.Away (branchPoly τ) (PuncturedBaseRing K τ) :=
  inferInstanceAs (IsLocalization.Away (branchPoly τ) (Localization.Away (branchPoly τ)))

/-- Canonical embedding `K[X] →+* PuncturedBaseRing K τ`. -/
abbrev ofPolyBase {K : Type*} [CommRing K] (τ : K) : K[X] →+* PuncturedBaseRing K τ :=
  algebraMap K[X] (PuncturedBaseRing K τ)

theorem ofPolyBase_injective {K : Type*} [Field K] (τ : K) :
    Function.Injective (ofPolyBase τ) :=
  IsLocalization.injective (PuncturedBaseRing K τ) (powers_branchPoly_le_nonZeroDivisors τ)

/-- Base coordinate `x ∈ PuncturedBaseRing K τ`. -/
def xBase {K : Type*} [CommRing K] (τ : K) : PuncturedBaseRing K τ :=
  ofPolyBase τ X

/-- Explicit inverse `(x(x-1)(x-τ))⁻¹` in `PuncturedBaseRing K τ`. -/
def branchInv {K : Type*} [CommRing K] (τ : K) : PuncturedBaseRing K τ :=
  IsLocalization.Away.invSelf (S := PuncturedBaseRing K τ) (branchPoly τ)

theorem branchPoly_mul_branchInv {K : Type*} [CommRing K] (τ : K) :
    ofPolyBase τ (branchPoly τ) * branchInv τ = 1 :=
  IsLocalization.Away.mul_invSelf (branchPoly τ)

theorem xBase_factors_mul_branchInv {K : Type*} [CommRing K] (τ : K) :
    (xBase τ * (xBase τ - 1) * (xBase τ - algebraMap K (PuncturedBaseRing K τ) τ)) *
      branchInv τ = 1 := by
  have hmap : ofPolyBase τ (branchPoly τ) =
      xBase τ * (xBase τ - 1) * (xBase τ - algebraMap K (PuncturedBaseRing K τ) τ) := by
    unfold branchPoly xBase
    rw [map_mul, map_mul, map_sub, map_sub, map_one]
    congr 2
  rw [← hmap]
  exact branchPoly_mul_branchInv τ

/-- `x` as an explicit unit in `PuncturedBaseRing K τ`. -/
def unitX {K : Type*} [CommRing K] (τ : K) : (PuncturedBaseRing K τ)ˣ where
  val := xBase τ
  inv := (xBase τ - 1) * (xBase τ - algebraMap K (PuncturedBaseRing K τ) τ) * branchInv τ
  val_inv := by
    calc xBase τ * ((xBase τ - 1) * (xBase τ - algebraMap K _ τ) * branchInv τ)
        = (xBase τ * (xBase τ - 1) * (xBase τ - algebraMap K _ τ)) * branchInv τ := by ring
      _ = 1 := xBase_factors_mul_branchInv τ
  inv_val := by
    calc ((xBase τ - 1) * (xBase τ - algebraMap K _ τ) * branchInv τ) * xBase τ
        = (xBase τ * (xBase τ - 1) * (xBase τ - algebraMap K _ τ)) * branchInv τ := by ring
      _ = 1 := xBase_factors_mul_branchInv τ

/-- `x - 1` as an explicit unit in `PuncturedBaseRing K τ`. -/
def unitXSubOne {K : Type*} [CommRing K] (τ : K) : (PuncturedBaseRing K τ)ˣ where
  val := xBase τ - 1
  inv := xBase τ * (xBase τ - algebraMap K (PuncturedBaseRing K τ) τ) * branchInv τ
  val_inv := by
    calc (xBase τ - 1) * (xBase τ * (xBase τ - algebraMap K _ τ) * branchInv τ)
        = (xBase τ * (xBase τ - 1) * (xBase τ - algebraMap K _ τ)) * branchInv τ := by ring
      _ = 1 := xBase_factors_mul_branchInv τ
  inv_val := by
    calc (xBase τ * (xBase τ - algebraMap K _ τ) * branchInv τ) * (xBase τ - 1)
        = (xBase τ * (xBase τ - 1) * (xBase τ - algebraMap K _ τ)) * branchInv τ := by ring
      _ = 1 := xBase_factors_mul_branchInv τ

/-- `x - τ` as an explicit unit in `PuncturedBaseRing K τ`. -/
def unitXSubTau {K : Type*} [CommRing K] (τ : K) : (PuncturedBaseRing K τ)ˣ where
  val := xBase τ - algebraMap K (PuncturedBaseRing K τ) τ
  inv := xBase τ * (xBase τ - 1) * branchInv τ
  val_inv := by
    calc (xBase τ - algebraMap K _ τ) * (xBase τ * (xBase τ - 1) * branchInv τ)
        = (xBase τ * (xBase τ - 1) * (xBase τ - algebraMap K _ τ)) * branchInv τ := by ring
      _ = 1 := xBase_factors_mul_branchInv τ
  inv_val := by
    calc (xBase τ * (xBase τ - 1) * branchInv τ) * (xBase τ - algebraMap K _ τ)
        = (xBase τ * (xBase τ - 1) * (xBase τ - algebraMap K _ τ)) * branchInv τ := by ring
      _ = 1 := xBase_factors_mul_branchInv τ

/-- Base `x`-derivation `∂/∂x` on `PuncturedBaseRing K τ`. -/
def baseXDeriv {K : Type*} [Field K] (τ : K) :
    Derivation ℤ (PuncturedBaseRing K τ) (PuncturedBaseRing K τ) :=
  (localizationDeriv (Submonoid.powers (branchPoly τ)) (PuncturedBaseRing K τ)
    (powers_branchPoly_le_nonZeroDivisors τ)
    ((Polynomial.derivative' (R := K)).restrictScalars ℤ)).1

theorem baseXDeriv_ofPolyBase {K : Type*} [Field K] (τ : K) (p : K[X]) :
    baseXDeriv τ (ofPolyBase τ p) = ofPolyBase τ (Polynomial.derivative p) :=
  (localizationDeriv (Submonoid.powers (branchPoly τ)) (PuncturedBaseRing K τ)
    (powers_branchPoly_le_nonZeroDivisors τ)
    ((Polynomial.derivative' (R := K)).restrictScalars ℤ)).2.1 p

theorem baseXDeriv_char {K : Type*} [Field K] (τ : K)
    (z : PuncturedBaseRing K τ) (r : K[X]) (s : Submonoid.powers (branchPoly τ))
    (hz : z * ofPolyBase τ s.1 = ofPolyBase τ r) :
    baseXDeriv τ z * ofPolyBase τ s.1 + z * ofPolyBase τ (Polynomial.derivative s.1) =
      ofPolyBase τ (Polynomial.derivative r) :=
  (localizationDeriv (Submonoid.powers (branchPoly τ)) (PuncturedBaseRing K τ)
    (powers_branchPoly_le_nonZeroDivisors τ)
    ((Polynomial.derivative' (R := K)).restrictScalars ℤ)).2.2 z r s hz

@[simp]
theorem baseXDeriv_algebraMap {K : Type*} [Field K] (τ : K) (c : K) :
    baseXDeriv τ (algebraMap K (PuncturedBaseRing K τ) c) = 0 := by
  have hc : algebraMap K (PuncturedBaseRing K τ) c = ofPolyBase τ (C c) :=
    (IsScalarTower.algebraMap_apply K K[X] (PuncturedBaseRing K τ) c)
  rw [hc, baseXDeriv_ofPolyBase, Polynomial.derivative_C, map_zero]

@[simp]
theorem baseXDeriv_xBase {K : Type*} [Field K] (τ : K) :
    baseXDeriv τ (xBase τ) = 1 := by
  unfold xBase
  rw [baseXDeriv_ofPolyBase, Polynomial.derivative_X, map_one]

theorem baseXDeriv_unitX {K : Type*} [Field K] (τ : K) :
    baseXDeriv τ (unitX τ : PuncturedBaseRing K τ) =
      (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * (unitX τ : PuncturedBaseRing K τ) := by
  rw [Units.inv_mul]
  exact baseXDeriv_xBase τ

theorem baseXDeriv_unitXSubOne {K : Type*} [Field K] (τ : K) :
    baseXDeriv τ (unitXSubOne τ : PuncturedBaseRing K τ) =
      (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) * (unitXSubOne τ : PuncturedBaseRing K τ) := by
  rw [Units.inv_mul]
  change baseXDeriv τ (xBase τ - 1) = 1
  rw [map_sub, baseXDeriv_xBase, Derivation.map_one_eq_zero, sub_zero]

theorem baseXDeriv_unitXSubTau {K : Type*} [Field K] (τ : K) :
    baseXDeriv τ (unitXSubTau τ : PuncturedBaseRing K τ) =
      (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * (unitXSubTau τ : PuncturedBaseRing K τ) := by
  rw [Units.inv_mul]
  change baseXDeriv τ (xBase τ - algebraMap K _ τ) = 1
  rw [map_sub, baseXDeriv_xBase, baseXDeriv_algebraMap, sub_zero]

/-- Base `τ`-derivation `∂/∂τ` (at fixed `x`) on `PuncturedBaseRing K τ` extending
`dK : Derivation ℤ K K`. -/
def baseTauDeriv {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ : K) :
    Derivation ℤ (PuncturedBaseRing K τ) (PuncturedBaseRing K τ) :=
  (localizationDeriv (Submonoid.powers (branchPoly τ)) (PuncturedBaseRing K τ)
    (powers_branchPoly_le_nonZeroDivisors τ) (polyCoeffDeriv dK)).1

theorem baseTauDeriv_ofPolyBase {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ : K) (p : K[X]) :
    baseTauDeriv dK τ (ofPolyBase τ p) = ofPolyBase τ (polyCoeffDeriv dK p) :=
  (localizationDeriv (Submonoid.powers (branchPoly τ)) (PuncturedBaseRing K τ)
    (powers_branchPoly_le_nonZeroDivisors τ) (polyCoeffDeriv dK)).2.1 p

theorem baseTauDeriv_char {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ : K)
    (z : PuncturedBaseRing K τ) (r : K[X]) (s : Submonoid.powers (branchPoly τ))
    (hz : z * ofPolyBase τ s.1 = ofPolyBase τ r) :
    baseTauDeriv dK τ z * ofPolyBase τ s.1 + z * ofPolyBase τ (polyCoeffDeriv dK s.1) =
      ofPolyBase τ (polyCoeffDeriv dK r) :=
  (localizationDeriv (Submonoid.powers (branchPoly τ)) (PuncturedBaseRing K τ)
    (powers_branchPoly_le_nonZeroDivisors τ) (polyCoeffDeriv dK)).2.2 z r s hz

@[simp]
theorem baseTauDeriv_algebraMap {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ : K) (c : K) :
    baseTauDeriv dK τ (algebraMap K (PuncturedBaseRing K τ) c) =
      algebraMap K (PuncturedBaseRing K τ) (dK c) := by
  have hc : ∀ a : K, algebraMap K (PuncturedBaseRing K τ) a = ofPolyBase τ (C a) :=
    IsScalarTower.algebraMap_apply K K[X] (PuncturedBaseRing K τ)
  rw [hc c, hc (dK c), baseTauDeriv_ofPolyBase, polyCoeffDeriv_C]

@[simp]
theorem baseTauDeriv_xBase {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ : K) :
    baseTauDeriv dK τ (xBase τ) = 0 := by
  unfold xBase
  rw [baseTauDeriv_ofPolyBase, polyCoeffDeriv_X, map_zero]

theorem baseTauDeriv_unitX {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ : K) :
    baseTauDeriv dK τ (unitX τ : PuncturedBaseRing K τ) =
      0 * (unitX τ : PuncturedBaseRing K τ) := by
  rw [zero_mul]
  exact baseTauDeriv_xBase dK τ

theorem baseTauDeriv_unitXSubOne {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ : K) :
    baseTauDeriv dK τ (unitXSubOne τ : PuncturedBaseRing K τ) =
      0 * (unitXSubOne τ : PuncturedBaseRing K τ) := by
  rw [zero_mul]
  change baseTauDeriv dK τ (xBase τ - 1) = 0
  rw [map_sub, baseTauDeriv_xBase, Derivation.map_one_eq_zero, sub_zero]

theorem baseTauDeriv_unitXSubTau {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ : K) :
    baseTauDeriv dK τ (unitXSubTau τ : PuncturedBaseRing K τ) =
      (-(algebraMap K (PuncturedBaseRing K τ) (dK τ) * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ))) *
        (unitXSubTau τ : PuncturedBaseRing K τ) := by
  have hcancel : (-(algebraMap K (PuncturedBaseRing K τ) (dK τ) * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ))) *
      (unitXSubTau τ : PuncturedBaseRing K τ) = -algebraMap K (PuncturedBaseRing K τ) (dK τ) := by
    calc (-(algebraMap K _ (dK τ) * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ))) *
            (unitXSubTau τ : PuncturedBaseRing K τ)
        = -algebraMap K _ (dK τ) * ((↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) *
            (unitXSubTau τ : PuncturedBaseRing K τ)) := by ring
      _ = -algebraMap K _ (dK τ) := by rw [Units.inv_mul, mul_one]
  rw [hcancel]
  change baseTauDeriv dK τ (xBase τ - algebraMap K _ τ) = _
  rw [map_sub, baseTauDeriv_xBase, baseTauDeriv_algebraMap, zero_sub]

/-! ## 2. Punctured Cyclic Curve Algebra `CyclicCurveRing` and `Ω[S_cyc ⁄ K] ≃ₗ[S_cyc] S_cyc` -/

/-- The unit right-hand side `g(x) = x^{e₀} (x - 1)^{e₁} (x - τ)^{eτ} ∈ (PuncturedBaseRing K τ)ˣ`. -/
def cyclicRhsUnit {K : Type*} [CommRing K] (τ : K) (e₀ e₁ eτ : ℕ) :
    (PuncturedBaseRing K τ)ˣ :=
  (unitX τ) ^ e₀ * (unitXSubOne τ) ^ e₁ * (unitXSubTau τ) ^ eτ

/-- Logarithmic `x`-derivative `g'(x)/g(x) = e₀/x + e₁/(x-1) + eτ/(x-τ) ∈ PuncturedBaseRing K τ`. -/
def cyclicLogDerivX {K : Type*} [Field K] (τ : K) (e₀ e₁ eτ : ℕ) :
    PuncturedBaseRing K τ :=
  (e₀ : PuncturedBaseRing K τ) * ↑(unitX τ)⁻¹ +
    (e₁ : PuncturedBaseRing K τ) * ↑(unitXSubOne τ)⁻¹ +
    (eτ : PuncturedBaseRing K τ) * ↑(unitXSubTau τ)⁻¹

theorem baseXDeriv_cyclicRhsUnit {K : Type*} [Field K] (τ : K) (e₀ e₁ eτ : ℕ) :
    baseXDeriv τ (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ) =
      cyclicLogDerivX τ e₀ e₁ eτ * (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ) := by
  have hx := derivation_unit_zpow (baseXDeriv τ) (unitX τ) _ (baseXDeriv_unitX τ) (e₀ : ℤ)
  have h1 := derivation_unit_zpow (baseXDeriv τ) (unitXSubOne τ) _ (baseXDeriv_unitXSubOne τ) (e₁ : ℤ)
  have ht := derivation_unit_zpow (baseXDeriv τ) (unitXSubTau τ) _ (baseXDeriv_unitXSubTau τ) (eτ : ℤ)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Int.cast_natCast] at hx h1 ht
  change baseXDeriv τ (((unitX τ : PuncturedBaseRing K τ) ^ e₀ *
      (unitXSubOne τ : PuncturedBaseRing K τ) ^ e₁) *
      (unitXSubTau τ : PuncturedBaseRing K τ) ^ eτ) =
    cyclicLogDerivX τ e₀ e₁ eτ *
      (((unitX τ : PuncturedBaseRing K τ) ^ e₀ *
        (unitXSubOne τ : PuncturedBaseRing K τ) ^ e₁) *
        (unitXSubTau τ : PuncturedBaseRing K τ) ^ eτ)
  rw [Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul, hx, h1, ht]
  unfold cyclicLogDerivX
  ring

theorem baseTauDeriv_cyclicRhsUnit {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ : K)
    (e₀ e₁ eτ : ℕ) :
    baseTauDeriv dK τ (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ) =
      (-(eτ : PuncturedBaseRing K τ) * algebraMap K _ (dK τ) * ↑(unitXSubTau τ)⁻¹) *
        (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ) := by
  have hx := derivation_unit_zpow (baseTauDeriv dK τ) (unitX τ) 0 (baseTauDeriv_unitX dK τ) (e₀ : ℤ)
  have h1 := derivation_unit_zpow (baseTauDeriv dK τ) (unitXSubOne τ) 0
    (baseTauDeriv_unitXSubOne dK τ) (e₁ : ℤ)
  have ht := derivation_unit_zpow (baseTauDeriv dK τ) (unitXSubTau τ) _
    (baseTauDeriv_unitXSubTau dK τ) (eτ : ℤ)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Int.cast_natCast, mul_zero, zero_mul] at hx h1 ht
  change baseTauDeriv dK τ (((unitX τ : PuncturedBaseRing K τ) ^ e₀ *
      (unitXSubOne τ : PuncturedBaseRing K τ) ^ e₁) *
      (unitXSubTau τ : PuncturedBaseRing K τ) ^ eτ) =
    (-(eτ : PuncturedBaseRing K τ) * algebraMap K _ (dK τ) * ↑(unitXSubTau τ)⁻¹) *
      (((unitX τ : PuncturedBaseRing K τ) ^ e₀ *
        (unitXSubOne τ : PuncturedBaseRing K τ) ^ e₁) *
        (unitXSubTau τ : PuncturedBaseRing K τ) ^ eτ)
  rw [Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul, hx, h1, ht]
  ring

/-- The ideal `(Y^N - g(x))` inside `(PuncturedBaseRing K τ)[Y]`. -/
abbrev cyclicIdeal {K : Type*} [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    Ideal (PuncturedBaseRing K τ)[X] :=
  Ideal.span {((X : (PuncturedBaseRing K τ)[X]) ^ N - C (cyclicRhsUnit τ e₀ e₁ eτ).val)}

/-- The coordinate algebra `(K[x, (x(x-1)(x-τ))⁻¹])[y] / (y^N - x^{e₀}(x-1)^{e₁}(x-τ)^{eτ})`
of the punctured cyclic cover over `ℙ¹ \ {0, 1, τ, ∞}`. -/
def CyclicCurveRing (K : Type*) [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) : Type _ :=
  (PuncturedBaseRing K τ)[X] ⧸ cyclicIdeal τ N e₀ e₁ eτ

instance instCommRingCyclicCurve (K : Type*) [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    CommRing (CyclicCurveRing K τ N e₀ e₁ eτ) :=
  letI r : CommRing ((PuncturedBaseRing K τ)[X] ⧸ cyclicIdeal τ N e₀ e₁ eτ) :=
    Ideal.Quotient.commRing (cyclicIdeal τ N e₀ e₁ eτ)
  { toAddCommGroup := r.toAddCommGroup
    mul := r.mul
    mul_assoc := r.mul_assoc
    one := r.one
    one_mul := r.one_mul
    mul_one := r.mul_one
    left_distrib := r.left_distrib
    right_distrib := r.right_distrib
    zero_mul := r.zero_mul
    mul_zero := r.mul_zero
    mul_comm := r.mul_comm
    npow := r.npow
    npow_zero := r.npow_zero
    npow_succ := r.npow_succ
    natCast := r.natCast
    natCast_zero := r.natCast_zero
    natCast_succ := r.natCast_succ
    intCast := r.intCast
    intCast_ofNat := r.intCast_ofNat
    intCast_negSucc := r.intCast_negSucc }

instance instAlgebraCyclicCurve (K : Type*) [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    Algebra K (CyclicCurveRing K τ N e₀ e₁ eτ) :=
  RingHom.toAlgebra
    (((Ideal.Quotient.mk (cyclicIdeal τ N e₀ e₁ eτ)).comp Polynomial.C).comp
      (algebraMap K (PuncturedBaseRing K τ)))

/-- Quotient projection `(PuncturedBaseRing K τ)[Y] →+* CyclicCurveRing K τ N e₀ e₁ eτ`. -/
def mkCyclic {K : Type*} [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    (PuncturedBaseRing K τ)[X] →+* CyclicCurveRing K τ N e₀ e₁ eτ :=
  Ideal.Quotient.mk (cyclicIdeal τ N e₀ e₁ eτ)

theorem mkCyclic_surjective {K : Type*} [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    Function.Surjective (mkCyclic τ N e₀ e₁ eτ) :=
  Ideal.Quotient.mk_surjective

/-- Embedding `PuncturedBaseRing K τ →+* CyclicCurveRing K τ N e₀ e₁ eτ`. -/
def ofPuncturedBase {K : Type*} [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    PuncturedBaseRing K τ →+* CyclicCurveRing K τ N e₀ e₁ eτ :=
  (mkCyclic τ N e₀ e₁ eτ).comp Polynomial.C

@[simp]
theorem ofPuncturedBase_algebraMap {K : Type*} [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) (c : K) :
    ofPuncturedBase τ N e₀ e₁ eτ (algebraMap K (PuncturedBaseRing K τ) c) =
      algebraMap K (CyclicCurveRing K τ N e₀ e₁ eτ) c := rfl

/-- Base coordinate `x ∈ CyclicCurveRing K τ N e₀ e₁ eτ`. -/
def xCyc {K : Type*} [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    CyclicCurveRing K τ N e₀ e₁ eτ :=
  ofPuncturedBase τ N e₀ e₁ eτ (xBase τ)

/-- Fiber coordinate `y ∈ CyclicCurveRing K τ N e₀ e₁ eτ`. -/
def yCyc {K : Type*} [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    CyclicCurveRing K τ N e₀ e₁ eτ :=
  mkCyclic τ N e₀ e₁ eτ X

theorem yCyc_pow {K : Type*} [CommRing K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    (yCyc τ N e₀ e₁ eτ) ^ N =
      ofPuncturedBase τ N e₀ e₁ eτ (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ) := by
  have hz : mkCyclic τ N e₀ e₁ eτ
      ((X : (PuncturedBaseRing K τ)[X]) ^ N - C (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_pow] at hz
  exact sub_eq_zero.mp hz

/-- For `N > 0`, `y` is a unit in `CyclicCurveRing K τ N e₀ e₁ eτ` with inverse `g(x)⁻¹ y^{N-1}`. -/
def yCycUnit {K : Type*} [CommRing K] (τ : K) {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) :
    (CyclicCurveRing K τ N e₀ e₁ eτ)ˣ where
  val := yCyc τ N e₀ e₁ eτ
  inv := ofPuncturedBase τ N e₀ e₁ eτ (↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹ : PuncturedBaseRing K τ) *
    (yCyc τ N e₀ e₁ eτ) ^ (N - 1)
  val_inv := by
    have hpow : yCyc τ N e₀ e₁ eτ * (yCyc τ N e₀ e₁ eτ) ^ (N - 1) = (yCyc τ N e₀ e₁ eτ) ^ N := by
      cases N with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    calc yCyc τ N e₀ e₁ eτ *
          (ofPuncturedBase τ N e₀ e₁ eτ (↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹) * (yCyc τ N e₀ e₁ eτ) ^ (N - 1))
        = ofPuncturedBase τ N e₀ e₁ eτ (↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹) *
          (yCyc τ N e₀ e₁ eτ * (yCyc τ N e₀ e₁ eτ) ^ (N - 1)) := by ring
      _ = ofPuncturedBase τ N e₀ e₁ eτ
          ((↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹ : PuncturedBaseRing K τ) *
            (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ)) := by
          rw [hpow, yCyc_pow, ← map_mul]
      _ = 1 := by rw [Units.inv_mul, map_one]
  inv_val := by
    have hpow : (yCyc τ N e₀ e₁ eτ) ^ (N - 1) * yCyc τ N e₀ e₁ eτ = (yCyc τ N e₀ e₁ eτ) ^ N := by
      cases N with
      | zero => omega
      | succ m => simp [pow_succ]
    calc (ofPuncturedBase τ N e₀ e₁ eτ (↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹) * (yCyc τ N e₀ e₁ eτ) ^ (N - 1)) *
          yCyc τ N e₀ e₁ eτ
        = ofPuncturedBase τ N e₀ e₁ eτ (↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹) *
          ((yCyc τ N e₀ e₁ eτ) ^ (N - 1) * yCyc τ N e₀ e₁ eτ) := by ring
      _ = ofPuncturedBase τ N e₀ e₁ eτ
          ((↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹ : PuncturedBaseRing K τ) *
            (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ)) := by
          rw [hpow, yCyc_pow, ← map_mul]
      _ = 1 := by rw [Units.inv_mul, map_one]

instance instNontrivialPuncturedBase {K : Type*} [Field K] (τ : K) :
    Nontrivial (PuncturedBaseRing K τ) := by
  refine ⟨⟨1, 0, fun h10 => one_ne_zero (ofPolyBase_injective τ ?_)⟩⟩
  simpa using h10

/-- `K`-linear reconstruction `(Fin N → PuncturedBaseRing K τ) →ₗ[K] CyclicCurveRing K τ N e₀ e₁ eτ`
sending `f ↦ ∑_{j : Fin N} f(j) y^j`. -/
def toCyclicCurve {K : Type*} [Field K] (τ : K) (N e₀ e₁ eτ : ℕ) :
    (Fin N → PuncturedBaseRing K τ) →ₗ[K] CyclicCurveRing K τ N e₀ e₁ eτ where
  toFun f := ∑ j : Fin N, ofPuncturedBase τ N e₀ e₁ eτ (f j) * (yCyc τ N e₀ e₁ eτ) ^ j.val
  map_add' f₁ f₂ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    have hrhs : c • (∑ j : Fin N, ofPuncturedBase τ N e₀ e₁ eτ (f j) * (yCyc τ N e₀ e₁ eτ) ^ j.val) =
        ∑ j : Fin N, algebraMap K _ c *
          (ofPuncturedBase τ N e₀ e₁ eτ (f j) * (yCyc τ N e₀ e₁ eτ) ^ j.val) := by
      rw [Algebra.smul_def]
      exact Finset.mul_sum Finset.univ _ _
    rw [hrhs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul, ofPuncturedBase_algebraMap, mul_assoc]

private theorem cyclicDecompEquiv_aux {K : Type*} [Field K] (τ : K) {N : ℕ} (hN : 0 < N)
    (e₀ e₁ eτ : ℕ) :
    ∃ e : CyclicCurveRing K τ N e₀ e₁ eτ ≃ₗ[K] (Fin N → PuncturedBaseRing K τ),
      ∀ f : Fin N → PuncturedBaseRing K τ, e.symm f = toCyclicCurve τ N e₀ e₁ eτ f := by
  let g : PuncturedBaseRing K τ := cyclicRhsUnit τ e₀ e₁ eτ
  let F : (PuncturedBaseRing K τ)[X] := X ^ N - C g
  have hF_monic : F.Monic := Polynomial.monic_X_pow_sub_C g (by omega)
  have hF_natDeg : F.natDegree = N := Polynomial.natDegree_X_pow_sub_C
  have hF_deg : F.degree = (N : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hF_monic.ne_zero, hF_natDeg]
  let remAdd : (PuncturedBaseRing K τ)[X] →+ (Fin N → PuncturedBaseRing K τ) :=
    { toFun := fun P j => (P %ₘ F).coeff j.val
      map_zero' := by ext j; simp
      map_add' := fun P Q => by ext j; simp [Polynomial.add_modByMonic] }
  let descAdd : CyclicCurveRing K τ N e₀ e₁ eτ →+ (Fin N → PuncturedBaseRing K τ) :=
    QuotientAddGroup.lift (cyclicIdeal τ N e₀ e₁ eτ).toAddSubgroup remAdd
      (by
        intro P hP
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hP
        have hm0 : P %ₘ F = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hF_monic).mpr hP
        ext j
        change (P %ₘ F).coeff j.val = 0
        simp [hm0])
  let descLin : CyclicCurveRing K τ N e₀ e₁ eτ →ₗ[K] (Fin N → PuncturedBaseRing K τ) :=
    { toAddHom := descAdd
      map_smul' := fun c x => by
        rcases mkCyclic_surjective τ N e₀ e₁ eτ x with ⟨P, rfl⟩
        have hsmul : c • mkCyclic τ N e₀ e₁ eτ P =
            mkCyclic τ N e₀ e₁ eτ (C (algebraMap K (PuncturedBaseRing K τ) c) * P) := by
          rw [Algebra.smul_def]
          change mkCyclic τ N e₀ e₁ eτ (C (algebraMap K _ c)) * mkCyclic τ N e₀ e₁ eτ P = _
          rw [← map_mul]
        rw [hsmul]
        let cB := algebraMap K (PuncturedBaseRing K τ) c
        have hmod : (C cB * P) %ₘ F = C cB * (P %ₘ F) := by
          have hdiv := Polynomial.modByMonic_add_div P F
          have hlt : (C cB * (P %ₘ F)).degree < F.degree := by
            by_cases hc0 : cB = 0
            · rw [hc0, map_zero, zero_mul, Polynomial.degree_zero, hF_deg]
              exact WithBot.bot_lt_coe N
            · apply lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
              calc Polynomial.degree (C cB) + (P %ₘ F).degree
                  ≤ 0 + (P %ₘ F).degree := add_le_add Polynomial.degree_C_le (le_refl _)
                _ = (P %ₘ F).degree := zero_add _
                _ < F.degree := Polynomial.degree_modByMonic_lt P hF_monic
          have heq : C cB * P = C cB * (P %ₘ F) + F * (C cB * (P /ₘ F)) := by
            conv_lhs => rw [← hdiv]
            ring
          rw [heq, Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_zero_iff_dvd hF_monic).mpr ⟨C cB * (P /ₘ F), rfl⟩,
            add_zero, (Polynomial.modByMonic_eq_self_iff hF_monic).mpr hlt]
        ext j
        change ((C cB * P) %ₘ F).coeff j.val = c • (P %ₘ F).coeff j.val
        rw [hmod, Polynomial.coeff_C_mul, Algebra.smul_def] }
  have hleft : ∀ f : Fin N → PuncturedBaseRing K τ, descLin (toCyclicCurve τ N e₀ e₁ eτ f) = f := by
    intro f
    let Pf : (PuncturedBaseRing K τ)[X] := ∑ j : Fin N, C (f j) * X ^ j.val
    have hmk : toCyclicCurve τ N e₀ e₁ eτ f = mkCyclic τ N e₀ e₁ eτ Pf := by
      unfold toCyclicCurve Pf ofPuncturedBase yCyc
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_pow, RingHom.coe_comp,
        Function.comp_apply]
    rw [hmk]
    have hPf_lt : Pf.degree < F.degree := by
      rw [hF_deg]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
      apply (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr
      intro j _
      apply lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
      calc Polynomial.degree (C (f j)) + Polynomial.degree ((X : (PuncturedBaseRing K τ)[X]) ^ j.val)
          ≤ 0 + (j.val : WithBot ℕ) :=
            add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le j.val)
        _ = (j.val : WithBot ℕ) := zero_add _
        _ < (N : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.isLt
    ext j
    change (Pf %ₘ F).coeff j.val = f j
    rw [(Polynomial.modByMonic_eq_self_iff hF_monic).mpr hPf_lt]
    unfold Pf
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hne : j.val ≠ k.val := fun heq => hkj (Fin.ext heq.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hright : ∀ x : CyclicCurveRing K τ N e₀ e₁ eτ,
      toCyclicCurve τ N e₀ e₁ eτ (descLin x) = x := by
    intro x
    rcases mkCyclic_surjective τ N e₀ e₁ eτ x with ⟨P, rfl⟩
    let r := P %ₘ F
    have hr_lt : r.degree < F.degree := Polynomial.degree_modByMonic_lt P hF_monic
    have hr_eq : r = ∑ j : Fin N, C (r.coeff j.val) * X ^ j.val := by
      apply Polynomial.ext
      intro n
      rw [Polynomial.finsetSum_coeff]
      by_cases hn : n < N
      · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin N)]
        · simp
        · intro j _ hjn
          have hne : n ≠ j.val := fun heq => hjn (Fin.ext heq.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hmem; exact absurd (Finset.mem_univ (⟨n, hn⟩ : Fin N)) hmem
      · rw [Finset.sum_eq_zero]
        · by_cases hr0 : r = 0
          · simp [hr0]
          · have hnd : r.natDegree < N := by
              rw [hF_deg, Polynomial.degree_eq_natDegree hr0] at hr_lt
              exact WithBot.coe_lt_coe.mp hr_lt
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro j _
          have hne : n ≠ j.val := by have := j.isLt; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    have hmk_r : toCyclicCurve τ N e₀ e₁ eτ (descLin (mkCyclic τ N e₀ e₁ eτ P)) =
        mkCyclic τ N e₀ e₁ eτ r := by
      change ∑ j : Fin N, ofPuncturedBase τ N e₀ e₁ eτ (r.coeff j.val) *
          (yCyc τ N e₀ e₁ eτ) ^ j.val = mkCyclic τ N e₀ e₁ eτ r
      conv_rhs => rw [hr_eq]
      unfold ofPuncturedBase yCyc
      simp only [map_sum, map_mul, map_pow, RingHom.coe_comp, Function.comp_apply]
    rw [hmk_r]
    symm
    change Ideal.Quotient.mk (cyclicIdeal τ N e₀ e₁ eτ) P =
      Ideal.Quotient.mk (cyclicIdeal τ N e₀ e₁ eτ) r
    rw [Ideal.Quotient.eq]
    have hdiv := Polynomial.modByMonic_add_div P F
    refine Ideal.mem_span_singleton.mpr ⟨P /ₘ F, ?_⟩
    dsimp [r, F] at hdiv ⊢
    linear_combination -hdiv
  exact ⟨{ toLinearMap := descLin
           invFun := toCyclicCurve τ N e₀ e₁ eτ
           left_inv := hright
           right_inv := hleft }, fun _ => rfl⟩

end

/-- Canonical `K`-linear decomposition
`CyclicCurveRing K τ N e₀ e₁ eτ ≃ₗ[K] (Fin N → PuncturedBaseRing K τ)`. -/
public noncomputable def cyclicDecompEquiv {K : Type*} [Field K] (τ : K) {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) :
    CyclicCurveRing K τ N e₀ e₁ eτ ≃ₗ[K] (Fin N → PuncturedBaseRing K τ) :=
  (cyclicDecompEquiv_aux τ hN e₀ e₁ eτ).choose

@[expose] public noncomputable section

@[simp]
theorem cyclicDecompEquiv_symm {K : Type*} [Field K] (τ : K) {N : ℕ} (hN : 0 < N)
    (e₀ e₁ eτ : ℕ) (f : Fin N → PuncturedBaseRing K τ) :
    (cyclicDecompEquiv τ hN e₀ e₁ eτ).symm f = toCyclicCurve τ N e₀ e₁ eτ f :=
  (cyclicDecompEquiv_aux τ hN e₀ e₁ eτ).choose_spec f

@[simp]
theorem cyclicDecompEquiv_toCyclicCurve {K : Type*} [Field K] (τ : K) {N : ℕ} (hN : 0 < N)
    (e₀ e₁ eτ : ℕ) (f : Fin N → PuncturedBaseRing K τ) :
    cyclicDecompEquiv τ hN e₀ e₁ eτ (toCyclicCurve τ N e₀ e₁ eτ f) = f := by
  rw [← cyclicDecompEquiv_symm τ hN e₀ e₁ eτ f, LinearEquiv.apply_symm_apply]

theorem Kaehler_D_ofPolyBase_cyclic {K : Type*} [Field K] (τ : K) (N e₀ e₁ eτ : ℕ) (p : K[X]) :
    KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ)
        (ofPuncturedBase τ N e₀ e₁ eτ (ofPolyBase τ p)) =
      (ofPuncturedBase τ N e₀ e₁ eτ (ofPolyBase τ (Polynomial.derivative p))) •
        KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ) (xCyc τ N e₀ e₁ eτ) := by
  let S := CyclicCurveRing K τ N e₀ e₁ eτ
  let ιP : K[X] →+* S := (ofPuncturedBase τ N e₀ e₁ eτ).comp (ofPolyBase τ)
  have hιP_C : ∀ c : K, ιP (C c) = algebraMap K S c := fun c => by
    change ofPuncturedBase τ N e₀ e₁ eτ (ofPolyBase τ (algebraMap K K[X] c)) = algebraMap K S c
    rw [← IsScalarTower.algebraMap_apply K K[X] (PuncturedBaseRing K τ) c,
      ofPuncturedBase_algebraMap]
  have hιP_X : ιP X = xCyc τ N e₀ e₁ eτ := rfl
  change KaehlerDifferential.D K S (ιP p) =
    (ιP (Polynomial.derivative p)) • KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add, ← add_smul]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hιP_C, map_pow, hιP_X,
      Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz]
      by_cases hk0 : k = 0
      · subst hk0
        simp [hιP_C]
      · rw [Polynomial.derivative_X_pow]
        have hpow_pred : xCyc τ N e₀ e₁ eτ * (xCyc τ N e₀ e₁ eτ) ^ (k - 1) =
            (xCyc τ N e₀ e₁ eτ) ^ k := by
          cases k with
          | zero => contradiction
          | succ m => simp [pow_succ, mul_comm]
        have h1 : (algebraMap K S c) •
            (((xCyc τ N e₀ e₁ eτ) ^ k) • KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ) +
             (xCyc τ N e₀ e₁ eτ) • KaehlerDifferential.D K S ((xCyc τ N e₀ e₁ eτ) ^ k)) =
            (ιP (C c * (C ((k : K) + 1) * X ^ k))) •
              KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ) := by
          rw [smul_add, smul_comm (algebraMap K S c) (xCyc τ N e₀ e₁ eτ), ih,
            Polynomial.derivative_X_pow]
          simp only [smul_smul, map_mul, map_add, map_pow, map_one, hιP_C, hιP_X, ← add_smul]
          congr 1
          calc algebraMap K S c * (xCyc τ N e₀ e₁ eτ) ^ k +
                xCyc τ N e₀ e₁ eτ * (algebraMap K S c *
                  (algebraMap K S (k : K) * (xCyc τ N e₀ e₁ eτ) ^ (k - 1)))
              = algebraMap K S c * (xCyc τ N e₀ e₁ eτ) ^ k +
                algebraMap K S c * algebraMap K S (k : K) *
                  (xCyc τ N e₀ e₁ eτ * (xCyc τ N e₀ e₁ eτ) ^ (k - 1)) := by ring
            _ = algebraMap K S c *
                  ((algebraMap K S (k : K) + 1) * (xCyc τ N e₀ e₁ eτ) ^ k) := by
                rw [hpow_pred]; ring
        simpa [Nat.cast_add, Nat.cast_one] using h1

theorem Kaehler_D_ofPuncturedBase {K : Type*} [Field K] (τ : K) (N e₀ e₁ eτ : ℕ)
    (z : PuncturedBaseRing K τ) :
    KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ)
        (ofPuncturedBase τ N e₀ e₁ eτ z) =
      (ofPuncturedBase τ N e₀ e₁ eτ (baseXDeriv τ z)) •
        KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ) (xCyc τ N e₀ e₁ eτ) := by
  let S := CyclicCurveRing K τ N e₀ e₁ eτ
  rcases IsLocalization.surj (Submonoid.powers (branchPoly τ)) z with ⟨⟨r, s⟩, hz⟩
  dsimp only [] at hz
  have hchar := baseXDeriv_char τ z r s hz
  let uS : Sˣ := Units.map (ofPuncturedBase τ N e₀ e₁ eτ).toMonoidHom
    (IsLocalization.map_units (PuncturedBaseRing K τ) s).unit
  have huS : (uS : S) = ofPuncturedBase τ N e₀ e₁ eτ (ofPolyBase τ s.1) := rfl
  have hzS := congrArg (KaehlerDifferential.D K S ∘ ofPuncturedBase τ N e₀ e₁ eτ) hz
  dsimp only [Function.comp_apply] at hzS
  rw [map_mul, Derivation.leibniz, Kaehler_D_ofPolyBase_cyclic,
    Kaehler_D_ofPolyBase_cyclic, smul_smul] at hzS
  have hcharS := congrArg (fun w => (ofPuncturedBase τ N e₀ e₁ eτ w) •
    KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ)) hchar
  simp only [map_add, map_mul, add_smul] at hcharS
  have hmul_eq : (uS : S) • KaehlerDifferential.D K S (ofPuncturedBase τ N e₀ e₁ eτ z) =
      (uS : S) • ((ofPuncturedBase τ N e₀ e₁ eτ (baseXDeriv τ z)) •
        KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ)) := by
    rw [huS, smul_smul, mul_comm (ofPuncturedBase τ N e₀ e₁ eτ (ofPolyBase τ s.1))]
    exact (eq_sub_of_add_eq' (hzS.trans hcharS.symm)).trans (add_sub_cancel_right _ _)
  calc KaehlerDifferential.D K S (ofPuncturedBase τ N e₀ e₁ eτ z)
      = ((↑uS⁻¹ : S) * (uS : S)) • KaehlerDifferential.D K S (ofPuncturedBase τ N e₀ e₁ eτ z) := by
        rw [Units.inv_mul, one_smul]
    _ = (↑uS⁻¹ : S) • ((uS : S) • KaehlerDifferential.D K S (ofPuncturedBase τ N e₀ e₁ eτ z)) :=
        mul_smul _ _ _
    _ = (↑uS⁻¹ : S) • ((uS : S) • ((ofPuncturedBase τ N e₀ e₁ eτ (baseXDeriv τ z)) •
        KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ))) := by rw [hmul_eq]
    _ = (ofPuncturedBase τ N e₀ e₁ eτ (baseXDeriv τ z)) •
        KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ) := by
        rw [← mul_smul, Units.inv_mul, one_smul]

theorem Kaehler_D_yCyc {K : Type*} [Field K] [CharZero K] (τ : K) {N : ℕ} (hN : 0 < N)
    (e₀ e₁ eτ : ℕ) :
    KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ) (yCyc τ N e₀ e₁ eτ) =
      (ofPuncturedBase τ N e₀ e₁ eτ
          (algebraMap K (PuncturedBaseRing K τ) (N : K)⁻¹ * cyclicLogDerivX τ e₀ e₁ eτ) *
        yCyc τ N e₀ e₁ eτ) •
        KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ) (xCyc τ N e₀ e₁ eτ) := by
  let S := CyclicCurveRing K τ N e₀ e₁ eτ
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_eq := congrArg (KaehlerDifferential.D K S) (yCyc_pow (K := K) τ N e₀ e₁ eτ)
  rw [(KaehlerDifferential.D K S).leibniz_pow, ← Nat.cast_smul_eq_nsmul S, smul_smul,
    Kaehler_D_ofPuncturedBase, baseXDeriv_cyclicRhsUnit] at hpow_eq
  have hy_prod : yCyc τ N e₀ e₁ eτ * (yCyc τ N e₀ e₁ eτ) ^ (N - 1) =
      ofPuncturedBase τ N e₀ e₁ eτ (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ) := by
    rw [← yCyc_pow]
    cases N with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  let invFactor : S :=
    algebraMap K S (N : K)⁻¹ *
      ofPuncturedBase τ N e₀ e₁ eτ (↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹ : PuncturedBaseRing K τ) *
      yCyc τ N e₀ e₁ eτ
  have hmul := congrArg (invFactor • ·) hpow_eq
  rw [smul_smul, smul_smul] at hmul
  have hlhs : invFactor * ((N : S) * (yCyc τ N e₀ e₁ eτ) ^ (N - 1)) = 1 := by
    have hNS : (N : S) = algebraMap K S (N : K) := (map_natCast (algebraMap K S) N).symm
    calc invFactor * ((N : S) * (yCyc τ N e₀ e₁ eτ) ^ (N - 1))
        = (algebraMap K S (N : K)⁻¹ * algebraMap K S (N : K)) *
          (ofPuncturedBase τ N e₀ e₁ eτ (↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹) *
            (yCyc τ N e₀ e₁ eτ * (yCyc τ N e₀ e₁ eτ) ^ (N - 1))) := by
          dsimp [invFactor]; rw [hNS]; ring
      _ = algebraMap K S ((N : K)⁻¹ * (N : K)) *
          ofPuncturedBase τ N e₀ e₁ eτ
            ((↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹ : PuncturedBaseRing K τ) *
              (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ)) := by
          rw [← map_mul, hy_prod, ← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hN_ne, Units.inv_mul, map_one, map_one, mul_one]
  have hrhs : invFactor *
      ofPuncturedBase τ N e₀ e₁ eτ
        (cyclicLogDerivX τ e₀ e₁ eτ * (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ)) =
      ofPuncturedBase τ N e₀ e₁ eτ
        (algebraMap K (PuncturedBaseRing K τ) (N : K)⁻¹ * cyclicLogDerivX τ e₀ e₁ eτ) *
        yCyc τ N e₀ e₁ eτ := by
    dsimp [invFactor]
    rw [← ofPuncturedBase_algebraMap τ N e₀ e₁ eτ (N : K)⁻¹]
    calc ofPuncturedBase τ N e₀ e₁ eτ (algebraMap K _ (N : K)⁻¹) *
            ofPuncturedBase τ N e₀ e₁ eτ (↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹) * yCyc τ N e₀ e₁ eτ *
            ofPuncturedBase τ N e₀ e₁ eτ (cyclicLogDerivX τ e₀ e₁ eτ * ↑(cyclicRhsUnit τ e₀ e₁ eτ))
        = (ofPuncturedBase τ N e₀ e₁ eτ (algebraMap K _ (N : K)⁻¹) *
            (ofPuncturedBase τ N e₀ e₁ eτ (↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹) *
              ofPuncturedBase τ N e₀ e₁ eτ (cyclicLogDerivX τ e₀ e₁ eτ * ↑(cyclicRhsUnit τ e₀ e₁ eτ)))) *
            yCyc τ N e₀ e₁ eτ := by ring
      _ = ofPuncturedBase τ N e₀ e₁ eτ
            (algebraMap K _ (N : K)⁻¹ *
              ((↑(cyclicRhsUnit τ e₀ e₁ eτ)⁻¹ : PuncturedBaseRing K τ) *
                (cyclicRhsUnit τ e₀ e₁ eτ : PuncturedBaseRing K τ)) *
              cyclicLogDerivX τ e₀ e₁ eτ) * yCyc τ N e₀ e₁ eτ := by
            simp only [← map_mul]; congr 2; ring
      _ = _ := by rw [Units.inv_mul, mul_one]
  rw [hlhs, one_smul, hrhs] at hmul
  exact hmul

/-- The global `K`-derivation `∂_x` on `CyclicCurveRing K τ N e₀ e₁ eτ` dual to `dx`. -/
def cyclicDualDeriv {K : Type*} [Field K] [CharZero K] (τ : K) {N : ℕ} (hN : 0 < N)
    (e₀ e₁ eτ : ℕ) :
    Derivation K (CyclicCurveRing K τ N e₀ e₁ eτ) (CyclicCurveRing K τ N e₀ e₁ eτ) := by
  let hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let lam : PuncturedBaseRing K τ :=
    algebraMap K (PuncturedBaseRing K τ) (N : K)⁻¹ * cyclicLogDerivX τ e₀ e₁ eτ
  let dA : Derivation ℤ (PuncturedBaseRing K τ)[X] (PuncturedBaseRing K τ)[X] :=
    polyTotalDeriv (baseXDeriv τ) (C lam * X)
  let g : PuncturedBaseRing K τ := cyclicRhsUnit τ e₀ e₁ eτ
  have hdA_F : dA ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) =
      C (cyclicLogDerivX τ e₀ e₁ eτ) * ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) := by
    rw [show dA ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) =
      polyCoeffDeriv (baseXDeriv τ) ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) +
        (C lam * X) * Polynomial.derivative ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) from rfl]
    rw [map_sub, polyCoeffDeriv_X_pow, polyCoeffDeriv_C, zero_sub,
      map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    have hbg : baseXDeriv τ g = cyclicLogDerivX τ e₀ e₁ eτ * g :=
      baseXDeriv_cyclicRhsUnit τ e₀ e₁ eτ
    have hNlam : ((N : ℕ) : PuncturedBaseRing K τ) * lam = cyclicLogDerivX τ e₀ e₁ eτ := by
      dsimp [lam]
      have hcast : ((N : ℕ) : PuncturedBaseRing K τ) =
          algebraMap K (PuncturedBaseRing K τ) (N : K) := (map_natCast _ N).symm
      rw [hcast, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hN_ne, map_one, one_mul]
    have hpowN : (X : (PuncturedBaseRing K τ)[X]) ^ (N - 1) * X = X ^ N := by
      cases N with
      | zero => omega
      | succ m => simp [pow_succ]
    have hterm : (C lam * X) *
        (C ((N : ℕ) : PuncturedBaseRing K τ) * (X : (PuncturedBaseRing K τ)[X]) ^ (N - 1)) =
        C (cyclicLogDerivX τ e₀ e₁ eτ) * X ^ N := by
      calc (C lam * X) * (C ((N : ℕ) : PuncturedBaseRing K τ) * X ^ (N - 1))
          = (C ((N : ℕ) : PuncturedBaseRing K τ) * C lam) * (X ^ (N - 1) * X) := by ring
        _ = C (((N : ℕ) : PuncturedBaseRing K τ) * lam) * X ^ N := by rw [← C_mul, hpowN]
        _ = C (cyclicLogDerivX τ e₀ e₁ eτ) * X ^ N := by rw [hNlam]
    rw [hbg, hterm, C_mul]
    ring
  let qAdd : CyclicCurveRing K τ N e₀ e₁ eτ →+ CyclicCurveRing K τ N e₀ e₁ eτ :=
    QuotientAddGroup.lift (cyclicIdeal τ N e₀ e₁ eτ).toAddSubgroup
      ((Ideal.Quotient.mk (cyclicIdeal τ N e₀ e₁ eτ)).toAddMonoidHom.comp dA.toLinearMap.toAddMonoidHom)
      (by
        intro P hP
        change Ideal.Quotient.mk (cyclicIdeal τ N e₀ e₁ eτ) (dA P) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hP
        rcases hP with ⟨Q, rfl⟩
        rw [dA.leibniz, hdA_F, smul_eq_mul, smul_eq_mul]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)) ?_
        have hmul : Q * (C (cyclicLogDerivX τ e₀ e₁ eτ) * (X ^ N - C g)) =
            (X ^ N - C g) * (C (cyclicLogDerivX τ e₀ e₁ eτ) * Q) := by ring
        rw [hmul]
        exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
  let qLin : CyclicCurveRing K τ N e₀ e₁ eτ →ₗ[K] CyclicCurveRing K τ N e₀ e₁ eτ :=
    { toAddHom := qAdd
      map_smul' := fun c x => by
        rcases mkCyclic_surjective τ N e₀ e₁ eτ x with ⟨P, rfl⟩
        let cB := algebraMap K (PuncturedBaseRing K τ) c
        have hsmul : c • mkCyclic τ N e₀ e₁ eτ P = mkCyclic τ N e₀ e₁ eτ (C cB * P) := by
          rw [Algebra.smul_def]
          change mkCyclic τ N e₀ e₁ eτ (C cB) * mkCyclic τ N e₀ e₁ eτ P = _
          rw [← map_mul]
        have hdA_c : dA (C cB) = 0 := by
          simp [dA, cB]
        rw [hsmul]
        change mkCyclic τ N e₀ e₁ eτ (dA (C cB * P)) =
          (RingHom.id K c) • mkCyclic τ N e₀ e₁ eτ (dA P)
        rw [RingHom.id_apply, dA.leibniz, hdA_c, smul_zero, add_zero, smul_eq_mul,
          map_mul, Algebra.smul_def]
        rfl }
  exact
    { toLinearMap := qLin
      map_one_eq_zero' := by
        change mkCyclic τ N e₀ e₁ eτ (dA 1) = 0
        simp
      leibniz' := fun x y => by
        rcases mkCyclic_surjective τ N e₀ e₁ eτ x with ⟨P, rfl⟩
        rcases mkCyclic_surjective τ N e₀ e₁ eτ y with ⟨Q, rfl⟩
        rw [smul_eq_mul, smul_eq_mul]
        change mkCyclic τ N e₀ e₁ eτ (dA (P * Q)) =
          mkCyclic τ N e₀ e₁ eτ P * mkCyclic τ N e₀ e₁ eτ (dA Q) +
          mkCyclic τ N e₀ e₁ eτ Q * mkCyclic τ N e₀ e₁ eτ (dA P)
        rw [dA.leibniz]
        simp only [smul_eq_mul, map_add, map_mul] }

theorem cyclicDualDeriv_ofPuncturedBase {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) (z : PuncturedBaseRing K τ) :
    cyclicDualDeriv τ hN e₀ e₁ eτ (ofPuncturedBase τ N e₀ e₁ eτ z) =
      ofPuncturedBase τ N e₀ e₁ eτ (baseXDeriv τ z) := by
  change mkCyclic τ N e₀ e₁ eτ (polyTotalDeriv (baseXDeriv τ) _ (C z)) = _
  simp [ofPuncturedBase]

theorem cyclicDualDeriv_xCyc {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) :
    cyclicDualDeriv τ hN e₀ e₁ eτ (xCyc τ N e₀ e₁ eτ) = 1 := by
  unfold xCyc
  rw [cyclicDualDeriv_ofPuncturedBase, baseXDeriv_xBase, map_one]

theorem cyclicDualDeriv_yCyc {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) :
    cyclicDualDeriv τ hN e₀ e₁ eτ (yCyc τ N e₀ e₁ eτ) =
      ofPuncturedBase τ N e₀ e₁ eτ
        (algebraMap K (PuncturedBaseRing K τ) (N : K)⁻¹ * cyclicLogDerivX τ e₀ e₁ eτ) *
        yCyc τ N e₀ e₁ eτ := by
  change mkCyclic τ N e₀ e₁ eτ (polyTotalDeriv (baseXDeriv τ) (C _ * X) X) = _
  simp [ofPuncturedBase, yCyc]

/-- Global `S_cyc`-linear trivialization
`Ω[CyclicCurveRing K τ N e₀ e₁ eτ ⁄ K] ≃ₗ[S_cyc] S_cyc` sending `dx = D K S_cyc xCyc ↦ 1`. -/
def cyclicKaehlerEquiv {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) :
    Ω[CyclicCurveRing K τ N e₀ e₁ eτ ⁄ K] ≃ₗ[CyclicCurveRing K τ N e₀ e₁ eτ]
      CyclicCurveRing K τ N e₀ e₁ eτ := by
  let S := CyclicCurveRing K τ N e₀ e₁ eτ
  let dx : Ω[S ⁄ K] := KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ)
  let ι : Ω[S ⁄ K] →ₗ[S] S := Derivation.liftKaehlerDifferential (cyclicDualDeriv τ hN e₀ e₁ eτ)
  let φ : S →ₗ[S] Ω[S ⁄ K] :=
    { toFun := fun s => s • dx
      map_add' := fun x y => add_smul x y dx
      map_smul' := fun r s => by simp [smul_smul] }
  have hι_D : ∀ s : S, ι (KaehlerDifferential.D K S s) = cyclicDualDeriv τ hN e₀ e₁ eτ s :=
    Derivation.liftKaehlerDifferential_comp_D (cyclicDualDeriv τ hN e₀ e₁ eτ)
  have hι_dx : ι dx = 1 := by
    dsimp [dx]
    rw [hι_D, cyclicDualDeriv_xCyc]
  have hleft : ∀ s : S, ι (φ s) = s := by
    intro s
    change ι (s • dx) = s
    rw [map_smul, hι_dx, smul_eq_mul, mul_one]
  have hright_y_pow : ∀ n : ℕ,
      (cyclicDualDeriv τ hN e₀ e₁ eτ ((yCyc τ N e₀ e₁ eτ) ^ n)) • dx =
        KaehlerDifferential.D K S ((yCyc τ N e₀ e₁ eτ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, Derivation.leibniz,
        add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul, ih,
        cyclicDualDeriv_yCyc, Kaehler_D_yCyc τ hN e₀ e₁ eτ]
  have hright_D : ∀ s : S, φ (ι (KaehlerDifferential.D K S s)) = KaehlerDifferential.D K S s := by
    intro s
    rw [← (cyclicDecompEquiv τ hN e₀ e₁ eτ).symm_apply_apply s, cyclicDecompEquiv_symm]
    let f := cyclicDecompEquiv τ hN e₀ e₁ eτ s
    change (ι (KaehlerDifferential.D K S (toCyclicCurve τ N e₀ e₁ eτ f))) • dx =
      KaehlerDifferential.D K S (toCyclicCurve τ N e₀ e₁ eτ f)
    unfold toCyclicCurve
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hι_D, Derivation.leibniz, Derivation.leibniz,
      add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul,
      cyclicDualDeriv_ofPuncturedBase, hright_y_pow j.val,
      Kaehler_D_ofPuncturedBase]
  have hright : ∀ ω : Ω[S ⁄ K], φ (ι ω) = ω := by
    intro ω
    have htop : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D K S)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ htop
    · rintro _ ⟨s, rfl⟩; exact hright_D s
    · simp
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
    · intro s x _ hx; rw [map_smul, map_smul, hx]
  exact { toLinearMap := ι
          invFun := φ
          left_inv := hright
          right_inv := hleft }

@[simp]
theorem cyclicKaehlerEquiv_symm_one {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) :
    (cyclicKaehlerEquiv τ hN e₀ e₁ eτ).symm 1 =
      KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ) (xCyc τ N e₀ e₁ eτ) := by
  change (1 : CyclicCurveRing K τ N e₀ e₁ eτ) •
    KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ) (xCyc τ N e₀ e₁ eτ) = _
  exact one_smul _ _

@[simp]
theorem cyclicKaehlerEquiv_dx {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) :
    cyclicKaehlerEquiv τ hN e₀ e₁ eτ
      (KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ) (xCyc τ N e₀ e₁ eτ)) = 1 := by
  rw [← cyclicKaehlerEquiv_symm_one τ hN e₀ e₁ eτ, LinearEquiv.apply_symm_apply]

theorem cyclicKaehlerEquiv_D {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) (s : CyclicCurveRing K τ N e₀ e₁ eτ) :
    cyclicKaehlerEquiv τ hN e₀ e₁ eτ
      (KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ) s) =
      cyclicDualDeriv τ hN e₀ e₁ eτ s :=
  Derivation.liftKaehlerDifferential_comp_D (cyclicDualDeriv τ hN e₀ e₁ eτ) s

/-! ## 3. Katz–Oda Gauss–Manin Connection & Horizontal `μ_N`-Character Direct Summands -/

/-- Lifted `τ`-derivation `δ_τ` on `CyclicCurveRing K τ N e₀ e₁ eτ` extending `dK : Derivation ℤ K K`
with `δ_τ(x) = 0` and `δ_τ(y) = -(eτ dK(τ) / (N (x - τ))) y`. -/
def cyclicTauDerivLift {K : Type*} [Field K] [CharZero K] (dK : Derivation ℤ K K) (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) :
    { δ : Derivation ℤ (CyclicCurveRing K τ N e₀ e₁ eτ) (CyclicCurveRing K τ N e₀ e₁ eτ) //
      IsDerivationLift dK δ ∧
      (∀ z : PuncturedBaseRing K τ,
        δ (ofPuncturedBase τ N e₀ e₁ eτ z) =
          ofPuncturedBase τ N e₀ e₁ eτ (baseTauDeriv dK τ z)) ∧
      δ (yCyc τ N e₀ e₁ eτ) =
        ofPuncturedBase τ N e₀ e₁ eτ
          (-(algebraMap K (PuncturedBaseRing K τ) ((eτ : K) * dK τ / (N : K))) *
            (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ)) *
          yCyc τ N e₀ e₁ eτ } := by
  let hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let lam : PuncturedBaseRing K τ :=
    -(algebraMap K (PuncturedBaseRing K τ) ((eτ : K) * dK τ / (N : K))) *
      (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ)
  let dB : Derivation ℤ (PuncturedBaseRing K τ)[X] (PuncturedBaseRing K τ)[X] :=
    polyTotalDeriv (baseTauDeriv dK τ) (C lam * X)
  let g : PuncturedBaseRing K τ := cyclicRhsUnit τ e₀ e₁ eτ
  let mu : PuncturedBaseRing K τ :=
    -(eτ : PuncturedBaseRing K τ) * algebraMap K _ (dK τ) *
      (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ)
  have hdB_F : dB ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) =
      C mu * ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) := by
    rw [show dB ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) =
      polyCoeffDeriv (baseTauDeriv dK τ) ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) +
        (C lam * X) * Polynomial.derivative ((X : (PuncturedBaseRing K τ)[X]) ^ N - C g) from rfl]
    rw [map_sub, polyCoeffDeriv_X_pow, polyCoeffDeriv_C, zero_sub,
      map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    have hbg : baseTauDeriv dK τ g = mu * g := baseTauDeriv_cyclicRhsUnit dK τ e₀ e₁ eτ
    have hNlam : ((N : ℕ) : PuncturedBaseRing K τ) * lam = mu := by
      dsimp [lam, mu]
      have hcastN : ((N : ℕ) : PuncturedBaseRing K τ) =
          algebraMap K (PuncturedBaseRing K τ) (N : K) := (map_natCast _ N).symm
      have hcastE : ((eτ : ℕ) : PuncturedBaseRing K τ) =
          algebraMap K (PuncturedBaseRing K τ) (eτ : K) := (map_natCast _ eτ).symm
      rw [hcastN, hcastE]
      have hscalar : algebraMap K (PuncturedBaseRing K τ) (N : K) *
          algebraMap K (PuncturedBaseRing K τ) ((eτ : K) * dK τ / (N : K)) =
          algebraMap K (PuncturedBaseRing K τ) (eτ : K) *
            algebraMap K (PuncturedBaseRing K τ) (dK τ) := by
        rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hN_ne]
      calc algebraMap K (PuncturedBaseRing K τ) (N : K) *
            (-(algebraMap K _ ((eτ : K) * dK τ / (N : K))) * ↑(unitXSubTau τ)⁻¹)
          = -(algebraMap K _ (N : K) * algebraMap K _ ((eτ : K) * dK τ / (N : K))) *
            ↑(unitXSubTau τ)⁻¹ := by ring
        _ = _ := by rw [hscalar]; ring
    have hpowN : (X : (PuncturedBaseRing K τ)[X]) ^ (N - 1) * X = X ^ N := by
      cases N with
      | zero => omega
      | succ m => simp [pow_succ]
    have hterm : (C lam * X) *
        (C ((N : ℕ) : PuncturedBaseRing K τ) * (X : (PuncturedBaseRing K τ)[X]) ^ (N - 1)) =
        C mu * X ^ N := by
      calc (C lam * X) * (C ((N : ℕ) : PuncturedBaseRing K τ) * X ^ (N - 1))
          = (C ((N : ℕ) : PuncturedBaseRing K τ) * C lam) * (X ^ (N - 1) * X) := by ring
        _ = C (((N : ℕ) : PuncturedBaseRing K τ) * lam) * X ^ N := by rw [← C_mul, hpowN]
        _ = C mu * X ^ N := by rw [hNlam]
    rw [hbg, hterm, C_mul]
    ring
  let qAdd : CyclicCurveRing K τ N e₀ e₁ eτ →+ CyclicCurveRing K τ N e₀ e₁ eτ :=
    QuotientAddGroup.lift (cyclicIdeal τ N e₀ e₁ eτ).toAddSubgroup
      ((Ideal.Quotient.mk (cyclicIdeal τ N e₀ e₁ eτ)).toAddMonoidHom.comp dB.toLinearMap.toAddMonoidHom)
      (by
        intro P hP
        change Ideal.Quotient.mk (cyclicIdeal τ N e₀ e₁ eτ) (dB P) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hP
        rcases hP with ⟨Q, rfl⟩
        rw [dB.leibniz, hdB_F, smul_eq_mul, smul_eq_mul]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)) ?_
        have hmul : Q * (C mu * (X ^ N - C g)) = (X ^ N - C g) * (C mu * Q) := by ring
        rw [hmul]
        exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
  let δ : Derivation ℤ (CyclicCurveRing K τ N e₀ e₁ eτ) (CyclicCurveRing K τ N e₀ e₁ eτ) :=
    Derivation.mk' qAdd.toIntLinearMap fun x y => by
      rcases mkCyclic_surjective τ N e₀ e₁ eτ x with ⟨P, rfl⟩
      rcases mkCyclic_surjective τ N e₀ e₁ eτ y with ⟨Q, rfl⟩
      simp only [smul_eq_mul]
      change mkCyclic τ N e₀ e₁ eτ (dB (P * Q)) =
        mkCyclic τ N e₀ e₁ eτ P * mkCyclic τ N e₀ e₁ eτ (dB Q) +
        mkCyclic τ N e₀ e₁ eτ Q * mkCyclic τ N e₀ e₁ eτ (dB P)
      rw [dB.leibniz]
      simp only [smul_eq_mul, map_add, map_mul]
  have hbase : ∀ z : PuncturedBaseRing K τ,
      δ (ofPuncturedBase τ N e₀ e₁ eτ z) = ofPuncturedBase τ N e₀ e₁ eτ (baseTauDeriv dK τ z) := by
    intro z
    change mkCyclic τ N e₀ e₁ eτ (dB (C z)) = _
    simp [dB, ofPuncturedBase]
  refine ⟨δ, ⟨?_⟩, hbase, ?_⟩
  · intro c
    rw [← ofPuncturedBase_algebraMap τ N e₀ e₁ eτ c,
      ← ofPuncturedBase_algebraMap τ N e₀ e₁ eτ (dK c),
      hbase, baseTauDeriv_algebraMap]
  · change mkCyclic τ N e₀ e₁ eτ (dB X) = _
    simp [dB, lam, ofPuncturedBase, yCyc]

/-- Intrinsic Katz–Oda Gauss–Manin connection on `AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ)`. -/
def cyclicGMConnection {K : Type*} [Field K] [CharZero K] (dK : Derivation ℤ K K) (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) :
    AlgebraicConnection K dK (AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ)) :=
  let liftPkg := cyclicTauDerivLift dK τ hN e₀ e₁ eτ
  let liePkg := mkCurveLieDerivative (cyclicKaehlerEquiv τ hN e₀ e₁ eτ) dK liftPkg.1 liftPkg.2.1
  katzOdaConnectionOfLieDeriv dK liftPkg.1 liftPkg.2.1 liePkg.1 liePkg.2

theorem cyclicGMConnection_apply_smul_dx {K : Type*} [Field K] [CharZero K]
    (dK : Derivation ℤ K K) (τ : K) {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ)
    (s : CyclicCurveRing K τ N e₀ e₁ eτ) :
    (cyclicGMConnection dK τ hN e₀ e₁ eτ).nabla
        (deRhamClass (s • KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ)
          (xCyc τ N e₀ e₁ eτ))) =
      deRhamClass (((cyclicTauDerivLift dK τ hN e₀ e₁ eτ).1 s) •
        KaehlerDifferential.D K (CyclicCurveRing K τ N e₀ e₁ eτ) (xCyc τ N e₀ e₁ eτ)) := by
  let S := CyclicCurveRing K τ N e₀ e₁ eτ
  let liftPkg := cyclicTauDerivLift dK τ hN e₀ e₁ eτ
  let δ := liftPkg.1
  have hδ_lift : IsDerivationLift dK δ := liftPkg.2.1
  have hδ_base := liftPkg.2.2.1
  let liePkg := mkCurveLieDerivative (cyclicKaehlerEquiv τ hN e₀ e₁ eτ) dK δ hδ_lift
  let L := liePkg.1
  have hL : IsKaehlerLieDerivative (K := K) δ L := liePkg.2
  change deRhamClass (L (s • KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ))) = _
  rw [hL.leibniz_smul, hL.map_D]
  have hδx : δ (xCyc τ N e₀ e₁ eτ) = 0 := by
    unfold xCyc
    rw [hδ_base, baseTauDeriv_xBase, map_zero]
  rw [hδx, map_zero, smul_zero, add_zero]

/-- Twisted `x`-differential operator
`D_{α,β,γ}(f) = ∂_x f - (α/x + β/(x-1) + γ/(x-τ)) f` on `PuncturedBaseRing K τ`. -/
def twistedExactOp {K : Type*} [Field K] (τ α β γ : K) :
    PuncturedBaseRing K τ →ₗ[K] PuncturedBaseRing K τ where
  toFun f := baseXDeriv τ f -
    (algebraMap K _ α * ↑(unitX τ)⁻¹ +
     algebraMap K _ β * ↑(unitXSubOne τ)⁻¹ +
     algebraMap K _ γ * ↑(unitXSubTau τ)⁻¹) * f
  map_add' f₁ f₂ := by
    rw [map_add]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
      Derivation.leibniz, baseXDeriv_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring

/-- Twisted exact submodule `im(D_{α,β,γ}) ⊆ PuncturedBaseRing K τ`. -/
def TwistedExactSubmodule {K : Type*} [Field K] (τ α β γ : K) :
    Submodule K (PuncturedBaseRing K τ) :=
  LinearMap.range (twistedExactOp τ α β γ)

/-- Rank-2 twisted algebraic de Rham group `PuncturedBaseRing K τ ⧸ im(D_{α,β,γ})`. -/
abbrev TwistedDeRhamH1 {K : Type*} [Field K] (τ α β γ : K) : Type _ :=
  PuncturedBaseRing K τ ⧸ TwistedExactSubmodule τ α β γ

/-- Twisted `τ`-connection operator `∇_τ(f) = ∂_τ f + (γ dK(τ) / (x - τ)) f` on `PuncturedBaseRing K τ`. -/
def twistedNablaFun {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ γ : K)
    (f : PuncturedBaseRing K τ) : PuncturedBaseRing K τ :=
  baseTauDeriv dK τ f +
    algebraMap K _ (γ * dK τ) * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * f

theorem twistedNablaFun_comm_exact {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ α β γ : K)
    (hα : dK α = 0) (hβ : dK β = 0) (hγ : dK γ = 0)
    (f : PuncturedBaseRing K τ) :
    twistedNablaFun dK τ γ (twistedExactOp τ α β γ f) =
      twistedExactOp τ α β γ (twistedNablaFun dK τ γ f) := by
  have hcomm_deriv : ∀ z : PuncturedBaseRing K τ,
      baseTauDeriv dK τ (baseXDeriv τ z) = baseXDeriv τ (baseTauDeriv dK τ z) := by
    intro z
    have hpoly : ∀ p : K[X],
        polyCoeffDeriv dK (Polynomial.derivative p) =
          Polynomial.derivative (polyCoeffDeriv dK p) := by
      intro p
      ext k
      simp only [coeff_polyCoeffDeriv, Polynomial.coeff_derivative]
      have hk1 : dK ((k : K) + 1) = 0 := by
        rw [map_add, dK.map_natCast, dK.map_one_eq_zero, add_zero]
      rw [dK.leibniz, hk1]
      simp [smul_eq_mul, mul_comm]
    rcases IsLocalization.surj (Submonoid.powers (branchPoly τ)) z with ⟨⟨r, s⟩, hz⟩
    dsimp only [] at hz
    have hcx := baseXDeriv_char τ z r s hz
    have hct := baseTauDeriv_char dK τ z r s hz
    have h1 := congrArg (baseTauDeriv dK τ) hcx
    simp only [map_add, Derivation.leibniz, smul_eq_mul, baseTauDeriv_ofPolyBase, hpoly] at h1
    have h2 := congrArg (baseXDeriv τ) hct
    simp only [map_add, Derivation.leibniz, smul_eq_mul, baseXDeriv_ofPolyBase] at h2
    have hsub : (baseTauDeriv dK τ (baseXDeriv τ z) - baseXDeriv τ (baseTauDeriv dK τ z)) *
        ofPolyBase τ s.1 = 0 := by
      linear_combination h1 - h2
    have hcancel : baseTauDeriv dK τ (baseXDeriv τ z) - baseXDeriv τ (baseTauDeriv dK τ z) = 0 :=
      (IsLocalization.map_units (PuncturedBaseRing K τ) s).mul_right_cancel (by simpa using hsub)
    exact sub_eq_zero.mp hcancel
  have hx_inv_t : baseTauDeriv dK τ (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) = 0 := by
    simpa using derivation_unit_zpow (baseTauDeriv dK τ) (unitX τ) 0 (baseTauDeriv_unitX dK τ) (-1)
  have h1_inv_t : baseTauDeriv dK τ (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) = 0 := by
    simpa using derivation_unit_zpow (baseTauDeriv dK τ) (unitXSubOne τ) 0
      (baseTauDeriv_unitXSubOne dK τ) (-1)
  have htau_inv_t : baseTauDeriv dK τ (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) =
      algebraMap K _ (dK τ) * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) *
        (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) := by
    have h := derivation_unit_zpow (baseTauDeriv dK τ) (unitXSubTau τ) _
      (baseTauDeriv_unitXSubTau dK τ) (-1)
    simp only [zpow_neg, zpow_one, Int.cast_neg, Int.cast_one] at h
    rw [h]; ring
  have htau_inv_x : baseXDeriv τ (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) =
      -(↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) *
        (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) := by
    have h := derivation_unit_zpow (baseXDeriv τ) (unitXSubTau τ) _
      (baseXDeriv_unitXSubTau τ) (-1)
    simp only [zpow_neg, zpow_one, Int.cast_neg, Int.cast_one] at h
    rw [h]; ring
  unfold twistedNablaFun twistedExactOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_add,
    Derivation.leibniz, smul_eq_mul, hcomm_deriv f, baseTauDeriv_algebraMap, baseXDeriv_algebraMap,
    hx_inv_t, h1_inv_t, htau_inv_t, htau_inv_x, map_mul, hα, hβ, hγ, map_zero]
  ring

/-- Induced algebraic connection on `TwistedDeRhamH1 τ α β γ` for horizontal weights. -/
def twistedGMConnection {K : Type*} [Field K] (dK : Derivation ℤ K K) (τ α β γ : K)
    (hα : dK α = 0) (hβ : dK β = 0) (hγ : dK γ = 0) :
    AlgebraicConnection K dK (TwistedDeRhamH1 τ α β γ) := by
  let rawAdd : PuncturedBaseRing K τ →+ TwistedDeRhamH1 τ α β γ :=
    { toFun := fun f => Submodule.Quotient.mk (twistedNablaFun dK τ γ f)
      map_zero' := by
        change Submodule.Quotient.mk (twistedNablaFun dK τ γ 0) = 0
        unfold twistedNablaFun
        simp
      map_add' := fun f₁ f₂ => by
        change Submodule.Quotient.mk (twistedNablaFun dK τ γ (f₁ + f₂)) =
          Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1
        unfold twistedNablaFun
        rw [map_add]
        ring }
  let nabla : TwistedDeRhamH1 τ α β γ →+ TwistedDeRhamH1 τ α β γ :=
    QuotientAddGroup.lift (TwistedExactSubmodule τ α β γ).toAddSubgroup rawAdd
      (by
        rintro _ ⟨g, rfl⟩
        change Submodule.Quotient.mk (twistedNablaFun dK τ γ (twistedExactOp τ α β γ g)) = 0
        rw [twistedNablaFun_comm_exact dK τ α β γ hα hβ hγ, Submodule.Quotient.mk_eq_zero]
        exact ⟨twistedNablaFun dK τ γ g, rfl⟩)
  exact
    { nabla := nabla
      leibniz := fun c η => by
        rcases Submodule.Quotient.mk_surjective (TwistedExactSubmodule τ α β γ) η with ⟨f, rfl⟩
        have hc : c • (Submodule.Quotient.mk f : TwistedDeRhamH1 τ α β γ) =
            Submodule.Quotient.mk (algebraMap K _ c * f) := by
          rw [← Submodule.Quotient.mk_smul, Algebra.smul_def]
        rw [hc]
        change Submodule.Quotient.mk (twistedNablaFun dK τ γ (algebraMap K _ c * f)) =
          (dK c) • Submodule.Quotient.mk f + c • Submodule.Quotient.mk (twistedNablaFun dK τ γ f)
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_add, Algebra.smul_def, Algebra.smul_def]
        congr 1
        unfold twistedNablaFun
        rw [Derivation.leibniz, baseTauDeriv_algebraMap]
        simp only [smul_eq_mul]
        ring }

/-- Fractional monodromy weight `((e * i) mod N) / N ∈ K`. -/
def cyclicWeight (K : Type*) [Field K] (N e i : ℕ) : K :=
  (((e * i) % N : ℕ) : K) / (N : K)

theorem deriv_cyclicWeight {K : Type*} [Field K] (dK : Derivation ℤ K K) (N e i : ℕ) :
    dK (cyclicWeight K N e i) = 0 := by
  unfold cyclicWeight
  rw [Derivation.leibniz_div, dK.map_natCast, dK.map_natCast]
  simp

theorem cyclicWeight_add_nat_ne_zero {K : Type*} [Field K] [CharZero K]
    {N : ℕ} (hN : 0 < N) {e i : ℕ} (hpos : 0 < (e * i) % N) (n : ℕ) :
    cyclicWeight K N e i + (n : K) ≠ 0 := by
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro h0
  have hmul : (cyclicWeight K N e i + (n : K)) * (N : K) = 0 := by rw [h0, zero_mul]
  unfold cyclicWeight at hmul
  rw [add_mul, div_mul_cancel₀ _ hN_ne] at hmul
  have hcast : ((((e * i) % N + n * N : ℕ) : K)) = 0 := by
    push_cast
    exact hmul
  have hnat : (e * i) % N + n * N = 0 := Nat.cast_eq_zero.mp hcast
  omega

theorem cyclicWeight_sum_nondeg {K : Type*} [Field K] [CharZero K]
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ i n : ℕ) :
    (n : K) + 3 - cyclicWeight K N e₀ i - cyclicWeight K N e₁ i -
      cyclicWeight K N eτ i ≠ 0 := by
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro h0
  have hmul : ((n : K) + 3 - cyclicWeight K N e₀ i - cyclicWeight K N e₁ i -
      cyclicWeight K N eτ i) * (N : K) = 0 := by rw [h0, zero_mul]
  unfold cyclicWeight at hmul
  have hexp : (((n + 3) * N : ℕ) : K) =
      (((e₀ * i) % N + (e₁ * i) % N + (eτ * i) % N : ℕ) : K) := by
    push_cast
    have hm : ((n : K) + 3) * (N : K) - (((e₀ * i) % N : ℕ) : K) -
        (((e₁ * i) % N : ℕ) : K) - (((eτ * i) % N : ℕ) : K) = 0 := by
      simpa only [sub_mul, div_mul_cancel₀ _ hN_ne] using hmul
    linear_combination hm
  have hnat : (n + 3) * N = (e₀ * i) % N + (e₁ * i) % N + (eτ * i) % N :=
    Nat.cast_inj.mp hexp
  have h0_lt : (e₀ * i) % N < N := Nat.mod_lt _ hN
  have h1_lt : (e₁ * i) % N < N := Nat.mod_lt _ hN
  have ht_lt : (eτ * i) % N < N := Nat.mod_lt _ hN
  have hn3 : 3 * N ≤ (n + 3) * N := Nat.mul_le_mul_right N (by omega)
  omega

/-- Integer base-factor exponent `⌊(e * i) / N⌋ - e ∈ ℤ` normalizing `y^{N - i}` to `y^{-i}`. -/
def cyclicExp (N e i : ℕ) : ℤ :=
  (((e * i) / N : ℕ) : ℤ) - (e : ℤ)

private theorem cyclicExp_add_weight_eq {K : Type*} [Field K] [CharZero K]
    {N : ℕ} (hN : 0 < N) (e : ℕ) {i : ℕ} (hi : i ≤ N) :
    ((cyclicExp N e i : ℤ) : K) + ((N - i : ℕ) : K) * (e : K) * (N : K)⁻¹ =
      -cyclicWeight K N e i := by
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : (cyclicExp N e i) * (N : ℤ) + ((N - i : ℕ) : ℤ) * (e : ℤ) =
      -(((e * i) % N : ℕ) : ℤ) := by
    unfold cyclicExp
    have hdiv := Nat.div_add_mod (e * i) N
    have hsub : (N - i) * e + e * i = N * e := by
      calc (N - i) * e + e * i = ((N - i) + i) * e := by ring
        _ = N * e := by rw [Nat.sub_add_cancel hi]
    have hdivZ : (N : ℤ) * (((e * i) / N : ℕ) : ℤ) + (((e * i) % N : ℕ) : ℤ) =
        (e : ℤ) * (i : ℤ) := by exact_mod_cast hdiv
    have hsubZ : ((N - i : ℕ) : ℤ) * (e : ℤ) + (e : ℤ) * (i : ℤ) =
        (N : ℤ) * (e : ℤ) := by exact_mod_cast hsub
    linarith
  have hK : ((cyclicExp N e i : ℤ) : K) * (N : K) + ((N - i : ℕ) : K) * (e : K) =
      -(((e * i) % N : ℕ) : K) := by
    exact_mod_cast hint
  unfold cyclicWeight
  calc ((cyclicExp N e i : ℤ) : K) + ((N - i : ℕ) : K) * (e : K) * (N : K)⁻¹
      = (((cyclicExp N e i : ℤ) : K) * (N : K) + ((N - i : ℕ) : K) * (e : K)) / (N : K) := by
        rw [add_div, mul_div_cancel_right₀ _ hN_ne, div_eq_mul_inv]
    _ = -((((e * i) % N : ℕ) : K) / (N : K)) := by rw [hK, neg_div]

/-- Base unit `u_i = x^{q₀} (x - 1)^{q₁} (x - τ)^{qτ} ∈ (PuncturedBaseRing K τ)ˣ` for character `i`. -/
def cyclicCharBaseUnit {K : Type*} [CommRing K] (τ : K) (N e₀ e₁ eτ i : ℕ) :
    (PuncturedBaseRing K τ)ˣ :=
  (unitX τ) ^ (cyclicExp N e₀ i) *
    (unitXSubOne τ) ^ (cyclicExp N e₁ i) *
    (unitXSubTau τ) ^ (cyclicExp N eτ i)

private theorem baseXDeriv_cyclicCharBaseUnit {K : Type*} [Field K] (τ : K) (N e₀ e₁ eτ i : ℕ) :
    baseXDeriv τ (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ) =
      ((cyclicExp N e₀ i : PuncturedBaseRing K τ) * ↑(unitX τ)⁻¹ +
       (cyclicExp N e₁ i : PuncturedBaseRing K τ) * ↑(unitXSubOne τ)⁻¹ +
       (cyclicExp N eτ i : PuncturedBaseRing K τ) * ↑(unitXSubTau τ)⁻¹) *
        (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ) := by
  have hx := derivation_unit_zpow (baseXDeriv τ) (unitX τ) _ (baseXDeriv_unitX τ) (cyclicExp N e₀ i)
  have h1 := derivation_unit_zpow (baseXDeriv τ) (unitXSubOne τ) _ (baseXDeriv_unitXSubOne τ)
    (cyclicExp N e₁ i)
  have ht := derivation_unit_zpow (baseXDeriv τ) (unitXSubTau τ) _ (baseXDeriv_unitXSubTau τ)
    (cyclicExp N eτ i)
  change baseXDeriv τ (((↑((unitX τ) ^ (cyclicExp N e₀ i)) : PuncturedBaseRing K τ) *
      (↑((unitXSubOne τ) ^ (cyclicExp N e₁ i)) : PuncturedBaseRing K τ)) *
      (↑((unitXSubTau τ) ^ (cyclicExp N eτ i)) : PuncturedBaseRing K τ)) = _ *
    (((↑((unitX τ) ^ (cyclicExp N e₀ i)) : PuncturedBaseRing K τ) *
      (↑((unitXSubOne τ) ^ (cyclicExp N e₁ i)) : PuncturedBaseRing K τ)) *
      (↑((unitXSubTau τ) ^ (cyclicExp N eτ i)) : PuncturedBaseRing K τ))
  rw [Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul, hx, h1, ht]
  ring

private theorem baseTauDeriv_cyclicCharBaseUnit {K : Type*} [Field K] (dK : Derivation ℤ K K)
    (τ : K) (N e₀ e₁ eτ i : ℕ) :
    baseTauDeriv dK τ (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ) =
      (-(cyclicExp N eτ i : PuncturedBaseRing K τ) * algebraMap K _ (dK τ) * ↑(unitXSubTau τ)⁻¹) *
        (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ) := by
  have hx := derivation_unit_zpow (baseTauDeriv dK τ) (unitX τ) 0
    (baseTauDeriv_unitX dK τ) (cyclicExp N e₀ i)
  have h1 := derivation_unit_zpow (baseTauDeriv dK τ) (unitXSubOne τ) 0
    (baseTauDeriv_unitXSubOne dK τ) (cyclicExp N e₁ i)
  have ht := derivation_unit_zpow (baseTauDeriv dK τ) (unitXSubTau τ) _
    (baseTauDeriv_unitXSubTau dK τ) (cyclicExp N eτ i)
  simp only [mul_zero, zero_mul] at hx h1 ht
  change baseTauDeriv dK τ (((↑((unitX τ) ^ (cyclicExp N e₀ i)) : PuncturedBaseRing K τ) *
      (↑((unitXSubOne τ) ^ (cyclicExp N e₁ i)) : PuncturedBaseRing K τ)) *
      (↑((unitXSubTau τ) ^ (cyclicExp N eτ i)) : PuncturedBaseRing K τ)) = _ *
    (((↑((unitX τ) ^ (cyclicExp N e₀ i)) : PuncturedBaseRing K τ) *
      (↑((unitXSubOne τ) ^ (cyclicExp N e₁ i)) : PuncturedBaseRing K τ)) *
      (↑((unitXSubTau τ) ^ (cyclicExp N eτ i)) : PuncturedBaseRing K τ))
  rw [Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul, hx, h1, ht]
  ring

private theorem cyclicDualDeriv_single_term {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) (j : Fin N) (f : PuncturedBaseRing K τ) :
    cyclicDualDeriv τ hN e₀ e₁ eτ
        (ofPuncturedBase τ N e₀ e₁ eτ f * (yCyc τ N e₀ e₁ eτ) ^ j.val) =
      ofPuncturedBase τ N e₀ e₁ eτ
        (baseXDeriv τ f +
          algebraMap K _ ((j.val : K) * (N : K)⁻¹) * cyclicLogDerivX τ e₀ e₁ eτ * f) *
        (yCyc τ N e₀ e₁ eτ) ^ j.val := by
  have hy_pow : ∀ m : ℕ,
      cyclicDualDeriv τ hN e₀ e₁ eτ ((yCyc τ N e₀ e₁ eτ) ^ m) =
        ofPuncturedBase τ N e₀ e₁ eτ
          (algebraMap K _ ((m : K) * (N : K)⁻¹) * cyclicLogDerivX τ e₀ e₁ eτ) *
          (yCyc τ N e₀ e₁ eτ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, cyclicDualDeriv_yCyc]
      push_cast
      simp only [add_mul, one_mul, map_add, map_mul]
      ring
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, cyclicDualDeriv_ofPuncturedBase,
    hy_pow j.val]
  simp only [map_add, map_mul]
  ring

private theorem cyclicTauDeriv_single_term {K : Type*} [Field K] [CharZero K]
    (dK : Derivation ℤ K K) (τ : K) {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ)
    (j : Fin N) (f : PuncturedBaseRing K τ) :
    (cyclicTauDerivLift dK τ hN e₀ e₁ eτ).1
        (ofPuncturedBase τ N e₀ e₁ eτ f * (yCyc τ N e₀ e₁ eτ) ^ j.val) =
      ofPuncturedBase τ N e₀ e₁ eτ
        (baseTauDeriv dK τ f -
          algebraMap K _ ((j.val : K) * (eτ : K) * dK τ / (N : K)) *
            (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * f) *
        (yCyc τ N e₀ e₁ eτ) ^ j.val := by
  let liftPkg := cyclicTauDerivLift dK τ hN e₀ e₁ eτ
  have hbase := liftPkg.2.2.1
  have hy := liftPkg.2.2.2
  have hy_pow : ∀ m : ℕ,
      liftPkg.1 ((yCyc τ N e₀ e₁ eτ) ^ m) =
        ofPuncturedBase τ N e₀ e₁ eτ
          (-(algebraMap K _ ((m : K) * (eτ : K) * dK τ / (N : K))) *
            (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ)) *
          (yCyc τ N e₀ e₁ eτ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hy]
      have halg : algebraMap K (PuncturedBaseRing K τ) (((k + 1 : ℕ) : K) * (eτ : K) * dK τ / (N : K)) =
          algebraMap K (PuncturedBaseRing K τ) ((k : K) * (eτ : K) * dK τ / (N : K)) +
            algebraMap K (PuncturedBaseRing K τ) ((eτ : K) * dK τ / (N : K)) := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [halg]
      simp only [map_add, map_neg, map_mul]
      ring
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hbase, hy_pow j.val]
  simp only [map_sub, map_neg, map_mul]
  ring

private theorem twistedExactOp_mul_charUnit {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (f : PuncturedBaseRing K τ) :
    baseXDeriv τ (f * (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ)) +
      algebraMap K _ (((N - i : ℕ) : K) * (N : K)⁻¹) * cyclicLogDerivX τ e₀ e₁ eτ *
        (f * (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ)) =
      twistedExactOp τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i) f *
        (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ) := by
  have hi_le : i ≤ N := le_of_lt hiN
  have _ := hi0
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, baseXDeriv_cyclicCharBaseUnit]
  unfold twistedExactOp cyclicLogDerivX
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hw0 := cyclicExp_add_weight_eq (K := K) hN e₀ hi_le
  have hw1 := cyclicExp_add_weight_eq (K := K) hN e₁ hi_le
  have hwt := cyclicExp_add_weight_eq (K := K) hN eτ hi_le
  have hc0 : (cyclicExp N e₀ i : PuncturedBaseRing K τ) +
      algebraMap K _ (((N - i : ℕ) : K) * (N : K)⁻¹) * (e₀ : PuncturedBaseRing K τ) =
      -algebraMap K _ (cyclicWeight K N e₀ i) := by
    have h1 := congrArg (algebraMap K (PuncturedBaseRing K τ)) hw0
    simp only [map_add, map_mul, map_neg, map_intCast, map_natCast] at h1 ⊢
    linear_combination h1
  have hc1 : (cyclicExp N e₁ i : PuncturedBaseRing K τ) +
      algebraMap K _ (((N - i : ℕ) : K) * (N : K)⁻¹) * (e₁ : PuncturedBaseRing K τ) =
      -algebraMap K _ (cyclicWeight K N e₁ i) := by
    have h1 := congrArg (algebraMap K (PuncturedBaseRing K τ)) hw1
    simp only [map_add, map_mul, map_neg, map_intCast, map_natCast] at h1 ⊢
    linear_combination h1
  have hct : (cyclicExp N eτ i : PuncturedBaseRing K τ) +
      algebraMap K _ (((N - i : ℕ) : K) * (N : K)⁻¹) * (eτ : PuncturedBaseRing K τ) =
      -algebraMap K _ (cyclicWeight K N eτ i) := by
    have h1 := congrArg (algebraMap K (PuncturedBaseRing K τ)) hwt
    simp only [map_add, map_mul, map_neg, map_intCast, map_natCast] at h1 ⊢
    linear_combination h1
  linear_combination
    (hc0 * (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) +
     hc1 * (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) +
     hct * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ)) *
      f * (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ)

private theorem twistedNablaFun_mul_charUnit {K : Type*} [Field K] [CharZero K]
    (dK : Derivation ℤ K K) (τ : K) {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ)
    {i : ℕ} (hi0 : 0 < i) (hiN : i < N) (f : PuncturedBaseRing K τ) :
    baseTauDeriv dK τ (f * (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ)) -
      algebraMap K _ (((N - i : ℕ) : K) * (eτ : K) * dK τ / (N : K)) *
        (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) *
        (f * (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ)) =
      twistedNablaFun dK τ (cyclicWeight K N eτ i) f *
        (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ) := by
  have hi_le : i ≤ N := le_of_lt hiN
  have _ := hi0
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, baseTauDeriv_cyclicCharBaseUnit]
  unfold twistedNablaFun
  have hwt := cyclicExp_add_weight_eq (K := K) hN eτ hi_le
  have hct : -(cyclicExp N eτ i : PuncturedBaseRing K τ) * algebraMap K _ (dK τ) -
      algebraMap K _ (((N - i : ℕ) : K) * (eτ : K) * dK τ / (N : K)) =
      algebraMap K _ (cyclicWeight K N eτ i * dK τ) := by
    have hK : -((cyclicExp N eτ i : ℤ) : K) * dK τ -
        ((N - i : ℕ) : K) * (eτ : K) * dK τ / (N : K) =
        cyclicWeight K N eτ i * dK τ := by
      rw [div_eq_mul_inv]
      linear_combination -(dK τ) * hwt
    have h1 := congrArg (algebraMap K (PuncturedBaseRing K τ)) hK
    rw [map_sub, map_mul, map_neg, map_intCast] at h1
    exact h1
  linear_combination
    hct * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) *
      f * (cyclicCharBaseUnit τ N e₀ e₁ eτ i : PuncturedBaseRing K τ)

/-- Canonical `K`-linear embedding of the `i`-th twisted de Rham group into
`AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ)`. -/
def cyclicCharIncl {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    TwistedDeRhamH1 τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i) →ₗ[K]
      AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ) :=
  let S := CyclicCurveRing K τ N e₀ e₁ eτ
  let u := cyclicCharBaseUnit τ N e₀ e₁ eτ i
  let dx : Ω[S ⁄ K] := KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ)
  let rawLin : PuncturedBaseRing K τ →ₗ[K] AlgebraicDeRhamH1 K S :=
    { toFun := fun f =>
        deRhamClass ((ofPuncturedBase τ N e₀ e₁ eτ (f * (u : PuncturedBaseRing K τ)) *
          (yCyc τ N e₀ e₁ eτ) ^ (N - i)) • dx)
      map_add' := fun f₁ f₂ => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1
        rw [add_mul, map_add, add_mul, add_smul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply]
        change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        rw [Algebra.smul_def, mul_assoc, map_mul, ofPuncturedBase_algebraMap, mul_assoc,
          ← smul_smul, ← IsScalarTower.algebraMap_smul S c] }
  Submodule.liftQ
    (TwistedExactSubmodule τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i))
    rawLin
    (by
      rintro _ ⟨g, rfl⟩
      change deRhamClass ((ofPuncturedBase τ N e₀ e₁ eτ (_ * (u : PuncturedBaseRing K τ)) *
        (yCyc τ N e₀ e₁ eτ) ^ (N - i)) • dx) = 0
      unfold deRhamClass
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨ofPuncturedBase τ N e₀ e₁ eτ (g * (u : PuncturedBaseRing K τ)) *
        (yCyc τ N e₀ e₁ eτ) ^ (N - i), ?_⟩
      apply (cyclicKaehlerEquiv τ hN e₀ e₁ eτ).injective
      change cyclicKaehlerEquiv τ hN e₀ e₁ eτ
          (KaehlerDifferential.D K S
            (ofPuncturedBase τ N e₀ e₁ eτ (g * (u : PuncturedBaseRing K τ)) *
              (yCyc τ N e₀ e₁ eτ) ^ (N - i))) =
        cyclicKaehlerEquiv τ hN e₀ e₁ eτ (_ • dx)
      rw [cyclicKaehlerEquiv_D, LinearEquiv.map_smul, cyclicKaehlerEquiv_dx, smul_eq_mul, mul_one]
      have h1 := cyclicDualDeriv_single_term τ hN e₀ e₁ eτ (⟨N - i, by omega⟩ : Fin N)
        (g * (u : PuncturedBaseRing K τ))
      dsimp only [] at h1
      rw [h1, twistedExactOp_mul_charUnit τ hN e₀ e₁ eτ hi0 hiN g])

/-- Canonical `K`-linear retraction from `AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ)`
onto the `i`-th character eigenspace `TwistedDeRhamH1`. -/
def cyclicCharProj {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ) →ₗ[K]
      TwistedDeRhamH1 τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i) :=
  let S := CyclicCurveRing K τ N e₀ e₁ eτ
  let u := cyclicCharBaseUnit τ N e₀ e₁ eτ i
  let mIdx : Fin N := ⟨N - i, by omega⟩
  let eK := cyclicKaehlerEquiv τ hN e₀ e₁ eτ
  let eD := cyclicDecompEquiv τ hN e₀ e₁ eτ
  let rawLin : Ω[S ⁄ K] →ₗ[K]
      TwistedDeRhamH1 τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i) :=
    { toFun := fun ω => Submodule.Quotient.mk ((eD (eK ω) mIdx) * (↑u⁻¹ : PuncturedBaseRing K τ))
      map_add' := fun ω₁ ω₂ => by
        rw [map_add, map_add, Pi.add_apply, add_mul, Submodule.Quotient.mk_add]
      map_smul' := fun c ω => by
        rw [RingHom.id_apply]
        have heK : eK (c • ω) = c • eK ω := by
          rw [← IsScalarTower.algebraMap_smul S c, eK.map_smul, IsScalarTower.algebraMap_smul]
        rw [heK, eD.map_smul, Pi.smul_apply, smul_mul_assoc, Submodule.Quotient.mk_smul] }
  Submodule.liftQ (ExactKaehlerSubmodule K S) rawLin
    (by
      rintro _ ⟨s, rfl⟩
      change Submodule.Quotient.mk ((eD (eK (KaehlerDifferential.D K S s)) mIdx) * ↑u⁻¹) = 0
      rw [Submodule.Quotient.mk_eq_zero, cyclicKaehlerEquiv_D]
      rw [← eD.symm_apply_apply s, cyclicDecompEquiv_symm]
      let g := eD s
      let f : PuncturedBaseRing K τ := g mIdx * (↑u⁻¹ : PuncturedBaseRing K τ)
      refine ⟨f, ?_⟩
      have hsum : cyclicDualDeriv τ hN e₀ e₁ eτ (toCyclicCurve τ N e₀ e₁ eτ g) =
          toCyclicCurve τ N e₀ e₁ eτ (fun j =>
            baseXDeriv τ (g j) +
              algebraMap K _ ((j.val : K) * (N : K)⁻¹) * cyclicLogDerivX τ e₀ e₁ eτ * g j) := by
        unfold toCyclicCurve
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum]
        refine Finset.sum_congr rfl fun j _ => cyclicDualDeriv_single_term τ hN e₀ e₁ eτ j (g j)
      rw [hsum, cyclicDecompEquiv_toCyclicCurve]
      have hgm : g mIdx = f * (u : PuncturedBaseRing K τ) := by
        dsimp [f]; rw [mul_assoc, Units.inv_mul, mul_one]
      dsimp only [mIdx] at hgm ⊢
      rw [hgm, twistedExactOp_mul_charUnit τ hN e₀ e₁ eτ hi0 hiN f, mul_assoc, Units.mul_inv, mul_one])

theorem cyclicCharProj_comp_incl {K : Type*} [Field K] [CharZero K] (τ : K)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (η : TwistedDeRhamH1 τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i)) :
    cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN (cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN η) = η := by
  rcases Submodule.Quotient.mk_surjective
    (TwistedExactSubmodule τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i))
    η with ⟨f, rfl⟩
  let u := cyclicCharBaseUnit τ N e₀ e₁ eτ i
  let mIdx : Fin N := ⟨N - i, by omega⟩
  change Submodule.Quotient.mk
      ((cyclicDecompEquiv τ hN e₀ e₁ eτ
        (cyclicKaehlerEquiv τ hN e₀ e₁ eτ
          ((ofPuncturedBase τ N e₀ e₁ eτ (f * (u : PuncturedBaseRing K τ)) *
            (yCyc τ N e₀ e₁ eτ) ^ mIdx.val) •
            KaehlerDifferential.D K _ (xCyc τ N e₀ e₁ eτ))) mIdx) *
        (↑u⁻¹ : PuncturedBaseRing K τ)) = Submodule.Quotient.mk f
  rw [LinearEquiv.map_smul, cyclicKaehlerEquiv_dx, smul_eq_mul, mul_one]
  have hsingle : ofPuncturedBase τ N e₀ e₁ eτ (f * (u : PuncturedBaseRing K τ)) *
      (yCyc τ N e₀ e₁ eτ) ^ mIdx.val =
      toCyclicCurve τ N e₀ e₁ eτ (Pi.single mIdx (f * (u : PuncturedBaseRing K τ))) := by
    unfold toCyclicCurve
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single mIdx]
    · simp
    · intro j _ hjm; simp [Pi.single_eq_of_ne hjm]
    · intro hmem; exact absurd (Finset.mem_univ mIdx) hmem
  rw [hsingle, cyclicDecompEquiv_toCyclicCurve, Pi.single_eq_same, mul_assoc, Units.mul_inv, mul_one]

theorem cyclicCharIncl_horizontal {K : Type*} [Field K] [CharZero K]
    (dK : Derivation ℤ K K) (τ : K) {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ)
    {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (η : TwistedDeRhamH1 τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i)) :
    (cyclicGMConnection dK τ hN e₀ e₁ eτ).nabla (cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN η) =
      cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN
        ((twistedGMConnection dK τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i)
          (cyclicWeight K N eτ i) (deriv_cyclicWeight dK N e₀ i)
          (deriv_cyclicWeight dK N e₁ i) (deriv_cyclicWeight dK N eτ i)).nabla η) := by
  rcases Submodule.Quotient.mk_surjective
    (TwistedExactSubmodule τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i))
    η with ⟨f, rfl⟩
  let u := cyclicCharBaseUnit τ N e₀ e₁ eτ i
  let mIdx : Fin N := ⟨N - i, by omega⟩
  change (cyclicGMConnection dK τ hN e₀ e₁ eτ).nabla
      (deRhamClass ((ofPuncturedBase τ N e₀ e₁ eτ (f * (u : PuncturedBaseRing K τ)) *
        (yCyc τ N e₀ e₁ eτ) ^ mIdx.val) •
        KaehlerDifferential.D K _ (xCyc τ N e₀ e₁ eτ))) =
    deRhamClass ((ofPuncturedBase τ N e₀ e₁ eτ
        (twistedNablaFun dK τ (cyclicWeight K N eτ i) f * (u : PuncturedBaseRing K τ)) *
      (yCyc τ N e₀ e₁ eτ) ^ mIdx.val) •
      KaehlerDifferential.D K _ (xCyc τ N e₀ e₁ eτ))
  rw [cyclicGMConnection_apply_smul_dx,
    cyclicTauDeriv_single_term dK τ hN e₀ e₁ eτ mIdx (f * (u : PuncturedBaseRing K τ))]
  dsimp only [mIdx]
  rw [twistedNablaFun_mul_charUnit dK τ hN e₀ e₁ eτ hi0 hiN f]

theorem cyclicCharProj_horizontal {K : Type*} [Field K] [CharZero K]
    (dK : Derivation ℤ K K) (τ : K) {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ)
    {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (ξ : AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ)) :
    cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN ((cyclicGMConnection dK τ hN e₀ e₁ eτ).nabla ξ) =
      (twistedGMConnection dK τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i)
        (cyclicWeight K N eτ i) (deriv_cyclicWeight dK N e₀ i)
        (deriv_cyclicWeight dK N e₁ i) (deriv_cyclicWeight dK N eτ i)).nabla
          (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN ξ) := by
  let S := CyclicCurveRing K τ N e₀ e₁ eτ
  rcases Submodule.Quotient.mk_surjective (ExactKaehlerSubmodule K S) ξ with ⟨ω, rfl⟩
  let u := cyclicCharBaseUnit τ N e₀ e₁ eτ i
  let mIdx : Fin N := ⟨N - i, by omega⟩
  let eK := cyclicKaehlerEquiv τ hN e₀ e₁ eτ
  let eD := cyclicDecompEquiv τ hN e₀ e₁ eτ
  have hω : ω = (eK ω) • KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ) :=
    (eK.symm_apply_apply ω).symm
  have hclass : (Submodule.Quotient.mk ω : AlgebraicDeRhamH1 K S) =
      deRhamClass ((eK ω) • KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ)) := by
    congr 1
  rw [hclass, cyclicGMConnection_apply_smul_dx]
  let g := eD (eK ω)
  have hs : eK ω = toCyclicCurve τ N e₀ e₁ eτ g := by
    rw [← cyclicDecompEquiv_symm τ hN e₀ e₁ eτ g]
    exact (eD.symm_apply_apply (eK ω)).symm
  have hproj_rhs : cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN
      (deRhamClass ((eK ω) • KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ))) =
      (Submodule.Quotient.mk (g mIdx * ↑u⁻¹) :
        TwistedDeRhamH1 τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i)) := by
    change (Submodule.Quotient.mk
        ((eD (eK ((eK ω) • KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ))) mIdx) * ↑u⁻¹) :
          TwistedDeRhamH1 τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i)) = _
    rw [LinearEquiv.map_smul, cyclicKaehlerEquiv_dx, smul_eq_mul, mul_one]
  rw [hproj_rhs]
  change (Submodule.Quotient.mk
      ((eD (eK (((cyclicTauDerivLift dK τ hN e₀ e₁ eτ).1 (eK ω)) •
        KaehlerDifferential.D K S (xCyc τ N e₀ e₁ eτ))) mIdx) * ↑u⁻¹) :
        TwistedDeRhamH1 τ (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i) (cyclicWeight K N eτ i)) =
    Submodule.Quotient.mk (twistedNablaFun dK τ (cyclicWeight K N eτ i) (g mIdx * ↑u⁻¹))
  rw [LinearEquiv.map_smul, cyclicKaehlerEquiv_dx, smul_eq_mul, mul_one, hs]
  have hsum : (cyclicTauDerivLift dK τ hN e₀ e₁ eτ).1 (toCyclicCurve τ N e₀ e₁ eτ g) =
      toCyclicCurve τ N e₀ e₁ eτ (fun j =>
        baseTauDeriv dK τ (g j) -
          algebraMap K _ ((j.val : K) * (eτ : K) * dK τ / (N : K)) *
            (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * g j) := by
    unfold toCyclicCurve
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun j _ => cyclicTauDeriv_single_term dK τ hN e₀ e₁ eτ j (g j)
  rw [hsum, cyclicDecompEquiv_toCyclicCurve]
  let f : PuncturedBaseRing K τ := g mIdx * (↑u⁻¹ : PuncturedBaseRing K τ)
  have hgm : g mIdx = f * (u : PuncturedBaseRing K τ) := by
    dsimp [f]; rw [mul_assoc, Units.inv_mul, mul_one]
  dsimp only [mIdx] at hgm ⊢
  rw [hgm, twistedNablaFun_mul_charUnit dK τ hN e₀ e₁ eτ hi0 hiN f, mul_assoc,
    Units.mul_inv, mul_one, mul_assoc, Units.mul_inv, mul_one]

/-! ## 4. Exact Rank-2 Twisted de Rham Basis `{[1], [x]}` & `hypergeomGM2x2` Connection -/

/-- The `2 × 2` Gauss hypergeometric Katz–Oda Gauss–Manin connection matrix of a cyclic
eigenspace with exponents `(α, β, γ)` in basis `([w_i dx], [x w_i dx])` over `K` along `dK`. -/
def hypergeomGM2x2 {K : Type*} [Field K] (α β γ τ dτ : K) : Matrix (Fin 2) (Fin 2) K :=
  let c₁ := (2 - α - β - γ) / (τ * (τ - 1))
  let c₀ := (α - 1 - γ * (τ - 1)) / (τ * (τ - 1))
  let d₀ := γ + τ * c₀
  let d₁ := τ * c₁
  fun i j =>
    match i.val, j.val with
    | 0, 0 => dτ * c₀
    | 0, 1 => dτ * d₀
    | 1, 0 => dτ * c₁
    | _, _ => dτ * d₁

private theorem unit_inv_pow_mul_pow_same {R : Type*} [CommRing R] (u : Rˣ) (m : ℕ) :
    (↑u⁻¹ : R) ^ m * (u : R) ^ m = 1 := by
  rw [← mul_pow, Units.inv_mul, one_pow]

private theorem unit_inv_pow_mul_pow_succ {R : Type*} [CommRing R] (u : Rˣ) (m : ℕ) :
    (↑u⁻¹ : R) ^ m * (u : R) ^ (m + 1) = (u : R) := by
  rw [pow_succ, ← mul_assoc, unit_inv_pow_mul_pow_same, one_mul]

private theorem twistedExactOp_x_mul_x_sub_one {K : Type*} [Field K] (τ α β γ : K) :
    twistedExactOp τ α β γ (xBase τ * (xBase τ - 1)) =
      algebraMap K _ (2 - α - β - γ) * xBase τ +
        algebraMap K _ (α - 1 - γ * (τ - 1)) -
        algebraMap K _ (γ * τ * (τ - 1)) * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) := by
  have hdx : baseXDeriv τ (xBase τ * (xBase τ - 1)) = 2 * xBase τ - 1 := by
    rw [Derivation.leibniz, map_sub, baseXDeriv_xBase, Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]
    ring
  have hu0 : (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * (xBase τ * (xBase τ - 1)) =
      xBase τ - 1 := by
    calc (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * (xBase τ * (xBase τ - 1))
        = ((↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * (unitX τ : PuncturedBaseRing K τ)) *
          (xBase τ - 1) := by dsimp [unitX]; ring
      _ = xBase τ - 1 := by rw [Units.inv_mul, one_mul]
  have hu1 : (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) * (xBase τ * (xBase τ - 1)) =
      xBase τ := by
    calc (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) * (xBase τ * (xBase τ - 1))
        = xBase τ *
          ((↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) * (unitXSubOne τ : PuncturedBaseRing K τ)) := by
          dsimp [unitXSubOne]; ring
      _ = xBase τ := by rw [Units.inv_mul, mul_one]
  have hut : (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * (xBase τ * (xBase τ - 1)) =
      (xBase τ + algebraMap K _ (τ - 1)) +
        algebraMap K _ (τ * (τ - 1)) * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) := by
    have hsplit : xBase τ * (xBase τ - 1) =
        (unitXSubTau τ : PuncturedBaseRing K τ) * (xBase τ + algebraMap K _ (τ - 1)) +
          algebraMap K _ (τ * (τ - 1)) := by
      dsimp [unitXSubTau]
      simp only [map_sub, map_mul, map_one]
      ring
    calc (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * (xBase τ * (xBase τ - 1))
        = ((↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * (unitXSubTau τ : PuncturedBaseRing K τ)) *
          (xBase τ + algebraMap K _ (τ - 1)) +
          algebraMap K _ (τ * (τ - 1)) * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) := by
          rw [hsplit]; ring
      _ = _ := by rw [Units.inv_mul, one_mul]
  unfold twistedExactOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hdx]
  calc 2 * xBase τ - 1 -
        (algebraMap K _ α * ↑(unitX τ)⁻¹ + algebraMap K _ β * ↑(unitXSubOne τ)⁻¹ +
          algebraMap K _ γ * ↑(unitXSubTau τ)⁻¹) * (xBase τ * (xBase τ - 1))
      = 2 * xBase τ - 1 -
        (algebraMap K _ α * (↑(unitX τ)⁻¹ * (xBase τ * (xBase τ - 1))) +
         algebraMap K _ β * (↑(unitXSubOne τ)⁻¹ * (xBase τ * (xBase τ - 1))) +
         algebraMap K _ γ * (↑(unitXSubTau τ)⁻¹ * (xBase τ * (xBase τ - 1)))) := by ring
    _ = _ := by
        rw [hu0, hu1, hut]
        simp only [map_sub, map_mul, map_one, map_ofNat]
        ring

private theorem twistedNabla_one_mod_exact {K : Type*} [Field K] (dK : Derivation ℤ K K)
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (α β γ : K) :
    twistedNablaFun dK τ γ 1 +
      twistedExactOp τ α β γ
        (algebraMap K _ (dK τ / (τ * (τ - 1))) * (xBase τ * (xBase τ - 1))) =
      algebraMap K _ (hypergeomGM2x2 α β γ τ (dK τ) 0 0) +
        algebraMap K _ (hypergeomGM2x2 α β γ τ (dK τ) 1 0) * xBase τ := by
  have hτ_sub : τ - 1 ≠ 0 := sub_ne_zero.mpr hτ1
  have hdenom : τ * (τ - 1) ≠ 0 := mul_ne_zero hτ0 hτ_sub
  have hsmul : algebraMap K _ (dK τ / (τ * (τ - 1))) * (xBase τ * (xBase τ - 1)) =
      (dK τ / (τ * (τ - 1))) • (xBase τ * (xBase τ - 1)) := (Algebra.smul_def _ _).symm
  rw [hsmul, LinearMap.map_smul, Algebra.smul_def, twistedExactOp_x_mul_x_sub_one]
  unfold twistedNablaFun hypergeomGM2x2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one]
  rw [Derivation.map_one_eq_zero, zero_add, mul_one]
  have hcancel : algebraMap K (PuncturedBaseRing K τ) (dK τ / (τ * (τ - 1))) *
      algebraMap K _ (γ * τ * (τ - 1)) = algebraMap K _ (γ * dK τ) := by
    rw [← map_mul]
    congr 1
    field_simp
  have hc0 : algebraMap K (PuncturedBaseRing K τ) (dK τ / (τ * (τ - 1))) *
      algebraMap K _ (α - 1 - γ * (τ - 1)) =
      algebraMap K _ (dK τ * ((α - 1 - γ * (τ - 1)) / (τ * (τ - 1)))) := by
    rw [← map_mul]
    congr 1
    ring
  have hc1 : algebraMap K (PuncturedBaseRing K τ) (dK τ / (τ * (τ - 1))) *
      algebraMap K _ (2 - α - β - γ) =
      algebraMap K _ (dK τ * ((2 - α - β - γ) / (τ * (τ - 1)))) := by
    rw [← map_mul]
    congr 1
    ring
  linear_combination
    -hcancel * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) + hc0 + hc1 * xBase τ

private theorem twistedNabla_xBase_mod_exact {K : Type*} [Field K] (dK : Derivation ℤ K K)
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (α β γ : K) :
    twistedNablaFun dK τ γ (xBase τ) +
      twistedExactOp τ α β γ
        (algebraMap K _ (τ * dK τ / (τ * (τ - 1))) * (xBase τ * (xBase τ - 1))) =
      algebraMap K _ (hypergeomGM2x2 α β γ τ (dK τ) 0 1) +
        algebraMap K _ (hypergeomGM2x2 α β γ τ (dK τ) 1 1) * xBase τ := by
  have hτ_sub : τ - 1 ≠ 0 := sub_ne_zero.mpr hτ1
  have hdenom : τ * (τ - 1) ≠ 0 := mul_ne_zero hτ0 hτ_sub
  have hsmul : algebraMap K _ (τ * dK τ / (τ * (τ - 1))) * (xBase τ * (xBase τ - 1)) =
      (τ * dK τ / (τ * (τ - 1))) • (xBase τ * (xBase τ - 1)) := (Algebra.smul_def _ _).symm
  rw [hsmul, LinearMap.map_smul, Algebra.smul_def, twistedExactOp_x_mul_x_sub_one]
  unfold twistedNablaFun hypergeomGM2x2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one]
  rw [baseTauDeriv_xBase, zero_add]
  have hx_split : (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * xBase τ =
      1 + algebraMap K _ τ * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) := by
    have hx_eq : xBase τ = (unitXSubTau τ : PuncturedBaseRing K τ) + algebraMap K _ τ := by
      dsimp [unitXSubTau]; ring
    calc (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * xBase τ
        = (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * (unitXSubTau τ : PuncturedBaseRing K τ) +
          algebraMap K _ τ * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) := by
          conv_lhs => rw [hx_eq]
          ring
      _ = _ := by rw [Units.inv_mul]
  have hnabla_x : algebraMap K (PuncturedBaseRing K τ) (γ * dK τ) *
      (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * xBase τ =
      algebraMap K _ (γ * dK τ) +
        algebraMap K _ (τ * γ * dK τ) * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) := by
    calc algebraMap K _ (γ * dK τ) * ↑(unitXSubTau τ)⁻¹ * xBase τ
        = algebraMap K _ (γ * dK τ) * (↑(unitXSubTau τ)⁻¹ * xBase τ) := by ring
      _ = algebraMap K _ (γ * dK τ) +
          (algebraMap K _ (γ * dK τ) * algebraMap K _ τ) * ↑(unitXSubTau τ)⁻¹ := by
          rw [hx_split]; ring
      _ = _ := by rw [← map_mul, show γ * dK τ * τ = τ * γ * dK τ by ring]
  rw [hnabla_x]
  have hcancel : algebraMap K (PuncturedBaseRing K τ) (τ * dK τ / (τ * (τ - 1))) *
      algebraMap K _ (γ * τ * (τ - 1)) = algebraMap K _ (τ * γ * dK τ) := by
    rw [← map_mul]
    congr 1
    field_simp
  have hd0 : algebraMap K (PuncturedBaseRing K τ) (γ * dK τ) +
      algebraMap K _ (τ * dK τ / (τ * (τ - 1))) * algebraMap K _ (α - 1 - γ * (τ - 1)) =
      algebraMap K _ (dK τ * (γ + τ * ((α - 1 - γ * (τ - 1)) / (τ * (τ - 1))))) := by
    rw [← map_mul, ← map_add]
    congr 1
    ring
  have hd1 : algebraMap K (PuncturedBaseRing K τ) (τ * dK τ / (τ * (τ - 1))) *
      algebraMap K _ (2 - α - β - γ) =
      algebraMap K _ (dK τ * (τ * ((2 - α - β - γ) / (τ * (τ - 1))))) := by
    rw [← map_mul]
    congr 1
    ring
  linear_combination
    -hcancel * (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) + hd0 + hd1 * xBase τ

/-- Polynomial operator on `K[X]` corresponding to `Q ↦ D_{α,β,γ}(x(x-1)(x-τ) Q(x))`. -/
private def polyTwistedBranchOp {K : Type*} [Field K] (τ α β γ : K) (Q : K[X]) : K[X] :=
  Polynomial.derivative Q * branchPoly τ +
    Q * ((X - 1) * (X - C τ) * C (1 - α) +
         X * (X - C τ) * C (1 - β) +
         X * (X - 1) * C (1 - γ))

private theorem ofPolyBase_polyTwistedBranchOp {K : Type*} [Field K] (τ α β γ : K) (Q : K[X]) :
    ofPolyBase τ (polyTwistedBranchOp τ α β γ Q) =
      twistedExactOp τ α β γ (ofPolyBase τ (branchPoly τ * Q)) := by
  have hb_deriv : Polynomial.derivative (branchPoly τ) =
      (X - 1) * (X - C τ) + X * (X - C τ) + X * (X - 1) := by
    unfold branchPoly
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_sub, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_C]
    ring
  have hb_map : ofPolyBase τ (branchPoly τ) =
      (unitX τ : PuncturedBaseRing K τ) * (unitXSubOne τ : PuncturedBaseRing K τ) *
        (unitXSubTau τ : PuncturedBaseRing K τ) := by
    unfold branchPoly
    dsimp [unitX, unitXSubOne, unitXSubTau, xBase]
    rw [map_mul, map_mul, map_sub, map_sub, map_one]
    congr 2
  have hu0 : (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * ofPolyBase τ (branchPoly τ) =
      ofPolyBase τ ((X - 1) * (X - C τ)) := by
    rw [hb_map]
    calc ↑(unitX τ)⁻¹ * (↑(unitX τ) * ↑(unitXSubOne τ) * ↑(unitXSubTau τ))
        = (↑(unitX τ)⁻¹ * ↑(unitX τ)) * (↑(unitXSubOne τ) * ↑(unitXSubTau τ)) := by ring
      _ = ↑(unitXSubOne τ) * ↑(unitXSubTau τ) := by rw [Units.inv_mul, one_mul]
      _ = ofPolyBase τ ((X - 1) * (X - C τ)) := by
          dsimp [unitXSubOne, unitXSubTau, xBase]
          rw [map_mul, map_sub, map_sub, map_one]
          congr 2
  have hu1 : (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) * ofPolyBase τ (branchPoly τ) =
      ofPolyBase τ (X * (X - C τ)) := by
    rw [hb_map]
    calc ↑(unitXSubOne τ)⁻¹ * (↑(unitX τ) * ↑(unitXSubOne τ) * ↑(unitXSubTau τ))
        = (↑(unitXSubOne τ)⁻¹ * ↑(unitXSubOne τ)) * (↑(unitX τ) * ↑(unitXSubTau τ)) := by ring
      _ = ↑(unitX τ) * ↑(unitXSubTau τ) := by rw [Units.inv_mul, one_mul]
      _ = ofPolyBase τ (X * (X - C τ)) := by
          dsimp [unitX, unitXSubTau, xBase]
          rw [map_mul, map_sub]
          congr 2
  have hut : (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * ofPolyBase τ (branchPoly τ) =
      ofPolyBase τ (X * (X - 1)) := by
    rw [hb_map]
    calc ↑(unitXSubTau τ)⁻¹ * (↑(unitX τ) * ↑(unitXSubOne τ) * ↑(unitXSubTau τ))
        = (↑(unitXSubTau τ)⁻¹ * ↑(unitXSubTau τ)) * (↑(unitX τ) * ↑(unitXSubOne τ)) := by ring
      _ = ↑(unitX τ) * ↑(unitXSubOne τ) := by rw [Units.inv_mul, one_mul]
      _ = ofPolyBase τ (X * (X - 1)) := by
          dsimp [unitX, unitXSubOne, xBase]
          rw [map_mul, map_sub, map_one]
  unfold twistedExactOp polyTwistedBranchOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [baseXDeriv_ofPolyBase, Polynomial.derivative_mul, hb_deriv]
  have hC : ∀ c : K, algebraMap K (PuncturedBaseRing K τ) c = ofPolyBase τ (C c) :=
    IsScalarTower.algebraMap_apply K K[X] (PuncturedBaseRing K τ)
  calc ofPolyBase τ (Polynomial.derivative Q * branchPoly τ +
          Q * (((X - 1) * (X - C τ) * C (1 - α) + X * (X - C τ) * C (1 - β)) +
            X * (X - 1) * C (1 - γ)))
      = ofPolyBase τ (Polynomial.derivative Q * branchPoly τ +
          (((X - 1) * (X - C τ) + X * (X - C τ) + X * (X - 1)) * Q)) -
        (ofPolyBase τ (C α) * ofPolyBase τ ((X - 1) * (X - C τ)) * ofPolyBase τ Q +
         ofPolyBase τ (C β) * ofPolyBase τ (X * (X - C τ)) * ofPolyBase τ Q +
         ofPolyBase τ (C γ) * ofPolyBase τ (X * (X - 1)) * ofPolyBase τ Q) := by
          simp only [← map_mul, ← map_add, ← map_sub]
          congr 1
          simp only [map_sub, map_one]
          ring
    _ = ofPolyBase τ (((X - 1) * (X - C τ) + X * (X - C τ) + X * (X - 1)) * Q +
          branchPoly τ * Polynomial.derivative Q) -
        (algebraMap K _ α * ↑(unitX τ)⁻¹ + algebraMap K _ β * ↑(unitXSubOne τ)⁻¹ +
          algebraMap K _ γ * ↑(unitXSubTau τ)⁻¹) * ofPolyBase τ (branchPoly τ * Q) := by
          rw [← hu0, ← hu1, ← hut, ← hC α, ← hC β, ← hC γ, map_mul (ofPolyBase τ) (branchPoly τ) Q]
          congr 1
          · congr 1; ring
          · ring

private theorem polyTwistedBranchOp_deg_and_lc {K : Type*} [Field K] [CharZero K]
    (τ α β γ : K) {Q : K[X]} (hQ : Q ≠ 0)
    (hsum : ((Q.natDegree : K) + 3 - α - β - γ) ≠ 0) :
    (polyTwistedBranchOp τ α β γ Q).natDegree = Q.natDegree + 2 ∧
      (polyTwistedBranchOp τ α β γ Q).coeff (Q.natDegree + 2) =
        ((Q.natDegree : K) + 3 - α - β - γ) * Q.leadingCoeff := by
  let k := Q.natDegree
  let W : K[X] := (X - 1) * (X - C τ) * C (1 - α) +
    X * (X - C τ) * C (1 - β) + X * (X - 1) * C (1 - γ)
  have hb_eq : branchPoly τ =
      X ^ 3 - C (1 + τ) * X ^ 2 + C τ * X := by
    unfold branchPoly
    simp only [map_add, map_one]
    ring
  have hb_hi : ∀ j > 3, (branchPoly τ).coeff j = 0 := by
    intro j hj
    rw [hb_eq]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    have h3 : j ≠ 3 := by omega
    have h2 : j ≠ 2 := by omega
    have h1 : (1 : ℕ) ≠ j := by omega
    simp [h3, h2, h1]
  have hb_3 : (branchPoly τ).coeff 3 = 1 := by
    rw [hb_eq]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num
  have hW_eq : W = C (3 - α - β - γ) * X ^ 2 +
      C (-(1 + τ) * (1 - α) - τ * (1 - β) - (1 - γ)) * X + C (τ * (1 - α)) := by
    dsimp [W]
    simp only [map_sub, map_add, map_mul, map_one, map_neg, map_ofNat]
    ring
  have hW_hi : ∀ j > 2, W.coeff j = 0 := by
    intro j hj
    rw [hW_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    have h2 : j ≠ 2 := by omega
    have h1 : (1 : ℕ) ≠ j := by omega
    have h0 : j ≠ 0 := by omega
    simp [h2, h1, h0]
  have hW_2 : W.coeff 2 = 3 - α - β - γ := by
    rw [hW_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hle : ∀ n > k + 2, (polyTwistedBranchOp τ α β γ Q).coeff n = 0 := by
    intro n hn
    change (Polynomial.derivative Q * branchPoly τ + Q * W).coeff n = 0
    rw [Polynomial.coeff_add]
    have h1 : (Polynomial.derivative Q * branchPoly τ).coeff n = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero ?_
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      by_cases hb : 3 < b
      · rw [hb_hi b hb, mul_zero]
      · have ha : k < a + 1 := by omega
        rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt ha,
          zero_mul, zero_mul]
    have h2 : (Q * W).coeff n = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero ?_
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      by_cases hb : 2 < b
      · rw [hW_hi b hb, mul_zero]
      · have ha : k < a := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
    rw [h1, h2, add_zero]
  have htop : (polyTwistedBranchOp τ α β γ Q).coeff (k + 2) =
      ((k : K) + 3 - α - β - γ) * Q.leadingCoeff := by
    change (Polynomial.derivative Q * branchPoly τ + Q * W).coeff (k + 2) = _
    rw [Polynomial.coeff_add]
    have h1 : (Polynomial.derivative Q * branchPoly τ).coeff (k + 2) =
        (k : K) * Q.leadingCoeff := by
      cases hk : k with
      | zero =>
        have hd0 : Polynomial.derivative Q = 0 := by
          rcases Polynomial.natDegree_eq_zero.mp hk with ⟨c, hc⟩
          rw [← hc, Polynomial.derivative_C]
        simp [hd0]
      | succ m =>
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, 3)]
        · dsimp only []
          rw [Polynomial.coeff_derivative, hb_3, mul_one]
          have hQd : m + 1 = Q.natDegree := by dsimp [k] at hk; omega
          rw [hQd, ← Polynomial.leadingCoeff, ← hQd]
          push_cast; ring
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases hb : 3 < b
          · rw [hb_hi b hb, mul_zero]
          · have ha : Q.natDegree < a + 1 := by
              by_contra hna
              apply hne; ext <;> (dsimp [k] at hk; omega)
            rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt ha,
              zero_mul, zero_mul]
        · intro hmem; exfalso; exact hmem (Finset.mem_antidiagonal.mpr (by omega))
    have h2 : (Q * W).coeff (k + 2) = (3 - α - β - γ) * Q.leadingCoeff := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (k, 2)]
      · dsimp only []
        rw [hW_2, show Q.coeff k = Q.leadingCoeff from rfl]
        ring
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        by_cases hb : 2 < b
        · rw [hW_hi b hb, mul_zero]
        · have ha : Q.natDegree < a := by
            by_contra hna
            apply hne; ext <;> (dsimp [k]; omega)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
      · intro hmem; exfalso; exact hmem (Finset.mem_antidiagonal.mpr rfl)
    rw [h1, h2]
    ring
  have htop_ne : (polyTwistedBranchOp τ α β γ Q).coeff (k + 2) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero hsum (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  refine ⟨le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hle)
    (Polynomial.le_natDegree_of_ne_zero htop_ne), htop⟩

private theorem baseXDeriv_shifted_unit {K : Type*} [Field K] (τ c : K)
    (u : (PuncturedBaseRing K τ)ˣ)
    (hu : (u : PuncturedBaseRing K τ) = xBase τ - algebraMap K _ c) :
    baseXDeriv τ (u : PuncturedBaseRing K τ) = 1 := by
  rw [hu, map_sub, baseXDeriv_xBase, baseXDeriv_algebraMap, sub_zero]

private theorem baseXDeriv_unit_inv_pow {K : Type*} [Field K] (τ : K)
    (u : (PuncturedBaseRing K τ)ˣ)
    (hu : baseXDeriv τ (u : PuncturedBaseRing K τ) = 1) :
    ∀ m : ℕ, baseXDeriv τ ((↑u⁻¹ : PuncturedBaseRing K τ) ^ m) =
      -algebraMap K _ (m : K) * (↑u⁻¹ : PuncturedBaseRing K τ) ^ (m + 1) := by
  have hu_inv : baseXDeriv τ (↑u⁻¹ : PuncturedBaseRing K τ) =
      -(↑u⁻¹ : PuncturedBaseRing K τ) ^ 2 := by
    have h1 : baseXDeriv τ ((u : PuncturedBaseRing K τ) * ↑u⁻¹) = 0 := by
      rw [Units.mul_inv, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, hu] at h1
    simp only [smul_eq_mul, mul_one] at h1
    have h2 := congrArg (fun z => (↑u⁻¹ : PuncturedBaseRing K τ) * z) h1
    have h3 : (↑u⁻¹ : PuncturedBaseRing K τ) * ((u : PuncturedBaseRing K τ) *
        baseXDeriv τ (↑u⁻¹ : PuncturedBaseRing K τ) + ↑u⁻¹) =
        baseXDeriv τ (↑u⁻¹ : PuncturedBaseRing K τ) + (↑u⁻¹ : PuncturedBaseRing K τ) ^ 2 := by
      calc (↑u⁻¹ : PuncturedBaseRing K τ) * ((u : PuncturedBaseRing K τ) * baseXDeriv τ ↑u⁻¹ + ↑u⁻¹)
          = ((↑u⁻¹ : PuncturedBaseRing K τ) * (u : PuncturedBaseRing K τ)) * baseXDeriv τ ↑u⁻¹ +
            (↑u⁻¹ : PuncturedBaseRing K τ) ^ 2 := by ring
        _ = _ := by rw [Units.inv_mul, one_mul]
    change (↑u⁻¹ : PuncturedBaseRing K τ) * ((u : PuncturedBaseRing K τ) *
        baseXDeriv τ ↑u⁻¹ + ↑u⁻¹) = (↑u⁻¹ : PuncturedBaseRing K τ) * 0 at h2
    rw [h3, mul_zero] at h2
    linear_combination h2
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hu_inv,
      Nat.cast_add, Nat.cast_one, map_add, map_one]
    simp only [pow_succ]
    ring

private theorem shifted_pole_reduction {K : Type*} [Field K] (τ α β γ c a b ωc ωa ωb : K)
    (hca : c ≠ a) (hcb : c ≠ b) (hωc : ∀ n : ℕ, ωc + (n : K) ≠ 0)
    (uc ua ub : (PuncturedBaseRing K τ)ˣ)
    (huc : (uc : PuncturedBaseRing K τ) = xBase τ - algebraMap K _ c)
    (hua : (ua : PuncturedBaseRing K τ) = xBase τ - algebraMap K _ a)
    (hub : (ub : PuncturedBaseRing K τ) = xBase τ - algebraMap K _ b)
    (hlog : algebraMap K _ α * (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) +
        algebraMap K _ β * ↑(unitXSubOne τ)⁻¹ +
        algebraMap K _ γ * ↑(unitXSubTau τ)⁻¹ =
      algebraMap K _ ωc * ↑uc⁻¹ + algebraMap K _ ωa * ↑ua⁻¹ + algebraMap K _ ωb * ↑ub⁻¹) :
    ∀ m : ℕ, (↑uc⁻¹ : PuncturedBaseRing K τ) ^ m ∈
      Submodule.span K (Set.range (ofPolyBase τ)) ⊔ TwistedExactSubmodule τ α β γ := by
  let M : Submodule K (PuncturedBaseRing K τ) :=
    Submodule.span K (Set.range (ofPolyBase τ)) ⊔ TwistedExactSubmodule τ α β γ
  have hpoly_mem : ∀ p : K[X], ofPolyBase τ p ∈ M := fun p =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨p, rfl⟩)
  have hexact_mem : ∀ f : PuncturedBaseRing K τ, twistedExactOp τ α β γ f ∈ M := fun f =>
    Submodule.mem_sup_right ⟨f, rfl⟩
  have hduc : baseXDeriv τ (uc : PuncturedBaseRing K τ) = 1 :=
    baseXDeriv_shifted_unit τ c uc huc
  have hdua : baseXDeriv τ (ua : PuncturedBaseRing K τ) = 1 :=
    baseXDeriv_shifted_unit τ a ua hua
  have hdub : baseXDeriv τ (ub : PuncturedBaseRing K τ) = 1 :=
    baseXDeriv_shifted_unit τ b ub hub
  have hua_uc : (ua : PuncturedBaseRing K τ) = (uc : PuncturedBaseRing K τ) + algebraMap K _ (c - a) := by
    rw [hua, huc, map_sub]; ring
  have hub_uc : (ub : PuncturedBaseRing K τ) = (uc : PuncturedBaseRing K τ) + algebraMap K _ (c - b) := by
    rw [hub, huc, map_sub]; ring
  have hca_ne : c - a ≠ 0 := sub_ne_zero.mpr hca
  have hcb_ne : c - b ≠ 0 := sub_ne_zero.mpr hcb
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m₁
    · simpa using hpoly_mem 1
    · rcases m₁ with _ | k
      · let f₀ : PuncturedBaseRing K τ := (ua : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ)
        have hdf₀ : baseXDeriv τ f₀ = (ua : PuncturedBaseRing K τ) + (ub : PuncturedBaseRing K τ) := by
          dsimp [f₀]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdua, hdub]; ring
        have ha_cancel : (↑ua⁻¹ : PuncturedBaseRing K τ) * f₀ = (ub : PuncturedBaseRing K τ) := by
          dsimp [f₀]; rw [← mul_assoc, Units.inv_mul, one_mul]
        have hb_cancel : (↑ub⁻¹ : PuncturedBaseRing K τ) * f₀ = (ua : PuncturedBaseRing K τ) := by
          dsimp [f₀]
          calc (↑ub⁻¹ : PuncturedBaseRing K τ) * ((ua : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ))
              = (ua : PuncturedBaseRing K τ) * ((↑ub⁻¹ : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ)) := by ring
            _ = (ua : PuncturedBaseRing K τ) := by rw [Units.inv_mul, mul_one]
        have hc_split : (↑uc⁻¹ : PuncturedBaseRing K τ) * f₀ =
            ((uc : PuncturedBaseRing K τ) + algebraMap K _ (2 * c - a - b)) +
              algebraMap K _ ((c - a) * (c - b)) * (↑uc⁻¹ : PuncturedBaseRing K τ) := by
          have hf₀_eq : f₀ = (uc : PuncturedBaseRing K τ) *
              ((uc : PuncturedBaseRing K τ) + algebraMap K _ (2 * c - a - b)) +
              algebraMap K _ ((c - a) * (c - b)) := by
            dsimp [f₀]
            rw [hua_uc, hub_uc]
            simp only [map_sub, map_mul, map_ofNat]
            ring
          calc (↑uc⁻¹ : PuncturedBaseRing K τ) * f₀
              = ((↑uc⁻¹ : PuncturedBaseRing K τ) * (uc : PuncturedBaseRing K τ)) *
                ((uc : PuncturedBaseRing K τ) + algebraMap K _ (2 * c - a - b)) +
                algebraMap K _ ((c - a) * (c - b)) * ↑uc⁻¹ := by rw [hf₀_eq]; ring
            _ = _ := by rw [Units.inv_mul, one_mul]
        let L : PuncturedBaseRing K τ :=
          ofPolyBase τ (C (2 - ωc - ωa - ωb) * (X - C c) +
            C ((1 - ωb) * (c - a) + (1 - ωa) * (c - b) - ωc * (2 * c - a - b)))
        have hL_eq : L = algebraMap K _ (2 - ωc - ωa - ωb) * (uc : PuncturedBaseRing K τ) +
            algebraMap K _ ((1 - ωb) * (c - a) + (1 - ωa) * (c - b) - ωc * (2 * c - a - b)) := by
          have hxc : ofPolyBase τ (X - C c) = (uc : PuncturedBaseRing K τ) := by
            rw [huc, map_sub]; rfl
          dsimp [L]
          rw [map_add, map_mul, hxc]
          rfl
        have hrel : twistedExactOp τ α β γ f₀ =
            L - algebraMap K _ (ωc * (c - a) * (c - b)) * (↑uc⁻¹ : PuncturedBaseRing K τ) := by
          unfold twistedExactOp
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [hdf₀, hlog]
          calc (ua : PuncturedBaseRing K τ) + (ub : PuncturedBaseRing K τ) -
                (algebraMap K _ ωc * ↑uc⁻¹ + algebraMap K _ ωa * ↑ua⁻¹ +
                  algebraMap K _ ωb * ↑ub⁻¹) * f₀
              = (ua : PuncturedBaseRing K τ) + (ub : PuncturedBaseRing K τ) -
                (algebraMap K _ ωc * (↑uc⁻¹ * f₀) + algebraMap K _ ωa * (↑ua⁻¹ * f₀) +
                  algebraMap K _ ωb * (↑ub⁻¹ * f₀)) := by ring
            _ = _ := by
                rw [hc_split, ha_cancel, hb_cancel, hL_eq, hua_uc, hub_uc]
                simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
                ring
        have hcoeff_ne : ωc * (c - a) * (c - b) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero ?_ hca_ne) hcb_ne
          simpa using hωc 0
        have hmem_diff : algebraMap K _ (ωc * (c - a) * (c - b)) *
            (↑uc⁻¹ : PuncturedBaseRing K τ) ∈ M := by
          have h1 : L - twistedExactOp τ α β γ f₀ ∈ M :=
            M.sub_mem (hpoly_mem _) (hexact_mem f₀)
          have h2 : L - twistedExactOp τ α β γ f₀ =
              algebraMap K _ (ωc * (c - a) * (c - b)) * (↑uc⁻¹ : PuncturedBaseRing K τ) := by
            linear_combination -hrel
          rwa [← h2]
        have hsmul := M.smul_mem (ωc * (c - a) * (c - b))⁻¹ hmem_diff
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoeff_ne,
          map_one, one_mul] at hsmul
        simpa using hsmul
      · let f : PuncturedBaseRing K τ :=
          (ua : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ) *
            (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1)
        have hdf : baseXDeriv τ f =
            ((ua : PuncturedBaseRing K τ) + (ub : PuncturedBaseRing K τ)) *
              (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) -
            algebraMap K _ ((k + 1 : ℕ) : K) *
              ((ua : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ)) *
              (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) := by
          dsimp [f]
          rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, hdua, hdub,
            baseXDeriv_unit_inv_pow τ uc hduc (k + 1)]
          ring
        have ha_cancel : (↑ua⁻¹ : PuncturedBaseRing K τ) * f =
            (ub : PuncturedBaseRing K τ) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) := by
          dsimp [f]
          calc (↑ua⁻¹ : PuncturedBaseRing K τ) *
                ((ua : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ) *
                  (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1))
              = ((↑ua⁻¹ : PuncturedBaseRing K τ) * (ua : PuncturedBaseRing K τ)) *
                (ub : PuncturedBaseRing K τ) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) := by ring
            _ = _ := by rw [Units.inv_mul, one_mul]
        have hb_cancel : (↑ub⁻¹ : PuncturedBaseRing K τ) * f =
            (ua : PuncturedBaseRing K τ) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) := by
          dsimp [f]
          calc (↑ub⁻¹ : PuncturedBaseRing K τ) *
                ((ua : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ) *
                  (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1))
              = (ua : PuncturedBaseRing K τ) *
                ((↑ub⁻¹ : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ)) *
                (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) := by ring
            _ = _ := by rw [Units.inv_mul, mul_one]
        have huc_step1 : (uc : PuncturedBaseRing K τ) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) =
            (↑uc⁻¹ : PuncturedBaseRing K τ) ^ k := by
          rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
        have huc_step2 : (uc : PuncturedBaseRing K τ) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) =
            (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) := by
          rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
        have huc_sq_step2 : (uc : PuncturedBaseRing K τ) ^ 2 *
            (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) =
            (↑uc⁻¹ : PuncturedBaseRing K τ) ^ k := by
          calc (uc : PuncturedBaseRing K τ) ^ 2 * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2)
              = (uc : PuncturedBaseRing K τ) *
                ((uc : PuncturedBaseRing K τ) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2)) := by ring
            _ = (↑uc⁻¹ : PuncturedBaseRing K τ) ^ k := by rw [huc_step2, huc_step1]
        let A : K := 2 - ωa - ωb - (ωc + ((k + 1 : ℕ) : K))
        let B : K := (1 - ωb) * (c - a) + (1 - ωa) * (c - b) -
          (ωc + ((k + 1 : ℕ) : K)) * (2 * c - a - b)
        let D : K := (ωc + ((k + 1 : ℕ) : K)) * (c - a) * (c - b)
        have hrel : twistedExactOp τ α β γ f =
            algebraMap K _ A * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ k +
              algebraMap K _ B * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) -
              algebraMap K _ D * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) := by
          unfold twistedExactOp
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [hdf, hlog]
          have hc_term : (↑uc⁻¹ : PuncturedBaseRing K τ) * f =
              ((ua : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ)) *
                (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) := by
            dsimp [f]; rw [pow_succ']; ring
          have hab_expand : ((ua : PuncturedBaseRing K τ) * (ub : PuncturedBaseRing K τ)) *
              (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) =
              (↑uc⁻¹ : PuncturedBaseRing K τ) ^ k +
                algebraMap K _ (2 * c - a - b) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) +
                algebraMap K _ ((c - a) * (c - b)) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) := by
            rw [hua_uc, hub_uc]
            calc ((uc : PuncturedBaseRing K τ) + algebraMap K _ (c - a)) *
                  ((uc : PuncturedBaseRing K τ) + algebraMap K _ (c - b)) *
                  (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2)
                = (uc : PuncturedBaseRing K τ) ^ 2 * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) +
                  (algebraMap K _ (c - a) + algebraMap K _ (c - b)) *
                    ((uc : PuncturedBaseRing K τ) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2)) +
                  (algebraMap K _ (c - a) * algebraMap K _ (c - b)) *
                    (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) := by ring
              _ = _ := by
                  rw [huc_sq_step2, huc_step2, ← map_add, ← map_mul]
                  congr 2
                  · congr 2; ring
          have hlin_expand : ∀ r s : K,
              (algebraMap K _ r * (ua : PuncturedBaseRing K τ) +
                algebraMap K _ s * (ub : PuncturedBaseRing K τ)) *
                (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) =
              algebraMap K _ (r + s) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ k +
                algebraMap K _ (r * (c - a) + s * (c - b)) *
                  (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) := by
            intro r s
            rw [hua_uc, hub_uc]
            calc (algebraMap K _ r * ((uc : PuncturedBaseRing K τ) + algebraMap K _ (c - a)) +
                  algebraMap K _ s * ((uc : PuncturedBaseRing K τ) + algebraMap K _ (c - b))) *
                  (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1)
                = (algebraMap K _ r + algebraMap K _ s) *
                    ((uc : PuncturedBaseRing K τ) * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1)) +
                  (algebraMap K _ r * algebraMap K _ (c - a) +
                    algebraMap K _ s * algebraMap K _ (c - b)) *
                    (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) := by ring
              _ = _ := by rw [huc_step1, ← map_add, ← map_mul, ← map_mul, ← map_add]
          calc ((ua : PuncturedBaseRing K τ) + (ub : PuncturedBaseRing K τ)) * ↑uc⁻¹ ^ (k + 1) -
                algebraMap K _ ((k + 1 : ℕ) : K) * (↑ua * ↑ub) * ↑uc⁻¹ ^ (k + 2) -
                (algebraMap K _ ωc * ↑uc⁻¹ + algebraMap K _ ωa * ↑ua⁻¹ +
                  algebraMap K _ ωb * ↑ub⁻¹) * f
              = ((ua : PuncturedBaseRing K τ) + (ub : PuncturedBaseRing K τ)) * ↑uc⁻¹ ^ (k + 1) -
                algebraMap K _ ((k + 1 : ℕ) : K) * ((↑ua * ↑ub) * ↑uc⁻¹ ^ (k + 2)) -
                (algebraMap K _ ωc * (↑uc⁻¹ * f) + algebraMap K _ ωa * (↑ua⁻¹ * f) +
                  algebraMap K _ ωb * (↑ub⁻¹ * f)) := by ring
            _ = (algebraMap K _ (1 - ωb) * (ua : PuncturedBaseRing K τ) +
                  algebraMap K _ (1 - ωa) * (ub : PuncturedBaseRing K τ)) * ↑uc⁻¹ ^ (k + 1) -
                (algebraMap K _ ((k + 1 : ℕ) : K) + algebraMap K _ ωc) *
                  ((↑ua * ↑ub) * ↑uc⁻¹ ^ (k + 2)) := by
                rw [hc_term, ha_cancel, hb_cancel]
                simp only [map_sub, map_one]
                ring
            _ = _ := by
                rw [hlin_expand (1 - ωb) (1 - ωa), hab_expand]
                dsimp [A, B, D]
                simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
                ring
        have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero (hωc (k + 1)) hca_ne) hcb_ne
        have hk0 : (↑uc⁻¹ : PuncturedBaseRing K τ) ^ k ∈ M := ih k (by omega)
        have hk1 : (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) ∈ M := ih (k + 1) (by omega)
        have hmem_D : algebraMap K _ D * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) ∈ M := by
          have h1 : A • (↑uc⁻¹ : PuncturedBaseRing K τ) ^ k +
              B • (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) -
              twistedExactOp τ α β γ f ∈ M :=
            M.sub_mem (M.add_mem (M.smul_mem A hk0) (M.smul_mem B hk1)) (hexact_mem f)
          rw [Algebra.smul_def, Algebra.smul_def] at h1
          have h2 : algebraMap K _ A * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ k +
              algebraMap K _ B * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) -
              twistedExactOp τ α β γ f =
              algebraMap K _ D * (↑uc⁻¹ : PuncturedBaseRing K τ) ^ (k + 2) := by
            linear_combination -hrel
          rwa [← h2]
        have hsmul := M.smul_mem D⁻¹ hmem_D
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne,
          map_one, one_mul] at hsmul
        exact hsmul

private def poleGenSet {K : Type*} [CommRing K] (τ : K) : Set (PuncturedBaseRing K τ) :=
  Set.range (ofPolyBase τ) ∪
    Set.range (fun m : ℕ => (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) ^ m) ∪
    Set.range (fun m : ℕ => (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) ^ m) ∪
    Set.range (fun m : ℕ => (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) ^ m)

private theorem mul_shifted_unit_inv_mem_poleSpan {K : Type*} [Field K]
    (τ c : K) (uc : (PuncturedBaseRing K τ)ˣ)
    (huc : (uc : PuncturedBaseRing K τ) = xBase τ - algebraMap K _ c)
    (huc_mem : ∀ m : ℕ, (↑uc⁻¹ : PuncturedBaseRing K τ) ^ m ∈ Submodule.span K (poleGenSet τ))
    (hc0 : uc = unitX τ ∨ c ≠ 0)
    (hc1 : uc = unitXSubOne τ ∨ c ≠ 1)
    (hct : uc = unitXSubTau τ ∨ c ≠ τ) :
    ∀ z ∈ Submodule.span K (poleGenSet τ),
      (↑uc⁻¹ : PuncturedBaseRing K τ) * z ∈ Submodule.span K (poleGenSet τ) := by
  let S_span := Submodule.span K (poleGenSet τ)
  have hpoly_mem : ∀ p : K[X], ofPolyBase τ p ∈ S_span := fun p =>
    Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩)))
  have hunit_step : ∀ (a : K) (ua : (PuncturedBaseRing K τ)ˣ),
      (ua : PuncturedBaseRing K τ) = xBase τ - algebraMap K _ a →
      (∀ m : ℕ, (↑ua⁻¹ : PuncturedBaseRing K τ) ^ m ∈ S_span) →
      (uc = ua ∨ c ≠ a) →
      ∀ m : ℕ, (↑uc⁻¹ : PuncturedBaseRing K τ) * (↑ua⁻¹ : PuncturedBaseRing K τ) ^ m ∈ S_span := by
    intro a ua hua hua_mem hca m
    rcases hca with rfl | hne
    · rw [← pow_succ']
      exact huc_mem (m + 1)
    · induction m with
      | zero => simpa using huc_mem 1
      | succ k ih =>
        have hdiff_ne : c - a ≠ 0 := sub_ne_zero.mpr hne
        have hsplit : (↑uc⁻¹ : PuncturedBaseRing K τ) * (↑ua⁻¹ : PuncturedBaseRing K τ) =
            algebraMap K _ (c - a)⁻¹ *
              ((↑uc⁻¹ : PuncturedBaseRing K τ) - (↑ua⁻¹ : PuncturedBaseRing K τ)) := by
          have hsub : (ua : PuncturedBaseRing K τ) - (uc : PuncturedBaseRing K τ) =
              algebraMap K _ (c - a) := by
            rw [hua, huc, map_sub]; ring
          have h1 : algebraMap K (PuncturedBaseRing K τ) (c - a) *
              ((↑uc⁻¹ : PuncturedBaseRing K τ) * ↑ua⁻¹) =
              (↑uc⁻¹ : PuncturedBaseRing K τ) - ↑ua⁻¹ := by
            rw [← hsub]
            calc ((ua : PuncturedBaseRing K τ) - ↑uc) * (↑uc⁻¹ * ↑ua⁻¹)
                = (↑uc⁻¹ : PuncturedBaseRing K τ) * (↑ua * ↑ua⁻¹) -
                  (↑uc * ↑uc⁻¹) * ↑ua⁻¹ := by ring
              _ = _ := by rw [Units.mul_inv, Units.mul_inv, mul_one, one_mul]
          calc (↑uc⁻¹ : PuncturedBaseRing K τ) * ↑ua⁻¹
              = (algebraMap K _ (c - a)⁻¹ * algebraMap K _ (c - a)) * (↑uc⁻¹ * ↑ua⁻¹) := by
                rw [← map_mul, inv_mul_cancel₀ hdiff_ne, map_one, one_mul]
            _ = algebraMap K _ (c - a)⁻¹ * (algebraMap K _ (c - a) * (↑uc⁻¹ * ↑ua⁻¹)) := by ring
            _ = _ := by rw [h1]
        have hstep : (↑uc⁻¹ : PuncturedBaseRing K τ) * (↑ua⁻¹ : PuncturedBaseRing K τ) ^ (k + 1) =
            (c - a)⁻¹ • ((↑uc⁻¹ : PuncturedBaseRing K τ) * (↑ua⁻¹ : PuncturedBaseRing K τ) ^ k -
              (↑ua⁻¹ : PuncturedBaseRing K τ) ^ (k + 1)) := by
          rw [Algebra.smul_def, pow_succ]
          calc (↑uc⁻¹ : PuncturedBaseRing K τ) *
                ((↑ua⁻¹ : PuncturedBaseRing K τ) ^ k * (↑ua⁻¹ : PuncturedBaseRing K τ))
              = ((↑uc⁻¹ : PuncturedBaseRing K τ) * (↑ua⁻¹ : PuncturedBaseRing K τ)) *
                (↑ua⁻¹ : PuncturedBaseRing K τ) ^ k := by ring
            _ = algebraMap K _ (c - a)⁻¹ *
                  (((↑uc⁻¹ : PuncturedBaseRing K τ) - (↑ua⁻¹ : PuncturedBaseRing K τ)) *
                    (↑ua⁻¹ : PuncturedBaseRing K τ) ^ k) := by rw [hsplit]; ring
            _ = algebraMap K _ (c - a)⁻¹ *
                  ((↑uc⁻¹ : PuncturedBaseRing K τ) * (↑ua⁻¹ : PuncturedBaseRing K τ) ^ k -
                    (↑ua⁻¹ : PuncturedBaseRing K τ) ^ (k + 1)) := by rw [pow_succ]; ring
        rw [hstep]
        exact S_span.smul_mem (c - a)⁻¹ (S_span.sub_mem ih (hua_mem (k + 1)))
  intro z hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · intro g hg
    rcases hg with ((⟨p, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
    · let r := p.eval c
      have hdvd : X - C c ∣ p - C r := by
        dsimp [r]
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_C, sub_self]
      rcases hdvd with ⟨q, hq⟩
      have hp_eq : p = (X - C c) * q + C r := by linear_combination hq
      have hmap_xc : ofPolyBase τ (X - C c) = (uc : PuncturedBaseRing K τ) := by
        rw [huc, map_sub]
        rfl
      have hprod : (↑uc⁻¹ : PuncturedBaseRing K τ) * ofPolyBase τ p =
          ofPolyBase τ q + r • (↑uc⁻¹ : PuncturedBaseRing K τ) ^ 1 := by
        rw [hp_eq, map_add, map_mul, hmap_xc, Algebra.smul_def, pow_one]
        have hC : ofPolyBase τ (C r) = algebraMap K _ r := rfl
        rw [hC]
        calc (↑uc⁻¹ : PuncturedBaseRing K τ) *
              ((uc : PuncturedBaseRing K τ) * ofPolyBase τ q + algebraMap K _ r)
            = ((↑uc⁻¹ : PuncturedBaseRing K τ) * (uc : PuncturedBaseRing K τ)) * ofPolyBase τ q +
              algebraMap K _ r * (↑uc⁻¹ : PuncturedBaseRing K τ) := by ring
          _ = _ := by rw [Units.inv_mul, one_mul]
      rw [hprod]
      exact S_span.add_mem (hpoly_mem q) (S_span.smul_mem r (huc_mem 1))
    · exact hunit_step 0 (unitX τ) (by dsimp [unitX]; simp)
        (fun n => Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨n, rfl⟩)))) hc0 m
    · exact hunit_step 1 (unitXSubOne τ) (by dsimp [unitXSubOne]; simp)
        (fun n => Submodule.subset_span (Or.inl (Or.inr ⟨n, rfl⟩))) hc1 m
    · exact hunit_step τ (unitXSubTau τ) rfl
        (fun n => Submodule.subset_span (Or.inr ⟨n, rfl⟩)) hct m
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact S_span.add_mem hx hy
  · intro r x _ hx
    rw [Algebra.smul_def, ← mul_assoc, mul_comm (↑uc⁻¹ : PuncturedBaseRing K τ),
      mul_assoc, ← Algebra.smul_def]
    exact S_span.smul_mem r hx

private theorem puncturedBase_mod_poly {K : Type*} [Field K]
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (α β γ : K)
    (hα : ∀ n : ℕ, α + (n : K) ≠ 0)
    (hβ : ∀ n : ℕ, β + (n : K) ≠ 0)
    (hγ : ∀ n : ℕ, γ + (n : K) ≠ 0)
    (z : PuncturedBaseRing K τ) :
    ∃ P : K[X], z - ofPolyBase τ P ∈ TwistedExactSubmodule τ α β γ := by
  let S_span := Submodule.span K (poleGenSet τ)
  have hmul0 : ∀ w ∈ S_span, (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * w ∈ S_span :=
    mul_shifted_unit_inv_mem_poleSpan τ 0 (unitX τ) (by dsimp [unitX]; simp)
      (fun m => Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨m, rfl⟩))))
      (Or.inl rfl) (Or.inr zero_ne_one) (Or.inr (Ne.symm hτ0))
  have hmul1 : ∀ w ∈ S_span, (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) * w ∈ S_span :=
    mul_shifted_unit_inv_mem_poleSpan τ 1 (unitXSubOne τ) (by dsimp [unitXSubOne]; simp)
      (fun m => Submodule.subset_span (Or.inl (Or.inr ⟨m, rfl⟩)))
      (Or.inr one_ne_zero) (Or.inl rfl) (Or.inr (Ne.symm hτ1))
  have hmult : ∀ w ∈ S_span, (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) * w ∈ S_span :=
    mul_shifted_unit_inv_mem_poleSpan τ τ (unitXSubTau τ) rfl
      (fun m => Submodule.subset_span (Or.inr ⟨m, rfl⟩))
      (Or.inr hτ0) (Or.inr hτ1) (Or.inl rfl)
  have hbranchInv : branchInv τ =
      (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * ↑(unitXSubOne τ)⁻¹ * ↑(unitXSubTau τ)⁻¹ := by
    have hprod : ((unitX τ : PuncturedBaseRing K τ) * ↑(unitXSubOne τ) * ↑(unitXSubTau τ)) *
        branchInv τ = 1 := xBase_factors_mul_branchInv τ
    calc branchInv τ
        = ((↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * ↑(unitXSubOne τ)⁻¹ * ↑(unitXSubTau τ)⁻¹) *
          (((unitX τ : PuncturedBaseRing K τ) * ↑(unitXSubOne τ) * ↑(unitXSubTau τ)) *
            branchInv τ) := by
          calc branchInv τ
              = ((↑(unitX τ)⁻¹ * ↑(unitX τ)) * (↑(unitXSubOne τ)⁻¹ * ↑(unitXSubOne τ)) *
                  (↑(unitXSubTau τ)⁻¹ * ↑(unitXSubTau τ))) * branchInv τ := by
                rw [Units.inv_mul, Units.inv_mul, Units.inv_mul, mul_one, mul_one, one_mul]
            _ = _ := by ring
      _ = _ := by rw [hprod, mul_one]
  have hpow_mem : ∀ (n : ℕ) (p : K[X]), ofPolyBase τ p * (branchInv τ) ^ n ∈ S_span := by
    intro n
    induction n with
    | zero =>
      intro p
      rw [pow_zero, mul_one]
      exact Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩)))
    | succ k ih =>
      intro p
      have hw := ih p
      have h1 : (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) *
          (ofPolyBase τ p * branchInv τ ^ k) ∈ S_span := hmult _ hw
      have h2 : (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) *
          (↑(unitXSubTau τ)⁻¹ * (ofPolyBase τ p * branchInv τ ^ k)) ∈ S_span := hmul1 _ h1
      have h3 : (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) *
          (↑(unitXSubOne τ)⁻¹ * (↑(unitXSubTau τ)⁻¹ * (ofPolyBase τ p * branchInv τ ^ k))) ∈
          S_span := hmul0 _ h2
      have hcomm : ofPolyBase τ p * (branchInv τ) ^ (k + 1) =
          (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * (↑(unitXSubOne τ)⁻¹ * (↑(unitXSubTau τ)⁻¹ *
            (ofPolyBase τ p * branchInv τ ^ k))) := by
        rw [pow_succ, ← mul_assoc]
        conv_lhs => rhs; rw [hbranchInv]
        ring
      rwa [hcomm]
  have hz_span : z ∈ S_span := by
    rcases IsLocalization.surj (Submonoid.powers (branchPoly τ)) z with ⟨⟨p, ⟨_, ⟨n, rfl⟩⟩⟩, hzp⟩
    dsimp only [] at hzp
    have hbinv_pow : ofPolyBase τ (branchPoly τ ^ n) * (branchInv τ) ^ n = 1 := by
      rw [map_pow, ← mul_pow, branchPoly_mul_branchInv, one_pow]
    have hz_eq : z = ofPolyBase τ p * (branchInv τ) ^ n := by
      calc z = z * (ofPolyBase τ (branchPoly τ ^ n) * (branchInv τ) ^ n) := by
            rw [hbinv_pow, mul_one]
        _ = (z * ofPolyBase τ (branchPoly τ ^ n)) * (branchInv τ) ^ n := by ring
        _ = ofPolyBase τ p * (branchInv τ) ^ n := by rw [hzp]
    rw [hz_eq]
    exact hpow_mem n p
  let M := Submodule.span K (Set.range (ofPolyBase τ)) ⊔ TwistedExactSubmodule τ α β γ
  have hle : S_span ≤ M := by
    rw [Submodule.span_le]
    intro g hg
    rcases hg with ((⟨p, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨p, rfl⟩)
    · exact shifted_pole_reduction τ α β γ 0 1 τ α β γ zero_ne_one (Ne.symm hτ0) hα
        (unitX τ) (unitXSubOne τ) (unitXSubTau τ)
        (by dsimp [unitX]; simp) (by dsimp [unitXSubOne]; simp) rfl rfl m
    · exact shifted_pole_reduction τ α β γ 1 0 τ β α γ one_ne_zero (Ne.symm hτ1) hβ
        (unitXSubOne τ) (unitX τ) (unitXSubTau τ)
        (by dsimp [unitXSubOne]; simp) (by dsimp [unitX]; simp) rfl (by ring) m
    · exact shifted_pole_reduction τ α β γ τ 0 1 γ α β hτ0 hτ1 hγ
        (unitXSubTau τ) (unitX τ) (unitXSubOne τ)
        rfl (by dsimp [unitX]; simp) (by dsimp [unitXSubOne]; simp) (by ring) m
  have hz_M : z ∈ M := hle hz_span
  rcases Submodule.mem_sup.mp hz_M with ⟨y, hy, e, he, rfl⟩
  have hy_poly : ∃ P : K[X], y = ofPolyBase τ P := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨P, rfl⟩; exact ⟨P, rfl⟩
    · exact ⟨0, (map_zero _).symm⟩
    · rintro _ _ _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩; exact ⟨P₁ + P₂, (map_add _ P₁ P₂).symm⟩
    · rintro c _ _ ⟨P, rfl⟩
      refine ⟨C c * P, ?_⟩
      rw [map_mul, Algebra.smul_def]
      rfl
  rcases hy_poly with ⟨P, rfl⟩
  refine ⟨P, ?_⟩
  simpa using he

private theorem poly_mod_twoSpan {K : Type*} [Field K] [CharZero K]
    (τ α β γ : K) (hsum : ∀ n : ℕ, (n : K) + 3 - α - β - γ ≠ 0) :
    ∀ P : K[X], ∃ c₀ c₁ : K,
      ofPolyBase τ P - (algebraMap K _ c₀ + algebraMap K _ c₁ * xBase τ) ∈
        TwistedExactSubmodule τ α β γ := by
  have hdeg : ∀ d : ℕ, ∀ P : K[X], P.natDegree = d →
      ∃ c₀ c₁ : K,
        ofPolyBase τ P - (algebraMap K _ c₀ + algebraMap K _ c₁ * xBase τ) ∈
          TwistedExactSubmodule τ α β γ := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro P hPd
      by_cases hd1 : d ≤ 1
      · refine ⟨P.coeff 0, P.coeff 1, ?_⟩
        have hP_eq : P = C (P.coeff 0) + C (P.coeff 1) * X := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp
          · have hgt : P.natDegree < n + 2 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
              Polynomial.coeff_C, Polynomial.coeff_X]
            have hne1 : (1 : ℕ) ≠ n + 2 := by omega
            have hne0 : n + 2 ≠ 0 := by omega
            simp only [hne0, hne1, ↓reduceIte, mul_zero, add_zero]
        have hmap : ofPolyBase τ P =
            algebraMap K _ (P.coeff 0) + algebraMap K _ (P.coeff 1) * xBase τ := by
          conv_lhs => rw [hP_eq]
          rw [map_add, map_mul]
          rfl
        rw [hmap, sub_self]
        exact (TwistedExactSubmodule τ α β γ).zero_mem
      · let k : ℕ := d - 2
        have hk_eq : d = k + 2 := by omega
        have hXk_ne : (X : K[X]) ^ k ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
        have hXk_deg : ((X : K[X]) ^ k).natDegree = k := Polynomial.natDegree_X_pow k
        have hXk_lc : ((X : K[X]) ^ k).leadingCoeff = 1 := by
          rw [Polynomial.leadingCoeff, hXk_deg, Polynomial.coeff_X_pow_self]
        have hsum_k : ((((X : K[X]) ^ k).natDegree : K) + 3 - α - β - γ) ≠ 0 := by
          rw [hXk_deg]; exact hsum k
        rcases polyTwistedBranchOp_deg_and_lc τ α β γ hXk_ne hsum_k with ⟨hR_deg, hR_top⟩
        rw [hXk_deg] at hR_deg hR_top
        rw [hXk_lc, mul_one] at hR_top
        let R := polyTwistedBranchOp τ α β γ ((X : K[X]) ^ k)
        change R.natDegree = k + 2 at hR_deg
        let denom : K := (k : K) + 3 - α - β - γ
        have hdenom_ne : denom ≠ 0 := hsum k
        let lam : K := P.coeff (k + 2) / denom
        let P' : K[X] := P - C lam * R
        have hR_mem : ofPolyBase τ R ∈ TwistedExactSubmodule τ α β γ := by
          rw [ofPolyBase_polyTwistedBranchOp]
          exact ⟨ofPolyBase τ (branchPoly τ * X ^ k), rfl⟩
        have hClam : ofPolyBase τ (C lam) = algebraMap K _ lam := rfl
        by_cases hP'0 : P' = 0
        · refine ⟨0, 0, ?_⟩
          have hP_eq : P = C lam * R := sub_eq_zero.mp hP'0
          rw [map_zero, zero_mul, add_zero, sub_zero, hP_eq, map_mul, hClam,
            ← Algebra.smul_def]
          exact (TwistedExactSubmodule τ α β γ).smul_mem lam hR_mem
        · have hP'_lt : P'.natDegree < d := by
            have hle : P'.natDegree ≤ k + 1 := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
              intro n hn
              dsimp [P']
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              by_cases hnk : n = k + 2
              · subst hnk
                change P.coeff (k + 2) - lam * R.coeff (k + 2) = 0
                rw [hR_top]
                dsimp [lam, denom]
                rw [div_mul_cancel₀ _ hdenom_ne, sub_self]
              · have hn_gt : k + 2 < n := by omega
                have hPn : P.coeff n = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                have hRn : R.coeff n = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                rw [hPn, hRn, mul_zero, sub_zero]
            omega
          rcases ih P'.natDegree hP'_lt P' rfl with ⟨c₀, c₁, hc⟩
          refine ⟨c₀, c₁, ?_⟩
          have hsplit : ofPolyBase τ P - (algebraMap K _ c₀ + algebraMap K _ c₁ * xBase τ) =
              (ofPolyBase τ P' - (algebraMap K _ c₀ + algebraMap K _ c₁ * xBase τ)) +
                lam • ofPolyBase τ R := by
            dsimp [P']
            rw [map_sub, map_mul, hClam, Algebra.smul_def]
            ring
          rw [hsplit]
          exact (TwistedExactSubmodule τ α β γ).add_mem hc
            ((TwistedExactSubmodule τ α β γ).smul_mem lam hR_mem)
  exact fun P => hdeg P.natDegree P rfl

private theorem twistedBasis_linearIndependent {K : Type*} [Field K] [CharZero K]
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (α β γ : K)
    (hα : ∀ n : ℕ, α + (n : K) ≠ 0)
    (hβ : ∀ n : ℕ, β + (n : K) ≠ 0)
    (hγ : ∀ n : ℕ, γ + (n : K) ≠ 0)
    (hsum : ∀ n : ℕ, (n : K) + 3 - α - β - γ ≠ 0)
    (c₀ c₁ : K)
    (hmem : algebraMap K _ c₀ + algebraMap K _ c₁ * xBase τ ∈ TwistedExactSubmodule τ α β γ) :
    c₀ = 0 ∧ c₁ = 0 := by
  let L : K[X] := C c₀ + C c₁ * X
  have hL_map : ofPolyBase τ L = algebraMap K _ c₀ + algebraMap K _ c₁ * xBase τ := by
    dsimp [L, xBase]
    rw [map_add, map_mul]
    rfl
  rcases hmem with ⟨f, hf⟩
  rw [← hL_map] at hf
  have hno_nonzero : ∀ m : ℕ, ∀ (Q : K[X]) (a b d : ℕ),
      a + b + d = m → Q ≠ 0 →
      twistedExactOp τ α β γ
        (ofPolyBase τ Q * (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) ^ a *
          (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) ^ b *
          (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) ^ d) = ofPolyBase τ L →
      False := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro Q a b d habd hQ heq
      let u0 := unitX τ
      let u1 := unitXSubOne τ
      let ut := unitXSubTau τ
      have hdu0 : baseXDeriv τ (u0 : PuncturedBaseRing K τ) = 1 :=
        baseXDeriv_shifted_unit τ 0 u0 (by dsimp [u0, unitX]; simp)
      have hdu1 : baseXDeriv τ (u1 : PuncturedBaseRing K τ) = 1 :=
        baseXDeriv_shifted_unit τ 1 u1 (by dsimp [u1, unitXSubOne]; simp)
      have hdut : baseXDeriv τ (ut : PuncturedBaseRing K τ) = 1 :=
        baseXDeriv_shifted_unit τ τ ut rfl
      have hu0_map : (u0 : PuncturedBaseRing K τ) = ofPolyBase τ X := rfl
      have hu1_map : (u1 : PuncturedBaseRing K τ) = ofPolyBase τ (X - 1) := by
        dsimp [u1, unitXSubOne, xBase]; rw [map_sub, map_one]
      have hut_map : (ut : PuncturedBaseRing K τ) = ofPolyBase τ (X - C τ) := by
        dsimp [ut, unitXSubTau, xBase]
        rw [map_sub]
        rfl
      let U : PuncturedBaseRing K τ :=
        (u0 : PuncturedBaseRing K τ) ^ (a + 1) * (u1 : PuncturedBaseRing K τ) ^ (b + 1) *
          (ut : PuncturedBaseRing K τ) ^ (d + 1)
      have hmul_eq : twistedExactOp τ α β γ
          (ofPolyBase τ Q * (↑u0⁻¹ : PuncturedBaseRing K τ) ^ a *
            (↑u1⁻¹ : PuncturedBaseRing K τ) ^ b *
            (↑ut⁻¹ : PuncturedBaseRing K τ) ^ d) * U = ofPolyBase τ L * U :=
        congrArg (fun z => z * U) heq
      have hlhs : twistedExactOp τ α β γ
          (ofPolyBase τ Q * (↑u0⁻¹ : PuncturedBaseRing K τ) ^ a *
            (↑u1⁻¹ : PuncturedBaseRing K τ) ^ b *
            (↑ut⁻¹ : PuncturedBaseRing K τ) ^ d) * U =
          ofPolyBase τ
            (Polynomial.derivative Q * X * (X - 1) * (X - C τ) -
              C (α + (a : K)) * Q * (X - 1) * (X - C τ) -
              C (β + (b : K)) * Q * X * (X - C τ) -
              C (γ + (d : K)) * Q * X * (X - 1)) := by
        unfold twistedExactOp
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
          baseXDeriv_ofPolyBase,
          baseXDeriv_unit_inv_pow τ u0 hdu0 a,
          baseXDeriv_unit_inv_pow τ u1 hdu1 b,
          baseXDeriv_unit_inv_pow τ ut hdut d]
        simp only [smul_eq_mul]
        have hc0_succ : (↑u0⁻¹ : PuncturedBaseRing K τ) ^ a * (u0 : PuncturedBaseRing K τ) ^ (a + 1) =
            (u0 : PuncturedBaseRing K τ) := unit_inv_pow_mul_pow_succ u0 a
        have hc1_succ : (↑u1⁻¹ : PuncturedBaseRing K τ) ^ b * (u1 : PuncturedBaseRing K τ) ^ (b + 1) =
            (u1 : PuncturedBaseRing K τ) := unit_inv_pow_mul_pow_succ u1 b
        have hct_succ : (↑ut⁻¹ : PuncturedBaseRing K τ) ^ d * (ut : PuncturedBaseRing K τ) ^ (d + 1) =
            (ut : PuncturedBaseRing K τ) := unit_inv_pow_mul_pow_succ ut d
        have hc0_same : (↑u0⁻¹ : PuncturedBaseRing K τ) ^ (a + 1) *
            (u0 : PuncturedBaseRing K τ) ^ (a + 1) = 1 := unit_inv_pow_mul_pow_same u0 (a + 1)
        have hc1_same : (↑u1⁻¹ : PuncturedBaseRing K τ) ^ (b + 1) *
            (u1 : PuncturedBaseRing K τ) ^ (b + 1) = 1 := unit_inv_pow_mul_pow_same u1 (b + 1)
        have hct_same : (↑ut⁻¹ : PuncturedBaseRing K τ) ^ (d + 1) *
            (ut : PuncturedBaseRing K τ) ^ (d + 1) = 1 := unit_inv_pow_mul_pow_same ut (d + 1)
        have hstep : ((ofPolyBase τ Q * (↑u0⁻¹ ^ a) * (↑u1⁻¹ ^ b) *
            (-algebraMap K _ (d : K) * ↑ut⁻¹ ^ (d + 1)) +
          (↑ut⁻¹ ^ d) * (ofPolyBase τ Q * (↑u0⁻¹ ^ a) * (-algebraMap K _ (b : K) * ↑u1⁻¹ ^ (b + 1)) +
            (↑u1⁻¹ ^ b) * (ofPolyBase τ Q * (-algebraMap K _ (a : K) * ↑u0⁻¹ ^ (a + 1)) +
              (↑u0⁻¹ ^ a) * ofPolyBase τ (Polynomial.derivative Q)))) -
          (algebraMap K _ α * ↑u0⁻¹ + algebraMap K _ β * ↑u1⁻¹ + algebraMap K _ γ * ↑ut⁻¹) *
            (ofPolyBase τ Q * ↑u0⁻¹ ^ a * ↑u1⁻¹ ^ b * ↑ut⁻¹ ^ d)) * U =
          ofPolyBase τ (Polynomial.derivative Q) * (u0 : PuncturedBaseRing K τ) * ↑u1 * ↑ut -
            (algebraMap K _ α + algebraMap K _ (a : K)) * ofPolyBase τ Q * ↑u1 * ↑ut -
            (algebraMap K _ β + algebraMap K _ (b : K)) * ofPolyBase τ Q * ↑u0 * ↑ut -
            (algebraMap K _ γ + algebraMap K _ (d : K)) * ofPolyBase τ Q * ↑u0 * ↑u1 := by
          dsimp [U]
          have hp0 : (↑u0⁻¹ : PuncturedBaseRing K τ) * ↑u0⁻¹ ^ a = ↑u0⁻¹ ^ (a + 1) :=
            (pow_succ' _ a).symm
          have hp1 : (↑u1⁻¹ : PuncturedBaseRing K τ) * ↑u1⁻¹ ^ b = ↑u1⁻¹ ^ (b + 1) :=
            (pow_succ' _ b).symm
          have hpt : (↑ut⁻¹ : PuncturedBaseRing K τ) * ↑ut⁻¹ ^ d = ↑ut⁻¹ ^ (d + 1) :=
            (pow_succ' _ d).symm
          linear_combination
            (ofPolyBase τ (Polynomial.derivative Q) * ↑u1 * ↑ut -
              (algebraMap K _ β + algebraMap K _ (b : K)) * ofPolyBase τ Q * ↑ut -
              (algebraMap K _ γ + algebraMap K _ (d : K)) * ofPolyBase τ Q * ↑u1) * hc0_succ +
            (ofPolyBase τ (Polynomial.derivative Q) * (↑u0⁻¹ ^ a * ↑u0 ^ (a + 1)) * ↑ut -
              (algebraMap K _ α + algebraMap K _ (a : K)) * ofPolyBase τ Q * ↑ut -
              (algebraMap K _ γ + algebraMap K _ (d : K)) * ofPolyBase τ Q *
                (↑u0⁻¹ ^ a * ↑u0 ^ (a + 1))) * hc1_succ +
            (ofPolyBase τ (Polynomial.derivative Q) * (↑u0⁻¹ ^ a * ↑u0 ^ (a + 1)) *
                (↑u1⁻¹ ^ b * ↑u1 ^ (b + 1)) -
              (algebraMap K _ α + algebraMap K _ (a : K)) * ofPolyBase τ Q *
                (↑u1⁻¹ ^ b * ↑u1 ^ (b + 1)) -
              (algebraMap K _ β + algebraMap K _ (b : K)) * ofPolyBase τ Q *
                (↑u0⁻¹ ^ a * ↑u0 ^ (a + 1))) * hct_succ -
            ((algebraMap K _ α + algebraMap K _ (a : K)) * ofPolyBase τ Q *
                (↑u1⁻¹ ^ b * ↑u1 ^ (b + 1)) * (↑ut⁻¹ ^ d * ↑ut ^ (d + 1))) * hc0_same -
            ((algebraMap K _ β + algebraMap K _ (b : K)) * ofPolyBase τ Q *
                (↑u0⁻¹ ^ a * ↑u0 ^ (a + 1)) * (↑ut⁻¹ ^ d * ↑ut ^ (d + 1))) * hc1_same -
            ((algebraMap K _ γ + algebraMap K _ (d : K)) * ofPolyBase τ Q *
                (↑u0⁻¹ ^ a * ↑u0 ^ (a + 1)) * (↑u1⁻¹ ^ b * ↑u1 ^ (b + 1))) * hct_same -
            (algebraMap K _ α * ofPolyBase τ Q * ↑u0 ^ (a + 1) *
                (↑u1⁻¹ ^ b * ↑u1 ^ (b + 1)) * (↑ut⁻¹ ^ d * ↑ut ^ (d + 1))) * hp0 -
            (algebraMap K _ β * ofPolyBase τ Q * (↑u0⁻¹ ^ a * ↑u0 ^ (a + 1)) *
                ↑u1 ^ (b + 1) * (↑ut⁻¹ ^ d * ↑ut ^ (d + 1))) * hp1 -
            (algebraMap K _ γ * ofPolyBase τ Q * (↑u0⁻¹ ^ a * ↑u0 ^ (a + 1)) *
                (↑u1⁻¹ ^ b * ↑u1 ^ (b + 1)) * ↑ut ^ (d + 1)) * hpt
        change ((ofPolyBase τ Q * ↑u0⁻¹ ^ a * ↑u1⁻¹ ^ b * (-algebraMap K _ (d : K) * ↑ut⁻¹ ^ (d + 1)) +
          ↑ut⁻¹ ^ d * (ofPolyBase τ Q * ↑u0⁻¹ ^ a * (-algebraMap K _ (b : K) * ↑u1⁻¹ ^ (b + 1)) +
            ↑u1⁻¹ ^ b * (ofPolyBase τ Q * (-algebraMap K _ (a : K) * ↑u0⁻¹ ^ (a + 1)) +
              ↑u0⁻¹ ^ a * ofPolyBase τ (Polynomial.derivative Q)))) -
          (algebraMap K _ α * ↑u0⁻¹ + algebraMap K _ β * ↑u1⁻¹ + algebraMap K _ γ * ↑ut⁻¹) *
            (ofPolyBase τ Q * ↑u0⁻¹ ^ a * ↑u1⁻¹ ^ b * ↑ut⁻¹ ^ d)) * U = _
        rw [hstep, hu0_map, hu1_map, hut_map]
        have hC : ∀ r : K, algebraMap K (PuncturedBaseRing K τ) r = ofPolyBase τ (C r) :=
          IsScalarTower.algebraMap_apply K K[X] (PuncturedBaseRing K τ)
        rw [← map_add, ← map_add, ← map_add, hC, hC, hC]
        simp only [← map_mul, ← map_sub]
      have hrhs : ofPolyBase τ L * U =
          ofPolyBase τ (L * X ^ (a + 1) * (X - 1) ^ (b + 1) * (X - C τ) ^ (d + 1)) := by
        dsimp [U]
        rw [hu0_map, hu1_map, hut_map]
        simp only [← map_pow, ← map_mul, mul_assoc]
      rw [hlhs, hrhs] at hmul_eq
      have hpoly_eq := ofPolyBase_injective τ hmul_eq
      have hQ0 : Q.eval 0 = 0 := by
        have hev := congrArg (Polynomial.eval 0) hpoly_eq
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
          zero_pow (Nat.succ_ne_zero a)] at hev
        have hsimp : -(α + (a : K)) * Q.eval 0 * (-1) * (-τ) = 0 := by
          linear_combination hev
        have hfac : ((α + (a : K)) * (-τ)) * Q.eval 0 = 0 := by
          linear_combination hsimp
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hα a) (neg_ne_zero.mpr hτ0))
      have hQ1 : Q.eval 1 = 0 := by
        have hev := congrArg (Polynomial.eval 1) hpoly_eq
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, sub_self,
          zero_pow (Nat.succ_ne_zero b)] at hev
        have hsimp : -(β + (b : K)) * Q.eval 1 * 1 * (1 - τ) = 0 := by
          linear_combination hev
        have hfac : (-(β + (b : K)) * (1 - τ)) * Q.eval 1 = 0 := by
          linear_combination hsimp
        refine (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr (hβ b)) ?_)
        exact sub_ne_zero.mpr (Ne.symm hτ1)
      have hQt : Q.eval τ = 0 := by
        have hev := congrArg (Polynomial.eval τ) hpoly_eq
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, sub_self,
          zero_pow (Nat.succ_ne_zero d)] at hev
        have hsimp : -(γ + (d : K)) * Q.eval τ * τ * (τ - 1) = 0 := by
          linear_combination hev
        have hfac : (-(γ + (d : K)) * τ * (τ - 1)) * Q.eval τ = 0 := by
          linear_combination hsimp
        exact (mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hγ d)) hτ0) (sub_ne_zero.mpr hτ1))
      have hdvd0 : X ∣ Q := by
        have h0 : X - C 0 ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ0
        simpa using h0
      have hdvd1 : X - 1 ∣ Q := by
        have h1 : X - C 1 ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ1
        simpa using h1
      have hdvdt : X - C τ ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQt
      rcases a with _ | a'
      · rcases b with _ | b'
        · rcases d with _ | d'
          · rcases hdvd0 with ⟨Qa, hQa⟩
            have hQa1 : Qa.eval 1 = 0 := by
              rw [hQa, Polynomial.eval_mul, Polynomial.eval_X, one_mul] at hQ1
              exact hQ1
            have hdvdQa1 : X - 1 ∣ Qa := by
              have h1 : X - C 1 ∣ Qa := Polynomial.dvd_iff_isRoot.mpr hQa1
              simpa using h1
            rcases hdvdQa1 with ⟨Qb, hQb⟩
            have hQbt : Qb.eval τ = 0 := by
              simp only [hQa, hQb, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_one] at hQt
              have hfac : (τ * (τ - 1)) * Qb.eval τ = 0 := by linear_combination hQt
              exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hτ0 (sub_ne_zero.mpr hτ1))
            rcases Polynomial.dvd_iff_isRoot.mpr hQbt with ⟨Q₃, hQ₃⟩
            have hQ_branch : Q = branchPoly τ * Q₃ := by
              rw [hQa, hQb, hQ₃]; unfold branchPoly; ring
            have hQ₃_ne : Q₃ ≠ 0 := by
              intro h0; apply hQ; rw [hQ_branch, h0, mul_zero]
            simp only [pow_zero, mul_one] at heq
            rw [hQ_branch, ← ofPolyBase_polyTwistedBranchOp] at heq
            have hL_op := ofPolyBase_injective τ heq
            rcases polyTwistedBranchOp_deg_and_lc τ α β γ hQ₃_ne (hsum Q₃.natDegree) with ⟨_, htop⟩
            have htop_ne : (polyTwistedBranchOp τ α β γ Q₃).coeff (Q₃.natDegree + 2) ≠ 0 := by
              rw [htop]
              exact mul_ne_zero (hsum Q₃.natDegree) (Polynomial.leadingCoeff_ne_zero.mpr hQ₃_ne)
            have hL_zero : L.coeff (Q₃.natDegree + 2) = 0 := by
              dsimp [L]
              have hne1 : (1 : ℕ) ≠ Q₃.natDegree + 2 := by omega
              have hne0 : Q₃.natDegree + 2 ≠ 0 := by omega
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
                Polynomial.coeff_C, Polynomial.coeff_X, hne0, hne1, ↓reduceIte,
                mul_zero, add_zero]
            rw [hL_op] at htop_ne
            exact htop_ne hL_zero
          · rcases hdvdt with ⟨Qd, hQd⟩
            have hQd_ne : Qd ≠ 0 := by intro h0; apply hQ; rw [hQd, h0, mul_zero]
            refine ih (0 + 0 + d') (by omega) Qd 0 0 d' rfl hQd_ne ?_
            have hcancel : ofPolyBase τ Q * (↑ut⁻¹ : PuncturedBaseRing K τ) ^ (d' + 1) =
                ofPolyBase τ Qd * (↑ut⁻¹ : PuncturedBaseRing K τ) ^ d' := by
              rw [hQd, map_mul, ← hut_map, pow_succ']
              calc ((ut : PuncturedBaseRing K τ) * ofPolyBase τ Qd) * (↑ut⁻¹ * ↑ut⁻¹ ^ d')
                  = ofPolyBase τ Qd * (↑ut * ↑ut⁻¹) * ↑ut⁻¹ ^ d' := by ring
                _ = _ := by rw [Units.mul_inv, mul_one]
            simp only [pow_zero, mul_one] at heq ⊢
            change twistedExactOp τ α β γ (ofPolyBase τ Q * (↑ut⁻¹ : PuncturedBaseRing K τ) ^ (d' + 1)) = _ at heq
            rwa [hcancel] at heq
        · rcases hdvd1 with ⟨Qb, hQb⟩
          have hQb_ne : Qb ≠ 0 := by intro h0; apply hQ; rw [hQb, h0, mul_zero]
          refine ih (0 + b' + d) (by omega) Qb 0 b' d rfl hQb_ne ?_
          have hcancel : ofPolyBase τ Q * (↑u1⁻¹ : PuncturedBaseRing K τ) ^ (b' + 1) =
              ofPolyBase τ Qb * (↑u1⁻¹ : PuncturedBaseRing K τ) ^ b' := by
            rw [hQb, map_mul, ← hu1_map, pow_succ']
            calc ((u1 : PuncturedBaseRing K τ) * ofPolyBase τ Qb) * (↑u1⁻¹ * ↑u1⁻¹ ^ b')
                = ofPolyBase τ Qb * (↑u1 * ↑u1⁻¹) * ↑u1⁻¹ ^ b' := by ring
              _ = _ := by rw [Units.mul_inv, mul_one]
          simp only [pow_zero, mul_one] at heq ⊢
          change twistedExactOp τ α β γ
            (ofPolyBase τ Q * (↑u1⁻¹ : PuncturedBaseRing K τ) ^ (b' + 1) * ↑ut⁻¹ ^ d) = _ at heq
          rwa [hcancel] at heq
      · rcases hdvd0 with ⟨Qa, hQa⟩
        have hQa_ne : Qa ≠ 0 := by intro h0; apply hQ; rw [hQa, h0, mul_zero]
        refine ih (a' + b + d) (by omega) Qa a' b d rfl hQa_ne ?_
        have hcancel : ofPolyBase τ Q * (↑u0⁻¹ : PuncturedBaseRing K τ) ^ (a' + 1) =
            ofPolyBase τ Qa * (↑u0⁻¹ : PuncturedBaseRing K τ) ^ a' := by
          rw [hQa, map_mul, ← hu0_map, pow_succ']
          calc ((u0 : PuncturedBaseRing K τ) * ofPolyBase τ Qa) * (↑u0⁻¹ * ↑u0⁻¹ ^ a')
              = ofPolyBase τ Qa * (↑u0 * ↑u0⁻¹) * ↑u0⁻¹ ^ a' := by ring
            _ = _ := by rw [Units.mul_inv, mul_one]
        rw [← hcancel]
        exact heq
  rcases IsLocalization.surj (Submonoid.powers (branchPoly τ)) f with ⟨⟨P₀, ⟨_, ⟨n, rfl⟩⟩⟩, hfP⟩
  dsimp only [] at hfP
  have hbranchInv : branchInv τ =
      (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * ↑(unitXSubOne τ)⁻¹ * ↑(unitXSubTau τ)⁻¹ := by
    have hprod : ((unitX τ : PuncturedBaseRing K τ) * ↑(unitXSubOne τ) * ↑(unitXSubTau τ)) *
        branchInv τ = 1 := xBase_factors_mul_branchInv τ
    calc branchInv τ
        = ((↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) * ↑(unitXSubOne τ)⁻¹ * ↑(unitXSubTau τ)⁻¹) *
          (((unitX τ : PuncturedBaseRing K τ) * ↑(unitXSubOne τ) * ↑(unitXSubTau τ)) *
            branchInv τ) := by
          calc branchInv τ
              = ((↑(unitX τ)⁻¹ * ↑(unitX τ)) * (↑(unitXSubOne τ)⁻¹ * ↑(unitXSubOne τ)) *
                  (↑(unitXSubTau τ)⁻¹ * ↑(unitXSubTau τ))) * branchInv τ := by
                rw [Units.inv_mul, Units.inv_mul, Units.inv_mul, mul_one, mul_one, one_mul]
            _ = _ := by ring
      _ = _ := by rw [hprod, mul_one]
  have hf_eq : f = ofPolyBase τ P₀ * (↑(unitX τ)⁻¹ : PuncturedBaseRing K τ) ^ n *
      (↑(unitXSubOne τ)⁻¹ : PuncturedBaseRing K τ) ^ n *
      (↑(unitXSubTau τ)⁻¹ : PuncturedBaseRing K τ) ^ n := by
    have hbinv_pow : ofPolyBase τ (branchPoly τ ^ n) * (branchInv τ) ^ n = 1 := by
      rw [map_pow, ← mul_pow, branchPoly_mul_branchInv, one_pow]
    calc f = f * (ofPolyBase τ (branchPoly τ ^ n) * (branchInv τ) ^ n) := by
          rw [hbinv_pow, mul_one]
      _ = (f * ofPolyBase τ (branchPoly τ ^ n)) * (branchInv τ) ^ n := by ring
      _ = ofPolyBase τ P₀ * (branchInv τ) ^ n := by rw [hfP]
      _ = _ := by rw [hbranchInv]; ring
  by_cases hP₀ : P₀ = 0
  · subst hP₀
    simp only [map_zero, zero_mul] at hf_eq
    rw [hf_eq, map_zero, ← map_zero (ofPolyBase τ)] at hf
    have hL0 : L = 0 := ofPolyBase_injective τ hf.symm
    have hc0_eq := congrArg (fun p : K[X] => p.coeff 0) hL0
    have hc1_eq := congrArg (fun p : K[X] => p.coeff 1) hL0
    dsimp [L] at hc0_eq hc1_eq
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X] at hc0_eq hc1_eq
    exact ⟨by simpa using hc0_eq, by simpa using hc1_eq⟩
  · exfalso
    rw [hf_eq] at hf
    exact hno_nonzero (n + n + n) P₀ n n n rfl hP₀ hf

/-- Coordinate assembly map `(Fin 2 → K) →ₗ[K] TwistedDeRhamH1 τ α β γ` sending
`v ↦ v 0 • [1] + v 1 • [x]`. -/
def basisToTwistedDeRham {K : Type*} [Field K] (τ α β γ : K) :
    (Fin 2 → K) →ₗ[K] TwistedDeRhamH1 τ α β γ where
  toFun v := Submodule.Quotient.mk (algebraMap K _ (v 0) + algebraMap K _ (v 1) * xBase τ)
  map_add' v w := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' c v := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [← Submodule.Quotient.mk_smul, Algebra.smul_def]
    congr 1
    ring

private theorem twistedDeRhamBasisEquiv_exists {K : Type*} [Field K] [CharZero K]
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (α β γ : K)
    (hα : ∀ n : ℕ, α + (n : K) ≠ 0)
    (hβ : ∀ n : ℕ, β + (n : K) ≠ 0)
    (hγ : ∀ n : ℕ, γ + (n : K) ≠ 0)
    (hsum : ∀ n : ℕ, (n : K) + 3 - α - β - γ ≠ 0) :
    ∃ e : TwistedDeRhamH1 τ α β γ ≃ₗ[K] (Fin 2 → K),
      ∀ v : Fin 2 → K, e.symm v = basisToTwistedDeRham τ α β γ v := by
  have hbij : Function.Bijective (basisToTwistedDeRham τ α β γ) := by
    refine ⟨?_, ?_⟩
    · intro v w hvw
      have hsub : (basisToTwistedDeRham τ α β γ) (v - w) = 0 := by
        rw [map_sub, hvw, sub_self]
      change (Submodule.Quotient.mk
          (algebraMap K _ ((v - w) 0) + algebraMap K _ ((v - w) 1) * xBase τ) :
          TwistedDeRhamH1 τ α β γ) = 0 at hsub
      rw [Submodule.Quotient.mk_eq_zero] at hsub
      rcases twistedBasis_linearIndependent hτ0 hτ1 α β γ hα hβ hγ hsum
          ((v - w) 0) ((v - w) 1) hsub with ⟨h0, h1⟩
      ext ⟨j, hj⟩
      rcases j with _ | _ | j
      · exact sub_eq_zero.mp h0
      · exact sub_eq_zero.mp h1
      · omega
    · intro η
      rcases Submodule.Quotient.mk_surjective (TwistedExactSubmodule τ α β γ) η with ⟨z, rfl⟩
      rcases puncturedBase_mod_poly hτ0 hτ1 α β γ hα hβ hγ z with ⟨P, hP⟩
      rcases poly_mod_twoSpan τ α β γ hsum P with ⟨c₀, c₁, hc⟩
      refine ⟨![c₀, c₁], ?_⟩
      change Submodule.Quotient.mk (algebraMap K _ c₀ + algebraMap K _ c₁ * xBase τ) =
        (Submodule.Quotient.mk z : TwistedDeRhamH1 τ α β γ)
      symm
      rw [Submodule.Quotient.eq]
      have hsum_mem := (TwistedExactSubmodule τ α β γ).add_mem hP hc
      have heq_sub : (z - ofPolyBase τ P) +
          (ofPolyBase τ P - (algebraMap K _ c₀ + algebraMap K _ c₁ * xBase τ)) =
          z - (algebraMap K _ c₀ + algebraMap K _ c₁ * xBase τ) := by ring
      rwa [heq_sub] at hsum_mem
  exact ⟨(LinearEquiv.ofBijective (basisToTwistedDeRham τ α β γ) hbij).symm, fun _ => rfl⟩

end

/-- Explicit `K`-linear equivalence `TwistedDeRhamH1 τ α β γ ≃ₗ[K] (Fin 2 → K)` in the basis
`{[1], [x]}` (defined via `Exists.choose` so `whnf` never unfolds tactic proof terms). -/
public noncomputable def twistedDeRhamBasisEquiv {K : Type*} [Field K] [CharZero K]
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (α β γ : K)
    (hα : ∀ n : ℕ, α + (n : K) ≠ 0)
    (hβ : ∀ n : ℕ, β + (n : K) ≠ 0)
    (hγ : ∀ n : ℕ, γ + (n : K) ≠ 0)
    (hsum : ∀ n : ℕ, (n : K) + 3 - α - β - γ ≠ 0) :
    TwistedDeRhamH1 τ α β γ ≃ₗ[K] (Fin 2 → K) :=
  (twistedDeRhamBasisEquiv_exists hτ0 hτ1 α β γ hα hβ hγ hsum).choose

@[expose] public noncomputable section

theorem twistedDeRhamBasisEquiv_symm {K : Type*} [Field K] [CharZero K]
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (α β γ : K)
    (hα : ∀ n : ℕ, α + (n : K) ≠ 0)
    (hβ : ∀ n : ℕ, β + (n : K) ≠ 0)
    (hγ : ∀ n : ℕ, γ + (n : K) ≠ 0)
    (hsum : ∀ n : ℕ, (n : K) + 3 - α - β - γ ≠ 0) (v : Fin 2 → K) :
    (twistedDeRhamBasisEquiv hτ0 hτ1 α β γ hα hβ hγ hsum).symm v =
      basisToTwistedDeRham τ α β γ v :=
  (twistedDeRhamBasisEquiv_exists hτ0 hτ1 α β γ hα hβ hγ hsum).choose_spec v

theorem twistedDeRhamBasisEquiv_horizontal {K : Type*} [Field K] [CharZero K]
    (dK : Derivation ℤ K K) {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (α β γ : K)
    (hα0 : dK α = 0) (hβ0 : dK β = 0) (hγ0 : dK γ = 0)
    (hα : ∀ n : ℕ, α + (n : K) ≠ 0)
    (hβ : ∀ n : ℕ, β + (n : K) ≠ 0)
    (hγ : ∀ n : ℕ, γ + (n : K) ≠ 0)
    (hsum : ∀ n : ℕ, (n : K) + 3 - α - β - γ ≠ 0)
    (η : TwistedDeRhamH1 τ α β γ) :
    twistedDeRhamBasisEquiv hτ0 hτ1 α β γ hα hβ hγ hsum
      ((twistedGMConnection dK τ α β γ hα0 hβ0 hγ0).nabla η) =
      (matrixConnection dK (hypergeomGM2x2 α β γ τ (dK τ))).nabla
        (twistedDeRhamBasisEquiv hτ0 hτ1 α β γ hα hβ hγ hsum η) := by
  let e := twistedDeRhamBasisEquiv hτ0 hτ1 α β γ hα hβ hγ hsum
  let A := hypergeomGM2x2 α β γ τ (dK τ)
  apply e.symm.injective
  change e.symm (e ((twistedGMConnection dK τ α β γ hα0 hβ0 hγ0).nabla η)) =
    e.symm ((matrixConnection dK A).nabla (e η))
  rw [e.symm_apply_apply]
  let v := e η
  have hη : η = basisToTwistedDeRham τ α β γ v := by
    rw [← twistedDeRhamBasisEquiv_symm hτ0 hτ1 α β γ hα hβ hγ hsum v]
    exact (e.symm_apply_apply η).symm
  rw [twistedDeRhamBasisEquiv_symm]
  conv_lhs => rw [hη]
  have hv_decomp : basisToTwistedDeRham τ α β γ v =
      (v 0) • (Submodule.Quotient.mk 1 : TwistedDeRhamH1 τ α β γ) +
        (v 1) • (Submodule.Quotient.mk (xBase τ) : TwistedDeRhamH1 τ α β γ) := by
    change Submodule.Quotient.mk (algebraMap K _ (v 0) + algebraMap K _ (v 1) * xBase τ) = _
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_add, Algebra.smul_def, Algebra.smul_def, mul_one]
  rw [hv_decomp, AddMonoidHom.map_add,
    (twistedGMConnection dK τ α β γ hα0 hβ0 hγ0).leibniz (v 0),
    (twistedGMConnection dK τ α β γ hα0 hβ0 hγ0).leibniz (v 1)]
  have h1_nabla : (twistedGMConnection dK τ α β γ hα0 hβ0 hγ0).nabla
      (Submodule.Quotient.mk 1 : TwistedDeRhamH1 τ α β γ) =
      Submodule.Quotient.mk (algebraMap K _ (A 0 0) + algebraMap K _ (A 1 0) * xBase τ) := by
    change Submodule.Quotient.mk (twistedNablaFun dK τ γ 1) = _
    rw [Submodule.Quotient.eq]
    refine ⟨-(algebraMap K _ (dK τ / (τ * (τ - 1))) * (xBase τ * (xBase τ - 1))), ?_⟩
    rw [map_neg]
    have hmod := twistedNabla_one_mod_exact dK hτ0 hτ1 α β γ
    dsimp [A]
    linear_combination -hmod
  have hx_nabla : (twistedGMConnection dK τ α β γ hα0 hβ0 hγ0).nabla
      (Submodule.Quotient.mk (xBase τ) : TwistedDeRhamH1 τ α β γ) =
      Submodule.Quotient.mk (algebraMap K _ (A 0 1) + algebraMap K _ (A 1 1) * xBase τ) := by
    change Submodule.Quotient.mk (twistedNablaFun dK τ γ (xBase τ)) = _
    rw [Submodule.Quotient.eq]
    refine ⟨-(algebraMap K _ (τ * dK τ / (τ * (τ - 1))) * (xBase τ * (xBase τ - 1))), ?_⟩
    rw [map_neg]
    have hmod := twistedNabla_xBase_mod_exact dK hτ0 hτ1 α β γ
    dsimp [A]
    linear_combination -hmod
  rw [h1_nabla, hx_nabla]
  change (dK (v 0)) • (Submodule.Quotient.mk 1 : TwistedDeRhamH1 τ α β γ) +
      (v 0) • Submodule.Quotient.mk (algebraMap K _ (A 0 0) + algebraMap K _ (A 1 0) * xBase τ) +
      ((dK (v 1)) • Submodule.Quotient.mk (xBase τ) +
        (v 1) • Submodule.Quotient.mk (algebraMap K _ (A 0 1) + algebraMap K _ (A 1 1) * xBase τ)) =
    Submodule.Quotient.mk
      (algebraMap K _ (dK (v 0) + ∑ j : Fin 2, A 0 j * v j) +
        algebraMap K _ (dK (v 1) + ∑ j : Fin 2, A 1 j * v j) * xBase τ)
  simp only [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Algebra.smul_def, Fin.sum_univ_two]
  congr 1
  simp only [map_add, map_mul]
  ring

/-- Horizontal direct-summand realization for any non-integral character `0 < i < N` of a
punctured 4-branch cyclic cover `CyclicCurveRing K τ N e₀ e₁ eτ`: the rank-2 Gauss
hypergeometric connection `hypergeomGM2x2` embeds as a `∇_GM`-horizontal retract
(`proj ∘ incl = id`) of `AlgebraicDeRhamH1 K (CyclicCurveRing K τ N e₀ e₁ eτ)`
(Deligne–Mostow, 1986, §2; Katz, 1996). -/
theorem cyclicCharDirectSummand_gaussManin {K : Type*} [Field K] [CharZero K]
    (dK : Derivation ℤ K K) {τ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1)
    {N : ℕ} (hN : 0 < N) (e₀ e₁ eτ : ℕ) {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (he₀ : 0 < (e₀ * i) % N) (he₁ : 0 < (e₁ * i) % N) (heτ : 0 < (eτ * i) % N) :
    ∃ (incl : HorizontalMap
        (matrixConnection dK (hypergeomGM2x2 (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i)
          (cyclicWeight K N eτ i) τ (dK τ)))
        (cyclicGMConnection dK τ hN e₀ e₁ eτ))
      (proj : HorizontalMap
        (cyclicGMConnection dK τ hN e₀ e₁ eτ)
        (matrixConnection dK (hypergeomGM2x2 (cyclicWeight K N e₀ i) (cyclicWeight K N e₁ i)
          (cyclicWeight K N eτ i) τ (dK τ)))),
      proj.toLinearMap.comp incl.toLinearMap = LinearMap.id := by
  let α := cyclicWeight K N e₀ i
  let β := cyclicWeight K N e₁ i
  let γ := cyclicWeight K N eτ i
  let eBasis := twistedDeRhamBasisEquiv hτ0 hτ1 α β γ
    (cyclicWeight_add_nat_ne_zero hN he₀)
    (cyclicWeight_add_nat_ne_zero hN he₁)
    (cyclicWeight_add_nat_ne_zero hN heτ)
    (cyclicWeight_sum_nondeg hN e₀ e₁ eτ i)
  have hhor := twistedDeRhamBasisEquiv_horizontal dK hτ0 hτ1 α β γ
    (deriv_cyclicWeight dK N e₀ i)
    (deriv_cyclicWeight dK N e₁ i)
    (deriv_cyclicWeight dK N eτ i)
    (cyclicWeight_add_nat_ne_zero hN he₀)
    (cyclicWeight_add_nat_ne_zero hN he₁)
    (cyclicWeight_add_nat_ne_zero hN heτ)
    (cyclicWeight_sum_nondeg hN e₀ e₁ eτ i)
  let inclLin := (cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN).comp eBasis.symm.toLinearMap
  let projLin := eBasis.toLinearMap.comp (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN)
  refine ⟨⟨inclLin, fun v => ?_⟩, ⟨projLin, fun ξ => ?_⟩, ?_⟩
  · change (cyclicGMConnection dK τ hN e₀ e₁ eτ).nabla
        (cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN (eBasis.symm v)) =
      cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN
        (eBasis.symm ((matrixConnection dK (hypergeomGM2x2 α β γ τ (dK τ))).nabla v))
    rw [cyclicCharIncl_horizontal]
    congr 1
    apply eBasis.injective
    rw [eBasis.apply_symm_apply]
    exact (hhor (eBasis.symm v)).trans (by rw [eBasis.apply_symm_apply])
  · symm
    change eBasis (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN
        ((cyclicGMConnection dK τ hN e₀ e₁ eτ).nabla ξ)) =
      (matrixConnection dK (hypergeomGM2x2 α β γ τ (dK τ))).nabla
        (eBasis (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN ξ))
    rw [cyclicCharProj_horizontal]
    exact hhor (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN ξ)
  · apply LinearMap.ext
    intro v
    change eBasis (cyclicCharProj τ hN e₀ e₁ eτ hi0 hiN
      (cyclicCharIncl τ hN e₀ e₁ eτ hi0 hiN (eBasis.symm v))) = v
    rw [cyclicCharProj_comp_incl, eBasis.apply_symm_apply]

end

end TruthMines.Core.AlgebraicGeometry.DeRham
