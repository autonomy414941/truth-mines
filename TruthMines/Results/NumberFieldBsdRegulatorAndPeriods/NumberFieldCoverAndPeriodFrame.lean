module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.AdicTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.FiniteLevelLifting
public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ComplexUniformization
public import TruthMines.Results.NumberFieldBsdRegulatorAndPeriods.ComplexGreenAndThirdKind
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Polymorphic Number-Field Punctured Elliptic Covers, `4 × 4` Period Frames, and Cleared-Denominator Height Identity

Establishes the motivic period-frame and Kummer-monodromy infrastructure over arbitrary Galois
number fields `L : IntermediateField ℚ ℂ` (`I ∈ L`, `[FiniteDimensional ℚ L]`):

1. **Section 1 (`NumberFieldPuncturedEllipticCover`)**:
   Polymorphic punctured elliptic cover `puncturedEllipticCoverNF k A B x_S` (`x_S : k`),
   Kähler differentials `(ellFormInvNF, ellFormXNF, ellFormThirdNF)`, lattice-quotient covering
   `isAddQuotientCoveringMap_ellCoverMapNF`, and complete loop period formulas.
2. **Section 2 (`NumberFieldDivisionCoverMonodromy`)**:
   Finite étale `[m]`-division cover `ellDivFinEtNF` over `puncturedEllipticCoverNF k A B x_S`,
   path-lifting monodromy `ellDivFinEtNF_tr_of_map`, and `qbar` coordinate algebraicity.
3. **Section 3 (`NumberFieldPeriodFrameAndHeisenberg`)**:
   `AnalyticPointDataNF` for arbitrary complex uniformizers `z_S ∈ ℂ \ Λ` of `L`-rational points,
   `EllipticPeriodFrameNF`, `4 × 4` Heisenberg representation `GHom_eq_heisenberg4_of_fix_torsion`
   and `GHom_heisenberg_pow` on `GK L`, `𝔾_m` double-commutator triviality over `L`, and the
   multi-embedding cleared-denominator polynomial period identity
   `numberField_cleared_period_height_identity`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Polynomial WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open Analytic
open TruthMines.Results.MultiplicativeBsdRegulator
open scoped Topology Matrix BigOperators MatrixGroups

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Results.NumberFieldBsdRegulatorAndPeriods

/-! ## Section 1: Polymorphic Punctured Elliptic Cover Over Arbitrary Characteristic-Zero Fields -/

section NumberFieldPuncturedEllipticCover

/-- Degree-4 denominator polynomial `(X³ + A X + B)(X - x_S) ∈ k[X]` puncturing `2`-torsion and
`±S` for an arbitrary `k`-rational `x`-coordinate `x_S : k`. -/
def puncturedEllipticPolyNF (k : Type) [Field k] (A B : ℤ) (x_S : k) : k[X] :=
  ellCubicPoly k A B * (X - C x_S)

theorem puncturedEllipticPolyNF_monic (k : Type) [Field k] (A B : ℤ) (x_S : k) :
    (puncturedEllipticPolyNF k A B x_S).Monic :=
  (ellCubicPoly_monic k A B).mul (monic_X_sub_C _)

/-- Punctured affine `x`-line `L_S` over `k` with `L_S.d = (X³ + A X + B)(X - x_S)`. -/
def puncturedEllipticLineNF (k : Type) [Field k] (A B : ℤ) (x_S : k) : Line k where
  d := puncturedEllipticPolyNF k A B x_S
  ne := (puncturedEllipticPolyNF_monic k A B x_S).ne_zero

theorem isUnit_ellCubicPoly_in_lineNF (k : Type) [Field k] (A B : ℤ) (x_S : k) :
    IsUnit (algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R (ellCubicPoly k A B)) := by
  have hd : IsUnit (algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R
      (puncturedEllipticLineNF k A B x_S).d) :=
    (puncturedEllipticLineNF k A B x_S).d_unit
  change IsUnit (algebraMap k[X] _ (ellCubicPoly k A B * (X - C x_S))) at hd
  rw [map_mul] at hd
  exact isUnit_of_mul_isUnit_left hd

theorem isUnit_subXs_in_lineNF (k : Type) [Field k] (A B : ℤ) (x_S : k) :
    IsUnit (algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R (X - C x_S)) := by
  have hd : IsUnit (algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R
      (puncturedEllipticLineNF k A B x_S).d) :=
    (puncturedEllipticLineNF k A B x_S).d_unit
  change IsUnit (algebraMap k[X] _ (ellCubicPoly k A B * (X - C x_S))) at hd
  rw [map_mul] at hd
  exact isUnit_of_mul_isUnit_right hd

/-- Quadratic Kummer datum `Y² = X³ + A X + B` over `(puncturedEllipticLineNF k A B x_S).R`. -/
abbrev puncturedEllipticEtRootNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    EtRoot (puncturedEllipticLineNF k A B x_S).R where
  n := 2
  ne := two_ne_zero
  t := algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R (ellCubicPoly k A B)
  t_unit := isUnit_ellCubicPoly_in_lineNF k A B x_S
  n_unit := by
    rw [← map_natCast (algebraMap k (puncturedEllipticLineNF k A B x_S).R)]
    exact ((Nat.cast_ne_zero.mpr (two_ne_zero : (2 : ℕ) ≠ 0)).isUnit).map _

/-- Finite étale degree-2 cover `A_S : Cover L_S` representing `E \ (E[2] ∪ {±S})` over `k`. -/
abbrev puncturedEllipticCoverNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    Cover (puncturedEllipticLineNF k A B x_S) :=
  Cover.ofRing (puncturedEllipticLineNF k A B x_S) (puncturedEllipticEtRootNF k A B x_S).Alg

/-- Regular coordinate `X` on `puncturedEllipticCoverNF k A B x_S`. -/
def ellCoordXNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    puncturedEllipticCoverNF k A B x_S :=
  (puncturedEllipticCoverNF k A B x_S).t

/-- Regular coordinate `Y` on `puncturedEllipticCoverNF k A B x_S`. -/
def ellCoordYNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    puncturedEllipticCoverNF k A B x_S :=
  (puncturedEllipticEtRootNF k A B x_S).root

theorem ellCoordYNF_sq (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    (ellCoordYNF k A B x_S) ^ 2 =
      (ellCoordXNF k A B x_S) ^ 3 +
        algebraMap k (puncturedEllipticCoverNF k A B x_S) (A : k) * ellCoordXNF k A B x_S +
        algebraMap k (puncturedEllipticCoverNF k A B x_S) (B : k) := by
  let L := puncturedEllipticLineNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hpow : (ellCoordYNF k A B x_S) ^ 2 =
      algebraMap L.R A_S (algebraMap k[X] L.R (ellCubicPoly k A B)) :=
    (puncturedEllipticEtRootNF k A B x_S).root_pow
  rw [hpow, ← IsScalarTower.algebraMap_apply k[X] L.R A_S]
  unfold ellCubicPoly
  simp only [map_add, map_mul, map_pow]
  have hX : algebraMap k[X] A_S X = ellCoordXNF k A B x_S := (A_S.t_eq).symm
  have hC : ∀ c : k, algebraMap k[X] A_S (C c) = algebraMap k A_S c := fun c ↦ by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k k[X] A_S]
  rw [hX, hC, hC]

/-- Explicit regular inverse `(2 Y)⁻¹` on `puncturedEllipticCoverNF k A B x_S`. -/
def ellInvTwoYNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    puncturedEllipticCoverNF k A B x_S :=
  algebraMap k (puncturedEllipticCoverNF k A B x_S) (2⁻¹ : k) *
    algebraMap (puncturedEllipticLineNF k A B x_S).R (puncturedEllipticCoverNF k A B x_S)
      (↑((isUnit_ellCubicPoly_in_lineNF k A B x_S).unit⁻¹)) *
    ellCoordYNF k A B x_S

theorem two_mul_ellCoordYNF_mul_ellInvTwoYNF (k : Type) [Field k] [CharZero k]
    (A B : ℤ) (x_S : k) :
    (2 * ellCoordYNF k A B x_S) * ellInvTwoYNF k A B x_S = 1 := by
  unfold ellInvTwoYNF
  set u := (isUnit_ellCubicPoly_in_lineNF k A B x_S).unit
  have hu : (u : (puncturedEllipticLineNF k A B x_S).R) * ↑(u⁻¹) = 1 := Units.mul_inv u
  have hpow : (ellCoordYNF k A B x_S) ^ 2 =
      algebraMap (puncturedEllipticLineNF k A B x_S).R (puncturedEllipticCoverNF k A B x_S) ↑u :=
    (puncturedEllipticEtRootNF k A B x_S).root_pow
  have h2 : (2 : puncturedEllipticCoverNF k A B x_S) *
      algebraMap k (puncturedEllipticCoverNF k A B x_S) (2⁻¹ : k) = 1 := by
    rw [← map_ofNat (algebraMap k (puncturedEllipticCoverNF k A B x_S)) 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  calc (2 * ellCoordYNF k A B x_S) *
        (algebraMap k (puncturedEllipticCoverNF k A B x_S) (2⁻¹ : k) *
          algebraMap (puncturedEllipticLineNF k A B x_S).R
            (puncturedEllipticCoverNF k A B x_S) ↑(u⁻¹) *
          ellCoordYNF k A B x_S)
      = (2 * algebraMap k (puncturedEllipticCoverNF k A B x_S) (2⁻¹ : k)) *
          ((ellCoordYNF k A B x_S) ^ 2 *
            algebraMap (puncturedEllipticLineNF k A B x_S).R
              (puncturedEllipticCoverNF k A B x_S) ↑(u⁻¹)) := by ring
    _ = 1 := by rw [h2, hpow, one_mul, ← map_mul, hu, map_one]

/-- Explicit regular inverse `(X - x_S)⁻¹` on `puncturedEllipticCoverNF k A B x_S`. -/
def ellInvSubXsNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    puncturedEllipticCoverNF k A B x_S :=
  algebraMap (puncturedEllipticLineNF k A B x_S).R (puncturedEllipticCoverNF k A B x_S)
    (↑((isUnit_subXs_in_lineNF k A B x_S).unit⁻¹))

theorem sub_mul_ellInvSubXsNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    (ellCoordXNF k A B x_S -
      algebraMap k (puncturedEllipticCoverNF k A B x_S) x_S) *
      ellInvSubXsNF k A B x_S = 1 := by
  unfold ellInvSubXsNF
  set u := (isUnit_subXs_in_lineNF k A B x_S).unit
  have hu : (u : (puncturedEllipticLineNF k A B x_S).R) * ↑(u⁻¹) = 1 := Units.mul_inv u
  let L := puncturedEllipticLineNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hsub_eq : ellCoordXNF k A B x_S - algebraMap k A_S x_S =
      algebraMap L.R A_S (↑u) := by
    change A_S.t - algebraMap k A_S x_S =
      algebraMap L.R A_S (algebraMap k[X] L.R (X - C x_S))
    rw [← IsScalarTower.algebraMap_apply k[X] L.R A_S, map_sub, ← A_S.t_eq,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k k[X] A_S]
  rw [hsub_eq, ← map_mul, hu, map_one]

theorem puncturedEllipticCoverNF_pt_ext {k M : Type} [Field k] [CharZero k] [CommRing M]
    {A B : ℤ} {x_S : k} {ι : k →+* M}
    {p₁ p₂ : (puncturedEllipticCoverNF k A B x_S).Pt ι}
    (hX : p₁ (ellCoordXNF k A B x_S) = p₂ (ellCoordXNF k A B x_S))
    (hY : p₁ (ellCoordYNF k A B x_S) = p₂ (ellCoordYNF k A B x_S)) :
    p₁ = p₂ := by
  let L := puncturedEllipticLineNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hres : A_S.res p₁ = A_S.res p₂ := L.sol_ext hX
  have hrh : p₁.toRingHom = p₂.toRingHom :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun r ↦ DFunLike.congr_fun hres r) hY
  exact Sol.ext fun a ↦ DFunLike.congr_fun hrh a

theorem mkEllipticCoverPtNF_d_unit {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M)
    (heq : y₀ ^ 2 = x₀ ^ 3 + ι (A : k) * x₀ + ι (B : k))
    (hy : IsUnit y₀) (hx : IsUnit (x₀ - ι x_S)) :
    IsUnit ((puncturedEllipticLineNF k A B x_S).d.eval₂ ι x₀) := by
  have hd_eval : (puncturedEllipticLineNF k A B x_S).d.eval₂ ι x₀ =
      (y₀ ^ 2) * (x₀ - ι x_S) := by
    change (puncturedEllipticPolyNF k A B x_S).eval₂ ι x₀ = _
    unfold puncturedEllipticPolyNF ellCubicPoly
    simp only [eval₂_mul, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [heq]
  rw [hd_eval]
  exact (hy.pow 2).mul hx

theorem mkEllipticCoverPtNF_pow {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M)
    (heq : y₀ ^ 2 = x₀ ^ 3 + ι (A : k) * x₀ + ι (B : k))
    (hy : IsUnit y₀) (hx : IsUnit (x₀ - ι x_S)) :
    y₀ ^ (puncturedEllipticEtRootNF k A B x_S).n =
      ((puncturedEllipticLineNF k A B x_S).eval ι x₀
        (mkEllipticCoverPtNF_d_unit A B x_S ι x₀ y₀ heq hy hx)).toRingHom
        (puncturedEllipticEtRootNF k A B x_S).t := by
  let L := puncturedEllipticLineNF k A B x_S
  change y₀ ^ 2 = L.eval ι x₀ _ (algebraMap k[X] L.R (ellCubicPoly k A B))
  rw [L.sol_poly, L.eval_t]
  unfold ellCubicPoly
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  exact heq

/-- Lift `(x₀, y₀) ∈ M × M` on `y₀² = x₀³ + A x₀ + B` with `IsUnit y₀` and `IsUnit (x₀ - ι x_S)` to
`(puncturedEllipticCoverNF k A B x_S).Pt ι`. -/
def mkEllipticCoverPtNF {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M)
    (heq : y₀ ^ 2 = x₀ ^ 3 + ι (A : k) * x₀ + ι (B : k))
    (hy : IsUnit y₀) (hx : IsUnit (x₀ - ι x_S)) :
    (puncturedEllipticCoverNF k A B x_S).Pt ι :=
  let L := puncturedEllipticLineNF k A B x_S
  let P := puncturedEllipticEtRootNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  let hd_unit := mkEllipticCoverPtNF_d_unit A B x_S ι x₀ y₀ heq hy hx
  let hP_t := mkEllipticCoverPtNF_pow A B x_S ι x₀ y₀ heq hy hx
  let q_lift := P.lift (L.eval ι x₀ hd_unit).toRingHom y₀ hP_t
  ⟨q_lift.toRingHom, fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k L.R A_S]
    exact (q_lift.commutes _).trans ((L.eval ι x₀ hd_unit).commutes a)⟩

@[simp] theorem mkEllipticCoverPtNF_coordX {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M) (heq hy hx) :
    mkEllipticCoverPtNF A B x_S ι x₀ y₀ heq hy hx (ellCoordXNF k A B x_S) = x₀ := by
  let L := puncturedEllipticLineNF k A B x_S
  let P := puncturedEllipticEtRootNF k A B x_S
  let hd_unit := mkEllipticCoverPtNF_d_unit A B x_S ι x₀ y₀ heq hy hx
  let hP_t := mkEllipticCoverPtNF_pow A B x_S ι x₀ y₀ heq hy hx
  exact ((P.lift (L.eval ι x₀ hd_unit).toRingHom y₀ hP_t).commutes L.t).trans
    (L.eval_t ι x₀ hd_unit)

@[simp] theorem mkEllipticCoverPtNF_coordY {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M) (heq hy hx) :
    mkEllipticCoverPtNF A B x_S ι x₀ y₀ heq hy hx (ellCoordYNF k A B x_S) = y₀ := by
  let L := puncturedEllipticLineNF k A B x_S
  let P := puncturedEllipticEtRootNF k A B x_S
  let hd_unit := mkEllipticCoverPtNF_d_unit A B x_S ι x₀ y₀ heq hy hx
  let hP_t := mkEllipticCoverPtNF_pow A B x_S ι x₀ y₀ heq hy hx
  exact P.lift_root (L.eval ι x₀ hd_unit).toRingHom y₀ hP_t

theorem mkEllipticCoverPtNF_invTwoY {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M) (heq hy hx)
    (h2y : IsUnit (2 * y₀)) :
    mkEllipticCoverPtNF A B x_S ι x₀ y₀ heq hy hx (ellInvTwoYNF k A B x_S) =
      ↑(h2y.unit⁻¹) := by
  let pt := mkEllipticCoverPtNF A B x_S ι x₀ y₀ heq hy hx
  have h1 : (2 * y₀) * pt (ellInvTwoYNF k A B x_S) = 1 := by
    have hm := congrArg pt (two_mul_ellCoordYNF_mul_ellInvTwoYNF k A B x_S)
    simpa only [pt, map_mul, map_ofNat, map_one, mkEllipticCoverPtNF_coordY] using hm
  have h2 : (2 * y₀) * ↑(h2y.unit⁻¹) = 1 := IsUnit.mul_val_inv h2y
  exact h2y.mul_left_cancel (h1.trans h2.symm)

/-- `k`-rational point `(x_P, y_P) ∈ E(k)` (`y_P ≠ 0`, `x_P ≠ x_S`) on `puncturedEllipticCoverNF`. -/
def ellFieldPointNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k)
    (x_P y_P : k) (hcurve : y_P ^ 2 = x_P ^ 3 + (A : k) * x_P + (B : k))
    (hy : y_P ≠ 0) (hx : x_P ≠ x_S) :
    Sol (RingHom.id k) (puncturedEllipticCoverNF k A B x_S) :=
  mkEllipticCoverPtNF A B x_S (RingHom.id k) x_P y_P
    (by simpa only [RingHom.id_apply] using hcurve)
    hy.isUnit
    ((sub_ne_zero.mpr hx).isUnit)

/-- First-kind invariant differential `ω_inv = dX / (2 Y)` on `puncturedEllipticCoverNF`. -/
def ellFormInvNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    KaehlerDifferential k (puncturedEllipticCoverNF k A B x_S) :=
  ellInvTwoYNF k A B x_S • KaehlerDifferential.D k _ (ellCoordXNF k A B x_S)

/-- Second-kind differential `ω_X = X dX / (2 Y)` on `puncturedEllipticCoverNF`. -/
def ellFormXNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    KaehlerDifferential k (puncturedEllipticCoverNF k A B x_S) :=
  (ellCoordXNF k A B x_S * ellInvTwoYNF k A B x_S) •
    KaehlerDifferential.D k _ (ellCoordXNF k A B x_S)

/-- Third-kind differential `ξ_S = 2 y_S dX / ((X - x_S)(2 Y))` on `puncturedEllipticCoverNF`. -/
def ellFormThirdNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S y_S : k) :
    KaehlerDifferential k (puncturedEllipticCoverNF k A B x_S) :=
  (algebraMap k (puncturedEllipticCoverNF k A B x_S) (2 * y_S) *
    ellInvSubXsNF k A B x_S * ellInvTwoYNF k A B x_S) •
    KaehlerDifferential.D k _ (ellCoordXNF k A B x_S)

/-- Holomorphic lattice-quotient covering map `EllUniformDomain ω₁ τ z_S → (puncturedEllipticCoverNF k A B x_S).Pt ι`. -/
def ellCoverMapNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    (puncturedEllipticCoverNF k A B x_S).Pt ι := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  obtain ⟨hu_Λ, hu_2Λ, hu_sub, hu_add⟩ := mem_ellUniformDomain_iff.mp u.2
  have hcubic : YE ω₁ q u.1 ^ 2 = XE ω₁ q u.1 ^ 3 + ι (A : k) * XE ω₁ q u.1 + ι (B : k) := by
    simp only [map_intCast]
    exact YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hu_Λ
  have hy_ne : YE ω₁ q u.1 ≠ 0 := (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu_Λ hu_2Λ).1
  have hx_ne : XE ω₁ q u.1 - ι x_S ≠ 0 := by
    rw [← hx_S]
    intro h0
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    have hxeq : tateShortX (uParam ω₁ u.1) q = tateShortX (uParam ω₁ z_S) q :=
      mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) (sub_eq_zero.mp h0)
    have hu_p : ∀ m : ℤ, q ^ m * uParam ω₁ u.1 ≠ 1 := fun m hm ↦
      hu_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u.1).mpr ⟨m, hm⟩)
    have hz_p : ∀ m : ℤ, q ^ m * uParam ω₁ z_S ≠ 1 := fun m hm ↦
      hz_S ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z_S).mpr ⟨m, hm⟩)
    rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ u.1) (uParam_ne_zero ω₁ z_S)
        hu_p hz_p hxeq with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hu_sub ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u.1 - z_S)).mpr
        ⟨m, by rwa [uParam_sub hω₁]⟩)
    · exact hu_add ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u.1 + z_S)).mpr
        ⟨m, by rwa [uParam_add hω₁]⟩)
  exact mkEllipticCoverPtNF A B x_S ι (XE ω₁ q u.1) (YE ω₁ q u.1) hcubic hy_ne.isUnit hx_ne.isUnit

@[simp] theorem ellCoverMapNF_coordX {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellCoordXNF k A B x_S) =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 := by
  unfold ellCoverMapNF; dsimp only; exact mkEllipticCoverPtNF_coordX ..

@[simp] theorem ellCoverMapNF_coordY {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellCoordYNF k A B x_S) =
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 := by
  unfold ellCoverMapNF; dsimp only; exact mkEllipticCoverPtNF_coordY ..

theorem ellCoverMapNF_invTwoY {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellInvTwoYNF k A B x_S) =
      (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1)⁻¹ := by
  obtain ⟨hu_Λ, hu_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u.2
  have h2y : 2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 ≠ 0 :=
    mul_ne_zero two_ne_zero (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu_Λ hu_2Λ).1
  rw [ellCoverMapNF, mkEllipticCoverPtNF_invTwoY _ _ _ _ _ _ _ _ _ h2y.isUnit]
  exact mul_left_cancel₀ h2y (by rw [IsUnit.mul_val_inv h2y.isUnit, mul_inv_cancel₀ h2y])

theorem ellCoverMapNF_invSubXs {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellInvSubXsNF k A B x_S) =
      (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 - ι x_S)⁻¹ := by
  let pt := ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u
  have h1 : (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 - ι x_S) *
      pt (ellInvSubXsNF k A B x_S) = 1 := by
    have hm := congrArg pt (sub_mul_ellInvSubXsNF k A B x_S)
    simpa only [pt, map_mul, map_sub, Sol.commutes, map_one, ellCoverMapNF_coordX] using hm
  have hne : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 - ι x_S ≠ 0 :=
    fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at h1; exact h1.symm)
  exact mul_left_cancel₀ hne (h1.trans (mul_inv_cancel₀ hne).symm)

theorem holAt_ellCoverMapNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    [IsAnalyticCurve (EllUniformDomain ω₁ τ z_S)]
    (v : EllUniformDomain ω₁ τ z_S) :
    HolAt (ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S) v := by
  let φ := ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hΛ_open : IsOpen (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    (isClosed_periodLattice hω₁ τ).isOpen_compl
  have hX_hol : ∀ w : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ XE ω₁ q u.1) w := fun w ↦
    (holAt_iff.mpr ((differentiableOn_XE hω₁ τ).analyticAt
      (hΛ_open.mem_nhds (mem_ellUniformDomain_iff.mp w.2).1))).comp regAt_subtype_val
  have hY_hol : ∀ w : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ YE ω₁ q u.1) w := fun w ↦
    (holAt_iff.mpr ((differentiableOn_YE hω₁ τ).analyticAt
      (hΛ_open.mem_nhds (mem_ellUniformDomain_iff.mp w.2).1))).comp regAt_subtype_val
  have hpow_hol : ∀ {f : EllUniformDomain ω₁ τ z_S → ℂ},
      (∀ w, HolAt f w) → ∀ (n : ℕ) w, HolAt (fun u ↦ f u ^ n) w := by
    intro f hf n
    induction n with
    | zero => intro w; simpa only [pow_zero] using regAt_const
    | succ n ih => intro w; simpa only [pow_succ] using (ih w).mul (hf w)
  let L := puncturedEllipticLineNF k A B x_S
  let P := puncturedEllipticEtRootNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hpoly_hol : ∀ (p : k[X]) w, HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦
      φ u (algebraMap L.R A_S (algebraMap k[X] L.R p))) w := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      intro w
      have hadd : (fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R (p₁ + p₂)))) =
          fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R p₁)) +
            φ u (algebraMap L.R A_S (algebraMap k[X] L.R p₂)) := by
        ext u; simp only [map_add]
      rw [hadd]
      exact (ih₁ w).add (ih₂ w)
    | monomial n c =>
      have heq : (fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R (monomial n c)))) =
          fun u ↦ ι c * (XE ω₁ q u.1) ^ n := by
        ext u
        rw [← IsScalarTower.algebraMap_apply k[X] L.R A_S, ← C_mul_X_pow_eq_monomial,
          map_mul, map_pow, ← A_S.t_eq, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply k k[X] A_S, map_mul, (φ u).commutes, map_pow]
        exact congrArg (ι c * · ^ n) (ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u)
      rw [heq]
      intro w; exact regAt_const.mul (hpow_hol hX_hol n w)
  have hLR_hol : ∀ (r : L.R) w, HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦
      φ u (algebraMap L.R A_S r)) w := by
    intro r
    obtain ⟨⟨p, s⟩, hr⟩ := IsLocalization.surj (Submonoid.powers L.d) r
    obtain ⟨m, hsm⟩ := s.2
    have hsm' : (s : k[X]) = L.d ^ m := hsm.symm
    have hd_ne : ∀ u : EllUniformDomain ω₁ τ z_S,
        φ u (algebraMap L.R A_S (algebraMap k[X] L.R (L.d ^ m))) ≠ 0 := by
      intro u
      have hu1 : IsUnit (algebraMap k[X] L.R (L.d ^ m)) := by
        rw [map_pow]; exact L.d_unit.pow m
      exact ((hu1.map (algebraMap L.R A_S)).map (φ u)).ne_zero
    have heq : (fun u ↦ φ u (algebraMap L.R A_S r)) =
        fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R p)) *
          (φ u (algebraMap L.R A_S (algebraMap k[X] L.R (L.d ^ m))))⁻¹ := by
      ext u
      rw [← div_eq_mul_inv]
      apply eq_div_of_mul_eq (hd_ne u)
      rw [← map_mul, ← map_mul, ← hsm', hr]
    rw [heq]
    intro w
    exact (hpoly_hol p w).mul ((hpoly_hol (L.d ^ m) w).inv (hd_ne w))
  refine Sol.regAt_iff.mpr (Filter.Eventually.of_forall fun w a ↦ ?_)
  change HolAt (fun u ↦ φ u (a : P.Alg)) w
  induction a using AdjoinRoot.induction_on with
  | ih q_poly =>
    induction q_poly using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      have hadd : (fun u ↦ φ u (AdjoinRoot.mk P.poly (q₁ + q₂))) =
          fun u ↦ φ u (AdjoinRoot.mk P.poly q₁) + φ u (AdjoinRoot.mk P.poly q₂) := by
        ext u
        rw [map_add]
        exact map_add (φ u).toRingHom _ _
      rw [hadd]
      exact ih₁.add ih₂
    | monomial n r =>
      have heq : (fun u ↦ φ u (AdjoinRoot.mk P.poly (monomial n r))) =
          fun u ↦ φ u (algebraMap L.R A_S r) * (YE ω₁ q u.1) ^ n := by
        ext u
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        change (φ u).toRingHom (algebraMap L.R A_S r * (ellCoordYNF k A B x_S) ^ n) = _
        rw [map_mul, map_pow]
        exact congrArg (φ u (algebraMap L.R A_S r) * · ^ n)
          (ellCoverMapNF_coordY ι hω₁ τ hA_τ hB_τ hz_S hx_S u)
      rw [heq]
      exact (hLR_hol r w).mul (hpow_hol hY_hol n w)

theorem continuous_ellCoverMapNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S) :
    Continuous (ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S) := by
  have : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  exact continuous_iff_continuousAt.mpr fun u ↦
    (holAt_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).continuousAt

theorem isAddQuotientCoveringMap_ellCoverMapNF {k : Type} [Field k] [CharZero k]
    {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S) :
    IsAddQuotientCoveringMap
      (ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S) (ℤ × ℤ) := by
  let φ := ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hφ_cont : Continuous φ := continuous_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S
  have hφ_surj : Function.Surjective φ := by
    intro pt
    let x₀ := pt (ellCoordXNF k A B x_S)
    let y₀ := pt (ellCoordYNF k A B x_S)
    have hpt_curve : y₀ ^ 2 = x₀ ^ 3 + (A : ℂ) * x₀ + (B : ℂ) := by
      have hc := congrArg pt (ellCoordYNF_sq k A B x_S)
      simpa only [x₀, y₀, map_pow, map_add, map_mul, Sol.commutes, map_intCast] using hc
    have hy₀_ne : y₀ ≠ 0 := by
      have hm := congrArg pt (two_mul_ellCoordYNF_mul_ellInvTwoYNF k A B x_S)
      simp only [map_mul, map_ofNat, map_one] at hm
      intro h0
      change pt (ellCoordYNF k A B x_S) = 0 at h0
      rw [h0, mul_zero, zero_mul] at hm
      exact zero_ne_one hm
    have hx₀_ne : x₀ ≠ ι x_S := by
      have hm := congrArg pt (sub_mul_ellInvSubXsNF k A B x_S)
      simp only [map_mul, map_sub, Sol.commutes, map_one] at hm
      intro h0
      change pt (ellCoordXNF k A B x_S) = ι x_S at h0
      rw [h0, sub_self, zero_mul] at hm
      exact zero_ne_one hm
    obtain ⟨w₀, hw₀_Λ, hw₀_X⟩ := exists_XE_eq_of_not_mem hω₁ τ x₀
    have hw₀_Y_sq : YE ω₁ q w₀ ^ 2 = y₀ ^ 2 := by
      rw [YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hw₀_Λ, hw₀_X, hpt_curve]
    have hmk_u : ∀ w : ℂ, w ∉ Λ → XE ω₁ q w = x₀ → YE ω₁ q w = y₀ →
        ∃ u : EllUniformDomain ω₁ τ z_S, φ u = pt := by
      intro w hw_Λ hwX hwY
      have hw_2Λ : 2 * w ∉ Λ := fun h2 ↦
        hy₀_ne (hwY ▸ YE_eq_zero_of_two_mul_mem_periodLattice hω₁ τ h2)
      have hw_sub : w - z_S ∉ Λ := by
        intro hsub
        have hXeq : XE ω₁ q w = XE ω₁ q z_S := by
          have heq : w = z_S + (w - z_S) := by ring
          conv_lhs => rw [heq]
          exact XE_add_period hω₁ τ z_S hsub
        exact hx₀_ne (hwX ▸ hXeq.trans hx_S)
      have hw_add : w + z_S ∉ Λ := by
        intro hadd
        have hXeq : XE ω₁ q w = XE ω₁ q z_S := by
          have heq : w = -z_S + (w + z_S) := by ring
          conv_lhs => rw [heq]
          rw [XE_add_period hω₁ τ (-z_S) hadd, XE_neg]
        exact hx₀_ne (hwX ▸ hXeq.trans hx_S)
      refine ⟨⟨w, mem_ellUniformDomain_iff.mpr ⟨hw_Λ, hw_2Λ, hw_sub, hw_add⟩⟩, ?_⟩
      exact puncturedEllipticCoverNF_pt_ext
        ((ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S _).trans hwX)
        ((ellCoverMapNF_coordY ι hω₁ τ hA_τ hB_τ hz_S hx_S _).trans hwY)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw₀_Y_sq with hY_pos | hY_neg
    · exact hmk_u w₀ hw₀_Λ hw₀_X hY_pos
    · refine hmk_u (-w₀) (fun hm ↦ hw₀_Λ (by simpa using neg_mem_periodLattice hm))
        (by rw [XE_neg, hw₀_X]) (by rw [YE_neg ω₁ hq1, hY_neg, neg_neg])
  have hφ_open : IsOpenMap φ := by
    rw [isOpenMap_iff_nhds_le]
    intro u₀
    obtain ⟨hu₀_Λ, hu₀_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u₀.2
    let e := A_S.chart ι (φ u₀)
    have hmem_src : φ u₀ ∈ e.source := A_S.mem_chart_source ι (φ u₀)
    have hU_open : IsOpen (ellBadSet ω₁ τ z_S)ᶜ := (isClosed_ellBadSet hω₁ τ z_S).isOpen_compl
    have hΛ_open : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
    have han_X : AnalyticAt ℂ (XE ω₁ q) u₀.1 :=
      (differentiableOn_XE hω₁ τ).analyticAt (hΛ_open.mem_nhds hu₀_Λ)
    have hsd_X : HasStrictDerivAt (XE ω₁ q) (2 * YE ω₁ q u₀.1) u₀.1 := by
      have h1 := han_X.hasStrictDerivAt
      rwa [((hasDerivAt_ZE_and_XE hω₁ τ hu₀_Λ).2).deriv] at h1
    have h2Y_ne : 2 * YE ω₁ q u₀.1 ≠ 0 :=
      mul_ne_zero two_ne_zero (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu₀_Λ hu₀_2Λ).1
    have hnhds_val : Filter.map Subtype.val (𝓝 u₀) = 𝓝 u₀.1 :=
      (hU_open.isOpenEmbedding_subtypeVal).map_nhds_eq u₀
    have hnhds_X : Filter.map (fun u : EllUniformDomain ω₁ τ z_S ↦ XE ω₁ q u.1) (𝓝 u₀) =
        𝓝 (XE ω₁ q u₀.1) := by
      change Filter.map ((XE ω₁ q) ∘ Subtype.val) (𝓝 u₀) = 𝓝 (XE ω₁ q u₀.1)
      rw [← Filter.map_map, hnhds_val]
      exact hsd_X.map_nhds_eq h2Y_ne
    have hnhds_symm : Filter.map e.symm (𝓝 (XE ω₁ q u₀.1)) = 𝓝 (φ u₀) := by
      have he_eq : e (φ u₀) = XE ω₁ q u₀.1 :=
        (A_S.chart_apply ι (φ u₀) (φ u₀)).trans
          (ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀)
      rw [← he_eq]
      exact e.toOpenPartialHomeomorph.symm_map_nhds_eq hmem_src
    have hcongr : (fun u : EllUniformDomain ω₁ τ z_S ↦ e.symm (XE ω₁ q u.1)) =ᶠ[𝓝 u₀] φ := by
      filter_upwards [hφ_cont.continuousAt (e.open_source.mem_nhds hmem_src)] with u hu
      have heu : e (φ u) = XE ω₁ q u.1 :=
        (A_S.chart_apply ι (φ u₀) (φ u)).trans
          (ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u)
      rw [← heu, e.left_inv hu]
    have hmap_eq : Filter.map φ (𝓝 u₀) = 𝓝 (φ u₀) := by
      rw [← Filter.map_congr hcongr]
      change Filter.map (e.symm ∘ fun u : EllUniformDomain ω₁ τ z_S ↦ XE ω₁ q u.1) (𝓝 u₀) =
        𝓝 (φ u₀)
      rw [← Filter.map_map, hnhds_X, hnhds_symm]
    exact hmap_eq.ge
  have horbit : ∀ {u₁ u₂ : EllUniformDomain ω₁ τ z_S},
      φ u₁ = φ u₂ ↔ u₁ ∈ AddAction.orbit (ℤ × ℤ) u₂ := by
    intro u₁ u₂
    obtain ⟨hu₁_Λ, hu₁_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u₁.2
    obtain ⟨hu₂_Λ, hu₂_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u₂.2
    constructor
    · intro hfeq
      have hXeq : XE ω₁ q u₁.1 = XE ω₁ q u₂.1 := by
        simpa only [φ, q, ellCoverMapNF_coordX] using congrArg (· (ellCoordXNF k A B x_S)) hfeq
      have hYeq : YE ω₁ q u₁.1 = YE ω₁ q u₂.1 := by
        simpa only [φ, q, ellCoverMapNF_coordY] using congrArg (· (ellCoordYNF k A B x_S)) hfeq
      have hx_t : tateShortX (uParam ω₁ u₁.1) q = tateShortX (uParam ω₁ u₂.1) q :=
        mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) hXeq
      have hp1 : ∀ m : ℤ, q ^ m * uParam ω₁ u₁.1 ≠ 1 := fun m hm ↦
        hu₁_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u₁.1).mpr ⟨m, hm⟩)
      have hp2 : ∀ m : ℤ, q ^ m * uParam ω₁ u₂.1 ≠ 1 := fun m hm ↦
        hu₂_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u₂.1).mpr ⟨m, hm⟩)
      rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ u₁.1)
          (uParam_ne_zero ω₁ u₂.1) hp1 hp2 hx_t with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiff_Λ : u₁.1 - u₂.1 ∈ Λ :=
          (mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u₁.1 - u₂.1)).mpr
            ⟨m, by rwa [uParam_sub hω₁]⟩
        rcases hdiff_Λ with ⟨m₁, m₂, hm_eq⟩
        refine ⟨(m₁, m₂), Subtype.ext ?_⟩
        rw [coe_vadd_ellUniformDomain, ← hm_eq]; ring
      · exfalso
        have hsum_Λ : u₁.1 + u₂.1 ∈ Λ :=
          (mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u₁.1 + u₂.1)).mpr
            ⟨m, by rwa [uParam_add hω₁]⟩
        have hY_neg : YE ω₁ q u₁.1 = -YE ω₁ q u₂.1 := by
          have heq : u₁.1 = -u₂.1 + (u₁.1 + u₂.1) := by ring
          conv_lhs => rw [heq]
          rw [YE_add_period hω₁ τ (-u₂.1) hsum_Λ, YE_neg ω₁ hq1]
        have hY2_0 : YE ω₁ q u₂.1 = 0 := by
          apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
          rw [mul_zero, two_mul]
          exact add_eq_zero_iff_eq_neg.mpr (hYeq.symm.trans hY_neg)
        exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu₂_Λ hu₂_2Λ).1 hY2_0
    · rintro ⟨⟨m₁, m₂⟩, rfl⟩
      have hlam : (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈ Λ := ⟨m₁, m₂, rfl⟩
      exact puncturedEllipticCoverNF_pt_ext
        (by rw [ellCoverMapNF_coordX, ellCoverMapNF_coordX, coe_vadd_ellUniformDomain]
            exact XE_add_period hω₁ τ u₂.1 hlam)
        (by rw [ellCoverMapNF_coordY, ellCoverMapNF_coordY, coe_vadd_ellUniformDomain]
            exact YE_add_period hω₁ τ u₂.1 hlam)
  have hdisj : ∀ u : EllUniformDomain ω₁ τ z_S,
      ∃ V ∈ 𝓝 u, ∀ m : ℤ × ℤ, ((m +ᵥ ·) '' V ∩ V).Nonempty → m = 0 := by
    intro u
    have hH_pos : 0 < ω₁ * τ.im := mul_pos hω₁ τ.im_pos
    let δ : ℝ := min ω₁ (ω₁ * τ.im) / 3
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let V : Set (EllUniformDomain ω₁ τ z_S) := Subtype.val ⁻¹' Metric.ball u.1 δ
    have hV_nhds : V ∈ 𝓝 u :=
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds u.1 hδ_pos)
    refine ⟨V, hV_nhds, ?_⟩
    rintro ⟨m₁, m₂⟩ ⟨_, ⟨v, hv, rfl⟩, hv'⟩
    simp only [V, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hv hv'
    let lam : ℂ := (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
    have hlam_eq : lam = (((m₁, m₂) +ᵥ v : EllUniformDomain ω₁ τ z_S).1 - u.1) - (v.1 - u.1) := by
      rw [coe_vadd_ellUniformDomain]; dsimp [lam]; ring
    have hnorm_lam : ‖lam‖ < 2 * δ := by
      calc ‖lam‖ = ‖(((m₁, m₂) +ᵥ v : EllUniformDomain ω₁ τ z_S).1 - u.1) - (v.1 - u.1)‖ := by
              rw [hlam_eq]
        _ ≤ ‖((m₁, m₂) +ᵥ v : EllUniformDomain ω₁ τ z_S).1 - u.1‖ + ‖v.1 - u.1‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add hv' hv
        _ = 2 * δ := by ring
    have hm₂_0 : m₂ = 0 := by
      by_contra hm₂_ne
      have hm₂_ge1 : (1 : ℝ) ≤ |(m₂ : ℝ)| := by
        have ha : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr hm₂_ne
        have hc : ((m₂.natAbs : ℕ) : ℝ) = |(m₂ : ℝ)| := by simp
        rw [← hc]; exact_mod_cast ha
      have him_lam : |lam.im| = |(m₂ : ℝ)| * (ω₁ * τ.im) := by
        have hli : lam.im = (m₂ : ℝ) * (ω₁ * τ.im) := by
          dsimp [lam]
          simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im,
            mul_zero, zero_mul, add_zero, zero_add]
        rw [hli, abs_mul, abs_of_pos hH_pos]
      have h1 : ω₁ * τ.im ≤ ‖lam‖ :=
        calc ω₁ * τ.im = 1 * (ω₁ * τ.im) := (one_mul _).symm
          _ ≤ |(m₂ : ℝ)| * (ω₁ * τ.im) := mul_le_mul_of_nonneg_right hm₂_ge1 hH_pos.le
          _ = |lam.im| := him_lam.symm
          _ ≤ ‖lam‖ := Complex.abs_im_le_norm lam
      have h2 : 2 * δ ≤ (2 / 3 : ℝ) * (ω₁ * τ.im) := by
        dsimp [δ]; linarith [min_le_right ω₁ (ω₁ * τ.im)]
      linarith
    have hm₁_0 : m₁ = 0 := by
      by_contra hm₁_ne
      have hm₁_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
        have ha : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr hm₁_ne
        have hc : ((m₁.natAbs : ℕ) : ℝ) = |(m₁ : ℝ)| := by simp
        rw [← hc]; exact_mod_cast ha
      have hnorm_m1 : ‖lam‖ = |(m₁ : ℝ)| * ω₁ := by
        have hle : lam = (m₁ : ℂ) * (ω₁ : ℂ) := by
          dsimp [lam]; rw [hm₂_0]; simp
        rw [hle, norm_mul, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hω₁]
      have h1 : ω₁ ≤ ‖lam‖ := by rw [hnorm_m1]; nlinarith
      have h2 : 2 * δ ≤ (2 / 3 : ℝ) * ω₁ := by
        dsimp [δ]; linarith [min_le_left ω₁ (ω₁ * τ.im)]
      linarith
    exact Prod.ext hm₁_0 hm₂_0
  exact {
    toIsQuotientMap := hφ_open.isQuotientMap hφ_cont hφ_surj
    continuous_const_vadd := (instContinuousConstVAddEllUniformDomain ω₁ τ z_S).1
    apply_eq_iff_mem_orbit := horbit
    disjoint := hdisj
  }

abbrev ellCoverContMapNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S) :
    C(EllUniformDomain ω₁ τ z_S, (puncturedEllipticCoverNF k A B x_S).Pt ι) :=
  ⟨ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S,
    continuous_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S⟩

theorem pull_smul_D_ellCoordXNF_eval {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    [IsAnalyticCurve (EllUniformDomain ω₁ τ z_S)]
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    (g_alg : puncturedEllipticCoverNF k A B x_S)
    {p : ℂ → EllUniformDomain ω₁ τ z_S} {t : ℂ} (hp : HolAt p t) :
    (OneForm.pull (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S)
      (holAt_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S)
      (oneForm ι (g_alg • KaehlerDifferential.D k _ (ellCoordXNF k A B x_S)))).eval p t =
      ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S (p t) g_alg *
        (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 *
          deriv (fun s ↦ (p s).1) t) := by
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  rw [OneForm.pull_eval φ hφ _ hp, oneForm_eval_smul]
  change ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S (p t) g_alg *
      (oneForm ι (KaehlerDifferential.D k _ (ellCoordXNF k A B x_S))).eval
        (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S ∘ p) t = _
  rw [oneForm_eval_D ι ((hφ (p t)).comp hp)]
  have hcoord :
      (fun s : ℂ ↦ (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S ∘ p) s (ellCoordXNF k A B x_S)) =
        ((XE ω₁ q) ∘ fun s : ℂ ↦ (p s).1) := by
    ext s; exact ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S (p s)
  rw [hcoord]
  have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
    (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
  have hX_der : HasDerivAt (XE ω₁ q) (2 * YE ω₁ q ((fun s : ℂ ↦ (p s).1) t))
      ((fun s : ℂ ↦ (p s).1) t) :=
    (hasDerivAt_ZE_and_XE hω₁ τ (mem_ellUniformDomain_iff.mp (p t).2).1).2
  have hcomp_der := HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hX_der hp_der
  rw [hcomp_der.deriv]

theorem regularWord_map_ellFormInvNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁) :
    regularWord (δ.map (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S))
      [ellFormInvNF k A B x_S] = u₁.1 - u₀.1 := by
  let _ : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  rw [regularWord, List.map_singleton, iteratedIntegral_map δ φ hφ, List.map_singleton]
  have hform : OneForm.pull φ hφ (oneForm ι (ellFormInvNF k A B x_S)) =
      OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1) (fun _ ↦ regAt_subtype_val) := by
    ext p t hp
    unfold ellFormInvNF
    rw [pull_smul_D_ellCoordXNF_eval ι hω₁ τ hA_τ hB_τ hz_S hx_S _ hp,
      ellCoverMapNF_invTwoY ι hω₁ τ hA_τ hB_τ hz_S hx_S (p t),
      OneForm.d_eval _ _ hp]
    have h2y : 2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 ≠ 0 :=
      mul_ne_zero two_ne_zero
        (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
          (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
    dsimp only [Function.comp_def]
    rw [← mul_assoc, inv_mul_cancel₀ h2y, one_mul]
  rw [hform, Curves.single_d]

theorem regularWord_map_ellFormXNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    regularWord (δ.map (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S))
      [ellFormXNF k A B x_S] = ellZetaPrim ω₁ q u₁.1 - ellZetaPrim ω₁ q u₀.1 := by
  dsimp only
  let _ : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hΛ_open : IsOpen (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    (isClosed_periodLattice hω₁ τ).isOpen_compl
  have hdiff_prim : DifferentiableOn ℂ (ellZetaPrim ω₁ q)
      (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    fun _ hw ↦ (hasDerivAt_ellZetaPrim hω₁ τ hw).differentiableAt.differentiableWithinAt
  have hf_hol : ∀ v : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ ellZetaPrim ω₁ q u.1) v := fun v ↦
    (holAt_iff.mpr (hdiff_prim.analyticAt
      (hΛ_open.mem_nhds (mem_ellUniformDomain_iff.mp v.2).1))).comp regAt_subtype_val
  rw [regularWord, List.map_singleton, iteratedIntegral_map δ φ hφ, List.map_singleton]
  have hform : OneForm.pull φ hφ (oneForm ι (ellFormXNF k A B x_S)) =
      OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ ellZetaPrim ω₁ q u.1) hf_hol := by
    ext p t hp
    unfold ellFormXNF
    rw [pull_smul_D_ellCoordXNF_eval ι hω₁ τ hA_τ hB_τ hz_S hx_S _ hp,
      map_mul, ellCoverMapNF_coordX, ellCoverMapNF_invTwoY,
      OneForm.d_eval _ _ hp]
    have h2y : 2 * YE ω₁ q (p t).1 ≠ 0 :=
      mul_ne_zero two_ne_zero
        (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
          (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
    have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
      (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
    have hZ_der : HasDerivAt (ellZetaPrim ω₁ q) (XE ω₁ q ((fun s : ℂ ↦ (p s).1) t))
        ((fun s : ℂ ↦ (p s).1) t) :=
      hasDerivAt_ellZetaPrim hω₁ τ (mem_ellUniformDomain_iff.mp (p t).2).1
    have hcomp_der := HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hZ_der hp_der
    change XE ω₁ q (p t).1 * (2 * YE ω₁ q (p t).1)⁻¹ *
        (2 * YE ω₁ q (p t).1 * deriv (fun s : ℂ ↦ (p s).1) t) =
      deriv ((ellZetaPrim ω₁ q) ∘ fun s : ℂ ↦ (p s).1) t
    rw [hcomp_der.deriv]
    calc XE ω₁ q (p t).1 * (2 * YE ω₁ q (p t).1)⁻¹ *
          (2 * YE ω₁ q (p t).1 * deriv (fun s : ℂ ↦ (p s).1) t)
        = XE ω₁ q (p t).1 * ((2 * YE ω₁ q (p t).1)⁻¹ * (2 * YE ω₁ q (p t).1)) *
            deriv (fun s : ℂ ↦ (p s).1) t := by ring
      _ = XE ω₁ q (p t).1 * deriv (fun s : ℂ ↦ (p s).1) t := by
            rw [inv_mul_cancel₀ h2y, mul_one]
  rw [hform, Curves.single_d]

theorem hasDerivAt_psiTheta_of_not_mem_ellBadSetNF {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z_S x₀ y₀ : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = x₀)
    (hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = y₀)
    {w : ℂ} (hw : w ∉ ellBadSet ω₁ τ z_S) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    psiTheta ω₁ q z_S w ≠ 0 ∧
      HasDerivAt (psiTheta ω₁ q z_S)
        ((2 * y₀ * (XE ω₁ q w - x₀)⁻¹ + 2 * ZE ω₁ q z_S) *
          psiTheta ω₁ q z_S w) w := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨hw_Λ, _, hw_sub, hw_add⟩ := mem_ellUniformDomain_iff.mp hw
  have hth_sub_ne : thetaSym ω₁ q (w - z_S) ≠ 0 :=
    fun h0 ↦ hw_sub ((thetaSym_eq_zero_iff hω₁ τ _).mp h0)
  have hth_add_ne : thetaSym ω₁ q (w + z_S) ≠ 0 :=
    fun h0 ↦ hw_add ((thetaSym_eq_zero_iff hω₁ τ _).mp h0)
  have hpsi_ne : psiTheta ω₁ q z_S w ≠ 0 := div_ne_zero hth_sub_ne hth_add_ne
  have hd_sub : HasDerivAt (fun v : ℂ ↦ thetaSym ω₁ q (v - z_S))
      (-ZE ω₁ q (w - z_S) * thetaSym ω₁ q (w - z_S)) w := by
    have hd1 : HasDerivAt (thetaSym ω₁ q)
        (-ZE ω₁ q (w - z_S) * thetaSym ω₁ q (w - z_S)) (w - z_S) := by
      have hd := (differentiable_thetaSym ω₁ hq1 (w - z_S)).hasDerivAt
      have hld := logDeriv_thetaSym_eq_neg_ZE hω₁ τ hw_sub
      dsimp only at hld
      rw [logDeriv_apply, div_eq_iff hth_sub_ne] at hld
      rwa [hld] at hd
    have hlin : HasDerivAt (fun v : ℂ ↦ v - z_S) 1 w := by
      simpa using (hasDerivAt_id w).sub_const z_S
    have hc := HasDerivAt.comp (h := fun v : ℂ ↦ v - z_S) w hd1 hlin
    rwa [mul_one] at hc
  have hd_add : HasDerivAt (fun v : ℂ ↦ thetaSym ω₁ q (v + z_S))
      (-ZE ω₁ q (w + z_S) * thetaSym ω₁ q (w + z_S)) w := by
    have hd1 : HasDerivAt (thetaSym ω₁ q)
        (-ZE ω₁ q (w + z_S) * thetaSym ω₁ q (w + z_S)) (w + z_S) := by
      have hd := (differentiable_thetaSym ω₁ hq1 (w + z_S)).hasDerivAt
      have hld := logDeriv_thetaSym_eq_neg_ZE hω₁ τ hw_add
      dsimp only at hld
      rw [logDeriv_apply, div_eq_iff hth_add_ne] at hld
      rwa [hld] at hd
    have hlin : HasDerivAt (fun v : ℂ ↦ v + z_S) 1 w := by
      simpa using (hasDerivAt_id w).add_const z_S
    have hc := HasDerivAt.comp (h := fun v : ℂ ↦ v + z_S) w hd1 hlin
    rwa [mul_one] at hc
  have hd_div := hd_sub.div hd_add hth_add_ne
  have hX_ne : XE ω₁ q w ≠ XE ω₁ q z_S := by
    intro hxeq
    have hxt : tateShortX (uParam ω₁ w) q = tateShortX (uParam ω₁ z_S) q :=
      mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) hxeq
    have hpw : ∀ m : ℤ, q ^ m * uParam ω₁ w ≠ 1 := fun m hm ↦
      hw_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ w).mpr ⟨m, hm⟩)
    have hpz : ∀ m : ℤ, q ^ m * uParam ω₁ z_S ≠ 1 := fun m hm ↦
      hz_S ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z_S).mpr ⟨m, hm⟩)
    rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ w) (uParam_ne_zero ω₁ z_S)
        hpw hpz hxt with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hw_sub ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (w - z_S)).mpr
        ⟨m, by rwa [uParam_sub hω₁]⟩)
    · exact hw_add ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (w + z_S)).mpr
        ⟨m, by rwa [uParam_add hω₁]⟩)
  have hz_neg : -z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) :=
    fun hm ↦ hz_S (by simpa using neg_mem_periodLattice hm)
  have hq_def : cexp (2 * Real.pi * I * (τ : ℂ)) = q := rfl
  have hch_pos := ZE_chord_slope hω₁ τ hw_Λ hz_S hw_add hX_ne
  have hch_neg := ZE_chord_slope hω₁ τ hw_Λ hz_neg
    (by simpa only [sub_eq_add_neg] using hw_sub) (by rwa [XE_neg])
  dsimp only at hch_pos hch_neg
  rw [← sub_eq_add_neg, ZE_neg hω₁ τ hz_S, XE_neg, YE_neg ω₁ hq1, hx_S, hy_S, hq_def] at hch_neg
  rw [hx_S, hy_S, hq_def] at hch_pos
  have hsub_ne : XE ω₁ q w - x₀ ≠ 0 := by rwa [← hx_S, sub_ne_zero]
  have hZ_diff : ZE ω₁ q (w + z_S) - ZE ω₁ q (w - z_S) =
      2 * y₀ * (XE ω₁ q w - x₀)⁻¹ + 2 * ZE ω₁ q z_S := by
    rw [hch_pos, hch_neg]
    field_simp [hsub_ne]
    ring
  refine ⟨hpsi_ne, ?_⟩
  have hder_eq : ((-ZE ω₁ q (w - z_S) * thetaSym ω₁ q (w - z_S)) * thetaSym ω₁ q (w + z_S) -
      thetaSym ω₁ q (w - z_S) * (-ZE ω₁ q (w + z_S) * thetaSym ω₁ q (w + z_S))) /
      thetaSym ω₁ q (w + z_S) ^ 2 =
      (2 * y₀ * (XE ω₁ q w - x₀)⁻¹ + 2 * ZE ω₁ q z_S) *
        psiTheta ω₁ q z_S w := by
    rw [← hZ_diff]
    unfold psiTheta
    field_simp [hth_add_ne]
    ring
  rw [← hder_eq]
  exact hd_div

theorem psiTheta_eq_mul_cexp_regularWord_map_ellFormThirdNF
    {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S y_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι y_S)
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    psiTheta ω₁ q z_S u₁.1 =
      psiTheta ω₁ q z_S u₀.1 *
        cexp (regularWord (δ.map (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S))
          [ellFormThirdNF k A B x_S y_S] + 2 * ZE ω₁ q z_S * (u₁.1 - u₀.1)) := by
  dsimp only
  let _ : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let ω₃ := OneForm.pull φ hφ (oneForm ι (ellFormThirdNF k A B x_S y_S))
  have hU_open : IsOpen (ellBadSet ω₁ τ z_S)ᶜ := (isClosed_ellBadSet hω₁ τ z_S).isOpen_compl
  have hdiff_psi : DifferentiableOn ℂ (psiTheta ω₁ q z_S) (ellBadSet ω₁ τ z_S)ᶜ :=
    fun _ hw ↦ (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ hz_S hx_S hy_S hw).2.differentiableAt.differentiableWithinAt
  have hpsi_hol : ∀ v : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ psiTheta ω₁ q z_S u.1) v := fun v ↦
    (holAt_iff.mpr (hdiff_psi.analyticAt (hU_open.mem_nhds v.2))).comp regAt_subtype_val
  let E_fn : PathFn u₀ ℂ := fun u δ' ↦
    (-1 : ℂ) * (iteratedIntegral δ' [ω₃] + (2 * ZE ω₁ q z_S) * (u.1 - u₀.1))
  let G_fn : PathFn u₀ ℂ := fun u δ' ↦ cexp (E_fn δ') * psiTheta ω₁ q z_S u.1
  have hG_const : ∀ ⦃v : EllUniformDomain ω₁ τ z_S⦄ (δ' : πpath u₀ v),
      HasPathDerivAt G_fn δ' (fun _ _ ↦ 0) := by
    intro v δ'
    have hd_int : HasPathDerivAt (fun _ η ↦ iteratedIntegral η [ω₃]) δ' ω₃.eval :=
      Curves.single_deriv δ' ω₃
    have hd_val : HasPathDerivAt (fun u _ ↦ u.1 - u₀.1) δ'
        (fun p t ↦ (OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
          (fun _ ↦ regAt_subtype_val)).eval p t - 0) :=
      (Curves.pathDeriv_of_hol (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
        (fun _ ↦ regAt_subtype_val) δ').sub (HasPathDerivAt.const δ' u₀.1)
    have hd_E : HasPathDerivAt E_fn δ'
        (fun p t ↦ (-1 : ℂ) * (ω₃.eval p t +
          (2 * ZE ω₁ q z_S) * ((OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
            (fun _ ↦ regAt_subtype_val)).eval p t - 0))) :=
      (hd_int.add (hd_val.const_mul (2 * ZE ω₁ q z_S))).const_mul (-1 : ℂ)
    have hd_psi := Curves.pathDeriv_of_hol
      (fun u : EllUniformDomain ω₁ τ z_S ↦ psiTheta ω₁ q z_S u.1) hpsi_hol δ'
    refine ((hasPathDerivAt_cexp hd_E).mul hd_psi).congr fun p t hpt hp ↦ ?_
    have hω₃_eval : ω₃.eval p t =
        2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ * deriv (fun s ↦ (p s).1) t := by
      dsimp only [ω₃]
      unfold ellFormThirdNF
      rw [pull_smul_D_ellCoordXNF_eval ι hω₁ τ hA_τ hB_τ hz_S hx_S _ hp,
        map_mul, map_mul, Sol.commutes, map_mul, map_ofNat,
        ellCoverMapNF_invSubXs, ellCoverMapNF_invTwoY]
      have h2y : 2 * YE ω₁ q (p t).1 ≠ 0 :=
        mul_ne_zero two_ne_zero
          (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
            (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
      calc 2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ * (2 * YE ω₁ q (p t).1)⁻¹ *
            (2 * YE ω₁ q (p t).1 * deriv (fun s ↦ (p s).1) t)
          = 2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ *
              ((2 * YE ω₁ q (p t).1)⁻¹ * (2 * YE ω₁ q (p t).1)) *
              deriv (fun s ↦ (p s).1) t := by ring
        _ = 2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ * deriv (fun s ↦ (p s).1) t := by
              rw [inv_mul_cancel₀ h2y, mul_one]
    have hd_u : (OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
        (fun _ ↦ regAt_subtype_val)).eval p t = deriv (fun s ↦ (p s).1) t := by
      rw [OneForm.d_eval _ _ hp]; rfl
    have hd_psi_eval : (OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ psiTheta ω₁ q z_S u.1)
        hpsi_hol).eval p t =
        ((2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ + 2 * ZE ω₁ q z_S) *
          psiTheta ω₁ q z_S (p t).1) * deriv (fun s ↦ (p s).1) t := by
      rw [OneForm.d_eval _ _ hp]
      have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
        (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
      have hpsi_der : HasDerivAt (psiTheta ω₁ q z_S)
          ((2 * ι y_S * (XE ω₁ q ((fun s : ℂ ↦ (p s).1) t) - ι x_S)⁻¹ +
            2 * ZE ω₁ q z_S) * psiTheta ω₁ q z_S ((fun s : ℂ ↦ (p s).1) t))
          ((fun s : ℂ ↦ (p s).1) t) :=
        (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ hz_S hx_S hy_S (p t).2).2
      have hcomp_der := HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hpsi_der hp_der
      exact hcomp_der.deriv
    rw [hω₃_eval, hd_u, hd_psi_eval, hpt]
    ring
  have hconst := PathFn.const_of_deriv_zero hG_const δ
  have hrefl : G_fn (.refl u₀) = psiTheta ω₁ q z_S u₀.1 := by
    dsimp only [G_fn, E_fn]
    rw [iteratedIntegral_refl_cons, sub_self, mul_zero, add_zero, mul_zero,
      Complex.exp_zero, one_mul]
  rw [hrefl] at hconst
  have hint_eq : iteratedIntegral δ [ω₃] =
      regularWord (δ.map φ) [ellFormThirdNF k A B x_S y_S] := by
    rw [regularWord, List.map_singleton, iteratedIntegral_map δ φ hφ, List.map_singleton]
  dsimp only [G_fn, E_fn] at hconst
  rw [hint_eq] at hconst
  set A_exp := regularWord (δ.map φ) [ellFormThirdNF k A B x_S y_S] +
    2 * ZE ω₁ q z_S * (u₁.1 - u₀.1)
  calc psiTheta ω₁ q z_S u₁.1
      = (cexp ((-1 : ℂ) * A_exp) * psiTheta ω₁ q z_S u₁.1) * cexp A_exp := by
        rw [mul_comm (cexp _), mul_assoc, ← Complex.exp_add]
        have h0 : (-1 : ℂ) * A_exp + A_exp = 0 := by ring
        rw [h0, Complex.exp_zero, mul_one]
    _ = psiTheta ω₁ q z_S u₀.1 * cexp A_exp := by rw [hconst]

theorem exists_lift_path_ellUniformDomainNF {k : Type} [Field k] [CharZero k]
    {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u₀ : EllUniformDomain ω₁ τ z_S)
    {y : (puncturedEllipticCoverNF k A B x_S).Pt ι}
    (γ : πpath (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀) y) :
    ∃ (u₁ : EllUniformDomain ω₁ τ z_S)
      (hu₁ : ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₁ = y)
      (δ : πpath u₀ u₁),
      (δ.map (ellCoverContMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S)).cast rfl hu₁.symm = γ := by
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  have hCov := (isAddQuotientCoveringMap_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S).isCoveringMap
  induction γ using Path.Homotopic.Quotient.ind with
  | _ p =>
    obtain ⟨Γ, hΓ_comp, hΓ0⟩ := hCov.exists_path_lifts p.toContinuousMap u₀ p.source
    let u₁ : EllUniformDomain ω₁ τ z_S := Γ 1
    have hu₁ : ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₁ = y :=
      (congrFun hΓ_comp 1).trans p.target
    let p_lift : Path u₀ u₁ := ⟨Γ, hΓ0, rfl⟩
    refine ⟨u₁, hu₁, .mk p_lift, ?_⟩
    have hp_eq : (p_lift.map φ.continuous).cast rfl hu₁.symm = p := by
      apply Path.ext
      funext s
      exact congrFun hΓ_comp s
    change Path.Homotopic.Quotient.mk ((p_lift.map φ.continuous).cast rfl hu₁.symm) =
      Path.Homotopic.Quotient.mk p
    rw [hp_eq]

theorem loop_periods_on_puncturedEllipticCoverNF
    {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S y_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι y_S)
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    (u₀ : EllUniformDomain ω₁ τ z_S)
    (γ : πpath (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀)
      (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀)) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ∃ (m : ℤ × ℤ) (w_S : ℤ),
      (∃ (δ : πpath u₀ (m +ᵥ u₀)),
        (δ.map (ellCoverContMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S)).cast rfl
          ((isAddQuotientCoveringMap_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S).apply_eq_iff_mem_orbit.mpr
            ⟨m, rfl⟩).symm = γ) ∧
      regularWord γ [ellFormInvNF k A B x_S] =
        (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∧
      regularWord γ [ellFormXNF k A B x_S] =
        (m.1 : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) +
          (m.2 : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) ∧
      regularWord γ [ellFormThirdNF k A B x_S y_S] =
        -2 * ZE ω₁ q z_S *
          ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
          (m.2 : ℂ) * (2 * scaleLam ω₁ * z_S) + (w_S : ℂ) * (2 * Real.pi * I) := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hQ := isAddQuotientCoveringMap_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  obtain ⟨u₁, hu₁, δ, hδ⟩ :=
    exists_lift_path_ellUniformDomainNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀ γ
  obtain ⟨m, rfl⟩ := hQ.apply_eq_iff_mem_orbit.mp hu₁
  have hdiff : ((m +ᵥ u₀ : EllUniformDomain ω₁ τ z_S) : ℂ) - u₀.1 =
      (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
    rw [coe_vadd_ellUniformDomain]; ring
  have hInv : regularWord γ [ellFormInvNF k A B x_S] =
      (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
    rw [← hδ, regularWord.cast,
      regularWord_map_ellFormInvNF ι hω₁ τ hA_τ hB_τ hz_S hx_S δ, hdiff]
  have hX : regularWord γ [ellFormXNF k A B x_S] =
      (m.1 : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) +
        (m.2 : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) := by
    rw [← hδ, regularWord.cast,
      regularWord_map_ellFormXNF ι hω₁ τ hA_τ hB_τ hz_S hx_S δ]
    have hp := ellZetaPrim_add_period hω₁ τ (mem_ellUniformDomain_iff.mp u₀.2).1 m
    dsimp only at hp
    simpa [coe_vadd_ellUniformDomain] using hp
  have hpsi_eq := psiTheta_eq_mul_cexp_regularWord_map_ellFormThirdNF
    ι hω₁ τ hA_τ hB_τ hz_S hx_S hy_S δ
  dsimp only at hpsi_eq
  have hpsi_per := psiTheta_add_period hω₁ τ z_S u₀.1 m
  dsimp only at hpsi_per
  have hpsi_ne : psiTheta ω₁ q z_S u₀.1 ≠ 0 :=
    (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ hz_S hx_S hy_S u₀.2).1
  have hexp_eq : cexp (regularWord (δ.map (ellCoverContMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S))
        [ellFormThirdNF k A B x_S y_S] +
      2 * ZE ω₁ q z_S * (((m +ᵥ u₀ : EllUniformDomain ω₁ τ z_S) : ℂ) - u₀.1)) =
      cexp ((m.2 : ℂ) * (2 * scaleLam ω₁ * z_S)) := by
    apply mul_left_cancel₀ hpsi_ne
    change psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S u₀.1 *
        cexp (regularWord (δ.map (ellCoverContMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S))
            [ellFormThirdNF k A B x_S y_S] +
          2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S *
            (((m +ᵥ u₀ : EllUniformDomain ω₁ τ z_S) : ℂ) - u₀.1)) =
      psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S u₀.1 *
        cexp ((m.2 : ℂ) * (2 * scaleLam ω₁ * z_S))
    rw [← hpsi_eq, coe_vadd_ellUniformDomain, hpsi_per, mul_comm]
  rw [hdiff, Complex.exp_eq_exp_iff_exists_int] at hexp_eq
  obtain ⟨w_S, hw_S⟩ := hexp_eq
  have hThird : regularWord γ [ellFormThirdNF k A B x_S y_S] =
      -2 * ZE ω₁ q z_S *
        ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
        (m.2 : ℂ) * (2 * scaleLam ω₁ * z_S) + (w_S : ℂ) * (2 * Real.pi * I) := by
    rw [← hδ, regularWord.cast]
    linear_combination hw_S
  exact ⟨m, w_S, ⟨δ, hδ⟩, hInv, hX, hThird⟩

end NumberFieldPuncturedEllipticCover

/-! ## Section 2: Polymorphic `[m]`-Division Étale Cover and Monodromy -/

section NumberFieldDivisionCoverMonodromy

abbrev ratToEllCoverNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    ℚ →+* puncturedEllipticCoverNF k A B x_S :=
  (algebraMap k (puncturedEllipticCoverNF k A B x_S)).comp (Rat.castHom k)

def ellDivPolyNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) (m : ℕ) :
    (puncturedEllipticCoverNF k A B x_S)[X] :=
  (ellDivPhi A B m).map (ratToEllCoverNF k A B x_S) -
    C (ellCoordXNF k A B x_S) *
      (ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)

theorem monic_ellDivPolyNF (k : Type) [Field k] [CharZero k] {A B : ℤ} (x_S : k) {m : ℕ}
    (hU : ellRawNum A B m ≠ 0)
    (hdeg : (ellDivPsiSq A B m).natDegree < (ellDivPhi A B m).natDegree) :
    (ellDivPolyNF k A B x_S m).Monic := by
  by_cases hnt : Nontrivial (puncturedEllipticCoverNF k A B x_S)
  · have := hnt
    unfold ellDivPolyNF
    have hΦ_orig : (ellDivPhi A B m).Monic := monic_ellDivPhi hU
    have hΦ_mon : ((ellDivPhi A B m).map (ratToEllCoverNF k A B x_S)).Monic := hΦ_orig.map _
    refine hΦ_mon.sub_of_left ?_
    calc (C (ellCoordXNF k A B x_S) *
            (ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)).degree
        ≤ (C (ellCoordXNF k A B x_S)).degree +
            ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)).degree := degree_mul_le _ _
      _ ≤ 0 + ((ellDivPsiSq A B m).natDegree : WithBot ℕ) :=
            add_le_add degree_C_le ((degree_map_le).trans degree_le_natDegree)
      _ = ((ellDivPsiSq A B m).natDegree : WithBot ℕ) := zero_add _
      _ < ((ellDivPhi A B m).natDegree : WithBot ℕ) := WithBot.coe_lt_coe.mpr hdeg
      _ = ((ellDivPhi A B m).map (ratToEllCoverNF k A B x_S)).degree := by
            rw [Polynomial.degree_eq_natDegree hΦ_mon.ne_zero,
              Polynomial.Monic.natDegree_map hΦ_orig]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact @Subsingleton.elim _ hnt _ _

theorem isUnit_mk_ellDivPsiSqNF (k : Type) [Field k] [CharZero k] {A B : ℤ} (x_S : k) {m : ℕ}
    (hU : ellRawNum A B m ≠ 0) :
    IsUnit (AdjoinRoot.mk (ellDivPolyNF k A B x_S m)
      ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S))) := by
  let P_m := ellDivPolyNF k A B x_S m
  let ΦA := (ellDivPhi A B m).map (ratToEllCoverNF k A B x_S)
  let ΨA := (ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)
  obtain ⟨a, b, hab⟩ := (isCoprime_ellDivPhi_ellDivPsiSq hU).map
    (Polynomial.mapRingHom (ratToEllCoverNF k A B x_S))
  change a * ΦA + b * ΨA = 1 at hab
  have hmk_Φ : AdjoinRoot.mk P_m ΦA =
      AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA := by
    have h0 : AdjoinRoot.mk P_m (ΦA - C (ellCoordXNF k A B x_S) * ΨA) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_mul, AdjoinRoot.mk_C] at h0
    exact sub_eq_zero.mp h0
  have h1 := congrArg (AdjoinRoot.mk P_m) hab
  rw [map_add, map_mul, map_mul, map_one, hmk_Φ] at h1
  exact isUnit_iff_exists_inv.mpr
    ⟨AdjoinRoot.mk P_m a * AdjoinRoot.of P_m (ellCoordXNF k A B x_S) + AdjoinRoot.mk P_m b,
      by linear_combination h1⟩

theorem isUnit_mk_derivative_ellDivPolyNF (k : Type) [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] (x_S : k)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (AdjoinRoot.mk (ellDivPolyNF k A B x_S m) (ellDivPolyNF k A B x_S m).derivative) := by
  let P_m := ellDivPolyNF k A B x_S m
  obtain ⟨hU, _, _, _⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  have hwron := ellDivPhi_wronskian_sq_cubic_eq hω₁ τ hA_τ hB_τ hm
  let φQ := ratToEllCoverNF k A B x_S
  let ΦA := (ellDivPhi A B m).map φQ
  let ΨA := (ellDivPsiSq A B m).map φQ
  have hmk_Φ : AdjoinRoot.mk P_m ΦA =
      AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA := by
    have h0 : AdjoinRoot.mk P_m (ΦA - C (ellCoordXNF k A B x_S) * ΨA) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_mul, AdjoinRoot.mk_C] at h0
    exact sub_eq_zero.mp h0
  have hder_P : P_m.derivative = ΦA.derivative - C (ellCoordXNF k A B x_S) * ΨA.derivative := by
    dsimp [P_m, ellDivPolyNF, ΦA, ΨA]
    rw [derivative_sub, derivative_C_mul]
  have hmk_wron : AdjoinRoot.mk P_m ((ellDivPhi A B m).derivative * ellDivPsiSq A B m -
        ellDivPhi A B m * (ellDivPsiSq A B m).derivative |>.map φQ) =
      AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map,
      map_sub, map_mul, map_mul]
    change AdjoinRoot.mk P_m ΦA.derivative * AdjoinRoot.mk P_m ΨA -
        AdjoinRoot.mk P_m ΦA * AdjoinRoot.mk P_m ΨA.derivative = _
    rw [hder_P, map_sub, map_mul, AdjoinRoot.mk_C, hmk_Φ]
    ring
  have hw_map := congrArg (fun p : ℚ[X] ↦ AdjoinRoot.mk P_m (p.map φQ)) hwron
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X] at hw_map
  rw [map_mul, map_pow, hmk_wron] at hw_map
  simp only [map_mul, map_pow, map_add, AdjoinRoot.mk_C] at hw_map
  have hφm_sq : (AdjoinRoot.of P_m (φQ (m : ℚ))) ^ 2 = AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) := by
    rw [← map_pow, ← map_pow]
  change (AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) ^ 2 *
      ((AdjoinRoot.mk P_m X) ^ 3 +
        AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.mk P_m X +
        AdjoinRoot.of P_m (φQ (B : ℚ))) =
      (AdjoinRoot.of P_m (φQ (m : ℚ))) ^ 2 * AdjoinRoot.mk P_m ΨA *
        ((AdjoinRoot.mk P_m ΦA) ^ 3 +
          AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.mk P_m ΦA * (AdjoinRoot.mk P_m ΨA) ^ 2 +
          AdjoinRoot.of P_m (φQ (B : ℚ)) * (AdjoinRoot.mk P_m ΨA) ^ 3) at hw_map
  rw [hφm_sq, hmk_Φ] at hw_map
  have hcubic_Y : (ellCoordXNF k A B x_S) ^ 3 + φQ (A : ℚ) * ellCoordXNF k A B x_S + φQ (B : ℚ) =
      (ellCoordYNF k A B x_S) ^ 2 := by
    simpa [φQ, ratToEllCoverNF] using (ellCoordYNF_sq k A B x_S).symm
  have hrhs_eq : AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * AdjoinRoot.mk P_m ΨA *
        ((AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA) ^ 3 +
          AdjoinRoot.of P_m (φQ (A : ℚ)) *
            (AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA) *
            (AdjoinRoot.mk P_m ΨA) ^ 2 +
          AdjoinRoot.of P_m (φQ (B : ℚ)) * (AdjoinRoot.mk P_m ΨA) ^ 3) =
      AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * (AdjoinRoot.mk P_m ΨA) ^ 4 *
        AdjoinRoot.of P_m ((ellCoordYNF k A B x_S) ^ 2) := by
    have h1 := congrArg (AdjoinRoot.of P_m) hcubic_Y.symm
    rw [map_pow, map_add, map_add, map_pow, map_mul] at h1
    calc AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * AdjoinRoot.mk P_m ΨA *
          ((AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA) ^ 3 +
            AdjoinRoot.of P_m (φQ (A : ℚ)) *
              (AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA) *
              (AdjoinRoot.mk P_m ΨA) ^ 2 +
            AdjoinRoot.of P_m (φQ (B : ℚ)) * (AdjoinRoot.mk P_m ΨA) ^ 3)
        = AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * (AdjoinRoot.mk P_m ΨA) ^ 4 *
            ((AdjoinRoot.of P_m (ellCoordXNF k A B x_S)) ^ 3 +
              AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.of P_m (ellCoordXNF k A B x_S) +
              AdjoinRoot.of P_m (φQ (B : ℚ))) := by ring
      _ = AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * (AdjoinRoot.mk P_m ΨA) ^ 4 *
            AdjoinRoot.of P_m ((ellCoordYNF k A B x_S) ^ 2) := by
            rw [← h1, ← map_pow (AdjoinRoot.of P_m) (ellCoordYNF k A B x_S) 2]
  rw [hrhs_eq] at hw_map
  have hu_m : IsUnit (AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2))) := by
    have hmQ : ((m : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    exact (IsUnit.mk0 _ hmQ).map ((AdjoinRoot.of P_m).comp φQ)
  have hu_Ψ : IsUnit ((AdjoinRoot.mk P_m ΨA) ^ 4) :=
    (isUnit_mk_ellDivPsiSqNF k x_S hU).pow 4
  have hu_Y : IsUnit (AdjoinRoot.of P_m ((ellCoordYNF k A B x_S) ^ 2)) := by
    have hY_unit : IsUnit (ellCoordYNF k A B x_S) :=
      isUnit_iff_exists_inv.mpr ⟨2 * ellInvTwoYNF k A B x_S, by
        linear_combination two_mul_ellCoordYNF_mul_ellInvTwoYNF k A B x_S⟩
    exact (hY_unit.pow 2).map (AdjoinRoot.of P_m)
  have hu_rhs : IsUnit ((AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) ^ 2 *
      ((AdjoinRoot.mk P_m X) ^ 3 +
        AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.mk P_m X +
        AdjoinRoot.of P_m (φQ (B : ℚ)))) := by
    rw [hw_map]; exact (hu_m.mul hu_Ψ).mul hu_Y
  have hu_sq : IsUnit ((AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) ^ 2) :=
    isUnit_of_mul_isUnit_left hu_rhs
  have hu_prod : IsUnit (AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) := by
    rw [sq] at hu_sq; exact isUnit_of_mul_isUnit_left hu_sq
  exact isUnit_of_mul_isUnit_left hu_prod

abbrev ellDivFinEtNF (k : Type) [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] (x_S : k)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    FinEt k (puncturedEllipticCoverNF k A B x_S) :=
  let P_m := ellDivPolyNF k A B x_S m
  have hprops := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  have hmon : P_m.Monic := monic_ellDivPolyNF k x_S hprops.1 hprops.2.2.1
  have hsep : P_m.Separable :=
    separable_of_isUnit_adjoinRoot_mk_derivative
      (isUnit_mk_derivative_ellDivPolyNF k x_S hω₁ τ hA_τ hB_τ hm)
  letI : Algebra.Etale (puncturedEllipticCoverNF k A B x_S) (AdjoinRoot P_m) :=
    EtRoot.etale_adjoinRoot P_m hmon hsep
  letI : Module.Finite (puncturedEllipticCoverNF k A B x_S) (AdjoinRoot P_m) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hmon).basis
  { carrier := AdjoinRoot P_m }

def ellDivYAlgNF (k : Type) [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] (x_S : k)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    AdjoinRoot (ellDivPolyNF k A B x_S m) :=
  let P_m := ellDivPolyNF k A B x_S m
  let hu := isUnit_mk_derivative_ellDivPolyNF k x_S hω₁ τ hA_τ hB_τ hm
  AdjoinRoot.of P_m ((m : puncturedEllipticCoverNF k A B x_S) * ellCoordYNF k A B x_S) *
    AdjoinRoot.mk P_m
      ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)) *
    ((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m)

theorem ellDivPolyNF_eval₂_eq_zero {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    Polynomial.eval₂ (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
      (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁) (ellDivPolyNF k A B x_S m) = 0 := by
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let φu := ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u
  have hu_not_Λ : u.1 ∉ Λ := (mem_ellUniformDomain_iff.mp u.2).1
  have hmz₁_not_Λ : (m : ℂ) * z₁ ∉ Λ := fun hmem ↦
    hu_not_Λ (by
      have heq : u.1 = (m : ℂ) * z₁ - ((m : ℂ) * z₁ - u.1) := by ring
      rw [heq]; exact sub_mem_periodLattice hmem hz₁)
  have hz₁_not_Λ : z₁ ∉ Λ := by
    rintro ⟨a, b, hab⟩
    exact hmz₁_not_Λ ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
  have hXE_m : XE ω₁ q ((m : ℂ) * z₁) = XE ω₁ q u.1 := by
    have heq : (m : ℂ) * z₁ = u.1 + ((m : ℂ) * z₁ - u.1) := by ring
    conv_lhs => rw [heq]; exact XE_add_period hω₁ τ u.1 hz₁
  obtain ⟨_, _, _, han⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  obtain ⟨_, hΦ_eq, _⟩ := han z₁ hz₁_not_Λ hmz₁_not_Λ
  unfold ellDivPolyNF
  rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map]
  have hcomm : φu.toRingHom.comp (ratToEllCoverNF k A B x_S) = algebraMap ℚ ℂ :=
    Subsingleton.elim _ _
  have hX_eval : φu.toRingHom (ellCoordXNF k A B x_S) = XE ω₁ q u.1 :=
    ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u
  rw [hcomm, ← Polynomial.eval_map, ← Polynomial.eval_map, hX_eval, ← hXE_m]
  exact sub_eq_zero.mpr hΦ_eq

def ellDivFiberPtNF {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).Fiber
      (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u) where
  toRingHom := AdjoinRoot.lift (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
    (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁)
    (ellDivPolyNF_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁)
  commutes' _ := AdjoinRoot.lift_of
    (ellDivPolyNF_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁)

theorem ellDivFiberPtNF_root {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
      (AdjoinRoot.root (ellDivPolyNF k A B x_S m)) =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ :=
  AdjoinRoot.lift_root (ellDivPolyNF_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁)

theorem ellDivFiberPtNF_yAlg {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
      (ellDivYAlgNF k x_S hω₁ τ hA_τ hB_τ hm) =
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ := by
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let v := ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
  let P_m := ellDivPolyNF k A B x_S m
  let hu := isUnit_mk_derivative_ellDivPolyNF k x_S hω₁ τ hA_τ hB_τ hm
  have hu_not_Λ : u.1 ∉ Λ := (mem_ellUniformDomain_iff.mp u.2).1
  have hmz₁_not_Λ : (m : ℂ) * z₁ ∉ Λ := fun hmem ↦
    hu_not_Λ (by
      have heq : u.1 = (m : ℂ) * z₁ - ((m : ℂ) * z₁ - u.1) := by ring
      rw [heq]; exact sub_mem_periodLattice hmem hz₁)
  have hz₁_not_Λ : z₁ ∉ Λ := by
    rintro ⟨a, b, hab⟩
    exact hmz₁_not_Λ ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
  have hXE_m : XE ω₁ q ((m : ℂ) * z₁) = XE ω₁ q u.1 := by
    have heq : (m : ℂ) * z₁ = u.1 + ((m : ℂ) * z₁ - u.1) := by ring
    conv_lhs => rw [heq]; exact XE_add_period hω₁ τ u.1 hz₁
  have hYE_m : YE ω₁ q ((m : ℂ) * z₁) = YE ω₁ q u.1 := by
    have heq : (m : ℂ) * z₁ = u.1 + ((m : ℂ) * z₁ - u.1) := by ring
    conv_lhs => rw [heq]; exact YE_add_period hω₁ τ u.1 hz₁
  obtain ⟨_, _, _, han⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  obtain ⟨hΨ_ne, hΦ_eq, hder_eq⟩ := han z₁ hz₁_not_Λ hmz₁_not_Λ
  have hv_mk : ∀ Q : (puncturedEllipticCoverNF k A B x_S)[X],
      v.toRingHom (AdjoinRoot.mk P_m Q) =
        Polynomial.eval₂ (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
          (XE ω₁ q z₁) Q := fun Q ↦
    AdjoinRoot.lift_mk (ellDivPolyNF_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁) Q
  have hcomm : (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom.comp
      (ratToEllCoverNF k A B x_S) = algebraMap ℚ ℂ :=
    Subsingleton.elim _ _
  have hv_Ψ : v.toRingHom (AdjoinRoot.mk P_m
      ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S))) =
      ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) := by
    rw [hv_mk, eval₂_map, hcomm, Polynomial.eval_map]
  have hv_der : v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) =
      ((ellDivPhi A B m).map (algebraMap ℚ ℂ)).derivative.eval (XE ω₁ q z₁) -
        XE ω₁ q u.1 *
          ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).derivative.eval (XE ω₁ q z₁) := by
    rw [hv_mk]
    dsimp [P_m, ellDivPolyNF]
    have hX_eval : (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom (ellCoordXNF k A B x_S) =
        XE ω₁ q u.1 := ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u
    rw [derivative_sub, derivative_C_mul, Polynomial.derivative_map, Polynomial.derivative_map,
      eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map, hcomm,
      ← Polynomial.eval_map, ← Polynomial.eval_map,
      Polynomial.derivative_map, Polynomial.derivative_map, hX_eval]
  have hv_der_inv : v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
      v.toRingHom (((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m)) = 1 := by
    rw [← map_mul v.toRingHom]
    change v.toRingHom ((hu.unit : AdjoinRoot P_m) * ((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m)) = 1
    rw [Units.mul_inv, map_one v.toRingHom]
  have hv_der_ne : v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hv_der_inv
  apply mul_left_cancel₀ (mul_ne_zero hv_der_ne hΨ_ne)
  change v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
      ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) *
      v.toRingHom (ellDivYAlgNF k x_S hω₁ τ hA_τ hB_τ hm) = _
  calc v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
        ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) *
        v.toRingHom (ellDivYAlgNF k x_S hω₁ τ hA_τ hB_τ hm)
      = (v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
          v.toRingHom (((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m))) *
        v.toRingHom (AdjoinRoot.of P_m ((m : puncturedEllipticCoverNF k A B x_S) * ellCoordYNF k A B x_S)) *
        v.toRingHom (AdjoinRoot.mk P_m
          ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S))) *
        ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) := by
          unfold ellDivYAlgNF
          rw [map_mul v.toRingHom, map_mul v.toRingHom]
          ring
    _ = (m : ℂ) * YE ω₁ q u.1 *
          (((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁)) ^ 2 := by
          rw [hv_der_inv, one_mul, hv_Ψ]
          have hof : v.toRingHom (AdjoinRoot.of P_m
              ((m : puncturedEllipticCoverNF k A B x_S) * ellCoordYNF k A B x_S)) =
              (m : ℂ) * YE ω₁ q u.1 := by
            have hc := v.commutes' ((m : puncturedEllipticCoverNF k A B x_S) * ellCoordYNF k A B x_S)
            change v.toRingHom (AdjoinRoot.of P_m _) =
              (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom _ at hc
            have hY_eval : (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
                (ellCoordYNF k A B x_S) = YE ω₁ q u.1 :=
              ellCoverMapNF_coordY ι hω₁ τ hA_τ hB_τ hz_S hx_S u
            rw [hc, map_mul, map_natCast, hY_eval]
          rw [hof]; ring
    _ = v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
          ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) *
          YE ω₁ q z₁ := by
          rw [← hYE_m, hv_der]
          simp only [eval_sub, eval_mul] at hder_eq
          rw [hΦ_eq, hXE_m] at hder_eq
          linear_combination -hder_eq

theorem ellDivPointNF_ext {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    {ι : k →+* ℂ} {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {m : ℕ} {hm : 1 ≤ m}
    {w₁ w₂ : Sol ι (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm)}
    (hbase : (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).proj ι w₁ =
      (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).proj ι w₂)
    (hroot : w₁ (AdjoinRoot.root (ellDivPolyNF k A B x_S m)) =
      w₂ (AdjoinRoot.root (ellDivPolyNF k A B x_S m))) :
    w₁ = w₂ := by
  let P_m := ellDivPolyNF k A B x_S m
  refine Sol.ext fun b ↦ ?_
  induction b using AdjoinRoot.induction_on with
  | ih Q =>
    induction Q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      change w₁.toRingHom (AdjoinRoot.mk P_m (p₁ + p₂)) =
        w₂.toRingHom (AdjoinRoot.mk P_m (p₁ + p₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change w₁.toRingHom (AdjoinRoot.of P_m a * (AdjoinRoot.root P_m) ^ n) =
        w₂.toRingHom (AdjoinRoot.of P_m a * (AdjoinRoot.root P_m) ^ n)
      rw [map_mul, map_mul, map_pow, map_pow]
      have ha : w₁.toRingHom (AdjoinRoot.of P_m a) = w₂.toRingHom (AdjoinRoot.of P_m a) :=
        DFunLike.congr_fun hbase a
      have hr : w₁.toRingHom (AdjoinRoot.root P_m) = w₂.toRingHom (AdjoinRoot.root P_m) := hroot
      rw [ha, hr]

theorem ellDivFiberNF_ext {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    {ι : k →+* ℂ} {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {m : ℕ} {hm : 1 ≤ m}
    {pt : Sol ι (puncturedEllipticCoverNF k A B x_S)}
    {v₁ v₂ : (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).Fiber pt}
    (hroot : v₁ (AdjoinRoot.root (ellDivPolyNF k A B x_S m)) =
      v₂ (AdjoinRoot.root (ellDivPolyNF k A B x_S m))) :
    v₁ = v₂ := by
  let B_m := ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm
  have hpt : B_m.point v₁ = B_m.point v₂ :=
    ellDivPointNF_ext ((B_m.proj_point v₁).trans (B_m.proj_point v₂).symm) hroot
  exact Sol.ext fun b ↦ DFunLike.congr_fun hpt b

theorem ellDivFinEtNF_tr_of_map {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁)
    {z₁₀ : ℂ} (hz₁₀ : (m : ℂ) * z₁₀ - u₀.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    have hz₁₁ : (m : ℂ) * (z₁₀ + (u₁.1 - u₀.1) / (m : ℂ)) - u₁.1 ∈
        periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (m : ℂ) * (z₁₀ + (u₁.1 - u₀.1) / (m : ℂ)) - u₁.1 = (m : ℂ) * z₁₀ - u₀.1 := by
        field_simp [hm_ne]; ring
      rwa [heq]
    (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).tr
      (.of (δ.map (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S)))
      (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀) =
      ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁ := by
  intro hz₁₁
  let B_m := ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let P_m := ellDivPolyNF k A B x_S m
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction δ using Path.Homotopic.Quotient.ind with
  | _ p =>
    let zFn : unitInterval → ℂ := fun s ↦ z₁₀ + ((p s).1 - u₀.1) / (m : ℂ)
    have hzFn_lat : ∀ s : unitInterval, (m : ℂ) * zFn s - (p s).1 ∈ Λ := by
      intro s
      have heq : (m : ℂ) * zFn s - (p s).1 = (m : ℂ) * z₁₀ - u₀.1 := by
        dsimp [zFn]; field_simp [hm_ne]; ring
      rwa [heq]
    have hzFn_not_Λ : ∀ s : unitInterval, zFn s ∉ Λ := by
      intro s ⟨a, b, hab⟩
      have hmz_not : (m : ℂ) * zFn s ∉ Λ := fun hmem ↦
        (mem_ellUniformDomain_iff.mp (p s).2).1 (by
          have heq : (p s).1 = (m : ℂ) * zFn s - ((m : ℂ) * zFn s - (p s).1) := by ring
          rw [heq]; exact sub_mem_periodLattice hmem (hzFn_lat s))
      exact hmz_not ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
    let γ_top : unitInterval → Sol ι B_m := fun s ↦
      B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s))
    have hγ_cont : Continuous γ_top := by
      rw [Sol.continuous_iff]
      intro b
      induction b using AdjoinRoot.induction_on with
      | ih Q =>
        induction Q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          have heq : (fun s ↦ γ_top s (AdjoinRoot.mk P_m (p₁ + p₂))) =
              fun s ↦ γ_top s (AdjoinRoot.mk P_m p₁) + γ_top s (AdjoinRoot.mk P_m p₂) := by
            ext s
            change (γ_top s).toRingHom (AdjoinRoot.mk P_m (p₁ + p₂)) =
              (γ_top s).toRingHom (AdjoinRoot.mk P_m p₁) +
                (γ_top s).toRingHom (AdjoinRoot.mk P_m p₂)
            rw [map_add, map_add]
          rw [heq]; exact ih₁.add ih₂
        | monomial n a =>
          have heq : (fun s ↦ γ_top s (AdjoinRoot.mk P_m (monomial n a))) =
              fun s ↦ φ (p s) a * (XE ω₁ q (zFn s)) ^ n := by
            ext s
            rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
            let vs := ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s)
            change vs.toRingHom (AdjoinRoot.of P_m a * (AdjoinRoot.root P_m) ^ n) = _
            have hvs_a : vs.toRingHom (AdjoinRoot.of P_m a) = φ (p s) a := vs.commutes' a
            have hvs_r : vs.toRingHom (AdjoinRoot.root P_m) = XE ω₁ q (zFn s) :=
              ellDivFiberPtNF_root ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s)
            rw [map_mul, map_pow, hvs_a, hvs_r]
          rw [heq]
          have ha_cont : Continuous (fun s ↦ φ (p s) a) :=
            (Sol.continuous_apply a).comp (φ.continuous.comp p.continuous)
          have hz_cont : Continuous zFn :=
            continuous_const.add
              (((continuous_subtype_val.comp p.continuous).sub continuous_const).div_const _)
          have hXE_cont : Continuous (fun s ↦ XE ω₁ q (zFn s)) :=
            (differentiableOn_XE hω₁ τ).continuousOn.comp_continuous hz_cont hzFn_not_Λ
          exact ha_cont.mul (hXE_cont.pow n)
    have hγ0 : γ_top 0 =
        B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀) := by
      have hp0 : p 0 = u₀ := p.source
      have hz0 : zFn 0 = z₁₀ := by dsimp [zFn]; rw [hp0]; simp
      refine ellDivPointNF_ext ?_ ?_
      · rw [B_m.proj_point, B_m.proj_point, hp0]
      · change ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p 0) (hzFn_lat 0) _ =
          ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀ _
        rw [ellDivFiberPtNF_root, ellDivFiberPtNF_root, hz0]
    have hγ1 : γ_top 1 =
        B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁) := by
      have hp1 : p 1 = u₁ := p.target
      have hz1 : zFn 1 = z₁₀ + (u₁.1 - u₀.1) / (m : ℂ) := by dsimp [zFn]; rw [hp1]
      refine ellDivPointNF_ext ?_ ?_
      · rw [B_m.proj_point, B_m.proj_point, hp1]
      · change ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p 1) (hzFn_lat 1) _ =
          ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁ _
        rw [ellDivFiberPtNF_root, ellDivFiberPtNF_root, hz1]
    let p_up : Path
        (B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀))
        (B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁)) :=
      { toFun := γ_top
        continuous_toFun := hγ_cont
        source' := hγ0
        target' := hγ1 }
    refine (B_m.tr_eq_iff _ _ _).mpr ⟨.of (.mk p_up), ?_⟩
    rw [ProPath.map_of, ← ProPath.of_cast]
    refine congrArg ProPath.of ?_
    change Path.Homotopic.Quotient.mk (p_up.map (B_m.proj ι).continuous) =
      ((Path.Homotopic.Quotient.mk p).map φ).cast
        (B_m.proj_point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀))
        (B_m.proj_point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁))
    refine congrArg Path.Homotopic.Quotient.mk ?_
    exact _root_.Path.ext (funext fun s ↦
      B_m.proj_point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s)))

theorem mem_qbar_of_intermediateField (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (x : L) : (x : ℂ) ∈ qbar :=
  ((Algebra.IsAlgebraic.isAlgebraic x).algHom L.val).isIntegral

theorem ellDivNF_coords_mem_qbar (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {x_S : L} {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = algebraMap L ℂ x_S)
    (pt : Sol (RingHom.id L) (puncturedEllipticCoverNF L A B x_S))
    (u : EllUniformDomain ω₁ τ z_S)
    (hφ : ellCoverMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S u =
      pt.extend (algebraMap L ℂ))
    {m : ℕ} (hm : 1 ≤ m)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∧
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ ∈ qbar ∧
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ ∈ qbar := by
  let ι₀ := algebraMap L ℂ
  let B_m := ellDivFinEtNF L x_S hω₁ τ hA_τ hB_τ hm
  let v := ellDivFiberPtNF ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
  have hz₁_not : z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    intro ⟨a, b, hab⟩
    have hmz_not : (m : ℂ) * z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := fun hmem ↦
      (mem_ellUniformDomain_iff.mp u.2).1 (by
        have heq : u.1 = (m : ℂ) * z₁ - ((m : ℂ) * z₁ - u.1) := by ring
        rw [heq]; exact sub_mem_periodLattice hmem hz₁)
    exact hmz_not ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
  have hpt_alg : (pt.extend ι₀).Algebraic := by
    intro a
    change (pt a : ℂ) ∈ qbar
    exact mem_qbar_of_intermediateField L (pt a)
  have hu_alg : (ellCoverMapNF ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S u).Algebraic :=
    hφ.symm ▸ hpt_alg
  have hv_alg : v.Algebraic := B_m.algebraic hu_alg v
  refine ⟨hz₁_not, ?_, ?_⟩
  · rw [← ellDivFiberPtNF_root ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁]
    exact hv_alg (AdjoinRoot.root _)
  · rw [← ellDivFiberPtNF_yAlg ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁]
    exact hv_alg (ellDivYAlgNF L x_S hω₁ τ hA_τ hB_τ hm)

end NumberFieldDivisionCoverMonodromy

/-! ## Section 3: Number-Field Period Frames, `4 × 4` `GL₂`/Heisenberg Monodromy, and Cleared Height Identity -/

section NumberFieldPeriodFrameAndHeisenberg

open MvPolynomial Analytic

local instance instCurveTopoAssembledNF3 : CurveTopo := CurveTopo.assembled
local instance instPerfectAssembledNF3 : Perfect := Perfect.assembled
local instance instFreeLineAssembledNF3 : FreeLine := FreeLine.assembled
local instance instFreeCoverAssembledNF3 : FreeCover := FreeCover.assembled
local instance instProGaloisAssembledNF3 : ProGalois := ProGalois.assembled
local instance instCoverReadyQualAssembledNF3 : CoverReadyQual := CoverReadyQual.assembled
attribute [local instance] analyticCurve

/-- Canonical additive homomorphism embedding `L`-rational points of
`shortWeierstrassCurve (A : L) (B : L)` into `(Affine.baseChange E.toAffine qbar).Point` via
`inclQbar L : L →ₐ[ℚ] qbar`. -/
def toQbarPointNF (L : IntermediateField ℚ ℂ) [NumberField L] (A B : ℤ) :
    (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point →+
      (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
  (Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) (inclQbar L)).comp
    (affineCurveEqPointEquiv (by
      ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
        Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L =
          (shortWeierstrassCurve (A : L) (B : L)).toAffine)).symm.toAddMonoidHom

theorem qbarToComplexPoint_toQbarPointNF (L : IntermediateField ℚ ℂ) [NumberField L] (A B : ℤ)
    (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) :
    qbarToComplexPoint A B (toQbarPointNF L A B P) =
      mapShortPointRingHom A B (algebraMap L ℂ) P := by
  cases P with
  | zero =>
    change qbarToComplexPoint A B (toQbarPointNF L A B 0) =
      mapShortPointRingHom A B (algebraMap L ℂ) 0
    rw [map_zero, map_zero, map_zero]
  | some x y hns =>
    rw [mapShortPointRingHom_some]
    dsimp [qbarToComplexPoint, toQbarPointNF]
    have h1 : (affineCurveEqPointEquiv (by
        ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
          Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L =
            (shortWeierstrassCurve (A : L) (B : L)).toAffine)).symm (Point.some x y hns) =
        Point.some x y (by
          have h : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L =
              (shortWeierstrassCurve (A : L) (B : L)).toAffine := by
            ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
          rwa [h]) := rfl
    rw [h1, Point.map_some, Point.map_some, affineEqPointEquiv_some]
    rfl

theorem point_map_toQbarPointNF (L : IntermediateField ℚ ℂ) [NumberField L] (A B : ℤ)
    (g : GK L) (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) :
    Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) (g : GQ).toAlgHom
        (toQbarPointNF L A B P) =
      toQbarPointNF L A B P := by
  cases P with
  | zero =>
    change Point.map (g : GQ).toAlgHom (toQbarPointNF L A B 0) = toQbarPointNF L A B 0
    rw [map_zero, Point.map_zero]
  | some x y hns =>
    dsimp [toQbarPointNF]
    have h1 : (affineCurveEqPointEquiv (by
        ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
          Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L =
            (shortWeierstrassCurve (A : L) (B : L)).toAffine)).symm (Point.some x y hns) =
        Point.some x y (by
          have h : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L =
              (shortWeierstrassCurve (A : L) (B : L)).toAffine := by
            ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
          rwa [h]) := rfl
    rw [h1, Point.map_some, Point.map_some]
    congr 1
    · exact apply_inclQbar L g x
    · exact apply_inclQbar L g y

theorem isClosed_galPoint_eq_nf (L : IntermediateField ℚ ℂ) [NumberField L]
    {E : WeierstrassCurve ℚ}
    (P Q₀ : (Affine.baseChange E.toAffine qbar).Point) :
    IsClosed {g : GK L | Point.map (W' := E.toAffine) (g : GQ).toAlgHom P = Q₀} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g₀ hg₀
  have hev : ∀ᶠ g : GK L in 𝓝 g₀,
      Point.map (W' := E.toAffine) (g : GQ).toAlgHom P =
        Point.map (W' := E.toAffine) (g₀ : GQ).toAlgHom P := by
    cases P with
    | zero =>
      refine Filter.Eventually.of_forall fun g ↦ ?_
      change Point.map (g : GQ).toAlgHom 0 = Point.map (g₀ : GQ).toAlgHom 0
      rw [Point.map_zero, Point.map_zero]
    | some x y hns =>
      have hx := (continuous_subtype_val.tendsto g₀).eventually
        (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) (g₀ : GQ))
      have hy := (continuous_subtype_val.tendsto g₀).eventually
        (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic y) (g₀ : GQ))
      filter_upwards [hx, hy] with g hgx hgy
      rw [Point.map_some, Point.map_some]
      congr 1
  filter_upwards [hev] with g hge
  change Point.map (W' := E.toAffine) (g : GQ).toAlgHom P ≠ Q₀
  rw [hge]
  exact hg₀

/-- Packaged analytic-period and cover-endpoint data attached to a non-torsion `L`-rational point
`S` on `shortWeierstrassCurve (A : L) (B : L)` and a complex uniformizer `z_S ∈ ℂ \ Λ`. -/
structure AnalyticPointDataNF (L : IntermediateField ℚ ℂ) [NumberField L] (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    (S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) where
  x_S : L
  y_S : L
  hns_S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Nonsingular x_S y_S
  hS_eq : S = Point.some x_S y_S hns_S
  z_S : ℂ
  hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = algebraMap L ℂ x_S
  hS_param : ellipticParamPoint hω₁ τ hA_τ hB_τ z_S =
    mapShortPointRingHom A B (algebraMap L ℂ) S
  pt2 : Sol (RingHom.id L) (puncturedEllipticCoverNF L A B x_S)
  pt3 : Sol (RingHom.id L) (puncturedEllipticCoverNF L A B x_S)
  u₂ : EllUniformDomain ω₁ τ z_S
  u₃ : EllUniformDomain ω₁ τ z_S
  hφ_2 : ellCoverMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S u₂ =
    pt2.extend (algebraMap L ℂ)
  hφ_3 : ellCoverMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S u₃ =
    pt3.extend (algebraMap L ℂ)
  hu₂ : u₂.1 = 2 * z_S
  hu₃ : u₃.1 = 3 * z_S
  lam_S : L
  γ₁ : πpath (pt2.extend (algebraMap L ℂ)) (pt2.extend (algebraMap L ℂ))
  γ₂ : πpath (pt2.extend (algebraMap L ℂ)) (pt2.extend (algebraMap L ℂ))
  p_S : πpath (pt2.extend (algebraMap L ℂ)) (pt3.extend (algebraMap L ℂ))
  hp_S_lift : ∃ δ_p : πpath u₂ u₃,
    (δ_p.map (ellCoverContMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S)).cast
      hφ_2.symm hφ_3.symm = p_S
  hγ₁_inv : regularWord γ₁ [ellFormInvNF L A B x_S] = (ω₁ : ℂ)
  hγ₂_inv : regularWord γ₂ [ellFormInvNF L A B x_S] = (ω₁ : ℂ) * (τ : ℂ)
  hγ₁_X : regularWord γ₁ [ellFormXNF L A B x_S] =
    -ellEtaScale ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) * (ω₁ : ℂ)
  hlegendre :
    regularWord γ₁ [ellFormInvNF L A B x_S] * regularWord γ₂ [ellFormXNF L A B x_S] -
      regularWord γ₂ [ellFormInvNF L A B x_S] * regularWord γ₁ [ellFormXNF L A B x_S] =
      2 * Real.pi * I
  hp_S_inv : regularWord p_S [ellFormInvNF L A B x_S] = z_S
  hp_S_X : regularWord p_S [ellFormXNF L A B x_S] =
    ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S - algebraMap L ℂ lam_S -
      ellEtaScale ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) * z_S
  hpsi_ratio :
    psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S (3 * z_S) /
      psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S (2 * z_S) =
      cexp (regularWord p_S [ellFormThirdNF L A B x_S y_S] +
        2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S * z_S)
  hloops : ∀ γ : πpath (pt2.extend (algebraMap L ℂ)) (pt2.extend (algebraMap L ℂ)),
    ∃ (m : ℤ × ℤ) (w_S : ℤ),
      (∃ δ : πpath u₂ (m +ᵥ u₂),
        (δ.map (ellCoverContMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S)).cast
          hφ_2.symm
          (((isAddQuotientCoveringMap_ellCoverMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ
            hz_S hx_S).apply_eq_iff_mem_orbit.mpr ⟨m, rfl⟩).trans hφ_2).symm = γ) ∧
      regularWord γ [ellFormInvNF L A B x_S] =
        (m.1 : ℂ) * regularWord γ₁ [ellFormInvNF L A B x_S] +
          (m.2 : ℂ) * regularWord γ₂ [ellFormInvNF L A B x_S] ∧
      regularWord γ [ellFormXNF L A B x_S] =
        (m.1 : ℂ) * regularWord γ₁ [ellFormXNF L A B x_S] +
          (m.2 : ℂ) * regularWord γ₂ [ellFormXNF L A B x_S] ∧
      regularWord γ [ellFormThirdNF L A B x_S y_S] =
        -2 * (regularWord p_S [ellFormXNF L A B x_S] + algebraMap L ℂ lam_S) *
          regularWord γ [ellFormInvNF L A B x_S] +
          2 * regularWord p_S [ellFormInvNF L A B x_S] *
            regularWord γ [ellFormXNF L A B x_S] +
          (w_S : ℂ) * (2 * Real.pi * I)

/-- Construct `AnalyticPointDataNF` for **any** non-torsion `L`-rational point `S ∈ E(L)` and any
complex uniformizer `z_S ∈ ℂ` satisfying `ellipticParamPoint hω₁ τ hA_τ hB_τ z_S = mapShortPointRingHom A B (algebraMap L ℂ) S`. -/
theorem exists_analyticPointDataNF (L : IntermediateField ℚ ℂ) [NumberField L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hS_inf : ¬ IsOfFinAddOrder S)
    {z_S : ℂ}
    (hS_param : ellipticParamPoint hω₁ τ hA_τ hB_τ z_S =
      mapShortPointRingHom A B (algebraMap L ℂ) S) :
    ∃ D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S, D.z_S = z_S := by
  let _ := shortComplex_isElliptic A B
  let ι₀ := algebraMap L ℂ
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hS_ne : ∀ n : ℕ, 1 ≤ n → n • S ≠ 0 := fun n hn h0 ↦
    hS_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, by omega, h0⟩)
  have hmul_not_lat : ∀ n : ℕ, 1 ≤ n → ((n : ℂ) * z_S) ∉ Λ := by
    intro n hn hmem
    have hpt0 : ellipticParamPoint hω₁ τ hA_τ hB_τ ((n : ℂ) * z_S) = 0 :=
      (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ _).mpr hmem
    rw [ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ n z_S, hS_param, ← map_nsmul] at hpt0
    exact hS_ne n hn (mapShortPointRingHom_injective A B ι₀
      (hpt0.trans (mapShortPointRingHom_zero A B ι₀).symm))
  have hz1 : z_S ∉ Λ := by simpa using hmul_not_lat 1 le_rfl
  have hz2 : 2 * z_S ∉ Λ := by simpa using hmul_not_lat 2 (by omega)
  have hz3 : 3 * z_S ∉ Λ := by simpa using hmul_not_lat 3 (by omega)
  have hz4 : 4 * z_S ∉ Λ := by simpa using hmul_not_lat 4 (by omega)
  have hz6 : 6 * z_S ∉ Λ := by simpa using hmul_not_lat 6 (by omega)
  rcases hS_eq : S with _ | ⟨x_S, y_S, hns_S⟩
  · exact (hS_ne 1 le_rfl (by rw [one_nsmul]; exact hS_eq)).elim
  rcases h2S_eq : (2 : ℕ) • (Point.some x_S y_S hns_S :
      (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) with _ | ⟨x_2S, y_2S, hns_2S⟩
  · exact (hS_ne 2 (by omega) (hS_eq ▸ h2S_eq)).elim
  rcases h3S_eq : (3 : ℕ) • (Point.some x_S y_S hns_S :
      (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) with _ | ⟨x_3S, y_3S, hns_3S⟩
  · exact (hS_ne 3 (by omega) (hS_eq ▸ h3S_eq)).elim
  have hcoords : ∀ (n : ℕ) (hn : 1 ≤ n) (x_n y_n : L)
      (hns_n : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Nonsingular x_n y_n),
      n • (Point.some x_S y_S hns_S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) =
        Point.some x_n y_n hns_n →
      XE ω₁ q ((n : ℂ) * z_S) = ι₀ x_n ∧ YE ω₁ q ((n : ℂ) * z_S) = ι₀ y_n := by
    intro n hn x_n y_n hns_n hn_eq
    obtain ⟨hnsC₁, hp1⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ (hmul_not_lat n hn)
    have hpt : ellipticParamPoint hω₁ τ hA_τ hB_τ ((n : ℂ) * z_S) =
        Point.some (ι₀ x_n) (ι₀ y_n) (shortNonsingular_map ι₀ hns_n) := by
      rw [ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ n z_S, hS_param, hS_eq,
        ← map_nsmul, hn_eq, mapShortPointRingHom_some]
    exact Point.some.inj (hp1.symm.trans hpt)
  have hcoords_S : XE ω₁ q z_S = ι₀ x_S ∧ YE ω₁ q z_S = ι₀ y_S := by
    simpa using hcoords 1 le_rfl x_S y_S hns_S (one_nsmul _)
  have hcoords_2S : XE ω₁ q (2 * z_S) = ι₀ x_2S ∧ YE ω₁ q (2 * z_S) = ι₀ y_2S := by
    simpa using hcoords 2 (by omega) x_2S y_2S hns_2S h2S_eq
  have hcoords_3S : XE ω₁ q (3 * z_S) = ι₀ x_3S ∧ YE ω₁ q (3 * z_S) = ι₀ y_3S := by
    simpa using hcoords 3 (by omega) x_3S y_3S hns_3S h3S_eq
  have hu₂_mem : 2 * z_S ∉ ellBadSet ω₁ τ z_S := by
    refine mem_ellUniformDomain_iff.mpr ⟨hz2, ?_, ?_, ?_⟩
    · have h : 2 * (2 * z_S) = 4 * z_S := by ring
      rwa [h]
    · have h : 2 * z_S - z_S = z_S := by ring
      rwa [h]
    · have h : 2 * z_S + z_S = 3 * z_S := by ring
      rwa [h]
  have hu₃_mem : 3 * z_S ∉ ellBadSet ω₁ τ z_S := by
    refine mem_ellUniformDomain_iff.mpr ⟨hz3, ?_, ?_, ?_⟩
    · have h : 2 * (3 * z_S) = 6 * z_S := by ring
      rwa [h]
    · have h : 3 * z_S - z_S = 2 * z_S := by ring
      rwa [h]
    · have h : 3 * z_S + z_S = 4 * z_S := by ring
      rwa [h]
  let u₂ : EllUniformDomain ω₁ τ z_S := ⟨2 * z_S, hu₂_mem⟩
  let u₃ : EllUniformDomain ω₁ τ z_S := ⟨3 * z_S, hu₃_mem⟩
  have hy2_ne : y_2S ≠ 0 := by
    intro h0
    have hc : YE ω₁ q u₂.1 = 0 := by rw [hcoords_2S.2, h0, map_zero]
    exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ hz2 (mem_ellUniformDomain_iff.mp hu₂_mem).2.1).1 hc
  have hy3_ne : y_3S ≠ 0 := by
    intro h0
    have hc : YE ω₁ q u₃.1 = 0 := by rw [hcoords_3S.2, h0, map_zero]
    exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ hz3 (mem_ellUniformDomain_iff.mp hu₃_mem).2.1).1 hc
  have hx2_ne : x_2S ≠ x_S := by
    intro heq
    have hXeq : XE ω₁ q (2 * z_S) = XE ω₁ q z_S := by
      rw [hcoords_2S.1, hcoords_S.1, heq]
    rcases sub_or_add_mem_periodLattice_of_XE_eq hω₁ τ hz2 hz1 hXeq with hsub | hadd
    · exact hz1 (by convert hsub using 1; ring)
    · exact hz3 (by convert hadd using 1; ring)
  have hx3_ne : x_3S ≠ x_S := by
    intro heq
    have hXeq : XE ω₁ q (3 * z_S) = XE ω₁ q z_S := by
      rw [hcoords_3S.1, hcoords_S.1, heq]
    rcases sub_or_add_mem_periodLattice_of_XE_eq hω₁ τ hz3 hz1 hXeq with hsub | hadd
    · exact hz2 (by convert hsub using 1; ring)
    · exact hz4 (by convert hadd using 1; ring)
  have hcurve_2S : y_2S ^ 2 = x_2S ^ 3 + (A : L) * x_2S + (B : L) := by
    apply ι₀.injective
    simp only [map_pow, map_add, map_mul, map_intCast, ← hcoords_2S.1, ← hcoords_2S.2]
    exact YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hz2
  have hcurve_3S : y_3S ^ 2 = x_3S ^ 3 + (A : L) * x_3S + (B : L) := by
    apply ι₀.injective
    simp only [map_pow, map_add, map_mul, map_intCast, ← hcoords_3S.1, ← hcoords_3S.2]
    exact YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hz3
  let pt2 := ellFieldPointNF L A B x_S x_2S y_2S hcurve_2S hy2_ne hx2_ne
  let pt3 := ellFieldPointNF L A B x_S x_3S y_3S hcurve_3S hy3_ne hx3_ne
  have hφ_u₂ : ellCoverMapNF ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 u₂ = pt2.extend ι₀ := by
    refine puncturedEllipticCoverNF_pt_ext ?_ ?_
    · rw [ellCoverMapNF_coordX, Sol.extend_apply]
      dsimp only [u₂, pt2, ellFieldPointNF]
      rw [hcoords_2S.1, mkEllipticCoverPtNF_coordX]
    · rw [ellCoverMapNF_coordY, Sol.extend_apply]
      dsimp only [u₂, pt2, ellFieldPointNF]
      rw [hcoords_2S.2, mkEllipticCoverPtNF_coordY]
  have hφ_u₃ : ellCoverMapNF ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 u₃ = pt3.extend ι₀ := by
    refine puncturedEllipticCoverNF_pt_ext ?_ ?_
    · rw [ellCoverMapNF_coordX, Sol.extend_apply]
      dsimp only [u₃, pt3, ellFieldPointNF]
      rw [hcoords_3S.1, mkEllipticCoverPtNF_coordX]
    · rw [ellCoverMapNF_coordY, Sol.extend_apply]
      dsimp only [u₃, pt3, ellFieldPointNF]
      rw [hcoords_3S.2, mkEllipticCoverPtNF_coordY]
  have : PathConnectedSpace (EllUniformDomain ω₁ τ z_S) :=
    pathConnectedSpace_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMapNF (k := L) ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1
  have hQ := isAddQuotientCoveringMap_ellCoverMapNF (k := L) ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1
  let δ₁ : πpath u₂ (((1, 0) : ℤ × ℤ) +ᵥ u₂) :=
    .mk (PathConnectedSpace.somePath u₂ (((1, 0) : ℤ × ℤ) +ᵥ u₂))
  let δ₂ : πpath u₂ (((0, 1) : ℤ × ℤ) +ᵥ u₂) :=
    .mk (PathConnectedSpace.somePath u₂ (((0, 1) : ℤ × ℤ) +ᵥ u₂))
  let δ_p : πpath u₂ u₃ := .mk (PathConnectedSpace.somePath u₂ u₃)
  have hφ_10 : φ (((1, 0) : ℤ × ℤ) +ᵥ u₂) = pt2.extend ι₀ :=
    (hQ.apply_eq_iff_mem_orbit.mpr ⟨((1, 0) : ℤ × ℤ), rfl⟩).trans hφ_u₂
  have hφ_01 : φ (((0, 1) : ℤ × ℤ) +ᵥ u₂) = pt2.extend ι₀ :=
    (hQ.apply_eq_iff_mem_orbit.mpr ⟨((0, 1) : ℤ × ℤ), rfl⟩).trans hφ_u₂
  let γ₁ : πpath (pt2.extend ι₀) (pt2.extend ι₀) := (δ₁.map φ).cast hφ_u₂.symm hφ_10.symm
  let γ₂ : πpath (pt2.extend ι₀) (pt2.extend ι₀) := (δ₂.map φ).cast hφ_u₂.symm hφ_01.symm
  let p_S : πpath (pt2.extend ι₀) (pt3.extend ι₀) := (δ_p.map φ).cast hφ_u₂.symm hφ_u₃.symm
  have hγ₁_inv : regularWord γ₁ [ellFormInvNF L A B x_S] = (ω₁ : ℂ) := by
    dsimp only [γ₁]
    rw [regularWord.cast, regularWord_map_ellFormInvNF ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ₁,
      coe_vadd_ellUniformDomain]
    simp
  have hγ₂_inv : regularWord γ₂ [ellFormInvNF L A B x_S] = (ω₁ : ℂ) * (τ : ℂ) := by
    dsimp only [γ₂]
    rw [regularWord.cast, regularWord_map_ellFormInvNF ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ₂,
      coe_vadd_ellUniformDomain]
    simp
  have hγ₁_X : regularWord γ₁ [ellFormXNF L A B x_S] = -ellEtaScale ω₁ q * (ω₁ : ℂ) := by
    dsimp only [γ₁]
    rw [regularWord.cast, regularWord_map_ellFormXNF ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ₁,
      coe_vadd_ellUniformDomain]
    have hp := ellZetaPrim_add_period hω₁ τ hz2 (1, 0)
    dsimp only at hp
    simpa using hp
  have hγ₂_X : regularWord γ₂ [ellFormXNF L A B x_S] =
      scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ)) := by
    dsimp only [γ₂]
    rw [regularWord.cast, regularWord_map_ellFormXNF ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ₂,
      coe_vadd_ellUniformDomain]
    have hp := ellZetaPrim_add_period hω₁ τ hz2 (0, 1)
    dsimp only at hp
    simpa using hp
  have hLegendre : regularWord γ₁ [ellFormInvNF L A B x_S] * regularWord γ₂ [ellFormXNF L A B x_S] -
      regularWord γ₂ [ellFormInvNF L A B x_S] * regularWord γ₁ [ellFormXNF L A B x_S] =
      2 * Real.pi * I := by
    rw [hγ₁_inv, hγ₂_inv, hγ₁_X, hγ₂_X]
    have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
    have hlam_mul : (ω₁ : ℂ) * scaleLam ω₁ = 2 * Real.pi * I := by
      unfold scaleLam
      exact mul_div_cancel₀ _ hω₁_ne
    calc (ω₁ : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) -
          (ω₁ : ℂ) * (τ : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ))
        = (ω₁ : ℂ) * scaleLam ω₁ := by ring
      _ = 2 * Real.pi * I := hlam_mul
  have hp_inv : regularWord p_S [ellFormInvNF L A B x_S] = z_S := by
    dsimp only [p_S]
    rw [regularWord.cast, regularWord_map_ellFormInvNF ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ_p]
    dsimp only [u₂, u₃]; ring
  let lam_S : L := (y_2S - y_S) / (x_2S - x_S)
  have hp_X : regularWord p_S [ellFormXNF L A B x_S] =
      ZE ω₁ q z_S - ι₀ lam_S - ellEtaScale ω₁ q * z_S := by
    dsimp only [p_S]
    rw [regularWord.cast, regularWord_map_ellFormXNF ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 δ_p]
    dsimp only [u₂, u₃, ellZetaPrim]
    have h2p1 : 2 * z_S + z_S = 3 * z_S := by ring
    have hX2_ne : XE ω₁ q (2 * z_S) ≠ XE ω₁ q z_S := by
      rw [hcoords_2S.1, hcoords_S.1]
      exact fun h ↦ hx2_ne (ι₀.injective h)
    have hch := ZE_chord_slope hω₁ τ hz2 hz1 (by rwa [h2p1]) hX2_ne
    dsimp only at hch
    rw [h2p1, hcoords_2S.1, hcoords_2S.2, hcoords_S.1, hcoords_S.2] at hch
    rw [hch]
    dsimp [lam_S]
    simp only [map_div₀, map_sub]
    ring
  have hloops : ∀ γ : πpath (pt2.extend ι₀) (pt2.extend ι₀),
      ∃ (m : ℤ × ℤ) (w_S : ℤ),
        (∃ δ : πpath u₂ (m +ᵥ u₂),
          (δ.map φ).cast hφ_u₂.symm ((hQ.apply_eq_iff_mem_orbit.mpr ⟨m, rfl⟩).trans hφ_u₂).symm = γ) ∧
        regularWord γ [ellFormInvNF L A B x_S] =
          (m.1 : ℂ) * regularWord γ₁ [ellFormInvNF L A B x_S] +
            (m.2 : ℂ) * regularWord γ₂ [ellFormInvNF L A B x_S] ∧
        regularWord γ [ellFormXNF L A B x_S] =
          (m.1 : ℂ) * regularWord γ₁ [ellFormXNF L A B x_S] +
            (m.2 : ℂ) * regularWord γ₂ [ellFormXNF L A B x_S] ∧
        regularWord γ [ellFormThirdNF L A B x_S y_S] =
          -2 * (regularWord p_S [ellFormXNF L A B x_S] + ι₀ lam_S) *
            regularWord γ [ellFormInvNF L A B x_S] +
            2 * regularWord p_S [ellFormInvNF L A B x_S] *
              regularWord γ [ellFormXNF L A B x_S] +
            (w_S : ℂ) * (2 * Real.pi * I) := by
    intro γ
    let γ' : πpath (φ u₂) (φ u₂) := γ.cast hφ_u₂ hφ_u₂
    obtain ⟨m, w_S, ⟨δ, hδ⟩, hI1, hI2, hI3⟩ :=
      loop_periods_on_puncturedEllipticCoverNF ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 hcoords_S.2 u₂ γ'
    have hδ_γ : (δ.map φ).cast hφ_u₂.symm
        ((hQ.apply_eq_iff_mem_orbit.mpr ⟨m, rfl⟩).trans hφ_u₂).symm = γ := by
      have hcast_back : ∀ {x₀ x₁ : (puncturedEllipticCoverNF L A B x_S).Pt ι₀}
          (η : πpath x₀ x₀) (he : x₁ = x₀),
          (η.cast he he).cast he.symm he.symm = η := by
        intro _ _ η he; subst he
        induction η using Path.Homotopic.Quotient.ind with
        | _ p => rfl
      have hc := congrArg (fun η : πpath (φ u₂) (φ u₂) ↦ η.cast hφ_u₂.symm hφ_u₂.symm) hδ
      rw [Path.Homotopic.Quotient.cast_cast] at hc
      exact hc.trans (hcast_back γ hφ_u₂)
    have hcw_inv : regularWord γ [ellFormInvNF L A B x_S] = regularWord γ' [ellFormInvNF L A B x_S] :=
      (regularWord.cast γ hφ_u₂ hφ_u₂ _).symm
    have hcw_X : regularWord γ [ellFormXNF L A B x_S] = regularWord γ' [ellFormXNF L A B x_S] :=
      (regularWord.cast γ hφ_u₂ hφ_u₂ _).symm
    have hcw_3 : regularWord γ [ellFormThirdNF L A B x_S y_S] =
        regularWord γ' [ellFormThirdNF L A B x_S y_S] :=
      (regularWord.cast γ hφ_u₂ hφ_u₂ _).symm
    refine ⟨m, w_S, ⟨δ, hδ_γ⟩, ?_, ?_, ?_⟩
    · rw [hcw_inv, hI1, hγ₁_inv, hγ₂_inv]
    · rw [hcw_X, hI2, hγ₁_X, hγ₂_X]
    · rw [hcw_3, hI3, hcw_inv, hI1, hcw_X, hI2, hp_inv, hp_X]
      ring
  have hpsi_p := psiTheta_eq_mul_cexp_regularWord_map_ellFormThirdNF
    (k := L) ι₀ hω₁ τ hA_τ hB_τ hz1 hcoords_S.1 hcoords_S.2 δ_p
  dsimp only at hpsi_p
  have hp_3_cast : regularWord (δ_p.map φ) [ellFormThirdNF L A B x_S y_S] =
      regularWord p_S [ellFormThirdNF L A B x_S y_S] := by
    dsimp only [p_S]; rw [regularWord.cast]
  have hu_diff : u₃.1 - u₂.1 = z_S := by dsimp only [u₂, u₃]; ring
  have hpsi_u2_ne : psiTheta ω₁ q z_S (2 * z_S) ≠ 0 :=
    (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ hz1 hcoords_S.1 hcoords_S.2 hu₂_mem).1
  rw [hp_3_cast, hu_diff] at hpsi_p
  have hratio_cexp :
      psiTheta ω₁ q z_S (3 * z_S) / psiTheta ω₁ q z_S (2 * z_S) =
        cexp (regularWord p_S [ellFormThirdNF L A B x_S y_S] + 2 * ZE ω₁ q z_S * z_S) := by
    dsimp only [u₂, u₃] at hpsi_p ⊢
    rw [div_eq_iff hpsi_u2_ne, mul_comm (cexp _)]
    exact hpsi_p
  exact ⟨{
    x_S := x_S
    y_S := y_S
    hns_S := hns_S
    hS_eq := rfl
    z_S := z_S
    hz_S := hz1
    hx_S := hcoords_S.1
    hS_param := hS_eq ▸ hS_param
    pt2 := pt2
    pt3 := pt3
    u₂ := u₂
    u₃ := u₃
    hφ_2 := hφ_u₂
    hφ_3 := hφ_u₃
    hu₂ := rfl
    hu₃ := rfl
    lam_S := lam_S
    γ₁ := γ₁
    γ₂ := γ₂
    p_S := p_S
    hp_S_lift := ⟨δ_p, rfl⟩
    hγ₁_inv := hγ₁_inv
    hγ₂_inv := hγ₂_inv
    hγ₁_X := hγ₁_X
    hlegendre := hLegendre
    hp_S_inv := hp_inv
    hp_S_X := hp_X
    hpsi_ratio := hratio_cexp
    hloops := hloops }, rfl⟩

namespace AnalyticPointDataNF

variable {L : IntermediateField ℚ ℂ} [NumberField L]
  {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
  {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
  {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
  {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
  {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}

theorem hy_S (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) :
    YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) D.z_S = algebraMap L ℂ D.y_S := by
  let _ := shortComplex_isElliptic A B
  obtain ⟨hns₁, hpt₁⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ D.hz_S
  have hS_map : mapShortPointRingHom A B (algebraMap L ℂ) S =
      Point.some (algebraMap L ℂ D.x_S) (algebraMap L ℂ D.y_S)
        (shortNonsingular_map (algebraMap L ℂ) D.hns_S) :=
    (congrArg (mapShortPointRingHom A B (algebraMap L ℂ)) D.hS_eq).trans
      (mapShortPointRingHom_some A B (algebraMap L ℂ) D.x_S D.y_S D.hns_S)
  have heq := hpt₁.symm.trans (D.hS_param.trans hS_map)
  exact (Point.some.inj heq).2

theorem pt2_extend_ne_pt3_extend (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) :
    D.pt2.extend (algebraMap L ℂ) ≠ D.pt3.extend (algebraMap L ℂ) := by
  intro heq
  have hφ_eq : ellCoverMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.u₃ =
      ellCoverMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.u₂ := by
    rw [D.hφ_3, D.hφ_2, heq]
  obtain ⟨⟨m₁, m₂⟩, hm⟩ :=
    (isAddQuotientCoveringMap_ellCoverMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ
      D.hz_S D.hx_S).apply_eq_iff_mem_orbit.mp hφ_eq
  have hm_val := congrArg Subtype.val hm
  rw [coe_vadd_ellUniformDomain, D.hu₂, D.hu₃] at hm_val
  exact D.hz_S ⟨m₁, m₂, by linear_combination -hm_val⟩

theorem param2_mem_sub (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    (m : ℂ) *
        ((2 * D.z_S + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) -
      D.u₂.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [D.hu₂]
  refine ⟨a₁, a₂, ?_⟩
  field_simp [hm_ne]; ring

theorem param3_mem_sub (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    (m : ℂ) *
        ((3 * D.z_S + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) -
      D.u₃.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [D.hu₃]
  refine ⟨a₁, a₂, ?_⟩
  field_simp [hm_ne]; ring

/-- Analytic `[m]`-division point of `2 • S` shifted by `(a₁ ω₁ + a₂ ω₂) / m`, in `E(qbar)`. -/
def divPt2 (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
  let hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let hq := ellDivNF_coords_mem_qbar L hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt2 D.u₂ D.hφ_2 hm
    (D.param2_mem_sub m a₁ a₂)
  liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ hq.1 hq.2.1 hq.2.2

/-- Analytic `[m]`-division point of `3 • S` shifted by `(a₁ ω₁ + a₂ ω₂) / m`, in `E(qbar)`. -/
def divPt3 (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
  let hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let hq := ellDivNF_coords_mem_qbar L hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
    (D.param3_mem_sub m a₁ a₂)
  liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ hq.1 hq.2.1 hq.2.2

/-- Analytic `[m]`-division point of `S = 3 • S - 2 • S` at parameter `z_S / m`, in `E(qbar)`. -/
def divPt (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
  D.divPt3 m 0 0 - D.divPt2 m 0 0

theorem qbarToComplexPoint_divPt2 (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    qbarToComplexPoint A B (D.divPt2 m a₁ a₂) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((2 * D.z_S + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) := by
  dsimp [divPt2]
  exact qbarToComplexPoint_liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ _ _ _

theorem qbarToComplexPoint_divPt3 (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    qbarToComplexPoint A B (D.divPt3 m a₁ a₂) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((3 * D.z_S + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) := by
  dsimp [divPt3]
  exact qbarToComplexPoint_liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ _ _ _

theorem qbarToComplexPoint_divPt (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] :
    qbarToComplexPoint A B (D.divPt m) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ (D.z_S / (m : ℂ)) := by
  dsimp [divPt]
  rw [map_sub, D.qbarToComplexPoint_divPt3, D.qbarToComplexPoint_divPt2]
  change (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ - (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ =
    (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _
  rw [← map_sub]
  congr 1; push_cast; ring

theorem divPt2_zero_eq_two_nsmul (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] :
    D.divPt2 m 0 0 = (2 : ℕ) • D.divPt m := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_divPt2, D.qbarToComplexPoint_divPt,
    ← ellipticParamPoint_nsmul]
  congr 1; push_cast; ring

theorem divPt3_zero_eq_three_nsmul (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] :
    D.divPt3 m 0 0 = (3 : ℕ) • D.divPt m := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_divPt3, D.qbarToComplexPoint_divPt,
    ← ellipticParamPoint_nsmul]
  congr 1; push_cast; ring

theorem nsmul_divPt (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] :
    m • D.divPt m = toQbarPointNF L A B S := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_divPt, qbarToComplexPoint_toQbarPointNF,
    ← ellipticParamPoint_nsmul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m)),
    D.hS_param]

theorem div_nsmul_divPt (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hdvd : m₁ ∣ m₂) :
    (m₂ / m₁) • D.divPt m₂ = D.divPt m₁ := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_divPt, D.qbarToComplexPoint_divPt,
    ← ellipticParamPoint_nsmul]
  have hm₁ : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₁)
  have hm₂ : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₂)
  congr 1
  rw [Nat.cast_div hdvd hm₁]
  field_simp [hm₁, hm₂]

/-- Analytic `[m]`-torsion group homomorphism `(Fin 2 → ZMod m) →+ E(qbar)[m]`. -/
def torsionHom (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] :
    (Fin 2 → ZMod m) →+
      torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) m where
  toFun v := ⟨D.divPt2 m ((v 0).val : ℤ) ((v 1).val : ℤ) - D.divPt2 m 0 0, by
    change m • (D.divPt2 m ((v 0).val : ℤ) ((v 1).val : ℤ) - D.divPt2 m 0 0) = 0
    apply qbarToComplexPoint_injective A B
    rw [map_zero, map_nsmul, map_sub, D.qbarToComplexPoint_divPt2, D.qbarToComplexPoint_divPt2]
    change m • ((ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ -
        (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _) = 0
    rw [← map_sub, ← map_nsmul]
    change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
    rw [ellipticParamPoint_eq_zero_iff]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    refine ⟨((v 0).val : ℤ), ((v 1).val : ℤ), ?_⟩
    rw [nsmul_eq_mul]
    field_simp [hm_ne]; ring⟩
  map_zero' := by
    apply Subtype.ext
    change D.divPt2 m ((0 : ZMod m).val : ℤ) ((0 : ZMod m).val : ℤ) - D.divPt2 m 0 0 = 0
    simp
  map_add' v w := by
    apply Subtype.ext
    apply qbarToComplexPoint_injective A B
    change qbarToComplexPoint A B (D.divPt2 m (((v + w) 0).val : ℤ) (((v + w) 1).val : ℤ) -
        D.divPt2 m 0 0) =
      qbarToComplexPoint A B ((D.divPt2 m ((v 0).val : ℤ) ((v 1).val : ℤ) - D.divPt2 m 0 0) +
        (D.divPt2 m ((w 0).val : ℤ) ((w 1).val : ℤ) - D.divPt2 m 0 0))
    simp only [map_add, map_sub, D.qbarToComplexPoint_divPt2]
    let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
    change φ _ - φ _ = (φ _ - φ _) + (φ _ - φ _)
    rw [← map_sub, ← map_sub, ← map_sub, ← map_add, ← sub_eq_zero, ← map_sub]
    change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
    rw [ellipticParamPoint_eq_zero_iff]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hmod : ∀ j : Fin 2, ∃ qj : ℤ,
        (((v + w) j).val : ℤ) - ((v j).val : ℤ) - ((w j).val : ℤ) = (m : ℤ) * qj := by
      intro j
      have hdvd : (m : ℤ) ∣ (((v + w) j).val : ℤ) - (((v j).val : ℤ) + ((w j).val : ℤ)) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
        push_cast; simp [Pi.add_apply]
      obtain ⟨qj, hqj⟩ := hdvd
      exact ⟨qj, by linarith⟩
    obtain ⟨q₀, hq₀⟩ := hmod 0
    obtain ⟨q₁, hq₁⟩ := hmod 1
    refine ⟨q₀, q₁, ?_⟩
    have hq₀C : ((((v + w) 0).val : ℤ) : ℂ) - (((v 0).val : ℤ) : ℂ) - (((w 0).val : ℤ) : ℂ) =
        (m : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
    have hq₁C : ((((v + w) 1).val : ℤ) : ℂ) - (((v 1).val : ℤ) : ℂ) - (((w 1).val : ℤ) : ℂ) =
        (m : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
    field_simp [hm_ne]
    linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

theorem qbarToComplexPoint_torsionHom (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (v : Fin 2 → ZMod m) :
    qbarToComplexPoint A B (D.torsionHom m v).1 =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) := by
  change qbarToComplexPoint A B (D.divPt2 m ((v 0).val : ℤ) ((v 1).val : ℤ) - D.divPt2 m 0 0) = _
  rw [map_sub, D.qbarToComplexPoint_divPt2, D.qbarToComplexPoint_divPt2]
  change (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ - (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ =
    (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _
  rw [← map_sub]
  congr 1; push_cast; ring

theorem torsionHom_eq {L' : IntermediateField ℚ ℂ} [NumberField L']
    {S' : (shortWeierstrassCurve (A : L') (B : L')).toAffine.Point}
    (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (D' : AnalyticPointDataNF L' A B hω₁ τ hA_τ hB_τ S')
    (m : ℕ) [NeZero m] :
    D.torsionHom m = D'.torsionHom m := by
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  apply qbarToComplexPoint_injective A B
  rw [D.qbarToComplexPoint_torsionHom, D'.qbarToComplexPoint_torsionHom]

theorem torsionHom_injective (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] :
    Function.Injective (D.torsionHom m) := by
  rw [injective_iff_map_eq_zero]
  intro v hv0
  have h0C : qbarToComplexPoint A B (D.torsionHom m v).1 = 0 := by
    rw [hv0]; exact map_zero (qbarToComplexPoint A B)
  rw [D.qbarToComplexPoint_torsionHom, ellipticParamPoint_eq_zero_iff] at h0C
  obtain ⟨k₁, k₂, hk⟩ := h0C
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmul : ((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
      (m : ℂ) * ((k₁ : ℂ) * (ω₁ : ℂ) + (k₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) := by
    have hk' := (div_eq_iff hm_ne).mp hk
    linear_combination hk'
  have him := congrArg Complex.im hmul
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_im, Complex.natCast_re,
    Complex.intCast_im, Complex.intCast_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_mul, add_zero, zero_add] at him
  have hω₂_im : ω₁ * (τ : ℂ).im ≠ 0 := (mul_pos hω₁ τ.im_pos).ne'
  have hv₁_R : ((v 1).val : ℝ) = (m : ℝ) * (k₂ : ℝ) :=
    mul_right_cancel₀ hω₂_im (by linarith)
  have hv₁_Z : ((v 1).val : ℤ) = (m : ℤ) * k₂ := by exact_mod_cast hv₁_R
  have hv₁_C : ((v 1).val : ℂ) = (m : ℂ) * (k₂ : ℂ) := by exact_mod_cast hv₁_Z
  have hv₀_C : ((v 0).val : ℂ) * (ω₁ : ℂ) = (m : ℂ) * (k₁ : ℂ) * (ω₁ : ℂ) := by
    linear_combination hmul - ((ω₁ : ℂ) * (τ : ℂ)) * hv₁_C
  have hv₀_Z : ((v 0).val : ℤ) = (m : ℤ) * k₁ := by
    have hC := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hω₁.ne') hv₀_C
    exact_mod_cast hC
  ext j
  fin_cases j <;> dsimp
  · rw [← ZMod.natCast_zmod_val (v 0)]
    have : (((v 0).val : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr ⟨k₁, hv₀_Z⟩
    simpa using this
  · rw [← ZMod.natCast_zmod_val (v 1)]
    have : (((v 1).val : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr ⟨k₂, hv₁_Z⟩
    simpa using this

theorem div_nsmul_torsionHom (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hdvd : m₁ ∣ m₂) (v : Fin 2 → ZMod m₂) :
    (m₂ / m₁) • (D.torsionHom m₂ v).1 =
      (D.torsionHom m₁ (fun j ↦ (v j).cast)).1 := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_torsionHom, D.qbarToComplexPoint_torsionHom,
    ← ellipticParamPoint_nsmul]
  let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  change φ _ = φ _
  rw [← sub_eq_zero, ← map_sub]
  change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
  rw [ellipticParamPoint_eq_zero_iff]
  have hm₁ : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₁)
  have hm₂ : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₂)
  have hmod : ∀ j : Fin 2, ∃ qj : ℤ,
      ((v j).val : ℤ) - (((v j).cast : ZMod m₁).val : ℤ) = (m₁ : ℤ) * qj := by
    intro j
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₁).mp ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.cast_eq_val, ZMod.natCast_val, sub_self]
  obtain ⟨q₀, hq₀⟩ := hmod 0
  obtain ⟨q₁, hq₁⟩ := hmod 1
  refine ⟨q₀, q₁, ?_⟩
  have hq₀C : ((v 0).val : ℂ) - (((v 0).cast : ZMod m₁).val : ℂ) = (m₁ : ℂ) * (q₀ : ℂ) := by
    exact_mod_cast hq₀
  have hq₁C : ((v 1).val : ℂ) - (((v 1).cast : ZMod m₁).val : ℂ) = (m₁ : ℂ) * (q₁ : ℂ) := by
    exact_mod_cast hq₁
  rw [Nat.cast_div hdvd hm₁]
  field_simp [hm₁, hm₂]
  linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

theorem torsionHom_mul_quot (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hdvd : m₁ ∣ m₂) (u : Fin 2 → ZMod m₁) :
    (D.torsionHom m₂
        (fun j ↦ ((m₂ / m₁ : ℕ) : ZMod m₂) * ((u j).val : ZMod m₂))).1 =
      (D.torsionHom m₁ u).1 := by
  have hsmul : (fun j : Fin 2 ↦ ((m₂ / m₁ : ℕ) : ZMod m₂) * ((u j).val : ZMod m₂)) =
      (m₂ / m₁) • (fun j : Fin 2 ↦ ((u j).val : ZMod m₂)) := by
    ext j; simp [Pi.smul_apply, nsmul_eq_mul]
  rw [hsmul, map_nsmul, AddSubgroup.coe_nsmul, D.div_nsmul_torsionHom hdvd]
  congr 2
  ext j
  rw [ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]

theorem divPt2_eq_add_torsionHom (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    D.divPt2 m a₁ a₂ =
      D.divPt2 m 0 0 + (D.torsionHom m ![(a₁ : ZMod m), (a₂ : ZMod m)]).1 := by
  apply qbarToComplexPoint_injective A B
  rw [map_add, D.qbarToComplexPoint_divPt2, D.qbarToComplexPoint_divPt2,
    D.qbarToComplexPoint_torsionHom]
  let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  change φ _ = φ _ + φ _
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
  rw [ellipticParamPoint_eq_zero_iff]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨q₀, hq₀⟩ : (m : ℤ) ∣ a₁ - ((a₁ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  obtain ⟨q₁, hq₁⟩ : (m : ℤ) ∣ a₂ - ((a₂ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  refine ⟨q₀, q₁, ?_⟩
  have hq₀C : (a₁ : ℂ) - ((a₁ : ZMod m).val : ℂ) = (m : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
  have hq₁C : (a₂ : ℂ) - ((a₂ : ZMod m).val : ℂ) = (m : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm]
  linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

theorem divPt3_eq_add_torsionHom (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    D.divPt3 m a₁ a₂ =
      D.divPt3 m 0 0 + (D.torsionHom m ![(a₁ : ZMod m), (a₂ : ZMod m)]).1 := by
  apply qbarToComplexPoint_injective A B
  rw [map_add, D.qbarToComplexPoint_divPt3, D.qbarToComplexPoint_divPt3,
    D.qbarToComplexPoint_torsionHom]
  let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  change φ _ = φ _ + φ _
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
  rw [ellipticParamPoint_eq_zero_iff]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨q₀, hq₀⟩ : (m : ℤ) ∣ a₁ - ((a₁ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  obtain ⟨q₁, hq₁⟩ : (m : ℤ) ∣ a₂ - ((a₂ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  refine ⟨q₀, q₁, ?_⟩
  have hq₀C : (a₁ : ℂ) - ((a₁ : ZMod m).val : ℂ) = (m : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
  have hq₁C : (a₂ : ℂ) - ((a₂ : ZMod m).val : ℂ) = (m : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm]
  linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

/-- Residue-`1` contractible loop around `+S` on `puncturedEllipticCoverNF L A B D.x_S`. -/
theorem exists_residue_one_loop (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) :
    ∃ γ_res : πpath (D.pt2.extend (algebraMap L ℂ)) (D.pt2.extend (algebraMap L ℂ)),
      regularWord γ_res [ellFormInvNF L A B D.x_S] = 0 ∧
      regularWord γ_res [ellFormXNF L A B D.x_S] = 0 ∧
      regularWord γ_res [ellFormThirdNF L A B D.x_S D.y_S] = 2 * Real.pi * I := by
  let ι₀ := algebraMap L ℂ
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let z₀ : ℂ := D.z_S
  let C := EllUniformDomain ω₁ τ z₀
  have : IsAnalyticCurve C := isAnalyticCurve_ellUniformDomain hω₁ τ z₀
  have : PathConnectedSpace C := pathConnectedSpace_ellUniformDomain hω₁ τ z₀
  let φ := ellCoverContMapNF (k := L) ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
  let hφ := holAt_ellCoverMapNF (k := L) ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have h2z₀_not_Λ : 2 * z₀ ∉ Λ := D.hu₂ ▸ (mem_ellUniformDomain_iff.mp D.u₂.2).1
  let f_psi : C → ℂ := fun u ↦ psiTheta ω₁ q z₀ u.1 * cexp (-2 * ZE ω₁ q z₀ * u.1)
  have hne_psi : ∀ u : C, f_psi u ≠ 0 := fun u ↦
    mul_ne_zero (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ D.hz_S D.hx_S D.hy_S u.2).1
      (Complex.exp_ne_zero _)
  have hU_open : IsOpen (ellBadSet ω₁ τ z₀)ᶜ := (isClosed_ellBadSet hω₁ τ z₀).isOpen_compl
  have hdiff_psi : DifferentiableOn ℂ (psiTheta ω₁ q z₀) (ellBadSet ω₁ τ z₀)ᶜ :=
    fun _ hw ↦ (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ D.hz_S D.hx_S D.hy_S
      hw).2.differentiableAt.differentiableWithinAt
  have hpsi_hol : ∀ v : C, HolAt (fun u : C ↦ psiTheta ω₁ q z₀ u.1) v := fun v ↦
    (holAt_iff.mpr (hdiff_psi.analyticAt (hU_open.mem_nhds v.2))).comp regAt_subtype_val
  have hexp_entire : Differentiable ℂ (fun w : ℂ ↦ cexp (-2 * ZE ω₁ q z₀ * w)) :=
    ((differentiable_id.const_mul (-2 * ZE ω₁ q z₀)).cexp)
  have hexp_hol : ∀ v : C, HolAt (fun u : C ↦ cexp (-2 * ZE ω₁ q z₀ * u.1)) v := fun v ↦
    (holAt_iff.mpr (hexp_entire.analyticAt v.1)).comp regAt_subtype_val
  have hf_psi : ∀ v : C, HolAt f_psi v := fun v ↦ (hpsi_hol v).mul (hexp_hol v)
  have hpull_dlog :
      OneForm.pull φ hφ (oneForm ι₀ (ellFormThirdNF L A B D.x_S D.y_S)) =
        OneForm.dlog f_psi hf_psi hne_psi := by
    ext p t hp
    rw [OneForm.dlog_eval f_psi hf_psi hne_psi hp]
    unfold ellFormThirdNF
    rw [pull_smul_D_ellCoordXNF_eval ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S _ hp,
      map_mul, map_mul, Sol.commutes, map_mul, map_ofNat,
      ellCoverMapNF_invSubXs, ellCoverMapNF_invTwoY]
    have h2y : 2 * YE ω₁ q (p t).1 ≠ 0 :=
      mul_ne_zero two_ne_zero
        (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
          (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
    have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
      (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
    have hpsi_der : HasDerivAt (psiTheta ω₁ q z₀)
        ((2 * ι₀ D.y_S * (XE ω₁ q (p t).1 - ι₀ D.x_S)⁻¹ + 2 * ZE ω₁ q z₀) *
          psiTheta ω₁ q z₀ (p t).1) (p t).1 :=
      (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ D.hz_S D.hx_S D.hy_S (p t).2).2
    have hexp_der : HasDerivAt (fun w : ℂ ↦ cexp (-2 * ZE ω₁ q z₀ * w))
        (cexp (-2 * ZE ω₁ q z₀ * (p t).1) * (-2 * ZE ω₁ q z₀ * 1)) (p t).1 :=
      ((hasDerivAt_id (p t).1).const_mul (-2 * ZE ω₁ q z₀)).cexp
    have hf_w_der := hpsi_der.mul hexp_der
    have hcomp_der : HasDerivAt (f_psi ∘ p)
        (((2 * ι₀ D.y_S * (XE ω₁ q (p t).1 - ι₀ D.x_S)⁻¹ + 2 * ZE ω₁ q z₀) *
            psiTheta ω₁ q z₀ (p t).1 * cexp (-2 * ZE ω₁ q z₀ * (p t).1) +
          psiTheta ω₁ q z₀ (p t).1 *
            (cexp (-2 * ZE ω₁ q z₀ * (p t).1) * (-2 * ZE ω₁ q z₀ * 1))) *
          deriv (fun s : ℂ ↦ (p s).1) t) t :=
      HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hf_w_der hp_der
    rw [hcomp_der.deriv]
    have hf_ne : f_psi (p t) ≠ 0 := hne_psi (p t)
    dsimp [f_psi, q] at h2y hf_ne ⊢
    have hnum :
        ((2 * ι₀ D.y_S *
              (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 - ι₀ D.x_S)⁻¹ +
              2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀) *
            psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ (p t).1 *
            cexp (-2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ * (p t).1) +
          psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ (p t).1 *
            (cexp (-2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ * (p t).1) *
              (-2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ * 1))) *
          deriv (fun s : ℂ ↦ (p s).1) t =
        (2 * ι₀ D.y_S *
          (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 - ι₀ D.x_S)⁻¹ *
          deriv (fun s : ℂ ↦ (p s).1) t) *
          (psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ (p t).1 *
            cexp (-2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ * (p t).1)) := by
      ring
    rw [hnum, mul_div_cancel_right₀ _ hf_ne]
    have h_lhs :
        2 * ι₀ D.y_S *
            (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 - ι₀ D.x_S)⁻¹ *
            (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1)⁻¹ *
            (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 *
              deriv (fun s : ℂ ↦ (p s).1) t) =
          2 * ι₀ D.y_S *
            (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 - ι₀ D.x_S)⁻¹ *
            ((2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1)⁻¹ *
              (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1)) *
            deriv (fun s : ℂ ↦ (p s).1) t := by ring
    rw [h_lhs, inv_mul_cancel₀ h2y, mul_one]
  have hH_pos : 0 < ω₁ * τ.im := mul_pos hω₁ τ.im_pos
  let δ_lat : ℝ := min ω₁ (ω₁ * τ.im) / 3
  have hδ_lat_pos : 0 < δ_lat := by dsimp [δ_lat]; positivity
  have hnot_mem_Λ_of_small : ∀ {h : ℂ}, h ≠ 0 → ‖h‖ < δ_lat → h ∉ Λ := by
    rintro h hh_ne hh_lt ⟨m₁, m₂, hm⟩
    have hm₂_0 : m₂ = 0 := by
      by_contra hm₂_ne
      have hm₂_ge1 : (1 : ℝ) ≤ |(m₂ : ℝ)| := by
        have ha : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr hm₂_ne
        have hc : ((m₂.natAbs : ℕ) : ℝ) = |(m₂ : ℝ)| := by simp
        rw [← hc]; exact_mod_cast ha
      have him_h : |h.im| = |(m₂ : ℝ)| * (ω₁ * τ.im) := by
        have hli : h.im = (m₂ : ℝ) * (ω₁ * τ.im) := by
          rw [hm]
          simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im,
            mul_zero, zero_mul, add_zero, zero_add]
        rw [hli, abs_mul, abs_of_pos hH_pos]
      have h1 : ω₁ * τ.im ≤ ‖h‖ :=
        calc ω₁ * τ.im = 1 * (ω₁ * τ.im) := (one_mul _).symm
          _ ≤ |(m₂ : ℝ)| * (ω₁ * τ.im) := mul_le_mul_of_nonneg_right hm₂_ge1 hH_pos.le
          _ = |h.im| := him_h.symm
          _ ≤ ‖h‖ := Complex.abs_im_le_norm h
      have h2 : δ_lat ≤ (ω₁ * τ.im) / 3 := by
        dsimp [δ_lat]; linarith [min_le_right ω₁ (ω₁ * τ.im)]
      linarith
    have hm₁_ne : m₁ ≠ 0 := by
      intro hm₁_0; apply hh_ne; rw [hm, hm₁_0, hm₂_0]; simp
    have hm₁_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
      have ha : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr hm₁_ne
      have hc : ((m₁.natAbs : ℕ) : ℝ) = |(m₁ : ℝ)| := by simp
      rw [← hc]; exact_mod_cast ha
    have hnorm_h : ‖h‖ = |(m₁ : ℝ)| * ω₁ := by
      rw [hm, hm₂_0]; simp [abs_of_pos hω₁]
    have h1 : ω₁ ≤ ‖h‖ := by rw [hnorm_h]; nlinarith
    have h2 : δ_lat ≤ ω₁ / 3 := by dsimp [δ_lat]; linarith [min_le_left ω₁ (ω₁ * τ.im)]
    linarith
  have hΛ_open : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
  let U_z₀ : Set ℂ := Λᶜ ∩ ((fun w : ℂ ↦ 2 * w) ⁻¹' Λᶜ) ∩ ((fun w : ℂ ↦ w + z₀) ⁻¹' Λᶜ)
  have hUz₀_open : IsOpen U_z₀ :=
    (hΛ_open.inter (hΛ_open.preimage (by fun_prop))).inter (hΛ_open.preimage (by fun_prop))
  have hz₀_mem : z₀ ∈ U_z₀ :=
    ⟨⟨D.hz_S, h2z₀_not_Λ⟩, by change z₀ + z₀ ∉ Λ; rwa [← two_mul]⟩
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hUz₀_open z₀ hz₀_mem
  let F_loc : ℂ → ℂ := fun h ↦ psiTheta ω₁ q z₀ (z₀ + h) * cexp (-2 * ZE ω₁ q z₀ * (z₀ + h))
  let L₀ : ℂ := (deriv (thetaSym ω₁ q) 0 / thetaSym ω₁ q (2 * z₀)) *
    cexp (-2 * ZE ω₁ q z₀ * z₀)
  have hth_2z₀_ne : thetaSym ω₁ q (2 * z₀) ≠ 0 :=
    fun h0 ↦ h2z₀_not_Λ ((thetaSym_eq_zero_iff hω₁ τ _).mp h0)
  have hL₀_ne : L₀ ≠ 0 :=
    mul_ne_zero (div_ne_zero (deriv_thetaSym_zero_ne_zero hω₁ hq1) hth_2z₀_ne)
      (Complex.exp_ne_zero _)
  have hth0 : thetaSym ω₁ q 0 = 0 :=
    (thetaSym_eq_zero_iff hω₁ τ 0).mpr ⟨0, 0, by simp⟩
  have hslope : Tendsto (fun h : ℂ ↦ thetaSym ω₁ q h / h) (𝓝[≠] 0)
      (𝓝 (deriv (thetaSym ω₁ q) 0)) := by
    have hs := (hasDerivAt_thetaSym_zero ω₁ hq1).tendsto_slope_zero
    rw [← (hasDerivAt_thetaSym_zero ω₁ hq1).deriv] at hs
    refine hs.congr' (Eventually.of_forall fun h ↦ ?_)
    simp [hth0, smul_eq_mul, div_eq_inv_mul]
  have hden_cont : Continuous (fun h : ℂ ↦ thetaSym ω₁ q (z₀ + h + z₀)) :=
    (differentiable_thetaSym ω₁ hq1).continuous.comp (by fun_prop)
  have hden_lim : Tendsto (fun h : ℂ ↦ thetaSym ω₁ q (z₀ + h + z₀)) (𝓝[≠] 0)
      (𝓝 (thetaSym ω₁ q (2 * z₀))) := by
    have h0 : z₀ + (0 : ℂ) + z₀ = 2 * z₀ := by ring
    exact h0 ▸ hden_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hexp_lim : Tendsto (fun h : ℂ ↦ cexp (-2 * ZE ω₁ q z₀ * (z₀ + h))) (𝓝[≠] 0)
      (𝓝 (cexp (-2 * ZE ω₁ q z₀ * z₀))) := by
    have hc : Continuous (fun h : ℂ ↦ cexp (-2 * ZE ω₁ q z₀ * (z₀ + h))) := by fun_prop
    have h0 : -2 * ZE ω₁ q z₀ * (z₀ + (0 : ℂ)) = -2 * ZE ω₁ q z₀ * z₀ := by ring
    exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hquot_lim : Tendsto (fun h : ℂ ↦ F_loc h / (L₀ * h)) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto
        (fun h : ℂ ↦ (((thetaSym ω₁ q h / h) / thetaSym ω₁ q (z₀ + h + z₀)) *
          cexp (-2 * ZE ω₁ q z₀ * (z₀ + h))) / L₀)
        (𝓝[≠] 0) (𝓝 (L₀ / L₀)) :=
      ((hslope.div hden_lim hth_2z₀_ne).mul hexp_lim).div_const L₀
    rw [div_self hL₀_ne] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh_ne
    dsimp [F_loc, psiTheta]
    have hsub : z₀ + h - z₀ = h := by ring
    rw [hsub]
    field_simp [hL₀_ne, hh_ne]
  have hev_ball := hquot_lim.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ball
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := hev_ball
  let r : ℝ := min (min δ₁ δ₂) δ_lat / 2
  have hr_pos : 0 < r := by
    dsimp [r]; exact half_pos (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ_lat_pos)
  have hr_lt₁ : r < δ₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ_lat_pos))
      ((min_le_left _ _).trans (min_le_left _ _))
  have hr_lt₂ : r < δ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ_lat_pos))
      ((min_le_left _ _).trans (min_le_right _ _))
  have hr_lt_lat : r < δ_lat :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ_lat_pos))
      (min_le_right _ _)
  let h_c : ℝ → ℂ := fun t ↦ (r : ℂ) * cexp (2 * Real.pi * I * (t : ℂ))
  have hnorm_hc : ∀ t : ℝ, ‖h_c t‖ = r := by
    intro t
    dsimp [h_c]
    have hexp_eq : 2 * Real.pi * I * (t : ℂ) = (((2 * Real.pi * t : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr_pos]
  have hhc_ne : ∀ t : ℝ, h_c t ≠ 0 := fun t h0 ↦
    hr_pos.ne' (by rw [← hnorm_hc t, h0, norm_zero])
  have hcirc_mem : ∀ t : ℝ, z₀ + h_c t ∉ ellBadSet ω₁ τ z₀ := by
    intro t
    have hdist₂ : dist (z₀ + h_c t) z₀ < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, hnorm_hc t]; exact hr_lt₂
    obtain ⟨⟨h1, h2⟩, h4⟩ := hball₂ hdist₂
    have h3 : (z₀ + h_c t) - z₀ ∉ Λ := by
      rw [add_sub_cancel_left]
      exact hnot_mem_Λ_of_small (hhc_ne t) (by rw [hnorm_hc t]; exact hr_lt_lat)
    exact mem_ellUniformDomain_iff.mpr ⟨h1, h2, h3, h4⟩
  let c_pt : ℝ → C := fun t ↦ ⟨z₀ + h_c t, hcirc_mem t⟩
  have hc_cont : Continuous c_pt := by
    refine Continuous.subtype_mk ?_ _
    dsimp [h_c]; fun_prop
  have hc_endpoints : c_pt 1 = c_pt 0 := by
    apply Subtype.ext
    dsimp [c_pt, h_c]
    simp [Complex.exp_two_pi_mul_I]
  let c₀ : C := c_pt 0
  let p_circ : Path c₀ c₀ :=
    { toFun := fun t : unitInterval ↦ c_pt (t : ℝ)
      continuous_toFun := hc_cont.comp continuous_subtype_val
      source' := rfl
      target' := hc_endpoints }
  let g_t : unitInterval → ℂ := fun t ↦ F_loc (h_c (t : ℝ)) / (L₀ * h_c (t : ℝ))
  have hgt_ball : ∀ t : unitInterval, ‖g_t t - 1‖ < 1 / 2 := by
    intro t
    have hd : dist (h_c (t : ℝ)) 0 < δ₁ := by
      rw [dist_zero_right, hnorm_hc]; exact hr_lt₁
    have hb := hball₁ hd (hhc_ne (t : ℝ))
    rwa [dist_eq_norm] at hb
  have hgt_ne : ∀ t : unitInterval, g_t t ≠ 0 := by
    intro t h0
    have hb := hgt_ball t
    rw [h0] at hb; norm_num at hb
  have hgt_cont : Continuous g_t := by
    have hpsi_c : Continuous (fun t : unitInterval ↦ psiTheta ω₁ q z₀ (p_circ t).1) :=
      hdiff_psi.continuousOn.comp_continuous (continuous_subtype_val.comp p_circ.continuous)
        (fun t ↦ (p_circ t).2)
    have hexp_c : Continuous (fun t : unitInterval ↦ cexp (-2 * ZE ω₁ q z₀ * (p_circ t).1)) := by
      have hp1 : Continuous (fun t : unitInterval ↦ (p_circ t).1) :=
        continuous_subtype_val.comp p_circ.continuous
      exact ((hp1.const_mul (-2 * ZE ω₁ q z₀)).cexp)
    have hFloc_c : Continuous (fun t : unitInterval ↦ F_loc (h_c (t : ℝ))) := hpsi_c.mul hexp_c
    have hden_c : Continuous (fun t : unitInterval ↦ L₀ * h_c (t : ℝ)) := by
      dsimp [h_c]; fun_prop
    exact hFloc_c.div hden_c (fun t ↦ mul_ne_zero hL₀_ne (hhc_ne (t : ℝ)))
  let l_branch : unitInterval → ℂ :=
    fun t ↦ 2 * Real.pi * I * ((t : ℝ) : ℂ) + Complex.log (g_t t)
  have hl_cont : Continuous l_branch := by
    refine Continuous.add (by fun_prop) (hgt_cont.clog fun t ↦ ?_)
    have hlt1 : ‖g_t t - 1‖ < 1 := lt_trans (hgt_ball t) (by norm_num)
    exact Complex.ball_one_subset_slitPlane (by rwa [Metric.mem_ball, dist_eq_norm])
  have hl_exp : ∀ t : unitInterval,
      cexp (l_branch t - l_branch 0) = f_psi (p_circ t) / f_psi (p_circ 0) := by
    intro t
    have hl0 : l_branch 0 = Complex.log (g_t 0) := by
      dsimp [l_branch]; simp
    have hdiff_l : l_branch t - l_branch 0 =
        2 * Real.pi * I * ((t : ℝ) : ℂ) + (Complex.log (g_t t) - Complex.log (g_t 0)) := by
      rw [hl0]; dsimp [l_branch]; ring
    rw [hdiff_l, Complex.exp_add, Complex.exp_sub,
      Complex.exp_log (hgt_ne t), Complex.exp_log (hgt_ne 0)]
    have hhc0 : h_c 0 = (r : ℂ) := by dsimp [h_c]; simp
    have hhct : cexp (2 * Real.pi * I * ((t : ℝ) : ℂ)) = h_c (t : ℝ) / h_c 0 := by
      rw [hhc0]; dsimp [h_c]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    rw [hhct]
    have hF_eq : ∀ s : unitInterval, F_loc (h_c (s : ℝ)) = f_psi (p_circ s) := fun _ ↦ rfl
    have hF_0 : F_loc (h_c 0) = f_psi (p_circ 0) := rfl
    dsimp [g_t]
    rw [hF_eq t, hF_0]
    have hd_t : L₀ * h_c (t : ℝ) ≠ 0 := mul_ne_zero hL₀_ne (hhc_ne (t : ℝ))
    have hd_0 : L₀ * h_c 0 ≠ 0 := mul_ne_zero hL₀_ne (hhc_ne 0)
    have hf0_ne : f_psi (p_circ 0) ≠ 0 := hne_psi (p_circ 0)
    have hgt0_ne : f_psi (p_circ 0) / (L₀ * h_c 0) ≠ 0 := div_ne_zero hf0_ne hd_0
    have hhc0_ne : h_c 0 ≠ 0 := hhc_ne 0
    field_simp [hd_t, hd_0, hf0_ne, hgt0_ne, hhc0_ne]
    exact mul_div_cancel_left₀ _ (hhc_ne (t : ℝ))
  have hint_circ : iteratedIntegral (.mk p_circ) [OneForm.dlog f_psi hf_psi hne_psi] =
      2 * Real.pi * I := by
    rw [OneForm.integral_dlog f_psi hf_psi hne_psi p_circ l_branch hl_cont hl_exp]
    have hgt1 : g_t 1 = g_t 0 := by
      dsimp [g_t, h_c]
      simp [Complex.exp_two_pi_mul_I]
    dsimp [l_branch]
    rw [hgt1]
    simp
  let η : πpath D.u₂ c₀ := .mk (PathConnectedSpace.somePath D.u₂ c₀)
  let δ_res : πpath D.u₂ D.u₂ := (η.trans (.mk p_circ)).trans η.symm
  let γ_res : πpath (D.pt2.extend ι₀) (D.pt2.extend ι₀) :=
    (δ_res.map φ).cast D.hφ_2.symm D.hφ_2.symm
  refine ⟨γ_res, ?_, ?_, ?_⟩
  · dsimp [γ_res]
    rw [regularWord.cast, regularWord_map_ellFormInvNF ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S δ_res,
      sub_self]
  · dsimp [γ_res]
    rw [regularWord.cast, regularWord_map_ellFormXNF ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S δ_res,
      sub_self]
  · dsimp [γ_res]
    rw [regularWord.cast, regularWord, List.map_singleton,
      iteratedIntegral_map δ_res φ hφ, List.map_singleton, hpull_dlog]
    dsimp [δ_res]
    rw [Curves.single_conjugate, hint_circ]

/-- Canonical `4 × 4` period matrix `Π_S` attached to `D : AnalyticPointDataNF`. -/
def periodMat (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let g1_0 := regularWord D.γ₁ [ellFormInvNF L A B D.x_S]
  let g2_0 := regularWord D.γ₂ [ellFormInvNF L A B D.x_S]
  let p_0 := regularWord D.p_S [ellFormInvNF L A B D.x_S]
  let g1_1 := regularWord D.γ₁ [ellFormXNF L A B D.x_S]
  let g2_1 := regularWord D.γ₂ [ellFormXNF L A B D.x_S]
  let p_1 := regularWord D.p_S [ellFormXNF L A B D.x_S]
  let p_2 := regularWord D.p_S [ellFormThirdNF L A B D.x_S D.y_S]
  let g1_2 := -2 * (p_1 + algebraMap L ℂ D.lam_S) * g1_0 + 2 * p_0 * g1_1
  let g2_2 := -2 * (p_1 + algebraMap L ℂ D.lam_S) * g2_0 + 2 * p_0 * g2_1
  !![g1_0, g2_0, 0, p_0;
     g1_1, g2_1, 0, p_1;
     g1_2, g2_2, 2 * Real.pi * I, p_2;
     0, 0, 0, 1]

theorem det_periodMat (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) :
    D.periodMat.det = (2 * Real.pi * I) ^ 2 := by
  have hcalc : D.periodMat.det =
      (regularWord D.γ₁ [ellFormInvNF L A B D.x_S] *
          regularWord D.γ₂ [ellFormXNF L A B D.x_S] -
        regularWord D.γ₂ [ellFormInvNF L A B D.x_S] *
          regularWord D.γ₁ [ellFormXNF L A B D.x_S]) *
      (2 * Real.pi * I) := by
    simp only [periodMat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.succAbove, Fin.lt_def, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
    dsimp
    norm_num
    ring
  rw [hcalc, D.hlegendre, sq]

theorem isUnit_periodMat (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) :
    IsUnit D.periodMat := by
  rw [Matrix.isUnit_iff_isUnit_det, D.det_periodMat]
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact (pow_ne_zero 2 h2pi).isUnit

/-- Invertible `4 × 4` period matrix `Π_S ∈ GL (Fin 4) ℂ` of `D`. -/
def periodGL (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) :
    GL (Fin 4) ℂ :=
  D.isUnit_periodMat.unit

@[simp] theorem periodGL_val (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) :
    D.periodGL.val = D.periodMat := rfl

end AnalyticPointDataNF

/-- Packaged depth-`1` `PathFrame` on `puncturedEllipticCoverNF L A B D.x_S` with `4 × d` de Rham
reduction matrix `R_mat : Matrix (Fin 4) (Word α 1) L` and split integer Betti factorization
`Z_mat * W_mat = 1`. -/
structure EllipticPeriodFrameNF {L : IntermediateField ℚ ℂ} [NumberField L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) where
  α : Type
  instFin : Finite α
  instDec : DecidableEq α
  b : PathBasis (Sol (algebraMap L ℂ) (puncturedEllipticCoverNF L A B D.x_S)) α
  ω : α → KaehlerDifferential L (puncturedEllipticCoverNF L A B D.x_S)
  hbasis : IsFormBasis ω
  hb_ref : b.refPath (D.pt2.extend (algebraMap L ℂ))
    (D.pt3.extend (algebraMap L ℂ)) = D.p_S
  γ_res : πpath (D.pt2.extend (algebraMap L ℂ)) (D.pt2.extend (algebraMap L ℂ))
  w₁ : ℤ
  w₂ : ℤ
  R_mat : Matrix (Fin 4) (Word α 1) L
  Z_mat : Matrix (Fin 4) (Word α 1) ℤ
  W_mat : Matrix (Word α 1) (Fin 4) ℤ
  hZW :
    let _ := instFin
    let _ := instDec
    Z_mat * W_mat = 1
  hZ_row3 : ∀ w : Word α 1, Z_mat 3 w = word1Elim 1 (fun _ ↦ 0) w
  hRP :
    let _ := instFin
    let _ := instDec
    (R_mat.map (algebraMap L ℂ)) *
      (b.compGL ω 1 (D.pt2.extend (algebraMap L ℂ))
        (D.pt3.extend (algebraMap L ℂ))).val =
      D.periodMat * (Z_mat.map (Int.cast : ℤ → ℂ))
  hW_col0 :
    let _ := instFin
    let _ := instDec
    ∀ w : Word α 1,
      W_mat w 0 =
        ((b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w) -
          w₁ * ((b.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w)
  hW_col1 :
    let _ := instFin
    let _ := instDec
    ∀ w : Word α 1,
      W_mat w 1 =
        ((b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w) -
          w₂ * ((b.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w)
  hW_col2 :
    let _ := instFin
    let _ := instDec
    ∀ w : Word α 1,
      W_mat w 2 = (b.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w
  hW_col3 :
    let _ := instFin
    let _ := instDec
    ∀ w : Word α 1,
      W_mat w 3 = (b.betti ℤ 1 D.p_S).coeff w
  hZ_betti_p :
    let _ := instFin
    let _ := instDec
    Z_mat *ᵥ (b.betti ℤ 1 D.p_S).coeff = ![0, 0, 0, 1]
  hZ_betti_γ₁ :
    let _ := instFin
    let _ := instDec
    Z_mat *ᵥ (b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff = ![1, 0, w₁, 1]
  hZ_betti_γ₂ :
    let _ := instFin
    let _ := instDec
    Z_mat *ᵥ (b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff = ![0, 1, w₂, 1]
  hZ_betti_res :
    let _ := instFin
    let _ := instDec
    Z_mat *ᵥ (b.betti ℤ 1 (γ_res.trans D.p_S)).coeff = ![0, 0, 1, 1]
  hZ_betti_any :
    let _ := instFin
    let _ := instDec
    ∀ (γ : πpath (D.pt2.extend (algebraMap L ℂ)) (D.pt2.extend (algebraMap L ℂ)))
      (a₀ a₁ a₂ : ℤ),
      regularWord γ [ellFormInvNF L A B D.x_S] =
        (a₀ : ℂ) * regularWord D.γ₁ [ellFormInvNF L A B D.x_S] +
          (a₁ : ℂ) * regularWord D.γ₂ [ellFormInvNF L A B D.x_S] →
      regularWord γ [ellFormXNF L A B D.x_S] =
        (a₀ : ℂ) * regularWord D.γ₁ [ellFormXNF L A B D.x_S] +
          (a₁ : ℂ) * regularWord D.γ₂ [ellFormXNF L A B D.x_S] →
      regularWord γ [ellFormThirdNF L A B D.x_S D.y_S] =
        -2 * (regularWord D.p_S [ellFormXNF L A B D.x_S] + algebraMap L ℂ D.lam_S) *
          regularWord γ [ellFormInvNF L A B D.x_S] +
          2 * regularWord D.p_S [ellFormInvNF L A B D.x_S] *
            regularWord γ [ellFormXNF L A B D.x_S] +
          (a₂ : ℂ) * (2 * Real.pi * I) →
      Z_mat *ᵥ (b.betti ℤ 1 (γ.trans D.p_S)).coeff = ![a₀, a₁, a₂, 1]

attribute [instance] EllipticPeriodFrameNF.instFin EllipticPeriodFrameNF.instDec

/-- Associated `PathFrame` over `L` with endpoints `D.pt2` and `D.pt3`. -/
abbrev EllipticPeriodFrameNF.frame {L : IntermediateField ℚ ℂ} [NumberField L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    {D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S}
    (EF : EllipticPeriodFrameNF D) :
    PathFrame L (puncturedEllipticCoverNF L A B D.x_S) EF.α where
  x := D.pt2
  y := D.pt3
  b := EF.b
  ω := EF.ω
  basis := EF.hbasis

private theorem periodMatNF_mulVec_eq {L : IntermediateField ℚ ℂ} [NumberField L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) (a₀ a₁ a₂ a₃ : ℂ) :
    D.periodMat *ᵥ ![a₀, a₁, a₂, a₃] =
      ![a₀ * regularWord D.γ₁ [ellFormInvNF L A B D.x_S] +
          a₁ * regularWord D.γ₂ [ellFormInvNF L A B D.x_S] +
          a₃ * regularWord D.p_S [ellFormInvNF L A B D.x_S],
        a₀ * regularWord D.γ₁ [ellFormXNF L A B D.x_S] +
          a₁ * regularWord D.γ₂ [ellFormXNF L A B D.x_S] +
          a₃ * regularWord D.p_S [ellFormXNF L A B D.x_S],
        -2 * (regularWord D.p_S [ellFormXNF L A B D.x_S] + algebraMap L ℂ D.lam_S) *
            (a₀ * regularWord D.γ₁ [ellFormInvNF L A B D.x_S] +
              a₁ * regularWord D.γ₂ [ellFormInvNF L A B D.x_S]) +
          2 * regularWord D.p_S [ellFormInvNF L A B D.x_S] *
            (a₀ * regularWord D.γ₁ [ellFormXNF L A B D.x_S] +
              a₁ * regularWord D.γ₂ [ellFormXNF L A B D.x_S]) +
          a₂ * (2 * Real.pi * I) +
          a₃ * regularWord D.p_S [ellFormThirdNF L A B D.x_S D.y_S],
        a₃] := by
  ext r
  fin_cases r <;>
    (simp [AnalyticPointDataNF.periodMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)

set_option maxHeartbeats 1600000 in
/-- Construct `EllipticPeriodFrameNF D` for any `D : AnalyticPointDataNF`. -/
theorem AnalyticPointDataNF.exists_periodFrame {L : IntermediateField ℚ ℂ} [NumberField L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) :
    Nonempty (EllipticPeriodFrameNF D) := by
  let ι₀ := algebraMap L ℂ
  let A_S := puncturedEllipticCoverNF L A B D.x_S
  let pt2c : Sol ι₀ A_S := D.pt2.extend ι₀
  let pt3c : Sol ι₀ A_S := D.pt3.extend ι₀
  have : PathConnectedSpace (EllUniformDomain ω₁ τ D.z_S) :=
    pathConnectedSpace_ellUniformDomain hω₁ τ D.z_S
  have hQ_cov := isAddQuotientCoveringMap_ellCoverMapNF (k := L) ι₀ hω₁ τ hA_τ hB_τ
    D.hz_S D.hx_S
  have : ConnectedSpace (A_S.Pt ι₀) := by
    rw [connectedSpace_iff_univ, ← Set.image_univ_of_surjective hQ_cov.toIsQuotientMap.surjective]
    exact isConnected_univ.image _
      (continuous_ellCoverMapNF ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S).continuousOn
  obtain ⟨α, hfin_α, ⟨b₀⟩, _, _⟩ := FreeCover.basis_card A_S ι₀
  let instDecα : DecidableEq α := Classical.decEq α
  let _ : Finite α := hfin_α
  let _ : DecidableEq α := instDecα
  obtain ⟨b_S, _, hb_ref⟩ := b₀.exists_adjusted D.pt2_extend_ne_pt3_extend D.p_S
  have : Nonempty (Sol ι₀ A_S) := ⟨pt2c⟩
  obtain ⟨ω_S, hω_S⟩ := b_S.exists_isFormBasis
  have hx_rng : ∀ a : A_S, pt2c a ∈ Set.range ι₀ := fun a ↦ ⟨D.pt2 a, rfl⟩
  have hy_rng : ∀ a : A_S, pt3c a ∈ Set.range ι₀ := fun a ↦ ⟨D.pt3 a, rfl⟩
  obtain ⟨c₀, hc₀⟩ := iteratedIntegral_reduction hx_rng hy_rng hω_S.span 1
    [ellFormInvNF L A B D.x_S] le_rfl
  obtain ⟨c₁, hc₁⟩ := iteratedIntegral_reduction hx_rng hy_rng hω_S.span 1
    [ellFormXNF L A B D.x_S] le_rfl
  obtain ⟨c₂, hc₂⟩ := iteratedIntegral_reduction hx_rng hy_rng hω_S.span 1
    [ellFormThirdNF L A B D.x_S D.y_S] le_rfl
  let c₃ : Word α 1 → L := word1Elim 1 (fun _ ↦ 0)
  obtain ⟨R_mat, hR_mat⟩ : ∃ M : Matrix (Fin 4) (Word α 1) L,
      M = Matrix.of ![c₀, c₁, c₂, c₃] := ⟨_, rfl⟩
  have hRP_betti : ∀ γ : πpath pt2c pt3c,
      ((R_mat.map ι₀) * (b_S.compGL ω_S 1 pt2c pt3c).val) *ᵥ (b_S.betti ℂ 1 γ).coeff =
        ![regularWord γ [ellFormInvNF L A B D.x_S],
          regularWord γ [ellFormXNF L A B D.x_S],
          regularWord γ [ellFormThirdNF L A B D.x_S D.y_S],
          1] := by
    intro γ
    rw [← Matrix.mulVec_mulVec, b_S.compGL_betti hω_S 1 γ, hR_mat]
    ext r
    fin_cases r
    · change ∑ w : Word α 1, ι₀ (c₀ w) * (regularHolonomy ω_S (.fin 1) γ).coeff w =
        regularWord γ [ellFormInvNF L A B D.x_S]
      dsimp [regularWord, regularHolonomy]
      simp only [Series.coeff_eq]
      exact (hc₀ γ).symm
    · change ∑ w : Word α 1, ι₀ (c₁ w) * (regularHolonomy ω_S (.fin 1) γ).coeff w =
        regularWord γ [ellFormXNF L A B D.x_S]
      dsimp [regularWord, regularHolonomy]
      simp only [Series.coeff_eq]
      exact (hc₁ γ).symm
    · change ∑ w : Word α 1, ι₀ (c₂ w) * (regularHolonomy ω_S (.fin 1) γ).coeff w =
        regularWord γ [ellFormThirdNF L A B D.x_S D.y_S]
      dsimp [regularWord, regularHolonomy]
      simp only [Series.coeff_eq]
      exact (hc₂ γ).symm
    · change ∑ w : Word α 1, ι₀ (c₃ w) * (regularHolonomy ω_S (.fin 1) γ).coeff w = 1
      rw [Finset.sum_eq_single (wordEmpty α)]
      · simp [c₃, word1Elim, wordEmpty, Series.coeff_eq]
      · intro w _ hw_ne
        rcases word1_cases w with rfl | ⟨i, rfl⟩
        · exact (hw_ne rfl).elim
        · simp [c₃]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  choose mFn wFn hmFn using fun i : α ↦ D.hloops (b_S.gen pt2c i)
  obtain ⟨Z_mat, hZ_mat⟩ : ∃ M : Matrix (Fin 4) (Word α 1) ℤ,
      M = Matrix.of fun r w ↦
        ![word1Elim 0 (fun i ↦ (mFn i).1) w,
          word1Elim 0 (fun i ↦ (mFn i).2) w,
          word1Elim 0 (fun i ↦ wFn i) w,
          word1Elim 1 (fun _ ↦ 0) w] r := ⟨_, rfl⟩
  have hbetti_p_single : ∀ (R₀ : Type) [CommRing R₀],
      (b_S.betti R₀ 1 D.p_S).coeff = Pi.single (wordEmpty α) 1 := by
    intro R₀ _
    rw [← hb_ref, b_S.betti_refPath]
    ext w
    rcases word1_cases w with rfl | ⟨i, rfl⟩
    · simp [wordEmpty, Series.coeff_eq]
    · have hne : wordSingle i ≠ wordEmpty α := fun h ↦ by cases congrArg BWord.val h
      rw [Pi.single_eq_of_ne hne]
      simp [wordSingle, Series.coeff_eq]
  have hbetti_gen_diff : ∀ (R₀ : Type) [CommRing R₀] (i : α),
      (b_S.betti R₀ 1 ((b_S.gen pt2c i).trans D.p_S)).coeff - (b_S.betti R₀ 1 D.p_S).coeff =
        Pi.single (wordSingle i) 1 := by
    intro R₀ _ i
    conv_lhs => rw [← hb_ref]
    rw [b_S.betti_trans, b_S.betti_refPath, one_mul, b_S.betti_gen]
    ext w
    rw [Pi.sub_apply, Series.coeff_eq, Series.coeff_eq, Series.add_apply, add_sub_cancel_left]
    rcases word1_cases w with rfl | ⟨j, rfl⟩
    · have hne : wordEmpty α ≠ wordSingle i := fun h ↦ by cases congrArg BWord.val h
      rw [Pi.single_eq_of_ne hne]
      simp [wordEmpty]
    · by_cases hij : j = i
      · subst hij; simp [wordSingle]
      · have hne : wordSingle j ≠ wordSingle i :=
          fun h ↦ hij (by simpa [wordSingle] using congrArg BWord.val h)
        have hlist : ([i] : List α) ≠ [j] := fun h ↦ hij (List.singleton_inj.mp h).symm
        rw [Pi.single_eq_of_ne hne]
        simp [wordSingle, hlist]
  have hvec4_sub : ∀ (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℂ),
      (![x₀, x₁, x₂, x₃] : Fin 4 → ℂ) - ![y₀, y₁, y₂, y₃] =
        ![x₀ - y₀, x₁ - y₁, x₂ - y₂, x₃ - y₃] := by
    intros; ext r; fin_cases r <;> rfl
  have hRP : (R_mat.map ι₀) * (b_S.compGL ω_S 1 pt2c pt3c).val =
      D.periodMat * (Z_mat.map (Int.cast : ℤ → ℂ)) := by
    refine Matrix.ext_of_mulVec_single fun w ↦ ?_
    rcases word1_cases w with rfl | ⟨i, rfl⟩
    · rw [← hbetti_p_single ℂ, hRP_betti D.p_S, hbetti_p_single ℂ,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      have hz_col : (Z_mat.map (Int.cast : ℤ → ℂ)).col (wordEmpty α) = ![0, 0, 0, 1] := by
        ext r; fin_cases r <;> simp [hZ_mat, Matrix.col]
      rw [hz_col]
      ext r; fin_cases r <;> simp [AnalyticPointDataNF.periodMat]
    · rw [← hbetti_gen_diff ℂ i, Matrix.mulVec_sub,
        hRP_betti ((b_S.gen pt2c i).trans D.p_S), hRP_betti D.p_S,
        hbetti_gen_diff ℂ i, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      have hz_col : (Z_mat.map (Int.cast : ℤ → ℂ)).col (wordSingle i) =
          ![((mFn i).1 : ℂ), ((mFn i).2 : ℂ), (wFn i : ℂ), 0] := by
        ext r; fin_cases r <;> simp [hZ_mat, Matrix.col]
      rw [hz_col, periodMatNF_mulVec_eq, hvec4_sub]
      obtain ⟨_, h0, h1, h2⟩ := hmFn i
      have htr : ∀ η : KaehlerDifferential L A_S,
          regularWord ((b_S.gen pt2c i).trans D.p_S) [η] - regularWord D.p_S [η] =
            regularWord (b_S.gen pt2c i) [η] := fun η ↦ by
        dsimp [regularWord, pt2c, pt3c, ι₀]
        rw [List.map_singleton, Curves.single_trans, add_sub_cancel_right]
      refine congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons ?_
        (congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons (sub_self 1) rfl)))
      · rw [htr, h0]; ring
      · rw [htr, h1]; ring
      · rw [htr, h2, h0, h1]; ring
  have hZ_loop_betti : ∀ (γ : πpath pt2c pt2c) (a₀ a₁ a₂ : ℤ),
      regularWord γ [ellFormInvNF L A B D.x_S] =
        (a₀ : ℂ) * regularWord D.γ₁ [ellFormInvNF L A B D.x_S] +
          (a₁ : ℂ) * regularWord D.γ₂ [ellFormInvNF L A B D.x_S] →
      regularWord γ [ellFormXNF L A B D.x_S] =
        (a₀ : ℂ) * regularWord D.γ₁ [ellFormXNF L A B D.x_S] +
          (a₁ : ℂ) * regularWord D.γ₂ [ellFormXNF L A B D.x_S] →
      regularWord γ [ellFormThirdNF L A B D.x_S D.y_S] =
        -2 * (regularWord D.p_S [ellFormXNF L A B D.x_S] + algebraMap L ℂ D.lam_S) *
          regularWord γ [ellFormInvNF L A B D.x_S] +
          2 * regularWord D.p_S [ellFormInvNF L A B D.x_S] *
            regularWord γ [ellFormXNF L A B D.x_S] +
          (a₂ : ℂ) * (2 * Real.pi * I) →
      Z_mat *ᵥ (b_S.betti ℤ 1 (γ.trans D.p_S)).coeff = ![a₀, a₁, a₂, 1] := by
    intro γ a₀ a₁ a₂ h0 h1 h2
    have hcast_eq : (Int.castRingHom ℂ) ∘ (Z_mat *ᵥ (b_S.betti ℤ 1 (γ.trans D.p_S)).coeff) =
        ![(a₀ : ℂ), (a₁ : ℂ), (a₂ : ℂ), 1] := by
      have hmap_v : (Int.castRingHom ℂ) ∘ (Z_mat *ᵥ (b_S.betti ℤ 1 (γ.trans D.p_S)).coeff) =
          (Z_mat.map (Int.cast : ℤ → ℂ)) *ᵥ (b_S.betti ℂ 1 (γ.trans D.p_S)).coeff := by
        have he : (b_S.betti ℂ 1 (γ.trans D.p_S)).coeff =
            (Int.castRingHom ℂ) ∘ (b_S.betti ℤ 1 (γ.trans D.p_S)).coeff := by
          ext w
          rw [Series.coeff_eq, Function.comp_apply, Series.coeff_eq,
            ← b_S.map_betti (Int.castRingHom ℂ) (γ.trans D.p_S), Series.map_apply]
        rw [he]
        ext r
        simp [Matrix.mulVec, dotProduct]
      rw [hmap_v]
      suffices hmul : D.periodMat *ᵥ ((Z_mat.map (Int.cast : ℤ → ℂ)) *ᵥ
          (b_S.betti ℂ 1 (γ.trans D.p_S)).coeff) =
          D.periodMat *ᵥ ![(a₀ : ℂ), (a₁ : ℂ), (a₂ : ℂ), 1] by
        have hinv := congrArg (fun v ↦ D.periodGL⁻¹.val *ᵥ v) hmul
        simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Units.val_mul,
          ← AnalyticPointDataNF.periodGL_val, inv_mul_cancel, Units.val_one,
          Matrix.one_mul, Matrix.one_mulVec] using hinv
      rw [Matrix.mulVec_mulVec, ← hRP, hRP_betti (γ.trans D.p_S), periodMatNF_mulVec_eq]
      have htr : ∀ η : KaehlerDifferential L A_S,
          regularWord (γ.trans D.p_S) [η] = regularWord γ [η] + regularWord D.p_S [η] :=
        fun η ↦ by dsimp [regularWord, pt2c, pt3c, ι₀]; rw [List.map_singleton, Curves.single_trans]
      refine congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons ?_
        (congrArg₂ Matrix.vecCons ?_ rfl))
      · rw [htr, h0]; ring
      · rw [htr, h1]; ring
      · rw [htr, h2, h0, h1]; ring
    ext r
    exact Int.cast_injective (α := ℂ) (by
      have hr := congrFun hcast_eq r
      fin_cases r <;> simpa using hr)
  have hZ_p : Z_mat *ᵥ (b_S.betti ℤ 1 D.p_S).coeff = ![0, 0, 0, 1] := by
    rw [hbetti_p_single ℤ, Matrix.mulVec_single_one]
    ext r; fin_cases r <;> simp [hZ_mat]
  obtain ⟨γ_res, hres0, hres1, hres2⟩ := D.exists_residue_one_loop
  have hZ_res : Z_mat *ᵥ (b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff = ![0, 0, 1, 1] :=
    hZ_loop_betti γ_res 0 0 1 (by simp [hres0]) (by simp [hres1])
      (by simp [hres0, hres1, hres2])
  obtain ⟨m_γ₁, w₁, _, hγ₁_0, hγ₁_1, hγ₁_2⟩ := D.hloops D.γ₁
  have hm_γ₁ : m_γ₁ = (1, 0) := by
    have heq : (m_γ₁.1 : ℂ) * (ω₁ : ℂ) + (m_γ₁.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
        ((1 : ℤ) : ℂ) * (ω₁ : ℂ) + ((0 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
      have h := hγ₁_0
      rw [D.hγ₁_inv, D.hγ₂_inv] at h
      simpa using h.symm
    obtain ⟨h1, h2⟩ := period_coords_unique hω₁ τ heq
    exact Prod.ext h1 h2
  rw [hm_γ₁] at hγ₁_0 hγ₁_1
  have hZ_γ₁ : Z_mat *ᵥ (b_S.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff = ![1, 0, w₁, 1] :=
    hZ_loop_betti D.γ₁ 1 0 w₁ hγ₁_0 hγ₁_1 hγ₁_2
  obtain ⟨m_γ₂, w₂, _, hγ₂_0, hγ₂_1, hγ₂_2⟩ := D.hloops D.γ₂
  have hm_γ₂ : m_γ₂ = (0, 1) := by
    have heq : (m_γ₂.1 : ℂ) * (ω₁ : ℂ) + (m_γ₂.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
        ((0 : ℤ) : ℂ) * (ω₁ : ℂ) + ((1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
      have h := hγ₂_0
      rw [D.hγ₁_inv, D.hγ₂_inv] at h
      simpa using h.symm
    obtain ⟨h1, h2⟩ := period_coords_unique hω₁ τ heq
    exact Prod.ext h1 h2
  rw [hm_γ₂] at hγ₂_0 hγ₂_1
  have hZ_γ₂ : Z_mat *ᵥ (b_S.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff = ![0, 1, w₂, 1] :=
    hZ_loop_betti D.γ₂ 0 1 w₂ hγ₂_0 hγ₂_1 hγ₂_2
  let v₂ : Word α 1 → ℤ :=
    (b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff - (b_S.betti ℤ 1 D.p_S).coeff
  let v₀ : Word α 1 → ℤ :=
    ((b_S.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff - (b_S.betti ℤ 1 D.p_S).coeff) - w₁ • v₂
  let v₁ : Word α 1 → ℤ :=
    ((b_S.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff - (b_S.betti ℤ 1 D.p_S).coeff) - w₂ • v₂
  let v₃ : Word α 1 → ℤ := (b_S.betti ℤ 1 D.p_S).coeff
  obtain ⟨W_mat, hW_mat⟩ : ∃ M : Matrix (Word α 1) (Fin 4) ℤ,
      M = Matrix.of fun w j ↦ ![v₀ w, v₁ w, v₂ w, v₃ w] j := ⟨_, rfl⟩
  have hZv₂ : Z_mat *ᵥ v₂ = ![0, 0, 1, 0] := by
    dsimp [v₂]
    rw [Matrix.mulVec_sub, hZ_res, hZ_p]
    ext r; fin_cases r <;> simp
  have hZv₀ : Z_mat *ᵥ v₀ = ![1, 0, 0, 0] := by
    dsimp [v₀]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, hZ_γ₁, hZ_p, hZv₂]
    ext r; fin_cases r <;> simp
  have hZv₁ : Z_mat *ᵥ v₁ = ![0, 1, 0, 0] := by
    dsimp [v₁]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, hZ_γ₂, hZ_p, hZv₂]
    ext r; fin_cases r <;> simp
  have hZW : Z_mat * W_mat = 1 := by
    have hW0 : (fun w ↦ W_mat w 0) = v₀ := by ext w; simp [hW_mat]
    have hW1 : (fun w ↦ W_mat w 1) = v₁ := by ext w; simp [hW_mat]
    have hW2 : (fun w ↦ W_mat w 2) = v₂ := by ext w; simp [hW_mat]
    have hW3 : (fun w ↦ W_mat w 3) = v₃ := by ext w; simp [hW_mat]
    ext r j
    have hcol : (Z_mat * W_mat) r j = (Z_mat *ᵥ (fun w ↦ W_mat w j)) r := rfl
    rw [hcol]
    fin_cases j
    · dsimp; rw [hW0, hZv₀]; fin_cases r <;> simp
    · dsimp; rw [hW1, hZv₁]; fin_cases r <;> simp
    · dsimp; rw [hW2, hZv₂]; fin_cases r <;> simp
    · dsimp; rw [hW3, hZ_p]; fin_cases r <;> simp
  have hZ_row3 : ∀ w : Word α 1, Z_mat 3 w = word1Elim 1 (fun _ ↦ 0) w :=
    fun w ↦ by simp [hZ_mat]
  have hW_col0 : ∀ w : Word α 1,
      W_mat w 0 =
        ((b_S.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w) -
          w₁ * ((b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w) :=
    fun w ↦ by simp [hW_mat, v₀, v₂]
  have hW_col1 : ∀ w : Word α 1,
      W_mat w 1 =
        ((b_S.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w) -
          w₂ * ((b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w) :=
    fun w ↦ by simp [hW_mat, v₁, v₂]
  have hW_col2 : ∀ w : Word α 1,
      W_mat w 2 = (b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w :=
    fun w ↦ by simp [hW_mat, v₂]
  have hW_col3 : ∀ w : Word α 1, W_mat w 3 = (b_S.betti ℤ 1 D.p_S).coeff w :=
    fun w ↦ by simp [hW_mat, v₃]
  exact ⟨{
    α := α
    instFin := hfin_α
    instDec := instDecα
    b := b_S
    ω := ω_S
    hbasis := hω_S
    hb_ref := hb_ref
    γ_res := γ_res
    w₁ := w₁
    w₂ := w₂
    R_mat := R_mat
    Z_mat := Z_mat
    W_mat := W_mat
    hZW := hZW
    hZ_row3 := hZ_row3
    hRP := hRP
    hW_col0 := hW_col0
    hW_col1 := hW_col1
    hW_col2 := hW_col2
    hW_col3 := hW_col3
    hZ_betti_p := hZ_p
    hZ_betti_γ₁ := hZ_γ₁
    hZ_betti_γ₂ := hZ_γ₂
    hZ_betti_res := hZ_res
    hZ_betti_any := hZ_loop_betti }⟩

namespace EllipticPeriodFrameNF

variable {L : IntermediateField ℚ ℂ} [NumberField L]
  {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
  {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
  {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
  {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
  {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
  {D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S}

theorem ready_qual (EF : EllipticPeriodFrameNF D) (hI_L : I ∈ L) :
    (EF.frame.vertex 1).Ready False :=
  CoverReady.ready (dense_of_I_mem hI_L) (puncturedEllipticCoverNF L A B D.x_S) EF.frame 1

theorem continuous_gal (EF : EllipticPeriodFrameNF D) : Continuous (EF.frame.vertex 1).gal :=
  EF.b.continuous_gal 1 D.pt2 D.pt3

/-- `[M]`-division fiber point over `D.pt2.extend (algebraMap L ℂ)` parameterized by
`v : Fin 2 → ZMod M`. -/
def fiberPt2 (_EF : EllipticPeriodFrameNF D) (M : ℕ) [NeZero M] (v : Fin 2 → ZMod M) :
    (ellDivFinEtNF L D.x_S hω₁ τ hA_τ hB_τ
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))).Fiber (D.pt2.extend (algebraMap L ℂ)) :=
  (ellDivFiberPtNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) D.u₂
    (D.param2_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))).ofEq (congrArg Sol.toRingHom D.hφ_2)

/-- `[M]`-division fiber point over `D.pt3.extend (algebraMap L ℂ)` parameterized by
`v : Fin 2 → ZMod M`. -/
def fiberPt3 (_EF : EllipticPeriodFrameNF D) (M : ℕ) [NeZero M] (v : Fin 2 → ZMod M) :
    (ellDivFinEtNF L D.x_S hω₁ τ hA_τ hB_τ
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))).Fiber (D.pt3.extend (algebraMap L ℂ)) :=
  (ellDivFiberPtNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) D.u₃
    (D.param3_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))).ofEq (congrArg Sol.toRingHom D.hφ_3)

theorem fiberPt3_injective (EF : EllipticPeriodFrameNF D) (M : ℕ) [NeZero M] :
    Function.Injective (EF.fiberPt3 M) := by
  let _ := shortComplex_isElliptic A B
  intro v w hvw
  let hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hroot := congrArg (fun u ↦ u (AdjoinRoot.root (ellDivPolyNF L A B D.x_S M))) hvw
  have hyalg := congrArg (fun u ↦ u (ellDivYAlgNF L D.x_S hω₁ τ hA_τ hB_τ hm)) hvw
  dsimp [fiberPt3] at hroot hyalg
  rw [ellDivFiberPtNF_root, ellDivFiberPtNF_root] at hroot
  rw [ellDivFiberPtNF_yAlg, ellDivFiberPtNF_yAlg] at hyalg
  have hz_v := (ellDivNF_coords_mem_qbar L hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
    (D.param3_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))).1
  have hz_w := (ellDivNF_coords_mem_qbar L hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
    (D.param3_mem_sub M ((w 0).val : ℤ) ((w 1).val : ℤ))).1
  obtain ⟨hns_v, hpt_v⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz_v
  obtain ⟨hns_w, hpt_w⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz_w
  have hparam_eq :
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((3 * D.z_S + (((v 0).val : ℤ) : ℂ) * (ω₁ : ℂ) +
          (((v 1).val : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (M : ℂ)) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((3 * D.z_S + (((w 0).val : ℤ) : ℂ) * (ω₁ : ℂ) +
          (((w 1).val : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (M : ℂ)) := by
    rw [hpt_v, hpt_w, Point.some.injEq]
    exact ⟨hroot, hyalg⟩
  have hdiv3_eq : D.divPt3 M ((v 0).val : ℤ) ((v 1).val : ℤ) =
      D.divPt3 M ((w 0).val : ℤ) ((w 1).val : ℤ) := by
    apply qbarToComplexPoint_injective A B
    rw [D.qbarToComplexPoint_divPt3, D.qbarToComplexPoint_divPt3]
    exact hparam_eq
  rw [D.divPt3_eq_add_torsionHom M ((v 0).val : ℤ) ((v 1).val : ℤ),
    D.divPt3_eq_add_torsionHom M ((w 0).val : ℤ) ((w 1).val : ℤ)] at hdiv3_eq
  have htors_eq : D.torsionHom M ![(((v 0).val : ℤ) : ZMod M), (((v 1).val : ℤ) : ZMod M)] =
      D.torsionHom M ![(((w 0).val : ℤ) : ZMod M), (((w 1).val : ℤ) : ZMod M)] :=
    Subtype.ext (add_left_cancel hdiv3_eq)
  have hvec := D.torsionHom_injective M htors_eq
  ext j
  fin_cases j
  · change v 0 = w 0
    have h0 := congrFun hvec 0
    simpa only [Matrix.cons_val_zero, Int.cast_natCast, ZMod.natCast_zmod_val] using h0
  · change v 1 = w 1
    have h1 := congrFun hvec 1
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast,
      ZMod.natCast_zmod_val] using h1

/-- First two mod-`M` Betti-period coordinates `(c₀(p'), c₁(p')) ∈ Fin 2 → ZMod M`. -/
def cVec (EF : EllipticPeriodFrameNF D) (M : ℕ) [NeZero M]
    (p' : ProPath (D.pt2.extend (algebraMap L ℂ))
      (D.pt3.extend (algebraMap L ℂ))) :
    Fin 2 → ZMod M :=
  fun b ↦
    ((EF.Z_mat.map (Int.cast : ℤ → ZMod M)) *ᵥ (EF.b.proBetti (ZMod M) 1 p').coeff)
      ⟨b.1, by omega⟩

theorem proPath_tr_fiberPt2 (EF : EllipticPeriodFrameNF D) (M : ℕ) [NeZero M]
    (p' : ProPath (D.pt2.extend (algebraMap L ℂ))
      (D.pt3.extend (algebraMap L ℂ)))
    (v : Fin 2 → ZMod M) :
    (ellDivFinEtNF L D.x_S hω₁ τ hA_τ hB_τ
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))).tr p' (EF.fiberPt2 M v) =
      EF.fiberPt3 M (v + EF.cVec M p') := by
  let ι₀ := algebraMap L ℂ
  let hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  let B_M := ellDivFinEtNF L D.x_S hω₁ τ hA_τ hB_τ hm
  let φ := ellCoverContMapNF (k := L) ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  induction p' using ProPath.induction with
  | closed =>
    have hc_tr : Continuous
        (fun p'' : ProPath (D.pt2.extend ι₀) (D.pt3.extend ι₀) ↦
          B_M.tr p'' (EF.fiberPt2 M v)) :=
      (B_M.lc (D.pt2.extend ι₀) (D.pt3.extend ι₀) (EF.fiberPt2 M v)).continuous
    have hc_vec : Continuous (EF.cVec M) := by
      refine continuous_pi fun b ↦ ?_
      dsimp [cVec, Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun w _ ↦ continuous_const.mul ?_
      exact (_root_.continuous_apply w).comp
        (Series.continuous_coeff.comp EF.b.continuous_proBetti)
    have hc_rhs : Continuous
        (fun p'' : ProPath (D.pt2.extend ι₀) (D.pt3.extend ι₀) ↦
          EF.fiberPt3 M (v + EF.cVec M p'')) :=
      (continuous_of_discreteTopology (f := fun u : Fin 2 → ZMod M ↦ EF.fiberPt3 M (v + u))).comp
        hc_vec
    exact isClosed_eq hc_tr hc_rhs
  | of q' =>
    let γ : πpath (D.pt2.extend ι₀) (D.pt2.extend ι₀) := q'.trans D.p_S.symm
    have hq'_eq : q' = γ.trans D.p_S := by
      dsimp [γ]; rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    obtain ⟨m, w_S, ⟨δ_γ, hδ_γ⟩, h0, h1, h2⟩ := D.hloops γ
    obtain ⟨δ_p, hδ_p⟩ := D.hp_S_lift
    have hZ_q' : EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q').coeff = ![m.1, m.2, w_S, 1] := by
      rw [hq'_eq]
      exact EF.hZ_betti_any γ m.1 m.2 w_S h0 h1 h2
    have hcVec_q' : EF.cVec M (.of q') = ![(m.1 : ZMod M), (m.2 : ZMod M)] := by
      ext b
      dsimp [cVec]
      rw [EF.b.proBetti_of]
      have hmap : (EF.Z_mat.map (Int.cast : ℤ → ZMod M)) *ᵥ
          (EF.b.betti (ZMod M) 1 q').coeff =
          (Int.castRingHom (ZMod M)) ∘ (EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q').coeff) := by
        ext r
        have he : (EF.b.betti (ZMod M) 1 q').coeff =
            (Int.castRingHom (ZMod M)) ∘ (EF.b.betti ℤ 1 q').coeff := by
          ext w
          rw [Series.coeff_eq, Function.comp_apply, Series.coeff_eq,
            ← EF.b.map_betti (Int.castRingHom (ZMod M)) q', Series.map_apply]
        rw [he]
        exact (RingHom.map_mulVec (Int.castRingHom (ZMod M)) EF.Z_mat
          (EF.b.betti ℤ 1 q').coeff r).symm
      rw [hmap, Function.comp_apply, hZ_q']
      fin_cases b <;> simp
    rw [hcVec_q', hq'_eq, ProPath.of_trans, B_M.tr_trans]
    have hφ_m : φ (m +ᵥ D.u₂) = D.pt2.extend ι₀ :=
      ((isAddQuotientCoveringMap_ellCoverMapNF ι₀ hω₁ τ hA_τ hB_τ D.hz_S
        D.hx_S).apply_eq_iff_mem_orbit.mpr ⟨m, rfl⟩).trans D.hφ_2
    have htr_γ : B_M.tr (.of γ) (EF.fiberPt2 M v) =
        EF.fiberPt2 M (v + ![(m.1 : ZMod M), (m.2 : ZMod M)]) := by
      set v' := v + ![(m.1 : ZMod M), (m.2 : ZMod M)]
      rw [← hδ_γ, ProPath.of_cast]
      dsimp [fiberPt2]
      rw [finEt_tr_cast_ofEq B_M (.of (δ_γ.map φ)) D.hφ_2.symm hφ_m.symm]
      have hmon := ellDivFinEtNF_tr_of_map ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S hm δ_γ
        (D.param2_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))
      change B_M.tr (.of (δ_γ.map φ))
          (ellDivFiberPtNF ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S hm D.u₂
            (D.param2_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))) = _ at hmon
      rw [hmon]
      refine ellDivFiberNF_ext ?_
      dsimp [fiberPt2]
      rw [ellDivFiberPtNF_root, ellDivFiberPtNF_root]
      let z_lhs := (2 * D.z_S + (((v 0).val : ℤ) : ℂ) * (ω₁ : ℂ) +
        (((v 1).val : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (M : ℂ) +
        (D.u₂.1 + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) - D.u₂.1) / (M : ℂ)
      let z_rhs := (2 * D.z_S + (((v' 0).val : ℤ) : ℂ) * (ω₁ : ℂ) +
        (((v' 1).val : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (M : ℂ)
      have hdiff_lat : z_lhs - z_rhs ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
        obtain ⟨q₀, hq₀⟩ : (M : ℤ) ∣ (((v 0).val : ℤ) + m.1) - ((v' 0).val : ℤ) := by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp ?_
          dsimp [v']; push_cast; simp
        obtain ⟨q₁, hq₁⟩ : (M : ℤ) ∣ (((v 1).val : ℤ) + m.2) - ((v' 1).val : ℤ) := by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp ?_
          dsimp [v']; push_cast; simp
        refine ⟨q₀, q₁, ?_⟩
        have hq₀C : (((v 0).val : ℤ) : ℂ) + (m.1 : ℂ) - (((v' 0).val : ℤ) : ℂ) =
            (M : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
        have hq₁C : (((v 1).val : ℤ) : ℂ) + (m.2 : ℂ) - (((v' 1).val : ℤ) : ℂ) =
            (M : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
        dsimp [z_lhs, z_rhs]
        field_simp [hM_ne]
        linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C
      have heq_z : z_lhs = z_rhs + (z_lhs - z_rhs) := by ring
      change XE ω₁ q z_lhs = XE ω₁ q z_rhs
      rw [heq_z, XE_add_period hω₁ τ z_rhs hdiff_lat]
    rw [htr_γ]
    set v' := v + ![(m.1 : ZMod M), (m.2 : ZMod M)]
    rw [← hδ_p, ProPath.of_cast]
    dsimp [fiberPt2, fiberPt3]
    rw [finEt_tr_cast_ofEq B_M (.of (δ_p.map φ)) D.hφ_2.symm D.hφ_3.symm]
    have hmon_p := ellDivFinEtNF_tr_of_map ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S hm δ_p
      (D.param2_mem_sub M ((v' 0).val : ℤ) ((v' 1).val : ℤ))
    change B_M.tr (.of (δ_p.map φ))
        (ellDivFiberPtNF ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S hm D.u₂
          (D.param2_mem_sub M ((v' 0).val : ℤ) ((v' 1).val : ℤ))) = _ at hmon_p
    rw [hmon_p]
    refine ellDivFiberNF_ext ?_
    dsimp [fiberPt3]
    rw [ellDivFiberPtNF_root, ellDivFiberPtNF_root, D.hu₂, D.hu₃]
    congr 1
    field_simp [hM_ne]; ring

/-- **General `GL₂(ZMod M)` + Kummer Affine Monodromy Formula Under Arbitrary `σ : GK L`**:
For *any* `σ : GK L` (without assuming `σ` fixes torsion), transporting `cVec M (.of q_path)` under
`ProPath.galK D.pt2 D.pt3 σ` transforms `cVec` affinely by `(galoisTorsionRep Ψ_M (σ : GQ)).val`
plus the `[M]`-Kummer vector `u_kum`. -/
theorem cVec_galK_general (EF : EllipticPeriodFrameNF D) (M : ℕ) [NeZero M]
    (Ψ_M : (Fin 2 → ZMod M) ≃+
      torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) M)
    (hΨ_hom : Ψ_M.toAddMonoidHom = D.torsionHom M)
    (σ : GK L)
    (u_kum : Fin 2 → ZMod M)
    (hdiv_shift : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.divPt M) = D.divPt M + (D.torsionHom M u_kum).1)
    (q_path : πpath (D.pt2.extend (algebraMap L ℂ))
      (D.pt3.extend (algebraMap L ℂ))) :
    EF.cVec M (ProPath.galK D.pt2 D.pt3 σ (.of q_path)) =
      (galoisTorsionRep Ψ_M (σ : GQ)).val.mulVec (EF.cVec M (.of q_path)) + u_kum := by
  let hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  let B_M := ellDivFinEtNF L D.x_S hω₁ τ hA_τ hB_τ hm
  let hrel := ProPath.galK_rel D.pt2 D.pt3 σ (.of q_path) (galRes_liftGQ (σ : GQ))
  let R_M := (galoisTorsionRep Ψ_M (σ : GQ)).val
  have hΨ_eq : ∀ v : Fin 2 → ZMod M, Ψ_M v = D.torsionHom M v :=
    fun v ↦ DFunLike.congr_fun hΨ_hom v
  have htors_act : ∀ v : Fin 2 → ZMod M,
      Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.torsionHom M v).1 = (D.torsionHom M (R_M.mulVec v)).1 := by
    intro v
    have hm_iff := (galoisTorsionRep_mulVec_iff Ψ_M (σ : GQ) v (R_M.mulVec v)).mp rfl
    rwa [hΨ_eq v, hΨ_eq (R_M.mulVec v)] at hm_iff
  have hconj2 : Sol.conj (liftGQ (σ : GQ)) hrel.source (EF.fiberPt2 M 0) =
      EF.fiberPt2 M ((2 : ZMod M) • u_kum) := by
    refine ellDivFiberNF_ext ?_
    change liftGQ (σ : GQ) (EF.fiberPt2 M 0 _) = _
    dsimp [fiberPt2]
    rw [ellDivFiberPtNF_root, ellDivFiberPtNF_root]
    have hq_0 := ellDivNF_coords_mem_qbar L hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt2 D.u₂ D.hφ_2 hm
      (D.param2_mem_sub M ((0 : ZMod M).val : ℤ) ((0 : ZMod M).val : ℤ))
    have hq_2 := ellDivNF_coords_mem_qbar L hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt2 D.u₂ D.hφ_2 hm
      (D.param2_mem_sub M ((((2 : ZMod M) • u_kum) 0).val : ℤ)
        ((((2 : ZMod M) • u_kum) 1).val : ℤ))
    have hpt_map : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.divPt2 M 0 0) =
        D.divPt2 M ((((2 : ZMod M) • u_kum) 0).val : ℤ)
          ((((2 : ZMod M) • u_kum) 1).val : ℤ) := by
      rw [D.divPt2_eq_add_torsionHom M ((((2 : ZMod M) • u_kum) 0).val : ℤ)
          ((((2 : ZMod M) • u_kum) 1).val : ℤ),
        D.divPt2_zero_eq_two_nsmul M, map_nsmul, hdiv_shift, nsmul_add]
      congr 1
      have h2t : (2 : ℕ) • (D.torsionHom M u_kum).1 =
          (D.torsionHom M ((2 : ℕ) • u_kum)).1 := by
        rw [map_nsmul, AddSubgroup.coe_nsmul]
      rw [h2t]
      refine congrArg Subtype.val (congrArg (D.torsionHom M) ?_)
      ext b; fin_cases b <;> simp [two_smul] <;> ring
    have h0_zero : ((0 : ZMod M).val : ℤ) = 0 := by simp
    have hpt_iff := (point_map_liftAnalyticQbarPoint_eq_iff hω₁ τ hA_τ hB_τ (σ : GQ)
      hq_0.1 hq_0.2.1 hq_0.2.2 hq_2.1 hq_2.2.1 hq_2.2.2).mp (by
        simpa only [AnalyticPointDataNF.divPt2, h0_zero] using hpt_map)
    rw [← liftGQ_apply (σ : GQ) ⟨_, hq_0.2.1⟩] at hpt_iff
    exact hpt_iff.1
  have hconj3 : ∀ w : Fin 2 → ZMod M,
      Sol.conj (liftGQ (σ : GQ)) hrel.target (EF.fiberPt3 M w) =
        EF.fiberPt3 M ((3 : ZMod M) • u_kum + R_M.mulVec w) := by
    intro w
    refine ellDivFiberNF_ext ?_
    change liftGQ (σ : GQ) (EF.fiberPt3 M w _) = _
    dsimp [fiberPt3]
    rw [ellDivFiberPtNF_root, ellDivFiberPtNF_root]
    have hq_w := ellDivNF_coords_mem_qbar L hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
      (D.param3_mem_sub M ((w 0).val : ℤ) ((w 1).val : ℤ))
    let w' := (3 : ZMod M) • u_kum + R_M.mulVec w
    have hq_w' := ellDivNF_coords_mem_qbar L hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
      (D.param3_mem_sub M ((w' 0).val : ℤ) ((w' 1).val : ℤ))
    have hw_vec : (![(((w 0).val : ℤ) : ZMod M), (((w 1).val : ℤ) : ZMod M)] : Fin 2 → ZMod M) = w := by
      ext b; fin_cases b <;> simp
    have hw'_vec : (![(((w' 0).val : ℤ) : ZMod M), (((w' 1).val : ℤ) : ZMod M)] : Fin 2 → ZMod M) = w' := by
      ext b; fin_cases b <;> simp
    have hpt_map : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.divPt3 M ((w 0).val : ℤ) ((w 1).val : ℤ)) =
        D.divPt3 M ((w' 0).val : ℤ) ((w' 1).val : ℤ) := by
      rw [D.divPt3_eq_add_torsionHom M ((w 0).val : ℤ) ((w 1).val : ℤ),
        D.divPt3_eq_add_torsionHom M ((w' 0).val : ℤ) ((w' 1).val : ℤ),
        hw_vec, hw'_vec, D.divPt3_zero_eq_three_nsmul M, map_add, map_nsmul,
        hdiv_shift, htors_act w, nsmul_add, add_assoc]
      congr 1
      have h3t : (3 : ℕ) • (D.torsionHom M u_kum).1 + (D.torsionHom M (R_M.mulVec w)).1 =
          (D.torsionHom M ((3 : ℕ) • u_kum + R_M.mulVec w)).1 := by
        rw [map_add, map_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_nsmul]
      rw [h3t]
      refine congrArg Subtype.val (congrArg (D.torsionHom M) ?_)
      ext b; fin_cases b <;> dsimp [w'] <;> simp [nsmul_eq_mul]
    have hpt_iff := (point_map_liftAnalyticQbarPoint_eq_iff hω₁ τ hA_τ hB_τ (σ : GQ)
      hq_w.1 hq_w.2.1 hq_w.2.2 hq_w'.1 hq_w'.2.1 hq_w'.2.2).mp (by
        simpa only [AnalyticPointDataNF.divPt3] using hpt_map)
    rw [← liftGQ_apply (σ : GQ) ⟨_, hq_w.2.1⟩] at hpt_iff
    exact hpt_iff.1
  have htr_eq := hrel.tr_conj B_M (EF.fiberPt2 M 0)
  rw [hconj2, EF.proPath_tr_fiberPt2 M (.of q_path) 0, zero_add,
    EF.proPath_tr_fiberPt2 M (ProPath.galK D.pt2 D.pt3 σ (.of q_path)) ((2 : ZMod M) • u_kum),
    hconj3 (EF.cVec M (.of q_path))] at htr_eq
  have hinj := EF.fiberPt3_injective M htr_eq
  ext b
  have hb := congrFun hinj b
  dsimp [R_M] at hb ⊢
  linear_combination hb

/-- `ℓ`-adic Galois matrix `N_S(σ) ∈ Matrix (Word α 1) (Word α 1) ℤ_[ℓ]` on `GK L`. -/
def galPadic (EF : EllipticPeriodFrameNF D) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (σ : GK L) :
    Matrix (Word EF.α 1) (Word EF.α 1) ℤ_[ℓ] :=
  (GeneralLinearGroup.map (ZHat.proj ⟨ℓ, hℓ.out⟩) ((EF.frame.vertex 1).gal σ)).val

/-- Projected `4 × 4` `ℓ`-adic Galois matrix `G_S(σ) = Z_S * N_S(σ) * W_S` on `GK L`. -/
def GMat (EF : EllipticPeriodFrameNF D) (ℓ : ℕ) [Fact ℓ.Prime] (σ : GK L) :
    Matrix (Fin 4) (Fin 4) ℤ_[ℓ] :=
  (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ *
    (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ]))

theorem Z_mul_galPadic (EF : EllipticPeriodFrameNF D) (hI_L : I ∈ L) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (σ : GK L) :
    (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ =
      EF.GMat ℓ σ * (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) := by
  let ι₀ := algebraMap L ℂ
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
  let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
  let E_proj : Matrix (Word EF.α 1) (Word EF.α 1) ℤ := 1 - EF.W_mat * EF.Z_mat
  have hZE : EF.Z_mat * E_proj = 0 := by
    dsimp [E_proj]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, EF.hZW, Matrix.one_mul, sub_self]
  have hRPE_zero :
      (EF.R_mat.map ι₀) * (EF.frame.vertex 1).P.val * (E_proj.map (Int.cast : ℤ → ℂ)) = 0 := by
    have hRP' : (EF.R_mat.map ι₀) * (EF.frame.vertex 1).P.val =
        D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ)) := EF.hRP
    rw [hRP', Matrix.mul_assoc, matrix_map_intCast_mul, hZE]
    ext a w; simp
  have hgal_zero :
      (EF.R_mat.map ι₀) * ((EF.frame.vertex 1).P.val * (EF.galPadic ℓ σ).map e_ℓ) *
        (E_proj.map (Int.cast : ℤ → ℂ)) = 0 := by
    ext a w
    let f_aw : MvPolynomial (Word EF.α 1 × Word EF.α 1) L :=
      ∑ u : Word EF.α 1, ∑ v : Word EF.α 1,
        MvPolynomial.C (EF.R_mat a u * (E_proj v w : L)) * MvPolynomial.X (u, v)
    have heval : ∀ M : Matrix (Word EF.α 1) (Word EF.α 1) ℂ,
        MvPolynomial.aeval (fun ij : Word EF.α 1 × Word EF.α 1 ↦ M ij.1 ij.2) f_aw =
          ((EF.R_mat.map ι₀) * M * (E_proj.map (Int.cast : ℤ → ℂ))) a w := by
      intro M
      dsimp [f_aw]
      simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.mul_apply, Matrix.map_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_intCast]; ring
    have hf0 : MvPolynomial.aeval (fun ij ↦ (EF.frame.vertex 1).P.val ij.1 ij.2) f_aw = 0 := by
      rw [heval, hRPE_zero]; rfl
    have hD := TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
      (EF.frame.vertex 1) (EF.ready_qual hI_L) EF.continuous_gal f_aw hf0 p_ℓ e_ℓ σ
    have hmat_eq :
        ((EF.frame.vertex 1).P *
          GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ)) ((EF.frame.vertex 1).gal σ)).val =
        (EF.frame.vertex 1).P.val * (EF.galPadic ℓ σ).map e_ℓ := by
      ext u v; dsimp [galPadic, p_ℓ, Matrix.mul_apply]; simp
    rw [hmat_eq, heval] at hD
    exact hD
  have hPi_cancel :
      (EF.Z_mat.map (Int.cast : ℤ → ℂ)) * ((EF.galPadic ℓ σ).map e_ℓ) *
        (E_proj.map (Int.cast : ℤ → ℂ)) = 0 := by
    have hRP' : (EF.R_mat.map ι₀) * (EF.frame.vertex 1).P.val =
        D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ)) := EF.hRP
    have h1 : D.periodMat *
        ((EF.Z_mat.map (Int.cast : ℤ → ℂ)) * ((EF.galPadic ℓ σ).map e_ℓ) *
          (E_proj.map (Int.cast : ℤ → ℂ))) = 0 := by
      calc D.periodMat *
            ((EF.Z_mat.map (Int.cast : ℤ → ℂ)) * ((EF.galPadic ℓ σ).map e_ℓ) *
              (E_proj.map (Int.cast : ℤ → ℂ)))
          = (D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ))) * ((EF.galPadic ℓ σ).map e_ℓ) *
              (E_proj.map (Int.cast : ℤ → ℂ)) := by simp only [Matrix.mul_assoc]
        _ = (EF.R_mat.map ι₀) * ((EF.frame.vertex 1).P.val * (EF.galPadic ℓ σ).map e_ℓ) *
              (E_proj.map (Int.cast : ℤ → ℂ)) := by
              rw [← hRP']; simp only [Matrix.mul_assoc]
        _ = 0 := hgal_zero
    have h2 := congrArg (fun M ↦ D.periodGL⁻¹.val * M) h1
    simpa only [← Matrix.mul_assoc, ← AnalyticPointDataNF.periodGL_val, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_zero] using h2
  have hpadic_zero :
      (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ *
        (E_proj.map (Int.cast : ℤ → ℤ_[ℓ])) = 0 := by
    have hint_map : ∀ {m₁ m₂ : Type} (M : Matrix m₁ m₂ ℤ),
        (M.map (Int.cast : ℤ → ℤ_[ℓ])).map e_ℓ = M.map (Int.cast : ℤ → ℂ) := by
      intro _ _ M; ext i j; simp
    have hm : (((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ *
        (E_proj.map (Int.cast : ℤ → ℤ_[ℓ]))).map e_ℓ) = 0 := by
      rw [Matrix.map_mul, Matrix.map_mul, hint_map EF.Z_mat, hint_map E_proj]
      exact hPi_cancel
    refine Matrix.ext fun a w ↦ ?_
    apply TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ
    simpa using congrFun (congrFun hm a) w
  have hsub :
      (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ -
        EF.GMat ℓ σ * (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) = 0 := by
    have hE_cast : E_proj.map (Int.cast : ℤ → ℤ_[ℓ]) =
        1 - (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) := by
      ext u v
      simp [E_proj, Matrix.one_apply, Matrix.mul_apply, apply_ite (Int.cast : ℤ → ℤ_[ℓ])]
    rw [hE_cast, Matrix.mul_sub, Matrix.mul_one] at hpadic_zero
    simpa only [GMat, Matrix.mul_assoc] using hpadic_zero
  exact sub_eq_zero.mp hsub

/-- `G_S` as a multiplicative monoid homomorphism `GK L →* Matrix (Fin 4) (Fin 4) ℤ_[ℓ]`. -/
def GHom (EF : EllipticPeriodFrameNF D) (hI_L : I ∈ L) (ℓ : ℕ) [Fact ℓ.Prime] :
    GK L →* Matrix (Fin 4) (Fin 4) ℤ_[ℓ] where
  toFun := EF.GMat ℓ
  map_one' := by
    dsimp [GMat, galPadic]
    rw [map_one, map_one, Units.val_one, Matrix.mul_one, matrix_map_intCast_mul, EF.hZW]
    refine Matrix.ext fun a b ↦ ?_
    simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℤ_[ℓ])]
  map_mul' σ₁ σ₂ := by
    have hgal_mul : EF.galPadic ℓ (σ₁ * σ₂) = EF.galPadic ℓ σ₁ * EF.galPadic ℓ σ₂ := by
      dsimp [galPadic]; rw [map_mul, map_mul, Units.val_mul]
    calc EF.GMat ℓ (σ₁ * σ₂)
        = ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ₁) *
            EF.galPadic ℓ σ₂ * (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ])) := by
            dsimp [GMat]; rw [hgal_mul]; simp only [Matrix.mul_assoc]
      _ = EF.GMat ℓ σ₁ * ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ₂ *
            (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ]))) := by
            rw [EF.Z_mul_galPadic hI_L ℓ σ₁]; simp only [Matrix.mul_assoc]
      _ = EF.GMat ℓ σ₁ * EF.GMat ℓ σ₂ := rfl

@[simp] theorem GHom_apply (EF : EllipticPeriodFrameNF D) (hI_L : I ∈ L) (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : GK L) : EF.GHom hI_L ℓ σ = EF.GMat ℓ σ := rfl

/-- Linear `MvPolynomial` entries `Y_{a, b}` over `L` representing `(R_S * P_S * W_S)_{a, b}`. -/
def YPoly (EF : EllipticPeriodFrameNF D) (a b : Fin 4) :
    MvPolynomial (Word EF.α 1 × Word EF.α 1) L :=
  ∑ u : Word EF.α 1, ∑ v : Word EF.α 1,
    MvPolynomial.C (EF.R_mat a u * (EF.W_mat v b : L)) * MvPolynomial.X (u, v)

theorem aeval_YPoly_matrix (EF : EllipticPeriodFrameNF D)
    (M : Matrix (Word EF.α 1) (Word EF.α 1) ℂ) (a b : Fin 4) :
    MvPolynomial.aeval (fun ij : Word EF.α 1 × Word EF.α 1 ↦ M ij.1 ij.2) (EF.YPoly a b) =
      ((EF.R_mat.map (algebraMap L ℂ)) * M * (EF.W_mat.map (Int.cast : ℤ → ℂ))) a b := by
  dsimp [YPoly]
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.mul_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_intCast]; ring

theorem aeval_YPoly_P (EF : EllipticPeriodFrameNF D) (a b : Fin 4) :
    MvPolynomial.aeval (fun ij ↦ (EF.frame.vertex 1).P.val ij.1 ij.2) (EF.YPoly a b) =
      D.periodMat a b := by
  rw [EF.aeval_YPoly_matrix]
  have hRP' : (EF.R_mat.map (algebraMap L ℂ)) * (EF.frame.vertex 1).P.val =
      D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ)) := EF.hRP
  rw [hRP', Matrix.mul_assoc, matrix_map_intCast_mul, EF.hZW]
  have hone : (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℂ)]
  rw [hone, Matrix.mul_one]

theorem aeval_YPoly_gal (EF : EllipticPeriodFrameNF D) (hI_L : I ∈ L)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (σ : GK L) (a b : Fin 4) :
    let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
    let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
    MvPolynomial.aeval (fun ij ↦
      ((EF.frame.vertex 1).P *
        GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
          ((EF.frame.vertex 1).gal σ)).val ij.1 ij.2) (EF.YPoly a b) =
      (D.periodMat * (EF.GHom hI_L ℓ σ).map e_ℓ) a b := by
  intro e_ℓ p_ℓ
  rw [EF.aeval_YPoly_matrix]
  have hmat : ((EF.frame.vertex 1).P *
      GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
        ((EF.frame.vertex 1).gal σ)).val =
      (EF.frame.vertex 1).P.val * (EF.galPadic ℓ σ).map e_ℓ := by
    ext u v; dsimp [galPadic, p_ℓ]; simp [Matrix.mul_apply]
  have hRP' : (EF.R_mat.map (algebraMap L ℂ)) * (EF.frame.vertex 1).P.val =
      D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ)) := EF.hRP
  rw [hmat, ← Matrix.mul_assoc, hRP']
  have hint_Z : EF.Z_mat.map (Int.cast : ℤ → ℂ) =
      (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])).map e_ℓ := by
    ext i j; simp
  have hint_W : EF.W_mat.map (Int.cast : ℤ → ℂ) =
      (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ])).map e_ℓ := by
    ext i j; simp
  rw [hint_Z, hint_W, GHom_apply, GMat, Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 1600000 in
/-- **Universal `GL₂(ℤ_[ℓ])` Upper-Left Block, Row-`3` Augmentation, and Legendre Determinant Law
for Arbitrary `σ : GK L`**:
For *every* `σ : GK L` (without assuming `σ` fixes torsion):
1. At every level `ellLvl ℓ n = ℓ ^ (n + 1)`, the upper-left `2 × 2` block of `EF.GHom hI_L ℓ σ`
   reduces modulo `ellLvl ℓ n` to `(galoisTorsionRep (Ψ_an n) (σ : GQ)).val`, while column `2` of
   rows `{0, 1}` is `0` in `ℤ_[ℓ]` and column `3` reduces modulo `ellLvl ℓ n` to the Kummer shift;
2. Row `3` of `EF.GHom hI_L ℓ σ` is `![0, 0, 0, 1]`;
3. Entry `(2, 2)` satisfies `EF.GHom hI_L ℓ σ 2 2 = G_{0,0} G_{1,1} - G_{0,1} G_{1,0}`. -/
theorem GHom_upperLeft_and_det (EF : EllipticPeriodFrameNF D) (hI_L : I ∈ L)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D.torsionHom (ellLvl ℓ n))
    (σ : GK L) :
    (∀ (n : ℕ) (b c : Fin 2),
      toZModEllLvl ℓ n (EF.GHom hI_L ℓ σ ⟨b.1, by omega⟩ ⟨c.1, by omega⟩) =
        (galoisTorsionRep (Ψ_an n) (σ : GQ)).val b c) ∧
    EF.GHom hI_L ℓ σ 0 2 = 0 ∧
    EF.GHom hI_L ℓ σ 1 2 = 0 ∧
    (∀ j : Fin 4, EF.GHom hI_L ℓ σ 3 j = (![0, 0, 0, 1] : Fin 4 → ℤ_[ℓ]) j) ∧
    EF.GHom hI_L ℓ σ 2 2 =
      EF.GHom hI_L ℓ σ 0 0 * EF.GHom hI_L ℓ σ 1 1 -
        EF.GHom hI_L ℓ σ 0 1 * EF.GHom hI_L ℓ σ 1 0 ∧
    (∀ (n : ℕ) (u_n : Fin 2 → ZMod (ellLvl ℓ n)),
      Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
          (σ : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
        D.divPt (ellLvl ℓ n) + (Ψ_an n u_n).1 →
      toZModEllLvl ℓ n (EF.GHom hI_L ℓ σ 0 3) = u_n 0 ∧
        toZModEllLvl ℓ n (EF.GHom hI_L ℓ σ 1 3) = u_n 1) := by
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
  let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
  have hex_kum : ∀ n : ℕ, ∃ u_n : Fin 2 → ZMod (ellLvl ℓ n),
      Point.map (W' := E.toAffine) (σ : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
        D.divPt (ellLvl ℓ n) + (D.torsionHom (ellLvl ℓ n) u_n).1 := by
    intro n
    let T_n := Point.map (W' := E.toAffine) (σ : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) -
      D.divPt (ellLvl ℓ n)
    have hTn : T_n ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
      change (ellLvl ℓ n) • T_n = 0
      have h1 : (ellLvl ℓ n) • Point.map (W' := E.toAffine) (σ : GQ).toAlgHom
          (D.divPt (ellLvl ℓ n)) = (ellLvl ℓ n) • D.divPt (ellLvl ℓ n) := by
        rw [← map_nsmul, D.nsmul_divPt, point_map_toQbarPointNF L A B σ S]
      have hsplit : Point.map (W' := E.toAffine) (σ : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
          T_n + D.divPt (ellLvl ℓ n) := by dsimp [T_n]; abel
      have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsplit
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    let u_n := (Ψ_an n).symm ⟨T_n, hTn⟩
    refine ⟨u_n, ?_⟩
    have hΨu : (D.torsionHom (ellLvl ℓ n) u_n).1 = T_n := by
      have hc : Ψ_an n u_n = D.torsionHom (ellLvl ℓ n) u_n :=
        DFunLike.congr_fun (hΨ_hom n) u_n
      rw [← hc]
      exact congrArg Subtype.val ((Ψ_an n).apply_symm_apply ⟨T_n, hTn⟩)
    rw [hΨu]; dsimp [T_n]; abel
  have hmod_rows01 : ∀ (n : ℕ) (u_n : Fin 2 → ZMod (ellLvl ℓ n)),
      Point.map (W' := E.toAffine) (σ : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
        D.divPt (ellLvl ℓ n) + (D.torsionHom (ellLvl ℓ n) u_n).1 →
      (∀ b : Fin 2,
        toZModEllLvl ℓ n (EF.GHom hI_L ℓ σ ⟨b.1, by omega⟩ 0) =
          (galoisTorsionRep (Ψ_an n) (σ : GQ)).val b 0 ∧
        toZModEllLvl ℓ n (EF.GHom hI_L ℓ σ ⟨b.1, by omega⟩ 1) =
          (galoisTorsionRep (Ψ_an n) (σ : GQ)).val b 1 ∧
        toZModEllLvl ℓ n (EF.GHom hI_L ℓ σ ⟨b.1, by omega⟩ 2) = 0 ∧
        toZModEllLvl ℓ n (EF.GHom hI_L ℓ σ ⟨b.1, by omega⟩ 3) = u_n b) := by
    intro n u_n hu_n b
    let M := ellLvl ℓ n
    let R_M := (galoisTorsionRep (Ψ_an n) (σ : GQ)).val
    have hmap_G : (EF.GHom hI_L ℓ σ).map (toZModEllLvl ℓ n) =
        (EF.Z_mat.map (Int.cast : ℤ → ZMod M)) *
          (GeneralLinearGroup.map (ZHat.mod M) ((EF.frame.vertex 1).gal σ)).val *
          (EF.W_mat.map (Int.cast : ℤ → ZMod M)) := by
      rw [GHom_apply, GMat, Matrix.map_mul, Matrix.map_mul]
      congr 1
      · congr 1
        · ext r w; simp
        · ext u v
          change toZModEllLvl ℓ n (ZHat.proj p_ℓ (((EF.frame.vertex 1).gal σ).val u v)) =
            ZHat.mod M (((EF.frame.vertex 1).gal σ).val u v)
          exact DFunLike.congr_fun (toZModEllLvl_comp_proj ℓ n) _
      · ext w j; simp
    let N_mod := (GeneralLinearGroup.map (ZHat.mod M) ((EF.frame.vertex 1).gal σ)).val
    let Z_mod := EF.Z_mat.map (Int.cast : ℤ → ZMod M)
    have hpath_row : ∀ (q_path : πpath (D.pt2.extend (algebraMap L ℂ))
          (D.pt3.extend (algebraMap L ℂ))) (a₀ a₁ a₂ : ℤ),
        EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q_path).coeff = ![a₀, a₁, a₂, 1] →
        (Z_mod *ᵥ (N_mod *ᵥ (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff)))
          ⟨b.1, by omega⟩ =
          (R_M.mulVec ![(a₀ : ZMod M), (a₁ : ZMod M)]) b + u_n b := by
      intro q_path a₀ a₁ a₂ hZq
      have hfn_eq : (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff : Word EF.α 1 → ZMod M) =
          (EF.b.proBetti (ZMod M) 1 (.of q_path)).coeff := by
        rw [EF.b.proBetti_of]
        ext w
        rw [Function.comp_apply, Series.coeff_eq, Series.coeff_eq,
          ← EF.b.map_betti (Int.castRingHom (ZMod M)) q_path, Series.map_apply]
        rfl
      have hN_act : N_mod *ᵥ (EF.b.proBetti (ZMod M) 1 (.of q_path)).coeff =
          (EF.b.proBetti (ZMod M) 1 (ProPath.galK D.pt2 D.pt3 σ (.of q_path))).coeff :=
        EF.b.map_gal_proBetti 1 D.pt2 D.pt3 (ZHat.continuous_mod M) σ (.of q_path)
      rw [hfn_eq, hN_act]
      have hc_gal := congrFun (EF.cVec_galK_general M (Ψ_an n) (hΨ_hom n) σ u_n hu_n q_path) b
      dsimp [cVec] at hc_gal
      rw [hc_gal]
      congr 1
      have hc_of : EF.cVec M (.of q_path) = ![(a₀ : ZMod M), (a₁ : ZMod M)] := by
        ext c
        dsimp [cVec]
        rw [← hfn_eq]
        have hmap_Z : (Z_mod *ᵥ (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff)) =
            (Int.castRingHom (ZMod M)) ∘ (EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q_path).coeff) := by
          ext r
          exact (RingHom.map_mulVec (Int.castRingHom (ZMod M)) EF.Z_mat
            (EF.b.betti ℤ 1 q_path).coeff r).symm
        rw [hmap_Z, Function.comp_apply, hZq]
        fin_cases c <;> simp
      rw [hc_of]
    have hp := hpath_row D.p_S 0 0 0 EF.hZ_betti_p
    have hres := hpath_row (EF.γ_res.trans D.p_S) 0 0 1 EF.hZ_betti_res
    have hγ₁ := hpath_row (D.γ₁.trans D.p_S) 1 0 EF.w₁ EF.hZ_betti_γ₁
    have hγ₂ := hpath_row (D.γ₂.trans D.p_S) 0 1 EF.w₂ EF.hZ_betti_γ₂
    have hcol_eval : ∀ j : Fin 4,
        toZModEllLvl ℓ n (EF.GHom hI_L ℓ σ ⟨b.1, by omega⟩ j) =
          (Z_mod *ᵥ (N_mod *ᵥ (fun w ↦ (EF.W_mat w j : ZMod M)))) ⟨b.1, by omega⟩ := by
      intro j
      have h := congrFun (congrFun hmap_G ⟨b.1, by omega⟩) j
      rw [Matrix.map_apply] at h
      rw [h]
      dsimp [Z_mod, N_mod, Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcol_eval 0]
      have hw0 : (fun w ↦ (EF.W_mat w 0 : ZMod M)) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₁ : ZMod M) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col0 w]
      rw [hw0, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      erw [hγ₁, hp, hres]
      fin_cases b <;> simp [R_M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [hcol_eval 1]
      have hw1 : (fun w ↦ (EF.W_mat w 1 : ZMod M)) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₂ : ZMod M) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col1 w]
      rw [hw1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      erw [hγ₂, hp, hres]
      fin_cases b <;> simp [R_M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [hcol_eval 2]
      have hw2 : (fun w ↦ (EF.W_mat w 2 : ZMod M)) =
          (Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col2 w]
      rw [hw2, Matrix.mulVec_sub, Matrix.mulVec_sub]
      simp only [Pi.sub_apply]
      erw [hres, hp]
      fin_cases b <;> simp [R_M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [hcol_eval 3]
      have hw3 : (fun w ↦ (EF.W_mat w 3 : ZMod M)) =
          (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col3 w]
      rw [hw3]
      erw [hp]
      fin_cases b <;> simp [R_M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hG02 : EF.GHom hI_L ℓ σ 0 2 = 0 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      obtain ⟨u_n, hu_n⟩ := hex_kum n
      simpa using (hmod_rows01 n u_n hu_n 0).2.2.1
  have hG12 : EF.GHom hI_L ℓ σ 1 2 = 0 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      obtain ⟨u_n, hu_n⟩ := hex_kum n
      simpa using (hmod_rows01 n u_n hu_n 1).2.2.1
  have hrow3_path : ∀ q_path : πpath (D.pt2.extend (algebraMap L ℂ))
        (D.pt3.extend (algebraMap L ℂ)),
      ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
        (EF.galPadic ℓ σ *ᵥ (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff))) 3 = 1 := by
    intro q_path
    have hfn : (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff : Word EF.α 1 → ℤ_[ℓ]) =
        (EF.b.proBetti ℤ_[ℓ] 1 (.of q_path)).coeff := by
      rw [EF.b.proBetti_of]
      ext w
      rw [Function.comp_apply, Series.coeff_eq, Series.coeff_eq,
        ← EF.b.map_betti (Int.castRingHom ℤ_[ℓ]) q_path, Series.map_apply]
      rfl
    rw [hfn]
    have hact : EF.galPadic ℓ σ *ᵥ (EF.b.proBetti ℤ_[ℓ] 1 (.of q_path)).coeff =
        (EF.b.proBetti ℤ_[ℓ] 1 (ProPath.galK D.pt2 D.pt3 σ (.of q_path))).coeff :=
      EF.b.map_gal_proBetti 1 D.pt2 D.pt3 (ZHat.continuous_proj p_ℓ) σ (.of q_path)
    rw [hact]
    dsimp [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (wordEmpty EF.α)]
    · rw [EF.hZ_row3 (wordEmpty EF.α), word1Elim_empty, Int.cast_one, one_mul,
        Series.coeff_eq]
      exact EF.b.aug_proBetti (R := ℤ_[ℓ]) (n := 1) _
    · intro w _ hw_ne
      rcases word1_cases w with rfl | ⟨i, rfl⟩
      · exact (hw_ne rfl).elim
      · simp [EF.hZ_row3 (wordSingle i)]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hG3 : ∀ j : Fin 4, EF.GHom hI_L ℓ σ 3 j = (![0, 0, 0, 1] : Fin 4 → ℤ_[ℓ]) j := by
    intro j
    have hcol : EF.GHom hI_L ℓ σ 3 j =
        ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w j : ℤ_[ℓ])))) 3 := by
      rw [GHom_apply, GMat]
      dsimp [Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hcol]
    fin_cases j
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w 0 : ℤ_[ℓ])))) 3 = 0
      have hw0 : (fun w ↦ (EF.W_mat w 0 : ℤ_[ℓ])) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₁ : ℤ_[ℓ]) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col0 w]
      rw [hw0, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hrow3_path]
      ring
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w 1 : ℤ_[ℓ])))) 3 = 0
      have hw1 : (fun w ↦ (EF.W_mat w 1 : ℤ_[ℓ])) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₂ : ℤ_[ℓ]) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col1 w]
      rw [hw1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hrow3_path]
      ring
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w 2 : ℤ_[ℓ])))) 3 = 0
      have hw2 : (fun w ↦ (EF.W_mat w 2 : ℤ_[ℓ])) =
          (Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col2 w]
      rw [hw2, Matrix.mulVec_sub, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, hrow3_path, sub_self]
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w 3 : ℤ_[ℓ])))) 3 = 1
      have hw3 : (fun w ↦ (EF.W_mat w 3 : ℤ_[ℓ])) =
          (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col3 w]
      rw [hw3]; exact hrow3_path D.p_S
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let F_leg : MvPolynomial (Word EF.α 1 × Word EF.α 1) L :=
    EF.YPoly 0 0 * EF.YPoly 1 1 - EF.YPoly 0 1 * EF.YPoly 1 0 - EF.YPoly 2 2
  have hF_leg0 : MvPolynomial.aeval (fun ij ↦ (EF.frame.vertex 1).P.val ij.1 ij.2) F_leg = 0 := by
    dsimp [F_leg]
    simp only [map_sub, map_mul, EF.aeval_YPoly_P]
    simp only [AnalyticPointDataNF.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [D.hlegendre, sub_self]
  have hF_leg_gal :
      MvPolynomial.aeval (fun ij ↦
        ((EF.frame.vertex 1).P *
          GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj ⟨ℓ, hℓ.out⟩))
            ((EF.frame.vertex 1).gal σ)).val ij.1 ij.2)
        (EF.YPoly 0 0 * EF.YPoly 1 1 - EF.YPoly 0 1 * EF.YPoly 1 0 - EF.YPoly 2 2) = 0 :=
    TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
      (EF.frame.vertex 1) (EF.ready_qual hI_L) EF.continuous_gal F_leg hF_leg0 ⟨ℓ, hℓ.out⟩ e_ℓ σ
  rw [map_sub, map_sub, map_mul, map_mul,
    EF.aeval_YPoly_gal hI_L ℓ σ 0 0, EF.aeval_YPoly_gal hI_L ℓ σ 1 1,
    EF.aeval_YPoly_gal hI_L ℓ σ 0 1, EF.aeval_YPoly_gal hI_L ℓ σ 1 0,
    EF.aeval_YPoly_gal hI_L ℓ σ 2 2] at hF_leg_gal
  have hG22 : EF.GHom hI_L ℓ σ 2 2 =
      EF.GHom hI_L ℓ σ 0 0 * EF.GHom hI_L ℓ σ 1 1 -
        EF.GHom hI_L ℓ σ 0 1 * EF.GHom hI_L ℓ σ 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
      AnalyticPointDataNF.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hF_leg_gal
    rw [hG02, hG12, hG3 0, hG3 1, hG3 2] at hF_leg_gal
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, mul_zero, zero_mul, add_zero, zero_add] at hF_leg_gal
    have h1 : (2 * Real.pi * I) *
        (e_ℓ (EF.GHom hI_L ℓ σ 0 0 * EF.GHom hI_L ℓ σ 1 1 -
            EF.GHom hI_L ℓ σ 0 1 * EF.GHom hI_L ℓ σ 1 0) -
          e_ℓ (EF.GHom hI_L ℓ σ 2 2)) = 0 := by
      simp only [map_sub, map_mul]
      linear_combination hF_leg_gal -
        (e_ℓ (EF.GHom hI_L ℓ σ 0 0) * e_ℓ (EF.GHom hI_L ℓ σ 1 1) -
          e_ℓ (EF.GHom hI_L ℓ σ 0 1) * e_ℓ (EF.GHom hI_L ℓ σ 1 0)) * D.hlegendre
    have h2 : e_ℓ (EF.GHom hI_L ℓ σ 2 2) =
        e_ℓ (EF.GHom hI_L ℓ σ 0 0 * EF.GHom hI_L ℓ σ 1 1 -
          EF.GHom hI_L ℓ σ 0 1 * EF.GHom hI_L ℓ σ 1 0) :=
      (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2pi_ne)).symm
    exact TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ h2
  refine ⟨fun n b c ↦ ?_, hG02, hG12, hG3, hG22, fun n u_n hu_n ↦ ?_⟩
  · obtain ⟨u_n, hu_n⟩ := hex_kum n
    fin_cases c
    · exact (hmod_rows01 n u_n hu_n b).1
    · exact (hmod_rows01 n u_n hu_n b).2.1
  · have hc : (Ψ_an n u_n).1 = (D.torsionHom (ellLvl ℓ n) u_n).1 :=
      congrArg Subtype.val (DFunLike.congr_fun (hΨ_hom n) u_n)
    rw [hc] at hu_n
    exact ⟨(hmod_rows01 n u_n hu_n 0).2.2.2, (hmod_rows01 n u_n hu_n 1).2.2.2⟩

set_option maxHeartbeats 1600000 in
/-- **Exact `4 × 4` Heisenberg Form of `EF.GHom hI_L ℓ τ_g` for Any `τ_g : GK L` Fixing `E[ℓ^∞]`**:
Deduces full `heisenberg4` unipotent block structure from `GHom_upperLeft_and_det` plus the two
quasi-period loop relations `F_loop 0` and `F_loop 1` over `L`. -/
theorem GHom_eq_heisenberg4_of_fix_torsion (EF : EllipticPeriodFrameNF D) (hI_L : I ∈ L)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D.torsionHom (ellLvl ℓ n))
    (τ_g : GK L)
    (hfix : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) :
    EF.GHom hI_L ℓ τ_g =
      heisenberg4 (EF.GHom hI_L ℓ τ_g 0 3) (EF.GHom hI_L ℓ τ_g 1 3) (EF.GHom hI_L ℓ τ_g 2 3) ∧
    (∀ (n : ℕ) (u_n : Fin 2 → ZMod (ellLvl ℓ n)),
      Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
          (τ_g : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
        D.divPt (ellLvl ℓ n) + (Ψ_an n u_n).1 →
      toZModEllLvl ℓ n (EF.GHom hI_L ℓ τ_g 0 3) = u_n 0 ∧
        toZModEllLvl ℓ n (EF.GHom hI_L ℓ τ_g 1 3) = u_n 1) := by
  let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
  obtain ⟨hUL, hG02, hG12, hG3, hG22_det, hkum_char⟩ :=
    EF.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom τ_g
  have hG00 : EF.GHom hI_L ℓ τ_g 0 0 = 1 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      have h := hUL n 0 0; rw [hfix n] at h; simpa using h
  have hG01 : EF.GHom hI_L ℓ τ_g 0 1 = 0 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      have h := hUL n 0 1; rw [hfix n] at h; simpa using h
  have hG10 : EF.GHom hI_L ℓ τ_g 1 0 = 0 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      have h := hUL n 1 0; rw [hfix n] at h; simpa using h
  have hG11 : EF.GHom hI_L ℓ τ_g 1 1 = 1 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      have h := hUL n 1 1; rw [hfix n] at h; simpa using h
  have hG22 : EF.GHom hI_L ℓ τ_g 2 2 = 1 := by
    rw [hG22_det, hG00, hG11, hG01, hG10]; ring
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  set u_g : ℤ_[ℓ] := EF.GHom hI_L ℓ τ_g 0 3
  set v_g : ℤ_[ℓ] := EF.GHom hI_L ℓ τ_g 1 3
  set r_g : ℤ_[ℓ] := EF.GHom hI_L ℓ τ_g 2 3
  let F_loop (a : Fin 2) : MvPolynomial (Word EF.α 1 × Word EF.α 1) L :=
    EF.YPoly 2 ⟨a.1, by omega⟩ +
      MvPolynomial.C (2 : L) * (EF.YPoly 1 3 + MvPolynomial.C D.lam_S * EF.YPoly 3 3) *
        EF.YPoly 0 ⟨a.1, by omega⟩ -
      MvPolynomial.C (2 : L) * EF.YPoly 0 3 * EF.YPoly 1 ⟨a.1, by omega⟩
  have hF_loop0 : ∀ a : Fin 2,
      MvPolynomial.aeval (fun ij ↦ (EF.frame.vertex 1).P.val ij.1 ij.2) (F_loop a) = 0 := by
    intro a
    fin_cases a <;>
    · dsimp [F_loop]
      simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_C, EF.aeval_YPoly_P, map_ofNat]
      simp only [AnalyticPointDataNF.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
  have hG20 : EF.GHom hI_L ℓ τ_g 2 0 = -2 * v_g := by
    have hD0 :
        MvPolynomial.aeval (fun ij ↦
          ((EF.frame.vertex 1).P *
            GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj ⟨ℓ, hℓ.out⟩))
              ((EF.frame.vertex 1).gal τ_g)).val ij.1 ij.2)
          (EF.YPoly 2 0 +
            MvPolynomial.C (2 : L) * (EF.YPoly 1 3 + MvPolynomial.C D.lam_S * EF.YPoly 3 3) *
              EF.YPoly 0 0 -
            MvPolynomial.C (2 : L) * EF.YPoly 0 3 * EF.YPoly 1 0) = 0 :=
      TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
        (EF.frame.vertex 1) (EF.ready_qual hI_L) EF.continuous_gal (F_loop 0) (hF_loop0 0)
        ⟨ℓ, hℓ.out⟩ e_ℓ τ_g
    rw [map_sub, map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      EF.aeval_YPoly_gal hI_L ℓ τ_g 2 0, EF.aeval_YPoly_gal hI_L ℓ τ_g 1 3,
      EF.aeval_YPoly_gal hI_L ℓ τ_g 3 3, EF.aeval_YPoly_gal hI_L ℓ τ_g 0 0,
      EF.aeval_YPoly_gal hI_L ℓ τ_g 0 3, EF.aeval_YPoly_gal hI_L ℓ τ_g 1 0] at hD0
    simp only [map_ofNat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
      AnalyticPointDataNF.periodMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val] at hD0
    rw [hG00, hG10, hG3 0, hG3 3] at hD0
    simp only [Matrix.cons_val_zero, Matrix.cons_val,
      map_zero, map_one, mul_zero, zero_mul, mul_one, add_zero, zero_add] at hD0
    have h1 : (2 * Real.pi * I) * (e_ℓ (EF.GHom hI_L ℓ τ_g 2 0) + 2 * e_ℓ v_g) = 0 := by
      have hleg := D.hlegendre
      dsimp -zeta only [u_g, v_g, e_ℓ]
      linear_combination hD0 - (2 * e_ℓ v_g) * hleg
    have h2 : e_ℓ (EF.GHom hI_L ℓ τ_g 2 0) = e_ℓ (-2 * v_g) := by
      rw [map_mul, map_neg, map_ofNat]
      have h0 := (mul_eq_zero.mp h1).resolve_left h2pi_ne
      linear_combination h0
    exact TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ h2
  have hG21 : EF.GHom hI_L ℓ τ_g 2 1 = 2 * u_g := by
    have hD1 :
        MvPolynomial.aeval (fun ij ↦
          ((EF.frame.vertex 1).P *
            GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj ⟨ℓ, hℓ.out⟩))
              ((EF.frame.vertex 1).gal τ_g)).val ij.1 ij.2)
          (EF.YPoly 2 1 +
            MvPolynomial.C (2 : L) * (EF.YPoly 1 3 + MvPolynomial.C D.lam_S * EF.YPoly 3 3) *
              EF.YPoly 0 1 -
            MvPolynomial.C (2 : L) * EF.YPoly 0 3 * EF.YPoly 1 1) = 0 :=
      TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
        (EF.frame.vertex 1) (EF.ready_qual hI_L) EF.continuous_gal (F_loop 1) (hF_loop0 1)
        ⟨ℓ, hℓ.out⟩ e_ℓ τ_g
    rw [map_sub, map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      EF.aeval_YPoly_gal hI_L ℓ τ_g 2 1, EF.aeval_YPoly_gal hI_L ℓ τ_g 1 3,
      EF.aeval_YPoly_gal hI_L ℓ τ_g 3 3, EF.aeval_YPoly_gal hI_L ℓ τ_g 0 1,
      EF.aeval_YPoly_gal hI_L ℓ τ_g 0 3, EF.aeval_YPoly_gal hI_L ℓ τ_g 1 1] at hD1
    simp only [map_ofNat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
      AnalyticPointDataNF.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hD1
    rw [hG01, hG11, hG3 1, hG3 3] at hD1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_one, mul_zero, zero_mul, mul_one, add_zero, zero_add] at hD1
    have h1 : (2 * Real.pi * I) * (e_ℓ (EF.GHom hI_L ℓ τ_g 2 1) - 2 * e_ℓ u_g) = 0 := by
      have hleg := D.hlegendre
      dsimp -zeta only [u_g, v_g, e_ℓ]
      linear_combination hD1 + (2 * e_ℓ u_g) * hleg
    have h2 : e_ℓ (EF.GHom hI_L ℓ τ_g 2 1) = e_ℓ (2 * u_g) := by
      rw [map_mul, map_ofNat]
      have h0 := (mul_eq_zero.mp h1).resolve_left h2pi_ne
      linear_combination h0
    exact TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ h2
  refine ⟨?_, hkum_char⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [heisenberg4, u_g, v_g, r_g, hG00, hG01, hG02, hG10, hG11, hG12,
      hG20, hG21, hG22, hG3 0, hG3 1, hG3 2, hG3 3]

/-- **Central Heisenberg Power Action of `γ_heis ^ m` on `GK L`**:
When `τ₁, τ₀ ∈ GK L` both fix `E(qbar)[ellLvl ℓ n]` for all `n : ℕ` and
`γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹`,
`EF.GHom hI_L ℓ (γ_heis ^ m) = heisenberg4 0 0 (4 * (m : ℤ_[ℓ]) * (u₁ * v₀ - v₁ * u₀))`. -/
theorem GHom_heisenberg_pow (EF : EllipticPeriodFrameNF D) (hI_L : I ∈ L)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D.torsionHom (ellLvl ℓ n))
    {τ₁ τ₀ γ_heis : GK L}
    (hγ : γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹)
    (hfix₁ : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ₁ : GQ) = 1)
    (hfix₀ : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ₀ : GQ) = 1)
    (m : ℕ) :
    let u₁ := EF.GHom hI_L ℓ τ₁ 0 3
    let v₁ := EF.GHom hI_L ℓ τ₁ 1 3
    let u₀ := EF.GHom hI_L ℓ τ₀ 0 3
    let v₀ := EF.GHom hI_L ℓ τ₀ 1 3
    EF.GHom hI_L ℓ (γ_heis ^ m) =
      heisenberg4 0 0 (4 * (m : ℤ_[ℓ]) * (u₁ * v₀ - v₁ * u₀)) := by
  intro u₁ v₁ u₀ v₀
  set r₁ := EF.GHom hI_L ℓ τ₁ 2 3
  set r₀ := EF.GHom hI_L ℓ τ₀ 2 3
  have h1 := (EF.GHom_eq_heisenberg4_of_fix_torsion hI_L ℓ Ψ_an hΨ_hom τ₁ hfix₁).1
  have h0 := (EF.GHom_eq_heisenberg4_of_fix_torsion hI_L ℓ Ψ_an hΨ_hom τ₀ hfix₀).1
  change EF.GHom hI_L ℓ τ₁ = heisenberg4 u₁ v₁ r₁ at h1
  change EF.GHom hI_L ℓ τ₀ = heisenberg4 u₀ v₀ r₀ at h0
  have h1_inv : EF.GHom hI_L ℓ τ₁⁻¹ = heisenberg4 (-u₁) (-v₁) (-r₁) := by
    have hmul : EF.GHom hI_L ℓ τ₁ * EF.GHom hI_L ℓ τ₁⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    calc EF.GHom hI_L ℓ τ₁⁻¹
        = (heisenberg4 (-u₁) (-v₁) (-r₁) * EF.GHom hI_L ℓ τ₁) * EF.GHom hI_L ℓ τ₁⁻¹ := by
          rw [h1, heisenberg4_neg_mul, Matrix.one_mul]
      _ = heisenberg4 (-u₁) (-v₁) (-r₁) * (EF.GHom hI_L ℓ τ₁ * EF.GHom hI_L ℓ τ₁⁻¹) :=
          Matrix.mul_assoc _ _ _
      _ = heisenberg4 (-u₁) (-v₁) (-r₁) := by rw [hmul, Matrix.mul_one]
  have h0_inv : EF.GHom hI_L ℓ τ₀⁻¹ = heisenberg4 (-u₀) (-v₀) (-r₀) := by
    have hmul : EF.GHom hI_L ℓ τ₀ * EF.GHom hI_L ℓ τ₀⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    calc EF.GHom hI_L ℓ τ₀⁻¹
        = (heisenberg4 (-u₀) (-v₀) (-r₀) * EF.GHom hI_L ℓ τ₀) * EF.GHom hI_L ℓ τ₀⁻¹ := by
          rw [h0, heisenberg4_neg_mul, Matrix.one_mul]
      _ = heisenberg4 (-u₀) (-v₀) (-r₀) * (EF.GHom hI_L ℓ τ₀ * EF.GHom hI_L ℓ τ₀⁻¹) :=
          Matrix.mul_assoc _ _ _
      _ = heisenberg4 (-u₀) (-v₀) (-r₀) := by rw [hmul, Matrix.mul_one]
  have hcomm : EF.GHom hI_L ℓ γ_heis = heisenberg4 0 0 (4 * (u₁ * v₀ - v₁ * u₀)) := by
    rw [hγ, map_mul, map_mul, map_mul, h1, h0, h1_inv, h0_inv,
      heisenberg4_mul, heisenberg4_mul, heisenberg4_mul]
    congr 1 <;> ring
  rw [map_pow, hcomm, heisenberg4_center_pow]
  congr 1; ring

end EllipticPeriodFrameNF

/-- **Multiplicative-Group `𝔾_m` PathFrame Over `L` With Double-Commutator Triviality**:
For any `L : IntermediateField ℚ ℂ` (`[NumberField L]`, `I ∈ L`) and any `r_val : ℚ` (`0 < r_val`),
constructs a `Drive.Vertex L (Word Unit 1)` which is `Ready False`, has `Continuous gal`, carries
`Real.log r_val` in `(GM.letter, GM.empty)` and `2 * Real.pi * I` in `(GM.letter, GM.letter)`,
scales `(GM.letter, GM.letter)` by `ZHat.mod n (cycHat σ)` at every level `n`, and acts trivially
(`= 1`) on every 2-step commutator power `γ_heis ^ m` in `GK L`. -/
theorem exists_gm_log_vertex_nf (L : IntermediateField ℚ ℂ) [NumberField L] (hI_L : I ∈ L)
    (r_val : ℚ) (hr_pos : 0 < r_val) :
    ∃ V_gm : Drive.Vertex L (Word Unit 1),
      V_gm.Ready False ∧
      Continuous V_gm.gal ∧
      V_gm.P.val GM.letter GM.empty = (Real.log (r_val : ℝ) : ℂ) ∧
      V_gm.P.val GM.letter GM.letter = 2 * Real.pi * I ∧
      (∀ (n : ℕ) [NeZero n] (σ : GK L),
        (GeneralLinearGroup.map (ZHat.mod n) (V_gm.gal σ)).val GM.letter GM.letter =
          (modCyc n (σ : GQ)).val) ∧
      ∀ {g₁ g₀ σ₁ τ₁ τ₀ γ_heis : GK L},
        τ₁ = g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹ →
        τ₀ = g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹ →
        γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹ →
        ∀ m : ℕ, V_gm.gal (γ_heis ^ m) = 1 := by
  have hr_real_pos : (0 : ℝ) < (r_val : ℝ) := Rat.cast_pos.mpr hr_pos
  let L_gm : PadicLogarithms.LogData L Unit :=
    { alpha := fun _ ↦ (r_val : qbar)
      mem := fun _ ↦ by simp
      ell := fun _ ↦ (Real.log (r_val : ℝ) : ℂ)
      exp_ell := fun _ ↦ by
        rw [← Complex.ofReal_exp, Real.exp_log hr_real_pos]
        simp }
  have h1_zero : L_gm.alpha () = 1 → L_gm.ell () = 0 := by
    intro h1
    have hC : (r_val : ℂ) = 1 := by simp [L_gm] at h1; exact_mod_cast h1
    have hR : (r_val : ℝ) = 1 := by exact_mod_cast hC
    dsimp [L_gm]; rw [hR, Real.log_one, Complex.ofReal_zero]
  obtain ⟨F_gm, _, _, _, hP_gm, hgal_gm⟩ := GM.exists_frame L_gm () h1_zero
  let V_gm : Drive.Vertex L (Word Unit 1) := F_gm.vertex 1
  have hReady : V_gm.Ready False :=
    CoverReady.ready (dense_of_I_mem hI_L) (Cover.unit (GM.line L)) F_gm 1
  have hCont : Continuous V_gm.gal :=
    F_gm.b.continuous_gal 1 F_gm.x F_gm.y
  have hP_entry : V_gm.P.val GM.letter GM.empty = (Real.log (r_val : ℝ) : ℂ) := by
    dsimp [V_gm]
    rw [hP_gm, GM.matrix_apply, GM.wordEquiv_symm_letter, GM.wordEquiv_symm_empty]
    rfl
  have hP_pi : V_gm.P.val GM.letter GM.letter = 2 * Real.pi * I := by
    dsimp [V_gm]
    rw [hP_gm, GM.matrix_apply, GM.wordEquiv_symm_letter]
    rfl
  have hgal_cyc : ∀ (n : ℕ) [NeZero n] (σ : GK L),
      (GeneralLinearGroup.map (ZHat.mod n) (V_gm.gal σ)).val GM.letter GM.letter =
        (modCyc n (σ : GQ)).val := by
    intro n _ σ
    have hm := congrFun (congrFun (hgal_gm n σ) GM.letter) GM.letter
    rw [hm]
    simp [Matrix.reindex_apply, GM.wordEquiv_symm_letter]
  have hmod_mat : ∀ (n : ℕ) [NeZero n] (σ : GK L),
      (GeneralLinearGroup.map (ZHat.mod n) (V_gm.gal σ)).val =
        Matrix.reindex GM.wordEquiv GM.wordEquiv !![(modCyc n σ).val, L_gm.kum n σ (); 0, 1] :=
    fun n _ σ ↦ hgal_gm n σ
  refine ⟨V_gm, hReady, hCont, hP_entry, hP_pi, hgal_cyc, ?_⟩
  intro g₁ g₀ σ₁ τ₁ τ₀ γ_heis hτ₁ hτ₀ hγ m
  suffices hγ1 : V_gm.gal γ_heis = 1 by
    rw [map_pow, hγ1, one_pow]
  apply Units.ext
  refine Matrix.ext fun u v ↦ ?_
  refine ZHat.eq_of_mod fun n _ ↦ ?_
  have hcyc_comm : ∀ a b : GK L, modCyc n ((a * b * a⁻¹ * b⁻¹ : GK L) : GQ) = 1 := by
    intro a b
    push_cast
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    have hc : modCyc n (a : GQ) * modCyc n (b : GQ) = modCyc n (b : GQ) * modCyc n (a : GQ) :=
      mul_comm _ _
    rw [hc, mul_assoc (modCyc n (b : GQ)), mul_inv_cancel, mul_one, mul_inv_cancel]
  have hcyc1 : modCyc n (τ₁ : GQ) = 1 := hτ₁ ▸ hcyc_comm g₁ σ₁
  have hcyc0 : modCyc n (τ₀ : GQ) = 1 := hτ₀ ▸ hcyc_comm g₀ σ₁
  have hkum_inv : ∀ τ : GK L, modCyc n (τ : GQ) = 1 →
      L_gm.kum n τ⁻¹ () = -L_gm.kum n τ () := by
    intro τ hcyc
    have h0 : L_gm.kum n (τ * τ⁻¹) () = 0 := by rw [mul_inv_cancel, L_gm.kum_one]; rfl
    have hm := congrFun (L_gm.kum_mul n τ τ⁻¹) ()
    rw [h0, hcyc, Units.val_one] at hm
    simp only [Pi.add_apply, one_smul] at hm
    exact eq_neg_of_add_eq_zero_right hm.symm
  have hkum_γ : L_gm.kum n γ_heis () = 0 := by
    rw [hγ]
    have hm1 := congrFun (L_gm.kum_mul n (τ₁ * τ₀ * τ₁⁻¹) τ₀⁻¹) ()
    have hm2 := congrFun (L_gm.kum_mul n (τ₁ * τ₀) τ₁⁻¹) ()
    have hm3 := congrFun (L_gm.kum_mul n τ₁ τ₀) ()
    have hc_prod1 : modCyc n ((τ₁ * τ₀ : GK L) : GQ) = 1 := by
      push_cast; rw [map_mul, hcyc1, hcyc0, one_mul]
    have hc_prod2 : modCyc n ((τ₁ * τ₀ * τ₁⁻¹ : GK L) : GQ) = 1 := by
      rw [Subgroup.coe_mul, map_mul, hc_prod1, Subgroup.coe_inv, map_inv, hcyc1, inv_one, mul_one]
    simp only [Pi.add_apply, Pi.smul_apply] at hm1 hm2 hm3
    rw [hm1, hm2, hm3, hc_prod2, hc_prod1, hcyc1, Units.val_one,
      hkum_inv τ₁ hcyc1, hkum_inv τ₀ hcyc0]
    simp only [one_smul]
    ring
  have hcyc_γ : modCyc n (γ_heis : GQ) = 1 := hγ ▸ hcyc_comm τ₁ τ₀
  have hentry : ZHat.mod n ((V_gm.gal γ_heis).val u v) =
      (Matrix.reindex GM.wordEquiv GM.wordEquiv
        !![(modCyc n (γ_heis : GQ)).val, L_gm.kum n γ_heis (); 0, 1]) u v :=
    congrFun (congrFun (hmod_mat n γ_heis) u) v
  rw [hcyc_γ, hkum_γ, Units.val_one] at hentry
  have hreindex_one :
      (Matrix.reindex GM.wordEquiv GM.wordEquiv !![(1 : ZMod n), 0; 0, 1]) u v =
        ZHat.mod n ((1 : GL (Word Unit 1) ZHat).val u v) := by
    cases u using GM.casesWord <;> cases v using GM.casesWord <;>
      simp [Matrix.reindex_apply, show GM.empty ≠ GM.letter by decide,
        show GM.letter ≠ GM.empty by decide]
  exact hentry.trans hreindex_one

/-- Map a Galois automorphism `τ_aut : L ≃ₐ[ℚ] L` of `L : IntermediateField ℚ ℂ` to its complex
embedding `(algebraMap L ℂ).comp τ_aut.toRingHom`. -/
def embOfGalAut (L : IntermediateField ℚ ℂ) (τ_aut : L ≃ₐ[ℚ] L) : L →+* ℂ :=
  (algebraMap L ℂ).comp τ_aut.toRingHom

theorem embOfGalAut_bijective (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L] :
    Function.Bijective (embOfGalAut L) := by
  have hinj : Function.Injective (embOfGalAut L) := by
    intro τ₁ τ₂ h
    apply AlgEquiv.ext
    intro x
    exact (algebraMap L ℂ).injective (RingHom.congr_fun h x)
  refine (Fintype.bijective_iff_injective_and_card (embOfGalAut L)).mpr ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L,
    NumberField.Embeddings.card L ℂ]

/-- Canonical equivalence `(L →+* ℂ) ≃ (L ≃ₐ[ℚ] L)` on any Galois number field `L ⊂ ℂ`. -/
def galAutOfEmb (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L] :
    (L →+* ℂ) ≃ (L ≃ₐ[ℚ] L) :=
  (Equiv.ofBijective (embOfGalAut L) (embOfGalAut_bijective L)).symm

@[simp] theorem algebraMap_galAutOfEmb (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (σ : L →+* ℂ) (x : L) :
    algebraMap L ℂ (galAutOfEmb L σ x) = σ x := by
  have h : embOfGalAut L (galAutOfEmb L σ) = σ :=
    (Equiv.ofBijective (embOfGalAut L) (embOfGalAut_bijective L)).apply_symm_apply σ
  exact RingHom.congr_fun h x

theorem ringHom_comp_galAutOfEmb (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (σ : L →+* ℂ) :
    (algebraMap L ℂ).comp (galAutOfEmb L σ).toRingHom = σ :=
  RingHom.ext (algebraMap_galAutOfEmb L σ)

@[simp] theorem galAutOfEmb_algebraMap (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L] :
    galAutOfEmb L (algebraMap L ℂ) = AlgEquiv.refl := by
  apply (embOfGalAut_bijective L).1
  ext x
  exact algebraMap_galAutOfEmb L (algebraMap L ℂ) x

/-- Complex-conjugate embedding `σ ↦ conj ∘ σ` on `L →+* ℂ`. -/
def conjEmb {F : Type*} [CommSemiring F] (σ : F →+* ℂ) : F →+* ℂ :=
  (starRingEnd ℂ).comp σ

@[simp] theorem conjEmb_apply {F : Type*} [CommSemiring F] (σ : F →+* ℂ) (x : F) :
    conjEmb σ x = starRingEnd ℂ (σ x) := rfl

@[simp] theorem conjEmb_conjEmb {F : Type*} [CommSemiring F] (σ : F →+* ℂ) :
    conjEmb (conjEmb σ) = σ :=
  RingHom.ext fun x ↦ Complex.conj_conj (σ x)

/-- Involution equivalence `(F →+* ℂ) ≃ (F →+* ℂ)` given by `conjEmb`. -/
def conjEmbEquiv (F : Type*) [CommSemiring F] : (F →+* ℂ) ≃ (F →+* ℂ) where
  toFun := conjEmb
  invFun := conjEmb
  left_inv := conjEmb_conjEmb
  right_inv := conjEmb_conjEmb

/-- **Existence of Conjugate-Symmetric Multi-Embedding Uniformizers**:
When `I ∈ L` and `cexp (2 π i τ) = q_r ∈ (-1, 1) \ {0}`, every non-zero `S ∈ E(L)` admits a family
of complex uniformizers `z : (L →+* ℂ) → ℂ` satisfying *both* `z (conjEmb σ) = conj (z σ)` and
`ellipticParamPoint hω₁ τ hA_τ hB_τ (z σ) = mapShortPointRingHom A B σ S` across all `σ : L →+* ℂ`. -/
theorem exists_conjugate_symmetric_uniformizers
    (L : IntermediateField ℚ ℂ) [NumberField L] (hI_L : I ∈ L)
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : UpperHalfPlane} {q_r ω₁ : ℝ}
    (hq0 : q_r ≠ 0) (hq1 : |q_r| < 1)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hω₁ : 0 < ω₁)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hS_ne0 : S ≠ 0) :
    ∃ z : (L →+* ℂ) → ℂ,
      (∀ σ : L →+* ℂ, z (conjEmb σ) = starRingEnd ℂ (z σ)) ∧
      (∀ σ : L →+* ℂ,
        ellipticParamPoint hω₁ τ hA_τ hB_τ (z σ) = mapShortPointRingHom A B σ S) := by
  classical
  let _ := shortComplex_isElliptic A B
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hqC1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨b_τ, hb_τ, _⟩ := exists_two_mul_re_eq_int_of_cexp_eq_ofReal hq0 hq_eq
  rcases hS_eq : S with _ | ⟨x_S, y_S, hns_S⟩
  · exact (hS_ne0 hS_eq).elim
  have hex_raw : ∀ σ : L →+* ℂ,
      ∃ w : ℂ, w ∉ Λ ∧
        ellipticParamPoint hω₁ τ hA_τ hB_τ w =
          Point.some (σ x_S) (σ y_S) (shortNonsingular_map σ hns_S) := by
    intro σ
    obtain ⟨w₀, hw₀_Λ, hw₀_X⟩ := exists_XE_eq_of_not_mem hω₁ τ (σ x_S)
    have hcurve : (σ y_S) ^ 2 = (σ x_S) ^ 3 + (A : ℂ) * (σ x_S) + (B : ℂ) := by
      have he := (shortNonsingular_map σ hns_S).1
      rw [WeierstrassCurve.Affine.equation_iff] at he
      dsimp [shortWeierstrassCurve] at he; linear_combination he
    have hY_sq : YE ω₁ q w₀ ^ 2 = (σ y_S) ^ 2 := by
      rw [YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hw₀_Λ, hw₀_X, hcurve]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hY_sq with hY_pos | hY_neg
    · obtain ⟨_, hp⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hw₀_Λ
      refine ⟨w₀, hw₀_Λ, hp.trans ?_⟩
      simp only [Point.some.injEq]; exact ⟨hw₀_X, hY_pos⟩
    · have hnw₀_Λ : -w₀ ∉ Λ := fun hm ↦ hw₀_Λ (by simpa using neg_mem_periodLattice hm)
      obtain ⟨_, hp⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hnw₀_Λ
      refine ⟨-w₀, hnw₀_Λ, hp.trans ?_⟩
      simp only [Point.some.injEq]
      exact ⟨by rw [XE_neg, hw₀_X], by rw [YE_neg ω₁ hqC1, hY_neg, neg_neg]⟩
  choose z_raw hz_raw_Λ hz_raw_pt using hex_raw
  let ι_alg : L := ⟨I, hI_L⟩
  have hι_sq : ι_alg ^ 2 = -1 := by
    apply (algebraMap L ℂ).injective
    rw [map_pow, map_neg, map_one]
    change I ^ 2 = -1
    exact Complex.I_sq
  have hσ_ι_cases : ∀ σ : L →+* ℂ, σ ι_alg = I ∨ σ ι_alg = -I := by
    intro σ
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hι_sq, map_neg, map_one, Complex.I_sq]
  have hI_ne_negI : (I : ℂ) ≠ -I := by
    intro h
    have h2 : (2 : ℂ) * I = 0 := by linear_combination h
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2
  let z (σ : L →+* ℂ) : ℂ :=
    if σ ι_alg = I then z_raw σ else starRingEnd ℂ (z_raw (conjEmb σ))
  refine ⟨z, ?_, ?_⟩
  · intro σ
    change (if conjEmb σ ι_alg = I then z_raw (conjEmb σ)
        else starRingEnd ℂ (z_raw (conjEmb (conjEmb σ)))) =
      starRingEnd ℂ (if σ ι_alg = I then z_raw σ else starRingEnd ℂ (z_raw (conjEmb σ)))
    rcases hσ_ι_cases σ with hpos | hneg
    · have hconj_ne : conjEmb σ ι_alg ≠ I := by
        rw [conjEmb_apply, hpos, Complex.conj_I]
        exact hI_ne_negI.symm
      simp only [hpos, hconj_ne, ↓reduceIte, conjEmb_conjEmb]
    · have hpos_ne : σ ι_alg ≠ I := hneg ▸ hI_ne_negI.symm
      have hconj_eq : conjEmb σ ι_alg = I := by
        rw [conjEmb_apply, hneg, map_neg, Complex.conj_I, neg_neg]
      simp only [hpos_ne, hconj_eq, ↓reduceIte, Complex.conj_conj]
  · intro σ
    rw [mapShortPointRingHom_some]
    change ellipticParamPoint hω₁ τ hA_τ hB_τ
        (if σ ι_alg = I then z_raw σ else starRingEnd ℂ (z_raw (conjEmb σ))) = _
    split_ifs with hpos
    · exact hz_raw_pt σ
    · have hzc_Λ : starRingEnd ℂ (z_raw (conjEmb σ)) ∉ Λ :=
        (conj_mem_periodLattice_iff hb_τ _).not.mpr (hz_raw_Λ (conjEmb σ))
      obtain ⟨_, hp_raw⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ (hz_raw_Λ (conjEmb σ))
      obtain ⟨hX_raw, hY_raw⟩ := Point.some.inj (hp_raw.symm.trans (hz_raw_pt (conjEmb σ)))
      obtain ⟨_, hp_c⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hzc_Λ
      rw [hp_c, Point.some.injEq]
      refine ⟨?_, ?_⟩
      · change XE ω₁ q (starRingEnd ℂ (z_raw (conjEmb σ))) = σ x_S
        dsimp [q] at hX_raw ⊢
        rw [hq_eq] at hX_raw ⊢
        rw [← conj_XE_ofReal_q hq1, hX_raw]
        exact Complex.conj_conj (σ x_S)
      · change YE ω₁ q (starRingEnd ℂ (z_raw (conjEmb σ))) = σ y_S
        dsimp [q] at hY_raw ⊢
        rw [hq_eq] at hY_raw ⊢
        rw [← conj_YE_ofReal_q hq1, hY_raw]
        exact Complex.conj_conj (σ y_S)

set_option maxHeartbeats 1200000 in
/-- **Cleared-Denominator Multi-Embedding Polynomial Height Identity Over Galois Number Fields**:
Expresses `(8 * Ω_im * ω₁) * (numberFieldNeronTateHeight E_L S : ℂ)` (where
`Ω_im = 2 * ω₂ - b_τ * ω₁ = 2 i ω₁ Im(τ) ≠ 0`) as an explicit polynomial with `L`-coefficients in
the entries of `((D σ).periodMat)_{σ : L →+* ℂ}` and `(Real.log (r_S : ℝ) : ℂ)` (`r_S ∈ ℚ_{> 0}`),
with **zero** transcendental constants outside period matrices and `log r_S`. -/
theorem numberField_cleared_period_height_identity
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : UpperHalfPlane} {q_r ω₁ : ℝ} {b_τ : ℤ}
    (hq1 : |q_r| < 1)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hb_τ : 2 * τ.re = (b_τ : ℝ))
    (hω₁ : 0 < ω₁)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hS_inf : ¬ IsOfFinAddOrder S)
    (hbad : ∀ v : FinitePlace L, v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
      S ∈ finitePlaceFormalDiskSubgroup A B v)
    (z : (L →+* ℂ) → ℂ)
    (hz_conj : ∀ σ : L →+* ℂ, z (conjEmb σ) = starRingEnd ℂ (z σ))
    (hz_param : ∀ σ : L →+* ℂ,
      ellipticParamPoint hω₁ τ hA_τ hB_τ (z σ) = mapShortPointRingHom A B σ S)
    (D : ∀ σ : L →+* ℂ,
      AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ
        (mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom S))
    (hD_z : ∀ σ : L →+* ℂ, (D σ).z_S = z σ) :
    let σ₀ : L →+* ℂ := algebraMap L ℂ
    let Ω_im : ℂ := 2 * (D σ₀).periodMat 0 1 - (b_τ : ℂ) * (D σ₀).periodMat 0 0
    Ω_im = 2 * I * (ω₁ : ℂ) * (τ.im : ℂ) ∧
    8 * Ω_im * (D σ₀).periodMat 0 0 ≠ 0 ∧
    ∃ (r_S : ℚ) (k_S : ℤ),
      0 < r_S ∧
      (8 * Ω_im * (D σ₀).periodMat 0 0) *
          (numberFieldNeronTateHeight (shortWeierstrassCurve (A : L) (B : L)) S : ℂ) =
        Ω_im *
          ((∑ σ : L →+* ℂ,
              (2 * (D σ).periodMat 0 0 * (D σ).periodMat 2 3 +
                4 * (D σ).periodMat 0 0 * (D σ).periodMat 1 3 * (D σ).periodMat 0 3 -
                4 * (D σ).periodMat 1 0 * ((D σ).periodMat 0 3) ^ 2 +
                4 * algebraMap L ℂ (D σ).lam_S * (D σ).periodMat 0 0 * (D σ).periodMat 0 3)) -
            (k_S : ℂ) * (D σ₀).periodMat 0 0 * (D σ₀).periodMat 2 2 +
            2 * (D σ₀).periodMat 0 0 * (Real.log (r_S : ℝ) : ℂ)) +
        ∑ σ : L →+* ℂ,
          (-2 : ℂ) * (D σ₀).periodMat 2 2 *
            ((D σ).periodMat 0 3 - (D (conjEmb σ)).periodMat 0 3) ^ 2 := by
  classical
  intro σ₀ Ω_im
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  have hτ_im_ne : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have h00_eq : ∀ σ : L →+* ℂ, (D σ).periodMat 0 0 = (ω₁ : ℂ) := fun σ ↦ (D σ).hγ₁_inv
  have h01_eq : (D σ₀).periodMat 0 1 = (ω₁ : ℂ) * (τ : ℂ) := (D σ₀).hγ₂_inv
  have h22_eq : (D σ₀).periodMat 2 2 = 2 * Real.pi * I := rfl
  have h03_eq : ∀ σ : L →+* ℂ, (D σ).periodMat 0 3 = z σ :=
    fun σ ↦ (D σ).hp_S_inv.trans (hD_z σ)
  have h10_eq : ∀ σ : L →+* ℂ, (D σ).periodMat 1 0 = -ellEtaScale ω₁ q * (ω₁ : ℂ) :=
    fun σ ↦ (D σ).hγ₁_X
  have h13_eq : ∀ σ : L →+* ℂ, (D σ).periodMat 1 3 =
      ZE ω₁ q (z σ) - algebraMap L ℂ (D σ).lam_S - ellEtaScale ω₁ q * (z σ) :=
    fun σ ↦ by
      change regularWord (D σ).p_S [ellFormXNF L A B (D σ).x_S] = _
      rw [(D σ).hp_S_X, hD_z σ]
  have hΩ_im_eq : Ω_im = 2 * I * (ω₁ : ℂ) * (τ.im : ℂ) := by
    change 2 * (D σ₀).periodMat 0 1 - (b_τ : ℂ) * (D σ₀).periodMat 0 0 = _
    rw [h01_eq, h00_eq σ₀]
    exact two_mul_omega2_sub_eq_two_I_im hb_τ
  have hΩ_NF_ne : 8 * Ω_im * (D σ₀).periodMat 0 0 ≠ 0 := by
    rw [hΩ_im_eq, h00_eq σ₀]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hω₁_ne) hτ_im_ne))
      hω₁_ne
  obtain ⟨_, r_S, hr_S_pos, hratio_ne, h4h⟩ :=
    four_mul_numberFieldNeronTateHeight_eq_psiTheta_riemann_and_rat
      hω₁ τ hA_τ hB_τ hS_inf hbad z hz_param
  -- Step 1: Conjugate symmetry of `ratio σ` implies `(∏ σ, ratio σ) ∈ ℝ \ {0}`:
  let ratio (σ : L →+* ℂ) : ℂ := psiTheta ω₁ q (z σ) (3 * z σ) / psiTheta ω₁ q (z σ) (2 * z σ)
  let eFn (σ : L →+* ℂ) : ℂ := (D σ).periodMat 2 3 + 2 * ZE ω₁ q (z σ) * (z σ)
  have hratio_exp : ∀ σ : L →+* ℂ, ratio σ = cexp (eFn σ) := by
    intro σ
    have hr := (D σ).hpsi_ratio
    change psiTheta ω₁ q (D σ).z_S (3 * (D σ).z_S) / psiTheta ω₁ q (D σ).z_S (2 * (D σ).z_S) =
      cexp ((D σ).periodMat 2 3 + 2 * ZE ω₁ q (D σ).z_S * (D σ).z_S) at hr
    simpa only [ratio, eFn, hD_z σ] using hr
  have hratio_conj : ∀ σ : L →+* ℂ, starRingEnd ℂ (ratio σ) = ratio (conjEmb σ) := by
    intro σ
    dsimp [ratio, q]
    rw [hq_eq, map_div₀, conj_psiTheta_ofReal_q hq1, conj_psiTheta_ofReal_q hq1,
      map_mul, map_mul, map_ofNat, map_ofNat, ← hz_conj σ]
  let P_prod : ℂ := ∏ σ : L →+* ℂ, ratio σ
  have hP_ne0 : P_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ ↦ hratio_ne σ
  have hP_conj : starRingEnd ℂ P_prod = P_prod := by
    dsimp [P_prod]
    rw [map_prod]
    simp_rw [hratio_conj]
    exact Equiv.prod_comp (conjEmbEquiv L) ratio
  have hP_im0 : P_prod.im = 0 := Complex.conj_eq_iff_im.mp hP_conj
  have hP_re_eq : P_prod = (P_prod.re : ℂ) := Complex.ext rfl (by simp [hP_im0])
  have hP_re_ne0 : P_prod.re ≠ 0 := fun h0 ↦ hP_ne0 (by rw [hP_re_eq, h0]; simp)
  have hP_norm_log : Real.log ‖P_prod‖ = ∑ σ : L →+* ℂ, Real.log ‖ratio σ‖ := by
    dsimp [P_prod]
    rw [Complex.norm_prod]
    exact Real.log_prod (fun σ _ ↦ norm_ne_zero_iff.mpr (hratio_ne σ))
  have hP_sq_exp : P_prod ^ 2 = cexp (2 * ((∑ σ : L →+* ℂ, Real.log ‖ratio σ‖ : ℝ) : ℂ)) := by
    have hnorm_re : ‖P_prod‖ = |P_prod.re| :=
      (congrArg Norm.norm hP_re_eq).trans (Complex.norm_real P_prod.re)
    have hreal_sq : P_prod.re ^ 2 = Real.exp (2 * Real.log ‖P_prod‖) := by
      rw [show (2 : ℝ) * Real.log ‖P_prod‖ = Real.log ‖P_prod‖ + Real.log ‖P_prod‖ by ring,
        Real.exp_add, hnorm_re, Real.exp_log (abs_pos.mpr hP_re_ne0), ← sq, sq_abs]
    calc P_prod ^ 2 = ((P_prod.re ^ 2 : ℝ) : ℂ) := by rw [hP_re_eq]; push_cast; rfl
      _ = ((Real.exp (2 * Real.log ‖P_prod‖) : ℝ) : ℂ) := by rw [hreal_sq]
      _ = cexp (2 * ((∑ σ : L →+* ℂ, Real.log ‖ratio σ‖ : ℝ) : ℂ)) := by
            rw [hP_norm_log, Complex.ofReal_exp]; push_cast; rfl
  have hP_exp_sum : P_prod = cexp (∑ σ : L →+* ℂ, eFn σ) := by
    dsimp [P_prod]
    simp_rw [hratio_exp]
    rw [← Complex.exp_sum]
  have hexp_one :
      cexp (2 * (∑ σ : L →+* ℂ, eFn σ) -
        2 * ((∑ σ : L →+* ℂ, Real.log ‖ratio σ‖ : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_sub, ← hP_sq_exp, hP_exp_sum, sq, ← Complex.exp_add, two_mul]
    exact div_self (Complex.exp_ne_zero _)
  obtain ⟨k_S, hk_S⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have hterm1 : ∀ σ : L →+* ℂ,
      2 * (D σ).periodMat 0 0 * (D σ).periodMat 2 3 +
        4 * (D σ).periodMat 0 0 * (D σ).periodMat 1 3 * (D σ).periodMat 0 3 -
        4 * (D σ).periodMat 1 0 * ((D σ).periodMat 0 3) ^ 2 +
        4 * algebraMap L ℂ (D σ).lam_S * (D σ).periodMat 0 0 * (D σ).periodMat 0 3 =
      2 * (ω₁ : ℂ) * eFn σ := by
    intro σ
    dsimp only [eFn]
    rw [h00_eq σ, h03_eq σ, h10_eq σ, h13_eq σ]
    ring
  have hsum_term1 :
      (∑ σ : L →+* ℂ,
          (2 * (D σ).periodMat 0 0 * (D σ).periodMat 2 3 +
            4 * (D σ).periodMat 0 0 * (D σ).periodMat 1 3 * (D σ).periodMat 0 3 -
            4 * (D σ).periodMat 1 0 * ((D σ).periodMat 0 3) ^ 2 +
            4 * algebraMap L ℂ (D σ).lam_S * (D σ).periodMat 0 0 * (D σ).periodMat 0 3)) -
        (k_S : ℂ) * (D σ₀).periodMat 0 0 * (D σ₀).periodMat 2 2 =
      2 * (ω₁ : ℂ) * ((∑ σ : L →+* ℂ, Real.log ‖ratio σ‖ : ℝ) : ℂ) := by
    simp_rw [hterm1]
    rw [← Finset.mul_sum, h00_eq σ₀, h22_eq]
    linear_combination (ω₁ : ℂ) * hk_S
  -- Step 2: Cleared-denominator Riemann-form identity at every embedding `σ`:
  have hriemann_σ : ∀ σ : L →+* ℂ,
      (-2 : ℂ) * (D σ₀).periodMat 2 2 *
          ((D σ).periodMat 0 3 - (D (conjEmb σ)).periodMat 0 3) ^ 2 =
        Ω_im * (2 * (ω₁ : ℂ)) *
          ((4 * Real.pi * ((z σ / (ω₁ : ℂ)).im) ^ 2 / τ.im : ℝ) : ℂ) := by
    intro σ
    rw [h22_eq, h03_eq σ, h03_eq (conjEmb σ), hz_conj σ, hΩ_im_eq]
    have hsub_im : z σ - starRingEnd ℂ (z σ) = 2 * I * ((z σ).im : ℂ) := by
      apply Complex.ext
      · simp
      · simp; ring
    have hdiv_im : (z σ / (ω₁ : ℂ)).im = (z σ).im / ω₁ := by
      have h : z σ / (ω₁ : ℂ) = z σ * ((ω₁⁻¹ : ℝ) : ℂ) := by
        rw [div_eq_mul_inv, Complex.ofReal_inv]
      rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        div_eq_mul_inv]
    have hsq_im : (2 * I * ((z σ).im : ℂ)) ^ 2 = -4 * ((z σ).im : ℂ) ^ 2 := by
      calc (2 * I * ((z σ).im : ℂ)) ^ 2 = 4 * I ^ 2 * ((z σ).im : ℂ) ^ 2 := by ring
        _ = -4 * ((z σ).im : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [hsub_im, hsq_im, hdiv_im]
    push_cast
    field_simp [hω₁_ne, hτ_im_ne]
  refine ⟨hΩ_im_eq, hΩ_NF_ne, r_S, k_S, hr_S_pos, ?_⟩
  have h4h_C : 4 * (numberFieldNeronTateHeight (shortWeierstrassCurve (A : L) (B : L)) S : ℂ) =
      ((∑ σ : L →+* ℂ, Real.log ‖ratio σ‖ : ℝ) : ℂ) +
      ((∑ σ : L →+* ℂ, 4 * Real.pi * ((z σ / (ω₁ : ℂ)).im) ^ 2 / τ.im : ℝ) : ℂ) +
      (Real.log (r_S : ℝ) : ℂ) := by
    have hc := congrArg (Complex.ofReal : ℝ → ℂ) h4h
    dsimp only [ratio, q]
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat] using hc
  rw [hsum_term1]
  simp_rw [hriemann_σ]
  rw [← Finset.mul_sum, h00_eq σ₀]
  push_cast at h4h_C ⊢
  linear_combination (2 * Ω_im * (ω₁ : ℂ)) * h4h_C

end NumberFieldPeriodFrameAndHeisenberg

end TruthMines.Results.NumberFieldBsdRegulatorAndPeriods

end
