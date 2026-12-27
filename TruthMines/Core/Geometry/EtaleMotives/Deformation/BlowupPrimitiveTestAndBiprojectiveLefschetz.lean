/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.HomologicalHodgeAndBoundaryLefschetz
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Blowup Chern-Excess Primitive Tests, Biprojective Rank-2 Cohomology Positivity, and Middle-`H⁴` Closure on Genuine Schemes

Formalizes four interconnected geometric reductions on actual smooth proper `Scheme`s
over an arbitrary field `k`:

1. **Intrinsic Codimension-Above-Dimension Vanishing on Genuine `Scheme`s**:
   Proves from `pointTranscendenceDegree` that `(CycleDimensionFunction.ofField s).dim x ≥ 0`
   everywhere on any finite-type `k`-scheme `X`, forcing `ChowGroup (.ofField s) p`,
   `RationalChowGroup (.ofField s) p` (`p < 0`), `RationalCodimGroup s d i`, and
   `NumericalCodimGroup s d i` (`(d : ℤ) < i`) to be genuinely `Subsingleton` (`= 0`).
   Also equips `rationalChowRing s d` with its canonical `Algebra ℚ` structure.
2. **Blowup Chern-Excess Primitive Test Correction & Quadratic Equality**:
   Formalizes the homogeneous Chern-excess recursion
   `y_r = -c / a`, `y_{s - 1} = -(c / a) c_{r + 1 - s}(N) - a⁻¹ l y_s` directly on the
   genuine `dZ`-dimensional smooth center `Scheme` `s_Z : Z ⟶ Spec k` (`r = dZ + 1`),
   proves the Horner telescoping identity `(l + a ξ) S(m + 1) = -c ξ E(m) + l y_m`,
   uses `rationalCodimGroup_eq_zero_of_gt_dim` on `Z` (`dim Z = dZ < dZ + 1`) to prove
   both boundary terms `c_{dZ + 1}(N) = 0` and `l_Z · y_1 = 0` on `Z`,
   derives `L̃`-primitivity `L̃ · (π^* y + j_* corr_E) = 0` on the blowup `Scheme`
   `X̃`, and proves `SatisfiesSemidefiniteHodgeEqualityAt` from primitive nonnegativity
   plus blowup test corrections via rational quadratic polarization.
3. **Rank-2 Degree-2/6 Cohomology Bounds + Semidefinite Equality ⟹ `D¹, D³, I_num^2` & `2 α γ ≤ β²`**:
   On any `4`-dimensional smooth proper biprojective `Scheme` (`D : BiprojectiveFourfoldData s`),
   testing `{h₁, h₂}` against the pure cubic `1`-cycles `{h₁³, h₂³}` yields intersection
   determinant `-α γ < 0` (using only `α > 0, γ > 0`, with no `β² ≥ 2 α γ` hypothesis),
   showing that cohomological rank bounds `finrank_K H^2(X, K) ≤ 2` and
   `finrank_K H^6(X, K) ≤ 2` (`char K = 0`) imply both `D¹(X)` and `D³(X)`, and together
   with `SatisfiesSemidefiniteHodgeEqualityAt` imply `I_num^2(X)` and `2 α γ ≤ β²`.
4. **Rank-2 Middle-`H⁴` Closure (`finrank H⁴ ≤ 2 ⟹ D² & I_hom²`)**:
   Whenever `finrank_K H^4(X, K) ≤ 2`, `{cl(H̃₁²), cl(H̃₁ H̃₂)}` spans `H^4(X, K)`
   (pairing determinant `-α² < 0`), yielding `D²(X)` and (under semidefinite equality)
   `I_hom²(X)`, together with equal-Betti finite-cover Hard Lefschetz transfer. -/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

section CodimensionAboveDimensionAndRationalAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem prop_irrel_two {α : Sort*} {P Q : Prop}
    (F : P → Q → α) (p₁ p₂ : P) (q₁ q₂ : Q) : F p₁ q₁ = F p₂ q₂ := rfl

/-- On any scheme locally of finite type over a field `k`, the intrinsic residue-field
transcendence-degree dimension function `.ofField s` is everywhere nonnegative. -/
theorem ofField_dim_nonneg {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (x : X) :
    0 ≤ (CycleDimensionFunction.ofField s).dim x := by
  change (0 : ℤ) ≤ ((pointTranscendenceDegree s x).toNat : ℤ)
  exact Int.natCast_nonneg _

/-- Every integral Chow group in strictly negative cycle dimension `p < 0` on a
Noetherian finite-type `k`-scheme vanishes. -/
theorem chowGroup_neg_subsingleton {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X]
    {p : ℤ} (hp : p < 0) :
    Subsingleton (ChowGroup (.ofField s) p) := by
  have hs : Subsingleton (degreeCycles (.ofField s) p) :=
    ⟨fun c₁ c₂ ↦ by
      suffices hv : ∀ a : degreeCycles (.ofField s) p, a = 0 by rw [hv c₁, hv c₂]
      intro a
      apply Subtype.ext
      ext x
      by_contra hn
      have hdim : (CycleDimensionFunction.ofField s).dim x = p :=
        (mem_degreeCycles _ _ _).1 a.property x hn
      have hge := ofField_dim_nonneg s x
      omega⟩
  constructor
  intro a b
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  exact congrArg (QuotientAddGroup.mk' _) (hs.elim a b)

/-- Every rational Chow group in strictly negative cycle dimension `p < 0` on a
Noetherian finite-type `k`-scheme vanishes. -/
theorem rationalChowGroup_neg_subsingleton {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X]
    {p : ℤ} (hp : p < 0) :
    Subsingleton (RationalChowGroup (.ofField s) p) := by
  have hsub := chowGroup_neg_subsingleton s hp
  refine ⟨fun x y ↦ ?_⟩
  suffices hz : ∀ u : RationalChowGroup (.ofField s) p, u = 0 by rw [hz x, hz y]
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul q c =>
      rw [@Subsingleton.elim _ hsub c 0, TensorProduct.tmul_zero]
  | add u₁ u₂ hu₁ hu₂ =>
      rw [hu₁, hu₂, add_zero]

/-- On any `d`-dimensional finite-type Noetherian `k`-scheme, every rational Chow
group in codimension `i > d` (such as codimension `dZ + 1` on a `dZ`-dimensional
blowup center `Z`) is `Subsingleton`. -/
theorem rationalCodimGroup_gt_dim_subsingleton {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X]
    (d : ℕ) {i : ℤ} (hi : (d : ℤ) < i) :
    Subsingleton (RationalCodimGroup s d i) :=
  rationalChowGroup_neg_subsingleton s (p := (d : ℤ) - i) (by omega)

theorem rationalCodimGroup_eq_zero_of_gt_dim {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X]
    (d : ℕ) {i : ℤ} (hi : (d : ℤ) < i) (z : RationalCodimGroup s d i) :
    z = 0 :=
  @Subsingleton.elim _ (rationalCodimGroup_gt_dim_subsingleton s d hi) z 0

/-- Numerical Chow groups in codimension `i > d` on a smooth proper `d`-dimensional
`k`-scheme also vanish. -/
theorem numericalCodimGroup_gt_dim_subsingleton {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X] {i : ℤ} (hi : (d : ℤ) < i) :
    Subsingleton (NumericalCodimGroup s d i) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨x₀, rfl⟩ := mkNumericalCodim_surjective s d i x
  obtain ⟨y₀, rfl⟩ := mkNumericalCodim_surjective s d i y
  rw [@Subsingleton.elim _ (rationalCodimGroup_gt_dim_subsingleton s d hi) x₀ y₀]

section SmoothRationalAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
variable [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
variable [AlgebraicGeometry.IsNoetherian X] (d : ℕ) [SmoothOfRelativeDimension d s]

theorem rationalCodimMul_smul_left (i j : ℤ) (c : ℚ)
    (x : RationalCodimGroup s d i) (y : RationalCodimGroup s d j) :
    rationalCodimMul s d i j (i + j) rfl (by omega) (c • x) y =
      c • rationalCodimMul s d i j (i + j) rfl (by omega) x y := by
  change rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j)
      ((d : ℤ) - (i + j)) _ (c • x) y =
    c • rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j)
      ((d : ℤ) - (i + j)) _ x y
  rw [map_smul, LinearMap.smul_apply]

theorem rationalChowRing_smul_mul_assoc (c : ℚ) (x y : rationalChowRing s d) :
    (c • x) * y = c • (x * y) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [smul_zero, zero_mul]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [mul_zero, smul_zero]
    | of j b =>
      rw [← DirectSum.of_smul, DirectSum.of_mul_of, DirectSum.of_mul_of, ← DirectSum.of_smul]
      exact congrArg (DirectSum.of (RationalCodimGroup s d) (i + j))
        (rationalCodimMul_smul_left s d i j c a b)
    | add y₁ y₂ hy₁ hy₂ => rw [mul_add, mul_add, smul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => rw [smul_add, add_mul, add_mul, smul_add, hx₁, hx₂]

theorem rationalChowRing_mul_smul_comm (c : ℚ) (x y : rationalChowRing s d) :
    x * (c • y) = c • (x * y) := by
  rw [mul_comm, rationalChowRing_smul_mul_assoc, mul_comm]

/-- Canonical `ℚ`-algebra structure on the Fulton diagonal `rationalChowRing s d`
of a smooth scheme. -/
instance rationalChowRingAlgebra : Algebra ℚ (rationalChowRing s d) :=
  Algebra.ofModule (rationalChowRing_smul_mul_assoc s d) (rationalChowRing_mul_smul_comm s d)

theorem of_rationalCodimMul_eq (i j l : ℤ) (hl : l = i + j)
    (h : ((d : ℤ) - i) + ((d : ℤ) - j) = ((d : ℤ) - l) + d)
    (x : RationalCodimGroup s d i) (y : RationalCodimGroup s d j) :
    DirectSum.of (RationalCodimGroup s d) i x *
        DirectSum.of (RationalCodimGroup s d) j y =
      DirectSum.of (RationalCodimGroup s d) l (rationalCodimMul s d i j l hl h x y) := by
  rw [DirectSum.of_mul_of]
  change DirectSum.of (RationalCodimGroup s d) (i + j)
      (rationalCodimMul s d i j (i + j) rfl _ x y) = _
  subst hl
  exact prop_irrel_two
    (fun e' h' ↦ DirectSum.of (RationalCodimGroup s d) (i + j)
      (rationalCodimMul s d i j (i + j) e' h' x y))
    rfl rfl _ h

theorem algebraMap_rationalChowRing_eq (c : ℚ) :
    algebraMap ℚ (rationalChowRing s d) c =
      DirectSum.of (RationalCodimGroup s d) 0 (c • rationalCodimOne s d) := by
  rw [Algebra.algebraMap_eq_smul_one]
  change c • DirectSum.of (RationalCodimGroup s d) 0 (rationalCodimOne s d) = _
  rw [← DirectSum.of_smul]

end SmoothRationalAlgebra

end CodimensionAboveDimensionAndRationalAlgebra

section BlowupChernExcessAndQuadraticEquality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Rational quadratic polarization: if `2 t B + t² C ≥ 0` for every `t ∈ ℚ`,
then `B = 0`. Used to extract `<z, y>_num = 0` from primitive nonnegativity on
`π^* z + t ỹ` when `<z, z>_num = 0`. -/
theorem rat_linear_zero_of_quadratic_nonneg {B C : ℚ}
    (h : ∀ t : ℚ, 0 ≤ 2 * t * B + t ^ 2 * C) : B = 0 := by
  by_cases hC : C ≤ 0
  · have hpos := h 1
    have hneg := h (-1)
    linarith
  · have hCpos : 0 < C := lt_of_not_ge hC
    have hCne : C ≠ 0 := ne_of_gt hCpos
    have hmin := h (-(B / C))
    have hcalc : 2 * (-(B / C)) * B + (-(B / C)) ^ 2 * C = -(B ^ 2 / C) := by
      field_simp
      ring
    rw [hcalc] at hmin
    have hB2_le : B ^ 2 ≤ 0 := by
      have hm := mul_nonneg hmin (le_of_lt hCpos)
      have hsimp : -(B ^ 2 / C) * C = -(B ^ 2) := by field_simp
      rw [hsimp] at hm
      linarith
    have hB2_ge : 0 ≤ B ^ 2 := sq_nonneg B
    exact sq_eq_zero_iff.mp (le_antisymm hB2_le hB2_ge)

/-- Algebraic Chern-excess step sequence `y_r, y_{r - 1}, ..., y_1` in any
commutative `ℚ`-algebra `A` (`j = 0` corresponds to `y_r = -c / a`). -/
def chernExcessAlgStep {A : Type*} [CommRing A] [Algebra ℚ A]
    (a c : ℚ) (l : A) (cN : ℕ → A) : ℕ → A
  | 0 => algebraMap ℚ A (-(c / a))
  | j + 1 =>
      algebraMap ℚ A (-(c / a)) * cN (j + 1) -
        algebraMap ℚ A a⁻¹ * (l * chernExcessAlgStep a c l cN j)

theorem chernExcessAlgStep_map {A B : Type*} [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B)
    (a c : ℚ) (l : A) (cN : ℕ → A) :
    ∀ j : ℕ,
      f (chernExcessAlgStep a c l cN j) =
        chernExcessAlgStep a c (f l) (fun m ↦ f (cN m)) j
  | 0 => f.commutes (-(c / a))
  | j + 1 => by
      dsimp only [chernExcessAlgStep]
      rw [map_sub, map_mul, map_mul, map_mul,
          f.commutes (-(c / a)), f.commutes a⁻¹, chernExcessAlgStep_map f a c l cN j]

theorem chernExcessAlgStep_recurrence {A : Type*} [CommRing A] [Algebra ℚ A]
    {a : ℚ} (ha : a ≠ 0) (c : ℚ) (l : A) (cN : ℕ → A) (j : ℕ) :
    l * chernExcessAlgStep a c l cN j +
        algebraMap ℚ A a * chernExcessAlgStep a c l cN (j + 1) =
      -(algebraMap ℚ A c * cN (j + 1)) := by
  dsimp only [chernExcessAlgStep]
  have h1 : algebraMap ℚ A a * algebraMap ℚ A (-(c / a)) = -(algebraMap ℚ A c) := by
    rw [← map_mul, ← map_neg]
    congr 1
    field_simp
  have h2 : algebraMap ℚ A a * algebraMap ℚ A a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc
    l * chernExcessAlgStep a c l cN j +
        algebraMap ℚ A a *
          (algebraMap ℚ A (-(c / a)) * cN (j + 1) -
            algebraMap ℚ A a⁻¹ * (l * chernExcessAlgStep a c l cN j))
      = l * chernExcessAlgStep a c l cN j +
          (algebraMap ℚ A a * algebraMap ℚ A (-(c / a))) * cN (j + 1) -
          (algebraMap ℚ A a * algebraMap ℚ A a⁻¹) * (l * chernExcessAlgStep a c l cN j) := by
        ring
    _ = l * chernExcessAlgStep a c l cN j +
          (-(algebraMap ℚ A c)) * cN (j + 1) -
          1 * (l * chernExcessAlgStep a c l cN j) := by
        rw [h1, h2]
    _ = -(algebraMap ℚ A c * cN (j + 1)) := by ring

/-- Horner partial sum `S(m) = ∑_{s=1}^m ξ^{s - 1} y_{r + 1 - s}` for the
exceptional blowup primitive test correction. -/
def chernExcessPoly {A : Type*} [CommRing A] [Algebra ℚ A]
    (a c : ℚ) (l ξ : A) (cN : ℕ → A) : ℕ → A
  | 0 => 0
  | m + 1 => ξ * chernExcessPoly a c l ξ cN m + chernExcessAlgStep a c l cN m

/-- Horner partial sum `E(m) = ∑_{k=0}^m ξ^{m - k} c_k(N)` for Fulton's excess
intersection formula `π^*[Z] = j_*(E(r))` (`r = dim Z + 1`). -/
def normalExcessPoly {A : Type*} [CommRing A] (ξ : A) (cN : ℕ → A) : ℕ → A
  | 0 => cN 0
  | m + 1 => ξ * normalExcessPoly ξ cN m + cN (m + 1)

/-- **Exact Horner Telescoping Identity for the Blowup Chern-Excess Correction**:
For every `m : ℕ` and `a ≠ 0`, when `cN 0 = 1`,
`(l + a ξ) · S(m + 1) = -c · ξ · E(m) + l · y_step(m)`. -/
theorem chernExcessPoly_telescoping {A : Type*} [CommRing A] [Algebra ℚ A]
    {a : ℚ} (ha : a ≠ 0) (c : ℚ) (l ξ : A) (cN : ℕ → A) (hc0 : cN 0 = 1) :
    ∀ m : ℕ,
      (l + algebraMap ℚ A a * ξ) * chernExcessPoly a c l ξ cN (m + 1) =
        -(algebraMap ℚ A c) * ξ * normalExcessPoly ξ cN m +
          l * chernExcessAlgStep a c l cN m
  | 0 => by
      dsimp only [chernExcessPoly, chernExcessAlgStep, normalExcessPoly]
      rw [hc0]
      have h1 : algebraMap ℚ A a * algebraMap ℚ A (-(c / a)) = -(algebraMap ℚ A c) := by
        rw [← map_mul, ← map_neg]
        congr 1
        field_simp
      calc
        (l + algebraMap ℚ A a * ξ) * (ξ * 0 + algebraMap ℚ A (-(c / a)))
          = (algebraMap ℚ A a * algebraMap ℚ A (-(c / a))) * ξ +
              l * algebraMap ℚ A (-(c / a)) := by ring
        _ = -(algebraMap ℚ A c) * ξ * 1 + l * algebraMap ℚ A (-(c / a)) := by
            rw [h1]; ring
  | m + 1 => by
      have ih := chernExcessPoly_telescoping ha c l ξ cN hc0 m
      have hrec := chernExcessAlgStep_recurrence ha c l cN m
      change (l + algebraMap ℚ A a * ξ) *
          (ξ * chernExcessPoly a c l ξ cN (m + 1) +
            chernExcessAlgStep a c l cN (m + 1)) =
        -(algebraMap ℚ A c) * ξ *
          (ξ * normalExcessPoly ξ cN m + cN (m + 1)) +
          l * chernExcessAlgStep a c l cN (m + 1)
      calc
        (l + algebraMap ℚ A a * ξ) *
            (ξ * chernExcessPoly a c l ξ cN (m + 1) +
              chernExcessAlgStep a c l cN (m + 1))
          = ξ * ((l + algebraMap ℚ A a * ξ) * chernExcessPoly a c l ξ cN (m + 1)) +
              (l + algebraMap ℚ A a * ξ) * chernExcessAlgStep a c l cN (m + 1) := by ring
        _ = ξ * (-(algebraMap ℚ A c) * ξ * normalExcessPoly ξ cN m +
              l * chernExcessAlgStep a c l cN m) +
              (l + algebraMap ℚ A a * ξ) * chernExcessAlgStep a c l cN (m + 1) := by rw [ih]
        _ = -(algebraMap ℚ A c) * ξ * (ξ * normalExcessPoly ξ cN m) +
              ξ * (l * chernExcessAlgStep a c l cN m +
                algebraMap ℚ A a * chernExcessAlgStep a c l cN (m + 1)) +
              l * chernExcessAlgStep a c l cN (m + 1) := by ring
        _ = -(algebraMap ℚ A c) * ξ * (ξ * normalExcessPoly ξ cN m) +
              ξ * (-(algebraMap ℚ A c * cN (m + 1))) +
              l * chernExcessAlgStep a c l cN (m + 1) := by rw [hrec]
        _ = -(algebraMap ℚ A c) * ξ *
              (ξ * normalExcessPoly ξ cN m + cN (m + 1)) +
              l * chernExcessAlgStep a c l cN (m + 1) := by ring

/-- Homogeneous codimension-`j` Chern-excess coefficients on a genuine smooth
`dZ`-dimensional center `Scheme` `s_Z : Z ⟶ Spec k` (`r = dZ + 1`). -/
def chernExcessHomogeneous
    {k : Type u} [Field k] {Z : Scheme.{u}} (s_Z : Z ⟶ Spec (.of k))
    [IsSeparated s_Z] [LocallyOfFiniteType s_Z] [QuasiCompact s_Z]
    [AlgebraicGeometry.IsNoetherian Z]
    (dZ : ℕ) [SmoothOfRelativeDimension dZ s_Z]
    (a c : ℚ) (l_Z : RationalCodimGroup s_Z dZ 1)
    (cN : (j : ℕ) → RationalCodimGroup s_Z dZ j) :
    (j : ℕ) → RationalCodimGroup s_Z dZ j
  | 0 => (-(c / a)) • rationalCodimOne s_Z dZ
  | j + 1 =>
      (-(c / a)) • cN (j + 1) -
        a⁻¹ • rationalCodimMul s_Z dZ 1 j ((j + 1 : ℕ) : ℤ)
          (by omega) (by omega) l_Z (chernExcessHomogeneous s_Z dZ a c l_Z cN j)

theorem of_chernExcessHomogeneous_eq_algStep
    {k : Type u} [Field k] {Z : Scheme.{u}} (s_Z : Z ⟶ Spec (.of k))
    [IsSeparated s_Z] [LocallyOfFiniteType s_Z] [QuasiCompact s_Z]
    [AlgebraicGeometry.IsNoetherian Z]
    (dZ : ℕ) [SmoothOfRelativeDimension dZ s_Z]
    (a c : ℚ) (l_Z : RationalCodimGroup s_Z dZ 1)
    (cN : (j : ℕ) → RationalCodimGroup s_Z dZ j) :
    ∀ j : ℕ,
      DirectSum.of (RationalCodimGroup s_Z dZ) j
          (chernExcessHomogeneous s_Z dZ a c l_Z cN j) =
        chernExcessAlgStep a c
          (DirectSum.of (RationalCodimGroup s_Z dZ) 1 l_Z)
          (fun m ↦ DirectSum.of (RationalCodimGroup s_Z dZ) m (cN m)) j
  | 0 => (algebraMap_rationalChowRing_eq s_Z dZ (-(c / a))).symm
  | j + 1 => by
      have ih := of_chernExcessHomogeneous_eq_algStep s_Z dZ a c l_Z cN j
      dsimp only [chernExcessHomogeneous, chernExcessAlgStep]
      rw [map_sub, DirectSum.of_smul, DirectSum.of_smul,
          ← of_rationalCodimMul_eq s_Z dZ 1 j ((j + 1 : ℕ) : ℤ) (by omega) (by omega),
          ih, Algebra.smul_def, Algebra.smul_def]

/-- **`Scheme`-Level Blowup Primitive Test Correction Theorem**:
Let `s_Z : Z ⟶ Spec k` (`dim Z = dZ`), `s_E : E ⟶ Spec k` (`dim E = 2 dZ + 1`),
and `s_Xtilde : Xtilde ⟶ Spec k` (`dim Xtilde = 2 dZ + 2`) be genuine smooth
`k`-schemes with `ℚ`-algebra pullback `p_pull : CH^*(Z)_ℚ →ₐ[ℚ] CH^*(E)_ℚ`,
`ℚ`-linear Gysin pushforward `j_push : CH^*(E)_ℚ →ₗ[ℚ] CH^*(Xtilde)_ℚ`,
tautological class `ξ ∈ CH^*(E)_ℚ`, and perturbed polarization `L_tilde ∈ CH^*(Xtilde)_ℚ`.
Because `dim Z = dZ < dZ + 1`, *both* `c_{dZ + 1}(N) ∈ CH^{dZ + 1}(Z)_ℚ` and
`l_Z · y_1 ∈ CH^{dZ + 1}(Z)_ℚ` vanish **unconditionally** on `Z`, so the
exceptional correction `corr_E = chernExcessPoly ... (dZ + 1)` makes
`y_tilde := π^* y + j_*(corr_E)` strictly `L_tilde`-primitive (`L_tilde * y_tilde = 0`)! -/
theorem scheme_blowup_primitive_test_correction
    {k : Type u} [Field k]
    {Z E Xtilde : Scheme.{u}}
    (s_Z : Z ⟶ Spec (.of k)) [IsSeparated s_Z] [LocallyOfFiniteType s_Z] [QuasiCompact s_Z]
    [AlgebraicGeometry.IsNoetherian Z]
    (dZ : ℕ) [SmoothOfRelativeDimension dZ s_Z]
    (s_E : E ⟶ Spec (.of k)) [IsSeparated s_E] [LocallyOfFiniteType s_E] [QuasiCompact s_E]
    [AlgebraicGeometry.IsNoetherian E] [SmoothOfRelativeDimension (2 * dZ + 1) s_E]
    (s_Xtilde : Xtilde ⟶ Spec (.of k)) [IsSeparated s_Xtilde] [LocallyOfFiniteType s_Xtilde]
    [QuasiCompact s_Xtilde] [AlgebraicGeometry.IsNoetherian Xtilde]
    [SmoothOfRelativeDimension (2 * dZ + 2) s_Xtilde]
    (p_pull : rationalChowRing s_Z dZ →ₐ[ℚ] rationalChowRing s_E (2 * dZ + 1))
    (j_push : rationalChowRing s_E (2 * dZ + 1) →ₗ[ℚ] rationalChowRing s_Xtilde (2 * dZ + 2))
    {a : ℚ} (ha : a ≠ 0) (c : ℚ)
    (l_Z : RationalCodimGroup s_Z dZ 1)
    (cN : (j : ℕ) → RationalCodimGroup s_Z dZ j)
    (hc0 : cN 0 = rationalCodimOne s_Z dZ)
    (ξ : rationalChowRing s_E (2 * dZ + 1))
    (L_tilde π_y π_Z : rationalChowRing s_Xtilde (2 * dZ + 2))
    (hL_πy : L_tilde * π_y = algebraMap ℚ (rationalChowRing s_Xtilde (2 * dZ + 2)) c * π_Z)
    (hproj : ∀ w : rationalChowRing s_E (2 * dZ + 1),
      L_tilde * j_push w =
        j_push ((p_pull (DirectSum.of (RationalCodimGroup s_Z dZ) 1 l_Z) +
          algebraMap ℚ (rationalChowRing s_E (2 * dZ + 1)) a * ξ) * w))
    (hexcess : π_Z =
      j_push (normalExcessPoly ξ
        (fun m ↦ p_pull (DirectSum.of (RationalCodimGroup s_Z dZ) m (cN m))) (dZ + 1))) :
    let cN_E : ℕ → rationalChowRing s_E (2 * dZ + 1) :=
      fun m ↦ p_pull (DirectSum.of (RationalCodimGroup s_Z dZ) m (cN m))
    let l_E : rationalChowRing s_E (2 * dZ + 1) :=
      p_pull (DirectSum.of (RationalCodimGroup s_Z dZ) 1 l_Z)
    L_tilde * (π_y + j_push (chernExcessPoly a c l_E ξ cN_E (dZ + 1))) = 0 := by
  intro cN_E l_E
  have hc0_E : cN_E 0 = 1 := by
    dsimp only [cN_E]
    rw [hc0]
    exact p_pull.map_one
  have htel := chernExcessPoly_telescoping ha c l_E ξ cN_E hc0_E dZ
  have hcN_top : cN (dZ + 1) = 0 :=
    rationalCodimGroup_eq_zero_of_gt_dim s_Z dZ (i := ((dZ + 1 : ℕ) : ℤ)) (by omega) _
  have hcN_E_top : cN_E (dZ + 1) = 0 := by
    dsimp only [cN_E]
    rw [hcN_top, map_zero, map_zero]
  have hexcess_top : normalExcessPoly ξ cN_E (dZ + 1) = ξ * normalExcessPoly ξ cN_E dZ := by
    dsimp only [normalExcessPoly]
    rw [hcN_E_top, add_zero]
  have hy_step_eq :
      chernExcessAlgStep a c l_E cN_E dZ =
        p_pull (DirectSum.of (RationalCodimGroup s_Z dZ) dZ
          (chernExcessHomogeneous s_Z dZ a c l_Z cN dZ)) := by
    rw [of_chernExcessHomogeneous_eq_algStep s_Z dZ a c l_Z cN dZ,
        chernExcessAlgStep_map p_pull a c]
  have hly_top_Z :
      rationalCodimMul s_Z dZ 1 dZ ((dZ + 1 : ℕ) : ℤ) (by omega) (by omega)
        l_Z (chernExcessHomogeneous s_Z dZ a c l_Z cN dZ) = 0 :=
    rationalCodimGroup_eq_zero_of_gt_dim s_Z dZ (i := ((dZ + 1 : ℕ) : ℤ)) (by omega) _
  have hly_E_zero : l_E * chernExcessAlgStep a c l_E cN_E dZ = 0 := by
    rw [hy_step_eq]
    dsimp only [l_E]
    rw [← map_mul,
        of_rationalCodimMul_eq s_Z dZ 1 dZ ((dZ + 1 : ℕ) : ℤ) (by omega) (by omega),
        hly_top_Z, map_zero, map_zero]
  have htel_clean :
      (l_E + algebraMap ℚ (rationalChowRing s_E (2 * dZ + 1)) a * ξ) *
          chernExcessPoly a c l_E ξ cN_E (dZ + 1) =
        (-c) • normalExcessPoly ξ cN_E (dZ + 1) := by
    rw [htel, hly_E_zero, add_zero, hexcess_top, Algebra.smul_def, map_neg, mul_assoc]
  rw [mul_add, hL_πy, hproj, htel_clean, map_smul, ← hexcess, Algebra.smul_def,
      map_neg, neg_mul, add_neg_cancel]

/-- **Derivation of `SatisfiesSemidefiniteHodgeEqualityAt` in Middle Dimension from
Primitive Nonnegativity + Blowup Primitive Test Corrections**:
On a smooth proper `2r`-dimensional `Scheme` `s : X ⟶ Spec k`, if cohomologically
primitive rational `r`-cycles satisfy nonnegativity `(-1)^r ⟨[z], [z]⟩ ≥ 0` and
for every `z` with `L_coh (cl z) = 0` and `⟨[z], [z]⟩ = 0` and every test cycle
`y ∈ CH^r(X)_ℚ` there exists a blowup quadratic test (`C_y ∈ ℚ`) such that
`(-1)^r (2 t ⟨[z], [y]⟩ + t² C_y) ≥ 0` for all `t ∈ ℚ`, then
`SatisfiesSemidefiniteHodgeEqualityAt` holds on `X`. -/
theorem semidefiniteHodgeEquality_of_middle_blowupQuadraticTests
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (r : ℕ) [SmoothOfRelativeDimension (2 * r) s] [AlgebraicGeometry.IsNoetherian X]
    (L_rat : RationalCodimGroup s (2 * r) 1)
    (cl : RationalCodimGroup s (2 * r) r →+ CoeffCohomology R X (2 * r))
    (L_coh : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (2 * r - r + 1)))
    (hnonneg : ∀ z : RationalCodimGroup s (2 * r) r, L_coh (cl z) = 0 →
      0 ≤ (-1 : ℚ) ^ r *
        numericalLefschetzForm s (2 * r) (mkNumericalCodim s (2 * r) 1 L_rat) r (le_refl _)
          (mkNumericalCodim s (2 * r) r z) (mkNumericalCodim s (2 * r) r z))
    (hblowup : ∀ z : RationalCodimGroup s (2 * r) r, L_coh (cl z) = 0 →
      numericalLefschetzForm s (2 * r) (mkNumericalCodim s (2 * r) 1 L_rat) r (le_refl _)
        (mkNumericalCodim s (2 * r) r z) (mkNumericalCodim s (2 * r) r z) = 0 →
      ∀ y : NumericalCodimGroup s (2 * r) r, ∃ C_y : ℚ, ∀ t : ℚ,
        0 ≤ (-1 : ℚ) ^ r *
          (2 * t * numericalCodimPairing s (2 * r) r r (by omega)
            (mkNumericalCodim s (2 * r) r z) y + t ^ 2 * C_y)) :
    SatisfiesSemidefiniteHodgeEqualityAt R s (2 * r) r (le_refl _) L_rat cl L_coh := by
  intro z hprim
  refine ⟨hnonneg z hprim, ⟨fun hsq0 ↦ ?_, fun hz0 ↦ ?_⟩⟩
  · apply (numericalCodimPairing_nondegenerate s (2 * r) r r (by omega)).1
    intro y
    obtain ⟨C_y, hquad⟩ := hblowup z hprim hsq0 y
    have hquad' : ∀ t : ℚ,
        0 ≤ 2 * t * ((-1 : ℚ) ^ r * numericalCodimPairing s (2 * r) r r (by omega)
          (mkNumericalCodim s (2 * r) r z) y) +
          t ^ 2 * ((-1 : ℚ) ^ r * C_y) := by
      intro t
      have ht := hquad t
      linarith [show (-1 : ℚ) ^ r *
          (2 * t * numericalCodimPairing s (2 * r) r r (by omega)
            (mkNumericalCodim s (2 * r) r z) y + t ^ 2 * C_y) =
          2 * t * ((-1 : ℚ) ^ r * numericalCodimPairing s (2 * r) r r (by omega)
            (mkNumericalCodim s (2 * r) r z) y) +
          t ^ 2 * ((-1 : ℚ) ^ r * C_y) by ring]
    have hlin0 := rat_linear_zero_of_quadratic_nonneg hquad'
    have hsign_ne : (-1 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    exact (mul_eq_zero.mp hlin0).resolve_left hsign_ne
  · simp [hz0]

end BlowupChernExcessAndQuadraticEquality

section TwoDimCohomologyAndRouteBUnconditionalPositivity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- **Universal `2`-Dimensional Cohomological Pairing Basis Criterion**:
Over any characteristic-zero field `K` (such as `K = ℚ_[l]`), if `finrank K H₁ ≤ 2`
and two rational algebraic cycles `e₁, e₂ ∈ A` pair with `f₁, f₂ ∈ B` with nonzero
`2 × 2` rational intersection determinant, then `Φ v := (P v (cl f₁), P v (cl f₂))`
is a `K`-linear isomorphism `H₁ ≃ₗ[K] (Fin 2 → K)`, so *every* cycle `z ∈ A`
pairing to `0` against `f₁` and `f₂` satisfies `cl₁ z = 0`! -/
theorem two_dim_cohom_zero_of_pairing_zero {K : Type*} [Field K] [CharZero K]
    {A B H₁ H₂ : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup H₁] [Module K H₁] [FiniteDimensional K H₁]
    (hdim₁ : Module.finrank K H₁ ≤ 2)
    [AddCommGroup H₂] [Module K H₂]
    (cl₁ : A →+ H₁) (cl₂ : B →+ H₂)
    (P : H₁ →ₗ[K] H₂ →ₗ[K] K)
    (deg : A → B → ℚ)
    (hcompat : ∀ a b, P (cl₁ a) (cl₂ b) = (deg a b : K))
    (e₁ e₂ : A) (f₁ f₂ : B)
    (hdet : deg e₁ f₁ * deg e₂ f₂ - deg e₁ f₂ * deg e₂ f₁ ≠ 0)
    (z : A) (hz1 : deg z f₁ = 0) (hz2 : deg z f₂ = 0) :
    cl₁ z = 0 := by
  let w₁ : H₂ := cl₂ f₁
  let w₂ : H₂ := cl₂ f₂
  let u₁ : H₁ := cl₁ e₁
  let u₂ : H₁ := cl₁ e₂
  let Φ : H₁ →ₗ[K] (Fin 2 → K) := {
    toFun := fun v i ↦ if i = 0 then P v w₁ else P v w₂
    map_add' := fun x y ↦ by
      ext i
      by_cases h0 : i = 0 <;> simp [h0]
    map_smul' := fun c x ↦ by
      ext i
      by_cases h0 : i = 0 <;> simp [h0]
  }
  have hsurj : Function.Surjective Φ := by
    intro g
    let r₁ : K := g 0
    let r₂ : K := g 1
    let a₁₁ : K := (deg e₁ f₁ : K)
    let a₁₂ : K := (deg e₁ f₂ : K)
    let a₂₁ : K := (deg e₂ f₁ : K)
    let a₂₂ : K := (deg e₂ f₂ : K)
    let Δ : K := a₁₁ * a₂₂ - a₁₂ * a₂₁
    have hΔ : Δ ≠ 0 := by
      have hcast : Δ = ((deg e₁ f₁ * deg e₂ f₂ - deg e₁ f₂ * deg e₂ f₁ : ℚ) : K) := by
        dsimp only [Δ, a₁₁, a₁₂, a₂₁, a₂₂]
        push_cast
        rfl
      rw [hcast]
      exact Rat.cast_ne_zero.mpr hdet
    let c₁ : K := (r₁ * a₂₂ - r₂ * a₂₁) / Δ
    let c₂ : K := (a₁₁ * r₂ - a₁₂ * r₁) / Δ
    refine ⟨c₁ • u₁ + c₂ • u₂, ?_⟩
    have hu₁w₁ : P u₁ w₁ = a₁₁ := hcompat e₁ f₁
    have hu₁w₂ : P u₁ w₂ = a₁₂ := hcompat e₁ f₂
    have hu₂w₁ : P u₂ w₁ = a₂₁ := hcompat e₂ f₁
    have hu₂w₂ : P u₂ w₂ = a₂₂ := hcompat e₂ f₂
    ext ⟨m, hm⟩
    rcases m with _ | _ | m
    · have hfin0 : (⟨0, hm⟩ : Fin 2) = 0 := rfl
      rw [hfin0]
      change (if (0 : Fin 2) = 0 then P (c₁ • u₁ + c₂ • u₂) w₁ else P (c₁ • u₁ + c₂ • u₂) w₂) = r₁
      simp only [↓reduceIte, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hu₁w₁, hu₂w₁]
      dsimp only [c₁, c₂]
      field_simp [hΔ]
      dsimp only [Δ]
      ring
    · have hfin1 : (⟨1, hm⟩ : Fin 2) = 1 := rfl
      rw [hfin1]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      change (if (1 : Fin 2) = 0 then P (c₁ • u₁ + c₂ • u₂) w₁ else P (c₁ • u₁ + c₂ • u₂) w₂) = r₂
      simp only [h10, ↓reduceIte, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hu₁w₂, hu₂w₂]
      dsimp only [c₁, c₂]
      field_simp [hΔ]
      dsimp only [Δ]
      ring
    · omega
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, finrank_top, Module.finrank_fin_fun] at hrn
  have hker0 : Module.finrank K (LinearMap.ker Φ) = 0 := by omega
  have hinj : Function.Injective Φ :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  apply hinj
  rw [map_zero]
  ext i
  by_cases h0 : i = 0
  · change (if i = 0 then P (cl₁ z) w₁ else P (cl₁ z) w₂) = 0
    simp only [h0, ↓reduceIte]
    dsimp only [w₁]
    rw [hcompat z f₁, hz1, Rat.cast_zero]
  · change (if i = 0 then P (cl₁ z) w₁ else P (cl₁ z) w₂) = 0
    simp only [h0, ↓reduceIte]
    dsimp only [w₂]
    rw [hcompat z f₂, hz2, Rat.cast_zero]

private theorem commRing_quartic_monomials {R : Type*} [CommRing R] (H₁ H₂ : R) :
    (H₁ * (H₁ ^ 2 * H₁) = H₁ ^ 4 ∧
      H₁ * (H₂ ^ 2 * H₂) = H₁ * H₂ ^ 3 ∧
      H₂ * (H₁ ^ 2 * H₁) = H₁ ^ 3 * H₂ ∧
      H₂ * (H₂ ^ 2 * H₂) = H₂ ^ 4) ∧
    (H₁ ^ 2 * H₁ ^ 2 = H₁ ^ 4 ∧
      H₁ ^ 2 * (H₁ * H₂) = H₁ ^ 3 * H₂ ∧
      (H₁ * H₂) * H₁ ^ 2 = H₁ ^ 3 * H₂ ∧
      (H₁ * H₂) * (H₁ * H₂) = H₁ ^ 2 * H₂ ^ 2) :=
  ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩

section FourfoldRouteBAndConicBundle

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
  [SmoothOfRelativeDimension 4 s] [AlgebraicGeometry.IsNoetherian X]

private theorem codim13_eq : ((1 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) := rfl
private theorem codim22_eq : ((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) := rfl

/-- On any smooth proper 4-dimensional biprojective `Scheme` (`D : BiprojectiveFourfoldData s`)
satisfying `α γ ≤ β²` (with strict inequality when `2 α γ ≤ β²`), or directly for the pure
cubic `1`-cycles `{h₁³, h₂³}`, the pure-cubic `(1, 3)` intersection determinant `-α γ` is
strictly negative from `α > 0` and `γ > 0` alone. -/
theorem BiprojectiveFourfoldData.det_pure_cubic_one_three_neg (D : BiprojectiveFourfoldData s) :
    -(D.α * D.γ) < 0 :=
  neg_neg_of_pos (mul_pos D.hα D.hγ)

private theorem BiprojectiveFourfoldData.pairing_two_two_vals
    (D : BiprojectiveFourfoldData s) :
    numericalCodimPairing s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) codim22_eq D.e₂₀ D.e₂₀ = 0 ∧
      numericalCodimPairing s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) codim22_eq D.e₂₀ D.e₁₁ = D.α ∧
      numericalCodimPairing s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) codim22_eq D.e₁₁ D.e₂₀ = D.α ∧
      numericalCodimPairing s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) codim22_eq D.e₁₁ D.e₁₁ = D.β := by
  let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁
  let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂
  obtain ⟨_, ⟨hq1, hq2, hq3, hq4⟩⟩ := commRing_quartic_monomials H₁ H₂
  have he₂₀ : DirectSum.of (NumericalCodimGroup s 4) ((2 : ℕ) : ℤ) D.e₂₀ = H₁ ^ 2 := by
    rw [sq, DirectSum.of_mul_of]
    exact (of_numericalCodimMul_eq s 4 1 1 ((2 : ℕ) : ℤ) rfl D.h₁ D.h₁).symm
  have he₁₁ : DirectSum.of (NumericalCodimGroup s 4) ((2 : ℕ) : ℤ) D.e₁₁ = H₁ * H₂ := by
    rw [DirectSum.of_mul_of]
    exact (of_numericalCodimMul_eq s 4 1 1 ((2 : ℕ) : ℤ) rfl D.h₁ D.h₂).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← numericalRingDeg_of_mul s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) codim22_eq,
        he₂₀, hq1, D.deg_40]
  · rw [← numericalRingDeg_of_mul s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) codim22_eq,
        he₂₀, he₁₁, hq2, D.deg_31]
  · rw [← numericalRingDeg_of_mul s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) codim22_eq,
        he₁₁, he₂₀, hq3, D.deg_31]
  · rw [← numericalRingDeg_of_mul s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) codim22_eq,
        he₁₁, hq4, D.deg_22]

private theorem BiprojectiveFourfoldData.pairing_one_three_vals
    (D : BiprojectiveFourfoldData s) :
    let f₃₀ : NumericalCodimGroup s 4 ((3 : ℕ) : ℤ) :=
      numericalCodimMul s 4 ((2 : ℕ) : ℤ) 1 ((3 : ℕ) : ℤ) (by norm_num) D.e₂₀ D.h₁
    let f₀₃ : NumericalCodimGroup s 4 ((3 : ℕ) : ℤ) :=
      numericalCodimMul s 4 ((2 : ℕ) : ℤ) 1 ((3 : ℕ) : ℤ) (by norm_num) D.e₀₂ D.h₂
    numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) codim13_eq D.h₁ f₃₀ = 0 ∧
      numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) codim13_eq D.h₁ f₀₃ = D.γ ∧
      numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) codim13_eq D.h₂ f₃₀ = D.α ∧
      numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) codim13_eq D.h₂ f₀₃ = 0 := by
  intro f₃₀ f₀₃
  let H₁ := DirectSum.of (NumericalCodimGroup s 4) ((1 : ℕ) : ℤ) D.h₁
  let H₂ := DirectSum.of (NumericalCodimGroup s 4) ((1 : ℕ) : ℤ) D.h₂
  obtain ⟨⟨hm1, hm2, hm3, hm4⟩, _⟩ := commRing_quartic_monomials H₁ H₂
  have he₂₀ : DirectSum.of (NumericalCodimGroup s 4) ((2 : ℕ) : ℤ) D.e₂₀ = H₁ ^ 2 := by
    rw [sq, DirectSum.of_mul_of]
    exact (of_numericalCodimMul_eq s 4 1 1 ((2 : ℕ) : ℤ) rfl D.h₁ D.h₁).symm
  have he₀₂ : DirectSum.of (NumericalCodimGroup s 4) ((2 : ℕ) : ℤ) D.e₀₂ = H₂ ^ 2 := by
    rw [sq, DirectSum.of_mul_of]
    exact (of_numericalCodimMul_eq s 4 1 1 ((2 : ℕ) : ℤ) rfl D.h₂ D.h₂).symm
  have hf₃₀ : DirectSum.of (NumericalCodimGroup s 4) ((3 : ℕ) : ℤ) f₃₀ = H₁ ^ 2 * H₁ := by
    rw [← he₂₀, DirectSum.of_mul_of]
    exact (of_numericalCodimMul_eq s 4 ((2 : ℕ) : ℤ) 1 ((3 : ℕ) : ℤ) (by norm_num) D.e₂₀ D.h₁).symm
  have hf₀₃ : DirectSum.of (NumericalCodimGroup s 4) ((3 : ℕ) : ℤ) f₀₃ = H₂ ^ 2 * H₂ := by
    rw [← he₀₂, DirectSum.of_mul_of]
    exact (of_numericalCodimMul_eq s 4 ((2 : ℕ) : ℤ) 1 ((3 : ℕ) : ℤ) (by norm_num) D.e₀₂ D.h₂).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← numericalRingDeg_of_mul s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) codim13_eq, hf₃₀, hm1]
    exact D.deg_40
  · rw [← numericalRingDeg_of_mul s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) codim13_eq, hf₀₃, hm2]
    exact D.deg_13
  · rw [← numericalRingDeg_of_mul s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) codim13_eq, hf₃₀, hm3]
    exact D.deg_31
  · rw [← numericalRingDeg_of_mul s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) codim13_eq, hf₀₃, hm4]
    exact D.deg_04

/-- **`D¹` & `D³` from Degree-2/6 Cohomological Rank Bounds (`finrank H² ≤ 2, finrank H⁶ ≤ 2`)**:
On any smooth proper 4-dimensional biprojective `Scheme` (`D : BiprojectiveFourfoldData s`),
pairing `{h₁, h₂}` against `{h₁³, h₂³}` has determinant `-α γ < 0` (requiring no discriminant
inequality on `β`), so `finrank_K H^2(X, K) ≤ 2` and `finrank_K H^6(X, K) ≤ 2` together with
a numerically compatible cycle-class pairing imply both `SatisfiesStandardConjectureDAt K s 4 1 cl₁`
(`D¹`) and `SatisfiesStandardConjectureDAt K s 4 3 cl₃` (`D³`, `1`-cycles). -/
theorem BiprojectiveFourfoldData.satisfiesD1_and_D3_of_barth_ranks
    (K : Type) [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    (D : BiprojectiveFourfoldData s)
    [FiniteDimensional K (CoeffCohomology K X (2 * 1))]
    [FiniteDimensional K (CoeffCohomology K X (2 * 3))]
    (hdim₂ : Module.finrank K (CoeffCohomology K X (2 * 1)) ≤ 2)
    (hdim₆ : Module.finrank K (CoeffCohomology K X (2 * 3)) ≤ 2)
    (cl₁ : RationalCodimGroup s 4 ((1 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 1))
    (cl₃ : RationalCodimGroup s 4 ((3 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 3))
    (P₂₆ : CoeffCohomology K X (2 * 1) →ₗ[K] CoeffCohomology K X (2 * 3) →ₗ[K] K)
    (h13 : ((1 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) = ((4 : ℕ) : ℤ))
    (hcompat : ∀ (x : RationalCodimGroup s 4 ((1 : ℕ) : ℤ))
        (y : RationalCodimGroup s 4 ((3 : ℕ) : ℤ)),
      P₂₆ (cl₁ x) (cl₃ y) =
        (numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) h13
          (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) x) (mkNumericalCodim s 4 ((3 : ℕ) : ℤ) y) : K)) :
    SatisfiesStandardConjectureDAt K s 4 1 cl₁ ∧
      SatisfiesStandardConjectureDAt K s 4 3 cl₃ := by
  have hpair_eq : numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) h13 =
      numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) codim13_eq :=
    congrArg (numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ))
      (Subsingleton.elim h13 codim13_eq)
  obtain ⟨H₁_rat, hH₁⟩ := mkNumericalCodim_surjective s 4 ((1 : ℕ) : ℤ) D.h₁
  obtain ⟨H₂_rat, hH₂⟩ := mkNumericalCodim_surjective s 4 ((1 : ℕ) : ℤ) D.h₂
  obtain ⟨F₂₁_rat, hF₂₁⟩ := mkNumericalCodim_surjective s 4 ((3 : ℕ) : ℤ)
    (numericalCodimMul s 4 ((2 : ℕ) : ℤ) 1 ((3 : ℕ) : ℤ) (by norm_num) D.e₂₀ D.h₁)
  obtain ⟨F₁₂_rat, hF₁₂⟩ := mkNumericalCodim_surjective s 4 ((3 : ℕ) : ℤ)
    (numericalCodimMul s 4 ((2 : ℕ) : ℤ) 1 ((3 : ℕ) : ℤ) (by norm_num) D.e₀₂ D.h₂)
  obtain ⟨hp11, hp12, hp21, hp22⟩ := D.pairing_one_three_vals
  let deg13 : RationalCodimGroup s 4 ((1 : ℕ) : ℤ) → RationalCodimGroup s 4 ((3 : ℕ) : ℤ) → ℚ :=
    fun x y ↦ numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) h13
      (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) x) (mkNumericalCodim s 4 ((3 : ℕ) : ℤ) y)
  have hdet13 : deg13 H₁_rat F₂₁_rat * deg13 H₂_rat F₁₂_rat -
      deg13 H₁_rat F₁₂_rat * deg13 H₂_rat F₂₁_rat ≠ 0 := by
    dsimp only [deg13]
    rw [hpair_eq, hH₁, hH₂, hF₂₁, hF₁₂, hp11, hp12, hp21, hp22]
    have hneg := D.det_pure_cubic_one_three_neg
    linarith
  constructor
  · intro z
    refine ⟨fun hcl0 ↦ ?_, fun hnum0 ↦ ?_⟩
    · apply (numericalCodimPairing_nondegenerate s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) h13).1
      intro ybar
      obtain ⟨y, rfl⟩ := mkNumericalCodim_surjective s 4 ((3 : ℕ) : ℤ) ybar
      have hc := hcompat z y
      rw [hcl0, map_zero, LinearMap.zero_apply] at hc
      exact Rat.cast_eq_zero.mp hc.symm
    · exact two_dim_cohom_zero_of_pairing_zero hdim₂ cl₁ cl₃ P₂₆ deg13 hcompat
        H₁_rat H₂_rat F₂₁_rat F₁₂_rat hdet13 z
        (by dsimp only [deg13]; rw [hnum0, map_zero, LinearMap.zero_apply])
        (by dsimp only [deg13]; rw [hnum0, map_zero, LinearMap.zero_apply])
  · intro w
    refine ⟨fun hcl0 ↦ ?_, fun hnum0 ↦ ?_⟩
    · apply (numericalCodimPairing_nondegenerate s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) h13).2
      intro xbar
      obtain ⟨x, rfl⟩ := mkNumericalCodim_surjective s 4 ((1 : ℕ) : ℤ) xbar
      have hc := hcompat x w
      rw [hcl0, map_zero] at hc
      exact Rat.cast_eq_zero.mp hc.symm
    · let deg31 : RationalCodimGroup s 4 ((3 : ℕ) : ℤ) → RationalCodimGroup s 4 ((1 : ℕ) : ℤ) → ℚ :=
        fun y x ↦ deg13 x y
      have hdet31 : deg31 F₂₁_rat H₁_rat * deg31 F₁₂_rat H₂_rat -
          deg31 F₂₁_rat H₂_rat * deg31 F₁₂_rat H₁_rat ≠ 0 := by
        dsimp only [deg31]
        have heq : deg13 H₁_rat F₂₁_rat * deg13 H₂_rat F₁₂_rat -
            deg13 H₂_rat F₂₁_rat * deg13 H₁_rat F₁₂_rat =
          deg13 H₁_rat F₂₁_rat * deg13 H₂_rat F₁₂_rat -
            deg13 H₁_rat F₁₂_rat * deg13 H₂_rat F₂₁_rat := by ring
        rw [heq]
        exact hdet13
      exact two_dim_cohom_zero_of_pairing_zero hdim₆ cl₃ cl₁ P₂₆.flip deg31
        (fun y x ↦ hcompat x y) F₂₁_rat F₁₂_rat H₁_rat H₂_rat hdet31 w
        (by dsimp only [deg31, deg13]; rw [hnum0, map_zero])
        (by dsimp only [deg31, deg13]; rw [hnum0, map_zero])

/-- **Numerical Hodge–Riemann Positivity (`I_num^2`) and Sharpened Discriminant `2 α γ ≤ β²`
from Rank-2 Degree-2/6 Cohomology Bounds + Semidefinite Equality**:
Combining `finrank_K H^2(X, K) ≤ 2` and `finrank_K H^6(X, K) ≤ 2` with
`SatisfiesSemidefiniteHodgeEqualityAt` proves strict numerical Hodge–Riemann positivity
`SatisfiesNumericalHodgeRiemannAt` in middle codimension `r = 2` without any prior
assumption on `2 α γ ≤ β²`. -/
theorem BiprojectiveFourfoldData.unconditional_routeB_Inum2_of_barth_and_semidefinite
    (K : Type) [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    (D : BiprojectiveFourfoldData s)
    [FiniteDimensional K (CoeffCohomology K X (2 * 1))]
    [FiniteDimensional K (CoeffCohomology K X (2 * 3))]
    (hdim₂ : Module.finrank K (CoeffCohomology K X (2 * 1)) ≤ 2)
    (hdim₆ : Module.finrank K (CoeffCohomology K X (2 * 3)) ≤ 2)
    (L_rat : RationalCodimGroup s 4 1)
    (cl₁ : RationalCodimGroup s 4 ((1 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 1))
    (cl₂ : RationalCodimGroup s 4 ((2 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 2))
    (cl₃ : RationalCodimGroup s 4 ((3 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 3))
    (P₂₆ : CoeffCohomology K X (2 * 1) →ₗ[K] CoeffCohomology K X (2 * 3) →ₗ[K] K)
    (h13 : ((1 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) = ((4 : ℕ) : ℤ))
    (hcompat : ∀ (x : RationalCodimGroup s 4 ((1 : ℕ) : ℤ))
        (y : RationalCodimGroup s 4 ((3 : ℕ) : ℤ)),
      P₂₆ (cl₁ x) (cl₃ y) =
        (numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) h13
          (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) x) (mkNumericalCodim s 4 ((3 : ℕ) : ℤ) y) : K))
    (L_coh : CoeffCohomology K X (2 * 2) →+ CoeffCohomology K X (2 * (4 - 2 + 1)))
    (hintertwine : ∀ z : RationalCodimGroup s 4 ((2 : ℕ) : ℤ),
      cl₃ (rationalCodimTransport s 4 (((2 : ℕ) : ℤ) + ((4 - 2 * 2 + 1 : ℕ) : ℤ))
        ((3 : ℕ) : ℤ) (by norm_num)
        (rationalLefschetzPow s 4 L_rat (4 - 2 * 2 + 1) ((2 : ℕ) : ℤ) z)) = L_coh (cl₂ z))
    (hsemi : SatisfiesSemidefiniteHodgeEqualityAt K s 4 2 (Nat.le_refl 4) L_rat cl₂ L_coh) :
    SatisfiesNumericalHodgeRiemannAt s 4 (mkNumericalCodim s 4 1 L_rat) 2 (Nat.le_refl 4) := by
  have hD3 := (D.satisfiesD1_and_D3_of_barth_ranks s K hdim₂ hdim₆ cl₁ cl₃ P₂₆ h13 hcompat).2
  let tr := rationalCodimTransport s 4 (((2 : ℕ) : ℤ) + ((4 - 2 * 2 + 1 : ℕ) : ℤ))
    ((3 : ℕ) : ℤ) (by norm_num)
  have htr_zero : ∀ {i j : ℤ} (h : j = i) (w : RationalCodimGroup s 4 i),
      mkNumericalCodim s 4 i w = 0 →
        mkNumericalCodim s 4 j (rationalCodimTransport s 4 i j h w) = 0 := by
    intro i j h w hw
    subst h
    exact hw
  exact numericalHodgeRiemann_of_semidefiniteEquality_and_highCodimD K s 4 2 (Nat.le_refl 4)
    L_rat cl₂ (cl₃.comp tr.toAddMonoidHom) L_coh hintertwine
    (fun w hw ↦ (hD3 (tr w)).mpr (htr_zero (by norm_num) w hw)) hsemi

/-- Non-circular derivation of the sharpened bidegree discriminant inequality `2 α γ ≤ β²`
directly from `finrank H^2 ≤ 2`, `finrank H^6 ≤ 2`, and `SatisfiesSemidefiniteHodgeEqualityAt`
at `L = h₁ + h₂` (`mkNumericalCodim L_rat = D.polarization`). -/
theorem BiprojectiveFourfoldData.discriminant_nonneg_of_barth_and_semidefinite
    (K : Type) [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    (D : BiprojectiveFourfoldData s)
    [FiniteDimensional K (CoeffCohomology K X (2 * 1))]
    [FiniteDimensional K (CoeffCohomology K X (2 * 3))]
    (hdim₂ : Module.finrank K (CoeffCohomology K X (2 * 1)) ≤ 2)
    (hdim₆ : Module.finrank K (CoeffCohomology K X (2 * 3)) ≤ 2)
    (L_rat : RationalCodimGroup s 4 1)
    (hL : mkNumericalCodim s 4 1 L_rat = D.polarization)
    (cl₁ : RationalCodimGroup s 4 ((1 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 1))
    (cl₂ : RationalCodimGroup s 4 ((2 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 2))
    (cl₃ : RationalCodimGroup s 4 ((3 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 3))
    (P₂₆ : CoeffCohomology K X (2 * 1) →ₗ[K] CoeffCohomology K X (2 * 3) →ₗ[K] K)
    (h13 : ((1 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) = ((4 : ℕ) : ℤ))
    (hcompat : ∀ (x : RationalCodimGroup s 4 ((1 : ℕ) : ℤ))
        (y : RationalCodimGroup s 4 ((3 : ℕ) : ℤ)),
      P₂₆ (cl₁ x) (cl₃ y) =
        (numericalCodimPairing s 4 ((1 : ℕ) : ℤ) ((3 : ℕ) : ℤ) h13
          (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) x) (mkNumericalCodim s 4 ((3 : ℕ) : ℤ) y) : K))
    (L_coh : CoeffCohomology K X (2 * 2) →+ CoeffCohomology K X (2 * (4 - 2 + 1)))
    (hintertwine : ∀ z : RationalCodimGroup s 4 ((2 : ℕ) : ℤ),
      cl₃ (rationalCodimTransport s 4 (((2 : ℕ) : ℤ) + ((4 - 2 * 2 + 1 : ℕ) : ℤ))
        ((3 : ℕ) : ℤ) (by norm_num)
        (rationalLefschetzPow s 4 L_rat (4 - 2 * 2 + 1) ((2 : ℕ) : ℤ) z)) = L_coh (cl₂ z))
    (hsemi : SatisfiesSemidefiniteHodgeEqualityAt K s 4 2 (Nat.le_refl 4) L_rat cl₂ L_coh) :
    2 * D.α * D.γ ≤ D.β ^ 2 := by
  have hHR := D.unconditional_routeB_Inum2_of_barth_and_semidefinite s K hdim₂ hdim₆ L_rat
    cl₁ cl₂ cl₃ P₂₆ h13 hcompat L_coh hintertwine hsemi
  rw [hL] at hHR
  exact D.discriminant_nonneg hHR

/-- **Rank-2 Middle-`H⁴` Closure (`finrank H⁴ ≤ 2 ⟹ D² & I_hom²`)**:
Whenever `finrank_K H^4(X, K) ≤ 2`, `{h₁², h₁ h₂}` has middle intersection determinant
`0 · β - α² = -α² < 0`, yielding middle Standard Conjecture `D²(X)` and (under
`SatisfiesSemidefiniteHodgeEqualityAt`) `I_hom²(X)`. -/
theorem BiprojectiveFourfoldData.full_middle_D2_and_Ihom2_of_finrank_cohom_four_le_two
    (K : Type) [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    (D : BiprojectiveFourfoldData s)
    [FiniteDimensional K (CoeffCohomology K X (2 * 2))]
    (hdim₄ : Module.finrank K (CoeffCohomology K X (2 * 2)) ≤ 2)
    (L_rat : RationalCodimGroup s 4 1)
    (cl₂ : RationalCodimGroup s 4 ((2 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 2))
    (P₄₄ : CoeffCohomology K X (2 * 2) →ₗ[K] CoeffCohomology K X (2 * 2) →ₗ[K] K)
    (h22 : ((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) = ((4 : ℕ) : ℤ))
    (hcompat₄ : ∀ x y : RationalCodimGroup s 4 ((2 : ℕ) : ℤ),
      P₄₄ (cl₂ x) (cl₂ y) =
        (numericalCodimPairing s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) h22
          (mkNumericalCodim s 4 ((2 : ℕ) : ℤ) x) (mkNumericalCodim s 4 ((2 : ℕ) : ℤ) y) : K))
    (L_coh : CoeffCohomology K X (2 * 2) →+ CoeffCohomology K X (2 * (4 - 2 + 1)))
    (hsemi : SatisfiesSemidefiniteHodgeEqualityAt K s 4 2 (Nat.le_refl 4) L_rat cl₂ L_coh) :
    SatisfiesStandardConjectureDAt K s 4 2 cl₂ ∧
      SatisfiesStandardConjectureI_homAt K s 4 2 (Nat.le_refl 4) L_rat cl₂ L_coh := by
  have hpair_eq : numericalCodimPairing s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) h22 =
      numericalCodimPairing s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) codim22_eq :=
    congrArg (numericalCodimPairing s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ))
      (Subsingleton.elim h22 codim22_eq)
  obtain ⟨E₂₀_rat, hE₂₀⟩ := mkNumericalCodim_surjective s 4 ((2 : ℕ) : ℤ) D.e₂₀
  obtain ⟨E₁₁_rat, hE₁₁⟩ := mkNumericalCodim_surjective s 4 ((2 : ℕ) : ℤ) D.e₁₁
  obtain ⟨hq11, hq12, hq21, hq22⟩ := D.pairing_two_two_vals
  let deg22 : RationalCodimGroup s 4 ((2 : ℕ) : ℤ) → RationalCodimGroup s 4 ((2 : ℕ) : ℤ) → ℚ :=
    fun x y ↦ numericalCodimPairing s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) h22
      (mkNumericalCodim s 4 ((2 : ℕ) : ℤ) x) (mkNumericalCodim s 4 ((2 : ℕ) : ℤ) y)
  have hdet22 : deg22 E₂₀_rat E₂₀_rat * deg22 E₁₁_rat E₁₁_rat -
      deg22 E₂₀_rat E₁₁_rat * deg22 E₁₁_rat E₂₀_rat ≠ 0 := by
    dsimp only [deg22]
    rw [hpair_eq, hE₂₀, hE₁₁, hq11, hq12, hq21, hq22]
    have hα2 : 0 < D.α * D.α := mul_pos D.hα D.hα
    linarith
  have hD2 : SatisfiesStandardConjectureDAt K s 4 2 cl₂ := by
    intro z
    refine ⟨fun hcl0 ↦ ?_, fun hnum0 ↦ ?_⟩
    · apply (numericalCodimPairing_nondegenerate s 4 ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) h22).1
      intro ybar
      obtain ⟨y, rfl⟩ := mkNumericalCodim_surjective s 4 ((2 : ℕ) : ℤ) ybar
      have hc := hcompat₄ z y
      rw [hcl0, map_zero, LinearMap.zero_apply] at hc
      exact Rat.cast_eq_zero.mp hc.symm
    · exact two_dim_cohom_zero_of_pairing_zero hdim₄ cl₂ cl₂ P₄₄ deg22 hcompat₄
        E₂₀_rat E₁₁_rat E₂₀_rat E₁₁_rat hdet22 z
        (by dsimp only [deg22]; rw [hnum0, map_zero, LinearMap.zero_apply])
        (by dsimp only [deg22]; rw [hnum0, map_zero, LinearMap.zero_apply])
  exact ⟨hD2, standardConjectureI_hom_of_semidefiniteEquality_and_D K s 4 2
    (Nat.le_refl 4) L_rat cl₂ L_coh hsemi hD2⟩

/-- **Equal-Betti Finite-Cover Cohomological Isomorphism & `B` Transfer on Genuine `Scheme`s**:
When `g : W ⟶ W_base` is a finite morphism of positive degree (`trace_low ∘ pull_low = id`
on `CoeffCohomology K W_base i`, e.g. `g_1 : Z((f_1 × id)^* s_base) ⟶ Z(s_base)` of degree `d_1^3`)
and `finrank_K H^i(W, K) = finrank_K H^i(W_base, K)` (and similarly in complementary
degree `2d - i`), `cohomPullback K g i` is a `K`-linear isomorphism and transfers
`SatisfiesAdicHardLefschetzAt K W_base d i` directly to `SatisfiesAdicHardLefschetzAt K W d i`! -/
theorem adicHardLefschetz_of_equalBetti_finiteCover
    (K : Type) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {W W_base : Scheme.{u}} (g : W ⟶ W_base) {d i : ℕ} (hi : i ≤ d)
    [FiniteDimensional K (CoeffCohomology K W_base i)]
    [FiniteDimensional K (CoeffCohomology K W i)]
    [FiniteDimensional K (CoeffCohomology K W_base (2 * d - i))]
    [FiniteDimensional K (CoeffCohomology K W (2 * d - i))]
    (hdim_low : Module.finrank K (CoeffCohomology K W_base i) =
      Module.finrank K (CoeffCohomology K W i))
    (hdim_high : Module.finrank K (CoeffCohomology K W_base (2 * d - i)) =
      Module.finrank K (CoeffCohomology K W (2 * d - i)))
    (trace_low : CoeffCohomology K W i →ₗ[K] CoeffCohomology K W_base i)
    (htrace_low : trace_low.comp (cohomPullback K g i) = LinearMap.id)
    (trace_high : CoeffCohomology K W (2 * d - i) →ₗ[K] CoeffCohomology K W_base (2 * d - i))
    (htrace_high : trace_high.comp (cohomPullback K g (2 * d - i)) = LinearMap.id)
    (L_base : CoeffCohomology K W_base i →ₗ[K] CoeffCohomology K W_base (2 * d - i))
    (hB_base : SatisfiesAdicHardLefschetzAt K W_base d i hi L_base)
    (L_W : CoeffCohomology K W i →ₗ[K] CoeffCohomology K W (2 * d - i))
    (c : Kˣ)
    (hpull_L : L_W.comp (cohomPullback K g i) =
      (↑c⁻¹ : K) • ((cohomPullback K g (2 * d - i)).comp L_base)) :
    SatisfiesAdicHardLefschetzAt K W d i hi L_W := by
  have hinj_low : Function.Injective (cohomPullback K g i) :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun htrace_low x)
  have hinj_high : Function.Injective (cohomPullback K g (2 * d - i)) :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun htrace_high x)
  let e_low : CoeffCohomology K W_base i ≃ₗ[K] CoeffCohomology K W i :=
    (cohomPullback K g i).linearEquivOfInjective hinj_low hdim_low
  let e_high : CoeffCohomology K W_base (2 * d - i) ≃ₗ[K] CoeffCohomology K W (2 * d - i) :=
    (cohomPullback K g (2 * d - i)).linearEquivOfInjective hinj_high hdim_high
  let e_L_base : CoeffCohomology K W_base i ≃ₗ[K] CoeffCohomology K W_base (2 * d - i) :=
    LinearEquiv.ofBijective L_base hB_base
  let Φ_base : CoeffCohomology K W_base (2 * d - i) →ₗ[K] CoeffCohomology K W_base i :=
    e_L_base.symm.toLinearMap
  have hleft_base : Φ_base.comp L_base = LinearMap.id := by
    ext x
    exact e_L_base.symm_apply_apply x
  have hright_base : L_base.comp Φ_base = LinearMap.id := by
    ext y
    exact e_L_base.apply_symm_apply y
  let Φ_W : CoeffCohomology K W (2 * d - i) →ₗ[K] CoeffCohomology K W i :=
    (c : K) • ((cohomPullback K g i).comp (Φ_base.comp e_high.symm.toLinearMap))
  have hhigh_sec : (cohomPullback K g (2 * d - i)).comp e_high.symm.toLinearMap = LinearMap.id := by
    ext y
    exact e_high.apply_symm_apply y
  have hlow_sec : (cohomPullback K g i).comp e_low.symm.toLinearMap = LinearMap.id := by
    ext x
    exact e_low.apply_symm_apply x
  have hsec_intertwine :
      e_high.symm.toLinearMap.comp L_W = (↑c⁻¹ : K) • (L_base.comp e_low.symm.toLinearMap) := by
    ext x
    apply hinj_high
    have hx := DFunLike.congr_fun hpull_L (e_low.symm x)
    have hl : cohomPullback K g i (e_low.symm x) = x := e_low.apply_symm_apply x
    have hh : cohomPullback K g (2 * d - i) (e_high.symm (L_W x)) = L_W x :=
      e_high.apply_symm_apply (L_W x)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul] at hx ⊢
    rw [hl] at hx
    rw [hh, hx]
  have hleft_W : Φ_W.comp L_W = LinearMap.id :=
    linear_transfer_left_inv (cohomPullback K g i) L_base Φ_base hleft_base L_W c
      e_low.symm.toLinearMap e_high.symm.toLinearMap hlow_sec hsec_intertwine
  have hright_W : L_W.comp Φ_W = LinearMap.id :=
    linear_transfer_right_inv (cohomPullback K g i) (cohomPullback K g (2 * d - i))
      L_base Φ_base hright_base L_W c e_high.symm.toLinearMap hhigh_sec hpull_L
  exact adicHardLefschetz_of_inverseWitness K hi ⟨Φ_W, hleft_W, hright_W⟩

end FourfoldRouteBAndConicBundle

end TwoDimCohomologyAndRouteBUnconditionalPositivity

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
