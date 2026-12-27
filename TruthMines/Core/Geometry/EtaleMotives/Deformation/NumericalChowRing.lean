/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RationalChowRing
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Algebra.Basic

/-! # Numerical equivalence as a two-sided ideal and the numerical Chow `ℚ`-algebra

Proves that numerical equivalence on a smooth proper scheme `s : X ⟶ Spec k`
is a two-sided graded ideal under the genuine Fulton diagonal Gysin product,
descends the product and degree pairing to `NumericalChowGroup`, and equips
`NumericalChowRing s d := ⨁ i : ℤ, NumericalCodimGroup s d i` with its
canonical `CommRing` and `Algebra ℚ` structures together with the top-degree
linear functional `numericalRingDeg : NumericalChowRing s d →ₗ[ℚ] ℚ`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]

/-- Complementary degree pairing directly on `NumericalChowGroup s d p` and
`NumericalChowGroup s d q` whenever `p + q = d`, avoiding dependent transports
between `d - (d - p)` and `p`. -/
def numericalPairing (p q : ℤ) (h : p + q = d) :
    NumericalChowGroup s d p →ₗ[ℚ] NumericalChowGroup s d q →ₗ[ℚ] ℚ :=
  (rationalIntersectionDegree s d p q h).liftQ₂ _ _
    (by
      obtain rfl : q = (d : ℤ) - p := by omega
      exact le_rfl)
    (by
      obtain rfl : p = (d : ℤ) - q := by omega
      have htr : (rationalIntersectionDegree s d ((d : ℤ) - q) q h).flip =
          rationalIntersectionDegree s d q ((d : ℤ) - q) (by omega) := by
        apply LinearMap.ext
        intro a
        apply LinearMap.ext
        intro b
        exact rationalIntersectionDegree_comm s d ((d : ℤ) - q) q h (by omega) b a
      rw [htr])

@[simp] theorem numericalPairing_mk (p q : ℤ) (h : p + q = d)
    (a : RationalChowGroup (.ofField s) p) (b : RationalChowGroup (.ofField s) q) :
    numericalPairing s d p q h (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      rationalIntersectionDegree s d p q h a b := rfl

theorem numericalPairing_comm (p q : ℤ) (h : p + q = d) (h' : q + p = d)
    (a : NumericalChowGroup s d p) (b : NumericalChowGroup s d q) :
    numericalPairing s d p q h a b = numericalPairing s d q p h' b a := by
  induction a using Submodule.Quotient.induction_on with
  | _ a =>
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
      exact rationalIntersectionDegree_comm s d p q h h' a b

theorem numericalPairing_nondegenerate (p q : ℤ) (h : p + q = d) :
    (∀ a, (∀ b, numericalPairing s d p q h a b = 0) → a = 0) ∧
    (∀ b, (∀ a, numericalPairing s d p q h a b = 0) → b = 0) := by
  constructor
  · intro a ha
    obtain rfl : q = (d : ℤ) - p := by omega
    induction a using Submodule.Quotient.induction_on with
    | _ a =>
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
      apply LinearMap.ext
      intro b
      have hb := ha (Submodule.Quotient.mk b)
      rw [numericalPairing_mk] at hb
      exact hb
  · intro b hb
    obtain rfl : p = (d : ℤ) - q := by omega
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
      apply LinearMap.ext
      intro a
      have ha := hb (Submodule.Quotient.mk a)
      rw [numericalPairing_mk] at ha
      exact (rationalIntersectionDegree_comm s d q ((d : ℤ) - q) (by omega) h b a).trans ha

/-- Rational intersection composed with the numerical quotient projection in degree `r`. -/
def rationalToNumericalMul (p q r : ℤ) (h : p + q = r + d) :
    RationalChowGroup (.ofField s) p →ₗ[ℚ]
      RationalChowGroup (.ofField s) q →ₗ[ℚ] NumericalChowGroup s d r where
  toFun x := (Submodule.mkQ _).comp (rationalIntersectionHom s d p q r h x)
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

theorem ker_le_rationalToNumericalMul_left (p q r : ℤ) (h : p + q = r + d) :
    LinearMap.ker (rationalIntersectionDegree s d p ((d : ℤ) - p) (by omega)) ≤
      LinearMap.ker (rationalToNumericalMul s d p q r h) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  apply LinearMap.ext
  intro y
  change Submodule.Quotient.mk (rationalIntersectionHom s d p q r h x y) =
    (0 : NumericalChowGroup s d r)
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  apply LinearMap.ext
  intro z
  have hassoc := rationalIntersectionDegree_assoc s d p q ((d : ℤ) - r) r ((d : ℤ) - p)
    h (by omega) (by omega) (by omega) x y z
  change rationalIntersectionDegree s d r ((d : ℤ) - r) _ (rationalIntersectionHom s d p q r h x y) z = 0
  rw [hassoc]
  exact DFunLike.congr_fun hx _

theorem ker_le_rationalToNumericalMul_right (p q r : ℤ) (h : p + q = r + d) :
    LinearMap.ker (rationalIntersectionDegree s d q ((d : ℤ) - q) (by omega)) ≤
      LinearMap.ker (rationalToNumericalMul s d p q r h).flip := by
  intro y hy
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro x
  have hcomm : (rationalToNumericalMul s d p q r h).flip y x =
      rationalToNumericalMul s d q p r (by omega) y x := by
    change Submodule.Quotient.mk (rationalIntersectionHom s d p q r h x y) =
      Submodule.Quotient.mk (rationalIntersectionHom s d q p r (by omega) y x)
    rw [rationalIntersectionHom_comm s d p q r h (by omega) x y]
  rw [hcomm]
  have hz := ker_le_rationalToNumericalMul_left s d q p r (by omega) hy
  rw [LinearMap.mem_ker] at hz
  exact DFunLike.congr_fun hz x

/-- The descended Fulton diagonal intersection product on `NumericalChowGroup`. -/
def numericalIntersectionHom (p q r : ℤ) (h : p + q = r + d) :
    NumericalChowGroup s d p →ₗ[ℚ]
      NumericalChowGroup s d q →ₗ[ℚ] NumericalChowGroup s d r :=
  (rationalToNumericalMul s d p q r h).liftQ₂ _ _
    (ker_le_rationalToNumericalMul_left s d p q r h)
    (ker_le_rationalToNumericalMul_right s d p q r h)

@[simp] theorem numericalIntersectionHom_mk (p q r : ℤ) (h : p + q = r + d)
    (x : RationalChowGroup (.ofField s) p) (y : RationalChowGroup (.ofField s) q) :
    numericalIntersectionHom s d p q r h (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (rationalIntersectionHom s d p q r h x y) := rfl

theorem numericalIntersectionHom_comm (p q r : ℤ) (h : p + q = r + d) (h' : q + p = r + d)
    (x : NumericalChowGroup s d p) (y : NumericalChowGroup s d q) :
    numericalIntersectionHom s d p q r h x y = numericalIntersectionHom s d q p r h' y x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      rw [numericalIntersectionHom_mk, numericalIntersectionHom_mk,
          rationalIntersectionHom_comm s d p q r h h' x y]

theorem numericalIntersectionHom_assoc (p q r i j m : ℤ)
    (hpq : p + q = i + d) (hqr : q + r = j + d) (hA : i + r = m + d) (hB : p + j = m + d)
    (x : NumericalChowGroup s d p) (y : NumericalChowGroup s d q) (z : NumericalChowGroup s d r) :
    numericalIntersectionHom s d i r m hA (numericalIntersectionHom s d p q i hpq x y) z =
      numericalIntersectionHom s d p j m hB x (numericalIntersectionHom s d q r j hqr y z) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      induction z using Submodule.Quotient.induction_on with
      | _ z =>
        rw [numericalIntersectionHom_mk, numericalIntersectionHom_mk,
            numericalIntersectionHom_mk, numericalIntersectionHom_mk,
            rationalIntersectionHom_assoc s d p q r i j m hpq hqr hA hB x y z]

/-- The fundamental class in `NumericalChowGroup s d j` (`j = d`). -/
def numericalFundamentalAt (j : ℤ) (ej : j = d) : NumericalChowGroup s d j :=
  Submodule.Quotient.mk (rationalFundamentalAt s d j ej)

theorem numericalIntersectionHom_left_unit (p j : ℤ) (ej : j = d) (h : j + p = p + d)
    (x : NumericalChowGroup s d p) :
    numericalIntersectionHom s d j p p h (numericalFundamentalAt s d j ej) x = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    rw [numericalFundamentalAt, numericalIntersectionHom_mk,
        rationalIntersectionHom_left_unit s d p j ej h x]

/-- Trace associativity on `NumericalChowGroup`: `⟨x · y, z⟩_num = ⟨x, y · z⟩_num`. -/
theorem numericalPairing_assoc (p q r i j : ℤ)
    (hpq : p + q = i + d) (hqr : q + r = j + d) (hir : i + r = d) (hpj : p + j = d)
    (x : NumericalChowGroup s d p) (y : NumericalChowGroup s d q) (z : NumericalChowGroup s d r) :
    numericalPairing s d i r hir (numericalIntersectionHom s d p q i hpq x y) z =
      numericalPairing s d p j hpj x (numericalIntersectionHom s d q r j hqr y z) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      induction z using Submodule.Quotient.induction_on with
      | _ z =>
        exact rationalIntersectionDegree_assoc s d p q r i j hpq hqr hir hpj x y z

/-- Codimension-indexed numerical Chow group `N^i(X)_ℚ := N_{d - i}(X)_ℚ`. -/
def NumericalCodimGroup (i : ℤ) := NumericalChowGroup s d ((d : ℤ) - i)

instance (i : ℤ) : AddCommGroup (NumericalCodimGroup s d i) :=
  inferInstanceAs (AddCommGroup (NumericalChowGroup s d ((d : ℤ) - i)))

instance (i : ℤ) : Module ℚ (NumericalCodimGroup s d i) :=
  inferInstanceAs (Module ℚ (NumericalChowGroup s d ((d : ℤ) - i)))

/-- Canonical quotient map `CH^i(X)_ℚ →ₗ[ℚ] N^i(X)_ℚ`. -/
def mkNumericalCodim (i : ℤ) : RationalCodimGroup s d i →ₗ[ℚ] NumericalCodimGroup s d i :=
  Submodule.mkQ _

theorem mkNumericalCodim_surjective (i : ℤ) : Function.Surjective (mkNumericalCodim s d i) :=
  Submodule.mkQ_surjective _

/-- Codimension-graded multiplication on `NumericalCodimGroup`. -/
def numericalCodimMul (i j l : ℤ) (hl : l = i + j)
    (x : NumericalCodimGroup s d i) (y : NumericalCodimGroup s d j) : NumericalCodimGroup s d l :=
  numericalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - l) (by omega) x y

/-- The fundamental class `[X]_num` in codimension `0`. -/
def numericalCodimOne : NumericalCodimGroup s d 0 :=
  numericalFundamentalAt s d ((d : ℤ) - 0) (sub_zero _)

theorem numericalCodimMul_comm (i j l : ℤ) (hl : l = i + j) (hl' : l = j + i)
    (x : NumericalCodimGroup s d i) (y : NumericalCodimGroup s d j) :
    numericalCodimMul s d i j l hl x y = numericalCodimMul s d j i l hl' y x :=
  numericalIntersectionHom_comm s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - l) _ (by omega) x y

theorem numericalCodimMul_assoc (i j m ij jm l : ℤ)
    (hij : ij = i + j) (hjm : jm = j + m) (hA : l = ij + m) (hB : l = i + jm)
    (x : NumericalCodimGroup s d i) (y : NumericalCodimGroup s d j) (z : NumericalCodimGroup s d m) :
    numericalCodimMul s d ij m l hA (numericalCodimMul s d i j ij hij x y) z =
      numericalCodimMul s d i jm l hB x (numericalCodimMul s d j m jm hjm y z) :=
  numericalIntersectionHom_assoc s d
    ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - m)
    ((d : ℤ) - ij) ((d : ℤ) - jm) ((d : ℤ) - l)
    _ (by omega) _ (by omega) x y z

theorem numericalCodimMul_left_unit (i : ℤ) (x : NumericalCodimGroup s d i) :
    numericalCodimMul s d 0 i i (zero_add i).symm (numericalCodimOne s d) x = x :=
  numericalIntersectionHom_left_unit s d ((d : ℤ) - i) ((d : ℤ) - 0) (sub_zero _) _ x

theorem numericalCodimMul_right_unit (i : ℤ) (x : NumericalCodimGroup s d i) :
    numericalCodimMul s d i 0 i (add_zero i).symm x (numericalCodimOne s d) = x :=
  (numericalCodimMul_comm s d i 0 i (add_zero i).symm (zero_add i).symm x
    (numericalCodimOne s d)).trans (numericalCodimMul_left_unit s d i x)

/-- Codimension-indexed complementary numerical degree pairing `N^i(X)_ℚ × N^j(X)_ℚ → ℚ`
for `i + j = d`. -/
def numericalCodimPairing (i j : ℤ) (hij : i + j = d) :
    NumericalCodimGroup s d i →ₗ[ℚ] NumericalCodimGroup s d j →ₗ[ℚ] ℚ :=
  numericalPairing s d ((d : ℤ) - i) ((d : ℤ) - j) (by omega)

theorem numericalCodimPairing_comm (i j : ℤ) (hij : i + j = d) (hji : j + i = d)
    (x : NumericalCodimGroup s d i) (y : NumericalCodimGroup s d j) :
    numericalCodimPairing s d i j hij x y = numericalCodimPairing s d j i hji y x :=
  numericalPairing_comm s d ((d : ℤ) - i) ((d : ℤ) - j) _ (by omega) x y

theorem numericalCodimPairing_nondegenerate (i j : ℤ) (hij : i + j = d) :
    (∀ x, (∀ y, numericalCodimPairing s d i j hij x y = 0) → x = 0) ∧
    (∀ y, (∀ x, numericalCodimPairing s d i j hij x y = 0) → y = 0) :=
  numericalPairing_nondegenerate s d ((d : ℤ) - i) ((d : ℤ) - j) (by omega)

theorem numericalCodimPairing_assoc (i j m ij jm : ℤ)
    (hij : ij = i + j) (hjm : jm = j + m) (hijm : ij + m = d) (hijm' : i + jm = d)
    (x : NumericalCodimGroup s d i) (y : NumericalCodimGroup s d j) (z : NumericalCodimGroup s d m) :
    numericalCodimPairing s d ij m hijm (numericalCodimMul s d i j ij hij x y) z =
      numericalCodimPairing s d i jm hijm' x (numericalCodimMul s d j m jm hjm y z) :=
  numericalPairing_assoc s d
    ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - m) ((d : ℤ) - ij) ((d : ℤ) - jm)
    _ (by omega) _ (by omega) x y z

private theorem prop_irrel_eq₁ {α : Sort*} {P : Prop} (F : P → α) (p₁ p₂ : P) :
    F p₁ = F p₂ := rfl

private theorem numericalCodimMul_homogeneous (i j l : ℤ) (e : l = i + j)
    (x : NumericalCodimGroup s d i) (y : NumericalCodimGroup s d j) :
    GradedMonoid.mk (i + j) (numericalCodimMul s d i j (i + j) rfl x y) =
      GradedMonoid.mk l (numericalCodimMul s d i j l e x y) := by
  subst e
  exact prop_irrel_eq₁ (fun e' ↦ GradedMonoid.mk (i + j) (numericalCodimMul s d i j (i + j) e' x y))
    rfl rfl

instance : GradedMonoid.GOne (NumericalCodimGroup s d) := ⟨numericalCodimOne s d⟩
instance : GradedMonoid.GMul (NumericalCodimGroup s d) :=
  ⟨fun {i j} x y ↦ numericalCodimMul s d i j (i + j) rfl x y⟩

private theorem numerical_gmul_one_left (i : ℤ) (x : NumericalCodimGroup s d i) :
    GradedMonoid.mk (0 + i)
        (GradedMonoid.GMul.mul (GradedMonoid.GOne.one (A := NumericalCodimGroup s d)) x) =
      GradedMonoid.mk i x :=
  (numericalCodimMul_homogeneous s d 0 i i (zero_add i).symm _ x).trans
    (congrArg (GradedMonoid.mk i) (numericalCodimMul_left_unit s d i x))

private theorem numerical_gmul_comm (i j : ℤ)
    (x : NumericalCodimGroup s d i) (y : NumericalCodimGroup s d j) :
    GradedMonoid.mk (i + j) (GradedMonoid.GMul.mul x y) =
      GradedMonoid.mk (j + i) (GradedMonoid.GMul.mul y x) := by
  refine (congrArg (GradedMonoid.mk (i + j)) ?_).trans
    (numericalCodimMul_homogeneous s d j i (i + j) (add_comm _ _) y x).symm
  exact numericalCodimMul_comm s d i j (i + j) rfl (add_comm _ _) x y

instance numericalIntersectionGradedRing : DirectSum.GCommRing (NumericalCodimGroup s d) where
  one_mul := by
    rintro ⟨i, x⟩
    exact numerical_gmul_one_left s d i x
  mul_one := by
    rintro ⟨i, x⟩
    exact (numerical_gmul_comm s d i 0 x GradedMonoid.GOne.one).trans
      (numerical_gmul_one_left s d i x)
  mul_comm := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    exact numerical_gmul_comm s d i j x y
  mul_assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩
    refine (numericalCodimMul_homogeneous s d (i + j) l (i + (j + l)) (add_assoc ..).symm _ z).trans ?_
    apply congrArg (GradedMonoid.mk (i + (j + l)))
    exact numericalCodimMul_assoc s d i j l (i + j) (j + l) (i + (j + l)) rfl rfl (add_assoc ..).symm rfl x y z
  zero_mul {i j} y :=
    DFunLike.congr_fun
      (map_zero (numericalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega))) y
  mul_zero {i j} x :=
    map_zero (numericalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega) x)
  add_mul {i j} x y z :=
    DFunLike.congr_fun
      (map_add (numericalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega)) x y) z
  mul_add {i j} x y z :=
    map_add (numericalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega) x) y z
  natCast n := n • numericalCodimOne s d
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • numericalCodimOne s d
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- The numerical Chow ring `⨁ i : ℤ, N^i(X)_ℚ` of a smooth proper scheme. -/
abbrev NumericalChowRing := ⨁ i : ℤ, NumericalCodimGroup s d i

private theorem numericalCodimMul_smul_left (i j : ℤ) (c : ℚ)
    (a : NumericalCodimGroup s d i) (b : NumericalCodimGroup s d j) :
    numericalCodimMul s d i j (i + j) rfl (c • a) b =
      c • numericalCodimMul s d i j (i + j) rfl a b :=
  DFunLike.congr_fun
    (map_smul (numericalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega)) c a) b

theorem numericalChowRing_smul_mul_assoc (c : ℚ) (x y : NumericalChowRing s d) :
    (c • x) * y = c • (x * y) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [smul_zero, zero_mul]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [mul_zero, smul_zero]
    | of j b =>
      rw [← DirectSum.of_smul, DirectSum.of_mul_of, DirectSum.of_mul_of, ← DirectSum.of_smul]
      exact congrArg (DirectSum.of (NumericalCodimGroup s d) (i + j))
        (numericalCodimMul_smul_left s d i j c a b)
    | add y₁ y₂ hy₁ hy₂ => rw [mul_add, mul_add, smul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => rw [smul_add, add_mul, add_mul, smul_add, hx₁, hx₂]

theorem numericalChowRing_mul_smul_comm (c : ℚ) (x y : NumericalChowRing s d) :
    x * (c • y) = c • (x * y) := by
  rw [mul_comm, numericalChowRing_smul_mul_assoc, mul_comm]

/-- Canonical `ℚ`-algebra structure on `NumericalChowRing s d`. -/
instance numericalChowRingAlgebra : Algebra ℚ (NumericalChowRing s d) :=
  Algebra.ofModule (numericalChowRing_smul_mul_assoc s d) (numericalChowRing_mul_smul_comm s d)

theorem of_numericalCodimMul_eq (i j l : ℤ) (hl : l = i + j)
    (x : NumericalCodimGroup s d i) (y : NumericalCodimGroup s d j) :
    DirectSum.of (NumericalCodimGroup s d) (i + j) (numericalCodimMul s d i j (i + j) rfl x y) =
      DirectSum.of (NumericalCodimGroup s d) l (numericalCodimMul s d i j l hl x y) := by
  subst hl
  exact prop_irrel_eq₁
    (fun e' ↦ DirectSum.of (NumericalCodimGroup s d) (i + j) (numericalCodimMul s d i j (i + j) e' x y))
    rfl rfl

@[simp] theorem numericalCodim_component_of (i : ℤ) (x : NumericalCodimGroup s d i) :
    DirectSum.component ℚ ℤ (NumericalCodimGroup s d) i
      (DirectSum.of (NumericalCodimGroup s d) i x) = x :=
  DirectSum.of_eq_same i x

/-- Top-degree linear functional `N^*(X)_ℚ →ₗ[ℚ] ℚ` projecting onto codimension `d`
and evaluating the residue-field-weighted proper degree. -/
def numericalRingDeg : NumericalChowRing s d →ₗ[ℚ] ℚ :=
  ((numericalCodimPairing s d d 0 (by omega)).flip (numericalCodimOne s d)).comp
    (DirectSum.component ℚ ℤ (NumericalCodimGroup s d) d)

theorem numericalRingDeg_of_top (z : NumericalCodimGroup s d d) :
    numericalRingDeg s d (DirectSum.of (NumericalCodimGroup s d) d z) =
      numericalCodimPairing s d d 0 (by omega) z (numericalCodimOne s d) := by
  change numericalCodimPairing s d d 0 (by omega)
      (DirectSum.component ℚ ℤ (NumericalCodimGroup s d) d
        (DirectSum.of (NumericalCodimGroup s d) d z))
      (numericalCodimOne s d) = _
  rw [numericalCodim_component_of]

theorem numericalRingDeg_of_mul (i j : ℤ) (hij : i + j = d)
    (x : NumericalCodimGroup s d i) (y : NumericalCodimGroup s d j) :
    numericalRingDeg s d
        (DirectSum.of (NumericalCodimGroup s d) i x * DirectSum.of (NumericalCodimGroup s d) j y) =
      numericalCodimPairing s d i j hij x y := by
  rw [DirectSum.of_mul_of]
  change numericalRingDeg s d
      (DirectSum.of (NumericalCodimGroup s d) (i + j) (numericalCodimMul s d i j (i + j) rfl x y)) = _
  rw [of_numericalCodimMul_eq s d i j d hij.symm x y, numericalRingDeg_of_top]
  exact (numericalCodimPairing_assoc s d i j 0 d j hij.symm (add_zero j).symm (by omega) hij x y
    (numericalCodimOne s d)).trans
    (congrArg (numericalCodimPairing s d i j hij x) (numericalCodimMul_right_unit s d j y))

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
