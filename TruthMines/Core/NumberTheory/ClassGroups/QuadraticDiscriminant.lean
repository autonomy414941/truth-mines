module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Integral basis, field discriminant, and class-group surjection counts for imaginary quadratic fields

For every negative squarefree integer `d < 0`, this module defines the imaginary quadratic number
field `ImagQuadField d = QuadraticAlgebra ℚ (d : ℚ) 0`, its absolute field discriminant
`imagQuadAbsDiscr d`, the finite set `imagQuadRadicands X` of negative squarefree radicands with
`|disc(ℚ(√d))| ≤ X`, and class-group surjection counting primitives (`surjCount`,
`imagQuadClassSurjCount`, `imagQuadSurjMoment`).

It computes the explicit `ℤ`-basis of the ring of integers `𝓞 (ℚ(√d))` and proves the exact
fundamental-discriminant formula

* `NumberField.discr (ImagQuadField d) = if d % 4 = 1 then d else 4 * d`,
* `imagQuadAbsDiscr d = if d % 4 = 1 then d.natAbs else 4 * d.natAbs`,
* `d ∈ imagQuadRadicands X ↔ d < 0 ∧ Squarefree d ∧ imagQuadAbsDiscr d ≤ X`,
* `0 < (imagQuadRadicands X).card` for all `X ≥ 3`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.ClassGroups

/-! ### Imaginary quadratic fields and surjection counting -/

/-- The quadratic `ℚ`-algebra `ℚ(√d) = QuadraticAlgebra ℚ (d : ℚ) 0` attached to an integer
radicand `d`. -/
abbrev ImagQuadField (d : ℤ) : Type :=
  QuadraticAlgebra ℚ (d : ℚ) 0

/-- For `d < 0`, `X^2 - d` has no rational roots, equipping `ImagQuadField d` with its canonical
Mathlib `Field` structure. -/
theorem imagQuadField_fact {d : ℤ} (hd : d < 0) :
    Fact (∀ r : ℚ, r ^ 2 ≠ (d : ℚ) + 0 * r) :=
  ⟨fun r hr => by
    have hsq : (0 : ℚ) ≤ r ^ 2 := sq_nonneg r
    have hneg : (d : ℚ) < 0 := Int.cast_lt_zero.mpr hd
    linarith⟩

/-- Canonical `NumberField` structure on `ImagQuadField d` for `d < 0`. -/
theorem imagQuadField_numberField {d : ℤ} (hd : d < 0) :
    let _ := imagQuadField_fact hd
    NumberField (ImagQuadField d) := by
  let _ := imagQuadField_fact hd
  exact
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.of_basis (QuadraticAlgebra.basis (d : ℚ) (0 : ℚ)) }

/-- Absolute field discriminant `|disc(ℚ(√d))|` of `ImagQuadField d` for `d < 0`, defined via
Mathlib's canonical `NumberField.discr` (and `0` for `d ≥ 0`). -/
noncomputable def imagQuadAbsDiscr (d : ℤ) : ℕ :=
  if hd : d < 0 then
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    (NumberField.discr (ImagQuadField d)).natAbs
  else 0

open scoped Classical in
/-- Negative squarefree radicands `d < 0` whose imaginary quadratic field `ℚ(√d)` has absolute
field discriminant `|disc(ℚ(√d))| ≤ X`. Since `|d| ≤ |disc(ℚ(√d))|` for all squarefree `d < 0`,
every such radicand lies in `[-X, -1]`. -/
noncomputable def imagQuadRadicands (X : ℕ) : Finset ℤ :=
  (Finset.Icc (-(X : ℤ)) (-1)).filter fun d => Squarefree d ∧ imagQuadAbsDiscr d ≤ X

/-- Number of surjective group homomorphisms `A →* H`. -/
noncomputable def surjCount (A H : Type*) [Group A] [Group H] : ℕ :=
  Nat.card {f : A →* H // Function.Surjective f}

/-- Equivalence of surjective homomorphism types induced by group isomorphisms `A₁ ≃* A₂` and
`H₁ ≃* H₂`. -/
def surjEquivOfMulEquiv {A₁ A₂ H₁ H₂ : Type*} [Group A₁] [Group A₂] [Group H₁] [Group H₂]
    (eA : A₁ ≃* A₂) (eH : H₁ ≃* H₂) :
    {f : A₁ →* H₁ // Function.Surjective f} ≃ {g : A₂ →* H₂ // Function.Surjective g} where
  toFun f :=
    ⟨eH.toMonoidHom.comp (f.1.comp eA.symm.toMonoidHom),
      eH.surjective.comp (f.2.comp eA.symm.surjective)⟩
  invFun g :=
    ⟨eH.symm.toMonoidHom.comp (g.1.comp eA.toMonoidHom),
      eH.symm.surjective.comp (g.2.comp eA.surjective)⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    simp
  right_inv g := by
    apply Subtype.ext
    ext x
    simp

/-- `surjCount` is invariant under group isomorphisms in both arguments. -/
theorem surjCount_congr {A₁ A₂ H₁ H₂ : Type*} [Group A₁] [Group A₂] [Group H₁] [Group H₂]
    (eA : A₁ ≃* A₂) (eH : H₁ ≃* H₂) :
    surjCount A₁ H₁ = surjCount A₂ H₂ :=
  Nat.card_congr (surjEquivOfMulEquiv eA eH)

/-- Homomorphisms `A →* H` with image equal to `L ≤ H` correspond bijectively to surjective
homomorphisms `A →* L`. -/
def rangeFiberEquivSurj (A H : Type*) [Group A] [Group H] (L : Subgroup H) :
    {f : A →* H // f.range = L} ≃ {g : A →* L // Function.Surjective g} where
  toFun
    | ⟨f, hf⟩ =>
      ⟨f.codRestrict L (fun a => by rw [← hf]; exact ⟨a, rfl⟩),
        fun ⟨y, hy⟩ => by
          rw [← hf] at hy
          obtain ⟨a, rfl⟩ := hy
          exact ⟨a, Subtype.ext rfl⟩⟩
  invFun g :=
    ⟨L.subtype.comp g.1, by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact (g.1 a).2
      · intro hy
        obtain ⟨a, ha⟩ := g.2 ⟨y, hy⟩
        exact ⟨a, congrArg Subtype.val ha⟩⟩
  left_inv
    | ⟨_, _⟩ => Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv g := Subtype.ext (MonoidHom.ext fun _ => Subtype.ext rfl)

/-- Subgroup-lattice decomposition `|Hom(A, H)| = ∑_{L ≤ H} |Surj(A, L)|`. -/
theorem card_hom_eq_sum_subgroup_surjCount (A H : Type*) [Group A] [Group H]
    [Fintype A] [Fintype H] :
    Nat.card (A →* H) = ∑ L : Subgroup H, surjCount A L := by
  classical
  have _ : Finite (A →* H) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let _ : Fintype (A →* H) := Fintype.ofFinite (A →* H)
  let _ : ∀ L : Subgroup H, Fintype {f : A →* H // f.range = L} := fun _ => Subtype.fintype _
  have heq1 : Nat.card (A →* H) =
      Nat.card (Σ L : Subgroup H, {f : A →* H // f.range = L}) :=
    Nat.card_congr (Equiv.sigmaFiberEquiv MonoidHom.range).symm
  rw [heq1, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (rangeFiberEquivSurj A H L)

/-- Number of surjective group homomorphisms `Cl(𝓞_{ℚ(√d)}) →* H` for `d < 0` (and `0` for
`d ≥ 0`). -/
noncomputable def imagQuadClassSurjCount (H : Type) [CommGroup H] (d : ℤ) : ℕ :=
  if hd : d < 0 then
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    surjCount (ClassGroup (NumberField.RingOfIntegers (ImagQuadField d))) H
  else 0

/-- Empirical average number of surjective homomorphisms `Cl(𝓞_{ℚ(√d)}) →* H` across negative
squarefree radicands `d` with `|disc(ℚ(√d))| ≤ X`. -/
noncomputable def imagQuadSurjMoment (H : Type) [CommGroup H] (X : ℕ) : ℝ :=
  (∑ d ∈ imagQuadRadicands X, (imagQuadClassSurjCount H d : ℝ)) /
    ((imagQuadRadicands X).card : ℝ)

/-! ### Galois conjugation, integral basis, and exact discriminant -/

open scoped Matrix

/-- Galois conjugation `a + b√d ↦ a - b√d` on `ImagQuadField d` as a `ℚ`-algebra homomorphism. -/
def imagQuadConj (d : ℤ) : ImagQuadField d →ₐ[ℚ] ImagQuadField d where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := by
    ext
    · rfl
    · change -(0 : ℚ) = 0; ring
  map_mul' x y := by
    ext
    · simp
    · simp; ring
  map_zero' := by
    ext
    · rfl
    · change -(0 : ℚ) = 0; ring
  map_add' x y := by
    ext
    · simp
    · simp; ring
  commutes' r := by
    ext
    · rfl
    · change -(0 : ℚ) = 0; ring

@[simp] theorem imagQuadConj_re (d : ℤ) (x : ImagQuadField d) :
    (imagQuadConj d x).re = x.re := rfl

@[simp] theorem imagQuadConj_im (d : ℤ) (x : ImagQuadField d) :
    (imagQuadConj d x).im = -x.im := rfl

@[simp] theorem imagQuad_algebraMap_re (d : ℤ) (r : ℚ) :
    (algebraMap ℚ (ImagQuadField d) r).re = r := by
  change (QuadraticAlgebra.C r : ImagQuadField d).re = r
  rfl

@[simp] theorem imagQuad_algebraMap_im (d : ℤ) (r : ℚ) :
    (algebraMap ℚ (ImagQuadField d) r).im = 0 := by
  change (QuadraticAlgebra.C r : ImagQuadField d).im = 0
  rfl

@[simp] theorem imagQuad_intCast_re (d : ℤ) (m : ℤ) :
    ((m : ImagQuadField d)).re = (m : ℚ) := by
  rw [← map_intCast (algebraMap ℚ (ImagQuadField d)) m]
  rfl

@[simp] theorem imagQuad_intCast_im (d : ℤ) (m : ℤ) :
    ((m : ImagQuadField d)).im = 0 := by
  rw [← map_intCast (algebraMap ℚ (ImagQuadField d)) m]
  rfl

/-- Any `x ∈ ImagQuadField d` satisfying `x^2 - A x + B = 0` with `A, B ∈ ℤ` is integral over
`ℤ`. -/
private theorem isIntegral_of_quad_int {d : ℤ} (x : ImagQuadField d) (A B : ℤ)
    (hx : x ^ 2 - (A : ImagQuadField d) * x + (B : ImagQuadField d) = 0) :
    IsIntegral ℤ x := by
  refine ⟨(Polynomial.X : Polynomial ℤ) ^ 2 +
    (-(A : Polynomial ℤ) * Polynomial.X + (B : Polynomial ℤ)), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [← Polynomial.C_eq_intCast, ← Polynomial.C_neg]
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (-A)) (by decide)
    · rw [← Polynomial.C_eq_intCast]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  · change Polynomial.aeval x ((Polynomial.X : Polynomial ℤ) ^ 2 +
      (-(A : Polynomial ℤ) * Polynomial.X + (B : Polynomial ℤ))) = 0
    simp only [map_add, map_pow, map_mul, map_neg, map_intCast, Polynomial.aeval_X]
    linear_combination hx

/-- If `d` is squarefree and `(d : ℚ) * q ^ 2 = m` for some integer `m`, then `q` is an integer. -/
private theorem int_of_squarefree_mul_sq_eq_int {d m : ℤ} (hsf : Squarefree d) {q : ℚ}
    (hq : (d : ℚ) * q ^ 2 = (m : ℚ)) : ∃ s : ℤ, (s : ℚ) = q := by
  let a : ℤ := q.num
  let b : ℕ := q.den
  have hqb : q * (b : ℚ) = (a : ℚ) := Rat.mul_den_eq_num q
  have heqQ : (d : ℚ) * (a : ℚ) ^ 2 = (m : ℚ) * (b : ℚ) ^ 2 := by
    calc (d : ℚ) * (a : ℚ) ^ 2
        = ((d : ℚ) * q ^ 2) * (b : ℚ) ^ 2 := by rw [← hqb]; ring
      _ = (m : ℚ) * (b : ℚ) ^ 2 := by rw [hq]
  have heqZ : d * a ^ 2 = m * (b : ℤ) ^ 2 := by exact_mod_cast heqQ
  have hb1 : b = 1 := by
    by_contra hb_ne
    let p : ℕ := b.minFac
    have hp : p.Prime := Nat.minFac_prime hb_ne
    have hpb : p ∣ b := Nat.minFac_dvd b
    have hcop_ab : Nat.Coprime a.natAbs b := q.reduced
    have hcop_pa : Nat.Coprime p a.natAbs :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hpa =>
        hp.not_dvd_one (hcop_ab ▸ Nat.dvd_gcd hpa hpb)
    have hcop_sq_nat : Nat.Coprime (p ^ 2) (a.natAbs ^ 2) :=
      (hcop_pa.pow_left 2).pow_right 2
    have hcop_Z : IsCoprime ((p : ℤ) ^ 2) (a ^ 2) := by
      have hc : IsCoprime ((p ^ 2 : ℕ) : ℤ) ((a.natAbs ^ 2 : ℕ) : ℤ) :=
        hcop_sq_nat.isCoprime
      have ha_sq : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by
        push_cast
        exact sq_abs a
      rw [ha_sq] at hc
      simpa using hc
    have hp_dvd_bZ : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hpb
    have hp2_dvd_rhs : (p : ℤ) ^ 2 ∣ d * a ^ 2 := by
      rw [heqZ]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp_dvd_bZ 2) m
    have hp2_dvd_d : (p : ℤ) * (p : ℤ) ∣ d := by
      have hdvd : (p : ℤ) ^ 2 ∣ a ^ 2 * d := by simpa [mul_comm] using hp2_dvd_rhs
      simpa [sq] using hcop_Z.dvd_of_dvd_mul_left hdvd
    have hunit : IsUnit (p : ℤ) := hsf (p : ℤ) hp2_dvd_d
    have hp1 : p = 1 := by
      rcases Int.isUnit_iff.mp hunit with h | h <;> omega
    exact hp.ne_one hp1
  refine ⟨a, ?_⟩
  have h1 : (b : ℚ) = 1 := by simp [hb1]
  rw [h1, mul_one] at hqb
  exact hqb.symm

/-- A squarefree integer is not divisible by `4`. -/
private theorem emod_four_ne_zero_of_squarefree {d : ℤ} (hsf : Squarefree d) : d % 4 ≠ 0 := by
  intro h0
  have hdvd4 : (2 : ℤ) * 2 ∣ d := by
    have : (4 : ℤ) ∣ d := Int.dvd_of_emod_eq_zero h0
    simpa using this
  have hunit : IsUnit (2 : ℤ) := hsf 2 hdvd4
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

/-- Parity analysis of `t^2 - d * s^2 = 4 * n` for squarefree `d`. -/
private theorem parity_of_quad_norm_eq {d t s n : ℤ} (hsf : Squarefree d)
    (heq : t ^ 2 - d * s ^ 2 = 4 * n) :
    if d % 4 = 1 then ∃ u : ℤ, t = 2 * u + s else ∃ u v : ℤ, t = 2 * u ∧ s = 2 * v := by
  have hd0 : d % 4 ≠ 0 := emod_four_ne_zero_of_squarefree hsf
  have hd_decomp : d = 4 * (d / 4) + d % 4 := by omega
  let r := d % 4
  have hr_bounds : 0 ≤ r ∧ r < 4 :=
    ⟨Int.emod_nonneg d (by norm_num), Int.emod_lt_of_pos d (by norm_num)⟩
  split_ifs with hd1
  · rcases Int.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      rcases Int.even_or_odd s with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact ⟨k - l, by omega⟩
    · exfalso
      have hk2 : t = 2 * k := by omega
      have hmod : (2 * k) ^ 2 - (4 * (d / 4) + 1) * (2 * l + 1) ^ 2 = 4 * n := by
        calc (2 * k) ^ 2 - (4 * (d / 4) + 1) * (2 * l + 1) ^ 2
            = t ^ 2 - d * s ^ 2 := by rw [← hk2, ← hl, ← hd1, ← hd_decomp]
          _ = 4 * n := heq
      have : 4 * (k ^ 2 - (d / 4) * (4 * l ^ 2 + 4 * l + 1) - l ^ 2 - l - n) = 1 := by linarith
      omega
    · exfalso
      have hl2 : s = 2 * l := by omega
      have hmod : (2 * k + 1) ^ 2 - (4 * (d / 4) + 1) * (2 * l) ^ 2 = 4 * n := by
        calc (2 * k + 1) ^ 2 - (4 * (d / 4) + 1) * (2 * l) ^ 2
            = t ^ 2 - d * s ^ 2 := by rw [← hk, ← hl2, ← hd1, ← hd_decomp]
          _ = 4 * n := heq
      have : 4 * (k ^ 2 + k - (4 * (d / 4) + 1) * l ^ 2 - n) = -1 := by linarith
      omega
    · exact ⟨k - l, by omega⟩
  · have hr23 : r = 2 ∨ r = 3 := by
      change d % 4 ≠ 0 at hd0
      change d % 4 ≠ 1 at hd1
      omega
    rcases Int.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      rcases Int.even_or_odd s with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact ⟨k, l, by omega, by omega⟩
    · exfalso
      have hk2 : t = 2 * k := by omega
      have hmod : (2 * k) ^ 2 - (4 * (d / 4) + r) * (2 * l + 1) ^ 2 = 4 * n := by
        calc (2 * k) ^ 2 - (4 * (d / 4) + r) * (2 * l + 1) ^ 2
            = t ^ 2 - d * s ^ 2 := by dsimp [r]; rw [← hk2, ← hl, ← hd_decomp]
          _ = 4 * n := heq
      rcases hr23 with hr | hr <;> rw [hr] at hmod
      · have : 4 * (k ^ 2 - (d / 4) * (4 * l ^ 2 + 4 * l + 1) - 2 * l ^ 2 - 2 * l - n) = 2 := by
          linarith
        omega
      · have : 4 * (k ^ 2 - (d / 4) * (4 * l ^ 2 + 4 * l + 1) - 3 * l ^ 2 - 3 * l - n) = 3 := by
          linarith
        omega
    · exfalso
      have hl2 : s = 2 * l := by omega
      have hmod : (2 * k + 1) ^ 2 - (4 * (d / 4) + r) * (2 * l) ^ 2 = 4 * n := by
        calc (2 * k + 1) ^ 2 - (4 * (d / 4) + r) * (2 * l) ^ 2
            = t ^ 2 - d * s ^ 2 := by dsimp [r]; rw [← hk, ← hl2, ← hd_decomp]
          _ = 4 * n := heq
      have : 4 * (k ^ 2 + k - (4 * (d / 4) + r) * l ^ 2 - n) = -1 := by linarith
      omega
    · exfalso
      have hmod : (2 * k + 1) ^ 2 - (4 * (d / 4) + r) * (2 * l + 1) ^ 2 = 4 * n := by
        calc (2 * k + 1) ^ 2 - (4 * (d / 4) + r) * (2 * l + 1) ^ 2
            = t ^ 2 - d * s ^ 2 := by dsimp [r]; rw [← hk, ← hl, ← hd_decomp]
          _ = 4 * n := heq
      rcases hr23 with hr | hr <;> rw [hr] at hmod
      · have : 4 * (k ^ 2 + k - (d / 4) * (4 * l ^ 2 + 4 * l + 1) - 2 * l ^ 2 - 2 * l - n) = 1 := by
          linarith
        omega
      · have : 4 * (k ^ 2 + k - (d / 4) * (4 * l ^ 2 + 4 * l + 1) - 3 * l ^ 2 - 3 * l - n) = 2 := by
          linarith
        omega

/-- Every algebraic integer in `𝓞 (ImagQuadField d)` has half-integer `(t, s)` trace/imaginary
coordinates satisfying `t^2 - d * s^2 = 4 * n`. -/
private theorem half_int_coords_of_isIntegral {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {x : ImagQuadField d} (hx : IsIntegral ℤ x) :
    ∃ t s n : ℤ,
      (t : ℚ) = 2 * x.re ∧
      (s : ℚ) = 2 * x.im ∧
      t ^ 2 - d * s ^ 2 = 4 * n := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  obtain ⟨z, hz⟩ :=
    (IsIntegralClosure.isIntegral_iff
      (A := NumberField.RingOfIntegers (ImagQuadField d))
      (R := ℤ) (B := ImagQuadField d)).mp hx
  have hzbar_int : IsIntegral ℤ (imagQuadConj d x) := IsIntegral.map (imagQuadConj d) hx
  obtain ⟨zbar, hzbar⟩ :=
    (IsIntegralClosure.isIntegral_iff
      (A := NumberField.RingOfIntegers (ImagQuadField d))
      (R := ℤ) (B := ImagQuadField d)).mp hzbar_int
  have hcoe_eq : ∀ w : NumberField.RingOfIntegers (ImagQuadField d),
      algebraMap (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d) w =
        (w : ImagQuadField d) := fun _ => rfl
  have hz' : (z : ImagQuadField d) = x := by simpa [hcoe_eq] using hz
  have hzbar' : (zbar : ImagQuadField d) = imagQuadConj d x := by simpa [hcoe_eq] using hzbar
  have hsum_int : IsIntegral ℤ (algebraMap ℚ (ImagQuadField d) (2 * x.re)) := by
    have h1 : IsIntegral ℤ ((z + zbar : NumberField.RingOfIntegers (ImagQuadField d)) :
        ImagQuadField d) :=
      (IsIntegralClosure.isIntegral_iff
        (A := NumberField.RingOfIntegers (ImagQuadField d))
        (R := ℤ) (B := ImagQuadField d)).mpr ⟨z + zbar, rfl⟩
    have heq : ((z + zbar : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) =
        algebraMap ℚ (ImagQuadField d) (2 * x.re) := by
      change (z : ImagQuadField d) + (zbar : ImagQuadField d) = _
      rw [hz', hzbar']
      ext
      · simp only [QuadraticAlgebra.re_add, imagQuadConj_re, imagQuad_algebraMap_re]; ring
      · simp only [QuadraticAlgebra.im_add, imagQuadConj_im, imagQuad_algebraMap_im]; ring
    rwa [← heq]
  have hprod_int : IsIntegral ℤ (algebraMap ℚ (ImagQuadField d) (x.re ^ 2 - (d : ℚ) * x.im ^ 2)) := by
    have h1 : IsIntegral ℤ ((z * zbar : NumberField.RingOfIntegers (ImagQuadField d)) :
        ImagQuadField d) :=
      (IsIntegralClosure.isIntegral_iff
        (A := NumberField.RingOfIntegers (ImagQuadField d))
        (R := ℤ) (B := ImagQuadField d)).mpr ⟨z * zbar, rfl⟩
    have heq : ((z * zbar : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) =
        algebraMap ℚ (ImagQuadField d) (x.re ^ 2 - (d : ℚ) * x.im ^ 2) := by
      change (z : ImagQuadField d) * (zbar : ImagQuadField d) = _
      rw [hz', hzbar']
      ext
      · simp only [QuadraticAlgebra.re_mul, imagQuadConj_re, imagQuadConj_im,
          imagQuad_algebraMap_re]
        ring
      · simp only [QuadraticAlgebra.im_mul, imagQuadConj_re, imagQuadConj_im,
          imagQuad_algebraMap_im]
        ring
    rwa [← heq]
  obtain ⟨t, ht⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp
    ((isIntegral_algebraMap_iff (A := ℚ) (B := ImagQuadField d)).mp hsum_int)
  obtain ⟨n, hn⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp
    ((isIntegral_algebraMap_iff (A := ℚ) (B := ImagQuadField d)).mp hprod_int)
  have ht' : (t : ℚ) = 2 * x.re := by simpa using ht
  have hn' : (n : ℚ) = x.re ^ 2 - (d : ℚ) * x.im ^ 2 := by simpa using hn
  have hsqQ : (d : ℚ) * (2 * x.im) ^ 2 = ((t ^ 2 - 4 * n : ℤ) : ℚ) := by
    push_cast
    rw [ht', hn']
    ring
  obtain ⟨s, hs⟩ := int_of_squarefree_mul_sq_eq_int hsf hsqQ
  have hrelQ : ((t ^ 2 - d * s ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
    push_cast
    rw [ht', hs, hn']
    ring
  exact ⟨t, s, n, ht', hs, by exact_mod_cast hrelQ⟩

/-- The canonical second generator `ω_d ∈ ImagQuadField d` of `𝓞 (ℚ(√d))`:
`(1 + √d) / 2` when `d ≡ 1 (mod 4)`, and `√d` otherwise. -/
def imagQuadGenVal (d : ℤ) : ImagQuadField d :=
  if d % 4 = 1 then ⟨1 / 2, 1 / 2⟩ else ⟨0, 1⟩

private theorem imagQuadGenVal_isIntegral {d : ℤ} :
    IsIntegral ℤ (imagQuadGenVal d) := by
  unfold imagQuadGenVal
  split_ifs with hd1
  · let m : ℤ := (1 - d) / 4
    have hm : 4 * m = 1 - d := by
      dsimp [m]
      have hdvd : (4 : ℤ) ∣ 1 - d := by
        have : (1 - d) % 4 = 0 := by omega
        exact Int.dvd_of_emod_eq_zero this
      exact Int.mul_ediv_cancel' hdvd
    have hmQ : (m : ℚ) = (1 - (d : ℚ)) / 4 := by
      have : (4 : ℚ) * (m : ℚ) = 1 - (d : ℚ) := by exact_mod_cast hm
      linarith
    refine isIntegral_of_quad_int ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩ 1 m ?_
    ext
    · simp only [sq, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero, imagQuad_intCast_re, imagQuad_intCast_im]
      rw [hmQ]
      ring
    · simp only [sq, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.im_zero, imagQuad_intCast_re, imagQuad_intCast_im]
      ring
  · refine isIntegral_of_quad_int ⟨(0 : ℚ), (1 : ℚ)⟩ 0 (-d) ?_
    ext
    · simp only [sq, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero, imagQuad_intCast_re, imagQuad_intCast_im]
      push_cast; ring
    · simp only [sq, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.im_zero, imagQuad_intCast_re, imagQuad_intCast_im]
      ring

/-- General discriminant formula `4 p + q^2` for any rank-2 `ℤ`-basis `![1, ω]` satisfying
`ω^2 = p • 1 + q • ω`. -/
private theorem discr_of_one_omega_basis {K : Type} [Field K] [NumberField K]
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers K))
    (hb0 : b 0 = 1) {p q : ℤ} (hsq : b 1 ^ 2 = p • b 0 + q • b 1) :
    NumberField.discr K = 4 * p + q ^ 2 := by
  rw [← NumberField.discr_eq_discr K b, Algebra.discr_def]
  let M := Algebra.traceMatrix ℤ b
  change M.det = 4 * p + q ^ 2
  rw [Matrix.det_fin_two]
  have htr_b0 : Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 0) = 2 := by
    rw [Algebra.trace_eq_matrix_trace b]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul]
    have h00 : b 0 * b 0 = b 0 := by rw [hb0, one_mul]
    have h01 : b 0 * b 1 = b 1 := by rw [hb0, one_mul]
    rw [h00, h01, b.repr_self, b.repr_self]
    simp
  have htr_b1 : Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 1) = q := by
    rw [Algebra.trace_eq_matrix_trace b]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul]
    have h10 : b 1 * b 0 = b 1 := by rw [hb0, mul_one]
    have h11 : b 1 * b 1 = p • b 0 + q • b 1 := by simpa [sq] using hsq
    rw [h10, h11, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    simp
  have hM00 : M 0 0 = 2 := by
    change Algebra.trace ℤ _ (b 0 * b 0) = 2
    rw [hb0, one_mul, ← hb0, htr_b0]
  have hM01 : M 0 1 = q := by
    change Algebra.trace ℤ _ (b 0 * b 1) = q
    rw [hb0, one_mul, htr_b1]
  have hM10 : M 1 0 = q := by
    change Algebra.trace ℤ _ (b 1 * b 0) = q
    rw [hb0, mul_one, htr_b1]
  have hM11 : M 1 1 = 2 * p + q ^ 2 := by
    change Algebra.trace ℤ _ (b 1 * b 1) = 2 * p + q ^ 2
    rw [← sq, hsq, map_add, map_smul, map_smul, htr_b0, htr_b1]
    simp only [smul_eq_mul]
    ring
  rw [hM00, hM01, hM10, hM11]
  ring

/-- Existence of the explicit `ℤ`-basis `![1, ω_d]` of `𝓞 (ImagQuadField d)` for negative
squarefree `d < 0`. -/
theorem exists_imagQuadIntBasis {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    ∃ b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers (ImagQuadField d)),
      b 0 = 1 ∧ ((b 1 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) =
        imagQuadGenVal d := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  obtain ⟨ω, hω_alg⟩ := (IsIntegralClosure.isIntegral_iff
    (A := NumberField.RingOfIntegers (ImagQuadField d))
    (R := ℤ) (B := ImagQuadField d)).mp (imagQuadGenVal_isIntegral (d := d))
  have hω : (ω : ImagQuadField d) = imagQuadGenVal d := hω_alg
  let v : Fin 2 → NumberField.RingOfIntegers (ImagQuadField d) := ![1, ω]
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hcF : (c 0 : ImagQuadField d) * 1 + (c 1 : ImagQuadField d) * imagQuadGenVal d = 0 := by
      have h1 := congrArg (fun w : NumberField.RingOfIntegers (ImagQuadField d) =>
        (w : ImagQuadField d)) hc
      simpa [zsmul_eq_mul, hω] using h1
    have him := congrArg QuadraticAlgebra.im hcF
    have hre := congrArg QuadraticAlgebra.re hcF
    unfold imagQuadGenVal at him hre
    split_ifs at him hre with hd1
    · simp only [mul_one, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, imagQuad_intCast_re, imagQuad_intCast_im] at him hre
      have hc1 : c 1 = 0 := by
        have : (c 1 : ℚ) = 0 := by linarith
        exact_mod_cast this
      have hc0 : c 0 = 0 := by
        have : (c 0 : ℚ) = 0 := by
          have h1Q : (c 1 : ℚ) = 0 := by exact_mod_cast hc1
          linarith
        exact_mod_cast this
      intro i; fin_cases i <;> simp [hc0, hc1]
    · simp only [mul_one, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, imagQuad_intCast_re, imagQuad_intCast_im] at him hre
      have hc1 : c 1 = 0 := by
        have : (c 1 : ℚ) = 0 := by linarith
        exact_mod_cast this
      have hc0 : c 0 = 0 := by
        have : (c 0 : ℚ) = 0 := by linarith
        exact_mod_cast this
      intro i; fin_cases i <;> simp [hc0, hc1]
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro z _
    have hz_int : IsIntegral ℤ (z : ImagQuadField d) :=
      (IsIntegralClosure.isIntegral_iff
        (A := NumberField.RingOfIntegers (ImagQuadField d))
        (R := ℤ) (B := ImagQuadField d)).mpr ⟨z, rfl⟩
    obtain ⟨t, s, n, ht, hs, hrel⟩ := half_int_coords_of_isIntegral hd hsf hz_int
    have hpar := parity_of_quad_norm_eq hsf hrel
    by_cases hd1 : d % 4 = 1
    · simp only [hd1, ↓reduceIte] at hpar
      obtain ⟨u, hu⟩ := hpar
      have hz_eq : z = u • v 0 + s • v 1 := by
        apply Subtype.ext
        change (z : ImagQuadField d) =
          (u • (1 : NumberField.RingOfIntegers (ImagQuadField d)) + s • ω :
            NumberField.RingOfIntegers (ImagQuadField d))
        push_cast
        simp only [zsmul_eq_mul, mul_one, hω, imagQuadGenVal, hd1, ↓reduceIte]
        ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
            imagQuad_intCast_re, imagQuad_intCast_im]
          have huQ : (t : ℚ) = 2 * (u : ℚ) + (s : ℚ) := by exact_mod_cast hu
          linarith
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
            imagQuad_intCast_re, imagQuad_intCast_im]
          linarith
      rw [hz_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · simp only [hd1, ↓reduceIte] at hpar
      obtain ⟨u, w, hu, hw⟩ := hpar
      have hz_eq : z = u • v 0 + w • v 1 := by
        apply Subtype.ext
        change (z : ImagQuadField d) =
          (u • (1 : NumberField.RingOfIntegers (ImagQuadField d)) + w • ω :
            NumberField.RingOfIntegers (ImagQuadField d))
        push_cast
        simp only [zsmul_eq_mul, mul_one, hω, imagQuadGenVal, hd1, ↓reduceIte]
        ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
            imagQuad_intCast_re, imagQuad_intCast_im]
          have huQ : (t : ℚ) = 2 * (u : ℚ) := by exact_mod_cast hu
          linarith
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
            imagQuad_intCast_re, imagQuad_intCast_im]
          have hwQ : (s : ℚ) = 2 * (w : ℚ) := by exact_mod_cast hw
          linarith
      rw [hz_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  refine ⟨Module.Basis.mk hli hspan, ?_, ?_⟩
  · simp [v]
  · simp [v, hω]

/-- Exact field discriminant of `ImagQuadField d = ℚ(√d)` for negative squarefree `d < 0`:
`d` when `d ≡ 1 (mod 4)`, and `4 * d` otherwise. -/
theorem discr_imagQuadField {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    NumberField.discr (ImagQuadField d) = if d % 4 = 1 then d else 4 * d := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  obtain ⟨b, hb0, hb1⟩ := exists_imagQuadIntBasis hd hsf
  by_cases hd1 : d % 4 = 1
  · simp only [hd1, ↓reduceIte]
    let p : ℤ := (d - 1) / 4
    have hp4 : 4 * p = d - 1 := by
      dsimp [p]
      have hdvd : (4 : ℤ) ∣ d - 1 := Int.dvd_of_emod_eq_zero (by omega)
      exact Int.mul_ediv_cancel' hdvd
    have hsq : b 1 ^ 2 = p • b 0 + (1 : ℤ) • b 1 := by
      rw [sq, zsmul_eq_mul, zsmul_eq_mul]
      apply Subtype.ext
      change ((b 1 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) *
          ((b 1 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) =
        (p : ImagQuadField d) *
          ((b 0 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) +
        (1 : ImagQuadField d) *
          ((b 1 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d)
      rw [hb0, hb1]
      change imagQuadGenVal d * imagQuadGenVal d =
        (p : ImagQuadField d) * (1 : ImagQuadField d) + (1 : ImagQuadField d) * imagQuadGenVal d
      unfold imagQuadGenVal
      simp only [hd1, ↓reduceIte, mul_one, one_mul]
      have hpQ : (p : ℚ) = ((d : ℚ) - 1) / 4 := by
        have : (4 : ℚ) * (p : ℚ) = (d : ℚ) - 1 := by exact_mod_cast hp4
        linarith
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, imagQuad_intCast_re]
        rw [hpQ]; ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, imagQuad_intCast_im]
        ring
    rw [discr_of_one_omega_basis b hb0 hsq]
    omega
  · simp only [hd1, ↓reduceIte]
    have hsq : b 1 ^ 2 = d • b 0 + (0 : ℤ) • b 1 := by
      rw [sq, zsmul_eq_mul, zsmul_eq_mul]
      apply Subtype.ext
      change ((b 1 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) *
          ((b 1 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) =
        (d : ImagQuadField d) *
          ((b 0 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) +
        (0 : ImagQuadField d) *
          ((b 1 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d)
      rw [hb0, hb1]
      change imagQuadGenVal d * imagQuadGenVal d =
        (d : ImagQuadField d) * (1 : ImagQuadField d) + (0 : ImagQuadField d) * imagQuadGenVal d
      unfold imagQuadGenVal
      simp only [hd1, ↓reduceIte, mul_one, zero_mul, add_zero]
      ext
      · simp only [QuadraticAlgebra.re_mul, imagQuad_intCast_re]
        ring
      · simp only [QuadraticAlgebra.im_mul, imagQuad_intCast_im]
        ring
    rw [discr_of_one_omega_basis b hb0 hsq]
    ring

/-- Explicit formula for `imagQuadAbsDiscr d = |disc(ℚ(√d))|` for negative squarefree `d < 0`. -/
theorem imagQuadAbsDiscr_eq {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    imagQuadAbsDiscr d = if d % 4 = 1 then d.natAbs else 4 * d.natAbs := by
  unfold imagQuadAbsDiscr
  simp only [hd, ↓reduceDIte]
  rw [discr_imagQuadField hd hsf]
  split_ifs with hd1
  · rfl
  · rw [Int.natAbs_mul]; rfl

/-- For negative squarefree `d < 0`, `|d| ≤ |disc(ℚ(√d))|`. -/
theorem natAbs_le_imagQuadAbsDiscr {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    d.natAbs ≤ imagQuadAbsDiscr d := by
  rw [imagQuadAbsDiscr_eq hd hsf]
  split_ifs <;> omega

/-- Every imaginary quadratic field (`d < 0` squarefree) has `|disc(ℚ(√d))| ≥ 3`. -/
theorem three_le_imagQuadAbsDiscr {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    3 ≤ imagQuadAbsDiscr d := by
  rw [imagQuadAbsDiscr_eq hd hsf]
  by_cases hd3 : d ≤ -3
  · have h3 : 3 ≤ d.natAbs := by omega
    split_ifs <;> omega
  · have hd12 : d = -1 ∨ d = -2 := by omega
    rcases hd12 with rfl | rfl <;> decide

/-- Exact membership characterization for `imagQuadRadicands X`, showing the cutoff `[-X, -1]`
loses no radicands. -/
theorem mem_imagQuadRadicands_iff (X : ℕ) (d : ℤ) :
    d ∈ imagQuadRadicands X ↔ d < 0 ∧ Squarefree d ∧ imagQuadAbsDiscr d ≤ X := by
  classical
  unfold imagQuadRadicands
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hd_hi⟩, hsf, hdisc⟩
    exact ⟨by omega, hsf, hdisc⟩
  · rintro ⟨hd, hsf, hdisc⟩
    have habs : d.natAbs ≤ X := (natAbs_le_imagQuadAbsDiscr hd hsf).trans hdisc
    exact ⟨⟨by omega, by omega⟩, hsf, hdisc⟩

/-- `-3` is squarefree and has field discriminant `-3` (`|disc(ℚ(√-3))| = 3`). -/
theorem squarefree_neg_three : Squarefree (-3 : ℤ) := fun x hx =>
  (Nat.prime_iff_prime_int.mp Nat.prime_three).squarefree x (dvd_neg.mp hx)

/-- `-3 ∈ imagQuadRadicands X` for all `X ≥ 3`. -/
theorem neg_three_mem_imagQuadRadicands {X : ℕ} (hX : 3 ≤ X) :
    (-3 : ℤ) ∈ imagQuadRadicands X := by
  rw [mem_imagQuadRadicands_iff]
  have hd : (-3 : ℤ) < 0 := by decide
  refine ⟨hd, squarefree_neg_three, ?_⟩
  rw [imagQuadAbsDiscr_eq hd squarefree_neg_three]
  have hmod : (-3 : ℤ) % 4 = 1 := by decide
  simp only [hmod, ↓reduceIte]
  omega

/-- For all `X ≥ 3`, `imagQuadRadicands X` has strictly positive cardinality. -/
theorem imagQuadRadicands_card_pos {X : ℕ} (hX : 3 ≤ X) :
    0 < (imagQuadRadicands X).card :=
  Finset.card_pos.mpr ⟨-3, neg_three_mem_imagQuadRadicands hX⟩

end TruthMines.Core.NumberTheory.ClassGroups
