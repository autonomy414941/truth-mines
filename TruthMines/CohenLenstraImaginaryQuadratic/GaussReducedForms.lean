module

public import Mathlib.Data.Nat.Find
public import TruthMines.CohenLenstraImaginaryQuadratic.RelationLattices

/-!
# Gauss reduced binary quadratic forms and ideal class-group bijection

For every negative squarefree integer `d < 0`, let `Δ = if d % 4 = 1 then d else 4 * d` be the
fundamental discriminant of `ℚ(√d)` (`discr_imagQuadField`). This module constructs the exact Gauss
bijection

`gaussReducedFormEquivClassGroup : GaussReducedForm d ≃ ClassGroup (𝓞 (ℚ(√d)))`

between reduced positive-definite binary quadratic forms `(a, b, c)` of discriminant
`b ^ 2 - 4 * a * c = Δ` (`0 < a ≤ c`, `-a < b ≤ a`, `a = c → 0 ≤ b`) and ideal classes of
`𝓞 (ℚ(√d))`, proves the height bound `3 * f.a ^ 2 ≤ imagQuadAbsDiscr d` and automatic primitivity,
and provides the explicit Gauss reduced-ideal cross-section `gaussClassSection` for
`RelationGeneratorData` and `InjRelationGeneratorData`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open scoped Classical nonZeroDivisors

/-! ### Section 1: Gauss reduced binary quadratic forms, height bounds, and minimum values -/

/-- Signed fundamental discriminant `disc(ℚ(√d)) = d` (if `d ≡ 1 (mod 4)`) or `4 d` (otherwise). -/
def imagQuadDiscr (d : ℤ) : ℤ :=
  if d % 4 = 1 then d else 4 * d

/-- For negative squarefree `d < 0`, `imagQuadDiscr d = -(imagQuadAbsDiscr d : ℤ)`. -/
theorem imagQuadDiscr_eq_neg_absDiscr {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    imagQuadDiscr d = -(imagQuadAbsDiscr d : ℤ) := by
  rw [imagQuadAbsDiscr_eq hd hsf]
  unfold imagQuadDiscr
  split_ifs with hd1 <;> omega

/-- A Gauss reduced positive-definite binary quadratic form `a x^2 + b x y + c y^2` of fundamental
discriminant `imagQuadDiscr d`. -/
structure GaussReducedForm (d : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  discr_eq : b ^ 2 - 4 * a * c = imagQuadDiscr d
  a_pos : 0 < a
  a_le_c : a ≤ c
  neg_a_lt_b : -a < b
  b_le_a : b ≤ a
  nonneg_b_of_a_eq_c : a = c → 0 ≤ b
deriving DecidableEq

@[ext] theorem GaussReducedForm.ext {d : ℤ} {f₁ f₂ : GaussReducedForm d}
    (ha : f₁.a = f₂.a) (hb : f₁.b = f₂.b) (hc : f₁.c = f₂.c) : f₁ = f₂ := by
  cases f₁; cases f₂; simp_all

/-- Evaluation `a x^2 + b x y + c y^2` of a binary quadratic form at `(x, y) ∈ ℤ²`. -/
def GaussReducedForm.eval {d : ℤ} (f : GaussReducedForm d) (x y : ℤ) : ℤ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

/-- Classical Gauss height bound: `3 a^2 ≤ |disc(ℚ(√d))|` for every reduced form `(a, b, c)`. -/
theorem GaussReducedForm.three_mul_a_sq_le {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (f : GaussReducedForm d) :
    3 * f.a ^ 2 ≤ (imagQuadAbsDiscr d : ℤ) := by
  have hdisc := f.discr_eq
  rw [imagQuadDiscr_eq_neg_absDiscr hd hsf] at hdisc
  have hb_sq : f.b ^ 2 ≤ f.a ^ 2 := by
    have h1 := f.neg_a_lt_b
    have h2 := f.b_le_a
    nlinarith
  have hac : f.a ^ 2 ≤ f.a * f.c := by
    have h1 := f.a_pos
    have h2 := f.a_le_c
    nlinarith
  linarith

/-- `GaussReducedForm d` is finite for every negative squarefree `d < 0`. -/
theorem gaussReducedForm_finite {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    Finite (GaussReducedForm d) := by
  let D : ℤ := (imagQuadAbsDiscr d : ℤ)
  have hD3 : (3 : ℤ) ≤ D := Nat.cast_le.mpr (three_le_imagQuadAbsDiscr hd hsf)
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc 1 D ×ˢ (Finset.Icc (-D) D ×ˢ Finset.Icc 1 (D ^ 2))
  let toBox : GaussReducedForm d → box := fun f =>
    ⟨(f.a, f.b, f.c), by
      have ha3 : 3 * f.a ^ 2 ≤ D := f.three_mul_a_sq_le hd hsf
      have ha1 : 1 ≤ f.a := f.a_pos
      have haD : f.a ≤ D := by nlinarith
      have hb1 : -D ≤ f.b := by have := f.neg_a_lt_b; linarith
      have hb2 : f.b ≤ D := by have := f.b_le_a; linarith
      have hc1 : 1 ≤ f.c := le_trans ha1 f.a_le_c
      have hdisc := f.discr_eq
      rw [imagQuadDiscr_eq_neg_absDiscr hd hsf] at hdisc
      have hc2 : f.c ≤ D ^ 2 := by
        have h4ac : 4 * f.a * f.c = D + f.b ^ 2 := by dsimp [D]; linarith
        have hb_sq : f.b ^ 2 ≤ f.a ^ 2 := by
          have := f.neg_a_lt_b; have := f.b_le_a; nlinarith
        have h4c_le : 4 * f.c ≤ 4 * f.a * f.c := by nlinarith
        nlinarith
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨ha1, haD⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩⟩
  refine Finite.of_injective toBox fun f₁ f₂ hEq => ?_
  have hval := congrArg Subtype.val hEq
  exact GaussReducedForm.ext (congrArg Prod.fst hval)
    (congrArg (fun p => p.2.1) hval) (congrArg (fun p => p.2.2) hval)

/-- Minimum value theorem for a Gauss reduced form: `f.a ≤ f.eval x y` for every `(x, y) ≠ (0, 0)`. -/
theorem GaussReducedForm.a_le_eval {d : ℤ} (f : GaussReducedForm d) {x y : ℤ}
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    f.a ≤ f.eval x y := by
  unfold GaussReducedForm.eval
  have ha := f.a_pos
  have hac := f.a_le_c
  have hb1 := f.neg_a_lt_b
  have hb2 := f.b_le_a
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (by decide)
    have hx2 : 1 ≤ x ^ 2 := by
      have : x ≤ -1 ∨ 1 ≤ x := by omega
      rcases this with h | h <;> nlinarith
    nlinarith
  · by_cases hx : x = 0
    · subst hx
      have hy2 : 1 ≤ y ^ 2 := by
        have : y ≤ -1 ∨ 1 ≤ y := by omega
        rcases this with h | h <;> nlinarith
      nlinarith
    · have hcases :
          (1 ≤ x ∧ 1 ≤ y) ∨ (x ≤ -1 ∧ y ≤ -1) ∨ (1 ≤ x ∧ y ≤ -1) ∨ (x ≤ -1 ∧ 1 ≤ y) := by
        omega
      rcases hcases with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
      · have hid : f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 - f.a =
            f.a * (x - y) ^ 2 + (f.a + f.b) * (x * y) + (f.c - f.a) * y ^ 2 +
              f.a * (x * y - 1) := by ring
        have hxy1 : 1 ≤ x * y := by nlinarith
        nlinarith
      · have hid : f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 - f.a =
            f.a * ((-x) - (-y)) ^ 2 + (f.a + f.b) * ((-x) * (-y)) + (f.c - f.a) * y ^ 2 +
              f.a * ((-x) * (-y) - 1) := by ring
        have hxy1 : 1 ≤ (-x) * (-y) := by nlinarith
        nlinarith
      · have hid : f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 - f.a =
            f.a * (x - (-y)) ^ 2 + (f.a - f.b) * (x * (-y)) + (f.c - f.a) * y ^ 2 +
              f.a * (x * (-y) - 1) := by ring
        have hxy1 : 1 ≤ x * (-y) := by nlinarith
        nlinarith
      · have hid : f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 - f.a =
            f.a * ((-x) - y) ^ 2 + (f.a - f.b) * ((-x) * y) + (f.c - f.a) * y ^ 2 +
              f.a * ((-x) * y - 1) := by ring
        have hxy1 : 1 ≤ (-x) * y := by nlinarith
        nlinarith

/-- Classification of vectors `(x, y) ∈ ℤ²` with `y ≠ 0` attaining the minimum `f.eval x y = f.a`:
necessarily `f.a = f.c`, and either `x = 0 ∧ (y = 1 ∨ y = -1)` or `f.b = f.a`. -/
theorem GaussReducedForm.eval_eq_a_of_y_ne_zero {d : ℤ} (f : GaussReducedForm d)
    {x y : ℤ} (hy : y ≠ 0) (heval : f.eval x y = f.a) :
    f.a = f.c ∧ ((x = 0 ∧ (y = 1 ∨ y = -1)) ∨ f.b = f.a) := by
  unfold GaussReducedForm.eval at heval
  have ha := f.a_pos
  have hac := f.a_le_c
  have hb1 := f.neg_a_lt_b
  have hb2 := f.b_le_a
  by_cases hx : x = 0
  · subst hx
    have hcy : f.c * y ^ 2 = f.a := by linarith
    have hy2 : 1 ≤ y ^ 2 := by
      have : y ≤ -1 ∨ 1 ≤ y := by omega
      rcases this with h | h <;> nlinarith
    have hac_eq : f.a = f.c := by nlinarith
    have hy1 : y ^ 2 = 1 := by nlinarith
    exact ⟨hac_eq, Or.inl ⟨rfl, sq_eq_one_iff.mp hy1⟩⟩
  · have hcases :
        (1 ≤ x ∧ 1 ≤ y) ∨ (x ≤ -1 ∧ y ≤ -1) ∨ (1 ≤ x ∧ y ≤ -1) ∨ (x ≤ -1 ∧ 1 ≤ y) := by
      omega
    rcases hcases with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
    · exfalso
      have hid : f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 - f.a =
          f.a * (x - y) ^ 2 + (f.a + f.b) * (x * y) + (f.c - f.a) * y ^ 2 +
            f.a * (x * y - 1) := by ring
      have hxy1 : 1 ≤ x * y := by nlinarith
      nlinarith
    · exfalso
      have hid : f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 - f.a =
          f.a * ((-x) - (-y)) ^ 2 + (f.a + f.b) * ((-x) * (-y)) + (f.c - f.a) * y ^ 2 +
            f.a * ((-x) * (-y) - 1) := by ring
      have hxy1 : 1 ≤ (-x) * (-y) := by nlinarith
      nlinarith
    · have hid : f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 - f.a =
          f.a * (x - (-y)) ^ 2 + (f.a - f.b) * (x * (-y)) + (f.c - f.a) * y ^ 2 +
            f.a * (x * (-y) - 1) := by ring
      have hxy1 : 1 ≤ x * (-y) := by nlinarith
      have hy2 : 1 ≤ y ^ 2 := by nlinarith
      exact ⟨by nlinarith, Or.inr (by nlinarith)⟩
    · have hid : f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 - f.a =
          f.a * ((-x) - y) ^ 2 + (f.a - f.b) * ((-x) * y) + (f.c - f.a) * y ^ 2 +
            f.a * ((-x) * y - 1) := by ring
      have hxy1 : 1 ≤ (-x) * y := by nlinarith
      have hy2 : 1 ≤ y ^ 2 := by nlinarith
      exact ⟨by nlinarith, Or.inr (by nlinarith)⟩

/-! ### Section 2: Ideal associated to a binary quadratic form and injectivity of Gauss's map -/

/-- Canonical field value `(b + √Δ) / 2 ∈ ℚ(√d)` attached to the middle coefficient `b`. -/
def gaussThetaVal (d b : ℤ) : ImagQuadField d :=
  if d % 4 = 1 then ⟨(b : ℚ) / 2, 1 / 2⟩ else ⟨(b : ℚ) / 2, 1⟩

/-- Integer shift `k` such that `(b + √Δ) / 2 = k + ω_d` whenever `b^2 ≡ Δ (mod 4)`. -/
def gaussThetaShift (d b : ℤ) : ℤ :=
  if d % 4 = 1 then (b - 1) / 2 else b / 2

/-- Whenever `b ^ 2 - 4 * a * c = imagQuadDiscr d`, `gaussThetaVal d b` equals
`gaussThetaShift d b + imagQuadGenVal d`. -/
private theorem gaussThetaVal_eq_shift_add_gen {d a b c : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    gaussThetaVal d b = (gaussThetaShift d b : ImagQuadField d) + imagQuadGenVal d := by
  unfold gaussThetaVal gaussThetaShift imagQuadGenVal imagQuadDiscr at *
  by_cases hd1 : d % 4 = 1
  · simp only [hd1, ↓reduceIte] at hdisc ⊢
    have hodd : (b - 1) % 2 = 0 := by
      have h4 : b ^ 2 % 4 = 1 := by
        rw [show b ^ 2 = d + 4 * (a * c) by linarith]; omega
      have h2 : b % 2 = 1 ∨ b % 2 = 0 := by omega
      rcases h2 with h | h
      · omega
      · exfalso
        obtain ⟨m, rfl⟩ : 2 ∣ b := Int.dvd_of_emod_eq_zero h
        have : (2 * m) ^ 2 % 4 = 0 := by
          rw [show (2 * m) ^ 2 = 4 * m ^ 2 by ring]; omega
        omega
    have hk : 2 * ((b - 1) / 2) = b - 1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hodd)
    have hkQ : (((b - 1) / 2 : ℤ) : ℚ) = ((b : ℚ) - 1) / 2 := by
      have : (2 : ℚ) * (((b - 1) / 2 : ℤ) : ℚ) = (b : ℚ) - 1 := by exact_mod_cast hk
      linarith
    ext
    · simp only [QuadraticAlgebra.re_add, imagQuad_intCast_re]; rw [hkQ]; ring
    · simp only [QuadraticAlgebra.im_add, imagQuad_intCast_im]; ring
  · simp only [hd1, ↓reduceIte] at hdisc ⊢
    have heven : b % 2 = 0 := by
      have h4 : b ^ 2 % 4 = 0 := by
        rw [show b ^ 2 = 4 * (d + a * c) by linarith]; omega
      have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases h2 with h | h
      · exact h
      · exfalso
        have hodd_sq : b ^ 2 % 4 = 1 := by
          have hk : b = 2 * (b / 2) + 1 := by omega
          have hb2 : b ^ 2 = 4 * ((b / 2) ^ 2 + (b / 2)) + 1 := by
            linear_combination (b + 2 * (b / 2) + 1) * hk
          omega
        omega
    have hk : 2 * (b / 2) = b := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero heven)
    have hkQ : ((b / 2 : ℤ) : ℚ) = (b : ℚ) / 2 := by
      have : (2 : ℚ) * ((b / 2 : ℤ) : ℚ) = (b : ℚ) := by exact_mod_cast hk
      linarith
    ext
    · simp only [QuadraticAlgebra.re_add, imagQuad_intCast_re]; rw [hkQ]; ring
    · simp only [QuadraticAlgebra.im_add, imagQuad_intCast_im]; ring

/-- Quadratic equation `(gaussThetaVal d b)^2 = b * gaussThetaVal d b - a * c` when
`b^2 - 4 a c = imagQuadDiscr d`. -/
private theorem gaussThetaVal_mul_self {d a b c : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    gaussThetaVal d b * gaussThetaVal d b =
      (b : ImagQuadField d) * gaussThetaVal d b - ((a * c : ℤ) : ImagQuadField d) := by
  unfold gaussThetaVal imagQuadDiscr at *
  split_ifs at hdisc ⊢ with hd1
  · have hdQ : (d : ℚ) = (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) := by exact_mod_cast hdisc.symm
    ext
    · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, imagQuad_intCast_re,
        imagQuad_intCast_im, Int.cast_mul]
      rw [hdQ]; ring
    · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, imagQuad_intCast_re,
        imagQuad_intCast_im, Int.cast_mul]
      ring
  · have hdQ : 4 * (d : ℚ) = (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) := by exact_mod_cast hdisc.symm
    ext
    · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, imagQuad_intCast_re,
        imagQuad_intCast_im, Int.cast_mul]
      linarith
    · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, imagQuad_intCast_re,
        imagQuad_intCast_im, Int.cast_mul]
      ring

/-- Product `(b + √Δ)/2 * (-((-b + √Δ)/2)) = a * c` when `b^2 - 4 a c = imagQuadDiscr d`. -/
private theorem gaussThetaVal_mul_neg_neg {d a b c : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    gaussThetaVal d b * (-gaussThetaVal d (-b)) = ((a * c : ℤ) : ImagQuadField d) := by
  unfold gaussThetaVal imagQuadDiscr at *
  split_ifs at hdisc ⊢ with hd1
  · have hdQ : (d : ℚ) = (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) := by exact_mod_cast hdisc.symm
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        imagQuad_intCast_re, imagQuad_intCast_im, Int.cast_neg, Int.cast_mul]
      linarith
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        imagQuad_intCast_re, imagQuad_intCast_im, Int.cast_neg, Int.cast_mul]
      ring
  · have hdQ : 4 * (d : ℚ) = (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) := by exact_mod_cast hdisc.symm
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        imagQuad_intCast_re, imagQuad_intCast_im, Int.cast_neg, Int.cast_mul]
      linarith
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        imagQuad_intCast_re, imagQuad_intCast_im, Int.cast_neg, Int.cast_mul]
      ring

/-- Canonical algebraic integer `θ_d(b) = gaussThetaShift d b + ω_d ∈ 𝓞 (ℚ(√d))`. -/
noncomputable def gaussThetaInt {d : ℤ} (hd : d < 0) (hsf : Squarefree d) (b : ℤ) :
    letI := imagQuadField_fact hd
    NumberField.RingOfIntegers (ImagQuadField d) :=
  letI := imagQuadField_fact hd
  letI := imagQuadField_numberField hd
  (gaussThetaShift d b) • (exists_imagQuadIntBasis hd hsf).choose 0 +
    (exists_imagQuadIntBasis hd hsf).choose 1

private theorem coe_gaussThetaInt {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    ((gaussThetaInt hd hsf b : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) =
      gaussThetaVal d b := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  have hspec := (exists_imagQuadIntBasis hd hsf).choose_spec
  rw [gaussThetaVal_eq_shift_add_gen hdisc]
  unfold gaussThetaInt
  rw [zsmul_eq_mul, hspec.1, mul_one]
  change ((gaussThetaShift d b : ℤ) : ImagQuadField d) +
    (((exists_imagQuadIntBasis hd hsf).choose 1 :
      NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) = _
  rw [hspec.2]

private theorem algebraCast_gaussThetaInt {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    (Algebra.cast (gaussThetaInt hd hsf b) : ImagQuadField d) = gaussThetaVal d b :=
  coe_gaussThetaInt hd hsf hdisc

/-- The integral ideal `Ideal.span {a, θ_d(b)} ⊆ 𝓞 (ℚ(√d))` attached to any triple `(a, b, c)` of
discriminant `imagQuadDiscr d`. -/
noncomputable def quadFormRawIdeal {d : ℤ} (hd : d < 0) (hsf : Squarefree d) (a b : ℤ) :
    letI := imagQuadField_fact hd
    Ideal (NumberField.RingOfIntegers (ImagQuadField d)) :=
  letI := imagQuadField_fact hd
  Ideal.span {(a : NumberField.RingOfIntegers (ImagQuadField d)), gaussThetaInt hd hsf b}

/-- Explicit `ℤ`-module membership characterization for `quadFormRawIdeal`: when
`b^2 - 4 a c = imagQuadDiscr d`, `z ∈ Ideal.span {a, θ_d(b)} ↔ ∃ x y : ℤ, z = x • a + y • θ_d(b)`. -/
theorem mem_quadFormRawIdeal_iff {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    ∀ z : NumberField.RingOfIntegers (ImagQuadField d),
      z ∈ quadFormRawIdeal hd hsf a b ↔
        ∃ x y : ℤ,
          z = x • (a : NumberField.RingOfIntegers (ImagQuadField d)) + y • gaussThetaInt hd hsf b := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  let θ : R := gaussThetaInt hd hsf b
  have hθ_coe : (θ : ImagQuadField d) = gaussThetaVal d b := coe_gaussThetaInt hd hsf hdisc
  have hθ_alg : (Algebra.cast θ : ImagQuadField d) = gaussThetaVal d b := hθ_coe
  have hθ_sq : θ * θ = (-c) • (a : R) + b • θ := by
    apply IsFractionRing.injective R (ImagQuadField d)
    rw [zsmul_eq_mul, zsmul_eq_mul]
    simp only [map_mul, map_add, map_intCast]
    change (θ : ImagQuadField d) * (θ : ImagQuadField d) =
      -(c : ImagQuadField d) * (a : ImagQuadField d) +
        (b : ImagQuadField d) * (θ : ImagQuadField d)
    rw [hθ_coe, gaussThetaVal_mul_self hdisc]
    push_cast
    ring
  let basis := (exists_imagQuadIntBasis hd hsf).choose
  have hspec := (exists_imagQuadIntBasis hd hsf).choose_spec
  have hbasis1 : basis 1 = θ - (gaussThetaShift d b) • (1 : R) := by
    change basis 1 = ((gaussThetaShift d b) • basis 0 + basis 1) - (gaussThetaShift d b) • (1 : R)
    rw [hspec.1]
    abel
  let J : Ideal R :=
    { carrier := {z : R | ∃ x y : ℤ, z = x • (a : R) + y • θ}
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
        rw [add_smul, add_smul]
        abel
      zero_mem' := ⟨0, 0, by simp⟩
      smul_mem' := by
        rintro r _ ⟨x, y, rfl⟩
        have hr : r = (basis.repr r 0) • basis 0 + (basis.repr r 1) • basis 1 := by
          have h := (basis.sum_repr r).symm
          rw [Fin.sum_univ_two] at h
          exact h
        let u : ℤ := basis.repr r 0 - basis.repr r 1 * gaussThetaShift d b
        let v : ℤ := basis.repr r 1
        have hr_θ : r = u • (1 : R) + v • θ := by
          rw [hr, hspec.1, hbasis1]
          dsimp [u, v]
          simp only [zsmul_eq_mul]
          push_cast
          ring
        refine ⟨u * x - v * y * c, u * y + v * x * a + v * y * b, ?_⟩
        change r * (x • (a : R) + y • θ) = _
        rw [hr_θ]
        simp only [zsmul_eq_mul, mul_one]
        calc
          ((u : R) + (v : R) * θ) * ((x : R) * (a : R) + (y : R) * θ)
            = ((u : R) * (x : R)) * (a : R) +
                ((u : R) * (y : R) + (v : R) * (x : R) * (a : R)) * θ +
                ((v : R) * (y : R)) * (θ * θ) := by ring
          _ = ((u : R) * (x : R)) * (a : R) +
                ((u : R) * (y : R) + (v : R) * (x : R) * (a : R)) * θ +
                ((v : R) * (y : R)) * (((-c : ℤ) : R) * (a : R) + (b : R) * θ) := by
              rw [hθ_sq, zsmul_eq_mul, zsmul_eq_mul]
          _ = ((u * x - v * y * c : ℤ) : R) * (a : R) +
                ((u * y + v * x * a + v * y * b : ℤ) : R) * θ := by
              push_cast; ring }
  have hJ_eq : quadFormRawIdeal hd hsf a b = J := by
    apply le_antisymm
    · rw [quadFormRawIdeal, Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp [θ]⟩
    · rintro z ⟨x, y, rfl⟩
      exact Ideal.add_mem _
        (by rw [zsmul_eq_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (by
          rw [zsmul_eq_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  intro z
  rw [hJ_eq]
  rfl

/-- Quadratic norm of a `ℤ`-linear combination `x • a + y • θ_d(b)` in `quadFormRawIdeal`:
`N(x a + y θ_d(b)) = a * (a x^2 + b x y + c y^2)`. -/
theorem imagQuadNormQ_quadFormLinearComb {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) (x y : ℤ) :
    letI := imagQuadField_fact hd
    imagQuadNormQ d
      (((x • (a : NumberField.RingOfIntegers (ImagQuadField d)) +
          y • gaussThetaInt hd hsf b :
        NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d)) =
      ((a * (a * x ^ 2 + b * x * y + c * y ^ 2) : ℤ) : ℚ) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  have hcoe :
      (((x • (a : NumberField.RingOfIntegers (ImagQuadField d)) +
          y • gaussThetaInt hd hsf b :
        NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d)) =
        (x : ImagQuadField d) * (a : ImagQuadField d) +
          (y : ImagQuadField d) * gaussThetaVal d b := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [algebraCast_gaussThetaInt hd hsf hdisc]
    simp
  rw [hcoe]
  unfold imagQuadNormQ gaussThetaVal imagQuadDiscr at *
  split_ifs at hdisc ⊢ with hd1
  · have hdQ : (d : ℚ) = (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) := by exact_mod_cast hdisc.symm
    simp only [MonoidHom.coe_mk, OneHom.coe_mk,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      imagQuad_intCast_re, imagQuad_intCast_im]
    rw [hdQ]
    push_cast
    ring
  · have hdQ : 4 * (d : ℚ) = (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) := by exact_mod_cast hdisc.symm
    simp only [MonoidHom.coe_mk, OneHom.coe_mk,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      imagQuad_intCast_re, imagQuad_intCast_im]
    have h4 : 4 * (((x : ℚ) * (a : ℚ) + (y : ℚ) * ((b : ℚ) / 2)) ^ 2 -
        (d : ℚ) * ((y : ℚ) * 1) ^ 2) =
        4 * ((a : ℚ) * ((a : ℚ) * (x : ℚ) ^ 2 + (b : ℚ) * (x : ℚ) * (y : ℚ) +
          (c : ℚ) * (y : ℚ) ^ 2)) := by
      linear_combination -(y : ℚ) ^ 2 * hdQ
    push_cast
    linarith

/-- Nonzero integral ideal `(Ideal (𝓞 (ℚ(√d))))⁰` attached to a Gauss reduced form `f`. -/
noncomputable def gaussFormIdeal {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (f : GaussReducedForm d) :
    letI := imagQuadField_fact hd
    (Ideal (NumberField.RingOfIntegers (ImagQuadField d)))⁰ :=
  letI := imagQuadField_fact hd
  ⟨quadFormRawIdeal hd hsf f.a f.b, by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hbot
    have hmem : (f.a : NumberField.RingOfIntegers (ImagQuadField d)) ∈
        quadFormRawIdeal hd hsf f.a f.b :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [hbot] at hmem
    change (f.a : NumberField.RingOfIntegers (ImagQuadField d)) = 0 at hmem
    have hre : (f.a : ℚ) = 0 :=
      congrArg QuadraticAlgebra.re
        (congrArg (fun z : NumberField.RingOfIntegers (ImagQuadField d) => (z : ImagQuadField d))
          hmem)
    have ha0 : f.a = 0 := by exact_mod_cast hre
    exact f.a_pos.ne' ha0⟩

/-- Map sending a Gauss reduced binary quadratic form `f` to its ideal class in
`ClassGroup (𝓞 (ℚ(√d)))`. -/
noncomputable def gaussFormToClass {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (f : GaussReducedForm d) :
    letI := imagQuadField_fact hd
    ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) :=
  letI := imagQuadField_fact hd
  letI := imagQuadField_numberField hd
  ClassGroup.mk0 (gaussFormIdeal hd hsf f)

/-! ### Section 3: Bijection `GaussReducedForm d ≃ ClassGroup (𝓞 (ℚ(√d)))` -/

private theorem imagQuadNormQ_nonneg {d : ℤ} (hd : d < 0) (z : ImagQuadField d) :
    0 ≤ imagQuadNormQ d z := by
  unfold imagQuadNormQ
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  have hdQ : (d : ℚ) < 0 := Int.cast_lt_zero.mpr hd
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private theorem imagQuadNormQ_eq_zero_iff {d : ℤ} (hd : d < 0) (z : ImagQuadField d) :
    imagQuadNormQ d z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    unfold imagQuadNormQ at h0
    simp only [MonoidHom.coe_mk, OneHom.coe_mk] at h0
    have hdQ : (d : ℚ) < 0 := Int.cast_lt_zero.mpr hd
    have hre2 : z.re ^ 2 = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him2 : z.im ^ 2 = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    ext
    · exact sq_eq_zero_iff.mp hre2
    · exact sq_eq_zero_iff.mp him2
  · rintro rfl
    change (0 : ℚ) ^ 2 - (d : ℚ) * (0 : ℚ) ^ 2 = 0
    ring

private theorem a_sq_le_norm_of_mem_gaussFormIdeal {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (f : GaussReducedForm d) :
    letI := imagQuadField_fact hd
    ∀ z : NumberField.RingOfIntegers (ImagQuadField d),
      z ∈ quadFormRawIdeal hd hsf f.a f.b → z ≠ 0 →
        ((f.a ^ 2 : ℤ) : ℚ) ≤ imagQuadNormQ d (z : ImagQuadField d) := by
  let _ := imagQuadField_fact hd
  intro z hz hzne
  obtain ⟨x, y, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf f.discr_eq z).mp hz
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨rfl, rfl⟩
    exact hzne (by simp)
  rw [imagQuadNormQ_quadFormLinearComb hd hsf f.discr_eq x y]
  have hge : f.a ^ 2 ≤ f.a * (f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2) := by
    have h1 := f.a_le_eval hxy
    unfold GaussReducedForm.eval at h1
    have h2 := f.a_pos
    nlinarith
  exact_mod_cast hge

private theorem mem_span_singleton_mul_iff {R : Type*} [CommRing R] (α : R) (I : Ideal R) (w : R) :
    w ∈ Ideal.span {α} * I ↔ ∃ z ∈ I, α * z = w := by
  constructor
  · intro hw
    have hle : Ideal.span {α} * I ≤
        { carrier := {t : R | ∃ z ∈ I, α * z = t}
          add_mem' := by
            rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
            exact ⟨z₁ + z₂, I.add_mem hz₁ hz₂, mul_add α z₁ z₂⟩
          zero_mem' := ⟨0, I.zero_mem, mul_zero α⟩
          smul_mem' := by
            rintro r _ ⟨z, hz, rfl⟩
            exact ⟨r * z, I.mul_mem_left r hz, by ring⟩ } := by
      rw [Ideal.mul_le]
      intro s hs z hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hs
      exact ⟨r * z, I.mul_mem_left r hz, by ring⟩
    exact hle hw
  · rintro ⟨z, hz, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hz

private theorem eq_of_discr_eq_neg_three_sq {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {A : ℤ} (hA : 0 < A) (hdisc : imagQuadDiscr d = -3 * A ^ 2) :
    d = -3 ∧ imagQuadAbsDiscr d = 3 := by
  unfold imagQuadDiscr at hdisc
  split_ifs at hdisc with hd1
  · have hu : IsUnit A := hsf A ⟨-3, by linarith⟩
    have hA1 : A = 1 := by
      rcases Int.isUnit_iff.mp hu with h | h <;> omega
    have hd3 : d = -3 := by rw [hA1] at hdisc; linarith
    subst hd3
    exact ⟨rfl, by rw [imagQuadAbsDiscr_eq hd hsf]; decide⟩
  · exfalso
    have heven : 2 ∣ A := by
      have h2 : A % 2 = 0 ∨ A % 2 = 1 := by omega
      rcases h2 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · have hodd : A = 2 * (A / 2) + 1 := by omega
        have : -3 * A ^ 2 = 4 * (-3 * ((A / 2) ^ 2 + (A / 2)) - 1) + 1 := by
          conv_lhs => rw [hodd]
          ring
        omega
    obtain ⟨B, rfl⟩ := heven
    have hdB : d = -3 * B ^ 2 := by linarith
    have hu : IsUnit B := hsf B ⟨-3, by linarith⟩
    have hB2 : B ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> ring
    have hd3 : d = -3 := by linarith
    subst hd3
    exact hd1 (by decide)

private theorem unique_gaussReducedForm_neg_three (f₁ f₂ : GaussReducedForm (-3)) : f₁ = f₂ := by
  have hd : (-3 : ℤ) < 0 := by decide
  have h1 : f₁.a = 1 ∧ f₁.b = 1 ∧ f₁.c = 1 := by
    have ha3 := f₁.three_mul_a_sq_le hd squarefree_neg_three
    rw [imagQuadAbsDiscr_eq hd squarefree_neg_three] at ha3
    change 3 * f₁.a ^ 2 ≤ 3 at ha3
    have ha1 : f₁.a = 1 := by nlinarith [f₁.a_pos]
    have hdisc := f₁.discr_eq
    change f₁.b ^ 2 - 4 * f₁.a * f₁.c = -3 at hdisc
    rw [ha1] at hdisc
    have hb : f₁.b = 0 ∨ f₁.b = 1 := by
      have := f₁.neg_a_lt_b; have := f₁.b_le_a; omega
    rcases hb with hb0 | hb1
    · rw [hb0] at hdisc; omega
    · rw [hb1] at hdisc; exact ⟨ha1, hb1, by omega⟩
  have h2 : f₂.a = 1 ∧ f₂.b = 1 ∧ f₂.c = 1 := by
    have ha3 := f₂.three_mul_a_sq_le hd squarefree_neg_three
    rw [imagQuadAbsDiscr_eq hd squarefree_neg_three] at ha3
    change 3 * f₂.a ^ 2 ≤ 3 at ha3
    have ha1 : f₂.a = 1 := by nlinarith [f₂.a_pos]
    have hdisc := f₂.discr_eq
    change f₂.b ^ 2 - 4 * f₂.a * f₂.c = -3 at hdisc
    rw [ha1] at hdisc
    have hb : f₂.b = 0 ∨ f₂.b = 1 := by
      have := f₂.neg_a_lt_b; have := f₂.b_le_a; omega
    rcases hb with hb0 | hb1
    · rw [hb0] at hdisc; omega
    · rw [hb1] at hdisc; exact ⟨ha1, hb1, by omega⟩
  exact GaussReducedForm.ext (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm)
    (h1.2.2.trans h2.2.2.symm)

/-- Helper: when `(f₂.a : R) * I₁` and `(f₁.a : R) * I₂` agree up to sign (`∀ u₁ ∈ I₁, ∃ u₂ ∈ I₂,
f₂.a * u₁ = ε * f₁.a * u₂` and symmetrically), two reduced forms `f₁, f₂` are equal. -/
private theorem eq_of_scaled_ideals {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (f₁ f₂ : GaussReducedForm d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    letI := imagQuadField_fact hd
    (∀ u₁ ∈ quadFormRawIdeal hd hsf f₁.a f₁.b,
      ∃ u₂ ∈ quadFormRawIdeal hd hsf f₂.a f₂.b,
        (f₂.a : NumberField.RingOfIntegers (ImagQuadField d)) * u₁ =
          (ε : NumberField.RingOfIntegers (ImagQuadField d)) *
            (f₁.a : NumberField.RingOfIntegers (ImagQuadField d)) * u₂) →
    (∀ u₂ ∈ quadFormRawIdeal hd hsf f₂.a f₂.b,
      ∃ u₁ ∈ quadFormRawIdeal hd hsf f₁.a f₁.b,
        (f₁.a : NumberField.RingOfIntegers (ImagQuadField d)) * u₂ =
          (ε : NumberField.RingOfIntegers (ImagQuadField d)) *
            (f₂.a : NumberField.RingOfIntegers (ImagQuadField d)) * u₁) →
    f₁ = f₂ := by
  let _ := imagQuadField_fact hd
  intro h12 h21
  have hθ₁_mem : gaussThetaInt hd hsf f₁.b ∈ quadFormRawIdeal hd hsf f₁.a f₁.b :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hθ₂_mem : gaussThetaInt hd hsf f₂.b ∈ quadFormRawIdeal hd hsf f₂.a f₂.b :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨u₂, hu₂, heq12⟩ := h12 _ hθ₁_mem
  obtain ⟨x₂, y₂, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf f₂.discr_eq u₂).mp hu₂
  obtain ⟨u₁, hu₁, heq21⟩ := h21 _ hθ₂_mem
  obtain ⟨x₁, y₁, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf f₁.discr_eq u₁).mp hu₁
  have him_pos : (0 : ℚ) < (gaussThetaVal d f₁.b).im ∧
      (gaussThetaVal d f₂.b).im = (gaussThetaVal d f₁.b).im := by
    unfold gaussThetaVal
    split_ifs <;> norm_num
  have hK12 : (f₂.a : ImagQuadField d) * gaussThetaVal d f₁.b =
      (ε : ImagQuadField d) * (f₁.a : ImagQuadField d) *
        ((x₂ : ImagQuadField d) * (f₂.a : ImagQuadField d) +
          (y₂ : ImagQuadField d) * gaussThetaVal d f₂.b) := by
    have h := congrArg (fun z : NumberField.RingOfIntegers (ImagQuadField d) =>
      (z : ImagQuadField d)) heq12
    simp only [zsmul_eq_mul] at h
    push_cast at h
    rwa [algebraCast_gaussThetaInt hd hsf f₁.discr_eq,
      algebraCast_gaussThetaInt hd hsf f₂.discr_eq] at h
  have him12 := congrArg QuadraticAlgebra.im hK12
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
    imagQuad_intCast_re, imagQuad_intCast_im, him_pos.2] at him12
  have ha12 : f₂.a = ε * f₁.a * y₂ := by
    have hQ : (f₂.a : ℚ) = (ε : ℚ) * (f₁.a : ℚ) * (y₂ : ℚ) := by
      nlinarith [him_pos.1]
    exact_mod_cast hQ
  have hK21 : (f₁.a : ImagQuadField d) * gaussThetaVal d f₂.b =
      (ε : ImagQuadField d) * (f₂.a : ImagQuadField d) *
        ((x₁ : ImagQuadField d) * (f₁.a : ImagQuadField d) +
          (y₁ : ImagQuadField d) * gaussThetaVal d f₁.b) := by
    have h := congrArg (fun z : NumberField.RingOfIntegers (ImagQuadField d) =>
      (z : ImagQuadField d)) heq21
    simp only [zsmul_eq_mul] at h
    push_cast at h
    rwa [algebraCast_gaussThetaInt hd hsf f₁.discr_eq,
      algebraCast_gaussThetaInt hd hsf f₂.discr_eq] at h
  have him21 := congrArg QuadraticAlgebra.im hK21
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
    imagQuad_intCast_re, imagQuad_intCast_im, him_pos.2] at him21
  have ha21 : f₁.a = ε * f₂.a * y₁ := by
    have hQ : (f₁.a : ℚ) = (ε : ℚ) * (f₂.a : ℚ) * (y₁ : ℚ) := by
      nlinarith [him_pos.1]
    exact_mod_cast hQ
  have hdvd12 : f₁.a ∣ f₂.a := ⟨ε * y₂, by rw [ha12]; ring⟩
  have hdvd21 : f₂.a ∣ f₁.a := ⟨ε * y₁, by rw [ha21]; ring⟩
  have ha_eq : f₁.a = f₂.a := by
    have hnat : f₁.a.natAbs = f₂.a.natAbs :=
      Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd12) (Int.natAbs_dvd_natAbs.mpr hdvd21)
    have := f₁.a_pos; have := f₂.a_pos; omega
  have hy₂_eq : y₂ = ε := by
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
    have : f₁.a * 1 = f₁.a * (ε * y₂) := by
      calc f₁.a * 1 = f₂.a := by rw [mul_one, ha_eq]
        _ = f₁.a * (ε * y₂) := by rw [ha12]; ring
    have hey : 1 = ε * y₂ := mul_left_cancel₀ f₁.a_pos.ne' this
    calc y₂ = (ε * ε) * y₂ := by rw [hε2, one_mul]
      _ = ε * (ε * y₂) := by ring
      _ = ε := by rw [← hey, mul_one]
  have hre12 := congrArg QuadraticAlgebra.re hK12
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
    imagQuad_intCast_re, imagQuad_intCast_im] at hre12
  have hre_theta : ∀ b : ℤ, (gaussThetaVal d b).re = (b : ℚ) / 2 := by
    intro b; unfold gaussThetaVal; split_ifs <;> rfl
  rw [hre_theta f₁.b, hre_theta f₂.b] at hre12
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hb_diff : f₁.b - f₂.b = 2 * f₁.a * (ε * x₂) := by
    have hQ : (f₁.b : ℚ) - (f₂.b : ℚ) = 2 * (f₁.a : ℚ) * ((ε : ℚ) * (x₂ : ℚ)) := by
      have haQ : (f₂.a : ℚ) = (f₁.a : ℚ) := by exact_mod_cast ha_eq.symm
      have hyQ : (y₂ : ℚ) = (ε : ℚ) := by exact_mod_cast hy₂_eq
      have hεQ : (ε : ℚ) * (ε : ℚ) = 1 := by exact_mod_cast hε2
      have ha_ne : (f₁.a : ℚ) ≠ 0 := by exact_mod_cast f₁.a_pos.ne'
      rw [haQ, hyQ] at hre12
      have hcancel : (f₁.b : ℚ) / 2 = (ε : ℚ) * ((x₂ : ℚ) * (f₁.a : ℚ) + (ε : ℚ) * ((f₂.b : ℚ) / 2)) :=
        mul_left_cancel₀ ha_ne (by linarith)
      calc (f₁.b : ℚ) - (f₂.b : ℚ)
          = 2 * ((f₁.b : ℚ) / 2) - ((ε : ℚ) * (ε : ℚ)) * (f₂.b : ℚ) := by rw [hεQ]; ring
        _ = 2 * ((ε : ℚ) * ((x₂ : ℚ) * (f₁.a : ℚ) + (ε : ℚ) * ((f₂.b : ℚ) / 2))) -
              ((ε : ℚ) * (ε : ℚ)) * (f₂.b : ℚ) := by rw [hcancel]
        _ = 2 * (f₁.a : ℚ) * ((ε : ℚ) * (x₂ : ℚ)) := by ring
    exact_mod_cast hQ
  have hb_bounds : -2 * f₁.a < f₁.b - f₂.b ∧ f₁.b - f₂.b < 2 * f₁.a := by
    have h1 := f₁.neg_a_lt_b
    have h2 := f₁.b_le_a
    have h3 := f₂.neg_a_lt_b
    have h4 := f₂.b_le_a
    omega
  have hx0 : ε * x₂ = 0 := by nlinarith [f₁.a_pos, hb_bounds.1, hb_bounds.2]
  have hb_eq : f₁.b = f₂.b := by rw [hx0, mul_zero] at hb_diff; omega
  have hc_eq : f₁.c = f₂.c := by
    have hd1 := f₁.discr_eq
    have hd2 := f₂.discr_eq
    rw [ha_eq, hb_eq] at hd1
    have : 4 * f₂.a * f₁.c = 4 * f₂.a * f₂.c := by linarith
    nlinarith [f₂.a_pos]
  exact GaussReducedForm.ext ha_eq hb_eq hc_eq

/-- `gaussFormToClass` is injective: distinct Gauss reduced forms represent distinct ideal classes. -/
theorem gaussFormToClass_injective {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    Function.Injective (gaussFormToClass hd hsf) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  intro f₁ f₂ hEq
  unfold gaussFormToClass at hEq
  obtain ⟨α, β, hα0, hβ0, hspan⟩ := ClassGroup.mk0_eq_mk0_iff.mp hEq
  change Ideal.span {α} * quadFormRawIdeal hd hsf f₁.a f₁.b =
    Ideal.span {β} * quadFormRawIdeal hd hsf f₂.a f₂.b at hspan
  obtain ⟨nα, hnα⟩ := exists_nat_imagQuadNormQ hd hsf α
  obtain ⟨nβ, hnβ⟩ := exists_nat_imagQuadNormQ hd hsf β
  have hnα_pos : 0 < (nα : ℚ) := by
    rw [← hnα]
    refine lt_of_le_of_ne (imagQuadNormQ_nonneg hd _) fun h => hα0 (Subtype.ext ?_)
    exact (imagQuadNormQ_eq_zero_iff hd _).mp h.symm
  have hnβ_pos : 0 < (nβ : ℚ) := by
    rw [← hnβ]
    refine lt_of_le_of_ne (imagQuadNormQ_nonneg hd _) fun h => hβ0 (Subtype.ext ?_)
    exact (imagQuadNormQ_eq_zero_iff hd _).mp h.symm
  have ha₁_mem : (f₁.a : R) ∈ quadFormRawIdeal hd hsf f₁.a f₁.b :=
    Ideal.subset_span (Set.mem_insert _ _)
  have ha₂_mem : (f₂.a : R) ∈ quadFormRawIdeal hd hsf f₂.a f₂.b :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hmem12 : α * (f₁.a : R) ∈ Ideal.span {β} * quadFormRawIdeal hd hsf f₂.a f₂.b := by
    rw [← hspan]; exact (mem_span_singleton_mul_iff α _ _).mpr ⟨(f₁.a : R), ha₁_mem, rfl⟩
  obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := (mem_span_singleton_mul_iff β _ _).mp hmem12
  have hmem21 : β * (f₂.a : R) ∈ Ideal.span {α} * quadFormRawIdeal hd hsf f₁.a f₁.b := by
    rw [hspan]; exact (mem_span_singleton_mul_iff β _ _).mpr ⟨(f₂.a : R), ha₂_mem, rfl⟩
  obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := (mem_span_singleton_mul_iff α _ _).mp hmem21
  have ha₁_ne : (f₁.a : R) ≠ 0 := by
    intro h0
    have : (f₁.a : ℚ) = 0 := congrArg QuadraticAlgebra.re (congrArg Subtype.val h0)
    exact f₁.a_pos.ne' (by exact_mod_cast this)
  have ha₂_ne : (f₂.a : R) ≠ 0 := by
    intro h0
    have : (f₂.a : ℚ) = 0 := congrArg QuadraticAlgebra.re (congrArg Subtype.val h0)
    exact f₂.a_pos.ne' (by exact_mod_cast this)
  have hz₂_ne : z₂ ≠ 0 := fun h0 => mul_ne_zero hα0 ha₁_ne (by rw [← hz₂_eq, h0, mul_zero])
  have hz₁_ne : z₁ ≠ 0 := fun h0 => mul_ne_zero hβ0 ha₂_ne (by rw [← hz₁_eq, h0, mul_zero])
  have hnorm_a : ∀ m : ℤ, imagQuadNormQ d ((m : R) : ImagQuadField d) = (m : ℚ) ^ 2 := by
    intro m
    unfold imagQuadNormQ
    change (((m : ImagQuadField d)).re ^ 2 - (d : ℚ) * ((m : ImagQuadField d)).im ^ 2) = _
    simp
  have hnorm12 : (nβ : ℚ) * imagQuadNormQ d (z₂ : ImagQuadField d) =
      (nα : ℚ) * (f₁.a : ℚ) ^ 2 := by
    have h1 := congrArg (fun w : R => imagQuadNormQ d (w : ImagQuadField d)) hz₂_eq
    change imagQuadNormQ d ((β : ImagQuadField d) * (z₂ : ImagQuadField d)) =
      imagQuadNormQ d ((α : ImagQuadField d) * ((f₁.a : R) : ImagQuadField d)) at h1
    rw [map_mul, map_mul, hnβ, hnα, hnorm_a f₁.a] at h1
    exact h1
  have hnorm21 : (nα : ℚ) * imagQuadNormQ d (z₁ : ImagQuadField d) =
      (nβ : ℚ) * (f₂.a : ℚ) ^ 2 := by
    have h1 := congrArg (fun w : R => imagQuadNormQ d (w : ImagQuadField d)) hz₁_eq
    change imagQuadNormQ d ((α : ImagQuadField d) * (z₁ : ImagQuadField d)) =
      imagQuadNormQ d ((β : ImagQuadField d) * ((f₂.a : R) : ImagQuadField d)) at h1
    rw [map_mul, map_mul, hnα, hnβ, hnorm_a f₂.a] at h1
    exact h1
  have hge₂ := a_sq_le_norm_of_mem_gaussFormIdeal hd hsf f₂ z₂ hz₂_mem hz₂_ne
  have hge₁ := a_sq_le_norm_of_mem_gaussFormIdeal hd hsf f₁ z₁ hz₁_mem hz₁_ne
  push_cast at hge₂ hge₁
  have hle_ratio1 : (nβ : ℚ) * (f₂.a : ℚ) ^ 2 ≤ (nα : ℚ) * (f₁.a : ℚ) ^ 2 := by
    nlinarith
  have hle_ratio2 : (nα : ℚ) * (f₁.a : ℚ) ^ 2 ≤ (nβ : ℚ) * (f₂.a : ℚ) ^ 2 := by
    nlinarith
  have hnorm_z₂ : imagQuadNormQ d (z₂ : ImagQuadField d) = (f₂.a : ℚ) ^ 2 := by
    nlinarith
  have hnorm_z₁ : imagQuadNormQ d (z₁ : ImagQuadField d) = (f₁.a : ℚ) ^ 2 := by
    nlinarith
  have hprod_z : z₁ * z₂ = (f₁.a : R) * (f₂.a : R) := by
    apply mul_left_cancel₀ hβ0
    calc β * (z₁ * z₂) = (β * z₂) * z₁ := by ring
      _ = (α * (f₁.a : R)) * z₁ := by rw [hz₂_eq]
      _ = (α * z₁) * (f₁.a : R) := by ring
      _ = (β * (f₂.a : R)) * (f₁.a : R) := by rw [hz₁_eq]
      _ = β * ((f₁.a : R) * (f₂.a : R)) := by ring
  obtain ⟨x₂, y₂, hzx₂⟩ := (mem_quadFormRawIdeal_iff hd hsf f₂.discr_eq z₂).mp hz₂_mem
  obtain ⟨x₁, y₁, hzx₁⟩ := (mem_quadFormRawIdeal_iff hd hsf f₁.discr_eq z₁).mp hz₁_mem
  have heval₂ : f₂.eval x₂ y₂ = f₂.a := by
    rw [hzx₂, imagQuadNormQ_quadFormLinearComb hd hsf f₂.discr_eq x₂ y₂] at hnorm_z₂
    have hZ : f₂.a * (f₂.a * x₂ ^ 2 + f₂.b * x₂ * y₂ + f₂.c * y₂ ^ 2) = f₂.a ^ 2 := by
      exact_mod_cast hnorm_z₂
    unfold GaussReducedForm.eval
    nlinarith [f₂.a_pos]
  have heval₁ : f₁.eval x₁ y₁ = f₁.a := by
    rw [hzx₁, imagQuadNormQ_quadFormLinearComb hd hsf f₁.discr_eq x₁ y₁] at hnorm_z₁
    have hZ : f₁.a * (f₁.a * x₁ ^ 2 + f₁.b * x₁ * y₁ + f₁.c * y₁ ^ 2) = f₁.a ^ 2 := by
      exact_mod_cast hnorm_z₁
    unfold GaussReducedForm.eval
    nlinarith [f₁.a_pos]
  by_cases hy₂ : y₂ = 0
  · subst hy₂
    unfold GaussReducedForm.eval at heval₂
    have hx₂_sq : x₂ ^ 2 = 1 := by nlinarith [f₂.a_pos]
    have hx₂_pm : x₂ = 1 ∨ x₂ = -1 := sq_eq_one_iff.mp hx₂_sq
    have hz₂_val : z₂ = (x₂ : R) * (f₂.a : R) := by
      rw [hzx₂]; simp [zsmul_eq_mul]
    have hαβ : α * (f₁.a : R) = β * (x₂ : R) * (f₂.a : R) := by
      rw [← hz₂_eq, hz₂_val]; ring
    have hx₂_mul : (x₂ : R) * (x₂ : R) = 1 := by
      rcases hx₂_pm with rfl | rfl <;> norm_num
    refine eq_of_scaled_ideals hd hsf f₁ f₂ x₂ hx₂_pm (fun u₁ hu₁ => ?_) (fun u₂ hu₂ => ?_)
    · have hm : α * u₁ ∈ Ideal.span {β} * quadFormRawIdeal hd hsf f₂.a f₂.b := by
        rw [← hspan]; exact (mem_span_singleton_mul_iff α _ _).mpr ⟨u₁, hu₁, rfl⟩
      obtain ⟨u₂, hu₂, hu_eq⟩ := (mem_span_singleton_mul_iff β _ _).mp hm
      refine ⟨u₂, hu₂, mul_left_cancel₀ hβ0 ?_⟩
      calc β * ((f₂.a : R) * u₁)
          = (x₂ : R) * ((β * (x₂ : R) * (f₂.a : R)) * u₁) := by
              calc β * ((f₂.a : R) * u₁)
                  = ((x₂ : R) * (x₂ : R)) * β * (f₂.a : R) * u₁ := by rw [hx₂_mul]; ring
                _ = (x₂ : R) * ((β * (x₂ : R) * (f₂.a : R)) * u₁) := by ring
        _ = (x₂ : R) * ((α * (f₁.a : R)) * u₁) := by rw [hαβ]
        _ = (x₂ : R) * (f₁.a : R) * (α * u₁) := by ring
        _ = (x₂ : R) * (f₁.a : R) * (β * u₂) := by rw [hu_eq]
        _ = β * ((x₂ : R) * (f₁.a : R) * u₂) := by ring
    · have hm : β * u₂ ∈ Ideal.span {α} * quadFormRawIdeal hd hsf f₁.a f₁.b := by
        rw [hspan]; exact (mem_span_singleton_mul_iff β _ _).mpr ⟨u₂, hu₂, rfl⟩
      obtain ⟨u₁, hu₁, hu_eq⟩ := (mem_span_singleton_mul_iff α _ _).mp hm
      refine ⟨u₁, hu₁, mul_left_cancel₀ hα0 ?_⟩
      calc α * ((f₁.a : R) * u₂)
          = (α * (f₁.a : R)) * u₂ := by ring
        _ = (β * (x₂ : R) * (f₂.a : R)) * u₂ := by rw [hαβ]
        _ = (x₂ : R) * (f₂.a : R) * (β * u₂) := by ring
        _ = (x₂ : R) * (f₂.a : R) * (α * u₁) := by rw [hu_eq]
        _ = α * ((x₂ : R) * (f₂.a : R) * u₁) := by ring
  · by_cases hy₁ : y₁ = 0
    · subst hy₁
      unfold GaussReducedForm.eval at heval₁
      have hx₁_sq : x₁ ^ 2 = 1 := by nlinarith [f₁.a_pos]
      have hx₁_pm : x₁ = 1 ∨ x₁ = -1 := sq_eq_one_iff.mp hx₁_sq
      have hz₁_val : z₁ = (x₁ : R) * (f₁.a : R) := by
        rw [hzx₁]; simp [zsmul_eq_mul]
      have hβα : β * (f₂.a : R) = α * (x₁ : R) * (f₁.a : R) := by
        rw [← hz₁_eq, hz₁_val]; ring
      have hx₁_mul : (x₁ : R) * (x₁ : R) = 1 := by
        rcases hx₁_pm with rfl | rfl <;> norm_num
      refine eq_of_scaled_ideals hd hsf f₁ f₂ x₁ hx₁_pm (fun u₁ hu₁ => ?_) (fun u₂ hu₂ => ?_)
      · have hm : α * u₁ ∈ Ideal.span {β} * quadFormRawIdeal hd hsf f₂.a f₂.b := by
          rw [← hspan]; exact (mem_span_singleton_mul_iff α _ _).mpr ⟨u₁, hu₁, rfl⟩
        obtain ⟨u₂, hu₂, hu_eq⟩ := (mem_span_singleton_mul_iff β _ _).mp hm
        refine ⟨u₂, hu₂, mul_left_cancel₀ hβ0 ?_⟩
        calc β * ((f₂.a : R) * u₁)
            = (β * (f₂.a : R)) * u₁ := by ring
          _ = (α * (x₁ : R) * (f₁.a : R)) * u₁ := by rw [hβα]
          _ = (x₁ : R) * (f₁.a : R) * (α * u₁) := by ring
          _ = (x₁ : R) * (f₁.a : R) * (β * u₂) := by rw [hu_eq]
          _ = β * ((x₁ : R) * (f₁.a : R) * u₂) := by ring
      · have hm : β * u₂ ∈ Ideal.span {α} * quadFormRawIdeal hd hsf f₁.a f₁.b := by
          rw [hspan]; exact (mem_span_singleton_mul_iff β _ _).mpr ⟨u₂, hu₂, rfl⟩
        obtain ⟨u₁, hu₁, hu_eq⟩ := (mem_span_singleton_mul_iff α _ _).mp hm
        refine ⟨u₁, hu₁, mul_left_cancel₀ hα0 ?_⟩
        calc α * ((f₁.a : R) * u₂)
            = (x₁ : R) * ((α * (x₁ : R) * (f₁.a : R)) * u₂) := by
                calc α * ((f₁.a : R) * u₂)
                    = ((x₁ : R) * (x₁ : R)) * α * (f₁.a : R) * u₂ := by rw [hx₁_mul]; ring
                  _ = (x₁ : R) * ((α * (x₁ : R) * (f₁.a : R)) * u₂) := by ring
          _ = (x₁ : R) * ((β * (f₂.a : R)) * u₂) := by rw [hβα]
          _ = (x₁ : R) * (f₂.a : R) * (β * u₂) := by ring
          _ = (x₁ : R) * (f₂.a : R) * (α * u₁) := by rw [hu_eq]
          _ = α * ((x₁ : R) * (f₂.a : R) * u₁) := by ring
    · obtain ⟨hac₁, hcase₁⟩ := f₁.eval_eq_a_of_y_ne_zero hy₁ heval₁
      obtain ⟨hac₂, hcase₂⟩ := f₂.eval_eq_a_of_y_ne_zero hy₂ heval₂
      rcases hcase₁ with ⟨rfl, hy₁_pm⟩ | hba₁
      · rcases hcase₂ with ⟨rfl, hy₂_pm⟩ | hba₂
        · rw [zero_smul, zero_add] at hzx₁ hzx₂
          have hprodK :
              ((y₁ : ImagQuadField d) * gaussThetaVal d f₁.b) *
                ((y₂ : ImagQuadField d) * gaussThetaVal d f₂.b) =
              (f₁.a : ImagQuadField d) * (f₂.a : ImagQuadField d) := by
            have h := congrArg (fun w : R => (w : ImagQuadField d)) hprod_z
            rw [hzx₁, hzx₂] at h
            simp only [zsmul_eq_mul] at h
            push_cast at h
            rwa [algebraCast_gaussThetaInt hd hsf f₁.discr_eq,
              algebraCast_gaussThetaInt hd hsf f₂.discr_eq] at h
          have him := congrArg QuadraticAlgebra.im hprodK
          have hyy_ne : (y₁ : ℚ) * (y₂ : ℚ) ≠ 0 := by
            rcases hy₁_pm with rfl | rfl <;> rcases hy₂_pm with rfl | rfl <;> norm_num
          have hb_sum : f₁.b + f₂.b = 0 := by
            unfold gaussThetaVal at him
            split_ifs at him with hd1
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, imagQuad_intCast_re,
                imagQuad_intCast_im] at him
              have hQ : (f₁.b : ℚ) + (f₂.b : ℚ) = 0 := by
                have h1 : ((y₁ : ℚ) * (y₂ : ℚ)) * (((f₁.b : ℚ) + (f₂.b : ℚ)) / 4) = 0 := by
                  linarith
                rcases mul_eq_zero.mp h1 with h | h
                · exact (hyy_ne h).elim
                · linarith
              exact_mod_cast hQ
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, imagQuad_intCast_re,
                imagQuad_intCast_im] at him
              have hQ : (f₁.b : ℚ) + (f₂.b : ℚ) = 0 := by
                have h1 : ((y₁ : ℚ) * (y₂ : ℚ)) * (((f₁.b : ℚ) + (f₂.b : ℚ)) / 2) = 0 := by
                  linarith
                rcases mul_eq_zero.mp h1 with h | h
                · exact (hyy_ne h).elim
                · linarith
              exact_mod_cast hQ
          have hb₁_nn : 0 ≤ f₁.b := f₁.nonneg_b_of_a_eq_c hac₁
          have hb₂_nn : 0 ≤ f₂.b := f₂.nonneg_b_of_a_eq_c hac₂
          have hb₁0 : f₁.b = 0 := by omega
          have hb₂0 : f₂.b = 0 := by omega
          have hd₁ := f₁.discr_eq
          have hd₂ := f₂.discr_eq
          rw [hb₁0, ← hac₁] at hd₁
          rw [hb₂0, ← hac₂] at hd₂
          have ha_sq : f₁.a ^ 2 = f₂.a ^ 2 := by linarith
          have ha_eq : f₁.a = f₂.a := by nlinarith [f₁.a_pos, f₂.a_pos]
          exact GaussReducedForm.ext ha_eq (hb₁0.trans hb₂0.symm)
            (hac₁.symm.trans (ha_eq.trans hac₂))
        · have hd3 : d = -3 :=
            (eq_of_discr_eq_neg_three_sq hd hsf f₂.a_pos
              (by have := f₂.discr_eq; rw [hba₂, ← hac₂] at this; linarith)).1
          subst hd3
          exact unique_gaussReducedForm_neg_three f₁ f₂
      · have hd3 : d = -3 :=
          (eq_of_discr_eq_neg_three_sq hd hsf f₁.a_pos
            (by have := f₁.discr_eq; rw [hba₁, ← hac₁] at this; linarith)).1
        subst hd3
        exact unique_gaussReducedForm_neg_three f₁ f₂


/-! ### Section 4: Surjectivity of Gauss's map, class-group equivalence, and reduced cross-section -/

/-- Nonzero integral ideal `(Ideal (𝓞 (ℚ(√d))))⁰` attached to any pair `(a, b)` with `0 < a`. -/
private noncomputable def quadFormIdeal {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a : ℤ} (ha : 0 < a) (b : ℤ) :
    letI := imagQuadField_fact hd
    (Ideal (NumberField.RingOfIntegers (ImagQuadField d)))⁰ :=
  letI := imagQuadField_fact hd
  ⟨quadFormRawIdeal hd hsf a b, by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hbot
    have hmem : (a : NumberField.RingOfIntegers (ImagQuadField d)) ∈
        quadFormRawIdeal hd hsf a b :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [hbot] at hmem
    change (a : NumberField.RingOfIntegers (ImagQuadField d)) = 0 at hmem
    have hre : (a : ℚ) = 0 :=
      congrArg QuadraticAlgebra.re
        (congrArg (fun z : NumberField.RingOfIntegers (ImagQuadField d) => (z : ImagQuadField d))
          hmem)
    exact ha.ne' (by exact_mod_cast hre)⟩

/-- Shifting `b` by `2 a q` leaves `quadFormRawIdeal` unchanged. -/
private theorem quadFormRawIdeal_shift {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (a b q : ℤ) :
    quadFormRawIdeal hd hsf a (b - 2 * a * q) = quadFormRawIdeal hd hsf a b := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  have hshift : gaussThetaShift d (b - 2 * a * q) = gaussThetaShift d b - a * q := by
    let m : ℤ := a * q
    rw [mul_assoc 2 a q]
    change gaussThetaShift d (b - 2 * m) = gaussThetaShift d b - m
    unfold gaussThetaShift
    split_ifs <;> omega
  have hspec := (exists_imagQuadIntBasis hd hsf).choose_spec
  have hθ : gaussThetaInt hd hsf (b - 2 * a * q) =
      gaussThetaInt hd hsf b - q • (a : R) := by
    unfold gaussThetaInt
    rw [hshift, sub_smul, hspec.1]
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    ring
  apply le_antisymm
  · rw [quadFormRawIdeal, Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [hθ]
      refine Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ?_
      rw [zsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [quadFormRawIdeal, Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hθ' : gaussThetaInt hd hsf b =
          gaussThetaInt hd hsf (b - 2 * a * q) + q • (a : R) := by
        rw [hθ]; abel
      rw [hθ']
      refine Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ?_
      rw [zsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))

/-- Inversion step `(a, b, c) ↦ (c, -b, a)` preserves the ideal class in `ClassGroup (𝓞 (ℚ(√d)))`. -/
private theorem mk0_quadFormIdeal_swap {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ClassGroup.mk0 (quadFormIdeal hd hsf ha b) =
      ClassGroup.mk0 (quadFormIdeal hd hsf hc (-b)) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  have hdisc_neg : (-b) ^ 2 - 4 * c * a = imagQuadDiscr d := by linear_combination hdisc
  let θ_pos : R := gaussThetaInt hd hsf b
  let θ_neg : R := gaussThetaInt hd hsf (-b)
  have hprod : (-θ_neg) * θ_pos = (a : R) * (c : R) := by
    apply IsFractionRing.injective R (ImagQuadField d)
    simp only [map_mul, map_neg]
    change -(θ_neg : ImagQuadField d) * (θ_pos : ImagQuadField d) =
      (a : ImagQuadField d) * (c : ImagQuadField d)
    rw [coe_gaussThetaInt hd hsf hdisc_neg, coe_gaussThetaInt hd hsf hdisc,
      mul_comm, gaussThetaVal_mul_neg_neg hdisc]
    push_cast
    ring
  have hθ_neg_ne : (-θ_neg : R) ≠ 0 := by
    intro h0
    have hK := congrArg (fun z : R => (z : ImagQuadField d)) h0
    push_cast at hK
    rw [algebraCast_gaussThetaInt hd hsf hdisc_neg] at hK
    have him := congrArg QuadraticAlgebra.im hK
    unfold gaussThetaVal at him
    split_ifs at him <;> norm_num at him
  have ha_ne : (a : R) ≠ 0 := by
    intro h0
    have hre : (a : ℚ) = 0 := congrArg QuadraticAlgebra.re (congrArg Subtype.val h0)
    exact ha.ne' (by exact_mod_cast hre)
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨-θ_neg, (a : R), hθ_neg_ne, ha_ne, ?_⟩
  change Ideal.span {-θ_neg} * quadFormRawIdeal hd hsf a b =
    Ideal.span {(a : R)} * quadFormRawIdeal hd hsf c (-b)
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro u hu v hv
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨x, y, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf hdisc v).mp hv
    have heq : (r * (-θ_neg)) * (x • (a : R) + y • θ_pos) =
        (a : R) * (r * (y • (c : R) + (-x) • θ_neg)) := by
      simp only [zsmul_eq_mul]
      push_cast
      calc
        (r * -θ_neg) * ((x : R) * (a : R) + (y : R) * θ_pos)
          = r * ((y : R) * ((-θ_neg) * θ_pos) - (x : R) * (a : R) * θ_neg) := by ring
        _ = r * ((y : R) * ((a : R) * (c : R)) - (x : R) * (a : R) * θ_neg) := by rw [hprod]
        _ = (a : R) * (r * ((y : R) * (c : R) + (-(x : R)) * θ_neg)) := by ring
    rw [heq]
    refine Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.mul_mem_left _ r ?_)
    exact (mem_quadFormRawIdeal_iff hd hsf hdisc_neg _).mpr ⟨y, -x, rfl⟩
  · rw [Ideal.mul_le]
    intro u hu v hv
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨x, y, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf hdisc_neg v).mp hv
    have heq : (r * (a : R)) * (x • (c : R) + y • θ_neg) =
        (-θ_neg) * (r * ((-y) • (a : R) + x • θ_pos)) := by
      simp only [zsmul_eq_mul]
      push_cast
      calc
        (r * (a : R)) * ((x : R) * (c : R) + (y : R) * θ_neg)
          = r * ((x : R) * ((a : R) * (c : R)) + (y : R) * (a : R) * θ_neg) := by ring
        _ = r * ((x : R) * ((-θ_neg) * θ_pos) + (y : R) * (a : R) * θ_neg) := by rw [← hprod]
        _ = (-θ_neg) * (r * (-(y : R) * (a : R) + (x : R) * θ_pos)) := by ring
    rw [heq]
    refine Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.mul_mem_left _ r ?_)
    exact (mem_quadFormRawIdeal_iff hd hsf hdisc _).mpr ⟨-y, x, rfl⟩
/-- Well-founded Gauss reduction: every positive-definite triple `(a, b, c)` of discriminant
`imagQuadDiscr d` has an equivalent `GaussReducedForm d` in the same ideal class. -/
private theorem exists_gaussReducedForm_of_triple {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ∀ (n : ℕ) {a b c : ℤ} (ha : 0 < a),
      a.natAbs = n → b ^ 2 - 4 * a * c = imagQuadDiscr d →
        ∃ f : GaussReducedForm d,
          gaussFormToClass hd hsf f = ClassGroup.mk0 (quadFormIdeal hd hsf ha b) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c ha hna hdisc
    let q : ℤ := (b + a - 1) / (2 * a)
    let r : ℤ := (b + a - 1) % (2 * a)
    have hdiv : (2 * a) * q + r = b + a - 1 := Int.mul_ediv_add_emod (b + a - 1) (2 * a)
    have hr_nn : 0 ≤ r := Int.emod_nonneg (b + a - 1) (by omega)
    have hr_lt : r < 2 * a := Int.emod_lt_of_pos (b + a - 1) (by omega)
    let b' : ℤ := b - 2 * a * q
    let c' : ℤ := c - b * q + a * q ^ 2
    have hb'_eq : b' = r - a + 1 := by dsimp [b']; linarith
    have hb'_gt : -a < b' := by omega
    have hb'_le : b' ≤ a := by omega
    have hdisc' : b' ^ 2 - 4 * a * c' = imagQuadDiscr d := by
      dsimp [b', c']; linear_combination hdisc
    have hΔ_neg : imagQuadDiscr d < 0 := by
      rw [imagQuadDiscr_eq_neg_absDiscr hd hsf]
      have := three_le_imagQuadAbsDiscr hd hsf
      omega
    have hc'_pos : 0 < c' := by
      have h4ac : 0 < 4 * a * c' := by nlinarith [sq_nonneg b']
      nlinarith
    have hshift_mk0 :
        ClassGroup.mk0 (quadFormIdeal hd hsf ha b') =
          ClassGroup.mk0 (quadFormIdeal hd hsf ha b) := by
      congr 1
      exact Subtype.ext (quadFormRawIdeal_shift hd hsf a b q)
    by_cases hc'_lt : c' < a
    · have hcnat_lt : c'.natAbs < n := by omega
      have hdisc_swap : (-b') ^ 2 - 4 * c' * a = imagQuadDiscr d := by
        linear_combination hdisc'
      obtain ⟨f, hf⟩ := ih c'.natAbs hcnat_lt hc'_pos rfl hdisc_swap
      refine ⟨f, ?_⟩
      rw [hf, ← mk0_quadFormIdeal_swap hd hsf ha hc'_pos hdisc', hshift_mk0]
    · have ha_le_c' : a ≤ c' := not_lt.mp hc'_lt
      by_cases heq_neg : a = c' ∧ b' < 0
      · rcases heq_neg with ⟨hac_eq, hb'_neg⟩
        have hdisc_flip : (-b') ^ 2 - 4 * a * a = imagQuadDiscr d := by
          rw [← hac_eq] at hdisc'
          linear_combination hdisc'
        let f : GaussReducedForm d :=
          { a := a
            b := -b'
            c := a
            discr_eq := hdisc_flip
            a_pos := ha
            a_le_c := le_rfl
            neg_a_lt_b := by omega
            b_le_a := by omega
            nonneg_b_of_a_eq_c := fun _ => by omega }
        refine ⟨f, ?_⟩
        have hswap := mk0_quadFormIdeal_swap hd hsf ha ha
          (by rw [← hac_eq] at hdisc'; exact hdisc')
        have hf_eq : gaussFormToClass hd hsf f = ClassGroup.mk0 (quadFormIdeal hd hsf ha (-b')) :=
          rfl
        rw [hf_eq, ← hswap, hshift_mk0]
      · let f : GaussReducedForm d :=
          { a := a
            b := b'
            c := c'
            discr_eq := hdisc'
            a_pos := ha
            a_le_c := ha_le_c'
            neg_a_lt_b := hb'_gt
            b_le_a := hb'_le
            nonneg_b_of_a_eq_c := fun hac => by omega }
        refine ⟨f, ?_⟩
        have hf_eq : gaussFormToClass hd hsf f = ClassGroup.mk0 (quadFormIdeal hd hsf ha b') :=
          rfl
        rw [hf_eq, hshift_mk0]
/-- Every nonzero integral ideal `I : (Ideal (𝓞 (ℚ(√d))))⁰` is equivalent in `ClassGroup` to
`quadFormIdeal hd hsf ha b` for some positive-definite triple `(a, b, c)` of discriminant
`imagQuadDiscr d`. -/
private theorem exists_triple_of_ideal {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ∀ I : (Ideal (NumberField.RingOfIntegers (ImagQuadField d)))⁰,
      ∃ (a b c : ℤ) (ha : 0 < a),
        b ^ 2 - 4 * a * c = imagQuadDiscr d ∧
          ClassGroup.mk0 I = ClassGroup.mk0 (quadFormIdeal hd hsf ha b) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  let basis := (exists_imagQuadIntBasis hd hsf).choose
  have hspec := (exists_imagQuadIntBasis hd hsf).choose_spec
  have hrepr_coord : ∀ u v : ℤ,
      basis.repr (u • basis 0 + v • basis 1) 0 = u ∧
        basis.repr (u • basis 0 + v • basis 1) 1 = v := by
    intro u v
    rw [map_add, map_smul, map_smul, basis.repr_self, basis.repr_self]
    simp
  have hrepr_sum : ∀ z : R, z = (basis.repr z 0) • basis 0 + (basis.repr z 1) • basis 1 := by
    intro z
    have h := (basis.sum_repr z).symm
    rw [Fin.sum_univ_two] at h
    exact h
  let p_ω : ℤ := if d % 4 = 1 then (d - 1) / 4 else d
  let q_ω : ℤ := if d % 4 = 1 then 1 else 0
  have hω_sq : basis 1 * basis 1 = p_ω • basis 0 + q_ω • basis 1 := by
    apply IsFractionRing.injective R (ImagQuadField d)
    rw [zsmul_eq_mul, zsmul_eq_mul, hspec.1, mul_one]
    simp only [map_mul, map_add, map_intCast]
    change ((basis 1 : R) : ImagQuadField d) * ((basis 1 : R) : ImagQuadField d) =
      (p_ω : ImagQuadField d) + (q_ω : ImagQuadField d) * ((basis 1 : R) : ImagQuadField d)
    rw [hspec.2]
    dsimp [p_ω, q_ω]
    unfold imagQuadGenVal
    split_ifs with hd1
    · have hm : 4 * ((d - 1) / 4) = d - 1 :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
      have hmQ : (((d - 1) / 4 : ℤ) : ℚ) = ((d : ℚ) - 1) / 4 := by
        have : (4 : ℚ) * (((d - 1) / 4 : ℤ) : ℚ) = (d : ℚ) - 1 := by exact_mod_cast hm
        linarith
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        rw [hmQ]; ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        ring
    · ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        ring
  intro I
  have hI_ne_bot : (I : Ideal R) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  obtain ⟨z_ne, hz_ne_mem, hz_ne_zero⟩ : ∃ z ∈ (I : Ideal R), z ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hI_ne_bot
    ext z
    simp only [Ideal.mem_bot]
    exact ⟨hall z, fun h => h.symm ▸ (I : Ideal R).zero_mem⟩
  obtain ⟨M, hM_norm⟩ := exists_nat_imagQuadNormQ hd hsf z_ne
  have hM_pos : 0 < M := by
    have hpos : (0 : ℚ) < (M : ℚ) := by
      rw [← hM_norm]
      refine lt_of_le_of_ne (imagQuadNormQ_nonneg hd _) fun h => hz_ne_zero (Subtype.ext ?_)
      exact (imagQuadNormQ_eq_zero_iff hd _).mp h.symm
    exact_mod_cast hpos
  have hM_mem : ((M : ℤ) : R) ∈ (I : Ideal R) := by
    let c₀ : ℤ := basis.repr z_ne 0
    let c₁ : ℤ := basis.repr z_ne 1
    let t : ℤ := if d % 4 = 1 then 2 * c₀ + c₁ else 2 * c₀
    have hprod_M : z_ne * ((t : R) - z_ne) = ((M : ℤ) : R) := by
      apply IsFractionRing.injective R (ImagQuadField d)
      have hzK : (z_ne : ImagQuadField d) =
          (c₀ : ImagQuadField d) + (c₁ : ImagQuadField d) * imagQuadGenVal d := by
        conv_lhs => rw [hrepr_sum z_ne]
        rw [zsmul_eq_mul, zsmul_eq_mul, hspec.1, mul_one]
        push_cast
        have h1 : (Algebra.cast (basis 1) : ImagQuadField d) = imagQuadGenVal d := hspec.2
        rw [h1]
        simp [c₀, c₁]
      simp only [map_mul, map_sub]
      change (z_ne : ImagQuadField d) * ((t : ImagQuadField d) - (z_ne : ImagQuadField d)) =
        (M : ImagQuadField d)
      have hMQ : (M : ℚ) = imagQuadNormQ d (z_ne : ImagQuadField d) := hM_norm.symm
      rw [hzK]
      dsimp [t]
      unfold imagQuadNormQ at hMQ
      rw [hzK] at hMQ
      unfold imagQuadGenVal at hMQ ⊢
      split_ifs at hMQ ⊢ with hd1
      · ext
        · simp only [MonoidHom.coe_mk, OneHom.coe_mk,
            QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            imagQuad_intCast_re, imagQuad_intCast_im,
            show ((M : ImagQuadField d)).re = (M : ℚ) from imagQuad_intCast_re d (M : ℤ)] at hMQ ⊢
          push_cast at hMQ ⊢
          linarith
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            imagQuad_intCast_re, imagQuad_intCast_im,
            show ((M : ImagQuadField d)).im = 0 from imagQuad_intCast_im d (M : ℤ)]
          push_cast
          ring
      · ext
        · simp only [MonoidHom.coe_mk, OneHom.coe_mk,
            QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            imagQuad_intCast_re, imagQuad_intCast_im,
            show ((M : ImagQuadField d)).re = (M : ℚ) from imagQuad_intCast_re d (M : ℤ)] at hMQ ⊢
          push_cast at hMQ ⊢
          linarith
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            imagQuad_intCast_re, imagQuad_intCast_im,
            show ((M : ImagQuadField d)).im = 0 from imagQuad_intCast_im d (M : ℤ)]
          push_cast
          ring
    rw [← hprod_M]
    exact (I : Ideal R).mul_mem_right _ hz_ne_mem
  have hex_v : ∃ v : ℕ, 0 < v ∧ ∃ u : ℤ, u • basis 0 + (v : ℤ) • basis 1 ∈ (I : Ideal R) := by
    refine ⟨M, hM_pos, 0, ?_⟩
    rw [zero_smul, zero_add, zsmul_eq_mul]
    exact (I : Ideal R).mul_mem_right (basis 1) hM_mem
  let v₀ : ℕ := Nat.find hex_v
  have hv₀_spec := Nat.find_spec hex_v
  have hv₀_pos : 0 < v₀ := hv₀_spec.1
  obtain ⟨u₀, hw₀_mem⟩ := hv₀_spec.2
  let w₀ : R := u₀ • basis 0 + (v₀ : ℤ) • basis 1
  have hdvd_v : ∀ z ∈ (I : Ideal R), (v₀ : ℤ) ∣ basis.repr z 1 := by
    intro z hz
    let v : ℤ := basis.repr z 1
    let q : ℤ := v / (v₀ : ℤ)
    let r : ℤ := v % (v₀ : ℤ)
    have hdiv : (v₀ : ℤ) * q + r = v := Int.mul_ediv_add_emod v (v₀ : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg v (by omega)
    have hr_lt : r < (v₀ : ℤ) := Int.emod_lt_of_pos v (by omega)
    have hrem_mem : (basis.repr z 0 - q * u₀) • basis 0 + r • basis 1 ∈ (I : Ideal R) := by
      have heq : (basis.repr z 0 - q * u₀) • basis 0 + r • basis 1 = z - (q : R) * w₀ := by
        conv_rhs => rw [hrepr_sum z]
        dsimp [w₀]
        have hr_eq : r = v - q * (v₀ : ℤ) := by linarith
        rw [hr_eq]
        simp only [zsmul_eq_mul]
        push_cast
        ring
      rw [heq]
      exact (I : Ideal R).sub_mem hz ((I : Ideal R).mul_mem_left (q : R) hw₀_mem)
    by_cases hr0 : r = 0
    · exact Int.dvd_of_emod_eq_zero hr0
    · exfalso
      have hr_pos : 0 < r.toNat := by omega
      have hr_nat_lt : r.toNat < v₀ := by omega
      have hr_cast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nn
      exact Nat.find_min hex_v hr_nat_lt ⟨hr_pos, basis.repr z 0 - q * u₀, by rwa [hr_cast]⟩
  have hdvd_u₀ : (v₀ : ℤ) ∣ u₀ := by
    have hw1_mem : w₀ * basis 1 ∈ (I : Ideal R) := (I : Ideal R).mul_mem_right _ hw₀_mem
    have hw1_eq : w₀ * basis 1 =
        ((v₀ : ℤ) * p_ω) • basis 0 + (u₀ + (v₀ : ℤ) * q_ω) • basis 1 := by
      dsimp [w₀]
      rw [add_mul, smul_mul_assoc, hspec.1, one_mul, smul_mul_assoc, hω_sq, ← hspec.1]
      simp only [zsmul_eq_mul]
      push_cast
      ring
    have hdvd_sum := hdvd_v (w₀ * basis 1) hw1_mem
    rw [hw1_eq, (hrepr_coord _ _).2] at hdvd_sum
    obtain ⟨m, hm⟩ := hdvd_sum
    exact ⟨m - q_ω, by linarith⟩
  let k₀ : ℤ := u₀ / (v₀ : ℤ)
  have hk₀ : (v₀ : ℤ) * k₀ = u₀ := Int.mul_ediv_cancel' hdvd_u₀
  have hdvd_all : ∀ z ∈ (I : Ideal R), ∃ z' : R, z = ((v₀ : ℤ) : R) * z' := by
    intro z hz
    obtain ⟨y, hy⟩ := hdvd_v z hz
    let diff : ℤ := basis.repr z 0 - y * u₀
    have hdiff_mem : (diff • basis 0) * basis 1 ∈ (I : Ideal R) := by
      have h0_mem : diff • basis 0 ∈ (I : Ideal R) := by
        have heq : diff • basis 0 = z - (y : R) * w₀ := by
          conv_rhs => rw [hrepr_sum z]
          rw [hy]
          dsimp [diff, w₀]
          simp only [zsmul_eq_mul]
          push_cast
          ring
        rw [heq]
        exact (I : Ideal R).sub_mem hz ((I : Ideal R).mul_mem_left (y : R) hw₀_mem)
      exact (I : Ideal R).mul_mem_right _ h0_mem
    have hdiff_eq : (diff • basis 0) * basis 1 = (0 : ℤ) • basis 0 + diff • basis 1 := by
      rw [hspec.1, zsmul_eq_mul, mul_one, zero_smul, zero_add, zsmul_eq_mul]
    have hdvd_diff := hdvd_v _ hdiff_mem
    rw [hdiff_eq, (hrepr_coord 0 diff).2] at hdvd_diff
    obtain ⟨x₀, hx₀⟩ := hdvd_diff
    refine ⟨(x₀ + y * k₀) • basis 0 + y • basis 1, ?_⟩
    conv_lhs => rw [hrepr_sum z]
    have h0_eq : basis.repr z 0 = (v₀ : ℤ) * (x₀ + y * k₀) := by
      dsimp [diff] at hx₀
      linear_combination hx₀ - y * hk₀
    rw [h0_eq, hy]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  let I' : Ideal R :=
    { carrier := {z' : R | ((v₀ : ℤ) : R) * z' ∈ (I : Ideal R)}
      add_mem' := by
        intro z₁ z₂ hz₁ hz₂
        change ((v₀ : ℤ) : R) * (z₁ + z₂) ∈ (I : Ideal R)
        rw [mul_add]
        exact (I : Ideal R).add_mem hz₁ hz₂
      zero_mem' := by change ((v₀ : ℤ) : R) * 0 ∈ (I : Ideal R); simp
      smul_mem' := by
        intro r z' hz'
        change ((v₀ : ℤ) : R) * (r * z') ∈ (I : Ideal R)
        rw [show ((v₀ : ℤ) : R) * (r * z') = r * (((v₀ : ℤ) : R) * z') by ring]
        exact (I : Ideal R).mul_mem_left r hz' }
  have hspan_I' : Ideal.span {(1 : R)} * (I : Ideal R) =
      Ideal.span {((v₀ : ℤ) : R)} * I' := by
    rw [Ideal.span_singleton_one, Ideal.top_mul]
    apply le_antisymm
    · intro z hz
      obtain ⟨z', rfl⟩ := hdvd_all z hz
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hz
    · rw [Ideal.mul_le]
      intro u hu z' hz'
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
      rw [show (r * ((v₀ : ℤ) : R)) * z' = r * (((v₀ : ℤ) : R) * z') by ring]
      exact (I : Ideal R).mul_mem_left r hz'
  have hM_I' : ((M : ℤ) : R) ∈ I' := by
    change ((v₀ : ℤ) : R) * ((M : ℤ) : R) ∈ (I : Ideal R)
    exact (I : Ideal R).mul_mem_left _ hM_mem
  have hex_a : ∃ n : ℕ, 0 < n ∧ ((n : ℤ) : R) ∈ I' := ⟨M, hM_pos, hM_I'⟩
  let a_nat : ℕ := Nat.find hex_a
  have ha_spec := Nat.find_spec hex_a
  let a : ℤ := (a_nat : ℤ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr ha_spec.1
  have ha_mem : (a : R) ∈ I' := ha_spec.2
  have hdvd_a : ∀ m : ℤ, (m : R) ∈ I' → a ∣ m := by
    intro m hm
    let q : ℤ := m / a
    let r : ℤ := m % a
    have hdiv : a * q + r = m := Int.mul_ediv_add_emod m a
    have hr_nn : 0 ≤ r := Int.emod_nonneg m ha_pos.ne'
    have hr_lt : r < a := Int.emod_lt_of_pos m ha_pos
    have hr_mem : (r : R) ∈ I' := by
      have heq : (r : R) = (m : R) - (q : R) * (a : R) := by
        have : r = m - q * a := by linarith
        rw [this, Int.cast_sub, Int.cast_mul]
      rw [heq]
      exact I'.sub_mem hm (I'.mul_mem_left (q : R) ha_mem)
    by_cases hr0 : r = 0
    · exact Int.dvd_of_emod_eq_zero hr0
    · exfalso
      have hr_pos : 0 < r.toNat := by omega
      have hr_nat_lt : r.toNat < a_nat := by omega
      have hr_cast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nn
      exact Nat.find_min hex_a hr_nat_lt ⟨hr_pos, by rwa [hr_cast]⟩
  let b : ℤ := if d % 4 = 1 then 2 * k₀ + 1 else 2 * k₀
  have hshift_b : gaussThetaShift d b = k₀ := by
    dsimp [b]; unfold gaussThetaShift; split_ifs <;> omega
  have hθ_eq : gaussThetaInt hd hsf b = k₀ • basis 0 + basis 1 := by
    unfold gaussThetaInt; rw [hshift_b]
  have hθ_I' : gaussThetaInt hd hsf b ∈ I' := by
    change ((v₀ : ℤ) : R) * gaussThetaInt hd hsf b ∈ (I : Ideal R)
    have heq : ((v₀ : ℤ) : R) * gaussThetaInt hd hsf b = w₀ := by
      rw [hθ_eq]
      dsimp [w₀]
      rw [← hk₀]
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [heq]
    exact hw₀_mem
  have hI'_eq : I' = quadFormRawIdeal hd hsf a b := by
    apply le_antisymm
    · intro z hz
      let r₀ : ℤ := basis.repr z 0
      let r₁ : ℤ := basis.repr z 1
      have hdiff_I' : ((r₀ - r₁ * k₀ : ℤ) : R) ∈ I' := by
        have heq : ((r₀ - r₁ * k₀ : ℤ) : R) = z - (r₁ : R) * gaussThetaInt hd hsf b := by
          rw [Int.cast_sub, Int.cast_mul]
          conv_rhs => rw [hrepr_sum z, hθ_eq]
          rw [hspec.1]
          dsimp only [r₀, r₁]
          simp only [zsmul_eq_mul, mul_one]
          ring
        rw [heq]
        exact I'.sub_mem hz (I'.mul_mem_left (r₁ : R) hθ_I')
      obtain ⟨x, hx⟩ := hdvd_a (r₀ - r₁ * k₀) hdiff_I'
      have hz_lin : z = (x : R) * (a : R) + (r₁ : R) * gaussThetaInt hd hsf b := by
        conv_lhs => rw [hrepr_sum z]
        rw [hθ_eq, hspec.1]
        have hr₀_eq : r₀ = a * x + r₁ * k₀ := by linarith
        dsimp [r₀, r₁] at hr₀_eq
        rw [hr₀_eq]
        simp only [r₁, zsmul_eq_mul, mul_one, Int.cast_add, Int.cast_mul]
        ring
      rw [hz_lin]
      refine Ideal.add_mem _ ?_ ?_
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · rw [quadFormRawIdeal, Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ha_mem
      · exact hθ_I'
  let n_θ : ℤ := if d % 4 = 1 then k₀ ^ 2 + k₀ + (1 - d) / 4 else k₀ ^ 2 - d
  have hdisc_tmp : b ^ 2 - 4 * 1 * n_θ = imagQuadDiscr d := by
    dsimp [b, n_θ]
    unfold imagQuadDiscr
    split_ifs with hd1
    · have hm : 4 * ((1 - d) / 4) = 1 - d :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
      linarith
    · ring
  have hn_θ_I' : (n_θ : R) ∈ I' := by
    have hprod_θ : gaussThetaInt hd hsf b * ((b : R) - gaussThetaInt hd hsf b) = (n_θ : R) := by
      apply IsFractionRing.injective R (ImagQuadField d)
      simp only [map_mul, map_sub]
      change ((gaussThetaInt hd hsf b : R) : ImagQuadField d) *
        ((b : ImagQuadField d) - ((gaussThetaInt hd hsf b : R) : ImagQuadField d)) =
        (n_θ : ImagQuadField d)
      rw [coe_gaussThetaInt hd hsf hdisc_tmp, mul_sub,
        gaussThetaVal_mul_self hdisc_tmp]
      push_cast
      ring
    rw [← hprod_θ]
    exact I'.mul_mem_right _ hθ_I'
  obtain ⟨c, hc⟩ := hdvd_a n_θ hn_θ_I'
  have hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d := by
    have : a * c = 1 * n_θ := by linarith
    rw [show 4 * a * c = 4 * 1 * n_θ by linarith]
    exact hdisc_tmp
  have hv₀_ne : ((v₀ : ℤ) : R) ≠ 0 := by
    intro h0
    have hre : ((v₀ : ℤ) : ℚ) = 0 := congrArg QuadraticAlgebra.re (congrArg Subtype.val h0)
    have : (v₀ : ℤ) = 0 := by exact_mod_cast hre
    omega
  refine ⟨a, b, c, ha_pos, hdisc, ?_⟩
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨1, ((v₀ : ℤ) : R), one_ne_zero, hv₀_ne, ?_⟩
  change Ideal.span {(1 : R)} * (I : Ideal R) =
    Ideal.span {((v₀ : ℤ) : R)} * quadFormRawIdeal hd hsf a b
  rwa [← hI'_eq]
/-- `gaussFormToClass` is surjective: every ideal class in `ClassGroup (𝓞 (ℚ(√d)))` is
represented by a Gauss reduced binary quadratic form. -/
theorem gaussFormToClass_surjective {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    Function.Surjective (gaussFormToClass hd hsf) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  intro cl
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective cl
  obtain ⟨a, b, c, ha, hdisc, hmk0⟩ := exists_triple_of_ideal hd hsf I
  obtain ⟨f, hf⟩ := exists_gaussReducedForm_of_triple hd hsf a.natAbs ha rfl hdisc
  exact ⟨f, hf.trans hmk0.symm⟩

/-- `gaussFormToClass` is a bijection between `GaussReducedForm d` and
`ClassGroup (𝓞 (ℚ(√d)))`. -/
theorem gaussFormToClass_bijective {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    Function.Bijective (gaussFormToClass hd hsf) :=
  ⟨gaussFormToClass_injective hd hsf, gaussFormToClass_surjective hd hsf⟩

/-- Exact Gauss equivalence between reduced positive-definite binary quadratic forms of fundamental
discriminant `imagQuadDiscr d` and the ideal class group `ClassGroup (𝓞 (ℚ(√d)))`. -/
noncomputable def gaussReducedFormEquivClassGroup {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    letI := imagQuadField_fact hd
    GaussReducedForm d ≃ ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) :=
  Equiv.ofBijective (gaussFormToClass hd hsf) (gaussFormToClass_bijective hd hsf)

/-- Explicit Gauss reduced-ideal cross-section `ClassGroup (𝓞 (ℚ(√d))) → (FractionalIdeal R⁰ K)ˣ`
mapping each ideal class to the invertible fractional ideal of its unique Gauss reduced form. -/
noncomputable def gaussClassSection {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) →
      (FractionalIdeal (NumberField.RingOfIntegers (ImagQuadField d))⁰ (ImagQuadField d))ˣ :=
  letI := imagQuadField_fact hd
  letI := imagQuadField_numberField hd
  fun cl =>
    FractionalIdeal.mk0 (ImagQuadField d)
      (gaussFormIdeal hd hsf ((gaussReducedFormEquivClassGroup hd hsf).symm cl))

/-- `gaussClassSection` is a right inverse to `ClassGroup.mk (ImagQuadField d)`. -/
theorem mk_gaussClassSection {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ∀ cl, ClassGroup.mk (ImagQuadField d) (gaussClassSection hd hsf cl) = cl := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  intro cl
  unfold gaussClassSection
  rw [ClassGroup.mk_mk0]
  exact (gaussReducedFormEquivClassGroup hd hsf).apply_symm_apply cl

/-- The principal Gauss reduced binary quadratic form `(1, 1, (1 - d)/4)` (when `d ≡ 1 (mod 4)`) or
`(1, 0, -d)` (when `d ≢ 1 (mod 4)`). -/
def principalGaussReducedForm {d : ℤ} (hd : d < 0) : GaussReducedForm d :=
  if hd1 : d % 4 = 1 then
    { a := 1
      b := 1
      c := (1 - d) / 4
      discr_eq := by
        unfold imagQuadDiscr
        simp only [hd1, ↓reduceIte]
        have hm : 4 * ((1 - d) / 4) = 1 - d :=
          Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
        linarith
      a_pos := by decide
      a_le_c := by omega
      neg_a_lt_b := by decide
      b_le_a := by decide
      nonneg_b_of_a_eq_c := fun _ => by decide }
  else
    { a := 1
      b := 0
      c := -d
      discr_eq := by
        unfold imagQuadDiscr
        simp only [hd1, ↓reduceIte]
        ring
      a_pos := by decide
      a_le_c := by omega
      neg_a_lt_b := by decide
      b_le_a := by decide
      nonneg_b_of_a_eq_c := fun _ => by decide }

/-- The principal Gauss reduced form maps to the trivial class `1 ∈ ClassGroup (𝓞 (ℚ(√d)))`. -/
theorem gaussFormToClass_principal {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    gaussFormToClass hd hsf (principalGaussReducedForm hd) = 1 := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  have ha1 : (principalGaussReducedForm hd).a = 1 := by
    unfold principalGaussReducedForm; split_ifs <;> rfl
  have htop : gaussFormIdeal hd hsf (principalGaussReducedForm hd) = 1 := by
    apply Subtype.ext
    change quadFormRawIdeal hd hsf (principalGaussReducedForm hd).a
      (principalGaussReducedForm hd).b = (1 : Ideal _)
    rw [Ideal.one_eq_top, Ideal.eq_top_iff_one, ha1]
    unfold quadFormRawIdeal
    rw [← Int.cast_one]
    exact Ideal.subset_span (Set.mem_insert _ _)
  unfold gaussFormToClass
  rw [htop, map_one]

/-- A Gauss reduced form represents the trivial ideal class if and only if it equals
`principalGaussReducedForm hd` (equivalently, if and only if `f.a = 1`). -/
theorem gaussFormToClass_eq_one_iff {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (f : GaussReducedForm d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    gaussFormToClass hd hsf f = 1 ↔ f = principalGaussReducedForm hd := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  rw [← gaussFormToClass_principal hd hsf]
  exact (gaussFormToClass_injective hd hsf).eq_iff

/-- A Gauss reduced form has `f.a = 1` if and only if `f = principalGaussReducedForm hd`. -/
theorem gaussReducedForm_a_eq_one_iff {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (f : GaussReducedForm d) :
    f.a = 1 ↔ f = principalGaussReducedForm hd := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  constructor
  · intro ha1
    rw [← gaussFormToClass_eq_one_iff hd hsf f]
    have htop : gaussFormIdeal hd hsf f = 1 := by
      apply Subtype.ext
      change quadFormRawIdeal hd hsf f.a f.b = (1 : Ideal _)
      rw [Ideal.one_eq_top, Ideal.eq_top_iff_one, ha1]
      unfold quadFormRawIdeal
      rw [← Int.cast_one]
      exact Ideal.subset_span (Set.mem_insert _ _)
    unfold gaussFormToClass
    rw [htop, map_one]
  · rintro rfl
    unfold principalGaussReducedForm
    split_ifs <;> rfl

end TruthMines.CohenLenstraImaginaryQuadratic
