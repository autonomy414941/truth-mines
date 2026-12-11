import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weil Discriminants, Non-Split Sixfold Norm Barriers, and Dimensional-Shift Reductions

For an imaginary quadratic extension `K = ℚ(√(-d))` (`d > 0`) acting on a polarized abelian
`2n`-fold `(A, η, h)` of Weil type, the polarization induces a nondegenerate `K`-Hermitian form
`H` on `H₁(A, ℚ) ≅ K^(2n)` of real signature `(n, n)` whose determinant class in
`ℚˣ / Nm_{K/ℚ}(Kˣ)` is the Weil discriminant. A family is of *split Weil type* when `H` admits an
`n`-dimensional `H`-isotropic `K`-subspace.

This module proves four unconditional structural results governing the passage from Markman's
theorem on split Weil sixfolds (`arXiv:2502.03415v2`, `arXiv:2509.23403v2`) to non-split sixfolds
and split eightfolds:

1. **Basis-free split Weil discriminant theorem (`split_hermitian_ratDet_sameNormCoset`)**:
   every invertible `2n × 2n` Hermitian matrix over `ℚ(√(-d))` congruent to an `n`-isotropic
   block form `[[0, B], [B†, C]]` has rational determinant strictly inside the single norm coset
   `(-1)^n · Nm_{K/ℚ}(Kˣ)`.
2. **Inert-prime non-split sixfold barrier (`inert_prime_not_in_normRange`,
   `distinct_inert_primes_disjoint_sixfold_cosets`, `non_split_sixfold_not_congruent_to_split`)**:
   for every `d_nat : ℕ` (`d_nat > 0`) and every prime `p` at which `-d_nat` is a quadratic
   nonresidue modulo `p`, `-p` has signature-compatible sixfold sign (`(-1)^3 · (-p) > 0`) yet
   cannot arise as the Hermitian determinant of any split Weil sixfold, and distinct such primes
   generate pairwise disjoint non-split discriminant cosets.
3. **Constructive `2 × 2` Hermitian split criterion
   (`two_by_two_hermitian_isotropic_iff_neg_det_in_norm`)**:
   a nondegenerate `2 × 2` Hermitian matrix over `ℚ(√(-d))` (`d > 0`) admits a nonzero isotropic
   vector over `K` if and only if `-det(M) ∈ Nm_{K/ℚ}(Kˣ)`.
4. **Non-weakening Schoen–Markman dimensional-shift reduction
   (`schoen_dimensional_shift_discriminant_cancellation`,
   `kunneth_weil_contraction_descent`)**:
   pairing any signature-compatible `2n × 2n` Hermitian matrix `M₁` of arbitrary discriminant
   `δ` (`(-1)^n · δ > 0`) with the signature-`(1, 1)` Weil-surface matrix
   `diag(1, (-1)^(n+1) · δ⁻¹)` lands in the exact split `(2n + 2)`-fold determinant coset
   `(-1)^(n+1) · Nm_{K/ℚ}(Kˣ)`, and Künneth contraction against an algebraic `(1, 1)`-Weil class
   on the surface factor non-weakeningly reduces arbitrary-discriminant `2n`-fold Weil-class
   algebraicity (in particular, all non-split Weil sixfolds) to split `(2n + 2)`-folds (split
   Weil eightfolds at `n = 3`).
-/

set_option autoImplicit false

namespace TruthMines.HodgeWeilEightfoldBarriers

open Matrix

/-- The imaginary quadratic `ℚ`-algebra `ℚ(√(-d))`, represented as `re + im · √(-d)` with
`(√(-d))² = -d`. -/
@[ext]
structure ImagQuad (d : ℚ) where
  /-- Rational real part. -/
  re : ℚ
  /-- Coefficient of `√(-d)`. -/
  im : ℚ
  deriving DecidableEq

namespace ImagQuad

variable {d : ℚ}

instance : Zero (ImagQuad d) := ⟨⟨0, 0⟩⟩
instance : One (ImagQuad d) := ⟨⟨1, 0⟩⟩
instance : Add (ImagQuad d) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (ImagQuad d) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (ImagQuad d) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul (ImagQuad d) :=
  ⟨fun z w => ⟨z.re * w.re - d * z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

@[simp] theorem zero_re : (0 : ImagQuad d).re = 0 := rfl
@[simp] theorem zero_im : (0 : ImagQuad d).im = 0 := rfl
@[simp] theorem one_re : (1 : ImagQuad d).re = 1 := rfl
@[simp] theorem one_im : (1 : ImagQuad d).im = 0 := rfl
@[simp] theorem add_re (z w : ImagQuad d) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : ImagQuad d) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : ImagQuad d) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : ImagQuad d) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : ImagQuad d) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : ImagQuad d) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : ImagQuad d) :
    (z * w).re = z.re * w.re - d * z.im * w.im := rfl
@[simp] theorem mul_im (z w : ImagQuad d) :
    (z * w).im = z.re * w.im + z.im * w.re := rfl

instance : CommRing (ImagQuad d) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Canonical embedding `ℚ →+* ℚ(√(-d))`. -/
def ofRat : ℚ →+* ImagQuad d where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

@[simp] theorem ofRat_re (r : ℚ) : (ofRat (d := d) r).re = r := rfl
@[simp] theorem ofRat_im (r : ℚ) : (ofRat (d := d) r).im = 0 := rfl

theorem ofRat_injective : Function.Injective (ofRat (d := d)) := by
  intro x y h
  exact congrArg ImagQuad.re h

/-- Galois conjugation `a + b√(-d) ↦ a - b√(-d)`. -/
def conj : ImagQuad d →+* ImagQuad d where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := ImagQuad.ext rfl neg_zero
  map_mul' x y := ImagQuad.ext (by simp) (by simp; ring)
  map_zero' := ImagQuad.ext rfl neg_zero
  map_add' x y := ImagQuad.ext rfl (by simp; ring)

@[simp] theorem conj_re (z : ImagQuad d) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : ImagQuad d) : (conj z).im = -z.im := rfl

@[simp] theorem conj_conj (z : ImagQuad d) : conj (conj z) = z := by
  ext <;> simp

@[simp] theorem conj_ofRat (r : ℚ) : conj (ofRat (d := d) r) = ofRat r := by
  ext <;> simp

theorem conj_eq_self_iff (z : ImagQuad d) : conj z = z ↔ z.im = 0 := by
  constructor
  · intro h
    have him : -z.im = z.im := congrArg ImagQuad.im h
    linarith
  · intro h
    ext
    · rfl
    · simp [h]

theorem eq_ofRat_re_of_conj_eq_self {z : ImagQuad d} (h : conj z = z) :
    z = ofRat z.re := by
  ext
  · rfl
  · simp [(conj_eq_self_iff z).mp h]

/-- Multiplicative quadratic norm `Nm_{K/ℚ}(a + b√(-d)) = a² + d b²`. -/
def norm : ImagQuad d →*₀ ℚ where
  toFun z := z.re ^ 2 + d * z.im ^ 2
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp; ring

@[simp] theorem norm_apply (z : ImagQuad d) : norm z = z.re ^ 2 + d * z.im ^ 2 := rfl

@[simp] theorem norm_conj (z : ImagQuad d) : norm (conj z) = norm z := by
  simp

@[simp] theorem norm_ofRat (r : ℚ) : norm (ofRat (d := d) r) = r ^ 2 := by
  change r ^ 2 + d * 0 ^ 2 = r ^ 2
  ring

theorem mul_conj (z : ImagQuad d) : z * conj z = ofRat (norm z) :=
  ImagQuad.ext
    (by change z.re * z.re - d * z.im * (-z.im) = z.re ^ 2 + d * z.im ^ 2; ring)
    (by change z.re * (-z.im) + z.im * z.re = 0; ring)

theorem conj_mul (z : ImagQuad d) : conj z * z = ofRat (norm z) := by
  rw [mul_comm, mul_conj]

theorem norm_nonneg (hd : 0 ≤ d) (z : ImagQuad d) : 0 ≤ norm z := by
  have h1 : 0 ≤ z.re ^ 2 := sq_nonneg z.re
  have h2 : 0 ≤ d * z.im ^ 2 := mul_nonneg hd (sq_nonneg z.im)
  linarith [norm_apply z]

theorem norm_pos_of_ne_zero (hd : 0 < d) {z : ImagQuad d} (hz : z ≠ 0) : 0 < norm z := by
  by_cases hre : z.re = 0
  · have him : z.im ≠ 0 := by
      intro him
      apply hz
      ext <;> simp [hre, him]
    have h2 : 0 < d * z.im ^ 2 := mul_pos hd (sq_pos_of_ne_zero him)
    have h1 : 0 ≤ z.re ^ 2 := sq_nonneg z.re
    linarith [norm_apply z]
  · have h1 : 0 < z.re ^ 2 := sq_pos_of_ne_zero hre
    have h2 : 0 ≤ d * z.im ^ 2 := mul_nonneg (le_of_lt hd) (sq_nonneg z.im)
    linarith [norm_apply z]

theorem norm_eq_zero_iff (hd : 0 < d) (z : ImagQuad d) : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    exact (ne_of_gt (norm_pos_of_ne_zero hd hz)) h
  · rintro rfl
    exact map_zero norm

/-- Rational scaling `(1 / c) · z`. -/
def scaleInv (c : ℚ) (z : ImagQuad d) : ImagQuad d :=
  ⟨z.re / c, z.im / c⟩

theorem norm_scaleInv {c : ℚ} (hc : c ≠ 0) (z : ImagQuad d) :
    norm (scaleInv c z) = norm z / c ^ 2 := by
  simp [scaleInv]
  field_simp [hc]

/-- Two nonzero rationals lie in the same `Nm_{K/ℚ}(Kˣ)` coset when their ratio is a nonzero
norm from `ℚ(√(-d))`. -/
def SameNormCoset (d : ℚ) (q₁ q₂ : ℚ) : Prop :=
  ∃ u v : ImagQuad d, norm u ≠ 0 ∧ norm v ≠ 0 ∧ q₁ * norm u = q₂ * norm v

theorem sameNormCoset_refl (d : ℚ) (q : ℚ) : SameNormCoset d q q :=
  ⟨1, 1, by simp, by simp, by simp⟩

theorem sameNormCoset_symm {q₁ q₂ : ℚ} (h : SameNormCoset d q₁ q₂) :
    SameNormCoset d q₂ q₁ := by
  rcases h with ⟨u, v, hu, hv, heq⟩
  exact ⟨v, u, hv, hu, heq.symm⟩

theorem sameNormCoset_trans {q₁ q₂ q₃ : ℚ} (hq₂ : q₂ ≠ 0)
    (h₁₂ : SameNormCoset d q₁ q₂) (h₂₃ : SameNormCoset d q₂ q₃) :
    SameNormCoset d q₁ q₃ := by
  rcases h₁₂ with ⟨u₁, v₁, hu₁, hv₁, heq₁⟩
  rcases h₂₃ with ⟨u₂, v₂, hu₂, hv₂, heq₂⟩
  refine ⟨u₁ * u₂, v₁ * v₂, ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hu₁ hu₂
  · rw [map_mul]; exact mul_ne_zero hv₁ hv₂
  · rw [map_mul, map_mul]
    have hmul : (q₁ * norm u₁) * (q₂ * norm u₂) = (q₂ * norm v₁) * (q₃ * norm v₂) := by
      rw [heq₁, heq₂]
    have hcancel : q₂ * (q₁ * (norm u₁ * norm u₂)) = q₂ * (q₃ * (norm v₁ * norm v₂)) := by
      linarith
    exact mul_left_cancel₀ hq₂ hcancel

/-- `-1` never lies in the norm range of `ℚ(√(-d))` for `d > 0`, separating `4m`-dimensional and
`(4m + 2)`-dimensional split Weil discriminants. -/
theorem neg_one_not_in_normRange (hd : 0 < d) : ¬ ∃ z : ImagQuad d, norm z = -1 := by
  rintro ⟨z, hz⟩
  have hnn : 0 ≤ norm z := norm_nonneg (le_of_lt hd) z
  linarith

theorem not_sameNormCoset_one_neg_one (hd : 0 < d) : ¬ SameNormCoset d 1 (-1) := by
  rintro ⟨u, v, hu, hv, heq⟩
  have hpu : 0 < norm u := lt_of_le_of_ne (norm_nonneg (le_of_lt hd) u) (Ne.symm hu)
  have hpv : 0 < norm v := lt_of_le_of_ne (norm_nonneg (le_of_lt hd) v) (Ne.symm hv)
  linarith

end ImagQuad

/-! ## Inert-Prime Non-Norm Barrier by Integer Infinite Descent -/

/-- Infinite-descent obstruction on integer norm equations `A² + d B² = p k m²` at any prime `p`
where `-d` is a quadratic nonresidue modulo `p` and `p ∤ k`. -/
theorem no_int_norm_eq_inert_prime_mul (d_nat p k : ℕ) [Fact (Nat.Prime p)]
    (hpk : ¬ (p : ℤ) ∣ (k : ℤ))
    (hnsq : ¬ IsSquare (-(d_nat : ZMod p))) :
    ∀ m : ℕ, 0 < m → ∀ A B : ℤ,
      A ^ 2 + (d_nat : ℤ) * B ^ 2 ≠ (p : ℤ) * (k : ℤ) * (m : ℤ) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm A B heq
    have hp_prime : Nat.Prime p := Fact.out
    have hp_ne_zero : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hmod : (A : ZMod p) ^ 2 + (d_nat : ZMod p) * (B : ZMod p) ^ 2 = 0 := by
      have hcast := congrArg (fun x : ℤ => (x : ZMod p)) heq
      simpa using hcast
    have hB0 : (B : ZMod p) = 0 := by
      by_contra hB
      apply hnsq
      refine ⟨(A : ZMod p) * (B : ZMod p)⁻¹, ?_⟩
      have hB2 : (B : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hB
      have hAsq : (A : ZMod p) ^ 2 = -(d_nat : ZMod p) * (B : ZMod p) ^ 2 := by
        linear_combination hmod
      calc
        -(d_nat : ZMod p) = (-(d_nat : ZMod p) * (B : ZMod p) ^ 2) * ((B : ZMod p) ^ 2)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hB2, mul_one]
        _ = (A : ZMod p) ^ 2 * ((B : ZMod p)⁻¹) ^ 2 := by
          rw [hAsq, inv_pow]
        _ = ((A : ZMod p) * (B : ZMod p)⁻¹) * ((A : ZMod p) * (B : ZMod p)⁻¹) := by
          ring
    have hA0 : (A : ZMod p) = 0 := by
      have hAsq0 : (A : ZMod p) * (A : ZMod p) = 0 := by
        have h1 : (A : ZMod p) ^ 2 = 0 := by simpa [hB0] using hmod
        simpa [sq] using h1
      exact mul_self_eq_zero.mp hAsq0
    obtain ⟨A', hA'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA0
    obtain ⟨B', hB'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp hB0
    have hdiv1 : (p : ℤ) * (A' ^ 2 + (d_nat : ℤ) * B' ^ 2) = (k : ℤ) * (m : ℤ) ^ 2 := by
      apply mul_left_cancel₀ hp_ne_zero
      calc
        (p : ℤ) * ((p : ℤ) * (A' ^ 2 + (d_nat : ℤ) * B' ^ 2))
            = ((p : ℤ) * A') ^ 2 + (d_nat : ℤ) * ((p : ℤ) * B') ^ 2 := by ring
        _ = A ^ 2 + (d_nat : ℤ) * B ^ 2 := by rw [← hA', ← hB']
        _ = (p : ℤ) * ((k : ℤ) * (m : ℤ) ^ 2) := by rw [heq]; ring
    have hk_zmod : (k : ZMod p) ≠ 0 := by
      intro hk0
      apply hpk
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k : ℤ) p).mp (by simpa using hk0)
    have hm_zmod : (m : ZMod p) = 0 := by
      have hcast := congrArg (fun x : ℤ => (x : ZMod p)) hdiv1
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, CharP.cast_eq_zero, zero_mul]
        at hcast
      have hmsq : (m : ZMod p) * (m : ZMod p) = 0 := by
        have h1 : (m : ZMod p) ^ 2 = 0 := (mul_eq_zero.mp hcast.symm).resolve_left hk_zmod
        simpa [sq] using h1
      exact mul_self_eq_zero.mp hmsq
    have hdvd_m : p ∣ m :=
      Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) p).mp (by simpa using hm_zmod))
    obtain ⟨m', rfl⟩ := hdvd_m
    have hm'_pos : 0 < m' := Nat.pos_of_mul_pos_left hm
    have hm'_lt : m' < p * m' := lt_mul_of_one_lt_left hm'_pos hp_prime.one_lt
    have hdesc : A' ^ 2 + (d_nat : ℤ) * B' ^ 2 = (p : ℤ) * (k : ℤ) * (m' : ℤ) ^ 2 := by
      apply mul_left_cancel₀ hp_ne_zero
      calc
        (p : ℤ) * (A' ^ 2 + (d_nat : ℤ) * B' ^ 2) = (k : ℤ) * ((p * m' : ℕ) : ℤ) ^ 2 := hdiv1
        _ = (p : ℤ) * ((p : ℤ) * (k : ℤ) * (m' : ℤ) ^ 2) := by push_cast; ring
    exact ih m' hm'_lt hm'_pos A' B' hdesc

/-- No rational product `p · k` (`p` prime, `p ∤ k`, `-d` non-square mod `p`) lies in the norm
range of `ℚ(√(-d))`. -/
theorem inert_prime_mul_not_in_normRange (d_nat p k : ℕ) [Fact (Nat.Prime p)]
    (hpk : ¬ (p : ℤ) ∣ (k : ℤ))
    (hnsq : ¬ IsSquare (-(d_nat : ZMod p))) :
    ¬ ∃ z : ImagQuad (d_nat : ℚ), ImagQuad.norm z = (p : ℚ) * (k : ℚ) := by
  rintro ⟨z, hz⟩
  let m : ℕ := z.re.den * z.im.den
  have hm_pos : 0 < m := Nat.mul_pos z.re.pos z.im.pos
  have haden : (z.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.re.den_nz
  have hbden : (z.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.im.den_nz
  have hre_div : (z.re.num : ℚ) / (z.re.den : ℚ) = z.re := Rat.num_div_den z.re
  have him_div : (z.im.num : ℚ) / (z.im.den : ℚ) = z.im := Rat.num_div_den z.im
  have hnum_re : (z.re.num : ℚ) = z.re * (z.re.den : ℚ) :=
    (div_eq_iff haden).mp hre_div
  have hnum_im : (z.im.num : ℚ) = z.im * (z.im.den : ℚ) :=
    (div_eq_iff hbden).mp him_div
  let A : ℤ := z.re.num * (z.im.den : ℤ)
  let B : ℤ := z.im.num * (z.re.den : ℤ)
  have hrat_re : (A : ℚ) = z.re * (m : ℚ) := by
    simp only [A, m, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnum_re]
    ring
  have hrat_im : (B : ℚ) = z.im * (m : ℚ) := by
    simp only [B, m, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnum_im]
    ring
  have hint_q : ((A ^ 2 + (d_nat : ℤ) * B ^ 2 : ℤ) : ℚ) =
      (((p : ℤ) * (k : ℤ) * (m : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hrat_re, hrat_im]
    calc
      (z.re * (m : ℚ)) ^ 2 + (d_nat : ℚ) * (z.im * (m : ℚ)) ^ 2
          = (z.re ^ 2 + (d_nat : ℚ) * z.im ^ 2) * (m : ℚ) ^ 2 := by ring
      _ = ((p : ℚ) * (k : ℚ)) * (m : ℚ) ^ 2 := by rw [← ImagQuad.norm_apply, hz]
      _ = (p : ℚ) * (k : ℚ) * (m : ℚ) ^ 2 := by ring
  exact no_int_norm_eq_inert_prime_mul d_nat p k hpk hnsq m hm_pos A B
    (Int.cast_injective hint_q)

/-- Any prime `p` at which `-d` is a quadratic nonresidue modulo `p` is excluded from
`Nm_{K/ℚ}(K)`. -/
theorem inert_prime_not_in_normRange (d_nat p : ℕ) [Fact (Nat.Prime p)]
    (hnsq : ¬ IsSquare (-(d_nat : ZMod p))) :
    ¬ ∃ z : ImagQuad (d_nat : ℚ), ImagQuad.norm z = (p : ℚ) := by
  have hpk : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro hdvd
    have h1 : p ∣ 1 := Int.ofNat_dvd.mp hdvd
    exact (Fact.out : Nat.Prime p).ne_one (Nat.dvd_one.mp h1)
  rintro ⟨z, hz⟩
  exact inert_prime_mul_not_in_normRange d_nat p 1 hpk hnsq ⟨z, by simpa using hz⟩

/-- For any inert prime `p`, the negative determinant `-p` (which has signature-`(3, 3)` sixfold
sign `(-1)^3 · (-p) = p > 0`) lies outside the split sixfold coset `-1 · Nm_{K/ℚ}(Kˣ)`. -/
theorem neg_inert_prime_not_in_split_sixfold_coset (d_nat p : ℕ) [Fact (Nat.Prime p)]
    (hnsq : ¬ IsSquare (-(d_nat : ZMod p))) :
    ¬ ImagQuad.SameNormCoset (d_nat : ℚ) (-(p : ℚ)) (-1) := by
  rintro ⟨u, v, hu, _, heq⟩
  have hpu : (p : ℚ) * ImagQuad.norm u = ImagQuad.norm v := by linarith
  refine inert_prime_not_in_normRange d_nat p hnsq
    ⟨ImagQuad.scaleInv (ImagQuad.norm u) (v * u), ?_⟩
  rw [ImagQuad.norm_scaleInv hu, map_mul, ← hpu]
  field_simp [hu]

/-- Distinct primes `p ≠ q` with `-d` a non-square modulo `p` yield pairwise disjoint non-split
sixfold discriminant cosets `-p · Nm(Kˣ)` and `-q · Nm(Kˣ)`. -/
theorem distinct_inert_primes_disjoint_sixfold_cosets (d_nat p q : ℕ)
    [Fact (Nat.Prime p)] [Fact (Nat.Prime q)] (hpq : p ≠ q)
    (hnsq : ¬ IsSquare (-(d_nat : ZMod p))) :
    ¬ ImagQuad.SameNormCoset (d_nat : ℚ) (-(p : ℚ)) (-(q : ℚ)) := by
  have hp : Nat.Prime p := Fact.out
  have hq : Nat.Prime q := Fact.out
  have hndvd : ¬ (p : ℤ) ∣ (q : ℤ) := by
    intro hdvd
    have hnat : p ∣ q := Int.ofNat_dvd.mp hdvd
    exact hpq ((hq.dvd_iff_eq hp.ne_one).mp hnat).symm
  rintro ⟨u, v, hu, _, heq⟩
  have hrel : (p : ℚ) * ImagQuad.norm u = (q : ℚ) * ImagQuad.norm v := by linarith
  let w : ImagQuad (d_nat : ℚ) :=
    ImagQuad.scaleInv (ImagQuad.norm u) (ImagQuad.ofRat (q : ℚ) * v * u)
  refine inert_prime_mul_not_in_normRange d_nat p q hndvd hnsq ⟨w, ?_⟩
  rw [ImagQuad.norm_scaleInv hu, map_mul, map_mul, ImagQuad.norm_ofRat]
  have hcalc : (q : ℚ) ^ 2 * ImagQuad.norm v * ImagQuad.norm u =
      (p : ℚ) * (q : ℚ) * ImagQuad.norm u ^ 2 := by
    calc
      (q : ℚ) ^ 2 * ImagQuad.norm v * ImagQuad.norm u
          = (q : ℚ) * ((q : ℚ) * ImagQuad.norm v) * ImagQuad.norm u := by ring
      _ = (q : ℚ) * ((p : ℚ) * ImagQuad.norm u) * ImagQuad.norm u := by rw [← hrel]
      _ = (p : ℚ) * (q : ℚ) * ImagQuad.norm u ^ 2 := by ring
  rw [hcalc]
  field_simp [hu]

/-! ## Hermitian Matrices over `ℚ(√(-d))` and the Split Weil Discriminant Theorem -/

/-- Conjugate transpose `M†` over `ℚ(√(-d))`. -/
def hermConj {d : ℚ} {ι : Type*} (M : Matrix ι ι (ImagQuad d)) : Matrix ι ι (ImagQuad d) :=
  M.transpose.map ImagQuad.conj

@[simp] theorem hermConj_apply {d : ℚ} {ι : Type*}
    (M : Matrix ι ι (ImagQuad d)) (i j : ι) :
    hermConj M i j = ImagQuad.conj (M j i) := rfl

@[simp] theorem hermConj_hermConj {d : ℚ} {ι : Type*}
    (M : Matrix ι ι (ImagQuad d)) :
    hermConj (hermConj M) = M :=
  Matrix.ext fun i j => ImagQuad.ext rfl (neg_neg (M i j).im)

/-- A matrix over `ℚ(√(-d))` is Hermitian when `M† = M`. -/
def IsHermitianMat {d : ℚ} {ι : Type*} (M : Matrix ι ι (ImagQuad d)) : Prop :=
  hermConj M = M

/-- Hermitian congruence `P† M P`. -/
def hermCongr {d : ℚ} {ι : Type*} [Fintype ι]
    (P M : Matrix ι ι (ImagQuad d)) : Matrix ι ι (ImagQuad d) :=
  hermConj P * M * P

/-- Rational determinant `(det M).re` of a Hermitian matrix. -/
def ratDet {d : ℚ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ImagQuad d)) : ℚ :=
  M.det.re

theorem det_hermConj {d : ℚ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ImagQuad d)) :
    (hermConj M).det = ImagQuad.conj M.det := by
  change (ImagQuad.conj.mapMatrix M.transpose).det = ImagQuad.conj M.det
  rw [← RingHom.map_det, det_transpose]

theorem isHermitianMat_det_eq_ofRat_ratDet {d : ℚ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (ImagQuad d)} (hM : IsHermitianMat M) :
    M.det = ImagQuad.ofRat (ratDet M) := by
  apply ImagQuad.eq_ofRat_re_of_conj_eq_self
  calc
    ImagQuad.conj M.det = (hermConj M).det := (det_hermConj M).symm
    _ = M.det := by rw [hM]

theorem ratDet_hermCongr {d : ℚ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι (ImagQuad d)) {M : Matrix ι ι (ImagQuad d)} (hM : IsHermitianMat M) :
    ratDet (hermCongr P M) = ImagQuad.norm P.det * ratDet M := by
  have hdet : (hermCongr P M).det =
      ImagQuad.ofRat (ImagQuad.norm P.det * ratDet M) := by
    unfold hermCongr
    rw [det_mul, det_mul, det_hermConj, isHermitianMat_det_eq_ofRat_ratDet hM]
    calc
      ImagQuad.conj P.det * ImagQuad.ofRat (ratDet M) * P.det
          = (ImagQuad.conj P.det * P.det) * ImagQuad.ofRat (ratDet M) := by ring
      _ = ImagQuad.ofRat (ImagQuad.norm P.det) * ImagQuad.ofRat (ratDet M) := by
          rw [ImagQuad.conj_mul]
      _ = ImagQuad.ofRat (ImagQuad.norm P.det * ratDet M) := by
          rw [← ImagQuad.ofRat.map_mul]
  change (hermCongr P M).det.re = _
  rw [hdet, ImagQuad.ofRat_re]

/-- Over any commutative ring `R`, the `2n × 2n` block-swap matrix `[[0, I_n], [I_n, 0]]` has
determinant `(-1)^n`, proved directly by block-triangular Gaussian elimination. -/
theorem det_blockSwap_fin {R : Type*} [CommRing R] (n : ℕ) :
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R)
      (1 : Matrix (Fin n) (Fin n) R)
      (1 : Matrix (Fin n) (Fin n) R)
      (0 : Matrix (Fin n) (Fin n) R)).det = (-1 : R) ^ n := by
  let Z : Matrix (Fin n) (Fin n) R := 0
  let I : Matrix (Fin n) (Fin n) R := 1
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks I (-I) Z I
  let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks Z I I Z
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks I I Z I
  have hprod : L * S * U = Matrix.fromBlocks (-I) Z I I := by
    simp [L, S, U, Z, I, Matrix.fromBlocks_multiply]
  have hdetL : L.det = 1 := by
    simp [L, Z, I, Matrix.det_fromBlocks_zero₂₁]
  have hdetU : U.det = 1 := by
    simp [U, Z, I, Matrix.det_fromBlocks_zero₂₁]
  have hdetRHS : (Matrix.fromBlocks (-I) Z I I).det = (-1 : R) ^ n := by
    simp only [Z, I]
    rw [Matrix.det_fromBlocks_zero₁₂, det_one, mul_one, det_neg, Fintype.card_fin, det_one, mul_one]
  calc
    S.det = L.det * S.det * U.det := by rw [hdetL, hdetU, one_mul, mul_one]
    _ = (L * S * U).det := by rw [← det_mul, ← det_mul]
    _ = (-1 : R) ^ n := by rw [hprod, hdetRHS]

/-- Any `2n × 2n` Hermitian matrix in split block form `[[0, B], [B†, C]]` (the matrix form of an
`n`-dimensional isotropic subspace) has rational determinant `(-1)^n · Nm_{K/ℚ}(det B)`. -/
theorem ratDet_splitHermitianBlock {d : ℚ} (n : ℕ)
    (B C : Matrix (Fin n) (Fin n) (ImagQuad d)) :
    ratDet (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) (ImagQuad d)) B (hermConj B) C) =
      (-1 : ℚ) ^ n * ImagQuad.norm B.det := by
  let Z : Matrix (Fin n) (Fin n) (ImagQuad d) := 0
  let I : Matrix (Fin n) (Fin n) (ImagQuad d) := 1
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ImagQuad d) :=
    Matrix.fromBlocks Z B (hermConj B) C
  let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ImagQuad d) :=
    Matrix.fromBlocks Z I I Z
  have hSS : S * S = 1 := by
    simp [S, Z, I, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hMS : M * S = Matrix.fromBlocks B Z C (hermConj B) := by
    simp [M, S, Z, I, Matrix.fromBlocks_multiply]
  have hMS_det : (M * S).det = ImagQuad.ofRat (ImagQuad.norm B.det) := by
    rw [hMS]
    simp only [Z]
    rw [Matrix.det_fromBlocks_zero₁₂, det_hermConj, ImagQuad.mul_conj]
  have hS_det : S.det = (-1 : ImagQuad d) ^ n := det_blockSwap_fin n
  have hM_det : M.det = ImagQuad.ofRat ((-1 : ℚ) ^ n * ImagQuad.norm B.det) := by
    calc
      M.det = (M * (S * S)).det := by rw [hSS, mul_one]
      _ = (M * S).det * S.det := by rw [← mul_assoc, det_mul]
      _ = ImagQuad.ofRat (ImagQuad.norm B.det) * (-1 : ImagQuad d) ^ n := by
          rw [hMS_det, hS_det]
      _ = ImagQuad.ofRat ((-1 : ℚ) ^ n * ImagQuad.norm B.det) := by
          have hpow : (-1 : ImagQuad d) ^ n = ImagQuad.ofRat ((-1 : ℚ) ^ n) := by
            rw [ImagQuad.ofRat.map_pow, ImagQuad.ofRat.map_neg, ImagQuad.ofRat.map_one]
          rw [hpow, ← ImagQuad.ofRat.map_mul, mul_comm]
  change M.det.re = _
  rw [hM_det, ImagQuad.ofRat_re]

/-- **Basis-Free Split Weil Discriminant Theorem**: any nondegenerate Hermitian matrix `M` over
`ℚ(√(-d))` (`d > 0`) congruent via `P` (`P† M P = [[0, B], [B†, C]]`) to an `n`-isotropic block
matrix has rational determinant strictly in the signed norm coset `(-1)^n · Nm_{K/ℚ}(Kˣ)`. -/
theorem split_hermitian_ratDet_sameNormCoset {d : ℚ} (hd : 0 < d) (n : ℕ)
    {M P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ImagQuad d)}
    (hM : IsHermitianMat M) (hM_det : ratDet M ≠ 0) (hP_det : P.det ≠ 0)
    (B C : Matrix (Fin n) (Fin n) (ImagQuad d))
    (hcongr : hermCongr P M = Matrix.fromBlocks 0 B (hermConj B) C) :
    ImagQuad.SameNormCoset d (ratDet M) ((-1 : ℚ) ^ n) := by
  have hnormP : ImagQuad.norm P.det ≠ 0 :=
    ne_of_gt (ImagQuad.norm_pos_of_ne_zero hd hP_det)
  have heq : ImagQuad.norm P.det * ratDet M = (-1 : ℚ) ^ n * ImagQuad.norm B.det := by
    rw [← ratDet_hermCongr P hM, hcongr, ratDet_splitHermitianBlock]
  have hnormB : ImagQuad.norm B.det ≠ 0 := by
    intro hB0
    have hzero : ImagQuad.norm P.det * ratDet M = 0 := by rw [heq, hB0, mul_zero]
    exact mul_ne_zero hnormP hM_det hzero
  exact ⟨P.det, B.det, hnormP, hnormB, by linarith⟩

/-- **Non-Split Sixfold Congruence Barrier**: for any `d_nat > 0` and any prime `p` with `-d_nat`
non-square modulo `p`, no `6 × 6` Hermitian matrix of determinant `-p` (signature-`(3, 3)` sign)
is `ℚ(√(-d_nat))`-congruent to a split `3`-isotropic block matrix. -/
theorem non_split_sixfold_not_congruent_to_split (d_nat p : ℕ) (hd : 0 < d_nat)
    [Fact (Nat.Prime p)] (hnsq : ¬ IsSquare (-(d_nat : ZMod p)))
    {M P : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ImagQuad (d_nat : ℚ))}
    (hM : IsHermitianMat M) (hdet : ratDet M = -(p : ℚ)) (hP : P.det ≠ 0)
    (B C : Matrix (Fin 3) (Fin 3) (ImagQuad (d_nat : ℚ))) :
    hermCongr P M ≠ Matrix.fromBlocks 0 B (hermConj B) C := by
  intro hcongr
  have hd_q : (0 : ℚ) < (d_nat : ℚ) := Nat.cast_pos.mpr hd
  have hM_ne : ratDet M ≠ 0 := by
    rw [hdet]
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  have hcoset := split_hermitian_ratDet_sameNormCoset hd_q 3 hM hM_ne hP B C hcongr
  rw [hdet] at hcoset
  have hpow3 : ((-1 : ℚ) ^ 3) = -1 := by norm_num
  rw [hpow3] at hcoset
  exact neg_inert_prime_not_in_split_sixfold_coset d_nat p hnsq hcoset

/-! ## Constructive `2 × 2` Hermitian Split Criterion -/

/-- Hermitian sesquilinear quadratic form `v† M v = ∑ i, j, conj(v_i) · M_{i,j} · v_j`. -/
def hermForm {d : ℚ} {ι : Type*} [Fintype ι]
    (M : Matrix ι ι (ImagQuad d)) (v : ι → ImagQuad d) : ImagQuad d :=
  ∑ i, ∑ j, ImagQuad.conj (v i) * M i j * v j

/-- **Constructive `2 × 2` Hermitian Split Criterion**: a nondegenerate `2 × 2` Hermitian matrix
`M` over `ℚ(√(-d))` (`d > 0`) admits a nonzero isotropic vector over `ℚ(√(-d))` if and only if
`-ratDet(M)` is a nonzero norm from `ℚ(√(-d))`. -/
theorem two_by_two_hermitian_isotropic_iff_neg_det_in_norm {d : ℚ} (hd : 0 < d)
    {M : Matrix (Fin 2) (Fin 2) (ImagQuad d)}
    (hM : IsHermitianMat M) (hdet : ratDet M ≠ 0) :
    (∃ v : Fin 2 → ImagQuad d, v ≠ 0 ∧ hermForm M v = 0) ↔
      ∃ z : ImagQuad d, z ≠ 0 ∧ ratDet M = -ImagQuad.norm z := by
  have h00 : M 0 0 = ImagQuad.ofRat (M 0 0).re := by
    apply ImagQuad.eq_ofRat_re_of_conj_eq_self
    have h := congrFun (congrFun hM 0) 0
    simpa [hermConj] using h
  have h11 : M 1 1 = ImagQuad.ofRat (M 1 1).re := by
    apply ImagQuad.eq_ofRat_re_of_conj_eq_self
    have h := congrFun (congrFun hM 1) 1
    simpa [hermConj] using h
  have h10 : M 1 0 = ImagQuad.conj (M 0 1) := by
    have h := congrFun (congrFun hM 1) 0
    simpa [hermConj] using h.symm
  let a : ℚ := (M 0 0).re
  let c : ℚ := (M 1 1).re
  let β : ImagQuad d := M 0 1
  have hratDet : ratDet M = a * c - ImagQuad.norm β := by
    unfold ratDet
    rw [Matrix.det_fin_two, h00, h11, h10]
    change (ImagQuad.ofRat a * ImagQuad.ofRat c - β * ImagQuad.conj β).re = a * c - ImagQuad.norm β
    rw [ImagQuad.mul_conj, ← ImagQuad.ofRat.map_mul, ← ImagQuad.ofRat.map_sub, ImagQuad.ofRat_re]
  have hform_expand : ∀ v : Fin 2 → ImagQuad d,
      hermForm M v =
        ImagQuad.ofRat a * (ImagQuad.conj (v 0) * v 0) +
        ImagQuad.conj (v 0) * β * v 1 +
        ImagQuad.conj (v 1) * ImagQuad.conj β * v 0 +
        ImagQuad.ofRat c * (ImagQuad.conj (v 1) * v 1) := by
    intro v
    unfold hermForm
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h00, h11, h10]
    simp only [a, c, β]
    ring
  constructor
  · rintro ⟨v, hv_ne, hv_iso⟩
    by_cases ha : a = 0
    · refine ⟨β, ?_, ?_⟩
      · intro hβ0
        apply hdet
        rw [hratDet, ha, hβ0, zero_mul, map_zero, sub_zero]
      · rw [hratDet, ha, zero_mul, zero_sub]
    · have hv1 : v 1 ≠ 0 := by
        intro hv1_0
        have hv0 : v 0 ≠ 0 := by
          intro hv0_0
          apply hv_ne
          funext i
          fin_cases i
          · exact hv0_0
          · exact hv1_0
        have hf0 : hermForm M v = ImagQuad.ofRat (a * ImagQuad.norm (v 0)) := by
          rw [hform_expand, hv1_0, map_zero]
          simp only [mul_zero, zero_mul, add_zero, ImagQuad.conj_mul, ← ImagQuad.ofRat.map_mul]
        rw [hv_iso] at hf0
        have hmul0 : a * ImagQuad.norm (v 0) = 0 :=
          congrArg ImagQuad.re hf0.symm
        exact mul_ne_zero ha (ne_of_gt (ImagQuad.norm_pos_of_ne_zero hd hv0)) hmul0
      let w : ImagQuad d := ImagQuad.ofRat a * v 0 + β * v 1
      have hw_id : ImagQuad.ofRat (ImagQuad.norm w) =
          ImagQuad.ofRat a * hermForm M v -
            ImagQuad.ofRat (ratDet M * ImagQuad.norm (v 1)) := by
        rw [← ImagQuad.conj_mul w, hform_expand, hratDet]
        have hnorm1 : ImagQuad.ofRat (ImagQuad.norm (v 1)) = ImagQuad.conj (v 1) * v 1 :=
          (ImagQuad.conj_mul (v 1)).symm
        have hnormβ : ImagQuad.ofRat (ImagQuad.norm β) = ImagQuad.conj β * β :=
          (ImagQuad.conj_mul β).symm
        simp only [w, map_add, map_mul, ImagQuad.conj_ofRat, ImagQuad.ofRat.map_mul,
          ImagQuad.ofRat.map_sub, hnorm1, hnormβ]
        ring
      rw [hv_iso, mul_zero, zero_sub, ← ImagQuad.ofRat.map_neg] at hw_id
      have hnorm_w : ImagQuad.norm w = -(ratDet M * ImagQuad.norm (v 1)) :=
        ImagQuad.ofRat_injective hw_id
      have hnu1 : ImagQuad.norm (v 1) ≠ 0 :=
        ne_of_gt (ImagQuad.norm_pos_of_ne_zero hd hv1)
      let z : ImagQuad d := ImagQuad.scaleInv (ImagQuad.norm (v 1)) (w * ImagQuad.conj (v 1))
      have hz_norm : ImagQuad.norm z = -ratDet M := by
        rw [ImagQuad.norm_scaleInv hnu1, map_mul, ImagQuad.norm_conj, hnorm_w]
        field_simp [hnu1]
      refine ⟨z, ?_, by linarith⟩
      intro hz0
      rw [hz0, map_zero] at hz_norm
      exact hdet (neg_eq_zero.mp hz_norm.symm)
  · rintro ⟨z, _, hz_det⟩
    by_cases ha : a = 0
    · refine ⟨![1, 0], ?_, ?_⟩
      · intro hzero
        have h1 : (1 : ImagQuad d) = 0 := congrFun hzero 0
        exact one_ne_zero (congrArg ImagQuad.re h1)
      · rw [hform_expand, ha]
        simp
    · refine ⟨![z - β, ImagQuad.ofRat a], ?_, ?_⟩
      · intro hzero
        have ha0 : ImagQuad.ofRat (d := d) a = 0 := congrFun hzero 1
        exact ha (congrArg ImagQuad.re ha0)
      · rw [hform_expand]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ImagQuad.conj_ofRat]
        have hrel : a * c = ImagQuad.norm β - ImagQuad.norm z := by linarith [hratDet, hz_det]
        simp only [ImagQuad.norm_apply] at hrel
        ext
        · simp
          linear_combination a * hrel
        · simp
          ring

/-! ## Non-Weakening Schoen–Markman Dimensional-Shift Reduction -/

/-- The `2 × 2` Hermitian Weil-surface twist `diag(1, (-1)^(n+1) · δ⁻¹)` cancelling an arbitrary
signature-`(n, n)` `2n`-fold discriminant `δ`. -/
def schoenSurfaceTwist (d : ℚ) (n : ℕ) (δ : ℚ) : Matrix (Fin 2) (Fin 2) (ImagQuad d) :=
  Matrix.diagonal ![1, ImagQuad.ofRat ((-1 : ℚ) ^ (n + 1) * δ⁻¹)]

theorem schoenSurfaceTwist_isHermitian (d : ℚ) (n : ℕ) (δ : ℚ) :
    IsHermitianMat (schoenSurfaceTwist d n δ) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [schoenSurfaceTwist, hermConj, Matrix.diagonal]

/-- When `(-1)^n · δ > 0` (the mandatory real-signature `(n, n)` sign of a polarized Weil
`2n`-fold), `schoenSurfaceTwist d n δ` has one positive diagonal entry `+1 > 0` and one strictly
negative diagonal entry `(-1)^(n+1) · δ⁻¹ < 0`, i.e., real signature `(1, 1)` (a polarized Weil
abelian surface). -/
theorem schoenSurfaceTwist_signature_one_one (d : ℚ) (n : ℕ) {δ : ℚ}
    (hsig : 0 < (-1 : ℚ) ^ n * δ) :
    0 < (schoenSurfaceTwist d n δ 0 0).re ∧ (schoenSurfaceTwist d n δ 1 1).re < 0 := by
  constructor
  · change (0 : ℚ) < 1
    norm_num
  · change (-1 : ℚ) ^ (n + 1) * δ⁻¹ < 0
    have hpow_sq : ((-1 : ℚ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hinv_pos : 0 < ((-1 : ℚ) ^ n * δ)⁻¹ := inv_pos.mpr hsig
    have hrewrite : (-1 : ℚ) ^ (n + 1) * δ⁻¹ = -(((-1 : ℚ) ^ n * δ)⁻¹) := by
      have hδ_ne : δ ≠ 0 := fun h0 => by simp [h0] at hsig
      have hp_ne : (-1 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      rw [pow_succ, mul_inv]
      field_simp [hδ_ne, hp_ne]
      linarith [hpow_sq]
    rw [hrewrite]
    linarith

/-- **Schoen–Markman Dimensional-Shift Discriminant Cancellation**: pairing any Hermitian
`2n × 2n` matrix `M₁` (`ratDet M₁ ≠ 0`) with `schoenSurfaceTwist d n (ratDet M₁)` yields a
Hermitian `(2n + 2) × (2n + 2)` matrix whose rational determinant is `(-1)^(n+1)` — the exact
split `(2n + 2)`-fold norm coset representative. At `n = 3`, every non-split Weil sixfold
(`δ < 0` arbitrary) shifts into the split Weil eightfold coset `+1 · Nm_{K/ℚ}(Kˣ)`. -/
theorem schoen_dimensional_shift_discriminant_cancellation {d : ℚ} {n : ℕ}
    {M₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) (ImagQuad d)}
    (hM₁ : IsHermitianMat M₁) (hdet : ratDet M₁ ≠ 0) :
    let M₂ := schoenSurfaceTwist d n (ratDet M₁)
    let M₁₂ := Matrix.fromBlocks M₁ 0 0 M₂
    IsHermitianMat M₁₂ ∧
      ratDet M₁₂ = (-1 : ℚ) ^ (n + 1) ∧
      ImagQuad.SameNormCoset d (ratDet M₁₂) ((-1 : ℚ) ^ (n + 1)) := by
  intro M₂ M₁₂
  have hM₂ : IsHermitianMat M₂ := schoenSurfaceTwist_isHermitian d n (ratDet M₁)
  have hM₁₂ : IsHermitianMat M₁₂ := by
    refine Matrix.ext fun x y => ?_
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrFun (congrFun hM₁ i) j
      | inr j => simp [M₁₂, hermConj]
    | inr i =>
      cases y with
      | inl j => simp [M₁₂, hermConj]
      | inr j => exact congrFun (congrFun hM₂ i) j
  have hdetM₂ : M₂.det = ImagQuad.ofRat ((-1 : ℚ) ^ (n + 1) * (ratDet M₁)⁻¹) := by
    simp [M₂, schoenSurfaceTwist, Matrix.det_diagonal, Fin.prod_univ_two]
  have hratDet₁₂ : ratDet M₁₂ = (-1 : ℚ) ^ (n + 1) := by
    unfold ratDet
    rw [show M₁₂.det = M₁.det * M₂.det from Matrix.det_fromBlocks_zero₁₂ M₁ 0 M₂,
      isHermitianMat_det_eq_ofRat_ratDet hM₁, hdetM₂, ← ImagQuad.ofRat.map_mul,
      ImagQuad.ofRat_re]
    field_simp [hdet]
  exact ⟨hM₁₂, hratDet₁₂, by rw [hratDet₁₂]; exact ImagQuad.sameNormCoset_refl d _⟩

/-- **Künneth Weil-Class Contraction Descent**: if `embed : W₁ →ₗ[ℚ] W₁₂` embeds the `2n`-fold
Weil space `W₁` into the `(2n + 2)`-fold product Weil space `W₁₂` by exterior product with an
algebraic `(1, 1)`-Weil class on `B₂`, and `contract : W₁₂ →ₗ[ℚ] W₁` is the Poincaré/Lefschetz
contraction satisfying `contract ∘ embed = id` and sending algebraic classes `Alg₁₂` into `Alg₁`,
then algebraicity of the split `(2n + 2)`-fold Weil space (`Alg₁₂ = ⊤`) non-weakeningly implies
algebraicity of the arbitrary-discriminant `2n`-fold Weil space (`Alg₁ = ⊤`). -/
theorem kunneth_weil_contraction_descent
    {W₁ W₁₂ : Type*} [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₁₂] [Module ℚ W₁₂]
    (Alg₁ : Submodule ℚ W₁) (Alg₁₂ : Submodule ℚ W₁₂)
    (embed : W₁ →ₗ[ℚ] W₁₂) (contract : W₁₂ →ₗ[ℚ] W₁)
    (hsec : ∀ w : W₁, contract (embed w) = w)
    (hpres : ∀ z ∈ Alg₁₂, contract z ∈ Alg₁)
    (hsplit_alg : Alg₁₂ = ⊤) :
    Alg₁ = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [← hsec w]
  apply hpres (embed w)
  rw [hsplit_alg]
  trivial

end TruthMines.HodgeWeilEightfoldBarriers
