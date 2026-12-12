import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Constructive Split-Place CRT Gram Bounds, Exponential Idempotent Blowup, and Local Exchange Bypass in `ℤ[φ]`

This module constructs concrete Archimedean Hadamard upper bounds and local split-place
baseline-capture lower bounds for Chinese Remainder Theorem (CRT) Gram determinants over the
golden-integer ring `ℤ[φ]` (`φ² = φ + 1`, the ring of integers of the character field `ℚ(√5)` of
`alternatingGroup (Fin 5)`) at the conjugate split prime ideals `(3 + φ)` and `(4 - φ)` above
`11 = (3 + φ)(4 - φ)`, and establishes the sharp structural dichotomy between entrywise additive
CRT matrix gluing and the fixed-determinant local comparison-ratio mechanism of Rubinstein's
outline (*An outline of the shortened proof of the Riemann Hypothesis*, v1.5.7, §§8.4, 14):

1. **Balanced Mod-`11^k` CRT Matrix Lift with Explicit Archimedean and Local Baseline Bounds**
   (`crtBalancedGoldenMatrix`, `crtBalancedGoldenMatrix_congruences`,
    `crtBalancedGoldenMatrix_archimedean_hadamard_bounds`,
    `crtBalancedGoldenMatrix_nonvanishing_of_exact_order`,
    `crtBalancedGoldenMatrix_local_baseline_capture`):
   reducing any CRT split-place matrix modulo `(11)^k = (3 + φ)^k (4 - φ)^k` into the symmetric
   coordinate box `|a|, |b| ≤ (11^k - 1) / 2` preserves both split-place Gram-determinant
   congruences modulo `(3 + φ)^k` and `(4 - φ)^k`, satisfies explicit Archimedean Hadamard bounds
   at both real embeddings `σ_+, σ_- : ℤ[φ] →+* ℝ`, and captures the exact local split-place
   product-formula baseline `(v_+ + v_-) log 11 ≤ log (σ_+(det G(X))) + log (σ_-(det G(X)))`
   whenever `det G(M_±) ∈ 𝔭_±^{v_±}` (`v_± ≤ k`) and `det G(X) ≠ 0` (with automatic non-vanishing
   whenever `v_+ < k` and `det G(M_+) ∉ (3 + φ)^{v_+ + 1}`).
2. **Universal Exponential Single-Embedding Blowup of Additive CRT Idempotents**
   (`additive_crt_idempotent_trace_mod_eleven_pow`,
    `additive_crt_idempotent_exponential_archimedean_blowup`,
    `additive_crt_matrix_column_hadamard_exponential_excess`):
   for **every** `k ≥ 1` and **every** lift `x ∈ ℤ[φ]` (not merely the balanced lift) satisfying
   `x ∈ (3 + φ)^k` and `x - 1 ∈ (4 - φ)^k`, Galois conjugation forces `11^k ∣ (Tr(x) - 1)`, which
   drives the normalized squared single-embedding ratio
   `max(σ_+(x)² / (3 + φ_+)^{2k}, σ_-(x)² / (4 - φ_+)^{2k}) > (1 / 4) * ((3 + φ_+) / (4 - φ_+))^k`
   (`≥ (1 / 4) * (19 / 10)^k`), proving an unavoidable `Ω(k)` logarithmic single-embedding error
   growth for entrywise additive CRT matrix gluing as `k → ∞`.
3. **Fixed-Determinant Local Exchange-Ratio Baseline Capture without CRT Blowup**
   (`fixed_untwisted_gram_local_exchange_baseline_capture`; `rh-outline.pdf` §14, Eq. `(14.1)–(14.2)`):
   keeping one fixed untwisted matrix `X_one` (`H_one = det(X_oneᵀ X_one) ≠ 0`) and comparing
   `H_one` locally at `(3 + φ)` and `(4 - φ)` via coprime-denominator exchange relations
   `A_plus * H_one = (3 + φ)^{v_+} * B_plus` (`(3 + φ) ∤ A_plus`) and
   `A_minus * H_one = (4 - φ)^{v_-} * B_minus` (`(4 - φ) ∤ A_minus`) simultaneously captures the
   full split-place baseline `(v_+ + v_-) log 11 ≤ log (σ_+(H_one)) + log (σ_-(H_one))` while
   keeping both Archimedean embeddings bounded purely by the untwisted Hadamard column norms of
   `X_one`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SplitPlaceGramAndArtinCofactor

open Matrix
open scoped BigOperators InnerProductSpace Matrix

section GoldenIntegerArithmetic

/-- Concrete model of the golden-integer ring `ℤ[φ] = 𝓞_{ℚ(√5)}` (`φ² = φ + 1`), represented in the
integral basis `1, φ` as `a + b φ` (`a, b : ℤ`). -/
@[ext]
structure GoldenInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace GoldenInt

instance : Zero GoldenInt := ⟨⟨0, 0⟩⟩
instance : One GoldenInt := ⟨⟨1, 0⟩⟩
instance : Add GoldenInt := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg GoldenInt := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub GoldenInt := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul GoldenInt :=
  ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : NatCast GoldenInt := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
instance : IntCast GoldenInt := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma zero_a : (0 : GoldenInt).a = 0 := rfl
@[simp] lemma zero_b : (0 : GoldenInt).b = 0 := rfl
@[simp] lemma one_a : (1 : GoldenInt).a = 1 := rfl
@[simp] lemma one_b : (1 : GoldenInt).b = 0 := rfl
@[simp] lemma add_a (x y : GoldenInt) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : GoldenInt) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : GoldenInt) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : GoldenInt) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : GoldenInt) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : GoldenInt) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : GoldenInt) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] lemma mul_b (x y : GoldenInt) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : GoldenInt).a = (n : ℤ) := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : GoldenInt).b = 0 := rfl
@[simp] lemma intCast_a (z : ℤ) : (z : GoldenInt).a = z := rfl
@[simp] lemma intCast_b (z : ℤ) : (z : GoldenInt).b = 0 := rfl
instance : CommRing GoldenInt where
  add := (· + ·)
  add_assoc := fun _ _ _ => by ext <;> simp <;> ring
  zero := 0
  zero_add := fun _ => by ext <;> simp
  add_zero := fun _ => by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel := fun _ => by ext <;> simp
  add_comm := fun _ _ => by ext <;> simp <;> ring
  sub := (· - ·)
  sub_eq_add_neg := fun _ _ => by ext <;> simp [sub_eq_add_neg]
  mul := (· * ·)
  left_distrib := fun _ _ _ => by ext <;> simp <;> ring
  right_distrib := fun _ _ _ => by ext <;> simp <;> ring
  zero_mul := fun _ => by ext <;> simp
  mul_zero := fun _ => by ext <;> simp
  mul_assoc := fun _ _ _ => by ext <;> simp <;> ring
  one := 1
  one_mul := fun _ => by ext <;> simp
  mul_one := fun _ => by ext <;> simp
  natCast := Nat.cast
  natCast_zero := by ext <;> simp
  natCast_succ := fun _ => by ext <;> simp
  intCast := Int.cast
  intCast_ofNat := fun _ => by ext <;> simp
  intCast_negSucc := fun _ => by ext <;> rfl
  mul_comm := fun _ _ => by ext <;> simp <;> ring

@[simp] lemma ofNat_a (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : GoldenInt).a = OfNat.ofNat n := rfl
@[simp] lemma ofNat_b (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : GoldenInt).b = 0 := rfl

end GoldenInt

/-- The golden-ratio generator `φ = ⟨0, 1⟩ ∈ ℤ[φ]`. -/
def goldenPhi : GoldenInt := ⟨0, 1⟩

/-- Defining quadratic relation `φ² = φ + 1` in `GoldenInt`. -/
theorem goldenPhi_sq : goldenPhi ^ 2 = goldenPhi + 1 := by
  ext <;> simp [goldenPhi, sq]

/-- The positive conjugate split factor `3 + φ` of `11` in `ℤ[φ]`. -/
def goldenSplitPlus : GoldenInt := 3 + goldenPhi

/-- The conjugate split factor `4 - φ` of `11` in `ℤ[φ]`. -/
def goldenSplitMinus : GoldenInt := 4 - goldenPhi

@[simp] lemma goldenSplitPlus_a : goldenSplitPlus.a = 3 := rfl
@[simp] lemma goldenSplitPlus_b : goldenSplitPlus.b = 1 := rfl
@[simp] lemma goldenSplitMinus_a : goldenSplitMinus.a = 4 := rfl
@[simp] lemma goldenSplitMinus_b : goldenSplitMinus.b = -1 := rfl

theorem goldenSplit_mul_eq_eleven :
    goldenSplitPlus * goldenSplitMinus = (11 : GoldenInt) := by
  dsimp [goldenSplitPlus, goldenSplitMinus]
  linear_combination -goldenPhi_sq

theorem goldenSplit_bezout_one :
    goldenSplitPlus * (14 - 7 * goldenPhi) + goldenSplitMinus * (-8 + 2 * goldenPhi) = 1 := by
  dsimp [goldenSplitPlus, goldenSplitMinus]
  linear_combination -9 * goldenPhi_sq

theorem goldenSplit_isCoprime :
    IsCoprime (Ideal.span ({goldenSplitPlus} : Set GoldenInt))
      (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) := by
  rw [Ideal.isCoprime_iff_exists]
  exact ⟨goldenSplitPlus * (14 - 7 * goldenPhi),
    Ideal.mem_span_singleton.mpr ⟨14 - 7 * goldenPhi, rfl⟩,
    goldenSplitMinus * (-8 + 2 * goldenPhi),
    Ideal.mem_span_singleton.mpr ⟨-8 + 2 * goldenPhi, rfl⟩,
    goldenSplit_bezout_one⟩

/-- Galois conjugation `a + b φ ↦ (a + b) - b φ` of `ℤ[φ]` over `ℤ`. -/
def goldenConj : GoldenInt →+* GoldenInt where
  toFun x := ⟨x.a + x.b, -x.b⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

theorem goldenConj_involutive (x : GoldenInt) : goldenConj (goldenConj x) = x := by
  ext <;> dsimp [goldenConj] <;> ring

theorem goldenConj_intCast (m : ℤ) : goldenConj (m : GoldenInt) = (m : GoldenInt) := by
  ext <;> simp [goldenConj]

theorem goldenConj_splitPlus : goldenConj goldenSplitPlus = goldenSplitMinus := by
  ext <;> simp [goldenConj, goldenSplitPlus, goldenSplitMinus, goldenPhi]

theorem goldenConj_splitMinus : goldenConj goldenSplitMinus = goldenSplitPlus := by
  ext <;> simp [goldenConj, goldenSplitPlus, goldenSplitMinus, goldenPhi]

/-- Algebraic trace `Tr_{ℚ(√5)/ℚ}(a + b φ) = 2 a + b ∈ ℤ`. -/
def goldenTrace (x : GoldenInt) : ℤ := 2 * x.a + x.b

theorem goldenAdd_conj_eq_trace (x : GoldenInt) :
    x + goldenConj x = (goldenTrace x : GoldenInt) := by
  ext <;> dsimp [goldenConj, goldenTrace] <;> ring

/-- Multiplicative algebraic norm `N_{ℚ(√5)/ℚ}(a + b φ) = a² + a b - b² ∈ ℤ`. -/
def goldenNorm : GoldenInt →* ℤ where
  toFun x := x.a ^ 2 + x.a * x.b - x.b ^ 2
  map_one' := by norm_num
  map_mul' x y := by simp; ring

theorem goldenMul_conj_eq_norm (x : GoldenInt) :
    x * goldenConj x = (goldenNorm x : GoldenInt) := by
  ext <;> dsimp [goldenConj, goldenNorm] <;> ring

theorem goldenNorm_splitPlus : goldenNorm goldenSplitPlus = 11 := by
  change (goldenSplitPlus.a ^ 2 + goldenSplitPlus.a * goldenSplitPlus.b -
    goldenSplitPlus.b ^ 2) = 11
  simp [goldenSplitPlus, goldenPhi]

theorem goldenNorm_splitMinus : goldenNorm goldenSplitMinus = 11 := by
  change (goldenSplitMinus.a ^ 2 + goldenSplitMinus.a * goldenSplitMinus.b -
    goldenSplitMinus.b ^ 2) = 11
  simp [goldenSplitMinus, goldenPhi]

private lemma one_le_abs_int_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 ≤ |z| := by
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg]; omega
  · exact False.elim (hz rfl)
  · rw [abs_of_pos hpos]; omega

private lemma int_five_dvd_of_sq_eq_five_mul (u t : ℤ) (h : u ^ 2 = 5 * t) :
    ∃ q : ℤ, u = 5 * q := by
  let q : ℤ := u / 5
  let r : ℤ := u % 5
  have hu : 5 * q + r = u := by omega
  have hr_lo : 0 ≤ r := by omega
  have hr_hi : r < 5 := by omega
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hrc with hr | hr | hr | hr | hr
  · exact ⟨q, by omega⟩
  · have hexp : u ^ 2 = 5 * (5 * q ^ 2 + 2 * q) + 1 := by
      rw [← hu, hr]; ring
    omega
  · have hexp : u ^ 2 = 5 * (5 * q ^ 2 + 4 * q) + 4 := by
      rw [← hu, hr]; ring
    omega
  · have hexp : u ^ 2 = 5 * (5 * q ^ 2 + 6 * q + 1) + 4 := by
      rw [← hu, hr]; ring
    omega
  · have hexp : u ^ 2 = 5 * (5 * q ^ 2 + 8 * q + 3) + 1 := by
      rw [← hu, hr]; ring
    omega

private lemma int_sq_eq_five_mul_sq_zero :
    ∀ (n : ℕ) (u v : ℤ), v.natAbs ≤ n → u ^ 2 = 5 * v ^ 2 → u = 0 ∧ v = 0
  | 0, u, v, hv, huv => by
      have hv0 : v = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hv)
      rw [hv0] at huv
      have hu0 : u = 0 := sq_eq_zero_iff.mp (by simpa using huv)
      exact ⟨hu0, hv0⟩
  | n + 1, u, v, hv, huv => by
      by_cases hv0 : v = 0
      · rw [hv0] at huv
        exact ⟨sq_eq_zero_iff.mp (by simpa using huv), hv0⟩
      · obtain ⟨q, rfl⟩ := int_five_dvd_of_sq_eq_five_mul u (v ^ 2) huv
        have hvq : v ^ 2 = 5 * q ^ 2 := by nlinarith [huv]
        have hq0 : q ≠ 0 := by
          intro hq
          rw [hq] at hvq
          exact hv0 (sq_eq_zero_iff.mp (by simpa using hvq))
        have hq_lt_sq : (q.natAbs : ℤ) ^ 2 < (v.natAbs : ℤ) ^ 2 := by
          rw [Int.natAbs_sq, Int.natAbs_sq, hvq]
          have hq_pos : 0 < q ^ 2 := sq_pos_of_ne_zero hq0
          linarith
        have hq_lt : q.natAbs < v.natAbs := by
          by_contra hge
          have hge_int : (v.natAbs : ℤ) ≤ (q.natAbs : ℤ) := by
            exact_mod_cast (Nat.not_lt.mp hge)
          have hv_nn : (0 : ℤ) ≤ (v.natAbs : ℤ) := Int.natCast_nonneg v.natAbs
          nlinarith [hq_lt_sq, hge_int, hv_nn]
        have hih := int_sq_eq_five_mul_sq_zero n v q (by omega) hvq
        exact ⟨by rw [hih.2]; ring, hih.1⟩

/-- Non-vanishing of `goldenNorm` on nonzero golden integers (`ℤ[φ]` has no norm-zero divisors). -/
theorem goldenNorm_eq_zero_iff (x : GoldenInt) : goldenNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    change x.a ^ 2 + x.a * x.b - x.b ^ 2 = 0 at h
    have hfour : (2 * x.a + x.b) ^ 2 = 5 * x.b ^ 2 := by
      linarith
    obtain ⟨hu, hb⟩ := int_sq_eq_five_mul_sq_zero x.b.natAbs (2 * x.a + x.b) x.b le_rfl hfour
    ext
    · change x.a = 0; omega
    · exact hb
  · rintro rfl
    rfl

/-! ### Real embeddings `σ_+, σ_- : ℤ[φ] →+* ℝ` -/

noncomputable section

/-- Positive golden ratio `φ_+ = (1 + √5) / 2 ∈ ℝ`. -/
def goldenPhiPlus : ℝ := (1 + Real.sqrt 5) / 2

/-- Conjugate golden ratio `φ_- = (1 - √5) / 2 ∈ ℝ`. -/
def goldenPhiMinus : ℝ := (1 - Real.sqrt 5) / 2

theorem goldenPhiPlus_pos : 0 < goldenPhiPlus := by
  unfold goldenPhiPlus
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem goldenPhiPlus_sq : goldenPhiPlus ^ 2 = goldenPhiPlus + 1 := by
  unfold goldenPhiPlus
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

theorem goldenPhiMinus_sq : goldenPhiMinus ^ 2 = goldenPhiMinus + 1 := by
  unfold goldenPhiMinus
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

theorem goldenPhiPlus_add_minus : goldenPhiPlus + goldenPhiMinus = 1 := by
  unfold goldenPhiPlus goldenPhiMinus
  ring

theorem goldenPhiPlus_mul_minus : goldenPhiPlus * goldenPhiMinus = -1 := by
  unfold goldenPhiPlus goldenPhiMinus
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- Primary real embedding `σ_+ : ℤ[φ] →+* ℝ`, `a + b φ ↦ a + b ((1 + √5) / 2)`. -/
def goldenEmbedPlus : GoldenInt →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * goldenPhiPlus
  map_one' := by simp
  map_mul' x y := by
    simp only [GoldenInt.mul_a, GoldenInt.mul_b, Int.cast_add, Int.cast_mul]
    linear_combination ((x.b : ℝ) * (y.b : ℝ)) * (goldenPhiPlus_sq.symm)
  map_zero' := by simp
  map_add' x y := by simp; ring

/-- Conjugate real embedding `σ_- : ℤ[φ] →+* ℝ`, `a + b φ ↦ a + b ((1 - √5) / 2)`. -/
def goldenEmbedMinus : GoldenInt →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * goldenPhiMinus
  map_one' := by simp
  map_mul' x y := by
    simp only [GoldenInt.mul_a, GoldenInt.mul_b, Int.cast_add, Int.cast_mul]
    linear_combination ((x.b : ℝ) * (y.b : ℝ)) * (goldenPhiMinus_sq.symm)
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem goldenEmbedPlus_add_minus (x : GoldenInt) :
    goldenEmbedPlus x + goldenEmbedMinus x = (goldenTrace x : ℝ) := by
  change ((x.a : ℝ) + (x.b : ℝ) * goldenPhiPlus) + ((x.a : ℝ) + (x.b : ℝ) * goldenPhiMinus) =
    ((2 * x.a + x.b : ℤ) : ℝ)
  push_cast
  linear_combination (x.b : ℝ) * goldenPhiPlus_add_minus

theorem goldenEmbedPlus_mul_minus (x : GoldenInt) :
    goldenEmbedPlus x * goldenEmbedMinus x = (goldenNorm x : ℝ) := by
  change ((x.a : ℝ) + (x.b : ℝ) * goldenPhiPlus) * ((x.a : ℝ) + (x.b : ℝ) * goldenPhiMinus) =
    ((x.a ^ 2 + x.a * x.b - x.b ^ 2 : ℤ) : ℝ)
  push_cast
  linear_combination
    ((x.a : ℝ) * (x.b : ℝ)) * goldenPhiPlus_add_minus +
      ((x.b : ℝ) ^ 2) * goldenPhiPlus_mul_minus

theorem goldenEmbedMinus_eq_plus_conj (x : GoldenInt) :
    goldenEmbedMinus x = goldenEmbedPlus (goldenConj x) := by
  change (x.a : ℝ) + (x.b : ℝ) * goldenPhiMinus =
    ((x.a + x.b : ℤ) : ℝ) + ((-x.b : ℤ) : ℝ) * goldenPhiPlus
  push_cast
  linear_combination (x.b : ℝ) * goldenPhiPlus_add_minus

theorem goldenEmbedPlus_splitPlus_bounds :
    (9 / 2 : ℝ) < goldenEmbedPlus goldenSplitPlus ∧
    goldenEmbedPlus goldenSplitPlus < 5 := by
  have heval : goldenEmbedPlus goldenSplitPlus = 3 + goldenPhiPlus := by
    change (goldenSplitPlus.a : ℝ) + (goldenSplitPlus.b : ℝ) * goldenPhiPlus = 3 + goldenPhiPlus
    simp [goldenSplitPlus, goldenPhi]
  rw [heval]
  unfold goldenPhiPlus
  have h5_pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [h5_pos, h5_sq]

theorem goldenEmbedPlus_splitMinus_bounds :
    2 < goldenEmbedPlus goldenSplitMinus ∧
    goldenEmbedPlus goldenSplitMinus < (5 / 2 : ℝ) := by
  have heval : goldenEmbedPlus goldenSplitMinus = 4 - goldenPhiPlus := by
    change (goldenSplitMinus.a : ℝ) + (goldenSplitMinus.b : ℝ) * goldenPhiPlus = 4 - goldenPhiPlus
    simp [goldenSplitMinus, goldenPhi]
    ring
  rw [heval]
  unfold goldenPhiPlus
  have h5_pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [h5_pos, h5_sq]

theorem goldenEmbedPlus_split_mul :
    goldenEmbedPlus goldenSplitPlus * goldenEmbedPlus goldenSplitMinus = 11 := by
  rw [← map_mul, goldenSplit_mul_eq_eleven]
  change ((11 : GoldenInt).a : ℝ) + ((11 : GoldenInt).b : ℝ) * goldenPhiPlus = 11
  simp

theorem goldenEmbedPlus_split_ratio_ge :
    (19 / 10 : ℝ) ≤ goldenEmbedPlus goldenSplitPlus / goldenEmbedPlus goldenSplitMinus := by
  have hb_pos : 0 < goldenEmbedPlus goldenSplitMinus :=
    lt_trans (by norm_num) goldenEmbedPlus_splitMinus_bounds.1
  rw [le_div_iff₀ hb_pos]
  have heval_p : goldenEmbedPlus goldenSplitPlus = 3 + goldenPhiPlus := by
    change (goldenSplitPlus.a : ℝ) + (goldenSplitPlus.b : ℝ) * goldenPhiPlus = 3 + goldenPhiPlus
    simp [goldenSplitPlus, goldenPhi]
  have heval_m : goldenEmbedPlus goldenSplitMinus = 4 - goldenPhiPlus := by
    change (goldenSplitMinus.a : ℝ) + (goldenSplitMinus.b : ℝ) * goldenPhiPlus = 4 - goldenPhiPlus
    simp [goldenSplitMinus, goldenPhi]; ring
  rw [heval_p, heval_m]
  unfold goldenPhiPlus
  have h5_pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5_pos, h5_sq]

end

/-! ### Prime divisibility at `(3 + φ)` and `(4 - φ)` -/

theorem goldenSplitPlus_dvd_iff_eleven_dvd (x : GoldenInt) :
    goldenSplitPlus ∣ x ↔ (11 : ℤ) ∣ (x.a - 3 * x.b) := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨-y.b, ?_⟩
    simp [goldenSplitPlus, goldenPhi]
    ring
  · rintro ⟨t, ht⟩
    refine ⟨⟨t * 4 + x.b, -t⟩, ?_⟩
    ext
    · simp [goldenSplitPlus, goldenPhi]; omega
    · simp [goldenSplitPlus, goldenPhi]; omega

theorem goldenSplitMinus_dvd_iff_eleven_dvd (x : GoldenInt) :
    goldenSplitMinus ∣ x ↔ (11 : ℤ) ∣ (x.a + 4 * x.b) := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y.b, ?_⟩
    simp [goldenSplitMinus, goldenPhi]
    ring
  · rintro ⟨t, ht⟩
    refine ⟨⟨t * 3 - x.b, t⟩, ?_⟩
    ext
    · simp [goldenSplitMinus, goldenPhi]; omega
    · simp [goldenSplitMinus, goldenPhi]; omega

private lemma eleven_int_prime_dvd_mul {u v : ℤ} (h : (11 : ℤ) ∣ u * v) :
    (11 : ℤ) ∣ u ∨ (11 : ℤ) ∣ v := by
  have hnat : 11 ∣ (u * v).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  have hp : Nat.Prime 11 := by decide
  rcases hp.dvd_mul.mp hnat with hu | hv
  · exact Or.inl (Int.ofNat_dvd_left.mpr hu)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hv)

theorem goldenSplitPlus_dvd_mul {x y : GoldenInt} (h : goldenSplitPlus ∣ x * y) :
    goldenSplitPlus ∣ x ∨ goldenSplitPlus ∣ y := by
  rw [goldenSplitPlus_dvd_iff_eleven_dvd] at h ⊢
  rw [goldenSplitPlus_dvd_iff_eleven_dvd]
  have hid :
      (x * y).a - 3 * (x * y).b = (x.a - 3 * x.b) * (y.a - 3 * y.b) - 11 * (x.b * y.b) := by
    simp; ring
  have hprod : (11 : ℤ) ∣ (x.a - 3 * x.b) * (y.a - 3 * y.b) := by
    have hadd := dvd_add h (dvd_mul_of_dvd_left (dvd_refl (11 : ℤ)) (x.b * y.b))
    have hsum : ((x * y).a - 3 * (x * y).b) + 11 * (x.b * y.b) =
        (x.a - 3 * x.b) * (y.a - 3 * y.b) := by linarith [hid]
    rwa [hsum] at hadd
  exact eleven_int_prime_dvd_mul hprod

theorem goldenSplitMinus_dvd_mul {x y : GoldenInt} (h : goldenSplitMinus ∣ x * y) :
    goldenSplitMinus ∣ x ∨ goldenSplitMinus ∣ y := by
  rw [goldenSplitMinus_dvd_iff_eleven_dvd] at h ⊢
  rw [goldenSplitMinus_dvd_iff_eleven_dvd]
  have hid :
      (x * y).a + 4 * (x * y).b = (x.a + 4 * x.b) * (y.a + 4 * y.b) - 11 * (x.b * y.b) := by
    simp; ring
  have hprod : (11 : ℤ) ∣ (x.a + 4 * x.b) * (y.a + 4 * y.b) := by
    have hadd := dvd_add h (dvd_mul_of_dvd_left (dvd_refl (11 : ℤ)) (x.b * y.b))
    have hsum : ((x * y).a + 4 * (x * y).b) + 11 * (x.b * y.b) =
        (x.a + 4 * x.b) * (y.a + 4 * y.b) := by linarith [hid]
    rwa [hsum] at hadd
  exact eleven_int_prime_dvd_mul hprod

theorem goldenSplitPlus_pow_dvd_of_coprime_mul :
    ∀ (v : ℕ) {A H B : GoldenInt},
      ¬ (goldenSplitPlus ∣ A) →
      A * H = goldenSplitPlus ^ v * B →
      goldenSplitPlus ^ v ∣ H
  | 0, _, _, _, _, _ => by simp
  | v + 1, A, H, B, hA, heq => by
      have hdvd : goldenSplitPlus ∣ A * H :=
        ⟨goldenSplitPlus ^ v * B, by rw [heq, pow_succ']; ring⟩
      rcases goldenSplitPlus_dvd_mul hdvd with hA_bad | ⟨H', rfl⟩
      · exact False.elim (hA hA_bad)
      · have hcancel_zero :
            goldenSplitPlus * (A * H' - goldenSplitPlus ^ v * B) = 0 := by
          linear_combination heq
        have hnorm_zero := congrArg goldenNorm hcancel_zero
        rw [map_mul, goldenNorm_splitPlus] at hnorm_zero
        change 11 * goldenNorm (A * H' - goldenSplitPlus ^ v * B) = 0 at hnorm_zero
        have hsub_zero : A * H' - goldenSplitPlus ^ v * B = 0 :=
          (goldenNorm_eq_zero_iff _).mp (by omega)
        have heq' : A * H' = goldenSplitPlus ^ v * B := sub_eq_zero.mp hsub_zero
        obtain ⟨Q, rfl⟩ := goldenSplitPlus_pow_dvd_of_coprime_mul v hA heq'
        exact ⟨Q, by rw [pow_succ']; ring⟩

theorem goldenSplitMinus_pow_dvd_of_coprime_mul :
    ∀ (v : ℕ) {A H B : GoldenInt},
      ¬ (goldenSplitMinus ∣ A) →
      A * H = goldenSplitMinus ^ v * B →
      goldenSplitMinus ^ v ∣ H
  | 0, _, _, _, _, _ => by simp
  | v + 1, A, H, B, hA, heq => by
      have hdvd : goldenSplitMinus ∣ A * H :=
        ⟨goldenSplitMinus ^ v * B, by rw [heq, pow_succ']; ring⟩
      rcases goldenSplitMinus_dvd_mul hdvd with hA_bad | ⟨H', rfl⟩
      · exact False.elim (hA hA_bad)
      · have hcancel_zero :
            goldenSplitMinus * (A * H' - goldenSplitMinus ^ v * B) = 0 := by
          linear_combination heq
        have hnorm_zero := congrArg goldenNorm hcancel_zero
        rw [map_mul, goldenNorm_splitMinus] at hnorm_zero
        change 11 * goldenNorm (A * H' - goldenSplitMinus ^ v * B) = 0 at hnorm_zero
        have hsub_zero : A * H' - goldenSplitMinus ^ v * B = 0 :=
          (goldenNorm_eq_zero_iff _).mp (by omega)
        have heq' : A * H' = goldenSplitMinus ^ v * B := sub_eq_zero.mp hsub_zero
        obtain ⟨Q, rfl⟩ := goldenSplitMinus_pow_dvd_of_coprime_mul v hA heq'
        exact ⟨Q, by rw [pow_succ']; ring⟩

/-- Simultaneous membership in `(3 + φ)^{v_+}` and `(4 - φ)^{v_-}` implies divisibility by their
product `(3 + φ)^{v_+} * (4 - φ)^{v_-}`. -/
theorem goldenSplit_pow_mul_dvd_of_mem_ideals {v_plus v_minus : ℕ} {z : GoldenInt}
    (hplus : z ∈ (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ v_plus)
    (hminus : z ∈ (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ v_minus) :
    goldenSplitPlus ^ v_plus * goldenSplitMinus ^ v_minus ∣ z := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hplus hminus
  obtain ⟨q_plus, hq_plus⟩ := hplus
  obtain ⟨q_minus, hq_minus⟩ := hminus
  have hcop :
      IsCoprime ((Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ v_plus)
        ((Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ v_minus) :=
    goldenSplit_isCoprime.pow
  rw [Ideal.isCoprime_iff_exists] at hcop
  obtain ⟨u, hu, w, hw, huw⟩ := hcop
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu hw
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hw
  refine ⟨q_minus * a + q_plus * b, ?_⟩
  calc z
      = z * 1 := (mul_one z).symm
    _ = z * (goldenSplitPlus ^ v_plus * a + goldenSplitMinus ^ v_minus * b) := by rw [huw]
    _ = (goldenSplitMinus ^ v_minus * q_minus) * (goldenSplitPlus ^ v_plus * a) +
          (goldenSplitPlus ^ v_plus * q_plus) * (goldenSplitMinus ^ v_minus * b) := by
        rw [mul_add]
        congr 1
        · rw [hq_minus]
        · rw [hq_plus]
    _ = goldenSplitPlus ^ v_plus * goldenSplitMinus ^ v_minus * (q_minus * a + q_plus * b) := by
        ring

end GoldenIntegerArithmetic

section BalancedCrtMatrixAndHadamardBounds

/-- Balanced symmetric residue of `n : ℤ` modulo an odd positive modulus `m : ℕ`, lying in
`[-(m - 1) / 2, (m - 1) / 2]`. -/
def centeredOddMod (m : ℕ) (n : ℤ) : ℤ :=
  let r : ℤ := n % (m : ℤ)
  if 2 * r ≤ (m : ℤ) - 1 then r else r - (m : ℤ)

lemma centeredOddMod_dvd_sub (m : ℕ) (n : ℤ) :
    (m : ℤ) ∣ (n - centeredOddMod m n) := by
  dsimp [centeredOddMod]
  have hdiv : (m : ℤ) * (n / (m : ℤ)) + n % (m : ℤ) = n := Int.mul_ediv_add_emod n (m : ℤ)
  split_ifs
  · exact ⟨n / (m : ℤ), by linarith⟩
  · exact ⟨n / (m : ℤ) + 1, by linarith⟩

lemma centeredOddMod_two_mul_abs_le {m : ℕ} (hm_pos : 1 ≤ m) (hm_odd : m % 2 = 1) (n : ℤ) :
    2 * |centeredOddMod m n| ≤ (m : ℤ) - 1 := by
  have hm_int_pos : (0 : ℤ) < (m : ℤ) := by omega
  have hr_lo : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (ne_of_gt hm_int_pos)
  have hr_hi : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n hm_int_pos
  have hm_par : (m : ℤ) % 2 = 1 := by omega
  dsimp [centeredOddMod]
  split_ifs with hle
  · rw [abs_of_nonneg hr_lo]
    exact hle
  · have hneg : n % (m : ℤ) - (m : ℤ) < 0 := by omega
    rw [abs_of_neg hneg]
    omega

private lemma eleven_pow_odd : ∀ k : ℕ, (11 ^ k) % 2 = 1
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ, Nat.mul_mod, eleven_pow_odd k]

/-- Balanced coordinatewise reduction of `x : GoldenInt` modulo `11 ^ k`. -/
def reduceGoldenModElevenPow (k : ℕ) (x : GoldenInt) : GoldenInt :=
  ⟨centeredOddMod (11 ^ k) x.a, centeredOddMod (11 ^ k) x.b⟩

theorem reduceGoldenModElevenPow_mem_split_ideals (k : ℕ) (x : GoldenInt) :
    x - reduceGoldenModElevenPow k x ∈ (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k ∧
    x - reduceGoldenModElevenPow k x ∈ (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k := by
  obtain ⟨qa, hqa⟩ := centeredOddMod_dvd_sub (11 ^ k) x.a
  obtain ⟨qb, hqb⟩ := centeredOddMod_dvd_sub (11 ^ k) x.b
  have hdiff :
      x - reduceGoldenModElevenPow k x = (11 : GoldenInt) ^ k * ⟨qa, qb⟩ := by
    have hpow_cast : ((11 : GoldenInt) ^ k) = ((11 ^ k : ℕ) : GoldenInt) :=
      ((Nat.castRingHom GoldenInt).map_pow 11 k).symm
    rw [hpow_cast]
    ext
    · dsimp only [reduceGoldenModElevenPow, GoldenInt.sub_a, GoldenInt.mul_a,
        GoldenInt.natCast_a, GoldenInt.natCast_b]
      linarith [hqa]
    · dsimp only [reduceGoldenModElevenPow, GoldenInt.sub_b, GoldenInt.mul_b,
        GoldenInt.natCast_a, GoldenInt.natCast_b]
      linarith [hqb]
  have heleven_pow : (11 : GoldenInt) ^ k = goldenSplitPlus ^ k * goldenSplitMinus ^ k := by
    rw [← goldenSplit_mul_eq_eleven, mul_pow]
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  refine ⟨⟨goldenSplitMinus ^ k * ⟨qa, qb⟩, ?_⟩, ⟨goldenSplitPlus ^ k * ⟨qa, qb⟩, ?_⟩⟩
  · rw [hdiff, heleven_pow]; ring
  · rw [hdiff, heleven_pow]; ring

noncomputable section

theorem reduceGoldenModElevenPow_archimedean_bounds (k : ℕ) (x : GoldenInt) :
    |goldenEmbedPlus (reduceGoldenModElevenPow k x)| ≤
      (((11 : ℝ) ^ k - 1) / 2) * goldenPhiPlus ^ 2 ∧
    |goldenEmbedMinus (reduceGoldenModElevenPow k x)| ≤
      (((11 : ℝ) ^ k - 1) / 2) * goldenPhiPlus := by
  have hm_pos : 1 ≤ 11 ^ k := Nat.one_le_pow k 11 (by decide)
  have hm_odd : (11 ^ k) % 2 = 1 := eleven_pow_odd k
  have ha_int := centeredOddMod_two_mul_abs_le hm_pos hm_odd x.a
  have hb_int := centeredOddMod_two_mul_abs_le hm_pos hm_odd x.b
  let B : ℝ := ((11 : ℝ) ^ k - 1) / 2
  have ha : |((reduceGoldenModElevenPow k x).a : ℝ)| ≤ B := by
    have hcast : (2 : ℝ) * |((centeredOddMod (11 ^ k) x.a : ℤ) : ℝ)| ≤ (11 : ℝ) ^ k - 1 := by
      have h1 : ((2 * |centeredOddMod (11 ^ k) x.a| : ℤ) : ℝ) ≤ (((11 ^ k : ℕ) : ℤ) - 1 : ℝ) := by
        exact_mod_cast ha_int
      simpa [Int.cast_abs] using h1
    dsimp [reduceGoldenModElevenPow, B]
    linarith
  have hb : |((reduceGoldenModElevenPow k x).b : ℝ)| ≤ B := by
    have hcast : (2 : ℝ) * |((centeredOddMod (11 ^ k) x.b : ℤ) : ℝ)| ≤ (11 : ℝ) ^ k - 1 := by
      have h1 : ((2 * |centeredOddMod (11 ^ k) x.b| : ℤ) : ℝ) ≤ (((11 ^ k : ℕ) : ℤ) - 1 : ℝ) := by
        exact_mod_cast hb_int
      simpa [Int.cast_abs] using h1
    dsimp [reduceGoldenModElevenPow, B]
    linarith
  have hphi_pos : 0 < goldenPhiPlus := goldenPhiPlus_pos
  have hphi_minus_neg : goldenPhiMinus < 0 := by
    have hmul := goldenPhiPlus_mul_minus
    nlinarith [hphi_pos, hmul]
  have hphi_minus_abs : |goldenPhiMinus| = goldenPhiPlus - 1 := by
    rw [abs_of_neg hphi_minus_neg]
    linarith [goldenPhiPlus_add_minus]
  refine ⟨?_, ?_⟩
  · change |((reduceGoldenModElevenPow k x).a : ℝ) +
        ((reduceGoldenModElevenPow k x).b : ℝ) * goldenPhiPlus| ≤ B * goldenPhiPlus ^ 2
    have htri :=
      abs_add_le ((reduceGoldenModElevenPow k x).a : ℝ)
        (((reduceGoldenModElevenPow k x).b : ℝ) * goldenPhiPlus)
    rw [abs_mul, abs_of_pos hphi_pos] at htri
    have hmul_b : |((reduceGoldenModElevenPow k x).b : ℝ)| * goldenPhiPlus ≤ B * goldenPhiPlus :=
      mul_le_mul_of_nonneg_right hb (le_of_lt hphi_pos)
    have hlin : B + B * goldenPhiPlus = B * goldenPhiPlus ^ 2 := by
      rw [goldenPhiPlus_sq]; ring
    linarith [htri, ha, hmul_b, hlin]
  · change |((reduceGoldenModElevenPow k x).a : ℝ) +
        ((reduceGoldenModElevenPow k x).b : ℝ) * goldenPhiMinus| ≤ B * goldenPhiPlus
    have htri :=
      abs_add_le ((reduceGoldenModElevenPow k x).a : ℝ)
        (((reduceGoldenModElevenPow k x).b : ℝ) * goldenPhiMinus)
    rw [abs_mul, hphi_minus_abs] at htri
    have hpm1_nn : 0 ≤ goldenPhiPlus - 1 := by
      nlinarith [hphi_minus_neg, goldenPhiPlus_add_minus]
    have hmul_b :
        |((reduceGoldenModElevenPow k x).b : ℝ)| * (goldenPhiPlus - 1) ≤ B * (goldenPhiPlus - 1) :=
      mul_le_mul_of_nonneg_right hb hpm1_nn
    linarith [htri, ha, hmul_b]

/-! ### Self-contained pure-kernel proof of real Gram positivity and Hadamard's bound -/

private lemma mem_real_span_range_exists_comb {ν E : Type*} [Fintype ν] [DecidableEq ν]
    [AddCommGroup E] [Module ℝ E] (u : ν → E) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range u)) :
    ∃ c : ν → ℝ, ∑ j : ν, c j • u j = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j₀, rfl⟩
    refine ⟨fun j => if j = j₀ then 1 else 0, ?_⟩
    simp
  · exact ⟨fun _ => 0, by simp⟩
  · rintro y z _ _ ⟨cy, rfl⟩ ⟨cz, rfl⟩
    refine ⟨fun j => cy j + cz j, ?_⟩
    simp_rw [add_smul, Finset.sum_add_distrib]
  · rintro a y _ ⟨cy, rfl⟩
    refine ⟨fun j => a * cy j, ?_⟩
    simp_rw [mul_smul, ← Finset.smul_sum]

private lemma real_orthogonal_single_col_decomp {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν]
    (V : Matrix μ ν ℝ) (U : Matrix μ (Fin 1) ℝ) :
    ∃ (C : Matrix ν (Fin 1) ℝ) (Q : Matrix μ (Fin 1) ℝ),
      U = V * C + Q ∧
      Vᵀ * Q = 0 ∧
      Uᵀ * U = (V * C)ᵀ * (V * C) + Qᵀ * Q := by
  let vVec : ν → EuclideanSpace ℝ μ := fun j => WithLp.toLp 2 (fun r => V r j)
  let uVec : EuclideanSpace ℝ μ := WithLp.toLp 2 (fun r => U r 0)
  let S : Submodule ℝ (EuclideanSpace ℝ μ) := Submodule.span ℝ (Set.range vVec)
  let pVec : EuclideanSpace ℝ μ := S.starProjection uVec
  have hp_mem : pVec ∈ S := S.starProjection_apply_mem uVec
  obtain ⟨cFun, hcFun⟩ := mem_real_span_range_exists_comb vVec hp_mem
  let C : Matrix ν (Fin 1) ℝ := fun j _ => cFun j
  let Q : Matrix μ (Fin 1) ℝ := U - V * C
  have hVC_eq : ∀ r : μ, (V * C) r 0 = pVec.ofLp r := by
    intro r
    have hr := congrFun (congrArg WithLp.ofLp hcFun) r
    rw [Matrix.mul_apply, ← hr]
    simp only [C, vVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hQ_eq : ∀ (r : μ) (k : Fin 1), Q r k = (uVec - pVec).ofLp r := by
    intro r k
    fin_cases k
    simp [Q, hVC_eq r, uVec]
  have hVQ : Vᵀ * Q = 0 := by
    ext j k
    fin_cases k
    have hj_mem : vVec j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have h0 : ⟪uVec - S.starProjection uVec, vVec j⟫_ℝ = 0 :=
      S.starProjection_inner_eq_zero uVec (vVec j) hj_mem
    change (∑ r : μ, (vVec j).ofLp r * (uVec - pVec).ofLp r) = 0 at h0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, hQ_eq]
    exact h0
  have hPQ : (V * C)ᵀ * Q = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, hVQ, Matrix.mul_zero]
  have hQP : Qᵀ * (V * C) = 0 := by
    have h := congrArg Matrix.transpose hPQ
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hU_split : U = V * C + Q := by simp [Q]
  refine ⟨C, Q, hU_split, hVQ, ?_⟩
  calc Uᵀ * U
      = (V * C + Q)ᵀ * (V * C + Q) := by rw [← hU_split]
    _ = ((V * C)ᵀ + Qᵀ) * (V * C + Q) := by rw [Matrix.transpose_add]
    _ = (V * C)ᵀ * (V * C) + (V * C)ᵀ * Q + (Qᵀ * (V * C) + Qᵀ * Q) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    _ = (V * C)ᵀ * (V * C) + Qᵀ * Q := by rw [hPQ, hQP, add_zero, zero_add]

theorem real_gram_det_nonneg_and_hadamard_fin {μ : Type*} [Fintype μ] :
    ∀ {k : ℕ} (Y : Matrix μ (Fin k) ℝ),
      0 ≤ (Yᵀ * Y).det ∧ (Yᵀ * Y).det ≤ ∏ j : Fin k, ∑ r : μ, (Y r j) ^ 2
  | 0, Y => by
      have h1 : Yᵀ * Y = 1 := Subsingleton.elim _ _
      rw [h1, Matrix.det_one]
      simp
  | k + 1, Y => by
      let V : Matrix μ (Fin k) ℝ := fun r i => Y r i.castSucc
      let w : Matrix μ (Fin 1) ℝ := fun r _ => Y r (Fin.last k)
      obtain ⟨C, Q, hw, hVQ, hww⟩ := real_orthogonal_single_col_decomp V w
      let G_block : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
        Matrix.fromBlocks (Vᵀ * V) (Vᵀ * w) (wᵀ * V) (wᵀ * w)
      let T : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
        Matrix.fromBlocks 1 (-C) 0 1
      have hT_det : T.det = 1 := by simp [T]
      have hTt_det : (Tᵀ).det = 1 := by rw [Matrix.det_transpose, hT_det]
      have hT_trans : Tᵀ = Matrix.fromBlocks 1 0 (-Cᵀ) 1 := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · by_cases h : i = j <;> simp [T, Matrix.transpose_apply, h, eq_comm]
        · simp [T, Matrix.transpose_apply]
        · simp [T, Matrix.transpose_apply]
        · by_cases h : i = j <;> simp [T, Matrix.transpose_apply, h, eq_comm]
      have hVw : Vᵀ * w = (Vᵀ * V) * C := by
        rw [hw, Matrix.mul_add, hVQ, add_zero, Matrix.mul_assoc]
      have hwV : wᵀ * V = Cᵀ * (Vᵀ * V) := by
        have h := congrArg Matrix.transpose hVw
        simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using h
      have hww_exp : wᵀ * w = Cᵀ * (Vᵀ * V) * C + Qᵀ * Q := by
        simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hww
      have hdiag : Tᵀ * G_block * T = Matrix.fromBlocks (Vᵀ * V) 0 0 (Qᵀ * Q) := by
        change Tᵀ * Matrix.fromBlocks (Vᵀ * V) (Vᵀ * w) (wᵀ * V) (wᵀ * w) *
            Matrix.fromBlocks 1 (-C) 0 1 =
          Matrix.fromBlocks (Vᵀ * V) 0 0 (Qᵀ * Q)
        rw [hT_trans, hVw, hwV, hww_exp]
        simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]
      have hG_block_det : G_block.det = (Vᵀ * V).det * (Qᵀ * Q).det := by
        have hd := congrArg Matrix.det hdiag
        rw [Matrix.det_mul, Matrix.det_mul, hTt_det, hT_det, one_mul, mul_one,
          Matrix.det_fromBlocks_zero₁₂] at hd
        exact hd
      let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) :=
        finSumFinEquiv.trans (finCongr (by omega))
      have hreind : Matrix.reindex e e G_block = Yᵀ * Y := by
        ext i j
        obtain ⟨s, rfl⟩ := e.surjective i
        obtain ⟨t, rfl⟩ := e.surjective j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rcases s with s | s <;> rcases t with t | t
        · have hs : e (Sum.inl s) = s.castSucc := by
            ext; simp [e, finSumFinEquiv]
          have ht : e (Sum.inl t) = t.castSucc := by
            ext; simp [e, finSumFinEquiv]
          rw [hs, ht]
          change (Vᵀ * V) s t = (Yᵀ * Y) s.castSucc t.castSucc
          rw [Matrix.mul_apply, Matrix.mul_apply]
          rfl
        · have hs : e (Sum.inl s) = s.castSucc := by
            ext; simp [e, finSumFinEquiv]
          have ht : e (Sum.inr t) = Fin.last k := by
            fin_cases t; ext; simp [e, finSumFinEquiv]
          rw [hs, ht]
          fin_cases t
          change (Vᵀ * w) s 0 = (Yᵀ * Y) s.castSucc (Fin.last k)
          rw [Matrix.mul_apply, Matrix.mul_apply]
          rfl
        · have hs : e (Sum.inr s) = Fin.last k := by
            fin_cases s; ext; simp [e, finSumFinEquiv]
          have ht : e (Sum.inl t) = t.castSucc := by
            ext; simp [e, finSumFinEquiv]
          rw [hs, ht]
          fin_cases s
          change (wᵀ * V) 0 t = (Yᵀ * Y) (Fin.last k) t.castSucc
          rw [Matrix.mul_apply, Matrix.mul_apply]
          rfl
        · have hs : e (Sum.inr s) = Fin.last k := by
            fin_cases s; ext; simp [e, finSumFinEquiv]
          have ht : e (Sum.inr t) = Fin.last k := by
            fin_cases t; ext; simp [e, finSumFinEquiv]
          rw [hs, ht]
          fin_cases s; fin_cases t
          change (wᵀ * w) 0 0 = (Yᵀ * Y) (Fin.last k) (Fin.last k)
          rw [Matrix.mul_apply, Matrix.mul_apply]
          rfl
      have hY_det : (Yᵀ * Y).det = (Vᵀ * V).det * (Qᵀ * Q).det := by
        rw [← hreind, Matrix.det_reindex_self, hG_block_det]
      obtain ⟨hV_nn, hV_le⟩ := real_gram_det_nonneg_and_hadamard_fin V
      have hQ_det : (Qᵀ * Q).det = ∑ r : μ, (Q r 0) ^ 2 := by
        rw [Matrix.det_fin_one]
        simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
      have hQ_nn : 0 ≤ (Qᵀ * Q).det := by
        rw [hQ_det]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hQ_le_w : (Qᵀ * Q).det ≤ ∑ r : μ, (Y r (Fin.last k)) ^ 2 := by
        have h00 := congrFun (congrFun hww 0) 0
        have hw00 : (wᵀ * w) 0 0 = ∑ r : μ, (Y r (Fin.last k)) ^ 2 := by
          rw [Matrix.mul_apply]
          simp only [sq]
          rfl
        have hVC_nn : 0 ≤ ((V * C)ᵀ * (V * C)) 0 0 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hQ00 : (Qᵀ * Q) 0 0 = (Qᵀ * Q).det := (Matrix.det_fin_one (Qᵀ * Q)).symm
        simp only [Matrix.add_apply] at h00
        linarith [h00, hw00, hVC_nn, hQ00]
      rw [hY_det, Fin.prod_univ_castSucc]
      exact ⟨mul_nonneg hV_nn hQ_nn,
        mul_le_mul hV_le hQ_le_w hQ_nn (Finset.prod_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

private lemma real_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hga_nn : 0 ≤ g a := le_trans ha_nn ha_le
      have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul ha_le
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        hs_nn hga_nn

/-- **Real Gram Positivity and Hadamard Column-Norm Inequality**:
for any finite index types `μ, ν` and any real matrix `Y : Matrix μ ν ℝ`,
`0 ≤ (Yᵀ * Y).det ≤ ∏ j : ν, ∑ r : μ, (Y r j) ^ 2`. -/
theorem real_gram_det_nonneg_and_hadamard {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (Y : Matrix μ ν ℝ) :
    0 ≤ (Yᵀ * Y).det ∧ (Yᵀ * Y).det ≤ ∏ j : ν, ∑ r : μ, (Y r j) ^ 2 := by
  let e : ν ≃ Fin (Fintype.card ν) := Fintype.equivFin ν
  let Y_fin : Matrix μ (Fin (Fintype.card ν)) ℝ := fun r i => Y r (e.symm i)
  obtain ⟨hnn, hle⟩ := real_gram_det_nonneg_and_hadamard_fin Y_fin
  have hreind : Matrix.reindex e.symm e.symm (Y_finᵀ * Y_fin) = Yᵀ * Y := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    change Y r (e.symm (e i)) * Y r (e.symm (e j)) = Y r i * Y r j
    simp only [Equiv.symm_apply_apply]
  have hdet_eq : (Yᵀ * Y).det = (Y_finᵀ * Y_fin).det := by
    rw [← hreind, Matrix.det_reindex_self]
  have hprod_eq :
      (∏ i : Fin (Fintype.card ν), ∑ r : μ, (Y_fin r i) ^ 2) =
        ∏ j : ν, ∑ r : μ, (Y r j) ^ 2 := by
    dsimp [Y_fin]
    exact Equiv.prod_comp e.symm (fun j => ∑ r : μ, (Y r j) ^ 2)
  rw [hdet_eq, ← hprod_eq]
  exact ⟨hnn, hle⟩

/-! ### Constructive balanced CRT split-place Gram matrix and concrete bounds -/

/-- Algebraic `ℤ[φ]`-valued Gram matrix `Xᵀ * X` of an evaluation matrix `X : Matrix μ ν GoldenInt`. -/
def goldenGramMatrix {μ ν : Type*} [Fintype μ] (X : Matrix μ ν GoldenInt) :
    Matrix ν ν GoldenInt :=
  X.transpose * X

/-- Explicit unreduced CRT split-place combination using Binomial/Bézout powers of
`(3 + φ)(14 - 7φ) + (4 - φ)(-8 + 2φ) = 1`. -/
def crtRawGoldenMatrix {μ ν : Type*} (k : ℕ) (M_plus M_minus : Matrix μ ν GoldenInt) :
    Matrix μ ν GoldenInt :=
  let hcop :
    IsCoprime ((Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k)
      ((Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k) :=
    goldenSplit_isCoprime.pow
  let hw := Ideal.isCoprime_iff_exists.mp hcop
  let a : GoldenInt := Classical.choose hw
  let b : GoldenInt := Classical.choose (Classical.choose_spec hw).2
  fun r c => b * M_plus r c + a * M_minus r c

/-- **Balanced Mod-`11^k` CRT Split-Place Matrix**:
reduces `crtRawGoldenMatrix k M_plus M_minus` entrywise into the symmetric fundamental domain
`[-(11^k - 1)/2, (11^k - 1)/2]²` of `(11^k) = (3 + φ)^k (4 - φ)^k`. -/
def crtBalancedGoldenMatrix {μ ν : Type*} (k : ℕ) (M_plus M_minus : Matrix μ ν GoldenInt) :
    Matrix μ ν GoldenInt :=
  (crtRawGoldenMatrix k M_plus M_minus).map (reduceGoldenModElevenPow k)

/-- **Split-Place Matrix and Gram-Determinant Congruences of `crtBalancedGoldenMatrix`**:
`X = crtBalancedGoldenMatrix k M_plus M_minus` simultaneously matches `M_plus` modulo `(3 + φ)^k`
and `M_minus` modulo `(4 - φ)^k`, both entrywise and on Gram determinants `det(Xᵀ X)`. -/
theorem crtBalancedGoldenMatrix_congruences {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (k : ℕ) (M_plus M_minus : Matrix μ ν GoldenInt) :
    let X := crtBalancedGoldenMatrix k M_plus M_minus
    (∀ (r : μ) (c : ν),
      X r c - M_plus r c ∈ (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k) ∧
    (∀ (r : μ) (c : ν),
      X r c - M_minus r c ∈ (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k) ∧
    (goldenGramMatrix X).det - (goldenGramMatrix M_plus).det ∈
      (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k ∧
    (goldenGramMatrix X).det - (goldenGramMatrix M_minus).det ∈
      (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k := by
  intro X
  let I_plus : Ideal GoldenInt := Ideal.span ({goldenSplitPlus} : Set GoldenInt)
  let I_minus : Ideal GoldenInt := Ideal.span ({goldenSplitMinus} : Set GoldenInt)
  have hcop : IsCoprime (I_plus ^ k) (I_minus ^ k) := goldenSplit_isCoprime.pow
  let hw := Ideal.isCoprime_iff_exists.mp hcop
  let a : GoldenInt := Classical.choose hw
  have ha : a ∈ I_plus ^ k := (Classical.choose_spec hw).1
  let b : GoldenInt := Classical.choose (Classical.choose_spec hw).2
  have hb : b ∈ I_minus ^ k := (Classical.choose_spec (Classical.choose_spec hw).2).1
  have hab : a + b = 1 := (Classical.choose_spec (Classical.choose_spec hw).2).2
  have hraw_plus : ∀ (r : μ) (c : ν),
      crtRawGoldenMatrix k M_plus M_minus r c - M_plus r c ∈ I_plus ^ k := by
    intro r c
    have heq : crtRawGoldenMatrix k M_plus M_minus r c - M_plus r c =
        a * (M_minus r c - M_plus r c) := by
      change (b * M_plus r c + a * M_minus r c) - M_plus r c = a * (M_minus r c - M_plus r c)
      linear_combination (M_plus r c) * hab
    rw [heq]
    exact (I_plus ^ k).mul_mem_right _ ha
  have hraw_minus : ∀ (r : μ) (c : ν),
      crtRawGoldenMatrix k M_plus M_minus r c - M_minus r c ∈ I_minus ^ k := by
    intro r c
    have heq : crtRawGoldenMatrix k M_plus M_minus r c - M_minus r c =
        b * (M_plus r c - M_minus r c) := by
      change (b * M_plus r c + a * M_minus r c) - M_minus r c = b * (M_plus r c - M_minus r c)
      linear_combination (M_minus r c) * hab
    rw [heq]
    exact (I_minus ^ k).mul_mem_right _ hb
  have hX_plus : ∀ (r : μ) (c : ν), X r c - M_plus r c ∈ I_plus ^ k := by
    intro r c
    have hred := (reduceGoldenModElevenPow_mem_split_ideals k
      (crtRawGoldenMatrix k M_plus M_minus r c)).1
    have hsub := (I_plus ^ k).sub_mem (hraw_plus r c) hred
    have hid :
        (crtRawGoldenMatrix k M_plus M_minus r c - M_plus r c) -
          (crtRawGoldenMatrix k M_plus M_minus r c -
            reduceGoldenModElevenPow k (crtRawGoldenMatrix k M_plus M_minus r c)) =
          X r c - M_plus r c := by
      dsimp [X, crtBalancedGoldenMatrix]
      ring
    rwa [hid] at hsub
  have hX_minus : ∀ (r : μ) (c : ν), X r c - M_minus r c ∈ I_minus ^ k := by
    intro r c
    have hred := (reduceGoldenModElevenPow_mem_split_ideals k
      (crtRawGoldenMatrix k M_plus M_minus r c)).2
    have hsub := (I_minus ^ k).sub_mem (hraw_minus r c) hred
    have hid :
        (crtRawGoldenMatrix k M_plus M_minus r c - M_minus r c) -
          (crtRawGoldenMatrix k M_plus M_minus r c -
            reduceGoldenModElevenPow k (crtRawGoldenMatrix k M_plus M_minus r c)) =
          X r c - M_minus r c := by
      dsimp [X, crtBalancedGoldenMatrix]
      ring
    rwa [hid] at hsub
  have hdet_cong : ∀ (J : Ideal GoldenInt) (M : Matrix μ ν GoldenInt),
      (∀ (r : μ) (c : ν), X r c - M r c ∈ J) →
      (goldenGramMatrix X).det - (goldenGramMatrix M).det ∈ J := by
    intro J M hXM
    rw [← Ideal.Quotient.eq]
    let q : GoldenInt →+* GoldenInt ⧸ J := Ideal.Quotient.mk J
    rw [RingHom.map_det q, RingHom.map_det q, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp only [goldenGramMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Ideal.Quotient.eq.mpr (hXM r i), Ideal.Quotient.eq.mpr (hXM r j)]
  exact ⟨hX_plus, hX_minus,
    hdet_cong (I_plus ^ k) M_plus hX_plus,
    hdet_cong (I_minus ^ k) M_minus hX_minus⟩

/-- **Concrete Archimedean Hadamard Upper Bounds for `crtBalancedGoldenMatrix`**:
for any `k : ℕ` and input matrices `M_plus, M_minus : Matrix μ ν GoldenInt`, the balanced CRT
matrix `X = crtBalancedGoldenMatrix k M_plus M_minus` satisfies explicit non-negativity and
Hadamard upper bounds at both real places `σ_+` and `σ_-` as well as on the global algebraic norm
`|(goldenNorm (det G(X)) : ℝ)|`. -/
theorem crtBalancedGoldenMatrix_archimedean_hadamard_bounds
    {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (k : ℕ) (M_plus M_minus : Matrix μ ν GoldenInt) :
    let X := crtBalancedGoldenMatrix k M_plus M_minus
    let B : ℝ := ((11 : ℝ) ^ k - 1) / 2
    0 ≤ goldenEmbedPlus (goldenGramMatrix X).det ∧
    goldenEmbedPlus (goldenGramMatrix X).det ≤
      ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 4) ^ Fintype.card ν ∧
    0 ≤ goldenEmbedMinus (goldenGramMatrix X).det ∧
    goldenEmbedMinus (goldenGramMatrix X).det ≤
      ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 2) ^ Fintype.card ν ∧
    |(goldenNorm (goldenGramMatrix X).det : ℝ)| ≤
      (((Fintype.card μ : ℝ) * goldenPhiPlus ^ 3 / 4) ^ 2 * (11 : ℝ) ^ (4 * k)) ^
        Fintype.card ν := by
  intro X B
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    have h1 : (1 : ℝ) ≤ (11 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hB_le : B ≤ (11 : ℝ) ^ k / 2 := by
    dsimp [B]; linarith
  have hmap_gram : ∀ σ : GoldenInt →+* ℝ,
      σ (goldenGramMatrix X).det = ((X.map σ)ᵀ * X.map σ).det := by
    intro σ
    rw [RingHom.map_det σ, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [goldenGramMatrix, Matrix.mul_apply, Matrix.transpose_apply]
  obtain ⟨hplus_nn, hplus_had⟩ := real_gram_det_nonneg_and_hadamard (X.map goldenEmbedPlus)
  obtain ⟨hminus_nn, hminus_had⟩ := real_gram_det_nonneg_and_hadamard (X.map goldenEmbedMinus)
  rw [← hmap_gram goldenEmbedPlus] at hplus_nn hplus_had
  rw [← hmap_gram goldenEmbedMinus] at hminus_nn hminus_had
  have hplus_had' :
      goldenEmbedPlus (goldenGramMatrix X).det ≤
        ∏ j : ν, ∑ r : μ, (goldenEmbedPlus (X r j)) ^ 2 := by
    simpa [Matrix.map_apply] using hplus_had
  have hminus_had' :
      goldenEmbedMinus (goldenGramMatrix X).det ≤
        ∏ j : ν, ∑ r : μ, (goldenEmbedMinus (X r j)) ^ 2 := by
    simpa [Matrix.map_apply] using hminus_had
  have hcol_plus : ∀ j : ν,
      (∑ r : μ, (goldenEmbedPlus (X r j)) ^ 2) ≤
        (Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 4 := by
    intro j
    have hentry : ∀ r : μ, (goldenEmbedPlus (X r j)) ^ 2 ≤ B ^ 2 * goldenPhiPlus ^ 4 := by
      intro r
      have hb := (reduceGoldenModElevenPow_archimedean_bounds k
        (crtRawGoldenMatrix k M_plus M_minus r j)).1
      have hsq : |goldenEmbedPlus (X r j)| ^ 2 ≤ (B * goldenPhiPlus ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hsq
      linarith [hsq, show (B * goldenPhiPlus ^ 2) ^ 2 = B ^ 2 * goldenPhiPlus ^ 4 by ring]
    calc (∑ r : μ, (goldenEmbedPlus (X r j)) ^ 2)
        ≤ ∑ _r : μ, (B ^ 2 * goldenPhiPlus ^ 4) := Finset.sum_le_sum fun r _ => hentry r
      _ = (Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hcol_minus : ∀ j : ν,
      (∑ r : μ, (goldenEmbedMinus (X r j)) ^ 2) ≤
        (Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 2 := by
    intro j
    have hentry : ∀ r : μ, (goldenEmbedMinus (X r j)) ^ 2 ≤ B ^ 2 * goldenPhiPlus ^ 2 := by
      intro r
      have hb := (reduceGoldenModElevenPow_archimedean_bounds k
        (crtRawGoldenMatrix k M_plus M_minus r j)).2
      have hsq : |goldenEmbedMinus (X r j)| ^ 2 ≤ (B * goldenPhiPlus) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hsq
      linarith [hsq, show (B * goldenPhiPlus) ^ 2 = B ^ 2 * goldenPhiPlus ^ 2 by ring]
    calc (∑ r : μ, (goldenEmbedMinus (X r j)) ^ 2)
        ≤ ∑ _r : μ, (B ^ 2 * goldenPhiPlus ^ 2) := Finset.sum_le_sum fun r _ => hentry r
      _ = (Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hplus_ub :
      goldenEmbedPlus (goldenGramMatrix X).det ≤
        ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 4) ^ Fintype.card ν := by
    refine hplus_had'.trans ?_
    calc (∏ j : ν, ∑ r : μ, (goldenEmbedPlus (X r j)) ^ 2)
        ≤ ∏ _j : ν, ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 4) :=
          real_prod_le_prod_of_nonneg Finset.univ _ _
            (fun j _ => Finset.sum_nonneg fun r _ => sq_nonneg (goldenEmbedPlus (X r j)))
            (fun j _ => hcol_plus j)
      _ = ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 4) ^ Fintype.card ν := by
          rw [Finset.prod_const, Finset.card_univ]
  have hminus_ub :
      goldenEmbedMinus (goldenGramMatrix X).det ≤
        ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 2) ^ Fintype.card ν := by
    refine hminus_had'.trans ?_
    calc (∏ j : ν, ∑ r : μ, (goldenEmbedMinus (X r j)) ^ 2)
        ≤ ∏ _j : ν, ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 2) :=
          real_prod_le_prod_of_nonneg Finset.univ _ _
            (fun j _ => Finset.sum_nonneg fun r _ => sq_nonneg (goldenEmbedMinus (X r j)))
            (fun j _ => hcol_minus j)
      _ = ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 2) ^ Fintype.card ν := by
          rw [Finset.prod_const, Finset.card_univ]
  refine ⟨hplus_nn, hplus_ub, hminus_nn, hminus_ub, ?_⟩
  rw [← goldenEmbedPlus_mul_minus, abs_of_nonneg (mul_nonneg hplus_nn hminus_nn)]
  have hprod_ub :
      goldenEmbedPlus (goldenGramMatrix X).det * goldenEmbedMinus (goldenGramMatrix X).det ≤
        (((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 4) *
          ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 2)) ^ Fintype.card ν := by
    rw [mul_pow]
    exact mul_le_mul hplus_ub hminus_ub hminus_nn
      (pow_nonneg (by positivity) _)
  refine hprod_ub.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hB_pow : B ^ 4 ≤ ((11 : ℝ) ^ k / 2) ^ 4 := pow_le_pow_left₀ hB_nn hB_le 4
  have h11_pow : ((11 : ℝ) ^ k / 2) ^ 4 = (11 : ℝ) ^ (4 * k) / 16 := by
    rw [div_pow, ← pow_mul, mul_comm k 4]
    norm_num
  have hbase_eq :
      ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 4) *
        ((Fintype.card μ : ℝ) * B ^ 2 * goldenPhiPlus ^ 2) =
      ((Fintype.card μ : ℝ) ^ 2 * goldenPhiPlus ^ 6) * B ^ 4 := by
    ring
  have htarget_eq :
      ((Fintype.card μ : ℝ) * goldenPhiPlus ^ 3 / 4) ^ 2 * (11 : ℝ) ^ (4 * k) =
      ((Fintype.card μ : ℝ) ^ 2 * goldenPhiPlus ^ 6) * ((11 : ℝ) ^ (4 * k) / 16) := by
    ring
  rw [hbase_eq, htarget_eq, ← h11_pow]
  have hcoef_nn : 0 ≤ (Fintype.card μ : ℝ) ^ 2 * goldenPhiPlus ^ 6 := by
    have hp : 0 ≤ goldenPhiPlus := le_of_lt goldenPhiPlus_pos
    positivity
  exact mul_le_mul_of_nonneg_left hB_pow hcoef_nn

/-- **Automatic Non-Vanishing of `crtBalancedGoldenMatrix` Gram Determinant under Exact Order**:
if `v_plus < k` and `det G(M_plus)` does not belong to `(3 + φ)^{v_plus + 1}`, then
`det G(crtBalancedGoldenMatrix k M_plus M_minus) ≠ 0`. -/
theorem crtBalancedGoldenMatrix_nonvanishing_of_exact_order
    {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    {k v_plus : ℕ} (M_plus M_minus : Matrix μ ν GoldenInt)
    (hlt : v_plus < k)
    (hnot_mem :
      (goldenGramMatrix M_plus).det ∉
        (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ (v_plus + 1)) :
    (goldenGramMatrix (crtBalancedGoldenMatrix k M_plus M_minus)).det ≠ 0 := by
  intro hzero
  have hcong :
      (goldenGramMatrix (crtBalancedGoldenMatrix k M_plus M_minus)).det -
        (goldenGramMatrix M_plus).det ∈
      (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k :=
    (crtBalancedGoldenMatrix_congruences k M_plus M_minus).2.2.1
  rw [hzero, zero_sub] at hcong
  have hmem_k : (goldenGramMatrix M_plus).det ∈
      (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k := by
    simpa using ((Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k).neg_mem hcong
  have hle :
      (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k ≤
        (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ (v_plus + 1) :=
    Ideal.pow_le_pow_right hlt
  exact hnot_mem (hle hmem_k)

/-- **Concrete Local Split-Place Baseline Capture for `crtBalancedGoldenMatrix`**:
whenever `v_plus ≤ k`, `v_minus ≤ k`, `det G(M_plus) ∈ (3 + φ)^{v_plus}`,
`det G(M_minus) ∈ (4 - φ)^{v_minus}`, and `det G(X) ≠ 0` for
`X = crtBalancedGoldenMatrix k M_plus M_minus`, `(3 + φ)^{v_plus} * (4 - φ)^{v_minus}` divides
`det G(X)` in `ℤ[φ]`, `11^(v_plus + v_minus) ≤ |goldenNorm (det G(X))|`, both real embeddings of
`det G(X)` are strictly positive, and the global product-formula inequality captures the full
split-place baseline:
`(v_plus + v_minus) * log 11 ≤ log (σ_+(det G(X))) + log (σ_-(det G(X)))`. -/
theorem crtBalancedGoldenMatrix_local_baseline_capture
    {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    {k v_plus v_minus : ℕ} (M_plus M_minus : Matrix μ ν GoldenInt)
    (hv_plus : v_plus ≤ k) (hv_minus : v_minus ≤ k)
    (hM_plus :
      (goldenGramMatrix M_plus).det ∈
        (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ v_plus)
    (hM_minus :
      (goldenGramMatrix M_minus).det ∈
        (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ v_minus)
    (hne : (goldenGramMatrix (crtBalancedGoldenMatrix k M_plus M_minus)).det ≠ 0) :
    let X := crtBalancedGoldenMatrix k M_plus M_minus
    goldenSplitPlus ^ v_plus * goldenSplitMinus ^ v_minus ∣ (goldenGramMatrix X).det ∧
    (11 : ℤ) ^ (v_plus + v_minus) ≤ |goldenNorm (goldenGramMatrix X).det| ∧
    0 < goldenEmbedPlus (goldenGramMatrix X).det ∧
    0 < goldenEmbedMinus (goldenGramMatrix X).det ∧
    ((v_plus + v_minus : ℕ) : ℝ) * Real.log 11 ≤
      Real.log (goldenEmbedPlus (goldenGramMatrix X).det) +
        Real.log (goldenEmbedMinus (goldenGramMatrix X).det) := by
  intro X
  have hcongs := crtBalancedGoldenMatrix_congruences k M_plus M_minus
  have hX_mem_plus :
      (goldenGramMatrix X).det ∈
        (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ v_plus := by
    have hdiff : (goldenGramMatrix X).det - (goldenGramMatrix M_plus).det ∈
        (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ v_plus :=
      Ideal.pow_le_pow_right hv_plus hcongs.2.2.1
    have hsum := ((Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ v_plus).add_mem hdiff hM_plus
    simpa using hsum
  have hX_mem_minus :
      (goldenGramMatrix X).det ∈
        (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ v_minus := by
    have hdiff : (goldenGramMatrix X).det - (goldenGramMatrix M_minus).det ∈
        (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ v_minus :=
      Ideal.pow_le_pow_right hv_minus hcongs.2.2.2
    have hsum := ((Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ v_minus).add_mem
      hdiff hM_minus
    simpa using hsum
  have hdvd :
      goldenSplitPlus ^ v_plus * goldenSplitMinus ^ v_minus ∣ (goldenGramMatrix X).det :=
    goldenSplit_pow_mul_dvd_of_mem_ideals hX_mem_plus hX_mem_minus
  obtain ⟨Q, hQ⟩ := hdvd
  have hnorm_ne : goldenNorm (goldenGramMatrix X).det ≠ 0 :=
    mt (goldenNorm_eq_zero_iff _).mp hne
  have hnorm_eq :
      goldenNorm (goldenGramMatrix X).det = (11 : ℤ) ^ (v_plus + v_minus) * goldenNorm Q := by
    rw [hQ, map_mul, map_mul, map_pow, map_pow, goldenNorm_splitPlus, goldenNorm_splitMinus,
      ← pow_add]
  have hQ_norm_pos : 1 ≤ |goldenNorm Q| := by
    have hQ_ne : goldenNorm Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hnorm_eq
      exact hnorm_ne hnorm_eq
    exact one_le_abs_int_of_ne_zero hQ_ne
  have hnorm_lb : (11 : ℤ) ^ (v_plus + v_minus) ≤ |goldenNorm (goldenGramMatrix X).det| := by
    rw [hnorm_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (11 : ℤ) ^ (v_plus + v_minus))]
    exact le_mul_of_one_le_right (by positivity) hQ_norm_pos
  have had := crtBalancedGoldenMatrix_archimedean_hadamard_bounds k M_plus M_minus
  have hplus_nn : 0 ≤ goldenEmbedPlus (goldenGramMatrix X).det := had.1
  have hminus_nn : 0 ≤ goldenEmbedMinus (goldenGramMatrix X).det := had.2.2.1
  have hprod_pos :
      0 < goldenEmbedPlus (goldenGramMatrix X).det * goldenEmbedMinus (goldenGramMatrix X).det := by
    rw [goldenEmbedPlus_mul_minus]
    have hge1 : (1 : ℤ) ≤ |goldenNorm (goldenGramMatrix X).det| :=
      le_trans (one_le_pow₀ (by decide)) hnorm_lb
    have hprod_nn : 0 ≤ (goldenNorm (goldenGramMatrix X).det : ℝ) := by
      rw [← goldenEmbedPlus_mul_minus]
      exact mul_nonneg hplus_nn hminus_nn
    have hnorm_int_nn : 0 ≤ goldenNorm (goldenGramMatrix X).det := by
      exact_mod_cast hprod_nn
    rw [abs_of_nonneg hnorm_int_nn] at hge1
    have hge1_real : (1 : ℝ) ≤ (goldenNorm (goldenGramMatrix X).det : ℝ) := by
      exact_mod_cast hge1
    linarith
  have hplus_pos : 0 < goldenEmbedPlus (goldenGramMatrix X).det := by
    rcases lt_or_eq_of_le hplus_nn with hlt | heq
    · exact hlt
    · rw [← heq, zero_mul] at hprod_pos
      exact False.elim (lt_irrefl 0 hprod_pos)
  have hminus_pos : 0 < goldenEmbedMinus (goldenGramMatrix X).det := by
    rcases lt_or_eq_of_le hminus_nn with hlt | heq
    · exact hlt
    · rw [← heq, mul_zero] at hprod_pos
      exact False.elim (lt_irrefl 0 hprod_pos)
  refine ⟨⟨Q, hQ⟩, hnorm_lb, hplus_pos, hminus_pos, ?_⟩
  have hprod_lb_real :
      (11 : ℝ) ^ (v_plus + v_minus) ≤
        goldenEmbedPlus (goldenGramMatrix X).det * goldenEmbedMinus (goldenGramMatrix X).det := by
    rw [goldenEmbedPlus_mul_minus]
    have hnorm_int_nn : 0 ≤ goldenNorm (goldenGramMatrix X).det := by
      have hr : 0 ≤ (goldenNorm (goldenGramMatrix X).det : ℝ) := by
        rw [← goldenEmbedPlus_mul_minus]
        exact le_of_lt hprod_pos
      exact_mod_cast hr
    rw [abs_of_nonneg hnorm_int_nn] at hnorm_lb
    exact_mod_cast hnorm_lb
  rw [← Real.log_mul (ne_of_gt hplus_pos) (ne_of_gt hminus_pos), ← Real.log_pow]
  exact Real.log_le_log (by positivity) hprod_lb_real

end

end BalancedCrtMatrixAndHadamardBounds

section ExponentialIdempotentBlowupAndExchangeBypass

/-- **Galois-Trace Congruence for Additive CRT Split-Place Idempotents**:
every `x ∈ ℤ[φ]` satisfying `x ∈ (3 + φ)^k` and `x - 1 ∈ (4 - φ)^k` has integer trace
`Tr(x) ≡ 1 (mod 11^k)`. -/
theorem additive_crt_idempotent_trace_mod_eleven_pow (k : ℕ) (x : GoldenInt)
    (hplus : x ∈ (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k)
    (hminus : x - 1 ∈ (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k) :
    (11 : ℤ) ^ k ∣ (goldenTrace x - 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hplus hminus
  obtain ⟨y, hy⟩ := hplus
  have hconj_mem :
      goldenConj x ∈ (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨goldenConj y, ?_⟩
    rw [hy, map_mul, map_pow, goldenConj_splitPlus]
  have htr_minus :
      ((goldenTrace x - 1 : ℤ) : GoldenInt) ∈
        (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hconj_mem ⊢
    obtain ⟨z₁, hz₁⟩ := hminus
    obtain ⟨z₂, hz₂⟩ := hconj_mem
    refine ⟨z₁ + z₂, ?_⟩
    have hsum : (x - 1) + goldenConj x = ((goldenTrace x - 1 : ℤ) : GoldenInt) := by
      have ht := goldenAdd_conj_eq_trace x
      push_cast
      linear_combination ht
    rw [← hsum, hz₁, hz₂, mul_add]
  have htr_plus :
      ((goldenTrace x - 1 : ℤ) : GoldenInt) ∈
        (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at htr_minus ⊢
    obtain ⟨w, hw⟩ := htr_minus
    refine ⟨goldenConj w, ?_⟩
    have hc := congrArg goldenConj hw
    rw [goldenConj_intCast, map_mul, map_pow, goldenConj_splitMinus] at hc
    exact hc
  obtain ⟨q, hq⟩ := goldenSplit_pow_mul_dvd_of_mem_ideals htr_plus htr_minus
  have heleven : goldenSplitPlus ^ k * goldenSplitMinus ^ k = (11 : GoldenInt) ^ k := by
    rw [← mul_pow, goldenSplit_mul_eq_eleven]
  rw [heleven] at hq
  have hpow_cast : ((11 : GoldenInt) ^ k) = (((11 ^ k : ℕ) : ℤ) : GoldenInt) := by
    push_cast; rfl
  rw [hpow_cast] at hq
  have ha := congrArg GoldenInt.a hq
  simp only [GoldenInt.intCast_a, GoldenInt.mul_a, GoldenInt.intCast_b, zero_mul, add_zero] at ha
  refine ⟨q.a, ?_⟩
  simpa using ha

private lemma split_ratio_cubic_aux :
    ∀ k : ℕ, 1 ≤ k →
      (goldenEmbedPlus goldenSplitPlus) ^ (3 * k) <
        (goldenEmbedPlus goldenSplitMinus) ^ k * ((11 : ℝ) ^ k - 1) ^ 2
  | 0, hk => absurd hk (by decide)
  | 1, _ => by
      simp only [Nat.mul_one, pow_one]
      have ha := goldenEmbedPlus_splitPlus_bounds
      have hb := goldenEmbedPlus_splitMinus_bounds
      have ha_pos : 0 < goldenEmbedPlus goldenSplitPlus := lt_trans (by norm_num) ha.1
      have ha3 : (goldenEmbedPlus goldenSplitPlus) ^ 3 < 125 := by
        calc (goldenEmbedPlus goldenSplitPlus) ^ 3
            < (5 : ℝ) ^ 3 := pow_lt_pow_left₀ ha.2 (le_of_lt ha_pos) (by decide)
          _ = 125 := by norm_num
      nlinarith [ha3, hb.1]
  | k + 2, _ => by
      have hih := split_ratio_cubic_aux (k + 1) (by omega)
      have ha := goldenEmbedPlus_splitPlus_bounds
      have hb := goldenEmbedPlus_splitMinus_bounds
      have ha_pos : 0 < goldenEmbedPlus goldenSplitPlus := lt_trans (by norm_num) ha.1
      have hb_pos : 0 < goldenEmbedPlus goldenSplitMinus := lt_trans (by norm_num) hb.1
      have ha3 : (goldenEmbedPlus goldenSplitPlus) ^ 3 < 125 := by
        calc (goldenEmbedPlus goldenSplitPlus) ^ 3
            < (5 : ℝ) ^ 3 := pow_lt_pow_left₀ ha.2 (le_of_lt ha_pos) (by decide)
          _ = 125 := by norm_num
      have h11_ge : (11 : ℝ) ≤ (11 : ℝ) ^ (k + 1) := by
        calc (11 : ℝ) = (11 : ℝ) ^ 1 := (pow_one 11).symm
          _ ≤ (11 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h11_step : 11 * ((11 : ℝ) ^ (k + 1) - 1) < (11 : ℝ) ^ (k + 2) - 1 := by
        rw [pow_succ _ (k + 1)]
        linarith
      have h11_sq :
          121 * ((11 : ℝ) ^ (k + 1) - 1) ^ 2 < ((11 : ℝ) ^ (k + 2) - 1) ^ 2 := by
        have hnn : 0 ≤ 11 * ((11 : ℝ) ^ (k + 1) - 1) := by linarith
        have hsq := pow_lt_pow_left₀ h11_step hnn (by decide : 2 ≠ 0)
        linarith [hsq,
          show (11 * ((11 : ℝ) ^ (k + 1) - 1)) ^ 2 = 121 * ((11 : ℝ) ^ (k + 1) - 1) ^ 2 by ring]
      have h121b : (goldenEmbedPlus goldenSplitPlus) ^ 3 < 121 * goldenEmbedPlus goldenSplitMinus :=
        by linarith [ha3, hb.1]
      have hlhs :
          (goldenEmbedPlus goldenSplitPlus) ^ (3 * (k + 2)) =
            (goldenEmbedPlus goldenSplitPlus) ^ 3 *
              (goldenEmbedPlus goldenSplitPlus) ^ (3 * (k + 1)) := by
        rw [show 3 * (k + 2) = 3 + 3 * (k + 1) by omega, pow_add]
      have hrhs :
          (goldenEmbedPlus goldenSplitMinus) ^ (k + 2) * ((11 : ℝ) ^ (k + 2) - 1) ^ 2 =
            goldenEmbedPlus goldenSplitMinus *
              (goldenEmbedPlus goldenSplitMinus) ^ (k + 1) * ((11 : ℝ) ^ (k + 2) - 1) ^ 2 := by
        rw [pow_succ']
      rw [hlhs, hrhs]
      have hstep1 :
          (goldenEmbedPlus goldenSplitPlus) ^ 3 *
              (goldenEmbedPlus goldenSplitPlus) ^ (3 * (k + 1)) <
            (121 * goldenEmbedPlus goldenSplitMinus) *
              ((goldenEmbedPlus goldenSplitMinus) ^ (k + 1) * ((11 : ℝ) ^ (k + 1) - 1) ^ 2) :=
        mul_lt_mul'' h121b hih (by positivity) (by positivity)
      have hstep2 :
          (121 * goldenEmbedPlus goldenSplitMinus) *
              ((goldenEmbedPlus goldenSplitMinus) ^ (k + 1) * ((11 : ℝ) ^ (k + 1) - 1) ^ 2) <
            goldenEmbedPlus goldenSplitMinus *
              (goldenEmbedPlus goldenSplitMinus) ^ (k + 1) * ((11 : ℝ) ^ (k + 2) - 1) ^ 2 := by
        have hpos_bk :
            0 < goldenEmbedPlus goldenSplitMinus * (goldenEmbedPlus goldenSplitMinus) ^ (k + 1) :=
          by positivity
        calc (121 * goldenEmbedPlus goldenSplitMinus) *
              ((goldenEmbedPlus goldenSplitMinus) ^ (k + 1) * ((11 : ℝ) ^ (k + 1) - 1) ^ 2)
            = (goldenEmbedPlus goldenSplitMinus * (goldenEmbedPlus goldenSplitMinus) ^ (k + 1)) *
                (121 * ((11 : ℝ) ^ (k + 1) - 1) ^ 2) := by ring
          _ < (goldenEmbedPlus goldenSplitMinus * (goldenEmbedPlus goldenSplitMinus) ^ (k + 1)) *
                ((11 : ℝ) ^ (k + 2) - 1) ^ 2 :=
              mul_lt_mul_of_pos_left h11_sq hpos_bk
      exact lt_trans hstep1 hstep2

noncomputable section

/-- **Universal Exponential Single-Embedding Blowup of Additive CRT Split-Place Idempotents**:
for **every** `k ≥ 1` and **every** lift `x ∈ ℤ[φ]` satisfying `x ∈ (3 + φ)^k` and
`x - 1 ∈ (4 - φ)^k`, the normalized squared single-embedding excess at `σ_+` or `σ_-` satisfies
`max(σ_+(x)² / (3 + φ_+)^{2k}, σ_-(x)² / (4 - φ_+)^{2k}) > (1 / 4) * ((3 + φ_+) / (4 - φ_+))^k`
with `(19 / 10)^k ≤ ((3 + φ_+) / (4 - φ_+))^k`. -/
theorem additive_crt_idempotent_exponential_archimedean_blowup
    {k : ℕ} (hk : 1 ≤ k) (x : GoldenInt)
    (hplus : x ∈ (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k)
    (hminus : x - 1 ∈ (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k) :
    let a_plus := goldenEmbedPlus goldenSplitPlus
    let b_plus := goldenEmbedPlus goldenSplitMinus
    ((1 / 4 : ℝ) * (19 / 10 : ℝ) ^ k ≤ (1 / 4 : ℝ) * (a_plus / b_plus) ^ k) ∧
    ((1 / 4 : ℝ) * (a_plus / b_plus) ^ k < (goldenEmbedPlus x) ^ 2 / a_plus ^ (2 * k) ∨
     (1 / 4 : ℝ) * (a_plus / b_plus) ^ k < (goldenEmbedMinus x) ^ 2 / b_plus ^ (2 * k)) := by
  intro a_plus b_plus
  have ha_pos : 0 < a_plus := lt_trans (by norm_num) goldenEmbedPlus_splitPlus_bounds.1
  have hb_pos : 0 < b_plus := lt_trans (by norm_num) goldenEmbedPlus_splitMinus_bounds.1
  have hrat_pow :
      (1 / 4 : ℝ) * (19 / 10 : ℝ) ^ k ≤ (1 / 4 : ℝ) * (a_plus / b_plus) ^ k :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) goldenEmbedPlus_split_ratio_ge k) (by norm_num)
  refine ⟨hrat_pow, ?_⟩
  have htr_dvd := additive_crt_idempotent_trace_mod_eleven_pow k x hplus hminus
  have hx_ne : x ≠ 0 := by
    rintro rfl
    rw [zero_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hminus
    obtain ⟨q, hq⟩ := hminus
    have hnorm := congrArg goldenNorm hq
    rw [map_mul, map_pow, goldenNorm_splitMinus] at hnorm
    have hnorm_neg_one : goldenNorm (-1 : GoldenInt) = 1 := by
      change (-1 : ℤ) ^ 2 + (-1) * 0 - 0 ^ 2 = 1; norm_num
    rw [hnorm_neg_one] at hnorm
    have h11_ge : (11 : ℤ) ≤ (11 : ℤ) ^ k := by
      calc (11 : ℤ) = (11 : ℤ) ^ 1 := (pow_one 11).symm
        _ ≤ (11 : ℤ) ^ k := pow_le_pow_right₀ (by decide) hk
    have hq_ne : goldenNorm q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hnorm; omega
    have habs := congrArg abs hnorm
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (11 : ℤ) ^ k)] at habs
    have hge : (11 : ℤ) ^ k ≤ (11 : ℤ) ^ k * |goldenNorm q| :=
      le_mul_of_one_le_right (by positivity) (one_le_abs_int_of_ne_zero hq_ne)
    have h1_abs : |(1 : ℤ)| = 1 := rfl
    rw [h1_abs] at habs
    omega
  let u : ℝ := goldenEmbedPlus x
  let v : ℝ := goldenEmbedMinus x
  have huv_add : u + v = (goldenTrace x : ℝ) := goldenEmbedPlus_add_minus x
  have huv_mul : u * v = (goldenNorm x : ℝ) := goldenEmbedPlus_mul_minus x
  by_cases hT : goldenTrace x = 1
  · right
    have hu_eq : u = 1 - v := by
      rw [hT, Int.cast_one] at huv_add
      linarith
    have hplus_dvd : goldenSplitPlus ^ k ∣ x := by
      rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hplus
    obtain ⟨y, hy⟩ := hplus_dvd
    have hnorm_ne : goldenNorm x ≠ 0 := mt (goldenNorm_eq_zero_iff x).mp hx_ne
    have hnorm_eq : goldenNorm x = (11 : ℤ) ^ k * goldenNorm y := by
      rw [hy, map_mul, map_pow, goldenNorm_splitPlus]
    have hy_ne : goldenNorm y ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hnorm_eq; exact hnorm_ne hnorm_eq
    have habs_norm : (11 : ℤ) ^ k ≤ |goldenNorm x| := by
      rw [hnorm_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (11 : ℤ) ^ k)]
      exact le_mul_of_one_le_right (by positivity) (one_le_abs_int_of_ne_zero hy_ne)
    have habs_real : (11 : ℝ) ^ k ≤ |u * v| := by
      rw [huv_mul]
      have hcast : (((11 : ℤ) ^ k : ℤ) : ℝ) ≤ (|goldenNorm x| : ℝ) := by
        exact_mod_cast habs_norm
      simpa [Int.cast_abs] using hcast
    have h11_ge : (11 : ℝ) ≤ (11 : ℝ) ^ k := by
      calc (11 : ℝ) = (11 : ℝ) ^ 1 := (pow_one 11).symm
        _ ≤ (11 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have huv_neg : u * v < 0 := by
      by_contra hnn_not
      have hnn : 0 ≤ u * v := not_lt.mp hnn_not
      rw [abs_of_nonneg hnn] at habs_real
      have hquarter : 4 * (u * v) = 1 - (2 * v - 1) ^ 2 := by
        rw [hu_eq]; ring
      nlinarith [habs_real, h11_ge, hquarter, sq_nonneg (2 * v - 1)]
    rw [abs_of_neg huv_neg] at habs_real
    have h2v_sq : 1 + 4 * (11 : ℝ) ^ k ≤ (2 * v - 1) ^ 2 := by
      have hquarter : (2 * v - 1) ^ 2 = 1 - 4 * (u * v) := by
        rw [hu_eq]; ring
      linarith
    have hv_sq_gt : (1 / 4 : ℝ) * (11 : ℝ) ^ k < v ^ 2 := by
      have hid : (16 / 3 : ℝ) * v ^ 2 + 4 =
          (2 * v - 1) ^ 2 + (1 / 3 : ℝ) * (2 * v + 3) ^ 2 := by ring
      nlinarith [h2v_sq, h11_ge, hid, sq_nonneg (2 * v + 3)]
    have hab_eleven : (11 : ℝ) ^ k = a_plus ^ k * b_plus ^ k := by
      rw [← mul_pow, goldenEmbedPlus_split_mul]
    rw [hab_eleven] at hv_sq_gt
    have hb2k_pos : 0 < b_plus ^ (2 * k) := by positivity
    rw [lt_div_iff₀ hb2k_pos]
    have hrhs_eq :
        (1 / 4 : ℝ) * (a_plus / b_plus) ^ k * b_plus ^ (2 * k) =
          (1 / 4 : ℝ) * (a_plus ^ k * b_plus ^ k) := by
      rw [div_pow, show 2 * k = k + k by omega, pow_add]
      field_simp [ne_of_gt (pow_pos hb_pos k)]
    linarith [hv_sq_gt, hrhs_eq]
  · obtain ⟨q, hq⟩ := htr_dvd
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact hT (by omega)
    have habs_tr : (11 : ℤ) ^ k - 1 ≤ |goldenTrace x| := by
      have habs_diff : (11 : ℤ) ^ k ≤ |goldenTrace x - 1| := by
        rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (11 : ℤ) ^ k)]
        exact le_mul_of_one_le_right (by positivity) (one_le_abs_int_of_ne_zero hq_ne)
      have htri : |goldenTrace x - 1| ≤ |goldenTrace x| + |(1 : ℤ)| := by
        simpa [sub_eq_add_neg] using abs_add_le (goldenTrace x) (-1 : ℤ)
      have h1_abs : |(1 : ℤ)| = 1 := rfl
      rw [h1_abs] at htri
      linarith
    have habs_uv : (11 : ℝ) ^ k - 1 ≤ |u| + |v| := by
      have hcast : (((11 : ℤ) ^ k - 1 : ℤ) : ℝ) ≤ (|goldenTrace x| : ℝ) := by
        exact_mod_cast habs_tr
      have hcast' : (11 : ℝ) ^ k - 1 ≤ |((goldenTrace x : ℤ) : ℝ)| := by
        simpa [Int.cast_abs] using hcast
      rw [← huv_add] at hcast'
      exact le_trans hcast' (abs_add_le u v)
    have h11_ge : (11 : ℝ) ≤ (11 : ℝ) ^ k := by
      calc (11 : ℝ) = (11 : ℝ) ^ 1 := (pow_one 11).symm
        _ ≤ (11 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hcubic := split_ratio_cubic_aux k hk
    have hfrac_lt :
        (1 / 4 : ℝ) * (a_plus / b_plus) ^ k <
          ((11 : ℝ) ^ k - 1) ^ 2 / (4 * a_plus ^ (2 * k)) := by
      have hbk_pos : 0 < b_plus ^ k := pow_pos hb_pos k
      rw [div_pow, lt_div_iff₀ (by positivity : 0 < 4 * a_plus ^ (2 * k))]
      have hlhs_eq :
          (1 / 4 : ℝ) * (a_plus ^ k / b_plus ^ k) * (4 * a_plus ^ (2 * k)) =
            a_plus ^ (3 * k) / b_plus ^ k := by
        rw [show 3 * k = k + 2 * k by omega, pow_add]
        field_simp [ne_of_gt hbk_pos]
      rw [hlhs_eq, div_lt_iff₀ hbk_pos]
      linarith [hcubic,
        show ((11 : ℝ) ^ k - 1) ^ 2 * b_plus ^ k = b_plus ^ k * ((11 : ℝ) ^ k - 1) ^ 2 by ring]
    by_cases hu_big_le : ((11 : ℝ) ^ k - 1) / 2 ≤ |u|
    · left
      have hu_sq : (((11 : ℝ) ^ k - 1) / 2) ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (by linarith) hu_big_le 2
      have hdiv_le :
          ((11 : ℝ) ^ k - 1) ^ 2 / (4 * a_plus ^ (2 * k)) ≤ u ^ 2 / a_plus ^ (2 * k) := by
        have hrew : ((11 : ℝ) ^ k - 1) ^ 2 / (4 * a_plus ^ (2 * k)) =
            (((11 : ℝ) ^ k - 1) / 2) ^ 2 / a_plus ^ (2 * k) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hu_sq (by positivity)
      exact lt_of_lt_of_le hfrac_lt hdiv_le
    · right
      have hu_big : |u| < ((11 : ℝ) ^ k - 1) / 2 := not_le.mp hu_big_le
      have hv_big : ((11 : ℝ) ^ k - 1) / 2 ≤ |v| := by linarith
      have hv_sq : (((11 : ℝ) ^ k - 1) / 2) ^ 2 ≤ v ^ 2 := by
        rw [← sq_abs v]
        exact pow_le_pow_left₀ (by linarith) hv_big 2
      have hb_le_a : b_plus ^ (2 * k) ≤ a_plus ^ (2 * k) := by
        have hlt_ba : b_plus < a_plus :=
          lt_trans goldenEmbedPlus_splitMinus_bounds.2
            (lt_trans (by norm_num) goldenEmbedPlus_splitPlus_bounds.1)
        exact pow_le_pow_left₀ (le_of_lt hb_pos) (le_of_lt hlt_ba) (2 * k)
      have hdiv_le :
          ((11 : ℝ) ^ k - 1) ^ 2 / (4 * a_plus ^ (2 * k)) ≤ v ^ 2 / b_plus ^ (2 * k) := by
        calc ((11 : ℝ) ^ k - 1) ^ 2 / (4 * a_plus ^ (2 * k))
            = (((11 : ℝ) ^ k - 1) / 2) ^ 2 / a_plus ^ (2 * k) := by ring
          _ ≤ v ^ 2 / a_plus ^ (2 * k) :=
              div_le_div_of_nonneg_right hv_sq (by positivity)
          _ ≤ v ^ 2 / b_plus ^ (2 * k) :=
              div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) hb_le_a
      exact lt_of_lt_of_le hfrac_lt hdiv_le

/-- **Matrix-Level Column Hadamard Excess for Entrywise Additive CRT Lifts**:
for **any** evaluation matrix `X : Matrix μ ν GoldenInt` congruent mod `(3 + φ)^k` (`k ≥ 1`) to a
matrix `M_plus` whose `j₀`-th column vanishes mod `(3 + φ)^k` and congruent mod `(4 - φ)^k` to a
matrix `M_minus` with `M_minus r₀ j₀ ≡ 1 (mod (4 - φ)^k)`, the `j₀`-th Hadamard squared column norm
`∑ r : μ, (σ(X r j₀))²` exceeds `(1 / 4) * (19 / 10)^k` times the single-embedding split-place
baseline `(σ(3 + φ))^{2k}` at one of `σ ∈ {σ_+, σ_-}`. -/
theorem additive_crt_matrix_column_hadamard_exponential_excess
    {μ ν : Type*} [Fintype μ]
    {k : ℕ} (hk : 1 ≤ k) (X M_plus M_minus : Matrix μ ν GoldenInt) (r₀ : μ) (j₀ : ν)
    (hX_plus : ∀ r : μ, X r j₀ - M_plus r j₀ ∈
      (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k)
    (hM_plus_col : ∀ r : μ, M_plus r j₀ ∈
      (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k)
    (hX_minus : X r₀ j₀ - M_minus r₀ j₀ ∈
      (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k)
    (hM_minus_entry : M_minus r₀ j₀ - 1 ∈
      (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k) :
    ((1 / 4 : ℝ) * (19 / 10 : ℝ) ^ k * (goldenEmbedPlus goldenSplitPlus) ^ (2 * k) <
      ∑ r : μ, (goldenEmbedPlus (X r j₀)) ^ 2) ∨
    ((1 / 4 : ℝ) * (19 / 10 : ℝ) ^ k * (goldenEmbedMinus goldenSplitPlus) ^ (2 * k) <
      ∑ r : μ, (goldenEmbedMinus (X r j₀)) ^ 2) := by
  have hx_plus : X r₀ j₀ ∈ (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k := by
    have hsum := ((Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ k).add_mem
      (hX_plus r₀) (hM_plus_col r₀)
    simpa using hsum
  have hx_minus : X r₀ j₀ - 1 ∈ (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k := by
    have hsum := ((Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ k).add_mem
      hX_minus hM_minus_entry
    have hid : (X r₀ j₀ - M_minus r₀ j₀) + (M_minus r₀ j₀ - 1) = X r₀ j₀ - 1 := by ring
    rwa [hid] at hsum
  obtain ⟨hrat, hblow⟩ :=
    additive_crt_idempotent_exponential_archimedean_blowup hk (X r₀ j₀) hx_plus hx_minus
  have ha_pos : 0 < goldenEmbedPlus goldenSplitPlus :=
    lt_trans (by norm_num) goldenEmbedPlus_splitPlus_bounds.1
  have hb_pos : 0 < goldenEmbedPlus goldenSplitMinus :=
    lt_trans (by norm_num) goldenEmbedPlus_splitMinus_bounds.1
  rcases hblow with h_plus | h_minus
  · left
    have h1 : (1 / 4 : ℝ) * (19 / 10 : ℝ) ^ k <
        (goldenEmbedPlus (X r₀ j₀)) ^ 2 / (goldenEmbedPlus goldenSplitPlus) ^ (2 * k) :=
      lt_of_le_of_lt hrat h_plus
    have h2 :
        (1 / 4 : ℝ) * (19 / 10 : ℝ) ^ k * (goldenEmbedPlus goldenSplitPlus) ^ (2 * k) <
          (goldenEmbedPlus (X r₀ j₀)) ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp h1
    have hsum_ge :
        (goldenEmbedPlus (X r₀ j₀)) ^ 2 ≤ ∑ r : μ, (goldenEmbedPlus (X r j₀)) ^ 2 :=
      Finset.single_le_sum (f := fun r => (goldenEmbedPlus (X r j₀)) ^ 2)
        (fun r _ => sq_nonneg (goldenEmbedPlus (X r j₀))) (Finset.mem_univ r₀)
    exact lt_of_lt_of_le h2 hsum_ge
  · right
    have hconj_eq : goldenEmbedMinus goldenSplitPlus = goldenEmbedPlus goldenSplitMinus := by
      rw [goldenEmbedMinus_eq_plus_conj, goldenConj_splitPlus]
    rw [hconj_eq]
    have h1 : (1 / 4 : ℝ) * (19 / 10 : ℝ) ^ k <
        (goldenEmbedMinus (X r₀ j₀)) ^ 2 / (goldenEmbedPlus goldenSplitMinus) ^ (2 * k) :=
      lt_of_le_of_lt hrat h_minus
    have h2 :
        (1 / 4 : ℝ) * (19 / 10 : ℝ) ^ k * (goldenEmbedPlus goldenSplitMinus) ^ (2 * k) <
          (goldenEmbedMinus (X r₀ j₀)) ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp h1
    have hsum_ge :
        (goldenEmbedMinus (X r₀ j₀)) ^ 2 ≤ ∑ r : μ, (goldenEmbedMinus (X r j₀)) ^ 2 :=
      Finset.single_le_sum (f := fun r => (goldenEmbedMinus (X r j₀)) ^ 2)
        (fun r _ => sq_nonneg (goldenEmbedMinus (X r j₀))) (Finset.mem_univ r₀)
    exact lt_of_lt_of_le h2 hsum_ge

/-- **Fixed-Determinant Local Exchange-Ratio Baseline Capture without CRT Blowup**
(`rh-outline.pdf` §14, Eq. `(8.26)–(8.27)` and `(14.1)–(14.2)`):
for **one fixed untwisted matrix** `X_one : Matrix μ ν GoldenInt` whose Gram determinant
`H_one = (goldenGramMatrix X_one).det` is nonzero, if local exchange relations at the two split
primes `(3 + φ)` and `(4 - φ)` express `A_plus * H_one = (3 + φ)^{v_plus} * B_plus` (with
`(3 + φ) ∤ A_plus`) and `A_minus * H_one = (4 - φ)^{v_minus} * B_minus` (with
`(4 - φ) ∤ A_minus`), then **without any CRT modification of `X_one`**:
1. `(3 + φ)^{v_plus} * (4 - φ)^{v_minus} ∣ H_one` and `11^(v_plus + v_minus) ≤ |goldenNorm H_one|`;
2. both real embeddings of `H_one` are bounded directly by the untwisted Hadamard column-norm
   products of `X_one`; and
3. `(v_plus + v_minus) * log 11 ≤ log (σ_+(H_one)) + log (σ_-(H_one))`. -/
theorem fixed_untwisted_gram_local_exchange_baseline_capture
    {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (X_one : Matrix μ ν GoldenInt)
    {v_plus v_minus : ℕ} {A_plus B_plus A_minus B_minus : GoldenInt}
    (hH_ne : (goldenGramMatrix X_one).det ≠ 0)
    (hA_plus : ¬ (goldenSplitPlus ∣ A_plus))
    (hexch_plus : A_plus * (goldenGramMatrix X_one).det = goldenSplitPlus ^ v_plus * B_plus)
    (hA_minus : ¬ (goldenSplitMinus ∣ A_minus))
    (hexch_minus : A_minus * (goldenGramMatrix X_one).det = goldenSplitMinus ^ v_minus * B_minus) :
    let H_one := (goldenGramMatrix X_one).det
    (goldenSplitPlus ^ v_plus * goldenSplitMinus ^ v_minus ∣ H_one) ∧
    ((11 : ℤ) ^ (v_plus + v_minus) ≤ |goldenNorm H_one|) ∧
    (0 < goldenEmbedPlus H_one ∧
      goldenEmbedPlus H_one ≤ ∏ j : ν, ∑ r : μ, (goldenEmbedPlus (X_one r j)) ^ 2) ∧
    (0 < goldenEmbedMinus H_one ∧
      goldenEmbedMinus H_one ≤ ∏ j : ν, ∑ r : μ, (goldenEmbedMinus (X_one r j)) ^ 2) ∧
    (((v_plus + v_minus : ℕ) : ℝ) * Real.log 11 ≤
      Real.log (goldenEmbedPlus H_one) + Real.log (goldenEmbedMinus H_one)) := by
  intro H_one
  have hdvd_plus : goldenSplitPlus ^ v_plus ∣ H_one :=
    goldenSplitPlus_pow_dvd_of_coprime_mul v_plus hA_plus hexch_plus
  have hdvd_minus : goldenSplitMinus ^ v_minus ∣ H_one :=
    goldenSplitMinus_pow_dvd_of_coprime_mul v_minus hA_minus hexch_minus
  have hmem_plus : H_one ∈ (Ideal.span ({goldenSplitPlus} : Set GoldenInt)) ^ v_plus := by
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hmem_minus : H_one ∈ (Ideal.span ({goldenSplitMinus} : Set GoldenInt)) ^ v_minus := by
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hdvd_both : goldenSplitPlus ^ v_plus * goldenSplitMinus ^ v_minus ∣ H_one :=
    goldenSplit_pow_mul_dvd_of_mem_ideals hmem_plus hmem_minus
  obtain ⟨Q, hQ⟩ := hdvd_both
  have hnorm_ne : goldenNorm H_one ≠ 0 := mt (goldenNorm_eq_zero_iff H_one).mp hH_ne
  have hnorm_eq : goldenNorm H_one = (11 : ℤ) ^ (v_plus + v_minus) * goldenNorm Q := by
    rw [hQ, map_mul, map_mul, map_pow, map_pow, goldenNorm_splitPlus, goldenNorm_splitMinus,
      ← pow_add]
  have hQ_ne : goldenNorm Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hnorm_eq; exact hnorm_ne hnorm_eq
  have hnorm_lb : (11 : ℤ) ^ (v_plus + v_minus) ≤ |goldenNorm H_one| := by
    rw [hnorm_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (11 : ℤ) ^ (v_plus + v_minus))]
    exact le_mul_of_one_le_right (by positivity) (one_le_abs_int_of_ne_zero hQ_ne)
  have hmap_gram : ∀ σ : GoldenInt →+* ℝ,
      σ H_one = ((X_one.map σ)ᵀ * X_one.map σ).det := by
    intro σ
    dsimp [H_one]
    rw [RingHom.map_det σ, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [goldenGramMatrix, Matrix.mul_apply, Matrix.transpose_apply]
  obtain ⟨hplus_nn, hplus_had⟩ := real_gram_det_nonneg_and_hadamard (X_one.map goldenEmbedPlus)
  obtain ⟨hminus_nn, hminus_had⟩ := real_gram_det_nonneg_and_hadamard (X_one.map goldenEmbedMinus)
  rw [← hmap_gram goldenEmbedPlus] at hplus_nn hplus_had
  rw [← hmap_gram goldenEmbedMinus] at hminus_nn hminus_had
  have hplus_had' :
      goldenEmbedPlus H_one ≤ ∏ j : ν, ∑ r : μ, (goldenEmbedPlus (X_one r j)) ^ 2 := by
    simpa [Matrix.map_apply] using hplus_had
  have hminus_had' :
      goldenEmbedMinus H_one ≤ ∏ j : ν, ∑ r : μ, (goldenEmbedMinus (X_one r j)) ^ 2 := by
    simpa [Matrix.map_apply] using hminus_had
  have hprod_pos : 0 < goldenEmbedPlus H_one * goldenEmbedMinus H_one := by
    rw [goldenEmbedPlus_mul_minus]
    have hprod_nn : 0 ≤ (goldenNorm H_one : ℝ) := by
      rw [← goldenEmbedPlus_mul_minus]
      exact mul_nonneg hplus_nn hminus_nn
    have hnorm_int_nn : 0 ≤ goldenNorm H_one := by exact_mod_cast hprod_nn
    have hge1 : (1 : ℤ) ≤ goldenNorm H_one := by
      have h1 : (1 : ℤ) ≤ |goldenNorm H_one| := le_trans (one_le_pow₀ (by decide)) hnorm_lb
      rwa [abs_of_nonneg hnorm_int_nn] at h1
    have hge1_real : (1 : ℝ) ≤ (goldenNorm H_one : ℝ) := by exact_mod_cast hge1
    linarith
  have hplus_pos : 0 < goldenEmbedPlus H_one := by
    rcases lt_or_eq_of_le hplus_nn with hlt | heq
    · exact hlt
    · rw [← heq, zero_mul] at hprod_pos; exact False.elim (lt_irrefl 0 hprod_pos)
  have hminus_pos : 0 < goldenEmbedMinus H_one := by
    rcases lt_or_eq_of_le hminus_nn with hlt | heq
    · exact hlt
    · rw [← heq, mul_zero] at hprod_pos; exact False.elim (lt_irrefl 0 hprod_pos)
  have hprod_lb_real :
      (11 : ℝ) ^ (v_plus + v_minus) ≤ goldenEmbedPlus H_one * goldenEmbedMinus H_one := by
    rw [goldenEmbedPlus_mul_minus]
    have hnorm_int_nn : 0 ≤ goldenNorm H_one := by
      have hr : 0 ≤ (goldenNorm H_one : ℝ) := by
        rw [← goldenEmbedPlus_mul_minus]; exact le_of_lt hprod_pos
      exact_mod_cast hr
    rw [abs_of_nonneg hnorm_int_nn] at hnorm_lb
    exact_mod_cast hnorm_lb
  refine ⟨⟨Q, hQ⟩, hnorm_lb, ⟨hplus_pos, hplus_had'⟩, ⟨hminus_pos, hminus_had'⟩, ?_⟩
  rw [← Real.log_mul (ne_of_gt hplus_pos) (ne_of_gt hminus_pos), ← Real.log_pow]
  exact Real.log_le_log (by positivity) hprod_lb_real

/-- **Necessity of Ideal-Preserving `conjMap` (`RingHom.id` vs Galois Conjugation `goldenConj`)**:
because `goldenConj` swaps `(3 + φ)` and `(4 - φ)`, the Galois-conjugated scalar Gram product
`goldenConj x * x = (goldenNorm x : GoldenInt)` lies in `ℤ`, so it can never simultaneously lie in
`(3 + φ)` and equal `1` modulo `(4 - φ)`. Thus split-place Gram determinant congruences on totally
real `ℤ[φ]` specifically require the ideal-preserving identity involution `goldenGramMatrix X = Xᵀ * X`. -/
theorem goldenConj_gram_cannot_separate_split_residues (x : GoldenInt) :
    ¬ (goldenConj x * x ∈ Ideal.span ({goldenSplitPlus} : Set GoldenInt) ∧
       goldenConj x * x - 1 ∈ Ideal.span ({goldenSplitMinus} : Set GoldenInt)) := by
  rintro ⟨hp, hm⟩
  rw [mul_comm, goldenMul_conj_eq_norm, Ideal.mem_span_singleton] at hp hm
  have h1 : (11 : ℤ) ∣ goldenNorm x := by
    have hd := (goldenSplitPlus_dvd_iff_eleven_dvd (goldenNorm x : GoldenInt)).mp hp
    simpa using hd
  have h2 : (11 : ℤ) ∣ (goldenNorm x - 1) := by
    have hd := (goldenSplitMinus_dvd_iff_eleven_dvd ((goldenNorm x : GoldenInt) - 1)).mp hm
    simpa using hd
  have hdiff : (11 : ℤ) ∣ (goldenNorm x - (goldenNorm x - 1)) := dvd_sub h1 h2
  simp only [sub_sub_cancel] at hdiff
  omega

end

end ExponentialIdempotentBlowupAndExchangeBypass

end TruthMines.SplitPlaceGramAndArtinCofactor
