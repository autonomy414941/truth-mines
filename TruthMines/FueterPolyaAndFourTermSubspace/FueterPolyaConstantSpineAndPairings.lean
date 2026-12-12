import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Basic.Real.Basic
import TruthMines.FueterPolyaAndFourTermSubspace.FourTermDegreeThreeAndSubsumBarriers

/-!
# `FueterPolyaConjecture` & `FueterPolyaExplicit`: 9-Level Tower Spine, Explicit-to-General Reduction, Cantor Pairings, and Affine-Linear / Parity Obstructions

Formalizes `FueterPolyaConjecture.lean` and `FueterPolyaExplicit.lean` from Levent Alpöge's
December 7, 2026 release verbatim — including `BinaryPolynomial`, `evaluation`, `integerEvaluation`,
`NotOntoNat`, `PairingUnique`, `NoIntPairing`, `NoRatPairing`, `RatInjective`, the full 50-step
`constantZero` / `kappa1..kappa41` / `subspaceConstant` / `termsConst` constant spine, and
`InjectiveFrom 421` — and proves four unconditional theorems in pure-kernel Lean 4:

1. **Height-9 Tower Lower Bound on `subspaceConstant` / `termsConst` & Exact Bridge From
   `FueterPolyaExplicit.Statement` to `FueterPolyaConjecture`
   (`iter_two_pow_nine_le_subspaceConstant`, `iter_two_pow_six_421_le_termsConst_threshold`,
   `fueterPolyaExplicit_implies_fueterPolya_ratInjective_clause`)**:
   Traces the entire `kappa1..kappa41` -> `subspaceConstant` -> `termsConst` chain to prove
   `(fun x : ℕ => 2 ^ x)^[9] 421 ≤ subspaceConstant 2 1 0 ≤ termsConst`, hence
   `(fun x : ℕ => 2 ^ x)^[6] 421 ≤ 24 + 2 * termsConst`, proving unconditionally that
   `FueterPolyaExplicit.Statement` (`InjectiveFrom 421`) implies the `RatInjective (24 + 2 * A)`
   half of `FueterPolyaConjecture.RationalCase`.

2. **Constructive Cantor Pairing Bijections Satisfying `PairingUnique` & Failure on `ℤ × ℤ`
   (`cantorPairing_first_satisfies_pairingUnique`, `cantorPairing_second_satisfies_pairingUnique`,
   `cantorPolynomials_not_onto_nat_on_int`, `cantorPolynomials_not_injective_on_int`)**:
   Constructs both Cantor triangular equivalences `ℕ × ℕ ≃ ℕ` structurally, proves that both
   quadratic polynomials `f₁, f₂` in `PairingUnique` realize bijections `ℕ × ℕ → ℕ`, and proves
   that over `ℤ × ℤ` both polynomials take negative values (`-1 ∉ range Nat.cast`) and fail
   injectivity (`(0, 0)` and `(-1, 2)` / `(2, -1)` collide).

3. **Unconditional Settlement of `NotOntoNat`, `NoIntPairing`, and `NoRatPairing` for All
   Affine-Linear Polynomials (`notOntoNat_of_totalDegree_le_one`,
   `noIntPairing_of_totalDegree_le_one`, `noRatPairing_of_totalDegree_le_one`)**:
   Proves all three non-existence statements unconditionally for every `f : MvPolynomial (Fin 2) ℚ`
   of total degree `≤ 1`.

4. **Sharpness of `Odd n` and `1 ≤ N` in `RatInjective N`
   (`not_injective_pow_add_three_mul_at_one`, `not_injective_pow_add_three_mul_of_even`,
   `not_ratInjective_zero`)**:
   Proves `(x, y) ↦ x ^ n + 3 * y ^ n` fails injectivity on `ℚ × ℚ` at `n = 1` (hence
   `¬ RatInjective 0`) and at every even exponent `n` (`Even n`).
-/

set_option autoImplicit false

namespace TruthMines.FueterPolyaAndFourTermSubspace

open MvPolynomial

/-! ## Section 1: Verbatim `FueterPolyaConjecture` & `FueterPolyaExplicit` Definitions -/

/-- Verbatim `BinaryPolynomial` from `FueterPolyaConjecture.lean`. -/
abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

/-- Verbatim `evaluation` from `FueterPolyaConjecture.lean`. -/
noncomputable def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ :=
  eval ![z.1, z.2] f

/-- Verbatim `integerEvaluation` from `FueterPolyaConjecture.lean`. -/
noncomputable def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ :=
  evaluation f ((z.1 : ℚ), (z.2 : ℚ))

/-- Verbatim `NotOntoNat` from `FueterPolyaConjecture.lean`. -/
def NotOntoNat : Prop :=
  ∀ f : BinaryPolynomial, Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)

/-- Verbatim `PairingUnique` from `FueterPolyaConjecture.lean`. -/
def PairingUnique : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
    (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
      2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨
        2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

/-- Verbatim `NoIntPairing` from `FueterPolyaConjecture.lean`. -/
def NoIntPairing : Prop :=
  ∀ f : BinaryPolynomial,
    ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

/-- Verbatim `NoRatPairing` from `FueterPolyaConjecture.lean`. -/
def NoRatPairing : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℚ,
    ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

/-! ### Verbatim 50-Step `FueterPolyaConjecture` Constant Spine (`kappa1..kappa41` -> `termsConst`) -/

def fpConstantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

def fpComparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def fpComparisonConstantDiagonal (k : ℕ) : ℕ := fpComparisonConstant (k ^ 2) k k

def fpAuxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)

def fpConstantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def fpConstantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (fpConstantSizeC k) + 1) * fpConstantSizeC k

def fpConstantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2

def fpDerivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := fpConstantH (fpConstantC (fpConstantM D P))

def fpConstantZero : ℕ → ℕ :=
  fpDerivativeConstant fpComparisonConstantDiagonal fpAuxiliaryConstant

def fpPrimitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def fpNormFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def fpBlockSize (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (kappa1 k k + fpNormFormConstant k + fpPrimitiveElementConstant k)

def kappa2 (m Ds : ℕ) : ℕ := (2 * Ds + 2) ^ 4 ^ m + (m + 1) * Ds

def kappa3 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def kappa4 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)

def kappa5 (N t : ℕ) : ℕ := kappa4 N t ^ 2

def kappa6 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1

def kappa7 (N q : ℕ) : ℕ := N + (kappa6 N q + 1) * N + kappa6 N q

def kappa8 (N q : ℕ) : ℕ := kappa6 N q + 2 * kappa7 N q + 4

def kappa9 (N q t : ℕ) : ℕ := 16 * N * kappa8 N q * (t + 1)

def kappa10 (N q t : ℕ) : ℕ := 4 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) - 1

def kappa11 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) + 1

def kappa12 (N q d t : ℕ) : ℕ :=
  (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) + 8 * kappa11 N q d t + 5

def kappa13 (N q d t : ℕ) : ℕ :=
  d * ((kappa10 N q t + 1) * N * (kappa9 N q t + kappa8 N q) + 1)

def kappa14 (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * kappa12 N q d t

def kappa15 (N q t : ℕ) : ℕ := kappa9 N q t * N * kappa5 N t

def kappa16 (N q d t : ℕ) : ℕ := kappa2 (kappa10 N q t) (kappa14 N q d t)

def kappa17 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) *
    (2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) +
      kappa12 N q d t + 2 * kappa16 N q d t * N)

def kappa18 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * kappa16 N q d t
  | j + 2 => kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)

def kappa19 (N q d t u j : ℕ) : ℕ :=
  4 * (kappa18 N q d t u (j - 1) + kappa16 N q d t) + 2 + kappa17 N q d t u

def kappa20 (N q t : ℕ) : ℕ := q * (kappa5 N t + 1) ^ N

def kappa21 (N q d t : ℕ) : ℕ :=
  4 * kappa11 N q d t * kappa13 N q d t + 4 * kappa11 N q d t +
    kappa15 N q t * kappa20 N q t * (8 * d * N + 8) + 4 * N + 4

def kappa22 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t +
    kappa13 N q d t + kappa15 N q t + kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u +
    kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) + kappa21 N q d t + kappa20 N q t +
    10) ^ 8

def kappa23 (cI cN cP : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) *
    (cI N q d t u + cN N q d t u + cP N q d t u + 1)

def kappa24 (N d : ℕ) : ℕ :=
  16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def kappa25 (N q d t _ : ℕ) : ℕ :=
  8 * (N + 1) * (kappa13 N q d t + 1) * kappa24 N d

def kappa26 (N q d t _u : ℕ) : ℕ :=
  kappa3 d *
    (2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t +
      kappa15 N q t * kappa20 N q t * d + kappa20 N q t +
      kappa5 N t * kappa20 N q t * d + kappa5 N t * d) +
    N + 1

def kappa27 (N _q d _t u : ℕ) : ℕ :=
  2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

def kappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23 kappa25 kappa26 kappa27

def kappa29 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * kappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

def kappa30 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  heightThreshold N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2

def kappa31 (B blk : ℕ → ℕ) (k : ℕ) : ℕ := (B (blk k) + 1) * (blk k + 1)

def kappa32 (d : ℕ) : ℕ := 2 * d * (d + 1)

def kappa33 (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d

def kappa34 (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))

def kappa35 (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3

def kappa36 (d : ℕ) : ℕ := 2 * d + 2

def kappa37 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ : ℕ → ℕ → ℕ → ℕ)
    (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + Cₑ n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n,
      heightThreshold (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def kappa38 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ)
    (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
    ((C₃ n R d + C₇ n R d + Cₚ d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
    (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def kappa39 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ C₇ : ℕ → ℕ → ℕ → ℕ)
    (Cₚ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => kappa38 (kappa37 heightThreshold C₃ Cₑ) C₃ C₇ (fun _ _ _ => 0) Cₚ n (n + 1) d t

def kappa40 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

def kappa41 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  kappa30 (kappa29 (kappa31 fpConstantZero fpBlockSize) kappa28)

def subspaceConstant : ℕ → ℕ → ℕ → ℕ :=
  kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)

def sumOfTwoBounds (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0

def termsConst : ℕ := sumOfTwoBounds subspaceConstant

def IntegerStatement : Prop :=
  PairingUnique ∧ NotOntoNat ∧ NoIntPairing

def RationalStatement (c : ℕ) : Prop :=
  NoRatPairing ∧ ∀ A : ℕ, A = c → RatInjective (24 + 2 * A)

def RationalCase : Prop := RationalStatement termsConst

def FueterPolyaConjectureStatement : Prop := IntegerStatement ∧ RationalCase

/-- Verbatim `Arithmetic.Deduction.RationalValues.InjectiveFrom` from `FueterPolyaExplicit.lean`. -/
def InjectiveFrom (z : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
    Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

/-- Verbatim `FueterPolyaExplicit.Statement`. -/
def FueterPolyaExplicitStatement : Prop := InjectiveFrom 421

/-! ## Section 2: Height-9 Tower Bound on `termsConst` & `FueterPolyaExplicit → FueterPolyaConjecture` Clause -/

lemma iter_two_pow_mono : ∀ k : ℕ, Monotone ((fun x : ℕ => 2 ^ x)^[k])
  | 0 => monotone_id
  | k + 1 => fun _ _ hab => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by omega) (iter_two_pow_mono k hab)

lemma self_le_iter_two_pow : ∀ k x : ℕ, x ≤ (fun y : ℕ => 2 ^ y)^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (self_le_iter_two_pow k x).trans Nat.lt_two_pow_self.le

lemma iter_two_pow_six_le_fpConstantZero {k : ℕ} (hk : 1 ≤ k) :
    (fun x : ℕ => 2 ^ x)^[6] k ≤ fpConstantZero k := by
  have hk8 : 1 ≤ k ^ 8 := Nat.one_le_pow 8 k hk
  set s := 1000 * k ^ 8
  have hs : k ≤ s := by
    have hk_le8 : k ≤ k ^ 8 := by
      calc
        k = k ^ 1 := (Nat.pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by omega)
    dsimp only [s]
    omega
  have hC : (fun x : ℕ => 2 ^ x)^[3] k ≤ fpConstantSizeC s := by
    unfold fpConstantSizeC
    have h1 : 2 ^ k ≤ 2 ^ (s + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ 2 ^ k ≤ 2 ^ 2 ^ (s + 4) := Nat.pow_le_pow_right (by omega) h1
    exact Nat.pow_le_pow_right (by omega) h2
  set cS := fpConstantSizeC s
  have hcS_ge2 : 2 ≤ cS := by
    dsimp only [cS, fpConstantSizeC]
    have : 2 ^ 1 ≤ 2 ^ 2 ^ 2 ^ (s + 4) :=
      Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow
    simpa using this
  have hcomp : 2 ^ cS ≤ fpComparisonConstantDiagonal (20 * cS ^ 4) := by
    unfold fpComparisonConstantDiagonal fpComparisonConstant
    set m := 20 * cS ^ 4
    have hm_ge : cS ≤ m := by
      have hc1 : cS ≤ cS ^ 4 := by
        calc
          cS = cS ^ 1 := (Nat.pow_one cS).symm
          _ ≤ cS ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [m]
      omega
    have hb_ge : cS ≤ m ^ 2 := by
      have hm2 : m ≤ m ^ 2 := by nlinarith
      omega
    set b := m ^ 2
    have hb2 : 2 ≤ b := by omega
    have hpow_b : 2 ^ cS ≤ (2 * b) ^ b := by
      calc
        2 ^ cS ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb_ge
        _ ≤ (2 * b) ^ b := Nat.pow_le_pow_left (by omega) b
    set E := 100 * (b + 1) * m * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * m + 1)
    have hE_ge : 2 ^ cS ≤ E := by
      have hm_pos : 1 ≤ m := by omega
      have hinner : (2 * b) ^ b ≤ 10 ^ 4 * b ^ 2 * (2 * b) ^ b * m + 1 := by
        have hpos : 1 ≤ 10 ^ 4 * b ^ 2 * m := Nat.succ_le_of_lt (by positivity)
        calc
          (2 * b) ^ b = 1 * (2 * b) ^ b := (one_mul _).symm
          _ ≤ (10 ^ 4 * b ^ 2 * m) * (2 * b) ^ b := Nat.mul_le_mul_right _ hpos
          _ = 10 ^ 4 * b ^ 2 * (2 * b) ^ b * m := by ring
          _ ≤ 10 ^ 4 * b ^ 2 * (2 * b) ^ b * m + 1 := Nat.le_succ _
      have houter : 1 ≤ 100 * (b + 1) * m := Nat.succ_le_of_lt (by positivity)
      calc
        2 ^ cS ≤ 1 * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * m + 1) := by
          rw [one_mul]; exact hpow_b.trans hinner
        _ ≤ (100 * (b + 1) * m) * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * m + 1) :=
          Nat.mul_le_mul_right _ houter
    set Ab := 4 * m * (5 + (b + 2) * E + 2 * b)
    set H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * m ^ 2)
    set Y := 7 * m * H * b * E ^ 3 * Ab ^ 2
    have hm_pos : 1 ≤ m := by omega
    have hE1_pos : 1 ≤ E := Nat.one_le_two_pow.trans hE_ge
    have hAb_pos : 1 ≤ Ab := by dsimp only [Ab]; exact Nat.succ_le_of_lt (by positivity)
    have hH_pos : 1 ≤ H := by
      dsimp only [H]
      exact Nat.one_le_pow _ _ (by positivity)
    have hY_pos : 1 ≤ Y ^ (2 * b) := by
      have hY1 : 0 < Y := by
        dsimp only [Y]
        have hH0 : 0 < H := Nat.lt_of_lt_of_le Nat.zero_lt_one hH_pos
        have hAb0 : 0 < Ab := Nat.lt_of_lt_of_le Nat.zero_lt_one hAb_pos
        positivity
      exact Nat.one_le_pow _ Y hY1
    have hterm : E ≤ 100 * b * m * E ^ 3 * Ab * Y ^ (2 * b) + 100 := by
      have hE3 : E ≤ E ^ 3 := by
        calc
          E = E ^ 1 := (Nat.pow_one E).symm
          _ ≤ E ^ 3 := Nat.pow_le_pow_right hE1_pos (by omega)
      have hbm : 1 ≤ 100 * b * m := Nat.succ_le_of_lt (by positivity)
      calc
        E ≤ E ^ 3 := hE3
        _ = 1 * E ^ 3 * 1 * 1 := by ring
        _ ≤ (100 * b * m) * E ^ 3 * Ab * Y ^ (2 * b) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbm le_rfl) hAb_pos) hY_pos
        _ ≤ 100 * b * m * E ^ 3 * Ab * Y ^ (2 * b) + 100 := Nat.le_add_right _ 100
    exact hE_ge.trans hterm
  have hM : (fun x : ℕ => 2 ^ x)^[6] k ≤
      fpConstantM fpComparisonConstantDiagonal fpAuxiliaryConstant cS := by
    unfold fpConstantM fpAuxiliaryConstant
    have harg : 2 ^ cS ≤ 100000 * (2 * cS * fpComparisonConstantDiagonal (20 * cS ^ 4)) + 100000 := by
      have h1 : 2 ^ cS ≤ 2 * cS * fpComparisonConstantDiagonal (20 * cS ^ 4) := by
        have : 1 ≤ 2 * cS := by omega
        calc
          2 ^ cS = 1 * 2 ^ cS := (one_mul _).symm
          _ ≤ (2 * cS) * fpComparisonConstantDiagonal (20 * cS ^ 4) :=
            Nat.mul_le_mul this hcomp
      omega
    have h6 : (fun x : ℕ => 2 ^ x)^[6] k ≤ 2 ^ 2 ^ 2 ^ cS := by
      change 2 ^ 2 ^ 2 ^ ((fun x : ℕ => 2 ^ x)^[3] k) ≤ 2 ^ 2 ^ 2 ^ cS
      exact Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hC))
    exact h6.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) harg))
  unfold fpConstantZero fpDerivativeConstant fpConstantH fpConstantC
  set Mval := fpConstantM fpComparisonConstantDiagonal fpAuxiliaryConstant cS
  have hCval : Mval ≤ (Mval + 1) * cS := by
    calc
      Mval ≤ Mval + 1 := Nat.le_succ Mval
      _ = (Mval + 1) * 1 := (mul_one _).symm
      _ ≤ (Mval + 1) * cS := Nat.mul_le_mul_left _ (by omega)
  set Cval := (Mval + 1) * cS
  have hH1 : Cval ≤ 10 ^ 4 * k ^ 8 * (Cval + 1) := by
    have hkpos : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.succ_le_of_lt (by positivity)
    calc
      Cval ≤ Cval + 1 := Nat.le_succ Cval
      _ = 1 * (Cval + 1) := (one_mul _).symm
      _ ≤ (10 ^ 4 * k ^ 8) * (Cval + 1) := Nat.mul_le_mul_right _ hkpos
  have hsq : ∀ z : ℕ, z ≤ z ^ 2 := fun z => by nlinarith
  exact hM.trans (hCval.trans (hH1.trans (hsq _)))

private lemma pow_le_pow_self_of_pos {x e : ℕ} (hx : 1 ≤ x) (he : 1 ≤ e) : x ≤ x ^ e := by
  calc
    x = x ^ 1 := (Nat.pow_one x).symm
    _ ≤ x ^ e := Nat.pow_le_pow_right hx he

private lemma le_mul_of_le_of_one_le_left {a b c : ℕ} (hab : a ≤ b) (hc : 1 ≤ c) :
    a ≤ c * b := by
  calc
    a = 1 * a := (one_mul a).symm
    _ ≤ c * b := Nat.mul_le_mul hc hab

private lemma le_mul_of_le_of_one_le_right {a b c : ℕ} (hab : a ≤ b) (hc : 1 ≤ c) :
    a ≤ b * c := by
  calc
    a = a * 1 := (mul_one a).symm
    _ ≤ b * c := Nat.mul_le_mul hab hc

lemma iter_two_pow_three_le_kappa16_of_le {z t : ℕ}
    (hz : z + 1 ≤ (kappa9 2 9 t + 3 + kappa6 2 9 + 1) / 2) :
    (fun x : ℕ => 2 ^ x)^[3] z ≤ kappa16 2 9 1 t := by
  have hk10 : 2 ^ z ≤ kappa10 2 9 t := by
    rw [kappa10]
    have h4 : 2 ^ (z + 1) ≤ 4 ^ ((kappa9 2 9 t + 3 + kappa6 2 9 + 1) / 2) :=
      (Nat.pow_le_pow_right (by decide) hz).trans
        (Nat.pow_le_pow_left (by decide) _)
    have h2 : 2 ^ z + 1 ≤ 2 ^ (z + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add_left Nat.one_le_two_pow _
    exact Nat.le_sub_of_add_le (h2.trans h4)
  have hk14 : 1 ≤ kappa14 2 9 1 t := by
    rw [kappa14, kappa12]
    have h8 : 1 ≤ kappa8 2 9 := by decide
    have h1 : 1 ≤ 2 * (kappa9 2 9 t + kappa8 2 9) :=
      le_mul_of_le_of_one_le_left (h8.trans (Nat.le_add_left _ _)) (by decide)
    have h2 : 1 ≤
        (4 * kappa10 2 9 t + 1) * (kappa10 2 9 t + 1) * (kappa5 2 t + 1) +
          8 * kappa11 2 9 1 t + 5 :=
      (by decide : 1 ≤ 5).trans (Nat.le_add_left 5 _)
    exact le_mul_of_le_of_one_le_left h2 h1
  rw [kappa16, kappa2]
  have h4pow : 2 ^ (2 ^ z) ≤ 4 ^ kappa10 2 9 t :=
    (Nat.pow_le_pow_right (by decide) hk10).trans
      (Nat.pow_le_pow_left (by decide) _)
  have hiter3 : (fun x : ℕ => 2 ^ x)^[3] z = 2 ^ (2 ^ (2 ^ z)) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hbase : 2 ≤ 2 * kappa14 2 9 1 t + 2 := Nat.le_add_left 2 _
  calc
    (fun x : ℕ => 2 ^ x)^[3] z = 2 ^ (2 ^ (2 ^ z)) := hiter3
    _ ≤ 2 ^ (4 ^ kappa10 2 9 t) := Nat.pow_le_pow_right (by decide) h4pow
    _ ≤ (2 * kappa14 2 9 1 t + 2) ^ (4 ^ kappa10 2 9 t) :=
      Nat.pow_le_pow_left hbase _
    _ ≤ (2 * kappa14 2 9 1 t + 2) ^ (4 ^ kappa10 2 9 t) +
        (kappa10 2 9 t + 1) * kappa14 2 9 1 t := Nat.le_add_right _ _

lemma iter_two_pow_nine_le_kappa41_of_le {z t u : ℕ}
    (hz1 : 1 ≤ z)
    (hz : z + 1 ≤ (kappa9 2 9 t + 3 + kappa6 2 9 + 1) / 2) :
    (fun x : ℕ => 2 ^ x)^[9] z ≤ kappa41 2 9 1 t u := by
  have hk16 : (fun x : ℕ => 2 ^ x)^[3] z ≤ kappa16 2 9 1 t :=
    iter_two_pow_three_le_kappa16_of_le hz
  have hk16_pos : 1 ≤ kappa16 2 9 1 t :=
    hz1.trans ((self_le_iter_two_pow 3 z).trans hk16)
  have hk22 : kappa16 2 9 1 t ≤ kappa22 2 9 1 t u := by
    rw [kappa22]
    have h0 :
        kappa16 2 9 1 t ≤
          2 + 9 + 1 + t + u + kappa10 2 9 t + kappa5 2 t + kappa11 2 9 1 t +
            kappa12 2 9 1 t + kappa13 2 9 1 t + kappa15 2 9 t + kappa14 2 9 1 t +
            kappa16 2 9 1 t := Nat.le_add_left _ _
    have hle_base :
        kappa16 2 9 1 t ≤
          2 + 9 + 1 + t + u + kappa10 2 9 t + kappa5 2 t + kappa11 2 9 1 t +
            kappa12 2 9 1 t + kappa13 2 9 1 t + kappa15 2 9 t + kappa14 2 9 1 t +
            kappa16 2 9 1 t + kappa17 2 9 1 t u + kappa18 2 9 1 t u (1 + 1) +
            kappa19 2 9 1 t u (1 + 1) + kappa21 2 9 1 t + kappa20 2 9 t + 10 :=
      (((((h0.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _)
    exact hle_base.trans (pow_le_pow_self_of_pos (hk16_pos.trans hle_base) (by decide))
  have hk22_pos : 1 ≤ kappa22 2 9 1 t u := hk16_pos.trans hk22
  have harg : kappa16 2 9 1 t ≤ 5 * kappa22 2 9 1 t u ^ 2 :=
    le_mul_of_le_of_one_le_left
      (hk22.trans (pow_le_pow_self_of_pos hk22_pos (by decide))) (by decide)
  have hblk_gen : ∀ m : ℕ, m ≤ fpBlockSize m := fun m => by
    rw [fpBlockSize, fpPrimitiveElementConstant]
    have hm1 : m ≤ 16 * (m + 1) ^ 3 :=
      le_mul_of_le_of_one_le_left
        ((Nat.le_succ m).trans (pow_le_pow_self_of_pos (Nat.succ_pos m) (by decide)))
        (by decide)
    have hm2 : 1 ≤ 32 * (m + 1) ^ 2 :=
      le_mul_of_le_of_one_le_left (Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)) (by decide)
    exact le_mul_of_le_of_one_le_left (hm1.trans (Nat.le_add_left _ _)) hm2
  have hblk : 5 * kappa22 2 9 1 t u ^ 2 ≤ fpBlockSize (5 * kappa22 2 9 1 t u ^ 2) :=
    hblk_gen _
  have hblk_pos : 1 ≤ fpBlockSize (5 * kappa22 2 9 1 t u ^ 2) :=
    hk16_pos.trans (harg.trans hblk)
  have h9 :
      (fun x : ℕ => 2 ^ x)^[9] z ≤ fpConstantZero (fpBlockSize (5 * kappa22 2 9 1 t u ^ 2)) := by
    have hsplit : (fun x : ℕ => 2 ^ x)^[9] z =
        (fun x : ℕ => 2 ^ x)^[6] ((fun x : ℕ => 2 ^ x)^[3] z) := by
      rw [← Function.iterate_add_apply]
    rw [hsplit]
    exact (iter_two_pow_mono 6 (hk16.trans (harg.trans hblk))).trans
      (iter_two_pow_six_le_fpConstantZero hblk_pos)
  have hk31 :
      fpConstantZero (fpBlockSize (5 * kappa22 2 9 1 t u ^ 2)) ≤
        kappa31 fpConstantZero fpBlockSize (5 * kappa22 2 9 1 t u ^ 2) := by
    rw [kappa31]
    exact le_mul_of_le_of_one_le_right (Nat.le_succ _) (Nat.succ_pos _)
  have hk41 :
      kappa31 fpConstantZero fpBlockSize (5 * kappa22 2 9 1 t u ^ 2) ≤
        kappa41 2 9 1 t u := by
    rw [kappa41, kappa30, kappa29]
    exact (le_mul_of_le_of_one_le_right (Nat.le_succ _) (Nat.succ_pos _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact h9.trans (hk31.trans hk41)

private lemma apply_le_kappa40_kappa39 (H : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    H 2 9 1 143 1295 ≤
      kappa40 (kappa39 H kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36) 2 1 0 := by
  have hk37 : H 2 9 1 143 1295 ≤ kappa37 H kappa34 (kappa33 kappa32) 2 3 1 11 1295 := by
    rw [kappa37]
    have hmem : (1 : ℕ) ∈ Finset.range 2 := by decide
    have hsum_ge :
        H (Nat.choose 2 1) (3 ^ 2) 1 (2 * (2 + 3 + 1) * (11 + 1) - 1) 1295 ≤
          ∑ k ∈ Finset.range 2,
            H (Nat.choose 2 k) (3 ^ 2) 1 (2 * (2 + 3 + 1) * (11 + 1) - 1) 1295 :=
      Finset.single_le_sum (f := fun k =>
        H (Nat.choose 2 k) (3 ^ 2) 1 (2 * (2 + 3 + 1) * (11 + 1) - 1) 1295)
        (fun _ _ => Nat.zero_le _) hmem
    have hc : Nat.choose 2 1 = 2 := by decide
    have ha : 3 ^ 2 = 9 := by decide
    have hb : 2 * (2 + 3 + 1) * (11 + 1) - 1 = 143 := by decide
    rw [hc, ha, hb] at hsum_ge
    have hmult_pos :
        1 ≤ (kappa34 2 3 1 + kappa33 kappa32 2 3 1 + 1) * (2 + 3 + 2) ^ 2 * (1 + 1) *
          (Nat.factorial 2 + 1) * (11 + 1) := by decide
    exact le_mul_of_le_of_one_le_left (hsum_ge.trans (Nat.le_add_left _ 1)) hmult_pos
  have hk39 :
      kappa37 H kappa34 (kappa33 kappa32) 2 3 1 11 1295 ≤
        kappa39 H kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 2 1 2 := by
    rw [kappa39, kappa38]
    have h1 : 2 + 1 = 3 := by decide
    have h2 : 2 ^ 2 * (2 + 1) - 1 = 11 := by decide
    have h3 : 2 * (2 + 1) ^ 2 * 2 ^ 2 * (2 + (2 + 1) + 1) * (2 + 1) - 1 = 1295 := by decide
    have hG :
        kappa37 H kappa34 (kappa33 kappa32) 2 3 1 11 1295 ≤
          kappa37 H kappa34 (kappa33 kappa32) 2 (2 + 1) 1
            (2 ^ 2 * (2 + 1) - 1)
            (2 * (2 + 1) ^ 2 * 2 ^ 2 * (2 + (2 + 1) + 1) * (2 + 1) - 1) + 1 := by
      rw [h3, h2, h1]
      exact Nat.le_succ _
    have hpref_pos :
        1 ≤ 8 * 2 ^ 2 * (2 + 1) *
          ((kappa34 2 (2 + 1) 1 + kappa35 kappa34 2 (2 + 1) 1 + kappa36 1 + 1) * (0 + 1) *
            (2 + (2 + 1) + 1) * (1 + 1) * ((2 + 1) ^ 2 + 1)) := by decide
    exact (le_mul_of_le_of_one_le_left hG hpref_pos).trans (Nat.le_add_right _ _)
  have hk40 :
      kappa39 H kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 2 1 2 ≤
        kappa40 (kappa39 H kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36) 2 1 0 := by
    rw [kappa40]
    have ht : (0 + 1) * (Nat.choose 2 2 + 1) = 2 := by decide
    rw [ht]
    exact Nat.le_add_right _ _
  exact hk37.trans (hk39.trans hk40)

/-- **Height-9 Tower Lower Bound on `subspaceConstant 2 1 0` and `termsConst`**:
Tracing the full `kappa1..kappa41` spine proves `(fun x => 2 ^ x)^[9] 421 ≤ subspaceConstant 2 1 0`
and `(fun x => 2 ^ x)^[9] 421 ≤ termsConst`. -/
theorem iter_two_pow_nine_le_subspaceConstant :
    (fun x : ℕ => 2 ^ x)^[9] 421 ≤ subspaceConstant 2 1 0 ∧
      (fun x : ℕ => 2 ^ x)^[9] 421 ≤ termsConst := by
  have h1 : (fun x : ℕ => 2 ^ x)^[9] 421 ≤ subspaceConstant 2 1 0 := by
    rw [subspaceConstant]
    exact (iter_two_pow_nine_le_kappa41_of_le (u := 1295) (by decide) (by decide)).trans
      (apply_le_kappa40_kappa39 kappa41)
  have hsum : ∀ A : ℕ → ℕ → ℕ → ℕ, A 2 1 0 ≤ sumOfTwoBounds A :=
    fun A => Nat.le_add_right (A 2 1 0) (A 3 1 0)
  exact ⟨h1, h1.trans (hsum subspaceConstant)⟩

theorem iter_two_pow_six_421_le_termsConst_threshold :
    (fun x : ℕ => 2 ^ x)^[6] 421 ≤ 24 + 2 * termsConst := by
  have h69 : ∀ z : ℕ, (fun x : ℕ => 2 ^ x)^[6] z ≤ (fun x : ℕ => 2 ^ x)^[9] z := fun z => by
    have hsplit : (fun x : ℕ => 2 ^ x)^[9] z =
        (fun x : ℕ => 2 ^ x)^[3] ((fun x : ℕ => 2 ^ x)^[6] z) := by
      rw [← Function.iterate_add_apply]
    rw [hsplit]
    exact self_le_iter_two_pow 3 _
  have h2t : ∀ m : ℕ, m ≤ 24 + 2 * m := fun m =>
    (le_mul_of_le_of_one_le_left le_rfl (by decide : 1 ≤ 2)).trans (Nat.le_add_left _ 24)
  exact (h69 421).trans (iter_two_pow_nine_le_subspaceConstant.2.trans (h2t termsConst))

/-- **Unconditional Bridge From `FueterPolyaExplicit.Statement` to `FueterPolyaConjecture`**:
Because `(fun x => 2 ^ x)^[6] 421 ≤ 24 + 2 * termsConst`, `FueterPolyaExplicitStatement`
(`InjectiveFrom 421`) unconditionally implies the `RatInjective (24 + 2 * A)` clause of
`FueterPolyaConjecture.RationalCase`. -/
theorem fueterPolyaExplicit_implies_fueterPolya_ratInjective_clause
    (hexp : FueterPolyaExplicitStatement) :
    ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A) := by
  intro A hA
  have hleA : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ 24 + 2 * A := by
    rw [hA]
    exact iter_two_pow_six_421_le_termsConst_threshold
  intro n hodd hn
  exact hexp n hodd (hleA.trans hn.le)

/-! ## Section 3: Constructive Cantor Pairing Equivalences & Failure on `ℤ × ℤ` -/

/-- Triangular numbers `tri s = 0 + 1 + ... + s`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | s + 1 => tri s + (s + 1)

lemma two_mul_tri (s : ℕ) : 2 * tri s = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold tri
    nlinarith

/-- First Cantor triangular pairing `ℕ × ℕ → ℕ`: `tri (x + y) + x`. -/
def cantorPair₁ (p : ℕ × ℕ) : ℕ := tri (p.1 + p.2) + p.1

/-- Structural inverse `ℕ → ℕ × ℕ` of `cantorPair₁`. -/
def cantorUnpair₁ : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    match cantorUnpair₁ n with
    | (x, 0) => (0, x + 1)
    | (x, y + 1) => (x + 1, y)

lemma cantorPair₁_cantorUnpair₁ : ∀ n : ℕ, cantorPair₁ (cantorUnpair₁ n) = n
  | 0 => rfl
  | n + 1 => by
    have ih := cantorPair₁_cantorUnpair₁ n
    unfold cantorUnpair₁
    rcases h : cantorUnpair₁ n with ⟨x, _ | y⟩
    · rw [h] at ih
      unfold cantorPair₁ at ih ⊢
      dsimp only at ih ⊢
      rw [Nat.add_zero] at ih
      rw [Nat.zero_add, Nat.add_zero, tri]
      omega
    · rw [h] at ih
      unfold cantorPair₁ at ih ⊢
      dsimp only at ih ⊢
      rw [show (x + 1) + y = x + (y + 1) by omega]
      omega

private lemma cantorUnpair₁_add_step :
    ∀ {m s k : ℕ}, cantorUnpair₁ m = (0, s) → k ≤ s →
      cantorUnpair₁ (m + k) = (k, s - k)
  | m, s, 0, hm, _ => by simpa using hm
  | m, s, k + 1, hm, hks => by
    have ih := cantorUnpair₁_add_step hm (by omega : k ≤ s)
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    unfold cantorUnpair₁
    obtain ⟨r, hr⟩ : ∃ r, s - k = r + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [ih, hr]
    ext
    · rfl
    · dsimp only
      omega

private lemma cantorUnpair₁_tri : ∀ s : ℕ, cantorUnpair₁ (tri s) = (0, s)
  | 0 => rfl
  | s + 1 => by
    have ih := cantorUnpair₁_tri s
    have hend := cantorUnpair₁_add_step ih (le_refl s)
    rw [Nat.sub_self] at hend
    have hstep : tri (s + 1) = (tri s + s) + 1 := by
      rw [tri]
      omega
    rw [hstep]
    unfold cantorUnpair₁
    rw [hend]

lemma cantorUnpair₁_cantorPair₁ (p : ℕ × ℕ) : cantorUnpair₁ (cantorPair₁ p) = p := by
  rcases p with ⟨x, y⟩
  unfold cantorPair₁
  have h := cantorUnpair₁_add_step (cantorUnpair₁_tri (x + y)) (by omega : x ≤ x + y)
  dsimp only at h ⊢
  rw [h]
  ext
  · rfl
  · dsimp only
    omega

/-- Constructive Cantor triangular equivalence `ℕ × ℕ ≃ ℕ` (first orientation). -/
def cantorEquiv₁ : ℕ × ℕ ≃ ℕ where
  toFun := cantorPair₁
  invFun := cantorUnpair₁
  left_inv := cantorUnpair₁_cantorPair₁
  right_inv := cantorPair₁_cantorUnpair₁

/-- Constructive Cantor triangular equivalence `ℕ × ℕ ≃ ℕ` (swapped orientation). -/
def cantorEquiv₂ : ℕ × ℕ ≃ ℕ :=
  (Equiv.prodComm ℕ ℕ).trans cantorEquiv₁

/-- First Fueter–Pólya quadratic polynomial over `ℝ`: `½ ((X₀ + X₁)² + 3 X₀ + X₁)`. -/
noncomputable def cantorPolyReal₁ : MvPolynomial (Fin 2) ℝ :=
  C (1 / 2 : ℝ) * ((X 0 + X 1) ^ 2 + 3 * X 0 + X 1)

/-- Second Fueter–Pólya quadratic polynomial over `ℝ`: `½ ((X₀ + X₁)² + X₀ + 3 X₁)`. -/
noncomputable def cantorPolyReal₂ : MvPolynomial (Fin 2) ℝ :=
  C (1 / 2 : ℝ) * ((X 0 + X 1) ^ 2 + X 0 + 3 * X 1)

theorem cantorPairing_first_satisfies_pairingUnique :
    (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] cantorPolyReal₁ = (cantorEquiv₁ (x, y) : ℝ)) ∧
      2 * cantorPolyReal₁ = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 := by
  refine ⟨fun x y => ?_, ?_⟩
  · change eval ![(x : ℝ), (y : ℝ)] cantorPolyReal₁ = ((tri (x + y) + x : ℕ) : ℝ)
    unfold cantorPolyReal₁
    simp only [map_mul, map_add, map_pow, map_ofNat, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have htri : 2 * (tri (x + y) : ℝ) = ((x : ℝ) + (y : ℝ)) * ((x : ℝ) + (y : ℝ) + 1) := by
      have hnat := two_mul_tri (x + y)
      exact_mod_cast hnat
    push_cast
    linarith
  · unfold cantorPolyReal₁
    have h2 : (2 : MvPolynomial (Fin 2) ℝ) = C (2 : ℝ) := map_ofNat C 2
    rw [h2, ← mul_assoc, ← C_mul]
    norm_num

theorem cantorPairing_second_satisfies_pairingUnique :
    (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] cantorPolyReal₂ = (cantorEquiv₂ (x, y) : ℝ)) ∧
      2 * cantorPolyReal₂ = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1 := by
  refine ⟨fun x y => ?_, ?_⟩
  · change eval ![(x : ℝ), (y : ℝ)] cantorPolyReal₂ = ((tri (y + x) + y : ℕ) : ℝ)
    unfold cantorPolyReal₂
    simp only [map_mul, map_add, map_pow, map_ofNat, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have htri : 2 * (tri (y + x) : ℝ) = ((y : ℝ) + (x : ℝ)) * ((y : ℝ) + (x : ℝ) + 1) := by
      have hnat := two_mul_tri (y + x)
      exact_mod_cast hnat
    push_cast
    linarith
  · unfold cantorPolyReal₂
    have h2 : (2 : MvPolynomial (Fin 2) ℝ) = C (2 : ℝ) := map_ofNat C 2
    rw [h2, ← mul_assoc, ← C_mul]
    norm_num

/-- Both Cantor quadratic polynomials over `ℚ` take `-1 ∉ range Nat.cast` and fail injectivity on
`ℤ × ℤ`, confirming `NotOntoNat` and `NoIntPairing` on the two `ℕ × ℕ` pairing polynomials. -/
noncomputable def cantorPolyRat₁ : BinaryPolynomial :=
  C (1 / 2 : ℚ) * ((X 0 + X 1) ^ 2 + 3 * X 0 + X 1)

noncomputable def cantorPolyRat₂ : BinaryPolynomial :=
  C (1 / 2 : ℚ) * ((X 0 + X 1) ^ 2 + X 0 + 3 * X 1)

theorem cantorPolynomials_not_onto_nat_and_not_injective_on_int :
    Set.range (integerEvaluation cantorPolyRat₁) ≠ Set.range (Nat.cast : ℕ → ℚ) ∧
    Set.range (integerEvaluation cantorPolyRat₂) ≠ Set.range (Nat.cast : ℕ → ℚ) ∧
    ¬ Function.Injective (integerEvaluation cantorPolyRat₁) ∧
    ¬ Function.Injective (integerEvaluation cantorPolyRat₂) := by
  have hnot_mem : (-1 : ℚ) ∉ Set.range (Nat.cast : ℕ → ℚ) := by
    rintro ⟨n, hn⟩
    have hnn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hmem : integerEvaluation cantorPolyRat₁ (-1, 1) ∈ Set.range (Nat.cast : ℕ → ℚ) := by
      rw [← heq]
      exact ⟨(-1, 1), rfl⟩
    have hval : integerEvaluation cantorPolyRat₁ (-1, 1) = -1 := by
      unfold integerEvaluation evaluation cantorPolyRat₁
      simp
      norm_num
    rw [hval] at hmem
    exact hnot_mem hmem
  · intro heq
    have hmem : integerEvaluation cantorPolyRat₂ (1, -1) ∈ Set.range (Nat.cast : ℕ → ℚ) := by
      rw [← heq]
      exact ⟨(1, -1), rfl⟩
    have hval : integerEvaluation cantorPolyRat₂ (1, -1) = -1 := by
      unfold integerEvaluation evaluation cantorPolyRat₂
      simp
      norm_num
    rw [hval] at hmem
    exact hnot_mem hmem
  · intro hinj
    have hcoll : integerEvaluation cantorPolyRat₁ (0, 0) =
        integerEvaluation cantorPolyRat₁ (-1, 2) := by
      unfold integerEvaluation evaluation cantorPolyRat₁
      simp
      norm_num
    have hne : ((0 : ℤ), (0 : ℤ)) ≠ (-1, 2) := by decide
    exact hne (hinj hcoll)
  · intro hinj
    have hcoll : integerEvaluation cantorPolyRat₂ (0, 0) =
        integerEvaluation cantorPolyRat₂ (2, -1) := by
      unfold integerEvaluation evaluation cantorPolyRat₂
      simp
      norm_num
    have hne : ((0 : ℤ), (0 : ℤ)) ≠ (2, -1) := by decide
    exact hne (hinj hcoll)

/-! ## Section 4: Unconditional Settlement of `NotOntoNat`, `NoIntPairing`, & `NoRatPairing` for `totalDegree ≤ 1` -/

private lemma exists_affine_coeffs_of_totalDegree_le_one {f : BinaryPolynomial}
    (hf : f.totalDegree ≤ 1) :
    ∃ c₀ c₁ c₂ : ℚ, ∀ x y : ℚ, eval ![x, y] f = c₀ + c₁ * x + c₂ * y := by
  let e0 : Fin 2 →₀ ℕ := 0
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e2 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have he01 : e0 ≠ e1 := by
    intro h
    have := Finsupp.ext_iff.mp h 0
    simp [e0, e1] at this
  have he02 : e0 ≠ e2 := by
    intro h
    have := Finsupp.ext_iff.mp h 1
    simp [e0, e2] at this
  have he12 : e1 ≠ e2 := by
    intro h
    have := Finsupp.ext_iff.mp h 0
    simp [e1, e2] at this
  have hsub : f.support ⊆ ({e0, e1, e2} : Finset (Fin 2 →₀ ℕ)) := by
    intro d hd
    have hdeg : (d.sum fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree hd).trans hf
    have hsum : d.sum (fun _ k => k) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [hsum] at hdeg
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
    · rcases Nat.eq_zero_or_pos (d 1) with h1 | h1
      · left
        ext i
        fin_cases i <;> simp [e0, h0, h1]
      · right; right
        have hd1 : d 1 = 1 := by omega
        ext i
        fin_cases i <;> simp [e2, h0, hd1]
    · right; left
      have hd0 : d 0 = 1 := by omega
      have hd1 : d 1 = 0 := by omega
      ext i
      fin_cases i <;> simp [e1, hd0, hd1]
  refine ⟨f.coeff e0, f.coeff e1, f.coeff e2, fun x y => ?_⟩
  rw [MvPolynomial.eval_eq']
  rw [Finset.sum_subset hsub (fun d _ hdnot => by
    rw [MvPolynomial.notMem_support_iff.mp hdnot, zero_mul])]
  rw [Finset.sum_insert (by simp [he01, he02]), Finset.sum_pair he12]
  simp [Fin.prod_univ_two, e0, e1, e2]
  ring

/-- **Unconditional Proof of `NotOntoNat` for All Affine-Linear Polynomials**:
No polynomial `f ∈ ℚ[X₀, X₁]` of total degree `≤ 1` satisfies
`Set.range (integerEvaluation f) = Set.range (Nat.cast : ℕ → ℚ)`. -/
theorem notOntoNat_of_totalDegree_le_one {f : BinaryPolynomial} (hf : f.totalDegree ≤ 1) :
    Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ) := by
  obtain ⟨c₀, c₁, c₂, heval⟩ := exists_affine_coeffs_of_totalDegree_le_one hf
  intro hrange
  by_cases hc1 : c₁ = 0
  · by_cases hc2 : c₂ = 0
    · -- Constant polynomial cannot hit both 0 and 1
      have h0 : (0 : ℚ) ∈ Set.range (integerEvaluation f) := by
        rw [hrange]; exact ⟨0, Nat.cast_zero⟩
      have h1 : (1 : ℚ) ∈ Set.range (integerEvaluation f) := by
        rw [hrange]; exact ⟨1, Nat.cast_one⟩
      rcases h0 with ⟨z0, hz0⟩
      rcases h1 with ⟨z1, hz1⟩
      unfold integerEvaluation evaluation at hz0 hz1
      rw [heval, hc1, hc2, zero_mul, zero_mul, add_zero, add_zero] at hz0 hz1
      linarith
    · -- c₁ = 0, c₂ ≠ 0: pick y : ℤ making c₀ + c₂ * y < 0
      obtain ⟨m, hm⟩ := exists_nat_gt ((|c₀| + 1) / |c₂|)
      have hc2_abs : 0 < |c₂| := abs_pos.mpr hc2
      have hm_mul : |c₀| + 1 < (m : ℚ) * |c₂| := (div_lt_iff₀ hc2_abs).mp hm
      let y : ℤ := if 0 < c₂ then -(m : ℤ) else (m : ℤ)
      have hneg : integerEvaluation f (0, y) < 0 := by
        unfold integerEvaluation evaluation
        rw [heval, hc1, zero_mul, add_zero]
        dsimp only [y]
        split_ifs with hpos
        · rw [abs_of_pos hpos] at hm_mul
          have hle : c₀ ≤ |c₀| := le_abs_self c₀
          push_cast
          linarith
        · have hlt : c₂ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc2
          rw [abs_of_neg hlt] at hm_mul
          have hle : c₀ ≤ |c₀| := le_abs_self c₀
          push_cast
          linarith
      have hmem : integerEvaluation f (0, y) ∈ Set.range (Nat.cast : ℕ → ℚ) := by
        rw [← hrange]; exact ⟨(0, y), rfl⟩
      rcases hmem with ⟨n, hn⟩
      have hnn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      linarith
  · -- c₁ ≠ 0: pick x : ℤ making c₀ + c₁ * x < 0
    obtain ⟨m, hm⟩ := exists_nat_gt ((|c₀| + 1) / |c₁|)
    have hc1_abs : 0 < |c₁| := abs_pos.mpr hc1
    have hm_mul : |c₀| + 1 < (m : ℚ) * |c₁| := (div_lt_iff₀ hc1_abs).mp hm
    let x : ℤ := if 0 < c₁ then -(m : ℤ) else (m : ℤ)
    have hneg : integerEvaluation f (x, 0) < 0 := by
      unfold integerEvaluation evaluation
      rw [heval, Int.cast_zero, mul_zero, add_zero]
      dsimp only [x]
      split_ifs with hpos
      · rw [abs_of_pos hpos] at hm_mul
        have hle : c₀ ≤ |c₀| := le_abs_self c₀
        push_cast
        linarith
      · have hlt : c₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc1
        rw [abs_of_neg hlt] at hm_mul
        have hle : c₀ ≤ |c₀| := le_abs_self c₀
        push_cast
        linarith
    have hmem : integerEvaluation f (x, 0) ∈ Set.range (Nat.cast : ℕ → ℚ) := by
      rw [← hrange]; exact ⟨(x, 0), rfl⟩
    rcases hmem with ⟨n, hn⟩
    have hnn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    linarith

/-- **Unconditional Proof of `NoIntPairing` for All Affine-Linear Polynomials**:
No polynomial `f ∈ ℚ[X₀, X₁]` of total degree `≤ 1` is even injective on `ℤ × ℤ`, hence cannot
satisfy `Set.BijOn (integerEvaluation f) Set.univ (Set.range Int.cast)`. -/
theorem noIntPairing_of_totalDegree_le_one {f : BinaryPolynomial} (hf : f.totalDegree ≤ 1) :
    ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ)) := by
  obtain ⟨c₀, c₁, c₂, heval⟩ := exists_affine_coeffs_of_totalDegree_le_one hf
  intro hbij
  have hinj : Function.Injective (integerEvaluation f) :=
    fun p q hpq => hbij.injOn trivial trivial hpq
  by_cases hc1 : c₁ = 0
  · have hcoll : integerEvaluation f (0, 0) = integerEvaluation f (1, 0) := by
      unfold integerEvaluation evaluation
      simp [heval, hc1]
    have hne : ((0 : ℤ), (0 : ℤ)) ≠ (1, 0) := by decide
    exact hne (hinj hcoll)
  · by_cases hc2 : c₂ = 0
    · have hcoll : integerEvaluation f (0, 0) = integerEvaluation f (0, 1) := by
        unfold integerEvaluation evaluation
        simp [heval, hc2]
      have hne : ((0 : ℤ), (0 : ℤ)) ≠ (0, 1) := by decide
      exact hne (hinj hcoll)
    · let x : ℤ := c₂.num * (c₁.den : ℤ)
      let y : ℤ := -(c₁.num * (c₂.den : ℤ))
      have hx_ne : x ≠ 0 := by
        dsimp only [x]
        exact mul_ne_zero (Rat.num_ne_zero.mpr hc2) (Int.natCast_ne_zero.mpr c₁.den_nz)
      have hcoll : integerEvaluation f (0, 0) = integerEvaluation f (x, y) := by
        unfold integerEvaluation evaluation
        rw [heval, heval]
        have hc1_mul : c₁ * (c₁.den : ℚ) = (c₁.num : ℚ) := Rat.mul_den_eq_num c₁
        have hc2_mul : c₂ * (c₂.den : ℚ) = (c₂.num : ℚ) := Rat.mul_den_eq_num c₂
        have hker : c₁ * (x : ℚ) + c₂ * (y : ℚ) = 0 := by
          dsimp only [x, y]
          push_cast
          calc
            c₁ * ((c₂.num : ℚ) * (c₁.den : ℚ)) + c₂ * -((c₁.num : ℚ) * (c₂.den : ℚ))
              = (c₁ * (c₁.den : ℚ)) * (c₂.num : ℚ) - (c₂ * (c₂.den : ℚ)) * (c₁.num : ℚ) := by
                ring
            _ = (c₁.num : ℚ) * (c₂.num : ℚ) - (c₂.num : ℚ) * (c₁.num : ℚ) := by
                rw [hc1_mul, hc2_mul]
            _ = 0 := by ring
        simp only [Int.cast_zero, mul_zero, add_zero]
        linarith [hker]
      have hne : ((0 : ℤ), (0 : ℤ)) ≠ (x, y) := fun h => hx_ne (Prod.mk.inj h).1.symm
      exact hne (hinj hcoll)

/-- **Unconditional Proof of `NoRatPairing` for All Affine-Linear Polynomials**:
No polynomial `f ∈ ℚ[X₀, X₁]` of total degree `≤ 1` induces a bijection `ℚ × ℚ → ℚ`. -/
theorem noRatPairing_of_totalDegree_le_one {f : BinaryPolynomial} (hf : f.totalDegree ≤ 1) :
    ¬ Function.Bijective (fun z : ℚ × ℚ => eval ![z.1, z.2] f) := by
  obtain ⟨c₀, c₁, c₂, heval⟩ := exists_affine_coeffs_of_totalDegree_le_one hf
  intro hbij
  have hinj := hbij.1
  by_cases hc1 : c₁ = 0
  · have hcoll : eval ![(0 : ℚ), 0] f = eval ![(1 : ℚ), 0] f := by
      simp [heval, hc1]
    have hne : ((0 : ℚ), (0 : ℚ)) ≠ (1, 0) := by decide
    exact hne (hinj hcoll)
  · have hcoll : eval ![(0 : ℚ), 0] f = eval ![-c₂ / c₁, 1] f := by
      rw [heval, heval]
      field_simp [hc1]
      ring
    have hne : ((0 : ℚ), (0 : ℚ)) ≠ (-c₂ / c₁, 1) := by
      intro h
      have : (0 : ℚ) = 1 := (Prod.mk.inj h).2
      norm_num at this
    exact hne (hinj hcoll)

/-! ## Section 5: Sharpness of `Odd n` and `1 ≤ N` in `RatInjective N` -/

theorem not_injective_pow_add_three_mul_at_one :
    ¬ Function.Injective (fun z : ℚ × ℚ => z.1 ^ 1 + 3 * z.2 ^ 1) := by
  intro hinj
  have hcoll : ((-3 : ℚ) ^ 1 + 3 * (1 : ℚ) ^ 1) = ((0 : ℚ) ^ 1 + 3 * (0 : ℚ) ^ 1) := by
    norm_num
  have hne : ((-3 : ℚ), (1 : ℚ)) ≠ (0, 0) := by decide
  exact hne (hinj hcoll)

theorem not_ratInjective_zero : ¬ RatInjective 0 := by
  intro h
  exact not_injective_pow_add_three_mul_at_one (h 1 odd_one (by omega))

theorem not_injective_pow_add_three_mul_of_even {n : ℕ} (heven : Even n) :
    ¬ Function.Injective (fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n) := by
  intro hinj
  have hcoll : ((1 : ℚ) ^ n + 3 * (0 : ℚ) ^ n) = ((-1 : ℚ) ^ n + 3 * (0 : ℚ) ^ n) := by
    rw [heven.neg_one_pow, one_pow]
  have hne : ((1 : ℚ), (0 : ℚ)) ≠ (-1, 0) := by decide
  exact hne (hinj hcoll)

end TruthMines.FueterPolyaAndFourTermSubspace
