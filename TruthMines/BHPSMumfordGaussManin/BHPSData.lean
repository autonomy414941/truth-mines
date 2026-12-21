module

public import TruthMines.BHPSMumfordGaussManin.KaehlerGaussManin
import Mathlib.Tactic.NormNum

/-!
# Explicit Kernel-Verified Polynomial & Gauss–Manin Data for BHPS `C_{7,τ}`, `X_{7,τ}`, and Saller `C_t`

To keep elaboration and kernel verification fast without raising heartbeat limits, integer
polynomials and polynomial matrices are represented via computable Horner coefficient lists
(`polyOfInts : List ℤ → ℚ[X]` and `bivarOfInts : List (List ℤ) → (ℚ[X])[X]`), accompanied by
proven ring and derivative homomorphisms. Every algebraic identity (Bezout separability of `h₇`,
derivation lift `(P, Q)`, the 8 de Rham cohomology reductions yielding `bhpsGMMatrix`, the
`4 × 4` block determinants of `bhpsGaugeQ12537` and `bhpsGaugeQ1525`, and the `8 × 8` polynomial
gauge equations) is checked directly by Lean's kernel via `decide` and lifted to `ℚ[X]`,
`(ℚ[X])[X]`, and `BaseField = RatFunc ℚ`.
-/

@[expose] public noncomputable section

namespace TruthMines.BHPSMumfordGaussManin

open Polynomial

/-- The base rational function field `ℚ(τ)` (with `τ = RatFunc.X`). -/
abbrev BaseField : Type := RatFunc ℚ

/-- The modulus parameter `τ ∈ ℚ(τ)`. -/
def tauParam : BaseField := RatFunc.X

theorem tauParam_ne_zero : tauParam ≠ 0 := by
  rw [tauParam, ← RatFunc.algebraMap_X]
  exact RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

theorem tauParam_sub_one_ne_zero : tauParam - 1 ≠ 0 := by
  have h : tauParam - 1 = algebraMap ℚ[X] BaseField (X - 1) := by
    simp [tauParam, RatFunc.algebraMap_X]
  rw [h]
  refine RatFunc.algebraMap_ne_zero fun h0 => ?_
  have hev := congrArg (Polynomial.eval 0) h0
  norm_num at hev

/-! ## 1. Computable `List ℤ` Polynomial & Bivariate Algebra Bridge -/

/-- Horner evaluation of an integer coefficient list `[c₀, c₁, ...]` into `ℚ[X]`. -/
def polyOfInts : List ℤ → ℚ[X]
  | [] => 0
  | c :: cs => C (c : ℚ) + X * polyOfInts cs

/-- Computable addition on `List ℤ` polynomials. -/
public def pAdd : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: pAdd as bs

/-- Computable scalar multiplication on `List ℤ` polynomials. -/
public def pScale (k : ℤ) : List ℤ → List ℤ :=
  List.map (k * ·)

/-- Computable negation on `List ℤ` polynomials. -/
public def pNeg : List ℤ → List ℤ := pScale (-1)

/-- Computable subtraction on `List ℤ` polynomials. -/
public def pSub (a b : List ℤ) : List ℤ := pAdd a (pNeg b)

/-- Computable multiplication on `List ℤ` polynomials. -/
public def pMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => pAdd (pScale a bs) (0 :: pMul as bs)

/-- Computable formal derivative `d/dX` on `List ℤ` polynomials via `(c + X P)' = P + X P'`. -/
public def pDeriv : List ℤ → List ℤ
  | [] => []
  | _ :: cs => pAdd cs (0 :: pDeriv cs)

/-- Computable zero test on `List ℤ` polynomials. -/
public def pIsZero : List ℤ → Bool
  | [] => true
  | c :: cs => (c == 0) && pIsZero cs

/-- Computable polynomial equality test on `List ℤ`. -/
public def pEq (a b : List ℤ) : Bool := pIsZero (pSub a b)

theorem polyOfInts_pAdd : ∀ a b : List ℤ, polyOfInts (pAdd a b) = polyOfInts a + polyOfInts b
  | [], bs => by simp [pAdd, polyOfInts]
  | a :: as, [] => by simp [pAdd, polyOfInts]
  | a :: as, b :: bs => by
    simp only [pAdd, polyOfInts, polyOfInts_pAdd as bs]
    push_cast
    simp only [C_add]
    ring

theorem polyOfInts_pScale (k : ℤ) : ∀ a : List ℤ, polyOfInts (pScale k a) = C (k : ℚ) * polyOfInts a
  | [] => by simp [pScale, polyOfInts]
  | c :: cs => by
    have ih := polyOfInts_pScale k cs
    dsimp [pScale] at ih ⊢
    simp only [List.map_cons, polyOfInts, ih]
    push_cast
    rw [C_mul]
    ring

theorem polyOfInts_pNeg (a : List ℤ) : polyOfInts (pNeg a) = -polyOfInts a := by
  rw [pNeg, polyOfInts_pScale]
  simp

theorem polyOfInts_pSub (a b : List ℤ) : polyOfInts (pSub a b) = polyOfInts a - polyOfInts b := by
  rw [pSub, polyOfInts_pAdd, polyOfInts_pNeg, sub_eq_add_neg]

theorem polyOfInts_pMul : ∀ a b : List ℤ, polyOfInts (pMul a b) = polyOfInts a * polyOfInts b
  | [], _ => by simp [pMul, polyOfInts]
  | a :: as, bs => by
    simp only [pMul, polyOfInts_pAdd, polyOfInts_pScale, polyOfInts, polyOfInts_pMul as bs]
    push_cast
    simp only [map_zero, zero_add]
    ring

theorem polyOfInts_pDeriv : ∀ a : List ℤ,
    Polynomial.derivative (polyOfInts a) = polyOfInts (pDeriv a)
  | [] => by simp [pDeriv, polyOfInts]
  | c :: cs => by
    simp only [pDeriv, polyOfInts, polyOfInts_pAdd, map_add, Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, zero_add,
      polyOfInts_pDeriv cs]
    dsimp [polyOfInts]
    simp

theorem polyOfInts_eq_zero_of_pIsZero : ∀ {a : List ℤ}, pIsZero a = true → polyOfInts a = 0
  | [], _ => rfl
  | c :: cs, h => by
    simp only [pIsZero, Bool.and_eq_true, beq_iff_eq] at h
    rw [polyOfInts, h.1, polyOfInts_eq_zero_of_pIsZero h.2]
    simp

theorem polyOfInts_eq_of_pEq {a b : List ℤ} (h : pEq a b = true) :
    polyOfInts a = polyOfInts b := by
  have hz := polyOfInts_eq_zero_of_pIsZero h
  rw [polyOfInts_pSub] at hz
  exact sub_eq_zero.mp hz

/-- Horner evaluation of a bivariate integer coefficient list into `(ℚ[X])[X]`. -/
def bivarOfInts : List (List ℤ) → (ℚ[X])[X]
  | [] => 0
  | c :: cs => C (polyOfInts c) + X * bivarOfInts cs

public def bAdd : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => pAdd a b :: bAdd as bs

public def bScalePoly (k : List ℤ) : List (List ℤ) → List (List ℤ) :=
  List.map (pMul k ·)

public def bNeg : List (List ℤ) → List (List ℤ) :=
  List.map pNeg

public def bSub (a b : List (List ℤ)) : List (List ℤ) := bAdd a (bNeg b)

public def bMul : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: as, bs => bAdd (bScalePoly a bs) ([] :: bMul as bs)

public def bDerivU : List (List ℤ) → List (List ℤ)
  | [] => []
  | _ :: cs => bAdd cs ([] :: bDerivU cs)

public def bDerivTau : List (List ℤ) → List (List ℤ) :=
  List.map pDeriv

public def bIsZero : List (List ℤ) → Bool
  | [] => true
  | c :: cs => pIsZero c && bIsZero cs

public def bEq (a b : List (List ℤ)) : Bool := bIsZero (bSub a b)

theorem bivarOfInts_bAdd : ∀ a b : List (List ℤ),
    bivarOfInts (bAdd a b) = bivarOfInts a + bivarOfInts b
  | [], bs => by simp [bAdd, bivarOfInts]
  | a :: as, [] => by simp [bAdd, bivarOfInts]
  | a :: as, b :: bs => by
    simp only [bAdd, bivarOfInts, polyOfInts_pAdd, C_add, bivarOfInts_bAdd as bs]
    ring

theorem bivarOfInts_bScalePoly (k : List ℤ) : ∀ a : List (List ℤ),
    bivarOfInts (bScalePoly k a) = C (polyOfInts k) * bivarOfInts a
  | [] => by simp [bScalePoly, bivarOfInts]
  | c :: cs => by
    have ih := bivarOfInts_bScalePoly k cs
    dsimp [bScalePoly] at ih ⊢
    simp only [List.map_cons, bivarOfInts, polyOfInts_pMul, C_mul, ih]
    ring

theorem bivarOfInts_bNeg : ∀ a : List (List ℤ), bivarOfInts (bNeg a) = -bivarOfInts a
  | [] => by simp [bNeg, bivarOfInts]
  | c :: cs => by
    have ih := bivarOfInts_bNeg cs
    dsimp [bNeg] at ih ⊢
    simp only [List.map_cons, bivarOfInts, polyOfInts_pNeg, C_neg, ih]
    ring

theorem bivarOfInts_bSub (a b : List (List ℤ)) :
    bivarOfInts (bSub a b) = bivarOfInts a - bivarOfInts b := by
  rw [bSub, bivarOfInts_bAdd, bivarOfInts_bNeg, sub_eq_add_neg]

theorem bivarOfInts_bMul : ∀ a b : List (List ℤ),
    bivarOfInts (bMul a b) = bivarOfInts a * bivarOfInts b
  | [], _ => by simp [bMul, bivarOfInts]
  | a :: as, bs => by
    simp only [bMul, bivarOfInts_bAdd, bivarOfInts_bScalePoly, bivarOfInts,
      bivarOfInts_bMul as bs, polyOfInts, map_zero, zero_add]
    ring

theorem bivarOfInts_bDerivU : ∀ a : List (List ℤ),
    Polynomial.derivative (bivarOfInts a) = bivarOfInts (bDerivU a)
  | [] => by simp [bDerivU, bivarOfInts]
  | c :: cs => by
    simp only [bDerivU, bivarOfInts, bivarOfInts_bAdd, map_add, Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, zero_add,
      bivarOfInts_bDerivU cs, polyOfInts, map_zero]

theorem bivarOfInts_bDerivTau : ∀ a : List (List ℤ),
    polyCoeffDeriv (polyTotalDeriv { toAddHom := 0, leibniz := by simp } 1) (bivarOfInts a) =
      bivarOfInts (bDerivTau a)
  | [] => by simp [bDerivTau, bivarOfInts]
  | c :: cs => by
    have hderiv : ∀ p : ℚ[X],
        (polyTotalDeriv ({ toAddHom := 0, leibniz := by simp } : RingDeriv ℚ) 1) p =
          Polynomial.derivative p := by
      intro p
      change polyCoeffDeriv _ p + Polynomial.derivative p * 1 = Polynomial.derivative p
      have h0 : polyCoeffDeriv ({ toAddHom := 0, leibniz := by simp } : RingDeriv ℚ) p = 0 := by
        ext k; rw [coeff_polyCoeffDeriv, Polynomial.coeff_zero]; rfl
      rw [h0, zero_add, mul_one]
    have hX : polyCoeffDeriv (polyTotalDeriv ({ toAddHom := 0, leibniz := by simp } : RingDeriv ℚ) 1)
        (X : (ℚ[X])[X]) = 0 := by
      simpa using polyCoeffDeriv_X_pow
        (polyTotalDeriv ({ toAddHom := 0, leibniz := by simp } : RingDeriv ℚ) 1) 1
    simp only [bDerivTau, List.map_cons, bivarOfInts, map_add, polyCoeffDeriv_C,
      polyCoeffDeriv_mul, hX, mul_zero, add_zero, hderiv, polyOfInts_pDeriv,
      bivarOfInts_bDerivTau cs]

theorem bivarOfInts_eq_zero_of_bIsZero : ∀ {a : List (List ℤ)},
    bIsZero a = true → bivarOfInts a = 0
  | [], _ => rfl
  | c :: cs, h => by
    simp only [bIsZero, Bool.and_eq_true] at h
    rw [bivarOfInts, polyOfInts_eq_zero_of_pIsZero h.1, bivarOfInts_eq_zero_of_bIsZero h.2]
    simp

theorem bivarOfInts_eq_of_bEq {a b : List (List ℤ)} (h : bEq a b = true) :
    bivarOfInts a = bivarOfInts b := by
  have hz := bivarOfInts_eq_zero_of_bIsZero h
  rw [bivarOfInts_bSub] at hz
  exact sub_eq_zero.mp hz

/-- Computable matrix lookup from `List (List (List ℤ))`. -/
public def mGet (M : List (List (List ℤ))) (i j : Nat) : List ℤ :=
  (M.getD i []).getD j []

/-- Computable `8 × 8` matrix product entry `(A * B)_{i, j}` on `List (List (List ℤ))`. -/
public def mMulEntry8 (A B : List (List (List ℤ))) (i j : Nat) : List ℤ :=
  (List.range 8).foldl (fun acc k => pAdd acc (pMul (mGet A i k) (mGet B k j))) []

/-- Computable `8 × 8` gauge check `L * Q'_{i,j} + M * (A_cl * Q)_{i,j} == (Q * GM_cl)_{i,j}`. -/
public def checkGauge8 (L M : List ℤ) (Q A_cl GM_cl : List (List (List ℤ))) : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      pEq (pAdd (pMul L (pDeriv (mGet Q i j))) (pMul M (mMulEntry8 A_cl Q i j)))
          (mMulEntry8 Q GM_cl i j)

/-- Computable `4 × 4` block determinant on `List (List (List ℤ))` at row/col offset `off`. -/
public def mDetBlock4 (M : List (List (List ℤ))) (off : Nat) : List ℤ :=
  let g := fun r c => mGet M (off + r) (off + c)
  let minor2 := fun c1 c2 => pSub (pMul (g 2 c1) (g 3 c2)) (pMul (g 2 c2) (g 3 c1))
  let cof0 := pAdd (pSub (pMul (g 1 1) (minor2 2 3)) (pMul (g 1 2) (minor2 1 3)))
                   (pMul (g 1 3) (minor2 1 2))
  let cof1 := pAdd (pSub (pMul (g 1 0) (minor2 2 3)) (pMul (g 1 2) (minor2 0 3)))
                   (pMul (g 1 3) (minor2 0 2))
  let cof2 := pAdd (pSub (pMul (g 1 0) (minor2 1 3)) (pMul (g 1 1) (minor2 0 3)))
                   (pMul (g 1 3) (minor2 0 1))
  let cof3 := pAdd (pSub (pMul (g 1 0) (minor2 1 2)) (pMul (g 1 1) (minor2 0 2)))
                   (pMul (g 1 2) (minor2 0 1))
  pSub (pAdd (pSub (pMul (g 0 0) cof0) (pMul (g 0 1) cof1)) (pMul (g 0 2) cof2))
       (pMul (g 0 3) cof3)

theorem polyOfInts_mMulEntry8 (A B : List (List (List ℤ))) (i j : Fin 8) :
    polyOfInts (mMulEntry8 A B i.val j.val) =
      ∑ k : Fin 8, polyOfInts (mGet A i.val k.val) * polyOfInts (mGet B k.val j.val) := by
  unfold mMulEntry8
  rw [Fin.sum_univ_eight]
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    polyOfInts_pAdd, polyOfInts_pMul, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h0 : polyOfInts [] = 0 := rfl
  rw [h0, zero_add]
  rfl

private theorem det_fin4_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
    Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, Nat.lt_irrefl, ↓reduceIte]
  norm_num
  ring

theorem polyOfInts_mDetBlock4_zero (M : List (List (List ℤ))) :
    (upperLeft4 (fun (i j : Fin 8) => polyOfInts (mGet M i.val j.val))).det =
      polyOfInts (mDetBlock4 M 0) := by
  rw [det_fin4_expand]
  simp only [mDetBlock4, Nat.zero_add, polyOfInts_pSub, polyOfInts_pAdd, polyOfInts_pMul,
    upperLeft4, Fin.val_zero, Fin.val_one, Fin.val_two]
  rfl

theorem polyOfInts_mDetBlock4_four (M : List (List (List ℤ))) :
    (lowerRight4 (fun (i j : Fin 8) => polyOfInts (mGet M i.val j.val))).det =
      polyOfInts (mDetBlock4 M 4) := by
  rw [det_fin4_expand]
  simp only [mDetBlock4, polyOfInts_pSub, polyOfInts_pAdd, polyOfInts_pMul,
    lowerRight4, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp only [h3, Nat.add_comm 4]

/-! ## 2. Exact Integer Coefficient Tables -/
public def h7ClearedData : List (List ℤ) :=
  [[0, -108, 64], [0, -567], [0, 0, -3024], [0, 0, -3024, -5376], [0, 0, 0, -12096], [0, 0, 0, -6048], [0, 0, 0, 0, 5376], [0, 0, 0, 0, 6912], [], [0, 0, 0, 0, 0, -1792]]

public def bezoutAClearedData : List (List ℤ) :=
  [[0, -35721, 27216], [0, -69174], [0, 0, -200340], [0, 0, -145656, -56448], [0, 0, 0, 91728], [0, 0, 0, 260064], [0, 0, 0, 0, 28224], [0, 0, 0, 0, -88704]]

public def bezoutBClearedData : List (List ℤ) :=
  [[3072, -2412], [0, 16129, -9296], [0, 20022, 7840], [0, 0, 53748], [0, 0, 30392, 9408], [0, 0, 0, -17360], [0, 0, 0, -37344], [0, 0, 0, 0, -3136], [0, 0, 0, 0, 9856]]

public def bezoutRhsData : List (List ℤ) :=
  [[0, -1741824, 5225472, -5225472, 1741824]]

public def liftPClearedData : List (List ℤ) :=
  [[-288, 332], [-1512, 2955, -1008], [0, 891, 784], [0, 0, 2984], [0, 0, 1860], [0, 0, 0, -1232], [0, 0, 0, -1840], [], [0, 0, 0, 0, 448]]

public def liftQClearedData : List (List ℤ) :=
  [[1512, -6993, 6048], [0, 4347], [0, 0, 11592], [0, 0, 9828], [0, 0, 0, -7056], [0, 0, 0, -13104], [], [0, 0, 0, 0, 4032]]

public def liftFactorData : List ℤ :=
  [0, 3024, -6048, 3024]

public def bhpsGMClearedData : List (List (List ℤ)) :=
  [
  [[0, 0, 0, -1161216, 3303168, -2064384], [0, 0, 0, -183744, 169984], [0, 0, 0, -13824, 8192], [0, 0, 9072], [0, 0, -5616, -2048], [0, 6804, -3456, 2048], [0, -1944, -1536], [-15309, 16416, 1024]],
  [[0, 0, 0, 0, -200448, 802816], [0, 0, 0, -1935360, 4429056, -2580480], [0, 0, 0, -403776, 339968], [0, 0, 0, 69120, 16384], [0, 0, 27216, -96768], [0, 0, 52272, -4096], [0, 20412, -55296, 4096], [0, -171720, 190464]],
  [[0, 0, 0, 0, 0, 1615872], [0, 0, 0, 0, -324864, 172032], [0, 0, 0, -2709504, 5554944, -3096576], [0, 0, 0, -478656, 768000], [0, 0, 0, 6912, -233472], [0, 0, 154224], [0, 0, 37584, -135168], [0, -210924, -252288, 522240]],
  [[0, 0, 0, 0, 0, 1293312], [0, 0, 0, 0, 0, 47104], [0, 0, 0, 0, -255744, -114688], [0, 0, 0, -3483648, 7454976, -3612672], [0, 0, 0, -601920, 335872], [0, 0, 0, 573696, -397312], [0, 0, 244944, -354816], [0, 0, -1259280, 1325056]],
  [[0, 0, 0, 0, 0, 0, -1347584], [0, 0, 0, 0, 0, 310272], [0, 0, 0, 0, 0, 26624], [0, 0, 0, 0, 297216, -401408], [0, 0, 0, -4257792, 8484096, -4128768], [0, 0, 0, -362304, 290816], [0, 0, 0, 608256, -561152], [0, 0, -480816, 451584]],
  [[0, 0, 0, 0, 0, 0, -2297856], [0, 0, 0, 0, 0, 0, 86016], [0, 0, 0, 0, 0, 488448], [0, 0, 0, 0, 0, -509952], [0, 0, 0, 0, 559872, -172032], [0, 0, 0, -5031936, 9416448, -4644864], [0, 0, 0, -340416, 503808], [0, 0, 0, 1658880, -1757184]],
  [[], [0, 0, 0, 0, 0, 0, -143360], [0, 0, 0, 0, 0, 0, 143360], [0, 0, 0, 0, 0, -107520], [0, 0, 0, 0, 0, 71680], [0, 0, 0, 0, 241920, -286720], [0, 0, 0, -5806080, 10993920, -5160960], [0, 0, 0, 987840, -1003520]],
  [[0, 0, 0, 0, 0, 0, 0, 802816], [], [0, 0, 0, 0, 0, 0, -200704], [0, 0, 0, 0, 0, 0, 200704], [0, 0, 0, 0, 0, -150528], [0, 0, 0, 0, 0, 100352], [0, 0, 0, 0, 338688, -401408], [0, 0, 0, -6580224, 12294912, -5677056]]
]

public def bhpsGMDenomData : List ℤ :=
  [0, 0, 0, 0, 1548288, -3096576, 1548288]

public def gmExactWitnessData : List (List (List ℤ)) := [
  [],
  [[0, 0, 0, -8192]],
  [[], [0, 0, 0, -8192]],
  [[0, 0, 2048], [], [0, 0, 0, -8192]],
  [[0, 0, -2048], [0, 0, 2048], [], [0, 0, 0, -8192]],
  [[0, 1536], [0, 0, -2048], [0, 0, 2048], [], [0, 0, 0, -8192]],
  [[0, -1024], [0, 1536], [0, 0, -2048], [0, 0, 2048], [], [0, 0, 0, -8192]],
  [[-3456, 4096], [0, -1024], [0, 1536], [0, 0, -2048], [0, 0, 2048], [], [0, 0, 0, -8192]]
]

public def bhpsGaugeQ12537Data : List (List (List ℤ)) :=
  [
  [[], [0, 0, 0, 0, -109760], [], [0, 0, 0, -246960], [0, 0, -1975680, -1379840], [0, 0, 573300, 658560], [0, -3683232, -2854656], [0, -1244475, -381920]],
  [[0, 0, 0, 0, 219520], [], [0, 0, 0, 54880], [0, 0, 0, 219520], [0, 0, 2052120, 1317120], [0, -987840, -250880], [0, 3809862, 2731456], [-2615760, 2170680, 2069760]],
  [[0, 0, 0, 0, -219520], [], [0, 0, 0, 164640], [0, 0, 0, 109760], [0, 0, 2134440, 1317120], [0, -987840, -305760], [0, 3963330, 2612288], [-3039120, 2291220, 2352000]],
  [[], [0, 0, 0, 109760], [0, 0, 0, -219520], [0, 0, -82320], [0, -1975680, -1489600], [0, 861420, 439040], [-4868640, -2500680, 790272], [-751185, -851200]],
  [[], [], [], [], [0, 0, 3904320], [0, 0, -1952160], [0, 7278768], [0, 966120]],
  [[], [], [], [], [0, 0, -3904320], [0, 1952160], [0, -7278768], [5169240, -6135360]],
  [[], [], [], [], [0, 0, -3904320], [0, 1952160], [0, -7278768], [6005880, -6972000]],
  [[], [], [], [], [0, 3904320], [0, -1952160], [9621360, -2342592], [966120]]
]

public def bhpsGaugeQ1525Data : List (List (List ℤ)) :=
  [
  [[0, 0, 0, 0, 0, 219520], [0, 0, 0, 0, -109760], [0, 0, 0, 0, 54880], [0, 0, 0, -246960, 219520], [0, 0, -1975680, 672280, 1317120], [0, 0, -414540, 407680], [0, -3683232, 955206, 2731456], [0, -3860235, 1788760, 2069760]],
  [[0, 0, 0, 0, -219520], [0, 0, 0, 0, 109760], [0, 0, 0, 164640, -219520], [0, 0, 0, 27440], [0, 0, 158760, -172480], [0, -987840, 555660, 439040], [0, -905310, 111608, 790272], [-3039120, 1540035, 1500800]],
  [[0, 0, 0, 0, -219520], [0, 0, 0, 0, 109760], [0, 0, 0, -54880], [0, 0, 0, 27440], [0, 0, -76440, 62720], [0, 987840, -322420, -658560], [0, -126630, 123200], [2615760, -926205, -1687840]],
  [[0, 0, 0, 0, 219520], [0, 0, 0, -109760], [0, 0, 0, 54880], [0, 0, 82320, -109760], [0, 1975680, -644840, -1317120], [0, 126420, -133280], [4868640, -1462650, -3402560], [3790305, -1440020, -2352000]],
  [[], [], [], [], [0, 0, 3904320, -3904320], [], [0, 7278768, -7278768], [0, 6135360, -6135360]],
  [[], [], [], [], [], [0, 1952160, -1952160], [0, 2342592, -2342592], [6005880, -6005880]],
  [[], [], [], [], [], [0, -1952160, 1952160], [], [-5169240, 5169240]],
  [[], [], [], [], [0, -3904320, 3904320], [], [-9621360, 9621360], [-6972000, 6972000]]
]

public def atw12537ClearedData : List (List (List ℤ)) :=
  [
  [[399, -504], [0, -23], [0, -11], [], [0, -71], [], [], []],
  [[-37], [357, -476], [], [0, -11], [], [0, -71], [], []],
  [[-25], [], [357, -476], [0, -23], [], [], [0, -71], []],
  [[], [-25], [-37], [315, -448], [], [], [], [0, -71]],
  [[83], [], [], [], [441, -392], [0, -23], [0, -11], []],
  [[], [83], [], [], [-37], [399, -364], [], [0, -11]],
  [[], [], [83], [], [-25], [], [399, -364], [0, -23]],
  [[], [], [], [83], [], [-25], [-37], [357, -336]]
]

public def atw1525ClearedData : List (List (List ℤ)) :=
  [
  [[399, -560], [0, -11], [0, -19], [], [0, -71], [], [], []],
  [[-25], [357, -532], [], [0, -19], [], [0, -71], [], []],
  [[-5], [], [357, -504], [0, -11], [], [], [0, -71], []],
  [[], [-5], [-25], [315, -476], [], [], [], [0, -71]],
  [[83], [], [], [], [441, -448], [0, -11], [0, -19], []],
  [[], [83], [], [], [-25], [399, -420], [], [0, -19]],
  [[], [], [83], [], [-5], [], [399, -392], [0, -11]],
  [[], [], [], [83], [], [-5], [-25], [357, -364]]
]

public def gaugeScaleData : List ℤ :=
  [0, 0, 0, -18432, 18432]

public def detQ12537ULData : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1741636988169093120000, 1741636988169093120000]

public def detQ12537LRData : List ℤ :=
  [0, 0, 0, -14938125216985847955456000, 44814375650957543866368000, -44814375650957543866368000, 14938125216985847955456000]

public def detQ1525ULData : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1741636988169093120000, -5224910964507279360000, 5224910964507279360000, -1741636988169093120000]

public def detQ1525LRData : List ℤ :=
  [0, 0, 0, 14938125216985847955456000, -74690626084929239777280000, 149381252169858479554560000, -149381252169858479554560000, 74690626084929239777280000, -14938125216985847955456000]

public def sallerPullbackP1Data : List (List (List ℤ)) :=
  [
  [[-83, 166, -83], [-83, 2, -83]],
  [[], [26, 26]]
]

public def sallerPullbackP25Data : List (List (List ℤ)) :=
  [
  [[-1, -1], [-1, -1]],
  [[2], []]
]

public def sallerPullbackP37Data : List (List (List ℤ)) :=
  [
  [[-1, -1], [-1, -1]],
  [[2], []]
]


/-! ## 3. Kernel-Checked Identities Lifted to `ℚ[X]` and `(ℚ[X])[X]` -/

def h7ClearedPoly : (ℚ[X])[X] := bivarOfInts h7ClearedData
def bezoutAClearedPoly : (ℚ[X])[X] := bivarOfInts bezoutAClearedData
def bezoutBClearedPoly : (ℚ[X])[X] := bivarOfInts bezoutBClearedData
def liftPClearedPoly : (ℚ[X])[X] := bivarOfInts liftPClearedData
def liftQClearedPoly : (ℚ[X])[X] := bivarOfInts liftQClearedData

def bhpsGMClearedMatrix : Matrix (Fin 8) (Fin 8) ℚ[X] :=
  fun i j => polyOfInts (mGet bhpsGMClearedData i.val j.val)

def bhpsGMDenomPoly : ℚ[X] := polyOfInts bhpsGMDenomData

theorem bhpsGMDenomPoly_eq :
    bhpsGMDenomPoly = (1548288 : ℚ[X]) * X ^ 4 * (X - 1) ^ 2 := by
  dsimp [bhpsGMDenomPoly, bhpsGMDenomData, polyOfInts]
  simp only [map_zero, map_neg, map_ofNat]
  ring

theorem bhpsGMDenomPoly_ne_zero : bhpsGMDenomPoly ≠ 0 := by
  rw [bhpsGMDenomPoly_eq]
  intro h
  have hev := congrArg (Polynomial.eval 2) h
  norm_num at hev

/-- The `8 × 8` Katz–Oda Gauss–Manin connection matrix `GM(τ)` of `C_{7,τ}` over `ℚ(τ)`. -/
def bhpsGMMatrix : Matrix (Fin 8) (Fin 8) BaseField :=
  fun i j => algebraMap ℚ[X] BaseField (bhpsGMClearedMatrix i j) /
    algebraMap ℚ[X] BaseField bhpsGMDenomPoly

theorem h7Cleared_bezout_bool :
    bEq (bAdd (bMul bezoutAClearedData h7ClearedData)
              (bMul bezoutBClearedData (bDerivU h7ClearedData)))
        bezoutRhsData = true := by decide

theorem h7Cleared_bezout_identity :
    bezoutAClearedPoly * h7ClearedPoly +
      bezoutBClearedPoly * Polynomial.derivative h7ClearedPoly =
      C ((1741824 : ℚ[X]) * X * (X - 1) ^ 3) := by
  have h := bivarOfInts_eq_of_bEq h7Cleared_bezout_bool
  rw [bivarOfInts_bAdd, bivarOfInts_bMul, bivarOfInts_bMul, ← bivarOfInts_bDerivU] at h
  change bezoutAClearedPoly * h7ClearedPoly +
    bezoutBClearedPoly * Polynomial.derivative h7ClearedPoly = bivarOfInts bezoutRhsData at h
  rw [h]
  dsimp [bezoutRhsData, bivarOfInts, polyOfInts]
  simp only [C_add, C_sub, C_neg, C_mul, C_pow,
    map_zero, map_one, map_ofNat, mul_zero, add_zero]
  ring

theorem h7Cleared_lift_bool :
    bEq (bSub (bMul liftQClearedData h7ClearedData)
              (bMul liftPClearedData (bDerivU h7ClearedData)))
        (bScalePoly liftFactorData (bDerivTau h7ClearedData)) = true := by decide

theorem h7Cleared_lift_identity :
    liftQClearedPoly * h7ClearedPoly -
      liftPClearedPoly * Polynomial.derivative h7ClearedPoly =
      C (polyOfInts liftFactorData) * bivarOfInts (bDerivTau h7ClearedData) := by
  have h := bivarOfInts_eq_of_bEq h7Cleared_lift_bool
  rw [bivarOfInts_bSub, bivarOfInts_bMul, bivarOfInts_bMul, ← bivarOfInts_bDerivU,
    bivarOfInts_bScalePoly] at h
  exact h

/-- Computable monomial `u^k` in `List (List ℤ)`. -/
public def bMonomU : Nat → List (List ℤ)
  | 0 => [[1]]
  | k + 1 => [] :: bMonomU k

theorem bivarOfInts_bMonomU : ∀ k : Nat, bivarOfInts (bMonomU k) = (X : (ℚ[X])[X]) ^ k
  | 0 => by simp [bMonomU, bivarOfInts, polyOfInts]
  | k + 1 => by
    simp [bMonomU, bivarOfInts, polyOfInts, bivarOfInts_bMonomU k, pow_succ']

/-- Computable check of all 8 Gauss–Manin cohomology reduction identities. -/
public def checkAllGMReductions : Bool :=
  let c65536tau4 : List ℤ := [0, 0, 0, 0, 65536]
  let c32768tau4 : List ℤ := [0, 0, 0, 0, 32768]
  let c128tau    : List ℤ := [0, 128]
  (List.range 8).all fun k =>
    let qk := gmExactWitnessData.getD k []
    let term1 := if k == 0 then [] else bScalePoly [Int.ofNat k] (bMul (bMonomU (k - 1)) liftPClearedData)
    let lhs := bSub (bScalePoly c65536tau4 (bAdd term1 (bMul (bMonomU k) (bDerivU liftPClearedData))))
                    (bScalePoly c32768tau4 (bMul (bMonomU k) liftQClearedData))
    let sumGM := (List.range 8).foldl
      (fun acc r => bAdd acc (bScalePoly (mGet bhpsGMClearedData r k) (bMonomU r))) []
    let rhs := bAdd (bAdd (bScalePoly c128tau sumGM)
                          (bScalePoly [2] (bMul (bDerivU qk) h7ClearedData)))
                    (bMul qk (bDerivU h7ClearedData))
    bEq lhs rhs

theorem checkAllGMReductions_true : checkAllGMReductions = true := by decide

/-- The `2 × 2` Katz–Oda Gauss–Manin connection matrix of a cyclic hypergeometric eigenspace
with exponents `(α, β, γ)` in basis `([z_i dx], [x z_i dx])` over `K` along `dK`. -/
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

/-- Fractional exponents `(α_i, β_i, γ_i)` of the `i`-th character of `X_{7,τ} : y⁸⁴ = x¹³(x-1)⁴³(x-τ)²⁹`. -/
def x7Alpha (i : ℕ) : ℚ := (((13 * i) % 84 : ℕ) : ℚ) / 84
def x7Beta  (i : ℕ) : ℚ := (((43 * i) % 84 : ℕ) : ℚ) / 84
def x7Gamma (i : ℕ) : ℚ := (((29 * i) % 84 : ℕ) : ℚ) / 84

/-- The `2 × 2` Gauss–Manin matrix of the `i`-th character of `X_{7,τ}` over `BaseField = ℚ(τ)`. -/
def x7CharGM2x2 (i : ℕ) : Matrix (Fin 2) (Fin 2) BaseField :=
  hypergeomGM2x2 (algebraMap ℚ BaseField (x7Alpha i))
    (algebraMap ℚ BaseField (x7Beta i))
    (algebraMap ℚ BaseField (x7Gamma i))
    tauParam 1

/-- Tensor-triple `8 × 8` Gauss–Manin connection matrix for `(i₁, i₂, i₃)` on `H¹_dR(X_{7,τ})^⊗3`. -/
def x7TripleGMMatrix (i₁ i₂ i₃ : ℕ) : Matrix (Fin 8) (Fin 8) BaseField :=
  kroneckerSum3 (x7CharGM2x2 i₁) (x7CharGM2x2 i₂) (x7CharGM2x2 i₃)

def bhpsGaugeQ12537Poly : Matrix (Fin 8) (Fin 8) ℚ[X] :=
  fun i j => polyOfInts (mGet bhpsGaugeQ12537Data i.val j.val)

def bhpsGaugeQ1525Poly : Matrix (Fin 8) (Fin 8) ℚ[X] :=
  fun i j => polyOfInts (mGet bhpsGaugeQ1525Data i.val j.val)

def atw12537ClearedPoly : Matrix (Fin 8) (Fin 8) ℚ[X] :=
  fun i j => polyOfInts (mGet atw12537ClearedData i.val j.val)

def atw1525ClearedPoly : Matrix (Fin 8) (Fin 8) ℚ[X] :=
  fun i j => polyOfInts (mGet atw1525ClearedData i.val j.val)

public def checkLowerLeftZero8 (M : List (List (List ℤ))) : Bool :=
  (List.range 4).all fun r =>
    (List.range 4).all fun c =>
      pIsZero (mGet M (4 + r) c)

theorem checkLowerLeftZero_Q12537 : checkLowerLeftZero8 bhpsGaugeQ12537Data = true := by decide
theorem checkLowerLeftZero_Q1525  : checkLowerLeftZero8 bhpsGaugeQ1525Data = true  := by decide

theorem det_Q12537_UL_bool : pEq (mDetBlock4 bhpsGaugeQ12537Data 0) detQ12537ULData = true := by decide
theorem det_Q12537_LR_bool : pEq (mDetBlock4 bhpsGaugeQ12537Data 4) detQ12537LRData = true := by decide
theorem det_Q1525_UL_bool  : pEq (mDetBlock4 bhpsGaugeQ1525Data 0)  detQ1525ULData = true  := by decide
theorem det_Q1525_LR_bool  : pEq (mDetBlock4 bhpsGaugeQ1525Data 4)  detQ1525LRData = true  := by decide

theorem bhpsGaugeQ12537_det_upperLeft4 :
    (upperLeft4 bhpsGaugeQ12537Poly).det = polyOfInts detQ12537ULData := by
  unfold bhpsGaugeQ12537Poly; rw [polyOfInts_mDetBlock4_zero]
  exact polyOfInts_eq_of_pEq det_Q12537_UL_bool

theorem bhpsGaugeQ12537_det_lowerRight4 :
    (lowerRight4 bhpsGaugeQ12537Poly).det = polyOfInts detQ12537LRData := by
  unfold bhpsGaugeQ12537Poly; rw [polyOfInts_mDetBlock4_four]
  exact polyOfInts_eq_of_pEq det_Q12537_LR_bool

theorem bhpsGaugeQ1525_det_upperLeft4 :
    (upperLeft4 bhpsGaugeQ1525Poly).det = polyOfInts detQ1525ULData := by
  unfold bhpsGaugeQ1525Poly; rw [polyOfInts_mDetBlock4_zero]
  exact polyOfInts_eq_of_pEq det_Q1525_UL_bool

theorem bhpsGaugeQ1525_det_lowerRight4 :
    (lowerRight4 bhpsGaugeQ1525Poly).det = polyOfInts detQ1525LRData := by
  unfold bhpsGaugeQ1525Poly; rw [polyOfInts_mDetBlock4_four]
  exact polyOfInts_eq_of_pEq det_Q1525_LR_bool

theorem checkGauge_Q12537_true :
    checkGauge8 bhpsGMDenomData gaugeScaleData
      bhpsGaugeQ12537Data atw12537ClearedData bhpsGMClearedData = true := by decide

theorem checkGauge_Q1525_true :
    checkGauge8 bhpsGMDenomData gaugeScaleData
      bhpsGaugeQ1525Data atw1525ClearedData bhpsGMClearedData = true := by decide

theorem bhpsGaugeQ12537_cleared_eq (i j : Fin 8) :
    bhpsGMDenomPoly * Polynomial.derivative (bhpsGaugeQ12537Poly i j) +
      polyOfInts gaugeScaleData * (∑ k : Fin 8, atw12537ClearedPoly i k * bhpsGaugeQ12537Poly k j) =
      ∑ k : Fin 8, bhpsGaugeQ12537Poly i k * bhpsGMClearedMatrix k j := by
  have hall := checkGauge_Q12537_true
  unfold checkGauge8 at hall
  rw [List.all_eq_true] at hall
  have hi : i.val ∈ List.range 8 := List.mem_range.mpr i.isLt
  have hall_i := hall i.val hi
  rw [List.all_eq_true] at hall_i
  have hj : j.val ∈ List.range 8 := List.mem_range.mpr j.isLt
  have hij := polyOfInts_eq_of_pEq (hall_i j.val hj)
  simp only [polyOfInts_pAdd, polyOfInts_pMul, ← polyOfInts_pDeriv, polyOfInts_mMulEntry8] at hij
  exact hij

theorem bhpsGaugeQ1525_cleared_eq (i j : Fin 8) :
    bhpsGMDenomPoly * Polynomial.derivative (bhpsGaugeQ1525Poly i j) +
      polyOfInts gaugeScaleData * (∑ k : Fin 8, atw1525ClearedPoly i k * bhpsGaugeQ1525Poly k j) =
      ∑ k : Fin 8, bhpsGaugeQ1525Poly i k * bhpsGMClearedMatrix k j := by
  have hall := checkGauge_Q1525_true
  unfold checkGauge8 at hall
  rw [List.all_eq_true] at hall
  have hi : i.val ∈ List.range 8 := List.mem_range.mpr i.isLt
  have hall_i := hall i.val hi
  rw [List.all_eq_true] at hall_i
  have hj : j.val ∈ List.range 8 := List.mem_range.mpr j.isLt
  have hij := polyOfInts_eq_of_pEq (hall_i j.val hj)
  simp only [polyOfInts_pAdd, polyOfInts_pMul, ← polyOfInts_pDeriv, polyOfInts_mMulEntry8] at hij
  exact hij

end TruthMines.BHPSMumfordGaussManin
