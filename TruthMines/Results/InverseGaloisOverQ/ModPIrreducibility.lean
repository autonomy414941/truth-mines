module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Computable Polynomial Arithmetic, Rabin Prime-Power Irreducibility, and Uniformizer Gauss Lemma

This module provides `native_decide`-free, kernel-computable polynomial arithmetic and modular
irreducibility machinery for number-field towers `ℚ → K₁ → K₂ → ⋯`:

1. **Computable `List R` Polynomial Arithmetic (`toPoly`)**:
   Addition, subtraction, scalar multiplication, multiplication, Horner evaluation, and monic
   modular exponentiation on `List R`, bridged to `Polynomial R` (`R[X]`). Because `ZMod p` (for
   `p > 1`), `ℤ`, and `ℚ` have kernel-computable ring operations whereas `Polynomial R` uses
   noncomputable `Finsupp`, list certificates verify by `rfl` / `decide` directly in the Lean 4
   kernel without `native_decide`.
2. **Rabin's Prime-Power Irreducibility Criterion (`irreducible_of_rabin_prime_pow`)**:
   A monic polynomial `Q : (ZMod p)[X]` of prime-power degree `n = q ^ k` (`q` prime, `k ≥ 1`) is
   irreducible over `ZMod p` whenever `Q ∣ (X ^ (p ^ n) - X)` and `gcd(X ^ (p ^ (n / q)) - X, Q) = 1`
   (witnessed by an explicit Bézout relation). This uniformly covers degrees `17`, `9 = 3²`, and
   `8 = 2³`.
3. **Inductive Uniformizer-`p` Valuation Subrings (`UniformizerValuation K p`)**:
   An elementary subring-localization package `(A : Subring K, φ : A →+* ZMod p)` with
   `ker φ = p A` and `p`-power exhaustion of `K`. Starts on `ℚ`, lifts across `AdjoinRoot F` at any
   simple root `r₀ : ZMod p` of `F mod p` via `(θ - α₀) · H₀(θ) = -p · u₀`, and proves Gauss's
   monic reduction lemma (`monic_factor_in_subring`, `irreducible_of_map`) without Dedekind
   domains, maximal orders, or field norms.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

/-! ## Section 1: Computable `List R` Polynomial Representation -/

/-- Interpret a list `[c₀, c₁, …, cₖ]` as the polynomial `c₀ + X * (c₁ + X * …)` in `R[X]`. -/
noncomputable def toPoly {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | c :: cs => C c + X * toPoly cs

@[simp] lemma toPoly_nil {R : Type*} [Semiring R] : toPoly ([] : List R) = 0 := rfl

@[simp] lemma toPoly_cons {R : Type*} [Semiring R] (c : R) (cs : List R) :
    toPoly (c :: cs) = C c + X * toPoly cs := rfl

lemma coeff_toPoly {R : Type*} [Semiring R] (cs : List R) (n : ℕ) :
    (toPoly cs).coeff n = cs.getD n 0 := by
  induction cs generalizing n with
  | nil => simp [List.getD]
  | cons c cs ih =>
    cases n with
    | zero => simp [List.getD]
    | succ m =>
      simp [List.getD, coeff_X_mul, ih m]

lemma map_toPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (cs : List R) :
    (toPoly cs).map f = toPoly (cs.map f) := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [Polynomial.map_add, Polynomial.map_mul, ih]

/-- Computable polynomial addition on coefficient lists. -/
def listAdd {R : Type*} [Add R] : List R → List R → List R
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: listAdd as bs

lemma toPoly_listAdd {R : Type*} [CommSemiring R] (as bs : List R) :
    toPoly (listAdd as bs) = toPoly as + toPoly bs := by
  induction as generalizing bs with
  | nil =>
    cases bs <;> simp [listAdd]
  | cons a as ih =>
    cases bs with
    | nil => simp [listAdd]
    | cons b bs =>
      simp only [listAdd, toPoly_cons, C_add, ih bs]
      ring

/-- Computable polynomial negation on coefficient lists. -/
def listNeg {R : Type*} [Neg R] (as : List R) : List R :=
  as.map (fun x => -x)

lemma toPoly_listNeg {R : Type*} [CommRing R] (as : List R) :
    toPoly (listNeg as) = -toPoly as := by
  induction as with
  | nil => simp [listNeg]
  | cons a as ih =>
    simp only [listNeg, List.map_cons, toPoly_cons, C_neg]
    rw [show toPoly (List.map (fun x => -x) as) = -toPoly as from ih]
    ring

/-- Computable polynomial subtraction on coefficient lists. -/
def listSub {R : Type*} [Add R] [Neg R] (as bs : List R) : List R :=
  listAdd as (listNeg bs)

lemma toPoly_listSub {R : Type*} [CommRing R] (as bs : List R) :
    toPoly (listSub as bs) = toPoly as - toPoly bs := by
  rw [listSub, toPoly_listAdd, toPoly_listNeg, sub_eq_add_neg]

/-- Computable scalar multiplication on coefficient lists. -/
def listScale {R : Type*} [Mul R] (c : R) (as : List R) : List R :=
  as.map (fun x => c * x)

lemma toPoly_listScale {R : Type*} [CommSemiring R] (c : R) (as : List R) :
    toPoly (listScale c as) = C c * toPoly as := by
  induction as with
  | nil => simp [listScale]
  | cons a as ih =>
    simp only [listScale, List.map_cons, toPoly_cons, C_mul]
    rw [show toPoly (List.map (fun x => c * x) as) = C c * toPoly as from ih]
    ring

/-- Computable polynomial multiplication on coefficient lists. -/
def listMul {R : Type*} [Zero R] [Add R] [Mul R] : List R → List R → List R
  | [], _ => []
  | a :: as, bs => listAdd (listScale a bs) (0 :: listMul as bs)

lemma toPoly_listMul {R : Type*} [CommSemiring R] (as bs : List R) :
    toPoly (listMul as bs) = toPoly as * toPoly bs := by
  induction as with
  | nil => simp [listMul]
  | cons a as ih =>
    simp only [listMul, toPoly_listAdd, toPoly_listScale, toPoly_cons, C_0, zero_add, ih]
    ring

/-- Computable Horner evaluation of a coefficient list at `x : S` via a map `ι : R → S`. -/
def listEvalMap {R S : Type*} [Zero S] [Add S] [Mul S] (ι : R → S) : List R → S → S
  | [], _ => 0
  | c :: cs, x => ι c + x * listEvalMap ι cs x

/-- Computable Horner evaluation of a coefficient list at `x : R`. -/
def listEval {R : Type*} [Zero R] [Add R] [Mul R] (cs : List R) (x : R) : R :=
  listEvalMap id cs x

lemma aeval_toPoly {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (cs : List R) (x : S) :
    aeval x (toPoly cs) = listEvalMap (algebraMap R S) cs x := by
  induction cs with
  | nil => simp [listEvalMap]
  | cons c cs ih =>
    simp [listEvalMap, map_add, map_mul, ih]

lemma eval_toPoly {R : Type*} [CommSemiring R] (cs : List R) (x : R) :
    (toPoly cs).eval x = listEval cs x := by
  induction cs with
  | nil => simp [listEval, listEvalMap]
  | cons c cs ih =>
    simp [listEval, listEvalMap, ih]

lemma map_listEval {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (cs : List R) (x : R) :
    f (listEval cs x) = listEval (cs.map f) (f x) := by
  unfold listEval
  induction cs with
  | nil => simp [listEvalMap]
  | cons c cs ih =>
    simp [listEvalMap, map_add, map_mul, ih]

/-- Check whether every entry in a coefficient list is zero. -/
def listAllZero {R : Type*} [Zero R] [DecidableEq R] (as : List R) : Bool :=
  as.all (fun x => decide (x = 0))

/-- Computable polynomial equality test on coefficient lists (ignoring trailing zeros). -/
def listPolyEq {R : Type*} [Zero R] [Add R] [Neg R] [DecidableEq R] (as bs : List R) : Bool :=
  listAllZero (listSub as bs)

lemma toPoly_eq_zero_of_listAllZero {R : Type*} [Semiring R] [DecidableEq R]
    {as : List R} (h : listAllZero as = true) : toPoly as = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold listAllZero at h
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toPoly_cons, h.1, C_0, ih h.2, mul_zero, add_zero]

lemma toPoly_eq_of_listPolyEq {R : Type*} [CommRing R] [DecidableEq R]
    {as bs : List R} (h : listPolyEq as bs = true) : toPoly as = toPoly bs := by
  apply sub_eq_zero.mp
  rw [← toPoly_listSub]
  exact toPoly_eq_zero_of_listAllZero h

/-- Computable synthetic division of `toPoly cs` by `X - C r`. -/
def listDivXSubC {R : Type*} [Zero R] [Add R] [Mul R] (r : R) : List R → List R
  | [] => []
  | [_] => []
  | _ :: c' :: cs' => listEval (c' :: cs') r :: listDivXSubC r (c' :: cs')

lemma map_listDivXSubC {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (r : R) : ∀ cs : List R,
    (listDivXSubC r cs).map f = listDivXSubC (f r) (cs.map f)
  | [] => rfl
  | [_] => rfl
  | _ :: c' :: cs' => by
    simp only [List.map_cons, listDivXSubC, map_listEval, map_listDivXSubC f r (c' :: cs')]

lemma toPoly_eq_X_sub_C_mul_listDivXSubC_add {R : Type*} [CommRing R] (r : R) :
    ∀ cs : List R,
      toPoly cs = (X - C r) * toPoly (listDivXSubC r cs) + C (listEval cs r)
  | [] => by simp [listDivXSubC, listEval, listEvalMap]
  | [c₀] => by simp [listDivXSubC, listEval, listEvalMap]
  | c₀ :: c₁ :: cs' => by
    have ih := toPoly_eq_X_sub_C_mul_listDivXSubC_add r (c₁ :: cs')
    have hev : listEval (c₀ :: c₁ :: cs') r = c₀ + r * listEval (c₁ :: cs') r := rfl
    rw [toPoly_cons c₀ (c₁ :: cs'), ih, listDivXSubC, toPoly_cons, hev, C_add, C_mul]
    ring

lemma eq_zero_of_X_sub_C_mul_eq_zero {R : Type*} [CommRing R] (r : R) {D : R[X]}
    (h : (X - C r) * D = 0) : D = 0 := by
  by_contra hD
  have hlc : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD
  have hc := congrArg (fun P : R[X] => P.coeff (D.natDegree + 1)) h
  simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero] at hc
  have hgt : D.coeff (D.natDegree + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self D.natDegree)
  rw [hgt, mul_zero, sub_zero] at hc
  exact hlc hc

lemma toPoly_divByMonic_X_sub_C {R : Type*} [CommRing R] (r : R) (cs : List R) :
    (toPoly cs) /ₘ (X - C r) = toPoly (listDivXSubC r cs) := by
  have h1 : toPoly cs = (X - C r) * ((toPoly cs) /ₘ (X - C r)) + C ((toPoly cs).eval r) := by
    have hm := (Polynomial.modByMonic_add_div (toPoly cs) (X - C r)).symm
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hm
    simpa [add_comm] using hm
  have h2 := toPoly_eq_X_sub_C_mul_listDivXSubC_add r cs
  rw [eval_toPoly] at h1
  have hdiff : (X - C r) * ((toPoly cs) /ₘ (X - C r) - toPoly (listDivXSubC r cs)) = 0 := by
    linear_combination h1.symm.trans h2
  exact sub_eq_zero.mp (eq_zero_of_X_sub_C_mul_eq_zero r hdiff)

lemma listDivXSubC_append_one {R : Type*} [CommSemiring R] (r : R) :
    ∀ (c₀ : R) (tail : List R),
      ∃ qTail : List R,
        listDivXSubC r (c₀ :: (tail ++ [1])) = qTail ++ [1] ∧ qTail.length = tail.length
  | c₀, [] => ⟨[], by simp [listDivXSubC, listEval, listEvalMap]⟩
  | c₀, c₁ :: tail' => by
    rcases listDivXSubC_append_one r c₁ tail' with ⟨qTail', hq, hlen⟩
    refine ⟨listEval ((c₁ :: tail') ++ [1]) r :: qTail', ?_, by simp [hlen]⟩
    simp only [List.cons_append] at hq ⊢
    rw [listDivXSubC, hq]

lemma toPoly_append_one_natDegree {R : Type*} [Semiring R] [Nontrivial R] (tail : List R) :
    (toPoly (tail ++ [1])).natDegree = tail.length := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_toPoly, List.getD_eq_getElem?_getD]
    have hlen : (tail ++ [(1 : R)]).length = tail.length + 1 := by simp
    have hge : (tail ++ [(1 : R)]).length ≤ N := by omega
    rw [List.getElem?_eq_none hge]
    rfl
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_toPoly, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (le_refl tail.length)]
    simp

lemma toPoly_append_one_monic {R : Type*} [Semiring R] [Nontrivial R] (tail : List R) :
    (toPoly (tail ++ [1])).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, toPoly_append_one_natDegree, coeff_toPoly,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl tail.length)]
  simp

/-! ## Section 2: Computable Monic Modular Reduction and Exponentiation -/

lemma toPoly_take_add_drop {R : Type*} [CommSemiring R] (d : ℕ) (xs : List R) :
    toPoly xs = toPoly (xs.take d) + X ^ d * toPoly (xs.drop d) := by
  induction d generalizing xs with
  | zero => simp
  | succ d ih =>
    cases xs with
    | nil => simp
    | cons c cs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, toPoly_cons, ih cs, pow_succ]
      ring

lemma toPoly_append_one_eq {R : Type*} [CommSemiring R] (qTail : List R) :
    toPoly (qTail ++ [1]) = toPoly qTail + X ^ qTail.length := by
  have h := toPoly_take_add_drop qTail.length (qTail ++ [(1 : R)])
  simp at h
  simpa using h

/-- Single Horner step `(c + X * acc) mod (qTail ++ [1])`. -/
def listStepMod {R : Type*} [Zero R] [Add R] [Neg R] [Mul R]
    (c : R) (acc qTail : List R) : List R :=
  let xs := c :: acc
  let d := qTail.length
  match xs.drop d with
  | [top] => listSub (xs.take d) (listScale top qTail)
  | _ => xs

lemma toPoly_listStepMod {R : Type*} [CommRing R] (c : R) (acc qTail : List R) :
    ∃ k : R[X], C c + X * toPoly acc =
      k * toPoly (qTail ++ [1]) + toPoly (listStepMod c acc qTail) := by
  unfold listStepMod
  dsimp only
  generalize hd : (c :: acc).drop qTail.length = hi
  cases hi with
  | nil =>
    exact ⟨0, by simp⟩
  | cons top rest =>
    cases rest with
    | nil =>
      refine ⟨C top, ?_⟩
      have hsplit := toPoly_take_add_drop qTail.length (c :: acc)
      rw [hd] at hsplit
      simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero] at hsplit
      simp only [hsplit, toPoly_append_one_eq, toPoly_listSub, toPoly_listScale]
      ring
    | cons _ _ =>
      exact ⟨0, by simp⟩

/-- Computable remainder of `as` modulo the monic polynomial `toPoly (qTail ++ [1])`. -/
def listModMonic {R : Type*} [Zero R] [Add R] [Neg R] [Mul R]
    (as qTail : List R) : List R :=
  match as with
  | [] => []
  | c :: cs => listStepMod c (listModMonic cs qTail) qTail

lemma dvd_sub_toPoly_listModMonic {R : Type*} [CommRing R] (as qTail : List R) :
    toPoly (qTail ++ [1]) ∣ (toPoly as - toPoly (listModMonic as qTail)) := by
  induction as with
  | nil => simp [listModMonic]
  | cons c cs ih =>
    rcases ih with ⟨k₁, hk₁⟩
    rcases toPoly_listStepMod c (listModMonic cs qTail) qTail with ⟨k₂, hk₂⟩
    refine ⟨X * k₁ + k₂, ?_⟩
    have hcs : toPoly cs = toPoly (qTail ++ [1]) * k₁ + toPoly (listModMonic cs qTail) := by
      linear_combination hk₁
    simp only [listModMonic, toPoly_cons]
    calc C c + X * toPoly cs - toPoly (listStepMod c (listModMonic cs qTail) qTail)
        = X * (toPoly (qTail ++ [1]) * k₁) +
            (C c + X * toPoly (listModMonic cs qTail) -
              toPoly (listStepMod c (listModMonic cs qTail) qTail)) := by
          rw [hcs]; ring
      _ = toPoly (qTail ++ [1]) * (X * k₁ + k₂) := by
          rw [hk₂]; ring

/-- Computable modular product `(as * bs) mod (qTail ++ [1])`. -/
def listMulModMonic {R : Type*} [Zero R] [Add R] [Neg R] [Mul R]
    (as bs qTail : List R) : List R :=
  listModMonic (listMul as bs) qTail

lemma dvd_mul_sub_listMulModMonic {R : Type*} [CommRing R] (as bs qTail : List R) :
    toPoly (qTail ++ [1]) ∣
      (toPoly as * toPoly bs - toPoly (listMulModMonic as bs qTail)) := by
  rw [← toPoly_listMul]
  exact dvd_sub_toPoly_listModMonic (listMul as bs) qTail

/-- Structural-recursion binary modular exponentiation helper (`fuel ≥ e`, `O(log e)` steps). -/
def listPowModMonicAux {R : Type*} [Zero R] [One R] [Add R] [Neg R] [Mul R]
    (base qTail : List R) : ℕ → ℕ → List R
  | 0, _ => listModMonic [1] qTail
  | _ + 1, 0 => listModMonic [1] qTail
  | fuel + 1, m + 1 =>
    let half := listPowModMonicAux base qTail fuel ((m + 1) / 2)
    let sq := listMulModMonic half half qTail
    if (m + 1) % 2 = 0 then sq else listMulModMonic sq base qTail

/-- Computable binary modular exponentiation `base ^ e mod (qTail ++ [1])` (structural recursion,
kernel-reducible under `rfl` / `decide`). -/
def listPowModMonic {R : Type*} [Zero R] [One R] [Add R] [Neg R] [Mul R]
    (base qTail : List R) (e : ℕ) : List R :=
  listPowModMonicAux base qTail e e

lemma dvd_pow_sub_listPowModMonicAux {R : Type*} [CommRing R]
    (base qTail : List R) :
    ∀ (fuel e : ℕ), e ≤ fuel →
      toPoly (qTail ++ [1]) ∣
        ((toPoly base) ^ e - toPoly (listPowModMonicAux base qTail fuel e))
  | 0, e, he => by
    have he0 : e = 0 := Nat.eq_zero_of_le_zero he
    subst he0
    rw [listPowModMonicAux, pow_zero]
    have h1 : (1 : R[X]) = toPoly ([1] : List R) := by simp
    rw [h1]
    exact dvd_sub_toPoly_listModMonic [1] qTail
  | fuel + 1, 0, _ => by
    rw [listPowModMonicAux, pow_zero]
    have h1 : (1 : R[X]) = toPoly ([1] : List R) := by simp
    rw [h1]
    exact dvd_sub_toPoly_listModMonic [1] qTail
  | fuel + 1, m + 1, he => by
    set n := m + 1
    have hle : n / 2 ≤ fuel := by omega
    have ih_half : toPoly (qTail ++ [1]) ∣
        ((toPoly base) ^ (n / 2) - toPoly (listPowModMonicAux base qTail fuel (n / 2))) :=
      dvd_pow_sub_listPowModMonicAux base qTail fuel (n / 2) hle
    set Q := toPoly (qTail ++ [1])
    set H := toPoly (listPowModMonicAux base qTail fuel (n / 2))
    set SQ := toPoly (listMulModMonic (listPowModMonicAux base qTail fuel (n / 2))
      (listPowModMonicAux base qTail fuel (n / 2)) qTail)
    have hdvd_sq1 : Q ∣ ((toPoly base) ^ (n / 2) * (toPoly base) ^ (n / 2) - H * H) := by
      have hfac : (toPoly base) ^ (n / 2) * (toPoly base) ^ (n / 2) - H * H =
          ((toPoly base) ^ (n / 2) - H) * ((toPoly base) ^ (n / 2) + H) := by ring
      rw [hfac]
      exact dvd_mul_of_dvd_left ih_half _
    have hdvd_sq2 : Q ∣ (H * H - SQ) :=
      dvd_mul_sub_listMulModMonic _ _ qTail
    have hdvd_sq : Q ∣ ((toPoly base) ^ (2 * (n / 2)) - SQ) := by
      have hpow : (toPoly base) ^ (2 * (n / 2)) =
          (toPoly base) ^ (n / 2) * (toPoly base) ^ (n / 2) := by
        rw [two_mul, pow_add]
      rw [hpow]
      have hsum : (toPoly base) ^ (n / 2) * (toPoly base) ^ (n / 2) - SQ =
          ((toPoly base) ^ (n / 2) * (toPoly base) ^ (n / 2) - H * H) + (H * H - SQ) := by
        ring
      rw [hsum]
      exact dvd_add hdvd_sq1 hdvd_sq2
    rw [listPowModMonicAux]
    by_cases hpar : (m + 1) % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have heq : n = 2 * (n / 2) := by omega
      simpa only [← heq] using hdvd_sq
    · simp only [hpar, ↓reduceIte]
      have heq : m + 1 = 2 * (n / 2) + 1 := by omega
      have hdvd_step1 : Q ∣ ((toPoly base) ^ (2 * (n / 2)) * toPoly base - SQ * toPoly base) := by
        rw [← sub_mul]
        exact dvd_mul_of_dvd_left hdvd_sq _
      have hdvd_step2 : Q ∣ (SQ * toPoly base -
          toPoly (listMulModMonic
            (listMulModMonic (listPowModMonicAux base qTail fuel (n / 2))
              (listPowModMonicAux base qTail fuel (n / 2)) qTail) base qTail)) :=
        dvd_mul_sub_listMulModMonic _ _ qTail
      have htot := dvd_add hdvd_step1 hdvd_step2
      rw [sub_add_sub_cancel, ← pow_succ, ← heq] at htot
      exact htot

lemma dvd_pow_sub_listPowModMonic {R : Type*} [CommRing R]
    (base qTail : List R) (e : ℕ) :
    toPoly (qTail ++ [1]) ∣
      ((toPoly base) ^ e - toPoly (listPowModMonic base qTail e)) :=
  dvd_pow_sub_listPowModMonicAux base qTail e e (le_refl e)

/-- Iterated Frobenius power `X ^ (p ^ k) mod (qTail ++ [1])` computed in `k` `p`-th power steps. -/
def listFrobPowModMonic {R : Type*} [Zero R] [One R] [Add R] [Neg R] [Mul R]
    (p : ℕ) (qTail : List R) : ℕ → List R
  | 0 => [0, 1]
  | k + 1 => listPowModMonic (listFrobPowModMonic p qTail k) qTail p

lemma dvd_X_pow_sub_listFrobPowModMonic {R : Type*} [CommRing R]
    (p : ℕ) (qTail : List R) (k : ℕ) :
    toPoly (qTail ++ [1]) ∣
      ((X : R[X]) ^ (p ^ k) - toPoly (listFrobPowModMonic p qTail k)) := by
  induction k with
  | zero =>
    have hX : toPoly ([0, 1] : List R) = (X : R[X]) := by simp
    simp [listFrobPowModMonic, hX]
  | succ k ih =>
    set Q := toPoly (qTail ++ [1])
    set fk := toPoly (listFrobPowModMonic p qTail k)
    have h1 : Q ∣ (((X : R[X]) ^ (p ^ k)) ^ p - fk ^ p) :=
      dvd_trans ih (sub_dvd_pow_sub_pow _ _ p)
    have h2 : Q ∣ (fk ^ p - toPoly (listPowModMonic (listFrobPowModMonic p qTail k) qTail p)) :=
      dvd_pow_sub_listPowModMonic _ qTail p
    have hsum := dvd_add h1 h2
    rw [sub_add_sub_cancel, ← pow_mul, ← pow_succ] at hsum
    exact hsum

/-! ## Section 3: Rabin's Prime-Power Irreducibility Criterion over `ZMod p` -/

lemma nat_dvd_of_pow_sub_one_dvd {p d n : ℕ} (hp : 1 < p) (hd : 0 < d)
    (h : p ^ d - 1 ∣ p ^ n - 1) : d ∣ n := by
  set q := n / d
  set r := n % d
  have hdiv : d * q + r = n := Nat.div_add_mod n d
  have h1d : 1 ≤ p ^ d := Nat.one_le_pow d p (by omega)
  have h1n : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
  have h1r : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  have hz_dvd : ((p : ℤ) ^ d - 1) ∣ ((p : ℤ) ^ n - 1) := by
    have hcast : ((p ^ d - 1 : ℕ) : ℤ) ∣ ((p ^ n - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
    rwa [Int.ofNat_sub h1d, Int.ofNat_sub h1n, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hcast
  have hz_dq : ((p : ℤ) ^ d - 1) ∣ ((p : ℤ) ^ (d * q) - 1) := by
    have hsub := sub_dvd_pow_sub_pow ((p : ℤ) ^ d) 1 q
    simpa [← pow_mul] using hsub
  have hz_split : (p : ℤ) ^ n - 1 =
      (p : ℤ) ^ r * ((p : ℤ) ^ (d * q) - 1) + ((p : ℤ) ^ r - 1) := by
    rw [← hdiv, pow_add]
    ring
  have hz_r : ((p : ℤ) ^ d - 1) ∣ ((p : ℤ) ^ r - 1) := by
    rw [hz_split] at hz_dvd
    exact (dvd_add_right (dvd_mul_of_dvd_right hz_dq _)).mp hz_dvd
  have hnat_r : p ^ d - 1 ∣ p ^ r - 1 := by
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub h1d, Int.ofNat_sub h1r,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
    exact hz_r
  have hr_lt : r < d := Nat.mod_lt n hd
  have hpow_lt : p ^ r < p ^ d := Nat.pow_lt_pow_right hp hr_lt
  have hsub_lt : p ^ r - 1 < p ^ d - 1 := by omega
  have hzero : p ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hnat_r hsub_lt
  have hpr1 : p ^ r = 1 := by omega
  have hr0 : r = 0 := by
    by_contra hne
    have hgt : p ^ 1 ≤ p ^ r := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hne)
    rw [pow_one] at hgt
    omega
  exact Nat.dvd_of_mod_eq_zero hr0

lemma frob_iter_fix {F : Type*} [CommSemiring F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {x : F} {d : ℕ} (hx : x ^ (p ^ d) = x) (s : ℕ) :
    x ^ (p ^ (d * s)) = x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

lemma frob_fix_all_adjoinRoot {p : ℕ} [Fact (Nat.Prime p)]
    (P : (ZMod p)[X]) [Fact (Irreducible P)] {m : ℕ}
    (hroot : (AdjoinRoot.root P) ^ (p ^ m) = AdjoinRoot.root P)
    (x : AdjoinRoot P) : x ^ (p ^ m) = x := by
  have : CharP (AdjoinRoot P) p :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod p) (AdjoinRoot P))) p
  refine AdjoinRoot.induction_on P x (fun f => ?_)
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [map_add, add_pow_char_pow _ _ p m, ihf, ihg]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      mul_pow]
    have ha : (AdjoinRoot.of P a) ^ (p ^ m) = AdjoinRoot.of P a := by
      rw [← map_pow]
      congr 1
      have h1 : a ^ (p ^ 1) = a := by
        rw [pow_one]
        simp
      simpa only [one_mul] using frob_iter_fix p h1 m
    have hrt : ((AdjoinRoot.root P) ^ k) ^ (p ^ m) = (AdjoinRoot.root P) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, hroot]
    rw [ha, hrt]

/-- **Rabin's Prime-Power Irreducibility Criterion over `ZMod p`**:
If `Q : (ZMod p)[X]` is monic of prime-power degree `n = q ^ k` (`q` prime, `k ≥ 1`), divides
`X ^ (p ^ n) - X`, and satisfies a Bézout coprimality identity with `X ^ (p ^ (n / q)) - X`, then
`Q` is irreducible in `(ZMod p)[X]`. -/
theorem irreducible_of_rabin_prime_pow {p : ℕ} [hp : Fact (Nat.Prime p)]
    {Q : (ZMod p)[X]} (hQ_monic : Q.Monic)
    {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) (hdeg : Q.natDegree = q ^ k)
    (hdvd_top : Q ∣ ((X : (ZMod p)[X]) ^ (p ^ (q ^ k)) - X))
    (hcoprime_sub : ∃ u v : (ZMod p)[X],
      u * ((X : (ZMod p)[X]) ^ (p ^ (q ^ (k - 1))) - X) + v * Q = 1) :
    Irreducible Q := by
  have hn_pos : 0 < q ^ k := Nat.pos_of_ne_zero (pow_ne_zero k hq.ne_zero)
  have hQ_ne_zero : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_not_unit : ¬IsUnit Q := by
    intro hu
    have hd0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨P, hP_irr, hPQ⟩ := WfDvdMonoid.exists_irreducible_factor hQ_not_unit hQ_ne_zero
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  let pb := AdjoinRoot.powerBasis hP_irr.ne_zero
  have : FiniteDimensional (ZMod p) (AdjoinRoot P) := pb.finite
  let ftypeP : Fintype (AdjoinRoot P) := Module.fintypeOfFintype pb.basis
  have : Fintype (AdjoinRoot P) := ftypeP
  set d := P.natDegree
  have hd_pos : 0 < d := Irreducible.natDegree_pos hP_irr
  have hcard : Fintype.card (AdjoinRoot P) = p ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot P), ZMod.card, pb.finrank]
    rfl
  have hroot_top : (AdjoinRoot.root P) ^ (p ^ (q ^ k)) = AdjoinRoot.root P := by
    have hPdvd : P ∣ ((X : (ZMod p)[X]) ^ (p ^ (q ^ k)) - X) := dvd_trans hPQ hdvd_top
    have hmk0 : AdjoinRoot.mk P ((X : (ZMod p)[X]) ^ (p ^ (q ^ k)) - X) = 0 :=
      (AdjoinRoot.mk_eq_zero).mpr hPdvd
    simp only [map_sub, map_pow, AdjoinRoot.mk_X] at hmk0
    exact sub_eq_zero.mp hmk0
  have hall_top : ∀ x : AdjoinRoot P, x ^ (p ^ (q ^ k)) = x :=
    frob_fix_all_adjoinRoot P hroot_top
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := (AdjoinRoot P)ˣ)
  have hord_g : orderOf g = p ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg_gen, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  have hg_pow : g ^ (p ^ (q ^ k) - 1) = 1 := by
    have h1 : 1 ≤ p ^ (q ^ k) := Nat.one_le_pow _ p hp.out.pos
    apply Units.ext
    have hval := hall_top (g : AdjoinRoot P)
    have hmul : ((g ^ (p ^ (q ^ k) - 1) : (AdjoinRoot P)ˣ) : AdjoinRoot P) * (g : AdjoinRoot P) =
        1 * (g : AdjoinRoot P) := by
      rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel h1, hval, one_mul]
    exact mul_right_cancel₀ g.ne_zero hmul
  have hdvd_pow : p ^ d - 1 ∣ p ^ (q ^ k) - 1 := by
    rw [← hord_g]
    exact orderOf_dvd_of_pow_eq_one hg_pow
  have hd_dvd_qk : d ∣ q ^ k :=
    nat_dvd_of_pow_sub_one_dvd hp.out.one_lt hd_pos hdvd_pow
  rcases (Nat.dvd_prime_pow hq).mp hd_dvd_qk with ⟨j, hj_le, hdj⟩
  by_cases hjk : j = k
  · subst hjk
    rcases hPQ with ⟨C_fac, hQC⟩
    have hC_ne : C_fac ≠ 0 := right_ne_zero_of_mul (hQC ▸ hQ_ne_zero)
    have hdeg_sum : Q.natDegree = P.natDegree + C_fac.natDegree := by
      rw [hQC, Polynomial.natDegree_mul hP_irr.ne_zero hC_ne]
    have hC_deg0 : C_fac.natDegree = 0 := by omega
    have hC_eq : C_fac = C (C_fac.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hC_deg0
    have hc0_ne : C_fac.coeff 0 ≠ 0 := by
      intro h0
      apply hC_ne
      rw [hC_eq, h0, C_0]
    have hC_unit : IsUnit C_fac := by
      rw [hC_eq]
      exact IsUnit.map C (Ne.isUnit hc0_ne)
    exact Associated.irreducible ⟨hC_unit.unit, hQC.symm⟩ hP_irr
  · exfalso
    have hj_le_pred : j ≤ k - 1 := by omega
    have hqj_dvd : q ^ j ∣ q ^ (k - 1) := pow_dvd_pow q hj_le_pred
    rcases hqj_dvd with ⟨s, hs⟩
    have hroot_d : (AdjoinRoot.root P) ^ (p ^ (q ^ j)) = AdjoinRoot.root P := by
      have hfc := FiniteField.pow_card (AdjoinRoot.root P)
      rwa [hcard, hdj] at hfc
    have : CharP (AdjoinRoot P) p :=
      charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod p) (AdjoinRoot P))) p
    have hroot_sub : (AdjoinRoot.root P) ^ (p ^ (q ^ (k - 1))) = AdjoinRoot.root P := by
      rw [hs]
      exact frob_iter_fix p hroot_d s
    rcases hcoprime_sub with ⟨u, v, huv⟩
    have hmk_uv := congrArg (AdjoinRoot.mk P) huv
    have hmk_Q : AdjoinRoot.mk P Q = 0 := (AdjoinRoot.mk_eq_zero).mpr hPQ
    simp only [map_add, map_mul, map_sub, map_pow, map_one, AdjoinRoot.mk_X,
      hroot_sub, sub_self, mul_zero, hmk_Q, add_zero] at hmk_uv
    exact (zero_ne_one' (AdjoinRoot P)) hmk_uv

/-- Computable list wrapper for `irreducible_of_rabin_prime_pow`: verifies both conditions purely
on `List (ZMod p)` (ignoring trailing zeros via `listPolyEq`). -/
theorem irreducible_toPoly_of_rabin_list {p : ℕ} [Fact (Nat.Prime p)]
    (qTail uList vList : List (ZMod p))
    {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) (hlen : qTail.length = q ^ k)
    (htop : listPolyEq (listFrobPowModMonic p qTail (q ^ k)) [0, 1] = true)
    (hbez : listPolyEq
      (listAdd (listMul uList (listSub (listFrobPowModMonic p qTail (q ^ (k - 1))) [0, 1]))
        (listMul vList (qTail ++ [1]))) [1] = true) :
    Irreducible (toPoly (qTail ++ [1])) := by
  have hmonic : (toPoly (qTail ++ [1])).Monic := toPoly_append_one_monic qTail
  have hdeg : (toPoly (qTail ++ [1])).natDegree = q ^ k := by
    rw [toPoly_append_one_natDegree, hlen]
  have hdvd_top : toPoly (qTail ++ [1]) ∣ ((X : (ZMod p)[X]) ^ (p ^ (q ^ k)) - X) := by
    have h := dvd_X_pow_sub_listFrobPowModMonic p qTail (q ^ k)
    have htop_poly := toPoly_eq_of_listPolyEq htop
    rw [htop_poly] at h
    have hX : toPoly ([0, 1] : List (ZMod p)) = X := by simp
    rwa [hX] at h
  have hcop : ∃ u v : (ZMod p)[X],
      u * ((X : (ZMod p)[X]) ^ (p ^ (q ^ (k - 1))) - X) + v * toPoly (qTail ++ [1]) = 1 := by
    rcases dvd_X_pow_sub_listFrobPowModMonic p qTail (q ^ (k - 1)) with ⟨w, hw⟩
    set R_sub := toPoly (listFrobPowModMonic p qTail (q ^ (k - 1)))
    have hbez_poly := toPoly_eq_of_listPolyEq hbez
    simp only [toPoly_listAdd, toPoly_listMul, toPoly_listSub, toPoly_cons, toPoly_nil,
      C_0, C_1, mul_zero, add_zero, mul_one, zero_add] at hbez_poly
    refine ⟨toPoly uList, toPoly vList - toPoly uList * w, ?_⟩
    have hshift : (X : (ZMod p)[X]) ^ (p ^ (q ^ (k - 1))) =
        toPoly (qTail ++ [1]) * w + R_sub := by
      linear_combination hw
    rw [hshift]
    linear_combination hbez_poly
  exact irreducible_of_rabin_prime_pow hmonic hq hk hdeg hdvd_top hcop

/-- Verify a step-by-step chain `[F₁, F₂, …, Fₘ]` of `p`-th Frobenius powers modulo
`toPoly (qTail ++ [1])` without deep thunk nesting. -/
def checkFrobSteps {R : Type*} [Zero R] [One R] [Add R] [Neg R] [Mul R] [DecidableEq R]
    (p : ℕ) (qTail : List R) : List R → List (List R) → Bool
  | _, [] => true
  | prev, cur :: rest =>
    listPolyEq (listPowModMonic prev qTail p) cur && checkFrobSteps p qTail cur rest

lemma checkFrobSteps_take {R : Type*} [Zero R] [One R] [Add R] [Neg R] [Mul R] [DecidableEq R]
    (p : ℕ) (qTail : List R) :
    ∀ (m : ℕ) (prev : List R) (chain : List (List R)),
      checkFrobSteps p qTail prev chain = true →
      checkFrobSteps p qTail prev (chain.take m) = true
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | m + 1, prev, cur :: rest, h => by
    simp only [List.take_succ_cons, checkFrobSteps, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkFrobSteps_take p qTail m cur rest h.2⟩

lemma dvd_pow_sub_of_checkFrobSteps {R : Type*} [CommRing R] [DecidableEq R]
    (p : ℕ) (qTail : List R) :
    ∀ (prev last : List R) (chain : List (List R)),
      checkFrobSteps p qTail prev chain = true →
      chain.getLastD prev = last →
      toPoly (qTail ++ [1]) ∣ ((toPoly prev) ^ (p ^ chain.length) - toPoly last)
  | prev, last, [], _, hlast => by
    subst hlast
    simp
  | prev, last, cur :: rest, hchk, hlast => by
    simp only [checkFrobSteps, Bool.and_eq_true] at hchk
    have hstep_eq : toPoly (listPowModMonic prev qTail p) = toPoly cur :=
      toPoly_eq_of_listPolyEq hchk.1
    have h1 : toPoly (qTail ++ [1]) ∣ ((toPoly prev) ^ p - toPoly cur) := by
      rw [← hstep_eq]
      exact dvd_pow_sub_listPowModMonic prev qTail p
    have hlast' : rest.getLastD cur = last := by
      cases rest <;> exact hlast
    have ih := dvd_pow_sub_of_checkFrobSteps p qTail cur last rest hchk.2 hlast'
    have h2 : toPoly (qTail ++ [1]) ∣
        (((toPoly prev) ^ p) ^ (p ^ rest.length) - (toPoly cur) ^ (p ^ rest.length)) :=
      dvd_trans h1 (sub_dvd_pow_sub_pow _ _ (p ^ rest.length))
    have hsum := dvd_add h2 ih
    rw [sub_add_sub_cancel, ← pow_mul, ← pow_succ'] at hsum
    simpa [List.length_cons] using hsum

/-- Fast chain-certified Rabin prime-power irreducibility theorem over `ZMod p`: takes the
explicit `q ^ k` intermediate Frobenius remainders `chain = [F₁, …, F_{q^k}]` so each step performs
only one `p`-th modular power on a concrete literal list (`O(q^k · p)` total operations in the
kernel). -/
theorem irreducible_toPoly_of_rabin_chain {p : ℕ} [Fact (Nat.Prime p)]
    (qTail : List (ZMod p)) (chain : List (List (ZMod p))) (uList vList : List (ZMod p))
    {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k)
    (hlen : qTail.length = q ^ k) (hchain_len : chain.length = q ^ k)
    (hsteps : checkFrobSteps p qTail [0, 1] chain = true)
    (hlast : listPolyEq (chain.getLastD [0, 1]) [0, 1] = true)
    (hbez : listPolyEq
      (listAdd (listMul uList (listSub ((chain.take (q ^ (k - 1))).getLastD [0, 1]) [0, 1]))
        (listMul vList (qTail ++ [1]))) [1] = true) :
    Irreducible (toPoly (qTail ++ [1])) := by
  have hmonic : (toPoly (qTail ++ [1])).Monic := toPoly_append_one_monic qTail
  have hdeg : (toPoly (qTail ++ [1])).natDegree = q ^ k := by
    rw [toPoly_append_one_natDegree, hlen]
  have hX : toPoly ([0, 1] : List (ZMod p)) = X := by simp
  have hdvd_top : toPoly (qTail ++ [1]) ∣ ((X : (ZMod p)[X]) ^ (p ^ (q ^ k)) - X) := by
    have hd := dvd_pow_sub_of_checkFrobSteps p qTail [0, 1] (chain.getLastD [0, 1]) chain hsteps rfl
    rw [hchain_len, hX, toPoly_eq_of_listPolyEq hlast, hX] at hd
    exact hd
  have hle_sub : q ^ (k - 1) ≤ chain.length := by
    rw [hchain_len]
    exact Nat.pow_le_pow_right hq.pos (Nat.sub_le k 1)
  have htake_len : (chain.take (q ^ (k - 1))).length = q ^ (k - 1) :=
    List.length_take_of_le hle_sub
  have hcop : ∃ u v : (ZMod p)[X],
      u * ((X : (ZMod p)[X]) ^ (p ^ (q ^ (k - 1))) - X) + v * toPoly (qTail ++ [1]) = 1 := by
    set fSub := (chain.take (q ^ (k - 1))).getLastD [0, 1]
    have hd_sub := dvd_pow_sub_of_checkFrobSteps p qTail [0, 1] fSub
      (chain.take (q ^ (k - 1))) (checkFrobSteps_take p qTail (q ^ (k - 1)) [0, 1] chain hsteps) rfl
    rw [htake_len, hX] at hd_sub
    rcases hd_sub with ⟨w, hw⟩
    have hbez_poly := toPoly_eq_of_listPolyEq hbez
    simp only [toPoly_listAdd, toPoly_listMul, toPoly_listSub, toPoly_cons, toPoly_nil,
      C_0, C_1, mul_zero, add_zero, mul_one, zero_add] at hbez_poly
    refine ⟨toPoly uList, toPoly vList - toPoly uList * w, ?_⟩
    have hshift : (X : (ZMod p)[X]) ^ (p ^ (q ^ (k - 1))) =
        toPoly (qTail ++ [1]) * w + toPoly fSub := by
      linear_combination hw
    rw [hshift]
    linear_combination hbez_poly
  exact irreducible_of_rabin_prime_pow hmonic hq hk hdeg hdvd_top hcop

/-! ## Section 4: Coprime-Degree Irreducibility Preservation -/

/-- If `g : K[X]` is monic irreducible of degree `d₁` over a field `K`, and `E / K` is a finite
extension field of degree `d₂ = Module.finrank K E` with `Nat.Coprime d₁ d₂`, then
`g.map (algebraMap K E)` remains irreducible over `E`. -/
theorem irreducible_map_of_coprime_finrank
    {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    {g : K[X]} (hg_monic : g.Monic) (hg_irr : Irreducible g)
    (hcop : Nat.Coprime g.natDegree (Module.finrank K E)) :
    Irreducible (g.map (algebraMap K E)) := by
  set gE := g.map (algebraMap K E)
  have hgE_monic : gE.Monic := hg_monic.map (algebraMap K E)
  have hgE_ne : gE ≠ 0 := hgE_monic.ne_zero
  have hg_pos : 0 < g.natDegree := Irreducible.natDegree_pos hg_irr
  have hgE_deg : gE.natDegree = g.natDegree := hg_monic.natDegree_map (algebraMap K E)
  have hgE_not_unit : ¬IsUnit gE := by
    intro hu
    have h0 : gE.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨P, hP_irr, hPgE⟩ := WfDvdMonoid.exists_irreducible_factor hgE_not_unit hgE_ne
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  let pbP := AdjoinRoot.powerBasis hP_irr.ne_zero
  have : FiniteDimensional E (AdjoinRoot P) := pbP.finite
  have : FiniteDimensional K (AdjoinRoot P) :=
    Module.Finite.trans E (AdjoinRoot P)
  set θ : AdjoinRoot P := AdjoinRoot.root P
  have haeval_g : aeval θ g = 0 := by
    have hmk0 : AdjoinRoot.mk P gE = 0 := (AdjoinRoot.mk_eq_zero).mpr hPgE
    have hmap : aeval θ g = AdjoinRoot.mk P gE := by
      rw [← Polynomial.aeval_map_algebraMap E θ g]
      exact AdjoinRoot.aeval_eq gE
    rwa [hmap]
  have hInt : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hmin : minpoly K θ = g :=
    (minpoly.eq_of_irreducible_of_monic hg_irr haeval_g hg_monic).symm
  have hfin_sub : Module.finrank K ↥(IntermediateField.adjoin K ({θ} : Set (AdjoinRoot P))) =
      g.natDegree := by
    rw [IntermediateField.adjoin.finrank hInt, hmin]
  have hdvd_tot : g.natDegree ∣ Module.finrank K (AdjoinRoot P) := by
    rw [← hfin_sub]
    exact ⟨Module.finrank ↥(IntermediateField.adjoin K ({θ} : Set (AdjoinRoot P))) (AdjoinRoot P),
      (Module.finrank_mul_finrank K
        ↥(IntermediateField.adjoin K ({θ} : Set (AdjoinRoot P))) (AdjoinRoot P)).symm⟩
  have htot_eq : Module.finrank K (AdjoinRoot P) = Module.finrank K E * P.natDegree := by
    rw [← Module.finrank_mul_finrank K E (AdjoinRoot P), pbP.finrank]
    rfl
  rw [htot_eq, mul_comm] at hdvd_tot
  have hdvd_P : g.natDegree ∣ P.natDegree := hcop.dvd_of_dvd_mul_right hdvd_tot
  rcases hPgE with ⟨C_fac, hgEC⟩
  have hC_ne : C_fac ≠ 0 := right_ne_zero_of_mul (hgEC ▸ hgE_ne)
  have hdeg_sum : gE.natDegree = P.natDegree + C_fac.natDegree := by
    rw [hgEC, Polynomial.natDegree_mul hP_irr.ne_zero hC_ne]
  have hP_pos : 0 < P.natDegree := Irreducible.natDegree_pos hP_irr
  have hP_le : P.natDegree ≤ g.natDegree := by omega
  have hg_le : g.natDegree ≤ P.natDegree := Nat.le_of_dvd hP_pos hdvd_P
  have hC_deg0 : C_fac.natDegree = 0 := by omega
  have hC_eq : C_fac = C (C_fac.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hC_deg0
  have hc0_ne : C_fac.coeff 0 ≠ 0 := by
    intro h0
    apply hC_ne
    rw [hC_eq, h0, C_0]
  have hC_unit : IsUnit C_fac := by
    rw [hC_eq]
    exact IsUnit.map C (Ne.isUnit hc0_ne)
  exact Associated.irreducible ⟨hC_unit.unit, hgEC.symm⟩ hP_irr

end TruthMines.Results.InverseGaloisOverQ
