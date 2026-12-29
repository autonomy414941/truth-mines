module

public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusKZVerifier
public import TruthMines.Results.LonelyRunnerCodimensionFour.F5KernelAndG2
public import TruthMines.Results.LonelyRunnerCodimensionThree.TopBandStabilization
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate

set_option autoImplicit false

/-!
# Linear Algebra, Unimodular Factoring, and Korkine–Zolotarev Ellipsoid Soundness

This module establishes the `Prop`-level mathematical foundations connecting the proof-term-free
pure-`Init` kernel verifier (`SixTorusKZVerifier.lean`) to real subtorus geometry on `(ℝ/ℤ)^6`:

1. **Biased-`Nat` & Primitive-Arithmetic Soundness (Section 1)**:
   Exactness of `intEq`, `intNonneg`, `intPos`, `intModNat`, `intToZB`, `intToMB`, `inZBSmall`,
   `inZBShift`, `biasAbs`, `mbAbs`, `biasMulAdd`, `biasDot{3,4,5}`, `mbMulAddZB`, `gcd{2..6}Opt`,
   `isqrtChecked`, and `sosBoundsOpt`.
2. **Fixed-Dimension Matrix & Determinant Bridges (Section 2)**:
   Equivalence between `Vec{2..6}`, `Mat{2..5}x{2..6}`, `det{2..5}`, `gram{3..5}`,
   `checkGramInv{3..5}`, and `checkSOS{3..5}` and Mathlib `Matrix` operations over `ℤ`.
3. **Unimodular Split & Block-Determinant `U'`-Only Active-Edge Theorem (Section 3)**:
   Every primitive `c ∈ ℤ^{m+1}` admits a unimodular split `(U₀, V₀, s₀)` satisfying
   `\det(U₀ G U₀ᵀ) = c ⬝ᵥ (adj *ᵥ c)`; any `U'` with `U' *ᵥ c = 0` and
   `\det(U' G U'ᵀ) = c ⬝ᵥ (adj *ᵥ c) > 0` factors unimodularly through `U₀`, producing `V'` with
   `U' * V' = 1` and `A = (A * V') * U'` whenever `A *ᵥ c = 0`.
4. **Inductive Dual Nearest-Plane Covering & Cauchy–Schwarz Ball Soundness (Section 4)**:
   Positive-definiteness of `adj`, Korkine–Zolotarev `3 / 4` successive-minimum lower bound,
   unified dual nearest-plane approximation (`κ_3 = 0`, `κ_4 = 1 / 3`, `κ_5 = 7 / 9`,
   `κ_6 = 37 / 27`), and soundness of `checkBall{3,4,5}`, `killedByBalls{3,4,5}`,
   `checkLiftedBall{4,5}`, and `checkLiftedRat3`.
5. **`𝔽_5` Projective-Line Admissibility, `π_c`, RREF, & Sublattice Soundness (Section 5)**:
   Base-`7` bijectivity of `validPerm6` and `p1Weight5`, `𝔽_5` quotient projection `piC{5,4,3}Mat`,
   `2 × 4` RREF non-emptiness (`noValidQ4Mod5`), and projective-line sublattice coverage
   (`validD2Lines` / `checkSublat4`, `validD3Lines` / `checkSublat3`).
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators Matrix
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree
open Module

/-! ### Section 1: Pure `Nat`/`Int` and Biased-`Nat` Verifier Bridges -/

lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl

lemma nat_ble_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := iff_of_eq Nat.ble_eq
lemma nat_ble_false_iff {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, nat_ble_iff]; omega
lemma nat_beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := iff_of_eq Nat.beq_eq
lemma nat_beq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, nat_beq_iff]

private lemma ite_bool_true {α : Type*} {c : Bool} (hc : c = true) (t e : α) :
    (if c = true then t else e) = t := by rw [hc]; rfl

private lemma ite_bool_false {α : Type*} {c : Bool} (hc : c = false) (t e : α) :
    (if c = true then t else e) = e := by rw [hc]; rfl

def zbToInt (x : Nat) : ℤ := (x : ℤ) - (ZB : ℤ)
def mbToInt (x : Nat) : ℤ := (x : ℤ) - (MB : ℤ)

@[simp] lemma zbToInt_ZB : zbToInt ZB = 0 := sub_self _
@[simp] lemma mbToInt_MB : mbToInt MB = 0 := sub_self _

lemma intEq_eq_true {a b : Int} : intEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intEq]

lemma intNonneg_eq_true {a : Int} : intNonneg a = true ↔ 0 ≤ a := by
  cases a with
  | ofNat n => simp [intNonneg]
  | negSucc n =>
    simp only [intNonneg, Bool.false_eq_true, false_iff]
    omega

lemma intPos_eq_true {a : Int} : intPos a = true ↔ 0 < a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [intPos]
    | succ k => simp [intPos]
  | negSucc n =>
    simp only [intPos, Bool.false_eq_true, false_iff]
    omega

lemma intModNat_lt (x : Int) {m : Nat} (hm : 0 < m) : intModNat x m < m := by
  cases x with
  | ofNat a =>
    change a % m < m
    exact Nat.mod_lt a hm
  | negSucc a =>
    change (if Nat.beq ((a + 1) % m) 0 = true then 0 else m - ((a + 1) % m)) < m
    have hlt : (a + 1) % m < m := Nat.mod_lt (a + 1) hm
    cases h0 : Nat.beq ((a + 1) % m) 0
    · rw [ite_bool_false rfl]
      have hne : (a + 1) % m ≠ 0 := nat_beq_false_iff.mp h0
      omega
    · rw [ite_bool_true rfl]; exact hm

lemma intModNat_eq_emod (x : Int) {m : Nat} (hm : 0 < m) :
    (intModNat x m : ℤ) = x % (m : ℤ) := by
  cases x with
  | ofNat a =>
    change ((a % m : ℕ) : ℤ) = (a : ℤ) % (m : ℤ)
    exact Int.natCast_emod a m
  | negSucc a =>
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hlt : (intModNat (Int.negSucc a) m : ℤ) < (m : ℤ) :=
      by exact_mod_cast intModNat_lt (Int.negSucc a) hm
    have hge : (0 : ℤ) ≤ (intModNat (Int.negSucc a) m : ℤ) := Nat.cast_nonneg _
    symm
    rw [Int.emod_eq_iff (ne_of_gt hmZ)]
    refine ⟨hge, hlt, ?_⟩
    set r := (a + 1) % m
    set q := (a + 1) / m
    have hdiv : m * q + r = a + 1 := Nat.div_add_mod (a + 1) m
    have hrl : r < m := Nat.mod_lt (a + 1) hm
    have hdef : intModNat (Int.negSucc a) m = (if Nat.beq r 0 = true then 0 else m - r) := rfl
    rw [hdef]
    have hns : Int.negSucc a = -((a : ℤ) + 1) := by omega
    rw [hns]
    cases hr0 : Nat.beq r 0
    · rw [ite_bool_false rfl]
      have hr_ne : r ≠ 0 := nat_beq_false_iff.mp hr0
      refine ⟨(q : ℤ) + 1, ?_⟩
      rw [Nat.cast_sub (by omega)]
      have hdivZ : (m : ℤ) * (q : ℤ) + (r : ℤ) = (a : ℤ) + 1 := by exact_mod_cast hdiv
      linarith
    · rw [ite_bool_true rfl]
      have hr_eq : r = 0 := nat_beq_iff.mp hr0
      refine ⟨(q : ℤ), ?_⟩
      have hdivZ : (m : ℤ) * (q : ℤ) = (a : ℤ) + 1 := by
        have : m * q = a + 1 := by omega
        exact_mod_cast this
      push_cast; linarith

lemma intModNat_cast_zmod5 (x : Int) :
    ((intModNat x 5 : ℕ) : ZMod 5) = (x : ZMod 5) := by
  rw [← Int.cast_natCast, intModNat_eq_emod x (by omega : 0 < 5)]
  simpa using (ZMod.intCast_mod x 5)

lemma inZBSmall_spec {x : Nat} (h : inZBSmall x = true) : |zbToInt x| ≤ 2048 := by
  have hlo : Nat.sub ZB 2048 = 51197952 := by decide +kernel
  have hhi : Nat.add ZB 2048 = 51202048 := by decide +kernel
  have hZB : ZB = 51200000 := rfl
  unfold inZBSmall at h
  rw [hlo, hhi, Bool.and_eq_true, nat_ble_iff, nat_ble_iff] at h
  unfold zbToInt
  rw [abs_le]
  omega

lemma inZBShift_spec {x : Nat} (h : inZBShift x = true) : |zbToInt x| ≤ 25000000 := by
  have hlo : Nat.sub ZB 25000000 = 26200000 := by decide +kernel
  have hhi : Nat.add ZB 25000000 = 76200000 := by decide +kernel
  have hZB : ZB = 51200000 := rfl
  unfold inZBShift at h
  rw [hlo, hhi, Bool.and_eq_true, nat_ble_iff, nat_ble_iff] at h
  unfold zbToInt
  rw [abs_le]
  omega

lemma intToZB_eq_some {x : Int} {n : Nat} (h : intToZB x = some n) :
    inZBSmall n = true ∧ zbToInt n = x := by
  have hlo : Nat.sub ZB 2048 = 51197952 := by decide +kernel
  have hhi : Nat.add ZB 2048 = 51202048 := by decide +kernel
  have hZB : ZB = 51200000 := rfl
  cases x with
  | ofNat a =>
    unfold intToZB at h; dsimp only at h
    cases ha : Nat.ble a 2048
    · rw [ite_bool_false ha] at h; cases h
    · rw [ite_bool_true ha] at h
      injection h with hn; subst hn
      have ha' : a ≤ 2048 := nat_ble_iff.mp ha
      constructor
      · unfold inZBSmall
        rw [hlo, hhi, Bool.and_eq_true, nat_ble_iff, nat_ble_iff, nat_add_eq]
        omega
      · unfold zbToInt; rw [nat_add_eq]; change ((ZB + a : ℕ) : ℤ) - (ZB : ℤ) = (a : ℤ); omega
  | negSucc a =>
    unfold intToZB at h; dsimp only at h
    cases ha : Nat.ble (Nat.add a 1) 2048
    · rw [ite_bool_false ha] at h; cases h
    · rw [ite_bool_true ha] at h
      injection h with hn; subst hn
      have ha' : a + 1 ≤ 2048 := by simpa [nat_add_eq] using nat_ble_iff.mp ha
      constructor
      · unfold inZBSmall
        rw [hlo, hhi, Bool.and_eq_true, nat_ble_iff, nat_ble_iff, nat_sub_eq, nat_add_eq]
        omega
      · unfold zbToInt; rw [nat_sub_eq, nat_add_eq]; omega

lemma intToMB_eq_some {x : Int} {n : Nat} (h : intToMB x = some n) :
    |mbToInt n| ≤ 10000000 ∧ mbToInt n = x := by
  have hMB : MB = 1000000000000 := rfl
  cases x with
  | ofNat a =>
    unfold intToMB at h; dsimp only at h
    cases ha : Nat.ble a 10000000
    · rw [ite_bool_false ha] at h; cases h
    · rw [ite_bool_true ha] at h
      injection h with hn; subst hn
      have ha' : a ≤ 10000000 := nat_ble_iff.mp ha
      have h1 : mbToInt (Nat.add MB a) = (a : ℤ) := by
        unfold mbToInt; rw [nat_add_eq]; omega
      rw [h1]
      exact ⟨by rw [abs_le]; omega, rfl⟩
  | negSucc a =>
    unfold intToMB at h; dsimp only at h
    cases ha : Nat.ble (Nat.add a 1) 10000000
    · rw [ite_bool_false ha] at h; cases h
    · rw [ite_bool_true ha] at h
      injection h with hn; subst hn
      have ha' : a + 1 ≤ 10000000 := by simpa [nat_add_eq] using nat_ble_iff.mp ha
      have h1 : mbToInt (Nat.sub MB (Nat.add a 1)) = Int.negSucc a := by
        unfold mbToInt; rw [nat_sub_eq, nat_add_eq]; omega
      rw [h1]
      exact ⟨by rw [abs_le]; omega, rfl⟩

lemma biasAbs_spec (xb : Nat) : (biasAbs xb : ℤ) = |zbToInt xb| := by
  unfold biasAbs zbToInt
  cases h : Nat.ble ZB xb
  · rw [ite_bool_false rfl, nat_sub_eq]
    have h' : xb < ZB := nat_ble_false_iff.mp h
    rw [abs_of_neg] <;> omega
  · rw [ite_bool_true rfl, nat_sub_eq]
    have h' : ZB ≤ xb := nat_ble_iff.mp h
    rw [abs_of_nonneg] <;> omega

lemma mbAbs_spec (xm : Nat) : (mbAbs xm : ℤ) = |mbToInt xm| := by
  unfold mbAbs mbToInt
  cases h : Nat.ble MB xm
  · rw [ite_bool_false rfl, nat_sub_eq]
    have h' : xm < MB := nat_ble_false_iff.mp h
    rw [abs_of_neg] <;> omega
  · rw [ite_bool_true rfl, nat_sub_eq]
    have h' : MB ≤ xm := nat_ble_iff.mp h
    rw [abs_of_nonneg] <;> omega

lemma biasMulAdd_spec (acc lb cb : Nat)
    (hacc : |zbToInt acc| ≤ 25000000)
    (hlb : |zbToInt lb| ≤ 2048)
    (hcb : |zbToInt cb| ≤ 2048) :
    zbToInt (biasMulAdd acc lb cb) = zbToInt acc + zbToInt lb * zbToInt cb ∧
      |zbToInt (biasMulAdd acc lb cb)| ≤ |zbToInt acc| + 2048 * 2048 := by
  unfold biasMulAdd
  dsimp only
  unfold zbToInt at *
  rw [abs_le] at hacc hlb hcb
  have hZB : ZB = 51200000 := rfl
  cases h1 : Nat.ble ZB lb <;> cases h2 : Nat.ble ZB cb
  · have h1' : lb < ZB := nat_ble_false_iff.mp h1
    have h2' : cb < ZB := nat_ble_false_iff.mp h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.and_self, Bool.or_true, nat_sub_eq, nat_mul_eq, nat_add_eq]
    have hprod : (ZB - lb) * (ZB - cb) ≤ 2048 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    have hcast : ((acc + (ZB - lb) * (ZB - cb) : ℕ) : ℤ) - (ZB : ℤ) =
        ((acc : ℤ) - ZB) + ((lb : ℤ) - ZB) * ((cb : ℤ) - ZB) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    refine ⟨hcast, ?_⟩
    rw [abs_le]
    have ha1 := le_abs_self ((acc : ℤ) - ZB)
    have ha2 := neg_le_abs ((acc : ℤ) - ZB)
    omega
  · have h1' : lb < ZB := nat_ble_false_iff.mp h1
    have h2' : ZB ≤ cb := nat_ble_iff.mp h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
      Bool.not_true, Bool.and_false, Bool.or_self, nat_sub_eq, nat_mul_eq]
    have hprod : (ZB - lb) * (cb - ZB) ≤ 2048 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    have hacc_ge : (ZB - lb) * (cb - ZB) ≤ acc := by omega
    have hcast : ((acc - (ZB - lb) * (cb - ZB) : ℕ) : ℤ) - (ZB : ℤ) =
        ((acc : ℤ) - ZB) + ((lb : ℤ) - ZB) * ((cb : ℤ) - ZB) := by
      rw [Nat.cast_sub hacc_ge, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub h2']; ring
    refine ⟨hcast, ?_⟩
    rw [abs_le]
    have ha1 := le_abs_self ((acc : ℤ) - ZB)
    have ha2 := neg_le_abs ((acc : ℤ) - ZB)
    omega
  · have h1' : ZB ≤ lb := nat_ble_iff.mp h1
    have h2' : cb < ZB := nat_ble_false_iff.mp h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.not_true,
      Bool.false_and, Bool.false_or, nat_sub_eq, nat_mul_eq]
    have hprod : (lb - ZB) * (ZB - cb) ≤ 2048 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    have hacc_ge : (lb - ZB) * (ZB - cb) ≤ acc := by omega
    have hcast : ((acc - (lb - ZB) * (ZB - cb) : ℕ) : ℤ) - (ZB : ℤ) =
        ((acc : ℤ) - ZB) + ((lb : ℤ) - ZB) * ((cb : ℤ) - ZB) := by
      rw [Nat.cast_sub hacc_ge, Nat.cast_mul, Nat.cast_sub h1', Nat.cast_sub (by omega)]; ring
    refine ⟨hcast, ?_⟩
    rw [abs_le]
    have ha1 := le_abs_self ((acc : ℤ) - ZB)
    have ha2 := neg_le_abs ((acc : ℤ) - ZB)
    omega
  · have h1' : ZB ≤ lb := nat_ble_iff.mp h1
    have h2' : ZB ≤ cb := nat_ble_iff.mp h2
    simp only [↓reduceIte, Bool.and_self, Bool.true_or, nat_sub_eq, nat_mul_eq, nat_add_eq]
    have hprod : (lb - ZB) * (cb - ZB) ≤ 2048 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    have hcast : ((acc + (lb - ZB) * (cb - ZB) : ℕ) : ℤ) - (ZB : ℤ) =
        ((acc : ℤ) - ZB) + ((lb : ℤ) - ZB) * ((cb : ℤ) - ZB) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1', Nat.cast_sub h2']; ring
    refine ⟨hcast, ?_⟩
    rw [abs_le]
    have ha1 := le_abs_self ((acc : ℤ) - ZB)
    have ha2 := neg_le_abs ((acc : ℤ) - ZB)
    omega

lemma biasDot3_spec {a0 a1 a2 b0 b1 b2 : Nat}
    (ha0 : |zbToInt a0| ≤ 2048) (ha1 : |zbToInt a1| ≤ 2048) (ha2 : |zbToInt a2| ≤ 2048)
    (hb0 : |zbToInt b0| ≤ 2048) (hb1 : |zbToInt b1| ≤ 2048) (hb2 : |zbToInt b2| ≤ 2048) :
    zbToInt (biasDot3 a0 a1 a2 b0 b1 b2) =
      zbToInt a0 * zbToInt b0 + zbToInt a1 * zbToInt b1 + zbToInt a2 * zbToInt b2 := by
  unfold biasDot3
  simp only [forceNat_eq]
  rcases biasMulAdd_spec ZB a0 b0 (by simp) ha0 hb0 with ⟨h0, hb_0⟩
  simp only [zbToInt_ZB, abs_zero, zero_add] at h0 hb_0
  rcases biasMulAdd_spec (biasMulAdd ZB a0 b0) a1 b1 (by omega) ha1 hb1 with ⟨h1, hb_1⟩
  rcases biasMulAdd_spec (biasMulAdd (biasMulAdd ZB a0 b0) a1 b1) a2 b2 (by omega) ha2 hb2 with ⟨h2, _⟩
  rw [h2, h1, h0]

lemma biasDot4_spec {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : |zbToInt a0| ≤ 2048) (ha1 : |zbToInt a1| ≤ 2048)
    (ha2 : |zbToInt a2| ≤ 2048) (ha3 : |zbToInt a3| ≤ 2048)
    (hb0 : |zbToInt b0| ≤ 2048) (hb1 : |zbToInt b1| ≤ 2048)
    (hb2 : |zbToInt b2| ≤ 2048) (hb3 : |zbToInt b3| ≤ 2048) :
    zbToInt (biasDot4 a0 a1 a2 a3 b0 b1 b2 b3) =
      zbToInt a0 * zbToInt b0 + zbToInt a1 * zbToInt b1 +
      zbToInt a2 * zbToInt b2 + zbToInt a3 * zbToInt b3 := by
  unfold biasDot4
  simp only [forceNat_eq]
  rcases biasMulAdd_spec ZB a0 b0 (by simp) ha0 hb0 with ⟨h0, hb_0⟩
  simp only [zbToInt_ZB, abs_zero, zero_add] at h0 hb_0
  set s0 := biasMulAdd ZB a0 b0
  rcases biasMulAdd_spec s0 a1 b1 (by omega) ha1 hb1 with ⟨h1, hb_1⟩
  set s1 := biasMulAdd s0 a1 b1
  rcases biasMulAdd_spec s1 a2 b2 (by omega) ha2 hb2 with ⟨h2, hb_2⟩
  set s2 := biasMulAdd s1 a2 b2
  rcases biasMulAdd_spec s2 a3 b3 (by omega) ha3 hb3 with ⟨h3, _⟩
  rw [h3, h2, h1, h0]

lemma biasDot5_spec {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat}
    (ha0 : |zbToInt a0| ≤ 2048) (ha1 : |zbToInt a1| ≤ 2048) (ha2 : |zbToInt a2| ≤ 2048)
    (ha3 : |zbToInt a3| ≤ 2048) (ha4 : |zbToInt a4| ≤ 2048)
    (hb0 : |zbToInt b0| ≤ 2048) (hb1 : |zbToInt b1| ≤ 2048) (hb2 : |zbToInt b2| ≤ 2048)
    (hb3 : |zbToInt b3| ≤ 2048) (hb4 : |zbToInt b4| ≤ 2048) :
    zbToInt (biasDot5 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4) =
      zbToInt a0 * zbToInt b0 + zbToInt a1 * zbToInt b1 + zbToInt a2 * zbToInt b2 +
      zbToInt a3 * zbToInt b3 + zbToInt a4 * zbToInt b4 := by
  unfold biasDot5
  simp only [forceNat_eq]
  rcases biasMulAdd_spec ZB a0 b0 (by simp) ha0 hb0 with ⟨h0, hb_0⟩
  simp only [zbToInt_ZB, abs_zero, zero_add] at h0 hb_0
  set s0 := biasMulAdd ZB a0 b0
  rcases biasMulAdd_spec s0 a1 b1 (by omega) ha1 hb1 with ⟨h1, hb_1⟩
  set s1 := biasMulAdd s0 a1 b1
  rcases biasMulAdd_spec s1 a2 b2 (by omega) ha2 hb2 with ⟨h2, hb_2⟩
  set s2 := biasMulAdd s1 a2 b2
  rcases biasMulAdd_spec s2 a3 b3 (by omega) ha3 hb3 with ⟨h3, hb_3⟩
  set s3 := biasMulAdd s2 a3 b3
  rcases biasMulAdd_spec s3 a4 b4 (by omega) ha4 hb4 with ⟨h4, _⟩
  rw [h4, h3, h2, h1, h0]

lemma mbMulAddZB_spec (acc vm cb : Nat)
    (hacc : |mbToInt acc| ≤ 200000000000)
    (hvm : |mbToInt vm| ≤ 10000000)
    (hcb : |zbToInt cb| ≤ 2048) :
    mbToInt (mbMulAddZB acc vm cb) = mbToInt acc + mbToInt vm * zbToInt cb ∧
      |mbToInt (mbMulAddZB acc vm cb)| ≤ |mbToInt acc| + 10000000 * 2048 := by
  unfold mbMulAddZB
  dsimp only
  unfold mbToInt zbToInt at *
  rw [abs_le] at hacc hvm hcb
  have hMB : MB = 1000000000000 := rfl
  have hZB : ZB = 51200000 := rfl
  cases h1 : Nat.ble MB vm <;> cases h2 : Nat.ble ZB cb
  · have h1' : vm < MB := nat_ble_false_iff.mp h1
    have h2' : cb < ZB := nat_ble_false_iff.mp h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.and_self, Bool.or_true, nat_sub_eq, nat_mul_eq, nat_add_eq]
    have hprod : (MB - vm) * (ZB - cb) ≤ 10000000 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    have hcast : ((acc + (MB - vm) * (ZB - cb) : ℕ) : ℤ) - (MB : ℤ) =
        ((acc : ℤ) - MB) + ((vm : ℤ) - MB) * ((cb : ℤ) - ZB) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    refine ⟨hcast, ?_⟩
    rw [abs_le]
    have ha1 := le_abs_self ((acc : ℤ) - MB)
    have ha2 := neg_le_abs ((acc : ℤ) - MB)
    omega
  · have h1' : vm < MB := nat_ble_false_iff.mp h1
    have h2' : ZB ≤ cb := nat_ble_iff.mp h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
      Bool.not_true, Bool.and_false, Bool.or_self, nat_sub_eq, nat_mul_eq]
    have hprod : (MB - vm) * (cb - ZB) ≤ 10000000 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    have hacc_ge : (MB - vm) * (cb - ZB) ≤ acc := by omega
    have hcast : ((acc - (MB - vm) * (cb - ZB) : ℕ) : ℤ) - (MB : ℤ) =
        ((acc : ℤ) - MB) + ((vm : ℤ) - MB) * ((cb : ℤ) - ZB) := by
      rw [Nat.cast_sub hacc_ge, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub h2']; ring
    refine ⟨hcast, ?_⟩
    rw [abs_le]
    have ha1 := le_abs_self ((acc : ℤ) - MB)
    have ha2 := neg_le_abs ((acc : ℤ) - MB)
    omega
  · have h1' : MB ≤ vm := nat_ble_iff.mp h1
    have h2' : cb < ZB := nat_ble_false_iff.mp h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.not_true,
      Bool.false_and, Bool.false_or, nat_sub_eq, nat_mul_eq]
    have hprod : (vm - MB) * (ZB - cb) ≤ 10000000 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    have hacc_ge : (vm - MB) * (ZB - cb) ≤ acc := by omega
    have hcast : ((acc - (vm - MB) * (ZB - cb) : ℕ) : ℤ) - (MB : ℤ) =
        ((acc : ℤ) - MB) + ((vm : ℤ) - MB) * ((cb : ℤ) - ZB) := by
      rw [Nat.cast_sub hacc_ge, Nat.cast_mul, Nat.cast_sub h1', Nat.cast_sub (by omega)]; ring
    refine ⟨hcast, ?_⟩
    rw [abs_le]
    have ha1 := le_abs_self ((acc : ℤ) - MB)
    have ha2 := neg_le_abs ((acc : ℤ) - MB)
    omega
  · have h1' : MB ≤ vm := nat_ble_iff.mp h1
    have h2' : ZB ≤ cb := nat_ble_iff.mp h2
    simp only [↓reduceIte, Bool.and_self, Bool.true_or, nat_sub_eq, nat_mul_eq, nat_add_eq]
    have hprod : (vm - MB) * (cb - ZB) ≤ 10000000 * 2048 := Nat.mul_le_mul (by omega) (by omega)
    have hcast : ((acc + (vm - MB) * (cb - ZB) : ℕ) : ℤ) - (MB : ℤ) =
        ((acc : ℤ) - MB) + ((vm : ℤ) - MB) * ((cb : ℤ) - ZB) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1', Nat.cast_sub h2']; ring
    refine ⟨hcast, ?_⟩
    rw [abs_le]
    have ha1 := le_abs_self ((acc : ℤ) - MB)
    have ha2 := neg_le_abs ((acc : ℤ) - MB)
    omega

lemma gcdFuel_eq_some : ∀ (fuel a b g : Nat), gcdFuel fuel a b = some g → g = Nat.gcd a b
  | 0, _, _, _, h => by simp [gcdFuel] at h
  | fuel + 1, a, b, g, h => by
    unfold gcdFuel at h
    rw [forceNat_eq, nat_mod_eq] at h
    by_cases hb : b = 0
    · subst hb; simp at h; simp [← h]
    · have hbe : Nat.beq b 0 = false := nat_beq_false_iff.mpr hb
      rw [hbe, ite_bool_false rfl] at h
      have ih := gcdFuel_eq_some fuel b (a % b) g h
      rw [ih, Nat.gcd_comm b (a % b), Nat.gcd_comm a b, Nat.gcd_rec b a]

lemma gcd2Opt_eq_some {a : Nat} {ob : Option Nat} {g : Nat} (h : gcd2Opt a ob = some g) :
    ∃ b, ob = some b ∧ g = Nat.gcd a b := by
  cases ob with
  | none => simp [gcd2Opt] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    unfold gcd2Opt at h; dsimp only at h
    by_cases ha : a = 0
    · subst ha; simp at h; simp [← h]
    · have hae : Nat.beq a 0 = false := nat_beq_false_iff.mpr ha
      rw [hae, ite_bool_false rfl] at h
      by_cases hb : b = 0
      · subst hb; simp at h; simp [← h]
      · have hbe : Nat.beq b 0 = false := nat_beq_false_iff.mpr hb
        rw [hbe, ite_bool_false rfl] at h
        exact gcdFuel_eq_some 32 a b g h

lemma gcd3Opt_eq_some {a0 a1 a2 g : Nat} (h : gcd3Opt a0 a1 a2 = some g) :
    g = Nat.gcd a0 (Nat.gcd a1 a2) := by
  rcases gcd2Opt_eq_some h with ⟨b1, hb1, rfl⟩
  rcases gcd2Opt_eq_some hb1 with ⟨b2, hb2, rfl⟩
  injection hb2 with hb2'
  subst hb2'; rfl

lemma gcd4Opt_eq_some {a0 a1 a2 a3 g : Nat} (h : gcd4Opt a0 a1 a2 a3 = some g) :
    g = Nat.gcd a0 (Nat.gcd a1 (Nat.gcd a2 a3)) := by
  rcases gcd2Opt_eq_some h with ⟨b1, hb1, rfl⟩
  rw [gcd3Opt_eq_some hb1]

lemma gcd5Opt_eq_some {a0 a1 a2 a3 a4 g : Nat} (h : gcd5Opt a0 a1 a2 a3 a4 = some g) :
    g = Nat.gcd a0 (Nat.gcd a1 (Nat.gcd a2 (Nat.gcd a3 a4))) := by
  rcases gcd2Opt_eq_some h with ⟨b1, hb1, rfl⟩
  rw [gcd4Opt_eq_some hb1]

lemma gcdFuel_small (a b : Nat) (hb : b ≤ 4) : gcdFuel 32 a b = some (Nat.gcd a b) := by
  have hrec : ∀ (k : Nat) (b' : Nat), b' ≤ k → ∀ (fuel : Nat), k < fuel → ∀ x : Nat,
      gcdFuel fuel x b' = some (Nat.gcd x b') := by
    intro k
    induction k with
    | zero =>
      intro b' hb0 fuel hfuel x
      have hb_eq : b' = 0 := by omega
      subst hb_eq
      cases fuel with
      | zero => omega
      | succ f => simp [gcdFuel]
    | succ k ih =>
      intro b' hbk fuel hfuel x
      cases fuel with
      | zero => omega
      | succ f =>
        by_cases hb0 : b' = 0
        · subst hb0; simp [gcdFuel]
        · have hb_pos : 0 < b' := by omega
          have hmod_lt : x % b' < b' := Nat.mod_lt x hb_pos
          have hbe : Nat.beq b' 0 = false := nat_beq_false_iff.mpr hb0
          unfold gcdFuel
          rw [hbe, ite_bool_false rfl, forceNat_eq, nat_mod_eq,
            ih (x % b') (by omega) f (by omega) b',
            Nat.gcd_comm b' (x % b'), Nat.gcd_comm x b', Nat.gcd_rec b' x]
  exact hrec 4 b hb 32 (by omega) a

lemma gcd6Opt_le4 (a0 a1 a2 a3 a4 a5 : Nat)
    (h1 : a1 ≤ 4) (h2 : a2 ≤ 4) (h3 : a3 ≤ 4) (h4 : a4 ≤ 4) (h5 : a5 ≤ 4) :
    gcd6Opt a0 a1 a2 a3 a4 a5 =
      some (Nat.gcd a0 (Nat.gcd a1 (Nat.gcd a2 (Nat.gcd a3 (Nat.gcd a4 a5))))) := by
  have hstep : ∀ (x y : Nat), y ≤ 4 → gcd2Opt x (some y) = some (Nat.gcd x y) := by
    intro x y hy
    unfold gcd2Opt; dsimp only
    cases hx0 : Nat.beq x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hy0 : Nat.beq y 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact gcdFuel_small x y hy
      · simp only [↓reduceIte]
        have hy' : y = 0 := nat_beq_iff.mp hy0
        subst hy'; simp
    · simp only [↓reduceIte]
      have hx : x = 0 := nat_beq_iff.mp hx0
      subst hx; simp
  have hle4 : ∀ (x y : Nat), x ≤ 4 → y ≤ 4 → Nat.gcd x y ≤ 4 := by
    intro x y hx hy
    by_cases hy0 : y = 0
    · subst hy0; simpa using hx
    · exact le_trans (Nat.gcd_le_right x (by omega)) hy
  unfold gcd6Opt
  rw [hstep a4 a5 h5, hstep a3 _ (hle4 a4 a5 h4 h5),
    hstep a2 _ (hle4 a3 _ h3 (hle4 a4 a5 h4 h5)),
    hstep a1 _ (hle4 a2 _ h2 (hle4 a3 _ h3 (hle4 a4 a5 h4 h5))),
    hstep a0 _ (hle4 a1 _ h1 (hle4 a2 _ h2 (hle4 a3 _ h3 (hle4 a4 a5 h4 h5))))]

lemma isqrtChecked_eq_some {n r : Nat} (h : isqrtChecked n = some r) :
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  unfold isqrtChecked at h
  rw [forceNat_eq] at h
  generalize isqrt16Raw n = r₀ at h
  dsimp only at h
  cases hcond : (Nat.ble (Nat.mul r₀ r₀) n && Nat.ble (Nat.add n 1) (Nat.mul (Nat.add r₀ 1) (Nat.add r₀ 1)))
  · rw [hcond, ite_bool_false rfl] at h; cases h
  · rw [hcond, ite_bool_true rfl] at h
    injection h with hr; subst hr
    rw [Bool.and_eq_true, nat_ble_iff, nat_ble_iff, nat_mul_eq, nat_add_eq, nat_mul_eq, nat_add_eq] at hcond
    omega

private lemma forceNat_eq_iff {α : Type} {x : Nat} {f : Nat → α} {rhs : α} :
    forceNat x f = rhs ↔ ∃ y, x = y ∧ f y = rhs :=
  ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, hy, hf⟩ => hy ▸ hf⟩

lemma sosBoundsOpt_eq_some {rad lii sh_b cnt lo_b : Nat} {hz : Bool}
    (h : sosBoundsOpt rad lii sh_b hz = some (cnt, lo_b)) :
    1 ≤ lii ∧ rad ≤ 100000 ∧ inZBShift sh_b = true ∧
    (cnt = 0 ∨ (inZBSmall lo_b = true ∧ inZBSmall (lo_b + cnt - 1) = true)) ∧
    ∀ v : ℤ, |(lii : ℤ) * v + zbToInt sh_b| ≤ (rad : ℤ) → (hz = true → 0 ≤ v) →
      ∃ c : Nat, zbToInt c = v ∧ inZBSmall c = true ∧ lo_b ≤ c ∧ c < lo_b + cnt := by
  unfold sosBoundsOpt at h
  cases hg_bool : (Nat.ble 1 lii && Nat.ble rad 100000 && inZBShift sh_b)
  · rw [hg_bool, Bool.not_false, ite_bool_true rfl] at h; cases h
  · rw [hg_bool, Bool.not_true, ite_bool_false rfl] at h
    rw [forceNat_eq_iff] at h; rcases h with ⟨hi_b, hhi_def, h⟩
    rw [forceNat_eq_iff] at h; rcases h with ⟨lo0_b, hlo0_def, h⟩
    rw [forceNat_eq_iff] at h; rcases h with ⟨lo_val, hlo_val_def, h⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, nat_ble_iff, nat_ble_iff] at hg_bool
    rcases hg_bool with ⟨⟨hlii, hrad⟩, hsh_zb⟩
    have hbounds : ∀ v : ℤ, |(lii : ℤ) * v + zbToInt sh_b| ≤ (rad : ℤ) → (hz = true → 0 ≤ v) →
        0 ≤ (ZB : ℤ) + v ∧ (lo_val : ℤ) ≤ (ZB : ℤ) + v ∧ (ZB : ℤ) + v ≤ (hi_b : ℤ) := by
      intro v hv hhz
      have hsh := inZBShift_spec hsh_zb
      unfold zbToInt at hsh hv
      rw [abs_le] at hsh hv
      have hZB : ZB = 51200000 := rfl
      have hZB2 : ZB2 = 102400000 := rfl
      have hv_abs : |v| ≤ 25100000 := by
        have h1 : |(lii : ℤ) * v| ≤ 25100000 := by rw [abs_le]; omega
        rw [abs_mul, Nat.abs_cast] at h1
        have h2 : (1 : ℤ) * |v| ≤ (lii : ℤ) * |v| :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlii) (abs_nonneg v)
        linarith
      rw [abs_le] at hv_abs
      have hc_nn : 0 ≤ (ZB : ℤ) + v := by omega
      set cN : ℕ := ((ZB : ℤ) + v).toNat
      have hcN : (cN : ℤ) = (ZB : ℤ) + v := Int.toNat_of_nonneg hc_nn
      have hhi_ge : (ZB : ℤ) + v ≤ (hi_b : ℤ) := by
        rw [← hhi_def, ← hcN]
        dsimp [biasFdiv]
        simp only [nat_div_eq]
        have hZB2_eq : (ZB2 : ℤ) = 2 * (ZB : ℤ) := by rw [hZB2, hZB]; norm_num
        have hnum : (((rad + ZB2 - sh_b) + (lii - 1) * ZB : ℕ) : ℤ) =
            (lii : ℤ) * (ZB : ℤ) + (rad : ℤ) - ((sh_b : ℤ) - (ZB : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlii,
            hZB2_eq]
          push_cast; ring
        have hcN_le : cN ≤ ((rad + ZB2 - sh_b) + (lii - 1) * ZB) / lii :=
          (Nat.le_div_iff_mul_le hlii).mpr (by
            have hleZ : (cN : ℤ) * (lii : ℤ) ≤ (((rad + ZB2 - sh_b) + (lii - 1) * ZB : ℕ) : ℤ) := by
              rw [hnum, hcN]; linarith
            exact_mod_cast hleZ)
        exact_mod_cast hcN_le
      have hlo0_le : (lo0_b : ℤ) ≤ (ZB : ℤ) + v := by
        rw [← hlo0_def, nat_sub_eq]
        dsimp [biasFdiv]
        simp only [nat_div_eq]
        set q := ((rad + sh_b) + (lii - 1) * ZB) / lii
        have hq_le : q ≤ 76300000 := by
          apply Nat.div_le_of_le_mul
          have h1 : rad + sh_b ≤ 76300000 := by omega
          have h2 : (lii - 1) * ZB + 76300000 ≤ lii * 76300000 := by
            have h51 : ZB ≤ 76300000 :=
              nat_ble_iff.mp (by decide +kernel : Nat.ble ZB 76300000 = true)
            have hle_mul : (lii - 1) * ZB + 76300000 ≤ (lii - 1) * 76300000 + 76300000 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ h51) _
            have hmul : (lii - 1) * 76300000 + 76300000 = lii * 76300000 := by
              have : (lii - 1) + 1 = lii := by omega
              calc (lii - 1) * 76300000 + 76300000 = ((lii - 1) + 1) * 76300000 := by ring
              _ = lii * 76300000 := by rw [this]
            exact le_trans hle_mul (le_of_eq hmul)
          omega
        have hq_ZB2 : q ≤ ZB2 :=
          le_trans hq_le (nat_ble_iff.mp (by decide +kernel : Nat.ble 76300000 ZB2 = true))
        rw [Nat.cast_sub hq_ZB2]
        have hdiv_mod := Nat.div_add_mod ((rad + sh_b) + (lii - 1) * ZB) lii
        have hmod_lt := Nat.mod_lt ((rad + sh_b) + (lii - 1) * ZB) hlii
        have hnumZ : (((rad + sh_b) + (lii - 1) * ZB : ℕ) : ℤ) =
            (lii : ℤ) * (ZB : ℤ) + (rad : ℤ) + ((sh_b : ℤ) - (ZB : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlii]
          push_cast; ring
        have hqZ : (lii : ℤ) * (ZB : ℤ) + (rad : ℤ) + ((sh_b : ℤ) - (ZB : ℤ)) ≤
            (lii : ℤ) * (q : ℤ) + ((lii : ℤ) - 1) := by
          have h1 : (lii : ℤ) * (q : ℤ) + ((((rad + sh_b) + (lii - 1) * ZB) % lii : ℕ) : ℤ) =
              (((rad + sh_b) + (lii - 1) * ZB : ℕ) : ℤ) := by exact_mod_cast hdiv_mod
          have h2 : ((((rad + sh_b) + (lii - 1) * ZB) % lii : ℕ) : ℤ) ≤ (lii : ℤ) - 1 := by omega
          rw [hnumZ] at h1; linarith
        have hmul_le : (lii : ℤ) * ((ZB : ℤ) - v - (q : ℤ)) ≤ (lii : ℤ) - 1 := by linarith
        have hnonpos : (ZB : ℤ) - v - (q : ℤ) ≤ 0 := by
          by_contra hpos
          have hge1 : 1 ≤ (ZB : ℤ) - v - (q : ℤ) := by omega
          have : (lii : ℤ) * 1 ≤ (lii : ℤ) * ((ZB : ℤ) - v - (q : ℤ)) :=
            mul_le_mul_of_nonneg_left hge1 (by exact_mod_cast Nat.zero_le lii)
          linarith
        omega
      have hlo_val_le : (lo_val : ℤ) ≤ (ZB : ℤ) + v := by
        rw [← hlo_val_def]
        cases hhz_b : hz
        · rw [Bool.false_and, ite_bool_false rfl]; exact hlo0_le
        · have hv0 := hhz hhz_b
          rw [Bool.true_and]
          cases hb_lo : Nat.ble ZB lo0_b
          · rw [Bool.not_false, ite_bool_true rfl]; omega
          · rw [Bool.not_true, ite_bool_false rfl]; exact hlo0_le
      exact ⟨hc_nn, hlo_val_le, hhi_ge⟩
    cases hle : Nat.ble lo_val hi_b
    · rw [hle, Bool.not_false, ite_bool_true rfl] at h
      injection h with hp
      have hcnt : cnt = 0 := (Prod.mk.inj hp).1.symm
      have hgt : hi_b < lo_val := nat_ble_false_iff.mp hle
      refine ⟨hlii, hrad, hsh_zb, Or.inl hcnt, ?_⟩
      intro v hv hhz
      rcases hbounds v hv hhz with ⟨_, h1, h2⟩
      omega
    · rw [hle, Bool.not_true, ite_bool_false rfl] at h
      have hle' : lo_val ≤ hi_b := nat_ble_iff.mp hle
      cases hzb : (inZBSmall lo_val && inZBSmall hi_b)
      · rw [hzb, Bool.not_false, ite_bool_true rfl] at h; cases h
      · rw [hzb, Bool.not_true, ite_bool_false rfl, forceNat_eq, nat_add_eq, nat_sub_eq] at h
        injection h with hp
        have hcnt : cnt = hi_b - lo_val + 1 := (Prod.mk.inj hp).1.symm
        have hlo_eq : lo_b = lo_val := (Prod.mk.inj hp).2.symm
        rw [Bool.and_eq_true] at hzb
        have hhi_eq : lo_b + cnt - 1 = hi_b := by omega
        refine ⟨hlii, hrad, hsh_zb, Or.inr ⟨hlo_eq ▸ hzb.1, hhi_eq.symm ▸ hzb.2⟩, ?_⟩
        intro v hv hhz
        rcases hbounds v hv hhz with ⟨hc_nn, h1, h2⟩
        set cN : ℕ := ((ZB : ℤ) + v).toNat
        have hcN : (cN : ℤ) = (ZB : ℤ) + v := Int.toNat_of_nonneg hc_nn
        have hlo_cN : lo_b ≤ cN := by
          have : (lo_b : ℤ) ≤ (cN : ℤ) := by rw [hlo_eq, hcN]; exact h1
          exact_mod_cast this
        have hcN_hi : cN ≤ hi_b := by
          have : (cN : ℤ) ≤ (hi_b : ℤ) := by rw [hcN]; exact h2
          exact_mod_cast this
        have hzb_cN : inZBSmall cN = true := by
          have hlo_s := hzb.1
          have hhi_s := hzb.2
          unfold inZBSmall at hlo_s hhi_s ⊢
          rw [Bool.and_eq_true, nat_ble_iff, nat_ble_iff] at hlo_s hhi_s ⊢
          omega
        exact ⟨cN, by unfold zbToInt; linarith, hzb_cN, hlo_cN, by omega⟩

/-! ### Section 2: Matrix Conversions, Determinants, Gram Identities, and SOS Specs -/

def Vec3.toFin (v : Vec3) : Fin 3 → ℤ := ![v.a0, v.a1, v.a2]
def Vec4.toFin (v : Vec4) : Fin 4 → ℤ := ![v.a0, v.a1, v.a2, v.a3]
def Vec5.toFin (v : Vec5) : Fin 5 → ℤ := ![v.a0, v.a1, v.a2, v.a3, v.a4]
def Vec6.toFin (v : Vec6) : Fin 6 → ℤ := ![v.a0, v.a1, v.a2, v.a3, v.a4, v.a5]

def Mat3x3.toMat (M : Mat3x3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![M.r0.toFin, M.r1.toFin, M.r2.toFin]
def Mat4x4.toMat (M : Mat4x4) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![M.r0.toFin, M.r1.toFin, M.r2.toFin, M.r3.toFin]
def Mat5x5.toMat (M : Mat5x5) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![M.r0.toFin, M.r1.toFin, M.r2.toFin, M.r3.toFin, M.r4.toFin]

def Mat3x6.toMat (M : Mat3x6) : Matrix (Fin 3) (Fin 6) ℤ :=
  Matrix.of ![(M.row 0).toFin, (M.row 1).toFin, (M.row 2).toFin]
def Mat4x6.toMat (M : Mat4x6) : Matrix (Fin 4) (Fin 6) ℤ :=
  Matrix.of ![(M.row 0).toFin, (M.row 1).toFin, (M.row 2).toFin, (M.row 3).toFin]
def Mat5x6.toMat (M : Mat5x6) : Matrix (Fin 5) (Fin 6) ℤ :=
  Matrix.of ![M.r0.toFin, M.r1.toFin, M.r2.toFin, M.r3.toFin, M.r4.toFin]
def Mat6x5.toMat (M : Mat6x5) : Matrix (Fin 6) (Fin 5) ℤ :=
  Matrix.of ![M.r0.toFin, M.r1.toFin, M.r2.toFin, M.r3.toFin, M.r4.toFin, M.r5.toFin]

@[simp] lemma Mat3x3.row_get_eq (M : Mat3x3) (i j : Fin 3) :
    (M.row i.val).get j.val = M.toMat i j := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] lemma Mat4x4.row_get_eq (M : Mat4x4) (i j : Fin 4) :
    (M.row i.val).get j.val = M.toMat i j := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] lemma Mat5x5.row_get_eq (M : Mat5x5) (i j : Fin 5) :
    (M.row i.val).get j.val = M.toMat i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma vec3Eq_eq_true {u v : Vec3} : vec3Eq u v = true ↔ u = v := by
  cases u; cases v; simp only [vec3Eq, Bool.and_eq_true, intEq_eq_true, Vec3.mk.injEq]; tauto

lemma vec4Eq_eq_true {u v : Vec4} : vec4Eq u v = true ↔ u = v := by
  cases u; cases v; simp only [vec4Eq, Bool.and_eq_true, intEq_eq_true, Vec4.mk.injEq]; tauto

lemma vec5Eq_eq_true {u v : Vec5} : vec5Eq u v = true ↔ u = v := by
  cases u; cases v; simp only [vec5Eq, Bool.and_eq_true, intEq_eq_true, Vec5.mk.injEq]; tauto

lemma vec6Eq_eq_true {u v : Vec6} : vec6Eq u v = true ↔ u = v := by
  cases u; cases v; simp only [vec6Eq, Bool.and_eq_true, intEq_eq_true, Vec6.mk.injEq]; tauto

lemma mat3Eq_toMat {A B : Mat3x3} (h : mat3Eq A B = true) : A.toMat = B.toMat := by
  rcases A with ⟨r0, r1, r2⟩; rcases B with ⟨s0, s1, s2⟩
  simp only [mat3Eq, Bool.and_eq_true, vec3Eq_eq_true] at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩; subst h0 h1 h2; rfl

lemma mat4Eq_toMat {A B : Mat4x4} (h : mat4Eq A B = true) : A.toMat = B.toMat := by
  rcases A with ⟨r0, r1, r2, r3⟩; rcases B with ⟨s0, s1, s2, s3⟩
  simp only [mat4Eq, Bool.and_eq_true, vec4Eq_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; subst h0 h1 h2 h3; rfl

lemma mat5Eq_toMat {A B : Mat5x5} (h : mat5Eq A B = true) : A.toMat = B.toMat := by
  rcases A with ⟨r0, r1, r2, r3, r4⟩; rcases B with ⟨s0, s1, s2, s3, s4⟩
  simp only [mat5Eq, Bool.and_eq_true, vec5Eq_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩; subst h0 h1 h2 h3 h4; rfl

lemma dot3_eq (u v : Vec3) : dot3 u v = u.toFin ⬝ᵥ v.toFin := by
  rw [dotProduct, Fin.sum_univ_three]; rfl

lemma dot4_eq (u v : Vec4) : dot4 u v = u.toFin ⬝ᵥ v.toFin := by
  rw [dotProduct, Fin.sum_univ_four]; rfl

lemma dot5_eq (u v : Vec5) : dot5 u v = u.toFin ⬝ᵥ v.toFin := by
  rw [dotProduct, Fin.sum_univ_five]; rfl

lemma dot6_eq (u v : Vec6) : dot6 u v = u.toFin ⬝ᵥ v.toFin := by
  rw [dotProduct, Fin.sum_univ_six]; rfl

lemma mul3x3_toMat (A B : Mat3x3) : (mul3x3 A B).toMat = A.toMat * B.toMat := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> rfl

lemma mul4x4_toMat (A B : Mat4x4) : (mul4x4 A B).toMat = A.toMat * B.toMat := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> rfl

lemma mul5x5_toMat (A B : Mat5x5) : (mul5x5 A B).toMat = A.toMat * B.toMat := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;> rfl

lemma gram3_toMat (B : Mat3x6) : (gram3 B).toMat = B.toMat * B.toMatᵀ := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;> rfl

lemma gram4_toMat (B : Mat4x6) : (gram4 B).toMat = B.toMat * B.toMatᵀ := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;> rfl

lemma gram5_toMat (B : Mat5x6) : (gram5 B).toMat = B.toMat * B.toMatᵀ := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;> rfl

lemma quadAdj3_toMat (Mw adj : Mat3x3) :
    (quadAdj3 Mw adj).toMat = Mw.toMatᵀ * (adj.toMat * Mw.toMat) := by
  rw [quadAdj3, mul3x3_toMat, mul3x3_toMat]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma quadAdj4_toMat (Mw adj : Mat4x4) :
    (quadAdj4 Mw adj).toMat = Mw.toMatᵀ * (adj.toMat * Mw.toMat) := by
  rw [quadAdj4, mul4x4_toMat, mul4x4_toMat]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma det3_eq (M : Mat3x3) : det3 M = Matrix.det M.toMat := by
  rw [Matrix.det_fin_three]
  change det3 M =
    M.r0.a0 * M.r1.a1 * M.r2.a2 - M.r0.a0 * M.r1.a2 * M.r2.a1 -
    M.r0.a1 * M.r1.a0 * M.r2.a2 + M.r0.a1 * M.r1.a2 * M.r2.a0 +
    M.r0.a2 * M.r1.a0 * M.r2.a1 - M.r0.a2 * M.r1.a1 * M.r2.a0
  dsimp [det3]; ring

lemma det4_eq (M : Mat4x4) : det4 M = Matrix.det M.toMat := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hm : ∀ c : Fin 4,
      Matrix.det (M.toMat.submatrix Fin.succ c.succAbove) = minor4 M 0 c.val := by
    intro c
    fin_cases c
    · dsimp [minor4]; rw [det3_eq]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · dsimp [minor4]; rw [det3_eq]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · dsimp [minor4]; rw [det3_eq]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · dsimp [minor4]; rw [det3_eq]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hm 0, hm 1, hm 2, hm 3]
  have p0 : (-1 : ℤ) ^ ((0 : Fin 4) : ℕ) = 1 := by norm_num
  have p1 : (-1 : ℤ) ^ ((1 : Fin 4) : ℕ) = -1 := by norm_num
  have p2 : (-1 : ℤ) ^ ((2 : Fin 4) : ℕ) = 1 := by norm_num
  have p3 : (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) = -1 := by norm_num
  rw [p0, p1, p2, p3]
  have hrow0 : ∀ c : Fin 4, M.toMat 0 c = M.r0.toFin c := fun _ ↦ rfl
  rw [hrow0 0, hrow0 1, hrow0 2, hrow0 3]
  have hc0 : cof4 M 0 0 = minor4 M 0 0 := rfl
  have hc1 : cof4 M 0 1 = -minor4 M 0 1 := rfl
  have hc2 : cof4 M 0 2 = minor4 M 0 2 := rfl
  have hc3 : cof4 M 0 3 = -minor4 M 0 3 := rfl
  unfold det4
  rw [hc0, hc1, hc2, hc3]
  change M.r0.a0 * minor4 M 0 0 + M.r0.a1 * -minor4 M 0 1 +
      M.r0.a2 * minor4 M 0 2 + M.r0.a3 * -minor4 M 0 3 =
    1 * M.r0.a0 * minor4 M 0 0 + -1 * M.r0.a1 * minor4 M 0 1 +
      1 * M.r0.a2 * minor4 M 0 2 + -1 * M.r0.a3 * minor4 M 0 3
  ring

lemma det5_eq (M : Mat5x5) : det5 M = Matrix.det M.toMat := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hm : ∀ c : Fin 5,
      Matrix.det (M.toMat.submatrix Fin.succ c.succAbove) = minor5Row0 M c.val := by
    intro c
    fin_cases c
    · dsimp [minor5Row0]; rw [det4_eq]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · dsimp [minor5Row0]; rw [det4_eq]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · dsimp [minor5Row0]; rw [det4_eq]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · dsimp [minor5Row0]; rw [det4_eq]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · dsimp [minor5Row0]; rw [det4_eq]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hm 0, hm 1, hm 2, hm 3, hm 4]
  have p0 : (-1 : ℤ) ^ ((0 : Fin 5) : ℕ) = 1 := by norm_num
  have p1 : (-1 : ℤ) ^ ((1 : Fin 5) : ℕ) = -1 := by norm_num
  have p2 : (-1 : ℤ) ^ ((2 : Fin 5) : ℕ) = 1 := by norm_num
  have p3 : (-1 : ℤ) ^ ((3 : Fin 5) : ℕ) = -1 := by norm_num
  have p4 : (-1 : ℤ) ^ ((4 : Fin 5) : ℕ) = 1 := by norm_num
  rw [p0, p1, p2, p3, p4]
  change M.r0.a0 * minor5Row0 M 0 - M.r0.a1 * minor5Row0 M 1 +
      M.r0.a2 * minor5Row0 M 2 - M.r0.a3 * minor5Row0 M 3 + M.r0.a4 * minor5Row0 M 4 =
    1 * M.r0.a0 * minor5Row0 M 0 + -1 * M.r0.a1 * minor5Row0 M 1 +
      1 * M.r0.a2 * minor5Row0 M 2 + -1 * M.r0.a3 * minor5Row0 M 3 +
      1 * M.r0.a4 * minor5Row0 M 4
  ring

private lemma scaleId3_toMat (d : ℤ) : (scaleId3 d).toMat = d • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scaleId3, Mat3x3.toMat, Vec3.toFin]

private lemma scaleId4_toMat (d : ℤ) : (scaleId4 d).toMat = d • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scaleId4, Mat4x4.toMat, Vec4.toFin]

private lemma scaleId5_toMat (d : ℤ) : (scaleId5 d).toMat = d • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scaleId5, Mat5x5.toMat, Vec5.toFin]

lemma checkGramInv3_spec {G adj : Mat3x3} {dG : Nat} (h : checkGramInv3 G adj dG = true) :
    1 ≤ dG ∧ Matrix.det G.toMat = (dG : ℤ) ∧
    G.toMat * adj.toMat = (dG : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
    adj.toMat * G.toMat = (dG : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
    adj.toMatᵀ = adj.toMat := by
  simp only [checkGramInv3, Bool.and_eq_true, nat_ble_iff, intEq_eq_true] at h
  rcases h with ⟨⟨⟨⟨hdG, hdet⟩, hGA⟩, hAG⟩, hsym⟩
  refine ⟨hdG, det3_eq G ▸ hdet, ?_, ?_, ?_⟩
  · rw [← mul3x3_toMat, mat3Eq_toMat hGA, scaleId3_toMat]
  · rw [← mul3x3_toMat, mat3Eq_toMat hAG, scaleId3_toMat]
  · ext i j
    have hi : i.val ∈ ([0, 1, 2] : List Nat) := by fin_cases i <;> simp
    have hj : j.val ∈ ([0, 1, 2] : List Nat) := by fin_cases j <;> simp
    have hij := intEq_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hsym i.val hi) j.val hj)
    rw [Mat3x3.row_get_eq, Mat3x3.row_get_eq] at hij
    exact hij.symm

lemma checkGramInv4_spec {G adj : Mat4x4} {dG : Nat} (h : checkGramInv4 G adj dG = true) :
    1 ≤ dG ∧ Matrix.det G.toMat = (dG : ℤ) ∧
    G.toMat * adj.toMat = (dG : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    adj.toMat * G.toMat = (dG : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    adj.toMatᵀ = adj.toMat := by
  simp only [checkGramInv4, Bool.and_eq_true, nat_ble_iff, intEq_eq_true] at h
  rcases h with ⟨⟨⟨⟨hdG, hdet⟩, hGA⟩, hAG⟩, hsym⟩
  refine ⟨hdG, det4_eq G ▸ hdet, ?_, ?_, ?_⟩
  · rw [← mul4x4_toMat, mat4Eq_toMat hGA, scaleId4_toMat]
  · rw [← mul4x4_toMat, mat4Eq_toMat hAG, scaleId4_toMat]
  · ext i j
    have hi : i.val ∈ ([0, 1, 2, 3] : List Nat) := by fin_cases i <;> simp
    have hj : j.val ∈ ([0, 1, 2, 3] : List Nat) := by fin_cases j <;> simp
    have hij := intEq_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hsym i.val hi) j.val hj)
    rw [Mat4x4.row_get_eq, Mat4x4.row_get_eq] at hij
    exact hij.symm

lemma checkGramInv5_spec {G adj : Mat5x5} {dG : Nat} (h : checkGramInv5 G adj dG = true) :
    1 ≤ dG ∧ Matrix.det G.toMat = (dG : ℤ) ∧
    G.toMat * adj.toMat = (dG : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) ∧
    adj.toMat * G.toMat = (dG : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) ∧
    adj.toMatᵀ = adj.toMat := by
  simp only [checkGramInv5, Bool.and_eq_true, nat_ble_iff, intEq_eq_true] at h
  rcases h with ⟨⟨⟨⟨hdG, hdet⟩, hGA⟩, hAG⟩, hsym⟩
  refine ⟨hdG, det5_eq G ▸ hdet, ?_, ?_, ?_⟩
  · rw [← mul5x5_toMat, mat5Eq_toMat hGA, scaleId5_toMat]
  · rw [← mul5x5_toMat, mat5Eq_toMat hAG, scaleId5_toMat]
  · ext i j
    have hi : i.val ∈ ([0, 1, 2, 3, 4] : List Nat) := by fin_cases i <;> simp
    have hj : j.val ∈ ([0, 1, 2, 3, 4] : List Nat) := by fin_cases j <;> simp
    have hij := intEq_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hsym i.val hi) j.val hj)
    rw [Mat5x5.row_get_eq, Mat5x5.row_get_eq] at hij
    exact hij.symm

private lemma sos_quad_identity {d : ℕ} {S : ℤ} {adj L : Matrix (Fin d) (Fin d) ℤ}
    {α v : Fin d → ℤ}
    (hmat : ∀ r c : Fin d, S * adj r c = ∑ k : Fin d, α k * L k r * L k c) :
    S * (v ⬝ᵥ (adj *ᵥ v)) = ∑ k : Fin d, α k * ((L k) ⬝ᵥ v) ^ 2 := by
  have lhs_eq :
      S * (v ⬝ᵥ (adj *ᵥ v)) =
        ∑ r : Fin d, ∑ c : Fin d, ∑ k : Fin d, α k * (L k r * v r) * (L k c * v c) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hrc : S * (v r * (adj r c * v c)) = v r * v c * (S * adj r c) := by ring
    rw [hrc, hmat r c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have rhs_eq :
      (∑ k : Fin d, α k * ((L k) ⬝ᵥ v) ^ 2) =
        ∑ r : Fin d, ∑ c : Fin d, ∑ k : Fin d, α k * (L k r * v r) * (L k c * v c) := by
    have hterm : ∀ k : Fin d,
        α k * ((L k) ⬝ᵥ v) ^ 2 =
          ∑ c : Fin d, ∑ r : Fin d, α k * (L k r * v r) * (L k c * v c) := fun k ↦ by
      have hdot : (L k) ⬝ᵥ v = ∑ r : Fin d, L k r * v r := rfl
      rw [hdot, sq, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    calc
      (∑ k : Fin d, α k * ((L k) ⬝ᵥ v) ^ 2)
        = ∑ k : Fin d, ∑ c : Fin d, ∑ r : Fin d, α k * (L k r * v r) * (L k c * v c) :=
            Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = ∑ k : Fin d, ∑ r : Fin d, ∑ c : Fin d, α k * (L k r * v r) * (L k c * v c) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin d, ∑ k : Fin d, ∑ c : Fin d, α k * (L k r * v r) * (L k c * v c) :=
            Finset.sum_comm
      _ = ∑ r : Fin d, ∑ c : Fin d, ∑ k : Fin d, α k * (L k r * v r) * (L k c * v c) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [lhs_eq, rhs_eq]

lemma checkSOS3_spec {adj : Mat3x3} {s : SOS3} (h : checkSOS3 adj s = true) :
    1 ≤ s.S ∧ (∀ k : Fin 3, 1 ≤ s.alpha k.val) ∧
    (∀ k : Fin 3, 1 ≤ s.L.toMat k k) ∧
    (∀ k i : Fin 3, i < k → s.L.toMat k i = 0) ∧
    ∀ v : Fin 3 → ℤ,
      (s.S : ℤ) * (v ⬝ᵥ (adj.toMat *ᵥ v)) =
        ∑ k : Fin 3, (s.alpha k.val : ℤ) * ((s.L.toMat k) ⬝ᵥ v) ^ 2 := by
  unfold checkSOS3 at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hpre, hent⟩
  simp only [Bool.and_eq_true, nat_ble_iff, intPos_eq_true, intEq_eq_true] at hpre
  rcases hpre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, ha0⟩, ha1⟩, ha2⟩, hl00⟩, hl11⟩, hl22⟩, hl10⟩, hl20⟩, hl21⟩
  refine ⟨hS, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp [SOS3.alpha, ha0, ha1, ha2]
  · intro k; fin_cases k <;> simp [Mat3x3.toMat, Vec3.toFin] <;> omega
  · intro k i hik; fin_cases k <;> fin_cases i <;> simp [Mat3x3.toMat, Vec3.toFin, *] at hik ⊢
  · intro v
    refine sos_quad_identity (α := fun k : Fin 3 ↦ (s.alpha k.val : ℤ)) fun r c ↦ ?_
    have hr : r.val ∈ ([0, 1, 2] : List Nat) := by fin_cases r <;> simp
    have hc : c.val ∈ ([0, 1, 2] : List Nat) := by fin_cases c <;> simp
    have hrc := (intEq_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hent r.val hr) c.val hc)).symm
    rw [Mat3x3.row_get_eq] at hrc
    rw [hrc, Fin.sum_univ_three]
    simp only [List.foldl_cons, List.foldl_nil, zero_add]
    change _ = (s.alpha 0 : ℤ) * s.L.toMat 0 r * s.L.toMat 0 c +
      (s.alpha 1 : ℤ) * s.L.toMat 1 r * s.L.toMat 1 c +
      (s.alpha 2 : ℤ) * s.L.toMat 2 r * s.L.toMat 2 c
    rw [← Mat3x3.row_get_eq s.L 0 r, ← Mat3x3.row_get_eq s.L 0 c,
      ← Mat3x3.row_get_eq s.L 1 r, ← Mat3x3.row_get_eq s.L 1 c,
      ← Mat3x3.row_get_eq s.L 2 r, ← Mat3x3.row_get_eq s.L 2 c]
    rfl

lemma checkSOS4_spec {adj : Mat4x4} {s : SOS4} (h : checkSOS4 adj s = true) :
    1 ≤ s.S ∧ (∀ k : Fin 4, 1 ≤ s.alpha k.val) ∧
    (∀ k : Fin 4, 1 ≤ s.L.toMat k k) ∧
    (∀ k i : Fin 4, i < k → s.L.toMat k i = 0) ∧
    ∀ v : Fin 4 → ℤ,
      (s.S : ℤ) * (v ⬝ᵥ (adj.toMat *ᵥ v)) =
        ∑ k : Fin 4, (s.alpha k.val : ℤ) * ((s.L.toMat k) ⬝ᵥ v) ^ 2 := by
  unfold checkSOS4 at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hpre, hent⟩
  simp only [Bool.and_eq_true, nat_ble_iff, intPos_eq_true, intEq_eq_true] at hpre
  rcases hpre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, ha0⟩, ha1⟩, ha2⟩, ha3⟩,
    hl00⟩, hl11⟩, hl22⟩, hl33⟩, hl10⟩, hl20⟩, hl21⟩, hl30⟩, hl31⟩, hl32⟩
  refine ⟨hS, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp [SOS4.alpha, ha0, ha1, ha2, ha3]
  · intro k; fin_cases k <;> simp [Mat4x4.toMat, Vec4.toFin] <;> omega
  · intro k i hik; fin_cases k <;> fin_cases i <;> simp [Mat4x4.toMat, Vec4.toFin, *] at hik ⊢
  · intro v
    refine sos_quad_identity (α := fun k : Fin 4 ↦ (s.alpha k.val : ℤ)) fun r c ↦ ?_
    have hr : r.val ∈ ([0, 1, 2, 3] : List Nat) := by fin_cases r <;> simp
    have hc : c.val ∈ ([0, 1, 2, 3] : List Nat) := by fin_cases c <;> simp
    have hrc := (intEq_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hent r.val hr) c.val hc)).symm
    rw [Mat4x4.row_get_eq] at hrc
    rw [hrc, Fin.sum_univ_four]
    simp only [List.foldl_cons, List.foldl_nil, zero_add]
    change _ = (s.alpha 0 : ℤ) * s.L.toMat 0 r * s.L.toMat 0 c +
      (s.alpha 1 : ℤ) * s.L.toMat 1 r * s.L.toMat 1 c +
      (s.alpha 2 : ℤ) * s.L.toMat 2 r * s.L.toMat 2 c +
      (s.alpha 3 : ℤ) * s.L.toMat 3 r * s.L.toMat 3 c
    rw [← Mat4x4.row_get_eq s.L 0 r, ← Mat4x4.row_get_eq s.L 0 c,
      ← Mat4x4.row_get_eq s.L 1 r, ← Mat4x4.row_get_eq s.L 1 c,
      ← Mat4x4.row_get_eq s.L 2 r, ← Mat4x4.row_get_eq s.L 2 c,
      ← Mat4x4.row_get_eq s.L 3 r, ← Mat4x4.row_get_eq s.L 3 c]
    rfl

lemma checkSOS5_spec {adj : Mat5x5} {s : SOS5} (h : checkSOS5 adj s = true) :
    1 ≤ s.S ∧ (∀ k : Fin 5, 1 ≤ s.alpha k.val) ∧
    (∀ k : Fin 5, 1 ≤ s.L.toMat k k) ∧
    (∀ k i : Fin 5, i < k → s.L.toMat k i = 0) ∧
    ∀ v : Fin 5 → ℤ,
      (s.S : ℤ) * (v ⬝ᵥ (adj.toMat *ᵥ v)) =
        ∑ k : Fin 5, (s.alpha k.val : ℤ) * ((s.L.toMat k) ⬝ᵥ v) ^ 2 := by
  unfold checkSOS5 at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hpre, hent⟩
  simp only [Bool.and_eq_true, nat_ble_iff, intPos_eq_true, intEq_eq_true] at hpre
  rcases hpre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, ha0⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩,
    hl00⟩, hl11⟩, hl22⟩, hl33⟩, hl44⟩,
    hl10⟩, hl20⟩, hl21⟩, hl30⟩, hl31⟩, hl32⟩, hl40⟩, hl41⟩, hl42⟩, hl43⟩
  refine ⟨hS, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp [SOS5.alpha, ha0, ha1, ha2, ha3, ha4]
  · intro k; fin_cases k <;> simp [Mat5x5.toMat, Vec5.toFin] <;> omega
  · intro k i hik; fin_cases k <;> fin_cases i <;> simp [Mat5x5.toMat, Vec5.toFin, *] at hik ⊢
  · intro v
    refine sos_quad_identity (α := fun k : Fin 5 ↦ (s.alpha k.val : ℤ)) fun r c ↦ ?_
    have hr : r.val ∈ ([0, 1, 2, 3, 4] : List Nat) := by fin_cases r <;> simp
    have hc : c.val ∈ ([0, 1, 2, 3, 4] : List Nat) := by fin_cases c <;> simp
    have hrc := (intEq_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hent r.val hr) c.val hc)).symm
    rw [Mat5x5.row_get_eq] at hrc
    rw [hrc, Fin.sum_univ_five]
    simp only [List.foldl_cons, List.foldl_nil, zero_add]
    change _ = (s.alpha 0 : ℤ) * s.L.toMat 0 r * s.L.toMat 0 c +
      (s.alpha 1 : ℤ) * s.L.toMat 1 r * s.L.toMat 1 c +
      (s.alpha 2 : ℤ) * s.L.toMat 2 r * s.L.toMat 2 c +
      (s.alpha 3 : ℤ) * s.L.toMat 3 r * s.L.toMat 3 c +
      (s.alpha 4 : ℤ) * s.L.toMat 4 r * s.L.toMat 4 c
    rw [← Mat5x5.row_get_eq s.L 0 r, ← Mat5x5.row_get_eq s.L 0 c,
      ← Mat5x5.row_get_eq s.L 1 r, ← Mat5x5.row_get_eq s.L 1 c,
      ← Mat5x5.row_get_eq s.L 2 r, ← Mat5x5.row_get_eq s.L 2 c,
      ← Mat5x5.row_get_eq s.L 3 r, ← Mat5x5.row_get_eq s.L 3 c,
      ← Mat5x5.row_get_eq s.L 4 r, ← Mat5x5.row_get_eq s.L 4 c]
    rfl

/-! ### Section 3: Unimodular Split & Block-Determinant `U'`-Only Active-Edge Factoring -/

/-- An integer vector `c : Fin d → ℤ` is *primitive* if `c ≠ 0` and every integer common divisor
`g` with `c = g • v` is `±1`. -/
def IsPrimitiveIntVec {d : ℕ} (c : Fin d → ℤ) : Prop :=
  c ≠ 0 ∧ ∀ (g : ℤ) (v : Fin d → ℤ), c = g • v → g = 1 ∨ g = -1

lemma isPrimitiveIntVec_of_finset_gcd_eq_one {d : ℕ} {c : Fin d → ℤ}
    (hgcd : Finset.univ.gcd (fun i : Fin d ↦ (c i).natAbs) = 1) :
    IsPrimitiveIntVec c := by
  constructor
  · intro h0
    subst h0
    have hdvd0 : (0 : ℕ) ∣ Finset.univ.gcd (fun i : Fin d ↦ ((0 : Fin d → ℤ) i).natAbs) :=
      Finset.dvd_gcd fun _ _ ↦ by simp
    rw [hgcd] at hdvd0
    exact absurd (Nat.eq_zero_of_zero_dvd hdvd0) (by omega)
  · intro g v hgv
    have hdvd : g.natAbs ∣ Finset.univ.gcd (fun i : Fin d ↦ (c i).natAbs) := by
      refine Finset.dvd_gcd fun i _ ↦ ?_
      have hi : c i = g * v i := congrFun hgv i
      rw [hi, Int.natAbs_mul]
      exact dvd_mul_right _ _
    rw [hgcd, Nat.dvd_one] at hdvd
    omega

lemma finset_gcd_eq_one_of_isPrimitiveIntVec {d : ℕ} {c : Fin d → ℤ}
    (hc : IsPrimitiveIntVec c) :
    Finset.univ.gcd (fun i : Fin d ↦ (c i).natAbs) = 1 := by
  set gN : ℕ := Finset.univ.gcd (fun i : Fin d ↦ (c i).natAbs)
  have hdvd : ∀ i : Fin d, (gN : ℤ) ∣ c i := fun i ↦ by
    have h1 : gN ∣ (c i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
    exact Int.ofNat_dvd_left.mpr h1
  choose v hv using hdvd
  have hcv : c = (gN : ℤ) • v := by ext i; exact hv i
  rcases hc.2 (gN : ℤ) v hcv with h1 | hm1 <;> omega

lemma gcd3_eq_finset_gcd (c : Fin 3 → ℤ) :
    Nat.gcd (c 0).natAbs (Nat.gcd (c 1).natAbs (c 2).natAbs) =
      Finset.univ.gcd (fun i : Fin 3 ↦ (c i).natAbs) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by ext x; fin_cases x <;> simp
  rw [huniv]; simp; rfl

lemma gcd4_eq_finset_gcd (c : Fin 4 → ℤ) :
    Nat.gcd (c 0).natAbs (Nat.gcd (c 1).natAbs (Nat.gcd (c 2).natAbs (c 3).natAbs)) =
      Finset.univ.gcd (fun i : Fin 4 ↦ (c i).natAbs) := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by ext x; fin_cases x <;> simp
  rw [huniv]; simp; rfl

lemma gcd5_eq_finset_gcd (c : Fin 5 → ℤ) :
    Nat.gcd (c 0).natAbs (Nat.gcd (c 1).natAbs
      (Nat.gcd (c 2).natAbs (Nat.gcd (c 3).natAbs (c 4).natAbs))) =
      Finset.univ.gcd (fun i : Fin 5 ↦ (c i).natAbs) := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by ext x; fin_cases x <;> simp
  rw [huniv]; simp; rfl

lemma gcd6_eq_finset_gcd (c : Fin 6 → ℤ) :
    Nat.gcd (c 0).natAbs (Nat.gcd (c 1).natAbs (Nat.gcd (c 2).natAbs
      (Nat.gcd (c 3).natAbs (Nat.gcd (c 4).natAbs (c 5).natAbs)))) =
      Finset.univ.gcd (fun i : Fin 6 ↦ (c i).natAbs) := by
  have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by ext x; fin_cases x <;> simp
  rw [huniv]; simp; rfl

/-- Every primitive integer vector `c ∈ ℤ^{m+1}` admits a unimodular split `(U₀, V₀, s₀)` with
`U₀ *ᵥ c = 0`, `s₀ ⬝ᵥ c = 1`, `U₀ * V₀ = 1`, and `V₀ * U₀ + c s₀ᵀ = 1`. -/
lemma exists_unimodular_split {m : ℕ} {c : Fin (m + 1) → ℤ} (hc : IsPrimitiveIntVec c) :
    ∃ (U₀ : Matrix (Fin m) (Fin (m + 1)) ℤ)
      (V₀ : Matrix (Fin (m + 1)) (Fin m) ℤ)
      (s₀ : Fin (m + 1) → ℤ),
      U₀ *ᵥ c = 0 ∧
      s₀ ⬝ᵥ c = 1 ∧
      U₀ * V₀ = 1 ∧
      V₀ * U₀ + Matrix.of (fun i j ↦ c i * s₀ j) = 1 := by
  let Nc : Submodule ℤ (Fin (m + 1) → ℤ) :=
    { carrier := {y | ∃ q : ℚ, ∀ s : Fin (m + 1), (y s : ℚ) = q * (c s : ℚ)}
      add_mem' := by
        rintro a b ⟨qa, hqa⟩ ⟨qb, hqb⟩
        refine ⟨qa + qb, fun s ↦ ?_⟩
        change ((a s + b s : ℤ) : ℚ) = (qa + qb) * (c s : ℚ)
        push_cast; rw [hqa s, hqb s]; ring
      zero_mem' := ⟨0, fun _ ↦ by simp⟩
      smul_mem' := by
        rintro k a ⟨qa, hqa⟩
        refine ⟨(k : ℚ) * qa, fun s ↦ ?_⟩
        change ((k * a s : ℤ) : ℚ) = ((k : ℚ) * qa) * (c s : ℚ)
        push_cast; rw [hqa s]; ring }
  have hsat : IsSaturatedIntSubmodule Nc := by
    intro k y hk ⟨q, hq⟩
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    refine ⟨q / (k : ℚ), fun s ↦ ?_⟩
    have hks : (k : ℚ) * (y s : ℚ) = q * (c s : ℚ) := by simpa using hq s
    calc
      (y s : ℚ) = ((k : ℚ) * (y s : ℚ)) / (k : ℚ) := (mul_div_cancel_left₀ _ hkQ).symm
      _ = (q / (k : ℚ)) * (c s : ℚ) := by rw [hks, div_mul_eq_mul_div]
  rcases exists_basis_of_saturated Nc hsat with ⟨k₀, hk₀, bM, hNc_eq⟩
  have hc_mem : c ∈ Nc := ⟨1, fun _ ↦ by ring⟩
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    have h0 : k₀ = 0 := by omega
    subst h0
    rw [hNc_eq] at hc_mem
    have hempty : Set.range (fun r : Fin 0 ↦ bM (Fin.castLE hk₀ r)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨r, _⟩ ↦ Fin.elim0 r
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hc_mem
    exact hc.1 hc_mem
  have hk₀_le1 : k₀ ≤ 1 := by
    let vQ : Fin k₀ → (Fin (m + 1) → ℚ) := fun r s ↦ (bM (Fin.castLE hk₀ r) s : ℚ)
    have hvQ_li : LinearIndependent ℚ vQ := by
      have hbQ := (fieldBasisOfIntBasis ℚ bM).linearIndependent.comp _ (Fin.castLE_injective hk₀)
      have heq : ((fieldBasisOfIntBasis ℚ bM : Fin (m + 1) → Fin (m + 1) → ℚ) ∘
          Fin.castLE hk₀) = vQ := by ext r s; simp [vQ]
      rwa [heq] at hbQ
    let cQ : Fin (m + 1) → ℚ := fun s ↦ (c s : ℚ)
    have hspan : Submodule.span ℚ (Set.range vQ) ≤ Submodule.span ℚ ({cQ} : Set _) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hmem : bM (Fin.castLE hk₀ r) ∈ Nc := by
        rw [hNc_eq]; exact Submodule.subset_span ⟨r, rfl⟩
      rcases hmem with ⟨q, hq⟩
      have h_eq : vQ r = q • cQ := by ext s; simpa [vQ, cQ] using hq s
      rw [h_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hdim1 : Module.finrank ℚ (Submodule.span ℚ (Set.range vQ)) = k₀ := by
      simpa using finrank_span_eq_card hvQ_li
    have hdim2 : Module.finrank ℚ (Submodule.span ℚ (Set.range vQ)) ≤ 1 :=
      le_trans (Submodule.finrank_mono hspan)
        (le_trans (finrank_span_le_card ({cQ} : Set _)) (by simp))
    omega
  have hk1 : k₀ = 1 := by omega
  subst hk1
  have hrange : Set.range (fun r : Fin 1 ↦ bM (Fin.castLE hk₀ r)) = {bM 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : Fin.castLE hk₀ r = 0 := by ext; fin_cases r; rfl
      rw [hr0]
    · rintro rfl
      exact ⟨0, congrArg bM (by ext; rfl)⟩
  rw [hrange] at hNc_eq
  rw [hNc_eq] at hc_mem
  rcases Submodule.mem_span_singleton.mp hc_mem with ⟨g, hg_eq⟩
  rcases int_basis_dual_identities bM with ⟨hBA, hAB⟩
  let A_mat : Fin (m + 1) → Fin (m + 1) → ℤ := fun i j ↦ bM i j
  let B_mat : Fin (m + 1) → Fin (m + 1) → ℤ := fun j i ↦ bM.repr (Pi.single j 1) i
  have hgc : c = g • bM 0 := hg_eq.symm
  rcases hc.2 g (bM 0) hgc with rfl | rfl
  · simp only [one_smul] at hgc
    let U₀ : Matrix (Fin m) (Fin (m + 1)) ℤ := Matrix.of fun r j ↦ B_mat j r.succ
    let V₀ : Matrix (Fin (m + 1)) (Fin m) ℤ := Matrix.of fun j r ↦ A_mat r.succ j
    let s₀ : Fin (m + 1) → ℤ := fun j ↦ B_mat j 0
    refine ⟨U₀, V₀, s₀, ?_, ?_, ?_, ?_⟩
    · ext r
      have h0 := hBA 0 r.succ
      simp only [(Fin.succ_ne_zero r).symm, ↓reduceIte] at h0
      rw [hgc]; simpa [U₀, B_mat, A_mat, Matrix.mulVec, dotProduct] using h0
    · rw [hgc]; simpa [s₀, B_mat, A_mat, dotProduct] using hBA 0 0
    · ext r r'
      have h0 := hBA r'.succ r.succ
      simp only [Fin.succ_inj] at h0
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [U₀, V₀, B_mat, A_mat, eq_comm] using h0
    · ext j j'
      have h := hAB j' j
      rw [Fin.sum_univ_succ] at h
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, U₀, V₀, s₀]
      have hsum : (∑ x : Fin m, A_mat x.succ j * B_mat j' x.succ) =
          ∑ x : Fin m, B_mat j' x.succ * A_mat x.succ j :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsum, hgc]
      have h' : B_mat j' 0 * bM 0 j + ∑ x : Fin m, B_mat j' x.succ * A_mat x.succ j =
          if j = j' then 1 else 0 := by simpa [B_mat, A_mat, eq_comm] using h
      linarith
  · have hc_neg : c = -bM 0 := by simpa using hgc
    let U₀ : Matrix (Fin m) (Fin (m + 1)) ℤ := Matrix.of fun r j ↦ B_mat j r.succ
    let V₀ : Matrix (Fin (m + 1)) (Fin m) ℤ := Matrix.of fun j r ↦ A_mat r.succ j
    let s₀ : Fin (m + 1) → ℤ := fun j ↦ -B_mat j 0
    refine ⟨U₀, V₀, s₀, ?_, ?_, ?_, ?_⟩
    · ext r
      have h0 := hBA 0 r.succ
      simp only [(Fin.succ_ne_zero r).symm, ↓reduceIte] at h0
      simp only [U₀, Matrix.mulVec, dotProduct, Matrix.of_apply, hc_neg, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib, Pi.zero_apply]
      change -(∑ j : Fin (m + 1), B_mat j r.succ * A_mat 0 j) = 0
      rw [h0, neg_zero]
    · have h0 := hBA 0 0
      simp only [↓reduceIte] at h0
      simp only [s₀, dotProduct, hc_neg, Pi.neg_apply, neg_mul_neg]
      exact h0
    · ext r r'
      have h0 := hBA r'.succ r.succ
      simp only [Fin.succ_inj] at h0
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [U₀, V₀, B_mat, A_mat, eq_comm] using h0
    · ext j j'
      have h := hAB j' j
      rw [Fin.sum_univ_succ] at h
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, U₀, V₀, s₀]
      have hsum : (∑ x : Fin m, A_mat x.succ j * B_mat j' x.succ) =
          ∑ x : Fin m, B_mat j' x.succ * A_mat x.succ j :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsum, hc_neg]
      have h' : B_mat j' 0 * bM 0 j + ∑ x : Fin m, B_mat j' x.succ * A_mat x.succ j =
          if j = j' then 1 else 0 := by simpa [B_mat, A_mat, eq_comm] using h
      simp only [Pi.neg_apply]
      linarith

/-- **Block-Determinant Identity for Unimodular Hyperplane Splits**:
if `(U₀, V₀, s₀)` is a unimodular split along `c : Fin (m + 1) → ℤ` and `G * adj = dG • 1` with
`\det G = dG ≠ 0`, then `\det(U₀ * G * U₀ᵀ) = c ⬝ᵥ (adj *ᵥ c)`. -/
lemma det_unimodular_split_gram {m : ℕ}
    {U₀ : Matrix (Fin m) (Fin (m + 1)) ℤ}
    {V₀ : Matrix (Fin (m + 1)) (Fin m) ℤ}
    {s₀ c : Fin (m + 1) → ℤ}
    (hUc : U₀ *ᵥ c = 0)
    (hsc : s₀ ⬝ᵥ c = 1)
    (hUV : U₀ * V₀ = 1)
    (hVU : V₀ * U₀ + Matrix.of (fun i j ↦ c i * s₀ j) = 1)
    {G adj : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {dG : ℤ}
    (hdG_nz : dG ≠ 0)
    (hdetG : Matrix.det G = dG)
    (hGadj : G * adj = dG • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)) :
    Matrix.det (U₀ * G * U₀ᵀ) = c ⬝ᵥ (adj *ᵥ c) := by
  let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  let P : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := Matrix.of fun row col ↦
    match row with
    | Sum.inl i => U₀ i (e col)
    | Sum.inr _ => s₀ (e col)
  let Q : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := Matrix.of fun row col ↦
    match col with
    | Sum.inl j => V₀ (e row) j
    | Sum.inr _ => c (e row)
  let R : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := Matrix.of fun row col ↦
    match col with
    | Sum.inl j => U₀ j (e row)
    | Sum.inr _ => (adj *ᵥ c) (e row)
  let Ge : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := G.submatrix e e
  have hdetGe : Matrix.det Ge = dG := by
    dsimp [Ge]; rw [Matrix.det_submatrix_equiv_self e, hdetG]
  have hQP : Q * P = 1 := by
    ext row col
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    have hrowcol := congrFun (congrFun hVU (e row)) (e col)
    simp only [P, Q, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      e.injective.eq_iff] at hrowcol ⊢
    exact hrowcol
  have hdetQP : Matrix.det Q * Matrix.det P = 1 := by
    rw [← Matrix.det_mul, hQP, Matrix.det_one]
  have hdet_eq : Matrix.det P = Matrix.det Q := by
    have h1 : (Matrix.det Q).natAbs * (Matrix.det P).natAbs = 1 := by
      rw [← Int.natAbs_mul, hdetQP]; rfl
    have ha : (Matrix.det Q).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h1
    rcases Int.natAbs_eq_iff.mp ha with hq1 | hqm1
    · rw [hq1] at hdetQP ⊢; push_cast at hdetQP ⊢; linarith
    · rw [hqm1] at hdetQP ⊢; push_cast at hdetQP ⊢; linarith
  have hQTR_eq : Qᵀ * R = Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ)
      (Matrix.of fun i _ ↦ ∑ k : Fin (m + 1), V₀ k i * (adj *ᵥ c) k)
      0 (Matrix.of fun _ _ ↦ c ⬝ᵥ (adj *ᵥ c)) := by
    ext row col
    cases row with
    | inl i =>
      cases col with
      | inl j =>
        rw [Matrix.mul_apply, Matrix.fromBlocks_apply₁₁]
        have hs : (∑ a : Fin m ⊕ Fin 1, Qᵀ (Sum.inl i) a * R a (Sum.inl j)) =
            ∑ k : Fin (m + 1), V₀ k i * U₀ j k :=
          e.sum_comp (fun k : Fin (m + 1) ↦ V₀ k i * U₀ j k)
        rw [hs]
        have hij := congrFun (congrFun hUV j) i
        simp only [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] at hij ⊢
        exact hij
      | inr u =>
        rw [Matrix.mul_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
        exact e.sum_comp (fun k : Fin (m + 1) ↦ V₀ k i * (adj *ᵥ c) k)
    | inr u =>
      cases col with
      | inl j =>
        rw [Matrix.mul_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hs : (∑ a : Fin m ⊕ Fin 1, Qᵀ (Sum.inr u) a * R a (Sum.inl j)) =
            ∑ k : Fin (m + 1), c k * U₀ j k :=
          e.sum_comp (fun k : Fin (m + 1) ↦ c k * U₀ j k)
        rw [hs]
        have hj := congrFun hUc j
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
      | inr v =>
        rw [Matrix.mul_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        exact e.sum_comp (fun k : Fin (m + 1) ↦ c k * (adj *ᵥ c) k)
  have hdet_QTR : Matrix.det Q * Matrix.det R = c ⬝ᵥ (adj *ᵥ c) := by
    have h1 := congrArg Matrix.det hQTR_eq
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul, Matrix.det_fin_one] at h1
    simpa using h1
  have hGadj_c : G *ᵥ (adj *ᵥ c) = dG • c := by
    rw [Matrix.mulVec_mulVec, hGadj, Matrix.smul_mulVec, Matrix.one_mulVec]
  set ac : Fin (m + 1) → ℤ := adj *ᵥ c
  have hGac : ∀ k : Fin (m + 1), (∑ l : Fin (m + 1), G k l * ac l) = dG * c k := fun k ↦ by
    have hk := congrFun hGadj_c k
    simpa [ac, Matrix.mulVec, dotProduct] using hk
  have hPGR_eq : P * Ge * R = Matrix.fromBlocks (U₀ * G * U₀ᵀ) 0
      (Matrix.of fun _ j ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), s₀ k * G k l * U₀ j l)
      (Matrix.of fun _ _ ↦ dG) := by
    ext row col
    cases row with
    | inl i =>
      cases col with
      | inl j =>
        rw [Matrix.mul_apply, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply]
        have hs1 : (∑ b : Fin m ⊕ Fin 1, (P * Ge) (Sum.inl i) b * R b (Sum.inl j)) =
            ∑ l : Fin (m + 1), (∑ a : Fin m ⊕ Fin 1, U₀ i (e a) * G (e a) l) * U₀ j l := by
          symm
          convert (e.sum_comp (fun l : Fin (m + 1) ↦
            (∑ a : Fin m ⊕ Fin 1, U₀ i (e a) * G (e a) l) * U₀ j l)).symm using 1
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.mul_apply]; rfl
        rw [hs1]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mul_apply, Matrix.transpose_apply]
        congr 1
        exact e.sum_comp (fun k : Fin (m + 1) ↦ U₀ i k * G k l)
      | inr v =>
        rw [Matrix.mul_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hs1 : (∑ b : Fin m ⊕ Fin 1, (P * Ge) (Sum.inl i) b * R b (Sum.inr v)) =
            ∑ l : Fin (m + 1), (∑ k : Fin (m + 1), U₀ i k * G k l) * ac l := by
          trans (∑ b : Fin m ⊕ Fin 1, (∑ k : Fin (m + 1), U₀ i k * G k (e b)) * ac (e b))
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.mul_apply]
            have ha := e.sum_comp (fun k : Fin (m + 1) ↦ U₀ i k * G k (e b))
            exact congrArg (· * ac (e b)) ha
          · exact e.sum_comp (fun l : Fin (m + 1) ↦ (∑ k : Fin (m + 1), U₀ i k * G k l) * ac l)
        rw [hs1]
        calc
          ∑ l : Fin (m + 1), (∑ k : Fin (m + 1), U₀ i k * G k l) * ac l
            = ∑ k : Fin (m + 1), U₀ i k * (∑ l : Fin (m + 1), G k l * ac l) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = dG * (U₀ *ᵥ c) i := by
                simp_rw [hGac]
                rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 0 := by rw [hUc]; simp
    | inr u =>
      cases col with
      | inl j =>
        rw [Matrix.mul_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
        trans (∑ l : Fin (m + 1), (∑ k : Fin (m + 1), s₀ k * G k l) * U₀ j l)
        · trans (∑ b : Fin m ⊕ Fin 1, (∑ k : Fin (m + 1), s₀ k * G k (e b)) * U₀ j (e b))
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.mul_apply]
            exact congrArg (· * U₀ j (e b)) (e.sum_comp (fun k : Fin (m + 1) ↦ s₀ k * G k (e b)))
          · exact e.sum_comp (fun l : Fin (m + 1) ↦ (∑ k : Fin (m + 1), s₀ k * G k l) * U₀ j l)
        · simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
      | inr v =>
        rw [Matrix.mul_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        have hs1 : (∑ b : Fin m ⊕ Fin 1, (P * Ge) (Sum.inr u) b * R b (Sum.inr v)) =
            ∑ l : Fin (m + 1), (∑ k : Fin (m + 1), s₀ k * G k l) * ac l := by
          trans (∑ b : Fin m ⊕ Fin 1, (∑ k : Fin (m + 1), s₀ k * G k (e b)) * ac (e b))
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.mul_apply]
            exact congrArg (· * ac (e b)) (e.sum_comp (fun k : Fin (m + 1) ↦ s₀ k * G k (e b)))
          · exact e.sum_comp (fun l : Fin (m + 1) ↦ (∑ k : Fin (m + 1), s₀ k * G k l) * ac l)
        rw [hs1]
        calc
          ∑ l : Fin (m + 1), (∑ k : Fin (m + 1), s₀ k * G k l) * ac l
            = ∑ k : Fin (m + 1), s₀ k * (∑ l : Fin (m + 1), G k l * ac l) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = dG * (s₀ ⬝ᵥ c) := by
                simp_rw [hGac]
                rw [dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = dG := by rw [hsc, mul_one]
  have hdet_PGR : Matrix.det (U₀ * G * U₀ᵀ) * dG = (c ⬝ᵥ (adj *ᵥ c)) * dG := by
    have h1 := congrArg Matrix.det hPGR_eq
    rw [Matrix.det_mul, Matrix.det_mul, hdetGe, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fin_one, Matrix.of_apply] at h1
    calc
      Matrix.det (U₀ * G * U₀ᵀ) * dG = Matrix.det P * dG * Matrix.det R := h1.symm
      _ = (Matrix.det Q * Matrix.det R) * dG := by rw [hdet_eq]; ring
      _ = (c ⬝ᵥ (adj *ᵥ c)) * dG := by rw [hdet_QTR]
  exact mul_right_cancel₀ hdG_nz hdet_PGR

/-- **`U'`-Only Unimodular Factoring Theorem**:
if `c ∈ ℤ^{m+1}` is primitive, `G * adj = dG • 1` with `\det G = dG > 0`, and
`U' : Matrix (Fin m) (Fin (m + 1)) ℤ` satisfies `U' *ᵥ c = 0` and
`\det(U' * G * U'ᵀ) = c ⬝ᵥ (adj *ᵥ c) > 0`, then there exists
`V' : Matrix (Fin (m + 1)) (Fin m) ℤ` and `s₀ : Fin (m + 1) → ℤ` such that `U' * V' = 1`,
`V' * U' + c s₀ᵀ = 1`, and for any `A` with `A *ᵥ c = 0`, `(A * V') * U' = A`. -/
theorem unimodular_factor_of_det_eq_quad_adj {m : ℕ}
    {c : Fin (m + 1) → ℤ} (hc : IsPrimitiveIntVec c)
    {G adj : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {dG : ℤ}
    (hdG_nz : dG ≠ 0) (hdetG : Matrix.det G = dG)
    (hGadj : G * adj = dG • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))
    {U' : Matrix (Fin m) (Fin (m + 1)) ℤ}
    (hU'c : U' *ᵥ c = 0)
    (hq_pos : 0 < c ⬝ᵥ (adj *ᵥ c))
    (hdetU' : Matrix.det (U' * G * U'ᵀ) = c ⬝ᵥ (adj *ᵥ c)) :
    ∃ (V' : Matrix (Fin (m + 1)) (Fin m) ℤ) (s₀ : Fin (m + 1) → ℤ),
      U' * V' = 1 ∧
      s₀ ⬝ᵥ c = 1 ∧
      V' * U' + Matrix.of (fun i j ↦ c i * s₀ j) = 1 := by
  rcases exists_unimodular_split hc with ⟨U₀, V₀, s₀, hU₀c, hs₀c, hU₀V₀, hV₀U₀⟩
  have hdetU₀ := det_unimodular_split_gram hU₀c hs₀c hU₀V₀ hV₀U₀ hdG_nz hdetG hGadj
  let M : Matrix (Fin m) (Fin m) ℤ := U' * V₀
  have hU'_eq : U' = M * U₀ := by
    calc
      U' = U' * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) := (Matrix.mul_one U').symm
      _ = U' * (V₀ * U₀ + Matrix.of (fun i j ↦ c i * s₀ j)) := by rw [hV₀U₀]
      _ = M * U₀ + U' * Matrix.of (fun i j ↦ c i * s₀ j) := by
            rw [Matrix.mul_add, Matrix.mul_assoc]
      _ = M * U₀ := by
            have hzero : U' * Matrix.of (fun i j ↦ c i * s₀ j) = 0 := by
              ext i j
              simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
              calc
                ∑ k : Fin (m + 1), U' i k * (c k * s₀ j)
                  = (∑ k : Fin (m + 1), U' i k * c k) * s₀ j := by
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun k _ ↦ by ring
                _ = (U' *ᵥ c) i * s₀ j := rfl
                _ = 0 := by rw [hU'c]; simp
            rw [hzero, add_zero]
  have hdetM_sq : Matrix.det M * Matrix.det M = 1 := by
    have h1 : U' * G * U'ᵀ = M * (U₀ * G * U₀ᵀ) * Mᵀ := by
      rw [hU'_eq, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have h2 := congrArg Matrix.det h1
    rw [hdetU', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetU₀] at h2
    have h3 : (Matrix.det M * Matrix.det M) * (c ⬝ᵥ (adj *ᵥ c)) = 1 * (c ⬝ᵥ (adj *ᵥ c)) := by
      linarith
    exact mul_right_cancel₀ (ne_of_gt hq_pos) h3
  let M_inv : Matrix (Fin m) (Fin m) ℤ := Matrix.det M • Matrix.adjugate M
  have hMM : M * M_inv = 1 := by
    dsimp [M_inv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdetM_sq, one_smul]
  have hM_invM : M_inv * M = 1 := by
    dsimp [M_inv]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdetM_sq, one_smul]
  let V' : Matrix (Fin (m + 1)) (Fin m) ℤ := V₀ * M_inv
  refine ⟨V', s₀, ?_, hs₀c, ?_⟩
  · dsimp [V', M]
    calc
      U' * (V₀ * M_inv) = (U' * V₀) * M_inv := (Matrix.mul_assoc _ _ _).symm
      _ = 1 := hMM
  · dsimp [V']
    rw [hU'_eq]
    calc
      (V₀ * M_inv) * (M * U₀) + Matrix.of (fun i j ↦ c i * s₀ j)
        = V₀ * ((M_inv * M) * U₀) + Matrix.of (fun i j ↦ c i * s₀ j) := by
            simp only [Matrix.mul_assoc]
      _ = V₀ * U₀ + Matrix.of (fun i j ↦ c i * s₀ j) := by rw [hM_invM, Matrix.one_mul]
      _ = 1 := hV₀U₀

end TruthMines.LonelyRunnerCodimensionFour
