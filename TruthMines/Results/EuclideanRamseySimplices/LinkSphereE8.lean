module

public import TruthMines.Results.EuclideanRamseySimplices.HarmonicCapBound

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 240-Vertex `E_8` Root Shell on `S⁷` and Recursive Gosset Cap Bounds (`k = 4..9`)

Constructs the `240 = 128 + 112` minimal vectors of the `E_8` root lattice normalized onto
`S⁷ ⊂ ℝ⁸` (`e8Sphere8D`), proves algebraically that distinct pairwise inner products lie in
`{-1, -1/2, 0, 1/2}`, and applies the recursive `HarmonicTensors` cap-projection tower
(`HarmonicCapBound`) to establish `IsSphericalCliqueFreeCode m 240 e8Sphere8D A_m` for
`(m, A_m) ∈ {(3, 32), (4, 56), (5, 80), (6, 112), (7, 156), (8, 192)}`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

noncomputable section

open scoped BigOperators
open TruthMines.Core.Geometry.EuclideanPeriodization

/-! ## Section 1: Explicit 240-Vector `E_8` Minimal Shell Construction -/

def e8Pair28 : Fin 28 → Fin 8 × Fin 8
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (0, 4)
  | ⟨4, _⟩ => (0, 5)
  | ⟨5, _⟩ => (0, 6)
  | ⟨6, _⟩ => (0, 7)
  | ⟨7, _⟩ => (1, 2)
  | ⟨8, _⟩ => (1, 3)
  | ⟨9, _⟩ => (1, 4)
  | ⟨10, _⟩ => (1, 5)
  | ⟨11, _⟩ => (1, 6)
  | ⟨12, _⟩ => (1, 7)
  | ⟨13, _⟩ => (2, 3)
  | ⟨14, _⟩ => (2, 4)
  | ⟨15, _⟩ => (2, 5)
  | ⟨16, _⟩ => (2, 6)
  | ⟨17, _⟩ => (2, 7)
  | ⟨18, _⟩ => (3, 4)
  | ⟨19, _⟩ => (3, 5)
  | ⟨20, _⟩ => (3, 6)
  | ⟨21, _⟩ => (3, 7)
  | ⟨22, _⟩ => (4, 5)
  | ⟨23, _⟩ => (4, 6)
  | ⟨24, _⟩ => (4, 7)
  | ⟨25, _⟩ => (5, 6)
  | ⟨26, _⟩ => (5, 7)
  | ⟨27, _⟩ => (6, 7)
  | ⟨_ + 28, h⟩ => False.elim (by omega)

private theorem e8Pair28_lt : ∀ p : Fin 28, (e8Pair28 p).1 < (e8Pair28 p).2 := by
  decide

private theorem e8Pair28_inj : ∀ {p q : Fin 28}, e8Pair28 p = e8Pair28 q → p = q := by
  decide

@[inline] def signInt (b : Bool) : ℤ := if b then -1 else 1

private theorem signInt_sq (b : Bool) : (signInt b) ^ 2 = 1 := by
  cases b <;> rfl

private theorem signInt_pm (b : Bool) : signInt b = 1 ∨ signInt b = -1 := by
  cases b <;> simp [signInt]

private theorem signInt_xor (a b : Bool) : signInt (xor a b) = signInt a * signInt b := by
  cases a <;> cases b <;> rfl

def e8HalfSpinBit (m : ℕ) (k : Fin 8) : Bool :=
  if k.1 < 7 then m.testBit k.1
  else xor (m.testBit 0) (xor (m.testBit 1) (xor (m.testBit 2)
    (xor (m.testBit 3) (xor (m.testBit 4) (xor (m.testBit 5) (m.testBit 6))))))

def e8Type1Vec (m : ℕ) (hm : m < 112) (k : Fin 8) : ℤ :=
  let p := e8Pair28 ⟨m / 4, by omega⟩
  let s1 := signInt ((m % 4).testBit 0)
  let s2 := signInt ((m % 4).testBit 1)
  2 * ((if k = p.1 then s1 else 0) + (if k = p.2 then s2 else 0))

/-- Unnormalized integer `E_8` minimal vectors in `ℤ⁸` of Euclidean squared norm `8`:
indices `0..127` are even-sign `(±1)⁸` vectors, and indices `128..239` are `(±2, ±2, 0⁶)` vectors. -/
def e8IntVec (i : Fin 240) (k : Fin 8) : ℤ :=
  if h : i.1 < 128 then signInt (e8HalfSpinBit i.1 k)
  else e8Type1Vec (i.1 - 128) (by omega) k

/-- The 240 unit vectors of the `E_8` minimal shell on `S⁷ ⊂ ℝ⁸`. -/
def e8Sphere8D (i : Fin 240) : Space 8 :=
  WithLp.toLp 2 (fun k : Fin 8 => (e8IntVec i k : ℝ) / Real.sqrt 8)

def e8NonEdges : List ℝ := [-1, -1 / 2, 0]

/-! ## Section 2: Squared Norm `8`, Injectivity, and `4 ∣ ⟨u, v⟩` -/

private theorem e8Type1Vec_norm_sq (m : ℕ) (hm : m < 112) :
    (∑ k : Fin 8, (e8Type1Vec m hm k) ^ 2) = 8 := by
  let p : Fin 28 := ⟨m / 4, by omega⟩
  have hne : (e8Pair28 p).1 ≠ (e8Pair28 p).2 := (e8Pair28_lt p).ne
  have hsq : ∀ k : Fin 8, (e8Type1Vec m hm k) ^ 2 =
      (if k = (e8Pair28 p).1 then 4 else 0) + (if k = (e8Pair28 p).2 then 4 else 0) := by
    intro k
    change (2 * ((if k = (e8Pair28 p).1 then signInt ((m % 4).testBit 0) else 0) +
                 (if k = (e8Pair28 p).2 then signInt ((m % 4).testBit 1) else 0))) ^ 2 = _
    by_cases h1 : k = (e8Pair28 p).1
    · subst h1
      simp only [↓reduceIte, hne, add_zero]
      have hs := signInt_sq ((m % 4).testBit 0)
      linarith
    · by_cases h2 : k = (e8Pair28 p).2
      · subst h2
        simp only [h1, ↓reduceIte, zero_add]
        have hs := signInt_sq ((m % 4).testBit 1)
        linarith
      · simp [h1, h2]
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

private theorem e8IntVec_norm_sq (i : Fin 240) :
    (∑ k : Fin 8, (e8IntVec i k) ^ 2) = 8 := by
  by_cases h : i.1 < 128
  · simp [e8IntVec, h, signInt_sq]
  · simp only [e8IntVec, h, ↓reduceDIte]
    exact e8Type1Vec_norm_sq (i.1 - 128) (by omega)

private theorem nat_eq_of_lt_128_testBit {a b : ℕ} (ha : a < 128) (hb : b < 128)
    (h : ∀ r < 7, a.testBit r = b.testBit r) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 7
  · exact h r hr
  · have h2 : 128 = 2 ^ 7 := by norm_num
    have ha' : a < 2 ^ r := lt_of_lt_of_le (h2 ▸ ha) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hb' : b < 2 ^ r := lt_of_lt_of_le (h2 ▸ hb) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow ha', Nat.testBit_lt_two_pow hb']

private theorem e8IntVec_inj : Function.Injective e8IntVec := by
  intro i j hij
  have hfun : ∀ k : Fin 8, e8IntVec i k = e8IntVec j k := congr_fun hij
  by_cases hi : i.1 < 128 <;> by_cases hj : j.1 < 128
  · refine Fin.ext (nat_eq_of_lt_128_testBit hi hj fun r hr => ?_)
    have hk := hfun ⟨r, by omega⟩
    simp only [e8IntVec, hi, hj, ↓reduceDIte, e8HalfSpinBit, hr, ↓reduceIte] at hk
    cases hbi : i.1.testBit r <;> cases hbj : j.1.testBit r <;> simp [signInt, hbi, hbj] at hk
    · rfl
    · rfl
  · exfalso
    have hk := hfun 0
    simp only [e8IntVec, hi, hj, ↓reduceDIte] at hk
    have hodd : ¬ (2 : ℤ) ∣ signInt (e8HalfSpinBit i.1 0) := by
      rcases signInt_pm (e8HalfSpinBit i.1 0) with h1 | h1 <;> rw [h1] <;> norm_num
    have heven : (2 : ℤ) ∣ e8Type1Vec (j.1 - 128) (by omega) 0 := ⟨_, rfl⟩
    rw [hk] at hodd
    exact hodd heven
  · exfalso
    have hk := hfun 0
    simp only [e8IntVec, hi, hj, ↓reduceDIte] at hk
    have hodd : ¬ (2 : ℤ) ∣ signInt (e8HalfSpinBit j.1 0) := by
      rcases signInt_pm (e8HalfSpinBit j.1 0) with h1 | h1 <;> rw [h1] <;> norm_num
    have heven : (2 : ℤ) ∣ e8Type1Vec (i.1 - 128) (by omega) 0 := ⟨_, rfl⟩
    rw [← hk] at hodd
    exact hodd heven
  · set m1 := i.1 - 128
    set m2 := j.1 - 128
    have hm1 : m1 < 112 := by omega
    have hm2 : m2 < 112 := by omega
    have hk_eq : ∀ k : Fin 8, e8Type1Vec m1 hm1 k = e8Type1Vec m2 hm2 k := by
      intro k; have h := hfun k; simpa [e8IntVec, hi, hj, m1, m2] using h
    let p1 : Fin 28 := ⟨m1 / 4, by omega⟩
    let p2 : Fin 28 := ⟨m2 / 4, by omega⟩
    have hlt1 := e8Pair28_lt p1
    have hlt2 := e8Pair28_lt p2
    have hnz : ∀ (m : ℕ) (hm : m < 112) (k : Fin 8),
        let p : Fin 28 := ⟨m / 4, by omega⟩
        e8Type1Vec m hm k ≠ 0 ↔ k = (e8Pair28 p).1 ∨ k = (e8Pair28 p).2 := by
      intro m hm k p
      have hlt := e8Pair28_lt p
      change 2 * ((if k = (e8Pair28 p).1 then signInt ((m % 4).testBit 0) else 0) +
                  (if k = (e8Pair28 p).2 then signInt ((m % 4).testBit 1) else 0)) ≠ 0 ↔ _
      by_cases h1 : k = (e8Pair28 p).1
      · subst h1
        simp only [↓reduceIte, hlt.ne, add_zero, true_or, iff_true]
        rcases signInt_pm ((m % 4).testBit 0) with hs | hs <;> rw [hs] <;> omega
      · by_cases h2 : k = (e8Pair28 p).2
        · subst h2
          simp only [h1, ↓reduceIte, zero_add, or_true, iff_true]
          rcases signInt_pm ((m % 4).testBit 1) with hs | hs <;> rw [hs] <;> omega
        · simp [h1, h2]
    have hp_set : ∀ k : Fin 8,
        (k = (e8Pair28 p1).1 ∨ k = (e8Pair28 p1).2) ↔ (k = (e8Pair28 p2).1 ∨ k = (e8Pair28 p2).2) := by
      intro k
      have h1 : e8Type1Vec m1 hm1 k ≠ 0 ↔ k = (e8Pair28 p1).1 ∨ k = (e8Pair28 p1).2 := hnz m1 hm1 k
      have h2 : e8Type1Vec m2 hm2 k ≠ 0 ↔ k = (e8Pair28 p2).1 ∨ k = (e8Pair28 p2).2 := hnz m2 hm2 k
      rw [← h1, ← h2, hk_eq]
    have hp_pair : e8Pair28 p1 = e8Pair28 p2 := by
      have hA := (hp_set (e8Pair28 p1).1).mp (Or.inl rfl)
      have hB := (hp_set (e8Pair28 p1).2).mp (Or.inr rfl)
      have hC := (hp_set (e8Pair28 p2).1).mpr (Or.inl rfl)
      have hD := (hp_set (e8Pair28 p2).2).mpr (Or.inr rfl)
      refine Prod.ext ?_ ?_
      · rcases hA with h1 | h1
        · exact h1
        · rcases hC with h2 | h2
          · exact h2.symm
          · exfalso
            have hlt1' : ((e8Pair28 p1).1 : ℕ) < ((e8Pair28 p1).2 : ℕ) := hlt1
            have hlt2' : ((e8Pair28 p2).1 : ℕ) < ((e8Pair28 p2).2 : ℕ) := hlt2
            have h1' : ((e8Pair28 p1).1 : ℕ) = ((e8Pair28 p2).2 : ℕ) := congr_arg Fin.val h1
            have h2' : ((e8Pair28 p2).1 : ℕ) = ((e8Pair28 p1).2 : ℕ) := congr_arg Fin.val h2
            omega
      · rcases hB with h1 | h1
        · exfalso
          have hlt1' : ((e8Pair28 p1).1 : ℕ) < ((e8Pair28 p1).2 : ℕ) := hlt1
          have hlt2' : ((e8Pair28 p2).1 : ℕ) < ((e8Pair28 p2).2 : ℕ) := hlt2
          have h1' : ((e8Pair28 p1).2 : ℕ) = ((e8Pair28 p2).1 : ℕ) := congr_arg Fin.val h1
          rcases hD with h2 | h2
          · have h2' : ((e8Pair28 p2).2 : ℕ) = ((e8Pair28 p1).1 : ℕ) := congr_arg Fin.val h2
            omega
          · have h2' : ((e8Pair28 p2).2 : ℕ) = ((e8Pair28 p1).2 : ℕ) := congr_arg Fin.val h2
            omega
        · exact h1
    have hp_eq : p1 = p2 := e8Pair28_inj hp_pair
    have hdiv_eq : m1 / 4 = m2 / 4 := congr_arg Fin.val hp_eq
    have hs0 : signInt ((m1 % 4).testBit 0) = signInt ((m2 % 4).testBit 0) := by
      have h := hk_eq (e8Pair28 p1).1
      unfold e8Type1Vec at h
      change 2 * ((if (e8Pair28 p1).1 = (e8Pair28 p1).1 then _ else _) +
                  (if (e8Pair28 p1).1 = (e8Pair28 p1).2 then _ else _)) =
             2 * ((if (e8Pair28 p1).1 = (e8Pair28 p2).1 then _ else _) +
                  (if (e8Pair28 p1).1 = (e8Pair28 p2).2 then _ else _)) at h
      rw [hp_eq] at h
      simp only [↓reduceIte, hlt2.ne, add_zero] at h
      omega
    have hs1 : signInt ((m1 % 4).testBit 1) = signInt ((m2 % 4).testBit 1) := by
      have h := hk_eq (e8Pair28 p1).2
      unfold e8Type1Vec at h
      change 2 * ((if (e8Pair28 p1).2 = (e8Pair28 p1).1 then _ else _) +
                  (if (e8Pair28 p1).2 = (e8Pair28 p1).2 then _ else _)) =
             2 * ((if (e8Pair28 p1).2 = (e8Pair28 p2).1 then _ else _) +
                  (if (e8Pair28 p1).2 = (e8Pair28 p2).2 then _ else _)) at h
      rw [hp_eq] at h
      have hne' : (e8Pair28 p2).2 ≠ (e8Pair28 p2).1 := hlt2.ne'
      simp only [hne', ↓reduceIte, zero_add] at h
      omega
    have hb0 : (m1 % 4).testBit 0 = (m2 % 4).testBit 0 := by
      cases b1 : (m1 % 4).testBit 0 <;> cases b2 : (m2 % 4).testBit 0 <;>
        simp [signInt, b1, b2] at hs0 <;> rfl
    have hb1 : (m1 % 4).testBit 1 = (m2 % 4).testBit 1 := by
      cases b1 : (m1 % 4).testBit 1 <;> cases b2 : (m2 % 4).testBit 1 <;>
        simp [signInt, b1, b2] at hs1 <;> rfl
    have hmod_eq : m1 % 4 = m2 % 4 := by
      have hr1 : m1 % 4 < 4 := Nat.mod_lt m1 (by omega)
      have hr2 : m2 % 4 < 4 := Nat.mod_lt m2 (by omega)
      apply Nat.eq_of_testBit_eq
      intro r
      by_cases hr : r = 0
      · subst hr; exact hb0
      · by_cases hr' : r = 1
        · subst hr'; exact hb1
        · have h2 : 4 ≤ 2 ^ r := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr1 h2),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hr2 h2)]
    exact Fin.ext (by omega)

private theorem four_dvd_pm_pair {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (4 : ℤ) ∣ (x + y) - (x * y + 1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private theorem e8HalfSpin_prod (m : ℕ) :
    (∏ k : Fin 8, signInt (e8HalfSpinBit m k)) = 1 := by
  rw [Fin.prod_univ_eight]
  dsimp [e8HalfSpinBit]
  simp only [signInt_xor]
  have h0 := signInt_sq (m.testBit 0)
  have h1 := signInt_sq (m.testBit 1)
  have h2 := signInt_sq (m.testBit 2)
  have h3 := signInt_sq (m.testBit 3)
  have h4 := signInt_sq (m.testBit 4)
  have h5 := signInt_sq (m.testBit 5)
  have h6 := signInt_sq (m.testBit 6)
  linear_combination
    (signInt (m.testBit 1) * signInt (m.testBit 2) * signInt (m.testBit 3) *
      signInt (m.testBit 4) * signInt (m.testBit 5) * signInt (m.testBit 6)) ^ 2 * h0 +
    (signInt (m.testBit 2) * signInt (m.testBit 3) * signInt (m.testBit 4) *
      signInt (m.testBit 5) * signInt (m.testBit 6)) ^ 2 * h1 +
    (signInt (m.testBit 3) * signInt (m.testBit 4) * signInt (m.testBit 5) *
      signInt (m.testBit 6)) ^ 2 * h2 +
    (signInt (m.testBit 4) * signInt (m.testBit 5) * signInt (m.testBit 6)) ^ 2 * h3 +
    (signInt (m.testBit 5) * signInt (m.testBit 6)) ^ 2 * h4 +
    (signInt (m.testBit 6)) ^ 2 * h5 + h6

private theorem pm_mul (x y : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private theorem four_dvd_sum_eight_pm (w : Fin 8 → ℤ)
    (hw : ∀ k : Fin 8, w k = 1 ∨ w k = -1) (hprod : (∏ k : Fin 8, w k) = 1) :
    (4 : ℤ) ∣ ∑ k : Fin 8, w k := by
  rw [Fin.sum_univ_eight]
  rw [Fin.prod_univ_eight] at hprod
  have h01 := four_dvd_pm_pair (hw 0) (hw 1)
  have h23 := four_dvd_pm_pair (hw 2) (hw 3)
  have h45 := four_dvd_pm_pair (hw 4) (hw 5)
  have h67 := four_dvd_pm_pair (hw 6) (hw 7)
  have hp01 := pm_mul _ _ (hw 0) (hw 1)
  have hp23 := pm_mul _ _ (hw 2) (hw 3)
  have hp45 := pm_mul _ _ (hw 4) (hw 5)
  have hp67 := pm_mul _ _ (hw 6) (hw 7)
  have h0123 := four_dvd_pm_pair hp01 hp23
  have h4567 := four_dvd_pm_pair hp45 hp67
  have h_all := four_dvd_pm_pair (pm_mul _ _ hp01 hp23) (pm_mul _ _ hp45 hp67)
  have hlin :
      w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 =
      ((w 0 + w 1) - (w 0 * w 1 + 1)) +
      ((w 2 + w 3) - (w 2 * w 3 + 1)) +
      ((w 4 + w 5) - (w 4 * w 5 + 1)) +
      ((w 6 + w 7) - (w 6 * w 7 + 1)) +
      ((w 0 * w 1 + w 2 * w 3) - ((w 0 * w 1) * (w 2 * w 3) + 1)) +
      ((w 4 * w 5 + w 6 * w 7) - ((w 4 * w 5) * (w 6 * w 7) + 1)) +
      (((w 0 * w 1 * (w 2 * w 3)) + (w 4 * w 5 * (w 6 * w 7))) -
        ((w 0 * w 1 * (w 2 * w 3)) * (w 4 * w 5 * (w 6 * w 7)) + 1)) +
      (w 0 * w 1 * w 2 * w 3 * w 4 * w 5 * w 6 * w 7 - 1) + 8 := by ring
  rw [hlin, hprod, sub_self, add_zero]
  refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h01 h23) h45) h67) h0123) h4567) h_all) ?_
  norm_num

private theorem four_dvd_type1_dot_pm (m : ℕ) (hm : m < 112) (v : Fin 8 → ℤ)
    (hv : ∀ k : Fin 8, v k = 1 ∨ v k = -1) :
    (4 : ℤ) ∣ ∑ k : Fin 8, e8Type1Vec m hm k * v k := by
  let p : Fin 28 := ⟨m / 4, by omega⟩
  have hne : (e8Pair28 p).1 ≠ (e8Pair28 p).2 := (e8Pair28_lt p).ne
  have hexp : ∀ k : Fin 8, e8Type1Vec m hm k * v k =
      (if k = (e8Pair28 p).1 then 2 * (signInt ((m % 4).testBit 0) * v k) else 0) +
      (if k = (e8Pair28 p).2 then 2 * (signInt ((m % 4).testBit 1) * v k) else 0) := by
    intro k
    unfold e8Type1Vec
    change 2 * ((if k = (e8Pair28 p).1 then _ else _) + (if k = (e8Pair28 p).2 then _ else _)) * v k = _
    split_ifs <;> ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have h1 := pm_mul _ _ (signInt_pm ((m % 4).testBit 0)) (hv (e8Pair28 p).1)
  have h2 := pm_mul _ _ (signInt_pm ((m % 4).testBit 1)) (hv (e8Pair28 p).2)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

private theorem four_dvd_e8IntVec_dot (i j : Fin 240) :
    (4 : ℤ) ∣ ∑ k : Fin 8, e8IntVec i k * e8IntVec j k := by
  by_cases hi : i.1 < 128 <;> by_cases hj : j.1 < 128
  · simp only [e8IntVec, hi, hj, ↓reduceDIte]
    refine four_dvd_sum_eight_pm _ (fun k => pm_mul _ _ (signInt_pm _) (signInt_pm _)) ?_
    rw [Finset.prod_mul_distrib, e8HalfSpin_prod, e8HalfSpin_prod, mul_one]
  · simp only [e8IntVec, hi, hj, ↓reduceDIte]
    have hcomm : (∑ k : Fin 8, signInt (e8HalfSpinBit i.1 k) * e8Type1Vec (j.1 - 128) (by omega) k) =
        ∑ k : Fin 8, e8Type1Vec (j.1 - 128) (by omega) k * signInt (e8HalfSpinBit i.1 k) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm]
    exact four_dvd_type1_dot_pm _ _ _ (fun k => signInt_pm _)
  · simp only [e8IntVec, hi, hj, ↓reduceDIte]
    exact four_dvd_type1_dot_pm _ _ _ (fun k => signInt_pm _)
  · simp only [e8IntVec, hi, hj, ↓reduceDIte]
    refine Finset.dvd_sum fun k _ => ?_
    unfold e8Type1Vec
    refine ⟨((if k = (e8Pair28 ⟨(i.1 - 128) / 4, by omega⟩).1 then signInt (((i.1 - 128) % 4).testBit 0) else 0) +
             (if k = (e8Pair28 ⟨(i.1 - 128) / 4, by omega⟩).2 then signInt (((i.1 - 128) % 4).testBit 1) else 0)) *
            ((if k = (e8Pair28 ⟨(j.1 - 128) / 4, by omega⟩).1 then signInt (((j.1 - 128) % 4).testBit 0) else 0) +
             (if k = (e8Pair28 ⟨(j.1 - 128) / 4, by omega⟩).2 then signInt (((j.1 - 128) % 4).testBit 1) else 0)), ?_⟩
    ring

/-! ## Section 3: Spherical Half-Code Certification on `S⁷` -/

theorem isSphericalHalfCode_e8Sphere8D :
    IsSphericalHalfCode e8Sphere8D e8NonEdges := by
  have hs8 : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hs8_ne : Real.sqrt 8 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hsq : ‖e8Sphere8D i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      unfold e8Sphere8D
      have hterm : ∀ k : Fin 8, ‖(e8IntVec i k : ℝ) / Real.sqrt 8‖ ^ 2 =
          ((e8IntVec i k : ℝ) ^ 2) * (1 / 8 : ℝ) := by
        intro k
        rw [Real.norm_eq_abs, sq_abs, div_pow, hs8]
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      have hsum : (∑ k : Fin 8, (e8IntVec i k : ℝ) ^ 2) = 8 := by
        exact_mod_cast e8IntVec_norm_sq i
      rw [hsum]; norm_num
    nlinarith [norm_nonneg (e8Sphere8D i)]
  · rcases four_dvd_e8IntVec_dot i j with ⟨q, hq⟩
    have hdiff_pos : 0 < ∑ k : Fin 8, (e8IntVec i k - e8IntVec j k) ^ 2 := by
      by_contra hle
      rw [not_lt] at hle
      have h0 : ∀ k : Fin 8, (e8IntVec i k - e8IntVec j k) ^ 2 = 0 := by
        intro k
        have hnn : ∀ r ∈ (Finset.univ : Finset (Fin 8)), 0 ≤ (e8IntVec i r - e8IntVec j r) ^ 2 :=
          fun r _ => sq_nonneg _
        have hsum0 : (∑ r : Fin 8, (e8IntVec i r - e8IntVec j r) ^ 2) = 0 :=
          le_antisymm hle (Finset.sum_nonneg hnn)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k (Finset.mem_univ k)
      apply hij
      apply e8IntVec_inj
      ext k
      have hk := sq_eq_zero_iff.mp (h0 k)
      omega
    have hsum_nn : 0 ≤ ∑ k : Fin 8, (e8IntVec i k + e8IntVec j k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp_sub : (∑ k : Fin 8, (e8IntVec i k - e8IntVec j k) ^ 2) =
        (∑ k : Fin 8, (e8IntVec i k) ^ 2) + (∑ k : Fin 8, (e8IntVec j k) ^ 2) -
        2 * (∑ k : Fin 8, e8IntVec i k * e8IntVec j k) := by
      have : ∀ k : Fin 8, (e8IntVec i k - e8IntVec j k) ^ 2 =
          (e8IntVec i k) ^ 2 + (e8IntVec j k) ^ 2 - 2 * (e8IntVec i k * e8IntVec j k) :=
        fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hexp_add : (∑ k : Fin 8, (e8IntVec i k + e8IntVec j k) ^ 2) =
        (∑ k : Fin 8, (e8IntVec i k) ^ 2) + (∑ k : Fin 8, (e8IntVec j k) ^ 2) +
        2 * (∑ k : Fin 8, e8IntVec i k * e8IntVec j k) := by
      have : ∀ k : Fin 8, (e8IntVec i k + e8IntVec j k) ^ 2 =
          (e8IntVec i k) ^ 2 + (e8IntVec j k) ^ 2 + 2 * (e8IntVec i k * e8IntVec j k) :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp_sub, e8IntVec_norm_sq i, e8IntVec_norm_sq j, hq] at hdiff_pos
    rw [hexp_add, e8IntVec_norm_sq i, e8IntVec_norm_sq j, hq] at hsum_nn
    have hq_cases : q = 1 ∨ q = -2 ∨ q = -1 ∨ q = 0 := by omega
    have hinner : inner ℝ (e8Sphere8D i) (e8Sphere8D j) = (q : ℝ) / 2 := by
      rw [PiLp.inner_apply]
      unfold e8Sphere8D
      have hterm : ∀ k : Fin 8,
          inner ℝ ((e8IntVec i k : ℝ) / Real.sqrt 8) ((e8IntVec j k : ℝ) / Real.sqrt 8) =
            ((e8IntVec i k : ℝ) * (e8IntVec j k : ℝ)) * (1 / 8 : ℝ) := by
        intro k
        simp only [RCLike.inner_apply, conj_trivial]
        calc ((e8IntVec j k : ℝ) / Real.sqrt 8) * ((e8IntVec i k : ℝ) / Real.sqrt 8)
          _ = ((e8IntVec i k : ℝ) * (e8IntVec j k : ℝ)) / ((Real.sqrt 8) ^ 2) := by ring
          _ = ((e8IntVec i k : ℝ) * (e8IntVec j k : ℝ)) * (1 / 8 : ℝ) := by rw [hs8]; ring
      simp_rw [hterm, ← Finset.sum_mul]
      have hqR : (∑ k : Fin 8, (e8IntVec i k : ℝ) * (e8IntVec j k : ℝ)) = 4 * (q : ℝ) := by
        exact_mod_cast hq
      rw [hqR]; ring
    rw [hinner]
    rcases hq_cases with rfl | rfl | rfl | rfl
    · left; norm_num
    · right; simp [e8NonEdges]
    · right; simp [e8NonEdges]
    · right; simp [e8NonEdges]

/-! ## Section 4: Recursive `HarmonicTensors` Gosset Cap Bounds (`m = 3..8`) -/

private theorem e8_cap_r6_m2 : CapBoundHolds e8Sphere8D 6 2 2 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (capBoundHolds_one e8Sphere8D 7) (4 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (7 / 6 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r5_m2 : CapBoundHolds e8Sphere8D 5 2 2 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (capBoundHolds_one e8Sphere8D 6) (7 / 5 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (6 / 5 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r4_m2 : CapBoundHolds e8Sphere8D 4 2 2 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (capBoundHolds_one e8Sphere8D 5) (3 / 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (5 / 4 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r3_m2 : CapBoundHolds e8Sphere8D 3 2 2 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (capBoundHolds_one e8Sphere8D 4) (5 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (4 / 3 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r2_m2 : CapBoundHolds e8Sphere8D 2 2 3 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (capBoundHolds_one e8Sphere8D 3) (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (3 / 2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r1_m2 : CapBoundHolds e8Sphere8D 1 2 4 := by
  refine capBoundHolds_step_hyperplane (by norm_num) isSphericalHalfCode_e8Sphere8D (capBoundHolds_one e8Sphere8D 2) (3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r5_m3 : CapBoundHolds e8Sphere8D 5 3 4 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r6_m2) (7 / 5 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (6 / 5 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r4_m3 : CapBoundHolds e8Sphere8D 4 3 5 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r5_m2) (3 / 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (5 / 4 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r3_m3 : CapBoundHolds e8Sphere8D 3 3 5 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r4_m2) (5 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (4 / 3 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r2_m3 : CapBoundHolds e8Sphere8D 2 3 6 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r3_m2) (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (3 / 2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r1_m3 : CapBoundHolds e8Sphere8D 1 3 10 := by
  refine capBoundHolds_step_hyperplane (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r2_m2) (3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r0_m3 : CapBoundHolds e8Sphere8D 0 3 32 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r1_m2) (64 / 15 : ℝ) (8 : ℝ) (16 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (4 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r4_m4 : CapBoundHolds e8Sphere8D 4 4 7 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r5_m3) (3 / 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (5 / 4 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r3_m4 : CapBoundHolds e8Sphere8D 3 4 9 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r4_m3) (5 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (4 / 3 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r2_m4 : CapBoundHolds e8Sphere8D 2 4 10 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r3_m3) (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (3 / 2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r1_m4 : CapBoundHolds e8Sphere8D 1 4 16 := by
  refine capBoundHolds_step_hyperplane (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r2_m3) (3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r0_m4 : CapBoundHolds e8Sphere8D 0 4 56 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r1_m3) (64 / 15 : ℝ) (8 : ℝ) (16 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (4 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r3_m5 : CapBoundHolds e8Sphere8D 3 5 12 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r4_m4) (5 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (4 / 3 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r2_m5 : CapBoundHolds e8Sphere8D 2 5 16 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r3_m4) (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (3 / 2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r1_m5 : CapBoundHolds e8Sphere8D 1 5 24 := by
  refine capBoundHolds_step_hyperplane (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r2_m4) (3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r0_m5 : CapBoundHolds e8Sphere8D 0 5 80 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r1_m4) (64 / 15 : ℝ) (8 : ℝ) (16 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (4 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r2_m6 : CapBoundHolds e8Sphere8D 2 6 21 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r3_m5) (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (3 / 2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r1_m6 : CapBoundHolds e8Sphere8D 1 6 35 := by
  refine capBoundHolds_step_hyperplane (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r2_m5) (64519 / 23155 : ℝ) (1827 / 842 : ℝ) (0 : ℝ) (0 : ℝ) (7371 / 33680 : ℝ) (784 / 421 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r0_m6 : CapBoundHolds e8Sphere8D 0 6 112 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r1_m5) (64 / 15 : ℝ) (8 : ℝ) (16 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (4 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r1_m7 : CapBoundHolds e8Sphere8D 1 7 44 := by
  refine capBoundHolds_step_hyperplane (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r2_m6) (64519 / 23155 : ℝ) (1827 / 842 : ℝ) (0 : ℝ) (0 : ℝ) (7371 / 33680 : ℝ) (784 / 421 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r0_m7 : CapBoundHolds e8Sphere8D 0 7 156 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r1_m6) (64 / 15 : ℝ) (8 : ℝ) (16 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (4 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem e8_cap_r0_m8 : CapBoundHolds e8Sphere8D 0 8 192 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_e8Sphere8D (e8_cap_r1_m7) (64 / 15 : ℝ) (8 : ℝ) (16 / 3 : ℝ) (0 : ℝ) (0 : ℝ) (4 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [e8NonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

theorem isSphericalCliqueFreeCode_e8_m3 : IsSphericalCliqueFreeCode 3 240 e8Sphere8D 32 :=
  isSphericalCliqueFreeCode_of_capBoundHolds_zero isSphericalHalfCode_e8Sphere8D e8_cap_r0_m3

theorem isSphericalCliqueFreeCode_e8_m4 : IsSphericalCliqueFreeCode 4 240 e8Sphere8D 56 :=
  isSphericalCliqueFreeCode_of_capBoundHolds_zero isSphericalHalfCode_e8Sphere8D e8_cap_r0_m4

theorem isSphericalCliqueFreeCode_e8_m5 : IsSphericalCliqueFreeCode 5 240 e8Sphere8D 80 :=
  isSphericalCliqueFreeCode_of_capBoundHolds_zero isSphericalHalfCode_e8Sphere8D e8_cap_r0_m5

theorem isSphericalCliqueFreeCode_e8_m6 : IsSphericalCliqueFreeCode 6 240 e8Sphere8D 112 :=
  isSphericalCliqueFreeCode_of_capBoundHolds_zero isSphericalHalfCode_e8Sphere8D e8_cap_r0_m6

theorem isSphericalCliqueFreeCode_e8_m7 : IsSphericalCliqueFreeCode 7 240 e8Sphere8D 156 :=
  isSphericalCliqueFreeCode_of_capBoundHolds_zero isSphericalHalfCode_e8Sphere8D e8_cap_r0_m7

theorem isSphericalCliqueFreeCode_e8_m8 : IsSphericalCliqueFreeCode 8 240 e8Sphere8D 192 :=
  isSphericalCliqueFreeCode_of_capBoundHolds_zero isSphericalHalfCode_e8Sphere8D e8_cap_r0_m8

end

end TruthMines.Results.EuclideanRamseySimplices

end
