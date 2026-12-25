module

public import TruthMines.Results.PowerSeriesLittlewood.Foundations
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Prefix-Constrained Polynomial Zaremba Theorem over Arbitrary Infinite Fields

Proves the prefix-constrained linear-quotient extension theorem (`prefix_constrained_linear_quotients`)
for polynomial continued fractions over any infinite field `k` of arbitrary characteristic
(extending Simon R. Blackburn's 1998 Padé-determinant characterization of unconstrained normal
polynomial continued fractions, *J. Number Theory* **68** (1998), 99–111, to an arbitrary prescribed
prefix word `U` via an affine Bézout fiber parameterization and monomial-ray determinant
non-vanishing):

Given any non-empty prefix word `U : List (Polynomial k)` of positive-degree polynomials with
convergent denominator `Q = wordDen U` of degree `d ≥ 1`, and any target polynomial `f : Polynomial k`
of degree `N ≥ 4 * d + 2`, there exist a nonzero scalar `c : k` (`c ≠ 0`) and an extension word
`V : List (Polynomial k)` of length `M = N - d` consisting **exclusively of linear (degree-1)
partial quotients** (`∀ a ∈ V, a.natDegree = 1`) such that
`wordDen (U ++ V) = Polynomial.C c * f`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PowerSeriesLittlewood

open scoped BigOperators Classical Matrix

section PadeWindowMatrix

/-- Padé/subresultant regularity of `(u, v)` at window scale `r` (`1 ≤ r ≤ M`) over a commutative
ring `R`: no nonzero pair `(A, B)` with `deg A < r` and `deg B < r - 1` kills all `2 r - 1`
coefficients of `A * v - B * u` in degrees `[M - r, M + r - 2]`. -/
def PadeRegAt {R : Type*} [CommRing R] (M r : ℕ) (u v : Polynomial R) : Prop :=
  ∀ A B : Polynomial R,
    (∀ i, r ≤ i → A.coeff i = 0) →
    (∀ i, r - 1 ≤ i → B.coeff i = 0) →
    (∀ s : ℕ, s < 2 * r - 1 → (A * v - B * u).coeff ((M - r) + s) = 0) →
    A = 0 ∧ B = 0

/-- The `(2 r - 1) × (2 r - 1)` Padé/Sylvester-window matrix representing
`(A, B) ∈ R[X]_{< r} × R[X]_{< r - 1} ↦ [(A * v - B * u).coeff ((M - r) + row)]`. -/
def padeMat {R : Type*} [CommRing R] (M r : ℕ) (u v : Polynomial R) :
    Matrix (Fin (2 * r - 1)) (Fin (2 * r - 1)) R :=
  fun row col =>
    let j := (M - r) + row.1
    if col.1 < r then
      if col.1 ≤ j then v.coeff (j - col.1) else 0
    else
      let bIdx := col.1 - r
      if bIdx ≤ j then - u.coeff (j - bIdx) else 0

lemma map_padeMat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M r : ℕ) (u v : Polynomial R) :
    (padeMat M r u v).map φ = padeMat M r (u.map φ) (v.map φ) := by
  ext row col
  simp only [Matrix.map_apply, padeMat]
  split_ifs <;> simp

lemma map_det_padeMat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M r : ℕ) (u v : Polynomial R) :
    φ (padeMat M r u v).det = (padeMat M r (u.map φ) (v.map φ)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_padeMat]

private noncomputable def vecToA {R : Type*} [CommRing R] (r : ℕ) (w : Fin (2 * r - 1) → R) :
    Polynomial R :=
  ∑ col : Fin (2 * r - 1),
    if col.1 < r then Polynomial.C (w col) * Polynomial.X ^ col.1 else 0

private noncomputable def vecToB {R : Type*} [CommRing R] (r : ℕ) (w : Fin (2 * r - 1) → R) :
    Polynomial R :=
  ∑ col : Fin (2 * r - 1),
    if r ≤ col.1 then Polynomial.C (w col) * Polynomial.X ^ (col.1 - r) else 0

private lemma coeff_vecToA {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (w : Fin (2 * r - 1) → R) (i : ℕ) :
    (vecToA r w).coeff i = if h : i < r then w ⟨i, by omega⟩ else 0 := by
  simp only [vecToA, Polynomial.finsetSum_coeff]
  by_cases hi : i < r
  · rw [dite_eq_left hi]
    let c₀ : Fin (2 * r - 1) := ⟨i, by omega⟩
    rw [Finset.sum_eq_single c₀]
    · simp [c₀, hi, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro col _ hne
      by_cases hlt : col.1 < r
      · have hval : col.1 ≠ i := fun heq => hne (Fin.ext heq)
        simp [hlt, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval.symm]
      · simp [hlt]
    · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
  · rw [dite_eq_right hi]
    apply Finset.sum_eq_zero
    intro col _
    by_cases hlt : col.1 < r
    · have hval : i ≠ col.1 := by omega
      simp [hlt, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
    · simp [hlt]

private lemma coeff_vecToB {R : Type*} [CommRing R] (r : ℕ)
    (w : Fin (2 * r - 1) → R) (i : ℕ) :
    (vecToB r w).coeff i = if h : i < r - 1 then w ⟨r + i, by omega⟩ else 0 := by
  simp only [vecToB, Polynomial.finsetSum_coeff]
  by_cases hi : i < r - 1
  · rw [dite_eq_left hi]
    let c₀ : Fin (2 * r - 1) := ⟨r + i, by omega⟩
    rw [Finset.sum_eq_single c₀]
    · have hge : r ≤ c₀.1 := by simp [c₀]
      have hsub : c₀.1 - r = i := by simp [c₀]
      simp [c₀, hge, hsub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro col _ hne
      by_cases hge : r ≤ col.1
      · have hval : i ≠ col.1 - r := by
          intro heq
          apply hne
          ext
          simp [c₀]
          omega
        simp [hge, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
      · simp [hge]
    · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
  · rw [dite_eq_right hi]
    apply Finset.sum_eq_zero
    intro col _
    by_cases hge : r ≤ col.1
    · have hval : i ≠ col.1 - r := by omega
      simp [hge, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
    · simp [hge]

private lemma padeMat_mulVec_apply {R : Type*} [CommRing R] (M r : ℕ)
    (u v : Polynomial R) (w : Fin (2 * r - 1) → R) (row : Fin (2 * r - 1)) :
    ((padeMat M r u v) *ᵥ w) row =
      (vecToA r w * v - vecToB r w * u).coeff ((M - r) + row.1) := by
  let j := (M - r) + row.1
  change (∑ col : Fin (2 * r - 1), padeMat M r u v row col * w col) =
    (vecToA r w * v - vecToB r w * u).coeff j
  rw [Polynomial.coeff_sub]
  simp only [vecToA, vecToB, Finset.sum_mul, Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro col _
  by_cases hlt : col.1 < r
  · have hnotge : ¬ (r ≤ col.1) := by omega
    simp only [padeMat, hlt, hnotge, ↓reduceIte, zero_mul, Polynomial.coeff_zero, sub_zero]
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> ring
  · have hge : r ≤ col.1 := by omega
    simp only [padeMat, hlt, hge, ↓reduceIte, zero_mul, Polynomial.coeff_zero, zero_sub]
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> ring

/-- Over any integral domain `R`, `(padeMat M r u v).det ≠ 0` is equivalent to `PadeRegAt M r u v`. -/
theorem det_padeMat_ne_zero_iff_padeRegAt {R : Type*} [CommRing R] [IsDomain R]
    {M r : ℕ} (hr : 1 ≤ r) (u v : Polynomial R) :
    (padeMat M r u v).det ≠ 0 ↔ PadeRegAt M r u v := by
  rw [← not_iff_not, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨w, hw_ne, hw_zero⟩ hreg
    have hA_deg : ∀ i, r ≤ i → (vecToA r w).coeff i = 0 := by
      intro i hi; rw [coeff_vecToA hr]; exact dite_eq_right (by omega)
    have hB_deg : ∀ i, r - 1 ≤ i → (vecToB r w).coeff i = 0 := by
      intro i hi; rw [coeff_vecToB]; exact dite_eq_right (by omega)
    have hwin : ∀ s : ℕ, s < 2 * r - 1 →
        (vecToA r w * v - vecToB r w * u).coeff ((M - r) + s) = 0 := by
      intro s hs
      have hrow := congr_fun hw_zero ⟨s, hs⟩
      rw [padeMat_mulVec_apply] at hrow
      exact hrow
    obtain ⟨hA0, hB0⟩ := hreg _ _ hA_deg hB_deg hwin
    apply hw_ne
    ext col
    by_cases hlt : col.1 < r
    · have hc := congr_arg (fun p => p.coeff col.1) hA0
      rw [coeff_vecToA hr, dite_eq_left hlt] at hc
      simpa using hc
    · have hc := congr_arg (fun p => p.coeff (col.1 - r)) hB0
      have hlt2 : col.1 - r < r - 1 := by omega
      rw [coeff_vecToB, dite_eq_left hlt2] at hc
      have hidx : (⟨r + (col.1 - r), by omega⟩ : Fin (2 * r - 1)) = col := by
        ext; dsimp; omega
      rw [hidx] at hc
      simpa using hc
  · intro hnot
    simp only [PadeRegAt, not_forall] at hnot
    rcases hnot with ⟨A, B, hA_deg, hB_deg, hwin, hab_ne⟩
    let w : Fin (2 * r - 1) → R := fun col =>
      if col.1 < r then A.coeff col.1 else B.coeff (col.1 - r)
    have hvecA : vecToA r w = A := by
      ext i
      rw [coeff_vecToA hr]
      by_cases hi : i < r
      · simp [w, hi]
      · rw [dite_eq_right hi, hA_deg i (by omega)]
    have hvecB : vecToB r w = B := by
      ext i
      rw [coeff_vecToB]
      by_cases hi : i < r - 1
      · have hnotlt : ¬ (r + i < r) := by omega
        have hsub : r + i - r = i := by omega
        simp [w, hi, hnotlt, hsub]
      · rw [dite_eq_right hi, hB_deg i (by omega)]
    refine ⟨w, ?_, ?_⟩
    · intro hw0
      apply hab_ne
      rw [← hvecA, ← hvecB, hw0]
      constructor <;> { ext i; simp [vecToA, vecToB] }
    · ext row
      rw [padeMat_mulVec_apply, hvecA, hvecB]
      exact hwin row.1 row.2

end PadeWindowMatrix

section EuclideanStepInvariance

variable {k : Type*} [Field k]

private lemma poly_eq_C_coeff_zero_of_ge_one {R : Type*} [CommRing R] {P : Polynomial R}
    (hP : ∀ i, 1 ≤ i → P.coeff i = 0) : P = Polynomial.C (P.coeff 0) := by
  ext i
  cases i with
  | zero => simp
  | succ n => rw [hP (n + 1) (by omega), Polynomial.coeff_C_of_ne_zero (by omega)]

private lemma poly_eq_zero_of_all_coeff {R : Type*} [CommRing R] {P : Polynomial R}
    (hP : ∀ i, 0 ≤ i → P.coeff i = 0) : P = 0 := by
  ext i; exact hP i (Nat.zero_le i)

lemma padeRegAt_one_iff {M : ℕ} (_hM : 1 ≤ M) (u v : Polynomial k) :
    PadeRegAt M 1 u v ↔ v.coeff (M - 1) ≠ 0 := by
  constructor
  · intro hreg hv0
    have h := hreg 1 0
      (fun i hi => by
        rw [Polynomial.coeff_one]
        exact ite_eq_right (by omega))
      (fun i _ => by simp)
      (fun s hs => by
        have hs0 : s = 0 := by omega
        subst hs0
        simp [hv0])
    exact one_ne_zero h.1
  · intro hv_ne A B hA hB hwin
    have hB0 : B = 0 := poly_eq_zero_of_all_coeff (fun i _ => hB i (by omega))
    have hA_eq : A = Polynomial.C (A.coeff 0) := poly_eq_C_coeff_zero_of_ge_one hA
    have hw0 := hwin 0 (by omega)
    rw [Nat.add_zero, hB0, zero_mul, sub_zero, hA_eq, Polynomial.coeff_C_mul] at hw0
    rcases mul_eq_zero.mp hw0 with ha0 | hv0
    · rw [hA_eq, ha0, map_zero]
      exact ⟨rfl, hB0⟩
    · exact absurd hv0 hv_ne

private lemma coeff_mul_zero_of_bounds {R : Type*} [CommRing R] {P Q : Polynomial R}
    {a b j : ℕ} (hP : ∀ i, a ≤ i → P.coeff i = 0) (hQ : ∀ i, b ≤ i → Q.coeff i = 0)
    (hj : a + b - 1 ≤ j) (ha : 1 ≤ a ∨ 1 ≤ b) :
    (P * Q).coeff j = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  simp at hp
  by_cases h1 : a ≤ p.1
  · rw [hP p.1 h1, zero_mul]
  · have h2 : b ≤ p.2 := by omega
    rw [hQ p.2 h2, mul_zero]

private lemma coeff_mul_top_corner {R : Type*} [CommRing R] {P Q : Polynomial R}
    {a b : ℕ} (hP : ∀ i, a + 1 ≤ i → P.coeff i = 0) (hQ : ∀ i, b + 1 ≤ i → Q.coeff i = 0) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro p hp hne
    simp at hp
    by_cases h1 : a + 1 ≤ p.1
    · rw [hP p.1 h1, zero_mul]
    · have h2 : b + 1 ≤ p.2 := by
        by_contra hlt
        apply hne
        ext <;> omega
      rw [hQ p.2 h2, mul_zero]
  · intro hnot
    exfalso; apply hnot; simp

/-- Forward Euclidean step invariance of `PadeRegAt`: if `u = a₁ * v + w` with `deg a₁ = 1`,
`deg v = M'`, and `deg w < M'`, then `PadeRegAt (M' + 1) (r' + 1) u v` implies `PadeRegAt M' r' v w`. -/
lemma padeRegAt_euclid_step {M' r' : ℕ} (hr' : 1 ≤ r') (hrM : r' ≤ M')
    {u v w a₁ : Polynomial k} (hu : u = a₁ * v + w)
    (ha₁ : a₁.natDegree = 1) (hv_deg : v.natDegree = M')
    (hw_deg : ∀ i, M' ≤ i → w.coeff i = 0)
    (hreg : PadeRegAt (M' + 1) (r' + 1) u v) :
    PadeRegAt M' r' v w := by
  intro A' B' hA' hB' hwin'
  let A : Polynomial k := A' * a₁ + B'
  let B : Polynomial k := A'
  have ha₁_hi : ∀ i, 2 ≤ i → a₁.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hv_hi : ∀ i, M' + 1 ≤ i → v.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hA_deg : ∀ i, r' + 1 ≤ i → A.coeff i = 0 := by
    intro i hi
    dsimp [A]
    rw [Polynomial.coeff_add,
      coeff_mul_zero_of_bounds hA' ha₁_hi (a := r') (b := 2) (by omega) (Or.inl hr'),
      hB' i (by omega), add_zero]
  have hB_deg : ∀ i, (r' + 1) - 1 ≤ i → B.coeff i = 0 := fun i hi => hA' i (by omega)
  have hid : A * v - B * u = -(A' * w - B' * v) := by
    dsimp [A, B]; rw [hu]; ring
  have hwin : ∀ s : ℕ, s < 2 * (r' + 1) - 1 →
      (A * v - B * u).coeff (((M' + 1) - (r' + 1)) + s) = 0 := by
    intro s hs
    have hsub : (M' + 1) - (r' + 1) = M' - r' := Nat.succ_sub_succ M' r'
    rw [hsub, hid, Polynomial.coeff_neg, neg_eq_zero]
    by_cases hslt : s < 2 * r' - 1
    · exact hwin' s hslt
    · rw [Polynomial.coeff_sub,
        coeff_mul_zero_of_bounds hA' hw_deg (a := r') (b := M') (by omega) (Or.inl hr'),
        coeff_mul_zero_of_bounds hB' hv_hi (a := r' - 1) (b := M' + 1) (by omega)
          (Or.inr (by omega)),
        sub_zero]
  obtain ⟨hA0, hB0⟩ := hreg A B hA_deg hB_deg hwin
  have hA'0 : A' = 0 := hB0
  have hB'0 : B' = 0 := by
    dsimp [A] at hA0
    rw [hA'0, zero_mul, zero_add] at hA0
    exact hA0
  exact ⟨hA'0, hB'0⟩

/-- Backward Euclidean step invariance of `PadeRegAt`: if `u = a₁ * v + w` with `deg a₁ ≤ 1`,
`v ≠ 0`, `deg v = M'`, and `deg w < M'`, then `PadeRegAt M' r' v w` implies
`PadeRegAt (M' + 1) (r' + 1) u v`. -/
lemma padeRegAt_of_euclid_step {M' r' : ℕ} (hr' : 1 ≤ r') (hrM : r' ≤ M')
    {u v w a₁ : Polynomial k} (hu : u = a₁ * v + w)
    (ha₁ : a₁.natDegree ≤ 1) (hv_ne : v ≠ 0) (hv_deg : v.natDegree = M')
    (hw_deg : ∀ i, M' ≤ i → w.coeff i = 0)
    (hreg : PadeRegAt M' r' v w) :
    PadeRegAt (M' + 1) (r' + 1) u v := by
  intro A B hA hB hwin
  let A' : Polynomial k := B
  let B' : Polynomial k := A - B * a₁
  have ha₁_hi : ∀ i, 2 ≤ i → a₁.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hv_hi : ∀ i, M' + 1 ≤ i → v.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hvm_ne : v.coeff M' ≠ 0 := by
    rw [← hv_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hv_ne
  have hid : A * v - B * u = -(A' * w - B' * v) := by
    dsimp [A', B']; rw [hu]; ring
  have hsub : (M' + 1) - (r' + 1) = M' - r' := Nat.succ_sub_succ M' r'
  have hB'_top : ∀ i, r' + 1 ≤ i → B'.coeff i = 0 := by
    intro i hi
    dsimp [B']
    rw [Polynomial.coeff_sub, hA i hi,
      coeff_mul_zero_of_bounds hB ha₁_hi (a := r') (b := 2) (by omega) (Or.inl hr'), sub_zero]
  have hB'_r : B'.coeff r' = 0 := by
    have hw_hi := hwin (2 * r') (by omega)
    rw [hsub, show (M' - r') + 2 * r' = r' + M' by omega, hid, Polynomial.coeff_neg,
      neg_eq_zero, Polynomial.coeff_sub,
      coeff_mul_zero_of_bounds hB hw_deg (a := r') (b := M') (by omega) (Or.inl hr'),
      zero_sub, neg_eq_zero, coeff_mul_top_corner hB'_top hv_hi] at hw_hi
    exact (mul_eq_zero.mp hw_hi).resolve_right hvm_ne
  have hB'_mid : ∀ i, r' ≤ i → B'.coeff i = 0 := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hgt
    · exact hB'_r
    · exact hB'_top i (by omega)
  have hB'_rm1 : B'.coeff (r' - 1) = 0 := by
    have hw_hi := hwin (2 * r' - 1) (by omega)
    have hidx : (M' - r') + (2 * r' - 1) = (r' - 1) + M' := by omega
    have hB'_mid' : ∀ i, (r' - 1) + 1 ≤ i → B'.coeff i = 0 := by
      intro i hi; exact hB'_mid i (by omega)
    rw [hsub, hidx, hid, Polynomial.coeff_neg, neg_eq_zero, Polynomial.coeff_sub,
      coeff_mul_zero_of_bounds hB hw_deg (a := r') (b := M') (by omega) (Or.inl hr'),
      zero_sub, neg_eq_zero, coeff_mul_top_corner hB'_mid' hv_hi] at hw_hi
    exact (mul_eq_zero.mp hw_hi).resolve_right hvm_ne
  have hB'_deg : ∀ i, r' - 1 ≤ i → B'.coeff i = 0 := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hgt
    · exact hB'_rm1
    · exact hB'_mid i (by omega)
  have hwin' : ∀ s : ℕ, s < 2 * r' - 1 →
      (A' * w - B' * v).coeff ((M' - r') + s) = 0 := by
    intro s hs
    have hw_s := hwin s (by omega)
    rw [hsub, hid, Polynomial.coeff_neg, neg_eq_zero] at hw_s
    exact hw_s
  obtain ⟨hA'0, hB'0⟩ := hreg A' B' hB hB'_deg hwin'
  have hB0 : B = 0 := hA'0
  have hA0 : A = 0 := by
    dsimp [B'] at hB'0
    rw [hB0, zero_mul, sub_zero] at hB'0
    exact hB'0
  exact ⟨hA0, hB0⟩

/-- Simultaneous Padé regularity across all scales `1 ≤ r ≤ M` forces the Euclidean expansion of
`u / v` to terminate in exactly `M` linear (degree-1) partial quotients. -/
theorem euclid_linear_word_of_padeReg :
    ∀ {M : ℕ} (_ : 1 ≤ M) {u v : Polynomial k}
      (_ : u ≠ 0) (_ : u.natDegree = M)
      (_ : ∀ i, M ≤ i → v.coeff i = 0)
      (_ : ∀ r, 1 ≤ r → r ≤ M → PadeRegAt M r u v),
      ∃ (c : k) (V : List (Polynomial k)),
        c ≠ 0 ∧ V.length = M ∧ (∀ a ∈ V, a.natDegree = 1) ∧
        u = Polynomial.C c * wordDen V ∧ v = Polynomial.C c * wordNum V
  | 0, hM, _, _, _, _, _, _ => absurd hM (by omega)
  | 1, _, u, v, hu_ne, hu_deg, hv_hi, hreg => by
      have hv0_ne : v.coeff 0 ≠ 0 := (padeRegAt_one_iff (le_refl 1) u v).mp (hreg 1 (le_refl 1) (le_refl 1))
      have hv_eq : v = Polynomial.C (v.coeff 0) := poly_eq_C_coeff_zero_of_ge_one hv_hi
      let c := v.coeff 0
      let a₁ := Polynomial.C c⁻¹ * u
      have hc_inv : c⁻¹ ≠ 0 := inv_ne_zero hv0_ne
      have ha₁_deg : a₁.natDegree = 1 := by
        dsimp [a₁]
        rw [Polynomial.natDegree_C_mul hc_inv, hu_deg]
      refine ⟨c, [a₁], hv0_ne, rfl, ?_, ?_, ?_⟩
      · intro a ha
        simp only [List.mem_singleton] at ha
        rw [ha]; exact ha₁_deg
      · have hden1 : wordDen ([a₁] : List (Polynomial k)) = a₁ := by
          simp [wordDen, polyWordMat, polyCFMat]
        rw [hden1]
        dsimp [a₁]
        rw [← mul_assoc, ← Polynomial.C.map_mul, mul_inv_cancel₀ hv0_ne, map_one, one_mul]
      · have hnum1 : wordNum ([a₁] : List (Polynomial k)) = 1 := by
          simp [wordNum, polyWordMat, polyCFMat]
        rw [hnum1, mul_one]
        exact hv_eq
  | M' + 2, _, u, v, hu_ne, hu_deg, hv_hi, hreg => by
      let m := M' + 1
      have hm_pos : 1 ≤ m := by omega
      have hvm_ne : v.coeff m ≠ 0 := by
        have h1 := (padeRegAt_one_iff (by omega : 1 ≤ m + 1) u v).mp (hreg 1 (le_refl 1) (by omega))
        simpa [m] using h1
      have hv_ne : v ≠ 0 := fun h0 => by simp [h0] at hvm_ne
      have hv_deg : v.natDegree = m := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro n hn; exact hv_hi n (by omega)
        · exact Polynomial.le_natDegree_of_ne_zero hvm_ne
      let leadInv : k := (v.leadingCoeff)⁻¹
      have hlead_ne : v.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv_ne
      let vm : Polynomial k := v * Polynomial.C leadInv
      have hmon : vm.Monic := Polynomial.monic_mul_leadingCoeff_inv hv_ne
      have hvm_deg : vm.natDegree = m := by
        dsimp [vm]
        rw [mul_comm, Polynomial.natDegree_C_mul (inv_ne_zero hlead_ne), hv_deg]
      let w : Polynomial k := u %ₘ vm
      let a₁ : Polynomial k := (u /ₘ vm) * Polynomial.C leadInv
      have hu_div : u = a₁ * v + w := by
        have hmod := Polynomial.modByMonic_add_div u vm
        dsimp [w, a₁, vm] at hmod ⊢
        linear_combination -hmod
      have hw_hi : ∀ i, m ≤ i → w.coeff i = 0 := by
        intro i hi
        by_cases hw0 : w = 0
        · simp [hw0]
        · have hvm1 : vm ≠ 1 := by
            intro h1; rw [h1, Polynomial.natDegree_one] at hvm_deg; omega
          have hlt_nat : w.natDegree < vm.natDegree :=
            Polynomial.natDegree_modByMonic_lt u hmon hvm1
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have ha₁_deg : a₁.natDegree = 1 := by
        have ha₁v_eq : a₁ * v = u - w := by rw [hu_div]; ring
        have hlt_uw : w = 0 ∨ w.natDegree < u.natDegree := by
          by_cases hw0 : w = 0
          · exact Or.inl hw0
          · right
            have hle : w.natDegree < m := by
              by_contra hge
              have hle' : m ≤ w.natDegree := le_of_not_gt hge
              exact Polynomial.leadingCoeff_ne_zero.mpr hw0 (hw_hi w.natDegree hle')
            omega
        have ha₁v_deg : (a₁ * v).natDegree = m + 1 := by
          rw [ha₁v_eq]
          rcases hlt_uw with hw0 | hlt
          · rw [hw0, sub_zero]; exact hu_deg
          · rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
            · exact hu_deg
            · simpa using hlt
        have ha₁_ne : a₁ ≠ 0 := by
          intro h0
          rw [h0, zero_mul, Polynomial.natDegree_zero] at ha₁v_deg
          omega
        have hmul := Polynomial.natDegree_mul ha₁_ne hv_ne
        omega
      have hreg_next : ∀ r', 1 ≤ r' → r' ≤ m → PadeRegAt m r' v w := by
        intro r' hr1 hrm
        exact padeRegAt_euclid_step hr1 hrm hu_div ha₁_deg hv_deg hw_hi
          (hreg (r' + 1) (by omega) (by omega))
      obtain ⟨c, W', hc_ne, hlen', hall', hv_eq, hw_eq⟩ :=
        euclid_linear_word_of_padeReg hm_pos hv_ne hv_deg hw_hi hreg_next
      refine ⟨c, a₁ :: W', hc_ne, by simp [hlen', m], ?_, ?_, ?_⟩
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | hmem
        · exact ha₁_deg
        · exact hall' a hmem
      · have hden_cons : wordDen (a₁ :: W') = a₁ * wordDen W' + wordNum W' := by
          simp [wordDen, wordNum, polyWordMat_cons, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hden_cons, mul_add, ← mul_assoc, mul_comm (Polynomial.C c) a₁, mul_assoc,
          ← hv_eq, ← hw_eq, ← hu_div]
      · have hnum_cons : wordNum (a₁ :: W') = wordDen W' := by
          simp [wordDen, wordNum, polyWordMat_cons, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hnum_cons, ← hv_eq]

/-- Pulling back `r` steps along `List.replicate r Polynomial.X` from any pair `(u_r, v_r)` with
`deg u_r = M - r` (`u_r ≠ 0`) and `deg v_r < M - r` guarantees `PadeRegAt M r u v`. -/
lemma padeRegAt_replicate_X :
    ∀ {r M : ℕ} (_ : 1 ≤ r) (_ : r ≤ M) {u_r v_r : Polynomial k}
      (_ : u_r ≠ 0) (_ : u_r.natDegree = M - r)
      (_ : ∀ i, M - r ≤ i → v_r.coeff i = 0),
      let W := List.replicate r (Polynomial.X : Polynomial k)
      let u := polyWordMat W 0 0 * u_r + polyWordMat W 0 1 * v_r
      let v := polyWordMat W 1 0 * u_r + polyWordMat W 1 1 * v_r
      u ≠ 0 ∧ u.natDegree = M ∧ (∀ i, M ≤ i → v.coeff i = 0) ∧ PadeRegAt M r u v
  | 0, _, hr, _, _, _, _, _, _ => absurd hr (by omega)
  | 1, M, _, hrM, u_r, v_r, hu_ne, hu_deg, hv_hi => by
      dsimp only [List.replicate]
      have h00 : polyWordMat ([Polynomial.X] : List (Polynomial k)) 0 0 = Polynomial.X := by
        simp [polyWordMat, polyCFMat]
      have h01 : polyWordMat ([Polynomial.X] : List (Polynomial k)) 0 1 = 1 := by
        simp [polyWordMat, polyCFMat]
      have h10 : polyWordMat ([Polynomial.X] : List (Polynomial k)) 1 0 = 1 := by
        simp [polyWordMat, polyCFMat]
      have h11 : polyWordMat ([Polynomial.X] : List (Polynomial k)) 1 1 = 0 := by
        simp [polyWordMat, polyCFMat]
      rw [h00, h01, h10, h11]
      simp only [one_mul, zero_mul, add_zero]
      have hXu_deg : (Polynomial.X * u_r).natDegree = M := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hu_ne, Polynomial.natDegree_X, hu_deg]
        omega
      have hXu_ne : Polynomial.X * u_r ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hu_ne
      have hdeg_add : (Polynomial.X * u_r + v_r).natDegree = M := by
        by_cases hv0 : v_r = 0
        · rw [hv0, add_zero]; exact hXu_deg
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact hXu_deg
          · rw [hXu_deg]
            have hlt : v_r.natDegree < M - 1 := by
              by_contra hge
              exact Polynomial.leadingCoeff_ne_zero.mpr hv0 (hv_hi v_r.natDegree (by omega))
            omega
      have hu_add_ne : Polynomial.X * u_r + v_r ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_add; omega
      have hv_M : ∀ i, M ≤ i → u_r.coeff i = 0 := fun i hi =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hreg : PadeRegAt M 1 (Polynomial.X * u_r + v_r) u_r := by
        rw [padeRegAt_one_iff hrM]
        rw [← hu_deg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne
      exact ⟨hu_add_ne, hdeg_add, hv_M, hreg⟩
  | r' + 2, M, _, hrM, u_r, v_r, hu_ne, hu_deg, hv_hi => by
      let r1 := r' + 1
      have hr1 : 1 ≤ r1 := by omega
      have hr1_M : r1 ≤ M - 1 := by omega
      have hsub : (M - 1) - r1 = M - (r' + 2) := by omega
      have hu_deg' : u_r.natDegree = (M - 1) - r1 := by rw [hsub]; exact hu_deg
      have hv_hi' : ∀ i, (M - 1) - r1 ≤ i → v_r.coeff i = 0 := by
        rw [hsub]; exact hv_hi
      obtain ⟨hu'_ne, hu'_deg, hv'_hi, hreg'⟩ :=
        padeRegAt_replicate_X (r := r1) (M := M - 1) hr1 hr1_M hu_ne hu_deg' hv_hi'
      let W' := List.replicate r1 (Polynomial.X : Polynomial k)
      let u' := polyWordMat W' 0 0 * u_r + polyWordMat W' 0 1 * v_r
      let v' := polyWordMat W' 1 0 * u_r + polyWordMat W' 1 1 * v_r
      change u' ≠ 0 at hu'_ne
      change u'.natDegree = M - 1 at hu'_deg
      change ∀ i, M - 1 ≤ i → v'.coeff i = 0 at hv'_hi
      change PadeRegAt (M - 1) r1 u' v' at hreg'
      have hcons : List.replicate (r' + 2) (Polynomial.X : Polynomial k) =
          Polynomial.X :: W' := rfl
      dsimp only
      rw [hcons]
      have hmat00 : polyWordMat (Polynomial.X :: W') 0 0 =
          Polynomial.X * polyWordMat W' 0 0 + polyWordMat W' 1 0 := by
        simp [polyWordMat_cons, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
      have hmat01 : polyWordMat (Polynomial.X :: W') 0 1 =
          Polynomial.X * polyWordMat W' 0 1 + polyWordMat W' 1 1 := by
        simp [polyWordMat_cons, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
      have hmat10 : polyWordMat (Polynomial.X :: W') 1 0 = polyWordMat W' 0 0 := by
        simp [polyWordMat_cons, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
      have hmat11 : polyWordMat (Polynomial.X :: W') 1 1 = polyWordMat W' 0 1 := by
        simp [polyWordMat_cons, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
      have hu_eq : polyWordMat (Polynomial.X :: W') 0 0 * u_r +
          polyWordMat (Polynomial.X :: W') 0 1 * v_r = Polynomial.X * u' + v' := by
        rw [hmat00, hmat01]; dsimp [u', v']; ring
      have hv_eq : polyWordMat (Polynomial.X :: W') 1 0 * u_r +
          polyWordMat (Polynomial.X :: W') 1 1 * v_r = u' := by
        rw [hmat10, hmat11]
      rw [hu_eq, hv_eq]
      have hXu'_deg : (Polynomial.X * u').natDegree = M := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hu'_ne, Polynomial.natDegree_X, hu'_deg]
        omega
      have hdeg_u : (Polynomial.X * u' + v').natDegree = M := by
        by_cases hv0 : v' = 0
        · rw [hv0, add_zero]; exact hXu'_deg
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact hXu'_deg
          · rw [hXu'_deg]
            have hlt : v'.natDegree < M - 1 := by
              by_contra hge
              exact Polynomial.leadingCoeff_ne_zero.mpr hv0 (hv'_hi v'.natDegree (by omega))
            omega
      have hne_u : Polynomial.X * u' + v' ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_u; omega
      have hv_M : ∀ i, M ≤ i → u'.coeff i = 0 := fun i hi =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hM_eq : (M - 1) + 1 = M := by omega
      have hreg_step : PadeRegAt ((M - 1) + 1) (r1 + 1) (Polynomial.X * u' + v') u' :=
        padeRegAt_of_euclid_step hr1 hr1_M rfl (by simp) hu'_ne hu'_deg hv'_hi hreg'
      rw [hM_eq] at hreg_step
      exact ⟨hne_u, hdeg_u, hv_M, hreg_step⟩

end EuclideanStepInvariance

section MonomialRayAndZaremba

variable {k : Type*} [Field k]

/-- Non-empty positive-degree words satisfy `1 ≤ deg(wordDen U)`, `wordDen U ≠ 0`,
`polyWordMat U 0 1 ≠ 0`, and `deg(polyWordMat U 0 1) < deg(wordDen U)`. -/
lemma nonempty_normal_word_props {U : List (Polynomial k)}
    (hU_ne : U ≠ []) (hU_pos : ∀ a ∈ U, 1 ≤ a.natDegree) :
    1 ≤ (wordDen U).natDegree ∧
    wordDen U ≠ 0 ∧
    polyWordMat U 0 1 ≠ 0 ∧
    (polyWordMat U 0 1).natDegree < (wordDen U).natDegree := by
  induction U using List.reverseRecOn with
  | nil => exact absurd rfl hU_ne
  | append_singleton W a ih =>
    have ha : 1 ≤ a.natDegree := hU_pos a (by simp)
    have ha_ne : a ≠ 0 := by intro h0; simp [h0] at ha
    by_cases hW : W = []
    · subst hW
      simp only [List.nil_append]
      have h00 : wordDen ([a] : List (Polynomial k)) = a := by simp [wordDen, polyWordMat, polyCFMat]
      have h01 : polyWordMat ([a] : List (Polynomial k)) 0 1 = 1 := by simp [polyWordMat, polyCFMat]
      rw [h00, h01]
      exact ⟨ha, ha_ne, one_ne_zero, by simp; omega⟩
    · have hW_pos : ∀ b ∈ W, 1 ≤ b.natDegree := fun b hb => hU_pos b (by simp [hb])
      obtain ⟨hdegW, hdenW_ne, h01W_ne, h01W_lt⟩ := ih hW hW_pos
      have h00 : wordDen (W ++ [a]) = wordDen W * a + polyWordMat W 0 1 := by
        simp [wordDen, polyWordMat_snoc, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
      have h01 : polyWordMat (W ++ [a]) 0 1 = wordDen W := by
        simp [wordDen, polyWordMat_snoc, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
      have hmul_deg : (wordDen W * a).natDegree = (wordDen W).natDegree + a.natDegree :=
        Polynomial.natDegree_mul hdenW_ne ha_ne
      have hdeg_add : (wordDen W * a + polyWordMat W 0 1).natDegree =
          (wordDen W).natDegree + a.natDegree := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact hmul_deg
        · rw [hmul_deg]; omega
      rw [h00, h01]
      refine ⟨by rw [hdeg_add]; omega, ?_, hdenW_ne, by rw [hdeg_add]; omega⟩
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg_add
      omega

/-- Reduced Bezout decomposition: given `IsCoprime Q Q'` with `deg Q' < deg Q = d` (`1 ≤ d`) and
`deg f = N > 2 * d`, there exist `u₀, v₀` with `Q * u₀ + Q' * v₀ = f`, `u₀ ≠ 0`,
`deg u₀ = N - d`, and `v₀ = 0 ∨ deg v₀ < d`. -/
lemma exists_reduced_bezout {Q Q' f : Polynomial k}
    (hcop : IsCoprime Q Q') (hd : 1 ≤ Q.natDegree)
    (hQ'_lt : Q'.natDegree < Q.natDegree) (hf_deg : 2 * Q.natDegree < f.natDegree) :
    ∃ u₀ v₀ : Polynomial k,
      Q * u₀ + Q' * v₀ = f ∧
      u₀ ≠ 0 ∧
      u₀.natDegree = f.natDegree - Q.natDegree ∧
      (∀ i, Q.natDegree ≤ i → v₀.coeff i = 0) := by
  have hQ_ne : Q ≠ 0 := by intro h0; simp [h0] at hd
  rcases hcop with ⟨α, β, hbez⟩
  let leadInv : k := (Q.leadingCoeff)⁻¹
  have hlead_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  let Qm : Polynomial k := Q * Polynomial.C leadInv
  have hmon : Qm.Monic := Polynomial.monic_mul_leadingCoeff_inv hQ_ne
  have hQm_deg : Qm.natDegree = Q.natDegree := by
    dsimp [Qm]; rw [mul_comm, Polynomial.natDegree_C_mul (inv_ne_zero hlead_ne)]
  let v₀ : Polynomial k := (f * β) %ₘ Qm
  let q_div : Polynomial k := (f * β) /ₘ Qm
  let u₀ : Polynomial k := f * α + Q' * (Polynomial.C leadInv * q_div)
  have hf_eq : Q * u₀ + Q' * v₀ = f := by
    have hmod := Polynomial.modByMonic_add_div (f * β) Qm
    dsimp [u₀, v₀, q_div, Qm] at hmod ⊢
    calc Q * (f * α + Q' * (Polynomial.C leadInv * ((f * β) /ₘ (Q * Polynomial.C leadInv)))) +
          Q' * ((f * β) %ₘ (Q * Polynomial.C leadInv))
        = f * (α * Q) + Q' * (((f * β) %ₘ (Q * Polynomial.C leadInv)) +
            (Q * Polynomial.C leadInv) * ((f * β) /ₘ (Q * Polynomial.C leadInv))) := by ring
      _ = f * (α * Q) + Q' * (f * β) := by rw [hmod]
      _ = f * (α * Q + β * Q') := by ring
      _ = f * 1 := by rw [hbez]
      _ = f := mul_one f
  have hv₀_hi : ∀ i, Q.natDegree ≤ i → v₀.coeff i = 0 := by
    intro i hi
    by_cases hv0 : v₀ = 0
    · simp [hv0]
    · have hQm1 : Qm ≠ 1 := by
        intro h1; rw [h1, Polynomial.natDegree_one] at hQm_deg; omega
      have hlt_nat : v₀.natDegree < Qm.natDegree :=
        Polynomial.natDegree_modByMonic_lt (f * β) hmon hQm1
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQu₀_eq : Q * u₀ = f - Q' * v₀ := by rw [← hf_eq]; ring
  have hQv_lt : Q' * v₀ = 0 ∨ (Q' * v₀).natDegree < f.natDegree := by
    by_cases hQv0 : Q' * v₀ = 0
    · exact Or.inl hQv0
    · right
      have hQ'_ne : Q' ≠ 0 := left_ne_zero_of_mul hQv0
      have hv₀_ne : v₀ ≠ 0 := right_ne_zero_of_mul hQv0
      have hv₀_lt : v₀.natDegree < Q.natDegree := by
        by_contra hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hv₀_ne (hv₀_hi v₀.natDegree (by omega))
      rw [Polynomial.natDegree_mul hQ'_ne hv₀_ne]
      omega
  have hQu₀_deg : (Q * u₀).natDegree = f.natDegree := by
    rw [hQu₀_eq]
    rcases hQv_lt with h0 | hlt
    · rw [h0, sub_zero]
    · rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      simpa using hlt
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero, Polynomial.natDegree_zero] at hQu₀_deg; omega
  have hu₀_deg : u₀.natDegree = f.natDegree - Q.natDegree := by
    have hmul := Polynomial.natDegree_mul hQ_ne hu₀_ne
    omega
  exact ⟨u₀, v₀, hf_eq, hu₀_ne, hu₀_deg, hv₀_hi⟩

/-- Extract the `m`-th `Λ`-degree slice `∑_{i < n} ((P.coeff i).coeff m) X^i` from
`P : Polynomial (Polynomial k)`. -/
private noncomputable def slicePoly (n : ℕ) (P : Polynomial (Polynomial k)) (m : ℕ) :
    Polynomial k :=
  ∑ i ∈ Finset.range n, Polynomial.C ((P.coeff i).coeff m) * Polynomial.X ^ i

private lemma coeff_slicePoly {n : ℕ} {P : Polynomial (Polynomial k)}
    (hP : ∀ i, n ≤ i → P.coeff i = 0) (m i : ℕ) :
    (slicePoly n P m).coeff i = (P.coeff i).coeff m := by
  simp only [slicePoly, Polynomial.finsetSum_coeff]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hne
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [hP i (by omega), Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : i ≠ b := by rw [Finset.mem_range] at hb; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

private lemma coeff_mul_map_C_slice {n : ℕ} {P : Polynomial (Polynomial k)}
    (hP : ∀ i, n ≤ i → P.coeff i = 0) (G : Polynomial k) (j m : ℕ) :
    ((P * G.map Polynomial.C).coeff j).coeff m = (slicePoly n P m * G).coeff j := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro p _
  rw [Polynomial.coeff_map, mul_comm (P.coeff p.1), Polynomial.coeff_C_mul, mul_comm, coeff_slicePoly hP]

private lemma coeff_mul_X_ray_zero {P : Polynomial (Polynomial k)}
    (s : ℕ) (G : Polynomial k) (j : ℕ) :
    ((P * (Polynomial.C (Polynomial.X : Polynomial k) * Polynomial.X ^ s *
        G.map Polynomial.C)).coeff j).coeff 0 = 0 := by
  have hrw :
      P * (Polynomial.C (Polynomial.X : Polynomial k) * Polynomial.X ^ s * G.map Polynomial.C) =
      Polynomial.C (Polynomial.X : Polynomial k) * (P * (Polynomial.X ^ s * G.map Polynomial.C)) := by
    ring
  rw [hrw, Polynomial.coeff_C_mul, mul_comm, Polynomial.coeff_mul_X_zero]

private lemma coeff_mul_X_ray_succ {n : ℕ} {P : Polynomial (Polynomial k)}
    (hP : ∀ i, n ≤ i → P.coeff i = 0) (s : ℕ) (G : Polynomial k) (j m : ℕ) :
    ((P * (Polynomial.C (Polynomial.X : Polynomial k) * Polynomial.X ^ s *
        G.map Polynomial.C)).coeff j).coeff (m + 1) =
      (slicePoly n P m * (Polynomial.X ^ s * G)).coeff j := by
  have hrw :
      P * (Polynomial.C (Polynomial.X : Polynomial k) * Polynomial.X ^ s * G.map Polynomial.C) =
      Polynomial.C (Polynomial.X : Polynomial k) *
        (P * ((Polynomial.X ^ s * G).map Polynomial.C)) := by
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    ring
  rw [hrw, Polynomial.coeff_C_mul, mul_comm, Polynomial.coeff_mul_X,
    coeff_mul_map_C_slice hP]

/-- Monomial-ray Padé regularity for all large scales `d + 1 ≤ r ≤ M`: along
`t(X, Λ) = Λ · X^{M - r}` over `k[Λ]`, `PadeRegAt M r u_ray v_ray` holds unconditionally. -/
lemma padeRegAt_monomial_ray {Q Q' f u₀ v₀ : Polynomial k} {M d r : ℕ}
    (hcop : IsCoprime Q Q') (hd : 1 ≤ d) (hQ_deg : Q.natDegree = d)
    (hQ'_lt : Q'.natDegree < d) (hf_deg : f.natDegree = M + d)
    (hf_eq : Q * u₀ + Q' * v₀ = f)
    (hdr : d + 1 ≤ r) (hrM : r ≤ M) :
    let Λ : Polynomial k := Polynomial.X
    let u_ray : Polynomial (Polynomial k) :=
      u₀.map Polynomial.C + Polynomial.C Λ * Polynomial.X ^ (M - r) * Q'.map Polynomial.C
    let v_ray : Polynomial (Polynomial k) :=
      v₀.map Polynomial.C - Polynomial.C Λ * Polynomial.X ^ (M - r) * Q.map Polynomial.C
    PadeRegAt M r u_ray v_ray := by
  intro Λ u_ray v_ray A B hA hB hwin
  by_contra hne
  have hnot_both : ∃ i, i < r ∧ A.coeff i ≠ 0 ∨ i < r - 1 ∧ B.coeff i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    constructor
    · apply Polynomial.ext; intro i
      rw [Polynomial.coeff_zero]
      by_cases hi : i < r
      · exact (hall i).1 hi
      · exact hA i (by omega)
    · apply Polynomial.ext; intro i
      rw [Polynomial.coeff_zero]
      by_cases hi : i < r - 1
      · exact (hall i).2 hi
      · exact hB i (by omega)
  let e : ℕ := max ((Finset.range r).sup fun i => (A.coeff i).natDegree)
                   ((Finset.range (r - 1)).sup fun i => (B.coeff i).natDegree)
  have hA_le_e : ∀ i, (A.coeff i).natDegree ≤ e := by
    intro i
    by_cases hi : i < r
    · exact le_trans (Finset.le_sup (f := fun j => (A.coeff j).natDegree)
        (Finset.mem_range.mpr hi)) (le_max_left _ _)
    · simp [hA i (by omega)]
  have hB_le_e : ∀ i, (B.coeff i).natDegree ≤ e := by
    intro i
    by_cases hi : i < r - 1
    · exact le_trans (Finset.le_sup (f := fun j => (B.coeff j).natDegree)
        (Finset.mem_range.mpr hi)) (le_max_right _ _)
    · simp [hB i (by omega)]
  let A_e : Polynomial k := slicePoly r A e
  let B_e : Polynomial k := slicePoly (r - 1) B e
  have hAe_B_ne : A_e ≠ 0 ∨ B_e ≠ 0 := by
    by_cases hmax : (Finset.range (r - 1)).sup (fun i => (B.coeff i).natDegree) ≤
        (Finset.range r).sup (fun i => (A.coeff i).natDegree)
    · have he_eq : e = (Finset.range r).sup (fun i => (A.coeff i).natDegree) := max_eq_left hmax
      by_cases hA_all0 : ∀ i < r, A.coeff i = 0
      · rcases hnot_both with ⟨i₀, ⟨hi₀, hAi₀⟩ | ⟨hi₀, hBi₀⟩⟩
        · exact absurd (hA_all0 i₀ hi₀) hAi₀
        · have he0 : e = 0 := by
            have hle0 : (Finset.range r).sup (fun i => (A.coeff i).natDegree) ≤ 0 := by
              apply Finset.sup_le
              intro j hj; rw [hA_all0 j (Finset.mem_range.mp hj)]; simp
            omega
          have hBi₀_deg : (B.coeff i₀).natDegree = e := by
            have := hB_le_e i₀; omega
          right
          intro hB0
          have hc := congr_arg (fun p => p.coeff i₀) hB0
          rw [coeff_slicePoly hB, ← hBi₀_deg, Polynomial.coeff_zero] at hc
          exact Polynomial.leadingCoeff_ne_zero.mpr hBi₀ hc
      · push Not at hA_all0
        rcases hA_all0 with ⟨i₁, hi₁, hAi₁⟩
        obtain ⟨j, hj_mem, hj_sup⟩ := Finset.exists_mem_eq_sup (Finset.range r)
          ⟨i₁, Finset.mem_range.mpr hi₁⟩ (fun i => (A.coeff i).natDegree)
        -- Even cleaner: pick `j₀` directly by `e = 0` vs `0 < e`!
        by_cases he0 : e = 0
        · left
          intro hA0
          have hc := congr_arg (fun p => p.coeff i₁) hA0
          have hdeg0 : (A.coeff i₁).natDegree = e := by have := hA_le_e i₁; omega
          rw [coeff_slicePoly hA, ← hdeg0, Polynomial.coeff_zero] at hc
          exact Polynomial.leadingCoeff_ne_zero.mpr hAi₁ hc
        · left
          intro hA0
          have hc := congr_arg (fun p => p.coeff j) hA0
          rw [← he_eq] at hj_sup
          have hAj_ne' : A.coeff j ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hj_sup; exact he0 hj_sup
          rw [coeff_slicePoly hA, hj_sup, Polynomial.coeff_zero] at hc
          exact Polynomial.leadingCoeff_ne_zero.mpr hAj_ne' hc
    · have hgt : (Finset.range r).sup (fun i => (A.coeff i).natDegree) <
          (Finset.range (r - 1)).sup (fun i => (B.coeff i).natDegree) := not_le.mp hmax
      have he_eq : e = (Finset.range (r - 1)).sup (fun i => (B.coeff i).natDegree) :=
        max_eq_right hgt.le
      have he_pos : 0 < e := he_eq ▸ Nat.zero_lt_of_lt hgt
      have hne_rg : (Finset.range (r - 1)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sup_empty] at he_eq
        rw [Nat.bot_eq_zero] at he_eq; exact Nat.ne_of_gt he_pos he_eq
      obtain ⟨j, hj_mem, hj_sup⟩ := Finset.exists_mem_eq_sup (Finset.range (r - 1)) hne_rg
        (fun i => (B.coeff i).natDegree)
      rw [← he_eq] at hj_sup
      have hBj_ne : B.coeff j ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hj_sup; omega
      right
      intro hB0
      have hc := congr_arg (fun p => p.coeff j) hB0
      rw [coeff_slicePoly hB, hj_sup, Polynomial.coeff_zero] at hc
      exact Polynomial.leadingCoeff_ne_zero.mpr hBj_ne hc
  have hAe_hi : ∀ i, r ≤ i → A_e.coeff i = 0 := by
    intro i hi; rw [coeff_slicePoly hA, hA i hi, Polynomial.coeff_zero]
  have hBe_hi : ∀ i, r - 1 ≤ i → B_e.coeff i = 0 := by
    intro i hi; rw [coeff_slicePoly hB, hB i hi, Polynomial.coeff_zero]
  have hslice_ep1_A : slicePoly r A (e + 1) = 0 := by
    ext i
    rw [coeff_slicePoly hA, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hA_le_e i))
  have hslice_ep1_B : slicePoly (r - 1) B (e + 1) = 0 := by
    ext i
    rw [coeff_slicePoly hB, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hB_le_e i))
  -- Step 1: Extract `[Λ^{e + 1}]` across the Padé window to prove `A_e * Q + B_e * Q' = 0`.
  have hexpand : ∀ j : ℕ,
      (A * v_ray - B * u_ray).coeff j =
        (A * v₀.map Polynomial.C - B * u₀.map Polynomial.C).coeff j -
        (A * (Polynomial.C Λ * Polynomial.X ^ (M - r) * Q.map Polynomial.C) +
         B * (Polynomial.C Λ * Polynomial.X ^ (M - r) * Q'.map Polynomial.C)).coeff j := by
    intro j
    have hid_ray :
        A * v_ray - B * u_ray =
          (A * v₀.map Polynomial.C - B * u₀.map Polynomial.C) -
          (A * (Polynomial.C Λ * Polynomial.X ^ (M - r) * Q.map Polynomial.C) +
           B * (Polynomial.C Λ * Polynomial.X ^ (M - r) * Q'.map Polynomial.C)) := by
      dsimp [u_ray, v_ray]; ring
    rw [hid_ray, Polynomial.coeff_sub]
  have hAQ_zero : A_e * Q + B_e * Q' = 0 := by
    ext s
    rw [Polynomial.coeff_zero]
    by_cases hs : s < 2 * r - 1
    · have hw := congr_arg (fun q => q.coeff (e + 1)) (hwin s hs)
      rw [Polynomial.coeff_zero, hexpand, Polynomial.coeff_sub] at hw
      have hleft0 :
          ((A * v₀.map Polynomial.C - B * u₀.map Polynomial.C).coeff ((M - r) + s)).coeff (e + 1) = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
          coeff_mul_map_C_slice hA v₀ _ (e + 1), coeff_mul_map_C_slice hB u₀ _ (e + 1),
          hslice_ep1_A, hslice_ep1_B]
        simp
      have hright :
          ((A * (Polynomial.C Λ * Polynomial.X ^ (M - r) * Q.map Polynomial.C) +
            B * (Polynomial.C Λ * Polynomial.X ^ (M - r) * Q'.map Polynomial.C)).coeff
            ((M - r) + s)).coeff (e + 1) =
          (A_e * Q + B_e * Q').coeff s := by
        rw [Polynomial.coeff_add, Polynomial.coeff_add,
          coeff_mul_X_ray_succ hA (M - r) Q _ e, coeff_mul_X_ray_succ hB (M - r) Q' _ e,
          ← Polynomial.coeff_add]
        have hfactor :
            slicePoly r A e * (Polynomial.X ^ (M - r) * Q) +
              slicePoly (r - 1) B e * (Polynomial.X ^ (M - r) * Q') =
            Polynomial.X ^ (M - r) * (A_e * Q + B_e * Q') := by
          dsimp [A_e, B_e]; ring
        rw [hfactor, add_comm (M - r) s, Polynomial.coeff_X_pow_mul]
      rw [hleft0, hright, zero_sub, neg_eq_zero] at hw
      exact hw
    · have hQ_hi : ∀ i, d + 1 ≤ i → Q.coeff i = 0 := fun i hi =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ'_hi : ∀ i, d ≤ i → Q'.coeff i = 0 := fun i hi =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Polynomial.coeff_add,
        coeff_mul_zero_of_bounds hAe_hi hQ_hi (a := r) (b := d + 1) (by omega) (Or.inl (by omega)),
        coeff_mul_zero_of_bounds hBe_hi hQ'_hi (a := r - 1) (b := d) (by omega) (Or.inr hd),
        add_zero]
  -- Step 2: `IsCoprime Q Q'` gives `C_poly ≠ 0` with `B_e = -Q * C_poly`, `A_e = Q' * C_poly`,
  -- and `C_poly.natDegree + d ≤ r - 2`.
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  have hQ_dvd_Be : Q ∣ B_e := by
    have h1 : Q ∣ B_e * Q' := ⟨-A_e, by linear_combination hAQ_zero⟩
    exact hcop.dvd_of_dvd_mul_right h1
  rcases hQ_dvd_Be with ⟨C_neg, hBe_eq⟩
  let C_poly : Polynomial k := -C_neg
  have hBe_C : B_e = -Q * C_poly := by dsimp [C_poly]; rw [hBe_eq]; ring
  have hAe_C : A_e = Q' * C_poly := by
    have hmul : (A_e - Q' * C_poly) * Q = 0 := by
      have h1 : A_e * Q + (-Q * C_poly) * Q' = 0 := by rw [← hBe_C]; exact hAQ_zero
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hQ_ne)
  have hC_ne : C_poly ≠ 0 := by
    intro h0
    rcases hAe_B_ne with hA_ne | hB_ne
    · apply hA_ne; rw [hAe_C, h0, mul_zero]
    · apply hB_ne; rw [hBe_C, h0, mul_zero]
  have hBe_ne : B_e ≠ 0 := by
    rw [hBe_C]; exact mul_ne_zero (neg_ne_zero.mpr hQ_ne) hC_ne
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt2
    have hBe0 : B_e = 0 := poly_eq_zero_of_all_coeff (fun i _ => hBe_hi i (by omega))
    exact hBe_ne hBe0
  have hBe_deg_le : B_e.natDegree ≤ r - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn; exact hBe_hi n (by omega)
  have hC_deg_le : C_poly.natDegree + d ≤ r - 2 := by
    have hmul : B_e.natDegree = d + C_poly.natDegree := by
      rw [hBe_C, Polynomial.natDegree_mul (neg_ne_zero.mpr hQ_ne) hC_ne,
        Polynomial.natDegree_neg, hQ_deg]
    omega
  -- Step 3: Inspect `[Λ^e]` at `X`-degree `j_* = C_poly.natDegree + M + d ∈ [M - r, M + r - 2]`.
  let s_star : ℕ := C_poly.natDegree + d + r
  have hs_star_lt : s_star < 2 * r - 1 := by dsimp [s_star]; omega
  have hj_star_eq : (M - r) + s_star = C_poly.natDegree + (M + d) := by dsimp [s_star]; omega
  have hw_e := congr_arg (fun q => q.coeff e) (hwin s_star hs_star_lt)
  rw [Polynomial.coeff_zero, hj_star_eq, hexpand, Polynomial.coeff_sub] at hw_e
  have hCf_id : A_e * v₀ - B_e * u₀ = C_poly * f := by
    rw [hAe_C, hBe_C, ← hf_eq]; ring
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have hCf_ne : (C_poly * f).coeff (C_poly.natDegree + (M + d)) ≠ 0 := by
    have hdeg_Cf : (C_poly * f).natDegree = C_poly.natDegree + (M + d) := by
      rw [Polynomial.natDegree_mul hC_ne hf_ne, hf_deg]
    rw [← hdeg_Cf]
    exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hC_ne hf_ne)
  have hmain_term :
      ((A * v₀.map Polynomial.C - B * u₀.map Polynomial.C).coeff
        (C_poly.natDegree + (M + d))).coeff e =
      (C_poly * f).coeff (C_poly.natDegree + (M + d)) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
      coeff_mul_map_C_slice hA, coeff_mul_map_C_slice hB, ← Polynomial.coeff_sub]
    change (A_e * v₀ - B_e * u₀).coeff (C_poly.natDegree + (M + d)) = _
    rw [hCf_id]
  have hsub_term :
      ((A * (Polynomial.C Λ * Polynomial.X ^ (M - r) * Q.map Polynomial.C) +
        B * (Polynomial.C Λ * Polynomial.X ^ (M - r) * Q'.map Polynomial.C)).coeff
        (C_poly.natDegree + (M + d))).coeff e = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_add]
    cases e with
    | zero =>
      rw [coeff_mul_X_ray_zero, coeff_mul_X_ray_zero, add_zero]
    | succ e' =>
      rw [coeff_mul_X_ray_succ hA, coeff_mul_X_ray_succ hB]
      have hA'_hi : ∀ i, r ≤ i → (slicePoly r A e').coeff i = 0 := by
        intro i hi; rw [coeff_slicePoly hA, hA i hi, Polynomial.coeff_zero]
      have hB'_hi : ∀ i, r - 1 ≤ i → (slicePoly (r - 1) B e').coeff i = 0 := by
        intro i hi; rw [coeff_slicePoly hB, hB i hi, Polynomial.coeff_zero]
      have hXQ_hi : ∀ i, (M - r) + d + 1 ≤ i → (Polynomial.X ^ (M - r) * Q).coeff i = 0 := by
        intro i hi
        by_cases h0 : Polynomial.X ^ (M - r) * Q = 0
        · simp [h0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hQ_ne,
            Polynomial.natDegree_X_pow, hQ_deg]
          omega
      have hXQ'_hi : ∀ i, (M - r) + d ≤ i → (Polynomial.X ^ (M - r) * Q').coeff i = 0 := by
        intro i hi
        by_cases h0 : Polynomial.X ^ (M - r) * Q' = 0
        · simp [h0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hQ'_ne : Q' ≠ 0 := right_ne_zero_of_mul h0
          rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hQ'_ne,
            Polynomial.natDegree_X_pow]
          have := hQ'_lt
          omega
      rw [coeff_mul_zero_of_bounds hA'_hi hXQ_hi (a := r) (b := (M - r) + d + 1)
            (by omega) (Or.inl (by omega)),
          coeff_mul_zero_of_bounds hB'_hi hXQ'_hi (a := r - 1) (b := (M - r) + d)
            (by omega) (Or.inr (by omega)),
          add_zero]
  rw [hmain_term, hsub_term, sub_zero] at hw_e
  exact hCf_ne hw_e

private noncomputable def genericPoly (L : ℕ) :
    Polynomial (MvPolynomial (Fin (L + 1)) k) :=
  ∑ i : Fin (L + 1), Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i.1

private lemma map_genericPoly_eval (L : ℕ) (x : Fin (L + 1) → k) :
    (genericPoly (k := k) L).map (MvPolynomial.eval x) =
      ∑ i : Fin (L + 1), Polynomial.C (x i) * Polynomial.X ^ i.1 := by
  simp [genericPoly, Polynomial.map_sum]

private lemma coeff_eval_genericPoly (L : ℕ) (x : Fin (L + 1) → k) (m : ℕ) :
    (∑ i : Fin (L + 1), Polynomial.C (x i) * Polynomial.X ^ i.1).coeff m =
      if h : m < L + 1 then x ⟨m, h⟩ else 0 := by
  simp only [Polynomial.finsetSum_coeff]
  by_cases hm : m < L + 1
  · rw [dite_eq_left hm]
    let i₀ : Fin (L + 1) := ⟨m, hm⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hne
      have hval : i.1 ≠ m := fun heq => hne (Fin.ext heq)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval.symm]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · rw [dite_eq_right hm]
    apply Finset.sum_eq_zero
    intro i _
    have hval : m ≠ i.1 := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]

/-- **Prefix-Constrained Polynomial Zaremba Theorem (`prefix_constrained_linear_quotients`)**:
Over any infinite field `k`, for every non-empty prefix word `U` of positive-degree polynomials
(`d = deg(wordDen U) ≥ 1`) and every polynomial `f : Polynomial k` of degree `N ≥ 4 * d + 2`,
there exist a nonzero scalar `c : k` (`c ≠ 0`) and a list `V` of `N - d` linear (degree-1)
polynomials such that `wordDen (U ++ V) = Polynomial.C c * f`. -/
theorem prefix_constrained_linear_quotients [Infinite k]
    {U : List (Polynomial k)} (hU_ne : U ≠ [])
    (hU_pos : ∀ a ∈ U, 1 ≤ a.natDegree)
    {f : Polynomial k} (hf_deg : 4 * (wordDen U).natDegree + 2 ≤ f.natDegree) :
    ∃ (c : k) (V : List (Polynomial k)),
      c ≠ 0 ∧
      V.length = f.natDegree - (wordDen U).natDegree ∧
      (∀ a ∈ V, a.natDegree = 1) ∧
      wordDen (U ++ V) = Polynomial.C c * f := by
  let Q := wordDen U
  let Q' := polyWordMat U 0 1
  let d := Q.natDegree
  have hprops := nonempty_normal_word_props hU_ne hU_pos
  have hd : 1 ≤ d := hprops.1
  have hQ_ne : Q ≠ 0 := hprops.2.1
  have hQ'_ne : Q' ≠ 0 := hprops.2.2.1
  have hQ'_lt : Q'.natDegree < d := hprops.2.2.2
  have hcop : IsCoprime Q Q' := isCoprime_wordDen_right U
  let N := f.natDegree
  let M := N - d
  change 4 * d + 2 ≤ N at hf_deg
  have hM_ge : 3 * d + 2 ≤ M := by dsimp [M]; omega
  have hM_pos : 1 ≤ M := by omega
  let L := M - d - 1
  have hL_add : L + 1 + d = M := by dsimp [L]; omega
  obtain ⟨u₀, v₀, hf_eq, hu₀_ne, hu₀_deg, hv₀_hi⟩ :=
    exists_reduced_bezout hcop hd hQ'_lt (f := f) (by omega)
  change u₀.natDegree = M at hu₀_deg
  -- Multivariate polynomial family over `Mv = MvPolynomial (Fin (L + 1)) k`
  let liftMv : Polynomial k → Polynomial (MvPolynomial (Fin (L + 1)) k) :=
    Polynomial.map MvPolynomial.C
  let t_mv := genericPoly (k := k) L
  let u_mv := liftMv u₀ + t_mv * liftMv Q'
  let v_mv := liftMv v₀ - t_mv * liftMv Q
  -- Show `(padeMat M r u_mv v_mv).det ≠ 0` for every `1 ≤ r ≤ M`
  have hdet_ne : ∀ r ∈ Finset.Icc 1 M, (padeMat M r u_mv v_mv).det ≠ 0 := by
    intro r hr_mem
    rw [Finset.mem_Icc] at hr_mem
    rcases hr_mem with ⟨hr1, hrM⟩
    by_cases hrd : r ≤ d
    · -- Case 1 (`1 ≤ r ≤ d`): explicit prefix extension witness `U' = U ++ replicate r X`
      let Wr := List.replicate r (Polynomial.X : Polynomial k)
      let U' := U ++ Wr
      have hU'_ne : U' ≠ [] := by simp [U', hU_ne]
      have hU'_pos : ∀ a ∈ U', 1 ≤ a.natDegree := by
        intro a ha
        rw [List.mem_append] at ha
        rcases ha with h1 | h2
        · exact hU_pos a h1
        · rw [List.mem_replicate] at h2; simp [h2.2]
      have hU'_props := nonempty_normal_word_props hU'_ne hU'_pos
      have hU'_deg : (wordDen U').natDegree = d + r := by
        -- `deg(wordDen (U ++ replicate r X))` increases by `1` per `X`
        have hstep : ∀ m : ℕ, (wordDen (U ++ List.replicate m (Polynomial.X : Polynomial k))).natDegree =
            d + m := by
          intro m
          induction m with
          | zero => simp [d, Q]
          | succ m ih =>
            have hrep : U ++ List.replicate (m + 1) (Polynomial.X : Polynomial k) =
                (U ++ List.replicate m Polynomial.X) ++ [Polynomial.X] := by
              rw [List.replicate_succ', List.append_assoc]
            rw [hrep]
            let Um := U ++ List.replicate m (Polynomial.X : Polynomial k)
            have hUm_ne : Um ≠ [] := by simp [Um, hU_ne]
            have hUm_pos : ∀ a ∈ Um, 1 ≤ a.natDegree := by
              intro a ha
              rw [List.mem_append] at ha
              rcases ha with h1 | h2
              · exact hU_pos a h1
              · rw [List.mem_replicate] at h2; simp [h2.2]
            have hpUm := nonempty_normal_word_props hUm_ne hUm_pos
            have h00 : wordDen (Um ++ [Polynomial.X]) =
                wordDen Um * Polynomial.X + polyWordMat Um 0 1 := by
              simp [wordDen, polyWordMat_snoc, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
            have hmulUm : (wordDen Um * Polynomial.X).natDegree = (wordDen Um).natDegree + 1 := by
              rw [Polynomial.natDegree_mul hpUm.2.1 Polynomial.X_ne_zero, Polynomial.natDegree_X]
            rw [h00, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
            · rw [hmulUm]; change (wordDen (U ++ List.replicate m Polynomial.X)).natDegree + 1 = _; rw [ih]; omega
            · rw [hmulUm]; have := hpUm.2.2.2; omega
        exact hstep r
      obtain ⟨ur, vr, hfur_eq, hur_ne, hur_deg, hvr_hi⟩ :=
        exists_reduced_bezout (isCoprime_wordDen_right U') hU'_props.1 hU'_props.2.2.2
          (f := f) (by rw [hU'_deg]; omega)
      have hur_deg' : ur.natDegree = M - r := by
        rw [hur_deg, hU'_deg]; dsimp [M, N]; omega
      have hvr_hi' : ∀ i, M - r ≤ i → vr.coeff i = 0 := fun i hi =>
        hvr_hi i (by rw [hU'_deg]; omega)
      obtain ⟨hustar_ne, hustar_deg, hvstar_hi, hreg_star⟩ :=
        padeRegAt_replicate_X hr1 hrM hur_ne hur_deg' hvr_hi'
      let u_star := polyWordMat Wr 0 0 * ur + polyWordMat Wr 0 1 * vr
      let v_star := polyWordMat Wr 1 0 * ur + polyWordMat Wr 1 1 * vr
      change PadeRegAt M r u_star v_star at hreg_star
      have hf_star : Q * u_star + Q' * v_star = f := by
        have hmul_mat : polyWordMat U' = polyWordMat U * polyWordMat Wr :=
          polyWordMat_append U Wr
        have h00' : wordDen U' = Q * polyWordMat Wr 0 0 + Q' * polyWordMat Wr 1 0 := by
          change polyWordMat U' 0 0 = _; rw [hmul_mat]
          simp [Q, Q', wordDen, Matrix.mul_apply, Fin.sum_univ_two]
        have h01' : polyWordMat U' 0 1 = Q * polyWordMat Wr 0 1 + Q' * polyWordMat Wr 1 1 := by
          rw [hmul_mat]; simp [Q, Q', wordDen, Matrix.mul_apply, Fin.sum_univ_two]
        calc Q * u_star + Q' * v_star
            = (Q * polyWordMat Wr 0 0 + Q' * polyWordMat Wr 1 0) * ur +
              (Q * polyWordMat Wr 0 1 + Q' * polyWordMat Wr 1 1) * vr := by
              dsimp [u_star, v_star]; ring
          _ = wordDen U' * ur + polyWordMat U' 0 1 * vr := by rw [← h00', ← h01']
          _ = f := hfur_eq
      -- Since `Q * (v₀ - v_star)`? Wait: `Q * (u_star - u₀) + Q' * (v_star - v₀) = 0`, so `Q ∣ v₀ - v_star`
      have hQ_dvd_v : Q ∣ (v₀ - v_star) := by
        have h1 : Q ∣ (v₀ - v_star) * Q' := ⟨u_star - u₀, by linear_combination hf_eq - hf_star⟩
        exact hcop.dvd_of_dvd_mul_right h1
      rcases hQ_dvd_v with ⟨t_star, ht_v⟩
      have hv_star_eq : v_star = v₀ - t_star * Q := by linear_combination -ht_v
      have hu_star_eq : u_star = u₀ + t_star * Q' := by
        have hmul : Q * (u_star - (u₀ + t_star * Q')) = 0 := by
          linear_combination hf_star - hf_eq + Q' * ht_v
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hQ_ne)
      have ht_hi : ∀ i, L + 1 ≤ i → t_star.coeff i = 0 := by
        intro i hi
        by_cases ht0 : t_star = 0
        · simp [ht0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hQt_eq : t_star * Q = v₀ - v_star := by linear_combination ht_v.symm
          have hQt_le : (t_star * Q).natDegree ≤ M - 1 := by
            rw [hQt_eq, Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro n hn
            rw [Polynomial.coeff_sub, hv₀_hi n (by omega), hvstar_hi n (by omega), sub_zero]
          rw [Polynomial.natDegree_mul ht0 hQ_ne] at hQt_le
          change t_star.natDegree + d ≤ M - 1 at hQt_le
          omega
      let x_star : Fin (L + 1) → k := fun i => t_star.coeff i.1
      have hmap_t : t_mv.map (MvPolynomial.eval x_star) = t_star := by
        rw [map_genericPoly_eval]
        ext m
        rw [coeff_eval_genericPoly]
        by_cases hm : m < L + 1
        · simp [x_star, hm]
        · rw [dite_eq_right hm, ht_hi m (by omega)]
      have hmap_lift : ∀ p : Polynomial k, (liftMv p).map (MvPolynomial.eval x_star) = p := by
        intro p
        dsimp [liftMv]
        rw [Polynomial.map_map]
        have hcomp : (MvPolynomial.eval x_star).comp MvPolynomial.C = RingHom.id k := by
          ext c; simp
        rw [hcomp, Polynomial.map_id]
      have hmap_u : u_mv.map (MvPolynomial.eval x_star) = u_star := by
        dsimp [u_mv]
        rw [Polynomial.map_add, Polynomial.map_mul, hmap_lift, hmap_lift, hmap_t, hu_star_eq]
      have hmap_v : v_mv.map (MvPolynomial.eval x_star) = v_star := by
        dsimp [v_mv]
        rw [Polynomial.map_sub, Polynomial.map_mul, hmap_lift, hmap_lift, hmap_t, hv_star_eq]
      intro hdet0
      have heval := map_det_padeMat (MvPolynomial.eval x_star) M r u_mv v_mv
      rw [hdet0, map_zero, hmap_u, hmap_v] at heval
      exact ((det_padeMat_ne_zero_iff_padeRegAt hr1 u_star v_star).mpr hreg_star) heval.symm
    · -- Case 2 (`d + 1 ≤ r ≤ M`): Monomial ray specialization `t(X, Λ) = Λ · X^{M - r}` over `k[Λ]`
      have hdr : d + 1 ≤ r := by omega
      have hMr_le : M - r < L + 1 := by omega
      let i_ray : Fin (L + 1) := ⟨M - r, hMr_le⟩
      let φ_ray : MvPolynomial (Fin (L + 1)) k →+* Polynomial k :=
        MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = i_ray then Polynomial.X else 0)
      have hmap_lift : ∀ p : Polynomial k, (liftMv p).map φ_ray = p.map Polynomial.C := by
        intro p
        dsimp [liftMv, φ_ray]
        rw [Polynomial.map_map]
        have hcomp : (MvPolynomial.eval₂Hom Polynomial.C
            (fun i : Fin (L + 1) => if i = i_ray then (Polynomial.X : Polynomial k) else 0)).comp
            MvPolynomial.C = Polynomial.C := by
          ext c; simp
        rw [hcomp]
      have hmap_t : t_mv.map φ_ray =
          Polynomial.C (Polynomial.X : Polynomial k) * Polynomial.X ^ (M - r) := by
        dsimp [t_mv, genericPoly]
        rw [Polynomial.map_sum, Finset.sum_eq_single i_ray]
        · simp [φ_ray, i_ray]
        · intro j _ hne
          simp [φ_ray, hne]
        · intro hnot; exact absurd (Finset.mem_univ i_ray) hnot
      let u_ray : Polynomial (Polynomial k) :=
        u₀.map Polynomial.C +
          Polynomial.C (Polynomial.X : Polynomial k) * Polynomial.X ^ (M - r) * Q'.map Polynomial.C
      let v_ray : Polynomial (Polynomial k) :=
        v₀.map Polynomial.C -
          Polynomial.C (Polynomial.X : Polynomial k) * Polynomial.X ^ (M - r) * Q.map Polynomial.C
      have hmap_u : u_mv.map φ_ray = u_ray := by
        dsimp [u_mv, u_ray]
        rw [Polynomial.map_add, Polynomial.map_mul, hmap_lift, hmap_lift, hmap_t]
      have hmap_v : v_mv.map φ_ray = v_ray := by
        dsimp [v_mv, v_ray]
        rw [Polynomial.map_sub, Polynomial.map_mul, hmap_lift, hmap_lift, hmap_t]
      have hreg_ray : PadeRegAt M r u_ray v_ray :=
        padeRegAt_monomial_ray hcop hd rfl hQ'_lt (by dsimp [M, N] at *; omega) hf_eq hdr hrM
      intro hdet0
      have heval := map_det_padeMat φ_ray M r u_mv v_mv
      rw [hdet0, map_zero, hmap_u, hmap_v] at heval
      exact ((det_padeMat_ne_zero_iff_padeRegAt hr1 u_ray v_ray).mpr hreg_ray) heval.symm
  -- Multiply `MvPolynomial.X (Fin.last L)` by all `M` nonzero Padé determinants over `[Infinite k]`
  let P_all : MvPolynomial (Fin (L + 1)) k :=
    MvPolynomial.X (Fin.last L) * ∏ r ∈ Finset.Icc 1 M, (padeMat M r u_mv v_mv).det
  have hP_ne : P_all ≠ 0 := by
    apply mul_ne_zero (MvPolynomial.X_ne_zero _)
    rw [Finset.prod_ne_zero_iff]
    exact hdet_ne
  have hex_x : ∃ x : Fin (L + 1) → k, MvPolynomial.eval x P_all ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hP_ne
    rw [MvPolynomial.funext_iff]
    intro x; simp [hall0 x]
  rcases hex_x with ⟨x, hx_ne⟩
  dsimp [P_all] at hx_ne
  rw [map_mul, map_prod] at hx_ne
  have hxL_ne : x (Fin.last L) ≠ 0 := by
    have h1 := left_ne_zero_of_mul hx_ne
    simpa using h1
  have hprod_ne : ∀ r ∈ Finset.Icc 1 M,
      MvPolynomial.eval x (padeMat M r u_mv v_mv).det ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx_ne)
  let t : Polynomial k := ∑ i : Fin (L + 1), Polynomial.C (x i) * Polynomial.X ^ i.1
  let u_t : Polynomial k := u₀ + t * Q'
  let v_t : Polynomial k := v₀ - t * Q
  have ht_deg : t.natDegree = L := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [coeff_eval_genericPoly]
      exact dite_eq_right (by omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_eval_genericPoly, dite_eq_left (Nat.lt_succ_self L)]
      exact hxL_ne
  have ht_ne : t ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p => p.coeff L) h0
    rw [coeff_eval_genericPoly, dite_eq_left (Nat.lt_succ_self L), Polynomial.coeff_zero] at hc
    exact hxL_ne hc
  have hut_deg : u_t.natDegree = M := by
    dsimp [u_t]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hu₀_deg
    · rw [hu₀_deg, Polynomial.natDegree_mul ht_ne hQ'_ne, ht_deg]
      omega
  have hut_ne : u_t ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hut_deg; omega
  have hvt_hi : ∀ i, M ≤ i → v_t.coeff i = 0 := by
    intro i hi
    dsimp [v_t]
    rw [Polynomial.coeff_sub, hv₀_hi i (by omega), zero_sub, neg_eq_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Polynomial.natDegree_mul ht_ne hQ_ne, ht_deg]
    change L + d < i
    omega
  have hmap_lift : ∀ p : Polynomial k, (liftMv p).map (MvPolynomial.eval x) = p := by
    intro p
    dsimp [liftMv]
    rw [Polynomial.map_map]
    have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id k := by ext c; simp
    rw [hcomp, Polynomial.map_id]
  have hreg_all : ∀ r, 1 ≤ r → r ≤ M → PadeRegAt M r u_t v_t := by
    intro r hr1 hrM
    rw [← det_padeMat_ne_zero_iff_padeRegAt hr1]
    have heval := map_det_padeMat (MvPolynomial.eval x) M r u_mv v_mv
    have hu_eq : u_mv.map (MvPolynomial.eval x) = u_t := by
      dsimp [u_mv, u_t, t, t_mv]
      rw [Polynomial.map_add, Polynomial.map_mul, hmap_lift, hmap_lift, map_genericPoly_eval]
    have hv_eq : v_mv.map (MvPolynomial.eval x) = v_t := by
      dsimp [v_mv, v_t, t, t_mv]
      rw [Polynomial.map_sub, Polynomial.map_mul, hmap_lift, hmap_lift, map_genericPoly_eval]
    rw [hu_eq, hv_eq] at heval
    rw [← heval]
    exact hprod_ne r (Finset.mem_Icc.mpr ⟨hr1, hrM⟩)
  obtain ⟨c_u, V, hcu_ne, hV_len, hV_deg, hut_eq, hvt_eq⟩ :=
    euclid_linear_word_of_padeReg hM_pos hut_ne hut_deg hvt_hi hreg_all
  have hUV_den : Polynomial.C c_u * wordDen (U ++ V) = f := by
    have hmat := polyWordMat_append U V
    have h00 : wordDen (U ++ V) = Q * wordDen V + Q' * wordNum V := by
      change polyWordMat (U ++ V) 0 0 = _
      rw [hmat]; simp [Q, Q', wordDen, wordNum, Matrix.mul_apply, Fin.sum_univ_two]
    calc Polynomial.C c_u * wordDen (U ++ V)
        = Q * (Polynomial.C c_u * wordDen V) + Q' * (Polynomial.C c_u * wordNum V) := by
          rw [h00]; ring
      _ = Q * u_t + Q' * v_t := by rw [← hut_eq, ← hvt_eq]
      _ = Q * u₀ + Q' * v₀ := by dsimp [u_t, v_t]; ring
      _ = f := hf_eq
  refine ⟨c_u⁻¹, V, inv_ne_zero hcu_ne, hV_len, hV_deg, ?_⟩
  calc wordDen (U ++ V)
      = Polynomial.C c_u⁻¹ * (Polynomial.C c_u * wordDen (U ++ V)) := by
        rw [← mul_assoc, ← Polynomial.C.map_mul, inv_mul_cancel₀ hcu_ne, map_one, one_mul]
    _ = Polynomial.C c_u⁻¹ * f := by rw [hUV_den]

end MonomialRayAndZaremba

end TruthMines.Results.PowerSeriesLittlewood
