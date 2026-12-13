import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TruthMines.HyperellipticEffectiveShafarevich.OddDegreeWeierstrassAndGoodReduction

/-!
# Binary Forms, Fixed-Degree Discriminants, and General-Genus Hyperelliptic Curves

This module develops the algebraic and local-valuation foundations for homogeneous binary forms of
arbitrary degree `n ≥ 2` under `GL₂` / `SL₂` equivalence and for general hyperelliptic curves of
genus `g ≥ 1` **without** requiring a `K`-rational Weierstrass point (following Lockhart,
*Trans. Amer. Math. Soc.* **342**, 1994; von Känel, *J. Théor. Nombres Bordeaux* **26**, 2014,
Section 2 & Theorem (ii); and Evertse–Győry, *Discriminant Equations in Diophantine Number Theory*,
Cambridge Univ. Press, 2017, Chapters 13–14):

1. **Homogeneous Binary-Form `M₂(R)` Action on Bounded-Degree Polynomials (`binaryFormAct`)**:
   Represents a degree-`n` homogeneous binary form `F(X, Z) = ∑_{j=0}^n c_j X^j Z^{n-j}` by a
   univariate polynomial `f : R[X]` with `f.natDegree ≤ n`, defines the left `Matrix (Fin 2) (Fin 2) R`
   action `binaryFormAct n A f`, and proves graded multiplicativity
   `binaryFormAct (m + k) A (f * g) = binaryFormAct m A f * binaryFormAct k A g`, exact associative
   action `binaryFormAct n (A * B) f = binaryFormAct n A (binaryFormAct n B f)`, and integer-shift
   leading-coefficient non-vanishing (`exists_nat_shift_coeff_top_ne_zero`).
2. **Fixed-Degree Binary-Form Discriminant (`binaryFormDiscr`) & Exact `GL₂`-Covariance**:
   Defines `binaryFormDiscr n f` via a fixed `(2n - 1) × (2n - 1)` modified Sylvester matrix
   `binaryFormSylvester n f` (commuting unconditionally with every ring homomorphism `φ : R →+* S`,
   even when `φ (f.coeff n) = 0`), proves `binaryFormDiscr n (C c * f) = c ^ (2 * n - 2) * binaryFormDiscr n f`,
   relates `binaryFormDiscr n f` to root differences over a splitting field, and establishes universal
   `GL₂`-covariance `binaryFormDiscr n (binaryFormAct n A f) = A.det ^ (n * (n - 1)) * binaryFormDiscr n f`.
3. **General-Genus Hyperelliptic Curves (`GeneralHyperellipticCurve K g`), Dyadic Lockhart
   Integrality, Intrinsic Minimal Discriminant (`logMinDiscr`), & Pointless Non-Vacuity Witness**:
   Formalizes general degree-`(2g + 2)` Weierstrass hyperelliptic models `Y² + Q(X) Y = P(X)`
   (`deg P ≤ 2g + 2`, `deg Q ≤ g + 1`) and their full `GL₂(K) ⋉ (Kˣ × K[X]_{≤ g+1})` isomorphism
   group `GeneralHyperellipticChange K g`, proves `0 ≤ ordPlace v W.Δ` for every locally `v`-integral
   model (including ramified dyadic places `v ∣ 2`) via Euler homogeneous derivative cancellation and
   Gauss's Lemma, defines the isomorphism-invariant logarithmic minimal discriminant `W.logMinDiscr`,
   and constructs for every genus `g ≥ 1` an explicit `ℤ`-integral curve over `ℚ`
   (`pointlessEvenHyperellipticCurve g hg`, `Y² = -X^{2g+2} - 1`) with **no `ℚ`-rational points and
   no `ℚ`-rational Weierstrass points**.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical Finset BigOperators NumberField Polynomial Matrix
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

namespace TruthMines.GeneralHyperellipticShafarevichAndBinaryForms

/-! ## Section 1: Homogeneous Binary-Form Action on Bounded-Degree Polynomials -/

/-- Left homogeneous degree-`n` binary-form action of `A : Matrix (Fin 2) (Fin 2) R` on `f : R[X]`
(representing `F(X, Z) = ∑_{j=0}^n (f.coeff j) X^j Z^{n-j}` under `(X, Z) ↦ (X, Z) * A`, i.e.,
`X ↦ A 0 0 * X + A 1 0 * Z` and `Z ↦ A 0 1 * X + A 1 1 * Z` dehomogenized at `Z = 1`). -/
def binaryFormAct {R : Type*} [CommRing R] (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R)
    (f : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (n + 1),
    C (f.coeff j) * (C (A 0 0) * X + C (A 1 0)) ^ j *
      (C (A 0 1) * X + C (A 1 1)) ^ (n - j)

private lemma natDegree_linear_le_one {R : Type*} [CommRing R] (a b : R) :
    (C a * X + C b : R[X]).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le a X).trans Polynomial.natDegree_X_le
  · simp

lemma binaryFormAct_natDegree_le {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (f : R[X]) :
    (binaryFormAct n A f).natDegree ≤ n := by
  unfold binaryFormAct
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 :
      (C (f.coeff j) * (C (A 0 0) * X + C (A 1 0)) ^ j).natDegree ≤ j := by
    calc
      (C (f.coeff j) * (C (A 0 0) * X + C (A 1 0)) ^ j).natDegree
        ≤ ((C (A 0 0) * X + C (A 1 0)) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ j * (C (A 0 0) * X + C (A 1 0)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ j * 1 := Nat.mul_le_mul_left j (natDegree_linear_le_one _ _)
      _ = j := Nat.mul_one j
  have h2 : ((C (A 0 1) * X + C (A 1 1)) ^ (n - j)).natDegree ≤ n - j := by
    calc
      ((C (A 0 1) * X + C (A 1 1)) ^ (n - j)).natDegree
        ≤ (n - j) * (C (A 0 1) * X + C (A 1 1)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (n - j) * 1 := Nat.mul_le_mul_left _ (natDegree_linear_le_one _ _)
      _ = n - j := Nat.mul_one _
  calc
    (C (f.coeff j) * (C (A 0 0) * X + C (A 1 0)) ^ j *
        (C (A 0 1) * X + C (A 1 1)) ^ (n - j)).natDegree
      ≤ (C (f.coeff j) * (C (A 0 0) * X + C (A 1 0)) ^ j).natDegree +
          ((C (A 0 1) * X + C (A 1 1)) ^ (n - j)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ j + (n - j) := Nat.add_le_add h1 h2
    _ = n := Nat.add_sub_of_le hj_le

@[simp]
lemma binaryFormAct_zero {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) :
    binaryFormAct n A (0 : R[X]) = 0 := by
  simp [binaryFormAct]

lemma binaryFormAct_C_mul {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (c : R) (f : R[X]) :
    binaryFormAct n A (C c * f) = C c * binaryFormAct n A f := by
  unfold binaryFormAct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.C_mul]
  ring

lemma binaryFormAct_add {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (f g : R[X]) :
    binaryFormAct n A (f + g) = binaryFormAct n A f + binaryFormAct n A g := by
  unfold binaryFormAct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_add, Polynomial.C_add]
  ring

lemma binaryFormAct_neg {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (f : R[X]) :
    binaryFormAct n A (-f) = -binaryFormAct n A f := by
  have h := binaryFormAct_C_mul n A (-1 : R) f
  simpa using h

lemma binaryFormAct_sub {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (f g : R[X]) :
    binaryFormAct n A (f - g) = binaryFormAct n A f - binaryFormAct n A g := by
  rw [sub_eq_add_neg, binaryFormAct_add, binaryFormAct_neg, sub_eq_add_neg]

lemma binaryFormAct_finset_sum {R ι : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (s : Finset ι) (F : ι → R[X]) :
    binaryFormAct n A (∑ i ∈ s, F i) = ∑ i ∈ s, binaryFormAct n A (F i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih => rw [Finset.sum_cons, binaryFormAct_add, ih, Finset.sum_cons]

lemma binaryFormAct_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) (f : R[X]) :
    (binaryFormAct n A f).map φ = binaryFormAct n (A.map φ) (f.map φ) := by
  unfold binaryFormAct
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]

lemma binaryFormAct_X_pow {R : Type*} [CommRing R] {n j : ℕ} (hj : j ≤ n)
    (A : Matrix (Fin 2) (Fin 2) R) :
    binaryFormAct n A ((X : R[X]) ^ j) =
      (C (A 0 0) * X + C (A 1 0)) ^ j * (C (A 0 1) * X + C (A 1 1)) ^ (n - j) := by
  unfold binaryFormAct
  have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  rw [Finset.sum_eq_single j]
  · simp [Polynomial.coeff_X_pow]
  · intro k _ hkj
    simp [Polynomial.coeff_X_pow, hkj]
  · intro hnot
    exact (hnot hmem).elim

lemma binaryFormAct_one {R : Type*} [CommRing R] {n : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ n) :
    binaryFormAct n (1 : Matrix (Fin 2) (Fin 2) R) f = f := by
  unfold binaryFormAct
  have h00 : (1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := rfl
  have h10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := rfl
  have h01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := rfl
  have h11 : (1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := rfl
  rw [h00, h10, h01, h11]
  simp only [Polynomial.C_1, Polynomial.C_0, one_mul, zero_mul, add_zero, zero_add, one_pow,
    mul_one]
  conv_rhs => rw [Polynomial.as_sum_range' f (n + 1) (Nat.lt_succ_of_le hf)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Polynomial.C_mul_X_pow_eq_monomial

private lemma as_sum_range_le {R : Type*} [CommRing R] {f : R[X]} {m : ℕ}
    (hf : f.natDegree ≤ m) :
    f = ∑ i ∈ Finset.range (m + 1), C (f.coeff i) * X ^ i := by
  conv_lhs => rw [Polynomial.as_sum_range' f (m + 1) (Nat.lt_succ_of_le hf)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Polynomial.C_mul_X_pow_eq_monomial.symm

/-- Graded multiplicativity of `binaryFormAct`: acting in degree `m + k` on `f * g` equals the
product of the degree-`m` action on `f` and the degree-`k` action on `g`. -/
theorem binaryFormAct_mul_poly {R : Type*} [CommRing R] {m k : ℕ}
    (A : Matrix (Fin 2) (Fin 2) R) {f g : R[X]}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ k) :
    binaryFormAct (m + k) A (f * g) = binaryFormAct m A f * binaryFormAct k A g := by
  rw [as_sum_range_le hf, as_sum_range_le hg, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [binaryFormAct_finset_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hterm :
      C (f.coeff i) * X ^ i * (C (g.coeff j) * X ^ j) =
        C (f.coeff i * g.coeff j) * (X : R[X]) ^ (i + j) := by
    rw [Polynomial.C_mul, pow_add]; ring
  rw [hterm, binaryFormAct_C_mul, binaryFormAct_C_mul, binaryFormAct_C_mul,
    binaryFormAct_X_pow (Nat.add_le_add hi_le hj_le),
    binaryFormAct_X_pow hi_le, binaryFormAct_X_pow hj_le]
  have hsub : m + k - (i + j) = (m - i) + (k - j) := by omega
  rw [hsub, pow_add, pow_add, Polynomial.C_mul]
  ring

lemma binaryFormAct_pow {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin 2) (Fin 2) R) {f : R[X]} (hf : f.natDegree ≤ m) (r : ℕ) :
    binaryFormAct (r * m) A (f ^ r) = (binaryFormAct m A f) ^ r := by
  induction r with
  | zero =>
    simp [binaryFormAct]
  | succ s ih =>
    have hdeg_pow : (f ^ s).natDegree ≤ s * m :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left s hf)
    rw [Nat.succ_mul, pow_succ, binaryFormAct_mul_poly A hdeg_pow hf, ih, pow_succ]

lemma binaryFormAct_finset_prod_linear {R ι : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (s : Finset ι) (α β : ι → R) :
    binaryFormAct s.card A (∏ i ∈ s, (C (α i) * X + C (β i))) =
      ∏ i ∈ s, binaryFormAct 1 A (C (α i) * X + C (β i)) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [binaryFormAct]
  | cons a t hat ih =>
    have hdeg_t : (∏ i ∈ t, (C (α i) * X + C (β i))).natDegree ≤ t.card := by
      have hrec :
          ∀ u : Finset ι, (∏ i ∈ u, (C (α i) * X + C (β i))).natDegree ≤ u.card := by
        intro u
        induction u using Finset.cons_induction with
        | empty => simp
        | cons b w _ ihu =>
          rw [Finset.prod_cons, Finset.card_cons]
          calc
            ((C (α b) * X + C (β b)) * ∏ i ∈ w, (C (α i) * X + C (β i))).natDegree
              ≤ (C (α b) * X + C (β b)).natDegree +
                  (∏ i ∈ w, (C (α i) * X + C (β i))).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 1 + w.card := Nat.add_le_add (natDegree_linear_le_one _ _) ihu
            _ = w.card + 1 := Nat.add_comm 1 w.card
      exact hrec t
    rw [Finset.prod_cons, Finset.card_cons, Nat.add_comm t.card 1,
      binaryFormAct_mul_poly A (natDegree_linear_le_one _ _) hdeg_t, ih, Finset.prod_cons]

lemma binaryFormAct_linear {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (α β : R) :
    binaryFormAct 1 A (C α * X + C β) =
      C (α * A 0 0 + β * A 0 1) * X + C (α * A 1 0 + β * A 1 1) := by
  have hX : binaryFormAct 1 A (X : R[X]) = C (A 0 0) * X + C (A 1 0) := by
    simpa using binaryFormAct_X_pow (n := 1) (j := 1) le_rfl A
  have h1 : binaryFormAct 1 A (1 : R[X]) = C (A 0 1) * X + C (A 1 1) := by
    simpa using binaryFormAct_X_pow (n := 1) (j := 0) (Nat.zero_le 1) A
  have hCβ : C β = C β * (1 : R[X]) := (mul_one _).symm
  rw [binaryFormAct_add, binaryFormAct_C_mul, hX, hCβ, binaryFormAct_C_mul, h1]
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Associativity of the left `M₂(R)` action on degree-`n` binary forms:
`binaryFormAct n (A * B) f = binaryFormAct n A (binaryFormAct n B f)` whenever `f.natDegree ≤ n`. -/
theorem binaryFormAct_mul {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin 2) (Fin 2) R) {f : R[X]} (hf : f.natDegree ≤ n) :
    binaryFormAct n (A * B) f = binaryFormAct n A (binaryFormAct n B f) := by
  rw [as_sum_range_le hf, binaryFormAct_finset_sum, binaryFormAct_finset_sum,
    binaryFormAct_finset_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [binaryFormAct_C_mul, binaryFormAct_C_mul, binaryFormAct_C_mul]
  congr 1
  rw [binaryFormAct_X_pow hj_le B, binaryFormAct_X_pow hj_le (A * B)]
  have hn_split : n = j + (n - j) := (Nat.add_sub_of_le hj_le).symm
  let L₁ : R[X] := C (B 0 0) * X + C (B 1 0)
  let L₂ : R[X] := C (B 0 1) * X + C (B 1 1)
  have hL₁_deg : L₁.natDegree ≤ 1 := natDegree_linear_le_one _ _
  have hL₂_deg : L₂.natDegree ≤ 1 := natDegree_linear_le_one _ _
  have hpow₁ : (L₁ ^ j).natDegree ≤ j := by
    simpa using (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hL₁_deg))
  have hpow₂ : (L₂ ^ (n - j)).natDegree ≤ n - j := by
    simpa using (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (n - j) hL₂_deg))
  have hrhs :
      binaryFormAct n A (L₁ ^ j * L₂ ^ (n - j)) =
        binaryFormAct j A (L₁ ^ j) * binaryFormAct (n - j) A (L₂ ^ (n - j)) := by
    have h := binaryFormAct_mul_poly A hpow₁ hpow₂
    rwa [← hn_split] at h
  have hp1 : binaryFormAct j A (L₁ ^ j) = (binaryFormAct 1 A L₁) ^ j := by
    simpa using binaryFormAct_pow A hL₁_deg j
  have hp2 : binaryFormAct (n - j) A (L₂ ^ (n - j)) = (binaryFormAct 1 A L₂) ^ (n - j) := by
    simpa using binaryFormAct_pow A hL₂_deg (n - j)
  change _ = binaryFormAct n A (L₁ ^ j * L₂ ^ (n - j))
  rw [hrhs, hp1, hp2]
  have hA1 : binaryFormAct 1 A L₁ = C ((A * B) 0 0) * X + C ((A * B) 1 0) := by
    dsimp only [L₁]
    rw [binaryFormAct_linear]
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hA2 : binaryFormAct 1 A L₂ = C ((A * B) 0 1) * X + C ((A * B) 1 1) := by
    dsimp only [L₂]
    rw [binaryFormAct_linear]
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [hA1, hA2]

/-- Top degree-`n` coefficient of `binaryFormAct n !![1, t; 0, 1] f`:
`∑_{j=0}^n f.coeff j * t ^ (n - j)`. -/
lemma coeff_top_binaryFormAct_upper_shift {R : Type*} [CommRing R] (n : ℕ) (t : R) (f : R[X]) :
    (binaryFormAct n !![1, t; 0, 1] f).coeff n =
      ∑ j ∈ Finset.range (n + 1), f.coeff j * t ^ (n - j) := by
  unfold binaryFormAct
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h00 : (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := rfl
  have h10 : (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := rfl
  have h01 : (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) R) 0 1 = t := rfl
  have h11 : (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := rfl
  rw [h00, h10, h01, h11]
  simp only [Polynomial.C_1, Polynomial.C_0, one_mul, add_zero, mul_assoc,
    Polynomial.coeff_C_mul]
  congr 1
  have hshift :
      (X ^ j * (C t * X + 1) ^ (n - j)).coeff n =
        ((C t * X + 1 : R[X]) ^ (n - j)).coeff (n - j) := by
    rw [mul_comm]
    have h := Polynomial.coeff_mul_X_pow ((C t * X + 1 : R[X]) ^ (n - j)) j (n - j)
    rwa [Nat.sub_add_cancel hj_le] at h
  rw [hshift]
  have hlead :
      ∀ m : ℕ, ((C t * X + 1 : R[X]) ^ m).coeff m = t ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add]
      have hdeg_r : ((C t * X + 1 : R[X]) ^ r).natDegree ≤ r := by
        calc
          ((C t * X + 1 : R[X]) ^ r).natDegree
            ≤ r * (C t * X + 1 : R[X]).natDegree := Polynomial.natDegree_pow_le
          _ ≤ r * 1 := Nat.mul_le_mul_left r (by simpa using natDegree_linear_le_one t 1)
          _ = r := Nat.mul_one r
      have hvan : ((C t * X + 1 : R[X]) ^ r).coeff (r + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg_r)
      rw [hvan, add_zero, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih,
        pow_succ]
  exact hlead (n - j)

/-- Identity principle for univariate polynomials over a `CharZero` field: if `P.eval (m : K) = 0`
for all `m : ℕ` outside a finite excluded set `bad : Finset K`, then `P = 0`. -/
lemma poly_eq_zero_of_forall_nat_eval_zero_outside {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (bad : Finset K)
    (heval : ∀ m : ℕ, (m : K) ∉ bad → P.eval (m : K) = 0) :
    P = 0 := by
  by_contra hP
  let N : ℕ := bad.card + P.natDegree + 1
  let T : Finset K := (Finset.range N).image (Nat.cast : ℕ → K)
  have hT_card : T.card = N := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : T \ bad ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨hxT, hx_not⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_image.mp hxT with ⟨m, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
    exact heval m hx_not
  have hroots_le : (T \ bad).card ≤ P.natDegree := by
    calc
      (T \ bad).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hsplit_card : T.card ≤ (T \ bad).card + bad.card := by
    have h1 : T ⊆ (T \ bad) ∪ bad := fun x hx => by
      by_cases hxb : x ∈ bad
      · exact Finset.mem_union_right _ hxb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxb⟩)
    exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  omega

/-- Over any field `K` of characteristic zero, any nonzero polynomial `f : K[X]` with
`f.natDegree ≤ n` admits a shift `c ∈ Finset.range (n + 1)` (`!![1, (c : K); 0, 1] ∈ SL₂(ℤ)`)
making the degree-`n` coefficient nonzero. -/
lemma exists_nat_shift_coeff_top_ne_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {f : K[X]} (hf0 : f ≠ 0) (hf_deg : f.natDegree ≤ n) :
    ∃ c ∈ Finset.range (n + 1),
      (binaryFormAct n !![1, (c : K); 0, 1] f).coeff n ≠ 0 := by
  by_contra hall
  push Not at hall
  let P_rev : K[X] := ∑ k ∈ Finset.range (n + 1), C (f.coeff (n - k)) * X ^ k
  have hPrev_deg : P_rev.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (f.coeff (n - k)) k).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hPrev_coeff : ∀ k ≤ n, P_rev.coeff k = f.coeff (n - k) := by
    intro k hk
    dsimp only [P_rev]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro r _ hrk; simp [Ne.symm hrk]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  have hPrev_ne : P_rev ≠ 0 := by
    intro h0
    apply hf0
    rw [as_sum_range_le hf_deg]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcoeff : f.coeff j = P_rev.coeff (n - j) := by
      rw [hPrev_coeff (n - j) (Nat.sub_le n j), Nat.sub_sub_self hj_le]
    rw [hcoeff, h0, Polynomial.coeff_zero, Polynomial.C_0, zero_mul]
  have hPrev_eval : ∀ c ∈ Finset.range (n + 1), P_rev.eval (c : K) = 0 := by
    intro c hc
    have h1 := hall c hc
    rw [coeff_top_binaryFormAct_upper_shift] at h1
    dsimp only [P_rev]
    rw [Polynomial.eval_finsetSum]
    have hbij :
        (∑ k ∈ Finset.range (n + 1), (C (f.coeff (n - k)) * X ^ k).eval (c : K)) =
          ∑ j ∈ Finset.range (n + 1), f.coeff j * (c : K) ^ (n - j) := by
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n k))
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1' : k₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
        have h2' : k₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
        omega
      · intro j hj
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact ⟨n - j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n j)),
          Nat.sub_sub_self hj'⟩
      · intro k hk
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [Nat.sub_sub_self hk']
    rw [hbij, h1]
  let T : Finset K := (Finset.range (n + 1)).image (Nat.cast : ℕ → K)
  have hT_card : T.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hT_sub : T ⊆ P_rev.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPrev_ne, Polynomial.IsRoot]
    exact hPrev_eval c hc
  have hle : n + 1 ≤ n := by
    calc
      n + 1 = T.card := hT_card.symm
      _ ≤ P_rev.roots.toFinset.card := Finset.card_le_card hT_sub
      _ ≤ P_rev.roots.card := Multiset.toFinset_card_le _
      _ ≤ P_rev.natDegree := Polynomial.card_roots' P_rev
      _ ≤ n := hPrev_deg
  omega

/-! ## Section 2: Fixed-Degree Binary-Form Discriminant & Universal `GL₂`-Covariance -/

/-- Fixed `(2n - 1) × (2n - 1)` modified Sylvester matrix of a degree-`n` binary form `f : R[X]`
(`n ≥ 1`), obtained by replacing the bottom row `2n - 2` of `f.derivative.sylvester f (n - 1) n`
with `(0, ..., 1, 0, ..., n)` (matching `Polynomial.sylvesterDeriv` when `f.natDegree = n`, while
remaining of fixed size and ring-homomorphism functorial even when `f.coeff n = 0`). -/
def binaryFormSylvester {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) :
    Matrix (Fin (n - 1 + n)) (Fin (n - 1 + n)) R :=
  if hn : n = 0 then 0
  else (f.derivative.sylvester f (n - 1) n).updateRow ⟨2 * n - 2, by omega⟩
    (fun j => if (j : ℕ) = n - 2 then 1 else if (j : ℕ) = 2 * n - 2 then (n : R) else 0)

/-- Homogeneous degree-`n` binary-form discriminant of `f : R[X]` (`f.natDegree ≤ n`). -/
def binaryFormDiscr {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) : R :=
  (binaryFormSylvester n f).det * (-1 : R) ^ (n * (n - 1) / 2)

lemma binaryFormSylvester_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (f : R[X]) :
    binaryFormSylvester n (f.map φ) = φ.mapMatrix (binaryFormSylvester n f) := by
  unfold binaryFormSylvester
  by_cases hn : n = 0
  · subst hn; ext ⟨i, hi⟩; omega
  · simp only [hn, ↓reduceDIte]
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases hi : i = ⟨2 * n - 2, by omega⟩
    · subst hi
      rw [Matrix.updateRow_self, Matrix.updateRow_self]
      split_ifs <;> simp
    · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi, Polynomial.derivative_map,
        Polynomial.sylvester_map_map, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Unconditional ring-homomorphism functoriality of `binaryFormDiscr n` (valid even when
`φ (f.coeff n) = 0`). -/
theorem binaryFormDiscr_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (f : R[X]) :
    binaryFormDiscr n (f.map φ) = φ (binaryFormDiscr n f) := by
  unfold binaryFormDiscr
  rw [binaryFormSylvester_map, ← RingHom.map_det, map_mul, map_pow, map_neg, map_one]

/-- Coincidence with `Polynomial.discr` whenever `f.natDegree = n`. -/
lemma binaryFormDiscr_eq_discr {R : Type*} [CommRing R] {n : ℕ} {f : R[X]}
    (hdeg : f.natDegree = n) :
    binaryFormDiscr n f = f.discr := by
  subst hdeg
  unfold binaryFormDiscr Polynomial.discr
  have hmat : binaryFormSylvester f.natDegree f = f.sylvesterDeriv := by
    unfold binaryFormSylvester Polynomial.sylvesterDeriv
    split_ifs <;> rfl
  rw [hmat]

private lemma multiset_prod_map_eq_finset_prod {M α : Type*} [CommMonoid M] [DecidableEq α]
    {s : Multiset α} (hs : s.Nodup) (g : α → M) :
    (s.map g).prod = ∏ x ∈ s.toFinset, g x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    obtain ⟨ha_not, ht_nd⟩ := Multiset.nodup_cons.mp hs
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
      Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha_not), ih ht_nd]

private lemma separable_C_mul_iff {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (p : F[X]) :
    (C c * p).Separable ↔ p.Separable := by
  unfold Polynomial.Separable
  rw [Polynomial.derivative_C_mul]
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨a * C c, b * C c, by linear_combination hab⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨C c⁻¹ * a, C c⁻¹ * b, ?_⟩
    have h1 : C c⁻¹ * C c = (1 : F[X]) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
    calc
      (C c⁻¹ * a) * (C c * p) + (C c⁻¹ * b) * (C c * p.derivative)
        = (C c⁻¹ * C c) * (a * p + b * p.derivative) := by ring
      _ = 1 := by rw [h1, hab, one_mul]

/-- Exact scalar homogeneity `binaryFormDiscr n (C c * f) = c ^ (2 * n - 2) * binaryFormDiscr n f`
for every `1 ≤ n`, `c : R`, and `f : R[X]` over any commutative ring `R`. -/
theorem binaryFormDiscr_C_mul {R : Type*} [CommRing R] {n : ℕ} (hn1 : 1 ≤ n)
    (c : R) (f : R[X]) :
    binaryFormDiscr n (C c * f) = c ^ (2 * n - 2) * binaryFormDiscr n f := by
  have hn0 : n ≠ 0 := by omega
  let i_last : Fin (n - 1 + n) := ⟨2 * n - 2, by omega⟩
  let D : Fin (n - 1 + n) → R := fun i => if i = i_last then 1 else c
  have hmat :
      binaryFormSylvester n (C c * f) = Matrix.diagonal D * binaryFormSylvester n f := by
    ext i j
    rw [Matrix.diagonal_mul]
    unfold binaryFormSylvester
    simp only [hn0, ↓reduceDIte]
    by_cases hi : i = i_last
    · subst hi
      simp [D, i_last]
    · simp only [D, hi, ↓reduceIte]
      have hi' : i ≠ ⟨2 * n - 2, by omega⟩ := hi
      rw [Matrix.updateRow_ne hi', Matrix.updateRow_ne hi', Polynomial.derivative_C_mul]
      unfold Polynomial.sylvester
      simp only [Matrix.of_apply]
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Fin.addCases_left]
        split_ifs
        · rw [Polynomial.coeff_C_mul]
        · ring
      | right j₂ =>
        simp only [Fin.addCases_right]
        split_ifs
        · rw [Polynomial.coeff_C_mul]
        · ring
  unfold binaryFormDiscr
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  have hprod_D : (∏ i : Fin (n - 1 + n), D i) = c ^ (2 * n - 2) := by
    rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i_last)]
    have hi_one : D i_last = 1 := by simp [D]
    have her_const : ∀ i ∈ Finset.univ.erase i_last, D i = c := by
      intro i hi
      simp [D, (Finset.mem_erase.mp hi).1]
    have hcard_er : (Finset.univ.erase i_last).card = 2 * n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i_last), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hi_one, one_mul, Finset.prod_congr rfl her_const, Finset.prod_const, hcard_er]
  rw [hprod_D, mul_assoc]

/-- Root-difference product formula for `binaryFormDiscr n f` when `f : K[X]` has exact degree
`n ≥ 1`, is separable, and splits over `L`. -/
lemma binaryFormDiscr_eq_prod_root_diffs {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (hn1 : 1 ≤ n) {f : K[X]} (hdeg : f.natDegree = n) (hsep : f.Separable)
    (hsp : (f.map (algebraMap K L)).Splits) :
    let φ := algebraMap K L
    let R := (f.map φ).roots.toFinset
    φ (binaryFormDiscr n f) =
      (-1 : L) ^ (n * (n - 1) / 2) * (φ (f.coeff n)) ^ (2 * n - 2) *
        ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β) := by
  intro φ R
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have han : f.coeff n ≠ 0 := by
    rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  let f_mon : K[X] := C ((f.coeff n)⁻¹) * f
  have hf_eq : f = C (f.coeff n) * f_mon := by
    dsimp only [f_mon]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ han, Polynomial.C_1, one_mul]
  have hdeg_mon : f_mon.natDegree = n := by
    dsimp only [f_mon]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero han), hdeg]
  have hmon : f_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_mon]
    dsimp only [f_mon]
    rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ han]
  have hsep_mon : f_mon.Separable :=
    (separable_C_mul_iff (inv_ne_zero han) f).mpr hsep
  have hsp_mon : (f_mon.map φ).Splits := by
    dsimp only [f_mon]
    rw [Polynomial.map_mul, Polynomial.map_C]
    exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
  have hroots_eq : (f_mon.map φ).roots.toFinset = R := by
    dsimp only [f_mon, R]
    rw [Polynomial.map_mul, Polynomial.map_C,
      Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero han))]
  have hprod := prod_root_diffs_eq_sign_mul_discr hmon hsep_mon (by rw [hdeg_mon]; exact hn1) hsp_mon
  dsimp only at hprod
  rw [hdeg_mon, hroots_eq] at hprod
  conv_lhs => rw [hf_eq, binaryFormDiscr_C_mul hn1, binaryFormDiscr_eq_discr hdeg_mon]
  rw [map_mul, map_pow]
  calc
    φ (f.coeff n) ^ (2 * n - 2) * φ f_mon.discr
      = (φ (f.coeff n)) ^ (2 * n - 2) *
          ((-1 : L) ^ (n * (n - 1) / 2) * ((-1 : L) ^ (n * (n - 1) / 2) * φ f_mon.discr)) := by
          have hsq : (-1 : L) ^ (n * (n - 1) / 2) * (-1 : L) ^ (n * (n - 1) / 2) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          rw [← mul_assoc ((-1 : L) ^ _), hsq, one_mul]
    _ = (-1 : L) ^ (n * (n - 1) / 2) * (φ (f.coeff n)) ^ (2 * n - 2) *
          ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β) := by
          rw [← hprod]; ring

/-- Over a `CharZero` field `K`, a polynomial `f` of exact degree `n ≥ 2` with
`binaryFormDiscr n f ≠ 0` is separable. -/
lemma separable_of_binaryFormDiscr_ne_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn2 : 2 ≤ n) {f : K[X]} (hdeg : f.natDegree = n)
    (hΔ : binaryFormDiscr n f ≠ 0) :
    f.Separable := by
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have han : f.coeff n ≠ 0 := by
    rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  let f_mon : K[X] := C ((f.coeff n)⁻¹) * f
  have hf_eq : f = C (f.coeff n) * f_mon := by
    dsimp only [f_mon]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ han, Polynomial.C_1, one_mul]
  have hdeg_mon : f_mon.natDegree = n := by
    dsimp only [f_mon]; rw [Polynomial.natDegree_C_mul (inv_ne_zero han), hdeg]
  have hmon : f_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_mon]
    dsimp only [f_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ han]
  have hdiscr_mon_ne : f_mon.discr ≠ 0 := by
    intro h0
    apply hΔ
    rw [hf_eq, binaryFormDiscr_C_mul (by omega), binaryFormDiscr_eq_discr hdeg_mon, h0, mul_zero]
  have hdeg_pos : 0 < f_mon.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hdeg_mon]; omega)
  have hres := Polynomial.resultant_deriv hdeg_pos
  rw [hmon.leadingCoeff, mul_one, hdeg_mon] at hres
  have hderiv_deg : f_mon.derivative.natDegree = n - 1 := by
    apply le_antisymm
    · exact (Polynomial.natDegree_derivative_le f_mon).trans (by rw [hdeg_mon])
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n),
        ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have hlc : f_mon.coeff n = 1 := by rw [← hdeg_mon]; exact hmon.leadingCoeff
      rw [hlc, one_mul]
      exact Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
  have hres_ne : Polynomial.resultant f_mon f_mon.derivative ≠ 0 := by
    change Polynomial.resultant f_mon f_mon.derivative f_mon.natDegree f_mon.derivative.natDegree ≠ 0
    rw [hdeg_mon, hderiv_deg, hres]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdiscr_mon_ne
  have hcop : f_mon.Separable :=
    (Polynomial.isUnit_resultant_iff_isCoprime hmon).mp (IsUnit.mk0 _ hres_ne)
  rw [hf_eq]
  exact (separable_C_mul_iff han f_mon).mpr hcop

private lemma prod_linear_coeff_card {L ι : Type*} [CommRing L]
    (s : Finset ι) (u v : ι → L) :
    (∏ i ∈ s, (C (u i) * X + C (v i) : L[X])).coeff s.card = ∏ i ∈ s, u i ∧
      (∏ i ∈ s, (C (u i) * X + C (v i) : L[X])).natDegree ≤ s.card := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.card_cons, Finset.prod_cons]
    have hdeg_prod :
        ((C (u a) * X + C (v a)) * ∏ i ∈ t, (C (u i) * X + C (v i))).natDegree ≤ t.card + 1 := by
      calc
        ((C (u a) * X + C (v a)) * ∏ i ∈ t, (C (u i) * X + C (v i))).natDegree
          ≤ (C (u a) * X + C (v a)).natDegree +
              (∏ i ∈ t, (C (u i) * X + C (v i))).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + t.card := Nat.add_le_add (natDegree_linear_le_one _ _) ih.2
        _ = t.card + 1 := Nat.add_comm 1 t.card
    refine ⟨?_, hdeg_prod⟩
    have hX_term :
        (C (u a) * X * ∏ i ∈ t, (C (u i) * X + C (v i))).coeff (t.card + 1) =
          u a * ∏ i ∈ t, u i := by
      have hrw :
          C (u a) * X * ∏ i ∈ t, (C (u i) * X + C (v i)) =
            (C (u a) * ∏ i ∈ t, (C (u i) * X + C (v i))) * X := by ring
      rw [hrw, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, ih.1]
    have hvan :
        (C (v a) * ∏ i ∈ t, (C (u i) * X + C (v i))).coeff (t.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (((Polynomial.natDegree_C_mul_le _ _).trans ih.2).trans_lt (Nat.lt_succ_self _))
    rw [add_mul, Polynomial.coeff_add, hX_term, hvan, add_zero]

/-- Open-locus proof of `binaryFormDiscr_act` when `f` has exact degree `n ≥ 2` and nonzero
discriminant, `A.det ≠ 0`, and `(binaryFormAct n A f).coeff n ≠ 0`. -/
private lemma binaryFormDiscr_act_of_open {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn2 : 2 ≤ n) {f : K[X]} (hdeg : f.natDegree = n)
    (hΔ : binaryFormDiscr n f ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} (hdet : A.det ≠ 0)
    (htop_act : (binaryFormAct n A f).coeff n ≠ 0) :
    binaryFormDiscr n (binaryFormAct n A f) =
      A.det ^ (n * (n - 1)) * binaryFormDiscr n f := by
  have hsep : f.Separable := separable_of_binaryFormDiscr_ne_zero hn2 hdeg hΔ
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have han : f.coeff n ≠ 0 := by
    rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  let L := f.SplittingField
  let φ := algebraMap K L
  have hsp : (f.map φ).Splits := Polynomial.SplittingField.splits f
  have hnodup : (f.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  let R : Finset L := (f.map φ).roots.toFinset
  have hdeg_L : (f.map φ).natDegree = n :=
    (f.natDegree_map_eq_of_injective φ.injective).trans hdeg
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_L]
  have hfL_fact : f.map φ = C (φ (f.coeff n)) * ∏ α ∈ R, (C 1 * X + C (-α)) := by
    let f_mon : K[X] := C ((f.coeff n)⁻¹) * f
    have hmon_L : (f_mon.map φ).Monic := by
      have hm : f_mon.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          Polynomial.natDegree_C_mul (inv_ne_zero han), hdeg]
        dsimp only [f_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ han]
      exact hm.map φ
    have hsp_mon : (f_mon.map φ).Splits := by
      dsimp only [f_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
      exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
    have hnodup_mon : (f_mon.map φ).roots.Nodup := by
      dsimp only [f_mon]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero han))]
      exact hnodup
    have hroots_mon : (f_mon.map φ).roots.toFinset = R := by
      dsimp only [f_mon, R]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero han))]
    have h1 := hsp_mon.eq_prod_roots_of_monic hmon_L
    have h2 : ((f_mon.map φ).roots.map fun a => X - C a).prod = ∏ α ∈ R, (X - C α) := by
      rw [← hroots_mon]
      exact multiset_prod_map_eq_finset_prod hnodup_mon _
    rw [h2] at h1
    have hf_eq : f = C (f.coeff n) * f_mon := by
      dsimp only [f_mon]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ han, Polynomial.C_1, one_mul]
    have hmap_eq : f.map φ = (C (f.coeff n) * f_mon).map φ :=
      congrArg (Polynomial.map φ) hf_eq
    rw [hmap_eq, Polynomial.map_mul, Polynomial.map_C, h1]
    congr 1
    refine Finset.prod_congr rfl fun α _ => by simp [sub_eq_add_neg]
  -- Evaluate `(binaryFormAct n A f).map φ` as a product of transformed linear factors
  let u : L → L := fun α => φ (A 0 0) - α * φ (A 0 1)
  let v : L → L := fun α => φ (A 1 0) - α * φ (A 1 1)
  have hact_L :
      (binaryFormAct n A f).map φ =
        C (φ (f.coeff n)) * ∏ α ∈ R, (C (u α) * X + C (v α)) := by
    rw [binaryFormAct_map, hfL_fact, binaryFormAct_C_mul, ← hcard_R,
      binaryFormAct_finset_prod_linear]
    congr 1
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [binaryFormAct_linear]
    simp [u, v, sub_eq_add_neg]
  have htop_L :
      φ ((binaryFormAct n A f).coeff n) = φ (f.coeff n) * ∏ α ∈ R, u α := by
    have hc := congrArg (fun p : L[X] => p.coeff n) hact_L
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
    have hcard_prod := (prod_linear_coeff_card R u v).1
    rw [hcard_R] at hcard_prod
    rwa [hcard_prod] at hc
  have hprod_u_ne : ∏ α ∈ R, u α ≠ 0 := by
    intro h0
    have h1 := (map_ne_zero φ).mpr htop_act
    rw [htop_L, h0, mul_zero] at h1
    exact h1 rfl
  have hu_ne : ∀ α ∈ R, u α ≠ 0 := fun α hα h0 =>
    hprod_u_ne (Finset.prod_eq_zero hα h0)
  let g : L → L := fun α => -(v α) / (u α)
  have hg_diff :
      ∀ {α β : L}, α ∈ R → β ∈ R →
        g α - g β = (φ A.det * (α - β)) / (u α * u β) := by
    intro α β hα hβ
    have hua := hu_ne α hα
    have hub := hu_ne β hβ
    have hdet_L : φ A.det = φ (A 0 0) * φ (A 1 1) - φ (A 0 1) * φ (A 1 0) := by
      rw [Matrix.det_fin_two, map_sub, map_mul, map_mul]
    dsimp only [g]
    rw [div_sub_div _ _ hua hub]
    congr 1
    dsimp only [u, v]
    rw [hdet_L]
    ring
  have hdet_L_ne : φ A.det ≠ 0 := (map_ne_zero φ).mpr hdet
  have hg_injOn : Set.InjOn g R := by
    intro α hα β hβ hgab
    by_contra hne
    have hd := hg_diff hα hβ
    rw [hgab, sub_self] at hd
    have hnum_ne : φ A.det * (α - β) ≠ 0 := mul_ne_zero hdet_L_ne (sub_ne_zero.mpr hne)
    have hden_ne : u α * u β ≠ 0 := mul_ne_zero (hu_ne α hα) (hu_ne β hβ)
    exact div_ne_zero hnum_ne hden_ne hd.symm
  let F' : K[X] := binaryFormAct n A f
  have hF'_deg : F'.natDegree = n :=
    le_antisymm (binaryFormAct_natDegree_le n A f) (Polynomial.le_natDegree_of_ne_zero htop_act)
  have hF'_fact :
      F'.map φ = C (φ (F'.coeff n)) * ∏ β ∈ R.image g, (X - C β) := by
    dsimp only [F']
    rw [hact_L, htop_L,
      Finset.prod_image (fun x hx y hy h => hg_injOn hx hy h)]
    have hterm :
        ∀ α ∈ R, C (u α) * X + C (v α) = C (u α) * (X - C (g α)) := by
      intro α hα
      have hua := hu_ne α hα
      dsimp only [g]
      rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ hua, Polynomial.C_neg]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← mul_assoc]
    congr 1
    rw [Polynomial.C_mul]
    congr 1
    clear hact_L htop_L
    induction R using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.C_mul, ih]
  have hF'_sp : (F'.map φ).Splits := by
    rw [hF'_fact]
    refine Polynomial.Splits.mul (Polynomial.Splits.C _) ?_
    have hrec : ∀ s : Finset L, (∏ β ∈ s, (X - C β : L[X])).Splits := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih =>
        rw [Finset.prod_cons]
        exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C a) ih
    exact hrec (R.image g)
  have hF'_sep : F'.Separable := by
    rw [← Polynomial.separable_map φ, hF'_fact]
    have hsep_prod : (∏ β ∈ R.image g, (X - C β : L[X])).Separable :=
      Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h
    exact (separable_C_mul_iff ((map_ne_zero φ).mpr htop_act) _).mpr hsep_prod
  have hF'_roots : (F'.map φ).roots.toFinset = R.image g := by
    have hF'L_ne : F'.map φ ≠ 0 := Polynomial.map_ne_zero (by
      intro h0; apply htop_act; simp [F', h0])
    ext β
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF'L_ne, Polynomial.IsRoot, hF'_fact,
      Polynomial.eval_mul, Polynomial.eval_C,
      mul_eq_zero, or_iff_right ((map_ne_zero φ).mpr htop_act)]
    have hev : (∏ x ∈ R.image g, (X - C x : L[X])).eval β = ∏ x ∈ R.image g, (β - x) := by
      change Polynomial.evalRingHom β (∏ x ∈ R.image g, (X - C x : L[X])) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun x _ => by
        change (X - C x : L[X]).eval β = β - x; simp
    rw [hev, Finset.prod_eq_zero_iff]
    simp only [sub_eq_zero]
    exact ⟨fun ⟨γ, hγ, hβγ⟩ => hβγ ▸ hγ, fun hβ => ⟨β, hβ, rfl⟩⟩
  have hdiscr_f := binaryFormDiscr_eq_prod_root_diffs (by omega) hdeg hsep hsp
  have hdiscr_F' := binaryFormDiscr_eq_prod_root_diffs (by omega) hF'_deg hF'_sep hF'_sp
  dsimp only at hdiscr_f hdiscr_F'
  rw [hF'_roots] at hdiscr_F'
  -- Compute `∏ β₁ ∈ R.image g, ∏ β₂ ∈ (R.image g).erase β₁, (β₁ - β₂)`
  have hprod_g :
      (∏ β₁ ∈ R.image g, ∏ β₂ ∈ (R.image g).erase β₁, (β₁ - β₂)) =
        (φ A.det) ^ (n * (n - 1)) * ((∏ α ∈ R, u α) ^ (2 * n - 2))⁻¹ *
          ∏ α₁ ∈ R, ∏ α₂ ∈ R.erase α₁, (α₁ - α₂) := by
    rw [Finset.prod_image (fun x hx y hy h => hg_injOn hx hy h)]
    have hinner :
        ∀ α₁ ∈ R,
          (∏ β₂ ∈ (R.image g).erase (g α₁), (g α₁ - β₂)) =
            (φ A.det) ^ (n - 1) * ((u α₁) ^ (n - 1))⁻¹ *
              (∏ α₂ ∈ R.erase α₁, u α₂)⁻¹ *
              ∏ α₂ ∈ R.erase α₁, (α₁ - α₂) := by
      intro α₁ hα₁
      have her : (R.image g).erase (g α₁) = (R.erase α₁).image g := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, x, hx, rfl⟩
          exact ⟨x, ⟨fun h => hne (h ▸ rfl), hx⟩, rfl⟩
        · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
          exact ⟨fun h => hne (hg_injOn hx hα₁ h), x, hx, rfl⟩
      rw [her, Finset.prod_image (fun x hx y hy h =>
        hg_injOn (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) h)]
      have hterm :
          ∀ α₂ ∈ R.erase α₁,
            g α₁ - g α₂ =
              (φ A.det) * (u α₁)⁻¹ * (u α₂)⁻¹ * (α₁ - α₂) := by
        intro α₂ hα₂
        rw [hg_diff hα₁ (Finset.mem_of_mem_erase hα₂), div_eq_mul_inv, mul_inv]
        ring
      have hcard_er : (R.erase α₁).card = n - 1 := by
        rw [Finset.card_erase_of_mem hα₁, hcard_R]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard_er,
        Finset.prod_inv_distrib, inv_pow]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, hcard_R, ← pow_mul, Nat.mul_comm (n - 1) n]
    -- Show `(∏ α₁ ∈ R, ((u α₁)^(n-1))⁻¹) * (∏ α₁ ∈ R, (∏ α₂ ∈ R.erase α₁, u α₂)⁻¹) = ((∏ α ∈ R, u α)^(2n - 2))⁻¹`
    have hu_col :
        (∏ α₁ ∈ R, ∏ α₂ ∈ R.erase α₁, u α₂) = (∏ α ∈ R, u α) ^ (n - 1) := by
      have hper : ∀ α₁ ∈ R, (∏ α₂ ∈ R.erase α₁, u α₂) = (∏ α ∈ R, u α) * (u α₁)⁻¹ := by
        intro α₁ hα₁
        have h1 := (Finset.mul_prod_erase R u hα₁).symm
        rw [h1, mul_comm (u α₁), mul_assoc, mul_inv_cancel₀ (hu_ne α₁ hα₁), mul_one]
      rw [Finset.prod_congr rfl hper, Finset.prod_mul_distrib, Finset.prod_const, hcard_R,
        Finset.prod_inv_distrib]
      have hpow_sub :
          (∏ α ∈ R, u α) ^ n * (∏ α ∈ R, u α)⁻¹ = (∏ α ∈ R, u α) ^ (n - 1) := by
        have hn_eq : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn_eq, pow_succ, mul_assoc, mul_inv_cancel₀ hprod_u_ne, mul_one]
      exact hpow_sub
    have hinv_col :
        (∏ x ∈ R, (u x ^ (n - 1))⁻¹) * (∏ x ∈ R, (∏ α₂ ∈ R.erase x, u α₂)⁻¹) =
          ((∏ α ∈ R, u α) ^ (2 * n - 2))⁻¹ := by
      have hexp2 : (n - 1) + (n - 1) = 2 * n - 2 := by omega
      conv_lhs =>
        rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, Finset.prod_pow, hu_col,
          ← mul_inv, ← pow_add, hexp2]
    rw [mul_assoc ((φ A.det) ^ (n * (n - 1))), hinv_col]
  apply φ.injective
  rw [map_mul, map_pow, hdiscr_F', hprod_g, hdiscr_f]
  change (-1 : L) ^ (n * (n - 1) / 2) * (φ ((binaryFormAct n A f).coeff n)) ^ (2 * n - 2) *
      ((φ A.det) ^ (n * (n - 1)) * ((∏ α ∈ R, u α) ^ (2 * n - 2))⁻¹ *
        ∏ α₁ ∈ R, ∏ α₂ ∈ R.erase α₁, (α₁ - α₂)) = _
  rw [htop_L, mul_pow]
  have hcancel :
      (∏ α ∈ R, u α) ^ (2 * n - 2) * ((∏ α ∈ R, u α) ^ (2 * n - 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hprod_u_ne)
  calc
    (-1 : L) ^ (n * (n - 1) / 2) *
        (φ (f.coeff n) ^ (2 * n - 2) * (∏ α ∈ R, u α) ^ (2 * n - 2)) *
        ((φ A.det) ^ (n * (n - 1)) * ((∏ α ∈ R, u α) ^ (2 * n - 2))⁻¹ *
          ∏ α₁ ∈ R, ∏ α₂ ∈ R.erase α₁, (α₁ - α₂))
      = ((∏ α ∈ R, u α) ^ (2 * n - 2) * ((∏ α ∈ R, u α) ^ (2 * n - 2))⁻¹) *
          (φ A.det ^ (n * (n - 1)) *
            ((-1 : L) ^ (n * (n - 1) / 2) * φ (f.coeff n) ^ (2 * n - 2) *
              ∏ α₁ ∈ R, ∏ α₂ ∈ R.erase α₁, (α₁ - α₂))) := by ring
    _ = φ A.det ^ (n * (n - 1)) *
          ((-1 : L) ^ (n * (n - 1) / 2) * φ (f.coeff n) ^ (2 * n - 2) *
            ∏ α₁ ∈ R, ∏ α₂ ∈ R.erase α₁, (α₁ - α₂)) := by rw [hcancel, one_mul]

/-- Universal `GL₂` / `M₂(K)` covariance of `binaryFormDiscr n`:
for every `2 ≤ n`, every `A : Matrix (Fin 2) (Fin 2) K` (`[Field K] [CharZero K]`), and every
`f : K[X]` with `f.natDegree ≤ n`,
`binaryFormDiscr n (binaryFormAct n A f) = A.det ^ (n * (n - 1)) * binaryFormDiscr n f`. -/
theorem binaryFormDiscr_act {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn2 : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) K)
    {f : K[X]} (hf : f.natDegree ≤ n) :
    binaryFormDiscr n (binaryFormAct n A f) =
      A.det ^ (n * (n - 1)) * binaryFormDiscr n f := by
  -- Step 1: prove for any `g : K[X]` with `g.natDegree = n` and `binaryFormDiscr n g ≠ 0` by
  -- interpolating `A_T = (1 - T) • I₂ + T • A` over `K[T]` between `T = 0` (`I₂`) and `T = 1` (`A`).
  have hstep1 :
      ∀ {g : K[X]}, g.natDegree = n → binaryFormDiscr n g ≠ 0 →
        binaryFormDiscr n (binaryFormAct n A g) =
          A.det ^ (n * (n - 1)) * binaryFormDiscr n g := by
    intro g hg_deg hg_Δ
    have hg_le : g.natDegree ≤ n := hg_deg.le
    have hgn : g.coeff n ≠ 0 := by
      have hg0 : g ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hg_deg; omega
      rw [← hg_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hg0
    let A_T : Matrix (Fin 2) (Fin 2) K[X] :=
      Matrix.of fun i j =>
        (1 - (X : K[X])) * C ((1 : Matrix (Fin 2) (Fin 2) K) i j) +
          (X : K[X]) * C (A i j)
    let g_C : (K[X])[X] := g.map Polynomial.C
    let Q₁ : K[X] := A_T.det
    let Q₂ : K[X] := (binaryFormAct n A_T g_C).coeff n
    let D : K[X] :=
      binaryFormDiscr n (binaryFormAct n A_T g_C) -
        A_T.det ^ (n * (n - 1)) * C (binaryFormDiscr n g)
    have hAT_eval :
        ∀ t : K,
          A_T.map (Polynomial.evalRingHom t) =
            (1 - t) • (1 : Matrix (Fin 2) (Fin 2) K) + t • A := by
      intro t
      ext i j
      change Polynomial.eval t (A_T i j) = _
      simp [A_T, Matrix.smul_apply, smul_eq_mul]
      ring
    have hgC_eval : ∀ t : K, g_C.map (Polynomial.evalRingHom t) = g := by
      intro t
      dsimp only [g_C]
      rw [Polynomial.map_map]
      have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
        ext x; simp
      rw [hcomp, Polynomial.map_id]
    have hQ₁_eval :
        ∀ t : K, Q₁.eval t = ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) K) + t • A).det := by
      intro t
      change Polynomial.evalRingHom t A_T.det = _
      rw [RingHom.map_det]
      change (A_T.map (Polynomial.evalRingHom t)).det = _
      rw [hAT_eval]
    have hQ₂_eval :
        ∀ t : K,
          Q₂.eval t =
            (binaryFormAct n ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) K) + t • A) g).coeff n := by
      intro t
      change Polynomial.evalRingHom t ((binaryFormAct n A_T g_C).coeff n) = _
      rw [← Polynomial.coeff_map, binaryFormAct_map, hAT_eval, hgC_eval]
    have hD_eval :
        ∀ t : K,
          D.eval t =
            binaryFormDiscr n
                (binaryFormAct n ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) K) + t • A) g) -
              ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) K) + t • A).det ^ (n * (n - 1)) *
                binaryFormDiscr n g := by
      intro t
      change Polynomial.evalRingHom t D = _
      dsimp only [D]
      rw [map_sub, ← binaryFormDiscr_map, binaryFormAct_map, hAT_eval, hgC_eval, map_mul,
        map_pow, RingHom.map_det]
      change _ - (A_T.map (Polynomial.evalRingHom t)).det ^ (n * (n - 1)) * _ = _
      rw [hAT_eval]
      simp
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      have h := hQ₁_eval 0
      rw [h0, Polynomial.eval_zero, sub_zero, one_smul, zero_smul, add_zero, Matrix.det_one] at h
      exact one_ne_zero h.symm
    have hQ₂_ne : Q₂ ≠ 0 := by
      intro h0
      have h := hQ₂_eval 0
      rw [h0, Polynomial.eval_zero, sub_zero, one_smul, zero_smul, add_zero,
        binaryFormAct_one hg_le] at h
      exact hgn h.symm
    let bad : Finset K := Q₁.roots.toFinset ∪ Q₂.roots.toFinset
    have hD0 : D = 0 := by
      refine poly_eq_zero_of_forall_nat_eval_zero_outside bad fun m hm => ?_
      have hnot1 : (m : K) ∉ Q₁.roots.toFinset :=
        fun h => hm (Finset.mem_union_left _ h)
      have hnot2 : (m : K) ∉ Q₂.roots.toFinset :=
        fun h => hm (Finset.mem_union_right _ h)
      have hdet_m :
          ((1 - (m : K)) • (1 : Matrix (Fin 2) (Fin 2) K) + (m : K) • A).det ≠ 0 := by
        rw [← hQ₁_eval]
        intro h0
        exact hnot1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₁_ne).mpr h0))
      have htop_m :
          (binaryFormAct n
              ((1 - (m : K)) • (1 : Matrix (Fin 2) (Fin 2) K) + (m : K) • A) g).coeff n ≠ 0 := by
        rw [← hQ₂_eval]
        intro h0
        exact hnot2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₂_ne).mpr h0))
      rw [hD_eval, binaryFormDiscr_act_of_open hn2 hg_deg hg_Δ hdet_m htop_m, sub_self]
    have hD1 := hD_eval 1
    rw [hD0, Polynomial.eval_zero, sub_self, zero_smul, one_smul, zero_add] at hD1
    exact sub_eq_zero.mp hD1.symm
  -- Step 2: interpolate `f_S = (1 - S) * f₀ + S * f` (`f₀ = X ^ n + 1`) between `S = 0` and `S = 1`
  let f₀ : K[X] := X ^ n + C 1
  have hf₀_mon : f₀.Monic :=
    (Polynomial.monic_X_pow n).add_of_left
      (by rw [Polynomial.degree_C one_ne_zero, Polynomial.degree_X_pow]; exact_mod_cast (by omega : 0 < n))
  have hf₀_deg : f₀.natDegree = n := by
    dsimp only [f₀]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow n
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hf₀_sep : f₀.Separable :=
    TruthMines.HyperellipticEffectiveShafarevich.separable_X_pow_add_C (by omega) one_ne_zero
  have hf₀_Δ : binaryFormDiscr n f₀ ≠ 0 := by
    let L₀ := f₀.SplittingField
    let φ₀ := algebraMap K L₀
    have hsp₀ : (f₀.map φ₀).Splits := Polynomial.SplittingField.splits f₀
    have hprod₀ := binaryFormDiscr_eq_prod_root_diffs (L := L₀) (by omega) hf₀_deg hf₀_sep hsp₀
    dsimp only at hprod₀
    have hlc₀ : f₀.coeff n = 1 := by rw [← hf₀_deg]; exact hf₀_mon.leadingCoeff
    rw [hlc₀, map_one, one_pow, mul_one] at hprod₀
    intro h0
    rw [h0, map_zero] at hprod₀
    have hmul0 := hprod₀.symm
    rcases mul_eq_zero.mp hmul0 with hsign | hprod_z
    · exact pow_ne_zero _ (by norm_num) hsign
    · rcases Finset.prod_eq_zero_iff.mp hprod_z with ⟨α, _, hinner0⟩
      rcases Finset.prod_eq_zero_iff.mp hinner0 with ⟨β, hβ_er, hsub0⟩
      exact (Finset.mem_erase.mp hβ_er).1 (sub_eq_zero.mp hsub0).symm
  let f_S : (K[X])[X] :=
    C (1 - (X : K[X])) * f₀.map Polynomial.C + C (X : K[X]) * f.map Polynomial.C
  let A_C : Matrix (Fin 2) (Fin 2) K[X] := A.map Polynomial.C
  let R₁_top : K[X] := f_S.coeff n
  let R₂_disc : K[X] := binaryFormDiscr n f_S
  let E : K[X] :=
    binaryFormDiscr n (binaryFormAct n A_C f_S) -
      C (A.det ^ (n * (n - 1))) * binaryFormDiscr n f_S
  have hfS_eval :
      ∀ s : K, f_S.map (Polynomial.evalRingHom s) = C (1 - s) * f₀ + C s * f := by
    intro s
    dsimp only [f_S]
    have hcomp : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id K := by
      ext x; simp
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hcomp]
  have hAC_eval : ∀ s : K, A_C.map (Polynomial.evalRingHom s) = A := by
    intro s; ext i j; simp [A_C]
  have hR₁_eval : ∀ s : K, R₁_top.eval s = (C (1 - s) * f₀ + C s * f).coeff n := by
    intro s
    change Polynomial.evalRingHom s (f_S.coeff n) = _
    rw [← Polynomial.coeff_map, hfS_eval]
  have hR₂_eval : ∀ s : K, R₂_disc.eval s = binaryFormDiscr n (C (1 - s) * f₀ + C s * f) := by
    intro s
    change Polynomial.evalRingHom s (binaryFormDiscr n f_S) = _
    rw [← binaryFormDiscr_map, hfS_eval]
  have hE_eval :
      ∀ s : K,
        E.eval s =
          binaryFormDiscr n (binaryFormAct n A (C (1 - s) * f₀ + C s * f)) -
            A.det ^ (n * (n - 1)) * binaryFormDiscr n (C (1 - s) * f₀ + C s * f) := by
    intro s
    change Polynomial.evalRingHom s E = _
    dsimp only [E]
    rw [map_sub, ← binaryFormDiscr_map, binaryFormAct_map, hAC_eval, hfS_eval, map_mul,
      ← binaryFormDiscr_map, hfS_eval]
    simp
  have hR₁_ne : R₁_top ≠ 0 := by
    intro h0
    have h := hR₁_eval 0
    have hlc₀ : f₀.coeff n = 1 := by rw [← hf₀_deg]; exact hf₀_mon.leadingCoeff
    rw [h0, Polynomial.eval_zero, sub_zero, Polynomial.C_1, one_mul, Polynomial.C_0, zero_mul,
      add_zero, hlc₀] at h
    exact one_ne_zero h.symm
  have hR₂_ne : R₂_disc ≠ 0 := by
    intro h0
    have h := hR₂_eval 0
    rw [h0, Polynomial.eval_zero, sub_zero, Polynomial.C_1, one_mul, Polynomial.C_0, zero_mul,
      add_zero] at h
    exact hf₀_Δ h.symm
  let bad_S : Finset K := R₁_top.roots.toFinset ∪ R₂_disc.roots.toFinset
  have hE0 : E = 0 := by
    refine poly_eq_zero_of_forall_nat_eval_zero_outside bad_S fun m hm => ?_
    have hnot1 : (m : K) ∉ R₁_top.roots.toFinset := fun h => hm (Finset.mem_union_left _ h)
    have hnot2 : (m : K) ∉ R₂_disc.roots.toFinset := fun h => hm (Finset.mem_union_right _ h)
    let g_m : K[X] := C (1 - (m : K)) * f₀ + C (m : K) * f
    have hgm_le : g_m.natDegree ≤ n := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hf₀_deg.le
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hf
    have hgm_top : g_m.coeff n ≠ 0 := by
      change (C (1 - (m : K)) * f₀ + C (m : K) * f).coeff n ≠ 0
      rw [← hR₁_eval]
      intro h0
      exact hnot1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR₁_ne).mpr h0))
    have hgm_deg : g_m.natDegree = n :=
      le_antisymm hgm_le (Polynomial.le_natDegree_of_ne_zero hgm_top)
    have hgm_Δ : binaryFormDiscr n g_m ≠ 0 := by
      dsimp only [g_m]
      rw [← hR₂_eval]
      intro h0
      exact hnot2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR₂_ne).mpr h0))
    rw [hE_eval, hstep1 hgm_deg hgm_Δ, sub_self]
  have hE1 := hE_eval 1
  rw [hE0, Polynomial.eval_zero, sub_self, Polynomial.C_0, zero_mul, Polynomial.C_1, one_mul,
    zero_add] at hE1
  exact sub_eq_zero.mp hE1.symm

/-! ## Section 3: General-Genus Hyperelliptic Curves, Dyadic Lockhart Integrality & Minimal Discriminants -/

/-- General hyperelliptic Weierstrass equation `Y² + Q(X) Y = P(X)` of genus `g ≥ 1` over a field `K`
(`deg P ≤ 2g + 2`, `deg Q ≤ g + 1`, with separable degree-`(2g + 2)` completed binary form
`4 P + Q²`), covering **all** hyperelliptic curves of genus `g` over `K` whether or not they admit
a `K`-rational Weierstrass point (Lockhart, *Trans. Amer. Math. Soc.* **342**, 1994; von Känel,
*J. Théor. Nombres Bordeaux* **26**, 2014, Section 2). -/
structure GeneralHyperellipticCurve (K : Type*) [Field K] (g : ℕ) where
  hg : 1 ≤ g
  P : K[X]
  Q : K[X]
  natDegree_P_le : P.natDegree ≤ 2 * g + 2
  natDegree_Q_le : Q.natDegree ≤ g + 1
  discr_completed_ne_zero :
    binaryFormDiscr (2 * g + 2) (C 4 * P + Q ^ 2) ≠ 0

@[ext]
lemma GeneralHyperellipticCurve.ext {K : Type*} [Field K] {g : ℕ}
    {W₁ W₂ : GeneralHyperellipticCurve K g} (hP : W₁.P = W₂.P) (hQ : W₁.Q = W₂.Q) :
    W₁ = W₂ := by
  cases W₁; cases W₂; cases hP; cases hQ; rfl

namespace GeneralHyperellipticCurve

section Algebraic

variable {K : Type*} [Field K] {g : ℕ}

/-- Completed degree-`(2g + 2)` binary form `4 P(X) + Q(X)²` of `(2 Y + Q(X))² = 4 P(X) + Q(X)²`. -/
def completedBinaryForm (W : GeneralHyperellipticCurve K g) : K[X] :=
  C 4 * W.P + W.Q ^ 2

lemma completedBinaryForm_natDegree_le (W : GeneralHyperellipticCurve K g) :
    W.completedBinaryForm.natDegree ≤ 2 * g + 2 := by
  unfold completedBinaryForm
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans W.natDegree_P_le
  · calc
      (W.Q ^ 2).natDegree ≤ 2 * W.Q.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * (g + 1) := Nat.mul_le_mul_left 2 W.natDegree_Q_le
      _ = 2 * g + 2 := by ring

lemma completedBinaryForm_ne_zero [CharZero K] (W : GeneralHyperellipticCurve K g) :
    W.completedBinaryForm ≠ 0 := by
  intro h0
  unfold completedBinaryForm at h0
  apply W.discr_completed_ne_zero
  have hmul : C (0 : K) * (0 : K[X]) = C 4 * W.P + W.Q ^ 2 := by simp [h0]
  rw [← hmul, binaryFormDiscr_C_mul (by have := W.hg; omega),
    zero_pow (by have := W.hg; omega), zero_mul]

/-- Lockhart hyperelliptic discriminant `Δ(W) = 2^{-(4g + 4)} * Δ_{2g+2}(4 P + Q²)`
(Lockhart, *Trans. Amer. Math. Soc.* **342**, 1994, Def. 1.6; von Känel, 2014, Eq. (2.2)). -/
def Δ (W : GeneralHyperellipticCurve K g) : K :=
  ((2 : K)⁻¹) ^ (4 * g + 4) * binaryFormDiscr (2 * g + 2) W.completedBinaryForm

lemma Δ_ne_zero [CharZero K] (W : GeneralHyperellipticCurve K g) : W.Δ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (inv_ne_zero two_ne_zero)) W.discr_completed_ne_zero

end Algebraic

end GeneralHyperellipticCurve

/-- Full Weierstrass isomorphism group `GL₂(K) ⋉ (Kˣ × K[X]_{≤ g+1})` of general genus-`g`
hyperelliptic equations over `K` (Lockhart 1994, Def. 1.5; von Känel 2014, Section 2, p. 513). -/
structure GeneralHyperellipticChange (K : Type*) [Field K] (g : ℕ) where
  A : Matrix.GeneralLinearGroup (Fin 2) K
  μ : Kˣ
  H : K[X]
  natDegree_H_le : H.natDegree ≤ g + 1

@[ext]
lemma GeneralHyperellipticChange.ext {K : Type*} [Field K] {g : ℕ}
    {c₁ c₂ : GeneralHyperellipticChange K g}
    (hA : c₁.A = c₂.A) (hμ : c₁.μ = c₂.μ) (hH : c₁.H = c₂.H) :
    c₁ = c₂ := by
  cases c₁; cases c₂; cases hA; cases hμ; cases hH; rfl

namespace GeneralHyperellipticChange

section GroupOps

variable {K : Type*} [Field K] {g : ℕ}

instance : One (GeneralHyperellipticChange K g) where
  one := ⟨1, 1, 0, by simp⟩

instance : Mul (GeneralHyperellipticChange K g) where
  mul c₁ c₂ :=
    { A := c₁.A * c₂.A
      μ := c₁.μ * c₂.μ
      H := C ((c₂.μ : K)⁻¹) * c₁.H + binaryFormAct (g + 1) c₁.A.1 c₂.H
      natDegree_H_le := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans c₁.natDegree_H_le
        · exact binaryFormAct_natDegree_le _ _ _ }

instance : Inv (GeneralHyperellipticChange K g) where
  inv c :=
    { A := c.A⁻¹
      μ := c.μ⁻¹
      H := -(C (c.μ : K) * binaryFormAct (g + 1) (c.A⁻¹).1 c.H)
      natDegree_H_le := by
        rw [Polynomial.natDegree_neg]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (binaryFormAct_natDegree_le _ _ _) }

@[simp] lemma one_A : (1 : GeneralHyperellipticChange K g).A = 1 := rfl
@[simp] lemma one_μ : (1 : GeneralHyperellipticChange K g).μ = 1 := rfl
@[simp] lemma one_H : (1 : GeneralHyperellipticChange K g).H = 0 := rfl

@[simp] lemma mul_A (c₁ c₂ : GeneralHyperellipticChange K g) : (c₁ * c₂).A = c₁.A * c₂.A := rfl
@[simp] lemma mul_μ (c₁ c₂ : GeneralHyperellipticChange K g) : (c₁ * c₂).μ = c₁.μ * c₂.μ := rfl
@[simp] lemma mul_H (c₁ c₂ : GeneralHyperellipticChange K g) :
    (c₁ * c₂).H = C ((c₂.μ : K)⁻¹) * c₁.H + binaryFormAct (g + 1) c₁.A.1 c₂.H := rfl

@[simp] lemma inv_A (c : GeneralHyperellipticChange K g) : c⁻¹.A = c.A⁻¹ := rfl
@[simp] lemma inv_μ (c : GeneralHyperellipticChange K g) : c⁻¹.μ = c.μ⁻¹ := rfl
@[simp] lemma inv_H (c : GeneralHyperellipticChange K g) :
    c⁻¹.H = -(C (c.μ : K) * binaryFormAct (g + 1) (c.A⁻¹).1 c.H) := rfl

instance : Group (GeneralHyperellipticChange K g) where
  mul_assoc c₁ c₂ c₃ := by
    ext1
    · exact mul_assoc _ _ _
    · exact mul_assoc _ _ _
    · simp only [mul_H, mul_A, mul_μ, Units.val_mul, mul_inv_rev]
      rw [binaryFormAct_add, binaryFormAct_C_mul,
        binaryFormAct_mul c₁.A.1 c₂.A.1 c₃.natDegree_H_le, Polynomial.C_mul]
      ring
  one_mul c := by
    ext1
    · exact one_mul _
    · exact one_mul _
    · simp [binaryFormAct_one c.natDegree_H_le]
  mul_one c := by
    ext1
    · exact mul_one _
    · exact mul_one _
    · simp
  inv_mul_cancel c := by
    ext1
    · exact inv_mul_cancel _
    · exact inv_mul_cancel _
    · simp only [mul_H, inv_H, inv_A, one_H]
      have hC : C ((c.μ : K)⁻¹) * C (c.μ : K) = (1 : K[X]) := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ c.μ.ne_zero, Polynomial.C_1]
      calc
        C ((c.μ : K)⁻¹) * (-(C (c.μ : K) * binaryFormAct (g + 1) (c.A⁻¹).1 c.H)) +
            binaryFormAct (g + 1) (c.A⁻¹).1 c.H
          = -((C ((c.μ : K)⁻¹) * C (c.μ : K)) * binaryFormAct (g + 1) (c.A⁻¹).1 c.H) +
              binaryFormAct (g + 1) (c.A⁻¹).1 c.H := by ring
        _ = 0 := by rw [hC, one_mul, neg_add_cancel]

/-- Transformed linear coefficient `Q'` of `chg • W`. -/
def smulQ (chg : GeneralHyperellipticChange K g) (W : GeneralHyperellipticCurve K g) : K[X] :=
  C (chg.μ : K) * (binaryFormAct (g + 1) chg.A.1 W.Q + C 2 * chg.H)

/-- Transformed RHS polynomial `P'` of `chg • W`. -/
def smulP (chg : GeneralHyperellipticChange K g) (W : GeneralHyperellipticCurve K g) : K[X] :=
  C ((chg.μ : K) ^ 2) *
    (binaryFormAct (2 * g + 2) chg.A.1 W.P -
      binaryFormAct (g + 1) chg.A.1 W.Q * chg.H - chg.H ^ 2)

lemma smulQ_natDegree_le (chg : GeneralHyperellipticChange K g)
    (W : GeneralHyperellipticCurve K g) :
    (chg.smulQ W).natDegree ≤ g + 1 := by
  unfold smulQ
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact binaryFormAct_natDegree_le _ _ _
  · exact (Polynomial.natDegree_C_mul_le _ _).trans chg.natDegree_H_le

lemma smulP_natDegree_le (chg : GeneralHyperellipticChange K g)
    (W : GeneralHyperellipticCurve K g) :
    (chg.smulP W).natDegree ≤ 2 * g + 2 := by
  unfold smulP
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hQA_H :
      (binaryFormAct (g + 1) chg.A.1 W.Q * chg.H).natDegree ≤ 2 * g + 2 := by
    calc
      (binaryFormAct (g + 1) chg.A.1 W.Q * chg.H).natDegree
        ≤ (binaryFormAct (g + 1) chg.A.1 W.Q).natDegree + chg.H.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (g + 1) + (g + 1) := Nat.add_le_add (binaryFormAct_natDegree_le _ _ _) chg.natDegree_H_le
      _ = 2 * g + 2 := by ring
  have hH2 : (chg.H ^ 2).natDegree ≤ 2 * g + 2 := by
    calc
      (chg.H ^ 2).natDegree ≤ 2 * chg.H.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * (g + 1) := Nat.mul_le_mul_left 2 chg.natDegree_H_le
      _ = 2 * g + 2 := by ring
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hH2)
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (binaryFormAct_natDegree_le _ _ _) hQA_H)

lemma four_mul_smulP_add_smulQ_sq (chg : GeneralHyperellipticChange K g)
    (W : GeneralHyperellipticCurve K g) :
    C 4 * chg.smulP W + (chg.smulQ W) ^ 2 =
      C ((chg.μ : K) ^ 2) * binaryFormAct (2 * g + 2) chg.A.1 W.completedBinaryForm := by
  unfold smulP smulQ GeneralHyperellipticCurve.completedBinaryForm
  have hQ2 :
      (binaryFormAct (g + 1) chg.A.1 W.Q) ^ 2 =
        binaryFormAct (2 * g + 2) chg.A.1 (W.Q ^ 2) := by
    have h2 : 2 * (g + 1) = 2 * g + 2 := by ring
    rw [← h2, binaryFormAct_pow chg.A.1 W.natDegree_Q_le 2]
  rw [binaryFormAct_add, binaryFormAct_C_mul, ← hQ2]
  have hC2_sq : (C (2 : K) : K[X]) ^ 2 = C (4 : K) := by
    rw [sq, ← Polynomial.C_mul]; norm_num
  have hC2_2 : (2 : K[X]) * C (2 : K) = C (4 : K) := by
    have h2 : (2 : K[X]) = C (2 : K) := by norm_cast
    rw [h2, ← Polynomial.C_mul]; norm_num
  have hU_sq : (C (chg.μ : K) : K[X]) ^ 2 = C ((chg.μ : K) ^ 2) := by
    rw [sq, ← Polynomial.C_mul, ← sq]
  set P_A := binaryFormAct (2 * g + 2) chg.A.1 W.P
  set Q_A := binaryFormAct (g + 1) chg.A.1 W.Q
  calc
    C 4 * (C ((chg.μ : K) ^ 2) * (P_A - Q_A * chg.H - chg.H ^ 2)) +
        (C (chg.μ : K) * (Q_A + C 2 * chg.H)) ^ 2
      = C ((chg.μ : K) ^ 2) * (C 4 * P_A - C 4 * Q_A * chg.H - C 4 * chg.H ^ 2) +
          (C (chg.μ : K)) ^ 2 *
            (Q_A ^ 2 + (2 * C 2) * Q_A * chg.H + (C 2) ^ 2 * chg.H ^ 2) := by
        rw [mul_pow]; ring
    _ = C ((chg.μ : K) ^ 2) * (C 4 * P_A + Q_A ^ 2) := by
        rw [hU_sq, hC2_sq, hC2_2]; ring

end GroupOps

section Action

variable {K : Type*} [Field K] [CharZero K] {g : ℕ}

/-- Action of `GeneralHyperellipticChange K g` on `GeneralHyperellipticCurve K g`. -/
def smulCurve (chg : GeneralHyperellipticChange K g) (W : GeneralHyperellipticCurve K g) :
    GeneralHyperellipticCurve K g where
  hg := W.hg
  P := chg.smulP W
  Q := chg.smulQ W
  natDegree_P_le := chg.smulP_natDegree_le W
  natDegree_Q_le := chg.smulQ_natDegree_le W
  discr_completed_ne_zero := by
    rw [chg.four_mul_smulP_add_smulQ_sq W,
      binaryFormDiscr_C_mul (by have := W.hg; omega),
      binaryFormDiscr_act (by have := W.hg; omega) chg.A.1 W.completedBinaryForm_natDegree_le]
    have hdet_ne : chg.A.1.det ≠ 0 := by
      have h : IsUnit chg.A.1.det := Matrix.isUnit_iff_isUnit_det _ |>.mp chg.A.isUnit
      exact h.ne_zero
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 chg.μ.ne_zero))
      (mul_ne_zero (pow_ne_zero _ hdet_ne) W.discr_completed_ne_zero)

instance : SMul (GeneralHyperellipticChange K g) (GeneralHyperellipticCurve K g) :=
  ⟨smulCurve⟩

@[simp]
lemma smul_P (chg : GeneralHyperellipticChange K g) (W : GeneralHyperellipticCurve K g) :
    (chg • W).P = chg.smulP W := rfl

@[simp]
lemma smul_Q (chg : GeneralHyperellipticChange K g) (W : GeneralHyperellipticCurve K g) :
    (chg • W).Q = chg.smulQ W := rfl

@[simp]
lemma smul_completedBinaryForm (chg : GeneralHyperellipticChange K g)
    (W : GeneralHyperellipticCurve K g) :
    (chg • W).completedBinaryForm =
      C ((chg.μ : K) ^ 2) * binaryFormAct (2 * g + 2) chg.A.1 W.completedBinaryForm :=
  chg.four_mul_smulP_add_smulQ_sq W

instance : MulAction (GeneralHyperellipticChange K g) (GeneralHyperellipticCurve K g) where
  one_smul W := by
    have hQ : (1 : GeneralHyperellipticChange K g).smulQ W = W.Q := by
      simp [smulQ, Units.val_one, binaryFormAct_one W.natDegree_Q_le]
    have hF :
        C 4 * (1 : GeneralHyperellipticChange K g).smulP W +
            ((1 : GeneralHyperellipticChange K g).smulQ W) ^ 2 =
          C 4 * W.P + W.Q ^ 2 := by
      rw [four_mul_smulP_add_smulQ_sq]
      have h1 : (1 : GeneralHyperellipticChange K g).A.1 = (1 : Matrix (Fin 2) (Fin 2) K) := rfl
      rw [h1, binaryFormAct_one W.completedBinaryForm_natDegree_le]
      simp [GeneralHyperellipticCurve.completedBinaryForm]
    rw [hQ] at hF
    have h4P : C (4 : K) * (1 : GeneralHyperellipticChange K g).smulP W = C 4 * W.P :=
      add_right_cancel hF
    ext1
    · have hquarter : C (1 / 4 : K) * C (4 : K) = (1 : K[X]) := by
        rw [← Polynomial.C_mul]; norm_num
      calc
        (1 : GeneralHyperellipticChange K g).smulP W
          = (C (1 / 4 : K) * C 4) * (1 : GeneralHyperellipticChange K g).smulP W := by
              rw [hquarter, one_mul]
        _ = C (1 / 4 : K) * (C 4 * W.P) := by rw [mul_assoc, h4P]
        _ = W.P := by rw [← mul_assoc, hquarter, one_mul]
    · exact hQ
  mul_smul c₁ c₂ W := by
    have hQ : (c₁ * c₂).smulQ W = c₁.smulQ (c₂ • W) := by
      simp only [smulQ, smul_Q, mul_A, mul_μ, mul_H, Units.val_mul]
      have hact_Q :
          binaryFormAct (g + 1) c₁.A.1
              (C (c₂.μ : K) * (binaryFormAct (g + 1) c₂.A.1 W.Q + C 2 * c₂.H)) =
            C (c₂.μ : K) * (binaryFormAct (g + 1) (c₁.A.1 * c₂.A.1) W.Q +
              C 2 * binaryFormAct (g + 1) c₁.A.1 c₂.H) := by
        rw [binaryFormAct_C_mul, binaryFormAct_add, binaryFormAct_C_mul,
          binaryFormAct_mul c₁.A.1 c₂.A.1 W.natDegree_Q_le]
      rw [hact_Q]
      have hC : C (c₂.μ : K) * C ((c₂.μ : K)⁻¹) = (1 : K[X]) := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ c₂.μ.ne_zero, Polynomial.C_1]
      rw [Polynomial.C_mul]
      calc
        (C (c₁.μ : K) * C (c₂.μ : K)) *
            (binaryFormAct (g + 1) (c₁.A.1 * c₂.A.1) W.Q +
              C 2 * (C ((c₂.μ : K)⁻¹) * c₁.H + binaryFormAct (g + 1) c₁.A.1 c₂.H))
          = C (c₁.μ : K) *
              (C (c₂.μ : K) *
                (binaryFormAct (g + 1) (c₁.A.1 * c₂.A.1) W.Q +
                  C 2 * binaryFormAct (g + 1) c₁.A.1 c₂.H) +
                C 2 * ((C (c₂.μ : K) * C ((c₂.μ : K)⁻¹)) * c₁.H)) := by ring
        _ = C (c₁.μ : K) *
              (C (c₂.μ : K) *
                (binaryFormAct (g + 1) (c₁.A.1 * c₂.A.1) W.Q +
                  C 2 * binaryFormAct (g + 1) c₁.A.1 c₂.H) +
                C 2 * c₁.H) := by rw [hC, one_mul]
    have hcomp :
        ((c₁ * c₂) • W).completedBinaryForm = (c₁ • (c₂ • W)).completedBinaryForm := by
      rw [smul_completedBinaryForm, smul_completedBinaryForm, smul_completedBinaryForm,
        binaryFormAct_C_mul]
      simp only [mul_A, mul_μ, Units.val_mul, mul_pow, Polynomial.C_mul]
      rw [binaryFormAct_mul c₁.A.1 c₂.A.1 W.completedBinaryForm_natDegree_le]
      ring
    ext1
    · have hquarter : C (1 / 4 : K) * C (4 : K) = (1 : K[X]) := by
        rw [← Polynomial.C_mul]; norm_num
      have h1 :
          ((c₁ * c₂) • W).P =
            C (1 / 4 : K) * (((c₁ * c₂) • W).completedBinaryForm - ((c₁ * c₂) • W).Q ^ 2) := by
        unfold GeneralHyperellipticCurve.completedBinaryForm
        calc
          ((c₁ * c₂) • W).P = (C (1 / 4 : K) * C 4) * ((c₁ * c₂) • W).P := by
            rw [hquarter, one_mul]
          _ = C (1 / 4 : K) * (C 4 * ((c₁ * c₂) • W).P + ((c₁ * c₂) • W).Q ^ 2 -
                ((c₁ * c₂) • W).Q ^ 2) := by ring
      have h2 :
          (c₁ • (c₂ • W)).P =
            C (1 / 4 : K) * ((c₁ • (c₂ • W)).completedBinaryForm - (c₁ • (c₂ • W)).Q ^ 2) := by
        unfold GeneralHyperellipticCurve.completedBinaryForm
        calc
          (c₁ • (c₂ • W)).P = (C (1 / 4 : K) * C 4) * (c₁ • (c₂ • W)).P := by
            rw [hquarter, one_mul]
          _ = C (1 / 4 : K) * (C 4 * (c₁ • (c₂ • W)).P + (c₁ • (c₂ • W)).Q ^ 2 -
                (c₁ • (c₂ • W)).Q ^ 2) := by ring
      rw [h1, h2, hcomp, smul_Q, smul_Q, hQ]
    · simpa only [smul_Q] using hQ

@[simp]
lemma smul_Δ (chg : GeneralHyperellipticChange K g) (W : GeneralHyperellipticCurve K g) :
    (chg • W).Δ =
      (chg.μ : K) ^ (4 * (2 * g + 1)) *
        chg.A.1.det ^ ((2 * g + 2) * (2 * g + 1)) * W.Δ := by
  unfold GeneralHyperellipticCurve.Δ
  rw [smul_completedBinaryForm,
    binaryFormDiscr_C_mul (by have := W.hg; omega),
    binaryFormDiscr_act (by have := W.hg; omega) chg.A.1 W.completedBinaryForm_natDegree_le]
  have hsub : 2 * (2 * g + 2) - 2 = 2 * (2 * g + 1) := by omega
  have hdet_exp : (2 * g + 2) * (2 * g + 2 - 1) = (2 * g + 2) * (2 * g + 1) :=
    congrArg ((2 * g + 2) * ·) (by omega)
  have hexp : 2 * (2 * (2 * g + 1)) = 4 * (2 * g + 1) := by ring
  rw [hsub, hdet_exp, ← pow_mul, hexp]
  ring

end Action

end GeneralHyperellipticChange

/-! ## Section 4: Local/Global Integrality, Dyadic Lockhart Integrality, `logMinDiscr` & Pointless Witness -/

/-- Strict ultrametric equality for `FinitePlace`: if `v y < v x`, then `v (x - y) = v x`. -/
lemma finitePlace_sub_eq_left_of_lt {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {x y : L} (hlt : v y < v x) :
    v (x - y) = v x := by
  apply le_antisymm
  · calc
      v (x - y) = v (x + (-y)) := by rw [sub_eq_add_neg]
      _ ≤ max (v x) (v (-y)) := FinitePlace.add_le v x (-y)
      _ = max (v x) (v y) := by rw [map_neg_eq_map]
      _ = v x := max_eq_left hlt.le
  · by_contra hgt
    push Not at hgt
    have hx_le : v x ≤ max (v (x - y)) (v y) := by
      have hEq : x = (x - y) + y := (sub_add_cancel x y).symm
      conv_lhs => rw [hEq]
      exact FinitePlace.add_le v (x - y) y
    have hmax_lt : max (v (x - y)) (v y) < v x := max_lt hgt hlt
    linarith

/-- Linear-factor ultrametric Gauss inequality: multiplying `q : L[X]` by `X - C a` scales
`sup_{j ≤ deg} v (coeff j)` by at least `max 1 (v a)` (in fact with equality). -/
lemma max_one_mul_coeff_le_X_sub_C_mul {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (a : L) (q : L[X]) {B : ℝ}
    (hB : ∀ j : ℕ, v ((X - C a) * q |>.coeff j) ≤ B) :
    ∀ j : ℕ, max 1 (v a) * v (q.coeff j) ≤ B := by
  have hB_nn : 0 ≤ B := (apply_nonneg v _).trans (hB 0)
  by_cases hq0 : q = 0
  · intro j; rw [hq0, Polynomial.coeff_zero, map_zero, mul_zero]; exact hB_nn
  -- Let `S = Finset.range (q.natDegree + 1)` and `M = S.sup' _ (fun j => v (q.coeff j))`
  let S : Finset ℕ := Finset.range (q.natDegree + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let M : ℝ := S.sup' hS_ne fun j => v (q.coeff j)
  have hM_ge : ∀ j : ℕ, v (q.coeff j) ≤ M := by
    intro j
    by_cases hj : j ≤ q.natDegree
    · exact Finset.le_sup' (fun k => v (q.coeff k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    · push Not at hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]
      exact (apply_nonneg v _).trans
        (Finset.le_sup' (fun k => v (q.coeff k)) (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hM_pos : 0 < M := by
    have hlc_ne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    exact (FinitePlace.pos_iff.mpr hlc_ne).trans_le (hM_ge q.natDegree)
  let T : Finset ℕ := S.filter fun j => v (q.coeff j) = M
  have hT_ne : T.Nonempty := by
    obtain ⟨j₀, hj₀S, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun j => v (q.coeff j))
    exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀S, hj₀_eq.symm⟩⟩
  have hM_bound : max 1 (v a) * M ≤ B := by
    by_cases hva : v a ≤ 1
    · rw [max_eq_left hva, one_mul]
      let k : ℕ := T.max' hT_ne
      have hk_T : k ∈ T := Finset.max'_mem T hT_ne
      have hk_eq : v (q.coeff k) = M := (Finset.mem_filter.mp hk_T).2
      have hk1_lt : v (q.coeff (k + 1)) < M := by
        refine lt_of_le_of_ne (hM_ge (k + 1)) fun hEq => ?_
        by_cases hle_deg : k + 1 ≤ q.natDegree
        · have hmem : k + 1 ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_deg), hEq⟩
          have hle_max : k + 1 ≤ k := Finset.le_max' T (k + 1) hmem
          omega
        · push Not at hle_deg
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hle_deg, map_zero] at hEq
          linarith
      have haq_lt : v (a * q.coeff (k + 1)) < v (q.coeff k) := by
        rw [map_mul, hk_eq]
        calc
          v a * v (q.coeff (k + 1)) ≤ 1 * v (q.coeff (k + 1)) :=
            mul_le_mul_of_nonneg_right hva (apply_nonneg v _)
          _ = v (q.coeff (k + 1)) := one_mul _
          _ < M := hk1_lt
      have hcoeff_k1 : ((X - C a) * q).coeff (k + 1) = q.coeff k - a * q.coeff (k + 1) := by
        rw [sub_mul, Polynomial.coeff_sub, mul_comm X q, Polynomial.coeff_mul_X,
          Polynomial.coeff_C_mul]
      have hv_eq : v (((X - C a) * q).coeff (k + 1)) = M := by
        rw [hcoeff_k1, finitePlace_sub_eq_left_of_lt v haq_lt, hk_eq]
      rw [← hv_eq]
      exact hB (k + 1)
    · push Not at hva
      rw [max_eq_right hva.le]
      let k : ℕ := T.min' hT_ne
      have hk_T : k ∈ T := Finset.min'_mem T hT_ne
      have hk_eq : v (q.coeff k) = M := (Finset.mem_filter.mp hk_T).2
      have hcoeff_k :
          ((X - C a) * q).coeff k =
            (if k = 0 then 0 else q.coeff (k - 1)) - a * q.coeff k := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        congr 1
        cases k with
        | zero => simp
        | succ r =>
          rw [mul_comm X q, Polynomial.coeff_mul_X]
          simp
      have hprev_le : v (if k = 0 then (0 : L) else q.coeff (k - 1)) ≤ M := by
        split_ifs
        · rw [map_zero]; exact hM_pos.le
        · exact hM_ge (k - 1)
      have hprev_lt : v (if k = 0 then (0 : L) else q.coeff (k - 1)) < v (a * q.coeff k) := by
        rw [map_mul, hk_eq]
        calc
          v (if k = 0 then (0 : L) else q.coeff (k - 1)) ≤ M := hprev_le
          _ = 1 * M := (one_mul M).symm
          _ < v a * M := mul_lt_mul_of_pos_right hva hM_pos
      have hv_eq : v (((X - C a) * q).coeff k) = v a * M := by
        rw [hcoeff_k, ← map_neg_eq_map, neg_sub,
          finitePlace_sub_eq_left_of_lt v hprev_lt, map_mul, hk_eq]
      rw [← hv_eq]
      exact hB k
  intro j
  exact (mul_le_mul_of_nonneg_left (hM_ge j) (zero_le_one.trans (le_max_left 1 _))).trans hM_bound

/-- Product-of-roots ultrametric Gauss inequality: for `p = C b * ∏ α ∈ s, (X - C α)` with
`∀ j, v (p.coeff j) ≤ B`, we have `v b * ∏ α ∈ s, max 1 (v α) ≤ B`. -/
lemma prod_max_one_roots_le_of_coeff_le {L ι : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (b : L) (s : Finset ι) (f : ι → L) {B : ℝ}
    (hB : ∀ j : ℕ, v ((C b * ∏ i ∈ s, (X - C (f i) : L[X])).coeff j) ≤ B) :
    v b * (∏ i ∈ s, max 1 (v (f i))) ≤ B := by
  induction s using Finset.cons_induction generalizing B with
  | empty =>
    simpa using hB 0
  | cons a t hat ih =>
    have hstep :
        ∀ j : ℕ,
          max 1 (v (f a)) *
              v ((C b * ∏ i ∈ t, (X - C (f i) : L[X])).coeff j) ≤ B := by
      intro j
      refine max_one_mul_coeff_le_X_sub_C_mul v (f a)
        (C b * ∏ i ∈ t, (X - C (f i) : L[X])) (fun k => ?_) j
      have hrw :
          (X - C (f a)) * (C b * ∏ i ∈ t, (X - C (f i) : L[X])) =
            C b * ∏ i ∈ Finset.cons a t hat, (X - C (f i) : L[X]) := by
        rw [Finset.prod_cons]; ring
      rw [hrw]
      exact hB k
    have hpos : 0 < max (1 : ℝ) (v (f a)) := zero_lt_one.trans_le (le_max_left 1 _)
    have hih := ih (B := B / max 1 (v (f a))) fun j => by
      rw [le_div_iff₀ hpos, mul_comm]
      exact hstep j
    rw [Finset.prod_cons, ← mul_assoc, mul_comm (v b) (max 1 (v (f a))), mul_assoc]
    rwa [le_div_iff₀ hpos, mul_comm _ (max 1 (v (f a)))] at hih

/-- Existence of a finite place of an extension number field `G / K` restricting to a given
`v : FinitePlace K`. -/
lemma exists_finitePlace_restrict_eq {K G : Type*} [Field K] [NumberField K]
    [Field G] [NumberField G] [Algebra K G] (v : FinitePlace K) :
    ∃ u_v : FinitePlace G, restrictFinitePlace K u_v = v := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 G)) := by
    intro x y hxy
    apply NumberField.RingOfIntegers.ext
    apply (algebraMap K G).injective
    exact congrArg (fun z : 𝓞 G => (z : G)) hxy
  have : IsScalarTower ℤ (𝓞 K) (𝓞 G) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have : Algebra.IsIntegral (𝓞 K) (𝓞 G) := Algebra.IsIntegral.tower_top (R := ℤ)
  let p : Ideal (𝓞 K) := v.maximalIdeal.asIdeal
  have _ : p.IsMaximal := v.maximalIdeal.isMaximal
  have hker : RingHom.ker (algebraMap (𝓞 K) (𝓞 G)) ≤ p := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q, hQ_max, hQ_over⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 G) p hker
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    apply v.maximalIdeal.ne_bot
    have hund : Q.under (𝓞 K) = p := hQ_over
    rw [hbot, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 G)) hinj] at hund
    exact hund.symm
  let u_v : FinitePlace G :=
    FinitePlace.equivHeightOneSpectrum.symm ⟨Q, hQ_max.isPrime, hQ_ne_bot⟩
  refine ⟨u_v, ?_⟩
  unfold restrictFinitePlace
  have hspec :
      (⟨u_v.maximalIdeal.asIdeal.under (𝓞 K),
          Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 G)) u_v.maximalIdeal.asIdeal,
          Ideal.under_ne_bot (𝓞 K) u_v.maximalIdeal.ne_bot⟩ :
        IsDedekindDomain.HeightOneSpectrum (𝓞 K)) = v.maximalIdeal := by
    ext1
    have hu_as : u_v.maximalIdeal.asIdeal = Q :=
      congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
        (FinitePlace.equivHeightOneSpectrum.apply_symm_apply ⟨Q, hQ_max.isPrime, hQ_ne_bot⟩)
    dsimp only
    rw [hu_as, hQ_over]
  rw [hspec]
  exact FinitePlace.equivHeightOneSpectrum.symm_apply_apply v

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private lemma finitePlace_sub_le {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (x y : L) :
    v (x - y) ≤ max (v x) (v y) := by
  rw [sub_eq_add_neg]
  exact (FinitePlace.add_le v x (-y)).trans (by rw [map_neg_eq_map])

private lemma finitePlace_finset_sum_le {L ι : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (s : Finset ι) (f : ι → L) {B : ℝ} (hB_nn : 0 ≤ B)
    (h : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, map_zero]; exact hB_nn
  | cons a t _ ih =>
    rw [Finset.sum_cons]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h a (Finset.mem_cons_self a t))
        (ih fun b hb => h b (Finset.mem_cons_of_mem hb)))

private lemma finitePlace_eval_le_of_coeff_le_one {K G : Type*} [Field K] [NumberField K]
    [Field G] [NumberField G] [Algebra K G]
    {v : FinitePlace K} {u_v : FinitePlace G} (hrest : restrictFinitePlace K u_v = v)
    {p : K[X]} {m : ℕ} (hp_deg : p.natDegree ≤ m) (hp_int : ∀ i : ℕ, v (p.coeff i) ≤ 1)
    (θ : G) :
    u_v ((p.map (algebraMap K G)).eval θ) ≤ (max 1 (u_v θ)) ^ m := by
  rw [as_sum_range_le hp_deg, Polynomial.map_sum, Polynomial.eval_finsetSum]
  have hB_nn : 0 ≤ (max 1 (u_v θ)) ^ m :=
    pow_nonneg (zero_le_one.trans (le_max_left 1 _)) m
  refine finitePlace_finset_sum_le u_v (Finset.range (m + 1)) _ hB_nn fun j hj => ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_pow]
  have hc1 : u_v (algebraMap K G (p.coeff j)) ≤ 1 := by
    rw [finitePlace_algebraMap_le_one_iff, hrest]
    exact hp_int j
  have hθj : (u_v θ) ^ j ≤ (max 1 (u_v θ)) ^ m :=
    (pow_le_pow_left₀ (apply_nonneg u_v θ) (le_max_right 1 _) j).trans
      (pow_le_pow_right₀ (le_max_left 1 _) hj_le)
  calc
    u_v (algebraMap K G (p.coeff j)) * (u_v θ) ^ j
      ≤ 1 * (max 1 (u_v θ)) ^ m := mul_le_mul hc1 hθj (pow_nonneg (apply_nonneg u_v θ) _) zero_le_one
    _ = (max 1 (u_v θ)) ^ m := one_mul _

/-- Euler remainder `m * p - X * p.derivative` has `natDegree ≤ m - 1` whenever `p.natDegree ≤ m`
(`1 ≤ m`), because the degree-`m` terms cancel identically. -/
private lemma eulerRemainder_natDegree_le {R : Type*} [CommRing R] {m : ℕ} (hm1 : 1 ≤ m)
    {p : R[X]} (hp : p.natDegree ≤ m) :
    (C (m : R) * p - X * p.derivative).natDegree ≤ m - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hXk : (X * p.derivative).coeff k = (k : R) * p.coeff k := by
    cases k with
    | zero => simp
    | succ r =>
      rw [mul_comm X p.derivative, Polynomial.coeff_mul_X, Polynomial.coeff_derivative]
      push_cast; ring
  rw [hXk]
  by_cases hkm : k = m
  · subst hkm; ring
  · have hgt : m < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt)]
    ring

namespace GeneralHyperellipticCurve

section NumberField

variable {K : Type*} [Field K] [NumberField K] {g : ℕ}

/-- Local `𝓞_{K, v}`-integrality of `Y² + Q(X) Y = P(X)` at `v : FinitePlace K`. -/
def IsLocalIntegral (W : GeneralHyperellipticCurve K g) (v : FinitePlace K) : Prop :=
  (∀ i : ℕ, v (W.P.coeff i) ≤ 1) ∧ (∀ i : ℕ, v (W.Q.coeff i) ≤ 1)

/-- Global `𝓞 K`-integrality of `Y² + Q(X) Y = P(X)`: all coefficients of `W.P` and `W.Q` lie in
`𝓞 K`. -/
def IsGlobalIntegral (W : GeneralHyperellipticCurve K g) : Prop :=
  (∀ i : ℕ, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = W.P.coeff i) ∧
    (∀ i : ℕ, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = W.Q.coeff i)

lemma IsGlobalIntegral.isLocalIntegral {W : GeneralHyperellipticCurve K g}
    (hW : W.IsGlobalIntegral) (v : FinitePlace K) :
    W.IsLocalIntegral v := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨a, ha⟩ := hW.1 i
    rw [← ha, ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  · obtain ⟨b, hb⟩ := hW.2 i
    rw [← hb, ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal b

lemma isGlobalIntegral_iff_forall_isLocalIntegral (W : GeneralHyperellipticCurve K g) :
    W.IsGlobalIntegral ↔ ∀ v : FinitePlace K, W.IsLocalIntegral v := by
  constructor
  · exact fun h v => h.isLocalIntegral v
  · intro h
    exact ⟨fun i => exists_ringOfIntegers_of_forall_finitePlace_le_one fun v => (h v).1 i,
      fun i => exists_ringOfIntegers_of_forall_finitePlace_le_one fun v => (h v).2 i⟩

/-- `binaryFormAct m A p` preserves `v`-integrality whenever all four entries of `A` are
`v`-integral. -/
lemma finitePlace_binaryFormAct_coeff_le_one {m : ℕ} {A : Matrix (Fin 2) (Fin 2) K}
    {v : FinitePlace K} (hA : ∀ r s : Fin 2, v (A r s) ≤ 1)
    {p : K[X]} (hp : ∀ i : ℕ, v (p.coeff i) ≤ 1) (k : ℕ) :
    v ((binaryFormAct m A p).coeff k) ≤ 1 := by
  have hmul_int :
      ∀ {q₁ q₂ : K[X]},
        (∀ i : ℕ, v (q₁.coeff i) ≤ 1) → (∀ i : ℕ, v (q₂.coeff i) ≤ 1) →
          ∀ i : ℕ, v ((q₁ * q₂).coeff i) ≤ 1 := by
    intro q₁ q₂ h1 h2 i
    rw [Polynomial.coeff_mul]
    refine finitePlace_finset_sum_le v (Finset.antidiagonal i) _ zero_le_one fun rs _ => ?_
    rw [map_mul]
    exact (mul_le_mul (h1 rs.1) (h2 rs.2) (apply_nonneg v _) zero_le_one).trans (by norm_num)
  have hpow_int :
      ∀ {q : K[X]} (hq : ∀ i : ℕ, v (q.coeff i) ≤ 1) (r : ℕ) (i : ℕ),
        v ((q ^ r).coeff i) ≤ 1 := by
    intro q hq r
    induction r with
    | zero =>
      intro i; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
    | succ s ih =>
      intro i; rw [pow_succ]; exact hmul_int ih hq i
  have hlin_int :
      ∀ (a b : K), v a ≤ 1 → v b ≤ 1 → ∀ i : ℕ, v ((C a * X + C b : K[X]).coeff i) ≤ 1 := by
    intro a b ha hb i
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp [ha]
    · split_ifs <;> simp [hb]
  unfold binaryFormAct
  rw [Polynomial.finsetSum_coeff]
  refine finitePlace_finset_sum_le v (Finset.range (m + 1)) _ zero_le_one fun j _ => ?_
  have h1 := hpow_int (hlin_int _ _ (hA 0 0) (hA 1 0)) j
  have h2 := hpow_int (hlin_int _ _ (hA 0 1) (hA 1 1)) (m - j)
  have hC1 : ∀ i : ℕ, v ((C (p.coeff j) * (C (A 0 0) * X + C (A 1 0)) ^ j).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_C_mul, map_mul]
    exact (mul_le_mul (hp j) (h1 i) (apply_nonneg v _) zero_le_one).trans (by norm_num)
  exact hmul_int hC1 h2 k

/-- Helper for `finitePlace_Δ_le_one_of_isLocalIntegral` once the top degree-`(2g + 2)` coefficient
of `W₁.completedBinaryForm` is nonzero and `W₁.completedBinaryForm` splits over an extension number
field `G / K`. -/
private lemma finitePlace_Δ_le_one_of_top_ne_zero_and_splits
    {G : Type*} [Field G] [NumberField G] [Algebra K G]
    {W₁ : GeneralHyperellipticCurve K g} {v : FinitePlace K}
    (hW₁_int : W₁.IsLocalIntegral v)
    (hF_top : W₁.completedBinaryForm.coeff (2 * g + 2) ≠ 0)
    (hsp : (W₁.completedBinaryForm.map (algebraMap K G)).Splits) :
    v W₁.Δ ≤ 1 := by
  let n : ℕ := 2 * g + 2
  have hn4 : 4 ≤ n := by have := W₁.hg; omega
  let F : K[X] := W₁.completedBinaryForm
  have hF_deg : F.natDegree = n :=
    le_antisymm W₁.completedBinaryForm_natDegree_le (Polynomial.le_natDegree_of_ne_zero hF_top)
  have hF_sep : F.Separable :=
    separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg W₁.discr_completed_ne_zero
  let φ := algebraMap K G
  obtain ⟨u_v, hrest⟩ := exists_finitePlace_restrict_eq (G := G) v
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hF_sep.map
  let R : Finset G := (F.map φ).roots.toFinset
  have hdeg_G : (F.map φ).natDegree = n :=
    (F.natDegree_map_eq_of_injective φ.injective).trans hF_deg
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_G]
  -- Factor `F.map φ = C (φ (F.coeff n)) * ∏ θ ∈ R, (X - C θ)` and apply Gauss's Lemma
  let F_mon : K[X] := C ((F.coeff n)⁻¹) * F
  have hF_mon : F_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff,
      Polynomial.natDegree_C_mul (inv_ne_zero hF_top), hF_deg]
    dsimp only [F_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hF_top]
  have hF_fact : F.map φ = C (φ (F.coeff n)) * ∏ θ ∈ R, (X - C θ) := by
    have hsp_mon : (F_mon.map φ).Splits := by
      dsimp only [F_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
      exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
    have hnd_mon : (F_mon.map φ).roots.Nodup := by
      dsimp only [F_mon]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero hF_top))]
      exact hnodup
    have hr_mon : (F_mon.map φ).roots.toFinset = R := by
      dsimp only [F_mon, R]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero hF_top))]
    have h1 := hsp_mon.eq_prod_roots_of_monic (hF_mon.map φ)
    have h2 : ((F_mon.map φ).roots.map fun a => X - C a).prod = ∏ θ ∈ R, (X - C θ) := by
      rw [← hr_mon]
      exact multiset_prod_map_eq_finset_prod hnd_mon _
    rw [h2] at h1
    have hFeq : F = C (F.coeff n) * F_mon := by
      dsimp only [F_mon]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hF_top, Polynomial.C_1, one_mul]
    have hmap_eq : F.map φ = (C (F.coeff n) * F_mon).map φ :=
      congrArg (Polynomial.map φ) hFeq
    rw [hmap_eq, Polynomial.map_mul, Polynomial.map_C, h1]
  have hF_int : ∀ j : ℕ, v (F.coeff j) ≤ 1 := by
    intro j
    dsimp only [F, completedBinaryForm]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      have hv4 : v (4 : K) ≤ 1 := by
        simpa using IsSIntegral.natCast ∅ 4 v (Finset.notMem_empty v)
      exact mul_le_one_of_le_one hv4 (apply_nonneg v _) (hW₁_int.1 j)
    · rw [sq, Polynomial.coeff_mul]
      refine finitePlace_finset_sum_le v (Finset.antidiagonal j) _ zero_le_one fun rs _ => ?_
      rw [map_mul]
      exact mul_le_one_of_le_one (hW₁_int.2 rs.1) (apply_nonneg v _) (hW₁_int.2 rs.2)
  have hgauss :
      u_v (φ (F.coeff n)) * (∏ θ ∈ R, max 1 (u_v θ)) ≤ 1 := by
    refine prod_max_one_roots_le_of_coeff_le u_v (φ (F.coeff n)) R (fun θ => θ) fun j => ?_
    rw [← hF_fact, Polynomial.coeff_map]
    exact (finitePlace_algebraMap_le_one_iff u_v _).mpr (hrest.symm ▸ hF_int j)
  -- Bound `u_v ((F.map φ).derivative.eval θ) ≤ (u_v (2 : G))^2 * (max 1 (u_v θ))^(n - 2)`
  -- at every root `θ ∈ R` via `Q(θ)^2 = -4 P(θ)` and Euler degree cancellation
  have hderiv_root_le :
      ∀ θ ∈ R,
        u_v ((F.map φ).derivative.eval θ) ≤
          (u_v (2 : G)) ^ 2 * (max 1 (u_v θ)) ^ (n - 2) := by
    intro θ hθ
    let M_θ : ℝ := max 1 (u_v θ)
    have hM_ge1 : 1 ≤ M_θ := le_max_left 1 _
    have hM_pos : 0 < M_θ := zero_lt_one.trans_le hM_ge1
    have hFG_ne : F.map φ ≠ 0 := Polynomial.map_ne_zero W₁.completedBinaryForm_ne_zero
    have hF_ev0 : (F.map φ).eval θ = 0 :=
      (Polynomial.mem_roots hFG_ne).mp (Multiset.mem_toFinset.mp hθ)
    have hQ_sq_eq : ((W₁.Q.map φ).eval θ) ^ 2 = -(4 : G) * (W₁.P.map φ).eval θ := by
      have h1 : (F.map φ).eval θ = 4 * (W₁.P.map φ).eval θ + ((W₁.Q.map φ).eval θ) ^ 2 := by
        dsimp only [F, completedBinaryForm]
        simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_ofNat]
      rw [hF_ev0] at h1
      linear_combination -h1
    have hP_ev : u_v ((W₁.P.map φ).eval θ) ≤ M_θ ^ n :=
      finitePlace_eval_le_of_coeff_le_one hrest W₁.natDegree_P_le hW₁_int.1 θ
    have hQ_ev_sq : (u_v ((W₁.Q.map φ).eval θ)) ^ 2 ≤ (u_v (2 : G) * M_θ ^ (g + 1)) ^ 2 := by
      have h4_eq : u_v (-(4 : G)) = (u_v (2 : G)) ^ 2 := by
        rw [map_neg_eq_map, show (4 : G) = (2 : G) ^ 2 by norm_num, map_pow]
      have hn_2g : n = 2 * (g + 1) := by dsimp only [n]; ring
      rw [← map_pow, hQ_sq_eq, map_mul, h4_eq, mul_pow, ← pow_mul, mul_comm (g + 1) 2, ← hn_2g]
      exact mul_le_mul_of_nonneg_left hP_ev (sq_nonneg _)
    have hQ_ev : u_v ((W₁.Q.map φ).eval θ) ≤ u_v (2 : G) * M_θ ^ (g + 1) := by
      by_contra hgt
      push Not at hgt
      have hstrict :
          (u_v (2 : G) * M_θ ^ (g + 1)) ^ 2 < (u_v ((W₁.Q.map φ).eval θ)) ^ 2 :=
        pow_lt_pow_left₀ hgt (mul_nonneg (apply_nonneg u_v _) (pow_nonneg hM_pos.le _)) two_ne_zero
      linarith
    have hPd_deg : W₁.P.derivative.natDegree ≤ n - 1 :=
      (Polynomial.natDegree_derivative_le W₁.P).trans (Nat.sub_le_sub_right W₁.natDegree_P_le 1)
    have hQd_deg : W₁.Q.derivative.natDegree ≤ g :=
      ((Polynomial.natDegree_derivative_le W₁.Q).trans
        (Nat.sub_le_sub_right W₁.natDegree_Q_le 1)).trans (by omega)
    have hderiv_int :
        ∀ {p : K[X]}, (∀ i : ℕ, v (p.coeff i) ≤ 1) → ∀ i : ℕ, v (p.derivative.coeff i) ≤ 1 := by
      intro p hp i
      rw [Polynomial.coeff_derivative, map_mul]
      have hc : v ((i : K) + 1) ≤ 1 := by
        rw [← Nat.cast_add_one]
        exact IsSIntegral.natCast ∅ (i + 1) v (Finset.notMem_empty v)
      exact mul_le_one_of_le_one (hp (i + 1)) (apply_nonneg v _) hc
    have hPd_ev : u_v ((W₁.P.derivative.map φ).eval θ) ≤ M_θ ^ (n - 1) :=
      finitePlace_eval_le_of_coeff_le_one hrest hPd_deg (hderiv_int hW₁_int.1) θ
    have hQd_ev : u_v ((W₁.Q.derivative.map φ).eval θ) ≤ M_θ ^ g :=
      finitePlace_eval_le_of_coeff_le_one hrest hQd_deg (hderiv_int hW₁_int.2) θ
    have hFd_decomp :
        (F.map φ).derivative.eval θ =
          (2 : G) ^ 2 * (W₁.P.derivative.map φ).eval θ +
            (2 : G) * (W₁.Q.map φ).eval θ * (W₁.Q.derivative.map φ).eval θ := by
      rw [Polynomial.derivative_map]
      have hFd :
          F.derivative = C 4 * W₁.P.derivative + C 2 * W₁.Q * W₁.Q.derivative := by
        dsimp only [F, completedBinaryForm]
        rw [Polynomial.derivative_add, Polynomial.derivative_C_mul, sq, Polynomial.derivative_mul]
        have h2 : (C (2 : K) : K[X]) = 2 := by norm_cast
        rw [h2]; ring
      rw [hFd]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h4 : φ 4 = (2 : G) ^ 2 := by rw [map_ofNat]; norm_num
      have h2 : φ 2 = (2 : G) := map_ofNat φ 2
      rw [h4, h2]
    have hbound1 :
        u_v ((F.map φ).derivative.eval θ) ≤ (u_v (2 : G)) ^ 2 * M_θ ^ (n - 1) := by
      rw [hFd_decomp]
      refine (FinitePlace.add_le u_v _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]
        exact mul_le_mul_of_nonneg_left hPd_ev (sq_nonneg _)
      · rw [map_mul, map_mul]
        have hmul1 :
            u_v (2 : G) * u_v ((W₁.Q.map φ).eval θ) ≤ (u_v (2 : G)) ^ 2 * M_θ ^ (g + 1) := by
          have h := mul_le_mul_of_nonneg_left hQ_ev (apply_nonneg u_v (2 : G))
          rwa [← mul_assoc, ← sq] at h
        have hexp : g + 1 + g = n - 1 := by dsimp only [n]; omega
        calc
          u_v (2 : G) * u_v ((W₁.Q.map φ).eval θ) * u_v ((W₁.Q.derivative.map φ).eval θ)
            ≤ ((u_v (2 : G)) ^ 2 * M_θ ^ (g + 1)) * M_θ ^ g :=
              mul_le_mul hmul1 hQd_ev (apply_nonneg u_v _)
                (mul_nonneg (sq_nonneg _) (pow_nonneg hM_pos.le _))
          _ = (u_v (2 : G)) ^ 2 * (M_θ ^ (g + 1) * M_θ ^ g) := by ring
          _ = (u_v (2 : G)) ^ 2 * M_θ ^ (n - 1) := by rw [← pow_add, hexp]
    let E_P : K[X] := C (n : K) * W₁.P - X * W₁.P.derivative
    let E_Q : K[X] := C ((g + 1 : ℕ) : K) * W₁.Q - X * W₁.Q.derivative
    have hEP_deg : E_P.natDegree ≤ n - 1 :=
      eulerRemainder_natDegree_le (by omega) W₁.natDegree_P_le
    have hEQ_deg : E_Q.natDegree ≤ g :=
      (eulerRemainder_natDegree_le (Nat.succ_pos g) W₁.natDegree_Q_le).trans (by omega)
    have hEP_int : ∀ i : ℕ, v (E_P.coeff i) ≤ 1 := by
      intro i
      dsimp only [E_P]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (finitePlace_sub_le v _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        have hvn : v (n : K) ≤ 1 := IsSIntegral.natCast ∅ n v (Finset.notMem_empty v)
        exact mul_le_one_of_le_one hvn (apply_nonneg v _) (hW₁_int.1 i)
      · cases i with
        | zero =>
          rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, map_zero]
          exact zero_le_one
        | succ r =>
          rw [mul_comm X W₁.P.derivative, Polynomial.coeff_mul_X]
          exact hderiv_int hW₁_int.1 r
    have hEQ_int : ∀ i : ℕ, v (E_Q.coeff i) ≤ 1 := by
      intro i
      dsimp only [E_Q]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (finitePlace_sub_le v _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        have hvg : v ((g + 1 : ℕ) : K) ≤ 1 :=
          IsSIntegral.natCast ∅ (g + 1) v (Finset.notMem_empty v)
        exact mul_le_one_of_le_one hvg (apply_nonneg v _) (hW₁_int.2 i)
      · cases i with
        | zero =>
          rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, map_zero]
          exact zero_le_one
        | succ r =>
          rw [mul_comm X W₁.Q.derivative, Polynomial.coeff_mul_X]
          exact hderiv_int hW₁_int.2 r
    have hEP_ev : u_v ((E_P.map φ).eval θ) ≤ M_θ ^ (n - 1) :=
      finitePlace_eval_le_of_coeff_le_one hrest hEP_deg hEP_int θ
    have hEQ_ev : u_v ((E_Q.map φ).eval θ) ≤ M_θ ^ g :=
      finitePlace_eval_le_of_coeff_le_one hrest hEQ_deg hEQ_int θ
    have heuler_ev :
        -θ * (F.map φ).derivative.eval θ =
          (2 : G) ^ 2 * (E_P.map φ).eval θ +
            (2 : G) * (W₁.Q.map φ).eval θ * (E_Q.map φ).eval θ := by
      have hEP_val :
          (E_P.map φ).eval θ =
            (n : G) * (W₁.P.map φ).eval θ - θ * (W₁.P.derivative.map φ).eval θ := by
        dsimp only [E_P]
        simp [Polynomial.map_sub, Polynomial.map_mul]
      have hEQ_val :
          (E_Q.map φ).eval θ =
            ((g + 1 : ℕ) : G) * (W₁.Q.map φ).eval θ -
              θ * (W₁.Q.derivative.map φ).eval θ := by
        dsimp only [E_Q]
        simp [Polynomial.map_sub, Polynomial.map_mul]
      have hn_cast : (n : G) = (2 : G) * ((g + 1 : ℕ) : G) := by
        have hnat : n = 2 * (g + 1) := by dsimp only [n]; ring
        rw [hnat, Nat.cast_mul, Nat.cast_ofNat]
      have hF0 : (4 : G) * (W₁.P.map φ).eval θ + ((W₁.Q.map φ).eval θ) ^ 2 = 0 := by
        have h1 : (F.map φ).eval θ = 4 * (W₁.P.map φ).eval θ + ((W₁.Q.map φ).eval θ) ^ 2 := by
          dsimp only [F, completedBinaryForm]
          simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_ofNat]
        rwa [← h1]
      rw [hFd_decomp, hEP_val, hEQ_val, hn_cast]
      linear_combination -((g + 1 : ℕ) : G) * (2 : G) * hF0
    have hbound2 :
        u_v θ * u_v ((F.map φ).derivative.eval θ) ≤ (u_v (2 : G)) ^ 2 * M_θ ^ (n - 1) := by
      have hneg : u_v (-θ * (F.map φ).derivative.eval θ) =
          u_v θ * u_v ((F.map φ).derivative.eval θ) := by
        rw [map_mul, map_neg_eq_map]
      rw [← hneg, heuler_ev]
      refine (FinitePlace.add_le u_v _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]
        exact mul_le_mul_of_nonneg_left hEP_ev (sq_nonneg _)
      · rw [map_mul, map_mul]
        have hmul1 :
            u_v (2 : G) * u_v ((W₁.Q.map φ).eval θ) ≤ (u_v (2 : G)) ^ 2 * M_θ ^ (g + 1) := by
          have h := mul_le_mul_of_nonneg_left hQ_ev (apply_nonneg u_v (2 : G))
          rwa [← mul_assoc, ← sq] at h
        have hexp : g + 1 + g = n - 1 := by dsimp only [n]; omega
        calc
          u_v (2 : G) * u_v ((W₁.Q.map φ).eval θ) * u_v ((E_Q.map φ).eval θ)
            ≤ ((u_v (2 : G)) ^ 2 * M_θ ^ (g + 1)) * M_θ ^ g :=
              mul_le_mul hmul1 hEQ_ev (apply_nonneg u_v _)
                (mul_nonneg (sq_nonneg _) (pow_nonneg hM_pos.le _))
          _ = (u_v (2 : G)) ^ 2 * (M_θ ^ (g + 1) * M_θ ^ g) := by ring
          _ = (u_v (2 : G)) ^ 2 * M_θ ^ (n - 1) := by rw [← pow_add, hexp]
    have hmax_mul :
        M_θ * u_v ((F.map φ).derivative.eval θ) ≤
          ((u_v (2 : G)) ^ 2 * M_θ ^ (n - 2)) * M_θ := by
      have hpow_split : M_θ ^ (n - 1) = M_θ ^ (n - 2) * M_θ := by
        have hsub : n - 1 = (n - 2) + 1 := by omega
        rw [hsub, pow_succ]
      have hcomb :
          M_θ * u_v ((F.map φ).derivative.eval θ) ≤ (u_v (2 : G)) ^ 2 * M_θ ^ (n - 1) := by
        have hM_def : M_θ = max 1 (u_v θ) := rfl
        conv_lhs => rw [hM_def]
        rcases le_total (u_v θ) 1 with hle1 | hge1
        · rw [max_eq_left hle1, one_mul]; exact hbound1
        · rw [max_eq_right hge1]; exact hbound2
      rwa [hpow_split, ← mul_assoc] at hcomb
    exact le_of_mul_le_mul_right (by rwa [mul_comm M_θ] at hmax_mul) hM_pos
  -- Multiply over all `θ ∈ R` and use `|Δ_n(F)| = |b_n|^(n - 2) * ∏_{θ ∈ R} |F'(θ)|`
  have hprod_deriv_eq :
      φ (binaryFormDiscr n F) * (φ (F.coeff n)) ^ n =
        (-1 : G) ^ (n * (n - 1) / 2) * (φ (F.coeff n)) ^ (2 * n - 2) *
          ∏ θ ∈ R, (F.map φ).derivative.eval θ := by
    have hdiscr := binaryFormDiscr_eq_prod_root_diffs (L := G) (by omega) hF_deg hF_sep hsp
    dsimp only at hdiscr
    have hper_root :
        ∀ θ ∈ R,
          (F.map φ).derivative.eval θ =
            φ (F.coeff n) * ∏ β ∈ R.erase θ, (θ - β) := by
      intro θ hθ
      have hF_mon_sp : (F_mon.map φ).Splits := by
        dsimp only [F_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
        exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
      have hnd_mon : (F_mon.map φ).roots.Nodup := by
        dsimp only [F_mon]
        rw [Polynomial.map_mul, Polynomial.map_C,
          Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero hF_top))]
        exact hnodup
      have hr_mon : (F_mon.map φ).roots = (F.map φ).roots := by
        dsimp only [F_mon]
        rw [Polynomial.map_mul, Polynomial.map_C,
          Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero hF_top))]
      have hθ_roots : θ ∈ (F_mon.map φ).roots := by
        rw [hr_mon]; exact Multiset.mem_toFinset.mp hθ
      have hev_mon := hF_mon_sp.eval_root_derivative (hF_mon.map φ) hθ_roots
      have her_eq : ((F_mon.map φ).roots.erase θ).toFinset = R.erase θ := by
        rw [hr_mon]
        ext x
        rw [Multiset.mem_toFinset, Finset.mem_erase, Multiset.mem_toFinset]
        exact hnodup.mem_erase_iff
      have hprod_er :
          (((F_mon.map φ).roots.erase θ).map fun a => θ - a).prod =
            ∏ β ∈ R.erase θ, (θ - β) := by
        rw [← her_eq]
        exact multiset_prod_map_eq_finset_prod (hnd_mon.erase θ) _
      rw [hprod_er] at hev_mon
      have hFeq : F.map φ = C (φ (F.coeff n)) * F_mon.map φ := by
        have h1 : F = C (F.coeff n) * F_mon := by
          dsimp only [F_mon]
          rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hF_top, Polynomial.C_1, one_mul]
        have hm := congrArg (Polynomial.map φ) h1
        rwa [Polynomial.map_mul, Polynomial.map_C] at hm
      rw [hFeq, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hev_mon]
    rw [Finset.prod_congr rfl hper_root, Finset.prod_mul_distrib, Finset.prod_const, hcard_R,
      hdiscr]
    ring
  have hbn_pos : 0 < u_v (φ (F.coeff n)) :=
    FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr hF_top)
  have huv_discr_le :
      u_v (φ (binaryFormDiscr n F)) ≤ (u_v (2 : G)) ^ (2 * n) := by
    have hval := congrArg u_v hprod_deriv_eq
    rw [map_mul, map_pow, map_mul, map_mul, map_pow, map_neg_eq_map, map_one, one_pow, one_mul,
      map_pow, map_prod] at hval
    have hpow_split :
        (u_v (φ (F.coeff n))) ^ (2 * n - 2) =
          (u_v (φ (F.coeff n))) ^ n * (u_v (φ (F.coeff n))) ^ (n - 2) := by
      rw [← pow_add, show n + (n - 2) = 2 * n - 2 by omega]
    rw [hpow_split] at hval
    have hcancel := mul_left_cancel₀ (pow_pos hbn_pos n).ne'
      (by linear_combination hval :
        (u_v (φ (F.coeff n))) ^ n * u_v (φ (binaryFormDiscr n F)) =
          (u_v (φ (F.coeff n))) ^ n *
            ((u_v (φ (F.coeff n))) ^ (n - 2) *
              ∏ θ ∈ R, u_v ((F.map φ).derivative.eval θ)))
    rw [hcancel]
    have hprod_le :
        (∏ θ ∈ R, u_v ((F.map φ).derivative.eval θ)) ≤
          ∏ θ ∈ R, ((u_v (2 : G)) ^ 2 * (max 1 (u_v θ)) ^ (n - 2)) := by
      have hrec :
          ∀ s : Finset G, s ⊆ R →
            (∏ θ ∈ s, u_v ((F.map φ).derivative.eval θ)) ≤
              ∏ θ ∈ s, ((u_v (2 : G)) ^ 2 * (max 1 (u_v θ)) ^ (n - 2)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro _; simp
        | cons a t _ ih =>
          intro hsub
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (hderiv_root_le a (hsub (Finset.mem_cons_self a t)))
            (ih fun x hx => hsub (Finset.mem_cons_of_mem hx))
            (Finset.prod_nonneg fun x _ => apply_nonneg u_v _)
            (mul_nonneg (sq_nonneg _)
              (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
      exact hrec R (Finset.Subset.refl R)
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_R, ← pow_mul,
      Finset.prod_pow] at hprod_le
    calc
      (u_v (φ (F.coeff n))) ^ (n - 2) * (∏ θ ∈ R, u_v ((F.map φ).derivative.eval θ))
        ≤ (u_v (φ (F.coeff n))) ^ (n - 2) *
            ((u_v (2 : G)) ^ (2 * n) * (∏ θ ∈ R, max 1 (u_v θ)) ^ (n - 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hbn_pos.le _)
      _ = (u_v (2 : G)) ^ (2 * n) *
            (u_v (φ (F.coeff n)) * ∏ θ ∈ R, max 1 (u_v θ)) ^ (n - 2) := by
          rw [mul_pow]; ring
      _ ≤ (u_v (2 : G)) ^ (2 * n) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (apply_nonneg u_v _) _)
          exact pow_le_one₀ (mul_nonneg hbn_pos.le
            (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_left 1 _))) hgauss
      _ = (u_v (2 : G)) ^ (2 * n) := mul_one _
  have huv_W₁ : u_v (φ W₁.Δ) ≤ 1 := by
    unfold Δ
    have h4g4 : 4 * g + 4 = 2 * n := by dsimp only [n]; ring
    rw [h4g4, map_mul, map_pow, map_inv₀, map_ofNat, map_mul, map_pow, map_inv₀]
    have hv2_pos : 0 < u_v (2 : G) := FinitePlace.pos_iff.mpr two_ne_zero
    calc
      (u_v (2 : G))⁻¹ ^ (2 * n) * u_v (φ (binaryFormDiscr n F))
        ≤ (u_v (2 : G))⁻¹ ^ (2 * n) * (u_v (2 : G)) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left huv_discr_le (pow_nonneg (inv_nonneg.mpr hv2_pos.le) _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hv2_pos.ne', one_pow]
  rwa [finitePlace_algebraMap_le_one_iff, hrest] at huv_W₁

/-- **Universal Local Lockhart Discriminant Integrality (Including All Ramified Dyadic Places
`v ∣ 2`)**:
Whenever `W : GeneralHyperellipticCurve K g` is locally `v`-integral (`W.IsLocalIntegral v`), its
Lockhart discriminant `W.Δ = 2^{-(4g + 4)} * binaryFormDiscr (2g + 2) (4 P + Q²)` satisfies
`v W.Δ ≤ 1` (and hence `0 ≤ ordPlace v W.Δ`). -/
theorem finitePlace_Δ_le_one_of_isLocalIntegral {W : GeneralHyperellipticCurve K g}
    {v : FinitePlace K} (hW : W.IsLocalIntegral v) :
    v W.Δ ≤ 1 := by
  obtain ⟨c, _, hc_top⟩ := exists_nat_shift_coeff_top_ne_zero W.completedBinaryForm_ne_zero
    W.completedBinaryForm_natDegree_le
  let M_c : Matrix (Fin 2) (Fin 2) K := !![1, (c : K); 0, 1]
  have hMc_det : M_c.det = 1 := by simp [M_c]
  let A_c : Matrix.GeneralLinearGroup (Fin 2) K :=
    Matrix.GeneralLinearGroup.mk'' M_c (by rw [hMc_det]; exact isUnit_one)
  let chg_c : GeneralHyperellipticChange K g := ⟨A_c, 1, 0, by simp⟩
  let W₁ : GeneralHyperellipticCurve K g := chg_c • W
  have hW₁_Δ : W₁.Δ = W.Δ := by
    dsimp only [W₁, chg_c]
    rw [GeneralHyperellipticChange.smul_Δ]
    have hA1 : A_c.1 = M_c := rfl
    simp [hA1, hMc_det]
  have hMc_int : ∀ r s : Fin 2, v (M_c r s) ≤ 1 := by
    intro r s
    fin_cases r <;> fin_cases s
    · simp [M_c]
    · dsimp [M_c]
      exact IsSIntegral.natCast ∅ c v (Finset.notMem_empty v)
    · simp [M_c]
    · simp [M_c]
  have hW₁_int : W₁.IsLocalIntegral v := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hP1 : W₁.P = binaryFormAct (2 * g + 2) M_c W.P := by
        dsimp only [W₁, chg_c]
        rw [GeneralHyperellipticChange.smul_P]
        unfold GeneralHyperellipticChange.smulP
        simp [A_c]
      rw [hP1]
      exact finitePlace_binaryFormAct_coeff_le_one hMc_int hW.1 i
    · have hQ1 : W₁.Q = binaryFormAct (g + 1) M_c W.Q := by
        dsimp only [W₁, chg_c]
        rw [GeneralHyperellipticChange.smul_Q]
        unfold GeneralHyperellipticChange.smulQ
        simp [A_c]
      rw [hQ1]
      exact finitePlace_binaryFormAct_coeff_le_one hMc_int hW.2 i
  have hF_top : W₁.completedBinaryForm.coeff (2 * g + 2) ≠ 0 := by
    have hF_eq_act :
        W₁.completedBinaryForm = binaryFormAct (2 * g + 2) M_c W.completedBinaryForm := by
      dsimp only [W₁, chg_c]
      rw [GeneralHyperellipticChange.smul_completedBinaryForm]
      simp [A_c]
    rwa [hF_eq_act]
  let G := W₁.completedBinaryForm.SplittingField
  have : CharZero G := charZero_of_ringHom (algebraMap K G)
  have : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ G := Module.Finite.trans K G
  have : NumberField G := {}
  rw [← hW₁_Δ]
  exact finitePlace_Δ_le_one_of_top_ne_zero_and_splits (G := G) hW₁_int hF_top
    (Polynomial.SplittingField.splits _)

lemma ordPlace_Δ_nonneg_of_isLocalIntegral {W : GeneralHyperellipticCurve K g}
    {v : FinitePlace K} (hW : W.IsLocalIntegral v) :
    0 ≤ ordPlace v W.Δ :=
  (finitePlace_le_one_iff_ordPlace_nonneg v W.Δ_ne_zero).mp
    (finitePlace_Δ_le_one_of_isLocalIntegral hW)

/-- Every `W : GeneralHyperellipticCurve K g` admits a locally `v`-integral isomorphic model at
every finite place `v : FinitePlace K` (with non-negative integer `ordPlace v`). -/
lemma exists_isLocalIntegral_nat_ordPlace_Δ (W : GeneralHyperellipticCurve K g)
    (v : FinitePlace K) :
    ∃ n : ℕ,
      ∃ chg : GeneralHyperellipticChange K g,
        (chg • W).IsLocalIntegral v ∧ ordPlace v (chg • W).Δ = (n : ℤ) := by
  obtain ⟨π, hπ_ne, hπ_ord⟩ := exists_place_uniformizer v
  have hvπ : v π = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))⁻¹ := by
    rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hπ_ne, hπ_ord, zpow_neg_one]
  have hNv_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hvπ_pos : 0 < v π := FinitePlace.pos_iff.mpr hπ_ne
  have hvπ_lt1 : v π < 1 := by
    rw [hvπ]; exact inv_lt_one_of_one_lt₀ hNv_gt1
  -- Bound `max_{i ≤ 2g+2} v (W.P.coeff i)` and `max_{i ≤ g+1} v (W.Q.coeff i)`
  let SP : Finset ℕ := Finset.range (2 * g + 3)
  let SQ : Finset ℕ := Finset.range (g + 2)
  let M : ℝ :=
    max 1
      (max (SP.sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun i => v (W.P.coeff i))
        (SQ.sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun i => v (W.Q.coeff i)))
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (zero_lt_one.trans_le hM_ge1)) hvπ_lt1
  have hπk_le : (v π) ^ k ≤ M⁻¹ := hk.le
  let chg : GeneralHyperellipticChange K g :=
    { A := 1
      μ := Units.mk0 (π ^ k) (pow_ne_zero k hπ_ne)
      H := 0
      natDegree_H_le := by simp }
  have hloc : (chg • W).IsLocalIntegral v := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hP_eq : (chg • W).P.coeff i = (π ^ k) ^ 2 * W.P.coeff i := by
        dsimp only [chg]
        rw [GeneralHyperellipticChange.smul_P]
        unfold GeneralHyperellipticChange.smulP
        change (C ((π ^ k) ^ 2) *
          (binaryFormAct (2 * g + 2) (1 : Matrix (Fin 2) (Fin 2) K) W.P -
            binaryFormAct (g + 1) (1 : Matrix (Fin 2) (Fin 2) K) W.Q * 0 - 0 ^ 2)).coeff i = _
        rw [binaryFormAct_one W.natDegree_P_le, mul_zero, sub_zero, zero_pow two_ne_zero, sub_zero,
          Polynomial.coeff_C_mul]
      rw [hP_eq, map_mul, map_pow, map_pow]
      by_cases hi : i ≤ 2 * g + 2
      · have hPi : v (W.P.coeff i) ≤ M :=
          (Finset.le_sup' (fun j => v (W.P.coeff j))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
            ((le_max_left _ _).trans (le_max_right 1 _))
        have hsq_le : ((v π) ^ k) ^ 2 ≤ M⁻¹ := by
          calc
            ((v π) ^ k) ^ 2 ≤ ((v π) ^ k) ^ 1 :=
              pow_le_pow_of_le_one (pow_nonneg hvπ_pos.le k)
                (pow_le_one₀ hvπ_pos.le hvπ_lt1.le) (by omega)
            _ = (v π) ^ k := pow_one _
            _ ≤ M⁻¹ := hπk_le
        calc
          ((v π) ^ k) ^ 2 * v (W.P.coeff i) ≤ M⁻¹ * M :=
            mul_le_mul hsq_le hPi (apply_nonneg v _) (inv_nonneg.mpr (zero_le_one.trans hM_ge1))
          _ = 1 := inv_mul_cancel₀ (zero_lt_one.trans_le hM_ge1).ne'
      · push Not at hi
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (W.natDegree_P_le.trans_lt hi), map_zero,
          mul_zero]
        exact zero_le_one
    · have hQ_eq : (chg • W).Q.coeff i = π ^ k * W.Q.coeff i := by
        dsimp only [chg]
        rw [GeneralHyperellipticChange.smul_Q]
        unfold GeneralHyperellipticChange.smulQ
        change (C (π ^ k) *
          (binaryFormAct (g + 1) (1 : Matrix (Fin 2) (Fin 2) K) W.Q + C 2 * 0)).coeff i = _
        rw [binaryFormAct_one W.natDegree_Q_le, mul_zero, add_zero, Polynomial.coeff_C_mul]
      rw [hQ_eq, map_mul, map_pow]
      by_cases hi : i ≤ g + 1
      · have hQi : v (W.Q.coeff i) ≤ M :=
          (Finset.le_sup' (fun j => v (W.Q.coeff j))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
            ((le_max_right _ _).trans (le_max_right 1 _))
        calc
          (v π) ^ k * v (W.Q.coeff i) ≤ M⁻¹ * M :=
            mul_le_mul hπk_le hQi (apply_nonneg v _) (inv_nonneg.mpr (zero_le_one.trans hM_ge1))
          _ = 1 := inv_mul_cancel₀ (zero_lt_one.trans_le hM_ge1).ne'
      · push Not at hi
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (W.natDegree_Q_le.trans_lt hi), map_zero,
          mul_zero]
        exact zero_le_one
  have hnn := ordPlace_Δ_nonneg_of_isLocalIntegral hloc
  exact ⟨(ordPlace v (chg • W).Δ).toNat, chg, hloc, (Int.toNat_of_nonneg hnn).symm⟩

/-- Intrinsic minimal local Lockhart discriminant exponent `minDiscrExp W v ∈ ℕ` at a finite place
`v : FinitePlace K`. -/
noncomputable def minDiscrExp (W : GeneralHyperellipticCurve K g) (v : FinitePlace K) : ℕ :=
  Nat.find (W.exists_isLocalIntegral_nat_ordPlace_Δ v)

lemma minDiscrExp_spec (W : GeneralHyperellipticCurve K g) (v : FinitePlace K) :
    ∃ chg : GeneralHyperellipticChange K g,
      (chg • W).IsLocalIntegral v ∧ ordPlace v (chg • W).Δ = (W.minDiscrExp v : ℤ) :=
  Nat.find_spec (W.exists_isLocalIntegral_nat_ordPlace_Δ v)

lemma minDiscrExp_le_ordPlace_of_isLocalIntegral {W : GeneralHyperellipticCurve K g}
    {v : FinitePlace K} {chg : GeneralHyperellipticChange K g}
    (hloc : (chg • W).IsLocalIntegral v) :
    (W.minDiscrExp v : ℤ) ≤ ordPlace v (chg • W).Δ := by
  have hnn := ordPlace_Δ_nonneg_of_isLocalIntegral hloc
  have hle : W.minDiscrExp v ≤ (ordPlace v (chg • W).Δ).toNat :=
    Nat.find_min' (W.exists_isLocalIntegral_nat_ordPlace_Δ v)
      ⟨chg, hloc, (Int.toNat_of_nonneg hnn).symm⟩
  have hcast : ((W.minDiscrExp v : ℕ) : ℤ) ≤ (((ordPlace v (chg • W).Δ).toNat : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hle
  rwa [Int.toNat_of_nonneg hnn] at hcast

@[simp]
lemma minDiscrExp_smul (chg : GeneralHyperellipticChange K g)
    (W : GeneralHyperellipticCurve K g) (v : FinitePlace K) :
    (chg • W).minDiscrExp v = W.minDiscrExp v := by
  apply le_antisymm
  · obtain ⟨c, hloc, hord⟩ := W.minDiscrExp_spec v
    have hloc' : ((c * chg⁻¹) • (chg • W)).IsLocalIntegral v := by
      simpa [mul_smul, inv_smul_smul] using hloc
    have hle := minDiscrExp_le_ordPlace_of_isLocalIntegral hloc'
    have hord' : ordPlace v ((c * chg⁻¹) • (chg • W)).Δ = (W.minDiscrExp v : ℤ) := by
      simpa [mul_smul, inv_smul_smul] using hord
    rw [hord'] at hle
    exact Int.ofNat_le.mp hle
  · obtain ⟨c, hloc, hord⟩ := (chg • W).minDiscrExp_spec v
    have hloc' : ((c * chg) • W).IsLocalIntegral v := by
      simpa [mul_smul] using hloc
    have hle := minDiscrExp_le_ordPlace_of_isLocalIntegral hloc'
    have hord' : ordPlace v ((c * chg) • W).Δ = ((chg • W).minDiscrExp v : ℤ) := by
      simpa [mul_smul] using hord
    rw [hord'] at hle
    exact Int.ofNat_le.mp hle

/-- Degree-normalized logarithmic minimal Lockhart discriminant
`logMinDiscr W = (1 / [K : ℚ]) * ∑_v (W.minDiscrExp v) * log N(v)` (intrinsic `K`-isomorphism
invariant generalizing `ellipticLogMinDiscr`, cf. von Känel, *IMRN* **2014**(16), 4457–4491). -/
noncomputable def logMinDiscr (W : GeneralHyperellipticCurve K g) : ℝ :=
  (∑ᶠ v : FinitePlace K,
    (W.minDiscrExp v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
    (Module.finrank ℚ K : ℝ)

lemma logMinDiscr_smul (chg : GeneralHyperellipticChange K g)
    (W : GeneralHyperellipticCurve K g) :
    (chg • W).logMinDiscr = W.logMinDiscr := by
  unfold logMinDiscr
  simp [minDiscrExp_smul]

/-- Every globally `𝓞 K`-integral model `W` dominates the logarithmic minimal discriminant:
`0 ≤ W.logMinDiscr` and `W.logMinDiscr ≤ absoluteLogHeight W.Δ`. -/
theorem logMinDiscr_le_of_isGlobalIntegral {W : GeneralHyperellipticCurve K g}
    (hglob : W.IsGlobalIntegral) :
    0 ≤ W.logMinDiscr ∧ W.logMinDiscr ≤ absoluteLogHeight W.Δ := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  let S_Δ : Finset (FinitePlace K) := sUnitSupport W.Δ W.Δ_ne_zero
  have hmin_le_ord : ∀ v : FinitePlace K, (W.minDiscrExp v : ℤ) ≤ ordPlace v W.Δ := by
    intro v
    simpa using minDiscrExp_le_ordPlace_of_isLocalIntegral (chg := 1)
      (by simpa using hglob.isLocalIntegral v)
  have hsupp_min :
      (fun v : FinitePlace K =>
          (W.minDiscrExp v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)).support ⊆
        (S_Δ : Set (FinitePlace K)) := by
    intro v hv
    rw [Function.mem_support] at hv
    refine Finset.mem_coe.mpr ((mem_sUnitSupport_iff W.Δ_ne_zero v).mpr ?_)
    intro hv1
    have hord0 : ordPlace v W.Δ = 0 :=
      (finitePlace_eq_one_iff_ordPlace_eq_zero v W.Δ_ne_zero).mp hv1
    have hle0 := hmin_le_ord v
    rw [hord0] at hle0
    have hm0 : W.minDiscrExp v = 0 := by omega
    apply hv
    simp [hm0]
  have hfin_eq :
      (∑ᶠ v : FinitePlace K,
          (W.minDiscrExp v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
        ∑ v ∈ S_Δ,
          (W.minDiscrExp v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    finsum_eq_sum_of_support_subset _ hsupp_min
  have hnn : 0 ≤ W.logMinDiscr := by
    unfold logMinDiscr
    rw [hfin_eq]
    refine div_nonneg (Finset.sum_nonneg fun v _ => ?_) hd_pos.le
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le))
  refine ⟨hnn, ?_⟩
  -- Use the Product Formula on `W.Δ ≠ 0` (note `v W.Δ ≤ 1` for all `v`, so `ordPlace v W.Δ ≥ 0`)
  have hpf := NumberField.prod_abs_eq_one W.Δ_ne_zero
  have hsupp_mul : (fun v : FinitePlace K => v W.Δ).mulSupport ⊆ (S_Δ : Set (FinitePlace K)) := by
    intro v hv
    exact Finset.mem_coe.mpr ((mem_sUnitSupport_iff W.Δ_ne_zero v).mpr hv)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_mul] at hpf
  have hw_pos : ∀ w : InfinitePlace K, 0 < w W.Δ := fun w => InfinitePlace.pos_iff.mpr W.Δ_ne_zero
  have hv_pos : ∀ v : FinitePlace K, 0 < v W.Δ := fun v => FinitePlace.pos_iff.mpr W.Δ_ne_zero
  have hlog_pf := congrArg Real.log hpf
  rw [Real.log_one,
    Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw_pos w) _).ne'
      (Finset.prod_pos fun v _ => hv_pos v).ne',
    Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
    Real.log_prod (fun v _ => (hv_pos v).ne')] at hlog_pf
  have hfin_log :
      (∑ v ∈ S_Δ, Real.log (v W.Δ)) =
        -∑ v ∈ S_Δ,
          (ordPlace v W.Δ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v W.Δ_ne_zero, Real.log_zpow]
    push_cast; ring
  rw [hfin_log] at hlog_pf
  have hsum_ord_eq :
      (∑ v ∈ S_Δ,
          (ordPlace v W.Δ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w W.Δ) := by
    have hinf_rw :
        (∑ w : InfinitePlace K, Real.log (w W.Δ ^ w.mult)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w W.Δ) :=
      Finset.sum_congr rfl fun w _ => Real.log_pow _ _
    linarith
  have hsum_min_le :
      (∑ v ∈ S_Δ,
          (W.minDiscrExp v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        Height.logHeight₁ W.Δ := by
    calc
      (∑ v ∈ S_Δ,
          (W.minDiscrExp v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        ≤ ∑ v ∈ S_Δ,
            (ordPlace v W.Δ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmin_le_ord v)
            (Real.log_nonneg (by exact_mod_cast
              (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le))
      _ = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w W.Δ) := hsum_ord_eq
      _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w W.Δ) := by
          refine Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.posLog_eq_log_max_one (hw_pos w).le]
          exact Real.log_le_log (hw_pos w) (le_max_right 1 _)
      _ ≤ Height.logHeight₁ W.Δ := by
          rw [NumberField.logHeight₁_eq W.Δ]
          have hfin_pos_nn : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v W.Δ) :=
            finsum_nonneg fun _ => Real.posLog_nonneg
          linarith
  unfold logMinDiscr absoluteLogHeight
  rw [hfin_eq]
  exact div_le_div_of_nonneg_right hsum_min_le hd_pos.le

/-- Local smooth Weierstrass reduction of `W` at `v : FinitePlace K` (von Känel 2014, Section 2,
p. 510): `W` admits an isomorphic locally `v`-integral Weierstrass equation `chg • W` whose
Lockhart discriminant `(chg • W).Δ` is a `v`-adic unit (`v (chg • W).Δ = 1`). -/
def HasGoodReductionAt (W : GeneralHyperellipticCurve K g) (v : FinitePlace K) : Prop :=
  ∃ chg : GeneralHyperellipticChange K g, (chg • W).IsLocalIntegral v ∧ v (chg • W).Δ = 1

lemma hasGoodReductionAt_iff_minDiscrExp_eq_zero (W : GeneralHyperellipticCurve K g)
    (v : FinitePlace K) :
    W.HasGoodReductionAt v ↔ W.minDiscrExp v = 0 := by
  constructor
  · rintro ⟨chg, hloc, hv1⟩
    have hord0 : ordPlace v (chg • W).Δ = 0 :=
      (finitePlace_eq_one_iff_ordPlace_eq_zero v (chg • W).Δ_ne_zero).mp hv1
    have hle := minDiscrExp_le_ordPlace_of_isLocalIntegral hloc
    rw [hord0] at hle
    omega
  · intro h0
    obtain ⟨chg, hloc, hord⟩ := W.minDiscrExp_spec v
    rw [h0, Nat.cast_zero] at hord
    exact ⟨chg, hloc, (finitePlace_eq_one_iff_ordPlace_eq_zero v (chg • W).Δ_ne_zero).mpr hord⟩

/-- `W` has good reduction outside `S : Finset (FinitePlace K)` if `W.HasGoodReductionAt v` holds at
every finite place `v ∉ S`. -/
def HasGoodReductionOutside (W : GeneralHyperellipticCurve K g)
    (S : Finset (FinitePlace K)) : Prop :=
  ∀ v : FinitePlace K, v ∉ S → W.HasGoodReductionAt v

@[simp]
lemma hasGoodReductionAt_smul_iff (chg : GeneralHyperellipticChange K g)
    (W : GeneralHyperellipticCurve K g) (v : FinitePlace K) :
    (chg • W).HasGoodReductionAt v ↔ W.HasGoodReductionAt v := by
  rw [hasGoodReductionAt_iff_minDiscrExp_eq_zero,
    hasGoodReductionAt_iff_minDiscrExp_eq_zero, minDiscrExp_smul]

@[simp]
lemma hasGoodReductionOutside_smul_iff (chg : GeneralHyperellipticChange K g)
    (W : GeneralHyperellipticCurve K g) (S : Finset (FinitePlace K)) :
    (chg • W).HasGoodReductionOutside S ↔ W.HasGoodReductionOutside S := by
  simp [HasGoodReductionOutside]

end NumberField

end GeneralHyperellipticCurve

/-! ### Explicit All-Genus Pointless Even-Degree Non-Vacuity Witness Over `ℚ` -/

/-- Exact discriminant of `X ^ (2g + 2) + C c` (`1 ≤ g`, `c ≠ 0`):
`(X ^ (2g + 2) + C c).discr = (-1) ^ (g + 1) * (2g + 2) ^ (2g + 2) * c ^ (2g + 1)`. -/
lemma discr_X_pow_even_add_C {F : Type*} [Field F] [CharZero F]
    {g : ℕ} (hg : 1 ≤ g) {c : F} (hc : c ≠ 0) :
    (X ^ (2 * g + 2) + C c : F[X]).discr =
      (-1 : F) ^ (g + 1) * ((2 * g + 2 : ℕ) : F) ^ (2 * g + 2) * c ^ (2 * g + 1) := by
  let n : ℕ := 2 * g + 2
  let f : F[X] := X ^ n + C c
  have hn1 : 1 ≤ n := by omega
  have hmon : f.Monic :=
    (Polynomial.monic_X_pow n).add_of_left
      (by rw [Polynomial.degree_C hc, Polynomial.degree_X_pow]; exact_mod_cast (by omega : 0 < n))
  have hdeg : f.natDegree = n := by
    dsimp only [f]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow n
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hsep : f.Separable :=
    TruthMines.HyperellipticEffectiveShafarevich.separable_X_pow_add_C hn1 hc
  let L := f.SplittingField
  let φ := algebraMap F L
  have hsp : (f.map φ).Splits := Polynomial.SplittingField.splits f
  have hnodup : (f.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  let R : Finset L := (f.map φ).roots.toFinset
  have hdeg_L : (f.map φ).natDegree = n :=
    (f.natDegree_map_eq_of_injective φ.injective).trans hdeg
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_L]
  have hfL_prod : f.map φ = ∏ α ∈ R, (X - C α) := by
    have h1 := hsp.eq_prod_roots_of_monic (hmon.map φ)
    have h2 : ((f.map φ).roots.map fun a => X - C a).prod = ∏ α ∈ R, (X - C α) :=
      multiset_prod_map_eq_finset_prod hnodup _
    rwa [h2] at h1
  have hprod_roots : ∏ α ∈ R, α = φ c := by
    have hev0 := congrArg (Polynomial.eval 0) hfL_prod
    have hlhs : (f.map φ).eval 0 = φ c := by
      dsimp only [f]; simp [show n ≠ 0 by omega]
    have hrhs : (∏ α ∈ R, (X - C α : L[X])).eval 0 = ∏ α ∈ R, (-α) := by
      change Polynomial.evalRingHom (0 : L) (∏ α ∈ R, (X - C α : L[X])) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun α _ => by change (X - C α : L[X]).eval 0 = -α; simp
    rw [hlhs, hrhs] at hev0
    have hneg : (∏ α ∈ R, (-α)) = (-1 : L) ^ n * ∏ α ∈ R, α := by
      have h1 : ∀ α ∈ R, (-α : L) = (-1 : L) * α := fun _ _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hcard_R]
    have heven : (-1 : L) ^ n = 1 := by
      have hn2 : n = 2 * (g + 1) := by dsimp only [n]; ring
      rw [hn2, pow_mul]; norm_num
    rw [hneg, heven, one_mul] at hev0
    exact hev0.symm
  have hprod_deriv :
      (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) =
        ((n : ℕ) : L) ^ n * (φ c) ^ (2 * g + 1) := by
    have hmon_L : (f.map φ).Monic := hmon.map φ
    have h1 :
        (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) = ∏ α ∈ R, (f.map φ).derivative.eval α := by
      refine Finset.prod_congr rfl fun α hα => ?_
      have hα_mem : α ∈ (f.map φ).roots := Multiset.mem_toFinset.mp hα
      rw [hsp.eval_root_derivative hmon_L hα_mem]
      have her_eq : ((f.map φ).roots.erase α).toFinset = R.erase α := by
        ext x
        rw [Multiset.mem_toFinset, Finset.mem_erase, Multiset.mem_toFinset]
        exact hnodup.mem_erase_iff
      rw [← her_eq]
      exact (multiset_prod_map_eq_finset_prod (hnodup.erase α) _).symm
    have hf_deriv : f.derivative = C ((n : ℕ) : F) * X ^ (2 * g + 1) := by
      dsimp only [f]
      rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_X_pow]
      have hsub : n - 1 = 2 * g + 1 := by omega
      rw [hsub]
    have hderiv : (f.map φ).derivative = C ((n : ℕ) : L) * X ^ (2 * g + 1) := by
      rw [Polynomial.derivative_map, hf_deriv, Polynomial.map_mul, Polynomial.map_C,
        map_natCast, Polynomial.map_pow, Polynomial.map_X]
    rw [h1, hderiv]
    have hev : ∀ α ∈ R, (C ((n : ℕ) : L) * X ^ (2 * g + 1) : L[X]).eval α =
        ((n : ℕ) : L) * α ^ (2 * g + 1) := fun _ _ => by simp
    rw [Finset.prod_congr rfl hev, Finset.prod_mul_distrib, Finset.prod_const, hcard_R,
      Finset.prod_pow, hprod_roots]
  have hdiscr_prod := prod_root_diffs_eq_sign_mul_discr hmon hsep (by rw [hdeg]; exact hn1) hsp
  dsimp only at hdiscr_prod
  rw [hdeg, hprod_deriv] at hdiscr_prod
  have hsign : (-1 : L) ^ (n * (n - 1) / 2) = (-1 : L) ^ (g + 1) := by
    have hdiv : n * (n - 1) / 2 = (g + 1) * (2 * g + 1) := by
      have hsub : n - 1 = 2 * g + 1 := by omega
      have hmul : n * (2 * g + 1) = 2 * ((g + 1) * (2 * g + 1)) := by dsimp only [n]; ring
      rw [hsub, hmul, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    have hexp : (g + 1) * (2 * g + 1) = 2 * ((g + 1) * g) + (g + 1) := by ring
    rw [hdiv, hexp, pow_add, pow_mul]; norm_num
  rw [hsign] at hdiscr_prod
  apply φ.injective
  have hsign_sq : (-1 : L) ^ (g + 1) * (-1 : L) ^ (g + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, map_natCast, map_pow]
  calc
    φ f.discr
      = (-1 : L) ^ (g + 1) * ((-1 : L) ^ (g + 1) * φ f.discr) := by
          rw [← mul_assoc, hsign_sq, one_mul]
    _ = (-1 : L) ^ (g + 1) * ((n : ℕ) : L) ^ n * φ c ^ (2 * g + 1) := by
          rw [← hdiscr_prod]; ring

/-- Explicit all-genus even-degree hyperelliptic curve `Y² = -X^{2g + 2} - 1` (`1 ≤ g`) over `ℚ`,
which is globally `ℤ`-integral, has good reduction outside the primes dividing `2(g + 1)`, and has
**zero `ℚ`-rational points and zero `ℚ`-rational Weierstrass points** (cannot be represented by any
`OddHyperellipticCurve ℚ g`). -/
def pointlessEvenHyperellipticCurve (g : ℕ) (hg : 1 ≤ g) :
    GeneralHyperellipticCurve ℚ g where
  hg := hg
  P := -(X ^ (2 * g + 2) + 1)
  Q := 0
  natDegree_P_le := by
    rw [Polynomial.natDegree_neg]
    have h : (X ^ (2 * g + 2) + (1 : ℚ[X])).natDegree = 2 * g + 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
    exact h.le
  natDegree_Q_le := by simp
  discr_completed_ne_zero := by
    have hcomp :
        C (4 : ℚ) * -(X ^ (2 * g + 2) + (1 : ℚ[X])) + (0 : ℚ[X]) ^ 2 =
          C (-4 : ℚ) * (X ^ (2 * g + 2) + C (1 : ℚ)) := by
      simp [Polynomial.C_neg]; ring
    have hdeg_mon : (X ^ (2 * g + 2) + C (1 : ℚ)).natDegree = 2 * g + 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
    rw [hcomp, binaryFormDiscr_C_mul (by omega), binaryFormDiscr_eq_discr hdeg_mon,
      discr_X_pow_even_add_C hg one_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))
        (pow_ne_zero _ one_ne_zero))

lemma pointlessEvenHyperellipticCurve_Δ (g : ℕ) (hg : 1 ≤ g) :
    (pointlessEvenHyperellipticCurve g hg).Δ =
      (-1 : ℚ) ^ (g + 1) * ((2 * (g + 1) : ℕ) : ℚ) ^ (2 * g + 2) *
        (2 : ℚ) ^ (4 * g) := by
  unfold GeneralHyperellipticCurve.Δ GeneralHyperellipticCurve.completedBinaryForm
    pointlessEvenHyperellipticCurve
  have hcomp :
      C (4 : ℚ) * -(X ^ (2 * g + 2) + (1 : ℚ[X])) + (0 : ℚ[X]) ^ 2 =
        C (-4 : ℚ) * (X ^ (2 * g + 2) + C (1 : ℚ)) := by
    simp [Polynomial.C_neg]; ring
  have hdeg_mon : (X ^ (2 * g + 2) + C (1 : ℚ)).natDegree = 2 * g + 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  rw [hcomp, binaryFormDiscr_C_mul (by omega), binaryFormDiscr_eq_discr hdeg_mon,
    discr_X_pow_even_add_C hg one_ne_zero, one_pow, mul_one]
  have hsub : 2 * (2 * g + 2) - 2 = 2 * (2 * g + 1) := by omega
  have hneg4 : (-4 : ℚ) ^ (2 * (2 * g + 1)) = (2 : ℚ) ^ (8 * g + 4) := by
    have h1 : (-4 : ℚ) ^ (2 * (2 * g + 1)) = ((-4 : ℚ) ^ 2) ^ (2 * g + 1) :=
      pow_mul (-4 : ℚ) 2 (2 * g + 1)
    have h2 : (-4 : ℚ) ^ 2 = (2 : ℚ) ^ 4 := by norm_num
    have h3 : 4 * (2 * g + 1) = 8 * g + 4 := by ring
    rw [h1, h2, ← pow_mul, h3]
  have hcancel2 :
      ((2 : ℚ)⁻¹) ^ (4 * g + 4) * (2 : ℚ) ^ (8 * g + 4) = (2 : ℚ) ^ (4 * g) := by
    have hsplit : (2 : ℚ) ^ (8 * g + 4) = (2 : ℚ) ^ (4 * g + 4) * (2 : ℚ) ^ (4 * g) := by
      rw [← pow_add]; congr 1; ring
    rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
  have hn_cast : ((2 * g + 2 : ℕ) : ℚ) = ((2 * (g + 1) : ℕ) : ℚ) := by
    push_cast; ring
  rw [hsub, hneg4, hn_cast]
  calc
    ((2 : ℚ)⁻¹) ^ (4 * g + 4) *
        ((2 : ℚ) ^ (8 * g + 4) *
          ((-1 : ℚ) ^ (g + 1) * ((2 * (g + 1) : ℕ) : ℚ) ^ (2 * g + 2)))
      = (-1 : ℚ) ^ (g + 1) * ((2 * (g + 1) : ℕ) : ℚ) ^ (2 * g + 2) *
          (((2 : ℚ)⁻¹) ^ (4 * g + 4) * (2 : ℚ) ^ (8 * g + 4)) := by ring
    _ = (-1 : ℚ) ^ (g + 1) * ((2 * (g + 1) : ℕ) : ℚ) ^ (2 * g + 2) * (2 : ℚ) ^ (4 * g) := by
          rw [hcancel2]

/-- **All-Genus Pointless Even-Degree Non-Vacuity Theorem**:
For every genus `g ≥ 1`, `pointlessEvenHyperellipticCurve g hg` (`Y² = -X^{2g + 2} - 1` over `ℚ`)
is globally `ℤ`-integral, has good reduction outside the finite set of places dividing `2(g + 1)`,
and has **no `ℚ`-rational affine points and no `ℚ`-rational Weierstrass points** (demonstrating
strict non-vacuity beyond `OddHyperellipticCurve ℚ g`). -/
theorem pointlessEvenHyperellipticCurve_nonvacuous (g : ℕ) (hg : 1 ≤ g) :
    let W := pointlessEvenHyperellipticCurve g hg
    let hn_ne : ((2 * (g + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    W.IsGlobalIntegral ∧
      W.HasGoodReductionOutside (sUnitSupport ((2 * (g + 1) : ℕ) : ℚ) hn_ne) ∧
      (∀ x y : ℚ, y ^ 2 + W.Q.eval x * y ≠ W.P.eval x) ∧
      (∀ x : ℚ, W.completedBinaryForm.eval x ≠ 0) ∧
      W.completedBinaryForm.coeff (2 * g + 2) ≠ 0 := by
  intro W hn_ne
  have hglob : W.IsGlobalIntegral := by
    refine ⟨fun i => ?_, fun i => ⟨0, by simp [W, pointlessEvenHyperellipticCurve]⟩⟩
    dsimp only [W, pointlessEvenHyperellipticCurve]
    rw [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases h1 : i = 2 * g + 2
    · simp only [h1, ↓reduceIte]
      have h0 : ¬ (2 * g + 2 = 0) := by omega
      simp only [h0, ↓reduceIte, add_zero]
      exact ⟨-1, by simp⟩
    · by_cases h2 : i = 0
      · simp only [h2, ↓reduceIte]
        have h0 : ¬ (0 = 2 * g + 2) := by omega
        simp only [h0, ↓reduceIte, zero_add]
        exact ⟨-1, by simp⟩
      · simp only [h1, h2, ↓reduceIte, add_zero, neg_zero]
        exact ⟨0, map_zero _⟩
  refine ⟨hglob, fun v hv => ⟨1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [one_smul]; exact hglob.isLocalIntegral v
  · rw [one_smul, pointlessEvenHyperellipticCurve_Δ, map_mul, map_mul, map_pow,
      map_neg_eq_map, map_one, one_pow, one_mul, map_pow, map_pow]
    have hv_prod : v ((2 * (g + 1) : ℕ) : ℚ) = 1 :=
      by_contra fun hne => hv ((mem_sUnitSupport_iff hn_ne v).mpr hne)
    have hv2 : v (2 : ℚ) = 1 := by
      have hle2 : v (2 : ℚ) ≤ 1 := IsSIntegral.natCast ∅ 2 v (Finset.notMem_empty v)
      have hleg : v ((g + 1 : ℕ) : ℚ) ≤ 1 :=
        IsSIntegral.natCast ∅ (g + 1) v (Finset.notMem_empty v)
      have hmul : v (2 : ℚ) * v ((g + 1 : ℕ) : ℚ) = 1 := by
        have hcast : ((2 * (g + 1) : ℕ) : ℚ) = (2 : ℚ) * ((g + 1 : ℕ) : ℚ) := by push_cast; rfl
        rwa [← map_mul, ← hcast]
      have hpos_g : 0 < v ((g + 1 : ℕ) : ℚ) :=
        FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
      nlinarith
    rw [hv_prod, hv2, one_pow, one_pow, mul_one]
  · intro x y hpt
    dsimp only [W, pointlessEvenHyperellipticCurve] at hpt
    simp only [Polynomial.eval_zero, zero_mul, add_zero, Polynomial.eval_neg,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hpt
    have hpow_sq : x ^ (2 * g + 2) = (x ^ (g + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [hpow_sq] at hpt
    nlinarith [sq_nonneg y, sq_nonneg (x ^ (g + 1))]
  · intro x h0
    dsimp only [W, GeneralHyperellipticCurve.completedBinaryForm,
      pointlessEvenHyperellipticCurve] at h0
    simp only [zero_pow two_ne_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at h0
    have hpow_sq : x ^ (2 * g + 2) = (x ^ (g + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [hpow_sq] at h0
    nlinarith [sq_nonneg (x ^ (g + 1))]
  · dsimp only [W, GeneralHyperellipticCurve.completedBinaryForm,
      pointlessEvenHyperellipticCurve]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

end TruthMines.GeneralHyperellipticShafarevichAndBinaryForms
