module

public import TruthMines.Results.GeneralHyperellipticShafarevichAndBinaryForms.Statement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TruthMines.Results.HyperellipticEffectiveShafarevich.OddDegreeWeierstrassAndGoodReduction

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


@[expose] public section

namespace TruthMines.GeneralHyperellipticShafarevichAndBinaryForms

open Polynomial Finset TruthMines.Core
open scoped BigOperators Classical

private lemma natDegree_linear_le_one {R : Type*} [CommRing R] (a b : R) :
    (C a * X + C b : R[X]).natDegree ≤ 1 := by
  compute_degree!

private lemma as_sum_range_le {R : Type*} [CommRing R] {f : R[X]} {m : ℕ}
    (hf : f.natDegree ≤ m) :
    f = ∑ i ∈ Finset.range (m + 1), C (f.coeff i) * X ^ i := by
  conv_lhs => rw [Polynomial.as_sum_range' f (m + 1) (Nat.lt_succ_of_le hf)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Polynomial.C_mul_X_pow_eq_monomial.symm

lemma binaryFormAct_neg {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (f : R[X]) :
    binaryFormAct n A (-f) = -binaryFormAct n A f := by
  have h := binaryFormAct_C_mul n A (-1 : R) f
  simpa using h

lemma binaryFormAct_sub {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (f g : R[X]) :
    binaryFormAct n A (f - g) = binaryFormAct n A f - binaryFormAct n A g := by
  rw [sub_eq_add_neg, binaryFormAct_add, binaryFormAct_neg, sub_eq_add_neg]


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


@[ext]
lemma GeneralHyperellipticCurve.ext {K : Type*} [Field K] {g : ℕ}
    {W₁ W₂ : GeneralHyperellipticCurve K g} (hP : W₁.P = W₂.P) (hQ : W₁.Q = W₂.Q) :
    W₁ = W₂ := by
  cases W₁; cases W₂; cases hP; cases hQ; rfl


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

end GroupOps

section Action

variable {K : Type*} [Field K] [CharZero K] {g : ℕ}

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


end Action

end GeneralHyperellipticChange

namespace GeneralHyperellipticCurve

section NumberField

variable {K : Type*} [Field K] [NumberField K] {g : ℕ}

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

private lemma multiset_prod_map_eq_finset_prod {M α : Type*} [CommMonoid M] [DecidableEq α]
    {s : Multiset α} (hs : s.Nodup) (f : α → M) :
    (s.map f).prod = ∏ a ∈ s.toFinset, f a := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.nodup_cons] at hs
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
      Finset.prod_insert (by simpa [Multiset.mem_toFinset] using hs.1), ih hs.2]

private lemma multiset_map_prod_of_nodup {α β : Type*} [DecidableEq α] [CommMonoid β]
    {s : Multiset α} (hs : s.Nodup) (f : α → β) :
    (s.map f).prod = ∏ x ∈ s.toFinset, f x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    obtain ⟨ha_not, ht_nodup⟩ := Multiset.nodup_cons.mp hs
    have ha_not_fin : a ∉ t.toFinset := by simpa using ha_not
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
      Finset.prod_insert ha_not_fin, ih ht_nodup]

private lemma multiset_erase_toFinset_of_nodup {α : Type*} [DecidableEq α]
    {s : Multiset α} (hs : s.Nodup) (a : α) :
    (s.erase a).toFinset = s.toFinset.erase a := by
  ext x
  simp only [Multiset.mem_toFinset, Finset.mem_erase]
  by_cases hxa : x = a
  · subst hxa
    have hcnt : Multiset.count x (s.erase x) = 0 := by
      have hle : Multiset.count x s ≤ 1 := Multiset.nodup_iff_count_le_one.mp hs x
      rw [Multiset.count_erase_self]
      omega
    simp [Multiset.count_eq_zero.mp hcnt]
  · simp [hxa, Multiset.mem_erase_of_ne hxa]

private lemma prod_root_diffs_eq_sign_mul_discr
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {P : K[X]} (hmon : P.Monic) (hsep : P.Separable) (hdeg1 : 1 ≤ P.natDegree)
    (hsp : (P.map (algebraMap K L)).Splits) :
    let φ := algebraMap K L
    let P_L := P.map φ
    let R := P_L.roots.toFinset
    let m := P.natDegree
    (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) =
      (-1 : L) ^ (m * (m - 1) / 2) * φ P.discr := by
  intro φ P_L R m
  have hdeg_pos : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg1
  have hres_K := Polynomial.resultant_deriv hdeg_pos
  change Polynomial.resultant P P.derivative m (m - 1) =
    (-1 : K) ^ (m * (m - 1) / 2) * P.leadingCoeff * P.discr at hres_K
  rw [hmon.leadingCoeff, mul_one] at hres_K
  have hmap_res :
      Polynomial.resultant P_L P_L.derivative m (m - 1) =
        (-1 : L) ^ (m * (m - 1) / 2) * φ P.discr := by
    have hderiv_map : P_L.derivative = P.derivative.map φ := Polynomial.derivative_map P φ
    dsimp only [P_L] at hderiv_map ⊢
    rw [hderiv_map, Polynomial.resultant_map_map, hres_K, map_mul, map_pow, map_neg, map_one]
  have hm_L : P_L.natDegree = m := P.natDegree_map_eq_of_injective φ.injective
  have hmon_L : P_L.Monic := hmon.map φ
  have hnodup : P_L.roots.Nodup := Polynomial.nodup_roots hsep.map
  have hderiv_deg : P_L.derivative.natDegree ≤ m - 1 := by
    have h := Polynomial.natDegree_derivative_le P_L
    omega
  have hres_L := Polynomial.resultant_eq_prod_eval P_L P_L.derivative (m - 1) hderiv_deg hsp
  rw [hm_L, hmon_L.leadingCoeff, one_pow, one_mul,
    multiset_map_prod_of_nodup hnodup] at hres_L
  have hinner :
      (∏ α ∈ R, P_L.derivative.eval α) = ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β) := by
    refine Finset.prod_congr rfl fun α hα => ?_
    have hα_mem : α ∈ P_L.roots := Multiset.mem_toFinset.mp hα
    rw [hsp.eval_root_derivative hmon_L hα_mem,
      multiset_map_prod_of_nodup (hnodup.erase α),
      multiset_erase_toFinset_of_nodup hnodup α]
  rw [← hinner, ← hres_L, hmap_res]

/-! ## Section 1: Homogeneous Binary-Form Action on Bounded-Degree Polynomials -/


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
