import Mathlib.Algebra.MvPolynomial.PDeriv
import TruthMines.EffectiveDynamicalShafarevich.PortraitAndMinimalResultantShafarevich

/-!
# Effective Cubic Shafarevich and Minimal Critical Discriminant Bound on Petsche's Locus $\mathcal{F}_{3,\lambda}(K)$

This module resolves the effective height and minimal critical discriminant problem on Petsche's
cubic rational-map locus $\mathcal{F}_{3,\lambda}(K)$ (*Compositio Mathematica* **148**(6), 2012,
Theorem 1 and Conjecture 1, `arXiv:1109.3226`):

1. **Basepoint Stabilizer $\mathrm{Stab}_0(\mathrm{GL}_2(K))$ & Fixed-Point Multiplier (`FixesZeroWithMultiplier`)**:
   Formalizes the subgroup of invertible $2 \times 2$ matrices fixing the marked $K$-rational
   basepoint $[0 : 1] \in \mathbb{P}^1(K)$ (`IsZeroFixingMatrix`, `StabZeroConjEquiv`)—isomorphic over
   $\mathbb{Z}$ via $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ to Petsche's
   $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$—together with the exact fixed-point multiplier predicate
   `FixesZeroWithMultiplier F lam` and its invariance under $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$-conjugation.
2. **Homogeneous Wronskian, Classical Binary Quartic Critical Discriminant & Minimal Critical Discriminant**:
   Defines the homogeneous Wronskian `homogWronskian F`, the exact weight-$12$ $\mathbb{Z}$-polynomial
   binary quartic discriminant `binaryQuarticDiscr` (`27 * Δ₄ = 4 I³ - J²`), the cubic critical
   discriminant `homogCritDiscr F`, its exact transformation law
   `homogCritDiscr ((F.conj A hA).smul c) = c^12 * (A.det)^12 * homogCritDiscr F`, the Wronskian-to-jet
   critical multiplicity bridge (`eval_homogWronskian_eq_zero_imp_hasLocalMultiplicityAt_two`), and
   Petsche's logarithmic minimal critical discriminant `petscheLogMinCritDiscr`.
3. **Elimination of the Degree-$3$ Parity Obstruction & $\mathrm{Stab}_0(\mathrm{GL}_2(K))$ Model Upgrade**:
   Because the marked fixed point $[0 : 1] \in \mathbb{P}^1(K)$ is $K$-rational, its singleton
   index $O = \{r_0\}$ is $\mathrm{Gal}(E/K)$-invariant of odd cardinality $|O| = 1$
   ($\gcd(1, 2) = 1$), eliminating any parity obstruction for odd degree $d = 3$. Moreover, the four
   simple critical points have ramification sum $2 + 2 + 2 + 2 = 8 \ge 7 = 2(3) + 1$, and Liouville's
   root-height bound on the nonzero degree-$\le 4$ fixed-point polynomial of the preliminary
   $\mathrm{PGL}_2(K)$-model upgrades the conjugacy into $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$.
4. **Effective Petsche Cubic Shafarevich & Polynomial Minimal Critical Discriminant Bound**:
   Proves an explicit class-number-free and regulator-free polynomial bound in $|\mathrm{discr}(K)|$
   and $\prod_{v \in S} N(v)$ on both the $\mathcal{O}_K$-integral $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$-model
   height, `petscheLogMinCritDiscr F` (advancing Petsche 2012, Conjecture 1), and
   `dynamicalLogMinResultant F`, and deduces effective Northcott finiteness of
   $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$-conjugacy classes (making Petsche 2012, Theorem 1 effective).
-/

set_option autoImplicit false

namespace TruthMines.EffectiveDynamicalShafarevich

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma pairEmb_injective_of_ne {α : Type*} {x y : α} (hne : x ≠ y) :
    Function.Injective (![x, y] : Fin 2 → α) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  interval_cases a <;> interval_cases b
  · rfl
  · exact False.elim (hne hab)
  · exact False.elim (hne hab.symm)
  · rfl

open scoped Classical BigOperators Matrix NumberField
open NumberField MvPolynomial
open TruthMines.Core
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

/-! ## Section 1: Basepoint Stabilizer $\mathrm{Stab}_0(\mathrm{GL}_2)$ and Fixed-Point Multiplier -/

set_option maxHeartbeats 800000 in
/-- A $2 \times 2$ matrix `A` fixes the marked projective basepoint `[0 : 1] = ![0, 1]` when
`A 0 1 = 0` (`A *ᵥ ![0, 1] = ![0, A 1 1]`). -/
def IsZeroFixingMatrix {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  A 0 1 = 0

lemma isZeroFixingMatrix_one {R : Type*} [CommRing R] :
    IsZeroFixingMatrix (1 : Matrix (Fin 2) (Fin 2) R) :=
  rfl

lemma isZeroFixingMatrix_mul {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R}
    (hA : IsZeroFixingMatrix A) (hB : IsZeroFixingMatrix B) :
    IsZeroFixingMatrix (A * B) := by
  change (A * B) 0 1 = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, hB, hA, mul_zero, zero_mul, add_zero]

lemma isZeroFixingMatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {A : Matrix (Fin 2) (Fin 2) R} (hA : IsZeroFixingMatrix A) :
    IsZeroFixingMatrix (φ.mapMatrix A) := by
  change φ (A 0 1) = 0
  rw [hA, map_zero]

lemma zeroFixingMatrix_diag_ne_zero {F_fld : Type*} [Field F_fld]
    {A : Matrix (Fin 2) (Fin 2) F_fld} (hA : IsUnit A.det) (h0 : IsZeroFixingMatrix A) :
    A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
  have hdet : A.det = A 0 0 * A 1 1 := by
    rw [Matrix.det_fin_two, h0, zero_mul, sub_zero]
  have hne : A 0 0 * A 1 1 ≠ 0 := hdet ▸ hA.ne_zero
  exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

lemma isZeroFixingMatrix_inv {F_fld : Type*} [Field F_fld]
    {A : Matrix (Fin 2) (Fin 2) F_fld} (hA : IsUnit A.det) (h0 : IsZeroFixingMatrix A) :
    IsZeroFixingMatrix A⁻¹ ∧ A⁻¹ 0 0 = (A 0 0)⁻¹ ∧ A⁻¹ 1 1 = (A 1 1)⁻¹ := by
  obtain ⟨h00, h11⟩ := zeroFixingMatrix_diag_ne_zero hA h0
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have h01_eq : (A⁻¹ * A) 0 1 = 0 := by rw [hmul]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_two, h0, mul_zero, zero_add] at h01_eq
  have hinv01 : A⁻¹ 0 1 = 0 := (mul_eq_zero.mp h01_eq).resolve_right h11
  have h00_eq : (A⁻¹ * A) 0 0 = 1 := by rw [hmul]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_two, hinv01, zero_mul, add_zero] at h00_eq
  have hinv00 : A⁻¹ 0 0 = (A 0 0)⁻¹ := by
    apply mul_right_cancel₀ h00
    rw [h00_eq, inv_mul_cancel₀ h00]
  have h11_eq : (A⁻¹ * A) 1 1 = 1 := by rw [hmul]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_two, h0, mul_zero, zero_add] at h11_eq
  have hinv11 : A⁻¹ 1 1 = (A 1 1)⁻¹ := by
    apply mul_right_cancel₀ h11
    rw [h11_eq, inv_mul_cancel₀ h11]
  exact ⟨hinv01, hinv00, hinv11⟩

lemma isZeroFixingMatrix_iff_projEquiv {F_fld : Type*} [Field F_fld]
    {A : Matrix (Fin 2) (Fin 2) F_fld} (hA : IsUnit A.det) :
    IsZeroFixingMatrix A ↔ ProjEquiv (A *ᵥ ![0, 1]) ![0, 1] := by
  constructor
  · intro h0
    obtain ⟨_, h11⟩ := zeroFixingMatrix_diag_ne_zero hA h0
    refine ⟨Units.mk0 (A 1 1)⁻¹ (inv_ne_zero h11), ?_⟩
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, (show A 0 1 = 0 from h0)]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv_mul_cancel₀ h11]
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left c.ne_zero

/-- Conjugacy equivalence of binary homogeneous endomorphisms under the basepoint-fixing subgroup
$\mathrm{Stab}_0(\mathrm{PGL}_2(K)) \cong \mathrm{Aut}_0(\mathbb{P}^1_K)$ (`A 0 1 = 0`). -/
def StabZeroConjEquiv {K : Type*} [Field K] {d : ℕ}
    (F G : HomogEndo K 1 d) : Prop :=
  ∃ (A : Matrix (Fin 2) (Fin 2) K) (hA : IsUnit A.det),
    IsZeroFixingMatrix A ∧ HomogEndo.ProjEquiv (F.conj A hA) G

lemma stabZeroConjEquiv_imp_pglConjEquiv {K : Type*} [Field K] {d : ℕ}
    {F G : HomogEndo K 1 d} (h : StabZeroConjEquiv F G) :
    HomogEndo.PGLConjEquiv F G := by
  rcases h with ⟨A, hA, _, hproj⟩
  exact ⟨A, hA, hproj⟩

lemma stabZeroConjEquiv_refl {K : Type*} [Field K] {d : ℕ} (F : HomogEndo K 1 d) :
    StabZeroConjEquiv F F := by
  have h1 : IsUnit (1 : Matrix (Fin 2) (Fin 2) K).det := by simp
  refine ⟨1, h1, isZeroFixingMatrix_one, 1, fun i => ?_⟩
  have hone_inv : (1 : Matrix (Fin 2) (Fin 2) K)⁻¹ = 1 := by simp
  simp only [Units.val_one, MvPolynomial.C_1, one_mul, HomogEndo.conj, hone_inv]
  rw [Finset.sum_eq_single i]
  · have hlin :
        (fun k : Fin 2 => ∑ l : Fin 2,
          MvPolynomial.C ((1 : Matrix (Fin 2) (Fin 2) K) k l) * MvPolynomial.X l) =
          MvPolynomial.X := by
      ext k
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact False.elim (h (Finset.mem_univ k))
    rw [hlin, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply_eq, MvPolynomial.C_1,
      one_mul]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact False.elim (h (Finset.mem_univ i))

lemma stabZeroConjEquiv_symm {K : Type*} [Field K] {d : ℕ}
    {F G : HomogEndo K 1 d} (h : StabZeroConjEquiv F G) :
    StabZeroConjEquiv G F := by
  rcases h with ⟨A, hA, h0, u, hu⟩
  have hA_inv_det : IsUnit (A⁻¹).det := by
    have h1 : (A⁻¹ * A).det = 1 := by rw [Matrix.nonsing_inv_mul A hA, Matrix.det_one]
    rw [Matrix.det_mul] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have h0_inv : IsZeroFixingMatrix A⁻¹ := (isZeroFixingMatrix_inv hA h0).1
  refine ⟨A⁻¹, hA_inv_det, h0_inv, u⁻¹, fun i => ?_⟩
  have hG_smul : G = (F.conj A hA).smul (u : K) := by
    apply HomogEndo.ext; intro j; exact hu j
  rw [hG_smul, HomogEndo.smul_conj, HomogEndo.conj_conj A A⁻¹ hA hA_inv_det]
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hconj1 : F.conj (A * A⁻¹) (by rw [Matrix.det_mul]; exact hA.mul hA_inv_det) = F := by
    have hdet1 : IsUnit (1 : Matrix (Fin 2) (Fin 2) K).det := by simp
    have heq : F.conj (A * A⁻¹) (by rw [Matrix.det_mul]; exact hA.mul hA_inv_det) = F.conj 1 hdet1 :=
      (show ∀ (M₁ M₂ : Matrix (Fin 2) (Fin 2) K) (h₁ : IsUnit M₁.det) (h₂ : IsUnit M₂.det),
        M₁ = M₂ → F.conj M₁ h₁ = F.conj M₂ h₂ from by rintro _ _ _ _ rfl; rfl) _ _ _ _ hmul
    rw [heq]
    apply HomogEndo.ext; intro j
    have hone_inv : (1 : Matrix (Fin 2) (Fin 2) K)⁻¹ = 1 := by simp
    simp only [HomogEndo.conj, hone_inv]
    rw [Finset.sum_eq_single j]
    · have hlin :
          (fun k : Fin 2 => ∑ l : Fin 2,
            MvPolynomial.C ((1 : Matrix (Fin 2) (Fin 2) K) k l) * MvPolynomial.X l) =
            MvPolynomial.X := by
        ext k; rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact False.elim (h (Finset.mem_univ k))
      rw [hlin, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply_eq, MvPolynomial.C_1,
        one_mul]
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  rw [hconj1]
  dsimp only [HomogEndo.smul]
  rw [← mul_assoc, ← MvPolynomial.C_mul, Units.inv_mul, MvPolynomial.C_1, one_mul]

lemma stabZeroConjEquiv_trans {K : Type*} [Field K] {d : ℕ}
    {F G H : HomogEndo K 1 d}
    (h1 : StabZeroConjEquiv F G) (h2 : StabZeroConjEquiv G H) :
    StabZeroConjEquiv F H := by
  rcases h1 with ⟨A, hA, hA0, u1, hu1⟩
  rcases h2 with ⟨B, hB, hB0, u2, hu2⟩
  have hAB : IsUnit (A * B).det := by rw [Matrix.det_mul]; exact hA.mul hB
  refine ⟨A * B, hAB, isZeroFixingMatrix_mul hA0 hB0, u2 * u1, fun i => ?_⟩
  have hG : G = (F.conj A hA).smul (u1 : K) := by
    apply HomogEndo.ext; intro j; exact hu1 j
  have hi := hu2 i
  rw [hG, HomogEndo.smul_conj, HomogEndo.conj_conj] at hi
  rw [hi]
  dsimp only [HomogEndo.smul]
  rw [← mul_assoc, ← MvPolynomial.C_mul]; rfl

/-- Explicit monomial decomposition of any homogeneous degree-$3$ binary polynomial over `R`. -/
lemma isHomogeneous_three_eq {R : Type*} [CommRing R] {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous 3) :
    p =
      MvPolynomial.C ((dehomogHom R p).coeff 3) * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C ((dehomogHom R p).coeff 2) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C ((dehomogHom R p).coeff 1) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C ((dehomogHom R p).coeff 0) * MvPolynomial.X 1 ^ 3 := by
  have hrhs_hom :
      (MvPolynomial.C ((dehomogHom R p).coeff 3) * MvPolynomial.X (0 : Fin 2) ^ 3 +
        MvPolynomial.C ((dehomogHom R p).coeff 2) * MvPolynomial.X (0 : Fin 2) ^ 2 *
          MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C ((dehomogHom R p).coeff 1) * MvPolynomial.X (0 : Fin 2) *
          MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C ((dehomogHom R p).coeff 0) * MvPolynomial.X (1 : Fin 2) ^ 3).IsHomogeneous
        3 := by
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X R 0
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X R 1
    have hX0_3 : (MvPolynomial.X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
      simpa using hX0.pow 3
    have hX0_2 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
      simpa using hX0.pow 2
    have hX1_3 : (MvPolynomial.X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
      simpa using hX1.pow 3
    have hX1_2 : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
      simpa using hX1.pow 2
    have h3 := hX0_3.C_mul ((dehomogHom R p).coeff 3)
    have h2 := (hX0_2.C_mul ((dehomogHom R p).coeff 2)).mul hX1
    have h1 := (hX0.C_mul ((dehomogHom R p).coeff 1)).mul hX1_2
    have h0 := hX1_3.C_mul ((dehomogHom R p).coeff 0)
    exact ((h3.add h2).add h1).add h0
  refine eq_of_isHomogeneous_of_dehomogHom_eq hp hrhs_hom ?_
  ext j
  have hdeg : (dehomogHom R p).natDegree ≤ 3 := natDegree_dehomogHom_le hp
  simp only [map_add, map_mul, map_pow, dehomogHom_C, dehomogHom_X_zero, dehomogHom_X_one,
    one_pow, mul_one, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases hj3 : j ≤ 3
  · interval_cases j <;> simp
  · have hvan : (dehomogHom R p).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    have hj2 : j ≠ 2 := by omega
    have hj3' : j ≠ 3 := by omega
    simp [hvan, hj0, hj2, hj3', Ne.symm hj1]

/-- Explicit monomial decomposition of any homogeneous degree-$4$ binary polynomial over `R`. -/
lemma isHomogeneous_four_eq {R : Type*} [CommRing R] {W : MvPolynomial (Fin 2) R}
    (hW : W.IsHomogeneous 4) :
    W =
      MvPolynomial.C ((dehomogHom R W).coeff 4) * MvPolynomial.X 0 ^ 4 +
      MvPolynomial.C ((dehomogHom R W).coeff 3) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
      MvPolynomial.C ((dehomogHom R W).coeff 2) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C ((dehomogHom R W).coeff 1) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
      MvPolynomial.C ((dehomogHom R W).coeff 0) * MvPolynomial.X 1 ^ 4 := by
  have hrhs_hom :
      (MvPolynomial.C ((dehomogHom R W).coeff 4) * MvPolynomial.X (0 : Fin 2) ^ 4 +
        MvPolynomial.C ((dehomogHom R W).coeff 3) * MvPolynomial.X (0 : Fin 2) ^ 3 *
          MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C ((dehomogHom R W).coeff 2) * MvPolynomial.X (0 : Fin 2) ^ 2 *
          MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C ((dehomogHom R W).coeff 1) * MvPolynomial.X (0 : Fin 2) *
          MvPolynomial.X (1 : Fin 2) ^ 3 +
        MvPolynomial.C ((dehomogHom R W).coeff 0) * MvPolynomial.X (1 : Fin 2) ^ 4).IsHomogeneous
        4 := by
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X R 0
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X R 1
    have hX0_4 : (MvPolynomial.X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) R).IsHomogeneous 4 := by
      simpa using hX0.pow 4
    have hX0_3 : (MvPolynomial.X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
      simpa using hX0.pow 3
    have hX0_2 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
      simpa using hX0.pow 2
    have hX1_4 : (MvPolynomial.X (1 : Fin 2) ^ 4 : MvPolynomial (Fin 2) R).IsHomogeneous 4 := by
      simpa using hX1.pow 4
    have hX1_3 : (MvPolynomial.X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
      simpa using hX1.pow 3
    have hX1_2 : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
      simpa using hX1.pow 2
    have h4 := hX0_4.C_mul ((dehomogHom R W).coeff 4)
    have h3 := (hX0_3.C_mul ((dehomogHom R W).coeff 3)).mul hX1
    have h2 := (hX0_2.C_mul ((dehomogHom R W).coeff 2)).mul hX1_2
    have h1 := (hX0.C_mul ((dehomogHom R W).coeff 1)).mul hX1_3
    have h0 := hX1_4.C_mul ((dehomogHom R W).coeff 0)
    exact (((h4.add h3).add h2).add h1).add h0
  refine eq_of_isHomogeneous_of_dehomogHom_eq hW hrhs_hom ?_
  ext j
  have hdeg : (dehomogHom R W).natDegree ≤ 4 := natDegree_dehomogHom_le hW
  simp only [map_add, map_mul, map_pow, dehomogHom_C, dehomogHom_X_zero, dehomogHom_X_one,
    one_pow, mul_one, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases hj4 : j ≤ 4
  · interval_cases j <;> simp
  · have hvan : (dehomogHom R W).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    have hj2 : j ≠ 2 := by omega
    have hj3 : j ≠ 3 := by omega
    have hj4' : j ≠ 4 := by omega
    simp [hvan, hj0, hj2, hj3, hj4', Ne.symm hj1]

/-- A binary homogeneous endomorphism `F` fixes `[0 : 1]` (`z = 0` in affine coordinate `z = X_0 / X_1`)
with fixed-point multiplier `lam` when `f_0(0) = 0` and `f_0'(0) = lam * f_1(0)`. When
`homogResultant F ≠ 0`, `f_1(0) ≠ 0` holds automatically so `(f_0 / f_1)'(0) = f_0'(0) / f_1(0) = lam`. -/
def FixesZeroWithMultiplier {R : Type*} [CommRing R] {d : ℕ}
    (F : HomogEndo R 1 d) (lam : R) : Prop :=
  (dehomogHom R (F.coords 0)).coeff 0 = 0 ∧
  (dehomogHom R (F.coords 0)).coeff 1 = lam * (dehomogHom R (F.coords 1)).coeff 0

lemma eval_zero_one_eq_coeff_zero {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval ![0, 1] p = (dehomogHom R p).coeff 0 := by
  rw [← eval_dehomogHom p 0, Polynomial.coeff_zero_eq_eval_zero]

lemma fixesZeroWithMultiplier_eval_and_ratio {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {F : HomogEndo K 1 d} (hres : homogResultant F ≠ 0) {lam : K}
    (hfix : FixesZeroWithMultiplier F lam) :
    F.eval ![0, 1] 0 = 0 ∧
    F.eval ![0, 1] 1 ≠ 0 ∧
    ProjEquiv (F.eval ![0, 1]) ![0, 1] ∧
    (dehomogHom K (F.coords 0)).coeff 1 / (dehomogHom K (F.coords 1)).coeff 0 = lam := by
  have hev0 : F.eval ![0, 1] 0 = 0 := by
    change MvPolynomial.eval ![0, 1] (F.coords 0) = 0
    rw [eval_zero_one_eq_coeff_zero, hfix.1]
  have hpt_ne : (![0, 1] : Fin 2 → K) ≠ 0 := by
    intro h; have := congrFun h 1; norm_num at this
  have hFev_ne : F.eval ![0, 1] ≠ 0 := by
    have hmap := homogResultant_ne_zero_imp_eval_ne_zero (E := K) hd hres hpt_ne
    intro hzero
    apply hmap
    ext i
    have hi := congrFun hzero i
    simpa [HomogEndo.eval, HomogEndo.map] using hi
  have hev1 : F.eval ![0, 1] 1 ≠ 0 := by
    intro h1
    apply hFev_ne
    ext i; fin_cases i
    · exact hev0
    · exact h1
  have hc10 : (dehomogHom K (F.coords 1)).coeff 0 ≠ 0 := by
    rw [← eval_zero_one_eq_coeff_zero]; exact hev1
  refine ⟨hev0, hev1, ⟨Units.mk0 (F.eval ![0, 1] 1)⁻¹ (inv_ne_zero hev1), ?_⟩, ?_⟩
  · ext i; fin_cases i
    · simp [hev0]
    · simp [inv_mul_cancel₀ hev1]
  · rw [hfix.2, mul_div_cancel_right₀ _ hc10]

lemma fixesZeroWithMultiplier_map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) {F : HomogEndo R 1 d} {lam : R}
    (h : FixesZeroWithMultiplier F lam) :
    FixesZeroWithMultiplier (F.map φ) (φ lam) := by
  rcases h with ⟨h0, h1⟩
  constructor
  · change (dehomogHom S (MvPolynomial.map φ (F.coords 0))).coeff 0 = 0
    rw [← dehomogHom_map, Polynomial.coeff_map, h0, map_zero]
  · change (dehomogHom S (MvPolynomial.map φ (F.coords 0))).coeff 1 =
      φ lam * (dehomogHom S (MvPolynomial.map φ (F.coords 1))).coeff 0
    rw [← dehomogHom_map, ← dehomogHom_map, Polynomial.coeff_map, Polynomial.coeff_map,
      h1, map_mul]

lemma fixesZeroWithMultiplier_congr_projEquiv {K : Type*} [Field K] {d : ℕ}
    {F G : HomogEndo K 1 d} (hFG : HomogEndo.ProjEquiv F G) {lam : K} :
    FixesZeroWithMultiplier F lam ↔ FixesZeroWithMultiplier G lam := by
  have hdir : ∀ {F₁ G₁ : HomogEndo K 1 d}, HomogEndo.ProjEquiv F₁ G₁ →
      FixesZeroWithMultiplier F₁ lam → FixesZeroWithMultiplier G₁ lam := by
    rintro F₁ G₁ ⟨u, hu⟩ ⟨h0, h1⟩
    constructor
    · rw [hu 0, map_mul, dehomogHom_C, Polynomial.coeff_C_mul, h0, mul_zero]
    · rw [hu 0, hu 1, map_mul, map_mul, dehomogHom_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, h1]
      ring
  exact ⟨hdir hFG, hdir hFG.symm⟩

/-- Invariance of `FixesZeroWithMultiplier` for degree-$3$ binary endomorphisms under conjugation
by any basepoint-fixing matrix `A ∈ Stab_0(GL_2(K))` (`A 0 1 = 0`). -/
lemma fixesZeroWithMultiplier_conj_three {K : Type*} [Field K]
    {F : HomogEndo K 1 3} {A : Matrix (Fin 2) (Fin 2) K} (hA : IsUnit A.det)
    (h0 : IsZeroFixingMatrix A) {lam : K}
    (hfix : FixesZeroWithMultiplier F lam) :
    FixesZeroWithMultiplier (F.conj A hA) lam := by
  obtain ⟨ha0, he0⟩ := zeroFixingMatrix_diag_ne_zero hA h0
  obtain ⟨hinv01, hinv00, hinv11⟩ := isZeroFixingMatrix_inv hA h0
  have hA01 : A 0 1 = 0 := h0
  have hinv01' : A⁻¹ 0 1 = 0 := hinv01
  have hF0 := isHomogeneous_three_eq (F.isHomog 0)
  have hF1 := isHomogeneous_three_eq (F.isHomog 1)
  rcases hfix with ⟨hc00, hc01⟩
  constructor
  · rw [← eval_zero_one_eq_coeff_zero]
    change (F.conj A hA).eval ![0, 1] 0 = 0
    rw [HomogEndo.eval_conj]
    have hAv : A *ᵥ ![0, 1] = ![0, A 1 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA01]
    have hsmul : (![0, A 1 1] : Fin 2 → K) = (A 1 1) • ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hAv, hsmul, HomogEndo.eval_smul_vec F (A 1 1) ![0, 1]]
    have hF0_ev : F.eval ![0, 1] 0 = 0 := by
      change MvPolynomial.eval ![0, 1] (F.coords 0) = 0
      rw [eval_zero_one_eq_coeff_zero, hc00]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hinv01', hF0_ev]
  · -- Compute `(dehomogHom K ((F.conj A hA).coords 1)).coeff 0` via `eval ![0, 1]`
    have _ := hF1
    have h1_c0 :
        (dehomogHom K ((F.conj A hA).coords 1)).coeff 0 =
          (A 1 1) ^ 2 * (dehomogHom K (F.coords 1)).coeff 0 := by
      rw [← eval_zero_one_eq_coeff_zero]
      change (F.conj A hA).eval ![0, 1] 1 = _
      rw [HomogEndo.eval_conj]
      have hAv : A *ᵥ ![0, 1] = (A 1 1) • ![0, 1] := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA01]
      rw [hAv, HomogEndo.eval_smul_vec F (A 1 1) ![0, 1]]
      have hF0_ev : F.eval ![0, 1] 0 = 0 := by
        change MvPolynomial.eval ![0, 1] (F.coords 0) = 0
        rw [eval_zero_one_eq_coeff_zero, hc00]
      have hF1_ev : F.eval ![0, 1] 1 = (dehomogHom K (F.coords 1)).coeff 0 :=
        eval_zero_one_eq_coeff_zero (F.coords 1)
      dsimp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, hF0_ev, hF1_ev, mul_zero, zero_add, hinv11]
      field_simp [he0]
    -- Compute `(dehomogHom K ((F.conj A hA).coords 0)).coeff 1` directly from `hF0`
    have h0_c1 :
        (dehomogHom K ((F.conj A hA).coords 0)).coeff 1 =
          (A 1 1) ^ 2 * (dehomogHom K (F.coords 0)).coeff 1 := by
      have hconj0 :
          (F.conj A hA).coords 0 =
            MvPolynomial.C ((A 0 0)⁻¹) *
              MvPolynomial.bind₁
                ![MvPolynomial.C (A 0 0) * MvPolynomial.X (0 : Fin 2),
                  MvPolynomial.C (A 1 0) * MvPolynomial.X (0 : Fin 2) +
                    MvPolynomial.C (A 1 1) * MvPolynomial.X (1 : Fin 2)]
                (F.coords 0) := by
        change (∑ j : Fin 2, MvPolynomial.C (A⁻¹ 0 j) *
          MvPolynomial.bind₁
            (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l)
            (F.coords j)) = _
        rw [Fin.sum_univ_two, hinv01', MvPolynomial.C_0, zero_mul, add_zero, hinv00]
        have hlin :
            (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l) =
              ![MvPolynomial.C (A 0 0) * MvPolynomial.X (0 : Fin 2),
                MvPolynomial.C (A 1 0) * MvPolynomial.X (0 : Fin 2) +
                  MvPolynomial.C (A 1 1) * MvPolynomial.X (1 : Fin 2)] := by
          ext k
          rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;>
            simp [Fin.sum_univ_two, hA01]
        rw [hlin]
      rw [hconj0]
      conv_lhs => rw [hF0]
      simp only [hc00, MvPolynomial.C_0, zero_mul, add_zero,
        map_add, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        dehomogHom_C, dehomogHom_X_zero, dehomogHom_X_one, mul_one]
      have hpoly :
          Polynomial.C (A 0 0)⁻¹ *
            (Polynomial.C ((dehomogHom K (F.coords 0)).coeff 3) *
                (Polynomial.C (A 0 0) * Polynomial.X) ^ 3 +
              Polynomial.C ((dehomogHom K (F.coords 0)).coeff 2) *
                (Polynomial.C (A 0 0) * Polynomial.X) ^ 2 *
                (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) +
              Polynomial.C ((dehomogHom K (F.coords 0)).coeff 1) *
                (Polynomial.C (A 0 0) * Polynomial.X) *
                (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) ^ 2) =
            Polynomial.C ((A 0 0)⁻¹ * (dehomogHom K (F.coords 0)).coeff 3 * (A 0 0) ^ 3 +
                (A 0 0)⁻¹ * (dehomogHom K (F.coords 0)).coeff 2 * (A 0 0) ^ 2 * A 1 0 +
                (A 0 0)⁻¹ * (dehomogHom K (F.coords 0)).coeff 1 * A 0 0 * (A 1 0) ^ 2) *
              Polynomial.X ^ 3 +
            Polynomial.C ((A 0 0)⁻¹ * (dehomogHom K (F.coords 0)).coeff 2 * (A 0 0) ^ 2 * A 1 1 +
                2 * (A 0 0)⁻¹ * (dehomogHom K (F.coords 0)).coeff 1 * A 0 0 * A 1 0 * A 1 1) *
              Polynomial.X ^ 2 +
            Polynomial.C ((A 0 0)⁻¹ * (dehomogHom K (F.coords 0)).coeff 1 * A 0 0 * (A 1 1) ^ 2) *
              Polynomial.X := by
        simp only [map_add, map_mul, map_pow, Polynomial.C_ofNat]
        ring
      rw [hpoly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_one, mul_one]
      have h13 : (1 : ℕ) ≠ 3 := by decide
      have h12 : (1 : ℕ) ≠ 2 := by decide
      simp only [h13, h12, ↓reduceIte, mul_zero, zero_add]
      field_simp [ha0]
    rw [h0_c1, h1_c0, hc01]
    ring

lemma fixesZeroWithMultiplier_stabZeroConjEquiv_iff {K : Type*} [Field K]
    {F G : HomogEndo K 1 3} (hFG : StabZeroConjEquiv F G) {lam : K} :
    FixesZeroWithMultiplier F lam ↔ FixesZeroWithMultiplier G lam := by
  constructor
  · intro hF
    rcases hFG with ⟨A, hA, h0, hproj⟩
    exact (fixesZeroWithMultiplier_congr_projEquiv hproj).mp
      (fixesZeroWithMultiplier_conj_three hA h0 hF)
  · intro hG
    rcases stabZeroConjEquiv_symm hFG with ⟨A, hA, h0, hproj⟩
    exact (fixesZeroWithMultiplier_congr_projEquiv hproj).mp
      (fixesZeroWithMultiplier_conj_three hA h0 hG)

/-! ## Section 2: Homogeneous Wronskian, Binary Quartic Critical Discriminant & Minimal Critical Discriminant -/

/-- Homogeneous Wronskian (Jacobian determinant)
`∂₀ F₀ · ∂₁ F₁ - ∂₁ F₀ · ∂₀ F₁` of a binary homogeneous endomorphism `F = (F₀, F₁)`. -/
noncomputable def homogWronskian {R : Type*} [CommRing R] {d : ℕ}
    (F : HomogEndo R 1 d) : MvPolynomial (Fin 2) R :=
  MvPolynomial.pderiv (0 : Fin 2) (F.coords 0) *
    MvPolynomial.pderiv (1 : Fin 2) (F.coords 1) -
  MvPolynomial.pderiv (1 : Fin 2) (F.coords 0) *
    MvPolynomial.pderiv (0 : Fin 2) (F.coords 1)

private lemma pderiv_zero_homog_three {R : Type*} [CommRing R]
    (a3 a2 a1 a0 : R) :
    MvPolynomial.pderiv (0 : Fin 2)
      (MvPolynomial.C a3 * MvPolynomial.X (0 : Fin 2) ^ 3 +
        MvPolynomial.C a2 * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C a1 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C a0 * MvPolynomial.X (1 : Fin 2) ^ 3) =
      MvPolynomial.C (3 * a3) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (2 * a2) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C a1 * MvPolynomial.X 1 ^ 2 := by
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h10, smul_eq_mul,
    MvPolynomial.C_mul, map_ofNat]
  ring

private lemma pderiv_one_homog_three {R : Type*} [CommRing R]
    (a3 a2 a1 a0 : R) :
    MvPolynomial.pderiv (1 : Fin 2)
      (MvPolynomial.C a3 * MvPolynomial.X (0 : Fin 2) ^ 3 +
        MvPolynomial.C a2 * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C a1 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C a0 * MvPolynomial.X (1 : Fin 2) ^ 3) =
      MvPolynomial.C a2 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (2 * a1) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (3 * a0) * MvPolynomial.X 1 ^ 2 := by
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h01, smul_eq_mul,
    MvPolynomial.C_mul, map_ofNat]
  ring

/-- Explicit binary quartic expansion of `homogWronskian F` for any degree-$3$ endomorphism `F`. -/
lemma homogWronskian_three_eq {R : Type*} [CommRing R] (F : HomogEndo R 1 3) :
    homogWronskian F =
      MvPolynomial.C
        (3 * ((dehomogHom R (F.coords 0)).coeff 3 * (dehomogHom R (F.coords 1)).coeff 2 -
          (dehomogHom R (F.coords 0)).coeff 2 * (dehomogHom R (F.coords 1)).coeff 3)) *
        MvPolynomial.X 0 ^ 4 +
      MvPolynomial.C
        (6 * ((dehomogHom R (F.coords 0)).coeff 3 * (dehomogHom R (F.coords 1)).coeff 1 -
          (dehomogHom R (F.coords 0)).coeff 1 * (dehomogHom R (F.coords 1)).coeff 3)) *
        MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
      MvPolynomial.C
        (9 * ((dehomogHom R (F.coords 0)).coeff 3 * (dehomogHom R (F.coords 1)).coeff 0 -
          (dehomogHom R (F.coords 0)).coeff 0 * (dehomogHom R (F.coords 1)).coeff 3) +
          3 * ((dehomogHom R (F.coords 0)).coeff 2 * (dehomogHom R (F.coords 1)).coeff 1 -
          (dehomogHom R (F.coords 0)).coeff 1 * (dehomogHom R (F.coords 1)).coeff 2)) *
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C
        (6 * ((dehomogHom R (F.coords 0)).coeff 2 * (dehomogHom R (F.coords 1)).coeff 0 -
          (dehomogHom R (F.coords 0)).coeff 0 * (dehomogHom R (F.coords 1)).coeff 2)) *
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
      MvPolynomial.C
        (3 * ((dehomogHom R (F.coords 0)).coeff 1 * (dehomogHom R (F.coords 1)).coeff 0 -
          (dehomogHom R (F.coords 0)).coeff 0 * (dehomogHom R (F.coords 1)).coeff 1)) *
        MvPolynomial.X 1 ^ 4 := by
  dsimp only [homogWronskian]
  conv_lhs =>
    rw [isHomogeneous_three_eq (F.isHomog 0), isHomogeneous_three_eq (F.isHomog 1)]
  rw [pderiv_zero_homog_three, pderiv_one_homog_three,
    pderiv_one_homog_three, pderiv_zero_homog_three]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  ring

lemma isHomogeneous_homogWronskian_three {R : Type*} [CommRing R] (F : HomogEndo R 1 3) :
    (homogWronskian F).IsHomogeneous 4 := by
  rw [homogWronskian_three_eq F]
  have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 0
  have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 1
  have hX0_4 : (MvPolynomial.X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) R).IsHomogeneous 4 := by
    simpa using hX0.pow 4
  have hX0_3 : (MvPolynomial.X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
    simpa using hX0.pow 3
  have hX0_2 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
    simpa using hX0.pow 2
  have hX1_4 : (MvPolynomial.X (1 : Fin 2) ^ 4 : MvPolynomial (Fin 2) R).IsHomogeneous 4 := by
    simpa using hX1.pow 4
  have hX1_3 : (MvPolynomial.X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
    simpa using hX1.pow 3
  have hX1_2 : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 := by
    simpa using hX1.pow 2
  have h4 := hX0_4.C_mul
    (3 * ((dehomogHom R (F.coords 0)).coeff 3 * (dehomogHom R (F.coords 1)).coeff 2 -
      (dehomogHom R (F.coords 0)).coeff 2 * (dehomogHom R (F.coords 1)).coeff 3))
  have h3 := (hX0_3.C_mul
    (6 * ((dehomogHom R (F.coords 0)).coeff 3 * (dehomogHom R (F.coords 1)).coeff 1 -
      (dehomogHom R (F.coords 0)).coeff 1 * (dehomogHom R (F.coords 1)).coeff 3))).mul hX1
  have h2 := (hX0_2.C_mul
    (9 * ((dehomogHom R (F.coords 0)).coeff 3 * (dehomogHom R (F.coords 1)).coeff 0 -
      (dehomogHom R (F.coords 0)).coeff 0 * (dehomogHom R (F.coords 1)).coeff 3) +
      3 * ((dehomogHom R (F.coords 0)).coeff 2 * (dehomogHom R (F.coords 1)).coeff 1 -
      (dehomogHom R (F.coords 0)).coeff 1 * (dehomogHom R (F.coords 1)).coeff 2))).mul hX1_2
  have h1 := (hX0.C_mul
    (6 * ((dehomogHom R (F.coords 0)).coeff 2 * (dehomogHom R (F.coords 1)).coeff 0 -
      (dehomogHom R (F.coords 0)).coeff 0 * (dehomogHom R (F.coords 1)).coeff 2))).mul hX1_3
  have h0 := hX1_4.C_mul
    (3 * ((dehomogHom R (F.coords 0)).coeff 1 * (dehomogHom R (F.coords 1)).coeff 0 -
      (dehomogHom R (F.coords 0)).coeff 0 * (dehomogHom R (F.coords 1)).coeff 1))
  exact (((h4.add h3).add h2).add h1).add h0

lemma homogWronskian_smul_three {R : Type*} [CommRing R] (c : R) (F : HomogEndo R 1 3) :
    homogWronskian (F.smul c) = MvPolynomial.C (c ^ 2) * homogWronskian F := by
  have hsm : ∀ (i : Fin 2) (k : ℕ),
      (dehomogHom R ((F.smul c).coords i)).coeff k =
        c * (dehomogHom R (F.coords i)).coeff k := by
    intro i k
    change (dehomogHom R (MvPolynomial.C c * F.coords i)).coeff k = _
    rw [map_mul, dehomogHom_C, Polynomial.coeff_C_mul]
  rw [homogWronskian_three_eq (F.smul c), homogWronskian_three_eq F]
  simp only [hsm, map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- Weight-$4$ $\mathrm{SL}_2$-invariant `I(W)` of a binary quartic `W`. -/
noncomputable def quarticInvI {R : Type*} [CommRing R] (W : MvPolynomial (Fin 2) R) : R :=
  let c := fun k => (dehomogHom R W).coeff k
  12 * c 4 * c 0 - 3 * c 3 * c 1 + (c 2) ^ 2

/-- Weight-$6$ $\mathrm{SL}_2$-invariant `J(W)` of a binary quartic `W`. -/
noncomputable def quarticInvJ {R : Type*} [CommRing R] (W : MvPolynomial (Fin 2) R) : R :=
  let c := fun k => (dehomogHom R W).coeff k
  72 * c 4 * c 2 * c 0 + 9 * c 3 * c 2 * c 1 -
    27 * c 4 * (c 1) ^ 2 - 27 * c 0 * (c 3) ^ 2 - 2 * (c 2) ^ 3

/-- Classical $\mathbb{Z}$-polynomial discriminant $\Delta_4(W)$ of a homogeneous binary quartic
`W(X_0, X_1) = c_4 X_0^4 + c_3 X_0^3 X_1 + c_2 X_0^2 X_1^2 + c_1 X_0 X_1^3 + c_0 X_1^4`. -/
noncomputable def binaryQuarticDiscr {R : Type*} [CommRing R] (W : MvPolynomial (Fin 2) R) : R :=
  let c := fun k => (dehomogHom R W).coeff k
  256 * (c 4) ^ 3 * (c 0) ^ 3 -
    192 * (c 4) ^ 2 * c 3 * c 1 * (c 0) ^ 2 -
    128 * (c 4) ^ 2 * (c 2) ^ 2 * (c 0) ^ 2 +
    144 * (c 4) ^ 2 * c 2 * (c 1) ^ 2 * c 0 -
    27 * (c 4) ^ 2 * (c 1) ^ 4 +
    144 * c 4 * (c 3) ^ 2 * c 2 * (c 0) ^ 2 -
    6 * c 4 * (c 3) ^ 2 * (c 1) ^ 2 * c 0 -
    80 * c 4 * c 3 * (c 2) ^ 2 * c 1 * c 0 +
    18 * c 4 * c 3 * c 2 * (c 1) ^ 3 +
    16 * c 4 * (c 2) ^ 4 * c 0 -
    4 * c 4 * (c 2) ^ 3 * (c 1) ^ 2 -
    27 * (c 3) ^ 4 * (c 0) ^ 2 +
    18 * (c 3) ^ 3 * c 2 * c 1 * c 0 -
    4 * (c 3) ^ 3 * (c 1) ^ 3 -
    4 * (c 3) ^ 2 * (c 2) ^ 3 * c 0 +
    (c 3) ^ 2 * (c 2) ^ 2 * (c 1) ^ 2

/-- Classical syzygy `27 * Δ₄(W) = 4 * I(W)³ - J(W)²` over any commutative ring `R`. -/
lemma twenty_seven_mul_binaryQuarticDiscr {R : Type*} [CommRing R]
    (W : MvPolynomial (Fin 2) R) :
    27 * binaryQuarticDiscr W = 4 * (quarticInvI W) ^ 3 - (quarticInvJ W) ^ 2 := by
  dsimp only [binaryQuarticDiscr, quarticInvI, quarticInvJ]
  ring

lemma binaryQuarticDiscr_C_mul {R : Type*} [CommRing R] (s : R) (W : MvPolynomial (Fin 2) R) :
    binaryQuarticDiscr (MvPolynomial.C s * W) = s ^ 6 * binaryQuarticDiscr W := by
  dsimp only [binaryQuarticDiscr]
  simp only [map_mul, dehomogHom_C, Polynomial.coeff_C_mul]
  ring

private lemma coeff_dehomogHom_bind₁_four {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) {W : MvPolynomial (Fin 2) R} (hW : W.IsHomogeneous 4) :
    let c := fun k => (dehomogHom R W).coeff k
    let WA := MvPolynomial.bind₁
      (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l) W
    dehomogHom R WA =
      Polynomial.C (c 4) * (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) ^ 4 +
      Polynomial.C (c 3) * (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) ^ 3 *
        (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) +
      Polynomial.C (c 2) * (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) ^ 2 *
        (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) ^ 2 +
      Polynomial.C (c 1) * (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) *
        (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) ^ 3 +
      Polynomial.C (c 0) * (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) ^ 4 := by
  dsimp only
  conv_lhs => rw [isHomogeneous_four_eq hW]
  simp [Fin.sum_univ_two, map_add, map_mul, map_pow, MvPolynomial.bind₁_X_right]

lemma quarticInvI_bind₁ {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) {W : MvPolynomial (Fin 2) R} (hW : W.IsHomogeneous 4) :
    quarticInvI
      (MvPolynomial.bind₁
        (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l) W) =
      (A.det) ^ 4 * quarticInvI W := by
  have hexp := coeff_dehomogHom_bind₁_four A hW
  dsimp only at hexp
  let c := fun k => (dehomogHom R W).coeff k
  have hpoly :
      dehomogHom R
        (MvPolynomial.bind₁
          (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l) W) =
        Polynomial.C
          (c 4 * (A 0 0) ^ 4 + c 3 * (A 0 0) ^ 3 * A 1 0 +
            c 2 * (A 0 0) ^ 2 * (A 1 0) ^ 2 + c 1 * A 0 0 * (A 1 0) ^ 3 +
            c 0 * (A 1 0) ^ 4) * Polynomial.X ^ 4 +
        Polynomial.C
          (4 * c 4 * (A 0 0) ^ 3 * A 0 1 +
            c 3 * ((A 0 0) ^ 3 * A 1 1 + 3 * (A 0 0) ^ 2 * A 0 1 * A 1 0) +
            c 2 * (2 * (A 0 0) ^ 2 * A 1 0 * A 1 1 + 2 * A 0 0 * A 0 1 * (A 1 0) ^ 2) +
            c 1 * (3 * A 0 0 * (A 1 0) ^ 2 * A 1 1 + A 0 1 * (A 1 0) ^ 3) +
            4 * c 0 * (A 1 0) ^ 3 * A 1 1) * Polynomial.X ^ 3 +
        Polynomial.C
          (6 * c 4 * (A 0 0) ^ 2 * (A 0 1) ^ 2 +
            c 3 * (3 * (A 0 0) ^ 2 * A 0 1 * A 1 1 + 3 * A 0 0 * (A 0 1) ^ 2 * A 1 0) +
            c 2 * ((A 0 0) ^ 2 * (A 1 1) ^ 2 + 4 * A 0 0 * A 0 1 * A 1 0 * A 1 1 +
              (A 0 1) ^ 2 * (A 1 0) ^ 2) +
            c 1 * (3 * A 0 0 * A 1 0 * (A 1 1) ^ 2 + 3 * A 0 1 * (A 1 0) ^ 2 * A 1 1) +
            6 * c 0 * (A 1 0) ^ 2 * (A 1 1) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C
          (4 * c 4 * A 0 0 * (A 0 1) ^ 3 +
            c 3 * (3 * A 0 0 * (A 0 1) ^ 2 * A 1 1 + (A 0 1) ^ 3 * A 1 0) +
            c 2 * (2 * A 0 0 * A 0 1 * (A 1 1) ^ 2 + 2 * (A 0 1) ^ 2 * A 1 0 * A 1 1) +
            c 1 * (A 0 0 * (A 1 1) ^ 3 + 3 * A 0 1 * A 1 0 * (A 1 1) ^ 2) +
            4 * c 0 * A 1 0 * (A 1 1) ^ 3) * Polynomial.X +
        Polynomial.C
          (c 4 * (A 0 1) ^ 4 + c 3 * (A 0 1) ^ 3 * A 1 1 +
            c 2 * (A 0 1) ^ 2 * (A 1 1) ^ 2 + c 1 * A 0 1 * (A 1 1) ^ 3 +
            c 0 * (A 1 1) ^ 4) := by
    rw [hexp]
    simp only [c, map_add, map_mul, map_pow, Polynomial.C_ofNat]
    ring
  dsimp only [quarticInvI]
  rw [hpoly, Matrix.det_fin_two]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, c]
  norm_num
  ring

lemma quarticInvJ_bind₁ {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) {W : MvPolynomial (Fin 2) R} (hW : W.IsHomogeneous 4) :
    quarticInvJ
      (MvPolynomial.bind₁
        (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l) W) =
      (A.det) ^ 6 * quarticInvJ W := by
  have hexp := coeff_dehomogHom_bind₁_four A hW
  dsimp only at hexp
  let c := fun k => (dehomogHom R W).coeff k
  have hpoly :
      dehomogHom R
        (MvPolynomial.bind₁
          (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l) W) =
        Polynomial.C
          (c 4 * (A 0 0) ^ 4 + c 3 * (A 0 0) ^ 3 * A 1 0 +
            c 2 * (A 0 0) ^ 2 * (A 1 0) ^ 2 + c 1 * A 0 0 * (A 1 0) ^ 3 +
            c 0 * (A 1 0) ^ 4) * Polynomial.X ^ 4 +
        Polynomial.C
          (4 * c 4 * (A 0 0) ^ 3 * A 0 1 +
            c 3 * ((A 0 0) ^ 3 * A 1 1 + 3 * (A 0 0) ^ 2 * A 0 1 * A 1 0) +
            c 2 * (2 * (A 0 0) ^ 2 * A 1 0 * A 1 1 + 2 * A 0 0 * A 0 1 * (A 1 0) ^ 2) +
            c 1 * (3 * A 0 0 * (A 1 0) ^ 2 * A 1 1 + A 0 1 * (A 1 0) ^ 3) +
            4 * c 0 * (A 1 0) ^ 3 * A 1 1) * Polynomial.X ^ 3 +
        Polynomial.C
          (6 * c 4 * (A 0 0) ^ 2 * (A 0 1) ^ 2 +
            c 3 * (3 * (A 0 0) ^ 2 * A 0 1 * A 1 1 + 3 * A 0 0 * (A 0 1) ^ 2 * A 1 0) +
            c 2 * ((A 0 0) ^ 2 * (A 1 1) ^ 2 + 4 * A 0 0 * A 0 1 * A 1 0 * A 1 1 +
              (A 0 1) ^ 2 * (A 1 0) ^ 2) +
            c 1 * (3 * A 0 0 * A 1 0 * (A 1 1) ^ 2 + 3 * A 0 1 * (A 1 0) ^ 2 * A 1 1) +
            6 * c 0 * (A 1 0) ^ 2 * (A 1 1) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C
          (4 * c 4 * A 0 0 * (A 0 1) ^ 3 +
            c 3 * (3 * A 0 0 * (A 0 1) ^ 2 * A 1 1 + (A 0 1) ^ 3 * A 1 0) +
            c 2 * (2 * A 0 0 * A 0 1 * (A 1 1) ^ 2 + 2 * (A 0 1) ^ 2 * A 1 0 * A 1 1) +
            c 1 * (A 0 0 * (A 1 1) ^ 3 + 3 * A 0 1 * A 1 0 * (A 1 1) ^ 2) +
            4 * c 0 * A 1 0 * (A 1 1) ^ 3) * Polynomial.X +
        Polynomial.C
          (c 4 * (A 0 1) ^ 4 + c 3 * (A 0 1) ^ 3 * A 1 1 +
            c 2 * (A 0 1) ^ 2 * (A 1 1) ^ 2 + c 1 * A 0 1 * (A 1 1) ^ 3 +
            c 0 * (A 1 1) ^ 4) := by
    rw [hexp]
    simp only [c, map_add, map_mul, map_pow, Polynomial.C_ofNat]
    ring
  dsimp only [quarticInvJ]
  rw [hpoly, Matrix.det_fin_two]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, c]
  norm_num
  ring

lemma binaryQuarticDiscr_bind₁ {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) K) {W : MvPolynomial (Fin 2) K} (hW : W.IsHomogeneous 4) :
    binaryQuarticDiscr
      (MvPolynomial.bind₁
        (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l) W) =
      (A.det) ^ 12 * binaryQuarticDiscr W := by
  have h27_ne : (27 : K) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h27_ne
  rw [twenty_seven_mul_binaryQuarticDiscr, quarticInvI_bind₁ A hW, quarticInvJ_bind₁ A hW]
  have hrhs :
      27 * ((A.det) ^ 12 * binaryQuarticDiscr W) =
        (A.det) ^ 12 * (27 * binaryQuarticDiscr W) := by ring
  rw [hrhs, twenty_seven_mul_binaryQuarticDiscr]
  ring

set_option maxHeartbeats 800000 in
/-- Exact Jacobian chain rule for `homogWronskian` of a degree-$3$ binary endomorphism under
$\mathrm{GL}_2(K)$-conjugation: `W_{F.conj A hA}(X) = W_F(A X)`. -/
lemma homogWronskian_conj_three {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : IsUnit A.det) (F : HomogEndo K 1 3) :
    homogWronskian (F.conj A hA) =
      MvPolynomial.bind₁
        (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l)
        (homogWronskian F) := by
  have hdet_ne : A.det ≠ 0 := hA.ne_zero
  have hinv : A⁻¹ = (A.det)⁻¹ • Matrix.adjugate A := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hinv00 : A⁻¹ 0 0 = (A.det)⁻¹ * A 1 1 := by
    rw [hinv, Matrix.smul_apply, Matrix.adjugate_fin_two]; simp
  have hinv01 : A⁻¹ 0 1 = -((A.det)⁻¹ * A 0 1) := by
    rw [hinv, Matrix.smul_apply, Matrix.adjugate_fin_two]; simp
  have hinv10 : A⁻¹ 1 0 = -((A.det)⁻¹ * A 1 0) := by
    rw [hinv, Matrix.smul_apply, Matrix.adjugate_fin_two]; simp
  have hinv11 : A⁻¹ 1 1 = (A.det)⁻¹ * A 0 0 := by
    rw [hinv, Matrix.smul_apply, Matrix.adjugate_fin_two]; simp
  have hlhs_hom : (homogWronskian (F.conj A hA)).IsHomogeneous 4 :=
    isHomogeneous_homogWronskian_three (F.conj A hA)
  have hrhs_hom :
      (MvPolynomial.bind₁
        (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l)
        (homogWronskian F)).IsHomogeneous 4 := by
    have hWF4 := isHomogeneous_homogWronskian_three F
    conv =>
      arg 1; arg 2
      rw [isHomogeneous_four_eq hWF4]
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X K 0
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X K 1
    have hlin : ∀ k : Fin 2,
        (∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l).IsHomogeneous 1 := by
      intro k; rw [Fin.sum_univ_two]
      exact (hX0.C_mul (A k 0)).add (hX1.C_mul (A k 1))
    have h0_4 : ((∑ l : Fin 2, MvPolynomial.C (A 0 l) * MvPolynomial.X l) ^ 4).IsHomogeneous 4 := by
      simpa using (hlin 0).pow 4
    have h0_3 : ((∑ l : Fin 2, MvPolynomial.C (A 0 l) * MvPolynomial.X l) ^ 3).IsHomogeneous 3 := by
      simpa using (hlin 0).pow 3
    have h0_2 : ((∑ l : Fin 2, MvPolynomial.C (A 0 l) * MvPolynomial.X l) ^ 2).IsHomogeneous 2 := by
      simpa using (hlin 0).pow 2
    have h1_4 : ((∑ l : Fin 2, MvPolynomial.C (A 1 l) * MvPolynomial.X l) ^ 4).IsHomogeneous 4 := by
      simpa using (hlin 1).pow 4
    have h1_3 : ((∑ l : Fin 2, MvPolynomial.C (A 1 l) * MvPolynomial.X l) ^ 3).IsHomogeneous 3 := by
      simpa using (hlin 1).pow 3
    have h1_2 : ((∑ l : Fin 2, MvPolynomial.C (A 1 l) * MvPolynomial.X l) ^ 2).IsHomogeneous 2 := by
      simpa using (hlin 1).pow 2
    simp only [map_add, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
    have t4 := h0_4.C_mul ((dehomogHom K (homogWronskian F)).coeff 4)
    have t3 := (h0_3.C_mul ((dehomogHom K (homogWronskian F)).coeff 3)).mul (hlin 1)
    have t2 := (h0_2.C_mul ((dehomogHom K (homogWronskian F)).coeff 2)).mul h1_2
    have t1 := ((hlin 0).C_mul ((dehomogHom K (homogWronskian F)).coeff 1)).mul h1_3
    have t0 := h1_4.C_mul ((dehomogHom K (homogWronskian F)).coeff 0)
    exact (((t4.add t3).add t2).add t1).add t0
  refine eq_of_isHomogeneous_of_dehomogHom_eq hlhs_hom hrhs_hom ?_
  -- Compare `dehomogHom K` on both sides
  have hconj_dehomog : ∀ i : Fin 2,
      dehomogHom K ((F.conj A hA).coords i) =
        Polynomial.C (A⁻¹ i 0) *
          (Polynomial.C ((dehomogHom K (F.coords 0)).coeff 3) *
              (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) ^ 3 +
            Polynomial.C ((dehomogHom K (F.coords 0)).coeff 2) *
              (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) ^ 2 *
              (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) +
            Polynomial.C ((dehomogHom K (F.coords 0)).coeff 1) *
              (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) *
              (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) ^ 2 +
            Polynomial.C ((dehomogHom K (F.coords 0)).coeff 0) *
              (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) ^ 3) +
        Polynomial.C (A⁻¹ i 1) *
          (Polynomial.C ((dehomogHom K (F.coords 1)).coeff 3) *
              (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) ^ 3 +
            Polynomial.C ((dehomogHom K (F.coords 1)).coeff 2) *
              (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) ^ 2 *
              (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) +
            Polynomial.C ((dehomogHom K (F.coords 1)).coeff 1) *
              (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) *
              (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) ^ 2 +
            Polynomial.C ((dehomogHom K (F.coords 1)).coeff 0) *
              (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) ^ 3) := by
    intro i
    change dehomogHom K (∑ j : Fin 2,
      MvPolynomial.C (A⁻¹ i j) *
        MvPolynomial.bind₁
          (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l)
          (F.coords j)) = _
    rw [Fin.sum_univ_two]
    conv_lhs =>
      rw [isHomogeneous_three_eq (F.isHomog 0), isHomogeneous_three_eq (F.isHomog 1)]
    simp [Fin.sum_univ_two, map_add, map_mul, map_pow, MvPolynomial.bind₁_X_right]
  let a := fun k => (dehomogHom K (F.coords 0)).coeff k
  let b := fun k => (dehomogHom K (F.coords 1)).coeff k
  have hc0 :
      dehomogHom K ((F.conj A hA).coords 0) =
        Polynomial.C
          (A⁻¹ 0 0 * (a 3 * (A 0 0) ^ 3 + a 2 * (A 0 0) ^ 2 * A 1 0 +
              a 1 * A 0 0 * (A 1 0) ^ 2 + a 0 * (A 1 0) ^ 3) +
            A⁻¹ 0 1 * (b 3 * (A 0 0) ^ 3 + b 2 * (A 0 0) ^ 2 * A 1 0 +
              b 1 * A 0 0 * (A 1 0) ^ 2 + b 0 * (A 1 0) ^ 3)) * Polynomial.X ^ 3 +
        Polynomial.C
          (A⁻¹ 0 0 * (3 * a 3 * (A 0 0) ^ 2 * A 0 1 +
              a 2 * ((A 0 0) ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
              a 1 * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * (A 1 0) ^ 2) +
              3 * a 0 * (A 1 0) ^ 2 * A 1 1) +
            A⁻¹ 0 1 * (3 * b 3 * (A 0 0) ^ 2 * A 0 1 +
              b 2 * ((A 0 0) ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
              b 1 * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * (A 1 0) ^ 2) +
              3 * b 0 * (A 1 0) ^ 2 * A 1 1)) * Polynomial.X ^ 2 +
        Polynomial.C
          (A⁻¹ 0 0 * (3 * a 3 * A 0 0 * (A 0 1) ^ 2 +
              a 2 * (2 * A 0 0 * A 0 1 * A 1 1 + (A 0 1) ^ 2 * A 1 0) +
              a 1 * (A 0 0 * (A 1 1) ^ 2 + 2 * A 0 1 * A 1 0 * A 1 1) +
              3 * a 0 * A 1 0 * (A 1 1) ^ 2) +
            A⁻¹ 0 1 * (3 * b 3 * A 0 0 * (A 0 1) ^ 2 +
              b 2 * (2 * A 0 0 * A 0 1 * A 1 1 + (A 0 1) ^ 2 * A 1 0) +
              b 1 * (A 0 0 * (A 1 1) ^ 2 + 2 * A 0 1 * A 1 0 * A 1 1) +
              3 * b 0 * A 1 0 * (A 1 1) ^ 2)) * Polynomial.X +
        Polynomial.C
          (A⁻¹ 0 0 * (a 3 * (A 0 1) ^ 3 + a 2 * (A 0 1) ^ 2 * A 1 1 +
              a 1 * A 0 1 * (A 1 1) ^ 2 + a 0 * (A 1 1) ^ 3) +
            A⁻¹ 0 1 * (b 3 * (A 0 1) ^ 3 + b 2 * (A 0 1) ^ 2 * A 1 1 +
              b 1 * A 0 1 * (A 1 1) ^ 2 + b 0 * (A 1 1) ^ 3)) := by
    rw [hconj_dehomog 0]
    simp only [a, b, map_add, map_mul, map_pow, Polynomial.C_ofNat]
    ring
  have hc1 :
      dehomogHom K ((F.conj A hA).coords 1) =
        Polynomial.C
          (A⁻¹ 1 0 * (a 3 * (A 0 0) ^ 3 + a 2 * (A 0 0) ^ 2 * A 1 0 +
              a 1 * A 0 0 * (A 1 0) ^ 2 + a 0 * (A 1 0) ^ 3) +
            A⁻¹ 1 1 * (b 3 * (A 0 0) ^ 3 + b 2 * (A 0 0) ^ 2 * A 1 0 +
              b 1 * A 0 0 * (A 1 0) ^ 2 + b 0 * (A 1 0) ^ 3)) * Polynomial.X ^ 3 +
        Polynomial.C
          (A⁻¹ 1 0 * (3 * a 3 * (A 0 0) ^ 2 * A 0 1 +
              a 2 * ((A 0 0) ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
              a 1 * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * (A 1 0) ^ 2) +
              3 * a 0 * (A 1 0) ^ 2 * A 1 1) +
            A⁻¹ 1 1 * (3 * b 3 * (A 0 0) ^ 2 * A 0 1 +
              b 2 * ((A 0 0) ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
              b 1 * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * (A 1 0) ^ 2) +
              3 * b 0 * (A 1 0) ^ 2 * A 1 1)) * Polynomial.X ^ 2 +
        Polynomial.C
          (A⁻¹ 1 0 * (3 * a 3 * A 0 0 * (A 0 1) ^ 2 +
              a 2 * (2 * A 0 0 * A 0 1 * A 1 1 + (A 0 1) ^ 2 * A 1 0) +
              a 1 * (A 0 0 * (A 1 1) ^ 2 + 2 * A 0 1 * A 1 0 * A 1 1) +
              3 * a 0 * A 1 0 * (A 1 1) ^ 2) +
            A⁻¹ 1 1 * (3 * b 3 * A 0 0 * (A 0 1) ^ 2 +
              b 2 * (2 * A 0 0 * A 0 1 * A 1 1 + (A 0 1) ^ 2 * A 1 0) +
              b 1 * (A 0 0 * (A 1 1) ^ 2 + 2 * A 0 1 * A 1 0 * A 1 1) +
              3 * b 0 * A 1 0 * (A 1 1) ^ 2)) * Polynomial.X +
        Polynomial.C
          (A⁻¹ 1 0 * (a 3 * (A 0 1) ^ 3 + a 2 * (A 0 1) ^ 2 * A 1 1 +
              a 1 * A 0 1 * (A 1 1) ^ 2 + a 0 * (A 1 1) ^ 3) +
            A⁻¹ 1 1 * (b 3 * (A 0 1) ^ 3 + b 2 * (A 0 1) ^ 2 * A 1 1 +
              b 1 * A 0 1 * (A 1 1) ^ 2 + b 0 * (A 1 1) ^ 3)) := by
    rw [hconj_dehomog 1]
    simp only [a, b, map_add, map_mul, map_pow, Polynomial.C_ofNat]
    ring
  have hca3 : (dehomogHom K ((F.conj A hA).coords 0)).coeff 3 =
      A⁻¹ 0 0 * (a 3 * (A 0 0) ^ 3 + a 2 * (A 0 0) ^ 2 * A 1 0 +
          a 1 * A 0 0 * (A 1 0) ^ 2 + a 0 * (A 1 0) ^ 3) +
        A⁻¹ 0 1 * (b 3 * (A 0 0) ^ 3 + b 2 * (A 0 0) ^ 2 * A 1 0 +
          b 1 * A 0 0 * (A 1 0) ^ 2 + b 0 * (A 1 0) ^ 3) := by
    rw [hc0]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hca2 : (dehomogHom K ((F.conj A hA).coords 0)).coeff 2 =
      A⁻¹ 0 0 * (3 * a 3 * (A 0 0) ^ 2 * A 0 1 +
          a 2 * ((A 0 0) ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
          a 1 * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * (A 1 0) ^ 2) +
          3 * a 0 * (A 1 0) ^ 2 * A 1 1) +
        A⁻¹ 0 1 * (3 * b 3 * (A 0 0) ^ 2 * A 0 1 +
          b 2 * ((A 0 0) ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
          b 1 * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * (A 1 0) ^ 2) +
          3 * b 0 * (A 1 0) ^ 2 * A 1 1) := by
    rw [hc0]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hca1 : (dehomogHom K ((F.conj A hA).coords 0)).coeff 1 =
      A⁻¹ 0 0 * (3 * a 3 * A 0 0 * (A 0 1) ^ 2 +
          a 2 * (2 * A 0 0 * A 0 1 * A 1 1 + (A 0 1) ^ 2 * A 1 0) +
          a 1 * (A 0 0 * (A 1 1) ^ 2 + 2 * A 0 1 * A 1 0 * A 1 1) +
          3 * a 0 * A 1 0 * (A 1 1) ^ 2) +
        A⁻¹ 0 1 * (3 * b 3 * A 0 0 * (A 0 1) ^ 2 +
          b 2 * (2 * A 0 0 * A 0 1 * A 1 1 + (A 0 1) ^ 2 * A 1 0) +
          b 1 * (A 0 0 * (A 1 1) ^ 2 + 2 * A 0 1 * A 1 0 * A 1 1) +
          3 * b 0 * A 1 0 * (A 1 1) ^ 2) := by
    rw [hc0]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hca0 : (dehomogHom K ((F.conj A hA).coords 0)).coeff 0 =
      A⁻¹ 0 0 * (a 3 * (A 0 1) ^ 3 + a 2 * (A 0 1) ^ 2 * A 1 1 +
          a 1 * A 0 1 * (A 1 1) ^ 2 + a 0 * (A 1 1) ^ 3) +
        A⁻¹ 0 1 * (b 3 * (A 0 1) ^ 3 + b 2 * (A 0 1) ^ 2 * A 1 1 +
          b 1 * A 0 1 * (A 1 1) ^ 2 + b 0 * (A 1 1) ^ 3) := by
    rw [hc0]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hcb3 : (dehomogHom K ((F.conj A hA).coords 1)).coeff 3 =
      A⁻¹ 1 0 * (a 3 * (A 0 0) ^ 3 + a 2 * (A 0 0) ^ 2 * A 1 0 +
          a 1 * A 0 0 * (A 1 0) ^ 2 + a 0 * (A 1 0) ^ 3) +
        A⁻¹ 1 1 * (b 3 * (A 0 0) ^ 3 + b 2 * (A 0 0) ^ 2 * A 1 0 +
          b 1 * A 0 0 * (A 1 0) ^ 2 + b 0 * (A 1 0) ^ 3) := by
    rw [hc1]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hcb2 : (dehomogHom K ((F.conj A hA).coords 1)).coeff 2 =
      A⁻¹ 1 0 * (3 * a 3 * (A 0 0) ^ 2 * A 0 1 +
          a 2 * ((A 0 0) ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
          a 1 * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * (A 1 0) ^ 2) +
          3 * a 0 * (A 1 0) ^ 2 * A 1 1) +
        A⁻¹ 1 1 * (3 * b 3 * (A 0 0) ^ 2 * A 0 1 +
          b 2 * ((A 0 0) ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
          b 1 * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * (A 1 0) ^ 2) +
          3 * b 0 * (A 1 0) ^ 2 * A 1 1) := by
    rw [hc1]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hcb1 : (dehomogHom K ((F.conj A hA).coords 1)).coeff 1 =
      A⁻¹ 1 0 * (3 * a 3 * A 0 0 * (A 0 1) ^ 2 +
          a 2 * (2 * A 0 0 * A 0 1 * A 1 1 + (A 0 1) ^ 2 * A 1 0) +
          a 1 * (A 0 0 * (A 1 1) ^ 2 + 2 * A 0 1 * A 1 0 * A 1 1) +
          3 * a 0 * A 1 0 * (A 1 1) ^ 2) +
        A⁻¹ 1 1 * (3 * b 3 * A 0 0 * (A 0 1) ^ 2 +
          b 2 * (2 * A 0 0 * A 0 1 * A 1 1 + (A 0 1) ^ 2 * A 1 0) +
          b 1 * (A 0 0 * (A 1 1) ^ 2 + 2 * A 0 1 * A 1 0 * A 1 1) +
          3 * b 0 * A 1 0 * (A 1 1) ^ 2) := by
    rw [hc1]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hcb0 : (dehomogHom K ((F.conj A hA).coords 1)).coeff 0 =
      A⁻¹ 1 0 * (a 3 * (A 0 1) ^ 3 + a 2 * (A 0 1) ^ 2 * A 1 1 +
          a 1 * A 0 1 * (A 1 1) ^ 2 + a 0 * (A 1 1) ^ 3) +
        A⁻¹ 1 1 * (b 3 * (A 0 1) ^ 3 + b 2 * (A 0 1) ^ 2 * A 1 1 +
          b 1 * A 0 1 * (A 1 1) ^ 2 + b 0 * (A 1 1) ^ 3) := by
    rw [hc1]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  let c := fun k => (dehomogHom K (homogWronskian F)).coeff k
  have hWF : dehomogHom K (homogWronskian F) =
      Polynomial.C (3 * (a 3 * b 2 - a 2 * b 3)) * Polynomial.X ^ 4 +
      Polynomial.C (6 * (a 3 * b 1 - a 1 * b 3)) * Polynomial.X ^ 3 +
      Polynomial.C (9 * (a 3 * b 0 - a 0 * b 3) + 3 * (a 2 * b 1 - a 1 * b 2)) *
        Polynomial.X ^ 2 +
      Polynomial.C (6 * (a 2 * b 0 - a 0 * b 2)) * Polynomial.X +
      Polynomial.C (3 * (a 1 * b 0 - a 0 * b 1)) := by
    rw [homogWronskian_three_eq F]
    simp only [a, b, map_add, map_mul, map_pow, dehomogHom_C, dehomogHom_X_zero,
      dehomogHom_X_one, one_pow, mul_one]
  have hw4 : c 4 = 3 * (a 3 * b 2 - a 2 * b 3) := by
    dsimp only [c]; rw [hWF]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hw3 : c 3 = 6 * (a 3 * b 1 - a 1 * b 3) := by
    dsimp only [c]; rw [hWF]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hw2 : c 2 = 9 * (a 3 * b 0 - a 0 * b 3) + 3 * (a 2 * b 1 - a 1 * b 2) := by
    dsimp only [c]; rw [hWF]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hw1 : c 1 = 6 * (a 2 * b 0 - a 0 * b 2) := by
    dsimp only [c]; rw [hWF]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hw0 : c 0 = 3 * (a 1 * b 0 - a 0 * b 1) := by
    dsimp only [c]; rw [hWF]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hrhs_poly :
      dehomogHom K
        (MvPolynomial.bind₁
          (fun k : Fin 2 => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l)
          (homogWronskian F)) =
        Polynomial.C
          (c 4 * (A 0 0) ^ 4 + c 3 * (A 0 0) ^ 3 * A 1 0 +
            c 2 * (A 0 0) ^ 2 * (A 1 0) ^ 2 + c 1 * A 0 0 * (A 1 0) ^ 3 +
            c 0 * (A 1 0) ^ 4) * Polynomial.X ^ 4 +
        Polynomial.C
          (4 * c 4 * (A 0 0) ^ 3 * A 0 1 +
            c 3 * ((A 0 0) ^ 3 * A 1 1 + 3 * (A 0 0) ^ 2 * A 0 1 * A 1 0) +
            c 2 * (2 * (A 0 0) ^ 2 * A 1 0 * A 1 1 + 2 * A 0 0 * A 0 1 * (A 1 0) ^ 2) +
            c 1 * (3 * A 0 0 * (A 1 0) ^ 2 * A 1 1 + A 0 1 * (A 1 0) ^ 3) +
            4 * c 0 * (A 1 0) ^ 3 * A 1 1) * Polynomial.X ^ 3 +
        Polynomial.C
          (6 * c 4 * (A 0 0) ^ 2 * (A 0 1) ^ 2 +
            c 3 * (3 * (A 0 0) ^ 2 * A 0 1 * A 1 1 + 3 * A 0 0 * (A 0 1) ^ 2 * A 1 0) +
            c 2 * ((A 0 0) ^ 2 * (A 1 1) ^ 2 + 4 * A 0 0 * A 0 1 * A 1 0 * A 1 1 +
              (A 0 1) ^ 2 * (A 1 0) ^ 2) +
            c 1 * (3 * A 0 0 * A 1 0 * (A 1 1) ^ 2 + 3 * A 0 1 * (A 1 0) ^ 2 * A 1 1) +
            6 * c 0 * (A 1 0) ^ 2 * (A 1 1) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C
          (4 * c 4 * A 0 0 * (A 0 1) ^ 3 +
            c 3 * (3 * A 0 0 * (A 0 1) ^ 2 * A 1 1 + (A 0 1) ^ 3 * A 1 0) +
            c 2 * (2 * A 0 0 * A 0 1 * (A 1 1) ^ 2 + 2 * (A 0 1) ^ 2 * A 1 0 * A 1 1) +
            c 1 * (A 0 0 * (A 1 1) ^ 3 + 3 * A 0 1 * A 1 0 * (A 1 1) ^ 2) +
            4 * c 0 * A 1 0 * (A 1 1) ^ 3) * Polynomial.X +
        Polynomial.C
          (c 4 * (A 0 1) ^ 4 + c 3 * (A 0 1) ^ 3 * A 1 1 +
            c 2 * (A 0 1) ^ 2 * (A 1 1) ^ 2 + c 1 * A 0 1 * (A 1 1) ^ 3 +
            c 0 * (A 1 1) ^ 4) := by
    have hexp := coeff_dehomogHom_bind₁_four A (isHomogeneous_homogWronskian_three F)
    dsimp only at hexp
    rw [hexp]
    simp only [c, map_add, map_mul, map_pow, Polynomial.C_ofNat]
    ring
  have hlhs_poly :
      dehomogHom K (homogWronskian (F.conj A hA)) =
        Polynomial.C
          (3 * ((dehomogHom K ((F.conj A hA).coords 0)).coeff 3 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 2 -
            (dehomogHom K ((F.conj A hA).coords 0)).coeff 2 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 3)) * Polynomial.X ^ 4 +
        Polynomial.C
          (6 * ((dehomogHom K ((F.conj A hA).coords 0)).coeff 3 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 1 -
            (dehomogHom K ((F.conj A hA).coords 0)).coeff 1 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 3)) * Polynomial.X ^ 3 +
        Polynomial.C
          (9 * ((dehomogHom K ((F.conj A hA).coords 0)).coeff 3 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 0 -
            (dehomogHom K ((F.conj A hA).coords 0)).coeff 0 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 3) +
            3 * ((dehomogHom K ((F.conj A hA).coords 0)).coeff 2 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 1 -
            (dehomogHom K ((F.conj A hA).coords 0)).coeff 1 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 2)) * Polynomial.X ^ 2 +
        Polynomial.C
          (6 * ((dehomogHom K ((F.conj A hA).coords 0)).coeff 2 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 0 -
            (dehomogHom K ((F.conj A hA).coords 0)).coeff 0 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 2)) * Polynomial.X +
        Polynomial.C
          (3 * ((dehomogHom K ((F.conj A hA).coords 0)).coeff 1 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 0 -
            (dehomogHom K ((F.conj A hA).coords 0)).coeff 0 *
              (dehomogHom K ((F.conj A hA).coords 1)).coeff 1)) := by
    rw [homogWronskian_three_eq (F.conj A hA)]
    simp only [map_add, map_mul, map_pow, dehomogHom_C, dehomogHom_X_zero,
      dehomogHom_X_one, one_pow, mul_one]
  rw [hlhs_poly, hrhs_poly]
  have hdet_def : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  ext j
  by_cases hj : j ≤ 4
  · interval_cases j
    all_goals
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      simp only [hca3, hca2, hca1, hca0, hcb3, hcb2, hcb1, hcb0,
        hw4, hw3, hw2, hw1, hw0, hinv00, hinv01, hinv10, hinv11]
      field_simp [hdet_ne]
      rw [hdet_def]
      ring
  · have hj0 : j ≠ 0 := by omega
    have hj1 : (1 : ℕ) ≠ j := by omega
    have hj2 : j ≠ 2 := by omega
    have hj3 : j ≠ 3 := by omega
    have hj4 : j ≠ 4 := by omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, hj0, hj1, hj2, hj3, hj4,
      ↓reduceIte, mul_zero, add_zero]

/-- Homogeneous critical discriminant $\Delta_{\mathrm{crit}}(F) := \Delta_4(W_F)$ of a degree-$3$
binary homogeneous endomorphism `F : HomogEndo R 1 3`. -/
noncomputable def homogCritDiscr {R : Type*} [CommRing R] (F : HomogEndo R 1 3) : R :=
  binaryQuarticDiscr (homogWronskian F)

lemma homogCritDiscr_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : HomogEndo R 1 3) :
    homogCritDiscr (F.map φ) = φ (homogCritDiscr F) := by
  have hW : homogWronskian (F.map φ) = MvPolynomial.map φ (homogWronskian F) := by
    rw [homogWronskian_three_eq (F.map φ), homogWronskian_three_eq F]
    have ha : ∀ k : ℕ,
        (dehomogHom S ((F.map φ).coords 0)).coeff k = φ ((dehomogHom R (F.coords 0)).coeff k) := by
      intro k
      change (dehomogHom S (MvPolynomial.map φ (F.coords 0))).coeff k = _
      rw [← dehomogHom_map, Polynomial.coeff_map]
    have hb : ∀ k : ℕ,
        (dehomogHom S ((F.map φ).coords 1)).coeff k = φ ((dehomogHom R (F.coords 1)).coeff k) := by
      intro k
      change (dehomogHom S (MvPolynomial.map φ (F.coords 1))).coeff k = _
      rw [← dehomogHom_map, Polynomial.coeff_map]
    simp [ha, hb, map_add, map_sub, map_mul, map_pow, map_ofNat]
  dsimp only [homogCritDiscr, binaryQuarticDiscr]
  rw [hW]
  have hc : ∀ k : ℕ,
      (dehomogHom S (MvPolynomial.map φ (homogWronskian F))).coeff k =
        φ ((dehomogHom R (homogWronskian F)).coeff k) := by
    intro k; rw [← dehomogHom_map, Polynomial.coeff_map]
  simp [hc, map_add, map_sub, map_mul, map_pow, map_ofNat]

lemma homogCritDiscr_smul {R : Type*} [CommRing R] (c : R) (F : HomogEndo R 1 3) :
    homogCritDiscr (F.smul c) = c ^ 12 * homogCritDiscr F := by
  dsimp only [homogCritDiscr]
  rw [homogWronskian_smul_three, binaryQuarticDiscr_C_mul]
  ring

set_option maxHeartbeats 800000 in
lemma homogCritDiscr_conj {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : IsUnit A.det) (F : HomogEndo K 1 3) :
    homogCritDiscr (F.conj A hA) = (A.det) ^ 12 * homogCritDiscr F := by
  dsimp only [homogCritDiscr]
  rw [homogWronskian_conj_three A hA F,
    binaryQuarticDiscr_bind₁ A (isHomogeneous_homogWronskian_three F)]

lemma homogCritDiscr_pglConjEquiv_ne_zero_iff {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ : HomogEndo K 1 3} (hpgl : HomogEndo.PGLConjEquiv F₁ F₂) :
    homogCritDiscr F₁ ≠ 0 ↔ homogCritDiscr F₂ ≠ 0 := by
  rcases hpgl with ⟨A, hA, u, hu⟩
  have hF₂ : F₂ = (F₁.conj A hA).smul (u : K) := by
    apply HomogEndo.ext; intro i; exact hu i
  rw [hF₂, homogCritDiscr_smul, homogCritDiscr_conj]
  have hfac : (u : K) ^ 12 * (A.det) ^ 12 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 12 u.ne_zero) (pow_ne_zero 12 hA.ne_zero)
  rw [← mul_assoc]
  constructor
  · exact mul_ne_zero hfac
  · intro h; exact right_ne_zero_of_mul h

lemma homogCritDiscr_stabZeroConjEquiv_ne_zero_iff {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ : HomogEndo K 1 3} (hstab : StabZeroConjEquiv F₁ F₂) :
    homogCritDiscr F₁ ≠ 0 ↔ homogCritDiscr F₂ ≠ 0 :=
  homogCritDiscr_pglConjEquiv_ne_zero_iff (stabZeroConjEquiv_imp_pglConjEquiv hstab)

/-- **Wronskian-to-Jet Critical Multiplicity Bridge ($d = 3$)**:
Over any field `E` of characteristic $0$, every nonzero projective zero `q` of `homogWronskian F`
whose projective image under `F` is represented by `r` (`ProjEquiv (F.eval q) r`) automatically
satisfies `HasLocalMultiplicityAt F q r 2` (ramification index $\ge 2$). -/
theorem eval_homogWronskian_eq_zero_imp_hasLocalMultiplicityAt_two
    {E : Type*} [Field E] [CharZero E] (F : HomogEndo E 1 3)
    {q r : Fin 2 → E} (hq : q ≠ 0)
    (hW : MvPolynomial.eval q (homogWronskian F) = 0)
    (hr : ProjEquiv (F.eval q) r) :
    HasLocalMultiplicityAt F q r 2 := by
  rcases hr with ⟨u, hu⟩
  have hr0 : r 0 = (u : E) * MvPolynomial.eval q (F.coords 0) := congrFun hu 0
  have hr1 : r 1 = (u : E) * MvPolynomial.eval q (F.coords 1) := congrFun hu 1
  rw [HasLocalMultiplicityAt,
    pointLinForm_pow_dvd_iff_jetEvalHom_coeff_eq_zero hq
      (isHomogeneous_pullbackLinForm F r) 2]
  have hmin : min 2 (3 + 1) = 2 := by decide
  rw [hmin]
  let a := fun k => (dehomogHom E (F.coords 0)).coeff k
  let b := fun k => (dehomogHom E (F.coords 1)).coeff k
  have hW_exp :
      3 * (a 3 * b 2 - a 2 * b 3) * (q 0) ^ 4 +
      6 * (a 3 * b 1 - a 1 * b 3) * (q 0) ^ 3 * q 1 +
      (9 * (a 3 * b 0 - a 0 * b 3) + 3 * (a 2 * b 1 - a 1 * b 2)) * (q 0) ^ 2 * (q 1) ^ 2 +
      6 * (a 2 * b 0 - a 0 * b 2) * q 0 * (q 1) ^ 3 +
      3 * (a 1 * b 0 - a 0 * b 1) * (q 1) ^ 4 = 0 := by
    have h1 := hW
    rw [homogWronskian_three_eq F] at h1
    simpa only [a, b, map_add, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_C, MvPolynomial.eval_X] using h1
  have hF0_ev :
      MvPolynomial.eval q (F.coords 0) =
        a 3 * (q 0) ^ 3 + a 2 * (q 0) ^ 2 * q 1 + a 1 * q 0 * (q 1) ^ 2 + a 0 * (q 1) ^ 3 := by
    conv_lhs => rw [isHomogeneous_three_eq (F.isHomog 0)]
    simp [a, map_add, map_mul, map_pow]
  have hF1_ev :
      MvPolynomial.eval q (F.coords 1) =
        b 3 * (q 0) ^ 3 + b 2 * (q 0) ^ 2 * q 1 + b 1 * q 0 * (q 1) ^ 2 + b 0 * (q 1) ^ 3 := by
    conv_lhs => rw [isHomogeneous_three_eq (F.isHomog 1)]
    simp [b, map_add, map_mul, map_pow]
  have h3_ne : (3 : E) ≠ 0 := by norm_num
  intro dir j hj
  rcases (by fin_cases dir <;> simp : dir = 0 ∨ dir = 1) with rfl | rfl
  · -- Direction `dir = 0` (`X_0 ↦ q 0 + X`, `X_1 ↦ q 1`)
    have hjet0 :
        jetEvalHom q 0 (pullbackLinForm F r) =
          Polynomial.C (r 1 * a 3 - r 0 * b 3) * Polynomial.X ^ 3 +
          Polynomial.C
            (r 1 * (3 * a 3 * q 0 + a 2 * q 1) - r 0 * (3 * b 3 * q 0 + b 2 * q 1)) *
            Polynomial.X ^ 2 +
          Polynomial.C
            (r 1 * (3 * a 3 * (q 0) ^ 2 + 2 * a 2 * q 0 * q 1 + a 1 * (q 1) ^ 2) -
              r 0 * (3 * b 3 * (q 0) ^ 2 + 2 * b 2 * q 0 * q 1 + b 1 * (q 1) ^ 2)) *
            Polynomial.X +
          Polynomial.C
            (r 1 * (a 3 * (q 0) ^ 3 + a 2 * (q 0) ^ 2 * q 1 +
                a 1 * q 0 * (q 1) ^ 2 + a 0 * (q 1) ^ 3) -
              r 0 * (b 3 * (q 0) ^ 3 + b 2 * (q 0) ^ 2 * q 1 +
                b 1 * q 0 * (q 1) ^ 2 + b 0 * (q 1) ^ 3)) := by
      conv_lhs =>
        simp only [jetEvalHom, ↓reduceIte, pullbackLinForm]
        rw [isHomogeneous_three_eq (F.isHomog 0), isHomogeneous_three_eq (F.isHomog 1)]
      simp only [a, b, map_sub, map_add, map_mul, map_pow, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.C_ofNat]
      ring
    rw [hjet0]
    interval_cases j
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      rw [hr0, hr1, hF0_ev, hF1_ev]
      ring
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      apply mul_left_cancel₀ h3_ne
      rw [mul_zero, hr0, hr1, hF0_ev, hF1_ev]
      linear_combination (u : E) * q 1 * hW_exp
  · -- Direction `dir = 1` (`X_0 ↦ q 0`, `X_1 ↦ q 1 - X`)
    have hjet1 :
        jetEvalHom q 1 (pullbackLinForm F r) =
          Polynomial.C (-(r 1 * a 0 - r 0 * b 0)) * Polynomial.X ^ 3 +
          Polynomial.C
            (r 1 * (a 1 * q 0 + 3 * a 0 * q 1) - r 0 * (b 1 * q 0 + 3 * b 0 * q 1)) *
            Polynomial.X ^ 2 +
          Polynomial.C
            (-(r 1 * (a 2 * (q 0) ^ 2 + 2 * a 1 * q 0 * q 1 + 3 * a 0 * (q 1) ^ 2) -
              r 0 * (b 2 * (q 0) ^ 2 + 2 * b 1 * q 0 * q 1 + 3 * b 0 * (q 1) ^ 2))) *
            Polynomial.X +
          Polynomial.C
            (r 1 * (a 3 * (q 0) ^ 3 + a 2 * (q 0) ^ 2 * q 1 +
                a 1 * q 0 * (q 1) ^ 2 + a 0 * (q 1) ^ 3) -
              r 0 * (b 3 * (q 0) ^ 3 + b 2 * (q 0) ^ 2 * q 1 +
                b 1 * q 0 * (q 1) ^ 2 + b 0 * (q 1) ^ 3)) := by
      conv_lhs =>
        simp only [jetEvalHom, fin2_one_ne_zero, ↓reduceIte, pullbackLinForm]
        rw [isHomogeneous_three_eq (F.isHomog 0), isHomogeneous_three_eq (F.isHomog 1)]
      simp only [a, b, map_neg, map_sub, map_add, map_mul, map_pow, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.C_ofNat]
      ring
    rw [hjet1]
    interval_cases j
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      rw [hr0, hr1, hF0_ev, hF1_ev]
      ring
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      apply mul_left_cancel₀ h3_ne
      rw [mul_zero, hr0, hr1, hF0_ev, hF1_ev]
      linear_combination (u : E) * q 0 * hW_exp

private lemma coeff_dehomogHom_eq_coeffVec_three {R : Type*} [CommRing R]
    (F : HomogEndo R 1 3) (i : Fin 2) {k : ℕ} (hk : k ≤ 3) :
    (dehomogHom R (F.coords i)).coeff k =
      F.coeffVec (i, binaryMonom 3 ⟨k, Nat.lt_succ_of_le hk⟩) := by
  rw [coeff_dehomogHom (F.isHomog i) k]
  simp only [hk, ↓reduceDIte]
  rfl

private lemma finitePlace_natCast_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (m : ℕ) : v (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      push_cast
      exact (FinitePlace.add_le v (m : K) 1).trans (max_le ih (by simp))

set_option maxHeartbeats 800000 in
/-- Non-archimedean integrality of `homogCritDiscr F` whenever all coefficients of `F` are
`v`-adically integral (`v (F.coeffVec p) ≤ 1`). -/
lemma finitePlace_homogCritDiscr_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (F : HomogEndo K 1 3)
    (hint : ∀ p : Fin 2 × MonomIdx 1 3, v (F.coeffVec p) ≤ 1) :
    v (homogCritDiscr F) ≤ 1 := by
  have hv_add : ∀ {x y : K}, v x ≤ 1 → v y ≤ 1 → v (x + y) ≤ 1 :=
    fun hx hy => (FinitePlace.add_le v _ _).trans (max_le hx hy)
  have hv_sub : ∀ {x y : K}, v x ≤ 1 → v y ≤ 1 → v (x - y) ≤ 1 := by
    intro x y hx hy
    rw [sub_eq_add_neg]
    exact hv_add hx (by rw [map_neg_eq_map]; exact hy)
  have hv_mul : ∀ {x y : K}, v x ≤ 1 → v y ≤ 1 → v (x * y) ≤ 1 := by
    intro x y hx hy
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hy (apply_nonneg v x)).trans (by simpa only [mul_one] using hx)
  have hv_pow : ∀ {x : K} (m : ℕ), v x ≤ 1 → v (x ^ m) ≤ 1 := by
    intro x m hx
    rw [map_pow]
    exact pow_le_one₀ (apply_nonneg v x) hx
  have hv_nat : ∀ m : ℕ, v (m : K) ≤ 1 := finitePlace_natCast_le_one v
  have hv_ofNat : ∀ (m : ℕ) [m.AtLeastTwo], v (OfNat.ofNat m : K) ≤ 1 := by
    intro m _
    rw [← Nat.cast_ofNat]
    exact hv_nat m
  have ha : ∀ (k : ℕ), k ≤ 3 → v ((dehomogHom K (F.coords 0)).coeff k) ≤ 1 := by
    intro k hk; rw [coeff_dehomogHom_eq_coeffVec_three F 0 hk]; exact hint _
  have hb : ∀ (k : ℕ), k ≤ 3 → v ((dehomogHom K (F.coords 1)).coeff k) ≤ 1 := by
    intro k hk; rw [coeff_dehomogHom_eq_coeffVec_three F 1 hk]; exact hint _
  let W := homogWronskian F
  have hW_dehomog :
      dehomogHom K W =
        Polynomial.C
          ((3 : K) * ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 2 -
            (dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 3)) *
          Polynomial.X ^ 4 +
        Polynomial.C
          ((6 : K) * ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 1 -
            (dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 3)) *
          Polynomial.X ^ 3 +
        Polynomial.C
          ((9 : K) *
            ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 0 -
              (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 3) +
            (3 : K) *
            ((dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 1 -
              (dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 2)) *
          Polynomial.X ^ 2 +
        Polynomial.C
          ((6 : K) *
            ((dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 0 -
              (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 2)) *
          Polynomial.X +
        Polynomial.C
          ((3 : K) *
            ((dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 0 -
              (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 1)) := by
    dsimp only [W]
    rw [homogWronskian_three_eq F]
    simp [map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hc4 : v ((dehomogHom K W).coeff 4) ≤ 1 := by
    have heq : (dehomogHom K W).coeff 4 =
        (3 : K) * ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 2 -
          (dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 3) := by
      rw [hW_dehomog]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [heq]
    exact hv_mul (hv_ofNat 3) (hv_sub (hv_mul (ha 3 (by omega)) (hb 2 (by omega)))
      (hv_mul (ha 2 (by omega)) (hb 3 (by omega))))
  have hc3 : v ((dehomogHom K W).coeff 3) ≤ 1 := by
    have heq : (dehomogHom K W).coeff 3 =
        (6 : K) * ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 1 -
          (dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 3) := by
      rw [hW_dehomog]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [heq]
    exact hv_mul (hv_ofNat 6) (hv_sub (hv_mul (ha 3 (by omega)) (hb 1 (by omega)))
      (hv_mul (ha 1 (by omega)) (hb 3 (by omega))))
  have hc2 : v ((dehomogHom K W).coeff 2) ≤ 1 := by
    have heq : (dehomogHom K W).coeff 2 =
        (9 : K) * ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 0 -
            (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 3) +
          (3 : K) * ((dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 1 -
            (dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 2) := by
      rw [hW_dehomog]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [heq]
    exact hv_add
      (hv_mul (hv_ofNat 9) (hv_sub (hv_mul (ha 3 (by omega)) (hb 0 (by omega)))
        (hv_mul (ha 0 (by omega)) (hb 3 (by omega)))))
      (hv_mul (hv_ofNat 3) (hv_sub (hv_mul (ha 2 (by omega)) (hb 1 (by omega)))
        (hv_mul (ha 1 (by omega)) (hb 2 (by omega)))))
  have hc1 : v ((dehomogHom K W).coeff 1) ≤ 1 := by
    have heq : (dehomogHom K W).coeff 1 =
        (6 : K) * ((dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 0 -
          (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 2) := by
      rw [hW_dehomog]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [heq]
    exact hv_mul (hv_ofNat 6) (hv_sub (hv_mul (ha 2 (by omega)) (hb 0 (by omega)))
      (hv_mul (ha 0 (by omega)) (hb 2 (by omega))))
  have hc0 : v ((dehomogHom K W).coeff 0) ≤ 1 := by
    have heq : (dehomogHom K W).coeff 0 =
        (3 : K) * ((dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 0 -
          (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 1) := by
      rw [hW_dehomog]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [heq]
    exact hv_mul (hv_ofNat 3) (hv_sub (hv_mul (ha 1 (by omega)) (hb 0 (by omega)))
      (hv_mul (ha 0 (by omega)) (hb 1 (by omega))))
  change v (binaryQuarticDiscr W) ≤ 1
  dsimp only [binaryQuarticDiscr]
  repeat
    first
    | apply hv_add
    | apply hv_sub
    | apply hv_mul
    | apply hv_pow
    | exact hc4
    | exact hc3
    | exact hc2
    | exact hc1
    | exact hc0
    | apply hv_ofNat

/-- Explicit linear Weil height bound on `homogCritDiscr F` in terms of a bound `H ≥ 0` on
the coefficients of `F : HomogEndo K 1 3`:
`absoluteLogHeight (homogCritDiscr F) ≤ 384 * H + 275 * Real.log 30`. -/
lemma absoluteLogHeight_homogCritDiscr_le {K : Type*} [Field K] [NumberField K]
    (F : HomogEndo K 1 3) {H : ℝ} (hH : 0 ≤ H)
    (hcoeff : ∀ p : Fin 2 × MonomIdx 1 3, absoluteLogHeight (F.coeffVec p) ≤ H) :
    absoluteLogHeight (homogCritDiscr F) ≤ 384 * H + 275 * Real.log 30 := by
  have ha : ∀ {k : ℕ} (hk : k ≤ 3),
      absoluteLogHeight ((dehomogHom K (F.coords 0)).coeff k) ≤ H := by
    intro k hk; rw [coeff_dehomogHom_eq_coeffVec_three F 0 hk]; exact hcoeff _
  have hb : ∀ {k : ℕ} (hk : k ≤ 3),
      absoluteLogHeight ((dehomogHom K (F.coords 1)).coeff k) ≤ H := by
    intro k hk; rw [coeff_dehomogHom_eq_coeffVec_three F 1 hk]; exact hcoeff _
  have hlog30 : 0 < Real.log 30 := Real.log_pos (by norm_num)
  have hlog2_30 : Real.log 2 ≤ Real.log 30 := Real.log_le_log (by norm_num) (by norm_num)
  have hnat_le : ∀ {m : ℕ} (_hm1 : 1 ≤ m) (_hm30 : m ≤ 30),
      absoluteLogHeight (m : K) ≤ Real.log 30 := by
    intro m hm1 hm30
    refine (absoluteLogHeight_natCast_le (K := K) m).trans ?_
    exact Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hm30)
  have hdet2 : ∀ {k l : ℕ} (hk : k ≤ 3) (hl : l ≤ 3),
      absoluteLogHeight
        ((dehomogHom K (F.coords 0)).coeff k * (dehomogHom K (F.coords 1)).coeff l -
          (dehomogHom K (F.coords 0)).coeff l * (dehomogHom K (F.coords 1)).coeff k) ≤
        4 * H + Real.log 30 := by
    intro k l hk hl
    have h1 := absoluteLogHeight_sub_le
      ((dehomogHom K (F.coords 0)).coeff k * (dehomogHom K (F.coords 1)).coeff l)
      ((dehomogHom K (F.coords 0)).coeff l * (dehomogHom K (F.coords 1)).coeff k)
    have h2 := absoluteLogHeight_mul_le
      ((dehomogHom K (F.coords 0)).coeff k) ((dehomogHom K (F.coords 1)).coeff l)
    have h3 := absoluteLogHeight_mul_le
      ((dehomogHom K (F.coords 0)).coeff l) ((dehomogHom K (F.coords 1)).coeff k)
    linarith [ha hk, hb hl, ha hl, hb hk]
  let W := homogWronskian F
  have hW_dehomog :
      dehomogHom K W =
        Polynomial.C
          (((3 : ℕ) : K) *
            ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 2 -
            (dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 3)) *
          Polynomial.X ^ 4 +
        Polynomial.C
          (((6 : ℕ) : K) *
            ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 1 -
            (dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 3)) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (((9 : ℕ) : K) *
            ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 0 -
              (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 3) +
            ((3 : ℕ) : K) *
            ((dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 1 -
              (dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 2)) *
          Polynomial.X ^ 2 +
        Polynomial.C
          (((6 : ℕ) : K) *
            ((dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 0 -
              (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 2)) *
          Polynomial.X +
        Polynomial.C
          (((3 : ℕ) : K) *
            ((dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 0 -
              (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 1)) := by
    dsimp only [W]
    rw [homogWronskian_three_eq F]
    simp [map_add, map_sub, map_mul, map_pow, map_ofNat]
  let B_c : ℝ := 8 * H + 5 * Real.log 30
  have hc4 : absoluteLogHeight ((dehomogHom K W).coeff 4) ≤ B_c := by
    rw [hW_dehomog]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    have hm := absoluteLogHeight_mul_le (3 : K)
      ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 2 -
        (dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 3)
    have hn : absoluteLogHeight (3 : K) ≤ Real.log 30 := by
      simpa using hnat_le (m := 3) (by omega) (by omega)
    have hd := hdet2 (k := 3) (l := 2) (by omega) (by omega)
    dsimp only [B_c]; linarith
  have hc3 : absoluteLogHeight ((dehomogHom K W).coeff 3) ≤ B_c := by
    rw [hW_dehomog]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    have hm := absoluteLogHeight_mul_le (6 : K)
      ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 1 -
        (dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 3)
    have hn : absoluteLogHeight (6 : K) ≤ Real.log 30 := by
      simpa using hnat_le (m := 6) (by omega) (by omega)
    have hd := hdet2 (k := 3) (l := 1) (by omega) (by omega)
    dsimp only [B_c]; linarith
  have hc2 : absoluteLogHeight ((dehomogHom K W).coeff 2) ≤ B_c := by
    rw [hW_dehomog]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    have ha1 := absoluteLogHeight_add_le
      ((9 : K) * ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 0 -
        (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 3))
      ((3 : K) * ((dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 1 -
        (dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 2))
    have hm1 := absoluteLogHeight_mul_le (9 : K)
      ((dehomogHom K (F.coords 0)).coeff 3 * (dehomogHom K (F.coords 1)).coeff 0 -
        (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 3)
    have hm2 := absoluteLogHeight_mul_le (3 : K)
      ((dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 1 -
        (dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 2)
    have hn9 : absoluteLogHeight (9 : K) ≤ Real.log 30 := by
      simpa using hnat_le (m := 9) (by omega) (by omega)
    have hn3 : absoluteLogHeight (3 : K) ≤ Real.log 30 := by
      simpa using hnat_le (m := 3) (by omega) (by omega)
    have hd1 := hdet2 (k := 3) (l := 0) (by omega) (by omega)
    have hd2 := hdet2 (k := 2) (l := 1) (by omega) (by omega)
    dsimp only [B_c]; linarith
  have hc1 : absoluteLogHeight ((dehomogHom K W).coeff 1) ≤ B_c := by
    rw [hW_dehomog]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    have hm := absoluteLogHeight_mul_le (6 : K)
      ((dehomogHom K (F.coords 0)).coeff 2 * (dehomogHom K (F.coords 1)).coeff 0 -
        (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 2)
    have hn : absoluteLogHeight (6 : K) ≤ Real.log 30 := by
      simpa using hnat_le (m := 6) (by omega) (by omega)
    have hd := hdet2 (k := 2) (l := 0) (by omega) (by omega)
    dsimp only [B_c]; linarith
  have hc0 : absoluteLogHeight ((dehomogHom K W).coeff 0) ≤ B_c := by
    rw [hW_dehomog]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    have hm := absoluteLogHeight_mul_le (3 : K)
      ((dehomogHom K (F.coords 0)).coeff 1 * (dehomogHom K (F.coords 1)).coeff 0 -
        (dehomogHom K (F.coords 0)).coeff 0 * (dehomogHom K (F.coords 1)).coeff 1)
    have hn : absoluteLogHeight (3 : K) ≤ Real.log 30 := by
      simpa using hnat_le (m := 3) (by omega) (by omega)
    have hd := hdet2 (k := 1) (l := 0) (by omega) (by omega)
    dsimp only [B_c]; linarith
  have hI : absoluteLogHeight (quarticInvI W) ≤ 6 * B_c + 4 * Real.log 30 := by
    dsimp only [quarticInvI]
    let c := fun k => (dehomogHom K W).coeff k
    have hs1 := absoluteLogHeight_add_le (12 * c 4 * c 0 - 3 * c 3 * c 1) ((c 2) ^ 2)
    have hs2 := absoluteLogHeight_sub_le (12 * c 4 * c 0) (3 * c 3 * c 1)
    have hm1 := (absoluteLogHeight_mul_le (12 * c 4) (c 0)).trans
      (add_le_add (absoluteLogHeight_mul_le (12 : K) (c 4)) le_rfl)
    have hm2 := (absoluteLogHeight_mul_le (3 * c 3) (c 1)).trans
      (add_le_add (absoluteLogHeight_mul_le (3 : K) (c 3)) le_rfl)
    have hp2 : absoluteLogHeight ((c 2) ^ 2) = 2 * absoluteLogHeight (c 2) := by
      simpa using absoluteLogHeight_pow (c 2) 2
    have hn12 : absoluteLogHeight (12 : K) ≤ Real.log 30 := by
      simpa using hnat_le (m := 12) (by omega) (by omega)
    have hn3 : absoluteLogHeight (3 : K) ≤ Real.log 30 := by
      simpa using hnat_le (m := 3) (by omega) (by omega)
    dsimp only [c] at hs1 hs2 hm1 hm2 hp2 ⊢
    linarith
  have hJ : absoluteLogHeight (quarticInvJ W) ≤ 15 * B_c + 10 * Real.log 30 := by
    dsimp only [quarticInvJ]
    let c := fun k => (dehomogHom K W).coeff k
    have h72 : absoluteLogHeight (72 : K) ≤ 2 * Real.log 30 := by
      have h72_eq : (72 : K) = (8 : K) * (9 : K) := by norm_num
      rw [h72_eq]
      have hm := absoluteLogHeight_mul_le (8 : K) (9 : K)
      have hn8 : absoluteLogHeight (8 : K) ≤ Real.log 30 := by
        simpa using hnat_le (m := 8) (by omega) (by omega)
      have hn9 : absoluteLogHeight (9 : K) ≤ Real.log 30 := by
        simpa using hnat_le (m := 9) (by omega) (by omega)
      linarith
    have ht1 : absoluteLogHeight (72 * c 4 * c 2 * c 0) ≤ 3 * B_c + 2 * Real.log 30 := by
      have a1 := absoluteLogHeight_mul_le (72 * c 4 * c 2) (c 0)
      have a2 := absoluteLogHeight_mul_le (72 * c 4) (c 2)
      have a3 := absoluteLogHeight_mul_le (72 : K) (c 4)
      dsimp only [c] at a1 a2 a3 ⊢; linarith
    have ht2 : absoluteLogHeight (9 * c 3 * c 2 * c 1) ≤ 3 * B_c + Real.log 30 := by
      have a1 := absoluteLogHeight_mul_le (9 * c 3 * c 2) (c 1)
      have a2 := absoluteLogHeight_mul_le (9 * c 3) (c 2)
      have a3 := absoluteLogHeight_mul_le (9 : K) (c 3)
      have hn9 : absoluteLogHeight (9 : K) ≤ Real.log 30 := by
        simpa using hnat_le (m := 9) (by omega) (by omega)
      dsimp only [c] at a1 a2 a3 ⊢; linarith
    have ht3 : absoluteLogHeight (27 * c 4 * (c 1) ^ 2) ≤ 3 * B_c + Real.log 30 := by
      have a1 := absoluteLogHeight_mul_le (27 * c 4) ((c 1) ^ 2)
      have a2 := absoluteLogHeight_mul_le (27 : K) (c 4)
      have a3 : absoluteLogHeight ((c 1) ^ 2) = 2 * absoluteLogHeight (c 1) := by
        simpa using absoluteLogHeight_pow (c 1) 2
      have hn27 : absoluteLogHeight (27 : K) ≤ Real.log 30 := by
        simpa using hnat_le (m := 27) (by omega) (by omega)
      dsimp only [c] at a1 a2 a3 ⊢; linarith
    have ht4 : absoluteLogHeight (27 * c 0 * (c 3) ^ 2) ≤ 3 * B_c + Real.log 30 := by
      have a1 := absoluteLogHeight_mul_le (27 * c 0) ((c 3) ^ 2)
      have a2 := absoluteLogHeight_mul_le (27 : K) (c 0)
      have a3 : absoluteLogHeight ((c 3) ^ 2) = 2 * absoluteLogHeight (c 3) := by
        simpa using absoluteLogHeight_pow (c 3) 2
      have hn27 : absoluteLogHeight (27 : K) ≤ Real.log 30 := by
        simpa using hnat_le (m := 27) (by omega) (by omega)
      dsimp only [c] at a1 a2 a3 ⊢; linarith
    have ht5 : absoluteLogHeight (2 * (c 2) ^ 3) ≤ 3 * B_c + Real.log 30 := by
      have a1 := absoluteLogHeight_mul_le (2 : K) ((c 2) ^ 3)
      have a2 : absoluteLogHeight ((c 2) ^ 3) = 3 * absoluteLogHeight (c 2) := by
        simpa using absoluteLogHeight_pow (c 2) 3
      have hn2 : absoluteLogHeight (2 : K) ≤ Real.log 30 := by
        simpa using hnat_le (m := 2) (by omega) (by omega)
      dsimp only [c] at a1 a2 ⊢; linarith
    have s1 := absoluteLogHeight_sub_le
      (72 * c 4 * c 2 * c 0 + 9 * c 3 * c 2 * c 1 - 27 * c 4 * (c 1) ^ 2 -
        27 * c 0 * (c 3) ^ 2) (2 * (c 2) ^ 3)
    have s2 := absoluteLogHeight_sub_le
      (72 * c 4 * c 2 * c 0 + 9 * c 3 * c 2 * c 1 - 27 * c 4 * (c 1) ^ 2)
      (27 * c 0 * (c 3) ^ 2)
    have s3 := absoluteLogHeight_sub_le
      (72 * c 4 * c 2 * c 0 + 9 * c 3 * c 2 * c 1) (27 * c 4 * (c 1) ^ 2)
    have s4 := absoluteLogHeight_add_le
      (72 * c 4 * c 2 * c 0) (9 * c 3 * c 2 * c 1)
    dsimp only [c] at ht1 ht2 ht3 ht4 ht5 s1 s2 s3 s4 ⊢
    linarith
  have hdisc_eq : homogCritDiscr F = (4 * (quarticInvI W) ^ 3 - (quarticInvJ W) ^ 2) / (27 : K) := by
    have h27 : (27 : K) ≠ 0 := by norm_num
    rw [eq_div_iff h27, mul_comm]
    exact twenty_seven_mul_binaryQuarticDiscr W
  rw [hdisc_eq]
  have hd1 := absoluteLogHeight_div_le (4 * (quarticInvI W) ^ 3 - (quarticInvJ W) ^ 2) (27 : K)
  have hd2 := absoluteLogHeight_sub_le (4 * (quarticInvI W) ^ 3) ((quarticInvJ W) ^ 2)
  have hd3 := absoluteLogHeight_mul_le (4 : K) ((quarticInvI W) ^ 3)
  have hpI : absoluteLogHeight ((quarticInvI W) ^ 3) = 3 * absoluteLogHeight (quarticInvI W) := by
    simpa using absoluteLogHeight_pow (quarticInvI W) 3
  have hpJ : absoluteLogHeight ((quarticInvJ W) ^ 2) = 2 * absoluteLogHeight (quarticInvJ W) := by
    simpa using absoluteLogHeight_pow (quarticInvJ W) 2
  have hn4 : absoluteLogHeight (4 : K) ≤ Real.log 30 := by
    simpa using hnat_le (m := 4) (by omega) (by omega)
  have hn27 : absoluteLogHeight (27 : K) ≤ Real.log 30 := by
    simpa using hnat_le (m := 27) (by omega) (by omega)
  dsimp only [B_c] at hI hJ
  linarith

lemma exists_global_integral_stabZeroModel {K : Type*} [Field K] [NumberField K]
    (F : HomogEndo K 1 3) (hres : homogResultant F ≠ 0) (hcrit : homogCritDiscr F ≠ 0) :
    ∃ F₀ : HomogEndo K 1 3,
      StabZeroConjEquiv F F₀ ∧
      homogResultant F₀ ≠ 0 ∧
      homogCritDiscr F₀ ≠ 0 ∧
      (∀ p : Fin 2 × MonomIdx 1 3, ∀ v : FinitePlace K, v (F₀.coeffVec p) ≤ 1) := by
  have : Nonempty (Fin 2 × MonomIdx 1 3) :=
    ⟨(0, ⟨Finsupp.single 0 3, by simp [Finsupp.degree_single]⟩)⟩
  obtain ⟨c, hc_ne, hc_int, _⟩ := exists_integral_projective_scale_height_le F.coeffVec
  let F₀ : HomogEndo K 1 3 := F.smul c
  have hstab : StabZeroConjEquiv F F₀ := by
    have hrefl := stabZeroConjEquiv_refl F
    rcases hrefl with ⟨A, hA, h0, u1, hu1⟩
    refine ⟨A, hA, h0, u1 * Units.mk0 c hc_ne, fun i => ?_⟩
    have hi := hu1 i
    dsimp only [F₀, HomogEndo.smul]
    rw [hi, ← mul_assoc, ← MvPolynomial.C_mul]
    congr 2
    exact mul_comm _ _
  have hpgl : HomogEndo.PGLConjEquiv F F₀ := stabZeroConjEquiv_imp_pglConjEquiv hstab
  refine ⟨F₀, hstab,
    (homogResultant_pglConjEquiv_ne_zero_iff (by omega) hpgl).mp hres,
    (homogCritDiscr_stabZeroConjEquiv_ne_zero_iff hstab).mp hcrit,
    fun p v => ?_⟩
  change v ((F.smul c).coeffVec p) ≤ 1
  rw [HomogEndo.coeffVec_smul]
  exact hc_int p v

/-- Local minimal critical discriminant valuation $\mathrm{ord}_v(\mathfrak{D}_F) \in \mathbb{N}$ of
a cubic rational map $F$ at a finite place $v$ of $K$, minimizing $\mathrm{ord}_v(\Delta_{\mathrm{crit}}(F_v))$
over all $\mathcal{O}_{K,v}$-integral $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$-conjugate models $F_v$
(Petsche, *Compos. Math.* **148**(6), 2012, §2.2). -/
noncomputable def petscheLocalMinCritDiscrOrd {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (F : HomogEndo K 1 3) : ℕ :=
  sInf { k : ℕ | ∃ F_v : HomogEndo K 1 3,
    StabZeroConjEquiv F F_v ∧
    homogCritDiscr F_v ≠ 0 ∧
    (∀ p : Fin 2 × MonomIdx 1 3, v (F_v.coeffVec p) ≤ 1) ∧
    (ordPlace v (homogCritDiscr F_v)).toNat = k }

lemma petscheLocalMinCritDiscrOrd_stabZeroConjEquiv {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {F₁ F₂ : HomogEndo K 1 3} (h : StabZeroConjEquiv F₁ F₂) :
    petscheLocalMinCritDiscrOrd v F₁ = petscheLocalMinCritDiscrOrd v F₂ := by
  unfold petscheLocalMinCritDiscrOrd
  have hset :
      { k : ℕ | ∃ F_v : HomogEndo K 1 3,
        StabZeroConjEquiv F₁ F_v ∧
        homogCritDiscr F_v ≠ 0 ∧
        (∀ p : Fin 2 × MonomIdx 1 3, v (F_v.coeffVec p) ≤ 1) ∧
        (ordPlace v (homogCritDiscr F_v)).toNat = k } =
      { k : ℕ | ∃ F_v : HomogEndo K 1 3,
        StabZeroConjEquiv F₂ F_v ∧
        homogCritDiscr F_v ≠ 0 ∧
        (∀ p : Fin 2 × MonomIdx 1 3, v (F_v.coeffVec p) ≤ 1) ∧
        (ordPlace v (homogCritDiscr F_v)).toNat = k } := by
    ext k
    constructor
    · rintro ⟨Fv, hstab, hcrit, hint, hk⟩
      exact ⟨Fv, stabZeroConjEquiv_trans (stabZeroConjEquiv_symm h) hstab, hcrit, hint, hk⟩
    · rintro ⟨Fv, hstab, hcrit, hint, hk⟩
      exact ⟨Fv, stabZeroConjEquiv_trans h hstab, hcrit, hint, hk⟩
  rw [hset]

lemma petscheLocalMinCritDiscrOrd_le_ordPlace_of_integral {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {F F_v : HomogEndo K 1 3}
    (hstab : StabZeroConjEquiv F F_v) (hcrit : homogCritDiscr F_v ≠ 0)
    (hint : ∀ p : Fin 2 × MonomIdx 1 3, v (F_v.coeffVec p) ≤ 1) :
    (petscheLocalMinCritDiscrOrd v F : ℤ) ≤ ordPlace v (homogCritDiscr F_v) := by
  have hv_crit : v (homogCritDiscr F_v) ≤ 1 := finitePlace_homogCritDiscr_le_one v F_v hint
  have hord_nn : 0 ≤ ordPlace v (homogCritDiscr F_v) :=
    (finitePlace_le_one_iff_ordPlace_nonneg v hcrit).mp hv_crit
  have hle : petscheLocalMinCritDiscrOrd v F ≤ (ordPlace v (homogCritDiscr F_v)).toNat :=
    Nat.sInf_le ⟨F_v, hstab, hcrit, hint, rfl⟩
  have hcast :
      ((ordPlace v (homogCritDiscr F_v)).toNat : ℤ) = ordPlace v (homogCritDiscr F_v) :=
    Int.toNat_of_nonneg hord_nn
  exact (Int.ofNat_le.mpr hle).trans_eq hcast

/-- Finite set of places dividing Petsche's minimal critical discriminant ideal $\mathfrak{D}_F$. -/
noncomputable def petscheCritBadPlaces {K : Type*} [Field K] [NumberField K]
    (F : HomogEndo K 1 3) (hres : homogResultant F ≠ 0) (hcrit : homogCritDiscr F ≠ 0) :
    Finset (FinitePlace K) :=
  let hspec := (exists_global_integral_stabZeroModel F hres hcrit).choose_spec
  (sUnitSupport (homogCritDiscr (exists_global_integral_stabZeroModel F hres hcrit).choose)
    hspec.2.2.1).filter (fun v => 0 < petscheLocalMinCritDiscrOrd v F)

lemma mem_petscheCritBadPlaces_iff {K : Type*} [Field K] [NumberField K]
    (F : HomogEndo K 1 3) (hres : homogResultant F ≠ 0) (hcrit : homogCritDiscr F ≠ 0)
    (v : FinitePlace K) :
    v ∈ petscheCritBadPlaces F hres hcrit ↔ 0 < petscheLocalMinCritDiscrOrd v F := by
  dsimp only [petscheCritBadPlaces]
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hpos => ⟨?_, hpos⟩⟩
  by_contra hnot
  have hspec := (exists_global_integral_stabZeroModel F hres hcrit).choose_spec
  have hord0 :
      ordPlace v (homogCritDiscr (exists_global_integral_stabZeroModel F hres hcrit).choose) = 0 :=
    ordPlace_eq_zero_of_notMem_sUnitSupport hspec.2.2.1 hnot
  have hle := petscheLocalMinCritDiscrOrd_le_ordPlace_of_integral v hspec.1 hspec.2.2.1
    (fun p => hspec.2.2.2 p v)
  omega

/-- **Petsche's Degree-Normalized Logarithmic Minimal Critical Discriminant**:
`petscheLogMinCritDiscr F hres hcrit = (1 / [K : ℚ]) * ∑_v ord_v(𝔇_F) * log N(v)`
(Petsche, *Compos. Math.* **148**(6), 2012, §2.2 & Conjecture 1). -/
noncomputable def petscheLogMinCritDiscr {K : Type*} [Field K] [NumberField K]
    (F : HomogEndo K 1 3) (hres : homogResultant F ≠ 0) (hcrit : homogCritDiscr F ≠ 0) : ℝ :=
  (∑ v ∈ petscheCritBadPlaces F hres hcrit,
    (petscheLocalMinCritDiscrOrd v F : ℝ) *
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
    (Module.finrank ℚ K : ℝ)

lemma petscheLogMinCritDiscr_nonneg {K : Type*} [Field K] [NumberField K]
    (F : HomogEndo K 1 3) (hres : homogResultant F ≠ 0) (hcrit : homogCritDiscr F ≠ 0) :
    0 ≤ petscheLogMinCritDiscr F hres hcrit := by
  unfold petscheLogMinCritDiscr
  refine div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    (finrank_rat_cast_pos K).le
  exact Real.log_nonneg
    (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)

lemma petscheLogMinCritDiscr_stabZeroConjEquiv {K : Type*} [Field K] [NumberField K]
    {F₁ F₂ : HomogEndo K 1 3}
    (hres₁ : homogResultant F₁ ≠ 0) (hcrit₁ : homogCritDiscr F₁ ≠ 0)
    (hres₂ : homogResultant F₂ ≠ 0) (hcrit₂ : homogCritDiscr F₂ ≠ 0)
    (hstab : StabZeroConjEquiv F₁ F₂) :
    petscheLogMinCritDiscr F₁ hres₁ hcrit₁ = petscheLogMinCritDiscr F₂ hres₂ hcrit₂ := by
  unfold petscheLogMinCritDiscr
  have hbad : petscheCritBadPlaces F₁ hres₁ hcrit₁ = petscheCritBadPlaces F₂ hres₂ hcrit₂ := by
    ext v
    rw [mem_petscheCritBadPlaces_iff, mem_petscheCritBadPlaces_iff,
      petscheLocalMinCritDiscrOrd_stabZeroConjEquiv v hstab]
  have hsum :
      (∑ v ∈ petscheCritBadPlaces F₁ hres₁ hcrit₁,
        (petscheLocalMinCritDiscrOrd v F₁ : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
      ∑ v ∈ petscheCritBadPlaces F₂ hres₂ hcrit₂,
        (petscheLocalMinCritDiscrOrd v F₂ : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    rw [hbad]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [petscheLocalMinCritDiscrOrd_stabZeroConjEquiv v hstab]
  rw [hsum]

/-- For any global $\mathcal{O}_K$-integral $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$-conjugate model
`F_int` of `F`, `petscheLogMinCritDiscr F hres hcrit ≤ absoluteLogHeight (homogCritDiscr F_int)`. -/
theorem petscheLogMinCritDiscr_le_absoluteLogHeight_homogCritDiscr
    {K : Type*} [Field K] [NumberField K]
    {F F_int : HomogEndo K 1 3}
    (hres : homogResultant F ≠ 0) (hcrit : homogCritDiscr F ≠ 0)
    (hstab : StabZeroConjEquiv F F_int)
    (hint : ∀ p : Fin 2 × MonomIdx 1 3, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) :
    petscheLogMinCritDiscr F hres hcrit ≤ absoluteLogHeight (homogCritDiscr F_int) := by
  have hcrit_int : homogCritDiscr F_int ≠ 0 :=
    (homogCritDiscr_stabZeroConjEquiv_ne_zero_iff hstab).mp hcrit
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  unfold petscheLogMinCritDiscr
  rw [div_le_iff₀ hn_pos, mul_comm (absoluteLogHeight _)]
  calc
    (∑ v ∈ petscheCritBadPlaces F hres hcrit,
        (petscheLocalMinCritDiscrOrd v F : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      ≤ ∑ v ∈ petscheCritBadPlaces F hres hcrit,
          (ordPlace v (homogCritDiscr F_int) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hle := petscheLocalMinCritDiscrOrd_le_ordPlace_of_integral v hstab hcrit_int
            (fun p => hint p v)
          have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
            Real.log_nonneg
              (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlog_nn
    _ ≤ (Module.finrank ℚ K : ℝ) * absoluteLogHeight (homogCritDiscr F_int) :=
        sum_ordPlace_mul_log_absNorm_le_finrank_mul_absoluteLogHeight _ hcrit_int
          (fun v _ => finitePlace_homogCritDiscr_le_one v F_int (fun p => hint p v))

/-! ## Section 3: Liouville Polynomial Root Height Bound and $\mathrm{Stab}_0(\mathrm{GL}_2(K))$-Upgrade -/

private lemma posLog_eq_log_max_one_local {t : ℝ} (ht : 0 ≤ t) :
    Real.posLog t = Real.log (max t 1) := by
  simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
  by_cases h1 : t ≤ 1
  · rw [max_eq_right h1, Real.log_one]
    exact max_eq_left (Real.log_nonpos ht h1)
  · push Not at h1
    rw [max_eq_left h1.le]
    exact max_eq_right (Real.log_nonneg h1.le)

private lemma finset_one_le_prod_real {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 1 ≤ g i) :
    1 ≤ ∏ i ∈ s, g i := by
  revert hg
  induction s using Finset.cons_induction with
  | empty => intro _; simp
  | cons a s ha ih =>
      intro hg
      rw [Finset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le
        (hg a (Finset.mem_cons_self a s))
        (ih fun i hi => hg i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma posLog_le_log_add_sum_posLog {I : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ j ∈ I, 0 ≤ f j) {K_c a : ℝ} (hK : 1 ≤ K_c) (ha : 0 ≤ a)
    (hle : a ≤ K_c * ∏ j ∈ I, max (f j) 1) :
    Real.posLog a ≤ Real.log K_c + ∑ j ∈ I, Real.posLog (f j) := by
  have hprod_ge1 : 1 ≤ ∏ j ∈ I, max (f j) 1 :=
    finset_one_le_prod_real I _ fun _ _ => le_max_right _ _
  have hrhs_ge1 : 1 ≤ K_c * ∏ j ∈ I, max (f j) 1 :=
    one_le_mul_of_one_le_of_one_le hK hprod_ge1
  have hmax_le : max a 1 ≤ K_c * ∏ j ∈ I, max (f j) 1 := max_le hle hrhs_ge1
  have hmax_pos : 0 < max a 1 := lt_of_lt_of_le zero_lt_one (le_max_right a 1)
  rw [posLog_eq_log_max_one_local ha]
  have hlog := Real.log_le_log hmax_pos hmax_le
  rw [Real.log_mul (zero_lt_one.trans_le hK).ne' (zero_lt_one.trans_le hprod_ge1).ne',
    Real.log_prod (fun j _ => (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')] at hlog
  refine hlog.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun j hj => (posLog_eq_log_max_one_local (hf j hj)).symm

private lemma elem_le_prod_max_one {I : Finset ℕ} {f : ℕ → ℝ} {j₀ : ℕ} (hj₀ : j₀ ∈ I) :
    f j₀ ≤ ∏ j ∈ I, max (f j) 1 := by
  refine Finset.induction_on I (fun h => False.elim (Finset.notMem_empty j₀ h))
    (fun a s ha ih h => ?_) hj₀
  rw [Finset.prod_insert ha]
  have hprod_ge1 : 1 ≤ ∏ j ∈ s, max (f j) 1 :=
    finset_one_le_prod_real s _ fun _ _ => le_max_right _ _
  have hmax_ge1 : 1 ≤ max (f a) 1 := le_max_right _ _
  rcases Finset.mem_insert.mp h with hja | hmem
  · rw [hja]
    calc
      f a ≤ max (f a) 1 := le_max_left _ _
      _ ≤ max (f a) 1 * ∏ j ∈ s, max (f j) 1 :=
          le_mul_of_one_le_right (zero_le_one.trans hmax_ge1) hprod_ge1
  · exact (ih hmem).trans
      (le_mul_of_one_le_left
        (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_right _ _)) hmax_ge1)

/-- **Liouville Polynomial Root Height Bound Over Any Number Field `K`**:
For any nonzero polynomial `P : Polynomial K` (`P ≠ 0`) and any root `x ∈ K` (`P.eval x = 0`),
`absoluteLogHeight x ≤ Real.log ((P.natDegree + 1 : ℕ) : ℝ) +
  ∑ j ∈ Finset.range P.natDegree,
    (absoluteLogHeight (P.coeff j) + absoluteLogHeight (P.coeff P.natDegree))`. -/
lemma absoluteLogHeight_root_of_poly_le {K : Type*} [Field K] [NumberField K]
    (P : Polynomial K) (hP : P ≠ 0) {x : K} (heval : P.eval x = 0) :
    absoluteLogHeight x ≤
      Real.log ((P.natDegree + 1 : ℕ) : ℝ) +
        ∑ j ∈ Finset.range P.natDegree,
          (absoluteLogHeight (P.coeff j) + absoluteLogHeight (P.coeff P.natDegree)) := by
  let m := P.natDegree
  have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
  have hsum_nn :
      0 ≤ ∑ j ∈ Finset.range m,
        (absoluteLogHeight (P.coeff j) + absoluteLogHeight (P.coeff m)) :=
    Finset.sum_nonneg fun j _ =>
      add_nonneg (absoluteLogHeight_nonneg _) (absoluteLogHeight_nonneg _)
  by_cases hx0 : x = 0
  · rw [hx0, absoluteLogHeight_zero]
    exact add_nonneg hlog_nn hsum_nn
  · have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
      have hc0 : P.coeff 0 = 0 := by rw [hC, Polynomial.eval_C] at heval; exact heval
      apply hP; rw [hC, hc0, Polynomial.C_0]
    have hcm_ne : P.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    let q : ℕ → K := fun j => P.coeff j / P.coeff m
    have hx_eq :
        x = -∑ j ∈ Finset.range m, q j * (x⁻¹) ^ (m - 1 - j) := by
      have hsum := heval
      rw [P.eval_eq_sum_range x] at hsum
      change (∑ j ∈ Finset.range (m + 1), P.coeff j * x ^ j) = 0 at hsum
      rw [Finset.sum_range_succ] at hsum
      have hdenom_ne : P.coeff m * x ^ (m - 1) ≠ 0 :=
        mul_ne_zero hcm_ne (pow_ne_zero _ hx0)
      apply mul_right_cancel₀ hdenom_ne
      have hlhs : x * (P.coeff m * x ^ (m - 1)) = P.coeff m * x ^ m := by
        have hpow : x * x ^ (m - 1) = x ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel hm_pos]
        calc
          x * (P.coeff m * x ^ (m - 1)) = P.coeff m * (x * x ^ (m - 1)) := by ring
          _ = P.coeff m * x ^ m := by rw [hpow]
      rw [hlhs, neg_mul, Finset.sum_mul]
      have hterms :
          (∑ j ∈ Finset.range m, q j * (x⁻¹) ^ (m - 1 - j) * (P.coeff m * x ^ (m - 1))) =
            ∑ j ∈ Finset.range m, P.coeff j * x ^ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ m - 1 := by
          have hj_lt := Finset.mem_range.mp hj; omega
        have hx_split : x ^ (m - 1) = x ^ j * x ^ (m - 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj_le]
        rw [hx_split, inv_pow]
        have hinv_cancel : (x ^ (m - 1 - j))⁻¹ * x ^ (m - 1 - j) = 1 :=
          inv_mul_cancel₀ (pow_ne_zero _ hx0)
        dsimp only [q]
        calc
          (P.coeff j / P.coeff m) * (x ^ (m - 1 - j))⁻¹ *
              (P.coeff m * (x ^ j * x ^ (m - 1 - j)))
            = ((P.coeff j / P.coeff m) * P.coeff m) * x ^ j *
                ((x ^ (m - 1 - j))⁻¹ * x ^ (m - 1 - j)) := by ring
          _ = P.coeff j * x ^ j := by
              rw [div_mul_cancel₀ _ hcm_ne, hinv_cancel, mul_one]
      rw [hterms]
      linear_combination hsum
    -- Local bound at every infinite place `w : InfinitePlace K`
    have hinf_pt : ∀ w : InfinitePlace K,
        Real.posLog (w x) ≤
          Real.log ((m + 1 : ℕ) : ℝ) + ∑ j ∈ Finset.range m, Real.posLog (w (q j)) := by
      intro w
      by_cases hw1 : w x ≤ 1
      · have h0 : Real.posLog (w x) = 0 := by
          rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w x)]
          exact hw1
        rw [h0]
        exact add_nonneg hlog_nn (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)
      · push Not at hw1
        have hwinv : w (x⁻¹) ≤ 1 := by
          rw [map_inv₀]
          exact inv_le_one_of_one_le₀ hw1.le
        have hsum_w : ∀ s : Finset ℕ, ∀ g : ℕ → K,
            w (∑ j ∈ s, g j) ≤ ∑ j ∈ s, w (g j) := by
          intro s g
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              exact (w.1.add_le _ _).trans (add_le_add le_rfl ih)
        have hwx_le :
            w x ≤ ((m + 1 : ℕ) : ℝ) * ∏ j ∈ Finset.range m, max (w (q j)) 1 := by
          have hw_neg : ∀ z : K, w (-z) = w z := fun z => w.1.map_neg z
          conv_lhs => rw [hx_eq]
          rw [hw_neg]
          have h1 := hsum_w (Finset.range m) (fun j => q j * (x⁻¹) ^ (m - 1 - j))
          have h2 :
              (∑ j ∈ Finset.range m, w (q j * (x⁻¹) ^ (m - 1 - j))) ≤
                ∑ _j ∈ Finset.range m, (∏ k ∈ Finset.range m, max (w (q k)) 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [map_mul, map_pow]
            have hpow1 : (w (x⁻¹)) ^ (m - 1 - j) ≤ 1 :=
              pow_le_one₀ (apply_nonneg w _) hwinv
            calc
              w (q j) * (w (x⁻¹)) ^ (m - 1 - j)
                ≤ w (q j) * 1 := mul_le_mul_of_nonneg_left hpow1 (apply_nonneg w _)
              _ = w (q j) := mul_one _
              _ ≤ ∏ k ∈ Finset.range m, max (w (q k)) 1 :=
                  elem_le_prod_max_one (f := fun k => w (q k)) hj
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
          have hprod_nn : 0 ≤ ∏ k ∈ Finset.range m, max (w (q k)) 1 :=
            Finset.prod_nonneg fun _ _ => le_trans zero_le_one (le_max_right _ _)
          have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hm_le hprod_nn))
        exact posLog_le_log_add_sum_posLog (fun j _ => apply_nonneg w (q j))
          (by exact_mod_cast Nat.succ_pos m) (apply_nonneg w x) hwx_le
    -- Local bound at every finite place `v : FinitePlace K`
    have hfin_pt : ∀ v : FinitePlace K,
        Real.posLog (v x) ≤ ∑ j ∈ Finset.range m, Real.posLog (v (q j)) := by
      intro v
      by_cases hv1 : v x ≤ 1
      · have h0 : Real.posLog (v x) = 0 := by
          rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v x)]
          exact hv1
        rw [h0]
        exact Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
      · push Not at hv1
        have hvinv : v (x⁻¹) ≤ 1 := by
          rw [map_inv₀]
          exact inv_le_one_of_one_le₀ hv1.le
        have hsum_v : ∀ s : Finset ℕ, ∀ g : ℕ → K,
            v (∑ j ∈ s, g j) ≤ ∏ j ∈ s, max (v (g j)) 1 := by
          intro s g
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.prod_cons]
              have hprod_ge1 : 1 ≤ ∏ j ∈ s, max (v (g j)) 1 :=
                finset_one_le_prod_real s _ fun _ _ => le_max_right _ _
              have hmax_ge1 : 1 ≤ max (v (g a)) 1 := le_max_right _ _
              refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
              · calc
                  v (g a) ≤ max (v (g a)) 1 := le_max_left _ _
                  _ ≤ max (v (g a)) 1 * ∏ j ∈ s, max (v (g j)) 1 :=
                      le_mul_of_one_le_right (zero_le_one.trans hmax_ge1) hprod_ge1
              · exact ih.trans
                  (le_mul_of_one_le_left (zero_le_one.trans hprod_ge1) hmax_ge1)
        have hvx_le :
            v x ≤ (1 : ℝ) * ∏ j ∈ Finset.range m, max (v (q j)) 1 := by
          rw [one_mul]
          conv_lhs => rw [hx_eq]
          rw [map_neg_eq_map]
          refine (hsum_v (Finset.range m) (fun j => q j * (x⁻¹) ^ (m - 1 - j))).trans ?_
          have hterm_le : ∀ j : ℕ,
              max (v (q j * (x⁻¹) ^ (m - 1 - j))) 1 ≤ max (v (q j)) 1 := by
            intro j
            refine max_le ?_ (le_max_right _ _)
            rw [map_mul, map_pow]
            have hpow1 : (v (x⁻¹)) ^ (m - 1 - j) ≤ 1 :=
              pow_le_one₀ (apply_nonneg v _) hvinv
            calc
              v (q j) * (v (x⁻¹)) ^ (m - 1 - j)
                ≤ v (q j) * 1 := mul_le_mul_of_nonneg_left hpow1 (apply_nonneg v _)
              _ = v (q j) := mul_one _
              _ ≤ max (v (q j)) 1 := le_max_left _ _
          have hprod_le : ∀ s : Finset ℕ,
              (∏ j ∈ s, max (v (q j * (x⁻¹) ^ (m - 1 - j))) 1) ≤
                ∏ j ∈ s, max (v (q j)) 1 := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.prod_cons]
                exact mul_le_mul (hterm_le a) ih
                  (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_right _ _))
                  (zero_le_one.trans (le_max_right _ _))
          exact hprod_le (Finset.range m)
        have hp := posLog_le_log_add_sum_posLog (fun j _ => apply_nonneg v (q j))
          le_rfl (apply_nonneg v x) hvx_le
        simpa [Real.log_one] using hp
    -- Sum infinite and finite places against `NumberField.logHeight₁_eq`
    let S₀ : Finset (FinitePlace K) := sUnitSupport x hx0
    have hfin_eq :
        (∑ᶠ v : FinitePlace K, Real.posLog (v x)) = ∑ v ∈ S₀, Real.posLog (v x) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      rw [Function.mem_support] at hv
      by_contra hnot
      have hord0 : ordPlace v x = 0 := ordPlace_eq_zero_of_notMem_sUnitSupport hx0 hnot
      have hv1 : v x = 1 := by
        rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hx0, hord0, neg_zero, zpow_zero]
      apply hv; rw [hv1, Real.posLog_one]
    have hqj_comb : ∀ j ∈ Finset.range m,
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (q j))) +
          (∑ v ∈ S₀, Real.posLog (v (q j))) ≤
            (Module.finrank ℚ K : ℝ) *
              (absoluteLogHeight (P.coeff j) + absoluteLogHeight (P.coeff m)) := by
      intro j _
      have h1 :
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (q j))) +
            (∑ v ∈ S₀, Real.posLog (v (q j))) ≤
              Height.logHeight₁ (q j) := by
        by_cases hqj0 : q j = 0
        · rw [hqj0]
          have hw0 :
              (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (0 : K))) = 0 := by
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [map_zero, Real.posLog_zero, mul_zero]
          have hv0 : (∑ v ∈ S₀, Real.posLog (v (0 : K))) = 0 := by
            refine Finset.sum_eq_zero fun v _ => ?_
            rw [map_zero, Real.posLog_zero]
          rw [hw0, hv0, add_zero, Height.logHeight₁_zero]
        · have hsupp : (fun v : FinitePlace K => Real.posLog (v (q j))).HasFiniteSupport := by
            refine (sUnitSupport (q j) hqj0).finite_toSet.subset fun v hv => ?_
            rw [Function.mem_support] at hv
            by_contra hnot
            have hord0 := ordPlace_eq_zero_of_notMem_sUnitSupport hqj0 hnot
            have hv1 : v (q j) = 1 := by
              rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hqj0, hord0, neg_zero, zpow_zero]
            apply hv; rw [hv1, Real.posLog_one]
          let T := hsupp.toFinset
          have hfin_q :
              (∑ v ∈ S₀, Real.posLog (v (q j))) ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v (q j)) := by
            have heq :
                (∑ᶠ v : FinitePlace K, Real.posLog (v (q j))) =
                  ∑ v ∈ S₀ ∪ T, Real.posLog (v (q j)) := by
              refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
              exact Finset.mem_union_right S₀ (hsupp.mem_toFinset.mpr hv)
            rw [heq]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun _ _ _ => Real.posLog_nonneg
          rw [NumberField.logHeight₁_eq (q j)]
          linarith
      have h2 : Height.logHeight₁ (q j) = (Module.finrank ℚ K : ℝ) * absoluteLogHeight (q j) :=
        logHeight₁_eq_finrank_mul_absoluteLogHeight (q j)
      have h3 : absoluteLogHeight (q j) ≤
          absoluteLogHeight (P.coeff j) + absoluteLogHeight (P.coeff m) :=
        absoluteLogHeight_div_le (P.coeff j) (P.coeff m)
      have hn_pos := (finrank_rat_cast_pos K).le
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 hn_pos))
    have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
    unfold absoluteLogHeight
    rw [div_le_iff₀ hn_pos, NumberField.logHeight₁_eq x, hfin_eq]
    have hinf_sum :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) ≤
          (Module.finrank ℚ K : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) +
            ∑ j ∈ Finset.range m,
              ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (q j)) := by
      calc
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x))
          ≤ ∑ w : InfinitePlace K,
              (w.mult : ℝ) *
                (Real.log ((m + 1 : ℕ) : ℝ) + ∑ j ∈ Finset.range m, Real.posLog (w (q j))) :=
            Finset.sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left (hinf_pt w) (Nat.cast_nonneg _)
        _ = (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) +
              ∑ w : InfinitePlace K,
                ∑ j ∈ Finset.range m, (w.mult : ℝ) * Real.posLog (w (q j)) := by
            simp_rw [mul_add, Finset.mul_sum]
            exact Finset.sum_add_distrib
        _ = (Module.finrank ℚ K : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) +
              ∑ j ∈ Finset.range m,
                ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (q j)) := by
            rw [← Finset.sum_mul, Finset.sum_comm]
            have hmult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
              exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
            rw [hmult]
    have hfin_sum :
        (∑ v ∈ S₀, Real.posLog (v x)) ≤
          ∑ j ∈ Finset.range m, ∑ v ∈ S₀, Real.posLog (v (q j)) := by
      calc
        (∑ v ∈ S₀, Real.posLog (v x))
          ≤ ∑ v ∈ S₀, ∑ j ∈ Finset.range m, Real.posLog (v (q j)) :=
            Finset.sum_le_sum fun v _ => hfin_pt v
        _ = ∑ j ∈ Finset.range m, ∑ v ∈ S₀, Real.posLog (v (q j)) := Finset.sum_comm
    have hcomb_sum := Finset.sum_le_sum hqj_comb
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hcomb_sum
    have hrhs_eq :
        (Real.log ((m + 1 : ℕ) : ℝ) +
          ∑ j ∈ Finset.range m,
            (absoluteLogHeight (P.coeff j) + absoluteLogHeight (P.coeff m))) *
          (Module.finrank ℚ K : ℝ) =
        (Module.finrank ℚ K : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) +
          (Module.finrank ℚ K : ℝ) *
            ∑ j ∈ Finset.range m,
              (absoluteLogHeight (P.coeff j) + absoluteLogHeight (P.coeff m)) := by
      ring
    change _ ≤
      (Real.log ((m + 1 : ℕ) : ℝ) +
        ∑ j ∈ Finset.range m,
          (absoluteLogHeight (P.coeff j) + absoluteLogHeight (P.coeff m))) *
        (Module.finrank ℚ K : ℝ)
    rw [hrhs_eq]
    linarith

private lemma fixedPointPoly_ne_zero_of_homogResultant_ne_zero
    {K : Type*} [Field K] {F₁ : HomogEndo K 1 3} (hres₁ : homogResultant F₁ ≠ 0) :
    Polynomial.X * dehomogHom K (F₁.coords 1) - dehomogHom K (F₁.coords 0) ≠ 0 := by
  intro hzero
  let f₀ : Polynomial K := dehomogHom K (F₁.coords 0)
  let f₁ : Polynomial K := dehomogHom K (F₁.coords 1)
  have hf₀_eq : f₀ = Polynomial.X * f₁ := (sub_eq_zero.mp hzero).symm
  let Kbar := AlgebraicClosure K
  let φ : K →+* Kbar := algebraMap K Kbar
  have hno_root := (homogResultant_ne_zero_iff_no_common_root (by omega : 1 ≤ 3) F₁).mp hres₁
  -- First rule out `f₁ = 0`
  have hf₁_ne : f₁ ≠ 0 := by
    intro hf₁0
    have hf₀0 : f₀ = 0 := by rw [hf₀_eq, hf₁0, mul_zero]
    have hv_ne : (![0, 1] : Fin 2 → Kbar) ≠ 0 := by
      intro h; have := congrFun h 1; norm_num at this
    refine hv_ne (hno_root ![0, 1] ?_)
    ext i
    change MvPolynomial.eval ![0, 1] (MvPolynomial.map φ (F₁.coords i)) = 0
    rw [eval_zero_one_eq_coeff_zero, ← dehomogHom_map, Polynomial.coeff_map]
    fin_cases i
    · change φ (f₀.coeff 0) = 0; rw [hf₀0]; simp
    · change φ (f₁.coeff 0) = 0; rw [hf₁0]; simp
  -- Show `f₁.natDegree ≤ 2`, so `f₁.coeff 3 = 0`
  have hf₀_deg : f₀.natDegree ≤ 3 := natDegree_dehomogHom_le (F₁.isHomog 0)
  have hf₁_deg2 : f₁.natDegree ≤ 2 := by
    have hmul_deg : (Polynomial.X * f₁).natDegree = f₁.natDegree + 1 := by
      have hX_ne : (Polynomial.X : Polynomial K) ≠ 0 := Polynomial.X_ne_zero
      rw [Polynomial.natDegree_mul hX_ne hf₁_ne, Polynomial.natDegree_X, add_comm]
    rw [hf₀_eq, hmul_deg] at hf₀_deg
    omega
  have hf₁_c3 : f₁.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Since `![1, 0]` cannot be a common root of `F₁`, `f₀.coeff 3 ≠ 0`, hence `f₁.coeff 2 ≠ 0`
  have hf₀_c3_ne : f₀.coeff 3 ≠ 0 := by
    intro hf₀_c3
    have hv_ne : (![1, 0] : Fin 2 → Kbar) ≠ 0 := by
      intro h; have := congrFun h 0; norm_num at this
    refine hv_ne (hno_root ![1, 0] ?_)
    ext i
    change MvPolynomial.eval ![1, 0] ((F₁.map φ).coords i) = 0
    rw [eval_one_zero_eq_coeff_dehomogHom (by omega : 1 ≤ 3) ((F₁.map φ).isHomog i)]
    change (dehomogHom Kbar (MvPolynomial.map φ (F₁.coords i))).coeff 3 = 0
    rw [← dehomogHom_map, Polynomial.coeff_map]
    fin_cases i
    · change φ (f₀.coeff 3) = 0; rw [hf₀_c3, map_zero]
    · change φ (f₁.coeff 3) = 0; rw [hf₁_c3, map_zero]
  have hf₁_c2_ne : f₁.coeff 2 ≠ 0 := by
    have hc : f₀.coeff (2 + 1) = f₁.coeff 2 := by
      rw [hf₀_eq, mul_comm, Polynomial.coeff_mul_X]
    exact hc ▸ hf₀_c3_ne
  have hf₁_deg_ge2 : 2 ≤ f₁.natDegree := Polynomial.le_natDegree_of_ne_zero hf₁_c2_ne
  have hmap_deg : (f₁.map φ).natDegree = f₁.natDegree :=
    f₁.natDegree_map_eq_of_injective φ.injective
  have hdeg_ne : (f₁.map φ).degree ≠ 0 := by
    refine Polynomial.degree_ne_of_natDegree_ne (n := 0) ?_
    rw [hmap_deg]; omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f₁.map φ) hdeg_ne
  have hα1 : (f₁.map φ).eval α = 0 := Polynomial.IsRoot.def.mp hα
  have hα0 : (f₀.map φ).eval α = 0 := by
    rw [hf₀_eq, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_X, hα1, mul_zero]
  have hv_ne : (![α, 1] : Fin 2 → Kbar) ≠ 0 := by
    intro h; have := congrFun h 1; norm_num at this
  refine hv_ne (hno_root ![α, 1] ?_)
  ext i
  change MvPolynomial.eval ![α, 1] (MvPolynomial.map φ (F₁.coords i)) = 0
  rw [← eval_dehomogHom, ← dehomogHom_map]
  fin_cases i
  · exact hα0
  · exact hα1

/-- **$\mathrm{Stab}_0(\mathrm{GL}_2(K))$ Model Upgrade**:
Upgrades any bounded-height $\mathrm{PGL}_2(K)$-conjugate model `F₁` of a cubic map
`F ∈ ℱ_{3,λ}(K)` (`FixesZeroWithMultiplier F lam`, `homogResultant F ≠ 0`, `homogCritDiscr F ≠ 0`)
into a global $\mathcal{O}_K$-integral $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$-conjugate model
`F_int ∈ ℱ_{3,λ}(K)` whose Weil height is explicitly bounded linearly in `H₁` and
`Real.log |(NumberField.discr K : ℝ)| / (2 * [K : ℚ])`. -/
lemma upgrade_pglModel_to_stabZeroModel
    {K : Type*} [Field K] [NumberField K]
    (F : HomogEndo K 1 3) (hres : homogResultant F ≠ 0) (hcrit : homogCritDiscr F ≠ 0)
    {lam : K} (hfix : FixesZeroWithMultiplier F lam)
    (A_K : Matrix (Fin 2) (Fin 2) K) (hAK : IsUnit A_K.det)
    (F₁ : HomogEndo K 1 3) (hproj₁ : HomogEndo.ProjEquiv (F.conj A_K hAK) F₁)
    {H₁ : ℝ} (hH₁ : 0 ≤ H₁)
    (hht₁ : ∀ p : Fin 2 × MonomIdx 1 3, absoluteLogHeight (F₁.coeffVec p) ≤ H₁) :
    ∃ F_int : HomogEndo K 1 3,
      StabZeroConjEquiv F F_int ∧
      FixesZeroWithMultiplier F_int lam ∧
      homogResultant F_int ≠ 0 ∧
      homogCritDiscr F_int ≠ 0 ∧
      (∀ p : Fin 2 × MonomIdx 1 3, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
      (∀ p : Fin 2 × MonomIdx 1 3,
        absoluteLogHeight (F_int.coeffVec p) ≤
          Real.log 3 +
            Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) +
            600000 * H₁ + 500000 * Real.log 30) := by
  have hres₁ : homogResultant F₁ ≠ 0 :=
    (homogResultant_pglConjEquiv_ne_zero_iff (by omega) ⟨A_K, hAK, hproj₁⟩).mp hres
  let p₀ : Fin 2 → K := A_K⁻¹ *ᵥ ![0, 1]
  have hAp₀ : A_K *ᵥ p₀ = ![0, 1] := by
    dsimp only [p₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A_K hAK, Matrix.one_mulVec]
  have hp₀_ne : p₀ ≠ 0 := by
    intro hp0
    have h01 : (A_K *ᵥ p₀) 1 = 0 := by rw [hp0, Matrix.mulVec_zero]; rfl
    rw [hAp₀] at h01; norm_num at h01
  -- Construct bounded-height matrix `T_K ∈ GL_2(K)` such that `IsZeroFixingMatrix (A_K * T_K)`
  have hex_T :
      ∃ (T_K : Matrix (Fin 2) (Fin 2) K) (hTK : IsUnit T_K.det),
        IsZeroFixingMatrix (A_K * T_K) ∧
        (∀ i j : Fin 2, absoluteLogHeight (T_K i j) ≤ 16 * H₁ + 12 * Real.log 5) := by
    have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    by_cases hp₀1 : p₀ 1 = 0
    · have hp₀0 : p₀ 0 ≠ 0 := by
        intro hp00
        apply hp₀_ne; ext i; fin_cases i
        · exact hp00
        · exact hp₀1
      have hAK00 : A_K 0 0 = 0 := by
        have h0 := congrFun hAp₀ 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp₀1, mul_zero, add_zero,
          Matrix.cons_val_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right hp₀0
      let T_K : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
      have hTK_det : T_K.det = -1 := by
        dsimp only [T_K]; rw [Matrix.det_fin_two]; norm_num
      have hTK : IsUnit T_K.det := by rw [hTK_det]; exact isUnit_one.neg
      have hzero : IsZeroFixingMatrix (A_K * T_K) := by
        change (A_K * T_K) 0 1 = 0
        dsimp only [T_K]
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [hAK00]
      refine ⟨T_K, hTK, hzero, fun i j => ?_⟩
      have hbound_nn : 0 ≤ 16 * H₁ + 12 * Real.log 5 := by linarith
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
        simpa [T_K, absoluteLogHeight_zero, absoluteLogHeight_one] using hbound_nn
    · let x₀ : K := p₀ 0 / p₀ 1
      let f₀ : Polynomial K := dehomogHom K (F₁.coords 0)
      let f₁ : Polynomial K := dehomogHom K (F₁.coords 1)
      let P_fix : Polynomial K := Polynomial.X * f₁ - f₀
      have hP_ne : P_fix ≠ 0 := fixedPointPoly_ne_zero_of_homogResultant_ne_zero hres₁
      -- Verify `P_fix.eval x₀ = 0`
      have hP_eval : P_fix.eval x₀ = 0 := by
        obtain ⟨hev0, _, _, _⟩ :=
          fixesZeroWithMultiplier_eval_and_ratio (by omega) hres hfix
        let c_ev : K := F.eval ![0, 1] 1
        have hFev : F.eval ![0, 1] = c_ev • ![0, 1] := by
          ext i; fin_cases i
          · simp [hev0]
          · simp [c_ev]
        have hconj_ev : (F.conj A_K hAK).eval p₀ = c_ev • p₀ := by
          rw [HomogEndo.eval_conj, hAp₀, hFev, Matrix.mulVec_smul]
        rcases hproj₁ with ⟨u, hu⟩
        have hF₁_ev : ∀ i : Fin 2, F₁.eval p₀ i = (u : K) * c_ev * p₀ i := by
          intro i
          change MvPolynomial.eval p₀ (F₁.coords i) = _
          rw [hu i, map_mul, MvPolynomial.eval_C]
          have hci := congrFun hconj_ev i
          change MvPolynomial.eval p₀ ((F.conj A_K hAK).coords i) = c_ev * p₀ i at hci
          rw [hci]; ring
        have hrel : p₀ 1 * F₁.eval p₀ 0 = p₀ 0 * F₁.eval p₀ 1 := by
          rw [hF₁_ev 0, hF₁_ev 1]; ring
        have hd0 : F₁.eval p₀ 0 = (p₀ 1) ^ 3 * f₀.eval x₀ :=
          eval_eq_pow_mul_eval_dehomogHom (F₁.isHomog 0) p₀ hp₀1
        have hd1 : F₁.eval p₀ 1 = (p₀ 1) ^ 3 * f₁.eval x₀ :=
          eval_eq_pow_mul_eval_dehomogHom (F₁.isHomog 1) p₀ hp₀1
        rw [hd0, hd1] at hrel
        have hpow4 : (p₀ 1) ^ 4 ≠ 0 := pow_ne_zero 4 hp₀1
        have hf0_x0 : f₀.eval x₀ = x₀ * f₁.eval x₀ := by
          apply mul_left_cancel₀ hpow4
          dsimp only [x₀]
          calc
            (p₀ 1) ^ 4 * f₀.eval (p₀ 0 / p₀ 1)
              = p₀ 1 * ((p₀ 1) ^ 3 * f₀.eval (p₀ 0 / p₀ 1)) := by ring
            _ = p₀ 0 * ((p₀ 1) ^ 3 * f₁.eval (p₀ 0 / p₀ 1)) := hrel
            _ = (p₀ 1) ^ 4 * ((p₀ 0 / p₀ 1) * f₁.eval (p₀ 0 / p₀ 1)) := by
                field_simp [hp₀1]
        dsimp only [P_fix]
        simp [hf0_x0]
      -- Bound `P_fix.natDegree ≤ 4` and every `absoluteLogHeight (P_fix.coeff k)`
      have hP_deg4 : P_fix.natDegree ≤ 4 := by
        dsimp only [P_fix]
        rw [sub_eq_add_neg]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_X]
          have hf1_le : f₁.natDegree ≤ 3 := natDegree_dehomogHom_le (F₁.isHomog 1)
          omega
        · rw [Polynomial.natDegree_neg]
          exact (natDegree_dehomogHom_le (F₁.isHomog 0)).trans (by omega)
      have hfi_coeff_ht : ∀ (i : Fin 2) (r : ℕ),
          absoluteLogHeight ((dehomogHom K (F₁.coords i)).coeff r) ≤ H₁ := by
        intro i r
        rw [coeff_dehomogHom (F₁.isHomog i) r]
        split_ifs with hr
        · exact hht₁ (i, binaryMonom 3 ⟨r, Nat.lt_succ_of_le hr⟩)
        · rw [absoluteLogHeight_zero]; exact hH₁
      have hP_coeff_ht : ∀ k : ℕ,
          absoluteLogHeight (P_fix.coeff k) ≤ 2 * H₁ + Real.log 5 := by
        intro k
        have hlog2_5 : Real.log 2 ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
        dsimp only [P_fix]
        rw [Polynomial.coeff_sub]
        have hs := absoluteLogHeight_sub_le ((Polynomial.X * f₁).coeff k) (f₀.coeff k)
        have hXf : absoluteLogHeight ((Polynomial.X * f₁).coeff k) ≤ H₁ := by
          cases k with
          | zero =>
              simp [absoluteLogHeight_zero, hH₁]
          | succ k' =>
              rw [mul_comm, Polynomial.coeff_mul_X]
              exact hfi_coeff_ht 1 k'
        have hf0k : absoluteLogHeight (f₀.coeff k) ≤ H₁ := hfi_coeff_ht 0 k
        linarith
      have hx₀_ht : absoluteLogHeight x₀ ≤ 16 * H₁ + 12 * Real.log 5 := by
        have hroot := absoluteLogHeight_root_of_poly_le P_fix hP_ne hP_eval
        have hlog_deg : Real.log ((P_fix.natDegree + 1 : ℕ) : ℝ) ≤ Real.log 5 :=
          Real.log_le_log (by exact_mod_cast Nat.succ_pos _)
            (by exact_mod_cast Nat.succ_le_succ hP_deg4)
        have hsum_le :
            (∑ j ∈ Finset.range P_fix.natDegree,
              (absoluteLogHeight (P_fix.coeff j) +
                absoluteLogHeight (P_fix.coeff P_fix.natDegree))) ≤
              (P_fix.natDegree : ℝ) * (4 * H₁ + 2 * Real.log 5) := by
          calc
            (∑ j ∈ Finset.range P_fix.natDegree,
                (absoluteLogHeight (P_fix.coeff j) +
                  absoluteLogHeight (P_fix.coeff P_fix.natDegree)))
              ≤ ∑ _j ∈ Finset.range P_fix.natDegree, (4 * H₁ + 2 * Real.log 5) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have h1 := hP_coeff_ht j
                have h2 := hP_coeff_ht P_fix.natDegree
                linarith
            _ = (P_fix.natDegree : ℝ) * (4 * H₁ + 2 * Real.log 5) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hdeg_cast : (P_fix.natDegree : ℝ) ≤ 4 := by exact_mod_cast hP_deg4
        have hmul_le :
            (P_fix.natDegree : ℝ) * (4 * H₁ + 2 * Real.log 5) ≤
              4 * (4 * H₁ + 2 * Real.log 5) :=
          mul_le_mul_of_nonneg_right hdeg_cast (by linarith)
        linarith
      let T_K : Matrix (Fin 2) (Fin 2) K := !![1, x₀; 0, 1]
      have hTK_det : T_K.det = 1 := by
        simp [T_K, Matrix.det_fin_two]
      have hTK : IsUnit T_K.det := by rw [hTK_det]; exact isUnit_one
      have hzero : IsZeroFixingMatrix (A_K * T_K) := by
        change (A_K * T_K) 0 1 = 0
        dsimp only [T_K, x₀]
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        have h0 := congrFun hAp₀ 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero] at h0
        apply mul_right_cancel₀ hp₀1
        rw [zero_mul]
        calc
          (A_K 0 0 * (p₀ 0 / p₀ 1) + A_K 0 1) * p₀ 1
            = A_K 0 0 * ((p₀ 0 / p₀ 1) * p₀ 1) + A_K 0 1 * p₀ 1 := by ring
          _ = A_K 0 0 * p₀ 0 + A_K 0 1 * p₀ 1 := by rw [div_mul_cancel₀ _ hp₀1]
          _ = 0 := h0
      refine ⟨T_K, hTK, hzero, fun i j => ?_⟩
      have hbound_nn : 0 ≤ 16 * H₁ + 12 * Real.log 5 := by linarith
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simpa [T_K, absoluteLogHeight_one] using hbound_nn
      · simpa [T_K] using hx₀_ht
      · simpa [T_K, absoluteLogHeight_zero] using hbound_nn
      · simpa [T_K, absoluteLogHeight_one] using hbound_nn
  obtain ⟨T_K, hTK, hAT_zero, hTK_ht⟩ := hex_T
  let H_T : ℝ := 16 * H₁ + 12 * Real.log 5
  have hHT_nn : 0 ≤ H_T := by
    dsimp only [H_T]
    have : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    linarith
  let F₂ : HomogEndo K 1 3 := F₁.conj T_K hTK
  have hF₂_ht_raw :=
    absoluteLogHeight_conj_coeffVec_le (N := 1) (d := 3) F₁ hH₁ hht₁ T_K hTK hHT_nn hTK_ht
  have hF₂_ht : ∀ p : Fin 2 × MonomIdx 1 3,
      absoluteLogHeight (F₂.coeffVec p) ≤ 36900 * H₁ + 30000 * Real.log 30 := by
    intro p
    dsimp only [F₂]
    have hp := hF₂_ht_raw p
    have hfac2 : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac2] at hp
    norm_num at hp
    have hlog2_30 : Real.log 2 ≤ Real.log 30 := Real.log_le_log (by norm_num) (by norm_num)
    have hlog5_30 : Real.log 5 ≤ Real.log 30 := Real.log_le_log (by norm_num) (by norm_num)
    have hlog16_30 : Real.log 16 ≤ Real.log 30 := Real.log_le_log (by norm_num) (by norm_num)
    have hlog30_nn : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
    dsimp only [H_T] at hp
    linarith
  have : Nonempty (Fin 2 × MonomIdx 1 3) :=
    ⟨(0, ⟨Finsupp.single 0 3, by simp [Finsupp.degree_single]⟩)⟩
  obtain ⟨c_K, hcK_ne, hcK_int, hcK_ht⟩ :=
    exists_integral_projective_scale_height_le F₂.coeffVec
  let F_int : HomogEndo K 1 3 := F₂.smul c_K
  let A_stab : Matrix (Fin 2) (Fin 2) K := A_K * T_K
  have hAstab : IsUnit A_stab.det := by
    dsimp only [A_stab]; rw [Matrix.det_mul]; exact hAK.mul hTK
  have hstab : StabZeroConjEquiv F F_int := by
    rcases hproj₁ with ⟨u1, hu1⟩
    have hF₁_eq : F₁ = (F.conj A_K hAK).smul (u1 : K) := by
      apply HomogEndo.ext; intro i; exact hu1 i
    refine ⟨A_stab, hAstab, hAT_zero, Units.mk0 c_K hcK_ne * u1, fun i => ?_⟩
    dsimp only [F_int, F₂, A_stab]
    rw [hF₁_eq, HomogEndo.smul_conj, HomogEndo.conj_conj]
    dsimp only [HomogEndo.smul]
    rw [← mul_assoc, ← MvPolynomial.C_mul]; rfl
  have hfix_int : FixesZeroWithMultiplier F_int lam :=
    (fixesZeroWithMultiplier_stabZeroConjEquiv_iff hstab).mp hfix
  have hres_int : homogResultant F_int ≠ 0 :=
    (homogResultant_pglConjEquiv_ne_zero_iff (by omega)
      (stabZeroConjEquiv_imp_pglConjEquiv hstab)).mp hres
  have hcrit_int : homogCritDiscr F_int ≠ 0 :=
    (homogCritDiscr_stabZeroConjEquiv_ne_zero_iff hstab).mp hcrit
  have hint_int : ∀ p : Fin 2 × MonomIdx 1 3, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1 := by
    intro p v
    change v ((F₂.smul c_K).coeffVec p) ≤ 1
    rw [HomogEndo.coeffVec_smul]
    exact hcK_int p v
  refine ⟨F_int, hstab, hfix_int, hres_int, hcrit_int, hint_int, fun p => ?_⟩
  change absoluteLogHeight ((F₂.smul c_K).coeffVec p) ≤ _
  rw [HomogEndo.coeffVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 := hcK_ht p
  have hcard8 : (Fintype.card (Fin 2 × MonomIdx 1 3) : ℝ) = 8 := by
    have hc := card_fin_two_prod_monomIdx_one 3
    exact_mod_cast hc
  have hsum_F₂ :
      (∑ j : Fin 2 × MonomIdx 1 3, absoluteLogHeight (F₂.coeffVec j)) ≤
        8 * (36900 * H₁ + 30000 * Real.log 30) := by
    calc
      (∑ j : Fin 2 × MonomIdx 1 3, absoluteLogHeight (F₂.coeffVec j))
        ≤ ∑ _j : Fin 2 × MonomIdx 1 3, (36900 * H₁ + 30000 * Real.log 30) :=
          Finset.sum_le_sum fun j _ => hF₂_ht j
      _ = (Fintype.card (Fin 2 × MonomIdx 1 3) : ℝ) * (36900 * H₁ + 30000 * Real.log 30) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 8 * (36900 * H₁ + 30000 * Real.log 30) := by rw [hcard8]
  have hlog30_pos : 0 < Real.log 30 := Real.log_pos (by norm_num)
  linarith

/-! ## Section 4: Effective Petsche Cubic Shafarevich and Minimal Critical Discriminant Bound -/

/-- **Effective Petsche Cubic Shafarevich and Polynomial Minimal Critical Discriminant Theorem**:
Let $5 \le n$ (e.g. $5 \le n \le 9$ enumerating $\{[0 : 1]\} \cup \mathrm{Crit}(F) \cup F(\mathrm{Crit}(F))$),
$d_{\max} \ge 1$, and $\varepsilon > 0$. There exists an effective constant
$C_{\mathrm{petsche}} > 0$ (depending only on $n$, $d_{\max}$, and $\varepsilon$, completely
independent of the class number $h_K$, unit regulator $R_K$, $|S|$, and multiplier $\lambda \in K$)
such that for every algebraic number field $K$ (`[K : ℚ] ≤ d_max`), every finite Galois extension
$E / K$, every finite set of places $S$ of $K$, every multiplier $\lambda \in K$, and every
cubic rational map $F \in \mathcal{F}_{3,\lambda}(K)$ (`homogResultant F ≠ 0`,
`homogCritDiscr F ≠ 0`, `FixesZeroWithMultiplier F lam`) whose basepoint $[0 : 1]$, four critical
points, and critical values lie in a $\mathrm{Gal}(E/K)$-invariant projective configuration
$Q : \mathrm{Fin}\; n \to \mathrm{Fin}\; 2 \to E$ in general linear position with linear good
reduction outside $S$:
1. There exists an explicit global $\mathcal{O}_K$-integral model $F_{\mathrm{int}} \in \mathcal{F}_{3,\lambda}(K)$
   in the **same $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$-conjugacy class** (`StabZeroConjEquiv F F_int`,
   `FixesZeroWithMultiplier F_int lam`, `homogResultant F_int ≠ 0`, `homogCritDiscr F_int ≠ 0`), and
2. Every coefficient height $h(F_{\mathrm{int}, p})$, Petsche's logarithmic minimal critical
   discriminant `petscheLogMinCritDiscr F`, and Silverman/Szpiro–Tepper–Williams' logarithmic
   minimal dynamical resultant `dynamicalLogMinResultant F` are bounded by
   $$C_{\mathrm{petsche}} \cdot |\mathrm{discr}(K)|^{n! + \varepsilon}
       \cdot \left(\prod_{v \in S} N(v)\right)^{n! - 1 + \varepsilon}.$$

Directly advances Petsche (*Compos. Math.* **148**(6), 2012, Theorem 1 and Conjecture 1,
`arXiv:1109.3226`) by making the cubic Shafarevich finiteness theorem effective and establishing an
unconditional class-number-free and regulator-free polynomial minimal critical discriminant bound
across bounded-degree number fields `[K : ℚ] ≤ d_max`, with zero parity obstruction for $d = 3$. -/
theorem petsche_cubic_effective_shafarevich_and_minimal_critical_discriminant
    {n : ℕ} (hn : 5 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_petsche : ℝ, 0 < C_petsche ∧
      ∀ {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
        [Algebra K E] [IsGalois K E],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (lam : K) (F : HomogEndo K 1 3)
          (hF_res : homogResultant F ≠ 0)
          (hF_crit : homogCritDiscr F ≠ 0)
          (_hF_fix : FixesZeroWithMultiplier F lam)
          (Q : Fin n → Fin 2 → E)
          (hQ_glp : FamilyInGeneralLinearPosition Q)
          (hQ_gal : IsGaloisInvariantProjectiveFamily K Q)
          (_hQ_good : HasLinearGoodReductionOutside K S Q)
          (r₀ : Fin n) (_hr₀ : ProjEquiv (Q r₀) (![0, 1] : Fin 2 → E))
          (crit : Fin 4 ↪ Fin n) (val : Fin 4 → Fin n)
          (_hcrit_W : ∀ a : Fin 4,
            MvPolynomial.eval (Q (crit a)) (homogWronskian (F.map (algebraMap K E))) = 0)
          (_hcrit_val : ∀ a : Fin 4,
            ProjEquiv ((F.map (algebraMap K E)).eval (Q (crit a))) (Q (val a))),
          ∃ F_int : HomogEndo K 1 3,
            StabZeroConjEquiv F F_int ∧
            FixesZeroWithMultiplier F_int lam ∧
            homogResultant F_int ≠ 0 ∧
            homogCritDiscr F_int ≠ 0 ∧
            (∀ p : Fin 2 × MonomIdx 1 3, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
            (∀ p : Fin 2 × MonomIdx 1 3,
              absoluteLogHeight (F_int.coeffVec p) ≤
                C_petsche * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((n.factorial - 1 : ℕ) : ℝ) + ε)) ∧
            petscheLogMinCritDiscr F hF_res hF_crit ≤
              C_petsche * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                  (((n.factorial - 1 : ℕ) : ℝ) + ε) ∧
            dynamicalLogMinResultant (by omega) F hF_res ≤
              C_petsche * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                  (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
  obtain ⟨C_res, hCres_pos, hportrait⟩ :=
    portrait_and_differential_good_reduction_effective_shafarevich_and_minimal_resultant
      (d := 3) (n := n) (by omega) (by omega) d_max hε
  let C_int : ℝ := Real.log 3 + 1 + 600000 * C_res + 500000 * Real.log 30
  let C_petsche : ℝ := 384 * C_int + 275 * Real.log 30 + C_res + 1
  have hlog30_pos : 0 < Real.log 30 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hCint_pos : 0 < C_int := by dsimp only [C_int]; positivity
  have hCpet_pos : 0 < C_petsche := by dsimp only [C_petsche]; positivity
  refine ⟨C_petsche, hCpet_pos, ?_⟩
  intro K E _ _ _ _ _ _ hdeg_K S lam F hF_res hF_crit hF_fix Q hQ_glp hQ_gal hQ_good
    r₀ hr₀ crit val hcrit_W hcrit_val
  -- 1. Construct the singleton `Gal(E/K)`-invariant orbit `O = {r₀}` of odd size `|O| = 1`
  have hO_inv :
      ∀ σ_E : Gal(E/K), ∀ r ∈ ({r₀} : Finset (Fin n)),
        galPermHom le_rfl (by omega) hQ_glp hQ_gal σ_E r ∈ ({r₀} : Finset (Fin n)) := by
    intro σ_E r hr
    rw [Finset.mem_singleton] at hr ⊢
    rw [hr]
    -- Since `Q r₀ ~ ![0, 1]` and `σ_E (![0, 1]) = ![0, 1]`, `σ_E (Q r₀) ~ Q r₀`
    have hσ_r0 : ProjEquiv (fun i => σ_E (Q r₀ i)) (Q r₀) := by
      have ⟨u, hu⟩ := hr₀
      have h1 : ProjEquiv (fun i => σ_E (Q r₀ i)) (![0, 1] : Fin 2 → E) := by
        refine ⟨Units.mk0 (σ_E (u : E)) ((map_ne_zero σ_E.toRingHom).mpr u.ne_zero), ?_⟩
        ext i
        have hi := congrFun hu i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        change (![0, 1] : Fin 2 → E) i = σ_E (u : E) * σ_E (Q r₀ i)
        rw [← map_mul, ← hi]
        fin_cases i <;> simp
      exact ProjEquiv.trans h1 (ProjEquiv.symm hr₀)
    -- Compare with `galPermHom` defining property `ProjEquiv (fun i => σ_E (Q r₀ i)) (Q (φ σ_E r₀))`
    let r₁ := galPermHom le_rfl (by omega : 1 + 1 ≤ n) hQ_glp hQ_gal σ_E r₀
    have hσ_r1 : ProjEquiv (fun i => σ_E (Q r₀ i)) (Q r₁) := by
      dsimp only [r₁, galPermHom, MonoidHom.coe_mk, OneHom.coe_mk]
      exact (hQ_gal σ_E).choose_spec r₀
    have hproj_01 : ProjEquiv (Q r₀) (Q r₁) := hσ_r0.symm.trans hσ_r1
    by_contra hne
    have hne' : r₀ ≠ r₁ := fun h => hne h.symm
    -- Two distinct points in `FamilyInGeneralLinearPosition Q` cannot be `ProjEquiv`
    let f2 : Fin 2 ↪ Fin n := ⟨![r₀, r₁], pairEmb_injective_of_ne hne'⟩
    have hdet_ne : (tupleColMatrix Q f2).det ≠ 0 := (hQ_glp f2).ne_zero
    apply hdet_ne
    rcases hproj_01 with ⟨u, hu⟩
    have hcol0 : Q r₁ 0 = (u : E) * Q r₀ 0 := congrFun hu 0
    have hcol1 : Q r₁ 1 = (u : E) * Q r₀ 1 := congrFun hu 1
    rw [Matrix.det_fin_two (tupleColMatrix Q f2 : Matrix (Fin 2) (Fin 2) E)]
    dsimp only [tupleColMatrix, Matrix.of_apply, f2, Function.Embedding.coeFn_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcol0, hcol1]
    ring
  have h_bezout :
      Nat.Coprime (3 - 1) 2 ∨
        ∃ O : Finset (Fin n),
          (∀ σ_E : Gal(E/K), ∀ r ∈ O,
            galPermHom le_rfl (by omega) hQ_glp hQ_gal σ_E r ∈ O) ∧
          Nat.Coprime O.card 2 :=
    Or.inr ⟨{r₀}, hO_inv, by simp⟩
  -- 2. Verify multiplicity `2` at each of the `4` critical points (`4 * 2 = 8 ≥ 7 = 2 * 3 + 1`)
  have hQ_ne : ∀ r : Fin n, Q r ≠ 0 :=
    ne_zero_of_generalLinearPosition (by omega : 1 + 1 ≤ n) hQ_glp
  have hF_mult : ∀ a : Fin 4,
      HasLocalMultiplicityAt (F.map (algebraMap K E)) (Q (crit a)) (Q (val a)) 2 :=
    fun a =>
      eval_homogWronskian_eq_zero_imp_hasLocalMultiplicityAt_two
        (F.map (algebraMap K E)) (hQ_ne (crit a)) (hcrit_W a) (hcrit_val a)
  have hmult_sum : 2 * 3 + 1 ≤ ∑ _a : Fin 4, 2 := by decide
  obtain ⟨A_K, hAK, F₁, _, hproj₁, _, hht₁, hmin_res⟩ :=
    hportrait hdeg_K S F hF_res Q hQ_glp hQ_gal hQ_good crit val (fun _ => 2)
      hmult_sum hF_mult h_bezout
  -- 3. Upgrade `F₁` to a global `𝓞 K`-integral `Stab_0(PGL_2(K))`-conjugate model `F_int ∈ ℱ_{3,λ}(K)`
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : 1 ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : 1 ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hcast : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hcast
  let X_bnd : ℝ := D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hX_ge1 : 1 ≤ X_bnd :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  have hH₁_nn : 0 ≤ C_res * X_bnd := mul_nonneg hCres_pos.le (zero_le_one.trans hX_ge1)
  have hht₁' : ∀ p, absoluteLogHeight (F₁.coeffVec p) ≤ C_res * X_bnd := by
    intro p; simpa only [X_bnd, D_K, N_S, mul_assoc] using hht₁ p
  obtain ⟨F_int, hstab, hfix_int, hres_int, hcrit_int, hint_int, hFint_ht_raw⟩ :=
    upgrade_pglModel_to_stabZeroModel F hF_res hF_crit hF_fix A_K hAK F₁ hproj₁ hH₁_nn hht₁'
  have hlogDK_le_X :
      Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ X_bnd := by
    have hnK_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast finrank_rat_pos K
    have hdiv : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ Real.log D_K :=
      div_le_self (Real.log_nonneg hDK_ge1) (by linarith)
    have hlog_le : Real.log D_K ≤ D_K := by
      have hs := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hDK_ge1); linarith
    have hrpow : D_K ≤ D_K ^ ((n.factorial : ℝ) + ε) := by
      conv_lhs => rw [← Real.rpow_one D_K]
      refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
      have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      linarith
    have hmul_X : D_K ^ ((n.factorial : ℝ) + ε) ≤ X_bnd :=
      le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
        (Real.one_le_rpow hNS_ge1 (by positivity))
    linarith
  have hFint_ht : ∀ p : Fin 2 × MonomIdx 1 3,
      absoluteLogHeight (F_int.coeffVec p) ≤ C_int * X_bnd := by
    intro p
    have hp := hFint_ht_raw p
    have h1 := le_mul_of_one_le_right hlog3_pos.le hX_ge1
    have h2 := le_mul_of_one_le_right (mul_nonneg (by norm_num) hlog30_pos.le :
      (0 : ℝ) ≤ 500000 * Real.log 30) hX_ge1
    dsimp only [C_int, D_K] at hp ⊢
    linarith
  have hCint_X_nn : 0 ≤ C_int * X_bnd := mul_nonneg hCint_pos.le (zero_le_one.trans hX_ge1)
  have hcrit_min_le :
      petscheLogMinCritDiscr F hF_res hF_crit ≤ C_petsche * X_bnd := by
    have h1 := petscheLogMinCritDiscr_le_absoluteLogHeight_homogCritDiscr
      hF_res hF_crit hstab hint_int
    have h2 := absoluteLogHeight_homogCritDiscr_le F_int hCint_X_nn hFint_ht
    have h3 := le_mul_of_one_le_right (mul_nonneg (by norm_num) hlog30_pos.le :
      (0 : ℝ) ≤ 275 * Real.log 30) hX_ge1
    have h4 : 0 ≤ C_res * X_bnd := hH₁_nn
    dsimp only [C_petsche]
    linarith
  have hCint_le_Cpet : C_int * X_bnd ≤ C_petsche * X_bnd := by
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hX_ge1)
    dsimp only [C_petsche]
    linarith
  have hCres_le_Cpet : C_res * X_bnd ≤ C_petsche * X_bnd := by
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hX_ge1)
    dsimp only [C_petsche]
    linarith
  refine ⟨F_int, hstab, hfix_int, hres_int, hcrit_int, hint_int, ?_, ?_, ?_⟩
  · intro p
    simpa only [X_bnd, D_K, N_S, mul_assoc] using (hFint_ht p).trans hCint_le_Cpet
  · simpa only [X_bnd, D_K, N_S, mul_assoc] using hcrit_min_le
  · have hm : dynamicalLogMinResultant (by omega) F hF_res ≤ C_res * X_bnd := by
      simpa only [X_bnd, D_K, N_S, mul_assoc] using hmin_res
    simpa only [X_bnd, D_K, N_S, mul_assoc] using hm.trans hCres_le_Cpet

/-- **Effective Northcott Finiteness of $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$-Conjugacy Classes in $\mathcal{F}_{3,\lambda}(K)$**:
Makes Petsche (*Compos. Math.* **148**(6), 2012, Theorem 1) effective: for every fixed number field
$K$ (`[K : ℚ] ≤ d_max`) and finite set of places $S$ of $K$, there exists a finite set
`RepSet : Finset (HomogEndo K 1 3)` of global $\mathcal{O}_K$-integral cubic models with
non-vanishing resultant and critical discriminant such that **uniformly for all multipliers
$\lambda \in K$**, every $F \in \mathcal{F}_{3,\lambda}(K)$ whose basepoint, critical locus, and
critical values lie in an $n$-point Galois-invariant configuration with linear good reduction
outside $S$ is $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$-conjugate to an element `F_int ∈ RepSet`
satisfying `FixesZeroWithMultiplier F_int lam`. -/
theorem finite_stabZero_conjugacy_classes_petsche_cubic
    {n : ℕ} (hn : 5 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε)
    (K : Type*) [Field K] [NumberField K] (hdeg_K : Module.finrank ℚ K ≤ d_max)
    (S : Finset (FinitePlace K)) :
    ∃ RepSet : Finset (HomogEndo K 1 3),
      (∀ F_int ∈ RepSet,
        homogResultant F_int ≠ 0 ∧
        homogCritDiscr F_int ≠ 0 ∧
        ∀ p : Fin 2 × MonomIdx 1 3, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
      ∀ {E : Type*} [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
        (lam : K) (F : HomogEndo K 1 3)
        (_hF_res : homogResultant F ≠ 0)
        (_hF_crit : homogCritDiscr F ≠ 0)
        (_hF_fix : FixesZeroWithMultiplier F lam)
        (Q : Fin n → Fin 2 → E)
        (_hQ_glp : FamilyInGeneralLinearPosition Q)
        (_hQ_gal : IsGaloisInvariantProjectiveFamily K Q)
        (_hQ_good : HasLinearGoodReductionOutside K S Q)
        (r₀ : Fin n) (_hr₀ : ProjEquiv (Q r₀) (![0, 1] : Fin 2 → E))
        (crit : Fin 4 ↪ Fin n) (val : Fin 4 → Fin n)
        (_hcrit_W : ∀ a : Fin 4,
          MvPolynomial.eval (Q (crit a)) (homogWronskian (F.map (algebraMap K E))) = 0)
        (_hcrit_val : ∀ a : Fin 4,
          ProjEquiv ((F.map (algebraMap K E)).eval (Q (crit a))) (Q (val a))),
        ∃ F_int ∈ RepSet,
          StabZeroConjEquiv F F_int ∧ FixesZeroWithMultiplier F_int lam := by
  obtain ⟨C_pet, hCpet_pos, hmain⟩ :=
    petsche_cubic_effective_shafarevich_and_minimal_critical_discriminant hn d_max hε
  let B_ht : ℝ :=
    C_pet * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
        (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hfin_B :
      { x : K | absoluteLogHeight x ≤ B_ht }.Finite := by
    have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
    have hsub :
        { x : K | absoluteLogHeight x ≤ B_ht } ⊆
          { x : K | Height.logHeight₁ x ≤ B_ht * (Module.finrank ℚ K : ℝ) } := by
      intro x hx
      change Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) ≤ B_ht at hx
      exact (div_le_iff₀ hn_pos).mp hx
    exact (NumberField.finite_setOfPred_logHeight₁_le K
      (B_ht * (Module.finrank ℚ K : ℝ))).subset hsub
  let VecSet : Set (Fin 2 × MonomIdx 1 3 → K) :=
    Set.pi Set.univ (fun _ => { x : K | absoluteLogHeight x ≤ B_ht })
  have hfin_vec : VecSet.Finite := Set.Finite.pi (fun _ => hfin_B)
  let AllEndo : Finset (HomogEndo K 1 3) :=
    hfin_vec.toFinset.image HomogEndo.ofCoeffVec
  let RepSet : Finset (HomogEndo K 1 3) :=
    AllEndo.filter (fun F_int =>
      homogResultant F_int ≠ 0 ∧
      homogCritDiscr F_int ≠ 0 ∧
      ∀ p : Fin 2 × MonomIdx 1 3, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1)
  refine ⟨RepSet, fun F_int hmem => (Finset.mem_filter.mp hmem).2, ?_⟩
  intro E _ _ _ _ lam F hF_res hF_crit hF_fix Q hQ_glp hQ_gal hQ_good
    r₀ hr₀ crit val hcrit_W hcrit_val
  obtain ⟨F_int, hstab, hfix_int, hres_int, hcrit_int, hint_int, hht_int, _, _⟩ :=
    hmain hdeg_K S lam F hF_res hF_crit hF_fix Q hQ_glp hQ_gal hQ_good
      r₀ hr₀ crit val hcrit_W hcrit_val
  have hvec_mem : F_int.coeffVec ∈ hfin_vec.toFinset := by
    rw [Set.Finite.mem_toFinset]
    intro p _
    exact hht_int p
  have hall_mem : F_int ∈ AllEndo := by
    refine Finset.mem_image.mpr ⟨F_int.coeffVec, hvec_mem, ?_⟩
    exact HomogEndo.ofCoeffVec_coeffVec F_int
  have hrep_mem : F_int ∈ RepSet :=
    Finset.mem_filter.mpr ⟨hall_mem, hres_int, hcrit_int, hint_int⟩
  exact ⟨F_int, hrep_mem, hstab, hfix_int⟩

end TruthMines.EffectiveDynamicalShafarevich
