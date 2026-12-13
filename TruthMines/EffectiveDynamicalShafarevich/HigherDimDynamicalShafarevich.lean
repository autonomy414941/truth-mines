import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TruthMines.EffectiveDynamicalShafarevich.ProjectiveGoodReductionAndHilbert90

/-!
# Higher-Dimensional Effective Dynamical Shafarevich on $\mathbb{P}^N_K$

This module establishes effective, class-number-free and regulator-free Dynamical Shafarevich
bounds and unconditional $\mathrm{PGL}_{N+1}(K)$-conjugacy finiteness for degree-$d$ morphisms of
$\mathbb{P}^N_K$ ($N \ge 1$, $d \ge 2$) admitting a Juul–Krieger–Looper–Mavraki triple $(f, X, Y)$
(*Proc. Amer. Math. Soc.* **153**(8), May 2025, Definition 1.8 & Theorem 1.9): a Galois-invariant
finite set $X \subset \mathbb{P}^N(\overline{K})$ of $n \ge N + 2$ points in general linear
position with linear good reduction outside $S$, and a subset $Y \subseteq X$ with
$f(Y) \subseteq X$ (encoded by `{m : ℕ} (src tgt : Fin m → Fin n)`, without requiring
forward-invariance $f(X) \subseteq X$) not contained in any hypersurface of degree $2d$:

1. **Homogeneous Endomorphisms & $\mathrm{GL}_{N+1}$ Conjugation (`HomogEndo`)**:
   Defines degree-$d$ homogeneous endomorphisms $F = (F_0, \dots, F_N)$ over any commutative ring
   $R$, base change `HomogEndo.map`, projective equivalence `HomogEndo.ProjEquiv`, and conjugation
   `HomogEndo.conj A hA F` ($A^{-1} \circ F \circ A$), together with functoriality, composition,
   scalar homogeneity, and evaluation identities.
2. **Collinearity Linear System, Corank-1 Cramer Reconstruction & JKLM Degree-$2d$ Rigidity**:
   Constructs `collinMatrix P R_pts`, proves `exists_cramer_rep_of_corank_one`, and proves
   `jklm_hypersurface_noncontainment_corank_one`: for any basepoint-free projective morphism
   $F : \mathbb{P}^N \to \mathbb{P}^N$ (`F.HasNoBasepointsOver Ω`, `[IsAlgClosed Ω]`) mapping
   $Y_r \mapsto Z_r$ where $Y$ satisfies `NotContainedInDegreeHypersurface (2 * d) Y`,
   `F.coeffVec ≠ 0` and `collinMatrix Y Z` has corank $1$.
3. **Effective $K$-Model Bounds (Coprime Case), Unconditional Galois-Field $L$-Model Bounds &
   Unconditional $\mathrm{PGL}_{N+1}(K)$ Finiteness**:
   - Under the Brauer-trivializing coprimality hypothesis
     $\gcd(d - 1, N + 1) = 1 \vee \exists O, \gcd(|O|, N + 1) = 1$, proves explicit polynomial
     $\mathcal{O}_K$-integral $K$-rational model height bounds
     (`higher_dim_effective_dynamical_shafarevich`,
     `jklm_higher_dim_effective_dynamical_shafarevich_coprime`) and finite $K$-integral
     representative sets (`finite_pgl_conjugacy_classes_higher_dim_dynamical_shafarevich`).
   - With **no** parity or coprimality hypothesis, proves an unconditional polynomial height bound
     over the Galois field of definition $L / K$ ($[L : K] \le n!$, unramified outside $S$)
     (`unconditional_galois_field_jklm_dynamical_shafarevich`), an effective JKLM Lemma 2.5
     Galois-cocycle fiber descent (`jklm_same_fiber_pgl_conjugate_over_K`) via $\mathrm{GL}_1$
     Hilbert's Theorem 90, and unconditional finiteness of $\mathrm{PGL}_{N+1}(K)$-conjugacy
     classes over $K$ (`unconditional_finite_pgl_conjugacy_classes_jklm`), removing JKLM's
     `Assumption PID`.
-/

set_option autoImplicit false

namespace TruthMines.EffectiveDynamicalShafarevich

open scoped Classical BigOperators Matrix NumberField
open NumberField MvPolynomial
open TruthMines.Core
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

/-! ## Section 1: Homogeneous Endomorphisms of $\mathbb{P}^N$ & $\mathrm{GL}_{N+1}$ Conjugation -/

/-- A degree-`d` homogeneous polynomial endomorphism `F = (F_0, ..., F_N)` of `ℙ^N` over `R`. -/
structure HomogEndo (R : Type*) [CommRing R] (N d : ℕ) where
  coords : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R
  isHomog : ∀ i : Fin (N + 1), (coords i).IsHomogeneous d

namespace HomogEndo

section Basic

variable {R S : Type*} [CommRing R] [CommRing S] {N d : ℕ}

@[ext]
lemma ext {F G : HomogEndo R N d} (h : ∀ i, F.coords i = G.coords i) : F = G := by
  cases F; cases G; simp only [mk.injEq]; exact funext h

/-- Evaluation of `F` on a homogeneous coordinate vector `x : Fin (N + 1) → R`. -/
noncomputable def eval (F : HomogEndo R N d) (x : Fin (N + 1) → R) : Fin (N + 1) → R :=
  fun i => MvPolynomial.eval x (F.coords i)

/-- Base change of `F` along a ring homomorphism `φ : R →+* S`. -/
noncomputable def map (φ : R →+* S) (F : HomogEndo R N d) : HomogEndo S N d where
  coords := fun i => MvPolynomial.map φ (F.coords i)
  isHomog := fun i => (F.isHomog i).map φ

lemma eval_map (φ : R →+* S) (F : HomogEndo R N d) (x : Fin (N + 1) → R) :
    (F.map φ).eval (fun i => φ (x i)) = fun i => φ (F.eval x i) := by
  ext i
  dsimp only [eval, map]
  induction F.coords i using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp => simp [map_mul, hp]

lemma map_map {T : Type*} [CommRing T] (ψ : S →+* T) (φ : R →+* S) (F : HomogEndo R N d) :
    (F.map φ).map ψ = F.map (ψ.comp φ) := by
  apply HomogEndo.ext
  intro i
  simp [map, MvPolynomial.map_map]

/-- Scalar multiplication of `F` by `c : R`. -/
noncomputable def smul (c : R) (F : HomogEndo R N d) : HomogEndo R N d where
  coords := fun i => MvPolynomial.C c * F.coords i
  isHomog := fun i => (F.isHomog i).C_mul c

lemma eval_smul (c : R) (F : HomogEndo R N d) (x : Fin (N + 1) → R) :
    (F.smul c).eval x = c • F.eval x := by
  ext i
  simp [eval, smul]

/-- Projective equivalence of homogeneous endomorphisms: `G = c • F` for a unit `c : Rˣ`. -/
def ProjEquiv (F G : HomogEndo R N d) : Prop :=
  ∃ c : Rˣ, ∀ i : Fin (N + 1), G.coords i = MvPolynomial.C c.1 * F.coords i

lemma ProjEquiv.refl (F : HomogEndo R N d) : ProjEquiv F F :=
  ⟨1, fun i => by simp⟩

lemma ProjEquiv.symm {F G : HomogEndo R N d} (h : ProjEquiv F G) : ProjEquiv G F := by
  rcases h with ⟨c, hc⟩
  refine ⟨c⁻¹, fun i => ?_⟩
  rw [hc i, ← mul_assoc, ← MvPolynomial.C_mul, Units.inv_mul, MvPolynomial.C_1, one_mul]

lemma ProjEquiv.trans {F G H : HomogEndo R N d} (h1 : ProjEquiv F G) (h2 : ProjEquiv G H) :
    ProjEquiv F H := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  refine ⟨c2 * c1, fun i => ?_⟩
  rw [hc2 i, hc1 i, ← mul_assoc, ← MvPolynomial.C_mul, Units.val_mul]

lemma ProjEquiv.map (φ : R →+* S) {F G : HomogEndo R N d} (h : ProjEquiv F G) :
    ProjEquiv (F.map φ) (G.map φ) := by
  rcases h with ⟨c, hc⟩
  refine ⟨Units.map φ.toMonoidHom c, fun i => ?_⟩
  dsimp only [HomogEndo.map]
  rw [hc i, map_mul, MvPolynomial.map_C]
  rfl

private lemma isHomogeneous_bind₁_deg1 (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    {p : MvPolynomial (Fin (N + 1)) R} (hp : p.IsHomogeneous d) :
    (MvPolynomial.bind₁ (fun k => ∑ l : Fin (N + 1), MvPolynomial.C (A k l) * MvPolynomial.X l)
      p).IsHomogeneous d := by
  let lin : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R :=
    fun k => ∑ l : Fin (N + 1), MvPolynomial.C (A k l) * MvPolynomial.X l
  have hlin : ∀ k : Fin (N + 1), (lin k).IsHomogeneous 1 := by
    intro k
    apply MvPolynomial.IsHomogeneous.sum
    intro l _
    exact (MvPolynomial.isHomogeneous_X R l).C_mul (A k l)
  have hmon : ∀ (s : Fin (N + 1) →₀ ℕ) (r : R),
      (MvPolynomial.bind₁ lin (MvPolynomial.monomial s r)).IsHomogeneous
        ((Finsupp.weight (1 : Fin (N + 1) → ℕ)) s) := by
    intro s
    induction s using Finsupp.induction with
    | zero =>
        intro r
        have h0 : MvPolynomial.monomial (0 : Fin (N + 1) →₀ ℕ) r = MvPolynomial.C r := rfl
        rw [h0, MvPolynomial.bind₁_C_right, map_zero]
        exact MvPolynomial.isHomogeneous_C (Fin (N + 1)) r
    | single_add a b f ha hb ih =>
        intro r
        have hsplit :
            MvPolynomial.monomial (Finsupp.single a b + f) r =
              (MvPolynomial.X a ^ b) * MvPolynomial.monomial f r := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        have hdeg :
            (Finsupp.weight (1 : Fin (N + 1) → ℕ)) (Finsupp.single a b + f) =
              1 * b + (Finsupp.weight (1 : Fin (N + 1) → ℕ)) f := by
          rw [map_add]
          simp [Finsupp.weight_apply, Finsupp.sum_single_index]
        rw [hsplit, map_mul, map_pow, MvPolynomial.bind₁_X_right, hdeg]
        exact ((hlin a).pow b).mul (ih r)
  change (MvPolynomial.bind₁ lin p).IsHomogeneous d
  rw [MvPolynomial.as_sum p, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  rw [← hp (MvPolynomial.mem_support_iff.mp hs)]
  exact hmon s (p.coeff s)

/-- Conjugation of `F` by an invertible matrix `A`: `x ↦ A⁻¹ *ᵥ F (A *ᵥ x)`. -/
noncomputable def conj (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (_hA : IsUnit A.det)
    (F : HomogEndo R N d) : HomogEndo R N d where
  coords := fun i =>
    ∑ j : Fin (N + 1),
      MvPolynomial.C (A⁻¹ i j) *
        MvPolynomial.bind₁
          (fun k => ∑ l : Fin (N + 1), MvPolynomial.C (A k l) * MvPolynomial.X l)
          (F.coords j)
  isHomog := fun i => by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (isHomogeneous_bind₁_deg1 A (F.isHomog j)).C_mul (A⁻¹ i j)

private lemma eval_bind₁_lin (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (p : MvPolynomial (Fin (N + 1)) R) (x : Fin (N + 1) → R) :
    MvPolynomial.eval x
        (MvPolynomial.bind₁
          (fun k => ∑ l : Fin (N + 1), MvPolynomial.C (A k l) * MvPolynomial.X l) p) =
      MvPolynomial.eval (A *ᵥ x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
      rw [map_mul, map_mul, map_mul, hp, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
      congr 1
      simp [Matrix.mulVec, dotProduct]

lemma eval_conj (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (hA : IsUnit A.det)
    (F : HomogEndo R N d) (x : Fin (N + 1) → R) :
    (F.conj A hA).eval x = A⁻¹ *ᵥ F.eval (A *ᵥ x) := by
  ext i
  simp only [eval, conj, map_sum, map_mul, MvPolynomial.eval_C, eval_bind₁_lin,
    Matrix.mulVec, dotProduct]

lemma map_conj (φ : R →+* S) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (hA : IsUnit A.det)
    (F : HomogEndo R N d) :
    (F.conj A hA).map φ =
      (F.map φ).conj (φ.mapMatrix A) (by rw [← RingHom.map_det]; exact hA.map φ) := by
  have hφA : IsUnit (φ.mapMatrix A).det := by rw [← RingHom.map_det]; exact hA.map φ
  have hinv : φ.mapMatrix A⁻¹ = (φ.mapMatrix A)⁻¹ := by
    have hmul : φ.mapMatrix A⁻¹ * φ.mapMatrix A = 1 := by
      rw [← map_mul, Matrix.nonsing_inv_mul A hA, map_one]
    have hu : IsUnit (φ.mapMatrix A) := (Matrix.isUnit_iff_isUnit_det _).mpr hφA
    exact hu.mul_right_cancel (hmul.trans (Matrix.nonsing_inv_mul _ hφA).symm)
  apply HomogEndo.ext
  intro i
  dsimp only [map, conj]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_bind₁]
  have hentry : φ (A⁻¹ i j) = (φ.mapMatrix A)⁻¹ i j := by
    rw [← hinv]; rfl
  rw [hentry]
  congr 1
  have hfun :
      (fun k => MvPolynomial.map φ (∑ l : Fin (N + 1), MvPolynomial.C (A k l) * MvPolynomial.X l)) =
        fun k => ∑ l : Fin (N + 1), MvPolynomial.C ((φ.mapMatrix A) k l) * MvPolynomial.X l := by
    ext k
    simp [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  rw [hfun]

lemma smul_conj (c : R) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (hA : IsUnit A.det)
    (F : HomogEndo R N d) :
    (F.smul c).conj A hA = (F.conj A hA).smul c := by
  apply HomogEndo.ext
  intro i
  dsimp only [conj, smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.bind₁_C_right]
  ring

lemma conj_conj (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (F : HomogEndo R N d) :
    (F.conj A hA).conj B hB =
      F.conj (A * B) (by rw [Matrix.det_mul]; exact hA.mul hB) := by
  let lin (M : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
      Fin (N + 1) → MvPolynomial (Fin (N + 1)) R :=
    fun k => ∑ l : Fin (N + 1), MvPolynomial.C (M k l) * MvPolynomial.X l
  have hbind_comp : ∀ p : MvPolynomial (Fin (N + 1)) R,
      MvPolynomial.bind₁ (lin B) (MvPolynomial.bind₁ (lin A) p) =
        MvPolynomial.bind₁ (lin (A * B)) p := by
    intro p
    rw [MvPolynomial.bind₁_bind₁]
    have hfun : (fun k => MvPolynomial.bind₁ (lin B) (lin A k)) = lin (A * B) := by
      funext k
      dsimp only [lin]
      rw [map_sum]
      simp_rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, ← MvPolynomial.C_mul]
    rw [hfun]
  have hinv_AB : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
    have hAB : IsUnit (A * B).det := by rw [Matrix.det_mul]; exact hA.mul hB
    have hu : IsUnit (A * B) := (Matrix.isUnit_iff_isUnit_det _).mpr hAB
    apply hu.mul_right_cancel
    rw [Matrix.nonsing_inv_mul _ hAB, mul_assoc, ← mul_assoc A⁻¹ A B,
      Matrix.nonsing_inv_mul _ hA, one_mul, Matrix.nonsing_inv_mul _ hB]
  apply HomogEndo.ext
  intro i
  dsimp only [conj]
  change (∑ j : Fin (N + 1), MvPolynomial.C (B⁻¹ i j) *
      MvPolynomial.bind₁ (lin B)
        (∑ m : Fin (N + 1), MvPolynomial.C (A⁻¹ j m) * MvPolynomial.bind₁ (lin A) (F.coords m))) =
    ∑ m : Fin (N + 1), MvPolynomial.C ((A * B)⁻¹ i m) * MvPolynomial.bind₁ (lin (A * B)) (F.coords m)
  simp_rw [map_sum, map_mul, MvPolynomial.bind₁_C_right, hbind_comp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hinv_AB]
  simp only [Matrix.mul_apply, map_sum, Finset.sum_mul, ← mul_assoc, ← MvPolynomial.C_mul]

lemma conj_smul_matrix {F_fld : Type*} [Field F_fld] {c : F_fld} (hc : c ≠ 0)
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) F_fld) (hA : IsUnit A.det)
    (hd : 1 ≤ d) (F : HomogEndo F_fld N d) :
    F.conj (c • A) (by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact (IsUnit.pow _ (Ne.isUnit hc)).mul hA) =
      (F.conj A hA).smul (c ^ (d - 1)) := by
  let linA : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F_fld :=
    fun k => ∑ l : Fin (N + 1), MvPolynomial.C (A k l) * MvPolynomial.X l
  let lincA : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F_fld :=
    fun k => ∑ l : Fin (N + 1), MvPolynomial.C ((c • A) k l) * MvPolynomial.X l
  have hlin_c : ∀ k : Fin (N + 1), lincA k = MvPolynomial.C c * linA k := by
    intro k
    dsimp only [lincA, linA]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by
      simp [Matrix.smul_apply, smul_eq_mul, MvPolynomial.C_mul, mul_assoc]
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    have hcA_det : IsUnit (c • A).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact (IsUnit.pow _ (Ne.isUnit hc)).mul hA
    have hu : IsUnit (c • A) := (Matrix.isUnit_iff_isUnit_det _).mpr hcA_det
    apply hu.mul_right_cancel
    rw [Matrix.nonsing_inv_mul _ hcA_det, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hA]
  have hmon_c : ∀ (s : Fin (N + 1) →₀ ℕ) (r : F_fld),
      MvPolynomial.bind₁ lincA (MvPolynomial.monomial s r) =
        MvPolynomial.C (c ^ ((Finsupp.weight (1 : Fin (N + 1) → ℕ)) s)) *
          MvPolynomial.bind₁ linA (MvPolynomial.monomial s r) := by
    intro s
    induction s using Finsupp.induction with
    | zero =>
        intro r
        have h0 : MvPolynomial.monomial (0 : Fin (N + 1) →₀ ℕ) r = MvPolynomial.C r := rfl
        simp [h0]
    | single_add a b f ha hb ih =>
        intro r
        have hsplit :
            MvPolynomial.monomial (Finsupp.single a b + f) r =
              (MvPolynomial.X a ^ b) * MvPolynomial.monomial f r := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        have hdeg :
            (Finsupp.weight (1 : Fin (N + 1) → ℕ)) (Finsupp.single a b + f) =
              b + (Finsupp.weight (1 : Fin (N + 1) → ℕ)) f := by
          rw [map_add]
          simp [Finsupp.weight_apply, Finsupp.sum_single_index]
        simp only [hsplit, map_mul, map_pow, MvPolynomial.bind₁_X_right]
        rw [hlin_c a, mul_pow, ih r, hdeg, pow_add, map_pow]
        ring
  have hbind_smul : ∀ {p : MvPolynomial (Fin (N + 1)) F_fld}, p.IsHomogeneous d →
      MvPolynomial.bind₁ lincA p = MvPolynomial.C (c ^ d) * MvPolynomial.bind₁ linA p := by
    intro p hp
    rw [MvPolynomial.as_sum p, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hmon_c s (p.coeff s), hp (MvPolynomial.mem_support_iff.mp hs)]
  apply HomogEndo.ext
  intro i
  dsimp only [conj, smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change MvPolynomial.C ((c • A)⁻¹ i j) * MvPolynomial.bind₁ lincA (F.coords j) =
    MvPolynomial.C (c ^ (d - 1)) *
      (MvPolynomial.C (A⁻¹ i j) * MvPolynomial.bind₁ linA (F.coords j))
  rw [hbind_smul (F.isHomog j), hinv]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul]
  congr 2
  have hd_eq : c ^ d = c * c ^ (d - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hd, add_comm, pow_succ]
    exact mul_comm _ _
  rw [hd_eq]
  field_simp [hc]

end Basic

end HomogEndo

/-! ## Section 2: Collinearity Linear System & Corank-1 Cramer Reconstruction -/

section CollinearityAndCramer

/-- Exponent vectors of degree-`d` monomials in `N + 1` variables. -/
abbrev MonomIdx (N d : ℕ) : Type :=
  { e : Fin (N + 1) →₀ ℕ // e.degree = d }

noncomputable instance (N d : ℕ) : Fintype (MonomIdx N d) := by
  let toFun : MonomIdx N d → (Fin (N + 1) → Fin (d + 1)) := fun e i =>
    ⟨e.1 i, Nat.lt_succ_of_le (by
      by_cases hi : i ∈ e.1.support
      · have h1 : e.1 i ≤ e.1.degree :=
          Finset.single_le_sum (f := fun j => e.1 j) (fun _ _ => Nat.zero_le _) hi
        exact h1.trans e.2.le
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le d)⟩
  refine Fintype.ofInjective toFun ?_
  intro e₁ e₂ heq
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun heq i)

/-- Coefficient vector of a degree-`d` homogeneous endomorphism `F` in the monomial basis. -/
def HomogEndo.coeffVec {R : Type*} [CommRing R] {N d : ℕ} (F : HomogEndo R N d) :
    Fin (N + 1) × MonomIdx N d → R :=
  fun ⟨i, e⟩ => (F.coords i).coeff e.1

lemma HomogEndo.coords_eq_sum_coeffVec {R : Type*} [CommRing R] {N d : ℕ}
    (F : HomogEndo R N d) (i : Fin (N + 1)) :
    F.coords i = ∑ e : MonomIdx N d, MvPolynomial.monomial e.1 (F.coeffVec (i, e)) := by
  rw [MvPolynomial.as_sum (F.coords i)]
  have hsub : (F.coords i).support ⊆
      (Finset.univ : Finset (MonomIdx N d)).image Subtype.val := by
    intro s hs
    have hdeg : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact (F.isHomog i) (MvPolynomial.mem_support_iff.mp hs)
    exact Finset.mem_image.mpr ⟨⟨s, hdeg⟩, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    rfl
  · intro s _ hs_not
    have h0 : (F.coords i).coeff s = 0 := by
      by_contra hne
      exact hs_not (MvPolynomial.mem_support_iff.mpr hne)
    simp [h0]

/-- Reconstruct a `HomogEndo R N d` from a coefficient vector `v : Fin (N + 1) × MonomIdx N d → R`. -/
noncomputable def HomogEndo.ofCoeffVec {R : Type*} [CommRing R] {N d : ℕ}
    (v : Fin (N + 1) × MonomIdx N d → R) : HomogEndo R N d where
  coords := fun i => ∑ e : MonomIdx N d, MvPolynomial.monomial e.1 (v (i, e))
  isHomog := fun i => by
    apply MvPolynomial.IsHomogeneous.sum
    intro e _
    exact MvPolynomial.isHomogeneous_monomial (v (i, e)) e.2

@[simp]
lemma HomogEndo.ofCoeffVec_coeffVec {R : Type*} [CommRing R] {N d : ℕ} (F : HomogEndo R N d) :
    HomogEndo.ofCoeffVec F.coeffVec = F := by
  apply HomogEndo.ext
  intro i
  exact (F.coords_eq_sum_coeffVec i).symm

@[simp]
lemma HomogEndo.coeffVec_ofCoeffVec {R : Type*} [CommRing R] {N d : ℕ}
    (v : Fin (N + 1) × MonomIdx N d → R) :
    (HomogEndo.ofCoeffVec v).coeffVec = v := by
  ext ⟨i, e⟩
  dsimp only [HomogEndo.coeffVec, HomogEndo.ofCoeffVec]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ x : MonomIdx N d,
      (MvPolynomial.monomial x.1 (v (i, x))).coeff e.1 = if x = e then v (i, x) else 0 := by
    intro x
    rw [MvPolynomial.coeff_monomial]
    by_cases h : x = e
    · subst h; simp
    · have hval : x.1 ≠ e.1 := fun hv => h (Subtype.ext hv)
      simp [h, hval]
  simp_rw [hterm]
  simp

lemma HomogEndo.ofCoeffVec_smul {R : Type*} [CommRing R] {N d : ℕ} (c : R)
    (v : Fin (N + 1) × MonomIdx N d → R) :
    HomogEndo.ofCoeffVec (c • v) = (HomogEndo.ofCoeffVec v).smul c := by
  apply HomogEndo.ext
  intro i
  dsimp only [HomogEndo.ofCoeffVec, HomogEndo.smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul_monomial]

lemma HomogEndo.coeffVec_smul {R : Type*} [CommRing R] {N d : ℕ} (c : R)
    (F : HomogEndo R N d) :
    (F.smul c).coeffVec = c • F.coeffVec := by
  ext ⟨i, e⟩
  simp [HomogEndo.coeffVec, HomogEndo.smul, MvPolynomial.coeff_C_mul]

lemma HomogEndo.coeffVec_map {R S : Type*} [CommRing R] [CommRing S] {N d : ℕ}
    (φ : R →+* S) (F : HomogEndo R N d) :
    (F.map φ).coeffVec = fun p => φ (F.coeffVec p) := by
  ext ⟨i, e⟩
  simp [HomogEndo.coeffVec, HomogEndo.map, MvPolynomial.coeff_map]

/-- The collinearity linear system `collinMatrix P R_pts` encoding `F(P_r) ~ R_pts r`. -/
def collinMatrix {L : Type*} [CommRing L] {N d n : ℕ}
    (P R_pts : Fin n → Fin (N + 1) → L) :
    Matrix (Fin n × Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × MonomIdx N d) L :=
  Matrix.of fun ⟨r, j, k⟩ ⟨i, e⟩ =>
    let mon : L := ∏ l : Fin (N + 1), (P r l) ^ (e.1 l)
    (if i = j then R_pts r k * mon else 0) - (if i = k then R_pts r j * mon else 0)

lemma collinMatrix_mulVec_coeffVec {L : Type*} [CommRing L] {N d n : ℕ}
    (P R_pts : Fin n → Fin (N + 1) → L) (F : HomogEndo L N d)
    (hproj : ∀ r : Fin n, ProjEquiv (F.eval (P r)) (R_pts r)) :
    collinMatrix P R_pts *ᵥ F.coeffVec = 0 := by
  ext ⟨r, j, k⟩
  rcases hproj r with ⟨c, hc⟩
  have hFj : R_pts r j = c.1 * F.eval (P r) j := congrFun hc j
  have hFk : R_pts r k = c.1 * F.eval (P r) k := congrFun hc k
  have heval : ∀ m : Fin (N + 1),
      ∑ e : MonomIdx N d, F.coeffVec (m, e) * (∏ l : Fin (N + 1), (P r l) ^ (e.1 l)) =
        F.eval (P r) m := by
    intro m
    dsimp only [HomogEndo.eval]
    conv_rhs => rw [F.coords_eq_sum_coeffVec m]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  simp only [Matrix.mulVec, dotProduct, collinMatrix, Matrix.of_apply, Pi.zero_apply,
    Fintype.sum_prod_type]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hsum_aux : ∀ (a b : Fin (N + 1)),
      (∑ x : Fin (N + 1), ∑ y : MonomIdx N d,
        (if x = a then R_pts r b * ∏ l, P r l ^ y.1 l else 0) * F.coeffVec (x, y)) =
        R_pts r b * F.eval (P r) a := by
    intro a b
    have hite : ∀ x : Fin (N + 1),
        (∑ y : MonomIdx N d,
          (if x = a then R_pts r b * ∏ l, P r l ^ y.1 l else 0) * F.coeffVec (x, y)) =
          if x = a then ∑ y : MonomIdx N d, (R_pts r b * ∏ l, P r l ^ y.1 l) * F.coeffVec (a, y)
          else 0 := by
      intro x
      by_cases hx : x = a
      · subst hx; simp
      · simp [hx]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' Finset.univ a]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hmul :
        (∑ y : MonomIdx N d, (R_pts r b * ∏ l, P r l ^ y.1 l) * F.coeffVec (a, y)) =
          R_pts r b * ∑ y : MonomIdx N d, F.coeffVec (a, y) * ∏ l, P r l ^ y.1 l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hmul, heval a]
  rw [hsum_aux j k, hsum_aux k j, hFj, hFk]
  ring

/-- Height bound on the determinant of an `m × m` matrix over a number field `L`. -/
lemma absoluteLogHeight_det_le {L : Type*} [Field L] [NumberField L] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) L) {H : ℝ} (_hH : 0 ≤ H)
    (hA : ∀ i j, absoluteLogHeight (A i j) ≤ H) :
    absoluteLogHeight A.det ≤
      (m.factorial : ℝ) * (m : ℝ) * H + Real.log (m.factorial : ℝ) := by
  rw [Matrix.det_apply]
  have hsum := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (Equiv.Perm (Fin m)))
    (fun σ => (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, A (σ i) i)
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = m.factorial := by
    simp [Fintype.card_perm]
  rw [hcard] at hsum
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      absoluteLogHeight ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, A (σ i) i) ≤ (m : ℝ) * H := by
    intro σ
    have hneg : ∀ x : L, absoluteLogHeight ((Equiv.Perm.sign σ : ℤ) • x) = absoluteLogHeight x := by
      intro x
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simp [h1]
      · simp [h1, absoluteLogHeight_neg]
    rw [hneg]
    have hprod := absoluteLogHeight_finset_prod_le (Finset.univ : Finset (Fin m))
      (fun i => A (σ i) i)
    calc
      absoluteLogHeight (∏ i : Fin m, A (σ i) i)
        ≤ ∑ i : Fin m, absoluteLogHeight (A (σ i) i) := hprod
      _ ≤ ∑ _i : Fin m, H := Finset.sum_le_sum fun i _ => hA (σ i) i
      _ = (m : ℝ) * H := by simp
  calc
    absoluteLogHeight (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, A (σ i) i)
      ≤ Real.log (m.factorial : ℝ) +
          ∑ σ : Equiv.Perm (Fin m),
            absoluteLogHeight ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, A (σ i) i) := hsum
    _ ≤ Real.log (m.factorial : ℝ) + ∑ _σ : Equiv.Perm (Fin m), (m : ℝ) * H := by
        gcongr with σ _; exact hterm σ
    _ = (m.factorial : ℝ) * (m : ℝ) * H + Real.log (m.factorial : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_perm]; ring

private lemma exists_inj_det_ne_zero {L : Type*} [Field L] {ι_r : Type*} [Fintype ι_r] :
    ∀ (k : ℕ) (f : Fin k → ι_r → L), LinearIndependent L f →
      ∃ row_idx : Fin k ↪ ι_r, (Matrix.of fun i j => f j (row_idx i)).det ≠ 0 := by
  intro k
  induction k with
  | zero =>
      intro f _
      exact ⟨⟨Fin.elim0, fun a => a.elim0⟩, by simp⟩
  | succ k ih =>
      intro f hlin
      have hlin' : LinearIndependent L (f ∘ Fin.castSucc) :=
        hlin.comp Fin.castSucc (Fin.castSucc_injective k)
      obtain ⟨row_idx, hdet⟩ := ih (f ∘ Fin.castSucc) hlin'
      let A_sub (r : ι_r) : Matrix (Fin (k + 1)) (Fin (k + 1)) L :=
        Matrix.of fun i j => if hi : i.1 < k then f j (row_idx ⟨i.1, hi⟩) else f j r
      have hex : ∃ r₀ : ι_r, (A_sub r₀).det ≠ 0 := by
        by_contra hall
        push Not at hall
        let M_base : Matrix (Fin (k + 1)) (Fin (k + 1)) L :=
          Matrix.of fun i j => if hi : i.1 < k then f j (row_idx ⟨i.1, hi⟩) else 0
        let c : Fin (k + 1) → L := fun j =>
          (M_base.updateRow (Fin.last k) (Pi.single j 1)).det
        have hc_last : c (Fin.last k) ≠ 0 := by
          dsimp only [c]
          have hblock :
              (M_base.updateRow (Fin.last k) (Pi.single (Fin.last k) 1)).det =
                (Matrix.of fun i j : Fin k => f j.castSucc (row_idx i)).det := by
            rw [Matrix.det_succ_row _ (Fin.last k)]
            have hterm_eq : ∀ x : Fin (k + 1),
                (-1 : L) ^ ((Fin.last k : ℕ) + (x : ℕ)) *
                    (M_base.updateRow (Fin.last k) (Pi.single (Fin.last k) 1)) (Fin.last k) x *
                    ((M_base.updateRow (Fin.last k) (Pi.single (Fin.last k) 1)).submatrix
                      (Fin.last k).succAbove x.succAbove).det =
                  if x = Fin.last k then
                    (Matrix.of fun i j : Fin k => f j.castSucc (row_idx i)).det
                  else 0 := by
              intro x
              by_cases hx : x = Fin.last k
              · subst hx
                simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one, Fin.val_last,
                  ↓reduceIte]
                have heven : (-1 : L) ^ (k + k) = 1 := by
                  rw [← two_mul, pow_mul]; norm_num
                rw [heven, one_mul]
                congr 1
                ext i j
                simp [Matrix.submatrix_apply, M_base, i.isLt]
              · simp [Matrix.updateRow_self, hx]
            simp_rw [hterm_eq]
            simp
          rw [hblock]
          exact hdet
        have hdet_eq : ∀ r : ι_r, (A_sub r).det = ∑ j : Fin (k + 1), f j r * c j := by
          intro r
          have hrow_r : A_sub r = M_base.updateRow (Fin.last k) (fun j => f j r) := by
            ext i j
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · simp [A_sub, M_base]
            · simp [A_sub, M_base, i'.isLt, (Fin.castSucc_lt_last i').ne]
          rw [hrow_r, ← Matrix.cramer_transpose_apply]
          have hv : (fun j : Fin (k + 1) => f j r) = ∑ j : Fin (k + 1), f j r • Pi.single j (1 : L) := by
            ext l; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply]
        have hdep : (∑ j : Fin (k + 1), c j • f j) = 0 := by
          ext r
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          have h1 := hall r
          rw [hdet_eq r] at h1
          simpa [mul_comm] using h1
        have hc_zero := linearIndependent_iff'.mp hlin Finset.univ c hdep
          (Fin.last k) (Finset.mem_univ _)
        exact hc_last hc_zero
      obtain ⟨r₀, hr₀⟩ := hex
      have hr₀_not : ∀ i : Fin k, row_idx i ≠ r₀ := by
        intro i hi
        apply hr₀
        have hdup : (A_sub r₀) (Fin.castSucc i) = (A_sub r₀) (Fin.last k) := by
          ext j
          simp [A_sub, i.isLt, hi]
        exact Matrix.det_zero_of_row_eq (Fin.castSucc_lt_last i).ne hdup
      refine ⟨⟨Fin.snoc row_idx r₀, ?_⟩, ?_⟩
      · intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro _; rfl
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact False.elim (hr₀_not b' h.symm)
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact False.elim (hr₀_not a' h)
        · intro h; simp only [Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (row_idx.injective h)
      · have hmat_eq :
            (Matrix.of fun i j : Fin (k + 1) =>
              f j (Fin.snoc (α := fun _ => ι_r) row_idx r₀ i)) = A_sub r₀ := by
          ext i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp [A_sub]
          · simp [A_sub, i'.isLt]
        change (Matrix.of fun i j : Fin (k + 1) =>
          f j (Fin.snoc (α := fun _ => ι_r) row_idx r₀ i)).det ≠ 0
        rwa [hmat_eq]

/-- **Corank-1 Cramer Reconstruction**:
If `M : Matrix ι_r ι_c L` has a nonzero kernel vector `v` spanning `ker M` (`corank = 1`),
and all entries of `M` have `absoluteLogHeight ≤ H_M`, then there exists a nonzero scalar
multiple `w = c • v` (`c ≠ 0`) whose entries have explicitly bounded Weil height. -/
lemma exists_cramer_rep_of_corank_one {L : Type*} [Field L] [NumberField L]
    {ι_r ι_c : Type*} [Fintype ι_r] [Fintype ι_c]
    (M : Matrix ι_r ι_c L) (v : ι_c → L) (hv_ne : v ≠ 0) (hv_ker : M *ᵥ v = 0)
    (hcorank : ∀ w : ι_c → L, M *ᵥ w = 0 → ∃ c : L, w = c • v)
    {H_M : ℝ} (hHM : 0 ≤ H_M) (hM_ht : ∀ i j, absoluteLogHeight (M i j) ≤ H_M) :
    ∃ w : ι_c → L, w ≠ 0 ∧ (∃ c : L, c ≠ 0 ∧ w = c • v) ∧
      (∀ j : ι_c, absoluteLogHeight (w j) ≤
        (((Fintype.card ι_c - 1).factorial : ℝ) * ((Fintype.card ι_c - 1 : ℕ) : ℝ)) * H_M +
          Real.log ((Fintype.card ι_c - 1).factorial : ℝ)) := by
  have hex_j0 : ∃ j₀ : ι_c, v j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex_j0
  let ι_c' := { j : ι_c // j ∈ Finset.univ.erase j₀ }
  let m' : ℕ := Fintype.card ι_c'
  have hm'_eq : m' = Fintype.card ι_c - 1 := by
    simp [m', ι_c']
  let e' : Fin m' ≃ ι_c' := (Fintype.equivFin ι_c').symm
  let cols : Fin m' → ι_r → L := fun k i => M i (e' k).1
  have hmem_er : ∀ {j : ι_c}, j ≠ j₀ → j ∈ Finset.univ.erase j₀ :=
    fun h => Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
  have hbij_sum : ∀ f : ι_c → L,
      (∑ j ∈ Finset.univ.erase j₀, f j) = ∑ k' : Fin m', f (e' k').1 := by
    intro f
    symm
    refine Finset.sum_bij (fun (k' : Fin m') _ => (e' k').1)
      (fun k' _ => (e' k').2) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ hab
      exact e'.injective (Subtype.ext hab)
    · intro j hj
      exact ⟨e'.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩
  have hlin : LinearIndependent L cols := by
    rw [linearIndependent_iff']
    intro s c hc k hk_mem
    let c_ext : ι_c → L := fun j =>
      if h : j = j₀ then 0
      else if e'.symm ⟨j, hmem_er h⟩ ∈ s then c (e'.symm ⟨j, hmem_er h⟩) else 0
    have hker_c : M *ᵥ c_ext = 0 := by
      ext i
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, cols] at hci
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj0_z : M i j₀ * c_ext j₀ = 0 := by simp [c_ext]
      rw [hj0_z, zero_add]
      have herase :
          (∑ j ∈ Finset.univ.erase j₀, M i j * c_ext j) =
            ∑ k' ∈ s, c k' * M i (e' k').1 := by
        rw [hbij_sum (fun j => M i j * c_ext j)]
        have hsub : ∀ k' : Fin m',
            M i (e' k').1 * c_ext (e' k').1 =
              if k' ∈ s then c k' * M i (e' k').1 else 0 := by
          intro k'
          have hne : (e' k').1 ≠ j₀ := (Finset.mem_erase.mp (e' k').2).1
          have hidx : e'.symm ⟨(e' k').1, hmem_er hne⟩ = k' := by
            have hsub_eq : (⟨(e' k').1, hmem_er hne⟩ : ι_c') = e' k' := Subtype.ext rfl
            rw [hsub_eq, Equiv.symm_apply_apply]
          simp only [c_ext, dite_eq_right hne, hidx]
          split_ifs <;> ring
        simp_rw [hsub, Finset.sum_ite_mem, Finset.univ_inter]
      rw [herase, hci]
    obtain ⟨a, ha⟩ := hcorank c_ext hker_c
    have ha0 : a = 0 := by
      have hj0_eq := congrFun ha j₀
      simp only [c_ext, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hj0_eq
      exact (mul_eq_zero.mp hj0_eq.symm).resolve_right hj₀
    have hkeq := congrFun ha (e' k).1
    have hne : (e' k).1 ≠ j₀ := (Finset.mem_erase.mp (e' k).2).1
    have hidx : e'.symm ⟨(e' k).1, hmem_er hne⟩ = k := by
      have hsub_eq : (⟨(e' k).1, hmem_er hne⟩ : ι_c') = e' k := Subtype.ext rfl
      rw [hsub_eq, Equiv.symm_apply_apply]
    simp only [c_ext, dite_eq_right hne, hidx, ha0, zero_smul, Pi.zero_apply] at hkeq
    simpa [hk_mem] using hkeq
  obtain ⟨row_idx, hdet_ne⟩ := exists_inj_det_ne_zero m' cols hlin
  let A_sq : Matrix (Fin m') (Fin m') L := Matrix.of fun i j => cols j (row_idx i)
  have hA_det : A_sq.det ≠ 0 := hdet_ne
  let v_norm : ι_c → L := (v j₀)⁻¹ • v
  have hv_norm_j0 : v_norm j₀ = 1 := by
    simp [v_norm, inv_mul_cancel₀ hj₀]
  have hv_norm_ker : M *ᵥ v_norm = 0 := by
    rw [Matrix.mulVec_smul, hv_ker, smul_zero]
  let b : Fin m' → L := fun i => -(M (row_idx i) j₀)
  let w_sub : Fin m' → L := A_sq.adjugate *ᵥ b
  let w : ι_c → L := fun j =>
    if h : j = j₀ then A_sq.det else w_sub (e'.symm ⟨j, hmem_er h⟩)
  have hw_eq : w = (A_sq.det * (v j₀)⁻¹) • v := by
    have hsub_eq : ∀ k : Fin m', A_sq.det * v_norm (e' k).1 = w_sub k := by
      have hsys : A_sq *ᵥ (fun k : Fin m' => v_norm (e' k).1) = b := by
        ext i
        have hi0 := congrFun hv_norm_ker (row_idx i)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi0
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hi0
        have herase :
            (∑ j ∈ Finset.univ.erase j₀, M (row_idx i) j * v_norm j) =
              ∑ k : Fin m', A_sq i k * v_norm (e' k).1 :=
          hbij_sum (fun j => M (row_idx i) j * v_norm j)
        rw [herase, hv_norm_j0, mul_one] at hi0
        simp only [Matrix.mulVec, dotProduct, b]
        linear_combination hi0
      have hmul := congrArg (fun u => A_sq.adjugate *ᵥ u) hsys
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
      intro k
      exact congrFun hmul k
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp [w, hj₀]
    · simp only [w, dite_eq_right hj, ← hsub_eq (e'.symm ⟨j, hmem_er hj⟩), Equiv.apply_symm_apply,
        Pi.smul_apply, smul_eq_mul, v_norm]
      ring
  refine ⟨w, ?_, ⟨A_sq.det * (v j₀)⁻¹, mul_ne_zero hA_det (inv_ne_zero hj₀), hw_eq⟩, ?_⟩
  · intro h0
    have hj0_w := congrFun h0 j₀
    simp [w] at hj0_w
    exact hA_det hj0_w
  · intro j
    by_cases hj : j = j₀
    · rw [hj]
      simp only [w, ↓reduceDIte]
      have hA_ht : ∀ i k : Fin m', absoluteLogHeight (A_sq i k) ≤ H_M :=
        fun i k => hM_ht (row_idx i) (e' k).1
      simpa [hm'_eq, mul_assoc] using absoluteLogHeight_det_le A_sq hHM hA_ht
    · simp only [w, dite_eq_right hj]
      let k := e'.symm ⟨j, hmem_er hj⟩
      have hcramer : w_sub k = (A_sq.updateCol k b).det := by
        dsimp only [w_sub]
        rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
      rw [hcramer]
      have hU_ht : ∀ i l : Fin m', absoluteLogHeight ((A_sq.updateCol k b) i l) ≤ H_M := by
        intro i l
        by_cases hl : l = k
        · subst hl
          simp only [Matrix.updateCol_self, b, absoluteLogHeight_neg]
          exact hM_ht (row_idx i) j₀
        · simp only [Matrix.updateCol_ne hl]
          exact hM_ht (row_idx i) (e' l).1
      simpa [hm'_eq, mul_assoc] using absoluteLogHeight_det_le (A_sq.updateCol k b) hHM hU_ht

/-- `F : HomogEndo R N d` has no nontrivial common homogeneous zeroes over `Ω`
(i.e. defines a basepoint-free projective morphism $\mathbb{P}^N_\Omega \to \mathbb{P}^N_\Omega$). -/
def HomogEndo.HasNoBasepointsOver {R : Type*} [CommRing R] {N d : ℕ}
    (F : HomogEndo R N d) (Ω : Type*) [CommRing Ω] [Algebra R Ω] : Prop :=
  ∀ x : Fin (N + 1) → Ω, x ≠ 0 → (F.map (algebraMap R Ω)).eval x ≠ 0

/-- A finite family of points `Y : Fin m → Fin (N + 1) → E` in $\mathbb{P}^N(E)$ is not contained
in any hypersurface of degree `D` if no nonzero homogeneous polynomial of degree `D` vanishes at
every point of `Y` (Juul–Krieger–Looper–Mavraki 2025, Definition 1.8). -/
def NotContainedInDegreeHypersurface {E : Type*} [CommRing E] {N : ℕ}
    (D : ℕ) {m : ℕ} (Y : Fin m → Fin (N + 1) → E) : Prop :=
  ∀ P : MvPolynomial (Fin (N + 1)) E, P.IsHomogeneous D →
    (∀ r : Fin m, MvPolynomial.eval (Y r) P = 0) → P = 0

private lemma exists_nonzero_coords_eval_ne_zero {Ω : Type*} [Field Ω] [Infinite Ω] :
    ∀ (M : ℕ) (L : MvPolynomial (Fin M) Ω), L ≠ 0 →
      ∃ s : Fin M → Ω, (∀ j : Fin M, s j ≠ 0) ∧ MvPolynomial.eval s L ≠ 0
  | 0, L, hL => by
    have hL_eq : L = MvPolynomial.C (L.coeff 0) := by
      ext m
      obtain rfl : m = 0 := by ext j; exact Fin.elim0 j
      simp
    have hc_ne : L.coeff 0 ≠ 0 := by
      intro h0; exact hL (by rw [hL_eq, h0, map_zero])
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
    rw [hL_eq, MvPolynomial.eval_C]
    exact hc_ne
  | M + 1, L, hL => by
    let P : Polynomial (MvPolynomial (Fin M) Ω) := MvPolynomial.finSuccEquiv Ω M L
    have hP_ne : P ≠ 0 := fun h0 =>
      hL ((MvPolynomial.finSuccEquiv Ω M).injective (h0.trans (map_zero _).symm))
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    obtain ⟨s, hs_ne, hs_eval⟩ := exists_nonzero_coords_eval_ne_zero M P.leadingCoeff hlc_ne
    let g : Polynomial Ω := Polynomial.map (MvPolynomial.eval s) P
    have hg_coeff : g.coeff P.natDegree ≠ 0 := by
      dsimp only [g]
      rw [Polynomial.coeff_map]
      exact hs_eval
    have hg_ne : g ≠ 0 := fun h0 => hg_coeff (by rw [h0, Polynomial.coeff_zero])
    obtain ⟨y₀, hy₀_not⟩ := Infinite.exists_notMem_finset (g.roots.toFinset ∪ {0})
    have hy₀_ne : y₀ ≠ 0 := fun h0 =>
      hy₀_not (Finset.mem_union_right _ (Finset.mem_singleton.mpr h0))
    have hy₀_eval : Polynomial.eval y₀ g ≠ 0 := by
      intro hev
      apply hy₀_not
      refine Finset.mem_union_left _ ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
      exact hev
    refine ⟨Fin.cons y₀ s, ?_, ?_⟩
    · intro j; refine Fin.cases hy₀_ne hs_ne j
    · rw [MvPolynomial.eval_eq_eval_mv_eval']
      exact hy₀_eval

private lemma exists_nonzero_zero_of_totalDegree_pos {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {N : ℕ} (hN : 1 ≤ N) {q : MvPolynomial (Fin (N + 1)) Ω} (hq : 1 ≤ q.totalDegree) :
    ∃ x : Fin (N + 1) → Ω, x ≠ 0 ∧ MvPolynomial.eval x q = 0 := by
  have hex_s : ∃ s₀ ∈ q.support, 1 ≤ (s₀.sum fun _ e => e) := by
    by_contra hall
    push Not at hall
    unfold MvPolynomial.totalDegree at hq
    have hle0 : (q.support.sup fun s => s.sum fun _ e => e) ≤ 0 :=
      Finset.sup_le fun s hs => (Nat.lt_one_iff.mp (hall s hs)).le
    omega
  obtain ⟨s₀, hs₀_supp, hs₀_deg⟩ := hex_s
  have hex_k : ∃ k₀ : Fin (N + 1), 1 ≤ s₀ k₀ := by
    by_contra hall
    push Not at hall
    have hsum0 : (s₀.sum fun _ e => e) = 0 := by
      unfold Finsupp.sum
      exact Finset.sum_eq_zero fun k _ => Nat.lt_one_iff.mp (hall k)
    omega
  obtain ⟨k₀, hk₀⟩ := hex_k
  let σ : Fin (N + 1) ≃ Fin (N + 1) := Equiv.swap k₀ 0
  let q₁ : MvPolynomial (Fin (N + 1)) Ω := MvPolynomial.renameEquiv Ω σ q
  let s₁ : Fin (N + 1) →₀ ℕ := s₀.mapDomain σ
  have hs₁_0 : 1 ≤ s₁ 0 := by
    have hswap : σ k₀ = 0 := Equiv.swap_apply_left k₀ 0
    have hmap : s₁ (σ k₀) = s₀ k₀ := Finsupp.mapDomain_apply_of_injective σ.injective s₀ k₀
    rw [hswap] at hmap
    rwa [hmap]
  have hq₁_coeff : q₁.coeff s₁ ≠ 0 := by
    dsimp only [q₁, s₁]
    change (MvPolynomial.rename σ q).coeff (s₀.mapDomain σ) ≠ 0
    rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective]
    exact MvPolynomial.mem_support_iff.mp hs₀_supp
  let P₁ : Polynomial (MvPolynomial (Fin N) Ω) := MvPolynomial.finSuccEquiv Ω N q₁
  have hP₁_coeff_ne : P₁.coeff (s₁ 0) ≠ 0 := by
    intro h0
    apply hq₁_coeff
    have hcons : (s₁.tail).cons (s₁ 0) = s₁ := Finsupp.cons_tail s₁
    rw [← hcons, ← MvPolynomial.finSuccEquiv_coeff_coeff s₁.tail q₁ (s₁ 0), h0]
    simp
  have hP₁_deg : 1 ≤ P₁.natDegree :=
    hs₁_0.trans (Polynomial.le_natDegree_of_ne_zero hP₁_coeff_ne)
  have hP₁_ne : P₁ ≠ 0 := fun h0 => hP₁_coeff_ne (by rw [h0, Polynomial.coeff_zero])
  have hlc_ne : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
  obtain ⟨s, hs_ne, hs_eval⟩ := exists_nonzero_coords_eval_ne_zero N P₁.leadingCoeff hlc_ne
  let g : Polynomial Ω := Polynomial.map (MvPolynomial.eval s) P₁
  have hg_coeff : g.coeff P₁.natDegree ≠ 0 := by
    dsimp only [g]
    rw [Polynomial.coeff_map]
    exact hs_eval
  have hg_deg_pos : 1 ≤ g.natDegree :=
    hP₁_deg.trans (Polynomial.le_natDegree_of_ne_zero hg_coeff)
  have hg_deg_ne : g.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at hg_deg_pos)]
    exact_mod_cast (show g.natDegree ≠ 0 by omega)
  obtain ⟨y₀, hy₀_root⟩ := IsAlgClosed.exists_root g hg_deg_ne
  let u : Fin (N + 1) → Ω := Fin.cons y₀ s
  have hu_eval : MvPolynomial.eval u q₁ = 0 := by
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact hy₀_root
  let x : Fin (N + 1) → Ω := u ∘ σ
  have hx_ne : x ≠ 0 := by
    intro h0
    let j₁ : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
    have hj : x (σ.symm j₁) = 0 := congrFun h0 (σ.symm j₁)
    dsimp only [x] at hj
    rw [Function.comp_apply, Equiv.apply_symm_apply] at hj
    exact hs_ne ⟨0, hN⟩ hj
  have hx_eval : MvPolynomial.eval x q = 0 := by
    have hren : MvPolynomial.eval u (MvPolynomial.rename σ q) = MvPolynomial.eval (u ∘ σ) q :=
      MvPolynomial.eval_rename σ u q
    exact hren.symm.trans hu_eval
  exact ⟨x, hx_ne, hx_eval⟩

private lemma eq_C_mul_of_homog_mul {E : Type*} [Field E] {N d : ℕ}
    {F₀ H₀ Q₀ : MvPolynomial (Fin (N + 1)) E}
    (hF₀_hom : F₀.IsHomogeneous d) (hH₀_hom : H₀.IsHomogeneous d)
    (hF₀_ne : F₀ ≠ 0) (hmul : H₀ = F₀ * Q₀) :
    Q₀ = MvPolynomial.C (Q₀.coeff 0) := by
  let Φ : MvPolynomial (Fin (N + 1)) E →+* Polynomial (MvPolynomial (Fin (N + 1)) E) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun k => Polynomial.C (MvPolynomial.X k) * Polynomial.X)
  have hΦ_mon : ∀ (s : Fin (N + 1) →₀ ℕ) (a : E),
      Φ (MvPolynomial.monomial s a) =
        Polynomial.C (MvPolynomial.monomial s a) * Polynomial.X ^ (s.sum fun _ e => e) := by
    intro s a
    dsimp only [Φ]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, RingHom.comp_apply]
    have hprod :
        (s.prod fun k e => (Polynomial.C (MvPolynomial.X k) * Polynomial.X) ^ e) =
          Polynomial.C (s.prod fun k e => (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) E) ^ e) *
            Polynomial.X ^ (s.sum fun _ e => e) := by
      unfold Finsupp.prod Finsupp.sum
      simp_rw [mul_pow, ← Polynomial.C_pow]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← mul_assoc, ← Polynomial.C_mul, ← MvPolynomial.monomial_eq]
  have hΦ_hom : ∀ (P : MvPolynomial (Fin (N + 1)) E), P.IsHomogeneous d →
      Φ P = Polynomial.C P * Polynomial.X ^ d := by
    intro P hP
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    have hterm : ∀ s ∈ P.support,
        Φ (MvPolynomial.monomial s (P.coeff s)) =
          Polynomial.C (MvPolynomial.monomial s (P.coeff s)) * Polynomial.X ^ d := by
      intro s hs
      rw [hΦ_mon]
      have hd_s : (s.sum fun _ e => e) = d := by
        change s.degree = d
        rw [Finsupp.degree_eq_weight_one]
        exact hP (MvPolynomial.mem_support_iff.mp hs)
      rw [hd_s]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum Polynomial.C, ← P.as_sum]
  have hΦ_zero : (Φ Q₀).coeff 0 = MvPolynomial.C (Q₀.coeff 0) := by
    conv_lhs => rw [Q₀.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ s ∈ Q₀.support,
        (Φ (MvPolynomial.monomial s (Q₀.coeff s))).coeff 0 =
          if s = 0 then MvPolynomial.C (Q₀.coeff 0) else 0 := by
      intro s _
      rw [hΦ_mon, Polynomial.coeff_C_mul_X_pow]
      by_cases hs : s = 0
      · subst hs
        simp [MvPolynomial.monomial_zero']
      · have hdeg_ne : (s.sum fun _ e => e) ≠ 0 := by
          intro h0
          apply hs
          ext k
          change s k = 0
          by_cases hk : k ∈ s.support
          · have hle : s k ≤ (s.sum fun _ e => e) := by
              unfold Finsupp.sum
              exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hk
            omega
          · exact Finsupp.notMem_support_iff.mp hk
        simp [hs, Ne.symm hdeg_ne]
    rw [Finset.sum_congr rfl hterm]
    by_cases h0_mem : (0 : Fin (N + 1) →₀ ℕ) ∈ Q₀.support
    · simp [Finset.sum_ite_eq', h0_mem]
    · simp [MvPolynomial.notMem_support_iff.mp h0_mem]
  have hΦ_eq := congrArg Φ hmul
  rw [map_mul, hΦ_hom H₀ hH₀_hom, hΦ_hom F₀ hF₀_hom] at hΦ_eq
  have hcoeff_d := congrArg (fun p => Polynomial.coeff p d) hΦ_eq
  have hlhs : (Polynomial.C H₀ * Polynomial.X ^ d).coeff d = H₀ := by
    simp
  have hrhs : (Polynomial.C F₀ * Polynomial.X ^ d * Φ Q₀).coeff d =
      F₀ * MvPolynomial.C (Q₀.coeff 0) := by
    have hcomm : Polynomial.C F₀ * Polynomial.X ^ d * Φ Q₀ =
        Polynomial.X ^ d * (Polynomial.C F₀ * Φ Q₀) := by ring
    have h0d : (Polynomial.X ^ d * (Polynomial.C F₀ * Φ Q₀)).coeff d =
        (Polynomial.X ^ d * (Polynomial.C F₀ * Φ Q₀)).coeff (0 + d) := by
      rw [zero_add]
    rw [hcomm, h0d, Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, hΦ_zero]
  rw [hlhs, hrhs] at hcoeff_d
  exact mul_left_cancel₀ hF₀_ne (hmul.symm.trans hcoeff_d)

/-- **JKLM Degree-$2d$ Hypersurface Non-Containment Implies Collinearity Corank $1$**:
If `F : HomogEndo E N d` ($N \ge 1$) defines a basepoint-free morphism over an algebraically closed
extension $\Omega / E$ (`F.HasNoBasepointsOver Ω`), maps $Y_r \mapsto Z_r$ projectively for all
$r : \mathrm{Fin}\; m$, and $Y$ is not contained in any hypersurface of degree $2d$
(`NotContainedInDegreeHypersurface (2 * d) Y`, Juul–Krieger–Looper–Mavraki 2025, Definition 1.8),
then `F.coeffVec ≠ 0` and `collinMatrix Y Z` has corank $1$
(`∀ w, collinMatrix Y Z *ᵥ w = 0 → ∃ c : E, w = c • F.coeffVec`). -/
theorem jklm_hypersurface_noncontainment_corank_one
    {E Ω : Type*} [Field E] [Field Ω] [IsAlgClosed Ω] [Algebra E Ω]
    {N d m : ℕ} (hN : 1 ≤ N)
    (F : HomogEndo E N d) (hF_morph : F.HasNoBasepointsOver Ω)
    (Y Z : Fin m → Fin (N + 1) → E)
    (hF_map : ∀ r : Fin m, ProjEquiv (F.eval (Y r)) (Z r))
    (hY_hyp : NotContainedInDegreeHypersurface (2 * d) Y) :
    F.coeffVec ≠ 0 ∧
      ∀ w : Fin (N + 1) × MonomIdx N d → E,
        collinMatrix Y Z *ᵥ w = 0 → ∃ c : E, w = c • F.coeffVec := by
  have hex_i0 : ∃ i₀ : Fin (N + 1), F.coords i₀ ≠ 0 := by
    let x₀ : Fin (N + 1) → Ω := fun i => if i = 0 then 1 else 0
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have h1 : x₀ 0 = 0 := congrFun h0 0
      simp [x₀] at h1
    have hfev := hF_morph x₀ hx₀_ne
    by_contra hall
    push Not at hall
    apply hfev
    ext i
    dsimp only [HomogEndo.eval, HomogEndo.map]
    rw [hall i, map_zero, map_zero, Pi.zero_apply]
  obtain ⟨i₀, hi₀⟩ := hex_i0
  have hF_ne : F.coeffVec ≠ 0 := by
    intro h0
    have hF_zero : F = HomogEndo.ofCoeffVec 0 := by
      rw [← h0, HomogEndo.ofCoeffVec_coeffVec]
    have hi : F.coords i₀ = 0 := by
      rw [hF_zero]; dsimp only [HomogEndo.ofCoeffVec]; simp
    exact hi₀ hi
  refine ⟨hF_ne, fun w hw => ?_⟩
  let H : HomogEndo E N d := HomogEndo.ofCoeffVec w
  have hw_eq : H.coeffVec = w := HomogEndo.coeffVec_ofCoeffVec w
  -- 1. Cross-ratios `F_i H_j - F_j H_i` have degree `2 * d` and vanish on `Y`, hence vanish
  have hcross : ∀ i j : Fin (N + 1), F.coords i * H.coords j = F.coords j * H.coords i := by
    intro i j
    let P : MvPolynomial (Fin (N + 1)) E := F.coords i * H.coords j - F.coords j * H.coords i
    have hdd : d + d = 2 * d := (two_mul d).symm
    have hP_hom : P.IsHomogeneous (2 * d) := by
      have h1 : (F.coords i * H.coords j).IsHomogeneous (2 * d) := by
        rw [← hdd]; exact (F.isHomog i).mul (H.isHomog j)
      have h2 : (-(F.coords j * H.coords i)).IsHomogeneous (2 * d) := by
        rw [← hdd]
        intro s hs
        rw [MvPolynomial.coeff_neg, neg_ne_zero] at hs
        exact ((F.isHomog j).mul (H.isHomog i)) hs
      simpa [P, sub_eq_add_neg] using h1.add h2
    have hP_van : ∀ r : Fin m, MvPolynomial.eval (Y r) P = 0 := by
      intro r
      rcases hF_map r with ⟨u_r, hu_r⟩
      have hZr_i : Z r i = u_r.1 * F.eval (Y r) i := congrFun hu_r i
      have hZr_j : Z r j = u_r.1 * F.eval (Y r) j := congrFun hu_r j
      have hrow := congrFun hw (r, i, j)
      have heval_H : ∀ k : Fin (N + 1),
          ∑ e : MonomIdx N d, w (k, e) * (∏ l : Fin (N + 1), (Y r l) ^ (e.1 l)) =
            H.eval (Y r) k := by
        intro k
        rw [← hw_eq]
        dsimp only [HomogEndo.eval]
        conv_rhs => rw [H.coords_eq_sum_coeffVec k]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      simp only [Matrix.mulVec, dotProduct, collinMatrix, Matrix.of_apply, Pi.zero_apply,
        Fintype.sum_prod_type] at hrow
      simp_rw [sub_mul, Finset.sum_sub_distrib] at hrow
      have haux : ∀ (a b : Fin (N + 1)),
          (∑ x : Fin (N + 1), ∑ y : MonomIdx N d,
            (if x = a then Z r b * ∏ l, Y r l ^ y.1 l else 0) * w (x, y)) =
            Z r b * H.eval (Y r) a := by
        intro a b
        have hite : ∀ x : Fin (N + 1),
            (∑ y : MonomIdx N d,
              (if x = a then Z r b * ∏ l, Y r l ^ y.1 l else 0) * w (x, y)) =
              if x = a then ∑ y : MonomIdx N d, (Z r b * ∏ l, Y r l ^ y.1 l) * w (a, y)
              else 0 := by
          intro x; by_cases hx : x = a <;> simp [hx]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ a]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hmul :
            (∑ y : MonomIdx N d, (Z r b * ∏ l, Y r l ^ y.1 l) * w (a, y)) =
              Z r b * ∑ y : MonomIdx N d, w (a, y) * ∏ l, Y r l ^ y.1 l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [hmul, heval_H a]
      rw [haux i j, haux j i, hZr_i, hZr_j] at hrow
      have hfactor :
          u_r.1 * (F.eval (Y r) j * H.eval (Y r) i - F.eval (Y r) i * H.eval (Y r) j) = 0 := by
        linear_combination hrow
      have hdiff := (mul_eq_zero.mp hfactor).resolve_left u_r.ne_zero
      dsimp only [P, HomogEndo.eval] at hdiff ⊢
      rw [map_sub, map_mul, map_mul]
      linear_combination -hdiff
    exact sub_eq_zero.mp (hY_hyp P hP_hom hP_van)
  -- 2. Deduce `H.coords i = C c * F.coords i` via UFD GCD and basepoint-freeness of `F`
  by_cases hH_i0 : H.coords i₀ = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul, ← hw_eq]
    have hH_all : ∀ i : Fin (N + 1), H.coords i = 0 := by
      intro i
      have hc := hcross i₀ i
      rw [hH_i0, mul_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left hi₀
    ext ⟨i, e⟩
    simp [HomogEndo.coeffVec, hH_all i]
  · let _ : GCDMonoid (MvPolynomial (Fin (N + 1)) E) :=
      UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin (N + 1)) E)
    obtain ⟨A', B', hA_eq, hB_eq, hcop⟩ := extract_gcd (F.coords i₀) (H.coords i₀)
    let G := gcd (F.coords i₀) (H.coords i₀)
    have hG_ne : G ≠ 0 := by
      intro h0
      rw [show gcd (F.coords i₀) (H.coords i₀) = 0 from h0, zero_mul] at hA_eq
      exact hi₀ hA_eq
    have hA'_ne : A' ≠ 0 := fun h0 => hi₀ (by rw [hA_eq, h0, mul_zero])
    have hrel_all : ∀ i : Fin (N + 1), F.coords i * B' = H.coords i * A' := by
      intro i
      have hc := hcross i i₀
      have hmulG : G * (F.coords i * B') = G * (H.coords i * A') := by
        calc
          G * (F.coords i * B') = F.coords i * (G * B') := by ring
          _ = F.coords i * H.coords i₀ := by rw [← hB_eq]
          _ = F.coords i₀ * H.coords i := hc
          _ = (G * A') * H.coords i := by rw [← hA_eq]
          _ = G * (H.coords i * A') := by ring
      exact mul_left_cancel₀ hG_ne hmulG
    have hA'_dvd_all : ∀ i : Fin (N + 1), A' ∣ F.coords i := by
      intro i
      have hdvd_mul : A' ∣ B' * F.coords i := ⟨H.coords i, by rw [mul_comm B', hrel_all i, mul_comm]⟩
      have hdvd_gcd : A' ∣ gcd A' B' * F.coords i := dvd_gcd_mul_of_dvd_mul hdvd_mul
      rcases hcop with ⟨u_g, hu_g⟩
      rw [← hu_g] at hdvd_gcd
      rcases hdvd_gcd with ⟨Q_i, hQi⟩
      refine ⟨(↑(u_g⁻¹) : MvPolynomial (Fin (N + 1)) E) * Q_i, ?_⟩
      calc
        F.coords i = (↑(u_g⁻¹) : MvPolynomial (Fin (N + 1)) E) * ((↑u_g) * F.coords i) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = A' * ((↑(u_g⁻¹) : MvPolynomial (Fin (N + 1)) E) * Q_i) := by
          rw [hQi]; ring
    have hA'_deg0 : A'.totalDegree = 0 := by
      by_contra hdeg_ne
      have hdeg_pos : 1 ≤ A'.totalDegree := Nat.pos_of_ne_zero hdeg_ne
      let q : MvPolynomial (Fin (N + 1)) Ω := MvPolynomial.map (algebraMap E Ω) A'
      have hsupp_eq : q.support = A'.support :=
        MvPolynomial.support_map_of_injective A' (algebraMap E Ω).injective
      have hq_deg : 1 ≤ q.totalDegree := by
        unfold MvPolynomial.totalDegree at hdeg_pos ⊢
        rwa [hsupp_eq]
      obtain ⟨x, hx_ne, hx_zero⟩ := exists_nonzero_zero_of_totalDegree_pos hN hq_deg
      apply hF_morph x hx_ne
      ext i
      rcases hA'_dvd_all i with ⟨Q_i, hQi⟩
      dsimp only [HomogEndo.eval, HomogEndo.map]
      rw [hQi, map_mul, map_mul, show MvPolynomial.eval x q = 0 from hx_zero, zero_mul,
        Pi.zero_apply]
    have hA'_C : A' = MvPolynomial.C (A'.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hA'_deg0
    have hu_ne : A'.coeff 0 ≠ 0 := fun h0 =>
      hA'_ne (by rw [hA'_C, h0, map_zero])
    let Q₀ : MvPolynomial (Fin (N + 1)) E := MvPolynomial.C ((A'.coeff 0)⁻¹) * B'
    have hHi_eq : ∀ i : Fin (N + 1), H.coords i = F.coords i * Q₀ := by
      intro i
      have hr := hrel_all i
      rw [hA'_C] at hr
      calc
        H.coords i
          = (H.coords i * MvPolynomial.C (A'.coeff 0)) *
              MvPolynomial.C ((A'.coeff 0)⁻¹) := by
            rw [mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hu_ne, MvPolynomial.C_1, mul_one]
        _ = (F.coords i * B') * MvPolynomial.C ((A'.coeff 0)⁻¹) := by rw [hr]
        _ = F.coords i * Q₀ := by dsimp only [Q₀]; ring
    have hQ₀_C : Q₀ = MvPolynomial.C (Q₀.coeff 0) :=
      eq_C_mul_of_homog_mul (F.isHomog i₀) (H.isHomog i₀) hi₀ (hHi_eq i₀)
    let c : E := Q₀.coeff 0
    refine ⟨c, ?_⟩
    rw [← hw_eq]
    funext ⟨i, e⟩
    have hi_c : H.coords i = MvPolynomial.C c * F.coords i := by
      rw [hHi_eq i, hQ₀_C, mul_comm]
    simp only [Pi.smul_apply, smul_eq_mul, HomogEndo.coeffVec, hi_c, MvPolynomial.coeff_C_mul]

end CollinearityAndCramer

/-! ## Section 3: Bézout 2-Cocycle Elimination, Effective $\mathbb{P}^N_K$ Shafarevich & Northcott Finiteness -/

section EffectiveDynamicalShafarevich

private def monomIdxToFun (N d : ℕ) : MonomIdx N d → (Fin (N + 1) → Fin (d + 1)) :=
  fun e i =>
    ⟨e.1 i, Nat.lt_succ_of_le (by
      by_cases hi : i ∈ e.1.support
      · have h1 : e.1 i ≤ e.1.degree :=
          Finset.single_le_sum (f := fun j => e.1 j) (fun _ _ => Nat.zero_le _) hi
        exact h1.trans e.2.le
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le d)⟩

private lemma card_monomIdx_le (N d : ℕ) :
    Fintype.card (MonomIdx N d) ≤ (d + 1) ^ (N + 1) := by
  have hinj : Function.Injective (monomIdxToFun N d) := by
    intro e₁ e₂ heq
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun heq i)
  calc
    Fintype.card (MonomIdx N d)
      ≤ Fintype.card (Fin (N + 1) → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ (N + 1) := by simp

lemma HomogEndo.eval_smul_vec {R : Type*} [CommRing R] {N d : ℕ}
    (F : HomogEndo R N d) (c : R) (x : Fin (N + 1) → R) :
    F.eval (c • x) = (c ^ d) • F.eval x := by
  ext i
  dsimp only [HomogEndo.eval, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [F.coords_eq_sum_coeffVec i]
  conv_rhs => rw [F.coords_eq_sum_coeffVec i]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod_pow]
  have hsum_deg : (∑ k : Fin (N + 1), e.1 k) = d := by
    have hsub : e.1.support ⊆ Finset.univ := Finset.subset_univ _
    have h1 : e.1.degree = ∑ k : Fin (N + 1), e.1 k :=
      Finset.sum_subset hsub fun k _ hk => Finsupp.notMem_support_iff.mp hk
    exact h1.symm.trans e.2
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_deg]
  ring

lemma absoluteLogHeight_zpow {L : Type*} [Field L] [NumberField L] (x : L) (z : ℤ) :
    absoluteLogHeight (x ^ z) = (z.natAbs : ℝ) * absoluteLogHeight x := by
  unfold absoluteLogHeight
  rw [Height.logHeight₁_zpow]
  ring

lemma absoluteLogHeight_ringHom_self_le {L : Type*} [Field L] [NumberField L]
    (φ : L →+* L) (x : L) :
    absoluteLogHeight (φ x) ≤ 2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight x := by
  let _ : Algebra L L := φ.toAlgebra
  exact absoluteLogHeight_baseChange_le (K := L) (L := L) x

lemma absoluteLogHeight_inv_matrix_le {L : Type*} [Field L] [NumberField L] {N : ℕ}
    (B : Matrix (Fin (N + 1)) (Fin (N + 1)) L) (hB : IsUnit B.det)
    {H_B : ℝ} (hHB : 0 ≤ H_B) (hB_ht : ∀ i j, absoluteLogHeight (B i j) ≤ H_B) :
    ∀ i j : Fin (N + 1),
      absoluteLogHeight (B⁻¹ i j) ≤
        2 * (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_B +
          Real.log ((N + 1).factorial : ℝ)) := by
  have hinv_eq : B⁻¹ = (B.det)⁻¹ • B.adjugate := by
    have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hB
    apply hu.mul_left_cancel
    rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      inv_mul_cancel₀ hB.ne_zero, one_smul]
  intro i j
  have hentry : B⁻¹ i j = (B.det)⁻¹ * B.adjugate i j := by
    rw [hinv_eq]; rfl
  have hadj : B.adjugate i j = (B.updateCol i (Pi.single j 1)).det := by
    have h1 : (B.adjugate *ᵥ Pi.single j (1 : L)) i = B.adjugate i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← h1, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  rw [hentry, hadj]
  have h1 := absoluteLogHeight_mul_le (B.det)⁻¹ (B.updateCol i (Pi.single j 1)).det
  rw [absoluteLogHeight_inv] at h1
  have hdet1 := absoluteLogHeight_det_le B hHB hB_ht
  have hdet2 :
      absoluteLogHeight (B.updateCol i (Pi.single j 1)).det ≤
        ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_B +
          Real.log ((N + 1).factorial : ℝ) := by
    refine absoluteLogHeight_det_le (B.updateCol i (Pi.single j 1)) hHB fun r c => ?_
    by_cases hc : c = i
    · subst hc
      simp only [Matrix.updateCol_self, Pi.single_apply]
      split_ifs
      · simpa [absoluteLogHeight_one] using hHB
      · simpa [absoluteLogHeight_zero] using hHB
    · simp only [Matrix.updateCol_ne hc]
      exact hB_ht r c
  linarith

private lemma absoluteLogHeight_bind₁_monomial_coeff_le {L : Type*} [Field L] [NumberField L]
    {N : ℕ} (B : Matrix (Fin (N + 1)) (Fin (N + 1)) L)
    {H_B : ℝ} (hHB : 0 ≤ H_B) (hB_ht : ∀ i j, absoluteLogHeight (B i j) ≤ H_B) :
    ∀ (m : ℕ) (s : Fin (N + 1) →₀ ℕ),
      (Finsupp.weight (1 : Fin (N + 1) → ℕ)) s = m →
      ∀ t : Fin (N + 1) →₀ ℕ,
        absoluteLogHeight
            ((MvPolynomial.bind₁
              (fun k => ∑ l : Fin (N + 1), MvPolynomial.C (B k l) * MvPolynomial.X l)
              (MvPolynomial.monomial s (1 : L))).coeff t) ≤
          (2 * ((N : ℝ) + 1)) ^ m * (H_B + Real.log ((N : ℝ) + 1)) := by
  let lin : Fin (N + 1) → MvPolynomial (Fin (N + 1)) L :=
    fun k => ∑ l : Fin (N + 1), MvPolynomial.C (B k l) * MvPolynomial.X l
  have hN_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  intro m
  induction m with
  | zero =>
      intro s hs t
      have hs0 : s = 0 := by
        by_contra hne
        obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hne
        have hpos : 1 ≤ s k₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk₀)
        have hle : s k₀ ≤ (Finsupp.weight (1 : Fin (N + 1) → ℕ)) s := by
          have h1 : s.degree = (Finsupp.weight (1 : Fin (N + 1) → ℕ)) s :=
            DFunLike.congr_fun Finsupp.degree_eq_weight_one s
          rw [← h1]
          exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hk₀
        omega
      subst hs0
      have h1 : MvPolynomial.monomial (0 : Fin (N + 1) →₀ ℕ) (1 : L) = 1 := rfl
      rw [h1, map_one, MvPolynomial.coeff_one]
      simp only [pow_zero, one_mul]
      split_ifs
      · rw [absoluteLogHeight_one]; linarith
      · rw [absoluteLogHeight_zero]; linarith
  | succ m ih =>
      intro s hs t
      have hs_ne : s ≠ 0 := by
        intro h0; subst h0; simp at hs
      obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hs_ne
      have hk₀_pos : 1 ≤ s k₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk₀)
      let s' : Fin (N + 1) →₀ ℕ := s - Finsupp.single k₀ 1
      have hs_split : s = s' + Finsupp.single k₀ 1 := by
        ext k
        by_cases hk : k = k₀
        · subst hk; simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [s', hk]
      have hs'_wt : (Finsupp.weight (1 : Fin (N + 1) → ℕ)) s' = m := by
        have h1 : (Finsupp.weight (1 : Fin (N + 1) → ℕ)) s =
            (Finsupp.weight (1 : Fin (N + 1) → ℕ)) s' + 1 := by
          conv_lhs => rw [hs_split]
          rw [map_add]
          simp [Finsupp.weight_apply, Finsupp.sum_single_index]
        omega
      have hmon_split :
          MvPolynomial.monomial s (1 : L) =
            MvPolynomial.monomial s' (1 : L) * MvPolynomial.X k₀ := by
        conv_lhs => rw [hs_split]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      change absoluteLogHeight ((MvPolynomial.bind₁ lin (MvPolynomial.monomial s (1 : L))).coeff t) ≤ _
      rw [hmon_split, map_mul, MvPolynomial.bind₁_X_right]
      let Q := MvPolynomial.bind₁ lin (MvPolynomial.monomial s' (1 : L))
      have hcoeff_eq :
          (Q * lin k₀).coeff t =
            ∑ l : Fin (N + 1),
              if 1 ≤ t l then B k₀ l * Q.coeff (t - Finsupp.single l 1) else 0 := by
        dsimp only [lin]
        rw [Finset.mul_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← mul_assoc, mul_comm Q (MvPolynomial.C (B k₀ l)), mul_assoc,
          MvPolynomial.coeff_C_mul]
        by_cases hl : 1 ≤ t l
        · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hl))]
          have ht_eq : t = (t - Finsupp.single l 1) + Finsupp.single l 1 := by
            ext k
            by_cases hk : k = l
            · subst hk; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            · simp [hk]
          conv_lhs => rw [ht_eq, MvPolynomial.coeff_mul_X]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hl h))]
          have ht0 : t l = 0 := by omega
          have hzero : (Q * MvPolynomial.X l).coeff t = 0 := by
            rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ab hab => ?_
            rw [Finset.mem_antidiagonal] at hab
            have hb_ne : (MvPolynomial.X (R := L) l).coeff ab.2 = 0 := by
              rw [MvPolynomial.coeff_X]
              split_ifs with h
              · exfalso
                have h1 : t l = ab.1 l + ab.2 l := by rw [← hab]; rfl
                rw [← h, Finsupp.single_eq_same] at h1
                omega
              · rfl
            simp [hb_ne]
          rw [hzero, mul_zero]
      change absoluteLogHeight ((Q * lin k₀).coeff t) ≤ _
      rw [hcoeff_eq]
      have hsum := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (Fin (N + 1)))
        (fun l => if 1 ≤ t l then B k₀ l * Q.coeff (t - Finsupp.single l 1) else 0)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hsum
      have hterm : ∀ l : Fin (N + 1),
          absoluteLogHeight
              (if 1 ≤ t l then B k₀ l * Q.coeff (t - Finsupp.single l 1) else 0) ≤
            H_B + (2 * ((N : ℝ) + 1)) ^ m * (H_B + Real.log ((N : ℝ) + 1)) := by
        intro l
        split_ifs
        · have h1 := absoluteLogHeight_mul_le (B k₀ l) (Q.coeff (t - Finsupp.single l 1))
          have h2 := hB_ht k₀ l
          have h3 := ih s' hs'_wt (t - Finsupp.single l 1)
          linarith
        · rw [absoluteLogHeight_zero]
          positivity
      have hpow_ge1 : (1 : ℝ) ≤ (2 * ((N : ℝ) + 1)) ^ m := one_le_pow₀ (by linarith)
      have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
      have hHL : 0 ≤ H_B + Real.log ((N : ℝ) + 1) := by linarith
      have hle_sum :
          (∑ l : Fin (N + 1),
            absoluteLogHeight
              (if 1 ≤ t l then B k₀ l * Q.coeff (t - Finsupp.single l 1) else 0)) ≤
            ((N : ℝ) + 1) * (H_B + (2 * ((N : ℝ) + 1)) ^ m * (H_B + Real.log ((N : ℝ) + 1))) := by
        calc
          (∑ l : Fin (N + 1), _)
            ≤ ∑ _l : Fin (N + 1),
                (H_B + (2 * ((N : ℝ) + 1)) ^ m * (H_B + Real.log ((N : ℝ) + 1))) :=
              Finset.sum_le_sum fun l _ => hterm l
          _ = ((N : ℝ) + 1) *
                (H_B + (2 * ((N : ℝ) + 1)) ^ m * (H_B + Real.log ((N : ℝ) + 1))) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have haux1 :
          Real.log ((N : ℝ) + 1) + ((N : ℝ) + 1) * H_B ≤
            ((N : ℝ) + 1) * (H_B + Real.log ((N : ℝ) + 1)) := by
        nlinarith [hN_nn, hN1_ge1]
      have haux2 :
          ((N : ℝ) + 1) * (H_B + Real.log ((N : ℝ) + 1)) ≤
            ((N : ℝ) + 1) * (2 * ((N : ℝ) + 1)) ^ m * (H_B + Real.log ((N : ℝ) + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hpow_ge1
          (mul_nonneg (by positivity : 0 ≤ (N : ℝ) + 1) hHL)
        linarith
      calc
        absoluteLogHeight (∑ l : Fin (N + 1),
            if 1 ≤ t l then B k₀ l * Q.coeff (t - Finsupp.single l 1) else 0)
          ≤ Real.log ((N : ℝ) + 1) +
              ((N : ℝ) + 1) *
                (H_B + (2 * ((N : ℝ) + 1)) ^ m * (H_B + Real.log ((N : ℝ) + 1))) := by
            linarith
        _ ≤ ((N : ℝ) + 1) * (2 * ((N : ℝ) + 1)) ^ m * (H_B + Real.log ((N : ℝ) + 1)) +
              ((N : ℝ) + 1) * (2 * ((N : ℝ) + 1)) ^ m * (H_B + Real.log ((N : ℝ) + 1)) := by
            linarith [haux1, haux2]
        _ = (2 * ((N : ℝ) + 1)) ^ (m + 1) * (H_B + Real.log ((N : ℝ) + 1)) := by
            rw [pow_succ]; ring

/-- Explicit Weil height bound on the coefficients of a conjugate `G.conj B hB`. -/
lemma absoluteLogHeight_conj_coeffVec_le {L : Type*} [Field L] [NumberField L] {N d : ℕ}
    (G : HomogEndo L N d) {H_G : ℝ} (hHG : 0 ≤ H_G)
    (hG_ht : ∀ p, absoluteLogHeight (G.coeffVec p) ≤ H_G)
    (B : Matrix (Fin (N + 1)) (Fin (N + 1)) L) (hB : IsUnit B.det)
    {H_B : ℝ} (hHB : 0 ≤ H_B) (hB_ht : ∀ i j, absoluteLogHeight (B i j) ≤ H_B) :
    ∀ p : Fin (N + 1) × MonomIdx N d,
      absoluteLogHeight ((G.conj B hB).coeffVec p) ≤
        ((N : ℝ) + 1) * ((d : ℝ) + 1) ^ (N + 1) *
          (H_G +
            (2 * ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) + (2 * ((N : ℝ) + 1)) ^ d) * H_B +
            2 * Real.log ((N + 1).factorial : ℝ) +
            (2 * ((N : ℝ) + 1)) ^ d * Real.log ((N : ℝ) + 1)) +
        ((N : ℝ) + 1) * Real.log (((d : ℝ) + 1) ^ (N + 1)) +
        Real.log ((N : ℝ) + 1) := by
  let lin : Fin (N + 1) → MvPolynomial (Fin (N + 1)) L :=
    fun k => ∑ l : Fin (N + 1), MvPolynomial.C (B k l) * MvPolynomial.X l
  have hBinv := absoluteLogHeight_inv_matrix_le B hB hHB hB_ht
  have hN_log : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hfac_log : 0 ≤ Real.log ((N + 1).factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (N + 1))
  have hcard_M_pos : 1 ≤ Fintype.card (MonomIdx N d) := by
    let e0 : MonomIdx N d := ⟨Finsupp.single 0 d, by simp [Finsupp.degree_single]⟩
    exact Fintype.card_pos_iff.mpr ⟨e0⟩
  have hcard_M_le : (Fintype.card (MonomIdx N d) : ℝ) ≤ ((d : ℝ) + 1) ^ (N + 1) := by
    exact_mod_cast card_monomIdx_le N d
  intro ⟨i, e⟩
  have hce :
      (G.conj B hB).coeffVec (i, e) =
        ∑ j : Fin (N + 1), B⁻¹ i j *
          ∑ e' : MonomIdx N d,
            G.coeffVec (j, e') *
              (MvPolynomial.bind₁ lin (MvPolynomial.monomial e'.1 (1 : L))).coeff e.1 := by
    dsimp only [HomogEndo.coeffVec, HomogEndo.conj]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coeff_C_mul]
    congr 1
    conv_lhs => rw [G.coords_eq_sum_coeffVec j]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    have hmon_c :
        MvPolynomial.monomial e'.1 (G.coeffVec (j, e')) =
          MvPolynomial.C (G.coeffVec (j, e')) * MvPolynomial.monomial e'.1 (1 : L) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon_c, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.coeff_C_mul]
    rfl
  rw [hce]
  let B_term : ℝ :=
    H_G + (2 * ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) + (2 * ((N : ℝ) + 1)) ^ d) * H_B +
      2 * Real.log ((N + 1).factorial : ℝ) +
      (2 * ((N : ℝ) + 1)) ^ d * Real.log ((N : ℝ) + 1)
  have hB_term_nn : 0 ≤ B_term := by dsimp only [B_term]; positivity
  have houter := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (Fin (N + 1)))
    (fun j => B⁻¹ i j * ∑ e' : MonomIdx N d,
      G.coeffVec (j, e') *
        (MvPolynomial.bind₁ lin (MvPolynomial.monomial e'.1 (1 : L))).coeff e.1)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at houter
  have hinner_le : ∀ j : Fin (N + 1),
      absoluteLogHeight
          (B⁻¹ i j * ∑ e' : MonomIdx N d,
            G.coeffVec (j, e') *
              (MvPolynomial.bind₁ lin (MvPolynomial.monomial e'.1 (1 : L))).coeff e.1) ≤
        ((d : ℝ) + 1) ^ (N + 1) * B_term + Real.log (((d : ℝ) + 1) ^ (N + 1)) := by
    intro j
    have hmul := absoluteLogHeight_mul_le (B⁻¹ i j)
      (∑ e' : MonomIdx N d,
        G.coeffVec (j, e') *
          (MvPolynomial.bind₁ lin (MvPolynomial.monomial e'.1 (1 : L))).coeff e.1)
    have hsum_in := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (MonomIdx N d))
      (fun e' => G.coeffVec (j, e') *
        (MvPolynomial.bind₁ lin (MvPolynomial.monomial e'.1 (1 : L))).coeff e.1)
    simp only [Finset.card_univ] at hsum_in
    have he'_le : ∀ e' : MonomIdx N d,
        absoluteLogHeight
            (G.coeffVec (j, e') *
              (MvPolynomial.bind₁ lin (MvPolynomial.monomial e'.1 (1 : L))).coeff e.1) ≤
          H_G + (2 * ((N : ℝ) + 1)) ^ d * (H_B + Real.log ((N : ℝ) + 1)) := by
      intro e'
      have hm1 := absoluteLogHeight_mul_le (G.coeffVec (j, e'))
        ((MvPolynomial.bind₁ lin (MvPolynomial.monomial e'.1 (1 : L))).coeff e.1)
      have hwt : (Finsupp.weight (1 : Fin (N + 1) → ℕ)) e'.1 = d :=
        (DFunLike.congr_fun Finsupp.degree_eq_weight_one e'.1).symm.trans e'.2
      have hm2 := absoluteLogHeight_bind₁_monomial_coeff_le B hHB hB_ht d e'.1 hwt e.1
      have hm3 := hG_ht (j, e')
      linarith
    have hlog_card : Real.log (Fintype.card (MonomIdx N d) : ℝ) ≤
        Real.log (((d : ℝ) + 1) ^ (N + 1)) :=
      Real.log_le_log (by exact_mod_cast hcard_M_pos) hcard_M_le
    have hsum_e' :
        (∑ e' : MonomIdx N d,
          absoluteLogHeight
            (G.coeffVec (j, e') *
              (MvPolynomial.bind₁ lin (MvPolynomial.monomial e'.1 (1 : L))).coeff e.1)) ≤
          (Fintype.card (MonomIdx N d) : ℝ) *
            (H_G + (2 * ((N : ℝ) + 1)) ^ d * (H_B + Real.log ((N : ℝ) + 1))) := by
      calc
        (∑ e' : MonomIdx N d, _)
          ≤ ∑ _e' : MonomIdx N d,
              (H_G + (2 * ((N : ℝ) + 1)) ^ d * (H_B + Real.log ((N : ℝ) + 1))) :=
            Finset.sum_le_sum fun e' _ => he'_le e'
        _ = (Fintype.card (MonomIdx N d) : ℝ) *
              (H_G + (2 * ((N : ℝ) + 1)) ^ d * (H_B + Real.log ((N : ℝ) + 1))) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hinv_j := hBinv i j
    have hcard_ge1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (N + 1) := one_le_pow₀ (by linarith)
    have hcard_M_ge1 : (1 : ℝ) ≤ (Fintype.card (MonomIdx N d) : ℝ) := by exact_mod_cast hcard_M_pos
    have hnonneg_Binv :
        0 ≤ 2 * (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_B +
          Real.log ((N + 1).factorial : ℝ)) := by positivity
    have hnonneg_in :
        0 ≤ H_G + (2 * ((N : ℝ) + 1)) ^ d * (H_B + Real.log ((N : ℝ) + 1)) := by positivity
    have hprod_le :
        (Fintype.card (MonomIdx N d) : ℝ) *
            (H_G + (2 * ((N : ℝ) + 1)) ^ d * (H_B + Real.log ((N : ℝ) + 1))) +
          2 * (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_B +
            Real.log ((N + 1).factorial : ℝ)) ≤
          ((d : ℝ) + 1) ^ (N + 1) * B_term := by
      have h1 :
          (Fintype.card (MonomIdx N d) : ℝ) *
              (H_G + (2 * ((N : ℝ) + 1)) ^ d * (H_B + Real.log ((N : ℝ) + 1))) ≤
            ((d : ℝ) + 1) ^ (N + 1) *
              (H_G + (2 * ((N : ℝ) + 1)) ^ d * (H_B + Real.log ((N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hcard_M_le hnonneg_in
      have h2 :
          1 * (2 * (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_B +
            Real.log ((N + 1).factorial : ℝ))) ≤
          ((d : ℝ) + 1) ^ (N + 1) *
            (2 * (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_B +
              Real.log ((N + 1).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_ge1 hnonneg_Binv
      dsimp only [B_term]
      linarith
    linarith
  have hsum_j :
      (∑ j : Fin (N + 1),
        absoluteLogHeight
          (B⁻¹ i j * ∑ e' : MonomIdx N d,
            G.coeffVec (j, e') *
              (MvPolynomial.bind₁ lin (MvPolynomial.monomial e'.1 (1 : L))).coeff e.1)) ≤
        ((N : ℝ) + 1) * (((d : ℝ) + 1) ^ (N + 1) * B_term +
          Real.log (((d : ℝ) + 1) ^ (N + 1))) := by
    calc
      (∑ j : Fin (N + 1), _)
        ≤ ∑ _j : Fin (N + 1),
            (((d : ℝ) + 1) ^ (N + 1) * B_term + Real.log (((d : ℝ) + 1) ^ (N + 1))) :=
          Finset.sum_le_sum fun j _ => hinner_le j
      _ = ((N : ℝ) + 1) * (((d : ℝ) + 1) ^ (N + 1) * B_term +
            Real.log (((d : ℝ) + 1) ^ (N + 1))) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  dsimp only [B_term] at hsum_j
  linarith

/-- **Unified Bézout + Effective $\mathrm{GL}_{N+1}$ Hilbert 90 Descent**:
Given `Ψ ∈ GL_{N+1}(L)`, bounded-height matrices `M σ = α σ • (Ψ⁻¹ * σ(Ψ))`, and a bounded-height
scalar family `β σ = (α σ)^{k₀} * (σ Δ / Δ)` with `Nat.Coprime k₀ (N + 1)`, constructs an
invertible `K`-rational matrix `A_K ∈ GL_{N+1}(K)`, a bounded-height invertible matrix
`B ∈ GL_{N+1}(L)`, and a nonzero scalar `Λ_inv ∈ L` such that
`(algebraMap K L).mapMatrix A_K = (Λ_inv • Ψ) * B`. -/
theorem bezout_hilbert90_gl_descent
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {N k₀ : ℕ} (hk_cop : Nat.Coprime k₀ (N + 1))
    (Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) L) (hΨ : IsUnit Ψ.det)
    (M : Gal(L/K) → Matrix (Fin (N + 1)) (Fin (N + 1)) L)
    (α : Gal(L/K) → L) (hα : ∀ σ, α σ ≠ 0)
    (hM_eq : ∀ σ : Gal(L/K), M σ = (α σ) • (Ψ⁻¹ * σ.toRingHom.mapMatrix Ψ))
    {H_M : ℝ} (hHM : 0 ≤ H_M) (hM_ht : ∀ σ i j, absoluteLogHeight (M σ i j) ≤ H_M)
    (β : Gal(L/K) → L) (_hβ_ne : ∀ σ, β σ ≠ 0)
    {H_β : ℝ} (hHβ : 0 ≤ H_β) (hβ_ht : ∀ σ, absoluteLogHeight (β σ) ≤ H_β)
    (Δ : L) (hΔ : Δ ≠ 0)
    (hβ_eq : ∀ σ : Gal(L/K), β σ = (α σ) ^ k₀ * (σ Δ / Δ)) :
    let u : ℤ := Nat.gcdA k₀ (N + 1)
    let v : ℤ := Nat.gcdB k₀ (N + 1)
    let H_c : ℝ :=
      (u.natAbs : ℝ) * H_β +
      (v.natAbs : ℝ) * (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_M +
        Real.log ((N + 1).factorial : ℝ)) + H_M
    ∃ (A_K : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
      (B : Matrix (Fin (N + 1)) (Fin (N + 1)) L) (Λ_inv : L),
      IsUnit A_K.det ∧ IsUnit B.det ∧ Λ_inv ≠ 0 ∧
      (algebraMap K L).mapMatrix A_K = (Λ_inv • Ψ) * B ∧
      (∀ i j, absoluteLogHeight (B i j) ≤
        (Module.finrank ℚ L : ℝ) ^ 3 *
          Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
            (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) +
          (Module.finrank ℚ L : ℝ) * H_c +
          (Module.finrank ℚ L : ℝ) ^ 2 * Real.log ((N : ℝ) + 2) +
          ((Module.finrank ℚ L : ℝ) + 1) * Real.log (Module.finrank ℚ L : ℝ) + 2) := by
  intro u v H_c
  have hbezout : (k₀ : ℤ) * u + ((N + 1 : ℕ) : ℤ) * v = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab k₀ (N + 1)
    rw [hk_cop.gcd_eq_one] at h1
    simpa [u, v] using h1.symm
  have hΨ_det_ne : Ψ.det ≠ 0 := hΨ.ne_zero
  have hM_det_eq : ∀ σ : Gal(L/K),
      (M σ).det = (α σ) ^ (N + 1) * (σ Ψ.det / Ψ.det) := by
    intro σ
    rw [hM_eq σ, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
    have hinv_det : (Ψ⁻¹).det = (Ψ.det)⁻¹ := by
      have h1 : (Ψ⁻¹ * Ψ).det = 1 := by rw [Matrix.nonsing_inv_mul Ψ hΨ, Matrix.det_one]
      rw [Matrix.det_mul] at h1
      exact mul_right_cancel₀ hΨ_det_ne (h1.trans (inv_mul_cancel₀ hΨ_det_ne).symm)
    rw [hinv_det, ← RingHom.map_det]
    simp [div_eq_inv_mul]
  have hM_det_ne : ∀ σ : Gal(L/K), (M σ).det ≠ 0 := by
    intro σ
    rw [hM_det_eq σ]
    exact mul_ne_zero (pow_ne_zero _ (hα σ))
      (div_ne_zero ((map_ne_zero σ.toRingHom).mpr hΨ_det_ne) hΨ_det_ne)
  let γ : Gal(L/K) → L := fun σ => (β σ) ^ u * ((M σ).det) ^ v
  let Λ : L := Δ ^ u * (Ψ.det) ^ v
  have hΛ_ne : Λ ≠ 0 := mul_ne_zero (zpow_ne_zero u hΔ) (zpow_ne_zero v hΨ_det_ne)
  let Λ_inv : L := Λ⁻¹
  have hΛ_inv_ne : Λ_inv ≠ 0 := inv_ne_zero hΛ_ne
  have hγ_eq : ∀ σ : Gal(L/K), γ σ = α σ * (σ Λ / Λ) := by
    intro σ
    dsimp only [γ, Λ]
    rw [hβ_eq σ, hM_det_eq σ, mul_zpow, mul_zpow, div_zpow, div_zpow,
      ← zpow_natCast (α σ) k₀, ← zpow_natCast (α σ) (N + 1),
      ← zpow_mul, ← zpow_mul]
    have hmap_Λ : σ (Δ ^ u * (Ψ.det) ^ v) = (σ Δ) ^ u * (σ Ψ.det) ^ v := by
      rw [map_mul, map_zpow₀, map_zpow₀]
    rw [hmap_Λ]
    have hα_comb : (α σ) ^ ((k₀ : ℤ) * u) * (α σ) ^ (((N + 1 : ℕ) : ℤ) * v) = α σ := by
      rw [← zpow_add₀ (hα σ), hbezout, zpow_one]
    calc
      ((α σ) ^ ((k₀ : ℤ) * u) * ((σ Δ) ^ u / Δ ^ u)) *
          ((α σ) ^ (((N + 1 : ℕ) : ℤ) * v) * ((σ Ψ.det) ^ v / (Ψ.det) ^ v))
        = ((α σ) ^ ((k₀ : ℤ) * u) * (α σ) ^ (((N + 1 : ℕ) : ℤ) * v)) *
            (((σ Δ) ^ u * (σ Ψ.det) ^ v) / (Δ ^ u * (Ψ.det) ^ v)) := by
            ring
      _ = α σ * (((σ Δ) ^ u * (σ Ψ.det) ^ v) / (Δ ^ u * (Ψ.det) ^ v)) := by rw [hα_comb]
  have hγ_ne : ∀ σ : Gal(L/K), γ σ ≠ 0 := by
    intro σ
    rw [hγ_eq σ]
    exact mul_ne_zero (hα σ) (div_ne_zero ((map_ne_zero σ.toRingHom).mpr hΛ_ne) hΛ_ne)
  let Ψ₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) L := Λ_inv • Ψ
  have hΨ₁_unit : IsUnit Ψ₁.det := by
    dsimp only [Ψ₁]
    rw [Matrix.det_smul, Fintype.card_fin]
    exact (IsUnit.pow _ (Ne.isUnit hΛ_inv_ne)).mul hΨ
  have hΨ₁_inv : Ψ₁⁻¹ = Λ • Ψ⁻¹ := by
    have hu : IsUnit Ψ₁ := (Matrix.isUnit_iff_isUnit_det Ψ₁).mpr hΨ₁_unit
    apply hu.mul_right_cancel
    rw [Matrix.nonsing_inv_mul _ hΨ₁_unit]
    dsimp only [Ψ₁, Λ_inv]
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hΛ_ne, one_smul, Matrix.nonsing_inv_mul _ hΨ]
  let c : Gal(L/K) → Matrix (Fin (N + 1)) (Fin (N + 1)) L := fun σ => (γ σ)⁻¹ • M σ
  have hc_eq_Ψ₁ : ∀ σ : Gal(L/K), c σ = Ψ₁⁻¹ * σ.toRingHom.mapMatrix Ψ₁ := by
    intro σ
    have hmap_Ψ₁ : σ.toRingHom.mapMatrix Ψ₁ = (σ Λ_inv) • σ.toRingHom.mapMatrix Ψ := by
      ext i j; simp [Ψ₁]
    rw [hΨ₁_inv, hmap_Ψ₁, smul_mul_smul_comm]
    dsimp only [c]
    rw [hM_eq σ, smul_smul]
    congr 1
    rw [hγ_eq σ]
    have hσΛ_inv : σ Λ_inv = (σ Λ)⁻¹ := by
      dsimp only [Λ_inv]; exact map_inv₀ σ.toRingHom Λ
    rw [hσΛ_inv]
    have hσΛ_ne : σ Λ ≠ 0 := (map_ne_zero σ.toRingHom).mpr hΛ_ne
    have hα_ne : α σ ≠ 0 := hα σ
    field_simp [hα_ne, hΛ_ne, hσΛ_ne]
  have hc_det : ∀ σ : Gal(L/K), (c σ).det ≠ 0 := by
    intro σ
    rw [hc_eq_Ψ₁ σ, Matrix.det_mul]
    have h1 : IsUnit (Ψ₁⁻¹).det := by
      have hmul : (Ψ₁⁻¹ * Ψ₁).det = 1 := by rw [Matrix.nonsing_inv_mul _ hΨ₁_unit, Matrix.det_one]
      rw [Matrix.det_mul] at hmul
      exact IsUnit.of_mul_eq_one _ hmul
    have h2 : IsUnit (σ.toRingHom.mapMatrix Ψ₁).det := by
      rw [← RingHom.map_det]; exact hΨ₁_unit.map σ.toRingHom
    exact (h1.mul h2).ne_zero
  have hc_cocycle : ∀ σ τ : Gal(L/K), c (σ * τ) = c σ * σ.toRingHom.mapMatrix (c τ) := by
    intro σ τ
    rw [hc_eq_Ψ₁ (σ * τ), hc_eq_Ψ₁ σ, hc_eq_Ψ₁ τ]
    have hmap_mul :
        (σ * τ).toRingHom.mapMatrix Ψ₁ =
          σ.toRingHom.mapMatrix (τ.toRingHom.mapMatrix Ψ₁) := by
      ext i j; simp [AlgEquiv.mul_apply]
    have hmap_prod :
        σ.toRingHom.mapMatrix (Ψ₁⁻¹ * τ.toRingHom.mapMatrix Ψ₁) =
          σ.toRingHom.mapMatrix (Ψ₁⁻¹) * σ.toRingHom.mapMatrix (τ.toRingHom.mapMatrix Ψ₁) := by
      rw [map_mul]
    have hmid :
        (σ.toRingHom.mapMatrix Ψ₁) * (σ.toRingHom.mapMatrix Ψ₁⁻¹) = 1 := by
      rw [← map_mul, Matrix.mul_nonsing_inv _ hΨ₁_unit, map_one]
    rw [hmap_mul, hmap_prod]
    calc
      Ψ₁⁻¹ * σ.toRingHom.mapMatrix (τ.toRingHom.mapMatrix Ψ₁)
        = Ψ₁⁻¹ * 1 * σ.toRingHom.mapMatrix (τ.toRingHom.mapMatrix Ψ₁) := by rw [mul_one]
      _ = Ψ₁⁻¹ * (σ.toRingHom.mapMatrix Ψ₁ * σ.toRingHom.mapMatrix Ψ₁⁻¹) *
            σ.toRingHom.mapMatrix (τ.toRingHom.mapMatrix Ψ₁) := by rw [hmid]
      _ = (Ψ₁⁻¹ * σ.toRingHom.mapMatrix Ψ₁) *
            (σ.toRingHom.mapMatrix Ψ₁⁻¹ * σ.toRingHom.mapMatrix (τ.toRingHom.mapMatrix Ψ₁)) := by
            simp only [mul_assoc]
  have hHc_nn : 0 ≤ H_c := by
    dsimp only [H_c]
    have hlog_nn : 0 ≤ Real.log ((N + 1).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (N + 1))
    positivity
  have hc_ht : ∀ σ i j, absoluteLogHeight (c σ i j) ≤ H_c := by
    intro σ i j
    dsimp only [c, Matrix.smul_apply, smul_eq_mul]
    have h1 := absoluteLogHeight_mul_le (γ σ)⁻¹ (M σ i j)
    rw [absoluteLogHeight_inv] at h1
    have h2 : absoluteLogHeight (γ σ) ≤
        (u.natAbs : ℝ) * H_β +
          (v.natAbs : ℝ) * (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_M +
            Real.log ((N + 1).factorial : ℝ)) := by
      dsimp only [γ]
      have hm := absoluteLogHeight_mul_le ((β σ) ^ u) (((M σ).det) ^ v)
      rw [absoluteLogHeight_zpow, absoluteLogHeight_zpow] at hm
      have hb := mul_le_mul_of_nonneg_left (hβ_ht σ) (Nat.cast_nonneg u.natAbs)
      have hd := mul_le_mul_of_nonneg_left
        (absoluteLogHeight_det_le (M σ) hHM (hM_ht σ)) (Nat.cast_nonneg v.natAbs)
      linarith
    have h3 := hM_ht σ i j
    dsimp only [H_c]
    linarith
  obtain ⟨B, hB_det, hB_cocycle, hB_ht⟩ :=
    effective_hilbert90_gl K L c hc_det hc_cocycle hHc_nn hc_ht
  let A_L : Matrix (Fin (N + 1)) (Fin (N + 1)) L := Ψ₁ * B
  have hAL_fixed : ∀ (i j : Fin (N + 1)) (σ : Gal(L/K)), σ (A_L i j) = A_L i j := by
    intro i j σ
    have hmat : σ.toRingHom.mapMatrix A_L = A_L := by
      dsimp only [A_L]
      rw [map_mul]
      have hΨ₁_σ : σ.toRingHom.mapMatrix Ψ₁ = Ψ₁ * c σ := by
        rw [hc_eq_Ψ₁ σ, ← mul_assoc, Matrix.mul_nonsing_inv _ hΨ₁_unit, one_mul]
      rw [hΨ₁_σ, mul_assoc, hB_cocycle σ]
    exact congrFun (congrFun hmat i) j
  have hAK_exists : ∀ i j : Fin (N + 1), ∃ a : K, algebraMap K L a = A_L i j :=
    fun i j => (InfiniteGalois.mem_range_algebraMap_iff_fixed (A_L i j)).mpr (hAL_fixed i j)
  let A_K : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
    Matrix.of fun i j => (hAK_exists i j).choose
  have hAK_map : (algebraMap K L).mapMatrix A_K = A_L := by
    ext i j
    exact (hAK_exists i j).choose_spec
  have hB_unit : IsUnit B.det := Ne.isUnit hB_det
  have hAL_unit : IsUnit A_L.det := by
    dsimp only [A_L]; rw [Matrix.det_mul]; exact hΨ₁_unit.mul hB_unit
  have hAK_unit : IsUnit A_K.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hm : algebraMap K L A_K.det = 0 := by rw [h0, map_zero]
    rw [RingHom.map_det, hAK_map] at hm
    exact hAL_unit.ne_zero hm
  exact ⟨A_K, B, Λ_inv, hAK_unit, hB_unit, hΛ_inv_ne, hAK_map, hB_ht⟩

lemma absoluteLogHeight_frameMatrix_le {L : Type*} [Field L] [NumberField L] {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → L) (f : Fin (N + 2) ↪ ι)
    {H_Q : ℝ} (hHQ : 0 ≤ H_Q) (hQ_ht : ∀ q i, absoluteLogHeight (Q q i) ≤ H_Q) :
    ∀ i j : Fin (N + 1),
      absoluteLogHeight ((frameMatrix Q f) i j) ≤
        (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) + 1) * H_Q +
          Real.log ((N + 1).factorial : ℝ) := by
  intro i j
  unfold frameMatrix
  simp only [Matrix.mul_diagonal]
  have hcram :
      ((tupleColMatrix Q (fun c : Fin (N + 1) => f c.castSucc)).cramer
        (Q (f (Fin.last (N + 1)))) j) =
        (tupleColMatrix Q (frameSwapEmb f j)).det := by
    have hsw : ∀ c : Fin (N + 1),
        frameSwapEmb f j c = if c = j then f (Fin.last (N + 1)) else f c.castSucc :=
      fun _ => rfl
    rw [Matrix.cramer_apply]
    congr 1
    ext r c
    simp only [tupleColMatrix, Matrix.of_apply, Matrix.updateCol_apply, hsw]
    split_ifs with h <;> simp
  rw [hcram]
  have h1 := absoluteLogHeight_mul_le
    (tupleColMatrix Q (fun c : Fin (N + 1) => f c.castSucc) i j)
    (tupleColMatrix Q (frameSwapEmb f j)).det
  have hB : absoluteLogHeight (tupleColMatrix Q (fun c : Fin (N + 1) => f c.castSucc) i j) ≤ H_Q :=
    hQ_ht (f j.castSucc) i
  have hdet := absoluteLogHeight_det_le (tupleColMatrix Q (frameSwapEmb f j)) hHQ
    (fun r c => hQ_ht (frameSwapEmb f j c) r)
  linarith only [h1, hB, hdet]

lemma absoluteLogHeight_collinMatrix_le {L : Type*} [Field L] [NumberField L] {N d n : ℕ}
    (P R_pts : Fin n → Fin (N + 1) → L)
    {H_P : ℝ} (hHP : 0 ≤ H_P)
    (hP_ht : ∀ r i, absoluteLogHeight (P r i) ≤ H_P)
    (hR_ht : ∀ r i, absoluteLogHeight (R_pts r i) ≤ H_P) :
    ∀ (row : Fin n × Fin (N + 1) × Fin (N + 1)) (col : Fin (N + 1) × MonomIdx N d),
      absoluteLogHeight (collinMatrix P R_pts row col) ≤ ((d : ℝ) + 1) * H_P := by
  rintro ⟨r, j, k⟩ ⟨i, e⟩
  dsimp only [collinMatrix, Matrix.of_apply]
  have hmon :
      absoluteLogHeight (∏ l : Fin (N + 1), (P r l) ^ (e.1 l)) ≤ (d : ℝ) * H_P := by
    have hprod := absoluteLogHeight_finset_prod_le (Finset.univ : Finset (Fin (N + 1)))
      (fun l => (P r l) ^ (e.1 l))
    have hsum_deg : (∑ l : Fin (N + 1), (e.1 l : ℝ)) = (d : ℝ) := by
      have hsub : e.1.support ⊆ Finset.univ := Finset.subset_univ _
      have h1 : e.1.degree = ∑ l : Fin (N + 1), e.1 l :=
        Finset.sum_subset hsub fun l _ hl => Finsupp.notMem_support_iff.mp hl
      exact_mod_cast h1.symm.trans e.2
    calc
      absoluteLogHeight (∏ l : Fin (N + 1), (P r l) ^ (e.1 l))
        ≤ ∑ l : Fin (N + 1), absoluteLogHeight ((P r l) ^ (e.1 l)) := hprod
      _ ≤ ∑ l : Fin (N + 1), (e.1 l : ℝ) * H_P := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [absoluteLogHeight_pow]
          exact mul_le_mul_of_nonneg_left (hP_ht r l) (Nat.cast_nonneg _)
      _ = (∑ l : Fin (N + 1), (e.1 l : ℝ)) * H_P := (Finset.sum_mul _ _ _).symm
      _ = (d : ℝ) * H_P := by rw [hsum_deg]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, sub_self, absoluteLogHeight_zero]
      positivity
    · simp only [↓reduceIte, hik, sub_zero]
      have hm := absoluteLogHeight_mul_le (R_pts r k) (∏ l : Fin (N + 1), (P r l) ^ (e.1 l))
      have hR := hR_ht r k
      linarith only [hm, hR, hmon]
  · by_cases hik : i = k
    · subst hik
      simp only [hij, ↓reduceIte, zero_sub, absoluteLogHeight_neg]
      have hm := absoluteLogHeight_mul_le (R_pts r j) (∏ l : Fin (N + 1), (P r l) ^ (e.1 l))
      have hR := hR_ht r j
      linarith only [hm, hR, hmon]
    · simp only [hij, ↓reduceIte, hik, sub_self, absoluteLogHeight_zero]
      positivity

private lemma exists_nat_power_form_ne_zero {L : Type*} [Field L] [CharZero L]
    {N n : ℕ} (O : Finset (Fin n)) (V : Fin n → Fin (N + 1) → L)
    (hV : ∀ r ∈ O, V r ≠ 0) :
    ∃ t₀ : ℕ, ∀ r ∈ O, (∑ j : Fin (N + 1), ((t₀ : L) ^ (j : ℕ)) * V r j) ≠ 0 := by
  let p_of (r : Fin n) : Polynomial L :=
    ∑ j : Fin (N + 1), Polynomial.C (V r j) * Polynomial.X ^ (j : ℕ)
  have hp_eval : ∀ (r : Fin n) (x : L),
      (p_of r).eval x = ∑ j : Fin (N + 1), (x ^ (j : ℕ)) * V r j := by
    intro r x
    dsimp only [p_of]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hp_ne : ∀ r ∈ O, p_of r ≠ 0 := by
    intro r hr h0
    apply hV r hr
    ext j
    have hcj := congrArg (fun q : Polynomial L => q.coeff (j : ℕ)) h0
    simp only [p_of, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcj
    have hite : ∀ k : Fin (N + 1),
        (if (j : ℕ) = (k : ℕ) then V r k else 0) = if k = j then V r k else 0 := by
      intro k
      by_cases h : k = j
      · subst h; simp
      · have hval : (j : ℕ) ≠ (k : ℕ) := fun hv => h (Fin.ext hv.symm)
        simp [h, hval]
    simp_rw [hite] at hcj
    simpa using hcj
  have hp_deg : ∀ r : Fin n, (p_of r).natDegree ≤ N := by
    intro r
    dsimp only [p_of]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (V r j) (j : ℕ)).trans (Nat.lt_succ_iff.mp j.isLt)
  let P_prod : Polynomial L := ∏ r ∈ O, p_of r
  have hP_ne : P_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr hp_ne
  have hP_deg : P_prod.natDegree ≤ O.card * N := by
    refine (Polynomial.natDegree_prod_le O p_of).trans ?_
    calc
      ∑ r ∈ O, (p_of r).natDegree ≤ ∑ _r ∈ O, N := Finset.sum_le_sum fun r _ => hp_deg r
      _ = O.card * N := by simp
  have hex : ∃ t₀ ∈ Finset.range (O.card * N + 1), P_prod.eval (t₀ : L) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range (O.card * N + 1)).image (fun k : ℕ => (k : L)) ⊆
        P_prod.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      exact hall k hk
    have hcard_img :
        ((Finset.range (O.card * N + 1)).image (fun k : ℕ => (k : L))).card = O.card * N + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hcard_roots : P_prod.roots.toFinset.card ≤ P_prod.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P_prod)
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨t₀, _, ht₀⟩ := hex
  refine ⟨t₀, fun r hr h0 => ht₀ ?_⟩
  dsimp only [P_prod]
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hr (by rw [hp_eval, h0])

/-- $\mathrm{PGL}_{N+1}(K)$-conjugacy equivalence of degree-`d` homogeneous endomorphisms. -/
def HomogEndo.PGLConjEquiv {K : Type*} [Field K] {N d : ℕ}
    (F₁ F₂ : HomogEndo K N d) : Prop :=
  ∃ (A : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (hA : IsUnit A.det),
    HomogEndo.ProjEquiv (F₁.conj A hA) F₂

set_option maxHeartbeats 1200000 in
/-- **Higher-Dimensional Effective Dynamical Shafarevich on $\mathbb{P}^N_K$ (Coprime Case)**:
Let $N \ge 1$, $d \ge 2$, $n \ge N + 2$, $d_{\max} \ge 0$, and $\varepsilon > 0$. There exists an
explicit positive constant $C_{\mathrm{dyn}}(N, d, n, d_{\max}, \varepsilon) > 0$, independent of
the class number and regulator, such that for every algebraic number field $K$ of degree
$[K : \mathbb{Q}] \le d_{\max}$, every finite set of finite places $S$ of $K$, every finite Galois
extension $E / K$, every nonzero degree-$d$ homogeneous endomorphism $F$ of $\mathbb{P}^N_K$, and
every Galois-invariant configuration $Q : \mathrm{Fin}\, n \to \mathrm{Fin}(N + 1) \to E$ in
general linear position with linear good reduction outside $S$ and source/target maps
$\mathrm{src}, \mathrm{tgt} : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$ (encoding $f(Y) \subseteq X$
for $Y = \{Q_{\mathrm{src}(r)}\} \subseteq X = \{Q_0, \dots, Q_{n-1}\}$, without requiring
forward-invariance $f(X) \subseteq X$) such that:
1. $F(Q_{\mathrm{src}(r)}) \sim Q_{\mathrm{tgt}(r)}$ for all $r : \mathrm{Fin}\, m$,
2. the collinearity system $F(Q_{\mathrm{src}(r)}) \sim Q_{\mathrm{tgt}(r)}$ has corank $1$
   (which holds automatically under JKLM's degree-$2d$ hypersurface non-containment by
   `jklm_hypersurface_noncontainment_corank_one`), and
3. either $\gcd(d - 1, N + 1) = 1$ or $Q$ admits a Galois-stable sub-configuration $O$ with
   $\gcd(|O|, N + 1) = 1$ (trivializing the Brauer 2-cocycle obstruction in
   $H^2(\mathrm{Gal}(L/K), L^\times)[N + 1]$),

there exist an invertible matrix $A_K \in \mathrm{GL}_{N+1}(K)$ and a nonzero
$\mathcal{O}_K$-integral homogeneous model $F_{\mathrm{int}}$ of $\mathbb{P}^N_K$ projectively
equivalent to $A_K^{-1} \circ F \circ A_K$ whose coefficients all satisfy
$$h(F_{\mathrm{int}, p}) \le C_{\mathrm{dyn}} \cdot |\mathrm{discr}(K)|^{n! + \varepsilon}
  \cdot \left(\prod_{v \in S} N(v)\right)^{n! - 1 + \varepsilon}.$$ -/
theorem higher_dim_effective_dynamical_shafarevich
    {N d n : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hn : N + 2 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_dyn : ℝ, 0 < C_dyn ∧
      ∀ {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
        [Algebra K E] [IsGalois K E],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (F : HomogEndo K N d)
          (_hF_ne : F.coeffVec ≠ 0)
          (Q : Fin n → Fin (N + 1) → E)
          {m : ℕ} (src tgt : Fin m → Fin n)
          (hQ_glp : FamilyInGeneralLinearPosition Q)
          (hQ_gal : IsGaloisInvariantProjectiveFamily K Q)
          (_hQ_good : HasLinearGoodReductionOutside K S Q)
          (_hF_map : ∀ r : Fin m,
            ProjEquiv ((F.map (algebraMap K E)).eval (Q (src r))) (Q (tgt r)))
          (_hF_corank : ∀ w : Fin (N + 1) × MonomIdx N d → E,
            collinMatrix (fun r => Q (src r)) (fun r => Q (tgt r)) *ᵥ w = 0 →
              ∃ c : E, w = c • (F.map (algebraMap K E)).coeffVec)
          (_h_bezout : Nat.Coprime (d - 1) (N + 1) ∨
            ∃ O : Finset (Fin n),
              (∀ σ_E : Gal(E/K), ∀ r ∈ O,
                galPermHom hN (by omega) hQ_glp hQ_gal σ_E r ∈ O) ∧
              Nat.Coprime O.card (N + 1)),
          ∃ (A_K : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (hAK : IsUnit A_K.det)
            (F_int : HomogEndo K N d),
            F_int.coeffVec ≠ 0 ∧
            HomogEndo.ProjEquiv (F.conj A_K hAK) F_int ∧
            (∀ p : Fin (N + 1) × MonomIdx N d, ∀ v : FinitePlace K,
              v (F_int.coeffVec p) ≤ 1) ∧
            (∀ p : Fin (N + 1) × MonomIdx N d,
              absoluteLogHeight (F_int.coeffVec p) ≤
                C_dyn * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((n.factorial - 1 : ℕ) : ℝ) + ε)) := by
  obtain ⟨C_frame, hC_frame_pos, hframe⟩ :=
    exists_galois_field_of_definition_and_normalized_frame_bound hN hn d_max hε
  -- Explicit upper constants depending only on `(N, d, n, d_max, ε)`
  let nL_max : ℕ := n.factorial * max d_max 1
  have hnL_max_pos : 1 ≤ nL_max :=
    Nat.mul_pos (Nat.factorial_pos n) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  let M_dim : ℕ := (N + 1) * (d + 1) ^ (N + 1)
  let K_bez : ℝ :=
    1 + ∑ k ∈ Finset.range (max d n + 1),
      (((Nat.gcdA k (N + 1)).natAbs : ℝ) + ((Nat.gcdB k (N + 1)).natAbs : ℝ))
  have hK_bez_pos : 0 < K_bez := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (max d n + 1),
        (((Nat.gcdA k (N + 1)).natAbs : ℝ) + ((Nat.gcdB k (N + 1)).natAbs : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    dsimp only [K_bez]; linarith
  let A_M : ℝ := ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) + 1
  let B_M : ℝ := Real.log ((N + 1).factorial : ℝ)
  let A_G : ℝ := ((M_dim.factorial : ℝ) * (M_dim : ℝ)) * ((d : ℝ) + 1)
  let B_G : ℝ := Real.log (M_dim.factorial : ℝ)
  let K_conj1 : ℝ := ((N : ℝ) + 1) * ((d : ℝ) + 1) ^ (N + 1)
  let K_conjB : ℝ :=
    2 * ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) + (2 * ((N : ℝ) + 1)) ^ d
  let K_conj0 : ℝ :=
    K_conj1 * (2 * Real.log ((N + 1).factorial : ℝ) +
      (2 * ((N : ℝ) + 1)) ^ d * Real.log ((N : ℝ) + 1)) +
    ((N : ℝ) + 1) * Real.log (((d : ℝ) + 1) ^ (N + 1)) + Real.log ((N : ℝ) + 1)
  -- Uniform linear envelopes `H_M ≤ C_M * X`, `H_G0 ≤ C_G * X`, `H_β ≤ C_β * X`, `H_B ≤ C_B * X`,
  -- where `X = D_K ^ (n! + ε) * N_S ^ (n! - 1 + ε) ≥ 1`.
  let C_HP : ℝ := C_frame
  let C_M : ℝ := A_M * C_HP + B_M
  let C_G : ℝ := A_G * C_HP + B_G
  let C_β1 : ℝ := K_conj1 * (C_G + K_conjB * C_M) + K_conj0 + 2 * (nL_max : ℝ) * C_G
  let C_β2 : ℝ :=
    (n : ℝ) * (Real.log ((N : ℝ) + 1) + ((N : ℝ) + 1) * (C_M + 2 * (nL_max : ℝ) * C_HP) + C_HP)
  let C_β : ℝ := C_β1 + C_β2
  let C_Hc : ℝ :=
    K_bez * C_β + K_bez * (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * C_M + B_M) + C_M
  let P_serre_log : ℝ :=
    Real.log (4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max + 4) +
    ((n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) +
      (n.factorial : ℝ) + (n.factorial : ℝ))
  let C_B : ℝ :=
    (nL_max : ℝ) ^ 3 * P_serre_log + (nL_max : ℝ) * C_Hc +
    (nL_max : ℝ) ^ 2 * Real.log ((N : ℝ) + 2) +
    ((nL_max : ℝ) + 1) * Real.log (nL_max : ℝ) + 2
  let C_Hconj : ℝ := K_conj1 * (C_G + K_conjB * C_B) + K_conj0
  let C_dyn : ℝ := Real.log 3 + 1 + 8 * (M_dim : ℝ) * (nL_max : ℝ) * C_Hconj + 1
  have hBM_nn : 0 ≤ B_M := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (N + 1))
  have hBG_nn : 0 ≤ B_G := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos M_dim)
  have hKconj0_nn : 0 ≤ K_conj0 := by
    dsimp only [K_conj0, K_conj1]
    have h1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (((d : ℝ) + 1) ^ (N + 1)) :=
      Real.log_nonneg (one_le_pow₀ (by linarith))
    positivity
  have hCM_nn : 0 ≤ C_M := by dsimp only [C_M, A_M, C_HP]; positivity
  have hCG_nn : 0 ≤ C_G := by dsimp only [C_G, A_G, C_HP]; positivity
  have hCβ1_nn : 0 ≤ C_β1 := by dsimp only [C_β1, K_conj1, K_conjB]; positivity
  have hCβ2_nn : 0 ≤ C_β2 := by
    dsimp only [C_β2, C_HP]
    have h1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    positivity
  have hCβ_nn : 0 ≤ C_β := add_nonneg hCβ1_nn hCβ2_nn
  have hCHc_nn : 0 ≤ C_Hc := by dsimp only [C_Hc]; positivity
  have hPserre_nn : 0 ≤ P_serre_log := by
    dsimp only [P_serre_log]
    have h1 : 0 ≤ Real.log (4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max + 4) :=
      Real.log_nonneg (by
        have h0 : 0 ≤ 4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max := by positivity
        linarith)
    have h2 : 0 ≤ Real.log (n.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    positivity
  have hCB_nn : 0 ≤ C_B := by
    dsimp only [C_B]
    have h1 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (nL_max : ℝ) := Real.log_nonneg (by exact_mod_cast hnL_max_pos)
    positivity
  have hCHconj_nn : 0 ≤ C_Hconj := by dsimp only [C_Hconj, K_conj1, K_conjB]; positivity
  have hCdyn_pos : 0 < C_dyn := by
    dsimp only [C_dyn]
    have h1 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C_dyn, hCdyn_pos, ?_⟩
  intro K E _ _ _ _ _ _ hdeg_K S F hF_ne Q m src tgt hQ_glp hQ_gal hQ_good hF_map hF_corank h_bezout
  have hn1 : N + 1 ≤ n := by omega
  have hd1 : 1 ≤ d := by omega
  let φ_perm := galPermHom hN hn1 hQ_glp hQ_gal
  let H : Subgroup Gal(E/K) := φ_perm.ker
  let L := IntermediateField.fixedField H
  let _ : IsGalois K L := IsGalois.of_fixedField_normal_subgroup H
  obtain ⟨hdeg_KL, hdiscr_L, Ψ, P_norm, hΨ_unit, hP_glp, hP_frame, hP_proj_E, hP_galL, hP_ht⟩ :=
    hframe hdeg_K S Q hQ_glp hQ_gal hQ_good
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : 1 ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hcast : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hcast
  have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
  let X_bnd : ℝ :=
    D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hX_ge1 : 1 ≤ X_bnd :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  have hX_pos : 0 < X_bnd := zero_lt_one.trans_le hX_ge1
  have hnL_le : Module.finrank ℚ L ≤ nL_max := by
    rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul hdeg_KL (hdeg_K.trans (le_max_left _ _))
  have hnL_cast_le : (Module.finrank ℚ L : ℝ) ≤ (nL_max : ℝ) := by exact_mod_cast hnL_le
  -- Step 1: Construct `M σ = frameMatrix P_norm (...)` and `α σ` with `M σ = α σ • (Ψ⁻¹ * σ(Ψ))`
  let f₀ : Fin (N + 2) ↪ Fin n := Fin.castLEEmb hn
  let σ_E_of (σ : Gal(L/K)) : Gal(E/K) := (hP_galL σ).choose
  let ρ (σ : Gal(L/K)) : Equiv.Perm (Fin n) := φ_perm (σ_E_of σ)
  have hρ_proj : ∀ (σ : Gal(L/K)) (r : Fin n),
      ProjEquiv (fun j => σ ((Ψ *ᵥ P_norm r) j)) (Ψ *ᵥ P_norm (ρ σ r)) :=
    fun σ r => (hP_galL σ).choose_spec.2 r
  let M (σ : Gal(L/K)) : Matrix (Fin (N + 1)) (Fin (N + 1)) L :=
    frameMatrix P_norm (f₀.trans (ρ σ).toEmbedding)
  let C_raw (σ : Gal(L/K)) : Matrix (Fin (N + 1)) (Fin (N + 1)) L :=
    Ψ⁻¹ * σ.toRingHom.mapMatrix Ψ
  have hΨ_inv_unit : IsUnit (Ψ⁻¹).det := by
    have hmul : (Ψ⁻¹ * Ψ).det = 1 := by rw [Matrix.nonsing_inv_mul _ hΨ_unit, Matrix.det_one]
    rw [Matrix.det_mul] at hmul
    exact IsUnit.of_mul_eq_one _ hmul
  have hCraw_unit : ∀ σ : Gal(L/K), IsUnit (C_raw σ).det := by
    intro σ
    dsimp only [C_raw]
    rw [Matrix.det_mul, ← RingHom.map_det]
    exact hΨ_inv_unit.mul (hΨ_unit.map σ.toRingHom)
  have hα_exists : ∀ σ : Gal(L/K), ∃ u : Lˣ, M σ = u.1 • C_raw σ := by
    intro σ
    have hM_std : ∀ k : Fin (N + 2),
        ProjEquiv (M σ *ᵥ standardFrameVec L N k) (P_norm (ρ σ (f₀ k))) :=
      fun k => (projEquiv_frameMatrix_mulVec_standardFrameVec hP_glp
        (f₀.trans (ρ σ).toEmbedding) k).symm
    have hCraw_std : ∀ k : Fin (N + 2),
        ProjEquiv (C_raw σ *ᵥ standardFrameVec L N k) (P_norm (ρ σ (f₀ k))) := by
      intro k
      have hfix_std : (fun j => σ (standardFrameVec L N k j)) = standardFrameVec L N k := by
        ext j
        unfold standardFrameVec
        split_ifs with h1
        · by_cases h2 : j = ⟨k.1, h1⟩ <;> simp [h2]
        · simp
      have hmul_σ :
          (σ.toRingHom.mapMatrix Ψ) *ᵥ standardFrameVec L N k =
            fun j => σ ((Ψ *ᵥ P_norm (f₀ k)) j) := by
        have hstd_eq : standardFrameVec L N k = fun l => σ (P_norm (f₀ k) l) := by
          rw [hP_frame k]; exact hfix_std.symm
        rw [hstd_eq]
        ext j
        simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
      have h1 : C_raw σ *ᵥ standardFrameVec L N k =
          Ψ⁻¹ *ᵥ (fun j => σ ((Ψ *ᵥ P_norm (f₀ k)) j)) := by
        dsimp only [C_raw]
        rw [← Matrix.mulVec_mulVec, hmul_σ]
      rw [h1]
      have h2 := ProjEquiv.mulVec Ψ⁻¹ (hρ_proj σ (f₀ k))
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨ_unit, Matrix.one_mulVec] at h2
    have hboth : ∀ k : Fin (N + 2),
        ProjEquiv (C_raw σ *ᵥ standardFrameVec L N k) (M σ *ᵥ standardFrameVec L N k) :=
      fun k => (hCraw_std k).trans (hM_std k).symm
    obtain ⟨u, hu⟩ := eq_smul_of_mulVec_standardFrameVec_projEquiv (hCraw_unit σ) hboth
    exact ⟨u, hu⟩
  let α (σ : Gal(L/K)) : L := (hα_exists σ).choose.1
  have hα_ne : ∀ σ : Gal(L/K), α σ ≠ 0 := fun σ => (hα_exists σ).choose.ne_zero
  have hM_eq : ∀ σ : Gal(L/K), M σ = (α σ) • (Ψ⁻¹ * σ.toRingHom.mapMatrix Ψ) :=
    fun σ => (hα_exists σ).choose_spec
  let H_P : ℝ := C_frame * X_bnd
  have hHP_nn : 0 ≤ H_P := by dsimp only [H_P]; positivity
  have hP_ht' : ∀ r i, absoluteLogHeight (P_norm r i) ≤ H_P := by
    intro r i; simpa [H_P, X_bnd, D_K, N_S, mul_assoc] using hP_ht r i
  let H_M : ℝ := A_M * H_P + B_M
  have hHM_nn : 0 ≤ H_M := by dsimp only [H_M, A_M]; positivity
  have hM_ht : ∀ σ i j, absoluteLogHeight (M σ i j) ≤ H_M :=
    fun σ => absoluteLogHeight_frameMatrix_le P_norm _ hHP_nn hP_ht'
  have hHM_le : H_M ≤ C_M * X_bnd := by
    have hBM_X : B_M ≤ B_M * X_bnd := le_mul_of_one_le_right hBM_nn hX_ge1
    dsimp only [H_M, C_M, H_P, C_HP]
    linarith only [hBM_X]
  -- Step 2: Reconstruct Cramer representative `G₀ = G.smul μ` of `G = (F.map (K → L)).conj Ψ`
  let F_L : HomogEndo L N d := F.map (algebraMap K L)
  let G : HomogEndo L N d := F_L.conj Ψ hΨ_unit
  have hG_ne : G.coeffVec ≠ 0 := by
    intro h0
    have hG_z : G = HomogEndo.ofCoeffVec 0 := by
      rw [← G.ofCoeffVec_coeffVec, h0]
    have hFL_eq : G.conj Ψ⁻¹ hΨ_inv_unit = F_L := by
      dsimp only [G]
      rw [HomogEndo.conj_conj]
      have h1 : Ψ * Ψ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hΨ_unit
      have hconj1 : ∀ H_e : HomogEndo L N d,
          H_e.conj (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) L) (by simp) = H_e := by
        intro H_e
        apply HomogEndo.ext; intro i
        dsimp only [HomogEndo.conj]
        have hlin1 :
            (fun k : Fin (N + 1) =>
              ∑ l : Fin (N + 1),
                MvPolynomial.C ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) L) k l) *
                  MvPolynomial.X l) = MvPolynomial.X := by
          ext k
          simp [Matrix.one_apply]
        have hinv1 : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) L)⁻¹ = 1 := by simp
        simp_rw [hinv1, hlin1, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply,
          apply_ite MvPolynomial.C, MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
        simp
      have hcongr :
          F_L.conj (Ψ * Ψ⁻¹) (by rw [Matrix.det_mul]; exact hΨ_unit.mul hΨ_inv_unit) =
            F_L.conj 1 (by simp) := by
        congr 1
      rw [hcongr, hconj1]
    have hG_coords0 : ∀ j, G.coords j = 0 := by
      intro j; rw [hG_z]; simp [HomogEndo.ofCoeffVec]
    have hFL_coords0 : ∀ i, F_L.coords i = 0 := by
      intro i; rw [← hFL_eq]; simp [HomogEndo.conj, hG_coords0]
    apply hF_ne
    ext ⟨i, e⟩
    have h1 : F_L.coeffVec (i, e) = 0 := by
      dsimp only [HomogEndo.coeffVec]; rw [hFL_coords0 i]; simp
    rw [HomogEndo.coeffVec_map] at h1
    exact (algebraMap K L).injective (h1.trans (map_zero _).symm)
  -- Compatibility `IsScalarTower K L E` since `L = fixedField H ⊆ E`
  have hcomp_KLE : (algebraMap L E).comp (algebraMap K L) = algebraMap K E := by
    ext x; rfl
  have hG_eval_proj : ∀ r : Fin m, ProjEquiv (G.eval (P_norm (src r))) (P_norm (tgt r)) := by
    intro r
    -- Check projective equivalence in `E` via `algebraMap L E`, then descend to `L`
    have hΨE_unit : IsUnit ((algebraMap L E).mapMatrix Ψ).det := by
      rw [← RingHom.map_det]; exact hΨ_unit.map (algebraMap L E)
    have hG_mapE :
        G.map (algebraMap L E) =
          (F.map (algebraMap K E)).conj ((algebraMap L E).mapMatrix Ψ) hΨE_unit := by
      dsimp only [G, F_L]
      rw [HomogEndo.map_conj, HomogEndo.map_map, hcomp_KLE]
    rcases hP_proj_E (src r) with ⟨cr, hcr⟩
    rcases hP_proj_E (tgt r) with ⟨cπ, hcπ⟩
    have hFE_eval :
        ProjEquiv
          ((F.map (algebraMap K E)).eval (fun j => algebraMap L E ((Ψ *ᵥ P_norm (src r)) j)))
          (fun j => algebraMap L E ((Ψ *ᵥ P_norm (tgt r)) j)) := by
      rw [hcr, HomogEndo.eval_smul_vec]
      have hu_d : IsUnit (cr.1 ^ d) := IsUnit.pow d cr.isUnit
      have h1 :
          ProjEquiv ((F.map (algebraMap K E)).eval (Q (src r)))
            ((cr.1 ^ d) • (F.map (algebraMap K E)).eval (Q (src r))) :=
        ⟨hu_d.unit, rfl⟩
      exact h1.symm.trans ((hF_map r).trans ⟨cπ, hcπ⟩)
    have hmul_map :
        ((algebraMap L E).mapMatrix Ψ) *ᵥ (fun j => algebraMap L E (P_norm (src r) j)) =
          fun j => algebraMap L E ((Ψ *ᵥ P_norm (src r)) j) := by
      ext j; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hmul_map_π :
        ((algebraMap L E).mapMatrix Ψ) *ᵥ (fun j => algebraMap L E (P_norm (tgt r) j)) =
          fun j => algebraMap L E ((Ψ *ᵥ P_norm (tgt r)) j) := by
      ext j; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hE_proj :
        ProjEquiv (fun j => algebraMap L E (G.eval (P_norm (src r)) j))
          (fun j => algebraMap L E (P_norm (tgt r) j)) := by
      rw [← HomogEndo.eval_map, hG_mapE, HomogEndo.eval_conj, hmul_map]
      have h2 := ProjEquiv.mulVec ((algebraMap L E).mapMatrix Ψ)⁻¹ hFE_eval
      rw [← hmul_map_π, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨE_unit,
        Matrix.one_mulVec] at h2
      exact h2
    rcases hE_proj with ⟨cE, hcE⟩
    have hPπ_ne : P_norm (tgt r) ≠ 0 := ne_zero_of_generalLinearPosition hn1 hP_glp (tgt r)
    have hex_j : ∃ j₀ : Fin (N + 1), P_norm (tgt r) j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hPπ_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hGe_ne : G.eval (P_norm (src r)) j₀ ≠ 0 := by
      intro h0
      have hj := congrFun hcE j₀
      simp only [Pi.smul_apply, smul_eq_mul, h0, map_zero, mul_zero] at hj
      exact hj₀ ((algebraMap L E).injective (hj.trans (map_zero _).symm))
    let cL : L := P_norm (tgt r) j₀ / G.eval (P_norm (src r)) j₀
    have hcL_map : algebraMap L E cL = cE.1 := by
      dsimp only [cL]; rw [map_div₀]
      have hj := congrFun hcE j₀
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      have hm_ne : algebraMap L E (G.eval (P_norm (src r)) j₀) ≠ 0 :=
        (map_ne_zero (algebraMap L E)).mpr hGe_ne
      rw [hj, mul_div_cancel_right₀ _ hm_ne]
    have hcL_ne : cL ≠ 0 := by
      intro h0
      have hm : algebraMap L E cL = 0 := by rw [h0, map_zero]
      rw [hcL_map] at hm
      exact cE.ne_zero hm
    refine ⟨Units.mk0 cL hcL_ne, ?_⟩
    funext j
    apply (algebraMap L E).injective
    have hj := congrFun hcE j
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Units.val_mk0, hcL_map] at hj ⊢
    exact hj
  have hG_ker :
      collinMatrix (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) *ᵥ G.coeffVec = 0 :=
    collinMatrix_mulVec_coeffVec
      (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) G hG_eval_proj
  have hG_corank : ∀ w : Fin (N + 1) × MonomIdx N d → L,
      collinMatrix (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) *ᵥ w = 0 →
        ∃ c : L, w = c • G.coeffVec := by
    intro w hw
    let Hw : HomogEndo L N d := HomogEndo.ofCoeffVec w
    -- From `collinMatrix *ᵥ w = 0`, `Hw.eval (P_norm (src r))` is parallel to `P_norm (tgt r)`
    have hHw_par : ∀ r : Fin m, ∃ t : L, Hw.eval (P_norm (src r)) = t • P_norm (tgt r) := by
      intro r
      have hPπ_ne : P_norm (tgt r) ≠ 0 := ne_zero_of_generalLinearPosition hn1 hP_glp (tgt r)
      have hex_k : ∃ k₀ : Fin (N + 1), P_norm (tgt r) k₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hPπ_ne (funext hall)
      obtain ⟨k₀, hk₀⟩ := hex_k
      refine ⟨Hw.eval (P_norm (src r)) k₀ / P_norm (tgt r) k₀, ?_⟩
      funext j
      have hrow := congrFun hw (r, j, k₀)
      have heval_w : ∀ a : Fin (N + 1),
          ∑ e : MonomIdx N d, w (a, e) * (∏ l : Fin (N + 1), (P_norm (src r) l) ^ (e.1 l)) =
            Hw.eval (P_norm (src r)) a := by
        intro a
        have hw_eq : w = Hw.coeffVec := (HomogEndo.coeffVec_ofCoeffVec w).symm
        rw [hw_eq]
        dsimp only [HomogEndo.eval]
        conv_rhs => rw [Hw.coords_eq_sum_coeffVec a]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      simp only [Matrix.mulVec, dotProduct, collinMatrix, Matrix.of_apply, Pi.zero_apply,
        Fintype.sum_prod_type] at hrow
      simp_rw [sub_mul, Finset.sum_sub_distrib] at hrow
      have haux : ∀ (a b : Fin (N + 1)),
          (∑ x : Fin (N + 1), ∑ y : MonomIdx N d,
            (if x = a then P_norm (tgt r) b * ∏ l, P_norm (src r) l ^ y.1 l else 0) * w (x, y)) =
            P_norm (tgt r) b * Hw.eval (P_norm (src r)) a := by
        intro a b
        have hite : ∀ x : Fin (N + 1),
            (∑ y : MonomIdx N d,
              (if x = a then P_norm (tgt r) b * ∏ l, P_norm (src r) l ^ y.1 l else 0) * w (x, y)) =
              if x = a then
                ∑ y : MonomIdx N d, (P_norm (tgt r) b * ∏ l, P_norm (src r) l ^ y.1 l) * w (a, y)
              else 0 := by
          intro x; by_cases hx : x = a <;> simp [hx]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ a]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hmul :
            (∑ y : MonomIdx N d, (P_norm (tgt r) b * ∏ l, P_norm (src r) l ^ y.1 l) * w (a, y)) =
              P_norm (tgt r) b * ∑ y : MonomIdx N d, w (a, y) * ∏ l, P_norm (src r) l ^ y.1 l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [hmul, heval_w a]
      rw [haux j k₀, haux k₀ j] at hrow
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hk₀]
      linear_combination hrow
    -- Conjugate `Hw` by `Ψ⁻¹` and map to `E`: it lies in `ker (collinMatrix (Q ∘ src) (Q ∘ tgt))`
    let HE : HomogEndo E N d := (Hw.conj Ψ⁻¹ hΨ_inv_unit).map (algebraMap L E)
    have hHE_par : ∀ r : Fin m, ∃ s : E, HE.eval (Q (src r)) = s • Q (tgt r) := by
      intro r
      rcases hP_proj_E (src r) with ⟨cr, hcr⟩
      rcases hP_proj_E (tgt r) with ⟨cπ, hcπ⟩
      obtain ⟨tr, htr⟩ := hHw_par r
      have hQr : Q (src r) = cr⁻¹.1 • (fun j => algebraMap L E ((Ψ *ᵥ P_norm (src r)) j)) := by
        ext j; have hj := congrFun hcr j
        simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [hj, ← mul_assoc, Units.inv_mul, one_mul]
      have hΨ_inv_inv : (Ψ⁻¹)⁻¹ = Ψ := by
        have hu : IsUnit Ψ⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr hΨ_inv_unit
        apply hu.mul_left_cancel
        rw [Matrix.mul_nonsing_inv _ hΨ_inv_unit, Matrix.nonsing_inv_mul _ hΨ_unit]
      have hHE_eval :
          HE.eval (fun j => algebraMap L E ((Ψ *ᵥ P_norm (src r)) j)) =
            (algebraMap L E tr * cπ.1) • Q (tgt r) := by
        dsimp only [HE]
        rw [HomogEndo.eval_map, HomogEndo.eval_conj, hΨ_inv_inv, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hΨ_unit, Matrix.one_mulVec, htr, Matrix.mulVec_smul]
        ext j
        have hj := congrFun hcπ j
        simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hj ⊢
        rw [hj]
        ring
      refine ⟨(cr⁻¹.1 ^ d) * (algebraMap L E tr * cπ.1), ?_⟩
      rw [hQr, HomogEndo.eval_smul_vec, hHE_eval, smul_smul]
    have hHE_ker : collinMatrix (fun r => Q (src r)) (fun r => Q (tgt r)) *ᵥ HE.coeffVec = 0 := by
      ext ⟨r, j, k⟩
      obtain ⟨sr, hsr⟩ := hHE_par r
      have hHEj : HE.eval (Q (src r)) j = sr * Q (tgt r) j := congrFun hsr j
      have hHEk : HE.eval (Q (src r)) k = sr * Q (tgt r) k := congrFun hsr k
      have heval : ∀ a : Fin (N + 1),
          ∑ e : MonomIdx N d, HE.coeffVec (a, e) * (∏ l : Fin (N + 1), (Q (src r) l) ^ (e.1 l)) =
            HE.eval (Q (src r)) a := by
        intro a
        dsimp only [HomogEndo.eval]
        conv_rhs => rw [HE.coords_eq_sum_coeffVec a]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      simp only [Matrix.mulVec, dotProduct, collinMatrix, Matrix.of_apply, Pi.zero_apply,
        Fintype.sum_prod_type]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have haux : ∀ (a b : Fin (N + 1)),
          (∑ x : Fin (N + 1), ∑ y : MonomIdx N d,
            (if x = a then Q (tgt r) b * ∏ l, Q (src r) l ^ y.1 l else 0) * HE.coeffVec (x, y)) =
            Q (tgt r) b * HE.eval (Q (src r)) a := by
        intro a b
        have hite : ∀ x : Fin (N + 1),
            (∑ y : MonomIdx N d,
              (if x = a then Q (tgt r) b * ∏ l, Q (src r) l ^ y.1 l else 0) * HE.coeffVec (x, y)) =
              if x = a then
                ∑ y : MonomIdx N d, (Q (tgt r) b * ∏ l, Q (src r) l ^ y.1 l) * HE.coeffVec (a, y)
              else 0 := by
          intro x; by_cases hx : x = a <;> simp [hx]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ a]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hmul :
            (∑ y : MonomIdx N d, (Q (tgt r) b * ∏ l, Q (src r) l ^ y.1 l) * HE.coeffVec (a, y)) =
              Q (tgt r) b * ∑ y : MonomIdx N d, HE.coeffVec (a, y) * ∏ l, Q (src r) l ^ y.1 l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [hmul, heval a]
      rw [haux j k, haux k j, hHEj, hHEk]
      ring
    obtain ⟨cE, hcE⟩ := hF_corank HE.coeffVec hHE_ker
    have hHE_eq : HE = (F.map (algebraMap K E)).smul cE := by
      rw [← HE.ofCoeffVec_coeffVec, hcE, HomogEndo.ofCoeffVec_smul,
        HomogEndo.ofCoeffVec_coeffVec]
    have hΨE_unit : IsUnit ((algebraMap L E).mapMatrix Ψ).det := by
      rw [← RingHom.map_det]; exact hΨ_unit.map (algebraMap L E)
    have hconj_back :
        HE.conj ((algebraMap L E).mapMatrix Ψ) hΨE_unit = Hw.map (algebraMap L E) := by
      dsimp only [HE]
      have hΨ_invE_unit : IsUnit ((algebraMap L E).mapMatrix Ψ⁻¹).det := by
        rw [← RingHom.map_det]; exact hΨ_inv_unit.map (algebraMap L E)
      rw [HomogEndo.map_conj, HomogEndo.conj_conj]
      have hprod1 : ((algebraMap L E).mapMatrix Ψ⁻¹) * ((algebraMap L E).mapMatrix Ψ) = 1 := by
        rw [← map_mul, Matrix.nonsing_inv_mul _ hΨ_unit, map_one]
      have hconj1 : ∀ H_e : HomogEndo E N d,
          H_e.conj (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E) (by simp) = H_e := by
        intro H_e
        apply HomogEndo.ext; intro i
        dsimp only [HomogEndo.conj]
        have hlin1 :
            (fun k : Fin (N + 1) =>
              ∑ l : Fin (N + 1),
                MvPolynomial.C ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E) k l) *
                  MvPolynomial.X l) = MvPolynomial.X := by
          ext k; simp [Matrix.one_apply]
        have hinv1 : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E)⁻¹ = 1 := by simp
        simp_rw [hinv1, hlin1, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply,
          apply_ite MvPolynomial.C, MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
        simp
      have hcongr :
          (Hw.map (algebraMap L E)).conj
            (((algebraMap L E).mapMatrix Ψ⁻¹) * ((algebraMap L E).mapMatrix Ψ))
            (by rw [Matrix.det_mul]; exact hΨ_invE_unit.mul hΨE_unit) =
          (Hw.map (algebraMap L E)).conj 1 (by simp) := by
        congr 1
      rw [hcongr, hconj1]
    have hG_mapE :
        G.map (algebraMap L E) =
          (F.map (algebraMap K E)).conj ((algebraMap L E).mapMatrix Ψ) hΨE_unit := by
      dsimp only [G, F_L]
      rw [HomogEndo.map_conj, HomogEndo.map_map, hcomp_KLE]
    have hHw_mapE : Hw.map (algebraMap L E) = (G.map (algebraMap L E)).smul cE := by
      rw [← hconj_back, hHE_eq, HomogEndo.smul_conj, ← hG_mapE]
    have hex_p0 : ∃ p₀, G.coeffVec p₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hG_ne (funext hall)
    obtain ⟨p₀, hp₀⟩ := hex_p0
    let cL : L := w p₀ / G.coeffVec p₀
    have hw_Hw : w = Hw.coeffVec := (HomogEndo.coeffVec_ofCoeffVec w).symm
    have hcL_map : algebraMap L E cL = cE := by
      dsimp only [cL]; rw [map_div₀]
      have hp := congrFun (congrArg HomogEndo.coeffVec hHw_mapE) p₀
      simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
        smul_eq_mul, ← hw_Hw] at hp
      have hm_ne : algebraMap L E (G.coeffVec p₀) ≠ 0 :=
        (map_ne_zero (algebraMap L E)).mpr hp₀
      rw [hp, mul_div_cancel_right₀ _ hm_ne]
    refine ⟨cL, ?_⟩
    funext p
    apply (algebraMap L E).injective
    have hp := congrFun (congrArg HomogEndo.coeffVec hHw_mapE) p
    simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
      smul_eq_mul, ← hw_Hw, ← hcL_map] at hp
    simpa [map_mul] using hp
  let H_col : ℝ := ((d : ℝ) + 1) * H_P
  have hHcol_nn : 0 ≤ H_col := by dsimp only [H_col]; positivity
  have hcol_ht : ∀ row col,
      absoluteLogHeight
        (collinMatrix (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) row col) ≤ H_col :=
    absoluteLogHeight_collinMatrix_le
      (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) hHP_nn
      (fun r i => hP_ht' (src r) i) (fun r i => hP_ht' (tgt r) i)
  obtain ⟨w₀, hw₀_ne, ⟨μ, hμ_ne, hw₀_eq⟩, hw₀_ht⟩ :=
    exists_cramer_rep_of_corank_one
      (collinMatrix (fun r => P_norm (src r)) (fun r => P_norm (tgt r)))
      G.coeffVec hG_ne hG_ker hG_corank hHcol_nn hcol_ht
  let G₀ : HomogEndo L N d := HomogEndo.ofCoeffVec w₀
  have hG₀_eq : G₀ = G.smul μ := by
    dsimp only [G₀]; rw [hw₀_eq, HomogEndo.ofCoeffVec_smul, HomogEndo.ofCoeffVec_coeffVec]
  have hG₀_coeff : G₀.coeffVec = w₀ := HomogEndo.coeffVec_ofCoeffVec w₀
  let H_G₀ : ℝ := C_G * X_bnd
  have hHG₀_nn : 0 ≤ H_G₀ := mul_nonneg hCG_nn hX_pos.le
  have hcard_c_le : Fintype.card (Fin (N + 1) × MonomIdx N d) - 1 ≤ M_dim := by
    have h1 : Fintype.card (Fin (N + 1) × MonomIdx N d) ≤ M_dim := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_left (N + 1) (card_monomIdx_le N d)
    omega
  have hG₀_ht : ∀ p, absoluteLogHeight (G₀.coeffVec p) ≤ H_G₀ := by
    intro p
    rw [hG₀_coeff]
    have h1 := hw₀_ht p
    have hfac_le :
        ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) ≤
          (M_dim.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hcard_c_le
    have hdim_le :
        ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1 : ℕ) : ℝ) ≤ (M_dim : ℝ) := by
      exact_mod_cast hcard_c_le
    have hprod_le :
        (((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) *
          ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1 : ℕ) : ℝ)) * H_col ≤
        A_G * H_P := by
      dsimp only [A_G, H_col]
      have hmul :
          ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) *
            ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1 : ℕ) : ℝ) ≤
          (M_dim.factorial : ℝ) * (M_dim : ℝ) :=
        mul_le_mul hfac_le hdim_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hcol_nn : 0 ≤ ((d : ℝ) + 1) * H_P := hHcol_nn
      calc
        (((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) *
            ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1 : ℕ) : ℝ)) * (((d : ℝ) + 1) * H_P)
          ≤ ((M_dim.factorial : ℝ) * (M_dim : ℝ)) * (((d : ℝ) + 1) * H_P) :=
            mul_le_mul_of_nonneg_right hmul hcol_nn
        _ = (M_dim.factorial : ℝ) * (M_dim : ℝ) * ((d : ℝ) + 1) * H_P := by ring
    have hlog_le :
        Real.log ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) ≤ B_G :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos _) hfac_le
    have hBG_X : B_G ≤ B_G * X_bnd := le_mul_of_one_le_right hBG_nn hX_ge1
    dsimp only [H_G₀, C_G, H_P, C_HP] at *
    linarith only [h1, hprod_le, hlog_le, hBG_X]
  -- Step 3: Build unified Bézout input `(k₀, β, Δ)` from either Branch 1 or Branch 2
  have hbezout_data :
      ∃ (k₀ : ℕ) (hk_cop : Nat.Coprime k₀ (N + 1)) (hk_le : k₀ ≤ max d n)
        (β : Gal(L/K) → L) (Δ : L),
        (∀ σ, β σ ≠ 0) ∧ Δ ≠ 0 ∧
        (∀ σ, absoluteLogHeight (β σ) ≤ C_β * X_bnd) ∧
        (∀ σ, β σ = (α σ) ^ k₀ * (σ Δ / Δ)) := by
    rcases h_bezout with hcop1 | ⟨O, hO_gal, hcop2⟩
    · -- Branch 1: `Nat.Coprime (d - 1) (N + 1)`
      have hex_p0 : ∃ p₀, G₀.coeffVec p₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hw₀_ne (hG₀_coeff.symm.trans (funext hall))
      obtain ⟨p₀, hp₀⟩ := hex_p0
      have hM_unit : ∀ σ : Gal(L/K), IsUnit (M σ).det :=
        fun σ => isUnit_det_frameMatrix hP_glp _
      let β₁ (σ : Gal(L/K)) : L :=
        (G₀.conj (M σ) (hM_unit σ)).coeffVec p₀ / σ (G₀.coeffVec p₀)
      let Δ₁ : L := μ⁻¹
      have hΔ₁_ne : Δ₁ ≠ 0 := inv_ne_zero hμ_ne
      have hCraw_unit : ∀ σ : Gal(L/K), IsUnit (C_raw σ).det := by
        intro σ
        dsimp only [C_raw]
        rw [Matrix.det_mul, ← RingHom.map_det]
        exact hΨ_inv_unit.mul (hΨ_unit.map σ.toRingHom)
      have hG_map_σ : ∀ σ : Gal(L/K),
          G.map σ.toRingHom = G.conj (C_raw σ) (hCraw_unit σ) := by
        intro σ
        dsimp only [G, F_L, C_raw]
        rw [HomogEndo.map_conj, HomogEndo.map_map]
        have hcomp_K : σ.toRingHom.comp (algebraMap K L) = algebraMap K L := by
          apply RingHom.ext; intro x; exact σ.commutes x
        rw [hcomp_K, HomogEndo.conj_conj]
        have hmul_Ψ : Ψ * (Ψ⁻¹ * σ.toRingHom.mapMatrix Ψ) = σ.toRingHom.mapMatrix Ψ := by
          rw [← mul_assoc, Matrix.mul_nonsing_inv _ hΨ_unit, one_mul]
        congr 1
        exact hmul_Ψ.symm
      have hβ₁_eq : ∀ σ : Gal(L/K), β₁ σ = (α σ) ^ (d - 1) * (σ Δ₁ / Δ₁) := by
        intro σ
        have hconj_M :
            G₀.conj (M σ) (hM_unit σ) =
              (G.conj (C_raw σ) (hCraw_unit σ)).smul (μ * (α σ) ^ (d - 1)) := by
          have hM_c : M σ = (α σ) • C_raw σ := hM_eq σ
          have hcongr :
              G₀.conj (M σ) (hM_unit σ) =
                G₀.conj ((α σ) • C_raw σ) (by
                  rw [Matrix.det_smul, Fintype.card_fin]
                  exact (IsUnit.pow _ (Ne.isUnit (hα_ne σ))).mul (hCraw_unit σ)) := by
            congr 1
          rw [hcongr, HomogEndo.conj_smul_matrix (hα_ne σ) (C_raw σ) (hCraw_unit σ) hd1,
            hG₀_eq, HomogEndo.smul_conj]
          apply HomogEndo.ext; intro i
          simp [HomogEndo.smul, MvPolynomial.C_mul, mul_assoc, mul_comm μ]
        have hmap_G₀ :
            σ (G₀.coeffVec p₀) =
              (σ μ) * (G.conj (C_raw σ) (hCraw_unit σ)).coeffVec p₀ := by
          have h1 : σ (G₀.coeffVec p₀) = (G₀.map σ.toRingHom).coeffVec p₀ := rfl
          have h2 : G₀.map σ.toRingHom = (G.map σ.toRingHom).smul (σ μ) := by
            rw [hG₀_eq]; apply HomogEndo.ext; intro i
            simp [HomogEndo.map, HomogEndo.smul, map_mul, MvPolynomial.map_C]
          rw [h1, h2, hG_map_σ σ, HomogEndo.coeffVec_smul]
          rfl
        have hσ_p0_ne : σ (G₀.coeffVec p₀) ≠ 0 := (map_ne_zero σ.toRingHom).mpr hp₀
        have hGc_ne : (G.conj (C_raw σ) (hCraw_unit σ)).coeffVec p₀ ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hmap_G₀; exact hσ_p0_ne hmap_G₀
        have hσμ_ne : σ μ ≠ 0 := (map_ne_zero σ.toRingHom).mpr hμ_ne
        dsimp only [β₁, Δ₁]
        rw [hconj_M, HomogEndo.coeffVec_smul, Pi.smul_apply, smul_eq_mul, hmap_G₀, map_inv₀]
        field_simp [hGc_ne, hμ_ne, hσμ_ne]
      have hβ₁_ne : ∀ σ : Gal(L/K), β₁ σ ≠ 0 := by
        intro σ; rw [hβ₁_eq σ]
        exact mul_ne_zero (pow_ne_zero _ (hα_ne σ))
          (div_ne_zero ((map_ne_zero σ.toRingHom).mpr hΔ₁_ne) hΔ₁_ne)
      have hβ₁_ht : ∀ σ : Gal(L/K), absoluteLogHeight (β₁ σ) ≤ C_β * X_bnd := by
        intro σ
        dsimp only [β₁]
        have h1 := absoluteLogHeight_div_le
          ((G₀.conj (M σ) (hM_unit σ)).coeffVec p₀) (σ (G₀.coeffVec p₀))
        have h2 := absoluteLogHeight_conj_coeffVec_le G₀ hHG₀_nn hG₀_ht
          (M σ) (hM_unit σ) hHM_nn (hM_ht σ) p₀
        have h3 : absoluteLogHeight (σ (G₀.coeffVec p₀)) ≤ 2 * (nL_max : ℝ) * H_G₀ := by
          have ha := absoluteLogHeight_ringHom_self_le σ.toRingHom (G₀.coeffVec p₀)
          have hb := hG₀_ht p₀
          have hc : 2 * (Module.finrank ℚ L : ℝ) ≤ 2 * (nL_max : ℝ) := by
            linarith only [hnL_cast_le]
          calc
            absoluteLogHeight (σ (G₀.coeffVec p₀))
              ≤ 2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (G₀.coeffVec p₀) := ha
            _ ≤ 2 * (nL_max : ℝ) * H_G₀ :=
              mul_le_mul hc hb (absoluteLogHeight_nonneg _) (by positivity)
        have hle_β1 :
            absoluteLogHeight ((G₀.conj (M σ) (hM_unit σ)).coeffVec p₀) +
              absoluteLogHeight (σ (G₀.coeffVec p₀)) ≤ C_β1 * X_bnd := by
          have hK1_nn : 0 ≤ K_conj1 := by dsimp only [K_conj1]; positivity
          have hKB_nn : 0 ≤ K_conjB := by dsimp only [K_conjB]; positivity
          have hm_le :
              K_conj1 * (H_G₀ + K_conjB * H_M) + K_conj0 + 2 * (nL_max : ℝ) * H_G₀ ≤
                C_β1 * X_bnd := by
            dsimp only [C_β1, H_G₀]
            have hKB_HM : K_conjB * H_M ≤ K_conjB * (C_M * X_bnd) :=
              mul_le_mul_of_nonneg_left hHM_le hKB_nn
            have hK1_HM :
                K_conj1 * (C_G * X_bnd + K_conjB * H_M) ≤
                  K_conj1 * (C_G * X_bnd + K_conjB * (C_M * X_bnd)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hKB_HM]) hK1_nn
            have hK0_X : K_conj0 ≤ K_conj0 * X_bnd := le_mul_of_one_le_right hKconj0_nn hX_ge1
            linarith only [hK1_HM, hK0_X]
          change absoluteLogHeight _ ≤
            K_conj1 * (H_G₀ + K_conjB * H_M + 2 * Real.log ((N + 1).factorial : ℝ) +
              (2 * ((N : ℝ) + 1)) ^ d * Real.log ((N : ℝ) + 1)) +
            ((N : ℝ) + 1) * Real.log (((d : ℝ) + 1) ^ (N + 1)) +
            Real.log ((N : ℝ) + 1) at h2
          have hexpand :
              K_conj1 * (H_G₀ + K_conjB * H_M + 2 * Real.log ((N + 1).factorial : ℝ) +
                (2 * ((N : ℝ) + 1)) ^ d * Real.log ((N : ℝ) + 1)) +
              ((N : ℝ) + 1) * Real.log (((d : ℝ) + 1) ^ (N + 1)) +
              Real.log ((N : ℝ) + 1) =
              K_conj1 * (H_G₀ + K_conjB * H_M) + K_conj0 := by
            dsimp only [K_conj0]; ring
          rw [hexpand] at h2
          linarith only [h2, h3, hm_le]
        have hβ2_nn : 0 ≤ C_β2 * X_bnd := mul_nonneg hCβ2_nn hX_pos.le
        dsimp only [C_β]
        linarith only [h1, hle_β1, hβ2_nn]
      exact ⟨d - 1, hcop1, (Nat.sub_le d 1).trans (le_max_left d n),
        β₁, Δ₁, hβ₁_ne, hΔ₁_ne, hβ₁_ht, hβ₁_eq⟩
    · -- Branch 2: `O ⊆ Fin n` Galois-stable with `Nat.Coprime O.card (N + 1)`
      have hΨP_ne : ∀ r ∈ O, Ψ *ᵥ P_norm r ≠ 0 := by
        intro r _ h0
        have hP0 : P_norm r = 0 := by
          have h1 := congrArg (Ψ⁻¹ *ᵥ ·) h0
          simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨ_unit] using h1
        exact ne_zero_of_generalLinearPosition hn1 hP_glp r hP0
      obtain ⟨t₀, ht₀⟩ := exists_nat_power_form_ne_zero O (fun r => Ψ *ᵥ P_norm r) hΨP_ne
      let ℓ (r : Fin n) : L := ∑ j : Fin (N + 1), ((t₀ : L) ^ (j : ℕ)) * (Ψ *ᵥ P_norm r) j
      have hℓ_ne : ∀ r ∈ O, ℓ r ≠ 0 := ht₀
      have hj_exists : ∀ s : Fin n, ∃ j : Fin (N + 1), P_norm s j ≠ 0 := by
        intro s
        have hs_ne := ne_zero_of_generalLinearPosition hn1 hP_glp s
        by_contra hall; push Not at hall; exact hs_ne (funext hall)
      let j_idx (s : Fin n) : Fin (N + 1) := (hj_exists s).choose
      have hj_ne : ∀ s : Fin n, P_norm s (j_idx s) ≠ 0 := fun s => (hj_exists s).choose_spec
      let β_O (σ : Gal(L/K)) : L :=
        ∏ r ∈ O,
          ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
            (P_norm (ρ σ r) (j_idx (ρ σ r)))
      let Δ_O : L := ∏ r ∈ O, ℓ r
      have hΔO_ne : Δ_O ≠ 0 := Finset.prod_ne_zero_iff.mpr hℓ_ne
      have hβO_eq : ∀ σ : Gal(L/K), β_O σ = (α σ) ^ O.card * (σ Δ_O / Δ_O) := by
        intro σ
        have hterm_eq : ∀ r ∈ O,
            ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
              (P_norm (ρ σ r) (j_idx (ρ σ r))) =
              α σ * (σ (ℓ r) / ℓ (ρ σ r)) := by
          intro r hr
          rcases hρ_proj σ r with ⟨cr, hcr⟩
          have hℓ_ρ : ℓ (ρ σ r) = cr.1 * σ (ℓ r) := by
            dsimp only [ℓ]
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj := congrFun hcr j
            simp only [Pi.smul_apply, smul_eq_mul] at hj
            rw [hj, map_mul, map_pow, map_natCast]
            ring
          have hσℓ_ne : σ (ℓ r) ≠ 0 := (map_ne_zero σ.toRingHom).mpr (hℓ_ne r hr)
          have hℓρ_ne : ℓ (ρ σ r) ≠ 0 := hℓ_ne (ρ σ r) (hO_gal (σ_E_of σ) r hr)
          have hmul_vec :
              M σ *ᵥ (fun l => σ (P_norm r l)) =
                (α σ * cr⁻¹.1) • P_norm (ρ σ r) := by
            rw [hM_eq σ, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
            have h1 :
                (σ.toRingHom.mapMatrix Ψ) *ᵥ (fun l => σ (P_norm r l)) =
                  fun j => σ ((Ψ *ᵥ P_norm r) j) := by
              ext j; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
            have h2 : (fun j => σ ((Ψ *ᵥ P_norm r) j)) = cr⁻¹.1 • (Ψ *ᵥ P_norm (ρ σ r)) := by
              rw [hcr, smul_smul, Units.inv_mul, one_smul]
            rw [h1, h2, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ hΨ_unit, Matrix.one_mulVec, smul_smul]
          rw [hmul_vec]
          simp only [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]
          rw [mul_div_cancel_right₀ _ (hj_ne (ρ σ r)), hℓ_ρ]
          field_simp [cr.ne_zero, hσℓ_ne]
        dsimp only [β_O, Δ_O]
        rw [Finset.prod_congr rfl hterm_eq, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_div_distrib, ← map_prod]
        have hperm_prod : (∏ r ∈ O, ℓ (ρ σ r)) = ∏ r ∈ O, ℓ r := by
          refine Finset.prod_bij (fun r _ => ρ σ r)
            (fun r hr => hO_gal (σ_E_of σ) r hr)
            (fun a _ b _ hab => (ρ σ).injective hab) ?_ (fun _ _ => rfl)
          intro b hb
          have hfin_bij :
              Finset.image (ρ σ) O = O := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
              exact hO_gal (σ_E_of σ) r hr
            · rw [Finset.card_image_of_injective O (ρ σ).injective]
          have hb_img : b ∈ Finset.image (ρ σ) O := by rwa [hfin_bij]
          rcases Finset.mem_image.mp hb_img with ⟨a, ha, rfl⟩
          exact ⟨a, ha, rfl⟩
        rw [hperm_prod]
      have hβO_ne : ∀ σ : Gal(L/K), β_O σ ≠ 0 := by
        intro σ; rw [hβO_eq σ]
        exact mul_ne_zero (pow_ne_zero _ (hα_ne σ))
          (div_ne_zero ((map_ne_zero σ.toRingHom).mpr hΔO_ne) hΔO_ne)
      have hβO_ht : ∀ σ : Gal(L/K), absoluteLogHeight (β_O σ) ≤ C_β * X_bnd := by
        intro σ
        dsimp only [β_O]
        have hprod := absoluteLogHeight_finset_prod_le O
          (fun r => ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
            (P_norm (ρ σ r) (j_idx (ρ σ r))))
        have hfactor_le : ∀ r ∈ O,
            absoluteLogHeight
                (((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
                  (P_norm (ρ σ r) (j_idx (ρ σ r)))) ≤
              Real.log ((N : ℝ) + 1) + ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P := by
          intro r _
          have hd1_le := absoluteLogHeight_div_le
            ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r)))
            (P_norm (ρ σ r) (j_idx (ρ σ r)))
          have hden_le := hP_ht' (ρ σ r) (j_idx (ρ σ r))
          have hnum_le :
              absoluteLogHeight ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) ≤
                Real.log ((N : ℝ) + 1) + ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * H_P) := by
            simp only [Matrix.mulVec, dotProduct]
            have hs := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (Fin (N + 1)))
              (fun l => M σ (j_idx (ρ σ r)) l * σ (P_norm r l))
            simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hs
            have hl_le : ∀ l : Fin (N + 1),
                absoluteLogHeight (M σ (j_idx (ρ σ r)) l * σ (P_norm r l)) ≤
                  H_M + 2 * (nL_max : ℝ) * H_P := by
              intro l
              have hm1 := absoluteLogHeight_mul_le (M σ (j_idx (ρ σ r)) l) (σ (P_norm r l))
              have hm2 := hM_ht σ (j_idx (ρ σ r)) l
              have hm3 : absoluteLogHeight (σ (P_norm r l)) ≤ 2 * (nL_max : ℝ) * H_P := by
                have ha := absoluteLogHeight_ringHom_self_le σ.toRingHom (P_norm r l)
                have hb := hP_ht' r l
                have hc : 2 * (Module.finrank ℚ L : ℝ) ≤ 2 * (nL_max : ℝ) := by
                  linarith only [hnL_cast_le]
                calc
                  absoluteLogHeight (σ (P_norm r l))
                    ≤ 2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (P_norm r l) := ha
                  _ ≤ 2 * (nL_max : ℝ) * H_P :=
                    mul_le_mul hc hb (absoluteLogHeight_nonneg _) (by positivity)
              linarith only [hm1, hm2, hm3]
            have hsum_l :
                (∑ l : Fin (N + 1),
                  absoluteLogHeight (M σ (j_idx (ρ σ r)) l * σ (P_norm r l))) ≤
                  ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * H_P) := by
              calc
                (∑ l : Fin (N + 1), _)
                  ≤ ∑ _l : Fin (N + 1), (H_M + 2 * (nL_max : ℝ) * H_P) :=
                    Finset.sum_le_sum fun l _ => hl_le l
                _ = ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * H_P) := by
                    simp [Finset.sum_const, nsmul_eq_mul]; ring
            linarith only [hs, hsum_l]
          linarith only [hd1_le, hden_le, hnum_le]
        have hO_card_le : (O.card : ℝ) ≤ (n : ℝ) := by
          have h1 : O.card ≤ Fintype.card (Fin n) := Finset.card_le_univ O
          rw [Fintype.card_fin] at h1
          exact_mod_cast h1
        have hN_log : 0 ≤ Real.log ((N : ℝ) + 1) :=
          Real.log_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith only [this])
        have hsum_O :
            absoluteLogHeight (∏ r ∈ O,
              ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
                (P_norm (ρ σ r) (j_idx (ρ σ r)))) ≤
              (n : ℝ) * (Real.log ((N : ℝ) + 1) +
                ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) := by
          calc
            absoluteLogHeight _
              ≤ ∑ r ∈ O,
                  absoluteLogHeight
                    (((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
                      (P_norm (ρ σ r) (j_idx (ρ σ r)))) := hprod
            _ ≤ ∑ _r ∈ O,
                  (Real.log ((N : ℝ) + 1) +
                    ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) :=
                Finset.sum_le_sum hfactor_le
            _ = (O.card : ℝ) * (Real.log ((N : ℝ) + 1) +
                  ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ (n : ℝ) * (Real.log ((N : ℝ) + 1) +
                  ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) :=
                mul_le_mul_of_nonneg_right hO_card_le (by positivity)
        have hle_β2 :
            (n : ℝ) * (Real.log ((N : ℝ) + 1) +
              ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) ≤ C_β2 * X_bnd := by
          dsimp only [C_β2, H_P, C_HP]
          have h1 :
              ((N : ℝ) + 1) * H_M ≤ ((N : ℝ) + 1) * (C_M * X_bnd) :=
            mul_le_mul_of_nonneg_left hHM_le (by positivity)
          have hNlog_X : Real.log ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) * X_bnd :=
            le_mul_of_one_le_right hN_log hX_ge1
          have h2 :
              Real.log ((N : ℝ) + 1) +
                ((N : ℝ) + 1) * (H_M + 2 * (nL_max : ℝ) * (C_frame * X_bnd)) + C_frame * X_bnd ≤
              (Real.log ((N : ℝ) + 1) +
                ((N : ℝ) + 1) * (C_M + 2 * (nL_max : ℝ) * C_frame) + C_frame) * X_bnd := by
            linarith only [h1, hNlog_X]
          have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
          linarith only [h3]
        have hβ1_nn : 0 ≤ C_β1 * X_bnd := mul_nonneg hCβ1_nn hX_pos.le
        dsimp only [C_β]
        linarith only [hsum_O, hle_β2, hβ1_nn]
      have hO_le : O.card ≤ max d n := by
        have h1 : O.card ≤ Fintype.card (Fin n) := Finset.card_le_univ O
        rw [Fintype.card_fin] at h1
        exact h1.trans (le_max_right d n)
      exact ⟨O.card, hcop2, hO_le, β_O, Δ_O, hβO_ne, hΔO_ne, hβO_ht, hβO_eq⟩
  obtain ⟨k₀, hk_cop, hk_le, β, Δ, hβ_ne, hΔ_ne, hβ_ht, hβ_eq⟩ := hbezout_data
  -- Step 4: Apply `bezout_hilbert90_gl_descent` to get `A_K ∈ GL_{N+1}(K)` and bounded `B ∈ GL_{N+1}(L)`
  have hHβ_nn : 0 ≤ C_β * X_bnd := mul_nonneg hCβ_nn hX_pos.le
  obtain ⟨A_K, B, Λ_inv, hAK_unit, hB_unit, hΛ_inv_ne, hAK_map, hB_ht_raw⟩ :=
    bezout_hilbert90_gl_descent K L hk_cop Ψ hΨ_unit M α hα_ne hM_eq hHM_nn hM_ht
      β hβ_ne hHβ_nn hβ_ht Δ hΔ_ne hβ_eq
  -- Bound `absoluteLogHeight (B i j) ≤ C_B * X_bnd`
  have hB_ht : ∀ i j, absoluteLogHeight (B i j) ≤ C_B * X_bnd := by
    intro i j
    have hraw := hB_ht_raw i j
    have hN1_fac_nn : 0 ≤ ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    -- Bound `|gcdA|` and `|gcdB|` by `K_bez`
    have hk_mem : k₀ ∈ Finset.range (max d n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    have hgcd_le :
        ((Nat.gcdA k₀ (N + 1)).natAbs : ℝ) + ((Nat.gcdB k₀ (N + 1)).natAbs : ℝ) ≤ K_bez := by
      have hs := Finset.single_le_sum
        (f := fun k => ((Nat.gcdA k (N + 1)).natAbs : ℝ) + ((Nat.gcdB k (N + 1)).natAbs : ℝ))
        (fun _ _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hk_mem
      dsimp only [K_bez]; linarith only [hs]
    have hu_nn : 0 ≤ ((Nat.gcdA k₀ (N + 1)).natAbs : ℝ) := Nat.cast_nonneg _
    have hv_nn : 0 ≤ ((Nat.gcdB k₀ (N + 1)).natAbs : ℝ) := Nat.cast_nonneg _
    have hu_le : ((Nat.gcdA k₀ (N + 1)).natAbs : ℝ) ≤ K_bez := by linarith only [hgcd_le, hv_nn]
    have hv_le : ((Nat.gcdB k₀ (N + 1)).natAbs : ℝ) ≤ K_bez := by linarith only [hgcd_le, hu_nn]
    have hHc_le :
        ((Nat.gcdA k₀ (N + 1)).natAbs : ℝ) * (C_β * X_bnd) +
          ((Nat.gcdB k₀ (N + 1)).natAbs : ℝ) *
            (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_M +
              Real.log ((N + 1).factorial : ℝ)) + H_M ≤
          C_Hc * X_bnd := by
      have h1 :
          ((Nat.gcdA k₀ (N + 1)).natAbs : ℝ) * (C_β * X_bnd) ≤ K_bez * (C_β * X_bnd) :=
        mul_le_mul_of_nonneg_right hu_le hHβ_nn
      have hdetM_le :
          ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_M + B_M ≤
            (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * C_M + B_M) * X_bnd := by
        have hm := mul_le_mul_of_nonneg_left hHM_le hN1_fac_nn
        have hBM_X : B_M ≤ B_M * X_bnd := le_mul_of_one_le_right hBM_nn hX_ge1
        linarith only [hm, hBM_X]
      have hdetM_nn :
          0 ≤ ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_M + B_M :=
        add_nonneg (mul_nonneg hN1_fac_nn hHM_nn) hBM_nn
      have h2 :
          ((Nat.gcdB k₀ (N + 1)).natAbs : ℝ) *
            (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_M + B_M) ≤
          K_bez * ((((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * C_M + B_M) * X_bnd) :=
        mul_le_mul hv_le hdetM_le hdetM_nn hK_bez_pos.le
      dsimp only [C_Hc, B_M] at *
      linarith only [h1, h2, hHM_le]
    -- Bound `Real.log (4 * (n_L + 2) * 6 ^ n_L * √|discr L| + 4) ≤ P_serre_log * X_bnd`
    have hDL_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
      rw [← Int.cast_abs]; exact_mod_cast h1
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr L : ℝ)| :=
      Real.one_le_sqrt.mpr hDL_ge1
    have hsqrt_pos : 0 < Real.sqrt |(NumberField.discr L : ℝ)| := zero_lt_one.trans_le hsqrt_ge1
    have hpow6_nn : (0 : ℝ) ≤ (6 : ℝ) ^ (Module.finrank ℚ L) :=
      pow_nonneg (by norm_num) _
    have hpow6_max_pos : (0 : ℝ) < (6 : ℝ) ^ nL_max := pow_pos (by norm_num) _
    have hpow6_le : (6 : ℝ) ^ (Module.finrank ℚ L) ≤ (6 : ℝ) ^ nL_max :=
      pow_le_pow_right₀ (by norm_num) hnL_le
    have h4nL_nn : 0 ≤ 4 * ((Module.finrank ℚ L : ℝ) + 2) :=
      mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (by norm_num))
    have h4nL_max_pos : 0 < 4 * ((nL_max : ℝ) + 2) :=
      mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num))
    have harg_le :
        4 * ((Module.finrank ℚ L : ℝ) + 2) *
            (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4 ≤
          (4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max + 4) *
            Real.sqrt |(NumberField.discr L : ℝ)| := by
      have h1 :
          4 * ((Module.finrank ℚ L : ℝ) + 2) * (6 : ℝ) ^ (Module.finrank ℚ L) ≤
            4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max :=
        mul_le_mul (by linarith only [hnL_cast_le]) hpow6_le hpow6_nn h4nL_max_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
      have h4_le : 4 ≤ 4 * Real.sqrt |(NumberField.discr L : ℝ)| :=
        le_mul_of_one_le_right (by norm_num) hsqrt_ge1
      linarith only [h2, h4_le]
    have hlog_sqrt_le :
        Real.log (Real.sqrt |(NumberField.discr L : ℝ)|) ≤
          ((n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) +
            (n.factorial : ℝ) + (n.factorial : ℝ)) * X_bnd := by
      have hnfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hpow_nfac_pos : (0 : ℝ) < (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) :=
        pow_pos hnfac_pos _
      have hDK_pow_pos : (0 : ℝ) < D_K ^ n.factorial := pow_pos hDK_pos _
      have hNS_pow_pos : (0 : ℝ) < N_S ^ (n.factorial - 1) := pow_pos hNS_pos _
      have hDL_bound :
          |(NumberField.discr L : ℝ)| ≤
            (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) *
              D_K ^ n.factorial * N_S ^ (n.factorial - 1) := by
        have h1 :
            (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) ≤
              (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) := by
          calc
            (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2)
              ≤ (n.factorial : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdeg_KL) _
            _ ≤ (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) :=
                pow_le_pow_right₀ (by exact_mod_cast Nat.factorial_pos n)
                  (Nat.mul_le_mul hdeg_KL (Nat.pow_le_pow_left hnL_le 2))
        have h2 : D_K ^ (Module.finrank K L) ≤ D_K ^ n.factorial :=
          pow_le_pow_right₀ hDK_ge1 hdeg_KL
        have h3 : N_S ^ (Module.finrank K L - 1) ≤ N_S ^ (n.factorial - 1) :=
          pow_le_pow_right₀ hNS_ge1 (Nat.sub_le_sub_right hdeg_KL 1)
        refine hdiscr_L.trans ?_
        have h12 :
            (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) *
              D_K ^ (Module.finrank K L) ≤
            (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) * D_K ^ n.factorial :=
          mul_le_mul h1 h2 (pow_nonneg hDK_pos.le _) hpow_nfac_pos.le
        exact mul_le_mul h12 h3 (pow_nonneg hNS_pos.le _)
          (mul_nonneg hpow_nfac_pos.le hDK_pow_pos.le)
      have hlog_DL :
          Real.log |(NumberField.discr L : ℝ)| ≤
            (n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) +
              (n.factorial : ℝ) * Real.log D_K +
              ((n.factorial - 1 : ℕ) : ℝ) * Real.log N_S := by
        have hle := Real.log_le_log (zero_lt_one.trans_le hDL_ge1) hDL_bound
        rw [Real.log_mul (mul_pos hpow_nfac_pos hDK_pow_pos).ne' hNS_pow_pos.ne',
          Real.log_mul hpow_nfac_pos.ne' hDK_pow_pos.ne',
          Real.log_pow, Real.log_pow, Real.log_pow] at hle
        push_cast at hle
        linarith only [hle]
      have hlog_DK_le : Real.log D_K ≤ X_bnd := by
        have h1 : Real.log D_K ≤ D_K := by
          have hsub := Real.log_le_sub_one_of_pos hDK_pos; linarith only [hsub]
        have h2 : D_K ≤ D_K ^ ((n.factorial : ℝ) + ε) := by
          conv_lhs => rw [← Real.rpow_one D_K]
          refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
          have hnfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
          linarith only [hnfac1, hε]
        have h3 : D_K ^ ((n.factorial : ℝ) + ε) ≤ X_bnd := by
          dsimp only [X_bnd]
          have hns1 : 1 ≤ N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) :=
            Real.one_le_rpow hNS_ge1 (add_nonneg (Nat.cast_nonneg _) hε.le)
          exact le_mul_of_one_le_right (Real.rpow_nonneg hDK_pos.le _) hns1
        linarith only [h1, h2, h3]
      have hlog_NS_le : Real.log N_S ≤ X_bnd := by
        have h1 : Real.log N_S ≤ N_S := by
          have hsub := Real.log_le_sub_one_of_pos hNS_pos; linarith only [hsub]
        have h2 : N_S ≤ N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
          conv_lhs => rw [← Real.rpow_one N_S]
          refine Real.rpow_le_rpow_of_exponent_le hNS_ge1 ?_
          have hn3 : 3 ≤ n := by omega
          have hnfac6 : 6 ≤ n.factorial := by
            calc
              6 = (3).factorial := by decide
              _ ≤ n.factorial := Nat.factorial_le hn3
          have hsub : (1 : ℝ) ≤ ((n.factorial - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ n.factorial - 1)
          linarith only [hsub, hε]
        have h3 : N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) ≤ X_bnd := by
          dsimp only [X_bnd]
          have hdk1 : 1 ≤ D_K ^ ((n.factorial : ℝ) + ε) :=
            Real.one_le_rpow hDK_ge1 (add_nonneg (Nat.cast_nonneg _) hε.le)
          exact le_mul_of_one_le_left (Real.rpow_nonneg hNS_pos.le _) hdk1
        linarith only [h1, h2, h3]
      have hsqrt_log :
          Real.log (Real.sqrt |(NumberField.discr L : ℝ)|) ≤
            Real.log |(NumberField.discr L : ℝ)| := by
        have hDL_nn : (0 : ℝ) ≤ |(NumberField.discr L : ℝ)| := zero_le_one.trans hDL_ge1
        have hsq : Real.sqrt |(NumberField.discr L : ℝ)| ≤ |(NumberField.discr L : ℝ)| := by
          conv_rhs => rw [← Real.sqrt_sq hDL_nn]
          exact Real.sqrt_le_sqrt (by
            rw [sq]; exact le_mul_of_one_le_right hDL_nn hDL_ge1)
        exact Real.log_le_log hsqrt_pos hsq
      have hsub_le : ((n.factorial - 1 : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.sub_le n.factorial 1
      have hlog_NS_nn : 0 ≤ Real.log N_S := Real.log_nonneg hNS_ge1
      have hns_term :
          ((n.factorial - 1 : ℕ) : ℝ) * Real.log N_S ≤ (n.factorial : ℝ) * X_bnd := by
        calc
          ((n.factorial - 1 : ℕ) : ℝ) * Real.log N_S
            ≤ (n.factorial : ℝ) * Real.log N_S :=
              mul_le_mul_of_nonneg_right hsub_le hlog_NS_nn
          _ ≤ (n.factorial : ℝ) * X_bnd :=
              mul_le_mul_of_nonneg_left hlog_NS_le (Nat.cast_nonneg _)
      have hdk_term :
          (n.factorial : ℝ) * Real.log D_K ≤ (n.factorial : ℝ) * X_bnd :=
        mul_le_mul_of_nonneg_left hlog_DK_le (Nat.cast_nonneg _)
      have hconst_nn :
          0 ≤ (n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) :=
        mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 2))
          (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n))
      have hconst_X := le_mul_of_one_le_right hconst_nn hX_ge1
      linarith only [hsqrt_log, hlog_DL, hdk_term, hns_term, hconst_X]
    have h4term_nn :
        0 ≤ 4 * ((Module.finrank ℚ L : ℝ) + 2) *
          (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| :=
      mul_nonneg (mul_nonneg h4nL_nn hpow6_nn) hsqrt_pos.le
    have h4max_pos : 0 < 4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max + 4 :=
      add_pos (mul_pos h4nL_max_pos hpow6_max_pos) (by norm_num)
    have hlog_full :
        Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
          (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) ≤
          P_serre_log * X_bnd := by
      have hpos_lhs :
          0 < 4 * ((Module.finrank ℚ L : ℝ) + 2) *
            (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4 :=
        add_pos_of_nonneg_of_pos h4term_nn (by norm_num)
      have hle1 := Real.log_le_log hpos_lhs harg_le
      rw [Real.log_mul h4max_pos.ne' hsqrt_pos.ne'] at hle1
      have hc_nn : 0 ≤ Real.log (4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max + 4) :=
        Real.log_nonneg (by
          have h0 : 0 ≤ 4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max :=
            (mul_pos h4nL_max_pos hpow6_max_pos).le
          linarith only [h0])
      have hc_X := le_mul_of_one_le_right hc_nn hX_ge1
      dsimp only [P_serre_log]
      linarith only [hle1, hlog_sqrt_le, hc_X]
    have hnL_pos : 1 ≤ Module.finrank ℚ L := finrank_rat_pos L
    have hlog_nL_le : Real.log (Module.finrank ℚ L : ℝ) ≤ Real.log (nL_max : ℝ) :=
      Real.log_le_log (by exact_mod_cast hnL_pos) hnL_cast_le
    have hlog_nL_nn : 0 ≤ Real.log (Module.finrank ℚ L : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hnL_pos)
    have hlog_N2_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith only [this])
    have hnL3_le : (Module.finrank ℚ L : ℝ) ^ 3 ≤ (nL_max : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hnL_cast_le 3
    have hnL2_le : (Module.finrank ℚ L : ℝ) ^ 2 ≤ (nL_max : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hnL_cast_le 2
    have hterm1 :
        (Module.finrank ℚ L : ℝ) ^ 3 *
          Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
            (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) ≤
          (nL_max : ℝ) ^ 3 * (P_serre_log * X_bnd) := by
      have hnn :
          0 ≤ Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
            (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) :=
        Real.log_nonneg (by linarith only [h4term_nn])
      exact mul_le_mul hnL3_le hlog_full hnn (pow_nonneg (Nat.cast_nonneg _) 3)
    have hterm2 :
        (Module.finrank ℚ L : ℝ) *
          (((Nat.gcdA k₀ (N + 1)).natAbs : ℝ) * (C_β * X_bnd) +
            ((Nat.gcdB k₀ (N + 1)).natAbs : ℝ) *
              (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_M +
                Real.log ((N + 1).factorial : ℝ)) + H_M) ≤
          (nL_max : ℝ) * (C_Hc * X_bnd) := by
      have hnn_mid :
          0 ≤ ((Nat.gcdA k₀ (N + 1)).natAbs : ℝ) * (C_β * X_bnd) +
            ((Nat.gcdB k₀ (N + 1)).natAbs : ℝ) *
              (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) * H_M +
                Real.log ((N + 1).factorial : ℝ)) + H_M :=
        add_nonneg
          (add_nonneg (mul_nonneg hu_nn hHβ_nn)
            (mul_nonneg hv_nn (add_nonneg (mul_nonneg hN1_fac_nn hHM_nn) hBM_nn)))
          hHM_nn
      exact mul_le_mul hnL_cast_le hHc_le hnn_mid (Nat.cast_nonneg _)
    have hterm3 :
        (Module.finrank ℚ L : ℝ) ^ 2 * Real.log ((N : ℝ) + 2) ≤
          (nL_max : ℝ) ^ 2 * Real.log ((N : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hnL2_le hlog_N2_nn
    have hterm4 :
        ((Module.finrank ℚ L : ℝ) + 1) * Real.log (Module.finrank ℚ L : ℝ) ≤
          ((nL_max : ℝ) + 1) * Real.log (nL_max : ℝ) :=
      mul_le_mul (by linarith only [hnL_cast_le]) hlog_nL_le hlog_nL_nn
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    have htail_nn :
        0 ≤ (nL_max : ℝ) ^ 2 * Real.log ((N : ℝ) + 2) +
          ((nL_max : ℝ) + 1) * Real.log (nL_max : ℝ) + 2 :=
      add_nonneg
        (add_nonneg
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) hlog_N2_nn)
          (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
            (Real.log_nonneg (by exact_mod_cast hnL_max_pos))))
        (by norm_num)
    have htail_X := le_mul_of_one_le_right htail_nn hX_ge1
    dsimp only [C_B]
    linarith only [hraw, hterm1, hterm2, hterm3, hterm4, htail_X]
  -- Step 5: Compare `F_K' := F.conj A_K` with `H_conj := G₀.conj B` over `L` and descend ratios to `K`
  let F_K' : HomogEndo K N d := F.conj A_K hAK_unit
  let H_conj : HomogEndo L N d := G₀.conj B hB_unit
  have hFK'_map :
      F_K'.map (algebraMap K L) = H_conj.smul (Λ_inv ^ (d - 1) * μ⁻¹) := by
    dsimp only [F_K', H_conj]
    have hΨΛ_unit : IsUnit (Λ_inv • Ψ).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact (IsUnit.pow _ (Ne.isUnit hΛ_inv_ne)).mul hΨ_unit
    have hcongr_AK :
        (F.map (algebraMap K L)).conj ((algebraMap K L).mapMatrix A_K)
          (by rw [← RingHom.map_det]; exact hAK_unit.map (algebraMap K L)) =
        (F.map (algebraMap K L)).conj ((Λ_inv • Ψ) * B)
          (by rw [Matrix.det_mul]; exact hΨΛ_unit.mul hB_unit) := by
      congr 1
    rw [HomogEndo.map_conj, hcongr_AK, ← HomogEndo.conj_conj (Λ_inv • Ψ) B hΨΛ_unit hB_unit,
      HomogEndo.conj_smul_matrix hΛ_inv_ne Ψ hΨ_unit hd1, HomogEndo.smul_conj,
      hG₀_eq, HomogEndo.smul_conj]
    change ((G.conj B hB_unit).smul (Λ_inv ^ (d - 1))) =
      ((G.conj B hB_unit).smul μ).smul (Λ_inv ^ (d - 1) * μ⁻¹)
    apply HomogEndo.ext; intro i
    simp only [HomogEndo.smul, ← mul_assoc, ← MvPolynomial.C_mul]
    congr 2
    field_simp [hμ_ne]
  have hscale_ne : Λ_inv ^ (d - 1) * μ⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hΛ_inv_ne) (inv_ne_zero hμ_ne)
  have hFK'_ne : F_K'.coeffVec ≠ 0 := by
    intro h0
    have hmap0 : (F_K'.map (algebraMap K L)).coeffVec = 0 := by
      funext p
      change algebraMap K L (F_K'.coeffVec p) = 0
      rw [congrFun h0 p]; exact map_zero _
    rw [hFK'_map, HomogEndo.coeffVec_smul] at hmap0
    have hHc0 : H_conj.coeffVec = 0 := by
      funext p
      have hp := congrFun hmap0 p
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
      exact (mul_eq_zero.mp hp).resolve_left hscale_ne
    have hB_inv_unit : IsUnit (B⁻¹).det := by
      have hmul : (B⁻¹ * B).det = 1 := by rw [Matrix.nonsing_inv_mul _ hB_unit, Matrix.det_one]
      rw [Matrix.det_mul] at hmul; exact IsUnit.of_mul_eq_one _ hmul
    have hG₀_back : H_conj.conj B⁻¹ hB_inv_unit = G₀ := by
      dsimp only [H_conj]
      rw [HomogEndo.conj_conj]
      have hconj1 : ∀ H_e : HomogEndo L N d,
          H_e.conj (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) L) (by simp) = H_e := by
        intro H_e; apply HomogEndo.ext; intro i
        dsimp only [HomogEndo.conj]
        have hlin1 :
            (fun k : Fin (N + 1) =>
              ∑ l : Fin (N + 1),
                MvPolynomial.C ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) L) k l) *
                  MvPolynomial.X l) = MvPolynomial.X := by
          ext k; simp [Matrix.one_apply]
        have hinv1 : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) L)⁻¹ = 1 := by simp
        simp_rw [hinv1, hlin1, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply,
          apply_ite MvPolynomial.C, MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
        simp
      have hcongr :
          G₀.conj (B * B⁻¹) (by rw [Matrix.det_mul]; exact hB_unit.mul hB_inv_unit) =
            G₀.conj 1 (by simp) := by
        congr 1; exact Matrix.mul_nonsing_inv _ hB_unit
      rw [hcongr, hconj1]
    have hHc_coords0 : ∀ j, H_conj.coords j = 0 := by
      intro j
      rw [← H_conj.ofCoeffVec_coeffVec, hHc0]
      simp [HomogEndo.ofCoeffVec]
    have hG₀_coords0 : ∀ i, G₀.coords i = 0 := by
      intro i; rw [← hG₀_back]; simp [HomogEndo.conj, hHc_coords0]
    apply hw₀_ne
    rw [← hG₀_coeff]
    ext ⟨i, e⟩; dsimp only [HomogEndo.coeffVec]; rw [hG₀_coords0 i]; simp
  have hex_q0 : ∃ q₀ : Fin (N + 1) × MonomIdx N d, F_K'.coeffVec q₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hFK'_ne (funext hall)
  obtain ⟨q₀, hq₀⟩ := hex_q0
  have hHconj_ht : ∀ p, absoluteLogHeight (H_conj.coeffVec p) ≤ C_Hconj * X_bnd := by
    intro p
    have hCB_X_nn : 0 ≤ C_B * X_bnd := mul_nonneg hCB_nn hX_pos.le
    have h1 := absoluteLogHeight_conj_coeffVec_le G₀ hHG₀_nn hG₀_ht B hB_unit hCB_X_nn hB_ht p
    have hexpand :
        K_conj1 * (H_G₀ + K_conjB * (C_B * X_bnd) + 2 * Real.log ((N + 1).factorial : ℝ) +
          (2 * ((N : ℝ) + 1)) ^ d * Real.log ((N : ℝ) + 1)) +
        ((N : ℝ) + 1) * Real.log (((d : ℝ) + 1) ^ (N + 1)) +
        Real.log ((N : ℝ) + 1) =
        K_conj1 * (C_G + K_conjB * C_B) * X_bnd + K_conj0 := by
      dsimp only [H_G₀, K_conj0]; ring
    change absoluteLogHeight _ ≤
      K_conj1 * (H_G₀ + K_conjB * (C_B * X_bnd) + 2 * Real.log ((N + 1).factorial : ℝ) +
        (2 * ((N : ℝ) + 1)) ^ d * Real.log ((N : ℝ) + 1)) +
      ((N : ℝ) + 1) * Real.log (((d : ℝ) + 1) ^ (N + 1)) +
      Real.log ((N : ℝ) + 1) at h1
    rw [hexpand] at h1
    have hK0_X := le_mul_of_one_le_right hKconj0_nn hX_ge1
    dsimp only [C_Hconj]
    linarith only [h1, hK0_X]
  let x_rat : Fin (N + 1) × MonomIdx N d → K := fun p => F_K'.coeffVec p / F_K'.coeffVec q₀
  have hx_rat_ht : ∀ p,
      absoluteLogHeight (x_rat p) ≤ 4 * (nL_max : ℝ) * (C_Hconj * X_bnd) := by
    intro p
    have hbc := absoluteLogHeight_le_baseChange (L := L) (x_rat p)
    have hmap_rat :
        algebraMap K L (x_rat p) = H_conj.coeffVec p / H_conj.coeffVec q₀ := by
      dsimp only [x_rat]
      rw [map_div₀]
      have hp := congrFun (congrArg HomogEndo.coeffVec hFK'_map) p
      have hq := congrFun (congrArg HomogEndo.coeffVec hFK'_map) q₀
      simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
        smul_eq_mul] at hp hq
      have hHc_q0_ne : H_conj.coeffVec q₀ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq
        exact hq₀ ((algebraMap K L).injective (hq.trans (map_zero _).symm))
      rw [hp, hq]
      field_simp [hscale_ne, hHc_q0_ne]
    rw [hmap_rat] at hbc
    have hdiv := absoluteLogHeight_div_le (H_conj.coeffVec p) (H_conj.coeffVec q₀)
    have h1 := hHconj_ht p
    have h2 := hHconj_ht q₀
    have hsum2 : absoluteLogHeight (H_conj.coeffVec p / H_conj.coeffVec q₀) ≤
        2 * (C_Hconj * X_bnd) := by linarith only [hdiv, h1, h2]
    calc
      absoluteLogHeight (x_rat p)
        ≤ 2 * (Module.finrank ℚ L : ℝ) *
            absoluteLogHeight (H_conj.coeffVec p / H_conj.coeffVec q₀) := hbc
      _ ≤ (2 * (nL_max : ℝ)) * (2 * (C_Hconj * X_bnd)) :=
          mul_le_mul (by linarith only [hnL_cast_le]) hsum2 (absoluteLogHeight_nonneg _)
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      _ = 4 * (nL_max : ℝ) * (C_Hconj * X_bnd) := by ring
  -- Step 6: Minkowski class-number-free projective scaling over `K`
  have : Nonempty (Fin (N + 1) × MonomIdx N d) :=
    ⟨(0, ⟨Finsupp.single 0 d, by simp [Finsupp.degree_single]⟩)⟩
  obtain ⟨lam, hlam_ne, hlam_int, hlam_ht⟩ :=
    exists_integral_projective_scale_height_le x_rat
  let s_scale : K := lam / F_K'.coeffVec q₀
  have hs_ne : s_scale ≠ 0 := div_ne_zero hlam_ne hq₀
  let F_int : HomogEndo K N d := F_K'.smul s_scale
  have hFint_coeff : ∀ p, F_int.coeffVec p = lam * x_rat p := by
    intro p
    dsimp only [F_int, s_scale, x_rat]
    rw [HomogEndo.coeffVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨A_K, hAK_unit, F_int, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hq := congrFun h0 q₀
    rw [hFint_coeff q₀] at hq
    simp only [x_rat, div_self hq₀, mul_one, Pi.zero_apply] at hq
    exact hlam_ne hq
  · exact ⟨Units.mk0 s_scale hs_ne, fun i => rfl⟩
  · intro p v
    rw [hFint_coeff p]
    exact hlam_int p v
  · intro p
    rw [hFint_coeff p]
    have h1 := hlam_ht p
    have hnK_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast finrank_rat_pos K
    have hlogDK_div :
        Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ X_bnd := by
      have ha : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ Real.log D_K :=
        div_le_self (Real.log_nonneg hDK_ge1) (by linarith only [hnK_ge1])
      have hb : Real.log D_K ≤ D_K := by
        have hsub := Real.log_le_sub_one_of_pos hDK_pos; linarith only [hsub]
      have hc : D_K ≤ D_K ^ ((n.factorial : ℝ) + ε) := by
        conv_lhs => rw [← Real.rpow_one D_K]
        refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
        have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        linarith only [hfac1, hε]
      have hd_x : D_K ^ ((n.factorial : ℝ) + ε) ≤ X_bnd := by
        dsimp only [X_bnd]
        have hns1 : 1 ≤ N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) :=
          Real.one_le_rpow hNS_ge1 (add_nonneg (Nat.cast_nonneg _) hε.le)
        exact le_mul_of_one_le_right (Real.rpow_nonneg hDK_pos.le _) hns1
      linarith only [ha, hb, hc, hd_x]
    have hcard_p : (Fintype.card (Fin (N + 1) × MonomIdx N d) : ℝ) ≤ (M_dim : ℝ) := by
      have hc : Fintype.card (Fin (N + 1) × MonomIdx N d) ≤ M_dim := by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul_left (N + 1) (card_monomIdx_le N d)
      exact_mod_cast hc
    have hsum_rat :
        (∑ j : Fin (N + 1) × MonomIdx N d, absoluteLogHeight (x_rat j)) ≤
          (M_dim : ℝ) * (4 * (nL_max : ℝ) * (C_Hconj * X_bnd)) := by
      calc
        (∑ j : Fin (N + 1) × MonomIdx N d, absoluteLogHeight (x_rat j))
          ≤ ∑ _j : Fin (N + 1) × MonomIdx N d, (4 * (nL_max : ℝ) * (C_Hconj * X_bnd)) :=
            Finset.sum_le_sum fun j _ => hx_rat_ht j
        _ = (Fintype.card (Fin (N + 1) × MonomIdx N d) : ℝ) *
              (4 * (nL_max : ℝ) * (C_Hconj * X_bnd)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M_dim : ℝ) * (4 * (nL_max : ℝ) * (C_Hconj * X_bnd)) :=
            mul_le_mul_of_nonneg_right hcard_p
              (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                (mul_nonneg hCHconj_nn hX_pos.le))
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlog3_X := le_mul_of_one_le_right hlog3_nn hX_ge1
    change absoluteLogHeight (lam * x_rat p) ≤
      Real.log 3 + Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) +
        2 * ∑ j, absoluteLogHeight (x_rat j) at h1
    have hstep1 :
        absoluteLogHeight (lam * x_rat p) ≤
          Real.log 3 + X_bnd +
            2 * ((M_dim : ℝ) * (4 * (nL_max : ℝ) * (C_Hconj * X_bnd))) :=
      h1.trans (add_le_add
        (add_le_add le_rfl hlogDK_div)
        (mul_le_mul_of_nonneg_left hsum_rat (by norm_num)))
    have hstep2 :
        Real.log 3 + X_bnd +
          2 * ((M_dim : ℝ) * (4 * (nL_max : ℝ) * (C_Hconj * X_bnd))) ≤
          C_dyn * X_bnd := by
      have hring :
          C_dyn * X_bnd =
            Real.log 3 * X_bnd + X_bnd +
              2 * ((M_dim : ℝ) * (4 * (nL_max : ℝ) * (C_Hconj * X_bnd))) + X_bnd := by
        dsimp only [C_dyn]; ring
      rw [hring]
      exact le_add_of_le_of_nonneg
        (add_le_add (add_le_add hlog3_X le_rfl) le_rfl) hX_pos.le
    have hstep3 :
        C_dyn * X_bnd =
          C_dyn * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
              (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
      change C_dyn * (D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)) =
        C_dyn * D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)
      rw [mul_assoc]
    exact hstep3 ▸ (hstep1.trans hstep2)

/-- **Northcott Finiteness of $\mathrm{PGL}_{N+1}(K)$-Conjugacy Classes on $\mathbb{P}^N_K$ (Coprime Case)**:
For every fixed number field $K$ (`[K : ℚ] ≤ d_max`) and finite set of places $S$ of $K$, there
exists a finite set `RepSet : Finset (HomogEndo K N d)` of $\mathcal{O}_K$-integral homogeneous
models such that every degree-$d$ endomorphism $F$ satisfying the hypotheses of
`higher_dim_effective_dynamical_shafarevich` is $\mathrm{PGL}_{N+1}(K)$-conjugate
(`HomogEndo.PGLConjEquiv F F_int`) to an element `F_int ∈ RepSet`. -/
theorem finite_pgl_conjugacy_classes_higher_dim_dynamical_shafarevich
    {N d n : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hn : N + 2 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε)
    (K : Type*) [Field K] [NumberField K] (hdeg_K : Module.finrank ℚ K ≤ d_max)
    (S : Finset (FinitePlace K)) :
    ∃ RepSet : Finset (HomogEndo K N d),
      (∀ F_int ∈ RepSet,
        F_int.coeffVec ≠ 0 ∧
        ∀ p : Fin (N + 1) × MonomIdx N d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
      ∀ {E : Type*} [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
        (F : HomogEndo K N d) (_hF_ne : F.coeffVec ≠ 0)
        (Q : Fin n → Fin (N + 1) → E)
        {m : ℕ} (src tgt : Fin m → Fin n)
        (hQ_glp : FamilyInGeneralLinearPosition Q)
        (hQ_gal : IsGaloisInvariantProjectiveFamily K Q)
        (_hQ_good : HasLinearGoodReductionOutside K S Q)
        (_hF_map : ∀ r : Fin m,
          ProjEquiv ((F.map (algebraMap K E)).eval (Q (src r))) (Q (tgt r)))
        (_hF_corank : ∀ w : Fin (N + 1) × MonomIdx N d → E,
          collinMatrix (fun r => Q (src r)) (fun r => Q (tgt r)) *ᵥ w = 0 →
            ∃ c : E, w = c • (F.map (algebraMap K E)).coeffVec)
        (_h_bezout : Nat.Coprime (d - 1) (N + 1) ∨
          ∃ O : Finset (Fin n),
            (∀ σ_E : Gal(E/K), ∀ r ∈ O,
              galPermHom hN (by omega) hQ_glp hQ_gal σ_E r ∈ O) ∧
            Nat.Coprime O.card (N + 1)),
        ∃ F_int ∈ RepSet, HomogEndo.PGLConjEquiv F F_int := by
  obtain ⟨C_dyn, _, hdyn⟩ :=
    higher_dim_effective_dynamical_shafarevich hN hd hn d_max hε
  let B_ht : ℝ :=
    C_dyn * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
        (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hS_coord : { x : K | absoluteLogHeight x ≤ B_ht }.Finite := by
    have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
    have hsub : { x : K | absoluteLogHeight x ≤ B_ht } ⊆
        { x : K | Height.logHeight₁ x ≤ B_ht * (Module.finrank ℚ K : ℝ) } := by
      intro x hx
      unfold absoluteLogHeight at hx
      exact (div_le_iff₀ hnK_pos).mp hx
    exact (NumberField.finite_setOfPred_logHeight₁_le K
      (B_ht * (Module.finrank ℚ K : ℝ))).subset hsub
  have hS_vec :
      { v : Fin (N + 1) × MonomIdx N d → K | ∀ p, absoluteLogHeight (v p) ≤ B_ht }.Finite := by
    have heq :
        { v : Fin (N + 1) × MonomIdx N d → K | ∀ p, absoluteLogHeight (v p) ≤ B_ht } =
          Set.pi Set.univ (fun _ => { x : K | absoluteLogHeight x ≤ B_ht }) := by
      ext v; simp
    rw [heq]
    exact Set.Finite.pi fun _ => hS_coord
  have hS_endo :
      { F_int : HomogEndo K N d |
        F_int.coeffVec ≠ 0 ∧
        (∀ p : Fin (N + 1) × MonomIdx N d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
        (∀ p : Fin (N + 1) × MonomIdx N d, absoluteLogHeight (F_int.coeffVec p) ≤ B_ht) }.Finite := by
    refine (hS_vec.image HomogEndo.ofCoeffVec).subset ?_
    intro F_int hF
    exact ⟨F_int.coeffVec, hF.2.2, F_int.ofCoeffVec_coeffVec⟩
  refine ⟨hS_endo.toFinset, ?_, ?_⟩
  · intro F_int hmem
    have h := hS_endo.mem_toFinset.mp hmem
    exact ⟨h.1, h.2.1⟩
  · intro E _ _ _ _ F hF_ne Q m src tgt hQ_glp hQ_gal hQ_good hF_map hF_corank h_bezout
    obtain ⟨A_K, hAK, F_int, hFint_ne, hproj, hint, hht⟩ :=
      hdyn hdeg_K S F hF_ne Q src tgt hQ_glp hQ_gal hQ_good hF_map hF_corank h_bezout
    refine ⟨F_int, hS_endo.mem_toFinset.mpr ⟨hFint_ne, hint, hht⟩, ⟨A_K, hAK, hproj⟩⟩

/-- **Effective Dynamical Shafarevich under JKLM Degree-$2d$ Hypersurface Non-Containment (Coprime Case)**:
Specializes `higher_dim_effective_dynamical_shafarevich` directly to Juul–Krieger–Looper–Mavraki
triples $(F, X, Y)$ (*Proc. Amer. Math. Soc.* **153**(8), May 2025, Definition 1.8 & Theorem 1.9),
where $F$ defines a basepoint-free projective morphism (`(F.map (algebraMap K E)).HasNoBasepointsOver Ω`,
`[IsAlgClosed Ω]`) and $Y = \{Q_{\mathrm{src}(r)}\}$ is not contained in any hypersurface of
degree $2d$ (`NotContainedInDegreeHypersurface (2 * d) (fun r => Q (src r))`), deriving corank-1
collinearity automatically via `jklm_hypersurface_noncontainment_corank_one`. -/
theorem jklm_higher_dim_effective_dynamical_shafarevich_coprime
    {N d n : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hn : N + 2 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_dyn : ℝ, 0 < C_dyn ∧
      ∀ {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
        [Algebra K E] [IsGalois K E],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (F : HomogEndo K N d)
          (_hF_morph : (F.map (algebraMap K E)).HasNoBasepointsOver (AlgebraicClosure E))
          (Q : Fin n → Fin (N + 1) → E)
          {m : ℕ} (src tgt : Fin m → Fin n)
          (hQ_glp : FamilyInGeneralLinearPosition Q)
          (hQ_gal : IsGaloisInvariantProjectiveFamily K Q)
          (_hQ_good : HasLinearGoodReductionOutside K S Q)
          (_hF_map : ∀ r : Fin m,
            ProjEquiv ((F.map (algebraMap K E)).eval (Q (src r))) (Q (tgt r)))
          (_hY_hyp : NotContainedInDegreeHypersurface (2 * d) (fun r => Q (src r)))
          (_h_bezout : Nat.Coprime (d - 1) (N + 1) ∨
            ∃ O : Finset (Fin n),
              (∀ σ_E : Gal(E/K), ∀ r ∈ O,
                galPermHom hN (by omega) hQ_glp hQ_gal σ_E r ∈ O) ∧
              Nat.Coprime O.card (N + 1)),
          ∃ (A_K : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (hAK : IsUnit A_K.det)
            (F_int : HomogEndo K N d),
            F_int.coeffVec ≠ 0 ∧
            HomogEndo.ProjEquiv (F.conj A_K hAK) F_int ∧
            (∀ p : Fin (N + 1) × MonomIdx N d, ∀ v : FinitePlace K,
              v (F_int.coeffVec p) ≤ 1) ∧
            (∀ p : Fin (N + 1) × MonomIdx N d,
              absoluteLogHeight (F_int.coeffVec p) ≤
                C_dyn * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((n.factorial - 1 : ℕ) : ℝ) + ε)) := by
  obtain ⟨C_dyn, hCdyn_pos, hdyn⟩ :=
    higher_dim_effective_dynamical_shafarevich hN hd hn d_max hε
  refine ⟨C_dyn, hCdyn_pos, ?_⟩
  intro K E _ _ _ _ _ _ hdeg_K S F hF_morph Q m src tgt hQ_glp hQ_gal hQ_good hF_map hY_hyp h_bezout
  obtain ⟨hFE_ne, hF_corank⟩ :=
    jklm_hypersurface_noncontainment_corank_one (Ω := AlgebraicClosure E) hN
      (F.map (algebraMap K E)) hF_morph (fun r => Q (src r)) (fun r => Q (tgt r)) hF_map hY_hyp
  have hF_ne : F.coeffVec ≠ 0 := by
    intro h0
    apply hFE_ne
    ext p
    have hp : F.coeffVec p = 0 := congrFun h0 p
    rw [HomogEndo.coeffVec_map]
    change algebraMap K E (F.coeffVec p) = 0
    rw [hp, map_zero]
  exact hdyn hdeg_K S F hF_ne Q src tgt hQ_glp hQ_gal hQ_good hF_map hF_corank h_bezout

set_option maxHeartbeats 800000 in
/-- **Unconditional Galois-Field Effective Dynamical Shafarevich for JKLM Triples (All $N \ge 1, d \ge 2$)**:
With **no** parity or coprimality hypothesis on $(d, N)$ or orbit sizes, for every JKLM triple
$(F, X, Y)$ ($F$ basepoint-free over `AlgebraicClosure E`, $Y = \{Q_{\mathrm{src}(r)}\}$ not
contained in any hypersurface of degree $2d$), over the minimal Galois field of definition
$L = E^{\ker \mathrm{galPermHom}}$ ($[L : K] \le n!$, unramified outside $S$), $F$ is
$\mathrm{PGL}_{N+1}(L)$-conjugate to a nonzero $\mathcal{O}_L$-integral model $G_{\mathrm{int}}$
whose coefficients satisfy the class-number-free and regulator-free polynomial Weil height bound
$$h(G_{\mathrm{int}, p}) \le C_{\mathrm{gal}} \cdot |\mathrm{discr}(K)|^{n! + \varepsilon}
  \cdot \left(\prod_{v \in S} N(v)\right)^{n! - 1 + \varepsilon}.$$ -/
theorem unconditional_galois_field_jklm_dynamical_shafarevich
    {N d n : ℕ} (hN : 1 ≤ N) (_hd : 2 ≤ d) (hn : N + 2 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_gal : ℝ, 0 < C_gal ∧
      ∀ {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
        [Algebra K E] [IsGalois K E],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (F : HomogEndo K N d)
          (_hF_morph : (F.map (algebraMap K E)).HasNoBasepointsOver (AlgebraicClosure E))
          (Q : Fin n → Fin (N + 1) → E)
          {m : ℕ} (src tgt : Fin m → Fin n)
          (hQ_glp : FamilyInGeneralLinearPosition Q)
          (hQ_gal : IsGaloisInvariantProjectiveFamily K Q)
          (_hQ_good : HasLinearGoodReductionOutside K S Q)
          (_hF_map : ∀ r : Fin m,
            ProjEquiv ((F.map (algebraMap K E)).eval (Q (src r))) (Q (tgt r)))
          (_hY_hyp : NotContainedInDegreeHypersurface (2 * d) (fun r => Q (src r))),
          let L := IntermediateField.fixedField
            (galPermHom hN (by omega : N + 1 ≤ n) hQ_glp hQ_gal).ker
          Module.finrank K L ≤ n.factorial ∧
          ∃ (Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) L) (hΨ : IsUnit Ψ.det)
            (G_int : HomogEndo L N d),
            G_int.coeffVec ≠ 0 ∧
            HomogEndo.ProjEquiv ((F.map (algebraMap K L)).conj Ψ hΨ) G_int ∧
            (∀ p : Fin (N + 1) × MonomIdx N d, ∀ v : FinitePlace L,
              v (G_int.coeffVec p) ≤ 1) ∧
            (∀ p : Fin (N + 1) × MonomIdx N d,
              absoluteLogHeight (G_int.coeffVec p) ≤
                C_gal * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((n.factorial - 1 : ℕ) : ℝ) + ε)) := by
  obtain ⟨C_frame, hC_frame_pos, hframe⟩ :=
    exists_galois_field_of_definition_and_normalized_frame_bound hN hn d_max hε
  let nL_max : ℕ := n.factorial * max d_max 1
  let M_dim : ℕ := (N + 1) * (d + 1) ^ (N + 1)
  let A_G : ℝ := ((M_dim.factorial : ℝ) * (M_dim : ℝ)) * ((d : ℝ) + 1)
  let B_G : ℝ := Real.log (M_dim.factorial : ℝ)
  let C_G : ℝ := A_G * C_frame + B_G
  let C_DL : ℝ :=
    (n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) +
      (n.factorial : ℝ) + (n.factorial : ℝ)
  let C_gal : ℝ := Real.log 3 + C_DL + 2 * (M_dim : ℝ) * C_G + 1
  have hBG_nn : 0 ≤ B_G := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos M_dim)
  have hCG_nn : 0 ≤ C_G := by dsimp only [C_G, A_G]; positivity
  have hCDL_nn : 0 ≤ C_DL := by
    dsimp only [C_DL]
    have h1 : 0 ≤ Real.log (n.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    positivity
  have hCgal_pos : 0 < C_gal := by
    dsimp only [C_gal]
    have h1 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C_gal, hCgal_pos, ?_⟩
  intro K E _ _ _ _ _ _ hdeg_K S F hF_morph Q m src tgt hQ_glp hQ_gal hQ_good hF_map hY_hyp L
  have hn1 : N + 1 ≤ n := by omega
  obtain ⟨hFE_ne, hF_corank⟩ :=
    jklm_hypersurface_noncontainment_corank_one (Ω := AlgebraicClosure E) hN
      (F.map (algebraMap K E)) hF_morph (fun r => Q (src r)) (fun r => Q (tgt r)) hF_map hY_hyp
  obtain ⟨hdeg_KL, hdiscr_L, Ψ, P_norm, hΨ_unit, hP_glp, _, hP_proj_E, _, hP_ht⟩ :=
    hframe hdeg_K S Q hQ_glp hQ_gal hQ_good
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hcast : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hcast
  let X_bnd : ℝ := D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hX_ge1 : (1 : ℝ) ≤ X_bnd :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (add_nonneg (Nat.cast_nonneg _) hε.le))
      (Real.one_le_rpow hNS_ge1 (add_nonneg (Nat.cast_nonneg _) hε.le))
  have hX_pos : 0 < X_bnd := zero_lt_one.trans_le hX_ge1
  let H_P : ℝ := C_frame * X_bnd
  have hHP_nn : 0 ≤ H_P := mul_nonneg hC_frame_pos.le hX_pos.le
  have hP_ht' : ∀ r i, absoluteLogHeight (P_norm r i) ≤ H_P := by
    intro r i; simpa only [H_P, X_bnd, D_K, N_S, mul_assoc] using hP_ht r i
  let F_L : HomogEndo L N d := F.map (algebraMap K L)
  let G : HomogEndo L N d := F_L.conj Ψ hΨ_unit
  have hΨ_inv_unit : IsUnit (Ψ⁻¹).det := by
    have h1 : Ψ.det * (Ψ⁻¹).det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hΨ_unit, Matrix.det_one]
    exact IsUnit.of_mul_eq_one_right _ h1
  have hcomp_KLE : (algebraMap L E).comp (algebraMap K L) = algebraMap K E := by
    ext x; rfl
  have hG_ne : G.coeffVec ≠ 0 := by
    intro h0
    have hG_coords0 : ∀ i, G.coords i = 0 := by
      intro i
      have hG_eq : G = HomogEndo.ofCoeffVec 0 := by
        rw [← h0, HomogEndo.ofCoeffVec_coeffVec]
      rw [hG_eq]; dsimp only [HomogEndo.ofCoeffVec]; simp
    have hFL_eq : G.conj Ψ⁻¹ hΨ_inv_unit = F_L := by
      dsimp only [G]
      rw [HomogEndo.conj_conj]
      have hmul1 : Ψ * Ψ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hΨ_unit
      have h1 : F_L.conj (Ψ * Ψ⁻¹) (by rw [Matrix.det_mul]; exact hΨ_unit.mul hΨ_inv_unit) =
          F_L.conj 1 (by simp) := by congr 1
      rw [h1]
      apply HomogEndo.ext; intro i
      dsimp only [HomogEndo.conj]
      have hlin1 :
          (fun k : Fin (N + 1) =>
            ∑ l : Fin (N + 1),
              MvPolynomial.C ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) L) k l) *
                MvPolynomial.X l) = MvPolynomial.X := by
        ext k; simp [Matrix.one_apply]
      have hinv1 : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) L)⁻¹ = 1 := by simp
      simp_rw [hinv1, hlin1, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply,
        apply_ite MvPolynomial.C, MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
      simp
    have hFL_coords0 : ∀ i, F_L.coords i = 0 := by
      intro i; rw [← hFL_eq]; simp [HomogEndo.conj, hG_coords0]
    apply hFE_ne
    ext ⟨i, e⟩
    have hFE_map : F.map (algebraMap K E) = F_L.map (algebraMap L E) := by
      dsimp only [F_L]; rw [HomogEndo.map_map, hcomp_KLE]
    rw [hFE_map, HomogEndo.coeffVec_map]
    change algebraMap L E (F_L.coeffVec (i, e)) = 0
    have h1 : F_L.coeffVec (i, e) = 0 := by
      dsimp only [HomogEndo.coeffVec]; rw [hFL_coords0 i]; simp
    rw [h1, map_zero]
  have hG_eval_proj : ∀ r : Fin m, ProjEquiv (G.eval (P_norm (src r))) (P_norm (tgt r)) := by
    intro r
    have hΨE_unit : IsUnit ((algebraMap L E).mapMatrix Ψ).det := by
      rw [← RingHom.map_det]; exact hΨ_unit.map (algebraMap L E)
    have hG_mapE :
        G.map (algebraMap L E) =
          (F.map (algebraMap K E)).conj ((algebraMap L E).mapMatrix Ψ) hΨE_unit := by
      dsimp only [G, F_L]
      rw [HomogEndo.map_conj, HomogEndo.map_map, hcomp_KLE]
    rcases hP_proj_E (src r) with ⟨cr, hcr⟩
    rcases hP_proj_E (tgt r) with ⟨cπ, hcπ⟩
    have hFE_eval :
        ProjEquiv
          ((F.map (algebraMap K E)).eval (fun j => algebraMap L E ((Ψ *ᵥ P_norm (src r)) j)))
          (fun j => algebraMap L E ((Ψ *ᵥ P_norm (tgt r)) j)) := by
      rw [hcr, HomogEndo.eval_smul_vec]
      have hu_d : IsUnit (cr.1 ^ d) := IsUnit.pow d cr.isUnit
      have h1 :
          ProjEquiv ((F.map (algebraMap K E)).eval (Q (src r)))
            ((cr.1 ^ d) • (F.map (algebraMap K E)).eval (Q (src r))) :=
        ⟨hu_d.unit, rfl⟩
      exact h1.symm.trans ((hF_map r).trans ⟨cπ, hcπ⟩)
    have hmul_map :
        ((algebraMap L E).mapMatrix Ψ) *ᵥ (fun j => algebraMap L E (P_norm (src r) j)) =
          fun j => algebraMap L E ((Ψ *ᵥ P_norm (src r)) j) := by
      ext j; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hmul_map_π :
        ((algebraMap L E).mapMatrix Ψ) *ᵥ (fun j => algebraMap L E (P_norm (tgt r) j)) =
          fun j => algebraMap L E ((Ψ *ᵥ P_norm (tgt r)) j) := by
      ext j; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hE_proj :
        ProjEquiv (fun j => algebraMap L E (G.eval (P_norm (src r)) j))
          (fun j => algebraMap L E (P_norm (tgt r) j)) := by
      rw [← HomogEndo.eval_map, hG_mapE, HomogEndo.eval_conj, hmul_map]
      have h2 := ProjEquiv.mulVec ((algebraMap L E).mapMatrix Ψ)⁻¹ hFE_eval
      rw [← hmul_map_π, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨE_unit,
        Matrix.one_mulVec] at h2
      exact h2
    rcases hE_proj with ⟨cE, hcE⟩
    have hPπ_ne : P_norm (tgt r) ≠ 0 := ne_zero_of_generalLinearPosition hn1 hP_glp (tgt r)
    have hex_j : ∃ j₀ : Fin (N + 1), P_norm (tgt r) j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hPπ_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hGe_ne : G.eval (P_norm (src r)) j₀ ≠ 0 := by
      intro h0
      have hj := congrFun hcE j₀
      simp only [Pi.smul_apply, smul_eq_mul, h0, map_zero, mul_zero] at hj
      exact hj₀ ((algebraMap L E).injective (hj.trans (map_zero _).symm))
    let cL : L := P_norm (tgt r) j₀ / G.eval (P_norm (src r)) j₀
    have hcL_map : algebraMap L E cL = cE.1 := by
      dsimp only [cL]; rw [map_div₀]
      have hj := congrFun hcE j₀
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      have hm_ne : algebraMap L E (G.eval (P_norm (src r)) j₀) ≠ 0 :=
        (map_ne_zero (algebraMap L E)).mpr hGe_ne
      rw [hj, mul_div_cancel_right₀ _ hm_ne]
    have hcL_ne : cL ≠ 0 := by
      intro h0
      have hm : algebraMap L E cL = 0 := by rw [h0, map_zero]
      rw [hcL_map] at hm
      exact cE.ne_zero hm
    refine ⟨Units.mk0 cL hcL_ne, ?_⟩
    funext j
    apply (algebraMap L E).injective
    have hj := congrFun hcE j
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Units.val_mk0, hcL_map] at hj ⊢
    exact hj
  have hG_ker :
      collinMatrix (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) *ᵥ G.coeffVec = 0 :=
    collinMatrix_mulVec_coeffVec
      (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) G hG_eval_proj
  have hG_corank : ∀ w : Fin (N + 1) × MonomIdx N d → L,
      collinMatrix (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) *ᵥ w = 0 →
        ∃ c : L, w = c • G.coeffVec := by
    intro w hw
    let Hw : HomogEndo L N d := HomogEndo.ofCoeffVec w
    have hHw_par : ∀ r : Fin m, ∃ t : L, Hw.eval (P_norm (src r)) = t • P_norm (tgt r) := by
      intro r
      have hPπ_ne : P_norm (tgt r) ≠ 0 := ne_zero_of_generalLinearPosition hn1 hP_glp (tgt r)
      have hex_k : ∃ k₀ : Fin (N + 1), P_norm (tgt r) k₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hPπ_ne (funext hall)
      obtain ⟨k₀, hk₀⟩ := hex_k
      refine ⟨Hw.eval (P_norm (src r)) k₀ / P_norm (tgt r) k₀, ?_⟩
      funext j
      have hrow := congrFun hw (r, j, k₀)
      have heval_w : ∀ a : Fin (N + 1),
          ∑ e : MonomIdx N d, w (a, e) * (∏ l : Fin (N + 1), (P_norm (src r) l) ^ (e.1 l)) =
            Hw.eval (P_norm (src r)) a := by
        intro a
        have hw_eq : w = Hw.coeffVec := (HomogEndo.coeffVec_ofCoeffVec w).symm
        rw [hw_eq]
        dsimp only [HomogEndo.eval]
        conv_rhs => rw [Hw.coords_eq_sum_coeffVec a]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      simp only [Matrix.mulVec, dotProduct, collinMatrix, Matrix.of_apply, Pi.zero_apply,
        Fintype.sum_prod_type] at hrow
      simp_rw [sub_mul, Finset.sum_sub_distrib] at hrow
      have haux : ∀ (a b : Fin (N + 1)),
          (∑ x : Fin (N + 1), ∑ y : MonomIdx N d,
            (if x = a then P_norm (tgt r) b * ∏ l, P_norm (src r) l ^ y.1 l else 0) * w (x, y)) =
            P_norm (tgt r) b * Hw.eval (P_norm (src r)) a := by
        intro a b
        have hite : ∀ x : Fin (N + 1),
            (∑ y : MonomIdx N d,
              (if x = a then P_norm (tgt r) b * ∏ l, P_norm (src r) l ^ y.1 l else 0) * w (x, y)) =
              if x = a then
                ∑ y : MonomIdx N d, (P_norm (tgt r) b * ∏ l, P_norm (src r) l ^ y.1 l) * w (a, y)
              else 0 := by
          intro x; by_cases hx : x = a <;> simp [hx]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ a]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hmul :
            (∑ y : MonomIdx N d, (P_norm (tgt r) b * ∏ l, P_norm (src r) l ^ y.1 l) * w (a, y)) =
              P_norm (tgt r) b * ∑ y : MonomIdx N d, w (a, y) * ∏ l, P_norm (src r) l ^ y.1 l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [hmul, heval_w a]
      rw [haux j k₀, haux k₀ j] at hrow
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hk₀]
      linear_combination hrow
    let HE : HomogEndo E N d := (Hw.conj Ψ⁻¹ hΨ_inv_unit).map (algebraMap L E)
    have hHE_par : ∀ r : Fin m, ∃ s : E, HE.eval (Q (src r)) = s • Q (tgt r) := by
      intro r
      rcases hP_proj_E (src r) with ⟨cr, hcr⟩
      rcases hP_proj_E (tgt r) with ⟨cπ, hcπ⟩
      obtain ⟨tr, htr⟩ := hHw_par r
      have hQr : Q (src r) = cr⁻¹.1 • (fun j => algebraMap L E ((Ψ *ᵥ P_norm (src r)) j)) := by
        ext j; have hj := congrFun hcr j
        simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [hj, ← mul_assoc, Units.inv_mul, one_mul]
      have hΨ_inv_inv : (Ψ⁻¹)⁻¹ = Ψ := by
        have hu : IsUnit Ψ⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr hΨ_inv_unit
        apply hu.mul_left_cancel
        rw [Matrix.mul_nonsing_inv _ hΨ_inv_unit, Matrix.nonsing_inv_mul _ hΨ_unit]
      have hHE_eval :
          HE.eval (fun j => algebraMap L E ((Ψ *ᵥ P_norm (src r)) j)) =
            (algebraMap L E tr * cπ.1) • Q (tgt r) := by
        dsimp only [HE]
        rw [HomogEndo.eval_map, HomogEndo.eval_conj, hΨ_inv_inv, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hΨ_unit, Matrix.one_mulVec, htr, Matrix.mulVec_smul]
        ext j
        have hj := congrFun hcπ j
        simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hj ⊢
        rw [hj]
        ring
      refine ⟨(cr⁻¹.1 ^ d) * (algebraMap L E tr * cπ.1), ?_⟩
      rw [hQr, HomogEndo.eval_smul_vec, hHE_eval, smul_smul]
    have hHE_ker : collinMatrix (fun r => Q (src r)) (fun r => Q (tgt r)) *ᵥ HE.coeffVec = 0 := by
      ext ⟨r, j, k⟩
      obtain ⟨sr, hsr⟩ := hHE_par r
      have hHEj : HE.eval (Q (src r)) j = sr * Q (tgt r) j := congrFun hsr j
      have hHEk : HE.eval (Q (src r)) k = sr * Q (tgt r) k := congrFun hsr k
      have heval : ∀ a : Fin (N + 1),
          ∑ e : MonomIdx N d, HE.coeffVec (a, e) * (∏ l : Fin (N + 1), (Q (src r) l) ^ (e.1 l)) =
            HE.eval (Q (src r)) a := by
        intro a
        dsimp only [HomogEndo.eval]
        conv_rhs => rw [HE.coords_eq_sum_coeffVec a]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      simp only [Matrix.mulVec, dotProduct, collinMatrix, Matrix.of_apply, Pi.zero_apply,
        Fintype.sum_prod_type]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have haux : ∀ (a b : Fin (N + 1)),
          (∑ x : Fin (N + 1), ∑ y : MonomIdx N d,
            (if x = a then Q (tgt r) b * ∏ l, Q (src r) l ^ y.1 l else 0) * HE.coeffVec (x, y)) =
            Q (tgt r) b * HE.eval (Q (src r)) a := by
        intro a b
        have hite : ∀ x : Fin (N + 1),
            (∑ y : MonomIdx N d,
              (if x = a then Q (tgt r) b * ∏ l, Q (src r) l ^ y.1 l else 0) * HE.coeffVec (x, y)) =
              if x = a then
                ∑ y : MonomIdx N d, (Q (tgt r) b * ∏ l, Q (src r) l ^ y.1 l) * HE.coeffVec (a, y)
              else 0 := by
          intro x; by_cases hx : x = a <;> simp [hx]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ a]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hmul :
            (∑ y : MonomIdx N d, (Q (tgt r) b * ∏ l, Q (src r) l ^ y.1 l) * HE.coeffVec (a, y)) =
              Q (tgt r) b * ∑ y : MonomIdx N d, HE.coeffVec (a, y) * ∏ l, Q (src r) l ^ y.1 l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [hmul, heval a]
      rw [haux j k, haux k j, hHEj, hHEk]
      ring
    obtain ⟨cE, hcE⟩ := hF_corank HE.coeffVec hHE_ker
    have hHE_eq : HE = (F.map (algebraMap K E)).smul cE := by
      rw [← HE.ofCoeffVec_coeffVec, hcE, HomogEndo.ofCoeffVec_smul,
        HomogEndo.ofCoeffVec_coeffVec]
    have hΨE_unit : IsUnit ((algebraMap L E).mapMatrix Ψ).det := by
      rw [← RingHom.map_det]; exact hΨ_unit.map (algebraMap L E)
    have hconj_back :
        HE.conj ((algebraMap L E).mapMatrix Ψ) hΨE_unit = Hw.map (algebraMap L E) := by
      dsimp only [HE]
      have hΨ_invE_unit : IsUnit ((algebraMap L E).mapMatrix Ψ⁻¹).det := by
        rw [← RingHom.map_det]; exact hΨ_inv_unit.map (algebraMap L E)
      rw [HomogEndo.map_conj, HomogEndo.conj_conj]
      have hprod1 : ((algebraMap L E).mapMatrix Ψ⁻¹) * ((algebraMap L E).mapMatrix Ψ) = 1 := by
        rw [← map_mul, Matrix.nonsing_inv_mul _ hΨ_unit, map_one]
      have hconj1 : ∀ H_e : HomogEndo E N d,
          H_e.conj (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E) (by simp) = H_e := by
        intro H_e
        apply HomogEndo.ext; intro i
        dsimp only [HomogEndo.conj]
        have hlin1 :
            (fun k : Fin (N + 1) =>
              ∑ l : Fin (N + 1),
                MvPolynomial.C ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E) k l) *
                  MvPolynomial.X l) = MvPolynomial.X := by
          ext k; simp [Matrix.one_apply]
        have hinv1 : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E)⁻¹ = 1 := by simp
        simp_rw [hinv1, hlin1, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply,
          apply_ite MvPolynomial.C, MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
        simp
      have hcongr :
          (Hw.map (algebraMap L E)).conj
            (((algebraMap L E).mapMatrix Ψ⁻¹) * ((algebraMap L E).mapMatrix Ψ))
            (by rw [Matrix.det_mul]; exact hΨ_invE_unit.mul hΨE_unit) =
          (Hw.map (algebraMap L E)).conj 1 (by simp) := by
        congr 1
      rw [hcongr, hconj1]
    have hG_mapE :
        G.map (algebraMap L E) =
          (F.map (algebraMap K E)).conj ((algebraMap L E).mapMatrix Ψ) hΨE_unit := by
      dsimp only [G, F_L]
      rw [HomogEndo.map_conj, HomogEndo.map_map, hcomp_KLE]
    have hHw_mapE : Hw.map (algebraMap L E) = (G.map (algebraMap L E)).smul cE := by
      rw [← hconj_back, hHE_eq, HomogEndo.smul_conj, ← hG_mapE]
    have hex_p0 : ∃ p₀, G.coeffVec p₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hG_ne (funext hall)
    obtain ⟨p₀, hp₀⟩ := hex_p0
    let cL : L := w p₀ / G.coeffVec p₀
    have hw_Hw : w = Hw.coeffVec := (HomogEndo.coeffVec_ofCoeffVec w).symm
    have hcL_map : algebraMap L E cL = cE := by
      dsimp only [cL]; rw [map_div₀]
      have hp := congrFun (congrArg HomogEndo.coeffVec hHw_mapE) p₀
      simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
        smul_eq_mul, ← hw_Hw] at hp
      have hm_ne : algebraMap L E (G.coeffVec p₀) ≠ 0 :=
        (map_ne_zero (algebraMap L E)).mpr hp₀
      rw [hp, mul_div_cancel_right₀ _ hm_ne]
    refine ⟨cL, ?_⟩
    funext p
    apply (algebraMap L E).injective
    have hp := congrFun (congrArg HomogEndo.coeffVec hHw_mapE) p
    simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
      smul_eq_mul, ← hw_Hw, ← hcL_map] at hp
    simpa [map_mul] using hp
  let H_col : ℝ := ((d : ℝ) + 1) * H_P
  have hHcol_nn : 0 ≤ H_col := by dsimp only [H_col]; positivity
  have hcol_ht : ∀ row col,
      absoluteLogHeight
        (collinMatrix (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) row col) ≤ H_col :=
    absoluteLogHeight_collinMatrix_le
      (fun r => P_norm (src r)) (fun r => P_norm (tgt r)) hHP_nn
      (fun r i => hP_ht' (src r) i) (fun r i => hP_ht' (tgt r) i)
  obtain ⟨w₀, hw₀_ne, ⟨μ, hμ_ne, hw₀_eq⟩, hw₀_ht⟩ :=
    exists_cramer_rep_of_corank_one
      (collinMatrix (fun r => P_norm (src r)) (fun r => P_norm (tgt r)))
      G.coeffVec hG_ne hG_ker hG_corank hHcol_nn hcol_ht
  let G₀ : HomogEndo L N d := HomogEndo.ofCoeffVec w₀
  have hG₀_eq : G₀ = G.smul μ := by
    dsimp only [G₀]; rw [hw₀_eq, HomogEndo.ofCoeffVec_smul, HomogEndo.ofCoeffVec_coeffVec]
  have hG₀_coeff : G₀.coeffVec = w₀ := HomogEndo.coeffVec_ofCoeffVec w₀
  have hcard_c_le : Fintype.card (Fin (N + 1) × MonomIdx N d) - 1 ≤ M_dim := by
    have h1 : Fintype.card (Fin (N + 1) × MonomIdx N d) ≤ M_dim := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_left (N + 1) (card_monomIdx_le N d)
    omega
  have hG₀_ht : ∀ p, absoluteLogHeight (G₀.coeffVec p) ≤ C_G * X_bnd := by
    intro p
    rw [hG₀_coeff]
    have h1 := hw₀_ht p
    have hfac_le :
        ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) ≤
          (M_dim.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hcard_c_le
    have hdim_le :
        ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1 : ℕ) : ℝ) ≤ (M_dim : ℝ) := by
      exact_mod_cast hcard_c_le
    have hmul_le :
        (((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) *
            ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1 : ℕ) : ℝ)) * H_col ≤
          A_G * C_frame * X_bnd := by
      have ha :
          ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) *
              ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1 : ℕ) : ℝ) ≤
            (M_dim.factorial : ℝ) * (M_dim : ℝ) :=
        mul_le_mul hfac_le hdim_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hb := mul_le_mul_of_nonneg_right ha hHcol_nn
      dsimp only [A_G, H_col, H_P] at hb ⊢
      linarith only [hb]
    have hlog_le :
        Real.log ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) ≤
          B_G * X_bnd := by
      have hpos : (0 : ℝ) < ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      have hl : Real.log ((Fintype.card (Fin (N + 1) × MonomIdx N d) - 1).factorial : ℝ) ≤ B_G :=
        Real.log_le_log hpos hfac_le
      exact hl.trans (le_mul_of_one_le_right hBG_nn hX_ge1)
    dsimp only [C_G]
    linarith only [h1, hmul_le, hlog_le]
  -- Minkowski class-number-free projective scaling over `L`
  have : Nonempty (Fin (N + 1) × MonomIdx N d) :=
    ⟨(0, ⟨Finsupp.single 0 d, by simp [Finsupp.degree_single]⟩)⟩
  obtain ⟨lam, hlam_ne, hlam_int, hlam_ht⟩ :=
    exists_integral_projective_scale_height_le G₀.coeffVec
  let G_int : HomogEndo L N d := G₀.smul lam
  have hGint_coeff : ∀ p, G_int.coeffVec p = lam * G₀.coeffVec p := by
    intro p; rw [HomogEndo.coeffVec_smul, Pi.smul_apply, smul_eq_mul]
  have hGint_ne : G_int.coeffVec ≠ 0 := by
    intro h0
    apply hw₀_ne
    funext p
    have hp := congrFun h0 p
    rw [hGint_coeff p, hG₀_coeff, Pi.zero_apply] at hp
    exact (mul_eq_zero.mp hp).resolve_left hlam_ne
  have hGint_proj : HomogEndo.ProjEquiv G G_int := by
    have hμlam_ne : μ * lam ≠ 0 := mul_ne_zero hμ_ne hlam_ne
    refine ⟨Units.mk0 (μ * lam) hμlam_ne, fun i => ?_⟩
    dsimp only [G_int, HomogEndo.smul]
    rw [hG₀_eq]; dsimp only [HomogEndo.smul]
    rw [← mul_assoc, ← MvPolynomial.C_mul, mul_comm lam μ]
    rfl
  -- Bound `Real.log |discr L| / (2 * [L : ℚ]) ≤ C_DL * X_bnd`
  have hnL_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by exact_mod_cast finrank_rat_pos L
  have hdiscrL_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscrL_pos : 0 < |(NumberField.discr L : ℝ)| := zero_lt_one.trans_le hdiscrL_ge1
  have hnK_le_max : Module.finrank ℚ K ≤ max d_max 1 := hdeg_K.trans (le_max_left _ _)
  have hnL_le_max : Module.finrank ℚ L ≤ nL_max := by
    rw [← Module.finrank_mul_finrank ℚ K L, Nat.mul_comm]
    exact Nat.mul_le_mul hdeg_KL hnK_le_max
  have hlogDL_div :
      Real.log |(NumberField.discr L : ℝ)| / (2 * (Module.finrank ℚ L : ℝ)) ≤ C_DL * X_bnd := by
    have hdiv_le :
        Real.log |(NumberField.discr L : ℝ)| / (2 * (Module.finrank ℚ L : ℝ)) ≤
          Real.log |(NumberField.discr L : ℝ)| :=
      div_le_self (Real.log_nonneg hdiscrL_ge1) (by linarith only [hnL_ge1])
    have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hpow1_pos : (0 : ℝ) < (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) :=
      pow_pos hfac_pos _
    have hpow2_pos : (0 : ℝ) < D_K ^ n.factorial := pow_pos hDK_pos _
    have hpow3_pos : (0 : ℝ) < N_S ^ n.factorial := pow_pos hNS_pos _
    have hDL_bound :
        |(NumberField.discr L : ℝ)| ≤
          (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) *
            D_K ^ n.factorial * N_S ^ n.factorial := by
      have h1 :
          (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) ≤
            (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) := by
        calc
          (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2)
            ≤ (n.factorial : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdeg_KL) _
          _ ≤ (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) :=
              pow_le_pow_right₀ (by exact_mod_cast Nat.factorial_pos n)
                (Nat.mul_le_mul hdeg_KL (Nat.pow_le_pow_left hnL_le_max 2))
      have h2 : D_K ^ (Module.finrank K L) ≤ D_K ^ n.factorial :=
        pow_le_pow_right₀ hDK_ge1 hdeg_KL
      have h3 : N_S ^ (Module.finrank K L - 1) ≤ N_S ^ n.factorial :=
        pow_le_pow_right₀ hNS_ge1 ((Nat.sub_le _ 1).trans hdeg_KL)
      refine hdiscr_L.trans ?_
      have h12 :
          (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) *
            D_K ^ (Module.finrank K L) ≤
          (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) * D_K ^ n.factorial :=
        mul_le_mul h1 h2 (pow_nonneg hDK_pos.le _) hpow1_pos.le
      exact mul_le_mul h12 h3 (pow_nonneg hNS_pos.le _)
        (mul_nonneg hpow1_pos.le hpow2_pos.le)
    have hlog_le := Real.log_le_log hdiscrL_pos hDL_bound
    rw [Real.log_mul (mul_pos hpow1_pos hpow2_pos).ne' hpow3_pos.ne',
      Real.log_mul hpow1_pos.ne' hpow2_pos.ne',
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog_le
    have hterm1 :
        ((n.factorial * nL_max ^ 2 : ℕ) : ℝ) * Real.log (n.factorial : ℝ) ≤
          ((n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ)) * X_bnd := by
      have ha : ((n.factorial * nL_max ^ 2 : ℕ) : ℝ) =
          (n.factorial : ℝ) * (nL_max : ℝ) ^ 2 := by push_cast; ring
      rw [ha]
      have hlog_nn : 0 ≤ Real.log (n.factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
      exact le_mul_of_one_le_right (by positivity) hX_ge1
    have hDK_le_X : Real.log D_K ≤ X_bnd := by
      have ha : Real.log D_K ≤ D_K := by
        have hs := Real.log_le_sub_one_of_pos hDK_pos; linarith only [hs]
      have hb : D_K ≤ D_K ^ ((n.factorial : ℝ) + ε) := by
        conv_lhs => rw [← Real.rpow_one D_K]
        refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
        have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        linarith only [hfac1, hε]
      have hc : D_K ^ ((n.factorial : ℝ) + ε) ≤ X_bnd :=
        le_mul_of_one_le_right (Real.rpow_nonneg hDK_pos.le _)
          (Real.one_le_rpow hNS_ge1 (add_nonneg (Nat.cast_nonneg _) hε.le))
      linarith only [ha, hb, hc]
    have hNS_le_X : Real.log N_S ≤ X_bnd := by
      have ha : Real.log N_S ≤ N_S := by
        have hs := Real.log_le_sub_one_of_pos hNS_pos; linarith only [hs]
      have hfac_ge2 : 2 ≤ n.factorial := by
        have hn2 : 2 ≤ n := by omega
        exact (show 2 = Nat.factorial 2 from rfl) ▸ Nat.factorial_le hn2
      have hb : N_S ≤ N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
        conv_lhs => rw [← Real.rpow_one N_S]
        refine Real.rpow_le_rpow_of_exponent_le hNS_ge1 ?_
        have h1 : (1 : ℝ) ≤ ((n.factorial - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n.factorial - 1)
        linarith only [h1, hε]
      have hc : N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) ≤ X_bnd :=
        le_mul_of_one_le_left (Real.rpow_nonneg hNS_pos.le _)
          (Real.one_le_rpow hDK_ge1 (add_nonneg (Nat.cast_nonneg _) hε.le))
      linarith only [ha, hb, hc]
    have hterm2 : (n.factorial : ℝ) * Real.log D_K ≤ (n.factorial : ℝ) * X_bnd :=
      mul_le_mul_of_nonneg_left hDK_le_X (Nat.cast_nonneg _)
    have hterm3 : (n.factorial : ℝ) * Real.log N_S ≤ (n.factorial : ℝ) * X_bnd :=
      mul_le_mul_of_nonneg_left hNS_le_X (Nat.cast_nonneg _)
    have hring_DL :
        C_DL * X_bnd =
          ((n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ)) * X_bnd +
            (n.factorial : ℝ) * X_bnd + (n.factorial : ℝ) * X_bnd := by
      dsimp only [C_DL]; ring
    rw [hring_DL]
    linarith only [hdiv_le, hlog_le, hterm1, hterm2, hterm3]
  refine ⟨hdeg_KL, Ψ, hΨ_unit, G_int, hGint_ne, hGint_proj, ?_, ?_⟩
  · intro p v
    rw [hGint_coeff p]
    exact hlam_int p v
  · intro p
    rw [hGint_coeff p]
    have h1 := hlam_ht p
    have hcard_p : (Fintype.card (Fin (N + 1) × MonomIdx N d) : ℝ) ≤ (M_dim : ℝ) := by
      have hc : Fintype.card (Fin (N + 1) × MonomIdx N d) ≤ M_dim := by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul_left (N + 1) (card_monomIdx_le N d)
      exact_mod_cast hc
    have hsum_G0 :
        (∑ j : Fin (N + 1) × MonomIdx N d, absoluteLogHeight (G₀.coeffVec j)) ≤
          (M_dim : ℝ) * (C_G * X_bnd) := by
      calc
        (∑ j : Fin (N + 1) × MonomIdx N d, absoluteLogHeight (G₀.coeffVec j))
          ≤ ∑ _j : Fin (N + 1) × MonomIdx N d, (C_G * X_bnd) :=
            Finset.sum_le_sum fun j _ => hG₀_ht j
        _ = (Fintype.card (Fin (N + 1) × MonomIdx N d) : ℝ) * (C_G * X_bnd) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M_dim : ℝ) * (C_G * X_bnd) :=
            mul_le_mul_of_nonneg_right hcard_p (mul_nonneg hCG_nn hX_pos.le)
    have hlog3_X : Real.log 3 ≤ Real.log 3 * X_bnd :=
      le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hX_ge1
    change absoluteLogHeight (lam * G₀.coeffVec p) ≤
      Real.log 3 + Real.log |(NumberField.discr L : ℝ)| / (2 * (Module.finrank ℚ L : ℝ)) +
        2 * ∑ j, absoluteLogHeight (G₀.coeffVec j) at h1
    have hstep :
        absoluteLogHeight (lam * G₀.coeffVec p) ≤ C_gal * X_bnd := by
      have hring_gal :
          C_gal * X_bnd =
            Real.log 3 * X_bnd + C_DL * X_bnd +
              2 * ((M_dim : ℝ) * (C_G * X_bnd)) + X_bnd := by
        dsimp only [C_gal]; ring
      rw [hring_gal]
      linarith only [h1, hlog3_X, hlogDL_div, hsum_G0, hX_pos]
    simpa only [X_bnd, D_K, N_S, mul_assoc] using hstep

/-- **Parity-Free JKLM Lemma 2.5 Galois-Cocycle Fiber Descent over $K$**:
With **no** parity or coprimality assumption on $(d, N)$ or orbit sizes, if two $K$-rational
degree-$d$ endomorphisms $F_1, F_2$ of $\mathbb{P}^N_K$ ($N \ge 1, d \ge 1$) admit invertible frame
matrices $\Psi_1, \Psi_2 \in \mathrm{GL}_{N+1}(E)$ over a finite Galois extension $E / K$ and a
common normalized configuration $P_{\mathrm{norm}} : \mathrm{Fin}\, n \to \mathrm{Fin}(N + 1) \to E$
($n \ge N + 2$) whose first $N + 2$ points are `standardFrameVec E N` such that:
1. $\Psi_1 *ᵥ P_{\mathrm{norm}}$ and $\Psi_2 *ᵥ P_{\mathrm{norm}}$ transform under $\mathrm{Gal}(E/K)$
   by the **same** index permutation $\rho : \mathrm{Gal}(E/K) \to S_n$, and
2. the frame-normalized conjugates $(F_1)_E.\mathrm{conj}\; \Psi_1$ and
   $(F_2)_E.\mathrm{conj}\; \Psi_2$ are projectively equivalent over $E$,

then the Brauer 2-cocycles of $\Psi_1$ and $\Psi_2$ cancel identically in $B = \Psi_1 \Psi_2^{-1}$,
yielding a $\mathrm{GL}_1(E)$ 1-cocycle trivialized by `effective_hilbert90_gl` (`N = 0`) so that
$F_1$ and $F_2$ are $\mathrm{PGL}_{N+1}(K)$-conjugate over the base field $K$ itself
(`HomogEndo.PGLConjEquiv F₁ F₂`). -/
theorem jklm_same_fiber_pgl_conjugate_over_K
    {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E]
    {N d n : ℕ} (_hN : 1 ≤ N) (hd : 1 ≤ d) (hn : N + 2 ≤ n)
    (F₁ F₂ : HomogEndo K N d)
    (Ψ₁ Ψ₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) E)
    (hΨ₁ : IsUnit Ψ₁.det) (hΨ₂ : IsUnit Ψ₂.det)
    (P_norm : Fin n → Fin (N + 1) → E)
    (hP_frame : ∀ k : Fin (N + 2), P_norm (Fin.castLE hn k) = standardFrameVec E N k)
    (ρ : Gal(E/K) → Equiv.Perm (Fin n))
    (hρ₁ : ∀ (σ : Gal(E/K)) (r : Fin n),
      ProjEquiv (fun j => σ ((Ψ₁ *ᵥ P_norm r) j)) (Ψ₁ *ᵥ P_norm (ρ σ r)))
    (hρ₂ : ∀ (σ : Gal(E/K)) (r : Fin n),
      ProjEquiv (fun j => σ ((Ψ₂ *ᵥ P_norm r) j)) (Ψ₂ *ᵥ P_norm (ρ σ r)))
    (hG_equiv : HomogEndo.ProjEquiv
      ((F₁.map (algebraMap K E)).conj Ψ₁ hΨ₁)
      ((F₂.map (algebraMap K E)).conj Ψ₂ hΨ₂)) :
    HomogEndo.PGLConjEquiv F₁ F₂ := by
  have hΨ₁_inv : IsUnit (Ψ₁⁻¹).det := by
    have h1 : Ψ₁.det * (Ψ₁⁻¹).det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hΨ₁, Matrix.det_one]
    exact IsUnit.of_mul_eq_one_right _ h1
  have hΨ₂_inv : IsUnit (Ψ₂⁻¹).det := by
    have h1 : Ψ₂.det * (Ψ₂⁻¹).det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hΨ₂, Matrix.det_one]
    exact IsUnit.of_mul_eq_one_right _ h1
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) E := Ψ₁ * Ψ₂⁻¹
  have hB_unit : IsUnit B.det := by
    dsimp only [B]; rw [Matrix.det_mul]; exact hΨ₁.mul hΨ₂_inv
  -- Standard frame vectors have entries `0` and `1`, so `σ` fixes them coordinatewise
  have hstd_fixed : ∀ (σ : Gal(E/K)) (k : Fin (N + 2)) (j : Fin (N + 1)),
      σ (standardFrameVec E N k j) = standardFrameVec E N k j := by
    intro σ k
    refine Fin.lastCases ?_ ?_ k
    · intro j; rw [standardFrameVec_last]; exact map_one σ
    · intro i j
      rw [standardFrameVec_castSucc]
      by_cases hij : j = i
      · subst hij; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hij]
  have hmap_mulVec_std : ∀ (σ : Gal(E/K)) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) E)
      (k : Fin (N + 2)),
      (fun j => σ ((M *ᵥ standardFrameVec E N k) j)) =
        (σ.toRingHom.mapMatrix M) *ᵥ standardFrameVec E N k := by
    intro σ M k
    ext j
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      map_sum, map_mul, hstd_fixed σ k]
    rfl
  -- Extract the 1-cocycle `c_val σ ∈ Eˣ` such that `c_val σ • σ(B) = B`
  have hex_c : ∀ σ : Gal(E/K), ∃ c : Eˣ, c.1 • σ.toRingHom.mapMatrix B = B := by
    intro σ
    have hΨ₂σ_unit : IsUnit (σ.toRingHom.mapMatrix Ψ₂).det := by
      rw [← RingHom.map_det]; exact hΨ₂.map σ.toRingHom
    have hstd_equiv : ∀ k : Fin (N + 2),
        ProjEquiv
          ((σ.toRingHom.mapMatrix Ψ₂) *ᵥ standardFrameVec E N k)
          ((Ψ₂ * Ψ₁⁻¹ * σ.toRingHom.mapMatrix Ψ₁) *ᵥ standardFrameVec E N k) := by
      intro k
      let r₀ : Fin n := Fin.castLE hn k
      have hr₀ : P_norm r₀ = standardFrameVec E N k := hP_frame k
      have h1 : ProjEquiv ((σ.toRingHom.mapMatrix Ψ₁) *ᵥ standardFrameVec E N k)
          (Ψ₁ *ᵥ P_norm (ρ σ r₀)) := by
        rw [← hmap_mulVec_std σ Ψ₁ k, ← hr₀]
        exact hρ₁ σ r₀
      have h2 : ProjEquiv ((σ.toRingHom.mapMatrix Ψ₂) *ᵥ standardFrameVec E N k)
          (Ψ₂ *ᵥ P_norm (ρ σ r₀)) := by
        rw [← hmap_mulVec_std σ Ψ₂ k, ← hr₀]
        exact hρ₂ σ r₀
      have h3 := ProjEquiv.mulVec (Ψ₂ * Ψ₁⁻¹) h1
      have hlhs3 :
          (Ψ₂ * Ψ₁⁻¹) *ᵥ ((σ.toRingHom.mapMatrix Ψ₁) *ᵥ standardFrameVec E N k) =
            (Ψ₂ * Ψ₁⁻¹ * σ.toRingHom.mapMatrix Ψ₁) *ᵥ standardFrameVec E N k :=
        Matrix.mulVec_mulVec _ _ _
      have hrhs3 :
          (Ψ₂ * Ψ₁⁻¹) *ᵥ (Ψ₁ *ᵥ P_norm (ρ σ r₀)) = Ψ₂ *ᵥ P_norm (ρ σ r₀) := by
        rw [Matrix.mulVec_mulVec, mul_assoc Ψ₂ Ψ₁⁻¹ Ψ₁, Matrix.nonsing_inv_mul _ hΨ₁, mul_one]
      rw [hlhs3, hrhs3] at h3
      exact h2.trans h3.symm
    obtain ⟨c, hc⟩ := eq_smul_of_mulVec_standardFrameVec_projEquiv hΨ₂σ_unit hstd_equiv
    have hσΨ₂_inv_det : IsUnit ((σ.toRingHom.mapMatrix Ψ₂)⁻¹).det := by
      have h1 : (σ.toRingHom.mapMatrix Ψ₂).det * ((σ.toRingHom.mapMatrix Ψ₂)⁻¹).det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hΨ₂σ_unit, Matrix.det_one]
      exact IsUnit.of_mul_eq_one_right _ h1
    have hmap_inv : σ.toRingHom.mapMatrix (Ψ₂⁻¹) = (σ.toRingHom.mapMatrix Ψ₂)⁻¹ := by
      have hu : IsUnit (σ.toRingHom.mapMatrix Ψ₂) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr hΨ₂σ_unit
      apply hu.mul_left_cancel
      rw [← map_mul, Matrix.mul_nonsing_inv _ hΨ₂, map_one,
        Matrix.mul_nonsing_inv _ hΨ₂σ_unit]
    refine ⟨c⁻¹, ?_⟩
    -- From `Ψ₂ * Ψ₁⁻¹ * σ(Ψ₁) = c • σ(Ψ₂)`, invert/rearrange to `c⁻¹ • σ(Ψ₁ * Ψ₂⁻¹) = Ψ₁ * Ψ₂⁻¹`
    have hmul_r :
        (Ψ₂ * Ψ₁⁻¹ * σ.toRingHom.mapMatrix Ψ₁) * (σ.toRingHom.mapMatrix Ψ₂)⁻¹ =
          c.1 • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E) := by
      rw [hc, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hΨ₂σ_unit]
    have hσB :
        σ.toRingHom.mapMatrix B =
          (σ.toRingHom.mapMatrix Ψ₁) * (σ.toRingHom.mapMatrix Ψ₂)⁻¹ := by
      dsimp only [B]; rw [map_mul, hmap_inv]
    have hB_inv_mul :
        (Ψ₂ * Ψ₁⁻¹) * σ.toRingHom.mapMatrix B =
          c.1 • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E) := by
      rw [hσB, ← mul_assoc]
      exact hmul_r
    calc
      c⁻¹.1 • σ.toRingHom.mapMatrix B
        = c⁻¹.1 • (B * ((Ψ₂ * Ψ₁⁻¹) * σ.toRingHom.mapMatrix B)) := by
          have hBB : B * (Ψ₂ * Ψ₁⁻¹) = 1 := by
            dsimp only [B]
            rw [← mul_assoc, mul_assoc Ψ₁ Ψ₂⁻¹ Ψ₂, Matrix.nonsing_inv_mul _ hΨ₂, mul_one,
              Matrix.mul_nonsing_inv _ hΨ₁]
          rw [← mul_assoc B, hBB, one_mul]
      _ = c⁻¹.1 • (B * (c.1 • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E))) := by
          rw [hB_inv_mul]
      _ = B := by
          rw [Matrix.mul_smul, mul_one, smul_smul, Units.inv_mul, one_smul]
  choose c_u hc_u using hex_c
  -- `B ≠ 0` since `IsUnit B.det` on `Fin (N + 1)`
  have hB_ne_zero : ∃ i₀ j₀ : Fin (N + 1), B i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hB0 : B = 0 := Matrix.ext hall
    have hd0 : B.det = 0 := by simp [hB0]
    exact hB_unit.ne_zero hd0
  obtain ⟨i₀, j₀, hBij₀⟩ := hB_ne_zero
  -- Verify the 1-cocycle law `c_u (σ * τ) = c_u σ * σ (c_u τ)`
  let c_mat : Gal(E/K) → Matrix (Fin 1) (Fin 1) E :=
    fun σ => Matrix.of fun _ _ => (c_u σ).1
  have hc_det : ∀ σ, (c_mat σ).det ≠ 0 := by
    intro σ
    rw [Matrix.det_fin_one]
    exact (c_u σ).ne_zero
  have hc_cocycle : ∀ σ τ : Gal(E/K),
      c_mat (σ * τ) = c_mat σ * σ.toRingHom.mapMatrix (c_mat τ) := by
    intro σ τ
    have hστ_B : (c_u (σ * τ)).1 • (σ * τ).toRingHom.mapMatrix B = B := hc_u (σ * τ)
    have hstep :
        ((c_u σ).1 * σ (c_u τ).1) • (σ * τ).toRingHom.mapMatrix B = B := by
      have hmap_comp :
          (σ * τ).toRingHom.mapMatrix B =
            σ.toRingHom.mapMatrix (τ.toRingHom.mapMatrix B) := by
        ext i j; simp
      calc
        ((c_u σ).1 * σ (c_u τ).1) • (σ * τ).toRingHom.mapMatrix B
          = (c_u σ).1 • ((σ (c_u τ).1) • σ.toRingHom.mapMatrix (τ.toRingHom.mapMatrix B)) := by
            rw [hmap_comp, smul_smul]
        _ = (c_u σ).1 • σ.toRingHom.mapMatrix ((c_u τ).1 • τ.toRingHom.mapMatrix B) := by
            congr 1; ext i j; simp
        _ = (c_u σ).1 • σ.toRingHom.mapMatrix B := by rw [hc_u τ]
        _ = B := hc_u σ
    have hB_στ_ne : ((σ * τ).toRingHom.mapMatrix B) i₀ j₀ ≠ 0 :=
      (map_ne_zero (σ * τ).toRingHom).mpr hBij₀
    have hentry := congrFun (congrFun (hστ_B.trans hstep.symm) i₀) j₀
    simp only [Matrix.smul_apply, smul_eq_mul] at hentry
    have hscalar_eq : (c_u (σ * τ)).1 = (c_u σ).1 * σ (c_u τ).1 :=
      mul_right_cancel₀ hB_στ_ne hentry
    ext a b
    fin_cases a; fin_cases b
    simp [c_mat, Matrix.mul_apply, hscalar_eq]
  -- Trivialize `c_mat` via 1-dimensional `effective_hilbert90_gl`
  let H_c : ℝ := ∑ σ : Gal(E/K), absoluteLogHeight (c_u σ).1
  have hHc_nn : 0 ≤ H_c := Finset.sum_nonneg fun σ _ => absoluteLogHeight_nonneg _
  have hc_ht : ∀ (σ : Gal(E/K)) (i j : Fin 1), absoluteLogHeight (c_mat σ i j) ≤ H_c := by
    intro σ i j
    dsimp only [c_mat, Matrix.of_apply, H_c]
    exact Finset.single_le_sum (fun τ _ => absoluteLogHeight_nonneg (c_u τ).1) (Finset.mem_univ σ)
  obtain ⟨B₁, hB₁_det, hB₁_cocycle, _⟩ :=
    effective_hilbert90_gl K E c_mat hc_det hc_cocycle hHc_nn hc_ht
  let α : E := B₁ 0 0
  have hα_ne : α ≠ 0 := by rwa [Matrix.det_fin_one] at hB₁_det
  have hα_cocycle : ∀ σ : Gal(E/K), (c_u σ).1 * σ α = α := by
    intro σ
    have h00 := congrFun (congrFun (hB₁_cocycle σ) 0) 0
    simpa [c_mat, α, Matrix.mul_apply] using h00
  -- Descend `D := α⁻¹ • B` to `A_K ∈ GL_{N+1}(K)`
  let D : Matrix (Fin (N + 1)) (Fin (N + 1)) E := α⁻¹ • B
  have hD_fixed : ∀ (i j : Fin (N + 1)) (σ : Gal(E/K)), σ (D i j) = D i j := by
    intro i j σ
    have hσα_ne : σ α ≠ 0 := (map_ne_zero σ.toRingHom).mpr hα_ne
    have hα_inv_σ : σ (α⁻¹) = (c_u σ).1 * α⁻¹ := by
      rw [map_inv₀]
      apply mul_left_cancel₀ hσα_ne
      rw [mul_inv_cancel₀ hσα_ne]
      calc
        1 = α * α⁻¹ := (mul_inv_cancel₀ hα_ne).symm
        _ = ((c_u σ).1 * σ α) * α⁻¹ := by rw [hα_cocycle σ]
        _ = σ α * ((c_u σ).1 * α⁻¹) := by ring
    dsimp only [D]
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hα_inv_σ]
    have hB_ij : (c_u σ).1 * σ (B i j) = B i j := congrFun (congrFun (hc_u σ) i) j
    calc
      (c_u σ).1 * α⁻¹ * σ (B i j) = α⁻¹ * ((c_u σ).1 * σ (B i j)) := by ring
      _ = α⁻¹ * B i j := by rw [hB_ij]
  have hAK_exists : ∀ i j : Fin (N + 1), ∃ a : K, algebraMap K E a = D i j :=
    fun i j => (InfiniteGalois.mem_range_algebraMap_iff_fixed (D i j)).mpr (hD_fixed i j)
  let A_K : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
    Matrix.of fun i j => (hAK_exists i j).choose
  have hAK_map : (algebraMap K E).mapMatrix A_K = D := by
    ext i j; exact (hAK_exists i j).choose_spec
  have hD_unit : IsUnit D.det := by
    dsimp only [D]
    rw [Matrix.det_smul, Fintype.card_fin]
    exact (IsUnit.pow _ (Ne.isUnit (inv_ne_zero hα_ne))).mul hB_unit
  have hAK_unit : IsUnit A_K.det := by
    have hmap_det : algebraMap K E A_K.det = D.det := by
      rw [RingHom.map_det, hAK_map]
    exact Ne.isUnit fun h0 => hD_unit.ne_zero (by rw [← hmap_det, h0, map_zero])
  -- Verify `ProjEquiv (F₁.conj A_K hAK_unit) F₂` by descending from `E` to `K`
  rcases hG_equiv with ⟨u_E, hu_E⟩
  have hG₁_eq : (F₂.map (algebraMap K E)).conj Ψ₂ hΨ₂ =
      ((F₁.map (algebraMap K E)).conj Ψ₁ hΨ₁).smul u_E.1 := by
    apply HomogEndo.ext; intro i; exact hu_E i
  have hF₂E_eq :
      F₂.map (algebraMap K E) =
        ((F₁.map (algebraMap K E)).conj B hB_unit).smul u_E.1 := by
    have h1 := congrArg (fun H : HomogEndo E N d => H.conj Ψ₂⁻¹ hΨ₂_inv) hG₁_eq
    have hlhs : ((F₂.map (algebraMap K E)).conj Ψ₂ hΨ₂).conj Ψ₂⁻¹ hΨ₂_inv =
        F₂.map (algebraMap K E) := by
      rw [HomogEndo.conj_conj]
      have hmul1 : Ψ₂ * Ψ₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ hΨ₂
      have hc1 :
          (F₂.map (algebraMap K E)).conj (Ψ₂ * Ψ₂⁻¹)
            (by rw [Matrix.det_mul]; exact hΨ₂.mul hΨ₂_inv) =
          (F₂.map (algebraMap K E)).conj 1 (by simp) := by congr 1
      rw [hc1]
      apply HomogEndo.ext; intro i
      dsimp only [HomogEndo.conj]
      have hlin1 :
          (fun k : Fin (N + 1) =>
            ∑ l : Fin (N + 1),
              MvPolynomial.C ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E) k l) *
                MvPolynomial.X l) = MvPolynomial.X := by
        ext k; simp [Matrix.one_apply]
      have hinv1 : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) E)⁻¹ = 1 := by simp
      simp_rw [hinv1, hlin1, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply,
        apply_ite MvPolynomial.C, MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
      simp
    have hrhs : (((F₁.map (algebraMap K E)).conj Ψ₁ hΨ₁).smul u_E.1).conj Ψ₂⁻¹ hΨ₂_inv =
        ((F₁.map (algebraMap K E)).conj B hB_unit).smul u_E.1 := by
      rw [HomogEndo.smul_conj, HomogEndo.conj_conj]
    exact hlhs ▸ (h1.trans hrhs)
  have hconj_AK_E :
      (F₁.conj A_K hAK_unit).map (algebraMap K E) =
        ((F₁.map (algebraMap K E)).conj B hB_unit).smul ((α⁻¹) ^ (d - 1)) := by
    rw [HomogEndo.map_conj]
    have hcD :
        (F₁.map (algebraMap K E)).conj ((algebraMap K E).mapMatrix A_K)
          (by rw [← RingHom.map_det]; exact hAK_unit.map (algebraMap K E)) =
        (F₁.map (algebraMap K E)).conj D hD_unit := by
      congr 1
    rw [hcD]
    exact HomogEndo.conj_smul_matrix (inv_ne_zero hα_ne) B hB_unit hd (F₁.map (algebraMap K E))
  let s_E : E := u_E.1 * (α ^ (d - 1))
  have hs_E_ne : s_E ≠ 0 := mul_ne_zero u_E.ne_zero (pow_ne_zero _ hα_ne)
  have hprop_E :
      F₂.map (algebraMap K E) = ((F₁.conj A_K hAK_unit).map (algebraMap K E)).smul s_E := by
    rw [hconj_AK_E, hF₂E_eq]
    apply HomogEndo.ext; intro i
    dsimp only [HomogEndo.smul, s_E]
    rw [← mul_assoc, ← MvPolynomial.C_mul]
    have hcancel : (u_E.1 * α ^ (d - 1)) * (α⁻¹) ^ (d - 1) = u_E.1 := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hα_ne, one_pow, mul_one]
    rw [hcancel]
  by_cases hF₂_zero : F₂.coeffVec = 0
  · have hF₁_conj_zero : (F₁.conj A_K hAK_unit).coeffVec = 0 := by
      ext p
      have hp := congrFun (congrArg HomogEndo.coeffVec hprop_E) p
      simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
        smul_eq_mul, congrFun hF₂_zero p, Pi.zero_apply, map_zero] at hp
      have hm0 := (mul_eq_zero.mp hp.symm).resolve_left hs_E_ne
      exact (algebraMap K E).injective (hm0.trans (map_zero _).symm)
    refine ⟨A_K, hAK_unit, 1, fun i => ?_⟩
    have h1 : (F₁.conj A_K hAK_unit).coords i = 0 := by
      have heq : F₁.conj A_K hAK_unit = HomogEndo.ofCoeffVec 0 := by
        rw [← hF₁_conj_zero, HomogEndo.ofCoeffVec_coeffVec]
      rw [heq]; dsimp only [HomogEndo.ofCoeffVec]; simp
    have h2 : F₂.coords i = 0 := by
      have heq : F₂ = HomogEndo.ofCoeffVec 0 := by
        rw [← hF₂_zero, HomogEndo.ofCoeffVec_coeffVec]
      rw [heq]; dsimp only [HomogEndo.ofCoeffVec]; simp
    simp [h1, h2]
  · have hex_p0 : ∃ p₀, F₂.coeffVec p₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hF₂_zero (funext hall)
    obtain ⟨p₀, hp₀⟩ := hex_p0
    have hF₁c_p0 : (F₁.conj A_K hAK_unit).coeffVec p₀ ≠ 0 := by
      intro h0
      have hp := congrFun (congrArg HomogEndo.coeffVec hprop_E) p₀
      simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
        smul_eq_mul, h0, map_zero, mul_zero] at hp
      exact hp₀ ((algebraMap K E).injective (hp.trans (map_zero _).symm))
    let s_K : K := F₂.coeffVec p₀ / (F₁.conj A_K hAK_unit).coeffVec p₀
    have hs_K_ne : s_K ≠ 0 := div_ne_zero hp₀ hF₁c_p0
    have hs_K_map : algebraMap K E s_K = s_E := by
      dsimp only [s_K]; rw [map_div₀]
      have hp := congrFun (congrArg HomogEndo.coeffVec hprop_E) p₀
      simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
        smul_eq_mul] at hp
      have hm_ne : algebraMap K E ((F₁.conj A_K hAK_unit).coeffVec p₀) ≠ 0 :=
        (map_ne_zero (algebraMap K E)).mpr hF₁c_p0
      rw [hp, mul_div_cancel_right₀ _ hm_ne]
    refine ⟨A_K, hAK_unit, Units.mk0 s_K hs_K_ne, fun i => ?_⟩
    have hcoeff_eq : F₂.coeffVec = s_K • (F₁.conj A_K hAK_unit).coeffVec := by
      ext p
      apply (algebraMap K E).injective
      have hp := congrFun (congrArg HomogEndo.coeffVec hprop_E) p
      simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
        smul_eq_mul, map_mul, hs_K_map] at hp ⊢
      exact hp
    have hF₂_eq : F₂ = (F₁.conj A_K hAK_unit).smul s_K := by
      rw [← F₂.ofCoeffVec_coeffVec, hcoeff_eq, HomogEndo.ofCoeffVec_smul,
        HomogEndo.ofCoeffVec_coeffVec]
    rw [hF₂_eq]
    rfl

end EffectiveDynamicalShafarevich

end TruthMines.EffectiveDynamicalShafarevich
