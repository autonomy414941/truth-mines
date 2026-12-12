import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TruthMines.DixmierConjecture.WeylAlgebraFoundation

/-!
# Characteristic-Zero `DC_n ⟹ JC_n` Bridge and Explicit Refutation of `DC_n` for All `n ≥ 3`

This module formalizes two foundational pillars of the Dixmier Conjecture program over any field `K`
of characteristic zero:

1. **Universal Weyl Lift and `DC_n ⟹ JC_n` for All Ranks `n`**
   (`weylMapLift`, `dixmierConjectureAt_implies_jacobianConjectureAt`):
   Every polynomial endomorphism `F : 𝔸^n_K → 𝔸^n_K` with invertible Jacobian determinant
   `IsUnit (jacobianMatrix F).det` lifts canonically via `M = (J F)⁻¹` to an injective unital
   `K`-algebra endomorphism `weylMapLift F : WeylAlgebra n K →ₐ[K] WeylAlgebra n K` mapping
   `weylX i ↦ F_i(X)` and `weylD i ↦ ∑_k M_{k,i}(X) ∂_k`. Acting on `1 ∈ K[X_1, ..., X_n]` keeps
   the image inside `K[F_1, ..., F_n]`, so surjectivity of `weylMapLift F` produces a right inverse
   `G` (`G ∘ F = id`), and injectivity of `aeval F` (proved directly via the intertwined inverse-
   Jacobian derivations) forces `F ∘ G = id`.

2. **Explicit Degree-Nine Refutation of `JC_n` and `DC_n` for All `n ≥ 3`**
   (`alpogeMapRankThree`, `not_jacobianConjectureAt_of_three_le`,
   `exists_nonSurjective_weylEndomorphism_of_three_le`, `not_dixmierConjectureAt_of_three_le`):
   Formalizes Alpöge's degree-nine polynomial map on `𝔸^3_K` normalized to Jacobian determinant `1`
   (Kanel-Belov & Fedorov, `arXiv:2610.33919v2`, §1.1; Chan, *Weyl-Poisson lifts*), verifies
   `det(J F) = 1` and the rational fiber collision `F(0, 0, -1/4) = F(1, -3/2, 13/2) = (1/8, 0, 0)`,
   extends by identity coordinates to every dimension `n ≥ 3`, and constructs an explicit injective
   non-surjective unital `K`-algebra endomorphism of `WeylAlgebra n K` refuting `DC_n` for all
   `n ≥ 3`.
-/

set_option autoImplicit false

namespace TruthMines.DixmierConjecture

open scoped Classical
open MvPolynomial

section ChainRuleAndWeylLift

/-- Multivariate chain rule for `pderiv` composed with `MvPolynomial.aeval`. -/
theorem pderiv_aeval {m n : ℕ} {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) (k : Fin n) (P : MvPolynomial (Fin m) R) :
    pderiv k (MvPolynomial.aeval F P) =
      ∑ j : Fin m, MvPolynomial.aeval F (pderiv j P) * pderiv k (F j) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f i hf =>
    rw [map_mul, MvPolynomial.aeval_X, pderiv_mul, hf]
    have hsum :
        ∑ j : Fin m, MvPolynomial.aeval F (pderiv j (f * X i)) * pderiv k (F j) =
          (∑ j : Fin m, MvPolynomial.aeval F (pderiv j f) * pderiv k (F j)) * F i +
            MvPolynomial.aeval F f * pderiv k (F i) := by
      have hsplit :
          ∀ j : Fin m,
            MvPolynomial.aeval F (pderiv j (f * X i)) * pderiv k (F j) =
              (MvPolynomial.aeval F (pderiv j f) * pderiv k (F j)) * F i +
                if j = i then MvPolynomial.aeval F f * pderiv k (F j) else 0 := by
        intro j
        rw [pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
        by_cases hji : j = i
        · subst hji
          simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
          ring
        · simp only [pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, add_zero, hji, ↓reduceIte]
          ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    rw [hsum]

/-- Inverse Jacobian matrix `(J F)⁻¹` over `MvPolynomial (Fin n) R`. -/
noncomputable def invJacMatrix {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  (jacobianMatrix F)⁻¹

theorem jacobianMatrix_mul_invJacMatrix {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} (hdet : IsUnit (jacobianMatrix F).det)
    (j i : Fin n) :
    ∑ k : Fin n, pderiv k (F j) * invJacMatrix F k i = if j = i then 1 else 0 := by
  have hmul : jacobianMatrix F * invJacMatrix F = 1 :=
    Matrix.mul_nonsing_inv (jacobianMatrix F) hdet
  have hentry := congrArg (fun M => M j i) hmul
  simpa [jacobianMatrix, Matrix.mul_apply, Matrix.one_apply] using hentry

theorem invJacMatrix_mul_jacobianMatrix {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} (hdet : IsUnit (jacobianMatrix F).det)
    (r m : Fin n) :
    ∑ l : Fin n, invJacMatrix F r l * pderiv m (F l) = if r = m then 1 else 0 := by
  have hmul : invJacMatrix F * jacobianMatrix F = 1 :=
    Matrix.nonsing_inv_mul (jacobianMatrix F) hdet
  have hentry := congrArg (fun M => M r m) hmul
  simpa [jacobianMatrix, Matrix.mul_apply, Matrix.one_apply] using hentry

/-- Lifted coordinate derivation `D_i(P) = ∑_k ((J F)⁻¹)_{k, i} ∂P/∂X_k` on `MvPolynomial (Fin n) R`. -/
noncomputable def invJacDeriv {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (i : Fin n) (P : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R :=
  ∑ k : Fin n, invJacMatrix F k i * pderiv k P

@[simp]
theorem invJacDeriv_C {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (i : Fin n) (c : R) :
    invJacDeriv F i (C c) = 0 := by
  simp [invJacDeriv]

theorem invJacDeriv_add {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (i : Fin n) (P Q : MvPolynomial (Fin n) R) :
    invJacDeriv F i (P + Q) = invJacDeriv F i P + invJacDeriv F i Q := by
  simp only [invJacDeriv, map_add, mul_add, Finset.sum_add_distrib]

theorem invJacDeriv_mul {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (i : Fin n) (P Q : MvPolynomial (Fin n) R) :
    invJacDeriv F i (P * Q) = invJacDeriv F i P * Q + P * invJacDeriv F i Q := by
  simp only [invJacDeriv, pderiv_mul]
  have hpoint :
      ∀ k : Fin n,
        invJacMatrix F k i * (pderiv k P * Q + P * pderiv k Q) =
          (invJacMatrix F k i * pderiv k P) * Q + P * (invJacMatrix F k i * pderiv k Q) := by
    intro k; ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Intertwining identity `D_i(P(F)) = (∂P/∂X_i)(F)` when `det(J F)` is a unit. -/
theorem invJacDeriv_aeval {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} (hdet : IsUnit (jacobianMatrix F).det)
    (i : Fin n) (P : MvPolynomial (Fin n) R) :
    invJacDeriv F i (MvPolynomial.aeval F P) = MvPolynomial.aeval F (pderiv i P) := by
  unfold invJacDeriv
  simp_rw [pderiv_aeval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner :
      ∀ j : Fin n,
        ∑ k : Fin n, invJacMatrix F k i * (MvPolynomial.aeval F (pderiv j P) * pderiv k (F j)) =
          MvPolynomial.aeval F (pderiv j P) *
            ∑ k : Fin n, pderiv k (F j) * invJacMatrix F k i := by
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  simp_rw [hinner, jacobianMatrix_mul_invJacMatrix hdet]
  simp

theorem invJacDeriv_coord {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} (hdet : IsUnit (jacobianMatrix F).det)
    (i j : Fin n) :
    invJacDeriv F i (F j) = if j = i then 1 else 0 := by
  have hX : F j = MvPolynomial.aeval (R := R) F (X j) := (MvPolynomial.aeval_X F j).symm
  rw [hX, invJacDeriv_aeval hdet]
  by_cases hji : j = i
  · subst hji; simp
  · rw [pderiv_X_of_ne hji, map_zero, ite_eq_right_iff.mpr fun h => absurd h hji]

/-- Over a characteristic-zero integral domain `R`, any polynomial map `F` with invertible Jacobian
determinant induces an injective algebra endomorphism `MvPolynomial.aeval (R := R) F`. -/
theorem aeval_injective_of_isUnit_jacobianDet {n : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R]
    {F : Fin n → MvPolynomial (Fin n) R} (hdet : IsUnit (jacobianMatrix F).det) :
    Function.Injective (MvPolynomial.aeval (R := R) F) := by
  rw [injective_iff_map_eq_zero]
  let pDegFn : (Fin n →₀ ℕ) → ℕ := fun s => s.sum fun _ e => e
  suffices hstep : ∀ (d : ℕ) (P : MvPolynomial (Fin n) R),
      P.totalDegree ≤ d → MvPolynomial.aeval F P = 0 → P = 0 by
    intro P hP
    exact hstep P.totalDegree P le_rfl hP
  intro d
  induction d with
  | zero =>
    intro P hdeg hFP
    have hP_eq : P = C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
    rw [hP_eq, MvPolynomial.aeval_C] at hFP
    have hc0 : P.coeff 0 = 0 := by
      have h1 := congrArg (fun q : MvPolynomial (Fin n) R => q.coeff 0) hFP
      simpa using h1
    rw [hP_eq, hc0, map_zero]
  | succ d ih =>
    intro P hdeg hFP
    by_cases hle_d : P.totalDegree ≤ d
    · exact ih P hle_d hFP
    · by_cases hP0 : P = 0
      · exact hP0
      · exfalso
        have hdeg_eq : P.totalDegree = d + 1 := by omega
        have hex_α : ∃ α ∈ P.support, pDegFn α = d + 1 := by
          unfold MvPolynomial.totalDegree at hdeg_eq
          obtain ⟨α, hα_mem, hα_max⟩ :=
            Finset.exists_max_image P.support pDegFn (MvPolynomial.support_nonempty.mpr hP0)
          refine ⟨α, hα_mem, le_antisymm ?_ ?_⟩
          · rw [← hdeg_eq]; exact Finset.le_sup (f := pDegFn) hα_mem
          · rw [← hdeg_eq]; exact Finset.sup_le fun β hβ => hα_max β hβ
        rcases hex_α with ⟨α, hα_mem, hα_sum⟩
        have hex_i : ∃ i : Fin n, 1 ≤ α i := by
          by_contra hno
          have h0 : pDegFn α = 0 := by
            dsimp [pDegFn]
            rw [Finsupp.sum_fintype _ _ (by simp)]
            apply Finset.sum_eq_zero
            intro j _
            by_contra hj
            exact hno ⟨j, Nat.one_le_iff_ne_zero.mpr hj⟩
          omega
        rcases hex_i with ⟨i, hi_pos⟩
        let P' := pderiv i P
        have hP'_ne : P' ≠ 0 := by
          intro h0
          let α' : Fin n →₀ ℕ := α - Finsupp.single i 1
          have hc0 : P'.coeff α' = 0 := by rw [h0]; simp
          rw [coeff_pderiv] at hc0
          have hadd : α' + Finsupp.single i 1 = α := by
            ext j
            dsimp [α']
            by_cases hij : i = j
            · subst hij; rw [Finsupp.single_eq_same]; omega
            · simp [hij]
          have hval_i : (α' i : R) + 1 = (α i : R) := by
            have hnat : α' i + 1 = α i := by
              dsimp [α']; rw [Finsupp.single_eq_same]; omega
            exact_mod_cast hnat
          rw [hadd, hval_i] at hc0
          have hα_coeff : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα_mem
          have hαi_ne : (α i : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_ne_zero hα_coeff hαi_ne hc0
        have hP'_deg : P'.totalDegree ≤ d := by
          unfold MvPolynomial.totalDegree
          apply Finset.sup_le
          intro δ hδ
          have hc_ne : P'.coeff δ ≠ 0 := MvPolynomial.mem_support_iff.mp hδ
          rw [coeff_pderiv] at hc_ne
          have hmem_P : δ + Finsupp.single i 1 ∈ P.support :=
            MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc_ne)
          have hle_P : pDegFn (δ + Finsupp.single i 1) ≤ d + 1 := by
            rw [← hdeg_eq]; exact Finset.le_sup (f := pDegFn) hmem_P
          dsimp [pDegFn] at hle_P
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl] at hle_P
          omega
        have hFP' : MvPolynomial.aeval F P' = 0 := by
          rw [← invJacDeriv_aeval hdet i P, hFP]
          simp [invJacDeriv]
        exact hP'_ne (ih P' hP'_deg hFP')

/-- Position images `F_i(X)` inside `WeylAlgebra n R`. -/
noncomputable def weylLiftedX {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (i : Fin n) : WeylAlgebra n R :=
  polyToWeyl (F i)

/-- Momentum images `D_i = ∑_k ((J F)⁻¹)_{k, i}(X) ∂_k` inside `WeylAlgebra n R`. -/
noncomputable def weylLiftedD {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (i : Fin n) : WeylAlgebra n R :=
  ∑ k : Fin n, polyToWeyl (invJacMatrix F k i) * weylD k

@[simp]
theorem weylAct_weylLiftedX {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (i : Fin n) (P : MvPolynomial (Fin n) R) :
    weylAct (weylLiftedX F i) P = F i * P := rfl

@[simp]
theorem weylAct_weylLiftedD {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (i : Fin n) (P : MvPolynomial (Fin n) R) :
    weylAct (weylLiftedD F i) P = invJacDeriv F i P := by
  unfold weylLiftedD invJacDeriv
  rw [weylAct_sum]
  rfl

theorem weylLiftedX_comm {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (i j : Fin n) :
    weylLiftedX F i * weylLiftedX F j = weylLiftedX F j * weylLiftedX F i := by
  unfold weylLiftedX
  rw [← map_mul, mul_comm, map_mul]

theorem weylLiftedD_mul_weylLiftedX_sub_same {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} (hdet : IsUnit (jacobianMatrix F).det)
    (i : Fin n) :
    weylLiftedD F i * weylLiftedX F i - weylLiftedX F i * weylLiftedD F i = 1 := by
  apply weylAlgebra_ext; intro P
  simp only [weylAct_sub, weylAct_mul, weylAct_weylLiftedD, weylAct_weylLiftedX, weylAct_one,
    invJacDeriv_mul, invJacDeriv_coord hdet, ↓reduceIte]
  ring

theorem weylLiftedD_mul_weylLiftedX_eq_of_ne {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} (hdet : IsUnit (jacobianMatrix F).det)
    {i j : Fin n} (hij : i ≠ j) :
    weylLiftedD F i * weylLiftedX F j = weylLiftedX F j * weylLiftedD F i := by
  apply weylAlgebra_ext; intro P
  have hji : j ≠ i := Ne.symm hij
  simp only [weylAct_mul, weylAct_weylLiftedD, weylAct_weylLiftedX,
    invJacDeriv_mul, invJacDeriv_coord hdet, hji, ↓reduceIte]
  ring

theorem weylLiftedD_comm {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} (hdet : IsUnit (jacobianMatrix F).det)
    (i j : Fin n) :
    weylLiftedD F i * weylLiftedD F j = weylLiftedD F j * weylLiftedD F i := by
  let coeffDiff : Fin n → MvPolynomial (Fin n) R :=
    fun m => invJacDeriv F i (invJacMatrix F m j) - invJacDeriv F j (invJacMatrix F m i)
  have hcomm_act :
      ∀ P : MvPolynomial (Fin n) R,
        invJacDeriv F i (invJacDeriv F j P) - invJacDeriv F j (invJacDeriv F i P) =
          ∑ m : Fin n, coeffDiff m * pderiv m P := by
    intro P
    unfold invJacDeriv
    -- Expand `invJacDeriv F i (∑ m, M_{m,j} ∂_m P)` directly via `Finset.mul_sum` and `pderiv_mul`.
    have hexp : ∀ (a b : Fin n),
        ∑ k : Fin n, invJacMatrix F k a *
            pderiv k (∑ m : Fin n, invJacMatrix F m b * pderiv m P) =
          (∑ m : Fin n, (∑ k : Fin n, invJacMatrix F k a * pderiv k (invJacMatrix F m b)) *
              pderiv m P) +
            ∑ k : Fin n, ∑ m : Fin n,
              invJacMatrix F k a * invJacMatrix F m b * pderiv k (pderiv m P) := by
      intro a b
      simp_rw [map_sum, pderiv_mul, Finset.mul_sum]
      have hsplit :
          ∀ (k m : Fin n),
            invJacMatrix F k a *
                (pderiv k (invJacMatrix F m b) * pderiv m P +
                  invJacMatrix F m b * pderiv k (pderiv m P)) =
              (invJacMatrix F k a * pderiv k (invJacMatrix F m b)) * pderiv m P +
                invJacMatrix F k a * invJacMatrix F m b * pderiv k (pderiv m P) := by
        intro k m; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_mul]
    rw [hexp i j, hexp j i]
    have hsymm :
        (∑ k : Fin n, ∑ m : Fin n,
            invJacMatrix F k i * invJacMatrix F m j * pderiv k (pderiv m P)) =
          ∑ k : Fin n, ∑ m : Fin n,
            invJacMatrix F k j * invJacMatrix F m i * pderiv k (pderiv m P) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro k _
      rw [pderiv_comm k m P]
      ring
    rw [hsymm]
    have hcancel :
        ∀ (u v w : MvPolynomial (Fin n) R), (u + w) - (v + w) = u - v := by
      intro u v w; ring
    rw [hcancel, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [coeffDiff, invJacDeriv]
    ring
  have hzero_on_F : ∀ l : Fin n, ∑ m : Fin n, coeffDiff m * pderiv m (F l) = 0 := by
    intro l
    rw [← hcomm_act (F l), invJacDeriv_coord hdet j l, invJacDeriv_coord hdet i l]
    split_ifs <;> simp [invJacDeriv]
  have hcoeff_zero : ∀ r : Fin n, coeffDiff r = 0 := by
    intro r
    have hsum0 :
        ∑ l : Fin n, invJacMatrix F r l * (∑ m : Fin n, coeffDiff m * pderiv m (F l)) = 0 := by
      simp_rw [hzero_on_F, mul_zero, Finset.sum_const_zero]
    simp_rw [Finset.mul_sum] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hswap :
        ∀ m : Fin n,
          ∑ l : Fin n, invJacMatrix F r l * (coeffDiff m * pderiv m (F l)) =
            coeffDiff m * ∑ l : Fin n, invJacMatrix F r l * pderiv m (F l) := by
      intro m
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _; ring
    simp_rw [hswap, invJacMatrix_mul_jacobianMatrix hdet] at hsum0
    simpa using hsum0
  apply weylAlgebra_ext; intro P
  rw [← sub_eq_zero, ← weylAct_sub]
  simp only [weylAct_sub, weylAct_mul, weylAct_weylLiftedD]
  rw [hcomm_act P]
  simp [hcoeff_zero]

/-- **Canonical Weyl Algebra Endomorphism Lift `Φ_F`** of any polynomial map
`F : 𝔸^n_R → 𝔸^n_R` with invertible Jacobian determinant over a characteristic-zero domain `R`. -/
noncomputable def weylMapLift {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (F : Fin n → MvPolynomial (Fin n) R) (hdet : IsUnit (jacobianMatrix F).det) :
    WeylAlgebra n R →ₐ[R] WeylAlgebra n R :=
  weylAlgebraLift (weylLiftedX F) (weylLiftedD F)
    (weylLiftedX_comm F)
    (weylLiftedD_comm hdet)
    (weylLiftedD_mul_weylLiftedX_sub_same hdet)
    (fun _ _ hij => weylLiftedD_mul_weylLiftedX_eq_of_ne hdet hij)

@[simp]
theorem weylMapLift_weylX {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (F : Fin n → MvPolynomial (Fin n) R) (hdet : IsUnit (jacobianMatrix F).det) (i : Fin n) :
    weylMapLift F hdet (weylX i) = polyToWeyl (F i) :=
  weylAlgebraLift_weylX _ _ _ _ _ _ i

@[simp]
theorem weylMapLift_weylD {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (F : Fin n → MvPolynomial (Fin n) R) (hdet : IsUnit (jacobianMatrix F).det) (i : Fin n) :
    weylMapLift F hdet (weylD i) = weylLiftedD F i :=
  weylAlgebraLift_weylD _ _ _ _ _ _ i

/-- For every `A ∈ WeylAlgebra n R`, acting with `weylMapLift F hdet A` on `1 ∈ K[X]` produces a
polynomial in the subalgebra `K[F_1, ..., F_n] = Set.range (MvPolynomial.aeval (R := R) F)`. -/
theorem weylAct_weylMapLift_one_mem_range_aeval {n : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R]
    (F : Fin n → MvPolynomial (Fin n) R) (hdet : IsUnit (jacobianMatrix F).det)
    (A : WeylAlgebra n R) :
    weylAct (weylMapLift F hdet A) 1 ∈ Set.range (MvPolynomial.aeval (R := R) F) := by
  let W : Subalgebra R (WeylAlgebra n R) :=
    { carrier := {B | ∀ Q : MvPolynomial (Fin n) R,
        weylAct (weylMapLift F hdet B) (MvPolynomial.aeval (R := R) F Q) ∈
          Set.range (MvPolynomial.aeval (R := R) F)}
      mul_mem' := fun {B₁ B₂} h₁ h₂ Q => by
        rw [map_mul, weylAct_mul]
        rcases h₂ Q with ⟨Q₁, hQ₁⟩
        rw [← hQ₁]
        exact h₁ Q₁
      one_mem' := fun Q => ⟨Q, by simp⟩
      add_mem' := fun {B₁ B₂} h₁ h₂ Q => by
        rw [map_add, weylAct_add]
        rcases h₁ Q with ⟨Q₁, hQ₁⟩
        rcases h₂ Q with ⟨Q₂, hQ₂⟩
        exact ⟨Q₁ + Q₂, by rw [map_add, hQ₁, hQ₂]⟩
      zero_mem' := fun _ => ⟨0, by simp⟩
      algebraMap_mem' := fun r Q => by
        rw [AlgHom.commutes, weylAct_algebraMap]
        exact ⟨r • Q, by rw [map_smul]⟩ }
  have htop : W = ⊤ :=
    weylAlgebra_subalgebra_eq_top W
      (fun i Q => by
        rw [weylMapLift_weylX, weylAct_polyToWeyl]
        exact ⟨X i * Q, by rw [map_mul, MvPolynomial.aeval_X]⟩)
      (fun i Q => by
        rw [weylMapLift_weylD, weylAct_weylLiftedD, invJacDeriv_aeval hdet]
        exact ⟨pderiv i Q, rfl⟩)
  have hA : A ∈ W := by rw [htop]; trivial
  simpa using hA 1

/-- **Characteristic-Zero `DC_n ⟹ JC_n` Theorem (`dixmierConjectureAt_implies_jacobianConjectureAt`)**:
for every rank `n : ℕ` and every characteristic-zero field `K`, the rank-`n` Dixmier Conjecture
implies the rank-`n` Jacobian Conjecture. -/
theorem dixmierConjectureAt_implies_jacobianConjectureAt (n : ℕ) (K : Type*)
    [Field K] [CharZero K] :
    DixmierConjectureAt n K → JacobianConjectureAt n K := by
  intro hDC F hdet
  have hsurj : Function.Surjective (weylMapLift F hdet) := (hDC (weylMapLift F hdet)).2
  have hexG : ∀ i : Fin n, ∃ g : MvPolynomial (Fin n) K, MvPolynomial.aeval F g = X i := by
    intro i
    rcases hsurj (weylX i) with ⟨A, hA⟩
    rcases weylAct_weylMapLift_one_mem_range_aeval F hdet A with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [hg, hA, weylAct_weylX, mul_one]
  choose G hG using hexG
  have hGF : polyMapComp G F = polyMapId n K := funext hG
  have hcomp_id :
      (MvPolynomial.aeval (R := K) F).comp (MvPolynomial.aeval (R := K) G) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hG i]
  have hFG : polyMapComp F G = polyMapId n K := by
    ext i : 1
    apply aeval_injective_of_isUnit_jacobianDet (R := K) hdet
    have hval := AlgHom.congr_fun hcomp_id (F i)
    dsimp [polyMapComp, polyMapId] at hval ⊢
    rw [hval, MvPolynomial.aeval_X]
  exact ⟨G, hGF, hFG⟩

end ChainRuleAndWeylLift

section HigherRankRefutation

/-- Pointwise evaluation `p ↦ (F_1(p), ..., F_n(p))` of a polynomial map `F` on `R^n`. -/
noncomputable def evalPolyMap {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (p : Fin n → R) : Fin n → R :=
  fun i => MvPolynomial.eval p (F i)

theorem eval_aeval_eq_evalPolyMap {n : ℕ} {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) (p : Fin n → R) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.eval p (MvPolynomial.aeval F P) = MvPolynomial.eval (evalPolyMap F p) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf => simp [map_mul, hf, evalPolyMap]

theorem not_isInvertiblePolyMap_of_eval_collision {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} {p q : Fin n → R}
    (hpq : p ≠ q) (hcol : evalPolyMap F p = evalPolyMap F q) :
    ¬ IsInvertiblePolyMap F := by
  rintro ⟨G, hGF, -⟩
  apply hpq
  ext i
  have hi := congrFun hGF i
  dsimp [polyMapComp, polyMapId] at hi
  have hp_val := congrArg (MvPolynomial.eval p) hi
  have hq_val := congrArg (MvPolynomial.eval q) hi
  rw [eval_aeval_eq_evalPolyMap, MvPolynomial.eval_X] at hp_val hq_val
  rw [← hp_val, ← hq_val, hcol]

theorem weylX_notMem_range_weylMapLift_of_eval_collision {n : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R]
    {F : Fin n → MvPolynomial (Fin n) R} (hdet : IsUnit (jacobianMatrix F).det)
    {p q : Fin n → R} {i : Fin n}
    (hpq : p i ≠ q i) (hcol : evalPolyMap F p = evalPolyMap F q) :
    weylX i ∉ Set.range (weylMapLift F hdet) := by
  rintro ⟨A, hA⟩
  rcases weylAct_weylMapLift_one_mem_range_aeval F hdet A with ⟨g, hg⟩
  have hXi : MvPolynomial.aeval F g = X i := by
    rw [hg, hA, weylAct_weylX, mul_one]
  have hp_val := congrArg (MvPolynomial.eval p) hXi
  have hq_val := congrArg (MvPolynomial.eval q) hXi
  rw [eval_aeval_eq_evalPolyMap, MvPolynomial.eval_X] at hp_val hq_val
  apply hpq
  rw [← hp_val, ← hq_val, hcol]

/-- Prepending an identity coordinate `X_0` to `F : 𝔸^m_R → 𝔸^m_R` to obtain
`prependIdPolyMap F : 𝔸^{m+1}_R → 𝔸^{m+1}_R`. -/
noncomputable def prependIdPolyMap {m : ℕ} {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin m) R) : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R :=
  Fin.cases (X 0) (fun i => MvPolynomial.rename Fin.succ (F i))

theorem jacobianMatrix_prependIdPolyMap_det {m : ℕ} {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin m) R) :
    (jacobianMatrix (prependIdPolyMap F)).det =
      MvPolynomial.rename Fin.succ (jacobianMatrix F).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single 0]
  · have hA00 : jacobianMatrix (prependIdPolyMap F) 0 0 = 1 := by
      simp [jacobianMatrix, prependIdPolyMap]
    rw [Fin.val_zero, pow_zero, one_mul, hA00, one_mul]
    have hsub :
        (jacobianMatrix (prependIdPolyMap F)).submatrix Fin.succ (Fin.succAbove 0) =
          (MvPolynomial.rename (R := R) (Fin.succ : Fin m → Fin (m + 1))).toRingHom.mapMatrix
            (jacobianMatrix F) := by
      refine Matrix.ext fun r c => ?_
      simp only [Matrix.submatrix_apply, Fin.zero_succAbove, jacobianMatrix, Matrix.of_apply,
        prependIdPolyMap, Fin.cases_succ, RingHom.mapMatrix_apply, Matrix.map_apply]
      exact MvPolynomial.pderiv_rename (Fin.succ_injective m) c (F r)
    rw [hsub, ← RingHom.map_det]
    rfl
  · intro j _ hj0
    have hA0j : jacobianMatrix (prependIdPolyMap F) 0 j = 0 := by
      simp [jacobianMatrix, prependIdPolyMap, pderiv_X_of_ne (Ne.symm hj0)]
    rw [hA0j, mul_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ 0) hnot

theorem evalPolyMap_prependIdPolyMap {m : ℕ} {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin m) R) (r : R) (p : Fin m → R) :
    evalPolyMap (prependIdPolyMap F) (Fin.cases r p) = Fin.cases r (evalPolyMap F p) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [evalPolyMap, prependIdPolyMap]
  · simp only [evalPolyMap, prependIdPolyMap, Fin.cases_succ, MvPolynomial.eval_rename]
    have hcomp : (Fin.cases r p : Fin (m + 1) → R) ∘ Fin.succ = p := by
      ext k; simp
    rw [hcomp]

/-- **Alpöge's degree-nine Jacobian-one polynomial endomorphism of `𝔸^3_K`**
(Kanel-Belov & Fedorov, `arXiv:2610.33919v2`, §1.1):
with `h = 1 + x y`,
`F_1 = -(1/2)(h^3 z + y^2 h (4 + 3 x y))`,
`F_2 = y + 3 x h^2 z + 3 x y^2 (4 + 3 x y)`,
`F_3 = 2 x - 3 x^2 y - x^3 z`. -/
noncomputable def alpogeMapRankThree (K : Type*) [Field K] :
    Fin 3 → MvPolynomial (Fin 3) K :=
  let x : MvPolynomial (Fin 3) K := X 0
  let y : MvPolynomial (Fin 3) K := X 1
  let z : MvPolynomial (Fin 3) K := X 2
  let h : MvPolynomial (Fin 3) K := C 1 + x * y
  ![ C (-(2 : K)⁻¹) * (h ^ 3 * z + y ^ 2 * h * (C 4 + C 3 * x * y)),
     y + C 3 * x * h ^ 2 * z + C 3 * x * y ^ 2 * (C 4 + C 3 * x * y),
     C 2 * x - C 3 * x ^ 2 * y - x ^ 3 * z ]

/-- The Jacobian determinant of `alpogeMapRankThree K` is identically `1`. -/
theorem alpogeMapRankThree_jacobianDet_eq_one (K : Type*) [Field K] [CharZero K] :
    (jacobianMatrix (alpogeMapRankThree K)).det = 1 := by
  let x : MvPolynomial (Fin 3) K := X 0
  let y : MvPolynomial (Fin 3) K := X 1
  let z : MvPolynomial (Fin 3) K := X 2
  let h : MvPolynomial (Fin 3) K := C 1 + x * y
  let Ptop : MvPolynomial (Fin 3) K := h ^ 3 * z + y ^ 2 * h * (C 4 + C 3 * x * y)
  have htwo_ne : (C (2 : K) : MvPolynomial (Fin 3) K) ≠ 0 := by
    simp
  apply mul_left_cancel₀ htwo_ne
  rw [mul_one, Matrix.det_fin_three]
  have hhalf : (C (2 : K) : MvPolynomial (Fin 3) K) * C (-(2 : K)⁻¹) = -1 := by
    rw [← map_mul, mul_neg, mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_neg, map_one]
  have hrow0 : ∀ j : Fin 3,
      C (2 : K) * jacobianMatrix (alpogeMapRankThree K) 0 j = - pderiv j Ptop := by
    intro j
    change C (2 : K) * pderiv j (C (-(2 : K)⁻¹) * Ptop) = - pderiv j Ptop
    rw [pderiv_C_mul, ← mul_assoc, hhalf, neg_one_mul]
  have hdist :
      ∀ (a00 a01 a02 a10 a11 a12 a20 a21 a22 : MvPolynomial (Fin 3) K),
        C (2 : K) *
            (a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 +
              a01 * a12 * a20 + a02 * a10 * a21 - a02 * a11 * a20) =
          (C (2 : K) * a00) * (a11 * a22 - a12 * a21) -
            (C (2 : K) * a01) * (a10 * a22 - a12 * a20) +
            (C (2 : K) * a02) * (a10 * a21 - a11 * a20) := by
    intros; ring
  rw [hdist, hrow0 0, hrow0 1, hrow0 2]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  dsimp [jacobianMatrix, alpogeMapRankThree, Ptop, h, x, y, z]
  simp only [pow_succ, pow_zero, one_mul, map_add, map_sub, map_one, pderiv_mul, pderiv_C,
    pderiv_one, pderiv_X_self, pderiv_X_of_ne h01, pderiv_X_of_ne h02,
    pderiv_X_of_ne h10, pderiv_X_of_ne h12,
    pderiv_X_of_ne h20, pderiv_X_of_ne h21]
  have hC2 : (C (2 : K) : MvPolynomial (Fin 3) K) = 2 := map_ofNat C 2
  have hC3 : (C (3 : K) : MvPolynomial (Fin 3) K) = 3 := map_ofNat C 3
  have hC4 : (C (4 : K) : MvPolynomial (Fin 3) K) = 4 := map_ofNat C 4
  rw [hC2, hC3, hC4]
  ring

/-- First collision point `(0, 0, -1/4)` for `alpogeMapRankThree K`. -/
noncomputable def alpogePointFirst (K : Type*) [Field K] : Fin 3 → K :=
  ![0, 0, -(4 : K)⁻¹]

/-- Second collision point `(1, -3/2, 13/2)` for `alpogeMapRankThree K`. -/
noncomputable def alpogePointSecond (K : Type*) [Field K] : Fin 3 → K :=
  ![1, -(3 : K) / 2, (13 : K) / 2]

theorem alpogePointFirst_ne_alpogePointSecond (K : Type*) [Field K] :
    alpogePointFirst K 0 ≠ alpogePointSecond K 0 := by
  simp [alpogePointFirst, alpogePointSecond]

theorem evalPolyMap_alpogeMapRankThree_collision (K : Type*) [Field K] [CharZero K] :
    evalPolyMap (alpogeMapRankThree K) (alpogePointFirst K) =
      evalPolyMap (alpogeMapRankThree K) (alpogePointSecond K) := by
  ext i
  fin_cases i <;>
  · simp [evalPolyMap, alpogeMapRankThree, alpogePointFirst, alpogePointSecond]
    field_simp
    norm_num

/-- Explicit existence in every dimension `n ≥ 3` of a Jacobian-one polynomial map with a rational
fiber collision. -/
theorem exists_jacobianOne_collision_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (K : Type*) [Field K] [CharZero K] :
    ∃ (F : Fin n → MvPolynomial (Fin n) K) (p q : Fin n → K) (i : Fin n),
      (jacobianMatrix F).det = 1 ∧ p i ≠ q i ∧ evalPolyMap F p = evalPolyMap F q := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨alpogeMapRankThree K, alpogePointFirst K, alpogePointSecond K, 0,
      alpogeMapRankThree_jacobianDet_eq_one K,
      alpogePointFirst_ne_alpogePointSecond K,
      evalPolyMap_alpogeMapRankThree_collision K⟩
  | succ m _ ih =>
    rcases ih with ⟨F, p, q, i, hdet, hpq, hcol⟩
    refine ⟨prependIdPolyMap F, Fin.cases 0 p, Fin.cases 0 q, i.succ, ?_, ?_, ?_⟩
    · rw [jacobianMatrix_prependIdPolyMap_det, hdet, map_one]
    · simpa using hpq
    · rw [evalPolyMap_prependIdPolyMap, evalPolyMap_prependIdPolyMap, hcol]

/-- **Refutation of `JC_n` for all `n ≥ 3`** over every characteristic-zero field `K`. -/
theorem not_jacobianConjectureAt_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (K : Type*) [Field K] [CharZero K] :
    ¬ JacobianConjectureAt n K := by
  intro hJC
  obtain ⟨F, p, q, i, hdet, hpq_i, hcol⟩ := exists_jacobianOne_collision_of_three_le hn K
  have hunit : IsUnit (jacobianMatrix F).det := by rw [hdet]; exact isUnit_one
  have hpq : p ≠ q := fun h => hpq_i (congrFun h i)
  exact not_isInvertiblePolyMap_of_eval_collision hpq hcol (hJC F hunit)

/-- **Explicit injective non-surjective Weyl algebra endomorphism in all ranks `n ≥ 3`**:
for every `n ≥ 3` and every characteristic-zero field `K`, there exists a unital `K`-algebra
endomorphism `φ : WeylAlgebra n K →ₐ[K] WeylAlgebra n K` and a coordinate generator `weylX i`
such that `φ` is injective and `weylX i ∉ Set.range φ`. -/
theorem exists_nonSurjective_weylEndomorphism_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (K : Type*) [Field K] [CharZero K] :
    ∃ (φ : WeylAlgebra n K →ₐ[K] WeylAlgebra n K) (i : Fin n),
      Function.Injective φ ∧ weylX i ∉ Set.range φ := by
  obtain ⟨F, p, q, i, hdet, hpq_i, hcol⟩ := exists_jacobianOne_collision_of_three_le hn K
  have hunit : IsUnit (jacobianMatrix F).det := by rw [hdet]; exact isUnit_one
  exact ⟨weylMapLift F hunit, i,
    weylAlgebra_endHom_injective (weylMapLift F hunit),
    weylX_notMem_range_weylMapLift_of_eval_collision hunit hpq_i hcol⟩

/-- **Refutation of the Dixmier Conjecture `DC_n` for all `n ≥ 3`** over every characteristic-zero
field `K`. -/
theorem not_dixmierConjectureAt_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (K : Type*) [Field K] [CharZero K] :
    ¬ DixmierConjectureAt n K := by
  intro hDC
  obtain ⟨φ, i, _, hnot⟩ := exists_nonSurjective_weylEndomorphism_of_three_le hn K
  exact hnot ((hDC φ).2 (weylX i))

end HigherRankRefutation

end TruthMines.DixmierConjecture
