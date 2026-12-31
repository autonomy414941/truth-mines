/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TruthMines.Core.LinearAlgebra.HermitianVariational.SortedSpectrum
public import TruthMines.Core.LinearAlgebra.Majorization.Basic

import TruthMines.Core.LinearAlgebra.PlaneRotations.Plane
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Schur–Horn Theorem

This module proves the full **Schur–Horn Theorem** (Schur 1923; Horn 1954) for Hermitian matrices
over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) and real symmetric matrices (cf. the Schur–Horn motivation
for eigenvalue ordering noted in `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`).

* **Schur's Theorem** (`schur_diag_isMajorizedBy_eigenvalues`): for every Hermitian matrix
  `A : Matrix ι ι 𝕜`, the diagonal `fun i => RCLike.re (A i i)` equals
  `unitaryStochastic hA.eigenvectorUnitary *ᵥ hA.eigenvalues`, where
  `(unitaryStochastic U) i j = ‖U i j‖ ^ 2` is doubly stochastic, and hence is majorized by
  `hA.eigenvalues` (and by `matrixSortedEigenvalues hA`).
* **Horn's Theorem** (`horn_real_symmetric`, `horn_hermitian`): conversely, if `d, λ : ι → ℝ`
  satisfy `IsMajorizedBy d λ`, a constructive inductive 2×2 real Givens-rotation procedure produces
  a real orthogonal matrix `Q ∈ Matrix.unitaryGroup ι ℝ` (and its lift to `Matrix.unitaryGroup ι 𝕜`)
  such that `A = Q * Matrix.diagonal λ * star Q` has diagonal `d` and sorted eigenvalues
  `sortDesc λ`.
* **Full Schur–Horn Equivalence** (`schurHorn_iff`, `schurHorn_real_symmetric_iff`,
  `schurHorn_convexHull_perm_iff`): `IsMajorizedBy d λ` (equivalently, `d` lies in the
  permutohedron `convexHull ℝ (Set.range fun σ => λ ∘ σ)`) if and only if there exists a Hermitian
  (equivalently, real symmetric) matrix with diagonal `d` and sorted eigenvalues `sortDesc λ`.

## References

* I. Schur, "Über eine Klasse von Mittelbildungen mit Anwendungen auf die Determinantentheorie",
  *Sitzungsber. Berl. Math. Ges.* **22** (1923), 9–20.
* A. Horn, "Doubly stochastic matrices and the diagonal of a rotation matrix",
  *Amer. J. Math.* **76** (1954), 620–630.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  Theorems 4.3.45 and 4.3.48.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  Section II.1 and Exercise II.1.12.
-/

set_option autoImplicit false

open Finset Matrix
open scoped Matrix

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.Majorization

section UnitaryStochastic

variable {𝕜 : Type*} [RCLike 𝕜]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **unitary-stochastic** (unistochastic / orthostochastic) matrix associated to a unitary
matrix `U ∈ Matrix.unitaryGroup ι 𝕜`, with `(i, j)`-entry `‖U i j‖ ^ 2`. -/
def unitaryStochastic (U : Matrix.unitaryGroup ι 𝕜) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ‖(U : Matrix ι ι 𝕜) i j‖ ^ 2

/-- Every unitary-stochastic matrix is doubly stochastic. -/
theorem unitaryStochastic_mem_doublyStochastic (U : Matrix.unitaryGroup ι 𝕜) :
    unitaryStochastic U ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
  · have hmul : ((U : Matrix ι ι 𝕜) * star (U : Matrix ι ι 𝕜)) i i = 1 := by
      rw [Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.one_apply_eq]
    have hre := congrArg RCLike.re hmul
    simp only [Matrix.mul_apply, Matrix.star_apply, map_sum, RCLike.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnorm : ((U : Matrix ι ι 𝕜) i j) * star ((U : Matrix ι ι 𝕜) i j) =
        ((‖(U : Matrix ι ι 𝕜) i j‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.mul_conj]
      norm_cast
    rw [hnorm, RCLike.ofReal_re]
    rfl
  · have hmul : (star (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)) j j = 1 := by
      rw [Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_apply_eq]
    have hre := congrArg RCLike.re hmul
    simp only [Matrix.mul_apply, Matrix.star_apply, map_sum, RCLike.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnorm : star ((U : Matrix ι ι 𝕜) i j) * ((U : Matrix ι ι 𝕜) i j) =
        ((‖(U : Matrix ι ι 𝕜) i j‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_mul]
      norm_cast
    rw [hnorm, RCLike.ofReal_re]
    rfl

end UnitaryStochastic

section Schur

variable {𝕜 : Type*} [RCLike 𝕜]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The decreasing rearrangement of `hA.eigenvalues` coincides with `hA.eigenvalues₀`. -/
theorem sortDesc_eigenvalues_eq_eigenvalues₀ {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    sortDesc hA.eigenvalues = hA.eigenvalues₀ := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hcomp : hA.eigenvalues ∘ e = hA.eigenvalues₀ := by
    ext i
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [sortDesc_eq_of_antitone (e := e) (hcomp.symm ▸ hA.eigenvalues₀_antitone), hcomp]

/-- The decreasing rearrangement of `HermitianVariational.matrixSortedEigenvalues hA` coincides
with `hA.eigenvalues₀` (up to `Fin.cast`). -/
theorem sortDesc_matrixSortedEigenvalues {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card (Fin (Fintype.card ι)))) :
    sortDesc (HermitianVariational.matrixSortedEigenvalues hA) i =
      hA.eigenvalues₀ (i.cast (Fintype.card_fin _)) := by
  rw [sortDesc_eq_rev_of_monotone (HermitianVariational.matrixSortedEigenvalues_monotone hA)]
  simp [HermitianVariational.matrixSortedEigenvalues_eq_eigenvalues₀_rev]

/-- The real diagonal of a Hermitian matrix `A` is the image of `hA.eigenvalues` under the
unitary-stochastic matrix `unitaryStochastic hA.eigenvectorUnitary`. -/
theorem schur_diag_eq_unitaryStochastic_mulVec {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (fun i => RCLike.re (A i i)) =
      unitaryStochastic hA.eigenvectorUnitary *ᵥ hA.eigenvalues := by
  ext i
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hii : A i i =
      ∑ j, ((hA.eigenvalues j : ℝ) : 𝕜) *
        ((hA.eigenvectorUnitary : Matrix ι ι 𝕜) i j *
          star ((hA.eigenvectorUnitary : Matrix ι ι 𝕜) i j)) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp only [Function.comp_apply]
    ring
  rw [hii, map_sum]
  simp only [mulVec, dotProduct, unitaryStochastic, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnorm : ((hA.eigenvectorUnitary : Matrix ι ι 𝕜) i j) *
      star ((hA.eigenvectorUnitary : Matrix ι ι 𝕜) i j) =
      ((‖(hA.eigenvectorUnitary : Matrix ι ι 𝕜) i j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.mul_conj]
    norm_cast
  rw [hnorm, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_comm]

/-- **Schur's Theorem** (Schur 1923; Horn–Johnson Theorem 4.3.45; Bhatia Exercise II.1.12):
the real diagonal of a Hermitian matrix `A : Matrix ι ι 𝕜` is majorized by `hA.eigenvalues`. -/
theorem schur_diag_isMajorizedBy_eigenvalues {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    IsMajorizedBy (fun i => RCLike.re (A i i)) hA.eigenvalues := by
  rw [schur_diag_eq_unitaryStochastic_mulVec hA]
  exact isMajorizedBy_mulVec_of_mem_doublyStochastic
    (unitaryStochastic_mem_doublyStochastic hA.eigenvectorUnitary) hA.eigenvalues

/-- **Schur's Theorem** in terms of `hA.eigenvalues₀` (via `Fintype.equivFin ι`). -/
theorem schur_diag_isMajorizedBy_eigenvalues₀ {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    IsMajorizedBy (fun i => RCLike.re (A i i)) (hA.eigenvalues₀ ∘ Fintype.equivFin ι) := by
  have h := schur_diag_isMajorizedBy_eigenvalues hA
  have heq : (hA.eigenvalues₀ ∘ Fintype.equivFin ι) ∘ (Fintype.equivFin ι).symm =
      hA.eigenvalues₀ := by
    ext i; simp
  have hsd : sortDesc (hA.eigenvalues₀ ∘ Fintype.equivFin ι) = sortDesc hA.eigenvalues := by
    rw [sortDesc_eigenvalues_eq_eigenvalues₀ hA]
    exact (sortDesc_eq_of_antitone (e := (Fintype.equivFin ι).symm)
      (heq.symm ▸ hA.eigenvalues₀_antitone)).trans heq
  obtain ⟨σ, hσ⟩ := sortDesc_eq_iff_exists_perm.mp hsd.symm
  rw [hσ, isMajorizedBy_comp_perm_right_iff] at h
  exact h

/-- **Schur's Theorem** in terms of `HermitianVariational.matrixSortedEigenvalues hA`. -/
theorem schur_diag_isMajorizedBy_matrixSortedEigenvalues {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    IsMajorizedBy (fun i => RCLike.re (A i i))
      (HermitianVariational.matrixSortedEigenvalues hA ∘ Fintype.equivFin ι) := by
  have h := schur_diag_isMajorizedBy_eigenvalues₀ hA
  have hrev :
      HermitianVariational.matrixSortedEigenvalues hA ∘ Fintype.equivFin ι =
        (hA.eigenvalues₀ ∘ Fintype.equivFin ι) ∘
          ((Fintype.equivFin ι).trans (Fin.revPerm.trans (Fintype.equivFin ι).symm)) := by
    ext i
    simp [HermitianVariational.matrixSortedEigenvalues_eq_eigenvalues₀_rev]
  rw [hrev, isMajorizedBy_comp_perm_right_iff]
  exact h

end Schur

section UnitaryHelpers

variable {𝕜 : Type*} [RCLike 𝕜]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every permutation matrix is unitary. -/
theorem permMatrix_mem_unitaryGroup (σ : Equiv.Perm ι) :
    σ.permMatrix 𝕜 ∈ Matrix.unitaryGroup ι 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff]
  change σ.permMatrix 𝕜 * (σ.permMatrix 𝕜)ᴴ = 1
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Lifting a real orthogonal matrix along `algebraMap ℝ 𝕜` yields a unitary matrix over `𝕜`. -/
def unitaryGroupMapReal (Q : Matrix.unitaryGroup ι ℝ) : Matrix.unitaryGroup ι 𝕜 :=
  ⟨(Q : Matrix ι ι ℝ).map (algebraMap ℝ 𝕜), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star ((Q : Matrix ι ι ℝ).map (algebraMap ℝ 𝕜)) =
        (star (Q : Matrix ι ι ℝ)).map (algebraMap ℝ 𝕜) := by
      ext i j
      simp [Matrix.star_apply, RCLike.star_def]
    rw [hstar, ← Matrix.map_mul, Matrix.mem_unitaryGroup_iff.mp Q.2]
    ext i j
    simp [Matrix.one_apply]⟩

/-- Unitary conjugation of a real diagonal matrix is Hermitian. -/
theorem isHermitian_conj_diagonal (U : Matrix.unitaryGroup ι 𝕜) (μ : ι → ℝ) :
    ((U : Matrix ι ι 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ μ) * star (U : Matrix ι ι 𝕜)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  change ((U : Matrix ι ι 𝕜)ᴴ)ᴴ * ((Matrix.diagonal (RCLike.ofReal ∘ μ))ᴴ * (U : Matrix ι ι 𝕜)ᴴ) = _
  rw [Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  have hdiag : star (RCLike.ofReal ∘ μ) = (RCLike.ofReal ∘ μ : ι → 𝕜) := by
    ext i
    simp [RCLike.star_def]
  rw [hdiag, ← Matrix.mul_assoc]
  rfl

/-- The sorted eigenvalues `eigenvalues₀` of `U * diagonal μ * star U` equal `sortDesc μ`. -/
theorem eigenvalues₀_conj_diagonal (U : Matrix.unitaryGroup ι 𝕜) (μ : ι → ℝ) :
    (isHermitian_conj_diagonal U μ).eigenvalues₀ = sortDesc μ := by
  let A := (U : Matrix ι ι 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ μ) * star (U : Matrix ι ι 𝕜)
  have hA : A.IsHermitian := isHermitian_conj_diagonal U μ
  have hchar : A.charpoly = (Matrix.diagonal (RCLike.ofReal ∘ μ)).charpoly := by
    dsimp [A]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp U.2,
      Matrix.one_mul]
  have hroots : A.charpoly.roots = Multiset.map (RCLike.ofReal ∘ μ) Finset.univ.val := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort_μ : (A.charpoly.roots.map (@RCLike.re 𝕜 _)).sort (· ≥ ·) = List.ofFn (sortDesc μ) := by
    rw [hroots, Multiset.map_map]
    have hcomp : (@RCLike.re 𝕜 _) ∘ (RCLike.ofReal ∘ μ) = μ := by
      ext i; simp
    rw [hcomp]
    have hmap : Multiset.map μ Finset.univ.val =
        Multiset.map (sortDesc μ) Finset.univ.val := by
      have huniv : Finset.univ.map (sortDescEquiv μ).toEmbedding = (Finset.univ : Finset ι) :=
        Finset.map_univ_equiv (sortDescEquiv μ)
      rw [← huniv, Finset.map_val, Multiset.map_map]
      rfl
    rw [hmap, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact (sortDesc_antitone μ).sortedGE_ofFn
  have hsort_A := hA.sort_roots_charpoly_eq_eigenvalues₀
  exact List.ofFn_injective (hsort_A.symm.trans hsort_μ)

end UnitaryHelpers

section HornConstruction

private lemma planeRotation_mem_unitaryGroup {m : ℕ} {a b : Fin m} (hab : a ≠ b)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    PlaneRotations.planeRotation a b c s ∈ Matrix.unitaryGroup (Fin m) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (PlaneRotations.planeRotation_mem_SO hab hcs)).1

private lemma givens_conj_diagonal_apply {m : ℕ} {a b : Fin m} (hab : a ≠ b)
    {c s : ℝ} (μ : Fin m → ℝ) :
    (PlaneRotations.planeRotation a b c s * Matrix.diagonal μ * star (PlaneRotations.planeRotation a b c s)) a a =
      c ^ 2 * μ a + s ^ 2 * μ b ∧
    (PlaneRotations.planeRotation a b c s * Matrix.diagonal μ * star (PlaneRotations.planeRotation a b c s)) b b =
      s ^ 2 * μ a + c ^ 2 * μ b ∧
    (∀ i, i ≠ a → i ≠ b →
      (PlaneRotations.planeRotation a b c s * Matrix.diagonal μ * star (PlaneRotations.planeRotation a b c s)) i i = μ i) ∧
    (∀ i k, i ≠ a → k ≠ a → i ≠ k →
      (PlaneRotations.planeRotation a b c s * Matrix.diagonal μ * star (PlaneRotations.planeRotation a b c s)) i k = 0) := by
  have hM : ∀ i k,
      (PlaneRotations.planeRotation a b c s * Matrix.diagonal μ * star (PlaneRotations.planeRotation a b c s)) i k =
        ∑ j : Fin m, PlaneRotations.planeRotation a b c s i j * μ j * PlaneRotations.planeRotation a b c s k j := by
    intro i k
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM, Finset.sum_eq_add a b hab
      (fun j _ hj => by simp [PlaneRotations.planeRotation, hj.1, hj.2])
      (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [PlaneRotations.planeRotation, hab.symm]
    ring
  · rw [hM, Finset.sum_eq_add a b hab
      (fun j _ hj => by simp [PlaneRotations.planeRotation, hj.1, hj.2])
      (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [PlaneRotations.planeRotation, hab.symm]
    ring
  · intro i hia hib
    rw [hM, Finset.sum_eq_single i
      (fun j _ hji => by simp [PlaneRotations.planeRotation, hia, hib, hji.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [PlaneRotations.planeRotation, hia, hib]
  · intro i k hia hka hik
    rw [hM]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hib : i = b
    · rw [hib]
      have hkb : k ≠ b := fun h => hik (hib.trans h.symm)
      by_cases hkj : k = j
      · rw [← hkj]
        simp [PlaneRotations.planeRotation, hka, hkb, hab.symm]
      · simp [PlaneRotations.planeRotation, hka, hkb, hkj]
    · by_cases hij : i = j
      · rw [← hij]
        by_cases hkb : k = b
        · rw [hkb]
          simp [PlaneRotations.planeRotation, hia, hib, hab.symm]
        · simp [PlaneRotations.planeRotation, hka, hkb, hik.symm]
      · simp [PlaneRotations.planeRotation, hia, hib, hij]

/-- Block-diagonal embedding of an `n × n` real matrix `Q'` into `Fin (n + 1)`, fixing
coordinate `a` with `1` and acting by `Q'` on the remaining coordinates `a.succAbove`. -/
private def embedOrthogonal {n : ℕ} (a : Fin (n + 1)) (Q' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    match finSuccEquiv' a i, finSuccEquiv' a j with
    | none, none => 1
    | some r, some s => Q' r s
    | _, _ => 0

private lemma embedOrthogonal_mem_unitaryGroup {n : ℕ} (a : Fin (n + 1))
    (Q' : Matrix.unitaryGroup (Fin n) ℝ) :
    embedOrthogonal a (Q' : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.unitaryGroup (Fin (n + 1)) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply]
  rw [← Equiv.sum_comp (finSuccEquiv' a).symm, Fintype.sum_option]
  simp only [embedOrthogonal, Matrix.of_apply, Equiv.apply_symm_apply]
  cases hi : finSuccEquiv' a i with
  | none =>
    cases hj : finSuccEquiv' a j with
    | none =>
      have hij : i = j := (finSuccEquiv' a).injective (hi.trans hj.symm)
      simp [hij]
    | some s =>
      have hij : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
      simp [hij]
  | some r =>
    cases hj : finSuccEquiv' a j with
    | none =>
      have hij : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
      simp [hij]
    | some s =>
      simp only [mul_zero, zero_add]
      have hmul : ∑ x : Fin n, (Q' : Matrix (Fin n) (Fin n) ℝ) r x *
          (Q' : Matrix (Fin n) (Fin n) ℝ) s x =
          ((Q' : Matrix (Fin n) (Fin n) ℝ) * star (Q' : Matrix (Fin n) (Fin n) ℝ)) r s := by
        simp [Matrix.mul_apply, Matrix.star_apply]
      rw [hmul, Matrix.mem_unitaryGroup_iff.mp Q'.2, Matrix.one_apply]
      have hiff : r = s ↔ i = j := by
        constructor
        · rintro rfl; exact (finSuccEquiv' a).injective (hi.trans hj.symm)
        · rintro rfl; exact Option.some.inj (hi.symm.trans hj)
      by_cases hrs : r = s
      · simp [hrs, hiff.mp hrs]
      · simp [hrs, mt hiff.mpr hrs]

private lemma embedOrthogonal_conj_diag {n : ℕ} (a : Fin (n + 1))
    (Q' : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (μ' : Fin n → ℝ)
    (hM_sub : ∀ r s : Fin n, M (a.succAbove r) (a.succAbove s) = if r = s then μ' r else 0) :
    let P := embedOrthogonal a Q'
    (P * M * star P) a a = M a a ∧
    ∀ r : Fin n, (P * M * star P) (a.succAbove r) (a.succAbove r) =
      (Q' * Matrix.diagonal μ' * star Q') r r := by
  intro P
  have hP_at : ∀ k, P a k = if k = a then 1 else 0 := by
    intro k
    dsimp [P, embedOrthogonal]
    rw [finSuccEquiv'_at]
    cases hk : finSuccEquiv' a k with
    | none =>
      have : k = a := (finSuccEquiv' a).injective (hk.trans (finSuccEquiv'_at a).symm)
      simp [this]
    | some _ =>
      have : k ≠ a := fun h => by rw [h, finSuccEquiv'_at] at hk; cases hk
      simp [this]
  constructor
  · simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial]
    rw [Finset.sum_eq_single a
      (fun k _ hka => by simp [hP_at k, hka])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single a
      (fun l _ hla => by simp [hP_at l, hla])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [hP_at a]
  · intro r
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.star_apply, star_trivial]
    rw [← Equiv.sum_comp (finSuccEquiv' a).symm, Fintype.sum_option]
    have hnone_out : P (a.succAbove r) ((finSuccEquiv' a).symm none) = 0 := by
      simp [P, embedOrthogonal, finSuccEquiv'_succAbove]
    rw [hnone_out, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_diagonal]
    have hP_rx : P (a.succAbove r) ((finSuccEquiv' a).symm (some x)) = Q' r x := by
      simp [P, embedOrthogonal, finSuccEquiv'_succAbove]
    rw [hP_rx]
    congr 1
    rw [Matrix.mul_apply, ← Equiv.sum_comp (finSuccEquiv' a).symm, Fintype.sum_option]
    have hnone_in : P (a.succAbove r) ((finSuccEquiv' a).symm none) = 0 := by
      simp [P, embedOrthogonal, finSuccEquiv'_succAbove]
    rw [hnone_in, zero_mul, zero_add]
    rw [Finset.sum_eq_single x]
    · have hP_rt : P (a.succAbove r) ((finSuccEquiv' a).symm (some x)) = Q' r x := by
        simp [P, embedOrthogonal, finSuccEquiv'_succAbove]
      have hsym_x : (finSuccEquiv' a).symm (some x) = a.succAbove x := rfl
      rw [hP_rt, hsym_x, hM_sub x x]; simp
    · intro t _ htx
      have hsym_t : (finSuccEquiv' a).symm (some t) = a.succAbove t := rfl
      have hsym_x : (finSuccEquiv' a).symm (some x) = a.succAbove x := rfl
      rw [hsym_t, hsym_x, hM_sub t x]
      simp [htx]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Inductive 2×2 real Givens-rotation construction for Horn's Theorem on antitone vectors
`d, μ : Fin n → ℝ` with `d ≺ μ` (Horn 1954; Horn–Johnson Theorem 4.3.48; Bhatia Ex. II.1.12). -/
private theorem horn_real_symmetric_antitone :
    ∀ {n : ℕ} (d μ : Fin n → ℝ),
      Antitone d → Antitone μ → IsMajorizedBy d μ →
      ∃ Q : Matrix.unitaryGroup (Fin n) ℝ,
        ∀ i, ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal μ *
          star (Q : Matrix (Fin n) (Fin n) ℝ)) i i = d i := by
  intro n
  induction n with
  | zero =>
    intro d μ _ _ _
    exact ⟨1, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro d μ hd hμ hmaj
    have hmaj' := (isMajorizedBy_of_antitone_iff hd hμ).mp hmaj
    have hd0_le_μ0 : d 0 ≤ μ 0 := by
      have h1 := hmaj'.1 1 (Nat.succ_le_succ (Nat.zero_le n))
      simpa using h1
    have hμlast_le_d0 : μ (Fin.last n) ≤ d 0 := by
      have hn := hmaj'.1 n (Nat.le_succ n)
      have hsum_d : ∑ i : Fin (n + 1), d i =
          (∑ i : Fin n, d ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_succ n)⟩) + d (Fin.last n) :=
        Fin.sum_univ_castSucc d
      have hsum_μ : ∑ i : Fin (n + 1), μ i =
          (∑ i : Fin n, μ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_succ n)⟩) + μ (Fin.last n) :=
        Fin.sum_univ_castSucc μ
      have hd_last_le_d0 : d (Fin.last n) ≤ d 0 := hd (Fin.zero_le _)
      linarith [hmaj'.2]
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i => μ i ≤ d 0
    have hS_ne : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμlast_le_d0⟩⟩
    let k : Fin (n + 1) := S.min' hS_ne
    have hk_le : μ k ≤ d 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hk_min : ∀ r : Fin (n + 1), r < k → d 0 < μ r := by
      intro r hr
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hle⟩)) hr
    by_cases hk0 : k = 0
    · -- Case 1: μ 0 = d 0. Recurse directly on the tail.
      have hμ0_eq_d0 : μ 0 = d 0 := le_antisymm (hk0 ▸ hk_le) hd0_le_μ0
      let d' : Fin n → ℝ := d ∘ Fin.succ
      let μ' : Fin n → ℝ := μ ∘ Fin.succ
      have hd' : Antitone d' := fun a b hab => hd (Fin.succ_le_succ_iff.mpr hab)
      have hμ' : Antitone μ' := fun a b hab => hμ (Fin.succ_le_succ_iff.mpr hab)
      have hmaj_tail : IsMajorizedBy d' μ' := by
        rw [isMajorizedBy_of_antitone_iff hd' hμ']
        refine ⟨fun m hm => ?_, ?_⟩
        · have h1 := hmaj'.1 (m + 1) (Nat.succ_le_succ hm)
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
          have hd_pre :
              (∑ i : Fin m, d ⟨i.succ.val, lt_of_lt_of_le i.succ.isLt (Nat.succ_le_succ hm)⟩) =
                ∑ i : Fin m, d' ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := rfl
          have hμ_pre :
              (∑ i : Fin m, μ ⟨i.succ.val, lt_of_lt_of_le i.succ.isLt (Nat.succ_le_succ hm)⟩) =
                ∑ i : Fin m, μ' ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := rfl
          have hd_0 : d ⟨(0 : Fin (m + 1)).val,
              lt_of_lt_of_le (0 : Fin (m + 1)).isLt (Nat.succ_le_succ hm)⟩ = d 0 := rfl
          have hμ_0 : μ ⟨(0 : Fin (m + 1)).val,
              lt_of_lt_of_le (0 : Fin (m + 1)).isLt (Nat.succ_le_succ hm)⟩ = μ 0 := rfl
          linarith
        · have hsum := hmaj'.2
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
          change ∑ i : Fin n, d i.succ = ∑ i : Fin n, μ i.succ
          linarith
      obtain ⟨Q', hQ'⟩ := ih d' μ' hd' hμ' hmaj_tail
      let P : Matrix.unitaryGroup (Fin (n + 1)) ℝ :=
        ⟨embedOrthogonal 0 (Q' : Matrix (Fin n) (Fin n) ℝ),
          embedOrthogonal_mem_unitaryGroup 0 Q'⟩
      refine ⟨P, fun i => ?_⟩
      have hconj := embedOrthogonal_conj_diag 0 (Q' : Matrix (Fin n) (Fin n) ℝ)
        (Matrix.diagonal μ) μ' (fun r s => by
          simp [Matrix.diagonal_apply, μ'])
      refine Fin.cases ?_ ?_ i
      · simpa [P, hμ0_eq_d0] using hconj.1
      · intro r
        have hr := hconj.2 r
        simpa [P, Fin.succAbove_zero, d'] using hr.trans (hQ' r)
    · -- Case 2: k > 0, so a := k - 1 satisfies μ k ≤ d 0 < μ a.
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk0 (Fin.ext h)
      let a : Fin (n + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
      have ha_val : a.val = k.val - 1 := rfl
      have ha_lt_k : a < k := by show a.val < k.val; omega
      have hab : a ≠ k := ne_of_lt ha_lt_k
      have hd0_lt_μa : d 0 < μ a := hk_min a ha_lt_k
      have hdiff_pos : 0 < μ a - μ k := by linarith
      let t : ℝ := (d 0 - μ k) / (μ a - μ k)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hk_le) (le_of_lt hdiff_pos)
      have ht1 : t ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      let c : ℝ := Real.sqrt t
      let s : ℝ := Real.sqrt (1 - t)
      have hc2 : c ^ 2 = t := Real.sq_sqrt ht0
      have hs2 : s ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht1)
      have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
      let G : Matrix.unitaryGroup (Fin (n + 1)) ℝ :=
        ⟨PlaneRotations.planeRotation a k c s, planeRotation_mem_unitaryGroup hab hcs⟩
      let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        PlaneRotations.planeRotation a k c s * Matrix.diagonal μ * star (PlaneRotations.planeRotation a k c s)
      have hM₁ := givens_conj_diagonal_apply hab (c := c) (s := s) μ
      have hM₁_aa : M₁ a a = d 0 := by
        have h1 : M₁ a a = c ^ 2 * μ a + s ^ 2 * μ k := hM₁.1
        rw [h1, hc2, hs2]
        dsimp [t]
        have hne : μ a - μ k ≠ 0 := ne_of_gt hdiff_pos
        field_simp [hne]
        ring
      let ν : ℝ := μ a + μ k - d 0
      have hM₁_kk : M₁ k k = ν := by
        have h1 : M₁ k k = s ^ 2 * μ a + c ^ 2 * μ k := hM₁.2.1
        rw [h1, hc2, hs2]
        dsimp [t, ν]
        have hne : μ a - μ k ≠ 0 := ne_of_gt hdiff_pos
        field_simp [hne]
        ring
      let d' : Fin n → ℝ := d ∘ Fin.succ
      let μ' : Fin n → ℝ := fun r => M₁ (a.succAbove r) (a.succAbove r)
      have hμ'_eval : ∀ r : Fin n,
          μ' r = if r.val < a.val then μ ⟨r.val, by have := r.isLt; omega⟩
            else if r.val = a.val then ν
            else μ ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ := by
        intro r
        dsimp only [μ', M₁]
        split_ifs with hlt heq
        · have hsa : a.succAbove r = r.castSucc := Fin.succAbove_of_castSucc_lt a r hlt
          have hne_a : a.succAbove r ≠ a := Fin.succAbove_ne a r
          have hne_k : a.succAbove r ≠ k := by
            intro h
            have hval : r.val = k.val := by rw [hsa] at h; exact Fin.mk.inj h
            omega
          rw [hM₁.2.2.1 _ hne_a hne_k, hsa]
          rfl
        · have hsa : a.succAbove r = k := by
            have hge : a ≤ r.castSucc := by show a.val ≤ r.val; omega
            rw [Fin.succAbove_of_le_castSucc a r hge]
            apply Fin.ext
            show r.val + 1 = k.val
            omega
          rw [hsa]
          exact hM₁_kk
        · have hge : a ≤ r.castSucc := by show a.val ≤ r.val; omega
          have hsa : a.succAbove r = r.succ := Fin.succAbove_of_le_castSucc a r hge
          have hne_a : a.succAbove r ≠ a := Fin.succAbove_ne a r
          have hne_k : a.succAbove r ≠ k := by
            intro h
            have hval : r.val + 1 = k.val := by rw [hsa] at h; exact Fin.mk.inj h
            omega
          rw [hM₁.2.2.1 _ hne_a hne_k, hsa]
          rfl
      have hν_le_μa : ν ≤ μ a := by dsimp [ν]; linarith
      have hμk_le_ν : μ k ≤ ν := by dsimp [ν]; linarith
      have hd' : Antitone d' := fun r s hrs => hd (Fin.succ_le_succ_iff.mpr hrs)
      have hμ' : Antitone μ' := by
        intro r s hrs
        have hrs_val : r.val ≤ s.val := hrs
        rw [hμ'_eval s, hμ'_eval r]
        by_cases hr1 : r.val < a.val
        · simp only [hr1, ↓reduceIte]
          by_cases hs1 : s.val < a.val
          · simp only [hs1, ↓reduceIte]
            exact hμ (show r.val ≤ s.val from hrs_val)
          · simp only [hs1, ↓reduceIte]
            by_cases hs2 : s.val = a.val
            · simp only [hs2, ↓reduceIte]
              exact hν_le_μa.trans (hμ (show r.val ≤ a.val by omega))
            · simp only [hs2, ↓reduceIte]
              exact hμ (show r.val ≤ s.val + 1 by omega)
        · simp only [hr1, ↓reduceIte]
          by_cases hr2 : r.val = a.val
          · simp only [hr2, ↓reduceIte]
            have hs1 : ¬ s.val < a.val := by omega
            simp only [hs1, ↓reduceIte]
            by_cases hs2 : s.val = a.val
            · simp only [hs2, ↓reduceIte]; exact le_rfl
            · simp only [hs2, ↓reduceIte]
              have hks : k.val ≤ s.val + 1 := by omega
              exact (hμ hks).trans hμk_le_ν
          · simp only [hr2, ↓reduceIte]
            have hs1 : ¬ s.val < a.val := by omega
            have hs2 : ¬ s.val = a.val := by omega
            simp only [hs1, hs2, ↓reduceIte]
            exact hμ (show r.val + 1 ≤ s.val + 1 by omega)
      have hsum_prefix_μ' : ∀ m : ℕ, (hm : m ≤ n) → a.val < m →
          d 0 + ∑ i : Fin m, μ' ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ =
            ∑ i : Fin (m + 1), μ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hm)⟩ := by
        intro m hm ham
        let am : Fin (m + 1) := ⟨a.val, by omega⟩
        let am_n : Fin m := ⟨a.val, ham⟩
        have hsum_rhs :
            ∑ i : Fin (m + 1), μ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hm)⟩ =
              μ a + ∑ j : Fin m, μ ⟨(am.succAbove j).val,
                lt_of_lt_of_le (am.succAbove j).isLt (Nat.succ_le_succ hm)⟩ := by
          rw [← Equiv.sum_comp (finSuccEquiv' am).symm, Fintype.sum_option]
          rfl
        rw [hsum_rhs]
        have hdiff :
            (∑ i : Fin m, μ' ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) -
              (∑ j : Fin m, μ ⟨(am.succAbove j).val,
                lt_of_lt_of_le (am.succAbove j).isLt (Nat.succ_le_succ hm)⟩) = ν - μ k := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single am_n]
          · have h1 : μ' ⟨am_n.val, lt_of_lt_of_le am_n.isLt hm⟩ = ν := by
              rw [hμ'_eval]; simp [am_n]
            have h2 : (⟨(am.succAbove am_n).val,
                lt_of_lt_of_le (am.succAbove am_n).isLt (Nat.succ_le_succ hm)⟩ : Fin (n + 1)) = k := by
              have hge : am ≤ am_n.castSucc := le_rfl
              rw [Fin.succAbove_of_le_castSucc am am_n hge]
              apply Fin.ext
              show a.val + 1 = k.val
              omega
            rw [h1, h2]
          · intro j _ hne
            have hj_ne : j.val ≠ a.val := fun h => hne (Fin.ext h)
            rw [hμ'_eval]
            rcases lt_or_gt_of_ne hj_ne with hlt | hgt
            · have hsa : am.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt am j hlt
              simp only [hlt, ↓reduceIte, hsa]
              exact sub_self _
            · have hge : am ≤ j.castSucc := le_of_lt hgt
              have hsa : am.succAbove j = j.succ := Fin.succAbove_of_le_castSucc am j hge
              have hnotlt : ¬ j.val < a.val := not_lt_of_ge (le_of_lt hgt)
              simp only [hnotlt, hj_ne, ↓reduceIte, hsa]
              exact sub_self _
          · intro h; exact absurd (Finset.mem_univ _) h
        dsimp [ν] at hdiff
        linarith
      have hmaj_red : IsMajorizedBy d' μ' := by
        rw [isMajorizedBy_of_antitone_iff hd' hμ']
        refine ⟨fun m hm => ?_, ?_⟩
        · by_cases ham : m ≤ a.val
          · refine Finset.sum_le_sum fun i _ => ?_
            have hia : i.val < a.val := lt_of_lt_of_le i.isLt ham
            rw [hμ'_eval]
            simp only [hia, ↓reduceIte]
            have h1 : d' ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ≤ d 0 := hd (Fin.zero_le _)
            have h2 : d 0 < μ ⟨i.val, by have := i.isLt; omega⟩ :=
              hk_min _ (lt_trans (show (⟨i.val, by have := i.isLt; omega⟩ : Fin (n + 1)) < a from hia) ha_lt_k)
            linarith
          · have h1 := hmaj'.1 (m + 1) (Nat.succ_le_succ hm)
            rw [Fin.sum_univ_succ] at h1
            have hd_pre :
                (∑ i : Fin m, d ⟨i.succ.val, lt_of_lt_of_le i.succ.isLt (Nat.succ_le_succ hm)⟩) =
                  ∑ i : Fin m, d' ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := rfl
            have hd_0 : d ⟨(0 : Fin (m + 1)).val,
                lt_of_lt_of_le (0 : Fin (m + 1)).isLt (Nat.succ_le_succ hm)⟩ = d 0 := rfl
            have hμ_pre := hsum_prefix_μ' m hm (lt_of_not_ge ham)
            linarith
        · have ha_lt_n : a.val < n := by have := k.isLt; omega
          have hμ_tot := hsum_prefix_μ' n le_rfl ha_lt_n
          have hsum_d := hmaj'.2
          rw [Fin.sum_univ_succ] at hsum_d
          have hd_tot : (∑ i : Fin n, d i.succ) = ∑ i : Fin n, d' i := rfl
          have hμ'_tot :
              (∑ i : Fin n, μ' ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩) = ∑ i : Fin n, μ' i := rfl
          have hμ_full :
              (∑ i : Fin (n + 1), μ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ le_rfl)⟩) =
                ∑ i : Fin (n + 1), μ i := rfl
          linarith
      obtain ⟨Q', hQ'⟩ := ih d' μ' hd' hμ' hmaj_red
      let P : Matrix.unitaryGroup (Fin (n + 1)) ℝ :=
        ⟨embedOrthogonal a (Q' : Matrix (Fin n) (Fin n) ℝ),
          embedOrthogonal_mem_unitaryGroup a Q'⟩
      let π : Equiv.Perm (Fin (n + 1)) := (finSuccEquiv' 0).trans (finSuccEquiv' a).symm
      let Pperm : Matrix.unitaryGroup (Fin (n + 1)) ℝ :=
        ⟨π.permMatrix ℝ, permMatrix_mem_unitaryGroup π⟩
      refine ⟨Pperm * P * G, fun i => ?_⟩
      have hM₁_sub : ∀ r s : Fin n,
          M₁ (a.succAbove r) (a.succAbove s) = if r = s then μ' r else 0 := by
        intro r s
        by_cases hrs : r = s
        · subst hrs; simp [μ']
        · simp only [hrs, ↓reduceIte]
          exact hM₁.2.2.2 (a.succAbove r) (a.succAbove s) (Fin.succAbove_ne a r)
            (Fin.succAbove_ne a s) (fun h => hrs (Fin.succAbove_right_injective h))
      have hconjP := embedOrthogonal_conj_diag a (Q' : Matrix (Fin n) (Fin n) ℝ) M₁ μ' hM₁_sub
      have hassoc :
          ((Pperm * P * G : Matrix.unitaryGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
            Matrix.diagonal μ *
            star ((Pperm * P * G : Matrix.unitaryGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
            (Pperm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
              ((P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * M₁ *
                star (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) *
              star (Pperm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
        simp only [Submonoid.coe_mul, star_mul, M₁, G, Matrix.mul_assoc]
      rw [hassoc]
      have hperm_conj : ∀ (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)),
          (π.permMatrix ℝ * B * star (π.permMatrix ℝ)) j j = B (π j) (π j) := by
        intro B j
        have hstar : star (π.permMatrix ℝ) = (π⁻¹).permMatrix ℝ := by
          change (π.permMatrix ℝ)ᴴ = _
          exact Matrix.conjTranspose_permMatrix (σ := π)
        rw [hstar]
        simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
        rw [Finset.sum_eq_single (π j)]
        · rw [Finset.sum_eq_single (π j)]
          · simp
          · intro l _ hl
            simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          have hne : π.symm k ≠ j := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
          simp [Equiv.Perm.inv_def, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      change (π.permMatrix ℝ *
        ((P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * M₁ *
          star (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) *
        star (π.permMatrix ℝ)) i i = d i
      rw [hperm_conj]
      refine Fin.cases ?_ ?_ i
      · have hπ0 : π 0 = a := by simp [π, finSuccEquiv'_at]
        rw [hπ0]
        exact hconjP.1.trans hM₁_aa
      · intro r
        have hπr : π r.succ = a.succAbove r := by
          have h0 : finSuccEquiv' 0 r.succ = some r := by
            simp
          simp [π, h0]
        rw [hπr]
        exact (hconjP.2 r).trans (hQ' r)

/-- **Horn's Theorem (Real Orthogonal Form)** (Horn 1954; Horn–Johnson Theorem 4.3.48):
if `d, μ : ι → ℝ` satisfy `IsMajorizedBy d μ`, there exists a real orthogonal matrix
`Q ∈ Matrix.unitaryGroup ι ℝ` such that `Q * Matrix.diagonal μ * star Q` has diagonal `d`. -/
theorem horn_real_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d μ : ι → ℝ} (h : IsMajorizedBy d μ) :
    ∃ Q : Matrix.unitaryGroup ι ℝ,
      ∀ i, ((Q : Matrix ι ι ℝ) * Matrix.diagonal μ * star (Q : Matrix ι ι ℝ)) i i = d i := by
  have hsd : IsMajorizedBy (sortDesc d) (sortDesc μ) := isMajorizedBy_sortDesc_iff.mpr h
  obtain ⟨Q₀, hQ₀⟩ := horn_real_symmetric_antitone (sortDesc d) (sortDesc μ)
    (sortDesc_antitone d) (sortDesc_antitone μ) hsd
  let ed : Fin (Fintype.card ι) ≃ ι := sortDescEquiv d
  let eμ : Fin (Fintype.card ι) ≃ ι := sortDescEquiv μ
  let Q₀M : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := Q₀
  let Qmat : Matrix ι ι ℝ := Matrix.of fun i j => Q₀M (ed.symm i) (eμ.symm j)
  have hQ_unit : Qmat ∈ Matrix.unitaryGroup ι ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i k
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply, Qmat,
      Matrix.of_apply]
    rw [← Equiv.sum_comp eμ]
    simp only [Equiv.symm_apply_apply]
    have hmul : ∑ x : Fin (Fintype.card ι),
        Q₀M (ed.symm i) x * Q₀M (ed.symm k) x =
        (Q₀M * star Q₀M) (ed.symm i) (ed.symm k) := by
      simp [Matrix.mul_apply, Matrix.star_apply]
    rw [hmul, Matrix.mem_unitaryGroup_iff.mp Q₀.2, Matrix.one_apply]
    by_cases hik : i = k
    · simp [hik]
    · simp [hik]
  refine ⟨⟨Qmat, hQ_unit⟩, fun i => ?_⟩
  change (Qmat * Matrix.diagonal μ * star Qmat) i i = d i
  rw [Matrix.mul_apply]
  have hstep : ∀ j : ι,
      (Qmat * Matrix.diagonal μ) i j * (star Qmat) j i =
        Q₀M (ed.symm i) (eμ.symm j) * μ j * Q₀M (ed.symm i) (eμ.symm j) := by
    intro j
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    rfl
  simp_rw [hstep]
  rw [← Equiv.sum_comp eμ]
  simp only [Equiv.symm_apply_apply]
  have hq : (Q₀M * Matrix.diagonal (sortDesc μ) * star Q₀M) (ed.symm i) (ed.symm i) =
      sortDesc d (ed.symm i) := hQ₀ (ed.symm i)
  rw [Matrix.mul_apply] at hq
  have hq_step : ∀ x : Fin (Fintype.card ι),
      (Q₀M * Matrix.diagonal (sortDesc μ)) (ed.symm i) x *
        (star Q₀M) x (ed.symm i) =
        Q₀M (ed.symm i) x * μ (eμ x) * Q₀M (ed.symm i) x := by
    intro x
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    rfl
  simp_rw [hq_step] at hq
  simpa [sortDesc, ed] using hq

/-- **Horn's Theorem (Hermitian Form over `𝕜 ∈ {ℝ, ℂ}`)** (Horn 1954; Horn–Johnson Theorem 4.3.48):
if `d, μ : ι → ℝ` satisfy `IsMajorizedBy d μ`, there exists a Hermitian matrix `A : Matrix ι ι 𝕜`
unitarily similar to `Matrix.diagonal (RCLike.ofReal ∘ μ)` with real diagonal `d` and sorted
eigenvalues `hA.eigenvalues₀ = sortDesc μ`. -/
theorem horn_hermitian {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d μ : ι → ℝ} (h : IsMajorizedBy d μ) :
    ∃ (A : Matrix ι ι 𝕜) (hA : A.IsHermitian),
      (∀ i, RCLike.re (A i i) = d i) ∧
      (∃ U : Matrix.unitaryGroup ι 𝕜,
        A = (U : Matrix ι ι 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ μ) * star (U : Matrix ι ι 𝕜)) ∧
      hA.eigenvalues₀ = sortDesc μ := by
  obtain ⟨Q, hQ⟩ := horn_real_symmetric h
  let U : Matrix.unitaryGroup ι 𝕜 := unitaryGroupMapReal Q
  let A : Matrix ι ι 𝕜 :=
    (U : Matrix ι ι 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ μ) * star (U : Matrix ι ι 𝕜)
  have hA : A.IsHermitian := isHermitian_conj_diagonal U μ
  refine ⟨A, hA, fun i => ?_, ⟨U, rfl⟩, eigenvalues₀_conj_diagonal U μ⟩
  have hU_coe : (U : Matrix ι ι 𝕜) = (Q : Matrix ι ι ℝ).map (algebraMap ℝ 𝕜) := rfl
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ μ : ι → 𝕜) =
      (Matrix.diagonal μ).map (algebraMap ℝ 𝕜) := by
    ext r s
    simp only [Matrix.diagonal_apply, Matrix.map_apply, Function.comp_apply]
    split_ifs <;> simp [RCLike.algebraMap_eq_ofReal]
  have hstar : star (U : Matrix ι ι 𝕜) = (star (Q : Matrix ι ι ℝ)).map (algebraMap ℝ 𝕜) := by
    ext r s
    simp only [Matrix.star_apply, hU_coe, Matrix.map_apply, star_trivial, RCLike.star_def,
      RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  have hA_eq : A = ((Q : Matrix ι ι ℝ) * Matrix.diagonal μ * star (Q : Matrix ι ι ℝ)).map
      (algebraMap ℝ 𝕜) := by
    dsimp only [A]
    rw [hstar, hU_coe, hdiag, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [hA_eq, Matrix.map_apply, hQ i, RCLike.algebraMap_eq_ofReal]
  exact RCLike.ofReal_re (d i)

end HornConstruction

section SchurHornEquivalence

variable {𝕜 : Type*} [RCLike 𝕜]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Schur–Horn Theorem** (Schur 1923; Horn 1954; Horn–Johnson Theorems 4.3.45 & 4.3.48;
Bhatia §II.1 & Exercise II.1.12):
a real vector `d : ι → ℝ` is majorized by `μ : ι → ℝ` if and only if there exists a Hermitian
matrix `A : Matrix ι ι 𝕜` with real diagonal `d` and decreasing eigenvalue sequence
`hA.eigenvalues₀ = sortDesc μ`. -/
theorem schurHorn_iff {d μ : ι → ℝ} :
    IsMajorizedBy d μ ↔
      ∃ (A : Matrix ι ι 𝕜) (hA : A.IsHermitian),
        (∀ i, RCLike.re (A i i) = d i) ∧ hA.eigenvalues₀ = sortDesc μ := by
  constructor
  · intro h
    obtain ⟨A, hA, hdiag, _, heig⟩ := horn_hermitian (𝕜 := 𝕜) h
    exact ⟨A, hA, hdiag, heig⟩
  · rintro ⟨A, hA, hdiag, heig⟩
    have hschur := schur_diag_isMajorizedBy_eigenvalues hA
    have hfun : (fun i => RCLike.re (A i i)) = d := funext hdiag
    rw [hfun] at hschur
    have hsd : sortDesc hA.eigenvalues = sortDesc μ :=
      (sortDesc_eigenvalues_eq_eigenvalues₀ hA).trans heig
    obtain ⟨σ, hσ⟩ := sortDesc_eq_iff_exists_perm.mp hsd
    rw [hσ, isMajorizedBy_comp_perm_right_iff] at hschur
    exact hschur

/-- **The Schur–Horn Theorem (Real Symmetric Form)**:
`IsMajorizedBy d μ` iff there exists a real symmetric matrix `A : Matrix ι ι ℝ` with diagonal `d`
and decreasing eigenvalue sequence `hA.eigenvalues₀ = sortDesc μ`. -/
theorem schurHorn_real_symmetric_iff {d μ : ι → ℝ} :
    IsMajorizedBy d μ ↔
      ∃ (A : Matrix ι ι ℝ) (hA : A.IsHermitian),
        (∀ i, A i i = d i) ∧ hA.eigenvalues₀ = sortDesc μ := by
  simpa using schurHorn_iff (𝕜 := ℝ) (d := d) (μ := μ)

/-- **Permutohedron Formulation of the Schur–Horn Theorem**:
the set of real diagonals of Hermitian matrices with eigenvalues `μ` is precisely the convex hull
of all permutations of `μ`. -/
theorem schurHorn_convexHull_perm_iff {d μ : ι → ℝ} :
    d ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι => μ ∘ σ) ↔
      ∃ (A : Matrix ι ι 𝕜) (hA : A.IsHermitian),
        (∀ i, RCLike.re (A i i) = d i) ∧ hA.eigenvalues₀ = sortDesc μ :=
  isMajorizedBy_iff_mem_convexHull_perm.symm.trans (schurHorn_iff (𝕜 := 𝕜))

end SchurHornEquivalence

end TruthMines.Core.LinearAlgebra.Majorization
