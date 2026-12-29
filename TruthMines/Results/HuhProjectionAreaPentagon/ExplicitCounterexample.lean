/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.Solution
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Explicit integer witness as an application of the quantitative theorem

Each principal four-by-four matrix is nonpositive on the sum-zero hyperplane, by
an exact rational sum-of-squares computation. Two positive Hermitian eigendirections
would intersect that hyperplane positively. The strictly violated cyclic inequalities
then give an open neighbourhood disjoint from all realizable projection matrices.
The qualitative failure of Huh's conjecture is already known from Folkerts's rank-three
nonapproximation and strict-quartet corollary. This module records the specific invertible
integer witness certified by the explicit 13/5 bound, not an independent new Claim.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace TruthMines.Results.HuhProjectionAreaPentagon

/-- Hollow, symmetric, entrywise nonnegative `5 × 5` real matrices `Q`, representing
collections `(q_{ij})_{1 ≤ i < j ≤ 5}` of nonnegative real numbers with zero diagonal. -/
def IsHollowNonnegSymm5 (Q : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  (∀ i : Fin 5, Q i i = 0) ∧
    (∀ i j : Fin 5, Q i j = Q j i) ∧
    (∀ i j : Fin 5, 0 ≤ Q i j)

/-- Condition (1) of June Huh's Conjecture 1.7 (`arXiv:2601.13249v4`, p. 3): `Q` is the hollow
symmetric matrix of 2-dimensional coordinate projection areas of some convex body `A ⊆ ℝ⁵`. -/
def IsRealizableProjAreaMatrix5 (Q : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  IsHollowNonnegSymm5 Q ∧
    ∃ A : Set (Fin 5 → ℝ), IsConvexBody5 A ∧
      ∀ i j : Fin 5, i ≠ j → Q i j = projArea2 A i j

/-- Condition (2) of June Huh's Conjecture 1.7 (`arXiv:2601.13249v4`, p. 3): for every deleted
index `k : Fin 5`, the `4 × 4` principal submatrix `Q.submatrix k.succAbove k.succAbove` is
symmetric and has at most one positive eigenvalue (counted with multiplicity in `Fin 4`). -/
def AllFourPrincipalSubmatricesLorentzian5 (Q : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∀ k : Fin 5,
    ∃ hH : (Q.submatrix k.succAbove k.succAbove).IsHermitian,
      ∀ r s : Fin 4, 0 < hH.eigenvalues r → 0 < hH.eigenvalues s → r = s

/-- Exact statement of June Huh's Conjecture 1.7 (`arXiv:2601.13249v4`, p. 3): for every hollow
nonnegative symmetric `5 × 5` real matrix `Q`, realizability by a convex body `A ⊆ ℝ⁵` is
equivalent to every `4 × 4` principal submatrix having at most one positive eigenvalue. -/
def HuhConjecture1_7 : Prop :=
  ∀ Q : Matrix (Fin 5) (Fin 5) ℝ, IsHollowNonnegSymm5 Q →
    (IsRealizableProjAreaMatrix5 Q ↔ AllFourPrincipalSubmatricesLorentzian5 Q)

/-- Disproof of June Huh's Conjecture 1.7 (`arXiv:2601.13249v4`, p. 3) and its topological
closure variant: `HuhConjecture1_7` is false, and there exists a hollow nonnegative symmetric
`5 × 5` matrix `Q` satisfying Condition (2) that lies outside the closure of the set of
realizable convex-body projection-area matrices. -/
def HuhConjecture1_7Counterexample : Prop :=
  ¬ HuhConjecture1_7 ∧
    ∃ Q : Matrix (Fin 5) (Fin 5) ℝ,
      IsHollowNonnegSymm5 Q ∧
      AllFourPrincipalSubmatricesLorentzian5 Q ∧
      Q ∉ closure {M : Matrix (Fin 5) (Fin 5) ℝ | IsRealizableProjAreaMatrix5 M}


/-- The hollow circulant matrix with 34 on cycle edges and 13 on the diagonals. -/
def QStar : Matrix (Fin 5) (Fin 5) ℝ := fun i j =>
  if i = j then 0 else if j = i + 1 ∨ i = j + 1 then 34 else 13

theorem qStar_hollow : IsHollowNonnegSymm5 QStar := by
  refine ⟨fun i => by simp [QStar], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [QStar]
  · intro i j
    unfold QStar
    split_ifs <;> norm_num

theorem qStar_pos {i j : Fin 5} (hij : i ≠ j) : 0 < QStar i j := by
  unfold QStar
  split_ifs with h
  · exact (hij h).elim
  all_goals norm_num

/-- Exact rational nonpositivity of all five principal submatrices on their sum-zero hyperplanes. -/
theorem qStar_sub_nonpos (k : Fin 5) (v : Fin 4 → ℝ) (hsum : ∑ i, v i = 0) :
    v ⬝ᵥ (QStar.submatrix k.succAbove k.succAbove *ᵥ v) ≤ 0 := by
  rw [Fin.sum_univ_four] at hsum
  have hlast : v 3 = -(v 0 + v 1 + v 2) := by linarith
  fin_cases k
  · change v ⬝ᵥ (QStar.submatrix ((0 : Fin 5).succAbove) ((0 : Fin 5).succAbove) *ᵥ v) ≤ 0
    have hmat : QStar.submatrix ((0 : Fin 5).succAbove) ((0 : Fin 5).succAbove) =
        (!![0, 34, 13, 13; 34, 0, 34, 13; 13, 34, 0, 34; 13, 13, 34, 0] : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [QStar, Matrix.submatrix_apply, Fin.succAbove]
    rw [hmat]
    have hq : -(v ⬝ᵥ ((!![0, 34, 13, 13; 34, 0, 34, 13; 13, 34, 0, 34; 13, 13, 34, 0] : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v)) =
        26 * (v 0 + (-4/13) * v 1 + (17/13) * v 2) ^ 2 +
          (306/13) * (v 1 + (305/306) * v 2) ^ 2 + (47/306) * (v 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      norm_num
      rw [hlast]
      ring
    apply neg_nonneg.mp
    rw [hq]
    positivity
  · change v ⬝ᵥ (QStar.submatrix ((1 : Fin 5).succAbove) ((1 : Fin 5).succAbove) *ᵥ v) ≤ 0
    have hmat : QStar.submatrix ((1 : Fin 5).succAbove) ((1 : Fin 5).succAbove) =
        (!![0, 13, 13, 34; 13, 0, 34, 13; 13, 34, 0, 34; 34, 13, 34, 0] : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [QStar, Matrix.submatrix_apply, Fin.succAbove]
    rw [hmat]
    have hq : -(v ⬝ᵥ ((!![0, 13, 13, 34; 13, 0, 34, 13; 13, 34, 0, 34; 34, 13, 34, 0] : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v)) =
        68 * (v 0 + (1/2) * v 1 + (55/68) * v 2) ^ 2 +
          9 * (v 1 + (-29/18) * v 2) ^ 2 + (47/306) * (v 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      norm_num
      rw [hlast]
      ring
    apply neg_nonneg.mp
    rw [hq]
    positivity
  · change v ⬝ᵥ (QStar.submatrix ((2 : Fin 5).succAbove) ((2 : Fin 5).succAbove) *ᵥ v) ≤ 0
    have hmat : QStar.submatrix ((2 : Fin 5).succAbove) ((2 : Fin 5).succAbove) =
        (!![0, 34, 13, 34; 34, 0, 13, 13; 13, 13, 0, 34; 34, 13, 34, 0] : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [QStar, Matrix.submatrix_apply, Fin.succAbove]
    rw [hmat]
    have hq : -(v ⬝ᵥ ((!![0, 34, 13, 34; 34, 0, 13, 13; 13, 13, 0, 34; 34, 13, 34, 0] : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v)) =
        68 * (v 0 + (13/68) * v 1 + (55/68) * v 2) ^ 2 +
          (1599/68) * (v 1 + (1597/1599) * v 2) ^ 2 + (94/1599) * (v 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      norm_num
      rw [hlast]
      ring
    apply neg_nonneg.mp
    rw [hq]
    positivity
  · change v ⬝ᵥ (QStar.submatrix ((3 : Fin 5).succAbove) ((3 : Fin 5).succAbove) *ᵥ v) ≤ 0
    have hmat : QStar.submatrix ((3 : Fin 5).succAbove) ((3 : Fin 5).succAbove) =
        (!![0, 34, 13, 34; 34, 0, 34, 13; 13, 34, 0, 13; 34, 13, 13, 0] : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [QStar, Matrix.submatrix_apply, Fin.succAbove]
    rw [hmat]
    have hq : -(v ⬝ᵥ ((!![0, 34, 13, 34; 34, 0, 34, 13; 13, 34, 0, 13; 34, 13, 13, 0] : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v)) =
        68 * (v 0 + (13/68) * v 1 + (1/2) * v 2) ^ 2 +
          (1599/68) * (v 1 + (-986/1599) * v 2) ^ 2 + (94/1599) * (v 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      norm_num
      rw [hlast]
      ring
    apply neg_nonneg.mp
    rw [hq]
    positivity
  · change v ⬝ᵥ (QStar.submatrix ((4 : Fin 5).succAbove) ((4 : Fin 5).succAbove) *ᵥ v) ≤ 0
    have hmat : QStar.submatrix ((4 : Fin 5).succAbove) ((4 : Fin 5).succAbove) =
        (!![0, 34, 13, 13; 34, 0, 34, 13; 13, 34, 0, 34; 13, 13, 34, 0] : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [QStar, Matrix.submatrix_apply, Fin.succAbove]
    rw [hmat]
    have hq : -(v ⬝ᵥ ((!![0, 34, 13, 13; 34, 0, 34, 13; 13, 34, 0, 34; 13, 13, 34, 0] : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v)) =
        26 * (v 0 + (-4/13) * v 1 + (17/13) * v 2) ^ 2 +
          (306/13) * (v 1 + (305/306) * v 2) ^ 2 + (47/306) * (v 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      norm_num
      rw [hlast]
      ring
    apply neg_nonneg.mp
    rw [hq]
    positivity

/-- A Hermitian form nonpositive on the sum-zero hyperplane has at most one
positive eigenvalue, counted with multiplicity. -/
theorem atMostOnePositive_of_sum_zero {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hS : S.IsHermitian)
    (hneg : ∀ v : Fin 4 → ℝ, (∑ i, v i) = 0 → v ⬝ᵥ (S *ᵥ v) ≤ 0) :
    ∀ r s : Fin 4, 0 < hS.eigenvalues r → 0 < hS.eigenvalues s → r = s := by
  intro r s hr hs
  by_contra hrs
  let u : Fin 4 → ℝ := ⇑(hS.eigenvectorBasis r)
  let v : Fin 4 → ℝ := ⇑(hS.eigenvectorBasis s)
  have horth (i j : Fin 4) :
      (⇑(hS.eigenvectorBasis i)) ⬝ᵥ (⇑(hS.eigenvectorBasis j)) =
        if i = j then (1 : ℝ) else 0 := by
    have h := (orthonormal_iff_ite.mp hS.eigenvectorBasis.orthonormal) j i
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, eq_comm] using h
  have huu : u ⬝ᵥ u = 1 := by simpa [u] using horth r r
  have hvv : v ⬝ᵥ v = 1 := by simpa [v] using horth s s
  have huv : u ⬝ᵥ v = 0 := by simpa [u, v, hrs] using horth r s
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
  have huEig : S *ᵥ u = hS.eigenvalues r • u := hS.mulVec_eigenvectorBasis r
  have hvEig : S *ᵥ v = hS.eigenvalues s • v := hS.mulVec_eigenvectorBasis s
  let su := ∑ i, u i
  let sv := ∑ i, v i
  obtain ⟨a, b, hzero, hab⟩ : ∃ a b : ℝ, a * su + b * sv = 0 ∧ (a ≠ 0 ∨ b ≠ 0) := by
    by_cases h : su = 0
    · exact ⟨1, 0, by simp [h], Or.inl one_ne_zero⟩
    · exact ⟨sv, -su, by ring, Or.inr (neg_ne_zero.mpr h)⟩
  let w := a • u + b • v
  have hw : ∑ i, w i = 0 := by
    simpa only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, su, sv] using hzero
  have hq : w ⬝ᵥ (S *ᵥ w) = hS.eigenvalues r * a ^ 2 + hS.eigenvalues s * b ^ 2 := by
    dsimp only [w]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, huEig, hvEig]
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
      huu, hvv, huv, hvu, smul_eq_mul]
    ring
  have hpos : 0 < hS.eigenvalues r * a ^ 2 + hS.eigenvalues s * b ^ 2 := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hr (sq_pos_of_ne_zero ha))
        (mul_nonneg hs.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le (sq_nonneg _))
        (mul_pos hs (sq_pos_of_ne_zero hb))
  rw [← hq] at hpos
  exact (not_lt_of_ge (hneg w hw)) hpos

theorem qStar_lorentzian : AllFourPrincipalSubmatricesLorentzian5 QStar := by
  intro k
  have hH : (QStar.submatrix k.succAbove k.succAbove).IsHermitian := by
    ext i j
    change star (QStar (k.succAbove j) (k.succAbove i)) =
      QStar (k.succAbove i) (k.succAbove j)
    rw [star_trivial]
    exact qStar_hollow.2.1 _ _
  exact ⟨hH, atMostOnePositive_of_sum_zero hH (qStar_sub_nonpos k)⟩

/-- This set is a genuine open neighbourhood detected by positive entries and all five
strictly violated cyclic inequalities. -/
def obstructionOpen : Set (Matrix (Fin 5) (Fin 5) ℝ) :=
  {Q | (∀ i j : Fin 5, i ≠ j → 0 < Q i j) ∧
    ∀ i : Fin 5,
      (13 / 5 : ℝ) * (Q i (i + 2) * Q (i + 1) (i + 4)) <
        Q i (i + 1) * Q (i + 2) (i + 4)}

theorem obstructionOpen_isOpen : IsOpen obstructionOpen := by
  let P (i j : Fin 5) : Set (Matrix (Fin 5) (Fin 5) ℝ) :=
    if i = j then univ else {Q | 0 < Q i j}
  let U (i : Fin 5) : Set (Matrix (Fin 5) (Fin 5) ℝ) :=
    {Q | (13 / 5 : ℝ) * (Q i (i + 2) * Q (i + 1) (i + 4)) <
      Q i (i + 1) * Q (i + 2) (i + 4)}
  have hP : ∀ i j, IsOpen (P i j) := by
    intro i j
    dsimp only [P]
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt continuous_const (continuous_apply_apply i j)
  have hU : ∀ i, IsOpen (U i) := fun i =>
    isOpen_lt (continuous_const.mul ((continuous_apply_apply i (i + 2)).mul
      (continuous_apply_apply (i + 1) (i + 4))))
      ((continuous_apply_apply i (i + 1)).mul (continuous_apply_apply (i + 2) (i + 4)))
  have hEq : obstructionOpen = (⋂ i, ⋂ j, P i j) ∩ ⋂ i, U i := by
    ext Q
    simp only [obstructionOpen, mem_ofPred_eq, mem_inter_iff, mem_iInter, U]
    constructor
    · rintro ⟨hp, hu⟩
      refine ⟨fun i j => ?_, hu⟩
      by_cases hij : i = j
      · simp [P, hij]
      · simpa [P, hij] using hp i j hij
    · rintro ⟨hp, hu⟩
      exact ⟨fun i j hij => by simpa [P, hij] using hp i j, hu⟩
  rw [hEq]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hP i)).inter
    (isOpen_iInter_of_finite hU)

theorem qStar_mem_obstructionOpen : QStar ∈ obstructionOpen := by
  refine ⟨fun i j hij => qStar_pos hij, ?_⟩
  intro i
  fin_cases i <;> norm_num [QStar]

theorem qStar_not_closure (hbound : Claim.pentagonal_projection_area_ratio_bound) :
    QStar ∉ closure {M : Matrix (Fin 5) (Fin 5) ℝ | IsRealizableProjAreaMatrix5 M} := by
  intro h
  obtain ⟨Q, hQo, hQr⟩ := mem_closure_iff.mp h obstructionOpen obstructionOpen_isOpen
    qStar_mem_obstructionOpen
  obtain ⟨_, A, hA, hQA⟩ := hQr
  have hpos : ∀ i j : Fin 5, i ≠ j → 0 < projArea2 A i j := by
    intro i j hij
    rw [← hQA i j hij]
    exact hQo.1 i j hij
  obtain ⟨i, hi⟩ := hbound A hA hpos
  have h1 : i ≠ i + 1 := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i + 4 := by fin_cases i <;> decide
  have h3 : i ≠ i + 2 := by fin_cases i <;> decide
  have h4 : i + 1 ≠ i + 4 := by fin_cases i <;> decide
  rw [← hQA _ _ h1, ← hQA _ _ h2, ← hQA _ _ h3, ← hQA _ _ h4] at hi
  exact (not_lt_of_ge hi) (hQo.2 i)

/-- An explicit inverse shows that this example is not a rank-three matrix. -/
private noncomputable def qStarInverse : Matrix (Fin 5) (Fin 5) ℝ := fun i j =>
  if i = j then -1767/94 else if j = i+1 ∨ i = j+1 then -545/94 else 1429/94

private theorem qStar_det_ne_zero : QStar.det ≠ 0 := by
  have hmul : QStar * qStarInverse = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_five,QStar,qStarInverse,Matrix.one_apply]
  intro hz
  have h := congrArg Matrix.det hmul
  rw [Matrix.det_mul,Matrix.det_one,hz,zero_mul] at h
  norm_num at h

/-- Concrete full-rank integer witness for the strict quantitative separation. -/
theorem qStar_explicit_counterexample :
    QStar.det ≠ 0 ∧ IsHollowNonnegSymm5 QStar ∧ AllFourPrincipalSubmatricesLorentzian5 QStar ∧
      QStar ∉ closure {M : Matrix (Fin 5) (Fin 5) ℝ | IsRealizableProjAreaMatrix5 M} :=
  ⟨qStar_det_ne_zero,qStar_hollow,qStar_lorentzian,
    qStar_not_closure pentagonal_projection_area_ratio_bound⟩

/-- The known qualitative disproof, here recovered by the explicit integer application. -/
theorem huh_conjecture_1_7_false : HuhConjecture1_7Counterexample := by
  obtain ⟨_,hQ,hSpec,hn⟩ := qStar_explicit_counterexample
  refine ⟨?_, QStar, hQ, hSpec, hn⟩
  intro h
  exact hn (subset_closure ((h QStar hQ).2 hSpec))

end TruthMines.Results.HuhProjectionAreaPentagon
