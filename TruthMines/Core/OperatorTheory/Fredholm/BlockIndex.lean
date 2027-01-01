/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.OperatorTheory.Fredholm.Diagonal
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Finite lower triangular Fredholm maps

A finite lower triangular matrix of bounded linear maps between homogeneous
blocks X and Y is Fredholm if
every diagonal block is Fredholm. The off-diagonal maps need not be compact.
The proof first takes a diagonal parametrix. The resulting strictly lower
triangular endomorphism is nilpotent. Index additivity then follows along
the path scaling the entire strict lower triangle to zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open ContinuousLinearMap Set Function
open scoped BigOperators NNReal LinearMap.FiniteRangeSetoid

namespace TruthMines.Core.OperatorTheory.Fredholm

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {n : ℕ}

/-- The operator with entries strictly below the diagonal; all other entries
are zero. -/
def strictLowerCLM (B : Fin n → Fin n → X →L[𝕜] Y) :
    (Fin n → X) →L[𝕜] (Fin n → Y) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i),
      (B i j).comp (ContinuousLinearMap.proj j)

@[simp] theorem strictLowerCLM_apply (B : Fin n → Fin n → X →L[𝕜] Y)
    (x : Fin n → X) (i : Fin n) :
    strictLowerCLM B x i = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), B i j (x j) := by
  simp only [strictLowerCLM,ContinuousLinearMap.pi_apply,sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

/-- The operator with arbitrary diagonal and strictly lower blocks. -/
def lowerTriangularCLM (A : Fin n → X →L[𝕜] Y)
    (B : Fin n → Fin n → X →L[𝕜] Y) :
    (Fin n → X) →L[𝕜] (Fin n → Y) :=
  ContinuousLinearMap.piMap A + strictLowerCLM B

@[simp] theorem lowerTriangularCLM_apply (A : Fin n → X →L[𝕜] Y)
    (B : Fin n → Fin n → X →L[𝕜] Y) (x : Fin n → X) (i : Fin n) :
    lowerTriangularCLM A B x i =
      A i (x i) + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), B i j (x j) := by
  simp only [lowerTriangularCLM,add_apply,Pi.add_apply,ContinuousLinearMap.piMap,
    ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,strictLowerCLM_apply]

private theorem strictLowerCLM_zero (B : Fin n → Fin n → X →L[𝕜] Y)
    (x : Fin n → X) (i : Fin n) (hx : ∀ j : Fin n, j < i → x j = 0) : strictLowerCLM B x i=0 := by
  rw [strictLowerCLM_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hx j (Finset.mem_filter.mp hj).2, map_zero]

private theorem isNilpotent_of_strictLower
    (N : (Fin n → X) →L[𝕜] (Fin n → X))
    (hN : ∀ x i, (∀ j : Fin n, j < i → x j = 0) → N x i=0) : IsNilpotent N := by
  have h (k : ℕ) (x : Fin n → X) (i : Fin n) (hi : i.val < k) : (N^k) x i=0 := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      apply hN
      intro j hj
      apply ih
      exact Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)
  exact ⟨n,by ext x i; exact h n x i i.isLt⟩

/-- The Fredholm property for a finite lower triangular operator, even for
arbitrary bounded (not necessarily compact) off-diagonal entries. -/
theorem isFredholm_lowerTriangular [CompleteSpace X] [CompleteSpace Y]
    (A : Fin n → X →L[𝕜] Y) (B : Fin n → Fin n → X →L[𝕜] Y)
    (hA : ∀ i, (A i).IsFredholm) : (lowerTriangularCLM A B).IsFredholm := by
  classical
  choose Q hQ using fun i => (hA i).exists_isQuasiInverse
  let QD := ContinuousLinearMap.piMap Q
  have hQD : QD.IsFredholm := (piMap_fredholm_index Q
    (fun i => IsFredholm.of_isQuasiInverse (hQ i).symm)).1
  let D := ContinuousLinearMap.piMap A
  let N := QD.comp (strictLowerCLM B)
  have hNil : IsNilpotent N := by
    apply isNilpotent_of_strictLower
    intro v i hv
    change QD (strictLowerCLM B v) i = 0
    change Q i (strictLowerCLM B v i)=0
    rw [strictLowerCLM_zero B v i hv,map_zero]
  have hI : (1+N).IsFredholm :=
    (IsInvertible.of_isHomeomorph (isHomeomorph_of_isUnit hNil.isUnit_one_add)).isFredholm
  let K : (Fin n → X) →L[𝕜] (Fin n → X) := QD.comp D - 1
  have hK : IsCompactOperator K := by
    have he : K = ContinuousLinearMap.piMap (fun i => (Q i).comp (A i)-1) := by
      ext v i
      rfl
    rw [he]
    apply isCompactOperator_piMap
    intro i
    exact isCompactOperator_of_hasFiniteRange _
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp (hQ i).1)
  have he : QD.comp (lowerTriangularCLM A B) = (1+N) + K := by
    unfold lowerTriangularCLM
    change QD.comp (D + strictLowerCLM B) = _
    rw [ContinuousLinearMap.comp_add]
    change QD.comp D + N = (1+N) + (QD.comp D-1)
    abel
  apply hQD.comp_iff_right.1
  rw [he]
  exact isFredholm_add_compact hI hK

/-- The lower triangular Fredholm operator has the sum of the diagonal indices. -/
theorem index_lowerTriangular [CompleteSpace X] [CompleteSpace Y]
    (A : Fin n → X →L[𝕜] Y) (B : Fin n → Fin n → X →L[𝕜] Y)
    (hA : ∀ i, (A i).IsFredholm) : (lowerTriangularCLM A B).index = ∑ i,(A i).index := by
  let P (t : ℝ) := lowerTriangularCLM A (fun i j => (t:𝕜) • B i j)
  have he (t : ℝ) : P t = ContinuousLinearMap.piMap A + (t:𝕜) • strictLowerCLM B := by
    ext v i
    simp only [P,lowerTriangularCLM,add_apply,Pi.add_apply,strictLowerCLM_apply,
      smul_apply,Pi.smul_apply,Finset.smul_sum]
  have hcont : Continuous P := by
    rw [show P = fun t : ℝ => ContinuousLinearMap.piMap A + (t:𝕜) • strictLowerCLM B from funext he]
    have hc : Continuous (fun t : ℝ => (t:𝕜)) := RCLike.continuous_ofReal
    exact continuous_const.add (hc.smul (continuous_const :
      Continuous (fun _ : ℝ => strictLowerCLM B)))
  have hfred (t : ℝ) : (P t).IsFredholm := isFredholm_lowerTriangular A _ hA
  have hi := index_eq_of_continuous_family P hcont hfred 1 0
  have h1 : P 1 = lowerTriangularCLM A B := by rw [he]; simp [lowerTriangularCLM]
  have h0 : P 0 = ContinuousLinearMap.piMap A := by rw [he]; simp
  rw [h1,h0] at hi
  exact hi.trans (piMap_fredholm_index A hA).2

end TruthMines.Core.OperatorTheory.Fredholm
end
