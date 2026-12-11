import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Universal Lie-Equivalence Invariance and Exact Intrinsic Killing Form on `so(ε)`

Constructs the strictly upper-triangular pair basis of any signature-diagonal orthogonal Lie
algebra `soDiag ε = skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)` (`ε_i^2 = 1`) and proves
from first principles that Mathlib's intrinsic `LieAlgebra.killingForm` satisfies
`killingForm K (soDiag ε) X Y = ((Fintype.card I : K) - 2) * Matrix.trace (X.val * Y.val)`.
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


section IntrinsicKillingInvariance

variable {K : Type*} [CommRing K]

/-- **Universal Lie-Equivalence Invariance of Mathlib's Intrinsic Killing Form**:
Every Lie algebra equivalence `φ : Lsrc ≃ₗ⁅K⁆ Ldst` preserves `killingForm` identically. -/
theorem killingForm_lieEquiv_eq
    {Lsrc Ldst : Type*} [LieRing Lsrc] [LieAlgebra K Lsrc] [LieRing Ldst] [LieAlgebra K Ldst]
    (φ : Lsrc ≃ₗ⁅K⁆ Ldst) (x y : Lsrc) :
    killingForm K Ldst (φ x) (φ y) = killingForm K Lsrc x y := by
  change LinearMap.trace K Ldst (LieAlgebra.ad K Ldst (φ x) ∘ₗ LieAlgebra.ad K Ldst (φ y)) =
    LinearMap.trace K Lsrc (LieAlgebra.ad K Lsrc x ∘ₗ LieAlgebra.ad K Lsrc y)
  have hConj :
      LieAlgebra.ad K Ldst (φ x) ∘ₗ LieAlgebra.ad K Ldst (φ y) =
        φ.toLinearEquiv.conj (LieAlgebra.ad K Lsrc x ∘ₗ LieAlgebra.ad K Lsrc y) := by
    ext z
    simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LieAlgebra.ad_apply]
    have hz : z = φ (φ.symm z) := (φ.apply_symm_apply z).symm
    conv_lhs => rw [hz]
    rw [← φ.map_lie, ← φ.map_lie]
    rfl
  rw [hConj]
  exact LinearMap.trace_conj' _ φ.toLinearEquiv

end IntrinsicKillingInvariance

section OrthogonalLieKillingFormula

variable {K : Type*} [Field K] [CharZero K]

/-- The Lie subalgebra `so(ε)` of matrices skew-adjoint with respect to `Matrix.diagonal ε`. -/
abbrev soDiag {I : Type*} [Fintype I] [DecidableEq I] (ε : I → K) :
    LieSubalgebra K (Matrix I I K) :=
  skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)

/-- Strictly upper-triangular index pairs `{p : I × I // p.1 < p.2}` parameterizing a basis of
`soDiag ε`. -/
abbrev UpperPair (I : Type*) [LinearOrder I] : Type _ :=
  {p : I × I // p.1 < p.2}

omit [CharZero K] in
theorem soDiag_entry_swap {I : Type*} [Fintype I] [DecidableEq I]
    {ε : I → K} (hε : ∀ i : I, ε i * ε i = 1)
    (X : soDiag ε) (a b : I) :
    X.val b a = -(ε a * ε b * X.val a b) := by
  have hMem : (Matrix.diagonal ε).IsSkewAdjoint X.val := by
    have h := X.property
    rwa [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
  have hMat : X.val.transpose * Matrix.diagonal ε = Matrix.diagonal ε * (-X.val) := hMem
  have hEntry := congrFun (congrFun hMat a) b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.neg_apply] at hEntry
  calc
    X.val b a = X.val b a * (ε b * ε b) := by rw [hε b, mul_one]
    _ = (X.val b a * ε b) * ε b := by ring
    _ = (ε a * -X.val a b) * ε b := by rw [hEntry]
    _ = -(ε a * ε b * X.val a b) := by ring

theorem soDiag_diag_zero {I : Type*} [Fintype I] [DecidableEq I]
    {ε : I → K} (hε : ∀ i : I, ε i * ε i = 1)
    (X : soDiag ε) (a : I) :
    X.val a a = 0 := by
  have hSwap := soDiag_entry_swap hε X a a
  rw [hε a, one_mul] at hSwap
  have hTwo : (2 : K) * X.val a a = 0 := by
    calc
      (2 : K) * X.val a a = X.val a a + X.val a a := two_mul _
      _ = -(X.val a a) + X.val a a := by nth_rw 1 [hSwap]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hTwo).resolve_left two_ne_zero

/-- Explicit matrix `E_{u, v} = e_{u, v} - ε_u ε_v e_{v, u}` belonging to `soDiag ε` for `u < v`. -/
def soDiagBasisMatrix {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    (ε : I → K) (p : UpperPair I) : Matrix I I K :=
  Matrix.of fun a b =>
    if a = p.val.1 ∧ b = p.val.2 then 1
    else if a = p.val.2 ∧ b = p.val.1 then -(ε p.val.1 * ε p.val.2)
    else 0

omit [CharZero K] in
theorem soDiagBasisMatrix_mem {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    {ε : I → K} (hε : ∀ i : I, ε i * ε i = 1) (p : UpperPair I) :
    soDiagBasisMatrix ε p ∈ soDiag ε := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (soDiagBasisMatrix ε p).transpose * Matrix.diagonal ε =
    Matrix.diagonal ε * (-soDiagBasisMatrix ε p)
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.neg_apply,
    soDiagBasisMatrix, Matrix.of_apply]
  have hNe : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  by_cases hCaseA : b = p.val.1 ∧ a = p.val.2
  · rcases hCaseA with ⟨rfl, rfl⟩
    have hNot : ¬(p.val.2 = p.val.1 ∧ p.val.1 = p.val.2) := fun h => hNe h.1.symm
    simp only [and_self, ↓reduceIte, hNot]
    calc
      (1 : K) * ε p.val.1 = ε p.val.1 * (ε p.val.2 * ε p.val.2) := by
        rw [hε p.val.2, mul_one, one_mul]
      _ = ε p.val.2 * (- -(ε p.val.1 * ε p.val.2)) := by ring
  · by_cases hCaseB : b = p.val.2 ∧ a = p.val.1
    · rcases hCaseB with ⟨rfl, rfl⟩
      simp only [hCaseA, ↓reduceIte, and_self]
      have hSq := hε p.val.2
      linear_combination -ε p.val.1 * hSq
    · have hNotRevA : ¬(a = p.val.1 ∧ b = p.val.2) := fun h => hCaseB ⟨h.2, h.1⟩
      have hNotRevB : ¬(a = p.val.2 ∧ b = p.val.1) := fun h => hCaseA ⟨h.2, h.1⟩
      simp [hCaseA, hCaseB, hNotRevA, hNotRevB]

/-- Linear isomorphism `(UpperPair I → K) ≃ₗ[K] soDiag ε` identifying coordinates with strictly
upper-triangular entries `X.val p.val.1 p.val.2`. -/
noncomputable def soDiagCoordEquiv {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    {ε : I → K} (hε : ∀ i : I, ε i * ε i = 1) :
    (UpperPair I → K) ≃ₗ[K] soDiag ε where
  toFun c :=
    ⟨∑ p : UpperPair I, c p • soDiagBasisMatrix ε p,
      Submodule.sum_mem (soDiag ε).toSubmodule fun p _ =>
        Submodule.smul_mem (soDiag ε).toSubmodule (c p) (soDiagBasisMatrix_mem hε p)⟩
  map_add' c d := by
    ext a b
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext a b
    simp [mul_smul, Finset.smul_sum]
  invFun X p := X.val p.val.1 p.val.2
  left_inv c := by
    ext p
    simp only [Matrix.sum_apply, Matrix.smul_apply, soDiagBasisMatrix, Matrix.of_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      have hNotSame : ¬(p.val.1 = q.val.1 ∧ p.val.2 = q.val.2) := by
        intro hEq
        apply hqp
        ext <;> [exact hEq.1.symm; exact hEq.2.symm]
      have hNotSwap : ¬(p.val.1 = q.val.2 ∧ p.val.2 = q.val.1) := by
        intro hEq
        have hLtP := p.property
        have hLtQ := q.property
        rw [hEq.1, hEq.2] at hLtP
        exact lt_asymm hLtP hLtQ
      simp [hNotSame, hNotSwap]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  right_inv X := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, soDiagBasisMatrix, Matrix.of_apply,
      smul_eq_mul]
    rcases lt_trichotomy a b with hLt | rfl | hGt
    · let p : UpperPair I := ⟨(a, b), hLt⟩
      rw [Finset.sum_eq_single p]
      · simp [p]
      · intro q _ hqp
        have hNotSame : ¬(a = q.val.1 ∧ b = q.val.2) := by
          intro hEq
          apply hqp
          ext <;> [exact hEq.1.symm; exact hEq.2.symm]
        have hNotSwap : ¬(a = q.val.2 ∧ b = q.val.1) := by
          intro hEq
          have hLtQ := q.property
          rw [← hEq.1, ← hEq.2] at hLtQ
          exact lt_asymm hLt hLtQ
        simp [hNotSame, hNotSwap]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))
    · rw [soDiag_diag_zero hε X a]
      apply Finset.sum_eq_zero
      intro q _
      have hNe : q.val.1 ≠ q.val.2 := ne_of_lt q.property
      have hNotA : ¬(a = q.val.1 ∧ a = q.val.2) := fun h => hNe (h.1.symm.trans h.2)
      have hNotB : ¬(a = q.val.2 ∧ a = q.val.1) := fun h => hNe (h.2.symm.trans h.1)
      simp [hNotA, hNotB]
    · let p : UpperPair I := ⟨(b, a), hGt⟩
      rw [Finset.sum_eq_single p]
      · have hNe : b ≠ a := ne_of_lt hGt
        have hNotSame : ¬(a = b ∧ b = a) := fun h => hNe h.1.symm
        simp only [p, hNotSame, ↓reduceIte, and_self]
        rw [soDiag_entry_swap hε X b a]
        ring
      · intro q _ hqp
        have hNotSwap : ¬(a = q.val.2 ∧ b = q.val.1) := by
          intro hEq
          apply hqp
          ext <;> [exact hEq.2.symm; exact hEq.1.symm]
        have hNotSame : ¬(a = q.val.1 ∧ b = q.val.2) := by
          intro hEq
          have hLtQ := q.property
          rw [← hEq.1, ← hEq.2] at hLtQ
          exact lt_asymm hGt hLtQ
        simp [hNotSame, hNotSwap]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))

/-- Canonical upper-pair basis of `soDiag ε`. -/
noncomputable def soDiagBasis {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    {ε : I → K} (hε : ∀ i : I, ε i * ε i = 1) :
    Module.Basis (UpperPair I) K (soDiag ε) :=
  (Pi.basisFun K (UpperPair I)).map (soDiagCoordEquiv hε)

theorem soDiagBasis_apply_val {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    {ε : I → K} (hε : ∀ i : I, ε i * ε i = 1) (p : UpperPair I) :
    (soDiagBasis hε p).val = soDiagBasisMatrix ε p := by
  ext a b
  dsimp [soDiagBasis, soDiagCoordEquiv]
  simp only [Pi.basisFun_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [Pi.single_eq_of_ne hqp]
  · intro hp
    exact False.elim (hp (Finset.mem_univ p))

theorem soDiagBasis_repr_apply {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    {ε : I → K} (hε : ∀ i : I, ε i * ε i = 1) (Z : soDiag ε) (p : UpperPair I) :
    (soDiagBasis hε).repr Z p = Z.val p.val.1 p.val.2 :=
  rfl

/-- Diagonal matrix element `([X, [Y, E_{u, v}]])_{u, v}` of `ad X ∘ ad Y` in the `soDiag` basis. -/
theorem soDiag_double_commutator_entry {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    {ε : I → K} (hε : ∀ i : I, ε i * ε i = 1)
    (X Y : soDiag ε) (p : UpperPair I) :
    ((⁅X, ⁅Y, soDiagBasis hε p⁆⁆ : soDiag ε).val p.val.1 p.val.2) =
      (X.val * Y.val) p.val.1 p.val.1 + (X.val * Y.val) p.val.2 p.val.2 -
        X.val p.val.1 p.val.2 * Y.val p.val.2 p.val.1 -
        X.val p.val.2 p.val.1 * Y.val p.val.1 p.val.2 := by
  let u : I := p.val.1
  let v : I := p.val.2
  have huv : u ≠ v := ne_of_lt p.property
  let E : Matrix I I K := soDiagBasisMatrix ε p
  let M : Matrix I I K := Y.val * E - E * Y.val
  have hVal :
      ((⁅X, ⁅Y, soDiagBasis hε p⁆⁆ : soDiag ε).val u v) = (X.val * M - M * X.val) u v := by
    change (X.val * (Y.val * (soDiagBasis hε p).val - (soDiagBasis hε p).val * Y.val) -
      (Y.val * (soDiagBasis hε p).val - (soDiagBasis hε p).val * Y.val) * X.val) u v = _
    rw [soDiagBasis_apply_val hε p]
  rw [hVal]
  have hMRight : ∀ k : I, M k v = Y.val k u + (if k = v then ε u * ε v * Y.val u v else 0) := by
    intro k
    dsimp [M, E, soDiagBasisMatrix]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hL :
        (∑ j : I, Y.val k j *
          (if j = u ∧ v = v then 1
           else if j = v ∧ v = u then -(ε u * ε v) else 0)) = Y.val k u := by
      rw [Finset.sum_eq_single u]
      · simp [u, v]
      · intro j _ hju
        have hNotSwap : ¬(j = v ∧ v = u) := fun h => huv h.2.symm
        simp [hju, hNotSwap]
      · intro hu
        exact False.elim (hu (Finset.mem_univ u))
    have hR :
        (∑ j : I,
          (if k = u ∧ j = v then 1
           else if k = v ∧ j = u then -(ε u * ε v) else 0) * Y.val j v) =
          if k = u then Y.val v v else if k = v then -(ε u * ε v) * Y.val u v else 0 := by
      by_cases hku : k = u
      · subst hku
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single v]
        · simp
        · intro j _ hjv
          have hNot : ¬(u = v ∧ j = u) := fun h => huv h.1
          simp [hjv, hNot]
        · intro hv
          exact False.elim (hv (Finset.mem_univ v))
      · simp only [hku, ↓reduceIte]
        by_cases hkv : k = v
        · subst hkv
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single u]
          · simp
          · intro j _ hju
            simp [hju]
          · intro hu
            exact False.elim (hu (Finset.mem_univ u))
        · simp only [hkv, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro j _
          simp
    change (∑ j : I, Y.val k j * _) - (∑ j : I, _ * Y.val j v) = _
    rw [hL, hR, soDiag_diag_zero hε Y v]
    by_cases hku : k = u
    · subst hku
      have hNotUV : ¬(u = v) := huv
      simp [hNotUV]
    · simp only [hku, ↓reduceIte]
      split_ifs <;> ring
  have hMLeft : ∀ k : I, M u k = -(ε u * ε v * (if k = u then Y.val u v else 0)) - Y.val v k := by
    intro k
    dsimp [M, E, soDiagBasisMatrix]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hL :
        (∑ j : I, Y.val u j *
          (if j = u ∧ k = v then 1
           else if j = v ∧ k = u then -(ε u * ε v) else 0)) =
          if k = v then Y.val u u else if k = u then Y.val u v * -(ε u * ε v) else 0 := by
      by_cases hkv : k = v
      · subst hkv
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single u]
        · simp
        · intro j _ hju
          have hNot : ¬(j = v ∧ v = u) := fun h => huv h.2.symm
          simp [hju, hNot]
        · intro hu
          exact False.elim (hu (Finset.mem_univ u))
      · simp only [hkv, ↓reduceIte]
        by_cases hku : k = u
        · subst hku
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single v]
          · simp
          · intro j _ hjv
            simp [hjv]
          · intro hv
            exact False.elim (hv (Finset.mem_univ v))
        · simp only [hku, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro j _
          simp
    have hR :
        (∑ j : I,
          (if u = u ∧ j = v then 1
           else if u = v ∧ j = u then -(ε u * ε v) else 0) * Y.val j k) = Y.val v k := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro j _ hjv
        simp [hjv, huv]
      · intro hv
        exact False.elim (hv (Finset.mem_univ v))
    change (∑ j : I, Y.val u j * _) - (∑ j : I, _ * Y.val j k) = _
    rw [hL, hR, soDiag_diag_zero hε Y u]
    by_cases hkv : k = v
    · subst hkv
      have hNotVU : ¬(v = u) := huv.symm
      simp [hNotVU]
    · simp only [hkv, ↓reduceIte]
      split_ifs <;> ring
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  have hFirstSum :
      (∑ k : I, X.val u k * M k v) =
        (X.val * Y.val) u u + ε u * ε v * X.val u v * Y.val u v := by
    calc
      (∑ k : I, X.val u k * M k v) =
          ∑ k : I, (X.val u k * Y.val k u +
            if k = v then X.val u k * (ε u * ε v * Y.val u v) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hMRight k]
        split_ifs <;> ring
      _ = (X.val * Y.val) u u + ε u * ε v * X.val u v * Y.val u v := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v]
        simp only [Finset.mem_univ, ↓reduceIte, Matrix.mul_apply]
        ring
  have hSecondSum :
      (∑ k : I, M u k * X.val k v) =
        -(ε u * ε v * Y.val u v * X.val u v) - (Y.val * X.val) v v := by
    calc
      (∑ k : I, M u k * X.val k v) =
          ∑ k : I, ((if k = u then -(ε u * ε v * Y.val u v) * X.val k v else 0) -
            Y.val v k * X.val k v) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hMLeft k]
        split_ifs <;> ring
      _ = -(ε u * ε v * Y.val u v * X.val u v) - (Y.val * X.val) v v := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ u]
        simp only [Finset.mem_univ, ↓reduceIte, Matrix.mul_apply]
        ring
  have hDiagComm : (Y.val * X.val) v v = (X.val * Y.val) v v := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      Y.val v k * X.val k v =
          (-(ε k * ε v * Y.val k v)) * (-(ε v * ε k * X.val v k)) := by
        rw [soDiag_entry_swap hε Y k v, soDiag_entry_swap hε X v k]
      _ = (ε k * ε k) * (ε v * ε v) * (X.val v k * Y.val k v) := by ring
      _ = X.val v k * Y.val k v := by rw [hε k, hε v, one_mul, one_mul]
  change (∑ k : I, X.val u k * M k v) - (∑ k : I, M u k * X.val k v) =
    (X.val * Y.val) u u + (X.val * Y.val) v v -
      X.val u v * Y.val v u - X.val v u * Y.val u v
  rw [hFirstSum, hSecondSum, hDiagComm, soDiag_entry_swap hε Y u v, soDiag_entry_swap hε X u v]
  ring

/-- **General Intrinsic Killing-Form Theorem for `soDiag ε`**:
Over any characteristic-zero field `K` and finite linearly ordered index type `I` (`ε_i^2 = 1`),
`killingForm K (soDiag ε) X Y = ((Fintype.card I : K) - 2) * Matrix.trace (X.val * Y.val)`. -/
theorem killingForm_soDiag_eq {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    {ε : I → K} (hε : ∀ i : I, ε i * ε i = 1) (X Y : soDiag ε) :
    killingForm K (soDiag ε) X Y =
      ((Fintype.card I : K) - 2) * Matrix.trace (X.val * Y.val) := by
  let b := soDiagBasis hε
  change LinearMap.trace K (soDiag ε) (LieAlgebra.ad K (soDiag ε) X ∘ₗ LieAlgebra.ad K (soDiag ε) Y) =
    ((Fintype.card I : K) - 2) * Matrix.trace (X.val * Y.val)
  rw [LinearMap.trace_eq_matrix_trace K b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, b, soDiagBasis_repr_apply hε]
  let term : I → I → K := fun u v =>
    (X.val * Y.val) u u + (X.val * Y.val) v v -
      X.val u v * Y.val v u - X.val v u * Y.val u v
  have hUpperEq :
      (∑ p : UpperPair I, ((⁅X, ⁅Y, soDiagBasis hε p⁆⁆ : soDiag ε).val p.val.1 p.val.2)) =
        ∑ p : UpperPair I, term p.val.1 p.val.2 :=
    Finset.sum_congr rfl fun p _ => soDiag_double_commutator_entry hε X Y p
  rw [hUpperEq]
  have hSymmTerm : ∀ u v : I, term v u = term u v := by
    intro u v
    dsimp [term]
    ring
  have hDiagTerm : ∀ u : I, term u u = (2 : K) * (X.val * Y.val) u u := by
    intro u
    dsimp [term]
    rw [soDiag_diag_zero hε X u, soDiag_diag_zero hε Y u]
    ring
  have hDoubleSum :
      (2 : K) * (∑ p : UpperPair I, term p.val.1 p.val.2) +
        (∑ u : I, term u u) =
        ∑ u : I, ∑ v : I, term u v := by
    have hUpperFilter :
        (∑ p : UpperPair I, term p.val.1 p.val.2) =
          ∑ q ∈ Finset.univ.filter (fun q : I × I => q.1 < q.2), term q.1 q.2 := by
      refine Finset.sum_bij (fun (p : UpperPair I) _ => p.val) ?_ ?_ ?_ ?_
      · intro p _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩
      · intro pa _ pb _ hEq
        exact Subtype.ext hEq
      · intro q hq
        exact ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    have hLowerEqUpper :
        (∑ q ∈ Finset.univ.filter (fun q : I × I => q.2 < q.1), term q.1 q.2) =
          ∑ q ∈ Finset.univ.filter (fun q : I × I => q.1 < q.2), term q.1 q.2 := by
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _, hq.2⟩
      · intro qa _ qb _ hEq
        ext <;> [exact (Prod.mk.inj hEq).2; exact (Prod.mk.inj hEq).1]
      · intro q hq
        rw [Finset.mem_filter] at hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, rfl⟩
      · intro q _
        exact hSymmTerm q.2 q.1
    have hDiagFilter :
        (∑ u : I, term u u) =
          ∑ q ∈ Finset.univ.filter (fun q : I × I => q.1 = q.2), term q.1 q.2 := by
      refine Finset.sum_bij (fun u _ => (u, u)) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro ua _ ub _ hEq
        exact (Prod.mk.inj hEq).1
      · intro q hq
        rw [Finset.mem_filter] at hq
        exact ⟨q.1, Finset.mem_univ _, Prod.ext rfl hq.2⟩
      · intro _ _
        rfl
    have hProdSum :
        (∑ q : I × I, term q.1 q.2) = ∑ u : I, ∑ v : I, term u v :=
      Fintype.sum_prod_type fun q : I × I => term q.1 q.2
    rw [hUpperFilter, two_mul]
    nth_rw 1 [← hLowerEqUpper]
    rw [hDiagFilter, ← hProdSum]
    have hPointwise :
        ∀ q : I × I,
          term q.1 q.2 =
            (if q.2 < q.1 then term q.1 q.2 else 0) +
            (if q.1 < q.2 then term q.1 q.2 else 0) +
            (if q.1 = q.2 then term q.1 q.2 else 0) := by
      intro q
      rcases lt_trichotomy q.1 q.2 with hLt | hEq | hGt
      · have hNotGt : ¬(q.2 < q.1) := lt_asymm hLt
        have hNotEq : ¬(q.1 = q.2) := ne_of_lt hLt
        simp [hLt, hNotGt, hNotEq]
      · simp [hEq]
      · have hNotLt : ¬(q.1 < q.2) := lt_asymm hGt
        have hNotEq : ¬(q.1 = q.2) := ne_of_gt hGt
        simp [hGt, hNotLt, hNotEq]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => (hPointwise q).symm
  have hAllSum :
      (∑ u : I, ∑ v : I, term u v) =
        ((2 : K) * (Fintype.card I : K) - 2) * Matrix.trace (X.val * Y.val) := by
    dsimp [term]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hTr : Matrix.trace (X.val * Y.val) = ∑ u : I, (X.val * Y.val) u u := rfl
    have hCrossA :
        (∑ u : I, ∑ v : I, X.val u v * Y.val v u) = Matrix.trace (X.val * Y.val) := by
      rw [hTr]
      simp [Matrix.mul_apply]
    have hCrossB :
        (∑ u : I, ∑ v : I, X.val v u * Y.val u v) = Matrix.trace (X.val * Y.val) := by
      rw [Finset.sum_comm]
      exact hCrossA
    have hLeftDiag :
        (∑ u : I, (Fintype.card I : K) * (X.val * Y.val) u u) =
          (Fintype.card I : K) * Matrix.trace (X.val * Y.val) := by
      rw [← Finset.mul_sum, hTr]
    rw [hLeftDiag, hCrossA, hCrossB, ← hTr]
    ring
  have hDiagSum :
      (∑ u : I, term u u) = (2 : K) * Matrix.trace (X.val * Y.val) := by
    calc
      (∑ u : I, term u u) = ∑ u : I, (2 : K) * (X.val * Y.val) u u :=
        Finset.sum_congr rfl fun u _ => hDiagTerm u
      _ = (2 : K) * Matrix.trace (X.val * Y.val) := by
        rw [← Finset.mul_sum]
        rfl
  rw [hAllSum, hDiagSum] at hDoubleSum
  change (∑ p : UpperPair I, term p.val.1 p.val.2) =
    ((Fintype.card I : K) - 2) * Matrix.trace (X.val * Y.val)
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  linear_combination hDoubleSum

end OrthogonalLieKillingFormula

end TruthMines.HodgeConjecture
