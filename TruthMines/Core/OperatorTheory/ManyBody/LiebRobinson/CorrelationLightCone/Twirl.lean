module

public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator
open Matrix
open TruthMines.Core.InformationTheory.Quantum

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

section SignedPermutations

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev SignedLabel (n : Type*) := Equiv.Perm n × (n → Bool)

private def signScalar (b : Bool) : ℂ := if b then -1 else 1

private theorem signScalar_xor (a b : Bool) :
    signScalar a * signScalar b = signScalar (Bool.xor a b) := by
  cases a <;> cases b <;> simp [signScalar, Bool.xor]

private noncomputable def signs (s : n → Bool) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => signScalar (s i))

private noncomputable def perm (p : Equiv.Perm n) : Matrix n n ℂ :=
  (Matrix.permMatrixHom (n := n) (R := ℂ)) p

private theorem signs_mul (s t : n → Bool) :
    signs s * signs t = signs (fun i => Bool.xor (s i) (t i)) := by
  simp only [signs, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact signScalar_xor (s i) (t i)

omit [Fintype n] in
private theorem signs_star (s : n → Bool) : star (signs s) = signs s := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.star_apply, signs, Matrix.diagonal_apply_eq]
    cases s i <;> simp [signScalar]
  · simp [Matrix.star_apply, signs, h, Ne.symm h]

private theorem signs_unitary (s : n → Bool) : signs s ∈ Matrix.unitaryGroup n ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change signs s * star (signs s) = 1
  rw [signs_star, signs_mul]
  have h : (fun i => Bool.xor (s i) (s i)) = fun _ => false := by
    funext i
    cases s i <;> rfl
  rw [h]
  simp [signs, signScalar]

private theorem perm_mul (p q : Equiv.Perm n) : perm p * perm q = perm (p * q) :=
  (map_mul (Matrix.permMatrixHom (n := n) (R := ℂ)) p q).symm

private theorem perm_star (p : Equiv.Perm n) : star (perm p) = perm p⁻¹ := by
  simp [perm, Matrix.star_eq_conjTranspose]

private theorem perm_unitary (p : Equiv.Perm n) : perm p ∈ Matrix.unitaryGroup n ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change perm p * star (perm p) = 1
  rw [perm_star, perm_mul, mul_inv_cancel]
  exact map_one (Matrix.permMatrixHom (n := n) (R := ℂ))

private theorem perm_apply (p : Equiv.Perm n) (i j : n) :
    perm p i j = if p j = i then 1 else 0 := by
  rw [perm, Matrix.permMatrixHom_apply]
  change (p⁻¹ : Equiv.Perm n).toPEquiv.toMatrix i j = _
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  change (if j = p.symm i then (1 : ℂ) else 0) = _
  have h : j = p.symm i ↔ p j = i := by
    constructor
    · intro h
      simp [h]
    · intro h
      rw [← h, p.symm_apply_apply]
  simp only [h]

private theorem perm_signs (p : Equiv.Perm n) (s : n → Bool) :
    perm p * signs s = signs (fun i => s ((p⁻¹ : Equiv.Perm n) i)) * perm p := by
  ext i j
  simp only [signs, Matrix.mul_diagonal, Matrix.diagonal_mul, perm_apply]
  by_cases h : p j = i
  · have hj : (p⁻¹ : Equiv.Perm n) i = j := by rw [← h]; simp
    simp [h, hj]
  · simp [h]

private noncomputable def signedPerm (l : SignedLabel n) : Matrix n n ℂ :=
  signs l.2 * perm l.1

private theorem signedPerm_unitary (l : SignedLabel n) :
    signedPerm l ∈ Matrix.unitaryGroup n ℂ :=
  mul_mem (signs_unitary l.2) (perm_unitary l.1)

private def signRelabel (t : n → Bool) : SignedLabel n ≃ SignedLabel n where
  toFun l := (l.1, fun j => Bool.xor (t j) (l.2 j))
  invFun l := (l.1, fun j => Bool.xor (t j) (l.2 j))
  left_inv l := Prod.ext rfl (funext fun j => by
    change Bool.xor (t j) (Bool.xor (t j) (l.2 j)) = l.2 j
    cases t j <;> cases l.2 j <;> rfl)
  right_inv l := Prod.ext rfl (funext fun j => by
    change Bool.xor (t j) (Bool.xor (t j) (l.2 j)) = l.2 j
    cases t j <;> cases l.2 j <;> rfl)

private def permRelabel (q : Equiv.Perm n) : SignedLabel n ≃ SignedLabel n where
  toFun l := (q * l.1, fun j => l.2 ((q⁻¹ : Equiv.Perm n) j))
  invFun l := (q⁻¹ * l.1, fun j => l.2 (q j))
  left_inv l := Prod.ext (by simp [← mul_assoc]) (funext fun j => by simp)
  right_inv l := Prod.ext (by simp [← mul_assoc]) (funext fun j => by simp)

private theorem sign_signedPerm (t : n → Bool) (l : SignedLabel n) :
    signs t * signedPerm l = signedPerm (signRelabel t l) := by
  simp only [signedPerm, signRelabel, Equiv.coe_fn_mk, ← mul_assoc, signs_mul]

private theorem perm_signedPerm (q : Equiv.Perm n) (l : SignedLabel n) :
    perm q * signedPerm l = signedPerm (permRelabel q l) := by
  simp only [signedPerm, permRelabel, Equiv.coe_fn_mk]
  rw [← mul_assoc, perm_signs, mul_assoc, perm_mul]

end SignedPermutations


section TensorTwirl

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private def complTensor (U : Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  (1 : Matrix m m ℂ) ⊗ₖ U

omit [DecidableEq n] in
private theorem complTensor_mul (U V : Matrix n n ℂ) :
    complTensor (m := m) (U * V) = complTensor U * complTensor V := by
  unfold complTensor
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype m] [Fintype n] [DecidableEq n] in
private theorem complTensor_star (U : Matrix n n ℂ) :
    star (complTensor (m := m) U) = complTensor (star U) := by
  simp only [Matrix.star_eq_conjTranspose, complTensor,
    TruthMines.Core.kronecker_conjTranspose, Matrix.conjTranspose_one]

omit [Fintype m] [Fintype n] in
private theorem complTensor_one :
    complTensor (m := m) (1 : Matrix n n ℂ) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [complTensor, Matrix.one_apply, Prod.ext_iff, hi, hj]

private theorem complTensor_unitary (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    complTensor (m := m) U ∈ Matrix.unitaryGroup (m × n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change complTensor (m := m) U * star (complTensor U) = 1
  rw [complTensor_star, ← complTensor_mul, Unitary.mul_star_self_of_mem hU, complTensor_one]

private noncomputable def prodTwirl (A : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (Fintype.card (SignedLabel n) : ℂ)⁻¹ •
    ∑ l : SignedLabel n, complTensor (signedPerm l) * A * star (complTensor (signedPerm l))

private theorem prodTwirl_invariant (A : Matrix (m × n) (m × n) ℂ) (Q : Matrix n n ℂ)
    (e : SignedLabel n ≃ SignedLabel n) (h : ∀ l, Q * signedPerm l = signedPerm (e l)) :
    complTensor Q * prodTwirl A * star (complTensor Q) = prodTwirl A := by
  let T : Matrix (m × n) (m × n) ℂ := complTensor Q
  let W := fun l : SignedLabel n => complTensor (m := m) (signedPerm l)
  have hW (l : SignedLabel n) : T * W l = W (e l) := by
    dsimp only [T, W]
    rw [← complTensor_mul, h]
  have hconj (l : SignedLabel n) : T * (W l * A * star (W l)) * star T =
      W (e l) * A * star (W (e l)) := by
    rw [← hW, star_mul]
    noncomm_ring
  change T * ((Fintype.card (SignedLabel n) : ℂ)⁻¹ •
    ∑ l, W l * A * star (W l)) * star T =
    (Fintype.card (SignedLabel n) : ℂ)⁻¹ • ∑ l, W l * A * star (W l)
  simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun l _ => hconj l)]
  exact congrArg (fun B : Matrix (m × n) (m × n) ℂ => (Fintype.card (SignedLabel n) : ℂ)⁻¹ • B)
    (e.sum_comp fun l => W l * A * star (W l))

private theorem prodTwirl_sign (A : Matrix (m × n) (m × n) ℂ) (s : n → Bool) :
    complTensor (signs s) * prodTwirl A * star (complTensor (signs s)) = prodTwirl A :=
  prodTwirl_invariant A _ (signRelabel s) (sign_signedPerm s)

private theorem prodTwirl_perm (A : Matrix (m × n) (m × n) ℂ) (p : Equiv.Perm n) :
    complTensor (perm p) * prodTwirl A * star (complTensor (perm p)) = prodTwirl A :=
  prodTwirl_invariant A _ (permRelabel p) (perm_signedPerm p)

omit [Fintype m] [Fintype n] in
private theorem complTensor_signs (s : n → Bool) :
    complTensor (m := m) (signs s) = signs (fun i : m × n => s i.2) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [complTensor, signs, Prod.ext_iff, hi, hj]

private def liftedPerm (p : Equiv.Perm n) : Equiv.Perm (m × n) :=
  (Equiv.refl m).prodCongr p

private theorem complTensor_perm (p : Equiv.Perm n) :
    complTensor (m := m) (perm p) = perm (liftedPerm p) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  change (1 : Matrix m m ℂ) i i' * perm p j j' = perm (liftedPerm p) (i, j) (i', j')
  rw [perm_apply, perm_apply]
  by_cases hi : i = i'
  · subst i'
    simp [liftedPerm]
  · simp [liftedPerm, Prod.ext_iff, hi, Ne.symm hi]

private theorem perm_conj_apply (p : Equiv.Perm n) (A : Matrix n n ℂ) (i j : n) :
    (perm p * A * star (perm p)) i j = A ((p⁻¹ : Equiv.Perm n) i) ((p⁻¹ : Equiv.Perm n) j) := by
  rw [perm_star]
  simp only [perm, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, inv_inv,
    PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]
  rfl

private theorem prodTwirl_offDiag (A : Matrix (m × n) (m × n) ℂ)
    (i i' : m) (j j' : n) (hjj : j ≠ j') : prodTwirl A (i, j) (i', j') = 0 := by
  let s : n → Bool := fun k => decide (k = j)
  have h := prodTwirl_sign A s
  rw [complTensor_signs, signs_star] at h
  have hh := congrArg (fun M : Matrix (m × n) (m × n) ℂ => M (i, j) (i', j')) h
  have hj : s j = true := by simp [s]
  have hj' : s j' = false := by simp [s, Ne.symm hjj]
  have hh' : -(prodTwirl A (i, j) (i', j')) = prodTwirl A (i, j) (i', j') := by
    simpa [signs, Matrix.diagonal_mul, Matrix.mul_diagonal, signScalar, hj, hj'] using hh
  linear_combination (-(1 : ℂ) / 2) * hh'

private theorem prodTwirl_diag (A : Matrix (m × n) (m × n) ℂ)
    (i i' : m) (j k : n) : prodTwirl A (i, j) (i', j) = prodTwirl A (i, k) (i', k) := by
  let p := Equiv.swap j k
  have h := prodTwirl_perm A p
  rw [complTensor_perm] at h
  have hh := congrArg (fun M : Matrix (m × n) (m × n) ℂ => M (i, j) (i', j)) h
  change ((perm (liftedPerm p) * prodTwirl A * star (perm (liftedPerm p))) :
    Matrix (m × n) (m × n) ℂ) (i, j) (i', j) =
    prodTwirl A (i, j) (i', j) at hh
  rw [perm_conj_apply] at hh
  have hp (x : m) : ((liftedPerm p)⁻¹ : Equiv.Perm (m × n)) (x, j) = (x, k) := by
    apply (liftedPerm p).injective
    simp [liftedPerm, p]
  simpa only [hp] using hh.symm

private theorem prodTwirl_supported [Nonempty n] (A : Matrix (m × n) (m × n) ℂ) :
    ∃ B : Matrix m m ℂ, prodTwirl A = B ⊗ₖ (1 : Matrix n n ℂ) := by
  let j₀ : n := Classical.choice inferInstance
  let B : Matrix m m ℂ := Matrix.of fun i i' => prodTwirl A (i, j₀) (i', j₀)
  refine ⟨B, ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  change prodTwirl A (i, j) (i', j') = B i i' * (1 : Matrix n n ℂ) j j'
  by_cases h : j = j'
  · subst j'
    simpa [B] using prodTwirl_diag A i i' j j₀
  · simp [h, prodTwirl_offDiag A i i' j j' h]

private def retainedBlock (A : Matrix (m × n) (m × n) ℂ) (i k : m) : Matrix n n ℂ :=
  Matrix.of fun j l => A (i, j) (k, l)

omit [DecidableEq n] in
private theorem retainedBlock_mul_complTensor (A : Matrix (m × n) (m × n) ℂ)
    (U : Matrix n n ℂ) (i k : m) :
    retainedBlock (A * complTensor U) i k = retainedBlock A i k * U := by
  ext j l
  simp only [retainedBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    complTensor, Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [hk']
  · intro h
    exact (h (Finset.mem_univ _)).elim

omit [DecidableEq n] in
private theorem retainedBlock_complTensor_mul (A : Matrix (m × n) (m × n) ℂ)
    (U : Matrix n n ℂ) (i k : m) :
    retainedBlock (complTensor U * A) i k = U * retainedBlock A i k := by
  ext j l
  simp only [retainedBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    complTensor, Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [Ne.symm hi']
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem partialTraceRight_complConj (A : Matrix (m × n) (m × n) ℂ)
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    partialTraceRight (complTensor U * A * star (complTensor U)) = partialTraceRight A := by
  ext i k
  change Matrix.trace (retainedBlock (complTensor U * A * star (complTensor U)) i k) =
    Matrix.trace (retainedBlock A i k)
  rw [complTensor_star, retainedBlock_mul_complTensor, retainedBlock_complTensor_mul]
  calc
    _ = Matrix.trace (star U * (U * retainedBlock A i k)) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [← Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, one_mul]

private theorem label_card_ne_zero : (Fintype.card (SignedLabel n) : ℂ) ≠ 0 := by
  let _ : Nonempty (SignedLabel n) := ⟨(1, fun _ => false)⟩
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card (SignedLabel n) ≠ 0)

private theorem prodTwirl_partialTraceRight (A : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (prodTwirl A) = partialTraceRight A := by
  change partialTraceRightLin (prodTwirl A) = partialTraceRight A
  unfold prodTwirl
  rw [map_smul, map_sum]
  simp only [partialTraceRightLin_apply, partialTraceRight_complConj _ _ (signedPerm_unitary _)]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (label_card_ne_zero (n := n)), one_smul]

/-- The normalized complementary partial trace, lifted back to the product,
is a uniform average of conjugations by unitaries on the complementary factor. -/
theorem exists_complement_twirl [Nonempty n] (A : Matrix (m × n) (m × n) ℂ) :
    ∃ W : (Equiv.Perm n × (n → Bool)) → Matrix n n ℂ,
      (∀ l, W l ∈ Matrix.unitaryGroup n ℂ) ∧
      ((Fintype.card n : ℂ)⁻¹ • partialTraceRight A) ⊗ₖ (1 : Matrix n n ℂ) =
        (Fintype.card (Equiv.Perm n × (n → Bool)) : ℂ)⁻¹ •
          ∑ l, ((1 : Matrix m m ℂ) ⊗ₖ W l) * A * star ((1 : Matrix m m ℂ) ⊗ₖ W l) := by
  refine ⟨signedPerm, signedPerm_unitary, ?_⟩
  change ((Fintype.card n : ℂ)⁻¹ • partialTraceRight A) ⊗ₖ (1 : Matrix n n ℂ) = prodTwirl A
  obtain ⟨B, hB⟩ := prodTwirl_supported A
  have htr := prodTwirl_partialTraceRight A
  rw [hB, partialTraceRight_kronecker, Matrix.trace_one] at htr
  have hcard : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card n ≠ 0)
  rw [← htr, smul_smul, inv_mul_cancel₀ hcard, one_smul, hB]

end TensorTwirl

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone
