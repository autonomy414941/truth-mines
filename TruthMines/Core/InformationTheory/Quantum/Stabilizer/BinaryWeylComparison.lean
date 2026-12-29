/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.BinaryWeyl
public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.PermutationClifford

/-!
# Binary Weyl operators and the canonical Hermitian matrix Pauli basis

The coordinate equivalence and actual matrix entries identify the Z^b X^a
representatives up to the precise phase with the existing I/X/Y/Z tensor
operators. Character orthogonality, and hence nonvanishing of a Pauli matrix
coefficient between arbitrary nonzero vectors, follow from the existing
matrix-basis completeness theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset Matrix TruthMines.Core.InformationTheory.Quantum
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

/-- Coordinatewise conversion from pairs of binary vectors to I/X/Y/Z labels. -/
def wordLabels (n : ℕ) : Word n ≃ (Fin n → Fin 4) where
  toFun p := fun i => sympPairToPauli (p.1 i, p.2 i)
  invFun p := (pauliXVec p, pauliZVec p)
  left_inv p := by
    apply Prod.ext <;> funext i <;>
      simp [pauliXVec, pauliZVec, sympPairToPauli_right_inv]
  right_inv p := by
    funext i
    exact sympPairToPauli_left_inv (p i)

private theorem wordLabels_x (p : Word n) : pauliXVec (wordLabels n p) = p.1 :=
  congr_arg Prod.fst ((wordLabels n).left_inv p)

private theorem wordLabels_z (p : Word n) : pauliZVec (wordLabels n p) = p.2 :=
  congr_arg Prod.snd ((wordLabels n).left_inv p)

/-- Precise phase comparing the tensor Hermitian Pauli representative with
the signed real Weyl representative Z^b X^a. The Y-factor count contributes
a power of i, and exchanging X and Z contributes the binary dot-product sign. -/
def wordMatrixPhase (p : Word n) : ℂ :=
  (∏ i : Fin n, if p.1 i = 1 ∧ p.2 i = 1 then Complex.I else 1) *
    sign (dotProduct p.2 p.1)

/-- Equality of the actual canonical matrix entries and the corresponding
Euclidean-space Weyl operator on its genuine standard basis vectors. -/
theorem pauliString_word_entry (p : Word n) (x y : Bits n) :
    pauliString (wordLabels n p) ((qubitEquivZMod2 n).symm x)
      ((qubitEquivZMod2 n).symm y) =
      wordMatrixPhase p * pauli p (EuclideanSpace.basisFun (Bits n) ℂ y) x := by
  rw [pauliString_entry_zmod2, pauli_apply, EuclideanSpace.basisFun_apply]
  simp only [Equiv.apply_symm_apply, wordLabels_x, wordLabels_z, ← sign_eq_one,
    PiLp.single_apply, wordMatrixPhase]
  rw [← show sign (dotProduct p.2 x) = (if dotProduct p.2 x = 0 then (1 : ℂ) else -1) from rfl]
  by_cases h : x = y + p.1
  · have hy : x + p.1 = y := by rw [h, add_assoc, bits_self, add_zero]
    rw [ite_eq_left h, ite_eq_left hy, one_mul, mul_one, mul_assoc, ← sign_add, ← dotProduct_add]
    rw [add_comm p.1 x, hy]
    rfl
  · have hy : x + p.1 ≠ y := by
      intro h'
      apply h
      rw [← h', add_assoc, bits_self, add_zero]
    simp [h, hy]

private theorem word_diagonal (a b x : Bits n) :
    pauliString (wordLabels n (a,b)) ((qubitEquivZMod2 n).symm x)
        ((qubitEquivZMod2 n).symm x) =
      if a = 0 then sign (dotProduct b x) else 0 := by
  rw [pauliString_word_entry, pauli_apply, EuclideanSpace.basisFun_apply]
  simp only [PiLp.single_apply, wordMatrixPhase]
  by_cases ha : a = 0
  · subst a
    simp [sign]
  · have hx : x + a ≠ x := by intro h; exact ha (add_left_cancel (h.trans (add_zero x).symm))
    simp [ha,hx]

/-- Orthogonality of the binary characters is the diagonal specialization of
the canonical complete Hermitian Pauli matrix basis. -/
theorem character_pair (x y : Bits n) :
    (∑ b : Bits n, sign (dotProduct b x) * sign (dotProduct b y)) =
      if x = y then (Fintype.card (Bits n) : ℂ) else (0 : ℂ) := by
  let e := qubitEquivZMod2 n
  have h := pauliString_complete_entry (e.symm x) (e.symm x) (e.symm y) (e.symm y)
  rw [← (wordLabels n).sum_comp (fun p => star (pauliString p (e.symm x) (e.symm x)) *
    pauliString p (e.symm y) (e.symm y)), Fintype.sum_prod_type] at h
  dsimp [e] at h
  simp_rw [word_diagonal] at h
  rw [sum_eq_single (0 : Bits n)] at h
  · have hc : (Fintype.card (Bits n) : ℂ) = (2 : ℂ)^n := by simp [Bits]
    simp only [ite_true, sign_conj] at h
    simpa [hc,e.symm.injective.eq_iff] using h
  · intro a _ ha
    simp [ha]
  · simp

theorem spin_link {x y : Vec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ b, ⟪x,spin b y⟫_ℂ ≠ 0 := by
  by_contra! h
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! he
    exact hx (PiLp.ext he)
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! he
    exact hy (PiLp.ext he)
  let d := i + j
  have hz (b : Bits n) : ⟪x,pauli (d,b) y⟫_ℂ = 0 := by
    have he := h (d,b)
    rw [spin_apply,inner_smul_right] at he
    exact (mul_eq_zero.mp he).resolve_left (phase_ne _)
  let f (z : Bits n) := y (z+d) * conj (x z)
  have hf (b : Bits n) : ∑ z, sign (dotProduct b z) * f z = 0 := by
    rw [← hz b,PiLp.inner_apply]
    refine sum_congr rfl fun z _ => ?_
    rw [RCLike.inner_apply]
    exact (mul_assoc _ _ _).symm
  have he : ∑ b, sign (dotProduct b i) * ∑ z, sign (dotProduct b z) * f z = 0 := by
    simp [hf]
  simp only [mul_sum,← mul_assoc] at he
  rw [sum_comm] at he
  simp only [← sum_mul,character_pair] at he
  have hd : i+d = j := by rw [show d=i+j from rfl,← add_assoc,bits_self,zero_add]
  have h0 : (Fintype.card (Bits n) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Bits n)).ne'
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at he
  exact (mul_ne_zero h0 (show f i ≠ 0 by simp [f,hd,hi,hj])) he


end TruthMines.Core.InformationTheory.Quantum.BinaryWeyl
