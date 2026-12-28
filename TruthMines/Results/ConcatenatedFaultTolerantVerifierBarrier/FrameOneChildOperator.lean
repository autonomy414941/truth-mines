module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.FrameDecoderOperator

/-! The one-child correction is a linear operator identity for arbitrary
complex two-by-two matrices. In particular a child with an arbitrary
discarded environment is permitted: each environment matrix entry
is such an operator, and the corrected root is independent of it. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def frameActOnChild (i : Fin 9) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  Matrix.of fun x y => if ∀ k : Fin 9, k≠i → x k=y k then A (x i) (y i) else 0

def bellExpansionCoeff (A : Matrix (Fin 2) (Fin 2) ℂ) : ABNBellLabel → ℂ
  | .bI => (A 0 0+A 1 1)/2
  | .bZ => (A 0 0-A 1 1)/2
  | .bX => (A 0 1+A 1 0)/2
  | .bXZ => (A 0 1-A 1 0)/2

/-- Exact expansion in the real ZX convention used by the ABN Bell
basis, valid for arbitrary complex matrices, not just unitaries. -/
theorem bellExpansion (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ∑ q : ABNBellLabel, bellExpansionCoeff A q • q.pauliMat := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  have h : (Finset.univ : Finset ABNBellLabel) = {.bI,.bX,.bXZ,.bZ} := by decide
  rw [h]
  fin_cases x <;> fin_cases y <;>
    simp [bellExpansionCoeff,ABNBellLabel.pauliMat,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem frameActOnChild_bell (i : Fin 9) (q : ABNBellLabel) :
    frameActOnChild i q.pauliMat=bellPauliStringOp (frameBellAt i q) := by
  ext x y
  unfold frameActOnChild bellPauliStringOp
  rw [Matrix.of_apply,Matrix.of_apply]
  by_cases h : ∀ k : Fin 9, k≠i → x k=y k
  · rw [ite_eq_left h,Finset.prod_eq_single i]
    · simp [frameBellAt]
    · intro k _ hk
      rw [frameBellAt,ite_eq_right hk,h k hk]
      rcases fin2_eq_zero_or_one (y k) with hy|hy <;> rw [hy] <;> rfl
    · simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨k,hki,hxy⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    rw [frameBellAt,ite_eq_right hki]
    rcases fin2_eq_zero_or_one (x k) with hx|hx <;>
      rcases fin2_eq_zero_or_one (y k) with hy|hy <;>
      rw [hx,hy] at hxy ⊢ <;> first | contradiction | rfl

theorem frameActOnChild_expansion (i : Fin 9) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frameActOnChild i A =
      ∑ q : ABNBellLabel, bellExpansionCoeff A q • bellPauliStringOp (frameBellAt i q) := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  simp only [←frameActOnChild_bell,frameActOnChild,Matrix.of_apply,Matrix.smul_apply]
  by_cases h : ∀ k : Fin 9, k≠i → x k=y k
  · simp only [ite_eq_left h]
    have he := congrFun (congrFun (bellExpansion A) (x i)) (y i)
    rwa [Matrix.sum_apply] at he
  · simp [h]

def frameEraseRoot (x : ABNOut 9) : ABNOut 9 := fun k => if k=0 then 0 else x k

theorem frameRecoveredWord_add_eq_iff (b : Fin 2) (s x : ABNOut 9) (hs : s 0=0) :
    x=frameRecoveredWord b+s ↔ x 0=b ∧ frameEraseRoot x=s := by
  constructor
  · intro h
    subst x
    refine ⟨?_,?_⟩
    · simp [frameRecoveredWord,hs]
    · funext k
      by_cases hk : k=0
      · subst k; simp [frameEraseRoot,hs]
      · simp [frameEraseRoot,frameRecoveredWord,hk]
  · rintro ⟨h0,he⟩
    funext k
    by_cases hk : k=0
    · subst k; simpa [frameRecoveredWord,hs] using h0
    · have hh := congrFun he k
      simpa [frameEraseRoot,frameRecoveredWord,hk] using hh

/-- The environment-dependent response, independent of the logical bit. -/
def frameChildSyndromeAmplitude (i : Fin 9) (A : Matrix (Fin 2) (Fin 2) ℂ) (x : ABNOut 9) : ℂ :=
  ∑ q : ABNBellLabel, bellExpansionCoeff A q * frameBellScalar q *
    abnBasisKet (frameFaultSyndrome i q.xBit (bellZBit q)) (frameEraseRoot x)

/-- The full operator correction with an arbitrary erroneous child is
the identity on the encoded qubit tensor an input-independent syndrome. -/
theorem frameDecoder_oneChild (b : Fin 2) (i : Fin 9) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (x : ABNOut 9) :
    (frameDecoder *ᵥ (frameActOnChild i A *ᵥ shor9CodeKet b)) x =
      if x 0=b then frameChildSyndromeAmplitude i A x else 0 := by
  classical
  rw [frameActOnChild_expansion]
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.mulVec_sum,Matrix.mulVec_smul,
    frameDecoder_singleBell,smul_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  unfold frameChildSyndromeAmplitude
  by_cases h : x 0=b
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro q _
    unfold abnBasisKet
    simp [frameRecoveredWord_add_eq_iff b _ _ (frameFaultSyndrome_root i q.xBit (bellZBit q)),h]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro q _
    unfold abnBasisKet
    simp [frameRecoveredWord_add_eq_iff b _ _ (frameFaultSyndrome_root i q.xBit (bellZBit q)),h]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
