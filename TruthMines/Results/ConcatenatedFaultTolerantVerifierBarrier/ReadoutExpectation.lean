module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.GlobalReadoutSupport

/-! Exact Bell-family expectation bounds for the two original
output Hamiltonians. Each block's error mass is bounded by its
actual independent fault event, then averaged over all blocks. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Classical

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def readoutHamiltonian {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (mode : Bool) : ABNMat (2^D) D :=
  if mode then abnHOutSingleBit (ftConcatAccWire hqD) else abnHOutBlockMaj (ftConcatRepWire hqD)

def readoutBlockError {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (mode : Bool)
    (b : Fin (ftConcatR D L)) (bit : Fin 2) : ABNMat (2^D) D :=
  Matrix.diagonal fun x => if globalReadoutBit hqD b mode x.2≠bit then 1 else 0

def readoutErrorAverage {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (mode : Bool)
    (bit : Fin 2) : ABNMat (2^D) D :=
  (((1/(ftConcatR D L:ℝ)):ℝ):ℂ) • ∑ b,readoutBlockError hqD mode b bit

theorem readoutHamiltonian_diag {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (mode : Bool) :
    readoutHamiltonian hqD mode =
      Matrix.diagonal (fun x : ABNSystem (2^D) D =>
        (((1/(ftConcatR D L:ℝ)):ℝ):ℂ) *
          ∑ b : Fin (ftConcatR D L),if globalReadoutBit hqD b mode x.2=0 then (1:ℂ) else 0) := by
  cases mode
  · unfold readoutHamiltonian abnHOutBlockMaj
    simp only [Bool.false_eq_true,ite_false]
    congr 1
    funext x
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    unfold globalReadoutBit localReadoutBit
    change (if 2*hammingWeight (fun i => x.2 (ftConcatRepWire hqD b i)) < 3^L then 1 else 0)=
      (if (if 2*hammingWeight (fun i => x.2 (ftConcatRepWire hqD b i)) < 3^L then (0:Fin 2) else 1)=0 then 1 else 0)
    split_ifs <;> simp_all
  · rfl

theorem readoutErrorAverage_diag {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (mode : Bool) (bit : Fin 2) :
    readoutErrorAverage hqD mode bit =
      Matrix.diagonal (fun x : ABNSystem (2^D) D =>
        (((1/(ftConcatR D L:ℝ)):ℝ):ℂ) *
          ∑ b : Fin (ftConcatR D L),if globalReadoutBit hqD b mode x.2≠bit then (1:ℂ) else 0) := by
  classical
  ext x y
  unfold readoutErrorAverage readoutBlockError
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.diagonal_apply]
  by_cases h : x=y
  · subst y
    simp
  · simp [h]

theorem readoutErrorAverage_accept {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (mode : Bool) :
    readoutErrorAverage hqD mode 1=readoutHamiltonian hqD mode := by
  rw [readoutErrorAverage_diag,readoutHamiltonian_diag]
  congr 1
  funext x
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rcases fin2_eq_zero_or_one (globalReadoutBit hqD b mode x.2) with h|h <;> simp [h]

theorem readoutErrorAverage_reject {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (mode : Bool) :
    readoutHamiltonian hqD mode+readoutErrorAverage hqD mode 0=1 := by
  classical
  rw [readoutErrorAverage_diag,readoutHamiltonian_diag]
  ext x y
  by_cases h : x=y
  · subst y
    simp only [Matrix.add_apply,Matrix.diagonal_apply,↓reduceIte,Matrix.one_apply_eq]
    rw [←mul_add,←Finset.sum_add_distrib]
    have he : (∑ b : Fin (ftConcatR D L),
        ((if globalReadoutBit hqD b mode x.2=0 then (1:ℂ) else 0)+
          (if globalReadoutBit hqD b mode x.2≠0 then (1:ℂ) else 0)))=(ftConcatR D L:ℂ) := by
      calc
        _ = ∑ _b : Fin (ftConcatR D L), (1:ℂ) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : globalReadoutBit hqD b mode x.2=0 <;> simp [hb]
        _ = _ := by simp
    rw [he]
    have hr : (ftConcatR D L:ℝ)≠0 := by
      unfold ftConcatR
      positivity
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
    exact div_mul_cancel₀ _ (by exact_mod_cast hr)
  · simp [h,Matrix.one_apply_ne h]

theorem readoutBlockError_expect_le {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (mode : Bool) (b : Fin (ftConcatR D L)) (bit : Fin 2) (δ : ℝ)
    (ψ : (Fin D × Fin (2^D)→ABNBellLabel) → (ABNOut (2^D)→ℂ))
    (hu : ∀ Q,IsUnitVec (ψ Q))
    (hs : ∀ Q,¬readoutBad hqD b mode Q → ∀ y,globalReadoutBit hqD b mode y≠bit → ψ Q y=0)
    (hp : 27*(D:ℝ)*δ^2≤1/144) :
    expVal (readoutBlockError hqD mode b bit) (abnBellFamilyVec δ ψ)≤readoutErrorBound mode D L δ := by
  unfold readoutBlockError
  rw [expVal_outDiagonal_abnBellFamilyVec δ
    (fun y => if globalReadoutBit hqD b mode y≠bit then (1:ℂ) else 0) ψ]
  have hQ (Q : Fin D × Fin (2^D)→ABNBellLabel) :
      expVal (Matrix.diagonal fun y => if globalReadoutBit hqD b mode y≠bit then (1:ℂ) else 0) (ψ Q)≤
        if readoutBad hqD b mode Q then 1 else 0 := by
    have hdiag : (Matrix.diagonal fun y => if globalReadoutBit hqD b mode y≠bit then (1:ℂ) else 0) =
        Matrix.diagonal (fun y => (((if globalReadoutBit hqD b mode y≠bit then (1:ℝ) else 0):ℝ):ℂ)) := by
      congr 1
      funext y
      split_ifs <;> norm_num
    rw [hdiag,expVal_diagonal_eq]
    by_cases hg : readoutBad hqD b mode Q
    · rw [ite_eq_left hg]
      refine (Finset.sum_le_sum (fun y _ => ?_)).trans_eq (hu Q)
      by_cases hw : globalReadoutBit hqD b mode y≠bit
      · rw [ite_eq_left hw,one_mul]
      · rw [ite_eq_right hw,zero_mul]
        exact sq_nonneg _
    · rw [ite_eq_right hg]
      have he : (∑ y : ABNOut (2^D),
          (if globalReadoutBit hqD b mode y≠bit then (1:ℝ) else 0)*‖ψ Q y‖^2)=0 := by
        apply Finset.sum_eq_zero
        intro y _
        by_cases hw : globalReadoutBit hqD b mode y≠bit
        · rw [hs Q hg y hw]
          simp
        · simp [hw]
      rw [he]
  refine (Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (hQ Q) (sq_nonneg _)).trans ?_
  have hsum : (∑ Q : Fin D × Fin (2^D)→ABNBellLabel, (blockBellWeight δ Q)^2*
      (if readoutBad hqD b mode Q then (1:ℝ) else 0))=bellEventWeight δ (readoutBad hqD b mode) := by
    rw [bellEventWeight_eq_sum]
    apply Finset.sum_congr rfl
    intro Q _
    split_ifs <;> simp
  rw [hsum]
  exact readoutBad_weight_le hqD b mode δ hp

theorem readoutErrorAverage_expect_le {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (mode : Bool) (bit : Fin 2) (δ : ℝ)
    (ψ : (Fin D × Fin (2^D)→ABNBellLabel) → (ABNOut (2^D)→ℂ))
    (hu : ∀ Q,IsUnitVec (ψ Q))
    (hs : ∀ b Q,¬readoutBad hqD b mode Q → ∀ y,globalReadoutBit hqD b mode y≠bit → ψ Q y=0)
    (hp : 27*(D:ℝ)*δ^2≤1/144) :
    expVal (readoutErrorAverage hqD mode bit) (abnBellFamilyVec δ ψ)≤readoutErrorBound mode D L δ := by
  unfold readoutErrorAverage
  rw [expVal_real_smul,expVal_sum]
  have hr : 0<(ftConcatR D L:ℝ) := by unfold ftConcatR; positivity
  calc
    _ ≤ (1/(ftConcatR D L:ℝ))*∑ _b : Fin (ftConcatR D L),readoutErrorBound mode D L δ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
        readoutBlockError_expect_le hqD mode b bit δ ψ hu (hs b) hp) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,←mul_assoc,
        one_div_mul_cancel hr.ne',one_mul]

theorem readout_expect_accept_le {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (mode : Bool) (δ : ℝ)
    (ψ : (Fin D × Fin (2^D)→ABNBellLabel) → (ABNOut (2^D)→ℂ))
    (hu : ∀ Q,IsUnitVec (ψ Q))
    (hs : ∀ b Q,¬readoutBad hqD b mode Q → ∀ y,globalReadoutBit hqD b mode y≠1 → ψ Q y=0)
    (hp : 27*(D:ℝ)*δ^2≤1/144) :
    expVal (readoutHamiltonian hqD mode) (abnBellFamilyVec δ ψ)≤readoutErrorBound mode D L δ := by
  rw [←readoutErrorAverage_accept]
  exact readoutErrorAverage_expect_le hqD mode 1 δ ψ hu hs hp

theorem readout_expect_reject_ge {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (mode : Bool) (δ : ℝ)
    (ψ : (Fin D × Fin (2^D)→ABNBellLabel) → (ABNOut (2^D)→ℂ))
    (hu : ∀ Q,IsUnitVec (ψ Q))
    (hs : ∀ b Q,¬readoutBad hqD b mode Q → ∀ y,globalReadoutBit hqD b mode y≠0 → ψ Q y=0)
    (hp : 27*(D:ℝ)*δ^2≤1/144) :
    1-readoutErrorBound mode D L δ≤expVal (readoutHamiltonian hqD mode) (abnBellFamilyVec δ ψ) := by
  have he := readoutErrorAverage_expect_le hqD mode 0 δ ψ hu hs hp
  have hsum := congrArg (fun H => expVal H (abnBellFamilyVec δ ψ)) (readoutErrorAverage_reject hqD mode)
  rw [expVal_add] at hsum
  have hu' := isUnitVec_abnBellFamilyVec δ hu
  have h1 : expVal (1 : ABNMat (2^D) D) (abnBellFamilyVec δ ψ)=1 := by
    rw [show (1 : ABNMat (2^D) D)=Matrix.diagonal (fun _ => ((1:ℝ):ℂ)) from (Matrix.diagonal_one).symm,
      expVal_diagonal_eq]
    simpa [IsUnitVec] using hu'
  rw [h1] at hsum
  linarith

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
