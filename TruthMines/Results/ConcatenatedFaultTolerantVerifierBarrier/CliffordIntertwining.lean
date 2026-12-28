module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CliffordPrefix

/-! Exact two-wire-to-global Clifford propagation. The spectator space is the
native pair split of the ABN register, not a restricted subspace. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

private abbrev PairRest {n : ℕ} (j₁ j₂ : Fin n) :=
  {x : ABNOut n // zeroOnPair j₁ j₂ x = x}

private def bellRest {n : ℕ} (j₁ j₂ : Fin n) (Q : Fin n → ABNBellLabel) :
    Matrix (PairRest j₁ j₂) (PairRest j₁ j₂) ℂ :=
  Matrix.of fun x y => bellPauliOutsidePair j₁ j₂ Q x.1 y.1

private theorem setOnPair_outside_iff {n : ℕ} {j₁ j₂ : Fin n}
    (x y : PairRest j₁ j₂) (a b : Fin 2 × Fin 2) :
    (∀ w : Fin n, w ≠ j₁ → w ≠ j₂ →
      setOnPair j₁ j₂ x.1 a w = setOnPair j₁ j₂ y.1 b w) ↔ x = y := by
  constructor
  · intro h
    apply Subtype.ext
    funext w
    by_cases h₁ : w = j₁
    · subst w
      have hx := congrFun x.2 j₁
      have hy := congrFun y.2 j₁
      simp [zeroOnPair] at hx hy
      exact hx.symm.trans hy
    · by_cases h₂ : w = j₂
      · subst w
        have hx := congrFun x.2 j₂
        have hy := congrFun y.2 j₂
        simp [zeroOnPair] at hx hy
        exact hx.symm.trans hy
      · simpa [setOnPair, h₁, h₂] using h w h₁ h₂
  · rintro rfl w h₁ h₂
    simp [setOnPair, h₁, h₂]

private theorem split_abnGateUnitary {n : ℕ} (g : ABNTwoQubitGate n) :
    (abnGateUnitary g).submatrix (pairSplitEquiv g.hne).symm (pairSplitEquiv g.hne).symm =
      (1 : Matrix (PairRest g.j₁ g.j₂) (PairRest g.j₁ g.j₂) ℂ) ⊗ₖ g.U := by
  ext ⟨x,a⟩ ⟨y,b⟩
  change abnGateUnitary g (setOnPair g.j₁ g.j₂ x.1 a) (setOnPair g.j₁ g.j₂ y.1 b) =
    (1 : Matrix (PairRest g.j₁ g.j₂) (PairRest g.j₁ g.j₂) ℂ) x y * g.U a b
  unfold abnGateUnitary
  simp only [Matrix.of_apply]
  by_cases h : x = y
  · rw [ite_eq_left ((setOnPair_outside_iff x y a b).2 h)]
    simp [setOnPair, Ne.symm g.hne, Matrix.one_apply, h]
  · rw [ite_eq_right (fun hh => h ((setOnPair_outside_iff x y a b).1 hh))]
    simp [h]

private theorem split_bellPauli_update {n : ℕ} (g : ABNTwoQubitGate n)
    (Q : Fin n → ABNBellLabel) (p q : ABNBellLabel) :
    (bellPauliStringOp (Function.update (Function.update Q g.j₁ p) g.j₂ q)).submatrix
        (pairSplitEquiv g.hne).symm (pairSplitEquiv g.hne).symm =
      bellRest g.j₁ g.j₂ Q ⊗ₖ bellPairMat p q := by
  ext ⟨x,a⟩ ⟨y,b⟩
  change bellPauliStringOp (Function.update (Function.update Q g.j₁ p) g.j₂ q)
      (setOnPair g.j₁ g.j₂ x.1 a) (setOnPair g.j₁ g.j₂ y.1 b) =
    bellRest g.j₁ g.j₂ Q x y * (p.pauliMat a.1 b.1 * q.pauliMat a.2 b.2)
  rw [bellPauliStringOp_update_pair g.hne]
  simp [bellPauliOutsidePair, bellRest, setOnPair, Ne.symm g.hne,
    x.2, y.2, mul_assoc]

private theorem split_bellPauli {n : ℕ} (g : ABNTwoQubitGate n)
    (Q : Fin n → ABNBellLabel) :
    (bellPauliStringOp Q).submatrix (pairSplitEquiv g.hne).symm (pairSplitEquiv g.hne).symm =
      bellRest g.j₁ g.j₂ Q ⊗ₖ bellPairMat (Q g.j₁) (Q g.j₂) := by
  simpa using split_bellPauli_update g Q (Q g.j₁) (Q g.j₂)

/-- A genuine local two-site Pauli intertwining identity globalizes exactly;
the outside Pauli tensor is the same on both sides. -/
theorem abnGateUnitary_intertwine_bellPauli {n : ℕ} (g : ABNTwoQubitGate n)
    (Q : Fin n → ABNBellLabel) (p q : ABNBellLabel) (c : ℂ)
    (hU : g.U * bellPairMat (Q g.j₁) (Q g.j₂) = c • (bellPairMat p q * g.U)) :
    abnGateUnitary g * bellPauliStringOp Q =
      c • (bellPauliStringOp (Function.update (Function.update Q g.j₁ p) g.j₂ q) *
        abnGateUnitary g) := by
  let e := pairSplitEquiv g.hne
  have h :
      (abnGateUnitary g * bellPauliStringOp Q).submatrix e.symm e.symm =
        (c • (bellPauliStringOp (Function.update (Function.update Q g.j₁ p) g.j₂ q) *
          abnGateUnitary g)).submatrix e.symm e.symm := by
    dsimp only [e]
    change (abnGateUnitary g * bellPauliStringOp Q).submatrix
        (pairSplitEquiv g.hne).symm (pairSplitEquiv g.hne).symm =
      c • ((bellPauliStringOp (Function.update (Function.update Q g.j₁ p) g.j₂ q) *
        abnGateUnitary g).submatrix (pairSplitEquiv g.hne).symm (pairSplitEquiv g.hne).symm)
    rw [← Matrix.submatrix_mul_equiv (abnGateUnitary g) (bellPauliStringOp Q)
        (pairSplitEquiv g.hne).symm (pairSplitEquiv g.hne).symm (pairSplitEquiv g.hne).symm,
      ← Matrix.submatrix_mul_equiv
        (bellPauliStringOp (Function.update (Function.update Q g.j₁ p) g.j₂ q))
        (abnGateUnitary g)
        (pairSplitEquiv g.hne).symm (pairSplitEquiv g.hne).symm (pairSplitEquiv g.hne).symm,
      split_bellPauli_update, split_bellPauli]
    simp only [split_abnGateUnitary]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hU, Matrix.kronecker_smul]
  ext x y
  have hh := congrArg (fun M => M (e x) (e y)) h
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using hh

/-- The real Pauli label after the Hadamard or CNOT gate, retaining every
outside label. Identity gates leave it unchanged. -/
def gateBellConj {n : ℕ} (g : ABNTwoQubitGate n) (Q : Fin n → ABNBellLabel) :
    Fin n → ABNBellLabel :=
  if g.U = gateHadamardLeft then
    Function.update Q g.j₁ (bellHadamardLabel (Q g.j₁))
  else if g.U = gateCtrl1 pauliXMat then
    Function.update (Function.update Q g.j₁ (bellCnotControl (Q g.j₁) (Q g.j₂)))
      g.j₂ (bellCnotTarget (Q g.j₁) (Q g.j₂))
  else Q

def gateBellPhase {n : ℕ} (g : ABNTwoQubitGate n) (Q : Fin n → ABNBellLabel) : ℂ :=
  if g.U = gateHadamardLeft then bellHadamardPhase (Q g.j₁) else 1

theorem gateBellPhase_norm {n : ℕ} (g : ABNTwoQubitGate n)
    (Q : Fin n → ABNBellLabel) : ‖gateBellPhase g Q‖ = 1 := by
  unfold gateBellPhase
  split_ifs
  · exact norm_bellHadamardPhase _
  · simp

theorem abnGateUnitary_mul_bellPauli_of_clifford {n : ℕ} (g : ABNTwoQubitGate n)
    (Q : Fin n → ABNBellLabel)
    (hg : g.U = gateHadamardLeft ∨ g.U = gateCtrl1 pauliXMat ∨ g.U = 1) :
    abnGateUnitary g * bellPauliStringOp Q =
      gateBellPhase g Q • (bellPauliStringOp (gateBellConj g Q) * abnGateUnitary g) := by
  unfold gateBellConj gateBellPhase
  by_cases hH : g.U = gateHadamardLeft
  · simp only [hH, ↓reduceIte]
    have hh := abnGateUnitary_intertwine_bellPauli g Q
      (bellHadamardLabel (Q g.j₁)) (Q g.j₂) (bellHadamardPhase (Q g.j₁))
      (by rw [hH]; exact gateHadamardLeft_mul_bellPair _ _)
    have hu : Function.update
        (Function.update Q g.j₁ (bellHadamardLabel (Q g.j₁))) g.j₂ (Q g.j₂) =
      Function.update Q g.j₁ (bellHadamardLabel (Q g.j₁)) := by
      funext w
      by_cases hw : w = g.j₂
      · subst w; simp [Function.update_of_ne (Ne.symm g.hne)]
      · simp [Function.update_of_ne hw]
    rwa [hu] at hh
  · simp only [hH, ↓reduceIte]
    by_cases hC : g.U = gateCtrl1 pauliXMat
    · simp only [hC, ↓reduceIte]
      exact abnGateUnitary_intertwine_bellPauli g Q _ _ 1
        (by rw [hC, one_smul]; exact gateCnot_mul_bellPair _ _)
    · have hI : g.U = 1 := hg.resolve_left hH |>.resolve_left hC
      simp [hC, abnGateUnitary_eq_one_of_U_eq_one hI]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
