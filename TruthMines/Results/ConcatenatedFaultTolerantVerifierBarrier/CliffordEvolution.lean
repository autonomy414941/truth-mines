module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CliffordIntertwining
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.DeformedKernelAndEnergy

/-! The exact accumulated Pauli and phase of every Bell trajectory on
the concrete concatenated Shor encoder, including its inactive padding. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

private def IsEncoderGate {n : ℕ} (g : ABNTwoQubitGate n) : Prop :=
  g.U = gateHadamardLeft ∨ g.U = gateCtrl1 pauliXMat ∨ g.U = 1

private theorem mkHadamardGateList_U {n : ℕ} (pairs : List (Fin n × Fin n))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (g : ABNTwoQubitGate n)
    (hg : g ∈ mkHadamardGateList pairs hne) : g.U = gateHadamardLeft := by
  induction pairs with
  | nil => simp [mkHadamardGateList] at hg
  | cons p ps ih =>
    simp only [mkHadamardGateList, List.mem_cons] at hg
    rcases hg with rfl | hh
    · rfl
    · exact ih _ hh

private theorem mkCtrlGateList_U {n : ℕ} (pairs : List (Fin n × Fin n))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (g : ABNTwoQubitGate n)
    (hg : g ∈ mkCtrlGateList pauliXMat pairs hne) : g.U = gateCtrl1 pauliXMat := by
  induction pairs with
  | nil => simp [mkCtrlGateList] at hg
  | cons p ps ih =>
    simp only [mkCtrlGateList, List.mem_cons] at hg
    rcases hg with rfl | hh
    · rfl
    · exact ih _ hh

private theorem encoder_pad_hadamard {n : ℕ} (pairs : List (Fin n × Fin n))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (g : ABNTwoQubitGate n)
    (hg : g ∈ padDisjointGates n (mkHadamardGateList pairs hne)) : IsEncoderGate g := by
  unfold padDisjointGates at hg
  rcases List.mem_append.1 hg with hh | hh
  · exact Or.inl (mkHadamardGateList_U pairs hne g hh)
  · exact Or.inr (Or.inr (pairIdleGates_U_eq_one _ _ g hh))

private theorem encoder_pad_cnot {n : ℕ} (pairs : List (Fin n × Fin n))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (g : ABNTwoQubitGate n)
    (hg : g ∈ padDisjointGates n (mkCtrlGateList pauliXMat pairs hne)) : IsEncoderGate g := by
  unfold padDisjointGates at hg
  rcases List.mem_append.1 hg with hh | hh
  · exact Or.inr (Or.inl (mkCtrlGateList_U pairs hne g hh))
  · exact Or.inr (Or.inr (pairIdleGates_U_eq_one _ _ g hh))

private theorem shorEncLevelLayer_clifford {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (sub : Fin 6) (g : ABNTwoQubitGate (ftConcatM L))
    (hg : g ∈ shorEncLevelLayer hlv sub) : IsEncoderGate g := by
  fin_cases sub <;> unfold shorEncLevelLayer at hg <;> dsimp at hg
  · exact encoder_pad_hadamard _ _ g hg
  · exact encoder_pad_cnot _ _ g hg
  · exact encoder_pad_cnot _ _ g hg
  · exact encoder_pad_hadamard _ _ g hg
  · exact encoder_pad_cnot _ _ g hg
  · exact encoder_pad_cnot _ _ g hg

private theorem localConcatLayerNat_prefix_clifford (inst : Bool) (L t : ℕ)
    (ht : t ≤ 6 * L + 1) (g : ABNTwoQubitGate (ftConcatM L))
    (hg : g ∈ localConcatLayerNat inst L t) : IsEncoderGate g := by
  unfold localConcatLayerNat at hg
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceDIte] at hg
    exact encoder_pad_hadamard _ _ g hg
  · simp only [h0, ↓reduceDIte] at hg
    by_cases he : t ≤ 6 * L
    · simp only [he, ↓reduceDIte] at hg
      exact shorEncLevelLayer_clifford _ _ g hg
    · have hm : t = 6 * L + 1 := by omega
      simp only [he, ↓reduceDIte] at hg
      simp only [hm, ↓reduceDIte] at hg
      exact Or.inr (Or.inr (dataDummyIdleLayer_U_eq_one L g hg))

theorem ftConcatVerifierLayersL_prefix_clifford {D L : ℕ}
    (hqD : ftConcatBlockExp L ≤ D) (inst : Bool) (ℓ : Fin D)
    (hℓ : ℓ.1 ≤ 6 * L + 1) (g : ABNTwoQubitGate (2 ^ D))
    (hg : g ∈ ftConcatVerifierLayersL inst D L ℓ) :
    g.U = gateHadamardLeft ∨ g.U = gateCtrl1 pauliXMat ∨ g.U = 1 := by
  unfold ftConcatVerifierLayersL at hg
  simp only [hqD, ↓reduceDIte] at hg
  obtain ⟨b,g₀,hg₀,rfl⟩ := (mem_tileConcatBlocks_iff hqD).1 hg
  exact localConcatLayerNat_prefix_clifford inst L ℓ.1 hℓ g₀ hg₀

/-- Pauli transport follows the actual matrix-product order of a layer. -/
def layerBellConj {n : ℕ} :
    List (ABNTwoQubitGate n) → (Fin n → ABNBellLabel) → (Fin n → ABNBellLabel)
  | [], Q => Q
  | g :: gs, Q => gateBellConj g (layerBellConj gs Q)

def layerBellPhase {n : ℕ} :
    List (ABNTwoQubitGate n) → (Fin n → ABNBellLabel) → ℂ
  | [], _ => 1
  | g :: gs, Q => layerBellPhase gs Q * gateBellPhase g (layerBellConj gs Q)

theorem layerBellPhase_norm {n : ℕ} (gs : List (ABNTwoQubitGate n))
    (Q : Fin n → ABNBellLabel) : ‖layerBellPhase gs Q‖ = 1 := by
  induction gs with
  | nil => simp [layerBellPhase]
  | cons g gs ih => simp [layerBellPhase, ih, gateBellPhase_norm]

theorem abnLayerUnitary_mul_bellPauli {n : ℕ} (gs : List (ABNTwoQubitGate n))
    (Q : Fin n → ABNBellLabel)
    (hg : ∀ g ∈ gs, g.U = gateHadamardLeft ∨ g.U = gateCtrl1 pauliXMat ∨ g.U = 1) :
    abnLayerUnitary gs * bellPauliStringOp Q =
      layerBellPhase gs Q •
        (bellPauliStringOp (layerBellConj gs Q) * abnLayerUnitary gs) := by
  induction gs with
  | nil => simp [abnLayerUnitary, layerBellPhase, layerBellConj]
  | cons g gs ih =>
    have hgu := hg g List.mem_cons_self
    have htail : ∀ k ∈ gs, k.U = gateHadamardLeft ∨ k.U = gateCtrl1 pauliXMat ∨ k.U = 1 :=
      fun k hk => hg k (List.mem_cons_of_mem g hk)
    change (abnGateUnitary g * abnLayerUnitary gs) * bellPauliStringOp Q =
      (layerBellPhase gs Q * gateBellPhase g (layerBellConj gs Q)) •
        (bellPauliStringOp (gateBellConj g (layerBellConj gs Q)) *
          (abnGateUnitary g * abnLayerUnitary gs))
    rw [Matrix.mul_assoc, ih htail, Matrix.mul_smul, ← Matrix.mul_assoc,
      abnGateUnitary_mul_bellPauli_of_clifford g (layerBellConj gs Q) hgu,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

/-- Accumulated Bell label after the prefix and its actual pre-gate faults. -/
def prefixBellError {n D : ℕ} (layers : Fin D → List (ABNTwoQubitGate n))
    (P : Fin D × Fin n → ABNBellLabel) :
    ∀ (s : ℕ), s ≤ D → Fin n → ABNBellLabel
  | 0, _ => fun _ => .bI
  | s+1, hs =>
    layerBellConj (layers ⟨s, hs⟩) (fun i =>
      bellProductLabel (P (⟨s, hs⟩, i)) (prefixBellError layers P s (Nat.le_of_succ_le hs) i))

/-- Corresponding exact (unit-modulus) phase. -/
def prefixBellPhase {n D : ℕ} (layers : Fin D → List (ABNTwoQubitGate n))
    (P : Fin D × Fin n → ABNBellLabel) : ∀ (s : ℕ), s ≤ D → ℂ
  | 0, _ => 1
  | s+1, hs =>
    let Q := prefixBellError layers P s (Nat.le_of_succ_le hs)
    prefixBellPhase layers P s (Nat.le_of_succ_le hs) *
      (∏ i, bellProductPhase (P (⟨s, hs⟩, i)) (Q i)) *
      layerBellPhase (layers ⟨s, hs⟩) (fun i => bellProductLabel (P (⟨s, hs⟩, i)) (Q i))

theorem prefixBellPhase_norm {n D : ℕ} (layers : Fin D → List (ABNTwoQubitGate n))
    (P : Fin D × Fin n → ABNBellLabel) :
    ∀ (s : ℕ) (hs : s ≤ D), ‖prefixBellPhase layers P s hs‖ = 1
  | 0, _ => by simp [prefixBellPhase]
  | s+1, hs => by
    unfold prefixBellPhase
    rw [norm_mul, norm_mul, prefixBellPhase_norm layers P s (Nat.le_of_succ_le hs),
      norm_prod, layerBellPhase_norm]
    simp [norm_bellProductPhase]

/-- Every noisy Clifford prefix is exactly a single Pauli applied to the
noiseless prefix, with the *same* error and phase for arbitrary input states. -/
theorem abnCustomPrefix_eq_bellError {n D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate n)) (P : Fin D × Fin n → ABNBellLabel)
    (s : ℕ) (hs : s ≤ D)
    (hg : ∀ ℓ : Fin D, ℓ.1 < s → ∀ g ∈ layers ℓ,
      g.U = gateHadamardLeft ∨ g.U = gateCtrl1 pauliXMat ∨ g.U = 1)
    (ξ : ABNOut n → ℂ) :
    abnCustomPrefix (fun ℓ => abnLayerUnitary (layers ℓ)) P s hs ξ =
      prefixBellPhase layers P s hs •
        (bellPauliStringOp (prefixBellError layers P s hs) *ᵥ abnCircuitRangeApply layers 0 s ξ) := by
  induction s with
  | zero =>
    simp [abnCustomPrefix, prefixBellPhase, prefixBellError, bellPauliStringOp_bI,
      abnCircuitRangeApply]
  | succ s ih =>
    let Q := prefixBellError layers P s (Nat.le_of_succ_le hs)
    let T := fun i : Fin n => P (⟨s, hs⟩, i)
    let L := layers ⟨s, hs⟩
    let R := fun i : Fin n => bellProductLabel (T i) (Q i)
    have hsub : ∀ ℓ : Fin D, ℓ.1 < s → ∀ g ∈ layers ℓ,
        g.U = gateHadamardLeft ∨ g.U = gateCtrl1 pauliXMat ∨ g.U = 1 :=
      fun ℓ hℓ => hg ℓ (Nat.lt_succ_of_lt hℓ)
    have hL : ∀ g ∈ L, g.U = gateHadamardLeft ∨ g.U = gateCtrl1 pauliXMat ∨ g.U = 1 :=
      hg ⟨s, hs⟩ (Nat.lt_succ_self _)
    have hih := ih (Nat.le_of_succ_le hs) hsub
    unfold abnCustomPrefix
    dsimp only
    rw [hih, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change prefixBellPhase layers P s (Nat.le_of_succ_le hs) •
      (abnLayerUnitary L *ᵥ (bellPauliStringOp T *ᵥ
        (bellPauliStringOp Q *ᵥ abnCircuitRangeApply layers 0 s ξ))) = _
    rw [Matrix.mulVec_mulVec (abnCircuitRangeApply layers 0 s ξ) (bellPauliStringOp T)
        (bellPauliStringOp Q), bellPauliStringOp_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, abnLayerUnitary_mul_bellPauli L R hL,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, smul_smul, smul_smul]
    simp [prefixBellPhase, prefixBellError, abnCircuitRangeApply, Nat.lt_of_succ_le hs,
      Q, T, L, R, mul_assoc]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
