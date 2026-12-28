module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CutCoset

/-! Full-kernel orthogonality: every fixed Bell path gives the same
unitary evolution of otherwise orthogonal initial states, up to a scalar
coset sign at the cut. No restriction on the witness or fault pattern. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Actual initial basis with an independently chosen logical root bit in each block. -/
def ftConcatPhaseInputBitsBy {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (z : Fin (ftConcatR D L)→Fin 2) : ABNOut (2^D) :=
  (ftConcatOutEquiv hqD).symm fun b =>
    mkStrideDataWitBits (Nat.zero_add L) (fun _ _=>z b) 0

def ftConcatPhaseInputBits {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (z:Fin 2) :
    ABNOut (2^D) :=
  ftConcatPhaseInputBitsBy hqD (fun _=>z)

theorem ftConcatSlice_phaseInputBitsBy {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (z:Fin (ftConcatR D L)→Fin 2) (b:Fin (ftConcatR D L)) :
    ftConcatSlice hqD (ftConcatPhaseInputBitsBy hqD z) b =
      mkStrideDataWitBits (Nat.zero_add L) (fun _ _=>z b) 0 := by
  change (ftConcatOutEquiv hqD (ftConcatPhaseInputBitsBy hqD z)) b = _
  exact congrFun ((ftConcatOutEquiv hqD).apply_symm_apply _) b

theorem ftConcatSlice_phaseInputBits {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (z:Fin 2) (b:Fin (ftConcatR D L)) :
    ftConcatSlice hqD (ftConcatPhaseInputBits hqD z) b =
      mkStrideDataWitBits (Nat.zero_add L) (fun _ _=>z) 0 :=
  ftConcatSlice_phaseInputBitsBy hqD (fun _=>z) b

theorem ftConcatPhaseInputBits_zero {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    ftConcatPhaseInputBits hqD 0 = 0 := by
  apply (ftConcatOutEquiv hqD).injective
  funext b j
  change ftConcatSlice hqD (ftConcatPhaseInputBits hqD 0) b j = 0
  rw [ftConcatSlice_phaseInputBits]
  unfold mkStrideDataWitBits
  split_ifs <;> rfl

private theorem localConcat_prefix_basis_phase {D L : ℕ} (inst : Bool) (hMem : 6 * L + 1 < D)
    (z : Fin 2) :
    abnCircuitRangeApply (localConcatLayersFin inst D L) 0 (6 * L + 1)
        (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => z) 0)) =
      localStridePhaseState (Nat.add_zero L) z 0 := by
  have hp : abnLayerUnitary (branchRootHadamardLayer L) *ᵥ
      abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => z) 0) =
      localStridePhaseState (Nat.zero_add L) z 0 := by
    rw [← prodQubitVec_mkRootProdVec_qubitKet L (fun _ => z) 0,
      abnLayerUnitary_branchRootHadamardLayer_mulVec]
    simp_rw [hadamard1Q_mulVec_qubitKet]
    exact prodQubitVec_mkRootProdVec_pmQubit L z 0
  have hsplit : 6 * L + 1 = 1 + 6 * L := by omega
  rw [hsplit, abnCircuitRangeApply_add]
  have h0lt : 0 < D := by omega
  rw [abnCircuitRangeApply_one _ h0lt]
  have hlay0 : localConcatLayersFin inst D L ⟨0, h0lt⟩ = branchRootHadamardLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat; simp
  rw [hlay0, hp, localConcat_enc_levels (D := D) inst hMem.le z 0 L (le_refl L)]
  exact localStridePhaseState_congr _ (Nat.add_zero L) rfl z 0

theorem abnCircuitRangeApply_phaseInputBitsBy {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1 < D) (inst : Bool) (z : Fin (ftConcatR D L)→Fin 2) :
    abnCircuitRangeApply (ftConcatVerifierLayersL inst D L) 0 (6*L+1)
      (abnBasisKet (ftConcatPhaseInputBitsBy hqD z)) = ftConcatEncodedPhaseBy hqD z := by
  rw [abnBasisKet_eq_prod_ftConcatSlice hqD]
  simp_rw [ftConcatSlice_phaseInputBitsBy]
  unfold ftConcatEncodedPhaseBy
  rw [embedBlockDataWitnessState_eq_blockProd]
  have hft : ftConcatVerifierLayersL inst D L =
      fun ℓ => tileConcatBlocks hqD (fun _ => localConcatLayersFin inst D L ℓ) := by
    funext ℓ; unfold ftConcatVerifierLayersL localConcatLayersFin; simp [hqD]
  rw [hft, abnCircuitRangeApply_tileConcatBlocks_prod]
  funext x
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [localConcat_prefix_basis_phase inst hMem (z b)]
  exact congrFun (localDataWitVec_macroShorPhase_eq_localStridePhaseState L (z b) 0).symm _

theorem abnCircuitRangeApply_phaseInputBits {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1 < D) (inst : Bool) (z:Fin 2) :
    abnCircuitRangeApply (ftConcatVerifierLayersL inst D L) 0 (6*L+1)
      (abnBasisKet (ftConcatPhaseInputBits hqD z)) = ftConcatEncodedPhase hqD z :=
  abnCircuitRangeApply_phaseInputBitsBy hqD hMem inst (fun _=>z)

theorem ftConcatPhaseInputBitsBy_has_ancilla {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (z:Fin (ftConcatR D L)→Fin 2) (hz:∃ b,z b=1) :
    ∃ j:Fin (2^D),j.1<ftConcatAncCount D L ∧ ftConcatPhaseInputBitsBy hqD z j≠0 := by
  obtain ⟨b,hb⟩ := hz
  let br : Fin (3^L) := ⟨0,by positivity⟩
  let j := ftConcatBlockWire hqD b (localBranchRootIdx L br)
  have hj : j.1 < ftConcatAncCount D L := by
    exact ftConcatDataWire_lt_anc hqD b (finProdFinEquiv (br,⟨0,by positivity⟩))
  have hS := congrFun (ftConcatSlice_phaseInputBitsBy hqD z b) (localBranchRootIdx L br)
  change ftConcatPhaseInputBitsBy hqD z j =
    mkStrideDataWitBits (Nat.zero_add L) (fun _ _=>z b) 0 (localBranchRootIdx L br) at hS
  rw [mkStrideDataWitBits_zero_root,hb] at hS
  exact ⟨j,hj,by rw [hS];decide⟩

theorem ftConcatPhaseInputBits_one_has_ancilla {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    ∃ j:Fin (2^D),j.1<ftConcatAncCount D L ∧ ftConcatPhaseInputBits hqD 1 j≠0 :=
  ftConcatPhaseInputBitsBy_has_ancilla hqD (fun _=>1)
    ⟨⟨0,by unfold ftConcatR;positivity⟩,rfl⟩

theorem dotProduct_phaseInputBitsBy_of_initValid {D L : ℕ}
    (hqD : ftConcatBlockExp L ≤ D) (z:Fin (ftConcatR D L)→Fin 2) (hz:∃ b,z b=1)
    {ξ : ABNOut (2^D)→ℂ} (hξ:ABNInitValid (ftConcatAncCount D L) ξ) :
    star ξ ⬝ᵥ abnBasisKet (ftConcatPhaseInputBitsBy hqD z)=0 := by
  have hzero := hξ _ (ftConcatPhaseInputBitsBy_has_ancilla hqD z hz)
  unfold dotProduct
  refine Finset.sum_eq_zero fun x _=>?_
  by_cases h:x=ftConcatPhaseInputBitsBy hqD z
  · subst x;simp [Pi.star_apply,abnBasisKet,hzero]
  · simp [abnBasisKet,h]

theorem dotProduct_phaseInputBits_one_of_initValid {D L : ℕ}
    (hqD : ftConcatBlockExp L ≤ D) {ξ : ABNOut (2^D)→ℂ}
    (hξ:ABNInitValid (ftConcatAncCount D L) ξ) :
    star ξ ⬝ᵥ abnBasisKet (ftConcatPhaseInputBits hqD 1)=0 :=
  dotProduct_phaseInputBitsBy_of_initValid hqD (fun _=>1)
    ⟨⟨0,by unfold ftConcatR;positivity⟩,rfl⟩ hξ

private theorem dotProduct_unitary_mulVec {n : ℕ} {M : Matrix (ABNOut n) (ABNOut n) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (ABNOut n) ℂ) (u v : ABNOut n → ℂ) :
    star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = star u ⬝ᵥ v := by
  have hu : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]

private theorem dotProduct_rangeApply {n D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate n))
    (hp : ∀ ℓ, IsWirePartitionLayer (layers ℓ)) (u v : ABNOut n → ℂ) (s : ℕ) :
    star (abnCircuitRangeApply layers 0 s u) ⬝ᵥ abnCircuitRangeApply layers 0 s v =
      star u ⬝ᵥ v := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold abnCircuitRangeApply
    by_cases hs : 0+s < D
    · simp only [hs, ↓reduceDIte]
      rw [dotProduct_unitary_mulVec (abnLayerUnitary_mem_unitaryGroup (hp _)), ih]
    · have hs' : ¬s < D := by omega
      simp only [Nat.zero_add, hs', ↓reduceDIte]
      exact ih

theorem dotProduct_ideal_prefix_encodedBy {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem:6*L+1<D) (z:Fin (ftConcatR D L)→Fin 2) (hz:∃ b,z b=1)
    {ξ:ABNOut (2^D)→ℂ} (hξ:ABNInitValid (ftConcatAncCount D L) ξ) :
    star (abnCircuitRangeApply (ftConcatVerifierLayersL false D L) 0 (6*L+1) ξ) ⬝ᵥ
      ftConcatEncodedPhaseBy hqD z=0 := by
  rw [←abnCircuitRangeApply_phaseInputBitsBy hqD hMem false z,
    dotProduct_rangeApply _ (isWirePartitionLayer_ftConcatVerifierLayersL false D L)]
  exact dotProduct_phaseInputBitsBy_of_initValid hqD z hz hξ

theorem dotProduct_ideal_prefix_encoded_one {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem:6*L+1<D) {ξ:ABNOut (2^D)→ℂ} (hξ:ABNInitValid (ftConcatAncCount D L) ξ):
    star (abnCircuitRangeApply (ftConcatVerifierLayersL false D L) 0 (6*L+1) ξ) ⬝ᵥ
      ftConcatEncodedPhase hqD 1=0 :=
  dotProduct_ideal_prefix_encodedBy hqD hMem (fun _=>1)
    ⟨⟨0,by unfold ftConcatR;positivity⟩,rfl⟩ hξ

theorem abnCustomPrefix_congr {n D : ℕ} {W V : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ}
    (P : Fin D × Fin n → ABNBellLabel) (t : ℕ) (ht : t ≤ D) (v : ABNOut n → ℂ)
    (h : ∀ i : Fin D, i.1 < t → W i = V i) :
    abnCustomPrefix W P t ht v = abnCustomPrefix V P t ht v := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [abnCustomPrefix, h ⟨t,ht⟩ (Nat.lt_succ_self t),
        ih (Nat.le_of_succ_le ht) (fun i hi => h i (by omega))]

private theorem dotProduct_abnCustomPrefix_common_suffix {n D : ℕ}
    {W V : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ}
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (ABNOut n) ℂ)
    (P : Fin D × Fin n → ABNBellLabel) (u v : ABNOut n → ℂ)
    (s t : ℕ) (hs : s ≤ t) (ht : t ≤ D) (h : ∀ i : Fin D, s ≤ i.1 → i.1 < t → W i = V i) :
    star (abnCustomPrefix W P t ht u) ⬝ᵥ abnCustomPrefix V P t ht v =
      star (abnCustomPrefix W P s (hs.trans ht) u) ⬝ᵥ abnCustomPrefix V P s (hs.trans ht) v := by
  induction t with
  | zero =>
      have hz : s = 0 := by omega
      subst s
      rfl
  | succ t ih =>
      by_cases hst : s ≤ t
      · simp only [abnCustomPrefix]
        rw [← h ⟨t,ht⟩ hst (Nat.lt_succ_self t),
          dotProduct_unitary_mulVec (hW ⟨t,ht⟩), dotProduct_unitary_mulVec (bellPauliStringOp_mem_unitaryGroup _)]
        exact ih hst (Nat.le_of_succ_le ht) (fun i hi hi' => h i hi (by omega))
      · have : s = t + 1 := by omega
        subst s
        rfl

private theorem abnLayerUnitary_one_of_all {n : ℕ} (gs : List (ABNTwoQubitGate n))
    (h : ∀ g ∈ gs, g.U = 1) : abnLayerUnitary gs = 1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change abnGateUnitary g * abnLayerUnitary gs = 1
    rw [abnGateUnitary_eq_one_of_U_eq_one (h g List.mem_cons_self),
      ih (fun g₀ hg => h g₀ (List.mem_cons_of_mem g hg)), mul_one]

theorem memLayer_unitary_eq_one {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1 < D) :
    abnLayerUnitary (ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩) = 1 :=
  abnLayerUnitary_one_of_all _ (ftConcatVerifierLayersL_idle_mem hqD hMem)

theorem ideal_prefix_mem_identity {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1 < D) (ξ : ABNOut (2^D) → ℂ) :
    abnCircuitRangeApply (ftConcatVerifierLayersL false D L) 0 (6*L+2) ξ =
      abnCircuitRangeApply (ftConcatVerifierLayersL false D L) 0 (6*L+1) ξ := by
  rw [show 6*L+2 = (6*L+1)+1 by omega, abnCircuitRangeApply_add,
    abnCircuitRangeApply_one _ (show 0+(6*L+1) < D by omega)]
  simp only [Nat.zero_add]
  rw [memLayer_unitary_eq_one hqD hMem, Matrix.one_mulVec]

theorem signed_prefix_mem {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1 < D) (s:ABNOut (2^D)→ℂ) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (ξ : ABNOut (2^D) → ℂ) :
    abnCustomPrefix (ftConcatSignedLayers hqD s) P (6*L+2) (by omega) ξ =
      Matrix.diagonal s *ᵥ abnCustomPrefix (fun ℓ =>
        abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ)) P (6*L+2) (by omega) ξ := by
  change abnCustomPrefix (ftConcatSignedLayers hqD s) P ((6*L+1)+1) (by omega) ξ = _
  unfold abnCustomPrefix
  dsimp only
  rw [abnCustomPrefix_congr (W:=ftConcatSignedLayers hqD s)
    (V:=fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ)) P (6*L+1) (by omega) ξ (fun i hi => by
    unfold ftConcatSignedLayers; simp [show i.1 ≠ 6*L+1 by omega]),
    memLayer_unitary_eq_one hqD hMem, Matrix.one_mulVec]
  simp [ftConcatSignedLayers]

theorem cut_prefix_mem {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem:6*L+1<D) (P:Fin D × Fin (2^D)→ABNBellLabel) (ξ:ABNOut (2^D)→ℂ) :
    abnCustomPrefix (ftConcatCutLayers hqD) P (6*L+2) (by omega) ξ =
      ftConcatCutMat hqD *ᵥ abnCustomPrefix (fun ℓ=>
        abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ)) P (6*L+2) (by omega) ξ :=
  signed_prefix_mem hqD hMem (ftConcatCutSign hqD) P ξ

/-- Pointwise exact orthogonality at the cut for every fixed Bell path. -/
theorem dotProduct_signed_mem_zero {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1 < D) (s:ABNOut (2^D)→ℂ)
    (z:Fin (ftConcatR D L)→Fin 2) (hz:∃ b,z b=1)
    (hs:∀ x e,s (x+e)*ftConcatEncodedPhase hqD 0 x =
      s e*ftConcatEncodedPhaseBy hqD z x) (P : Fin D × Fin (2^D) → ABNBellLabel)
    {ξ : ABNOut (2^D) → ℂ} (hξ : ABNInitValid (ftConcatAncCount D L) ξ) :
    star (abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ))
      P (6*L+2) (by omega) ξ) ⬝ᵥ
      abnCustomPrefix (ftConcatSignedLayers hqD s) P (6*L+2) (by omega) (abnBasisKet 0) = 0 := by
  let layers := ftConcatVerifierLayersL false D L
  let Q := prefixBellError layers P (6*L+2) (by omega)
  let c := prefixBellPhase layers P (6*L+2) (by omega)
  have hcl : ∀ ℓ : Fin D, ℓ.1 < 6*L+2 → ∀ g ∈ layers ℓ,
      g.U = gateHadamardLeft ∨ g.U = gateCtrl1 pauliXMat ∨ g.U = 1 :=
    fun ℓ hℓ => ftConcatVerifierLayersL_prefix_clifford hqD false ℓ (by omega)
  have hp (v : ABNOut (2^D) → ℂ) :
      abnCustomPrefix (fun ℓ => abnLayerUnitary (layers ℓ)) P (6*L+2) (by omega) v =
        c • (bellPauliStringOp Q *ᵥ abnCircuitRangeApply layers 0 (6*L+2) v) :=
    abnCustomPrefix_eq_bellError layers P (6*L+2) (by omega) hcl v
  have henc : abnCircuitRangeApply layers 0 (6*L+1) (abnBasisKet 0) = ftConcatEncodedPhase hqD 0 := by
    simpa only [ftConcatPhaseInputBits_zero] using abnCircuitRangeApply_phaseInputBits hqD hMem false 0
  have hm (v : ABNOut (2^D) → ℂ) :
      abnCircuitRangeApply layers 0 (6*L+2) v = abnCircuitRangeApply layers 0 (6*L+1) v :=
    ideal_prefix_mem_identity hqD hMem v
  rw [signed_prefix_mem hqD hMem s P, hp ξ, hp (abnBasisKet 0), hm ξ, hm (abnBasisKet 0), henc,
    Matrix.mulVec_smul, signedMat_bellEncodedPhase hqD s z hs]
  rw [star_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_unitary_mulVec (bellPauliStringOp_mem_unitaryGroup Q),
    dotProduct_ideal_prefix_encodedBy hqD hMem z hz hξ]
  simp

theorem dotProduct_cut_mem_zero {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem:6*L+1<D) (P:Fin D×Fin (2^D)→ABNBellLabel)
    {ξ:ABNOut (2^D)→ℂ} (hξ:ABNInitValid (ftConcatAncCount D L) ξ) :
    star (abnCustomPrefix (fun ℓ=>abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ))
      P (6*L+2) (by omega) ξ) ⬝ᵥ
      abnCustomPrefix (ftConcatCutLayers hqD) P (6*L+2) (by omega) (abnBasisKet 0)=0 :=
  dotProduct_signed_mem_zero hqD hMem (ftConcatCutSign hqD) (fun _=>1)
    ⟨⟨0,by unfold ftConcatR;positivity⟩,rfl⟩ (ftConcatCutSign_displaced_phase hqD) P hξ

/-- Exact zero inner product with every state in the actual NO parent
kernel, including entangled, arbitrary populated witnesses. -/
theorem ftConcatSignedPsi_orthogonal {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1 < D) (hD : 0 < D) (s:ABNOut (2^D)→ℂ)
    (z:Fin (ftConcatR D L)→Fin 2) (hz:∃ b,z b=1)
    (hs:∀ x e,s (x+e)*ftConcatEncodedPhase hqD 0 x =
      s e*ftConcatEncodedPhaseBy hqD z x) {δ : ℝ} (hδ : 0 < δ)
    {Φ : ABNVec (2^D) D}
    (hΦ : expVal (abnHParent hD (ftConcatAncCount D L) (ftConcatVerifierLayersL false D L) δ) Φ = 0) :
    star Φ ⬝ᵥ ftConcatSignedPsi hqD s δ = 0 := by
  obtain ⟨ξ,hξ,rfl⟩ := exists_initValid_of_expVal_abnHParent_eq_zero hD _
    (isWirePartitionLayer_ftConcatVerifierLayersL false D L) hδ hΦ
  unfold abnPEPSVec ftConcatSignedPsi abnCustomPEPSVec
  rw [dotProduct_abnBellFamilyVec]
  refine Finset.sum_eq_zero fun P _ => ?_
  rw [dotProduct_abnCustomPrefix_common_suffix
    (fun ℓ => abnLayerUnitary_mem_unitaryGroup
      (isWirePartitionLayer_ftConcatVerifierLayersL false D L ℓ))
    P ξ (abnBasisKet 0) (6*L+2) D (by omega) (le_refl _) (fun i hi _ => by
      unfold ftConcatSignedLayers; simp [show i.1 ≠ 6*L+1 by omega]),
    dotProduct_signed_mem_zero hqD hMem s z hz hs P hξ, mul_zero]

/-- The original global sign is a specialization of the selected-phase argument. -/
theorem ftConcatPsiNo_orthogonal {D L : ℕ} (hqD:ftConcatBlockExp L≤D)
    (hMem:6*L+1<D) (hD:0<D) {δ:ℝ} (hδ:0<δ)
    {Φ:ABNVec (2^D) D}
    (hΦ:expVal (abnHParent hD (ftConcatAncCount D L) (ftConcatVerifierLayersL false D L) δ) Φ=0):
    star Φ ⬝ᵥ ftConcatPsiNo hqD δ=0 :=
  ftConcatSignedPsi_orthogonal hqD hMem hD (ftConcatCutSign hqD) (fun _=>1)
    ⟨⟨0,by unfold ftConcatR;positivity⟩,rfl⟩ (ftConcatCutSign_displaced_phase hqD) hδ hΦ

/-- One active block gives full-kernel orthogonality, even if the
other blocks have arbitrary entangled witness states. -/
theorem ftConcatSignedPsi_one_orthogonal {D L : ℕ} (hqD:ftConcatBlockExp L≤D)
    (b₀:Fin (ftConcatR D L)) (hMem:6*L+1<D) (hD:0<D) {δ:ℝ} (hδ:0<δ)
    {Φ:ABNVec (2^D) D}
    (hΦ:expVal (abnHParent hD (ftConcatAncCount D L) (ftConcatVerifierLayersL false D L) δ) Φ=0):
    star Φ ⬝ᵥ ftConcatSignedPsi hqD (ftConcatCutSignOne hqD b₀) δ=0 :=
  ftConcatSignedPsi_orthogonal hqD hMem hD (ftConcatCutSignOne hqD b₀)
    (fun b=>if b=b₀ then 1 else 0) ⟨b₀,by simp⟩
    (ftConcatCutSignOne_displaced_phase hqD b₀) hδ hΦ


end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
