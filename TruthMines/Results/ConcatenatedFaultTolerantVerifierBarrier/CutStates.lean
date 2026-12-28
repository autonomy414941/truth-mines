module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.DeformedKernelAndEnergy
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatGlobalEvolution

/-! # The exact concatenated coset-cut PEPS and its input space

The noisy history changes only the identity memory layer into a diagonal
logical phase sign on the actual Shor data. It retains the same Bell weights.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Product of the coset signs across every *actual* encoded branch and block. -/
def ftConcatCutSign {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (x : ABNOut (2 ^ D)) : ℂ :=
  ∏ b : Fin (ftConcatR D L), ∏ br : Fin (3 ^ L),
    if concatShorSign L (fun i =>
      x (ftConcatDataWire hqD b (finProdFinEquiv (br, i)))) = 0 then 1 else -1

theorem norm_ftConcatCutSign {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (x : ABNOut (2 ^ D)) : ‖ftConcatCutSign hqD x‖ = 1 := by
  unfold ftConcatCutSign
  rw [norm_prod]
  refine Finset.prod_eq_one fun b _ => ?_
  rw [norm_prod]
  refine Finset.prod_eq_one fun br _ => ?_
  split_ifs <;> simp

/-- The same logical coset cut on only one genuine circuit block. -/
def ftConcatCutSignOne {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (x : ABNOut (2 ^ D)) : ℂ :=
  ∏ br : Fin (3 ^ L),
    if concatShorSign L (fun i =>
      x (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))) = 0 then 1 else -1

theorem norm_ftConcatCutSignOne {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (x : ABNOut (2 ^ D)) : ‖ftConcatCutSignOne hqD b x‖ = 1 := by
  unfold ftConcatCutSignOne
  rw [norm_prod]
  refine Finset.prod_eq_one fun br _=>?_
  split_ifs <;> simp

theorem ftConcatCutSign_eq_prod_one {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (x : ABNOut (2 ^ D)) : ftConcatCutSign hqD x = ∏ b, ftConcatCutSignOne hqD b x := rfl

/-- The diagonal logical cut on the actual global output register. -/
def ftConcatCutMat {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    Matrix (ABNOut (2 ^ D)) (ABNOut (2 ^ D)) ℂ :=
  Matrix.diagonal (ftConcatCutSign hqD)

theorem ftConcatCutMat_unitary {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    ftConcatCutMat hqD ∈ Matrix.unitaryGroup (ABNOut (2 ^ D)) ℂ := by
  unfold ftConcatCutMat
  apply Matrix.diagonal_mem_unitary.mpr
  apply Pi.mem_unitary_iff.mpr
  intro x
  rw [Unitary.mem_iff_self_mul_star, TruthMines.Core.complex_mul_star_eq_norm_sq, norm_ftConcatCutSign]
  norm_num

/-- Modify the identity memory layer by a diagonal unit-modulus function. -/
def ftConcatSignedLayers {D L : ℕ} (_hqD : ftConcatBlockExp L ≤ D)
    (s : ABNOut (2^D)→ℂ) (ℓ : Fin D) : Matrix (ABNOut (2^D)) (ABNOut (2^D)) ℂ :=
  if ℓ.1 = 6*L+1 then Matrix.diagonal s
  else abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ)

theorem ftConcatSignedLayers_unitary {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (s : ABNOut (2^D)→ℂ) (hs : ∀ x,‖s x‖=1) (ℓ:Fin D) :
    ftConcatSignedLayers hqD s ℓ ∈ Matrix.unitaryGroup (ABNOut (2^D)) ℂ := by
  unfold ftConcatSignedLayers
  split_ifs
  · apply Matrix.diagonal_mem_unitary.mpr
    apply Pi.mem_unitary_iff.mpr
    intro x
    rw [Unitary.mem_iff_self_mul_star,TruthMines.Core.complex_mul_star_eq_norm_sq,hs]
    norm_num
  · exact abnLayerUnitary_mem_unitaryGroup
      (isWirePartitionLayer_ftConcatVerifierLayersL false D L ℓ)

/-- The all-block cut remains the special case using the product sign. -/
def ftConcatCutLayers {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (ℓ : Fin D) : Matrix (ABNOut (2^D)) (ABNOut (2^D)) ℂ :=
  ftConcatSignedLayers hqD (ftConcatCutSign hqD) ℓ

theorem ftConcatCutLayers_unitary {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (ℓ:Fin D) :
    ftConcatCutLayers hqD ℓ ∈ Matrix.unitaryGroup (ABNOut (2^D)) ℂ :=
  ftConcatSignedLayers_unitary hqD _ (norm_ftConcatCutSign hqD) ℓ

theorem isUnitVec_abnBasisKet {n : ℕ} (x : ABNOut n) :
    IsUnitVec (abnBasisKet x) := by
  unfold IsUnitVec
  rw [Finset.sum_eq_single x]
  · simp [abnBasisKet]
  · intro y _ h
    simp [abnBasisKet, h]
  · simp

theorem dotProduct_abnBasisKet_of_ne {n : ℕ} {x y : ABNOut n} (h : x ≠ y) :
    star (abnBasisKet x) ⬝ᵥ abnBasisKet y = 0 := by
  unfold dotProduct
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z = x
  · subst z; simp [Pi.star_apply, abnBasisKet, h]
  · simp [Pi.star_apply, abnBasisKet, hz]

/-- The signed history uses no changed initial witness or Bell distribution. -/
def ftConcatSignedPsi {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (s : ABNOut (2^D)→ℂ) (δ : ℝ) : ABNVec (2^D) D :=
  abnCustomPEPSVec (ftConcatSignedLayers hqD s) δ (abnBasisKet 0)

theorem isUnitVec_ftConcatSignedPsi {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (s : ABNOut (2^D)→ℂ) (hs : ∀ x,‖s x‖=1) (δ:ℝ) :
    IsUnitVec (ftConcatSignedPsi hqD s δ) := by
  unfold ftConcatSignedPsi abnCustomPEPSVec
  apply isUnitVec_abnBellFamilyVec
  intro P
  exact isUnitVec_abnCustomPrefix (ftConcatSignedLayers_unitary hqD s hs) P D (le_refl D)
    (isUnitVec_abnBasisKet 0)

def ftConcatPsiNo {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (δ : ℝ) :
    ABNVec (2 ^ D) D :=
  ftConcatSignedPsi hqD (ftConcatCutSign hqD) δ

theorem isUnitVec_ftConcatPsiNo {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (δ : ℝ) :
    IsUnitVec (ftConcatPsiNo hqD δ) :=
  isUnitVec_ftConcatSignedPsi hqD _ (norm_ftConcatCutSign hqD) δ

theorem expVal_ftConcatPsiNo_region {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (δ : ℝ) (A : Finset (Fin D × Fin (2 ^ D))) (P : A → ABNBellLabel) :
    expVal (abnRegionBellProj A P) (ftConcatPsiNo hqD δ) =
      (δ ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
        (1 + 3 * δ ^ 2) ^ A.card := by
  unfold ftConcatPsiNo ftConcatSignedPsi abnCustomPEPSVec
  apply expVal_abnRegionBellProj_abnBellFamilyVec
  intro Q
  exact isUnitVec_abnCustomPrefix (ftConcatCutLayers_unitary hqD) Q D (le_refl D)
    (isUnitVec_abnBasisKet 0)

/-- Global computational-basis initialized state `|0^a⟩ ⊗ |witBasis⟩`. -/
def globalInitBasisBits {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (witBasis : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))) : ABNOut (2 ^ D) :=
  (ftConcatOutEquiv hqD).symm fun b =>
    mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) (witBasis b)

theorem ftConcatSlice_globalInitBasisBits {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (witBasis : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L)))
    (b : Fin (ftConcatR D L)) :
    ftConcatSlice hqD (globalInitBasisBits hqD witBasis) b =
      mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) (witBasis b) := by
  change (ftConcatOutEquiv hqD (globalInitBasisBits hqD witBasis)) b = _
  exact congrFun ((ftConcatOutEquiv hqD).apply_symm_apply _) b

theorem globalInitBasisBits_wit {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (w : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L)))
    (b : Fin (ftConcatR D L)) (i : Fin (ftConcatCodeLen L)) :
    globalInitBasisBits hqD w (ftConcatWitWire hqD b i) = w b i := by
  have hs := congrFun (ftConcatSlice_globalInitBasisBits hqD w b) (localConcatWitIdx L i)
  dsimp [ftConcatSlice, ftConcatWitWire] at hs ⊢
  rw [hs, mkStrideDataWitBits_wit]

theorem globalInitBasisBits_injective {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    Function.Injective (globalInitBasisBits hqD) := by
  intro u v h
  funext b i
  have hh := congrFun h (ftConcatWitWire hqD b i)
  simpa only [globalInitBasisBits_wit] using hh

theorem globalInitBasisBits_anc {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (w : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L)))
    (j : Fin (2 ^ D)) (hj : j.1 < ftConcatAncCount D L) : globalInitBasisBits hqD w j = 0 := by
  let p := (ftConcatBlockEquiv hqD).symm j
  have he : j = ftConcatBlockWire hqD p.1 p.2 :=
    ((ftConcatBlockEquiv hqD).apply_symm_apply j).symm
  rw [he] at hj ⊢
  have hp : p.2.1 < ftConcatAncPerBlock L := by
    by_contra hnot
    unfold ftConcatBlockWire at hj
    simp only [hnot, ↓reduceDIte] at hj
    omega
  have hs := congrFun (ftConcatSlice_globalInitBasisBits hqD w p.1) p.2
  dsimp [ftConcatSlice] at hs
  rw [hs]
  unfold mkStrideDataWitBits
  by_cases hd : p.2.1 < 3 ^ L * 9 ^ L
  · simp only [hd, ↓reduceDIte]; split_ifs <;> rfl
  · simp [hd, Nat.not_le.2 hp]

theorem globalInitBasisBits_initValid {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (w : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))) :
    ABNInitValid (ftConcatAncCount D L) (abnBasisKet (globalInitBasisBits hqD w)) := by
  intro x hx
  rcases hx with ⟨j, hj, hne⟩
  have h : x ≠ globalInitBasisBits hqD w := by
    intro he; apply hne; rw [he, globalInitBasisBits_anc hqD w j hj]
  simp [abnBasisKet, h]

/-- All computational-basis witnesses give actual NO ground vectors. -/
def ftConcatNoBasisPEPS {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (δ : ℝ)
    (w : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))) :
    ABNVec (2 ^ D) D :=
  abnPEPSVec (ftConcatVerifierLayersL false D L) δ (abnBasisKet (globalInitBasisBits hqD w))

theorem isUnitVec_ftConcatNoBasisPEPS {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (δ : ℝ)
    (w : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))) :
    IsUnitVec (ftConcatNoBasisPEPS hqD δ w) :=
  isUnitVec_abnPEPSVec (isWirePartitionLayer_ftConcatVerifierLayersL false D L) δ
    (isUnitVec_abnBasisKet _)

theorem expVal_ftConcatNoBasisPEPS_zero {D L : ℕ} (hD : 0 < D) (hqD : ftConcatBlockExp L ≤ D)
    {δ : ℝ} (hδ : 0 < δ)
    (w : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))) :
    expVal (abnHParent hD (ftConcatAncCount D L) (ftConcatVerifierLayersL false D L) δ)
      (ftConcatNoBasisPEPS hqD δ w) = 0 :=
  expVal_abnHParent_abnPEPSVec_eq_zero hD (ftConcatAncCount D L)
    (isWirePartitionLayer_ftConcatVerifierLayersL false D L) hδ
    (globalInitBasisBits_initValid hqD w)

theorem ftConcatNoBasisPEPS_orthogonal {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (δ : ℝ)
    {w v : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))} (h : w ≠ v) :
    star (ftConcatNoBasisPEPS hqD δ w) ⬝ᵥ ftConcatNoBasisPEPS hqD δ v = 0 := by
  unfold ftConcatNoBasisPEPS
  rw [dotProduct_abnPEPSVec (isWirePartitionLayer_ftConcatVerifierLayersL false D L)]
  exact dotProduct_abnBasisKet_of_ne ((globalInitBasisBits_injective hqD).ne h)

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
