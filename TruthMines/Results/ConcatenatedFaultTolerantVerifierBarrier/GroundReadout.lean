module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ReadoutExpectation
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.UniformCutEnergy

/-! The actual two populated-magic YES states are orthogonal
frustration-free states. The output bounds apply to them, to every
normalized NO ground state, and to the normalized cut state. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Classical

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core

theorem unitVec_iff_dot_self {ι : Type} [Fintype ι] (v : ι→ℂ) :
    IsUnitVec v ↔ star v⬝ᵥv=1 := by
  unfold IsUnitVec dotProduct
  simp only [Pi.star_apply,complex_star_mul_eq_norm_sq,←Complex.ofReal_sum]
  exact ⟨fun h => by rw [h]; norm_num,fun h => by exact_mod_cast h⟩

theorem blockProd_dot {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (φ ψ : Fin (ftConcatR D L)→(ABNOut (ftConcatM L)→ℂ)) :
    star (fun x => ∏ b,φ b (ftConcatSlice hqD x b)) ⬝ᵥ
      (fun x => ∏ b,ψ b (ftConcatSlice hqD x b)) =
        ∏ b,star (φ b) ⬝ᵥ ψ b := by
  unfold dotProduct
  simp only [Pi.star_apply,star_prod,←Finset.prod_mul_distrib]
  rw [←Equiv.sum_comp (ftConcatOutEquiv hqD).symm]
  have he (x : Fin (ftConcatR D L)→ABNOut (ftConcatM L)) (b : Fin (ftConcatR D L)) :
      ftConcatSlice hqD ((ftConcatOutEquiv hqD).symm x) b=x b :=
    congrFun ((ftConcatOutEquiv hqD).apply_symm_apply x) b
  simp_rw [he]
  rw [Fintype.prod_sum]

theorem prodQubitVec_dot {n : ℕ} (φ ψ : Fin n→(Fin 2→ℂ)) :
    star (prodQubitVec φ) ⬝ᵥ prodQubitVec ψ =
      ∏ w,star (φ w) ⬝ᵥ ψ w := by
  unfold prodQubitVec dotProduct
  simp only [Pi.star_apply,star_prod,←Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem localMagicState_prod (L : ℕ) (s : Fin 2) :
    localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L s) =
      prodQubitVec (mkCodeMagicProdVec L 0 (fun _ => magicEigenVec s)) := by
  have he := localDataWitVec_prod_eq_sum_mkCodeMagicProdVec L (abnBasisKet 0) (fun _ => magicEigenVec s)
  change localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L s)=_ at he
  rw [he,Finset.sum_eq_single 0]
  · simp [abnBasisKet]
  · intro c _ hc
    simp [abnBasisKet,hc]
  · simp

private theorem unit_qubit_zero : IsUnitVec (qubitKet (0:Fin 2)) := by
  simp [IsUnitVec,qubitKet,Fin.sum_univ_two]

theorem localMagicState_unit (L : ℕ) (s : Fin 2) :
    IsUnitVec (localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L s)) := by
  rw [unitVec_iff_dot_self,localMagicState_prod,prodQubitVec_dot]
  apply Finset.prod_eq_one
  intro w _
  apply (unitVec_iff_dot_self _).1
  by_cases hd : ∃ i,localConcatDataIdx L i=w
  · obtain ⟨i,rfl⟩ := hd
    rw [mkCodeMagicProdVec_data]
    exact unit_qubit_zero
  · by_cases hw : ∃ i,localConcatWitIdx L i=w
    · obtain ⟨i,rfl⟩ := hw
      rw [mkCodeMagicProdVec_wit]
      exact isUnitVec_magicEigenVec s
    · rw [mkCodeMagicProdVec_other _ _ _ (fun i => ⟨fun h => hd ⟨i,h.symm⟩,fun h => hw ⟨i,h.symm⟩⟩)]
      exact unit_qubit_zero

theorem localMagicState_orthogonal (L : ℕ) :
    star (localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L 1)) ⬝ᵥ
      localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L 0)=0 := by
  rw [localMagicState_prod,localMagicState_prod,prodQubitVec_dot]
  let i : Fin (ftConcatCodeLen L) := ⟨0,ftConcatCodeLen_pos L⟩
  apply Finset.prod_eq_zero (Finset.mem_univ (localConcatWitIdx L i))
  rw [mkCodeMagicProdVec_wit,mkCodeMagicProdVec_wit,dotProduct_magicEigenVec_one_zero]

theorem globalMagicInit_unit {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (z : Fin 2) :
    IsUnitVec (globalMagicInit hqD z) := by
  rw [globalMagicInit,embedBlockDataWitnessState_eq_blockProd,unitVec_iff_dot_self,blockProd_dot]
  exact Finset.prod_eq_one fun _ _ => (unitVec_iff_dot_self _).1 (localMagicState_unit L z)

theorem globalMagicInit_orthogonal {D L : ℕ} (hqD : ftConcatBlockExp L≤D) :
    star (globalMagicInit hqD 1) ⬝ᵥ globalMagicInit hqD 0=0 := by
  rw [globalMagicInit,globalMagicInit,embedBlockDataWitnessState_eq_blockProd,
    embedBlockDataWitnessState_eq_blockProd,blockProd_dot]
  have hr : 0<ftConcatR D L := by unfold ftConcatR; positivity
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,hr⟩ : Fin (ftConcatR D L))) (localMagicState_orthogonal L)

theorem globalMagicInit_valid {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (z : Fin 2) :
    ABNInitValid (ftConcatAncCount D L) (globalMagicInit hqD z) := by
  intro x hx
  obtain ⟨j,hj,hj0⟩ := hx
  unfold globalMagicInit embedBlockDataWitnessState
  split_ifs with hanc
  · have hnotW (b : Fin (ftConcatR D L)) (i : Fin (ftConcatCodeLen L)) :
        j≠ftConcatWitWire hqD b i := by
      intro hh
      have hw := anc_le_ftConcatWitWire hqD b i
      rw [←hh] at hw
      omega
    have hData : ∃ b i,j=ftConcatDataWire hqD b i := by
      by_contra hn
      apply hj0
      exact hanc j (fun b i => ⟨fun hd => hn ⟨b,i,hd⟩,hnotW b i⟩)
    obtain ⟨b,i,hdata⟩ := hData
    have hzero : (∏ b : Fin (ftConcatR D L),abnBasisKet 0 (fun i => x (ftConcatDataWire hqD b i)))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ b)
      unfold abnBasisKet
      apply ite_eq_right
      intro hh
      exact hj0 (hdata ▸ congrFun hh i)
    rw [hzero,zero_mul]
  · rfl

def ftConcatYesPEPS {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (δ : ℝ) (z : Fin 2) :
    ABNVec (2^D) D :=
  abnPEPSVec (ftConcatVerifierLayersL true D L) δ (globalMagicInit hqD z)

theorem ftConcatYesPEPS_unit {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (δ : ℝ) (z : Fin 2) :
    IsUnitVec (ftConcatYesPEPS hqD δ z) :=
  isUnitVec_abnPEPSVec (isWirePartitionLayer_ftConcatVerifierLayersL true D L) δ (globalMagicInit_unit hqD z)

theorem ftConcatYesPEPS_orthogonal {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (δ : ℝ) :
    star (ftConcatYesPEPS hqD δ 1) ⬝ᵥ ftConcatYesPEPS hqD δ 0=0 := by
  unfold ftConcatYesPEPS
  rw [dotProduct_abnPEPSVec (isWirePartitionLayer_ftConcatVerifierLayersL true D L),
    globalMagicInit_orthogonal]

theorem ftConcatYesPEPS_ground {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hD : 0<D)
    {δ : ℝ} (hδ : 0<δ) (z : Fin 2) :
    expVal (abnHParent hD (ftConcatAncCount D L) (ftConcatVerifierLayersL true D L) δ)
      (ftConcatYesPEPS hqD δ z)=0 :=
  expVal_abnHParent_abnPEPSVec_eq_zero hD _ (isWirePartitionLayer_ftConcatVerifierLayersL true D L)
    hδ (globalMagicInit_valid hqD z)

theorem ftConcatYesPEPS_path_unit {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (z : Fin 2)
    (Q : Fin D × Fin (2^D)→ABNBellLabel) :
    IsUnitVec (abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL true D L ℓ))
      Q D (le_refl _) (globalMagicInit hqD z)) :=
  isUnitVec_abnCustomPrefix (fun ℓ => abnLayerUnitary_mem_unitaryGroup
    (isWirePartitionLayer_ftConcatVerifierLayersL true D L ℓ)) Q D (le_refl _)
      (globalMagicInit_unit hqD z)

theorem ftConcatYesPEPS_accept_bound {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (hs : 29*L+6≤D) (mode : Bool) (δ : ℝ) (hp : 27*(D:ℝ)*δ^2≤1/144) :
    expVal (readoutHamiltonian hqD mode) (ftConcatYesPEPS hqD δ 1)≤readoutErrorBound mode D L δ := by
  unfold ftConcatYesPEPS abnPEPSVec abnCustomPEPSVec
  exact readout_expect_accept_le hqD mode δ _ (ftConcatYesPEPS_path_unit hqD 1)
    (fun b Q hg y hy => by
      by_contra hn
      exact hy (globalMagicPrefix_correct hqD hL b Q mode 1 hs hg y hn)) hp

theorem ftConcatYesPEPS_reject_bound {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (hs : 29*L+6≤D) (mode : Bool) (δ : ℝ) (hp : 27*(D:ℝ)*δ^2≤1/144) :
    1-readoutErrorBound mode D L δ≤expVal (readoutHamiltonian hqD mode) (ftConcatYesPEPS hqD δ 0) := by
  unfold ftConcatYesPEPS abnPEPSVec abnCustomPEPSVec
  exact readout_expect_reject_ge hqD mode δ _ (ftConcatYesPEPS_path_unit hqD 0)
    (fun b Q hg y hy => by
      by_contra hn
      exact hy (globalMagicPrefix_correct hqD hL b Q mode 0 hs hg y hn)) hp

theorem ftConcatNoGround_reject_bound {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (hD : 0<D) (hs : 29*L+6≤D) (mode : Bool) {δ : ℝ} (hδ : 0<δ) (hp : 27*(D:ℝ)*δ^2≤1/144)
    (Φ : ABNVec (2^D) D) (hΦ : IsUnitVec Φ)
    (hzero : expVal (abnHParent hD (ftConcatAncCount D L) (ftConcatVerifierLayersL false D L) δ) Φ=0) :
    1-readoutErrorBound mode D L δ≤expVal (readoutHamiltonian hqD mode) Φ := by
  obtain ⟨ξ,hξ,rfl⟩ := exists_initValid_of_expVal_abnHParent_eq_zero hD _
    (isWirePartitionLayer_ftConcatVerifierLayersL false D L) hδ hzero
  have hu : IsUnitVec ξ := by
    rw [unitVec_iff_dot_self] at hΦ ⊢
    rwa [dotProduct_abnPEPSVec (isWirePartitionLayer_ftConcatVerifierLayersL false D L)] at hΦ
  unfold abnPEPSVec abnCustomPEPSVec
  exact readout_expect_reject_ge hqD mode δ _
    (fun Q => isUnitVec_abnCustomPrefix (fun ℓ => abnLayerUnitary_mem_unitaryGroup
      (isWirePartitionLayer_ftConcatVerifierLayersL false D L ℓ)) Q D (le_refl _) hu)
    (fun b Q hg => globalNoPrefix_readout_support hqD hL b Q mode hs hg ξ hξ) hp

theorem ftConcatCut_expect_accept_bound {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (hs : 29*L+6≤D) (mode : Bool) (δ : ℝ) (hp : 27*(D:ℝ)*δ^2≤1/144) :
    expVal (readoutHamiltonian hqD mode) (ftConcatPsiNo hqD δ)≤readoutErrorBound mode D L δ := by
  unfold ftConcatPsiNo ftConcatSignedPsi abnCustomPEPSVec
  exact readout_expect_accept_le hqD mode δ _
    (fun Q => isUnitVec_abnCustomPrefix (ftConcatCutLayers_unitary hqD) Q D (le_refl _) (isUnitVec_abnBasisKet 0))
    (fun b Q hg => globalCutPrefix_readout_support hqD hL b Q mode hs hg) hp

theorem ftConcatYesPEPS_bell_region {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (δ : ℝ) (z : Fin 2) (A : Finset (Fin D × Fin (2^D))) (P : A→ABNBellLabel) :
    expVal (abnRegionBellProj A P) (ftConcatYesPEPS hqD δ z)=
      (δ^2)^(Finset.univ.filter fun loc : A => P loc≠.bI).card/(1+3*δ^2)^A.card := by
  unfold ftConcatYesPEPS abnPEPSVec abnCustomPEPSVec
  exact expVal_abnRegionBellProj_abnBellFamilyVec δ (ftConcatYesPEPS_path_unit hqD z) A P

theorem ftConcatCut_yes_low {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (δ : ℝ) (regions : List (Finset (Fin D × Fin (2^D)))) (τ : ℕ) :
    expVal (abnHLow regions τ) (ftConcatPsiNo hqD δ)=
      expVal (abnHLow regions τ) (ftConcatYesPEPS hqD δ 1) ∧
      ((∀ A∈regions,6*δ^2*(A.card:ℝ)≤(τ:ℝ)) →
        0≤expVal (abnHLow regions τ) (ftConcatPsiNo hqD δ) ∧
        expVal (abnHLow regions τ) (ftConcatPsiNo hqD δ)≤(8/9:ℝ)^τ) := by
  unfold ftConcatPsiNo ftConcatSignedPsi ftConcatYesPEPS abnPEPSVec abnCustomPEPSVec
  exact expVal_abnHLow_abnBellFamilyVec δ
    (fun Q => isUnitVec_abnCustomPrefix (ftConcatCutLayers_unitary hqD) Q D (le_refl _) (isUnitVec_abnBasisKet 0))
    (ftConcatYesPEPS_path_unit hqD 1) regions τ

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
