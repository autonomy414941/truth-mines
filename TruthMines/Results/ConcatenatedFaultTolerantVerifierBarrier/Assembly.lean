module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.FullBarrierData
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.UniformParameters

/-! The complete concatenated fault-tolerant verifier statement,
including the two physical readouts, full NO kernel, arbitrary noisy
mixtures and the uniform parent-energy/rescaling bounds. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier
open TruthMines.Core
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.InformationTheory.Quantum

theorem concatenatedBarrier_assembly :
    FullEncodedBarrierData := by
  intro C κ hC hκ δ hδ
  obtain ⟨D₀,hD₀,hUniform₀⟩ := uniformDepthBounds C κ hC hκ δ hδ
  let D₁:=max 36 D₀
  have h36:36≤D₁:=le_max_left _ _
  have hD₁:2≤D₁:=by omega
  have hUniform (D:ℕ) (hD:D₁≤D) (L:ℕ) (hL:1≤L) :=
    hUniform₀ D ((le_max_right 36 D₀).trans hD) L hL
  refine ⟨1/40,(2*κ-1)/8,D₁,by norm_num,by linarith,h36,?_ ,?_⟩
  · exact fun α ha hα => matching_schedule_global C κ hC δ hδ D₁ h36 α ha hα
  intro L hLevels
  let a := fun D => ftConcatAncCount D (L D)
  let R := fun D => ftConcatR D (L D)
  let M := fun D => ftConcatM (L D)
  let m := fun D => ftConcatCodeLen (L D)
  let r := fun D => 3^(L D)
  let code := fun D => macroShorCode (L D)
  let layers := fun inst D => ftConcatVerifierLayersL inst D (L D)
  let blockWire : ∀ D,Fin (R D)→Fin (M D)→Fin (2^D) := fun D =>
    if h : ftConcatBlockExp (L D)≤D then ftConcatBlockWire h else fun _ _ => ⟨0,by positivity⟩
  let dataWire : ∀ D,Fin (R D)→Fin (m D)→Fin (2^D) := fun D =>
    if h : ftConcatBlockExp (L D)≤D then ftConcatDataWire h else fun _ _ => ⟨0,by positivity⟩
  let witWire : ∀ D,Fin (R D)→Fin (m D)→Fin (2^D) := fun D =>
    if h : ftConcatBlockExp (L D)≤D then ftConcatWitWire h else fun _ _ => ⟨0,by positivity⟩
  let repWire : ∀ D,Fin (R D)→Fin (r D)→Fin (2^D) := fun D =>
    if h : ftConcatBlockExp (L D)≤D then ftConcatRepWire h else fun _ _ => ⟨0,by positivity⟩
  let accWire : ∀ D,Fin (R D)→Fin (2^D) := fun D =>
    if h : ftConcatBlockExp (L D)≤D then ftConcatAccWire h else fun _ => ⟨0,by positivity⟩
  let yesA : ∀ D,ABNVec (2^D) D := fun D =>
    if h : ftConcatBlockExp (L D)≤D then ftConcatYesPEPS h (δ D) 1 else 0
  let yesR : ∀ D,ABNVec (2^D) D := fun D =>
    if h : ftConcatBlockExp (L D)≤D then ftConcatYesPEPS h (δ D) 0 else 0
  let cut : ∀ D,ABNVec (2^D) D := fun D =>
    if h : ftConcatBlockExp (L D)≤D then ftConcatPsiNo h (δ D) else 0
  let noBasis : ∀ D,(Fin (R D)→Qubits (Fin (m D)))→ABNVec (2^D) D := fun D =>
    if h : ftConcatBlockExp (L D)≤D then ftConcatNoBasisPEPS h (δ D) else fun _ => 0
  refine ⟨a,R,M,m,r,r,layers,code,blockWire,dataWire,witWire,repWire,accWire,yesA,yesR,cut,noBasis,?_⟩
  intro D hD₁'
  let l := L D
  have hD2 : 2≤D := hD₁.trans hD₁'
  have hD : 0<D := by omega
  have hL : 1≤l := (hLevels D hD₁').1
  have hSched : 29*l+6<D := (hLevels D hD₁').2
  have hqD : ftConcatBlockExp l≤D := by unfold ftConcatBlockExp; omega
  have hqD' : ftConcatBlockExp (L D) ≤ D := hqD
  have hMem : 6*l+1<D := by omega
  have hMem3 : (6*l+1)+3<D := by omega
  have hδ0 := (hδ D (by omega)).1
  let c := (2*κ-1)/8
  have hB := hUniform D hD₁' l hL
  have hcutUnit := isUnitVec_ftConcatPsiNo hqD (δ D)
  refine ⟨hD,hMem3,?_ ,?_⟩
  · simpa only [cut,hqD',↓reduceDIte] using hcutUnit
  dsimp only [a,R,M,m,r,code,layers,blockWire,dataWire,witWire,repWire,accWire,yesA,yesR,cut,noBasis]
  simp only [hqD',↓reduceDIte]
  have hYESacc1 : expVal (abnHOutSingleBit (ftConcatAccWire hqD)) (ftConcatYesPEPS hqD (δ D) 1)<1/20 :=
    (ftConcatYesPEPS_accept_bound hqD hL (by omega) true (δ D) hB.rectangle_small).trans_lt hB.single_small
  have hYESaccM : expVal (abnHOutBlockMaj (ftConcatRepWire hqD)) (ftConcatYesPEPS hqD (δ D) 1)≤
      Real.exp (-c*(3^l:ℕ)*Real.log (D:ℝ)) :=
    (ftConcatYesPEPS_accept_bound hqD hL (by omega) false (δ D) hB.rectangle_small).trans hB.archive_bound
  have hCut1 : expVal (abnHOutSingleBit (ftConcatAccWire hqD)) (ftConcatPsiNo hqD (δ D))<1/20 :=
    (ftConcatCut_expect_accept_bound hqD hL (by omega) true (δ D) hB.rectangle_small).trans_lt hB.single_small
  have hCutM : expVal (abnHOutBlockMaj (ftConcatRepWire hqD)) (ftConcatPsiNo hqD (δ D))≤
      Real.exp (-c*(3^l:ℕ)*Real.log (D:ℝ)) :=
    (ftConcatCut_expect_accept_bound hqD hL (by omega) false (δ D) hB.rectangle_small).trans hB.archive_bound
  have hCount : 0<(abnTermCount (ftConcatAncCount D l) (ftConcatVerifierLayersL false D l):ℝ) := by
    rw [abnTermCount_ftConcatVerifierLayersL hD hqD]
    positivity
  have hEnergy : expVal (abnHParent hD (ftConcatAncCount D l) (ftConcatVerifierLayersL false D l) (δ D))
      (ftConcatPsiNo hqD (δ D)) ≤
      (abnTermCount (ftConcatAncCount D l) (ftConcatVerifierLayersL false D l):ℝ)*
        Real.exp (-c*(l:ℝ)*Real.log (D:ℝ)) :=
    (expVal_ftConcatCut_parent_le hqD hMem hD hδ0 hB.delta_one hB.rectangle_small).trans
      (mul_le_mul_of_nonneg_left hB.energy_bound hCount.le)
  have hMixed (ε : ℝ) (he : ε*(ftConcatM l:ℝ)≤1/40)
      (ρ : DensityMatrix (ABNOut (2^D)))
      (hρ : IsABN24NoisyMixed (ftConcatVerifierLayersL false D l) (ftConcatAncCount D l) ε ρ) :
      9/10<matExpVal (abnOutSingleBitReject (ftConcatAccWire hqD)) ρ ∧
      9/10<matExpVal (abnOutBlockMajReject (ftConcatRepWire hqD)) ρ ∧
      9/10<traceDistance (abnOutputState hcutUnit) ρ := by
    have hh := noisyMixed_reject_and_acceptEffect_zero_concat hSched he ρ hρ
    exact ⟨hh.1,hh.2.1,traceDistance_abnOutputState_gt_nine_tenths_concat hSched hcutUnit hCut1 he ρ hρ⟩
  -- Each conjunct below uses the native theorem for that exact field
  -- of the frozen statement; in particular the NO conditions quantify
  -- over the entire parent kernel, not just basis witnesses.
  refine ⟨rfl,ftConcatR_mul_M hqD,?_,?_,True.intro,True.intro,
    ftConcatAncCount_lt_two_pow hqD,two_pow_sub_ftConcatAncCount hqD,
    abnTermCount_ftConcatVerifierLayersL hD hqD false,
    hasTwoSidedCSSDistance_macroShorCode l,exists_minWeight_logicalX_macroShorCode l,
    (ftConcatBlockEquiv hqD).bijective,
    injective_uncurry_ftConcatDataWire hqD,injective_uncurry_ftConcatWitWire hqD,
    injective_uncurry_ftConcatRepWire hqD,injective_ftConcatAccWire hqD,
    ?_,?_,?_,?_,?_,
    (fun inst ℓ => isWirePartitionLayer_ftConcatVerifierLayersL inst D l ℓ),
    intraBlock_ftConcatVerifierLayersL hqD,
    ftConcatVerifierLayersL_true_eq_false D l,
    ftConcatVerifierLayersL_idle_mem hqD hMem,
    ftConcatVerifierLayersL_idle_last hD hSched,
    ftConcatVerifierLayersL_nonClifford_witness hqD (by omega),
    abnCircuitRangeApply_ftConcatVerifierLayersL_prefix false hqD hMem,
    abnCircuitRangeApply_ftConcatVerifierLayersL_suffix false hSched,
    ?_,
    ftConcatYesPEPS_unit hqD (δ D) 1,ftConcatYesPEPS_unit hqD (δ D) 0,
    ftConcatYesPEPS_orthogonal hqD (δ D),
    ftConcatYesPEPS_ground hqD hD hδ0 1,ftConcatYesPEPS_ground hqD hD hδ0 0,
    hYESacc1,hYESaccM,?_,?_,?_,?_,?_,
    fun Φ hΦ => ftConcatPsiNo_orthogonal hqD hMem hD hδ0 hΦ,
    ?_,ftConcatCut_yes_low hqD (δ D),
    ?_,?_,
    (fun _ hv hm => expVal_abnOutBlockMajReject_perBlockAdv_concat hSched hv hm),
    hCut1,hCutM,hEnergy,(div_le_iff₀ hCount).2 (hEnergy.trans (le_of_eq (mul_comm _ _))),?_⟩
  · unfold ftConcatR
    positivity
  · unfold ftConcatCodeLen
    rw [←mul_pow]
    rfl
  · intro b i
    exact ⟨ftConcatDataWire_lt_anc hqD b i,localConcatDataIdx l i,rfl⟩
  · intro b i
    exact ⟨anc_le_ftConcatWitWire hqD b i,localConcatWitIdx l i,rfl⟩
  · intro b i
    exact ⟨ftConcatRepWire_lt_anc hqD b i,localConcatRepIdx l i,rfl⟩
  · intro b
    exact ⟨ftConcatAccWire_lt_anc hqD b,localConcatAccIdx l,rfl⟩
  · exact ftConcatDataWire_ne_repWire hqD
  · intro inst
    exact ⟨conjTranspose_abnHParent hD _ _ (isWirePartitionLayer_ftConcatVerifierLayersL inst D l) (δ D),
      fun Φ => expVal_abnHParent_nonneg hD _ _ (fun ℓ g hg =>
        (isWirePartitionLayer_ftConcatVerifierLayersL inst D l ℓ).1 g hg) (δ D) Φ⟩
  · have hh := ftConcatYesPEPS_reject_bound hqD hL (by omega) true (δ D) hB.rectangle_small
    change 1-readoutErrorBound true D l (δ D)≤
      expVal (abnHOutSingleBit (ftConcatAccWire hqD)) (ftConcatYesPEPS hqD (δ D) 0) at hh
    linarith [hB.single_small]
  · have hh := ftConcatYesPEPS_reject_bound hqD hL (by omega) false (δ D) hB.rectangle_small
    change 1-readoutErrorBound false D l (δ D)≤
      expVal (abnHOutBlockMaj (ftConcatRepWire hqD)) (ftConcatYesPEPS hqD (δ D) 0) at hh
    linarith [hB.archive_small]
  · intro w
    exact ⟨isUnitVec_ftConcatNoBasisPEPS hqD (δ D) w,expVal_ftConcatNoBasisPEPS_zero hD hqD hδ0 w⟩
  · intro w₁ w₂ hne
    exact ftConcatNoBasisPEPS_orthogonal hqD (δ D) hne
  · intro Φ hΦ hz
    have h1 := ftConcatNoGround_reject_bound hqD hL hD (by omega) true hδ0 hB.rectangle_small Φ hΦ hz
    have hm := ftConcatNoGround_reject_bound hqD hL hD (by omega) false hδ0 hB.rectangle_small Φ hΦ hz
    change 1-readoutErrorBound true D l (δ D)≤expVal (abnHOutSingleBit (ftConcatAccWire hqD)) Φ at h1
    change 1-readoutErrorBound false D l (δ D)≤expVal (abnHOutBlockMaj (ftConcatRepWire hqD)) Φ at hm
    exact ⟨by linarith [hB.single_small],by linarith [hB.archive_small]⟩
  · intro A P
    exact ⟨expVal_ftConcatPsiNo_region hqD (δ D) A P,ftConcatYesPEPS_bell_region hqD (δ D) 1 A P⟩
  · intro ρ hρ
    have hMpos : (ftConcatM l:ℝ)≠0 := by unfold ftConcatM; positivity
    exact hMixed _ (by rw [div_mul_cancel₀ _ hMpos]) ρ hρ
  · intro hmatch ρ hρ
    have hMpos : 0<(ftConcatM l:ℝ) := by unfold ftConcatM; positivity
    have hh := (le_div_iff₀ hMpos).1 hmatch
    exact hMixed _ hh ρ hρ
  · intro hInResc hGateResc hIn hGate
    have hker := abnRescaledHParent_nonneg_and_ker hD (ftConcatAncCount D l)
      (ftConcatVerifierLayersL false D l) (δ D) hInResc hGateResc hIn hGate
    have he := (expVal_ftConcatCut_rescaled_le hqD hMem hD hδ0 hB.rectangle_small
      hInResc hGateResc hIn hGate).trans (mul_le_mul_of_nonneg_left hB.energy_bound hCount.le)
    exact ⟨fun Φ hΦ => ftConcatPsiNo_orthogonal hqD hMem hD hδ0 (hker.2 Φ hΦ),
      hker.1 _,he,(div_le_iff₀ hCount).2 (he.trans (le_of_eq (mul_comm _ _)))⟩

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
