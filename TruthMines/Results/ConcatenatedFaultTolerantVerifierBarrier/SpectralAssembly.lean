module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.UniformParameters
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.MagicInitialization

/-! Actual eigenvalue extraction and the macroscopic spectral regime. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier
namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section

def macroLevel (D : ℕ) : ℕ := if 65≤D then D/32 else 1

theorem macroLevel_ge {D : ℕ} (hD : 65≤D) : (D:ℝ)/64≤(macroLevel D:ℝ) := by
  simp only [macroLevel, ite_eq_left hD]
  have h : D≤64*(D/32) := by omega
  have hr : (D:ℝ)≤64*(D/32:ℕ) := by exact_mod_cast h
  linarith

theorem term_count_le_exp {D a : ℕ} (ha : a≤2^D) :
    ((a+D*2^(D-1):ℕ):ℝ)≤Real.exp (2*(D:ℝ)) := by
  have h2 : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hPow : (2:ℝ)^D≤Real.exp (D:ℝ) := by
    calc
      _ ≤ (Real.exp 1)^D := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [←Real.exp_nat_mul]; simp
  have hD1 : (D:ℝ)+1≤Real.exp (D:ℝ) := by linarith [Real.add_one_le_exp (D:ℝ)]
  have h : (2:ℝ)^(D-1)≤(2:ℝ)^D := by
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  push_cast
  calc
    _ ≤ ((D:ℝ)+1)*(2:ℝ)^D := by
      have ha' : (a:ℝ)≤(2:ℝ)^D := by exact_mod_cast ha
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)]
    _ ≤ Real.exp (D:ℝ)*Real.exp (D:ℝ) := mul_le_mul hD1 hPow (by positivity) (by positivity)
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

theorem eventual_macroscopic_energy (c : ℝ) (hc : 0<c) :
    ∃ N : ℕ,65≤N ∧ ∀ D≥N,∀ a : ℕ,a≤2^D →
      ((a+D*2^(D-1):ℕ):ℝ)*Real.exp (-c*(macroLevel D:ℝ)*Real.log (D:ℝ))
      ≤Real.exp (-(c/128)*(D:ℝ)*Real.log (D:ℝ)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 65 (Real.exp (256/c)))
  have h65 : 65≤N := by exact_mod_cast (le_max_left (65:ℝ) _).trans hN.le
  refine ⟨N,h65,?_⟩
  intro D hD a ha
  have hD65 := h65.trans hD
  have hDpos : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hLog : 256/c≤Real.log (D:ℝ) := by
    rw [←Real.log_exp (256/c)]
    exact Real.strictMonoOn_log.monotoneOn (show Real.exp (256/c) ∈ Set.Ioi 0 from Real.exp_pos _) hDpos
      ((le_max_right (65:ℝ) _).trans (hN.le.trans (by exact_mod_cast hD)))
  have hUp : 2*(D:ℝ)≤(c/128)*(D:ℝ)*Real.log (D:ℝ) := by
    have hh := (div_le_iff₀ hc).1 hLog
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg D)]
  have hcLog : 0≤c*Real.log (D:ℝ) := mul_nonneg hc.le ((show 0≤256/c by positivity).trans hLog)
  have hLevel := macroLevel_ge hD65
  calc
    _ ≤ Real.exp (2*(D:ℝ))*Real.exp (-c*(macroLevel D:ℝ)*Real.log (D:ℝ)) :=
      mul_le_mul_of_nonneg_right (term_count_le_exp ha) (by positivity)
    _ = Real.exp (2*(D:ℝ) - c*(macroLevel D:ℝ)*Real.log (D:ℝ)) := by
      rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hLevel hcLog]

theorem posSemidef_of_expVal_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (h : ∀ v, 0≤expVal H v) : H.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  apply Complex.nonneg_iff.2
  refine ⟨h v,?_⟩
  have hs : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    calc
      _ = star (H *ᵥ v) ⬝ᵥ v := by
        simp [dotProduct,star_sum,star_mul,mul_comm,Pi.star_apply]
      _ = _ := by rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec,hH.eq]
  have hi := congrArg Complex.im hs
  simp only [Complex.star_def,Complex.conj_im] at hi
  linarith

theorem expVal_diagonal_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (v : ι → ℂ) :
    expVal (Matrix.diagonal fun y => ((d y : ℝ) : ℂ)) v =
      ∑ y : ι, d y * ‖v y‖ ^ 2 := by
  unfold expVal
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmul : star (v y) * (((d y : ℝ) : ℂ) * v y) =
      ((d y : ℝ) : ℂ) * (star (v y) * v y) := by ring
  rw [hmul, TruthMines.Core.complex_star_mul_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem eigenvalue_le_of_orthogonal_unit {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) (ψ : ι→ℂ)
    (hu : IsUnitVec ψ) (ho : ∀ v : ι→ℂ,expVal H v=0 → star v ⬝ᵥ ψ=0)
    (B : ℝ) (hb : expVal H ψ≤B) :
    ∃ j : ι,0<hH.isHermitian.eigenvalues j ∧ hH.isHermitian.eigenvalues j≤B := by
  let η := hH.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := ↑hH.isHermitian.eigenvectorUnitary
  let E : Matrix ι ι ℂ := Matrix.diagonal (fun j => (η j:ℂ))
  have hU : U∈Matrix.unitaryGroup ι ℂ := hH.isHermitian.eigenvectorUnitary.2
  have hUa : Uᴴ * U=1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hUb : U * Uᴴ=1 := Matrix.mem_unitaryGroup_iff.1 hU
  have hUs : Uᴴ∈Matrix.unitaryGroup ι ℂ :=
    Matrix.mem_unitaryGroup_iff'.2 (by change Uᴴᴴ * Uᴴ=1; rw [Matrix.conjTranspose_conjTranspose]; exact hUb)
  have heq : H=U*E*Uᴴ := hH.isHermitian.spectral_theorem
  let y := Uᴴ *ᵥ ψ
  have hy : IsUnitVec y := isUnitVec_mulVec_unitary hUs hu
  have expEq (x : ι→ℂ) : expVal H x=expVal E (Uᴴ *ᵥ x) := by
    unfold expVal
    rw [heq,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
      Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
  have hzero (j : ι) (hj : η j=0) : y j=0 := by
    let v := U *ᵥ (Pi.single j 1 : ι→ℂ)
    have hv : Uᴴ *ᵥ v = Pi.single j 1 := by
      dsimp [v]; rw [Matrix.mulVec_mulVec,hUa,Matrix.one_mulVec]
    have hv0 : expVal H v=0 := by
      rw [expEq,hv]
      change expVal (Matrix.diagonal fun i => (η i:ℂ)) (Pi.single j 1) = 0
      rw [expVal_diagonal_eq]
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    have hz := ho v hv0
    dsimp [v] at hz
    rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec] at hz
    change star (Pi.single j 1 : ι→ℂ) ⬝ᵥ y = 0 at hz
    simpa [dotProduct, Pi.star_apply, Pi.single_apply] using hz
  rw [expEq,show Uᴴ *ᵥ ψ = y from rfl,show E = Matrix.diagonal (fun j => (η j:ℂ)) from rfl,
    expVal_diagonal_eq] at hb
  by_contra! hn
  have hsum : ∑ j : ι, ‖y j‖^2=1 := hy
  have hnzero : ∃ j : ι, y j≠0 := by
    by_contra! hz; simp [hz] at hsum
  obtain ⟨j,hj⟩ := hnzero
  have hηpos : 0<η j := lt_of_le_of_ne (hH.eigenvalues_nonneg j) (fun he => hj (hzero j he.symm))
  have hpoint (i : ι) : B*‖y i‖^2≤η i*‖y i‖^2 := by
    by_cases hi : η i=0
    · simp [hzero i hi]
    · exact mul_le_mul_of_nonneg_right (hn i (lt_of_le_of_ne (hH.eigenvalues_nonneg i) (fun he => hi he.symm))).le (by positivity)
  have hstrict : B*‖y j‖^2<η j*‖y j‖^2 :=
    mul_lt_mul_of_pos_right (hn j hηpos) (by positivity)
  have hsumlt : (∑ i : ι, B*‖y i‖^2)<∑ i : ι, η i*‖y i‖^2 :=
    Finset.sum_lt_sum (fun i _ => hpoint i) ⟨j,Finset.mem_univ _,hstrict⟩
  rw [←Finset.mul_sum,hsum,mul_one] at hsumlt
  exact (not_lt_of_ge hb) hsumlt

theorem conjTranspose_rescaled {n D : ℕ} (hD : 0<D) (a : ℕ)
    (layers : Fin D→List (ABNTwoQubitGate n)) (δ : ℝ)
    (hInResc : Fin n→ABNMat n D)
    (hGateResc : Fin D→ABNTwoQubitGate n→ABNMat n D)
    (hIn : ∀ j, j.1<a → IsKernelNormOneRescaled (abnSingleInTerm hD j δ) (hInResc j))
    (hGate : ∀ ℓ g,g∈layers ℓ → IsKernelNormOneRescaled (abnGatePropTerm ℓ g δ) (hGateResc ℓ g)) :
    (abnRescaledHParent a layers hInResc hGateResc).IsHermitian := by
  change (abnRescaledHParent a layers hInResc hGateResc)ᴴ = _
  have hlist_herm : ∀ (L : List (ABNMat n D)),
      (∀ M ∈ L, Mᴴ = M) → L.sumᴴ = L.sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons M Ms ih =>
        intro hL
        rw [List.sum_cons, Matrix.conjTranspose_add, hL M List.mem_cons_self,
          ih (fun N hN => hL N (List.mem_cons_of_mem M hN))]
  unfold abnRescaledHParent
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sum,Matrix.conjTranspose_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · exact (hIn j hj).1
    · exact Matrix.conjTranspose_zero
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    refine hlist_herm _ ?_
    intro M hM
    rcases List.mem_map.mp hM with ⟨g,hg,rfl⟩
    exact (hGate ℓ g hg).1

/-- Every valid PEPS history is a unit zero-energy vector also for the
kernel-exact rescaled checks. The check-kernel equality is applied in the
opposite direction from the excited-state orthogonality argument. -/
private theorem expVal_rescaled_valid_history_zero {n D : ℕ} (hD:0<D) (a:ℕ)
    {layers:Fin D→List (ABNTwoQubitGate n)}
    (hpart:∀ ℓ,IsWirePartitionLayer (layers ℓ))
    {δ:ℝ} (hδ:0<δ) {ξ:ABNOut n→ℂ} (hξ:ABNInitValid a ξ)
    (hInResc:Fin n→ABNMat n D) (hGateResc:Fin D→ABNTwoQubitGate n→ABNMat n D)
    (hIn:∀ j,j.1<a→IsKernelNormOneRescaled (abnSingleInTerm hD j δ) (hInResc j))
    (hGate:∀ ℓ g,g∈layers ℓ→IsKernelNormOneRescaled (abnGatePropTerm ℓ g δ) (hGateResc ℓ g)) :
    expVal (abnRescaledHParent a layers hInResc hGateResc) (abnPEPSVec layers δ ξ)=0 := by
  let Φ:=abnPEPSVec layers δ ξ
  have hIz (j:Fin n) (hj:j.1<a):expVal (hInResc j) Φ=0:=by
    have hz : abnSingleInTerm hD j δ *ᵥ Φ=0 :=
      abnSingleInTerm_mulVec_abnCustomPEPSVec_eq_zero hD _ hδ hξ hj
    unfold expVal
    rw [((hIn j hj).2.2 Φ).mp hz,dotProduct_zero,Complex.zero_re]
  have hGz (ℓ:Fin D) (g:ABNTwoQubitGate n) (hg:g∈layers ℓ):
      expVal (hGateResc ℓ g) Φ=0:=by
    obtain ⟨R,hR,hfac⟩:=isWirePartitionLayer_prod_factor (hpart ℓ) hg
    have hmat : abnLayerUnitary (layers ℓ)=R*abnGateUnitary g:=by
      ext x z
      rw [abnLayerUnitary,hfac x z,(actsOutsidePair_mul_abnGateUnitary_entry g hR x z).2,mul_comm]
    have hz : abnGatePropTerm ℓ g δ *ᵥ Φ=0 :=
      abnGatePropTerm_mulVec_abnCustomPEPSVec_eq_zero hD _ hδ ξ ℓ g
        ((hpart ℓ).1 g hg) hR hmat
    unfold expVal
    rw [((hGate ℓ g hg).2.2 Φ).mp hz,dotProduct_zero,Complex.zero_re]
  change expVal (abnRescaledHParent a layers hInResc hGateResc) Φ=0
  unfold abnRescaledHParent
  rw [expVal_add,expVal_sum,expVal_sum]
  have h₁ : (∑ j:Fin n,expVal (if j.1<a then hInResc j else 0) Φ)=0:=by
    refine Finset.sum_eq_zero fun j _=>?_
    split_ifs with hj
    · exact hIz j hj
    · simp [expVal]
  have h₂ : (∑ ℓ:Fin D,expVal (((layers ℓ).map fun g=>hGateResc ℓ g).sum) Φ)=0:=by
    refine Finset.sum_eq_zero fun ℓ _=>?_
    rw [expVal_list_sum,List.map_map]
    have aux : ∀ G:List (ABNTwoQubitGate n), (∀ g∈G,expVal (hGateResc ℓ g) Φ=0) →
        (G.map ((fun M=>expVal M Φ) ∘ fun g=>hGateResc ℓ g)).sum=0 := by
      intro G
      induction G with
      | nil=>intro _;simp
      | cons g Gs ih=>
        intro hG
        simp only [List.map_cons,List.sum_cons,Function.comp_apply]
        rw [hG g List.mem_cons_self,ih (fun g' hg'=>hG g' (List.mem_cons_of_mem g hg')),add_zero]
    exact aux (layers ℓ) (hGz ℓ)
  rw [h₁,h₂,add_zero]

theorem ftConcat_middle_identity {D L : ℕ}
    (hqD:ftConcatBlockExp L≤D) (hSched:29*L+6<D)
    (d w:Fin (ftConcatR D L)→(Qubits (Fin (ftConcatCodeLen L))→ℂ)) :
    abnCircuitRangeApply (ftConcatVerifierLayersL false D L) (6*L+1) 3
      (embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD) d w) =
    embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD) d w := by
  rw [embedBlockDataWitnessState_eq_blockProd]
  have hft : ftConcatVerifierLayersL false D L =
      fun ℓ => tileConcatBlocks hqD (fun _ => localConcatLayersFin false D L ℓ) := by
    funext ℓ; unfold ftConcatVerifierLayersL localConcatLayersFin; simp [hqD]
  rw [hft,abnCircuitRangeApply_tileConcatBlocks_prod]
  funext x
  refine Finset.prod_congr rfl fun b _=>?_
  rw [localConcat_mid_false (by omega)]

theorem unit_circuit_range {n D:ℕ} (layers:Fin D→List (ABNTwoQubitGate n))
    (hpart:∀ ℓ,IsWirePartitionLayer (layers ℓ)) (s len:ℕ)
    {ξ:ABNOut n→ℂ} (hξ:IsUnitVec ξ) : IsUnitVec (abnCircuitRangeApply layers s len ξ) := by
  induction len with
  | zero=>exact hξ
  | succ len ih=>
    rw [abnCircuitRangeApply.eq_2]
    split_ifs with h
    · exact isUnitVec_mulVec_unitary (abnLayerUnitary_mem_unitaryGroup (hpart ⟨s+len,h⟩)) ih
    · exact ih

def actualEncodedSpectralCircuit (D L : ℕ) (hSched:29*L+6<D) :
    EncodedSpectralCircuit D L := by
  have hqD:ftConcatBlockExp L≤D:=by unfold ftConcatBlockExp;omega
  refine {
    schedule:=hSched
    a:=ftConcatAncCount D L
    R:=ftConcatR D L
    M:=ftConcatM L
    m:=ftConcatCodeLen L
    code:=macroShorCode L
    blockWire:=ftConcatBlockWire hqD
    dataWire:=ftConcatDataWire hqD
    witWire:=ftConcatWitWire hqD
    accWire:=ftConcatAccWire hqD
    repWire:=ftConcatRepWire hqD
    layers:=fun inst=>ftConcatVerifierLayersL inst D L
    dimensions:=?_
    actualTermCount:=abnTermCount_ftConcatVerifierLayersL (by omega) hqD false
    exactDistance:=⟨?_,exists_minWeight_logicalX_macroShorCode L⟩
    wires:=?_
    partition:=fun inst ℓ=>isWirePartitionLayer_ftConcatVerifierLayersL inst D L ℓ
    intraBlock:=intraBlock_ftConcatVerifierLayersL hqD
    sameSkeleton:=?_
    actualControlled:=?_
    encodes:=abnCircuitRangeApply_ftConcatVerifierLayersL_prefix false hqD (by omega)
    decodes:=abnCircuitRangeApply_ftConcatVerifierLayersL_suffix false hSched
    idleMemory:=ftConcatVerifierLayersL_idle_mem hqD (by omega)
    cancelNO:=ftConcatVerifierLayersL_repeat_controlled hqD hSched
    cancelNOAction:=ftConcat_middle_identity hqD hSched
    idleYES:=ftConcatVerifierLayersL_yes_idle_controlled hqD hSched
    noiselessNO:=abnCircuitRangeApply_ftConcatVerifierLayersL_full_false_basis hSched
    noiselessYES:=fun s=>⟨unit_circuit_range _ (isWirePartitionLayer_ftConcatVerifierLayersL true D L)
        0 D (globalMagicInit_unit hqD s),
      abnCircuitRangeApply_ftConcatVerifierLayersL_full_true_magic_support hSched s⟩ }
  · refine ⟨rfl,ftConcatR_mul_M hqD,?_,ftConcatAncCount_lt_two_pow hqD,two_pow_sub_ftConcatAncCount hqD⟩
    unfold ftConcatCodeLen
    rw [←mul_pow]
    rfl
  · change HasAsymCSSDistance (macroShorCode L) (3^L) (9^L)
    have h:=hasAsymCSSDistance_concatCSS
      (hasAsymCSSDistance_flatPhaseRepCode L) (hasAsymCSSDistance_concatShorCode L)
    simpa [macroShorCode,←mul_pow] using h
  · refine ⟨(ftConcatBlockEquiv hqD).bijective,injective_uncurry_ftConcatDataWire hqD,
      injective_uncurry_ftConcatWitWire hqD,injective_uncurry_ftConcatRepWire hqD,
      injective_ftConcatAccWire hqD,?_,?_,?_,?_,ftConcatDataWire_ne_repWire hqD,?_⟩
    · intro b i
      exact ⟨ftConcatDataWire_lt_anc hqD b i,localConcatDataIdx L i,rfl⟩
    · intro b i
      exact ⟨anc_le_ftConcatWitWire hqD b i,localConcatWitIdx L i,rfl⟩
    · intro b i
      exact ⟨ftConcatRepWire_lt_anc hqD b i,localConcatRepIdx L i,rfl⟩
    · intro b
      exact ⟨ftConcatAccWire_lt_anc hqD b,localConcatAccIdx L,rfl⟩
    · intro b b' i he
      have hb := (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective he)).1
      subst b'
      have hne := ftConcatDataWire_ne_repWire hqD b
        (finProdFinEquiv (shorRowZero L,⟨0,by positivity⟩)) i
      exact hne he.symm
  · intro ℓ h
    exact ftConcatVerifierLayersL_true_eq_false D L ℓ (by omega)
  · intro b i
    obtain ⟨g,hg,h₁,h₂,hU⟩ := ftConcatVerifierLayersL_controlled_witness hqD (by omega) b i
    exact ⟨g,hg,h₁,h₂,hU,by rw [hU];exact not_isTwoQubitClifford_ctrlMagicReflMat⟩

private theorem bellPauliStringOp_eq_native_vec {n:ℕ} (P:Fin n→ABNBellLabel) :
    bellPauliStringOp P = Matrix.of (fun x y:ABNOut n=>
      ∏ j:Fin n,((Real.sqrt 2:ℝ):ℂ)*(P j).vec (y j,x j)) := by
  ext x y
  unfold bellPauliStringOp
  simp only [Matrix.of_apply]
  refine Finset.prod_congr rfl fun j _=>?_
  rw [ABNBellLabel.vec_eq_pauliMat,←mul_assoc,←Complex.ofReal_mul,
    mul_inv_cancel₀ (show Real.sqrt 2≠0 by positivity),Complex.ofReal_one,one_mul]

/-- The actual selected-block history has exactly the native logical-phase
and Bell-coordinate formula exposed by the public statement. -/
private theorem actual_selectedPhaseExcitation (D L:ℕ) (hSched:29*L+6<D)
    (hqD:ftConcatBlockExp L≤D) (b₀:Fin (ftConcatR D L)) (δ:ℝ) :
    (actualEncodedSpectralCircuit D L hSched).SelectedPhaseExcitation δ
      (ftConcatSignedPsi hqD (ftConcatCutSignOne hqD b₀) δ) := by
  let s:=ftConcatCutSignOne hqD b₀
  let F:(Fin D×Fin (2^D)→ABNBellLabel)→ℕ→(ABNOut (2^D)→ℂ):=
    fun P t=>if ht:t≤D then
      abnCustomPrefix (ftConcatSignedLayers hqD s) P t ht (abnBasisKet 0) else 0
  have hF (P:Fin D×Fin (2^D)→ABNBellLabel) (t:ℕ) (ht:t≤D):
      F P t=abnCustomPrefix (ftConcatSignedLayers hqD s) P t ht (abnBasisKet 0):=by
    simp [F,ht]
  refine ⟨b₀,s,F,norm_ftConcatCutSignOne hqD b₀,?_,?_,?_,?_,?_⟩
  · intro x y hxy
    change ftConcatCutSignOne hqD b₀ x=ftConcatCutSignOne hqD b₀ y
    unfold ftConcatCutSignOne
    refine Finset.prod_congr rfl fun br _=>?_
    have he:(fun i:Fin (9^L)=>x (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i)))) =
        fun i=>y (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i))) :=
      funext fun i=>hxy (finProdFinEquiv (br,i))
    rw [he]
  · intro x e
    exact ftConcatCutSignOne_displaced_phase hqD b₀ x e
  · intro P
    rw [hF P 0 (Nat.zero_le D)]
    rfl
  · intro P ℓ
    rw [hF P (ℓ.1+1) ℓ.2,hF P ℓ.1 ℓ.2.le]
    rw [abnCustomPrefix]
    rw [←bellPauliStringOp_eq_native_vec (fun j=>P (ℓ,j))]
    rfl
  · intro x
    rw [ftConcatSignedPsi,abnCustomPEPSVec,abnBellFamilyVec]
    refine Finset.sum_congr rfl fun P _=>?_
    rw [hF P D (le_refl D)]
    rfl

/-- Positive eigenvalue plus a ground vector survives an increase of the upper bound. -/
private theorem gapValue_mono {ι:Type} [Fintype ι] [DecidableEq ι] {H:Matrix ι ι ℂ}
    {A B:ℝ} (hAB:A≤B) (h:HasPositiveEigenvalueLE H A):HasPositiveEigenvalueLE H B := by
  obtain ⟨hz,hPSD,j,hj,hjA⟩:=h
  exact ⟨hz,hPSD,j,hj,hjA.trans hAB⟩

private theorem parentGap_mono {D L:ℕ} (W:EncodedSpectralCircuit D L) (hD:0<D) (δ:ℝ)
    {A B:ℝ} (hAB:A≤B) (h:W.ParentGapUpper hD δ A):W.ParentGapUpper hD δ B:=by
  refine ⟨gapValue_mono hAB h.1,?_⟩
  intro hIn hGate hi hg
  exact gapValue_mono hAB (h.2 hIn hGate hi hg)

/-- The affected block width, not the total number of checks, bounds the
actual positive eigenvalue, for the raw parent and all allowed rescalings. -/
theorem actualEncodedSpectralCircuit_local_spectrum (D L:ℕ)
    (hSched:29*L+6<D) (hD:0<D) {δ:ℝ} (hδ:0<δ) (hδ1:δ≤1)
    (hp:27*(D:ℝ)*δ^2≤1/144) :
    let W:=actualEncodedSpectralCircuit D L hSched
    W.SelectedPhaseEnergyUpper hD δ ((W.M:ℝ)*(4*(135*(D:ℝ)*δ^2)^L)) ∧
    W.ParentGapUpper hD δ ((W.M:ℝ)*(4*(135*(D:ℝ)*δ^2)^L)) := by
  let W:=actualEncodedSpectralCircuit D L hSched
  have hqD:ftConcatBlockExp L≤D:=by unfold ftConcatBlockExp;omega
  have hMem:6*L+1<D:=by omega
  let b₀:Fin (ftConcatR D L):=⟨0,by unfold ftConcatR;positivity⟩
  let s:=ftConcatCutSignOne hqD b₀
  let a:=ftConcatAncCount D L
  let layers:=ftConcatVerifierLayersL false D L
  let H:=abnHParent hD a layers δ
  let ψ:=ftConcatSignedPsi hqD s δ
  let B:=(ftConcatM L:ℝ)*(4*(135*(D:ℝ)*δ^2)^L)
  have hψ:IsUnitVec ψ:=isUnitVec_ftConcatSignedPsi hqD s (norm_ftConcatCutSignOne hqD b₀) δ
  have ho:∀ Φ,expVal H Φ=0→star Φ ⬝ᵥ ψ=0:=
    fun Φ hΦ=>ftConcatSignedPsi_one_orthogonal hqD b₀ hMem hD hδ hΦ
  have hPSD:H.PosSemidef:=posSemidef_of_expVal_nonneg _
    (conjTranspose_abnHParent hD _ _ (isWirePartitionLayer_ftConcatVerifierLayersL false D L) δ)
    (fun Φ=>expVal_abnHParent_nonneg hD _ _ (fun ℓ g hg=>
      (isWirePartitionLayer_ftConcatVerifierLayersL false D L ℓ).1 g hg) δ Φ)
  have hEnergy:expVal H ψ≤B:=expVal_ftConcatOneCut_parent_le hqD b₀ hMem hD hδ hδ1 hp
  refine ⟨⟨ψ,actual_selectedPhaseExcitation D L hSched hqD b₀ δ,hψ,ho,hEnergy,?_⟩,?_⟩
  · intro hInResc hGateResc hIn hGate
    exact expVal_ftConcatOneCut_rescaled_le hqD b₀ hMem hD hδ hp hInResc hGateResc hIn hGate
  · obtain ⟨i,hi,hiB⟩:=eigenvalue_le_of_orthogonal_unit H hPSD ψ hψ ho B hEnergy
    let w:Fin (ftConcatR D L)→Qubits (Fin (ftConcatCodeLen L)):=fun _ _=>0
    let φ:=ftConcatNoBasisPEPS hqD δ w
    have hφ:IsUnitVec φ:=isUnitVec_ftConcatNoBasisPEPS hqD δ w
    have hz:expVal H φ=0:=expVal_ftConcatNoBasisPEPS_zero hD hqD hδ w
    change HasPositiveEigenvalueLE H B ∧ _
    refine ⟨⟨⟨φ,hφ,hz⟩,hPSD,i,hi,hiB⟩,?_⟩
    intro hInResc hGateResc hIn hGate
    let Hresc:=abnRescaledHParent a layers hInResc hGateResc
    have hker:=abnRescaledHParent_nonneg_and_ker hD a layers δ hInResc hGateResc hIn hGate
    have hPSDr:Hresc.PosSemidef:=posSemidef_of_expVal_nonneg _
      (conjTranspose_rescaled hD a layers δ hInResc hGateResc hIn hGate) hker.1
    have hor:∀ Φ,expVal Hresc Φ=0→star Φ ⬝ᵥ ψ=0:=fun Φ hΦ=>ho Φ (hker.2 Φ hΦ)
    have her:expVal Hresc ψ≤B:=
      expVal_ftConcatOneCut_rescaled_le hqD b₀ hMem hD hδ hp hInResc hGateResc hIn hGate
    obtain ⟨j,hj,hjB⟩:=eigenvalue_le_of_orthogonal_unit Hresc hPSDr ψ hψ hor B her
    have hzr:expVal Hresc φ=0:=
      expVal_rescaled_valid_history_zero hD a
        (isWirePartitionLayer_ftConcatVerifierLayersL false D L) hδ
        (globalInitBasisBits_initValid hqD w) hInResc hGateResc hIn hGate
    exact ⟨⟨φ,hφ,hzr⟩,hPSDr,j,hj,hjB⟩

/-- Block-width overhead of order D^α is absorbed by the squared-logarithm
depth exponent at the matching concatenation level. -/
theorem eventual_matched_local_energy (c α:ℝ) (hc:0<c) (ha:0<α) :
    ∃ N:ℕ,65≤N ∧ ∀ D≥N,∀ (L M:ℕ),
      (D:ℝ)^α≤((2^(6*L):ℕ):ℝ)→(M:ℝ)≤1024*(D:ℝ)^α →
      (M:ℝ)*Real.exp (-c*(L:ℝ)*Real.log (D:ℝ))≤
        Real.exp (-(c*α/(12*Real.log 2))*(Real.log (D:ℝ))^2) := by
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  let A:=c*α/(6*Real.log 2)
  have hA:0<A:=by dsimp [A];positivity
  let T:=max 1 (2*(Real.log 1024+α)/A)
  obtain ⟨N,hN⟩:=exists_nat_gt (max 65 (Real.exp T))
  have h65:65≤N:=by exact_mod_cast (le_max_left (65:ℝ) _).trans hN.le
  refine ⟨N,h65,?_⟩
  intro D hD L M hLo hM
  let d:ℝ:=D
  have hd:0<d:=by change 0<(D:ℝ);exact_mod_cast (show 0<D by omega)
  have hT:T≤Real.log d:=by
    rw [←Real.log_exp T]
    exact Real.strictMonoOn_log.monotoneOn (show Real.exp T∈Set.Ioi 0 from Real.exp_pos _) hd
      ((le_max_right (65:ℝ) _).trans (hN.le.trans (by change (N:ℝ)≤(D:ℝ);exact_mod_cast hD)))
  have hlog1:1≤Real.log d:=(le_max_left _ _).trans hT
  have hlog0:0≤Real.log d:=by linarith
  have hLo' : α*Real.log d≤(6*Real.log 2)*(L:ℝ):=by
    have h:=Real.strictMonoOn_log.monotoneOn
      (show d^α∈Set.Ioi 0 from Real.rpow_pos_of_pos hd _)
      (show ((2^(6*L):ℕ):ℝ)∈Set.Ioi 0 by change 0<((2^(6*L):ℕ):ℝ);positivity) hLo
    rw [Real.log_rpow hd] at h
    push_cast at h
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hL : A*Real.log d≤c*(L:ℝ):=by
    dsimp [A]
    rw [show c*α/(6*Real.log 2)*Real.log d=(c*α*Real.log d)/(6*Real.log 2) by ring]
    apply (div_le_iff₀ (show 0<6*Real.log 2 by positivity)).2
    calc
      (c*α)*Real.log d = c*(α*Real.log d):=by ring
      _ ≤ c*((6*Real.log 2)*(L:ℝ)):=mul_le_mul_of_nonneg_left hLo' hc.le
      _ = _:=by ring
  have hL2:=mul_le_mul_of_nonneg_right hL hlog0
  have hlog1024:0≤Real.log 1024:=Real.log_nonneg (by norm_num)
  have hbig:2*(Real.log 1024+α)≤A*Real.log d:=by
    have h:2*(Real.log 1024+α)/A≤Real.log d:=(le_max_right _ _).trans hT
    simpa [mul_comm] using (div_le_iff₀ hA).1 h
  have hAbsorb:Real.log 1024+α*Real.log d≤(A/2)*(Real.log d)^2:=by
    have h1:=mul_le_mul_of_nonneg_left hlog1 hlog1024
    have h2:=mul_le_mul_of_nonneg_right hbig hlog0
    nlinarith
  calc
    _ ≤ 1024*d^α*Real.exp (-c*(L:ℝ)*Real.log d):=
      mul_le_mul_of_nonneg_right hM (by positivity)
    _ = Real.exp (Real.log 1024+α*Real.log d-c*(L:ℝ)*Real.log d):=by
      rw [Real.rpow_def_of_pos hd,mul_comm α (Real.log d)]
      rw [←Real.exp_log (by norm_num : (0:ℝ)<1024),←Real.exp_add,←Real.exp_add]
      congr 1;rw [Real.log_exp];ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have he:c*α/(12*Real.log 2)=A/2:=by dsimp [A];ring
      rw [he]
      nlinarith

theorem concatenatedSpectralBarrier : Claim.abn24_concatenated_parent_gap_upper_bound := by
  constructor
  · intro D L _hL hSched
    have hD:0<D:=by omega
    refine ⟨hD,actualEncodedSpectralCircuit D L hSched,?_⟩
    intro δ hδ hδ1 hp
    exact actualEncodedSpectralCircuit_local_spectrum D L hSched hD hδ hδ1 hp
  · intro C κ hC hκ δ hδ
    let c:ℝ:=(2*κ-1)/8
    have hc:0<c:=by dsimp [c];linarith
    obtain ⟨N₀,_,hU⟩:=uniformDepthBounds C κ hC hκ δ hδ
    obtain ⟨N₁,h65,hMacro⟩:=eventual_macroscopic_energy c hc
    let D₁:=max N₀ N₁
    have hD65:65≤D₁:=h65.trans (le_max_right _ _)
    have hLevel (D L:ℕ) (hD:D₁≤D) (hL:1≤L) :
        UniformDepthBounds D L (δ D) c := hU D ((le_max_left _ _).trans hD) L hL
    have hRaw (D L:ℕ) (hD:D₁≤D) (hL:1≤L) (hSched:29*L+6<D) (hpos:0<D) :
        let W:=actualEncodedSpectralCircuit D L hSched
        W.ParentGapUpper hpos (δ D) ((W.M:ℝ)*(4*(135*(D:ℝ)*(δ D)^2)^L)) :=
        (actualEncodedSpectralCircuit_local_spectrum D L hSched hpos
        (hδ D (by omega)).1 (hLevel D L hD hL).delta_one (hLevel D L hD hL).rectangle_small).2
    have hExp (D L:ℕ) (hD:D₁≤D) (hL:1≤L) (hSched:29*L+6<D) (hpos:0<D) :
        let W:=actualEncodedSpectralCircuit D L hSched
        W.ParentGapUpper hpos (δ D) ((W.M:ℝ)*Real.exp (-c*(L:ℝ)*Real.log (D:ℝ))) := by
      exact parentGap_mono _ hpos (δ D)
        (mul_le_mul_of_nonneg_left (hLevel D L hD hL).energy_bound (by positivity))
        (hRaw D L hD hL hSched hpos)
    refine ⟨D₁,hD65,?_,?_,?_⟩
    · intro D hD
      have h65D:=hD65.trans hD
      let L:=D/32
      have hL:1≤L:=by dsimp [L];omega
      have hSched:29*L+6<D:=by dsimp [L];omega
      have hpos:0<D:=by omega
      let W:=actualEncodedSpectralCircuit D L hSched
      have hm:W.M≤2^D:=by
        change ftConcatM L≤2^D
        unfold ftConcatM
        apply Nat.pow_le_pow_right (by decide)
        unfold ftConcatBlockExp
        omega
      refine ⟨hpos,W,parentGap_mono W hpos (δ D) ?_ (hExp D L hD hL hSched hpos)⟩
      have hh:=hMacro D ((le_max_right _ _).trans hD) W.M hm
      rw [show macroLevel D=L by simp [macroLevel,h65D,L]] at hh
      calc
        _ ≤ ((W.M+D*2^(D-1):ℕ):ℝ)*Real.exp (-c*(L:ℝ)*Real.log (D:ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right W.M _) (by positivity)
        _ ≤ _ := by
          convert hh using 1
          congr 1
          dsimp [c];ring
    · intro D L hD hL hSched
      have hpos:0<D:=by omega
      exact ⟨hpos,actualEncodedSpectralCircuit D L hSched,hRaw D L hD hL hSched hpos⟩
    · intro α ha hα
      obtain ⟨S,Dα,hDα,hAll,hMatch⟩:=matching_schedule_global C κ hC δ hδ D₁ (by omega) α ha hα
      obtain ⟨N,_,hMatched⟩:=eventual_matched_local_energy c α hc ha
      refine ⟨max Dα N,hDα.trans (le_max_left _ _),?_⟩
      intro D hD
      have hOld:Dα≤D:=(le_max_left _ _).trans hD
      have hCur:D₁≤D:=hDα.trans hOld
      obtain ⟨hL,hSched⟩:=hAll D hCur
      obtain ⟨hLo,hHi,hNoise⟩:=hMatch D hOld
      have hpos:0<D:=by omega
      let W:=actualEncodedSpectralCircuit D (S D) hSched
      have hMeq:W.M=2^(6*S D+4):=W.dimensions.1
      have hM:(W.M:ℝ)≤1024*(D:ℝ)^α:=by rw [hMeq];exact hHi
      refine ⟨S D,hpos,W,hL,hLo,hM,?_,?_⟩
      · rw [hMeq];exact hNoise
      · refine parentGap_mono W hpos (δ D) ?_ (hExp D (S D) hCur hL hSched hpos)
        have hh:=hMatched D ((le_max_right _ _).trans hD) (S D) W.M hLo hM
        convert hh using 1
        congr 1
        dsimp [c]
        ring

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
