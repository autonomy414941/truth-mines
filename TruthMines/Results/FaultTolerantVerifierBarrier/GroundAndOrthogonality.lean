module

public import TruthMines.Results.FaultTolerantVerifierBarrier.RowCut

/-! # Exact ground kernel and orthogonality of the cut state -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- The physical ground and cut states use the same shifted EPR Bell weights and
different, unitary, mid-circuit schedules. -/
def ftPEPS {D s k : ℕ} (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D)
    (B : ℕ) (cut : Bool) (δ : ℝ) : ABNVec (2 ^ D) D :=
  abnCustomPEPSVec (ftGlobalMat hk hqD B cut) δ (outKet 0)

theorem ftPEPS_false_eq {D s k : ℕ} (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D)
    (B : ℕ) (δ : ℝ) :
    ftPEPS hk hqD B false δ =
      abnPEPSVec (ftVerifierLayers D s k hk hqD) δ (outKet 0) := by
  rfl

theorem isUnitVec_ftPEPS {D s k : ℕ} (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D)
    (B : ℕ) (cut : Bool) (δ : ℝ) : IsUnitVec (ftPEPS hk hqD B cut δ) := by
  apply isUnitVec_abnBellFamilyVec
  intro P
  exact isUnitVec_abnCustomPrefix (ftGlobalMat_unitary hk hqD B cut) P D (le_refl D)
    (isUnitVec_zeroOutKet (2 ^ D))

theorem outKet_zero_initValid (n : ℕ) :
    ABNInitValid n (outKet (0 : ABNOut n)) := by
  intro x hx
  obtain ⟨j, _, hj⟩ := hx
  have h : x ≠ 0 := fun heq => hj (congrFun heq j)
  simp [outKet, h]

theorem expVal_ftPEPS_ground_eq_zero {D s k : ℕ} (hD : 0 < D)
    (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    expVal (abnHParent hD (2 ^ D) (ftVerifierLayers D s k hk hqD) δ)
      (ftPEPS hk hqD B false δ) = 0 := by
  rw [ftPEPS_false_eq]
  exact expVal_abnHParent_abnPEPSVec_eq_zero hD (2 ^ D)
    (isWirePartitionLayer_ftVerifierLayers D s k hk hqD) hδ (outKet_zero_initValid _)

theorem abnCustomPrefix_smul {n D : ℕ} (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (P : Fin D × Fin n → ABNBellLabel) (t : ℕ) (ht : t ≤ D) (a : ℂ) (v : ABNOut n → ℂ) :
    abnCustomPrefix W P t ht (a • v) = a • abnCustomPrefix W P t ht v := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [abnCustomPrefix, ih (Nat.le_of_succ_le ht), Matrix.mulVec_smul]

theorem abnPEPSVec_smul {n D : ℕ} (L : Fin D → List (ABNTwoQubitGate n))
    (δ : ℝ) (a : ℂ) (v : ABNOut n → ℂ) :
    abnPEPSVec L δ (a • v) = a • abnPEPSVec L δ v := by
  funext x
  simp only [abnPEPSVec, abnCustomPEPSVec, abnBellFamilyVec, abnCustomPrefix_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem ftPEPS_ground_kernel {D s k : ℕ} (hD : 0 < D)
    (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D) (B : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (Φ : ABNVec (2 ^ D) D)
    (hΦ : expVal (abnHParent hD (2 ^ D) (ftVerifierLayers D s k hk hqD) δ) Φ = 0) :
    ∃ a : ℂ, Φ = a • ftPEPS hk hqD B false δ := by
  obtain ⟨ξ, hξ, rfl⟩ := exists_initValid_of_expVal_abnHParent_eq_zero hD (2 ^ D)
    (isWirePartitionLayer_ftVerifierLayers D s k hk hqD) hδ hΦ
  refine ⟨ξ 0, ?_⟩
  rw [ftPEPS_false_eq, ← abnPEPSVec_smul]
  congr 1
  exact abnInitValid_eq_smul_outKet_zero hξ

theorem ftPEPS_region_weight {D s k : ℕ} (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D)
    (B : ℕ) (cut : Bool) (δ : ℝ) (A : Finset (Fin D × Fin (2 ^ D))) (P : A → ABNBellLabel) :
    expVal (abnRegionBellProj A P) (ftPEPS hk hqD B cut δ) =
      (δ ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
      (1 + 3 * δ ^ 2) ^ A.card := by
  apply expVal_abnRegionBellProj_abnBellFamilyVec
  intro Q
  exact isUnitVec_abnCustomPrefix (ftGlobalMat_unitary hk hqD B cut) Q D (le_refl D)
    (isUnitVec_zeroOutKet (2 ^ D))

theorem ftPEPS_HLow {D s k : ℕ} (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D)
    (B : ℕ) (δ : ℝ) (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ) :
    expVal (abnHLow regions τ) (ftPEPS hk hqD B true δ) =
      expVal (abnHLow regions τ) (ftPEPS hk hqD B false δ) ∧
    ((∀ A ∈ regions, 6 * δ ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) →
      0 ≤ expVal (abnHLow regions τ) (ftPEPS hk hqD B true δ) ∧
      expVal (abnHLow regions τ) (ftPEPS hk hqD B true δ) ≤ (8 / 9 : ℝ) ^ τ) := by
  apply expVal_abnHLow_abnBellFamilyVec
  all_goals
    intro Q
    apply isUnitVec_abnCustomPrefix (ftGlobalMat_unitary hk hqD B _) Q D (le_refl D)
    exact isUnitVec_zeroOutKet _

theorem abnCustomPrefix_congr {n D : ℕ} {W V : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ}
    (P : Fin D × Fin n → ABNBellLabel) (t : ℕ) (ht : t ≤ D) (v : ABNOut n → ℂ)
    (h : ∀ i : Fin D, i.1 < t → W i = V i) :
    abnCustomPrefix W P t ht v = abnCustomPrefix V P t ht v := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [abnCustomPrefix, h ⟨t,ht⟩ (Nat.lt_succ_self t),
        ih (Nat.le_of_succ_le ht) (fun i hi => h i (by omega))]

private theorem dotProduct_unitary_mulVec {n : ℕ} {M : Matrix (ABNOut n) (ABNOut n) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (ABNOut n) ℂ) (u v : ABNOut n → ℂ) :
    star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = star u ⬝ᵥ v := by
  have hu : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]

/-- Inner products of prefixes cease changing after the two unitary schedules agree. -/
theorem dotProduct_abnCustomPrefix_common_suffix {n D : ℕ}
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

/-- The dot product of two tensors factors over the canonical block slicing. -/
theorem dotProduct_prod_blockSlice {q p : ℕ} (hpq : p ≤ q)
    (u v : Fin (2 ^ (q - p)) → TreeBits p → ℂ) :
    star (fun y : ABNOut (2 ^ q) => ∏ r, u r (blockSlice hpq y r)) ⬝ᵥ
      (fun y => ∏ r, v r (blockSlice hpq y r)) =
      ∏ r, star (u r) ⬝ᵥ v r := by
  simp only [dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Equiv.sum_comp (outBlockEquiv hpq).symm]
  have hfun : ∀ y : Fin (2 ^ (q-p)) → TreeBits p,
      (∏ r, star (u r (blockSlice hpq ((outBlockEquiv hpq).symm y) r)) *
        v r (blockSlice hpq ((outBlockEquiv hpq).symm y) r)) =
      ∏ r, star (u r (y r)) * v r (y r) := by
    intro y
    refine Finset.prod_congr rfl fun r _ => ?_
    have hh : blockSlice hpq ((outBlockEquiv hpq).symm y) r = y r :=
      congrFun ((outBlockEquiv hpq).apply_symm_apply y) r
    rw [hh]
  rw [Finset.sum_congr rfl fun y _ => hfun y, ← Fintype.prod_sum (fun r x => star (u r x) * v r x)]

private theorem ftSubRowMat_false_active {D s k : ℕ} (hk : 1 ≤ k) (B : ℕ)
    (sr : Fin (2 ^ (ftBlockExp s k - k))) (ha : sr.1 < 3 ^ s) (i : Fin D) (hi : i.1 ≤ k+1) :
    ftSubRowMat hk B false sr i = blockLayerUnitary k hk i.1 := by
  simp only [ftSubRowMat, Bool.false_eq_true, false_and, if_false, stage1to3SubRowFamily, ha, if_true,
    activeSubRowSchedule, blockLayerUnitary, abnLayerUnitary]
  split_ifs with h
  · rfl
  · have heq : i.1 = k+1 := by omega
    rw [heq]
    simp [blockLayerGates]
  · omega

theorem ftSubRowPrefix_mem_false {D s k : ℕ} (hk : 1 ≤ k) (B : ℕ)
    (sr : Fin (2 ^ (ftBlockExp s k - k))) (ha : sr.1 < 3 ^ s)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) (hD : k+2 ≤ D) :
    abnCustomPrefix (ftSubRowMat hk B false sr) P (k+2) hD (outKet 0) =
      blockBellCircuitVec k hk (k+2) (fun loc => P (⟨loc.1, loc.1.2.trans_le hD⟩, loc.2)) := by
  rw [abnCustomPrefix_congr (V := fun i => blockLayerUnitary k hk i.1) P _ hD _
    (fun i hi => ftSubRowMat_false_active hk B sr ha i (by omega))]
  have hp : ∀ (t : ℕ) (ht : t ≤ D),
      abnCustomPrefix (fun i => blockLayerUnitary k hk i.1) P t ht (outKet 0) =
        blockPrefixVec D k hk P t ht := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih => intro ht; simp only [abnCustomPrefix, blockPrefixVec, ih]
  rw [hp, blockPrefixVec_eq_blockBellCircuitVec]

theorem ftSubRowPrefix_mem_true {D s k : ℕ} (hk : 1 ≤ k) (B : ℕ)
    (sr : Fin (2 ^ (ftBlockExp s k - k)))
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) (hD : k+2 ≤ D) :
    abnCustomPrefix (ftSubRowMat hk B true sr) P (k+2) hD (outKet 0) =
      Matrix.diagonal (ftSubRowCutSign s k B sr) *ᵥ
        abnCustomPrefix (ftSubRowMat hk B false sr) P (k+2) hD (outKet 0) := by
  change abnCustomPrefix _ _ ((k+1)+1) _ _ = _
  have hpre : abnCustomPrefix (ftSubRowMat hk B true sr) P (k+1) (by omega) (outKet 0) =
      abnCustomPrefix (ftSubRowMat hk B false sr) P (k+1) (by omega) (outKet 0) := by
    apply abnCustomPrefix_congr
    intro i hi
    simp [ftSubRowMat, show i.1 ≠ k+1 by omega]
  change ftSubRowMat hk B true sr ⟨k+1,hD⟩ *ᵥ
      (bellPauliStringOp (fun j => P (⟨k+1,hD⟩,j)) *ᵥ
        abnCustomPrefix (ftSubRowMat hk B true sr) P (k+1) (by omega) (outKet 0)) =
    Matrix.diagonal (ftSubRowCutSign s k B sr) *ᵥ
      (ftSubRowMat hk B false sr ⟨k+1,hD⟩ *ᵥ
        (bellPauliStringOp (fun j => P (⟨k+1,hD⟩,j)) *ᵥ
          abnCustomPrefix (ftSubRowMat hk B false sr) P (k+1) (by omega) (outKet 0)))
  rw [hpre]
  have hstep : ftSubRowMat (D := D) hk B true sr ⟨k+1,hD⟩ =
      Matrix.diagonal (ftSubRowCutSign s k B sr) := by simp [ftSubRowMat]
  have hid : ftSubRowMat (D := D) hk B false sr ⟨k+1,hD⟩ = 1 := by
    have hgate : abnLayerUnitary (topStrideGates k hk gateId2) = 1 := by
      unfold abnLayerUnitary
      rw [prod_map_abnGateUnitary_topStrideGates, abnGateUnitary_topRootGate_gateId2]
    simp only [ftSubRowMat, Bool.false_eq_true, false_and, if_false, stage1to3SubRowFamily, activeSubRowSchedule,
      show ¬k+1 ≤ k by omega, if_false, if_true, Fin.val_mk]
    split_ifs <;> exact hgate
  rw [hstep, hid, Matrix.one_mulVec]

theorem dotProduct_ftLocalPrefix_mem {D s k B : ℕ} (hk : 1 ≤ k) (hB : 2*B+2 ≤ (k+1)/2)
    (P : Fin D × Fin (2 ^ ftBlockExp s k) → ABNBellLabel) (hD : k+2 ≤ D) :
    star (abnCustomPrefix (ftLocalMat (s := s) hk B false) P (k+2) hD (outKet 0)) ⬝ᵥ
      abnCustomPrefix (ftLocalMat (s := s) hk B true) P (k+2) hD (outKet 0) = 0 := by
  rw [ftLocalPrefix_prod hk B false P _ hD (by omega),
    ftLocalPrefix_prod hk B true P _ hD (by omega), dotProduct_prod_blockSlice]
  let r : Fin (2 ^ (ftBlockExp s k - k)) := ⟨0, by positivity⟩
  have ha : r.1 < 3 ^ s := by dsimp [r]; positivity
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  rw [ftSubRowPrefix_mem_true hk B r _ hD, ftSubRowPrefix_mem_false hk B r ha _ hD]
  have hs : ftSubRowCutSign s k B r = fun y => (treeCutSign B y : ℂ) := by
    funext y; simp [ftSubRowCutSign, ha]
  rw [hs]
  exact
    dotProduct_blockBellCircuitVec_cut hk (show k+1 ≤ k+2 by omega) hB
      (fun loc => P (⟨loc.1, loc.1.2.trans_le hD⟩, mkWire (hk_le_ftBlockExp s k) r loc.2))

theorem dotProduct_ftPEPS {D s k B : ℕ} (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D)
    (hB : 2*B+2 ≤ (k+1)/2) (hD : k+2 ≤ D) (δ : ℝ) :
    star (ftPEPS hk hqD B false δ) ⬝ᵥ ftPEPS hk hqD B true δ = 0 := by
  unfold ftPEPS abnCustomPEPSVec
  rw [dotProduct_abnBellFamilyVec]
  refine Finset.sum_eq_zero fun P _ => ?_
  have heq : ∀ i : Fin D, k+2 ≤ i.1 → i.1 < D →
      ftGlobalMat hk hqD B false i = ftGlobalMat hk hqD B true i := by
    intro i hi _
    simp [ftGlobalMat, show i.1 ≠ k+1 by omega]
  rw [dotProduct_abnCustomPrefix_common_suffix (ftGlobalMat_unitary hk hqD B false) P
    (outKet 0) (outKet 0) (k+2) D hD (le_refl D) heq,
    ftGlobalPrefix_prod hk hqD B false P _ hD, ftGlobalPrefix_prod hk hqD B true P _ hD,
    dotProduct_prod_blockSlice]
  have hprod : (∏ r : Fin (2 ^ (D-ftBlockExp s k)),
      star (abnCustomPrefix (ftLocalMat (s := s) hk B false)
        (fun loc => P (loc.1, mkWire hqD r loc.2)) (k+2) hD (outKet 0)) ⬝ᵥ
      abnCustomPrefix (ftLocalMat (s := s) hk B true)
        (fun loc => P (loc.1, mkWire hqD r loc.2)) (k+2) hD (outKet 0)) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by positivity⟩)
      (dotProduct_ftLocalPrefix_mem hk hB _ hD)
  rw [hprod, mul_zero]

end

end TruthMines.Results.FaultTolerantVerifierBarrier
