module

public import TruthMines.Results.FaultTolerantVerifierBarrier.CutEnergy

/-! # Fault-free row cones in the cut and ground output circuits -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

def ftBit (cut : Bool) : Fin 2 := if cut then 1 else 0

def ftCutPhase (k B : ℕ) (cut : Bool) : ℂ :=
  if cut then (treeCutSign B (0 : TreeBits k) : ℂ) else 1

theorem norm_ftCutPhase (k B : ℕ) (cut : Bool) : ‖ftCutPhase k B cut‖ = 1 := by
  unfold ftCutPhase
  split_ifs
  · rcases treeCutSign_eq_one_or_neg_one B (0 : TreeBits k) with h|h <;> simp [h]
  · simp

theorem diagonal_treeCutSign_mulVec_ghzPhase {k B : ℕ} (hk : 1≤k) (hB : 2*B+2≤(k+1)/2) :
    Matrix.diagonal (fun y : TreeBits k => (treeCutSign B y : ℂ)) *ᵥ ghzPhaseVec k 0 =
      (treeCutSign B (0 : TreeBits k) : ℂ) • ghzPhaseVec k 1 := by
  have hc := treeCutSign_compl hk hB (0 : TreeBits k)
  simp only [zero_add] at hc
  funext y
  simp only [Matrix.mulVec_diagonal, ghzPhaseVec, Pi.smul_apply, smul_eq_mul]
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  simp only [if_true, h01, if_false, ghzPlusVec, ghzMinusVec, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.sub_apply, outKet]
  by_cases h0 : y=0
  · subst y
    simp [(onesBits_ne_zero k).symm]
  · by_cases h1 : y=onesBits k
    · subst y
      simp [onesBits_ne_zero k, hc]
    · simp [h0,h1]

/-- An active row on which every Bell label is the identity exits the encoder, cut,
and inverse encoder in the specified logical bit, with an irrelevant unit phase. -/
theorem ftSubRowPrefix_faultFree {D s k B : ℕ} (hk : 1≤k) (hB : 2*B+2≤(k+1)/2)
    (hD : 2*k+3≤D) (cut : Bool)
    (r : Fin (2^(ftBlockExp s k-k))) (hr : r.1<3^s)
    (P : Fin D × Fin (2^k) → ABNBellLabel)
    (hP : ∀ i : Fin D, i.1<2*k+3 → ∀ u, P (i,u)=.bI) :
    abnCustomPrefix (ftSubRowMat hk B cut r) P (2*k+3) hD (outKet 0) =
      ftCutPhase k B cut • outKet (rowRootBits k (ftBit cut)) := by
  let W := ftSubRowMat (D:=D) hk B cut r
  have hstep (t : ℕ) (ht : t+1≤2*k+3) :
      abnCustomPrefix W P (t+1) (ht.trans hD) (outKet 0) =
        W ⟨t,ht.trans hD⟩ *ᵥ abnCustomPrefix W P t (by omega) (outKet 0) := by
    change W ⟨t,ht.trans hD⟩ *ᵥ (bellPauliStringOp (fun u => P (⟨t,ht.trans hD⟩,u)) *ᵥ _) = _
    have hi : ∀ u, P (⟨t,ht.trans hD⟩,u)=.bI := hP _ (show t<2*k+3 by omega)
    rw [show (fun u => P (⟨t,ht.trans hD⟩,u)) = fun _ => ABNBellLabel.bI from funext hi,
      bellPauliStringOp_bI, Matrix.one_mulVec]
  have hprep : ∀ t (ht : t≤k+1),
      abnCustomPrefix W P t (by omega) (outKet 0) = rowPrepMat k hk t *ᵥ outKet 0 := by
    intro t
    induction t with
    | zero => intro _; simp [abnCustomPrefix,rowPrepMat]
    | succ t ih =>
      intro ht
      rw [hstep t (by omega), ih (by omega), rowPrepMat.eq_2, Matrix.mulVec_mulVec]
      have hw : W ⟨t,by omega⟩ = abnLayerUnitary (blockLayerGates k hk t) := by
        simp [W,ftSubRowMat,stage1to3SubRowFamily,hr,activeSubRowSchedule,
          show ¬t=k+1 by omega,show t≤k by omega]
      rw [hw]
  have h0 : rowRootBits k 0 = 0 := by simp [rowRootBits]
  have hghz : rowPrepMat k hk (k+1) *ᵥ outKet 0 = ghzPhaseVec k 0 := by
    rw [← h0, rowPrepMat_mulVec_rowRootBits]
  have hmem : abnCustomPrefix W P (k+2) (by omega) (outKet 0) =
      ftCutPhase k B cut • ghzPhaseVec k (ftBit cut) := by
    change abnCustomPrefix W P ((k+1)+1) _ _ = _
    rw [hstep (k+1) (by omega), hprep (k+1) (le_refl _),hghz]
    cases cut
    · have hw : ftSubRowMat (D := D) hk B false r ⟨k+1,by omega⟩ = 1 := by
        have hid : abnLayerUnitary (topStrideGates k hk gateId2) = 1 := by
          unfold abnLayerUnitary
          rw [prod_map_abnGateUnitary_topStrideGates, abnGateUnitary_topRootGate_gateId2]
        simp [ftSubRowMat,stage1to3SubRowFamily,hr,activeSubRowSchedule,
          show ¬k+1≤k by omega,hid]
      change ftSubRowMat hk B false r ⟨k+1,by omega⟩ *ᵥ ghzPhaseVec k 0 = _
      rw [hw,Matrix.one_mulVec]
      simp [ftCutPhase,ftBit]
    · change ftSubRowMat hk B true r ⟨k+1,by omega⟩ *ᵥ ghzPhaseVec k 0 = _
      simp only [ftSubRowMat,Fin.val_mk,true_and,if_true,ftBit,ftCutPhase]
      have hsign : ftSubRowCutSign s k B r = fun y => (treeCutSign B y : ℂ) := by
        funext y; simp [ftSubRowCutSign,hr]
      rw [hsign,diagonal_treeCutSign_mulVec_ghzPhase hk hB]
  have huncomp : ∀ m (hm : m≤k+1),
      abnCustomPrefix W P ((k+2)+m) (by omega) (outKet 0) =
        ftCutPhase k B cut • (rowPrepMat k hk (k+1-m) *ᵥ outKet (rowRootBits k (ftBit cut))) := by
    intro m
    induction m with
    | zero =>
        intro _
        change abnCustomPrefix W P (k+2) _ _ = _
        rw [Nat.sub_zero,hmem,rowPrepMat_mulVec_rowRootBits]
    | succ m ih =>
        intro hm
        have hadd : (k+2)+(m+1)=((k+2)+m)+1 := by omega
        change abnCustomPrefix W P (((k+2)+m)+1) _ _ = _
        rw [hstep ((k+2)+m) (by omega),ih (by omega),Matrix.mulVec_smul]
        have hw : W ⟨(k+2)+m,by omega⟩ =
            abnLayerUnitary ((blockLayerGates k hk (k-m)).reverse) := by
          simp [W,ftSubRowMat,stage1to3SubRowFamily,hr,activeSubRowSchedule,
            show ¬(k+2)+m≤k by omega,show ¬(k+2)+m=k+1 by omega,
            show 2*k+2-((k+2)+m)=k-m by omega]
        have hm1 : k+1-m=(k-m)+1 := by omega
        have hm2 : k+1-(m+1)=k-m := by omega
        rw [hw,hm1,hm2,rowPrepMat.eq_2,Matrix.mulVec_mulVec,← Matrix.mul_assoc,
          abnLayerUnitary_reverse_mul_self _ (isHermitianUnitaryGate_blockLayerGates k hk (k-m)),one_mul]
  have hh := huncomp (k+1) (le_refl _)
  have htot : (k+2)+(k+1)=2*k+3 := by omega
  have htEq (t t' : ℕ) (ht : t≤D) (ht' : t'≤D) (h : t=t') :
      abnCustomPrefix W P t ht (outKet 0) = abnCustomPrefix W P t' ht' (outKet 0) := by
    subst t'
    rfl
  rw [← htEq _ _ _ hD htot]
  simpa [rowPrepMat] using hh

/-- Diagonal multiplication introduces no new basis support. -/
private theorem bitAtWire_diagonal {m : ℕ} {w : Fin m} {z : Fin 2}
    (f : ABNOut m → ℂ) {v : ABNOut m → ℂ} (h : BitAtWire w z v) :
    BitAtWire w z (Matrix.diagonal f *ᵥ v) := by
  intro y hy
  simp [Matrix.mulVec_diagonal,h y hy]

theorem bitAtWire_localLeaderWire_cut_at_copy {D s k B : ℕ} (hk : 1≤k)
    (hB : 2*B+2≤(k+1)/2) (hD : 2*k+3≤D) (cut : Bool)
    (P : Fin D × Fin (2^ftBlockExp s k) → ABNBellLabel) (a : Fin (3^s))
    (hrow : ∀ i : Fin D, i.1<2*k+3 → ∀ c : Fin (2^k),
      P (i,mkWire (hk_le_ftBlockExp s k) (activeSubRow s k a) c)=.bI) :
    BitAtWire (localLeaderWire s k a) (ftBit cut)
      (abnCustomPrefix (ftLocalMat (s:=s) hk B cut) P (2*k+3) hD (outKet 0)) := by
  rw [ftLocalPrefix_prod hk B cut _ _ hD (le_refl _)]
  intro y hy
  apply Finset.prod_eq_zero (Finset.mem_univ (activeSubRow s k a))
  rw [ftSubRowPrefix_faultFree hk hB hD cut _ a.2 _ hrow,Pi.smul_apply,smul_eq_mul]
  have hbit : rowRootBits k (ftBit cut) (shorColZero k) = ftBit cut := by
    cases cut <;> simp [ftBit,rowRootBits,singleBit]
  have hne : (blockSlice (hk_le_ftBlockExp s k) y (activeSubRow s k a)) (shorColZero k) ≠ ftBit cut := hy
  rw [bitAtWire_outKet hbit _ hne,mul_zero]

/-- The rep wire is a deterministic ground/cut bit whenever its own row cone is fault-free;
arbitrary faults on other rows and throughout the later reversible decoder are allowed. -/
theorem bitAtWire_localRepWire_cut_faultFree_cone {D s k B : ℕ} (hk : 1≤k)
    (hB : 2*B+2≤(k+1)/2) (hDepth : 2*k+4+7*s≤D) (cut : Bool)
    (P : Fin D × Fin (2^ftBlockExp s k) → ABNBellLabel) (a : Fin (3^s))
    (hCone : ∀ i : Fin D, ∀ w ∈ rowConeSet s k a, P (i,w)=.bI) :
    BitAtWire (localRepWire s k a) (ftBit cut)
      (abnCustomPrefix (ftLocalMat (s:=s) hk B cut) P D (le_refl D) (outKet 0)) := by
  let W := ftLocalMat (D:=D) (s:=s) hk B cut
  have hPreserve (i : Fin D) (hi : i.1≠2*k+3) (z : Fin 2)
      (v : ABNOut (2^ftBlockExp s k) → ℂ) (hv : BitAtWire (localRepWire s k a) z v) :
      BitAtWire (localRepWire s k a) z (W i *ᵥ v) := by
    unfold W ftLocalMat
    split_ifs
    · exact bitAtWire_diagonal _ hv
    · exact bitAtWire_abnLayerUnitary (repWire_idle_or_disjoint_of_ne_copy s k hk a hi) hv
  have hrep_pre : ∀ t (ht : t≤2*k+3),
      BitAtWire (localRepWire s k a) 0
        (abnCustomPrefix W P t (by omega) (outKet 0)) := by
    intro t
    induction t with
    | zero => intro _; exact bitAtWire_outKet rfl
    | succ t ih =>
        intro ht
        change BitAtWire _ 0 (W ⟨t,by omega⟩ *ᵥ
          (bellPauliStringOp (fun w => P (⟨t,by omega⟩,w)) *ᵥ
            abnCustomPrefix W P t (by omega) (outKet 0)))
        apply hPreserve _ (by dsimp; omega)
        exact bitAtWire_bellPauliStringOp (hCone _ _ (mem_rowConeSet_rep s k a)) (ih (by omega))
  have hlead_pre := bitAtWire_localLeaderWire_cut_at_copy hk hB (show 2*k+3≤D by omega)
    cut P a (fun i _ c => hCone i _ (mem_rowConeSet_active s k a c))
  have hafter_copy : BitAtWire (localRepWire s k a) (ftBit cut)
      (abnCustomPrefix W P (2*k+4) (by omega) (outKet 0)) := by
    let i : Fin D := ⟨2*k+3,by omega⟩
    let v_pre := bellPauliStringOp (fun w => P (i,w)) *ᵥ
      abnCustomPrefix W P (2*k+3) (by omega) (outKet 0)
    have hrep0 : BitAtWire (localRepWire s k a) 0 v_pre :=
      bitAtWire_bellPauliStringOp (hCone i _ (mem_rowConeSet_rep s k a)) (hrep_pre _ (le_refl _))
    have hleader : BitAtWire (localLeaderWire s k a) (ftBit cut) v_pre :=
      bitAtWire_bellPauliStringOp (hCone i _ (mem_rowConeSet_active s k a (shorColZero k))) hlead_pre
    have hw : W i = abnLayerUnitary (repCopyLayer s k) := by
      have h1 : ¬ 2*k+3≤k := by omega
      have h2 : ¬ 2*k+3=k+1 := by omega
      have h3 : ¬ 2*k+3≤2*k+2 := by omega
      simp [W,i,ftLocalMat,ftBlockLayerNat,h1,h2,h3]
    change BitAtWire _ _ (W i *ᵥ v_pre)
    rw [hw,vec_eq_sum_abnBasisKet v_pre]
    have hsum_mv :
        abnLayerUnitary (repCopyLayer s k) *ᵥ (∑ x, v_pre x • abnBasisKet x) =
          ∑ x, v_pre x • (abnLayerUnitary (repCopyLayer s k) *ᵥ abnBasisKet x) := by
      classical
      have hrec : ∀ S : Finset (ABNOut (2 ^ ftBlockExp s k)),
          abnLayerUnitary (repCopyLayer s k) *ᵥ (∑ x ∈ S, v_pre x • abnBasisKet x) =
            ∑ x ∈ S, v_pre x • (abnLayerUnitary (repCopyLayer s k) *ᵥ abnBasisKet x) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
            rw [Finset.sum_insert hx, Matrix.mulVec_add, Matrix.mulVec_smul, ih, Finset.sum_insert hx]
      exact hrec Finset.univ
    rw [hsum_mv]
    simp_rw [abnLayerUnitary_repCopyLayer_mulVec_abnBasisKet]
    intro y hy
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    by_cases hxl : x (localLeaderWire s k a) = ftBit cut
    · by_cases hxr : x (localRepWire s k a) = 0
      · have hz : applyRepCopyBits s k x (localRepWire s k a) = ftBit cut := by
          rw [applyRepCopyBits_localRepWire,hxl,hxr,add_zero]
        rw [show abnBasisKet (applyRepCopyBits s k x) y = 0 from bitAtWire_outKet hz y hy,mul_zero]
      · rw [hrep0 x hxr,zero_mul]
    · rw [hleader x hxl,zero_mul]
  have hpost : ∀ t (ht : t≤D), 2*k+4≤t →
      BitAtWire (localRepWire s k a) (ftBit cut) (abnCustomPrefix W P t ht (outKet 0)) := by
    intro t
    induction t with
    | zero => intro _ h; omega
    | succ t ih =>
        intro ht h
        by_cases heq : t+1=2*k+4
        · have hh : t=2*k+3 := by omega
          subst t
          exact hafter_copy
        · change BitAtWire _ _ (W ⟨t,ht⟩ *ᵥ
            (bellPauliStringOp (fun w => P (⟨t,ht⟩,w)) *ᵥ abnCustomPrefix W P t (by omega) (outKet 0)))
          exact hPreserve _ (by dsimp; omega) _ _ (bitAtWire_bellPauliStringOp
            (hCone _ _ (mem_rowConeSet_rep s k a)) (ih (by omega) (by omega)))
  exact hpost D (le_refl _) (by omega)

private theorem ftSubRowPrefix_idle_faultFree {D s k B : ℕ} (hk : 1≤k)
    (hD : 2*k+3≤D) (cut : Bool)
    (r : Fin (2^(ftBlockExp s k-k))) (hr : ¬r.1<3^s)
    (P : Fin D × Fin (2^k) → ABNBellLabel)
    (hP : ∀ i u, P (i,u)=.bI) :
    abnCustomPrefix (ftSubRowMat hk B cut r) P (2*k+3) hD (outKet 0) = outKet 0 := by
  have hw (i : Fin D) : ftSubRowMat hk B cut r i = 1 := by
    unfold ftSubRowMat
    split_ifs
    · have hsign : ftSubRowCutSign s k B r = fun _ => 1 := by
        funext y; simp [ftSubRowCutSign,hr]
      rw [hsign]
      exact Matrix.diagonal_one
    · simp only [stage1to3SubRowFamily,hr,if_false]
      unfold abnLayerUnitary
      rw [prod_map_abnGateUnitary_topStrideGates,abnGateUnitary_topRootGate_gateId2]
  have h : ∀ (t : ℕ) (ht : t≤D),
      abnCustomPrefix (ftSubRowMat hk B cut r) P t ht (outKet 0) = outKet 0 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        simp only [abnCustomPrefix,hw,Matrix.one_mulVec,ih]
        rw [show (fun u => P (⟨t,ht⟩,u))=fun _=>ABNBellLabel.bI from funext (hP _),
          bellPauliStringOp_bI,Matrix.one_mulVec]
  exact h _ hD

/-- With no Bell faults on a block, both its acceptance bit and every repetition bit
are deterministically the selected logical value. -/
theorem ftLocalPrefix_faultFree {D s k B : ℕ} (hk : 1≤k) (hB : 2*B+2≤(k+1)/2)
    (hDepth : 2*k+4+7*s≤D) (cut : Bool)
    (P : Fin D × Fin (2^ftBlockExp s k) → ABNBellLabel)
    (hP : ∀ i u, P (i,u)=.bI) :
    ∃ (a : ℂ) (y : ABNOut (2^ftBlockExp s k)),
      abnCustomPrefix (ftLocalMat (s:=s) hk B cut) P D (le_refl D) (outKet 0) = a • outKet y ∧
      y (localAccWire s k)=ftBit cut ∧ ∀ j : Fin (3^s), y (localRepWire s k j)=ftBit cut := by
  let W := ftLocalMat (D:=D) (s:=s) hk B cut
  let α := fun r : Fin (2^(ftBlockExp s k-k)) =>
    if r.1 < 3^s then ftCutPhase k B cut else 1
  let y₀ := leaderRowBits s k (fun _ => ftBit cut)
  have hpre : abnCustomPrefix W P (2*k+3) (by omega) (outKet 0) =
      (∏ r, α r) • outKet y₀ := by
    rw [ftLocalPrefix_prod hk B cut _ _ (by omega) (le_refl _)]
    funext y
    rw [outKet_eq_prod_blockSlice (hk_le_ftBlockExp s k) y₀]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hs : blockSlice (hk_le_ftBlockExp s k) y₀ r =
        if r.1 < 3^s then rowRootBits k (ftBit cut) else 0 := by
      have hh := congrFun ((outBlockEquiv (hk_le_ftBlockExp s k)).apply_symm_apply
        (fun sr => if h : sr.1 < 3^s then rowRootBits k ((fun _ : Fin (3^s) => ftBit cut) ⟨sr.1,h⟩) else 0)) r
      change blockSlice (hk_le_ftBlockExp s k) y₀ r =
        (if h : r.1 < 3^s then rowRootBits k ((fun _ : Fin (3^s) => ftBit cut) ⟨r.1,h⟩) else 0) at hh
      by_cases h : r.1 < 3^s
      · rw [dif_pos h] at hh
        simpa only [if_pos h] using hh
      · rw [dif_neg h] at hh
        simpa only [if_neg h] using hh
    rw [hs]
    by_cases hr : r.1 < 3^s
    · rw [ftSubRowPrefix_faultFree hk hB (by omega) cut r hr _ (fun i _ c => hP i _)]
      simp [α,hr]
    · rw [ftSubRowPrefix_idle_faultFree hk (by omega) cut r hr _ (fun i c => hP i _)]
      simp [α,hr]
  let L := fun i : Fin D => ftBlockLayerNat s k hk i.1
  have hpost : ∀ m (hm : 2*k+3+m≤D),
      abnCustomPrefix W P (2*k+3+m) hm (outKet 0) =
        abnCircuitRangeApply L (2*k+3) m ((∏ r, α r) • outKet y₀) := by
    intro m
    induction m with
    | zero =>
        intro _
        change abnCustomPrefix W P (2*k+3) _ _ = _
        rw [hpre]
        simp [abnCircuitRangeApply]
    | succ m ih =>
        intro hm
        change W ⟨2*k+3+m,hm⟩ *ᵥ
          (bellPauliStringOp (fun u => P (⟨2*k+3+m,hm⟩,u)) *ᵥ
          abnCustomPrefix W P (2*k+3+m) (by omega) (outKet 0)) = _
        rw [show (fun u=>P (⟨2*k+3+m,hm⟩,u)) = fun _=>ABNBellLabel.bI from funext (hP _),
          bellPauliStringOp_bI, Matrix.one_mulVec, ih (by omega),abnCircuitRangeApply.eq_2]
        have hi : 2*k+3+m<D := hm
        simp [hi,W,L,ftLocalMat,show ¬2*k+3+m=k+1 by omega]
  have htot : 2*k+3+(D-(2*k+3))=D := by omega
  have hfinal : abnCustomPrefix W P D (le_refl _) (outKet 0) =
      abnCircuitRangeApply L (2*k+3) (D-(2*k+3)) ((∏ r,α r) • outKet y₀) := by
    have htEq (t t' : ℕ) (ht : t≤D) (ht' : t'≤D) (h : t=t') :
        abnCustomPrefix W P t ht (outKet 0) = abnCustomPrefix W P t' ht' (outKet 0) := by
      subst t'
      rfl
    rw [← htEq _ _ _ (le_refl _) htot]
    exact hpost _ (by omega)
  obtain ⟨y,hy,hacc,hrep⟩ := ftBlock_copy_and_maj3_apply hk hDepth y₀
  refine ⟨∏ r,α r,y, ?_, ?_,?_⟩
  · rw [hfinal,abnCircuitRangeApply_smul,← abnBasisKet_eq_outKet,hy,abnBasisKet_eq_outKet]
  · simp [hacc,y₀,maj3Tree_const]
  · intro j
    simp [hrep,y₀]


end

end TruthMines.Results.FaultTolerantVerifierBarrier
