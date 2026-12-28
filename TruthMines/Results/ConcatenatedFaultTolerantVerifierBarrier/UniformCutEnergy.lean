module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.MemorySingleWire

/-! Uniform upper bound for the actual cut state's parent energy, including
all admissible kernel-exact positive-contraction rescalings. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem expVal_ftConcatCut_rescaled_le {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) (hD : 0<D) {δ : ℝ} (hδ : 0<δ)
    (hp : 27*(D:ℝ)*δ^2≤1/144)
    (hInResc : Fin (2^D) → ABNMat (2^D) D)
    (hGateResc : Fin D → ABNTwoQubitGate (2^D) → ABNMat (2^D) D)
    (hIn : ∀ j : Fin (2^D), j.1 < ftConcatAncCount D L →
      IsKernelNormOneRescaled (abnSingleInTerm hD j δ) (hInResc j))
    (hGate : ∀ (ℓ : Fin D) (g : ABNTwoQubitGate (2^D)),
      g ∈ ftConcatVerifierLayersL false D L ℓ →
      IsKernelNormOneRescaled (abnGatePropTerm ℓ g δ) (hGateResc ℓ g)) :
    expVal (abnRescaledHParent (ftConcatAncCount D L)
      (ftConcatVerifierLayersL false D L) hInResc hGateResc) (ftConcatPsiNo hqD δ) ≤
      (abnTermCount (ftConcatAncCount D L) (ftConcatVerifierLayersL false D L) : ℝ) *
        (4*(135*(D:ℝ)*δ^2)^L) := by
  let ψ := ftConcatPsiNo hqD δ
  let B : ℝ := 4*(135*(D:ℝ)*δ^2)^L
  have hB : 0≤B := by dsimp [B]; positivity
  have hzero (j : Fin (2^D)) :
      expVal (if j.1<ftConcatAncCount D L then hInResc j else 0) ψ=0 := by
    split_ifs with hj
    · exact expVal_ftConcatCut_init_rescaled_zero hqD hD hδ j hj _ (hIn j hj)
    · exact expVal_zero ψ
  have hprop (ℓ : Fin D) (g : ABNTwoQubitGate (2^D))
      (hg : g∈ftConcatVerifierLayersL false D L ℓ) : expVal (hGateResc ℓ g) ψ≤B := by
    by_cases he : ℓ.1=6*L+1
    · have hi : ℓ=⟨6*L+1,hMem⟩ := Fin.ext he
      subst ℓ
      exact (expVal_ftConcatCut_memory_rescaled_le hqD hMem hδ g hg _ (hGate _ g hg)).trans
        (mul_le_mul_of_nonneg_left (memoryGate_badSign_bellWeight_le hqD hMem hg δ hp) (by norm_num))
    · rw [expVal_ftConcatCut_nonmemory_rescaled_zero hqD hD hδ ℓ he g hg _ (hGate ℓ g hg)]
      exact hB
  have hlist (ℓ : Fin D) (gs : List (ABNTwoQubitGate (2^D)))
      (hgs : ∀ g∈gs, expVal (hGateResc ℓ g) ψ≤B) :
      (gs.map (fun g => expVal (hGateResc ℓ g) ψ)).sum ≤ (gs.length:ℝ)*B := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have hh := hgs g List.mem_cons_self
      have hi := ih (fun k hk => hgs k (List.mem_cons_of_mem g hk))
      linarith
  have hgateSum (ℓ : Fin D) :
      expVal (((ftConcatVerifierLayersL false D L ℓ).map (hGateResc ℓ)).sum) ψ ≤
        ((ftConcatVerifierLayersL false D L ℓ).length:ℝ)*B := by
    rw [expVal_list_sum,List.map_map]
    exact hlist ℓ _ (hprop ℓ)
  change expVal (abnRescaledHParent _ _ _ _) ψ ≤ _*B
  unfold abnRescaledHParent
  rw [expVal_add,expVal_sum,expVal_sum]
  simp_rw [hzero]
  rw [Finset.sum_const_zero,zero_add]
  refine (Finset.sum_le_sum fun ℓ _ => hgateSum ℓ).trans ?_
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hB
  unfold abnTermCount
  push_cast
  exact le_add_of_nonneg_left (by positivity)

theorem expVal_ftConcatCut_parent_le {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) (hD : 0<D) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (hp : 27*(D:ℝ)*δ^2≤1/144) :
    expVal (abnHParent hD (ftConcatAncCount D L) (ftConcatVerifierLayersL false D L) δ)
      (ftConcatPsiNo hqD δ) ≤
      (abnTermCount (ftConcatAncCount D L) (ftConcatVerifierLayersL false D L):ℝ)*
        (4*(135*(D:ℝ)*δ^2)^L) := by
  exact expVal_ftConcatCut_rescaled_le hqD hMem hD hδ hp
    (fun j => abnSingleInTerm hD j δ) (fun ℓ g => abnGatePropTerm ℓ g δ)
    (fun j _ => isKernelNormOneRescaled_self_abnSingleInTerm hD j hδ.le hδ1)
    (fun ℓ g hg => isKernelNormOneRescaled_self_abnGatePropTerm ℓ g
      ((isWirePartitionLayer_ftConcatVerifierLayersL false D L ℓ).1 g hg) hδ.le hδ1)

/-- Single-block localization: the only nonzero terms can be the memory
layer gates in that one block. The number of other blocks does not enter
the estimate, including for arbitrary kernel-exact rescaling. -/
theorem expVal_ftConcatOneCut_rescaled_le {D L : ℕ}
    (hqD:ftConcatBlockExp L≤D) (b₀:Fin (ftConcatR D L))
    (hMem:6*L+1<D) (hD:0<D) {δ:ℝ} (hδ:0<δ)
    (hp:27*(D:ℝ)*δ^2≤1/144)
    (hInResc:Fin (2^D)→ABNMat (2^D) D)
    (hGateResc:Fin D→ABNTwoQubitGate (2^D)→ABNMat (2^D) D)
    (hIn:∀ j:Fin (2^D),j.1<ftConcatAncCount D L →
      IsKernelNormOneRescaled (abnSingleInTerm hD j δ) (hInResc j))
    (hGate:∀ ℓ:Fin D,∀ g∈ftConcatVerifierLayersL false D L ℓ,
      IsKernelNormOneRescaled (abnGatePropTerm ℓ g δ) (hGateResc ℓ g)) :
    expVal (abnRescaledHParent (ftConcatAncCount D L)
      (ftConcatVerifierLayersL false D L) hInResc hGateResc)
      (ftConcatSignedPsi hqD (ftConcatCutSignOne hqD b₀) δ) ≤
      (ftConcatM L:ℝ)*(4*(135*(D:ℝ)*δ^2)^L) := by
  classical
  let s:=ftConcatCutSignOne hqD b₀
  let ψ:=ftConcatSignedPsi hqD s δ
  let B:ℝ:=4*(135*(D:ℝ)*δ^2)^L
  let ℓ₀:Fin D:=⟨6*L+1,hMem⟩
  let G:=localConcatLayerNat false L (6*L+1)
  let f:=fun g:ABNTwoQubitGate (2^D)=>expVal (hGateResc ℓ₀ g) ψ
  have hs:∀ x,‖s x‖=1:=norm_ftConcatCutSignOne hqD b₀
  have hB:0≤B:=by dsimp [B];positivity
  have hInit (j:Fin (2^D)):
      expVal (if j.1<ftConcatAncCount D L then hInResc j else 0) ψ=0:=by
    split_ifs with hj
    · exact expVal_ftConcatSigned_init_rescaled_zero hqD s hD hδ j hj _ (hIn j hj)
    · exact expVal_zero ψ
  have hNonMem (ℓ:Fin D) (hℓ:ℓ≠ℓ₀):
      expVal (((ftConcatVerifierLayersL false D L ℓ).map (hGateResc ℓ)).sum) ψ=0:=by
    rw [expVal_list_sum,List.map_map]
    have hi:ℓ.1≠6*L+1:=fun h=>hℓ (Fin.ext h)
    have aux:∀ gs:List (ABNTwoQubitGate (2^D)),
        (∀ g∈gs,expVal (hGateResc ℓ g) ψ=0) →
        (gs.map ((fun H=>expVal H ψ) ∘ hGateResc ℓ)).sum=0:=by
      intro gs
      induction gs with
      | nil=>intro _;simp
      | cons g gs ih=>
        intro hh
        simp only [List.map_cons,List.sum_cons,Function.comp_apply]
        rw [hh g List.mem_cons_self,ih (fun k hk=>hh k (List.mem_cons_of_mem g hk)),add_zero]
    exact aux _ fun g hg=>expVal_ftConcatSigned_nonmemory_rescaled_zero hqD s hD hδ ℓ hi g hg _ (hGate ℓ g hg)
  have hTile:ftConcatVerifierLayersL false D L ℓ₀=tileConcatBlocks hqD (fun _=>G):=by
    unfold ftConcatVerifierLayersL
    simp only [hqD,↓reduceDIte]
    rfl
  have hMemG (b:Fin (ftConcatR D L)) (g:ABNTwoQubitGate (ftConcatM L)) (hg:g∈G):
      liftConcatBlockGate hqD b g∈ftConcatVerifierLayersL false D L ℓ₀:=by
    rw [hTile,mem_tileConcatBlocks_iff]
    exact ⟨b,g,hg,rfl⟩
  have hGateB (b:Fin (ftConcatR D L)) (g:ABNTwoQubitGate (ftConcatM L)) (hg:g∈G):
      f (liftConcatBlockGate hqD b g)≤ if b=b₀ then B else 0:=by
    let g' := liftConcatBlockGate hqD b g
    have hgm:=hMemG b g hg
    have hu:=expVal_ftConcatSigned_memory_rescaled_le hqD s hs hMem hδ g' hgm _ (hGate ℓ₀ g' hgm)
    by_cases hb:b=b₀
    · subst b
      rw [ite_eq_left rfl]
      exact hu.trans (mul_le_mul_of_nonneg_left
        (memoryGate_one_badSign_bellWeight_le hqD b₀ hMem hgm δ hp) (by norm_num))
    · rw [ite_eq_right hb]
      have hzero:bellEventWeight δ (ftConcatSignedBadMemorySign hqD s hMem g')=0:=by
        change bellEventWeight δ (ftConcatSignedBadMemorySign hqD
          (ftConcatCutSignOne hqD b₀) hMem (liftConcatBlockGate hqD b g))=0
        unfold bellEventWeight
        simp only [signedBadMemorySign_one_otherBlock hqD b₀ b (Ne.symm hb) hMem g,
          ↓reduceIte,Finset.sum_const_zero]
      exact hu.trans (by rw [hzero,mul_zero])
  have hList (b:Fin (ftConcatR D L)) (gs:List (ABNTwoQubitGate (ftConcatM L)))
      (hgs:∀ g∈gs,f (liftConcatBlockGate hqD b g)≤ if b=b₀ then B else 0):
      (gs.map (fun g=>f (liftConcatBlockGate hqD b g))).sum ≤
        (gs.length:ℝ)*(if b=b₀ then B else 0):=by
    induction gs with
    | nil=>simp
    | cons g gs ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have hh:=hgs g List.mem_cons_self
      have ht:=ih (fun k hk=>hgs k (List.mem_cons_of_mem g hk))
      linarith
  have hLocal (b:Fin (ftConcatR D L)):
      ((G.map (liftConcatBlockGate hqD b)).map f).sum ≤
        if b=b₀ then (G.length:ℝ)*B else 0:=by
    rw [List.map_map]
    have h:=hList b G (hGateB b)
    by_cases hb:b=b₀ <;> simpa [hb,Function.comp_def] using h
  have hSum (bs:List (Fin (ftConcatR D L))) (hnd:bs.Nodup):
      ((bs.flatMap fun b=>G.map (liftConcatBlockGate hqD b)).map f).sum ≤
        if b₀∈bs then (G.length:ℝ)*B else 0:=by
    induction bs with
    | nil=>simp
    | cons b bs ih=>
      have hn: b∉bs := (List.nodup_cons.mp hnd).1
      have htail:=ih (List.nodup_cons.mp hnd).2
      have hhead:=hLocal b
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.mem_cons]
      by_cases hb:b=b₀
      · subst b
        simp only [true_or] at hhead ⊢
        rw [ite_eq_right hn] at htail
        linarith
      · rw [ite_eq_right hb] at hhead
        simp only [Ne.symm hb,false_or]
        linarith
  have hMemory:
      expVal (((ftConcatVerifierLayersL false D L ℓ₀).map (hGateResc ℓ₀)).sum) ψ ≤
        (ftConcatM L:ℝ)*B:=by
    rw [expVal_list_sum,List.map_map,hTile]
    change ((tileConcatBlocks hqD (fun _=>G)).map f).sum≤_
    unfold tileConcatBlocks
    refine (hSum (List.finRange (ftConcatR D L)) (List.nodup_finRange _)).trans ?_
    rw [ite_eq_left (List.mem_finRange b₀)]
    apply mul_le_mul_of_nonneg_right _ hB
    have hlen:=length_of_isWirePartitionLayer (isWirePartitionLayer_localConcatLayerNat false L (6*L+1))
    exact_mod_cast (show G.length≤ftConcatM L by change 2*G.length=ftConcatM L at hlen;omega)
  change expVal (abnRescaledHParent _ _ _ _) ψ≤_
  unfold abnRescaledHParent
  rw [expVal_add,expVal_sum,expVal_sum]
  simp_rw [hInit]
  rw [Finset.sum_const_zero,zero_add,Finset.sum_eq_single ℓ₀]
  · exact hMemory
  · intro ℓ _ hℓ
    exact hNonMem ℓ hℓ
  · intro hbad
    exact (hbad (Finset.mem_univ _)).elim

theorem expVal_ftConcatOneCut_parent_le {D L:ℕ}
    (hqD:ftConcatBlockExp L≤D) (b₀:Fin (ftConcatR D L))
    (hMem:6*L+1<D) (hD:0<D) {δ:ℝ} (hδ:0<δ) (hδ1:δ≤1)
    (hp:27*(D:ℝ)*δ^2≤1/144) :
    expVal (abnHParent hD (ftConcatAncCount D L) (ftConcatVerifierLayersL false D L) δ)
      (ftConcatSignedPsi hqD (ftConcatCutSignOne hqD b₀) δ) ≤
      (ftConcatM L:ℝ)*(4*(135*(D:ℝ)*δ^2)^L) :=
  expVal_ftConcatOneCut_rescaled_le hqD b₀ hMem hD hδ hp
    (fun j=>abnSingleInTerm hD j δ) (fun ℓ g=>abnGatePropTerm ℓ g δ)
    (fun j _=>isKernelNormOneRescaled_self_abnSingleInTerm hD j hδ.le hδ1)
    (fun ℓ g hg=>isKernelNormOneRescaled_self_abnGatePropTerm ℓ g
      ((isWirePartitionLayer_ftConcatVerifierLayersL false D L ℓ).1 g hg) hδ.le hδ1)


end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
