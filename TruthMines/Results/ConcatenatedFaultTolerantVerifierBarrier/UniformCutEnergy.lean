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

/-- Single-block localization: the only nonzero terms can be the memory
layer gates touching the selected block’s actual data wires. Each such
wire is in exactly one gate; neither unused block wires nor other blocks
enter the estimate, including for arbitrary kernel-exact rescaling. -/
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
      (ftConcatCodeLen L:ℝ)*(4*(135*(D:ℝ)*δ^2)^L) := by
  classical
  let s:=ftConcatCutSignOne hqD b₀
  let ψ:=ftConcatSignedPsi hqD s δ
  let B:ℝ:=4*(135*(D:ℝ)*δ^2)^L
  let ℓ₀:Fin D:=⟨6*L+1,hMem⟩
  let G:=ftConcatVerifierLayersL false D L ℓ₀
  let touch (i:Fin (ftConcatCodeLen L)) (g:ABNTwoQubitGate (2^D)) : Prop :=
    ftConcatDataWire hqD b₀ i=g.j₁ ∨ ftConcatDataWire hqD b₀ i=g.j₂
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
  have hGateB (g:ABNTwoQubitGate (2^D)) (hg:g∈G):
      f g ≤ ∑ i:Fin (ftConcatCodeLen L), if touch i g then B else 0 := by
    have hu:=expVal_ftConcatSigned_memory_rescaled_le hqD s hs hMem hδ g hg _ (hGate ℓ₀ g hg)
    by_cases ht:∃ i,touch i g
    · obtain ⟨i,hi⟩:=ht
      have hb:f g≤B:=hu.trans (mul_le_mul_of_nonneg_left
        (memoryGate_one_badSign_bellWeight_le hqD b₀ hMem hg δ hp) (by norm_num))
      refine hb.trans ?_
      have hsingle := Finset.single_le_sum (s:=Finset.univ)
        (f:=fun i:Fin (ftConcatCodeLen L)=>if touch i g then B else 0)
        (fun i _=>by split_ifs <;> first | exact hB | exact le_rfl) (Finset.mem_univ i)
      simpa only [hi,↓reduceIte] using hsingle
    · have hzero:bellEventWeight δ (ftConcatSignedBadMemorySign hqD s hMem g)=0:=by
        have hn (P:Fin D×Fin (2^D)→ABNBellLabel):
            ¬ftConcatSignedBadMemorySign hqD s hMem g P:=by
          rintro ⟨x,_,hne⟩
          apply hne
          change ftConcatCutSignOne hqD b₀ x =
            ftConcatCutSignOne hqD b₀ (zeroOnPair g.j₁ g.j₂ x)
          unfold ftConcatCutSignOne
          apply Finset.prod_congr rfl
          intro br _
          have he : (fun i:Fin (9^L)=>zeroOnPair g.j₁ g.j₂ x
              (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i)))) =
            fun i=>x (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i))) :=by
            funext i
            unfold zeroOnPair
            exact ite_eq_right (fun h=>ht ⟨finProdFinEquiv (br,i),h⟩)
          rw [he]
        unfold bellEventWeight
        simp only [hn,↓reduceIte,Finset.sum_const_zero]
      refine (hu.trans (by rw [hzero,mul_zero])).trans ?_
      exact Finset.sum_nonneg fun i _=>by split_ifs <;> first | exact hB | exact le_rfl
  -- Summing the indicator of every selected data wire counts exactly
  -- one gate per data wire, by the actual layer's wire partition.
  have hList (gs:List (ABNTwoQubitGate (2^D)))
      (hgs:∀ g∈gs,f g≤∑ i:Fin (ftConcatCodeLen L), if touch i g then B else 0):
      (gs.map f).sum ≤
        ∑ i:Fin (ftConcatCodeLen L),
          ((gs.filter fun g=>decide (touch i g)).length:ℝ)*B :=by
    induction gs with
    | nil=>simp
    | cons g gs ih=>
      have hh:=hgs g List.mem_cons_self
      have htail:=ih (fun k hk=>hgs k (List.mem_cons_of_mem g hk))
      have hre (i:Fin (ftConcatCodeLen L)):
          (((g::gs).filter fun k=>decide (touch i k)).length:ℝ)*B =
            (if touch i g then B else 0)+
              ((gs.filter fun k=>decide (touch i k)).length:ℝ)*B :=by
        by_cases hi:touch i g <;> simp [hi,add_mul,add_comm]
      simp only [List.map_cons,List.sum_cons]
      simp_rw [hre,Finset.sum_add_distrib]
      linarith
  have hMemory:
      expVal (((ftConcatVerifierLayersL false D L ℓ₀).map (hGateResc ℓ₀)).sum) ψ ≤
        (ftConcatCodeLen L:ℝ)*B:=by
    rw [expVal_list_sum,List.map_map]
    change (G.map f).sum≤_
    refine (hList G hGateB).trans ?_
    have hcount (i:Fin (ftConcatCodeLen L)):
        (G.filter fun g=>decide (touch i g)).length=1:=
      (isWirePartitionLayer_ftConcatVerifierLayersL false D L ℓ₀).2
        (ftConcatDataWire hqD b₀ i)
    simp_rw [hcount,Nat.cast_one,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_rfl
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
      (ftConcatCodeLen L:ℝ)*(4*(135*(D:ℝ)*δ^2)^L) :=
  expVal_ftConcatOneCut_rescaled_le hqD b₀ hMem hD hδ hp
    (fun j=>abnSingleInTerm hD j δ) (fun ℓ g=>abnGatePropTerm ℓ g δ)
    (fun j _=>isKernelNormOneRescaled_self_abnSingleInTerm hD j hδ.le hδ1)
    (fun ℓ g hg=>isKernelNormOneRescaled_self_abnGatePropTerm ℓ g
      ((isWirePartitionLayer_ftConcatVerifierLayersL false D L ℓ).1 g hg) hδ.le hδ1)


end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
