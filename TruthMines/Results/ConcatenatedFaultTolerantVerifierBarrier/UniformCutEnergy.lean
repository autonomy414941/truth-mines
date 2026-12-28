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

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
