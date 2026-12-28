module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalPivotalPath
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CutEnergyBridge

/-! The actual support of the Bell-displaced encoded state is a translated
Shor codeword space. Pivotal paths in it are identical to pivotal paths
of the physical error mask. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem ShorLeaf.pivotalPath_of_coset {r : ℕ} (t : ShorLeaf r)
    {c : Qubits (Fin (9^r))} (e : Qubits (Fin (9^r)))
    (hc : IsConcatShorCZ r c) (h : t.pivotalPath (c+e)) :
    t.pivotalPath e := by
  induction t with
  | zero => trivial
  | @succ r a b t ih =>
    rcases h with ⟨⟨i,j,hi,hj,hij,hne⟩,ht⟩
    change (∀ a b, IsConcatShorCZ r (concatSubBlock c a b)) ∧
      (∀ a b, concatShorSign r (concatSubBlock c a b) =
        concatShorSign r (concatSubBlock c a 0)) at hc
    have hsub (k : Fin 3) :
        concatShorSign r (concatSubBlock (c+e) a k) =
        concatShorSign r (concatSubBlock c a 0) +
          concatShorSign r (concatSubBlock e a k) := by
      rw [concatSubBlock_add,concatShorSign_add_of_isConcatShorCZ r _ (hc.1 a k),hc.2 a k]
    refine ⟨⟨i,j,hi,hj,hij,?_⟩,?_⟩
    · intro he
      apply hne
      rw [hsub i,hsub j,he]
    · rw [concatSubBlock_add] at ht
      exact ih _ (hc.1 a b) ht

/-- Every branch in the actual support of the displaced zero-witness
code state is in the translated Shor codeword space. -/
theorem encodedPhase_support_branch {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (x : ABNOut (2^D)) (hx : ftConcatEncodedPhase hqD 0 x ≠ 0)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) :
    IsConcatShorCZ L (fun i => x (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))) := by
  unfold ftConcatEncodedPhase ftConcatEncodedPhaseBy embedBlockDataWitnessState at hx
  split_ifs at hx
  · have hB : cssLogicalPhase (macroShorCode L) 0
        (fun i => x (ftConcatDataWire hqD b i)) ≠ 0 := by
      intro h0
      apply hx
      rw [Finset.prod_eq_zero (Finset.mem_univ b) h0,zero_mul]
    rw [cssLogicalPhase_macroShorCode] at hB
    have hb : cssLogicalPhase (concatShorCode L) 0
        (fun i => x (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))) ≠ 0 := by
      intro h0
      exact hB (Finset.prod_eq_zero (Finset.mem_univ br) h0)
    by_contra hn
    let y : Qubits (Fin (9^L)) := fun i => x (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))
    have h0 : y ∉ (concatShorCode L).CXperp :=
      fun h => hn ((mem_concatShorCode_cxperp_iff L y).1.1 h).1
    have h1 : y+(concatShorCode L).xBar ∉ (concatShorCode L).CXperp :=
      fun h => hn ((mem_concatShorCode_cxperp_iff L y).2.1 h).1
    apply hb
    change cssLogicalPhase (concatShorCode L) 0 y = 0
    simp [cssLogicalPhase,cssLogicalZero,cssLogicalOne,h0,h1]
  · contradiction

/-- The actual noisy pre-cut support is exactly contained in the Pauli
translated zero-witness code support; this uses the genuine prefix
Clifford evolution, including the noisy identity memory slice. -/
theorem preCut_support_displaced_code {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) (P : Fin D × Fin (2^D) → ABNBellLabel) (x : ABNOut (2^D))
    (hx : ftConcatPreCutState hMem P x ≠ 0) :
    ftConcatEncodedPhase hqD 0
      (x + fun i => (prefixBellError (ftConcatVerifierLayersL false D L) P
        (6*L+2) (by omega) i).xBit) ≠ 0 := by
  let layers := ftConcatVerifierLayersL false D L
  have hcl : ∀ ℓ : Fin D, ℓ.1<6*L+2 → ∀ g∈layers ℓ,
      g.U=gateHadamardLeft ∨ g.U=gateCtrl1 pauliXMat ∨ g.U=1 :=
    fun ℓ hℓ => ftConcatVerifierLayersL_prefix_clifford hqD false ℓ (by omega)
  have henc : abnCircuitRangeApply layers 0 (6*L+1) (abnBasisKet 0) = ftConcatEncodedPhase hqD 0 := by
    simpa only [ftConcatPhaseInputBits_zero] using abnCircuitRangeApply_phaseInputBits hqD hMem false 0
  unfold ftConcatPreCutState at hx
  change abnCustomPrefix (fun ℓ => abnLayerUnitary (layers ℓ)) P (6*L+2) (by omega) (abnBasisKet 0) x ≠ 0 at hx
  rw [abnCustomPrefix_eq_bellError layers P (6*L+2) (by omega) hcl,
    ideal_prefix_mem_identity hqD hMem (abnBasisKet 0),henc,
    Pi.smul_apply,smul_eq_mul,bellPauliStringOp_mulVec_apply] at hx
  exact fun hn => hx (by rw [hn,mul_zero,mul_zero])

theorem rootSubtreeErrorMask_apply {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (i : Fin (9^L)) :
    subtreeErrorMask hqD (show 0+L=L by simp) hMem b br (⟨0,by decide⟩ : Fin (9^0)) P i =
      (prefixBellError (ftConcatVerifierLayersL false D L) P (6*L+2) (by omega)
        (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))).xBit := by
  unfold subtreeErrorMask
  have hi : subtreeIndex (show 0+L=L by simp) (⟨0,by decide⟩ : Fin (9^0)) i=i := by
    apply Fin.ext
    simp [subtreeIndex]
  rw [hi]

/-- Every pivotal path in the support of the noisy pre-cut state is a
pivotal path of the physical error mask itself. -/
theorem preCut_pivotalPath_errorMask {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) (P : Fin D × Fin (2^D) → ABNBellLabel) (x : ABNOut (2^D))
    (hx : ftConcatPreCutState hMem P x≠0)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (t : ShorLeaf L)
    (hp : t.pivotalPath (fun i => x (ftConcatDataWire hqD b (finProdFinEquiv (br,i))))) :
    t.pivotalPath (subtreeErrorMask hqD (show 0+L=L by simp) hMem b br (⟨0,by decide⟩ : Fin (9^0)) P) := by
  let e := subtreeErrorMask hqD (show 0+L=L by simp) hMem b br (⟨0,by decide⟩ : Fin (9^0)) P
  let z : Qubits (Fin (9^L)) := fun i => x (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))
  have hc : IsConcatShorCZ L (z+e) := by
    have h := encodedPhase_support_branch hqD _
      (preCut_support_displaced_code hqD hMem P x hx) b br
    change IsConcatShorCZ L (fun i =>
      x (ftConcatDataWire hqD b (finProdFinEquiv (br,i))) +
        (prefixBellError (ftConcatVerifierLayersL false D L) P (6*L+2) (by omega)
          (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))).xBit) at h
    have hh : z+e = fun i => x (ftConcatDataWire hqD b (finProdFinEquiv (br,i))) +
        (prefixBellError (ftConcatVerifierLayersL false D L) P (6*L+2) (by omega)
          (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))).xBit := by
      funext i
      change z i+e i = _
      unfold z e
      rw [rootSubtreeErrorMask_apply]
    rw [hh]
    exact h
  have he : (z+e)+e=z := by
    funext i
    change (z i+e i)+e i=z i
    rcases fin2_eq_zero_or_one (e i) with h|h <;> simp [h,add_assoc]
  exact t.pivotalPath_of_coset e hc (he.symm ▸ hp)

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
