module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CutSupportPath

/-! Every memory check acts on at most one actual encoded data wire.
Because the physical memory pairs data with dedicated dummy wires, the
pair-exclusion comparison can affect at most one recursive Shor leaf. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

private theorem exists_mem_mkIdleGateList {m : ℕ}
    (ps : List (Fin m × Fin m)) (hne : ∀ p∈ps, p.1≠p.2)
    (p : Fin m × Fin m) (hp : p∈ps) :
    ∃ g ∈ mkIdleGateList ps hne, g.j₁=p.1 ∧ g.j₂=p.2 := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    rcases List.mem_cons.1 hp with rfl|hp
    · exact ⟨_,List.mem_cons_self,rfl,rfl⟩
    · obtain ⟨g,hg,h1,h2⟩ := ih _ hp
      exact ⟨g,List.mem_cons_of_mem _ hg,h1,h2⟩

private theorem exists_mem_dataDummyIdleLayer (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    ∃ g ∈ dataDummyIdleLayer L, g.j₁=localConcatDataIdx L idx ∧ g.j₂=localConcatDummyIdx L idx := by
  obtain ⟨g,hg,h1,h2⟩ := exists_mem_mkIdleGateList _ (dataDummyIdlePairs_ne L)
    (localConcatDataIdx L idx,localConcatDummyIdx L idx)
    (by unfold dataDummyIdlePairs; exact List.mem_map.2 ⟨idx,by simp,rfl⟩)
  exact ⟨g,List.mem_append_left _ hg,h1,h2⟩

/-- The unique gate attached to an actual data wire is oriented with
that data wire first and its own dummy second. -/
theorem exists_mem_memory_dataGate {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (i : Fin (ftConcatCodeLen L)) :
    ∃ g ∈ ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩,
      g.j₁=ftConcatDataWire hqD b i ∧
      g.j₂=ftConcatBlockWire hqD b (localConcatDummyIdx L i) := by
  obtain ⟨g,hg,h1,h2⟩ := exists_mem_dataDummyIdleLayer L i
  refine ⟨liftConcatBlockGate hqD b g,?_,?_,?_⟩
  · unfold ftConcatVerifierLayersL
    simp only [hqD, ↓reduceDIte]
    apply (mem_tileConcatBlocks_iff hqD).2
    refine ⟨b,g,?_,rfl⟩
    unfold localConcatLayerNat
    have h0 : 6*L+1 ≠ 0 := by omega
    have hn : ¬ 6*L+1 ≤ 6*L := by omega
    simpa only [h0,hn, ↓reduceDIte] using hg
  · exact congrArg (ftConcatBlockWire hqD b) h1
  · exact congrArg (ftConcatBlockWire hqD b) h2

private theorem eq_gates_when_sameWire {n : ℕ} {gs : List (ABNTwoQubitGate n)}
    (hL : IsWirePartitionLayer gs) {g k : ABNTwoQubitGate n} (hg : g∈gs) (hk : k∈gs)
    (u : Fin n) (hu : u=g.j₁ ∨ u=g.j₂) (hv : u=k.j₁ ∨ u=k.j₂) : g=k := by
  have h := hL.2 u
  have hm1 : g∈gs.filter (fun w => decide (u=w.j₁ ∨ u=w.j₂)) :=
    List.mem_filter.2 ⟨hg,decide_eq_true hu⟩
  have hm2 : k∈gs.filter (fun w => decide (u=w.j₁ ∨ u=w.j₂)) :=
    List.mem_filter.2 ⟨hk,decide_eq_true hv⟩
  cases ha : gs.filter (fun w => decide (u=w.j₁ ∨ u=w.j₂)) with
  | nil => rw [ha] at h; simp at h
  | cons a as =>
    rw [ha,List.length_cons] at h
    have he : as = [] := List.length_eq_zero_iff.mp (by omega)
    rw [ha,he,List.mem_singleton] at hm1 hm2
    exact hm1.trans hm2.symm

/-- If a memory gate touches a data wire, it touches no other data
wire, including data belonging to a different encoded block. -/
theorem memoryGate_single_data {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) {g : ABNTwoQubitGate (2^D)}
    (hg : g∈ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩)
    (b : Fin (ftConcatR D L)) (i : Fin (ftConcatCodeLen L))
    (h : ftConcatDataWire hqD b i=g.j₁ ∨ ftConcatDataWire hqD b i=g.j₂) :
    g.j₁=ftConcatDataWire hqD b i ∧
      ∀ b' i', ftConcatDataWire hqD b' i'≠g.j₂ := by
  obtain ⟨k,hk,h1,h2⟩ := exists_mem_memory_dataGate hqD hMem b i
  have he := eq_gates_when_sameWire
    (isWirePartitionLayer_ftConcatVerifierLayersL false D L _) hg hk _
    h (Or.inl h1.symm)
  subst g
  refine ⟨h1,fun b' i' hn => ?_⟩
  have hp := (ftConcatBlockEquiv hqD).injective
    (show ftConcatBlockEquiv hqD (b',localConcatDataIdx L i') =
      ftConcatBlockEquiv hqD (b,localConcatDummyIdx L i) from hn.trans h2)
  exact localConcatDataIdx_ne_dummy L i' i (Prod.mk.inj hp).2

/-- The actual memory-gate cut event is contained in the independent
all-ancestor rectangle event for a fixed physical leaf. If no data
wire is touched, the event is empty. -/
theorem memoryGate_pivot_event {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) {g : ABNTwoQubitGate (2^D)}
    (hg : g∈ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩) :
    (∀ P, ¬ftConcatBadMemorySign hqD hMem g P) ∨
      ∃ (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (t : ShorLeaf L),
        ∀ P, ftConcatBadMemorySign hqD hMem g P →
          ∀ i : Fin L, (frameTree hqD b br L 0 (by simp) (⟨0,by decide⟩ : Fin (9^0))).pivotEvent
            t (fun loc => P loc≠.bI) i := by
  classical
  by_cases hd : ∃ b i, ftConcatDataWire hqD b i=g.j₁ ∨ ftConcatDataWire hqD b i=g.j₂
  · right
    obtain ⟨b,i,hi⟩ := hd
    obtain ⟨h1,h2⟩ := memoryGate_single_data hqD hMem hg b i hi
    obtain ⟨⟨br,j⟩,hij⟩ :=
      (finProdFinEquiv : Fin (3^L) × Fin (9^L) ≃ Fin (ftConcatCodeLen L)).surjective i
    obtain ⟨t,ht⟩ := ShorLeaf.index_surjective L j
    refine ⟨b,br,t,fun P hP => ?_⟩
    obtain ⟨x,hx,hne⟩ := hP
    let y := zeroOnPair g.j₁ g.j₂ x
    have hOff (b' : Fin (ftConcatR D L)) (br' : Fin (3^L)) (j' : Fin (9^L))
        (h : b'≠b ∨ br'≠br ∨ j'≠j) :
        x (ftConcatDataWire hqD b' (finProdFinEquiv (br',j'))) =
          y (ftConcatDataWire hqD b' (finProdFinEquiv (br',j'))) := by
      have he : ftConcatDataWire hqD b' (finProdFinEquiv (br',j')) ≠ g.j₁ := by
        intro he
        have hh := injective_uncurry_ftConcatDataWire hqD
          (show Function.uncurry (ftConcatDataWire hqD) (b',finProdFinEquiv (br',j')) =
            Function.uncurry (ftConcatDataWire hqD) (b,i) from he.trans h1)
        have hbb := Prod.mk.inj hh
        have hrr := Prod.mk.inj (finProdFinEquiv.injective (hbb.2.trans hij.symm))
        exact h.elim (fun h => h hbb.1) (fun h => h.elim (fun h => h hrr.1) (fun h => h hrr.2))
      unfold y zeroOnPair
      exact (ite_eq_right (not_or.mpr ⟨he,h2 b' (finProdFinEquiv (br',j'))⟩)).symm
    have hsign : concatShorSign L (fun k => x (ftConcatDataWire hqD b (finProdFinEquiv (br,k)))) ≠
        concatShorSign L (fun k => y (ftConcatDataWire hqD b (finProdFinEquiv (br,k)))) := by
      intro he
      apply hne
      change ftConcatCutSign hqD x=ftConcatCutSign hqD y
      unfold ftConcatCutSign
      apply Finset.prod_congr rfl
      intro b' _
      apply Finset.prod_congr rfl
      intro br' _
      by_cases hb : b'=b
      · subst b'
        by_cases hr : br'=br
        · subst br'; rw [he]
        · have hEq := funext (fun k => hOff b br' k (Or.inr (Or.inl hr)))
          rw [hEq]
      · have hEq := funext (fun k => hOff b' br' k (Or.inl hb))
        rw [hEq]
    have hp := t.pivotalPath_of_sign_ne _ _ (fun k hk => hOff b br k
      (Or.inr (Or.inr (by simpa only [ht] using hk)))) hsign
    exact physical_pivotalPath_event hqD hMem b br P t 0 (by simp) _
      (preCut_pivotalPath_errorMask hqD hMem P x hx b br t hp)
  · left
    push Not at hd
    intro P hP
    obtain ⟨x,_,hne⟩ := hP
    apply hne
    unfold ftConcatCutSign
    apply Finset.prod_congr rfl
    intro b _
    apply Finset.prod_congr rfl
    intro br _
    have he : (fun k : Fin (9^L) => zeroOnPair g.j₁ g.j₂ x
        (ftConcatDataWire hqD b (finProdFinEquiv (br,k)))) =
      fun k => x (ftConcatDataWire hqD b (finProdFinEquiv (br,k))) := by
      funext k
      unfold zeroOnPair
      exact ite_eq_right (not_or.mpr (hd b (finProdFinEquiv (br,k))))
    rw [he]

/-- One genuine memory-check sign disagreement has probability at most
(135 D δ²)^L. No increase of the bound by the number of encoded leaves
or of the total fault locations occurs. -/
theorem memoryGate_badSign_bellWeight_le {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) {g : ABNTwoQubitGate (2^D)}
    (hg : g∈ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩)
    (δ : ℝ) (hδ : 27*(D:ℝ)*δ^2≤1/144) :
    bellEventWeight δ (ftConcatBadMemorySign hqD hMem g) ≤ (135*(D:ℝ)*δ^2)^L := by
  classical
  rcases memoryGate_pivot_event hqD hMem hg with hn|⟨b,br,t,h⟩
  · have he : bellEventWeight δ (ftConcatBadMemorySign hqD hMem g)=0 := by
      unfold bellEventWeight
      simp only [hn,↓reduceIte,Finset.sum_const_zero]
    rw [he]; positivity
  · let T := frameTree hqD b br L 0 (by simp) (⟨0,by decide⟩ : Fin (9^0))
    have ht := frameTree_separated hqD b br L 0 (by simp) (⟨0,by decide⟩ : Fin (9^0))
    have hp : 3*((9*D:ℕ):ℝ)*δ^2≤1/144 := by push_cast; convert hδ using 1; ring
    have hb := T.pivotPath_bellWeight_le ht t δ hp
    exact (bellEventWeight_mono δ _ _ h).trans (by
      convert hb using 1
      push_cast
      congr 1
      ring)

/-- A gate lifted from any other block leaves the selected sign unchanged,
even when both physical wires are set to zero. -/
theorem cutSignOne_zeroOnPair_otherBlock {D L:ℕ} (hqD:ftConcatBlockExp L≤D)
    (b₀ b:Fin (ftConcatR D L)) (hb:b₀≠b) (g:ABNTwoQubitGate (ftConcatM L))
    (x:ABNOut (2^D)) :
    ftConcatCutSignOne hqD b₀ x =
      ftConcatCutSignOne hqD b₀ (zeroOnPair (liftConcatBlockGate hqD b g).j₁
        (liftConcatBlockGate hqD b g).j₂ x) := by
  unfold ftConcatCutSignOne
  refine Finset.prod_congr rfl fun br _=>?_
  have hEq : (fun i:Fin (9^L)=>zeroOnPair (liftConcatBlockGate hqD b g).j₁
      (liftConcatBlockGate hqD b g).j₂ x
        (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i)))) =
      fun i=>x (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i))) := by
    funext i
    have h₁ : ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i)) ≠
        (liftConcatBlockGate hqD b g).j₁ := by
      intro h
      exact hb (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h)).1
    have h₂ : ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i)) ≠
        (liftConcatBlockGate hqD b g).j₂ := by
      intro h
      exact hb (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h)).1
    unfold zeroOnPair
    exact ite_eq_right (not_or.mpr ⟨h₁,h₂⟩)
  rw [hEq]

/-- The selected-block disagreement event is empty for all other blocks. -/
theorem signedBadMemorySign_one_otherBlock {D L:ℕ} (hqD:ftConcatBlockExp L≤D)
    (b₀ b:Fin (ftConcatR D L)) (hb:b₀≠b) (hMem:6*L+1<D)
    (g:ABNTwoQubitGate (ftConcatM L)) (P:Fin D×Fin (2^D)→ABNBellLabel) :
    ¬ftConcatSignedBadMemorySign hqD (ftConcatCutSignOne hqD b₀) hMem
      (liftConcatBlockGate hqD b g) P := by
  rintro ⟨x,_,hne⟩
  exact hne (cutSignOne_zeroOnPair_otherBlock hqD b₀ b hb g x)

/-- A selected-block sign disagreement implies the original all-block
disagreement: a memory gate is confined to one block and every factor
on the other blocks is unchanged and nonzero. -/
theorem signedBadMemorySign_one_subset {D L:ℕ} (hqD:ftConcatBlockExp L≤D)
    (b₀:Fin (ftConcatR D L)) (hMem:6*L+1<D) {g:ABNTwoQubitGate (2^D)}
    (hg:g∈ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩)
    (P:Fin D×Fin (2^D)→ABNBellLabel)
    (h:ftConcatSignedBadMemorySign hqD (ftConcatCutSignOne hqD b₀) hMem g P) :
    ftConcatBadMemorySign hqD hMem g P := by
  classical
  unfold ftConcatVerifierLayersL at hg
  simp only [hqD,↓reduceDIte] at hg
  obtain ⟨b,g₀,_,rfl⟩ := (mem_tileConcatBlocks_iff hqD).1 hg
  by_cases hb:b₀=b
  · subst b
    obtain ⟨x,hx,hne⟩ := h
    let y:=zeroOnPair (liftConcatBlockGate hqD b₀ g₀).j₁
      (liftConcatBlockGate hqD b₀ g₀).j₂ x
    refine ⟨x,hx,?_⟩
    change ftConcatCutSign hqD x≠ftConcatCutSign hqD y
    intro he
    have hrest:(∏ b ∈ Finset.univ.erase b₀,ftConcatCutSignOne hqD b x) =
        ∏ b ∈ Finset.univ.erase b₀,ftConcatCutSignOne hqD b y := by
      refine Finset.prod_congr rfl fun b hb=>?_
      exact cutSignOne_zeroOnPair_otherBlock hqD b b₀ (Finset.mem_erase.mp hb).1 g₀ x
    have hnon:(∏ b ∈ Finset.univ.erase b₀,ftConcatCutSignOne hqD b y)≠0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ hb=>by
        have hn:=norm_ftConcatCutSignOne hqD b y
        rw [hb,norm_zero] at hn
        norm_num at hn
    rw [ftConcatCutSign_eq_prod_one hqD x,ftConcatCutSign_eq_prod_one hqD y,
      ←Finset.mul_prod_erase Finset.univ (fun b=>ftConcatCutSignOne hqD b x) (Finset.mem_univ b₀),
      ←Finset.mul_prod_erase Finset.univ (fun b=>ftConcatCutSignOne hqD b y) (Finset.mem_univ b₀),
      hrest] at he
    exact hne (mul_right_cancel₀ hnon he)
  · exact (signedBadMemorySign_one_otherBlock hqD b₀ b hb hMem g₀ P h).elim

theorem memoryGate_one_badSign_bellWeight_le {D L:ℕ} (hqD:ftConcatBlockExp L≤D)
    (b₀:Fin (ftConcatR D L)) (hMem:6*L+1<D) {g:ABNTwoQubitGate (2^D)}
    (hg:g∈ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩)
    (δ:ℝ) (hδ:27*(D:ℝ)*δ^2≤1/144) :
    bellEventWeight δ (ftConcatSignedBadMemorySign hqD (ftConcatCutSignOne hqD b₀) hMem g) ≤
      (135*(D:ℝ)*δ^2)^L :=
  (bellEventWeight_mono δ _ _ (signedBadMemorySign_one_subset hqD b₀ hMem hg)).trans
    (memoryGate_badSign_bellWeight_le hqD hMem hg δ hδ)


end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
