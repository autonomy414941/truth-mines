module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.EncoderPauliLocality

/-! Actual framewise action of a native Pauli label on each parallel
encoder layer, including its lift to all physical blocks. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

private theorem gateBellConj_lift {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (g : ABNTwoQubitGate (ftConcatM L))
    (Q : Fin (2^D) → ABNBellLabel) (u : Fin (ftConcatM L)) :
    gateBellConj (liftConcatBlockGate hqD b g) Q (ftConcatBlockWire hqD b u) =
      gateBellConj g (fun v => Q (ftConcatBlockWire hqD b v)) u := by
  have hh (v w : Fin (ftConcatM L)) :
      ftConcatBlockWire hqD b v = ftConcatBlockWire hqD b w ↔ v=w := by
    constructor
    · intro h
      have he := (ftConcatBlockEquiv hqD).injective
        (show (ftConcatBlockEquiv hqD) (b,v) = (ftConcatBlockEquiv hqD) (b,w) from h)
      exact (Prod.mk.inj he).2
    · rintro rfl; rfl
  by_cases hH : g.U = gateHadamardLeft
  · have hH' : (liftConcatBlockGate hqD b g).U = gateHadamardLeft := hH
    simp only [gateBellConj,hH,hH',↓reduceIte]
    change Function.update Q (ftConcatBlockWire hqD b g.j₁)
      (bellHadamardLabel (Q (ftConcatBlockWire hqD b g.j₁))) (ftConcatBlockWire hqD b u) =
      Function.update (fun v => Q (ftConcatBlockWire hqD b v)) g.j₁
        (bellHadamardLabel (Q (ftConcatBlockWire hqD b g.j₁))) u
    simp [Function.update,hh]
  · have hH' : ¬(liftConcatBlockGate hqD b g).U = gateHadamardLeft := hH
    by_cases hC : g.U = gateCtrl1 pauliXMat
    · have hC' : (liftConcatBlockGate hqD b g).U = gateCtrl1 pauliXMat := hC
      have hCH : gateCtrl1 pauliXMat ≠ gateHadamardLeft := fun he => hH (hC.trans he)
      simp only [gateBellConj,hC,hC',hCH,↓reduceIte]
      change Function.update (Function.update Q (ftConcatBlockWire hqD b g.j₁)
        (bellCnotControl (Q (ftConcatBlockWire hqD b g.j₁)) (Q (ftConcatBlockWire hqD b g.j₂))))
        (ftConcatBlockWire hqD b g.j₂)
        (bellCnotTarget (Q (ftConcatBlockWire hqD b g.j₁)) (Q (ftConcatBlockWire hqD b g.j₂)))
        (ftConcatBlockWire hqD b u) = _
      simp [Function.update,hh]
    · have hC' : ¬(liftConcatBlockGate hqD b g).U = gateCtrl1 pauliXMat := hC
      simp [gateBellConj,hH,hH',hC,hC']

theorem layerBellConj_tile {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (G : Fin (ftConcatR D L) → List (ABNTwoQubitGate (ftConcatM L)))
    (hG : ∀ b, IsWirePartitionLayer (G b))
    (Q : Fin (2^D) → ABNBellLabel) (b : Fin (ftConcatR D L)) (u : Fin (ftConcatM L)) :
    layerBellConj (tileConcatBlocks hqD G) Q (ftConcatBlockWire hqD b u) =
      layerBellConj (G b) (fun v => Q (ftConcatBlockWire hqD b v)) u := by
  have hc := (hG b).2 u
  have hex : ∃ g ∈ G b, u = g.j₁ ∨ u = g.j₂ := by
    have hn : (G b).filter (fun g => u = g.j₁ ∨ u = g.j₂) ≠ [] := by
      intro he
      rw [he] at hc
      simp at hc
    obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ hn
    have hh := List.mem_filter.mp hg
    exact ⟨g,hh.1,of_decide_eq_true hh.2⟩
  obtain ⟨g,hg,hu⟩ := hex
  have hmem : liftConcatBlockGate hqD b g ∈ tileConcatBlocks hqD G :=
    (mem_tileConcatBlocks_iff hqD).2 ⟨b,g,hg,rfl⟩
  have hgu : ftConcatBlockWire hqD b u = (liftConcatBlockGate hqD b g).j₁ ∨
      ftConcatBlockWire hqD b u = (liftConcatBlockGate hqD b g).j₂ := by
    rcases hu with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [layerBellConj_onGate (isWirePartitionLayer_tileConcatBlocks hqD hG) hmem Q _ hgu,
    layerBellConj_onGate (hG b) hg _ u hu, gateBellConj_lift]

theorem mkHadamardGateList_mem_pair {n : ℕ} (ps : List (Fin n × Fin n))
    (hne : ∀ p∈ps, p.1≠p.2) {g : ABNTwoQubitGate n}
    (hg : g∈mkHadamardGateList ps hne) :
    (g.j₁,g.j₂)∈ps ∧ g.U=gateHadamardLeft := by
  induction ps with
  | nil => simp [mkHadamardGateList] at hg
  | cons p ps ih =>
    simp only [mkHadamardGateList, List.mem_cons] at hg
    rcases hg with rfl|hh
    · exact ⟨List.mem_cons_self,rfl⟩
    · exact ⟨List.mem_cons_of_mem p (ih _ hh).1,(ih _ hh).2⟩

theorem mkCtrlGateList_mem_pair {n : ℕ} (ps : List (Fin n × Fin n))
    (hne : ∀ p∈ps, p.1≠p.2) {g : ABNTwoQubitGate n}
    (hg : g∈mkCtrlGateList pauliXMat ps hne) :
    (g.j₁,g.j₂)∈ps ∧ g.U=gateCtrl1 pauliXMat := by
  induction ps with
  | nil => simp [mkCtrlGateList] at hg
  | cons p ps ih =>
    simp only [mkCtrlGateList, List.mem_cons] at hg
    rcases hg with rfl|hh
    · exact ⟨List.mem_cons_self,rfl⟩
    · exact ⟨List.mem_cons_of_mem p (ih _ hh).1,(ih _ hh).2⟩

private theorem exists_mkHadamardGateList_pair {n : ℕ} (ps : List (Fin n × Fin n))
    (hne : ∀ p∈ps, p.1≠p.2) {p : Fin n × Fin n} (hp : p∈ps) :
    ∃ g∈mkHadamardGateList ps hne, g.j₁=p.1 ∧ g.j₂=p.2 ∧ g.U=gateHadamardLeft := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl|hh
    · exact ⟨_,List.mem_cons_self,rfl,rfl,rfl⟩
    · obtain ⟨g,hg,h1,h2,hU⟩ := ih _ hh
      exact ⟨g,List.mem_cons_of_mem _ hg,h1,h2,hU⟩

private theorem exists_mkCtrlGateList_pair {n : ℕ} (ps : List (Fin n × Fin n))
    (hne : ∀ p∈ps, p.1≠p.2) {p : Fin n × Fin n} (hp : p∈ps) :
    ∃ g∈mkCtrlGateList pauliXMat ps hne,
      g.j₁=p.1 ∧ g.j₂=p.2 ∧ g.U=gateCtrl1 pauliXMat := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl|hh
    · exact ⟨_,List.mem_cons_self,rfl,rfl,rfl⟩
    · obtain ⟨g,hg,h1,h2,hU⟩ := ih _ hh
      exact ⟨g,List.mem_cons_of_mem _ hg,h1,h2,hU⟩

/-- Pauli readout from the nine actual data representatives of a frame. -/
def frameLabelSlice {L lv r : ℕ} (hlv : lv+1+r=L)
    (br : Fin (3^L)) (p : Fin (9^lv)) (Q : Fin (ftConcatM L) → ABNBellLabel) :
    Fin 9 → ABNBellLabel :=
  fun k => Q (localConcatDataIdx L (shorActiveCodeIdx hlv br p k))

theorem frameLabelSlice_hadamard {L lv r : ℕ} (hlv : lv+1+r=L)
    (ks : List (Fin 9)) (hks : ks.Nodup) (br : Fin (3^L)) (p : Fin (9^lv))
    (Q : Fin (ftConcatM L) → ABNBellLabel) (k : Fin 9) :
    frameLabelSlice hlv br p (layerBellConj (shorFrameHadamardLayer hlv ks) Q) k =
      if k∈ks then bellHadamardLabel (frameLabelSlice hlv br p Q k)
      else frameLabelSlice hlv br p Q k := by
  let idx := shorActiveCodeIdx hlv br p k
  let u := localConcatDataIdx L idx
  change layerBellConj (shorFrameHadamardLayer hlv ks) Q u =
    if k∈ks then bellHadamardLabel (Q u) else Q u
  by_cases hk : k∈ks
  · rw [ite_eq_left hk]
    have hp : (u,localConcatDummyIdx L idx) ∈ shorFrameHadamardPairs hlv ks := by
      unfold shorFrameHadamardPairs
      exact List.mem_flatMap.mpr ⟨(br,p),mem_shorFrameList L lv (br,p),
        List.mem_map.mpr ⟨k,hk,rfl⟩⟩
    obtain ⟨g,hg,h1,_,hU⟩ := exists_mkHadamardGateList_pair _ _ hp
    have hmem : g∈shorFrameHadamardLayer hlv ks := List.mem_append_left _ hg
    change g.j₁ = u at h1
    rw [← h1, layerBellConj_onGate (isWirePartitionLayer_shorFrameHadamardLayer hlv hks)
      hmem Q _ (Or.inl rfl), (gateBellConj_hadamard g hU Q).1]
  · rw [ite_eq_right hk]
    apply layerBellConj_idle_wire
    intro g hg hu
    unfold shorFrameHadamardLayer padDisjointGates at hg
    rcases List.mem_append.1 hg with hh|hh
    · have hpair := (mkHadamardGateList_mem_pair _ _ hh).1
      unfold shorFrameHadamardPairs at hpair
      obtain ⟨bp,_,hk'⟩ := List.mem_flatMap.mp hpair
      obtain ⟨k',hk',he⟩ := List.mem_map.mp hk'
      have h₁ := (Prod.mk.inj he).1
      have h₂ := (Prod.mk.inj he).2
      rcases hu with hu|hu
      · exfalso
        have hi := injective_localConcatDataIdx L (hu.trans h₁.symm)
        have hidx : (br,p,k) = (bp.1,bp.2,k') := injective_shorActiveCodeIdx hlv hi
        have heq : k = k' := (Prod.mk.inj (Prod.mk.inj hidx).2).2
        exact hk (by rw [heq]; exact hk')
      · exact False.elim (localConcatDataIdx_ne_dummy L _ _ (hu.trans h₂.symm))
    · exact pairIdleGates_U_eq_one _ _ g hh

private theorem frameCnot_gate_exists {L lv r : ℕ} (hlv : lv+1+r=L)
    (ps : List (Fin 9 × Fin 9)) (hps : ∀ kp∈ps, kp.1≠kp.2)
    (br : Fin (3^L)) (p : Fin (9^lv)) {kp : Fin 9 × Fin 9} (hk : kp∈ps) :
    ∃ g∈shorFrameCnotLayer hlv ps hps,
      g.j₁=localConcatDataIdx L (shorActiveCodeIdx hlv br p kp.1) ∧
      g.j₂=localConcatDataIdx L (shorActiveCodeIdx hlv br p kp.2) ∧ g.U=gateCtrl1 pauliXMat := by
  have hh : (localConcatDataIdx L (shorActiveCodeIdx hlv br p kp.1),
      localConcatDataIdx L (shorActiveCodeIdx hlv br p kp.2)) ∈ shorFrameCnotPairs hlv ps := by
    unfold shorFrameCnotPairs
    exact List.mem_flatMap.mpr ⟨(br,p),mem_shorFrameList L lv (br,p),
      List.mem_map.mpr ⟨kp,hk,rfl⟩⟩
  obtain ⟨g,hg,h1,h2,hU⟩ := exists_mkCtrlGateList_pair _ _ hh
  exact ⟨g,List.mem_append_left _ hg,h1,h2,hU⟩

theorem frameLabelSlice_cnot_pair {L lv r : ℕ} (hlv : lv+1+r=L)
    (ps : List (Fin 9 × Fin 9)) (hps : ∀ kp∈ps, kp.1≠kp.2)
    (hnd : (ps.flatMap fun kp => [kp.1,kp.2]).Nodup)
    (br : Fin (3^L)) (p : Fin (9^lv)) (Q : Fin (ftConcatM L) → ABNBellLabel)
    {kp : Fin 9 × Fin 9} (hk : kp∈ps) :
    frameLabelSlice hlv br p (layerBellConj (shorFrameCnotLayer hlv ps hps) Q) kp.1 =
      bellCnotControl (frameLabelSlice hlv br p Q kp.1) (frameLabelSlice hlv br p Q kp.2) ∧
    frameLabelSlice hlv br p (layerBellConj (shorFrameCnotLayer hlv ps hps) Q) kp.2 =
      bellCnotTarget (frameLabelSlice hlv br p Q kp.1) (frameLabelSlice hlv br p Q kp.2) := by
  obtain ⟨g,hg,h1,h2,hU⟩ := frameCnot_gate_exists hlv ps hps br p hk
  unfold frameLabelSlice
  rw [← h1, ← h2]
  constructor
  · rw [layerBellConj_onGate (isWirePartitionLayer_shorFrameCnotLayer hlv hps hnd) hg Q _ (Or.inl rfl)]
    exact (gateBellConj_cnot g hU Q).1
  · rw [layerBellConj_onGate (isWirePartitionLayer_shorFrameCnotLayer hlv hps hnd) hg Q _ (Or.inr rfl)]
    exact (gateBellConj_cnot g hU Q).2

theorem frameLabelSlice_cnot_outside {L lv r : ℕ} (hlv : lv+1+r=L)
    (ps : List (Fin 9 × Fin 9)) (hps : ∀ kp∈ps, kp.1≠kp.2)
    (br : Fin (3^L)) (p : Fin (9^lv)) (Q : Fin (ftConcatM L) → ABNBellLabel)
    (k : Fin 9) (hk : ∀ kp∈ps, k≠kp.1 ∧ k≠kp.2) :
    frameLabelSlice hlv br p (layerBellConj (shorFrameCnotLayer hlv ps hps) Q) k =
      frameLabelSlice hlv br p Q k := by
  unfold frameLabelSlice
  apply layerBellConj_idle_wire
  intro g hg hu
  unfold shorFrameCnotLayer padDisjointGates at hg
  rcases List.mem_append.1 hg with hg|hg
  · have hpair := (mkCtrlGateList_mem_pair _ _ hg).1
    unfold shorFrameCnotPairs at hpair
    obtain ⟨bp,_,hh⟩ := List.mem_flatMap.mp hpair
    obtain ⟨kp,hkp,he⟩ := List.mem_map.mp hh
    have h₁ := (Prod.mk.inj he).1
    have h₂ := (Prod.mk.inj he).2
    rcases hu with hu|hu
    · exfalso
      have hi := injective_localConcatDataIdx L (hu.trans h₁.symm)
      have hidx : (br,p,k) = (bp.1,bp.2,kp.1) := injective_shorActiveCodeIdx hlv hi
      exact (hk kp hkp).1 (Prod.mk.inj (Prod.mk.inj hidx).2).2
    · exfalso
      have hi := injective_localConcatDataIdx L (hu.trans h₂.symm)
      have hidx : (br,p,k) = (bp.1,bp.2,kp.2) := injective_shorActiveCodeIdx hlv hi
      exact (hk kp hkp).2 (Prod.mk.inj (Prod.mk.inj hidx).2).2
  · exact pairIdleGates_U_eq_one _ _ g hg

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
