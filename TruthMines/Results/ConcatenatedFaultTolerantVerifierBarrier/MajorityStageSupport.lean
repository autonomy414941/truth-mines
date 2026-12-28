module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalMajorityStage

/-! A clean reversible majority register transfers the common
value of two of its input wires, even for an arbitrary coherent
state entangled with the third wire and all other registers. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem maj3_two_correct (x : ABNOut 3) (z : Fin 2) (a b : Fin 3) (hab : a≠b)
    (ha : x a=z) (hb : x b=z) :
    maj3 (x 0) (x 1) (x 2)=z := by
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals first | change x (0:Fin 3)=z at ha | change x (1:Fin 3)=z at ha | change x (2:Fin 3)=z at ha
  all_goals first | change x (0:Fin 3)=z at hb | change x (1:Fin 3)=z at hb | change x (2:Fin 3)=z at hb
  all_goals
    rcases fin2_eq_zero_or_one z with hz|hz <;>
      rcases fin2_eq_zero_or_one (x 0) with h0|h0 <;>
      rcases fin2_eq_zero_or_one (x 1) with h1|h1 <;>
      rcases fin2_eq_zero_or_one (x 2) with h2|h2 <;>
      simp_all [maj3]

theorem majEmbedding_mem_active {L : ℕ} (j : Fin L) (q : Fin (3^(L-1-j.1))) (k : Fin 3) :
    majEmbedding j q k∈(majRegisterGroup j).activeWires :=
  ((majRegisterGroup j).mem_active _).2 ⟨q,by simp [majRegisterGroup],k,rfl⟩

theorem bitAtWire_majIdle {L : ℕ} (j : Fin L) (q : Fin (3^(L-1-j.1))) (k : Fin 3)
    (z : Fin 2) (A : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ)
    {v : ABNOut (ftConcatM L)→ℂ} (hv : BitAtWire (majEmbedding j q k) z v) :
    BitAtWire (majEmbedding j q k) z ((majRegisterGroup j).idle A *ᵥ v) := by
  rw [RegisterGroup.idle_eq_fullSingle]
  exact bitAtWire_fullSingle_identity _ _ _ (ite_eq_left (majEmbedding_mem_active j q k)) hv

theorem bitAtWire_majStage {L : ℕ} (inst : Bool) (j : Fin L)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (q : Fin (3^(L-1-j.1)))
    (z : Fin 2) (a b : Fin 3) (hne : a≠b)
    (hc : ∀ s<7,∀ k,P (majStageStart j+s) (majEmbedding j q k)=.bI)
    {v : ABNOut (ftConcatM L)→ℂ}
    (ha : BitAtWire (majEmbedding j q a) z v)
    (hb : BitAtWire (majEmbedding j q b) z v) :
    BitAtWire (majEmbedding j q 0) z (localBellRange inst P (majStageStart j) 7 *ᵥ v) := by
  rw [localBellRange_maj_factor,←Matrix.mulVec_mulVec]
  let u := (majRegisterGroup j).idle (idleBellStage (fun t => P (majStageStart j+t)) 7) *ᵥ v
  have hA : BitAtWire (majEmbedding j q a) z u := bitAtWire_majIdle j q a z _ ha
  have hB : BitAtWire (majEmbedding j q b) z u := bitAtWire_majIdle j q b z _ hb
  intro y hy
  change ((majRegisterGroup j).batch (majLocalMatrix j P) *ᵥ u) y=0
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx₁ : x (majEmbedding j q a)=z
  · by_cases hx₂ : x (majEmbedding j q b)=z
    · have hmaj := maj3_two_correct (wireSlice (majEmbedding j q) x) z a b hne hx₁ hx₂
      have hzero : majLocalMatrix j P q (wireSlice (majEmbedding j q) y)
          (wireSlice (majEmbedding j q) x)=0 := by
        rw [majLocalMatrix_clean j P q hc]
        apply majIdealProduct_entry
        rw [hmaj]
        exact hy
      have hz : (majRegisterGroup j).batch (majLocalMatrix j P) y x=0 := by
        unfold RegisterGroup.batch
        rw [wireFamilyProduct_apply _ _ (majRegisterGroup j).disjoint _ (majRegisterGroup j).nodup]
        split_ifs
        · have hm : (0:ℂ)∈((majRegisterGroup j).members.map (fun q =>
              majLocalMatrix j P q (wireSlice ((majRegisterGroup j).embedding q) y)
                (wireSlice ((majRegisterGroup j).embedding q) x))) :=
            List.mem_map.2 ⟨q,by simp [majRegisterGroup],hzero⟩
          obtain ⟨as,bs,he⟩ := List.mem_iff_append.1 hm
          rw [he]
          simp
        · rfl
      rw [hz,zero_mul]
    · rw [hB x hx₂,mul_zero]
  · rw [hA x hx₁,mul_zero]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
