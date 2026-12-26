module

public import TruthMines.Results.ParityPolicy.Execute

/-!
Run at most n+1 iterations. Each failed vanishing test buys a strict
rank increase. The last iteration certifies vanishing directly, with
no test for whether the rank is globally maximal.
-/

@[expose] public section

open Matrix Polynomial Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy.Tables

noncomputable section

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

variable (T : Tables ι J τ) (k : ℕ)
variable [Fintype τ] [DecidableEq τ]

private theorem rounds_spec (fuel : ℕ) {l : Word ι}
    (hl : l.length = k) (hs : Small (Fintype.card ι + 1) l)
    (hf : Fintype.card ι < score T.value l + fuel) :
    let r := T.rounds k fuel l
    T.Bounded k fuel l ∧ r.length = k ∧ Small (Fintype.card ι + 1) r ∧
      T.violation k r = none := by
  induction fuel generalizing l with
  | zero =>
    have hh : score T.value l ≤ Fintype.card ι := rank_le_card_height _
    omega
  | succ fuel ih =>
    have hh : height (T.buildMatrix l) ≤ k * (Fintype.card ι + 1) := by
      rw [T.build_eq,← hl]
      exact height_le (T.matrix_height hs)
    simp only [Bounded,rounds]
    refine And.imp (fun h => ⟨hl,hs,hh,alphabet_size _ _,fun m =>
      ⟨T.frontier_length _ _,T.candidate_bound _ _ m⟩,h⟩) id ?_
    cases hv : T.violation k l with
    | none => exact ⟨True.intro,hl,hs,hv⟩
    | some us =>
      unfold violation at hv
      rw [T.build_eq] at hv
      obtain ⟨hu,hw,hk,ha⟩ := T.witness_some _ _ _ hv
      have ht : T.trial l us = improve (score T.value l) l us := by
        rw [trial,bitRank_eq,T.build_eq]; rfl
      obtain ⟨hb,hl',hs',hr⟩ := improve_spec _ hl hs hu hw hk ha
      simp only [ht,T.execute_eq]
      obtain ⟨hc,he⟩ := ih hl' hs' (by omega)
      exact ⟨⟨hb,hr,hc⟩,he⟩

theorem anchors_spec :
    T.BatchBound k ∧ (T.anchors k).length = k ∧
    Small (Fintype.card ι + 1) (T.anchors k) ∧ T.violation k (T.anchors k) = none := by
  exact rounds_spec T k _ List.length_replicate (by simp [Small]) (by omega)

theorem batch_spec :
    T.BatchBound k ∧ (T.anchors k).length = k ∧
    Fintype.card ι ≤ finrank Bit (T.batch k) + score T.value (T.anchors k) ∧
    ∀ us : List (Bits ι), us.length = k+2 → (∀ u ∈ us, u ∈ T.batch k) →
      applyList us T.value 0 = 0 := by
  obtain ⟨hc,hl,hs,hv⟩ := T.anchors_spec k
  refine ⟨hc,hl,?_,T.witness_none _ _ _ hv⟩
  have hh := binary_dimension _ (T.matrix_height hs)
  rw [hl] at hh
  unfold batch
  rw [T.build_eq]
  exact hh

end

end TruthMines.ParityPolicy.Tables
