import TruthMines.ParityPolicy.Execute

/-!
Run at most n+1 iterations. Each failed vanishing test buys a strict
rank increase. The last iteration certifies vanishing directly, with
no test for whether the rank is globally maximal.
-/

open Matrix Polynomial Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy.Tables

noncomputable section

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

variable (T : Tables ι J τ) (k : ℕ)

def violation (l : Word ι) :=
  T.witness (T.buildMatrix l) (liftLimit (Fintype.card ι) k) (k+2)

def trial (l us : Word ι) :=
  improve (bitRank (T.buildMatrix l)) l us

def rounds : ℕ → Word ι → Word ι
  | 0, l => l
  | fuel+1, l =>
    match T.violation k l with
    | none => l
    | some us => rounds fuel (T.execute (T.trial l us))

def anchors :=
  T.rounds k (Fintype.card ι + 1) (List.replicate k 0)

def batch :=
  binarySpace (T.buildMatrix (T.anchors k)) (liftLimit (Fintype.card ι) k + 1)

variable [Fintype τ] [DecidableEq τ]

/-- Space and test bounds for every iteration actually reached. The
search fuel counts whole passes, including the terminating pass. -/
def Bounded : ℕ → Word ι → Prop
  | 0, _ => False
  | fuel+1, l =>
    let n := Fintype.card ι
    let A := T.buildMatrix l
    let e := liftLimit n k + 1
    let S := solutions A e
    l.length = k ∧ Small (n+1) l ∧ height A ≤ k*(n+1) ∧
    (alphabet S).length ≤ n*e ∧
    (∀ m : ℕ, (T.frontier S m).length ≤ width J τ + 1 ∧
      (extendWords S (T.frontier S m)).length ≤ n * e * (width J τ + 1)) ∧
    match T.violation k l with
    | none => True
    | some us =>
      let op := T.trial l us
      op.Within T.value (k+2) (testLimit n k) (testCount n k) ∧
        score T.value l < score T.value (T.execute op) ∧
        Bounded fuel (T.execute op)

def BatchBound := T.Bounded k (Fintype.card ι + 1) (List.replicate k 0)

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
