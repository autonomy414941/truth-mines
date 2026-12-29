module

public import TruthMines.Results.ParityPolicy.Heights
public import TruthMines.Results.ParityPolicy.Rank
public import TruthMines.Results.ParityPolicy.Reset
public import TruthMines.Results.ParityPolicy.Witness

/-!
Run the adaptive rank search using table operations and binary linear
systems. The starting rank is known from the matrix of the current
iteration. Resetting need only preserve the strict improvement.
-/

@[expose] public section

open Matrix Polynomial Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

open Search

variable {ι J τ α : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

namespace Tables

variable (T : Tables ι J τ)

theorem build_eq (l : Word ι) : T.buildMatrix l = matrix T.value l := by
  ext i j : 1
  exact T.evaluate_matrix l i j

theorem answer_eq (q : Test ι) : T.answer q = reply T.value q := by
  classical
  cases q with
  | rank l => rw [answer,bitRank_eq,build_eq]; rfl
  | signal l =>
    rw [answer,evaluate_eq]
    by_cases h : applyList l (C ∘ T.value) 0 = 0 <;> simp [reply,active,h]

theorem execute_eq (s : Search ι α) : T.execute s = s.eval T.value := by
  induction s with
  | done => rfl
  | ask q next ih => rw [execute,answer_eq,ih,Search.eval]

end Tables

theorem improve_spec (f : Bits ι → Bit) {k : ℕ} {l us : Word ι}
    (hl : l.length = k) (hs : Small (Fintype.card ι + 1) l)
    (hu : us.length = k+2) (hw : Small (liftLimit (Fintype.card ι) k) us)
    (hk : ∀ w ∈ us, matrix f l *ᵥ w = 0) (ha : active f us) :
    let op := improve (score f l) l us
    op.Within f (k+2) (testLimit (Fintype.card ι) k) (testCount (Fintype.card ι) k) ∧
      (op.eval f).length = k ∧ Small (Fintype.card ι + 1) (op.eval f) ∧
      score f l < score f (op.eval f) := by
  let n := Fintype.card ι
  let L := liftLimit n k + (n+1)
  have he : l ++ [] = l := List.append_nil _
  have hx : us ++ [] = us := List.append_nil _
  obtain ⟨hl',hr⟩ := climb_rank (f := f) (b := score f l) (l := l) (r := []) (us := us)
    (by rw [he]) (by rw [hu,hl]) (by rw [he]; exact hk) (by rw [hx]; exact ha)
  rw [hl,List.length_nil,add_zero] at hl'
  obtain ⟨hc,hs'⟩ := climb_cost (b := score f l) (f := f) (r := []) (L := L)
    (d := k+2) (hs.mono (Nat.le_add_left _ _)) (by simp [Small])
    (hw.mono (Nat.le_add_right _ _)) (by simp [hl]) (by simp [hu])
  rw [hl] at hc
  have hh : n + 1 ≤ L + (n+1) := Nat.le_add_left _ _
  obtain ⟨hc',hl'',hs'',hr'⟩ := reset_spec (f := f) (b := score f l+1) (r := [])
    (d := k+2) hh hs' (by simp [Small]) (by simp [hl']) (by rw [List.append_nil]; exact hr)
  rw [hl'] at hc'
  rw [hl',List.length_nil,add_zero] at hl''
  simp only [improve,eval_bind]
  exact ⟨hc.bind hc',hl'',hs'',hr'⟩

end

end TruthMines.ParityPolicy
