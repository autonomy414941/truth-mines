module

public import TruthMines.Results.CycleAgreement.Calls

/-!
# A serialization retains every completed operation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

namespace Schedule

variable {k : ℕ} {s : Schedule k} {a : Port k → Port k}
    {H : s.History} {w : Window} {i j : Port k} {c : Call k}

theorem point_mono {d : Call k} (e : s.place a c ≤ s.place a d) :
    s.point a c ≤ s.point a d := le_of_not_gt (fun h => e.not_gt (point_lt h))

theorem started (h : s.Legal a) (hc : H.keep a w c) :
    H.has c ∧ w.seen (s.start c) := ⟨hc.1,w.down (point_in h c).1 hc.2⟩

theorem completed (h : s.Legal a) (hc : H.has c) (he : w.seen (s.finish c)) :
    H.keep a w c := ⟨hc,w.down (point_in h c).2 he⟩

theorem initial (h : s.Legal a) (hc : H.keep a w c) :
    H.keep a w (.first c.port) ∧ s.place a (.first c.port) ≤ s.place a c := by
  cases c with
  | first i => exact ⟨hc,le_rfl⟩
  | again i t =>
    obtain ⟨hi,ht⟩ := H.valid i t hc.1
    exact ⟨completed h hi (w.down ht.le hc.2), (real_time (c := .first i) (d := .again i t) h ht).le⟩

theorem before (h : s.Legal a) (hi : H.keep a w (.first i))
    (hj : s.stamp a j < s.stamp a i) : H.keep a w (.first j) := by
  have p := point_mono (show s.place a (.first j) ≤ s.place a (.first i) from hj.le)
  refine ⟨?_,w.down p hi.2⟩
  by_contra absent
  have e : s.finish (.first i) < s.start (.first j) := H.late i j hi.1 absent
  exact hj.asymm (real_time h e)

def occupies (a : Port k → Port k) (H : s.History) (w : Window) (r : ℕ) :=
  ∃ c, H.keep a w c ∧ s.place a c = r

/-- Fill the first r slots of the order, newest call first. -/
def earlier (a : Port k → Port k) (H : s.History) (w : Window) : ℕ → List (Call k)
  | 0 => []
  | r+1 => if e : occupies a H w r then e.choose :: earlier a H w r else earlier a H w r

theorem earlier_mem (r : ℕ) :
    c ∈ earlier a H w r ↔ H.keep a w c ∧ s.place a c < r := by
  induction r with
  | zero => simp [earlier]
  | succ r ih =>
    rw [earlier]
    split
    next e =>
      obtain ⟨h,he⟩ := e.choose_spec
      rw [List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨hc,lt⟩)
        · exact ⟨h,he.le.trans_lt (by omega)⟩
        · exact ⟨hc,by omega⟩
      · rintro ⟨hc,lt⟩
        by_cases q : s.place a c = r
        · exact .inl (s.place_inj a (q.trans he.symm))
        · exact .inr ⟨hc,by omega⟩
    next e =>
      rw [ih]
      refine and_congr_right (fun hc => ?_)
      have : s.place a c ≠ r := fun eq => e ⟨c,hc,eq⟩
      omega

theorem earlier_order (a : Port k → Port k) (H : s.History) (w : Window) (r : ℕ) :
    (earlier a H w r).Pairwise (fun i j => s.place a j < s.place a i) := by
  induction r with
  | zero => exact .nil
  | succ r ih =>
    rw [earlier]
    split
    next e =>
      refine List.pairwise_cons.mpr ⟨?_,ih⟩
      intro c hc
      rw [e.choose_spec.2]
      exact ((earlier_mem r).mp hc).2
    next => exact ih

end Schedule

end TruthMines.Results.CycleAgreement
