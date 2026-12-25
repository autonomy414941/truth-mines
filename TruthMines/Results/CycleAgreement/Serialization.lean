module

public import TruthMines.Results.CycleAgreement.Entry

/-!
# Linearizability at all cutoffs, including unbounded streams of repetitions
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

variable {k : ℕ} {V : Type}

namespace Schedule

variable {s : Schedule k} {a : Port k → Port k}

theorem cache_eq (h : s.Legal a) (H : s.History) (w : Window) (x : Call k → V) (r : ℕ) :
    cache ((earlier a H w r).map (Call.request x)) = entry a H w x r := by
  induction r with
  | zero =>
    funext i
    simp [earlier,cache,entry]
  | succ r ih =>
    rw [earlier]
    split
    next e =>
      obtain ⟨hc,he⟩ := e.choose_spec
      simp only [List.map_cons,Call.request,cache]
      rw [ih]
      exact entry_put h hc he _
    next e =>
      rw [ih]
      funext i
      exact (entry_constant _ (fun hi eq => e ⟨.first i,hi,eq⟩)).symm

theorem serial (h : s.Legal a) (H : s.History) (w : Window) (x : Call k → V) :
    Linearizes (cyclic k V)
      (fun c => H.has c ∧ w.seen (s.start c)) (fun c => H.has c ∧ w.seen (s.finish c))
      s.start s.finish (Call.request x) (s.returns a x) := by
  refine ⟨H.keep a w,s.place a,fun _ e => completed h e.1 e.2,fun _ e => started h e,
    s.place_inj a,fun _ _ _ _ e => real_time h e,?_⟩
  intro c hc
  refine ⟨earlier a H w (s.place a c),fun _ => earlier_mem _,earlier_order _ _ _ _,?_⟩
  unfold cyclic
  rw [cache_eq h]
  exact entry_reply h hc x

end Schedule

end TruthMines.Results.CycleAgreement
