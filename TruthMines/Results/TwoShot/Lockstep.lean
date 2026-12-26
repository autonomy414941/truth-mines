module

public import TruthMines.Results.TwoShot.Leader

/-!
# If leaders differ, every process has started before anyone finishes
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

noncomputable def lock (p : P) : List P → P → Program P T P
  | [], x => .done x
  | e :: l, x => (exchange e p x).bind (lock p l)

def lockTags : List P → Tag P → Prop
  | [], _ => False
  | e :: l, t => exchangeTags e t ∨ lockTags l t

theorem lockTags_iff (l : List P) (t : Tag P) :
    lockTags l t ↔ ∃ e ∈ l, t = .vote e ∨ t = .notice e := by
  induction l with
  | nil => simp [lockTags]
  | cons e l ih => simp [lockTags,exchangeTags,Only,ih]

theorem lock_cost (p : P) (l : List P) (x : P) :
    Budget (T := T) (lockTags l) (3*l.length) 0 (lock p l x) := by
  induction l generalizing x with
  | nil => exact ret_cost _
  | cons e l ih =>
    rw [lock,List.length_cons,show 3*(l.length+1) = 3 + 3*l.length by omega]
    exact (exchange_cost _ _ _).bind ih

theorem lock_spec {l : List P} {x y : P → P} (hL : Start L) (hl : l.Nodup)
    (h : All L (lockTags l) (fun p => lock p l (x p)) a b y) :
    From a b x y ∧ Aligned a b l y := by
  induction l generalizing a x with
  | nil =>
    refine ⟨?_,by simp [Aligned]⟩
    intro p
    have r := h.run p trivial
    rw [lock] at r
    exact ⟨p,r.le,r.ret.1.symm⟩
  | cons e l ih =>
    let : Nonempty P := ⟨e⟩
    obtain ⟨he,hl⟩ := List.nodup_cons.mp hl
    unfold All at h
    simp only [lock] at h
    change Batch _ _ (fun t => exchangeTags e t ∨ lockTags l t) _ _ _ _ at h
    obtain ⟨d,k,h₁,h₂⟩ := h.split (fun _ => (exchange_cost _ _ _).uses)
      (fun _ _ => (lock_cost _ _ _).uses)
      (by simp [exchangeTags,lockTags_iff,Only]; grind)
    obtain ⟨start,align⟩ := exchange_spec hL h₁
    obtain ⟨finish,rest⟩ := ih hl h₂
    constructor
    · intro p
      obtain ⟨q,hq,hp⟩ := finish p
      obtain ⟨r,hr,hq'⟩ := start q
      exact ⟨r,hr.trans hq,hp.trans hq'⟩
    · intro w hw p hp
      rcases List.mem_cons.mp hw with h | h
      · subst w
        obtain ⟨z,hz⟩ := align e (by simp) p ((h₂.le trivial).trans hp)
        refine ⟨z,?_⟩
        intro q
        obtain ⟨i,_,hi⟩ := finish q
        exact hi.trans (hz i)
      · exact rest w h p (hp.trans (h₁.le trivial))

end Wire

end TruthMines.Results.TwoShot
