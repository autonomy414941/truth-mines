module

public import TruthMines.Results.TwoRegisters.Block

/-!
# Induction across overlapping rounds

Suppose both entries have reached r + 1 and there is a remaining
round-r scan. At the first such scan neither entry can still be above
r, as this would give an early return. By stability for r both entries
must have tag r. They were therefore written by a delayed pair of
round-r posts, which the block lemma forbids.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters.Exec

variable {D : Type} [Inhabited D] {E : Exec D} {s t u r : ℕ} {i : Name}

theorem High.weaken (h : E.High (r+1) t) : E.High r t :=
  fun j => le_trans (Nat.le_succ _) (h j)

theorem Round.advanced (F : E.Round r) (h : E.High (r+1) s) :
    ∃ k, F.time k < s := by
  obtain ⟨u,hu,_,he,_⟩ :=
    source (show 0 < (E.mem s .left).tag from Nat.lt_of_succ_le
      (le_trans (Nat.succ_le_succ (Nat.zero_le r)) (h _)))
  refine ⟨(E.mem s .left).owner,lt_of_not_ge ?_⟩
  intro hn
  have g := E.mono (E.mem s .left).owner (hu.le.trans hn)
  rw [he,F.number] at g
  exact (h .left).not_gt (Nat.lt_succ_of_le g)

theorem Round.past (F : E.Round r) (st : E.Stable r)
    (h : E.High (r+1) s) (i : Name) : F.time i < s := by
  classical
  by_contra! hi
  have ex : ∃ t, s ≤ t ∧ ∃ x, E.Read x t ∧ E.rd x t = r :=
    ⟨F.time i,hi,i,⟨(F.normal i).1,.inr (F.normal i).2.1⟩,F.number i⟩
  let t := Nat.find ex
  have he : s ≤ t ∧ ∃ x, E.Read x t ∧ E.rd x t = r := Nat.find_spec ex
  obtain ⟨hs,x,hx,hr⟩ := he
  have posts (j : Slot) : ∃ y u, s ≤ u ∧ u < t ∧ E.Post j y u ∧ E.rd y u = r := by
    have e : (E.mem t j).tag = r :=
      le_antisymm (F.no_late hx hr j) (st h.weaken hs j)
    obtain ⟨y,u,hu,hp,hm,hl⟩ := writer (e.symm ▸ F.positive : 0 < (E.mem t j).tag)
    refine ⟨y,u,?_,hu,hp,?_⟩
    · by_contra! us
      have g := mem_same (E := E) (j := j) hs (fun v hv => hl v (us.trans_le hv))
      rw [g] at e
      exact (h j).not_gt (Nat.lt_succ_of_le e.le)
    rw [hm] at e
    exact e
  obtain ⟨y,l,sl,lt,p,el⟩ := posts .left
  obtain ⟨z,b,sb,bt,q,eb⟩ := posts .right
  obtain ⟨k,ks⟩ := F.advanced h
  exact F.no_block st ks sl lt sb bt p el q eb fun w v sv vt hv ev =>
    Nat.find_min ex vt ⟨sv,w,hv,ev⟩

theorem Round.protect (F : E.Round r) (st : E.Stable r) : E.Stable (r+1) := by
  intro s t h le
  induction t, le using Nat.le_induction with
  | base => exact h
  | succ t hs ih =>
    intro j
    rcases E.mem_step j t with ⟨e,_⟩|⟨k,_,e⟩ <;> rw [e]
    · exact ih j
    change r+1 ≤ E.rd k t
    rw [← F.number k,← (F.normal k).inc]
    exact E.mono k ((F.past st h k).trans_le hs)

theorem stable_to (h : ∀ s, 0 < s → s < r → Nonempty (E.Round s))
    (hr : 0 < r) : E.Stable r := by
  induction r, hr using Nat.le_induction with
  | base => exact Stable.first E
  | succ s hs ih =>
    obtain ⟨F⟩ := h s hs (Nat.lt_succ_self _)
    exact F.protect (ih (fun t ht hu => h _ ht (by omega)))

end TruthMines.Results.TwoRegisters.Exec
