module

public import TruthMines.Results.ReadableSwap.Returns

/-!
# Closure under taking faces

A live swap that stays active after a cut still sees its original
slot value. If the cut commits a competitor it must either be lower
(which is impossible) or higher (which hides the live swap).
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk Post)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

variable {u : Write A V S D}

private theorem quiet (h : Fits M B x) (hc : c ∈ x.cuts univ)
    (hp : x.hit c = none) {f : P → Local D S} (hf : ∀ j, (x.cut c).select j (f j)) :
    Possible M B (x.cut c).mem f := by
  change Possible M B (Post.apply (x.hit c) x.mem) f
  rw [hp,Post.none_apply]
  apply h.joint
  intro j
  have hh := hf j
  by_cases e : j = c.1
  · subst j
    simp only [Disk.select,Disk.cut_self,Disk.cut_box] at hh
    cases hu : x.act c.1 with
    | none => simpa [Disk.select,hu] using (mem_erase.mp hh).2
    | some w =>
      have he := (h.valid _ _ hu).1
      have hn : c.2 ≠ w.src := fun eq => by
        have : x.hit c = some w := Post.fire_some.mpr ⟨hu,eq⟩
        rw [hp] at this
        contradiction
      have hm := (Disk.mem_cuts.mp hc).2.2
      rw [he,mem_insert,mem_singleton] at hm
      rw [he,hm.resolve_left hn] at hh
      simp only [Disk.select,hu]
      exact (mem_insert.mp (mem_erase.mp hh).2).resolve_right fun he' =>
        (mem_erase.mp hh).1 (mem_singleton.mp he')
  simpa only [Disk.select,Disk.cut_other e,hp,Post.none_trim,Disk.cut_away e] using hh

private theorem commit (h : Fits M B x) (hp : x.hit c = some u)
    {f : P → Local D S} (hf : ∀ j, (x.cut c).select j (f j)) :
    Possible M B (x.cut c).mem f := by
  obtain ⟨hu,he⟩ := Post.fire_some.mp hp
  obtain ⟨hb,_,b,r,hs,hr,ret⟩ := h.valid _ _ hu
  have hd : f c.1 = u.dst := by
    have H := hf c.1
    simp [Disk.select,hb,he] at H
    exact H.2
  let t := update f c.1 u.src
  let l j := match x.act j with
    | none => f j
    | some v => v.src
  have hl : Possible M B x.mem l := by
    apply h.joint
    intro j
    cases hj : x.act j with
    | none =>
      have hn : j ≠ c.1 := fun e => by rw [e,hu] at hj; contradiction
      simpa only [Disk.select,l,Disk.cut_other hn,hj,Post.trim_none,Disk.cut_away hn] using hf j
    | some v => simp [l,hj,Disk.select]
  obtain ⟨m,hm,hm',hm''⟩ := h.hidden hu hl (g := t) (by
    intro j
    by_cases e : j = c.1
    · subst j; exact .inr (.inl (by simp [l,t,hu]))
    have hh := hf j
    cases hj : x.act j with
    | none => exact .inr (.inl (by simp [l,t,e,hj]))
    | some w =>
      have el : l j = w.src := by simp [l,hj]
      have et : t j = f j := update_of_ne e _ _
      rw [el,et]
      by_cases eq : w.slot = u.slot ∧ w.rank < u.rank
      · simp only [Disk.select,Disk.cut_other e,hp,hj,Post.trim,ite_eq_left eq,
          Disk.cut_away e,(h.valid _ _ hj).1,mem_insert,mem_singleton] at hh
        exact .inr (hh.imp_right fun he => ⟨w,rfl,eq,rfl,he⟩)
      simp only [Disk.select,Disk.cut_other e,hp,hj,Post.trim,ite_eq_right eq] at hh
      exact .inr (.inl hh))
  have hi : t c.1 = some b := (update_self ..).trans hs
  have H := hm.swap hi hr (t := u.dst) (by
    by_cases e : u.dst = none
    · exact .inl e
    rw [hm'' e]
    exact .inr (ret.resolve_left e).1)
  have ef : update t c.1 u.dst = f := by rw [← hd]; simp [t]
  rw [hm',ef] at H
  change Possible M B (Post.apply (x.hit c) x.mem) f
  rw [hp]
  exact H

theorem Fits.cut (h : Fits M B x) (hc : c ∈ x.cuts univ) : Fits M B (x.cut c) := by
  refine ⟨h.shape.cut hc,?_,?_,?_⟩
  · intro j
    by_cases e : j = c.1
    · rw [e,Disk.cut_box,← card_pos,card_erase_of_mem (Disk.mem_cuts.mp hc).2.2]
      have := (Disk.mem_cuts.mp hc).2.1
      omega
    rw [Disk.cut_away e]
    exact h.full j
  · intro j v hv
    obtain ⟨e,he,hg⟩ := Disk.act_cut.mp hv
    obtain ⟨ha,hb,b,f,hs,hw,ht⟩ := h.valid _ _ he
    refine ⟨(Disk.cut_away e).trans ha,hb,b,f,hs,hw,ht.imp_right ?_⟩
    rintro ⟨hr,hl⟩
    refine ⟨?_,fun i u hu => hl _ _ (Disk.act_cut.mp hu).2.1⟩
    have hm : (x.cut c).mem v.slot = x.mem v.slot := by
      change Post.apply (x.hit c) x.mem v.slot = _
      cases hp : x.hit c with
      | none => rfl
      | some u =>
        apply update_of_ne
        intro eq
        have hu := (Post.fire_some.mp hp).1
        rcases lt_or_gt_of_ne (h.shape.dist _ (mem_univ _) _ (mem_univ _) e _ _ he hu eq)
          with lt | lt
        · exact hg _ hp ⟨eq,lt⟩
        exact hl _ _ hu ⟨eq.symm,lt⟩
    rw [hm]; exact hr
  intro f hf
  cases hp : x.hit c with
  | none => exact quiet h hc hp hf
  | some _ => exact commit h hp hf

end TruthMines.Results.ReadableSwap
