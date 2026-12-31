module

public import TruthMines.Results.SetAgreement.Space.Domain

/-!
# Realizing the faces

To realize a corner after an overwrite, execute precisely the hidden
posts needed at that corner, then the winning post. The hidden posts
need no information about the values they replace.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x : Disk P A V S}
  {i : P} {a : Disk.Place P S} {u : Post A V S}

omit [DecidableEq S] in
theorem Good.hidden (g : W.Good M) {m : A → V} {f t : P → S} {b : A}
    (h : W.ok m f)
    (change : ∀ i, f i = t i ∨ i ∈ W.team ∧ ∃ v, M.next (f i) = .write b v (t i)) :
    ∃ n, W.ok n t ∧ ∀ c, c ≠ b → n c = m c := by
  suffices ∀ T : Finset P, ∃ n, W.ok n (fun i => if i ∈ T then t i else f i) ∧
      ∀ c, c ≠ b → n c = m c by
    obtain ⟨n,hn,he⟩ := this W.team
    have e : (fun i => if i ∈ W.team then t i else f i) = t := by
      funext i
      split
      · rfl
      · rename_i hi
        exact (change i).resolve_right fun q => hi q.1
    exact ⟨n,e ▸ hn,he⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨m,by simpa using h,fun _ _ => rfl⟩
  | @insert j T hj ih =>
    obtain ⟨n,hn,he⟩ := ih
    let l i := if i ∈ T then t i else f i
    have eq : (fun i => if i ∈ insert j T then t i else f i) = update l j (t j) := by
      funext i
      by_cases e : i = j <;> simp [e,l]
    rw [eq]
    have ej : l j = f j := ite_eq_right hj
    rcases change j with e | ⟨hm,v,hv⟩
    · rw [← e,← ej,update_eq_self]
      exact ⟨n,hn,he⟩
    refine ⟨_,g.post n l hn j hm b v (t j) (ej.symm ▸ hv),fun c hc => ?_⟩
    exact (update_of_ne hc _ _).trans (he c hc)

theorem Fit.out_cut (h : W.Fit M x) (g : W.Good M) (ha : a ∈ x.cuts W.team)
    (hi : i ∉ W.team) : (x.cut a).Same W.back i := by
  obtain ⟨hp,_,_⟩ := Disk.mem_cuts.mp ha
  have hn : i ≠ a.1 := fun e => hi (e.symm ▸ hp)
  have he := h.outside i hi
  refine ⟨(Disk.cut_away hn).trans he.1,?_⟩
  rw [Disk.cut_other hn,he.2]
  cases hu : W.back.act i with
  | none => exact Post.trim_none _
  | some v =>
    refine Post.trim_some.mpr ⟨rfl,?_⟩
    intro w hw hl
    have hv := h.valid _ hp w (Post.fire_some.mp hw).1
    obtain ⟨hs,hb⟩ := g.safe _ hi _ hu
    by_cases ep : a.1 ∈ W.probe
    · have hq : w.slot ∈ W.extra := hv.2.2.2.1.elim (fun h => g.contains h) (·.2)
      have hr := hs (hl.1.symm ▸ hq)
      exact (not_lt.mpr hr) ((hv.2.2.2.2.1 ep) ▸ hl.2)
    have hq := (hv.2.2.2.2.2 ep).2
    have ht := hv.2.2.2.1.resolve_right fun he => ep he.1
    have hc := hb (hl.1.symm ▸ ht)
    rw [hl.1] at hc
    exact (not_lt.mpr hc) (lt_trans hl.2 hq)

theorem Fit.cut_quiet (h : W.Fit M x) (ha : a ∈ x.cuts W.team)
    (hp : x.hit a = none) {f : P → S} (hf : ∀ j ∈ W.team, (x.cut a).select j (f j)) :
    W.ok (x.cut a).mem f := by
  change W.ok (Post.apply (x.hit a) x.mem) f
  rw [hp,Post.none_apply]
  apply h.joint
  intro j hj
  have hh := hf j hj
  by_cases e : j = a.1
  · subst j
    simp only [Disk.select,Disk.cut_self,Disk.cut_box] at hh
    cases hu : x.act a.1 with
    | none => simpa [Disk.select,hu] using (mem_erase.mp hh).2
    | some w =>
      have he := (h.valid _ hj w hu).2.2.1
      have hn : a.2 ≠ w.src := fun eq => by
        have : x.hit a = some w := Post.fire_some.mpr ⟨hu,eq⟩
        rw [hp] at this
        contradiction
      have hm := (Disk.mem_cuts.mp ha).2.2
      rw [he,mem_insert,mem_singleton] at hm
      rw [he,hm.resolve_left hn] at hh
      simp only [Disk.select,hu]
      exact (mem_insert.mp (mem_erase.mp hh).2).resolve_right fun he' =>
        (mem_erase.mp hh).1 (mem_singleton.mp he')
  simpa only [Disk.select,Disk.cut_other e,hp,Post.none_trim,Disk.cut_away e] using hh

theorem Fit.cut_write (h : W.Fit M x) (g : W.Good M) (ha : a ∈ x.cuts W.team)
    (hp : x.hit a = some u) {f : P → S} (hf : ∀ j ∈ W.team, (x.cut a).select j (f j)) :
    W.ok (x.cut a).mem f := by
  obtain ⟨hi,_,_⟩ := Disk.mem_cuts.mp ha
  obtain ⟨hu,he⟩ := Post.fire_some.mp hp
  obtain ⟨hn,_,hb,_⟩ := h.valid _ hi _ hu
  have hd : f a.1 = u.dst := by
    have H := hf a.1 hi
    simp [Disk.select,hb,he] at H
    exact H.2
  let t := update f a.1 u.src
  let l j := if j ∈ W.team then
      match x.act j with
      | none => f j
      | some v => v.src
    else f j
  have hl : W.ok x.mem l := by
    apply h.joint
    intro j hj
    cases hj' : x.act j with
    | none =>
      have hjn : j ≠ a.1 := fun e => by rw [e,hu] at hj'; contradiction
      have hh := hf j hj
      simpa only [Disk.select,l,ite_eq_left hj,Disk.cut_other hjn,hj',Post.trim_none,
        Disk.cut_away hjn] using hh
    | some v => simp [l,hj,Disk.select,hj']
  have hc (j : P) :
      l j = t j ∨ j ∈ W.team ∧ ∃ v, M.next (l j) = .write u.slot v (t j) := by
    by_cases e : j = a.1
    · subst j
      left
      simp [l,t,hi,hu]
    by_cases hj : j ∈ W.team
    · have hh := hf j hj
      cases hj' : x.act j with
      | none => left; simp [l,t,e,hj,hj']
      | some w =>
        obtain ⟨hw,_,hw',_⟩ := h.valid _ hj _ hj'
        have el : l j = w.src := by simp [l,hj,hj']
        have et : t j = f j := update_of_ne e _ _
        rw [el,et]
        by_cases eq : w.slot = u.slot ∧ w.rank < u.rank
        · simp only [Disk.select,Disk.cut_other e,hp,hj',Post.trim,ite_eq_left eq,
            Disk.cut_away e,hw',mem_insert,mem_singleton] at hh
          rcases hh with hh | hh
          · exact .inl hh.symm
          exact .inr ⟨hj,w.val,by rw [hw,eq.1,hh]⟩
        left
        simp only [Disk.select,Disk.cut_other e,hp,hj',Post.trim,ite_eq_right eq] at hh
        exact hh.symm
    left
    simp [l,t,hj,e]
  obtain ⟨m,hm,hm'⟩ := g.hidden hl hc
  have H := g.post m t hm a.1 hi _ _ _ (by simpa [t] using hn)
  have em : update m u.slot u.val = update x.mem u.slot u.val := by
    funext j
    by_cases e : j = u.slot
    · simp [e]
    simp only [update_of_ne e,hm' j e]
  have ef : update t a.1 u.dst = f := by rw [← hd]; simp [t]
  rw [em,ef] at H
  change W.ok (Post.apply (x.hit a) x.mem) f
  rw [hp]
  exact H

theorem Fit.cut (h : W.Fit M x) (g : W.Good M) (ha : a ∈ x.cuts W.team) :
    W.Fit M (x.cut a) := by
  refine ⟨fun _ hi => h.out_cut g ha hi,?_,?_,?_,?_⟩
  · intro j hj
    by_cases e : j = a.1
    · rw [e,Disk.cut_box,← card_pos,card_erase_of_mem (Disk.mem_cuts.mp ha).2.2]
      have := (Disk.mem_cuts.mp ha).2.1
      omega
    rw [Disk.cut_away e]
    exact h.full j hj
  · intro j hj v hv
    obtain ⟨e,he,_⟩ := Disk.act_cut.mp hv
    have H := h.valid _ hj _ he
    unfold Valid
    rw [Disk.cut_away e]
    exact H
  · intro j hj k hk e v w hv hw
    exact h.distinct _ hj _ hk e v w (Disk.act_cut.mp hv).2.1 (Disk.act_cut.mp hw).2.1
  intro f hf
  cases hp : x.hit a with
  | none => exact h.cut_quiet ha hp hf
  | some w => exact h.cut_write g ha hp hf

theorem Level.cut {b : ℕ} (h : W.Level M (b+1) x) (g : W.Good M)
    (ha : a ∈ x.cuts W.team) : W.Level M b (x.cut a) :=
  ⟨h.1.cut g ha,by have := Disk.dim_cut ha; have := h.2; omega⟩

theorem Level.down {b : ℕ} (h : W.Level M b x) (g : W.Good M)
    (ha : a ∈ x.cuts W.team) : W.Level M b (x.cut a) :=
  Level.cut (W := W) (M := M) ⟨h.1,Nat.le_succ_of_le h.2⟩ g ha

theorem Level.bd {b : ℕ} (g : W.Good M) (h : W.Level M (b+1) x) :
    On (W.Level M b) (Disk.bd W.team x) :=
  Disk.bd_on fun _ ha => h.cut g ha

end TruthMines.Results.SetAgreement.Space.Scene
