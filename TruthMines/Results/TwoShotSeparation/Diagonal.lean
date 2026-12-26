module

public import TruthMines.Results.TwoShotSeparation.Forced
public import TruthMines.Results.TwoShot.Route

/-!
# The safe full vectors have two disconnected components
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {x : Contest Bool gate} {f : Rule Bool gate} {w : Bool → Bool}
    {q : Queries Bool gate}

theorem firsts (m : Marks x w) (i : Bool) (q : Queries Bool gate) (z : Bool → Option gate.Reply) :
    x.Hist silent q z (fun _ _ => True) (x.team i) Set.univ ∅ (Stage.two (w i) false) := by
  have he : Set.univ = insert (!i) (insert i (∅ : Set Bool)) := by
    ext j; cases i <;> cases j <;> simp
  rw [he,show (Stage.two (w i) false : gate.State) =
      nextState x (!i) (nextState x i x.start) by
    simp only [nextState,m.first,m.start]; rfl]
  refine .first (.first .nil i (by simp) (fun _ => rfl) ?_) (!i) (by simp) (by simp) ?_
  · rw [m.start,m.first]; rfl
  · rw [m.start,m.first,m.first]; rfl

theorem single_probe (m : Marks x w) (i p : Bool) (q : Queries Bool gate) :
    x.CanSee Set.univ silent q (fun _ _ => True) p
      (gate.probe (Stage.two (w i) false) (q p)).2 (x.team i) := by
  let z := fun (_ : Bool) => (gate.probe (Stage.two (w i) false) (q p)).2
  exact ⟨_,_,_,_,_,_,(firsts m i q z).second p trivial (by simp) (fun _ _ => trivial) rfl,
    le_rfl,Set.subset_univ _,by simp,fun _ _ => rfl,fun _ _ => rfl,rfl⟩

theorem must_probe (m : Marks x w) (h : x.Good silent q) (p : Bool) :
    ∃ c : Bool, q p = some (Op.probe c) := by
  have h₀ := single_probe m false p q
  have h₁ := single_probe m true p q
  have hp : (gate.probe (Stage.two (w false) false) (q p)).2 ≠
      (gate.probe (Stage.two (w true) false) (q p)).2 := by
    intro he
    rw [he] at h₀
    exact opposed x false (h p _ _ _ h₀ h₁)
  cases eq : q p with
  | none => rw [eq] at hp; exact (hp rfl).elim
  | some a =>
    change Op at a
    cases a with
    | mark => rw [eq] at hp; exact (hp rfl).elim
    | probe => exact ⟨_,rfl⟩

theorem spoiled (m : Marks x w) (i p : Bool)
    (ht : q p = some (Op.probe true)) (hf : q (!p) = some (Op.probe false)) :
    x.CanSee Set.univ silent q (fun _ _ => True) p (some false) (x.team i) := by
  let z : Bool → Option gate.Reply := update (fun _ => some (w i)) p (some false)
  have he := (firsts m i q z).second (!p) trivial (by simp) (fun _ _ => trivial) (by
    rw [hf]
    simp only [z,update_of_ne (show (!p) ≠ p by simp)]
    rfl)
  refine ⟨_,_,_,_,_,_,he.second p trivial (by simp) (fun _ _ => trivial) ?_,
    le_rfl,Set.subset_univ _,by simp,fun _ _ => rfl,fun _ _ => rfl,by simp [z]⟩
  rw [hf,ht]
  simp only [z,update_self]
  rfl

theorem diagonal (m : Marks x w) (h : x.Good silent q) : ∀ i j, q i = q j := by
  have bad (p : Bool) (hp : q p = some (Op.probe true)) (hq : q (!p) = some (Op.probe false)) :
      False := opposed x false (h _ _ _ _ (spoiled m false p hp hq) (spoiled m true p hp hq))
  have eq : q false = q true := by
    obtain ⟨c,hc⟩ := must_probe m h false
    obtain ⟨d,hd⟩ := must_probe m h true
    cases c <;> cases d
    · exact hc.trans hd.symm
    · exact (bad true hd hc).elim
    · exact (bad false hc hd).elim
    · exact hc.trans hd.symm
  rintro (_|_) (_|_) <;> simp [eq]

theorem component {q' : Queries Bool gate} (m : Marks x w)
    (h : Relation.ReflTransGen (x.Join silent) q q') : q = q' := by
  induction h with
  | refl => rfl
  | @tail b c _ h ih =>
    obtain ⟨hb,hc,i,hi⟩ := h
    exact ih.trans (funext fun j => (diagonal m hb j i).trans (hi.trans (diagonal m hc i j)))

theorem no_gate_pass : ¬Pass Bool gate := by
  rintro ⟨x,f,h⟩
  obtain ⟨w,m⟩ := forced h
  have hl (i : Bool) : Full [i,!i] := by
    cases i <;> exact ⟨by simp,by rintro (_|_) <;> simp⟩
  have hs (i : Bool) : f.pick [i,!i] silent i = some (Op.probe (w i)) := by
    rw [← solo_probe h m i]
    exact (f.stable (l := [i]) ⟨[!i],rfl⟩ (hl i).1 (fun _ _ => rfl) i (by simp)).symm
  have eq := h.along _ _ (hl false) (hl true) silent
  have hg' := Passes.full_good h (hl false) silent
  have hh := diagonal m hg' false true
  rw [hs false,component m eq,hs true] at hh
  have e := Op.probe.inj (Option.some.inj hh)
  have he := m.opp false
  change w true = _ at he
  simp [← e] at he

end TruthMines.Results.TwoShotSeparation
