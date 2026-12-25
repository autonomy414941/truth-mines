-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Paths

/-!
# A gap is deterministic advice

We use the signed pair idea from Fortnow's two-query manuscript. Instead
of checking all local equations of an assignment tree, make a prediction
on a single deterministic greedy path. If every prediction has a positive
certificate, failure to recover a witness certifies a negative answer.
The source and target NP tests may have unrelated shapes.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

/-- A partial negative verifier and an advice procedure exact on gaps. -/
structure Advice (A : Oracle) {X Y : Shape} (K : Lang X) (T : Lang Y) where
  refute : Lang X
  useOn : Lang (X ⊗ₛ Y)
  short : NP A X refute
  fast : P A (X ⊗ₛ Y) useOn
  sound : ∀ n x, refute n x → ¬K n x
  exactOn : ∀ n x, ¬K n x → ¬refute n x → ∀ y, useOn n (x,y) ↔ T n y

/-- A checked advice procedure can only find true positive answers. -/
structure Decoder (A : Oracle) {X Y : Shape} (K : Lang X) (T : Lang Y)
    extends Advice A K T where
  checked : ∀ n x y, useOn n (x,y) → T n y

def gap (K R : Lang X) (n : ℕ) (x : El X n) := ¬K n x ∧ ¬R n x

namespace Advice

variable {K : Lang X} {T : Lang Y}

private theorem positive {u s t b c : Prop}
    (h : u ↔ (s ↔ ¬b)) (g : ¬u ↔ (t ↔ ¬c)) :
    (¬((s ↔ t) ∧ b ∧ c)) ∧ (¬(s ↔ t) ∧ (b ∨ c) → (¬s ↔ u)) := by
  tauto

private theorem negative {u s t b c : Prop}
    (h : u ↔ (s ↔ ¬b)) (g : u ↔ (t ↔ ¬c)) (e : ¬((s ↔ t) ∧ b ∧ c)) :
    ((s ↔ t) → (s ↔ u)) ∧ (¬(s ↔ t) → b ∨ c) := by
  tauto

/-- Turn two signed questions about each step into advice for T. -/
private theorem fromPair {v : Lang (X ⊗ₛ bits p)} (hv : P A (X ⊗ₛ bits p) v)
    {s t b c : Lang (Ask (X ⊗ₛ Y) p)}
    (hs : P A _ s) (ht : P A _ t) (hb : NP A _ b) (hc : NP A _ c)
    (H : ∀ n z, (if project v n z.1.1 then extend v n (z.1.1,z.2) else T n z.1.2)
      ↔ (s n z ↔ ¬b n z))
    (G : ∀ n z, (if project v n z.1.1 then ¬extend v n (z.1.1,z.2) else T n z.1.2)
      ↔ (t n z ↔ ¬c n z)) : Nonempty (Advice A (project v) T) := by
  let Z := X ⊗ₛ Y
  let D := Z ⊗ₛ .idx p
  let a := answers (compl s)
  have ha : Poly A Z (bits p) a := hs.neg.answers
  let ask : Map D (Ask Z p) := fun n z => prompt z.1 (a n z.1) z.2
  have hAsk : Poly A D (Ask Z p) ask := .prompt (.fst .arg) ha.lift (.snd .arg)
  let eq : Lang D := fun n z => s n (ask n z) ↔ t n (ask n z)
  have heq : P A D eq := (hs.comp hAsk).iff (ht.comp hAsk)
  let bad : Lang D := fun n z => eq n z ∧ b n (ask n z) ∧ c n (ask n z)
  have hbad : NP A D bad := heq.np.both ((hb.comp hAsk).both (hc.comp hAsk))
  let pred : Lang D := fun n z => ¬eq n z ∧ (b n (ask n z) ∨ c n (ask n z))
  have hpred : NP A D pred := heq.neg.np.both ((hb.comp hAsk).either (hc.comp hAsk))
  let R : Lang X := fun n x => ∃ y : El Y n, (∃ i : Ix p n, bad n ((x,y),i)) ∨
    (¬v n (x,a n (x,y)) ∧ ∀ i : Ix p n, pred n ((x,y),i))
  have hR : NP A X R :=
    (hbad.ex.either ((hv.comp (.pair (.fst .arg) ha)).neg.np.both hpred.all)).ex
  let V : Lang Z := fun n z => ∃ i : Ix p n, eq n (z,i) ∧ s n (ask n (z,i))
  have hV : P A Z V := .any (heq.both (hs.comp hAsk))
  refine ⟨R,V,hR,hV,?_,?_⟩
  · rintro n x ⟨y,e⟩ h
    have aux (i : Ix p n) : ¬bad n ((x,y),i) ∧ (pred n ((x,y),i) →
        (a n (x,y) i ↔ extend v n (prompt x (a n (x,y)) i))) := by
      let z := ask n ((x,y),i)
      have hz : project v n z.1.1 := h
      have u := H n z
      have r := G n z
      rw [ite_eq_left hz] at u r
      have w := positive u r
      exact ⟨w.1, fun hp => (answers_eq (compl s) n (x,y) i).trans (w.2 hp)⟩
    rcases e with ⟨i,hi⟩ | ⟨hv',he⟩
    · exact (aux i).1 hi
    · exact hv' (recover h (fun i => (aux i).2 (he i)))
  · intro n x h hr y
    have aux (i : Ix p n) : (eq n ((x,y),i) → (s n (ask n ((x,y),i)) ↔ T n y)) ∧
        (¬eq n ((x,y),i) → pred n ((x,y),i)) := by
      let z := ask n ((x,y),i)
      have hz : ¬project v n z.1.1 := h
      have u := H n z
      have r := G n z
      rw [ite_eq_right hz] at u r
      have e : ¬bad n ((x,y),i) := fun j => hr ⟨y,.inl ⟨i,j⟩⟩
      have w := negative u r e
      exact ⟨w.1,fun i' => ⟨i',w.2 i'⟩⟩
    have someEq : ∃ i : Ix p n, eq n ((x,y),i) := by
      by_contra! ne
      exact hr ⟨y,.inr ⟨fun e => h ⟨_,e⟩,fun i => (aux i).2 (ne i)⟩⟩
    obtain ⟨j,hj⟩ := someEq
    exact ⟨fun ⟨i,e,w⟩ => ((aux i).1 e).mp w,fun w => ⟨j,hj,((aux j).1 hj).mpr w⟩⟩

theorem exists_of_two (h : TwoToOne A) (hk : NP A X K) (ht : NP A Y T) :
    Nonempty (Advice A K T) := by
  obtain ⟨p,v,hv,rfl⟩ := hk.bits
  let D := Ask (X ⊗ₛ Y) p
  have u : NP A D (fun n z => project v n z.1.1) := hv.project.lift.lift
  have e : NP A D (fun n z => extend v n (z.1.1,z.2)) :=
    hv.extend.comp (.pair (.fst (.fst .arg)) (.snd .arg))
  have t : NP A D (fun n z => T n z.1.2) := ht.pull.lift
  obtain ⟨s,b,hs,hb,H⟩ := h.branch u e.one t.one
  obtain ⟨r,c,hr,hc,G⟩ := h.branch u e.one.neg t.one
  exact fromPair hv hs hr hb hc H G

end Advice

theorem decoder (h : TwoToOne A) {K : Lang X} {T : Lang Y}
    (hk : NP A X K) (ht : NP A Y T) : Nonempty (Decoder A K T) := by
  obtain ⟨p,v,hv,rfl⟩ := ht.bits
  obtain ⟨d⟩ := Advice.exists_of_two h hk hv.extend
  let F : Lang (Ask (X ⊗ₛ Y) p) := fun n t => d.useOn n (t.1.1,t.1.2,t.2)
  have fast : P A _ F := d.fast.comp (.pair (.fst (.fst .arg))
    (.pair (.snd (.fst .arg)) (.snd .arg)))
  let V : Lang (X ⊗ₛ Y) := fun n z => v n (z.2,answers F n z)
  have hV : P A _ V := hv.comp (.pair (.snd .arg) fast.answers)
  have check (n) (x : El X n) (y : El Y n) (e : V n (x,y)) : project v n y :=
    ⟨_,e⟩
  refine ⟨⟨d.refute,V,d.short,hV,d.sound,?_⟩,check⟩
  intro n x hx hr y
  refine ⟨check n x y,fun hy => recover hy ?_⟩
  intro i
  exact (answers_eq F n (x,y) i).trans
    (d.exactOn n x hx hr (prompt y (answers F n (x,y)) i))

end
end TruthMines.Results.OneQuery
