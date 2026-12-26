-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Records

/-!
# The ordinary bounded-error criterion

The BPP test is total on all pairs, including invalid witnesses. For the
reverse simulation, all valid witnesses give the same answer. Two adaptive
questions suffice without an oracle search for a canonical witness.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

theorem certified (H : TwoToOne A) (T : AllTrials A) {L : Lang X} (h : PH A X L) :
    Certified A X L := by
  obtain ⟨R,hr,⟨z⟩⟩ := T h
  obtain ⟨s,q,hs,hq,e⟩ := z.one
  let Y := X ⊗ₛ R ⊗ₛ .bit
  obtain ⟨J,hj,⟨a⟩⟩ := alternative H hq T
  obtain ⟨d⟩ := decoder H a.flag hq
  obtain ⟨W,v,hv,eq⟩ := d.short
  let valid : Lang W := fun n w => v n ((),w)
  have hvalid : P A W valid := hv.comp (.pair .unit .arg)
  have cert (n) : (∃ w, valid n w) ↔ d.refute n () := by rw [eq]; rfl
  have hit (n) (x : El X n) : L n x ↔ ∃ r, z.claim n (x,r,True) := by
    constructor
    · intro hl
      obtain ⟨r,f⟩ := (z.works n x).avoid (by decide)
      obtain ⟨b,g⟩ := not_not.mp f
      have hb := (z.trueBit n x r b g).mpr hl
      exact ⟨r,by simpa only [hb] using g⟩
    · rintro ⟨r,g⟩
      exact (z.trueBit n x r True g).mp trivial
  let j : Map (X ⊗ₛ R) Y := fun _ y => (y.1,y.2,True)
  have hmap : Poly A _ _ j := .pair (.fst .arg) (.pair (.snd .arg) (.lit True))
  let V : Lang Y := fun n y => (s n y ∧ a.no n y) ∨ (¬s n y ∧ q n y)
  have hV : NP A _ V := (hs.np.both a.short).either (hs.neg.np.both hq)
  let U : Lang Y := fun n y => s n y ↔ ¬d.useOn n ((),y)
  have hU : P A _ U := hs.iff (d.fast.comp (.pair .unit .arg)).neg
  have mask : NP A X (fun n _ => a.ready n ()) := a.flag.comp .unit
  have F := H.branch mask (hV.comp hmap).ex.one (hU.comp hmap).project.one
  let B : Lang (X ⊗ₛ W) := fun n u => valid n u.2 ∧ L n u.1
  refine ⟨W,valid,B,_,hvalid,?_,F,fun _ _ _ => Iff.rfl,?_⟩
  · let D := (X ⊗ₛ W) ⊗ₛ R ⊗ₛ J
    let Q : Map D Y := fun _ u => (u.1.1,u.2.1,True)
    have hQ : Poly A D Y Q := .pair (.fst (.fst .arg))
      (.pair (.fst (.snd .arg)) (.lit True))
    let M : Lang D := fun n u => valid n u.1.2 ∧ (s n (Q n u) ↔ ¬a.test n (u.2.2,Q n u))
    have hM : P A D M := hvalid.pull.lift.both ((hs.comp hQ).iff
      (a.fast.comp (.pair (.snd (.snd .arg)) hQ)).neg)
    refine ⟨_,.pair hr hj,M,hM,?_⟩
    rintro n ⟨x,w⟩
    by_cases b : valid n w
    · have ready := d.sound n () ((cert n).mp ⟨w,b⟩)
      have bad : Rare 8 (fun r : El R n × El J n =>
          (¬∃ b : Prop, z.claim n (x,r.1,b)) ∨ misses q a.test n r.2) :=
        (z.works n x).first.union (a.works n ready).second
      refine (bad.weaken (by decide : 3 ≤ 8)).mono ?_
      rintro ⟨r,u⟩ fail
      by_contra! no
      obtain ⟨⟨c,hc⟩,ok⟩ := no
      have truebit : z.claim n (x,r,True) ↔ L n x := by
        refine ⟨fun t => (z.trueBit n x r True t).mp trivial,fun hl => ?_⟩
        have hc' := (z.trueBit n x r c hc).mpr hl
        simpa only [hc'] using hc
      have t (y : El Y n) : a.test n (u,y) ↔ q n y :=
        ⟨a.checked n u y,fun hy => byContradiction (fun j' => ok ⟨y,hy,j'⟩)⟩
      apply fail
      change (valid n w ∧ (s n (x,r,True) ↔ ¬a.test n (u,(x,r,True)))) ↔
        valid n w ∧ L n x
      rw [t (x,r,True), ← e n (x,r,True),truebit]
    · exact Rare.never (fun _ f => f (iff_of_false (fun h => b h.1) (fun h => b h.1)))
  · intro n f x
    rw [hit]
    by_cases y : a.ready n ()
    · rw [ite_eq_left y]
      apply exists_congr
      intro r
      have g (t : El Y n) : a.no n t ↔ ¬q n t :=
        ⟨a.sound n t, a.complete n y t⟩
      change V n (x,r,True) ↔ z.claim n (x,r,True)
      unfold V
      rw [g (x,r,True),e n (x,r,True)]
      tauto
    · rw [ite_eq_right y]
      apply exists_congr
      intro r
      have g := d.exactOn n () y (mt (cert n).mpr f) (x,r,True)
      change U n (x,r,True) ↔ z.claim n (x,r,True)
      unfold U
      rw [g,e n (x,r,True)]

theorem Certified.one (H : TwoToOne A)
    (h : ∀ {Y : Shape} {K : Lang Y}, BPP A Y K → One A Y K)
    {L : Lang X} (z : Certified A X L) : One A X L := by
  obtain ⟨W,v,B,F,hv,hb,hf,g,f⟩ := z
  obtain ⟨s,q,hs,hq,e⟩ := h hb
  have valid : NP A (X ⊗ₛ W) (fun n t => v n t.2) := hv.np.pull
  have ask := valid.both hq
  have answer := H.branch ask.ex (ask.both hs.neg.np).ex.one (valid.both hs.np).ex.one
  refine (H.branch valid.ex answer hf).congr ?_
  intro n x
  have test (w : El W n) (hw : v n w) : L n x ↔ (s n (x,w) ↔ ¬q n (x,w)) :=
    (and_iff_right hw).symm.trans ((g n x w).symm.trans (e n (x,w)))
  unfold project
  by_cases a : ∃ w, v n w
  · rw [ite_eq_left a]
    by_cases b : ∃ w, v n w ∧ q n (x,w)
    · rw [ite_eq_left b]
      constructor
      · rintro ⟨w,⟨t,u⟩,r⟩
        exact (test w t).mpr (iff_of_false r (not_not_intro u))
      · intro y
        obtain ⟨w,t,u⟩ := b
        exact ⟨w,⟨t,u⟩,fun j => ((test w t).mp y).mp j u⟩
    · rw [ite_eq_right b]
      constructor
      · rintro ⟨w,t,r⟩
        exact (test w t).mpr (iff_of_true r (fun j => b ⟨w,t,j⟩))
      · intro y
        obtain ⟨w,t⟩ := a
        exact ⟨w,t,((test w t).mp y).mpr (fun j => b ⟨w,t,j⟩)⟩
  · rw [ite_eq_right a]
    exact f n a x

theorem flat_of_bpp (H : TwoToOne A) (T : AllTrials A)
    (h : ∀ {Y : Shape} {K : Lang Y}, BPP A Y K → One A Y K) :
    Flat A :=
  fun hz => (certified H T hz).one H h

end
end TruthMines.Results.OneQuery
