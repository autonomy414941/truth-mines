-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Train
public import TruthMines.Results.OneQuery.Records

/-!
# Signed zero-error questions for the hierarchy

Apply the finite learner to a projection of a negative test. The empty
version space and the covering list both admit signed verification. The
same simulation on a rejecting tape puts the complement back at level two.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

theorem One.either (H : TwoToOne A) {U V : Lang X} (u : One A X U) (v : One A X V) :
    One A X (fun n x => U n x ∨ V n x) := by
  refine (One.branch H u (Poly.lit True).np.one v).congr ?_
  intro n x
  by_cases h : U n x <;> simp [h]

theorem zero_test (H : TwoToOne A) {R : Shape} (hr : Fair R)
    {L : Lang X} {good : Lang R} {result : Lang (X ⊗ₛ R)}
    (g : One A R good) (h : One A (X ⊗ₛ R) result)
    (often : ∀ n, Rare 16 (fun r => ¬good n r))
    (sound : ∀ n x r, good n r → (result n (x,r) ↔ L n x)) : ZeroOne A X L := by
  let D := X ⊗ₛ R ⊗ₛ .bit
  have ok : One A D (fun n t => good n t.2.1) := g.comp (.fst (.snd .arg))
  have p : P A D (fun _ t => t.2.2) := .snd (.snd .arg)
  have m := h.comp (X := D) (.pair (.fst .arg) (.fst (.snd .arg)))
  let C : Lang D := fun n t => good n t.2.1 ∧ (t.2.2 ↔ result n (t.1,t.2.1))
  have hc : One A D C := by
    refine (One.branch H ok (One.select p m m.neg) (Poly.lit False).np.one).congr ?_
    rintro n ⟨x,r,b⟩
    have lemma' (a b c : Prop) :
        (if a then if b then c else ¬c else False) ↔ a ∧ (b ↔ c) := by split_ifs <;> tauto
    exact lemma' _ _ _
  refine ⟨R,hr,⟨C,hc,?_,?_⟩⟩
  · rintro n x r b ⟨u,w⟩
    exact w.trans (sound n x r u)
  · intro n x
    exact (often n).mono fun r no y => no ⟨result n (x,r),y,Iff.rfl⟩

theorem ZeroOne.neg_level {L : Lang X} (h : ZeroOne A X L) :
    LevelTwo A X (compl L) := by
  obtain ⟨R,_,⟨z⟩⟩ := h
  have e := z.one.comp (X := X ⊗ₛ R)
    (.pair (.fst .arg) (.pair (.snd .arg) (.lit False)))
  refine e.level.ex.congr ?_
  intro n x
  constructor
  · rintro ⟨r,t⟩
    exact (z.trueBit n x r False t).mpr
  · intro a
    obtain ⟨r,f⟩ := (z.works n x).avoid (by decide)
    obtain ⟨b,w⟩ := not_not.mp f
    have ne : ¬b := fun y => a ((z.trueBit n x r b w).mp y)
    exact ⟨r,by simpa only [ne] using w⟩

namespace Learn

theorem from_experiment (H : TwoToOne A) {K : Lang (X ⊗ₛ Y)} (hk : NP A _ K)
    (d : Decoder A K K) (b : Selector A d.useOn) (t : Teacher A K d.useOn) :
    ZeroOne A X (project (compl K)) := by
  let Z := X ⊗ₛ Y
  let R := tape Z
  let S := state Z
  let C := slate Z
  let final := train b t
  let L : Map R C := fun n r => b.propose n (r,final n r)
  have a : Access A R S final := train_fast b t H
  have f : Access A R C L := b.fast.comp H (Poly.arg.access.pair H a)
  let cover : Lang R := fun n r => ¬project (counter K d.useOn) n (L n r)
  let none : Lang R := fun n r => ¬∃ x, fits d.useOn n (final n r,x)
  have hc : One A R cover := f.read H
    ((counter_np hk d.fast).ex.one.neg.comp (.snd .arg))
  have hn : One A R none := a.read H
    ((fits_poly d.fast).project.one.neg.comp (.snd .arg))
  have ok := One.either H hc hn
  let U := X ⊗ₛ R
  let V : Lang (U ⊗ₛ C) := fun n u =>
    ∃ y, ¬found d.useOn n (u.2,u.1.1,y)
  have hv : NP A _ V := by
    let W := (U ⊗ₛ C) ⊗ₛ Y
    have j : Poly A W (C ⊗ₛ Z) (fun _ w => (w.1.2,w.1.1.1,w.2)) :=
      .pair (.snd (.fst .arg)) (.pair (.fst (.fst (.fst .arg))) (.snd .arg))
    exact ((found_poly d.fast).comp j).neg.project
  have yes := (f.pre (Z := U) (.snd .arg)).read H hv.one
  have no := d.short.ex.one.comp (X := U) (.fst .arg)
  have result := One.branch H (hc.comp (.snd .arg)) yes no
  refine zero_test H (fair Z) ok result ?_ ?_
  · intro n
    exact (unlucky d.useOn n).mono (fun r g y => g (train_wins b t y))
  · intro n x r h
    by_cases c : cover n r
    · erw [ite_eq_left c]
      constructor
      · rintro ⟨y,m⟩
        exact ⟨y,fun j => c ⟨(x,y),j,m⟩⟩
      · rintro ⟨y,j⟩
        exact ⟨y,fun ⟨_,_,g⟩ => j (d.checked _ _ _ g)⟩
    · erw [ite_eq_right c]
      have empty := h.resolve_left c
      constructor
      · rintro ⟨y,j⟩
        exact ⟨y,d.sound n _ j⟩
      · rintro ⟨y,j⟩
        refine ⟨y,byContradiction fun ne => empty ⟨(x,y),?_⟩⟩
        intro i v
        exact (d.exactOn n _ j ne _).mpr (train_clean b t n r i v)

end Learn

theorem LevelTwo.trial (H : TwoToOne A) {L : Lang X} (h : LevelTwo A X L) :
    ZeroOne A X L := by
  obtain ⟨Y,K,hk,rfl⟩ := h
  obtain ⟨d⟩ := decoder H hk hk
  obtain ⟨b⟩ := Learn.selector H d.fast
  obtain ⟨t⟩ := Learn.teacher H hk d.fast
  exact Learn.from_experiment H hk d b t

theorem all_trials (H : TwoToOne A) : AllTrials A :=
  fun g => (level_collapse (fun e => (e.trial H).neg_level) g).trial H

end
end TruthMines.Results.OneQuery
