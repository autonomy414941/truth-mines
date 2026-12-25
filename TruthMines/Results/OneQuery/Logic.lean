-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Program

/-!
# Witness projection and signed queries
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

theorem NP.congr {L K : Lang X} (h : NP A X L) (e : ∀ n x, L n x ↔ K n x) : NP A X K :=
  (show L = K from funext fun n => funext fun x => propext (e n x)) ▸ h

theorem Poly.np {L : Lang X} (h : P A X L) : NP A X L := by
  refine ⟨.unit, _, h.lift, ?_⟩
  funext n x
  exact propext ⟨fun e => ⟨(),e⟩, fun ⟨_,e⟩ => e⟩

theorem Poly.project {L : Lang (X ⊗ₛ Y)} (h : P A (X ⊗ₛ Y) L) : NP A X (project L) :=
  ⟨Y, L, h, rfl⟩

theorem NP.comp {L : Lang Y} {f : Map X Y} (h : NP A Y L) (g : Poly A X Y f) :
    NP A X (fun n x => L n (f n x)) := by
  obtain ⟨W,v,hv,rfl⟩ := h
  exact ⟨W, _, hv.comp (.pair g.lift (.snd .arg)), rfl⟩

theorem NP.lift {L : Lang X} (h : NP A X L) : NP A (X ⊗ₛ Y) (fun n x => L n x.1) :=
  h.comp (.fst .arg)

theorem NP.pull {L : Lang Y} (h : NP A Y L) : NP A (X ⊗ₛ Y) (fun n x => L n x.2) :=
  h.comp (.snd .arg)

theorem NP.ex {L : Lang (X ⊗ₛ Y)} (h : NP A (X ⊗ₛ Y) L) : NP A X (project L) := by
  obtain ⟨W,v,hv,rfl⟩ := h
  refine ⟨Y ⊗ₛ W, _, hv.comp (.pair (.pair (.fst .arg) (.fst (.snd .arg)))
    (.snd (.snd .arg))), ?_⟩
  funext n x
  exact propext ⟨fun ⟨y,w,e⟩ => ⟨(y,w),e⟩, fun ⟨t,e⟩ => ⟨t.1,t.2,e⟩⟩

theorem NP.both {L K : Lang X} (h : NP A X L) (g : NP A X K) :
    NP A X (fun n x => L n x ∧ K n x) := by
  obtain ⟨V,v,hv,rfl⟩ := h
  obtain ⟨W,w,hw,rfl⟩ := g
  refine ⟨V ⊗ₛ W, _, .both (hv.comp (.pair (.fst .arg) (.fst (.snd .arg))))
    (hw.comp (.pair (.fst .arg) (.snd (.snd .arg)))), ?_⟩
  funext n x
  exact propext ⟨fun ⟨⟨i,e⟩,⟨j,d⟩⟩ => ⟨(i,j),e,d⟩, fun ⟨t,e,d⟩ => ⟨⟨t.1,e⟩,t.2,d⟩⟩

theorem NP.either {L K : Lang X} (h : NP A X L) (g : NP A X K) :
    NP A X (fun n x => L n x ∨ K n x) := by
  obtain ⟨V,v,hv,rfl⟩ := h
  obtain ⟨W,w,hw,rfl⟩ := g
  refine ⟨V ⊗ₛ W, _, .either (hv.comp (.pair (.fst .arg) (.fst (.snd .arg))))
    (hw.comp (.pair (.fst .arg) (.snd (.snd .arg)))), ?_⟩
  funext n x
  exact propext ⟨fun e => e.elim
    (fun ⟨i,a⟩ => ⟨(i,blank W n),.inl a⟩) (fun ⟨j,b⟩ => ⟨(blank V n,j),.inr b⟩),
    fun ⟨t,e⟩ => e.imp (fun a => ⟨t.1,a⟩) (fun b => ⟨t.2,b⟩)⟩

theorem NP.all {L : Lang (X ⊗ₛ .idx p)} (h : NP A (X ⊗ₛ .idx p) L) :
    NP A X (fun n x => ∀ i : Ix p n, L n (x,i)) := by
  obtain ⟨V,v,hv,rfl⟩ := h
  let W := Shape.vec p V
  let g : Map ((X ⊗ₛ W) ⊗ₛ .idx p) ((X ⊗ₛ .idx p) ⊗ₛ V) :=
    fun _ t => ((t.1.1,t.2),t.1.2 t.2)
  have hg : Poly A _ _ g := .pair (.pair (.fst (.fst .arg)) (.snd .arg))
    (.get (.snd (.fst .arg)) (.snd .arg))
  refine ⟨W, _, .all (hv.comp hg), ?_⟩
  funext n x
  exact propext ⟨fun f => ⟨fun i => (f i).choose, fun i => (f i).choose_spec⟩,
    fun ⟨a,e⟩ i => ⟨a i,e i⟩⟩

theorem One.congr {L K : Lang X} (h : One A X L) (e : ∀ n x, L n x ↔ K n x) : One A X K :=
  (show L = K from funext fun n => funext fun x => propext (e n x)) ▸ h

theorem NP.one {L : Lang X} (h : NP A X L) : One A X L :=
  ⟨_,_,.lit False,h,fun n x => by simp⟩

theorem One.neg {L : Lang X} (h : One A X L) : One A X (compl L) := by
  obtain ⟨s,q,hs,hq,e⟩ := h
  exact ⟨_,_,hs.neg,hq,fun n x => by unfold compl; rw [e]; tauto⟩

theorem One.comp {L : Lang Y} {f : Map X Y} (h : One A Y L) (g : Poly A X Y f) :
    One A X (fun n x => L n (f n x)) := by
  obtain ⟨s,q,hs,hq,e⟩ := h
  exact ⟨_,_,hs.comp g,hq.comp g,fun n x => e n (f n x)⟩

theorem TwoToOne.branch (H : TwoToOne A) {Q T F : Lang X}
    (q : NP A X Q) (t : One A X T) (f : One A X F) :
    One A X (fun n x => if Q n x then T n x else F n x) :=
  H ⟨Q,T,F,q,t,f,fun _ _ => Iff.rfl⟩

theorem NP.ph {L : Lang X} (h : NP A X L) : PH A X L := by
  obtain ⟨_,_,v,rfl⟩ := h
  exact .ex (.basic v)

theorem One.code {L : Lang X} (h : One A X L) :
    ∃ (U V : Lang X), NP A X U ∧ NP A X V ∧ ∀ n x, L n x ↔ U n x ∧ ¬V n x := by
  obtain ⟨p,q,hp,hq,e⟩ := h
  exact ⟨_,_,hp.np.either hq,hp.np.both hq,fun n x => by rw [e]; tauto⟩

def LevelTwo (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ W : Shape, ∃ K : Lang (X ⊗ₛ W), NP A (X ⊗ₛ W) K ∧ L = project (compl K)

theorem LevelTwo.congr {L K : Lang X} (h : LevelTwo A X L)
    (e : ∀ n x, L n x ↔ K n x) : LevelTwo A X K :=
  (show L = K from funext fun n => funext fun x => propext (e n x)) ▸ h

theorem One.level {L : Lang X} (h : One A X L) : LevelTwo A X L := by
  obtain ⟨U,V,⟨W,w,hw,rfl⟩,hv,e⟩ := h.code
  refine ⟨W, _, hw.neg.np.either hv.lift, ?_⟩
  funext n x
  apply propext
  rw [e]
  exact ⟨fun ⟨⟨a,j⟩,k⟩ => ⟨a,fun z => z.elim (· j) k⟩,
    fun ⟨a,j⟩ => ⟨⟨a,Classical.byContradiction fun r => j (.inl r)⟩,fun r => j (.inr r)⟩⟩

theorem LevelTwo.ex {L : Lang (X ⊗ₛ Y)} (h : LevelTwo A (X ⊗ₛ Y) L) :
    LevelTwo A X (project L) := by
  obtain ⟨W,v,hv,rfl⟩ := h
  refine ⟨Y ⊗ₛ W, _, hv.comp (.pair (.pair (.fst .arg) (.fst (.snd .arg)))
    (.snd (.snd .arg))), ?_⟩
  funext n x
  exact propext ⟨fun ⟨y,w,e⟩ => ⟨(y,w),e⟩, fun ⟨t,e⟩ => ⟨t.1,t.2,e⟩⟩

theorem level_collapse (h : ∀ {U : Shape} {L : Lang U},
    LevelTwo A U L → LevelTwo A U (compl L)) {L : Lang X} (g : PH A X L) :
    LevelTwo A X L := by
  induction g with
  | basic b => exact b.np.one.level
  | neg _ i => exact h i
  | ex _ i => exact i.ex

end
end TruthMines.Results.OneQuery
