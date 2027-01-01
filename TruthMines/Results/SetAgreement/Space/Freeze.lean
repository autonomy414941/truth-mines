module

public import TruthMines.Results.SetAgreement.Space.Faces

/-!
# Freezing specified active coordinates

A frozen coordinate keeps its source state in the configuration
domain. Its two possible faces count towards the original degree, but
it contributes no boundary in the smaller team.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {F J : Finset P} {i : P} {u : Post A V S} {C : Finset A} {r : A → ℚ}

structure Pins (W : Scene P A V S) (M : Protocol P A V S D) (x : Disk P A V S)
    (F : Finset P) : Prop where
  fit : W.Fit M x
  sub : F ⊆ W.team
  active : ∀ i ∈ F, ∃ u, x.act i = some u

def freeze (W : Scene P A V S) (x : Disk P A V S) (F : Finset P) (C : Finset A)
    (r : A → ℚ) : Scene P A V S where
  team := W.team \ F
  probe := W.probe \ F
  slots := C
  extra := W.extra
  floor := W.floor
  cap := r
  back := x
  ok m f := W.ok m fun i => if i ∈ F then
      match x.act i with
      | none => f i
      | some v => v.src
    else f i

def Follows (x y : Disk P A V S) (F : Finset P) := ∀ i ∈ F, y.Same x i

structure Limits (W : Scene P A V S) (x : Disk P A V S) (F : Finset P)
    (C : Finset A) (r : A → ℚ) : Prop where
  slots : C ⊆ W.slots
  pos : ∀ a, W.floor < r a
  le : ∀ a, r a ≤ W.cap a
  high : ∀ i ∈ F, ∀ u, x.act i = some u → u.slot ∈ C → r u.slot ≤ u.rank

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem Rank.lower (h : W.Rank i u) : W.floor ≤ u.rank := by
  by_cases e : i ∈ W.probe
  · rw [h.1 e]
  exact (h.2 e).1.le

omit [DecidableEq A] in
theorem Pins.same (h : (W.freeze x F C r).Fit M y) : Follows x y F :=
  fun _ hi => h.outside _ (fun he => (mem_sdiff.mp he).2 hi)

omit [DecidableEq P] [DecidableEq A] in
theorem Pins.card (p : W.Pins M x F) (e : Follows x y F) (hi : i ∈ F) :
    (y.box i).card = 2 := by
  obtain ⟨v,hv⟩ := p.active i hi
  rw [(e i hi).1]
  exact p.fit.card (p.sub hi) hv

omit [DecidableEq A] in
theorem Pins.dim (p : W.Pins M x F) (e : Follows x y F) :
    y.dim W.team = y.dim (W.team \ F) + F.card := by
  have hc : y.dim F = F.card := by
    unfold Disk.dim weight
    rw [sum_congr rfl (g := fun _ => 1) (fun i hi => by rw [p.card e hi])]
    simp
  simpa only [sdiff_union_of_subset p.sub,hc] using
    Disk.dim_union (T := W.team \ F) (U := F) sdiff_disjoint y

omit [DecidableEq A] [DecidableEq S] in
theorem freeze_probe (hi : i ∉ F) :
    i ∈ (W.freeze x F C r).probe ↔ i ∈ W.probe := by
  simp [freeze,hi]

theorem Pins.good (p : W.Pins M x F) (g : W.Good M) (l : W.Limits x F C r) :
    (W.freeze x F C r).Good M := by
  let L (f : P → S) (i : P) := if i ∈ F then
      match x.act i with
      | none => f i
      | some v => v.src
    else f i
  have ele (f : P → S) (j : P) (hj : j ∉ F) : L f j = f j := ite_eq_right hj
  have upd (f : P → S) (j : P) (hj : j ∉ F) (t : S) :
      L (update f j t) = update (L f) j t := by
    funext k
    by_cases e : k = j
    · subst k
      simp [ele _ j hj]
    simp [L,e]
  refine ⟨g.fresh, fun _ h => mem_sdiff.mpr ⟨g.subset (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩, le_trans (card_le_card sdiff_subset)
    g.size, l.slots.trans g.contains, l.pos, ?_, ?_, ?_, ?_⟩
  · intro j hj v hv
    change x.act j = some v at hv
    by_cases h : j ∈ F
    · exact ⟨fun _ => (p.fit.valid _ (p.sub h) _ hv).2.2.2.2.lower,l.high j h v hv⟩
    have hn : j ∉ W.team := fun he => hj (mem_sdiff.mpr ⟨he,h⟩)
    obtain ⟨ha,hb⟩ := g.safe _ hn _ ((p.fit.outside j hn).2.symm.trans hv)
    exact ⟨ha,fun hs => le_trans (l.le _) (hb (l.slots hs))⟩
  · intro m f h j hj s hs
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
    change W.ok m (L (update f j (s m)))
    rw [upd f j hn]
    exact g.read _ (L f) h j hm s (by rw [ele _ j hn,hs])
  · intro m f h j hj a v t hs
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
    change W.ok _ (L (update f j t))
    rw [upd f j hn]
    exact g.post _ (L f) h j hm a v t (by rw [ele _ j hn,hs])
  intro m f h j hj
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
  exact (ele f j hn) ▸ g.solo _ (L f) h j hm

omit [DecidableEq A] in
theorem Pins.lower (p : W.Pins M x F) (h : W.Fit M y) (e : Follows x y F)
    (v : ∀ i ∈ W.team \ F, ∀ u, y.act i = some u →
      (W.freeze x F C r).Allow i u.slot ∧ (W.freeze x F C r).Rank i u) :
    (W.freeze x F C r).Fit M y := by
  refine ⟨?_,fun _ hj => h.full _ (mem_sdiff.mp hj).1,?_,?_,?_⟩
  · intro j hj
    by_cases hf : j ∈ F
    · exact e j hf
    have hn : j ∉ W.team := fun he => hj (mem_sdiff.mpr ⟨he,hf⟩)
    exact (h.outside _ hn).trans (p.fit.outside _ hn).symm
  · intro j hj w hw
    obtain ⟨a,b,c,_⟩ := h.valid j (mem_sdiff.mp hj).1 w hw
    exact ⟨a,b,c,v j hj w hw⟩
  · intro j hj k hk
    exact h.distinct _ (mem_sdiff.mp hj).1 _ (mem_sdiff.mp hk).1
  intro f hf
  apply h.joint
  intro j hj
  by_cases he : j ∈ F
  · obtain ⟨w,hw⟩ := p.active _ he
    simp [Disk.select,(e j he).2,hw,he]
  simpa only [ite_eq_right he] using hf j (mem_sdiff.mpr ⟨hj,he⟩)

omit [DecidableEq A] in
theorem Limits.valid (l : W.Limits x F C r) (hi : i ∉ F)
    (h : (W.freeze x F C r).Valid M y i u) : W.Valid M y i u := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  have ep := freeze_probe (W := W) (x := x) (C := C) (r := r) hi
  refine ⟨ha,hb,hc,hd.imp (fun h => l.slots h) fun h => ⟨ep.mp h.1,h.2⟩,
    fun hp => he.1 (ep.mpr hp),fun hn => ?_⟩
  obtain ⟨hu,hv⟩ := he.2 fun hp => hn (ep.mp hp)
  exact ⟨hu,lt_of_lt_of_le hv (l.le _)⟩

omit [DecidableEq A] in
theorem Pins.higher (p : W.Pins M x F) (l : W.Limits x F C r) (hi : i ∈ F)
    (hu : x.act i = some u) {j : P} {v : Post A V S}
    (hj : j ∈ W.team \ F) (hv : (W.freeze x F C r).Valid M y j v)
    (he : u.slot = v.slot) (hp : W.probe.card ≤ 1) : v.rank < u.rank := by
  by_cases ej : j ∈ (W.freeze x F C r).probe
  · rw [hv.2.2.2.2.1 ej]
    have hn : i ∉ W.probe := fun hm =>
      (mem_sdiff.mp hj).2 ((card_le_one.mp hp i hm j (mem_sdiff.mp ej).1 : i = j) ▸ hi)
    exact ((p.fit.valid _ (p.sub hi) _ hu).2.2.2.2.2 hn).1
  have hs : v.slot ∈ C := hv.2.2.2.1.resolve_right fun h => ej h.1
  have ha := l.high i hi u hu (he.symm ▸ hs)
  rw [he] at ha
  exact lt_of_lt_of_le (hv.2.2.2.2.2 ej).2 ha

omit [DecidableEq A] in
theorem Pins.lift (p : W.Pins M x F) (l : W.Limits x F C r)
    (hp : W.probe.card ≤ 1) (h : (W.freeze x F C r).Fit M y) : W.Fit M y := by
  have e := Pins.same h
  refine ⟨fun j hj => (h.outside _ fun he => hj (mem_sdiff.mp he).1).trans
    (p.fit.outside j hj),?_,?_,?_,?_⟩
  · intro j hj
    by_cases he : j ∈ F
    · rw [(e j he).1]; exact p.fit.full j hj
    exact h.full _ (mem_sdiff.mpr ⟨hj,he⟩)
  · intro j hj v hv
    by_cases he : j ∈ F
    · unfold Valid
      rw [(e j he).1]
      exact p.fit.valid _ hj _ ((e j he).2.symm.trans hv)
    exact l.valid he (h.valid _ (mem_sdiff.mpr ⟨hj,he⟩) _ hv)
  · intro j hj k hk ne v w hv hw hs
    by_cases ej : j ∈ F
    · have h' := (e j ej).2.symm.trans hv
      by_cases ek : k ∈ F
      · exact p.fit.distinct _ hj _ hk ne v w h' ((e k ek).2.symm.trans hw) hs
      have hk' := mem_sdiff.mpr ⟨hk,ek⟩
      exact (p.higher l ej h' hk' (h.valid _ hk' _ hw) hs hp).ne'
    have hj' := mem_sdiff.mpr ⟨hj,ej⟩
    by_cases ek : k ∈ F
    · exact (p.higher l ek ((e k ek).2.symm.trans hw) hj' (h.valid _ hj' _ hv) hs.symm hp).ne
    exact h.distinct _ hj' _ (mem_sdiff.mpr ⟨hk,ek⟩) ne v w hv hw hs
  intro f hf
  have hs := h.joint f fun j hj => hf j (mem_sdiff.mp hj).1
  have he : (fun i => if i ∈ F then
      match x.act i with
      | none => f i
      | some v => v.src
    else f i) = f := by
    funext j
    by_cases hj : j ∈ F
    · obtain ⟨w,hw⟩ := p.active _ hj
      simpa [Disk.select,(e j hj).2,hw,hj,eq_comm] using hf j (p.sub hj)
    simp [hj]
  exact he ▸ hs

end TruthMines.Results.SetAgreement.Space.Scene
