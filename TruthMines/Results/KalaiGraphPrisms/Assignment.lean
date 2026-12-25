module

public import TruthMines.Results.KalaiGraphPrisms.Markers
public import TruthMines.Results.KalaiGraphPrisms.Rows

/-!
# Three faces for each ordered pair of disjoint vertex sets

An ordinary pair of rows records the sets directly. For the other two
faces we use a cap, an extra set of zeros, or a marked edge, and take both
orientations. A single decoder for all cases certifies that choices of
witnesses cannot cause collisions.
-/

@[expose] public section

namespace TruthMines.Results.KalaiGraphPrisms

variable {V : Type*} (G : SimpleGraph V)

namespace Assignment

def plain (S : Set V) : Row V := ⟨standard G S, ∅⟩

def Special (a : Row V) : Prop :=
  a.extra.Nonempty ∨ a.shape ≠ standard G a.shape.active

def HasBlock (P T : Set V) : Prop := ∃ i ∈ T, Blocked G P i

open Classical in
/-- The extra zeros came from exactly one side of the original partition.
The presence of a blocked vertex tells us which side. -/
noncomputable def recover (a : Row V) (T : Set V) : Set V × Set V :=
  if a.extra.Nonempty then
    if HasBlock G a.shape.active T then (a.shape.active, T ∪ a.extra)
    else (a.shape.active ∪ a.extra, T)
  else
    (a.shape.active \ Marker.read G a.shape, T ∪ Marker.read G a.shape)

open Classical in
noncomputable def read (l : Label V) : Option Bool × Set V × Set V :=
  match l.top, l.bot with
  | none, none => (none, ∅, ∅)
  | some a, none => (some true, a.shape.active, a.extra)
  | none, some b => (some false, b.shape.active, b.extra)
  | some a, some b =>
    if Special G a then (some true, recover G a b.shape.active)
    else if Special G b then (some false, recover G b a.shape.active)
    else (none, a.shape.active, b.shape.active)

private def Both (S C : Set V) : Prop :=
  ∃ l : Label V, l.Valid G ∧ read G l = (some true,S,C) ∧ read G l.swap = (some false,S,C)

variable {G} {S C P R T : Set V}

private theorem plain_valid {b : Option (Row V)} (hd : Disjoint S (Row.support b)) :
    (plain G S).Valid G b := by
  refine ⟨standard_valid G S, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [plain,standard] using hd
  · exact Set.empty_disjoint _
  · intro
    rfl
  · exact fun _ h => (Set.notMem_empty _ h).elim
  · exact fun _ _ _ h => (Set.notMem_empty _ h).elim

private theorem not_special (G : SimpleGraph V) (S : Set V) : ¬ Special G (plain G S) := by
  simp [Special,plain,standard]

private theorem pair_valid {a b : Row V} (ha : a.Valid G (some b))
    (hb : b.Valid G (some a)) : (Label.mk (some a) (some b)).Valid G := by
  refine ⟨?_, ?_, Or.inl (Option.some_ne_none _)⟩
  · intro r heq; cases heq
    exact ha
  · intro r heq; cases heq
    exact hb

private theorem ordinary (G : SimpleGraph V) (hd : Disjoint S C) :
    ∃ l : Label V, l.Valid G ∧ read G l = (none,S,C) := by
  refine ⟨⟨some (plain G S),some (plain G C)⟩, pair_valid (plain_valid hd)
    (plain_valid hd.symm), ?_⟩
  simp only [read, not_special, ↓reduceIte]
  rfl

private theorem cap (hd : Disjoint S C) (h : ¬ HasBlock G S C) : Both G S C := by
  let a : Row V := ⟨standard G S,C⟩
  have ha : a.Valid G none := by
    refine ⟨standard_valid G S, ?_, Set.disjoint_empty _, fun _ => rfl,
      fun i hi hu => h ⟨i,hi,hu⟩, fun _ e => nomatch e⟩
    simpa [a,standard,Row.support] using hd
  refine ⟨⟨some a,none⟩, ⟨?_, (fun _ e => nomatch e), Or.inl (Option.some_ne_none _)⟩,
    rfl,rfl⟩
  intro r heq; cases heq
  exact ha

private theorem special_rows {a : Row V} (ha : a.Valid G (some (plain G T)))
    (hs : Special G a) (hr : recover G a T = (S,C)) : Both G S C := by
  have hd : Disjoint T a.shape.active :=
    (Set.disjoint_union_right.mp ha.disjoint).1.symm
  refine ⟨⟨some a,some (plain G T)⟩, pair_valid ha (plain_valid hd), ?_, ?_⟩
  · simp only [read,hs,↓reduceIte]
    exact congrArg (Prod.mk (some true)) hr
  · simp only [Label.swap,read,not_special,hs,↓reduceIte]
    exact congrArg (Prod.mk (some false)) hr

/-- Both ways of moving a nonempty set of coordinates to extra zeros. -/
private theorem with_zeros (hp : Disjoint P (T ∪ R)) (ht : Disjoint R T)
    (hr : R.Nonempty) (hf : ∀ i ∈ R, ¬ Blocked G P i)
    (hb : ∀ i ∈ R, Blocked G T i)
    (hrec : (HasBlock G P T → (P,T ∪ R) = (S,C)) ∧
      (¬ HasBlock G P T → (P ∪ R,T) = (S,C))) : Both G S C := by
  let a : Row V := ⟨standard G P, R⟩
  have ha : a.Valid G (some (plain G T)) := by
    refine ⟨standard_valid G P, hp, ht, fun _ => rfl, hf, ?_⟩
    intro r heq; cases heq
    exact hb
  refine special_rows ha (Or.inl hr) ?_
  simp only [recover, a, hr, standard, ↓reduceIte]
  by_cases hh : HasBlock G P T
  · simpa only [hh, ↓reduceIte] using hrec.1 hh
  · simpa only [hh, ↓reduceIte] using hrec.2 hh

private theorem with_mark {i j : V} (hd : Disjoint S C) (he : Edge G C i j)
    (hi : Blocked G S i) (hj : Blocked G S j) : Both G S C := by
  have hp : ({i,j} : Set V) ⊆ C := by
    rintro v (rfl | hv)
    · exact he.1
    have h : v = j := hv
    exact h.symm ▸ he.2.1
  have hdis : Disjoint S ({i,j} : Set V) := hd.mono_right hp
  obtain ⟨p,hp',hv,hn,hr⟩ := Marker.exists_mark
    (fun h => Set.disjoint_left.mp hd h he.1)
    (fun h => Set.disjoint_left.mp hd h he.2.1) he.2.2 hi hj
  let T := C \ ({i,j} : Set V)
  let a : Row V := ⟨p,∅⟩
  have ha : a.Valid G (some (plain G T)) := by
    refine ⟨hv, ?_, Set.empty_disjoint _, fun h => (Set.not_nonempty_empty h).elim,
      fun _ h => (Set.notMem_empty _ h).elim, fun _ _ _ h => (Set.notMem_empty _ h).elim⟩
    change Disjoint p.active (T ∪ ∅)
    rw [Set.union_empty,hp',Set.disjoint_union_left]
    exact ⟨hd.mono_right Set.sdiff_subset,Set.disjoint_sdiff_right⟩
  refine special_rows ha (Or.inr (by change p ≠ standard G p.active; rwa [hp'])) ?_
  have hsub : (S ∪ {i,j}) \ ({i,j} : Set V) = S := by
    ext x
    exact ⟨fun h => h.1.elim id fun hu => (h.2 hu).elim,
      fun h => ⟨Or.inl h, Set.disjoint_left.mp hdis h⟩⟩
  simp only [recover,a,hr,hp',Set.not_nonempty_empty,↓reduceIte,hsub,T,Set.sdiff_union_of_subset hp]

/-- If C is independent, delete all isolates of S that meet C. This
does not create new isolates among the vertices left in S. -/
private theorem independent (hd : Disjoint S C) (h : HasBlock G S C)
    (hc : ∀ i j, ¬ Edge G C i j) : Both G S C := by
  let R := {i | Iso G S i ∧ ∃ j ∈ C, G.Adj i j}
  let P := S \ R
  have hrs : R ⊆ S := fun _ hi => hi.1.1
  have hr : R.Nonempty := by
    obtain ⟨j,hj,i,hi,hij⟩ := h
    exact ⟨i,hi,j,hj,hij⟩
  have hp : Disjoint P (C ∪ R) :=
    Set.disjoint_union_right.mpr ⟨hd.mono_left Set.sdiff_subset,Set.disjoint_sdiff_left⟩
  have hf : ∀ i ∈ R, ¬ Blocked G P i := by
    rintro i hi ⟨j,hj,hji⟩
    exact hi.1.2 j hj.1.1 hji.symm
  have hb : ∀ i ∈ R, Blocked G C i := by
    rintro i ⟨-,j,hj,hij⟩
    exact ⟨j,⟨hj,fun k hk hjk => hc j k ⟨hj,hk,hjk⟩⟩,hij.symm⟩
  have hn : ¬ HasBlock G P C := by
    rintro ⟨j,hj,i,hi,hij⟩
    have his : Iso G S i := by
      refine ⟨hi.1.1, ?_⟩
      intro k hk hik
      by_cases hkr : k ∈ R
      · exact hkr.1.2 i hi.1.1 hik.symm
      exact hi.2 k ⟨hk,hkr⟩ hik
    exact hi.1.2 ⟨his,j,hj,hij⟩
  exact with_zeros hp (hd.mono_left hrs) hr hf hb
    ⟨fun h' => (hn h').elim, fun _ => Prod.ext (Set.sdiff_union_of_subset hrs) rfl⟩

/-- If the blocked vertices are independent, take the neighborhood of a
vertex incident to an edge of C. Choose a blocked endpoint if one exists. -/
private theorem neighborhood (hd : Disjoint S C) (h : HasBlock G S C)
    (hc : ∃ i j, Edge G C i j)
    (hn : ∀ i j, Edge G C i j → Blocked G S i → ¬ Blocked G S j) :
    Both G S C := by
  have choice : ∃ i j, Edge G C i j ∧ ∀ k ∈ C, G.Adj i k → ¬ Blocked G S k := by
    by_cases hm : ∃ i j, Edge G C i j ∧ Blocked G S i
    · obtain ⟨i,j,he,hb⟩ := hm
      exact ⟨i,j,he,fun k hk hik => hn i k ⟨he.1,hk,hik⟩ hb⟩
    obtain ⟨i,j,he⟩ := hc
    exact ⟨i,j,he,fun k hk hik hb => hm ⟨k,i,⟨hk,he.1,hik.symm⟩,hb⟩⟩
  obtain ⟨i,j,he,hf⟩ := choice
  let R := {k ∈ C | G.Adj i k}
  let T := C \ R
  have hrc : R ⊆ C := fun _ hk => hk.1
  have ht : T ∪ R = C := Set.sdiff_union_of_subset hrc
  have hi : Iso G T i := by
    refine ⟨⟨he.1, fun h => h.2.ne rfl⟩, ?_⟩
    exact fun k hk hik => hk.2 ⟨hk.1,hik⟩
  have hp : Disjoint S (T ∪ R) := ht.symm ▸ hd
  have hbt : HasBlock G S T := by
    obtain ⟨k,hk,hb⟩ := h
    exact ⟨k,⟨hk, fun h => hf k hk h.2 hb⟩,hb⟩
  exact with_zeros hp Set.disjoint_sdiff_right ⟨j,he.2⟩
    (fun k hk => hf k hk.1 hk.2) (fun k hk => ⟨i,hi,hk.2⟩)
    ⟨fun _ => Prod.ext rfl ht, fun h' => (h' hbt).elim⟩

private theorem additional (G : SimpleGraph V) (hd : Disjoint S C) : Both G S C := by
  by_cases hb : HasBlock G S C
  · by_cases he : ∃ i j, Edge G C i j ∧ Blocked G S i ∧ Blocked G S j
    · obtain ⟨i,j,hij,hi,hj⟩ := he
      exact with_mark hd hij hi hj
    by_cases hc : ∃ i j, Edge G C i j
    · exact neighborhood hd hb hc fun i j hij hi hj => he ⟨i,j,hij,hi,hj⟩
    exact independent hd hb fun i j hij => hc ⟨i,j,hij⟩
  exact cap hd hb

/-- Every input has a valid label from which that input is recoverable. -/
theorem exists_label (G : SimpleGraph V) (mode : Option Bool) (hd : Disjoint S C) :
    ∃ l : Label V, l.Valid G ∧ read G l = (mode,S,C) := by
  match mode with
  | none => exact ordinary G hd
  | some true =>
    obtain ⟨l,hv,h,-⟩ := additional G hd
    exact ⟨l,hv,h⟩
  | some false =>
    obtain ⟨l,hv,-,h⟩ := additional G hd
    exact ⟨l.swap,hv.swap,h⟩

end Assignment

end TruthMines.Results.KalaiGraphPrisms
