module

public import TruthMines.Results.KalaiGraphPrisms.Levels

/-!
# Recording an edge in a tight pattern

When two adjacent vertices are blocked by isolates, move both into the
active set. In this larger set each endpoint has a private leaf or the
endpoints share a neighbor of degree two. These alternatives permit a
recoverable choice of a nonstandard pattern.
-/

@[expose] public section

namespace TruthMines.Results.KalaiGraphPrisms

variable {V : Type*} (G : SimpleGraph V) (Y : Set V)

namespace Marker

open Levels

/-- A center has a leaf neighbor and at least one other neighbor. -/
def centers : Set V := {i | ∃ k, Edge G Y i k ∧ (∀ j ∈ Y, G.Adj k j → j = i) ∧
  ∃ j, Edge G Y i j ∧ j ≠ k}

def Central (i j : V) : Prop := Edge G Y i j ∧ i ∈ centers G Y ∧ j ∈ centers G Y

variable {G Y} {i j : V} {L : Set V}

private theorem leaf_not_center {k : V} (h : ∀ j ∈ Y, G.Adj i j → j = k) :
    i ∉ centers G Y := by
  rintro ⟨a, ha, -, b, hb, hba⟩
  exact hba ((h b hb.2.1 hb.2.2).trans (h a ha.2.1 ha.2.2).symm)

private theorem centers_covered (hl : L ⊆ centers G Y) : Covered G Y L := by
  intro i hi
  obtain ⟨k, he, hk, -⟩ := hl hi
  refine ⟨k, he, fun h => leaf_not_center hk (hl h), ?_⟩
  intro j hj hkj
  exact (hk j hj hkj).symm ▸ hi

private theorem central_tight (hl : L ⊆ centers G Y) (he : Central G Y i j) :
    (shape G Y L).tight i j ↔ i ∉ L ∧ j ∉ L := by
  have aux {a b : V} (hab : Central G Y a b) (ha : a ∈ L)
      (ht : (shape G Y L).tight a b) : False := by
    obtain ⟨k, hek, hk, -⟩ := hab.2.2
    have hn : k ∉ L := fun h => leaf_not_center hk (hl h)
    by_cases hb : b ∈ L
    · exact loose_low hab.1 ha hb ht
    have hh := ht.2
    rw [low hab.1 ha, middle hek hb hn] at hh
    norm_num at hh
  exact ⟨fun ht => ⟨fun hi => aux he hi ht, fun hj =>
    aux ⟨he.1.symm, he.2.2, he.2.1⟩ hj (tight_symm ht)⟩,
    fun h => tight_middle he.1 h.1 h.2⟩

def Candidate (G : SimpleGraph V) (Y e : Set V) : Prop :=
  ∃ i j, Central G Y i j ∧ e = {i, j}

open Classical in
/-- Reserve the pattern with no tight central edges for one designated edge. -/
noncomputable def designated (G : SimpleGraph V) (Y : Set V) : Set V :=
  if h : ∃ e, Candidate G Y e then h.choose else ∅

private theorem designated_spec (he : Central G Y i j) :
    Candidate G Y (designated G Y) := by
  have h : ∃ e, Candidate G Y e := ⟨{i,j}, i, j, he, rfl⟩
  simpa only [designated, dite_eq_left h] using h.choose_spec

def triangleEnds (G : SimpleGraph V) (p : Shape V) : Set V :=
  {i | ∃ j, Edge G p.active i j ∧ ¬ Central G p.active i j ∧ ¬ p.tight i j ∧
    ∃ k, p.tight i k ∧ p.tight j k}

def centralEnds (G : SimpleGraph V) (p : Shape V) : Set V :=
  {i | ∃ j, Central G p.active i j ∧ p.tight i j}

open Classical in
/-- Read the endpoints from the shape alone. -/
noncomputable def read (G : SimpleGraph V) (p : Shape V) : Set V :=
  if (triangleEnds G p).Nonempty then triangleEnds G p
  else if (centralEnds G p).Nonempty then centralEnds G p
  else designated G p.active

private theorem no_triangle (hl : L ⊆ centers G Y) :
    ¬ (triangleEnds G (shape G Y L)).Nonempty := by
  rintro ⟨i,j,he,hn,hs,k,hi,hj⟩
  have h := triangle he hs hi hj
  exact hn ⟨he,hl h.1,hl h.2⟩

private theorem different {a b : V} (he : Edge G Y a b)
    (h : ¬ (shape G Y L).tight a b) : shape G Y L ≠ standard G Y :=
  fun eq => h ((congrArg (fun p : Shape V => p.tight a b) eq).mpr he)

private theorem pair_eq {a b : V} (ha : a ∈ ({i,j} : Set V))
    (hb : b ∈ ({i,j} : Set V)) (hab : a ≠ b) : ({a,b} : Set V) = {i,j} := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact Set.pair_comm _ _
  · exact (hab rfl).elim

private theorem central_mark (he : Central G Y i j) :
    ∃ p : Shape V, p.active = Y ∧ p.Valid G ∧ p ≠ standard G Y ∧ read G p = {i,j} := by
  by_cases hd : designated G Y = {i,j}
  · have hl := Set.Subset.refl (centers G Y)
    have hnone : ¬ (centralEnds G (shape G Y (centers G Y))).Nonempty := by
      rintro ⟨a,b,hab,ht⟩
      exact ((central_tight hl hab).mp ht).1 hab.2.1
    exact ⟨shape G Y (centers G Y), rfl, valid (centers_covered hl),
      different he.1 (loose_low he.1 he.2.1 he.2.2), by
        simp only [read, no_triangle hl, hnone, ↓reduceIte]; exact hd⟩
  let L := centers G Y \ ({i,j} : Set V)
  have hl : L ⊆ centers G Y := Set.sdiff_subset
  have hi : i ∉ L := fun h => h.2 (by simp)
  have hj : j ∉ L := fun h => h.2 (by simp)
  have hends : centralEnds G (shape G Y L) = {i,j} := by
    apply Set.Subset.antisymm
    · rintro a ⟨b,hab,ht⟩
      by_contra hn
      exact ((central_tight hl hab).mp ht).1 ⟨hab.2.1,hn⟩
    · have ht := tight_middle he.1 hi hj
      rintro a (rfl | ha)
      · exact ⟨j,he,ht⟩
      have ha' : a = j := ha
      subst a
      exact ⟨i,⟨he.1.symm,he.2.2,he.2.1⟩,tight_symm ht⟩
  obtain ⟨a,b,hab,hd'⟩ := designated_spec he
  have hs : ¬ (shape G Y L).tight a b := by
    intro ht
    obtain ⟨ha,hb⟩ := (central_tight hl hab).mp ht
    exact hd (hd'.trans (pair_eq (by by_contra hn; exact ha ⟨hab.2.1,hn⟩)
      (by by_contra hn; exact hb ⟨hab.2.2,hn⟩) hab.1.2.2.ne))
  refine ⟨shape G Y L, rfl, valid (centers_covered hl), different hab.1 hs, ?_⟩
  simp [read, no_triangle hl, hends]

private theorem triangle_mark {k : V} (he : Edge G Y i j) (hn : ¬ Central G Y i j)
    (hi : Edge G Y i k) (hj : Edge G Y j k)
    (hs : Surrounded G Y {i,j} k) :
    ∃ p : Shape V, p.active = Y ∧ p.Valid G ∧ p ≠ standard G Y ∧ read G p = {i,j} := by
  let L : Set V := {i,j}
  have hil : i ∈ L := by simp [L]
  have hjl : j ∈ L := by simp [L]
  have hk : k ∉ L := by simp [L, hi.2.2.ne.symm, hj.2.2.ne.symm]
  have hc : Covered G Y L := by
    rintro a (rfl | ha)
    · exact ⟨k,hi,hk,hs⟩
    have ha' : a = j := ha
    subst a
    exact ⟨k,hj,hk,hs⟩
  have ht := tight_low_high hi hil hk hs
  have ht' := tight_low_high hj hjl hk hs
  have hloose := loose_low he hil hjl
  have hends : triangleEnds G (shape G Y L) = {i,j} := by
    apply Set.Subset.antisymm
    · rintro a ⟨b,hab,-,hsl,c,hac,hbc⟩
      exact (triangle hab hsl hac hbc).1
    rintro a (rfl | ha)
    · exact ⟨j,he,hn,hloose,k,ht,ht'⟩
    have ha' : a = j := ha
    subst a
    exact ⟨i, he.symm, fun h => hn ⟨he,h.2.2,h.2.1⟩,
      fun h => hloose (tight_symm h), k, ht', ht⟩
  exact ⟨shape G Y L, rfl, valid hc, different he hloose, by simp [read,hends]⟩

/-- An old isolate blocking a new endpoint is either a private leaf in
the larger set or a common neighbor of the two new endpoints. -/
private theorem not_center {S : Set V} (hj : j ∉ S) (hij : G.Adj i j)
    (hb : Blocked G S i) (hn : i ∉ centers G (S ∪ {i,j})) :
    ∃ k, Edge G (S ∪ {i,j}) i k ∧ Edge G (S ∪ {i,j}) j k ∧
      Surrounded G (S ∪ {i,j}) {i,j} k := by
  obtain ⟨k,hk,hki⟩ := hb
  have hiY : i ∈ S ∪ ({i,j} : Set V) := by simp
  have hjY : j ∈ S ∪ ({i,j} : Set V) := by simp
  have hkY : k ∈ S ∪ ({i,j} : Set V) := Or.inl hk.1
  have hs : Surrounded G (S ∪ {i,j}) {i,j} k := by
    rintro a (ha | ha) hka
    · exact (hk.2 a ha hka).elim
    exact ha
  have hkj : G.Adj k j := by
    by_contra hno
    refine hn ⟨k, ⟨hiY, hkY, hki.symm⟩, ?_, j, ⟨hiY, hjY, hij⟩,
      fun heq => hj (heq.symm ▸ hk.1)⟩
    intro a ha hka
    rcases hs a ha hka with hai | haj
    · exact hai
    have heq : a = j := haj
    exact (hno (heq ▸ hka)).elim
  exact ⟨k, ⟨hiY,hkY,hki.symm⟩, ⟨hjY,hkY,hkj.symm⟩, hs⟩

/-- The extra shape encodes both endpoints, even if they have several
common neighbors. -/
theorem exists_mark {S : Set V} (hi : i ∉ S) (hj : j ∉ S) (hij : G.Adj i j)
    (hbi : Blocked G S i) (hbj : Blocked G S j) :
    ∃ p : Shape V, p.active = S ∪ {i,j} ∧ p.Valid G ∧ p ≠ standard G (S ∪ {i,j}) ∧
      read G p = {i,j} := by
  have he : Edge G (S ∪ {i,j}) i j := ⟨by simp, by simp, hij⟩
  by_cases hci : i ∈ centers G (S ∪ {i,j})
  · by_cases hcj : j ∈ centers G (S ∪ {i,j})
    · exact central_mark ⟨he,hci,hcj⟩
    rw [Set.pair_comm i j] at hcj ⊢
    obtain ⟨k,hk,hk',hs⟩ := not_center hi hij.symm hbj hcj
    exact triangle_mark ⟨by simp, by simp, hij.symm⟩ (fun h => hcj h.2.1) hk hk' hs
  obtain ⟨k,hk,hk',hs⟩ := not_center hj hij hbi hci
  exact triangle_mark he (fun h => hci h.2.1) hk hk' hs

end Marker

end TruthMines.Results.KalaiGraphPrisms
