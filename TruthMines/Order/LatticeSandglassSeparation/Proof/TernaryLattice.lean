module

public import TruthMines.Order.LatticeSandglassSeparation.Statement
public import Mathlib.Order.Concept
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Recovering pairs in the concept lattice of a ternary relation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Order.LatticeSandglassSeparation

open Finset Concept
open scoped Classical

abbrev Color := Fin 3

/-- Enough copies to absorb all subsets of the position-color types. -/
def copies (n : ℕ) := 2 ^ (n * 3)

abbrev Word (n : ℕ) := (Fin n → Color) × Fin (copies n)
abbrev Pos (n : ℕ) := Fin n × Fin (copies n)
abbrev Object (n : ℕ) := Word n ⊕ (Pos n × Color)
abbrev Attribute (n : ℕ) := Pos n ⊕ (Word n × Color)

variable {n : ℕ}

def color (i : Word n) (j : Pos n) := i.1 j.1

def incidence (n : ℕ) : Object n → Attribute n → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr (i', _) => i = i'
  | .inr (j, _), .inl j' => j = j'
  | .inr (j, l), .inr (i, k) => color i j = l ∨ color i j = k

/-- A finite complete lattice ordered by inclusion of extents. -/
abbrev Model (n : ℕ) := Concept (Object n) (Attribute n) (incidence n)

instance modelFintype (n : ℕ) : Fintype (Model n) :=
  Fintype.ofInjective _ Concept.extent_injective

def a (i : Word n) : Model n := ofObject (incidence n) (.inl i)

def b (j : Pos n) : Model n := ofAttribute (incidence n) (.inl j)

theorem a_intent (i : Word n) (y : Attribute n) :
    y ∈ (a i).intent ↔ incidence n (.inl i) y :=
  mem_upperPolar_singleton _

theorem b_extent (j : Pos n) (x : Object n) :
    x ∈ (b j).extent ↔ incidence n x (.inl j) :=
  mem_lowerPolar_singleton _

theorem a_inj : Function.Injective (a (n := n)) := by
  intro i i' he
  have hh : Sum.inr (i, 0) ∈ (a i).intent := (a_intent ..).mpr rfl
  rw [he, a_intent] at hh
  exact Eq.symm hh

theorem b_inj : Function.Injective (b (n := n)) := by
  intro j j' he
  have hh : Sum.inr (j, 0) ∈ (b j).extent := (b_extent ..).mpr rfl
  rw [he, b_extent] at hh
  exact hh

def first (n : ℕ) := univ.image (a (n := n))
def second (n : ℕ) := univ.image (b (n := n))

theorem first_card (n : ℕ) : (first n).card = 3 ^ n * copies n := by
  rw [first, card_image_of_injective _ a_inj, card_univ]
  simp [Word, Color]

theorem second_card (n : ℕ) : (second n).card = n * copies n := by
  rw [second, card_image_of_injective _ b_inj, card_univ]
  simp [Pos]

end TruthMines.Order.LatticeSandglassSeparation

end

end

/-!
# Active labels on both sides of a concept

A private object in the extent restricts the whole intent
to at most three labels. Dually for a private attribute.
Outside those two cases, a concept is determined by the
position-color types appearing in its extent.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Order.LatticeSandglassSeparation

open Finset Concept
open scoped Classical

variable {n : ℕ}

def low (c : Model n) : Finset (Pos n) :=
  univ.filter (fun j ↦ ∃ l, Sum.inr (j,l) ∈ c.extent)

def high (c : Model n) : Finset (Word n) :=
  univ.filter (fun i ↦ ∃ k, Sum.inr (i,k) ∈ c.intent)

def slots (c : Model n) := (low c).image Prod.fst

theorem mem_low {c : Model n} {j : Pos n} :
    j ∈ low c ↔ ∃ l, Sum.inr (j,l) ∈ c.extent := by simp [low]

theorem mem_high {c : Model n} {i : Word n} :
    i ∈ high c ↔ ∃ k, Sum.inr (i,k) ∈ c.intent := by simp [high]

def upperCode (i : Word n) (s : Set Color) : Model n :=
  ofAttributes (incidence n) ((fun k ↦ Sum.inr (i,k)) '' s)

def lowerCode (j : Pos n) (s : Set Color) : Model n :=
  ofObjects (incidence n) ((fun l ↦ Sum.inr (j,l)) '' s)

theorem upper_repr {i : Word n} {c : Model n} (hi : Sum.inl i ∈ c.extent) :
    upperCode i {k | Sum.inr (i,k) ∈ c.intent} = c := by
  have he : (fun k ↦ Sum.inr (i,k)) '' {k | Sum.inr (i,k) ∈ c.intent} = c.intent := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨k,hk,rfl⟩
      exact hk
    intro y hy
    have hh := rel_extent_intent hi hy
    rcases y with j|⟨i',k⟩
    · exact False.elim hh
    have he : i = i' := hh
    subst i'
    exact ⟨k,hy,rfl⟩
  rw [upperCode,he,ofAttributes_intent]

theorem lower_repr {j : Pos n} {c : Model n} (hj : Sum.inl j ∈ c.intent) :
    lowerCode j {l | Sum.inr (j,l) ∈ c.extent} = c := by
  have he : (fun l ↦ Sum.inr (j,l)) '' {l | Sum.inr (j,l) ∈ c.extent} = c.extent := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨l,hl,rfl⟩
      exact hl
    intro x hx
    have hh := rel_extent_intent hx hj
    rcases x with i|⟨j',l⟩
    · exact False.elim hh
    have he : j' = j := hh
    subst j'
    exact ⟨l,hx,rfl⟩
  rw [lowerCode,he,ofObjects_extent]

def middleCode (s : Set (Fin n × Color)) : Model n :=
  ofObjects (incidence n) {x | ∃ (j : Pos n) (l : Color),
    x = Sum.inr (j,l) ∧ (j.1,l) ∈ s}

theorem middle_repr {c : Model n}
    (hi : ∀ i, Sum.inl i ∉ c.extent) (hj : ∀ j, Sum.inl j ∉ c.intent) :
    ∃ s, middleCode s = c := by
  let s : Set (Fin n × Color) := {u | ∃ j : Pos n, j.1 = u.1 ∧ Sum.inr (j,u.2) ∈ c.extent}
  refine ⟨s,?_⟩
  have he : {x | ∃ (j : Pos n) (l : Color), x = Sum.inr (j,l) ∧ (j.1,l) ∈ s} = c.extent := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨j,l,rfl,j',he,hx⟩
      rw [← c.lowerPolar_intent]
      intro y hy
      rcases y with v|⟨i,k⟩
      · exact False.elim (hj v hy)
      have hh := rel_extent_intent hx hy
      change j'.1 = j.1 at he
      simp only [incidence,color,he] at hh ⊢
      exact hh
    intro x hx
    rcases x with i|⟨j,l⟩
    · exact False.elim (hi i hx)
    exact ⟨j,l,rfl,j,rfl,hx⟩
  rw [middleCode,he,ofObjects_extent]


end TruthMines.Order.LatticeSandglassSeparation

end

end

/-!
# Counting compatible words

Fix one visible color at each active position and one for
each active word. In a word with label k, the letter at any
active position equals k or the fixed color of that position.
Code the choice by a bit. Other positions are unrestricted.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Order.LatticeSandglassSeparation

open Finset Concept
open scoped Classical

variable {n : ℕ}

theorem low_le (c : Model n) :
    (low c).card ≤ (slots c).card * copies n := by
  let f (j : ↥(low c)) : ↥(slots c) × Fin (copies n) :=
    (⟨j.val.1,mem_image.mpr ⟨j.val,j.property,rfl⟩⟩,j.val.2)
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.val) he) (congrArg (fun z ↦ z.2) he))
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

private theorem slot_color (c : Model n) (x : ↥(slots c)) :
    ∃ l : Color, ∀ (i : Word n) (k : Color), Sum.inr (i,k) ∈ c.intent →
      i.1 x = l ∨ i.1 x = k := by
  obtain ⟨j,hj,hx⟩ := mem_image.mp x.property
  obtain ⟨l,hl⟩ := mem_low.mp hj
  refine ⟨l,fun i k hk ↦ ?_⟩
  rw [← hx]
  have hh := rel_extent_intent hl hk
  exact hh

private abbrev Short (s : Finset (Fin n)) :=
  (Color × Fin (copies n)) × (↥s → Bool) × ({x // x ∉ s} → Color)

private theorem encode (c : Model n) :
    ∃ f : ↥(high c) → Short (slots c), Function.Injective f := by
  choose L hL using slot_color c
  choose K hK using fun i : ↥(high c) ↦ mem_high.mp i.property
  let f (i : ↥(high c)) : Short (slots c) :=
    ((K i,i.val.2),(fun x ↦ decide (i.val.1 x = L x)),fun x ↦ i.val.1 x)
  refine ⟨f,?_⟩
  intro i j he
  have hk : K i = K j := congrArg (fun z ↦ z.1.1) he
  refine Subtype.ext (Prod.ext ?_ (congrArg (fun z ↦ z.1.2) he))
  funext x
  by_cases hx : x ∈ slots c
  · let u : ↥(slots c) := ⟨x,hx⟩
    have hh : decide (i.val.1 u = L u) = decide (j.val.1 u = L u) :=
      congrArg (fun z ↦ z.2.1 u) he
    have hc : i.val.1 u = L u ↔ j.val.1 u = L u := by simpa using hh
    by_cases h : i.val.1 u = L u
    · exact h.trans (hc.mp h).symm
    exact ((hL u i.val (K i) (hK i)).resolve_left h).trans (hk.trans
      ((hL u j.val (K j) (hK j)).resolve_left (mt hc.mpr h)).symm)
  exact congrArg (fun z ↦ z.2.2 ⟨x,hx⟩) he

theorem high_le (c : Model n) :
    (high c).card ≤ 3 * copies n * (2^(slots c).card * 3^(n-(slots c).card)) := by
  obtain ⟨f,hf⟩ := encode c
  have he := Fintype.card_le_of_injective f hf
  simpa [Short,Color,Fintype.card_subtype_compl,Fintype.card_fun] using he


end TruthMines.Order.LatticeSandglassSeparation

end

end

/-!
# Counting concepts by short descriptions

For a concept with nonempty extent and intent, each private
object in the extent must have an active word label in the
intent. Each private attribute likewise requires an active
position label. Only two extra descriptions are needed for
possible empty sides.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Order.LatticeSandglassSeparation

open Finset Concept
open scoped Classical

variable {n : ℕ}

theorem few_above {i : Word n} {c : Model n} (hi : Sum.inl i ∈ c.extent) :
    Fintype.card (Set.Ici c) ≤ 8 := by
  have hh : Set.Ici c ⊆ Set.range (upperCode i) := by
    intro d hd
    exact ⟨_,upper_repr (extent_subset_extent_iff.mpr hd hi)⟩
  refine (Set.card_le_card hh).trans ((Fintype.card_range_le _).trans_eq ?_)
  simp [Fintype.card_set,Color]

theorem few_below {j : Pos n} {c : Model n} (hj : Sum.inl j ∈ c.intent) :
    Fintype.card (Set.Iic c) ≤ 8 := by
  have hh : Set.Iic c ⊆ Set.range (lowerCode j) := by
    intro d hd
    exact ⟨_,lower_repr (intent_subset_intent_iff.mpr hd hj)⟩
  refine (Set.card_le_card hh).trans ((Fintype.card_range_le _).trans_eq ?_)
  simp [Fintype.card_set,Color]

private theorem word_active {c : Model n} {i : Word n} (hi : Sum.inl i ∈ c.extent)
    (ht : c.intent.Nonempty) : i ∈ high c := by
  obtain ⟨y,hy⟩ := ht
  have hh := rel_extent_intent hi hy
  rcases y with v|⟨i',k⟩
  · exact False.elim hh
  have he : i = i' := hh
  subst i'
  exact mem_high.mpr ⟨k,hy⟩

private theorem pos_active {c : Model n} {j : Pos n} (hj : Sum.inl j ∈ c.intent)
    (hs : c.extent.Nonempty) : j ∈ low c := by
  obtain ⟨x,hx⟩ := hs
  have hh := rel_extent_intent hx hj
  rcases x with u|⟨j',l⟩
  · exact False.elim hh
  have he : j' = j := hh
  subst j'
  exact mem_low.mpr ⟨l,hx⟩

private abbrev Description (w : Finset (Word n)) (z : Finset (Pos n)) :=
  (↥w × Set Color) ⊕ (↥z × Set Color) ⊕ Set (Fin n × Color) ⊕ Bool

private def read (w : Finset (Word n)) (z : Finset (Pos n)) :
    Description w z → Model n
  | .inl (i,s) => upperCode i s
  | .inr (.inl (j,s)) => lowerCode j s
  | .inr (.inr (.inl s)) => middleCode s
  | .inr (.inr (.inr false)) => ofObjects (incidence n) ∅
  | .inr (.inr (.inr true)) => ofAttributes (incidence n) ∅

theorem cover (s : Set (Model n)) (w : Finset (Word n)) (z : Finset (Pos n))
    (hw : ∀ c ∈ s, ∀ i, Sum.inl i ∈ c.extent → i ∈ high c → i ∈ w)
    (hz : ∀ c ∈ s, ∀ j, Sum.inl j ∈ c.intent → j ∈ low c → j ∈ z) :
    Fintype.card s ≤ w.card*8 + (z.card*8 + (copies n+2)) := by
  have he : s ⊆ Set.range (read w z) := by
    intro c hc
    rcases c.extent.eq_empty_or_nonempty with ht|ht
    · refine ⟨.inr (.inr (.inr false)),?_⟩
      rw [read,← ht,ofObjects_extent]
    rcases c.intent.eq_empty_or_nonempty with hs|hs
    · refine ⟨.inr (.inr (.inr true)),?_⟩
      rw [read,← hs,ofAttributes_intent]
    by_cases hi : ∃ i, Sum.inl i ∈ c.extent
    · obtain ⟨i,hi⟩ := hi
      have hh := hw c hc i hi (word_active hi hs)
      exact ⟨.inl (⟨i,hh⟩,_),upper_repr hi⟩
    by_cases hj : ∃ j, Sum.inl j ∈ c.intent
    · obtain ⟨j,hj⟩ := hj
      have hh := hz c hc j hj (pos_active hj ht)
      exact ⟨.inr (.inl (⟨j,hh⟩,_)),lower_repr hj⟩
    obtain ⟨v,hv⟩ := middle_repr (c := c) (not_exists.mp hi) (not_exists.mp hj)
    exact ⟨.inr (.inr (.inl v)),hv⟩
  refine (Set.card_le_card he).trans ((Fintype.card_range_le _).trans_eq ?_)
  simp [Description,Fintype.card_set,Color,copies]

theorem total (s : Set (Model n)) :
    Fintype.card s ≤ 3^n * copies n * 8 + (n * copies n * 8 + (copies n+2)) := by
  have hh := cover s univ univ (fun _ _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ ↦ mem_univ _)
  simpa [Word,Pos,Color] using hh


end TruthMines.Order.LatticeSandglassSeparation

end

end

/-!
# Reading messages from joins and meets

The join keeps a label specifying the word and the meet keeps
a label specifying the position. It suffices to show these labels
survive. This avoids computing any other concepts in the lattice.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Order.LatticeSandglassSeparation

open Finset Concept
open scoped Classical

variable {n : ℕ}

theorem join_label (i : Word n) (j : Pos n) :
    Sum.inr (i,color i j) ∈ (a i ⊔ b j).intent := by
  rw [intent_sup]
  refine ⟨(a_intent ..).mpr rfl,?_⟩
  rw [← (b j).upperPolar_extent]
  intro x hx
  rw [b_extent] at hx
  rcases x with u|⟨j',l⟩
  · exact False.elim hx
  have he : j' = j := hx
  subst j'
  exact Or.inr rfl

theorem meet_label (i : Word n) (j : Pos n) :
    Sum.inr (j,color i j) ∈ (a i ⊓ b j).extent := by
  rw [extent_inf]
  refine ⟨?_,(b_extent ..).mpr rfl⟩
  rw [← (a i).lowerPolar_intent]
  intro y hy
  rw [a_intent] at hy
  rcases y with v|⟨i',k⟩
  · exact False.elim hy
  have he : i = i' := hy
  subst i'
  exact Or.inl rfl

theorem recovers (n : ℕ) : Recovers (first n) (second n) := by
  intro x hx y hy x' hx' y' hy'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨i',_,rfl⟩ := mem_image.mp hx'
  obtain ⟨j',_,rfl⟩ := mem_image.mp hy'
  constructor
  · intro he
    have hh := join_label i j
    rw [he,intent_sup] at hh
    have hi : i' = i := (a_intent ..).mp hh.1
    exact congrArg a hi.symm
  intro he
  have hh := meet_label i j
  rw [he,extent_inf] at hh
  have hj : j = j' := (b_extent ..).mp hh.2
  exact congrArg b hj


end TruthMines.Order.LatticeSandglassSeparation

end

end

/-!
# Sizes of principal intervals

Write M for the number of copies of each message type, s for
the number of visible positions. In the absence of private
objects or attributes the two intervals have sizes at most
8(s+1)M and 27·2^s·3^(n−s) M. Otherwise one side has at most
eight elements, and a coarse bound on the other suffices.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Order.LatticeSandglassSeparation

open Finset Concept
open scoped Classical

variable {n : ℕ}

theorem one_le_copies (n : ℕ) : 1 ≤ copies n := Nat.pow_pos (by decide)

theorem coarse (s : Set (Model n)) :
    Fintype.card s ≤ 19*3^n*copies n := by
  have hn : n ≤ 3^n := (Nat.lt_two_pow_self (n := n)).le.trans
    (Nat.pow_le_pow_left (by decide) _)
  have he : copies n ≤ 3^n*copies n :=
    Nat.le_mul_of_pos_left _ (by positivity)
  linarith only [total s,he,one_le_copies n,Nat.mul_le_mul_right (copies n) hn]

theorem below {c : Model n} (hi : ∀ i, Sum.inl i ∉ c.extent) :
    Fintype.card (Set.Iic c) ≤ 8*((slots c).card+1)*copies n := by
  have he := cover (Set.Iic c) ∅ (low c)
    (fun _ hd i hh _ ↦ False.elim (hi i (extent_subset_extent_iff.mpr hd hh)))
    (fun _ hd j _ hj ↦ by
      obtain ⟨l,hl⟩ := mem_low.mp hj
      exact mem_low.mpr ⟨l,extent_subset_extent_iff.mpr hd hl⟩)
  rw [card_empty] at he
  refine he.trans ?_
  linarith only [low_le c,one_le_copies n]

theorem above {c : Model n} (hj : ∀ j, Sum.inl j ∉ c.intent) :
    Fintype.card (Set.Ici c) ≤
      27*(2^(slots c).card * 3^(n-(slots c).card))*copies n := by
  have he := cover (Set.Ici c) (high c) ∅
    (fun _ hd i _ hi ↦ by
      obtain ⟨k,hk⟩ := mem_high.mp hi
      exact mem_high.mpr ⟨k,intent_subset_intent_iff.mpr hd hk⟩)
    (fun _ hd j hh _ ↦ False.elim (hj j (intent_subset_intent_iff.mpr hd hh)))
  rw [card_empty] at he
  have hh : copies n ≤ (2^(slots c).card * 3^(n-(slots c).card))*copies n :=
    Nat.le_mul_of_pos_left _ (by positivity)
  refine he.trans ?_
  linarith only [high_le c,hh,one_le_copies n]

private theorem binary (s : ℕ) : (s+2)*2^s ≤ 2*3^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ,pow_succ]
    linarith only [ih,Nat.zero_le (s*2^s)]

private theorem cost (s : ℕ) (hs : s ≤ n) : (s+1)*(2^s * 3^(n-s)) ≤ 2*3^n := by
  have hh := Nat.mul_le_mul_right (3^(n-s)) (binary s)
  rw [mul_assoc 2,← pow_add,Nat.add_sub_of_le hs] at hh
  linarith only [hh,Nat.zero_le (2^s*3^(n-s))]

private theorem small (n : ℕ) : 8*(19*3^n*copies n) ≤ 432*3^n*(copies n)^2 := by
  have hh : copies n ≤ copies n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (one_le_copies n)
  linarith only [Nat.mul_le_mul_left (3^n) hh,Nat.zero_le (3^n*copies n)]

theorem sand_bound (c : Model n) :
    sand c ≤ 432*3^n*(copies n)^2 := by
  unfold sand
  by_cases hi : ∃ i, Sum.inl i ∈ c.extent
  · obtain ⟨i,hi⟩ := hi
    rw [mul_comm]
    exact (Nat.mul_le_mul (few_above hi) (coarse _)).trans (small n)
  by_cases hj : ∃ j, Sum.inl j ∈ c.intent
  · obtain ⟨j,hj⟩ := hj
    exact (Nat.mul_le_mul (few_below hj) (coarse _)).trans (small n)
  refine (Nat.mul_le_mul (below (not_exists.mp hi)) (above (not_exists.mp hj))).trans ?_
  have hs : (slots c).card ≤ n := by simpa using card_le_univ (slots c)
  linarith only [Nat.mul_le_mul_right (copies n ^ 2) (cost _ hs)]


end TruthMines.Order.LatticeSandglassSeparation

end

end
