module

public import TruthMines.Core.Distributed.ExecutionCells.Filtration
public import TruthMines.Core.Distributed.ExecutionCells.BoxFaces
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Products of private simplices with active writes

An active factor has the two endpoints of a blind write. Deleting its
source commits the write. A lower priority write to the same address
then becomes an ordinary private edge, with both endpoints still
available. Priority numbers serve only to order simultaneous writes.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

structure Post (A V S : Type) where
  src : S
  dst : S
  slot : A
  val : V
  rank : ℚ

structure Disk (P A V S : Type) where
  mem : A → V
  box : P → Finset S
  act : P → Option (Post A V S)

variable {P A V S : Type}

namespace Post

def Below (w u : Post A V S) : Prop := w.slot = u.slot ∧ w.rank < u.rank

theorem Below.trans {w u v : Post A V S} (h : w.Below u) (g : u.Below v) : w.Below v :=
  ⟨h.1.trans g.1, lt_trans h.2 g.2⟩

variable [DecidableEq A] [DecidableEq S]

def fire (s : S) (p : Option (Post A V S)) : Option (Post A V S) :=
  p.filter (fun w => decide (s = w.src))

def apply (p : Option (Post A V S)) (m : A → V) : A → V :=
  match p with
  | none => m
  | some w => update m w.slot w.val

def trim (p q : Option (Post A V S)) : Option (Post A V S) :=
  match p, q with
  | some w, some u => if u.slot = w.slot ∧ u.rank < w.rank then none else some u
  | _, _ => q

omit [DecidableEq S] in
@[simp] theorem trim_none (p : Option (Post A V S)) : trim p none = none := by cases p <;> rfl
omit [DecidableEq S] in
@[simp] theorem none_trim (p : Option (Post A V S)) : trim none p = p := rfl
omit [DecidableEq A] in
@[simp] theorem none_fire (s : S) : fire s (none : Option (Post A V S)) = none := rfl
omit [DecidableEq S] in
@[simp] theorem none_apply (m : A → V) : apply (none : Option (Post A V S)) m = m := rfl

omit [DecidableEq S] in
theorem trim_some {p q : Option (Post A V S)} {u : Post A V S} :
    trim p q = some u ↔ q = some u ∧ ∀ w, p = some w → ¬ u.Below w := by
  cases p with
  | none => simp
  | some w =>
    cases q with
    | none => simp
    | some v => by_cases e : v = u <;> simp [trim, Below, e]

omit [DecidableEq A] in
theorem fire_some {p : Option (Post A V S)} {u : Post A V S} {s : S} :
    fire s p = some u ↔ p = some u ∧ s = u.src := by
  cases p <;> simp [fire,Option.filter]; grind

theorem fire_trim (s : S) (p q : Option (Post A V S)) :
    fire s (trim p q) = trim p (fire s q) := by
  cases p <;> cases q <;> simp [trim,fire,Option.filter]; split_ifs <;> simp [*]

omit [DecidableEq S] in
theorem trim_comm (p q r : Option (Post A V S)) :
    trim (trim p q) (trim p r) = trim (trim q p) (trim q r) := by
  have e (x : Option (Post A V S)) :
      trim (trim p q) (trim p r) = x ↔
      ∀ u, (trim (trim p q) (trim p r) = some u ↔ x = some u) := by
    cases trim (trim p q) (trim p r) <;> cases x <;> simp
  rw [e]
  intro u
  simp only [trim_some]
  constructor
  · rintro ⟨⟨hr,hp⟩,hq⟩
    refine ⟨⟨hr,fun w hw h => hq w ⟨hw,fun v hv g => hp v hv (h.trans g)⟩ h⟩,
      fun w hw => hp w hw.1⟩
  · rintro ⟨⟨hr,hq⟩,hp⟩
    refine ⟨⟨hr,fun w hw h => hp w ⟨hw,fun v hv g => hq v hv (h.trans g)⟩ h⟩,
      fun w hw => hq w hw.1⟩

omit [DecidableEq S] in
theorem apply_comm (p q : Option (Post A V S)) (m : A → V)
    (h : ∀ u v, p = some u → q = some v → u.slot = v.slot → u.rank ≠ v.rank) :
    apply (trim p q) (apply p m) = apply (trim q p) (apply q m) := by
  cases p with
  | none => simp
  | some u =>
    cases q with
    | none => simp
    | some v =>
      by_cases e : u.slot = v.slot
      · rcases lt_or_gt_of_ne (h _ _ rfl rfl e) with hl | hl
        · simp [trim,apply,e,hl,not_lt.mpr hl.le]
        · simp [trim,apply,e,hl,not_lt.mpr hl.le]
      simp [trim,apply,e,Ne.symm e,update_comm e]

end Post

namespace Disk

abbrev Place (P S : Type) := Σ _ : P, S

def dim (T : Finset P) (x : Disk P A V S) := weight T x.box

def cuts (T : Finset P) (x : Disk P A V S) : Finset (Place P S) :=
  T.sigma fun i => if 1 < (x.box i).card then x.box i else ∅

def Distinct (T : Finset P) (x : Disk P A V S) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ u v, x.act i = some u → x.act j = some v →
    u.slot = v.slot → u.rank ≠ v.rank

variable {T : Finset P} {x : Disk P A V S} {a b : Place P S}

theorem mem_cuts : a ∈ x.cuts T ↔ a.1 ∈ T ∧ 1 < (x.box a.1).card ∧ a.2 ∈ x.box a.1 := by
  by_cases e : 1 < (x.box a.1).card <;> simp [cuts,e]

variable [DecidableEq P] [DecidableEq A] [DecidableEq S]

def hit (x : Disk P A V S) (a : Place P S) := Post.fire a.2 (x.act a.1)

def cut (x : Disk P A V S) (a : Place P S) : Disk P A V S :=
  ⟨Post.apply (x.hit a) x.mem, Box.cut x.box a,
    update (fun i => Post.trim (x.hit a) (x.act i)) a.1 none⟩

def bd (T : Finset P) (x : Disk P A V S) : Ch (Disk P A V S) :=
  ∑ a ∈ x.cuts T, pt (x.cut a)

theorem bd_on {Q : Disk P A V S → Prop} (h : ∀ a ∈ x.cuts T, Q (x.cut a)) :
    On Q (bd T x) := .sum fun a ha => .atom (h a ha)

@[simp] theorem cut_self (x : Disk P A V S) (a : Place P S) :
    (x.cut a).act a.1 = none := by simp [cut]

theorem cut_other {i : P} (h : i ≠ a.1) :
    (x.cut a).act i = Post.trim (x.hit a) (x.act i) := by simp [cut,h]

theorem act_cut {i : P} {u : Post A V S} :
    (x.cut a).act i = some u ↔
    i ≠ a.1 ∧ x.act i = some u ∧ ∀ w, x.hit a = some w → ¬ u.Below w := by
  by_cases e : i = a.1
  · simp [e]
  rw [cut_other e, Post.trim_some]
  simp [e]

@[simp] theorem cut_box (x : Disk P A V S) (a : Place P S) :
    (x.cut a).box a.1 = (x.box a.1).erase a.2 := update_self ..

theorem cut_away {i : P} (h : i ≠ a.1) : (x.cut a).box i = x.box i := update_of_ne h ..

theorem dim_cut (ha : a ∈ x.cuts T) : (x.cut a).dim T + 1 = x.dim T := by
  obtain ⟨hi,hc,hm⟩ := mem_cuts.mp ha
  have he : (∑ i ∈ T.erase a.1, (((x.cut a).box i).card - 1)) =
      ∑ i ∈ T.erase a.1, ((x.box i).card - 1) :=
    sum_congr rfl fun _ h => by rw [cut_away (mem_erase.mp h).1]
  unfold dim weight
  rw [← sum_erase_add _ _ hi, he, ← sum_erase_add T (fun i => (x.box i).card - 1) hi,
    cut_box, card_erase_of_mem hm]
  omega

theorem swap_cut (hd : Distinct T x) (ha : a.1 ∈ T) (hb : b.1 ∈ T)
    (hs : a.1 = b.1 → x.act a.1 = none) :
    (x.cut a).cut b = (x.cut b).cut a := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  obtain ⟨m,B,H⟩ := x
  by_cases e : i = j
  · subst j
    have hf : H i = none := hs rfl
    simp only [cut,hit,Box.cut,hf,Post.none_fire,Post.none_trim,Post.none_apply,
      update_self,update_idem]
    congr 2
    ext z
    simp only [mem_erase,and_left_comm]
  have hm := Post.apply_comm (Post.fire s (H i)) (Post.fire t (H j)) m
    (fun u v hu hv => hd i ha j hb e u v (Post.fire_some.mp hu).1 (Post.fire_some.mp hv).1)
  have he : (update (fun k => Post.trim (Post.fire s (H i)) (H k)) i none) j =
      Post.trim (Post.fire s (H i)) (H j) := update_of_ne (Ne.symm e) ..
  have hg : (update (fun k => Post.trim (Post.fire t (H j)) (H k)) j none) i =
      Post.trim (Post.fire t (H j)) (H i) := update_of_ne e ..
  simp only [cut,hit,Box.cut,he,hg,Post.fire_trim,hm,update_of_ne e,update_of_ne (Ne.symm e),
    update_comm e]
  congr 1
  funext k
  by_cases ki : k = i
  · simp [ki,e]
  by_cases kj : k = j
  · simp [kj,Ne.symm e]
  simp only [update_of_ne ki,update_of_ne kj,Post.trim_comm (Post.fire s (H i))]

theorem swap_mem (ha : a ∈ x.cuts T) (hb : b ∈ (x.cut a).cuts T) :
    b ∈ x.cuts T ∧ a ∈ (x.cut b).cuts T := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  by_cases e : i = j
  · subst j
    simp only [mem_cuts, cut, Box.cut, update_self, mem_erase] at *
    rw [card_erase_of_mem ha.2.2] at hb
    rw [card_erase_of_mem hb.2.2.2]
    exact ⟨⟨ha.1,ha.2.1,hb.2.2.2⟩,ha.1,hb.2.1,hb.2.2.1.symm,ha.2.2⟩
  · simp only [mem_cuts, cut, Box.cut, update_of_ne e, update_of_ne (Ne.symm e)] at *
    exact ⟨hb,ha⟩

theorem swap_ne (hb : b ∈ (x.cut a).cuts T) : b ≠ a := by
  rintro rfl
  have := (mem_cuts.mp hb).2.2
  simp at this

theorem bd_bd (hd : x.Distinct T)
    (he : ∀ i ∈ T, ∀ u, x.act i = some u → (x.box i).card = 2) :
    bind (bd T x) (bd T) = 0 := by
  have H (a : Place P S) (ha : a ∈ x.cuts T) (b : Place P S)
      (hb : b ∈ (x.cut a).cuts T) : (x.cut a).cut b = (x.cut b).cut a := by
    obtain ⟨hi,_,hm⟩ := mem_cuts.mp ha
    obtain ⟨hj,hc,_⟩ := mem_cuts.mp hb
    apply swap_cut hd hi hj
    intro e
    rw [← e,cut_box,card_erase_of_mem hm] at hc
    cases hp : x.act a.1 with
    | none => rfl
    | some u => rw [he _ hi _ hp] at hc; omega
  unfold bd
  rw [sum_bind]
  simp only [pt_bind]
  rw [sum_sigma' (σ := fun _ => Place P S)]
  refine sum_involution (fun y _ => ⟨y.2,y.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    dsimp at *
    rw [H a ha b hb, cancel]
  · rintro ⟨a,b⟩ h _ e
    exact swap_ne (mem_sigma.mp h).2 (congrArg Sigma.fst e)
  · rintro ⟨a,b⟩ h
    exact mem_sigma.mpr (swap_mem (mem_sigma.mp h).1 (mem_sigma.mp h).2)

theorem bd_union {U : Finset P} (h : Disjoint T U) (x : Disk P A V S) :
    bd (T ∪ U) x = bd T x + bd U x := by
  have e : x.cuts (T ∪ U) = x.cuts T ∪ x.cuts U := by
    ext a
    simp only [mem_cuts, mem_union, or_and_right]
  unfold bd
  rw [e, sum_union]
  exact disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp h (mem_cuts.mp ha).1 (mem_cuts.mp hb).1

theorem bd_sum (T : Finset P) (x : Disk P A V S) :
    bd T x = ∑ i ∈ T, if 1 < (x.box i).card then ∑ s ∈ x.box i, pt (x.cut ⟨i,s⟩)
      else 0 := by
  unfold bd cuts
  rw [sum_sigma]
  exact sum_congr rfl fun _ _ => by split <;> simp

omit [DecidableEq S] [DecidableEq A] in
theorem dim_union {U : Finset P} (h : Disjoint T U) (x : Disk P A V S) :
    x.dim (T ∪ U) = x.dim T + x.dim U := sum_union h

end Disk

namespace Disk

variable {P A V S : Type}

def select (x : Disk P A V S) (i : P) (s : S) : Prop :=
  match x.act i with
  | none => s ∈ x.box i
  | some u => s = u.src

def Same (x y : Disk P A V S) (i : P) : Prop := x.box i = y.box i ∧ x.act i = y.act i

theorem Same.symm {x y : Disk P A V S} {i : P} (h : x.Same y i) : y.Same x i :=
  ⟨h.1.symm,h.2.symm⟩

theorem Same.trans {x y z : Disk P A V S} {i : P} (h : x.Same y i) (g : y.Same z i) :
    x.Same z i := ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem Same.select {x y : Disk P A V S} {i : P} (h : x.Same y i) (s : S) :
    x.select i s ↔ y.select i s := by simp only [Disk.select,h.1,h.2]

theorem fixed_away [DecidableEq P] [DecidableEq A] [DecidableEq S]
    {T : Finset P} {x : Disk P A V S} {a : Place P S} (ha : a ∈ x.cuts T)
    {i : P} {s : S} (h : x.box i = {s}) : (x.cut a).box i = {s} := by
  apply (cut_away _).trans h
  rintro rfl
  have hc := (mem_cuts.mp ha).2.1
  simp [h] at hc

variable [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq S] {x : Disk P A V S}

theorem has_cut_dim {a : Disk.Place P S} (ha : a ∈ x.cuts univ) :
    0 < x.dim univ := by have := Disk.dim_cut ha; omega

theorem no_cuts (h : ¬ 0 < x.dim univ) : Disk.bd univ x = 0 := by
  unfold Disk.bd
  exact sum_eq_zero fun _ ha => (h (Disk.has_cut_dim ha)).elim

end Disk

end TruthMines.Core.Distributed.ExecutionCells.Space
