module

public import TruthMines.Results.EDSStrongLogLinear.Routing

/-! A route may remember a component of a colour-deleted graph
rather than merely a value of that colour. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.Refined

open TruthMines.Results.EDSStrongLogLinear.Routing

variable {P C I D A : Type*} (M : Model P C I D A)

def UniqueOutput : Prop :=
  ∀ a j k i, M.back a j = some i → M.back a k = some i → j = k

def ColourEdge (U : P → Prop) (i : I) (x y : P) : Prop :=
  U x ∧ U y ∧ M.part x = M.part y ∧ ∀ j, j ≠ i → M.read x j = M.read y j

def PlainEdge (U : P → Prop) (x y : P) : Prop :=
  ∃ i, ColourEdge M U i x y

def AvoidEdge (U : P → Prop) (i : I) (x y : P) : Prop :=
  ∃ j, j ≠ i ∧ ColourEdge M U j x y

abbrev AvoidPath (U : P → Prop) (i : I) :=
  Relation.ReflTransGen (AvoidEdge M U i)

theorem same_part_plain {U : P → Prop} {x y : P}
    (h : Relation.ReflTransGen (PlainEdge M U) x y) : M.part x = M.part y := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨_,_,_,hh,_⟩ := h
    exact ih.trans hh

theorem avoid_to_plain {U : P → Prop} {i : I} {x y : P}
    (h : AvoidPath M U i x y) : Relation.ReflTransGen (PlainEdge M U) x y :=
  by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact ih.tail ⟨he.choose,he.choose_spec.2⟩

theorem same_part_avoid {U : P → Prop} {i : I} {x y : P}
    (h : AvoidPath M U i x y) : M.part x = M.part y :=
  same_part_plain M (avoid_to_plain M h)

theorem avoid_symm {U : P → Prop} {i : I} {x y : P}
    (h : AvoidPath M U i x y) : AvoidPath M U i y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hh ih =>
    obtain ⟨k,hki,hx,hy,hp,hr⟩ := hh
    exact (Relation.ReflTransGen.single ⟨k,hki,hy,hx,hp.symm,fun j hj => (hr j hj).symm⟩).trans ih

theorem step_edge (hU : UniqueOutput M) {U V : P → Prop} (a : A)
    (hs : ∀ x, U x → V (M.step a x)) {k : I} {x y : P}
    (h : ColourEdge M U k x y) :
    M.step a x = M.step a y ∨
      ∃ j, M.back a j = some k ∧ ColourEdge M V j (M.step a x) (M.step a y) := by
  classical
  obtain ⟨hx,hy,hpart,hr⟩ := h
  have hpart' : M.part (M.step a x) = M.part (M.step a y) := by
    rw [M.coherent, M.coherent, hpart]
  have eqAt (j : I) (hj : M.back a j ≠ some k) :
      M.read (M.step a x) j = M.read (M.step a y) j := by
    apply M.depends _ _ _ _ hpart
    cases hb : M.back a j with
    | none => trivial
    | some i =>
      refine hr i ?_
      intro he
      exact hj (by simpa [he] using hb)
  by_cases hex : ∃ j, M.back a j = some k
  · obtain ⟨j,hj⟩ := hex
    right
    refine ⟨j,hj,hs x hx,hs y hy,hpart',fun l hl => eqAt l (fun he => ?_)⟩
    exact hl (hU a l j k he hj)
  · exact Or.inl (M.decode _ _ hpart' (fun j => eqAt j (fun hj => hex ⟨j,hj⟩)))

theorem step_avoiding (hU : UniqueOutput M) {U V : P → Prop} (a : A)
    (hs : ∀ x, U x → V (M.step a x)) {i j : I}
    (hji : M.back a j = some i) {x y : P} (h : AvoidPath M U i x y) :
    AvoidPath M V j (M.step a x) (M.step a y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hh ih =>
    obtain ⟨k,hki,he⟩ := hh
    rcases step_edge M hU a hs he with e | ⟨l,hl,hle⟩
    · rwa [← e]
    · apply ih.tail
      refine ⟨l,fun heq => hki ?_,hle⟩
      subst l
      exact Option.some.inj (hl.symm.trans hji)

theorem run_avoiding (hU : UniqueOutput M) {U V : P → Prop} (w : List A)
    (hs : ∀ x, U x → V (run M w x)) {i j : I}
    (hji : trace M w j = some i) {x y : P} (h : AvoidPath M U i x y) :
    AvoidPath M V j (run M w x) (run M w y) := by
  induction w generalizing U i x y with
  | nil =>
    obtain rfl : j = i := Option.some.inj hji
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ he ih =>
      obtain ⟨k,hki,hu,hv,hc,hr⟩ := he
      exact ih.tail ⟨k,hki,hs u hu,hs v hv,hc,hr⟩
  | cons a w ih =>
    cases hw : trace M w j with
    | none => simp [trace,hw] at hji
    | some k =>
      let U' : P → Prop := fun z => ∃ p, U p ∧ M.step a p = z
      have hs' : ∀ p, U' p → V (run M w p) := by
        rintro p ⟨q,hq,rfl⟩
        exact hs q hq
      exact ih (U:=U') hs' hw (step_avoiding M hU a (fun p hp => ⟨p,hp,rfl⟩)
        (by simpa [trace,hw] using hji) h)

theorem step_constant_path (hU : UniqueOutput M) {U V : P → Prop} (a : A)
    (hs : ∀ x, U x → V (M.step a x)) (j : I) {x y : P}
    (hc : ∀ z, M.part z = M.part x → M.read (M.step a z) j = M.read (M.step a x) j)
    (h : Relation.ReflTransGen (PlainEdge M U) x y) :
    AvoidPath M V j (M.step a x) (M.step a y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v hpath he ih =>
    obtain ⟨k,hk⟩ := he
    rcases step_edge M hU a hs hk with e | ⟨l,_,hl⟩
    · rwa [← e]
    · by_cases hh : l = j
      · have partU := (same_part_plain M hpath).symm
        have partV := hk.2.2.1.symm.trans partU
        have hEq : M.step a u = M.step a v := M.decode _ _ hl.2.2.1 (fun i => by
          by_cases hi : i = l
          · simpa only [hi,hh] using (hc u partU).trans (hc v partV).symm
          · exact hl.2.2.2 _ hi)
        rwa [← hEq]
      · exact ih.tail ⟨l,hh,hl⟩

end TruthMines.Results.EDSAbelianUnits.Refined

namespace TruthMines.Results.EDSAbelianUnits.Refined

open TruthMines.Results.EDSStrongLogLinear.Routing
open TruthMines.Results.EDSStrongLogLinear.Paths

variable {P C I D A : Type*} (M : Model P C I D A)
  [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I]

def Inside (c : C) (x : P) : Prop := M.part x = c

noncomputable def component (c : C) (i : I) (x : P) : Finset P := by
  classical
  exact (cloud M c).filter (AvoidPath M (Inside M c) i x)

omit [DecidableEq P] [DecidableEq D] [Fintype I] in
@[simp] theorem mem_component {c : C} {i : I} {x y : P} :
    y ∈ component M c i x ↔ Inside M c y ∧ AvoidPath M (Inside M c) i x y := by
  classical
  simp [component,cloud,Inside]

noncomputable def components (c : C) (i : I) : Finset (Finset P) :=
  (cloud M c).image (component M c i)

abbrev Node := Σ c : C, Σ i : ↥(activeCoords M c), ↥(components M c i.val)

noncomputable def nodeAt (x : P) (i : I) (hi : active M (M.part x) i) : Node M :=
  ⟨M.part x, ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,
    ⟨component M (M.part x) i x, Finset.mem_image.mpr
      ⟨x, by simp [cloud],rfl⟩⟩⟩⟩

def atNode (n : Node M) (x : P) : Prop := x ∈ n.2.2.val

theorem at_nodeAt (x : P) (i : I) (hi : active M (M.part x) i) :
    atNode M (nodeAt M x i hi) x :=
  (mem_component M).2 ⟨rfl,Relation.ReflTransGen.refl⟩

theorem node_part {n : Node M} {x : P} (hx : atNode M n x) :
    M.part x = n.1 := by
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp n.2.2.property
  change x ∈ n.2.2.val at hx
  rw [← hp] at hx
  exact ((mem_component M).1 hx).1

theorem node_path {n : Node M} {x y : P} (hx : atNode M n x) (hy : atNode M n y) :
    AvoidPath M (Inside M n.1) n.2.1.val x y := by
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp n.2.2.property
  change x ∈ n.2.2.val at hx
  change y ∈ n.2.2.val at hy
  rw [← hp] at hx hy
  exact (avoid_symm M ((mem_component M).1 hx).2).trans ((mem_component M).1 hy).2

theorem at_of_path {n : Node M} {x y : P} (hx : atNode M n x) (hy : M.part y = n.1)
    (h : AvoidPath M (Inside M n.1) n.2.1.val x y) :
    atNode M n y := by
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp n.2.2.property
  change x ∈ n.2.2.val at hx
  change y ∈ n.2.2.val
  rw [← hp] at hx ⊢
  exact (mem_component M).2 ⟨hy,((mem_component M).1 hx).2.trans h⟩

def revEdge (n : Node M) (a : A) (m : Node M) : Prop :=
  ∃ x, atNode M m x ∧ atNode M n (M.step a x) ∧ M.back a n.2.1.val = some m.2.1.val

def revHalt (n : Node M) (a : A) (c : C) : Prop :=
  ∃ x, M.part x = c ∧ atNode M n (M.step a x) ∧
    ∀ y, M.part y = c →
      match M.back a n.2.1.val with
      | none => True
      | some i => M.read y i = M.read x i

def Connected : Prop :=
  ∀ x y : P, M.part y = M.part x →
    Relation.ReflTransGen (PlainEdge M (Inside M (M.part x))) x y

theorem return_route_sound (hU : UniqueOutput M) (hC : Connected M)
    {n : Node M} {c : C} {u : List A} (h : Route (revEdge M) (revHalt M) n c u)
    (x : P) (hx : M.part x = c) : atNode M n (run M u.reverse x) := by
  induction h with
  | @stop n a c hh =>
    obtain ⟨y,hy,hy',h⟩ := hh
    have ht : ∀ z, M.part z = M.part y → M.part (M.step a z) = n.1 := by
      intro z hz
      rw [M.coherent, hz, ← M.coherent]
      exact node_part M hy'
    have hconstant : ∀ z, M.part z = M.part y →
        M.read (M.step a z) n.2.1.val = M.read (M.step a y) n.2.1.val :=
      fun z hz => M.depends _ _ _ _ hz (h z (hz.trans hy))
    have path := step_constant_path M hU (U := Inside M (M.part y)) (V := Inside M n.1) a ht n.2.1.val hconstant (hC y x (hx.trans hy.symm))
    simpa [run] using at_of_path M hy' (ht x (hx.trans hy.symm)) path
  | @follow n m a c v he hr ih =>
    obtain ⟨y,hy,hy',hh⟩ := he
    let z := run M v.reverse x
    have hz : atNode M m z := ih hx
    have ht : ∀ p, Inside M m.1 p → Inside M n.1 (M.step a p) := by
      intro p hp
      change M.part p = m.1 at hp
      change M.part (M.step a p) = n.1
      rw [M.coherent, hp, ← node_part M hy, ← M.coherent]
      exact node_part M hy'
    have path := step_avoiding M hU a ht hh (node_path M hy hz)
    simpa [List.reverse_cons,run_append,run,z] using
      at_of_path M hy' (ht z (node_part M hz)) path

theorem return_route_complete (w : List A) (x : P) (j : I) (hz : trace M w j = none)
    (ha : active M (M.part (run M w x)) j) :
    ∃ c u, Route (revEdge M) (revHalt M) (nodeAt M (run M w x) j ha) c u := by
  classical
  induction w using List.reverseRecOn generalizing j with
  | nil => simp [trace] at hz
  | append_singleton u a ih =>
    rw [trace_snoc] at hz
    have hr : run M (u ++ [a]) x = M.step a (run M u x) := by simp [run_append,run]
    simp only [hr] at ha ⊢
    let y := run M u x
    cases h : M.back a j with
    | none =>
      refine ⟨M.part y,[a],Route.stop ⟨y,rfl,at_nodeAt M _ _ _,?_⟩⟩
      intro z hz
      change (match M.back a j with | none => True | some i => M.read z i = M.read y i)
      rw [h]
      trivial
    | some i =>
      by_cases hi : active M (M.part y) i
      · have htr : trace M u i = none := by simpa [h] using hz
        obtain ⟨c,v,hv⟩ := ih i htr hi
        exact ⟨c,a::v,Route.follow ⟨y,at_nodeAt M _ _ _,at_nodeAt M _ _ _,h⟩ hv⟩
      · refine ⟨M.part y,[a],Route.stop ⟨y,rfl,at_nodeAt M _ _ _,?_⟩⟩
        intro z hz
        change (match M.back a j with | none => True | some i => M.read z i = M.read y i)
        rw [h]
        exact read_constant M hz hi

theorem short_return [Fintype C] (hU : UniqueOutput M) (hC : Connected M)
    (hreset : ∀ x : P, ∃ y w, run M w y = x ∧ ∀ j, trace M w j = none)
    (x : P) (i : I) (hi : active M (M.part x) i) :
    ∃ c u, u.length ≤ Fintype.card (Node M) ∧
      ∀ y, M.part y = c → AvoidPath M (Inside M (M.part x)) i x (run M u y) := by
  classical
  obtain ⟨z,w,hw,hr⟩ := hreset x
  subst x
  obtain ⟨c,u,h⟩ := return_route_complete M w z i (hr i) hi
  obtain ⟨d,v,hv,hL⟩ := exists_short_route h
  exact ⟨d,v.reverse,by simpa using hL,fun y hy =>
    node_path M (at_nodeAt M _ _ _) (return_route_sound M hU hC hv y hy)⟩

end TruthMines.Results.EDSAbelianUnits.Refined

namespace TruthMines.Results.EDSAbelianUnits.Refined

open TruthMines.Results.EDSStrongLogLinear.Routing

variable {P C I D A : Type*} (M : Model P C I D A)
  [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype C]

def Later (c : C) : List A → C
  | [] => c
  | a :: w => Later (M.cstep a c) w
termination_by w => w.length

omit [DecidableEq P] [Fintype I] in
/-- With an active coordinate in every chart, some letter acting on
some whole chart omits an active coordinate of its target chart. -/
theorem first_drop (c₀ : C) (hActive : ∀ c : C, ∃ i, active M c i)
    (hReset : ∃ w : List A, ∀ j, trace M w j = none) :
    ∃ (c : C) (a : A) (j : I), active M (M.cstep a c) j ∧
      ∀ x y : P, M.part x = c → M.part y = c →
        M.read (M.step a x) j = M.read (M.step a y) j := by
  classical
  by_contra H
  have feeder (a : A) (c : C) (j : I) (hj : active M (M.cstep a c) j) :
      ∃ i, M.back a j = some i ∧ active M c i := by
    cases hb : M.back a j with
    | none =>
      exfalso
      apply H
      refine ⟨c,a,j,hj,fun x y hx hy => M.depends a x y j (hx.trans hy.symm) ?_⟩
      simp [hb]
    | some i =>
      by_cases hi : active M c i
      · exact ⟨i,rfl,hi⟩
      · exfalso
        apply H
        refine ⟨c,a,j,hj,fun x y hx hy => M.depends a x y j (hx.trans hy.symm) ?_⟩
        rw [hb]
        exact read_constant M (hx.trans hy.symm) (by simpa only [hy] using hi)
  have survives (w : List A) (c : C) (j : I) (hj : active M (Later M c w) j) :
      ∃ i, trace M w j = some i ∧ active M c i := by
    induction w generalizing c j with
    | nil => exact ⟨j,rfl,by simpa only [Later] using hj⟩
    | cons a v ih =>
      have hSmall : active M (Later M (M.cstep a c) v) j := by
        simpa only [Later] using hj
      obtain ⟨k,hk,hkAct⟩ := ih _ _ hSmall
      obtain ⟨i,hi,hiAct⟩ := feeder a c k hkAct
      exact ⟨i,by simp [trace,hk,hi],hiAct⟩
  obtain ⟨w,hw⟩ := hReset
  obtain ⟨j,hj⟩ := hActive (Later M c₀ w)
  obtain ⟨i,hi,_⟩ := survives w c₀ j hj
  rw [hw] at hi
  contradiction

/-- The floating source change stays in the selected component
inside the actual pre-existing image, not merely inside its chart. -/
theorem prepend_into_image_component
    (hU : UniqueOutput M) (hC : Connected M)
    (hreset : ∀ x : P, ∃ y w, run M w y = x ∧ ∀ j, trace M w j = none)
    (c : C) (v : List A) (x : P) (hx : M.part x = c) (j : I)
    (hVar : ∃ y z : P, M.part y = c ∧ M.part z = c ∧
      M.read (run M v y) j ≠ M.read (run M v z) j) :
    ∃ (c' : C) (u : List A), u.length ≤ Fintype.card (Node M) ∧
      ∀ y : P, M.part y = c' →
        AvoidPath M (fun p => p ∈ img M c v) j (run M v x) (run M (u ++ v) y) := by
  classical
  have hFeeder : ∃ i, trace M v j = some i ∧ active M (M.part x) i := by
    obtain ⟨y,z,hy,hz,hne⟩ := hVar
    cases ht : trace M v j with
    | none => exact (hne (run_dependency M v y z j (hy.trans hz.symm) (by simp [ht]))).elim
    | some i =>
      refine ⟨i,rfl,?_⟩
      by_contra hNot
      exact hne (run_dependency M v y z j (hy.trans hz.symm) (by
        rw [ht]
        exact read_constant M (hy.trans hz.symm) (by simpa only [hx,hz] using hNot)))
  obtain ⟨i,hi,hAct⟩ := hFeeder
  obtain ⟨c',u,hu,hret⟩ := short_return M hU hC hreset x i hAct
  refine ⟨c',u,hu,fun y hy => ?_⟩
  have hMem : ∀ p, Inside M (M.part x) p → run M v p ∈ img M c v := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p, by simp [cloud,show M.part p = c from hp.trans hx],rfl⟩
  rw [run_append]
  exact run_avoiding M hU v hMem hi (hret y hy)

end TruthMines.Results.EDSAbelianUnits.Refined
