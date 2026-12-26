module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Induction
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The floating-source half-size induction for code automata. The
shortest exact-value route bound is a separate graph theorem. -/

@[expose] public section

namespace TruthMines.Results.EDSStrongLogLinear.Routing

structure Model (P C I D A : Type*) where
  part : P → C
  read : P → I → D
  step : A → P → P
  cstep : A → C → C
  back : A → I → Option I
  coherent : ∀ a x, part (step a x) = cstep a (part x)
  depends : ∀ a x y j, part x = part y →
    (match back a j with | none => True | some i => read x i = read y i) →
    read (step a x) j = read (step a y) j
  decode : ∀ x y, part x = part y → (∀ j, read x j = read y j) → x = y
  covers : ∀ c, ∃ x, part x = c

variable {P C I D A : Type*} (M : Model P C I D A)

def run : List A → P → P
  | [], x => x
  | a :: w, x => run w (M.step a x)

def trace : List A → I → Option I
  | [], j => some j
  | a :: w, j => (trace w j).bind (M.back a)

theorem run_append (u v : List A) (x : P) :
    run M (u ++ v) x = run M v (run M u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => simpa [run] using ih (M.step a x)

theorem same_part (w : List A) (x y : P) (hc : M.part x = M.part y) :
    M.part (run M w x) = M.part (run M w y) := by
  induction w generalizing x y with
  | nil => exact hc
  | cons a w ih =>
    apply ih
    rw [M.coherent, M.coherent, hc]

theorem run_dependency (w : List A) (x y : P) (j : I)
    (hc : M.part x = M.part y)
    (h : match trace M w j with | none => True | some i => M.read x i = M.read y i) :
    M.read (run M w x) j = M.read (run M w y) j := by
  induction w generalizing x y with
  | nil => exact h
  | cons a w ih =>
    apply ih
    · rw [M.coherent, M.coherent, hc]
    · cases he : trace M w j with
      | none => trivial
      | some i =>
        apply M.depends _ _ _ _ hc
        simpa [trace, he] using h

variable [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D]

def cloud (c : C) : Finset P := Finset.univ.filter fun x => M.part x = c

def img (c : C) (v : List A) : Finset P :=
  (cloud M c).image (run M v)

omit [DecidableEq D] in
theorem nonempty_img (c : C) (w : List A) : (img M c w).Nonempty := by
  obtain ⟨x,hx⟩ := M.covers c
  exact ⟨_, Finset.mem_image.mpr ⟨x, by simp [cloud,hx], rfl⟩⟩

def HasShortReturn (K : Nat) : Prop :=
  ∀ c i d, (∃ x, M.part x = c ∧ M.read x i = d) →
    ∃ c' e, e.length ≤ K ∧
      ∀ x, M.part x = c' →
        M.part (run M e x) = c ∧ M.read (run M e x) i = d

omit [Fintype P] in
theorem small_fibre (Y : Finset P) (g : P → D) {x y : P}
    (hx : x ∈ Y) (hy : y ∈ Y) (hxy : g x ≠ g y) :
    ∃ z ∈ Y, 2*(Y.filter fun t => g t = g z).card ≤ Y.card := by
  let S := Y.filter fun t => g t = g x
  let T := Y.filter fun t => g t = g y
  by_cases hS : 2*S.card ≤ Y.card
  · exact ⟨x,hx,hS⟩
  by_cases hT : 2*T.card ≤ Y.card
  · exact ⟨y,hy,hT⟩
  have hD : Disjoint S T := Finset.disjoint_left.mpr fun z hz ht =>
    hxy ((Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp ht).2)
  have hc : S.card+T.card ≤ Y.card := by
    rw [← Finset.card_union_of_disjoint hD]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  omega

theorem half_prepend {K : Nat} (hr : HasShortReturn M K) {c : C} {v : List A}
    (hY : 1 < (img M c v).card) :
    ∃ c' e, e.length ≤ K ∧ 2*(img M c' (e ++ v)).card ≤ (img M c v).card := by
  let Y := img M c v
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hY
  obtain ⟨x,hx,hxp⟩ := Finset.mem_image.mp hp
  obtain ⟨y,hy,hyq⟩ := Finset.mem_image.mp hq
  have hc : M.part x = M.part y :=
    ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
  have hcp : M.part p = M.part q := hxp ▸ hyq ▸ same_part M v x y hc
  obtain ⟨j,hj⟩ : ∃ j, M.read p j ≠ M.read q j := by
    by_contra! h
    exact hpq (M.decode p q hcp h)
  obtain ⟨z,hz,hh⟩ := small_fibre Y (fun x => M.read x j) hp hq hj
  obtain ⟨z',hz',hzz'⟩ := Finset.mem_image.mp hz
  cases ht : trace M v j with
  | none =>
    have he := run_dependency M v x y j hc (by rw [ht]; trivial)
    exact (hj (hxp ▸ hyq ▸ he)).elim
  | some i =>
    have hcz : M.part z' = c := (Finset.mem_filter.mp hz').2
    obtain ⟨d,e,he,hforce⟩ := hr c i (M.read z' i) ⟨z',hcz,rfl⟩
    refine ⟨d,e,he,le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) hh⟩
    intro b hb
    obtain ⟨b',hb',hbb'⟩ := Finset.mem_image.mp hb
    obtain ⟨hpart,hread⟩ := hforce b' (Finset.mem_filter.mp hb').2
    rw [run_append] at hbb'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨_, by simp [cloud,hpart], hbb'⟩, ?_⟩
    have hdeps := run_dependency M v (run M e b') z' j (hpart.trans hcz.symm)
      (by simpa [ht] using hread)
    exact hbb' ▸ hzz' ▸ hdeps

theorem float_source {K : Nat} (hr : HasShortReturn M K) (p : Nat) {c : C} {v : List A}
    (hn : (img M c v).card ≤ 2^p) :
    ∃ d u, u.length ≤ K*p ∧ (img M d (u ++ v)).card = 1 := by
  induction p generalizing c v with
  | zero =>
    have hp := Finset.card_pos.mpr (nonempty_img M c v)
    exact ⟨c,[],by simp,by simpa using (show (img M c v).card = 1 by omega)⟩
  | succ p ih =>
    by_cases h : 1 < (img M c v).card
    · obtain ⟨d,e,he,hhalf⟩ := half_prepend M hr h
      rw [pow_succ] at hn
      have hs : (img M d (e ++ v)).card ≤ 2^p := by omega
      obtain ⟨f,w,hw,hfin⟩ := ih hs
      refine ⟨f,w ++ e,?_,by simpa [List.append_assoc] using hfin⟩
      rw [List.length_append, Nat.mul_succ]
      omega
    · have hp := Finset.card_pos.mpr (nonempty_img M c v)
      exact ⟨c,[],by simp,by simpa using (show (img M c v).card = 1 by omega)⟩

theorem float_with_steering {K B : Nat} (hr : HasShortReturn M K)
    (c₀ target : C) (p : Nat) (hp : (img M target []).card ≤ 2^p)
    (steer : ∀ d, ∃ u : List A, u.length ≤ B ∧
      ∀ x, M.part x = c₀ → M.part (run M u x) = d) :
    ∃ w, w.length ≤ K*p+B ∧ (img M c₀ w).card = 1 := by
  obtain ⟨d,v,hv,hfin⟩ := float_source M hr p hp
  obtain ⟨u,hu,hmove⟩ := steer d
  refine ⟨u ++ v, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · have hs : img M c₀ (u ++ v) ⊆ img M d v := by
      intro y hy
      obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hy
      rw [run_append] at hxy
      exact Finset.mem_image.mpr ⟨_, by simp [cloud,hmove x (Finset.mem_filter.mp hx).2], hxy⟩
    have upper := Finset.card_le_card hs
    have lower := Finset.card_pos.mpr (nonempty_img M c₀ (u ++ v))
    simp only [List.append_nil] at hfin
    omega


end TruthMines.Results.EDSStrongLogLinear.Routing

namespace TruthMines.Results.EDSStrongLogLinear.Paths

variable {N C A : Type*}

inductive Route (E : N → A → N → Prop) (H : N → A → C → Prop) :
    N → C → List A → Prop
  | stop {x a c} : H x a c → Route E H x c [a]
  | follow {x y a c w} : E x a y → Route E H y c w → Route E H x c (a :: w)

variable {E : N → A → N → Prop} {H : N → A → C → Prop} [DecidableEq N]

theorem shortest_support {x c w} (hr : Route E H x c w)
    (hmin : ∀ d v, Route E H x d v → w.length ≤ v.length) :
    ∃ S : Finset N, S.card = w.length ∧ x ∈ S ∧
      ∀ y ∈ S, ∃ d v, Route E H y d v ∧ v.length ≤ w.length := by
  induction hr with
  | @stop x a c hh =>
    refine ⟨{x},by simp,by simp,?_⟩
    intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨c,[a],Route.stop hh,le_rfl⟩
  | @follow x y a c w he hw ih =>
    have htail : ∀ d v, Route E H y d v → w.length ≤ v.length := by
      intro d v hd
      have t := hmin d (a :: v) (Route.follow he hd)
      simp only [List.length_cons] at t
      omega
    obtain ⟨S,hS,hy,hR⟩ := ih htail
    have hx : x ∉ S := by
      intro h
      obtain ⟨d,v,hv,hL⟩ := hR x h
      have ht := hmin d v hv
      simp only [List.length_cons] at ht
      omega
    refine ⟨insert x S, by simp [hx,hS], Finset.mem_insert_self _ _, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨c,a :: w,Route.follow he hw,le_rfl⟩
    · obtain ⟨d,v,hv,hL⟩ := hR z hz
      exact ⟨d,v,hv,by simp only [List.length_cons]; omega⟩

theorem exists_short_route [Fintype N] {x c w} (hr : Route E H x c w) :
    ∃ d v, Route E H x d v ∧ v.length ≤ Fintype.card N := by
  classical
  have ex : ∃ k, ∃ d v, Route E H x d v ∧ v.length=k :=
    ⟨w.length,c,w,hr,rfl⟩
  obtain ⟨d,v,hv,hlen⟩ := Nat.find_spec ex
  have hmin : ∀ a u, Route E H x a u → v.length ≤ u.length := by
    intro a u hu
    rw [hlen]
    exact Nat.find_min' ex ⟨a,u,hu,rfl⟩
  obtain ⟨S,hcard,-,-⟩ := shortest_support (E := E) hv hmin
  exact ⟨d,v,hv,hcard ▸ Finset.card_le_univ S⟩


end TruthMines.Results.EDSStrongLogLinear.Paths

namespace TruthMines.Results.EDSStrongLogLinear.ValueBudget

variable {X I V : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq V] [Fintype I]

def tokens (f : X → I → V) (S : Finset X) : Finset (I × V) :=
  S.biUnion (fun x => (Finset.univ : Finset I).image (fun i => (i,f x i)))

def Edge (f : X → I → V) (C : Finset X) (x y : X) : Prop :=
  x ∈ C ∧ y ∈ C ∧ ∃ j, ∀ i, i ≠ j → f x i = f y i

omit [DecidableEq X] in
theorem token_single (f : X → I → V) (x : X) :
    (tokens f {x}).card = Fintype.card I := by
  unfold tokens
  rw [Finset.singleton_biUnion, Finset.card_image_of_injective]
  · rfl
  · intro a b he
    exact congrArg Prod.fst he

theorem tokens_insert_one (f : X → I → V) (S : Finset X) {x y : X} {j : I}
    (hx : x ∈ S) (hf : ∀ i, i ≠ j → f x i = f y i) :
    (tokens f (insert y S)).card ≤ (tokens f S).card+1 := by
  have hsub : tokens f (insert y S) ⊆ insert (j,f y j) (tokens f S) := by
    intro z hz
    obtain ⟨t,ht,hz'⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz'
    rcases Finset.mem_insert.mp ht with rfl | ht
    · by_cases hi : i=j
      · subst i
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        exact ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [hf i hi]⟩⟩
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

omit [DecidableEq X] [DecidableEq I] [DecidableEq V] [Fintype I] in
theorem boundary {E : X → X → Prop} {x y : X} {U : X → Prop}
    (hx : U x) (hr : Relation.ReflTransGen E x y) (hy : ¬U y) :
    ∃ z t, U z ∧ ¬U t ∧ E z t := by
  classical
  induction hr with
  | refl => exact (hy hx).elim
  | @tail v w _ hE ih =>
    by_cases hv : U v
    · exact ⟨v,w,hv,hy,hE⟩
    · exact ih hv

theorem growth_from (f : X → I → V) (C : Finset X)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (Edge f C) x y)
    (d : Nat) (S : Finset X) (hsub : S ⊆ C) (hne : S.Nonempty)
    (hd : C.card ≤ S.card + d) :
    (tokens f C).card ≤ (tokens f S).card + d := by
  classical
  induction d generalizing S with
  | zero =>
    have same : S = C := Finset.eq_of_subset_of_card_le hsub (by simpa using hd)
    simp [same]
  | succ d ih =>
    by_cases hEq : S = C
    · simp [hEq]
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,hyn⟩ : ∃ y ∈ C, y ∉ S := by
      by_contra! hn
      exact hEq (Finset.Subset.antisymm hsub hn)
    obtain ⟨a,b,ha,hb,_,hbC,j,hj⟩ :=
      boundary (U := fun x => x ∈ S) hx (hconn x (hsub hx) y hy) hyn
    have hSc : (insert b S).card = S.card+1 := Finset.card_insert_of_notMem hb
    have hbsub : insert b S ⊆ C := Finset.insert_subset_iff.mpr ⟨hbC,hsub⟩
    have hnew : C.card ≤ (insert b S).card + d := by rw [hSc]; omega
    have hcap := ih (insert b S) hbsub ⟨b,Finset.mem_insert_self _ _⟩ hnew
    have htok := tokens_insert_one f S ha hj
    omega

theorem token_budget (f : X → I → V) (C : Finset X)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (Edge f C) x y)
    (hne : C.Nonempty) : (tokens f C).card ≤ Fintype.card I + (C.card - 1) := by
  have hp := Finset.card_pos.mpr hne
  obtain ⟨x,hx⟩ := hne
  have h := growth_from f C hconn (C.card-1) {x} (Finset.singleton_subset_iff.mpr hx)
    (by simp) (by simp; omega)
  simpa [token_single] using h

omit [DecidableEq X] in
theorem token_decomp (f : X → I → V) (C : Finset X) :
    tokens f C = (Finset.univ : Finset I).biUnion
      (fun i => (C.image fun x => f x i).image fun a => (i,a)) := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨f x i, Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩⟩
  · intro h
    obtain ⟨i,_,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

omit [DecidableEq X] in
theorem token_card_sum (f : X → I → V) (C : Finset X) :
    (tokens f C).card = ∑ i, (C.image fun x => f x i).card := by
  have hdis : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => (C.image fun x => f x i).image fun a => (i,a)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨u,_,heu⟩ := Finset.mem_image.mp hi
    obtain ⟨v,_,hev⟩ := Finset.mem_image.mp hj
    exact hij (congrArg Prod.fst (heu.trans hev.symm))
  rw [token_decomp, Finset.card_biUnion hdis]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)

theorem active_node_budget (f : X → I → V) (C : Finset X)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (Edge f C) x y)
    (hne : C.Nonempty) :
    ∑ i ∈ (Finset.univ : Finset I).filter
       (fun i => 2 ≤ (C.image fun x => f x i).card),
      (C.image fun x => f x i).card ≤ 2*(C.card-1) := by
  let b (i : I) := (C.image fun x => f x i).card
  let S := (Finset.univ : Finset I).filter (fun i => 2≤b i)
  have hpos (i : I) : 0 < b i := by
    obtain ⟨x,hx⟩ := hne
    exact Finset.card_pos.mpr ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  have hcycle : (∑ i, (b i-1)) + Fintype.card I = ∑ i, b i := by
    calc
      _ = ∑ i, ((b i-1)+1) := by simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl (fun i _ => by have h := hpos i; omega)
  have hbig := token_budget f C hconn hne
  rw [token_card_sum] at hbig
  have hbudget : ∑ i, (b i-1) ≤ C.card-1 := by
    change (∑ i, b i) ≤ _ at hbig
    omega
  change (∑ i ∈ S, b i) ≤ _
  calc
    _ ≤ ∑ i ∈ S, 2*(b i-1) := Finset.sum_le_sum (fun i hi => by
      have h := (Finset.mem_filter.mp hi).2
      omega)
    _ = 2*(∑ i ∈ S, (b i-1)) := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => Nat.zero_le (b i-1)))
      hbudget)

end TruthMines.Results.EDSStrongLogLinear.ValueBudget



namespace TruthMines.Results.EDSStrongLogLinear.Routing

open TruthMines.Results.EDSStrongLogLinear.Paths

variable {P C I D A : Type*} (M : Model P C I D A)
  [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I]

def values (c : C) (i : I) : Finset D := (cloud M c).image (fun x => M.read x i)
def active (c : C) (i : I) : Prop := 2 ≤ (values M c i).card

def activeCoords (c : C) : Finset I :=
  Finset.univ.filter (fun i => 2 ≤ (values M c i).card)

abbrev Node := Σ c : C, Σ i : ↥(activeCoords M c), ↥(values M c i.1)

omit [DecidableEq P] [Fintype I] in
theorem read_mem (x : P) (i : I) : M.read x i ∈ values M (M.part x) i :=
  Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩

def nodeAt (x : P) (i : I) (hi : active M (M.part x) i) : Node M :=
  ⟨M.part x,⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,⟨M.read x i,read_mem M x i⟩⟩⟩

def atNode (n : Node M) (x : P) : Prop :=
  M.part x = n.1 ∧ M.read x n.2.1.1 = n.2.2.1

omit [DecidableEq P] in
theorem at_nodeAt (x : P) (i : I) (hi : active M (M.part x) i) :
    atNode M (nodeAt M x i hi) x := ⟨rfl,rfl⟩


def revEdge (n : Node M) (a : A) (m : Node M) : Prop :=
  ∃ x, atNode M m x ∧ atNode M n (M.step a x) ∧ M.back a n.2.1.1 = some m.2.1.1

def revHalt (n : Node M) (a : A) (c : C) : Prop :=
  ∃ x, M.part x = c ∧ atNode M n (M.step a x) ∧
    ∀ y, M.part y = c →
      match M.back a n.2.1.1 with
      | none => True
      | some i => M.read y i = M.read x i

omit [DecidableEq P] in
theorem same_node_step {n : Node M} {a : A} {x y : P} (hx : atNode M n (M.step a x))
    (hc : M.part y = M.part x)
    (hd : match M.back a n.2.1.1 with
      | none => True
      | some i => M.read y i = M.read x i) : atNode M n (M.step a y) := by
  exact ⟨(M.coherent a y).trans ((congrArg (M.cstep a) hc).trans
      ((M.coherent a x).symm.trans hx.1)),
    (M.depends a y x n.2.1.1 hc hd).trans hx.2⟩

omit [DecidableEq P] in
theorem return_route_sound {n : Node M} {c : C} {u : List A}
    (h : Route (revEdge M) (revHalt M) n c u) (x : P) (hx : M.part x = c) :
    atNode M n (run M u.reverse x) := by
  induction h with
  | @stop n a c hh =>
    obtain ⟨y,hy,hy',h⟩ := hh
    simpa [run] using same_node_step M hy' (hx.trans hy.symm) (h x hx)
  | @follow n m a c u he hr ih =>
    obtain ⟨y,hy,hy',h⟩ := he
    have ht := ih hx
    have hh : M.part (run M u.reverse x) = M.part y := ht.1.trans hy.1.symm
    have hv : M.read (run M u.reverse x) m.2.1.1 = M.read y m.2.1.1 :=
      ht.2.trans hy.2.symm
    simpa [List.reverse_cons,run_append,run] using
      same_node_step M hy' hh (by rw [h]; exact hv)

omit [DecidableEq P] [Fintype I] in
theorem read_constant {x y : P} {i : I} (hc : M.part y = M.part x)
    (hi : ¬active M (M.part x) i) : M.read y i = M.read x i := by
  have hy : M.read y i ∈ values M (M.part x) i := by simpa only [hc] using read_mem M y i
  by_contra hn
  exact hi (Finset.one_lt_card.mpr ⟨_,hy,_,read_mem M x i,hn⟩)

omit [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] in
theorem trace_snoc (u : List A) (a : A) (j : I) :
    trace M (u ++ [a]) j = (M.back a j).bind (trace M u) := by
  induction u with
  | nil => cases h : M.back a j <;> simp [trace,h]
  | cons b v ih =>
    simp only [List.cons_append,trace,ih,Option.bind_assoc]

omit [DecidableEq P] in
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

omit [DecidableEq P] in
theorem hasShortReturn_from_routes [Fintype C]
    (hreset : ∀ x : P, ∃ y w, run M w y = x ∧ ∀ j, trace M w j = none) :
    HasShortReturn M (Fintype.card (Node M)) := by
  classical
  intro c j d hd
  obtain ⟨x,hx,hxd⟩ := hd
  subst c d
  by_cases hact : active M (M.part x) j
  · obtain ⟨y,w,hwy,hw⟩ := hreset x
    have ha : active M (M.part (run M w y)) j := by rwa [hwy]
    obtain ⟨c,u,hu⟩ := return_route_complete M w y j (hw j) ha
    obtain ⟨c',u',hu',hlen⟩ := exists_short_route hu
    refine ⟨c',u'.reverse,by simpa using hlen,?_⟩
    intro z hz
    have hp := return_route_sound M hu' z hz
    change M.part (run M u'.reverse z) = M.part (run M w y) ∧
      M.read (run M u'.reverse z) j = M.read (run M w y) j at hp
    simpa only [hwy] using hp
  · exact ⟨M.part x,[],by simp,fun z hz => ⟨hz,read_constant M hz hact⟩⟩


omit [DecidableEq P] in
theorem node_card [Fintype C] :
    Fintype.card (Node M) = ∑ c, ∑ i ∈ activeCoords M c, (values M c i).card := by
  simp only [Node, Fintype.card_sigma, Fintype.card_coe]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.attach_eq_univ]
  exact Finset.sum_attach (activeCoords M c) (fun i => (values M c i).card)

theorem short_return_with_budget [Fintype C]
    (hreset : ∀ x : P, ∃ y w, run M w y = x ∧ ∀ j, trace M w j = none)
    (hconn : ∀ c x, x ∈ cloud M c → ∀ y, y ∈ cloud M c →
      Relation.ReflTransGen (TruthMines.Results.EDSStrongLogLinear.ValueBudget.Edge (M.read) (cloud M c)) x y) :
    HasShortReturn M (2*(∑ c, ((cloud M c).card-1))) := by
  classical
  have hb : Fintype.card (Node M) ≤ 2*(∑ c, ((cloud M c).card-1)) := by
    rw [node_card, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    apply TruthMines.Results.EDSStrongLogLinear.ValueBudget.active_node_budget
    · intro x hx y hy
      exact hconn c x hx y hy
    · obtain ⟨x,hx⟩ := M.covers c
      exact ⟨x,by simp [cloud,hx]⟩
  intro c j d hd
  obtain ⟨c',v,hv,out⟩ := hasShortReturn_from_routes M hreset c j d hd
  exact ⟨c',v,hv.trans hb,out⟩



end TruthMines.Results.EDSStrongLogLinear.Routing
