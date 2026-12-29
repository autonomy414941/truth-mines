module

public import TruthMines.Results.CaccettaHaggkvistGirth.DigraphGirth
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Directed pentagon packing for the four-step theorem

This file builds the independent-two pentagon packing and weighted deficit
frame used by the overlap argument in the four-step independence-three proof.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth
namespace Digraph

variable {V : Type*}

/-- Distinct vertices with no arc in either direction. -/
def nonAdjacentPair (D : Digraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x

/-- The whole vertex set contains no independent triple. -/
def noIndependentThree (D : Digraph V) : Prop :=
  ∀ x y z : V, D.nonAdjacentPair x y → D.nonAdjacentPair x z → ¬ D.nonAdjacentPair y z

/-- The independence-two case of the shortest-cycle bound: vertices at
positions 0, 2 and 4 in a shortest cycle of length greater than five would
be independent. This is the standard starting point for the packing argument. -/
theorem hasCycleAtMost_five_of_noIndependentThree {D : Digraph V} (hind : D.noIndependentThree)
    (hex : ∃ c, D.IsCycle c) : D.HasCycleAtMost 5 := by
  classical
  have hexn : ∃ n : ℕ, ∃ c, D.IsCycle c ∧ c.length = n := by
    obtain ⟨c, hc⟩ := hex
    exact ⟨c.length, c, hc, rfl⟩
  let N := Nat.find hexn
  obtain ⟨c, hc, hlen⟩ : ∃ c, D.IsCycle c ∧ c.length = N := Nat.find_spec hexn
  by_contra hno
  have hlong : 5 < N := Nat.lt_of_not_ge (fun h => hno ⟨c, hc, hlen.trans_le h⟩)
  have short {u : V} {l : List V} (hw : D.IsWalk u u l) (hne : l ≠ [])
      (hlt : l.length < N) : False := by
    obtain ⟨k, hk, hkl⟩ := exists_isCycle_le_of_closedWalk rfl hne hw
    have hmin : N ≤ k.length := Nat.find_min' hexn ⟨k, hk, rfl⟩
    omega
  rcases c with _ | ⟨u, c⟩
  · simp at hlen; omega
  rcases c with _ | ⟨v, c⟩
  · simp at hlen; omega
  rcases c with _ | ⟨w, c⟩
  · simp at hlen; omega
  rcases c with _ | ⟨x, c⟩
  · simp at hlen; omega
  rcases c with _ | ⟨y, t⟩
  · simp at hlen; omega
  simp only [List.length_cons] at hlen
  obtain ⟨hnd, huv, hvw, hwx, hxy, htail⟩ := hc
  have hndu := (List.nodup_cons.mp hnd).1
  have hndw := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
  have huw : D.nonAdjacentPair u w := by
    refine ⟨fun h => hndu (by simp [h]), ?_, ?_⟩
    · intro h
      exact short (l := w :: x :: y :: (t ++ [u])) ⟨h, hwx, hxy, htail⟩ (by simp)
        (by simp; omega)
    · intro h
      exact short (l := [v, w, u]) ⟨huv, hvw, h, rfl⟩ (by simp) (by simp; omega)
  have huy : D.nonAdjacentPair u y := by
    refine ⟨fun h => hndu (by simp [h]), ?_, ?_⟩
    · intro h
      exact short (l := y :: (t ++ [u])) ⟨h, htail⟩ (by simp) (by simp; omega)
    · intro h
      exact short (l := [v, w, x, y, u]) ⟨huv, hvw, hwx, hxy, h, rfl⟩ (by simp)
        (by simp; omega)
  apply hind u w y huw huy
  refine ⟨fun h => hndw (by simp [h]), ?_, ?_⟩
  · intro h
    exact short (l := v :: w :: y :: (t ++ [u])) ⟨huv, hvw, h, htail⟩ (by simp)
      (by simp; omega)
  · intro h
    exact short (l := [x, y, w]) ⟨hwx, hxy, h, rfl⟩ (by simp) (by simp; omega)

/-- The underlying independence number is at most three. -/
def noIndependentFour (D : Digraph V) : Prop :=
  ∀ x y z t : V,
    D.nonAdjacentPair x y → D.nonAdjacentPair x z → D.nonAdjacentPair x t →
    D.nonAdjacentPair y z → D.nonAdjacentPair y t → ¬ D.nonAdjacentPair z t

/-- The specified vertex family contains no independent triple. -/
def noIndependentThreeOn (D : Digraph V) (P : V → Prop) : Prop :=
  ∀ x y z : V, P x → P y → P z →
    D.nonAdjacentPair x y → D.nonAdjacentPair x z → ¬ D.nonAdjacentPair y z

/-- The out-neighborhood of the specified root contains no independent triple. -/
def noIndependentThreeOut (D : Digraph V) (a : V) : Prop :=
  D.noIndependentThreeOn (D.Adj a)

private theorem no_four_return {D : Digraph V} (hfree : ¬ D.HasCycleAtMost 4)
    {u v w z : V} (huv : D.Adj u v) (hvw : D.Adj v w) (hwz : D.Adj w z) :
    ¬ D.Adj z u := by
  intro hzu
  have hw : D.IsWalk u u [v, w, z, u] := ⟨huv, hvw, hwz, hzu, rfl⟩
  obtain ⟨c, hc, hlen⟩ := exists_isCycle_le_of_closedWalk (n := 4) rfl (by simp) hw
  exact hfree ⟨c, hc, hlen⟩

/-- An induced pentagon has a neutral pair at every cyclic separation two:
the two forbidden directions close walks of lengths three and four. -/
private theorem neutral_skip_on_five {D : Digraph V} {u v c e t : V}
    (hfree : ¬ D.HasCycleAtMost 4) (huv : D.Adj u v) (hvc : D.Adj v c)
    (hce : D.Adj c e) (het : D.Adj e t) (htu : D.Adj t u) :
    D.nonAdjacentPair u c := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  exact ⟨fun h => h3.not_adj_symm huv (h.symm ▸ hvc), no_four_return hfree hce het htu,
    h3.not_triangle huv hvc⟩

private theorem nonAdjacentPair.flip {D : Digraph V} {u v : V} (h : D.nonAdjacentPair u v) :
    D.nonAdjacentPair v u := ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem forced_input_of_common_neutral {D : Digraph V} {P : V → Prop} {x i j : V}
    (hind : D.noIndependentThreeOn P) (hax : P x) (hai : P i) (haj : P j)
    (hxj : D.nonAdjacentPair x j) (hij : D.nonAdjacentPair i j)
    (hxi : x ≠ i) (hno : ¬ D.Adj x i) : D.Adj i x := by
  by_contra h
  exact hind x i j hax hai haj ⟨hxi, hno, h⟩ hxj hij

/-- The packet step used after the pentagon exchange. At a vertex x outside
the five anchors with sole cycle input f₀, the two following anchors are
forced outputs. Only the displayed fragment of the induced pentagon is used. -/
theorem two_outputs_of_single_pentagon_input {D : Digraph V} {a x : V} (f : Fin 5 → V)
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOut a)
    (hax : D.Adj a x) (hf : ∀ i, D.Adj a (f i)) (hsep : ∀ i, x ≠ f i)
    (hsole : ∀ i, i ≠ 0 → ¬ D.Adj (f i) x) (hux : D.Adj (f 0) x)
    (h34 : D.Adj (f 3) (f 4)) (h40 : D.Adj (f 4) (f 0))
    (h13 : D.nonAdjacentPair (f 1) (f 3)) (h24 : D.nonAdjacentPair (f 2) (f 4)) :
    D.Adj x (f 1) ∧ D.Adj x (f 2) := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have hx3 : D.nonAdjacentPair x (f 3) :=
    ⟨hsep 3, fun h => no_four_return hfree hux h h34 h40, hsole 3 (by decide)⟩
  have hx4 : D.nonAdjacentPair x (f 4) :=
    ⟨hsep 4, fun h => h3.not_triangle hux h h40, hsole 4 (by decide)⟩
  constructor
  · by_contra hx
    exact hind x (f 1) (f 3) hax (hf 1) (hf 3)
      ⟨hsep 1, hx, hsole 1 (by decide)⟩ hx3 h13
  · by_contra hx
    exact hind x (f 2) (f 4) hax (hf 2) (hf 4)
      ⟨hsep 2, hx, hsole 2 (by decide)⟩ hx4 h24

/-- Exchange step for the capped cycle-input potential. Write the old
pentagon as u → v → c → e → t → u and replace u by x. If x reaches a *new*
target y not reached by u, then two untouched anchors already reach y.
Consequently this target cannot increase the potential capped at two. -/
theorem two_old_inputs_for_exchange {D : Digraph V} {P : V → Prop} {u c e t x y : V}
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn P)
    (hau : P u) (hac : P c) (hae : P e) (hay : P y)
    (huc : D.nonAdjacentPair u c) (hue : D.nonAdjacentPair u e)
    (hce : D.Adj c e) (het : D.Adj e t) (htx : D.Adj t x)
    (hux : D.Adj u x) (hxy : D.Adj x y) (huy : ¬ D.Adj u y)
    (hxc : ¬ D.Adj x c) (hxe : ¬ D.Adj x e) : D.Adj c y ∧ D.Adj e y := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have huy' : D.nonAdjacentPair u y :=
    ⟨fun h => h3.not_adj_symm hux (h.symm ▸ hxy), huy, h3.not_triangle hux hxy⟩
  have hey : D.Adj e y := by
    by_contra he
    apply hind u e y hau hae hay hue huy'
    exact ⟨fun h => hxe (h.symm ▸ hxy), he, no_four_return hfree het htx hxy⟩
  refine ⟨?_, hey⟩
  by_contra hc
  apply hind u c y hau hac hay huc huy'
  exact ⟨fun h => hxc (h.symm ▸ hxy), hc, h3.not_triangle hce hey⟩

variable [Fintype V]

/-- The number of inputs a target receives from the five displayed vertices,
capped at two. Their order is the cyclic order, starting at the replaced vertex. -/
def cappedFiveInputs (D : Digraph V) [DecidableRel D.Adj] (u v c e t y : V) : ℕ :=
  min 2 ((if D.Adj u y then 1 else 0) + (if D.Adj v y then 1 else 0) +
    (if D.Adj c y then 1 else 0) + (if D.Adj e y then 1 else 0) +
    (if D.Adj t y then 1 else 0))

/-- Replacing u by x in the directed pentagon u,v,c,e,t strictly decreases
the total capped-input potential. The two old arcs t→u→v are replaced by
t→x→v, and u→x is the second old input responsible for the strict drop. -/
theorem pentagon_exchange_decreases_on {D : Digraph V} [DecidableRel D.Adj]
    (S : Finset V) {u v c e t x : V} (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ S))
    (hau : u ∈ S) (hac : c ∈ S) (hae : e ∈ S) (hax : x ∈ S)
    (huv : D.Adj u v) (hvc : D.Adj v c) (hce : D.Adj c e)
    (het : D.Adj e t) (htu : D.Adj t u) (htx : D.Adj t x)
    (hux : D.Adj u x) (hxv : D.Adj x v) :
    (∑ y ∈ S, D.cappedFiveInputs x v c e t y) <
    ∑ y ∈ S, D.cappedFiveInputs u v c e t y := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have huc : D.nonAdjacentPair u c :=
    ⟨fun h => h3.not_adj_symm huv (h.symm ▸ hvc), no_four_return hfree hce het htu,
      h3.not_triangle huv hvc⟩
  have hue : D.nonAdjacentPair u e :=
    ⟨fun h => h3.not_adj_symm htu (h.symm ▸ het), h3.not_triangle het htu,
      no_four_return hfree huv hvc hce⟩
  have hxc : ¬ D.Adj x c := no_four_return hfree hce het htx
  have hxe : ¬ D.Adj x e := h3.not_triangle het htx
  apply Finset.sum_lt_sum
  · intro y hy
    by_cases h₀ : D.Adj u y
    · by_cases h₁ : D.Adj x y
      · simp only [cappedFiveInputs, ite_eq_left h₀, ite_eq_left h₁, le_refl]
      · simp only [cappedFiveInputs, ite_eq_left h₀, ite_eq_right h₁]
        omega
    · by_cases h₁ : D.Adj x y
      · obtain ⟨hcy, hey⟩ := two_old_inputs_for_exchange hfree hind hau hac hae
          hy huc hue hce het htx hux h₁ h₀ hxc hxe
        simp only [cappedFiveInputs, ite_eq_right h₀, ite_eq_left h₁, ite_eq_left hcy, ite_eq_left hey]
        omega
      · simp only [cappedFiveInputs, ite_eq_right h₀, ite_eq_right h₁, le_refl]
  · refine ⟨x, hax, ?_⟩
    have hvx := h3.not_adj_symm hxv
    have hcx := h3.not_triangle hxv hvc
    have hex := no_four_return hfree hxv hvc hce
    simp [cappedFiveInputs, D.loopless, hux, htx, hvx, hcx, hex]

/-- If a nonsender b reaches a sender z in one step, rotate the pentagon
so that z sends to its zeroth vertex. The old third and fourth vertices
must both reach z, giving a strict exchange. In particular this edge
cannot occur for a pentagon of minimum capped potential. -/
theorem nonsender_step_forces_exchange_on {D : Digraph V}
    (S : Finset V) {b z : V} (f : Fin 5 → V) (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThreeOn (· ∈ S)) (hab : b ∈ S) (haz : z ∈ S)
    (hf : ∀ i, f i ∈ S) (h01 : D.Adj (f 0) (f 1)) (h12 : D.Adj (f 1) (f 2))
    (h23 : D.Adj (f 2) (f 3)) (h34 : D.Adj (f 3) (f 4)) (h40 : D.Adj (f 4) (f 0))
    (hns : ∀ i, ¬ D.Adj b (f i)) (hbz : D.Adj b z) (hz0 : D.Adj z (f 0)) :
    D.Adj (f 3) z ∧ D.Adj (f 4) z := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have sepB (i j : Fin 5) (hij : D.Adj (f i) (f j)) : b ≠ f i := by
    intro h
    exact hns j (h.symm ▸ hij)
  have sepZ (i : Fin 5) : z ≠ f i := fun h => hns i (h ▸ hbz)
  have h20 := (neutral_skip_on_five hfree h01 h12 h23 h34 h40).flip
  have h30 := neutral_skip_on_five hfree h34 h40 h01 h12 h23
  have h41 := neutral_skip_on_five hfree h40 h01 h12 h23 h34
  have h31 := (neutral_skip_on_five hfree h12 h23 h34 h40 h01).flip
  have hb0 : D.nonAdjacentPair b (f 0) :=
    ⟨sepB 0 1 h01, hns 0, h3.not_triangle hbz hz0⟩
  have hb1 : D.nonAdjacentPair b (f 1) :=
    ⟨sepB 1 2 h12, hns 1, no_four_return hfree hbz hz0 h01⟩
  have h2b := forced_input_of_common_neutral hind hab (hf 2) (hf 0) hb0 h20 (sepB 2 3 h23) (hns 2)
  have h3b := forced_input_of_common_neutral hind hab (hf 3) (hf 0) hb0 h30 (sepB 3 4 h34) (hns 3)
  have h4b := forced_input_of_common_neutral hind hab (hf 4) (hf 1) hb1 h41 (sepB 4 0 h40) (hns 4)
  have hz1 : D.nonAdjacentPair z (f 1) :=
    ⟨sepZ 1, no_four_return hfree h12 h2b hbz, h3.not_triangle hz0 h01⟩
  have h3z := forced_input_of_common_neutral hind haz (hf 3) (hf 1) hz1 h31 (sepZ 3)
    (h3.not_triangle h3b hbz)
  have h4z := forced_input_of_common_neutral hind haz (hf 4) (hf 1) hz1 h41 (sepZ 4)
    (h3.not_triangle h4b hbz)
  exact ⟨h3z, h4z⟩

variable [DecidableEq V]

/-- Existence of a finite walk (the empty walk is permitted). -/
def walkReaches (D : Digraph V) (u v : V) : Prop := ∃ l, D.IsWalk u v l

/-- Every nonempty finite digraph has a nonempty forward-closed set of
vertices which all reach one another. Minimize the size of a reachability set. -/
theorem exists_terminal_reachable_set [Nonempty V] (D : Digraph V) :
    ∃ T : Finset V, T.Nonempty ∧ (∀ x ∈ T, ∀ y, D.Adj x y → y ∈ T) ∧
      ∀ x ∈ T, ∀ y ∈ T, D.walkReaches x y := by
  classical
  let R (x : V) : Finset V := Finset.univ.filter (D.walkReaches x)
  have hR (x y : V) : y ∈ R x ↔ D.walkReaches x y := by simp [R]
  have htran {x y z : V} (hxy : D.walkReaches x y) (hyz : D.walkReaches y z) :
      D.walkReaches x z := by
    obtain ⟨l, hl⟩ := hxy
    obtain ⟨k, hk⟩ := hyz
    exact ⟨_, hl.append hk⟩
  let w : V := Classical.choice ‹Nonempty V›
  have hex : ∃ n : ℕ, ∃ x, (R x).card = n := ⟨_, w, rfl⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hmin (x : V) : (R u).card ≤ (R x).card := hu.trans_le (Nat.find_min' hex ⟨x, rfl⟩)
  refine ⟨R u, ⟨u, (hR u u).2 ⟨[], rfl⟩⟩, ?_, ?_⟩
  · intro x hx y hxy
    exact (hR u y).2 (htran ((hR u x).1 hx) ⟨[y], hxy, rfl⟩)
  · intro x hx y hy
    have hsub : R x ⊆ R u := fun z hz => (hR u z).2 (htran ((hR u x).1 hx) ((hR x z).1 hz))
    have heq : R x = R u := Finset.eq_of_subset_of_card_le hsub (hmin x)
    exact (hR x y).1 (heq.symm ▸ hy)

/-- A directed five-cycle in a specified vertex set. Distinctness of its
five anchors follows from the absence of closed walks of length at most four. -/
structure PentagonIn (D : Digraph V) (T : Finset V) where
  f : Fin 5 → V
  mem : ∀ i, f i ∈ T
  edge : ∀ i, D.Adj (f i) (f (i + 1))

private theorem five_indices (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

def fiveValues (u v c e t : V) (i : Fin 5) : V :=
  match i.val with
  | 0 => u | 1 => v | 2 => c | 3 => e | _ => t

/-- A terminal set of a sinkless digraph of independence at most two and
girth at least five always contains a pentagon. -/
theorem nonempty_pentagonIn_of_closed {D : Digraph V} {T : Finset V} (hne : T.Nonempty)
    (hclose : ∀ x ∈ T, ∀ y, D.Adj x y → y ∈ T)
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThree)
    (hout : ∀ x, ∃ y, D.Adj x y) : Nonempty (D.PentagonIn T) := by
  classical
  let H := D.induce (· ∈ T)
  obtain ⟨u₀, hu₀⟩ := hne
  letI : Nonempty {u // u ∈ T} := ⟨⟨u₀, hu₀⟩⟩
  have hpos (x : {u // u ∈ T}) : 0 < H.outDegree x := by
    obtain ⟨y, hxy⟩ := hout x.val
    exact Finset.card_pos.mpr ⟨⟨y, hclose _ x.property _ hxy⟩, mem_outNeighbors.mpr hxy⟩
  have hHind : H.noIndependentThree := by
    have lift {x y : {u // u ∈ T}} (h : H.nonAdjacentPair x y) : D.nonAdjacentPair x.val y.val :=
      ⟨fun he => h.1 (Subtype.ext he), h.2⟩
    intro x y z hxy hxz hyz
    exact hind _ _ _ (lift hxy) (lift hxz) (lift hyz)
  obtain ⟨c, hc, _⟩ := exists_isCycle_of_forall_outDegree_pos H hpos
  obtain ⟨l, hl, hle⟩ := hasCycleAtMost_five_of_noIndependentThree hHind ⟨c, hc⟩
  have hlen : l.length = 5 := by
    by_contra h
    exact hfree (hasCycleAtMost_of_induce (P := (· ∈ T)) ⟨l, hl, by omega⟩)
  rcases l with _ | ⟨u, l⟩
  · simp at hlen
  rcases l with _ | ⟨v, l⟩
  · simp at hlen
  rcases l with _ | ⟨c, l⟩
  · simp at hlen
  rcases l with _ | ⟨e, l⟩
  · simp at hlen
  rcases l with _ | ⟨t, l⟩
  · simp at hlen
  rcases l with _ | ⟨b, l⟩
  · refine ⟨⟨fiveValues u.val v.val c.val e.val t.val, ?_, ?_⟩⟩
    · intro i
      rcases five_indices i with rfl | rfl | rfl | rfl | rfl
      exacts [u.property, v.property, c.property, e.property, t.property]
    · intro i
      rcases five_indices i with rfl | rfl | rfl | rfl | rfl
      exacts [hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1]
  · simp at hlen

namespace PentagonIn

variable {D : Digraph V} {T : Finset V}

/-- Cyclic rotation does not change the pentagon. -/
def rotate (F : D.PentagonIn T) (k : Fin 5) : D.PentagonIn T where
  f i := F.f (k + i)
  mem i := F.mem _
  edge i := by simpa only [add_assoc] using F.edge (k + i)

/-- Count the five (uncapped) inputs received by a target. -/
def inputs [DecidableRel D.Adj] (F : D.PentagonIn T) (y : V) : ℕ :=
  (if D.Adj (F.f 0) y then 1 else 0) + (if D.Adj (F.f 1) y then 1 else 0) +
    (if D.Adj (F.f 2) y then 1 else 0) + (if D.Adj (F.f 3) y then 1 else 0) +
    (if D.Adj (F.f 4) y then 1 else 0)

/-- The capped exchange potential, summed on the indicated set. -/
def potential [DecidableRel D.Adj] (F : D.PentagonIn T) (S : Finset V) : ℕ :=
  ∑ y ∈ S, min 2 (F.inputs y)

@[simp] theorem inputs_rotate [DecidableRel D.Adj] (F : D.PentagonIn T) (k : Fin 5) (y : V) :
    (F.rotate k).inputs y = F.inputs y := by
  let e (i : Fin 5) : ℕ := if D.Adj (F.f i) y then 1 else 0
  rcases five_indices k with rfl | rfl | rfl | rfl | rfl
  · rfl
  · change e 1 + e 2 + e 3 + e 4 + e 0 = e 0 + e 1 + e 2 + e 3 + e 4
    omega
  · change e 2 + e 3 + e 4 + e 0 + e 1 = e 0 + e 1 + e 2 + e 3 + e 4
    omega
  · change e 3 + e 4 + e 0 + e 1 + e 2 = e 0 + e 1 + e 2 + e 3 + e 4
    omega
  · change e 4 + e 0 + e 1 + e 2 + e 3 = e 0 + e 1 + e 2 + e 3 + e 4
    omega

@[simp] theorem potential_rotate [DecidableRel D.Adj] (F : D.PentagonIn T) (k : Fin 5)
    (S : Finset V) : (F.rotate k).potential S = F.potential S := by simp [potential]

/-- A minimum is taken among all pentagons in the same terminal set. -/
def minimizes [DecidableRel D.Adj] (F : D.PentagonIn T) : Prop :=
  ∀ K : D.PentagonIn T, F.potential T ≤ K.potential T

private theorem exists_minimizer [DecidableRel D.Adj] (h : Nonempty (D.PentagonIn T)) :
    ∃ F : D.PentagonIn T, F.minimizes := by
  classical
  obtain ⟨G⟩ := h
  have hex : ∃ n : ℕ, ∃ F : D.PentagonIn T, F.potential T = n := ⟨_, G, rfl⟩
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  exact ⟨F, fun K => hF.trans_le (Nat.find_min' hex ⟨K, rfl⟩)⟩

private theorem minimizes_rotate [DecidableRel D.Adj] {F : D.PentagonIn T}
    (h : F.minimizes) (k : Fin 5) : (F.rotate k).minimizes := by
  intro K
  simpa only [potential_rotate] using h K

private theorem no_double_inputs_at_sender [DecidableRel D.Adj] {F : D.PentagonIn T}
    (hmin : F.minimizes) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ T))
    {z : V} (hz : z ∈ T) (hz0 : D.Adj z (F.f 0)) :
    ¬ (D.Adj (F.f 3) z ∧ D.Adj (F.f 4) z) := by
  rintro ⟨h3z, h4z⟩
  let K : D.PentagonIn T := {
    f := fiveValues z (F.f 0) (F.f 1) (F.f 2) (F.f 3)
    mem := by
      intro i
      rcases five_indices i with rfl | rfl | rfl | rfl | rfl
      exacts [hz, F.mem 0, F.mem 1, F.mem 2, F.mem 3]
    edge := by
      intro i
      rcases five_indices i with rfl | rfl | rfl | rfl | rfl
      exacts [hz0, F.edge 0, F.edge 1, F.edge 2, h3z] }
  have less : K.potential T < (F.rotate 4).potential T :=
    pentagon_exchange_decreases_on T hfree hind (F.mem 4) (F.mem 1) (F.mem 2) hz
      (F.edge 4) (F.edge 0) (F.edge 1) (F.edge 2) (F.edge 3) h3z h4z hz0
  rw [potential_rotate] at less
  exact (Nat.not_lt_of_ge (hmin K)) less

/-- A sender has an outgoing arc to some anchor. -/
def sends (F : D.PentagonIn T) (x : V) : Prop := ∃ i, D.Adj x (F.f i)

private theorem sends_of_step [DecidableRel D.Adj] {F : D.PentagonIn T}
    (hmin : F.minimizes) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ T))
    {b z : V} (hb : b ∈ T) (hz : z ∈ T) (hbz : D.Adj b z) (hs : F.sends z) : F.sends b := by
  by_contra hns
  obtain ⟨k, hk⟩ := hs
  let G := F.rotate k
  have h0 : D.Adj z (G.f 0) := by simpa [G, rotate] using hk
  have hnot (i : Fin 5) : ¬ D.Adj b (G.f i) := fun hi => hns ⟨k + i, hi⟩
  have forced := nonsender_step_forces_exchange_on T G.f hfree hind hb hz G.mem
    (G.edge 0) (G.edge 1) (G.edge 2) (G.edge 3) (G.edge 4) hnot hbz h0
  exact no_double_inputs_at_sender (minimizes_rotate hmin k) hfree hind hz h0 forced

private theorem inputs_le_one_of_sends [DecidableRel D.Adj] {F : D.PentagonIn T}
    (hmin : F.minimizes) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ T))
    {x : V} (hx : x ∈ T) (hs : F.sends x) : F.inputs x ≤ 1 := by
  obtain ⟨k, hk⟩ := hs
  let G := F.rotate k
  have h0 : D.Adj x (G.f 0) := by simpa [G, rotate] using hk
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have hnot0 : ¬ D.Adj (G.f 0) x := h3.not_adj_symm h0
  have hnot1 : ¬ D.Adj (G.f 1) x := h3.not_triangle h0 (G.edge 0)
  have hnot2 : ¬ D.Adj (G.f 2) x := no_four_return hfree h0 (G.edge 0) (G.edge 1)
  have hn := no_double_inputs_at_sender (minimizes_rotate hmin k) hfree hind hx h0
  have hu : G.inputs x ≤ 1 := by
    by_cases h3x : D.Adj (G.f 3) x
    · have h4x : ¬ D.Adj (G.f 4) x := fun h => hn ⟨h3x, h⟩
      simp [inputs, hnot0, hnot1, hnot2, h3x, h4x]
    · by_cases h4x : D.Adj (G.f 4) x <;> simp [inputs, hnot0, hnot1, hnot2, h3x, h4x]
  simpa only [G, inputs_rotate] using hu

/-- The numerical input condition implies literal pairwise disjointness of
the five full out-neighborhoods, not merely separate incidences inside T. -/
theorem disjoint_outRows [DecidableRel D.Adj] (F : D.PentagonIn T)
    (hp : ∀ y, F.inputs y ≤ 1) {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (D.outNeighbors (F.f i)) (D.outNeighbors (F.f j)) := by
  rw [Finset.disjoint_left]
  intro y hiy hjy
  have hi := mem_outNeighbors.mp hiy
  have hj := mem_outNeighbors.mp hjy
  have hn := hp y
  rcases five_indices i with rfl | rfl | rfl | rfl | rfl <;>
    rcases five_indices j with rfl | rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | (simp [inputs, hi, hj] at hn <;> omega)

/-- Two neutral anchors shared by the members of the first packet. -/
private theorem neutral_anchors_of_first_row [DecidableRel D.Adj] (F : D.PentagonIn T)
    (hp : ∀ y, F.inputs y ≤ 1) (hfree : ¬ D.HasCycleAtMost 4) {x : V} (h0x : D.Adj (F.f 0) x) :
    D.nonAdjacentPair x (F.f 3) ∧ D.nonAdjacentPair x (F.f 4) := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have hx : x ∈ D.outNeighbors (F.f 0) := mem_outNeighbors.mpr h0x
  have h3x : ¬ D.Adj (F.f 3) x :=
    fun h => Finset.disjoint_left.mp (F.disjoint_outRows hp (i := 0) (j := 3) (by decide)) hx
      (mem_outNeighbors.mpr h)
  have h4x : ¬ D.Adj (F.f 4) x :=
    fun h => Finset.disjoint_left.mp (F.disjoint_outRows hp (i := 0) (j := 4) (by decide)) hx
      (mem_outNeighbors.mpr h)
  exact ⟨⟨fun e => h3.not_triangle (F.edge 3) (F.edge 4) (e ▸ h0x),
      no_four_return hfree (F.edge 3) (F.edge 4) h0x, h3x⟩,
    ⟨fun e => h3.not_adj_symm (F.edge 4) (e ▸ h0x), h3.not_triangle (F.edge 4) h0x, h4x⟩⟩

private theorem comparable_with_common_neutral (hind : D.noIndependentThree)
    {x y z : V} (hne : x ≠ y) (hxz : D.nonAdjacentPair x z) (hyz : D.nonAdjacentPair y z) :
    D.Adj x y ∨ D.Adj y x := by
  by_cases hxy : D.Adj x y
  · exact Or.inl hxy
  right
  by_contra hyx
  exact hind x y z ⟨hne, hxy, hyx⟩ hxz hyz

/-- All members of a packed row are pairwise comparable. With no triangle
this says the row is a transitive tournament. -/
theorem comparable_in_row [DecidableRel D.Adj] (F : D.PentagonIn T) (hp : ∀ y, F.inputs y ≤ 1)
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThree) (i : Fin 5)
    {x y : V} (hx : D.Adj (F.f i) x) (hy : D.Adj (F.f i) y) (hne : x ≠ y) :
    D.Adj x y ∨ D.Adj y x := by
  let G := F.rotate i
  have hpG (v : V) : G.inputs v ≤ 1 := by simpa only [G, inputs_rotate] using hp v
  have hxG : D.Adj (G.f 0) x := by simpa only [G, rotate, add_zero] using hx
  have hyG : D.Adj (G.f 0) y := by simpa only [G, rotate, add_zero] using hy
  exact comparable_with_common_neutral hind hne
    (G.neutral_anchors_of_first_row hpG hfree hxG).1 (G.neutral_anchors_of_first_row hpG hfree hyG).1

/-- Consecutive full packets of a packed pentagon are completely joined
forward. This controls every pair, including the two distinguished anchors. -/
theorem complete_next_row [DecidableRel D.Adj] (F : D.PentagonIn T) (hp : ∀ y, F.inputs y ≤ 1)
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThree) (i : Fin 5)
    {x y : V} (hx : D.Adj (F.f i) x) (hy : D.Adj (F.f (i + 1)) y) : D.Adj x y := by
  let G := F.rotate i
  have hG (v : V) : G.inputs v ≤ 1 := by simpa only [G, inputs_rotate] using hp v
  have h0x : D.Adj (G.f 0) x := by simpa only [G, rotate, add_zero] using hx
  have h1y : D.Adj (G.f 1) y := hy
  have hneq : x ≠ y := by
    intro he
    exact Finset.disjoint_left.mp (G.disjoint_outRows hG (i := 0) (j := 1) (by decide))
      (mem_outNeighbors.mpr h0x) (mem_outNeighbors.mpr (he.symm ▸ h1y))
  by_cases hx1 : x = G.f 1
  · exact hx1.symm ▸ h1y
  have h1x : ¬ D.Adj (G.f 1) x := fun h =>
    Finset.disjoint_left.mp (G.disjoint_outRows hG (i := 0) (j := 1) (by decide))
      (mem_outNeighbors.mpr h0x) (mem_outNeighbors.mpr h)
  have hxto1 := (G.comparable_in_row hG hfree hind 0 h0x (G.edge 0) hx1).resolve_right h1x
  have hx4 := (G.neutral_anchors_of_first_row hG hfree h0x).2
  have hG1 (v : V) : (G.rotate 1).inputs v ≤ 1 := by simpa only [inputs_rotate] using hG v
  have hy4 : D.nonAdjacentPair y (G.f 4) :=
    ((G.rotate 1).neutral_anchors_of_first_row hG1 hfree h1y).1
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  exact (comparable_with_common_neutral hind hneq hx4 hy4).resolve_right (h3.not_triangle hxto1 h1y)


end PentagonIn

/-- **Five-cycle packing.** In every nonempty finite sinkless digraph with
independence number at most two and no cycle of length at most four, there is
a directed five-cycle whose five out-neighborhoods are pairwise disjoint:
every vertex of the entire digraph receives at most one input from its anchors. -/
theorem exists_packed_pentagon [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThree)
    (hout : ∀ x, ∃ y, D.Adj x y) :
    ∃ (T : Finset V) (F : D.PentagonIn T), ∀ y, F.inputs y ≤ 1 := by
  classical
  obtain ⟨T, hT, hclose, hreach⟩ := exists_terminal_reachable_set D
  have hindT : D.noIndependentThreeOn (· ∈ T) := fun x y z _ _ _ => hind x y z
  obtain ⟨F, hmin⟩ := PentagonIn.exists_minimizer (nonempty_pentagonIn_of_closed hT hclose hfree hind hout)
  refine ⟨T, F, ?_⟩
  intro y
  by_cases hy : y ∈ T
  · have back {l : List V} {x : V} (hx : x ∈ T) (hw : D.IsWalk x (F.f 0) l) : F.sends x := by
      induction l generalizing x with
      | nil =>
        change x = F.f 0 at hw
        subst x
        exact ⟨1, F.edge 0⟩
      | cons z l ih =>
        exact PentagonIn.sends_of_step hmin hfree hindT hx (hclose _ hx _ hw.1) hw.1
          (ih (hclose _ hx _ hw.1) hw.2)
    obtain ⟨l, hl⟩ := hreach y hy (F.f 0) (F.mem 0)
    exact PentagonIn.inputs_le_one_of_sends hmin hfree hindT hy (back hy hl)
  · have hno (i : Fin 5) : ¬ D.Adj (F.f i) y := fun hi => hy (hclose _ (F.mem i) _ hi)
    simp [PentagonIn.inputs, hno]

/-- Explicit simple-cycle and disjoint-row formulation of the packing theorem. -/
theorem exists_disjoint_five_cycle [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThree)
    (hout : ∀ x, ∃ y, D.Adj x y) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ i, D.Adj (f i) (f (i + 1))) ∧
      ∀ i j, i ≠ j → Disjoint (D.outNeighbors (f i)) (D.outNeighbors (f j)) := by
  obtain ⟨T, F, hp⟩ := exists_packed_pentagon D hfree hind hout
  refine ⟨F.f, ?_, F.edge, fun _ _ hij => F.disjoint_outRows hp hij⟩
  intro i j he
  by_contra hij
  have hi := mem_outNeighbors.mpr (F.edge i)
  have hj : F.f (i + 1) ∈ D.outNeighbors (F.f j) := by rw [← he]; exact hi
  exact Finset.disjoint_left.mp (F.disjoint_outRows hp hij) hi hj

/-- Restrict packing to any specified induced subdigraph. Rows are returned
as intersections in the original vertex type, so the result can be applied
at more than one layer without transporting vertex weights across subtypes. -/
theorem exists_disjoint_five_cycle_on (D : Digraph V) [DecidableRel D.Adj] (S : Finset V)
    (hne : S.Nonempty) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ S))
    (hout : ∀ x ∈ S, ∃ y ∈ S, D.Adj x y) :
    ∃ f : Fin 5 → V, (∀ i, f i ∈ S) ∧ Function.Injective f ∧
      (∀ i, D.Adj (f i) (f (i + 1))) ∧
      ∀ i j, i ≠ j → Disjoint (D.outNeighbors (f i) ∩ S) (D.outNeighbors (f j) ∩ S) := by
  classical
  let H := D.induce (· ∈ S)
  obtain ⟨u, hu⟩ := hne
  letI : Nonempty {v // v ∈ S} := ⟨⟨u, hu⟩⟩
  have hi : H.noIndependentThree := by
    have lift {x y : {v // v ∈ S}} (h : H.nonAdjacentPair x y) : D.nonAdjacentPair x.val y.val :=
      ⟨fun he => h.1 (Subtype.ext he), h.2⟩
    intro x y z hxy hxz hyz
    exact hind _ _ _ x.property y.property z.property (lift hxy) (lift hxz) (lift hyz)
  have ho (x : {v // v ∈ S}) : ∃ y, H.Adj x y := by
    obtain ⟨y, hy, hxy⟩ := hout x.val x.property
    exact ⟨⟨y, hy⟩, hxy⟩
  have hH : ¬ H.HasCycleAtMost 4 := fun h => hfree (hasCycleAtMost_of_induce h)
  obtain ⟨f, hf, he, hd⟩ := exists_disjoint_five_cycle H hH hi ho
  refine ⟨fun i => (f i).val, fun i => (f i).property, Subtype.val_injective.comp hf, he, ?_⟩
  intro i j hij
  rw [Finset.disjoint_left]
  intro y hyi hyj
  obtain ⟨hiy, hy⟩ := Finset.mem_inter.mp hyi
  let y' : {v // v ∈ S} := ⟨y, hy⟩
  have haiD : D.Adj (f i).val y := mem_outNeighbors.mp hiy
  have hajD : D.Adj (f j).val y := mem_outNeighbors.mp (Finset.mem_inter.mp hyj).1
  have hai : y' ∈ H.outNeighbors (f i) := mem_outNeighbors.mpr haiD
  have haj : y' ∈ H.outNeighbors (f j) := mem_outNeighbors.mpr hajD
  exact Finset.disjoint_left.mp (hd i j hij) hai haj

/-- Vertices at directed distance exactly two from the root. -/
def strictSecondOut (D : Digraph V) [DecidableRel D.Adj] (a : V) : Finset V :=
  ((D.outNeighbors a).biUnion D.outNeighbors) \ insert a (D.outNeighbors a)

@[simp] theorem mem_strictSecondOut {D : Digraph V} [DecidableRel D.Adj] {a z : V} :
    z ∈ D.strictSecondOut a ↔ (∃ u, D.Adj a u ∧ D.Adj u z) ∧ z ≠ a ∧ ¬ D.Adj a z := by
  simp [strictSecondOut, not_or]

/-- Natural multiplicity of a finite set of vertices. Taking every weight to
be one recovers ordinary vertex counts. -/
def mass (w : V → ℕ) (s : Finset V) : ℕ := ∑ v ∈ s, w v

/-- A neighbor's out-neighborhood splits between the first two strict layers
when the root edge does not lie in a digon. -/
theorem outNeighbors_subset_two_layers {D : Digraph V} [DecidableRel D.Adj] {a x : V}
    (hax : D.Adj a x) (hxa : ¬ D.Adj x a) :
    D.outNeighbors x ⊆ D.outNeighbors a ∪ D.strictSecondOut a := by
  intro y hy
  have hxy : D.Adj x y := mem_outNeighbors.mp hy
  by_cases hay : D.Adj a y
  · exact Finset.mem_union_left _ (mem_outNeighbors.mpr hay)
  · have hya : y ≠ a := fun h => hxa (h ▸ hxy)
    exact Finset.mem_union_right _ (mem_strictSecondOut.mpr ⟨⟨x, hax, hxy⟩, hya, hay⟩)

/-- Split a weighted finite set according to membership in a second set. -/
private theorem mass_split (w : V → ℕ) (S T : Finset V) :
    mass w (S \ T) + mass w (S ∩ T) = mass w S := by
  have hd : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr (by
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)
  have he : (S \ T) ∪ (S ∩ T) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  calc
    _ = mass w ((S \ T) ∪ (S ∩ T)) := (Finset.sum_union hd).symm
    _ = _ := congrArg (mass w) he

/-- The internal part of a first-layer row pays for both the root's
deficit and the second-layer weight that this particular row omits. -/
theorem missed_weight_add_deficit_le_internal {D : Digraph V} [DecidableRel D.Adj]
    (w : V → ℕ) {a x : V} {d s : ℕ} (hax : D.Adj a x) (hxa : ¬ D.Adj x a)
    (hmin : d ≤ mass w (D.outNeighbors x)) (hdef : mass w (D.strictSecondOut a) + s ≤ d) :
    mass w (D.strictSecondOut a \ D.outNeighbors x) + s ≤
      mass w (D.outNeighbors x ∩ D.outNeighbors a) := by
  let S := D.outNeighbors a
  let A := D.strictSecondOut a
  let X := D.outNeighbors x
  have hsub : X ⊆ (X ∩ S) ∪ (A ∩ X) := by
    intro y hy
    rcases Finset.mem_union.mp (outNeighbors_subset_two_layers hax hxa hy) with hys | hya
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy,hys⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hya,hy⟩)
  have hdis : Disjoint (X ∩ S) (A ∩ X) := Finset.disjoint_left.mpr (by
    intro y hy hz
    exact (mem_strictSecondOut.mp (Finset.mem_inter.mp hz).1).2.2
      (mem_outNeighbors.mp (Finset.mem_inter.mp hy).2))
  have hw : mass w X ≤ mass w ((X ∩ S) ∪ (A ∩ X)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hs : mass w ((X ∩ S) ∪ (A ∩ X)) = mass w (X ∩ S) + mass w (A ∩ X) :=
    Finset.sum_union hdis
  have hbal := mass_split w A X
  change d ≤ mass w X at hmin
  change mass w A + s ≤ d at hdef
  change mass w (A \ X) + s ≤ mass w (X ∩ S)
  omega

/-- The aggregate missing-input budget for any internally disjoint family
of first-layer rows. The unpacketed remainder is retained explicitly. -/
theorem packed_missing_weight_budget {ι : Type*} [Fintype ι] {D : Digraph V}
    [DecidableRel D.Adj] (w : V → ℕ) {a : V} {d s : ℕ} (f : ι → V)
    (ha : ∀ i, D.Adj a (f i)) (hna : ∀ i, ¬ D.Adj (f i) a)
    (hmin : ∀ i, d ≤ mass w (D.outNeighbors (f i)))
    (hdef : mass w (D.strictSecondOut a) + s ≤ d)
    (hpair : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (f i) ∩ D.outNeighbors a)
      (D.outNeighbors (f j) ∩ D.outNeighbors a)) :
    let packets := Finset.univ.biUnion (fun i => D.outNeighbors (f i) ∩ D.outNeighbors a)
    mass w (D.outNeighbors a \ packets) +
        (∑ i : ι, mass w (D.strictSecondOut a \ D.outNeighbors (f i))) + Fintype.card ι * s ≤
      mass w (D.outNeighbors a) := by
  classical
  let P := fun i => D.outNeighbors (f i) ∩ D.outNeighbors a
  let T := Finset.univ.biUnion P
  let M := fun i => mass w (D.strictSecondOut a \ D.outNeighbors (f i))
  have hrow (i : ι) : M i + s ≤ mass w (P i) :=
    missed_weight_add_deficit_le_internal w (ha i) (hna i) (hmin i) hdef
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) P :=
    fun i _ j _ hij => hpair i j hij
  have hs : (∑ i : ι, mass w (P i)) = mass w T := (Finset.sum_biUnion (f := w) hd).symm
  have hl : (∑ i : ι, M i) + Fintype.card ι * s ≤ mass w T := by
    calc
      _ = ∑ i : ι, (M i + s) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ i : ι, mass w (P i) := Finset.sum_le_sum (fun i _ => hrow i)
      _ = _ := hs
  have hsub : T ⊆ D.outNeighbors a := by
    intro y hy
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_inter.mp hi).2
  have he : D.outNeighbors a ∩ T = T := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h,h⟩⟩
  have hbal := mass_split w (D.outNeighbors a) T
  rw [he] at hbal
  change mass w (D.outNeighbors a \ T) + (∑ i : ι, M i) + Fintype.card ι * s ≤ _
  omega

/-- Number of the specified parents whose row misses a vertex. -/
def missedParentCount {ι : Type*} [Fintype ι] (D : Digraph V) [DecidableRel D.Adj]
    (f : ι → V) (c : V) : ℕ := ∑ i : ι, if D.Adj (f i) c then 0 else 1

/-- Sum missing incidences either by parent or by child, with each child
contributing its full vertex weight once per missed input. -/
theorem sum_missing_by_child {ι : Type*} [Fintype ι] (D : Digraph V) [DecidableRel D.Adj]
    (f : ι → V) (w : V → ℕ) (A : Finset V) :
    (∑ i : ι, mass w (A \ D.outNeighbors (f i))) =
      ∑ c ∈ A, D.missedParentCount f c * w c := by
  classical
  have hi (i : ι) : mass w (A \ D.outNeighbors (f i)) =
      ∑ c ∈ A, if D.Adj (f i) c then 0 else w c := by
    have he : A \ D.outNeighbors (f i) = A.filter (fun c => ¬ D.Adj (f i) c) := by
      ext c
      simp
    simp only [he, mass, Finset.sum_filter, ite_not]
  calc
    _ = ∑ i : ι, ∑ c ∈ A, if D.Adj (f i) c then 0 else w c := by simp only [hi]
    _ = ∑ c ∈ A, ∑ i : ι, if D.Adj (f i) c then 0 else w c := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      unfold missedParentCount
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split <;> simp_all

/-- A missing child contributes at least once, with additional copies for
two and three or more misses. The inequality keeps the three sets separate
so no disjointness that might fail is assumed. -/
theorem three_missing_levels_le {ι : Type*} [Fintype ι] (D : Digraph V) [DecidableRel D.Adj]
    (f : ι → V) (w : V → ℕ) (A : Finset V) :
    mass w (A.filter (fun c => 1 ≤ D.missedParentCount f c)) +
        mass w (A.filter (fun c => 2 ≤ D.missedParentCount f c)) +
        mass w (A.filter (fun c => 3 ≤ D.missedParentCount f c)) ≤
      ∑ i : ι, mass w (A \ D.outNeighbors (f i)) := by
  classical
  rw [sum_missing_by_child]
  simp only [mass, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun c _ => ?_)
  let m := D.missedParentCount f c
  change (if 1 ≤ m then w c else 0) + (if 2 ≤ m then w c else 0) +
    (if 3 ≤ m then w c else 0) ≤ m * w c
  by_cases h3 : 3 ≤ m
  · have h2 : 2 ≤ m := by omega
    have h1 : 1 ≤ m := by omega
    simp only [if_pos h1, if_pos h2, if_pos h3]
    have h := Nat.mul_le_mul_right (w c) h3
    omega
  · have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm with hm | hm | hm <;> simp [hm] <;> omega

/-- A child has zero missing parents exactly when every parent sends to it. -/
theorem missedParentCount_eq_zero_iff {ι : Type*} [Fintype ι] (D : Digraph V)
    [DecidableRel D.Adj] (f : ι → V) (c : V) :
    D.missedParentCount f c = 0 ↔ ∀ i, D.Adj (f i) c := by
  classical
  constructor
  · intro h i
    by_contra hn
    have hh : (if D.Adj (f i) c then 0 else 1) ≤ D.missedParentCount f c :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (if D.Adj (f j) c then 0 else 1))
        (Finset.mem_univ i)
    simp [hn, h] at hh
  · intro h
    simp [missedParentCount, h]

/-- Sharp arbitrary-root common-child budget for any number of internally
disjoint rows. The excess e of the root weight is paid only once; the
unpacketed weight and both higher missing-input levels are retained. -/
theorem packed_common_children_arbitrary_root {D : Digraph V} [DecidableRel D.Adj] (w : V → ℕ)
    {a : V} {d s e k : ℕ} (f : Fin (k + 1) → V) (ha : ∀ i, D.Adj a (f i))
    (hna : ∀ i, ¬ D.Adj (f i) a) (hmin : ∀ i, d ≤ mass w (D.outNeighbors (f i)))
    (hroot : mass w (D.outNeighbors a) = d + e) (hdef : mass w (D.strictSecondOut a) + s = d)
    (hpair : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (f i) ∩ D.outNeighbors a)
      (D.outNeighbors (f j) ∩ D.outNeighbors a)) :
    let A := D.strictSecondOut a
    let P := Finset.univ.biUnion (fun i => D.outNeighbors (f i) ∩ D.outNeighbors a)
    let U := A.filter (fun c => D.missedParentCount f c = 0)
    mass w (D.outNeighbors a \ P) + k * s +
        mass w (A.filter (fun c => 2 ≤ D.missedParentCount f c)) +
        mass w (A.filter (fun c => 3 ≤ D.missedParentCount f c)) ≤ mass w U + e := by
  classical
  let S := D.outNeighbors a
  let A := D.strictSecondOut a
  let P := Finset.univ.biUnion (fun i => D.outNeighbors (f i) ∩ S)
  let U := A.filter (fun c => D.missedParentCount f c = 0)
  let L := fun k => A.filter (fun c => k ≤ D.missedParentCount f c)
  let b := ∑ i : Fin (k + 1), mass w (A \ D.outNeighbors (f i))
  have hbudget := packed_missing_weight_budget w f ha hna hmin hdef.le hpair
  change mass w (S \ P) + b + Fintype.card (Fin (k + 1)) * s ≤ mass w S at hbudget
  rw [Fintype.card_fin, Nat.add_mul, Nat.one_mul] at hbudget
  have hlevels : mass w (L 1) + mass w (L 2) + mass w (L 3) ≤ b :=
    three_missing_levels_le D f w A
  have he : A \ U = L 1 := by
    ext c
    simp only [U, L, Finset.mem_sdiff, Finset.mem_filter]
    by_cases ha' : c ∈ A <;> simp [ha'] <;> omega
  have hi : A ∩ U = U := by
    ext c
    simp [U]
  have hsplit := mass_split w A U
  rw [he, hi] at hsplit
  change mass w S = d + e at hroot
  change mass w A + s = d at hdef
  change mass w (S \ P) + k * s + mass w (L 2) + mass w (L 3) ≤ mass w U + e
  omega

/-- The independent two-step chord of an induced pentagon, at any rotation. -/
theorem PentagonIn.neutral_gap {D : Digraph V} {T : Finset V}
    (F : D.PentagonIn T) (hfree : ¬ D.HasCycleAtMost 4) (k : Fin 5) :
    D.nonAdjacentPair (F.f k) (F.f (k + 2)) := by
  let G := F.rotate k
  have h := neutral_skip_on_five hfree (G.edge 0) (G.edge 1) (G.edge 2) (G.edge 3) (G.edge 4)
  simpa only [G, PentagonIn.rotate, add_zero, show (1 : Fin 5) + 1 = 2 by decide] using h

private theorem pentagon_output_pattern :
    ∀ b : Fin 5 → Bool, (∃ k, b k = true ∧ b (k + 1) = true) ∨
      (∃ k, b k = false ∧ b (k + 2) = false) := by decide

private theorem pentagon_rotation_ne {i j : Fin 5} (h : j ≠ 0) : i ≠ i + j := by
  intro he
  apply h
  apply add_left_cancel (a := i)
  simpa only [add_zero] using he.symm

/-- Within a packed first layer, every vertex can access two consecutive
anchors in at most one step each. The vertex itself may be one anchor. -/
theorem accesses_consecutive_anchors {D : Digraph V} [DecidableRel D.Adj] {a : V}
    (F : D.PentagonIn (D.outNeighbors a)) (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThreeOut a)
    (hrows : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ D.outNeighbors a)
      (D.outNeighbors (F.f j) ∩ D.outNeighbors a)) {x : V} (hax : D.Adj a x) :
    ∃ i, (x = F.f i ∨ D.Adj x (F.f i)) ∧
      (x = F.f (i + 1) ∨ D.Adj x (F.f (i + 1))) := by
  classical
  by_cases ha' : ∃ i, x = F.f i
  · obtain ⟨i, hi⟩ := ha'
    exact ⟨i, Or.inl hi, Or.inr (hi.symm ▸ F.edge i)⟩
  have hsep (i : Fin 5) : x ≠ F.f i := fun h => ha' ⟨i,h⟩
  by_cases hip : ∃ i, D.Adj (F.f i) x
  · obtain ⟨i, hi⟩ := hip
    let G := F.rotate i
    have h0 : D.Adj (G.f 0) x := by simpa only [G, PentagonIn.rotate, add_zero] using hi
    have hsole (j : Fin 5) (hj : j ≠ 0) : ¬ D.Adj (G.f j) x := by
      intro h
      exact Finset.disjoint_left.mp (hrows i (i+j) (pentagon_rotation_ne hj))
        (Finset.mem_inter.mpr ⟨mem_outNeighbors.mpr hi, mem_outNeighbors.mpr hax⟩)
        (Finset.mem_inter.mpr ⟨mem_outNeighbors.mpr h, mem_outNeighbors.mpr hax⟩)
    have h := two_outputs_of_single_pentagon_input G.f hfree hind hax
      (fun k => mem_outNeighbors.mp (G.mem k)) (fun k => hsep _) hsole h0
      (G.edge 3) (G.edge 4) (G.neutral_gap hfree 1) (G.neutral_gap hfree 2)
    refine ⟨i+1, Or.inr h.1, Or.inr ?_⟩
    simpa only [G, PentagonIn.rotate, add_assoc, show (1 : Fin 5) + 1 = 2 by decide] using h.2
  · let b := fun i => decide (D.Adj x (F.f i))
    rcases pentagon_output_pattern b with ⟨i, hi, hj⟩ | ⟨k, hk, hl⟩
    · exact ⟨i, Or.inr (by simpa [b] using hi), Or.inr (by simpa [b] using hj)⟩
    · have hn (j : Fin 5) (h : b j = false) : D.nonAdjacentPair x (F.f j) :=
        ⟨hsep j, by simpa [b] using h, fun he => hip ⟨j,he⟩⟩
      exact False.elim (hind x (F.f k) (F.f (k+2)) hax (mem_outNeighbors.mp (F.mem k))
        (mem_outNeighbors.mp (F.mem _)) (hn k hk) (hn _ hl) (F.neutral_gap hfree k))

/-- A positive walk of one or two arcs, with no direct adjacency assumption. -/
def reachesInTwo (D : Digraph V) (x y : V) : Prop :=
  D.Adj x y ∨ ∃ z, D.Adj x z ∧ D.Adj z y

/-- If the missed inputs of y contain no consecutive pair, every first-layer
vertex reaches y in one or two forward arcs. -/
theorem first_layer_reaches_no_consecutive_miss {D : Digraph V} [DecidableRel D.Adj] {a : V}
    (F : D.PentagonIn (D.outNeighbors a)) (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThreeOut a)
    (hrows : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ D.outNeighbors a)
      (D.outNeighbors (F.f j) ∩ D.outNeighbors a)) {x y : V} (hx : D.Adj a x)
    (hy : ∀ i, D.Adj (F.f i) y ∨ D.Adj (F.f (i+1)) y) : D.reachesInTwo x y := by
  obtain ⟨i, hxi, hxj⟩ := accesses_consecutive_anchors F hfree hind hrows hx
  have step {z : V} (hxz : x = z ∨ D.Adj x z) (hzy : D.Adj z y) : D.reachesInTwo x y := by
    rcases hxz with he | hadj
    · exact Or.inl (he.symm ▸ hzy)
    · exact Or.inr ⟨z, hadj, hzy⟩
  rcases hy i with hi | hj
  · exact step hxi hi
  · exact step hxj hj

/-- Points nonadjacent to every one of the five anchors. This set is not
assumed disjoint from the strict second layer. -/
def PentagonIn.neutralSet {D : Digraph V} {T : Finset V} [DecidableRel D.Adj]
    (F : D.PentagonIn T) : Finset V :=
  Finset.univ.filter (fun x => ∀ i, x ≠ F.f i ∧ ¬ D.Adj x (F.f i) ∧ ¬ D.Adj (F.f i) x)

@[simp] theorem PentagonIn.mem_neutralSet {D : Digraph V} {T : Finset V} [DecidableRel D.Adj]
    (F : D.PentagonIn T) {x : V} :
    x ∈ F.neutralSet ↔ ∀ i, D.nonAdjacentPair x (F.f i) := by
  simp [neutralSet, nonAdjacentPair]

private theorem comparable_with_neutral_pair {D : Digraph V} (hind : D.noIndependentFour)
    {x y c e : V} (hxy : x ≠ y) (hxc : D.nonAdjacentPair x c)
    (hxe : D.nonAdjacentPair x e) (hyc : D.nonAdjacentPair y c) (hye : D.nonAdjacentPair y e)
    (hce : D.nonAdjacentPair c e) : D.Adj x y ∨ D.Adj y x := by
  by_cases h : D.Adj x y
  · exact Or.inl h
  right
  by_contra h'
  exact hind x y c e ⟨hxy,h,h'⟩ hxc hxe hyc hye hce

/-- The all-neutral set is a clique under the global independence-three
hypothesis; the absence of triangles makes its orientation transitive. -/
theorem PentagonIn.neutralSet_comparable {D : Digraph V} {T : Finset V} [DecidableRel D.Adj]
    (F : D.PentagonIn T) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentFour)
    {x y : V} (hx : x ∈ F.neutralSet) (hy : y ∈ F.neutralSet) (hne : x ≠ y) :
    D.Adj x y ∨ D.Adj y x :=
  comparable_with_neutral_pair hind hne ((F.mem_neutralSet.mp hx) 0)
    ((F.mem_neutralSet.mp hx) 2) ((F.mem_neutralSet.mp hy) 0)
    ((F.mem_neutralSet.mp hy) 2) (F.neutral_gap hfree 0)

private theorem no_reach_two_then_one {D : Digraph V} (h3 : D.Is3Free) {x y : V}
    (h : D.reachesInTwo x y) (hyx : D.Adj y x) : False := by
  rcases h with h | ⟨z, hxz, hzy⟩
  · exact h3.not_adj_symm h hyx
  · exact h3.not_triangle hxz hzy hyx

private theorem no_reach_two_then_two {D : Digraph V} (hfree : ¬ D.HasCycleAtMost 4)
    {x y z : V} (h : D.reachesInTwo x y) (hyz : D.Adj y z) (hzx : D.Adj z x) : False := by
  rcases h with h | ⟨u,hxu,huy⟩
  · exact (show D.Is3Free from fun hc => hfree (hc.mono (by decide))).not_triangle h hyz hzx
  · exact no_four_return hfree hxu huy hyz hzx

/-- Outside the first two layers every vertex either sends to an anchor or
is neutral to the entire pentagon. -/
theorem exterior_sends_to_anchor {D : Digraph V} [DecidableRel D.Adj] {a t : V}
    (F : D.PentagonIn (D.outNeighbors a)) (hfree : ¬ D.HasCycleAtMost 4)
    (hs : t ∉ D.outNeighbors a) (ha : t ∉ D.strictSecondOut a) (hc : t ∉ F.neutralSet) :
    ∃ i, D.Adj t (F.f i) := by
  by_contra h
  apply hc
  apply F.mem_neutralSet.mpr
  intro i
  have h3 : D.Is3Free := fun hp => hfree (hp.mono (by decide))
  have hfi := mem_outNeighbors.mp (F.mem i)
  refine ⟨fun he => hs (he.symm ▸ F.mem i), fun he => h ⟨i,he⟩, ?_⟩
  intro ht
  rcases Finset.mem_union.mp
      (outNeighbors_subset_two_layers hfi (h3.not_adj_symm hfi) (mem_outNeighbors.mpr ht)) with ht|ht
  · exact hs ht
  · exact ha ht

/-- No row of a vertex with no consecutive missed inputs can leave the
union of the strict second layer and the all-neutral clique. -/
theorem good_row_confined {D : Digraph V} [DecidableRel D.Adj] {a y : V}
    (F : D.PentagonIn (D.outNeighbors a)) (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThreeOut a)
    (hrows : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ D.outNeighbors a)
      (D.outNeighbors (F.f j) ∩ D.outNeighbors a))
    (hy : ∀ i, D.Adj (F.f i) y ∨ D.Adj (F.f (i+1)) y) :
    D.outNeighbors y ⊆ D.strictSecondOut a ∪ F.neutralSet := by
  intro t ht
  have hyt := mem_outNeighbors.mp ht
  have h3 : D.Is3Free := fun hp => hfree (hp.mono (by decide))
  by_contra hn
  have hA : t ∉ D.strictSecondOut a := fun h => hn (Finset.mem_union_left _ h)
  have hC : t ∉ F.neutralSet := fun h => hn (Finset.mem_union_right _ h)
  have hS : t ∉ D.outNeighbors a := fun hs =>
    no_reach_two_then_one h3 (first_layer_reaches_no_consecutive_miss F hfree hind hrows
      (mem_outNeighbors.mp hs) hy) hyt
  obtain ⟨i, hit⟩ := exterior_sends_to_anchor F hfree hS hA hC
  exact no_reach_two_then_two hfree
    (first_layer_reaches_no_consecutive_miss F hfree hind hrows (mem_outNeighbors.mp (F.mem i)) hy)
    hyt hit

/-- Every two-step target starting at a common child also remains in the
same actual union. This is the source of a safe neutral point. -/
theorem common_child_rows_confined {D : Digraph V} [DecidableRel D.Adj] {a y z : V}
    (F : D.PentagonIn (D.outNeighbors a)) (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThreeOut a)
    (hrows : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ D.outNeighbors a)
      (D.outNeighbors (F.f j) ∩ D.outNeighbors a)) (hy : ∀ i, D.Adj (F.f i) y) (hyz : D.Adj y z) :
    D.outNeighbors z ⊆ D.strictSecondOut a ∪ F.neutralSet := by
  intro t ht
  have hzt := mem_outNeighbors.mp ht
  by_contra hn
  have hA : t ∉ D.strictSecondOut a := fun h => hn (Finset.mem_union_left _ h)
  have hC : t ∉ F.neutralSet := fun h => hn (Finset.mem_union_right _ h)
  have hS : t ∉ D.outNeighbors a := fun hs =>
    no_reach_two_then_two hfree (first_layer_reaches_no_consecutive_miss F hfree hind hrows
      (mem_outNeighbors.mp hs) (fun i => Or.inl (hy i))) hyz hzt
  obtain ⟨i, hit⟩ := exterior_sends_to_anchor F hfree hS hA hC
  exact no_four_return hfree (hy i) hyz hzt hit

/-- A weight difference strictly in favor of R gives an actual point of
R outside A, even when zero vertex weights are allowed. -/
private theorem exists_outside_of_mass_lt (w : V → ℕ) {A R : Finset V}
    (h : mass w A < mass w R) : ∃ x ∈ R, x ∉ A := by
  by_contra hn
  have hsub : R ⊆ A := by
    intro x hx
    by_contra hxa
    exact hn ⟨x,hx,hxa⟩
  have hh : mass w R ≤ mass w A :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  omega

/-- The child can be chosen outside the strict second layer, not merely in
the neutral set that may overlap it. Its entire row stays in the union. -/
theorem common_child_has_safe_target {D : Digraph V} [DecidableRel D.Adj] {a y : V}
    (F : D.PentagonIn (D.outNeighbors a)) (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThreeOut a)
    (hrows : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ D.outNeighbors a)
      (D.outNeighbors (F.f j) ∩ D.outNeighbors a)) (hy : ∀ i, D.Adj (F.f i) y)
    (w : V → ℕ) {d : ℕ} (hmin : d ≤ mass w (D.outNeighbors y))
    (hA : mass w (D.strictSecondOut a) < d) :
    ∃ k ∈ F.neutralSet, D.Adj y k ∧ k ∉ D.strictSecondOut a ∧
      D.outNeighbors k ⊆ D.strictSecondOut a ∪ F.neutralSet := by
  obtain ⟨k,hk,hka⟩ := exists_outside_of_mass_lt w (lt_of_lt_of_le hA hmin)
  have hC := Finset.mem_union.mp (good_row_confined F hfree hind hrows (fun i => Or.inl (hy i)) hk)
  exact ⟨k, hC.resolve_left hka, mem_outNeighbors.mp hk, hka,
    common_child_rows_confined F hfree hind hrows hy (mem_outNeighbors.mp hk)⟩

private theorem clique_trans_of_three_free {D : Digraph V} (h3 : D.Is3Free) {x y z : V}
    (hxy : D.Adj x y) (hyz : D.Adj y z)
    (hcmp : x ≠ z → D.Adj x z ∨ D.Adj z x) : D.Adj x z := by
  have hxz : x ≠ z := fun h => h3.not_adj_symm hxy (h.symm ▸ hyz)
  exact (hcmp hxz).resolve_right (h3.not_triangle hxy hyz)

/-- Every nonempty finite clique in a triangle-free digraph has a last
point in its arc order. No connectedness assumption is made. -/
theorem exists_last_in_clique {D : Digraph V} (h3 : D.Is3Free) (C : Finset V)
    (hne : C.Nonempty)
    (hcmp : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D.Adj x y ∨ D.Adj y x) :
    ∃ z ∈ C, ∀ x ∈ C, x = z ∨ D.Adj x z := by
  classical
  induction C using Finset.induction_on with
  | empty => simp at hne
  | @insert a S ha ih =>
    by_cases hs : S.Nonempty
    · have hsmall : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.Adj x y ∨ D.Adj y x :=
        fun x hx y hy => hcmp x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      obtain ⟨z,hz,hmax⟩ := ih hs hsmall
      have hza : a ≠ z := fun he => ha (he.symm ▸ hz)
      rcases hcmp a (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz) hza with haz | hza'
      · refine ⟨z, Finset.mem_insert_of_mem hz, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with he | hx'
        · exact Or.inr (he.symm ▸ haz)
        · exact hmax x hx'
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with he | hx'
        · exact Or.inl he
        · rcases hmax x hx' with he | hxz
          · exact Or.inr (he.symm ▸ hza')
          · exact Or.inr (clique_trans_of_three_free h3 hxz hza'
              (hcmp x (Finset.mem_insert_of_mem hx') a (Finset.mem_insert_self _ _)))
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      exact ⟨a, by simp, by simp⟩

/-- Choose the last safe neutral point p and the actual last neutral
point z. They are different and p sends to z: terminality and the strict
weight deficit prevent the last point from being safe. -/
theorem exists_last_safe_before_last {D : Digraph V} [DecidableRel D.Adj] (C A : Finset V)
    (h3 : D.Is3Free) (hcmp : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D.Adj x y ∨ D.Adj y x)
    (hsafe : ∃ x ∈ C, D.outNeighbors x ⊆ A ∪ C) (w : V → ℕ) {d : ℕ}
    (hmin : ∀ x, d ≤ mass w (D.outNeighbors x)) (hA : mass w A < d) :
    ∃ p ∈ C, (D.outNeighbors p ⊆ A ∪ C) ∧
      (∀ k ∈ C, D.outNeighbors k ⊆ A ∪ C → k = p ∨ D.Adj k p) ∧
      ∃ z ∈ C, (∀ k ∈ C, k = z ∨ D.Adj k z) ∧ D.Adj p z ∧ ¬ D.outNeighbors z ⊆ A ∪ C := by
  classical
  let S := C.filter (fun x => D.outNeighbors x ⊆ A ∪ C)
  obtain ⟨x,hxc,hxs⟩ := hsafe
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxc,hxs⟩
  have hcmpS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D.Adj i j ∨ D.Adj j i :=
    fun i hi j hj => hcmp i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
  obtain ⟨p,hp,hpl⟩ := exists_last_in_clique h3 S ⟨x,hxS⟩ hcmpS
  obtain ⟨z,hz,hzl⟩ := exists_last_in_clique h3 C ⟨x,hxc⟩ hcmp
  have hpC := (Finset.mem_filter.mp hp).1
  have hps := (Finset.mem_filter.mp hp).2
  have hzns : ¬ D.outNeighbors z ⊆ A ∪ C := by
    intro hzsafe
    obtain ⟨v,hv,hvA⟩ := exists_outside_of_mass_lt w (lt_of_lt_of_le hA (hmin z))
    have hvC := (Finset.mem_union.mp (hzsafe hv)).resolve_left hvA
    have hzv := mem_outNeighbors.mp hv
    rcases hzl v hvC with he | hvz
    · exact D.loopless z (he ▸ hzv)
    · exact h3.not_adj_symm hzv hvz
  have hpz := (hzl p hpC).resolve_left (fun he => hzns (he ▸ hps))
  exact ⟨p,hpC,hps, fun k hk hs => hpl k (Finset.mem_filter.mpr ⟨hk,hs⟩),
    z,hz,hzl,hpz,hzns⟩

/-- A safe neutral point and a good vertex cannot both send to a point
whose next step exits the union. The proof uses the same safe point,
without requiring any extra common child or disjointness of the two sets. -/
theorem common_target_of_safe_and_good_is_safe {D : Digraph V} [DecidableRel D.Adj] {a p y k : V}
    (F : D.PentagonIn (D.outNeighbors a)) (hfree : ¬ D.HasCycleAtMost 4)
    (hlocal : D.noIndependentThreeOut a) (hglobal : D.noIndependentFour)
    (hrows : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ D.outNeighbors a)
      (D.outNeighbors (F.f j) ∩ D.outNeighbors a)) (hp : p ∈ F.neutralSet)
    (hsafe : D.outNeighbors p ⊆ D.strictSecondOut a ∪ F.neutralSet)
    (hpk : D.Adj p k) (hyk : D.Adj y k)
    (hy : ∀ i, D.Adj (F.f i) y ∨ D.Adj (F.f (i+1)) y) :
    D.outNeighbors k ⊆ D.strictSecondOut a ∪ F.neutralSet := by
  classical
  intro r hr
  have hkr := mem_outNeighbors.mp hr
  by_contra hout
  have hA : r ∉ D.strictSecondOut a := fun h => hout (Finset.mem_union_left _ h)
  have hC : r ∉ F.neutralSet := fun h => hout (Finset.mem_union_right _ h)
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have hS : r ∉ D.outNeighbors a := fun hs =>
    no_reach_two_then_two hfree (first_layer_reaches_no_consecutive_miss F hfree hlocal hrows
      (mem_outNeighbors.mp hs) hy) hyk hkr
  have hnone (i : Fin 5) : ¬ D.Adj (F.f i) r := by
    intro h
    have hfi := mem_outNeighbors.mp (F.mem i)
    exact (Finset.mem_union.mp (outNeighbors_subset_two_layers hfi (h3.not_adj_symm hfi)
      (mem_outNeighbors.mpr h))).elim hS hA
  let b := fun i => decide (D.Adj r (F.f i))
  rcases pentagon_output_pattern b with ⟨i, hi, hj⟩ | ⟨i, hi, hj⟩
  · have hri : D.Adj r (F.f i) := by simpa [b] using hi
    have hrj : D.Adj r (F.f (i+1)) := by simpa [b] using hj
    rcases hy i with he | he
    · exact no_four_return hfree hyk hkr hri he
    · exact no_four_return hfree hyk hkr hrj he
  · have hn (j : Fin 5) (hh : b j = false) : D.nonAdjacentPair r (F.f j) :=
      ⟨fun he => hS (he.symm ▸ F.mem j), by simpa [b] using hh, hnone j⟩
    have hrp : r ≠ p := fun he => hC (he.symm ▸ hp)
    have hcmp := comparable_with_neutral_pair hglobal hrp
      (hn i hi) (hn (i+2) hj) ((F.mem_neutralSet.mp hp) i) ((F.mem_neutralSet.mp hp) (i+2))
      (F.neutral_gap hfree i)
    rcases hcmp with hrp | hpr
    · exact h3.not_triangle hpk hkr hrp
    · exact hout (hsafe (mem_outNeighbors.mpr hpr))

/-- Every good output in the neutral clique lies at or before its last safe
point. This turns the maximality choice into an unconditional row restriction. -/
theorem good_neutral_target_in_prefix {D : Digraph V} [DecidableRel D.Adj] {a p y k : V}
    (F : D.PentagonIn (D.outNeighbors a)) (hfree : ¬ D.HasCycleAtMost 4)
    (hlocal : D.noIndependentThreeOut a) (hglobal : D.noIndependentFour)
    (hrows : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ D.outNeighbors a)
      (D.outNeighbors (F.f j) ∩ D.outNeighbors a)) (hp : p ∈ F.neutralSet)
    (hsafe : D.outNeighbors p ⊆ D.strictSecondOut a ∪ F.neutralSet)
    (hlast : ∀ u ∈ F.neutralSet, D.outNeighbors u ⊆ D.strictSecondOut a ∪ F.neutralSet →
      u = p ∨ D.Adj u p) (hk : k ∈ F.neutralSet) (hyk : D.Adj y k)
    (hy : ∀ i, D.Adj (F.f i) y ∨ D.Adj (F.f (i+1)) y) : k = p ∨ D.Adj k p := by
  by_cases he : k = p
  · exact Or.inl he
  rcases F.neutralSet_comparable hfree hglobal hk hp he with hkp | hpk
  · exact Or.inr hkp
  · exact hlast k hk (common_target_of_safe_and_good_is_safe F hfree hlocal hglobal hrows
      hp hsafe hpk hyk hy)

/-- Every good vertex reaches every point strictly after the last safe point
by an actual two-arc path through a neutral point. -/
theorem good_reaches_suffix {D : Digraph V} [DecidableRel D.Adj] {a p y q : V}
    (F : D.PentagonIn (D.outNeighbors a)) (hfree : ¬ D.HasCycleAtMost 4)
    (hlocal : D.noIndependentThreeOut a) (hglobal : D.noIndependentFour)
    (hrows : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ D.outNeighbors a)
      (D.outNeighbors (F.f j) ∩ D.outNeighbors a)) (hp : p ∈ F.neutralSet)
    (hsafe : D.outNeighbors p ⊆ D.strictSecondOut a ∪ F.neutralSet)
    (hlast : ∀ u ∈ F.neutralSet, D.outNeighbors u ⊆ D.strictSecondOut a ∪ F.neutralSet →
      u = p ∨ D.Adj u p) (hq : q ∈ F.neutralSet) (hpq : D.Adj p q)
    (hy : ∀ i, D.Adj (F.f i) y ∨ D.Adj (F.f (i+1)) y) (w : V → ℕ) {d : ℕ}
    (hmin : d ≤ mass w (D.outNeighbors y)) (hA : mass w (D.strictSecondOut a) < d) :
    ∃ k ∈ F.neutralSet, D.Adj y k ∧ D.Adj k q := by
  obtain ⟨k,hky,hka⟩ := exists_outside_of_mass_lt w (lt_of_lt_of_le hA hmin)
  have hk := (Finset.mem_union.mp (good_row_confined F hfree hlocal hrows hy hky)).resolve_left hka
  have hyk := mem_outNeighbors.mp hky
  refine ⟨k, hk, hyk, ?_⟩
  rcases good_neutral_target_in_prefix F hfree hlocal hglobal hrows hp hsafe hlast hk hyk hy with he | hkp
  · exact he.symm ▸ hpq
  · have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
    exact clique_trans_of_three_free h3 hkp hpq (F.neutralSet_comparable hfree hglobal hk hq)

/-- An arc between different pentagon packets must go to the next packet:
any longer jump closes through at most three complete successive links. -/
theorem PentagonIn.packet_arc_indices {D : Digraph V} {T : Finset V} [DecidableRel D.Adj]
    (F : D.PentagonIn T) (hp : ∀ v, F.inputs v ≤ 1) (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThree) {i j : Fin 5} {x y : V}
    (hi : D.Adj (F.f i) x) (hj : D.Adj (F.f j) y) (hxy : D.Adj x y) :
    j = i ∨ j = i+1 := by
  let k := j-i
  have hkj : i+k = j := (show ∀ a b : Fin 5, a + (b-a) = b by decide) i j
  let G := F.rotate i
  have hG (v : V) : G.inputs v ≤ 1 := by simpa only [G, inputs_rotate] using hp v
  have hx : D.Adj (G.f 0) x := by simpa only [G, rotate, add_zero] using hi
  have hy : D.Adj (G.f k) y := by simpa only [G, rotate, hkj] using hj
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  rcases five_indices k with hk | hk | hk | hk | hk
  · exact Or.inl (by simpa [hk] using hkj.symm)
  · exact Or.inr (by simpa [hk] using hkj.symm)
  · have hy2 : D.Adj (G.f 2) y := hk ▸ hy
    have hy4 : D.Adj y (G.f 4) := G.complete_next_row hG hfree hind 2 hy2 (G.edge 3)
    exact False.elim (no_four_return hfree hxy hy4 (G.edge 4) hx)
  · have hy3 : D.Adj (G.f 3) y := hk ▸ hy
    have hy0 : D.Adj y (G.f 0) := G.complete_next_row hG hfree hind 3 hy3 (G.edge 4)
    exact False.elim (h3.not_triangle hxy hy0 hx)
  · have hy4 : D.Adj (G.f 4) y := hk ▸ hy
    exact False.elim (h3.not_adj_symm hxy (G.complete_next_row hG hfree hind 4 hy4 hx))

/-- Any two packeted parents of a packeted target are comparable: their
two indices both belong to the target packet and its predecessor. -/
theorem PentagonIn.comparable_packeted_parents {D : Digraph V} {T : Finset V} [DecidableRel D.Adj]
    (F : D.PentagonIn T) (hp : ∀ v, F.inputs v ≤ 1) (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThree) {x y z : V} {i j k : Fin 5}
    (hx : D.Adj (F.f i) x) (hy : D.Adj (F.f j) y) (hz : D.Adj (F.f k) z)
    (hxz : D.Adj x z) (hyz : D.Adj y z) (hne : x ≠ y) : D.Adj x y ∨ D.Adj y x := by
  have hki := F.packet_arc_indices hp hfree hind hx hz hxz
  have hkj := F.packet_arc_indices hp hfree hind hy hz hyz
  have arr : ∀ i j k : Fin 5, (k = i ∨ k = i+1) → (k = j ∨ k = j+1) →
      i = j ∨ j = i+1 ∨ i = j+1 := by decide
  rcases arr i j k hki hkj with he | he | he
  · exact F.comparable_in_row hp hfree hind i hx (he.symm ▸ hy) hne
  · exact Or.inl (F.complete_next_row hp hfree hind i hx (he ▸ hy))
  · exact Or.inr (F.complete_next_row hp hfree hind j hy (he ▸ hx))

private theorem cap_from_unique_flags :
    ∀ b : Fin 5 → Bool, (∀ i j, b i = true → b j = true → i = j) →
      (if b 0 = true then 1 else 0) + (if b 1 = true then 1 else 0) +
      (if b 2 = true then 1 else 0) + (if b 3 = true then 1 else 0) +
      (if b 4 = true then 1 else 0) ≤ 1 := by decide

/-- Transfer the packet-parent statement to the first-layer induced graph.
No restriction is imposed on the independence number outside that layer. -/
theorem comparable_packeted_parents_on {D : Digraph V} [DecidableRel D.Adj] {S : Finset V}
    (F : D.PentagonIn S) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ S))
    (hd : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ S) (D.outNeighbors (F.f j) ∩ S))
    {x y z : V} (hxs : x ∈ S) (hys : y ∈ S) (hzs : z ∈ S) {i j k : Fin 5}
    (hx : D.Adj (F.f i) x) (hy : D.Adj (F.f j) y) (hz : D.Adj (F.f k) z)
    (hxz : D.Adj x z) (hyz : D.Adj y z) (hne : x ≠ y) : D.Adj x y ∨ D.Adj y x := by
  classical
  let W := {v // v ∈ S}
  let H := D.induce (· ∈ S)
  let G : H.PentagonIn Finset.univ :=
    ⟨fun l => ⟨F.f l,F.mem l⟩, fun _ => Finset.mem_univ _, fun l => F.edge l⟩
  have hH : ¬ H.HasCycleAtMost 4 := fun hc => hfree (hasCycleAtMost_of_induce hc)
  have hi : H.noIndependentThree := by
    have lift {p q : W} (h : H.nonAdjacentPair p q) : D.nonAdjacentPair p.val q.val :=
      ⟨fun he => h.1 (Subtype.ext he),h.2⟩
    intro p q r hpq hpr hqr
    exact hind _ _ _ p.property q.property r.property (lift hpq) (lift hpr) (lift hqr)
  have hp (v : W) : G.inputs v ≤ 1 := by
    let b := fun l => decide (D.Adj (F.f l) v.val)
    have unq (l m : Fin 5) (hl : b l = true) (hm : b m = true) : l = m := by
      by_contra hne'
      have hle : D.Adj (F.f l) v.val := by simpa [b] using hl
      have hme : D.Adj (F.f m) v.val := by simpa [b] using hm
      exact Finset.disjoint_left.mp (hd l m hne')
        (Finset.mem_inter.mpr ⟨mem_outNeighbors.mpr hle,v.property⟩)
        (Finset.mem_inter.mpr ⟨mem_outNeighbors.mpr hme,v.property⟩)
    simpa only [PentagonIn.inputs, G, H, induce, b, decide_eq_true_eq] using cap_from_unique_flags b unq
  exact G.comparable_packeted_parents hp hH hi (i := i) (j := j) (k := k)
    (x := ⟨x,hxs⟩) (y := ⟨y,hys⟩) (z := ⟨z,hzs⟩) hx hy hz hxz hyz
    (fun h => hne (congrArg Subtype.val h))

/-- Data for the overlap argument. Its only chosen object is an actual
packed first-layer pentagon; the unrooted theorem constructs it after saturating the graph. -/
structure DeficitFrame (D : Digraph V) [DecidableRel D.Adj] (w : V → ℕ) (a : V) (d s : ℕ) (e : ℕ := 0) where
  F : D.PentagonIn (D.outNeighbors a)
  noShort : ¬ D.HasCycleAtMost 4
  globalIndep : D.noIndependentFour
  localIndep : D.noIndependentThreeOut a
  minWeight : ∀ x, d ≤ mass w (D.outNeighbors x)
  rootWeight : mass w (D.outNeighbors a) = d + e
  deficit : mass w (D.strictSecondOut a) + s = d
  positive : e < s
  rows : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (F.f i) ∩ D.outNeighbors a)
    (D.outNeighbors (F.f j) ∩ D.outNeighbors a)

namespace DeficitFrame

variable {D : Digraph V} [DecidableRel D.Adj] {w : V → ℕ} {a : V} {d s e : ℕ}

def packets (L : D.DeficitFrame w a d s e) : Finset V :=
  Finset.univ.biUnion (fun i => D.outNeighbors (L.F.f i) ∩ D.outNeighbors a)
def unpacketed (L : D.DeficitFrame w a d s e) : Finset V := D.outNeighbors a \ L.packets
def common (L : D.DeficitFrame w a d s e) : Finset V :=
  (D.strictSecondOut a).filter (fun c => D.missedParentCount L.F.f c = 0)
def good (L : D.DeficitFrame w a d s e) : Finset V :=
  (D.strictSecondOut a).filter (fun y => ∀ i, D.Adj (L.F.f i) y ∨ D.Adj (L.F.f (i+1)) y)
def bad (L : D.DeficitFrame w a d s e) : Finset V := D.strictSecondOut a \ L.good
def high (L : D.DeficitFrame w a d s e) : Finset V :=
  (D.strictSecondOut a).filter (fun c => 3 ≤ D.missedParentCount L.F.f c)
def noGoodOutput (L : D.DeficitFrame w a d s e) : Finset V :=
  (D.outNeighbors a).filter (fun x => ∀ y ∈ L.good, ¬ D.Adj x y)

theorem mem_common (L : D.DeficitFrame w a d s e) {x : V} :
    x ∈ L.common ↔ x ∈ D.strictSecondOut a ∧ ∀ i, D.Adj (L.F.f i) x := by
  simp [common, missedParentCount_eq_zero_iff]

theorem mem_good (L : D.DeficitFrame w a d s e) {x : V} :
    x ∈ L.good ↔ x ∈ D.strictSecondOut a ∧ ∀ i, D.Adj (L.F.f i) x ∨ D.Adj (L.F.f (i+1)) x := by
  simp [good]

theorem common_subset_good (L : D.DeficitFrame w a d s e) : L.common ⊆ L.good := by
  intro x hx
  obtain ⟨ha,h⟩ := L.mem_common.mp hx
  exact L.mem_good.mpr ⟨ha,fun i => Or.inl (h i)⟩

private theorem misses_two_of_bad_flags : ∀ b : Fin 5 → Bool,
    (¬ ∀ i, b i = true ∨ b (i+1) = true) → 2 ≤ ∑ i : Fin 5, if b i = true then 0 else 1 := by decide

private theorem bad_subset_two (L : D.DeficitFrame w a d s e) :
    L.bad ⊆ (D.strictSecondOut a).filter (fun x => 2 ≤ D.missedParentCount L.F.f x) := by
  classical
  intro c h
  obtain ⟨ha,hnot⟩ := Finset.mem_sdiff.mp h
  let b := fun i => decide (D.Adj (L.F.f i) c)
  have hn : ¬ ∀ i, b i = true ∨ b (i+1) = true := by
    intro hh
    apply hnot
    exact L.mem_good.mpr ⟨ha, fun i => by simpa [b] using hh i⟩
  exact Finset.mem_filter.mpr ⟨ha,by simpa [b,missedParentCount] using misses_two_of_bad_flags b hn⟩

private theorem mass_mono {A B : Finset V} (w : V → ℕ) (h : A ⊆ B) : mass w A ≤ mass w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

/-- The mass of common targets pays for every error class used in the
four-row count. In particular it is positive when the strict deficit is. -/
theorem common_budget (L : D.DeficitFrame w a d s e) :
    mass w L.unpacketed + 4*s + mass w L.bad + mass w L.high ≤ mass w L.common + e := by
  have hh := packed_common_children_arbitrary_root w (k := 4) L.F.f (fun i => mem_outNeighbors.mp (L.F.mem i))
    (fun i => (show D.Is3Free from fun h => L.noShort (h.mono (by decide))).not_adj_symm
      (mem_outNeighbors.mp (L.F.mem i))) (fun i => L.minWeight (L.F.f i)) L.rootWeight L.deficit L.rows
  change mass w L.unpacketed + 4*s +
      mass w ((D.strictSecondOut a).filter (fun c => 2 ≤ D.missedParentCount L.F.f c)) +
      mass w L.high ≤ mass w L.common + e at hh
  have hb := mass_mono w L.bad_subset_two
  omega

theorem common_nonempty (L : D.DeficitFrame w a d s e) : L.common.Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have hb := L.common_budget
  have hp := L.positive
  simp [he,mass] at hb
  omega

/-- A bad point has two distinct omitted parents. Thus twice the bad
weight plus the unpacketed weight is strictly less than the root weight. -/
theorem double_bad_lt (L : D.DeficitFrame w a d s e) :
    2 * mass w L.bad + mass w L.unpacketed + e < d := by
  let A := D.strictSecondOut a
  let f := L.F.f
  let lev := fun k => A.filter (fun x => k ≤ D.missedParentCount f x)
  have hbudget := packed_missing_weight_budget w f (fun i => mem_outNeighbors.mp (L.F.mem i))
    (fun i => (show D.Is3Free from fun h => L.noShort (h.mono (by decide))).not_adj_symm
      (mem_outNeighbors.mp (L.F.mem i))) (fun i => L.minWeight (f i)) L.deficit.le L.rows
  change mass w L.unpacketed + (∑ i : Fin 5, mass w (A \ D.outNeighbors (f i))) +
    Fintype.card (Fin 5) * s ≤ mass w (D.outNeighbors a) at hbudget
  rw [Fintype.card_fin, L.rootWeight] at hbudget
  have hlev : mass w (lev 1) + mass w (lev 2) + mass w (lev 3) ≤
      ∑ i : Fin 5, mass w (A \ D.outNeighbors (f i)) := three_missing_levels_le D f w A
  have hb2 : mass w L.bad ≤ mass w (lev 2) := mass_mono w L.bad_subset_two
  have h21 : lev 2 ⊆ lev 1 := by
    intro x hx
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨ha,by omega⟩
  have hb1 := mass_mono w h21
  have hp := L.positive
  omega

end DeficitFrame

end Digraph

end TruthMines.Results.CaccettaHaggkvistGirth
