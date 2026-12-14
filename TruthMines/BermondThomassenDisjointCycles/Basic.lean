import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite Simple Loopless Digraphs and Vertex-Disjoint Directed Cycles

Core definitions and foundational lemmas for the Bermond–Thomassen conjecture on vertex-disjoint
directed cycles in finite simple loopless digraphs:

* `Digraph V`: simple loopless directed graph on `V` (opposite arcs `u → v` and `v → u` are allowed
  and form directed cycles of length `2`; self-loops and parallel arcs are excluded).
* `Digraph.outNeighbors`, `Digraph.inNeighbors`, `Digraph.outDegree`, `Digraph.inDegree`,
  `Digraph.induce`, `Digraph.reverse`, and the degree handshaking identity.
* `Digraph.IsWalk`, `Digraph.IsCycle`, `Digraph.IsAcyclic`, extraction of simple cycles from closed
  walks, cycle existence under positive minimum out-degree or in-degree, and sink/source existence
  in nonempty finite acyclic digraphs.
* `Digraph.HasDisjointCycles D k`: existence of `k` pairwise vertex-disjoint directed cycles in `D`,
  together with monotonicity, arc-reversal invariance, injective homomorphism lifting, and
  partition gluing across disjoint induced subdigraphs.
* `bermondThomassenNumber k`: the extremal minimum out-degree threshold `f(k)`, exact value
  `f(1) = 1`, and the complete symmetric digraph lower-bound witness `K_{2k-1}^↔` showing that no
  threshold `d < 2k - 1` suffices when `k ≥ 1`.
-/

namespace TruthMines.BermondThomassenDisjointCycles

open scoped BigOperators

/-- A simple loopless directed graph on vertex type `V`. Counter-parallel arcs (digons) are
permitted and form directed cycles of length `2`. -/
structure Digraph (V : Type*) where
  Adj : V → V → Prop
  loopless : ∀ v, ¬ Adj v v

namespace Digraph

variable {V : Type*}

/-- The reverse digraph obtained by reversing every arc of `D`. -/
def reverse (D : Digraph V) : Digraph V where
  Adj u v := D.Adj v u
  loopless := D.loopless

@[simp]
theorem reverse_adj (D : Digraph V) (u v : V) : D.reverse.Adj u v ↔ D.Adj v u := Iff.rfl

@[simp]
theorem reverse_reverse (D : Digraph V) : D.reverse.reverse = D := rfl

/-- The induced subdigraph of `D` on `{v : V // P v}`. -/
def induce (D : Digraph V) (P : V → Prop) : Digraph {v : V // P v} where
  Adj u v := D.Adj u.1 v.1
  loopless u := D.loopless u.1

/-- Transport a digraph across an equivalence `e : V ≃ W`. -/
def mapEquiv {W : Type*} (D : Digraph V) (e : V ≃ W) : Digraph W where
  Adj x y := D.Adj (e.symm x) (e.symm y)
  loopless x := D.loopless (e.symm x)

section FiniteDegrees

variable [Fintype V]

/-- Finite set of out-neighbors of `v` in `D`. -/
noncomputable def outNeighbors (D : Digraph V) (v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun w => D.Adj v w)

/-- Finite set of in-neighbors of `v` in `D`. -/
noncomputable def inNeighbors (D : Digraph V) (v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun u => D.Adj u v)

/-- Out-degree `d⁺_D(v)` of `v` in `D`. -/
noncomputable def outDegree (D : Digraph V) (v : V) : ℕ :=
  (D.outNeighbors v).card

/-- In-degree `d⁻_D(v)` of `v` in `D`. -/
noncomputable def inDegree (D : Digraph V) (v : V) : ℕ :=
  (D.inNeighbors v).card

@[simp]
theorem mem_outNeighbors {D : Digraph V} {u v : V} :
    v ∈ D.outNeighbors u ↔ D.Adj u v := by
  classical simp [outNeighbors]

@[simp]
theorem mem_inNeighbors {D : Digraph V} {u v : V} :
    u ∈ D.inNeighbors v ↔ D.Adj u v := by
  classical simp [inNeighbors]

theorem not_mem_outNeighbors_self (D : Digraph V) (v : V) :
    v ∉ D.outNeighbors v := by
  rw [mem_outNeighbors]
  exact D.loopless v

theorem not_mem_inNeighbors_self (D : Digraph V) (u : V) :
    u ∉ D.inNeighbors u := by
  rw [mem_inNeighbors]
  exact D.loopless u

theorem outDegree_le_card_sub_one (D : Digraph V) (v : V) :
    D.outDegree v ≤ Fintype.card V - 1 := by
  classical
  have hsub : D.outNeighbors v ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ w⟩
    intro hwv
    rw [hwv] at hw
    exact D.not_mem_outNeighbors_self v hw
  have hcard := Finset.card_le_card hsub
  simpa [outDegree, Finset.card_erase_of_mem (Finset.mem_univ v)] using hcard

@[simp]
theorem outNeighbors_reverse (D : Digraph V) (v : V) :
    D.reverse.outNeighbors v = D.inNeighbors v := by
  ext u; simp

@[simp]
theorem inNeighbors_reverse (D : Digraph V) (v : V) :
    D.reverse.inNeighbors v = D.outNeighbors v := by
  ext u; simp

@[simp]
theorem outDegree_reverse (D : Digraph V) (v : V) :
    D.reverse.outDegree v = D.inDegree v := by
  simp [outDegree, inDegree]

@[simp]
theorem inDegree_reverse (D : Digraph V) (v : V) :
    D.reverse.inDegree v = D.outDegree v := by
  simp [outDegree, inDegree]

theorem outDegree_mapEquiv {W : Type*} [Fintype W] (D : Digraph V) (e : V ≃ W) (w : W) :
    (D.mapEquiv e).outDegree w = D.outDegree (e.symm w) := by
  classical
  simp only [outDegree]
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    rw [mem_outNeighbors] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    rw [mem_outNeighbors] at hy ⊢
    simpa [mapEquiv] using hy

/-- Handshaking identity: sum of in-degrees equals sum of out-degrees. -/
theorem sum_inDegree_eq_sum_outDegree (D : Digraph V) :
    ∑ v : V, D.inDegree v = ∑ u : V, D.outDegree u := by
  classical
  have hin : ∀ v : V, D.inDegree v = ∑ u : V, if D.Adj u v then 1 else 0 := by
    intro v
    simp [inDegree, inNeighbors, Finset.sum_boole]
  have hout : ∀ u : V, D.outDegree u = ∑ v : V, if D.Adj u v then 1 else 0 := by
    intro u
    simp [outDegree, outNeighbors, Finset.sum_boole]
  simp_rw [hin, hout]
  exact Finset.sum_comm

end FiniteDegrees

/-! ### Directed walks and simple directed cycles -/

/-- `D.IsWalk u v l` asserts that `l` is the list of step targets of a directed walk from `u` to
`v` in `D` (of arc length `l.length`). -/
def IsWalk (D : Digraph V) : V → V → List V → Prop
  | u, v, [] => u = v
  | u, v, w :: l => D.Adj u w ∧ D.IsWalk w v l

theorem IsWalk.append {D : Digraph V} {u v w : V} {l₁ l₂ : List V}
    (h₁ : D.IsWalk u v l₁) (h₂ : D.IsWalk v w l₂) : D.IsWalk u w (l₁ ++ l₂) := by
  induction l₁ generalizing u with
  | nil =>
    simp only [IsWalk] at h₁
    subst h₁
    exact h₂
  | cons x t ih =>
    exact ⟨h₁.1, ih h₁.2⟩

theorem IsWalk.split {D : Digraph V} {u w : V} {l₁ l₂ : List V}
    (h : D.IsWalk u w (l₁ ++ l₂)) : ∃ v, D.IsWalk u v l₁ ∧ D.IsWalk v w l₂ := by
  induction l₁ generalizing u with
  | nil => exact ⟨u, rfl, h⟩
  | cons x t ih =>
    obtain ⟨v, h₁, h₂⟩ := ih h.2
    exact ⟨v, ⟨h.1, h₁⟩, h₂⟩

theorem IsWalk.getLast_eq {D : Digraph V} {u v : V} {l : List V}
    (hne : l ≠ []) (h : D.IsWalk u v l) : l.getLast hne = v := by
  induction l generalizing u with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [IsWalk] at h
      simp [h.2]
    | cons y t' =>
      simp only [List.getLast_cons (List.cons_ne_nil y t')]
      exact ih (List.cons_ne_nil y t') h.2

theorem IsWalk.map {W : Type*} {D : Digraph V} {D' : Digraph W} (f : V → W)
    (hf : ∀ x y, D.Adj x y → D'.Adj (f x) (f y)) {u v : V} {l : List V}
    (h : D.IsWalk u v l) : D'.IsWalk (f u) (f v) (l.map f) := by
  induction l generalizing u with
  | nil =>
    simp only [IsWalk] at h
    subst h
    rfl
  | cons x t ih =>
    exact ⟨hf u x h.1, ih h.2⟩

theorem IsWalk.reverse_aux {D : Digraph V} :
    ∀ {s : List V} {a b : V}, D.IsWalk a b (s ++ [b]) →
      D.reverse.IsWalk b a (s.reverse ++ [a])
  | [], a, b, h => by
    exact ⟨h.1, rfl⟩
  | x :: s, a, b, h => by
    simp only [List.cons_append, IsWalk] at h
    have hrev := IsWalk.reverse_aux h.2
    have hstep : D.reverse.IsWalk x a [a] := ⟨h.1, rfl⟩
    simpa [List.append_assoc] using hrev.append hstep

/-- `D.IsCycle c` asserts that `c` is the vertex list of a simple directed cycle in `D`. -/
def IsCycle (D : Digraph V) (c : List V) : Prop :=
  match c with
  | [] => False
  | u :: t => (u :: t).Nodup ∧ D.IsWalk u u (t ++ [u])

theorem IsCycle.ne_nil {D : Digraph V} {c : List V} (hc : D.IsCycle c) : c ≠ [] := by
  rintro rfl; exact hc

theorem IsCycle.nodup {D : Digraph V} {c : List V} (hc : D.IsCycle c) : c.Nodup := by
  cases c with
  | nil => exact False.elim hc
  | cons u t => exact hc.1

theorem IsCycle.two_le_length {D : Digraph V} {c : List V} (hc : D.IsCycle c) :
    2 ≤ c.length := by
  cases c with
  | nil => exact False.elim hc
  | cons u t =>
    cases t with
    | nil => exact False.elim (D.loopless u hc.2.1)
    | cons v t' => simp

theorem IsCycle.map_injective {W : Type*} {D : Digraph V} {D' : Digraph W} (f : V → W)
    (hinj : Function.Injective f) (hf : ∀ x y, D.Adj x y → D'.Adj (f x) (f y))
    {c : List V} (hc : D.IsCycle c) : D'.IsCycle (c.map f) := by
  cases c with
  | nil => exact False.elim hc
  | cons u t =>
    refine ⟨hc.1.map hinj, ?_⟩
    have hmap := hc.2.map f hf
    simpa [List.map_append] using hmap

/-- Reversing the tail of a cycle in `D` produces a cycle in `D.reverse` on the exact same set of
vertices. -/
def reverseCycle : List V → List V
  | [] => []
  | u :: t => u :: t.reverse

@[simp]
theorem mem_reverseCycle {c : List V} {x : V} : x ∈ reverseCycle c ↔ x ∈ c := by
  cases c with
  | nil => rfl
  | cons u t => simp [reverseCycle]

theorem IsCycle.reverse {D : Digraph V} {c : List V} (hc : D.IsCycle c) :
    D.reverse.IsCycle (reverseCycle c) := by
  cases c with
  | nil => exact False.elim hc
  | cons u t =>
    obtain ⟨hnd, hw⟩ := hc
    rw [List.nodup_cons] at hnd
    refine ⟨?_, IsWalk.reverse_aux hw⟩
    rw [List.nodup_cons]
    exact ⟨by simpa using hnd.1, List.nodup_reverse.mpr hnd.2⟩

/-- Every nonempty closed directed walk in `D` contains a simple directed cycle of no greater
length whose vertices all belong to the walk list `l`. -/
theorem exists_isCycle_le_of_closedWalk {D : Digraph V} :
    ∀ {n : ℕ} {u : V} {l : List V}, l.length = n → l ≠ [] → D.IsWalk u u l →
      ∃ c, D.IsCycle c ∧ c.length ≤ n ∧ ∀ x ∈ c, x ∈ l := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro u l hlen hne hwalk
  obtain ⟨t, rfl⟩ : ∃ t, t ++ [u] = l := by
    refine ⟨l.dropLast, ?_⟩
    have hlast := hwalk.getLast_eq hne
    simpa [hlast] using List.dropLast_append_getLast hne
  classical
  by_cases hnd : (u :: t).Nodup
  · refine ⟨u :: t, ⟨hnd, hwalk⟩, ?_, ?_⟩
    · simpa [List.length_append] using hlen.le
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hxt
      · simp
      · exact List.mem_append_left _ hxt
  · simp only [List.nodup_cons] at hnd
    by_cases hut : u ∈ t
    · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hut
      have hsplit : (t₁ ++ u :: t₂) ++ [u] = (t₁ ++ [u]) ++ (t₂ ++ [u]) := by
        simp [List.append_assoc]
      rw [hsplit] at hwalk
      obtain ⟨v, hw₁, _⟩ := hwalk.split
      have hne₁ : t₁ ++ [u] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil u [])
      have hvu : v = u := by simpa using (hw₁.getLast_eq hne₁).symm
      rw [hvu] at hw₁
      have hlt : (t₁ ++ [u]).length < n := by
        rw [← hlen]; simp [List.length_append]
      obtain ⟨c, hc, hclen, hcsub⟩ := ih _ hlt rfl hne₁ hw₁
      refine ⟨c, hc, hclen.trans hlt.le, ?_⟩
      intro x hx
      have hxm := hcsub x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxm ⊢
      rcases hxm with hxt₁ | rfl
      · exact Or.inl (Or.inl hxt₁)
      · exact Or.inr rfl
    · have htnd : ¬ t.Nodup := fun h => hnd ⟨hut, h⟩
      have hex : ∃ (a : List V) (w : V) (b c : List V), t = a ++ w :: b ++ w :: c := by
        clear hnd hut hwalk hne hlen ih u
        induction t with
        | nil => exact absurd List.nodup_nil htnd
        | cons x xs ihx =>
          rw [List.nodup_cons] at htnd
          by_cases hxm : x ∈ xs
          · obtain ⟨b, c, rfl⟩ := List.append_of_mem hxm
            exact ⟨[], x, b, c, rfl⟩
          · have hxs : ¬ xs.Nodup := fun h => htnd ⟨hxm, h⟩
            obtain ⟨a, w, b, c, rfl⟩ := ihx hxs
            exact ⟨x :: a, w, b, c, by simp [List.cons_append, List.append_assoc]⟩
      obtain ⟨a, w, b, c, rfl⟩ := hex
      have hdecomp : (a ++ w :: b ++ w :: c) ++ [u] =
          (a ++ [w]) ++ ((b ++ [w]) ++ (c ++ [u])) := by
        simp [List.append_assoc]
      rw [hdecomp] at hwalk
      obtain ⟨v₁, hw₁, hrest⟩ := hwalk.split
      have hnew₁ : a ++ [w] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil w [])
      have hv₁ : v₁ = w := by simpa using (hw₁.getLast_eq hnew₁).symm
      rw [hv₁] at hrest
      obtain ⟨v₂, hw₂, _⟩ := hrest.split
      have hnew₂ : b ++ [w] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil w [])
      have hv₂ : v₂ = w := by simpa using (hw₂.getLast_eq hnew₂).symm
      rw [hv₂] at hw₂
      have hlt : (b ++ [w]).length < n := by
        rw [← hlen]; simp [List.length_append]; omega
      obtain ⟨cyc, hcyc, hcyclen, hcycsub⟩ := ih _ hlt rfl hnew₂ hw₂
      refine ⟨cyc, hcyc, hcyclen.trans hlt.le, ?_⟩
      intro x hx
      have hxm := hcycsub x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxm ⊢
      rcases hxm with hxb | rfl
      · exact Or.inl (Or.inl (Or.inr (Or.inr hxb)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))

/-- Every nonempty finite digraph with minimum out-degree at least `1` contains a directed cycle. -/
theorem exists_isCycle_of_outDegree_pos [Fintype V] [Nonempty V] (D : Digraph V)
    (hd : ∀ v : V, 0 < D.outDegree v) : ∃ c, D.IsCycle c := by
  classical
  have hnext : ∀ v : V, ∃ w : V, D.Adj v w := by
    intro v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hd v)
    exact ⟨w, D.mem_outNeighbors.mp hw⟩
  choose nxt hnxt using hnext
  let v₀ : V := Classical.arbitrary V
  let seq : ℕ → V := fun m => nxt^[m] v₀
  have hwalk_from : ∀ a m : ℕ, ∃ l : List V, l.length = m ∧ D.IsWalk (seq a) (seq (a + m)) l := by
    intro a m
    induction m generalizing a with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ m ih =>
      obtain ⟨l, hlen, hw⟩ := ih (a + 1)
      have hstep : D.Adj (seq a) (seq (a + 1)) := by
        change D.Adj (nxt^[a] v₀) (nxt^[a + 1] v₀)
        rw [Function.iterate_succ_apply']
        exact hnxt _
      have heq : a + 1 + m = a + (m + 1) := by omega
      rw [heq] at hw
      exact ⟨seq (a + 1) :: l, by simp [hlen], ⟨hstep, hw⟩⟩
  let f : Fin (Fintype.card V + 1) → V := fun i => seq i.1
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hval_ne : i.1 ≠ j.1 := fun h => hij_ne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hij | hji
  · obtain ⟨l, hlen, hw⟩ := hwalk_from i.1 (j.1 - i.1)
    rw [Nat.add_sub_of_le hij.le] at hw
    change D.IsWalk (f i) (f j) l at hw
    rw [← hij_eq] at hw
    have hne : l ≠ [] := by intro hnil; rw [hnil] at hlen; simp at hlen; omega
    obtain ⟨c, hc, _, _⟩ := exists_isCycle_le_of_closedWalk rfl hne hw
    exact ⟨c, hc⟩
  · obtain ⟨l, hlen, hw⟩ := hwalk_from j.1 (i.1 - j.1)
    rw [Nat.add_sub_of_le hji.le] at hw
    change D.IsWalk (f j) (f i) l at hw
    rw [hij_eq] at hw
    have hne : l ≠ [] := by intro hnil; rw [hnil] at hlen; simp at hlen; omega
    obtain ⟨c, hc, _, _⟩ := exists_isCycle_le_of_closedWalk rfl hne hw
    exact ⟨c, hc⟩

/-- Every nonempty finite digraph with minimum in-degree at least `1` contains a directed cycle. -/
theorem exists_isCycle_of_inDegree_pos [Fintype V] [Nonempty V] (D : Digraph V)
    (hd : ∀ v : V, 0 < D.inDegree v) : ∃ c, D.IsCycle c := by
  have hd' : ∀ v : V, 0 < D.reverse.outDegree v := by simpa using hd
  obtain ⟨c, hc⟩ := D.reverse.exists_isCycle_of_outDegree_pos hd'
  exact ⟨reverseCycle c, by simpa using hc.reverse⟩

/-- `D` is acyclic if it contains no directed cycle. -/
def IsAcyclic (D : Digraph V) : Prop :=
  ∀ c, ¬ D.IsCycle c

/-- Every nonempty finite acyclic digraph contains a sink (`outDegree = 0`). -/
theorem exists_sink_of_isAcyclic [Fintype V] [Nonempty V] {D : Digraph V}
    (hacyc : D.IsAcyclic) : ∃ v : V, D.outDegree v = 0 := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := D.exists_isCycle_of_outDegree_pos (fun v => Nat.pos_of_ne_zero (h v))
  exact hacyc c hc

/-- Every nonempty finite acyclic digraph contains a source (`inDegree = 0`). -/
theorem exists_source_of_isAcyclic [Fintype V] [Nonempty V] {D : Digraph V}
    (hacyc : D.IsAcyclic) : ∃ v : V, D.inDegree v = 0 := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := D.exists_isCycle_of_inDegree_pos (fun v => Nat.pos_of_ne_zero (h v))
  exact hacyc c hc

/-! ### Families of pairwise vertex-disjoint directed cycles -/

/-- `D.HasDisjointCycles k` asserts that `D` contains `k` pairwise vertex-disjoint simple directed
cycles. -/
def HasDisjointCycles (D : Digraph V) (k : ℕ) : Prop :=
  ∃ cs : List (List V), cs.length = k ∧ (∀ c ∈ cs, D.IsCycle c) ∧ cs.Pairwise List.Disjoint

theorem hasDisjointCycles_zero (D : Digraph V) : D.HasDisjointCycles 0 :=
  ⟨[], rfl, by simp, List.Pairwise.nil⟩

theorem hasDisjointCycles_one_iff {D : Digraph V} :
    D.HasDisjointCycles 1 ↔ ∃ c, D.IsCycle c := by
  constructor
  · rintro ⟨cs, hlen, hcyc, _⟩
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      exact ⟨c, hcyc c (List.mem_cons_self ..)⟩
  · rintro ⟨c, hc⟩
    exact ⟨[c], rfl, by simp [hc], List.pairwise_singleton _ _⟩

theorem HasDisjointCycles.mono_k {D : Digraph V} {k₁ k₂ : ℕ}
    (h : D.HasDisjointCycles k₂) (hle : k₁ ≤ k₂) : D.HasDisjointCycles k₁ := by
  obtain ⟨cs, hlen, hcyc, hpw⟩ := h
  refine ⟨cs.take k₁, ?_, ?_, hpw.take⟩
  · simp [hlen, Nat.min_eq_left hle]
  · intro c hc
    exact hcyc c (List.mem_of_mem_take hc)

theorem HasDisjointCycles.map_injective {W : Type*} {D : Digraph V} {D' : Digraph W}
    (f : V → W) (hinj : Function.Injective f) (hf : ∀ x y, D.Adj x y → D'.Adj (f x) (f y))
    {k : ℕ} (h : D.HasDisjointCycles k) : D'.HasDisjointCycles k := by
  obtain ⟨cs, hlen, hcyc, hpw⟩ := h
  refine ⟨cs.map (List.map f), by simp [hlen], ?_, ?_⟩
  · intro c' hc'
    rw [List.mem_map] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    exact (hcyc c hc).map_injective f hinj hf
  · rw [List.pairwise_map]
    refine hpw.imp ?_
    intro a b hab x hxa hxb
    rw [List.mem_map] at hxa hxb
    obtain ⟨u, hu, rfl⟩ := hxa
    obtain ⟨v, hv, hfv⟩ := hxb
    cases hinj hfv
    exact hab hu hv

theorem HasDisjointCycles.reverse {D : Digraph V} {k : ℕ}
    (h : D.HasDisjointCycles k) : D.reverse.HasDisjointCycles k := by
  obtain ⟨cs, hlen, hcyc, hpw⟩ := h
  refine ⟨cs.map reverseCycle, by simp [hlen], ?_, ?_⟩
  · intro c' hc'
    rw [List.mem_map] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    exact (hcyc c hc).reverse
  · rw [List.pairwise_map]
    refine hpw.imp ?_
    intro a b hab x hxa hxb
    rw [mem_reverseCycle] at hxa hxb
    exact hab hxa hxb

@[simp]
theorem hasDisjointCycles_reverse_iff {D : Digraph V} {k : ℕ} :
    D.reverse.HasDisjointCycles k ↔ D.HasDisjointCycles k :=
  ⟨fun h => by simpa using h.reverse, HasDisjointCycles.reverse⟩

theorem mapEquiv_hasDisjointCycles_iff {W : Type*} (D : Digraph V) (e : V ≃ W) (k : ℕ) :
    (D.mapEquiv e).HasDisjointCycles k ↔ D.HasDisjointCycles k := by
  constructor
  · intro h
    refine h.map_injective e.symm e.symm.injective ?_
    intro x y hxy; exact hxy
  · intro h
    refine h.map_injective e e.injective ?_
    intro x y hxy
    simpa [mapEquiv] using hxy

/-- Adding one vertex-disjoint cycle to a family on `{v // P v}` yields `k + 1` disjoint cycles. -/
theorem HasDisjointCycles.cons_of_disjoint {D : Digraph V} {c₀ : List V}
    (hc₀ : D.IsCycle c₀) {P : V → Prop} (hP : ∀ x ∈ c₀, ¬ P x) {k : ℕ}
    (hrest : (D.induce P).HasDisjointCycles k) : D.HasDisjointCycles (k + 1) := by
  obtain ⟨cs, hlen, hcyc, hpw⟩ := hrest
  refine ⟨c₀ :: cs.map (List.map Subtype.val), by simp [hlen], ?_, ?_⟩
  · intro c hc
    rw [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hc₀
    · rw [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact (hcyc c' hc').map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro c hc x hx₀ hxc
      rw [List.mem_map] at hc
      obtain ⟨c', _, rfl⟩ := hc
      rw [List.mem_map] at hxc
      obtain ⟨u, _, rfl⟩ := hxc
      exact hP u.1 hx₀ u.2
    · rw [List.pairwise_map]
      refine hpw.imp ?_
      intro a b hab x hxa hxb
      rw [List.mem_map] at hxa hxb
      obtain ⟨u, hu, rfl⟩ := hxa
      obtain ⟨v, hv, hfv⟩ := hxb
      cases Subtype.val_injective hfv
      exact hab hu hv

/-- Gluing disjoint cycle families across two disjoint vertex predicates `P₁` and `P₂`. -/
theorem HasDisjointCycles.add_of_disjoint {D : Digraph V} {P₁ P₂ : V → Prop}
    (hdisj : ∀ v, P₁ v → P₂ v → False) {k₁ k₂ : ℕ}
    (h₁ : (D.induce P₁).HasDisjointCycles k₁)
    (h₂ : (D.induce P₂).HasDisjointCycles k₂) : D.HasDisjointCycles (k₁ + k₂) := by
  obtain ⟨cs₁, hlen₁, hcyc₁, hpw₁⟩ := h₁
  obtain ⟨cs₂, hlen₂, hcyc₂, hpw₂⟩ := h₂
  let L₁ := cs₁.map (List.map Subtype.val)
  let L₂ := cs₂.map (List.map Subtype.val)
  refine ⟨L₁ ++ L₂, by simp [L₁, L₂, hlen₁, hlen₂], ?_, ?_⟩
  · intro c hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · rw [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact (hcyc₁ c' hc').map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)
    · rw [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact (hcyc₂ c' hc').map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine hpw₁.imp ?_
      intro a b hab x hxa hxb
      rw [List.mem_map] at hxa hxb
      obtain ⟨u, hu, rfl⟩ := hxa; obtain ⟨v, hv, hfv⟩ := hxb
      cases Subtype.val_injective hfv; exact hab hu hv
    · rw [List.pairwise_map]
      refine hpw₂.imp ?_
      intro a b hab x hxa hxb
      rw [List.mem_map] at hxa hxb
      obtain ⟨u, hu, rfl⟩ := hxa; obtain ⟨v, hv, hfv⟩ := hxb
      cases Subtype.val_injective hfv; exact hab hu hv
    · intro a ha b hb x hxa hxb
      rw [List.mem_map] at ha hb
      obtain ⟨a', _, rfl⟩ := ha; obtain ⟨b', _, rfl⟩ := hb
      rw [List.mem_map] at hxa hxb
      obtain ⟨u, _, rfl⟩ := hxa; obtain ⟨v, _, hfv⟩ := hxb
      have hp₁ : P₁ v.1 := hfv ▸ u.2
      exact hdisj v.1 hp₁ v.2

/-- Gluing disjoint cycle families across an `m`-coloring `col : W → Fin m`. -/
theorem HasDisjointCycles.of_coloring :
    ∀ {m : ℕ} {W : Type*} {D : Digraph W} (col : W → Fin m) (target : Fin m → ℕ),
      (∀ i : Fin m, (D.induce (fun v => col v = i)).HasDisjointCycles (target i)) →
      D.HasDisjointCycles (∑ i : Fin m, target i)
  | 0, _, _, _, _, _ => by simp [hasDisjointCycles_zero]
  | m + 1, W, D, col, target, h => by
    rw [Fin.sum_univ_castSucc]
    let P_init : W → Prop := fun v => col v ≠ Fin.last m
    let P_last : W → Prop := fun v => col v = Fin.last m
    refine HasDisjointCycles.add_of_disjoint (P₁ := P_init) (P₂ := P_last)
      (fun _ h1 h2 => h1 h2) ?_ (h (Fin.last m))
    let col' : {v : W // P_init v} → Fin m := fun u =>
      ⟨(col u.1).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (col u.1).2)
        (fun heq => u.2 (Fin.ext heq))⟩
    have hind : ∀ i : Fin m,
        ((D.induce P_init).induce (fun u => col' u = i)).HasDisjointCycles (target i.castSucc) := by
      intro i
      let f : {v : W // col v = i.castSucc} →
          {u : {v : W // P_init v} // col' u = i} := fun w =>
        ⟨⟨w.1, by
            intro hlast
            have : i.castSucc = Fin.last m := w.2.symm.trans hlast
            exact Fin.castSucc_ne_last i this⟩,
          by ext; simpa [col'] using congrArg Fin.val w.2⟩
      refine (h i.castSucc).map_injective f ?_ ?_
      · intro a b hab
        ext
        exact congrArg (fun z => z.1.1) hab
      · intro a b hab
        exact hab
    exact HasDisjointCycles.of_coloring col' (fun i => target i.castSucc) hind

/-- In a finite digraph `D`, every family of `k` pairwise vertex-disjoint directed cycles uses at
least `2 * k` vertices. -/
theorem two_mul_le_card_of_hasDisjointCycles [Fintype V] {D : Digraph V} {k : ℕ}
    (h : D.HasDisjointCycles k) : 2 * k ≤ Fintype.card V := by
  classical
  obtain ⟨cs, hlen, hcyc, hpw⟩ := h
  have hflat_nd : cs.flatten.Nodup := by
    rw [List.nodup_flatten]
    exact ⟨fun c hc => (hcyc c hc).nodup, hpw⟩
  have hcard : cs.flatten.length ≤ Fintype.card V := by
    simpa [List.toFinset_card_of_nodup hflat_nd] using
      (Finset.card_le_univ cs.flatten.toFinset)
  have hsum : 2 * cs.length ≤ cs.flatten.length := by
    clear hpw hflat_nd hcard hlen
    induction cs with
    | nil => simp
    | cons c rest ih =>
      have hc2 : 2 ≤ c.length := (hcyc c (List.mem_cons_self ..)).two_le_length
      have hrest := ih (fun c' hc' => hcyc c' (List.mem_cons_of_mem _ hc'))
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      omega
  rw [hlen] at hsum
  exact hsum.trans hcard

end Digraph

/-! ### Complete symmetric digraph `K_n^↔` and the Bermond–Thomassen extremal function `f(k)` -/

/-- The complete symmetric loopless digraph `K_n^↔` on `V`, with arcs in both directions between
every pair of distinct vertices. -/
def completeDigraph (V : Type*) : Digraph V where
  Adj u v := u ≠ v
  loopless _ h := h rfl

theorem outDegree_completeDigraph {V : Type*} [Fintype V] (v : V) :
    (completeDigraph V).outDegree v = Fintype.card V - 1 := by
  classical
  have heq : (completeDigraph V).outNeighbors v = Finset.univ.erase v := by
    ext w
    simp [completeDigraph, ne_comm]
  rw [Digraph.outDegree, heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

theorem not_hasDisjointCycles_completeDigraph (k : ℕ) (hk : 1 ≤ k) :
    ¬ (completeDigraph (Fin (2 * k - 1))).HasDisjointCycles k := by
  intro h
  have hle := Digraph.two_mul_le_card_of_hasDisjointCycles h
  simp only [Fintype.card_fin] at hle
  omega

/-- `ValidOutDegreeThreshold k d` holds when every nonempty finite simple loopless digraph with
minimum out-degree at least `d` contains `k` pairwise vertex-disjoint directed cycles. -/
def ValidOutDegreeThreshold (k d : ℕ) : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
    (∀ v, d ≤ D.outDegree v) → D.HasDisjointCycles k

theorem validOutDegreeThreshold_iff_univ (k d : ℕ) :
    ValidOutDegreeThreshold k d ↔
      ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V),
        (∀ v, d ≤ D.outDegree v) → D.HasDisjointCycles k := by
  constructor
  · intro h V _ _ D hd
    let e := Fintype.equivFin V
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    rw [← Digraph.mapEquiv_hasDisjointCycles_iff D e k]
    refine h (Fintype.card V) hpos (D.mapEquiv e) ?_
    intro w
    rw [D.outDegree_mapEquiv e w]
    exact hd (e.symm w)
  · intro h n hn D hd
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact h (Fin n) D hd

theorem HasDisjointCycles.of_validOutDegreeThreshold {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) {k d : ℕ} (hvalid : ValidOutDegreeThreshold k d)
    (hd : ∀ v, d ≤ D.outDegree v) : D.HasDisjointCycles k := by
  let e := Fintype.equivFin V
  rw [← Digraph.mapEquiv_hasDisjointCycles_iff D e k]
  refine hvalid (Fintype.card V) Fintype.card_pos (D.mapEquiv e) ?_
  intro w
  rw [D.outDegree_mapEquiv e w]
  exact hd (e.symm w)

theorem two_mul_sub_one_le_of_validOutDegreeThreshold {k d : ℕ} (hk : 1 ≤ k)
    (hvalid : ValidOutDegreeThreshold k d) : 2 * k - 1 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 2 * k - 1 := by omega
  have hcyc := hvalid (2 * k - 1) hpos (completeDigraph (Fin (2 * k - 1))) (fun v => by
    rw [outDegree_completeDigraph, Fintype.card_fin]
    omega)
  exact not_hasDisjointCycles_completeDigraph k hk hcyc

/-- The Bermond–Thomassen extremal function `f(k)`: the least `d : ℕ` such that every nonempty
finite simple loopless digraph with minimum out-degree at least `d` contains `k` pairwise
vertex-disjoint directed cycles. -/
noncomputable def bermondThomassenNumber (k : ℕ) : ℕ :=
  sInf { d : ℕ | ValidOutDegreeThreshold k d }

theorem bermondThomassenNumber_le_of_valid {k d : ℕ}
    (hvalid : ValidOutDegreeThreshold k d) : bermondThomassenNumber k ≤ d :=
  Nat.sInf_le hvalid

theorem validOutDegreeThreshold_bermondThomassenNumber {k d₀ : ℕ}
    (hvalid₀ : ValidOutDegreeThreshold k d₀) :
    ValidOutDegreeThreshold k (bermondThomassenNumber k) :=
  Nat.sInf_mem (s := { d : ℕ | ValidOutDegreeThreshold k d }) ⟨d₀, hvalid₀⟩

theorem two_mul_sub_one_le_bermondThomassenNumber {k d₀ : ℕ} (hk : 1 ≤ k)
    (hvalid₀ : ValidOutDegreeThreshold k d₀) : 2 * k - 1 ≤ bermondThomassenNumber k := by
  refine le_csInf ⟨d₀, hvalid₀⟩ ?_
  intro d hd
  exact two_mul_sub_one_le_of_validOutDegreeThreshold hk hd

theorem validOutDegreeThreshold_one_one : ValidOutDegreeThreshold 1 1 := by
  intro n hn D hd
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Digraph.hasDisjointCycles_one_iff]
  exact D.exists_isCycle_of_outDegree_pos (fun v => Nat.lt_of_lt_of_le Nat.zero_lt_one (hd v))

theorem bermondThomassenNumber_one : bermondThomassenNumber 1 = 1 := by
  apply le_antisymm
  · exact bermondThomassenNumber_le_of_valid validOutDegreeThreshold_one_one
  · exact two_mul_sub_one_le_bermondThomassenNumber (le_refl 1) validOutDegreeThreshold_one_one

end TruthMines.BermondThomassenDisjointCycles
