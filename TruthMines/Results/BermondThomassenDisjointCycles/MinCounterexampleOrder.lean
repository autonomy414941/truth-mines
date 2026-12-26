module

public import TruthMines.Results.BermondThomassenDisjointCycles.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity


/-!
# Minimum-Order Counterexample Contraction, Turán Bounds, and Digon-Matching Order Bounds

Structural properties and order bounds for minimum-order counterexamples to `k` vertex-disjoint
directed cycles at minimum out-degree `r`:

* `Digraph.exists_outRegular_subdigraph`: every finite digraph with `∀ v, r ≤ D.outDegree v`
  contains a spanning `r`-out-regular subdigraph.
* `Digraph.contractArc` and `Digraph.HasDisjointCycles.of_contractArc`: contracting a non-digon arc
  `x → y` whose endpoints share no common in-neighbor preserves every remaining vertex's exact
  out-degree and lifts `k` pairwise vertex-disjoint cycles back to `D`.
* `exists_indep_of_card_sq_gt`: self-contained inductive proof of the Caro–Wei / Turán independence
  number inequality `α(J) ≥ |W|² / (|W| + 2 e(J))`.
* `exists_minCounterexample_bounds_unconditional`: if `¬ ValidOutDegreeThreshold k r` (`2 ≤ k`,
  `2 * k - 1 ≤ r`), there exists an `r`-out-regular counterexample `D : Digraph (Fin n)` with
  `2 * r - 2 * k + 3 ≤ n ≤ (k - 1) * (r + 1) ^ 2` (without assuming any prior bound on `f(k - 1)`).
* `exists_minCounterexample_bounds_oriented`: if in addition `ValidOutDegreeThreshold (k - 1) dPrev`
  holds with `dPrev + 2 ≤ r`, then any minimum-order `r`-out-regular counterexample `D` is oriented
  (no `2`-cycles) and satisfies `2 * r + 1 ≤ n ≤ (k - 1) * (r ^ 2 - r + 1)`.
-/

@[expose] public section

namespace TruthMines.Results.BermondThomassenDisjointCycles

open scoped BigOperators
open Classical

namespace Digraph

variable {V : Type*}

/-! ### Spanning `r`-out-regularization and induced degree bounds -/

/-- Every finite digraph with minimum out-degree at least `r` admits a spanning `r`-out-regular
subdigraph. -/
theorem exists_outRegular_subdigraph [Fintype V] (D : Digraph V) {r : ℕ}
    (hd : ∀ v : V, r ≤ D.outDegree v) :
    ∃ D' : Digraph V, (∀ u v, D'.Adj u v → D.Adj u v) ∧ (∀ v, D'.outDegree v = r) := by
  have hsub : ∀ v : V, ∃ S : Finset V, S ⊆ D.outNeighbors v ∧ S.card = r :=
    fun v => Finset.exists_subset_card_eq (hd v)
  choose S hS_sub hS_card using hsub
  let D' : Digraph V :=
    { Adj := fun u v => v ∈ S u
      loopless := fun v hv => D.not_mem_outNeighbors_self v (hS_sub v hv) }
  refine ⟨D', ?_, ?_⟩
  · intro u v huv
    exact D.mem_outNeighbors.mp (hS_sub u huv)
  · intro v
    have heq : D'.outNeighbors v = S v := by
      ext w; simp [D']
    rw [outDegree, heq, hS_card v]

/-- Removing a finite set `S` of vertices decreases each remaining vertex's out-degree by at most
`S.card`. -/
theorem outDegree_induce_compl_ge [Fintype V] [DecidableEq V] (D : Digraph V)
    (S : Finset V) (u : {v : V // v ∉ S}) :
    D.outDegree u.1 - S.card ≤ (D.induce (· ∉ S)).outDegree u := by
  let kept : Finset V := (D.outNeighbors u.1).filter (· ∉ S)
  let lost : Finset V := (D.outNeighbors u.1).filter (fun w => ¬ (w ∉ S))
  have hsum : kept.card + lost.card = D.outDegree u.1 :=
    Finset.card_filter_add_card_filter_not (s := D.outNeighbors u.1) (p := (· ∉ S))
  have hlost : lost.card ≤ S.card := by
    refine Finset.card_le_card ?_
    intro w hw
    have hns := (Finset.mem_filter.mp hw).2
    by_contra hnot
    exact hns hnot
  have hkept : kept.card = ((D.induce (· ∉ S)).outNeighbors u).card := by
    refine Finset.card_bij (fun w hw => (⟨w, (Finset.mem_filter.mp hw).2⟩ : {v : V // v ∉ S}))
      ?_ ?_ ?_
    · intro w hw
      rw [mem_outNeighbors]
      exact D.mem_outNeighbors.mp (Finset.mem_filter.mp hw).1
    · intro w₁ _ w₂ _ h
      exact congrArg Subtype.val h
    · intro w hw
      rw [mem_outNeighbors] at hw
      refine ⟨w.1, Finset.mem_filter.mpr ⟨D.mem_outNeighbors.mpr hw, w.2⟩, Subtype.ext rfl⟩
  change D.outDegree u.1 - S.card ≤ ((D.induce (· ∉ S)).outNeighbors u).card
  rw [← hsum, ← hkept]
  omega

/-- Lifting a cycle `c` of `D` whose vertices all satisfy `P` into `D.induce P`. -/
theorem IsCycle.induce_of_forall {D : Digraph V} {P : V → Prop} {c : List V}
    (hc : D.IsCycle c) (hP : ∀ x ∈ c, P x) :
    ∃ c' : List {v : V // P v}, (D.induce P).IsCycle c' ∧ c'.map Subtype.val = c := by
  cases c with
  | nil => exact False.elim hc
  | cons u t =>
    obtain ⟨hnd, hw⟩ := hc
    let u' : {v : V // P v} := ⟨u, hP u (List.mem_cons_self ..)⟩
    let t' : List {v : V // P v} :=
      t.attach.map (fun x => ⟨x.1, hP x.1 (List.mem_cons_of_mem _ x.2)⟩)
    have ht'_val : t'.map Subtype.val = t := by simp [t', List.map_map]
    refine ⟨u' :: t', ?_, by simp [u', ht'_val]⟩
    have hnd' : (u' :: t').Nodup := by
      rw [← List.nodup_map_iff Subtype.val_injective]
      simpa [u', ht'_val] using hnd
    have hwalk_lift : ∀ (l : List {v : V // P v}) (a b : {v : V // P v}),
        D.IsWalk a.1 b.1 (l.map Subtype.val) → (D.induce P).IsWalk a b l := by
      intro l
      induction l with
      | nil =>
        intro a b h; simp only [List.map_nil, IsWalk] at h ⊢; exact Subtype.ext h
      | cons w ws ih =>
        intro a b h; exact ⟨h.1, ih w b h.2⟩
    refine ⟨hnd', hwalk_lift (t' ++ [u']) u' u' ?_⟩
    simpa [u', ht'_val, List.map_append] using hw

/-! ### Cyclic rotation of simple directed cycles -/

theorem IsCycle.rotate_one {D : Digraph V} {u v : V} {t : List V}
    (hc : D.IsCycle (u :: v :: t)) : D.IsCycle (v :: (t ++ [u])) := by
  obtain ⟨hnd, hw⟩ := hc
  rw [List.nodup_cons] at hnd
  obtain ⟨hu_not, hnd_vt⟩ := hnd
  rw [List.nodup_cons] at hnd_vt
  obtain ⟨hv_not, hnd_t⟩ := hnd_vt
  simp only [List.mem_cons, not_or] at hu_not
  refine ⟨?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hv_not, fun h => hu_not.1 h.symm⟩
    · rw [List.nodup_append]
      refine ⟨hnd_t, List.nodup_singleton u, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb; subst hab
      exact hu_not.2 ha
  · simp only [List.cons_append, IsWalk] at hw
    have hstep : D.IsWalk u v [v] := ⟨hw.1, rfl⟩
    simpa [List.append_assoc] using hw.2.append hstep

/-- Any vertex `y` on a simple directed cycle `c` can be rotated to the head of `c` without
changing the underlying set of vertices. -/
theorem IsCycle.rotate_to_head {D : Digraph V} {c : List V} (hc : D.IsCycle c)
    {y : V} (hy : y ∈ c) :
    ∃ t : List V, D.IsCycle (y :: t) ∧ (∀ z, z ∈ y :: t ↔ z ∈ c) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
  induction a generalizing b with
  | nil =>
    exact ⟨b, hc, fun _ => Iff.rfl⟩
  | cons u a' ih =>
    cases a' with
    | nil =>
      have hc' : D.IsCycle (u :: y :: b) := hc
      have hrot := hc'.rotate_one
      refine ⟨b ++ [u], hrot, ?_⟩
      intro z
      change z ∈ y :: (b ++ [u]) ↔ z ∈ u :: y :: b
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      tauto
    | cons w ws =>
      have hc' : D.IsCycle (u :: w :: (ws ++ y :: b)) := hc
      have hrot := hc'.rotate_one
      have hrewrite : ws ++ (y :: b) ++ [u] = ws ++ y :: (b ++ [u]) := by
        simp [List.append_assoc]
      rw [hrewrite] at hrot
      have hy_mem : y ∈ w :: (ws ++ y :: (b ++ [u])) :=
        List.mem_cons_of_mem w (List.mem_append_right ws (List.mem_cons_self ..))
      obtain ⟨t, ht_cyc, ht_mem⟩ := ih (b := b ++ [u]) hrot hy_mem
      refine ⟨t, ht_cyc, ?_⟩
      intro z
      rw [ht_mem]
      change z ∈ w :: (ws ++ y :: (b ++ [u])) ↔ z ∈ u :: w :: (ws ++ y :: b)
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      tauto

/-! ### Non-digon arc contraction preserving exact vertex out-degrees -/

/-- Contract a non-digon arc `x → y` (`¬ D.Adj y x`) into `y` on `{v : V // v ≠ x}`, redirecting
incoming arcs of `x` to `y` and keeping only `y`'s outgoing arcs. -/
def contractArc (D : Digraph V) (x y : V) : Digraph {v : V // v ≠ x} where
  Adj u w := u ≠ w ∧ (D.Adj u.1 w.1 ∨ (w.1 = y ∧ D.Adj u.1 x))
  loopless _ h := h.1 rfl

theorem outDegree_contractArc [Fintype V] (D : Digraph V) {x y : V}
    (hxy : D.Adj x y) (hnyx : ¬ D.Adj y x)
    (hnocommon : ∀ w : V, ¬ (D.Adj w x ∧ D.Adj w y))
    (u : {v : V // v ≠ x}) :
    (D.contractArc x y).outDegree u = D.outDegree u.1 := by
  have hyx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
  by_cases huy : u.1 = y
  · simp only [outDegree]
    refine Finset.card_bij (fun (w : {v : V // v ≠ x}) _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_outNeighbors] at hw ⊢
      rcases hw.2 with hadj | ⟨_, hadjx⟩
      · exact hadj
      · rw [huy] at hadjx; exact False.elim (hnyx hadjx)
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro z hz
      rw [mem_outNeighbors] at hz
      have hzx : z ≠ x := by rintro rfl; rw [huy] at hz; exact hnyx hz
      refine ⟨⟨z, hzx⟩, ?_, rfl⟩
      rw [mem_outNeighbors]
      refine ⟨?_, Or.inl hz⟩
      intro heq
      have huz : u.1 = z := congrArg Subtype.val heq
      rw [huz] at hz; exact D.loopless z hz
  · by_cases hux : D.Adj u.1 x
    · have hnuy : ¬ D.Adj u.1 y := fun huy_adj => hnocommon u.1 ⟨hux, huy_adj⟩
      simp only [outDegree]
      let f : {v : V // v ≠ x} → V := fun w => if w.1 = y then x else w.1
      refine Finset.card_bij (fun (w : {v : V // v ≠ x}) _ => f w) ?_ ?_ ?_
      · intro w hw
        rw [mem_outNeighbors] at hw ⊢
        dsimp [f]
        split_ifs with hwy
        · exact hux
        · rcases hw.2 with hadj | ⟨hwy', _⟩
          · exact hadj
          · exact False.elim (hwy hwy')
      · intro w₁ _ w₂ _ hfeq
        dsimp [f] at hfeq
        split_ifs at hfeq with h1 h2 h2
        · exact Subtype.ext (h1.trans h2.symm)
        · exfalso; exact w₂.2 hfeq.symm
        · exfalso; exact w₁.2 hfeq
        · exact Subtype.ext hfeq
      · intro z hz
        rw [mem_outNeighbors] at hz
        by_cases hzx : z = x
        · subst hzx
          refine ⟨⟨y, hyx⟩, ?_, by simp [f]⟩
          rw [mem_outNeighbors]
          exact ⟨fun heq => huy (congrArg Subtype.val heq), Or.inr ⟨rfl, hux⟩⟩
        · have hzy : z ≠ y := by rintro rfl; exact hnuy hz
          refine ⟨⟨z, hzx⟩, ?_, by simp [f, hzy]⟩
          rw [mem_outNeighbors]
          refine ⟨?_, Or.inl hz⟩
          intro heq
          have huz : u.1 = z := congrArg Subtype.val heq
          rw [huz] at hz; exact D.loopless z hz
    · simp only [outDegree]
      refine Finset.card_bij (fun (w : {v : V // v ≠ x}) _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [mem_outNeighbors] at hw ⊢
        rcases hw.2 with hadj | ⟨_, hadjx⟩
        · exact hadj
        · exact False.elim (hux hadjx)
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro z hz
        rw [mem_outNeighbors] at hz
        have hzx : z ≠ x := by rintro rfl; exact hux hz
        refine ⟨⟨z, hzx⟩, ?_, rfl⟩
        rw [mem_outNeighbors]
        refine ⟨?_, Or.inl hz⟩
        intro heq
        have huz : u.1 = z := congrArg Subtype.val heq
        rw [huz] at hz; exact D.loopless z hz

private theorem lift_walk_avoid_y {D : Digraph V} {x y : V} :
    ∀ {l : List {v : V // v ≠ x}} {a b : {v : V // v ≠ x}},
      (∀ z ∈ l, z.1 ≠ y) → (D.contractArc x y).IsWalk a b l →
      D.IsWalk a.1 b.1 (l.map Subtype.val)
  | [], a, b, _, hw => by
    simp only [IsWalk] at hw
    exact congrArg Subtype.val hw
  | w :: l, a, b, hny, hw => by
    have hwy : w.1 ≠ y := hny w (List.mem_cons_self ..)
    have hadj : D.Adj a.1 w.1 := by
      rcases hw.1.2 with h | ⟨h, _⟩
      · exact h
      · exact False.elim (hwy h)
    exact ⟨hadj, lift_walk_avoid_y (fun z hz => hny z (List.mem_cons_of_mem _ hz)) hw.2⟩

/-- Every single simple cycle `c` in `D.contractArc x y` lifts to a simple cycle `c'` in `D` whose
vertices lie in `{w.1 | w ∈ c} ∪ (if y' ∈ c then {x} else ∅)`. -/
theorem exists_lift_isCycle_contractArc (D : Digraph V) {x y : V}
    (hxy : D.Adj x y) :
    ∀ {c : List {v : V // v ≠ x}}, (D.contractArc x y).IsCycle c →
      ∃ c' : List V, D.IsCycle c' ∧
        ∀ v ∈ c', (∃ w ∈ c, w.1 = v) ∨ (v = x ∧ ∃ w ∈ c, w.1 = y) := by
  have hyx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
  let y' : {v : V // v ≠ x} := ⟨y, hyx⟩
  intro c hc
  by_cases hyc : y' ∈ c
  · obtain ⟨t, hrot, hmem⟩ := hc.rotate_to_head hyc
    have ht_ne : t ≠ [] := by
      have hlen := hrot.two_le_length
      cases t with
      | nil => simp at hlen
      | cons _ _ => exact List.cons_ne_nil _ _
    obtain ⟨hnd, hw⟩ := hrot
    rw [List.nodup_cons] at hnd
    obtain ⟨hy_not_t, hnd_t⟩ := hnd
    have hny_t : ∀ z ∈ t, z.1 ≠ y := by
      intro z hz hzy
      have hzeq : z = y' := Subtype.ext hzy
      exact hy_not_t (hzeq ▸ hz)
    let p : {v : V // v ≠ x} := t.getLast ht_ne
    have hw_split : (D.contractArc x y).IsWalk y' p t ∧
        (D.contractArc x y).IsWalk p y' [y'] := by
      obtain ⟨mid, hw1, hw2⟩ := hw.split (l₁ := t) (l₂ := [y'])
      have hmid : mid = p := (hw1.getLast_eq ht_ne).symm
      subst hmid
      exact ⟨hw1, hw2⟩
    have hw_D_t : D.IsWalk y p.1 (t.map Subtype.val) :=
      lift_walk_avoid_y hny_t hw_split.1
    by_cases hpy : D.Adj p.1 y
    · refine ⟨y :: t.map Subtype.val, ?_, ?_⟩
      · refine ⟨?_, hw_D_t.append ⟨hpy, rfl⟩⟩
        rw [List.nodup_cons]
        refine ⟨?_, hnd_t.map Subtype.val_injective⟩
        rw [List.mem_map]; rintro ⟨z, hzt, hzy⟩; exact hny_t z hzt hzy
      · intro v hv
        rw [List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact Or.inl ⟨y', hyc, rfl⟩
        · rw [List.mem_map] at hv
          obtain ⟨w, hwt, rfl⟩ := hv
          exact Or.inl ⟨w, (hmem w).mp (List.mem_cons_of_mem _ hwt), rfl⟩
    · have hpx : D.Adj p.1 x := by
        rcases hw_split.2.1.2 with hadj | ⟨_, hadjx⟩
        · exact False.elim (hpy hadj)
        · exact hadjx
      refine ⟨y :: (t.map Subtype.val ++ [x]), ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
            refine ⟨?_, hyx⟩
            rintro ⟨z, hzt, hzy⟩; exact hny_t z hzt hzy
          · rw [List.nodup_append]
            refine ⟨hnd_t.map Subtype.val_injective, List.nodup_singleton x, ?_⟩
            intro a ha b hb hab
            rw [List.mem_singleton] at hb; subst hb; subst hab
            rw [List.mem_map] at ha; obtain ⟨z, _, hzx⟩ := ha
            exact z.2 hzx
        · have hclose : D.IsWalk p.1 y [x, y] := ⟨hpx, hxy, rfl⟩
          simpa [List.append_assoc] using hw_D_t.append hclose
      · intro v hv
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | ⟨w, hwt, rfl⟩ | rfl
        · exact Or.inl ⟨y', hyc, rfl⟩
        · exact Or.inl ⟨w, (hmem w).mp (List.mem_cons_of_mem _ hwt), rfl⟩
        · exact Or.inr ⟨rfl, y', hyc, rfl⟩
  · have hny_c : ∀ z ∈ c, z.1 ≠ y := by
      intro z hz hzy
      have hzeq : z = y' := Subtype.ext hzy
      exact hyc (hzeq ▸ hz)
    cases c with
    | nil => exact False.elim hc
    | cons u₀ t =>
      obtain ⟨hnd, hw⟩ := hc
      have hny_tu : ∀ z ∈ t ++ [u₀], z.1 ≠ y := by
        intro z hz
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hzt | hzu₀
        · exact hny_c z (List.mem_cons_of_mem _ hzt)
        · rw [hzu₀]; exact hny_c u₀ (List.mem_cons_self ..)
      refine ⟨(u₀ :: t).map Subtype.val, ?_, ?_⟩
      · refine ⟨hnd.map Subtype.val_injective, ?_⟩
        simpa [List.map_append] using lift_walk_avoid_y hny_tu hw
      · intro v hv
        rw [List.mem_map] at hv
        obtain ⟨w, hwc, rfl⟩ := hv
        exact Or.inl ⟨w, hwc, rfl⟩

/-- Every family of `k` pairwise vertex-disjoint cycles in `D.contractArc x y` lifts to `k`
pairwise vertex-disjoint cycles in `D`. -/
theorem HasDisjointCycles.of_contractArc {D : Digraph V} {x y : V}
    (hxy : D.Adj x y) {k : ℕ}
    (h : (D.contractArc x y).HasDisjointCycles k) : D.HasDisjointCycles k := by
  obtain ⟨cs, hlen, hcyc, hpw⟩ := h
  have hlift : ∀ c, (D.contractArc x y).IsCycle c →
      ∃ c' : List V, D.IsCycle c' ∧
        ∀ v ∈ c', (∃ w ∈ c, w.1 = v) ∨ (v = x ∧ ∃ w ∈ c, w.1 = y) :=
    fun c hc => D.exists_lift_isCycle_contractArc hxy hc
  let liftFn : List {v : V // v ≠ x} → List V := fun c =>
    if hc : (D.contractArc x y).IsCycle c then Classical.choose (hlift c hc) else []
  have hlift_spec : ∀ c ∈ cs, D.IsCycle (liftFn c) ∧
      ∀ v ∈ liftFn c, (∃ w ∈ c, w.1 = v) ∨ (v = x ∧ ∃ w ∈ c, w.1 = y) := by
    intro c hc
    have hcc := hcyc c hc
    have hfn : liftFn c = Classical.choose (hlift c hcc) := by simp [liftFn, hcc]
    rw [hfn]
    exact Classical.choose_spec (hlift c hcc)
  refine ⟨cs.map liftFn, by simp [hlen], ?_, ?_⟩
  · intro c' hc'
    rw [List.mem_map] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    exact (hlift_spec c hc).1
  · rw [List.pairwise_map, List.pairwise_iff_get]
    rw [List.pairwise_iff_get] at hpw
    intro i j hij v hvi hvj
    have hci : cs[i.1] ∈ cs := List.getElem_mem ..
    have hcj : cs[j.1] ∈ cs := List.getElem_mem ..
    have hdisj := hpw i j hij
    have hi_mem := (hlift_spec cs[i.1] hci).2 v hvi
    have hj_mem := (hlift_spec cs[j.1] hcj).2 v hvj
    rcases hi_mem with ⟨wi, hwi, rfl⟩ | ⟨rfl, wi, hwi, hwiy⟩
    · rcases hj_mem with ⟨wj, hwj, hwjeq⟩ | ⟨hvx, _⟩
      · have : wi = wj := Subtype.ext hwjeq.symm
        subst this
        exact hdisj hwi hwj
      · exact wi.2 hvx
    · rcases hj_mem with ⟨wj, _, hwjx⟩ | ⟨_, wj, hwj, hwjy⟩
      · exact wj.2 hwjx
      · have : wi = wj := Subtype.ext (hwiy.trans hwjy.symm)
        subst this
        exact hdisj hwi hwj

end Digraph

/-! ### Self-contained Turán / Caro–Wei independence number bound -/

/-- For any symmetric irreflexive relation `sim : V → V → Prop`, if
`|W|² > a * (|W| + ∑ u ∈ W, deg_W(u))`, then `W` contains a `sim`-independent subset `I ⊆ W` of
cardinality `a + 1`. -/
theorem exists_indep_of_card_sq_gt {V : Type*}
    (sim : V → V → Prop) [∀ u, DecidablePred (sim u)]
    (hirrefl : ∀ x, ¬ sim x x) (hsim : ∀ x y, sim x y → sim y x) :
    ∀ (a : ℕ) (W : Finset V),
      a * (W.card + ∑ u ∈ W, (W.filter (sim u)).card) < W.card ^ 2 →
      ∃ I : Finset V, I ⊆ W ∧ I.card = a + 1 ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ sim u v := by
  let deg : Finset V → V → ℕ := fun S u => (S.filter (sim u)).card
  let rel : V → V → Prop := fun u v => u = v ∨ sim u v
  have hrow : ∀ (S : Finset V), ∀ u ∈ S,
      1 + deg S u = ∑ v ∈ S, if rel u v then 1 else 0 := by
    intro S u hu
    rw [← Finset.add_sum_erase S _ hu]
    simp only [rel, true_or, ↓reduceIte]
    congr 1
    have heq1 : S.filter (sim u) = (S.erase u).filter (sim u) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨hzS, hzs⟩ => ⟨⟨?_, hzS⟩, hzs⟩, fun ⟨⟨_, hzS⟩, hzs⟩ => ⟨hzS, hzs⟩⟩
      rintro rfl; exact hirrefl z hzs
    have heq2 : (S.erase u).filter (fun x => u = x ∨ sim u x) = (S.erase u).filter (sim u) := by
      refine Finset.filter_congr ?_
      intro x hx
      have hne : u ≠ x := (Finset.mem_erase.mp hx).1.symm
      simp [hne]
    change (S.filter (sim u)).card = ∑ v ∈ S.erase u, if u = v ∨ sim u v then 1 else 0
    rw [heq1, ← heq2, Finset.sum_boole]
    simp
  have htot_eq : ∀ S : Finset V,
      S.card + ∑ u ∈ S, deg S u = ∑ u ∈ S, ∑ v ∈ S, if rel u v then 1 else 0 := by
    intro S
    calc
      S.card + ∑ u ∈ S, deg S u = ∑ u ∈ S, (1 + deg S u) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ u ∈ S, ∑ v ∈ S, if rel u v then 1 else 0 :=
        Finset.sum_congr rfl (hrow S)
  intro a
  induction a with
  | zero =>
    intro W hgt
    have hpos : 0 < W.card := by
      by_contra h0; have : W.card = 0 := by omega
      rw [this] at hgt; simp at hgt
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    refine ⟨{u}, Finset.singleton_subset_iff.mpr hu, Finset.card_singleton u, ?_⟩
    intro x hx y hy hne
    rw [Finset.mem_singleton] at hx hy
    exact False.elim (hne (hx.trans hy.symm))
  | succ a ih =>
    intro W hgt
    change (a + 1) * (W.card + ∑ u ∈ W, deg W u) < W.card ^ 2 at hgt
    have hW_pos : 0 < W.card := by
      by_contra h0; have : W.card = 0 := by omega
      rw [this] at hgt; simp at hgt
    obtain ⟨u₀, hu₀W, hu₀_min⟩ :=
      W.exists_min_image (fun u => 1 + deg W u) (Finset.card_pos.mp hW_pos)
    let d₀ : ℕ := 1 + deg W u₀
    have hsum_ge : W.card * d₀ ≤ W.card + ∑ u ∈ W, deg W u := by
      calc
        W.card * d₀ = ∑ _u ∈ W, d₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ W, (1 + deg W u) := Finset.sum_le_sum (fun u hu => hu₀_min u hu)
        _ = W.card + ∑ u ∈ W, deg W u := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    let B : Finset V := W.filter (rel u₀)
    let W' : Finset V := W.filter (fun v => ¬ rel u₀ v)
    have hdisj : Disjoint W' B := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; exact h1 h2
    have hunion : W' ∪ B = W := by
      rw [Finset.union_comm]
      exact Finset.filter_union_filter_not_eq (rel u₀) W
    have hB_card : B.card = d₀ := by
      have hsum_B : (∑ v ∈ W, if rel u₀ v then 1 else 0) = B.card := by
        rw [Finset.sum_boole]; simp [B]
      rw [← hsum_B, ← hrow W u₀ hu₀W]
    have hd₀_le : d₀ ≤ W.card := by
      rw [← hB_card]; exact Finset.card_le_card (Finset.filter_subset _ W)
    have hW'_card : W'.card = W.card - d₀ := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, hB_card] at this
      omega
    have htot_split :
        (W'.card + ∑ u ∈ W', deg W' u) + d₀ ^ 2 ≤ W.card + ∑ u ∈ W, deg W u := by
      rw [htot_eq W', htot_eq W, ← hunion, Finset.sum_union hdisj]
      have hleft : (∑ u ∈ W', ∑ v ∈ W', if rel u v then 1 else 0) ≤
          ∑ u ∈ W', ∑ v ∈ W' ∪ B, if rel u v then 1 else 0 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.sum_union hdisj]
        omega
      have hright : d₀ ^ 2 ≤ ∑ u ∈ B, ∑ v ∈ W' ∪ B, if rel u v then 1 else 0 := by
        rw [hunion]
        calc
          d₀ ^ 2 = B.card * d₀ := by rw [hB_card]; ring
          _ = ∑ _u ∈ B, d₀ := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ B, (1 + deg W u) :=
            Finset.sum_le_sum (fun u hu => hu₀_min u (Finset.mem_of_mem_filter u hu))
          _ = ∑ u ∈ B, ∑ v ∈ W, if rel u v then 1 else 0 :=
            Finset.sum_congr rfl (fun u hu => hrow W u (Finset.mem_of_mem_filter u hu))
      linarith
    have hgt' : a * (W'.card + ∑ u ∈ W', deg W' u) < W'.card ^ 2 := by
      let T : ℕ := W.card + ∑ u ∈ W, deg W u
      let T' : ℕ := W'.card + ∑ u ∈ W', deg W' u
      change (a + 1) * T < W.card ^ 2 at hgt
      change T' + d₀ ^ 2 ≤ T at htot_split
      change a * T' < W'.card ^ 2
      have h_int : ((a : ℤ) + 1) * ((a : ℤ) * (T' : ℤ)) <
          ((a : ℤ) + 1) * (((W.card : ℤ) - (d₀ : ℤ)) ^ 2) := by
        have h1 : (T' : ℤ) ≤ (T : ℤ) - (d₀ : ℤ) ^ 2 := by
          have : (T' : ℤ) + (d₀ : ℤ) ^ 2 ≤ (T : ℤ) := by exact_mod_cast htot_split
          linarith
        have h2 : ((a : ℤ) + 1) * (T : ℤ) ≤ (W.card : ℤ) ^ 2 - 1 := by
          have : ((a : ℤ) + 1) * (T : ℤ) < (W.card : ℤ) ^ 2 := by exact_mod_cast hgt
          linarith
        have ha_nn : 0 ≤ (a : ℤ) := Nat.cast_nonneg a
        have ha1_nn : 0 ≤ (a : ℤ) + 1 := by positivity
        have hstep1 : ((a : ℤ) + 1) * ((a : ℤ) * (T' : ℤ)) ≤
            (a : ℤ) * (((a : ℤ) + 1) * (T : ℤ)) - ((a : ℤ) + 1) * (a : ℤ) * (d₀ : ℤ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha1_nn ha_nn)
          linarith
        have hstep2 : (a : ℤ) * (((a : ℤ) + 1) * (T : ℤ)) ≤
            (a : ℤ) * ((W.card : ℤ) ^ 2 - 1) :=
          mul_le_mul_of_nonneg_left h2 ha_nn
        have hid : ((a : ℤ) + 1) * (((W.card : ℤ) - (d₀ : ℤ)) ^ 2) -
            ((a : ℤ) * ((W.card : ℤ) ^ 2 - 1) - ((a : ℤ) + 1) * (a : ℤ) * (d₀ : ℤ) ^ 2) =
            ((W.card : ℤ) - ((a : ℤ) + 1) * (d₀ : ℤ)) ^ 2 + (a : ℤ) := by ring
        have hsq : 0 ≤ ((W.card : ℤ) - ((a : ℤ) + 1) * (d₀ : ℤ)) ^ 2 := sq_nonneg _
        rcases eq_or_lt_of_le ha_nn with ha0 | hapos
        · rw [← ha0]; simp
          have : 1 * (T : ℤ) < (W.card : ℤ) ^ 2 := by simpa [← ha0] using (show ((a : ℤ) + 1) * (T : ℤ) < (W.card : ℤ) ^ 2 by exact_mod_cast hgt)
          have hsum_z : (W.card : ℤ) * (d₀ : ℤ) ≤ (T : ℤ) := by exact_mod_cast hsum_ge
          have hW_pos_z : (0 : ℤ) < (W.card : ℤ) := by exact_mod_cast hW_pos
          have hd_lt : (d₀ : ℤ) < (W.card : ℤ) := by nlinarith
          have hsub_pos : (0 : ℤ) < (W.card : ℤ) - (d₀ : ℤ) := by linarith
          positivity
        · linarith
      have hW'_int : ((W'.card : ℤ)) = (W.card : ℤ) - (d₀ : ℤ) := by omega
      rw [← hW'_int] at h_int
      have ha1_pos : (0 : ℤ) < (a : ℤ) + 1 := by positivity
      have h_lt_int : (a : ℤ) * (T' : ℤ) < (W'.card : ℤ) ^ 2 :=
        lt_of_mul_lt_mul_left h_int ha1_pos.le
      exact_mod_cast h_lt_int
    obtain ⟨I', hI'_sub, hI'_card, hI'_ind⟩ := ih W' hgt'
    have hu₀_not_I' : u₀ ∉ I' := by
      intro hu₀I
      exact (Finset.mem_filter.mp (hI'_sub hu₀I)).2 (Or.inl rfl)
    refine ⟨insert u₀ I', ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hu₀W
      · exact Finset.mem_of_mem_filter x (hI'_sub hx)
    · rw [Finset.card_insert_of_notMem hu₀_not_I', hI'_card]
    · intro x hx y hy hne hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact hne rfl
        · exact (Finset.mem_filter.mp (hI'_sub hy)).2 (Or.inr hxy)
      · rcases hy with rfl | hy
        · exact (Finset.mem_filter.mp (hI'_sub hx)).2 (Or.inr (hsim x y hxy))
        · exact hI'_ind x hx y hy hne hxy

/-! ### Maximal disjoint `2`-cycle packing and minimum-counterexample order bounds -/

/-- In any finite digraph `D` without `k` disjoint cycles (`1 ≤ k`), there exists a maximal vertex
set `S : Finset V` decomposing into `s ≤ k - 1` pairwise disjoint `2`-cycles such that `V \ S`
induces an oriented subdigraph (no `2`-cycles). -/
theorem exists_maximal_digon_packing {V : Type*} [Fintype V]
    (D : Digraph V) {k : ℕ} (hk : 1 ≤ k) (hno : ¬ D.HasDisjointCycles k) :
    ∃ (s : ℕ) (S : Finset V),
      s ≤ k - 1 ∧ S.card = 2 * s ∧
      (D.induce (· ∈ S)).HasDisjointCycles s ∧
      (∀ u w : V, u ∉ S → w ∉ S → D.Adj u w → ¬ D.Adj w u) := by
  suffices haux : ∀ (budget : ℕ) (S : Finset V) (s : ℕ),
      Fintype.card V - S.card ≤ budget →
      S.card = 2 * s →
      (D.induce (· ∈ S)).HasDisjointCycles s →
      ∃ (s' : ℕ) (S' : Finset V),
        s' ≤ k - 1 ∧ S'.card = 2 * s' ∧
        (D.induce (· ∈ S')).HasDisjointCycles s' ∧
        (∀ u w : V, u ∉ S' → w ∉ S' → D.Adj u w → ¬ D.Adj w u) by
    exact haux (Fintype.card V) ∅ 0 (by simp) (by simp) (Digraph.hasDisjointCycles_zero _)
  intro budget
  induction budget with
  | zero =>
    intro S s hbud hcard hcyc
    have hall : ∀ u : V, u ∈ S := by
      intro u; by_contra hu
      have hlt : S.card < Fintype.card V := Finset.card_lt_card
        (Finset.ssubset_univ_iff.mpr fun h => hu (h ▸ Finset.mem_univ u))
      omega
    have hs_lt : s < k := by
      by_contra hge; push Not at hge
      exact hno ((hcyc.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)).mono_k hge)
    exact ⟨s, S, by omega, hcard, hcyc, fun u _ hu => False.elim (hu (hall u))⟩
  | succ budget ih =>
    intro S s hbud hcard hcyc
    by_cases hex : ∃ u w : V, u ∉ S ∧ w ∉ S ∧ D.Adj u w ∧ D.Adj w u
    · obtain ⟨u, w, huS, hwS, huw, hwu⟩ := hex
      have hu_ne_w : u ≠ w := fun h => D.loopless u (h ▸ huw)
      let S' : Finset V := insert u (insert w S)
      have hS'_card : S'.card = S.card + 2 := by
        have hu_not : u ∉ insert w S := by simp [hu_ne_w, huS]
        rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hwS]
      have hS'_le : S'.card ≤ Fintype.card V := Finset.card_le_univ S'
      have hcyc' : (D.induce (· ∈ S')).HasDisjointCycles (s + 1) := by
        let u' : {v : V // v ∈ S'} := ⟨u, by simp [S']⟩
        let w' : {v : V // v ∈ S'} := ⟨w, by simp [S']⟩
        have hc₂ : (D.induce (· ∈ S')).IsCycle [u', w'] :=
          ⟨by simp [u', w', Subtype.ext_iff, hu_ne_w], huw, hwu, rfl⟩
        let P_old : {v : V // v ∈ S'} → Prop := fun z => z.1 ∈ S
        have hP_avoid : ∀ z ∈ ([u', w'] : List {v : V // v ∈ S'}), ¬ P_old z := by
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact huS
          · exact hwS
        have hlift_old : ((D.induce (· ∈ S')).induce P_old).HasDisjointCycles s :=
          hcyc.map_injective
            (fun z => ⟨⟨z.1, by simp [S', z.2]⟩, z.2⟩)
            (fun a b h => Subtype.ext (congrArg (fun x => x.1.1) h))
            (fun _ _ h => h)
        exact Digraph.HasDisjointCycles.cons_of_disjoint hc₂ hP_avoid hlift_old
      exact ih S' (s + 1) (by omega) (by omega) hcyc'
    · push Not at hex
      have hs_lt : s < k := by
        by_contra hge; push Not at hge
        exact hno ((hcyc.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)).mono_k hge)
      exact ⟨s, S, by omega, hcard, hcyc, hex⟩

/-- Pairwise digon-free arc upper bound on a subset `U : Finset V`: if `U` contains no `2`-cycles,
then `2 * ∑ u ∈ U, |N⁺(u) ∩ U| ≤ |U| * (|U| - 1)`. -/
theorem two_mul_sum_arcs_le_of_no_digon {V : Type*} [Fintype V]
    (D : Digraph V) (U : Finset V)
    (hno2 : ∀ u ∈ U, ∀ w ∈ U, D.Adj u w → ¬ D.Adj w u) :
    2 * (∑ u ∈ U, (U.filter (fun w => D.Adj u w)).card) ≤ U.card * (U.card - 1) := by
  let A : Finset (V × V) := (U ×ˢ U).filter (fun p => D.Adj p.1 p.2)
  let A_rev : Finset (V × V) := (U ×ˢ U).filter (fun p => D.Adj p.2 p.1)
  let offDiag : Finset (V × V) := U.offDiag
  have hA_card : A.card = ∑ u ∈ U, (U.filter (fun w => D.Adj u w)).card := by
    simp only [A, Finset.card_filter, Finset.sum_product]
  have hA_rev_card : A_rev.card = A.card := by
    refine Finset.card_bij (fun (p : V × V) _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A_rev, A, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by simp⟩
      simp only [A_rev, A, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hdisj : Disjoint A A_rev := by
    rw [Finset.disjoint_filter]
    intro p hp h1 h2
    rw [Finset.mem_product] at hp
    exact hno2 p.1 hp.1 p.2 hp.2 h1 h2
  have hsub : A ∪ A_rev ⊆ offDiag := by
    intro p hp
    rw [Finset.mem_union] at hp
    simp only [offDiag, Finset.mem_offDiag, A, A_rev, Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨hu, hw⟩, hadj⟩ | ⟨⟨hu, hw⟩, hadj⟩
    · exact ⟨hu, hw, fun heq => D.loopless p.1 (heq ▸ hadj)⟩
    · exact ⟨hu, hw, fun heq => D.loopless p.1 (heq ▸ hadj)⟩
  have hoff_card : offDiag.card = U.card * (U.card - 1) := by
    rw [Finset.offDiag_card]
    cases U.card with
    | zero => simp
    | succ m =>
      have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        calc (m + 1) * (m + 1) - (m + 1) = (m + 1) * m + (m + 1) - (m + 1) := by ring_nf
          _ = (m + 1) * m := Nat.add_sub_cancel _ _
      simpa using this
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hA_rev_card, hoff_card, hA_card] at hle
  omega

/-- Extract a minimum-order `r`-out-regular counterexample on `Fin n` without leaking `Nat.find`
into the type of `Fin n`. -/
theorem exists_minOrder_outRegular_counterexample {k r : ℕ}
    (hnot : ¬ ValidOutDegreeThreshold k r) :
    ∃ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
      (∀ v, D.outDegree v = r) ∧
      ¬ D.HasDisjointCycles k ∧
      (∀ m : ℕ, 0 < m → m < n → ∀ D' : Digraph (Fin m),
        (∀ v, r ≤ D'.outDegree v) → D'.HasDisjointCycles k) := by
  have hex_ce : ∃ n : ℕ, 0 < n ∧ ∃ D : Digraph (Fin n),
      (∀ v, r ≤ D.outDegree v) ∧ ¬ D.HasDisjointCycles k := by
    unfold ValidOutDegreeThreshold at hnot
    push Not at hnot
    obtain ⟨n, hn, D, hd, hno⟩ := hnot
    exact ⟨n, hn, D, hd, hno⟩
  obtain ⟨n, hn_eq⟩ : ∃ n, n = Nat.find hex_ce := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex_ce
  rw [← hn_eq] at hspec
  obtain ⟨hn_pos, D₀, hd₀, hno₀⟩ := hspec
  have hmin : ∀ m : ℕ, 0 < m → m < n → ∀ D' : Digraph (Fin m),
      (∀ v, r ≤ D'.outDegree v) → D'.HasDisjointCycles k := by
    intro m hm_pos hm_lt D' hd'
    by_contra hno'
    rw [hn_eq] at hm_lt
    exact Nat.find_min hex_ce hm_lt ⟨hm_pos, D', hd', hno'⟩
  clear hn_eq hex_ce
  obtain ⟨D, hsub, hreg⟩ := D₀.exists_outRegular_subdigraph hd₀
  have hno : ¬ D.HasDisjointCycles k := fun h =>
    hno₀ (h.map_injective id Function.injective_id (fun _ _ huv => hsub _ _ huv))
  exact ⟨n, hn_pos, D, hreg, hno, hmin⟩

theorem inDegree_pos_and_common_inNeighbor {k r n : ℕ} (hn_pos : 0 < n)
    (hr_pos : 1 ≤ r) (D : Digraph (Fin n))
    (hreg : ∀ v, D.outDegree v = r) (hno : ¬ D.HasDisjointCycles k)
    (hmin : ∀ m : ℕ, 0 < m → m < n → ∀ D' : Digraph (Fin m),
      (∀ v, r ≤ D'.outDegree v) → D'.HasDisjointCycles k) :
    (∀ v : Fin n, 0 < D.inDegree v) ∧
    (∀ x y : Fin n, D.Adj x y → ¬ D.Adj y x → ∃ w : Fin n, D.Adj w x ∧ D.Adj w y) := by
  have hn_ge_r1 : r + 1 ≤ n := by
    let v₀ : Fin n := ⟨0, hn_pos⟩
    have := D.outDegree_le_card_sub_one v₀
    rw [hreg v₀, Fintype.card_fin] at this
    omega
  refine ⟨?_, ?_⟩
  · intro v
    by_contra h0
    have hin0 : D.inDegree v = 0 := by omega
    have hno_in : ∀ u : Fin n, ¬ D.Adj u v := by
      intro u huv
      have : 0 < (D.inNeighbors v).card := Finset.card_pos.mpr ⟨u, D.mem_inNeighbors.mpr huv⟩
      rw [← Digraph.inDegree, hin0] at this; omega
    let D' := D.induce (· ≠ v)
    have hcard_D' : Fintype.card {u : Fin n // u ≠ v} = n - 1 := by
      simp [Fintype.card_subtype_compl]
    let e := (Fintype.equivFin {u : Fin n // u ≠ v}).trans (finCongr hcard_D')
    have hd' : ∀ w : Fin (n - 1), r ≤ (D'.mapEquiv e).outDegree w := by
      intro w
      rw [D'.outDegree_mapEquiv e w]
      let u := e.symm w
      have heq_deg : D'.outDegree u = D.outDegree u.1 := by
        simp only [Digraph.outDegree]
        refine Finset.card_bij (fun (z : {x : Fin n // x ≠ v}) _ => z.1) ?_ ?_ ?_
        · intro z hz
          exact D.mem_outNeighbors.mpr (D'.mem_outNeighbors.mp hz)
        · intro z₁ _ z₂ _ h; exact Subtype.ext h
        · intro z hz
          have hadj := D.mem_outNeighbors.mp hz
          refine ⟨⟨z, fun h => hno_in u.1 (h ▸ hadj)⟩, D'.mem_outNeighbors.mpr hadj, rfl⟩
      rw [heq_deg, hreg u.1]
    have hcyc' := hmin (n - 1) (by omega) (by omega) (D'.mapEquiv e) hd'
    rw [Digraph.mapEquiv_hasDisjointCycles_iff] at hcyc'
    exact hno (hcyc'.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h))
  · intro x y hxy hnyx
    by_contra hnocom
    push Not at hnocom
    let D' := D.contractArc x y
    have hcard_D' : Fintype.card {u : Fin n // u ≠ x} = n - 1 := by
      simp [Fintype.card_subtype_compl]
    let e := (Fintype.equivFin {u : Fin n // u ≠ x}).trans (finCongr hcard_D')
    have hd' : ∀ w : Fin (n - 1), r ≤ (D'.mapEquiv e).outDegree w := by
      intro w
      rw [D'.outDegree_mapEquiv e w]
      have hdeg := D.outDegree_contractArc hxy hnyx (fun z ⟨h1, h2⟩ => hnocom z h1 h2) (e.symm w)
      rw [hreg] at hdeg
      have heq_inst : D'.outDegree (e.symm w) = r := by
        dsimp only [D']
        convert hdeg
      omega
    have hcyc' := hmin (n - 1) (by omega) (by omega) (D'.mapEquiv e) hd'
    rw [Digraph.mapEquiv_hasDisjointCycles_iff] at hcyc'
    exact hno (hcyc'.of_contractArc hxy)

/-- Unconditional minimum-counterexample structure and order bounds: if
`¬ ValidOutDegreeThreshold k r` with `2 ≤ k` and `2 * k - 1 ≤ r`, there exists an `r`-out-regular
digraph `D : Digraph (Fin n)` with `¬ D.HasDisjointCycles k` and
`2 * r - 2 * k + 3 ≤ n ≤ (k - 1) * (r + 1) ^ 2`. -/
theorem exists_minCounterexample_bounds_unconditional {k r : ℕ}
    (hk : 2 ≤ k) (hr : 2 * k - 1 ≤ r) (hnot : ¬ ValidOutDegreeThreshold k r) :
    ∃ (n : ℕ) (D : Digraph (Fin n)),
      2 * r - 2 * k + 3 ≤ n ∧
      n ≤ (k - 1) * (r + 1) ^ 2 ∧
      (∀ v, D.outDegree v = r) ∧
      ¬ D.HasDisjointCycles k := by
  obtain ⟨n, hn_pos, D, hreg, hno, hmin⟩ := exists_minOrder_outRegular_counterexample hnot
  have hr_pos : 1 ≤ r := by omega
  have hn_ge_r1 : r + 1 ≤ n := by
    let v₀ : Fin n := ⟨0, hn_pos⟩
    have := D.outDegree_le_card_sub_one v₀
    rw [hreg v₀, Fintype.card_fin] at this
    omega
  obtain ⟨hin_pos, hcommon⟩ := inDegree_pos_and_common_inNeighbor hn_pos hr_pos D hreg hno hmin
  obtain ⟨s, S, hs_le, hS_card, hS_cyc, hU_no2⟩ :=
    exists_maximal_digon_packing D (by omega) hno
  have hn_low : 2 * r - 2 * k + 3 ≤ n := by
    let U : Finset (Fin n) := Finset.univ \ S
    have hU_card : U.card = n - 2 * s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hS_card]
    have hU_pos : 0 < U.card := by omega
    have hrow_lb : ∀ u ∈ U, r - 2 * s ≤ (U.filter (fun w => D.Adj u w)).card := by
      intro u _
      have hpart : (D.outNeighbors u).filter (· ∈ U) = U.filter (fun w => D.Adj u w) := by
        ext w; simp [U, and_comm]
      have hadd := Finset.card_filter_add_card_filter_not
        (s := D.outNeighbors u) (p := (· ∈ U))
      have hlost : ((D.outNeighbors u).filter (fun w => ¬ (w ∈ U))).card ≤ S.card := by
        refine Finset.card_le_card ?_
        intro w hw
        have hnotU := (Finset.mem_filter.mp hw).2
        by_contra hnotS
        exact hnotU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnotS⟩)
      rw [hpart] at hadd
      have hdeg := hreg u
      rw [Digraph.outDegree] at hdeg
      omega
    have hsum_lb : U.card * (r - 2 * s) ≤ ∑ u ∈ U, (U.filter (fun w => D.Adj u w)).card := by
      calc
        U.card * (r - 2 * s) = ∑ _u ∈ U, (r - 2 * s) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ U, (U.filter (fun w => D.Adj u w)).card := Finset.sum_le_sum hrow_lb
    have harcs_ub := two_mul_sum_arcs_le_of_no_digon D U
      (fun u hu w hw => hU_no2 u w (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hw).2)
    have hdiv : 2 * (r - 2 * s) ≤ U.card - 1 := by nlinarith
    omega
  have hn_high : n ≤ (k - 1) * (r + 1) ^ 2 := by
    by_contra hgt_n
    push Not at hgt_n
    let outS : Finset (Fin n) := S.biUnion (fun z => D.outNeighbors z)
    let B_bad : Finset (Fin n) := S ∪ outS
    let W : Finset (Fin n) := Finset.univ \ B_bad
    have hS_sub_outS : S ⊆ outS := by
      obtain ⟨cs, hlen, hcyc_cs, hpw_cs⟩ := hS_cyc
      have hflat_nd : cs.flatten.Nodup :=
        List.nodup_flatten.mpr ⟨fun c hc => (hcyc_cs c hc).nodup, hpw_cs⟩
      have hlen_ge : 2 * s ≤ cs.flatten.length := by
        have haux : ∀ L : List (List {v : Fin n // v ∈ S}),
            (∀ c ∈ L, (D.induce (· ∈ S)).IsCycle c) → 2 * L.length ≤ L.flatten.length := by
          intro L hL
          induction L with
          | nil => simp
          | cons c rest ih =>
            have h2 := (hL c (List.mem_cons_self ..)).two_le_length
            have hr' := ih (fun c' hc' => hL c' (List.mem_cons_of_mem _ hc'))
            simp only [List.flatten_cons, List.length_append, List.length_cons]; omega
        simpa [hlen] using haux cs hcyc_cs
      have hcard_sub : Fintype.card {v : Fin n // v ∈ S} = 2 * s := by
        rw [Fintype.card_coe, hS_card]
      have hsurj : ∀ z : {v : Fin n // v ∈ S}, z ∈ cs.flatten := by
        have htf_card : cs.flatten.toFinset.card = Fintype.card {v : Fin n // v ∈ S} := by
          apply le_antisymm (Finset.card_le_univ _)
          rw [List.toFinset_card_of_nodup hflat_nd, hcard_sub]; exact hlen_ge
        have huniv : cs.flatten.toFinset = Finset.univ := Finset.eq_univ_of_card _ htf_card
        intro z; exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ z)
      intro v hv
      obtain ⟨c, hc_mem, hv_in_c⟩ := List.mem_flatten.mp (hsurj ⟨v, hv⟩)
      obtain ⟨t, hrot, _⟩ := (hcyc_cs c hc_mem).rotate_to_head hv_in_c
      have ht_ne : t ≠ [] := by
        have := hrot.two_le_length
        cases t with
        | nil => simp at this
        | cons _ _ => exact List.cons_ne_nil _ _
      obtain ⟨mid, _, hw2⟩ := hrot.2.split (l₁ := t) (l₂ := [⟨v, hv⟩])
      exact Finset.mem_biUnion.mpr ⟨mid.1, mid.2, D.mem_outNeighbors.mpr hw2.1⟩
    have hB_card : B_bad.card ≤ 2 * s * r := by
      change (S ∪ outS).card ≤ 2 * s * r
      rw [Finset.union_eq_right.mpr hS_sub_outS]
      calc
        outS.card ≤ ∑ z ∈ S, (D.outNeighbors z).card := Finset.card_biUnion_le
        _ = ∑ _z ∈ S, r := Finset.sum_congr rfl (fun z _ => hreg z)
        _ = 2 * s * r := by rw [Finset.sum_const, smul_eq_mul, hS_card]
    have hW_card : n - 2 * s * r ≤ W.card := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ B_bad)
      rw [Finset.card_univ, Fintype.card_fin] at this
      change W.card = n - B_bad.card at this
      omega
    have hW_in_disj_S : ∀ v ∈ W, ∀ u ∈ D.inNeighbors v, u ∉ S := by
      intro v hvW u huv huS
      have hv_in_out : v ∈ outS := Finset.mem_biUnion.mpr
        ⟨u, huS, D.mem_outNeighbors.mpr (D.mem_inNeighbors.mp huv)⟩
      exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_right S hv_in_out)
    have hW_cycle : ∀ v ∈ W, ∃ c : List (Fin n), D.IsCycle c ∧ ∀ x ∈ c, x ∈ D.inNeighbors v := by
      intro v hvW
      have hv_not_S : v ∉ S := fun hvS => (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ hvS)
      have hv_no2 : ∀ u : Fin n, D.Adj u v → ¬ D.Adj v u := by
        intro u huv
        exact hU_no2 u v (hW_in_disj_S v hvW u (D.mem_inNeighbors.mpr huv)) hv_not_S huv
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin_pos v)
      have : Nonempty {x : Fin n // x ∈ D.inNeighbors v} := ⟨⟨u₀, hu₀⟩⟩
      let Din := D.induce (· ∈ D.inNeighbors v)
      have hDin_in : ∀ z : {x : Fin n // x ∈ D.inNeighbors v}, 0 < Din.inDegree z := by
        intro z
        have hzv : D.Adj z.1 v := D.mem_inNeighbors.mp z.2
        obtain ⟨w, hwz, hwv⟩ := hcommon z.1 v hzv (hv_no2 z.1 hzv)
        refine Finset.card_pos.mpr ⟨⟨w, D.mem_inNeighbors.mpr hwv⟩, ?_⟩
        rw [Digraph.mem_inNeighbors]; exact hwz
      obtain ⟨c_sub, hc_sub⟩ := Din.exists_isCycle_of_inDegree_pos hDin_in
      refine ⟨c_sub.map Subtype.val,
        hc_sub.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h), ?_⟩
      intro x hx; rw [List.mem_map] at hx; obtain ⟨z, _, rfl⟩ := hx; exact z.2
    let sim : Fin n → Fin n → Prop := fun u v =>
      u ≠ v ∧ ∃ w : Fin n, D.Adj w u ∧ D.Adj w v
    have hirrefl : ∀ x, ¬ sim x x := fun _ h => h.1 rfl
    have hsymm : ∀ x y, sim x y → sim y x := fun _ _ ⟨hne, w, h1, h2⟩ => ⟨hne.symm, w, h2, h1⟩
    let a : ℕ := k - 1 - s
    have hdeg_sum_ub :
        ∑ u ∈ W, (W.filter (sim u)).card ≤ (n - 2 * s) * r * (r - 1) := by
      let U_compl : Finset (Fin n) := Finset.univ \ S
      have hU_c_card : U_compl.card = n - 2 * s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hS_card]
      calc
        ∑ u ∈ W, (W.filter (sim u)).card
            ≤ ∑ u ∈ W, ∑ v ∈ W, ∑ w ∈ U_compl,
                if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0 := by
          refine Finset.sum_le_sum fun u huW => ?_
          rw [Finset.card_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with hsim_uv
          · obtain ⟨hne, w, hwu, hwv⟩ := hsim_uv
            have hwU : w ∈ U_compl := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ w, hW_in_disj_S u huW w (D.mem_inNeighbors.mpr hwu)⟩
            have h1 : 1 ≤ ∑ z ∈ U_compl, if (u ≠ v ∧ D.Adj z u ∧ D.Adj z v) then 1 else 0 := by
              have := Finset.single_le_sum
                (f := fun z => if (u ≠ v ∧ D.Adj z u ∧ D.Adj z v) then 1 else 0)
                (fun _ _ => Nat.zero_le _) hwU
              simpa [hne, hwu, hwv] using this
            exact h1
          · exact Nat.zero_le _
        _ = ∑ w ∈ U_compl, ∑ u ∈ W, ∑ v ∈ W,
              if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0 := by
          calc
            (∑ u ∈ W, ∑ v ∈ W, ∑ w ∈ U_compl, if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0)
                = ∑ u ∈ W, ∑ w ∈ U_compl, ∑ v ∈ W,
                    if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0 :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ w ∈ U_compl, ∑ u ∈ W, ∑ v ∈ W,
                  if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ _w ∈ U_compl, r * (r - 1) := by
          refine Finset.sum_le_sum fun w _ => ?_
          let Nw : Finset (Fin n) := D.outNeighbors w
          have hNw_card : Nw.card = r := hreg w
          have hsub_sum :
              (∑ u ∈ W, ∑ v ∈ W, if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0) ≤
              ∑ u ∈ (Finset.univ : Finset (Fin n)), ∑ v ∈ (Finset.univ : Finset (Fin n)),
                if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0 := by
            refine (Finset.sum_le_sum_of_subset (Finset.subset_univ W)).trans ?_
            refine Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum_of_subset (Finset.subset_univ W)
          refine hsub_sum.trans (le_of_eq ?_)
          rw [← Finset.sum_product', Finset.sum_boole]
          have hfeq : ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
              (fun p => p.1 ≠ p.2 ∧ D.Adj w p.1 ∧ D.Adj w p.2) = Nw.offDiag := by
            ext ⟨u, v⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Finset.mem_offDiag, Nw, Digraph.mem_outNeighbors]
            tauto
          rw [hfeq, Finset.offDiag_card, hNw_card]
          cases r with
          | zero => simp
          | succ m =>
            have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
              calc (m + 1) * (m + 1) - (m + 1) = (m + 1) * m + (m + 1) - (m + 1) := by ring_nf
                _ = (m + 1) * m := Nat.add_sub_cancel _ _
            simpa using this
        _ = (n - 2 * s) * r * (r - 1) := by
          rw [Finset.sum_const, smul_eq_mul, hU_c_card, mul_assoc]
    have hsq_gt : a * (W.card + ∑ u ∈ W, (W.filter (sim u)).card) < W.card ^ 2 := by
      have ha_add_s : a + s = k - 1 := by omega
      have hn_lb_exp : (a + s) * (r ^ 2 + 2 * r + 1) + 1 ≤ n := by
        have heq_r1 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
        rw [ha_add_s, ← heq_r1]
        omega
      have h2sr_le : 2 * s * r ≤ n := by
        have hmul1 : 2 * s * r = s * (2 * r) := by ring
        have hmul2 : s * (2 * r) ≤ (a + s) * (r ^ 2 + 2 * r + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      by_cases ha0 : a = 0
      · rw [ha0, zero_mul]
        have hmul1 : 2 * s * r = s * (2 * r) := by ring
        have hmul2 : s * (2 * r) ≤ s * (r ^ 2 + 2 * r + 1) :=
          Nat.mul_le_mul_left s (by omega)
        have hn_s : s * (r ^ 2 + 2 * r + 1) + 1 ≤ n := by simpa [ha0] using hn_lb_exp
        have hW_pos : 1 ≤ W.card := by omega
        exact Nat.pow_pos (by omega : 0 < W.card)
      · have ha1 : 1 ≤ a := by omega
        let m₀ : ℕ := n - 2 * s * r
        have hm₀_eq : m₀ + 2 * s * r = n := Nat.sub_add_cancel h2sr_le
        have hm₀_lb : a * (r ^ 2 + 2 * r + 1) + s * (r ^ 2 + 1) + 1 ≤ m₀ := by
          have hsplit_n : (a + s) * (r ^ 2 + 2 * r + 1) =
              a * (r ^ 2 + 2 * r + 1) + s * (r ^ 2 + 1) + 2 * s * r := by ring
          rw [hsplit_n] at hn_lb_exp
          omega
        -- Positive-coefficient polynomial decomposition in `(u, v, s, η, δ ≥ 0)`
        let u_z : ℤ := (a : ℤ) - 1
        let v_z : ℤ := (r : ℤ) - 1
        let s_z : ℤ := (s : ℤ)
        let η_z : ℤ := (m₀ : ℤ) - ((a : ℤ) * ((r : ℤ) ^ 2 + 2 * (r : ℤ) + 1) +
            (s : ℤ) * ((r : ℤ) ^ 2 + 1) + 1)
        let δ_z : ℤ := (W.card : ℤ) - (m₀ : ℤ)
        have hu_nn : 0 ≤ u_z := by dsimp [u_z]; omega
        have hv_nn : 0 ≤ v_z := by dsimp [v_z]; omega
        have hs_nn : 0 ≤ s_z := Nat.cast_nonneg s
        have hη_nn : 0 ≤ η_z := by
          have : ((a * (r ^ 2 + 2 * r + 1) + s * (r ^ 2 + 1) + 1 : ℕ) : ℤ) ≤ (m₀ : ℤ) := by
            exact_mod_cast hm₀_lb
          push_cast at this; dsimp [η_z]; linarith
        have hδ_nn : 0 ≤ δ_z := by
          have : (m₀ : ℤ) ≤ (W.card : ℤ) := by exact_mod_cast hW_card
          dsimp [δ_z]; linarith
        have h2s_le_n : 2 * s ≤ n := by
          have : 2 * s * 1 ≤ 2 * s * r := Nat.mul_le_mul_left (2 * s) hr_pos
          omega
        have hcast_deg : (((n - 2 * s) * r * (r - 1) : ℕ) : ℤ) =
            ((m₀ : ℤ) + 2 * s_z * v_z) * (v_z + 1) * v_z := by
          have h1 : (((n - 2 * s : ℕ) : ℤ)) = (n : ℤ) - 2 * (s : ℤ) := by omega
          have h2 : (((r - 1 : ℕ) : ℤ)) = (r : ℤ) - 1 := by omega
          have h3 : (m₀ : ℤ) + 2 * (s : ℤ) * (r : ℤ) = (n : ℤ) := by exact_mod_cast hm₀_eq
          push_cast [h1, h2]
          dsimp [s_z, v_z]
          linarith [show ((n : ℤ) - 2 * (s : ℤ)) * (r : ℤ) * ((r : ℤ) - 1) =
            ((m₀ : ℤ) + 2 * (s : ℤ) * ((r : ℤ) - 1)) * (((r : ℤ) - 1) + 1) * ((r : ℤ) - 1) by
            rw [← h3]; ring]
        have ha_eq : (a : ℤ) = u_z + 1 := by dsimp [u_z]; ring
        have hm₀_z_eq : (m₀ : ℤ) = (u_z + 1) * (v_z + 2) ^ 2 + s_z * ((v_z + 1) ^ 2 + 1) + 1 + η_z := by
          dsimp [η_z, u_z, v_z, s_z]; ring
        have hWc_eq : (W.card : ℤ) = (m₀ : ℤ) + δ_z := by dsimp [δ_z]; ring
        have hpoly_pos : 0 < (W.card : ℤ) ^ 2 -
            (a : ℤ) * ((W.card : ℤ) + (((n - 2 * s) * r * (r - 1) : ℕ) : ℤ)) := by
          rw [hcast_deg, hWc_eq, hm₀_z_eq, ha_eq]
          have hexp : (((u_z + 1) * (v_z + 2) ^ 2 + s_z * ((v_z + 1) ^ 2 + 1) + 1 + η_z + δ_z) ^ 2 -
              (u_z + 1) * (((u_z + 1) * (v_z + 2) ^ 2 + s_z * ((v_z + 1) ^ 2 + 1) + 1 + η_z + δ_z) +
              (((u_z + 1) * (v_z + 2) ^ 2 + s_z * ((v_z + 1) ^ 2 + 1) + 1 + η_z) + 2 * s_z * v_z) *
              (v_z + 1) * v_z)) =
              20 + 31 * v_z + 16 * v_z ^ 2 + 3 * v_z ^ 3 +
              31 * u_z + 55 * u_z * v_z + 31 * u_z * v_z ^ 2 + 6 * u_z * v_z ^ 3 +
              12 * u_z ^ 2 + 24 * u_z ^ 2 * v_z + 15 * u_z ^ 2 * v_z ^ 2 + 3 * u_z ^ 2 * v_z ^ 3 +
              18 * s_z + 32 * s_z * v_z + 23 * s_z * v_z ^ 2 + 7 * s_z * v_z ^ 3 + s_z * v_z ^ 4 +
              14 * s_z * u_z + 28 * s_z * u_z * v_z + 21 * s_z * u_z * v_z ^ 2 +
              7 * s_z * u_z * v_z ^ 3 + s_z * u_z * v_z ^ 4 +
              4 * s_z ^ 2 + 8 * s_z ^ 2 * v_z + 8 * s_z ^ 2 * v_z ^ 2 +
              4 * s_z ^ 2 * v_z ^ 3 + s_z ^ 2 * v_z ^ 4 +
              9 * η_z + 7 * η_z * v_z + η_z * v_z ^ 2 + 7 * η_z * u_z +
              7 * η_z * u_z * v_z + η_z * u_z * v_z ^ 2 +
              4 * η_z * s_z + 4 * η_z * s_z * v_z + 2 * η_z * s_z * v_z ^ 2 + η_z ^ 2 +
              9 * δ_z + 8 * δ_z * v_z + 2 * δ_z * v_z ^ 2 + 7 * δ_z * u_z +
              8 * δ_z * u_z * v_z + 2 * δ_z * u_z * v_z ^ 2 +
              4 * δ_z * s_z + 4 * δ_z * s_z * v_z + 2 * δ_z * s_z * v_z ^ 2 +
              2 * δ_z * η_z + δ_z ^ 2 := by ring
          rw [hexp]
          positivity
        have hsum_z : ((∑ u ∈ W, (W.filter (sim u)).card : ℕ) : ℤ) ≤
            (((n - 2 * s) * r * (r - 1) : ℕ) : ℤ) := by exact_mod_cast hdeg_sum_ub
        have ha_nn : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
        have hmul_le := mul_le_mul_of_nonneg_left (add_le_add_right hsum_z (W.card : ℤ)) ha_nn
        have h_final : (a : ℤ) * ((W.card : ℤ) + ((∑ u ∈ W, (W.filter (sim u)).card : ℕ) : ℤ)) <
            (W.card : ℤ) ^ 2 := by
          linarith
        exact_mod_cast h_final
    obtain ⟨I, hI_sub, hI_card, hI_ind⟩ :=
      exists_indep_of_card_sq_gt sim hirrefl hsymm a W hsq_gt
    have hI_cycles : (D.induce (· ∉ S)).HasDisjointCycles (a + 1) := by
      suffices hJ : ∀ J : Finset (Fin n), J ⊆ I →
          (D.induce (fun z => z ∉ S ∧ ∃ v ∈ J, z ∈ D.inNeighbors v)).HasDisjointCycles J.card by
        have hfull := hJ I (Finset.Subset.refl I)
        rw [hI_card] at hfull
        exact hfull.map_injective (fun z => ⟨z.1, z.2.1⟩)
          (fun x y h => Subtype.ext (congrArg (fun q => q.1) h)) (fun _ _ h => h)
      intro J
      induction J using Finset.induction_on with
      | empty => intro _; exact Digraph.hasDisjointCycles_zero _
      | @insert v₀ J' hv₀_not ih =>
        intro hJ_sub
        have hv₀I : v₀ ∈ I := hJ_sub (Finset.mem_insert_self v₀ J')
        have hv₀W : v₀ ∈ W := hI_sub hv₀I
        obtain ⟨c₀, hc₀, hc₀_in⟩ := hW_cycle v₀ hv₀W
        let P_big : Fin n → Prop :=
          fun z => z ∉ S ∧ ∃ v ∈ insert v₀ J', z ∈ D.inNeighbors v
        let P_rest : {z : Fin n // P_big z} → Prop :=
          fun z => ∃ v ∈ J', z.1 ∈ D.inNeighbors v
        obtain ⟨c₀_sub, hc₀_sub_cyc, hc₀_sub_val⟩ :=
          hc₀.induce_of_forall (P := P_big) (fun x hx =>
            ⟨hW_in_disj_S v₀ hv₀W x (hc₀_in x hx), v₀, Finset.mem_insert_self v₀ J', hc₀_in x hx⟩)
        have hP_avoid : ∀ z ∈ c₀_sub, ¬ P_rest z := by
          intro z hz ⟨v', hv'J', hzin'⟩
          have hz_c0 : z.1 ∈ c₀ := by rw [← hc₀_sub_val]; exact List.mem_map_of_mem hz
          have hzin₀ : z.1 ∈ D.inNeighbors v₀ := hc₀_in z.1 hz_c0
          have hv'I : v' ∈ I := hJ_sub (Finset.mem_insert_of_mem hv'J')
          have hv₀_ne : v₀ ≠ v' := fun heq => hv₀_not (heq ▸ hv'J')
          exact hI_ind v₀ hv₀I v' hv'I hv₀_ne
            ⟨hv₀_ne, z.1, D.mem_inNeighbors.mp hzin₀, D.mem_inNeighbors.mp hzin'⟩
        have hrest_cyc := ih (Finset.Subset.trans (Finset.subset_insert v₀ J') hJ_sub)
        have hrest_mapped : ((D.induce P_big).induce P_rest).HasDisjointCycles J'.card :=
          hrest_cyc.map_injective
            (fun w => ⟨⟨w.1, w.2.1, by
                obtain ⟨v', hv', hz⟩ := w.2.2
                exact ⟨v', Finset.mem_insert_of_mem hv', hz⟩⟩, w.2.2⟩)
            (fun a b h => Subtype.ext (congrArg (fun x => x.1.1) h))
            (fun _ _ h => h)
        rw [Finset.card_insert_of_notMem hv₀_not]
        exact Digraph.HasDisjointCycles.cons_of_disjoint hc₀_sub_cyc hP_avoid hrest_mapped
    have htotal : D.HasDisjointCycles (s + (a + 1)) :=
      Digraph.HasDisjointCycles.add_of_disjoint (fun _ h1 h2 => h2 h1) hS_cyc hI_cycles
    have hsum_k : s + (a + 1) = k := by omega
    rw [hsum_k] at htotal
    exact hno htotal
  exact ⟨n, D, hn_low, hn_high, hreg, hno⟩

/-- Sharp oriented minimum-counterexample order bounds when `ValidOutDegreeThreshold (k - 1) dPrev`
holds with `dPrev + 2 ≤ r`: every minimum-order `r`-out-regular counterexample has no `2`-cycles and
satisfies `2 * r + 1 ≤ n ≤ (k - 1) * (r ^ 2 - r + 1)`. -/
theorem exists_minCounterexample_bounds_oriented {k r dPrev : ℕ}
    (hk : 2 ≤ k) (hprev : ValidOutDegreeThreshold (k - 1) dPrev)
    (hr_prev : dPrev + 2 ≤ r) (hnot : ¬ ValidOutDegreeThreshold k r) :
    ∃ (n : ℕ) (D : Digraph (Fin n)),
      2 * r + 1 ≤ n ∧
      n ≤ (k - 1) * (r ^ 2 - r + 1) ∧
      (∀ v, D.outDegree v = r) ∧
      (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
      ¬ D.HasDisjointCycles k := by
  obtain ⟨n, hn_pos, D, hreg, hno, hmin⟩ := exists_minOrder_outRegular_counterexample hnot
  have hr_ge : 2 * k - 1 ≤ r := by
    have := two_mul_sub_one_le_of_validOutDegreeThreshold (by omega : 1 ≤ k - 1) hprev
    omega
  have hr_pos : 1 ≤ r := by omega
  have hn_ge_r1 : r + 1 ≤ n := by
    let v₀ : Fin n := ⟨0, hn_pos⟩
    have := D.outDegree_le_card_sub_one v₀
    rw [hreg v₀, Fintype.card_fin] at this
    omega
  obtain ⟨hin_pos, hcommon_nd⟩ := inDegree_pos_and_common_inNeighbor hn_pos hr_pos D hreg hno hmin
  have hno2 : ∀ u v : Fin n, D.Adj u v → ¬ D.Adj v u := by
    intro u v huv hvu
    have hne_uv : u ≠ v := fun h => D.loopless u (h ▸ huv)
    let S2 : Finset (Fin n) := {u, v}
    have hS2_card : S2.card = 2 := Finset.card_pair hne_uv
    have hex_z : ∃ z : Fin n, z ∉ S2 := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (fun z (_ : z ∈ (Finset.univ : Finset (Fin n))) => hall z)
      rw [Finset.card_univ, Fintype.card_fin, hS2_card] at this; omega
    obtain ⟨z₀, hz₀⟩ := hex_z
    have : Nonempty {z : Fin n // z ∉ S2} := ⟨⟨z₀, hz₀⟩⟩
    have hd_compl : ∀ w : {z : Fin n // z ∉ S2}, dPrev ≤ (D.induce (· ∉ S2)).outDegree w := by
      intro w
      have hge := D.outDegree_induce_compl_ge S2 w
      rw [hreg w.1, hS2_card] at hge
      exact le_trans (by omega : dPrev ≤ r - 2) hge
    have hrest := HasDisjointCycles.of_validOutDegreeThreshold (D.induce (· ∉ S2)) hprev hd_compl
    have hc2 : D.IsCycle [u, v] := ⟨by simp [hne_uv], huv, hvu, rfl⟩
    have hP : ∀ x ∈ ([u, v] : List (Fin n)), ¬ (x ∉ S2) := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [S2]
    have htot := Digraph.HasDisjointCycles.cons_of_disjoint hc2 hP hrest
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at htot
    exact hno htot
  have hn_low : 2 * r + 1 ≤ n := by
    have harcs := two_mul_sum_arcs_le_of_no_digon D Finset.univ (fun u _ w _ => hno2 u w)
    have hsum : (∑ u ∈ (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun w => D.Adj u w)).card) = n * r := by
      have : ∀ u : Fin n, (Finset.univ.filter (fun w => D.Adj u w)).card = r := by
        intro u; simpa [Digraph.outDegree, Digraph.outNeighbors] using hreg u
      simp [this]
    rw [hsum, Finset.card_univ, Fintype.card_fin] at harcs
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel] at harcs
      nlinarith
  have hn_high : n ≤ (k - 1) * (r ^ 2 - r + 1) := by
    by_contra hgt_n
    push Not at hgt_n
    let sim : Fin n → Fin n → Prop := fun u v =>
      u ≠ v ∧ ∃ w : Fin n, D.Adj w u ∧ D.Adj w v
    have hirrefl : ∀ x, ¬ sim x x := fun _ h => h.1 rfl
    have hsymm : ∀ x y, sim x y → sim y x := fun _ _ ⟨hne, w, h1, h2⟩ => ⟨hne.symm, w, h2, h1⟩
    let U_all : Finset (Fin n) := Finset.univ
    have hdeg_ub : ∑ u ∈ U_all, (U_all.filter (sim u)).card ≤ n * r * (r - 1) := by
      calc
        ∑ u ∈ U_all, (U_all.filter (sim u)).card
            ≤ ∑ u ∈ U_all, ∑ v ∈ U_all, ∑ w ∈ U_all,
                if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [Finset.card_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with hsim_uv
          · obtain ⟨hne, w, hwu, hwv⟩ := hsim_uv
            have := Finset.single_le_sum
              (f := fun z => if (u ≠ v ∧ D.Adj z u ∧ D.Adj z v) then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
            simpa [hne, hwu, hwv] using this
          · exact Nat.zero_le _
        _ = ∑ w ∈ U_all, ∑ u ∈ U_all, ∑ v ∈ U_all,
              if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0 := by
          calc
            (∑ u ∈ U_all, ∑ v ∈ U_all, ∑ w ∈ U_all,
                if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0)
                = ∑ u ∈ U_all, ∑ w ∈ U_all, ∑ v ∈ U_all,
                    if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0 :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ w ∈ U_all, ∑ u ∈ U_all, ∑ v ∈ U_all,
                  if (u ≠ v ∧ D.Adj w u ∧ D.Adj w v) then 1 else 0 := Finset.sum_comm
        _ = ∑ _w ∈ U_all, r * (r - 1) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          let Nw := D.outNeighbors w
          have hNw : Nw.card = r := hreg w
          rw [← Finset.sum_product', Finset.sum_boole]
          have hfeq : (U_all ×ˢ U_all).filter
              (fun p => p.1 ≠ p.2 ∧ D.Adj w p.1 ∧ D.Adj w p.2) = Nw.offDiag := by
            ext ⟨u, v⟩
            simp only [U_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Finset.mem_offDiag, Nw, Digraph.mem_outNeighbors]
            tauto
          rw [hfeq, Finset.offDiag_card, hNw]
          cases r with
          | zero => simp
          | succ m =>
            have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
              calc (m + 1) * (m + 1) - (m + 1) = (m + 1) * m + (m + 1) - (m + 1) := by ring_nf
                _ = (m + 1) * m := Nat.add_sub_cancel _ _
            simpa using this
        _ = n * r * (r - 1) := by simp [U_all, mul_assoc]
    have hsq_gt :
        (k - 1) * (U_all.card + ∑ u ∈ U_all, (U_all.filter (sim u)).card) < U_all.card ^ 2 := by
      have hcard_U : U_all.card = n := by simp [U_all]
      rw [hcard_U]
      have hpoly_r : n + n * r * (r - 1) = n * (r ^ 2 - r + 1) := by
        rcases r with _ | m
        · omega
        · have h1 : (m + 1) ^ 2 - (m + 1) = (m + 1) * m := by
            calc (m + 1) ^ 2 - (m + 1) = (m + 1) * m + (m + 1) - (m + 1) := by ring_nf
              _ = (m + 1) * m := Nat.add_sub_cancel _ _
          simp only [Nat.add_sub_cancel]
          rw [h1]; ring
      nlinarith
    obtain ⟨I, _, hI_card, hI_ind⟩ :=
      exists_indep_of_card_sq_gt sim hirrefl hsymm (k - 1) U_all hsq_gt
    have hall_cycle : ∀ v : Fin n, ∃ c : List (Fin n),
        D.IsCycle c ∧ ∀ x ∈ c, x ∈ D.inNeighbors v := by
      intro v
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin_pos v)
      have : Nonempty {x : Fin n // x ∈ D.inNeighbors v} := ⟨⟨u₀, hu₀⟩⟩
      let Din := D.induce (· ∈ D.inNeighbors v)
      have hDin_in : ∀ z : {x : Fin n // x ∈ D.inNeighbors v}, 0 < Din.inDegree z := by
        intro z
        have hzv := D.mem_inNeighbors.mp z.2
        obtain ⟨w, hwz, hwv⟩ := hcommon_nd z.1 v hzv (hno2 z.1 v hzv)
        refine Finset.card_pos.mpr ⟨⟨w, D.mem_inNeighbors.mpr hwv⟩, ?_⟩
        rw [Digraph.mem_inNeighbors]; exact hwz
      obtain ⟨c_sub, hc_sub⟩ := Din.exists_isCycle_of_inDegree_pos hDin_in
      refine ⟨c_sub.map Subtype.val,
        hc_sub.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h), ?_⟩
      intro x hx; rw [List.mem_map] at hx; obtain ⟨z, _, rfl⟩ := hx; exact z.2
    suffices hJ : ∀ J : Finset (Fin n), J ⊆ I →
        (D.induce (fun z => ∃ v ∈ J, z ∈ D.inNeighbors v)).HasDisjointCycles J.card by
      have hfull := hJ I (Finset.Subset.refl I)
      rw [hI_card, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hfull
      exact hno (hfull.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h))
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; exact Digraph.hasDisjointCycles_zero _
    | @insert v₀ J' hv₀_not ih =>
      intro hJ_sub
      have hv₀I : v₀ ∈ I := hJ_sub (Finset.mem_insert_self v₀ J')
      obtain ⟨c₀, hc₀, hc₀_in⟩ := hall_cycle v₀
      let P_big : Fin n → Prop := fun z => ∃ v ∈ insert v₀ J', z ∈ D.inNeighbors v
      let P_rest : {z : Fin n // P_big z} → Prop := fun z => ∃ v ∈ J', z.1 ∈ D.inNeighbors v
      obtain ⟨c₀_sub, hc₀_sub_cyc, hc₀_sub_val⟩ :=
        hc₀.induce_of_forall (P := P_big) (fun x hx =>
          ⟨v₀, Finset.mem_insert_self v₀ J', hc₀_in x hx⟩)
      have hP_avoid : ∀ z ∈ c₀_sub, ¬ P_rest z := by
        intro z hz ⟨v', hv'J', hzin'⟩
        have hz_c0 : z.1 ∈ c₀ := by rw [← hc₀_sub_val]; exact List.mem_map_of_mem hz
        have hzin₀ := hc₀_in z.1 hz_c0
        have hv'I : v' ∈ I := hJ_sub (Finset.mem_insert_of_mem hv'J')
        have hv₀_ne : v₀ ≠ v' := fun heq => hv₀_not (heq ▸ hv'J')
        exact hI_ind v₀ hv₀I v' hv'I hv₀_ne
          ⟨hv₀_ne, z.1, D.mem_inNeighbors.mp hzin₀, D.mem_inNeighbors.mp hzin'⟩
      have hrest_cyc := ih (Finset.Subset.trans (Finset.subset_insert v₀ J') hJ_sub)
      have hrest_mapped : ((D.induce P_big).induce P_rest).HasDisjointCycles J'.card :=
        hrest_cyc.map_injective
          (fun w => ⟨⟨w.1, by obtain ⟨v', hv', hz⟩ := w.2; exact ⟨v', Finset.mem_insert_of_mem hv', hz⟩⟩, w.2⟩)
          (fun a b h => Subtype.ext (congrArg (fun x => x.1.1) h))
          (fun _ _ h => h)
      rw [Finset.card_insert_of_notMem hv₀_not]
      exact Digraph.HasDisjointCycles.cons_of_disjoint hc₀_sub_cyc hP_avoid hrest_mapped
  exact ⟨n, D, hn_low, hn_high, hreg, hno2, hno⟩

end TruthMines.Results.BermondThomassenDisjointCycles
