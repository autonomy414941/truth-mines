module

public import TruthMines.Results.VossCycles.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Disproof at `k = 5` (and All `k ≥ 5`) of Voss's 1991 Conjecture as Stated in `arXiv:2606.03696v1`, Section 7.2

Section 7.2 of Ma–Ning–Zhao (`arXiv:2606.03696v1`) attributes to Voss (*Cycles and Bridges in
Graphs*, 1991, p. 151) the conjecture that if `G` is a `k`-connected graph with minimum degree
`δ(G) ≥ r ≥ 2k`, then every longest cycle of `G` is either a `D_{k-1}`-cycle (every component of
`G - V(C)` has fewer than `k - 1` vertices) or has length at least `k(r - k + 2)`. They report
the conjecture as proved for `2 ≤ k ≤ 4` (citing Voss 1991, p. 151) and disprove it for all
`k ≥ 6` via `K_{2k} ∨ (K_{1, 2k} ∪ 2k K₃)` (which ties `40 = 40` at `k = 5`), without mentioning
`k = 5`. (By contrast, Jung's path-order conjecture in the Introduction of `arXiv:2606.03696v1`
is reported as verified for `k ≤ 6`; at `k = 5`, stars `K_{1, m}` are the unique connected graphs
separating component order `≥ 4` from path order `≥ 4`.)

Modifying Ma–Ning–Zhao's construction by raising the central clique order from `2k` to `r - 1`
and replacing triangles with stars gives the uniform family
`vossGraph a m := K_a ∨ (a + 1) K_{1, m}` on `a + (a + 1)(m + 1)` vertices. For `a ≥ 1` and
`m ≥ 2` we prove:
1. `IsKConnected (vossGraph a m) k` for every `k ≤ a` (and `¬ IsKConnected (vossGraph a m) (a + 1)`).
2. `(vossGraph a m).minDegree = a + 1`.
3. `circumference (vossGraph a m) = 4 * a`, attained by an explicit cycle of length `4 * a`.
4. Every cycle `C` in `vossGraph a m` avoids at least one entire star `K_{1, m}` of order `m + 1`,
   hence fails `IsDlCycle C ℓ` for every `ℓ ≤ m + 1`.

Taking `a = r - 1` and `m = max 2 ℓ` disproves Voss's conjecture for `k = 5` and every `r ≥ 12`
(as well as every `k ≥ 6` and every `r ≥ 2k`), for every longest cycle and every `D_ℓ` threshold `ℓ`.
-/

@[expose] public section

namespace TruthMines.Results.VossCycles

open SimpleGraph Finset

/-- In a finite graph, `c.supp.ncard` coincides with `Fintype.card c.supp`. -/
lemma connectedComponent_supp_ncard_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) [Fintype c.supp] :
    c.supp.ncard = Fintype.card c.supp := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Every cycle in a finite graph has length at most `Fintype.card V`. -/
lemma cycle_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {a : V}
    (C : G.Walk a a) (hC : C.IsCycle) : C.length ≤ Fintype.card V := by
  have hnodup : C.support.tail.Nodup := hC.support_nodup
  have hlen : C.support.tail.length = C.length := by
    rw [List.length_tail, C.length_support]; omega
  rw [← hlen]
  exact hnodup.length_le_card

/-- If `m` is an upper bound on all cycle lengths in `G` and is attained by some cycle, then
`circumference G = m`. -/
lemma circumference_eq_of_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (h_att : ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧ C.length = m)
    (h_ub : ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length ≤ m) :
    circumference G = m := by
  unfold circumference
  have hmem : m ∈ cycleLengths G := h_att
  have hbdd : BddAbove (cycleLengths G) := ⟨m, fun _ ⟨_, _, hC, hlen⟩ => hlen ▸ h_ub _ _ hC⟩
  exact le_antisymm (csSup_le ⟨m, hmem⟩ fun _ ⟨_, _, hC, hlen⟩ => hlen ▸ h_ub _ _ hC)
    (le_csSup hbdd hmem)

/-- Vertices of `K_a ∨ (a + 1) K_{1, m}`:
- `Sum.inl i` (`i : Fin a`): vertex `i` of the central clique `K_a`;
- `Sum.inr (j, none)`: center of the `j`-th star `K_{1, m}` (`j : Fin (a + 1)`);
- `Sum.inr (j, some t)`: `t`-th leaf of the `j`-th star (`t : Fin m`). -/
abbrev VossVert (a m : ℕ) : Type :=
  Fin a ⊕ (Fin (a + 1) × Option (Fin m))

/-- Adjacency relation of `K_a ∨ (a + 1) K_{1, m}`. -/
def vossAdj (a m : ℕ) : VossVert a m → VossVert a m → Prop
  | .inl i, .inl i' => i ≠ i'
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (j, none), .inr (j', some _) => j = j'
  | .inr (j, some _), .inr (j', none) => j = j'
  | .inr _, .inr _ => False

instance decidableVossAdj (a m : ℕ) : DecidableRel (vossAdj a m) := fun u v => by
  rcases u with i | ⟨j, x⟩ <;> rcases v with i' | ⟨j', y⟩
  · exact inferInstanceAs (Decidable (i ≠ i'))
  · exact isTrue trivial
  · exact isTrue trivial
  · rcases x with _ | t <;> rcases y with _ | t'
    · exact isFalse id
    · exact inferInstanceAs (Decidable (j = j'))
    · exact inferInstanceAs (Decidable (j = j'))
    · exact isFalse id

/-- The graph `K_a ∨ (a + 1) K_{1, m}`. -/
def vossGraph (a m : ℕ) : SimpleGraph (VossVert a m) where
  Adj := vossAdj a m
  symm := ⟨fun u v h => by
    rcases u with i | ⟨j, x⟩ <;> rcases v with i' | ⟨j', y⟩
    · exact Ne.symm h
    · exact trivial
    · exact trivial
    · rcases x with _ | t <;> rcases y with _ | t'
      · exact h
      · exact h.symm
      · exact h.symm
      · exact h⟩
  loopless := ⟨fun u h => by
    rcases u with i | ⟨j, x⟩
    · exact h rfl
    · rcases x with _ | t <;> exact h⟩

instance decidableVossGraphAdj (a m : ℕ) : DecidableRel (vossGraph a m).Adj :=
  decidableVossAdj a m

lemma card_vossVert (a m : ℕ) :
    Fintype.card (VossVert a m) = a + (a + 1) * (m + 1) := by
  simp [VossVert]

/-! ## Connectivity -/

/-- `vossGraph a m` is `k`-connected for every `k ≤ a` (with `a ≥ 1`). -/
theorem vossGraph_isKConnected {a m k : ℕ} (ha : 1 ≤ a) (hk : k ≤ a) :
    IsKConnected (vossGraph a m) k := by
  refine ⟨?_, ?_⟩
  · rw [card_vossVert]
    nlinarith
  · intro S hS
    have hlt : S.card < (Finset.univ.image (Sum.inl : Fin a → VossVert a m)).card := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
      omega
    obtain ⟨u, hu_img, hu_notS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rcases Finset.mem_image.mp hu_img with ⟨i₀, -, rfl⟩
    let u₀ : ↥((S : Set (VossVert a m))ᶜ) := ⟨.inl i₀, hu_notS⟩
    have : Nonempty ↥((S : Set (VossVert a m))ᶜ) := ⟨u₀⟩
    refine ⟨fun x y => ?_⟩
    have hxu : ((vossGraph a m).induce ((S : Set (VossVert a m))ᶜ)).Reachable x u₀ := by
      by_cases h : x = u₀
      · subst h; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        show vossAdj a m x.1 (.inl i₀)
        rcases hx : x.1 with i | ⟨j, z⟩
        · simp only [vossAdj]
          intro heq
          apply h
          exact Subtype.ext (by rw [hx, heq])
        · trivial
    have huy : ((vossGraph a m).induce ((S : Set (VossVert a m))ᶜ)).Reachable u₀ y := by
      by_cases h : y = u₀
      · subst h; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        show vossAdj a m (.inl i₀) y.1
        rcases hy : y.1 with i | ⟨j, z⟩
        · simp only [vossAdj]
          intro heq
          apply h
          exact Subtype.ext (by rw [hy, ← heq])
        · trivial
    exact hxu.trans huy

/-- Deleting the central clique `K_a` disconnects `vossGraph a m`, so it is not `(a + 1)`-connected
whenever `a ≥ 1`. -/
theorem vossGraph_not_isKConnected_succ {a m : ℕ} (ha : 1 ≤ a) :
    ¬ IsKConnected (vossGraph a m) (a + 1) := by
  intro ⟨_, hconn⟩
  let S : Finset (VossVert a m) := Finset.univ.image Sum.inl
  have hScard : S.card < a + 1 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    omega
  have hc := hconn S hScard
  let v₀ : ↥((S : Set (VossVert a m))ᶜ) :=
    ⟨Sum.inr (⟨0, by omega⟩, none), by simp [S]⟩
  let v₁ : ↥((S : Set (VossVert a m))ᶜ) :=
    ⟨Sum.inr (⟨1, by omega⟩, none), by simp [S]⟩
  obtain ⟨w⟩ := hc.preconnected v₀ v₁
  have hstar : ∀ {x y : ↥((S : Set (VossVert a m))ᶜ)}
      (p : ((vossGraph a m).induce ((S : Set (VossVert a m))ᶜ)).Walk x y)
      {j₀ j₁ : Fin (a + 1)} {z₀ z₁ : Option (Fin m)},
      x.1 = Sum.inr (j₀, z₀) → y.1 = Sum.inr (j₁, z₁) → j₀ = j₁ := by
    intro x y p
    induction p with
    | nil =>
      intro j₀ j₁ z₀ z₁ hx hy
      rw [hx] at hy
      exact (Prod.mk.inj (Sum.inr.inj hy)).1
    | @cons x y z hadj p ih =>
      intro j₀ j₁ z₀ z₁ hx hz
      have hy_inr : ∃ j' z', y.1 = Sum.inr (j', z') := by
        rcases hy : y.1 with i | ⟨j', z'⟩
        · exfalso
          exact y.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hy.symm⟩)
        · exact ⟨j', z', rfl⟩
      rcases hy_inr with ⟨j', z', hy⟩
      have hj : j₀ = j' := by
        have h' : vossAdj a m (Sum.inr (j₀, z₀)) (Sum.inr (j', z')) := by
          change vossAdj a m x.1 y.1 at hadj
          rw [hx, hy] at hadj
          exact hadj
        rcases z₀ with _ | _ <;> rcases z' with _ | _ <;> simp [vossAdj] at h' <;> exact h'
      exact hj.trans (ih hy hz)
  have h01 : (⟨0, by omega⟩ : Fin (a + 1)) = ⟨1, by omega⟩ := hstar w rfl rfl
  simp at h01

/-! ## Degrees and minimum degree -/

lemma vossGraph_degree_leaf (a m : ℕ) (j : Fin (a + 1)) (t : Fin m) :
    (vossGraph a m).degree (.inr (j, some t)) = a + 1 := by
  have hnf : (vossGraph a m).neighborFinset (.inr (j, some t)) =
      insert (.inr (j, none)) (Finset.univ.image (Sum.inl : Fin a → VossVert a m)) := by
    ext v
    simp only [mem_neighborFinset, mem_insert, mem_image, mem_univ, true_and]
    rcases v with i | ⟨j', z⟩
    · simp [vossGraph, vossAdj]
    · rcases z with _ | t'
      · simp [vossGraph, vossAdj, eq_comm]
      · simp [vossGraph, vossAdj]
  rw [← card_neighborFinset_eq_degree, hnf, card_insert_of_notMem (by simp),
    card_image_of_injective _ Sum.inl_injective, card_fin]

lemma vossGraph_degree_center (a m : ℕ) (j : Fin (a + 1)) :
    (vossGraph a m).degree (.inr (j, none)) = a + m := by
  have hnf : (vossGraph a m).neighborFinset (.inr (j, none)) =
      (Finset.univ.image (Sum.inl : Fin a → VossVert a m)) ∪
      (Finset.univ.image (fun t : Fin m => (Sum.inr (j, some t) : VossVert a m))) := by
    ext v
    simp only [mem_neighborFinset, mem_union, mem_image, mem_univ, true_and]
    rcases v with i | ⟨j', z⟩
    · simp [vossGraph, vossAdj]
    · rcases z with _ | t'
      · simp [vossGraph, vossAdj]
      · simp [vossGraph, vossAdj, eq_comm]
  have hdisj : Disjoint
      (Finset.univ.image (Sum.inl : Fin a → VossVert a m))
      (Finset.univ.image (fun t : Fin m => (Sum.inr (j, some t) : VossVert a m))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨t, -, h⟩
    exact absurd h (by simp)
  rw [← card_neighborFinset_eq_degree, hnf, card_union_of_disjoint hdisj,
    card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ (fun _ _ h => Option.some_injective _ (Prod.mk.inj (Sum.inr.inj h)).2),
    card_fin, card_fin]

lemma vossGraph_degree_clique (a m : ℕ) (i : Fin a) :
    (vossGraph a m).degree (.inl i) = (a - 1) + (a + 1) * (m + 1) := by
  have hnf : (vossGraph a m).neighborFinset (.inl i) = Finset.univ.erase (.inl i) := by
    ext v
    simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
    rcases v with i' | ⟨j', z⟩
    · simp [vossGraph, vossAdj, ne_comm]
    · simp [vossGraph, vossAdj]
  rw [← card_neighborFinset_eq_degree, hnf, card_erase_of_mem (mem_univ _), Finset.card_univ,
    card_vossVert]
  have hi : 1 ≤ a := Nat.pos_of_ne_zero (Fin.pos i |>.ne')
  omega

/-- For `a ≥ 1` and `m ≥ 1`, the minimum degree of `vossGraph a m` is exactly `a + 1`. -/
theorem vossGraph_minDegree {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    (vossGraph a m).minDegree = a + 1 := by
  have : Nonempty (VossVert a m) := ⟨.inl ⟨0, by omega⟩⟩
  apply le_antisymm
  · calc (vossGraph a m).minDegree
      _ ≤ (vossGraph a m).degree (.inr (⟨0, by omega⟩, some ⟨0, by omega⟩)) :=
          (vossGraph a m).minDegree_le_degree _
      _ = a + 1 := vossGraph_degree_leaf a m _ _
  · apply (vossGraph a m).le_minDegree_of_forall_le_degree
    intro v
    rcases v with i | ⟨j, z⟩
    · rw [vossGraph_degree_clique]; nlinarith
    · rcases z with _ | t
      · rw [vossGraph_degree_center]; omega
      · rw [vossGraph_degree_leaf]

/-! ## Cycle length upper bound (`C.length ≤ 4 * a`) and missed star -/

section CycleAnalysis

variable {a m : ℕ} {u : VossVert a m}

/-- Cyclic indexing of vertices of a closed walk `C : G.Walk u u` by `Fin C.length`. -/
private def cycleSeq {V : Type*} {G : SimpleGraph V} {u : V} (C : G.Walk u u) :
    Fin C.length → V :=
  fun t => C.getVert t.val

private lemma cycleSeq_injective {V : Type*} {G : SimpleGraph V} {u : V}
    (C : G.Walk u u) (hC : C.IsCycle) : Function.Injective (cycleSeq C) := by
  intro t₁ t₂ h
  have hnodup : C.support.dropLast.Nodup := hC.nodup_dropLast_support
  have hlen : C.support.dropLast.length = C.length := by
    rw [List.length_dropLast, C.length_support]; omega
  have hget : ∀ t : Fin C.length,
      C.support.dropLast[t.val]'(by omega) = cycleSeq C t := by
    intro t
    rw [List.getElem_dropLast, ← C.getVert_eq_support_getElem (by omega)]
    rfl
  have heq : C.support.dropLast[t₁.val]'(by omega) = C.support.dropLast[t₂.val]'(by omega) := by
    rw [hget, hget, h]
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)

private lemma cycleSeq_adj_succ {V : Type*} {G : SimpleGraph V} {u : V}
    (C : G.Walk u u) (hpos : 0 < C.length) (t : Fin C.length) :
    G.Adj (cycleSeq C t) (cycleSeq C ⟨(t.val + 1) % C.length, Nat.mod_lt _ hpos⟩) := by
  by_cases hlt : t.val + 1 < C.length
  · have hmod : (t.val + 1) % C.length = t.val + 1 := Nat.mod_eq_of_lt hlt
    simp only [cycleSeq, hmod]
    exact C.adj_getVert_succ t.isLt
  · have heq : t.val + 1 = C.length := by omega
    have hmod : (t.val + 1) % C.length = 0 := by rw [heq, Nat.mod_self]
    simp only [cycleSeq, hmod, Walk.getVert_zero]
    have hlast : C.getVert (t.val + 1) = u := by rw [heq, Walk.getVert_length]
    simpa only [hlast] using C.adj_getVert_succ t.isLt

private lemma mem_support_iff_exists_cycleSeq {V : Type*} {G : SimpleGraph V} {u : V}
    (C : G.Walk u u) (hpos : 0 < C.length) (x : V) :
    x ∈ C.support ↔ ∃ t : Fin C.length, cycleSeq C t = x := by
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [C.length_support] at hk
    rw [← C.getVert_eq_support_getElem (by omega)]
    by_cases hlt : k < C.length
    · exact ⟨⟨k, hlt⟩, rfl⟩
    · have hk' : k = C.length := by omega
      subst hk'
      exact ⟨⟨0, hpos⟩, by simp [cycleSeq]⟩
  · rintro ⟨t, rfl⟩
    exact C.getVert_mem_support t.val

/-- No four consecutive distinct vertices of a cycle in `vossGraph a m` can all lie outside the
central clique `K_a`. -/
private lemma exists_clique_in_four (C : (vossGraph a m).Walk u u) (hC : C.IsCycle)
    (h4 : 4 ≤ C.length) (t : Fin C.length) :
    ∃ s : Fin 4, (cycleSeq C ⟨(t.val + s.val) % C.length, Nat.mod_lt _ (by omega)⟩).isLeft := by
  by_contra hnone
  push Not at hnone
  have hpos : 0 < C.length := by omega
  let idx : Fin 4 → Fin C.length := fun s => ⟨(t.val + s.val) % C.length, Nat.mod_lt _ hpos⟩
  have hidx_succ : ∀ (s : Fin 4) (hs : s.val + 1 < 4),
      idx ⟨s.val + 1, hs⟩ = ⟨((idx s).val + 1) % C.length, Nat.mod_lt _ hpos⟩ := by
    intro s hs
    apply Fin.ext
    simp only [idx, Nat.mod_add_mod, Nat.add_assoc]
  have hidx_inj : Function.Injective idx := by
    intro s₁ s₂ heq
    have hmod : (t.val + s₁.val) % C.length = (t.val + s₂.val) % C.length :=
      congrArg Fin.val heq
    apply Fin.ext
    have h1 := s₁.isLt
    have h2 := s₂.isLt
    have ht := t.isLt
    by_cases hc1 : t.val + s₁.val < C.length <;> by_cases hc2 : t.val + s₂.val < C.length
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmod; omega
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hc2] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hinr : ∀ s : Fin 4, ∃ j z, cycleSeq C (idx s) = .inr (j, z) := by
    intro s
    have hns := hnone s
    rcases hv : cycleSeq C (idx s) with i | ⟨j, z⟩
    · change (cycleSeq C (idx s)).isLeft ≠ true at hns
      rw [hv] at hns
      simp at hns
    · exact ⟨j, z, rfl⟩
  obtain ⟨j₀, z₀, h0⟩ := hinr 0
  obtain ⟨j₁, z₁, h1⟩ := hinr 1
  obtain ⟨j₂, z₂, h2⟩ := hinr 2
  obtain ⟨j₃, z₃, h3⟩ := hinr 3
  have hadj01 : vossAdj a m (.inr (j₀, z₀)) (.inr (j₁, z₁)) := by
    have := cycleSeq_adj_succ C hpos (idx 0)
    rw [← hidx_succ 0 (by omega)] at this
    change vossAdj a m (cycleSeq C (idx 0)) (cycleSeq C (idx 1)) at this
    rw [h0, h1] at this
    exact this
  have hadj12 : vossAdj a m (.inr (j₁, z₁)) (.inr (j₂, z₂)) := by
    have := cycleSeq_adj_succ C hpos (idx 1)
    rw [← hidx_succ 1 (by omega)] at this
    change vossAdj a m (cycleSeq C (idx 1)) (cycleSeq C (idx 2)) at this
    rw [h1, h2] at this
    exact this
  have hadj23 : vossAdj a m (.inr (j₂, z₂)) (.inr (j₃, z₃)) := by
    have := cycleSeq_adj_succ C hpos (idx 2)
    rw [← hidx_succ 2 (by omega)] at this
    change vossAdj a m (cycleSeq C (idx 2)) (cycleSeq C (idx 3)) at this
    rw [h2, h3] at this
    exact this
  have hj01 : j₀ = j₁ ∧ (z₀ = none ∨ z₁ = none) := by
    rcases z₀ with _ | _ <;> rcases z₁ with _ | _ <;> simp [vossAdj] at hadj01
    · exact ⟨hadj01, Or.inl rfl⟩
    · exact ⟨hadj01, Or.inr rfl⟩
  have hj12 : j₁ = j₂ := by
    rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;> simp [vossAdj] at hadj12 <;> exact hadj12
  have hj23 : j₂ = j₃ ∧ (z₂ = none ∨ z₃ = none) := by
    rcases z₂ with _ | _ <;> rcases z₃ with _ | _ <;> simp [vossAdj] at hadj23
    · exact ⟨hadj23, Or.inl rfl⟩
    · exact ⟨hadj23, Or.inr rfl⟩
  have hcenterA : ∃ s : Fin 4, s.val ≤ 1 ∧ cycleSeq C (idx s) = .inr (j₀, none) := by
    rcases hj01.2 with rfl | rfl
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, by rw [h1, ← hj01.1]⟩
  have hcenterB : ∃ s : Fin 4, 2 ≤ s.val ∧ cycleSeq C (idx s) = .inr (j₀, none) := by
    rcases hj23.2 with rfl | rfl
    · exact ⟨2, by omega, by rw [h2, ← hj12, ← hj01.1]⟩
    · exact ⟨3, by omega, by rw [h3, ← hj23.1, ← hj12, ← hj01.1]⟩
  obtain ⟨sA, hsA, hEqA⟩ := hcenterA
  obtain ⟨sB, hsB, hEqB⟩ := hcenterB
  have hsEq : sA = sB := hidx_inj (cycleSeq_injective C hC (hEqA.trans hEqB.symm))
  omega

/-- Every cycle in `vossGraph a m` (`a ≥ 1`) has length at most `4 * a`. -/
theorem vossGraph_cycle_length_le {a m : ℕ} (ha : 1 ≤ a) {u : VossVert a m}
    (C : (vossGraph a m).Walk u u) (hC : C.IsCycle) :
    C.length ≤ 4 * a := by
  by_cases h4 : 4 ≤ C.length
  · have hpos : 0 < C.length := by omega
    let shift : Fin 4 → Fin C.length → Fin C.length :=
      fun s t => ⟨(t.val + s.val) % C.length, Nat.mod_lt _ hpos⟩
    have hshift_bij : ∀ s : Fin 4, Function.Bijective (shift s) := by
      intro s
      have hinj : Function.Injective (shift s) := by
        intro t₁ t₂ heq
        have hmod : (t₁.val + s.val) % C.length = (t₂.val + s.val) % C.length :=
          congrArg Fin.val heq
        have h1 := t₁.isLt; have h2 := t₂.isLt; have hs := s.isLt
        apply Fin.ext
        by_cases c1 : t₁.val + s.val < C.length <;> by_cases c2 : t₂.val + s.val < C.length
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt c2] at hmod; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    let ind : Fin C.length → ℕ := fun t => if (cycleSeq C t).isLeft then 1 else 0
    have hrow : ∀ t : Fin C.length, 1 ≤ ∑ s : Fin 4, ind (shift s t) := by
      intro t
      obtain ⟨s, hs⟩ := exists_clique_in_four C hC h4 t
      have h1 : 1 ≤ ind (shift s t) := by simp [ind, shift, hs]
      exact h1.trans (Finset.single_le_sum (f := fun s : Fin 4 => ind (shift s t))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    have hsum_lb : C.length ≤ ∑ t : Fin C.length, ∑ s : Fin 4, ind (shift s t) := by
      calc C.length = ∑ _t : Fin C.length, (1 : ℕ) := by simp
        _ ≤ ∑ t : Fin C.length, ∑ s : Fin 4, ind (shift s t) :=
            Finset.sum_le_sum fun t _ => hrow t
    have hsum_eq : ∑ t : Fin C.length, ∑ s : Fin 4, ind (shift s t) =
        4 * ∑ t : Fin C.length, ind t := by
      rw [Finset.sum_comm]
      have hcol : ∀ s : Fin 4, ∑ t : Fin C.length, ind (shift s t) = ∑ t : Fin C.length, ind t := by
        intro s
        exact Fintype.sum_bijective (shift s) (hshift_bij s) _ _ fun _ => rfl
      simp [hcol]
    have hclique_le : ∑ t : Fin C.length, ind t ≤ a := by
      let Aset : Finset (Fin C.length) := Finset.univ.filter (fun t => (cycleSeq C t).isLeft)
      have hsum_card : ∑ t : Fin C.length, ind t = Aset.card := by
        rw [Finset.card_filter]
      rw [hsum_card]
      have hinj : ∀ t₁ ∈ Aset, ∀ t₂ ∈ Aset,
          (match cycleSeq C t₁ with | .inl i => i | .inr _ => ⟨0, by omega⟩) =
          (match cycleSeq C t₂ with | .inl i => i | .inr _ => ⟨0, by omega⟩) → t₁ = t₂ := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : (cycleSeq C t₁).isLeft := (Finset.mem_filter.mp ht₁).2
        have h2 : (cycleSeq C t₂).isLeft := (Finset.mem_filter.mp ht₂).2
        rcases hv1 : cycleSeq C t₁ with i₁ | _
        · rcases hv2 : cycleSeq C t₂ with i₂ | _
          · simp only [hv1, hv2] at heq
            exact cycleSeq_injective C hC (by rw [hv1, hv2, heq])
          · simp [hv2] at h2
        · simp [hv1] at h1
      calc Aset.card
        _ = (Aset.image (fun t => match cycleSeq C t with
              | .inl i => i | .inr _ => ⟨0, by omega⟩)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = a := Finset.card_fin a
    omega
  · omega

/-- Every cycle in `vossGraph a m` contains at least one vertex of the central clique `K_a`. -/
private lemma exists_clique_in_cycle (C : (vossGraph a m).Walk u u) (hC : C.IsCycle) :
    ∃ t : Fin C.length, (cycleSeq C t).isLeft := by
  have h3 : 3 ≤ C.length := hC.three_le_length
  by_cases h4 : 4 ≤ C.length
  · obtain ⟨s, hs⟩ := exists_clique_in_four C hC h4 ⟨0, by omega⟩
    exact ⟨_, hs⟩
  · have hlen3 : C.length = 3 := by omega
    by_contra hnone
    push Not at hnone
    have hinr : ∀ k (hk : k < C.length), ∃ j z, cycleSeq C ⟨k, hk⟩ = .inr (j, z) := by
      intro k hk
      have hnk := hnone ⟨k, hk⟩
      rcases hv : cycleSeq C ⟨k, hk⟩ with i | ⟨j, z⟩
      · rw [hv] at hnk
        simp at hnk
      · exact ⟨j, z, rfl⟩
    obtain ⟨j₀, z₀, h0⟩ := hinr 0 (by omega)
    obtain ⟨j₁, z₁, h1⟩ := hinr 1 (by omega)
    obtain ⟨j₂, z₂, h2⟩ := hinr 2 (by omega)
    have hadj01 : vossAdj a m (.inr (j₀, z₀)) (.inr (j₁, z₁)) := by
      have := cycleSeq_adj_succ C (by omega) ⟨0, by omega⟩
      have hm1 : (⟨(0 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hlen3])
      rw [hm1, h0, h1] at this
      exact this
    have hadj12 : vossAdj a m (.inr (j₁, z₁)) (.inr (j₂, z₂)) := by
      have := cycleSeq_adj_succ C (by omega) ⟨1, by omega⟩
      have hm2 : (⟨(1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = ⟨2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hlen3])
      rw [hm2, h1, h2] at this
      exact this
    have hadj20 : vossAdj a m (.inr (j₂, z₂)) (.inr (j₀, z₀)) := by
      have := cycleSeq_adj_succ C (by omega) ⟨2, by omega⟩
      have hm0 : (⟨(2 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hlen3])
      rw [hm0, h2, h0] at this
      exact this
    rcases z₀ with _ | _ <;> rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;>
      simp [vossAdj] at hadj01 hadj12 hadj20

/-- Every cycle in `vossGraph a m` completely avoids at least one star `j₀ : Fin (a + 1)`. -/
theorem vossGraph_exists_missed_star {a m : ℕ} {u : VossVert a m}
    (C : (vossGraph a m).Walk u u) (hC : C.IsCycle) :
    ∃ j₀ : Fin (a + 1), ∀ z : Option (Fin m), (Sum.inr (j₀, z) : VossVert a m) ∉ C.support := by
  have hpos : 0 < C.length := by have := hC.three_le_length; omega
  let step : Fin C.length → Fin C.length :=
    fun t => ⟨(t.val + 1) % C.length, Nat.mod_lt _ hpos⟩
  obtain ⟨t₀, ht₀⟩ := exists_clique_in_cycle C hC
  by_contra hall
  push Not at hall
  -- For every star j, find an entry edge from K_a into star j along C.
  have hentry : ∀ j : Fin (a + 1),
      ∃ (i : Fin a) (t : Fin C.length) (z : Option (Fin m)),
        cycleSeq C t = .inl i ∧ cycleSeq C (step t) = .inr (j, z) := by
    intro j
    obtain ⟨z₁, hz₁⟩ := hall j
    obtain ⟨t₁, ht₁⟩ := (mem_support_iff_exists_cycleSeq C hpos _).mp hz₁
    -- Walk forward from t₀ to t₁ along C to find the first transition into star j.
    let inStar : Fin C.length → Prop := fun t => ∃ z, cycleSeq C t = .inr (j, z)
    have hnot0 : ¬ inStar t₀ := by
      rintro ⟨z, hz⟩
      simp [hz] at ht₀
    have hin1 : inStar t₁ := ⟨z₁, ht₁⟩
    let d := (t₁.val + C.length - t₀.val) % C.length
    have hreach : ∀ k : ℕ,
        inStar ⟨(t₀.val + k) % C.length, Nat.mod_lt _ hpos⟩ →
        ∃ t : Fin C.length, ¬ inStar t ∧ inStar (step t) := by
      intro k
      induction k with
      | zero =>
        intro hcur
        have h0eq : (⟨(t₀.val + 0) % C.length, Nat.mod_lt _ hpos⟩ : Fin C.length) = t₀ := by
          apply Fin.ext; simp [Nat.mod_eq_of_lt t₀.isLt]
        rw [h0eq] at hcur
        exact absurd hcur hnot0
      | succ k ih =>
        intro hcur
        let prev : Fin C.length := ⟨(t₀.val + k) % C.length, Nat.mod_lt _ hpos⟩
        have hstep_prev : step prev = ⟨(t₀.val + (k + 1)) % C.length, Nat.mod_lt _ hpos⟩ := by
          apply Fin.ext
          simp only [step, prev, Nat.mod_add_mod, Nat.add_assoc]
        by_cases hprev : inStar prev
        · exact ih hprev
        · exact ⟨prev, hprev, hstep_prev ▸ hcur⟩
    have hd_eq : (⟨(t₀.val + d) % C.length, Nat.mod_lt _ hpos⟩ : Fin C.length) = t₁ := by
      apply Fin.ext
      have ht0 := t₀.isLt; have ht1 := t₁.isLt
      simp only [d]
      by_cases hle : t₀.val ≤ t₁.val
      · have hmod : (t₁.val + C.length - t₀.val) % C.length = t₁.val - t₀.val := by
          have : t₁.val + C.length - t₀.val = (t₁.val - t₀.val) + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : t₀.val + (t₁.val - t₀.val) = t₁.val := by omega
        rw [this, Nat.mod_eq_of_lt ht1]
      · have hmod : (t₁.val + C.length - t₀.val) % C.length = t₁.val + C.length - t₀.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : t₀.val + (t₁.val + C.length - t₀.val) = t₁.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht1]
    obtain ⟨t, hnt, hst⟩ := hreach d (hd_eq ▸ hin1)
    obtain ⟨z, hz⟩ := hst
    have hadj := cycleSeq_adj_succ C hpos t
    rcases hvt : cycleSeq C t with i | ⟨j', z'⟩
    · exact ⟨i, t, z, hvt, hz⟩
    · exfalso
      have h' : vossAdj a m (.inr (j', z')) (.inr (j, z)) := by
        change vossAdj a m (cycleSeq C t) (cycleSeq C (step t)) at hadj
        rw [hvt, hz] at hadj
        exact hadj
      have hjEq : j' = j := by
        rcases z' with _ | _ <;> rcases z with _ | _ <;> simp [vossAdj] at h' <;> exact h'
      exact hnt ⟨z', by rw [hvt, hjEq]⟩
  -- The entry vertex in K_a gives an injection Fin (a + 1) → Fin a, contradiction.
  choose φ t_of z_of hφ_inl hφ_step using hentry
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ heq
    have ht_eq : t_of j₁ = t_of j₂ :=
      cycleSeq_injective C hC (by rw [hφ_inl j₁, hφ_inl j₂, heq])
    have hstep_eq : cycleSeq C (step (t_of j₁)) = cycleSeq C (step (t_of j₂)) := by
      rw [ht_eq]
    rw [hφ_step j₁, hφ_step j₂] at hstep_eq
    exact (Prod.mk.inj (Sum.inr.inj hstep_eq)).1
  have hle := Fintype.card_le_of_injective φ hφ_inj
  simp at hle

/-- Every cycle in `vossGraph a m` fails to be a `D_ℓ`-cycle whenever `ℓ ≤ m + 1`. -/
theorem vossGraph_not_isDlCycle {a m ℓ : ℕ} (hℓ : ℓ ≤ m + 1) {u : VossVert a m}
    (C : (vossGraph a m).Walk u u) (hC : C.IsCycle) :
    ¬ IsDlCycle C ℓ := by
  obtain ⟨j₀, hj₀⟩ := vossGraph_exists_missed_star C hC
  let H := (vossGraph a m).induce (offWalk C)
  let center : offWalk C := ⟨.inr (j₀, none), hj₀ none⟩
  let c₀ : H.ConnectedComponent := H.connectedComponentMk center
  intro hDl
  have hlt : c₀.supp.ncard < ℓ := hDl c₀
  let f : Option (Fin m) → offWalk C := fun z => ⟨.inr (j₀, z), hj₀ z⟩
  have hf_mem : ∀ z : Option (Fin m), f z ∈ c₀.supp := by
    intro z
    show H.connectedComponentMk (f z) = H.connectedComponentMk center
    rcases z with _ | t
    · rfl
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (by
        show vossAdj a m (.inr (j₀, some t)) (.inr (j₀, none))
        rfl)
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ h
    exact (Prod.mk.inj (Sum.inr.inj (congrArg Subtype.val h))).2
  have hcard : m + 1 ≤ c₀.supp.ncard := by
    have hsub : Set.range f ⊆ c₀.supp := by
      rintro _ ⟨z, rfl⟩
      exact hf_mem z
    calc m + 1 = Fintype.card (Option (Fin m)) := by simp
      _ = (Set.range f).ncard := by
          rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card]
      _ ≤ c₀.supp.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

end CycleAnalysis

/-! ## Explicit cycle of length `4 * a` and exact circumference -/

section ExplicitCycle

/-- Periodic sequence of `4 * a` vertices cycling through `K_a` and the first `a` stars
`K_{1, m}` (using two leaves `0, 1 : Fin m` of each star). -/
private def cycleVert (a m : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) (t : ℕ) : VossVert a m :=
  let q : Fin a := ⟨(t / 4) % a, Nat.mod_lt _ (by omega)⟩
  match t % 4 with
  | 0 => .inl q
  | 1 => .inr (q.castSucc, some ⟨0, by omega⟩)
  | 2 => .inr (q.castSucc, none)
  | _ => .inr (q.castSucc, some ⟨1, by omega⟩)

private lemma cycleVert_adj (a m : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) (t : ℕ) :
    (vossGraph a m).Adj (cycleVert a m ha hm t) (cycleVert a m ha hm (t + 1)) := by
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h1 : (t + 1) % 4 = 1 := by omega
    simp [vossGraph, cycleVert, h, h1, vossAdj]
  · have h1 : (t + 1) % 4 = 2 := by omega
    have hd : (t + 1) / 4 = t / 4 := by omega
    simp [vossGraph, cycleVert, h, h1, hd, vossAdj]
  · have h1 : (t + 1) % 4 = 3 := by omega
    have hd : (t + 1) / 4 = t / 4 := by omega
    simp [vossGraph, cycleVert, h, h1, hd, vossAdj]
  · have h1 : (t + 1) % 4 = 0 := by omega
    simp [vossGraph, cycleVert, h, h1, vossAdj]

private def cycleWalkStep (a m : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) :
    (d k : ℕ) → (vossGraph a m).Walk (cycleVert a m ha hm k) (cycleVert a m ha hm (k + d))
  | 0, k => Walk.nil
  | d + 1, k =>
      (Walk.cons (cycleVert_adj a m ha hm k) (cycleWalkStep a m ha hm d (k + 1))).copy
        rfl (by congr 1; omega)

private lemma cycleWalkStep_length (a m : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) (d k : ℕ) :
    (cycleWalkStep a m ha hm d k).length = d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp [cycleWalkStep, ih]

private lemma cycleWalkStep_support (a m : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) (d k : ℕ) :
    (cycleWalkStep a m ha hm d k).support =
      (List.range (d + 1)).map (fun i => cycleVert a m ha hm (k + i)) := by
  induction d generalizing k with
  | zero => simp [cycleWalkStep]
  | succ d ih =>
    simp only [cycleWalkStep, Walk.support_copy, Walk.support_cons, ih,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 1
    congr 1
    apply List.map_congr_left
    intro i _
    congr 1; omega

private lemma cycleWalkStep_edges (a m : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) (d k : ℕ) :
    (cycleWalkStep a m ha hm d k).edges =
      (List.range d).map (fun i => s(cycleVert a m ha hm (k + i), cycleVert a m ha hm (k + i + 1))) := by
  induction d generalizing k with
  | zero => simp [cycleWalkStep]
  | succ d ih =>
    simp only [cycleWalkStep, Walk.edges_copy, Walk.edges_cons, ih,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    have h1 : k + 1 + i = k + (i + 1) := by omega
    rw [h1]

private lemma cycleVert_eq_mod (a m : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) {x y : ℕ}
    (h : cycleVert a m ha hm x = cycleVert a m ha hm y) :
    x % 4 = y % 4 ∧ (x / 4) % a = (y / 4) % a := by
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    simp [cycleVert, hx, hy, Fin.ext_iff] at h
  · exact ⟨by omega, h⟩
  · exact ⟨by omega, h⟩
  · exact ⟨by omega, h⟩
  · exact ⟨by omega, h⟩

/-- For `a ≥ 1` and `m ≥ 2`, `vossGraph a m` contains a cycle of length `4 * a`. -/
theorem vossGraph_exists_cycle_4a {a m : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) :
    ∃ (u : VossVert a m) (C : (vossGraph a m).Walk u u), C.IsCycle ∧ C.length = 4 * a := by
  have hwrap : cycleVert a m ha hm (0 + 4 * a) = cycleVert a m ha hm 0 := by
    simp [cycleVert]
  let C : (vossGraph a m).Walk (cycleVert a m ha hm 0) (cycleVert a m ha hm 0) :=
    (cycleWalkStep a m ha hm (4 * a) 0).copy rfl hwrap
  refine ⟨cycleVert a m ha hm 0, C, ?_, ?_⟩
  · have hlen : C.length = 4 * a := by
      simp [C, cycleWalkStep_length]
    have hne : C ≠ Walk.nil := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    have hsup_tail : C.support.tail =
        (List.range (4 * a)).map (fun i => cycleVert a m ha hm (i + 1)) := by
      simp only [C, Walk.support_copy, cycleWalkStep_support, List.range_succ_eq_map,
        List.map_cons, List.tail_cons, List.map_map]
      apply List.map_congr_left
      intro i _
      simp
    have hnodup_sup : C.support.tail.Nodup := by
      rw [hsup_tail]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      obtain ⟨hmod4, hmoda⟩ := cycleVert_eq_mod a m ha hm hxy
      by_cases h0 : (x + 1) % 4 = 0
      · have h0' : (y + 1) % 4 = 0 := by omega
        have hqx : 1 ≤ (x + 1) / 4 ∧ (x + 1) / 4 ≤ a := by omega
        have hqy : 1 ≤ (y + 1) / 4 ∧ (y + 1) / 4 ≤ a := by omega
        have hqeq : (x + 1) / 4 = (y + 1) / 4 := by
          by_cases hxa : (x + 1) / 4 = a <;> by_cases hya : (y + 1) / 4 = a
          · omega
          · rw [hxa, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmoda; omega
          · rw [hya, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmoda; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmoda; exact hmoda
        omega
      · have hqx : (x + 1) / 4 < a := by omega
        have hqy : (y + 1) / 4 < a := by omega
        rw [Nat.mod_eq_of_lt hqx, Nat.mod_eq_of_lt hqy] at hmoda
        omega
    have hedg : C.edges =
        (List.range (4 * a)).map
          (fun i => s(cycleVert a m ha hm i, cycleVert a m ha hm (i + 1))) := by
      simp [C, cycleWalkStep_edges]
    have hnodup_edg : C.edges.Nodup := by
      rw [hedg]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨hmod4, hmoda⟩ := cycleVert_eq_mod a m ha hm h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmoda
        omega
      · obtain ⟨hmod4a, _⟩ := cycleVert_eq_mod a m ha hm h1
        obtain ⟨hmod4b, _⟩ := cycleVert_eq_mod a m ha hm h2
        omega
    exact ⟨⟨⟨hnodup_edg⟩, hne⟩, hnodup_sup⟩
  · simp [C, cycleWalkStep_length]

/-- For `a ≥ 1` and `m ≥ 2`, the circumference of `vossGraph a m` is exactly `4 * a`. -/
theorem vossGraph_circumference {a m : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) :
    circumference (vossGraph a m) = 4 * a :=
  circumference_eq_of_bounds (vossGraph_exists_cycle_4a ha hm)
    (fun _ C hC => vossGraph_cycle_length_le ha C hC)

end ExplicitCycle

/-! ## Main disproof theorems for Voss's 1991 conjecture -/

/-- **Unified Disproof of Voss's 1991 Conjecture for All `k ≥ 5`**:
For every `k ≥ 5`, every `r ≥ max (2 * k) 12`, and every component-order threshold `ℓ : ℕ`,
the finite simple graph `G := vossGraph (r - 1) (max 2 ℓ)` satisfies:
- `IsKConnected G k`,
- `G.minDegree = r` (in particular `r ≤ G.minDegree` and `2 * k ≤ r`),
- `circumference G = 4 * (r - 1) < k * (r - k + 2)`,
- `G` has a longest cycle, and
- **every** cycle `C` of `G` (in particular every longest cycle) fails `IsDlCycle C ℓ`. -/
theorem voss_conjecture_counterexample_all_ge_five
    (k r ℓ : ℕ) (hk : 5 ≤ k) (hr2k : 2 * k ≤ r) (hr12 : 12 ≤ r) :
    let V := VossVert (r - 1) (max 2 ℓ)
    let G := vossGraph (r - 1) (max 2 ℓ)
    IsKConnected G k ∧
    G.minDegree = r ∧
    circumference G = 4 * (r - 1) ∧
    circumference G < k * (r - k + 2) ∧
    (∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ C.length = circumference G) ∧
    (∀ (u : V) (C : G.Walk u u), C.IsCycle → ¬ IsDlCycle C ℓ) := by
  have ha : 1 ≤ r - 1 := by omega
  have hm1 : 1 ≤ max 2 ℓ := by omega
  have hm2 : 2 ≤ max 2 ℓ := le_max_left 2 ℓ
  have hka : k ≤ r - 1 := by omega
  have hℓ : ℓ ≤ max 2 ℓ + 1 := by omega
  have hcirc : circumference (vossGraph (r - 1) (max 2 ℓ)) = 4 * (r - 1) :=
    vossGraph_circumference ha hm2
  have hlt : 4 * (r - 1) < k * (r - k + 2) := by
    have h1 : 4 * (r - 1) + 4 = 4 * r := by omega
    have h2 : k * (r - k + 2) + k * k = k * r + 2 * k := by
      have : (r - k + 2) + k = r + 2 := by omega
      nlinarith
    nlinarith
  refine ⟨vossGraph_isKConnected ha hka, ?_, hcirc, hcirc ▸ hlt, ?_, ?_⟩
  · rw [vossGraph_minDegree ha hm1]; omega
  · obtain ⟨u, C, hC, hlen⟩ := vossGraph_exists_cycle_4a ha hm2
    exact ⟨u, C, hC, hlen.trans hcirc.symm⟩
  · intro u C hC
    exact vossGraph_not_isDlCycle hℓ C hC

/-- **Disproof of Voss's 1991 Conjecture at `k = 5`** (with minimal parameter `r = 12`, `m = 3`,
giving a 59-vertex `5`-connected graph of minimum degree `12` and circumference
`44 < 45 = 5 * (12 - 5 + 2)` in which every cycle avoids a `K_{1, 3}` of order `4`). -/
theorem voss_conjecture_counterexample_k5_59 :
    let G := vossGraph 11 3
    Fintype.card (VossVert 11 3) = 59 ∧
    IsKConnected G 5 ∧
    G.minDegree = 12 ∧
    circumference G = 44 ∧
    circumference G < 5 * (12 - 5 + 2) ∧
    (∃ (u : VossVert 11 3) (C : G.Walk u u), C.IsCycle ∧ C.length = circumference G) ∧
    (∀ (u : VossVert 11 3) (C : G.Walk u u), C.IsCycle → ¬ IsDlCycle C 4) := by
  have hcirc : circumference (vossGraph 11 3) = 44 := by
    simpa using vossGraph_circumference (a := 11) (m := 3) (by omega) (by omega)
  refine ⟨by rw [card_vossVert], vossGraph_isKConnected (by omega) (by omega),
    vossGraph_minDegree (by omega) (by omega), hcirc, by omega, ?_, ?_⟩
  · obtain ⟨u, C, hC, hlen⟩ := vossGraph_exists_cycle_4a (a := 11) (m := 3) (by omega) (by omega)
    exact ⟨u, C, hC, by omega⟩
  · intro u C hC
    exact vossGraph_not_isDlCycle (by omega) C hC

end TruthMines.Results.VossCycles
