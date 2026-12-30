module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Ring
public import TruthMines.Results.TotalColoringIndependentBlowups.Defs
public import TruthMines.Core.Combinatorics.BipartiteListColoring

/-!
# Slot-Balanced Bipartite Transfer, Balanced Detachment, and Even-Multiplicity Total Colorings

Formalizes the bipartite-multigraph transfer and balanced-detachment reduction together with
Theorem 1 (even multiplicities) and sharpness of the `+ 2` total-coloring threshold:
* `hasBlockListEdgeColoring_of_arcWeights`: any nonnegative arc-multiplicity assignment `m` on `G`
  summing to `b u * b v` across each base edge `uv` with outgoing/incoming vertex loads bounded by
  `D * kL v` and `D * (b v - kL v)` yields `HasBlockListEdgeColoring G b D` via Galvin's theorem on
  slots followed by iterative vertex detachment using König's line-coloring theorem.
* `even_multiplicities_hasBlockListEdgeColoring`, `even_multiplicities_hasPrescribedBaseTotalExtension`
  (**Theorem 1**): whenever every `b v` is positive and even, `indepBlowup G b` is block-list
  `D`-edge-choosable and admits prescribed-base-color total extensions from any palette of size
  `D + 2` (`D = maxWeightedDeg G b`), including partial precolorings and arbitrary double graphs
  `G(2)`.
* `not_isTotalColorable_completeBipartite_succ`: `K_2(t) = K_{t,t}` is never `(t + 1)`-total-
  colorable for `t ≥ 1` (proving sharpness of `D + 2` in Theorem 1 at every even `t ≥ 2`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TotalColoringIndependentBlowups

open TruthMines.Core.Combinatorics.BipartiteListColoring

open SimpleGraph Finset

section DivPartitionHelper

/-- In `Fin (k * d)` with `0 < d`, dividing by `d` produces fibers of exact size `d` for every
`q : Fin k`. -/
private lemma card_div_fiber_eq {k d : ℕ} (hd : 0 < d) (q : Fin k) :
    (Finset.univ.filter (fun i : Fin (k * d) => i.1 / d = q.1)).card = d := by
  let emb : Fin d ↪ Fin (k * d) :=
    { toFun := fun r => ⟨q.1 * d + r.1, by
        calc q.1 * d + r.1 < q.1 * d + d := Nat.add_lt_add_left r.2 _
          _ = (q.1 + 1) * d := (Nat.add_one_mul q.1 d).symm
          _ ≤ k * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt q.2)⟩
      inj' := fun r₁ r₂ h => Fin.ext (by have h' := Fin.mk.inj h; omega) }
  have heq : Finset.univ.filter (fun i : Fin (k * d) => i.1 / d = q.1) =
      Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · intro hdiv
      refine ⟨⟨i.1 % d, Nat.mod_lt _ hd⟩, ?_⟩
      apply Fin.ext
      show q.1 * d + i.1 % d = i.1
      have hdm := Nat.div_add_mod i.1 d
      rw [hdiv, mul_comm d q.1] at hdm
      exact hdm
    · rintro ⟨r, hr⟩
      have hval : q.1 * d + r.1 = i.1 := congrArg Fin.val hr
      rw [← hval, mul_comm q.1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt r.2, add_zero]
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end DivPartitionHelper

section BalancedDetachmentCore

/-- Directed arc bundle indexed by base endpoints `(tail, head)` and multiplicity index `Fin (m u v)`. -/
private structure ArcItem (V : Type*) (m : V → V → ℕ) where
  tail : V
  head : V
  copy : Fin (m tail head)
deriving DecidableEq

private instance instFintypeArcItem {V : Type*} [Fintype V] (m : V → V → ℕ) :
    Fintype (ArcItem V m) :=
  Fintype.ofEquiv (Σ p : V × V, Fin (m p.1 p.2))
    { toFun := fun ⟨⟨u, v⟩, k⟩ => ⟨u, v, k⟩
      invFun := fun ⟨u, v, k⟩ => ⟨(u, v), k⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Phase 1 of transfer: partition directed arcs into `kL v` left slots and `b v - kL v` right
slots of degree at most `D`, then apply Galvin's list-edge-coloring theorem to obtain an arc
coloring `hue` with load at most `b v` per hue at every base vertex `v`. -/
private lemma exists_arc_hue_of_arcWeights {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (b : V → ℕ) {D : ℕ} (hDpos : 0 < D)
    (m : V → V → ℕ) (kL : V → ℕ)
    (hm_adj : ∀ u v : V, ¬ G.Adj u v → m u v = 0)
    (hkL : ∀ v : V, kL v ≤ b v)
    (hm_out : ∀ v : V, ∑ u : V, m v u ≤ D * kL v)
    (hm_in : ∀ v : V, ∑ u : V, m u v ≤ D * (b v - kL v))
    (L : Sym2 V → Finset C) (hL : ∀ e ∈ G.edgeSet, D ≤ (L e).card) :
    ∃ hue : ArcItem V m → C,
      (∀ a : ArcItem V m, hue a ∈ L s(a.tail, a.head)) ∧
      (∀ (v : V) (c : C),
        (Finset.univ.filter
          (fun a : ArcItem V m => (a.tail = v ∨ a.head = v) ∧ hue a = c)).card ≤ b v) := by
  classical
  have harc_adj : ∀ a : ArcItem V m, G.Adj a.tail a.head := by
    intro a
    by_contra hnot
    exact Nat.not_lt_zero a.copy.1 (hm_adj a.tail a.head hnot ▸ a.copy.2)
  let OutAt : V → Type _ := fun v => { a : ArcItem V m // a.tail = v }
  let InAt : V → Type _ := fun w => { a : ArcItem V m // a.head = w }
  have hcard_out : ∀ v : V, Fintype.card (OutAt v) = ∑ u : V, m v u := by
    intro v
    let eqv : OutAt v ≃ Σ u : V, Fin (m v u) :=
      { toFun := fun ⟨⟨v', u, k⟩, hv⟩ => ⟨u, hv ▸ k⟩
        invFun := fun ⟨u, k⟩ => ⟨⟨v, u, k⟩, rfl⟩
        left_inv := by rintro ⟨⟨v', u, k⟩, rfl⟩; rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr eqv]
    simp
  have hcard_in : ∀ w : V, Fintype.card (InAt w) = ∑ u : V, m u w := by
    intro w
    let eqv : InAt w ≃ Σ u : V, Fin (m u w) :=
      { toFun := fun ⟨⟨u, w', k⟩, hw⟩ => ⟨u, hw ▸ k⟩
        invFun := fun ⟨u, k⟩ => ⟨⟨u, w, k⟩, rfl⟩
        left_inv := by rintro ⟨⟨u, w', k⟩, rfl⟩; rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr eqv]
    simp
  let eqOut : ∀ v : V, OutAt v ≃ Fin (Fintype.card (OutAt v)) := fun v => Fintype.equivFin _
  let eqIn : ∀ w : V, InAt w ≃ Fin (Fintype.card (InAt w)) := fun w => Fintype.equivFin _
  let SlotL : Type _ := Σ v : V, Fin (kL v)
  let SlotR : Type _ := Σ w : V, Fin (b w - kL w)
  let src : ArcItem V m → SlotL := fun a =>
    ⟨a.tail, ⟨(eqOut a.tail ⟨a, rfl⟩).1 / D,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le
        ((eqOut a.tail ⟨a, rfl⟩).2.trans_eq (hcard_out a.tail)) (hm_out a.tail))⟩⟩
  let dst : ArcItem V m → SlotR := fun a =>
    ⟨a.head, ⟨(eqIn a.head ⟨a, rfl⟩).1 / D,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le
        ((eqIn a.head ⟨a, rfl⟩).2.trans_eq (hcard_in a.head)) (hm_in a.head))⟩⟩
  have hdegL : ∀ s : SlotL, (Finset.univ.filter (fun a : ArcItem V m => src a = s)).card ≤ D := by
    rintro ⟨v, q⟩
    calc (Finset.univ.filter (fun a : ArcItem V m => src a = ⟨v, q⟩)).card
        ≤ (Finset.univ : Finset (Fin D)).card := by
          refine Finset.card_le_card_of_injOn
            (fun a : ArcItem V m => (⟨(eqOut a.tail ⟨a, rfl⟩).1 % D, Nat.mod_lt _ hDpos⟩ : Fin D))
            (fun _ _ => Finset.mem_univ _) ?_
          intro a₁ ha₁ a₂ ha₂ hmodEq
          have hs₁ : src a₁ = ⟨v, q⟩ := (Finset.mem_filter.mp ha₁).2
          have hs₂ : src a₂ = ⟨v, q⟩ := (Finset.mem_filter.mp ha₂).2
          have hv₁ : a₁.tail = v := congrArg Sigma.fst hs₁
          have hv₂ : a₂.tail = v := congrArg Sigma.fst hs₂
          have hdiv₁ : (eqOut a₁.tail ⟨a₁, rfl⟩).1 / D = q.1 := by
            revert hs₁; dsimp only [src]; cases hv₁; intro hs₁
            exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hs₁).2)
          have hdiv₂ : (eqOut a₂.tail ⟨a₂, rfl⟩).1 / D = q.1 := by
            revert hs₂; dsimp only [src]; cases hv₂; intro hs₂
            exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hs₂).2)
          have hmod : (eqOut a₁.tail ⟨a₁, rfl⟩).1 % D = (eqOut a₂.tail ⟨a₂, rfl⟩).1 % D :=
            congrArg Fin.val hmodEq
          have hvalEq : (eqOut a₁.tail ⟨a₁, rfl⟩).1 = (eqOut a₂.tail ⟨a₂, rfl⟩).1 := by
            have hd1 := Nat.div_add_mod (eqOut a₁.tail ⟨a₁, rfl⟩).1 D
            have hd2 := Nat.div_add_mod (eqOut a₂.tail ⟨a₂, rfl⟩).1 D
            rw [hdiv₁] at hd1
            rw [hdiv₂, ← hmod] at hd2
            exact hd1.symm.trans hd2
          have hfinEq : eqOut v ⟨a₁, hv₁⟩ = eqOut v ⟨a₂, hv₂⟩ := by
            apply Fin.ext
            have hv1' : (eqOut v ⟨a₁, hv₁⟩).1 = (eqOut a₁.tail ⟨a₁, rfl⟩).1 := by
              cases hv₁; rfl
            have hv2' : (eqOut v ⟨a₂, hv₂⟩).1 = (eqOut a₂.tail ⟨a₂, rfl⟩).1 := by
              cases hv₂; rfl
            rw [hv1', hv2', hvalEq]
          exact congrArg Subtype.val ((eqOut v).injective hfinEq)
      _ = D := by simp
  have hdegR : ∀ t : SlotR, (Finset.univ.filter (fun a : ArcItem V m => dst a = t)).card ≤ D := by
    rintro ⟨w, q⟩
    calc (Finset.univ.filter (fun a : ArcItem V m => dst a = ⟨w, q⟩)).card
        ≤ (Finset.univ : Finset (Fin D)).card := by
          refine Finset.card_le_card_of_injOn
            (fun a : ArcItem V m => (⟨(eqIn a.head ⟨a, rfl⟩).1 % D, Nat.mod_lt _ hDpos⟩ : Fin D))
            (fun _ _ => Finset.mem_univ _) ?_
          intro a₁ ha₁ a₂ ha₂ hmodEq
          have hd₁ : dst a₁ = ⟨w, q⟩ := (Finset.mem_filter.mp ha₁).2
          have hd₂ : dst a₂ = ⟨w, q⟩ := (Finset.mem_filter.mp ha₂).2
          have hw₁ : a₁.head = w := congrArg Sigma.fst hd₁
          have hw₂ : a₂.head = w := congrArg Sigma.fst hd₂
          have hdiv₁ : (eqIn a₁.head ⟨a₁, rfl⟩).1 / D = q.1 := by
            revert hd₁; dsimp only [dst]; cases hw₁; intro hd₁
            exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hd₁).2)
          have hdiv₂ : (eqIn a₂.head ⟨a₂, rfl⟩).1 / D = q.1 := by
            revert hd₂; dsimp only [dst]; cases hw₂; intro hd₂
            exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hd₂).2)
          have hmod : (eqIn a₁.head ⟨a₁, rfl⟩).1 % D = (eqIn a₂.head ⟨a₂, rfl⟩).1 % D :=
            congrArg Fin.val hmodEq
          have hvalEq : (eqIn a₁.head ⟨a₁, rfl⟩).1 = (eqIn a₂.head ⟨a₂, rfl⟩).1 := by
            have hdm1 := Nat.div_add_mod (eqIn a₁.head ⟨a₁, rfl⟩).1 D
            have hdm2 := Nat.div_add_mod (eqIn a₂.head ⟨a₂, rfl⟩).1 D
            rw [hdiv₁] at hdm1
            rw [hdiv₂, ← hmod] at hdm2
            exact hdm1.symm.trans hdm2
          have hfinEq : eqIn w ⟨a₁, hw₁⟩ = eqIn w ⟨a₂, hw₂⟩ := by
            apply Fin.ext
            have hw1' : (eqIn w ⟨a₁, hw₁⟩).1 = (eqIn a₁.head ⟨a₁, rfl⟩).1 := by
              cases hw₁; rfl
            have hw2' : (eqIn w ⟨a₂, hw₂⟩).1 = (eqIn a₂.head ⟨a₂, rfl⟩).1 := by
              cases hw₂; rfl
            rw [hw1', hw2', hvalEq]
          exact congrArg Subtype.val ((eqIn w).injective hfinEq)
      _ = D := by simp
  let LArc : ArcItem V m → Finset C := fun a => L s(a.tail, a.head)
  have hLArc : ∀ a : ArcItem V m, D ≤ (LArc a).card := fun a =>
    hL s(a.tail, a.head) ((SimpleGraph.mem_edgeSet G).mpr (harc_adj a))
  obtain ⟨hue, hhue_mem, hhue_prop⟩ :=
    galvin_bipartite_list_edge_coloring src dst D hdegL hdegR LArc hLArc
  refine ⟨hue, hhue_mem, fun v c => ?_⟩
  let outC : Finset (ArcItem V m) := Finset.univ.filter (fun a => a.tail = v ∧ hue a = c)
  let inC : Finset (ArcItem V m) := Finset.univ.filter (fun a => a.head = v ∧ hue a = c)
  have hunion :
      Finset.univ.filter (fun a : ArcItem V m => (a.tail = v ∨ a.head = v) ∧ hue a = c) =
      outC ∪ inC := by
    ext a
    simp only [outC, inC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hout_le : outC.card ≤ kL v := by
    let slotsV : Finset SlotL := (Finset.univ : Finset (Fin (kL v))).map
      ⟨fun q => ⟨v, q⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    calc outC.card ≤ slotsV.card := by
          refine Finset.card_le_card_of_injOn src ?_ ?_
          · intro a ha
            have hv : a.tail = v := (Finset.mem_filter.mp ha).2.1
            cases hv
            exact Finset.mem_map.mpr ⟨(src a).2, Finset.mem_univ _, rfl⟩
          · intro a₁ ha₁ a₂ ha₂ hsrcEq
            by_contra hne
            have hc₁ : hue a₁ = c := (Finset.mem_filter.mp ha₁).2.2
            have hc₂ : hue a₂ = c := (Finset.mem_filter.mp ha₂).2.2
            exact (hhue_prop hne).1 hsrcEq (hc₁.trans hc₂.symm)
      _ = kL v := by simp [slotsV]
  have hin_le : inC.card ≤ b v - kL v := by
    let slotsW : Finset SlotR := (Finset.univ : Finset (Fin (b v - kL v))).map
      ⟨fun q => ⟨v, q⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    calc inC.card ≤ slotsW.card := by
          refine Finset.card_le_card_of_injOn dst ?_ ?_
          · intro a ha
            have hv : a.head = v := (Finset.mem_filter.mp ha).2.1
            cases hv
            exact Finset.mem_map.mpr ⟨(dst a).2, Finset.mem_univ _, rfl⟩
          · intro a₁ ha₁ a₂ ha₂ hdstEq
            by_contra hne
            have hc₁ : hue a₁ = c := (Finset.mem_filter.mp ha₁).2.2
            have hc₂ : hue a₂ = c := (Finset.mem_filter.mp ha₂).2.2
            exact (hhue_prop hne).2 hdstEq (hc₁.trans hc₂.symm)
      _ = b v - kL v := by simp [slotsW]
  rw [hunion]
  have hkl := hkL v
  calc (outC ∪ inC).card ≤ outC.card + inC.card := Finset.card_union_le outC inC
    _ ≤ kL v + (b v - kL v) := Nat.add_le_add hout_le hin_le
    _ = b v := by omega

/-- Phase 2 of transfer (Bahmanian–Rodger balanced detachment): given an arc coloring `hue` with at
most `b v` incident arcs of any single hue at `v` and `m u v + m v u = b u * b v` on edges `uv`,
iteratively split base vertices using König's line-coloring theorem to obtain a proper block-list
edge coloring of `indepBlowup G b`. -/
private lemma exists_blowup_coloring_of_arc_hue {V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ) (hb : ∀ v : V, 0 < b v)
    (m : V → V → ℕ)
    (hm_adj : ∀ u v : V, ¬ G.Adj u v → m u v = 0)
    (hm_sum : ∀ u v : V, G.Adj u v → m u v + m v u = b u * b v)
    (L : Sym2 V → Finset C)
    (hue : ArcItem V m → C)
    (hhue_mem : ∀ a : ArcItem V m, hue a ∈ L s(a.tail, a.head))
    (hhue_load : ∀ (v : V) (c : C),
      (Finset.univ.filter
        (fun a : ArcItem V m => (a.tail = v ∨ a.head = v) ∧ hue a = c)).card ≤ b v) :
    ∃ c : (indepBlowup G b).edgeSet → C,
      (∀ e : (indepBlowup G b).edgeSet, c e ∈ L (Sym2.map Sigma.fst (e : Sym2 (BlowupVert b)))) ∧
      IsProperEdgeColoring (indepBlowup G b) c := by
  classical
  have harc_adj : ∀ a : ArcItem V m, G.Adj a.tail a.head := by
    intro a
    by_contra hnot
    exact Nat.not_lt_zero a.copy.1 (hm_adj a.tail a.head hnot ▸ a.copy.2)
  let blockArcs : V → V → Finset (ArcItem V m) := fun u v =>
    Finset.univ.filter (fun a : ArcItem V m => s(a.tail, a.head) = s(u, v))
  have hblock_symm : ∀ u v : V, blockArcs u v = blockArcs v u := by
    intro u v
    refine Finset.filter_congr fun a _ => ?_
    rw [Sym2.eq_swap (a := u) (b := v)]
  have hblock_card : ∀ {u v : V}, G.Adj u v → (blockArcs u v).card = b u * b v := by
    intro u v hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    let dirUV : Finset (ArcItem V m) :=
      (Finset.univ : Finset (Fin (m u v))).map
        ⟨fun k => ⟨u, v, k⟩, fun _ _ h => by cases h; rfl⟩
    let dirVU : Finset (ArcItem V m) :=
      (Finset.univ : Finset (Fin (m v u))).map
        ⟨fun k => ⟨v, u, k⟩, fun _ _ h => by cases h; rfl⟩
    have heq : blockArcs u v = dirUV ∪ dirVU := by
      ext ⟨tu, hv, k⟩
      simp only [blockArcs, dirUV, dirVU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Sym2.eq_iff, Finset.mem_map]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨k, rfl⟩
        · exact Or.inr ⟨k, rfl⟩
      · rintro (⟨k', hk'⟩ | ⟨k', hk'⟩)
        · cases hk'; exact Or.inl ⟨rfl, rfl⟩
        · cases hk'; exact Or.inr ⟨rfl, rfl⟩
    have hdisj : Disjoint dirUV dirVU := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩
      exact hne (by cases hEq; rfl)
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin, hm_sum u v hadj]
  -- Vertex-by-vertex detachment induction
  have detach : ∀ (S : Finset V),
      ∃ idx : ∀ v : V, ArcItem V m → Fin (b v),
        (∀ v ∈ S, ∀ ⦃a₁ a₂ : ArcItem V m⦄, a₁ ≠ a₂ →
          (a₁.tail = v ∨ a₁.head = v) → (a₂.tail = v ∨ a₂.head = v) →
          idx v a₁ = idx v a₂ → hue a₁ ≠ hue a₂) ∧
        (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → ∀ (i : Fin (b u)) (j : Fin (b w)),
          ((blockArcs u w).filter (fun a => idx u a = i ∧ idx w a = j)).card = 1) ∧
        (∀ u ∈ S, ∀ w ∉ S, G.Adj u w → ∀ i : Fin (b u),
          ((blockArcs u w).filter (fun a => idx u a = i)).card = b w) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun v _ => ⟨0, hb v⟩, by simp, by simp, by simp⟩
    | @insert v S hvNotS ih =>
      obtain ⟨idx₀, hI1, hI2, hI3⟩ := ih
      have hex_grp : ∀ w : V, G.Adj v w →
          ∃ g : ArcItem V m → Fin (b w),
            (w ∈ S → g = idx₀ w) ∧
            (∀ j : Fin (b w), ((blockArcs v w).filter (fun a => g a = j)).card = b v) := by
        intro w hadj
        by_cases hwS : w ∈ S
        · refine ⟨idx₀ w, fun _ => rfl, fun j => ?_⟩
          rw [hblock_symm v w]
          exact hI3 w hwS v hvNotS hadj.symm j
        · have hcard_vw : Fintype.card { a : ArcItem V m // a ∈ blockArcs v w } = b w * b v := by
            rw [Fintype.card_coe, hblock_card hadj, mul_comm]
          let eqv : { a : ArcItem V m // a ∈ blockArcs v w } ≃ Fin (b w * b v) :=
            (Fintype.equivFin _).trans (finCongr hcard_vw)
          let g : ArcItem V m → Fin (b w) := fun a =>
            if hm : a ∈ blockArcs v w then
              ⟨(eqv ⟨a, hm⟩).1 / b v, Nat.div_lt_of_lt_mul (by
                rw [mul_comm (b v) (b w)]; exact (eqv ⟨a, hm⟩).2)⟩
            else ⟨0, hb w⟩
          refine ⟨g, fun h => (hwS h).elim, fun j => ?_⟩
          have hfib : ((blockArcs v w).filter (fun a => g a = j)).card =
              (Finset.univ.filter (fun k : Fin (b w * b v) => k.1 / b v = j.1)).card := by
            refine Finset.card_bij
              (fun a ha => eqv ⟨a, (Finset.mem_filter.mp ha).1⟩)
              (fun a ha => by
                rcases Finset.mem_filter.mp ha with ⟨hm, hgj⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa [g, hm, Fin.ext_iff] using hgj⟩)
              (fun a₁ ha₁ a₂ ha₂ hEq =>
                congrArg Subtype.val (eqv.injective hEq))
              (fun k hk => by
                let aSub := eqv.symm k
                refine ⟨aSub.1, Finset.mem_filter.mpr ⟨aSub.2, ?_⟩, by simp [aSub]⟩
                apply Fin.ext
                have hdiv : k.1 / b v = j.1 := (Finset.mem_filter.mp hk).2
                simp [g, aSub, aSub.2, hdiv])
          rw [hfib, card_div_fiber_eq (hb v) j]
      let grp : ∀ w : V, G.Adj v w → ArcItem V m → Fin (b w) :=
        fun w hadj => Classical.choose (hex_grp w hadj)
      have hgrp_S : ∀ (w : V) (hadj : G.Adj v w), w ∈ S → grp w hadj = idx₀ w :=
        fun w hadj => (Classical.choose_spec (hex_grp w hadj)).1
      have hgrp_card : ∀ (w : V) (hadj : G.Adj v w) (j : Fin (b w)),
          ((blockArcs v w).filter (fun a => grp w hadj a = j)).card = b v :=
        fun w hadj => (Classical.choose_spec (hex_grp w hadj)).2
      let IncV : Type _ := { a : ArcItem V m // a.tail = v ∨ a.head = v }
      let nbrOf : IncV → { w : V // w ∈ G.neighborFinset v } := fun ⟨a, hv⟩ =>
        if h1 : a.tail = v then
          ⟨a.head, (SimpleGraph.mem_neighborFinset G v a.head).mpr (h1 ▸ harc_adj a)⟩
        else
          have h2 : a.head = v := hv.resolve_left h1
          ⟨a.tail, (SimpleGraph.mem_neighborFinset G v a.tail).mpr (h2 ▸ (harc_adj a).symm)⟩
      have hnbr_iff : ∀ (x : IncV) (w : { w : V // w ∈ G.neighborFinset v }),
          nbrOf x = w ↔ x.1 ∈ blockArcs v w.1 := by
        rintro ⟨a, hv⟩ ⟨w, hw⟩
        have hvw : v ≠ w := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w).mp hw)
        constructor
        · intro hEq
          have hval : (nbrOf ⟨a, hv⟩).1 = w := congrArg Subtype.val hEq
          dsimp only [nbrOf] at hval
          split_ifs at hval with h1
          · change a.head = w at hval
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by dsimp; rw [h1, hval]⟩
          · change a.tail = w at hval
            have h2 : a.head = v := hv.resolve_left h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by dsimp; rw [hval, h2, Sym2.eq_swap]⟩
        · intro hmem
          apply Subtype.ext
          have hs : s(a.tail, a.head) = s(v, w) := (Finset.mem_filter.mp hmem).2
          dsimp only [nbrOf]
          split_ifs with h1
          · change a.head = w
            rcases Sym2.eq_iff.mp hs with ⟨_, hr⟩ | ⟨hl, _⟩
            · exact hr
            · exact (hvw (h1.symm.trans hl)).elim
          · change a.tail = w
            rcases Sym2.eq_iff.mp hs with ⟨hl, _⟩ | ⟨hl, _⟩
            · exact (h1 hl).elim
            · exact hl
      let GroupV : Type _ := Σ w : { w : V // w ∈ G.neighborFinset v }, Fin (b w.1)
      let leftEnd : IncV → GroupV := fun x =>
        let w := nbrOf x
        have hadj : G.Adj v w.1 := (SimpleGraph.mem_neighborFinset G v w.1).mp w.2
        ⟨w, grp w.1 hadj x.1⟩
      let PaletteV : Finset C := (Finset.univ : Finset IncV).image (fun x => hue x.1)
      let rightEnd : IncV → { c : C // c ∈ PaletteV } := fun x =>
        ⟨hue x.1, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      have hleft_card : ∀ g : GroupV,
          (Finset.univ.filter (fun x : IncV => leftEnd x = g)).card = b v := by
        rintro ⟨w, j⟩
        have hadj : G.Adj v w.1 := (SimpleGraph.mem_neighborFinset G v w.1).mp w.2
        rw [← hgrp_card w.1 hadj j]
        refine Finset.card_bij
          (fun (x : IncV) _ => x.1)
          (fun x hx => by
            have hEq : leftEnd x = ⟨w, j⟩ := (Finset.mem_filter.mp hx).2
            have hw_eq : nbrOf x = w := congrArg Sigma.fst hEq
            refine Finset.mem_filter.mpr ⟨(hnbr_iff x w).mp hw_eq, ?_⟩
            revert hEq; dsimp only [leftEnd]; rw [hw_eq]; intro hEq
            exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)
          (fun x₁ _ x₂ _ hEq => Subtype.ext hEq)
          (fun a ha => by
            rcases Finset.mem_filter.mp ha with ⟨hmem, hgj⟩
            have hv_a : a.tail = v ∨ a.head = v := by
              rcases Sym2.eq_iff.mp (Finset.mem_filter.mp hmem).2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact Or.inl h
              · exact Or.inr h
            let x : IncV := ⟨a, hv_a⟩
            have hw_eq : nbrOf x = w := (hnbr_iff x w).mpr hmem
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, rfl⟩
            dsimp only [leftEnd]
            revert hgj
            have htmp : nbrOf x = w := hw_eq
            generalize nbrOf x = w' at htmp
            subst htmp
            intro hgj
            exact congrArg (Sigma.mk _) hgj)
      have hright_le : ∀ c : { c : C // c ∈ PaletteV },
          (Finset.univ.filter (fun x : IncV => rightEnd x = c)).card ≤ b v := by
        rintro ⟨c, hcP⟩
        calc (Finset.univ.filter (fun x : IncV => rightEnd x = ⟨c, hcP⟩)).card
            ≤ (Finset.univ.filter
                (fun a : ArcItem V m => (a.tail = v ∨ a.head = v) ∧ hue a = c)).card := by
              refine Finset.card_le_card_of_injOn (fun x : IncV => x.1)
                (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2,
                  congrArg Subtype.val (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ _ _ hEq => Subtype.ext hEq)
          _ ≤ b v := hhue_load v c
      obtain ⟨newIdx, hnew_prop⟩ :=
        konig_bipartite_edge_coloring leftEnd rightEnd (b v)
          (fun g => le_of_eq (hleft_card g)) hright_le
      let idx : ∀ u : V, ArcItem V m → Fin (b u) := fun u a =>
        if hu : u = v then
          hu ▸ (if hv : a.tail = v ∨ a.head = v then newIdx ⟨a, hv⟩ else ⟨0, hb v⟩)
        else idx₀ u a
      have hidx_v : ∀ (a : ArcItem V m) (hv : a.tail = v ∨ a.head = v),
          idx v a = newIdx ⟨a, hv⟩ := by
        intro a hv; simp [idx, hv]
      have hidx_ne : ∀ {u : V}, u ≠ v → idx u = idx₀ u := by
        intro u huv; ext a; simp [idx, huv]
      have hgroup_one : ∀ (w : V) (hadj : G.Adj v w) (i : Fin (b v)) (j : Fin (b w)),
          ((blockArcs v w).filter (fun a => idx v a = i ∧ grp w hadj a = j)).card = 1 := by
        intro w hadj i j
        let wSub : { u : V // u ∈ G.neighborFinset v } :=
          ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hadj⟩
        let fibG : Finset IncV := Finset.univ.filter (fun x : IncV => leftEnd x = ⟨wSub, j⟩)
        have hfib_card : Fintype.card { x : IncV // x ∈ fibG } = Fintype.card (Fin (b v)) := by
          rw [Fintype.card_coe, hleft_card ⟨wSub, j⟩, Fintype.card_fin]
        let mapIdx : { x : IncV // x ∈ fibG } → Fin (b v) := fun x => newIdx x.1
        have hmap_inj : Function.Injective mapIdx := by
          rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
          apply Subtype.ext
          by_contra hx_ne
          have hl₁ := (Finset.mem_filter.mp hx₁).2
          have hl₂ := (Finset.mem_filter.mp hx₂).2
          exact (hnew_prop hx_ne).1 (hl₁.trans hl₂.symm) hEq
        have hmap_bij : Function.Bijective mapIdx :=
          (Fintype.bijective_iff_injective_and_card mapIdx).mpr ⟨hmap_inj, hfib_card⟩
        obtain ⟨⟨x₀, hx₀⟩, hx₀_eq⟩ := hmap_bij.2 i
        have hx₀_new : newIdx x₀ = i := hx₀_eq
        have hx₀_mem : x₀.1 ∈ (blockArcs v w).filter (fun a => idx v a = i ∧ grp w hadj a = j) := by
          have hl₀ : leftEnd x₀ = ⟨wSub, j⟩ := (Finset.mem_filter.mp hx₀).2
          have hw₀ : nbrOf x₀ = wSub := congrArg Sigma.fst hl₀
          have hblk : x₀.1 ∈ blockArcs v w := (hnbr_iff x₀ wSub).mp hw₀
          have hgrp₀ : grp w hadj x₀.1 = j := by
            revert hl₀; dsimp only [leftEnd]; rw [hw₀]; intro hl₀
            exact eq_of_heq (Sigma.mk.inj_iff.mp hl₀).2
          exact Finset.mem_filter.mpr ⟨hblk, ⟨(hidx_v x₀.1 x₀.2).trans hx₀_new, hgrp₀⟩⟩
        rw [Finset.card_eq_one]
        refine ⟨x₀.1, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀_mem, fun a ha => ?_⟩⟩
        rcases Finset.mem_filter.mp ha with ⟨hablk, ha_i, ha_j⟩
        have hv_a : a.tail = v ∨ a.head = v := by
          rcases Sym2.eq_iff.mp (Finset.mem_filter.mp hablk).2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
        let xa : IncV := ⟨a, hv_a⟩
        have hwa : nbrOf xa = wSub := (hnbr_iff xa wSub).mpr hablk
        have hla : leftEnd xa = ⟨wSub, j⟩ := by
          dsimp only [leftEnd]
          revert ha_j
          have htmp : nbrOf xa = wSub := hwa
          generalize nbrOf xa = w' at htmp
          subst htmp
          intro ha_j
          exact congrArg (Sigma.mk _) ha_j
        have hxa_fib : xa ∈ fibG := Finset.mem_filter.mpr ⟨Finset.mem_univ xa, hla⟩
        have hmap_eq : mapIdx ⟨xa, hxa_fib⟩ = mapIdx ⟨x₀, hx₀⟩ := by
          show newIdx xa = newIdx x₀
          rw [← hidx_v a hv_a, ha_i, hx₀_new]
        exact congrArg (fun z => z.1.1) (hmap_inj hmap_eq)
      refine ⟨idx, ?_, ?_, ?_⟩
      · intro u hu a₁ a₂ hne ha₁ ha₂ hidxEq hhueEq
        rcases Finset.mem_insert.mp hu with huEq | huS
        · subst huEq
          rw [hidx_v a₁ ha₁, hidx_v a₂ ha₂] at hidxEq
          have hx_ne : (⟨a₁, ha₁⟩ : IncV) ≠ ⟨a₂, ha₂⟩ := fun h => hne (congrArg Subtype.val h)
          have hrEq : rightEnd ⟨a₁, ha₁⟩ = rightEnd ⟨a₂, ha₂⟩ := Subtype.ext hhueEq
          exact (hnew_prop hx_ne).2 hrEq hidxEq
        · have huv : u ≠ v := fun h => hvNotS (h ▸ huS)
          rw [hidx_ne huv] at hidxEq
          exact hI1 u huS hne ha₁ ha₂ hidxEq hhueEq
      · intro u hu w hw hadj i j
        rcases Finset.mem_insert.mp hu with huEq | huS
        · subst huEq
          rcases Finset.mem_insert.mp hw with hwEq | hwS
          · rw [hwEq] at hadj
            exact (G.loopless.irrefl _ hadj).elim
          · have hvw : w ≠ u := fun h => hvNotS (h ▸ hwS)
            rw [hidx_ne hvw, ← hgrp_S w hadj hwS]
            exact hgroup_one w hadj i j
        · rcases Finset.mem_insert.mp hw with hwEq | hwS
          · subst hwEq
            have huv : u ≠ w := fun h => hvNotS (h ▸ huS)
            rw [hidx_ne huv, hblock_symm u w, ← hgrp_S u hadj.symm huS]
            have heq_f : (blockArcs w u).filter (fun a => grp u hadj.symm a = i ∧ idx w a = j) =
                (blockArcs w u).filter (fun a => idx w a = j ∧ grp u hadj.symm a = i) :=
              Finset.filter_congr fun _ _ => and_comm
            rw [heq_f]
            exact hgroup_one u hadj.symm j i
          · have huv : u ≠ v := fun h => hvNotS (h ▸ huS)
            have hvw : w ≠ v := fun h => hvNotS (h ▸ hwS)
            rw [hidx_ne huv, hidx_ne hvw]
            exact hI2 u huS w hwS hadj i j
      · intro u hu w hwNot hadj i
        have hwNotS : w ∉ S := fun h => hwNot (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hu with huEq | huS
        · subst huEq
          have hpart : ((blockArcs u w).filter (fun a => idx u a = i)).card =
              ∑ j : Fin (b w),
                ((blockArcs u w).filter (fun a => idx u a = i ∧ grp w hadj a = j)).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext a
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨h1, h2⟩ => ⟨grp w hadj a, h1, h2, rfl⟩,
                fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
            · intro j₁ _ j₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro a h₁ h₂
              exact hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)
          rw [hpart]
          simp [hgroup_one w hadj i]
        · have huv : u ≠ v := fun h => hvNotS (h ▸ huS)
          rw [hidx_ne huv]
          exact hI3 u huS w hwNotS hadj i
  obtain ⟨idx, hproper_v, hbij_block, _⟩ := detach Finset.univ
  have hex_uniq_arc : ∀ (p q : BlowupVert b), G.Adj p.1 q.1 →
      ∃! a : ArcItem V m, s(a.tail, a.head) = s(p.1, q.1) ∧ idx p.1 a = p.2 ∧ idx q.1 a = q.2 := by
    intro p q hadj
    have hc1 := hbij_block p.1 (Finset.mem_univ _) q.1 (Finset.mem_univ _) hadj p.2 q.2
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
    have ha_mem : a ∈ (blockArcs p.1 q.1).filter (fun x => idx p.1 x = p.2 ∧ idx q.1 x = q.2) :=
      ha_eq ▸ Finset.mem_singleton_self a
    rcases Finset.mem_filter.mp ha_mem with ⟨hablk, hi, hj⟩
    refine ⟨a, ⟨(Finset.mem_filter.mp hablk).2, hi, hj⟩, fun a' ⟨hs', hi', hj'⟩ => ?_⟩
    have hm' : a' ∈ (blockArcs p.1 q.1).filter (fun x => idx p.1 x = p.2 ∧ idx q.1 x = q.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a', hs'⟩, hi', hj'⟩
    rw [ha_eq] at hm'
    exact Finset.mem_singleton.mp hm'
  have harcOf_edge : ∀ e : (indepBlowup G b).edgeSet,
      ∃! a : ArcItem V m, ∀ p q : BlowupVert b, (e : Sym2 (BlowupVert b)) = s(p, q) →
        s(a.tail, a.head) = s(p.1, q.1) ∧ idx p.1 a = p.2 ∧ idx q.1 a = q.2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ p₀ q₀ =>
      have hadj : G.Adj p₀.1 q₀.1 := (SimpleGraph.mem_edgeSet (indepBlowup G b)).mp he
      obtain ⟨a₀, ⟨hs₀, hp₀, hq₀⟩, huniq₀⟩ := hex_uniq_arc p₀ q₀ hadj
      refine ⟨a₀, ?_, ?_⟩
      · intro p q hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hs₀, hp₀, hq₀⟩
        · exact ⟨hs₀.trans Sym2.eq_swap, hq₀, hp₀⟩
      · intro a' ha'
        exact huniq₀ a' (ha' p₀ q₀ rfl)
  let arcOf : (indepBlowup G b).edgeSet → ArcItem V m := fun e => Classical.choose (harcOf_edge e)
  have harcOf_spec : ∀ (e : (indepBlowup G b).edgeSet) (p q : BlowupVert b),
      (e : Sym2 (BlowupVert b)) = s(p, q) →
      s((arcOf e).tail, (arcOf e).head) = s(p.1, q.1) ∧
      idx p.1 (arcOf e) = p.2 ∧ idx q.1 (arcOf e) = q.2 :=
    fun e => (Classical.choose_spec (harcOf_edge e)).1
  let col : (indepBlowup G b).edgeSet → C := fun e => hue (arcOf e)
  refine ⟨col, ?_, ?_⟩
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ p q =>
      have hsp := harcOf_spec ⟨s(p, q), he⟩ p q rfl
      have hmem := hhue_mem (arcOf ⟨s(p, q), he⟩)
      dsimp only [col]
      have hmap : Sym2.map Sigma.fst (s(p, q) : Sym2 (BlowupVert b)) = s(p.1, q.1) := rfl
      rw [hmap, ← hsp.1]
      exact hmem
  · intro e₁ e₂ hne w hw₁ hw₂
    rcases e₁ with ⟨e₁v, he₁⟩
    rcases e₂ with ⟨e₂v, he₂⟩
    induction e₁v using Sym2.ind with
    | _ p₁ q₁ =>
      induction e₂v using Sym2.ind with
      | _ p₂ q₂ =>
        have hex₁ : ∃ u₁ : BlowupVert b, s(p₁, q₁) = s(w, u₁) := by
          rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
          · exact ⟨q₁, rfl⟩
          · exact ⟨p₁, Sym2.eq_swap⟩
        have hex₂ : ∃ u₂ : BlowupVert b, s(p₂, q₂) = s(w, u₂) := by
          rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
          · exact ⟨q₂, rfl⟩
          · exact ⟨p₂, Sym2.eq_swap⟩
        obtain ⟨u₁, hu₁⟩ := hex₁
        obtain ⟨u₂, hu₂⟩ := hex₂
        let a₁ := arcOf ⟨s(p₁, q₁), he₁⟩
        let a₂ := arcOf ⟨s(p₂, q₂), he₂⟩
        have hsp₁ := harcOf_spec ⟨s(p₁, q₁), he₁⟩ w u₁ hu₁
        have hsp₂ := harcOf_spec ⟨s(p₂, q₂), he₂⟩ w u₂ hu₂
        have hadj₁ : G.Adj w.1 u₁.1 := by
          have : s(w, u₁) ∈ (indepBlowup G b).edgeSet := hu₁ ▸ he₁
          exact (SimpleGraph.mem_edgeSet (indepBlowup G b)).mp this
        have hadj₂ : G.Adj w.1 u₂.1 := by
          have : s(w, u₂) ∈ (indepBlowup G b).edgeSet := hu₂ ▸ he₂
          exact (SimpleGraph.mem_edgeSet (indepBlowup G b)).mp this
        have ha_ne : a₁ ≠ a₂ := by
          intro haEq
          have hs₂ : s(a₁.tail, a₁.head) = s(w.1, u₂.1) := by
            have h := hsp₂.1
            change s(a₂.tail, a₂.head) = s(w.1, u₂.1) at h
            rwa [← haEq] at h
          have hsEq : s(w.1, u₁.1) = s(w.1, u₂.1) := hsp₁.1.symm.trans hs₂
          have huBase : u₁.1 = u₂.1 := by
            rcases Sym2.eq_iff.mp hsEq with ⟨_, hr⟩ | ⟨hl, _⟩
            · exact hr
            · exact (G.ne_of_adj hadj₂ hl).elim
          have hj₂ : idx u₂.1 a₁ = u₂.2 := by
            have h := hsp₂.2.2
            change idx u₂.1 a₂ = u₂.2 at h
            rwa [← haEq] at h
          have huEq : u₁ = u₂ := by
            rcases u₁ with ⟨v₁, j₁⟩
            rcases u₂ with ⟨v₂, j₂⟩
            dsimp only at huBase hsp₁ hj₂
            subst huBase
            have hj : j₁ = j₂ := hsp₁.2.2.symm.trans hj₂
            rw [hj]
          apply hne
          apply Subtype.ext
          dsimp only
          rw [hu₁, hu₂, huEq]
        have hinc₁ : a₁.tail = w.1 ∨ a₁.head = w.1 := by
          rcases Sym2.eq_iff.mp hsp₁.1 with ⟨h, _⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
        have hinc₂ : a₂.tail = w.1 ∨ a₂.head = w.1 := by
          rcases Sym2.eq_iff.mp hsp₂.1 with ⟨h, _⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
        exact hproper_v w.1 (Finset.mem_univ _) ha_ne hinc₁ hinc₂
          (hsp₁.2.1.trans hsp₂.2.1.symm)

/-- **Slot-Balanced Bipartite Transfer and Balanced Detachment**: if `m : V → V → ℕ` vanishes off
edges of `G`, sums to `b u * b v` on every edge `uv`, and satisfies the outgoing/incoming slot
bounds `∑_u m v u ≤ D * kL v` and `∑_u m u v ≤ D * (b v - kL v)` with `kL v ≤ b v` and `0 < b v`,
then `indepBlowup G b` is block-list `D`-edge-choosable. -/
theorem hasBlockListEdgeColoring_of_arcWeights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ) (hb : ∀ v : V, 0 < b v)
    (D : ℕ) (m : V → V → ℕ) (kL : V → ℕ)
    (hm_adj : ∀ u v : V, ¬ G.Adj u v → m u v = 0)
    (hm_sum : ∀ u v : V, G.Adj u v → m u v + m v u = b u * b v)
    (hkL : ∀ v : V, kL v ≤ b v)
    (hm_out : ∀ v : V, ∑ u : V, m v u ≤ D * kL v)
    (hm_in : ∀ v : V, ∑ u : V, m u v ≤ D * (b v - kL v)) :
    HasBlockListEdgeColoring G b D := by
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · intro C L _
    have hno_adj : ∀ p q : BlowupVert b, ¬ (indepBlowup G b).Adj p q := by
      intro p q hadj
      have hle := hm_out p.1
      simp only [zero_mul, Nat.le_zero] at hle
      have hm0 : m p.1 q.1 = 0 := by
        have h1 : m p.1 q.1 ≤ ∑ u : V, m p.1 u :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.1)
        omega
      have hm0' : m q.1 p.1 = 0 := by
        have hle' := hm_out q.1
        simp only [zero_mul, Nat.le_zero] at hle'
        have h1 : m q.1 p.1 ≤ ∑ u : V, m q.1 u :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.1)
        omega
      have hsum := hm_sum p.1 q.1 hadj
      have hpos : 0 < b p.1 * b q.1 := Nat.mul_pos (hb p.1) (hb q.1)
      omega
    have hemp : IsEmpty (indepBlowup G b).edgeSet := by
      refine ⟨fun ⟨e, he⟩ => ?_⟩
      induction e using Sym2.ind with
      | _ p q => exact hno_adj p q ((SimpleGraph.mem_edgeSet _).mp he)
    exact ⟨fun e => (IsEmpty.false e).elim, fun e => (IsEmpty.false e).elim,
      fun e₁ => (IsEmpty.false e₁).elim⟩
  · intro C L hL
    let _ : DecidableEq C := Classical.decEq C
    obtain ⟨hue, hhue_mem, hhue_load⟩ :=
      exists_arc_hue_of_arcWeights G b hDpos m kL hm_adj hkL hm_out hm_in L hL
    exact exists_blowup_coloring_of_arc_hue G b hb m hm_adj hm_sum L hue hhue_mem hhue_load

end BalancedDetachmentCore

section EvenMultiplicities

/-- **Theorem 1 (even multiplicities — block-list edge coloring)**: for any finite simple graph `G`
and positive even multiplicities `b : V → ℕ`, `indepBlowup G b` admits a proper edge coloring from
every block-list assignment of size at least `D = maxWeightedDeg G b`. -/
theorem even_multiplicities_hasBlockListEdgeColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ)
    (hb_pos : ∀ v : V, 0 < b v) (hb_even : ∀ v : V, Even (b v)) :
    HasBlockListEdgeColoring G b (maxWeightedDeg G b) := by
  let kL : V → ℕ := fun v => b v / 2
  have htwo_kL : ∀ v : V, 2 * kL v = b v := by
    intro v
    rcases hb_even v with ⟨k, hk⟩
    dsimp [kL]; omega
  let m : V → V → ℕ := fun u v => if G.Adj u v then 2 * kL u * kL v else 0
  refine hasBlockListEdgeColoring_of_arcWeights G b hb_pos (maxWeightedDeg G b) m kL
    (fun u v h => by simp [m, h]) ?_ (fun v => by have := htwo_kL v; omega) ?_ ?_
  · intro u v hadj
    have hadj' : G.Adj v u := hadj.symm
    simp only [m, hadj, hadj', ↓reduceIte]
    have hmul : 2 * kL u * kL v + 2 * kL v * kL u = (2 * kL u) * (2 * kL v) := by ring
    rw [hmul, htwo_kL u, htwo_kL v]
  · intro v
    have hsum : ∑ u : V, m v u = weightedDeg G b v * kL v := by
      have h1 : ∑ u : V, m v u = ∑ u ∈ G.neighborFinset v, (2 * kL v * kL u) := by
        rw [← Finset.sum_filter (G.Adj v)]
        refine Finset.sum_congr ?_ fun u _ => rfl
        ext u; simp [SimpleGraph.mem_neighborFinset]
      rw [h1]
      calc ∑ u ∈ G.neighborFinset v, (2 * kL v * kL u)
          = ∑ u ∈ G.neighborFinset v, b u * kL v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            calc 2 * kL v * kL u = (2 * kL u) * kL v := by ring
              _ = b u * kL v := by rw [htwo_kL u]
        _ = (∑ u ∈ G.neighborFinset v, b u) * kL v := (Finset.sum_mul _ _ _).symm
        _ = weightedDeg G b v * kL v := rfl
    rw [hsum]
    exact Nat.mul_le_mul_right (kL v) (weightedDeg_le_maxWeightedDeg G b v)
  · intro v
    have hrem : b v - kL v = kL v := by have := htwo_kL v; omega
    rw [hrem]
    have hsum : ∑ u : V, m u v = weightedDeg G b v * kL v := by
      have h1 : ∑ u : V, m u v = ∑ u ∈ G.neighborFinset v, (2 * kL u * kL v) := by
        have hEq : (fun u : V => m u v) = (fun u : V => if G.Adj v u then 2 * kL u * kL v else 0) := by
          ext u
          by_cases h : G.Adj u v
          · simp [m, h, h.symm]
          · have h' : ¬ G.Adj v u := fun hv => h hv.symm
            simp [m, h, h']
        rw [hEq, ← Finset.sum_filter (G.Adj v)]
        refine Finset.sum_congr ?_ fun u _ => rfl
        ext u; simp [SimpleGraph.mem_neighborFinset]
      rw [h1]
      calc ∑ u ∈ G.neighborFinset v, (2 * kL u * kL v)
          = ∑ u ∈ G.neighborFinset v, b u * kL v :=
            Finset.sum_congr rfl fun u _ => by rw [htwo_kL u]
        _ = (∑ u ∈ G.neighborFinset v, b u) * kL v := (Finset.sum_mul _ _ _).symm
        _ = weightedDeg G b v * kL v := rfl
    rw [hsum]
    exact Nat.mul_le_mul_right (kL v) (weightedDeg_le_maxWeightedDeg G b v)

/-- **Theorem 1 (even multiplicities — prescribed-base-color total extension)**: if every `b v` is
positive and even, every proper base vertex precoloring of `G` from a palette `P` of size at least
`maxWeightedDeg G b + 2` extends to a proper total coloring of `indepBlowup G b` using `P` with
each fiber retaining its base vertex's color. -/
theorem even_multiplicities_hasPrescribedBaseTotalExtension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ)
    (hb_pos : ∀ v : V, 0 < b v) (hb_even : ∀ v : V, Even (b v)) :
    HasPrescribedBaseTotalExtension G b (maxWeightedDeg G b + 2) :=
  hasPrescribedBaseTotalExtension_of_hasBlockListEdgeColoring G b (maxWeightedDeg G b)
    (even_multiplicities_hasBlockListEdgeColoring G b hb_pos hb_even)

/-- **Partial base precoloring extension for even multiplicities**: any proper partial precoloring
on `S ⊆ V` from a palette `P` of size at least `maxWeightedDeg G b + 2` completes to a proper base
coloring and extends to a proper total coloring of `indepBlowup G b` in `P`. -/
theorem even_multiplicities_partial_precoloring_total_extension {V C : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ)
    (hb_pos : ∀ v : V, 0 < b v) (hb_even : ∀ v : V, Even (b v))
    (P : Finset C) (hP : maxWeightedDeg G b + 2 ≤ P.card)
    (S : Finset V) (cv₀ : V → C)
    (hmem : ∀ v ∈ S, cv₀ v ∈ P)
    (hprop : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.Adj u v → cv₀ u ≠ cv₀ v) :
    ∃ (cv : V → C) (ce : (indepBlowup G b).edgeSet → C),
      (∀ v ∈ S, cv v = cv₀ v) ∧
      (∀ v : V, cv v ∈ P) ∧
      (∀ e : (indepBlowup G b).edgeSet, ce e ∈ P) ∧
      IsProperTotalColoring (indepBlowup G b) (fun p => cv p.1) ce := by
  have hmax : G.maxDegree + 1 ≤ P.card := by
    have hle := maxDegree_le_maxWeightedDeg G b hb_pos
    omega
  obtain ⟨cv, hcv_eq, hcv_mem, hcv_prop⟩ :=
    exists_greedy_vertex_precoloring_extension G P hmax S cv₀ hmem hprop
  let L : Sym2 V → Finset C := fun e =>
    P.filter (fun c => ∀ v : V, v ∈ e → c ≠ cv v)
  have hL : ∀ e ∈ G.edgeSet, maxWeightedDeg G b ≤ (L e).card := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have heq : L s(u, v) = (P.erase (cv u)).erase (cv v) := by
        ext c
        simp only [L, Finset.mem_filter, Sym2.mem_iff, Finset.mem_erase]
        constructor
        · rintro ⟨hcP, hne⟩
          exact ⟨hne v (Or.inr rfl), hne u (Or.inl rfl), hcP⟩
        · rintro ⟨hcv', hcu', hcP⟩
          refine ⟨hcP, ?_⟩
          rintro w (rfl | rfl)
          · exact hcu'
          · exact hcv'
      rw [heq]
      have h1 : P.card - 1 ≤ (P.erase (cv u)).card := Finset.pred_card_le_card_erase
      have h2 : (P.erase (cv u)).card - 1 ≤ ((P.erase (cv u)).erase (cv v)).card :=
        Finset.pred_card_le_card_erase
      omega
  let eqP : { c : C // c ∈ P } ≃ Fin P.card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe P))
  let Lfin : Sym2 V → Finset (Fin P.card) := fun e =>
    Finset.univ.filter (fun k : Fin P.card => (eqP.symm k).1 ∈ L e)
  have hLfin : ∀ e ∈ G.edgeSet, maxWeightedDeg G b ≤ (Lfin e).card := by
    intro e he
    have hcard_eq : (Lfin e).card = (L e).card := by
      have hc1 : (Lfin e).card = Fintype.card { k : Fin P.card // k ∈ Lfin e } :=
        (Fintype.card_coe (Lfin e)).symm
      have hc2 : (L e).card = Fintype.card { c : C // c ∈ L e } :=
        (Fintype.card_coe (L e)).symm
      rw [hc1, hc2]
      refine Fintype.card_congr
        { toFun := fun ⟨k, hk⟩ => ⟨(eqP.symm k).1, (Finset.mem_filter.mp hk).2⟩
          invFun := fun ⟨c, hc⟩ =>
            have hcP : c ∈ P := (Finset.mem_filter.mp hc).1
            ⟨eqP ⟨c, hcP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hc⟩⟩
          left_inv := by rintro ⟨k, hk⟩; ext; simp
          right_inv := by rintro ⟨c, hc⟩; ext; simp }
    rw [hcard_eq]
    exact hL e he
  obtain ⟨ceFin, hceFinL, hceFinProp⟩ :=
    even_multiplicities_hasBlockListEdgeColoring G b hb_pos hb_even (Fin P.card) Lfin hLfin
  let ce : (indepBlowup G b).edgeSet → C := fun e => (eqP.symm (ceFin e)).1
  refine ⟨cv, ce, hcv_eq, hcv_mem, fun e => (eqP.symm (ceFin e)).2, ?_, ?_, ?_⟩
  · intro p q hadj
    exact hcv_prop hadj
  · intro e₁ e₂ hne w hw₁ hw₂ hEq
    have hsubEq : eqP.symm (ceFin e₁) = eqP.symm (ceFin e₂) := Subtype.ext hEq
    exact hceFinProp hne w hw₁ hw₂ (eqP.symm.injective hsubEq)
  · intro p q hadj
    let e : (indepBlowup G b).edgeSet := ⟨s(p, q), (SimpleGraph.mem_edgeSet _).mpr hadj⟩
    have hm := (Finset.mem_filter.mp (hceFinL e)).2
    have hmap : Sym2.map Sigma.fst (e : Sym2 (BlowupVert b)) = s(p.1, q.1) := rfl
    rw [hmap] at hm
    have hmem := (Finset.mem_filter.mp hm).2
    exact ⟨(hmem p.1 (Sym2.mem_mk_left p.1 q.1)).symm,
      (hmem q.1 (Sym2.mem_mk_right p.1 q.1)).symm⟩

/-- **Double Graph Behzad–Vizing Theorem**: for every finite simple graph `G`, its double graph
`G(2)` is properly total-colorable with `Δ(G(2)) + 2` colors. -/
theorem doubleGraph_behzadVizing_totalColorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTotalColorable (uniformBlowup G 2) ((uniformBlowup G 2).maxDegree + 2) := by
  have hb_pos : ∀ _ : V, 0 < (2 : ℕ) := fun _ => by decide
  have hb_even : ∀ _ : V, Even (2 : ℕ) := fun _ => ⟨1, rfl⟩
  rw [maxDegree_indepBlowup G (fun _ => 2) hb_pos]
  refine isTotalColorable_of_hasPrescribedBaseTotalExtension G (fun _ => 2)
    (maxWeightedDeg G (fun _ => 2)) ?_
    (even_multiplicities_hasPrescribedBaseTotalExtension G (fun _ => 2) hb_pos hb_even)
  exact le_trans (maxDegree_le_maxWeightedDeg G (fun _ => 2) hb_pos) (Nat.le_succ _)

/-- **Sharpness of `+ 2` on `K_2(t) = K_{t, t}`**: for every `t ≥ 1` (and in particular every even
`t ≥ 2` in Theorem 1), the `t`-fold blowup `K_2(t)` of the single-edge graph `⊤ : SimpleGraph Bool`
has maximum degree `t` and admits no proper total coloring with `t + 1` colors. -/
theorem not_isTotalColorable_completeBipartite_succ (t : ℕ) (ht : 0 < t) :
    ¬ IsTotalColorable (uniformBlowup (⊤ : SimpleGraph Bool) t) (t + 1) := by
  rintro ⟨cv, ce, hV, hE, hVE⟩
  let H := uniformBlowup (⊤ : SimpleGraph Bool) t
  have hadj : ∀ (i j : Fin t), H.Adj ⟨false, i⟩ ⟨true, j⟩ := by
    intro i j
    show (⊤ : SimpleGraph Bool).Adj false true
    decide
  let edgeLR : Fin t → Fin t → H.edgeSet := fun i j =>
    ⟨s(⟨false, i⟩, ⟨true, j⟩), (SimpleGraph.mem_edgeSet H).mpr (hadj i j)⟩
  have hleft_hit : ∀ (i : Fin t) (c : Fin (t + 1)),
      cv ⟨false, i⟩ ≠ c → ∃! j : Fin t, ce (edgeLR i j) = c := by
    intro i c hcv_ne
    let f : Option (Fin t) → Fin (t + 1)
      | none => cv ⟨false, i⟩
      | some j => ce (edgeLR i j)
    have hf_inj : Function.Injective f := by
      intro x y hEq
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some j => exact ((hVE (hadj i j)).1 hEq).elim
      | some j₁ =>
        cases y with
        | none => exact ((hVE (hadj i j₁)).1 hEq.symm).elim
        | some j₂ =>
          congr 1
          by_contra hne
          have he_ne : edgeLR i j₁ ≠ edgeLR i j₂ := by
            intro h
            have hs := congrArg Subtype.val h
            rcases Sym2.eq_iff.mp hs with ⟨_, hr⟩ | ⟨hl, _⟩
            · exact hne (eq_of_heq (Sigma.mk.inj_iff.mp hr).2)
            · exact Bool.false_ne_true (congrArg Sigma.fst hl)
          exact hE he_ne ⟨false, i⟩ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) hEq
    have hcard : Fintype.card (Option (Fin t)) = Fintype.card (Fin (t + 1)) := by simp
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
    obtain ⟨opt, hopt⟩ := hf_bij.2 c
    cases opt with
    | none => exact (hcv_ne hopt).elim
    | some j =>
      refine ⟨j, hopt, fun j' hj' => ?_⟩
      exact Option.some.inj (hf_inj (hj'.trans hopt.symm))
  have hright_hit : ∀ (j : Fin t) (c : Fin (t + 1)),
      cv ⟨true, j⟩ ≠ c → ∃! i : Fin t, ce (edgeLR i j) = c := by
    intro j c hcv_ne
    let f : Option (Fin t) → Fin (t + 1)
      | none => cv ⟨true, j⟩
      | some i => ce (edgeLR i j)
    have hf_inj : Function.Injective f := by
      intro x y hEq
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some i => exact ((hVE (hadj i j)).2 hEq).elim
      | some i₁ =>
        cases y with
        | none => exact ((hVE (hadj i₁ j)).2 hEq.symm).elim
        | some i₂ =>
          congr 1
          by_contra hne
          have he_ne : edgeLR i₁ j ≠ edgeLR i₂ j := by
            intro h
            have hs := congrArg Subtype.val h
            rcases Sym2.eq_iff.mp hs with ⟨hl, _⟩ | ⟨hl, _⟩
            · exact hne (eq_of_heq (Sigma.mk.inj_iff.mp hl).2)
            · exact Bool.false_ne_true (congrArg Sigma.fst hl)
          exact hE he_ne ⟨true, j⟩ (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) hEq
    have hcard : Fintype.card (Option (Fin t)) = Fintype.card (Fin (t + 1)) := by simp
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
    obtain ⟨opt, hopt⟩ := hf_bij.2 c
    cases opt with
    | none => exact (hcv_ne hopt).elim
    | some i =>
      refine ⟨i, hopt, fun i' hi' => ?_⟩
      exact Option.some.inj (hf_inj (hi'.trans hopt.symm))
  let i₀ : Fin t := ⟨0, ht⟩
  let c₀ : Fin (t + 1) := cv ⟨false, i₀⟩
  have hright_all_ne : ∀ j : Fin t, cv ⟨true, j⟩ ≠ c₀ :=
    fun j hEq => hV (hadj i₀ j) hEq.symm
  let matchLeft : Fin t → Fin t := fun j => Classical.choose (hright_hit j c₀ (hright_all_ne j)).exists
  have hmatch_spec : ∀ j : Fin t, ce (edgeLR (matchLeft j) j) = c₀ :=
    fun j => Classical.choose_spec (hright_hit j c₀ (hright_all_ne j)).exists
  have hmatch_ne_i₀ : ∀ j : Fin t, matchLeft j ≠ i₀ := by
    intro j hEq
    have hce : ce (edgeLR i₀ j) = c₀ := hEq ▸ hmatch_spec j
    exact (hVE (hadj i₀ j)).1 hce.symm
  have hmatch_inj : Function.Injective matchLeft := by
    intro j₁ j₂ hEq
    have hcv_ne : cv ⟨false, matchLeft j₁⟩ ≠ c₀ := by
      intro hcvEq
      exact (hVE (hadj (matchLeft j₁) j₁)).1 (hcvEq.trans (hmatch_spec j₁).symm)
    exact (hleft_hit (matchLeft j₁) c₀ hcv_ne).unique (hmatch_spec j₁) (hEq ▸ hmatch_spec j₂)
  have hsurj : Function.Surjective matchLeft := Finite.injective_iff_surjective.mp hmatch_inj
  obtain ⟨j₀, hj₀⟩ := hsurj i₀
  exact hmatch_ne_i₀ j₀ hj₀

end EvenMultiplicities

end TruthMines.Results.TotalColoringIndependentBlowups
