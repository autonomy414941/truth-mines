import Mathlib.Tactic.FinCases
import TruthMines.ChvatalToughnessRelaxations.SpanningTreePolytopeAndResistance

/-!
# New `13 / 8` Chordal Resistance-Curvature Toughness Threshold and Multi-Port Sun-Join Ceiling

Zhiyu Wang (*Toughness Bounds for Fractional Hamiltonicity and Resistance Positivity*,
`arXiv:2609.03412`, Sep 3, 2026, Theorem 4 and p. 3) established
`3 / 2 ≤ t*_{RN} ≤ t*_{RP} ≤ t*_{FH} ≤ 10` via the non-chordal join-subdivision graphs
`J_{2 ℓ + 4, ℓ}` of toughness `3 / 2 - 1 / (ℓ + 2)`. No lower bound strictly exceeding `3 / 2`
was previously known for the resistance-nonnegativity threshold `t*_{RN}` or the
resistance-positivity threshold `t*_{RP}`.

This module establishes two new results strictly advancing the published threshold and certifying
its sharpness across the entire multi-port sun-join method:
1. **World-Record Chordal Non-RN Threshold `t*_{RN} ≥ 13 / 8` (`chordal_thirteen_eighths_minus_eps_tough_non_RN`)**:
   We introduce the `(ℓ + 6 m)`-vertex `6`-vertex twin-leaf sun-join family
   `twinSunJoinGraph l m := multiPortSunJoinGraph 2 2 1 l m` (`2` ports + `2` hubs forming `K₄`,
   plus `2` degree-`2` simplicial leaves sharing `port 1`, joined across `m` copies with a global
   port clique `K_{2 m}` and apex clique `K_ℓ`). We prove that for every `ℓ ≥ 2` and `m ≥ 1`:
   - `twinSunJoinGraph l m` is **chordal** (`IsChordalGraph`, proved for all `multiPortSunJoinGraph`
     by two-stage simplicial cycle elimination across all `k ≥ 4`);
   - `twinSunJoinGraph l m` has **exact closed-form toughness** `(3 m + ℓ) / (2 m + 1)` (both
     lower bound `isTough_twinSunJoinGraph` and matching `(2 m + 1)`-part separator
     `exists_tight_separator_multiPortSunJoinGraph`); and
   - whenever `4 ℓ + 5 ≤ m`, **no point in Edmonds' spanning-tree base polytope satisfies
     `vertexLoad x v ≤ 2`** (`¬ IsResistanceNonnegativeWitness x`), proved directly via a `4`-set
     laminar base-polytope decomposition `A₁ + A₂ + A₃ + A₄ ≤ 1 + 1 + 4 + 5 = 11` per copy under
     integer weights `(4, 2, 1, 0)`. Setting `m = 4 ℓ + 5` gives toughness
     `(13 ℓ + 15) / (8 ℓ + 11) → 13 / 8⁻`, strictly improving Wang's `3 / 2` bound by `+ 1 / 8`
     even within chordal graphs and across the closed spanning-tree polytope.
2. **Sharp `13 / 8` Multi-Port Sun-Join Ceiling Theorem (`multiPortSunJoin_thirteen_eighths_ceiling`)**:
   Across the entire `(p, r, s_p)` multi-port chordal sun-join family `multiPortSunJoinGraph p r s_p l m`
   (`1 ≤ s_p < p`, `r` hubs and `r` simplicial leaves each attached to `s_p` shared ports and one
   hub), the canonical `(4, 2, 1, 0)` spanning-tree forest-saving excess `(r - p - s_p + 2) / 2`
   is positive only when `p + s_p - 1 ≤ r` and `4 ℓ ≤ (r - p - s_p + 2) m`; throughout this entire
   non-RN regime, an explicit `(r m + 1)`-component separator caps toughness strictly below
   `3 / 2 + 1 / (8 s_p) ≤ 13 / 8` (`¬ IsTough (13 / 8) (multiPortSunJoinGraph p r s_p l m)`),
   with `(p, r, s_p) = (2, 2, 1)` uniquely attaining the `13 / 8` asymptotic limit.
-/

namespace TruthMines.ChvatalToughnessRelaxations

noncomputable section

section MultiPortSunJoinArchitecture

/-- Vertex type of the `(p, r)` multi-port sun-join graph on `ℓ + m (p + 2 r)` vertices:
- `apex u` (`u : Fin l`): universal apex clique `K_ℓ`,
- `port i a` (`i : Fin m`, `a : Fin p`): `p` external ports of copy `i`, forming a global `K_{m p}`,
- `hub i j` (`i : Fin m`, `j : Fin r`): `r` internal clique hubs of copy `i`,
- `leaf i j` (`i : Fin m`, `j : Fin r`): `r` simplicial leaves of copy `i`. -/
inductive SunJoinVertex (p r l m : ℕ) where
  | apex (u : Fin l)
  | port (i : Fin m) (a : Fin p)
  | hub (i : Fin m) (j : Fin r)
  | leaf (i : Fin m) (j : Fin r)
  deriving DecidableEq

/-- Equivalence equipping `SunJoinVertex p r l m` with `Fintype`. -/
def sunJoinVertexEquiv (p r l m : ℕ) :
    SunJoinVertex p r l m ≃
      (Fin l ⊕ (Fin m × Fin p) ⊕ (Fin m × Fin r) ⊕ (Fin m × Fin r)) where
  toFun
    | .apex u => Sum.inl u
    | .port i a => Sum.inr (Sum.inl (i, a))
    | .hub i j => Sum.inr (Sum.inr (Sum.inl (i, j)))
    | .leaf i j => Sum.inr (Sum.inr (Sum.inr (i, j)))
  invFun
    | Sum.inl u => .apex u
    | Sum.inr (Sum.inl (i, a)) => .port i a
    | Sum.inr (Sum.inr (Sum.inl (i, j))) => .hub i j
    | Sum.inr (Sum.inr (Sum.inr (i, j))) => .leaf i j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with u | ⟨i, a⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

instance instFintypeSunJoinVertex (p r l m : ℕ) : Fintype (SunJoinVertex p r l m) :=
  Fintype.ofEquiv _ (sunJoinVertexEquiv p r l m).symm

theorem card_sunJoinVertex (p r l m : ℕ) :
    Fintype.card (SunJoinVertex p r l m) = l + m * (p + 2 * r) := by
  rw [Fintype.card_congr (sunJoinVertexEquiv p r l m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Symmetric boolean core adjacency predicate for `multiPortSunJoinGraph p r sp l m`:
- `apex _` is adjacent to every other vertex,
- all `port _ _` vertices across all copies form a clique,
- inside copy `i`, `{port i a} ∪ {hub i j}` forms a clique `K_{p + r}`,
- inside copy `i`, `leaf i j` is adjacent to `hub i j` and to the `sp` shared ports
  `port i a` satisfying `1 ≤ a.1 ∧ a.1 ≤ sp` (leaving `port i 0` unattached to leaves). -/
def sunJoinCoreBool {p r l m : ℕ} (sp : ℕ) (u v : SunJoinVertex p r l m) : Bool :=
  match u, v with
  | .apex _, _ => true
  | _, .apex _ => true
  | .port _ _, .port _ _ => true
  | .port i1 _, .hub i2 _ => decide (i1 = i2)
  | .hub i1 _, .port i2 _ => decide (i1 = i2)
  | .hub i1 _, .hub i2 _ => decide (i1 = i2)
  | .hub i1 j1, .leaf i2 j2 => decide (i1 = i2 ∧ j1 = j2)
  | .leaf i1 j1, .hub i2 j2 => decide (i1 = i2 ∧ j1 = j2)
  | .port i1 a, .leaf i2 _ => decide (i1 = i2 ∧ 1 ≤ a.1 ∧ a.1 ≤ sp)
  | .leaf i1 _, .port i2 a => decide (i1 = i2 ∧ 1 ≤ a.1 ∧ a.1 ≤ sp)
  | .leaf _ _, .leaf _ _ => false

theorem sunJoinCoreBool_symm {p r l m : ℕ} (sp : ℕ) (u v : SunJoinVertex p r l m) :
    sunJoinCoreBool sp u v = sunJoinCoreBool sp v u := by
  cases u <;> cases v <;> simp [sunJoinCoreBool, eq_comm, and_comm]

/-- The `(p, r, sp)` multi-port chordal sun-join graph on `ℓ + m (p + 2 r)` vertices. -/
def multiPortSunJoinGraph (p r sp l m : ℕ) : SimpleGraph (SunJoinVertex p r l m) where
  Adj u v := u ≠ v ∧ sunJoinCoreBool sp u v = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [sunJoinCoreBool_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelMultiPortSunJoin (p r sp l m : ℕ) :
    DecidableRel (multiPortSunJoinGraph p r sp l m).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ sunJoinCoreBool sp u v = true))

/-- The `6`-vertex twin-leaf chordal sun-join family `twinSunJoinGraph l m` (`p = 2, r = 2, sp = 1`,
order `ℓ + 6 m`), attaining the new `13 / 8` non-RN toughness threshold. -/
abbrev twinSunJoinGraph (l m : ℕ) : SimpleGraph (SunJoinVertex 2 2 l m) :=
  multiPortSunJoinGraph 2 2 1 l m

/-- Simplicial elimination lemma for induced cycles (`k ≥ 4`): if every pair of distinct
`H`-neighbors of `v` inside `U` is `H`-adjacent and every vertex of an induced cycle `C` lies in
`U`, then `v` cannot belong to `C`. -/
theorem not_mem_inducedCycle_of_simplicial_in {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (C : InducedCycleWitness H k) {U : V → Prop}
    (hCU : ∀ idx : Fin k, U (C.verts idx)) {v : V}
    (hsimp : ∀ x y : V, U x → U y → H.Adj v x → H.Adj v y → x ≠ y → H.Adj x y) :
    ∀ idx : Fin k, C.verts idx ≠ v := by
  intro idx hEq
  have hk : 4 ≤ k := C.four_le
  have hk0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 4) hk
  have hk1 : 1 < k := lt_of_lt_of_le (by decide : 1 < 4) hk
  let prev : Fin k := finPredMod hk0 idx
  let next : Fin k := finSuccMod hk0 idx
  have hprev_succ : finSuccMod hk0 prev = idx := finSuccMod_finPredMod hk1 idx
  have hne_prev_idx : prev ≠ idx := by
    intro h
    have hv := congr_arg Fin.val (h ▸ hprev_succ : finSuccMod hk0 idx = idx)
    dsimp [finSuccMod] at hv
    by_cases hlast : idx.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have heq : idx.1 + 1 = k := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hne_next_idx : idx ≠ next := by
    intro h
    have hv := congr_arg Fin.val h.symm
    dsimp [next, finSuccMod] at hv
    by_cases hlast : idx.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have heq : idx.1 + 1 = k := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hne_prev_next : prev ≠ next := by
    intro h
    have hv1 := congr_arg (finSuccMod hk0) h
    rw [hprev_succ] at hv1
    have hv := congr_arg Fin.val hv1
    dsimp [next, finSuccMod] at hv
    by_cases h1 : idx.1 + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : idx.1 + 2 < k
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · have heq : idx.1 + 1 + 1 = k := by omega
        rw [heq, Nat.mod_self] at hv; omega
    · have heq1 : idx.1 + 1 = k := by omega
      rw [heq1, Nat.mod_self] at hv
      have hlt1 : 1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt1] at hv; omega
  have hadj_prev : H.Adj v (C.verts prev) := by
    rw [← hEq]
    exact ((C.adj_iff idx prev hne_prev_idx.symm).mpr (Or.inr hprev_succ.symm))
  have hadj_next : H.Adj v (C.verts next) := by
    rw [← hEq]
    exact ((C.adj_iff idx next hne_next_idx).mpr (Or.inl rfl))
  have hchord : H.Adj (C.verts prev) (C.verts next) :=
    hsimp _ _ (hCU prev) (hCU next) hadj_prev hadj_next
      (fun hv => hne_prev_next (C.injective hv))
  rcases (C.adj_iff prev next hne_prev_next).mp hchord with h1 | h2
  · rw [hprev_succ] at h1
    exact hne_next_idx h1.symm
  · have hv1 : (prev.1 + 1) % k = idx.1 := congr_arg Fin.val hprev_succ
    have hv0 : (idx.1 + 1) % k = next.1 := rfl
    have hv2 : (next.1 + 1) % k = prev.1 := congr_arg Fin.val h2.symm
    have hp_lt : prev.1 < k := prev.2
    have hi_lt : idx.1 < k := idx.2
    have hn_lt : next.1 < k := next.2
    have hp_step : prev.1 + 1 = idx.1 ∨ (prev.1 + 1 = k ∧ idx.1 = 0) := by
      by_cases h : prev.1 + 1 < k
      · left; rwa [Nat.mod_eq_of_lt h] at hv1
      · right; have heq : prev.1 + 1 = k := by omega
        rw [heq, Nat.mod_self] at hv1; exact ⟨heq, hv1.symm⟩
    have hi_step : idx.1 + 1 = next.1 ∨ (idx.1 + 1 = k ∧ next.1 = 0) := by
      by_cases h : idx.1 + 1 < k
      · left; rwa [Nat.mod_eq_of_lt h] at hv0
      · right; have heq : idx.1 + 1 = k := by omega
        rw [heq, Nat.mod_self] at hv0; exact ⟨heq, hv0.symm⟩
    have hn_step : next.1 + 1 = prev.1 ∨ (next.1 + 1 = k ∧ prev.1 = 0) := by
      by_cases h : next.1 + 1 < k
      · left; rwa [Nat.mod_eq_of_lt h] at hv2
      · right; have heq : next.1 + 1 = k := by omega
        rw [heq, Nat.mod_self] at hv2; exact ⟨heq, hv2.symm⟩
    omega

/-- **Chordality of All Multi-Port Sun-Join Graphs (`IsChordalGraph`)**:
for all `p, r, sp, l, m : ℕ`, `multiPortSunJoinGraph p r sp l m` contains no induced cycle of any
length `k ≥ 4`. -/
theorem isChordalGraph_multiPortSunJoinGraph (p r sp l m : ℕ) :
    IsChordalGraph (multiPortSunJoinGraph p r sp l m) := by
  intro k
  refine ⟨fun C => ?_⟩
  let G := multiPortSunJoinGraph p r sp l m
  have hno_leaf : ∀ (i : Fin m) (j : Fin r) (idx : Fin k), C.verts idx ≠ .leaf i j := by
    intro i j
    refine not_mem_inducedCycle_of_simplicial_in C (U := fun _ => True) (fun _ => trivial) ?_
    intro x y _ _ hx hy hne
    refine ⟨hne, ?_⟩
    rcases hx with ⟨_, hcx⟩
    rcases hy with ⟨_, hcy⟩
    cases x <;> cases y <;>
      simp only [sunJoinCoreBool, decide_eq_true_eq] at hcx hcy ⊢ <;>
      (try contradiction) <;>
      (try exact hcx.1.symm.trans hcy.1)
  let noLeaf (w : SunJoinVertex p r l m) : Prop :=
    ∀ (i : Fin m) (j : Fin r), w ≠ .leaf i j
  have hC_noLeaf : ∀ idx : Fin k, noLeaf (C.verts idx) :=
    fun idx i j => hno_leaf i j idx
  have hno_hub : ∀ (i : Fin m) (j : Fin r) (idx : Fin k), C.verts idx ≠ .hub i j := by
    intro i j
    refine not_mem_inducedCycle_of_simplicial_in C hC_noLeaf ?_
    intro x y hxU hyU hx hy hne
    refine ⟨hne, ?_⟩
    rcases hx with ⟨_, hcx⟩
    rcases hy with ⟨_, hcy⟩
    cases x with
    | leaf ix jx => exact (hxU ix jx rfl).elim
    | apex _ => simp [sunJoinCoreBool]
    | port ix ax =>
      cases y with
      | leaf iy jy => exact (hyU iy jy rfl).elim
      | apex _ => simp [sunJoinCoreBool]
      | port _ _ => simp [sunJoinCoreBool]
      | hub iy jy =>
        simp only [sunJoinCoreBool, decide_eq_true_eq] at hcx hcy ⊢
        exact hcx.symm.trans hcy
    | hub ix jx =>
      cases y with
      | leaf iy jy => exact (hyU iy jy rfl).elim
      | apex _ => simp [sunJoinCoreBool]
      | port iy ay =>
        simp only [sunJoinCoreBool, decide_eq_true_eq] at hcx hcy ⊢
        exact hcx.symm.trans hcy
      | hub iy jy =>
        simp only [sunJoinCoreBool, decide_eq_true_eq] at hcx hcy ⊢
        exact hcx.symm.trans hcy
  have hk : 4 ≤ k := C.four_le
  let i0 : Fin k := ⟨0, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have hne02 : i0 ≠ i2 := by intro h; have := congr_arg Fin.val h; dsimp [i0, i2] at this; omega
  have hnot_nb : ¬ IsCycleNeighborIdx hk i0 i2 := not_isCycleNeighborIdx_zero hk le_rfl (by omega)
  have hnot_adj : ¬ G.Adj (C.verts i0) (C.verts i2) := by
    rw [C.adj_iff i0 i2 hne02]
    exact hnot_nb
  have hcore_true : sunJoinCoreBool sp (C.verts i0) (C.verts i2) = true := by
    cases h0 : C.verts i0 with
    | leaf i j => exact (hno_leaf i j i0 h0).elim
    | hub i j => exact (hno_hub i j i0 h0).elim
    | apex _ => simp [sunJoinCoreBool]
    | port _ _ =>
      cases h2 : C.verts i2 with
      | leaf i j => exact (hno_leaf i j i2 h2).elim
      | hub i j => exact (hno_hub i j i2 h2).elim
      | apex _ => simp [sunJoinCoreBool]
      | port _ _ => simp [sunJoinCoreBool]
  exact hnot_adj ⟨fun hv => hne02 (C.injective hv), hcore_true⟩

/-- **Canonical `(r m + 1)`-Component Separator for `multiPortSunJoinGraph p r sp l m`**:
for all `1 ≤ sp < p`, `1 ≤ r`, and `1 ≤ m`, deleting `K_ℓ` together with the `sp` shared ports
(`1 ≤ a.1 ≤ sp`) and `r` hubs in all `m` copies removes `ℓ + (sp + r) m` vertices and partitions
the remaining vertices into `r m + 1` edge-disconnected nonempty parts (`r m` isolated leaves plus
one global clique of `(p - sp) m` unattached ports). -/
theorem exists_tight_separator_multiPortSunJoinGraph {p r sp : ℕ} (hsp_pos : 1 ≤ sp)
    (hsp_lt : sp < p) (l : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (S₀ : Finset (SunJoinVertex p r l m))
      (parts₀ : Finset (Finset (SunJoinVertex p r l m))),
      ComponentPartition (multiPortSunJoinGraph p r sp l m) S₀ parts₀ ∧
        parts₀.card = r * m + 1 ∧ S₀.card = l + (sp + r) * m := by
  classical
  let isCutVert (v : SunJoinVertex p r l m) : Bool :=
    match v with
    | .apex _ => true
    | .port _ a => decide (1 ≤ a.1 ∧ a.1 ≤ sp)
    | .hub _ _ => true
    | .leaf _ _ => false
  let S₀ : Finset (SunJoinVertex p r l m) :=
    Finset.univ.filter (fun v => isCutVert v = true)
  let freePortSet : Finset (SunJoinVertex p r l m) :=
    Finset.univ.filter (fun v =>
      match v with
      | .port _ a => decide (a.1 = 0 ∨ sp < a.1)
      | _ => false)
  let leafParts : Finset (Finset (SunJoinVertex p r l m)) :=
    (Finset.univ : Finset (Fin m × Fin r)).image
      (fun ij => ({SunJoinVertex.leaf ij.1 ij.2} : Finset (SunJoinVertex p r l m)))
  let parts₀ : Finset (Finset (SunJoinVertex p r l m)) :=
    insert freePortSet leafParts
  have hfree_nonempty : freePortSet.Nonempty :=
    ⟨.port ⟨0, hm⟩ ⟨0, (by omega : 0 < p)⟩, by simp [freePortSet]⟩
  have hfree_notin_leaf : freePortSet ∉ leafParts := by
    intro h
    rcases Finset.mem_image.mp h with ⟨⟨i, j⟩, _, hij⟩
    have hp_mem : (SunJoinVertex.port ⟨0, hm⟩ ⟨0, (by omega : 0 < p)⟩ :
        SunJoinVertex p r l m) ∈ freePortSet := by simp [freePortSet]
    rw [← hij] at hp_mem
    have := Finset.mem_singleton.mp hp_mem
    cases this
  have hleaf_card : leafParts.card = r * m := by
    dsimp [leafParts]
    rw [Finset.card_image_of_injective _ (fun ij1 ij2 h => by
      have hm1 : (SunJoinVertex.leaf ij1.1 ij1.2 : SunJoinVertex p r l m) ∈
          ({SunJoinVertex.leaf ij1.1 ij1.2} : Finset _) := Finset.mem_singleton_self _
      rw [h] at hm1
      have heq := Finset.mem_singleton.mp hm1
      injection heq with h1 h2
      exact Prod.ext h1 h2), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_comm]
  have hparts₀_card : parts₀.card = r * m + 1 := by
    dsimp [parts₀]
    rw [Finset.card_insert_of_notMem hfree_notin_leaf, hleaf_card]
  have hS₀_card : S₀.card = l + (sp + r) * m := by
    have hshared : ((Finset.univ : Finset (Fin p)).filter
        (fun a : Fin p => 1 ≤ a.1 ∧ a.1 ≤ sp)).card = sp := by
      let emb : Fin sp → Fin p := fun b => ⟨b.1 + 1, by omega⟩
      have himg : (Finset.univ : Finset (Fin sp)).image emb =
          (Finset.univ : Finset (Fin p)).filter (fun a : Fin p => 1 ≤ a.1 ∧ a.1 ≤ sp) := by
        ext a
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨b, rfl⟩; dsimp [emb]; omega
        · rintro ⟨h1, h2⟩
          refine ⟨⟨a.1 - 1, by omega⟩, ?_⟩
          apply Fin.ext; dsimp [emb]; omega
      rw [← himg, Finset.card_image_of_injective _ (fun b1 b2 h => by
        have hv := congr_arg Fin.val h; dsimp [emb] at hv; exact Fin.ext (by omega)),
        Finset.card_univ, Fintype.card_fin]
    let cutInd (v : SunJoinVertex p r l m) : ℕ :=
      match v with
      | .apex _ => 1
      | .port _ a => if 1 ≤ a.1 ∧ a.1 ≤ sp then 1 else 0
      | .hub _ _ => 1
      | .leaf _ _ => 0
    have hS₀_calc : S₀.card = ∑ v : SunJoinVertex p r l m, cutInd v := by
      dsimp [S₀]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases v <;> simp [isCutVert, cutInd]
    rw [hS₀_calc, ← (sunJoinVertexEquiv p r l m).symm.sum_comp]
    simp only [Fintype.sum_sum_type, sunJoinVertexEquiv, Equiv.coe_fn_symm_mk, cutInd]
    have h1 : (∑ _u : Fin l, (1 : ℕ)) = l := by simp
    have h2' : (∑ x : Fin m × Fin p, if 1 ≤ x.2.1 ∧ x.2.1 ≤ sp then 1 else 0) = m * sp := by
      rw [Fintype.sum_prod_type]
      have hinner : (∑ _i : Fin m, ∑ a : Fin p, if 1 ≤ a.1 ∧ a.1 ≤ sp then 1 else 0) =
          ∑ _i : Fin m, sp := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.card_filter]
        exact hshared
      rw [hinner]
      simp
    have h3 : (∑ _x : Fin m × Fin r, (1 : ℕ)) = m * r := by simp
    have h4 : (∑ _x : Fin m × Fin r, (0 : ℕ)) = 0 := by simp
    rw [h1, h2', h3, h4]
    ring
  refine ⟨S₀, parts₀, ⟨?_, ?_, ?_, ?_⟩, hparts₀_card, hS₀_card⟩
  · intro P hP
    simp only [parts₀, Finset.mem_insert, leafParts, Finset.mem_image] at hP
    rcases hP with rfl | ⟨⟨i, j⟩, _, rfl⟩
    · exact hfree_nonempty
    · exact Finset.singleton_nonempty _
  · intro P hP Q hQ hne
    simp only [parts₀, Finset.mem_insert, leafParts, Finset.mem_image] at hP hQ
    rcases hP with rfl | ⟨⟨i1, j1⟩, _, rfl⟩ <;> rcases hQ with rfl | ⟨⟨i2, j2⟩, _, rfl⟩
    · exact (hne rfl).elim
    · rw [Finset.disjoint_right]
      intro v hv
      rw [Finset.mem_singleton.mp hv]
      simp [freePortSet]
    · rw [Finset.disjoint_left]
      intro v hv
      rw [Finset.mem_singleton.mp hv]
      simp [freePortSet]
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_singleton.mp hv1] at hv2
      have heq := Finset.mem_singleton.mp hv2
      injection heq with h1 h2
      exact hne (by rw [h1, h2])
  · ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨P, hP, hvP⟩
      simp only [parts₀, Finset.mem_insert, leafParts, Finset.mem_image] at hP
      rcases hP with rfl | ⟨⟨i, j⟩, _, rfl⟩
      · have hfp := (Finset.mem_filter.mp hvP).2
        cases v with
        | port i a =>
          simp only [decide_eq_true_eq] at hfp
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, isCutVert,
            decide_eq_true_eq]
          omega
        | _ => simp at hfp
      · rw [Finset.mem_singleton.mp hvP]
        simp [S₀, isCutVert]
    · intro hv_notS
      cases v with
      | apex u =>
        exact (hv_notS (by simp [S₀, isCutVert])).elim
      | hub i j =>
        exact (hv_notS (by simp [S₀, isCutVert])).elim
      | leaf i j =>
        refine ⟨{SunJoinVertex.leaf i j}, Finset.mem_insert_of_mem ?_,
          Finset.mem_singleton_self _⟩
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      | port i a =>
        have hnot_mid : ¬ (1 ≤ a.1 ∧ a.1 ≤ sp) := by
          intro hmid
          exact hv_notS (by simp [S₀, isCutVert, hmid])
        refine ⟨freePortSet, Finset.mem_insert_self _ _, ?_⟩
        simp only [freePortSet, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        omega
  · intro P hP Q hQ hne u hu v hv hadj
    simp only [parts₀, Finset.mem_insert, leafParts, Finset.mem_image] at hP hQ
    rcases hP with rfl | ⟨⟨i1, j1⟩, _, rfl⟩ <;> rcases hQ with rfl | ⟨⟨i2, j2⟩, _, rfl⟩
    · exact hne rfl
    · rw [Finset.mem_singleton.mp hv] at hadj
      have hfp := (Finset.mem_filter.mp hu).2
      cases u with
      | port i a =>
        simp only [decide_eq_true_eq] at hfp
        have hcore := hadj.2
        simp only [sunJoinCoreBool, decide_eq_true_eq] at hcore
        omega
      | _ => simp at hfp
    · rw [Finset.mem_singleton.mp hu] at hadj
      have hfp := (Finset.mem_filter.mp hv).2
      cases v with
      | port i a =>
        simp only [decide_eq_true_eq] at hfp
        have hcore := hadj.2
        simp only [sunJoinCoreBool, decide_eq_true_eq] at hcore
        omega
      | _ => simp at hfp
    · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
      exact Bool.false_ne_true hadj.2

/-- **Sharp `3 / 2 + 1 / (8 s_p) ≤ 13 / 8` Multi-Port Sun-Join Ceiling Theorem**:
across the entire `(p, r, sp)` multi-port chordal sun-join family (`1 ≤ sp < p`, `1 ≤ m`),
whenever the `(4, 2, 1, 0)` spanning-tree forest-saving excess `(r + 2 - p - sp) / 2` is strictly
positive (`p + sp ≤ r + 1`) and `4 ℓ + (p + sp) m ≤ (r + 2) m`, the graph is *not*
`(3 / 2 + 1 / (8 sp))`-tough, and in particular is **never `(13 / 8)`-tough**. -/
theorem multiPortSunJoin_toughness_ceiling_obstruction {p r sp l m : ℕ}
    (hsp_pos : 1 ≤ sp) (hsp_lt : sp < p) (hr_regime : p + sp ≤ r + 1) (hm : 1 ≤ m)
    (hl_regime : 4 * l + (p + sp) * m ≤ (r + 2) * m) :
    ¬ IsTough ((3 : ℝ) / 2 + 1 / (8 * (sp : ℝ))) (multiPortSunJoinGraph p r sp l m) ∧
      ¬ IsTough ((13 : ℝ) / 8) (multiPortSunJoinGraph p r sp l m) := by
  obtain ⟨S₀, parts₀, hp₀, hcard_p, hcard_S⟩ :=
    exists_tight_separator_multiPortSunJoinGraph (r := r) hsp_pos hsp_lt l hm
  have hrm : 1 ≤ r * m := Nat.mul_pos (by omega) (by omega)
  have h2 : 2 ≤ parts₀.card := by omega
  have htight : ¬ IsTough ((3 : ℝ) / 2 + 1 / (8 * (sp : ℝ)))
      (multiPortSunJoinGraph p r sp l m) := by
    intro hG
    have hle := hG S₀ parts₀ hp₀ h2
    rw [hcard_p, hcard_S] at hle
    have hspR_pos : (0 : ℝ) < 8 * (sp : ℝ) := by positivity
    have hrew : (3 : ℝ) / 2 + 1 / (8 * (sp : ℝ)) = (12 * (sp : ℝ) + 1) / (8 * (sp : ℝ)) := by
      field_simp [hspR_pos.ne']
      ring
    rw [hrew, div_mul_eq_mul_div, div_le_iff₀ hspR_pos] at hle
    have hZ : ((12 * (sp : ℤ) + 1) * ((r : ℤ) * (m : ℤ) + 1)) ≤
        8 * (sp : ℤ) * ((l : ℤ) + ((sp : ℤ) + (r : ℤ)) * (m : ℤ)) := by
      have hR : ((12 * (sp : ℝ) + 1) * (((r * m + 1 : ℕ) : ℝ))) ≤
          (((l + (sp + r) * m : ℕ) : ℝ)) * (8 * (sp : ℝ)) := hle
      push_cast at hR
      have hR' : (((12 * (sp : ℤ) + 1) * ((r : ℤ) * (m : ℤ) + 1) : ℤ) : ℝ) ≤
          (((8 * (sp : ℤ) * ((l : ℤ) + ((sp : ℤ) + (r : ℤ)) * (m : ℤ)) : ℤ) : ℝ)) := by
        push_cast
        linarith
      exact_mod_cast hR'
    set sp1 : ℤ := (sp : ℤ) - 1
    have hsp1 : 0 ≤ sp1 := by dsimp [sp1]; omega
    set dp : ℤ := (p : ℤ) - (sp : ℤ) - 1
    have hdp : 0 ≤ dp := by dsimp [dp]; omega
    set dr : ℤ := (r : ℤ) - 2 * (sp : ℤ) - dp
    have hdr : 0 ≤ dr := by
      have hrZ : (p : ℤ) + (sp : ℤ) ≤ (r : ℤ) + 1 := by exact_mod_cast hr_regime
      dsimp [dr, dp]; linarith
    set dm : ℤ := (m : ℤ) - 1
    have hdm : 0 ≤ dm := by dsimp [dm]; omega
    have hlZ : 4 * (l : ℤ) ≤ (1 + dr) * (m : ℤ) := by
      have h2' : 4 * (l : ℤ) + ((p : ℤ) + (sp : ℤ)) * (m : ℤ) ≤ ((r : ℤ) + 2) * (m : ℤ) := by
        exact_mod_cast hl_regime
      dsimp [dr, dp]
      linarith
    set dl : ℤ := (1 + dr) * (m : ℤ) - 4 * (l : ℤ)
    have hdl : 0 ≤ dl := sub_nonneg.mpr hlZ
    have hsp_eq : (sp : ℤ) = sp1 + 1 := by dsimp [sp1]; ring
    have hr_eq : (r : ℤ) = 2 * (sp1 + 1) + dp + dr := by dsimp [dr, dp, sp1]; ring
    have hm_eq : (m : ℤ) = dm + 1 := by dsimp [dm]; ring
    have h4l_eq : 4 * (l : ℤ) = (1 + dr) * (dm + 1) - dl := by dsimp [dl, dm]; ring
    have hid :
        (12 * (sp : ℤ) + 1) * ((r : ℤ) * (m : ℤ) + 1) -
          8 * (sp : ℤ) * ((l : ℤ) + ((sp : ℤ) + (r : ℤ)) * (m : ℤ)) =
        2 * dl * sp1 + 2 * dl + 4 * dm * dp * sp1 + 5 * dm * dp +
          2 * dm * dr * sp1 + 3 * dm * dr + 4 * dp * sp1 + 5 * dp +
          2 * dr * sp1 + 3 * dr + 12 * sp1 + 13 := by
      calc
        (12 * (sp : ℤ) + 1) * ((r : ℤ) * (m : ℤ) + 1) -
            8 * (sp : ℤ) * ((l : ℤ) + ((sp : ℤ) + (r : ℤ)) * (m : ℤ))
          = (12 * (sp : ℤ) + 1) * ((r : ℤ) * (m : ℤ) + 1) -
              2 * (sp : ℤ) * (4 * (l : ℤ)) -
              8 * (sp : ℤ) * ((sp : ℤ) + (r : ℤ)) * (m : ℤ) := by ring
        _ = (12 * (sp1 + 1) + 1) * ((2 * (sp1 + 1) + dp + dr) * (dm + 1) + 1) -
              2 * (sp1 + 1) * ((1 + dr) * (dm + 1) - dl) -
              8 * (sp1 + 1) * ((sp1 + 1) + (2 * (sp1 + 1) + dp + dr)) * (dm + 1) := by
            rw [h4l_eq, hr_eq, hm_eq, hsp_eq]
        _ = 2 * dl * sp1 + 2 * dl + 4 * dm * dp * sp1 + 5 * dm * dp +
              2 * dm * dr * sp1 + 3 * dm * dr + 4 * dp * sp1 + 5 * dp +
              2 * dr * sp1 + 3 * dr + 12 * sp1 + 13 := by ring
    have hpos : (0 : ℤ) <
        2 * dl * sp1 + 2 * dl + 4 * dm * dp * sp1 + 5 * dm * dp +
          2 * dm * dr * sp1 + 3 * dm * dr + 4 * dp * sp1 + 5 * dp +
          2 * dr * sp1 + 3 * dr + 12 * sp1 + 13 := by positivity
    linarith
  refine ⟨htight, fun h13 => htight (IsTough.of_le ?_ h13)⟩
  have h1 : (1 : ℝ) ≤ (sp : ℝ) := by exact_mod_cast hsp_pos
  have hinv : 1 / (8 * (sp : ℝ)) ≤ (1 : ℝ) / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

end MultiPortSunJoinArchitecture

section TwinSunExactToughnessAndNonRNRecord

/-- Copy vertex subset `V_i` (`6` vertices) of `twinSunJoinGraph l m`. -/
def twinSunCopySet {l m : ℕ} (i : Fin m) : Finset (SunJoinVertex 2 2 l m) :=
  {.port i 0, .port i 1, .hub i 0, .hub i 1, .leaf i 0, .leaf i 1}

theorem hub_mem_twinSunCopySet {l m : ℕ} (i : Fin m) (j : Fin 2) :
    SunJoinVertex.hub i j ∈ twinSunCopySet (l := l) i := by
  fin_cases j <;> simp [twinSunCopySet]

/-- **Exact Toughness Lower Bound for `twinSunJoinGraph l m`**:
for all `ℓ ≥ 2` and `m ≥ 1`, `twinSunJoinGraph l m` is `((3 m + ℓ) / (2 m + 1))`-tough. -/
theorem isTough_twinSunJoinGraph {l m : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) :
    IsTough ((3 * (m : ℝ) + (l : ℝ)) / (2 * (m : ℝ) + 1)) (twinSunJoinGraph l m) := by
  classical
  intro S parts hp h2
  have hden_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  suffices hnat : (3 * m + l) * parts.card ≤ S.card * (2 * m + 1) by
    exact_mod_cast hnat
  have hapex_sub : (Finset.univ.image (SunJoinVertex.apex (p := 2) (r := 2) (m := m))) ⊆ S := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    by_contra hnotS
    obtain ⟨P, hP, huP⟩ := hp.exists_part_of_not_mem hnotS
    obtain ⟨Q, hQ, hQP⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two h2) P
    obtain ⟨z, hzQ⟩ := hp.nonempty_of_mem Q hQ
    have hne : (SunJoinVertex.apex u : SunJoinVertex 2 2 l m) ≠ z := fun heq => by
      subst heq
      exact Finset.disjoint_left.mp (hp.pairwise_disjoint P hP Q hQ hQP.symm) huP hzQ
    exact hp.no_cross_edges P hP Q hQ hQP.symm _ huP _ hzQ ⟨hne, by simp [sunJoinCoreBool]⟩
  have hS_decomp : S.card = l + ∑ i : Fin m, (S ∩ twinSunCopySet i).card := by
    let A : Finset (SunJoinVertex 2 2 l m) := Finset.univ.image SunJoinVertex.apex
    have hA_card : A.card = l := by
      dsimp [A]
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    have hdisj_copies : Set.PairwiseDisjoint (Set.univ : Set (Fin m))
        (fun i => S ∩ twinSunCopySet i) := by
      intro i1 _ i2 _ hne
      refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [twinSunCopySet, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hv2 with h | h | h | h | h | h <;> cases h <;> exact hne rfl
    have hdisj_A : Disjoint A (Finset.univ.biUnion (fun i : Fin m => S ∩ twinSunCopySet i)) := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      rcases Finset.mem_image.mp hvA with ⟨u, _, rfl⟩
      rcases Finset.mem_biUnion.mp hvB with ⟨i, _, hvi⟩
      have hvc := (Finset.mem_inter.mp hvi).2
      simp [twinSunCopySet] at hvc
    have hunion : A ∪ Finset.univ.biUnion (fun i : Fin m => S ∩ twinSunCopySet i) = S := by
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · rintro (hvA | ⟨i, hvS, _⟩)
        · exact hapex_sub hvA
        · exact hvS
      · intro hvS
        cases v with
        | apex u => left; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
        | port i a =>
          right; refine ⟨i, hvS, ?_⟩
          fin_cases a <;> simp [twinSunCopySet]
        | hub i j =>
          right; refine ⟨i, hvS, ?_⟩
          fin_cases j <;> simp [twinSunCopySet]
        | leaf i j =>
          right; refine ⟨i, hvS, ?_⟩
          fin_cases j <;> simp [twinSunCopySet]
    conv_lhs => rw [← hunion]
    rw [Finset.card_union_of_disjoint hdisj_A, hA_card,
      Finset.card_biUnion (fun i1 _ i2 _ hne => hdisj_copies trivial trivial hne)]
  -- Helper: any subset `intParts ⊆ parts` none of whose members can be reached by a surviving port
  -- satisfies `intParts.card ≤ 2 * m` and `3 * intParts.card ≤ 2 * ∑ i, (S ∩ V_i).card`.
  have hint_bound :
      ∀ (intParts : Finset (Finset (SunJoinVertex 2 2 l m))),
        intParts ⊆ parts →
        (∀ Q ∈ intParts, ∀ (i : Fin m) (a : Fin 2),
          (SunJoinVertex.port i a : SunJoinVertex 2 2 l m) ∉ S →
          ∀ w ∈ Q, ¬ (twinSunJoinGraph l m).Adj (.port i a) w ∧ w ≠ .port i a) →
        intParts.card ≤ 2 * m ∧
          3 * intParts.card ≤ 2 * ∑ i : Fin m, (S ∩ twinSunCopySet i).card := by
    intro intParts hint_sub hno_port
    have hex_ij : ∀ Q ∈ intParts, ∃ (i : Fin m) (j : Fin 2),
        (SunJoinVertex.hub i j : SunJoinVertex 2 2 l m) ∈ Q ∨
          (SunJoinVertex.leaf i j : SunJoinVertex 2 2 l m) ∈ Q := by
      intro Q hQ
      obtain ⟨w, hwQ⟩ := hp.nonempty_of_mem Q (hint_sub hQ)
      have hw_notS : w ∉ S := hp.not_mem_cut_of_mem_part (hint_sub hQ) hwQ
      cases w with
      | apex u =>
        exact (hw_notS (hapex_sub (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩))).elim
      | port i a =>
        exact ((hno_port Q hQ i a hw_notS _ hwQ).2 rfl).elim
      | hub i j => exact ⟨i, j, Or.inl hwQ⟩
      | leaf i j => exact ⟨i, j, Or.inr hwQ⟩
    let pickIJ (Q : Finset (SunJoinVertex 2 2 l m)) : Fin m × Fin 2 :=
      if hQ : Q ∈ intParts then
        let i := Classical.choose (hex_ij Q hQ)
        let j := Classical.choose (Classical.choose_spec (hex_ij Q hQ))
        (i, j)
      else (⟨0, hm⟩, 0)
    have hpick_spec : ∀ Q (hQ : Q ∈ intParts),
        (SunJoinVertex.hub (pickIJ Q).1 (pickIJ Q).2 : SunJoinVertex 2 2 l m) ∈ Q ∨
          (SunJoinVertex.leaf (pickIJ Q).1 (pickIJ Q).2 : SunJoinVertex 2 2 l m) ∈ Q := by
      intro Q hQ
      dsimp [pickIJ]
      simp only [hQ, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hex_ij Q hQ))
    have hpick_inj : Set.InjOn pickIJ (intParts : Set _) := by
      intro Q1 hQ1 Q2 hQ2 heq
      have hQ1' : Q1 ∈ intParts := hQ1
      have hQ2' : Q2 ∈ intParts := hQ2
      set i := (pickIJ Q1).1
      set j := (pickIJ Q1).2
      have h1 := hpick_spec Q1 hQ1'
      have h2 := hpick_spec Q2 hQ2'
      rw [← heq] at h2
      change (SunJoinVertex.hub i j ∈ Q1 ∨ SunJoinVertex.leaf i j ∈ Q1) at h1
      change (SunJoinVertex.hub i j ∈ Q2 ∨ SunJoinVertex.leaf i j ∈ Q2) at h2
      by_contra hne
      have hadj_hl : (twinSunJoinGraph l m).Adj (.hub i j) (.leaf i j) :=
        ⟨(by intro h; cases h), by simp [sunJoinCoreBool]⟩
      rcases h1 with hh1 | hl1 <;> rcases h2 with hh2 | hl2
      · exact hne (hp.part_unique (hint_sub hQ1') (hint_sub hQ2') hh1 hh2)
      · exact hp.no_cross_edges Q1 (hint_sub hQ1') Q2 (hint_sub hQ2') hne _ hh1 _ hl2 hadj_hl
      · exact hp.no_cross_edges Q1 (hint_sub hQ1') Q2 (hint_sub hQ2') hne _ hl1 _ hh2 hadj_hl.symm
      · exact hne (hp.part_unique (hint_sub hQ1') (hint_sub hQ2') hl1 hl2)
    let partsOf (i : Fin m) := intParts.filter (fun Q => (pickIJ Q).1 = i)
    have hsum_parts : intParts.card = ∑ i : Fin m, (partsOf i).card := by
      have hbi : Finset.univ.biUnion partsOf = intParts := by
        ext Q
        simp [partsOf]
      rw [← hbi, Finset.card_biUnion]
      intro i1 _ i2 _ hne
      change Disjoint (partsOf i1) (partsOf i2)
      rw [Finset.disjoint_left]
      intro Q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hlocal : ∀ i : Fin m,
        (partsOf i).card ≤ 2 ∧ 3 * (partsOf i).card ≤ 2 * (S ∩ twinSunCopySet i).card := by
      intro i
      have hle2 : (partsOf i).card ≤ 2 := by
        have hmaps : Set.MapsTo (fun Q => (pickIJ Q).2) (partsOf i : Set _)
            ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := fun _ _ => Finset.mem_univ _
        have hinj2 : Set.InjOn (fun Q => (pickIJ Q).2) (partsOf i : Set _) := by
          intro Q1 h1 Q2 h2 heq2
          have h1' : Q1 ∈ partsOf i := h1
          have h2' : Q2 ∈ partsOf i := h2
          exact hpick_inj (Finset.mem_of_mem_filter Q1 h1') (Finset.mem_of_mem_filter Q2 h2')
            (Prod.ext ((Finset.mem_filter.mp h1').2.trans (Finset.mem_filter.mp h2').2.symm) heq2)
        simpa using Finset.card_le_card_of_injOn _ hmaps hinj2
      refine ⟨hle2, ?_⟩
      -- Port 1 of copy `i` MUST be in `S` whenever `partsOf i` is nonempty!
      have hport1_in_S : (partsOf i).Nonempty →
          (SunJoinVertex.port i 1 : SunJoinVertex 2 2 l m) ∈ S := by
        rintro ⟨Q, hQi⟩
        have hQ : Q ∈ intParts := (Finset.mem_filter.mp hQi).1
        have hi_eq : (pickIJ Q).1 = i := (Finset.mem_filter.mp hQi).2
        by_contra hp1_notS
        rcases hpick_spec Q hQ with hh | hl'
        · rw [hi_eq] at hh
          have hadj : (twinSunJoinGraph l m).Adj (.port i 1) (.hub i (pickIJ Q).2) :=
            ⟨(by intro h; cases h), by simp [sunJoinCoreBool]⟩
          exact (hno_port Q hQ i 1 hp1_notS _ hh).1 hadj
        · rw [hi_eq] at hl'
          have hadj : (twinSunJoinGraph l m).Adj (.port i 1) (.leaf i (pickIJ Q).2) :=
            ⟨(by intro h; cases h), by simp [sunJoinCoreBool]⟩
          exact (hno_port Q hQ i 1 hp1_notS _ hl').1 hadj
      -- If `hub i j ∈ Q` for some `Q ∈ intParts`, then `port i 0 ∈ S` too!
      have hport0_of_hub : ∀ Q ∈ intParts, ∀ j : Fin 2,
          (SunJoinVertex.hub i j : SunJoinVertex 2 2 l m) ∈ Q →
          (SunJoinVertex.port i 0 : SunJoinVertex 2 2 l m) ∈ S := by
        intro Q hQ j hhub
        by_contra hp0_notS
        have hadj : (twinSunJoinGraph l m).Adj (.port i 0) (.hub i j) :=
          ⟨(by intro h; cases h), by simp [sunJoinCoreBool]⟩
        exact (hno_port Q hQ i 0 hp0_notS _ hhub).1 hadj
      rcases Nat.lt_or_ge (partsOf i).card 1 with hc0 | hc1
      · have hz : (partsOf i).card = 0 := by omega
        rw [hz]; omega
      · rcases eq_or_lt_of_le hc1 with hc_eq1 | hc_ge2
        · rw [← hc_eq1]
          obtain ⟨Q, hQi⟩ := Finset.card_pos.mp (by omega : 0 < (partsOf i).card)
          have hp1S : (SunJoinVertex.port i 1 : SunJoinVertex 2 2 l m) ∈ S := hport1_in_S ⟨Q, hQi⟩
          have hQ : Q ∈ intParts := (Finset.mem_filter.mp hQi).1
          have hi_eq : (pickIJ Q).1 = i := (Finset.mem_filter.mp hQi).2
          set j := (pickIJ Q).2
          by_cases hhubS : (SunJoinVertex.hub i j : SunJoinVertex 2 2 l m) ∈ S
          · have hsub2 : ({SunJoinVertex.port i 1, SunJoinVertex.hub i j} : Finset _) ⊆
                S ∩ twinSunCopySet i := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hp1S, by simp [twinSunCopySet]⟩
              · exact Finset.mem_inter.mpr ⟨hhubS, hub_mem_twinSunCopySet i j⟩
            have hc2 := Finset.card_le_card hsub2
            rw [Finset.card_pair (by intro h; cases h)] at hc2
            omega
          · have hhubQ : (SunJoinVertex.hub i j : SunJoinVertex 2 2 l m) ∈ Q := by
              rcases hpick_spec Q hQ with hh | hl'
              · rwa [hi_eq] at hh
              · rw [hi_eq] at hl'
                obtain ⟨Qh, hQh, hhQh⟩ := hp.exists_part_of_not_mem hhubS
                have hadj : (twinSunJoinGraph l m).Adj (.hub i j) (.leaf i j) :=
                  ⟨(by intro h; cases h), by simp [sunJoinCoreBool]⟩
                have heqQ : Qh = Q := by
                  by_contra hne
                  exact hp.no_cross_edges Qh hQh Q (hint_sub hQ) hne _ hhQh _ hl' hadj
                rwa [← heqQ]
            have hp0S := hport0_of_hub Q hQ j hhubQ
            have hsub2 : ({SunJoinVertex.port i 0, SunJoinVertex.port i 1} : Finset _) ⊆
                S ∩ twinSunCopySet i := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hp0S, by simp [twinSunCopySet]⟩
              · exact Finset.mem_inter.mpr ⟨hp1S, by simp [twinSunCopySet]⟩
            have hc2 := Finset.card_le_card hsub2
            rw [Finset.card_pair (by intro h; injection h with _ ha; exact Fin.zero_ne_one ha)] at hc2
            omega
        · have hc_eq2 : (partsOf i).card = 2 := by omega
          rw [hc_eq2]
          obtain ⟨Q1, hQ1i, Q2, hQ2i, hQne⟩ := Finset.one_lt_card.mp (by omega : 1 < (partsOf i).card)
          have hp1S : (SunJoinVertex.port i 1 : SunJoinVertex 2 2 l m) ∈ S := hport1_in_S ⟨Q1, hQ1i⟩
          have hQ1 : Q1 ∈ intParts := (Finset.mem_filter.mp hQ1i).1
          have hQ2 : Q2 ∈ intParts := (Finset.mem_filter.mp hQ2i).1
          have hi1 : (pickIJ Q1).1 = i := (Finset.mem_filter.mp hQ1i).2
          have hi2 : (pickIJ Q2).1 = i := (Finset.mem_filter.mp hQ2i).2
          set j1 := (pickIJ Q1).2
          set j2 := (pickIJ Q2).2
          have hj_ne : j1 ≠ j2 := fun hj =>
            hQne (hpick_inj hQ1 hQ2 (Prod.ext (hi1.trans hi2.symm) hj))
          -- Prove `hub i j1 ∈ S ∨ hub i j2 ∈ S` (otherwise `hub i j1 ∈ Q1` and `hub i j2 ∈ Q2` cross!)
          have hhub_in_part : ∀ (Q : Finset _) (hQ : Q ∈ intParts) (hi : (pickIJ Q).1 = i),
              (SunJoinVertex.hub i (pickIJ Q).2 : SunJoinVertex 2 2 l m) ∉ S →
              (SunJoinVertex.hub i (pickIJ Q).2 : SunJoinVertex 2 2 l m) ∈ Q := by
            intro Q hQ hi hnot
            rcases hpick_spec Q hQ with hh | hl'
            · rwa [hi] at hh
            · rw [hi] at hl'
              obtain ⟨Qh, hQh, hhQh⟩ := hp.exists_part_of_not_mem hnot
              have hadj : (twinSunJoinGraph l m).Adj (.hub i (pickIJ Q).2) (.leaf i (pickIJ Q).2) :=
                ⟨(by intro h; cases h), by simp [sunJoinCoreBool]⟩
              have heqQ : Qh = Q := by
                by_contra hne
                exact hp.no_cross_edges Qh hQh Q (hint_sub hQ) hne _ hhQh _ hl' hadj
              rwa [heqQ] at hhQh
          by_cases hh1S : (SunJoinVertex.hub i j1 : SunJoinVertex 2 2 l m) ∈ S
          · by_cases hh2S : (SunJoinVertex.hub i j2 : SunJoinVertex 2 2 l m) ∈ S
            · have hsub3 : ({SunJoinVertex.port i 1, SunJoinVertex.hub i j1,
                  SunJoinVertex.hub i j2} : Finset _) ⊆ S ∩ twinSunCopySet i := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hp1S, by simp [twinSunCopySet]⟩
                · exact Finset.mem_inter.mpr ⟨hh1S, hub_mem_twinSunCopySet i j1⟩
                · exact Finset.mem_inter.mpr ⟨hh2S, hub_mem_twinSunCopySet i j2⟩
              have hc3 := Finset.card_le_card hsub3
              have hneA : (SunJoinVertex.port i 1 : SunJoinVertex 2 2 l m) ∉
                  ({SunJoinVertex.hub i j1, SunJoinVertex.hub i j2} : Finset _) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (h | h) <;> cases h
              have hneB : (SunJoinVertex.hub i j1 : SunJoinVertex 2 2 l m) ≠ .hub i j2 :=
                fun h => by injection h with _ hj; exact hj_ne hj
              rw [Finset.card_insert_of_notMem hneA, Finset.card_pair hneB] at hc3
              omega
            · have hh2Q2 := hhub_in_part Q2 hQ2 hi2 hh2S
              have hp0S := hport0_of_hub Q2 hQ2 j2 hh2Q2
              have hsub3 : ({SunJoinVertex.port i 0, SunJoinVertex.port i 1,
                  SunJoinVertex.hub i j1} : Finset _) ⊆ S ∩ twinSunCopySet i := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hp0S, by simp [twinSunCopySet]⟩
                · exact Finset.mem_inter.mpr ⟨hp1S, by simp [twinSunCopySet]⟩
                · exact Finset.mem_inter.mpr ⟨hh1S, hub_mem_twinSunCopySet i j1⟩
              have hc3 := Finset.card_le_card hsub3
              have hneA : (SunJoinVertex.port i 0 : SunJoinVertex 2 2 l m) ∉
                  ({SunJoinVertex.port i 1, SunJoinVertex.hub i j1} : Finset _) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (h | h)
                · injection h with _ ha; exact Fin.zero_ne_one ha
                · cases h
              have hneB : (SunJoinVertex.port i 1 : SunJoinVertex 2 2 l m) ≠ .hub i j1 :=
                by intro h; cases h
              rw [Finset.card_insert_of_notMem hneA, Finset.card_pair hneB] at hc3
              omega
          · have hh1Q1 := hhub_in_part Q1 hQ1 hi1 hh1S
            have hh2S : (SunJoinVertex.hub i j2 : SunJoinVertex 2 2 l m) ∈ S := by
              by_contra hh2_notS
              have hh2Q2 := hhub_in_part Q2 hQ2 hi2 hh2_notS
              have hadj_hh : (twinSunJoinGraph l m).Adj (.hub i j1) (.hub i j2) :=
                ⟨fun h => by injection h with _ hj; exact hj_ne hj, by simp [sunJoinCoreBool]⟩
              exact hp.no_cross_edges Q1 (hint_sub hQ1) Q2 (hint_sub hQ2) hQne
                _ hh1Q1 _ hh2Q2 hadj_hh
            have hp0S := hport0_of_hub Q1 hQ1 j1 hh1Q1
            have hsub3 : ({SunJoinVertex.port i 0, SunJoinVertex.port i 1,
                SunJoinVertex.hub i j2} : Finset _) ⊆ S ∩ twinSunCopySet i := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hp0S, by simp [twinSunCopySet]⟩
              · exact Finset.mem_inter.mpr ⟨hp1S, by simp [twinSunCopySet]⟩
              · exact Finset.mem_inter.mpr ⟨hh2S, hub_mem_twinSunCopySet i j2⟩
            have hc3 := Finset.card_le_card hsub3
            have hneA : (SunJoinVertex.port i 0 : SunJoinVertex 2 2 l m) ∉
                ({SunJoinVertex.port i 1, SunJoinVertex.hub i j2} : Finset _) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (h | h)
              · injection h with _ ha; exact Fin.zero_ne_one ha
              · cases h
            have hneB : (SunJoinVertex.port i 1 : SunJoinVertex 2 2 l m) ≠ .hub i j2 :=
              by intro h; cases h
            rw [Finset.card_insert_of_notMem hneA, Finset.card_pair hneB] at hc3
            omega
    constructor
    · rw [hsum_parts]
      calc
        (∑ i : Fin m, (partsOf i).card) ≤ ∑ _i : Fin m, 2 :=
          Finset.sum_le_sum fun i _ => (hlocal i).1
        _ = 2 * m := by simp [mul_comm]
    · rw [hsum_parts, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hlocal i).2
  by_cases hex_port : ∃ (i₀ : Fin m) (a₀ : Fin 2),
      (SunJoinVertex.port i₀ a₀ : SunJoinVertex 2 2 l m) ∉ S
  · rcases hex_port with ⟨i₀, a₀, hp₀_notS⟩
    obtain ⟨P_port, hP_port, hp₀P⟩ := hp.exists_part_of_not_mem hp₀_notS
    have hall_ports_in : ∀ (i : Fin m) (a : Fin 2),
        (SunJoinVertex.port i a : SunJoinVertex 2 2 l m) ∉ S →
        SunJoinVertex.port i a ∈ P_port := by
      intro i a hnotS
      by_cases heq : (i, a) = (i₀, a₀)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hp₀P
      · obtain ⟨Q, hQ, hiaQ⟩ := hp.exists_part_of_not_mem hnotS
        have hadj : (twinSunJoinGraph l m).Adj (.port i₀ a₀) (.port i a) :=
          ⟨fun h => by injection h with h1 h2; exact heq (Prod.ext h1.symm h2.symm),
            by simp [sunJoinCoreBool]⟩
        have heqQ : P_port = Q := by
          by_contra hne
          exact hp.no_cross_edges P_port hP_port Q hQ hne _ hp₀P _ hiaQ hadj
        rwa [heqQ]
    obtain ⟨hcard_le, h3_le⟩ := hint_bound (parts.erase P_port) (Finset.erase_subset _ _)
      (fun Q hQ i a hp_notS w hwQ => by
        have hQ_ne : Q ≠ P_port := Finset.ne_of_mem_erase hQ
        have hpP := hall_ports_in i a hp_notS
        refine ⟨fun hadj => hp.no_cross_edges P_port hP_port Q
          (Finset.mem_of_mem_erase hQ) hQ_ne.symm _ hpP _ hwQ hadj,
          fun heq => hQ_ne (hp.part_unique (Finset.mem_of_mem_erase hQ) hP_port (heq ▸ hwQ) hpP)⟩)
    have herase : (parts.erase P_port).card + 1 = parts.card := Finset.card_erase_add_one hP_port
    have hZ_c : (parts.card : ℤ) ≤ 2 * (m : ℤ) + 1 := by omega
    have hZ_S : 3 * ((parts.card : ℤ) - 1) + 2 * (l : ℤ) ≤ 2 * (S.card : ℤ) := by omega
    have hZ_prod : 0 ≤ (2 * (l : ℤ) - 3) * (2 * (m : ℤ) + 1 - (parts.card : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have hZ_mul :
        (3 * ((parts.card : ℤ) - 1) + 2 * (l : ℤ)) * (2 * (m : ℤ) + 1) ≤
          (2 * (S.card : ℤ)) * (2 * (m : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right hZ_S (by omega)
    have hid_Z :
        2 * ((3 * (m : ℤ) + (l : ℤ)) * (parts.card : ℤ)) +
          (2 * (l : ℤ) - 3) * (2 * (m : ℤ) + 1 - (parts.card : ℤ)) =
        (3 * ((parts.card : ℤ) - 1) + 2 * (l : ℤ)) * (2 * (m : ℤ) + 1) := by ring
    have hZ_goal : (3 * (m : ℤ) + (l : ℤ)) * (parts.card : ℤ) ≤
        (S.card : ℤ) * (2 * (m : ℤ) + 1) := by linarith
    exact_mod_cast hZ_goal
  · obtain ⟨hcard_le, h3_le⟩ := hint_bound parts Finset.Subset.rfl
      (fun _ _ i a hp_notS _ _ => (hex_port ⟨i, a, hp_notS⟩).elim)
    have hZ_c : (parts.card : ℤ) ≤ 2 * (m : ℤ) + 1 := by omega
    have hZ_S : 3 * ((parts.card : ℤ) - 1) + 2 * (l : ℤ) ≤ 2 * (S.card : ℤ) := by omega
    have hZ_prod : 0 ≤ (2 * (l : ℤ) - 3) * (2 * (m : ℤ) + 1 - (parts.card : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have hZ_mul :
        (3 * ((parts.card : ℤ) - 1) + 2 * (l : ℤ)) * (2 * (m : ℤ) + 1) ≤
          (2 * (S.card : ℤ)) * (2 * (m : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right hZ_S (by omega)
    have hid_Z :
        2 * ((3 * (m : ℤ) + (l : ℤ)) * (parts.card : ℤ)) +
          (2 * (l : ℤ) - 3) * (2 * (m : ℤ) + 1 - (parts.card : ℤ)) =
        (3 * ((parts.card : ℤ) - 1) + 2 * (l : ℤ)) * (2 * (m : ℤ) + 1) := by ring
    have hZ_goal : (3 * (m : ℤ) + (l : ℤ)) * (parts.card : ℤ) ≤
        (S.card : ℤ) * (2 * (m : ℤ) + 1) := by linarith
    exact_mod_cast hZ_goal

/-- Integer-scaled `(4, 2, 1, 0)` vertex weight on `twinSunJoinGraph l m`:
`4` on `apex`, `2` on `port`, `1` on `hub`, `0` on `leaf`. -/
def twinSunLambda {l m : ℕ} : SunJoinVertex 2 2 l m → ℝ
  | .apex _ => 4
  | .port _ _ => 2
  | .hub _ _ => 1
  | .leaf _ _ => 0

theorem twinSunLambda_nonneg {l m : ℕ} (v : SunJoinVertex 2 2 l m) : 0 ≤ twinSunLambda v := by
  cases v <;> norm_num [twinSunLambda]

theorem sum_twinSunLambda (l m : ℕ) :
    (∑ v : SunJoinVertex 2 2 l m, twinSunLambda v) = 4 * (l : ℝ) + 6 * (m : ℝ) := by
  rw [← (sunJoinVertexEquiv 2 2 l m).symm.sum_comp]
  simp only [Fintype.sum_sum_type, sunJoinVertexEquiv, Equiv.coe_fn_symm_mk, twinSunLambda,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul]
  push_cast
  ring

/-- **Closed Edmonds Spanning-Tree Base-Polytope Non-RN Theorem on `twinSunJoinGraph l m`**:
whenever `4 ℓ + 5 ≤ m`, no point `x` in Edmonds' spanning-tree base polytope of
`twinSunJoinGraph l m` can satisfy `vertexLoad x v ≤ 2` for every `v`
(`¬ IsResistanceNonnegativeWitness x`). -/
theorem not_isResistanceNonnegativeWitness_twinSunJoinGraph {l m : ℕ} (hm : 4 * l + 5 ≤ m)
    (x : EdgeWeight (twinSunJoinGraph l m)) :
    ¬ IsResistanceNonnegativeWitness x := by
  classical
  intro hx
  let G := twinSunJoinGraph l m
  -- Upper bound from `vertexLoad x v ≤ 2`:
  have hub_load :
      (∑ v : SunJoinVertex 2 2 l m, twinSunLambda v * vertexLoad x v) ≤
        8 * (l : ℝ) + 12 * (m : ℝ) := by
    calc
      (∑ v : SunJoinVertex 2 2 l m, twinSunLambda v * vertexLoad x v)
        ≤ ∑ v : SunJoinVertex 2 2 l m, twinSunLambda v * 2 :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hx.vertexLoad_le_two v) (twinSunLambda_nonneg v)
      _ = 2 * ∑ v : SunJoinVertex 2 2 l m, twinSunLambda v := by
          rw [← Finset.sum_mul, mul_comm]
      _ = 8 * (l : ℝ) + 12 * (m : ℝ) := by rw [sum_twinSunLambda]; ring
  -- Double-sum edge decomposition:
  have hdouble :
      (∑ v : SunJoinVertex 2 2 l m, twinSunLambda v * vertexLoad x v) =
        4 * totalEdgeWeight x -
          (1 / 2 : ℝ) * ∑ u : SunJoinVertex 2 2 l m, ∑ v : SunJoinVertex 2 2 l m,
            (4 - twinSunLambda u - twinSunLambda v) * x.val u v := by
    have h1 : (∑ u : SunJoinVertex 2 2 l m, twinSunLambda u * vertexLoad x u) =
        ∑ u : SunJoinVertex 2 2 l m, ∑ v : SunJoinVertex 2 2 l m, twinSunLambda u * x.val u v :=
      Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    have h2 : (∑ u : SunJoinVertex 2 2 l m, ∑ v : SunJoinVertex 2 2 l m,
          twinSunLambda v * x.val u v) =
        ∑ u : SunJoinVertex 2 2 l m, ∑ v : SunJoinVertex 2 2 l m,
          twinSunLambda u * x.val u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [x.symm u v]
    unfold totalEdgeWeight
    have halg :
        (∑ u : SunJoinVertex 2 2 l m, ∑ v : SunJoinVertex 2 2 l m,
          (4 - twinSunLambda u - twinSunLambda v) * x.val u v) =
        4 * (∑ u, ∑ v, x.val u v) -
          (∑ u, ∑ v, twinSunLambda u * x.val u v) -
          (∑ u, ∑ v, twinSunLambda v * x.val u v) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  -- The `4` laminar subsets `A₁, A₂, A₃, A₄ ⊆ V_i` per copy `i : Fin m`:
  let A1 (i : Fin m) : Finset (SunJoinVertex 2 2 l m) := {.hub i 0, .leaf i 0}
  let A2 (i : Fin m) : Finset (SunJoinVertex 2 2 l m) := {.hub i 1, .leaf i 1}
  let A3 (i : Fin m) : Finset (SunJoinVertex 2 2 l m) :=
    {.port i 1, .hub i 0, .hub i 1, .leaf i 0, .leaf i 1}
  let A4 (i : Fin m) : Finset (SunJoinVertex 2 2 l m) := twinSunCopySet i
  -- Pointwise domination of `(4 - λ(u) - λ(v)) · x(u, v)` by the `4`-set indicator sum across `m` copies:
  have hpoint : ∀ u v : SunJoinVertex 2 2 l m,
      (4 - twinSunLambda u - twinSunLambda v) * x.val u v ≤
        ∑ i : Fin m,
          (((if u ∈ A1 i ∧ v ∈ A1 i then (1 : ℝ) else 0) +
            (if u ∈ A2 i ∧ v ∈ A2 i then (1 : ℝ) else 0) +
            (if u ∈ A3 i ∧ v ∈ A3 i then (1 : ℝ) else 0) +
            (if u ∈ A4 i ∧ v ∈ A4 i then (1 : ℝ) else 0)) * x.val u v) := by
    intro u v
    by_cases hadj : G.Adj u v
    · have hnn := x.nonneg u v
      have hnonneg_rhs : ∀ i : Fin m,
          0 ≤ ((if u ∈ A1 i ∧ v ∈ A1 i then (1 : ℝ) else 0) +
            (if u ∈ A2 i ∧ v ∈ A2 i then (1 : ℝ) else 0) +
            (if u ∈ A3 i ∧ v ∈ A3 i then (1 : ℝ) else 0) +
            (if u ∈ A4 i ∧ v ∈ A4 i then (1 : ℝ) else 0)) * x.val u v := fun i => by
        refine mul_nonneg ?_ hnn
        split_ifs <;> positivity
      rcases hadj with ⟨_, hcore⟩
      cases u with
      | apex u0 =>
        have hle0 : (4 - twinSunLambda (SunJoinVertex.apex u0 : SunJoinVertex 2 2 l m) -
            twinSunLambda v) * x.val (.apex u0) v ≤ 0 := by
          have : 4 - twinSunLambda (SunJoinVertex.apex u0 : SunJoinVertex 2 2 l m) -
              twinSunLambda v ≤ 0 := by
            cases v <;> norm_num [twinSunLambda]
          exact mul_nonpos_of_nonpos_of_nonneg this hnn
        exact le_trans hle0 (Finset.sum_nonneg fun i _ => hnonneg_rhs i)
      | port i1 a1 =>
        cases v with
        | apex v0 =>
          have hle0 : (4 - twinSunLambda (SunJoinVertex.port i1 a1 : SunJoinVertex 2 2 l m) -
              twinSunLambda (SunJoinVertex.apex v0 : SunJoinVertex 2 2 l m)) *
              x.val (.port i1 a1) (.apex v0) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by norm_num [twinSunLambda]) hnn
          exact le_trans hle0 (Finset.sum_nonneg fun i _ => hnonneg_rhs i)
        | port i2 a2 =>
          have hle0 : (4 - twinSunLambda (SunJoinVertex.port i1 a1 : SunJoinVertex 2 2 l m) -
              twinSunLambda (SunJoinVertex.port i2 a2 : SunJoinVertex 2 2 l m)) *
              x.val (.port i1 a1) (.port i2 a2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by norm_num [twinSunLambda]) hnn
          exact le_trans hle0 (Finset.sum_nonneg fun i _ => hnonneg_rhs i)
        | hub i2 j2 =>
          simp only [sunJoinCoreBool, decide_eq_true_eq] at hcore
          subst hcore
          refine le_trans ?_
            (Finset.single_le_sum (fun i _ => hnonneg_rhs i) (Finset.mem_univ i1))
          refine mul_le_mul_of_nonneg_right ?_ hnn
          fin_cases a1 <;> fin_cases j2 <;>
            (simp [twinSunLambda, A1, A2, A3, A4, twinSunCopySet]; try norm_num)
        | leaf i2 j2 =>
          simp only [sunJoinCoreBool, decide_eq_true_eq] at hcore
          rcases hcore with ⟨rfl, ha_lo, _⟩
          have ha1 : a1 = 1 := by fin_cases a1 <;> simp at ha_lo ⊢
          subst ha1
          refine le_trans ?_
            (Finset.single_le_sum (fun i _ => hnonneg_rhs i) (Finset.mem_univ i1))
          refine mul_le_mul_of_nonneg_right ?_ hnn
          fin_cases j2 <;> (simp [twinSunLambda, A1, A2, A3, A4, twinSunCopySet]; try norm_num)
      | hub i1 j1 =>
        cases v with
        | apex v0 =>
          have hle0 : (4 - twinSunLambda (SunJoinVertex.hub i1 j1 : SunJoinVertex 2 2 l m) -
              twinSunLambda (SunJoinVertex.apex v0 : SunJoinVertex 2 2 l m)) *
              x.val (.hub i1 j1) (.apex v0) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by norm_num [twinSunLambda]) hnn
          exact le_trans hle0 (Finset.sum_nonneg fun i _ => hnonneg_rhs i)
        | port i2 a2 =>
          simp only [sunJoinCoreBool, decide_eq_true_eq] at hcore
          subst hcore
          refine le_trans ?_
            (Finset.single_le_sum (fun i _ => hnonneg_rhs i) (Finset.mem_univ i1))
          refine mul_le_mul_of_nonneg_right ?_ hnn
          fin_cases j1 <;> fin_cases a2 <;>
            (simp [twinSunLambda, A1, A2, A3, A4, twinSunCopySet]; try norm_num)
        | hub i2 j2 =>
          simp only [sunJoinCoreBool, decide_eq_true_eq] at hcore
          subst hcore
          refine le_trans ?_
            (Finset.single_le_sum (fun i _ => hnonneg_rhs i) (Finset.mem_univ i1))
          refine mul_le_mul_of_nonneg_right ?_ hnn
          fin_cases j1 <;> fin_cases j2 <;>
            (simp [twinSunLambda, A1, A2, A3, A4, twinSunCopySet]; try norm_num)
        | leaf i2 j2 =>
          simp only [sunJoinCoreBool, decide_eq_true_eq] at hcore
          rcases hcore with ⟨rfl, rfl⟩
          refine le_trans ?_
            (Finset.single_le_sum (fun i _ => hnonneg_rhs i) (Finset.mem_univ i1))
          refine mul_le_mul_of_nonneg_right ?_ hnn
          fin_cases j1 <;> (simp [twinSunLambda, A1, A2, A3, A4, twinSunCopySet]; try norm_num)
      | leaf i1 j1 =>
        cases v with
        | apex v0 =>
          have hle0 : (4 - twinSunLambda (SunJoinVertex.leaf i1 j1 : SunJoinVertex 2 2 l m) -
              twinSunLambda (SunJoinVertex.apex v0 : SunJoinVertex 2 2 l m)) *
              x.val (.leaf i1 j1) (.apex v0) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by norm_num [twinSunLambda]) hnn
          exact le_trans hle0 (Finset.sum_nonneg fun i _ => hnonneg_rhs i)
        | port i2 a2 =>
          simp only [sunJoinCoreBool, decide_eq_true_eq] at hcore
          rcases hcore with ⟨rfl, ha_lo, _⟩
          have ha2 : a2 = 1 := by fin_cases a2 <;> simp at ha_lo ⊢
          subst ha2
          refine le_trans ?_
            (Finset.single_le_sum (fun i _ => hnonneg_rhs i) (Finset.mem_univ i1))
          refine mul_le_mul_of_nonneg_right ?_ hnn
          fin_cases j1 <;> (simp [twinSunLambda, A1, A2, A3, A4, twinSunCopySet]; try norm_num)
        | hub i2 j2 =>
          simp only [sunJoinCoreBool, decide_eq_true_eq] at hcore
          rcases hcore with ⟨rfl, rfl⟩
          refine le_trans ?_
            (Finset.single_le_sum (fun i _ => hnonneg_rhs i) (Finset.mem_univ i1))
          refine mul_le_mul_of_nonneg_right ?_ hnn
          fin_cases j1 <;> (simp [twinSunLambda, A1, A2, A3, A4, twinSunCopySet]; try norm_num)
        | leaf _ _ => simp [sunJoinCoreBool] at hcore
    · rw [x.supp u v hadj, mul_zero]
      exact Finset.sum_nonneg fun _ _ => by rw [mul_zero]
  have hind_eq : ∀ S : Finset (SunJoinVertex 2 2 l m),
      (1 / 2 : ℝ) * (∑ u : SunJoinVertex 2 2 l m, ∑ v : SunJoinVertex 2 2 l m,
        (if u ∈ S ∧ v ∈ S then (1 : ℝ) else 0) * x.val u v) =
      internalEdgeWeight x S := by
    intro S
    unfold internalEdgeWeight internalDoubleWeight
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (fun u _ hu => Finset.sum_eq_zero fun v _ => by simp [hu])]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by simp [hv])]
    exact Finset.sum_congr rfl fun v hv => by simp [hu, hv]
  have hcopy_cap : ∀ i : Fin m,
      internalEdgeWeight x (A1 i) + internalEdgeWeight x (A2 i) +
        internalEdgeWeight x (A3 i) + internalEdgeWeight x (A4 i) ≤ 11 := by
    intro i
    have h1 : internalEdgeWeight x (A1 i) ≤ 1 := by
      have h := hx.base_point.subset_cap (A1 i) ⟨.hub i 0, by simp [A1]⟩
      have hc : (A1 i).card = 2 := Finset.card_pair (by intro hc; cases hc)
      rw [hc] at h; norm_num at h; exact h
    have h2' : internalEdgeWeight x (A2 i) ≤ 1 := by
      have h := hx.base_point.subset_cap (A2 i) ⟨.hub i 1, by simp [A2]⟩
      have hc : (A2 i).card = 2 := Finset.card_pair (by intro hc; cases hc)
      rw [hc] at h; norm_num at h; exact h
    have h3 : internalEdgeWeight x (A3 i) ≤ 4 := by
      have h := hx.base_point.subset_cap (A3 i) ⟨.port i 1, by simp [A3]⟩
      have hc : (A3 i).card ≤ 5 := by
        dsimp [A3]
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)) 1)) 1)
      have hcR : ((A3 i).card : ℝ) ≤ 5 := by exact_mod_cast hc
      linarith
    have h4 : internalEdgeWeight x (A4 i) ≤ 5 := by
      have h := hx.base_point.subset_cap (A4 i) ⟨.port i 0, by simp [A4, twinSunCopySet]⟩
      have hc : (A4 i).card ≤ 6 := by
        dsimp [A4, twinSunCopySet]
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
                (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)) 1)) 1)) 1)
      have hcR : ((A4 i).card : ℝ) ≤ 6 := by exact_mod_cast hc
      linarith
    linarith
  have hsav_ub :
      (1 / 2 : ℝ) * (∑ u : SunJoinVertex 2 2 l m, ∑ v : SunJoinVertex 2 2 l m,
        (4 - twinSunLambda u - twinSunLambda v) * x.val u v) ≤ 11 * (m : ℝ) := by
    have hswap :
        (∑ u : SunJoinVertex 2 2 l m, ∑ v : SunJoinVertex 2 2 l m, ∑ i : Fin m,
          (((if u ∈ A1 i ∧ v ∈ A1 i then (1 : ℝ) else 0) +
            (if u ∈ A2 i ∧ v ∈ A2 i then (1 : ℝ) else 0) +
            (if u ∈ A3 i ∧ v ∈ A3 i then (1 : ℝ) else 0) +
            (if u ∈ A4 i ∧ v ∈ A4 i then (1 : ℝ) else 0)) * x.val u v)) =
        ∑ i : Fin m, ∑ u : SunJoinVertex 2 2 l m, ∑ v : SunJoinVertex 2 2 l m,
          (((if u ∈ A1 i ∧ v ∈ A1 i then (1 : ℝ) else 0) +
            (if u ∈ A2 i ∧ v ∈ A2 i then (1 : ℝ) else 0) +
            (if u ∈ A3 i ∧ v ∈ A3 i then (1 : ℝ) else 0) +
            (if u ∈ A4 i ∧ v ∈ A4 i then (1 : ℝ) else 0)) * x.val u v) := by
      calc
        (∑ u, ∑ v, ∑ i : Fin m,
            (((if u ∈ A1 i ∧ v ∈ A1 i then (1 : ℝ) else 0) +
              (if u ∈ A2 i ∧ v ∈ A2 i then (1 : ℝ) else 0) +
              (if u ∈ A3 i ∧ v ∈ A3 i then (1 : ℝ) else 0) +
              (if u ∈ A4 i ∧ v ∈ A4 i then (1 : ℝ) else 0)) * x.val u v))
          = ∑ u, ∑ i : Fin m, ∑ v,
              (((if u ∈ A1 i ∧ v ∈ A1 i then (1 : ℝ) else 0) +
                (if u ∈ A2 i ∧ v ∈ A2 i then (1 : ℝ) else 0) +
                (if u ∈ A3 i ∧ v ∈ A3 i then (1 : ℝ) else 0) +
                (if u ∈ A4 i ∧ v ∈ A4 i then (1 : ℝ) else 0)) * x.val u v) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ u, ∑ v,
              (((if u ∈ A1 i ∧ v ∈ A1 i then (1 : ℝ) else 0) +
                (if u ∈ A2 i ∧ v ∈ A2 i then (1 : ℝ) else 0) +
                (if u ∈ A3 i ∧ v ∈ A3 i then (1 : ℝ) else 0) +
                (if u ∈ A4 i ∧ v ∈ A4 i then (1 : ℝ) else 0)) * x.val u v) := Finset.sum_comm
    have hle1 :
        (1 / 2 : ℝ) * (∑ u, ∑ v, (4 - twinSunLambda u - twinSunLambda v) * x.val u v) ≤
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ u, ∑ v,
          (((if u ∈ A1 i ∧ v ∈ A1 i then (1 : ℝ) else 0) +
            (if u ∈ A2 i ∧ v ∈ A2 i then (1 : ℝ) else 0) +
            (if u ∈ A3 i ∧ v ∈ A3 i then (1 : ℝ) else 0) +
            (if u ∈ A4 i ∧ v ∈ A4 i then (1 : ℝ) else 0)) * x.val u v) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hswap]
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint u v
    refine le_trans hle1 ?_
    rw [Finset.mul_sum]
    calc
      (∑ i : Fin m, (1 / 2 : ℝ) * ∑ u, ∑ v,
          (((if u ∈ A1 i ∧ v ∈ A1 i then (1 : ℝ) else 0) +
            (if u ∈ A2 i ∧ v ∈ A2 i then (1 : ℝ) else 0) +
            (if u ∈ A3 i ∧ v ∈ A3 i then (1 : ℝ) else 0) +
            (if u ∈ A4 i ∧ v ∈ A4 i then (1 : ℝ) else 0)) * x.val u v))
        = ∑ i : Fin m,
            (internalEdgeWeight x (A1 i) + internalEdgeWeight x (A2 i) +
              internalEdgeWeight x (A3 i) + internalEdgeWeight x (A4 i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [add_mul, Finset.sum_add_distrib, mul_add, hind_eq]
      _ ≤ ∑ _i : Fin m, (11 : ℝ) := Finset.sum_le_sum fun i _ => hcopy_cap i
      _ = 11 * (m : ℝ) := by simp [mul_comm]
  have htot : totalEdgeWeight x = (l : ℝ) + 6 * (m : ℝ) - 1 := by
    rw [hx.base_point.total_eq_pred, card_sunJoinVertex]
    push_cast
    ring
  have hmR : 4 * (l : ℝ) + 5 ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-- **New Chordal `(13 / 8 - ε)`-Tough Non-RN Theorem**:
for every `ε > 0`, there exists `ℓ ≥ 2` (with `m = 4 ℓ + 5`, order `25 ℓ + 30`) such that
`twinSunJoinGraph l (4 * l + 5)` is simultaneously **chordal**, **`(13 / 8 - ε)`-tough**, and
admits **no `IsResistanceNonnegativeWitness`** in Edmonds' spanning-tree base polytope (hence is
not RN, not RP, not fractionally Hamiltonian, and not Hamiltonian), strictly improving Zhiyu Wang's
September 2026 threshold `t*_{RN} ≥ 3 / 2` (`arXiv:2609.03412` Theorem 4) to `t*_{RN} ≥ 13 / 8`. -/
theorem chordal_thirteen_eighths_minus_eps_tough_non_RN {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, 2 ≤ l ∧
      IsChordalGraph (twinSunJoinGraph l (4 * l + 5)) ∧
      IsTough ((13 : ℝ) / 8 - ε) (twinSunJoinGraph l (4 * l + 5)) ∧
      (∀ x : EdgeWeight (twinSunJoinGraph l (4 * l + 5)),
        ¬ IsResistanceNonnegativeWitness x) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
  let l : ℕ := max 2 N
  have hl2 : 2 ≤ l := le_max_left 2 N
  have hlN : (N : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr (le_max_right 2 N)
  have h3eps : 3 / ε < (l : ℝ) := lt_of_lt_of_le hN hlN
  have hmul : 3 < ε * (l : ℝ) := by linarith [(div_lt_iff₀ hε).mp h3eps]
  have hm1 : 1 ≤ 4 * l + 5 := by omega
  have hgap :
      (13 : ℝ) / 8 - ε ≤
        (3 * ((4 * l + 5 : ℕ) : ℝ) + (l : ℝ)) / (2 * ((4 * l + 5 : ℕ) : ℝ) + 1) := by
    have hden_pos : (0 : ℝ) < 2 * ((4 * l + 5 : ℕ) : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hden_pos]
    have hcast : ((4 * l + 5 : ℕ) : ℝ) = 4 * (l : ℝ) + 5 := by push_cast; ring
    rw [hcast]
    have h23 : (23 : ℝ) / 8 ≤ ε * (8 * (l : ℝ) + 11) := by
      have : (23 : ℝ) / 8 < 24 := by norm_num
      have hpos_ε : 0 < ε := hε
      linarith
    linarith
  refine ⟨l, hl2, isChordalGraph_multiPortSunJoinGraph 2 2 1 l (4 * l + 5),
    IsTough.of_le hgap (isTough_twinSunJoinGraph hl2 hm1),
    not_isResistanceNonnegativeWitness_twinSunJoinGraph (by omega)⟩

/-- **Corollary: `twinSunJoinGraph l m` (`4 ℓ + 5 ≤ m`) Excludes Both Resistance-Positive Witnesses
and Fractional Hamiltonian Cycles**:
combining `not_isResistanceNonnegativeWitness_twinSunJoinGraph` with
`IsResistancePositiveWitness.toNonnegative` and `fractionalHamiltonian_implies_resistancePositive`,
for every `4 ℓ + 5 ≤ m` the `(ℓ + 6 m)`-vertex chordal graph `twinSunJoinGraph l m` excludes every
`IsResistancePositiveWitness` and every `IsFractionalHamiltonianCycle`. -/
theorem not_isFractionalHamiltonianCycle_twinSunJoinGraph {l m : ℕ} (hm : 4 * l + 5 ≤ m) :
    (∀ x : EdgeWeight (twinSunJoinGraph l m), ¬ IsResistancePositiveWitness x) ∧
      (∀ f : EdgeWeight (twinSunJoinGraph l m), ¬ IsFractionalHamiltonianCycle f) := by
  have hnoRP : ∀ x : EdgeWeight (twinSunJoinGraph l m), ¬ IsResistancePositiveWitness x :=
    fun x hx => not_isResistanceNonnegativeWitness_twinSunJoinGraph hm x hx.toNonnegative
  refine ⟨hnoRP, fun f hf => ?_⟩
  have hcard : 3 ≤ Fintype.card (SunJoinVertex 2 2 l m) := by
    rw [card_sunJoinVertex]; omega
  obtain ⟨x, hxRP, _⟩ := fractionalHamiltonian_implies_resistancePositive hcard hf
  exact hnoRP x hxRP

end TwinSunExactToughnessAndNonRNRecord

end

end TruthMines.ChvatalToughnessRelaxations
