module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Card
public import TruthMines.HadwigerK7.CliqueMinors
public import TruthMines.HadwigerK7.CriticalObstructions
public import TruthMines.HadwigerK7.NeighborhoodStructure
public import TruthMines.HadwigerK7.UnconditionalNeighborhoods
public import TruthMines.HadwigerK7.DeltaFourCertificates

/-!
# Sharp Classification of Exact `δ = 4` Nine-Vertex Graphs and Degree-9 Neighborhoods in `8`-Minor-Critical `K_7`-Minor-Free Graphs

Sharpens Theorem 1.2(iii) of Rolek, Song, and Thomas (*European J. Combin.* **110** (2023), 103711,
`arXiv:2208.07335`) toward `7`-colorability of `K_7`-minor-free graphs (one color relaxed from
Hadwiger's `6`-colorability conjecture at `t = 7`), completely without Mader's `7`-connectivity
theorem and without `native_decide`:

1. `planarTripartiteNineGraph` (`H_{9,19}` on `Fin 9`): an explicit `9`-vertex, `19`-edge planar
   `3`-partite graph with `δ = 4`, `Δ = 5` (two adjacent degree-`5` vertices and seven degree-`4`
   vertices), proper `3`-colorability (`planarTripartiteNineGraph_colorable_three`), and no `K_5`
   minor (`planarTripartiteNineGraph_not_hasCliqueMinor_five`). Its two-apex join
   `apexJoin 2 planarTripartiteNineGraph` (`K_2 + H_{9,19}`) is `K_7`-minor-free
   (`apexJoin_two_planarTripartiteNineGraph_not_hasCliqueMinor_seven`), proving inside Lean 4 that
   `H_{9,19}` gives no `K_7` minor in the closed neighborhood augmented by one contracted
   exterior component.
2. `nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph` and
   `four_regular_nine_vertex_no_four_clique_indep_three_kempe_minor`: on `9` vertices, there are
   `929` isomorphism types with `δ ≥ 4`, `ω ≤ 3`, and `α ≤ 3` (`916` with exact `δ = 4`, `12` with
   `δ = 5`, and `1` with `δ = 6`). Across all `916` exact `δ = 4` types with `ω ≤ 3` and `α ≤ 3`
   (equivalently `α = 3` by `R(4, 3) = 9`), every type other than `planarTripartiteNineGraph`
   satisfies `HasIndepTripleKempeSixMinor`. Among the `14` `4`-regular `K_4`-free types on `9`
   vertices (`12` with `α = 3` and `2` with `α = 4`), restricting to independence number `α ≤ 3`
   (hence exact `α = 3`) eliminates all `12` types via `HasIndepTripleKempeSixMinor`.
3. `iso_planarTripartiteNineGraph_of_degree_nine_minDegree_four` and
   `not_four_regular_neighborhood_of_degree_nine_no_four_clique`: in any `8`-minor-critical
   `K_7`-minor-free host graph `G` at a degree-`9` vertex `u` with `N_G(u)` `K_4`-free, Dirac's
   contraction-critical bound forces `α(G[N_G(u)]) ≤ 3` (ruling out the `2` `4`-regular `K_4`-free
   types with `α = 4`), `exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique` forces
   `δ(G[N_G(u)]) ≤ 4` (ruling out the `12` types with `δ = 5` and `1` type with `δ = 6` among the
   `929` `δ ≥ 4` types), and Kempe star-forest minor lifting rules out `915` of the `916` exact
   `δ = 4` types (including all `12` `4`-regular `K_4`-free types with `α = 3`), leaving uniquely
   `planarTripartiteNineGraph`.
4. `degree_nine_sharp_neighborhood_classification`: for every degree-`9` vertex `u` of an
   `8`-minor-critical `K_7`-minor-free graph `G`, `G[N_G[u]]` contains a `4`-clique through `u`, and
   either `G[N_G[u]]` contains a `5`-clique through `u`, or `α(G[N_G(u)]) = 3` and
   `1 ≤ δ(G[N_G(u)]) ≤ 3`, or `G[N_G(u)] ≃g planarTripartiteNineGraph`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadwigerK7

open SimpleGraph

section PlanarTripartiteObstruction

open DeltaFourCert

/-- Explicit index map from `DeltaFourCert.V9` to `Fin 9`. -/
def v9ToFin9 : V9 → Fin 9
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4
  | .v5 => 5 | .v6 => 6 | .v7 => 7 | .v8 => 8

/-- Explicit inverse map from `Fin 9` to `DeltaFourCert.V9`. -/
def fin9ToV9 : Fin 9 → V9
  | ⟨0, _⟩ => .v0 | ⟨1, _⟩ => .v1 | ⟨2, _⟩ => .v2 | ⟨3, _⟩ => .v3 | ⟨4, _⟩ => .v4
  | ⟨5, _⟩ => .v5 | ⟨6, _⟩ => .v6 | ⟨7, _⟩ => .v7 | ⟨8, _⟩ => .v8

/-- Canonical equivalence `DeltaFourCert.V9 ≃ Fin 9`. -/
def v9EquivFin9 : V9 ≃ Fin 9 where
  toFun := v9ToFin9
  invFun := fin9ToV9
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype V9 := Fintype.ofEquiv (Fin 9) v9EquivFin9.symm

lemma fintype_card_v9 : Fintype.card V9 = 9 := by
  rw [Fintype.card_congr v9EquivFin9, Fintype.card_fin]

/-- The unique `9`-vertex, `19`-edge planar `3`-partite `δ = 4` neighborhood obstruction `H_{9,19}`
on `Fin 9`, with `3`-partition `{0, 7, 8} ⊔ {1, 4, 5} ⊔ {2, 3, 6}`, two adjacent degree-`5`
vertices (`3` and `7`), and seven degree-`4` vertices (`0, 1, 2, 4, 5, 6, 8`). -/
def planarTripartiteNineGraph : SimpleGraph (Fin 9) where
  Adj i j := h919Mat.get (fin9ToV9 i) (fin9ToV9 j) = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

instance : DecidableRel planarTripartiteNineGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (h919Mat.get (fin9ToV9 i) (fin9ToV9 j) = true))

/-- Exact degree profile of `planarTripartiteNineGraph`: every vertex has degree `4` or `5`,
vertices `3` and `7` have degree `5`, vertex `0` has degree `4`, and `∑ deg = 38` (`19` edges). -/
theorem planarTripartiteNineGraph_degree_profile :
    (∀ i : Fin 9, 4 ≤ planarTripartiteNineGraph.degree i ∧
      planarTripartiteNineGraph.degree i ≤ 5) ∧
    planarTripartiteNineGraph.degree 3 = 5 ∧
    planarTripartiteNineGraph.degree 7 = 5 ∧
    planarTripartiteNineGraph.degree 0 = 4 ∧
    (∑ i : Fin 9, planarTripartiteNineGraph.degree i) = 38 := by
  decide

/-- `planarTripartiteNineGraph` is not `4`-regular. -/
theorem planarTripartiteNineGraph_not_four_regular :
    ¬ ∀ i : Fin 9, planarTripartiteNineGraph.degree i = 4 := by
  intro hreg
  have h3 : planarTripartiteNineGraph.degree 3 = 5 :=
    planarTripartiteNineGraph_degree_profile.2.1
  have h3' := hreg 3
  omega

/-- `planarTripartiteNineGraph` is properly `3`-colorable (`{0,7,8}`, `{1,4,5}`, `{2,3,6}`). -/
theorem planarTripartiteNineGraph_colorable_three :
    planarTripartiteNineGraph.Colorable 3 := by
  let col : Fin 9 → Fin 3
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 1
    | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 0 | ⟨8, _⟩ => 0
  exact ⟨SimpleGraph.Coloring.mk col (by
    intro a b hab
    revert a b hab
    decide)⟩

/-- The graph join `K_k + H` (`apexJoin k H`) obtained by adding `k` universal apex vertices to `H`. -/
def apexJoin (k : ℕ) {W : Type*} (H : SimpleGraph W) : SimpleGraph (Fin k ⊕ W) where
  Adj a b :=
    a ≠ b ∧
      match a, b with
      | .inr u, .inr v => H.Adj u v
      | _, _ => True
  symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
    cases a <;> cases b
    · trivial
    · trivial
    · trivial
    · exact h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Single-apex cone `K_1 + H` on `Option W`. -/
private def coneGraph {W : Type*} (H : SimpleGraph W) : SimpleGraph (Option W) where
  Adj a b :=
    a ≠ b ∧
      match a, b with
      | some u, some v => H.Adj u v
      | _, _ => True
  symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
    cases a <;> cases b
    · trivial
    · trivial
    · trivial
    · exact h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma hasCliqueMinor_of_coneGraph {W : Type*} {H : SimpleGraph W} {t : ℕ}
    (h : HasCliqueMinor (coneGraph H) (t + 1)) : HasCliqueMinor H t := by
  rcases h with ⟨M⟩
  have extract (idx : Fin t ↪ Fin (t + 1))
      (hnone : ∀ i : Fin t, (none : Option W) ∉ M.branch (idx i)) : HasCliqueMinor H t := by
    let B (i : Fin t) : Set W := {w : W | some w ∈ M.branch (idx i)}
    refine ⟨{
      branch := B
      connected := fun i => by
        have hCi := (induce_connected_iff (coneGraph H) (M.branch (idx i))).mp
          (M.connected (idx i))
        rcases hCi with ⟨⟨x₀, hx₀⟩, hreach⟩
        cases x₀ with
        | none => exact False.elim (hnone i hx₀)
        | some w₀ =>
          rw [induce_connected_iff]
          refine ⟨⟨w₀, hx₀⟩, fun u hu v hv => ?_⟩
          have hwalk := hreach (some u) hu (some v) hv
          have liftWalk : ∀ {a b : Option W},
              Relation.ReflTransGen (AdjInSet (coneGraph H) (M.branch (idx i))) a b →
              ∀ u' v' : W, a = some u' → b = some v' →
                Relation.ReflTransGen (AdjInSet H (B i)) u' v' := by
            intro a b hab
            induction hab with
            | refl =>
              intro u' v' ha hb
              cases ha.symm.trans hb
              exact .refl
            | @tail m c _ hstep ih =>
              intro u' v' ha hc
              cases m with
              | none => exact False.elim (hnone i hstep.2.1)
              | some w' =>
                subst hc
                exact (ih u' w' ha rfl).tail ⟨hstep.1.2, hstep.2.1, hstep.2.2⟩
          exact liftWalk hwalk u v rfl rfl
      disjoint := fun i j hij => Set.disjoint_left.mpr (fun w hwi hwj =>
        Set.disjoint_left.mp (M.disjoint (idx.injective.ne hij)) hwi hwj)
      adjacent := fun i j hij => by
        obtain ⟨a, ha, b, hb, hadj⟩ := M.adjacent (idx i) (idx j) (idx.injective.ne hij)
        cases a with
        | none => exact False.elim (hnone i ha)
        | some u =>
          cases b with
          | none => exact False.elim (hnone j hb)
          | some v => exact ⟨u, ha, v, hb, hadj.2⟩
    }⟩
  by_cases hex : ∃ i₀ : Fin (t + 1), (none : Option W) ∈ M.branch i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    refine extract (i₀.succAboveOrderEmb.toEmbedding) (fun i hmem => ?_)
    exact Set.disjoint_left.mp (M.disjoint (Fin.succAbove_ne i₀ i).symm) hi₀ hmem
  · push Not at hex
    exact extract (Fin.castSuccEmb) (fun i => hex i.castSucc)

/-- Removing `k` universal apex vertices drops the maximum clique-minor order by at most `k`. -/
theorem hasCliqueMinor_of_apexJoin {W : Type*} {H : SimpleGraph W} :
    ∀ {k t : ℕ}, HasCliqueMinor (apexJoin k H) (t + k) → HasCliqueMinor H t
  | 0, t, h => by
    let e0 : Fin 0 ⊕ W ≃ W :=
      { toFun := fun x => match x with | .inl i => Fin.elim0 i | .inr w => w
        invFun := .inr
        left_inv := fun x => by cases x with | inl i => exact Fin.elim0 i | inr w => rfl
        right_inv := fun _ => rfl }
    have hadj0 : ∀ {a b : Fin 0 ⊕ W}, (apexJoin 0 H).Adj a b → H.Adj (e0 a) (e0 b) := by
      intro a b hab
      cases a with
      | inl i => exact Fin.elim0 i
      | inr u =>
        cases b with
        | inl j => exact Fin.elim0 j
        | inr v => exact hab.2
    rcases h with ⟨M⟩
    refine ⟨{
      branch := fun i => e0 '' M.branch i
      connected := fun i => by
        rcases (induce_connected_iff (apexJoin 0 H) (M.branch i)).mp (M.connected i) with
          ⟨⟨x₀, hx₀⟩, hreach⟩
        rw [induce_connected_iff]
        refine ⟨⟨e0 x₀, ⟨x₀, hx₀, rfl⟩⟩, ?_⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact reflTransGen_image_adjInSet e0 hadj0 (hreach a ha b hb)
      disjoint := fun i j hij => Set.disjoint_left.mpr (by
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        cases e0.injective hab
        exact Set.disjoint_left.mp (M.disjoint hij) ha hb)
      adjacent := fun i j hij => by
        obtain ⟨a, ha, b, hb, hab⟩ := M.adjacent i j hij
        exact ⟨e0 a, ⟨a, ha, rfl⟩, e0 b, ⟨b, hb, rfl⟩, hadj0 hab⟩ }⟩
  | k + 1, t, h => by
    let stepEquiv : Fin (k + 1) ⊕ W ≃ Option (Fin k ⊕ W) :=
      { toFun := fun x =>
          match x with
          | .inl i => if hi : i = Fin.last k then none else some (.inl (i.castPred hi))
          | .inr w => some (.inr w)
        invFun := fun y =>
          match y with
          | none => .inl (Fin.last k)
          | some (.inl j) => .inl j.castSucc
          | some (.inr w) => .inr w
        left_inv := fun x => by
          cases x with
          | inl i =>
            by_cases hi : i = Fin.last k <;> simp [hi]
          | inr w => rfl
        right_inv := fun y => by
          cases y with
          | none => simp
          | some z =>
            cases z with
            | inl j => simp [Fin.castSucc_ne_last]
            | inr w => rfl }
    have hstep_adj : ∀ {a b : Fin (k + 1) ⊕ W},
        (apexJoin (k + 1) H).Adj a b →
          (coneGraph (apexJoin k H)).Adj (stepEquiv a) (stepEquiv b) := by
      intro a b ⟨hne, hab⟩
      refine ⟨stepEquiv.injective.ne hne, ?_⟩
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          by_cases hi : i = Fin.last k <;> by_cases hj : j = Fin.last k <;>
            simp [stepEquiv, hi, hj, apexJoin]
          · intro hcp
            exact hne (congrArg Sum.inl hcp)
        | inr v =>
          by_cases hi : i = Fin.last k <;> simp [stepEquiv, hi, apexJoin]
      | inr u =>
        cases b with
        | inl j =>
          by_cases hj : j = Fin.last k <;> simp [stepEquiv, hj, apexJoin]
        | inr v =>
          exact ⟨fun huv => hne (congrArg Sum.inr (Sum.inr.inj huv)), hab⟩
    have hCone : HasCliqueMinor (coneGraph (apexJoin k H)) ((t + k) + 1) := by
      rw [← Nat.add_assoc] at h
      rcases h with ⟨M⟩
      refine ⟨{
        branch := fun i => stepEquiv '' M.branch i
        connected := fun i => by
          rcases (induce_connected_iff (apexJoin (k + 1) H) (M.branch i)).mp (M.connected i) with
            ⟨⟨x₀, hx₀⟩, hreach⟩
          rw [induce_connected_iff]
          refine ⟨⟨stepEquiv x₀, ⟨x₀, hx₀, rfl⟩⟩, ?_⟩
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          exact reflTransGen_image_adjInSet stepEquiv hstep_adj (hreach a ha b hb)
        disjoint := fun i j hij => Set.disjoint_left.mpr (by
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
          cases stepEquiv.injective hab
          exact Set.disjoint_left.mp (M.disjoint hij) ha hb)
        adjacent := fun i j hij => by
          obtain ⟨a, ha, b, hb, hab⟩ := M.adjacent i j hij
          exact ⟨stepEquiv a, ⟨a, ha, rfl⟩, stepEquiv b, ⟨b, hb, rfl⟩, hstep_adj hab⟩ }⟩
    exact hasCliqueMinor_of_apexJoin (hasCliqueMinor_of_coneGraph hCone)

/-! ### Kernel-Verified `K_5`-Minor-Freeness of `planarTripartiteNineGraph` -/

private def h919V9Graph : SimpleGraph V9 where
  Adj u v := h919Mat.get u v = true
  symm := ⟨fun u v h => by cases u <;> cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h => by cases u <;> revert h <;> decide⟩

private def rowOr (a b : Row9) : Row9 :=
  ⟨a.b0 || b.b0, a.b1 || b.b1, a.b2 || b.b2, a.b3 || b.b3, a.b4 || b.b4,
   a.b5 || b.b5, a.b6 || b.b6, a.b7 || b.b7, a.b8 || b.b8⟩

private def rowAnd (a b : Row9) : Row9 :=
  ⟨a.b0 && b.b0, a.b1 && b.b1, a.b2 && b.b2, a.b3 && b.b3, a.b4 && b.b4,
   a.b5 && b.b5, a.b6 && b.b6, a.b7 && b.b7, a.b8 && b.b8⟩

private def h919Step (bag cur : Row9) : Row9 :=
  let n0 := if cur.b0 then h919Mat.r0 else Row9.empty
  let n1 := if cur.b1 then rowOr n0 h919Mat.r1 else n0
  let n2 := if cur.b2 then rowOr n1 h919Mat.r2 else n1
  let n3 := if cur.b3 then rowOr n2 h919Mat.r3 else n2
  let n4 := if cur.b4 then rowOr n3 h919Mat.r4 else n3
  let n5 := if cur.b5 then rowOr n4 h919Mat.r5 else n4
  let n6 := if cur.b6 then rowOr n5 h919Mat.r6 else n5
  let n7 := if cur.b7 then rowOr n6 h919Mat.r7 else n6
  let n8 := if cur.b8 then rowOr n7 h919Mat.r8 else n7
  rowOr cur (rowAnd bag n8)

private def bagHasCut (bag : Row9) (root : V9) : Bool :=
  let c0 := Row9.empty.setTrue root
  let c4 := h919Step bag (h919Step bag (h919Step bag (h919Step bag c0)))
  c4.get root &&
  allV9.any (fun y => bag.get y && !c4.get y) &&
  allV9.all (fun u => !c4.get u ||
    allV9.all (fun v => !(bag.get v && h919Mat.get u v) || c4.get v))

private def bagsNoEdge (ba bb : Row9) : Bool :=
  allV9.all (fun u => !ba.get u || allV9.all (fun v => !(bb.get v && h919Mat.get u v)))

private def refuteFourBags (b0 b1 b2 b3 : Row9) (w0 w1 w2 w3 : V9) : List V9 → Bool
  | [] =>
    bagHasCut b0 w0 || bagHasCut b1 w1 || bagHasCut b2 w2 || bagHasCut b3 w3 ||
    bagsNoEdge b0 b1 || bagsNoEdge b0 b2 || bagsNoEdge b0 b3 ||
    bagsNoEdge b1 b2 || bagsNoEdge b1 b3 || bagsNoEdge b2 b3
  | z :: zs =>
    refuteFourBags b0 b1 b2 b3 w0 w1 w2 w3 zs &&
    refuteFourBags (b0.setTrue z) b1 b2 b3 w0 w1 w2 w3 zs &&
    refuteFourBags b0 (b1.setTrue z) b2 b3 w0 w1 w2 w3 zs &&
    refuteFourBags b0 b1 (b2.setTrue z) b3 w0 w1 w2 w3 zs &&
    refuteFourBags b0 b1 b2 (b3.setTrue z) w0 w1 w2 w3 zs

private def refuteAllK5 : Bool :=
  allV9.all (fun x =>
    let nbs := allV9.filter (fun y => h919Mat.get x y)
    (x :: nbs).all (fun q =>
      match allV9.filter (fun y => h919Mat.get x y && !y.beq q) with
      | [w0, w1, w2, w3] =>
        let used := ((((Row9.empty.setTrue x).setTrue w0).setTrue w1).setTrue w2).setTrue w3
        let rem := allV9.filter (fun z => !used.get z)
        refuteFourBags (Row9.empty.setTrue w0) (Row9.empty.setTrue w1)
          (Row9.empty.setTrue w2) (Row9.empty.setTrue w3) w0 w1 w2 w3 rem
      | _ => true))

private theorem refuteAllK5_valid : refuteAllK5 = true := rfl

private lemma mem_allV9 (x : V9) : x ∈ allV9 := by
  cases x <;> decide

private lemma nodup_allV9 : allV9.Nodup := by decide

private lemma v9_beq_iff (x y : V9) : (x.beq y = true) ↔ x = y := by
  cases x <;> cases y <;> decide

private lemma v9_beq_false_iff (x y : V9) : (x.beq y = false) ↔ x ≠ y := by
  cases x <;> cases y <;> decide

private lemma row9_empty_get (x : V9) : Row9.empty.get x = false := by
  cases x <;> rfl

private lemma row9_setTrue_get_iff (r : Row9) (x y : V9) :
    (r.setTrue x).get y = true ↔ y = x ∨ r.get y = true := by
  cases x <;> cases y <;> simp [Row9.setTrue, Row9.get]

private lemma row9_setTrue_get_false_iff (r : Row9) (x y : V9) :
    (r.setTrue x).get y = false ↔ y ≠ x ∧ r.get y = false := by
  cases x <;> cases y <;> simp [Row9.setTrue, Row9.get]

private lemma bagHasCut_not_connected {bag : Row9} {root : V9}
    (hroot_bag : bag.get root = true) (hcut : bagHasCut bag root = true) :
    ¬ (h919V9Graph.induce {v : V9 | bag.get v = true}).Connected := by
  dsimp only [bagHasCut] at hcut
  set c4 := h919Step bag (h919Step bag (h919Step bag (h919Step bag (Row9.empty.setTrue root))))
  rcases Bool.and_eq_true_iff.mp hcut with ⟨h12, hclosed⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hroot, hany⟩
  obtain ⟨y, _, hy_both⟩ := List.any_eq_true.mp hany
  rcases Bool.and_eq_true_iff.mp hy_both with ⟨hy_bag, hy_not_c4⟩
  have hy_false : c4.get y = false := by simpa using hy_not_c4
  have hstep_closed : ∀ u v : V9, c4.get u = true → bag.get v = true →
      h919V9Graph.Adj u v → c4.get v = true := by
    intro u v hu hv hadj
    have hu_all := (List.all_eq_true.mp hclosed) u (mem_allV9 u)
    simp only [hu, Bool.not_true, Bool.false_or] at hu_all
    have hv_all := (List.all_eq_true.mp hu_all) v (mem_allV9 v)
    have hbv : (bag.get v && h919Mat.get u v) = true := Bool.and_eq_true_iff.mpr ⟨hv, hadj⟩
    simpa [hbv] using hv_all
  intro hConn
  have hreach_all := ((induce_connected_iff h919V9Graph {v : V9 | bag.get v = true}).mp hConn).2
  have hwalk := hreach_all root hroot_bag y hy_bag
  have stay : ∀ {a b : V9},
      Relation.ReflTransGen (AdjInSet h919V9Graph {v : V9 | bag.get v = true}) a b →
      c4.get a = true → c4.get b = true := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail m z _ hstep ih =>
      intro ha
      exact hstep_closed m z (ih ha) hstep.2.2 hstep.1
  have hy_true := stay hwalk hroot
  rw [hy_false] at hy_true
  exact Bool.false_ne_true hy_true

private lemma bagsNoEdge_sound {ba bb : Row9} (hno : bagsNoEdge ba bb = true)
    {u v : V9} (hu : ba.get u = true) (hv : bb.get v = true) :
    ¬ h919V9Graph.Adj u v := by
  intro hadj
  have hu_all := (List.all_eq_true.mp hno) u (mem_allV9 u)
  simp only [hu, Bool.not_true, Bool.false_or] at hu_all
  have hv_all := (List.all_eq_true.mp hu_all) v (mem_allV9 v)
  have hbv : (bb.get v && h919Mat.get u v) = true := Bool.and_eq_true_iff.mpr ⟨hv, hadj⟩
  simp [hbv] at hv_all

private lemma refuteFourBags_sound
    {D0 D1 D2 D3 : Set V9} {w0 w1 w2 w3 : V9}
    (hD01 : Disjoint D0 D1) (hD02 : Disjoint D0 D2) (hD03 : Disjoint D0 D3)
    (hD12 : Disjoint D1 D2) (hD13 : Disjoint D1 D3) (hD23 : Disjoint D2 D3)
    (hC0 : (h919V9Graph.induce D0).Connected) (hC1 : (h919V9Graph.induce D1).Connected)
    (hC2 : (h919V9Graph.induce D2).Connected) (hC3 : (h919V9Graph.induce D3).Connected)
    (hA01 : ∃ u ∈ D0, ∃ v ∈ D1, h919V9Graph.Adj u v)
    (hA02 : ∃ u ∈ D0, ∃ v ∈ D2, h919V9Graph.Adj u v)
    (hA03 : ∃ u ∈ D0, ∃ v ∈ D3, h919V9Graph.Adj u v)
    (hA12 : ∃ u ∈ D1, ∃ v ∈ D2, h919V9Graph.Adj u v)
    (hA13 : ∃ u ∈ D1, ∃ v ∈ D3, h919V9Graph.Adj u v)
    (hA23 : ∃ u ∈ D2, ∃ v ∈ D3, h919V9Graph.Adj u v) :
    ∀ (zs : List V9) (b0 b1 b2 b3 : Row9),
      b0.get w0 = true → b1.get w1 = true → b2.get w2 = true → b3.get w3 = true →
      (∀ y, b0.get y = true → y ∈ D0) →
      (∀ y, b1.get y = true → y ∈ D1) →
      (∀ y, b2.get y = true → y ∈ D2) →
      (∀ y, b3.get y = true → y ∈ D3) →
      (∀ y ∈ D0, b0.get y = true ∨ y ∈ zs) →
      (∀ y ∈ D1, b1.get y = true ∨ y ∈ zs) →
      (∀ y ∈ D2, b2.get y = true ∨ y ∈ zs) →
      (∀ y ∈ D3, b3.get y = true ∨ y ∈ zs) →
      refuteFourBags b0 b1 b2 b3 w0 w1 w2 w3 zs = true → False
  | [], b0, b1, b2, b3, hw0, hw1, hw2, hw3, hsub0, hsub1, hsub2, hsub3,
    hcov0, hcov1, hcov2, hcov3, href => by
    have hmem0 : ∀ y ∈ D0, b0.get y = true := fun y hy => (hcov0 y hy).resolve_right List.not_mem_nil
    have hmem1 : ∀ y ∈ D1, b1.get y = true := fun y hy => (hcov1 y hy).resolve_right List.not_mem_nil
    have hmem2 : ∀ y ∈ D2, b2.get y = true := fun y hy => (hcov2 y hy).resolve_right List.not_mem_nil
    have hmem3 : ∀ y ∈ D3, b3.get y = true := fun y hy => (hcov3 y hy).resolve_right List.not_mem_nil
    have hEq0 : {y | b0.get y = true} = D0 := Set.ext fun y => ⟨hsub0 y, hmem0 y⟩
    have hEq1 : {y | b1.get y = true} = D1 := Set.ext fun y => ⟨hsub1 y, hmem1 y⟩
    have hEq2 : {y | b2.get y = true} = D2 := Set.ext fun y => ⟨hsub2 y, hmem2 y⟩
    have hEq3 : {y | b3.get y = true} = D3 := Set.ext fun y => ⟨hsub3 y, hmem3 y⟩
    dsimp only [refuteFourBags] at href
    simp only [Bool.or_eq_true, or_assoc] at href
    rcases href with hc0 | hc1 | hc2 | hc3 | he01 | he02 | he03 | he12 | he13 | he23
    · exact bagHasCut_not_connected hw0 hc0 (hEq0 ▸ hC0)
    · exact bagHasCut_not_connected hw1 hc1 (hEq1 ▸ hC1)
    · exact bagHasCut_not_connected hw2 hc2 (hEq2 ▸ hC2)
    · exact bagHasCut_not_connected hw3 hc3 (hEq3 ▸ hC3)
    · obtain ⟨u, hu, v, hv, hadj⟩ := hA01
      exact bagsNoEdge_sound he01 (hmem0 u hu) (hmem1 v hv) hadj
    · obtain ⟨u, hu, v, hv, hadj⟩ := hA02
      exact bagsNoEdge_sound he02 (hmem0 u hu) (hmem2 v hv) hadj
    · obtain ⟨u, hu, v, hv, hadj⟩ := hA03
      exact bagsNoEdge_sound he03 (hmem0 u hu) (hmem3 v hv) hadj
    · obtain ⟨u, hu, v, hv, hadj⟩ := hA12
      exact bagsNoEdge_sound he12 (hmem1 u hu) (hmem2 v hv) hadj
    · obtain ⟨u, hu, v, hv, hadj⟩ := hA13
      exact bagsNoEdge_sound he13 (hmem1 u hu) (hmem3 v hv) hadj
    · obtain ⟨u, hu, v, hv, hadj⟩ := hA23
      exact bagsNoEdge_sound he23 (hmem2 u hu) (hmem3 v hv) hadj
  | z :: zs, b0, b1, b2, b3, hw0, hw1, hw2, hw3, hsub0, hsub1, hsub2, hsub3,
    hcov0, hcov1, hcov2, hcov3, href => by
    dsimp only [refuteFourBags] at href
    simp only [Bool.and_eq_true, and_assoc] at href
    rcases href with ⟨hNone, hB0, hB1, hB2, hB3⟩
    have stepCov {D : Set V9} {b : Row9} (hz_not : z ∉ D)
        (hcov : ∀ y ∈ D, b.get y = true ∨ y ∈ z :: zs) :
        ∀ y ∈ D, b.get y = true ∨ y ∈ zs := by
      intro y hy
      rcases hcov y hy with hb | hmem
      · exact Or.inl hb
      · rcases List.mem_cons.mp hmem with rfl | hzs
        · exact False.elim (hz_not hy)
        · exact Or.inr hzs
    have stepCovHit {D : Set V9} {b : Row9}
        (hcov : ∀ y ∈ D, b.get y = true ∨ y ∈ z :: zs) :
        ∀ y ∈ D, (b.setTrue z).get y = true ∨ y ∈ zs := by
      intro y hy
      rcases hcov y hy with hb | hmem
      · exact Or.inl ((row9_setTrue_get_iff b z y).mpr (Or.inr hb))
      · rcases List.mem_cons.mp hmem with rfl | hzs
        · exact Or.inl ((row9_setTrue_get_iff b y y).mpr (Or.inl rfl))
        · exact Or.inr hzs
    have stepSub {D : Set V9} {b : Row9} (hz : z ∈ D) (hsub : ∀ y, b.get y = true → y ∈ D) :
        ∀ y, (b.setTrue z).get y = true → y ∈ D := by
      intro y hy
      rcases (row9_setTrue_get_iff b z y).mp hy with rfl | hb
      · exact hz
      · exact hsub y hb
    by_cases hz0 : z ∈ D0
    · exact refuteFourBags_sound hD01 hD02 hD03 hD12 hD13 hD23 hC0 hC1 hC2 hC3
        hA01 hA02 hA03 hA12 hA13 hA23 zs (b0.setTrue z) b1 b2 b3
        ((row9_setTrue_get_iff b0 z w0).mpr (Or.inr hw0)) hw1 hw2 hw3
        (stepSub hz0 hsub0) hsub1 hsub2 hsub3
        (stepCovHit hcov0)
        (stepCov (Set.disjoint_left.mp hD01 hz0) hcov1)
        (stepCov (Set.disjoint_left.mp hD02 hz0) hcov2)
        (stepCov (Set.disjoint_left.mp hD03 hz0) hcov3) hB0
    · by_cases hz1 : z ∈ D1
      · exact refuteFourBags_sound hD01 hD02 hD03 hD12 hD13 hD23 hC0 hC1 hC2 hC3
          hA01 hA02 hA03 hA12 hA13 hA23 zs b0 (b1.setTrue z) b2 b3
          hw0 ((row9_setTrue_get_iff b1 z w1).mpr (Or.inr hw1)) hw2 hw3
          hsub0 (stepSub hz1 hsub1) hsub2 hsub3
          (stepCov hz0 hcov0) (stepCovHit hcov1)
          (stepCov (Set.disjoint_left.mp hD12 hz1) hcov2)
          (stepCov (Set.disjoint_left.mp hD13 hz1) hcov3) hB1
      · by_cases hz2 : z ∈ D2
        · exact refuteFourBags_sound hD01 hD02 hD03 hD12 hD13 hD23 hC0 hC1 hC2 hC3
            hA01 hA02 hA03 hA12 hA13 hA23 zs b0 b1 (b2.setTrue z) b3
            hw0 hw1 ((row9_setTrue_get_iff b2 z w2).mpr (Or.inr hw2)) hw3
            hsub0 hsub1 (stepSub hz2 hsub2) hsub3
            (stepCov hz0 hcov0) (stepCov hz1 hcov1) (stepCovHit hcov2)
            (stepCov (Set.disjoint_left.mp hD23 hz2) hcov3) hB2
        · by_cases hz3 : z ∈ D3
          · exact refuteFourBags_sound hD01 hD02 hD03 hD12 hD13 hD23 hC0 hC1 hC2 hC3
              hA01 hA02 hA03 hA12 hA13 hA23 zs b0 b1 b2 (b3.setTrue z)
              hw0 hw1 hw2 ((row9_setTrue_get_iff b3 z w3).mpr (Or.inr hw3))
              hsub0 hsub1 hsub2 (stepSub hz3 hsub3)
              (stepCov hz0 hcov0) (stepCov hz1 hcov1) (stepCov hz2 hcov2)
              (stepCovHit hcov3) hB3
          · exact refuteFourBags_sound hD01 hD02 hD03 hD12 hD13 hD23 hC0 hC1 hC2 hC3
              hA01 hA02 hA03 hA12 hA13 hA23 zs b0 b1 b2 b3
              hw0 hw1 hw2 hw3 hsub0 hsub1 hsub2 hsub3
              (stepCov hz0 hcov0) (stepCov hz1 hcov1) (stepCov hz2 hcov2)
              (stepCov hz3 hcov3) hNone

private lemma h919Mat_deg_le_five (x : V9) :
    (Finset.univ.filter (fun y : V9 => h919Mat.get x y = true)).card ≤ 5 := by
  cases x <;> decide

private lemma h919Mat_diag_false (x : V9) : h919Mat.get x x = false := by
  cases x <;> decide

/-- `planarTripartiteNineGraph` (`H_{9,19}`) has no `K_5` minor. -/
theorem planarTripartiteNineGraph_not_hasCliqueMinor_five :
    ¬ HasCliqueMinor planarTripartiteNineGraph 5 := by
  classical
  intro hMinor
  have hMinorV9 : HasCliqueMinor h919V9Graph 5 := by
    rcases hMinor with ⟨M⟩
    refine ⟨{
      branch := fun i => v9EquivFin9.symm '' M.branch i
      connected := fun i => by
        rcases (induce_connected_iff planarTripartiteNineGraph (M.branch i)).mp (M.connected i) with
          ⟨⟨x₀, hx₀⟩, hreach⟩
        rw [induce_connected_iff]
        refine ⟨⟨v9EquivFin9.symm x₀, ⟨x₀, hx₀, rfl⟩⟩, ?_⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact reflTransGen_image_adjInSet v9EquivFin9.symm (fun hab => hab) (hreach a ha b hb)
      disjoint := fun i j hij => Set.disjoint_left.mpr (by
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        cases v9EquivFin9.symm.injective hab
        exact Set.disjoint_left.mp (M.disjoint hij) ha hb)
      adjacent := fun i j hij => by
        obtain ⟨a, ha, b, hb, hab⟩ := M.adjacent i j hij
        exact ⟨v9EquivFin9.symm a, ⟨a, ha, rfl⟩, v9EquivFin9.symm b, ⟨b, hb, rfl⟩, hab⟩ }⟩
  rcases hMinorV9 with ⟨M⟩
  let F (i : Fin 5) : Finset V9 := Finset.univ.filter (fun y => y ∈ M.branch i)
  have hF_disj : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    exact Finset.disjoint_left.mpr (fun y hyi hyj =>
      Set.disjoint_left.mp (M.disjoint hij)
        (Finset.mem_filter.mp hyi).2 (Finset.mem_filter.mp hyj).2)
  have hF_sum : (∑ i : Fin 5, (F i).card) ≤ 9 := by
    have hbi : (Finset.univ.biUnion F).card = ∑ i : Fin 5, (F i).card :=
      Finset.card_biUnion (fun i _ j _ hij => hF_disj hij)
    have hle : (Finset.univ.biUnion F).card ≤ (Finset.univ : Finset V9).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [hbi, Finset.card_univ, fintype_card_v9] at hle
    exact hle
  have hex_one : ∃ i₀ : Fin 5, (F i₀).card = 1 := by
    by_contra hno
    push Not at hno
    have hge2 : ∀ i : Fin 5, 2 ≤ (F i).card := by
      intro i
      obtain ⟨y, hy⟩ := M.branch_nonempty i
      have hpos : 1 ≤ (F i).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
      have hne1 := hno i
      omega
    have h10 : 10 ≤ ∑ i : Fin 5, (F i).card := by
      calc 10 = ∑ _ : Fin 5, 2 := by decide
        _ ≤ ∑ i : Fin 5, (F i).card := Finset.sum_le_sum (fun i _ => hge2 i)
    omega
  obtain ⟨i₀, hi₀_card⟩ := hex_one
  obtain ⟨x, hxF⟩ := Finset.card_eq_one.mp hi₀_card
  have hBranch_i₀ : M.branch i₀ = {x} := by
    ext y
    constructor
    · intro hy
      have hyF : y ∈ F i₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      rw [hxF] at hyF
      exact Finset.mem_singleton.mp hyF
    · intro hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      have hx_mem : y ∈ F i₀ := by rw [hxF]; exact Finset.mem_singleton_self y
      exact (Finset.mem_filter.mp hx_mem).2
  have hw_ex : ∀ j : Fin 4, ∃ w ∈ M.branch (i₀.succAbove j), h919V9Graph.Adj x w := by
    intro j
    obtain ⟨u', hu', w, hw, hadj⟩ := M.adjacent i₀ (i₀.succAbove j) (Fin.succAbove_ne i₀ j).symm
    rw [hBranch_i₀] at hu'
    rcases Set.mem_singleton_iff.mp hu' with rfl
    exact ⟨w, hw, hadj⟩
  choose w_raw hw_mem hw_adj using hw_ex
  have hw_inj : Function.Injective w_raw := by
    intro j₁ j₂ hj
    by_contra hne
    have hdisj := M.disjoint ((Fin.succAbove_right_injective (p := i₀)).ne hne)
    exact Set.disjoint_left.mp hdisj (hw_mem j₁) (hj ▸ hw_mem j₂)
  let S : Finset V9 := Finset.univ.image w_raw
  have hS_card : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin]
  let Nx : Finset V9 := Finset.univ.filter (fun y => h919Mat.get x y = true)
  have hNx_le5 : Nx.card ≤ 5 := h919Mat_deg_le_five x
  have hS_sub : S ⊆ Nx := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj j⟩
  have hq_ex : ∃ q ∈ x :: allV9.filter (fun y => h919Mat.get x y),
      ∀ y : V9, (h919Mat.get x y && !y.beq q) = true ↔ y ∈ S := by
    by_cases hEq : S = Nx
    · refine ⟨x, List.mem_cons_self, fun y => ?_⟩
      rw [hEq]
      simp only [Nx, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true', v9_beq_false_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hyx => by
        rw [hyx, h919Mat_diag_false] at h; exact Bool.false_ne_true h⟩⟩
    · have hSdiff_ne : (Nx \ S).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hEq (Finset.Subset.antisymm hS_sub hempty)
      obtain ⟨q, hq_sdiff⟩ := hSdiff_ne
      rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hqNx, hq_notS⟩
      have hS_sub_erase : S ⊆ Nx.erase q :=
        Finset.subset_erase.mpr ⟨hS_sub, hq_notS⟩
      have hErase_le4 : (Nx.erase q).card ≤ 4 := by
        have h1 := Finset.card_erase_of_mem hqNx
        omega
      have hS_eq_erase : S = Nx.erase q :=
        Finset.eq_of_subset_of_card_le hS_sub_erase (by omega)
      have hq_nbs : q ∈ allV9.filter (fun y => h919Mat.get x y) :=
        List.mem_filter.mpr ⟨mem_allV9 q, (Finset.mem_filter.mp hqNx).2⟩
      refine ⟨q, List.mem_cons_of_mem x hq_nbs, fun y => ?_⟩
      rw [hS_eq_erase, Finset.mem_erase, Bool.and_eq_true, Bool.not_eq_true', v9_beq_false_iff]
      simp only [Nx, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  obtain ⟨q, hq_mem, hq_spec⟩ := hq_ex
  set L := allV9.filter (fun y => h919Mat.get x y && !y.beq q)
  have hL_nodup : L.Nodup := nodup_allV9.filter _
  have hL_toFinset : L.toFinset = S := by
    ext y
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨fun h => (hq_spec y).mp h.2, fun h => ⟨mem_allV9 y, (hq_spec y).mpr h⟩⟩
  have hL_len : L.length = 4 := by
    have hcard := List.toFinset_card_of_nodup hL_nodup
    rw [hL_toFinset, hS_card] at hcard
    exact hcard.symm
  obtain ⟨w0, w1, w2, w3, hL_eq⟩ : ∃ w0 w1 w2 w3, L = [w0, w1, w2, w3] := by
    rcases L with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hL_len
    exact ⟨w0, w1, w2, w3, rfl⟩
  have hmemS_of_L : ∀ y : V9, y ∈ [w0, w1, w2, w3] → ∃ j : Fin 4, w_raw j = y := by
    intro y hy
    have hyS : y ∈ S := by
      rw [← hL_toFinset, List.mem_toFinset, hL_eq]
      exact hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
    exact ⟨j, rfl⟩
  obtain ⟨j0, hj0⟩ := hmemS_of_L w0 (by simp)
  obtain ⟨j1, hj1⟩ := hmemS_of_L w1 (by simp)
  obtain ⟨j2, hj2⟩ := hmemS_of_L w2 (by simp)
  obtain ⟨j3, hj3⟩ := hmemS_of_L w3 (by simp)
  rw [hL_eq] at hL_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hL_nodup
  rcases hL_nodup with ⟨⟨hw01, hw02, hw03⟩, ⟨hw12, hw13⟩, hw23, _⟩
  have hj01 : j0 ≠ j1 := fun h => hw01 (hj0 ▸ hj1 ▸ h ▸ rfl)
  have hj02 : j0 ≠ j2 := fun h => hw02 (hj0 ▸ hj2 ▸ h ▸ rfl)
  have hj03 : j0 ≠ j3 := fun h => hw03 (hj0 ▸ hj3 ▸ h ▸ rfl)
  have hj12 : j1 ≠ j2 := fun h => hw12 (hj1 ▸ hj2 ▸ h ▸ rfl)
  have hj13 : j1 ≠ j3 := fun h => hw13 (hj1 ▸ hj3 ▸ h ▸ rfl)
  have hj23 : j2 ≠ j3 := fun h => hw23 (hj2 ▸ hj3 ▸ h ▸ rfl)
  let idx (j : Fin 4) : Fin 5 := i₀.succAbove j
  have hidx_ne : ∀ {a b : Fin 4}, a ≠ b → idx a ≠ idx b :=
    fun h => (Fin.succAbove_right_injective (p := i₀)).ne h
  let D0 := M.branch (idx j0)
  let D1 := M.branch (idx j1)
  let D2 := M.branch (idx j2)
  let D3 := M.branch (idx j3)
  have hw0D : w0 ∈ D0 := hj0 ▸ hw_mem j0
  have hw1D : w1 ∈ D1 := hj1 ▸ hw_mem j1
  have hw2D : w2 ∈ D2 := hj2 ▸ hw_mem j2
  have hw3D : w3 ∈ D3 := hj3 ▸ hw_mem j3
  have hx_not : ∀ j : Fin 4, x ∉ M.branch (idx j) := fun j hmem =>
    Set.disjoint_left.mp (M.disjoint (Fin.succAbove_ne i₀ j).symm)
      (by rw [hBranch_i₀]; exact Set.mem_singleton x) hmem
  have href_all := (List.all_eq_true.mp refuteAllK5_valid) x (mem_allV9 x)
  have href_q := (List.all_eq_true.mp href_all) q hq_mem
  dsimp only [L] at hL_eq
  rw [hL_eq] at href_q
  dsimp only at href_q
  set used := ((((Row9.empty.setTrue x).setTrue w0).setTrue w1).setTrue w2).setTrue w3
  set rem := allV9.filter (fun z => !used.get z)
  have initCov {D : Set V9} {wk : V9} (hxD : x ∉ D)
      (hn0 : w0 ∈ D → w0 = wk) (hn1 : w1 ∈ D → w1 = wk)
      (hn2 : w2 ∈ D → w2 = wk) (hn3 : w3 ∈ D → w3 = wk) :
      ∀ y ∈ D, (Row9.empty.setTrue wk).get y = true ∨ y ∈ rem := by
    intro y hy
    by_cases hywk : y = wk
    · exact Or.inl ((row9_setTrue_get_iff Row9.empty wk y).mpr (Or.inl hywk))
    · refine Or.inr (List.mem_filter.mpr ⟨mem_allV9 y, ?_⟩)
      rw [Bool.not_eq_true']
      have hy_ne_x : y ≠ x := fun h => hxD (h ▸ hy)
      simp only [used, row9_setTrue_get_false_iff, row9_empty_get, and_true]
      exact ⟨fun h => hywk (h.trans (hn3 (h ▸ hy))),
        fun h => hywk (h.trans (hn2 (h ▸ hy))),
        fun h => hywk (h.trans (hn1 (h ▸ hy))),
        fun h => hywk (h.trans (hn0 (h ▸ hy))),
        hy_ne_x⟩
  have initSub {D : Set V9} {wk : V9} (hwk : wk ∈ D) :
      ∀ y, (Row9.empty.setTrue wk).get y = true → y ∈ D := by
    intro y hy
    rcases (row9_setTrue_get_iff Row9.empty wk y).mp hy with rfl | hfalse
    · exact hwk
    · rw [row9_empty_get] at hfalse; exact False.elim (Bool.false_ne_true hfalse)
  exact refuteFourBags_sound
    (M.disjoint (hidx_ne hj01)) (M.disjoint (hidx_ne hj02)) (M.disjoint (hidx_ne hj03))
    (M.disjoint (hidx_ne hj12)) (M.disjoint (hidx_ne hj13)) (M.disjoint (hidx_ne hj23))
    (M.connected (idx j0)) (M.connected (idx j1)) (M.connected (idx j2)) (M.connected (idx j3))
    (M.adjacent _ _ (hidx_ne hj01)) (M.adjacent _ _ (hidx_ne hj02)) (M.adjacent _ _ (hidx_ne hj03))
    (M.adjacent _ _ (hidx_ne hj12)) (M.adjacent _ _ (hidx_ne hj13)) (M.adjacent _ _ (hidx_ne hj23))
    rem (Row9.empty.setTrue w0) (Row9.empty.setTrue w1)
    (Row9.empty.setTrue w2) (Row9.empty.setTrue w3)
    ((row9_setTrue_get_iff Row9.empty w0 w0).mpr (Or.inl rfl))
    ((row9_setTrue_get_iff Row9.empty w1 w1).mpr (Or.inl rfl))
    ((row9_setTrue_get_iff Row9.empty w2 w2).mpr (Or.inl rfl))
    ((row9_setTrue_get_iff Row9.empty w3 w3).mpr (Or.inl rfl))
    (initSub hw0D) (initSub hw1D) (initSub hw2D) (initSub hw3D)
    (initCov (hx_not j0) (fun _ => rfl)
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj01)) h hw1D))
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj02)) h hw2D))
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj03)) h hw3D)))
    (initCov (hx_not j1)
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj01)) hw0D h))
      (fun _ => rfl)
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj12)) h hw2D))
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj13)) h hw3D)))
    (initCov (hx_not j2)
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj02)) hw0D h))
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj12)) hw1D h))
      (fun _ => rfl)
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj23)) h hw3D)))
    (initCov (hx_not j3)
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj03)) hw0D h))
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj13)) hw1D h))
      (fun h => False.elim (Set.disjoint_left.mp (M.disjoint (hidx_ne hj23)) hw2D h))
      (fun _ => rfl))
    href_q

/-- The two-apex join `K_2 + H_{9,19}` (`apexJoin 2 planarTripartiteNineGraph`) has no `K_7` minor,
proving sharpness of `planarTripartiteNineGraph` under arbitrary single-component exterior
contractions of `G \ N_G[u]`. -/
theorem apexJoin_two_planarTripartiteNineGraph_not_hasCliqueMinor_seven :
    ¬ HasCliqueMinor (apexJoin 2 planarTripartiteNineGraph) 7 := fun h =>
  planarTripartiteNineGraph_not_hasCliqueMinor_five (hasCliqueMinor_of_apexJoin (k := 2) (t := 5) h)

/-! ### Soundness of Decision-Tree Certificates on Nine-Vertex Graphs -/

/-- The standalone Kempe star-forest augmented graph on a simple graph `H : SimpleGraph W`
associated to a vertex subset `I : Finset W` and a hub map `π : W → W` on `W \ I`, obtained by
adding edges between each `w ∉ I` and its hub `π w` whenever `w ≠ π w`. -/
def standaloneKempeStarGraph {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) (I : Finset W) (π : W → W) : SimpleGraph W where
  Adj w₁ w₂ :=
    w₁ ≠ w₂ ∧ (H.Adj w₁ w₂ ∨ (w₁ ∉ I ∧ π w₁ = w₂) ∨ (w₂ ∉ I ∧ π w₂ = w₁))
  symm := ⟨fun _ _ ⟨hne, h⟩ => by
    rcases h with hadj | h₁ | h₂
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h₁)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h₂)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A simple graph `H : SimpleGraph W` admits an independent-triple Kempe star-forest `K_6`
minor if there exist a `3`-element independent set `I : Finset W` and an idempotent hub map
`π : W → W` preserving `Iᶜ` such that `standaloneKempeStarGraph H I π` contains a `K_6`
minor. -/
def HasIndepTripleKempeSixMinor {W : Type*} [DecidableEq W] (H : SimpleGraph W) : Prop :=
  ∃ (I : Finset W) (π : W → W),
    I.card = 3 ∧
    H.IsIndepSet (I : Set W) ∧
    (∀ z : W, z ∉ I → π z ∉ I ∧ π (π z) = π z) ∧
    HasCliqueMinor (standaloneKempeStarGraph H I π) 6

private lemma mat9_empty_get (x y : V9) : Mat9.empty.get x y = false := by
  cases x <;> cases y <;> rfl

private lemma mat9_setDir_get_iff (m : Mat9) (a b x y : V9) :
    (m.setDir a b).get x y = true ↔ (x = a ∧ y = b) ∨ m.get x y = true := by
  cases a <;> cases x <;> simp [Mat9.setDir, Mat9.get, Mat9.getRow, row9_setTrue_get_iff]

private lemma mat9_setSym_get_iff (m : Mat9) (a b x y : V9) :
    (m.setSym a b).get x y = true ↔
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ m.get x y = true := by
  dsimp only [Mat9.setSym]
  rw [mat9_setDir_get_iff, mat9_setDir_get_iff]
  constructor
  · rintro (hba | hab | hm)
    · exact Or.inr (Or.inl hba)
    · exact Or.inl hab
    · exact Or.inr (Or.inr hm)
  · rintro (hab | hba | hm)
    · exact Or.inr (Or.inl hab)
    · exact Or.inl hba
    · exact Or.inr (Or.inr hm)

private def Mat9OneSound {W : Type*}
    (H : SimpleGraph W) (e : V9 ≃ W) (m1 : Mat9) : Prop :=
  ∀ x y : V9, m1.get x y = true → H.Adj (e x) (e y)

private def Mat9ZeroSound {W : Type*}
    (H : SimpleGraph W) (e : V9 ≃ W) (m0 : Mat9) : Prop :=
  ∀ x y : V9, m0.get x y = true → ¬ H.Adj (e x) (e y)

private lemma mat9OneSound_empty {W : Type*}
    (H : SimpleGraph W) (e : V9 ≃ W) : Mat9OneSound H e Mat9.empty := by
  intro x y h
  rw [mat9_empty_get] at h
  exact False.elim (Bool.false_ne_true h)

private lemma mat9ZeroSound_empty {W : Type*}
    (H : SimpleGraph W) (e : V9 ≃ W) : Mat9ZeroSound H e Mat9.empty := by
  intro x y h
  rw [mat9_empty_get] at h
  exact False.elim (Bool.false_ne_true h)

private lemma mat9OneSound_setSym {W : Type*}
    {H : SimpleGraph W} {e : V9 ≃ W} {m1 : Mat9} {a b : V9}
    (hm : Mat9OneSound H e m1) (hab : H.Adj (e a) (e b)) :
    Mat9OneSound H e (m1.setSym a b) := by
  intro x y hxy
  rcases (mat9_setSym_get_iff m1 a b x y).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hprev
  · exact hab
  · exact hab.symm
  · exact hm x y hprev

private lemma mat9ZeroSound_setSym {W : Type*}
    {H : SimpleGraph W} {e : V9 ≃ W} {m0 : Mat9} {a b : V9}
    (hm : Mat9ZeroSound H e m0) (hab : ¬ H.Adj (e a) (e b)) :
    Mat9ZeroSound H e (m0.setSym a b) := by
  intro x y hxy
  rcases (mat9_setSym_get_iff m0 a b x y).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hprev
  · exact hab
  · exact fun h => hab h.symm
  · exact hm x y hprev

private lemma mat9OneSound_setList {W : Type*}
    {H : SimpleGraph W} {e : V9 ≃ W} :
    ∀ (m1 : Mat9) (L : List (V9 × V9)),
      Mat9OneSound H e m1 →
      (∀ uv ∈ L, H.Adj (e uv.1) (e uv.2)) →
      Mat9OneSound H e (m1.setList L)
  | _m1, [], hm, _ => hm
  | m1, (a, b) :: rest, hm, hL =>
    mat9OneSound_setList (m1.setSym a b) rest
      (mat9OneSound_setSym hm (hL (a, b) List.mem_cons_self))
      (fun uv huv => hL uv (List.mem_cons_of_mem (a, b) huv))

private lemma mat9ZeroSound_setList {W : Type*}
    {H : SimpleGraph W} {e : V9 ≃ W} :
    ∀ (m0 : Mat9) (L : List (V9 × V9)),
      Mat9ZeroSound H e m0 →
      (∀ uv ∈ L, ¬ H.Adj (e uv.1) (e uv.2)) →
      Mat9ZeroSound H e (m0.setList L)
  | _m0, [], hm, _ => hm
  | m0, (a, b) :: rest, hm, hL =>
    mat9ZeroSound_setList (m0.setSym a b) rest
      (mat9ZeroSound_setSym hm (hL (a, b) List.mem_cons_self))
      (fun uv huv => hL uv (List.mem_cons_of_mem (a, b) huv))

private lemma map9_isPerm_injective {p : Map9} (hp : p.isPerm = true) :
    Function.Injective p.app := by
  dsimp only [Map9.isPerm] at hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', row9_setTrue_get_false_iff,
    row9_empty_get, and_true, and_assoc] at hp
  intro x y hxy
  cases x <;> cases y <;> simp_all [Map9.app]

private noncomputable def map9Equiv {p : Map9} (hp : p.isPerm = true) : V9 ≃ V9 :=
  Equiv.ofBijective p.app (Finite.injective_iff_bijective.mp (map9_isPerm_injective hp))

private lemma upperPairs9_mem_or_swap {x y : V9} (hne : x ≠ y) :
    (x, y) ∈ upperPairs9 ∨ (y, x) ∈ upperPairs9 := by
  cases x <;> cases y <;> first | exact False.elim (hne rfl) | decide

private lemma h919Mat_symm (x y : V9) : h919Mat.get x y = h919Mat.get y x := by
  cases x <;> cases y <;> decide

private lemma checkDegLt4_sound {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hMin4 : ∀ w : W, 4 ≤ H.degree w)
    {e : V9 ≃ W} {m0 : Mat9} (hm0 : Mat9ZeroSound H e m0)
    {v u1 u2 u3 u4 u5 : V9} (hc : checkDegLt4 m0 v u1 u2 u3 u4 u5 = true) : False := by
  classical
  dsimp only [checkDegLt4] at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', row9_setTrue_get_false_iff,
    row9_empty_get, and_true, and_assoc] at hc
  rcases hc with ⟨h1, h21, h20, h32, h31, h30, h43, h42, h41, h40,
    h54, h53, h52, h51, h50, he1, he2, he3, he4, he5⟩
  let B : Finset W := {e v, e u1, e u2, e u3, e u4, e u5}
  have hB_card : B.card = 6 := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [e.injective.ne h54.symm]
    · simp [e.injective.ne h43.symm, e.injective.ne h53.symm]
    · simp [e.injective.ne h32.symm, e.injective.ne h42.symm, e.injective.ne h52.symm]
    · simp [e.injective.ne h21.symm, e.injective.ne h31.symm, e.injective.ne h41.symm,
        e.injective.ne h51.symm]
    · simp [e.injective.ne h1.symm, e.injective.ne h20.symm, e.injective.ne h30.symm,
        e.injective.ne h40.symm, e.injective.ne h50.symm]
  let A : Finset W := H.neighborFinset (e v)
  have hAB_disj : Disjoint A B := by
    refine Finset.disjoint_left.mpr (fun z hzA hzB => ?_)
    have hadj : H.Adj (e v) z := (H.mem_neighborFinset (e v) z).mp hzA
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hzB
    rcases hzB with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.loopless.irrefl _ hadj
    · exact hm0 v u1 he1 hadj
    · exact hm0 v u2 he2 hadj
    · exact hm0 v u3 he3 hadj
    · exact hm0 v u4 he4 hadj
    · exact hm0 v u5 he5 hadj
  have hsum : A.card + B.card ≤ (Finset.univ : Finset W).card := by
    rw [← Finset.card_union_of_disjoint hAB_disj]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hW_card : (Finset.univ : Finset W).card = 9 := by
    rw [Finset.card_univ, ← Fintype.card_congr e, fintype_card_v9]
  have hA_ge4 : 4 ≤ A.card := by
    rw [H.card_neighborFinset_eq_degree]
    exact hMin4 (e v)
  omega

private lemma checkClique4_sound {W : Type*} [DecidableEq W]
    {H : SimpleGraph W}
    (hNo4 : ∀ K : Finset W, ¬ H.IsNClique 4 K)
    {e : V9 ≃ W} {m1 : Mat9} (hm1 : Mat9OneSound H e m1)
    {a b c d : V9}
    (hc : (m1.get a b && m1.get a c && m1.get a d &&
      m1.get b c && m1.get b d && m1.get c d) = true) : False := by
  simp only [Bool.and_eq_true, and_assoc] at hc
  rcases hc with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have eab := hm1 a b hab
  have eac := hm1 a c hac
  have ead := hm1 a d had
  have ebc := hm1 b c hbc
  have ebd := hm1 b d hbd
  have ecd := hm1 c d hcd
  let K : Finset W := {e a, e b, e c, e d}
  have hK_card : K.card = 4 := by
    dsimp only [K]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [H.ne_of_adj ecd]
    · simp [H.ne_of_adj ebc, H.ne_of_adj ebd]
    · simp [H.ne_of_adj eab, H.ne_of_adj eac, H.ne_of_adj ead]
  refine hNo4 K ⟨?_, hK_card⟩
  intro x hx y hy hxy
  simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact False.elim (hxy rfl)
    | exact eab | exact eac | exact ead | exact ebc | exact ebd | exact ecd
    | exact eab.symm | exact eac.symm | exact ead.symm
    | exact ebc.symm | exact ebd.symm | exact ecd.symm

private lemma checkIndep4_sound {W : Type*} [DecidableEq W]
    {H : SimpleGraph W}
    (hAlpha3 : ∀ J : Finset W, H.IsIndepSet (J : Set W) → J.card ≤ 3)
    {e : V9 ≃ W} {m0 : Mat9} (hm0 : Mat9ZeroSound H e m0)
    {a b c d : V9} (hc : checkIndep4 m0 a b c d = true) : False := by
  dsimp only [checkIndep4] at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', v9_beq_false_iff, and_assoc] at hc
  rcases hc with ⟨hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
    hab, hac, had, hbc, hbd, hcd⟩
  let J : Finset W := {e a, e b, e c, e d}
  have hJ_card : J.card = 4 := by
    dsimp only [J]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [e.injective.ne hcd_ne]
    · simp [e.injective.ne hbc_ne, e.injective.ne hbd_ne]
    · simp [e.injective.ne hab_ne, e.injective.ne hac_ne, e.injective.ne had_ne]
  have hJ_indep : H.IsIndepSet (J : Set W) := by
    intro x hx y hy hxy
    simp only [J, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    have nab := hm0 a b hab
    have nac := hm0 a c hac
    have nad := hm0 a d had
    have nbc := hm0 b c hbc
    have nbd := hm0 b d hbd
    have ncd := hm0 c d hcd
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (hxy rfl)
      | exact nab | exact nac | exact nad | exact nbc | exact nbd | exact ncd
      | exact fun h => nab h.symm | exact fun h => nac h.symm | exact fun h => nad h.symm
      | exact fun h => nbc h.symm | exact fun h => nbd h.symm | exact fun h => ncd h.symm
  have hle3 := hAlpha3 J hJ_indep
  omega

private def rowSet {W : Type*} (e : V9 ≃ W) (r : Row9) : Set W :=
  {w | r.get (e.symm w) = true}

private lemma rowSet_empty {W : Type*} (e : V9 ≃ W) : rowSet e Row9.empty = ∅ := by
  ext w
  simp [rowSet, row9_empty_get]

private lemma apply_mem_rowSet_iff {W : Type*} (e : V9 ≃ W) (r : Row9) (x : V9) :
    e x ∈ rowSet e r ↔ r.get x = true := by
  change r.get (e.symm (e x)) = true ↔ r.get x = true
  rw [e.symm_apply_apply]

private lemma rowSet_setTrue {W : Type*} (e : V9 ≃ W) (r : Row9) (x : V9) :
    rowSet e (r.setTrue x) = rowSet e r ∪ {e x} := by
  ext w
  have h1 : (w ∈ rowSet e (r.setTrue x)) ↔ (e.symm w = x ∨ r.get (e.symm w) = true) :=
    row9_setTrue_get_iff r x (e.symm w)
  rw [h1, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro (hx | hr)
    · exact Or.inr (by rw [← hx, e.apply_symm_apply])
    · exact Or.inl hr
  · rintro (hr | hw)
    · exact Or.inr hr
    · exact Or.inl (by rw [hw, e.symm_apply_apply])

private lemma evalBag_sound {W : Type*}
    {Hstar : SimpleGraph W}
    {e : V9 ≃ W} {m1 : Mat9} {i0 i1 i2 : V9} {pi : Map9}
    (hAug : ∀ x y : V9, augAdj m1 i0 i1 i2 pi x y = true → Hstar.Adj (e x) (e y)) :
    ∀ (bt : BagTree) (used bag used' : Row9),
      evalBag m1 i0 i1 i2 pi bt used = some (bag, used') →
      (Hstar.induce (rowSet e bag)).Connected ∧
      Disjoint (rowSet e bag) (rowSet e used) ∧
      rowSet e used' = rowSet e used ∪ rowSet e bag
  | .single r, used, bag, used', hev => by
    dsimp only [evalBag] at hev
    split at hev
    · cases hev
    · rename_i hnot
      cases hev
      have hr_false : used.get r = false := Bool.eq_false_iff.mpr hnot
      have hbag_eq : rowSet e (Row9.empty.setTrue r) = {e r} := by
        rw [rowSet_setTrue, rowSet_empty, Set.empty_union]
      refine ⟨hbag_eq ▸ induce_connected_singleton Hstar (e r), ?_, ?_⟩
      · rw [hbag_eq]
        refine Set.disjoint_singleton_left.mpr (fun hmem => ?_)
        have htrue := (apply_mem_rowSet_iff e used r).mp hmem
        rw [hr_false] at htrue
        exact Bool.false_ne_true htrue
      · rw [rowSet_setTrue, hbag_eq]
  | .add base p c, used, bag, used', hev => by
    dsimp only [evalBag] at hev
    cases hbase : evalBag m1 i0 i1 i2 pi base used with
    | none => simp [hbase] at hev
    | some pair =>
      rcases pair with ⟨bag₀, used₀⟩
      rw [hbase] at hev
      dsimp only at hev
      split at hev
      · rename_i hcond
        cases hev
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨hp_in, hc_not_used⟩, hadj_pc⟩
        obtain ⟨hConn₀, hDisj₀, hUsed₀⟩ := evalBag_sound hAug base used bag₀ used₀ hbase
        have hep : e p ∈ rowSet e bag₀ := (apply_mem_rowSet_iff e bag₀ p).mpr hp_in
        have hec_not : e c ∉ rowSet e used₀ := fun h =>
          Bool.false_ne_true (hc_not_used.symm.trans ((apply_mem_rowSet_iff e used₀ c).mp h))
        rw [rowSet_setTrue, rowSet_setTrue]
        refine ⟨induce_connected_union_of_adj hConn₀ (induce_connected_singleton Hstar (e c))
          hep (Set.mem_singleton (e c)) (hAug p c hadj_pc), ?_, ?_⟩
        · refine Set.disjoint_union_left.mpr ⟨hDisj₀, Set.disjoint_singleton_left.mpr (fun hc_u => ?_)⟩
          exact hec_not (hUsed₀ ▸ Set.mem_union_left _ hc_u)
        · rw [hUsed₀, Set.union_assoc]
      · cases hev

private lemma checkKempe6_sound {W : Type*} [DecidableEq W]
    {H : SimpleGraph W}
    {e : V9 ≃ W} {m1 m0 : Mat9}
    (hm1 : Mat9OneSound H e m1) (hm0 : Mat9ZeroSound H e m0)
    {i0 i1 i2 : V9} {pi : Map9} {bags : SixBags} {lk : Pair15}
    (hc : checkKempe6 m1 m0 i0 i1 i2 pi bags lk = true) :
    HasIndepTripleKempeSixMinor H := by
  dsimp only [checkKempe6] at hc
  simp only [Bool.and_eq_true, and_assoc] at hc
  rcases hc with ⟨hi01_b, hi02_b, hi12_b, he01, he02, he12, hpi_all, hbags⟩
  have hi01 : i0 ≠ i1 := (v9_beq_false_iff i0 i1).mp ((Bool.not_eq_true' (i0.beq i1)).mp hi01_b)
  have hi02 : i0 ≠ i2 := (v9_beq_false_iff i0 i2).mp ((Bool.not_eq_true' (i0.beq i2)).mp hi02_b)
  have hi12 : i1 ≠ i2 := (v9_beq_false_iff i1 i2).mp ((Bool.not_eq_true' (i1.beq i2)).mp hi12_b)
  let I : Finset W := {e i0, e i1, e i2}
  have hI_card : I.card = 3 := by
    dsimp only [I]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [e.injective.ne hi12]
    · simp [e.injective.ne hi01, e.injective.ne hi02]
  have hI_indep : H.IsIndepSet (I : Set W) := by
    intro x hx y hy hxy
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    have n01 := hm0 i0 i1 he01
    have n02 := hm0 i0 i2 he02
    have n12 := hm0 i1 i2 he12
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (hxy rfl)
      | exact n01 | exact n02 | exact n12
      | exact fun h => n01 h.symm | exact fun h => n02 h.symm | exact fun h => n12 h.symm
  have hisInTriple_iff : ∀ x : V9, isInTriple i0 i1 i2 x = true ↔ e x ∈ I := by
    intro x
    simp only [isInTriple, Bool.or_eq_true, v9_beq_iff, I, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | rfl) <;> simp
    · rintro (h | h | h)
      · exact Or.inl (Or.inl (e.injective h))
      · exact Or.inl (Or.inr (e.injective h))
      · exact Or.inr (e.injective h)
  let π (w : W) : W := e (pi.app (e.symm w))
  have hπ_on_e : ∀ x : V9, π (e x) = e (pi.app x) := by
    intro x
    simp [π]
  have hπ_spec_v9 : ∀ x : V9, e x ∉ I →
      e (pi.app x) ∉ I ∧ pi.app (pi.app x) = pi.app x := by
    intro x hx_notI
    have hall := (List.all_eq_true.mp hpi_all) x (mem_allV9 x)
    have hfalse : isInTriple i0 i1 i2 x = false :=
      Bool.eq_false_iff.mpr (fun ht => hx_notI ((hisInTriple_iff x).mp ht))
    simp only [hfalse, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', v9_beq_iff] at hall
    exact ⟨fun hmem => Bool.false_ne_true (hall.1.symm.trans ((hisInTriple_iff (pi.app x)).mpr hmem)), hall.2⟩
  have hπ_spec : ∀ z : W, z ∉ I → π z ∉ I ∧ π (π z) = π z := by
    intro z hz_notI
    let x : V9 := e.symm z
    have hex : e x = z := e.apply_symm_apply z
    rw [← hex] at hz_notI ⊢
    rw [hπ_on_e, hπ_on_e, (hπ_spec_v9 x hz_notI).2]
    exact ⟨(hπ_spec_v9 x hz_notI).1, rfl⟩
  let Hstar := standaloneKempeStarGraph H I π
  have hAug : ∀ x y : V9, augAdj m1 i0 i1 i2 pi x y = true → Hstar.Adj (e x) (e y) := by
    intro x y haug
    dsimp only [augAdj] at haug
    rcases Bool.and_eq_true_iff.mp haug with ⟨hxy_b, hor⟩
    have hne_xy : x ≠ y := (v9_beq_false_iff x y).mp ((Bool.not_eq_true' (x.beq y)).mp hxy_b)
    refine ⟨e.injective.ne hne_xy, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', v9_beq_iff] at hor
    rcases hor with (hm1_xy | ⟨hnot_x, hpix⟩) | ⟨hnot_y, hpiy⟩
    · exact Or.inl (hm1 x y hm1_xy)
    · refine Or.inr (Or.inl ⟨fun h => Bool.false_ne_true (hnot_x.symm.trans ((hisInTriple_iff x).mpr h)), ?_⟩)
      rw [hπ_on_e, hpix]
    · refine Or.inr (Or.inr ⟨fun h => Bool.false_ne_true (hnot_y.symm.trans ((hisInTriple_iff y).mpr h)), ?_⟩)
      rw [hπ_on_e, hpiy]
  cases hb0 : evalBag m1 i0 i1 i2 pi bags.b0 Row9.empty with
  | none => simp [hb0] at hbags
  | some p0 =>
    rcases p0 with ⟨r0, u0⟩; rw [hb0] at hbags; dsimp only at hbags
    cases hb1 : evalBag m1 i0 i1 i2 pi bags.b1 u0 with
    | none => simp [hb1] at hbags
    | some p1 =>
      rcases p1 with ⟨r1, u1⟩; rw [hb1] at hbags; dsimp only at hbags
      cases hb2 : evalBag m1 i0 i1 i2 pi bags.b2 u1 with
      | none => simp [hb2] at hbags
      | some p2 =>
        rcases p2 with ⟨r2, u2⟩; rw [hb2] at hbags; dsimp only at hbags
        cases hb3 : evalBag m1 i0 i1 i2 pi bags.b3 u2 with
        | none => simp [hb3] at hbags
        | some p3 =>
          rcases p3 with ⟨r3, u3⟩; rw [hb3] at hbags; dsimp only at hbags
          cases hb4 : evalBag m1 i0 i1 i2 pi bags.b4 u3 with
          | none => simp [hb4] at hbags
          | some p4 =>
            rcases p4 with ⟨r4, u4⟩; rw [hb4] at hbags; dsimp only at hbags
            cases hb5 : evalBag m1 i0 i1 i2 pi bags.b5 u4 with
            | none => simp [hb5] at hbags
            | some p5 =>
              rcases p5 with ⟨r5, u5⟩; rw [hb5] at hbags; dsimp only at hbags
              simp only [Bool.and_eq_true, and_assoc] at hbags
              rcases hbags with ⟨hl01, hl02, hl03, hl04, hl05,
                hl12, hl13, hl14, hl15, hl23, hl24, hl25, hl34, hl35, hl45⟩
              obtain ⟨hC0, _, hU0⟩ := evalBag_sound hAug bags.b0 Row9.empty r0 u0 hb0
              obtain ⟨hC1, hD1, hU1⟩ := evalBag_sound hAug bags.b1 u0 r1 u1 hb1
              obtain ⟨hC2, hD2, hU2⟩ := evalBag_sound hAug bags.b2 u1 r2 u2 hb2
              obtain ⟨hC3, hD3, hU3⟩ := evalBag_sound hAug bags.b3 u2 r3 u3 hb3
              obtain ⟨hC4, hD4, hU4⟩ := evalBag_sound hAug bags.b4 u3 r4 u4 hb4
              obtain ⟨hC5, hD5, _⟩ := evalBag_sound hAug bags.b5 u4 r5 u5 hb5
              let B : Fin 6 → Set W
                | ⟨0, _⟩ => rowSet e r0 | ⟨1, _⟩ => rowSet e r1
                | ⟨2, _⟩ => rowSet e r2 | ⟨3, _⟩ => rowSet e r3
                | ⟨4, _⟩ => rowSet e r4 | ⟨5, _⟩ => rowSet e r5
              have sub0_0 : rowSet e r0 ⊆ rowSet e u0 := hU0 ▸ Set.subset_union_right
              have sub0_1 : rowSet e r0 ⊆ rowSet e u1 := hU1 ▸ Set.Subset.trans sub0_0 Set.subset_union_left
              have sub0_2 : rowSet e r0 ⊆ rowSet e u2 := hU2 ▸ Set.Subset.trans sub0_1 Set.subset_union_left
              have sub0_3 : rowSet e r0 ⊆ rowSet e u3 := hU3 ▸ Set.Subset.trans sub0_2 Set.subset_union_left
              have sub0_4 : rowSet e r0 ⊆ rowSet e u4 := hU4 ▸ Set.Subset.trans sub0_3 Set.subset_union_left
              have sub1_1 : rowSet e r1 ⊆ rowSet e u1 := hU1 ▸ Set.subset_union_right
              have sub1_2 : rowSet e r1 ⊆ rowSet e u2 := hU2 ▸ Set.Subset.trans sub1_1 Set.subset_union_left
              have sub1_3 : rowSet e r1 ⊆ rowSet e u3 := hU3 ▸ Set.Subset.trans sub1_2 Set.subset_union_left
              have sub1_4 : rowSet e r1 ⊆ rowSet e u4 := hU4 ▸ Set.Subset.trans sub1_3 Set.subset_union_left
              have sub2_2 : rowSet e r2 ⊆ rowSet e u2 := hU2 ▸ Set.subset_union_right
              have sub2_3 : rowSet e r2 ⊆ rowSet e u3 := hU3 ▸ Set.Subset.trans sub2_2 Set.subset_union_left
              have sub2_4 : rowSet e r2 ⊆ rowSet e u4 := hU4 ▸ Set.Subset.trans sub2_3 Set.subset_union_left
              have sub3_3 : rowSet e r3 ⊆ rowSet e u3 := hU3 ▸ Set.subset_union_right
              have sub3_4 : rowSet e r3 ⊆ rowSet e u4 := hU4 ▸ Set.Subset.trans sub3_3 Set.subset_union_left
              have sub4_4 : rowSet e r4 ⊆ rowSet e u4 := hU4 ▸ Set.subset_union_right
              have d01 : Disjoint (rowSet e r0) (rowSet e r1) := (hD1.mono_right sub0_0).symm
              have d02 : Disjoint (rowSet e r0) (rowSet e r2) := (hD2.mono_right sub0_1).symm
              have d03 : Disjoint (rowSet e r0) (rowSet e r3) := (hD3.mono_right sub0_2).symm
              have d04 : Disjoint (rowSet e r0) (rowSet e r4) := (hD4.mono_right sub0_3).symm
              have d05 : Disjoint (rowSet e r0) (rowSet e r5) := (hD5.mono_right sub0_4).symm
              have d12 : Disjoint (rowSet e r1) (rowSet e r2) := (hD2.mono_right sub1_1).symm
              have d13 : Disjoint (rowSet e r1) (rowSet e r3) := (hD3.mono_right sub1_2).symm
              have d14 : Disjoint (rowSet e r1) (rowSet e r4) := (hD4.mono_right sub1_3).symm
              have d15 : Disjoint (rowSet e r1) (rowSet e r5) := (hD5.mono_right sub1_4).symm
              have d23 : Disjoint (rowSet e r2) (rowSet e r3) := (hD3.mono_right sub2_2).symm
              have d24 : Disjoint (rowSet e r2) (rowSet e r4) := (hD4.mono_right sub2_3).symm
              have d25 : Disjoint (rowSet e r2) (rowSet e r5) := (hD5.mono_right sub2_4).symm
              have d34 : Disjoint (rowSet e r3) (rowSet e r4) := (hD4.mono_right sub3_3).symm
              have d35 : Disjoint (rowSet e r3) (rowSet e r5) := (hD5.mono_right sub3_4).symm
              have d45 : Disjoint (rowSet e r4) (rowSet e r5) := (hD5.mono_right sub4_4).symm
              have linkSound : ∀ {ra rb : Row9} {uv : V9 × V9},
                  checkLink m1 i0 i1 i2 pi ra rb uv = true →
                  (∃ a ∈ rowSet e ra, ∃ b ∈ rowSet e rb, Hstar.Adj a b) ∧
                  (∃ b ∈ rowSet e rb, ∃ a ∈ rowSet e ra, Hstar.Adj b a) := by
                intro ra rb uv hlk
                dsimp only [checkLink] at hlk
                simp only [Bool.and_eq_true] at hlk
                rcases hlk with ⟨⟨ha, hb⟩, hadj⟩
                have ha_mem : e uv.1 ∈ rowSet e ra := (apply_mem_rowSet_iff e ra uv.1).mpr ha
                have hb_mem : e uv.2 ∈ rowSet e rb := (apply_mem_rowSet_iff e rb uv.2).mpr hb
                have he_adj := hAug uv.1 uv.2 hadj
                exact ⟨⟨e uv.1, ha_mem, e uv.2, hb_mem, he_adj⟩,
                  ⟨e uv.2, hb_mem, e uv.1, ha_mem, he_adj.symm⟩⟩
              have hConn_B : ∀ i : Fin 6, (Hstar.induce (B i)).Connected := by
                intro i
                fin_cases i
                · exact hC0
                · exact hC1
                · exact hC2
                · exact hC3
                · exact hC4
                · exact hC5
              have hDisj_B : Pairwise (fun i j => Disjoint (B i) (B j)) := by
                intro i j hij
                fin_cases i <;> fin_cases j
                all_goals dsimp only [B]
                all_goals
                  first
                  | exact False.elim (hij rfl)
                  | exact d01 | exact d02 | exact d03 | exact d04 | exact d05
                  | exact d12 | exact d13 | exact d14 | exact d15
                  | exact d23 | exact d24 | exact d25 | exact d34 | exact d35 | exact d45
                  | exact d01.symm | exact d02.symm | exact d03.symm | exact d04.symm | exact d05.symm
                  | exact d12.symm | exact d13.symm | exact d14.symm | exact d15.symm
                  | exact d23.symm | exact d24.symm | exact d25.symm
                  | exact d34.symm | exact d35.symm | exact d45.symm
              have hAdj_B : ∀ i j : Fin 6, i ≠ j →
                  ∃ a ∈ B i, ∃ b ∈ B j, Hstar.Adj a b := by
                intro i j hij
                fin_cases i <;> fin_cases j
                all_goals dsimp only [B]
                all_goals
                  first
                  | exact False.elim (hij rfl)
                  | exact (linkSound hl01).1 | exact (linkSound hl02).1 | exact (linkSound hl03).1
                  | exact (linkSound hl04).1 | exact (linkSound hl05).1
                  | exact (linkSound hl12).1 | exact (linkSound hl13).1 | exact (linkSound hl14).1
                  | exact (linkSound hl15).1 | exact (linkSound hl23).1 | exact (linkSound hl24).1
                  | exact (linkSound hl25).1 | exact (linkSound hl34).1 | exact (linkSound hl35).1
                  | exact (linkSound hl45).1
                  | exact (linkSound hl01).2 | exact (linkSound hl02).2 | exact (linkSound hl03).2
                  | exact (linkSound hl04).2 | exact (linkSound hl05).2
                  | exact (linkSound hl12).2 | exact (linkSound hl13).2 | exact (linkSound hl14).2
                  | exact (linkSound hl15).2 | exact (linkSound hl23).2 | exact (linkSound hl24).2
                  | exact (linkSound hl25).2 | exact (linkSound hl34).2 | exact (linkSound hl35).2
                  | exact (linkSound hl45).2
              exact ⟨I, π, hI_card, hI_indep, hπ_spec, ⟨⟨B, hConn_B, hDisj_B, hAdj_B⟩⟩⟩

private lemma checkIsoH919_sound {W : Type*}
    {H : SimpleGraph W}
    {e : V9 ≃ W} {m1 m0 : Mat9}
    (hm1 : Mat9OneSound H e m1) (hm0 : Mat9ZeroSound H e m0)
    {perm : Map9} (hc : checkIsoH919 m1 m0 perm = true) :
    Nonempty (planarTripartiteNineGraph ≃g H) := by
  classical
  dsimp only [checkIsoH919] at hc
  rcases Bool.and_eq_true_iff.mp hc with ⟨hperm, hpairs⟩
  let pe : V9 ≃ V9 := map9Equiv hperm
  let eqv : Fin 9 ≃ W := v9EquivFin9.symm.trans (pe.trans e)
  have hadj_pair : ∀ x y : V9, h919Mat.get x y = true ↔ H.Adj (e (perm.app x)) (e (perm.app y)) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [h919Mat_diag_false]
      exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (H.loopless.irrefl _ h)⟩
    · have checkPair : ∀ {a b : V9}, (a, b) ∈ upperPairs9 →
          (h919Mat.get a b = true ↔ H.Adj (e (perm.app a)) (e (perm.app b))) := by
        intro a b hab_mem
        have hspec := (List.all_eq_true.mp hpairs) (a, b) hab_mem
        dsimp only at hspec
        by_cases hh : h919Mat.get a b = true
        · simp only [hh, ↓reduceIte] at hspec
          exact ⟨fun _ => hm1 _ _ hspec, fun _ => hh⟩
        · have hfalse : h919Mat.get a b = false := Bool.eq_false_iff.mpr hh
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hspec
          exact ⟨fun h => False.elim (hh h), fun h => False.elim (hm0 _ _ hspec h)⟩
      rcases upperPairs9_mem_or_swap hxy with hmem | hswap
      · exact checkPair hmem
      · rw [h919Mat_symm x y]
        exact (checkPair hswap).trans ⟨fun h => h.symm, fun h => h.symm⟩
  refine ⟨{
    toEquiv := eqv
    map_rel_iff' := by
      intro i j
      change H.Adj (e (pe (fin9ToV9 i))) (e (pe (fin9ToV9 j))) ↔
        h919Mat.get (fin9ToV9 i) (fin9ToV9 j) = true
      have hpe : ∀ z : V9, pe z = perm.app z := fun _ => rfl
      rw [hpe, hpe]
      exact (hadj_pair (fin9ToV9 i) (fin9ToV9 j)).symm
  }⟩

private lemma checkCoreCert_sound {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hNo4 : ∀ K : Finset W, ¬ H.IsNClique 4 K)
    (hAlpha3 : ∀ J : Finset W, H.IsIndepSet (J : Set W) → J.card ≤ 3)
    (hMin4 : ∀ w : W, 4 ≤ H.degree w) :
    ∀ (tree : CoreCertTree) (e : V9 ≃ W) (m1 m0 : Mat9),
      Mat9OneSound H e m1 → Mat9ZeroSound H e m0 →
      checkCoreCert m1 m0 tree = true →
      HasIndepTripleKempeSixMinor H ∨ Nonempty (planarTripartiteNineGraph ≃g H)
  | .branch a b L R, e, m1, m0, hm1, hm0, hc => by
    dsimp only [checkCoreCert] at hc
    rcases Bool.and_eq_true_iff.mp hc with ⟨hL, hR⟩
    by_cases hab : H.Adj (e a) (e b)
    · exact checkCoreCert_sound hNo4 hAlpha3 hMin4 L e (m1.setSym a b) m0
        (mat9OneSound_setSym hm1 hab) hm0 hL
    · exact checkCoreCert_sound hNo4 hAlpha3 hMin4 R e m1 (m0.setSym a b)
        hm1 (mat9ZeroSound_setSym hm0 hab) hR
  | .degLt4 v u1 u2 u3 u4 u5, _, _, m0, _, hm0, hc =>
    False.elim (checkDegLt4_sound hMin4 hm0 hc)
  | .clique4 a b c d, _, m1, _, hm1, _, hc =>
    False.elim (checkClique4_sound hNo4 hm1 hc)
  | .indep4 a b c d, _, _, m0, _, hm0, hc =>
    False.elim (checkIndep4_sound hAlpha3 hm0 hc)
  | .kempe6 _ _ _ _ _ _, _, m1, m0, hm1, hm0, hc =>
    Or.inl (checkKempe6_sound hm1 hm0 hc)
  | .isoH919 _, _, m1, m0, hm1, hm0, hc =>
    Or.inr (checkIsoH919_sound hm1 hm0 hc)

private lemma checkTopCert_sound {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hNo4 : ∀ K : Finset W, ¬ H.IsNClique 4 K)
    (hAlpha3 : ∀ J : Finset W, H.IsIndepSet (J : Set W) → J.card ≤ 3)
    (hMin4 : ∀ w : W, 4 ≤ H.degree w) :
    ∀ (tree : TopCertTree) (e : V9 ≃ W) (m1 m0 : Mat9),
      Mat9OneSound H e m1 → Mat9ZeroSound H e m0 →
      checkTopCert m1 m0 tree = true →
      HasIndepTripleKempeSixMinor H ∨ Nonempty (planarTripartiteNineGraph ≃g H)
  | .topBranch a b L R, e, m1, m0, hm1, hm0, hc => by
    dsimp only [checkTopCert] at hc
    rcases Bool.and_eq_true_iff.mp hc with ⟨hL, hR⟩
    by_cases hab : H.Adj (e a) (e b)
    · exact checkTopCert_sound hNo4 hAlpha3 hMin4 L e (m1.setSym a b) m0
        (mat9OneSound_setSym hm1 hab) hm0 hL
    · exact checkTopCert_sound hNo4 hAlpha3 hMin4 R e m1 (m0.setSym a b)
        hm1 (mat9ZeroSound_setSym hm0 hab) hR
  | .degLt4 v u1 u2 u3 u4 u5, _, _, m0, _, hm0, hc =>
    False.elim (checkDegLt4_sound hMin4 hm0 hc)
  | .indep4 a b c d, _, _, m0, _, hm0, hc =>
    False.elim (checkIndep4_sound hAlpha3 hm0 hc)
  | .relabel perm tIdx, e, m1, m0, hm1, hm0, hc => by
    dsimp only [checkTopCert] at hc
    rcases Bool.and_eq_true_iff.mp hc with ⟨hperm, hspec_check⟩
    cases hspec : canonSpec tIdx with
    | none => simp [hspec] at hspec_check
    | some pair =>
      rcases pair with ⟨e1, e0⟩
      rw [hspec] at hspec_check
      dsimp only at hspec_check
      rcases Bool.and_eq_true_iff.mp hspec_check with ⟨he1_all, he0_all⟩
      let pe : V9 ≃ V9 := map9Equiv hperm
      let e' : V9 ≃ W := pe.trans e
      have hpe : ∀ z : V9, e' z = e (perm.app z) := fun _ => rfl
      have hm1' : Mat9OneSound H e' (Mat9.empty.setList e1) :=
        mat9OneSound_setList Mat9.empty e1 (mat9OneSound_empty H e') (fun uv huv => by
          rw [hpe, hpe]
          exact hm1 _ _ ((List.all_eq_true.mp he1_all) uv huv))
      have hm0' : Mat9ZeroSound H e' (Mat9.empty.setList e0) :=
        mat9ZeroSound_setList Mat9.empty e0 (mat9ZeroSound_empty H e') (fun uv huv => by
          rw [hpe, hpe]
          exact hm0 _ _ ((List.all_eq_true.mp he0_all) uv huv))
      exact checkCoreCert_sound hNo4 hAlpha3 hMin4
        (canonTree tIdx) e' (Mat9.empty.setList e1) (Mat9.empty.setList e0)
        hm1' hm0' (canonTree_valid tIdx e1 e0 hspec)

/-- On nine vertices, every four-clique-free graph of independence number at most three
and exact minimum degree four admits the Kempe minor or is isomorphic to the explicit
19-edge graph. -/
theorem nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hCard : Fintype.card W = 9)
    (hNo4 : ∀ K : Finset W, ¬ H.IsNClique 4 K)
    (hAlphaLe3 : ∀ J : Finset W, H.IsIndepSet (J : Set W) → J.card ≤ 3)
    (hMinGe4 : ∀ v : W, 4 ≤ H.degree v)
    (hMinAttained : ∃ v₀ : W, H.degree v₀ = 4) :
    HasIndepTripleKempeSixMinor H ∨ Nonempty (planarTripartiteNineGraph ≃g H) := by
  classical
  obtain ⟨v₀, hv₀_deg⟩ := hMinAttained
  let A : Finset W := H.neighborFinset v₀
  have hA_card : A.card = 4 := by rw [H.card_neighborFinset_eq_degree, hv₀_deg]
  have hv₀_notA : v₀ ∉ A := fun h =>
    H.loopless.irrefl v₀ ((H.mem_neighborFinset v₀ v₀).mp h)
  have hA_sub_erase : A ⊆ (Finset.univ : Finset W).erase v₀ :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, hv₀_notA⟩
  let B : Finset W := ((Finset.univ : Finset W).erase v₀) \ A
  have hErase_card : ((Finset.univ : Finset W).erase v₀).card = 8 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hCard]
  have hB_card : B.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub_erase, hErase_card, hA_card]
  have hex_nonedge : ∃ v₁ ∈ B, ∃ v₂ ∈ B, v₁ ≠ v₂ ∧ ¬ H.Adj v₁ v₂ := by
    by_contra hcl
    push Not at hcl
    exact hNo4 B ⟨fun x hx y hy hxy => hcl x hx y hy hxy, hB_card⟩
  obtain ⟨v₁, hv₁B, v₂, hv₂B, hv₁₂_ne, hv₁₂_nadj⟩ := hex_nonedge
  have hv₂_erase1 : v₂ ∈ B.erase v₁ := Finset.mem_erase.mpr ⟨hv₁₂_ne.symm, hv₂B⟩
  have hRemB_card : ((B.erase v₁).erase v₂).card = 2 := by
    rw [Finset.card_erase_of_mem hv₂_erase1, Finset.card_erase_of_mem hv₁B, hB_card]
  obtain ⟨v₃, v₄, hv₃₄_ne, hRemB_eq⟩ := Finset.card_eq_two.mp hRemB_card
  have hv₃_rem : v₃ ∈ (B.erase v₁).erase v₂ := by rw [hRemB_eq]; simp
  have hv₄_rem : v₄ ∈ (B.erase v₁).erase v₂ := by rw [hRemB_eq]; simp
  have hv₃B : v₃ ∈ B := Finset.erase_subset _ _ (Finset.erase_subset _ _ hv₃_rem)
  have hv₄B : v₄ ∈ B := Finset.erase_subset _ _ (Finset.erase_subset _ _ hv₄_rem)
  have hv₃₂ : v₃ ≠ v₂ := (Finset.mem_erase.mp hv₃_rem).1
  have hv₃₁ : v₃ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃_rem).2).1
  have hv₄₂ : v₄ ≠ v₂ := (Finset.mem_erase.mp hv₄_rem).1
  have hv₄₁ : v₄ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₄_rem).2).1
  obtain ⟨a5, ha5A⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  have hA1_card : (A.erase a5).card = 3 := by rw [Finset.card_erase_of_mem ha5A, hA_card]
  obtain ⟨a6, ha6A1⟩ : (A.erase a5).Nonempty := Finset.card_pos.mp (by omega)
  have hA2_card : ((A.erase a5).erase a6).card = 2 := by
    rw [Finset.card_erase_of_mem ha6A1, hA1_card]
  obtain ⟨a7, a8, ha78_ne, hA2_eq⟩ := Finset.card_eq_two.mp hA2_card
  have ha7A2 : a7 ∈ (A.erase a5).erase a6 := by rw [hA2_eq]; simp
  have ha8A2 : a8 ∈ (A.erase a5).erase a6 := by rw [hA2_eq]; simp
  have ha6A : a6 ∈ A := Finset.erase_subset _ _ ha6A1
  have ha7A : a7 ∈ A := Finset.erase_subset _ _ (Finset.erase_subset _ _ ha7A2)
  have ha8A : a8 ∈ A := Finset.erase_subset _ _ (Finset.erase_subset _ _ ha8A2)
  have ha65 : a6 ≠ a5 := (Finset.mem_erase.mp ha6A1).1
  have ha76 : a7 ≠ a6 := (Finset.mem_erase.mp ha7A2).1
  have ha75 : a7 ≠ a5 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha7A2).2).1
  have ha86 : a8 ≠ a6 := (Finset.mem_erase.mp ha8A2).1
  have ha85 : a8 ≠ a5 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha8A2).2).1
  have hB_spec : ∀ {w : W}, w ∈ B → w ≠ v₀ ∧ ¬ H.Adj v₀ w ∧ w ∉ A := by
    intro w hwB
    rcases Finset.mem_sdiff.mp hwB with ⟨hwE, hw_notA⟩
    rcases Finset.mem_erase.mp hwE with ⟨hw_ne, _⟩
    exact ⟨hw_ne, fun hadj => hw_notA ((H.mem_neighborFinset v₀ w).mpr hadj), hw_notA⟩
  have hA_spec : ∀ {w : W}, w ∈ A → w ≠ v₀ ∧ H.Adj v₀ w := by
    intro w hwA
    have hadj : H.Adj v₀ w := (H.mem_neighborFinset v₀ w).mp hwA
    exact ⟨(H.ne_of_adj hadj).symm, hadj⟩
  let f : V9 → W
    | .v0 => v₀
    | .v1 => v₁
    | .v2 => v₂
    | .v3 => v₃
    | .v4 => v₄
    | .v5 => a5
    | .v6 => a6
    | .v7 => a7
    | .v8 => a8
  have hf_inj : Function.Injective f := by
    have ne_BA : ∀ {b a : W}, b ∈ B → a ∈ A → b ≠ a :=
      fun hb ha h => (hB_spec hb).2.2 (h ▸ ha)
    intro x y hval
    cases x <;> cases y
    all_goals dsimp only [f] at hval
    all_goals first
      | rfl
      | exact False.elim ((hB_spec hv₁B).1 hval.symm)
      | exact False.elim ((hB_spec hv₂B).1 hval.symm)
      | exact False.elim ((hB_spec hv₃B).1 hval.symm)
      | exact False.elim ((hB_spec hv₄B).1 hval.symm)
      | exact False.elim ((hA_spec ha5A).1 hval.symm)
      | exact False.elim ((hA_spec ha6A).1 hval.symm)
      | exact False.elim ((hA_spec ha7A).1 hval.symm)
      | exact False.elim ((hA_spec ha8A).1 hval.symm)
      | exact False.elim ((hB_spec hv₁B).1 hval)
      | exact False.elim ((hB_spec hv₂B).1 hval)
      | exact False.elim ((hB_spec hv₃B).1 hval)
      | exact False.elim ((hB_spec hv₄B).1 hval)
      | exact False.elim ((hA_spec ha5A).1 hval)
      | exact False.elim ((hA_spec ha6A).1 hval)
      | exact False.elim ((hA_spec ha7A).1 hval)
      | exact False.elim ((hA_spec ha8A).1 hval)
      | exact False.elim (hv₁₂_ne hval) | exact False.elim (hv₁₂_ne hval.symm)
      | exact False.elim (hv₃₁ hval) | exact False.elim (hv₃₁ hval.symm)
      | exact False.elim (hv₄₁ hval) | exact False.elim (hv₄₁ hval.symm)
      | exact False.elim (hv₃₂ hval) | exact False.elim (hv₃₂ hval.symm)
      | exact False.elim (hv₄₂ hval) | exact False.elim (hv₄₂ hval.symm)
      | exact False.elim (hv₃₄_ne hval) | exact False.elim (hv₃₄_ne hval.symm)
      | exact False.elim (ha65 hval) | exact False.elim (ha65 hval.symm)
      | exact False.elim (ha75 hval) | exact False.elim (ha75 hval.symm)
      | exact False.elim (ha85 hval) | exact False.elim (ha85 hval.symm)
      | exact False.elim (ha76 hval) | exact False.elim (ha76 hval.symm)
      | exact False.elim (ha86 hval) | exact False.elim (ha86 hval.symm)
      | exact False.elim (ha78_ne hval) | exact False.elim (ha78_ne hval.symm)
      | exact False.elim (ne_BA hv₁B ha5A hval) | exact False.elim (ne_BA hv₁B ha5A hval.symm)
      | exact False.elim (ne_BA hv₁B ha6A hval) | exact False.elim (ne_BA hv₁B ha6A hval.symm)
      | exact False.elim (ne_BA hv₁B ha7A hval) | exact False.elim (ne_BA hv₁B ha7A hval.symm)
      | exact False.elim (ne_BA hv₁B ha8A hval) | exact False.elim (ne_BA hv₁B ha8A hval.symm)
      | exact False.elim (ne_BA hv₂B ha5A hval) | exact False.elim (ne_BA hv₂B ha5A hval.symm)
      | exact False.elim (ne_BA hv₂B ha6A hval) | exact False.elim (ne_BA hv₂B ha6A hval.symm)
      | exact False.elim (ne_BA hv₂B ha7A hval) | exact False.elim (ne_BA hv₂B ha7A hval.symm)
      | exact False.elim (ne_BA hv₂B ha8A hval) | exact False.elim (ne_BA hv₂B ha8A hval.symm)
      | exact False.elim (ne_BA hv₃B ha5A hval) | exact False.elim (ne_BA hv₃B ha5A hval.symm)
      | exact False.elim (ne_BA hv₃B ha6A hval) | exact False.elim (ne_BA hv₃B ha6A hval.symm)
      | exact False.elim (ne_BA hv₃B ha7A hval) | exact False.elim (ne_BA hv₃B ha7A hval.symm)
      | exact False.elim (ne_BA hv₃B ha8A hval) | exact False.elim (ne_BA hv₃B ha8A hval.symm)
      | exact False.elim (ne_BA hv₄B ha5A hval) | exact False.elim (ne_BA hv₄B ha5A hval.symm)
      | exact False.elim (ne_BA hv₄B ha6A hval) | exact False.elim (ne_BA hv₄B ha6A hval.symm)
      | exact False.elim (ne_BA hv₄B ha7A hval) | exact False.elim (ne_BA hv₄B ha7A hval.symm)
      | exact False.elim (ne_BA hv₄B ha8A hval) | exact False.elim (ne_BA hv₄B ha8A hval.symm)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [fintype_card_v9, hCard]⟩
  let e : V9 ≃ W := Equiv.ofBijective f hf_bij
  have he_val : ∀ x : V9, e x = f x := fun _ => rfl
  have hm1_root : Mat9OneSound H e (Mat9.empty.setList rootEdges1) :=
    mat9OneSound_setList Mat9.empty rootEdges1 (mat9OneSound_empty H e) (by
      intro uv huv
      simp only [rootEdges1, List.mem_cons, List.not_mem_nil, or_false] at huv
      rcases huv with rfl | rfl | rfl | rfl <;> rw [he_val, he_val]
      · exact (hA_spec ha5A).2
      · exact (hA_spec ha6A).2
      · exact (hA_spec ha7A).2
      · exact (hA_spec ha8A).2)
  have hm0_root : Mat9ZeroSound H e (Mat9.empty.setList rootEdges0) :=
    mat9ZeroSound_setList Mat9.empty rootEdges0 (mat9ZeroSound_empty H e) (by
      intro uv huv
      simp only [rootEdges0, List.mem_cons, List.not_mem_nil, or_false] at huv
      rcases huv with rfl | rfl | rfl | rfl | rfl <;> rw [he_val, he_val]
      · exact (hB_spec hv₁B).2.1
      · exact (hB_spec hv₂B).2.1
      · exact hv₁₂_nadj
      · exact (hB_spec hv₃B).2.1
      · exact (hB_spec hv₄B).2.1)
  exact checkTopCert_sound hNo4 hAlphaLe3 hMinGe4 rootTopTree e
    (Mat9.empty.setList rootEdges1) (Mat9.empty.setList rootEdges0)
    hm1_root hm0_root rootTopTree_valid

/-- **Kempe Star-Forest `K_6`-Minor Obstruction for the `12` Types of `9`-Vertex `4`-Regular
`K_4`-Free Graphs with Independence Number `3`**:
On `9` vertices there are `14` isomorphism types of `4`-regular `K_4`-free simple graphs: `12`
have independence number `3` and `2` have independence number `4`. Restricting to independence
number at most `3` (`hAlphaLe3`, hence exact independence number `3` by `ramsey_four_three_nine`),
all `12` isomorphism types satisfy `HasIndepTripleKempeSixMinor H`. -/
theorem four_regular_nine_vertex_no_four_clique_indep_three_kempe_minor
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hCard : Fintype.card W = 9)
    (hReg4 : ∀ v : W, H.degree v = 4)
    (hNo4 : ∀ K : Finset W, ¬ H.IsNClique 4 K)
    (hAlphaLe3 : ∀ J : Finset W, H.IsIndepSet (J : Set W) → J.card ≤ 3) :
    (∃ I : Finset W, I.card = 3 ∧ H.IsIndepSet (I : Set W)) ∧
    HasIndepTripleKempeSixMinor H := by
  have hInd3 : ∃ I : Finset W, I.card = 3 ∧ H.IsIndepSet (I : Set W) := by
    rcases ramsey_four_three_nine H (S := Finset.univ) (by rw [Finset.card_univ, hCard]) with
      ⟨K, _, hK⟩ | ⟨I, _, hI_card, hI_ind⟩
    · exact False.elim (hNo4 K hK)
    · exact ⟨I, hI_card, hI_ind⟩
  obtain ⟨v₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  rcases nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph
      H hCard hNo4 hAlphaLe3 (fun v => by rw [hReg4 v]) ⟨v₀, hReg4 v₀⟩ with hKempe | hIso
  · exact ⟨hInd3, hKempe⟩
  · exfalso
    obtain ⟨iso⟩ := hIso
    let S3 : Finset (Fin 9) := planarTripartiteNineGraph.neighborFinset 3
    have hS3_card : S3.card = 5 := by
      rw [planarTripartiteNineGraph.card_neighborFinset_eq_degree]
      exact planarTripartiteNineGraph_degree_profile.2.1
    have hImg_sub : S3.image (fun j => iso j) ⊆ H.neighborFinset (iso 3) := by
      intro w hw
      obtain ⟨j, hjS3, rfl⟩ := Finset.mem_image.mp hw
      have hadj3j : planarTripartiteNineGraph.Adj 3 j :=
        (planarTripartiteNineGraph.mem_neighborFinset 3 j).mp hjS3
      exact (H.mem_neighborFinset _ _).mpr (iso.map_rel_iff.mpr hadj3j)
    have h5_le : 5 ≤ H.degree (iso 3) := by
      rw [← H.card_neighborFinset_eq_degree]
      calc 5 = S3.card := hS3_card.symm
        _ = (S3.image (fun j => iso j)).card :=
          (Finset.card_image_of_injective S3 iso.toEquiv.injective).symm
        _ ≤ (H.neighborFinset (iso 3)).card := Finset.card_le_card hImg_sub
    have h4 := hReg4 (iso 3)
    omega

/-! ### Lifting Nine-Vertex Kempe Certificates to `8`-Minor-Critical Host Graphs -/

private lemma induce_neighborFinset_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (x : (G.neighborFinset u : Set V))
    [Fintype ((G.induce (G.neighborFinset u : Set V)).neighborSet x)] :
    (G.induce (G.neighborFinset u : Set V)).degree x =
      ((G.neighborFinset u).filter (fun w => G.Adj x.1 w)).card := by
  let H := G.induce (G.neighborFinset u : Set V)
  change (H.neighborFinset x).card = _
  refine Finset.card_bij (fun (y : (G.neighborFinset u : Set V)) _ => y.1) ?_ ?_ ?_
  · intro y hy
    have hadj : G.Adj x.1 y.1 := (H.mem_neighborFinset x y).mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp y.2, hadj⟩
  · intro y₁ _ y₂ _ hEq
    exact Subtype.ext hEq
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwN, hadj⟩
    refine ⟨⟨w, Finset.mem_coe.mpr hwN⟩, ?_, rfl⟩
    exact (H.mem_neighborFinset x ⟨w, Finset.mem_coe.mpr hwN⟩).mpr hadj

/-- Any independent-triple Kempe star-forest `K_6` minor on the open neighborhood
`G[N_G(u)]` of a degree-`9` vertex `u` in an `8`-minor-critical graph `G` lifts to a `K_7` minor
of `G`. -/
theorem hasCliqueMinor_seven_of_neighborhood_kempeSixMinor
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) {u : V} (hdeg : G.degree u = 9)
    (hKempe : HasIndepTripleKempeSixMinor (G.induce (G.neighborFinset u : Set V))) :
    HasCliqueMinor G 7 := by
  classical
  rcases hKempe with ⟨I_sub, π_sub, hI_sub_card, hI_sub_indep, hπ_sub_spec, hMinor6⟩
  let I : Finset V := I_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_card : I.card = 3 := by rw [Finset.card_map, hI_sub_card]
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hI_sub : I ⊆ G.neighborFinset u := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_coe.mp w.2
  have mem_I_iff : ∀ w : (G.neighborFinset u : Set V), w.1 ∈ I ↔ w ∈ I_sub := by
    intro w
    constructor
    · intro hw
      obtain ⟨w', hw', hEq⟩ := Finset.mem_map.mp hw
      have hwEq : w' = w := Subtype.ext hEq
      exact hwEq ▸ hw'
    · intro hw
      exact Finset.mem_map.mpr ⟨w, hw, rfl⟩
  have hI_indep : G.IsIndepSet (I : Set V) := by
    intro x hx y hy hxy
    obtain ⟨wx, hwx, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨wy, hwy, rfl⟩ := Finset.mem_map.mp hy
    exact hI_sub_indep hwx hwy (fun h => hxy (congrArg Subtype.val h))
  let π (v : V) : V :=
    if hv : v ∈ G.neighborFinset u then (π_sub ⟨v, Finset.mem_coe.mpr hv⟩).1 else v
  have hπ_eq : ∀ {w : V} (hw : w ∈ G.neighborFinset u),
      π w = (π_sub ⟨w, Finset.mem_coe.mpr hw⟩).1 := by
    intro w hw
    simp only [π, hw, ↓reduceDIte]
  have hπ_mem : ∀ z ∈ G.neighborFinset u \ I, π z ∈ G.neighborFinset u \ I := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzN, hz_notI⟩
    let wz : (G.neighborFinset u : Set V) := ⟨z, Finset.mem_coe.mpr hzN⟩
    have hwz_not : wz ∉ I_sub := fun h => hz_notI ((mem_I_iff wz).mpr h)
    have hspec := hπ_sub_spec wz hwz_not
    rw [hπ_eq hzN]
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_coe.mp (π_sub wz).2, fun h => hspec.1 ((mem_I_iff (π_sub wz)).mp h)⟩
  have hπ_idem : ∀ z ∈ G.neighborFinset u \ I, π (π z) = π z := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzN, hz_notI⟩
    let wz : (G.neighborFinset u : Set V) := ⟨z, Finset.mem_coe.mpr hzN⟩
    have hwz_not : wz ∉ I_sub := fun h => hz_notI ((mem_I_iff wz).mpr h)
    have hspec := hπ_sub_spec wz hwz_not
    have hπzN : (π_sub wz).1 ∈ G.neighborFinset u := Finset.mem_coe.mp (π_sub wz).2
    rw [hπ_eq hzN, hπ_eq hπzN]
    exact congrArg Subtype.val hspec.2
  let subEquiv : G.neighborFinset u ≃ (G.neighborFinset u : Set V) :=
    { toFun := fun w => ⟨w.1, Finset.mem_coe.mpr w.2⟩
      invFun := fun w => ⟨w.1, Finset.mem_coe.mp w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hComap :
      HasCliqueMinor
        ((standaloneKempeStarGraph (G.induce (G.neighborFinset u : Set V)) I_sub π_sub).comap
          subEquiv) 6 :=
    (hasCliqueMinor_comap_equiv _ subEquiv 6).mpr hMinor6
  have hMono :
      (standaloneKempeStarGraph (G.induce (G.neighborFinset u : Set V)) I_sub π_sub).comap
        subEquiv ≤ indepKempeStarGraph G u I π := by
    intro a b ⟨hne_sub, hor⟩
    have hne : a ≠ b := fun h => hne_sub (congrArg subEquiv h)
    refine ⟨hne, ?_⟩
    rcases hor with hadj | ⟨ha_not, hπa⟩ | ⟨hb_not, hπb⟩
    · exact Or.inl hadj
    · refine Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr
        ⟨a.2, fun h => ha_not ((mem_I_iff (subEquiv a)).mp h)⟩, ?_⟩)
      rw [hπ_eq a.2]
      exact congrArg Subtype.val hπa
    · refine Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr
        ⟨b.2, fun h => hb_not ((mem_I_iff (subEquiv b)).mp h)⟩, ?_⟩)
      rw [hπ_eq b.2]
      exact congrArg Subtype.val hπb
  exact hasCliqueMinor_of_indep_kempe_star_forest hCrit (by decide) hI_ne hI_sub hI_indep
    (by omega) hπ_mem hπ_idem (hasCliqueMinor_mono_graph hMono hComap)

/-- **Unconditional Mader-Free Classification of `δ(G[N_G(u)]) ≥ 4` Degree-9 Neighborhoods**:
In any `8`-minor-critical `K_7`-minor-free graph `G`, if `u` has degree `9`, `G.neighborFinset u`
is `K_4`-free, and every vertex of `G.neighborFinset u` has inner degree at least `4` in
`G[N_G(u)]` (`hMin4`), then `G[N_G(u)]` has exact minimum degree `4` and is isomorphic to
`planarTripartiteNineGraph` (`H_{9,19}`): among the `929` `9`-vertex isomorphism types with
`δ ≥ 4`, `ω ≤ 3`, and `α ≤ 3`, `exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique`
eliminates the `12` types with `δ = 5` and `1` type with `δ = 6`, and
`nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph` eliminates `915` of the
`916` exact `δ = 4` types. -/
theorem iso_planarTripartiteNineGraph_of_degree_nine_minDegree_four
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 9)
    (hNo4 : ∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W)
    (hMin4 : ∀ v ∈ G.neighborFinset u,
      4 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card) :
    Nonempty (planarTripartiteNineGraph ≃g G.induce (G.neighborFinset u : Set V)) := by
  classical
  let H := G.induce (G.neighborFinset u : Set V)
  let subEquiv : G.neighborFinset u ≃ (G.neighborFinset u : Set V) :=
    { toFun := fun w => ⟨w.1, Finset.mem_coe.mpr w.2⟩
      invFun := fun w => ⟨w.1, Finset.mem_coe.mp w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hCard : Fintype.card (G.neighborFinset u : Set V) = 9 := by
    rw [← Fintype.card_congr subEquiv, Fintype.card_coe, G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨v₀, hv₀N, hv₀_le4⟩ :=
    exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique hCrit hNo7 hdeg hNo4
  obtain ⟨hAlpha3, _⟩ :=
    exists_three_indep_of_degree_nine_no_four_clique hCrit hdeg hNo4 hv₀N hv₀_le4
  have hNo4_H : ∀ K : Finset (G.neighborFinset u : Set V), ¬ H.IsNClique 4 K := by
    intro K ⟨hK_cl, hK_card⟩
    let K_V : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
    have hKV_sub : K_V ⊆ G.neighborFinset u := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_coe.mp w.2
    refine hNo4 K_V hKV_sub ⟨?_, by rw [Finset.card_map, hK_card]⟩
    intro x hx y hy hxy
    obtain ⟨wx, hwx, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨wy, hwy, rfl⟩ := Finset.mem_map.mp hy
    exact hK_cl hwx hwy (fun h => hxy (congrArg Subtype.val h))
  have hAlpha_H : ∀ J : Finset (G.neighborFinset u : Set V),
      H.IsIndepSet (J : Set (G.neighborFinset u : Set V)) → J.card ≤ 3 := by
    intro J hJ_ind
    let J_V : Finset V := J.map ⟨Subtype.val, Subtype.val_injective⟩
    have hJV_sub : J_V ⊆ G.neighborFinset u := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_coe.mp w.2
    have hJV_ind : G.IsIndepSet (J_V : Set V) := by
      intro x hx y hy hxy
      obtain ⟨wx, hwx, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨wy, hwy, rfl⟩ := Finset.mem_map.mp hy
      exact hJ_ind hwx hwy (fun h => hxy (congrArg Subtype.val h))
    have hle := hAlpha3 J_V hJV_sub hJV_ind
    rwa [Finset.card_map] at hle
  have hMinGe4_H : ∀ w : (G.neighborFinset u : Set V), 4 ≤ H.degree w := by
    intro w
    rw [induce_neighborFinset_degree_eq G u w]
    exact hMin4 w.1 (Finset.mem_coe.mp w.2)
  have hMinAttained_H : ∃ w₀ : (G.neighborFinset u : Set V), H.degree w₀ = 4 := by
    refine ⟨⟨v₀, Finset.mem_coe.mpr hv₀N⟩, ?_⟩
    rw [induce_neighborFinset_degree_eq G u ⟨v₀, Finset.mem_coe.mpr hv₀N⟩]
    exact le_antisymm hv₀_le4 (hMin4 v₀ hv₀N)
  rcases nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph
      H hCard hNo4_H hAlpha_H hMinGe4_H hMinAttained_H with hKempe | hIso
  · exact False.elim (hNo7 (hasCliqueMinor_seven_of_neighborhood_kempeSixMinor hCrit hdeg hKempe))
  · exact hIso

/-- **No `4`-Regular `K_4`-Free Degree-9 Open Neighborhood**:
In any `8`-minor-critical `K_7`-minor-free graph `G`, if `u` has degree `9` and
`G.neighborFinset u` contains no `4`-clique, then `G[N_G(u)]` is never `4`-regular: among the
`14` `4`-regular `K_4`-free isomorphism types on `9` vertices, the `2` types with independence
number `4` are excluded by Dirac's contraction-critical bound `α(G[N_G(u)]) ≤ 3`
(`degree_add_two_ge_add_indep_of_minorCritical`), and all `12` types with independence number `3`
are excluded by `four_regular_nine_vertex_no_four_clique_indep_three_kempe_minor` and
`hasCliqueMinor_seven_of_neighborhood_kempeSixMinor`. -/
theorem not_four_regular_neighborhood_of_degree_nine_no_four_clique
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 9)
    (hNo4 : ∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W) :
    ¬ ∀ v ∈ G.neighborFinset u,
      ((G.neighborFinset u).filter (fun w => G.Adj v w)).card = 4 := by
  classical
  intro hreg
  have hMin4 : ∀ v ∈ G.neighborFinset u,
      4 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card := by
    intro v hv
    rw [hreg v hv]
  obtain ⟨iso⟩ :=
    iso_planarTripartiteNineGraph_of_degree_nine_minDegree_four hCrit hNo7 hdeg hNo4 hMin4
  let S3 : Finset (Fin 9) := planarTripartiteNineGraph.neighborFinset 3
  have hS3_card : S3.card = 5 := by
    rw [planarTripartiteNineGraph.card_neighborFinset_eq_degree]
    exact planarTripartiteNineGraph_degree_profile.2.1
  let g (i : Fin 9) : V := (iso i).1
  have hg_inj : Function.Injective g := fun i j hij =>
    iso.toEquiv.injective (Subtype.ext hij)
  have hImg_sub : S3.image g ⊆ (G.neighborFinset u).filter (fun w => G.Adj (g 3) w) := by
    intro w hw
    obtain ⟨j, hjS3, rfl⟩ := Finset.mem_image.mp hw
    have hadj3j : planarTripartiteNineGraph.Adj 3 j :=
      (planarTripartiteNineGraph.mem_neighborFinset 3 j).mp hjS3
    have hadjG : G.Adj (g 3) (g j) := iso.map_rel_iff.mpr hadj3j
    exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (iso j).2, hadjG⟩
  have h5_le : 5 ≤ ((G.neighborFinset u).filter (fun w => G.Adj (g 3) w)).card := by
    calc 5 = S3.card := hS3_card.symm
      _ = (S3.image g).card := (Finset.card_image_of_injective S3 hg_inj).symm
      _ ≤ ((G.neighborFinset u).filter (fun w => G.Adj (g 3) w)).card :=
        Finset.card_le_card hImg_sub
  have hg3_mem : g 3 ∈ G.neighborFinset u := Finset.mem_coe.mp (iso 3).2
  have h4 := hreg (g 3) hg3_mem
  omega

/-- **Sharp Mader-Free Degree-9 Neighborhood Classification Theorem**
(Strictly improving Rolek, Song, and Thomas 2023, Theorem 1.2(iii), `arXiv:2208.07335`, proved
without Mader's `7`-connectivity theorem and without `native_decide`):
For every degree-`9` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph `G`,
`insert u (G.neighborFinset u)` contains a `4`-clique containing `u`, and one of the following
holds:
1. `insert u (G.neighborFinset u)` contains a `5`-clique containing `u`;
2. `α(G[N_G(u)]) = 3` and `1 ≤ δ(G[N_G(u)]) ≤ 3`; or
3. `G[N_G(u)]` is isomorphic to the unique `19`-edge planar `3`-partite graph
   `planarTripartiteNineGraph` (`H_{9,19}`), with `α(G[N_G(u)]) = 3`, `δ = 4`, `Δ = 5`,
   `χ(G[N_G(u)]) ≤ 3`, and no `K_5` minor (eliminating `12` `δ = 5` types, `1` `δ = 6` type, and
   `915` of the `916` exact `δ = 4` types among all `929` `9`-vertex `K_4`-free types with
   `α ≤ 3` and `δ ≥ 4`). -/
theorem degree_nine_sharp_neighborhood_classification
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 9) :
    (∃ K ⊆ insert u (G.neighborFinset u), u ∈ K ∧ G.IsNClique 4 K) ∧
    ((∃ L ⊆ insert u (G.neighborFinset u), u ∈ L ∧ G.IsNClique 5 L) ∨
      ((∀ J ⊆ G.neighborFinset u, G.IsIndepSet (J : Set V) → J.card ≤ 3) ∧
        (∃ I ⊆ G.neighborFinset u, I.card = 3 ∧ G.IsIndepSet (I : Set V)) ∧
        (∀ v ∈ G.neighborFinset u,
          1 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card) ∧
        ((∃ v ∈ G.neighborFinset u,
            ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 3) ∨
          Nonempty (planarTripartiteNineGraph ≃g G.induce (G.neighborFinset u : Set V))))) := by
  classical
  refine ⟨exists_four_clique_in_closed_neighborhood_of_degree_nine hCrit hdeg, ?_⟩
  by_cases hex4 : ∃ W ⊆ G.neighborFinset u, G.IsNClique 4 W
  · obtain ⟨W, hW_sub, hW4⟩ := hex4
    have hu_notW : u ∉ W := fun h =>
      G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hW_sub h))
    refine Or.inl ⟨insert u W, Finset.insert_subset_insert u hW_sub,
      Finset.mem_insert_self u W, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hxu | hxW <;> rcases hy with hyu | hyW
      · exact False.elim (hxy (hxu.trans hyu.symm))
      · rw [hxu]; exact (G.mem_neighborFinset u y).mp (hW_sub hyW)
      · rw [hyu]; exact ((G.mem_neighborFinset u x).mp (hW_sub hxW)).symm
      · exact hW4.isClique hxW hyW hxy
    · rw [Finset.card_insert_of_notMem hu_notW, hW4.card_eq]
  · have hNo4 : ∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W :=
      fun W hW hcl => hex4 ⟨W, hW, hcl⟩
    obtain ⟨v₀, hv₀N, hv₀_le4⟩ :=
      exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique hCrit hNo7 hdeg hNo4
    obtain ⟨hAlpha_le, hAlpha_eq⟩ :=
      exists_three_indep_of_degree_nine_no_four_clique hCrit hdeg hNo4 hv₀N hv₀_le4
    refine Or.inr ⟨hAlpha_le, hAlpha_eq,
      fun x hx => one_le_inner_degree_of_degree_nine_no_four_clique hCrit hNo7 hdeg hNo4 hx, ?_⟩
    by_cases hex_le3 : ∃ v ∈ G.neighborFinset u,
        ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 3
    · exact Or.inl hex_le3
    · push Not at hex_le3
      have hMin4 : ∀ v ∈ G.neighborFinset u,
          4 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card := by
        intro v hv
        have hgt := hex_le3 v hv
        omega
      exact Or.inr
        (iso_planarTripartiteNineGraph_of_degree_nine_minDegree_four hCrit hNo7 hdeg hNo4 hMin4)

end PlanarTripartiteObstruction

end TruthMines.HadwigerK7
