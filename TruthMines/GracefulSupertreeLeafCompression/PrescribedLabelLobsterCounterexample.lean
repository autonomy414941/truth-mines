import TruthMines.GracefulSupertreeLeafCompression.BfsTreeBridgeAndLobsters

/-!
# Refutation of Prescribed-Label Graceful Supertree Completion for Barrientos–Krop Lobsters

In Section 5 (p. 9) of *Graceful supertrees with at most `2m - diam(T)` edges*
(`arXiv:2611.01340v1`), Okechukwu noted that Barrientos and Krop's range-relaxed lobster bound
`grac(T) ≤ ⌊(3m - diam(T)) / 2⌋` (*Graphs Combin.* 33, 2017, Theorem 2.4; `arXiv:1402.0196`,
Theorem 2.2) does not by itself produce a graceful supertree, and posed the question:

> *"One may also ask whether the range-relaxed lobster labelings of [4] admit completion to
> graceful supertrees without enlarging their label interval."*

While `lobster_hasGracefulSupertreeOfSize_three_halves` (`BfsTreeBridgeAndLobsters.lean`) proves
that every `m`-edge lobster of diameter `D` embeds into a graceful supertree of at most
`(3 * m - D) / 2` edges when the construction is allowed to choose the vertex labels
(`HasGracefulSupertreeOfSize`), the prescribed-label completion question
(`HasPrescribedGracefulSupertreeOfSize`) has a **negative answer**.

This module formalizes:
1. Barrientos and Krop's (`arXiv:1402.0196`, Section 2, pp. 4–6) general left-layered tree
   representation (`LeftLayeredRepresentation`), level excess specification, and Theorem 2.2
   level-wise labeling formula (`barrientosKropLevelLabel`, `LeftLayeredRepresentation.bkLabel`).
2. The **subdivided three-leaf star** `subdividedClawGraph` (`S(K_{1,3})`, `7` vertices, `m = 6`
   edges, diameter `D = 4`), proving that it is a lobster whose left-layered representation rooted
   at a leaf has unique nonzero level excess `ex_4 = 1`, total span
   `m + ex(T) = 7 = (3 * 6 - 4) / 2`, and Barrientos–Krop level labels `[4], [5], [3], [6, 7],
   [1, 0]` with distinct edge differences `{1, 2, 3, 4, 5, 7}` (bipartite-separated at threshold
   `4`).
3. **`not_hasPrescribedGracefulSupertreeOfSize_subdividedClaw`**: No graceful supertree of size `7`
   contains `subdividedClawGraph` while agreeing with Barrientos and Krop's prescribed labeling on
   every original vertex—the unique missing edge difference `6` in `{0, ..., 7}` can only be
   realized between `{0, 6}` or `{1, 7}`, all four of which are already assigned to original
   vertices at tree distance `3`, forcing a `4`-cycle in any putative host tree.
-/

set_option autoImplicit false

namespace TruthMines.GracefulSupertreeLeafCompression

section BarrientosKropLeftLayeredTrees

/-- Parameter `B = ∑_{j = 0}^{⌊d / 2⌋} (n_{d - 2j} + ex_{d - 2j})` from Barrientos and Krop's
proof of Theorem 2.2 (`arXiv:1402.0196`, p. 6). -/
def barrientosKropBase (d : ℕ) (n ex : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d / 2 + 1), (n (d - 2 * j) + ex (d - 2 * j))

/-- Barrientos and Krop's (`arXiv:1402.0196`, Theorem 2.2, p. 6) level-wise vertex labeling of a
left-layered tree of diameter `d` with level sizes `n` and level excesses `ex`:
* Levels `ℓ = d - 2i` matching the parity of `d` receive consecutive labels left-to-right in
  descending order from `[∑_{j = 1}^i (n_{d + 2 - 2j} + ex_{d + 2 - 2j}),
  ∑_{j = 1}^i (n_{d + 2 - 2j} + ex_{d + 2 - 2j}) + n_ℓ - 1]`.
* Levels `ℓ = d + 1 - 2i` of opposite parity receive consecutive labels left-to-right in ascending
  order from `[B + ∑_{j = i}^{⌈d / 2⌉} (n_{d + 1 - 2j} + ex_{d + 1 - 2j}) - n_ℓ,
  B + ∑_{j = i}^{⌈d / 2⌉} (n_{d + 1 - 2j} + ex_{d + 1 - 2j}) - 1]`. -/
def barrientosKropLevelLabel (d : ℕ) (n ex : ℕ → ℕ) (level rank : ℕ) : ℕ :=
  if (d - level) % 2 = 0 then
    let i := (d - level) / 2
    (∑ j ∈ Finset.Icc 1 i, (n (d + 2 - 2 * j) + ex (d + 2 - 2 * j))) + n level - 1 - rank
  else
    let i := (d + 1 - level) / 2
    barrientosKropBase d n ex +
      (∑ j ∈ Finset.Icc i ((d + 1) / 2), (n (d + 1 - 2 * j) + ex (d + 1 - 2 * j))) -
      n level + rank

/-- A **Barrientos–Krop left-layered representation** (`arXiv:1402.0196`, Section 2, pp. 4–6) of a
finite tree `T` of diameter `d`:
* `root` is a pendant vertex of eccentricity `d` (`deg(root) = 1`, `ecc_T(root) = d`);
* `levels ℓ` lists the vertices at distance `ℓ` from `root` without duplicates;
* siblings are ordered left-to-right by nondecreasing `γ = subtreeHeight T root`, breaking ties by
  nonincreasing degree (rules (1)–(3), p. 4);
* children of distinct parents inherit their parents' left-to-right order without edge crossings
  (rule (4), p. 4);
* `ex ℓ` is the Barrientos–Krop level excess of `levels ℓ` (p. 4): `0` when all consecutive pairs
  on `levels ℓ` have distance `≤ 2`, and `|levels (ℓ - 1)| - 1 - p` where `p` is the parent rank
  of the left vertex of the first consecutive pair on `levels ℓ` at distance `> 2`. -/
structure LeftLayeredRepresentation {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (d : ℕ) where
  root : V
  levels : ℕ → List V
  ex : ℕ → ℕ
  hpendant_root : (T.neighborFinset root).card = 1 ∧ rootEccentricity T root = d
  hlevel_zero : levels 0 = [root]
  hlevel_gt : ∀ ℓ : ℕ, d < ℓ → levels ℓ = []
  hlevel_nonempty : ∀ ℓ : ℕ, ℓ ≤ d → 1 ≤ (levels ℓ).length
  hlevel_nodup : ∀ ℓ : ℕ, (levels ℓ).Nodup
  hmem_iff_dist : ∀ (ℓ : ℕ) (v : V), v ∈ levels ℓ ↔ T.dist root v = ℓ
  hsibling_order :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ d →
      ∀ (p : V) (a b : Fin (levels ℓ).length),
        isTreeParent T root p ((levels ℓ)[a.val]'a.isLt) →
        isTreeParent T root p ((levels ℓ)[b.val]'b.isLt) →
        (subtreeHeight T root ((levels ℓ)[a.val]'a.isLt) <
            subtreeHeight T root ((levels ℓ)[b.val]'b.isLt) ∨
          (subtreeHeight T root ((levels ℓ)[a.val]'a.isLt) =
              subtreeHeight T root ((levels ℓ)[b.val]'b.isLt) ∧
            (T.neighborFinset ((levels ℓ)[b.val]'b.isLt)).card <
              (T.neighborFinset ((levels ℓ)[a.val]'a.isLt)).card)) →
        a.val < b.val
  hplanar_order :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ d →
      ∀ (pa pb : Fin (levels (ℓ - 1)).length) (ca cb : Fin (levels ℓ).length),
        pa.val < pb.val →
        isTreeParent T root ((levels (ℓ - 1))[pa.val]'pa.isLt) ((levels ℓ)[ca.val]'ca.isLt) →
        isTreeParent T root ((levels (ℓ - 1))[pb.val]'pb.isLt) ((levels ℓ)[cb.val]'cb.isLt) →
        ca.val < cb.val
  hex_zero : ex 0 = 0
  hex_gt : ∀ ℓ : ℕ, d < ℓ → ex ℓ = 0
  hex_zero_of_close :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d →
      (∀ (k : ℕ) (hk : k + 1 < (levels ℓ).length),
        T.dist ((levels ℓ)[k]'(Nat.lt_of_succ_lt hk)) ((levels ℓ)[k + 1]'hk) ≤ 2) →
      ex ℓ = 0
  hex_first_far :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ d →
      ∀ (k : ℕ) (hk : k + 1 < (levels ℓ).length),
        2 < T.dist ((levels ℓ)[k]'(Nat.lt_of_succ_lt hk)) ((levels ℓ)[k + 1]'hk) →
        (∀ (j : ℕ) (hj : j < k),
          T.dist ((levels ℓ)[j]'(lt_trans hj (Nat.lt_of_succ_lt hk)))
            ((levels ℓ)[j + 1]'(lt_trans (Nat.succ_lt_succ hj) hk)) ≤ 2) →
        ∀ (p : Fin (levels (ℓ - 1)).length),
          isTreeParent T root ((levels (ℓ - 1))[p.val]'p.isLt)
            ((levels ℓ)[k]'(Nat.lt_of_succ_lt hk)) →
          ex ℓ = (levels (ℓ - 1)).length - 1 - p.val

namespace LeftLayeredRepresentation

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] {d : ℕ}
  (L : LeftLayeredRepresentation T d)

/-- Cardinality `n_ℓ = |L_ℓ|` of level `ℓ`. -/
def levelSize (ℓ : ℕ) : ℕ :=
  (L.levels ℓ).length

/-- Total tree excess `ex(T) = ∑_{ℓ = 0}^d ex_ℓ` (`arXiv:1402.0196`, p. 4). -/
def totalExcess : ℕ :=
  ∑ ℓ ∈ Finset.range (d + 1), L.ex ℓ

/-- Computable level index of `v` in `L` (equal to `T.dist L.root v`). -/
def levelOf (v : V) : ℕ :=
  ((List.range (d + 1)).find? (fun ℓ => decide (v ∈ L.levels ℓ))).getD 0

/-- Left-to-right rank `0 ≤ r < n_ℓ` of `v` within its level `L_{levelOf v}`. -/
def rankOf (v : V) : ℕ :=
  (L.levels (L.levelOf v)).idxOf v

/-- Barrientos and Krop's Theorem 2.2 vertex labeling `V → ℕ` associated to `L`. -/
def bkLabel (v : V) : ℕ :=
  barrientosKropLevelLabel d L.levelSize L.ex (L.levelOf v) (L.rankOf v)

end LeftLayeredRepresentation

end BarrientosKropLeftLayeredTrees

section SubdividedClawCounterexample

/-- Directed parent-child edges of the subdivided three-leaf star `S(K_{1,3})` on `Fin 7`, rooted
at leaf `0` (`0 — 1 — 2` to center `2`, branching into `2 — 3 — 5` and `2 — 4 — 6`). -/
def subdividedClawParentEdge (u v : Fin 7) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) ||
  (u == 2 && v == 3) || (u == 2 && v == 4) ||
  (u == 3 && v == 5) || (u == 4 && v == 6)

/-- Symmetric adjacency predicate of the subdivided three-leaf star `S(K_{1,3})` on `Fin 7`. -/
def subdividedClawAdjBool (u v : Fin 7) : Bool :=
  subdividedClawParentEdge u v || subdividedClawParentEdge v u

/-- The subdivided three-leaf star `S(K_{1,3})` on `7` vertices (`m = 6` edges, diameter `D = 4`). -/
def subdividedClawGraph : SimpleGraph (Fin 7) where
  Adj u v := subdividedClawAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel subdividedClawGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (subdividedClawAdjBool u v = true))

/-- Explicit `6`-edge `Finset` of `subdividedClawGraph`. -/
def subdividedClawEdgeFinset : Finset (Sym2 (Fin 7)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(3, 5), s(4, 6)}

theorem subdividedClawGraph_edgeFinset_eq :
    subdividedClawGraph.edgeFinset = subdividedClawEdgeFinset := by
  ext e
  rcases e with ⟨u, v⟩
  rw [SimpleGraph.mem_edgeFinset]
  change subdividedClawAdjBool u v = true ↔ s(u, v) ∈ subdividedClawEdgeFinset
  revert u v
  decide

theorem subdividedClawGraph_edgeCard : subdividedClawGraph.edgeFinset.card = 6 := by
  rw [subdividedClawGraph_edgeFinset_eq]
  decide

/-- First ray coordinate from center `2` along `2 — 1 — 0`. -/
def clawRayLeft (u : Fin 7) : ℕ :=
  match u.val with
  | 0 => 2
  | 1 => 1
  | _ => 0

/-- Second ray coordinate from center `2` along `2 — 3 — 5`. -/
def clawRayMid (u : Fin 7) : ℕ :=
  match u.val with
  | 3 => 1
  | 5 => 2
  | _ => 0

/-- Third ray coordinate from center `2` along `2 — 4 — 6`. -/
def clawRayRight (u : Fin 7) : ℕ :=
  match u.val with
  | 4 => 1
  | 6 => 2
  | _ => 0

/-- Exact computable `ℓ₁` tree-ray distance formula on `subdividedClawGraph`. -/
def clawDistFormula (u v : Fin 7) : ℕ :=
  Nat.dist (clawRayLeft u) (clawRayLeft v) +
    Nat.dist (clawRayMid u) (clawRayMid v) +
    Nat.dist (clawRayRight u) (clawRayRight v)

private theorem clawDistFormula_symm (u v : Fin 7) :
    clawDistFormula u v = clawDistFormula v u := by
  revert u v
  decide

private theorem clawDistFormula_step :
    ∀ x u w : Fin 7, subdividedClawAdjBool u w = true →
      clawDistFormula x w ≤ clawDistFormula x u + 1 := by
  decide

private theorem clawDistFormula_le_walk_length :
    ∀ {u v : Fin 7} (p : subdividedClawGraph.Walk u v), clawDistFormula u v ≤ p.length := by
  intro u v p
  induction p with
  | nil =>
    have hzero : ∀ a : Fin 7, clawDistFormula a a = 0 := by decide
    simp [hzero]
  | @cons a b c hadj q ih =>
    have hstep : clawDistFormula c a ≤ clawDistFormula c b + 1 :=
      clawDistFormula_step c b a hadj.symm
    have hca : clawDistFormula a c = clawDistFormula c a := clawDistFormula_symm a c
    have hcb : clawDistFormula b c = clawDistFormula c b := clawDistFormula_symm b c
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem clawDistFormula_pred_step :
    ∀ u v : Fin 7, u ≠ v →
      ∃ w : Fin 7, subdividedClawAdjBool u w = true ∧
        clawDistFormula w v + 1 = clawDistFormula u v := by
  decide

private theorem exists_walk_of_clawDistFormula :
    ∀ (k : ℕ) (u v : Fin 7), clawDistFormula u v = k →
      ∃ p : subdividedClawGraph.Walk u v, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v hk
    have huv : u = v := by
      revert u v hk
      decide
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro u v hk
    have hne : u ≠ v := by
      rintro rfl
      have hzero : ∀ a : Fin 7, clawDistFormula a a = 0 := by decide
      rw [hzero u] at hk
      omega
    obtain ⟨w, hadj, hstep⟩ := clawDistFormula_pred_step u v hne
    obtain ⟨q, hq⟩ := ih w v (by omega)
    have hadj' : subdividedClawGraph.Adj u w := hadj
    exact ⟨SimpleGraph.Walk.cons hadj' q, by simp [hq]⟩

theorem subdividedClawGraph_connected : subdividedClawGraph.Connected :=
  SimpleGraph.Connected.mk fun u v =>
    let ⟨p, _⟩ := exists_walk_of_clawDistFormula (clawDistFormula u v) u v rfl
    p.reachable

theorem subdividedClawGraph_dist_eq (u v : Fin 7) :
    subdividedClawGraph.dist u v = clawDistFormula u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_of_clawDistFormula (clawDistFormula u v) u v rfl
    simpa [hp] using SimpleGraph.dist_le p
  · obtain ⟨p, _, hp⟩ := subdividedClawGraph_connected.exists_path_of_dist u v
    rw [← hp]
    exact clawDistFormula_le_walk_length p

theorem subdividedClawGraph_isTree : subdividedClawGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨subdividedClawGraph_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    subdividedClawGraph_edgeCard, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `subdividedClawGraph` is a finite lobster (every vertex lies within distance `2` of the
diameter-`4` spine `0 — 1 — 2 — 3 — 5`). -/
def subdividedClawSpine (i : Fin 5) : Fin 7 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | _ => 5

theorem subdividedClawGraph_isLobsterGraph : IsLobsterGraph subdividedClawGraph := by
  refine ⟨subdividedClawGraph_isTree, 4, subdividedClawSpine, ?_, ?_, ?_⟩
  · decide
  · change ∀ i : Fin 4,
      subdividedClawAdjBool (subdividedClawSpine i.castSucc) (subdividedClawSpine i.succ) = true
    decide
  · intro v
    refine ⟨2, ?_⟩
    change subdividedClawGraph.dist v 2 ≤ 2
    rw [subdividedClawGraph_dist_eq]
    revert v
    decide

/-- `subdividedClawGraph` has exact graph diameter `D = 4`. -/
theorem subdividedClawGraph_isGraphDiameter : IsGraphDiameter subdividedClawGraph 4 := by
  refine ⟨⟨0, 5, ?_⟩, ?_⟩
  · rw [subdividedClawGraph_dist_eq]; decide
  · intro u v
    rw [subdividedClawGraph_dist_eq]
    revert u v
    decide

def subdividedClawDegree (u : Fin 7) : ℕ :=
  match u.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 2
  | _ => 1

private theorem subdividedClawGraph_degree_eq (u : Fin 7) :
    (subdividedClawGraph.neighborFinset u).card = subdividedClawDegree u := by
  have hfn : subdividedClawGraph.neighborFinset u =
      Finset.univ.filter (fun v => subdividedClawAdjBool u v = true) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ v, h⟩, fun h => h.2⟩
  rw [hfn]
  revert u
  decide

private theorem subdividedClawGraph_rootEccentricity_zero :
    rootEccentricity subdividedClawGraph 0 = 4 := by
  unfold rootEccentricity
  have hfn : subdividedClawGraph.dist 0 = clawDistFormula 0 :=
    funext (subdividedClawGraph_dist_eq 0)
  rw [hfn]
  decide

private def clawSubtreeTerm (u x : Fin 7) : ℕ :=
  if clawDistFormula 0 x = clawDistFormula 0 u + clawDistFormula u x then
    clawDistFormula u x
  else 0

def subdividedClawSubtreeHeight (u : Fin 7) : ℕ :=
  match u.val with
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | _ => 0

private theorem subdividedClawGraph_subtreeHeight_eq (u : Fin 7) :
    subtreeHeight subdividedClawGraph 0 u = subdividedClawSubtreeHeight u := by
  unfold subtreeHeight
  have hfn : subtreeTerm subdividedClawGraph 0 u = clawSubtreeTerm u := by
    ext x
    simp only [subtreeTerm, inSubtree, subdividedClawGraph_dist_eq, clawSubtreeTerm]
  rw [hfn]
  clear hfn
  revert u
  decide

private theorem subdividedClawGraph_isTreeParent_iff (u v : Fin 7) :
    isTreeParent subdividedClawGraph 0 u v ↔ subdividedClawParentEdge u v = true := by
  unfold isTreeParent
  rw [subdividedClawGraph_dist_eq, subdividedClawGraph_dist_eq]
  change (subdividedClawAdjBool u v = true ∧ clawDistFormula 0 v = clawDistFormula 0 u + 1) ↔
    subdividedClawParentEdge u v = true
  revert u v
  decide

/-- Ordered BFS levels `[0], [1], [2], [3, 4], [5, 6]` of `subdividedClawGraph` from leaf `0`. -/
def subdividedClawLevels : ℕ → List (Fin 7)
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | 3 => [3, 4]
  | 4 => [5, 6]
  | _ => []

/-- Canonical Barrientos–Krop left-layered representation of `subdividedClawGraph` (`d = 4`,
`n = [1, 1, 1, 2, 2]`, `ex = [0, 0, 0, 0, 1]`). -/
def subdividedClawLayered : LeftLayeredRepresentation subdividedClawGraph 4 where
  root := 0
  levels := subdividedClawLevels
  ex := fun ℓ => if ℓ = 4 then 1 else 0
  hpendant_root := ⟨subdividedClawGraph_degree_eq 0, subdividedClawGraph_rootEccentricity_zero⟩
  hlevel_zero := rfl
  hlevel_gt := by
    intro ℓ hℓ
    match ℓ with
    | 0 | 1 | 2 | 3 | 4 => omega
    | _ + 5 => rfl
  hlevel_nonempty := by
    intro ℓ hℓ
    match ℓ with
    | 0 | 1 | 2 | 3 | 4 => decide
    | _ + 5 => omega
  hlevel_nodup := by
    intro ℓ
    match ℓ with
    | 0 | 1 | 2 | 3 | 4 => decide
    | _ + 5 => exact List.nodup_nil
  hmem_iff_dist := by
    intro ℓ v
    rw [subdividedClawGraph_dist_eq]
    match ℓ with
    | 0 | 1 | 2 | 3 | 4 =>
      revert v
      decide
    | n + 5 =>
      simp only [subdividedClawLevels, List.not_mem_nil, false_iff]
      have hle : clawDistFormula 0 v ≤ 4 := by revert v; decide
      omega
  hsibling_order := by
    intro ℓ h1 hle p a b hpa hpb hord
    rw [subdividedClawGraph_isTreeParent_iff] at hpa hpb
    rw [subdividedClawGraph_subtreeHeight_eq, subdividedClawGraph_subtreeHeight_eq,
      subdividedClawGraph_degree_eq, subdividedClawGraph_degree_eq] at hord
    match ℓ with
    | 1 | 2 | 3 | 4 =>
      revert p a b hpa hpb hord
      decide
    | 0 | _ + 5 => omega
  hplanar_order := by
    intro ℓ h1 hle pa pb ca cb hpab hpa hpb
    rw [subdividedClawGraph_isTreeParent_iff] at hpa hpb
    match ℓ with
    | 1 | 2 | 3 | 4 =>
      revert pa pb ca cb hpab hpa hpb
      decide
    | 0 | _ + 5 => omega
  hex_zero := rfl
  hex_gt := by
    intro ℓ hℓ
    have hne : ℓ ≠ 4 := by omega
    simp [hne]
  hex_zero_of_close := by
    intro ℓ h1 hle hclose
    match ℓ with
    | 1 | 2 | 3 => rfl
    | 4 =>
      exfalso
      have h0 := hclose 0 (by decide)
      rw [subdividedClawGraph_dist_eq] at h0
      exact absurd h0 (by decide)
    | 0 | _ + 5 => omega
  hex_first_far := by
    intro ℓ h1 hle k hk hfar _ p hp
    rw [subdividedClawGraph_dist_eq] at hfar
    rw [subdividedClawGraph_isTreeParent_iff] at hp
    match ℓ with
    | 1 | 2 =>
      simp only [subdividedClawLevels, List.length_cons, List.length_nil] at hk
      omega
    | 3 =>
      have hk0 : k = 0 := by
        simp only [subdividedClawLevels, List.length_cons, List.length_nil] at hk
        omega
      subst hk0
      revert hfar
      decide +revert
    | 4 =>
      have hk0 : k = 0 := by
        simp only [subdividedClawLevels, List.length_cons, List.length_nil] at hk
        omega
      subst hk0
      revert p hp
      decide +revert
    | 0 | _ + 5 => omega

/-- Total excess of `subdividedClawLayered` is `ex(T) = 1`, giving span `m + ex(T) = 7 = (3m - D)/2`. -/
theorem subdividedClawLayered_totalExcess_eq : subdividedClawLayered.totalExcess = 1 :=
  rfl

/-- Explicit vertex table `[4], [5], [3], [6, 7], [1, 0]` of Barrientos–Krop's Theorem 2.2 labeling
on `subdividedClawGraph`. -/
def subdividedClawBkLabelExplicit (u : Fin 7) : ℕ :=
  match u.val with
  | 0 => 4
  | 1 => 5
  | 2 => 3
  | 3 => 6
  | 4 => 7
  | 5 => 1
  | _ => 0

theorem subdividedClawLayered_bkLabel_eq (v : Fin 7) :
    subdividedClawLayered.bkLabel v = subdividedClawBkLabelExplicit v := by
  revert v
  decide

/-- Barrientos and Krop's Theorem 2.2 labeling on `subdividedClawGraph` is a valid range-relaxed
graceful labeling of span `7 = 6 + 1 = (3 * 6 - 4) / 2` with edge differences `{1, 2, 3, 4, 5, 7}`. -/
theorem subdividedClawBkLabel_isRangeRelaxedGraceful :
    IsRangeRelaxedGraceful subdividedClawGraph 7 subdividedClawLayered.bkLabel := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · have hdec : ∀ u₁ v₁ u₂ v₂ : Fin 7,
        subdividedClawAdjBool u₁ v₁ = true →
        subdividedClawAdjBool u₂ v₂ = true →
        Nat.dist (subdividedClawLayered.bkLabel u₁) (subdividedClawLayered.bkLabel v₁) =
          Nat.dist (subdividedClawLayered.bkLabel u₂) (subdividedClawLayered.bkLabel v₂) →
        (s(u₁, v₁) : Sym2 (Fin 7)) = s(u₂, v₂) := by
      decide
    intro e₁ h₁ e₂ h₂ hEq
    rcases e₁ with ⟨u₁, v₁⟩
    rcases e₂ with ⟨u₂, v₂⟩
    exact hdec u₁ v₁ u₂ v₂ h₁ h₂ hEq

/-- Moreover, Barrientos and Krop's labeling on `subdividedClawGraph` is bipartite-separated
(α-like) at threshold `4`: every edge joins `{0, 1, 3, 4}` to `{5, 6, 7}`. -/
theorem subdividedClawBkLabel_bipartite_separated :
    ∀ ⦃u v : Fin 7⦄, subdividedClawGraph.Adj u v →
      (subdividedClawLayered.bkLabel u ≤ 4 ∧ 4 < subdividedClawLayered.bkLabel v) ∨
        (subdividedClawLayered.bkLabel v ≤ 4 ∧ 4 < subdividedClawLayered.bkLabel u) := by
  change ∀ u v : Fin 7, subdividedClawAdjBool u v = true → _
  decide

private theorem not_host_adj_of_three_step_path
    {W : Type*} {H : SimpleGraph W} (hH_tree : H.IsTree)
    {ι : Fin 7 → W} (hι_inj : Function.Injective ι)
    (hι_adj : ∀ ⦃u v : Fin 7⦄, subdividedClawGraph.Adj u v → H.Adj (ι u) (ι v))
    {a c d b : Fin 7}
    (hac : subdividedClawGraph.Adj a c) (hcd : subdividedClawGraph.Adj c d)
    (hdb : subdividedClawGraph.Adj d b)
    (hnodup : ([a, c, d, b] : List (Fin 7)).Nodup) :
    ¬ H.Adj (ι a) (ι b) := by
  intro hab
  let pShort : H.Walk (ι a) (ι b) := SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil
  have hpShort : pShort.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simpa [pShort] using hab.ne
  let pLong : H.Walk (ι a) (ι b) :=
    SimpleGraph.Walk.cons (hι_adj hac)
      (SimpleGraph.Walk.cons (hι_adj hcd)
        (SimpleGraph.Walk.cons (hι_adj hdb) SimpleGraph.Walk.nil))
  have hpLong : pLong.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hsupp : pLong.support = ([a, c, d, b] : List (Fin 7)).map ι := rfl
    rw [hsupp]
    exact hnodup.map hι_inj
  have heq : pShort = pLong := (hH_tree.existsUnique_path (ι a) (ι b)).unique hpShort hpLong
  have hlen : pShort.length = pLong.length := congrArg SimpleGraph.Walk.length heq
  simp [pShort, pLong] at hlen

/-- **Counterexample to Prescribed-Label Barrientos–Krop Graceful Supertree Completion
(Okechukwu `arXiv:2611.01340v1`, §5, p. 9)**:
On the subdivided three-leaf star `subdividedClawGraph` (`m = 6`, `D = 4`, `m + ex(T) =
(3m - D) / 2 = 7`), no graceful supertree of size `7` contains `subdividedClawGraph` while
preserving Barrientos and Krop's prescribed vertex labels `subdividedClawLayered.bkLabel`. -/
theorem not_hasPrescribedGracefulSupertreeOfSize_subdividedClaw :
    ¬ HasPrescribedGracefulSupertreeOfSize subdividedClawGraph 7 subdividedClawLayered.bkLabel := by
  rintro ⟨W, _, _, H, _, hH_tree, hcardW, ι, F, hι_inj, hι_adj, hF, hpresc⟩
  have hcard_eq := (SimpleGraph.isTree_iff_connected_and_card.mp hH_tree).2
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    Nat.card_eq_fintype_card, hcardW] at hcard_eq
  have hH_edges : H.edgeFinset.card = 7 := by omega
  obtain ⟨w₁, w₂, hw_adj, hw_diff⟩ :=
    mem_image_edgeLabelDiff_of_isGracefulLabeling hH_edges hF (d := 6) (by omega) (by omega)
  have hw₁_lt : (F w₁).val < 8 := (F w₁).isLt
  have hw₂_lt : (F w₂).val < 8 := (F w₂).isLt
  have hF3 : (F (ι 3)).val = 6 := hpresc 3
  have hF4 : (F (ι 4)).val = 7 := hpresc 4
  have hF5 : (F (ι 5)).val = 1 := hpresc 5
  have hF6 : (F (ι 6)).val = 0 := hpresc 6
  have hno_36 : ¬ H.Adj (ι 3) (ι 6) :=
    not_host_adj_of_three_step_path hH_tree hι_inj hι_adj
      (c := 2) (d := 4) (by decide) (by decide) (by decide) (by decide)
  have hno_45 : ¬ H.Adj (ι 4) (ι 5) :=
    not_host_adj_of_three_step_path hH_tree hι_inj hι_adj
      (c := 2) (d := 3) (by decide) (by decide) (by decide) (by decide)
  have hcases :
      ((F w₁).val = 0 ∧ (F w₂).val = 6) ∨
      ((F w₁).val = 6 ∧ (F w₂).val = 0) ∨
      ((F w₁).val = 1 ∧ (F w₂).val = 7) ∨
      ((F w₁).val = 7 ∧ (F w₂).val = 1) := by
    simp only [Nat.dist] at hw_diff
    omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hw1_eq : w₁ = ι 6 := hF.1.1 (Fin.ext (h1.trans hF6.symm))
    have hw2_eq : w₂ = ι 3 := hF.1.1 (Fin.ext (h2.trans hF3.symm))
    rw [hw1_eq, hw2_eq] at hw_adj
    exact hno_36 hw_adj.symm
  · have hw1_eq : w₁ = ι 3 := hF.1.1 (Fin.ext (h1.trans hF3.symm))
    have hw2_eq : w₂ = ι 6 := hF.1.1 (Fin.ext (h2.trans hF6.symm))
    rw [hw1_eq, hw2_eq] at hw_adj
    exact hno_36 hw_adj
  · have hw1_eq : w₁ = ι 5 := hF.1.1 (Fin.ext (h1.trans hF5.symm))
    have hw2_eq : w₂ = ι 4 := hF.1.1 (Fin.ext (h2.trans hF4.symm))
    rw [hw1_eq, hw2_eq] at hw_adj
    exact hno_45 hw_adj.symm
  · have hw1_eq : w₁ = ι 4 := hF.1.1 (Fin.ext (h1.trans hF4.symm))
    have hw2_eq : w₂ = ι 5 := hF.1.1 (Fin.ext (h2.trans hF5.symm))
    rw [hw1_eq, hw2_eq] at hw_adj
    exact hno_45 hw_adj

end SubdividedClawCounterexample

end TruthMines.GracefulSupertreeLeafCompression
