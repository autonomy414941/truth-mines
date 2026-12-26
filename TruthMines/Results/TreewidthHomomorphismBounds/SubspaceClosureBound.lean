module

public import Mathlib.Data.Fintype.Pi
public import TruthMines.Results.TreewidthHomomorphismBounds.Defs
public import TruthMines.Results.TreewidthHomomorphismBounds.CStarSequenceBound

/-!
# Direct `C*`-Subspace Closure Bypass and `log n`-Free Witness-Order Upper Bounds (`2^{O_k(n^{k-1})}`)

Establishes the `log n`-free `k^{12 n^{k-1}} = 2^{(12 log₂ k) n^{k-1}} = 2^{O_k(n^{k-1})}` upper bound
(and `2^{12 n} = 2^{O(n)}` at `k = 2`) on the minimum order `|V(H)|` of a witnessing graph `H` of
treewidth at most `k` (`k ≥ 2`) separating two `k`-WL-distinguishable vertex-colored or uncolored
finite simple graphs `G₁, G₂` of order at most `n`.

### Key Idea: Combining Linear Homomorphism-Tensor Span Closure with `C*`-Algebra Squaring

Prior witness-order upper bounds take two distinct approaches:
* **Tim Seppelt** (*MFCS 2024*, LIPIcs vol. 306, Art. 82, Theorem 13) stabilizes linear spans of
  `(k + 1)`-labelled homomorphism tensors in `ℝ^{V₁^{k+1} ∪ V₂^{k+1}}` across states of a finite
  `(k + 1)`-recognizability index `C` (depending only on `k`), giving
  `max{(k + 1)^{2 C n^{k+1}}, 2 C n^{k+1}} = 2^{O_k(n^{k+1})}`. Working directly with linear spans
  avoids any `n`-dependent base, but bounding stabilization by ambient dimension `2 C n^{k+1}` incurs
  two extra powers of `n` in the exponent.
* **Radu Curticapean, Mingjun Liu, Daniel Neuen, and Tim Seppelt** (`lax-119563`, draft, Nov. 2026)
  factor witness construction through the `O_k(n^{k-1})` combinatorial `k`-WL stabilization bound of
  Simon Döring and Daniel Neuen (`arXiv:2609.17364`, Sept. 2026), applying polynomial interpolation
  (`Lax119563.WitnessFromRounds`, with recursion `ν_{r+1} = (M - 1)(1 + k ν_r)` over
  `M = |V₁|^k + |V₂|^k ≤ 2 n^k`) to recover `{0, 1}` color-class indicators at **every intermediate
  round**, which multiplies witness order by `Θ_k(n^k)` per round and incurs the `log n` factor in
  `2^{O_k(n^{k-1} log n)}`.

Instead of interpolating multiplicity indicators at intermediate rounds or relying on raw ambient
dimension, we evolve a chain of `ℂ`-linear subspaces
`W(0) ⊂ W(1) ⊂ ⋯ ⊂ W(ℓ) ⊆ ℂ^{(Fin k → V₁) ⊕ (Fin k → V₂)}` realized by `ℂ`-linear combinations of
`k`-rooted width-`≤ k` colored graphs of unlabelled vertex count at most `U(s)`
(`U(0) = U(1) = 0`, `U(s + 1) = k · U(s) + 1`, so `k + U(s) ≤ k^s` with **no `n` in the base**):

1. Each step `W(s) ↦ W(s + 1)` closes simultaneously under pointwise (Hadamard) gluing (`uCount ≤ 2 U`),
   2D slice matrix multiplication on the last two coordinates `(k - 2, k - 1)` (`uCount ≤ 2 U + 1`),
   `k`-ary neighbor aggregation `T(f₀, …, f_{k-1})` (`uCount ≤ k U + 1`), and last-two-coordinate
   conjugate transposition (`uCount ≤ U`).
2. Under currying `(Fin k → V₁) ⊕ (Fin k → V₂) ≃ Prefix × Fin m₀ × Fin m₀` (`|Prefix| = 2 m₀^{k-2}`),
   `W(0), …, W(ℓ)` up to the first stabilization step `W(ℓ + 1) = W(ℓ)` forms a strict `*-`subspace
   squaring sequence (`IsStarSubspaceSeq`) in the finite-dimensional `C*`-algebra
   `Fin (2 m₀^{k-2}) → Matrix (Fin m₀) (Fin m₀) ℂ`. By `starLambda_pi_add_one_le` and
   `starLambda_matrix_le` (`CStarSequenceBound.lean`), `ℓ ≤ 12 m₀^{k-1} - 11 ≤ 12 n^{k-1} - 11`.
3. Only **after** stabilization `W(ℓ + 1) = W(ℓ)` — where `W(ℓ)` is already a unital commutative
   Hadamard subalgebra closed under `T` — arbitrary-degree univariate Lagrange polynomials recover
   every round-`t` `k`-WL color indicator inside `W(ℓ)` at **zero** additional cost in `ℓ` or `U(ℓ)`.
   Linearity of `homCount(·, G₁) - homCount(·, G₂)` then extracts a single witnessing graph of
   treewidth `≤ k` and order `≤ k + U(ℓ) ≤ k^ℓ ≤ k^{12 n^{k-1}}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TreewidthHomomorphismBounds

/-! ## 1. Tree-Bridging Helper and Rooted Bounded-Treewidth Graphs -/

def bridgeTreeSB {N₁ N₂ : Type*} (T₁ : SimpleGraph N₁) (T₂ : SimpleGraph N₂)
    (r₁ : N₁) (r₂ : N₂) : SimpleGraph (N₁ ⊕ N₂) where
  Adj
    | Sum.inl a, Sum.inl b => T₁.Adj a b
    | Sum.inr c, Sum.inr d => T₂.Adj c d
    | Sum.inl a, Sum.inr c => a = r₁ ∧ c = r₂
    | Sum.inr c, Sum.inl a => c = r₂ ∧ a = r₁
  symm := ⟨by
    rintro (a | c) (b | d) h
    · exact h.symm
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | c) h
    · exact T₁.loopless.irrefl a h
    · exact T₂.loopless.irrefl c h⟩

lemma bridgeTreeSB_isTree {N₁ N₂ : Type*} [Fintype N₁] [Fintype N₂]
    (T₁ : SimpleGraph N₁) (T₂ : SimpleGraph N₂)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : N₁) (r₂ : N₂) :
    (bridgeTreeSB T₁ T₂ r₁ r₂).IsTree := by
  classical
  let T := bridgeTreeSB T₁ T₂ r₁ r₂
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hConn : T.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl r₁, ?_⟩
    let hom1 : T₁ →g T := ⟨Sum.inl, fun h => h⟩
    let hom2 : T₂ →g T := ⟨Sum.inr, fun h => h⟩
    rintro (x | y)
    · exact (((hT₁.existsUnique_path r₁ x).choose).map hom1).reachable
    · have hBridge : T.Reachable (Sum.inl r₁) (Sum.inr r₂) :=
        SimpleGraph.Adj.reachable ⟨rfl, rfl⟩
      exact hBridge.trans ((((hT₂.existsUnique_path r₂ y).choose).map hom2).reachable)
  refine ⟨hConn, ?_⟩
  have hCard1 := hT₁.card_edgeFinset
  have hCard2 := hT₂.card_edgeFinset
  let emb1 : Sym2 N₁ ↪ Sym2 (N₁ ⊕ N₂) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let emb2 : Sym2 N₂ ↪ Sym2 (N₁ ⊕ N₂) :=
    ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  let E1 : Finset (Sym2 (N₁ ⊕ N₂)) := T₁.edgeFinset.map emb1
  let E2 : Finset (Sym2 (N₁ ⊕ N₂)) := T₂.edgeFinset.map emb2
  let Eb : Finset (Sym2 (N₁ ⊕ N₂)) := {s(Sum.inl r₁, Sum.inr r₂)}
  have hEqE : T.edgeFinset = (E1 ∪ E2) ∪ Eb := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, E1, E2, Eb,
          Finset.mem_union, Finset.mem_map, Finset.mem_singleton]
        cases u <;> cases v
        · constructor
          · intro h; exact Or.inl (Or.inl ⟨s(_, _), h, rfl⟩)
          · rintro ((⟨e0, he0, hEq0⟩ | ⟨e0, _, hEq0⟩) | hEqB)
            · induction e0 using Sym2.ind with
              | _ a' b' =>
                  rw [SimpleGraph.mem_edgeSet] at he0
                  rcases Sym2.eq_iff.mp (Sym2.map.injective Sum.inl_injective hEq0) with
                    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact he0
                  · exact he0.symm
            · induction e0 using Sym2.ind with
              | _ c' d' =>
                  change s(Sum.inr c', Sum.inr d') = s(Sum.inl _, Sum.inl _) at hEq0
                  simp [Sym2.eq] at hEq0
            · simp [Sym2.eq] at hEqB
        · constructor
          · rintro ⟨rfl, rfl⟩; exact Or.inr rfl
          · rintro ((⟨e0, _, hEq0⟩ | ⟨e0, _, hEq0⟩) | hEqB)
            · induction e0 using Sym2.ind with
              | _ a' b' =>
                  change s(Sum.inl a', Sum.inl b') = s(Sum.inl _, Sum.inr _) at hEq0
                  simp [Sym2.eq] at hEq0
            · induction e0 using Sym2.ind with
              | _ c' d' =>
                  change s(Sum.inr c', Sum.inr d') = s(Sum.inl _, Sum.inr _) at hEq0
                  simp [Sym2.eq] at hEq0
            · simp [Sym2.eq] at hEqB; exact hEqB
        · constructor
          · rintro ⟨rfl, rfl⟩; exact Or.inr Sym2.eq_swap
          · rintro ((⟨e0, _, hEq0⟩ | ⟨e0, _, hEq0⟩) | hEqB)
            · induction e0 using Sym2.ind with
              | _ a' b' =>
                  change s(Sum.inl a', Sum.inl b') = s(Sum.inr _, Sum.inl _) at hEq0
                  simp [Sym2.eq] at hEq0
            · induction e0 using Sym2.ind with
              | _ c' d' =>
                  change s(Sum.inr c', Sum.inr d') = s(Sum.inr _, Sum.inl _) at hEq0
                  simp [Sym2.eq] at hEq0
            · simp [Sym2.eq] at hEqB; exact ⟨hEqB.1, hEqB.2⟩
        · constructor
          · intro h; exact Or.inl (Or.inr ⟨s(_, _), h, rfl⟩)
          · rintro ((⟨e0, _, hEq0⟩ | ⟨e0, he0, hEq0⟩) | hEqB)
            · induction e0 using Sym2.ind with
              | _ a' b' =>
                  change s(Sum.inl a', Sum.inl b') = s(Sum.inr _, Sum.inr _) at hEq0
                  simp [Sym2.eq] at hEq0
            · induction e0 using Sym2.ind with
              | _ c' d' =>
                  rw [SimpleGraph.mem_edgeSet] at he0
                  rcases Sym2.eq_iff.mp (Sym2.map.injective Sum.inr_injective hEq0) with
                    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact he0
                  · exact he0.symm
            · simp [Sym2.eq] at hEqB
  have hDisj12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨e1, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨e2, _, hEq⟩
    induction e1 using Sym2.ind with
    | _ a b =>
        induction e2 using Sym2.ind with
        | _ c d =>
            change s(Sum.inr c, Sum.inr d) = s(Sum.inl a, Sum.inl b) at hEq
            simp [Sym2.eq] at hEq
  have hDisjB : Disjoint (E1 ∪ E2) Eb := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union]
    rintro (hx1 | hx2)
    · rcases Finset.mem_map.mp hx1 with ⟨e1, _, hEq⟩
      induction e1 using Sym2.ind with
      | _ a b =>
          change s(Sum.inl a, Sum.inl b) = s(Sum.inl r₁, Sum.inr r₂) at hEq
          simp [Sym2.eq] at hEq
    · rcases Finset.mem_map.mp hx2 with ⟨e2, _, hEq⟩
      induction e2 using Sym2.ind with
      | _ c d =>
          change s(Sum.inr c, Sum.inr d) = s(Sum.inl r₁, Sum.inr r₂) at hEq
          simp [Sym2.eq] at hEq
  have hCardE : T.edgeFinset.card = T₁.edgeFinset.card + T₂.edgeFinset.card + 1 := by
    rw [hEqE, Finset.card_union_of_disjoint hDisjB, Finset.card_union_of_disjoint hDisj12]
    simp [E1, E2, Eb]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    hCardE, Fintype.card_sum]
  omega

lemma unit_bot_isTreeSB : (⊥ : SimpleGraph Unit).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨(), fun u => by cases u; exact SimpleGraph.Reachable.refl ()⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp

/-- An `m`-labelled vertex-colored finite simple graph equipped with a width-`≤ k` tree
decomposition whose root bag contains all `m` boundary labels. -/
structure ColoredRootedTWGraph (k m : ℕ) where
  order : ℕ
  graph : SimpleGraph (Fin order)
  vcol : Fin order → ℕ
  label : Fin m → Fin order
  decomp : TreeDecomposition k graph
  root : decomp.Node
  label_mem_root : ∀ i : Fin m, label i ∈ decomp.bag root

/-- Underlying `ColoredGraph (Fin F.order)` of a `ColoredRootedTWGraph`. -/
def ColoredRootedTWGraph.toColoredGraph {k m : ℕ} (F : ColoredRootedTWGraph k m) :
    ColoredGraph (Fin F.order) :=
  ⟨F.graph, F.vcol⟩

/-- Number of unlabelled internal vertices (`v ∉ range label`) in `F`. -/
def ColoredRootedTWGraph.uCount {k m : ℕ} (F : ColoredRootedTWGraph k m) : ℕ :=
  (Finset.univ.filter (fun v : Fin F.order => ∀ i : Fin m, F.label i ≠ v)).card

lemma ColoredRootedTWGraph.order_le_add_uCount {k m : ℕ} (F : ColoredRootedTWGraph k m) :
    F.order ≤ m + F.uCount := by
  have hCov : (Finset.univ : Finset (Fin F.order)) ⊆
      Finset.univ.image F.label ∪
        Finset.univ.filter (fun v : Fin F.order => ∀ i : Fin m, F.label i ≠ v) := by
    intro v _
    by_cases hEx : ∃ i : Fin m, F.label i = v
    · rcases hEx with ⟨i, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem F.label (Finset.mem_univ i))
    · push Not at hEx
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEx⟩)
  calc
    F.order = (Finset.univ : Finset (Fin F.order)).card := by simp
    _ ≤ (Finset.univ.image F.label ∪
          Finset.univ.filter (fun v : Fin F.order => ∀ i : Fin m, F.label i ≠ v)).card :=
        Finset.card_le_card hCov
    _ ≤ (Finset.univ.image F.label).card + F.uCount := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin m)).card + F.uCount :=
        Nat.add_le_add_right Finset.card_image_le _
    _ = m + F.uCount := by simp

lemma ColoredRootedTWGraph.hasTreewidthAtMost {k m : ℕ} (F : ColoredRootedTWGraph k m) :
    HasTreewidthAtMost k F.graph :=
  ⟨F.decomp⟩

/-- Number of color- and label-preserving graph homomorphisms `φ : F.graph →g G.graph`. -/
noncomputable def coloredHomEval {k m : ℕ} (F : ColoredRootedTWGraph k m)
    {V : Type*} [Fintype V] (G : ColoredGraph V) (w : Fin m → V) : ℕ :=
  Nat.card {φ : F.graph →g G.graph // (∀ u : Fin F.order, G.color (φ u) = F.vcol u) ∧
    (φ : Fin F.order → V) ∘ F.label = w}

lemma sum_coloredHomEval_eq_coloredHomCount {k m : ℕ} (F : ColoredRootedTWGraph k m)
    {V : Type*} [Fintype V] (G : ColoredGraph V) :
    (∑ w : Fin m → V, coloredHomEval F G w) = coloredHomCount F.toColoredGraph G := by
  classical
  have hPt : ∀ w : Fin m → V,
      coloredHomEval F G w =
        Fintype.card {φ : F.graph →g G.graph //
          (∀ u : Fin F.order, G.color (φ u) = F.vcol u) ∧
            (φ : Fin F.order → V) ∘ F.label = w} := by
    intro w
    unfold coloredHomEval
    rw [Fintype.card_eq_nat_card]
  simp_rw [hPt]
  rw [← Fintype.card_sigma, Fintype.card_eq_nat_card]
  unfold coloredHomCount ColoredRootedTWGraph.toColoredGraph
  exact Nat.card_congr
    { toFun := fun ⟨_, ⟨φ, hcol, _⟩⟩ => ⟨φ, hcol⟩
      invFun := fun ⟨φ, hcol⟩ => ⟨(φ : Fin F.order → V) ∘ F.label, ⟨φ, hcol, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, h⟩⟩ => by subst h; rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Permute the `m` boundary labels of `F` by `π.symm` so evaluation composes `w` with `π`. -/
def permuteLabels {k m : ℕ} (π : Equiv.Perm (Fin m)) (F : ColoredRootedTWGraph k m) :
    ColoredRootedTWGraph k m where
  order := F.order
  graph := F.graph
  vcol := F.vcol
  label := F.label ∘ π.symm
  decomp := F.decomp
  root := F.root
  label_mem_root := fun i => F.label_mem_root (π.symm i)

lemma permuteLabels_uCount {k m : ℕ} (π : Equiv.Perm (Fin m)) (F : ColoredRootedTWGraph k m) :
    (permuteLabels π F).uCount = F.uCount := by
  unfold ColoredRootedTWGraph.uCount permuteLabels
  dsimp only
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun h i => by simpa using h (π i), fun h i => h (π.symm i)⟩

lemma permuteLabels_homEval {k m : ℕ} (π : Equiv.Perm (Fin m)) (F : ColoredRootedTWGraph k m)
    {V : Type*} [Fintype V] (G : ColoredGraph V) (w : Fin m → V) :
    coloredHomEval (permuteLabels π F) G w = coloredHomEval F G (w ∘ π) := by
  unfold coloredHomEval permuteLabels
  dsimp only
  refine Nat.card_congr (Equiv.subtypeEquivRight fun φ => and_congr_right fun _ => ?_)
  constructor
  · intro h; funext i
    have hi := congrFun h (π i)
    dsimp only [Function.comp_apply] at hi ⊢
    rw [π.symm_apply_apply] at hi
    exact hi
  · intro h; funext i
    have hi := congrFun h (π.symm i)
    dsimp only [Function.comp_apply] at hi ⊢
    rw [π.apply_symm_apply] at hi
    exact hi

/-! ### 1a. Loopless Color-Compatible Pushout Gluing (`glueColoredRooted`) -/

def glueRelSB {N₁ N₂ m : ℕ} (u₁ : Fin m → Fin N₁) (u₂ : Fin m → Fin N₂) :
    (Fin N₁ ⊕ Fin N₂) → (Fin N₁ ⊕ Fin N₂) → Prop :=
  fun s₁ s₂ => ∃ a : Fin m, s₁ = Sum.inl (u₁ a) ∧ s₂ = Sum.inr (u₂ a)

lemma glueEqvGen_endpoints_labelledSB {N₁ N₂ m : ℕ}
    {u₁ : Fin m → Fin N₁} {u₂ : Fin m → Fin N₂}
    {s₁ s₂ : Fin N₁ ⊕ Fin N₂}
    (h : Relation.EqvGen (glueRelSB u₁ u₂) s₁ s₂) (hne : s₁ ≠ s₂) :
    ((∃ a : Fin m, s₁ = Sum.inl (u₁ a)) ∨ (∃ a : Fin m, s₁ = Sum.inr (u₂ a))) ∧
    ((∃ a : Fin m, s₂ = Sum.inl (u₁ a)) ∨ (∃ a : Fin m, s₂ = Sum.inr (u₂ a))) := by
  induction h with
  | rel _ _ hRel =>
      rcases hRel with ⟨a, rfl, rfl⟩
      exact ⟨Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩⟩
  | refl _ => exact False.elim (hne rfl)
  | symm x y _ ih =>
      have hxy : x ≠ y := fun hEq => hne hEq.symm
      exact ⟨(ih hxy).2, (ih hxy).1⟩
  | trans x y z _ _ ih₁ ih₂ =>
      by_cases hxy : x = y
      · subst hxy; exact ih₂ hne
      · by_cases hyz : y = z
        · subst hyz; exact ih₁ hne
        · exact ⟨(ih₁ hxy).1, (ih₂ hyz).2⟩

/-- Loopless, color-compatible pushout gluing of two `m`-labelled width-`≤ k` colored rooted
graphs along their `m` boundary labels. Returns `none` if identifying the boundary labels either
merges endpoints of an edge (creating a self-loop) or merges two vertices of different colors. -/
noncomputable def glueColoredRooted {k m : ℕ} (F₁ F₂ : ColoredRootedTWGraph k m) :
    Option (ColoredRootedTWGraph k m) := by
  classical
  let S : Setoid (Fin F₁.order ⊕ Fin F₂.order) :=
    Relation.EqvGen.setoid (glueRelSB F₁.label F₂.label)
  let Q := Quotient S
  let q₁ : Fin F₁.order → Q := fun x => @Quotient.mk _ S (Sum.inl x)
  let q₂ : Fin F₂.order → Q := fun y => @Quotient.mk _ S (Sum.inr y)
  let uQ : Fin m → Q := fun a => q₁ (F₁.label a)
  let cSum : Fin F₁.order ⊕ Fin F₂.order → ℕ := Sum.elim F₁.vcol F₂.vcol
  by_cases hBad :
      ((∃ x y : Fin F₁.order, F₁.graph.Adj x y ∧ q₁ x = q₁ y) ∨
       (∃ x y : Fin F₂.order, F₂.graph.Adj x y ∧ q₂ x = q₂ y)) ∨
      (∃ s₁ s₂ : Fin F₁.order ⊕ Fin F₂.order,
        @Quotient.mk _ S s₁ = @Quotient.mk _ S s₂ ∧ cSum s₁ ≠ cSum s₂)
  · exact none
  · have hNoLoop :
        ¬ ((∃ x y : Fin F₁.order, F₁.graph.Adj x y ∧ q₁ x = q₁ y) ∨
           (∃ x y : Fin F₂.order, F₂.graph.Adj x y ∧ q₂ x = q₂ y)) :=
      fun h => hBad (Or.inl h)
    have hColResp : ∀ s₁ s₂ : Fin F₁.order ⊕ Fin F₂.order,
        @Setoid.r _ S s₁ s₂ → cSum s₁ = cSum s₂ := by
      intro s₁ s₂ hRel
      by_contra hNe
      exact hBad (Or.inr ⟨s₁, s₂, @Quotient.sound _ S _ _ hRel, hNe⟩)
    let colQ : Q → ℕ := fun z => @Quotient.liftOn _ _ S z cSum hColResp
    let GQ : SimpleGraph Q :=
      { Adj := fun z₁ z₂ =>
          (∃ x y : Fin F₁.order, F₁.graph.Adj x y ∧ q₁ x = z₁ ∧ q₁ y = z₂) ∨
          (∃ x y : Fin F₂.order, F₂.graph.Adj x y ∧ q₂ x = z₁ ∧ q₂ y = z₂)
        symm := ⟨by
          rintro z₁ z₂ (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
          · exact Or.inl ⟨y, x, hxy.symm, rfl, rfl⟩
          · exact Or.inr ⟨y, x, hxy.symm, rfl, rfl⟩⟩
        loopless := ⟨by
          rintro z (⟨x, y, hxy, h1, h2⟩ | ⟨x, y, hxy, h1, h2⟩)
          · exact hNoLoop (Or.inl ⟨x, y, hxy, h1.trans h2.symm⟩)
          · exact hNoLoop (Or.inr ⟨x, y, hxy, h1.trans h2.symm⟩)⟩ }
    have hqEq : ∀ a : Fin m, q₁ (F₁.label a) = q₂ (F₂.label a) :=
      fun a => @Quotient.sound _ S _ _ (Relation.EqvGen.rel _ _ ⟨a, rfl, rfl⟩)
    let Tjoin := bridgeTreeSB F₁.decomp.tree F₂.decomp.tree F₁.root F₂.root
    let bagQ : F₁.decomp.Node ⊕ F₂.decomp.Node → Finset Q
      | Sum.inl t₁ => (F₁.decomp.bag t₁).image q₁
      | Sum.inr t₂ => (F₂.decomp.bag t₂).image q₂
    have hBagConn : ∀ z : Q, (Tjoin.induce {node | z ∈ bagQ node}).Connected := by
      intro z
      by_cases hzLbl : z ∈ Finset.univ.image uQ
      · rcases Finset.mem_image.mp hzLbl with ⟨a₀, _, ha₀⟩
        have hRoot1 : z ∈ bagQ (Sum.inl F₁.root) := by
          rw [← ha₀]
          exact Finset.mem_image_of_mem q₁ (F₁.label_mem_root a₀)
        have hRoot2 : z ∈ bagQ (Sum.inr F₂.root) := by
          rw [← ha₀]; dsimp [uQ]; rw [hqEq a₀]
          exact Finset.mem_image_of_mem q₂ (F₂.label_mem_root a₀)
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨Sum.inl F₁.root, hRoot1⟩, ?_⟩
        rintro ⟨t₁ | t₂, htMem⟩
        · rcases Finset.mem_image.mp htMem with ⟨x, hxBag, hqx⟩
          have hxLbl : ∃ a : Fin m, x = F₁.label a := by
            have hEqQ : @Quotient.mk _ S (Sum.inl x) =
                @Quotient.mk _ S (Sum.inr (F₂.label a₀)) := by
              change q₁ x = q₂ (F₂.label a₀)
              rw [hqx, ← ha₀, ← hqEq a₀]
            have hRel := @Quotient.exact _ S _ _ hEqQ
            rcases (glueEqvGen_endpoints_labelledSB hRel (by simp)).1 with
              (⟨a, haEq⟩ | ⟨a, haEq⟩)
            · exact ⟨a, Sum.inl.inj haEq⟩
            · simp at haEq
          rcases hxLbl with ⟨a, rfl⟩
          have hxRoot : F₁.label a ∈ F₁.decomp.bag F₁.root := F₁.label_mem_root a
          let S₁ : Set F₁.decomp.Node := {t | F₁.label a ∈ F₁.decomp.bag t}
          let hom1 : F₁.decomp.tree.induce S₁ →g Tjoin.induce {node | z ∈ bagQ node} :=
            { toFun := fun ⟨t, ht⟩ =>
                ⟨Sum.inl t, by dsimp [bagQ]; rw [← hqx]; exact Finset.mem_image_of_mem q₁ ht⟩
              map_rel' := fun h => h }
          exact ((F₁.decomp.bag_connected (F₁.label a)).preconnected
            ⟨F₁.root, hxRoot⟩ ⟨t₁, hxBag⟩).map hom1
        · rcases Finset.mem_image.mp htMem with ⟨y, hyBag, hqy⟩
          have hyLbl : ∃ a : Fin m, y = F₂.label a := by
            have hEqQ : @Quotient.mk _ S (Sum.inr y) =
                @Quotient.mk _ S (Sum.inl (F₁.label a₀)) := by
              change q₂ y = q₁ (F₁.label a₀)
              rw [hqy, ← ha₀]
            have hRel := @Quotient.exact _ S _ _ hEqQ
            rcases (glueEqvGen_endpoints_labelledSB hRel (by simp)).1 with
              (⟨a, haEq⟩ | ⟨a, haEq⟩)
            · simp at haEq
            · exact ⟨a, Sum.inr.inj haEq⟩
          rcases hyLbl with ⟨a, rfl⟩
          have hyRoot : F₂.label a ∈ F₂.decomp.bag F₂.root := F₂.label_mem_root a
          let S₂ : Set F₂.decomp.Node := {t | F₂.label a ∈ F₂.decomp.bag t}
          let hom2 : F₂.decomp.tree.induce S₂ →g Tjoin.induce {node | z ∈ bagQ node} :=
            { toFun := fun ⟨t, ht⟩ =>
                ⟨Sum.inr t, by dsimp [bagQ]; rw [← hqy]; exact Finset.mem_image_of_mem q₂ ht⟩
              map_rel' := fun h => h }
          have hBridge : (Tjoin.induce {node | z ∈ bagQ node}).Reachable
              ⟨Sum.inl F₁.root, hRoot1⟩ ⟨Sum.inr F₂.root, hRoot2⟩ :=
            SimpleGraph.Adj.reachable ⟨rfl, rfl⟩
          exact hBridge.trans (((F₂.decomp.bag_connected (F₂.label a)).preconnected
            ⟨F₂.root, hyRoot⟩ ⟨t₂, hyBag⟩).map hom2)
      · rcases Quotient.exists_rep z with ⟨x₀ | y₀, hRep⟩
        · have hSingleton : ∀ s : Fin F₁.order ⊕ Fin F₂.order,
              @Quotient.mk _ S s = z → s = Sum.inl x₀ := by
            intro s hs
            by_contra hNe
            have hRel := @Quotient.exact _ S _ _ (hs.trans hRep.symm)
            rcases (glueEqvGen_endpoints_labelledSB hRel hNe).2 with (⟨a, ha⟩ | ⟨a, ha⟩)
            · apply hzLbl
              rw [← hRep, Sum.inl.inj ha]
              exact Finset.mem_image_of_mem uQ (Finset.mem_univ a)
            · simp at ha
          obtain ⟨t₀, ht₀⟩ := F₁.decomp.vertex_mem x₀
          have hzT₀ : z ∈ bagQ (Sum.inl t₀) := by
            rw [← hRep]; exact Finset.mem_image_of_mem q₁ ht₀
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨⟨Sum.inl t₀, hzT₀⟩, ?_⟩
          rintro ⟨t₁ | t₂, htMem⟩
          · rcases Finset.mem_image.mp htMem with ⟨x, hxBag, hqx⟩
            have hxEq : x = x₀ := Sum.inl.inj (hSingleton (Sum.inl x) hqx)
            subst hxEq
            let S₁ : Set F₁.decomp.Node := {t | x ∈ F₁.decomp.bag t}
            let hom1 : F₁.decomp.tree.induce S₁ →g Tjoin.induce {node | z ∈ bagQ node} :=
              { toFun := fun ⟨t, ht⟩ =>
                  ⟨Sum.inl t, by rw [← hRep]; exact Finset.mem_image_of_mem q₁ ht⟩
                map_rel' := fun h => h }
            exact ((F₁.decomp.bag_connected x).preconnected ⟨t₀, ht₀⟩ ⟨t₁, hxBag⟩).map hom1
          · rcases Finset.mem_image.mp htMem with ⟨y, _, hqy⟩
            have hImp := hSingleton (Sum.inr y) hqy
            simp at hImp
        · have hSingleton : ∀ s : Fin F₁.order ⊕ Fin F₂.order,
              @Quotient.mk _ S s = z → s = Sum.inr y₀ := by
            intro s hs
            by_contra hNe
            have hRel := @Quotient.exact _ S _ _ (hs.trans hRep.symm)
            rcases (glueEqvGen_endpoints_labelledSB hRel hNe).2 with (⟨a, ha⟩ | ⟨a, ha⟩)
            · simp at ha
            · apply hzLbl
              have hzU : z = uQ a := by
                rw [← hRep, Sum.inr.inj ha]; dsimp [uQ]; rw [hqEq a]
              rw [hzU]
              exact Finset.mem_image_of_mem uQ (Finset.mem_univ a)
          obtain ⟨t₀, ht₀⟩ := F₂.decomp.vertex_mem y₀
          have hzT₀ : z ∈ bagQ (Sum.inr t₀) := by
            rw [← hRep]; exact Finset.mem_image_of_mem q₂ ht₀
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨⟨Sum.inr t₀, hzT₀⟩, ?_⟩
          rintro ⟨t₁ | t₂, htMem⟩
          · rcases Finset.mem_image.mp htMem with ⟨x, _, hqx⟩
            have hImp := hSingleton (Sum.inl x) hqx
            simp at hImp
          · rcases Finset.mem_image.mp htMem with ⟨y, hyBag, hqy⟩
            have hyEq : y = y₀ := Sum.inr.inj (hSingleton (Sum.inr y) hqy)
            subst hyEq
            let S₂ : Set F₂.decomp.Node := {t | y ∈ F₂.decomp.bag t}
            let hom2 : F₂.decomp.tree.induce S₂ →g Tjoin.induce {node | z ∈ bagQ node} :=
              { toFun := fun ⟨t, ht⟩ =>
                  ⟨Sum.inr t, by rw [← hRep]; exact Finset.mem_image_of_mem q₂ ht⟩
                map_rel' := fun h => h }
            exact ((F₂.decomp.bag_connected y).preconnected ⟨t₀, ht₀⟩ ⟨t₂, hyBag⟩).map hom2
    let NQ := Fintype.card Q
    let eQ : Q ≃ Fin NQ := Fintype.equivFin Q
    let Gfin : SimpleGraph (Fin NQ) := SimpleGraph.map eQ.toEmbedding GQ
    let Dfin : TreeDecomposition k Gfin :=
      { Node := F₁.decomp.Node ⊕ F₂.decomp.Node
        tree := Tjoin
        isTree := bridgeTreeSB_isTree F₁.decomp.tree F₂.decomp.tree
          F₁.decomp.isTree F₂.decomp.isTree F₁.root F₂.root
        bag := fun node => (bagQ node).image eQ
        vertex_mem := fun v' => by
          rcases Quotient.exists_rep (eQ.symm v') with ⟨x | y, hRep⟩
          · obtain ⟨t₁, ht₁⟩ := F₁.decomp.vertex_mem x
            refine ⟨Sum.inl t₁, Finset.mem_image.mpr ⟨q₁ x, Finset.mem_image_of_mem q₁ ht₁, ?_⟩⟩
            dsimp only [q₁]; rw [hRep, eQ.apply_symm_apply]
          · obtain ⟨t₂, ht₂⟩ := F₂.decomp.vertex_mem y
            refine ⟨Sum.inr t₂, Finset.mem_image.mpr ⟨q₂ y, Finset.mem_image_of_mem q₂ ht₂, ?_⟩⟩
            dsimp only [q₂]; rw [hRep, eQ.apply_symm_apply]
        edge_mem := fun {u' v'} huv' => by
          simp only [Gfin, SimpleGraph.map_adj] at huv'
          rcases huv' with ⟨z₁, z₂, hAdj, rfl, rfl⟩
          rcases hAdj with (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
          · obtain ⟨t₁, hx, hy⟩ := F₁.decomp.edge_mem hxy
            exact ⟨Sum.inl t₁,
              Finset.mem_image_of_mem eQ (Finset.mem_image_of_mem q₁ hx),
              Finset.mem_image_of_mem eQ (Finset.mem_image_of_mem q₁ hy)⟩
          · obtain ⟨t₂, hx, hy⟩ := F₂.decomp.edge_mem hxy
            exact ⟨Sum.inr t₂,
              Finset.mem_image_of_mem eQ (Finset.mem_image_of_mem q₂ hx),
              Finset.mem_image_of_mem eQ (Finset.mem_image_of_mem q₂ hy)⟩
        bag_connected := fun v' => by
          have hSetEq : {node : F₁.decomp.Node ⊕ F₂.decomp.Node | v' ∈ (bagQ node).image eQ} =
              {node : F₁.decomp.Node ⊕ F₂.decomp.Node | eQ.symm v' ∈ bagQ node} := by
            ext node
            change v' ∈ (bagQ node).image eQ ↔ eQ.symm v' ∈ bagQ node
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨w, hw, rfl⟩; simpa using hw
            · intro h; exact ⟨eQ.symm v', h, eQ.apply_symm_apply v'⟩
          rw [hSetEq]
          exact hBagConn (eQ.symm v')
        width_le := fun node => by
          refine le_trans Finset.card_image_le ?_
          cases node with
          | inl t₁ => exact le_trans Finset.card_image_le (F₁.decomp.width_le t₁)
          | inr t₂ => exact le_trans Finset.card_image_le (F₂.decomp.width_le t₂) }
    exact some
      { order := NQ
        graph := Gfin
        vcol := fun idx => colQ (eQ.symm idx)
        label := fun a => eQ (uQ a)
        decomp := Dfin
        root := Sum.inl F₁.root
        label_mem_root := fun a =>
          Finset.mem_image_of_mem eQ (Finset.mem_image_of_mem q₁ (F₁.label_mem_root a)) }

lemma glueColoredRooted_homEval {k m : ℕ} (F₁ F₂ : ColoredRootedTWGraph k m)
    {V : Type*} [Fintype V] (G : ColoredGraph V) (w : Fin m → V) :
    match glueColoredRooted F₁ F₂ with
    | none => coloredHomEval F₁ G w * coloredHomEval F₂ G w = 0
    | some F => coloredHomEval F G w = coloredHomEval F₁ G w * coloredHomEval F₂ G w := by
  classical
  let S : Setoid (Fin F₁.order ⊕ Fin F₂.order) :=
    Relation.EqvGen.setoid (glueRelSB F₁.label F₂.label)
  let Q := Quotient S
  let q₁ : Fin F₁.order → Q := fun x => @Quotient.mk _ S (Sum.inl x)
  let q₂ : Fin F₂.order → Q := fun y => @Quotient.mk _ S (Sum.inr y)
  let cSum : Fin F₁.order ⊕ Fin F₂.order → ℕ := Sum.elim F₁.vcol F₂.vcol
  have hqEq : ∀ a : Fin m, q₁ (F₁.label a) = q₂ (F₂.label a) :=
    fun a => @Quotient.sound _ S _ _ (Relation.EqvGen.rel _ _ ⟨a, rfl, rfl⟩)
  unfold glueColoredRooted
  dsimp only
  split_ifs with hBad
  · by_contra hNeZ
    have hPos1 : 0 < coloredHomEval F₁ G w := Nat.pos_of_ne_zero (left_ne_zero_of_mul hNeZ)
    have hPos2 : 0 < coloredHomEval F₂ G w := Nat.pos_of_ne_zero (right_ne_zero_of_mul hNeZ)
    unfold coloredHomEval at hPos1 hPos2
    rw [← Fintype.card_eq_nat_card] at hPos1 hPos2
    obtain ⟨⟨φ₁, hc₁, hφ₁⟩⟩ := Fintype.card_pos_iff.mp hPos1
    obtain ⟨⟨φ₂, hc₂, hφ₂⟩⟩ := Fintype.card_pos_iff.mp hPos2
    let fSum : Fin F₁.order ⊕ Fin F₂.order → V := Sum.elim φ₁ φ₂
    have hResp : ∀ s₁ s₂, Relation.EqvGen (glueRelSB F₁.label F₂.label) s₁ s₂ →
        fSum s₁ = fSum s₂ := by
      intro s₁ s₂ hRel
      induction hRel with
      | rel _ _ hr =>
          rcases hr with ⟨a, rfl, rfl⟩
          exact (congrFun hφ₁ a).trans (congrFun hφ₂ a).symm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hColSum : ∀ s, G.color (fSum s) = cSum s := by
      rintro (x | y)
      · exact hc₁ x
      · exact hc₂ y
    rcases hBad with ((⟨x, y, hAdj, hEqQ⟩ | ⟨x, y, hAdj, hEqQ⟩) | ⟨s₁, s₂, hEqQ, hColNe⟩)
    · have hEqV : φ₁ x = φ₁ y := hResp (Sum.inl x) (Sum.inl y) (@Quotient.exact _ S _ _ hEqQ)
      have hAdjV : G.graph.Adj (φ₁ x) (φ₁ y) := φ₁.map_rel hAdj
      rw [hEqV] at hAdjV
      exact G.graph.loopless.irrefl _ hAdjV
    · have hEqV : φ₂ x = φ₂ y := hResp (Sum.inr x) (Sum.inr y) (@Quotient.exact _ S _ _ hEqQ)
      have hAdjV : G.graph.Adj (φ₂ x) (φ₂ y) := φ₂.map_rel hAdj
      rw [hEqV] at hAdjV
      exact G.graph.loopless.irrefl _ hAdjV
    · have hEqV : fSum s₁ = fSum s₂ := hResp s₁ s₂ (@Quotient.exact _ S _ _ hEqQ)
      apply hColNe
      dsimp only [cSum] at hColSum
      rw [← hColSum s₁, ← hColSum s₂, hEqV]
  · have hNoLoop :
        ¬ ((∃ x y : Fin F₁.order, F₁.graph.Adj x y ∧ q₁ x = q₁ y) ∨
           (∃ x y : Fin F₂.order, F₂.graph.Adj x y ∧ q₂ x = q₂ y)) :=
      fun h => hBad (Or.inl h)
    have hColResp : ∀ s₁ s₂ : Fin F₁.order ⊕ Fin F₂.order,
        @Setoid.r _ S s₁ s₂ → cSum s₁ = cSum s₂ := by
      intro s₁ s₂ hRel
      by_contra hNe
      exact hBad (Or.inr ⟨s₁, s₂, @Quotient.sound _ S _ _ hRel, hNe⟩)
    let colQ : Q → ℕ := fun z => @Quotient.liftOn _ _ S z cSum hColResp
    let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    let GQ : SimpleGraph Q :=
      { Adj := fun z₁ z₂ =>
          (∃ x y : Fin F₁.order, F₁.graph.Adj x y ∧ q₁ x = z₁ ∧ q₁ y = z₂) ∨
          (∃ x y : Fin F₂.order, F₂.graph.Adj x y ∧ q₂ x = z₁ ∧ q₂ y = z₂)
        symm := ⟨by
          rintro z₁ z₂ (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
          · exact Or.inl ⟨y, x, hxy.symm, rfl, rfl⟩
          · exact Or.inr ⟨y, x, hxy.symm, rfl, rfl⟩⟩
        loopless := ⟨by
          rintro z (⟨x, y, hxy, h1, h2⟩ | ⟨x, y, hxy, h1, h2⟩)
          · exact hNoLoop (Or.inl ⟨x, y, hxy, h1.trans h2.symm⟩)
          · exact hNoLoop (Or.inr ⟨x, y, hxy, h1.trans h2.symm⟩)⟩ }
    let Gfin : SimpleGraph (Fin (Fintype.card Q)) := SimpleGraph.map eQ.toEmbedding GQ
    dsimp only
    unfold coloredHomEval
    rw [← Nat.card_prod]
    refine Nat.card_congr ?_
    let homL : F₁.graph →g Gfin :=
      { toFun := fun x => eQ (q₁ x)
        map_rel' := fun {x y} hxy => by
          simp only [Gfin, SimpleGraph.map_adj]
          exact ⟨q₁ x, q₁ y, Or.inl ⟨x, y, hxy, rfl, rfl⟩, rfl, rfl⟩ }
    let homR : F₂.graph →g Gfin :=
      { toFun := fun x => eQ (q₂ x)
        map_rel' := fun {x y} hxy => by
          simp only [Gfin, SimpleGraph.map_adj]
          exact ⟨q₂ x, q₂ y, Or.inr ⟨x, y, hxy, rfl, rfl⟩, rfl, rfl⟩ }
    refine
      { toFun := fun ⟨φ, hc, hφ⟩ =>
          (⟨φ.comp homL,
            ⟨fun x => by
              have h := hc (eQ (q₁ x))
              change G.color (φ (eQ (q₁ x))) = F₁.vcol x
              rw [h]
              change colQ (eQ.symm (eQ (q₁ x))) = F₁.vcol x
              rw [eQ.symm_apply_apply]; rfl,
             by funext a; exact congrFun hφ a⟩⟩,
           ⟨φ.comp homR,
            ⟨fun y => by
              have h := hc (eQ (q₂ y))
              change G.color (φ (eQ (q₂ y))) = F₂.vcol y
              rw [h]
              change colQ (eQ.symm (eQ (q₂ y))) = F₂.vcol y
              rw [eQ.symm_apply_apply]; rfl,
             by
              funext a
              change φ (eQ (q₂ (F₂.label a))) = w a
              rw [← hqEq a]
              exact congrFun hφ a⟩⟩)
        invFun := fun ⟨⟨φ₁, hc₁, hφ₁⟩, ⟨φ₂, hc₂, hφ₂⟩⟩ => by
          have hResp : ∀ s₁ s₂, @Setoid.r _ S s₁ s₂ →
              Sum.elim (φ₁ : Fin F₁.order → V) (φ₂ : Fin F₂.order → V) s₁ =
              Sum.elim (φ₁ : Fin F₁.order → V) (φ₂ : Fin F₂.order → V) s₂ := by
            intro s₁ s₂ hRel
            induction hRel with
            | rel _ _ hr =>
                rcases hr with ⟨a, rfl, rfl⟩
                exact (congrFun hφ₁ a).trans (congrFun hφ₂ a).symm
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          let liftQ : Q → V := fun z => @Quotient.liftOn _ _ S z (Sum.elim φ₁ φ₂) hResp
          refine ⟨⟨fun idx => liftQ (eQ.symm idx), ?_⟩, ?_, ?_⟩
          · intro i j hij
            simp only [SimpleGraph.map_adj] at hij
            rcases hij with ⟨z₁, z₂, hAdjQ, rfl, rfl⟩
            have hz₁ : eQ.symm (eQ z₁) = z₁ := eQ.symm_apply_apply z₁
            have hz₂ : eQ.symm (eQ z₂) = z₂ := eQ.symm_apply_apply z₂
            change G.graph.Adj (liftQ (eQ.symm (eQ z₁))) (liftQ (eQ.symm (eQ z₂)))
            rw [hz₁, hz₂]
            rcases hAdjQ with (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
            · exact φ₁.map_rel hxy
            · exact φ₂.map_rel hxy
          · intro idx
            rcases Quotient.exists_rep (eQ.symm idx) with ⟨x | y, hRep⟩
            · change G.color (liftQ (eQ.symm idx)) = colQ (eQ.symm idx)
              rw [← hRep]
              exact hc₁ x
            · change G.color (liftQ (eQ.symm idx)) = colQ (eQ.symm idx)
              rw [← hRep]
              exact hc₂ y
          · funext a
            change liftQ (eQ.symm (eQ (q₁ (F₁.label a)))) = w a
            rw [Equiv.symm_apply_apply]
            exact congrFun hφ₁ a
        left_inv := fun ⟨φ, _, _⟩ => by
          apply Subtype.ext; ext idx
          change @Quotient.liftOn _ _ S (eQ.symm idx) _ _ = φ idx
          rcases Quotient.exists_rep (eQ.symm idx) with ⟨x | y, hRep⟩
          · rw [← hRep]; change φ (eQ (@Quotient.mk _ S (Sum.inl x))) = φ idx
            rw [hRep, Equiv.apply_symm_apply]
          · rw [← hRep]; change φ (eQ (@Quotient.mk _ S (Sum.inr y))) = φ idx
            rw [hRep, Equiv.apply_symm_apply]
        right_inv := fun ⟨⟨φ₁, _, _⟩, ⟨φ₂, _, _⟩⟩ => by
          apply Prod.ext <;> apply Subtype.ext <;> ext x
          · change @Quotient.liftOn _ _ S (eQ.symm (eQ (q₁ x))) _ _ = φ₁ x
            rw [Equiv.symm_apply_apply]; rfl
          · change @Quotient.liftOn _ _ S (eQ.symm (eQ (q₂ x))) _ _ = φ₂ x
            rw [Equiv.symm_apply_apply]; rfl }

lemma glueColoredRooted_uCount_le {k m : ℕ} (F₁ F₂ F : ColoredRootedTWGraph k m)
    (hGlue : glueColoredRooted F₁ F₂ = some F) :
    F.uCount ≤ F₁.uCount + F₂.uCount := by
  classical
  let S : Setoid (Fin F₁.order ⊕ Fin F₂.order) :=
    Relation.EqvGen.setoid (glueRelSB F₁.label F₂.label)
  let Q := Quotient S
  let q₁ : Fin F₁.order → Q := fun x => @Quotient.mk _ S (Sum.inl x)
  let q₂ : Fin F₂.order → Q := fun y => @Quotient.mk _ S (Sum.inr y)
  have hqEq : ∀ a : Fin m, q₁ (F₁.label a) = q₂ (F₂.label a) :=
    fun a => @Quotient.sound _ S _ _ (Relation.EqvGen.rel _ _ ⟨a, rfl, rfl⟩)
  unfold glueColoredRooted at hGlue
  dsimp only at hGlue
  split_ifs at hGlue with hBad
  simp only [Option.some.injEq] at hGlue
  subst hGlue
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  unfold ColoredRootedTWGraph.uCount
  dsimp only
  let U1 : Finset (Fin F₁.order) :=
    Finset.univ.filter (fun x => ∀ i : Fin m, F₁.label i ≠ x)
  let U2 : Finset (Fin F₂.order) :=
    Finset.univ.filter (fun y => ∀ i : Fin m, F₂.label i ≠ y)
  let mapSum : Fin F₁.order ⊕ Fin F₂.order → Fin (Fintype.card Q)
    | Sum.inl x => eQ (q₁ x)
    | Sum.inr y => eQ (q₂ y)
  have hSub : Finset.univ.filter (fun v : Fin (Fintype.card Q) =>
      ∀ i : Fin m, eQ (q₁ (F₁.label i)) ≠ v) ⊆
      (U1.disjSum U2).image mapSum := by
    intro v hv
    have hvUnl : ∀ i : Fin m, eQ (q₁ (F₁.label i)) ≠ v := (Finset.mem_filter.mp hv).2
    rcases Quotient.exists_rep (eQ.symm v) with ⟨x | y, hRep⟩
    · refine Finset.mem_image.mpr ⟨Sum.inl x, Finset.mem_disjSum.mpr (Or.inl ⟨x, ?_, rfl⟩), ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun i hEq => ?_⟩
        apply hvUnl i
        rw [hEq]; change eQ (@Quotient.mk _ S (Sum.inl x)) = v
        rw [hRep, Equiv.apply_symm_apply]
      · dsimp [mapSum]; change eQ (@Quotient.mk _ S (Sum.inl x)) = v
        rw [hRep, Equiv.apply_symm_apply]
    · refine Finset.mem_image.mpr ⟨Sum.inr y, Finset.mem_disjSum.mpr (Or.inr ⟨y, ?_, rfl⟩), ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun i hEq => ?_⟩
        apply hvUnl i
        rw [hqEq i, hEq]
        change eQ (@Quotient.mk _ S (Sum.inr y)) = v
        rw [hRep, Equiv.apply_symm_apply]
      · dsimp [mapSum]; change eQ (@Quotient.mk _ S (Sum.inr y)) = v
        rw [hRep, Equiv.apply_symm_apply]
  convert le_trans (Finset.card_le_card hSub)
    (le_trans Finset.card_image_le (le_of_eq (Finset.card_disjSum U1 U2))) using 2

/-! ### 1b. Coordinate-Replacement Lifting (`liftSubstColored`) and Summation Forgetting (`forgetLastColored`) -/

/-- Lift a `k`-labelled colored graph `F` along coordinate `j : Fin k`, assigning color `γ` to the
new isolated vertex representing the saved old `j`-th coordinate `w j`, with zero increase in `uCount`. -/
noncomputable def liftSubstColored {k : ℕ} (γ : ℕ) (j : Fin k) (F : ColoredRootedTWGraph k k) :
    ColoredRootedTWGraph k (k + 1) where
  order := F.order + 1
  graph :=
    { Adj := fun a b =>
        ∃ x y : Fin F.order, F.graph.Adj x y ∧ a = x.castSucc ∧ b = y.castSucc
      symm := ⟨by rintro _ _ ⟨x, y, h, rfl, rfl⟩; exact ⟨y, x, h.symm, rfl, rfl⟩⟩
      loopless := ⟨by
        rintro _ ⟨x, y, h, h1, h2⟩
        have hxy : x = y := Fin.castSucc_inj.mp (h1.symm.trans h2)
        subst hxy; exact F.graph.loopless.irrefl x h⟩ }
  vcol := Fin.lastCases γ F.vcol
  label :=
    Fin.lastCases (F.label j).castSucc
      (fun i : Fin k => if i = j then Fin.last F.order else (F.label i).castSucc)
  decomp := by
    classical
    let N' := F.order + 1
    let u' : Fin (k + 1) → Fin N' :=
      Fin.lastCases (F.label j).castSucc
        (fun i : Fin k => if i = j then Fin.last F.order else (F.label i).castSucc)
    let T' := bridgeTreeSB (⊥ : SimpleGraph Unit) F.decomp.tree () F.root
    let bag' : Unit ⊕ F.decomp.Node → Finset (Fin N')
      | Sum.inl () => Finset.univ.image u'
      | Sum.inr t => (F.decomp.bag t).image Fin.castSucc
    have hu'Last : u' j.castSucc = Fin.last F.order := by
      dsimp [u']; rw [Fin.lastCases_castSucc]; simp
    have hBagConn : ∀ v : Fin N', (T'.induce {node | v ∈ bag' node}).Connected := by
      intro v
      refine Fin.lastCases ?_ (fun x => ?_) v
      · have hInRoot : Fin.last F.order ∈ bag' (Sum.inl ()) := by
          rw [← hu'Last]
          exact Finset.mem_image_of_mem u' (Finset.mem_univ j.castSucc)
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨Sum.inl (), hInRoot⟩, ?_⟩
        rintro ⟨u | t, htMem⟩
        · cases u; exact SimpleGraph.Reachable.refl _
        · rcases Finset.mem_image.mp htMem with ⟨y, _, hEq⟩
          exact False.elim (Fin.castSucc_ne_last y hEq)
      · by_cases hxInRoot : x.castSucc ∈ bag' (Sum.inl ())
        · have hxLbl : ∃ i : Fin k, F.label i = x := by
            rcases Finset.mem_image.mp hxInRoot with ⟨idx, _, hEq⟩
            revert hEq
            refine Fin.lastCases ?_ (fun i => ?_) idx
            · intro hEq
              dsimp [u'] at hEq; rw [Fin.lastCases_last] at hEq
              exact ⟨j, Fin.castSucc_inj.mp hEq⟩
            · intro hEq
              dsimp [u'] at hEq; rw [Fin.lastCases_castSucc] at hEq
              by_cases hij : i = j
              · subst hij; simp only [↓reduceIte] at hEq
                exact False.elim (Fin.castSucc_ne_last x hEq.symm)
              · simp only [hij, ↓reduceIte] at hEq
                exact ⟨i, Fin.castSucc_inj.mp hEq⟩
          rcases hxLbl with ⟨i₀, rfl⟩
          have hxFroot : F.label i₀ ∈ F.decomp.bag F.root := F.label_mem_root i₀
          have hxInrRoot : (F.label i₀).castSucc ∈ bag' (Sum.inr F.root) :=
            Finset.mem_image_of_mem Fin.castSucc hxFroot
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨⟨Sum.inl (), hxInRoot⟩, ?_⟩
          rintro ⟨u | t, htMem⟩
          · cases u; exact SimpleGraph.Reachable.refl _
          · rcases Finset.mem_image.mp htMem with ⟨y, hyBag, hEq⟩
            have hyEq : y = F.label i₀ := Fin.castSucc_inj.mp hEq
            subst hyEq
            let S₀ : Set F.decomp.Node := {s | F.label i₀ ∈ F.decomp.bag s}
            let hom : F.decomp.tree.induce S₀ →g
                T'.induce {node | (F.label i₀).castSucc ∈ bag' node} :=
              { toFun := fun ⟨s, hs⟩ => ⟨Sum.inr s, Finset.mem_image_of_mem Fin.castSucc hs⟩
                map_rel' := fun h => h }
            have hBridge : (T'.induce {node | (F.label i₀).castSucc ∈ bag' node}).Reachable
                ⟨Sum.inl (), hxInRoot⟩ ⟨Sum.inr F.root, hxInrRoot⟩ :=
              SimpleGraph.Adj.reachable ⟨rfl, rfl⟩
            exact hBridge.trans
              (((F.decomp.bag_connected (F.label i₀)).preconnected
                ⟨F.root, hxFroot⟩ ⟨t, hyBag⟩).map hom)
        · obtain ⟨t₀, ht₀⟩ := F.decomp.vertex_mem x
          have hxT₀ : x.castSucc ∈ bag' (Sum.inr t₀) := Finset.mem_image_of_mem Fin.castSucc ht₀
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨⟨Sum.inr t₀, hxT₀⟩, ?_⟩
          rintro ⟨u | t, htMem⟩
          · cases u; exact False.elim (hxInRoot htMem)
          · rcases Finset.mem_image.mp htMem with ⟨y, hyBag, hEq⟩
            have hyEq : y = x := Fin.castSucc_inj.mp hEq
            subst hyEq
            let S₀ : Set F.decomp.Node := {s | y ∈ F.decomp.bag s}
            let hom : F.decomp.tree.induce S₀ →g T'.induce {node | y.castSucc ∈ bag' node} :=
              { toFun := fun ⟨s, hs⟩ => ⟨Sum.inr s, Finset.mem_image_of_mem Fin.castSucc hs⟩
                map_rel' := fun h => h }
            exact ((F.decomp.bag_connected y).preconnected ⟨t₀, ht₀⟩ ⟨t, hyBag⟩).map hom
    exact
      { Node := Unit ⊕ F.decomp.Node
        tree := T'
        isTree := bridgeTreeSB_isTree (⊥ : SimpleGraph Unit) F.decomp.tree
          unit_bot_isTreeSB F.decomp.isTree () F.root
        bag := bag'
        vertex_mem := fun v => by
          refine Fin.lastCases ?_ (fun x => ?_) v
          · exact ⟨Sum.inl (), by
              rw [← hu'Last]
              exact Finset.mem_image_of_mem u' (Finset.mem_univ _)⟩
          · obtain ⟨t, ht⟩ := F.decomp.vertex_mem x
            exact ⟨Sum.inr t, Finset.mem_image_of_mem Fin.castSucc ht⟩
        edge_mem := fun {a b} hab => by
          rcases hab with ⟨x, y, hxy, rfl, rfl⟩
          obtain ⟨t, hx, hy⟩ := F.decomp.edge_mem hxy
          exact ⟨Sum.inr t, Finset.mem_image_of_mem Fin.castSucc hx,
            Finset.mem_image_of_mem Fin.castSucc hy⟩
        bag_connected := hBagConn
        width_le := fun node => by
          cases node with
          | inl u =>
              cases u
              calc
                (Finset.univ.image u').card ≤ (Finset.univ : Finset (Fin (k + 1))).card :=
                  Finset.card_image_le
                _ = k + 1 := by simp
          | inr t => exact le_trans Finset.card_image_le (F.decomp.width_le t) }
  root := Sum.inl ()
  label_mem_root := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma liftSubstColored_homEval {k : ℕ} (γ : ℕ) (j : Fin k) (F : ColoredRootedTWGraph k k)
    {V : Type*} [Fintype V] (G : ColoredGraph V) (w : Fin k → V) (x : V) :
    coloredHomEval (liftSubstColored γ j F) G (Fin.snoc w x) =
      if G.color (w j) = γ then coloredHomEval F G (Function.update w j x) else 0 := by
  unfold coloredHomEval
  let G_lift : SimpleGraph (Fin (F.order + 1)) :=
    { Adj := fun a b =>
        ∃ x₀ y₀ : Fin F.order, F.graph.Adj x₀ y₀ ∧ a = x₀.castSucc ∧ b = y₀.castSucc
      symm := ⟨by rintro _ _ ⟨x₀, y₀, h, rfl, rfl⟩; exact ⟨y₀, x₀, h.symm, rfl, rfl⟩⟩
      loopless := ⟨by
        rintro _ ⟨x₀, y₀, h, h1, h2⟩
        have hxy : x₀ = y₀ := Fin.castSucc_inj.mp (h1.symm.trans h2)
        subst hxy; exact F.graph.loopless.irrefl x₀ h⟩ }
  change Nat.card {φ' : G_lift →g G.graph //
      (∀ u : Fin (F.order + 1), G.color (φ' u) = Fin.lastCases γ F.vcol u) ∧
        (φ' : Fin (F.order + 1) → V) ∘
          Fin.lastCases (F.label j).castSucc
            (fun i : Fin k => if i = j then Fin.last F.order else (F.label i).castSucc) =
          Fin.snoc w x} = _
  by_cases hColJ : G.color (w j) = γ
  · simp only [hColJ, ↓reduceIte]
    refine Nat.card_congr ?_
    let emb : F.graph →g G_lift :=
      { toFun := Fin.castSucc
        map_rel' := fun {a b} hab => ⟨a, b, hab, rfl, rfl⟩ }
    refine
      { toFun := fun ⟨φ', hc', hφ'⟩ =>
          ⟨φ'.comp emb,
           ⟨fun a => by
              have h := hc' a.castSucc
              rw [Fin.lastCases_castSucc] at h
              exact h,
            by
              funext i
              change φ' (emb (F.label i)) = Function.update w j x i
              by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                have hLast := congrFun hφ' (Fin.last k)
                dsimp only [Function.comp_apply] at hLast
                rw [Fin.lastCases_last, Fin.snoc_last] at hLast
                exact hLast
              · rw [Function.update_of_ne hij]
                have hCast := congrFun hφ' i.castSucc
                dsimp only [Function.comp_apply] at hCast
                rw [Fin.lastCases_castSucc, Fin.snoc_castSucc] at hCast
                simp only [hij, ↓reduceIte] at hCast
                exact hCast⟩⟩
        invFun := fun ⟨φ, hc, hφ⟩ =>
          ⟨{ toFun := Fin.lastCases (motive := fun _ => V) (w j) (fun a => φ a)
             map_rel' := fun {a b} hab => by
               rcases hab with ⟨a₀, b₀, hab₀, rfl, rfl⟩
               simp only [Fin.lastCases_castSucc]
               exact φ.map_rel hab₀ },
           ⟨fun v => by
              change G.color (Fin.lastCases (motive := fun _ => V) (w j) (fun a => φ a) v) =
                Fin.lastCases γ F.vcol v
              refine Fin.lastCases ?_ (fun a => ?_) v
              · rw [Fin.lastCases_last, Fin.lastCases_last]; exact hColJ
              · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact hc a,
            by
              funext idx
              change Fin.lastCases (motive := fun _ => V) (w j) (fun a => φ a)
                  (Fin.lastCases (F.label j).castSucc
                    (fun i : Fin k => if i = j then Fin.last F.order else (F.label i).castSucc)
                    idx) =
                Fin.snoc (α := fun _ => V) w x idx
              refine Fin.lastCases ?_ (fun i => ?_) idx
              · rw [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_last]
                have hj := congrFun hφ j
                simpa using hj
              · rw [Fin.lastCases_castSucc, Fin.snoc_castSucc]
                by_cases hij : i = j
                · subst hij; simp
                · simp only [hij, ↓reduceIte, Fin.lastCases_castSucc]
                  have hi := congrFun hφ i
                  simpa [Function.update_of_ne hij] using hi⟩⟩
        left_inv := fun ⟨φ', _, hφ'⟩ => by
          apply Subtype.ext; ext v
          change Fin.lastCases (motive := fun _ => V) (w j) (fun a => φ' (emb a)) v = φ' v
          refine Fin.lastCases ?_ (fun a => ?_) v
          · rw [Fin.lastCases_last]
            have hJ := congrFun hφ' j.castSucc
            dsimp only [Function.comp_apply] at hJ
            rw [Fin.lastCases_castSucc, Fin.snoc_castSucc] at hJ
            simp only [↓reduceIte] at hJ
            exact hJ.symm
          · rw [Fin.lastCases_castSucc]; rfl
        right_inv := fun ⟨φ, _, _⟩ => by
          apply Subtype.ext; ext a
          change Fin.lastCases (motive := fun _ => V) (w j) (fun b => φ b) a.castSucc = φ a
          rw [Fin.lastCases_castSucc] }
  · simp only [hColJ, ↓reduceIte]
    have hEmpty : IsEmpty {φ' : G_lift →g G.graph //
        (∀ u : Fin (F.order + 1), G.color (φ' u) = Fin.lastCases γ F.vcol u) ∧
          (φ' : Fin (F.order + 1) → V) ∘
            Fin.lastCases (F.label j).castSucc
              (fun i : Fin k => if i = j then Fin.last F.order else (F.label i).castSucc) =
            Fin.snoc w x} := by
      refine ⟨fun ⟨φ', hc', hφ'⟩ => hColJ ?_⟩
      have hJ := congrFun hφ' j.castSucc
      dsimp only [Function.comp_apply] at hJ
      rw [Fin.lastCases_castSucc, Fin.snoc_castSucc] at hJ
      simp only [↓reduceIte] at hJ
      have hColLast := hc' (Fin.last F.order)
      rw [Fin.lastCases_last, hJ] at hColLast
      exact hColLast
    exact Nat.card_eq_zero.mpr (Or.inl hEmpty)

lemma liftSubstColored_uCount_le {k : ℕ} (γ : ℕ) (j : Fin k) (F : ColoredRootedTWGraph k k) :
    (liftSubstColored γ j F).uCount ≤ F.uCount := by
  unfold ColoredRootedTWGraph.uCount
  change (Finset.univ.filter (fun v : Fin (F.order + 1) =>
      ∀ idx : Fin (k + 1),
        Fin.lastCases (F.label j).castSucc
          (fun i : Fin k => if i = j then Fin.last F.order else (F.label i).castSucc) idx ≠
          v)).card ≤ _
  let emb : Fin F.order ↪ Fin (F.order + 1) := ⟨Fin.castSucc, Fin.castSucc_injective F.order⟩
  have hSub : Finset.univ.filter (fun v : Fin (F.order + 1) =>
      ∀ idx : Fin (k + 1),
        Fin.lastCases (F.label j).castSucc
          (fun i : Fin k => if i = j then Fin.last F.order else (F.label i).castSucc) idx ≠ v) ⊆
      (Finset.univ.filter (fun a : Fin F.order => ∀ i : Fin k, F.label i ≠ a)).map emb := by
    intro v hv
    have hvUnl := (Finset.mem_filter.mp hv).2
    revert hv hvUnl
    refine Fin.lastCases ?_ (fun a => ?_) v
    · intro _ hvUnl
      exfalso
      apply hvUnl j.castSucc
      rw [Fin.lastCases_castSucc]; simp
    · intro _ hvUnl
      refine Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun i hEq => ?_⟩, rfl⟩
      by_cases hij : i = j
      · subst hij
        apply hvUnl (Fin.last k)
        rw [Fin.lastCases_last, hEq]
      · apply hvUnl i.castSucc
        rw [Fin.lastCases_castSucc]
        simp only [hij, ↓reduceIte, hEq]
  exact le_trans (Finset.card_le_card hSub) (le_of_eq (Finset.card_map emb))

/-- Forget the `(k + 1)`-st boundary label (`Fin.last k`), summing `coloredHomEval` over `x : V`
and increasing `uCount` by at most `1`. -/
def forgetLastColored {k : ℕ} (F : ColoredRootedTWGraph k (k + 1)) : ColoredRootedTWGraph k k where
  order := F.order
  graph := F.graph
  vcol := F.vcol
  label := fun i : Fin k => F.label i.castSucc
  decomp := F.decomp
  root := F.root
  label_mem_root := fun i => F.label_mem_root i.castSucc

lemma forgetLastColored_homEval {k : ℕ} (F : ColoredRootedTWGraph k (k + 1))
    {V : Type*} [Fintype V] (G : ColoredGraph V) (w : Fin k → V) :
    coloredHomEval (forgetLastColored F) G w = ∑ x : V, coloredHomEval F G (Fin.snoc w x) := by
  classical
  have hPt : ∀ x : V,
      coloredHomEval F G (Fin.snoc w x) =
        Fintype.card {φ : F.graph →g G.graph //
          (∀ u, G.color (φ u) = F.vcol u) ∧ (φ : Fin F.order → V) ∘ F.label = Fin.snoc w x} := by
    intro x; unfold coloredHomEval; rw [Fintype.card_eq_nat_card]
  simp_rw [hPt]
  rw [← Fintype.card_sigma, Fintype.card_eq_nat_card]
  unfold coloredHomEval forgetLastColored
  exact Nat.card_congr
    { toFun := fun ⟨φ, hc, hφ⟩ =>
        ⟨φ (F.label (Fin.last k)),
         ⟨φ, hc, by
            funext idx
            refine Fin.lastCases ?_ (fun i => ?_) idx
            · change φ (F.label (Fin.last k)) =
                Fin.snoc (α := fun _ => V) w (φ (F.label (Fin.last k))) (Fin.last k)
              rw [Fin.snoc_last]
            · rw [Fin.snoc_castSucc]; exact congrFun hφ i⟩⟩
      invFun := fun ⟨_, ⟨φ, hc, hφ⟩⟩ =>
        ⟨φ, hc, by
          funext i
          have hi := congrFun hφ i.castSucc
          rw [Fin.snoc_castSucc] at hi
          exact hi⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨x, ⟨φ, _, hφ⟩⟩ => by
        have hLast : φ (F.label (Fin.last k)) = x := by
          have h := congrFun hφ (Fin.last k)
          simpa using h
        subst hLast; rfl }

lemma forgetLastColored_uCount_le {k : ℕ} (F : ColoredRootedTWGraph k (k + 1)) :
    (forgetLastColored F).uCount ≤ F.uCount + 1 := by
  classical
  dsimp [ColoredRootedTWGraph.uCount, forgetLastColored]
  have hSub : Finset.univ.filter (fun v : Fin F.order => ∀ i : Fin k, F.label i.castSucc ≠ v) ⊆
      insert (F.label (Fin.last k))
        (Finset.univ.filter (fun v : Fin F.order => ∀ idx : Fin (k + 1), F.label idx ≠ v)) := by
    intro v hv
    have hvCast := (Finset.mem_filter.mp hv).2
    by_cases hLast : F.label (Fin.last k) = v
    · rw [hLast]; exact Finset.mem_insert_self v _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun idx => ?_⟩)
      refine Fin.lastCases hLast hvCast idx
  exact le_trans (Finset.card_le_card hSub) (Finset.card_insert_le _ _)

/-! ### 1c. Atomic Colored Rooted Primitives (`uCount = 0`) -/

/-- `m`-labelled edgeless colored rooted graph with prescribed vertex colors `c : Fin m → ℕ`. -/
def idColoredRooted (k m : ℕ) (hm : m ≤ k + 1) (c : Fin m → ℕ) : ColoredRootedTWGraph k m where
  order := m
  graph := ⊥
  vcol := c
  label := id
  decomp :=
    { Node := Unit
      tree := ⊥
      isTree := unit_bot_isTreeSB
      bag := fun _ => Finset.univ
      vertex_mem := fun v => ⟨(), Finset.mem_univ v⟩
      edge_mem := fun h => False.elim h
      bag_connected := fun v => by
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        exact ⟨⟨(), show v ∈ (Finset.univ : Finset (Fin m)) from Finset.mem_univ v⟩,
          fun ⟨u, _⟩ => by cases u; exact SimpleGraph.Reachable.refl _⟩
      width_le := fun _ => by simp [hm] }
  root := ()
  label_mem_root := fun i => Finset.mem_univ i

lemma idColoredRooted_uCount (k m : ℕ) (hm : m ≤ k + 1) (c : Fin m → ℕ) :
    (idColoredRooted k m hm c).uCount = 0 := by
  simp [ColoredRootedTWGraph.uCount, idColoredRooted]

lemma idColoredRooted_homEval (k m : ℕ) (hm : m ≤ k + 1) (c : Fin m → ℕ)
    {V : Type*} [Fintype V] (G : ColoredGraph V) (w : Fin m → V) :
    coloredHomEval (idColoredRooted k m hm c) G w =
      if (fun i => G.color (w i)) = c then 1 else 0 := by
  unfold coloredHomEval idColoredRooted
  by_cases hCol : (fun i => G.color (w i)) = c
  · simp only [hCol, ↓reduceIte]
    have : Unique {φ : (⊥ : SimpleGraph (Fin m)) →g G.graph //
        (∀ u : Fin m, G.color (φ u) = c u) ∧ (φ : Fin m → V) ∘ id = w} :=
      { default := ⟨⟨w, fun h => False.elim h⟩, fun u => congrFun hCol u, rfl⟩
        uniq := fun ⟨φ, _, hφ⟩ => by
          apply Subtype.ext; ext i; exact congrFun hφ i }
    exact Nat.card_unique
  · simp only [hCol, ↓reduceIte]
    have hEmp : IsEmpty {φ : (⊥ : SimpleGraph (Fin m)) →g G.graph //
        (∀ u : Fin m, G.color (φ u) = c u) ∧ (φ : Fin m → V) ∘ id = w} := by
      refine ⟨fun ⟨φ, hc, hφ⟩ => hCol ?_⟩
      funext i
      have hi : φ i = w i := congrFun hφ i
      rw [← hi, hc i]
    exact Nat.card_eq_zero.mpr (Or.inl hEmp)

/-- `m`-labelled equality-identifying colored rooted graph (`a ≠ b`, `uCount = 0`). -/
noncomputable def eqPairColoredRooted (k m : ℕ) (hm : m ≤ k + 1) (a b : Fin m) (hab : a ≠ b)
    (c : Fin (m - 1) → ℕ) : ColoredRootedTWGraph k m where
  order := m - 1
  graph := ⊥
  vcol := c
  label := by
    classical
    let S : Finset (Fin m) := Finset.univ.erase b
    have hCardS : S.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    let eS : S ≃ Fin (m - 1) := Fintype.equivFinOfCardEq (by simp [hCardS])
    let haMem : a ∈ S := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
    exact fun i =>
      if hi : i = b then eS ⟨a, haMem⟩
      else eS ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
  decomp :=
    { Node := Unit
      tree := ⊥
      isTree := unit_bot_isTreeSB
      bag := fun _ => Finset.univ
      vertex_mem := fun v => ⟨(), Finset.mem_univ v⟩
      edge_mem := fun h => False.elim h
      bag_connected := fun v => by
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        exact ⟨⟨(), show v ∈ (Finset.univ : Finset (Fin (m - 1))) from Finset.mem_univ v⟩,
          fun ⟨w, _⟩ => by cases w; exact SimpleGraph.Reachable.refl _⟩
      width_le := fun _ => by simp; omega }
  root := ()
  label_mem_root := fun _ => Finset.mem_univ _

lemma eqPairColoredRooted_uCount (k m : ℕ) (hm : m ≤ k + 1) (a b : Fin m) (hab : a ≠ b)
    (c : Fin (m - 1) → ℕ) :
    (eqPairColoredRooted k m hm a b hab c).uCount = 0 := by
  classical
  dsimp [ColoredRootedTWGraph.uCount, eqPairColoredRooted]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hv
  let S : Finset (Fin m) := Finset.univ.erase b
  have hCardS : S.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  let eS : S ≃ Fin (m - 1) := Fintype.equivFinOfCardEq (by simp [hCardS])
  let idx : Fin m := (eS.symm v).1
  have hIdxNe : idx ≠ b := (Finset.mem_erase.mp (eS.symm v).2).1
  apply hv idx
  simp only [hIdxNe, ↓reduceDIte]
  have hSubEq : (⟨idx, Finset.mem_erase.mpr ⟨hIdxNe, Finset.mem_univ idx⟩⟩ : S) =
      eS.symm v := Subtype.ext rfl
  change eS ⟨idx, Finset.mem_erase.mpr ⟨hIdxNe, Finset.mem_univ idx⟩⟩ = v
  rw [hSubEq, eS.apply_symm_apply]

lemma sum_eqPairColoredRooted_homEval (k m : ℕ) (hm : m ≤ k + 1) (a b : Fin m) (hab : a ≠ b)
    (Pal : Finset ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : ColoredGraph V)
    (hPal : ∀ v : V, G.color v ∈ Pal) (w : Fin m → V) :
    (∑ c ∈ Fintype.piFinset (fun _ : Fin (m - 1) => Pal),
      coloredHomEval (eqPairColoredRooted k m hm a b hab c) G w) =
    if w a = w b then 1 else 0 := by
  classical
  let S : Finset (Fin m) := Finset.univ.erase b
  have hCardS : S.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  let eS : S ≃ Fin (m - 1) := Fintype.equivFinOfCardEq (by simp [hCardS])
  let haMem : a ∈ S := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  by_cases hwab : w a = w b
  · simp only [hwab, ↓reduceIte]
    let c₀ : Fin (m - 1) → ℕ := fun v => G.color (w (eS.symm v).1)
    have hc₀Mem : c₀ ∈ Fintype.piFinset (fun _ : Fin (m - 1) => Pal) :=
      Fintype.mem_piFinset.mpr (fun v => hPal _)
    rw [Finset.sum_eq_single c₀]
    · unfold coloredHomEval
      let lbl : Fin m → Fin (m - 1) := fun i =>
        if hi : i = b then eS ⟨a, haMem⟩
        else eS ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
      change Nat.card {φ : (⊥ : SimpleGraph (Fin (m - 1))) →g G.graph //
        (∀ u : Fin (m - 1), G.color (φ u) = c₀ u) ∧ (φ : Fin (m - 1) → V) ∘ lbl = w} = 1
      have : Unique {φ : (⊥ : SimpleGraph (Fin (m - 1))) →g G.graph //
          (∀ u : Fin (m - 1), G.color (φ u) = c₀ u) ∧ (φ : Fin (m - 1) → V) ∘ lbl = w} :=
        { default :=
            ⟨⟨fun v => w (eS.symm v).1, fun h => False.elim h⟩,
             fun _ => rfl,
             by
               funext i
               change w (eS.symm (lbl i)).1 = w i
               dsimp only [lbl]
               by_cases hi : i = b
               · subst hi; simp only [↓reduceDIte, Equiv.symm_apply_apply]; exact hwab
               · simp only [hi, ↓reduceDIte, Equiv.symm_apply_apply]⟩
          uniq := fun ⟨φ, _, hφ⟩ => by
            apply Subtype.ext; ext v
            let idx : Fin m := (eS.symm v).1
            have hIdxNe : idx ≠ b := (Finset.mem_erase.mp (eS.symm v).2).1
            have hv : eS ⟨idx, Finset.mem_erase.mpr ⟨hIdxNe, Finset.mem_univ idx⟩⟩ = v := by
              have hSubEq : (⟨idx, Finset.mem_erase.mpr ⟨hIdxNe, Finset.mem_univ idx⟩⟩ : S) =
                  eS.symm v := Subtype.ext rfl
              rw [hSubEq, eS.apply_symm_apply]
            have hEvalIdx := congrFun hφ idx
            dsimp only [Function.comp_apply, lbl] at hEvalIdx
            simp only [hIdxNe, ↓reduceDIte] at hEvalIdx
            rw [hv] at hEvalIdx
            exact hEvalIdx }
      exact Nat.card_unique
    · intro c _ hcNe
      unfold coloredHomEval
      let lbl : Fin m → Fin (m - 1) := fun i =>
        if hi : i = b then eS ⟨a, haMem⟩
        else eS ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
      change Nat.card {φ : (⊥ : SimpleGraph (Fin (m - 1))) →g G.graph //
        (∀ u : Fin (m - 1), G.color (φ u) = c u) ∧ (φ : Fin (m - 1) → V) ∘ lbl = w} = 0
      have hEmp : IsEmpty {φ : (⊥ : SimpleGraph (Fin (m - 1))) →g G.graph //
          (∀ u : Fin (m - 1), G.color (φ u) = c u) ∧ (φ : Fin (m - 1) → V) ∘ lbl = w} := by
        refine ⟨fun ⟨φ, hc, hφ⟩ => hcNe ?_⟩
        funext v
        let idx : Fin m := (eS.symm v).1
        have hIdxNe : idx ≠ b := (Finset.mem_erase.mp (eS.symm v).2).1
        have hv : eS ⟨idx, Finset.mem_erase.mpr ⟨hIdxNe, Finset.mem_univ idx⟩⟩ = v := by
          have hSubEq : (⟨idx, Finset.mem_erase.mpr ⟨hIdxNe, Finset.mem_univ idx⟩⟩ : S) =
              eS.symm v := Subtype.ext rfl
          rw [hSubEq, eS.apply_symm_apply]
        have hEvalIdx := congrFun hφ idx
        dsimp only [Function.comp_apply, lbl] at hEvalIdx
        simp only [hIdxNe, ↓reduceDIte] at hEvalIdx
        rw [hv] at hEvalIdx
        rw [← hc v, hEvalIdx]
      exact Nat.card_eq_zero.mpr (Or.inl hEmp)
    · intro hNotMem; exact False.elim (hNotMem hc₀Mem)
  · simp only [hwab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    unfold coloredHomEval
    let lbl : Fin m → Fin (m - 1) := fun i =>
      if hi : i = b then eS ⟨a, haMem⟩
      else eS ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    change Nat.card {φ : (⊥ : SimpleGraph (Fin (m - 1))) →g G.graph //
      (∀ u : Fin (m - 1), G.color (φ u) = c u) ∧ (φ : Fin (m - 1) → V) ∘ lbl = w} = 0
    have hEmp : IsEmpty {φ : (⊥ : SimpleGraph (Fin (m - 1))) →g G.graph //
        (∀ u : Fin (m - 1), G.color (φ u) = c u) ∧ (φ : Fin (m - 1) → V) ∘ lbl = w} := by
      refine ⟨fun ⟨φ, _, hφ⟩ => hwab ?_⟩
      have hA := congrFun hφ a
      have hB := congrFun hφ b
      dsimp only [Function.comp_apply, lbl] at hA hB
      simp only [hab, ↓reduceDIte] at hA hB
      exact hA.symm.trans hB
    exact Nat.card_eq_zero.mpr (Or.inl hEmp)

/-- `m`-labelled single-edge colored rooted graph (`a ≠ b`, `uCount = 0`). -/
def adjPairColoredRooted (k m : ℕ) (hm : m ≤ k + 1) (a b : Fin m) (hab : a ≠ b)
    (c : Fin m → ℕ) : ColoredRootedTWGraph k m where
  order := m
  graph :=
    { Adj := fun i j => (i = a ∧ j = b) ∨ (i = b ∧ j = a)
      symm := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩⟩
      loopless := ⟨by rintro _ (⟨rfl, h⟩ | ⟨rfl, h⟩); exact hab h; exact hab h.symm⟩ }
  vcol := c
  label := id
  decomp :=
    { Node := Unit
      tree := ⊥
      isTree := unit_bot_isTreeSB
      bag := fun _ => Finset.univ
      vertex_mem := fun v => ⟨(), Finset.mem_univ v⟩
      edge_mem := fun _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩
      bag_connected := fun v => by
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        exact ⟨⟨(), show v ∈ (Finset.univ : Finset (Fin m)) from Finset.mem_univ v⟩,
          fun ⟨u, _⟩ => by cases u; exact SimpleGraph.Reachable.refl _⟩
      width_le := fun _ => by simp [hm] }
  root := ()
  label_mem_root := fun i => Finset.mem_univ i

lemma adjPairColoredRooted_uCount (k m : ℕ) (hm : m ≤ k + 1) (a b : Fin m) (hab : a ≠ b)
    (c : Fin m → ℕ) :
    (adjPairColoredRooted k m hm a b hab c).uCount = 0 := by
  simp [ColoredRootedTWGraph.uCount, adjPairColoredRooted]

lemma sum_adjPairColoredRooted_homEval (k m : ℕ) (hm : m ≤ k + 1) (a b : Fin m) (hab : a ≠ b)
    (Pal : Finset ℕ) {V : Type*} [Fintype V] (G : ColoredGraph V) [DecidableRel G.graph.Adj]
    (hPal : ∀ v : V, G.color v ∈ Pal) (w : Fin m → V) :
    (∑ c ∈ Fintype.piFinset (fun _ : Fin m => Pal),
      coloredHomEval (adjPairColoredRooted k m hm a b hab c) G w) =
    if G.graph.Adj (w a) (w b) then 1 else 0 := by
  classical
  by_cases hAdj : G.graph.Adj (w a) (w b)
  · simp only [hAdj, ↓reduceIte]
    let c₀ : Fin m → ℕ := fun i => G.color (w i)
    have hc₀Mem : c₀ ∈ Fintype.piFinset (fun _ : Fin m => Pal) :=
      Fintype.mem_piFinset.mpr (fun i => hPal _)
    rw [Finset.sum_eq_single c₀]
    · unfold coloredHomEval
      let G_adj : SimpleGraph (Fin m) :=
        { Adj := fun i j => (i = a ∧ j = b) ∨ (i = b ∧ j = a)
          symm := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩⟩
          loopless := ⟨by rintro _ (⟨rfl, h⟩ | ⟨rfl, h⟩); exact hab h; exact hab h.symm⟩ }
      change Nat.card {φ : G_adj →g G.graph //
        (∀ u : Fin m, G.color (φ u) = c₀ u) ∧ (φ : Fin m → V) ∘ id = w} = 1
      have : Unique {φ : G_adj →g G.graph //
          (∀ u : Fin m, G.color (φ u) = c₀ u) ∧ (φ : Fin m → V) ∘ id = w} :=
        { default :=
            ⟨⟨w, by
                intro i j hij
                rcases hij with (⟨hi, hj⟩ | ⟨hi, hj⟩)
                · rw [hi, hj]; exact hAdj
                · rw [hi, hj]; exact hAdj.symm⟩,
             fun _ => rfl, rfl⟩
          uniq := fun ⟨φ, _, hφ⟩ => by
            apply Subtype.ext; ext i; exact congrFun hφ i }
      exact Nat.card_unique
    · intro c _ hcNe
      unfold coloredHomEval
      have hEmp : IsEmpty {φ : (adjPairColoredRooted k m hm a b hab c).graph →g G.graph //
          (∀ u, G.color (φ u) = c u) ∧
            (φ : Fin m → V) ∘ (adjPairColoredRooted k m hm a b hab c).label = w} := by
        refine ⟨fun ⟨φ, hc, hφ⟩ => hcNe ?_⟩
        funext i
        have hi : φ i = w i := congrFun hφ i
        rw [← hc i, hi]
      exact Nat.card_eq_zero.mpr (Or.inl hEmp)
    · intro hNotMem; exact False.elim (hNotMem hc₀Mem)
  · simp only [hAdj, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    unfold coloredHomEval
    have hEmp : IsEmpty {φ : (adjPairColoredRooted k m hm a b hab c).graph →g G.graph //
        (∀ u, G.color (φ u) = c u) ∧
          (φ : Fin m → V) ∘ (adjPairColoredRooted k m hm a b hab c).label = w} := by
      refine ⟨fun ⟨φ, _, hφ⟩ => hAdj ?_⟩
      have h1 : φ a = w a := congrFun hφ a
      have h2 : φ b = w b := congrFun hφ b
      have hEdge : G.graph.Adj (φ a) (φ b) := φ.map_rel (Or.inl ⟨rfl, rfl⟩)
      rwa [h1, h2] at hEdge
    exact Nat.card_eq_zero.mpr (Or.inl hEmp)

/-! ## 2. Realizable Complex Homomorphism Subspaces and Algebraic Operations -/

/-- Disjoint union of `m`-tuple domains `(Fin m → V₁) ⊕ (Fin m → V₂)`. -/
abbrev JointDom (m : ℕ) (V₁ V₂ : Type*) : Type _ :=
  (Fin m → V₁) ⊕ (Fin m → V₂)

/-- Complex joint evaluation vector of an `m`-labelled width-`≤ k` colored rooted graph on `(G₁, G₂)`. -/
noncomputable def jointVec {k m : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (F : ColoredRootedTWGraph k m) :
    JointDom m V₁ V₂ → ℂ
  | Sum.inl u => (coloredHomEval F G₁ u : ℂ)
  | Sum.inr v => (coloredHomEval F G₂ v : ℂ)

/-- `ℂ`-linear subspace of `JointDom m V₁ V₂ → ℂ` spanned by width-`≤ k` `m`-rooted colored graphs
with unlabelled internal vertex count `uCount ≤ U`. -/
noncomputable def realizedSubspace {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (k m U : ℕ) :
    Submodule ℂ (JointDom m V₁ V₂ → ℂ) :=
  Submodule.span ℂ {f : JointDom m V₁ V₂ → ℂ |
    ∃ F : ColoredRootedTWGraph k m, F.uCount ≤ U ∧ f = jointVec G₁ G₂ F}

lemma jointVec_mem_realizedSubspace {k m U : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (F : ColoredRootedTWGraph k m)
    (hU : F.uCount ≤ U) :
    jointVec G₁ G₂ F ∈ realizedSubspace G₁ G₂ k m U :=
  Submodule.subset_span ⟨F, hU, rfl⟩

lemma realizedSubspace_mono {k m U₁ U₂ : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (hU : U₁ ≤ U₂) :
    realizedSubspace G₁ G₂ k m U₁ ≤ realizedSubspace G₁ G₂ k m U₂ :=
  Submodule.span_mono fun _ ⟨F, hF, hf⟩ => ⟨F, le_trans hF hU, hf⟩

/-- Linear witness extraction: if `f ∈ realizedSubspace G₁ G₂ k k U` has unequal total sums over
`V₁^k` and `V₂^k`, then some single constituent colored graph `H` of treewidth `≤ k` and order
`≤ k + U` satisfies `coloredHomCount H G₁ ≠ coloredHomCount H G₂`. -/
lemma exists_colored_witness_of_mem_realizedSubspace {k U : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    {f : JointDom k V₁ V₂ → ℂ} (hf : f ∈ realizedSubspace G₁ G₂ k k U)
    (hSumNe : (∑ u : Fin k → V₁, f (Sum.inl u)) ≠ (∑ v : Fin k → V₂, f (Sum.inr v))) :
    ∃ (ord : ℕ) (H : ColoredGraph (Fin ord)),
      HasTreewidthAtMost k H.graph ∧ ord ≤ k + U ∧
        coloredHomCount H G₁ ≠ coloredHomCount H G₂ := by
  by_contra hNo
  push Not at hNo
  let diffMap : (JointDom k V₁ V₂ → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => (∑ u : Fin k → V₁, g (Sum.inl u)) - (∑ v : Fin k → V₂, g (Sum.inr v))
      map_add' := fun g₁ g₂ => by
        simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c g => by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring }
  have hKer : realizedSubspace G₁ G₂ k k U ≤ LinearMap.ker diffMap := by
    rw [realizedSubspace, Submodule.span_le]
    rintro _ ⟨F, hFU, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hEqNat : coloredHomCount F.toColoredGraph G₁ = coloredHomCount F.toColoredGraph G₂ :=
      hNo F.order F.toColoredGraph F.hasTreewidthAtMost
        (le_trans F.order_le_add_uCount (Nat.add_le_add_left hFU k))
    have h1 : (∑ u : Fin k → V₁, jointVec G₁ G₂ F (Sum.inl u)) =
        (coloredHomCount F.toColoredGraph G₁ : ℂ) := by
      simp only [jointVec, ← Nat.cast_sum, sum_coloredHomEval_eq_coloredHomCount]
    have h2 : (∑ v : Fin k → V₂, jointVec G₁ G₂ F (Sum.inr v)) =
        (coloredHomCount F.toColoredGraph G₂ : ℂ) := by
      simp only [jointVec, ← Nat.cast_sum, sum_coloredHomEval_eq_coloredHomCount]
    change (∑ u : Fin k → V₁, jointVec G₁ G₂ F (Sum.inl u)) -
        (∑ v : Fin k → V₂, jointVec G₁ G₂ F (Sum.inr v)) = 0
    rw [h1, h2, hEqNat, sub_self]
  have hfZero : diffMap f = 0 := hKer hf
  exact hSumNe (sub_eq_zero.mp hfZero)

/-- Pointwise (Hadamard) product preserves `realizedSubspace`, adding unlabelled budgets. -/
lemma hadamard_mem_realizedSubspace {k m U₁ U₂ : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    {f₁ f₂ : JointDom m V₁ V₂ → ℂ}
    (hf₁ : f₁ ∈ realizedSubspace G₁ G₂ k m U₁)
    (hf₂ : f₂ ∈ realizedSubspace G₁ G₂ k m U₂) :
    f₁ * f₂ ∈ realizedSubspace G₁ G₂ k m (U₁ + U₂) := by
  induction hf₁ using Submodule.span_induction with
  | mem g₁ hg₁ =>
      rcases hg₁ with ⟨F₁, hF₁, rfl⟩
      induction hf₂ using Submodule.span_induction with
      | mem g₂ hg₂ =>
          rcases hg₂ with ⟨F₂, hF₂, rfl⟩
          cases hGlue : glueColoredRooted F₁ F₂ with
          | none =>
              have hZero : jointVec G₁ G₂ F₁ * jointVec G₁ G₂ F₂ = 0 := by
                funext z
                cases z with
                | inl u =>
                    have h := glueColoredRooted_homEval F₁ F₂ G₁ u
                    rw [hGlue] at h
                    change (coloredHomEval F₁ G₁ u : ℂ) * (coloredHomEval F₂ G₁ u : ℂ) = 0
                    exact_mod_cast h
                | inr v =>
                    have h := glueColoredRooted_homEval F₁ F₂ G₂ v
                    rw [hGlue] at h
                    change (coloredHomEval F₁ G₂ v : ℂ) * (coloredHomEval F₂ G₂ v : ℂ) = 0
                    exact_mod_cast h
              rw [hZero]; exact Submodule.zero_mem _
          | some F =>
              have hEq : jointVec G₁ G₂ F₁ * jointVec G₁ G₂ F₂ = jointVec G₁ G₂ F := by
                funext z
                cases z with
                | inl u =>
                    have h := glueColoredRooted_homEval F₁ F₂ G₁ u
                    rw [hGlue] at h
                    change (coloredHomEval F₁ G₁ u : ℂ) * (coloredHomEval F₂ G₁ u : ℂ) =
                      (coloredHomEval F G₁ u : ℂ)
                    rw [h, Nat.cast_mul]
                | inr v =>
                    have h := glueColoredRooted_homEval F₁ F₂ G₂ v
                    rw [hGlue] at h
                    change (coloredHomEval F₁ G₂ v : ℂ) * (coloredHomEval F₂ G₂ v : ℂ) =
                      (coloredHomEval F G₂ v : ℂ)
                    rw [h, Nat.cast_mul]
              rw [hEq]
              exact jointVec_mem_realizedSubspace G₁ G₂ F
                (le_trans (glueColoredRooted_uCount_le F₁ F₂ F hGlue) (Nat.add_le_add hF₁ hF₂))
      | zero => simp
      | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
      | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx
  | zero => simp
  | add x y _ _ ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihx

/-- Conjugate transposition swapping boundary slots `a₀` and `b₀`. -/
def conjSwap {m : ℕ} {V₁ V₂ : Type*} [DecidableEq (Fin m)] (a₀ b₀ : Fin m)
    (f : JointDom m V₁ V₂ → ℂ) : JointDom m V₁ V₂ → ℂ
  | Sum.inl u => star (f (Sum.inl (u ∘ Equiv.swap a₀ b₀)))
  | Sum.inr v => star (f (Sum.inr (v ∘ Equiv.swap a₀ b₀)))

lemma conjSwap_conjSwap {m : ℕ} {V₁ V₂ : Type*} (a₀ b₀ : Fin m)
    (f : JointDom m V₁ V₂ → ℂ) :
    conjSwap a₀ b₀ (conjSwap a₀ b₀ f) = f := by
  funext z
  cases z with
  | inl u =>
      simp only [conjSwap, star_star]
      congr 2; funext i; simp
  | inr v =>
      simp only [conjSwap, star_star]
      congr 2; funext i; simp

lemma conjSwap_add {m : ℕ} {V₁ V₂ : Type*} (a₀ b₀ : Fin m)
    (f g : JointDom m V₁ V₂ → ℂ) :
    conjSwap a₀ b₀ (f + g) = conjSwap a₀ b₀ f + conjSwap a₀ b₀ g := by
  funext z; cases z <;> simp [conjSwap]

lemma conjSwap_smul {m : ℕ} {V₁ V₂ : Type*} (a₀ b₀ : Fin m)
    (c : ℂ) (f : JointDom m V₁ V₂ → ℂ) :
    conjSwap a₀ b₀ (c • f) = star c • conjSwap a₀ b₀ f := by
  funext z; cases z <;> simp [conjSwap]

lemma conjSwap_mem_realizedSubspace {k m U : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a₀ b₀ : Fin m)
    {f : JointDom m V₁ V₂ → ℂ} (hf : f ∈ realizedSubspace G₁ G₂ k m U) :
    conjSwap a₀ b₀ f ∈ realizedSubspace G₁ G₂ k m U := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨F, hFU, rfl⟩
      have hEq : conjSwap a₀ b₀ (jointVec G₁ G₂ F) =
          jointVec G₁ G₂ (permuteLabels (Equiv.swap a₀ b₀) F) := by
        funext z
        cases z with
        | inl u =>
            simp only [conjSwap, jointVec, permuteLabels_homEval, Complex.star_def,
              map_natCast]
        | inr v =>
            simp only [conjSwap, jointVec, permuteLabels_homEval, Complex.star_def,
              map_natCast]
      rw [hEq]
      exact jointVec_mem_realizedSubspace G₁ G₂ _ (by rwa [permuteLabels_uCount])
  | zero =>
      have h0 : conjSwap a₀ b₀ (0 : JointDom m V₁ V₂ → ℂ) = 0 := by
        funext z; cases z <;> simp [conjSwap]
      rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
      rw [conjSwap_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [conjSwap_smul]; exact Submodule.smul_mem _ (star c) ihx

/-- Coordinate-replacement lifting `JointDom k → JointDom (k + 1)` along slot `j : Fin k`. -/
def liftVec {k : ℕ} {V₁ V₂ : Type*} (j : Fin k)
    (f : JointDom k V₁ V₂ → ℂ) : JointDom (k + 1) V₁ V₂ → ℂ
  | Sum.inl u' => f (Sum.inl (Function.update (fun i => u' i.castSucc) j (u' (Fin.last k))))
  | Sum.inr v' => f (Sum.inr (Function.update (fun i => v' i.castSucc) j (v' (Fin.last k))))

private lemma eq_snoc_castSucc_last {k : ℕ} {α : Type*} (w' : Fin (k + 1) → α) :
    w' = Fin.snoc (fun i : Fin k => w' i.castSucc) (w' (Fin.last k)) := by
  funext idx
  refine Fin.lastCases ?_ (fun i => ?_) idx
  · simp
  · simp

lemma liftVec_mem_realizedSubspace {k U : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (j : Fin k)
    {f : JointDom k V₁ V₂ → ℂ} (hf : f ∈ realizedSubspace G₁ G₂ k k U) :
    liftVec j f ∈ realizedSubspace G₁ G₂ k (k + 1) U := by
  classical
  let Pal : Finset ℕ := Finset.univ.image G₁.color ∪ Finset.univ.image G₂.color
  have hPal₁ : ∀ u : V₁, G₁.color u ∈ Pal :=
    fun u => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  have hPal₂ : ∀ v : V₂, G₂.color v ∈ Pal :=
    fun v => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  induction hf using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨F, hFU, rfl⟩
      have hEq : liftVec j (jointVec G₁ G₂ F) =
          ∑ γ ∈ Pal, jointVec G₁ G₂ (liftSubstColored γ j F) := by
        funext z
        cases z with
        | inl u' =>
            let u : Fin k → V₁ := fun i => u' i.castSucc
            let x : V₁ := u' (Fin.last k)
            have hu' : u' = Fin.snoc u x := eq_snoc_castSucc_last u'
            simp only [Finset.sum_apply, liftVec, jointVec]
            conv_rhs =>
              arg 2; ext γ
              rw [hu', liftSubstColored_homEval γ j F G₁ u x]
            rw [Finset.sum_eq_single (G₁.color (u j))]
            · simp [u, x]
            · intro γ _ hNe; simp [hNe.symm]
            · intro hNotMem; exact False.elim (hNotMem (hPal₁ (u j)))
        | inr v' =>
            let v : Fin k → V₂ := fun i => v' i.castSucc
            let y : V₂ := v' (Fin.last k)
            have hv' : v' = Fin.snoc v y := eq_snoc_castSucc_last v'
            simp only [Finset.sum_apply, liftVec, jointVec]
            conv_rhs =>
              arg 2; ext γ
              rw [hv', liftSubstColored_homEval γ j F G₂ v y]
            rw [Finset.sum_eq_single (G₂.color (v j))]
            · simp [v, y]
            · intro γ _ hNe; simp [hNe.symm]
            · intro hNotMem; exact False.elim (hNotMem (hPal₂ (v j)))
      rw [hEq]
      exact Submodule.sum_mem _ fun γ _ =>
        jointVec_mem_realizedSubspace G₁ G₂ _ (le_trans (liftSubstColored_uCount_le γ j F) hFU)
  | zero =>
      have h0 : liftVec j (0 : JointDom k V₁ V₂ → ℂ) = 0 := by
        funext z; cases z <;> rfl
      rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
      have hAdd : liftVec j (x + y) = liftVec j x + liftVec j y := by
        funext z; cases z <;> rfl
      rw [hAdd]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
      have hSmul : liftVec j (c • x) = c • liftVec j x := by
        funext z; cases z <;> rfl
      rw [hSmul]; exact Submodule.smul_mem _ c ihx

/-- Summation over the `(k + 1)`-st slot `JointDom (k + 1) → JointDom k`. -/
noncomputable def forgetLastVec {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (g : JointDom (k + 1) V₁ V₂ → ℂ) : JointDom k V₁ V₂ → ℂ
  | Sum.inl u => ∑ x : V₁, g (Sum.inl (Fin.snoc u x))
  | Sum.inr v => ∑ y : V₂, g (Sum.inr (Fin.snoc v y))

lemma forgetLastVec_mem_realizedSubspace {k U : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    {g : JointDom (k + 1) V₁ V₂ → ℂ} (hg : g ∈ realizedSubspace G₁ G₂ k (k + 1) U) :
    forgetLastVec g ∈ realizedSubspace G₁ G₂ k k (U + 1) := by
  induction hg using Submodule.span_induction with
  | mem h hh =>
      rcases hh with ⟨F, hFU, rfl⟩
      have hEq : forgetLastVec (jointVec G₁ G₂ F) = jointVec G₁ G₂ (forgetLastColored F) := by
        funext z
        cases z with
        | inl u =>
            simp only [forgetLastVec, jointVec, forgetLastColored_homEval, Nat.cast_sum]
        | inr v =>
            simp only [forgetLastVec, jointVec, forgetLastColored_homEval, Nat.cast_sum]
      rw [hEq]
      exact jointVec_mem_realizedSubspace G₁ G₂ _
        (le_trans (forgetLastColored_uCount_le F) (Nat.add_le_add_right hFU 1))
  | zero =>
      have h0 : forgetLastVec (0 : JointDom (k + 1) V₁ V₂ → ℂ) = 0 := by
        funext z; cases z <;> simp [forgetLastVec]
      rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
      have hAdd : forgetLastVec (x + y) = forgetLastVec x + forgetLastVec y := by
        funext z; cases z <;> simp [forgetLastVec, Finset.sum_add_distrib]
      rw [hAdd]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
      have hSmul : forgetLastVec (c • x) = c • forgetLastVec x := by
        funext z; cases z <;> simp [forgetLastVec, ← Finset.mul_sum]
      rw [hSmul]; exact Submodule.smul_mem _ c ihx

/-- 2D slice matrix product along slots `(a₀, b₀)` (`uCount ≤ U₁ + U₂ + 1`). -/
noncomputable def sliceMul {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a₀ b₀ : Fin k) (f₁ f₂ : JointDom k V₁ V₂ → ℂ) : JointDom k V₁ V₂ → ℂ :=
  forgetLastVec (liftVec b₀ f₁ * liftVec a₀ f₂)

lemma sliceMul_apply_inl {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a₀ b₀ : Fin k) (f₁ f₂ : JointDom k V₁ V₂ → ℂ) (u : Fin k → V₁) :
    sliceMul a₀ b₀ f₁ f₂ (Sum.inl u) =
      ∑ x : V₁,
        f₁ (Sum.inl (Function.update u b₀ x)) * f₂ (Sum.inl (Function.update u a₀ x)) := by
  simp [sliceMul, forgetLastVec, liftVec]

lemma sliceMul_apply_inr {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a₀ b₀ : Fin k) (f₁ f₂ : JointDom k V₁ V₂ → ℂ) (v : Fin k → V₂) :
    sliceMul a₀ b₀ f₁ f₂ (Sum.inr v) =
      ∑ y : V₂,
        f₁ (Sum.inr (Function.update v b₀ y)) * f₂ (Sum.inr (Function.update v a₀ y)) := by
  simp [sliceMul, forgetLastVec, liftVec]

lemma sliceMul_mem_realizedSubspace {k U₁ U₂ : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a₀ b₀ : Fin k)
    {f₁ f₂ : JointDom k V₁ V₂ → ℂ}
    (hf₁ : f₁ ∈ realizedSubspace G₁ G₂ k k U₁)
    (hf₂ : f₂ ∈ realizedSubspace G₁ G₂ k k U₂) :
    sliceMul a₀ b₀ f₁ f₂ ∈ realizedSubspace G₁ G₂ k k (U₁ + U₂ + 1) :=
  forgetLastVec_mem_realizedSubspace G₁ G₂
    (hadamard_mem_realizedSubspace G₁ G₂
      (liftVec_mem_realizedSubspace G₁ G₂ b₀ hf₁)
      (liftVec_mem_realizedSubspace G₁ G₂ a₀ hf₂))

/-- Constant-`1` function on `JointDom m V₁ V₂` (`uCount = 0`). -/
lemma constOne_mem_realizedSubspace {k m : ℕ} (hm : m ≤ k + 1)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) :
    (1 : JointDom m V₁ V₂ → ℂ) ∈ realizedSubspace G₁ G₂ k m 0 := by
  classical
  let Pal : Finset ℕ := Finset.univ.image G₁.color ∪ Finset.univ.image G₂.color
  have hPal₁ : ∀ u : V₁, G₁.color u ∈ Pal :=
    fun u => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  have hPal₂ : ∀ v : V₂, G₂.color v ∈ Pal :=
    fun v => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hEq : (1 : JointDom m V₁ V₂ → ℂ) =
      ∑ c ∈ Fintype.piFinset (fun _ : Fin m => Pal),
        jointVec G₁ G₂ (idColoredRooted k m hm c) := by
    funext z
    cases z with
    | inl u =>
        simp only [Pi.one_apply, Finset.sum_apply, jointVec, idColoredRooted_homEval]
        rw [Finset.sum_eq_single (fun i => G₁.color (u i))]
        · simp
        · intro c _ hNe; simp [hNe.symm]
        · intro hNot; exact False.elim (hNot (Fintype.mem_piFinset.mpr fun i => hPal₁ (u i)))
    | inr v =>
        simp only [Pi.one_apply, Finset.sum_apply, jointVec, idColoredRooted_homEval]
        rw [Finset.sum_eq_single (fun i => G₂.color (v i))]
        · simp
        · intro c _ hNe; simp [hNe.symm]
        · intro hNot; exact False.elim (hNot (Fintype.mem_piFinset.mpr fun i => hPal₂ (v i)))
  rw [hEq]
  exact Submodule.sum_mem _ fun c _ =>
    jointVec_mem_realizedSubspace G₁ G₂ _ (by rw [idColoredRooted_uCount])

/-- `k`-multilinear neighbor aggregation `T(f₀, …, f_{k-1})` (`uCount ≤ k * U + 1`). -/
noncomputable def wlAgg {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (fs : Fin k → (JointDom k V₁ V₂ → ℂ)) : JointDom k V₁ V₂ → ℂ :=
  forgetLastVec (∏ j : Fin k, liftVec j (fs j))

lemma wlAgg_apply_inl {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (fs : Fin k → (JointDom k V₁ V₂ → ℂ)) (u : Fin k → V₁) :
    wlAgg fs (Sum.inl u) =
      ∑ x : V₁, ∏ j : Fin k, fs j (Sum.inl (Function.update u j x)) := by
  simp [wlAgg, forgetLastVec, Finset.prod_apply, liftVec]

lemma wlAgg_apply_inr {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (fs : Fin k → (JointDom k V₁ V₂ → ℂ)) (v : Fin k → V₂) :
    wlAgg fs (Sum.inr v) =
      ∑ y : V₂, ∏ j : Fin k, fs j (Sum.inr (Function.update v j y)) := by
  simp [wlAgg, forgetLastVec, Finset.prod_apply, liftVec]

lemma wlAgg_mem_realizedSubspace {k U : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (fs : Fin k → (JointDom k V₁ V₂ → ℂ))
    (hfs : ∀ j : Fin k, fs j ∈ realizedSubspace G₁ G₂ k k U) :
    wlAgg fs ∈ realizedSubspace G₁ G₂ k k (k * U + 1) := by
  have hProd : ∀ (S : Finset (Fin k)),
      (∏ j ∈ S, liftVec j (fs j)) ∈ realizedSubspace G₁ G₂ k (k + 1) (S.card * U) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Finset.card_empty, Nat.zero_mul]
        exact constOne_mem_realizedSubspace le_rfl G₁ G₂
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul,
          Nat.add_comm (s.card * U) U]
        exact hadamard_mem_realizedSubspace G₁ G₂
          (liftVec_mem_realizedSubspace G₁ G₂ a (hfs a)) ih
  have hUniv := hProd Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hUniv
  exact forgetLastVec_mem_realizedSubspace G₁ G₂ hUniv

/-! ### 2a. Atomic Equality, Adjacency, and Vertex-Color Indicators in `realizedSubspace 0` -/

noncomputable def eqPairVec {k : ℕ} {V₁ V₂ : Type*} (a b : Fin k) : JointDom k V₁ V₂ → ℂ := by
  classical
  exact fun z => match z with
    | Sum.inl u => if u a = u b then 1 else 0
    | Sum.inr v => if v a = v b then 1 else 0

lemma eqPairVec_mem_realizedSubspace {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a b : Fin k) (hab : a ≠ b) :
    eqPairVec a b ∈ realizedSubspace G₁ G₂ k k 0 := by
  classical
  let Pal : Finset ℕ := Finset.univ.image G₁.color ∪ Finset.univ.image G₂.color
  have hPal₁ : ∀ u : V₁, G₁.color u ∈ Pal :=
    fun u => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  have hPal₂ : ∀ v : V₂, G₂.color v ∈ Pal :=
    fun v => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hEq : (eqPairVec a b : JointDom k V₁ V₂ → ℂ) =
      ∑ c ∈ Fintype.piFinset (fun _ : Fin (k - 1) => Pal),
        jointVec G₁ G₂ (eqPairColoredRooted k k (Nat.le_succ k) a b hab c) := by
    funext z
    cases z with
    | inl u =>
        simp only [eqPairVec, Finset.sum_apply, jointVec, ← Nat.cast_sum,
          sum_eqPairColoredRooted_homEval k k (Nat.le_succ k) a b hab Pal G₁ hPal₁ u]
        split_ifs <;> simp
    | inr v =>
        simp only [eqPairVec, Finset.sum_apply, jointVec, ← Nat.cast_sum,
          sum_eqPairColoredRooted_homEval k k (Nat.le_succ k) a b hab Pal G₂ hPal₂ v]
        split_ifs <;> simp
  rw [hEq]
  exact Submodule.sum_mem _ fun c _ =>
    jointVec_mem_realizedSubspace G₁ G₂ _ (by rw [eqPairColoredRooted_uCount])

noncomputable def adjPairVec {k : ℕ} {V₁ V₂ : Type*}
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a b : Fin k) : JointDom k V₁ V₂ → ℂ := by
  classical
  exact fun z => match z with
    | Sum.inl u => if G₁.graph.Adj (u a) (u b) then 1 else 0
    | Sum.inr v => if G₂.graph.Adj (v a) (v b) then 1 else 0

lemma adjPairVec_mem_realizedSubspace {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a b : Fin k) (hab : a ≠ b) :
    adjPairVec G₁ G₂ a b ∈ realizedSubspace G₁ G₂ k k 0 := by
  classical
  let Pal : Finset ℕ := Finset.univ.image G₁.color ∪ Finset.univ.image G₂.color
  have hPal₁ : ∀ u : V₁, G₁.color u ∈ Pal :=
    fun u => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  have hPal₂ : ∀ v : V₂, G₂.color v ∈ Pal :=
    fun v => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hEq : adjPairVec G₁ G₂ a b =
      ∑ c ∈ Fintype.piFinset (fun _ : Fin k => Pal),
        jointVec G₁ G₂ (adjPairColoredRooted k k (Nat.le_succ k) a b hab c) := by
    funext z
    cases z with
    | inl u =>
        simp only [adjPairVec, Finset.sum_apply, jointVec, ← Nat.cast_sum,
          sum_adjPairColoredRooted_homEval k k (Nat.le_succ k) a b hab Pal G₁ hPal₁ u]
        split_ifs <;> simp
    | inr v =>
        simp only [adjPairVec, Finset.sum_apply, jointVec, ← Nat.cast_sum,
          sum_adjPairColoredRooted_homEval k k (Nat.le_succ k) a b hab Pal G₂ hPal₂ v]
        split_ifs <;> simp
  rw [hEq]
  exact Submodule.sum_mem _ fun c _ =>
    jointVec_mem_realizedSubspace G₁ G₂ _ (by rw [adjPairColoredRooted_uCount])

def colorCoordVec {k : ℕ} {V₁ V₂ : Type*}
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (i : Fin k) (γ : ℕ) : JointDom k V₁ V₂ → ℂ
  | Sum.inl u => if G₁.color (u i) = γ then 1 else 0
  | Sum.inr v => if G₂.color (v i) = γ then 1 else 0

lemma colorCoordVec_mem_realizedSubspace {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (i : Fin k) (γ : ℕ) :
    colorCoordVec G₁ G₂ i γ ∈ realizedSubspace G₁ G₂ k k 0 := by
  classical
  let Pal : Finset ℕ := Finset.univ.image G₁.color ∪ Finset.univ.image G₂.color
  have hPal₁ : ∀ u : V₁, G₁.color u ∈ Pal :=
    fun u => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  have hPal₂ : ∀ v : V₂, G₂.color v ∈ Pal :=
    fun v => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  let S_col : Finset (Fin k → ℕ) :=
    (Fintype.piFinset (fun _ : Fin k => Pal)).filter (fun c => c i = γ)
  have hEq : colorCoordVec G₁ G₂ i γ =
      ∑ c ∈ S_col, jointVec G₁ G₂ (idColoredRooted k k (Nat.le_succ k) c) := by
    funext z
    cases z with
    | inl u =>
        simp only [colorCoordVec, Finset.sum_apply, jointVec, idColoredRooted_homEval]
        by_cases hCol : G₁.color (u i) = γ
        · simp only [hCol, ↓reduceIte]
          rw [Finset.sum_eq_single (fun j => G₁.color (u j))]
          · simp
          · intro c _ hNe; simp [hNe.symm]
          · intro hNot
            exfalso; apply hNot
            exact Finset.mem_filter.mpr
              ⟨Fintype.mem_piFinset.mpr fun j => hPal₁ (u j), hCol⟩
        · simp only [hCol, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun c hc => ?_
          have hci : c i = γ := (Finset.mem_filter.mp hc).2
          have hNe : (fun j => G₁.color (u j)) ≠ c := fun h => hCol (congrFun h i ▸ hci)
          simp [hNe]
    | inr v =>
        simp only [colorCoordVec, Finset.sum_apply, jointVec, idColoredRooted_homEval]
        by_cases hCol : G₂.color (v i) = γ
        · simp only [hCol, ↓reduceIte]
          rw [Finset.sum_eq_single (fun j => G₂.color (v j))]
          · simp
          · intro c _ hNe; simp [hNe.symm]
          · intro hNot
            exfalso; apply hNot
            exact Finset.mem_filter.mpr
              ⟨Fintype.mem_piFinset.mpr fun j => hPal₂ (v j), hCol⟩
        · simp only [hCol, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun c hc => ?_
          have hci : c i = γ := (Finset.mem_filter.mp hc).2
          have hNe : (fun j => G₂.color (v j)) ≠ c := fun h => hCol (congrFun h i ▸ hci)
          simp [hNe]
  rw [hEq]
  exact Submodule.sum_mem _ fun c _ =>
    jointVec_mem_realizedSubspace G₁ G₂ _ (by rw [idColoredRooted_uCount])

/-! ## 3. Direct `C*`-Subspace Closure Chain and `log n`-Free Witness Extraction -/

/-! ### 3a. Single-Vertex Colored Witnesses for Unequal-Order and Small (`|V| ≤ 1`) Base Cases -/

lemma singleVertex_coloredHomCount {k : ℕ} {V : Type*} [Fintype V]
    (G : ColoredGraph V) (γ : ℕ) :
    by
      classical
      exact coloredHomCount (idColoredRooted k 1 (Nat.succ_le_succ (Nat.zero_le k))
        (fun _ => γ)).toColoredGraph G =
          (Finset.univ.filter (fun x : V => G.color x = γ)).card := by
  classical
  rw [← sum_coloredHomEval_eq_coloredHomCount]
  simp only [idColoredRooted_homEval]
  let e : (Fin 1 → V) ≃ V :=
    { toFun := fun w => w 0
      invFun := fun x _ => x
      left_inv := fun w => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun x : V => if G.color x = γ then 1 else 0)]
  · simp
  · intro w
    have hiff : ((fun i : Fin 1 => G.color (w i)) = fun _ => γ) ↔ G.color (w 0) = γ :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
    simp [e, hiff]

lemma one_le_twLogFreeWitnessBound {n k : ℕ} (hk : 2 ≤ k) :
    1 ≤ twLogFreeWitnessBound n k :=
  Nat.one_le_pow _ _ (by omega)

/-- If `|V₁| ≠ |V₂|`, some `1`-vertex colored graph separates `G₁` and `G₂`. -/
lemma exists_colored_witness_of_card_ne {n k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (hCardNe : Fintype.card V₁ ≠ Fintype.card V₂) :
    ∃ (ord : ℕ) (H : ColoredGraph (Fin ord)),
      HasTreewidthAtMost k H.graph ∧ ord ≤ twLogFreeWitnessBound n k ∧
        coloredHomCount H G₁ ≠ coloredHomCount H G₂ := by
  classical
  let Pal : Finset ℕ := Finset.univ.image G₁.color ∪ Finset.univ.image G₂.color
  have hSum₁ : ∑ γ ∈ Pal, (Finset.univ.filter (fun x : V₁ => G₁.color x = γ)).card =
      Fintype.card V₁ := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := G₁.color) (s := (Finset.univ : Finset V₁)) (t := Pal)
      (fun x _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    simpa using h.symm
  have hSum₂ : ∑ γ ∈ Pal, (Finset.univ.filter (fun y : V₂ => G₂.color y = γ)).card =
      Fintype.card V₂ := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := G₂.color) (s := (Finset.univ : Finset V₂)) (t := Pal)
      (fun y _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
    simpa using h.symm
  have hExists : ∃ γ ∈ Pal,
      (Finset.univ.filter (fun x : V₁ => G₁.color x = γ)).card ≠
        (Finset.univ.filter (fun y : V₂ => G₂.color y = γ)).card := by
    by_contra hAll
    push Not at hAll
    apply hCardNe
    rw [← hSum₁, ← hSum₂]
    exact Finset.sum_congr rfl fun γ hγ => hAll γ hγ
  rcases hExists with ⟨γ, _, hNe⟩
  let F := idColoredRooted k 1 (Nat.succ_le_succ (Nat.zero_le k)) (fun _ => γ)
  refine ⟨F.order, F.toColoredGraph, F.hasTreewidthAtMost, ?_, ?_⟩
  · change 1 ≤ twLogFreeWitnessBound n k
    exact one_le_twLogFreeWitnessBound hk
  · rwa [singleVertex_coloredHomCount (k := k) G₁ γ,
      singleVertex_coloredHomCount (k := k) G₂ γ]

/-- Equal-order graphs of size `≤ 1` distinguished by pure `k`-WL (`k ≥ 2`) admit a `1`-vertex witness. -/
lemma exists_colored_witness_of_card_le_one {n k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (hCardEq : Fintype.card V₁ = Fintype.card V₂)
    (hLeOne : Fintype.card V₁ ≤ 1)
    (hDist : coloredPureKwlDistinguishable k G₁ G₂) :
    ∃ (ord : ℕ) (H : ColoredGraph (Fin ord)),
      HasTreewidthAtMost k H.graph ∧ ord ≤ twLogFreeWitnessBound n k ∧
        coloredHomCount H G₁ ≠ coloredHomCount H G₂ := by
  classical
  have hCases : Fintype.card V₁ = 0 ∨ Fintype.card V₁ = 1 := by omega
  rcases hCases with h0 | h1
  · exfalso
    have : IsEmpty V₁ := Fintype.card_eq_zero_iff.mp h0
    have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (hCardEq.symm.trans h0)
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    rcases hDist with ⟨t, c, hcNe⟩
    have hE₁ : (Finset.univ.filter (fun u : Fin k → V₁ =>
        coloredPureKwlColor k G₁ t u = c)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    have hE₂ : (Finset.univ.filter (fun v : Fin k → V₂ =>
        coloredPureKwlColor k G₂ t v = c)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    exact hcNe (hE₁.trans hE₂.symm)
  · obtain ⟨x₀, hx₀⟩ := Fintype.card_eq_one_iff.mp h1
    obtain ⟨y₀, hy₀⟩ := Fintype.card_eq_one_iff.mp (hCardEq.symm.trans h1)
    by_cases hColNe : G₁.color x₀ ≠ G₂.color y₀
    · let F := idColoredRooted k 1 (Nat.succ_le_succ (Nat.zero_le k)) (fun _ => G₁.color x₀)
      refine ⟨F.order, F.toColoredGraph, F.hasTreewidthAtMost,
        one_le_twLogFreeWitnessBound hk, ?_⟩
      rw [singleVertex_coloredHomCount (k := k) G₁ (G₁.color x₀),
        singleVertex_coloredHomCount (k := k) G₂ (G₁.color x₀)]
      have hF₁ : Finset.univ.filter (fun x : V₁ => G₁.color x = G₁.color x₀) = {x₀} := by
        ext x; simp [hx₀ x]
      have hF₂ : Finset.univ.filter (fun y : V₂ => G₂.color y = G₁.color x₀) = ∅ := by
        ext y; simp [hy₀ y, Ne.symm hColNe]
      rw [hF₁, hF₂, Finset.card_singleton, Finset.card_empty]
      exact Nat.one_ne_zero
    · exfalso
      push Not at hColNe
      have hUniv₁ : (Finset.univ : Finset V₁) = {x₀} := by ext x; simp [hx₀ x]
      have hUniv₂ : (Finset.univ : Finset V₂) = {y₀} := by ext y; simp [hy₀ y]
      have hColorEq : ∀ t : ℕ,
          coloredPureKwlColor k G₁ t (fun _ => x₀) =
            coloredPureKwlColor k G₂ t (fun _ => y₀) := by
        intro t
        induction t with
        | zero =>
            dsimp [coloredPureKwlColor, coloredTupleAtp]
            apply Prod.ext
            · funext _; exact hColNe
            · funext i j; simp [tupleAtp]
        | succ t ih =>
            dsimp [coloredPureKwlColor]
            apply Prod.ext ih
            rw [hUniv₁, hUniv₂]
            simp only [Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_inj]
            funext j
            have hUpd₁ : Function.update (fun _ : Fin k => x₀) j x₀ = (fun _ => x₀) := by
              funext i; by_cases h : i = j <;> simp [h]
            have hUpd₂ : Function.update (fun _ : Fin k => y₀) j y₀ = (fun _ => y₀) := by
              funext i; by_cases h : i = j <;> simp [h]
            rw [hUpd₁, hUpd₂, ih]
      rcases hDist with ⟨t, c, hcNe⟩
      have hTuple₁ : ∀ u : Fin k → V₁, u = (fun _ => x₀) :=
        fun u => funext fun i => hx₀ (u i)
      have hTuple₂ : ∀ v : Fin k → V₂, v = (fun _ => y₀) :=
        fun v => funext fun i => hy₀ (v i)
      have hTUniv₁ : (Finset.univ : Finset (Fin k → V₁)) = {fun _ => x₀} := by
        ext u; simp [hTuple₁ u]
      have hTUniv₂ : (Finset.univ : Finset (Fin k → V₂)) = {fun _ => y₀} := by
        ext v; simp [hTuple₂ v]
      rw [hTUniv₁, hTUniv₂, Finset.filter_singleton, Finset.filter_singleton,
        hColorEq t] at hcNe
      split_ifs at hcNe <;> simp at hcNe

/-! ### 3b. Currying Equivalence into `Fin (2 m₀^{k-2}) → Matrix (Fin m₀) (Fin m₀) ℂ` -/

/-- Split a `k`-tuple (`k ≥ 2`) into its `(k - 2)`-prefix and its last two slots `(k - 2, k - 1)`. -/
def tupleSplitEquiv {k m₀ : ℕ} (hk : 2 ≤ k) {V : Type*} (e : Fin m₀ ≃ V) :
    ((Fin (k - 2) → Fin m₀) × Fin m₀ × Fin m₀) ≃ (Fin k → V) where
  toFun := fun ⟨p, r, c⟩ i =>
    e (if hi : i.val < k - 2 then p ⟨i.val, hi⟩
       else if i.val = k - 2 then r else c)
  invFun := fun u =>
    (fun j => e.symm (u ⟨j.val, by omega⟩),
     e.symm (u ⟨k - 2, by omega⟩),
     e.symm (u ⟨k - 1, by omega⟩))
  left_inv := fun ⟨p, r, c⟩ => by
    apply Prod.ext
    · funext j; simp [j.isLt]
    · apply Prod.ext
      · simp
      · have h1 : ¬ (k - 1 < k - 2) := by omega
        have h2 : k - 1 ≠ k - 2 := by omega
        simp [h1, h2]
  right_inv := fun u => by
    funext i
    by_cases h1 : i.val < k - 2
    · simp [h1]
    · by_cases h2 : i.val = k - 2
      · have hEq : (⟨k - 2, by omega⟩ : Fin k) = i := Fin.ext h2.symm
        simp [h2, hEq]
      · have h3 : i.val = k - 1 := by omega
        have hEq : (⟨k - 1, by omega⟩ : Fin k) = i := Fin.ext h3.symm
        simp [h1, h2, hEq]

lemma tupleSplitEquiv_apply_a0 {k m₀ : ℕ} (hk : 2 ≤ k) {V : Type*} (e : Fin m₀ ≃ V)
    (p : Fin (k - 2) → Fin m₀) (r c : Fin m₀) :
    tupleSplitEquiv hk e (p, r, c) ⟨k - 2, by omega⟩ = e r := by
  simp [tupleSplitEquiv]

lemma tupleSplitEquiv_apply_b0 {k m₀ : ℕ} (hk : 2 ≤ k) {V : Type*} (e : Fin m₀ ≃ V)
    (p : Fin (k - 2) → Fin m₀) (r c : Fin m₀) :
    tupleSplitEquiv hk e (p, r, c) ⟨k - 1, by omega⟩ = e c := by
  have h1 : ¬ (k - 1 < k - 2) := by omega
  have h2 : k - 1 ≠ k - 2 := by omega
  simp [tupleSplitEquiv, h1, h2]

lemma tupleSplitEquiv_update_a0 {k m₀ : ℕ} (hk : 2 ≤ k) {V : Type*} (e : Fin m₀ ≃ V)
    (p : Fin (k - 2) → Fin m₀) (r c s : Fin m₀) :
    Function.update (tupleSplitEquiv hk e (p, r, c)) ⟨k - 2, by omega⟩ (e s) =
      tupleSplitEquiv hk e (p, s, c) := by
  funext i
  by_cases hi : i = ⟨k - 2, by omega⟩
  · subst hi; simp [tupleSplitEquiv]
  · have hVal : i.val ≠ k - 2 := fun h => hi (Fin.ext h)
    simp [Function.update_of_ne hi, tupleSplitEquiv, hVal]

lemma tupleSplitEquiv_update_b0 {k m₀ : ℕ} (hk : 2 ≤ k) {V : Type*} (e : Fin m₀ ≃ V)
    (p : Fin (k - 2) → Fin m₀) (r c s : Fin m₀) :
    Function.update (tupleSplitEquiv hk e (p, r, c)) ⟨k - 1, by omega⟩ (e s) =
      tupleSplitEquiv hk e (p, r, s) := by
  funext i
  by_cases hi : i = ⟨k - 1, by omega⟩
  · subst hi
    have h1 : ¬ (k - 1 < k - 2) := by omega
    have h2 : k - 1 ≠ k - 2 := by omega
    simp [tupleSplitEquiv, h1, h2]
  · have hVal : i.val ≠ k - 1 := fun h => hi (Fin.ext h)
    by_cases h1 : i.val < k - 2
    · simp [Function.update_of_ne hi, tupleSplitEquiv, h1]
    · have h2 : i.val = k - 2 := by omega
      simp [Function.update_of_ne hi, tupleSplitEquiv, h2]

lemma tupleSplitEquiv_comp_swap {k m₀ : ℕ} (hk : 2 ≤ k) {V : Type*} (e : Fin m₀ ≃ V)
    (p : Fin (k - 2) → Fin m₀) (r c : Fin m₀) :
    tupleSplitEquiv hk e (p, r, c) ∘ Equiv.swap ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ =
      tupleSplitEquiv hk e (p, c, r) := by
  let a₀ : Fin k := ⟨k - 2, by omega⟩
  let b₀ : Fin k := ⟨k - 1, by omega⟩
  funext i
  by_cases ha : i = a₀
  · subst ha
    change tupleSplitEquiv hk e (p, r, c) (Equiv.swap a₀ b₀ a₀) =
      tupleSplitEquiv hk e (p, c, r) a₀
    rw [Equiv.swap_apply_left, tupleSplitEquiv_apply_b0, tupleSplitEquiv_apply_a0]
  · by_cases hb : i = b₀
    · subst hb
      change tupleSplitEquiv hk e (p, r, c) (Equiv.swap a₀ b₀ b₀) =
        tupleSplitEquiv hk e (p, c, r) b₀
      rw [Equiv.swap_apply_right, tupleSplitEquiv_apply_a0, tupleSplitEquiv_apply_b0]
    · change tupleSplitEquiv hk e (p, r, c) (Equiv.swap a₀ b₀ i) =
        tupleSplitEquiv hk e (p, c, r) i
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      have hLt : i.val < k - 2 := by
        have hna : i.val ≠ k - 2 := fun h => ha (Fin.ext h)
        have hnb : i.val ≠ k - 1 := fun h => hb (Fin.ext h)
        omega
      simp [tupleSplitEquiv, hLt]

/-- Prefix index domain `(Fin (k - 2) → Fin m₀) ⊕ (Fin (k - 2) → Fin m₀)` of size `2 m₀^{k-2}`. -/
abbrev PrefixDom (k m₀ : ℕ) : Type :=
  (Fin (k - 2) → Fin m₀) ⊕ (Fin (k - 2) → Fin m₀)

/-- `ℂ`-linear equivalence between `JointDom k V₁ V₂ → ℂ` and
`Fin (Fintype.card (PrefixDom k m₀)) → Matrix (Fin m₀) (Fin m₀) ℂ`. -/
noncomputable def toPiMatEquiv {k m₀ : ℕ} (hk : 2 ≤ k) {V₁ V₂ : Type*}
    (e₁ : Fin m₀ ≃ V₁) (e₂ : Fin m₀ ≃ V₂)
    (ePref : PrefixDom k m₀ ≃ Fin (Fintype.card (PrefixDom k m₀))) :
    (JointDom k V₁ V₂ → ℂ) ≃ₗ[ℂ]
      (Fin (Fintype.card (PrefixDom k m₀)) → Matrix (Fin m₀) (Fin m₀) ℂ) where
  toFun := fun f idx =>
    match ePref.symm idx with
    | Sum.inl p => Matrix.of fun r c => f (Sum.inl (tupleSplitEquiv hk e₁ (p, r, c)))
    | Sum.inr p => Matrix.of fun r c => f (Sum.inr (tupleSplitEquiv hk e₂ (p, r, c)))
  invFun := fun M z =>
    match z with
    | Sum.inl u =>
        let prc := (tupleSplitEquiv hk e₁).symm u
        M (ePref (Sum.inl prc.1)) prc.2.1 prc.2.2
    | Sum.inr v =>
        let prc := (tupleSplitEquiv hk e₂).symm v
        M (ePref (Sum.inr prc.1)) prc.2.1 prc.2.2
  left_inv := fun f => by
    funext z
    cases z with
    | inl u =>
        dsimp
        rw [ePref.symm_apply_apply]
        simp
    | inr v =>
        dsimp
        rw [ePref.symm_apply_apply]
        simp
  right_inv := fun M => by
    funext idx
    ext r c
    rcases hIdx : ePref.symm idx with p | p
    · have hApp : ePref (Sum.inl p) = idx := by rw [← hIdx, ePref.apply_symm_apply]
      simp [hIdx, hApp]
    · have hApp : ePref (Sum.inr p) = idx := by rw [← hIdx, ePref.apply_symm_apply]
      simp [hIdx, hApp]
  map_add' := fun f g => by
    funext idx; ext r c
    simp only [Pi.add_apply, Matrix.add_apply]
    rcases ePref.symm idx with p | p <;> rfl
  map_smul' := fun α f => by
    funext idx; ext r c
    simp only [Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    rcases ePref.symm idx with p | p <;> rfl

lemma toPiMatEquiv_eqPairVec {k m₀ : ℕ} (hk : 2 ≤ k) {V₁ V₂ : Type*}
    (e₁ : Fin m₀ ≃ V₁) (e₂ : Fin m₀ ≃ V₂)
    (ePref : PrefixDom k m₀ ≃ Fin (Fintype.card (PrefixDom k m₀))) :
    toPiMatEquiv hk e₁ e₂ ePref (eqPairVec ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩) = 1 := by
  funext idx; ext r c
  dsimp [toPiMatEquiv]
  rcases ePref.symm idx with p | p
  · simp [eqPairVec, tupleSplitEquiv_apply_a0, tupleSplitEquiv_apply_b0, e₁.injective.eq_iff,
      Matrix.one_apply]
  · simp [eqPairVec, tupleSplitEquiv_apply_a0, tupleSplitEquiv_apply_b0, e₂.injective.eq_iff,
      Matrix.one_apply]

lemma toPiMatEquiv_conjSwap {k m₀ : ℕ} (hk : 2 ≤ k) {V₁ V₂ : Type*}
    (e₁ : Fin m₀ ≃ V₁) (e₂ : Fin m₀ ≃ V₂)
    (ePref : PrefixDom k m₀ ≃ Fin (Fintype.card (PrefixDom k m₀)))
    (f : JointDom k V₁ V₂ → ℂ) :
    toPiMatEquiv hk e₁ e₂ ePref (conjSwap ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ f) =
      star (toPiMatEquiv hk e₁ e₂ ePref f) := by
  funext idx; ext r c
  change (toPiMatEquiv hk e₁ e₂ ePref (conjSwap ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ f) idx) r c =
    star ((toPiMatEquiv hk e₁ e₂ ePref f idx) c r)
  dsimp [toPiMatEquiv]
  rcases ePref.symm idx with p | p
  · simp [conjSwap, tupleSplitEquiv_comp_swap]
  · simp [conjSwap, tupleSplitEquiv_comp_swap]

lemma toPiMatEquiv_sliceMul {k m₀ : ℕ} (hk : 2 ≤ k) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e₁ : Fin m₀ ≃ V₁) (e₂ : Fin m₀ ≃ V₂)
    (ePref : PrefixDom k m₀ ≃ Fin (Fintype.card (PrefixDom k m₀)))
    (f₁ f₂ : JointDom k V₁ V₂ → ℂ) :
    toPiMatEquiv hk e₁ e₂ ePref (sliceMul ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ f₁ f₂) =
      toPiMatEquiv hk e₁ e₂ ePref f₁ * toPiMatEquiv hk e₁ e₂ ePref f₂ := by
  funext idx; ext r c
  change (toPiMatEquiv hk e₁ e₂ ePref
      (sliceMul ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ f₁ f₂) idx) r c =
    ∑ s : Fin m₀, (toPiMatEquiv hk e₁ e₂ ePref f₁ idx) r s *
      (toPiMatEquiv hk e₁ e₂ ePref f₂ idx) s c
  dsimp [toPiMatEquiv]
  rcases ePref.symm idx with p | p
  · simp only [Matrix.of_apply, sliceMul_apply_inl]
    rw [← e₁.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tupleSplitEquiv_update_b0, tupleSplitEquiv_update_a0]
  · simp only [Matrix.of_apply, sliceMul_apply_inr]
    rw [← e₂.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tupleSplitEquiv_update_b0, tupleSplitEquiv_update_a0]

/-! ### 3c. Subspace Closure Chain, Stabilization Bound, and Pure `k`-WL Indicator Recovery -/

/-- Unlabelled internal-vertex budget `U(s)` at step `s` of the direct subspace closure chain:
`U(0) = U(1) = 0` and `U(s + 1) = k · U(s) + 1` for `s ≥ 1`. -/
def uBound (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | s + 2 => k * uBound k (s + 1) + 1

lemma add_uBound_le_pow {k : ℕ} (hk : 2 ≤ k) :
    ∀ {s : ℕ}, 1 ≤ s → k + uBound k s ≤ k ^ s
  | 0, hs => by omega
  | 1, _ => by simp [uBound]
  | m + 2, _ => by
      have ih : k + uBound k (m + 1) ≤ k ^ (m + 1) := add_uBound_le_pow hk (by omega)
      have h2 : uBound k (m + 1) + 2 ≤ k ^ (m + 1) := by omega
      calc
        k + uBound k (m + 2) = k + (k * uBound k (m + 1) + 1) := rfl
        _ = k * (uBound k (m + 1) + 1) + 1 := by ring
        _ ≤ k * (uBound k (m + 1) + 1) + k := Nat.add_le_add_left (by omega) _
        _ = k * (uBound k (m + 1) + 2) := by ring
        _ ≤ k * k ^ (m + 1) := Nat.mul_le_mul_left k h2
        _ = k ^ (m + 2) := by ring

/-- `conjSwap`-symmetrized `ℂ`-linear span of a generator set `S`. -/
def symmSpan {m : ℕ} {V₁ V₂ : Type*} (a₀ b₀ : Fin m)
    (S : Set (JointDom m V₁ V₂ → ℂ)) : Submodule ℂ (JointDom m V₁ V₂ → ℂ) :=
  Submodule.span ℂ (S ∪ conjSwap a₀ b₀ '' S)

lemma subset_symmSpan {m : ℕ} {V₁ V₂ : Type*} (a₀ b₀ : Fin m)
    (S : Set (JointDom m V₁ V₂ → ℂ)) :
    S ⊆ (symmSpan a₀ b₀ S : Set (JointDom m V₁ V₂ → ℂ)) :=
  fun _ hx => Submodule.subset_span (Or.inl hx)

lemma conjSwap_mem_symmSpan {m : ℕ} {V₁ V₂ : Type*} (a₀ b₀ : Fin m)
    (S : Set (JointDom m V₁ V₂ → ℂ)) {f : JointDom m V₁ V₂ → ℂ}
    (hf : f ∈ symmSpan a₀ b₀ S) :
    conjSwap a₀ b₀ f ∈ symmSpan a₀ b₀ S := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
      rcases hg with hgS | ⟨h, hhS, rfl⟩
      · exact Submodule.subset_span (Or.inr ⟨g, hgS, rfl⟩)
      · rw [conjSwap_conjSwap]; exact Submodule.subset_span (Or.inl hhS)
  | zero =>
      have h0 : conjSwap a₀ b₀ (0 : JointDom m V₁ V₂ → ℂ) = 0 := by
        funext z; cases z <;> simp [conjSwap]
      rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
      rw [conjSwap_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [conjSwap_smul]; exact Submodule.smul_mem _ (star c) ihx

lemma symmSpan_le_realizedSubspace {k m U : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a₀ b₀ : Fin m)
    {S : Set (JointDom m V₁ V₂ → ℂ)}
    (hS : S ⊆ (realizedSubspace G₁ G₂ k m U : Set (JointDom m V₁ V₂ → ℂ))) :
    symmSpan a₀ b₀ S ≤ realizedSubspace G₁ G₂ k m U := by
  rw [symmSpan, Submodule.span_le]
  rintro _ (hx | ⟨y, hy, rfl⟩)
  · exact hS hx
  · exact conjSwap_mem_realizedSubspace G₁ G₂ a₀ b₀ (hS hy)

/-- Atomic step-`1` generators: `1`, `eqPairVec`, `adjPairVec`, and `colorCoordVec`. -/
def atomGenSet {k : ℕ} {V₁ V₂ : Type*}
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) :
    Set (JointDom k V₁ V₂ → ℂ) :=
  {(1 : JointDom k V₁ V₂ → ℂ)}
    ∪ {f | ∃ a b : Fin k, a ≠ b ∧ f = eqPairVec a b}
    ∪ {f | ∃ a b : Fin k, a ≠ b ∧ f = adjPairVec G₁ G₂ a b}
    ∪ {f | ∃ (i : Fin k) (γ : ℕ), f = colorCoordVec G₁ G₂ i γ}

/-- Recursive step generator set closing `M` under Hadamard product, 2D slice matrix product,
and `k`-ary WL neighbor aggregation. -/
def stepGenSet {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a₀ b₀ : Fin k) (M : Submodule ℂ (JointDom k V₁ V₂ → ℂ)) :
    Set (JointDom k V₁ V₂ → ℂ) :=
  (M : Set (JointDom k V₁ V₂ → ℂ))
    ∪ {h | ∃ f ∈ M, ∃ g ∈ M, h = f * g}
    ∪ {h | ∃ f ∈ M, ∃ g ∈ M, h = sliceMul a₀ b₀ f g}
    ∪ {h | ∃ fs : Fin k → (JointDom k V₁ V₂ → ℂ), (∀ j, fs j ∈ M) ∧ h = wlAgg fs}

/-- Direct `C*`-subspace closure chain `W(s)` (`s : ℕ`). -/
noncomputable def wlChain {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a₀ b₀ : Fin k) :
    ℕ → Submodule ℂ (JointDom k V₁ V₂ → ℂ)
  | 0 => Submodule.span ℂ {eqPairVec a₀ b₀}
  | 1 => symmSpan a₀ b₀ (atomGenSet G₁ G₂)
  | s + 2 => symmSpan a₀ b₀ (stepGenSet a₀ b₀ (wlChain G₁ G₂ a₀ b₀ (s + 1)))

lemma wlChain_mono {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a₀ b₀ : Fin k) (hab : a₀ ≠ b₀) :
    ∀ s : ℕ, wlChain G₁ G₂ a₀ b₀ s ≤ wlChain G₁ G₂ a₀ b₀ (s + 1)
  | 0 => by
      rw [wlChain, wlChain, Submodule.span_singleton_le_iff_mem]
      exact subset_symmSpan a₀ b₀ _ (Or.inl (Or.inl (Or.inr ⟨a₀, b₀, hab, rfl⟩)))
  | s + 1 => by
      intro f hf
      exact subset_symmSpan a₀ b₀ _ (Or.inl (Or.inl (Or.inl hf)))

lemma wlChain_mono_le {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a₀ b₀ : Fin k) (hab : a₀ ≠ b₀)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    wlChain G₁ G₂ a₀ b₀ s₁ ≤ wlChain G₁ G₂ a₀ b₀ s₂ := by
  induction hs with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (wlChain_mono G₁ G₂ a₀ b₀ hab m)

lemma wlChain_conjSwap {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a₀ b₀ : Fin k) :
    ∀ (s : ℕ) {f : JointDom k V₁ V₂ → ℂ},
      f ∈ wlChain G₁ G₂ a₀ b₀ s → conjSwap a₀ b₀ f ∈ wlChain G₁ G₂ a₀ b₀ s
  | 0, f, hf => by
      rw [wlChain, Submodule.mem_span_singleton] at hf ⊢
      rcases hf with ⟨c, rfl⟩
      refine ⟨star c, ?_⟩
      rw [conjSwap_smul]
      congr 1
      funext z
      cases z with
      | inl u =>
          unfold conjSwap eqPairVec
          simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          by_cases h : u a₀ = u b₀
          · simp [h]
          · have h' : u b₀ ≠ u a₀ := Ne.symm h
            simp [h, h']
      | inr v =>
          unfold conjSwap eqPairVec
          simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          by_cases h : v a₀ = v b₀
          · simp [h]
          · have h' : v b₀ ≠ v a₀ := Ne.symm h
            simp [h, h']
  | 1, _, hf => conjSwap_mem_symmSpan a₀ b₀ _ hf
  | _ + 2, _, hf => conjSwap_mem_symmSpan a₀ b₀ _ hf

lemma wlChain_le_realizedSubspace {k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (a₀ b₀ : Fin k) (hab : a₀ ≠ b₀) :
    ∀ s : ℕ, wlChain G₁ G₂ a₀ b₀ s ≤ realizedSubspace G₁ G₂ k k (uBound k s)
  | 0 => by
      rw [wlChain, uBound, Submodule.span_singleton_le_iff_mem]
      exact eqPairVec_mem_realizedSubspace G₁ G₂ a₀ b₀ hab
  | 1 => by
      rw [wlChain, uBound]
      refine symmSpan_le_realizedSubspace G₁ G₂ a₀ b₀ ?_
      rintro f (((rfl | ⟨a, b, hne, rfl⟩) | ⟨a, b, hne, rfl⟩) | ⟨i, γ, rfl⟩)
      · exact constOne_mem_realizedSubspace (Nat.le_succ k) G₁ G₂
      · exact eqPairVec_mem_realizedSubspace G₁ G₂ a b hne
      · exact adjPairVec_mem_realizedSubspace G₁ G₂ a b hne
      · exact colorCoordVec_mem_realizedSubspace G₁ G₂ i γ
  | s + 2 => by
      have ih := wlChain_le_realizedSubspace hk G₁ G₂ a₀ b₀ hab (s + 1)
      let U := uBound k (s + 1)
      have h2U : U + U ≤ k * U + 1 := by
        calc
          U + U = 2 * U := (two_mul U).symm
          _ ≤ k * U := Nat.mul_le_mul_right U hk
          _ ≤ k * U + 1 := Nat.le_succ _
      have h2U1 : U + U + 1 ≤ k * U + 1 :=
        Nat.add_le_add_right (by calc U + U = 2 * U := (two_mul U).symm
                                      _ ≤ k * U := Nat.mul_le_mul_right U hk) 1
      have hU : U ≤ k * U + 1 := by
        calc
          U = 1 * U := (one_mul U).symm
          _ ≤ k * U := Nat.mul_le_mul_right U (by omega)
          _ ≤ k * U + 1 := Nat.le_succ _
      rw [wlChain]
      change symmSpan a₀ b₀ (stepGenSet a₀ b₀ (wlChain G₁ G₂ a₀ b₀ (s + 1))) ≤
        realizedSubspace G₁ G₂ k k (k * U + 1)
      refine symmSpan_le_realizedSubspace G₁ G₂ a₀ b₀ ?_
      rintro h (((hM | ⟨f, hf, g, hg, rfl⟩) | ⟨f, hf, g, hg, rfl⟩) | ⟨fs, hfs, rfl⟩)
      · exact realizedSubspace_mono G₁ G₂ hU (ih hM)
      · exact realizedSubspace_mono G₁ G₂ h2U
          (hadamard_mem_realizedSubspace G₁ G₂ (ih hf) (ih hg))
      · exact realizedSubspace_mono G₁ G₂ h2U1
          (sliceMul_mem_realizedSubspace G₁ G₂ a₀ b₀ (ih hf) (ih hg))
      · exact wlAgg_mem_realizedSubspace G₁ G₂ fs (fun j => ih (hfs j))

private lemma finset_prod_mem_of_mul_mem {ι D : Type*} [DecidableEq ι]
    (M : Submodule ℂ (D → ℂ))
    (hOne : (1 : D → ℂ) ∈ M)
    (hMul : ∀ {f₁ f₂ : D → ℂ}, f₁ ∈ M → f₂ ∈ M → f₁ * f₂ ∈ M)
    (S : Finset ι) (F : ι → (D → ℂ))
    (hF : ∀ s ∈ S, F s ∈ M) :
    (∏ s ∈ S, F s) ∈ M := by
  induction S using Finset.induction_on with
  | empty => simp [hOne]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact hMul (hF a (Finset.mem_insert_self a s))
        (ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)))

/-- Univariate Lagrange exact multiplicity indicator inside any unital Hadamard-closed submodule `M`. -/
lemma intVal_indicator_mem {D : Type*} (M : Submodule ℂ (D → ℂ))
    (hOne : (1 : D → ℂ) ∈ M)
    (hMul : ∀ {f₁ f₂ : D → ℂ}, f₁ ∈ M → f₂ ∈ M → f₁ * f₂ ∈ M)
    (m₀ r₀ : ℕ) (hr₀ : r₀ ≤ m₀)
    {g : D → ℂ} (hgMem : g ∈ M)
    (hgRange : ∀ z : D, ∃ r : ℕ, r ≤ m₀ ∧ g z = (r : ℂ)) :
    (fun z : D => if g z = (r₀ : ℂ) then (1 : ℂ) else 0) ∈ M := by
  let S : Finset ℕ := (Finset.range (m₀ + 1)).erase r₀
  let num : D → ℂ := ∏ s ∈ S, (g - (s : ℂ) • (1 : D → ℂ))
  let den : ℂ := ∏ s ∈ S, ((r₀ : ℂ) - (s : ℂ))
  have hNumMem : num ∈ M :=
    finset_prod_mem_of_mul_mem M hOne hMul S _
      (fun s _ => Submodule.sub_mem M hgMem (Submodule.smul_mem M (s : ℂ) hOne))
  have hDenNe : den ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    have hNeNat : r₀ ≠ s := (Finset.ne_of_mem_erase hs).symm
    exact sub_ne_zero.mpr (Nat.cast_injective.ne hNeNat)
  have hEq : (fun z : D => if g z = (r₀ : ℂ) then (1 : ℂ) else 0) = den⁻¹ • num := by
    funext z
    rcases hgRange z with ⟨r, hrLe, hgz⟩
    simp only [Pi.smul_apply, smul_eq_mul, num, Finset.prod_apply, Pi.sub_apply,
      Pi.one_apply, hgz]
    by_cases hrr₀ : r = r₀
    · subst hrr₀
      simp only [↓reduceIte]
      have hSame : (∏ x ∈ S, ((r : ℂ) - (x : ℂ) * 1)) = den := by
        dsimp [den]; refine Finset.prod_congr rfl fun x _ => by ring
      rw [hSame, inv_mul_cancel₀ hDenNe]
    · have hCastNe : ((r : ℂ) = (r₀ : ℂ)) ↔ False :=
        iff_false_intro (Nat.cast_injective.ne hrr₀)
      simp only [hCastNe, ↓reduceIte]
      have hrInS : r ∈ S :=
        Finset.mem_erase.mpr ⟨hrr₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hrLe)⟩
      have hZeroProd : (∏ x ∈ S, ((r : ℂ) - (x : ℂ) * 1)) = 0 :=
        Finset.prod_eq_zero hrInS (by ring)
      rw [hZeroProd, mul_zero]
  rw [hEq]
  exact Submodule.smul_mem M den⁻¹ hNumMem

private lemma prod_boole_eq_ite {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (P : ι → Prop) [∀ i, Decidable (P i)] :
    (∏ i ∈ S, (if P i then (1 : ℂ) else 0)) = if (∀ i ∈ S, P i) then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih]
      by_cases hPa : P a <;> by_cases hPs : ∀ i ∈ s, P i <;> simp [hPa, hPs]

private lemma multiset_eq_iff_forall_mem_toFinset_count {α : Type*} [DecidableEq α]
    (A B : Multiset α) (hCard : A.card = B.card) :
    A = B ↔ ∀ τ ∈ B.toFinset, A.count τ = B.count τ := by
  constructor
  · intro h; subst h; intro _ _; rfl
  · intro hEqOn
    ext τ₀
    by_cases hIn : τ₀ ∈ B.toFinset
    · exact hEqOn τ₀ hIn
    · have hB0 : B.count τ₀ = 0 := Multiset.count_eq_zero.mpr (by simpa using hIn)
      have hSumB : ∑ τ ∈ B.toFinset, A.count τ = A.card := by
        calc
          ∑ τ ∈ B.toFinset, A.count τ = ∑ τ ∈ B.toFinset, B.count τ :=
            Finset.sum_congr rfl fun τ hτ => hEqOn τ hτ
          _ = B.card := Multiset.toFinset_sum_count_eq B
          _ = A.card := hCard.symm
      let S : Finset α := insert τ₀ B.toFinset
      have hSumS : ∑ τ ∈ S, A.count τ ≤ A.card := by
        calc
          ∑ τ ∈ S, A.count τ ≤ ∑ τ ∈ S ∪ A.toFinset, A.count τ :=
            Finset.sum_le_sum_of_subset Finset.subset_union_left
          _ = ∑ τ ∈ A.toFinset, A.count τ :=
            (Finset.sum_subset Finset.subset_union_right
              (fun τ _ hNot => Multiset.count_eq_zero.mpr (by simpa using hNot))).symm
          _ = A.card := Multiset.toFinset_sum_count_eq A
      rw [Finset.sum_insert hIn, hSumB] at hSumS
      omega

/-- Joint `{0, 1}`-indicator of a round-`t` pure `k`-WL color `c : ColoredPureKWLColor k t`. -/
noncomputable def pureColorInd {k t : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (c : ColoredPureKWLColor k t) : JointDom k V₁ V₂ → ℂ := by
  classical
  exact fun z => match z with
    | Sum.inl u => if coloredPureKwlColor k G₁ t u = c then 1 else 0
    | Sum.inr v => if coloredPureKwlColor k G₂ t v = c then 1 else 0

/-- Post-stabilization indicator theorem: once `M` contains all atomic step-`1` generators and is
closed under Hadamard multiplication and `wlAgg`, every round-`t` pure `k`-WL color-class
indicator belongs to `M` (for equal-order graphs `|V₁| = |V₂| = m₀`). -/
lemma pureColorInd_mem_of_closed {k m₀ : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (hCard₁ : Fintype.card V₁ = m₀) (hCard₂ : Fintype.card V₂ = m₀)
    (M : Submodule ℂ (JointDom k V₁ V₂ → ℂ))
    (hAtom : atomGenSet G₁ G₂ ⊆ (M : Set (JointDom k V₁ V₂ → ℂ)))
    (hMul : ∀ {f₁ f₂ : JointDom k V₁ V₂ → ℂ}, f₁ ∈ M → f₂ ∈ M → f₁ * f₂ ∈ M)
    (hAgg : ∀ (fs : Fin k → (JointDom k V₁ V₂ → ℂ)), (∀ j, fs j ∈ M) → wlAgg fs ∈ M) :
    ∀ (t : ℕ) (c : ColoredPureKWLColor k t), pureColorInd G₁ G₂ c ∈ M := by
  classical
  have hOne : (1 : JointDom k V₁ V₂ → ℂ) ∈ M := hAtom (Or.inl (Or.inl (Or.inl rfl)))
  intro t
  induction t with
  | zero =>
      intro c
      let cCol : Fin k → ℕ := c.1
      let cAtp : Fin k → Fin k → Bool × Bool := c.2
      let colFac : Fin k → (JointDom k V₁ V₂ → ℂ) :=
        fun i => colorCoordVec G₁ G₂ i (cCol i)
      let eqRaw : Fin k → Fin k → (JointDom k V₁ V₂ → ℂ) :=
        fun i j => if i = j then 1 else eqPairVec i j
      let eqFac : Fin k → Fin k → (JointDom k V₁ V₂ → ℂ) :=
        fun i j => if (cAtp i j).1 then eqRaw i j else 1 - eqRaw i j
      let adjRaw : Fin k → Fin k → (JointDom k V₁ V₂ → ℂ) :=
        fun i j => if i = j then 0 else adjPairVec G₁ G₂ i j
      let adjFac : Fin k → Fin k → (JointDom k V₁ V₂ → ℂ) :=
        fun i j => if (cAtp i j).2 then adjRaw i j else 1 - adjRaw i j
      let F₀ : JointDom k V₁ V₂ → ℂ :=
        (∏ i : Fin k, colFac i) *
          (∏ p : Fin k × Fin k, (eqFac p.1 p.2 * adjFac p.1 p.2))
      have hColMem : ∀ i : Fin k, colFac i ∈ M :=
        fun i => hAtom (Or.inr ⟨i, cCol i, rfl⟩)
      have hEqRawMem : ∀ i j : Fin k, eqRaw i j ∈ M := by
        intro i j; dsimp [eqRaw]
        split_ifs with hij
        · exact hOne
        · exact hAtom (Or.inl (Or.inl (Or.inr ⟨i, j, hij, rfl⟩)))
      have hAdjRawMem : ∀ i j : Fin k, adjRaw i j ∈ M := by
        intro i j; dsimp [adjRaw]
        split_ifs with hij
        · exact M.zero_mem
        · exact hAtom (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))
      have hF₀Mem : F₀ ∈ M := by
        refine hMul (finset_prod_mem_of_mul_mem M hOne hMul Finset.univ colFac
          (fun i _ => hColMem i)) ?_
        refine finset_prod_mem_of_mul_mem M hOne hMul Finset.univ _ (fun p _ => hMul ?_ ?_)
        · dsimp [eqFac]; split_ifs
          · exact hEqRawMem p.1 p.2
          · exact Submodule.sub_mem M hOne (hEqRawMem p.1 p.2)
        · dsimp [adjFac]; split_ifs
          · exact hAdjRawMem p.1 p.2
          · exact Submodule.sub_mem M hOne (hAdjRawMem p.1 p.2)
      have hEq : pureColorInd G₁ G₂ c = F₀ := by
        funext z
        cases z with
        | inl u =>
            have hEqRawVal : ∀ i j : Fin k,
                eqRaw i j (Sum.inl u) = if u i = u j then 1 else 0 := by
              intro i j; dsimp [eqRaw]; unfold eqPairVec
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
            have hAdjRawVal : ∀ i j : Fin k,
                adjRaw i j (Sum.inl u) = if G₁.graph.Adj (u i) (u j) then 1 else 0 := by
              intro i j; dsimp [adjRaw]; unfold adjPairVec
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
            have hPairVal : ∀ p : Fin k × Fin k,
                (eqFac p.1 p.2 * adjFac p.1 p.2) (Sum.inl u) =
                  if tupleAtp G₁.graph u p.1 p.2 = cAtp p.1 p.2 then 1 else 0 := by
              intro ⟨i, j⟩
              change eqFac i j (Sum.inl u) * adjFac i j (Sum.inl u) =
                if tupleAtp G₁.graph u i j = cAtp i j then 1 else 0
              have hE : eqFac i j (Sum.inl u) =
                  if (tupleAtp G₁.graph u i j).1 = (cAtp i j).1 then 1 else 0 := by
                dsimp [eqFac]
                rw [apply_ite (fun g : JointDom k V₁ V₂ → ℂ => g (Sum.inl u)),
                  Pi.sub_apply, Pi.one_apply, hEqRawVal i j]
                unfold tupleAtp; dsimp only
                by_cases h : u i = u j <;> cases (cAtp i j).1 <;> simp [h]
              have hA : adjFac i j (Sum.inl u) =
                  if (tupleAtp G₁.graph u i j).2 = (cAtp i j).2 then 1 else 0 := by
                dsimp [adjFac]
                rw [apply_ite (fun g : JointDom k V₁ V₂ → ℂ => g (Sum.inl u)),
                  Pi.sub_apply, Pi.one_apply, hAdjRawVal i j]
                unfold tupleAtp; dsimp only
                by_cases h : G₁.graph.Adj (u i) (u j) <;> cases (cAtp i j).2 <;> simp [h]
              rw [hE, hA]
              have hProdEq : tupleAtp G₁.graph u i j = cAtp i j ↔
                  (tupleAtp G₁.graph u i j).1 = (cAtp i j).1 ∧
                    (tupleAtp G₁.graph u i j).2 = (cAtp i j).2 := Prod.ext_iff
              by_cases h1 : (tupleAtp G₁.graph u i j).1 = (cAtp i j).1 <;>
                by_cases h2 : (tupleAtp G₁.graph u i j).2 = (cAtp i j).2 <;>
                simp [hProdEq, h1, h2]
            simp only [F₀, Pi.mul_apply, Finset.prod_apply, colFac, colorCoordVec, hPairVal]
            rw [prod_boole_eq_ite, prod_boole_eq_ite]
            simp only [Finset.mem_univ, forall_true_left, Prod.forall]
            have hAtpEq : coloredPureKwlColor k G₁ 0 u = c ↔
                (∀ i : Fin k, G₁.color (u i) = cCol i) ∧
                  (∀ i j : Fin k, tupleAtp G₁.graph u i j = cAtp i j) := by
              change ((fun i => G₁.color (u i), tupleAtp G₁.graph u) :
                  (Fin k → ℕ) × (Fin k → Fin k → Bool × Bool)) = (cCol, cAtp) ↔ _
              rw [Prod.ext_iff, funext_iff]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨h1, fun i j => congrFun (congrFun h2 i) j⟩
              · rintro ⟨h1, h2⟩
                exact ⟨h1, funext fun i => funext fun j => h2 i j⟩
            unfold pureColorInd
            dsimp only
            by_cases hC1 : ∀ i : Fin k, G₁.color (u i) = cCol i <;>
              by_cases hC2 : ∀ i j : Fin k, tupleAtp G₁.graph u i j = cAtp i j <;>
              simp [hAtpEq, hC1, hC2]
        | inr v =>
            have hEqRawVal : ∀ i j : Fin k,
                eqRaw i j (Sum.inr v) = if v i = v j then 1 else 0 := by
              intro i j; dsimp [eqRaw]; unfold eqPairVec
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
            have hAdjRawVal : ∀ i j : Fin k,
                adjRaw i j (Sum.inr v) = if G₂.graph.Adj (v i) (v j) then 1 else 0 := by
              intro i j; dsimp [adjRaw]; unfold adjPairVec
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
            have hPairVal : ∀ p : Fin k × Fin k,
                (eqFac p.1 p.2 * adjFac p.1 p.2) (Sum.inr v) =
                  if tupleAtp G₂.graph v p.1 p.2 = cAtp p.1 p.2 then 1 else 0 := by
              intro ⟨i, j⟩
              change eqFac i j (Sum.inr v) * adjFac i j (Sum.inr v) =
                if tupleAtp G₂.graph v i j = cAtp i j then 1 else 0
              have hE : eqFac i j (Sum.inr v) =
                  if (tupleAtp G₂.graph v i j).1 = (cAtp i j).1 then 1 else 0 := by
                dsimp [eqFac]
                rw [apply_ite (fun g : JointDom k V₁ V₂ → ℂ => g (Sum.inr v)),
                  Pi.sub_apply, Pi.one_apply, hEqRawVal i j]
                unfold tupleAtp; dsimp only
                by_cases h : v i = v j <;> cases (cAtp i j).1 <;> simp [h]
              have hA : adjFac i j (Sum.inr v) =
                  if (tupleAtp G₂.graph v i j).2 = (cAtp i j).2 then 1 else 0 := by
                dsimp [adjFac]
                rw [apply_ite (fun g : JointDom k V₁ V₂ → ℂ => g (Sum.inr v)),
                  Pi.sub_apply, Pi.one_apply, hAdjRawVal i j]
                unfold tupleAtp; dsimp only
                by_cases h : G₂.graph.Adj (v i) (v j) <;> cases (cAtp i j).2 <;> simp [h]
              rw [hE, hA]
              have hProdEq : tupleAtp G₂.graph v i j = cAtp i j ↔
                  (tupleAtp G₂.graph v i j).1 = (cAtp i j).1 ∧
                    (tupleAtp G₂.graph v i j).2 = (cAtp i j).2 := Prod.ext_iff
              by_cases h1 : (tupleAtp G₂.graph v i j).1 = (cAtp i j).1 <;>
                by_cases h2 : (tupleAtp G₂.graph v i j).2 = (cAtp i j).2 <;>
                simp [hProdEq, h1, h2]
            simp only [F₀, Pi.mul_apply, Finset.prod_apply, colFac, colorCoordVec, hPairVal]
            rw [prod_boole_eq_ite, prod_boole_eq_ite]
            simp only [Finset.mem_univ, forall_true_left, Prod.forall]
            have hAtpEq : coloredPureKwlColor k G₂ 0 v = c ↔
                (∀ i : Fin k, G₂.color (v i) = cCol i) ∧
                  (∀ i j : Fin k, tupleAtp G₂.graph v i j = cAtp i j) := by
              change ((fun i => G₂.color (v i), tupleAtp G₂.graph v) :
                  (Fin k → ℕ) × (Fin k → Fin k → Bool × Bool)) = (cCol, cAtp) ↔ _
              rw [Prod.ext_iff, funext_iff]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨h1, fun i j => congrFun (congrFun h2 i) j⟩
              · rintro ⟨h1, h2⟩
                exact ⟨h1, funext fun i => funext fun j => h2 i j⟩
            unfold pureColorInd
            dsimp only
            by_cases hC1 : ∀ i : Fin k, G₂.color (v i) = cCol i <;>
              by_cases hC2 : ∀ i j : Fin k, tupleAtp G₂.graph v i j = cAtp i j <;>
              simp [hAtpEq, hC1, hC2]
      rw [hEq]; exact hF₀Mem
  | succ t ih =>
      rintro ⟨c_prev, c_ms⟩
      by_cases hMsCard : c_ms.card = m₀
      · let countVec : (Fin k → ColoredPureKWLColor k t) → (JointDom k V₁ V₂ → ℂ) :=
          fun τ => wlAgg (fun j => pureColorInd G₁ G₂ (τ j))
        have hCountMem : ∀ τ, countVec τ ∈ M :=
          fun τ => hAgg _ (fun j => ih (τ j))
        let ms₁ : (Fin k → V₁) → Multiset (Fin k → ColoredPureKWLColor k t) :=
          fun u => Finset.univ.val.map (fun x : V₁ =>
            fun j : Fin k => coloredPureKwlColor k G₁ t (Function.update u j x))
        let ms₂ : (Fin k → V₂) → Multiset (Fin k → ColoredPureKWLColor k t) :=
          fun v => Finset.univ.val.map (fun y : V₂ =>
            fun j : Fin k => coloredPureKwlColor k G₂ t (Function.update v j y))
        have hCountEval₁ : ∀ τ (u : Fin k → V₁),
            countVec τ (Sum.inl u) = ((ms₁ u).count τ : ℂ) := by
          intro τ u
          dsimp [countVec]
          rw [wlAgg_apply_inl]
          have hProd : ∀ x : V₁,
              (∏ j : Fin k, pureColorInd G₁ G₂ (τ j) (Sum.inl (Function.update u j x))) =
                if (fun j : Fin k => coloredPureKwlColor k G₁ t (Function.update u j x)) = τ
                then 1 else 0 := by
            intro x
            unfold pureColorInd; dsimp only
            rw [prod_boole_eq_ite]
            simp only [Finset.mem_univ, true_implies]
            simp only [← funext_iff]
          simp_rw [hProd]
          rw [Finset.sum_boole]
          congr 1
          dsimp [ms₁]
          rw [Multiset.count_map, ← Finset.filter_val, Finset.card_def]
          congr 2; ext x; simp [eq_comm]
        have hCountEval₂ : ∀ τ (v : Fin k → V₂),
            countVec τ (Sum.inr v) = ((ms₂ v).count τ : ℂ) := by
          intro τ v
          dsimp [countVec]
          rw [wlAgg_apply_inr]
          have hProd : ∀ y : V₂,
              (∏ j : Fin k, pureColorInd G₁ G₂ (τ j) (Sum.inr (Function.update v j y))) =
                if (fun j : Fin k => coloredPureKwlColor k G₂ t (Function.update v j y)) = τ
                then 1 else 0 := by
            intro y
            unfold pureColorInd; dsimp only
            rw [prod_boole_eq_ite]
            simp only [Finset.mem_univ, true_implies]
            simp only [← funext_iff]
          simp_rw [hProd]
          rw [Finset.sum_boole]
          congr 1
          dsimp [ms₂]
          rw [Multiset.count_map, ← Finset.filter_val, Finset.card_def]
          congr 2; ext y; simp [eq_comm]
        have hRange : ∀ τ (z : JointDom k V₁ V₂),
            ∃ r : ℕ, r ≤ m₀ ∧ countVec τ z = (r : ℂ) := by
          intro τ z
          cases z with
          | inl u =>
              refine ⟨(ms₁ u).count τ, ?_, hCountEval₁ τ u⟩
              calc
                (ms₁ u).count τ ≤ (ms₁ u).card := Multiset.count_le_card τ _
                _ = m₀ := by simp [ms₁, hCard₁]
          | inr v =>
              refine ⟨(ms₂ v).count τ, ?_, hCountEval₂ τ v⟩
              calc
                (ms₂ v).count τ ≤ (ms₂ v).card := Multiset.count_le_card τ _
                _ = m₀ := by simp [ms₂, hCard₂]
        let multInd : (Fin k → ColoredPureKWLColor k t) → (JointDom k V₁ V₂ → ℂ) :=
          fun τ z => if countVec τ z = (c_ms.count τ : ℂ) then 1 else 0
        have hMultMem : ∀ τ ∈ c_ms.toFinset, multInd τ ∈ M := by
          intro τ _
          have hr₀ : c_ms.count τ ≤ m₀ := by
            rw [← hMsCard]; exact Multiset.count_le_card τ c_ms
          exact intVal_indicator_mem M hOne hMul m₀ (c_ms.count τ) hr₀ (hCountMem τ) (hRange τ)
        let F_next : JointDom k V₁ V₂ → ℂ :=
          pureColorInd G₁ G₂ c_prev * ∏ τ ∈ c_ms.toFinset, multInd τ
        have hFnextMem : F_next ∈ M :=
          hMul (ih c_prev) (finset_prod_mem_of_mul_mem M hOne hMul c_ms.toFinset multInd hMultMem)
        have hEq : pureColorInd (t := t + 1) G₁ G₂ (c_prev, c_ms) = F_next := by
          funext z
          cases z with
          | inl u =>
              simp only [F_next, Pi.mul_apply, Finset.prod_apply, multInd, hCountEval₁,
                Nat.cast_inj]
              rw [prod_boole_eq_ite]
              have hCard₁Eq : (ms₁ u).card = c_ms.card := by simp [ms₁, hCard₁, hMsCard]
              have hMsIff := multiset_eq_iff_forall_mem_toFinset_count (ms₁ u) c_ms hCard₁Eq
              have hStepEq : coloredPureKwlColor k G₁ (t + 1) u = (c_prev, c_ms) ↔
                  coloredPureKwlColor k G₁ t u = c_prev ∧
                    ∀ τ ∈ c_ms.toFinset, (ms₁ u).count τ = c_ms.count τ := by
                change (coloredPureKwlColor k G₁ t u, ms₁ u) = (c_prev, c_ms) ↔ _
                rw [Prod.ext_iff, hMsIff]
              unfold pureColorInd; dsimp only
              by_cases h1 : coloredPureKwlColor k G₁ t u = c_prev <;> simp [hStepEq, h1]
          | inr v =>
              simp only [F_next, Pi.mul_apply, Finset.prod_apply, multInd, hCountEval₂,
                Nat.cast_inj]
              rw [prod_boole_eq_ite]
              have hCard₂Eq : (ms₂ v).card = c_ms.card := by simp [ms₂, hCard₂, hMsCard]
              have hMsIff := multiset_eq_iff_forall_mem_toFinset_count (ms₂ v) c_ms hCard₂Eq
              have hStepEq : coloredPureKwlColor k G₂ (t + 1) v = (c_prev, c_ms) ↔
                  coloredPureKwlColor k G₂ t v = c_prev ∧
                    ∀ τ ∈ c_ms.toFinset, (ms₂ v).count τ = c_ms.count τ := by
                change (coloredPureKwlColor k G₂ t v, ms₂ v) = (c_prev, c_ms) ↔ _
                rw [Prod.ext_iff, hMsIff]
              unfold pureColorInd; dsimp only
              by_cases h1 : coloredPureKwlColor k G₂ t v = c_prev <;> simp [hStepEq, h1]
        rw [hEq]; exact hFnextMem
      · have hZero : pureColorInd (t := t + 1) G₁ G₂ (c_prev, c_ms) = 0 := by
          funext z
          cases z with
          | inl u =>
              have hNe : coloredPureKwlColor k G₁ (t + 1) u ≠ (c_prev, c_ms) := by
                intro hEq
                have hC := congrArg (fun p => p.2.card) hEq
                dsimp [coloredPureKwlColor] at hC
                simp [hCard₁] at hC
                exact hMsCard hC.symm
              unfold pureColorInd; simp [hNe]
          | inr v =>
              have hNe : coloredPureKwlColor k G₂ (t + 1) v ≠ (c_prev, c_ms) := by
                intro hEq
                have hC := congrArg (fun p => p.2.card) hEq
                dsimp [coloredPureKwlColor] at hC
                simp [hCard₂] at hC
                exact hMsCard hC.symm
              unfold pureColorInd; simp [hNe]
        rw [hZero]; exact M.zero_mem

/-! ### 3d. Main `log n`-Free Forward Witness-Existence Theorems (`k ≥ 2`) -/

/-- Forward witness theorem for vertex-colored graphs under pure tuple-replacement `k`-WL (`k ≥ 2`):
if pure `k`-WL distinguishes `G₁` and `G₂` (`|V₁|, |V₂| ≤ n`), there exists a vertex-colored graph
`H` of treewidth at most `k` and order `|V(H)| ≤ k^{12 n^{k-1}}` with
`coloredHomCount H G₁ ≠ coloredHomCount H G₂`. -/
theorem exists_colored_treewidth_witness_of_pureDistinguishable
    {n k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (hV₁ : Fintype.card V₁ ≤ n) (_hV₂ : Fintype.card V₂ ≤ n)
    (hDist : coloredPureKwlDistinguishable k G₁ G₂) :
    ∃ (ord : ℕ) (H : ColoredGraph (Fin ord)),
      HasTreewidthAtMost k H.graph ∧ ord ≤ twLogFreeWitnessBound n k ∧
        coloredHomCount H G₁ ≠ coloredHomCount H G₂ := by
  classical
  by_cases hCardEq : Fintype.card V₁ = Fintype.card V₂
  · by_cases hLeOne : Fintype.card V₁ ≤ 1
    · exact exists_colored_witness_of_card_le_one hk G₁ G₂ hCardEq hLeOne hDist
    · let m₀ : ℕ := Fintype.card V₁
      have hm₀ : 2 ≤ m₀ := by dsimp [m₀]; omega
      have hm₀LeN : m₀ ≤ n := hV₁
      have hCard₁ : Fintype.card V₁ = m₀ := rfl
      have hCard₂ : Fintype.card V₂ = m₀ := hCardEq.symm
      let e₁ : Fin m₀ ≃ V₁ := (Fintype.equivFin V₁).symm
      let e₂ : Fin m₀ ≃ V₂ := (Fintype.equivFinOfCardEq hCard₂).symm
      let a₀ : Fin k := ⟨k - 2, by omega⟩
      let b₀ : Fin k := ⟨k - 1, by omega⟩
      have hab₀ : a₀ ≠ b₀ := by
        intro h
        have hVal := congrArg Fin.val h
        dsimp [a₀, b₀] at hVal; omega
      have hZeroLtOne : wlChain G₁ G₂ a₀ b₀ 0 < wlChain G₁ G₂ a₀ b₀ 1 := by
        refine lt_of_le_of_ne (wlChain_mono G₁ G₂ a₀ b₀ hab₀ 0) ?_
        intro hEq
        have hOneIn1 : (1 : JointDom k V₁ V₂ → ℂ) ∈ wlChain G₁ G₂ a₀ b₀ 1 :=
          subset_symmSpan a₀ b₀ _ (Or.inl (Or.inl (Or.inl rfl)))
        rw [← hEq, wlChain, Submodule.mem_span_singleton] at hOneIn1
        rcases hOneIn1 with ⟨c, hc⟩
        let uNe : Fin k → V₁ :=
          tupleSplitEquiv hk e₁ (fun _ => ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
        have hEval := congrFun hc (Sum.inl uNe)
        have huNe : uNe a₀ ≠ uNe b₀ := by
          dsimp [uNe, a₀, b₀]
          rw [tupleSplitEquiv_apply_a0, tupleSplitEquiv_apply_b0]
          intro hEqV
          have hIdx := congrArg Fin.val (e₁.injective hEqV)
          simp at hIdx
        simp [eqPairVec, huNe] at hEval
      have hExistsStab : ∃ s : ℕ,
          wlChain G₁ G₂ a₀ b₀ (s + 1) = wlChain G₁ G₂ a₀ b₀ s := by
        by_contra hNo
        push Not at hNo
        have hStrictAll : ∀ s : ℕ,
            wlChain G₁ G₂ a₀ b₀ s < wlChain G₁ G₂ a₀ b₀ (s + 1) :=
          fun s => lt_of_le_of_ne (wlChain_mono G₁ G₂ a₀ b₀ hab₀ s) (hNo s).symm
        have hDimGrow : ∀ s : ℕ,
            s ≤ Module.finrank ℂ (wlChain G₁ G₂ a₀ b₀ s) := by
          intro s
          induction s with
          | zero => exact Nat.zero_le _
          | succ s ih =>
              have hLt := Submodule.finrank_lt_finrank_of_lt (hStrictAll s)
              omega
        let D := Module.finrank ℂ (JointDom k V₁ V₂ → ℂ)
        have h1 := hDimGrow (D + 1)
        have h2 : Module.finrank ℂ (wlChain G₁ G₂ a₀ b₀ (D + 1)) ≤ D :=
          Submodule.finrank_le _
        omega
      obtain ⟨ℓ, hStab, hMin⟩ :
          ∃ ℓ : ℕ, wlChain G₁ G₂ a₀ b₀ (ℓ + 1) = wlChain G₁ G₂ a₀ b₀ ℓ ∧
            ∀ j < ℓ, wlChain G₁ G₂ a₀ b₀ (j + 1) ≠ wlChain G₁ G₂ a₀ b₀ j :=
        ⟨Nat.find hExistsStab, Nat.find_spec hExistsStab,
          fun j hj => Nat.find_min hExistsStab hj⟩
      have hStrict : ∀ j < ℓ,
          wlChain G₁ G₂ a₀ b₀ j < wlChain G₁ G₂ a₀ b₀ (j + 1) :=
        fun j hj => lt_of_le_of_ne (wlChain_mono G₁ G₂ a₀ b₀ hab₀ j) (Ne.symm (hMin j hj))
      have hEllPos : 1 ≤ ℓ := by
        by_contra hNotPos
        have h0 : ℓ = 0 := by omega
        have hEq01 : wlChain G₁ G₂ a₀ b₀ 1 = wlChain G₁ G₂ a₀ b₀ 0 := by simpa [h0] using hStab
        exact (ne_of_lt hZeroLtOne) hEq01.symm
      -- Transport `wlChain 0 .. ℓ` into `Fin q → Matrix (Fin m₀) (Fin m₀) ℂ`
      have hCardPref : Fintype.card (PrefixDom k m₀) = 2 * m₀ ^ (k - 2) := by
        dsimp [PrefixDom]
        rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, two_mul]
      let ePref : PrefixDom k m₀ ≃ Fin (Fintype.card (PrefixDom k m₀)) :=
        Fintype.equivFin (PrefixDom k m₀)
      let toMat := toPiMatEquiv hk e₁ e₂ ePref
      let MatSpace := Fin (Fintype.card (PrefixDom k m₀)) → Matrix (Fin m₀) (Fin m₀) ℂ
      let Vseq : Fin (ℓ + 1) → Submodule ℂ MatSpace :=
        fun i => Submodule.map toMat.toLinearMap (wlChain G₁ G₂ a₀ b₀ i.val)
      have h0Eq : Vseq ⟨0, by omega⟩ = Submodule.span ℂ {(1 : MatSpace)} := by
        dsimp [Vseq, wlChain]
        rw [Submodule.map_span, Set.image_singleton]
        congr 1; exact congrArg Set.singleton (toPiMatEquiv_eqPairVec hk e₁ e₂ ePref)
      have hIsSeq : IsStarSubspaceSeq Vseq := by
        refine ⟨h0Eq, ?_, ?_, ?_⟩
        · rintro i _ ⟨f, hf, rfl⟩
          exact ⟨conjSwap a₀ b₀ f, wlChain_conjSwap G₁ G₂ a₀ b₀ i.val hf,
            toPiMatEquiv_conjSwap hk e₁ e₂ ePref f⟩
        · intro j hj
          have hLt := hStrict j hj
          refine lt_of_le_of_ne (Submodule.map_mono (le_of_lt hLt)) ?_
          intro hMapEq
          rcases IsConcreteLE.exists_of_lt hLt with ⟨f, hf1, hf0⟩
          have hIn : toMat f ∈ Vseq ⟨j, by omega⟩ := by
            rw [hMapEq]; exact ⟨f, hf1, rfl⟩
          rcases hIn with ⟨f', hf', hEqMat⟩
          exact hf0 (toMat.injective hEqMat ▸ hf')
        · intro j hj x y hx hy
          cases j with
          | zero =>
              rw [h0Eq, Submodule.mem_span_singleton] at hx hy
              rcases hx with ⟨c₁, rfl⟩
              rcases hy with ⟨c₂, rfl⟩
              have hProd0 : (c₁ • (1 : MatSpace)) * (c₂ • (1 : MatSpace)) ∈
                  Vseq ⟨0, by omega⟩ := by
                rw [h0Eq, Submodule.mem_span_singleton]
                exact ⟨c₁ * c₂, by
                  rw [smul_mul_assoc, one_mul, smul_smul]⟩
              exact Submodule.map_mono (wlChain_mono G₁ G₂ a₀ b₀ hab₀ 0) hProd0
          | succ m =>
              rcases hx with ⟨f, hf, rfl⟩
              rcases hy with ⟨g, hg, rfl⟩
              refine ⟨sliceMul a₀ b₀ f g, ?_, toPiMatEquiv_sliceMul hk e₁ e₂ ePref f g⟩
              exact subset_symmSpan a₀ b₀ _ (Or.inl (Or.inr ⟨f, hf, g, hg, rfl⟩))
      have hq_pos : 1 ≤ Fintype.card (PrefixDom k m₀) := by
        rw [hCardPref]
        have : 1 ≤ m₀ ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
        omega
      have hLenLe : ℓ ≤ starLambda MatSpace :=
        length_le_starLambda hIsSeq
      have hPiLe := starLambda_pi_add_one_le hq_pos (fun _ => Matrix (Fin m₀) (Fin m₀) ℂ)
      have hMatLe : starLambda (Matrix (Fin m₀) (Fin m₀) ℂ) ≤ 6 * (m₀ - 1) :=
        starLambda_matrix_le (by omega)
      have hSumLe :
          (∑ _ : Fin (Fintype.card (PrefixDom k m₀)),
            (starLambda (Matrix (Fin m₀) (Fin m₀) ℂ) + 1)) ≤
          Fintype.card (PrefixDom k m₀) * (6 * (m₀ - 1) + 1) := by
        calc
          (∑ _ : Fin (Fintype.card (PrefixDom k m₀)),
              (starLambda (Matrix (Fin m₀) (Fin m₀) ℂ) + 1)) ≤
              ∑ _ : Fin (Fintype.card (PrefixDom k m₀)), (6 * (m₀ - 1) + 1) :=
            Finset.sum_le_sum fun _ _ => Nat.add_le_add_right hMatLe 1
          _ = Fintype.card (PrefixDom k m₀) * (6 * (m₀ - 1) + 1) := by simp
      have hPowSplit : m₀ ^ (k - 1) = m₀ ^ (k - 2) * m₀ := by
        have hkEq : k - 1 = (k - 2) + 1 := by omega
        rw [hkEq, pow_succ]
      have hQmLe : Fintype.card (PrefixDom k m₀) * (6 * (m₀ - 1) + 1) ≤ 12 * m₀ ^ (k - 1) := by
        rw [hCardPref, hPowSplit]
        have h6 : 6 * (m₀ - 1) + 1 ≤ 6 * m₀ := by omega
        calc
          2 * m₀ ^ (k - 2) * (6 * (m₀ - 1) + 1) ≤ 2 * m₀ ^ (k - 2) * (6 * m₀) :=
            Nat.mul_le_mul_left _ h6
          _ = 12 * (m₀ ^ (k - 2) * m₀) := by ring
      have hEllLeN : ℓ ≤ 12 * n ^ (k - 1) := by
        dsimp [MatSpace] at hLenLe
        have hEllLeM : ℓ ≤ 12 * m₀ ^ (k - 1) := by omega
        exact le_trans hEllLeM (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hm₀LeN (k - 1)))
      -- Closure properties of `M := wlChain ℓ` at stabilization `wlChain (ℓ + 1) = wlChain ℓ`
      let M := wlChain G₁ G₂ a₀ b₀ ℓ
      have hEllEq : ℓ = (ℓ - 1) + 1 := by omega
      have hStepInM : stepGenSet a₀ b₀ M ⊆ (M : Set (JointDom k V₁ V₂ → ℂ)) := by
        intro h hh
        have h1 : h ∈ wlChain G₁ G₂ a₀ b₀ (ℓ + 1) := by
          have hNext : wlChain G₁ G₂ a₀ b₀ (ℓ + 1) =
              symmSpan a₀ b₀ (stepGenSet a₀ b₀ M) := by
            dsimp [M]
            conv_lhs => rw [hEllEq]
            change symmSpan a₀ b₀ (stepGenSet a₀ b₀ (wlChain G₁ G₂ a₀ b₀ (ℓ - 1 + 1))) = _
            rw [← hEllEq]
          rw [hNext]
          exact subset_symmSpan a₀ b₀ _ hh
        rwa [hStab] at h1
      have hAtomM : atomGenSet G₁ G₂ ⊆ (M : Set (JointDom k V₁ V₂ → ℂ)) :=
        Set.Subset.trans (subset_symmSpan a₀ b₀ _)
          (wlChain_mono_le G₁ G₂ a₀ b₀ hab₀ hEllPos)
      have hMulM : ∀ {f₁ f₂ : JointDom k V₁ V₂ → ℂ}, f₁ ∈ M → f₂ ∈ M → f₁ * f₂ ∈ M :=
        fun hf₁ hf₂ => hStepInM (Or.inl (Or.inl (Or.inr ⟨_, hf₁, _, hf₂, rfl⟩)))
      have hAggM : ∀ (fs : Fin k → (JointDom k V₁ V₂ → ℂ)),
          (∀ j, fs j ∈ M) → wlAgg fs ∈ M :=
        fun fs hfs => hStepInM (Or.inr ⟨fs, hfs, rfl⟩)
      -- Extract distinguishing round-`t` pure `k`-WL color indicator inside `M ≤ realizedSubspace (uBound k ℓ)`
      rcases hDist with ⟨t, c, hcNe⟩
      have hIndM : pureColorInd G₁ G₂ c ∈ M :=
        pureColorInd_mem_of_closed G₁ G₂ hCard₁ hCard₂ M hAtomM hMulM hAggM t c
      have hIndReal : pureColorInd G₁ G₂ c ∈ realizedSubspace G₁ G₂ k k (uBound k ℓ) :=
        wlChain_le_realizedSubspace hk G₁ G₂ a₀ b₀ hab₀ ℓ hIndM
      have hSumNe : (∑ u : Fin k → V₁, pureColorInd G₁ G₂ c (Sum.inl u)) ≠
          (∑ v : Fin k → V₂, pureColorInd G₁ G₂ c (Sum.inr v)) := by
        dsimp [pureColorInd]
        simp only [Finset.sum_boole]
        exact Nat.cast_injective.ne hcNe
      obtain ⟨ord, H, hTW, hOrdLe, hHomNe⟩ :=
        exists_colored_witness_of_mem_realizedSubspace G₁ G₂ hIndReal hSumNe
      refine ⟨ord, H, hTW, ?_, hHomNe⟩
      calc
        ord ≤ k + uBound k ℓ := hOrdLe
        _ ≤ k ^ ℓ := add_uBound_le_pow hk hEllPos
        _ ≤ k ^ (12 * n ^ (k - 1)) := Nat.pow_le_pow_right (by omega) hEllLeN
        _ = twLogFreeWitnessBound n k := rfl
  · exact exists_colored_witness_of_card_ne hk G₁ G₂ hCardEq

/-- Forward witness theorem for vertex-colored graphs under `(k + 1)`-extension-augmented `k`-WL (`k ≥ 2`). -/
theorem exists_colored_treewidth_witness_of_distinguishable
    {n k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (hV₁ : Fintype.card V₁ ≤ n) (hV₂ : Fintype.card V₂ ≤ n)
    (hDist : coloredKwlDistinguishable k G₁ G₂) :
    ∃ (ord : ℕ) (H : ColoredGraph (Fin ord)),
      HasTreewidthAtMost k H.graph ∧ ord ≤ twLogFreeWitnessBound n k ∧
        coloredHomCount H G₁ ≠ coloredHomCount H G₂ :=
  exists_colored_treewidth_witness_of_pureDistinguishable hk G₁ G₂ hV₁ hV₂
    ((coloredKwlDistinguishable_iff_coloredPureKwlDistinguishable hk G₁ G₂).mp hDist)

/-- Forward witness theorem for uncolored finite simple graphs (`k ≥ 2`):
if `k`-WL distinguishes `G₁` and `G₂` (`|V₁|, |V₂| ≤ n`), there exists an uncolored simple graph
`H` of treewidth at most `k` and order `|V(H)| ≤ k^{12 n^{k-1}}` with
`homCount H G₁ ≠ homCount H G₂`. -/
theorem exists_uncolored_treewidth_witness_of_distinguishable
    {n k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hV₁ : Fintype.card V₁ ≤ n) (hV₂ : Fintype.card V₂ ≤ n)
    (hDist : kwlDistinguishable k G₁ G₂) :
    ∃ (ord : ℕ) (H : SimpleGraph (Fin ord)),
      HasTreewidthAtMost k H ∧ ord ≤ twLogFreeWitnessBound n k ∧
        homCount H G₁ ≠ homCount H G₂ := by
  have hColDist : coloredKwlDistinguishable k
      (ColoredGraph.ofSimpleGraph G₁) (ColoredGraph.ofSimpleGraph G₂) :=
    (coloredKwlDistinguishable_ofSimpleGraph_iff k G₁ G₂).mpr hDist
  obtain ⟨ord, H, hTW, hOrd, hHomNe⟩ :=
    exists_colored_treewidth_witness_of_distinguishable hk
      (ColoredGraph.ofSimpleGraph G₁) (ColoredGraph.ofSimpleGraph G₂) hV₁ hV₂ hColDist
  have hAllZero : ∀ u : Fin ord, H.color u = 0 := by
    by_contra hNotAll
    push Not at hNotAll
    rcases hNotAll with ⟨u, hu⟩
    have hZ₁ := coloredHomCount_eq_zero_of_color_ne_zero H G₁ hu
    have hZ₂ := coloredHomCount_eq_zero_of_color_ne_zero H G₂ hu
    exact hHomNe (hZ₁.trans hZ₂.symm)
  have hHEq : H = ColoredGraph.ofSimpleGraph H.graph := by
    cases H
    dsimp [ColoredGraph.ofSimpleGraph]
    congr; funext u; exact hAllZero u
  rw [hHEq, coloredHomCount_ofSimpleGraph, coloredHomCount_ofSimpleGraph] at hHomNe
  exact ⟨ord, H.graph, hTW, hOrd, hHomNe⟩

end TruthMines.Results.TreewidthHomomorphismBounds
