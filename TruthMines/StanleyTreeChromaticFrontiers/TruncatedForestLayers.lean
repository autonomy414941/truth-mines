import TruthMines.StanleyTreeChromaticFrontiers.ChromaticForestExpansion

/-!
# Truncated Spanning-Forest Layer Thresholds and Strict Sporadic Jumps Above `⌊k / 2⌋`

Investigates the minimum spanning-forest edge-layer truncation depth `τ(k)` required for the
truncated chromatic symmetric function
`X_T^{(≤ t)} = ∑_{A ⊆ E(T), |A| ≤ t} (-1)^{|A|} p_{λ_T(A)}`
(equivalently, all spanning-forest component-size partition counts for `0 ≤ |A| ≤ t`) to
distinguish all non-isomorphic trees on `k` vertices:

1. **Cancellation-Free Truncated Layer Characterization**:
   Defines `truncatedChromaticPowerSum t G` and proves that for any two `k`-vertex trees `T₁, T₂`,
   `truncatedChromaticPowerSum t T₁ = truncatedChromaticPowerSum t T₂` holds if and only if
   `forestPartitionCount T₁ μ = forestPartitionCount T₂ μ` for every partition `μ` with
   `k - t ≤ μ.card` (all spanning-forest layers `0 ≤ |A| ≤ t`).
2. **Strict Sporadic Jumps Above Awan's `⌊k / 2⌋` Bound (`τ(10) ≥ 6`, `τ(11) ≥ 6`, `τ(13) ≥ 7`)**:
   Develops a universal pure-kernel inductive parent-tree certification and divide-and-conquer
   sorted-tally reduction engine (`ParentSpec`, `parentTree`, `tallyTruncated`, `evalTargetCoeff`)
   bridged to Mathlib's `componentSizePartition` (`0 native_decide`), proving the existence of
   explicit non-isomorphic tree pairs on `10`, `11`, and `13` vertices whose spanning-forest layers
   agree completely up to `t = ⌊k / 2⌋` (`t = 5`, `t = 5`, and `t = 6`, respectively) and separate
   first at `t = ⌊k / 2⌋ + 1` — strictly improving Awan's general bound `τ(k) ≥ ⌊k / 2⌋`
   (`arXiv:2609.13464v2`, Oct 2026, Theorem 3) at `k = 10, 11, 13`.
3. **General Symmetric-Cut Interval Reflection Involution (`τ(k) ≥ ⌊k / 2⌋` for All `k ≥ 4`)**:
   Proves that for every `k ≥ 4`, there exist non-isomorphic `k`-vertex trees matching across all
   spanning-forest layers `0 ≤ |A| ≤ k / 2 - 1`, via an explicit boundary-cut interval reflection
   bijection on pointed path trees for `k ≥ 6` together with stars versus paths for `k = 4, 5`.
-/

set_option autoImplicit false

namespace TruthMines.StanleyTreeChromaticFrontiers

open SimpleGraph

private lemma unorderedPair_map {α β : Type*} (f : α → β) (x y : α) :
    Sym2.map f s(x, y) = s(f x, f y) := rfl

private lemma ite_true_eq {P : Prop} [Decidable P] {α : Type*} (h : P) (a b : α) :
    (if P then a else b) = a := by simp only [h, ↓reduceIte]

private lemma ite_false_eq {P : Prop} [Decidable P] {α : Type*} (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by simp only [h, ↓reduceIte]

private lemma dite_true_eq {P : Prop} [Decidable P] {α : Type*} (h : P)
    (a : P → α) (b : ¬ P → α) : (if hp : P then a hp else b hp) = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_false_eq {P : Prop} [Decidable P] {α : Type*} (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : (if hp : P then a hp else b hp) = b h := by
  simp only [h, ↓reduceDIte]

section TruncatedProfileDefinitions

/-- The `t`-edge-truncated chromatic symmetric function in the power-sum basis, summing over
spanning edge subsets `A ⊆ G.edgeFinset` of cardinality `|A| ≤ t`. -/
noncomputable def truncatedChromaticPowerSum {V : Type*} [Fintype V]
    (t : ℕ) (G : SimpleGraph V) : Multiset ℕ →₀ ℤ := by
  classical
  exact ∑ A ∈ G.edgeFinset.powerset.filter (fun A => A.card ≤ t),
    Finsupp.single (componentSizePartition A) ((-1 : ℤ) ^ A.card)

/-- `truncatedChromaticPowerSum t` is a graph-isomorphism invariant. -/
theorem truncatedChromaticPowerSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (t : ℕ) (φ : G ≃g H) :
    truncatedChromaticPowerSum t G = truncatedChromaticPowerSum t H := by
  classical
  unfold truncatedChromaticPowerSum
  refine Finset.sum_bij (fun A _ => A.image (Sym2.map φ.toEquiv)) ?_ ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hApow, hAle⟩
    rw [Finset.mem_powerset] at hApow
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
      have hzG := SimpleGraph.mem_edgeFinset.mp (hApow hz)
      rw [SimpleGraph.mem_edgeFinset]
      induction z using Sym2.ind with
      | _ u v => exact φ.map_adj_iff.mpr hzG
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective φ.toEquiv.injective)]
      exact hAle
  · intro A₁ _ A₂ _ heq
    have hinj := Sym2.map.injective φ.toEquiv.injective
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem _ hz) with ⟨w, hw, hwz⟩
      exact hinj hwz ▸ hw
    · intro hz
      rcases Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem _ hz) with ⟨w, hw, hwz⟩
      exact hinj hwz ▸ hw
  · intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBpow, hBle⟩
    rw [Finset.mem_powerset] at hBpow
    let A := B.image (Sym2.map φ.symm.toEquiv)
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      have hwH := SimpleGraph.mem_edgeFinset.mp (hBpow hw)
      rw [SimpleGraph.mem_edgeFinset]
      induction w using Sym2.ind with
      | _ x y => exact φ.symm.map_adj_iff.mpr hwH
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective φ.symm.toEquiv.injective)]
      exact hBle
    · ext w
      simp only [A, Finset.mem_image]
      constructor
      · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
        have hmap : Sym2.map φ.toEquiv (Sym2.map φ.symm.toEquiv u) = u := by
          induction u using Sym2.ind with
          | _ x y => simp
        rwa [hmap]
      · intro hw
        refine ⟨Sym2.map φ.symm.toEquiv w, ⟨w, hw, rfl⟩, ?_⟩
        induction w using Sym2.ind with
        | _ x y => simp
  · intro A _
    rw [Finset.card_image_of_injective _ (Sym2.map.injective φ.toEquiv.injective),
        componentSizePartition_congr_iso φ.toEquiv A]

/-- Exact evaluation of `truncatedChromaticPowerSum t G μ` for any finite acyclic graph `G`. -/
theorem truncatedChromaticPowerSum_apply_of_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (t : ℕ) (μ : Multiset ℕ) :
    truncatedChromaticPowerSum t G μ =
      if Fintype.card V - t ≤ μ.card then
        (-1 : ℤ) ^ (Fintype.card V - μ.card) * (forestPartitionCount G μ : ℤ)
      else 0 := by
  classical
  unfold truncatedChromaticPowerSum forestPartitionCount
  rw [Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply]
  rw [← Finset.sum_filter]
  split_ifs with hcard_ge
  · have hfilt_eq :
        {A ∈ G.edgeFinset.powerset.filter (fun A => A.card ≤ t) |
          componentSizePartition A = μ} =
        {A ∈ G.edgeFinset.powerset | componentSizePartition A = μ} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, ?_⟩, h2⟩⟩
      have heul := acyclic_edge_card_add_part_card hacyc
        (fun e he => SimpleGraph.mem_edgeFinset.mp (h1 he))
      rw [h2] at heul
      omega
    rw [hfilt_eq]
    have hconst :
        (∑ A ∈ {A ∈ G.edgeFinset.powerset | componentSizePartition A = μ}, (-1 : ℤ) ^ A.card) =
        ∑ _A ∈ {A ∈ G.edgeFinset.powerset | componentSizePartition A = μ},
          (-1 : ℤ) ^ (Fintype.card V - μ.card) := by
      refine Finset.sum_congr rfl fun A hAf => ?_
      rcases Finset.mem_filter.mp hAf with ⟨hApow, hpart⟩
      have heul := acyclic_edge_card_add_part_card hacyc
        (fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hApow he))
      rw [hpart] at heul
      have hAc : A.card = Fintype.card V - μ.card := by omega
      rw [hAc]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · apply Finset.sum_eq_zero
    intro A hAf
    rcases Finset.mem_filter.mp hAf with ⟨hAfilt, hpart⟩
    rcases Finset.mem_filter.mp hAfilt with ⟨hApow, hAle⟩
    have heul := acyclic_edge_card_add_part_card hacyc
      (fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hApow he))
    rw [hpart] at heul
    omega

/-- For any two acyclic graphs (in particular, trees) on the same finite vertex type `V`, equality
of `truncatedChromaticPowerSum t` is equivalent to equality of all spanning-forest partition counts
across all layers `|A| ≤ t` (`Fintype.card V - t ≤ μ.card`). -/
theorem truncatedChromaticPowerSum_eq_iff_forestLayers_eq {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) (t : ℕ) :
    truncatedChromaticPowerSum t G₁ = truncatedChromaticPowerSum t G₂ ↔
      ∀ μ : Multiset ℕ, Fintype.card V - t ≤ μ.card →
        forestPartitionCount G₁ μ = forestPartitionCount G₂ μ := by
  constructor
  · intro heq μ hμ
    have h := congrArg (fun X => X μ) heq
    rw [truncatedChromaticPowerSum_apply_of_isAcyclic h₁ t μ,
        truncatedChromaticPowerSum_apply_of_isAcyclic h₂ t μ] at h
    simp only [hμ, ↓reduceIte] at h
    have hunit : (-1 : ℤ) ^ (Fintype.card V - μ.card) ≠ 0 := pow_ne_zero _ (by decide)
    exact Int.ofNat.inj (mul_left_cancel₀ hunit h)
  · intro hall
    ext μ
    rw [truncatedChromaticPowerSum_apply_of_isAcyclic h₁ t μ,
        truncatedChromaticPowerSum_apply_of_isAcyclic h₂ t μ]
    by_cases hμ : Fintype.card V - t ≤ μ.card
    · simp only [hμ, ↓reduceIte, hall μ hμ]
    · simp only [hμ, ↓reduceIte]

end TruncatedProfileDefinitions

section ParentTreeKernelEngine

/-- Inductive parent specification for an `(n + 1)`-vertex tree on `Fin (n + 1)`: each newly added
leaf `Fin.last (k + 1)` attaches to a specified parent `p : Fin (k + 1)`. -/
inductive ParentSpec : ℕ → Type
  | root : ParentSpec 0
  | snoc : ∀ {n : ℕ}, ParentSpec n → Fin (n + 1) → ParentSpec (n + 1)

/-- Computable boolean adjacency test for `ParentSpec n`. -/
def parentTreeAdjBool : ∀ {n : ℕ}, ParentSpec n → Fin (n + 1) → Fin (n + 1) → Bool
  | 0, .root, _, _ => false
  | n + 1, .snoc spec p, u, v =>
      if hu : u = Fin.last (n + 1) then decide (v = p.castSucc)
      else if hv : v = Fin.last (n + 1) then decide (u = p.castSucc)
      else parentTreeAdjBool spec (u.castPred hu) (v.castPred hv)

private lemma parentTreeAdjBool_symm :
    ∀ {n : ℕ} (spec : ParentSpec n) (u v : Fin (n + 1)),
      parentTreeAdjBool spec u v = parentTreeAdjBool spec v u
  | 0, .root, _, _ => rfl
  | n + 1, .snoc spec p, u, v => by
      simp only [parentTreeAdjBool]
      by_cases hu : u = Fin.last (n + 1) <;> by_cases hv : v = Fin.last (n + 1)
      · subst hu; subst hv
        have hne : Fin.last (n + 1) ≠ p.castSucc := (Fin.castSucc_lt_last p).ne'
        simp [hne]
      · simp [hu, hv]
      · simp [hu, hv]
      · simp [hu, hv, parentTreeAdjBool_symm spec]

private lemma parentTreeAdjBool_irrefl :
    ∀ {n : ℕ} (spec : ParentSpec n) (u : Fin (n + 1)),
      parentTreeAdjBool spec u u = false
  | 0, .root, _ => rfl
  | n + 1, .snoc spec p, u => by
      simp only [parentTreeAdjBool]
      by_cases hu : u = Fin.last (n + 1)
      · subst hu
        have hne : Fin.last (n + 1) ≠ p.castSucc := (Fin.castSucc_lt_last p).ne'
        simp [hne]
      · simp [hu, parentTreeAdjBool_irrefl spec]

/-- The certified finite tree on `Fin (n + 1)` generated by `spec : ParentSpec n`. -/
def parentTree {n : ℕ} (spec : ParentSpec n) : SimpleGraph (Fin (n + 1)) where
  Adj u v := parentTreeAdjBool spec u v = true
  symm := ⟨fun u v h => by rwa [parentTreeAdjBool_symm] at h⟩
  loopless := ⟨fun u h => by rw [parentTreeAdjBool_irrefl] at h; cases h⟩

instance instDecidableRelParentTree {n : ℕ} (spec : ParentSpec n) :
    DecidableRel (parentTree spec).Adj :=
  fun u v => inferInstanceAs (Decidable (parentTreeAdjBool spec u v = true))

/-- Every `parentTree spec` is a tree (`IsTree`). -/
theorem isTree_parentTree : ∀ {n : ℕ} (spec : ParentSpec n), (parentTree spec).IsTree
  | 0, .root => by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨⟨fun u v => ?_⟩, ?_⟩
      · have h : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
        subst h; exact Reachable.refl _
      · have hempty : (parentTree .root).edgeSet = ∅ := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            change parentTreeAdjBool .root u v = true ↔ False
            simp [parentTreeAdjBool]
        rw [hempty]
        simp
  | n + 1, .snoc spec p => by
      have ih := isTree_parentTree spec
      let T := parentTree (.snoc spec p)
      let T₀ := parentTree spec
      have hcast_adj : ∀ i j : Fin (n + 1), T₀.Adj i j ↔ T.Adj i.castSucc j.castSucc := by
        intro i j
        change parentTreeAdjBool spec i j = true ↔
          parentTreeAdjBool (.snoc spec p) i.castSucc j.castSucc = true
        simp only [parentTreeAdjBool]
        have hi : i.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last i).ne
        have hj : j.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last j).ne
        simp [hi, hj]
      have hcast_reach : ∀ i j : Fin (n + 1),
          T₀.Reachable i j → T.Reachable i.castSucc j.castSucc := by
        intro i j ⟨q⟩
        induction q with
        | nil => exact Reachable.refl _
        | @cons a b c hadj _ ihq =>
          exact ((hcast_adj a b).mp hadj).reachable.trans ihq
      have hlast_adj : T.Adj (Fin.last (n + 1)) p.castSucc := by
        change parentTreeAdjBool (.snoc spec p) (Fin.last (n + 1)) p.castSucc = true
        simp [parentTreeAdjBool]
      have hto_p : ∀ u : Fin (n + 2), T.Reachable u p.castSucc := by
        intro u
        by_cases hu : u = Fin.last (n + 1)
        · subst hu; exact hlast_adj.reachable
        · have heq_cs : (u.castPred hu).castSucc = u := Fin.castSucc_castPred u hu
          rw [← heq_cs]
          exact hcast_reach (u.castPred hu) p (ih.connected (u.castPred hu) p)
      have hconn : T.Connected := ⟨fun u v => (hto_p u).trans (hto_p v).symm⟩
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      have hedge : T.edgeFinset =
          insert s(Fin.last (n + 1), p.castSucc)
            (T₀.edgeFinset.image (Sym2.map Fin.castSucc)) := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_image]
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet]
          by_cases hu : u = Fin.last (n + 1)
          · subst hu
            by_cases hv : v = Fin.last (n + 1)
            · subst hv
              constructor
              · intro h; exact False.elim (T.loopless.irrefl _ h)
              · rintro (heq | ⟨z, _, heq⟩)
                · rcases Sym2.eq_iff.mp heq with (⟨_, h2⟩ | ⟨h1, _⟩)
                  · exact False.elim ((Fin.castSucc_lt_last p).ne' h2)
                  · exact False.elim ((Fin.castSucc_lt_last p).ne' h1)
                · induction z using Sym2.ind with
                  | _ a b =>
                    rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨h1, _⟩) <;>
                      exact False.elim ((Fin.castSucc_lt_last a).ne h1)
            · constructor
              · intro hadj
                change parentTreeAdjBool (.snoc spec p) (Fin.last (n + 1)) v = true at hadj
                simp only [parentTreeAdjBool, ↓reduceDIte, decide_eq_true_eq] at hadj
                left; rw [hadj]
              · rintro (heq | ⟨z, _, heq⟩)
                · rcases Sym2.eq_iff.mp heq with (⟨_, rfl⟩ | ⟨h1, _⟩)
                  · exact hlast_adj
                  · exact False.elim ((Fin.castSucc_lt_last p).ne' h1)
                · induction z using Sym2.ind with
                  | _ a b =>
                    rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨_, h2⟩)
                    · exact False.elim ((Fin.castSucc_lt_last a).ne h1)
                    · exact False.elim ((Fin.castSucc_lt_last b).ne h2)
          · by_cases hv : v = Fin.last (n + 1)
            · subst hv
              constructor
              · intro hadj
                have hadj' := hadj.symm
                change parentTreeAdjBool (.snoc spec p) (Fin.last (n + 1)) u = true at hadj'
                simp only [parentTreeAdjBool, ↓reduceDIte, decide_eq_true_eq] at hadj'
                left; rw [hadj', Sym2.eq_swap]
              · rintro (heq | ⟨z, _, heq⟩)
                · rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨rfl, _⟩)
                  · exact False.elim (hu h1)
                  · exact hlast_adj.symm
                · induction z using Sym2.ind with
                  | _ a b =>
                    rcases Sym2.eq_iff.mp heq with (⟨_, h2⟩ | ⟨h1, _⟩)
                    · exact False.elim ((Fin.castSucc_lt_last b).ne h2)
                    · exact False.elim ((Fin.castSucc_lt_last a).ne h1)
            · have hu_eq : (u.castPred hu).castSucc = u := Fin.castSucc_castPred u hu
              have hv_eq : (v.castPred hv).castSucc = v := Fin.castSucc_castPred v hv
              constructor
              · intro hadj
                right
                refine ⟨s(u.castPred hu, v.castPred hv), ?_, ?_⟩
                · rw [SimpleGraph.mem_edgeSet, hcast_adj, hu_eq, hv_eq]
                  exact hadj
                · simp [hu_eq, hv_eq]
              · rintro (heq | ⟨z, hz, heq⟩)
                · rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨_, h2⟩)
                  · exact False.elim (hu h1)
                  · exact False.elim (hv h2)
                · induction z using Sym2.ind with
                  | _ a b =>
                    rw [SimpleGraph.mem_edgeSet, hcast_adj] at hz
                    rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                    · exact hz
                    · exact hz.symm
      have hnot_mem : s(Fin.last (n + 1), p.castSucc) ∉
          T₀.edgeFinset.image (Sym2.map Fin.castSucc) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, _, heq⟩
        induction z using Sym2.ind with
        | _ a b =>
          rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact (Fin.castSucc_lt_last a).ne h1
          · exact (Fin.castSucc_lt_last b).ne h2
      have hcard_e : Nat.card T.edgeSet = T.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
      rw [hcard_e, hedge, Finset.card_insert_of_notMem hnot_mem,
          Finset.card_image_of_injective _ (Sym2.map.injective (Fin.castSucc_injective _))]
      have hT₀_e : T₀.edgeFinset.card + 1 = Fintype.card (Fin (n + 1)) := ih.card_edgeFinset
      rw [Fintype.card_fin] at hT₀_e
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      omega

/-- Computable vertex-degree counter using only `DecidableRel G.Adj`. -/
def computableAdjCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ∑ v : V, if G.Adj u v then 1 else 0

/-- One-hop neighbor degree-square sum. -/
def computableNeighborSquare {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ∑ v : V, if G.Adj u v then computableAdjCount G v * computableAdjCount G v else 0

/-- Two-hop iterated neighbor square sum. -/
def computableTwoHopSquare {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ∑ v : V, if G.Adj u v then computableNeighborSquare G v * computableNeighborSquare G v else 0

/-- Global computable two-hop degree-moment graph invariant. -/
def iteratedNeighborSquareSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ u : V, computableTwoHopSquare G u * computableTwoHopSquare G u

theorem iteratedNeighborSquareSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    iteratedNeighborSquareSum G = iteratedNeighborSquareSum H := by
  have hdeg : ∀ u : V, computableAdjCount G u = computableAdjCount H (φ u) := by
    intro u
    unfold computableAdjCount
    refine Fintype.sum_equiv φ.toEquiv _ _ fun v => ?_
    by_cases h : G.Adj u v
    · have h' : H.Adj (φ u) (φ v) := φ.map_adj_iff.mpr h
      simp [h, h']
    · have h' : ¬ H.Adj (φ u) (φ v) := fun hh => h (φ.map_adj_iff.mp hh)
      simp [h, h']
  have hnb1 : ∀ u : V, computableNeighborSquare G u = computableNeighborSquare H (φ u) := by
    intro u
    unfold computableNeighborSquare
    refine Fintype.sum_equiv φ.toEquiv _ _ fun v => ?_
    by_cases h : G.Adj u v
    · have h' : H.Adj (φ u) (φ v) := φ.map_adj_iff.mpr h
      simp [h, h', hdeg v]
    · have h' : ¬ H.Adj (φ u) (φ v) := fun hh => h (φ.map_adj_iff.mp hh)
      simp [h, h']
  have hnb2 : ∀ u : V, computableTwoHopSquare G u = computableTwoHopSquare H (φ u) := by
    intro u
    unfold computableTwoHopSquare
    refine Fintype.sum_equiv φ.toEquiv _ _ fun v => ?_
    by_cases h : G.Adj u v
    · have h' : H.Adj (φ u) (φ v) := φ.map_adj_iff.mpr h
      simp [h, h', hnb1 v]
    · have h' : ¬ H.Adj (φ u) (φ v) := fun hh => h (φ.map_adj_iff.mp hh)
      simp [h, h']
  unfold iteratedNeighborSquareSum
  refine Fintype.sum_equiv φ.toEquiv _ _ fun u => ?_
  dsimp
  rw [hnb2 u]

end ParentTreeKernelEngine

section KernelTallyAndSporadicJumps

/-- Fixed-length inductive boolean edge-selection vector aligned with `ParentSpec n`. -/
inductive BoolVec : ℕ → Type
  | nil : BoolVec 0
  | snoc : ∀ {n : ℕ}, BoolVec n → Bool → BoolVec (n + 1)

/-- Last boolean flag of `BoolVec (n + 1)`. -/
def BoolVec.head : ∀ {n : ℕ}, BoolVec (n + 1) → Bool
  | _, .snoc _ b => b

/-- Prefix `BoolVec n` of `BoolVec (n + 1)`. -/
def BoolVec.tail : ∀ {n : ℕ}, BoolVec (n + 1) → BoolVec n
  | _, .snoc fs _ => fs

private def boolVecZeroEquiv : Unit ≃ BoolVec 0 where
  toFun _ := .nil
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv v := by cases v; rfl

private def boolVecSuccEquiv (n : ℕ) : (BoolVec n × Bool) ≃ BoolVec (n + 1) where
  toFun p := .snoc p.1 p.2
  invFun v := (v.tail, v.head)
  left_inv p := by cases p; rfl
  right_inv v := by cases v; rfl

instance instDecidableEqBoolVec : ∀ (n : ℕ), DecidableEq (BoolVec n)
  | 0 => fun a b => by cases a; cases b; exact isTrue rfl
  | n + 1 => fun a b =>
      match a, b with
      | .snoc fs₁ b₁, .snoc fs₂ b₂ =>
          letI := instDecidableEqBoolVec n
          if h₁ : fs₁ = fs₂ then
            if h₂ : b₁ = b₂ then isTrue (by rw [h₁, h₂])
            else isFalse (fun h => h₂ (congrArg BoolVec.head h))
          else isFalse (fun h => h₁ (congrArg BoolVec.tail h))

instance instFintypeBoolVec : ∀ (n : ℕ), Fintype (BoolVec n)
  | 0 => Fintype.ofEquiv Unit boolVecZeroEquiv
  | n + 1 =>
      letI := instFintypeBoolVec n
      letI := instDecidableEqBoolVec (n + 1)
      Fintype.ofEquiv (BoolVec n × Bool) (boolVecSuccEquiv n)

/-- Number of selected edges (`true` entries) in `flags : BoolVec n`. -/
def keptEdges : ∀ {n : ℕ}, BoolVec n → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc fs b => keptEdges fs + if b then 1 else 0

/-- Spanning edge subset of `parentTree spec` selected by `flags : BoolVec n`. -/
def flagsEdgeFinset : ∀ {n : ℕ}, ParentSpec n → BoolVec n → Finset (Sym2 (Fin (n + 1)))
  | 0, .root, .nil => ∅
  | n + 1, .snoc spec p, .snoc fs b =>
      let base := (flagsEdgeFinset spec fs).image (Sym2.map Fin.castSucc)
      if b then insert s(Fin.last (n + 1), p.castSucc) base else base

private lemma flagsEdgeFinset_subset_and_card :
    ∀ {n : ℕ} (spec : ParentSpec n) (flags : BoolVec n),
      (∀ e ∈ flagsEdgeFinset spec flags, e ∈ (parentTree spec).edgeSet) ∧
      (flagsEdgeFinset spec flags).card = keptEdges flags
  | 0, .root, .nil => ⟨fun _ h => False.elim (Finset.notMem_empty _ h), rfl⟩
  | n + 1, .snoc spec p, .snoc fs b => by
      rcases flagsEdgeFinset_subset_and_card spec fs with ⟨hsub₀, hcard₀⟩
      let base := (flagsEdgeFinset spec fs).image (Sym2.map Fin.castSucc)
      have hbase_sub : ∀ e ∈ base, e ∈ (parentTree (.snoc spec p)).edgeSet := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
        have hz₀ := hsub₀ z hz
        induction z using Sym2.ind with
        | _ u v =>
          rw [unorderedPair_map]
          rw [SimpleGraph.mem_edgeSet] at hz₀ ⊢
          change parentTreeAdjBool (.snoc spec p) u.castSucc v.castSucc = true
          simp only [parentTreeAdjBool]
          have hu : u.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last u).ne
          have hv : v.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last v).ne
          simp only [hu, hv, ↓reduceDIte, Fin.castPred_castSucc]
          exact hz₀
      have hbase_card : base.card = keptEdges fs := by
        rw [Finset.card_image_of_injective _ (Sym2.map.injective (Fin.castSucc_injective _)),
            hcard₀]
      have hnot_in_base : s(Fin.last (n + 1), p.castSucc) ∉ base := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, _, heq⟩
        induction z using Sym2.ind with
        | _ u v =>
          rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact (Fin.castSucc_lt_last u).ne h1
          · exact (Fin.castSucc_lt_last v).ne h2
      have hlast_edge : s(Fin.last (n + 1), p.castSucc) ∈ (parentTree (.snoc spec p)).edgeSet := by
        rw [SimpleGraph.mem_edgeSet]
        change parentTreeAdjBool (.snoc spec p) (Fin.last (n + 1)) p.castSucc = true
        simp [parentTreeAdjBool]
      cases b
      · simp only [flagsEdgeFinset, keptEdges, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ⟨hbase_sub, hbase_card⟩
      · simp only [flagsEdgeFinset, keptEdges, ↓reduceIte]
        refine ⟨fun e he => ?_, ?_⟩
        · rcases Finset.mem_insert.mp he with (rfl | heb)
          · exact hlast_edge
          · exact hbase_sub e heb
        · rw [Finset.card_insert_of_notMem hnot_in_base, hbase_card]

private lemma flagsEdgeFinset_bijective :
    ∀ {n : ℕ} (spec : ParentSpec n),
      (∀ f₁ f₂ : BoolVec n, flagsEdgeFinset spec f₁ = flagsEdgeFinset spec f₂ → f₁ = f₂) ∧
      (∀ A : Finset (Sym2 (Fin (n + 1))),
        (∀ e ∈ A, e ∈ (parentTree spec).edgeSet) → ∃ f : BoolVec n, flagsEdgeFinset spec f = A)
  | 0, .root =>
      ⟨fun f₁ f₂ _ => by cases f₁; cases f₂; rfl,
       fun A hA => ⟨.nil, by
         ext e
         simp only [flagsEdgeFinset, Finset.notMem_empty, false_iff]
         intro he
         have heT := hA e he
         induction e using Sym2.ind with
         | _ u v =>
           rw [SimpleGraph.mem_edgeSet] at heT
           change false = true at heT
           cases heT⟩⟩
  | n + 1, .snoc spec p => by
      rcases flagsEdgeFinset_bijective spec with ⟨hinj₀, hsurj₀⟩
      let eLast : Sym2 (Fin (n + 2)) := s(Fin.last (n + 1), p.castSucc)
      have hnot_base : ∀ fs : BoolVec n,
          eLast ∉ (flagsEdgeFinset spec fs).image (Sym2.map Fin.castSucc) := by
        intro fs hmem
        rcases Finset.mem_image.mp hmem with ⟨z, _, heq⟩
        induction z using Sym2.ind with
        | _ u v =>
          rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact (Fin.castSucc_lt_last u).ne h1
          · exact (Fin.castSucc_lt_last v).ne h2
      constructor
      · intro f₁ f₂ heq
        cases f₁ with
        | snoc fs₁ b₁ =>
          cases f₂ with
          | snoc fs₂ b₂ =>
            have hb : b₁ = b₂ := by
              have hmem₁ : eLast ∈ flagsEdgeFinset (.snoc spec p) (.snoc fs₁ b₁) ↔ b₁ = true := by
                cases b₁ <;> simp [flagsEdgeFinset, eLast, hnot_base fs₁]
              have hmem₂ : eLast ∈ flagsEdgeFinset (.snoc spec p) (.snoc fs₂ b₂) ↔ b₂ = true := by
                cases b₂ <;> simp [flagsEdgeFinset, eLast, hnot_base fs₂]
              rw [heq] at hmem₁
              exact Bool.eq_iff_iff.mpr (hmem₁.symm.trans hmem₂)
            subst hb
            have hbase_eq : (flagsEdgeFinset spec fs₁).image (Sym2.map Fin.castSucc) =
                (flagsEdgeFinset spec fs₂).image (Sym2.map Fin.castSucc) := by
              cases b₁
              · simpa [flagsEdgeFinset] using heq
              · simp only [flagsEdgeFinset, ↓reduceIte] at heq
                have h1 := congrArg (fun S => S.erase s(Fin.last (n + 1), p.castSucc)) heq
                rwa [Finset.erase_insert (hnot_base fs₁), Finset.erase_insert (hnot_base fs₂)] at h1
            have hfs_eq : flagsEdgeFinset spec fs₁ = flagsEdgeFinset spec fs₂ := by
              have hinj_map := Sym2.map.injective (Fin.castSucc_injective (n + 1))
              ext z
              constructor
              · intro hz
                rcases Finset.mem_image.mp (hbase_eq ▸ Finset.mem_image_of_mem _ hz) with ⟨w, hw, hwz⟩
                exact hinj_map hwz ▸ hw
              · intro hz
                rcases Finset.mem_image.mp (hbase_eq.symm ▸ Finset.mem_image_of_mem _ hz) with ⟨w, hw, hwz⟩
                exact hinj_map hwz ▸ hw
            rw [hinj₀ fs₁ fs₂ hfs_eq]
      · intro A hA
        let A₀ : Finset (Sym2 (Fin (n + 1))) :=
          (parentTree spec).edgeFinset.filter (fun z => Sym2.map Fin.castSucc z ∈ A)
        have hA₀_sub : ∀ z ∈ A₀, z ∈ (parentTree spec).edgeSet := by
          intro z hz
          have hzE := (Finset.mem_filter.mp hz).1
          rwa [SimpleGraph.mem_edgeFinset] at hzE
        rcases hsurj₀ A₀ hA₀_sub with ⟨fs, hfs⟩
        let b : Bool := decide (eLast ∈ A)
        refine ⟨.snoc fs b, ?_⟩
        ext e
        have hA_decomp : ∀ x ∈ A, x = eLast ∨
            ∃ z ∈ (parentTree spec).edgeFinset, Sym2.map Fin.castSucc z = x := by
          intro x hx
          have hxT := hA x hx
          induction x using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeSet] at hxT
            by_cases hu : u = Fin.last (n + 1)
            · subst hu
              change parentTreeAdjBool (.snoc spec p) (Fin.last (n + 1)) v = true at hxT
              simp only [parentTreeAdjBool] at hxT
              by_cases hv : v = Fin.last (n + 1)
              · subst hv
                have hne : Fin.last (n + 1) ≠ p.castSucc := (Fin.castSucc_lt_last p).ne'
                simp [hne] at hxT
              · simp only [↓reduceDIte, decide_eq_true_eq] at hxT
                left; rw [hxT]
            · by_cases hv : v = Fin.last (n + 1)
              · subst hv
                change parentTreeAdjBool (.snoc spec p) u (Fin.last (n + 1)) = true at hxT
                simp only [parentTreeAdjBool, hu, ↓reduceDIte, decide_eq_true_eq] at hxT
                left; rw [hxT, Sym2.eq_swap]
              · right
                refine ⟨s(u.castPred hu, v.castPred hv), ?_, ?_⟩
                · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
                  change parentTreeAdjBool spec (u.castPred hu) (v.castPred hv) = true
                  change parentTreeAdjBool (.snoc spec p) u v = true at hxT
                  simpa [parentTreeAdjBool, hu, hv] using hxT
                · simp [Fin.castSucc_castPred]
        by_cases hb_in : eLast ∈ A
        · have hb_true : b = true := decide_eq_true hb_in
          rw [hb_true]
          simp only [flagsEdgeFinset, ↓reduceIte]
          rw [hfs, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (rfl | ⟨z, hz, rfl⟩)
            · exact hb_in
            · exact (Finset.mem_filter.mp hz).2
          · intro heA
            rcases hA_decomp e heA with (rfl | ⟨z, hzT, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨z, Finset.mem_filter.mpr ⟨hzT, heA⟩, rfl⟩
        · have hb_false : b = false := decide_eq_false hb_in
          rw [hb_false]
          simp only [flagsEdgeFinset, Bool.false_eq_true, ↓reduceIte]
          rw [hfs, Finset.mem_image]
          constructor
          · rintro ⟨z, hz, rfl⟩
            exact (Finset.mem_filter.mp hz).2
          · intro heA
            rcases hA_decomp e heA with (rfl | ⟨z, hzT, rfl⟩)
            · exact False.elim (hb_in heA)
            · exact ⟨z, Finset.mem_filter.mpr ⟨hzT, heA⟩, rfl⟩

/-- Fast closure-free list update adding `val` at 0-based index `idx`. -/
def addAtIdx : ℕ → ℕ → List ℕ → List ℕ
  | 0, val, x :: xs => (x + val) :: xs
  | k + 1, val, x :: xs => x :: addAtIdx k val xs
  | _, _, [] => []

private lemma revWeightList_step {n : ℕ} (w : Fin (n + 2) → ℕ) (p : Fin (n + 1)) :
    addAtIdx (n - p.val) (w (Fin.last (n + 1)))
      (List.ofFn (fun j : Fin (n + 1) => w (Fin.rev j).castSucc)) =
    List.ofFn (fun j : Fin (n + 1) =>
      if Fin.rev j = p then w (Fin.rev j).castSucc + w (Fin.last (n + 1))
      else w (Fin.rev j).castSucc) := by
  have hlen1 : (addAtIdx (n - p.val) (w (Fin.last (n + 1)))
      (List.ofFn (fun j : Fin (n + 1) => w (Fin.rev j).castSucc))).length = n + 1 := by
    have hlen_add : ∀ (k val : ℕ) (L : List ℕ), (addAtIdx k val L).length = L.length := by
      intro k val L
      induction k generalizing L with
      | zero => cases L <;> simp [addAtIdx]
      | succ k ih => cases L <;> simp [addAtIdx, ih]
    rw [hlen_add, List.length_ofFn]
  apply List.ext_getElem
  · rw [hlen1, List.length_ofFn]
  · intro idx h1 h2
    have hidx_lt : idx < n + 1 := by rw [hlen1] at h1; exact h1
    have hget_add : ∀ (k val : ℕ) (L : List ℕ) (i : ℕ)
        (hi1 : i < (addAtIdx k val L).length) (hi2 : i < L.length),
        (addAtIdx k val L)[i]'hi1 = if i = k then L[i]'hi2 + val else L[i]'hi2 := by
      intro k val L
      induction k generalizing L with
      | zero =>
        intro i hi1 hi2
        cases L with
        | nil => simp at hi2
        | cons x xs =>
          cases i <;> simp [addAtIdx]
      | succ k ih =>
        intro i hi1 hi2
        cases L with
        | nil => simp at hi2
        | cons x xs =>
          cases i with
          | zero => simp [addAtIdx]
          | succ i =>
            simp only [addAtIdx, List.getElem_cons_succ, Nat.succ_inj]
            exact ih xs i (by simpa [addAtIdx] using hi1) (by simpa using hi2)
    rw [hget_add (n - p.val) (w (Fin.last (n + 1))) _ idx h1 (by rw [List.length_ofFn]; exact hidx_lt),
        List.getElem_ofFn, List.getElem_ofFn]
    let j : Fin (n + 1) := ⟨idx, hidx_lt⟩
    have hp_lt : p.val < n + 1 := p.isLt
    have hiff : (idx = n - p.val) ↔ (Fin.rev j = p) := by
      rw [Fin.ext_iff, Fin.val_rev]
      dsimp [j]
      omega
    change (if idx = n - p.val then w (Fin.rev j).castSucc + w (Fin.last (n + 1))
        else w (Fin.rev j).castSucc) =
      (if Fin.rev j = p then w (Fin.rev j).castSucc + w (Fin.last (n + 1))
        else w (Fin.rev j).castSucc)
    by_cases h : idx = n - p.val
    · have h' : Fin.rev j = p := hiff.mp h
      simp [h, h']
    · have h' : Fin.rev j ≠ p := fun hh => h (hiff.mpr hh)
      simp [h, h']

/-- Pure-kernel O(n) partition evaluator operating on reversed weight list `[w_n, ..., w_0]`. -/
def evalRevWeights : ∀ {n : ℕ}, ParentSpec n → List ℕ → BoolVec n → List ℕ
  | 0, .root, revW, .nil => [revW.headD 0]
  | n + 1, .snoc spec p, revW, .snoc fs b =>
      match revW with
      | [] => []
      | wn :: rest =>
          if b then
            evalRevWeights spec (addAtIdx (n - p.val) wn rest) fs
          else
            wn :: evalRevWeights spec rest fs

/-- Weighted connected-component sum multiset for `spanningEdgeSubgraph A`. -/
private noncomputable def weightedComponentSizes {V : Type*} [Fintype V]
    (A : Finset (Sym2 V)) (w : V → ℕ) : Multiset ℕ := by
  classical
  let H := spanningEdgeSubgraph A
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  exact (Finset.univ : Finset H.ConnectedComponent).val.map
    (fun C => ∑ x ∈ Finset.univ.filter (fun x : V => H.connectedComponentMk x = C), w x)

private lemma weightedComponentSizes_ones {V : Type*} [Fintype V] (A : Finset (Sym2 V)) :
    weightedComponentSizes A (fun _ => 1) = componentSizePartition A := by
  classical
  let H := spanningEdgeSubgraph A
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  unfold weightedComponentSizes componentSizePartition
  change (Finset.univ : Finset H.ConnectedComponent).val.map _ =
    (Finset.univ : Finset H.ConnectedComponent).val.map (fun C => Nat.card C.supp)
  refine Multiset.map_congr rfl fun C _ => ?_
  have heq : C.supp = ↑(Finset.univ.filter (fun x : V => H.connectedComponentMk x = C)) := by
    ext x; simp [ConnectedComponent.mem_supp_iff]
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Universal Weighted Parent-Tree Partition Bridge**:
`evalRevWeights` computes the exact `weightedComponentSizes` multiset of `flagsEdgeFinset spec flags`. -/
private lemma evalRevWeights_coe_eq_weightedComponentSizes :
    ∀ {n : ℕ} (spec : ParentSpec n) (w : Fin (n + 1) → ℕ) (flags : BoolVec n),
      ((evalRevWeights spec (List.ofFn (fun j : Fin (n + 1) => w (Fin.rev j))) flags : List ℕ) :
        Multiset ℕ) =
      weightedComponentSizes (flagsEdgeFinset spec flags) w
  | 0, .root, w, .nil => by
      classical
      simp only [evalRevWeights, flagsEdgeFinset]
      unfold weightedComponentSizes
      dsimp only
      have hhd : (List.ofFn (fun j : Fin 1 => w j.rev)).headD 0 = w 0 := rfl
      have hsub : ∀ C : (spanningEdgeSubgraph (∅ : Finset (Sym2 (Fin 1)))).ConnectedComponent,
          C = (spanningEdgeSubgraph (∅ : Finset (Sym2 (Fin 1)))).connectedComponentMk 0 := by
        intro C
        induction C using ConnectedComponent.ind with
        | h u => exact congrArg _ (Subsingleton.elim u 0)
      have hfilt : Finset.univ.filter (fun x : Fin 1 =>
          (spanningEdgeSubgraph (∅ : Finset (Sym2 (Fin 1)))).connectedComponentMk x =
          (spanningEdgeSubgraph (∅ : Finset (Sym2 (Fin 1)))).connectedComponentMk 0) = {0} := by
        ext x
        rw [Subsingleton.elim x 0]
        simp
      have hmap : ∀ [inst : Fintype (spanningEdgeSubgraph (∅ : Finset (Sym2 (Fin 1)))).ConnectedComponent],
          Multiset.map (fun C => ∑ x with (spanningEdgeSubgraph (∅ : Finset (Sym2 (Fin 1)))).connectedComponentMk x = C, w x)
            (@Finset.univ _ inst).val = ↑[w 0] := by
        intro inst
        have huniv : @Finset.univ _ inst =
            {(spanningEdgeSubgraph (∅ : Finset (Sym2 (Fin 1)))).connectedComponentMk 0} := by
          ext C
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact hsub C
        rw [huniv, Finset.singleton_val, Multiset.map_singleton, hfilt, Finset.sum_singleton]
        rfl
      rw [hhd]
      convert (hmap).symm
  | n + 1, .snoc spec p, w, .snoc fs b => by
      classical
      have hhead : List.ofFn (fun j : Fin (n + 2) => w (Fin.rev j)) =
          w (Fin.last (n + 1)) :: List.ofFn (fun j : Fin (n + 1) => w (Fin.rev j).castSucc) := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          cases idx with
          | zero =>
            simp only [List.getElem_ofFn, List.getElem_cons_zero]
            rfl
          | succ k =>
            simp only [List.getElem_ofFn, List.getElem_cons_succ]
            congr 1
            apply Fin.ext
            rw [Fin.val_castSucc, Fin.val_rev, Fin.val_rev]
            dsimp
            omega
      let A₀ := flagsEdgeFinset spec fs
      let H₀ := spanningEdgeSubgraph A₀
      let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite _
      have hA₀_sub : ∀ e ∈ A₀, e ∈ (parentTree spec).edgeSet :=
        (flagsEdgeFinset_subset_and_card spec fs).1
      cases b
      · rw [hhead]
        simp only [evalRevWeights, Bool.false_eq_true, ↓reduceIte]
        let w' : Fin (n + 1) → ℕ := fun i => w i.castSucc
        change w (Fin.last (n + 1)) ::ₘ
            ((evalRevWeights spec (List.ofFn (fun j : Fin (n + 1) => w' (Fin.rev j))) fs : List ℕ) :
              Multiset ℕ) = _
        rw [evalRevWeights_coe_eq_weightedComponentSizes spec w' fs]
        let A := flagsEdgeFinset (.snoc spec p) (.snoc fs false)
        let H := spanningEdgeSubgraph A
        let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
        have hA_eq : A = A₀.image (Sym2.map Fin.castSucc) := by
          simp [A, A₀, flagsEdgeFinset]
        have hlast_iso : ∀ x : Fin (n + 2),
            H.Reachable (Fin.last (n + 1)) x ↔ x = Fin.last (n + 1) := by
          intro x
          constructor
          · rintro ⟨q⟩
            cases q with
            | nil => rfl
            | @cons _ y _ hadj _ =>
              rw [spanningEdgeSubgraph_adj, hA_eq] at hadj
              rcases Finset.mem_image.mp hadj.1 with ⟨z, _, heq⟩
              induction z using Sym2.ind with
              | _ u₁ u₂ =>
                rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨_, h2⟩)
                · exact False.elim ((Fin.castSucc_lt_last u₁).ne h1)
                · exact False.elim ((Fin.castSucc_lt_last u₂).ne h2)
          · rintro rfl; exact Reachable.refl _
        have hcast_reach : ∀ i j : Fin (n + 1),
            H.Reachable i.castSucc j.castSucc ↔ H₀.Reachable i j := by
          intro i j
          constructor
          · rintro ⟨q⟩
            have hwalk : ∀ {x y : Fin (n + 2)}, H.Walk x y →
                ∀ (hx : x ≠ Fin.last (n + 1)) (hy : y ≠ Fin.last (n + 1)),
                  H₀.Reachable (x.castPred hx) (y.castPred hy) := by
              intro x y r
              induction r with
              | nil => intro _ _; exact Reachable.refl _
              | @cons x z y hadj _ ihr =>
                intro hx hy
                have hz : z ≠ Fin.last (n + 1) := fun h => by
                  rw [h] at hadj
                  exact hx ((hlast_iso x).mp hadj.symm.reachable)
                rw [spanningEdgeSubgraph_adj, hA_eq] at hadj
                rcases Finset.mem_image.mp hadj.1 with ⟨e₀, he₀, heq⟩
                have hadj₀ : H₀.Adj (x.castPred hx) (z.castPred hz) := by
                  rw [spanningEdgeSubgraph_adj]
                  refine ⟨?_, fun h => hadj.2 (by
                    rw [← Fin.castSucc_castPred x hx, ← Fin.castSucc_castPred z hz, h])⟩
                  have hmap_eq : Sym2.map Fin.castSucc s(x.castPred hx, z.castPred hz) =
                      Sym2.map Fin.castSucc e₀ := by
                    simpa [Fin.castSucc_castPred] using heq.symm
                  exact Sym2.map.injective (Fin.castSucc_injective _) hmap_eq ▸ he₀
                exact hadj₀.reachable.trans (ihr hz hy)
            have hi : i.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last i).ne
            have hj : j.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last j).ne
            simpa using hwalk q hi hj
          · rintro ⟨q⟩
            induction q with
            | nil => exact Reachable.refl _
            | @cons a c d hadj _ ihq =>
              rw [spanningEdgeSubgraph_adj] at hadj
              have hstep : H.Adj a.castSucc c.castSucc :=
                (spanningEdgeSubgraph_adj A a.castSucc c.castSucc).mpr
                  ⟨hA_eq ▸ Finset.mem_image_of_mem _ hadj.1,
                   fun h => hadj.2 (Fin.castSucc_injective _ h)⟩
              exact hstep.reachable.trans ihq
        let Clast := H.connectedComponentMk (Fin.last (n + 1))
        let φC : H₀.ConnectedComponent → H.ConnectedComponent :=
          ConnectedComponent.lift (fun i => H.connectedComponentMk i.castSucc)
            (fun i j hij _ => ConnectedComponent.sound ((hcast_reach i j).mpr ⟨hij⟩))
        have hφC_inj : Function.Injective φC := by
          intro K₁ K₂ heq
          induction K₁ using ConnectedComponent.ind with
          | h i =>
            induction K₂ using ConnectedComponent.ind with
            | h j =>
              exact ConnectedComponent.sound ((hcast_reach i j).mp (ConnectedComponent.exact heq))
        have hClast_not : Clast ∉ (Finset.univ : Finset H₀.ConnectedComponent).image φC := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨K, _, heq⟩
          induction K using ConnectedComponent.ind with
          | h i =>
            have hr : H.Reachable (Fin.last (n + 1)) i.castSucc :=
              ConnectedComponent.exact heq.symm
            exact (Fin.castSucc_lt_last i).ne ((hlast_iso i.castSucc).mp hr)
        have huniv_H : (Finset.univ : Finset H.ConnectedComponent) =
            insert Clast ((Finset.univ : Finset H₀.ConnectedComponent).image φC) := by
          ext C
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
          induction C using ConnectedComponent.ind with
          | h x =>
            by_cases hx : x = Fin.last (n + 1)
            · subst hx; exact Or.inl rfl
            · right
              refine ⟨H₀.connectedComponentMk (x.castPred hx), ?_⟩
              change H.connectedComponentMk (x.castPred hx).castSucc = H.connectedComponentMk x
              rw [Fin.castSucc_castPred]
        unfold weightedComponentSizes
        change _ = (Finset.univ : Finset H.ConnectedComponent).val.map _
        rw [huniv_H, Finset.insert_val_of_notMem hClast_not, Multiset.map_cons,
            Finset.image_val_of_injOn (fun x _ y _ h => hφC_inj h), Multiset.map_map]
        congr 1
        · have hfilt_last :
              Finset.univ.filter (fun x : Fin (n + 2) => H.connectedComponentMk x = Clast) =
              {Fin.last (n + 1)} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Clast, ConnectedComponent.eq]
            exact ⟨fun h => (hlast_iso x).mp h.symm, fun h => h ▸ Reachable.refl _⟩
          rw [hfilt_last, Finset.sum_singleton]
        · refine Multiset.map_congr rfl fun K _ => ?_
          induction K using ConnectedComponent.ind with
          | h i =>
            dsimp [Function.comp]
            have hfilt_K :
                Finset.univ.filter
                  (fun x : Fin (n + 2) => H.connectedComponentMk x = H.connectedComponentMk i.castSucc) =
                (Finset.univ.filter
                  (fun j : Fin (n + 1) => H₀.connectedComponentMk j = H₀.connectedComponentMk i)).image
                    Fin.castSucc := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                ConnectedComponent.eq]
              constructor
              · intro hx
                have hne : x ≠ Fin.last (n + 1) := fun h => by
                  rw [h] at hx
                  exact (Fin.castSucc_lt_last i).ne ((hlast_iso i.castSucc).mp hx)
                refine ⟨x.castPred hne, ?_, Fin.castSucc_castPred x hne⟩
                rw [← hcast_reach, Fin.castSucc_castPred]
                exact hx
              · rintro ⟨j, hj, rfl⟩
                exact (hcast_reach j i).mpr hj
            change _ = ∑ x ∈ Finset.univ.filter
              (fun x : Fin (n + 2) => H.connectedComponentMk x = H.connectedComponentMk i.castSucc), w x
            rw [hfilt_K, Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective _ h)]
      · rw [hhead]
        simp only [evalRevWeights, ↓reduceIte]
        rw [revWeightList_step w p]
        let w' : Fin (n + 1) → ℕ :=
          fun i => if i = p then w i.castSucc + w (Fin.last (n + 1)) else w i.castSucc
        change ((evalRevWeights spec (List.ofFn (fun j : Fin (n + 1) => w' (Fin.rev j))) fs :
            List ℕ) : Multiset ℕ) = _
        rw [evalRevWeights_coe_eq_weightedComponentSizes spec w' fs]
        let A := flagsEdgeFinset (.snoc spec p) (.snoc fs true)
        let H := spanningEdgeSubgraph A
        let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
        have hA_eq : A = insert s(Fin.last (n + 1), p.castSucc)
            (A₀.image (Sym2.map Fin.castSucc)) := by
          simp [A, A₀, flagsEdgeFinset]
        have hadj_lp : H.Adj (Fin.last (n + 1)) p.castSucc :=
          (spanningEdgeSubgraph_adj A _ _).mpr
            ⟨hA_eq ▸ Finset.mem_insert_self _ _, (Fin.castSucc_lt_last p).ne'⟩
        have hcast_reach : ∀ i j : Fin (n + 1),
            H.Reachable i.castSucc j.castSucc ↔ H₀.Reachable i j := by
          intro i j
          constructor
          · rintro ⟨q⟩
            let proj : Fin (n + 2) → Fin (n + 1) :=
              fun x => if hx : x = Fin.last (n + 1) then p else x.castPred hx
            have hwalk : ∀ {x y : Fin (n + 2)}, H.Walk x y → H₀.Reachable (proj x) (proj y) := by
              intro x y r
              induction r with
              | nil => exact Reachable.refl _
              | @cons x z y hadj _ ihr =>
                rw [spanningEdgeSubgraph_adj, hA_eq] at hadj
                rcases Finset.mem_insert.mp hadj.1 with (heqL | heqB)
                · rcases Sym2.eq_iff.mp heqL with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · have hp1 : proj (Fin.last (n + 1)) = p := by simp [proj]
                    have hp2 : proj p.castSucc = p := by
                      simp [proj, (Fin.castSucc_lt_last p).ne]
                    rw [hp1]; rw [hp2] at ihr; exact ihr
                  · have hp1 : proj (Fin.last (n + 1)) = p := by simp [proj]
                    have hp2 : proj p.castSucc = p := by
                      simp [proj, (Fin.castSucc_lt_last p).ne]
                    rw [hp2]; rw [hp1] at ihr; exact ihr
                · rcases Finset.mem_image.mp heqB with ⟨e₀, he₀, heq⟩
                  induction e₀ using Sym2.ind with
                  | _ u₁ u₂ =>
                    have hu12 : u₁ ≠ u₂ := (parentTree spec).ne_of_adj (hA₀_sub _ he₀)
                    rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                    · have hp1 : proj u₁.castSucc = u₁ := by
                        simp [proj, (Fin.castSucc_lt_last u₁).ne]
                      have hp2 : proj u₂.castSucc = u₂ := by
                        simp [proj, (Fin.castSucc_lt_last u₂).ne]
                      rw [hp1]; rw [hp2] at ihr
                      exact ((spanningEdgeSubgraph_adj A₀ u₁ u₂).mpr ⟨he₀, hu12⟩).reachable.trans ihr
                    · have hp1 : proj u₂.castSucc = u₂ := by
                        simp [proj, (Fin.castSucc_lt_last u₂).ne]
                      have hp2 : proj u₁.castSucc = u₁ := by
                        simp [proj, (Fin.castSucc_lt_last u₁).ne]
                      rw [hp1]; rw [hp2] at ihr
                      have he₀' : s(u₂, u₁) ∈ A₀ := by rwa [Sym2.eq_swap]
                      exact ((spanningEdgeSubgraph_adj A₀ u₂ u₁).mpr ⟨he₀', hu12.symm⟩).reachable.trans ihr
            have hpi : proj i.castSucc = i := by simp [proj, (Fin.castSucc_lt_last i).ne]
            have hpj : proj j.castSucc = j := by simp [proj, (Fin.castSucc_lt_last j).ne]
            simpa [hpi, hpj] using hwalk q
          · rintro ⟨q⟩
            induction q with
            | nil => exact Reachable.refl _
            | @cons a c d hadj _ ihq =>
              rw [spanningEdgeSubgraph_adj] at hadj
              have hstep : H.Adj a.castSucc c.castSucc :=
                (spanningEdgeSubgraph_adj A a.castSucc c.castSucc).mpr
                  ⟨hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hadj.1),
                   fun h => hadj.2 (Fin.castSucc_injective _ h)⟩
              exact hstep.reachable.trans ihq
        let eComp : H₀.ConnectedComponent ≃ H.ConnectedComponent :=
          { toFun := ConnectedComponent.lift (fun i => H.connectedComponentMk i.castSucc)
              (fun i j hij _ => ConnectedComponent.sound ((hcast_reach i j).mpr ⟨hij⟩))
            invFun := ConnectedComponent.lift
              (fun x => H₀.connectedComponentMk (if hx : x = Fin.last (n + 1) then p else x.castPred hx))
              (fun x y hxy _ => by
                have hreachH : H.Reachable x y := ⟨hxy⟩
                have h1 : H.Reachable
                    (if hx : x = Fin.last (n + 1) then p else x.castPred hx).castSucc x := by
                  by_cases hx : x = Fin.last (n + 1)
                  · subst hx; simpa using hadj_lp.symm.reachable
                  · simp [hx, Fin.castSucc_castPred]
                have h2 : H.Reachable y
                    (if hy : y = Fin.last (n + 1) then p else y.castPred hy).castSucc := by
                  by_cases hy : y = Fin.last (n + 1)
                  · subst hy; simpa using hadj_lp.reachable
                  · simp [hy, Fin.castSucc_castPred]
                exact ConnectedComponent.sound ((hcast_reach _ _).mp (h1.trans (hreachH.trans h2))))
            left_inv := fun K => by
              induction K using ConnectedComponent.ind with
              | h i =>
                change H₀.connectedComponentMk _ = H₀.connectedComponentMk i
                simp [(Fin.castSucc_lt_last i).ne]
            right_inv := fun C => by
              induction C using ConnectedComponent.ind with
              | h x =>
                change H.connectedComponentMk _ = H.connectedComponentMk x
                by_cases hx : x = Fin.last (n + 1)
                · subst hx
                  simpa using ConnectedComponent.sound hadj_lp.symm.reachable
                · simp [hx, Fin.castSucc_castPred] }
        unfold weightedComponentSizes
        have hval : (Finset.univ : Finset H.ConnectedComponent).val =
            (Finset.univ : Finset H₀.ConnectedComponent).val.map eComp := by
          have himg : (Finset.univ : Finset H₀.ConnectedComponent).map eComp.toEmbedding = Finset.univ := by
            ext C; simp
          exact congrArg Finset.val himg.symm
        change (Finset.univ : Finset H₀.ConnectedComponent).val.map _ =
          (Finset.univ : Finset H.ConnectedComponent).val.map _
        rw [hval, Multiset.map_map]
        refine Multiset.map_congr rfl fun K _ => ?_
        induction K using ConnectedComponent.ind with
        | h i =>
          dsimp [Function.comp]
          let S₀ := Finset.univ.filter
            (fun j : Fin (n + 1) => H₀.connectedComponentMk j = H₀.connectedComponentMk i)
          let S₁ := Finset.univ.filter
            (fun x : Fin (n + 2) => H.connectedComponentMk x = H.connectedComponentMk i.castSucc)
          change (∑ j ∈ S₀, if j = p then w j.castSucc + w (Fin.last (n + 1)) else w j.castSucc) =
            ∑ x ∈ S₁, w x
          by_cases hp_in : p ∈ S₀
          · have hp_reach : H₀.Reachable p i :=
              ConnectedComponent.exact (Finset.mem_filter.mp hp_in).2
            have hS₁_eq : S₁ = insert (Fin.last (n + 1)) (S₀.image Fin.castSucc) := by
              ext x
              simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_image, ConnectedComponent.eq]
              by_cases hx : x = Fin.last (n + 1)
              · subst hx
                simp only [true_or, iff_true]
                exact hadj_lp.reachable.trans ((hcast_reach p i).mpr hp_reach)
              · simp only [hx, false_or]
                constructor
                · intro h
                  refine ⟨x.castPred hx, ?_, Fin.castSucc_castPred x hx⟩
                  rw [← hcast_reach, Fin.castSucc_castPred]
                  exact h
                · rintro ⟨j, hj, rfl⟩
                  exact (hcast_reach j i).mpr hj
            have hnot_in : Fin.last (n + 1) ∉ S₀.image Fin.castSucc := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨j, _, h⟩
              exact (Fin.castSucc_lt_last j).ne h
            rw [hS₁_eq, Finset.sum_insert hnot_in,
                Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective _ h)]
            have hsplit :
                (∑ j ∈ S₀, if j = p then w j.castSucc + w (Fin.last (n + 1)) else w j.castSucc) =
                (∑ j ∈ S₀, w j.castSucc) +
                  ∑ j ∈ S₀, if j = p then w (Fin.last (n + 1)) else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hjp : j = p <;> simp [hjp]
            rw [hsplit, Finset.sum_ite_eq' S₀ p]
            simp only [hp_in, ↓reduceIte]
            rw [add_comm]
          · have hS₁_eq : S₁ = S₀.image Fin.castSucc := by
              ext x
              simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                ConnectedComponent.eq]
              by_cases hx : x = Fin.last (n + 1)
              · subst hx
                constructor
                · intro h
                  have hpi : H.Reachable p.castSucc i.castSucc := hadj_lp.symm.reachable.trans h
                  exact False.elim (hp_in (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ p, ConnectedComponent.sound ((hcast_reach p i).mp hpi)⟩))
                · rintro ⟨j, _, h⟩
                  exact False.elim ((Fin.castSucc_lt_last j).ne h)
              · constructor
                · intro h
                  refine ⟨x.castPred hx, ?_, Fin.castSucc_castPred x hx⟩
                  rw [← hcast_reach, Fin.castSucc_castPred]
                  exact h
                · rintro ⟨j, hj, rfl⟩
                  exact (hcast_reach j i).mpr hj
            rw [hS₁_eq, Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective _ h)]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjp : j ≠ p := fun h => hp_in (h ▸ hj)
            simp [hjp]

/-- Pure-boolean insertion into a descending (`· ≥ ·`) sorted list of natural numbers. -/
def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble y x then x :: y :: ys else y :: insertDesc x ys

/-- Canonical descending sort of a partition list. -/
def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private lemma insertDesc_perm (x : ℕ) : ∀ (L : List ℕ), (insertDesc x L).Perm (x :: L)
  | [] => List.Perm.refl _
  | y :: ys => by
      dsimp [insertDesc]
      cases Nat.ble y x
      · exact ((insertDesc_perm x ys).cons y).trans (List.Perm.swap x y ys)
      · exact List.Perm.refl _

private lemma sortDesc_perm : ∀ (L : List ℕ), (sortDesc L).Perm L
  | [] => List.Perm.refl _
  | x :: xs => (insertDesc_perm x (sortDesc xs)).trans ((sortDesc_perm xs).cons x)

private lemma sortDesc_coe_multiset (L : List ℕ) :
    ((sortDesc L : List ℕ) : Multiset ℕ) = (L : Multiset ℕ) :=
  Multiset.coe_eq_coe.mpr (sortDesc_perm L)

private lemma insertDesc_pairwise {x : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) → (insertDesc x L).Pairwise (· ≥ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
      rw [List.pairwise_cons] at h
      dsimp [insertDesc]
      cases hble : Nat.ble y x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hnot : ¬ y ≤ x := fun hyx => by
          rw [Nat.ble_eq.mpr hyx] at hble; cases hble
        refine ⟨fun z hz => ?_, insertDesc_pairwise h.2⟩
        have hz' : z ∈ x :: ys := (insertDesc_perm x ys).subset hz
        rcases List.mem_cons.mp hz' with (rfl | hzy)
        · omega
        · exact h.1 z hzy
      · simp only [↓reduceIte, List.pairwise_cons]
        have hyx : y ≤ x := Nat.ble_eq.mp hble
        refine ⟨fun z hz => ?_, h⟩
        rcases List.mem_cons.mp hz with (rfl | hzy)
        · exact hyx
        · exact le_trans (h.1 z hzy) hyx

private lemma sortDesc_pairwise : ∀ (L : List ℕ), (sortDesc L).Pairwise (· ≥ ·)
  | [] => List.Pairwise.nil
  | _ :: xs => insertDesc_pairwise (sortDesc_pairwise xs)

/-- Pure-boolean check that a list of natural numbers is sorted in descending order (`· ≥ ·`). -/
def isSortedDescBool : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => Nat.ble y x && isSortedDescBool (y :: rest)

private lemma pairwise_ge_of_isSortedDescBool :
    ∀ {L : List ℕ}, isSortedDescBool L = true → L.Pairwise (· ≥ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
      dsimp [isSortedDescBool] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hxy, hrest⟩
      have hyx : y ≤ x := Nat.ble_eq.mp hxy
      have hpw := pairwise_ge_of_isSortedDescBool hrest
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
      rcases List.mem_cons.mp hz with (rfl | hzr)
      · exact hyx
      · exact le_trans (hpw.1 z hzr) hyx

private lemma eq_of_perm_of_pairwise_ge :
    ∀ {L₁ L₂ : List ℕ}, L₁.Perm L₂ → L₁.Pairwise (· ≥ ·) → L₂.Pairwise (· ≥ ·) → L₁ = L₂
  | [], L₂, hp, _, _ => hp.nil_eq
  | a :: as, [], hp, _, _ => (hp.symm.nil_eq).symm
  | a :: as, b :: bs, hp, h₁, h₂ => by
      rw [List.pairwise_cons] at h₁ h₂
      have hab_mem : a ∈ b :: bs := hp.subset List.mem_cons_self
      have hba_mem : b ∈ a :: as := hp.symm.subset List.mem_cons_self
      have hba : a ≤ b := by
        rcases List.mem_cons.mp hab_mem with (rfl | h)
        · exact le_refl _
        · exact h₂.1 a h
      have hab : b ≤ a := by
        rcases List.mem_cons.mp hba_mem with (rfl | h)
        · exact le_refl _
        · exact h₁.1 b h
      have heq : a = b := le_antisymm hba hab
      subst heq
      congr 1
      exact eq_of_perm_of_pairwise_ge (hp.cons_inv) h₁.2 h₂.2

/-- Pure-boolean lexicographic comparison on `List ℕ`. -/
def cmpList : List ℕ → List ℕ → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      if Nat.ble (x + 1) y then .lt
      else if Nat.ble (y + 1) x then .gt
      else cmpList xs ys

private lemma cmpList_eq_iff :
    ∀ (L₁ L₂ : List ℕ), cmpList L₁ L₂ = .eq ↔ L₁ = L₂
  | [], [] => by simp [cmpList]
  | [], _ :: _ => by simp [cmpList]
  | _ :: _, [] => by simp [cmpList]
  | x :: xs, y :: ys => by
      dsimp [cmpList]
      cases hxy : Nat.ble (x + 1) y
      · cases hyx : Nat.ble (y + 1) x
        · simp only [Bool.false_eq_true, ↓reduceIte, cmpList_eq_iff xs ys, List.cons.injEq]
          have h1 : ¬ (x + 1 ≤ y) := fun h => by rw [Nat.ble_eq.mpr h] at hxy; cases hxy
          have h2 : ¬ (y + 1 ≤ x) := fun h => by rw [Nat.ble_eq.mpr h] at hyx; cases hyx
          have hxeq : x = y := by omega
          simp [hxeq]
        · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, List.cons.injEq, false_iff]
          have h2 : y + 1 ≤ x := Nat.ble_eq.mp hyx
          omega
      · simp only [↓reduceIte, reduceCtorEq, List.cons.injEq, false_iff]
        have h1 : x + 1 ≤ y := Nat.ble_eq.mp hxy
        omega

/-- Pure-boolean equality on `List ℕ` free of propositional `Decidable` proof terms. -/
def beqList : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && beqList xs ys
  | _, _ => false

private lemma beqList_eq_true_iff :
    ∀ (L₁ L₂ : List ℕ), beqList L₁ L₂ = true ↔ L₁ = L₂
  | [], [] => by simp [beqList]
  | [], _ :: _ => by simp [beqList]
  | _ :: _, [] => by simp [beqList]
  | x :: xs, y :: ys => by
      dsimp [beqList]
      rw [Bool.and_eq_true_iff, Nat.beq_eq, beqList_eq_true_iff xs ys, List.cons.injEq]

/-- Pure-boolean equality on `ℤ` free of propositional `Decidable` proof terms. -/
def beqInt : ℤ → ℤ → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

private lemma beqInt_eq_true_iff (x y : ℤ) : beqInt x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [beqInt, Nat.beq_eq]

/-- Pure-boolean structural merge of two lexicographically ordered partition tally lists
parameterized by `fuel : ℕ` so kernel WHNF reduction uses pure `Nat.rec` without `WellFounded.fix`. -/
def mergeTallyFuel : ℕ → List (List ℕ × ℤ) → List (List ℕ × ℤ) → List (List ℕ × ℤ)
  | 0, L₁, L₂ => L₁ ++ L₂
  | _ + 1, [], L₂ => L₂
  | _ + 1, L₁, [] => L₁
  | fuel + 1, (k₁, v₁) :: r₁, (k₂, v₂) :: r₂ =>
      match cmpList k₁ k₂ with
      | .lt => (k₁, v₁) :: mergeTallyFuel fuel r₁ ((k₂, v₂) :: r₂)
      | .gt => (k₂, v₂) :: mergeTallyFuel fuel ((k₁, v₁) :: r₁) r₂
      | .eq => (k₁, v₁ + v₂) :: mergeTallyFuel fuel r₁ r₂

/-- Semantic interpretation of a tally association list in `Multiset ℕ →₀ ℤ`. -/
noncomputable def tallyToFinsupp : List (List ℕ × ℤ) → (Multiset ℕ →₀ ℤ)
  | [] => 0
  | (k, v) :: rest => Finsupp.single (k : Multiset ℕ) v + tallyToFinsupp rest

private lemma tallyToFinsupp_append :
    ∀ (L₁ L₂ : List (List ℕ × ℤ)),
      tallyToFinsupp (L₁ ++ L₂) = tallyToFinsupp L₁ + tallyToFinsupp L₂
  | [], L₂ => by simp [tallyToFinsupp]
  | (k, v) :: r, L₂ => by
      dsimp [tallyToFinsupp]
      rw [tallyToFinsupp_append r L₂, add_assoc]

private lemma tallyToFinsupp_mergeTallyFuel :
    ∀ (fuel : ℕ) (L₁ L₂ : List (List ℕ × ℤ)),
      tallyToFinsupp (mergeTallyFuel fuel L₁ L₂) = tallyToFinsupp L₁ + tallyToFinsupp L₂
  | 0, L₁, L₂ => tallyToFinsupp_append L₁ L₂
  | _ + 1, [], L₂ => by simp [mergeTallyFuel, tallyToFinsupp]
  | _ + 1, (k₁, v₁) :: r₁, [] => by simp [mergeTallyFuel, tallyToFinsupp]
  | fuel + 1, (k₁, v₁) :: r₁, (k₂, v₂) :: r₂ => by
      dsimp [mergeTallyFuel]
      cases hcmp : cmpList k₁ k₂
      · dsimp [tallyToFinsupp]
        rw [tallyToFinsupp_mergeTallyFuel fuel r₁ ((k₂, v₂) :: r₂)]
        dsimp [tallyToFinsupp]
        simp only [add_assoc, add_left_comm]
      · have hk : k₁ = k₂ := (cmpList_eq_iff k₁ k₂).mp hcmp
        subst hk
        dsimp [tallyToFinsupp]
        rw [tallyToFinsupp_mergeTallyFuel fuel r₁ r₂, Finsupp.single_add]
        simp only [add_assoc, add_left_comm]
      · dsimp [tallyToFinsupp]
        rw [tallyToFinsupp_mergeTallyFuel fuel ((k₁, v₁) :: r₁) r₂]
        dsimp [tallyToFinsupp]
        simp only [add_assoc, add_left_comm]

/-- Divide-and-conquer depth-pruned partition tally evaluator (`kept ≤ maxT`) using pure structural
recursion throughout. -/
def evalTruncated :
    ∀ {n : ℕ}, ℕ → ℕ → ParentSpec n → List ℕ → List ℕ → List (List ℕ × ℤ)
  | 0, _, kept, .root, revW, done =>
      [(sortDesc (revW.headD 0 :: done), if Nat.beq (kept % 2) 0 then 1 else -1)]
  | n + 1, maxT, kept, .snoc spec p, revW, done =>
      match revW with
      | [] => []
      | wn :: rest =>
          let tblCut := evalTruncated maxT kept spec rest (wn :: done)
          if Nat.ble (kept + 1) maxT then
            mergeTallyFuel 64 tblCut
              (evalTruncated maxT (kept + 1) spec (addAtIdx (n - p.val) wn rest) done)
          else
            tblCut

/-- Canonical truncated layer tally for `parentTree spec` up to `|A| ≤ t`. -/
def tallyTruncated {n : ℕ} (t : ℕ) (spec : ParentSpec n) : List (List ℕ × ℤ) :=
  evalTruncated t 0 spec (List.replicate (n + 1) 1) []

/-- Pure-boolean structural equality check on canonical sorted tally tables. -/
def eqSortedTally : List (List ℕ × ℤ) → List (List ℕ × ℤ) → Bool
  | [], [] => true
  | (k₁, v₁) :: r₁, (k₂, v₂) :: r₂ => beqList k₁ k₂ && beqInt v₁ v₂ && eqSortedTally r₁ r₂
  | _, _ => false

private lemma eq_of_eqSortedTally :
    ∀ {tbl₁ tbl₂ : List (List ℕ × ℤ)}, eqSortedTally tbl₁ tbl₂ = true → tbl₁ = tbl₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (k₁, v₁) :: r₁, (k₂, v₂) :: r₂, h => by
      dsimp [eqSortedTally] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hkv, hr⟩
      rcases Bool.and_eq_true_iff.mp hkv with ⟨hk, hv⟩
      rw [(beqList_eq_true_iff _ _).mp hk, (beqInt_eq_true_iff _ _).mp hv,
          eq_of_eqSortedTally hr]

/-- Direct single-partition coefficient evaluator (`O(1)` stack depth `n + 1`) for separation
certificates. -/
def evalTargetCoeff :
    ∀ {n : ℕ}, ℕ → ℕ → List ℕ → ParentSpec n → List ℕ → List ℕ → ℤ
  | 0, _, kept, target, .root, revW, done =>
      if beqList (sortDesc (revW.headD 0 :: done)) target then
        if Nat.beq (kept % 2) 0 then 1 else -1
      else 0
  | n + 1, maxT, kept, target, .snoc spec p, revW, done =>
      match revW with
      | [] => 0
      | wn :: rest =>
          let cCut := evalTargetCoeff maxT kept target spec rest (wn :: done)
          if Nat.ble (kept + 1) maxT then
            cCut + evalTargetCoeff maxT (kept + 1) target spec (addAtIdx (n - p.val) wn rest) done
          else
            cCut

/-- Canonical single-partition coefficient of `truncatedChromaticPowerSum t (parentTree spec)` at a
descending partition `target`. -/
def targetCoeffTruncated {n : ℕ} (t : ℕ) (target : List ℕ) (spec : ParentSpec n) : ℤ :=
  evalTargetCoeff t 0 target spec (List.replicate (n + 1) 1) []

private lemma tallyToFinsupp_evalTruncated_apply_eq_evalTargetCoeff
    {target : List ℕ} (htarget : target.Pairwise (· ≥ ·)) :
    ∀ {n : ℕ} (maxT kept : ℕ) (spec : ParentSpec n) (revW done : List ℕ),
      tallyToFinsupp (evalTruncated maxT kept spec revW done) (target : Multiset ℕ) =
        evalTargetCoeff maxT kept target spec revW done
  | 0, _, kept, .root, revW, done => by
      simp only [evalTruncated, evalTargetCoeff, tallyToFinsupp, add_zero, Finsupp.single_apply]
      let s := sortDesc (revW.headD 0 :: done)
      have hs : s.Pairwise (· ≥ ·) := sortDesc_pairwise _
      change (if (s : Multiset ℕ) = (target : Multiset ℕ) then
          if Nat.beq (kept % 2) 0 then (1 : ℤ) else -1
        else 0) =
        if beqList s target then
          if Nat.beq (kept % 2) 0 then 1 else -1
        else 0
      cases hbeq : beqList s target
      · have hne : s ≠ target := fun h => by
          rw [(beqList_eq_true_iff s target).mpr h] at hbeq; cases hbeq
        have hne_m : (s : Multiset ℕ) ≠ (target : Multiset ℕ) := fun hm =>
          hne (eq_of_perm_of_pairwise_ge (Multiset.coe_eq_coe.mp hm) hs htarget)
        simp only [hne_m, ↓reduceIte, Bool.false_eq_true]
      · have heq : (s : Multiset ℕ) = (target : Multiset ℕ) :=
          congrArg _ ((beqList_eq_true_iff s target).mp hbeq)
        simp only [heq, ↓reduceIte]
  | n + 1, maxT, kept, .snoc spec p, revW, done => by
      cases revW with
      | nil => simp [evalTruncated, evalTargetCoeff, tallyToFinsupp]
      | cons wn rest =>
        simp only [evalTruncated, evalTargetCoeff]
        cases Nat.ble (kept + 1) maxT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact tallyToFinsupp_evalTruncated_apply_eq_evalTargetCoeff htarget
            maxT kept spec rest (wn :: done)
        · simp only [↓reduceIte, tallyToFinsupp_mergeTallyFuel]
          rw [Finsupp.add_apply]
          rw [tallyToFinsupp_evalTruncated_apply_eq_evalTargetCoeff htarget
                maxT kept spec rest (wn :: done),
              tallyToFinsupp_evalTruncated_apply_eq_evalTargetCoeff htarget
                maxT (kept + 1) spec (addAtIdx (n - p.val) wn rest) done]

private lemma neg_one_pow_eq_parity_ite (k : ℕ) :
    (-1 : ℤ) ^ k = if Nat.beq (k % 2) 0 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases h : k % 2 = 0
    · have hb0 : Nat.beq (k % 2) 0 = true := Nat.beq_eq.mpr h
      have h1 : (k + 1) % 2 ≠ 0 := by omega
      have hb1 : Nat.beq ((k + 1) % 2) 0 = false :=
        Bool.eq_false_iff.mpr (fun hh => h1 (Nat.beq_eq.mp hh))
      simp [hb0, hb1]
    · have hb0 : Nat.beq (k % 2) 0 = false :=
        Bool.eq_false_iff.mpr (fun hh => h (Nat.beq_eq.mp hh))
      have h1 : (k + 1) % 2 = 0 := by omega
      have hb1 : Nat.beq ((k + 1) % 2) 0 = true := Nat.beq_eq.mpr h1
      simp [hb0, hb1]

private lemma tallyToFinsupp_evalTruncated :
    ∀ {n : ℕ} (maxT kept : ℕ) (_ : kept ≤ maxT) (spec : ParentSpec n)
      (revW : List ℕ) (_ : revW.length = n + 1) (done : List ℕ),
      tallyToFinsupp (evalTruncated maxT kept spec revW done) =
        ∑ flags ∈ (Finset.univ : Finset (BoolVec n)).filter
            (fun fs => kept + keptEdges fs ≤ maxT),
          Finsupp.single
            ((done : Multiset ℕ) + (evalRevWeights spec revW flags : Multiset ℕ))
            ((-1 : ℤ) ^ (kept + keptEdges flags))
  | 0, maxT, kept, hle, .root, revW, _, done => by
      simp only [evalTruncated, tallyToFinsupp, add_zero]
      rw [sortDesc_coe_multiset, ← neg_one_pow_eq_parity_ite]
      have hfilt : (Finset.univ : Finset (BoolVec 0)).filter
          (fun fs => kept + keptEdges fs ≤ maxT) = {.nil} := by
        ext fs
        cases fs
        simp [keptEdges, hle]
      rw [hfilt, Finset.sum_singleton]
      simp only [keptEdges, add_zero, evalRevWeights]
      congr 1
      have hperm : (revW.headD 0 :: done).Perm (done ++ [revW.headD 0]) := by
        simpa using List.perm_append_comm (l₁ := [revW.headD 0]) (l₂ := done)
      exact (Multiset.coe_eq_coe.mpr hperm).trans (Multiset.coe_add done [revW.headD 0])
  | n + 1, maxT, kept, hle, .snoc spec p, revW, hrev, done => by
      cases revW with
      | nil => simp at hrev
      | cons wn rest =>
        have hrest_len : rest.length = n + 1 := by simpa using hrev
        have hadd_len : (addAtIdx (n - p.val) wn rest).length = n + 1 := by
          have hlen_add : ∀ (k val : ℕ) (L : List ℕ), (addAtIdx k val L).length = L.length := by
            intro k val L
            induction k generalizing L with
            | zero => cases L <;> simp [addAtIdx]
            | succ k ih => cases L <;> simp [addAtIdx, ih]
          rw [hlen_add, hrest_len]
        simp only [evalTruncated]
        let S_false := ((Finset.univ : Finset (BoolVec n)).filter
          (fun fs => kept + keptEdges fs ≤ maxT)).image (fun fs => BoolVec.snoc fs false)
        let S_true := ((Finset.univ : Finset (BoolVec n)).filter
          (fun fs => (kept + 1) + keptEdges fs ≤ maxT)).image (fun fs => BoolVec.snoc fs true)
        have hdisj : Disjoint S_false S_true := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
          cases (congrArg BoolVec.head heq)
        have hunion_filt :
            (Finset.univ : Finset (BoolVec (n + 1))).filter
              (fun fl => kept + keptEdges fl ≤ maxT) = S_false ∪ S_true := by
          ext fl
          cases fl with
          | snoc fs b =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              S_false, S_true, Finset.mem_image]
            cases b
            · constructor
              · intro h
                simp only [keptEdges, Bool.false_eq_true, ↓reduceIte, add_zero] at h
                exact Or.inl ⟨fs, h, rfl⟩
              · rintro (⟨fs', h, heq⟩ | ⟨fs', _, heq⟩)
                · have hfs : fs' = fs := congrArg BoolVec.tail heq
                  subst hfs
                  simpa [keptEdges] using h
                · cases (congrArg BoolVec.head heq)
            · constructor
              · intro h
                simp only [keptEdges, ↓reduceIte] at h
                exact Or.inr ⟨fs, by omega, rfl⟩
              · rintro (⟨fs', _, heq⟩ | ⟨fs', h, heq⟩)
                · cases (congrArg BoolVec.head heq)
                · have hfs : fs' = fs := congrArg BoolVec.tail heq
                  subst hfs
                  simp only [keptEdges, ↓reduceIte]
                  omega
        have hsum_false :
            (∑ fl ∈ S_false,
              Finsupp.single
                ((done : Multiset ℕ) + (evalRevWeights (.snoc spec p) (wn :: rest) fl : Multiset ℕ))
                ((-1 : ℤ) ^ (kept + keptEdges fl))) =
            ∑ fs ∈ (Finset.univ : Finset (BoolVec n)).filter
                (fun fs => kept + keptEdges fs ≤ maxT),
              Finsupp.single
                (((wn :: done : List ℕ) : Multiset ℕ) + (evalRevWeights spec rest fs : Multiset ℕ))
                ((-1 : ℤ) ^ (kept + keptEdges fs)) := by
          rw [Finset.sum_image (fun (a : BoolVec n) _ (b : BoolVec n) _
            (h : BoolVec.snoc a false = BoolVec.snoc b false) => congrArg BoolVec.tail h)]
          refine Finset.sum_congr rfl fun fs _ => ?_
          simp only [evalRevWeights, keptEdges, Bool.false_eq_true, ↓reduceIte, add_zero]
          congr 1
          calc ((done : List ℕ) : Multiset ℕ) + (wn :: evalRevWeights spec rest fs : List ℕ)
              = ((done ++ wn :: evalRevWeights spec rest fs : List ℕ) : Multiset ℕ) :=
                  (Multiset.coe_add _ _).symm
            _ = (((wn :: done) ++ evalRevWeights spec rest fs : List ℕ) : Multiset ℕ) :=
                  Multiset.coe_eq_coe.mpr List.perm_middle
            _ = ((wn :: done : List ℕ) : Multiset ℕ) + (evalRevWeights spec rest fs : List ℕ) :=
                  Multiset.coe_add _ _
        have hsum_true :
            (∑ fl ∈ S_true,
              Finsupp.single
                ((done : Multiset ℕ) + (evalRevWeights (.snoc spec p) (wn :: rest) fl : Multiset ℕ))
                ((-1 : ℤ) ^ (kept + keptEdges fl))) =
            ∑ fs ∈ (Finset.univ : Finset (BoolVec n)).filter
                (fun fs => (kept + 1) + keptEdges fs ≤ maxT),
              Finsupp.single
                ((done : Multiset ℕ) +
                  (evalRevWeights spec (addAtIdx (n - p.val) wn rest) fs : Multiset ℕ))
                ((-1 : ℤ) ^ ((kept + 1) + keptEdges fs)) := by
          rw [Finset.sum_image (fun (a : BoolVec n) _ (b : BoolVec n) _
            (h : BoolVec.snoc a true = BoolVec.snoc b true) => congrArg BoolVec.tail h)]
          refine Finset.sum_congr rfl fun fs _ => ?_
          simp only [evalRevWeights, ↓reduceIte]
          congr 2
          simp only [keptEdges, ↓reduceIte]
          omega
        cases hble : Nat.ble (kept + 1) maxT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot_le : ¬ (kept + 1 ≤ maxT) := fun h => by
            rw [Nat.ble_eq.mpr h] at hble; cases hble
          have hS_true_empty : S_true = ∅ := by
            ext x
            simp only [S_true, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            rintro ⟨fs, h1, _⟩
            omega
          rw [tallyToFinsupp_evalTruncated maxT kept hle spec rest hrest_len (wn :: done),
              hunion_filt, hS_true_empty, Finset.union_empty, hsum_false]
        · simp only [↓reduceIte, tallyToFinsupp_mergeTallyFuel]
          have hle1 : kept + 1 ≤ maxT := Nat.ble_eq.mp hble
          rw [tallyToFinsupp_evalTruncated maxT kept hle spec rest hrest_len (wn :: done),
              tallyToFinsupp_evalTruncated maxT (kept + 1) hle1 spec _ hadd_len done,
              hunion_filt, Finset.sum_union hdisj, hsum_false, hsum_true]

/-- **Exact Soundness of `tallyTruncated`**:
for every `n`, `t`, and `spec : ParentSpec n`, `tallyToFinsupp (tallyTruncated t spec)` equals
`truncatedChromaticPowerSum t (parentTree spec)`. -/
theorem tallyToFinsupp_tallyTruncated_eq {n : ℕ} (t : ℕ) (spec : ParentSpec n) :
    tallyToFinsupp (tallyTruncated t spec) =
      truncatedChromaticPowerSum t (parentTree spec) := by
  classical
  unfold tallyTruncated
  rw [tallyToFinsupp_evalTruncated t 0 (Nat.zero_le t) spec _ (List.length_replicate) []]
  unfold truncatedChromaticPowerSum
  have hrep : List.replicate (n + 1) 1 =
      List.ofFn (fun j : Fin (n + 1) => (fun _ : Fin (n + 1) => (1 : ℕ)) (Fin.rev j)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_replicate, List.getElem_ofFn]
  refine Finset.sum_bij (fun flags _ => flagsEdgeFinset spec flags) ?_ ?_ ?_ ?_
  · intro flags hf
    have hle : keptEdges flags ≤ t := by simpa using (Finset.mem_filter.mp hf).2
    rcases flagsEdgeFinset_subset_and_card spec flags with ⟨hsub, hcard⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard ▸ hle⟩
    intro e he
    simp only [SimpleGraph.mem_edgeFinset]
    exact hsub e he
  · intro f₁ _ f₂ _ heq
    exact (flagsEdgeFinset_bijective spec).1 f₁ f₂ heq
  · intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hApow, hAle⟩
    have hA_sub : ∀ e ∈ A, e ∈ (parentTree spec).edgeSet := by
      intro e he
      have heF := Finset.mem_powerset.mp hApow he
      simpa only [SimpleGraph.mem_edgeFinset] using heF
    rcases (flagsEdgeFinset_bijective spec).2 A hA_sub with ⟨f, rfl⟩
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩, rfl⟩
    have hc := (flagsEdgeFinset_subset_and_card spec f).2
    omega
  · intro flags _
    simp only [zero_add, Multiset.coe_nil]
    rw [hrep, evalRevWeights_coe_eq_weightedComponentSizes spec (fun _ => 1) flags,
        weightedComponentSizes_ones, (flagsEdgeFinset_subset_and_card spec flags).2]

/-- Pure-kernel bridge certificate: two `ParentSpec n` trees have equal `truncatedChromaticPowerSum t`
whenever `eqSortedTally (tallyTruncated t spec₁) (tallyTruncated t spec₂) = true`. -/
theorem truncatedChromaticPowerSum_parentTree_eq_of_eqSortedTally {n : ℕ} (t : ℕ)
    (spec₁ spec₂ : ParentSpec n)
    (hsame : eqSortedTally (tallyTruncated t spec₁) (tallyTruncated t spec₂) = true) :
    truncatedChromaticPowerSum t (parentTree spec₁) =
      truncatedChromaticPowerSum t (parentTree spec₂) := by
  rw [← tallyToFinsupp_tallyTruncated_eq t spec₁,
      ← tallyToFinsupp_tallyTruncated_eq t spec₂,
      eq_of_eqSortedTally hsame]

/-- Pure-kernel bridge certificate for separation at a descending partition `target` via
`targetCoeffTruncated`. -/
theorem truncatedChromaticPowerSum_parentTree_ne_of_targetCoeff {n : ℕ} (t : ℕ)
    (spec₁ spec₂ : ParentSpec n) (target : List ℕ)
    (hsort : isSortedDescBool target = true)
    (hdiff : beqInt (targetCoeffTruncated t target spec₁)
      (targetCoeffTruncated t target spec₂) = false) :
    truncatedChromaticPowerSum t (parentTree spec₁) ≠
      truncatedChromaticPowerSum t (parentTree spec₂) := by
  intro heq
  have hval := congrArg (fun X => X (target : Multiset ℕ)) heq
  rw [← tallyToFinsupp_tallyTruncated_eq t spec₁,
      ← tallyToFinsupp_tallyTruncated_eq t spec₂] at hval
  unfold tallyTruncated at hval
  rw [tallyToFinsupp_evalTruncated_apply_eq_evalTargetCoeff
        (pairwise_ge_of_isSortedDescBool hsort),
      tallyToFinsupp_evalTruncated_apply_eq_evalTargetCoeff
        (pairwise_ge_of_isSortedDescBool hsort)] at hval
  change targetCoeffTruncated t target spec₁ = targetCoeffTruncated t target spec₂ at hval
  rw [(beqInt_eq_true_iff _ _).mpr hval] at hdiff
  cases hdiff

/-- First 10-vertex witness tree (`parents = [0, 0, 0, 1, 2, 2, 3, 4, 8]`) for `τ(10) ≥ 6`. -/
def tenVertexWitnessAlpha : ParentSpec 9 :=
  ParentSpec.root
    |>.snoc (0 : Fin 1) |>.snoc (0 : Fin 2) |>.snoc (0 : Fin 3)
    |>.snoc (1 : Fin 4) |>.snoc (2 : Fin 5) |>.snoc (2 : Fin 6)
    |>.snoc (3 : Fin 7) |>.snoc (4 : Fin 8) |>.snoc (8 : Fin 9)

/-- Second 10-vertex witness tree (`parents = [0, 0, 0, 1, 1, 2, 4, 6, 7]`) for `τ(10) ≥ 6`. -/
def tenVertexWitnessBeta : ParentSpec 9 :=
  ParentSpec.root
    |>.snoc (0 : Fin 1) |>.snoc (0 : Fin 2) |>.snoc (0 : Fin 3)
    |>.snoc (1 : Fin 4) |>.snoc (1 : Fin 5) |>.snoc (2 : Fin 6)
    |>.snoc (4 : Fin 7) |>.snoc (6 : Fin 8) |>.snoc (7 : Fin 9)

/-- First 11-vertex witness tree (`parents = [0, 0, 0, 0, 1, 2, 2, 5, 5, 8]`) for `τ(11) ≥ 6`. -/
def elevenVertexWitnessAlpha : ParentSpec 10 :=
  ParentSpec.root
    |>.snoc (0 : Fin 1) |>.snoc (0 : Fin 2) |>.snoc (0 : Fin 3)
    |>.snoc (0 : Fin 4) |>.snoc (1 : Fin 5) |>.snoc (2 : Fin 6)
    |>.snoc (2 : Fin 7) |>.snoc (5 : Fin 8) |>.snoc (5 : Fin 9) |>.snoc (8 : Fin 10)

/-- Second 11-vertex witness tree (`parents = [0, 0, 0, 1, 2, 2, 2, 4, 4, 5]`) for `τ(11) ≥ 6`. -/
def elevenVertexWitnessBeta : ParentSpec 10 :=
  ParentSpec.root
    |>.snoc (0 : Fin 1) |>.snoc (0 : Fin 2) |>.snoc (0 : Fin 3)
    |>.snoc (1 : Fin 4) |>.snoc (2 : Fin 5) |>.snoc (2 : Fin 6)
    |>.snoc (2 : Fin 7) |>.snoc (4 : Fin 8) |>.snoc (4 : Fin 9) |>.snoc (5 : Fin 10)

/-- First 13-vertex witness tree (`parents = [0, 0, 0, 1, 2, 2, 3, 4, 4, 5, 8, 11]`) for `τ(13) ≥ 7`. -/
def thirteenVertexWitnessAlpha : ParentSpec 12 :=
  ParentSpec.root
    |>.snoc (0 : Fin 1) |>.snoc (0 : Fin 2) |>.snoc (0 : Fin 3)
    |>.snoc (1 : Fin 4) |>.snoc (2 : Fin 5) |>.snoc (2 : Fin 6)
    |>.snoc (3 : Fin 7) |>.snoc (4 : Fin 8) |>.snoc (4 : Fin 9)
    |>.snoc (5 : Fin 10) |>.snoc (8 : Fin 11) |>.snoc (11 : Fin 12)

/-- Second 13-vertex witness tree (`parents = [0, 1, 2, 3, 3, 4, 4, 5, 6, 9, 9, 10]`) for `τ(13) ≥ 7`. -/
def thirteenVertexWitnessBeta : ParentSpec 12 :=
  ParentSpec.root
    |>.snoc (0 : Fin 1) |>.snoc (1 : Fin 2) |>.snoc (2 : Fin 3)
    |>.snoc (3 : Fin 4) |>.snoc (3 : Fin 5) |>.snoc (4 : Fin 6)
    |>.snoc (4 : Fin 7) |>.snoc (5 : Fin 8) |>.snoc (6 : Fin 9)
    |>.snoc (9 : Fin 10) |>.snoc (9 : Fin 11) |>.snoc (10 : Fin 12)

/-- **Strict Threshold Improvement at `k = 10` (`τ(10) ≥ 6 > ⌊10 / 2⌋ = 5`)**:
there exist two non-isomorphic trees on `10` vertices matching across **all** spanning-forest
edge layers `0 ≤ |A| ≤ 5` (`10 / 2 = 5`) and separating first at `|A| = 6`, strictly improving
Awan's general bound `τ(10) ≥ 5` (`arXiv:2609.13464v2`, Theorem 3). -/
theorem exists_nonisomorphic_ten_trees_matching_half_order_layers :
    ∃ T₁ T₂ : SimpleGraph (Fin 10),
      T₁.IsTree ∧ T₂.IsTree ∧ ¬ Nonempty (T₁ ≃g T₂) ∧
      truncatedChromaticPowerSum 5 T₁ = truncatedChromaticPowerSum 5 T₂ ∧
      truncatedChromaticPowerSum 6 T₁ ≠ truncatedChromaticPowerSum 6 T₂ := by
  refine ⟨parentTree tenVertexWitnessAlpha, parentTree tenVertexWitnessBeta,
    isTree_parentTree _, isTree_parentTree _, ?_, ?_, ?_⟩
  · rintro ⟨φ⟩
    have hinv := iteratedNeighborSquareSum_congr φ
    have hne : iteratedNeighborSquareSum (parentTree tenVertexWitnessAlpha) ≠
        iteratedNeighborSquareSum (parentTree tenVertexWitnessBeta) := by decide
    exact hne hinv
  · exact truncatedChromaticPowerSum_parentTree_eq_of_eqSortedTally 5 _ _ rfl
  · exact truncatedChromaticPowerSum_parentTree_ne_of_targetCoeff 6 _ _
      [3, 3, 2, 2] rfl rfl

/-- **Strict Threshold Improvement at `k = 11` (`τ(11) ≥ 6 > ⌊11 / 2⌋ = 5`)**:
there exist two non-isomorphic trees on `11` vertices matching across **all** spanning-forest
edge layers `0 ≤ |A| ≤ 5` (`11 / 2 = 5`) and separating first at `|A| = 6`, strictly improving
Awan's general bound `τ(11) ≥ 5` (`arXiv:2609.13464v2`, Theorem 3). -/
theorem exists_nonisomorphic_eleven_trees_matching_half_order_layers :
    ∃ T₁ T₂ : SimpleGraph (Fin 11),
      T₁.IsTree ∧ T₂.IsTree ∧ ¬ Nonempty (T₁ ≃g T₂) ∧
      truncatedChromaticPowerSum 5 T₁ = truncatedChromaticPowerSum 5 T₂ ∧
      truncatedChromaticPowerSum 6 T₁ ≠ truncatedChromaticPowerSum 6 T₂ := by
  refine ⟨parentTree elevenVertexWitnessAlpha, parentTree elevenVertexWitnessBeta,
    isTree_parentTree _, isTree_parentTree _, ?_, ?_, ?_⟩
  · rintro ⟨φ⟩
    have hinv := iteratedNeighborSquareSum_congr φ
    have hne : iteratedNeighborSquareSum (parentTree elevenVertexWitnessAlpha) ≠
        iteratedNeighborSquareSum (parentTree elevenVertexWitnessBeta) := by decide
    exact hne hinv
  · exact truncatedChromaticPowerSum_parentTree_eq_of_eqSortedTally 5 _ _ rfl
  · exact truncatedChromaticPowerSum_parentTree_ne_of_targetCoeff 6 _ _
      [3, 3, 3, 1, 1] rfl rfl

/-- **Strict Threshold Improvement at `k = 13` (`τ(13) ≥ 7 > ⌊13 / 2⌋ = 6`)**:
there exist two non-isomorphic trees on `13` vertices matching across **all** spanning-forest
edge layers `0 ≤ |A| ≤ 6` (`13 / 2 = 6`) and separating first at `|A| = 7`, strictly improving
Awan's general bound `τ(13) ≥ 6` (`arXiv:2609.13464v2`, Theorem 3). -/
theorem exists_nonisomorphic_thirteen_trees_matching_half_order_layers :
    ∃ T₁ T₂ : SimpleGraph (Fin 13),
      T₁.IsTree ∧ T₂.IsTree ∧ ¬ Nonempty (T₁ ≃g T₂) ∧
      truncatedChromaticPowerSum 6 T₁ = truncatedChromaticPowerSum 6 T₂ ∧
      truncatedChromaticPowerSum 7 T₁ ≠ truncatedChromaticPowerSum 7 T₂ := by
  refine ⟨parentTree thirteenVertexWitnessAlpha, parentTree thirteenVertexWitnessBeta,
    isTree_parentTree _, isTree_parentTree _, ?_, ?_, ?_⟩
  · rintro ⟨φ⟩
    have hinv := iteratedNeighborSquareSum_congr φ
    have hne : iteratedNeighborSquareSum (parentTree thirteenVertexWitnessAlpha) ≠
        iteratedNeighborSquareSum (parentTree thirteenVertexWitnessBeta) := by decide
    exact hne hinv
  · exact truncatedChromaticPowerSum_parentTree_eq_of_eqSortedTally 6 _ _ rfl
  · exact truncatedChromaticPowerSum_parentTree_ne_of_targetCoeff 7 _ _
      [3, 3, 3, 2, 1, 1] rfl rfl

end KernelTallyAndSporadicJumps

section GeneralHalfOrderLowerBound

/-- Transporting a `SimpleGraph` across a type equivalence `e : U ≃ V`. -/
def transportGraph {U V : Type*} (e : U ≃ V) (G : SimpleGraph U) : SimpleGraph V :=
  G.comap e.symm

/-- Canonical graph isomorphism `G ≃g transportGraph e G`. -/
def transportGraphIso {U V : Type*} (e : U ≃ V) (G : SimpleGraph U) :
    G ≃g transportGraph e G where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ G.Adj x y
    simp

lemma isTree_transportGraph {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) {G : SimpleGraph U} (hG : G.IsTree) :
    (transportGraph e G).IsTree :=
  (isTree_of_chromaticPowerSum_eq_isTree hG
    (chromaticPowerSum_congr (transportGraphIso e G)).symm).1

/-- Every pair of trees on the same finite vertex type `V` (`2 ≤ Fintype.card V`) has identical
`1`-edge-truncated chromatic symmetric function (layers `|A| ≤ 1`). -/
lemma truncatedChromaticPowerSum_one_eq_of_isTree {V : Type*} [Fintype V]
    {T₁ T₂ : SimpleGraph V} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hn : 2 ≤ Fintype.card V) :
    truncatedChromaticPowerSum 1 T₁ = truncatedChromaticPowerSum 1 T₂ := by
  classical
  rw [truncatedChromaticPowerSum_eq_iff_forestLayers_eq hT₁.isAcyclic hT₂.isAcyclic 1]
  intro μ hμ
  have hval : ∀ {T : SimpleGraph V}, T.IsTree →
      forestPartitionCount T μ =
        if μ = Multiset.replicate (Fintype.card V) 1 then 1
        else if μ = edgeProbePartition (Fintype.card V) then Fintype.card V - 1
        else 0 := by
    intro T hT
    have hTe : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    by_cases hrep : μ = Multiset.replicate (Fintype.card V) 1
    · subst hrep
      simp only [↓reduceIte]
      unfold forestPartitionCount
      have hfilt : {A ∈ T.edgeFinset.powerset |
          componentSizePartition A = Multiset.replicate (Fintype.card V) 1} = {∅} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => (componentSizePartition_eq_replicate_one_iff
                (fun e he => SimpleGraph.mem_edgeFinset.mp (h1 he))).mp h2,
               fun h => h ▸ ⟨Finset.empty_subset _, componentSizePartition_empty⟩⟩
      rw [hfilt, Finset.card_singleton]
    · simp only [hrep, ↓reduceIte]
      by_cases hedge : μ = edgeProbePartition (Fintype.card V)
      · subst hedge
        simp only [↓reduceIte]
        unfold forestPartitionCount
        have hfilt : {A ∈ T.edgeFinset.powerset |
            componentSizePartition A = edgeProbePartition (Fintype.card V)} =
            T.edgeFinset.powersetCard 1 := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (componentSizePartition_eq_edgeProbePartition_iff
                  (fun e he => SimpleGraph.mem_edgeFinset.mp (h1 he)) hn).mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨h1, (componentSizePartition_eq_edgeProbePartition_iff
                  (fun e he => SimpleGraph.mem_edgeFinset.mp (h1 he)) hn).mpr h2⟩⟩
        rw [hfilt, Finset.card_powersetCard, Nat.choose_one_right]
        omega
      · simp only [hedge, ↓reduceIte]
        unfold forestPartitionCount
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro A hAf
        rcases Finset.mem_filter.mp hAf with ⟨hApow, hApart⟩
        have heul := acyclic_edge_card_add_part_card hT.isAcyclic
          (fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hApow he))
        rw [hApart] at heul
        have hle1 : A.card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with (h0 | h1)
        · have hAempty : A = ∅ := Finset.card_eq_zero.mp h0
          subst hAempty
          exact hrep (hApart.symm.trans componentSizePartition_empty)
        · have hprobe := (componentSizePartition_eq_edgeProbePartition_iff
            (fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hApow he)) hn).mpr h1
          exact hedge (hApart.symm.trans hprobe)
  rw [hval hT₁, hval hT₂]

/-- The `(L + 1)`-vertex pointed path tree: path `0 - 1 - ⋯ - (L - 1)` of `L` vertices together
with pendant leaf `L` attached to path vertex `p : Fin L`. -/
def pointedPathTree (L : ℕ) (p : Fin L) : SimpleGraph (Fin (L + 1)) where
  Adj u v :=
    (u.val < L ∧ v.val < L ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
    (u.val = L ∧ v.val = p.val) ∨
    (v.val = L ∧ u.val = p.val)
  symm := ⟨fun _ _ h => by
    rcases h with (⟨h1, h2, h3⟩ | h2 | h3)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)⟩
  loopless := ⟨fun u h => by
    have := p.isLt
    rcases h with (⟨_, _, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩

private def pointedSpineEdge (L : ℕ) (i : Fin (L - 1)) : Sym2 (Fin (L + 1)) :=
  s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)

private lemma pointedSpineEdge_injective (L : ℕ) :
    Function.Injective (pointedSpineEdge L) := by
  intro i j hij
  dsimp [pointedSpineEdge] at hij
  rcases Sym2.eq_iff.mp hij with (⟨h1, _⟩ | ⟨h1, h2⟩)
  · exact Fin.ext (by simpa using congrArg Fin.val h1)
  · have hi : i.val = j.val + 1 := by simpa using congrArg Fin.val h1
    have hj : i.val + 1 = j.val := by simpa using congrArg Fin.val h2
    omega

theorem isTree_pointedPathTree (L : ℕ) (p : Fin L) : (pointedPathTree L p).IsTree := by
  classical
  have hL_pos : 1 ≤ L := by have := p.isLt; omega
  let T := pointedPathTree L p
  have hreach0 : ∀ k : ℕ, (hk : k < L) → T.Reachable 0 ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl 0
    | succ k ih =>
      intro hk
      have hadj : T.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ :=
        Or.inl ⟨by dsimp; omega, by dsimp; exact hk, Or.inl rfl⟩
      exact (ih (by omega)).trans hadj.reachable
  have hto0 : ∀ u : Fin (L + 1), T.Reachable 0 u := by
    intro u
    by_cases hu : u.val < L
    · have hueq : (⟨u.val, by omega⟩ : Fin (L + 1)) = u := Fin.ext rfl
      rw [← hueq]
      exact hreach0 u.val hu
    · have huL : u.val = L := by have := u.isLt; omega
      have hadj : T.Adj p.castSucc u :=
        Or.inr (Or.inr ⟨huL, rfl⟩)
      exact (hreach0 p.val p.isLt).trans hadj.reachable
  have hconn : T.Connected := ⟨fun u v => (hto0 u).symm.trans (hto0 v)⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let spineSet : Finset (Sym2 (Fin (L + 1))) :=
    (Finset.univ : Finset (Fin (L - 1))).image (pointedSpineEdge L)
  let eLeaf : Sym2 (Fin (L + 1)) := s(⟨L, Nat.lt_succ_self L⟩, p.castSucc)
  have heLeaf_not : eLeaf ∉ spineSet := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, heq⟩
    dsimp [pointedSpineEdge, eLeaf] at heq
    have hi_lt : i.val < L - 1 := i.isLt
    rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨_, h2⟩)
    · have h1v : i.val = L := by simpa using congrArg Fin.val h1
      omega
    · have h2v : i.val + 1 = L := by simpa using congrArg Fin.val h2
      omega
  have hedge : T.edgeFinset = insert eLeaf spineSet := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, spineSet, Finset.mem_image,
      Finset.mem_univ, true_and]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨huL, hvL, huv | hvu⟩ | ⟨huL, hvp⟩ | ⟨hvL, hup⟩)
        · right
          refine ⟨⟨u.val, by omega⟩, ?_⟩
          exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext huv⟩)
        · right
          refine ⟨⟨v.val, by omega⟩, ?_⟩
          exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext hvu⟩)
        · left
          exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext huL, Fin.ext hvp⟩)
        · left
          exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hup, Fin.ext hvL⟩)
      · rintro (heq | ⟨i, heq⟩)
        · dsimp [eLeaf] at heq
          rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · dsimp [pointedSpineEdge] at heq
          rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩
          · exact Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr rfl⟩
  have hcard_e : Nat.card T.edgeSet = T.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
  rw [hcard_e, hedge, Finset.card_insert_of_notMem heLeaf_not,
      Finset.card_image_of_injective _ (pointedSpineEdge_injective L),
      Finset.card_univ, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

private def mapIsoWalk {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (Φ : G ≃g H) : ∀ {u v : U}, G.Walk u v → H.Walk (Φ u) (Φ v)
  | _, _, .nil => .nil
  | _, _, .cons hadj p => .cons (Φ.map_adj_iff.mpr hadj) (mapIsoWalk Φ p)

private lemma mapIsoWalk_length {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (Φ : G ≃g H) : ∀ {u v : U} (p : G.Walk u v), (mapIsoWalk Φ p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ p => congrArg (· + 1) (mapIsoWalk_length Φ p)

private lemma pointedPathTree_degree {L : ℕ} {p : Fin L}
    (hp_lo : 1 ≤ p.val) (hp_hi : p.val + 1 < L) (u : Fin (L + 1)) :
    by
      classical
      exact (pointedPathTree L p).degree u =
        if u.val = 0 ∨ u.val = L - 1 ∨ u.val = L then 1
        else if u.val = p.val then 3
        else 2 := by
  classical
  let T := pointedPathTree L p
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hL3 : 3 ≤ L := by omega
  by_cases hu0 : u.val = 0
  · have hcond : u.val = 0 ∨ u.val = L - 1 ∨ u.val = L := Or.inl hu0
    simp only [hcond, ↓reduceIte]
    have hnb : T.neighborFinset u = {⟨1, by omega⟩} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      unfold T pointedPathTree
      dsimp
      have hv_lt : v.val < L + 1 := v.isLt
      exact ⟨fun h => Fin.ext (by dsimp; omega), fun h => by subst h; dsimp; omega⟩
    rw [hnb, Finset.card_singleton]
  · by_cases huLm1 : u.val = L - 1
    · have hcond : u.val = 0 ∨ u.val = L - 1 ∨ u.val = L := Or.inr (Or.inl huLm1)
      simp only [hcond, ↓reduceIte]
      have hnb : T.neighborFinset u = {⟨L - 2, by omega⟩} := by
        ext v
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        unfold T pointedPathTree
        dsimp
        have hv_lt : v.val < L + 1 := v.isLt
        exact ⟨fun h => Fin.ext (by dsimp; omega), fun h => by subst h; dsimp; omega⟩
      rw [hnb, Finset.card_singleton]
    · by_cases huL : u.val = L
      · have hcond : u.val = 0 ∨ u.val = L - 1 ∨ u.val = L := Or.inr (Or.inr huL)
        simp only [hcond, ↓reduceIte]
        have hnb : T.neighborFinset u = {p.castSucc} := by
          ext v
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          unfold T pointedPathTree
          dsimp
          have hv_lt : v.val < L + 1 := v.isLt
          exact ⟨fun h => Fin.ext (by change v.val = p.val; omega),
                 fun h => by subst h; change _ ∨ (_ ∧ p.val = p.val) ∨ _; omega⟩
        rw [hnb, Finset.card_singleton]
      · have hnot1 : ¬ (u.val = 0 ∨ u.val = L - 1 ∨ u.val = L) := by omega
        have hu_ltL : u.val < L := by have := u.isLt; omega
        simp only [hnot1, ↓reduceIte]
        let vPrev : Fin (L + 1) := ⟨u.val - 1, by omega⟩
        let vNext : Fin (L + 1) := ⟨u.val + 1, by omega⟩
        let vTip : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
        have hpn : vPrev ≠ vNext := fun h => by
          have := congrArg Fin.val h; dsimp [vPrev, vNext] at this; omega
        by_cases hup : u.val = p.val
        · simp only [hup, ↓reduceIte]
          have hpt : vPrev ≠ vTip := fun h => by
            have := congrArg Fin.val h; dsimp [vPrev, vTip] at this; omega
          have hnt : vNext ≠ vTip := fun h => by
            have := congrArg Fin.val h; dsimp [vNext, vTip] at this; omega
          have hnb : T.neighborFinset u = {vPrev, vNext, vTip} := by
            ext v
            rw [SimpleGraph.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            unfold T pointedPathTree
            dsimp
            have hv_lt : v.val < L + 1 := v.isLt
            constructor
            · intro h
              by_cases hv1 : v.val = u.val - 1
              · left; exact Fin.ext hv1
              · by_cases hv2 : v.val = u.val + 1
                · right; left; exact Fin.ext hv2
                · right; right; exact Fin.ext (by dsimp [vTip]; omega)
            · rintro (rfl | rfl | rfl) <;> dsimp [vPrev, vNext, vTip] <;> omega
          rw [hnb, Finset.card_insert_of_notMem (by simp [hpn, hpt]),
              Finset.card_pair hnt]
        · simp only [hup, ↓reduceIte]
          have hnb : T.neighborFinset u = {vPrev, vNext} := by
            ext v
            rw [SimpleGraph.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            unfold T pointedPathTree
            dsimp
            have hv_lt : v.val < L + 1 := v.isLt
            constructor
            · intro h
              by_cases hv1 : v.val = u.val - 1
              · left; exact Fin.ext hv1
              · right; exact Fin.ext (by dsimp [vNext]; omega)
            · rintro (rfl | rfl) <;> dsimp [vPrev, vNext] <;> omega
          rw [hnb, Finset.card_pair hpn]

private lemma pointedPathTree_not_iso {L a : ℕ} (ha : 2 ≤ a) (h2a : 2 * a ≤ L - 1) :
    ¬ Nonempty (pointedPathTree L ⟨a - 1, by omega⟩ ≃g pointedPathTree L ⟨a, by omega⟩) := by
  classical
  rintro ⟨Φ⟩
  set p₁ : Fin L := ⟨a - 1, by omega⟩
  set p₂ : Fin L := ⟨a, by omega⟩
  let T₁ := pointedPathTree L p₁
  let T₂ := pointedPathTree L p₂
  have hdeg_iso : ∀ x : Fin (L + 1), T₂.degree (Φ x) = T₁.degree x := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : (T₁.neighborFinset x).image Φ = T₂.neighborFinset (Φ x) := by
      ext y
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
      refine ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ Φ.map_adj_iff.mpr hz,
              fun hy => ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩⟩
      have hy' : T₂.Adj (Φ x) (Φ (Φ.symm y)) := by simpa using hy
      exact Φ.map_adj_iff.mp hy'
    rw [← himg, Finset.card_image_of_injective _ Φ.injective]
  have hp₁_lo : 1 ≤ p₁.val := by dsimp [p₁]; omega
  have hp₁_hi : p₁.val + 1 < L := by dsimp [p₁]; omega
  have hp₂_lo : 1 ≤ p₂.val := by dsimp [p₂]; omega
  have hp₂_hi : p₂.val + 1 < L := by dsimp [p₂]; omega
  have hΦ_center : Φ p₁.castSucc = p₂.castSucc := by
    have hd1 : T₁.degree p₁.castSucc = 3 := by
      rw [pointedPathTree_degree hp₁_lo hp₁_hi]
      have hcs : (p₁.castSucc).val = p₁.val := rfl
      have h1 : ¬ (p₁.val = 0 ∨ p₁.val = L - 1 ∨ p₁.val = L) := by dsimp [p₁]; omega
      simp only [hcs, h1, ↓reduceIte]
    have hd2 : T₂.degree (Φ p₁.castSucc) = 3 := (hdeg_iso p₁.castSucc).trans hd1
    rw [pointedPathTree_degree hp₂_lo hp₂_hi] at hd2
    split_ifs at hd2 with hleaf hcenter
    · omega
    · exact Fin.ext hcenter
    · omega
  have hwalk_left : ∀ {u v : Fin (L + 1)} (q : T₂.Walk u v),
      v = p₂.castSucc → u.val ≤ a → a - u.val ≤ q.length := by
    intro u v q
    induction q with
    | nil =>
      intro hv _
      subst hv
      have : (p₂.castSucc).val = a := rfl
      omega
    | @cons u z v hadj q' ih =>
      intro hv hu
      by_cases hua : u.val = a
      · omega
      · have hz_le : z.val ≤ u.val + 1 ∧ z.val ≤ a := by
          unfold T₂ pointedPathTree at hadj
          have hp2v : p₂.val = a := rfl
          dsimp at hadj
          rw [hp2v] at hadj
          omega
        have hih := ih hv hz_le.2
        rw [Walk.length_cons]
        omega
  have hwalk_right : ∀ {u v : Fin (L + 1)} (q : T₂.Walk u v),
      v = p₂.castSucc → a ≤ u.val → u.val < L → u.val - a ≤ q.length := by
    intro u v q
    induction q with
    | nil =>
      intro hv _ _
      subst hv
      have : (p₂.castSucc).val = a := rfl
      omega
    | @cons u z v hadj q' ih =>
      intro hv hu huL
      by_cases hua : u.val = a
      · omega
      · have hz_bnd : u.val ≤ z.val + 1 ∧ a ≤ z.val ∧ z.val < L := by
          unfold T₂ pointedPathTree at hadj
          have hp2v : p₂.val = a := rfl
          dsimp at hadj
          rw [hp2v] at hadj
          omega
        have hih := ih hv hz_bnd.2.1 hz_bnd.2.2
        rw [Walk.length_cons]
        omega
  let tip : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have h0_ne_tip : (0 : Fin (L + 1)) ≠ tip := fun h => by
    have := congrArg Fin.val h; dsimp [tip] at this; omega
  have hwalk₁_zero : ∃ w₀ : T₁.Walk 0 p₁.castSucc, w₀.length ≤ a - 1 := by
    have hbuild : ∀ k : ℕ, (hk : k ≤ a - 1) →
        ∃ w : T₁.Walk 0 ⟨k, by omega⟩, w.length = k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨Walk.nil, rfl⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨w, hw⟩
        have hadj : T₁.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ :=
          Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩
        exact ⟨w.append (Walk.cons hadj Walk.nil), by simp [hw]⟩
    rcases hbuild (a - 1) (le_refl _) with ⟨w, hw⟩
    exact ⟨w, by omega⟩
  have hwalk₁_tip : ∃ wt : T₁.Walk tip p₁.castSucc, wt.length ≤ a - 1 := by
    have hadj : T₁.Adj tip p₁.castSucc := Or.inr (Or.inl ⟨rfl, rfl⟩)
    exact ⟨Walk.cons hadj Walk.nil, by simp; omega⟩
  have hleaf_T₂ : ∀ x : Fin (L + 1), T₁.degree x = 1 →
      (Φ x).val = 0 ∨ (Φ x).val = L - 1 ∨ (Φ x) = tip := by
    intro x hx1
    have hd2 : T₂.degree (Φ x) = 1 := (hdeg_iso x).trans hx1
    rw [pointedPathTree_degree hp₂_lo hp₂_hi] at hd2
    split_ifs at hd2 with hcond
    · rcases hcond with (h1 | h2 | h3)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Fin.ext h3))
    · omega
    · omega
  have hd_zero : T₁.degree 0 = 1 := by
    rw [pointedPathTree_degree hp₁_lo hp₁_hi]; simp
  have hd_tip : T₁.degree tip = 1 := by
    rw [pointedPathTree_degree hp₁_lo hp₁_hi]
    have : tip.val = L := rfl
    simp [this]
  have hshort_T₂ : ∀ x : Fin (L + 1),
      (∃ w : T₁.Walk x p₁.castSucc, w.length ≤ a - 1) →
      ¬ ((Φ x).val = 0 ∨ (Φ x).val = L - 1) := by
    rintro x ⟨w, hw⟩ hbad
    let w₂ : T₂.Walk (Φ x) (Φ p₁.castSucc) := mapIsoWalk Φ w
    have hlen₂ : w₂.length ≤ a - 1 := by
      rw [mapIsoWalk_length]
      exact hw
    rcases hbad with (hz0 | hzLm1)
    · have hge := hwalk_left w₂ hΦ_center (by omega)
      omega
    · have hge := hwalk_right w₂ hΦ_center (by omega) (by omega)
      omega
  rcases hleaf_T₂ 0 hd_zero with (h0 | hLm1 | hΦ0_tip)
  · exact hshort_T₂ 0 hwalk₁_zero (Or.inl h0)
  · exact hshort_T₂ 0 hwalk₁_zero (Or.inr hLm1)
  · rcases hleaf_T₂ tip hd_tip with (h0' | hLm1' | hΦtip_tip)
    · exact hshort_T₂ tip hwalk₁_tip (Or.inl h0')
    · exact hshort_T₂ tip hwalk₁_tip (Or.inr hLm1')
    · exact h0_ne_tip (Φ.injective (hΦ0_tip.trans hΦtip_tip.symm))

/-- Reflection involution on `Fin (L + 1)` reversing the interval `[a - t, a - 1 + t]`
(`x ↦ 2a - 1 - x`) and fixing all vertices outside `[a - t, a - 1 + t]` (including `L`). -/
private def reflectInterval (a t L : ℕ) (ht1 : 1 ≤ t) (hta : t ≤ a) (h2a : 2 * a ≤ L - 1) :
    Fin (L + 1) ≃ Fin (L + 1) :=
  let f : Fin (L + 1) → Fin (L + 1) := fun x =>
    if a - t ≤ x.val ∧ x.val ≤ a - 1 + t then ⟨2 * a - 1 - x.val, by omega⟩ else x
  have hinv : ∀ x : Fin (L + 1), f (f x) = x := fun x => by
    dsimp only [f]
    by_cases hx : a - t ≤ x.val ∧ x.val ≤ a - 1 + t
    · rw [ite_true_eq hx]
      have hx' : a - t ≤ 2 * a - 1 - x.val ∧ 2 * a - 1 - x.val ≤ a - 1 + t := by omega
      have hval : (⟨2 * a - 1 - x.val, by omega⟩ : Fin (L + 1)).val = 2 * a - 1 - x.val := rfl
      rw [ite_true_eq (by rw [hval]; exact hx')]
      apply Fin.ext
      dsimp
      omega
    · rw [ite_false_eq hx, ite_false_eq hx]
  { toFun := f
    invFun := f
    left_inv := hinv
    right_inv := hinv }

/-- The `j`-th symmetric boundary-cut edge set (`j : Fin a`, corresponding to `t = j + 1`):
`{s(a + j, a + j + 1), s(a - 2 - j, a - 1 - j)}` for `j + 2 ≤ a`, and `{s(2a - 1, 2a)}` at
`j = a - 1`. -/
private def boundaryCut (a L : ℕ) (h2a : 2 * a ≤ L - 1) (j : Fin a) :
    Finset (Sym2 (Fin (L + 1))) :=
  let hj_lt : j.val < a := j.isLt
  let rE : Sym2 (Fin (L + 1)) := pointedSpineEdge L ⟨a + j.val, by omega⟩
  if hj2 : j.val + 2 ≤ a then
    {rE, pointedSpineEdge L ⟨a - 2 - j.val, by omega⟩}
  else
    {rE}

private lemma boundaryCut_pairwise_disjoint (a L : ℕ) (h2a : 2 * a ≤ L - 1)
    {j₁ j₂ : Fin a} (hne : j₁ ≠ j₂) :
    Disjoint (boundaryCut a L h2a j₁) (boundaryCut a L h2a j₂) := by
  have hj1_lt : j₁.val < a := j₁.isLt
  have hj2_lt : j₂.val < a := j₂.isLt
  have hval_ne : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hne
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  unfold boundaryCut at he₁ he₂
  dsimp only at he₁ he₂
  have hidx_ne : ∀ (x y : Fin (L - 1)), pointedSpineEdge L x = pointedSpineEdge L y → x.val = y.val :=
    fun x y h => congrArg Fin.val (pointedSpineEdge_injective L h)
  split_ifs at he₁ with hc₁ <;> split_ifs at he₂ with hc₂ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
  · rcases he₁ with (rfl | rfl) <;> rcases he₂ with (h | h) <;>
      { have := hidx_ne _ _ h; dsimp at this; omega }
  · rcases he₁ with (rfl | rfl)
    · have := hidx_ne _ _ he₂; dsimp at this; omega
    · have := hidx_ne _ _ he₂; dsimp at this; omega
  · subst he₁
    rcases he₂ with (h | h)
    · have := hidx_ne _ _ h; dsimp at this; omega
    · have := hidx_ne _ _ h; dsimp at this; omega
  · subst he₁
    have := hidx_ne _ _ he₂; dsimp at this; omega

private lemma exists_disjoint_boundaryCut {a L : ℕ} (ha : 2 ≤ a) (h2a : 2 * a ≤ L - 1)
    (B : Finset (Sym2 (Fin (L + 1)))) (hB_card : B.card ≤ a - 1) :
    ((Finset.univ : Finset (Fin a)).filter (fun j => Disjoint B (boundaryCut a L h2a j))).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hall_hit : ∀ j : Fin a, 1 ≤ (B ∩ boundaryCut a L h2a j).card := by
    intro j
    rw [Finset.one_le_card]
    rw [← Finset.not_disjoint_iff_nonempty_inter]
    intro hdisj
    have hmem : j ∈ (Finset.univ : Finset (Fin a)).filter
        (fun j => Disjoint B (boundaryCut a L h2a j)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdisj⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty j hmem
  let U := (Finset.univ : Finset (Fin a)).biUnion (fun j => B ∩ boundaryCut a L h2a j)
  have hU_sub : U ⊆ B := by
    intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨j, _, hej⟩
    exact (Finset.mem_inter.mp hej).1
  have hU_card : a ≤ U.card := by
    dsimp [U]
    rw [Finset.card_biUnion]
    · calc a = ∑ _j : Fin a, 1 := by simp
        _ ≤ ∑ j : Fin a, (B ∩ boundaryCut a L h2a j).card :=
            Finset.sum_le_sum (fun j _ => hall_hit j)
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      exact (boundaryCut_pairwise_disjoint a L h2a hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
  have hle : U.card ≤ B.card := Finset.card_le_card hU_sub
  omega

/-- **Symmetric-Cut Interval Reflection Theorem**:
for `2 ≤ a` and `2 * a ≤ L - 1`, `pointedPathTree L ⟨a - 1, _⟩` and `pointedPathTree L ⟨a, _⟩`
have identical `a`-edge-truncated chromatic symmetric functions. -/
theorem truncatedChromaticPowerSum_pointedPathTree_shift_eq
    {L a : ℕ} (ha : 2 ≤ a) (h2a : 2 * a ≤ L - 1) :
    truncatedChromaticPowerSum a (pointedPathTree L ⟨a - 1, by omega⟩) =
      truncatedChromaticPowerSum a (pointedPathTree L ⟨a, by omega⟩) := by
  classical
  set p₁ : Fin L := ⟨a - 1, by omega⟩
  set p₂ : Fin L := ⟨a, by omega⟩
  let spineSet : Finset (Sym2 (Fin (L + 1))) :=
    (Finset.univ : Finset (Fin (L - 1))).image (pointedSpineEdge L)
  let tip : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let e₁ : Sym2 (Fin (L + 1)) := s(tip, p₁.castSucc)
  let e₂ : Sym2 (Fin (L + 1)) := s(tip, p₂.castSucc)
  have he_not_spine : ∀ (p : Fin L), s(tip, p.castSucc) ∉ spineSet := by
    intro p hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, heq⟩
    have hi_lt : i.val < L - 1 := i.isLt
    dsimp [pointedSpineEdge, tip] at heq
    rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨_, h2⟩)
    · have h1v : i.val = L := by simpa using congrArg Fin.val h1
      omega
    · have h2v : i.val + 1 = L := by simpa using congrArg Fin.val h2
      omega
  have he₁_not_spine : e₁ ∉ spineSet := he_not_spine p₁
  have he₂_not_spine : e₂ ∉ spineSet := he_not_spine p₂
  have hT_edges : ∀ (p : Fin L),
      (pointedPathTree L p).edgeFinset = insert s(tip, p.castSucc) spineSet := by
    intro p
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, spineSet, Finset.mem_image,
      Finset.mem_univ, true_and]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨huL, hvL, huv | hvu⟩ | ⟨huL, hvp⟩ | ⟨hvL, hup⟩)
        · right
          exact ⟨⟨u.val, by omega⟩, Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext huv⟩)⟩
        · right
          exact ⟨⟨v.val, by omega⟩, Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext hvu⟩)⟩
        · left
          exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext huL, Fin.ext hvp⟩)
        · left
          exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hup, Fin.ext hvL⟩)
      · rintro (heq | ⟨i, heq⟩)
        · dsimp [tip] at heq
          rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · dsimp [pointedSpineEdge] at heq
          rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩
          · exact Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr rfl⟩
  let σ : Fin a → (Fin (L + 1) ≃ Fin (L + 1)) :=
    fun j => reflectInterval a (j.val + 1) L (by omega) (by have := j.isLt; omega) h2a
  have hσ_apply : ∀ (j : Fin a) (x : Fin (L + 1)),
      σ j x =
        if a - (j.val + 1) ≤ x.val ∧ x.val ≤ a - 1 + (j.val + 1) then
          ⟨2 * a - 1 - x.val, by omega⟩
        else x := fun _ _ => rfl
  have hσ_inv : ∀ (j : Fin a) (e : Sym2 (Fin (L + 1))),
      Sym2.map (σ j) (Sym2.map (σ j) e) = e := by
    intro j e
    have hself : ∀ x, (σ j) ((σ j) x) = x := fun x => (σ j).left_inv x
    induction e using Sym2.ind with
    | _ x y => simp [hself]
  have hσ_e₁ : ∀ j : Fin a, Sym2.map (σ j) e₁ = e₂ := by
    intro j
    have hj_lt : j.val < a := j.isLt
    dsimp only [e₁, e₂]
    rw [unorderedPair_map, hσ_apply, hσ_apply]
    have htip_val : tip.val = L := rfl
    have hp1_val : (p₁.castSucc).val = a - 1 := rfl
    have hp2_val : (p₂.castSucc).val = a := rfl
    have htip : ¬ (a - (j.val + 1) ≤ tip.val ∧ tip.val ≤ a - 1 + (j.val + 1)) := by
      rw [htip_val]; omega
    have hp1_in : a - (j.val + 1) ≤ (p₁.castSucc).val ∧
        (p₁.castSucc).val ≤ a - 1 + (j.val + 1) := by
      rw [hp1_val]; omega
    rw [ite_false_eq htip, ite_true_eq hp1_in]
    apply Sym2.eq_iff.mpr
    left
    refine ⟨rfl, Fin.ext ?_⟩
    have hp1_raw : p₁.val = a - 1 := rfl
    have hp2_raw : p₂.val = a := rfl
    dsimp
    rw [hp1_raw, hp2_raw]
    omega
  have hσ_e₂ : ∀ j : Fin a, Sym2.map (σ j) e₂ = e₁ := by
    intro j
    rw [← hσ_e₁ j, hσ_inv]
  have hσ_spine : ∀ (j : Fin a) {e : Sym2 (Fin (L + 1))},
      e ∈ spineSet → e ∉ boundaryCut a L h2a j →
      Sym2.map (σ j) e ∈ spineSet ∧ Sym2.map (σ j) e ∉ boundaryCut a L h2a j := by
    intro j e heS heNot
    have hj_lt : j.val < a := j.isLt
    rcases Finset.mem_image.mp heS with ⟨i, _, rfl⟩
    have hi_lt : i.val < L - 1 := i.isLt
    have hi_ne_r : i.val ≠ a + j.val := by
      intro hir
      apply heNot
      unfold boundaryCut
      dsimp only
      have heq : pointedSpineEdge L i = pointedSpineEdge L ⟨a + j.val, by omega⟩ := by
        congr 1; exact Fin.ext hir
      split_ifs <;> simp [heq]
    have hi_ne_l : j.val + 2 ≤ a → i.val ≠ a - 2 - j.val := by
      intro hj2 hil
      apply heNot
      unfold boundaryCut
      dsimp only
      simp only [hj2, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
      right
      congr 1; exact Fin.ext hil
    by_cases hin : a - (j.val + 1) ≤ i.val ∧ i.val + 1 ≤ a - 1 + (j.val + 1)
    · have hmap_eq : Sym2.map (σ j) (pointedSpineEdge L i) =
          pointedSpineEdge L ⟨2 * a - 2 - i.val, by omega⟩ := by
        dsimp only [pointedSpineEdge]
        rw [unorderedPair_map, hσ_apply, hσ_apply]
        have h1 : a - (j.val + 1) ≤ (⟨i.val, by omega⟩ : Fin (L + 1)).val ∧
            (⟨i.val, by omega⟩ : Fin (L + 1)).val ≤ a - 1 + (j.val + 1) := by dsimp; omega
        have h2 : a - (j.val + 1) ≤ (⟨i.val + 1, by omega⟩ : Fin (L + 1)).val ∧
            (⟨i.val + 1, by omega⟩ : Fin (L + 1)).val ≤ a - 1 + (j.val + 1) := by dsimp; omega
        rw [ite_true_eq h1, ite_true_eq h2]
        exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)
      rw [hmap_eq]
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      intro hmemB
      unfold boundaryCut at hmemB
      dsimp only at hmemB
      split_ifs at hmemB with hj2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmemB
        rcases hmemB with (h1 | h2)
        · have := congrArg Fin.val (pointedSpineEdge_injective L h1); dsimp at this; omega
        · have := congrArg Fin.val (pointedSpineEdge_injective L h2); dsimp at this; omega
      · simp only [Finset.mem_singleton] at hmemB
        have := congrArg Fin.val (pointedSpineEdge_injective L hmemB); dsimp at this; omega
    · have hout : ¬ (a - (j.val + 1) ≤ i.val ∧ i.val ≤ a - 1 + (j.val + 1)) ∧
          ¬ (a - (j.val + 1) ≤ i.val + 1 ∧ i.val + 1 ≤ a - 1 + (j.val + 1)) := by
        by_cases hj2 : j.val + 2 ≤ a
        · have hnel := hi_ne_l hj2
          omega
        · omega
      have hmap_eq : Sym2.map (σ j) (pointedSpineEdge L i) = pointedSpineEdge L i := by
        dsimp only [pointedSpineEdge]
        rw [unorderedPair_map, hσ_apply, hσ_apply]
        have h1 : ¬ (a - (j.val + 1) ≤ (⟨i.val, by omega⟩ : Fin (L + 1)).val ∧
            (⟨i.val, by omega⟩ : Fin (L + 1)).val ≤ a - 1 + (j.val + 1)) := hout.1
        have h2 : ¬ (a - (j.val + 1) ≤ (⟨i.val + 1, by omega⟩ : Fin (L + 1)).val ∧
            (⟨i.val + 1, by omega⟩ : Fin (L + 1)).val ≤ a - 1 + (j.val + 1)) := hout.2
        rw [ite_false_eq h1, ite_false_eq h2]
      rw [hmap_eq]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), heNot⟩
  have hσ_smaller_cut : ∀ {j₀ j : Fin a}, j₀ < j →
      ∀ e ∈ boundaryCut a L h2a j₀, Sym2.map (σ j) e ∈ boundaryCut a L h2a j₀ := by
    intro j₀ j hlt e he
    have hj_lt : j.val < a := j.isLt
    have hj0_lt : j₀.val < j.val := hlt
    have hj0_2 : j₀.val + 2 ≤ a := by omega
    unfold boundaryCut at he ⊢
    dsimp only at he ⊢
    simp only [hj0_2, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with (rfl | rfl)
    · right
      dsimp only [pointedSpineEdge]
      rw [unorderedPair_map, hσ_apply, hσ_apply]
      have h1 : a - (j.val + 1) ≤ (⟨a + j₀.val, by omega⟩ : Fin (L + 1)).val ∧
          (⟨a + j₀.val, by omega⟩ : Fin (L + 1)).val ≤ a - 1 + (j.val + 1) := by dsimp; omega
      have h2 : a - (j.val + 1) ≤ (⟨a + j₀.val + 1, by omega⟩ : Fin (L + 1)).val ∧
          (⟨a + j₀.val + 1, by omega⟩ : Fin (L + 1)).val ≤ a - 1 + (j.val + 1) := by dsimp; omega
      rw [ite_true_eq h1, ite_true_eq h2]
      exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)
    · left
      dsimp only [pointedSpineEdge]
      rw [unorderedPair_map, hσ_apply, hσ_apply]
      have h1 : a - (j.val + 1) ≤ (⟨a - 2 - j₀.val, by omega⟩ : Fin (L + 1)).val ∧
          (⟨a - 2 - j₀.val, by omega⟩ : Fin (L + 1)).val ≤ a - 1 + (j.val + 1) := by dsimp; omega
      have h2 : a - (j.val + 1) ≤ (⟨a - 2 - j₀.val + 1, by omega⟩ : Fin (L + 1)).val ∧
          (⟨a - 2 - j₀.val + 1, by omega⟩ : Fin (L + 1)).val ≤ a - 1 + (j.val + 1) := by dsimp; omega
      rw [ite_true_eq h1, ite_true_eq h2]
      exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)
  let freeCuts : Finset (Sym2 (Fin (L + 1))) → Finset (Fin a) :=
    fun B => (Finset.univ : Finset (Fin a)).filter (fun j => Disjoint B (boundaryCut a L h2a j))
  have hfree_inv : ∀ (B : Finset (Sym2 (Fin (L + 1)))),
      B ⊆ spineSet → ∀ (hB : B.card ≤ a - 1),
      let j := (freeCuts B).min' (exists_disjoint_boundaryCut ha h2a B hB)
      let B' := B.image (Sym2.map (σ j))
      B' ⊆ spineSet ∧ B'.card ≤ a - 1 ∧
        (freeCuts B').min'
          (exists_disjoint_boundaryCut ha h2a B'
            (by rw [Finset.card_image_of_injective _ (Sym2.map.injective (σ j).injective)]; exact hB)) = j := by
    intro B hB_sub hB
    let hne := exists_disjoint_boundaryCut ha h2a B hB
    let j := (freeCuts B).min' hne
    let B' := B.image (Sym2.map (σ j))
    have hj_mem : j ∈ freeCuts B := Finset.min'_mem (freeCuts B) hne
    have hj_disj : Disjoint B (boundaryCut a L h2a j) := (Finset.mem_filter.mp hj_mem).2
    have hB'_sub : B' ⊆ spineSet := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨e, heB, rfl⟩
      exact (hσ_spine j (hB_sub heB) (Finset.disjoint_left.mp hj_disj heB)).1
    have hB'_card : B'.card ≤ a - 1 := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective (σ j).injective)]
      exact hB
    have hj_in_B' : j ∈ freeCuts B' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rw [Finset.disjoint_left]
      intro e' he' hcut
      rcases Finset.mem_image.mp he' with ⟨e, heB, rfl⟩
      exact (hσ_spine j (hB_sub heB) (Finset.disjoint_left.mp hj_disj heB)).2 hcut
    refine ⟨hB'_sub, hB'_card, le_antisymm ?_ ?_⟩
    · exact Finset.min'_le (freeCuts B') j hj_in_B'
    · apply Finset.le_min'
      intro j₀ hj₀
      by_contra hnot_le
      have hlt : j₀ < j := lt_of_not_ge hnot_le
      have hj₀_disj' : Disjoint B' (boundaryCut a L h2a j₀) := (Finset.mem_filter.mp hj₀).2
      have hj₀_in_B : j₀ ∈ freeCuts B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ?_⟩
        rw [Finset.disjoint_left]
        intro e heB heCut
        exact Finset.disjoint_left.mp hj₀_disj'
          (Finset.mem_image_of_mem _ heB) (hσ_smaller_cut hlt e heCut)
      exact not_le_of_gt hlt (Finset.min'_le (freeCuts B) j₀ hj₀_in_B)
  unfold truncatedChromaticPowerSum
  let mapSet : ∀ (A : Finset (Sym2 (Fin (L + 1)))), A.card ≤ a → Finset (Sym2 (Fin (L + 1))) :=
    fun A hA =>
      if he1 : e₁ ∈ A then
        let B := A.erase e₁
        have hBc : B.card ≤ a - 1 := by rw [Finset.card_erase_of_mem he1]; omega
        let j := (freeCuts B).min' (exists_disjoint_boundaryCut ha h2a B hBc)
        A.image (Sym2.map (σ j))
      else A
  let invSet : ∀ (A' : Finset (Sym2 (Fin (L + 1)))), A'.card ≤ a → Finset (Sym2 (Fin (L + 1))) :=
    fun A' hA' =>
      if he2 : e₂ ∈ A' then
        let B' := A'.erase e₂
        have hB'c : B'.card ≤ a - 1 := by rw [Finset.card_erase_of_mem he2]; omega
        let j := (freeCuts B').min' (exists_disjoint_boundaryCut ha h2a B' hB'c)
        A'.image (Sym2.map (σ j))
      else A'
  refine Finset.sum_bij
    (fun A hAf => mapSet A (Finset.mem_filter.mp hAf).2) ?_ ?_ ?_ ?_
  · intro A hAf
    rcases Finset.mem_filter.mp hAf with ⟨hApow, hAle⟩
    have hA_sub : A ⊆ insert e₁ spineSet := by
      have h1 := Finset.mem_powerset.mp hApow
      rwa [hT_edges p₁] at h1
    dsimp only [mapSet]
    by_cases he1 : e₁ ∈ A
    · rw [dite_true_eq he1]
      let B := A.erase e₁
      have hBc : B.card ≤ a - 1 := by rw [Finset.card_erase_of_mem he1]; omega
      have hB_sub : B ⊆ spineSet := by
        intro x hx
        rcases Finset.mem_insert.mp (hA_sub (Finset.mem_of_mem_erase hx)) with (hxe1 | hxS)
        · exact False.elim ((Finset.ne_of_mem_erase hx) hxe1)
        · exact hxS
      let j := (freeCuts B).min' (exists_disjoint_boundaryCut ha h2a B hBc)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · rw [hT_edges p₂]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxA, rfl⟩
        by_cases hxe1 : x = e₁
        · subst hxe1
          rw [hσ_e₁ j]
          exact Finset.mem_insert_self _ _
        · have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxe1, hxA⟩
          have hB'_sub := (hfree_inv B hB_sub hBc).1
          exact Finset.mem_insert_of_mem (hB'_sub (Finset.mem_image_of_mem _ hxB))
      · rw [Finset.card_image_of_injective _ (Sym2.map.injective (σ j).injective)]
        exact hAle
    · rw [dite_false_eq he1]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hAle⟩
      rw [hT_edges p₂]
      intro x hxA
      rcases Finset.mem_insert.mp (hA_sub hxA) with (rfl | hxS)
      · exact False.elim (he1 hxA)
      · exact Finset.mem_insert_of_mem hxS
  · have hleft_inv : ∀ (A : Finset (Sym2 (Fin (L + 1))))
        (hAf : A ∈ (pointedPathTree L p₁).edgeFinset.powerset.filter (fun A => A.card ≤ a))
        (hcard' : (mapSet A (Finset.mem_filter.mp hAf).2).card ≤ a),
        invSet (mapSet A (Finset.mem_filter.mp hAf).2) hcard' = A := by
      intro A hAf _
      rcases Finset.mem_filter.mp hAf with ⟨hApow, hAle⟩
      have hA_sub : A ⊆ insert e₁ spineSet := by
        have h1 := Finset.mem_powerset.mp hApow
        rwa [hT_edges p₁] at h1
      by_cases he1 : e₁ ∈ A
      · let B := A.erase e₁
        have hBc : B.card ≤ a - 1 := by rw [Finset.card_erase_of_mem he1]; omega
        have hB_sub : B ⊆ spineSet := by
          intro x hx
          rcases Finset.mem_insert.mp (hA_sub (Finset.mem_of_mem_erase hx)) with (hxe1 | hxS)
          · exact False.elim ((Finset.ne_of_mem_erase hx) hxe1)
          · exact hxS
        let j := (freeCuts B).min' (exists_disjoint_boundaryCut ha h2a B hBc)
        have hmap_eq : mapSet A hAle = A.image (Sym2.map (σ j)) := by
          dsimp only [mapSet]; rw [dite_true_eq he1]
        have he2_in : e₂ ∈ A.image (Sym2.map (σ j)) := by
          rw [← hσ_e₁ j]
          exact Finset.mem_image_of_mem _ he1
        have herase_eq : (A.image (Sym2.map (σ j))).erase e₂ = B.image (Sym2.map (σ j)) := by
          ext y
          simp only [Finset.mem_erase, Finset.mem_image, B]
          constructor
          · rintro ⟨hne2, x, hxA, rfl⟩
            refine ⟨x, ⟨fun hxe1 => hne2 (hxe1 ▸ hσ_e₁ j), hxA⟩, rfl⟩
          · rintro ⟨x, ⟨hxe1, hxA⟩, rfl⟩
            refine ⟨fun hy2 => hxe1 ?_, x, hxA, rfl⟩
            apply Sym2.map.injective (σ j).injective
            rw [hy2, hσ_e₁ j]
        have hj_eq : (freeCuts ((A.image (Sym2.map (σ j))).erase e₂)).min'
            (exists_disjoint_boundaryCut ha h2a _ (by
              rw [herase_eq, Finset.card_image_of_injective _ (Sym2.map.injective (σ j).injective)]
              exact hBc)) = j := by
          simp_rw [herase_eq]
          exact (hfree_inv B hB_sub hBc).2.2
        dsimp only [invSet]
        simp_rw [hmap_eq]
        rw [dite_true_eq he2_in]
        simp only [hj_eq]
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hzA, rfl⟩, rfl⟩
          rwa [hσ_inv j z]
        · intro hxA
          exact ⟨Sym2.map (σ j) x, ⟨x, hxA, rfl⟩, hσ_inv j x⟩
      · have hmap_eq : mapSet A hAle = A := by dsimp only [mapSet]; rw [dite_false_eq he1]
        have he2_not : e₂ ∉ A := by
          intro he2A
          rcases Finset.mem_insert.mp (hA_sub he2A) with (he21 | he2S)
          · exact he1 (he21 ▸ he2A)
          · exact he₂_not_spine he2S
        dsimp only [invSet]
        simp_rw [hmap_eq]
        rw [dite_false_eq he2_not]
    intro A₁ hAf₁ A₂ hAf₂ heq
    have hc₁ : (mapSet A₁ (Finset.mem_filter.mp hAf₁).2).card ≤ a := by
      dsimp only [mapSet]
      split_ifs with he1
      · rw [Finset.card_image_of_injective _ (Sym2.map.injective (σ _).injective)]
        exact (Finset.mem_filter.mp hAf₁).2
      · exact (Finset.mem_filter.mp hAf₁).2
    have hc₂ : (mapSet A₂ (Finset.mem_filter.mp hAf₂).2).card ≤ a := heq ▸ hc₁
    have h1 := hleft_inv A₁ hAf₁ hc₁
    have h2 := hleft_inv A₂ hAf₂ hc₂
    have hinv_congr : ∀ (X Y : Finset (Sym2 (Fin (L + 1)))) (hX : X.card ≤ a) (hY : Y.card ≤ a),
        X = Y → invSet X hX = invSet Y hY := by
      intro X Y hX hY hXY; subst hXY; rfl
    exact h1.symm.trans ((hinv_congr _ _ hc₁ hc₂ heq).trans h2)
  · intro A' hA'f
    rcases Finset.mem_filter.mp hA'f with ⟨hA'pow, hA'le⟩
    have hA'_sub : A' ⊆ insert e₂ spineSet := by
      have h1 := Finset.mem_powerset.mp hA'pow
      rwa [hT_edges p₂] at h1
    let A := invSet A' hA'le
    by_cases he2 : e₂ ∈ A'
    · let B' := A'.erase e₂
      have hB'c : B'.card ≤ a - 1 := by rw [Finset.card_erase_of_mem he2]; omega
      have hB'_sub : B' ⊆ spineSet := by
        intro x hx
        rcases Finset.mem_insert.mp (hA'_sub (Finset.mem_of_mem_erase hx)) with (hxe2 | hxS)
        · exact False.elim ((Finset.ne_of_mem_erase hx) hxe2)
        · exact hxS
      let j := (freeCuts B').min' (exists_disjoint_boundaryCut ha h2a B' hB'c)
      have hA_eq : A = A'.image (Sym2.map (σ j)) := by
        dsimp only [A, invSet]; rw [dite_true_eq he2]
      have hA_in : A ∈ (pointedPathTree L p₁).edgeFinset.powerset.filter (fun X => X.card ≤ a) := by
        rw [hA_eq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · rw [hT_edges p₁]
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hxA', rfl⟩
          by_cases hxe2 : x = e₂
          · subst hxe2; rw [hσ_e₂ j]; exact Finset.mem_insert_self _ _
          · have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxe2, hxA'⟩
            exact Finset.mem_insert_of_mem
              ((hfree_inv B' hB'_sub hB'c).1 (Finset.mem_image_of_mem _ hxB'))
        · rw [Finset.card_image_of_injective _ (Sym2.map.injective (σ j).injective)]
          exact hA'le
      refine ⟨A, hA_in, ?_⟩
      have he1_in : e₁ ∈ A := by
        rw [hA_eq, ← hσ_e₂ j]
        exact Finset.mem_image_of_mem _ he2
      have herase_eq : A.erase e₁ = B'.image (Sym2.map (σ j)) := by
        rw [hA_eq]
        ext y
        simp only [Finset.mem_erase, Finset.mem_image, B']
        constructor
        · rintro ⟨hne1, x, hxA', rfl⟩
          refine ⟨x, ⟨fun hxe2 => hne1 (hxe2 ▸ hσ_e₂ j), hxA'⟩, rfl⟩
        · rintro ⟨x, ⟨hxe2, hxA'⟩, rfl⟩
          refine ⟨fun hy1 => hxe2 ?_, x, hxA', rfl⟩
          apply Sym2.map.injective (σ j).injective
          rw [hy1, hσ_e₂ j]
      have hj_eq : (freeCuts (A.erase e₁)).min'
          (exists_disjoint_boundaryCut ha h2a _ (by
            rw [Finset.card_erase_of_mem he1_in]; have := (Finset.mem_filter.mp hA_in).2; omega)) = j := by
        simp_rw [herase_eq]
        exact (hfree_inv B' hB'_sub hB'c).2.2
      dsimp only [mapSet]
      rw [dite_true_eq he1_in]
      simp_rw [hj_eq]
      rw [hA_eq]
      ext x
      simp only [Finset.mem_image]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ => by subst hy; subst hx; rwa [hσ_inv j z],
             fun hx => ⟨Sym2.map (σ j) x, ⟨x, hx, rfl⟩, hσ_inv j x⟩⟩
    · have hA_eq : A = A' := by dsimp only [A, invSet]; rw [dite_false_eq he2]
      have he1_not : e₁ ∉ A' := by
        intro he1A'
        rcases Finset.mem_insert.mp (hA'_sub he1A') with (he12 | he1S)
        · exact he2 (he12 ▸ he1A')
        · exact he₁_not_spine he1S
      have hA_in : A ∈ (pointedPathTree L p₁).edgeFinset.powerset.filter (fun X => X.card ≤ a) := by
        rw [hA_eq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hA'le⟩
        rw [hT_edges p₁]
        intro x hxA'
        rcases Finset.mem_insert.mp (hA'_sub hxA') with (rfl | hxS)
        · exact False.elim (he2 hxA')
        · exact Finset.mem_insert_of_mem hxS
      refine ⟨A, hA_in, ?_⟩
      dsimp only [mapSet]
      simp_rw [hA_eq]
      rw [dite_false_eq he1_not]
  · intro A hAf
    dsimp only [mapSet]
    by_cases he1 : e₁ ∈ A
    · rw [dite_true_eq he1]
      let B := A.erase e₁
      have hBc : B.card ≤ a - 1 := by
        rw [Finset.card_erase_of_mem he1]
        have := (Finset.mem_filter.mp hAf).2
        omega
      let j := (freeCuts B).min' (exists_disjoint_boundaryCut ha h2a B hBc)
      change Finsupp.single (componentSizePartition A) ((-1 : ℤ) ^ A.card) =
        Finsupp.single (componentSizePartition (A.image (Sym2.map (σ j))))
          ((-1 : ℤ) ^ (A.image (Sym2.map (σ j))).card)
      have hpart : componentSizePartition (A.image (Sym2.map (σ j))) =
          componentSizePartition A := by
        convert componentSizePartition_congr_iso (σ j) A
      rw [Finset.card_image_of_injective _ (Sym2.map.injective (σ j).injective), hpart]
    · rw [dite_false_eq he1]

/-- **General Spanning-Forest Layer Lower Bound (`τ(k) ≥ ⌊k / 2⌋` for All `k ≥ 4`, Awan 2026
Theorem 3)**:
for every vertex order `k ≥ 4`, there exist two non-isomorphic `k`-vertex trees `T₁, T₂` on
`Fin k` whose truncated chromatic symmetric functions (and hence all spanning-forest component-size
partition counts) agree across all layers `0 ≤ |A| ≤ k / 2 - 1`. -/
theorem exists_nonisomorphic_trees_matching_truncatedLayers_half
    {k : ℕ} (hk : 4 ≤ k) :
    ∃ T₁ T₂ : SimpleGraph (Fin k),
      T₁.IsTree ∧ T₂.IsTree ∧ ¬ Nonempty (T₁ ≃g T₂) ∧
      truncatedChromaticPowerSum (k / 2 - 1) T₁ =
        truncatedChromaticPowerSum (k / 2 - 1) T₂ := by
  by_cases hk6 : 6 ≤ k
  · let L := k - 1
    let a := k / 2 - 1
    have ha : 2 ≤ a := by omega
    have h2a : 2 * a ≤ L - 1 := by omega
    let e : Fin (L + 1) ≃ Fin k := (Fin.castOrderIso (by omega : L + 1 = k)).toEquiv
    let S₁ := pointedPathTree L ⟨a - 1, by omega⟩
    let S₂ := pointedPathTree L ⟨a, by omega⟩
    refine ⟨transportGraph e S₁, transportGraph e S₂,
      isTree_transportGraph e (isTree_pointedPathTree L _),
      isTree_transportGraph e (isTree_pointedPathTree L _), ?_, ?_⟩
    · rintro ⟨φ⟩
      exact pointedPathTree_not_iso ha h2a
        ⟨(transportGraphIso e S₁).trans (φ.trans (transportGraphIso e S₂).symm)⟩
    · rw [← truncatedChromaticPowerSum_congr a (transportGraphIso e S₁),
          ← truncatedChromaticPowerSum_congr a (transportGraphIso e S₂)]
      exact truncatedChromaticPowerSum_pointedPathTree_shift_eq ha h2a
  · have hhalf : k / 2 - 1 = 1 := by omega
    rw [hhalf]
    let d := k - 1
    have hd3 : 3 ≤ d := by omega
    let e : Fin (d + 1) ≃ Fin k := (Fin.castOrderIso (by omega : d + 1 = k)).toEquiv
    let T₁ := transportGraph e (starGraph d)
    let T₂ := transportGraph e (pathGraph d)
    have hT₁ : T₁.IsTree := isTree_transportGraph e (isTree_starGraph d)
    have hT₂ : T₂.IsTree := isTree_transportGraph e (isTree_pathGraph d)
    refine ⟨T₁, T₂, hT₁, hT₂, ?_, ?_⟩
    · rintro ⟨φ⟩
      have hiso : starGraph d ≃g pathGraph d :=
        (transportGraphIso e (starGraph d)).trans
          (φ.trans (transportGraphIso e (pathGraph d)).symm)
      have hcsf := chromaticPowerSum_congr hiso
      have hleaf := leafCount_eq_of_chromaticPowerSum_eq_of_isTree
        (isTree_pathGraph d) (by rw [Fintype.card_fin]; omega) hcsf
      rw [leafCount_starGraph (by omega), leafCount_pathGraph (by omega)] at hleaf
      omega
    · exact truncatedChromaticPowerSum_one_eq_of_isTree hT₁ hT₂
        (by rw [Fintype.card_fin]; omega)

end GeneralHalfOrderLowerBound

end TruthMines.StanleyTreeChromaticFrontiers
