module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TruthMines.Results.TreewidthHomomorphismBounds.Defs

/-!
# Soundness of Bounded-Treewidth Homomorphism Counts under `k`-WL Indistinguishability

Proves the converse (soundness) direction of the Dvořák–Weisfeiler–Leman theorem across all
dimensions `k ≥ 1` for both vertex-colored (`ColoredGraph`) and uncolored (`SimpleGraph`) finite
simple graphs: if `G₁` and `G₂` are not distinguished by `k`-WL, then every graph `H` of treewidth
at most `k` admits equal homomorphism counts into `G₁` and `G₂`.

The proof proceeds by well-founded leaf-and-vertex elimination on `|V(H)| + |Node(D)|` for a
`k`-tuple-bag-weighted colored homomorphism sum at an arbitrary `k`-WL round `T : ℕ`:
* Redundant degree-`1` tree-decomposition leaves `l` with `D.bag l ⊆ D.bag p` are pruned directly,
  decreasing `|Node(D)|` by `1`.
* Whenever a vertex `x₀ ∈ V(H)` appears exclusively in a single bag `D.bag l` (`|D.bag l| ≤ k + 1`),
  summing over color-matching images `z = φ(x₀)` either factors out an equal diagonal `k`-WL sum
  (when `D.bag l = {x₀}`) or collapses `x₀` and all `k`-tuple weights touching `x₀` into a single
  round-`(T + 1)` `k`-WL weight on a tuple `π : Fin k → (D.bag l).erase x₀` via coordinate
  shuffling (`shuffleColoredKWL`), decreasing `|V(H)|` by `1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TreewidthHomomorphismBounds

/-! ## Coordinate Shuffling, Isomorphism Invariance, and Colored `k`-WL Multiplicity Sums -/

private lemma exists_unused_coord {k : ℕ} {σ : Fin k → Fin k}
    (hnot : ¬ Function.Injective σ) :
    ∃ j₀ : Fin k, ∀ m : Fin k, σ m ≠ j₀ := by
  by_contra hall
  push Not at hall
  have himg : (Finset.univ : Finset (Fin k)).image σ = Finset.univ := by
    ext j; simp [hall j]
  have hcard : ((Finset.univ : Finset (Fin k)).image σ).card =
      (Finset.univ : Finset (Fin k)).card := by rw [himg]
  have hinj := Finset.injOn_of_card_image_eq hcard
  exact hnot (fun a b hab => hinj (Finset.mem_univ a) (Finset.mem_univ b) hab)

/-- Syntactic coordinate-shuffling action on `ColoredKWLColor k t` for any map `σ : Fin k → Fin k`. -/
private noncomputable def shuffleColoredKWL {k : ℕ} :
    (t : ℕ) → (Fin k → Fin k) → ColoredKWLColor k t → ColoredKWLColor k t
  | 0, σ, c => (fun i => c.1 (σ i), fun i j => c.2 (σ i) (σ j))
  | t + 1, σ, c => by
      classical
      exact
        (shuffleColoredKWL t σ c.1,
         c.2.map (fun p =>
           ((p.1.1, fun i => p.1.2 (σ i)),
            fun i =>
              if hInj : Function.Injective σ then
                shuffleColoredKWL t σ (p.2 (σ i))
              else
                let j₀ := (exists_unused_coord hInj).choose
                shuffleColoredKWL t (Function.update σ i j₀) (p.2 j₀))))

private lemma shuffleColoredKWL_coloredKwlColor {k : ℕ} {V : Type*} [Fintype V]
    (G : ColoredGraph V) :
    ∀ (t : ℕ) (σ : Fin k → Fin k) (w : Fin k → V),
      shuffleColoredKWL t σ (coloredKwlColor k G t w) = coloredKwlColor k G t (w ∘ σ)
  | 0, _, _ => rfl
  | t + 1, σ, w => by
      classical
      dsimp [coloredKwlColor, shuffleColoredKWL]
      congr 1
      · exact shuffleColoredKWL_coloredKwlColor G t σ w
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        dsimp only [Function.comp_apply]
        apply Prod.ext
        · rfl
        · funext i
          dsimp only
          split_ifs with hInj
          · rw [shuffleColoredKWL_coloredKwlColor G t σ (Function.update w (σ i) x)]
            congr 1
            funext m
            by_cases hm : m = i
            · subst hm; simp
            · have hne : σ m ≠ σ i := fun h => hm (hInj h)
              simp [Function.update_of_ne hm, Function.update_of_ne hne]
          · let j₀ := (exists_unused_coord hInj).choose
            have hj₀ : ∀ m : Fin k, σ m ≠ j₀ := (exists_unused_coord hInj).choose_spec
            change shuffleColoredKWL t (Function.update σ i j₀)
                (coloredKwlColor k G t (Function.update w j₀ x)) =
              coloredKwlColor k G t (Function.update (w ∘ σ) i x)
            rw [shuffleColoredKWL_coloredKwlColor G t (Function.update σ i j₀)
              (Function.update w j₀ x)]
            congr 1
            funext m
            by_cases hm : m = i
            · subst hm; simp
            · simp [Function.update_of_ne hm, Function.update_of_ne (hj₀ m)]

private lemma coloredKwlColor_iso_eq {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (φ : G₁.graph ≃g G₂.graph)
    (hcol : ∀ x : V₁, G₂.color (φ x) = G₁.color x) :
    ∀ (t : ℕ) (u : Fin k → V₁), coloredKwlColor k G₂ t (φ ∘ u) = coloredKwlColor k G₁ t u
  | 0, u => by
      classical
      dsimp [coloredKwlColor, coloredTupleAtp]
      apply Prod.ext
      · funext i; exact hcol (u i)
      · funext i j
        dsimp [tupleAtp]
        have hEq : (φ (u i) = φ (u j)) ↔ (u i = u j) := φ.injective.eq_iff
        have hAdj : G₂.graph.Adj (φ (u i)) (φ (u j)) ↔ G₁.graph.Adj (u i) (u j) := φ.map_rel_iff
        simp [hEq, hAdj]
  | t + 1, u => by
      classical
      dsimp [coloredKwlColor]
      congr 1
      · exact coloredKwlColor_iso_eq G₁ G₂ φ hcol t u
      · have hUniv : (Finset.univ : Finset V₂).val =
            (Finset.univ : Finset V₁).val.map φ.toEquiv := by
          have hFs : (Finset.univ : Finset V₂) =
              (Finset.univ : Finset V₁).map φ.toEquiv.toEmbedding := by
            ext y; simp
          exact congrArg Finset.val hFs
        rw [hUniv, Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        dsimp only [Function.comp_apply]
        apply Prod.ext
        · apply Prod.ext (hcol x)
          funext i
          dsimp [coloredExtAtp, extAtp]
          have hEq : (φ (u i) = φ x) ↔ (u i = x) := φ.injective.eq_iff
          have hAdj : G₂.graph.Adj (φ (u i)) (φ x) ↔ G₁.graph.Adj (u i) x := φ.map_rel_iff
          simp [hEq, hAdj]
        · funext j
          change coloredKwlColor k G₂ t (Function.update (φ ∘ u) j (φ x)) =
            coloredKwlColor k G₁ t (Function.update u j x)
          have hUpd : Function.update (φ ∘ u) j (φ x) = φ ∘ (Function.update u j x) := by
            funext m
            by_cases hm : m = j
            · subst hm; simp
            · simp [Function.update_of_ne hm]
          rw [hUpd]
          exact coloredKwlColor_iso_eq G₁ G₂ φ hcol t (Function.update u j x)

private lemma color_count_eq_of_indistinguishable {k : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : ColoredGraph V₁} {G₂ : ColoredGraph V₂}
    (hind : ¬ coloredKwlDistinguishable k G₁ G₂) (T : ℕ) (c : ColoredKWLColor k T) :
    by
      classical
      exact (Finset.univ.filter (fun u : Fin k → V₁ => coloredKwlColor k G₁ T u = c)).card =
        (Finset.univ.filter (fun v : Fin k → V₂ => coloredKwlColor k G₂ T v = c)).card := by
  classical
  by_contra hNe
  exact hind ⟨T, c, hNe⟩

private lemma sum_coloredKwlColor_eq_of_indistinguishable {k : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : ColoredGraph V₁} {G₂ : ColoredGraph V₂}
    (hind : ¬ coloredKwlDistinguishable k G₁ G₂) (T : ℕ) (F : ColoredKWLColor k T → ℕ) :
    (∑ u : Fin k → V₁, F (coloredKwlColor k G₁ T u)) =
      (∑ v : Fin k → V₂, F (coloredKwlColor k G₂ T v)) := by
  classical
  let C : Finset (ColoredKWLColor k T) :=
    Finset.univ.image (coloredKwlColor k G₁ T) ∪ Finset.univ.image (coloredKwlColor k G₂ T)
  have h1 : (∑ u : Fin k → V₁, F (coloredKwlColor k G₁ T u)) =
      ∑ c ∈ C, (Finset.univ.filter (fun u : Fin k → V₁ =>
        coloredKwlColor k G₁ T u = c)).card * F c := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (t := C) (g := coloredKwlColor k G₁ T)
      (fun u _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hCong : (∑ u ∈ Finset.univ.filter (fun u : Fin k → V₁ => coloredKwlColor k G₁ T u = c),
        F (coloredKwlColor k G₁ T u)) =
        ∑ _u ∈ Finset.univ.filter (fun u : Fin k → V₁ => coloredKwlColor k G₁ T u = c), F c :=
      Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [hCong, Finset.sum_const, smul_eq_mul]
  have h2 : (∑ v : Fin k → V₂, F (coloredKwlColor k G₂ T v)) =
      ∑ c ∈ C, (Finset.univ.filter (fun v : Fin k → V₂ =>
        coloredKwlColor k G₂ T v = c)).card * F c := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (t := C) (g := coloredKwlColor k G₂ T)
      (fun v _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hCong : (∑ v ∈ Finset.univ.filter (fun v : Fin k → V₂ => coloredKwlColor k G₂ T v = c),
        F (coloredKwlColor k G₂ T v)) =
        ∑ _v ∈ Finset.univ.filter (fun v : Fin k → V₂ => coloredKwlColor k G₂ T v = c), F c :=
      Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
    rw [hCong, Finset.sum_const, smul_eq_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [color_count_eq_of_indistinguishable hind T c]

private def isDiagColor {k T : ℕ} (c : ColoredKWLColor k T) : Bool :=
  decide (∀ i j : Fin k, ((coloredKwlBase c).2 i j).1 = true)

private lemma sum_constTuple_eq_diag_sum {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [Fintype V] (G : ColoredGraph V) (T : ℕ) (F : ColoredKWLColor k T → ℕ) :
    (∑ z : V, F (coloredKwlColor k G T (fun _ => z))) =
      ∑ u : Fin k → V,
        if isDiagColor (coloredKwlColor k G T u) = true
        then F (coloredKwlColor k G T u) else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ => (fun _ : Fin k => z)) ?_ ?_ ?_ ?_
  · intro z _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold isDiagColor
    rw [coloredKwlBase_coloredKwlColor, decide_eq_true_iff]
    intro i j
    unfold coloredTupleAtp tupleAtp
    simp
  · intro z₁ _ z₂ _ hEq
    exact congrFun hEq ⟨0, hk⟩
  · intro u hu
    have hDiag : isDiagColor (coloredKwlColor k G T u) = true := (Finset.mem_filter.mp hu).2
    unfold isDiagColor at hDiag
    rw [coloredKwlBase_coloredKwlColor, decide_eq_true_iff] at hDiag
    refine ⟨u ⟨0, hk⟩, Finset.mem_univ _, ?_⟩
    funext i
    have hi := hDiag i ⟨0, hk⟩
    unfold coloredTupleAtp tupleAtp at hi
    dsimp only at hi
    exact (of_decide_eq_true hi).symm
  · intro _ _; rfl

private lemma sum_constTuple_coloredKwlColor_eq {k : ℕ} (hk : 1 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : ColoredGraph V₁} {G₂ : ColoredGraph V₂}
    (hind : ¬ coloredKwlDistinguishable k G₁ G₂) (T : ℕ) (F : ColoredKWLColor k T → ℕ) :
    (∑ z : V₁, F (coloredKwlColor k G₁ T (fun _ => z))) =
      (∑ z : V₂, F (coloredKwlColor k G₂ T (fun _ => z))) := by
  rw [sum_constTuple_eq_diag_sum hk G₁ T F, sum_constTuple_eq_diag_sum hk G₂ T F]
  exact sum_coloredKwlColor_eq_of_indistinguishable hind T
    (fun c => if isDiagColor c = true then F c else 0)

/-! ## Tree Leaf Finding and Leaf Deletion for `TreeDecomposition` -/

private lemma degree_one_not_mem_path_support {N : Type*} {T : SimpleGraph N}
    {l p : N} (hUniq : ∀ q : N, T.Adj l q → q = p) :
    ∀ {a b : N} (W : T.Walk a b), W.support.Nodup → a ≠ l → b ≠ l → l ∉ W.support
  | a, _, .nil, _, ha, _ => by simp [ha.symm]
  | a, b, @SimpleGraph.Walk.cons _ _ _ c _ h1 W1, hnd, ha, hb => by
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd ⊢
      push Not
      refine ⟨ha.symm, ?_⟩
      by_cases hc : c = l
      · subst hc
        cases W1 with
        | nil => exact False.elim (hb rfl)
        | cons h2 W2 =>
            rename_i d
            have hap : a = p := hUniq a h1.symm
            have hdp : d = p := hUniq d h2
            have had : a = d := hap.trans hdp.symm
            subst had
            simp [SimpleGraph.Walk.support_cons] at hnd
      · exact degree_one_not_mem_path_support hUniq W1 hnd.2 hc hb

private lemma exists_leaf_of_isTree {N : Type*} [Fintype N] [DecidableEq N]
    (T : SimpleGraph N) (hT : T.IsTree) (hCard : 2 ≤ Fintype.card N) :
    ∃ l p : N, T.Adj l p ∧ l ≠ p ∧ ∀ q : N, T.Adj l q → q = p := by
  classical
  have hDegPos : ∀ v : N, 1 ≤ T.degree v := by
    intro v
    have hErasePos : 0 < ((Finset.univ : Finset N).erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    obtain ⟨w, hwMem⟩ := Finset.card_pos.mp hErasePos
    have hwNe : w ≠ v := (Finset.mem_erase.mp hwMem).1
    obtain ⟨W⟩ := hT.1.preconnected v w
    cases W with
    | nil => exact False.elim (hwNe rfl)
    | cons hAdj _ =>
        rename_i q _
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨q, (SimpleGraph.mem_neighborFinset T v q).mpr hAdj⟩
  have hExDeg1 : ∃ l : N, T.degree l = 1 := by
    by_contra hNo
    push Not at hNo
    have hGe2 : ∀ v : N, 2 ≤ T.degree v := by
      intro v; have h1 := hDegPos v; have h2 := hNo v; omega
    have hSumGe : 2 * Fintype.card N ≤ ∑ v : N, T.degree v := by
      calc
        2 * Fintype.card N = ∑ _v : N, 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ v : N, T.degree v := Finset.sum_le_sum fun v _ => hGe2 v
    have hHandshake := SimpleGraph.sum_degrees_eq_twice_card_edges T
    have hTreeEdges := hT.card_edgeFinset
    omega
  rcases hExDeg1 with ⟨l, hlDeg⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hlDeg
  rcases hlDeg with ⟨p, hpSet⟩
  have hlp : T.Adj l p := by
    have hpMem : p ∈ T.neighborFinset l := by rw [hpSet]; exact Finset.mem_singleton_self p
    exact (SimpleGraph.mem_neighborFinset T l p).mp hpMem
  refine ⟨l, p, hlp, T.ne_of_adj hlp, fun q hq => ?_⟩
  have hqMem : q ∈ T.neighborFinset l := (SimpleGraph.mem_neighborFinset T l q).mpr hq
  rw [hpSet] at hqMem
  exact Finset.mem_singleton.mp hqMem

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    Fintype.card {a : α // a ≠ a₀} + 1 = Fintype.card α := by
  have hEq : Fintype.card {a : α // a ≠ a₀} = ((Finset.univ : Finset α).erase a₀).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨a, ha⟩ => ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩
        invFun := fun ⟨a, ha⟩ => ⟨a, (Finset.mem_erase.mp ha).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hEq, Finset.card_erase_add_one (Finset.mem_univ a₀), Finset.card_univ]

private lemma induce_compl_leaf_isTree {N : Type*} [Fintype N] [DecidableEq N]
    (T : SimpleGraph N) (hT : T.IsTree) {l p : N}
    (hlp : T.Adj l p) (hUniq : ∀ q : N, T.Adj l q → q = p) :
    (T.induce {t : N | t ≠ l}).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hpl : p ≠ l := (T.ne_of_adj hlp).symm
  have hConn : (T.induce {t : N | t ≠ l}).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨p, hpl⟩, ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨W⟩ := hT.1.preconnected p v
    let P := W.toPath
    have hNotMem : l ∉ P.1.support :=
      degree_one_not_mem_path_support hUniq P.1 P.2.support_nodup hpl hv
    have hAllS : ∀ x ∈ P.1.support, x ∈ ({t : N | t ≠ l} : Set N) :=
      fun x hx hEq => hNotMem (hEq ▸ hx)
    exact (P.1.induce {t : N | t ≠ l} hAllS).reachable
  refine ⟨hConn, ?_⟩
  let emb : Sym2 {t : N | t ≠ l} ↪ Sym2 N :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hEdgeEq : T.edgeFinset = insert s(l, p) ((T.induce {t : N | t ≠ l}).edgeFinset.map emb) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          Finset.mem_map]
        constructor
        · intro hab
          by_cases ha : a = l
          · subst ha
            have hbp : b = p := hUniq b hab
            subst hbp; exact Or.inl rfl
          · by_cases hb : b = l
            · subst hb
              have hap : a = p := hUniq a hab.symm
              subst hap; exact Or.inl Sym2.eq_swap
            · exact Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
        · rintro (hEqLP | ⟨e', he', hEqE⟩)
          · rcases Sym2.eq_iff.mp hEqLP with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hlp
            · exact hlp.symm
          · induction e' using Sym2.ind with
            | _ u' v' =>
                rw [SimpleGraph.mem_edgeSet] at he'
                change s(u'.1, v'.1) = s(a, b) at hEqE
                rcases Sym2.eq_iff.mp hEqE with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact he'
                · exact he'.symm
  have hNotInMap : s(l, p) ∉ (T.induce {t : N | t ≠ l}).edgeFinset.map emb := by
    intro hMem
    rcases Finset.mem_map.mp hMem with ⟨e', _, hEq⟩
    induction e' using Sym2.ind with
    | _ u' v' =>
        change s(u'.1, v'.1) = s(l, p) at hEq
        rcases Sym2.eq_iff.mp hEq with (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact u'.2 h1
        · exact v'.2 h2
  have hCardEdges : T.edgeFinset.card = (T.induce {t : N | t ≠ l}).edgeFinset.card + 1 := by
    rw [hEdgeEq, Finset.card_insert_of_notMem hNotInMap, Finset.card_map]
  have hTreeCard := hT.card_edgeFinset
  have hNodeCard : Fintype.card {t : N | t ≠ l} + 1 = Fintype.card N := card_subtype_ne l
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

/-- Delete a redundant degree-`1` leaf `l` with `D.bag l ⊆ D.bag p` from `D : TreeDecomposition k H`,
reducing `Fintype.card D.Node` by `1`. -/
private noncomputable def TreeDecomposition.dropRedundantLeaf {k : ℕ} {W : Type*}
    {H : SimpleGraph W} (D : TreeDecomposition k H) {l p : D.Node}
    (hlp : D.tree.Adj l p) (hUniq : ∀ q : D.Node, D.tree.Adj l q → q = p)
    (hSubBag : D.bag l ⊆ D.bag p) : TreeDecomposition k H := by
  classical
  have hpl : p ≠ l := (D.tree.ne_of_adj hlp).symm
  let S : Set D.Node := {t : D.Node | t ≠ l}
  let T' : SimpleGraph S := D.tree.induce S
  refine
    { Node := S
      tree := T'
      isTree := induce_compl_leaf_isTree D.tree D.isTree hlp hUniq
      bag := fun t' => D.bag t'.1
      vertex_mem := fun x => by
        obtain ⟨t, ht⟩ := D.vertex_mem x
        by_cases htl : t = l
        · exact ⟨⟨p, hpl⟩, hSubBag (htl ▸ ht)⟩
        · exact ⟨⟨t, htl⟩, ht⟩
      edge_mem := fun {u v} huv => by
        obtain ⟨t, hu, hv⟩ := D.edge_mem huv
        by_cases htl : t = l
        · exact ⟨⟨p, hpl⟩, hSubBag (htl ▸ hu), hSubBag (htl ▸ hv)⟩
        · exact ⟨⟨t, htl⟩, hu, hv⟩
      bag_connected := fun x => by
        obtain ⟨t₀, ht₀⟩ : ∃ t' : S, x ∈ D.bag t'.1 := by
          obtain ⟨t, ht⟩ := D.vertex_mem x
          by_cases htl : t = l
          · exact ⟨⟨p, hpl⟩, hSubBag (htl ▸ ht)⟩
          · exact ⟨⟨t, htl⟩, ht⟩
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨t₀, ht₀⟩, ?_⟩
        rintro ⟨⟨v, hvNe⟩, hxv⟩
        rcases t₀ with ⟨u, huNe⟩
        let Sx : Set D.Node := {t : D.Node | x ∈ D.bag t}
        obtain ⟨W₀⟩ := (D.bag_connected x).preconnected ⟨u, ht₀⟩ ⟨v, hxv⟩
        let P₀ := W₀.toPath
        let homT : D.tree.induce Sx →g D.tree := (SimpleGraph.Embedding.induce Sx).toHom
        have hMapNd : (P₀.1.map homT).support.Nodup := by
          rw [SimpleGraph.Walk.support_map]
          exact P₀.2.support_nodup.map Subtype.val_injective
        have hNotL : l ∉ (P₀.1.map homT).support :=
          degree_one_not_mem_path_support hUniq (P₀.1.map homT) hMapNd huNe hvNe
        have hSuppNe : ∀ q ∈ P₀.1.support, q.1 ≠ l := by
          intro q hq hEq
          apply hNotL
          rw [SimpleGraph.Walk.support_map]
          exact List.mem_map.mpr ⟨q, hq, hEq⟩
        have hLift : ∀ {a b : Sx} (w : (D.tree.induce Sx).Walk a b)
            (ha : a.1 ≠ l) (hb : b.1 ≠ l),
            (∀ q ∈ w.support, q.1 ≠ l) →
            (T'.induce {t' : S | x ∈ D.bag t'.1}).Reachable
              ⟨⟨a.1, ha⟩, a.2⟩ ⟨⟨b.1, hb⟩, b.2⟩ := by
          intro a b w
          induction w with
          | nil => intros; exact SimpleGraph.Reachable.refl _
          | cons hAdj wRest ih =>
              rename_i a₀ c₀ d₀
              intro ha₀ hd₀ hAll
              have hc₀ : c₀.1 ≠ l :=
                hAll c₀ (by simp [SimpleGraph.Walk.support_cons])
              have hStep : (T'.induce {t' : S | x ∈ D.bag t'.1}).Adj
                  ⟨⟨a₀.1, ha₀⟩, a₀.2⟩ ⟨⟨c₀.1, hc₀⟩, c₀.2⟩ := hAdj
              exact (SimpleGraph.Adj.reachable hStep).trans
                (ih hc₀ hd₀ fun q hq =>
                  hAll q (by simp [SimpleGraph.Walk.support_cons, hq]))
        exact hLift P₀.1 huNe hvNe hSuppNe
      width_le := fun t' => D.width_le t'.1 }

/-- Restrict a `TreeDecomposition k H` to `H.induce {x : W | x ≠ x₀}` by filtering `x₀` out of
every bag while keeping the decomposition tree unchanged. -/
private noncomputable def TreeDecomposition.eraseVertex {k : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (D : TreeDecomposition k H) (x₀ : W) :
    TreeDecomposition k (H.induce {x : W | x ≠ x₀}) where
  Node := D.Node
  tree := D.tree
  isTree := D.isTree
  bag := fun t => Finset.univ.filter (fun y : {x : W | x ≠ x₀} => y.1 ∈ D.bag t)
  vertex_mem := fun y => by
    obtain ⟨t, ht⟩ := D.vertex_mem y.1
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ht⟩⟩
  edge_mem := fun {u v} huv => by
    obtain ⟨t, hu, hv⟩ := D.edge_mem huv
    exact ⟨t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  bag_connected := fun y => by
    have hSetEq :
        {t : D.Node | y ∈ Finset.univ.filter (fun z : {x : W | x ≠ x₀} => z.1 ∈ D.bag t)} =
        {t : D.Node | y.1 ∈ D.bag t} := by
      ext t
      change y ∈ Finset.univ.filter _ ↔ y.1 ∈ D.bag t
      simp
    rw [hSetEq]
    exact D.bag_connected y.1
  width_le := fun t => by
    let emb : {x : W | x ≠ x₀} ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    let bag' := Finset.univ.filter (fun y : {x : W | x ≠ x₀} => y.1 ∈ D.bag t)
    have hSub : bag'.map emb ⊆ D.bag t := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact (Finset.mem_filter.mp hy).2
    calc
      bag'.card = (bag'.map emb).card := (Finset.card_map emb).symm
      _ ≤ (D.bag t).card := Finset.card_le_card hSub
      _ ≤ k + 1 := D.width_le t

/-! ## Bag-Weighted Colored Homomorphism Sums and Single-Vertex `k`-WL Elimination -/

private def ColoredGraph.induce {W : Type*} (H : ColoredGraph W) (S : Set W) :
    ColoredGraph S where
  graph := H.graph.induce S
  color := fun y => H.color y.1

private def IsColoredGraphHom {W V : Type*} (H : ColoredGraph W) (G : ColoredGraph V)
    (φ : W → V) : Prop :=
  (∀ {a b : W}, H.graph.Adj a b → G.graph.Adj (φ a) (φ b)) ∧
    (∀ x : W, G.color (φ x) = H.color x)

private noncomputable def evalWeights {k T : ℕ} {W V : Type*} [Fintype V]
    (G : ColoredGraph V) (L : List ((Fin k → W) × (ColoredKWLColor k T → ℕ)))
    (φ : W → V) : ℕ :=
  (L.map (fun p => p.2 (coloredKwlColor k G T (φ ∘ p.1)))).prod

open scoped Classical in
private noncomputable def weightedHomSum {k T : ℕ} {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V]
    (H : ColoredGraph W) (G : ColoredGraph V)
    (L : List ((Fin k → W) × (ColoredKWLColor k T → ℕ))) : ℕ :=
  ∑ φ : W → V, if IsColoredGraphHom H G φ then evalWeights G L φ else 0

open scoped Classical in
private lemma weightedHomSum_nil_eq_coloredHomCount {k : ℕ} {W V : Type*}
    [Fintype W] [DecidableEq W] [Fintype V]
    (H : ColoredGraph W) (G : ColoredGraph V) :
    weightedHomSum (k := k) (T := 0) H G [] = coloredHomCount H G := by
  unfold weightedHomSum evalWeights coloredHomCount
  simp only [List.map_nil, List.prod_nil, Finset.sum_boole]
  rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨φ, hφ⟩ =>
        let h := (Finset.mem_filter.mp hφ).2
        ⟨⟨φ, fun hab => h.1 hab⟩, h.2⟩
      invFun := fun ⟨φ, hcol⟩ =>
        ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun h => φ.map_rel h, hcol⟩⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private def extendFn {W V : Type*} [DecidableEq W] (x₀ : W)
    (φ' : {x : W | x ≠ x₀} → V) (z : V) (x : W) : V :=
  if hx : x = x₀ then z else φ' ⟨x, hx⟩

private lemma isColoredGraphHom_extendFn_iff {W V : Type*} [DecidableEq W]
    (H : ColoredGraph W) (G : ColoredGraph V) (x₀ : W)
    (φ' : {x : W | x ≠ x₀} → V) (z : V) :
    IsColoredGraphHom H G (extendFn x₀ φ' z) ↔
      IsColoredGraphHom (H.induce {x : W | x ≠ x₀}) G φ' ∧
        (G.color z = H.color x₀ ∧
          ∀ y : {x : W | x ≠ x₀}, H.graph.Adj x₀ y.1 → G.graph.Adj (φ' y) z) := by
  constructor
  · rintro ⟨hAdj, hCol⟩
    refine ⟨⟨fun {y₁ y₂} hy => ?_, fun y => ?_⟩, ⟨?_, fun y hy => ?_⟩⟩
    · have h : G.graph.Adj (extendFn x₀ φ' z y₁.1) (extendFn x₀ φ' z y₂.1) := hAdj hy
      have hy1 : y₁.1 ≠ x₀ := y₁.2
      have hy2 : y₂.1 ≠ x₀ := y₂.2
      simp only [extendFn, hy1, hy2, ↓reduceDIte] at h
      exact h
    · have h := hCol y.1
      have hy : y.1 ≠ x₀ := y.2
      simp only [extendFn, hy, ↓reduceDIte] at h
      exact h
    · have h := hCol x₀
      simp only [extendFn, ↓reduceDIte] at h
      exact h
    · have h : G.graph.Adj (extendFn x₀ φ' z x₀) (extendFn x₀ φ' z y.1) := hAdj hy
      have hyNe : y.1 ≠ x₀ := y.2
      simp only [extendFn, hyNe, ↓reduceDIte] at h
      exact h.symm
  · rintro ⟨⟨hHom', hCol'⟩, ⟨hColZ, hExt⟩⟩
    refine ⟨fun {a b} hab => ?_, fun x => ?_⟩
    · by_cases ha : a = x₀
      · by_cases hb : b = x₀
        · rw [ha, hb] at hab
          exact False.elim (H.graph.loopless.irrefl x₀ hab)
        · rw [ha] at hab ⊢
          simp only [extendFn, hb, ↓reduceDIte]
          exact (hExt ⟨b, hb⟩ hab).symm
      · by_cases hb : b = x₀
        · rw [hb] at hab ⊢
          simp only [extendFn, ha, ↓reduceDIte]
          exact hExt ⟨a, ha⟩ hab.symm
        · simp only [extendFn, ha, hb, ↓reduceDIte]
          exact hHom' hab
    · by_cases hx : x = x₀
      · subst hx; simp [extendFn, hColZ]
      · simp [extendFn, hx]; exact hCol' ⟨x, hx⟩

open scoped Classical in
private lemma weightedHomSum_split_vertex {k T : ℕ} {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W]
    (H : ColoredGraph W) (G : ColoredGraph V)
    (L : List ((Fin k → W) × (ColoredKWLColor k T → ℕ))) (x₀ : W) :
    weightedHomSum H G L =
      ∑ φ' : {x : W | x ≠ x₀} → V,
        if IsColoredGraphHom (H.induce {x : W | x ≠ x₀}) G φ' then
          ∑ z : V,
            if G.color z = H.color x₀ ∧
                ∀ y : {x : W | x ≠ x₀}, H.graph.Adj x₀ y.1 → G.graph.Adj (φ' y) z then
              evalWeights G L (extendFn x₀ φ' z)
            else 0
        else 0 := by
  let W' := {x : W | x ≠ x₀}
  unfold weightedHomSum
  let equivFn : ((W' → V) × V) ≃ (W → V) :=
    { toFun := fun p => extendFn x₀ p.1 p.2
      invFun := fun φ => (fun y => φ y.1, φ x₀)
      left_inv := fun ⟨φ', z⟩ => by
        apply Prod.ext
        · funext y
          have hyNe : y.1 ≠ x₀ := y.2
          simp [extendFn, hyNe]
        · simp [extendFn]
      right_inv := fun φ => by
        funext x
        by_cases hx : x = x₀
        · subst hx; simp [extendFn]
        · simp [extendFn, hx] }
  rw [← Fintype.sum_equiv equivFn
    (fun p : (W' → V) × V =>
      if IsColoredGraphHom H G (extendFn x₀ p.1 p.2) then
        evalWeights G L (extendFn x₀ p.1 p.2) else 0)
    (fun φ : W → V =>
      if IsColoredGraphHom H G φ then evalWeights G L φ else 0)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun φ' _ => ?_
  by_cases hHom' : IsColoredGraphHom (H.induce {x : W | x ≠ x₀}) G φ'
  · simp only [hHom', ↓reduceIte]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hIff := isColoredGraphHom_extendFn_iff H G x₀ φ' z
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hIff.mp h1).2)
    · exact False.elim (h1 (hIff.mpr ⟨hHom', h2⟩))
    · rfl
  · simp only [hHom', ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hIff := isColoredGraphHom_extendFn_iff H G x₀ φ' z
    have hNotTot : ¬ IsColoredGraphHom H G (extendFn x₀ φ' z) := fun h => hHom' (hIff.mp h).1
    simp only [hNotTot, ↓reduceIte]

private lemma list_prod_map_eq_filter_mul {α : Type*} (L : List α)
    (p : α → Bool) (val : α → ℕ) :
    (L.map val).prod =
      ((L.filter p).map val).prod * ((L.filter (fun a => !p a)).map val).prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, List.filter_cons, ih]
      cases p a <;> simp [Nat.mul_left_comm, Nat.mul_assoc]

/-- Pigeonhole coordinate-shuffling representation: if `π : Fin k → W'` covers `B'` (`1 ≤ k`) and
`τ : Fin k → W` takes the value `x₀` at least once while all its other values lie in `B'`, then
there exist `j₀ : Fin k` and `σ : Fin k → Fin k` (independent of `V, φ', z`) such that
`(extendFn x₀ φ' z) ∘ τ = (Function.update (φ' ∘ π) j₀ z) ∘ σ`. -/
private lemma exists_shuffle_for_drop_tuple {k : ℕ} (hk : 1 ≤ k)
    {W : Type*} [DecidableEq W] (x₀ : W)
    (B' : Finset {x : W | x ≠ x₀})
    (π : Fin k → {x : W | x ≠ x₀})
    (hπSurj : ∀ y ∈ B', ∃ i : Fin k, π i = y)
    (τ : Fin k → W)
    (hHasX₀ : ∃ i₀ : Fin k, τ i₀ = x₀)
    (hInB : ∀ (i : Fin k) (hne : τ i ≠ x₀), (⟨τ i, hne⟩ : {x : W | x ≠ x₀}) ∈ B') :
    ∃ (j₀ : Fin k) (σ : Fin k → Fin k),
      ∀ {V : Type*} (φ' : {x : W | x ≠ x₀} → V) (z : V),
        (extendFn x₀ φ' z) ∘ τ = (Function.update (φ' ∘ π) j₀ z) ∘ σ := by
  classical
  let W' := {x : W | x ≠ x₀}
  rcases hHasX₀ with ⟨i₀, hi₀⟩
  let sec : W' → Fin k := fun y =>
    if hy : y ∈ B' then (hπSurj y hy).choose else ⟨0, hk⟩
  have hSec : ∀ y ∈ B', π (sec y) = y := by
    intro y hy
    simp only [sec, hy, ↓reduceDIte]
    exact (hπSurj y hy).choose_spec
  let mapIdx : Fin k → Fin k := fun i =>
    if hne : τ i ≠ x₀ then sec ⟨τ i, hne⟩ else ⟨0, hk⟩
  let Used : Finset (Fin k) := ((Finset.univ : Finset (Fin k)).erase i₀).image mapIdx
  have hUsedLt : Used.card < (Finset.univ : Finset (Fin k)).card := by
    calc
      Used.card ≤ ((Finset.univ : Finset (Fin k)).erase i₀).card := Finset.card_image_le
      _ < (Finset.univ : Finset (Fin k)).card :=
        Finset.card_erase_lt_of_mem (Finset.mem_univ i₀)
  have hComplNe : ((Finset.univ : Finset (Fin k)) \ Used).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hUsedLt (Finset.card_le_card hEmp))
  obtain ⟨j₀, hj₀Mem⟩ := hComplNe
  have hj₀NotUsed : j₀ ∉ Used := (Finset.mem_sdiff.mp hj₀Mem).2
  let σ : Fin k → Fin k := fun i =>
    if hne : τ i ≠ x₀ then sec ⟨τ i, hne⟩ else j₀
  refine ⟨j₀, σ, fun {V} φ' z => ?_⟩
  funext i
  dsimp only [Function.comp_apply, σ]
  by_cases hEqX₀ : τ i = x₀
  · simp only [extendFn, hEqX₀, ne_eq, not_true_eq_false, ↓reduceDIte, Function.update_self]
  · simp only [hEqX₀, ne_eq, not_false_eq_true, ↓reduceDIte]
    have hiNe : i ≠ i₀ := fun hEq => hEqX₀ (hEq ▸ hi₀)
    have hSecInUsed : sec ⟨τ i, hEqX₀⟩ ∈ Used := by
      refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hiNe, Finset.mem_univ i⟩, ?_⟩
      simp [mapIdx, hEqX₀]
    have hSecNeJ₀ : sec ⟨τ i, hEqX₀⟩ ≠ j₀ := fun hEq => hj₀NotUsed (hEq ▸ hSecInUsed)
    rw [Function.update_of_ne hSecNeJ₀]
    dsimp only [Function.comp_apply]
    rw [hSec ⟨τ i, hEqX₀⟩ (hInB i hEqX₀)]
    simp only [extendFn, hEqX₀, ↓reduceDIte]

/-! ## Unified Unique-Bag Vertex Elimination Step (`Type 0` Target Graphs) -/

open scoped Classical in
private lemma eliminate_unique_bag_vertex {k T : ℕ} (hk : 1 ≤ k)
    {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {G₁ : ColoredGraph V₁} {G₂ : ColoredGraph V₂}
    (hind : ¬ coloredKwlDistinguishable k G₁ G₂)
    {W : Type*} [Fintype W] [DecidableEq W] (H : ColoredGraph W)
    (D : TreeDecomposition k H.graph)
    (L : List ((Fin k → W) × (ColoredKWLColor k T → ℕ)))
    (hL : ∀ p ∈ L, ∃ t : D.Node, ∀ i : Fin k, p.1 i ∈ D.bag t)
    (l : D.Node) (x₀ : W) (_hx₀ : x₀ ∈ D.bag l)
    (hOnlyL : ∀ t : D.Node, t ≠ l → x₀ ∉ D.bag t)
    (ih : ∀ (T' : ℕ)
      (L' : List ((Fin k → {x : W | x ≠ x₀}) × (ColoredKWLColor k T' → ℕ))),
      (∀ p ∈ L', ∃ t : (D.eraseVertex x₀).Node, ∀ i : Fin k, p.1 i ∈ (D.eraseVertex x₀).bag t) →
      weightedHomSum (H.induce {x : W | x ≠ x₀}) G₁ L' =
        weightedHomSum (H.induce {x : W | x ≠ x₀}) G₂ L') :
    weightedHomSum H G₁ L = weightedHomSum H G₂ L := by
  let W' := {x : W | x ≠ x₀}
  let H' : ColoredGraph W' := H.induce {x : W | x ≠ x₀}
  let D' : TreeDecomposition k H'.graph := D.eraseVertex x₀
  let B' : Finset W' := D'.bag l
  have hNbrInB' : ∀ y : W', H.graph.Adj x₀ y.1 → y ∈ B' := by
    intro y hy
    obtain ⟨t, hxt, hyt⟩ := D.edge_mem hy
    have htl : t = l := by_contra fun hne => hOnlyL t hne hxt
    subst htl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyt⟩
  have hCardB'LeK : B'.card ≤ k := by
    let emb : W' ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSub : insert x₀ (B'.map emb) ⊆ D.bag l := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hInMap
      · exact _hx₀
      · rcases Finset.mem_map.mp hInMap with ⟨y, hy, rfl⟩
        exact (Finset.mem_filter.mp hy).2
    have hNotInMap : x₀ ∉ B'.map emb := by
      intro hMem
      rcases Finset.mem_map.mp hMem with ⟨y, _, hEq⟩
      exact y.2 hEq
    have hLe := le_trans (Finset.card_le_card hSub) (D.width_le l)
    rw [Finset.card_insert_of_notMem hNotInMap, Finset.card_map] at hLe
    omega
  let keepPred : ((Fin k → W) × (ColoredKWLColor k T → ℕ)) → Bool :=
    fun p => decide (∀ i : Fin k, p.1 i ≠ x₀)
  let L_keep := L.filter keepPred
  let L_drop := L.filter (fun p => !keepPred p)
  let restrictKeep : {p // p ∈ L_keep} → ((Fin k → W') × (ColoredKWLColor k T → ℕ)) :=
    fun ⟨p, hp⟩ =>
      have hAllNe : ∀ i : Fin k, p.1 i ≠ x₀ :=
        of_decide_eq_true (List.mem_filter.mp hp).2
      (fun i => ⟨p.1 i, hAllNe i⟩, p.2)
  let L_keep' : List ((Fin k → W') × (ColoredKWLColor k T → ℕ)) :=
    L_keep.attach.map restrictKeep
  have hL_keep'_bag : ∀ q ∈ L_keep', ∃ t : D'.Node, ∀ i : Fin k, q.1 i ∈ D'.bag t := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨⟨p, hp⟩, _, rfl⟩
    obtain ⟨t, ht⟩ := hL p (List.mem_filter.mp hp).1
    exact ⟨t, fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht i⟩⟩
  have hKeepEval : ∀ {V : Type} [Fintype V] (G : ColoredGraph V) (φ' : W' → V) (z : V),
      ((L_keep.map (fun p => p.2 (coloredKwlColor k G T ((extendFn x₀ φ' z) ∘ p.1)))).prod) =
        evalWeights G L_keep' φ' := by
    intro V _ G φ' z
    unfold evalWeights
    dsimp only [L_keep']
    rw [List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val (l := L_keep), List.map_map]
    congr 1
    refine List.map_congr_left fun ⟨p, hp⟩ _ => ?_
    dsimp only [Function.comp_apply, restrictKeep]
    have hAllNe : ∀ i : Fin k, p.1 i ≠ x₀ :=
      of_decide_eq_true (List.mem_filter.mp hp).2
    have hComp : (extendFn x₀ φ' z) ∘ p.1 = φ' ∘ (fun i => ⟨p.1 i, hAllNe i⟩) := by
      funext i
      have hiNe : p.1 i ≠ x₀ := hAllNe i
      simp only [Function.comp_apply, extendFn, hiNe, ↓reduceDIte]
    rw [hComp]
  have hDropInfo : ∀ p ∈ L_drop,
      (∃ i₀ : Fin k, p.1 i₀ = x₀) ∧ (∀ i : Fin k, p.1 i ∈ D.bag l) := by
    intro p hp
    have hpInL : p ∈ L := (List.mem_filter.mp hp).1
    have hNotAll : ¬ ∀ i : Fin k, p.1 i ≠ x₀ := by
      have hB : (!keepPred p) = true := (List.mem_filter.mp hp).2
      dsimp [keepPred] at hB
      intro hAll
      have hT : decide (∀ i : Fin k, p.1 i ≠ x₀) = true := decide_eq_true hAll
      rw [hT] at hB; simp at hB
    push Not at hNotAll
    rcases hNotAll with ⟨i₀, hi₀⟩
    obtain ⟨t, ht⟩ := hL p hpInL
    have htl : t = l := by_contra fun hne => hOnlyL t hne (hi₀ ▸ ht i₀)
    subst htl
    exact ⟨⟨i₀, hi₀⟩, ht⟩
  by_cases hB'Empty : B' = ∅
  · have hNoNbr : ∀ y : W', ¬ H.graph.Adj x₀ y.1 := by
      intro y hy
      have hIn := hNbrInB' y hy
      rw [hB'Empty] at hIn; simp at hIn
    have hDropConst : ∀ p ∈ L_drop, p.1 = (fun _ : Fin k => x₀) := by
      intro p hp
      funext i
      by_contra hne
      have hIn : (⟨p.1 i, hne⟩ : W') ∈ B' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hDropInfo p hp).2 i⟩
      rw [hB'Empty] at hIn; simp at hIn
    let F_diag : ColoredKWLColor k T → ℕ :=
      fun c =>
        if (coloredKwlBase c).1 ⟨0, hk⟩ = H.color x₀ then
          (L_drop.map (fun p => p.2 c)).prod
        else 0
    have hFactor : ∀ {V : Type} [Fintype V] (G : ColoredGraph V),
        weightedHomSum H G L =
          weightedHomSum H' G L_keep' *
            (∑ z : V, F_diag (coloredKwlColor k G T (fun _ => z))) := by
      intro V _ G
      rw [weightedHomSum_split_vertex H G L x₀]
      have hInner : ∀ φ' : W' → V,
          (∑ z : V,
            if G.color z = H.color x₀ ∧
                ∀ y : W', H.graph.Adj x₀ y.1 → G.graph.Adj (φ' y) z then
              evalWeights G L (extendFn x₀ φ' z)
            else 0) =
          evalWeights G L_keep' φ' *
            (∑ z : V, F_diag (coloredKwlColor k G T (fun _ => z))) := by
        intro φ'
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hVac : ∀ y : W', H.graph.Adj x₀ y.1 → G.graph.Adj (φ' y) z :=
          fun y hy => False.elim (hNoNbr y hy)
        have hColBase :
            (coloredKwlBase (coloredKwlColor k G T (fun _ => z))).1 ⟨0, hk⟩ = G.color z := by
          rw [coloredKwlBase_coloredKwlColor]; rfl
        dsimp only [F_diag]
        rw [hColBase]
        by_cases hCol : G.color z = H.color x₀
        · simp only [hCol, ↓reduceIte]
          split_ifs with h1
          swap
          · exact False.elim (h1 ⟨trivial, hVac⟩)
          unfold evalWeights
          rw [list_prod_map_eq_filter_mul L keepPred
            (fun p => p.2 (coloredKwlColor k G T ((extendFn x₀ φ' z) ∘ p.1)))]
          change ((L_keep.map _).prod) * ((L_drop.map _).prod) =
            evalWeights G L_keep' φ' * _
          rw [hKeepEval G φ' z]
          congr 1
          congr 1
          refine List.map_congr_left fun p hp => ?_
          have hEqX₀ : p.1 = (fun _ : Fin k => x₀) := hDropConst p hp
          have hComp : (extendFn x₀ φ' z) ∘ p.1 = (fun _ : Fin k => z) := by
            rw [hEqX₀]; funext _; simp [extendFn]
          rw [hComp]
        · simp [hCol]
      unfold weightedHomSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ' _ => ?_
      split_ifs with hHom'
      · exact hInner φ'
      · simp
    rw [hFactor G₁, hFactor G₂, ih T L_keep' hL_keep'_bag,
      sum_constTuple_coloredKwlColor_eq hk hind T F_diag]
  · have hB'Ne : B'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB'Empty
    obtain ⟨y₀, hy₀⟩ := hB'Ne
    let eB : B' ≃ Fin B'.card := (Fintype.equivFin B').trans (finCongr (Fintype.card_coe B'))
    let π : Fin k → W' := fun i =>
      if hi : i.val < B'.card then (eB.symm ⟨i.val, hi⟩).1 else y₀
    have hπInB' : ∀ i : Fin k, π i ∈ B' := by
      intro i; dsimp [π]
      split_ifs with hi
      · exact (eB.symm ⟨i.val, hi⟩).2
      · exact hy₀
    have hπSurj : ∀ y ∈ B', ∃ i : Fin k, π i = y := by
      intro y hy
      let idx := eB ⟨y, hy⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hCardB'LeK⟩, ?_⟩
      dsimp [π]
      simp only [idx.isLt]
      have hSub : eB.symm ⟨idx.val, idx.isLt⟩ = ⟨y, hy⟩ := eB.symm_apply_apply ⟨y, hy⟩
      exact congrArg Subtype.val hSub
    have hDropShuffle : ∀ p ∈ L_drop,
        ∃ (j₀ : Fin k) (σ : Fin k → Fin k),
          ∀ {V : Type} (φ' : W' → V) (z : V),
            (extendFn x₀ φ' z) ∘ p.1 = (Function.update (φ' ∘ π) j₀ z) ∘ σ := by
      intro p hp
      obtain ⟨j₀, σ, hEq⟩ := exists_shuffle_for_drop_tuple hk x₀ B' π hπSurj p.1
        (hDropInfo p hp).1
        (fun i hne => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hDropInfo p hp).2 i⟩)
      exact ⟨j₀, σ, fun φ' z => hEq φ' z⟩
    let jDrop : (p : (Fin k → W) × (ColoredKWLColor k T → ℕ)) → (hp : p ∈ L_drop) → Fin k :=
      fun p hp => (hDropShuffle p hp).choose
    let σDrop : (p : (Fin k → W) × (ColoredKWLColor k T → ℕ)) → (hp : p ∈ L_drop) →
        (Fin k → Fin k) :=
      fun p hp => (hDropShuffle p hp).choose_spec.choose
    have hDropShuffleEq : ∀ (p : (Fin k → W) × (ColoredKWLColor k T → ℕ)) (hp : p ∈ L_drop)
        {V : Type} (φ' : W' → V) (z : V),
        (extendFn x₀ φ' z) ∘ p.1 =
          (Function.update (φ' ∘ π) (jDrop p hp) z) ∘ (σDrop p hp) :=
      fun p hp => (hDropShuffle p hp).choose_spec.choose_spec
    let gTerm : (ColoredExtAtp k × (Fin k → ColoredKWLColor k T)) → ℕ :=
      fun q =>
        if q.1.1 = H.color x₀ ∧
            ∀ i : Fin k, H.graph.Adj x₀ (π i).1 → (q.1.2 i).2 = true then
          (L_drop.attach.map (fun x =>
            x.1.2 (shuffleColoredKWL T (σDrop x.1 x.2) (q.2 (jDrop x.1 x.2))))).prod
        else 0
    let f_new : ColoredKWLColor k (T + 1) → ℕ := fun c => (c.2.map gTerm).sum
    let L_keep_lift : List ((Fin k → W') × (ColoredKWLColor k (T + 1) → ℕ)) :=
      L_keep'.map (fun q => (q.1, fun c : ColoredKWLColor k (T + 1) => q.2 c.1))
    let L_next : List ((Fin k → W') × (ColoredKWLColor k (T + 1) → ℕ)) :=
      (π, f_new) :: L_keep_lift
    have hL_next_bag : ∀ q ∈ L_next, ∃ t : D'.Node, ∀ i : Fin k, q.1 i ∈ D'.bag t := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hInLift
      · exact ⟨l, hπInB'⟩
      · rcases List.mem_map.mp hInLift with ⟨q₀, hq₀, rfl⟩
        exact hL_keep'_bag q₀ hq₀
    have hCollapse : ∀ {V : Type} [Fintype V] (G : ColoredGraph V),
        weightedHomSum H G L = weightedHomSum H' G L_next := by
      intro V _ G
      rw [weightedHomSum_split_vertex H G L x₀]
      have hInner : ∀ φ' : W' → V,
          (∑ z : V,
            if G.color z = H.color x₀ ∧
                ∀ y : W', H.graph.Adj x₀ y.1 → G.graph.Adj (φ' y) z then
              evalWeights G L (extendFn x₀ φ' z)
            else 0) =
          evalWeights G L_next φ' := by
        intro φ'
        have hKeepLift : evalWeights G L_keep_lift φ' = evalWeights G L_keep' φ' := by
          unfold evalWeights
          dsimp only [L_keep_lift]
          rw [List.map_map]
          rfl
        have hNextSplit : evalWeights G L_next φ' =
            evalWeights G L_keep' φ' * f_new (coloredKwlColor k G (T + 1) (φ' ∘ π)) := by
          unfold evalWeights at hKeepLift ⊢
          dsimp only [L_next]
          rw [List.map_cons, List.prod_cons, hKeepLift, mul_comm]
        rw [hNextSplit]
        have hFnewSum : f_new (coloredKwlColor k G (T + 1) (φ' ∘ π)) =
            ∑ z : V,
              gTerm (coloredExtAtp G (φ' ∘ π) z,
                fun j => coloredKwlColor k G T (Function.update (φ' ∘ π) j z)) := by
          dsimp only [f_new, coloredKwlColor]
          rw [Multiset.map_map]
          rfl
        rw [hFnewSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hAdjIff :
            (G.color z = H.color x₀ ∧
              ∀ y : W', H.graph.Adj x₀ y.1 → G.graph.Adj (φ' y) z) ↔
            ((coloredExtAtp G (φ' ∘ π) z).1 = H.color x₀ ∧
              ∀ i : Fin k, H.graph.Adj x₀ (π i).1 →
                ((coloredExtAtp G (φ' ∘ π) z).2 i).2 = true) := by
          refine and_congr Iff.rfl ?_
          constructor
          · intro hAll i hi
            have hG := hAll (π i) hi
            unfold coloredExtAtp extAtp
            simpa using hG
          · intro hAll y hy
            obtain ⟨i, rfl⟩ := hπSurj y (hNbrInB' y hy)
            have hi := hAll i hy
            unfold coloredExtAtp extAtp at hi
            simpa using hi
        dsimp only [gTerm]
        split_ifs with hExt hExtI hExtI
        · unfold evalWeights
          rw [list_prod_map_eq_filter_mul L keepPred
            (fun p => p.2 (coloredKwlColor k G T ((extendFn x₀ φ' z) ∘ p.1)))]
          change ((L_keep.map _).prod) * ((L_drop.map _).prod) =
            evalWeights G L_keep' φ' * _
          rw [hKeepEval G φ' z]
          congr 1
          conv_lhs => rw [← List.attach_map_subtype_val (l := L_drop), List.map_map]
          congr 1
          refine List.map_congr_left fun ⟨p, hp⟩ _ => ?_
          dsimp only [Function.comp_apply]
          rw [hDropShuffleEq p hp φ' z, ← shuffleColoredKWL_coloredKwlColor]
        · exact False.elim (hExtI (hAdjIff.mp hExt))
        · exact False.elim (hExt (hAdjIff.mpr hExtI))
        · simp
      unfold weightedHomSum
      refine Finset.sum_congr rfl fun φ' _ => ?_
      split_ifs with hHom'
      · exact hInner φ'
      · rfl
    rw [hCollapse G₁, hCollapse G₂]
    exact ih (T + 1) L_next hL_next_bag

/-! ## Main Well-Founded Induction and Universe-Polymorphic Soundness Theorems -/

open scoped Classical in
private lemma weightedHomSum_eq_one_of_isEmpty {k T : ℕ}
    {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] (hEmptyW : IsEmpty W)
    (H : ColoredGraph W) (G : ColoredGraph V) :
    weightedHomSum (k := k) (T := T) H G [] = 1 := by
  unfold weightedHomSum evalWeights
  have hAllHom : ∀ φ : W → V, IsColoredGraphHom H G φ :=
    fun _ => ⟨fun {a _} _ => False.elim (hEmptyW.false a),
      fun x => False.elim (hEmptyW.false x)⟩
  have : Unique (W → V) := Pi.uniqueOfIsEmpty _
  simp only [hAllHom, ↓reduceIte, List.map_nil, List.prod_nil, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  exact Fintype.card_unique

private lemma weightedHomSum_eq_aux {k : ℕ} (hk : 1 ≤ k)
    {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {G₁ : ColoredGraph V₁} {G₂ : ColoredGraph V₂}
    (hind : ¬ coloredKwlDistinguishable k G₁ G₂) :
    ∀ (M : ℕ)
      {W : Type*} [Fintype W] [DecidableEq W] (H : ColoredGraph W)
      (D : TreeDecomposition k H.graph)
      (_hM : Fintype.card W + Fintype.card D.Node = M)
      {T : ℕ} (L : List ((Fin k → W) × (ColoredKWLColor k T → ℕ)))
      (_hL : ∀ p ∈ L, ∃ t : D.Node, ∀ i : Fin k, p.1 i ∈ D.bag t),
      weightedHomSum H G₁ L = weightedHomSum H G₂ L := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
      intro W _ _ H D hM T L hL
      classical
      by_cases hW0 : Fintype.card W = 0
      · have hEmptyW : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
        have hLnil : L = [] := by
          cases L with
          | nil => rfl
          | cons p _ => exact False.elim (hEmptyW.false (p.1 ⟨0, hk⟩))
        subst hLnil
        rw [weightedHomSum_eq_one_of_isEmpty hEmptyW H G₁,
          weightedHomSum_eq_one_of_isEmpty hEmptyW H G₂]
      · have hWPos : 1 ≤ Fintype.card W := Nat.pos_of_ne_zero hW0
        by_cases hNodeGe2 : 2 ≤ Fintype.card D.Node
        · obtain ⟨l, p, hlp, _, hUniq⟩ := exists_leaf_of_isTree D.tree D.isTree hNodeGe2
          by_cases hAllElsewhere : ∀ x ∈ D.bag l, ∃ t : D.Node, t ≠ l ∧ x ∈ D.bag t
          · have hSubBag : D.bag l ⊆ D.bag p := by
              intro x hxl
              obtain ⟨t, htl, hxt⟩ := hAllElsewhere x hxl
              obtain ⟨W₀⟩ := (D.bag_connected x).preconnected ⟨l, hxl⟩ ⟨t, hxt⟩
              cases W₀ with
              | nil => exact False.elim (htl.symm rfl)
              | cons hAdj _ =>
                  rename_i q _
                  have hqp : q.1 = p := hUniq q.1 hAdj
                  exact hqp ▸ q.2
            let D' := D.dropRedundantLeaf hlp hUniq hSubBag
            have hNodeCard : Fintype.card D'.Node + 1 = Fintype.card D.Node :=
              card_subtype_ne l
            have hLtM : Fintype.card W + Fintype.card D'.Node < M := by omega
            have hpl : p ≠ l := (D.tree.ne_of_adj hlp).symm
            have hL' : ∀ q ∈ L, ∃ t' : D'.Node, ∀ i : Fin k, q.1 i ∈ D'.bag t' := by
              intro q hq
              obtain ⟨t, ht⟩ := hL q hq
              by_cases htl : t = l
              · exact ⟨⟨p, hpl⟩, fun i => hSubBag (htl ▸ ht i)⟩
              · exact ⟨⟨t, htl⟩, ht⟩
            exact ih (Fintype.card W + Fintype.card D'.Node) hLtM H D' rfl L hL'
          · push Not at hAllElsewhere
            rcases hAllElsewhere with ⟨x₀, hx₀, hOnlyL⟩
            have hCardW' : Fintype.card {x : W | x ≠ x₀} + 1 = Fintype.card W :=
              card_subtype_ne x₀
            let D' := D.eraseVertex x₀
            have hD'Node : Fintype.card D'.Node = Fintype.card D.Node := rfl
            have hLtM : Fintype.card {x : W | x ≠ x₀} + Fintype.card D'.Node < M := by omega
            exact eliminate_unique_bag_vertex hk hind H D L hL l x₀ hx₀ hOnlyL
              (fun T' L' hL' =>
                ih (Fintype.card {x : W | x ≠ x₀} + Fintype.card D'.Node)
                  hLtM (H.induce {x : W | x ≠ x₀}) D' rfl L' hL')
        · obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hWPos
          obtain ⟨l, hx₀⟩ := D.vertex_mem x₀
          have hOnlyL : ∀ t : D.Node, t ≠ l → x₀ ∉ D.bag t := by
            intro t htl
            have hCard1 : Fintype.card D.Node ≤ 1 := by omega
            have hSub : Subsingleton D.Node := Fintype.card_le_one_iff_subsingleton.mp hCard1
            exact False.elim (htl (hSub.elim t l))
          have hCardW' : Fintype.card {x : W | x ≠ x₀} + 1 = Fintype.card W :=
            card_subtype_ne x₀
          let D' := D.eraseVertex x₀
          have hD'Node : Fintype.card D'.Node = Fintype.card D.Node := rfl
          have hLtM : Fintype.card {x : W | x ≠ x₀} + Fintype.card D'.Node < M := by omega
          exact eliminate_unique_bag_vertex hk hind H D L hL l x₀ hx₀ hOnlyL
            (fun T' L' hL' =>
              ih (Fintype.card {x : W | x ≠ x₀} + Fintype.card D'.Node)
                hLtM (H.induce {x : W | x ≠ x₀}) D' rfl L' hL')

private lemma coloredHomCount_congr_iso_right {W V V' : Type*}
    [Fintype W] [Fintype V] [Fintype V']
    (H : ColoredGraph W) {G : ColoredGraph V} {G' : ColoredGraph V'}
    (iso : G.graph ≃g G'.graph) (hcol : ∀ x : V, G'.color (iso x) = G.color x) :
    coloredHomCount H G = coloredHomCount H G' := by
  unfold coloredHomCount
  exact Nat.card_congr
    { toFun := fun ⟨φ, hφ⟩ =>
        ⟨iso.toHom.comp φ, fun u => by
          change G'.color (iso (φ u)) = H.color u
          rw [hcol (φ u), hφ u]⟩
      invFun := fun ⟨ψ, hψ⟩ =>
        ⟨iso.symm.toHom.comp ψ, fun u => by
          change G.color (iso.symm (ψ u)) = H.color u
          rw [← hcol (iso.symm (ψ u)), iso.apply_symm_apply, hψ u]⟩
      left_inv := fun ⟨φ, _⟩ => by ext x; exact iso.symm_apply_apply (φ x)
      right_inv := fun ⟨ψ, _⟩ => by ext x; exact iso.apply_symm_apply (ψ x) }

private lemma coloredKwlColor_card_congr_iso {k T : ℕ} {V V' : Type*} [Fintype V] [Fintype V']
    {G : ColoredGraph V} {G' : ColoredGraph V'} (iso : G.graph ≃g G'.graph)
    (hcol : ∀ x : V, G'.color (iso x) = G.color x) (c : ColoredKWLColor k T) :
    by
      classical
      exact (Finset.univ.filter (fun u : Fin k → V => coloredKwlColor k G T u = c)).card =
        (Finset.univ.filter (fun u' : Fin k → V' => coloredKwlColor k G' T u' = c)).card := by
  classical
  let eTuple : (Fin k → V) ≃ (Fin k → V') := Equiv.arrowCongr (Equiv.refl (Fin k)) iso.toEquiv
  have hMap : Finset.univ.filter (fun u' : Fin k → V' => coloredKwlColor k G' T u' = c) =
      (Finset.univ.filter (fun u : Fin k → V => coloredKwlColor k G T u = c)).map
        eTuple.toEmbedding := by
    ext u'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hu'
      refine ⟨eTuple.symm u', ?_, eTuple.apply_symm_apply u'⟩
      have hComp : iso ∘ (eTuple.symm u') = u' := by
        funext i; exact iso.toEquiv.apply_symm_apply (u' i)
      rw [← coloredKwlColor_iso_eq G G' iso hcol T (eTuple.symm u'), hComp]
      exact hu'
    · rintro ⟨u, hu, rfl⟩
      have hComp : eTuple u = iso ∘ u := rfl
      rw [hComp, coloredKwlColor_iso_eq G G' iso hcol T u]
      exact hu
  rw [hMap, Finset.card_map]

/-- Soundness of bounded-treewidth colored homomorphism counts (`k ≥ 1`):
`k`-WL-indistinguishable vertex-colored finite simple graphs admit equal color-preserving
homomorphism counts from every vertex-colored finite simple graph of treewidth at most `k`. -/
theorem coloredHomCount_eq_of_not_coloredKwlDistinguishable {k : ℕ} (hk : 1 ≤ k)
    {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂] [Fintype W]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) (H : ColoredGraph W)
    (htw : HasTreewidthAtMost k H.graph)
    (hind : ¬ coloredKwlDistinguishable k G₁ G₂) :
    coloredHomCount H G₁ = coloredHomCount H G₂ := by
  classical
  let e₁ : V₁ ≃ Fin (Fintype.card V₁) := Fintype.equivFin V₁
  let e₂ : V₂ ≃ Fin (Fintype.card V₂) := Fintype.equivFin V₂
  let G₁' : ColoredGraph (Fin (Fintype.card V₁)) :=
    ⟨SimpleGraph.map e₁.toEmbedding G₁.graph, fun i => G₁.color (e₁.symm i)⟩
  let G₂' : ColoredGraph (Fin (Fintype.card V₂)) :=
    ⟨SimpleGraph.map e₂.toEmbedding G₂.graph, fun i => G₂.color (e₂.symm i)⟩
  let iso₁ : G₁.graph ≃g G₁'.graph :=
    { toEquiv := e₁
      map_rel_iff' := by
        intro a b
        simp only [G₁', SimpleGraph.map_adj]
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩
          rwa [← e₁.injective hx, ← e₁.injective hy]
        · intro hab; exact ⟨a, b, hab, rfl, rfl⟩ }
  let iso₂ : G₂.graph ≃g G₂'.graph :=
    { toEquiv := e₂
      map_rel_iff' := by
        intro a b
        simp only [G₂', SimpleGraph.map_adj]
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩
          rwa [← e₂.injective hx, ← e₂.injective hy]
        · intro hab; exact ⟨a, b, hab, rfl, rfl⟩ }
  have hcol₁ : ∀ x : V₁, G₁'.color (iso₁ x) = G₁.color x :=
    fun x => congrArg G₁.color (e₁.symm_apply_apply x)
  have hcol₂ : ∀ y : V₂, G₂'.color (iso₂ y) = G₂.color y :=
    fun y => congrArg G₂.color (e₂.symm_apply_apply y)
  have hind' : ¬ coloredKwlDistinguishable k G₁' G₂' := by
    rintro ⟨T, c, hNe⟩
    apply hind
    refine ⟨T, c, ?_⟩
    rw [coloredKwlColor_card_congr_iso iso₁ hcol₁ c,
      coloredKwlColor_card_congr_iso iso₂ hcol₂ c]
    exact hNe
  rw [coloredHomCount_congr_iso_right H iso₁ hcol₁,
    coloredHomCount_congr_iso_right H iso₂ hcol₂]
  rcases htw with ⟨D⟩
  rw [← weightedHomSum_nil_eq_coloredHomCount (k := k) H G₁',
    ← weightedHomSum_nil_eq_coloredHomCount (k := k) H G₂']
  exact weightedHomSum_eq_aux hk hind' (Fintype.card W + Fintype.card D.Node) H D rfl
    ([] : List ((Fin k → W) × (ColoredKWLColor k 0 → ℕ))) (fun _ h => by simp at h)

/-- Soundness of bounded-treewidth uncolored homomorphism counts (`k ≥ 1`):
`k`-WL-indistinguishable finite simple graphs admit equal homomorphism counts from every finite
simple graph of treewidth at most `k`. -/
theorem homCount_eq_of_not_kwlDistinguishable {k : ℕ} (hk : 1 ≤ k)
    {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂] [Fintype W]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (H : SimpleGraph W)
    (htw : HasTreewidthAtMost k H)
    (hind : ¬ kwlDistinguishable k G₁ G₂) :
    homCount H G₁ = homCount H G₂ := by
  rw [← coloredHomCount_ofSimpleGraph H G₁, ← coloredHomCount_ofSimpleGraph H G₂]
  refine coloredHomCount_eq_of_not_coloredKwlDistinguishable hk
    (ColoredGraph.ofSimpleGraph G₁) (ColoredGraph.ofSimpleGraph G₂)
    (ColoredGraph.ofSimpleGraph H) htw ?_
  rwa [coloredKwlDistinguishable_ofSimpleGraph_iff]

end TruthMines.Results.TreewidthHomomorphismBounds
