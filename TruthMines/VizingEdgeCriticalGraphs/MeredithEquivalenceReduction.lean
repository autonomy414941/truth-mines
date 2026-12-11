import TruthMines.Core.BipartiteListColoring
import TruthMines.VizingEdgeCriticalGraphs.DischargingAndObstructions

/-!
# Meredith Extension Criticality Invariance and Steffen's `(1 / 2 + ε)` Equivalence Reduction

Building on `VizingAdjacencyLemma.lean` and `DischargingAndObstructions.lean`, this module
formalizes the unconditional `Δ = 2` base case of Vizing's Independence Number Conjecture,
Meredith's `K_{Δ, Δ - 1}` vertex-replacement operation (Meredith 1973), Grünewald–Steffen's
edge-criticality invariance theorem (1999), and Steffen's non-weakening `(1 / 2 + ε)` equivalence
reduction (2018/2019), sharpened simultaneously to almost-`Δ`-regular critical graphs:

* **Unconditional `Δ = 2` Resolution (`edgeCritical_deg_two_indep_lt`,
  `edgeCritical_deg_two_indep_le`)**:
  Every independent vertex set `I` in an edge-`2`-critical finite simple graph `G` satisfies
  `2 |I| < |V(G)|` (and in particular `2 |I| ≤ |V(G)|`).
* **Meredith `K_{Δ, Δ - 1}` Extension & Colorability/Criticality Invariance (`meredithGraph`,
  `meredithGraph_isEdgeColorable_iff`, `meredithGraph_isEdgeCritical_iff`)**:
  Replacing a vertex `v` of degree at most `Δ` (`Δ ≥ 2`) by `K_{Δ, Δ - 1}` and attaching `v`'s
  incident edges injectively to the `Δ`-side preserves both `Δ`-edge-colorability (`↔`) and
  edge-`Δ`-criticality (`↔`, Grünewald–Steffen, *J. Graph Theory* 30, 1999, Theorem 2.1).
* **Half-Order Independence Invariance (`meredithGraph_half_indep_iff`)**:
  Every Meredith extension preserves Vizing's half-order threshold without loss (`↔`):
  `(∀ I, IsIndepFinset G I → 2 |I| ≤ |V|) ↔ (∀ J, IsIndepFinset M J → 2 |J| ≤ |V'|)`.
* **Sharpened Steffen `(1 / 2 + ε)` Equivalence Reduction
  (`IsAlmostRegularAlmostHalfCritical`, `vizingIndependenceAtDegree_iff_almostHalf`,
  `vizingIndependenceConjecture_iff_almostHalf`)**:
  Iterating Meredith extensions first on all vertices of degree `< Δ - 1` and then at
  maximum-degree (`Δ`) vertices keeps `|{u | deg u = Δ - 1}|` constant while growing `|V|`
  arbitrarily large. Consequently, for every `ε > 0`, Vizing's Independence Number Conjecture is
  equivalent (without weakening any hypothesis) to its restriction to edge-`Δ`-critical simple
  graphs `H` (`Δ ≥ 3`) of minimum degree `≥ Δ - 1` that simultaneously satisfy Vizing's Average
  Degree Conjecture `(Δ - 1) |V(H)| + 3 ≤ ∑ u, deg u`, have average degree strictly above `Δ - ε`,
  and already satisfy `|J| / |V(H)| < 1 / 2 + ε` for every independent set `J` (Steffen,
  *Australas. J. Combin.* 71, 2018, 153–160; `arXiv:1609.00808v2`, 2019).
-/

set_option autoImplicit false

namespace TruthMines.VizingEdgeCriticalGraphs

open Finset SimpleGraph
open TruthMines.Core.BipartiteListColoring

private lemma ite_pos_eq {P : Prop} [Decidable P] {α : Type*} (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg_eq {P : Prop} [Decidable P] {α : Type*} (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

private lemma dit_pos_eq {P : Prop} [Decidable P] {α : Type*} (h : P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = a h := by
  split_ifs; rfl

private lemma dit_neg_eq {P : Prop} [Decidable P] {α : Type*} (h : ¬ P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = b h := by
  split_ifs; rfl

section DegTwoCase

/-- **Unconditional `Δ = 2` Case of Vizing's Independence Number Conjecture (Strict Form)**:
every independent set `I` in an edge-`2`-critical simple graph `G` satisfies `2 |I| < |V(G)|`. -/
theorem edgeCritical_deg_two_indep_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcrit : IsEdgeCritical G 2)
    {I : Finset V} (hI : IsIndepFinset G I) :
    2 * I.card < Fintype.card V := by
  have hdeg_eq : ∀ x : V, G.degree x = 2 := by
    intro x
    have hlo := hcrit.two_le_degree x
    have hhi := hcrit.degree_le x
    omega
  have hsum : ∑ x ∈ I, G.degree x = 2 * I.card := by
    calc ∑ x ∈ I, G.degree x = ∑ _x ∈ I, 2 := Finset.sum_congr rfl fun x _ => hdeg_eq x
      _ = 2 * I.card := by simp [Nat.mul_comm]
  have hcross :=
    indep_degree_sum_add_two_le G hcrit.degree_le hI (edgeCritical_exists_adj_in_compl hcrit hI)
  have hpart : (Finset.univ \ I).card + I.card = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simpa using h
  omega

/-- Every independent set `I` in an edge-`2`-critical simple graph `G` satisfies `2 |I| ≤ |V(G)|`. -/
theorem edgeCritical_deg_two_indep_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcrit : IsEdgeCritical G 2)
    {I : Finset V} (hI : IsIndepFinset G I) :
    2 * I.card ≤ Fintype.card V :=
  le_of_lt (edgeCritical_deg_two_indep_lt hcrit hI)

end DegTwoCase

section MeredithExtension

/-- Vertex type of the Meredith `K_{Δ, Δ - 1}` replacement of vertex `v` in `V`:
`Sum.inl u` represents `u ∈ V \ {v}`, `Sum.inr (Sum.inl i)` represents the `Δ`-side of
`K_{Δ, Δ - 1}`, and `Sum.inr (Sum.inr j)` represents the `(Δ - 1)`-side of `K_{Δ, Δ - 1}`. -/
abbrev MeredithVert (V : Type*) (v : V) (Δ : ℕ) : Type _ :=
  {u : V // u ≠ v} ⊕ (Fin Δ ⊕ Fin (Δ - 1))

instance instDecidableEqMeredithVert {V : Type*} [DecidableEq V] (v : V) (Δ : ℕ) :
    DecidableEq (MeredithVert V v Δ) := by
  unfold MeredithVert; infer_instance

lemma meredithVert_card {V : Type*} [Fintype V] [DecidableEq V] (v : V) {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    Fintype.card (MeredithVert V v Δ) = Fintype.card V + 2 * Δ - 2 := by
  have hv_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hsub : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
    have heq : {u : V // u ≠ v} ≃ {u : V // u ∈ (Finset.univ : Finset V).erase v} :=
      Equiv.subtypeEquivRight (fun u => by simp)
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  have htot : Fintype.card (MeredithVert V v Δ) =
      Fintype.card {u : V // u ≠ v} + (Δ + (Δ - 1)) := by
    unfold MeredithVert
    simp only [Fintype.card_sum, Fintype.card_fin]
  rw [htot, hsub]
  omega

/-- Adjacency relation of Meredith's `K_{Δ, Δ - 1}` extension at `v` along an attachment map
`attach : V → Fin Δ`. -/
def meredithAdj {V : Type*} (G : SimpleGraph V) (Δ : ℕ) (v : V) (attach : V → Fin Δ)
    (p q : MeredithVert V v Δ) : Prop :=
  match p, q with
  | Sum.inl u, Sum.inl w => G.Adj u.1 w.1
  | Sum.inl u, Sum.inr (Sum.inl i) => G.Adj v u.1 ∧ attach u.1 = i
  | Sum.inr (Sum.inl i), Sum.inl u => G.Adj v u.1 ∧ attach u.1 = i
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
  | _, _ => False

instance instDecidableRelMeredithAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) (attach : V → Fin Δ) :
    DecidableRel (meredithAdj G Δ v attach) := fun p q =>
  match p, q with
  | Sum.inl u, Sum.inl w => inferInstanceAs (Decidable (G.Adj u.1 w.1))
  | Sum.inl u, Sum.inr (Sum.inl i) => inferInstanceAs (Decidable (G.Adj v u.1 ∧ attach u.1 = i))
  | Sum.inr (Sum.inl i), Sum.inl u => inferInstanceAs (Decidable (G.Adj v u.1 ∧ attach u.1 = i))
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => isTrue trivial
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => isTrue trivial
  | Sum.inl _, Sum.inr (Sum.inr _) => isFalse not_false
  | Sum.inr (Sum.inr _), Sum.inl _ => isFalse not_false
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => isFalse not_false
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => isFalse not_false

/-- **Meredith's `K_{Δ, Δ - 1}` Vertex-Replacement Graph** (Meredith 1973; Grünewald–Steffen 1999):
replaces `v` in `G` by `K_{Δ, Δ - 1}` and attaches each neighbor `u` of `v` to `attach u` on the
`Δ`-side of `K_{Δ, Δ - 1}`. -/
def meredithGraph {V : Type*} (G : SimpleGraph V) (Δ : ℕ) (v : V) (attach : V → Fin Δ) :
    SimpleGraph (MeredithVert V v Δ) where
  Adj := meredithAdj G Δ v attach
  symm := ⟨fun p q h => by
    rcases p with u | (i | j) <;> rcases q with w | (i' | j')
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun p h => by
    rcases p with u | (i | j)
    · exact G.loopless.irrefl u.1 h
    · exact h
    · exact h⟩

instance instDecidableRelMeredithGraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) (attach : V → Fin Δ) :
    DecidableRel (meredithGraph G Δ v attach).Adj :=
  instDecidableRelMeredithAdj G Δ v attach

/-- Any vertex `v` with `G.degree v ≤ Δ` (`0 < Δ`) admits an attachment map `attach : V → Fin Δ`
that is injective on the neighbors of `v`. -/
lemma exists_meredithAttach {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 0 < Δ) (v : V)
    (hdeg : G.degree v ≤ Δ) :
    ∃ attach : V → Fin Δ,
      ∀ ⦃wLeft wRight : V⦄, G.Adj v wLeft → G.Adj v wRight →
        attach wLeft = attach wRight → wLeft = wRight := by
  let eqNb : {w : V // w ∈ G.neighborFinset v} ≃ Fin (Fintype.card {w : V // w ∈ G.neighborFinset v}) :=
    Fintype.equivFin _
  have hcard : Fintype.card {w : V // w ∈ G.neighborFinset v} ≤ Δ := by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree]
    exact hdeg
  refine ⟨fun w =>
    if hw : w ∈ G.neighborFinset v then Fin.castLE hcard (eqNb ⟨w, hw⟩) else ⟨0, hΔ⟩, ?_⟩
  intro wLeft wRight hL hR heq
  have hmL : wLeft ∈ G.neighborFinset v := (G.mem_neighborFinset v wLeft).mpr hL
  have hmR : wRight ∈ G.neighborFinset v := (G.mem_neighborFinset v wRight).mpr hR
  dsimp only at heq
  rw [dit_pos_eq hmL, dit_pos_eq hmR] at heq
  have hinj := eqNb.injective (Fin.castLE_injective hcard heq)
  exact congrArg Subtype.val hinj

private lemma degree_eq_card_adj_subtype {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (x : W) :
    H.degree x = Fintype.card {y : W // H.Adj x y} := by
  rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => H.mem_neighborFinset x y)

/-- Vertices `u ≠ v` preserve their exact degree in `meredithGraph G Δ v attach`. -/
lemma meredithGraph_degree_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) (attach : V → Fin Δ)
    (u : {u : V // u ≠ v}) :
    (meredithGraph G Δ v attach).degree (Sum.inl u) = G.degree u.1 := by
  rw [degree_eq_card_adj_subtype, degree_eq_card_adj_subtype]
  let fwdVal : MeredithVert V v Δ → V := fun q =>
    match q with
    | Sum.inl w => w.1
    | _ => v
  refine Fintype.card_congr
    { toFun := fun q =>
        ⟨fwdVal q.1, by
          rcases q with ⟨w | (i | j), hq⟩
          · exact hq
          · exact hq.1.symm
          · exact False.elim hq⟩
      invFun := fun z =>
        if hz : z.1 = v then
          ⟨Sum.inr (Sum.inl (attach u.1)), ⟨(hz ▸ z.2).symm, rfl⟩⟩
        else
          ⟨Sum.inl ⟨z.1, hz⟩, z.2⟩
      left_inv := fun ⟨q, hq⟩ => by
        rcases q with w | (i | j)
        · apply Subtype.ext
          dsimp only [fwdVal]
          rw [dit_neg_eq w.2]
        · apply Subtype.ext
          dsimp only [fwdVal]
          rw [dit_pos_eq rfl]
          exact congrArg (fun k => (Sum.inr (Sum.inl k) : MeredithVert V v Δ)) hq.2
        · exact False.elim hq
      right_inv := fun ⟨z, _⟩ => by
        apply Subtype.ext
        by_cases hzv : z = v <;> simp [fwdVal, hzv] }

/-- Every vertex on the `(Δ - 1)`-side of `K_{Δ, Δ - 1}` has exact degree `Δ`. -/
lemma meredithGraph_degree_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) (attach : V → Fin Δ)
    (j : Fin (Δ - 1)) :
    (meredithGraph G Δ v attach).degree (Sum.inr (Sum.inr j)) = Δ := by
  rw [degree_eq_card_adj_subtype]
  have heq : {q : MeredithVert V v Δ // (meredithGraph G Δ v attach).Adj (Sum.inr (Sum.inr j)) q} ≃
      Fin Δ :=
    { toFun := fun q =>
        match q.1, q.2 with
        | Sum.inr (Sum.inl i), _ => i
        | Sum.inl _, h => False.elim h
        | Sum.inr (Sum.inr _), h => False.elim h
      invFun := fun i => ⟨Sum.inr (Sum.inl i), trivial⟩
      left_inv := fun ⟨q, hq⟩ => by
        rcases q with _ | (i | _)
        · exact False.elim hq
        · rfl
        · exact False.elim hq
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

/-- Every vertex on the `Δ`-side of `K_{Δ, Δ - 1}` has degree between `Δ - 1` and `Δ`. -/
lemma meredithGraph_degree_left_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (v : V) (attach : V → Fin Δ)
    (hattach : ∀ ⦃wLeft wRight : V⦄, G.Adj v wLeft → G.Adj v wRight →
      attach wLeft = attach wRight → wLeft = wRight)
    (i : Fin Δ) :
    Δ - 1 ≤ (meredithGraph G Δ v attach).degree (Sum.inr (Sum.inl i)) ∧
      (meredithGraph G Δ v attach).degree (Sum.inr (Sum.inl i)) ≤ Δ := by
  set M := meredithGraph G Δ v attach
  let rightSet : Finset (MeredithVert V v Δ) :=
    (Finset.univ : Finset (Fin (Δ - 1))).image (fun j => Sum.inr (Sum.inr j))
  have hright_inj : Function.Injective (fun j : Fin (Δ - 1) =>
      (Sum.inr (Sum.inr j) : MeredithVert V v Δ)) :=
    fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  have hright_card : rightSet.card = Δ - 1 := by
    rw [Finset.card_image_of_injective _ hright_inj, Finset.card_univ, Fintype.card_fin]
  have hright_sub : rightSet ⊆ M.neighborFinset (Sum.inr (Sum.inl i)) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
    exact (M.mem_neighborFinset _ _).mpr trivial
  refine ⟨?_, ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    calc Δ - 1 = rightSet.card := hright_card.symm
      _ ≤ (M.neighborFinset (Sum.inr (Sum.inl i))).card := Finset.card_le_card hright_sub
  · by_cases hΔzero : Δ = 0
    · exact Fin.elim0 (hΔzero ▸ i)
    · have hΔpos : 1 ≤ Δ := Nat.pos_of_ne_zero hΔzero
      rw [← card_neighborFinset_eq_degree]
      let extraSet := M.neighborFinset (Sum.inr (Sum.inl i)) \ rightSet
      have hsc := Finset.card_sdiff_add_card_eq_card hright_sub
      have hextra_le : extraSet.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro p hp q hq
        rcases Finset.mem_sdiff.mp hp with ⟨hpN, hpNot⟩
        rcases Finset.mem_sdiff.mp hq with ⟨hqN, hqNot⟩
        have hpAdj : M.Adj (Sum.inr (Sum.inl i)) p := (M.mem_neighborFinset _ _).mp hpN
        have hqAdj : M.Adj (Sum.inr (Sum.inl i)) q := (M.mem_neighborFinset _ _).mp hqN
        rcases p with uP | (iP | jP)
        · rcases q with uQ | (iQ | jQ)
          · congr 1
            exact Subtype.ext (hattach hpAdj.1 hqAdj.1 (hpAdj.2.trans hqAdj.2.symm))
          · exact False.elim hqAdj
          · exfalso
            exact hqNot (Finset.mem_image.mpr ⟨jQ, Finset.mem_univ jQ, rfl⟩)
        · exact False.elim hpAdj
        · exfalso
          exact hpNot (Finset.mem_image.mpr ⟨jP, Finset.mem_univ jP, rfl⟩)
      dsimp only [extraSet] at hextra_le
      dsimp only [M] at hsc hextra_le ⊢
      omega

/-- When `G.degree v = Δ`, every vertex on the `Δ`-side of `K_{Δ, Δ - 1}` has exact degree `Δ`. -/
lemma meredithGraph_degree_left_of_max {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (v : V) (attach : V → Fin Δ)
    (hattach : ∀ ⦃wLeft wRight : V⦄, G.Adj v wLeft → G.Adj v wRight →
      attach wLeft = attach wRight → wLeft = wRight)
    (hmax : G.degree v = Δ) (i : Fin Δ) :
    (meredithGraph G Δ v attach).degree (Sum.inr (Sum.inl i)) = Δ := by
  have hΔpos : 1 ≤ Δ := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i))
  set M := meredithGraph G Δ v attach
  have hinj_on : Set.InjOn attach (G.neighborFinset v) := fun a ha b hb hab =>
    hattach ((G.mem_neighborFinset v a).mp ha) ((G.mem_neighborFinset v b).mp hb) hab
  have himg_card : ((G.neighborFinset v).image attach).card = Δ := by
    rw [Finset.card_image_of_injOn hinj_on, card_neighborFinset_eq_degree, hmax]
  have himg_eq : (G.neighborFinset v).image attach = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [himg_card, Finset.card_univ, Fintype.card_fin]
  have hi_mem : i ∈ (G.neighborFinset v).image attach := himg_eq ▸ Finset.mem_univ i
  rcases Finset.mem_image.mp hi_mem with ⟨w, hwN, hwi⟩
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwN
  have hw_ne : w ≠ v := hvw.ne.symm
  let rightSet : Finset (MeredithVert V v Δ) :=
    (Finset.univ : Finset (Fin (Δ - 1))).image (fun j => Sum.inr (Sum.inr j))
  have hright_inj : Function.Injective (fun j : Fin (Δ - 1) =>
      (Sum.inr (Sum.inr j) : MeredithVert V v Δ)) :=
    fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  have hnot_in : (Sum.inl ⟨w, hw_ne⟩ : MeredithVert V v Δ) ∉ rightSet := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact nomatch hj
  have hins_sub : insert (Sum.inl ⟨w, hw_ne⟩) rightSet ⊆
      M.neighborFinset (Sum.inr (Sum.inl i)) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqR
    · exact (M.mem_neighborFinset _ _).mpr ⟨hvw, hwi⟩
    · rcases Finset.mem_image.mp hqR with ⟨j, _, rfl⟩
      exact (M.mem_neighborFinset _ _).mpr trivial
  have hlo : Δ ≤ M.degree (Sum.inr (Sum.inl i)) := by
    rw [← card_neighborFinset_eq_degree]
    have hc : (insert (Sum.inl ⟨w, hw_ne⟩) rightSet).card = Δ := by
      rw [Finset.card_insert_of_notMem hnot_in,
        Finset.card_image_of_injective _ hright_inj, Finset.card_univ, Fintype.card_fin]
      omega
    calc Δ = (insert (Sum.inl ⟨w, hw_ne⟩) rightSet).card := hc.symm
      _ ≤ (M.neighborFinset (Sum.inr (Sum.inl i))).card := Finset.card_le_card hins_sub
  have hhi := (meredithGraph_degree_left_bounds G v attach hattach i).2
  dsimp only [M] at hlo ⊢
  omega

end MeredithExtension

section ColorabilityInvariance

/-- Extends a partial injection `f x ↦ g x` (`x : N`) between finite types `α, β` with
`|α| ≤ |β|` to a global injection `emb : α → β`. -/
private lemma extend_partial_inj {N α β : Type*} [Fintype N]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hcard : Fintype.card α ≤ Fintype.card β)
    (f : N → α) (g : N → β) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ emb : α → β, Function.Injective emb ∧ ∀ x : N, emb (f x) = g x := by
  classical
  let imgA : Finset α := Finset.univ.image f
  let imgB : Finset β := Finset.univ.image g
  have hcA : imgA.card = Fintype.card N := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  have hcB : imgB.card = Fintype.card N := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ]
  let complA := {a : α // a ∈ Finset.univ \ imgA}
  let complB := {b : β // b ∈ Finset.univ \ imgB}
  have hcard_cA : Fintype.card complA + Fintype.card N = Fintype.card α := by
    rw [Fintype.card_coe, ← hcA]
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ imgA)
  have hcard_cB : Fintype.card complB + Fintype.card N = Fintype.card β := by
    rw [Fintype.card_coe, ← hcB]
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ imgB)
  have hle_compl : Fintype.card complA ≤ Fintype.card complB := by omega
  let eqCA := Fintype.equivFin complA
  let eqCB := Fintype.equivFin complB
  let mapCompl : complA → complB := fun u => eqCB.symm (Fin.castLE hle_compl (eqCA u))
  have hmap_inj : Function.Injective mapCompl :=
    eqCB.symm.injective.comp ((Fin.castLE_injective hle_compl).comp eqCA.injective)
  let emb : α → β := fun a =>
    if ha : a ∈ imgA then
      g (Classical.choose (Finset.mem_image.mp ha))
    else
      (mapCompl ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1
  refine ⟨emb, ?_, ?_⟩
  · intro aLeft aRight heq
    by_cases hL : aLeft ∈ imgA <;> by_cases hR : aRight ∈ imgA
    · dsimp only [emb] at heq
      rw [dit_pos_eq hL, dit_pos_eq hR] at heq
      have hxEq := hg heq
      have hfL := (Classical.choose_spec (Finset.mem_image.mp hL)).2
      have hfR := (Classical.choose_spec (Finset.mem_image.mp hR)).2
      rw [← hfL, ← hfR, hxEq]
    · exfalso
      dsimp only [emb] at heq
      rw [dit_pos_eq hL, dit_neg_eq hR] at heq
      have hmemB : g (Classical.choose (Finset.mem_image.mp hL)) ∈ imgB :=
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hnotB := (Finset.mem_sdiff.mp
        (mapCompl ⟨aRight, Finset.mem_sdiff.mpr ⟨Finset.mem_univ aRight, hR⟩⟩).2).2
      exact hnotB (heq ▸ hmemB)
    · exfalso
      dsimp only [emb] at heq
      rw [dit_neg_eq hL, dit_pos_eq hR] at heq
      have hmemB : g (Classical.choose (Finset.mem_image.mp hR)) ∈ imgB :=
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hnotB := (Finset.mem_sdiff.mp
        (mapCompl ⟨aLeft, Finset.mem_sdiff.mpr ⟨Finset.mem_univ aLeft, hL⟩⟩).2).2
      exact hnotB (heq.symm ▸ hmemB)
    · dsimp only [emb] at heq
      rw [dit_neg_eq hL, dit_neg_eq hR] at heq
      have hsub := hmap_inj (Subtype.ext heq)
      exact congrArg Subtype.val hsub
  · intro x
    have hfx : f x ∈ imgA := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    dsimp only [emb]
    rw [dit_pos_eq hfx]
    have hspec := (Classical.choose_spec (Finset.mem_image.mp hfx)).2
    exact congrArg g (hf hspec)

/-- Cyclic Latin-rectangle coloring of `K_{Δ, Δ - 1}` whose missing color at row `a` is `a`. -/
private def latinShift {Δ : ℕ} (a : Fin Δ) (j : Fin (Δ - 1)) : Fin Δ :=
  ⟨if a.1 + j.1 + 1 < Δ then a.1 + j.1 + 1 else a.1 + j.1 + 1 - Δ, by
    have ha := a.2
    have hj := j.2
    split_ifs <;> omega⟩

private lemma latinShift_ne_self {Δ : ℕ} (a : Fin Δ) (j : Fin (Δ - 1)) :
    latinShift a j ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  have ha := a.2
  have hj := j.2
  dsimp [latinShift] at hv
  split_ifs at hv <;> omega

private lemma latinShift_injective_right {Δ : ℕ} (a : Fin Δ) :
    Function.Injective (latinShift a) := by
  intro jLeft jRight h
  have hv := congrArg Fin.val h
  have ha := a.2
  have hjL := jLeft.2
  have hjR := jRight.2
  dsimp [latinShift] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private lemma latinShift_injective_left {Δ : ℕ} (j : Fin (Δ - 1)) :
    Function.Injective (fun a : Fin Δ => latinShift a j) := by
  intro aLeft aRight h
  have hv := congrArg Fin.val h
  have haL := aLeft.2
  have haR := aRight.2
  have hj := j.2
  dsimp [latinShift] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private lemma exists_latinShift_eq {Δ : ℕ} {a b : Fin Δ} (hab : a ≠ b) :
    ∃ j : Fin (Δ - 1), latinShift a j = b := by
  have hval_ne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have ha := a.2
  have hb := b.2
  let raw : ℕ := if a.1 < b.1 then b.1 - a.1 - 1 else b.1 + Δ - a.1 - 1
  have hraw_lt : raw < Δ - 1 := by
    dsimp [raw]
    split_ifs <;> omega
  refine ⟨⟨raw, hraw_lt⟩, ?_⟩
  apply Fin.ext
  dsimp [latinShift, raw]
  split_ifs <;> omega

/-- Pigeonhole uniqueness: an injection `Fin (Δ - 1) → Fin Δ` (`Δ ≥ 2`) cannot simultaneously
avoid two distinct elements `iLeft ≠ iRight` of `Fin Δ`. -/
private lemma false_of_inj_avoid_two {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (rowAt : Fin (Δ - 1) → Fin Δ) (hinj : Function.Injective rowAt)
    {iLeft iRight : Fin Δ} (hne : iLeft ≠ iRight)
    (hL : ∀ j : Fin (Δ - 1), rowAt j ≠ iLeft)
    (hR : ∀ j : Fin (Δ - 1), rowAt j ≠ iRight) : False := by
  let img := (Finset.univ : Finset (Fin (Δ - 1))).image rowAt
  have himg_card : img.card = Δ - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hnotL : iLeft ∉ img := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    exact hL j hj
  have hnotR : iRight ∉ insert iLeft img := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hmImg
    · exact hne heq.symm
    · rcases Finset.mem_image.mp hmImg with ⟨j, _, hj⟩
      exact hR j hj
  have hcard_le : (insert iRight (insert iLeft img)).card ≤ (Finset.univ : Finset (Fin Δ)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_insert_of_notMem hnotR, Finset.card_insert_of_notMem hnotL,
    himg_card, Finset.card_univ, Fintype.card_fin] at hcard_le
  omega

/-- **Meredith Extension Colorability Invariance**:
For `2 ≤ Δ` and any attachment map `attach : V → Fin Δ` injective on `N_G(v)`, `G` is
`Δ`-edge-colorable if and only if `meredithGraph G Δ v attach` is `Δ`-edge-colorable. -/
theorem meredithGraph_isEdgeColorable_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (v : V)
    (attach : V → Fin Δ)
    (hattach : ∀ ⦃wLeft wRight : V⦄, G.Adj v wLeft → G.Adj v wRight →
      attach wLeft = attach wRight → wLeft = wRight) :
    IsEdgeColorable G Δ ↔ IsEdgeColorable (meredithGraph G Δ v attach) Δ := by
  let M := meredithGraph G Δ v attach
  constructor
  · rintro ⟨c⟩
    let Nb := {w : V // w ∈ G.neighborFinset v}
    have hf_inj : Function.Injective (fun w : Nb => attach w.1) := fun a b hab =>
      Subtype.ext (hattach ((G.mem_neighborFinset v a.1).mp a.2)
        ((G.mem_neighborFinset v b.1).mp b.2) hab)
    have hg_inj : Function.Injective (fun w : Nb => c.color v w.1) := fun a b hab => by
      by_contra hne
      have hne_val : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      exact c.proper ((G.mem_neighborFinset v a.1).mp a.2)
        ((G.mem_neighborFinset v b.1).mp b.2) hne_val hab
    obtain ⟨π, hπ_inj, hπ_eq⟩ := extend_partial_inj (le_rfl : Fintype.card (Fin Δ) ≤ Fintype.card (Fin Δ))
      (fun w : Nb => attach w.1) (fun w : Nb => c.color v w.1) hf_inj hg_inj
    have hπ_adj : ∀ w : V, G.Adj v w → π (attach w) = c.color v w := fun w hvw =>
      hπ_eq ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
    refine ⟨{
      color := fun p q =>
        match p, q with
        | Sum.inl u, Sum.inl w => c.color u.1 w.1
        | Sum.inl u, Sum.inr (Sum.inl _) => c.color v u.1
        | Sum.inr (Sum.inl _), Sum.inl u => c.color v u.1
        | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => latinShift (π i) j
        | Sum.inr (Sum.inr j), Sum.inr (Sum.inl i) => latinShift (π i) j
        | _, _ => ⟨0, by omega⟩
      symm := fun p q => by
        rcases p with u | (i | j) <;> rcases q with w | (i' | j') <;>
          simp [c.symm]
      proper := fun p qLeft qRight hL hR hne => by
        rcases p with u | (i | j)
        · rcases qLeft with wL | (iL | jL) <;> rcases qRight with wR | (iR | jR)
          · have hne_val : wL.1 ≠ wR.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
            exact c.proper hL hR hne_val
          · dsimp only
            rw [c.symm v u.1]
            exact c.proper hL hR.1.symm wL.2
          · exact False.elim hR
          · dsimp only
            rw [c.symm v u.1]
            exact c.proper hL.1.symm hR (Ne.symm wR.2)
          · exfalso
            exact hne (congrArg (fun k => Sum.inr (Sum.inl k)) (hL.2.symm.trans hR.2))
          · exact False.elim hR
          · exact False.elim hL
          · exact False.elim hL
          · exact False.elim hL
        · rcases qLeft with wL | (iL | jL) <;> rcases qRight with wR | (iR | jR)
          · exfalso
            have hwEq : wL.1 = wR.1 := hattach hL.1 hR.1 (hL.2.trans hR.2.symm)
            exact hne (congrArg Sum.inl (Subtype.ext hwEq))
          · exact False.elim hR
          · dsimp only
            rw [← hπ_adj wL.1 hL.1, hL.2]
            exact Ne.symm (latinShift_ne_self (π i) jR)
          · exact False.elim hL
          · exact False.elim hL
          · exact False.elim hL
          · dsimp only
            rw [← hπ_adj wR.1 hR.1, hR.2]
            exact latinShift_ne_self (π i) jL
          · exact False.elim hR
          · intro hcol
            exact hne (congrArg (fun k => Sum.inr (Sum.inr k))
              (latinShift_injective_right (π i) hcol))
        · rcases qLeft with _ | (iL | _) <;> rcases qRight with _ | (iR | _)
          · exact False.elim hL
          · exact False.elim hL
          · exact False.elim hL
          · exact False.elim hR
          · intro hcol
            exact hne (congrArg (fun k => Sum.inr (Sum.inl k))
              (hπ_inj (latinShift_injective_left j hcol)))
          · exact False.elim hR
          · exact False.elim hL
          · exact False.elim hL
          · exact False.elim hL }⟩
  · rintro ⟨cM⟩
    refine ⟨{
      color := fun x y =>
        if hx : x = v then
          if hy : y = v then ⟨0, by omega⟩
          else cM.color (Sum.inl ⟨y, hy⟩) (Sum.inr (Sum.inl (attach y)))
        else
          if hy : y = v then cM.color (Sum.inl ⟨x, hx⟩) (Sum.inr (Sum.inl (attach x)))
          else cM.color (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)
      symm := fun x y => by
        by_cases hx : x = v <;> by_cases hy : y = v
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy, cM.symm]
      proper := fun u wLeft wRight hL hR hne => by
        by_cases hu : u = v
        · subst hu
          have hwL_ne : wLeft ≠ u := hL.ne.symm
          have hwR_ne : wRight ≠ u := hR.ne.symm
          rw [dit_pos_eq rfl, dit_neg_eq hwL_ne, dit_pos_eq rfl, dit_neg_eq hwR_ne]
          intro hsame
          set γ : Fin Δ := cM.color (Sum.inl ⟨wLeft, hwL_ne⟩) (Sum.inr (Sum.inl (attach wLeft)))
          have hi_ne : attach wLeft ≠ attach wRight :=
            fun h => hne (hattach hL hR h)
          -- At each `j : Fin (Δ - 1)`, `i ↦ cM.color (inr (inl i)) (inr (inr j))` is bijective!
          have hex_row : ∀ j : Fin (Δ - 1),
              ∃ i : Fin Δ, cM.color (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = γ := by
            intro j
            let colJ : Fin Δ → Fin Δ := fun i =>
              cM.color (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))
            have hinjJ : Function.Injective colJ := by
              intro a b hab
              by_contra hab_ne
              have hcol_eq : cM.color (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl a)) =
                  cM.color (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl b)) := by
                rw [cM.symm _ (Sum.inr (Sum.inl a)), cM.symm _ (Sum.inr (Sum.inl b))]
                exact hab
              have hadjA : M.Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl a)) := trivial
              have hadjB : M.Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl b)) := trivial
              exact cM.proper hadjA hadjB (fun h => hab_ne (by cases h; rfl)) hcol_eq
            exact ((Fintype.bijective_iff_injective_and_card colJ).mpr ⟨hinjJ, rfl⟩).2 γ
          let rowAt : Fin (Δ - 1) → Fin Δ := fun j => Classical.choose (hex_row j)
          have hrow_spec : ∀ j : Fin (Δ - 1),
              cM.color (Sum.inr (Sum.inl (rowAt j))) (Sum.inr (Sum.inr j)) = γ :=
            fun j => Classical.choose_spec (hex_row j)
          have hrow_inj : Function.Injective rowAt := by
            intro jA jB hjEq
            by_contra hjNe
            have hcA := hrow_spec jA
            have hcB := hrow_spec jB
            rw [hjEq] at hcA
            have hadjJA : M.Adj (Sum.inr (Sum.inl (rowAt jB))) (Sum.inr (Sum.inr jA)) := trivial
            have hadjJB : M.Adj (Sum.inr (Sum.inl (rowAt jB))) (Sum.inr (Sum.inr jB)) := trivial
            exact cM.proper hadjJA hadjJB (fun h => hjNe (by cases h; rfl)) (hcA.trans hcB.symm)
          have havoidL : ∀ j : Fin (Δ - 1), rowAt j ≠ attach wLeft := by
            intro j hj
            have hcJ := hrow_spec j
            rw [hj] at hcJ
            have hadjJ : M.Adj (Sum.inr (Sum.inl (attach wLeft))) (Sum.inr (Sum.inr j)) := trivial
            have hadjM : M.Adj (Sum.inr (Sum.inl (attach wLeft))) (Sum.inl ⟨wLeft, hwL_ne⟩) :=
              ⟨hL, rfl⟩
            have hcolAtt : cM.color (Sum.inr (Sum.inl (attach wLeft))) (Sum.inl ⟨wLeft, hwL_ne⟩) = γ :=
              cM.symm _ _
            exact cM.proper hadjJ hadjM (fun h => nomatch h) (hcJ.trans hcolAtt.symm)
          have havoidR : ∀ j : Fin (Δ - 1), rowAt j ≠ attach wRight := by
            intro j hj
            have hcJ := hrow_spec j
            rw [hj] at hcJ
            have hadjJ : M.Adj (Sum.inr (Sum.inl (attach wRight))) (Sum.inr (Sum.inr j)) := trivial
            have hadjM : M.Adj (Sum.inr (Sum.inl (attach wRight))) (Sum.inl ⟨wRight, hwR_ne⟩) :=
              ⟨hR, rfl⟩
            have hcolAtt : cM.color (Sum.inr (Sum.inl (attach wRight))) (Sum.inl ⟨wRight, hwR_ne⟩) = γ :=
              (cM.symm _ _).trans hsame.symm
            exact cM.proper hadjJ hadjM (fun h => nomatch h) (hcJ.trans hcolAtt.symm)
          exact false_of_inj_avoid_two hΔ rowAt hrow_inj hi_ne havoidL havoidR
        · rw [dit_neg_eq hu, dit_neg_eq hu]
          by_cases hwL : wLeft = v <;> by_cases hwR : wRight = v
          · exact False.elim (hne (hwL.trans hwR.symm))
          · subst hwL
            rw [dit_pos_eq rfl, dit_neg_eq hwR]
            have hadjL : M.Adj (Sum.inl ⟨u, hu⟩) (Sum.inr (Sum.inl (attach u))) := ⟨hL.symm, rfl⟩
            have hadjR : M.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨wRight, hwR⟩) := hR
            exact cM.proper hadjL hadjR (fun h => nomatch h)
          · subst hwR
            rw [dit_neg_eq hwL, dit_pos_eq rfl]
            have hadjL : M.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨wLeft, hwL⟩) := hL
            have hadjR : M.Adj (Sum.inl ⟨u, hu⟩) (Sum.inr (Sum.inl (attach u))) := ⟨hR.symm, rfl⟩
            exact cM.proper hadjL hadjR (fun h => nomatch h)
          · rw [dit_neg_eq hwL, dit_neg_eq hwR]
            have hadjL : M.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨wLeft, hwL⟩) := hL
            have hadjR : M.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨wRight, hwR⟩) := hR
            exact cM.proper hadjL hadjR (fun h => hne (by cases h; rfl)) }⟩

end ColorabilityInvariance

section CriticalityInvariance

/-- Deleting an edge inside `G - v` commutes directly with `meredithGraph`. -/
private lemma meredithGraph_deleteEdges_inl_inl {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Δ : ℕ) (v : V) (attach : V → Fin Δ)
    (u w : {x : V // x ≠ v}) :
    (meredithGraph G Δ v attach).deleteEdges {s(Sum.inl u, Sum.inl w)} =
      meredithGraph (G.deleteEdges {s(u.1, w.1)}) Δ v attach := by
  ext p q
  rcases p with uP | (iP | jP) <;> rcases q with uQ | (iQ | jQ)
  · simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      meredithGraph, meredithAdj, Sum.inl.injEq, Subtype.ext_iff]
  · simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, meredithGraph, meredithAdj]
    have hnot : ¬ ((Sum.inl uP : MeredithVert V v Δ) = Sum.inl u ∧
        (Sum.inr (Sum.inl iQ) : MeredithVert V v Δ) = Sum.inl w ∨
        (Sum.inl uP : MeredithVert V v Δ) = Sum.inl w ∧
        (Sum.inr (Sum.inl iQ) : MeredithVert V v Δ) = Sum.inl u) := by
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact nomatch h
    have hnotV : ¬ (v = u.1 ∧ uP.1 = w.1 ∨ v = w.1 ∧ uP.1 = u.1) := by
      rintro (⟨hvu, _⟩ | ⟨hvw, _⟩)
      · exact u.2 hvu.symm
      · exact w.2 hvw.symm
    tauto
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, meredithGraph, meredithAdj]
    have hnot : ¬ ((Sum.inr (Sum.inl iP) : MeredithVert V v Δ) = Sum.inl u ∧
        (Sum.inl uQ : MeredithVert V v Δ) = Sum.inl w ∨
        (Sum.inr (Sum.inl iP) : MeredithVert V v Δ) = Sum.inl w ∧
        (Sum.inl uQ : MeredithVert V v Δ) = Sum.inl u) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact nomatch h
    have hnotV : ¬ (v = u.1 ∧ uQ.1 = w.1 ∨ v = w.1 ∧ uQ.1 = u.1) := by
      rintro (⟨hvu, _⟩ | ⟨hvw, _⟩)
      · exact u.2 hvu.symm
      · exact w.2 hvw.symm
    tauto
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]

/-- Deleting an attachment edge `(inl u, inr (inl (attach u.1)))` commutes with deleting `s(v, u.1)`
in `G`. -/
private lemma meredithGraph_deleteEdges_inl_left {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Δ : ℕ) (v : V) (attach : V → Fin Δ)
    (u : {x : V // x ≠ v}) :
    (meredithGraph G Δ v attach).deleteEdges {s(Sum.inl u, Sum.inr (Sum.inl (attach u.1)))} =
      meredithGraph (G.deleteEdges {s(v, u.1)}) Δ v attach := by
  ext p q
  rcases p with uP | (iP | jP) <;> rcases q with uQ | (iQ | jQ)
  · simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, meredithGraph, meredithAdj]
    have hnot : ¬ ((Sum.inl uP : MeredithVert V v Δ) = Sum.inl u ∧
        (Sum.inl uQ : MeredithVert V v Δ) = Sum.inr (Sum.inl (attach u.1)) ∨
        (Sum.inl uP : MeredithVert V v Δ) = Sum.inr (Sum.inl (attach u.1)) ∧
        (Sum.inl uQ : MeredithVert V v Δ) = Sum.inl u) := by
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact nomatch h
    have hnotV : ¬ (uP.1 = v ∧ uQ.1 = u.1 ∨ uP.1 = u.1 ∧ uQ.1 = v) := by
      rintro (⟨hpv, _⟩ | ⟨_, hqv⟩)
      · exact uP.2 hpv
      · exact uQ.2 hqv
    tauto
  · simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, meredithGraph, meredithAdj]
    constructor
    · rintro ⟨⟨hvu, hai⟩, hne⟩
      refine ⟨⟨hvu, ?_⟩, hai⟩
      rintro (⟨_, hup⟩ | ⟨hvu', _⟩)
      · have huEq : uP = u := Subtype.ext hup
        have hiEq : iQ = attach u.1 := hai.symm.trans (congrArg attach hup)
        exact hne (Or.inl ⟨congrArg Sum.inl huEq, congrArg (fun k => Sum.inr (Sum.inl k)) hiEq⟩)
      · exact u.2 hvu'.symm
    · rintro ⟨⟨hvu, hne⟩, hai⟩
      refine ⟨⟨hvu, hai⟩, ?_⟩
      rintro (⟨hup, _⟩ | ⟨hbad, _⟩)
      · have hval : uP.1 = u.1 := by cases hup; rfl
        exact hne (Or.inl ⟨trivial, hval⟩)
      · exact nomatch hbad
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, meredithGraph, meredithAdj]
    constructor
    · rintro ⟨⟨hvu, hai⟩, hne⟩
      refine ⟨⟨hvu, ?_⟩, hai⟩
      rintro (⟨_, hup⟩ | ⟨hvu', _⟩)
      · have huEq : uQ = u := Subtype.ext hup
        have hiEq : iP = attach u.1 := hai.symm.trans (congrArg attach hup)
        exact hne (Or.inr ⟨congrArg (fun k => Sum.inr (Sum.inl k)) hiEq, congrArg Sum.inl huEq⟩)
      · exact u.2 hvu'.symm
    · rintro ⟨⟨hvu, hne⟩, hai⟩
      refine ⟨⟨hvu, hai⟩, ?_⟩
      rintro (⟨hbad, _⟩ | ⟨_, hup⟩)
      · exact nomatch hbad
      · have hval : uQ.1 = u.1 := by cases hup; rfl
        exact hne (Or.inl ⟨trivial, hval⟩)
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]
  · simp [deleteEdges_adj, meredithGraph, meredithAdj]

/-- Coloring `K_{Δ, Δ - 1} - (iDel, jDel)` with two prescribed rows `aZero ≠ aOne` missing `cDup`
and all other rows `i` missing `(emb ⟨i, hi⟩).1 ≠ cDup` (Subcase 1: `iDel = aZero ∨ iDel = aOne`). -/
private lemma bipartite_punctured_coloring_case_zero {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {aZero aOne : Fin Δ} (ha_ne : aZero ≠ aOne) (jDel : Fin (Δ - 1))
    (cDup : Fin Δ)
    (emb : {i : Fin Δ // i ≠ aZero ∧ i ≠ aOne} → {γ : Fin Δ // γ ≠ cDup})
    (hemb_inj : Function.Injective emb) :
    ∃ kCol : Fin Δ → Fin (Δ - 1) → Fin Δ,
      (∀ i : Fin Δ, ∀ jL jR : Fin (Δ - 1),
        ¬ (i = aZero ∧ jL = jDel) → ¬ (i = aZero ∧ jR = jDel) → jL ≠ jR → kCol i jL ≠ kCol i jR) ∧
      (∀ j : Fin (Δ - 1), ∀ iL iR : Fin Δ,
        ¬ (iL = aZero ∧ j = jDel) → ¬ (iR = aZero ∧ j = jDel) → iL ≠ iR → kCol iL j ≠ kCol iR j) ∧
      (∀ j : Fin (Δ - 1), ¬ (aZero = aZero ∧ j = jDel) → kCol aZero j ≠ cDup) ∧
      (∀ j : Fin (Δ - 1), ¬ (aOne = aZero ∧ j = jDel) → kCol aOne j ≠ cDup) ∧
      (∀ (i : Fin Δ) (hi : i ≠ aZero ∧ i ≠ aOne) (j : Fin (Δ - 1)),
        kCol i j ≠ (emb ⟨i, hi⟩).1) := by
  let _ := hΔ
  let S := {i : Fin Δ // i ≠ aZero ∧ i ≠ aOne}
  let C := {γ : Fin Δ // γ ≠ cDup}
  have hcardS : Fintype.card S = Δ - 2 := by
    have heq : S ≃ {i : Fin Δ // i ∈ ((Finset.univ : Finset (Fin Δ)).erase aZero).erase aOne} :=
      Equiv.subtypeEquivRight (fun i => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto)
    rw [Fintype.card_congr heq, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha_ne.symm, Finset.mem_univ aOne⟩),
      Finset.card_erase_of_mem (Finset.mem_univ aZero), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardC : Fintype.card C = Δ - 1 := by
    have heq : C ≃ {γ : Fin Δ // γ ∈ (Finset.univ : Finset (Fin Δ)).erase cDup} :=
      Equiv.subtypeEquivRight (fun γ => by simp)
    rw [Fintype.card_congr heq, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ cDup), Finset.card_univ, Fintype.card_fin]
  let imgEmb : Finset C := Finset.univ.image emb
  have himg_lt : imgEmb.card < (Finset.univ : Finset C).card := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Finset.card_univ,
      hcardS, hcardC]
    omega
  have hcompl_ne : (Finset.univ \ imgEmb).Nonempty := by
    rw [← Finset.card_pos]
    have hsc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ imgEmb)
    omega
  obtain ⟨cExtra, hcExtra_mem⟩ := hcompl_ne
  have hcExtra_not : ∀ s : S, emb s ≠ cExtra := by
    intro s hs
    exact (Finset.mem_sdiff.mp hcExtra_mem).2 (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
  let π : Fin Δ → Fin Δ := fun i =>
    if hiZ : i = aZero then cExtra.1
    else if hiO : i = aOne then cDup
    else (emb ⟨i, ⟨hiZ, hiO⟩⟩).1
  have hπ_zero : π aZero = cExtra.1 := by
    dsimp [π]; rw [dit_pos_eq rfl]
  have hπ_one : π aOne = cDup := by
    dsimp [π]; rw [dit_neg_eq ha_ne.symm, dit_pos_eq rfl]
  have hπ_inj : Function.Injective π := by
    intro x y hxy
    by_cases hxZ : x = aZero <;> by_cases hyZ : y = aZero
    · exact hxZ.trans hyZ.symm
    · subst hxZ
      by_cases hyO : y = aOne
      · subst hyO
        rw [hπ_zero, hπ_one] at hxy
        exact False.elim (cExtra.2 hxy)
      · have hπy : π y = (emb ⟨y, ⟨hyZ, hyO⟩⟩).1 := by
          dsimp [π]; rw [dit_neg_eq hyZ, dit_neg_eq hyO]
        rw [hπ_zero, hπy] at hxy
        exact False.elim (hcExtra_not ⟨y, ⟨hyZ, hyO⟩⟩ (Subtype.ext hxy.symm))
    · subst hyZ
      by_cases hxO : x = aOne
      · subst hxO
        rw [hπ_one, hπ_zero] at hxy
        exact False.elim (cExtra.2 hxy.symm)
      · have hπx : π x = (emb ⟨x, ⟨hxZ, hxO⟩⟩).1 := by
          dsimp [π]; rw [dit_neg_eq hxZ, dit_neg_eq hxO]
        rw [hπx, hπ_zero] at hxy
        exact False.elim (hcExtra_not ⟨x, ⟨hxZ, hxO⟩⟩ (Subtype.ext hxy))
    · by_cases hxO : x = aOne <;> by_cases hyO : y = aOne
      · exact hxO.trans hyO.symm
      · subst hxO
        have hπy : π y = (emb ⟨y, ⟨hyZ, hyO⟩⟩).1 := by
          dsimp [π]; rw [dit_neg_eq hyZ, dit_neg_eq hyO]
        rw [hπ_one, hπy] at hxy
        exact False.elim ((emb ⟨y, ⟨hyZ, hyO⟩⟩).2 hxy.symm)
      · subst hyO
        have hπx : π x = (emb ⟨x, ⟨hxZ, hxO⟩⟩).1 := by
          dsimp [π]; rw [dit_neg_eq hxZ, dit_neg_eq hxO]
        rw [hπx, hπ_one] at hxy
        exact False.elim ((emb ⟨x, ⟨hxZ, hxO⟩⟩).2 hxy)
      · have hπx : π x = (emb ⟨x, ⟨hxZ, hxO⟩⟩).1 := by
          dsimp [π]; rw [dit_neg_eq hxZ, dit_neg_eq hxO]
        have hπy : π y = (emb ⟨y, ⟨hyZ, hyO⟩⟩).1 := by
          dsimp [π]; rw [dit_neg_eq hyZ, dit_neg_eq hyO]
        rw [hπx, hπy] at hxy
        exact congrArg Subtype.val (hemb_inj (Subtype.ext hxy))
  obtain ⟨jHit, hjHit⟩ := exists_latinShift_eq (a := cExtra.1) (b := cDup) cExtra.2
  let σ : Fin (Δ - 1) ≃ Fin (Δ - 1) := Equiv.swap jDel jHit
  have hσ_del : σ jDel = jHit := Equiv.swap_apply_left jDel jHit
  refine ⟨fun i j => latinShift (π i) (σ j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i jL jR _ _ hj_ne hcol
    exact hj_ne (σ.injective (latinShift_injective_right (π i) hcol))
  · intro j iL iR _ _ hi_ne hcol
    exact hi_ne (hπ_inj (latinShift_injective_left (σ j) hcol))
  · intro j hnot_del
    dsimp only
    have hj_ne : j ≠ jDel := fun hj => hnot_del ⟨rfl, hj⟩
    rw [hπ_zero]
    intro hcol
    have hσ_eq := latinShift_injective_right cExtra.1 (hcol.trans hjHit.symm)
    rw [← hσ_del] at hσ_eq
    exact hj_ne (σ.injective hσ_eq)
  · intro j _
    dsimp only
    rw [hπ_one]
    exact latinShift_ne_self cDup (σ j)
  · intro i hi j
    dsimp only
    have hπI : π i = (emb ⟨i, hi⟩).1 := by
      dsimp [π]; rw [dit_neg_eq hi.1, dit_neg_eq hi.2]
    rw [hπI]
    exact latinShift_ne_self (emb ⟨i, hi⟩).1 (σ j)

private lemma bipartite_punctured_coloring_case_hit {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {aZero aOne iDel : Fin Δ} (ha_ne : aZero ≠ aOne) (jDel : Fin (Δ - 1))
    (cDup : Fin Δ)
    (emb : {i : Fin Δ // i ≠ aZero ∧ i ≠ aOne} → {γ : Fin Δ // γ ≠ cDup})
    (hemb_inj : Function.Injective emb)
    (hhit : iDel = aZero ∨ iDel = aOne) :
    ∃ kCol : Fin Δ → Fin (Δ - 1) → Fin Δ,
      (∀ i : Fin Δ, ∀ jL jR : Fin (Δ - 1),
        ¬ (i = iDel ∧ jL = jDel) → ¬ (i = iDel ∧ jR = jDel) → jL ≠ jR → kCol i jL ≠ kCol i jR) ∧
      (∀ j : Fin (Δ - 1), ∀ iL iR : Fin Δ,
        ¬ (iL = iDel ∧ j = jDel) → ¬ (iR = iDel ∧ j = jDel) → iL ≠ iR → kCol iL j ≠ kCol iR j) ∧
      (∀ j : Fin (Δ - 1), ¬ (aZero = iDel ∧ j = jDel) → kCol aZero j ≠ cDup) ∧
      (∀ j : Fin (Δ - 1), ¬ (aOne = iDel ∧ j = jDel) → kCol aOne j ≠ cDup) ∧
      (∀ (i : Fin Δ) (hi : i ≠ aZero ∧ i ≠ aOne) (j : Fin (Δ - 1)),
        kCol i j ≠ (emb ⟨i, hi⟩).1) := by
  rcases hhit with rfl | rfl
  · exact bipartite_punctured_coloring_case_zero hΔ ha_ne jDel cDup emb hemb_inj
  · let embSwap : {i : Fin Δ // i ≠ iDel ∧ i ≠ aZero} → {γ : Fin Δ // γ ≠ cDup} :=
      fun s => emb ⟨s.1, ⟨s.2.2, s.2.1⟩⟩
    have hembSwap_inj : Function.Injective embSwap := by
      intro sA sB hEq
      have hsub := hemb_inj hEq
      have hval : sA.1 = sB.1 :=
        congrArg (fun x : {i : Fin Δ // i ≠ aZero ∧ i ≠ iDel} => x.1) hsub
      exact Subtype.ext hval
    obtain ⟨kCol, hrow, hcol, h1, h0, hrest⟩ :=
      bipartite_punctured_coloring_case_zero hΔ ha_ne.symm jDel cDup embSwap hembSwap_inj
    refine ⟨kCol, hrow, hcol, h0, h1, fun i hi j => ?_⟩
    exact hrest i ⟨hi.2, hi.1⟩ j

/-- Coloring `K_{Δ, Δ - 1} - (iDel, jDel)` with two prescribed rows `aZero ≠ aOne` missing `cDup`
and all other rows `i` missing `(emb ⟨i, hi⟩).1 ≠ cDup`
(Subcase 2: `iDel ≠ aZero ∧ iDel ≠ aOne`). -/
private lemma bipartite_punctured_coloring_case_miss {Δ : ℕ}
    {aZero aOne iDel : Fin Δ} (ha_ne : aZero ≠ aOne) (jDel : Fin (Δ - 1))
    (cDup : Fin Δ)
    (emb : {i : Fin Δ // i ≠ aZero ∧ i ≠ aOne} → {γ : Fin Δ // γ ≠ cDup})
    (hemb_inj : Function.Injective emb)
    (hmiss : iDel ≠ aZero ∧ iDel ≠ aOne) :
    ∃ kCol : Fin Δ → Fin (Δ - 1) → Fin Δ,
      (∀ i : Fin Δ, ∀ jL jR : Fin (Δ - 1),
        ¬ (i = iDel ∧ jL = jDel) → ¬ (i = iDel ∧ jR = jDel) → jL ≠ jR → kCol i jL ≠ kCol i jR) ∧
      (∀ j : Fin (Δ - 1), ∀ iL iR : Fin Δ,
        ¬ (iL = iDel ∧ j = jDel) → ¬ (iR = iDel ∧ j = jDel) → iL ≠ iR → kCol iL j ≠ kCol iR j) ∧
      (∀ j : Fin (Δ - 1), ¬ (aZero = iDel ∧ j = jDel) → kCol aZero j ≠ cDup) ∧
      (∀ j : Fin (Δ - 1), ¬ (aOne = iDel ∧ j = jDel) → kCol aOne j ≠ cDup) ∧
      (∀ (i : Fin Δ) (hi : i ≠ aZero ∧ i ≠ aOne) (j : Fin (Δ - 1)),
        kCol i j ≠ (emb ⟨i, hi⟩).1) := by
  classical
  -- Since `aZero, aOne, iDel` are three distinct elements of `Fin Δ`, we have `3 ≤ Δ`.
  have hΔThree : 3 ≤ Δ := by
    have hc : ({aZero, aOne, iDel} : Finset (Fin Δ)).card ≤ (Finset.univ : Finset (Fin Δ)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have hnot1 : aZero ∉ ({aOne, iDel} : Finset (Fin Δ)) := by
      simp [ha_ne, hmiss.1.symm]
    have hnot2 : aOne ∉ ({iDel} : Finset (Fin Δ)) := by
      simp [hmiss.2.symm]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  let S := {i : Fin Δ // i ≠ aZero ∧ i ≠ aOne}
  let T := {j : Fin (Δ - 1) // j ≠ jDel}
  let C := {γ : Fin Δ // γ ≠ cDup}
  have hcardS : Fintype.card S = Δ - 2 := by
    have heq : S ≃ {i : Fin Δ // i ∈ ((Finset.univ : Finset (Fin Δ)).erase aZero).erase aOne} :=
      Equiv.subtypeEquivRight (fun i => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto)
    rw [Fintype.card_congr heq, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha_ne.symm, Finset.mem_univ aOne⟩),
      Finset.card_erase_of_mem (Finset.mem_univ aZero), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardT : Fintype.card T = Δ - 2 := by
    have heq : T ≃ {j : Fin (Δ - 1) // j ∈ (Finset.univ : Finset (Fin (Δ - 1))).erase jDel} :=
      Equiv.subtypeEquivRight (fun j => by simp)
    rw [Fintype.card_congr heq, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ jDel), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardC : Fintype.card C = Δ - 1 := by
    have heq : C ≃ {γ : Fin Δ // γ ∈ (Finset.univ : Finset (Fin Δ)).erase cDup} :=
      Equiv.subtypeEquivRight (fun γ => by simp)
    rw [Fintype.card_congr heq, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ cDup), Finset.card_univ, Fintype.card_fin]
  let μ : S ≃ T := Fintype.equivOfCardEq (hcardS.trans hcardT.symm)
  let isMatch : Fin Δ → Fin (Δ - 1) → Prop := fun i j =>
    ∃ hi : i ≠ aZero ∧ i ≠ aOne, (μ ⟨i, hi⟩).1 = j
  let isRem : Fin Δ → Fin (Δ - 1) → Prop := fun i j =>
    ¬ (i = iDel ∧ j = jDel) ∧ ¬ isMatch i j
  let E := {p : Fin Δ × Fin (Δ - 1) // isRem p.1 p.2}
  let src : E → Fin Δ := fun e => e.1.1
  let dst : E → Fin (Δ - 1) := fun e => e.1.2
  -- Left degree bound `≤ Δ - 1`, and `< Δ - 1` for every `s : S`.
  have hdegL_sub : ∀ i : Fin Δ,
      (Finset.univ.filter (fun e : E => src e = i)).image dst ⊆ Finset.univ :=
    fun _ => Finset.subset_univ _
  have hdst_inj_on_row : ∀ i : Fin Δ,
      Set.InjOn dst (Finset.univ.filter (fun e : E => src e = i)) := by
    intro i eA heA eB heB hdEq
    have hsA : eA.1.1 = i := (Finset.mem_filter.mp heA).2
    have hsB : eB.1.1 = i := (Finset.mem_filter.mp heB).2
    exact Subtype.ext (Prod.ext (hsA.trans hsB.symm) hdEq)
  have hdegL : ∀ i : Fin Δ, (Finset.univ.filter (fun e : E => src e = i)).card ≤ Δ - 1 := by
    intro i
    calc (Finset.univ.filter (fun e : E => src e = i)).card
        = ((Finset.univ.filter (fun e : E => src e = i)).image dst).card :=
          (Finset.card_image_of_injOn (hdst_inj_on_row i)).symm
      _ ≤ (Finset.univ : Finset (Fin (Δ - 1))).card := Finset.card_le_card (hdegL_sub i)
      _ = Δ - 1 := by rw [Finset.card_univ, Fintype.card_fin]
  have hdegL_S_lt : ∀ s : S, (Finset.univ.filter (fun e : E => src e = s.1)).card < Δ - 1 := by
    intro s
    have hsub_erase : (Finset.univ.filter (fun e : E => src e = s.1)).image dst ⊆
        (Finset.univ : Finset (Fin (Δ - 1))).erase (μ s).1 := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨e, heF, rfl⟩
      have hsEq : e.1.1 = s.1 := (Finset.mem_filter.mp heF).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hjEq
      apply e.2.2
      refine ⟨hsEq ▸ s.2, ?_⟩
      have hsubEq : (⟨e.1.1, hsEq ▸ s.2⟩ : S) = s := Subtype.ext hsEq
      rw [hsubEq]
      exact hjEq.symm
    calc (Finset.univ.filter (fun e : E => src e = s.1)).card
        = ((Finset.univ.filter (fun e : E => src e = s.1)).image dst).card :=
          (Finset.card_image_of_injOn (hdst_inj_on_row s.1)).symm
      _ ≤ ((Finset.univ : Finset (Fin (Δ - 1))).erase (μ s).1).card :=
          Finset.card_le_card hsub_erase
      _ = (Δ - 1) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      _ < Δ - 1 := by omega
  -- Exact right degree `= Δ - 1` for EVERY `j : Fin (Δ - 1)`!
  have hsrc_inj_on_col : ∀ j : Fin (Δ - 1),
      Set.InjOn src (Finset.univ.filter (fun e : E => dst e = j)) := by
    intro j eA heA eB heB hsEq
    have hdA : eA.1.2 = j := (Finset.mem_filter.mp heA).2
    have hdB : eB.1.2 = j := (Finset.mem_filter.mp heB).2
    exact Subtype.ext (Prod.ext hsEq (hdA.trans hdB.symm))
  have hdegR_eq : ∀ j : Fin (Δ - 1),
      (Finset.univ.filter (fun e : E => dst e = j)).card = Δ - 1 := by
    intro j
    rw [← Finset.card_image_of_injOn (hsrc_inj_on_col j)]
    by_cases hj : j = jDel
    · subst hj
      have himg : (Finset.univ.filter (fun e : E => dst e = j)).image src =
          (Finset.univ : Finset (Fin Δ)).erase iDel := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        constructor
        · rintro ⟨e, hdEq, hsEq⟩
          intro hi
          exact e.2.1 ⟨hsEq.trans hi, hdEq⟩
        · intro hi_ne
          have hrem : isRem i j := by
            refine ⟨fun h => hi_ne h.1, ?_⟩
            rintro ⟨hi, hμ⟩
            exact (μ ⟨i, hi⟩).2 hμ
          exact ⟨⟨(i, j), hrem⟩, rfl, rfl⟩
      rw [himg, Finset.card_erase_of_mem (Finset.mem_univ iDel), Finset.card_univ,
        Fintype.card_fin]
    · let sMatch : S := μ.symm ⟨j, hj⟩
      have himg : (Finset.univ.filter (fun e : E => dst e = j)).image src =
          (Finset.univ : Finset (Fin Δ)).erase sMatch.1 := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        constructor
        · rintro ⟨e, hdEq, hsEq⟩
          intro hiEq
          have heSrc : e.1.1 = sMatch.1 := hsEq.trans hiEq
          apply e.2.2
          refine ⟨heSrc ▸ sMatch.2, ?_⟩
          have hsubEq : (⟨e.1.1, heSrc ▸ sMatch.2⟩ : S) = sMatch := Subtype.ext heSrc
          dsimp [dst] at hdEq
          rw [hsubEq, hdEq]
          exact congrArg Subtype.val (μ.apply_symm_apply ⟨j, hj⟩)
        · intro hi_ne
          have hrem : isRem i j := by
            refine ⟨fun h => hj h.2, ?_⟩
            rintro ⟨hi, hμ⟩
            have hμT : μ ⟨i, hi⟩ = ⟨j, hj⟩ := Subtype.ext hμ
            have hsEq : (⟨i, hi⟩ : S) = sMatch := by
              dsimp [sMatch]; rw [← hμT, μ.symm_apply_apply]
            exact hi_ne (congrArg Subtype.val hsEq)
          exact ⟨⟨(i, j), hrem⟩, rfl, rfl⟩
      rw [himg, Finset.card_erase_of_mem (Finset.mem_univ sMatch.1), Finset.card_univ,
        Fintype.card_fin]
  have hdegR : ∀ j : Fin (Δ - 1),
      (Finset.univ.filter (fun e : E => dst e = j)).card ≤ Δ - 1 :=
    fun j => le_of_eq (hdegR_eq j)
  obtain ⟨rank, hrank⟩ := konig_bipartite_edge_coloring src dst (Δ - 1) hdegL hdegR
  -- Every `s : S` misses at least one color `miss s : Fin (Δ - 1)` in `rank`.
  have hex_miss : ∀ s : S, ∃ α : Fin (Δ - 1),
      ∀ e : E, src e = s.1 → rank e ≠ α := by
    intro s
    let usedS : Finset (Fin (Δ - 1)) :=
      (Finset.univ.filter (fun e : E => src e = s.1)).image rank
    have hlt_card : usedS.card < (Finset.univ : Finset (Fin (Δ - 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le (hdegL_S_lt s)
    have hne_compl : (Finset.univ \ usedS).Nonempty := by
      rw [← Finset.card_pos]
      have hsc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedS)
      omega
    obtain ⟨α, hα⟩ := hne_compl
    refine ⟨α, fun e hs heq => ?_⟩
    exact (Finset.mem_sdiff.mp hα).2
      (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs⟩, heq⟩)
  let miss : S → Fin (Δ - 1) := fun s => Classical.choose (hex_miss s)
  have hmiss_spec : ∀ (s : S) (e : E), src e = s.1 → rank e ≠ miss s :=
    fun s => Classical.choose_spec (hex_miss s)
  -- Since every `j : Fin (Δ - 1)` has exact degree `Δ - 1`, `miss : S → Fin (Δ - 1)` is injective!
  have hmiss_inj : Function.Injective miss := by
    intro sA sB hmEq
    by_contra hsNe
    set α : Fin (Δ - 1) := miss sA
    have hex_col : ∀ j : Fin (Δ - 1), ∃ e : E, dst e = j ∧ rank e = α := by
      intro j
      let ColJ := {e : E // e ∈ Finset.univ.filter (fun e : E => dst e = j)}
      have hcardCol : Fintype.card ColJ = Fintype.card (Fin (Δ - 1)) := by
        rw [Fintype.card_coe, hdegR_eq j, Fintype.card_fin]
      let fCol : ColJ → Fin (Δ - 1) := fun e => rank e.1
      have hfCol_inj : Function.Injective fCol := by
        intro x y hxy
        by_contra hxy_ne
        have hneE : x.1 ≠ y.1 := fun h => hxy_ne (Subtype.ext h)
        have hdX : dst x.1 = j := (Finset.mem_filter.mp x.2).2
        have hdY : dst y.1 = j := (Finset.mem_filter.mp y.2).2
        exact (hrank hneE).2 (hdX.trans hdY.symm) hxy
      obtain ⟨eJ, heJ⟩ := ((Fintype.bijective_iff_injective_and_card fCol).mpr
        ⟨hfCol_inj, hcardCol⟩).2 α
      exact ⟨eJ.1, (Finset.mem_filter.mp eJ.2).2, heJ⟩
    let rowOf : Fin (Δ - 1) → Fin Δ := fun j => src (Classical.choose (hex_col j))
    have hrowOf_inj : Function.Injective rowOf := by
      intro jA jB hrEq
      by_contra hjNe
      have hA := Classical.choose_spec (hex_col jA)
      have hB := Classical.choose_spec (hex_col jB)
      have hneE : Classical.choose (hex_col jA) ≠ Classical.choose (hex_col jB) := by
        intro heEq
        apply hjNe
        rw [← hA.1, ← hB.1, heEq]
      exact (hrank hneE).1 hrEq (hA.2.trans hB.2.symm)
    have havoidA : ∀ j : Fin (Δ - 1), rowOf j ≠ sA.1 := by
      intro j hj
      exact hmiss_spec sA _ hj (Classical.choose_spec (hex_col j)).2
    have havoidB : ∀ j : Fin (Δ - 1), rowOf j ≠ sB.1 := by
      intro j hj
      have hr : rank (Classical.choose (hex_col j)) = miss sB :=
        (Classical.choose_spec (hex_col j)).2.trans hmEq
      exact hmiss_spec sB _ hj hr
    exact false_of_inj_avoid_two (by omega : 2 ≤ Δ) rowOf hrowOf_inj
      (fun h => hsNe (Subtype.ext h)) havoidA havoidB
  -- Extend `miss s ↦ emb s` (`s : S`) to an injection (hence bijection) `ψ : Fin (Δ - 1) → C`.
  have hle_finC : Fintype.card (Fin (Δ - 1)) ≤ Fintype.card C := by
    rw [Fintype.card_fin, hcardC]
  obtain ⟨ψ, hψ_inj, hψ_eq⟩ := extend_partial_inj hle_finC miss emb hmiss_inj hemb_inj
  refine ⟨fun i j =>
    if hdel : i = iDel ∧ j = jDel then cDup
    else if hm : isMatch i j then cDup
    else (ψ (rank ⟨(i, j), ⟨hdel, hm⟩⟩)).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i jL jR hndL hndR hj_ne
    dsimp only
    rw [dit_neg_eq hndL, dit_neg_eq hndR]
    by_cases hmL : isMatch i jL <;> by_cases hmR : isMatch i jR
    · exfalso
      rcases hmL with ⟨hiL, hμL⟩
      rcases hmR with ⟨_, hμR⟩
      exact hj_ne (hμL.symm.trans hμR)
    · rw [dit_pos_eq hmL, dit_neg_eq hmR]
      exact Ne.symm (ψ _).2
    · rw [dit_neg_eq hmL, dit_pos_eq hmR]
      exact (ψ _).2
    · rw [dit_neg_eq hmL, dit_neg_eq hmR]
      intro hcol
      have hrankEq := hψ_inj (Subtype.ext hcol)
      have hneE : (⟨(i, jL), ⟨hndL, hmL⟩⟩ : E) ≠ ⟨(i, jR), ⟨hndR, hmR⟩⟩ :=
        fun h => hj_ne (Prod.mk.inj (Subtype.ext_iff.mp h)).2
      exact (hrank hneE).1 rfl hrankEq
  · intro j iL iR hndL hndR hi_ne
    dsimp only
    rw [dit_neg_eq hndL, dit_neg_eq hndR]
    by_cases hmL : isMatch iL j <;> by_cases hmR : isMatch iR j
    · exfalso
      rcases hmL with ⟨hiL, hμL⟩
      rcases hmR with ⟨hiR, hμR⟩
      have hμEq : μ ⟨iL, hiL⟩ = μ ⟨iR, hiR⟩ := Subtype.ext (hμL.trans hμR.symm)
      exact hi_ne (congrArg Subtype.val (μ.injective hμEq))
    · rw [dit_pos_eq hmL, dit_neg_eq hmR]
      exact Ne.symm (ψ _).2
    · rw [dit_neg_eq hmL, dit_pos_eq hmR]
      exact (ψ _).2
    · rw [dit_neg_eq hmL, dit_neg_eq hmR]
      intro hcol
      have hrankEq := hψ_inj (Subtype.ext hcol)
      have hneE : (⟨(iL, j), ⟨hndL, hmL⟩⟩ : E) ≠ ⟨(iR, j), ⟨hndR, hmR⟩⟩ :=
        fun h => hi_ne (Prod.mk.inj (Subtype.ext_iff.mp h)).1
      exact (hrank hneE).2 rfl hrankEq
  · intro j hnd
    dsimp only
    have hnm : ¬ isMatch aZero j := fun ⟨hi, _⟩ => hi.1 rfl
    rw [dit_neg_eq hnd, dit_neg_eq hnm]
    exact (ψ _).2
  · intro j hnd
    dsimp only
    have hnm : ¬ isMatch aOne j := fun ⟨hi, _⟩ => hi.2 rfl
    rw [dit_neg_eq hnd, dit_neg_eq hnm]
    exact (ψ _).2
  · intro i hi j
    dsimp only
    by_cases hdel : i = iDel ∧ j = jDel
    · rw [dit_pos_eq hdel]
      exact Ne.symm (emb ⟨i, hi⟩).2
    · rw [dit_neg_eq hdel]
      by_cases hm : isMatch i j
      · rw [dit_pos_eq hm]
        exact Ne.symm (emb ⟨i, hi⟩).2
      · rw [dit_neg_eq hm]
        intro hcol
        have hψs := hψ_eq ⟨i, hi⟩
        have hsubEq : ψ (rank ⟨(i, j), ⟨hdel, hm⟩⟩) = emb ⟨i, hi⟩ := Subtype.ext hcol
        rw [← hψs] at hsubEq
        exact hmiss_spec ⟨i, hi⟩ ⟨(i, j), ⟨hdel, hm⟩⟩ rfl (hψ_inj hsubEq)

/-- Deleting any internal `K_{Δ, Δ - 1}` edge `(inr (inl iDel), inr (inr jDel))` from
`meredithGraph G Δ v attach` when `IsEdgeCritical G Δ` yields a `Δ`-edge-colorable graph
(Grünewald–Steffen 1999, Theorem 2.1). -/
private lemma meredithGraph_deleteEdges_internal_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (hcrit : IsEdgeCritical G Δ)
    (v : V) (attach : V → Fin Δ)
    (hattach : ∀ ⦃wLeft wRight : V⦄, G.Adj v wLeft → G.Adj v wRight →
      attach wLeft = attach wRight → wLeft = wRight)
    (iDel : Fin Δ) (jDel : Fin (Δ - 1)) :
    IsEdgeColorable ((meredithGraph G Δ v attach).deleteEdges
      {s(Sum.inr (Sum.inl iDel), Sum.inr (Sum.inr jDel))}) Δ := by
  classical
  have hdeg_two := hcrit.two_le_degree v
  have hnb_ne : (G.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree]
    omega
  obtain ⟨wZero, hwZero_mem⟩ := hnb_ne
  have hvwZero : G.Adj v wZero := (G.mem_neighborFinset v wZero).mp hwZero_mem
  have hwZero_ne_v : wZero ≠ v := hvwZero.ne.symm
  let G' := G.deleteEdges {s(v, wZero)}
  obtain ⟨c⟩ := hcrit.delete_edge_colorable hvwZero
  -- In `G'`, `wZero` lost neighbor `v`, so `G'.degree wZero < Δ`.
  have hdeg_wZero_lt : G'.degree wZero < Δ := by
    have hsub : G'.neighborFinset wZero ⊆ (G.neighborFinset wZero).erase v := by
      intro z hz
      have hzad := (G'.mem_neighborFinset wZero z).mp hz
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hzad
      refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset wZero z).mpr hzad.1⟩
      intro hzv
      apply hzad.2
      rw [hzv, Sym2.eq_swap]
    have hc_le := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem ((G.mem_neighborFinset wZero v).mpr hvwZero.symm),
      card_neighborFinset_eq_degree] at hc_le
    have hw_hi := hcrit.degree_le wZero
    omega
  obtain ⟨cDup, hcDup_wZero⟩ := missingColors_nonempty_of_degree_lt G' c hdeg_wZero_lt
  have hcDup_not_v : cDup ∉ missingColors G' c v := by
    intro hcDup_v
    exact hcrit.not_colorable ⟨extendDeletedEdge G hvwZero c hcDup_v hcDup_wZero⟩
  have hex_wOne : ∃ wOne : V, G'.Adj v wOne ∧ c.color v wOne = cDup := by
    by_contra hnone
    push Not at hnone
    exact hcDup_not_v ((mem_missingColors_iff G' c v cDup).mpr hnone)
  obtain ⟨wOne, hvwOne', hc_wOne⟩ := hex_wOne
  have hvwOne : G.Adj v wOne := (deleteEdges_adj.mp hvwOne').1
  have hwOne_ne_wZero : wOne ≠ wZero := by
    intro heq
    exact (deleteEdges_adj.mp hvwOne').2 (heq ▸ Set.mem_singleton _)
  let aZero : Fin Δ := attach wZero
  let aOne : Fin Δ := attach wOne
  have ha_ne : aZero ≠ aOne := fun h => hwOne_ne_wZero.symm (hattach hvwZero hvwOne h)
  -- Build `emb : {i : Fin Δ // i ≠ aZero ∧ i ≠ aOne} → {γ : Fin Δ // γ ≠ cDup}` extending `c`.
  let RestW := {w : V // w ∈ ((G.neighborFinset v).erase wZero).erase wOne}
  let S := {i : Fin Δ // i ≠ aZero ∧ i ≠ aOne}
  let C := {γ : Fin Δ // γ ≠ cDup}
  have hRest_adj' : ∀ r : RestW, G'.Adj v r.1 := by
    intro r
    rcases Finset.mem_erase.mp r.2 with ⟨hneO, hmE⟩
    rcases Finset.mem_erase.mp hmE with ⟨hneZ, hmN⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨(G.mem_neighborFinset v r.1).mp hmN, ?_⟩
    intro hsEq
    rcases Sym2.eq_iff.mp hsEq with ⟨_, hrw⟩ | ⟨_, hrv⟩
    · exact hneZ hrw
    · exact ((G.mem_neighborFinset v r.1).mp hmN).ne hrv.symm
  let fRest : RestW → S := fun r =>
    ⟨attach r.1, ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
        (hattach ((G.mem_neighborFinset v r.1).mp (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).2)
          hvwZero h),
      fun h => (Finset.mem_erase.mp r.2).1
        (hattach ((G.mem_neighborFinset v r.1).mp (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).2)
          hvwOne h)⟩⟩
  let gRest : RestW → C := fun r =>
    ⟨c.color v r.1, fun h =>
      c.proper (hRest_adj' r) hvwOne' (Finset.mem_erase.mp r.2).1 (h.trans hc_wOne.symm)⟩
  have hfRest_inj : Function.Injective fRest := by
    intro rA rB hEq
    have hA := (G.mem_neighborFinset v rA.1).mp (Finset.mem_erase.mp (Finset.mem_erase.mp rA.2).2).2
    have hB := (G.mem_neighborFinset v rB.1).mp (Finset.mem_erase.mp (Finset.mem_erase.mp rB.2).2).2
    exact Subtype.ext (hattach hA hB (congrArg Subtype.val hEq))
  have hgRest_inj : Function.Injective gRest := by
    intro rA rB hEq
    by_contra hne
    have hne_val : rA.1 ≠ rB.1 := fun h => hne (Subtype.ext h)
    exact c.proper (hRest_adj' rA) (hRest_adj' rB) hne_val (congrArg Subtype.val hEq)
  have hcardSC : Fintype.card S ≤ Fintype.card C := by
    have heqS : S ≃ {i : Fin Δ // i ∈ ((Finset.univ : Finset (Fin Δ)).erase aZero).erase aOne} :=
      Equiv.subtypeEquivRight (fun i => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto)
    have heqC : C ≃ {γ : Fin Δ // γ ∈ (Finset.univ : Finset (Fin Δ)).erase cDup} :=
      Equiv.subtypeEquivRight (fun γ => by simp)
    rw [Fintype.card_congr heqS, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha_ne.symm, Finset.mem_univ aOne⟩),
      Finset.card_erase_of_mem (Finset.mem_univ aZero), Finset.card_univ, Fintype.card_fin,
      Fintype.card_congr heqC, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ cDup), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨emb, hemb_inj, hemb_eq⟩ :=
    extend_partial_inj hcardSC fRest gRest hfRest_inj hgRest_inj
  have hkCol_ex :
      ∃ kCol : Fin Δ → Fin (Δ - 1) → Fin Δ,
        (∀ i : Fin Δ, ∀ jL jR : Fin (Δ - 1),
          ¬ (i = iDel ∧ jL = jDel) → ¬ (i = iDel ∧ jR = jDel) → jL ≠ jR → kCol i jL ≠ kCol i jR) ∧
        (∀ j : Fin (Δ - 1), ∀ iL iR : Fin Δ,
          ¬ (iL = iDel ∧ j = jDel) → ¬ (iR = iDel ∧ j = jDel) → iL ≠ iR → kCol iL j ≠ kCol iR j) ∧
        (∀ j : Fin (Δ - 1), ¬ (aZero = iDel ∧ j = jDel) → kCol aZero j ≠ cDup) ∧
        (∀ j : Fin (Δ - 1), ¬ (aOne = iDel ∧ j = jDel) → kCol aOne j ≠ cDup) ∧
        (∀ (i : Fin Δ) (hi : i ≠ aZero ∧ i ≠ aOne) (j : Fin (Δ - 1)),
          kCol i j ≠ (emb ⟨i, hi⟩).1) := by
    by_cases hhit : iDel = aZero ∨ iDel = aOne
    · exact bipartite_punctured_coloring_case_hit hΔ ha_ne jDel cDup emb hemb_inj hhit
    · push Not at hhit
      exact bipartite_punctured_coloring_case_miss ha_ne jDel cDup emb hemb_inj hhit
  obtain ⟨kCol, hk_row, hk_col, hk_zero, hk_one, hk_rest⟩ := hkCol_ex
  let M' := (meredithGraph G Δ v attach).deleteEdges
    {s(Sum.inr (Sum.inl iDel), Sum.inr (Sum.inr jDel))}
  let attColor : V → Fin Δ := fun u => if u = wZero then cDup else c.color v u
  have hatt_eq_target : ∀ u : V, G.Adj v u →
      ((attach u = aZero ∧ attColor u = cDup) ∨
       (attach u = aOne ∧ attColor u = cDup) ∨
       (∃ hi : attach u ≠ aZero ∧ attach u ≠ aOne, attColor u = (emb ⟨attach u, hi⟩).1)) := by
    intro u hvu
    by_cases huZ : u = wZero
    · subst huZ
      exact Or.inl ⟨rfl, ite_pos_eq rfl _ _⟩
    · by_cases huO : u = wOne
      · subst huO
        exact Or.inr (Or.inl ⟨rfl, (ite_neg_eq huZ _ _).trans hc_wOne⟩)
      · right; right
        have hi : attach u ≠ aZero ∧ attach u ≠ aOne :=
          ⟨fun h => huZ (hattach hvu hvwZero h), fun h => huO (hattach hvu hvwOne h)⟩
        refine ⟨hi, ?_⟩
        dsimp [attColor]
        rw [ite_neg_eq huZ]
        have hr_mem : u ∈ ((G.neighborFinset v).erase wZero).erase wOne :=
          Finset.mem_erase.mpr ⟨huO, Finset.mem_erase.mpr ⟨huZ, (G.mem_neighborFinset v u).mpr hvu⟩⟩
        have heq := hemb_eq ⟨u, hr_mem⟩
        exact (congrArg Subtype.val heq).symm
  have hG'_inl_adj : ∀ (u w : {x : V // x ≠ v}), G.Adj u.1 w.1 → G'.Adj u.1 w.1 := by
    intro u w huw
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨huw, ?_⟩
    intro hsEq
    rcases Sym2.eq_iff.mp hsEq with ⟨huv, _⟩ | ⟨_, hvw⟩
    · exact u.2 huv
    · exact w.2 hvw
  refine ⟨{
    color := fun p q =>
      match p, q with
      | Sum.inl u, Sum.inl w => c.color u.1 w.1
      | Sum.inl u, Sum.inr (Sum.inl _) => attColor u.1
      | Sum.inr (Sum.inl _), Sum.inl u => attColor u.1
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => kCol i j
      | Sum.inr (Sum.inr j), Sum.inr (Sum.inl i) => kCol i j
      | _, _ => ⟨0, by omega⟩
    symm := fun p q => by
      rcases p with u | (i | j) <;> rcases q with w | (i' | j') <;>
        simp [c.symm]
    proper := fun p qLeft qRight hL hR hne => by
      have hL_M : (meredithGraph G Δ v attach).Adj p qLeft := (deleteEdges_adj.mp hL).1
      have hR_M : (meredithGraph G Δ v attach).Adj p qRight := (deleteEdges_adj.mp hR).1
      rcases p with u | (i | j)
      · rcases qLeft with wL | (iL | jL) <;> rcases qRight with wR | (iR | jR)
        · have hne_val : wL.1 ≠ wR.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
          exact c.proper (hG'_inl_adj u wL hL_M) (hG'_inl_adj u wR hR_M) hne_val
        · dsimp only [attColor]
          by_cases huZ : u.1 = wZero
          · rw [ite_pos_eq huZ]
            have hmissW := (mem_missingColors_iff G' c wZero cDup).mp hcDup_wZero wL.1
              (huZ ▸ hG'_inl_adj u wL hL_M)
            simpa [huZ] using hmissW
          · rw [ite_neg_eq huZ, c.symm v u.1]
            have huv' : G'.Adj u.1 v := by
              rw [deleteEdges_adj, Set.mem_singleton_iff]
              refine ⟨hR_M.1.symm, ?_⟩
              intro hsEq
              rcases Sym2.eq_iff.mp hsEq with ⟨huv, _⟩ | ⟨huw, _⟩
              · exact u.2 huv
              · exact huZ huw
            exact c.proper (hG'_inl_adj u wL hL_M) huv' wL.2
        · exact False.elim hR_M
        · dsimp only [attColor]
          by_cases huZ : u.1 = wZero
          · rw [ite_pos_eq huZ]
            have hmissW := (mem_missingColors_iff G' c wZero cDup).mp hcDup_wZero wR.1
              (huZ ▸ hG'_inl_adj u wR hR_M)
            exact Ne.symm (by simpa [huZ] using hmissW)
          · rw [ite_neg_eq huZ, c.symm v u.1]
            have huv' : G'.Adj u.1 v := by
              rw [deleteEdges_adj, Set.mem_singleton_iff]
              refine ⟨hL_M.1.symm, ?_⟩
              intro hsEq
              rcases Sym2.eq_iff.mp hsEq with ⟨huv, _⟩ | ⟨huw, _⟩
              · exact u.2 huv
              · exact huZ huw
            exact c.proper huv' (hG'_inl_adj u wR hR_M) (Ne.symm wR.2)
        · exfalso
          exact hne (congrArg (fun k => Sum.inr (Sum.inl k)) (hL_M.2.symm.trans hR_M.2))
        · exact False.elim hR_M
        · exact False.elim hL_M
        · exact False.elim hL_M
        · exact False.elim hL_M
      · rcases qLeft with wL | (iL | jL) <;> rcases qRight with wR | (iR | jR)
        · exfalso
          exact hne (congrArg Sum.inl (Subtype.ext (hattach hL_M.1 hR_M.1 (hL_M.2.trans hR_M.2.symm))))
        · exact False.elim hR_M
        · dsimp only
          have hndR : ¬ (i = iDel ∧ jR = jDel) := by
            rintro ⟨rfl, rfl⟩
            exact (deleteEdges_adj.mp hR).2 (Set.mem_singleton _)
          rcases hatt_eq_target wL.1 hL_M.1 with ⟨haZ, hcZ⟩ | ⟨haO, hcO⟩ | ⟨hiRest, hcRest⟩
          · have hiEq : i = aZero := hL_M.2.symm.trans haZ
            subst hiEq
            rw [hcZ]
            exact Ne.symm (hk_zero jR hndR)
          · have hiEq : i = aOne := hL_M.2.symm.trans haO
            subst hiEq
            rw [hcO]
            exact Ne.symm (hk_one jR hndR)
          · have hi' : i ≠ aZero ∧ i ≠ aOne := hL_M.2 ▸ hiRest
            rw [hcRest]
            have hsubEq : (⟨attach wL.1, hiRest⟩ : S) = ⟨i, hi'⟩ := Subtype.ext hL_M.2
            rw [hsubEq]
            exact Ne.symm (hk_rest i hi' jR)
        · exact False.elim hL_M
        · exact False.elim hL_M
        · exact False.elim hL_M
        · dsimp only
          have hndL : ¬ (i = iDel ∧ jL = jDel) := by
            rintro ⟨rfl, rfl⟩
            exact (deleteEdges_adj.mp hL).2 (Set.mem_singleton _)
          rcases hatt_eq_target wR.1 hR_M.1 with ⟨haZ, hcZ⟩ | ⟨haO, hcO⟩ | ⟨hiRest, hcRest⟩
          · have hiEq : i = aZero := hR_M.2.symm.trans haZ
            subst hiEq
            rw [hcZ]
            exact hk_zero jL hndL
          · have hiEq : i = aOne := hR_M.2.symm.trans haO
            subst hiEq
            rw [hcO]
            exact hk_one jL hndL
          · have hi' : i ≠ aZero ∧ i ≠ aOne := hR_M.2 ▸ hiRest
            rw [hcRest]
            have hsubEq : (⟨attach wR.1, hiRest⟩ : S) = ⟨i, hi'⟩ := Subtype.ext hR_M.2
            rw [hsubEq]
            exact hk_rest i hi' jL
        · exact False.elim hR_M
        · have hndL : ¬ (i = iDel ∧ jL = jDel) := by
            rintro ⟨rfl, rfl⟩
            exact (deleteEdges_adj.mp hL).2 (Set.mem_singleton _)
          have hndR : ¬ (i = iDel ∧ jR = jDel) := by
            rintro ⟨rfl, rfl⟩
            exact (deleteEdges_adj.mp hR).2 (Set.mem_singleton _)
          have hj_ne : jL ≠ jR := fun h => hne (congrArg (fun k => Sum.inr (Sum.inr k)) h)
          exact hk_row i jL jR hndL hndR hj_ne
      · rcases qLeft with _ | (iL | _) <;> rcases qRight with _ | (iR | _)
        · exact False.elim hL_M
        · exact False.elim hL_M
        · exact False.elim hL_M
        · exact False.elim hR_M
        · have hndL : ¬ (iL = iDel ∧ j = jDel) := by
            rintro ⟨rfl, rfl⟩
            apply (deleteEdges_adj.mp hL).2
            rw [Sym2.eq_swap]; exact Set.mem_singleton _
          have hndR : ¬ (iR = iDel ∧ j = jDel) := by
            rintro ⟨rfl, rfl⟩
            apply (deleteEdges_adj.mp hR).2
            rw [Sym2.eq_swap]; exact Set.mem_singleton _
          have hi_ne : iL ≠ iR := fun h => hne (congrArg (fun k => Sum.inr (Sum.inl k)) h)
          exact hk_col j iL iR hndL hndR hi_ne
        · exact False.elim hR_M
        · exact False.elim hL_M
        · exact False.elim hL_M
        · exact False.elim hL_M }⟩

/-- **Grünewald–Steffen Meredith Criticality Invariance Theorem** (*J. Graph Theory* 30, 1999,
Theorem 2.1): for `2 ≤ Δ` and any attachment map `attach : V → Fin Δ` injective on `N_G(v)`,
`G` is edge-`Δ`-critical if and only if `meredithGraph G Δ v attach` is edge-`Δ`-critical. -/
theorem meredithGraph_isEdgeCritical_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (v : V)
    (attach : V → Fin Δ)
    (hattach : ∀ ⦃wLeft wRight : V⦄, G.Adj v wLeft → G.Adj v wRight →
      attach wLeft = attach wRight → wLeft = wRight) :
    IsEdgeCritical G Δ ↔ IsEdgeCritical (meredithGraph G Δ v attach) Δ := by
  let M := meredithGraph G Δ v attach
  constructor
  · intro hG
    refine {
      no_isolated := fun p => by
        rcases p with u | (i | j)
        · rw [meredithGraph_degree_inl]
          exact hG.no_isolated u.1
        · have hb := (meredithGraph_degree_left_bounds G v attach hattach i).1
          omega
        · rw [meredithGraph_degree_right]
          omega
      degree_le := fun p => by
        rcases p with u | (i | j)
        · rw [meredithGraph_degree_inl]
          exact hG.degree_le u.1
        · exact (meredithGraph_degree_left_bounds G v attach hattach i).2
        · rw [meredithGraph_degree_right]
      exists_max_degree := ⟨Sum.inr (Sum.inr ⟨0, by omega⟩),
        meredithGraph_degree_right G Δ v attach ⟨0, by omega⟩⟩
      not_colorable := fun hcol =>
        hG.not_colorable ((meredithGraph_isEdgeColorable_iff G hΔ v attach hattach).mpr hcol)
      delete_edge_colorable := fun p q hpq => by
        rcases p with uP | (iP | jP) <;> rcases q with uQ | (iQ | jQ)
        · rw [meredithGraph_deleteEdges_inl_inl]
          refine (meredithGraph_isEdgeColorable_iff _ hΔ v attach ?_).mp
            (hG.delete_edge_colorable hpq)
          intro a b ha hb
          exact hattach (deleteEdges_adj.mp ha).1 (deleteEdges_adj.mp hb).1
        · rcases hpq with ⟨hvu, rfl⟩
          rw [meredithGraph_deleteEdges_inl_left]
          refine (meredithGraph_isEdgeColorable_iff _ hΔ v attach ?_).mp
            (hG.delete_edge_colorable hvu)
          intro a b ha hb
          exact hattach (deleteEdges_adj.mp ha).1 (deleteEdges_adj.mp hb).1
        · exact False.elim hpq
        · rcases hpq with ⟨hvu, rfl⟩
          rw [Sym2.eq_swap, meredithGraph_deleteEdges_inl_left]
          refine (meredithGraph_isEdgeColorable_iff _ hΔ v attach ?_).mp
            (hG.delete_edge_colorable hvu)
          intro a b ha hb
          exact hattach (deleteEdges_adj.mp ha).1 (deleteEdges_adj.mp hb).1
        · exact False.elim hpq
        · exact meredithGraph_deleteEdges_internal_colorable hΔ hG v attach hattach iP jQ
        · exact False.elim hpq
        · rw [Sym2.eq_swap]
          exact meredithGraph_deleteEdges_internal_colorable hΔ hG v attach hattach iQ jP
        · exact False.elim hpq }
  · intro hM
    have hnotG : ¬ IsEdgeColorable G Δ := fun hc =>
      hM.not_colorable ((meredithGraph_isEdgeColorable_iff G hΔ v attach hattach).mp hc)
    have hdeg_v_le : G.degree v ≤ Δ := by
      have hinj : Set.InjOn attach (G.neighborFinset v) := fun a ha b hb =>
        hattach ((G.mem_neighborFinset v a).mp ha) ((G.mem_neighborFinset v b).mp hb)
      calc G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
        _ = ((G.neighborFinset v).image attach).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin Δ)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Δ := by rw [Finset.card_univ, Fintype.card_fin]
    have hdeg_le_G : ∀ u : V, G.degree u ≤ Δ := by
      intro u
      by_cases hu : u = v
      · exact hu ▸ hdeg_v_le
      · rw [← meredithGraph_degree_inl G Δ v attach ⟨u, hu⟩]
        exact hM.degree_le (Sum.inl ⟨u, hu⟩)
    refine {
      no_isolated := fun u => by
        by_cases hu : u = v
        · subst hu
          by_contra hzero
          have hdeg0 : G.degree u = 0 := by omega
          have hno_nb : ∀ w : V, ¬ G.Adj u w := by
            intro w huw
            have hpos : 0 < (G.neighborFinset u).card :=
              Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr huw⟩
            rw [card_neighborFinset_eq_degree] at hpos
            omega
          let iZero : Fin Δ := ⟨0, by omega⟩
          let jZero : Fin (Δ - 1) := ⟨0, by omega⟩
          obtain ⟨cDel⟩ := hM.delete_edge_colorable
            (x := Sum.inr (Sum.inl iZero)) (y := Sum.inr (Sum.inr jZero)) trivial
          apply hnotG
          refine ⟨{
            color := fun x y =>
              if hx : x = u then ⟨0, by omega⟩
              else if hy : y = u then ⟨0, by omega⟩
              else cDel.color (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)
            symm := fun x y => by
              by_cases hx : x = u <;> by_cases hy : y = u <;> simp [hx, hy, cDel.symm]
            proper := fun a b d hab had hbd => by
              have ha : a ≠ u := fun h => hno_nb b (h ▸ hab)
              have hb : b ≠ u := fun h => hno_nb a (h ▸ hab.symm)
              have hd : d ≠ u := fun h => hno_nb a (h ▸ had.symm)
              rw [dit_neg_eq ha, dit_neg_eq hb, dit_neg_eq ha, dit_neg_eq hd]
              have habM : (M.deleteEdges {s(Sum.inr (Sum.inl iZero), Sum.inr (Sum.inr jZero))}).Adj
                  (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) := by
                rw [deleteEdges_adj, Set.mem_singleton_iff]
                exact ⟨hab, by simp⟩
              have hadM : (M.deleteEdges {s(Sum.inr (Sum.inl iZero), Sum.inr (Sum.inr jZero))}).Adj
                  (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨d, hd⟩) := by
                rw [deleteEdges_adj, Set.mem_singleton_iff]
                exact ⟨had, by simp⟩
              exact cDel.proper habM hadM (fun h => hbd (congrArg Subtype.val (Sum.inl.inj h))) }⟩
        · rw [← meredithGraph_degree_inl G Δ v attach ⟨u, hu⟩]
          exact hM.no_isolated (Sum.inl ⟨u, hu⟩)
      degree_le := hdeg_le_G
      exists_max_degree := by
        by_contra hnone
        push Not at hnone
        have hle_pred : ∀ u : V, G.degree u ≤ Δ - 1 := by
          intro u
          have := hdeg_le_G u
          have := hnone u
          omega
        have hvizing := vizing_edge_coloring_theorem G (Δ - 1) hle_pred
        have hsub : Δ - 1 + 1 = Δ := by omega
        rw [hsub] at hvizing
        exact hnotG hvizing
      not_colorable := hnotG
      delete_edge_colorable := fun x y hxy => by
        by_cases hx : x = v
        · subst hx
          have hy : y ≠ x := hxy.ne.symm
          have hadjM : M.Adj (Sum.inl ⟨y, hy⟩) (Sum.inr (Sum.inl (attach y))) := ⟨hxy, rfl⟩
          have hcolM := hM.delete_edge_colorable hadjM
          rw [meredithGraph_deleteEdges_inl_left] at hcolM
          refine (meredithGraph_isEdgeColorable_iff _ hΔ x attach ?_).mpr hcolM
          intro a b ha hb
          exact hattach (deleteEdges_adj.mp ha).1 (deleteEdges_adj.mp hb).1
        · by_cases hy : y = v
          · subst hy
            rw [Sym2.eq_swap]
            have hadjM : M.Adj (Sum.inl ⟨x, hx⟩) (Sum.inr (Sum.inl (attach x))) :=
              ⟨hxy.symm, rfl⟩
            have hcolM := hM.delete_edge_colorable hadjM
            rw [meredithGraph_deleteEdges_inl_left] at hcolM
            refine (meredithGraph_isEdgeColorable_iff _ hΔ y attach ?_).mpr hcolM
            intro a b ha hb
            exact hattach (deleteEdges_adj.mp ha).1 (deleteEdges_adj.mp hb).1
          · have hadjM : M.Adj (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) := hxy
            have hcolM := hM.delete_edge_colorable hadjM
            rw [meredithGraph_deleteEdges_inl_inl] at hcolM
            refine (meredithGraph_isEdgeColorable_iff _ hΔ v attach ?_).mpr hcolM
            intro a b ha hb
            exact hattach (deleteEdges_adj.mp ha).1 (deleteEdges_adj.mp hb).1 }

end CriticalityInvariance

section SteffenEquivalenceReduction

/-- **Steffen's Half-Order Independence Invariance Lemma** (Steffen 2018/2019, Lemma 2.6):
for any finite simple graph `G`, any vertex `v : V`, and any `2 ≤ Δ`, every independent set of
`G` has size at most `|V| / 2` if and only if every independent set of
`meredithGraph G Δ v attach` has size at most `|V'| / 2`. -/
theorem meredithGraph_half_indep_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (v : V)
    (attach : V → Fin Δ) :
    (∀ I : Finset V, IsIndepFinset G I → 2 * I.card ≤ Fintype.card V) ↔
    (∀ J : Finset (MeredithVert V v Δ),
      IsIndepFinset (meredithGraph G Δ v attach) J →
        2 * J.card ≤ Fintype.card (MeredithVert V v Δ)) := by
  let M := meredithGraph G Δ v attach
  have hcardM := meredithVert_card v hΔ
  have hv_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  constructor
  · intro hG J hJ
    rw [hcardM]
    let JG : Finset {u : V // u ≠ v} := Finset.univ.filter (fun u => (Sum.inl u : MeredithVert V v Δ) ∈ J)
    let JL : Finset (Fin Δ) := Finset.univ.filter (fun i => (Sum.inr (Sum.inl i) : MeredithVert V v Δ) ∈ J)
    let JR : Finset (Fin (Δ - 1)) :=
      Finset.univ.filter (fun j => (Sum.inr (Sum.inr j) : MeredithVert V v Δ) ∈ J)
    -- `J` decomposes into the images of `JG`, `JL`, `JR`.
    have hJ_card : J.card = JG.card + JL.card + JR.card := by
      let pG : Finset (MeredithVert V v Δ) := JG.image Sum.inl
      let pL : Finset (MeredithVert V v Δ) := JL.image (fun i => Sum.inr (Sum.inl i))
      let pR : Finset (MeredithVert V v Δ) := JR.image (fun j => Sum.inr (Sum.inr j))
      have hdisjGL : Disjoint pG pL := by
        rw [Finset.disjoint_left]
        intro x hxG hxL
        rcases Finset.mem_image.mp hxG with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hxL with ⟨_, _, hEq⟩
        exact nomatch hEq
      have hdisjGR : Disjoint (pG ∪ pL) pR := by
        rw [Finset.disjoint_left]
        intro x hxGL hxR
        rcases Finset.mem_image.mp hxR with ⟨_, _, rfl⟩
        rcases Finset.mem_union.mp hxGL with hxG | hxL
        · rcases Finset.mem_image.mp hxG with ⟨_, _, hEq⟩
          exact nomatch hEq
        · rcases Finset.mem_image.mp hxL with ⟨_, _, hEq⟩
          exact nomatch hEq
      have hunion : (pG ∪ pL) ∪ pR = J := by
        ext q
        simp only [Finset.mem_union, pG, pL, pR, Finset.mem_image, JG, JL, JR,
          Finset.mem_filter, Finset.mem_univ, true_and]
        rcases q with u | (i | j)
        · constructor
          · rintro ((⟨u', hu', hEq⟩ | ⟨_, _, hEq⟩) | ⟨_, _, hEq⟩)
            · cases hEq; exact hu'
            · exact nomatch hEq
            · exact nomatch hEq
          · intro hq
            exact Or.inl (Or.inl ⟨u, hq, rfl⟩)
        · constructor
          · rintro ((⟨_, _, hEq⟩ | ⟨i', hi', hEq⟩) | ⟨_, _, hEq⟩)
            · exact nomatch hEq
            · cases hEq; exact hi'
            · exact nomatch hEq
          · intro hq
            exact Or.inl (Or.inr ⟨i, hq, rfl⟩)
        · constructor
          · rintro ((⟨_, _, hEq⟩ | ⟨_, _, hEq⟩) | ⟨j', hj', hEq⟩)
            · exact nomatch hEq
            · exact nomatch hEq
            · cases hEq; exact hj'
          · intro hq
            exact Or.inr ⟨j, hq, rfl⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisjGR, Finset.card_union_of_disjoint hdisjGL,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    let IG : Finset V := JG.image Subtype.val
    have hIG_card : IG.card = JG.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hv_not_IG : v ∉ IG := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨u, _, huEq⟩
      exact u.2 huEq
    have hIG_indep : IsIndepFinset G IG := by
      intro x y hx hy
      rcases Finset.mem_image.mp hx with ⟨uX, huX, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨uY, huY, rfl⟩
      exact hJ (Finset.mem_filter.mp huX).2 (Finset.mem_filter.mp huY).2
    have hIG_le : 2 * JG.card ≤ Fintype.card V := by
      rw [← hIG_card]
      exact hG IG hIG_indep
    by_cases hJL_ne : JL.Nonempty
    · obtain ⟨iMem, hiMem⟩ := hJL_ne
      have hJR_empty : JR = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        exact hJ (Finset.mem_filter.mp hiMem).2 (Finset.mem_filter.mp hj).2 trivial
      have hJR_card : JR.card = 0 := by rw [hJR_empty]; rfl
      have hJL_le : JL.card ≤ Δ := by
        calc JL.card ≤ (Finset.univ : Finset (Fin Δ)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Δ := by rw [Finset.card_univ, Fintype.card_fin]
      by_cases hJL_full : JL.card = Δ
      · -- Every `i : Fin Δ` belongs to `JL`, so no vertex in `IG` can be adjacent to `v`!
        have hJL_univ : JL = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          rw [hJL_full, Finset.card_univ, Fintype.card_fin]
        have hins_indep : IsIndepFinset G (insert v IG) := by
          intro x y hx hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxI
          · rcases Finset.mem_insert.mp hy with rfl | hyI
            · exact G.loopless.irrefl _ hxy
            · rcases Finset.mem_image.mp hyI with ⟨uY, huY, rfl⟩
              have hiAll : Sum.inr (Sum.inl (attach uY.1)) ∈ J := by
                have hm : attach uY.1 ∈ JL := hJL_univ ▸ Finset.mem_univ _
                exact (Finset.mem_filter.mp hm).2
              exact hJ (Finset.mem_filter.mp huY).2 hiAll ⟨hxy, rfl⟩
          · rcases Finset.mem_insert.mp hy with rfl | hyI
            · rcases Finset.mem_image.mp hxI with ⟨uX, huX, rfl⟩
              have hiAll : Sum.inr (Sum.inl (attach uX.1)) ∈ J := by
                have hm : attach uX.1 ∈ JL := hJL_univ ▸ Finset.mem_univ _
                exact (Finset.mem_filter.mp hm).2
              exact hJ (Finset.mem_filter.mp huX).2 hiAll ⟨hxy.symm, rfl⟩
            · exact hIG_indep hxI hyI hxy
        have hins_le := hG (insert v IG) hins_indep
        rw [Finset.card_insert_of_notMem hv_not_IG, hIG_card] at hins_le
        omega
      · omega
    · have hJL_empty : JL = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJL_ne
      have hJL_card : JL.card = 0 := by rw [hJL_empty]; rfl
      have hJR_le : JR.card ≤ Δ - 1 := by
        calc JR.card ≤ (Finset.univ : Finset (Fin (Δ - 1))).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = Δ - 1 := by rw [Finset.card_univ, Fintype.card_fin]
      omega
  · intro hM I hI
    by_cases hvI : v ∈ I
    · let subI : Finset {u : V // u ≠ v} :=
        Finset.univ.filter (fun u => u.1 ∈ I.erase v)
      have hsub_card : subI.card = I.card - 1 := by
        have himg : subI.image Subtype.val = I.erase v := by
          ext x
          simp only [Finset.mem_image, subI, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          constructor
          · rintro ⟨u, ⟨hne, hxI⟩, rfl⟩
            exact ⟨hne, hxI⟩
          · rintro ⟨hne, hxI⟩
            exact ⟨⟨x, hne⟩, ⟨hne, hxI⟩, rfl⟩
        rw [← Finset.card_image_of_injective subI Subtype.val_injective, himg,
          Finset.card_erase_of_mem hvI]
      let pG : Finset (MeredithVert V v Δ) := subI.image Sum.inl
      let pL : Finset (MeredithVert V v Δ) :=
        (Finset.univ : Finset (Fin Δ)).image (fun i => Sum.inr (Sum.inl i))
      have hdisj : Disjoint pG pL := by
        rw [Finset.disjoint_left]
        intro q hqG hqL
        rcases Finset.mem_image.mp hqG with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hqL with ⟨_, _, hEq⟩
        exact nomatch hEq
      have hJ_indep : IsIndepFinset M (pG ∪ pL) := by
        intro p q hp hq hpq
        rcases Finset.mem_union.mp hp with hpG | hpL <;>
          rcases Finset.mem_union.mp hq with hqG | hqL
        · rcases Finset.mem_image.mp hpG with ⟨uP, huP, rfl⟩
          rcases Finset.mem_image.mp hqG with ⟨uQ, huQ, rfl⟩
          exact hI (Finset.mem_erase.mp (Finset.mem_filter.mp huP).2).2
            (Finset.mem_erase.mp (Finset.mem_filter.mp huQ).2).2 hpq
        · rcases Finset.mem_image.mp hpG with ⟨uP, huP, rfl⟩
          rcases Finset.mem_image.mp hqL with ⟨_, _, rfl⟩
          exact hI hvI (Finset.mem_erase.mp (Finset.mem_filter.mp huP).2).2 hpq.1
        · rcases Finset.mem_image.mp hpL with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hqG with ⟨uQ, huQ, rfl⟩
          exact hI hvI (Finset.mem_erase.mp (Finset.mem_filter.mp huQ).2).2 hpq.1
        · rcases Finset.mem_image.mp hpL with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hqL with ⟨_, _, rfl⟩
          exact hpq
      have hle := hM (pG ∪ pL) hJ_indep
      have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨v, hvI⟩
      rw [hcardM, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective, hsub_card,
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin] at hle
      omega
    · let subI : Finset {u : V // u ≠ v} := Finset.univ.filter (fun u => u.1 ∈ I)
      have hsub_card : subI.card = I.card := by
        have himg : subI.image Subtype.val = I := by
          ext x
          simp only [Finset.mem_image, subI, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, huI, rfl⟩; exact huI
          · intro hxI
            have hne : x ≠ v := fun h => hvI (h ▸ hxI)
            exact ⟨⟨x, hne⟩, hxI, rfl⟩
        rw [← Finset.card_image_of_injective subI Subtype.val_injective, himg]
      let pG : Finset (MeredithVert V v Δ) := subI.image Sum.inl
      let pR : Finset (MeredithVert V v Δ) :=
        (Finset.univ : Finset (Fin (Δ - 1))).image (fun j => Sum.inr (Sum.inr j))
      have hdisj : Disjoint pG pR := by
        rw [Finset.disjoint_left]
        intro q hqG hqR
        rcases Finset.mem_image.mp hqG with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hqR with ⟨_, _, hEq⟩
        exact nomatch hEq
      have hJ_indep : IsIndepFinset M (pG ∪ pR) := by
        intro p q hp hq hpq
        rcases Finset.mem_union.mp hp with hpG | hpR <;>
          rcases Finset.mem_union.mp hq with hqG | hqR
        · rcases Finset.mem_image.mp hpG with ⟨uP, huP, rfl⟩
          rcases Finset.mem_image.mp hqG with ⟨uQ, huQ, rfl⟩
          exact hI (Finset.mem_filter.mp huP).2 (Finset.mem_filter.mp huQ).2 hpq
        · rcases Finset.mem_image.mp hpG with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hqR with ⟨_, _, rfl⟩
          exact hpq
        · rcases Finset.mem_image.mp hpR with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hqG with ⟨_, _, rfl⟩
          exact hpq
        · rcases Finset.mem_image.mp hpR with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hqR with ⟨_, _, rfl⟩
          exact hpq
      have hle := hM (pG ∪ pR) hJ_indep
      rw [hcardM, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective, hsub_card,
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin] at hle
      omega

/-- Phase 1 of Meredith reduction: eliminating all vertices of degree `< Δ - 1` by induction on
`|{u | G.degree u < Δ - 1}|` while preserving `IsEdgeCritical · Δ` and half-order independence. -/
theorem exists_min_degree_pred_meredith_equiv {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEdgeCritical G Δ →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
        IsEdgeCritical H Δ ∧
        (∀ w : W, Δ - 1 ≤ H.degree w) ∧
        ((∀ I : Finset V, IsIndepFinset G I → 2 * I.card ≤ Fintype.card V) ↔
         (∀ J : Finset W, IsIndepFinset H J → 2 * J.card ≤ Fintype.card W)) := by
  have step : ∀ (cnt : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEdgeCritical G Δ →
      (Finset.univ.filter (fun u : V => G.degree u < Δ - 1)).card = cnt →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
        IsEdgeCritical H Δ ∧
        (∀ w : W, Δ - 1 ≤ H.degree w) ∧
        ((∀ I : Finset V, IsIndepFinset G I → 2 * I.card ≤ Fintype.card V) ↔
         (∀ J : Finset W, IsIndepFinset H J → 2 * J.card ≤ Fintype.card W)) := by
    intro cnt
    induction cnt with
    | zero =>
      intro V _ _ G _ hcrit hzero
      refine ⟨V, inferInstance, inferInstance, G, inferInstance, hcrit, ?_, Iff.rfl⟩
      intro w
      by_contra hlt
      push Not at hlt
      have hm : w ∈ Finset.univ.filter (fun u : V => G.degree u < Δ - 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩
      have hpos := Finset.card_pos.mpr ⟨w, hm⟩
      omega
    | succ m ih =>
      intro V _ _ G _ hcrit hcard
      have hne : (Finset.univ.filter (fun u : V => G.degree u < Δ - 1)).Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨v, hvF⟩ := hne
      have hv_lt : G.degree v < Δ - 1 := (Finset.mem_filter.mp hvF).2
      obtain ⟨attach, hattach⟩ := exists_meredithAttach G (by omega) v (hcrit.degree_le v)
      have _ := hv_lt
      let V' : Type := MeredithVert V v Δ
      let G' := meredithGraph G Δ v attach
      have hcrit' : IsEdgeCritical G' Δ :=
        (meredithGraph_isEdgeCritical_iff G hΔ v attach hattach).mp hcrit
      have hind' := meredithGraph_half_indep_iff G hΔ v attach
      -- Count vertices of degree `< Δ - 1` in `G'`: strictly `m`!
      have hcard' : (Finset.univ.filter (fun q : V' => G'.degree q < Δ - 1)).card = m := by
        let lowV' := Finset.univ.filter (fun q : V' => G'.degree q < Δ - 1)
        let lowErased := (Finset.univ.filter (fun u : V => G.degree u < Δ - 1)).erase v
        have hinj : Set.InjOn (fun q : V' =>
            match q with
            | Sum.inl u => u.1
            | Sum.inr _ => v) lowV' := by
          intro p hp q hq hEq
          have hpD : G'.degree p < Δ - 1 := (Finset.mem_filter.mp hp).2
          have hqD : G'.degree q < Δ - 1 := (Finset.mem_filter.mp hq).2
          rcases p with uP | (iP | jP)
          · rcases q with uQ | (iQ | jQ)
            · exact congrArg Sum.inl (Subtype.ext hEq)
            · exfalso
              have := (meredithGraph_degree_left_bounds G v attach hattach iQ).1
              dsimp only [G'] at hqD
              omega
            · exfalso
              have := meredithGraph_degree_right G Δ v attach jQ
              dsimp only [G'] at hqD
              omega
          · exfalso
            have := (meredithGraph_degree_left_bounds G v attach hattach iP).1
            dsimp only [G'] at hpD
            omega
          · exfalso
            have := meredithGraph_degree_right G Δ v attach jP
            dsimp only [G'] at hpD
            omega
        have himg : lowV'.image (fun q : V' =>
            match q with
            | Sum.inl u => u.1
            | Sum.inr _ => v) = lowErased := by
          ext x
          simp only [Finset.mem_image, lowV', lowErased, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_erase]
          constructor
          · rintro ⟨q, hqlt, rfl⟩
            rcases q with u | (i | j)
            · rw [meredithGraph_degree_inl] at hqlt
              exact ⟨u.2, hqlt⟩
            · exfalso
              have := (meredithGraph_degree_left_bounds G v attach hattach i).1
              dsimp only [G'] at hqlt
              omega
            · exfalso
              have := meredithGraph_degree_right G Δ v attach j
              dsimp only [G'] at hqlt
              omega
          · rintro ⟨hx_ne, hx_lt⟩
            refine ⟨Sum.inl ⟨x, hx_ne⟩, ?_, rfl⟩
            rwa [meredithGraph_degree_inl]
        rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_erase_of_mem hvF, hcard]
        rfl
      obtain ⟨W, hFW, hDW, H, hDRH, hcritH, hminH, hiffH⟩ := ih V' G' hcrit' hcard'
      exact ⟨W, hFW, hDW, H, hDRH, hcritH, hminH, hind'.trans hiffH⟩
  intro V _ _ G _ hcrit
  exact step _ V G hcrit rfl

/-- Phase 2 of Meredith reduction: iterating Meredith replacements `steps` times at degree-`Δ`
vertices preserves `δ(H) ≥ Δ - 1` and keeps `|{w | H.degree w = Δ - 1}|` invariant while growing
`|W| = |V| + steps * (2 * Δ - 2)`. -/
theorem exists_amplified_meredith_equiv {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcrit : IsEdgeCritical G Δ) (hmin : ∀ u : V, Δ - 1 ≤ G.degree u) (steps : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      IsEdgeCritical H Δ ∧
      (∀ w : W, Δ - 1 ≤ H.degree w) ∧
      (Finset.univ.filter (fun w : W => H.degree w = Δ - 1)).card =
        (Finset.univ.filter (fun u : V => G.degree u = Δ - 1)).card ∧
      Fintype.card W = Fintype.card V + steps * (2 * Δ - 2) ∧
      ((∀ I : Finset V, IsIndepFinset G I → 2 * I.card ≤ Fintype.card V) ↔
       (∀ J : Finset W, IsIndepFinset H J → 2 * J.card ≤ Fintype.card W)) := by
  induction steps with
  | zero =>
    exact ⟨V, inferInstance, inferInstance, G, inferInstance, hcrit, hmin, rfl, by simp, Iff.rfl⟩
  | succ s ih =>
    obtain ⟨W, hFW, hDW, H, hDRH, hcritH, hminH, hpredH, hcardW, hiffH⟩ := ih
    obtain ⟨v, hv_max⟩ := hcritH.exists_max_degree
    obtain ⟨attach, hattach⟩ := exists_meredithAttach H (by omega) v (hcritH.degree_le v)
    let W' : Type := MeredithVert W v Δ
    let H' := meredithGraph H Δ v attach
    have hcrit' : IsEdgeCritical H' Δ :=
      (meredithGraph_isEdgeCritical_iff H hΔ v attach hattach).mp hcritH
    have hmin' : ∀ q : W', Δ - 1 ≤ H'.degree q := by
      intro q
      rcases q with u | (i | j)
      · rw [meredithGraph_degree_inl]; exact hminH u.1
      · rw [meredithGraph_degree_left_of_max H v attach hattach hv_max i]; omega
      · rw [meredithGraph_degree_right]; omega
    have hpred' : (Finset.univ.filter (fun q : W' => H'.degree q = Δ - 1)).card =
        (Finset.univ.filter (fun w : W => H.degree w = Δ - 1)).card := by
      let predW' := Finset.univ.filter (fun q : W' => H'.degree q = Δ - 1)
      let predW := Finset.univ.filter (fun w : W => H.degree w = Δ - 1)
      have hinj : Set.InjOn (fun q : W' =>
          match q with
          | Sum.inl u => u.1
          | Sum.inr _ => v) predW' := by
        intro p hp q hq hEq
        have hpD : H'.degree p = Δ - 1 := (Finset.mem_filter.mp hp).2
        have hqD : H'.degree q = Δ - 1 := (Finset.mem_filter.mp hq).2
        rcases p with uP | (iP | jP)
        · rcases q with uQ | (iQ | jQ)
          · exact congrArg Sum.inl (Subtype.ext hEq)
          · exfalso
            rw [meredithGraph_degree_left_of_max H v attach hattach hv_max iQ] at hqD
            omega
          · exfalso
            rw [meredithGraph_degree_right] at hqD
            omega
        · exfalso
          rw [meredithGraph_degree_left_of_max H v attach hattach hv_max iP] at hpD
          omega
        · exfalso
          rw [meredithGraph_degree_right] at hpD
          omega
      have himg : predW'.image (fun q : W' =>
          match q with
          | Sum.inl u => u.1
          | Sum.inr _ => v) = predW := by
        ext x
        simp only [Finset.mem_image, predW', predW, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, hqEq, rfl⟩
          rcases q with u | (i | j)
          · rwa [meredithGraph_degree_inl] at hqEq
          · exfalso
            rw [meredithGraph_degree_left_of_max H v attach hattach hv_max i] at hqEq
            omega
          · exfalso
            rw [meredithGraph_degree_right] at hqEq
            omega
        · intro hxEq
          have hx_ne : x ≠ v := by
            intro hxv
            rw [hxv, hv_max] at hxEq
            omega
          refine ⟨Sum.inl ⟨x, hx_ne⟩, ?_, rfl⟩
          rwa [meredithGraph_degree_inl]
      rw [← Finset.card_image_of_injOn hinj, himg]
    have hcard' : Fintype.card W' = Fintype.card V + (s + 1) * (2 * Δ - 2) := by
      have hcM := meredithVert_card (V := W) v hΔ
      have hw_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
      change Fintype.card (MeredithVert W v Δ) = Fintype.card V + (s + 1) * (2 * Δ - 2)
      rw [hcM, hcardW]
      have htwo : 2 ≤ 2 * Δ := by omega
      have hstep_ring : s * (2 * Δ - 2) + (2 * Δ - 2) = (s + 1) * (2 * Δ - 2) := by ring
      omega
    have hiff' := meredithGraph_half_indep_iff H hΔ v attach
    exact ⟨W', inferInstance, inferInstance, H', inferInstance,
      hcrit', hmin', hpred'.trans hpredH, hcard', hiffH.trans hiff'⟩

/-- Steffen's sharpened subclass of edge-`Δ`-critical simple graphs at tolerance `ε`:
minimum degree `≥ Δ - 1`, satisfying Vizing's Average Degree Conjecture `(Δ - 1) |V| + 3 ≤ ∑ deg`,
average degree strictly above `Δ - ε`, and every independent set already having ratio strictly
below `1 / 2 + ε`. -/
structure IsAlmostRegularAlmostHalfCritical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (ε : ℚ) : Prop where
  critical : IsEdgeCritical G Δ
  min_degree_ge_pred : ∀ u : V, Δ - 1 ≤ G.degree u
  satisfies_vizing_avg_deg : (Δ - 1) * Fintype.card V + 3 ≤ ∑ u : V, G.degree u
  avg_deg_gt : ((Δ : ℚ) - ε) * (Fintype.card V : ℚ) < ∑ u : V, (G.degree u : ℚ)
  indep_ratio_lt : ∀ J : Finset V, IsIndepFinset G J →
    (J.card : ℚ) < ((1 : ℚ) / 2 + ε) * (Fintype.card V : ℚ)

/-- Every edge-`Δ`-critical simple graph (`2 ≤ Δ`) admits a Meredith extension belonging to
`IsAlmostRegularAlmostHalfCritical · Δ ε` with equivalent half-order independence bound. -/
theorem exists_almostRegularAlmostHalf_meredith_equiv {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {ε : ℚ} (hε : 0 < ε)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcrit : IsEdgeCritical G Δ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      IsAlmostRegularAlmostHalfCritical H Δ ε ∧
      ((∀ I : Finset V, IsIndepFinset G I → 2 * I.card ≤ Fintype.card V) ↔
       (∀ J : Finset W, IsIndepFinset H J → 2 * J.card ≤ Fintype.card W)) := by
  obtain ⟨WBase, hFWB, hDWB, HBase, hDRHB, hcritB, hminB, hiffB⟩ :=
    exists_min_degree_pred_meredith_equiv hΔ V G hcrit
  let kPred : ℕ := (Finset.univ.filter (fun u : WBase => HBase.degree u = Δ - 1)).card
  -- Choose `steps` large enough that `kPred + 3 ≤ |W|` AND `(kPred : ℚ) < ε * |W|`.
  let target : ℚ := ((kPred + 1 : ℕ) : ℚ) / ε
  let steps : ℕ := max (kPred + 3) (target.num.natAbs + 1)
  have hsteps_ge_k : kPred + 3 ≤ steps := le_max_left _ _
  have hsteps_gt_target : target < (steps : ℚ) := by
    let kNat : ℕ := target.num.natAbs
    have hden_pos : (0 : ℚ) < (target.den : ℚ) := by exact_mod_cast target.den_pos
    have hden1 : (1 : ℚ) ≤ (target.den : ℚ) := by exact_mod_cast target.den_pos
    have hnum_le : (target.num : ℚ) ≤ ((kNat : ℤ) : ℚ) :=
      (Int.cast_le (R := ℚ)).mpr Int.le_natAbs
    rw [Int.cast_natCast] at hnum_le
    have hnn : (0 : ℚ) ≤ (kNat : ℚ) := Nat.cast_nonneg kNat
    have hdiv_le : target ≤ (kNat : ℚ) := by
      calc target = (target.num : ℚ) / (target.den : ℚ) := (Rat.num_div_den target).symm
        _ ≤ (kNat : ℚ) := (div_le_iff₀ hden_pos).mpr (by nlinarith)
    have hlt_steps : (kNat : ℚ) < (steps : ℚ) := by
      have hnat_lt : kNat < steps := by
        have : kNat + 1 ≤ steps := le_max_right _ _
        omega
      exact_mod_cast hnat_lt
    exact lt_of_le_of_lt hdiv_le hlt_steps
  obtain ⟨W, hFW, hDW, H, hDRH, hcritH, hminH, hpredH, hcardW, hiffAmp⟩ :=
    exists_amplified_meredith_equiv hΔ WBase HBase hcritB hminB steps
  have hsteps_le_W : steps ≤ Fintype.card W := by
    rw [hcardW]
    have hmul : steps * 1 ≤ steps * (2 * Δ - 2) := Nat.mul_le_mul_left steps (by omega)
    omega
  have hk_add_three_le_W : kPred + 3 ≤ Fintype.card W := le_trans hsteps_ge_k hsteps_le_W
  have hk_lt_eps_W : (kPred : ℚ) < ε * (Fintype.card W : ℚ) := by
    have ht : ((kPred + 1 : ℕ) : ℚ) < (steps : ℚ) * ε := (div_lt_iff₀ hε).mp hsteps_gt_target
    have hstQ : (steps : ℚ) ≤ (Fintype.card W : ℚ) := by exact_mod_cast hsteps_le_W
    push_cast at ht
    nlinarith
  -- Pointwise degree lower bound `Δ ≤ H.degree w + (if H.degree w = Δ - 1 then 1 else 0)`.
  have hpt_deg : ∀ w : W, Δ ≤ H.degree w + (if H.degree w = Δ - 1 then 1 else 0) := by
    intro w
    have hlo := hminH w
    split_ifs <;> omega
  have hsum_univ : Δ * Fintype.card W ≤ (∑ w : W, H.degree w) + kPred := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun w _ => hpt_deg w)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      Finset.sum_add_distrib] at hsum
    have hfilt : ∑ w : W, (if H.degree w = Δ - 1 then 1 else 0) = kPred := by
      dsimp only [kPred]
      rw [← hpredH, ← Finset.sum_filter]
      simp
    rwa [hfilt] at hsum
  have hvizing_avg : (Δ - 1) * Fintype.card W + 3 ≤ ∑ w : W, H.degree w := by
    have hsplit : (Δ - 1) * Fintype.card W + Fintype.card W = Δ * Fintype.card W := by
      calc (Δ - 1) * Fintype.card W + Fintype.card W
          = ((Δ - 1) + 1) * Fintype.card W := by ring
        _ = Δ * Fintype.card W := by rw [Nat.sub_add_cancel (by omega : 1 ≤ Δ)]
    omega
  have havg_gt : ((Δ : ℚ) - ε) * (Fintype.card W : ℚ) < ∑ w : W, (H.degree w : ℚ) := by
    have hsumQ : (Δ : ℚ) * (Fintype.card W : ℚ) ≤
        (∑ w : W, (H.degree w : ℚ)) + (kPred : ℚ) := by
      have hcast : ((Δ * Fintype.card W : ℕ) : ℚ) ≤
          (((∑ w : W, H.degree w) + kPred : ℕ) : ℚ) := by exact_mod_cast hsum_univ
      push_cast at hcast
      exact hcast
    linarith
  have hind_lt : ∀ J : Finset W, IsIndepFinset H J →
      (J.card : ℚ) < ((1 : ℚ) / 2 + ε) * (Fintype.card W : ℚ) := by
    intro J hJ
    have hcross := indep_degree_sum_add_two_le H hcritH.degree_le hJ
      (edgeCritical_exists_adj_in_compl hcritH hJ)
    have hsumJ : Δ * J.card ≤ (∑ w ∈ J, H.degree w) + kPred := by
      have hs := Finset.sum_le_sum (s := J) (fun w _ => hpt_deg w)
      rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib] at hs
      have hfiltJ : ∑ w ∈ J, (if H.degree w = Δ - 1 then 1 else 0) ≤ kPred := by
        dsimp only [kPred]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← hpredH]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ J))
      omega
    have hpart : (Finset.univ \ J).card + J.card = Fintype.card W := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
    have hmul_part : Δ * (Finset.univ \ J).card + Δ * J.card = Δ * Fintype.card W := by
      nlinarith
    have htwo_nat : 2 * Δ * J.card + 2 ≤ Δ * Fintype.card W + kPred := by
      nlinarith
    have htwoQ : 2 * (Δ : ℚ) * (J.card : ℚ) + 2 ≤
        (Δ : ℚ) * (Fintype.card W : ℚ) + (kPred : ℚ) := by
      have hc : ((2 * Δ * J.card + 2 : ℕ) : ℚ) ≤
          ((Δ * Fintype.card W + kPred : ℕ) : ℚ) := by exact_mod_cast htwo_nat
      push_cast at hc
      linarith
    have hΔQ : (2 : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hΔ
    have hdiff_nonneg : (0 : ℚ) ≤ ((Δ : ℚ) - 1) * (ε * (Fintype.card W : ℚ)) := by
      have h1 : (0 : ℚ) ≤ (Δ : ℚ) - 1 := by linarith
      have h2 : (0 : ℚ) ≤ ε * (Fintype.card W : ℚ) := by positivity
      exact mul_nonneg h1 h2
    have hscaled : 2 * (Δ : ℚ) * (J.card : ℚ) <
        2 * (Δ : ℚ) * (((1 : ℚ) / 2 + ε) * (Fintype.card W : ℚ)) := by
      linarith
    have hpos_twoΔ : (0 : ℚ) < 2 * (Δ : ℚ) := by linarith
    exact lt_of_mul_lt_mul_left hscaled (le_of_lt hpos_twoΔ)
  exact ⟨W, inferInstance, inferInstance, H, inferInstance,
    ⟨hcritH, hminH, hvizing_avg, havg_gt, hind_lt⟩, hiffB.trans hiffAmp⟩

/-- **Fixed-`Δ` Sharpened Steffen `(1 / 2 + ε)` Equivalence Theorem**:
for every `2 ≤ Δ` and every `ε > 0`, Vizing's Independence Number Conjecture at maximum degree `Δ`
is equivalent to its restriction to `IsAlmostRegularAlmostHalfCritical · Δ ε`. -/
theorem vizingIndependenceAtDegree_iff_almostHalf {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {ε : ℚ} (hε : 0 < ε) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEdgeCritical G Δ → ∀ I : Finset V, IsIndepFinset G I →
        2 * I.card ≤ Fintype.card V) ↔
    (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsAlmostRegularAlmostHalfCritical H Δ ε → ∀ J : Finset W, IsIndepFinset H J →
        2 * J.card ≤ Fintype.card W) := by
  constructor
  · intro hall W _ _ H _ hsub J hJ
    exact hall W H hsub.critical J hJ
  · intro hsub V _ _ G _ hcrit
    obtain ⟨W, hFW, hDW, H, hDRH, hsubH, hiff⟩ :=
      exists_almostRegularAlmostHalf_meredith_equiv hΔ hε V G hcrit
    exact hiff.mpr (hsub W H hsubH)

/-- **Global Sharpened Steffen `(1 / 2 + ε)` Equivalence Reduction for Vizing's Independence Number
Conjecture** (Steffen 2018/2019, Theorem 2.12, combined with unconditional `Δ = 2` resolution and
simultaneous `(Δ - ε)` average-degree amplification):
for every `ε > 0`, Vizing's Independence Number Conjecture across all `Δ ≥ 2` is logically
equivalent (`↔`) to `2 |J| ≤ |W|` holding on edge-`Δ`-critical simple graphs (`Δ ≥ 3`) in
`IsAlmostRegularAlmostHalfCritical H Δ ε`. -/
theorem vizingIndependenceConjecture_iff_almostHalf {ε : ℚ} (hε : 0 < ε) :
    (∀ ⦃Δ : ℕ⦄, 2 ≤ Δ →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsEdgeCritical G Δ → ∀ I : Finset V, IsIndepFinset G I →
          2 * I.card ≤ Fintype.card V) ↔
    (∀ ⦃Δ : ℕ⦄, 3 ≤ Δ →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        IsAlmostRegularAlmostHalfCritical H Δ ε → ∀ J : Finset W, IsIndepFinset H J →
          2 * J.card ≤ Fintype.card W) := by
  constructor
  · intro hall Δ hΔ W _ _ H _ hsub J hJ
    exact hall (by omega) W H hsub.critical J hJ
  · intro hsub Δ hΔ V _ _ G _ hcrit
    by_cases htwo : Δ = 2
    · subst htwo
      intro I hI
      exact edgeCritical_deg_two_indep_le hcrit hI
    · have hThree : 3 ≤ Δ := by omega
      exact (vizingIndependenceAtDegree_iff_almostHalf hΔ hε).mpr (hsub hThree) V G hcrit

end SteffenEquivalenceReduction

end TruthMines.VizingEdgeCriticalGraphs
