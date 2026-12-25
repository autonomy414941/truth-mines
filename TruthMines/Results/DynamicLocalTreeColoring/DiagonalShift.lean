module

public import TruthMines.Results.DynamicLocalTreeColoring.Statement
import TruthMines.Results.DynamicLocalTreeColoring.ForestLemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-!
# Diagonal Shift Lemma and $\Omega(\log^* n)$ Tower Lower Bound

Proves `dynamic_tree_three_coloring_tower_lower_boundImpl` via recursive colorless-interior
profiles `RawProfile k` on embedded rooted tree components `RTree n` and the diagonal
non-membership theorem `profile_not_mem_succ` (`t.profile col k ∉ t.profileSet col k`).
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.DynamicLocalTreeColoring

private def RawProfile : ℕ → Type
  | 0 => Fin 3
  | k + 1 => Finset (RawProfile k)

@[instance_reducible]
private def instDecidableEqRawProfileAux : (k : ℕ) → DecidableEq (RawProfile k)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | k + 1 =>
    letI : DecidableEq (RawProfile k) := instDecidableEqRawProfileAux k
    inferInstanceAs (DecidableEq (Finset (RawProfile k)))

private instance instDecidableEqRawProfile {k : ℕ} : DecidableEq (RawProfile k) :=
  instDecidableEqRawProfileAux k

@[instance_reducible]
private def instFintypeRawProfileAux : (k : ℕ) → Fintype (RawProfile k)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | k + 1 =>
    letI : Fintype (RawProfile k) := instFintypeRawProfileAux k
    inferInstanceAs (Fintype (Finset (RawProfile k)))

private instance instFintypeRawProfile {k : ℕ} : Fintype (RawProfile k) :=
  instFintypeRawProfileAux k

private lemma card_rawProfile_le_exp2Tower :
    ∀ k : ℕ, Fintype.card (RawProfile k) ≤ exp2Tower k
  | 0 => by
    change Fintype.card (Fin 3) ≤ 8
    decide
  | k + 1 => by
    change Fintype.card (Finset (RawProfile k)) ≤ 2 ^ exp2Tower k
    rw [Fintype.card_finset]
    exact Nat.pow_le_pow_right (by decide) (card_rawProfile_le_exp2Tower k)

private inductive RTree (n : ℕ) : Type
  | single (r : Fin n) : RTree n
  | attach (t₁ t₂ : RTree n) : RTree n

private def RTree.root {n : ℕ} : RTree n → Fin n
  | .single r => r
  | .attach t₁ _ => t₁.root

private def RTree.supp {n : ℕ} : RTree n → Finset (Fin n)
  | .single r => {r}
  | .attach t₁ t₂ => t₁.supp ∪ t₂.supp

private lemma RTree.root_mem_supp {n : ℕ} : ∀ t : RTree n, t.root ∈ t.supp
  | .single r => Finset.mem_singleton_self r
  | .attach t₁ _ => Finset.mem_union_left _ t₁.root_mem_supp

private def RTree.atDepth {n : ℕ} : RTree n → ℕ → Finset (Fin n)
  | .single r, 0 => {r}
  | .single _, _ + 1 => ∅
  | .attach t₁ _, 0 => {t₁.root}
  | .attach t₁ t₂, k + 1 => RTree.atDepth t₁ (k + 1) ∪ RTree.atDepth t₂ k

private lemma RTree.atDepth_zero {n : ℕ} (t : RTree n) :
    RTree.atDepth t 0 = {t.root} := by
  cases t <;> rfl

private lemma RTree.atDepth_subset_supp {n : ℕ} :
    ∀ (t : RTree n) (k : ℕ), RTree.atDepth t k ⊆ t.supp
  | t, 0 => by
    rw [RTree.atDepth_zero]
    exact Finset.singleton_subset_iff.mpr t.root_mem_supp
  | .single _, _ + 1 => Finset.empty_subset _
  | .attach t₁ t₂, k + 1 =>
    Finset.union_subset
      ((RTree.atDepth_subset_supp t₁ (k + 1)).trans Finset.subset_union_left)
      ((RTree.atDepth_subset_supp t₂ k).trans Finset.subset_union_right)

private def RTree.profile {n : ℕ} (col : Fin n → Fin 3) :
    RTree n → (k : ℕ) → RawProfile k
  | .single r, 0 => col r
  | .single _, _ + 1 => (∅ : Finset _)
  | .attach t₁ _, 0 => col t₁.root
  | .attach t₁ t₂, k + 1 =>
    (@insert (RawProfile k) (Finset (RawProfile k)) _
      (RTree.profile col t₂ k) (RTree.profile col t₁ (k + 1)))

private lemma RTree.profile_zero {n : ℕ} (col : Fin n → Fin 3) (t : RTree n) :
    RTree.profile col t 0 = col t.root := by
  cases t <;> rfl

private abbrev RTree.profileSet {n : ℕ} (col : Fin n → Fin 3) (k : ℕ) (t : RTree n) :
    Finset (RawProfile k) :=
  RTree.profile col t (k + 1)

private lemma RTree.profile_eq_of_atDepth_eq {n : ℕ} {col col' : Fin n → Fin 3} :
    ∀ (t : RTree n) (k : ℕ),
      (∀ v ∈ RTree.atDepth t k, col' v = col v) →
      RTree.profile col' t k = RTree.profile col t k
  | t, 0, h => by
    rw [RTree.atDepth_zero] at h
    rw [RTree.profile_zero, RTree.profile_zero]
    exact h t.root (Finset.mem_singleton_self t.root)
  | .single _, _ + 1, _ => rfl
  | .attach t₁ t₂, k + 1, h => by
    have h₁ : RTree.profileSet col' k t₁ = RTree.profileSet col k t₁ :=
      RTree.profile_eq_of_atDepth_eq t₁ (k + 1) (fun v hv => h v (Finset.mem_union_left _ hv))
    have h₂ : RTree.profile col' t₂ k = RTree.profile col t₂ k :=
      RTree.profile_eq_of_atDepth_eq t₂ k (fun v hv => h v (Finset.mem_union_right _ hv))
    change insert (RTree.profile col' t₂ k) (RTree.profileSet col' k t₁) =
      insert (RTree.profile col t₂ k) (RTree.profileSet col k t₁)
    rw [h₁, h₂]

private def RTree.HasChild {n : ℕ} : RTree n → RTree n → Prop
  | .single _, _ => False
  | .attach t₁ t₂, u => u = t₂ ∨ RTree.HasChild t₁ u

private lemma RTree.mem_profileSet_iff {n : ℕ} (col : Fin n → Fin 3) (m : ℕ) :
    ∀ (t : RTree n) (x : RawProfile m),
      x ∈ RTree.profileSet col m t ↔
        ∃ u : RTree n, RTree.HasChild t u ∧ x = RTree.profile col u m
  | .single _, x => by
    change x ∈ (∅ : Finset (RawProfile m)) ↔ _
    simp [RTree.HasChild]
  | .attach t₁ t₂, x => by
    change x ∈ insert (RTree.profile col t₂ m) (RTree.profileSet col m t₁) ↔ _
    rw [Finset.mem_insert, RTree.mem_profileSet_iff col m t₁ x]
    constructor
    · rintro (hx | ⟨u, hu, hx⟩)
      · exact ⟨t₂, Or.inl rfl, hx⟩
      · exact ⟨u, Or.inr hu, hx⟩
    · rintro ⟨u, rfl | hu, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨u, hu, hx⟩

private def RTree.ProperOn {n : ℕ} (col : Fin n → Fin 3) : RTree n → Prop
  | .single _ => True
  | .attach t₁ t₂ => RTree.ProperOn col t₁ ∧ RTree.ProperOn col t₂ ∧ col t₁.root ≠ col t₂.root

private lemma RTree.properOn_of_hasChild {n : ℕ} {col : Fin n → Fin 3} :
    ∀ {t u : RTree n}, RTree.HasChild t u → RTree.ProperOn col t →
      RTree.ProperOn col u ∧ col t.root ≠ col u.root
  | .single _, _, h, _ => False.elim h
  | .attach _ _, _, Or.inl rfl, ⟨_, h₂, hne⟩ => ⟨h₂, hne⟩
  | .attach t₁ _, _, Or.inr hchild, ⟨h₁, _, _⟩ =>
    RTree.properOn_of_hasChild (t := t₁) hchild h₁

/-- **Diagonal Shift Theorem**: for every depth `k : ℕ` and every properly 3-colored rooted
tree `t`, the depth-`k` colorless-interior profile of `t` is never an element of its own
depth-`(k + 1)` profile. -/
private theorem RTree.profile_not_mem_succ {n : ℕ} {col : Fin n → Fin 3} :
    ∀ (k : ℕ) (t : RTree n), RTree.ProperOn col t →
      RTree.profile col t k ∉ RTree.profileSet col k t
  | 0, t, hprop => by
    intro hmem
    rcases (RTree.mem_profileSet_iff col 0 t (RTree.profile col t 0)).mp hmem with
      ⟨u, hchild, heq⟩
    rw [RTree.profile_zero, RTree.profile_zero] at heq
    have hne : col t.root ≠ col u.root := (RTree.properOn_of_hasChild hchild hprop).2
    exact hne heq
  | k + 1, t, hprop => by
    intro hmem
    rcases (RTree.mem_profileSet_iff col (k + 1) t (RTree.profile col t (k + 1))).mp hmem with
      ⟨u, hchild, heq⟩
    have hu_prop : RTree.ProperOn col u := (RTree.properOn_of_hasChild hchild hprop).1
    have hu_mem : RTree.profile col u k ∈ RTree.profileSet col k t :=
      (RTree.mem_profileSet_iff col k t (RTree.profile col u k)).mpr ⟨u, hchild, rfl⟩
    have heqSet : RTree.profileSet col k t = RTree.profileSet col k u := heq
    have hself : RTree.profile col u k ∈ RTree.profileSet col k u := by
      rw [← heqSet]
      exact hu_mem
    exact RTree.profile_not_mem_succ k u hu_prop hself

private def RTree.TreeEmbedded {n : ℕ} (G : SimpleGraph (Fin n)) : RTree n → Prop
  | .single _ => True
  | .attach t₁ t₂ =>
    RTree.TreeEmbedded G t₁ ∧ RTree.TreeEmbedded G t₂ ∧
      Disjoint t₁.supp t₂.supp ∧ G.Adj t₁.root t₂.root

private lemma RTree.treeEmbedded_mono {n : ℕ} {G G' : SimpleGraph (Fin n)} (hle : G ≤ G') :
    ∀ {t : RTree n}, RTree.TreeEmbedded G t → RTree.TreeEmbedded G' t
  | .single _, _ => trivial
  | .attach _ _, ⟨h₁, h₂, hdisj, hadj⟩ =>
    ⟨RTree.treeEmbedded_mono hle h₁, RTree.treeEmbedded_mono hle h₂, hdisj, hle hadj⟩

private lemma RTree.properOn_of_treeEmbedded {n : ℕ} {S : DynamicForestState n}
    {col : Fin n → Fin 3} (hproper : IsProperThreeColoring S col) :
    ∀ {t : RTree n}, t.supp ⊆ S.verts → RTree.TreeEmbedded S.graph t → RTree.ProperOn col t
  | .single _, _, _ => trivial
  | .attach t₁ t₂, hsub, ⟨h₁, h₂, _, hadj⟩ =>
    have hsub₁ : t₁.supp ⊆ S.verts := Finset.Subset.trans Finset.subset_union_left hsub
    have hsub₂ : t₂.supp ⊆ S.verts := Finset.Subset.trans Finset.subset_union_right hsub
    ⟨RTree.properOn_of_treeEmbedded hproper hsub₁ h₁,
     RTree.properOn_of_treeEmbedded hproper hsub₂ h₂,
     hproper (hsub₁ t₁.root_mem_supp) (hsub₂ t₂.root_mem_supp) hadj⟩

private lemma RTree.exists_path_of_atDepth {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (t : RTree n) (k : ℕ), RTree.TreeEmbedded G t →
      ∀ {v : Fin n}, v ∈ RTree.atDepth t k →
        ∃ q : G.Walk t.root v,
          q.IsPath ∧ (∀ x ∈ q.support, x ∈ t.supp) ∧ q.length = k
  | t, 0, _, _, hv => by
    rw [RTree.atDepth_zero, Finset.mem_singleton] at hv
    subst hv
    refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, ?_, rfl⟩
    intro x hx
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact t.root_mem_supp
  | .single _, _ + 1, _, _, hv => by
    simp [RTree.atDepth] at hv
  | .attach t₁ t₂, k + 1, ⟨h₁, h₂, hdisj, hadj⟩, v, hv => by
    dsimp [RTree.atDepth, RTree.root, RTree.supp] at hv ⊢
    rw [Finset.mem_union] at hv
    rcases hv with hv₁ | hv₂
    · rcases RTree.exists_path_of_atDepth t₁ (k + 1) h₁ hv₁ with ⟨q, hpath, hsup, hlen⟩
      exact ⟨q, hpath, fun x hx => Finset.mem_union_left _ (hsup x hx), hlen⟩
    · rcases RTree.exists_path_of_atDepth t₂ k h₂ hv₂ with ⟨q₂, hpath₂, hsup₂, hlen₂⟩
      let q : G.Walk t₁.root v := .cons hadj q₂
      have hnot : t₁.root ∉ q₂.support := fun hmem =>
        Finset.disjoint_left.mp hdisj t₁.root_mem_supp (hsup₂ t₁.root hmem)
      have hpath : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
        exact ⟨hnot, hpath₂.support_nodup⟩
      have hlen : q.length = k + 1 := by
        change q₂.length + 1 = k + 1
        rw [hlen₂]
      refine ⟨q, hpath, ?_, hlen⟩
      intro x hx
      change x ∈ t₁.root :: q₂.support at hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx₂
      · exact Finset.mem_union_left _ t₁.root_mem_supp
      · exact Finset.mem_union_right _ (hsup₂ x hx₂)

private structure ComponentEmb {n : ℕ} (S : DynamicForestState n) (t : RTree n) : Prop where
  supp_sub : t.supp ⊆ S.verts
  tree_emb : RTree.TreeEmbedded S.graph t
  closed : ∀ ⦃x y : Fin n⦄, x ∈ t.supp → S.graph.Adj x y → y ∈ t.supp

private lemma walk_mem_closed {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hclosed : ∀ ⦃x y : Fin n⦄, x ∈ U → G.Adj x y → y ∈ U) :
    ∀ {a b : Fin n}, a ∈ U → G.Walk a b → b ∈ U
  | _, _, ha, .nil => ha
  | _, _, ha, .cons h q => walk_mem_closed hclosed (hclosed ha h) q

private lemma not_reachable_of_closed_disjoint {n : ℕ} {S : DynamicForestState n}
    {t : RTree n} (hemb : ComponentEmb S t) {v z : Fin n}
    (hv : v ∈ t.supp) (hz : z ∉ t.supp) :
    ¬ S.graph.Reachable v z := by
  rintro ⟨p⟩
  exact hz (walk_mem_closed hemb.closed hv p)

private lemma not_withinDist_root_of_atDepth_succ {n : ℕ} {S : DynamicForestState n}
    {t : RTree n} (hemb : ComponentEmb S t) (T : ℕ) {v : Fin n}
    (hv : v ∈ RTree.atDepth t (T + 1)) :
    ¬ WithinDist S T v t.root := by
  rintro ⟨_, _, p, hp⟩
  rcases RTree.exists_path_of_atDepth t (T + 1) hemb.tree_emb hv with ⟨q, hq_path, _, hq_len⟩
  have hsub : Subsingleton (S.graph.Path t.root v) :=
    (SimpleGraph.isAcyclic_iff_subsingleton_path.mp S.acyclic) t.root v
  let rev := p.reverse
  let bp : S.graph.Path t.root v := ⟨rev.bypass, rev.bypass_isPath⟩
  let qp : S.graph.Path t.root v := ⟨q, hq_path⟩
  have heq : qp = bp := Subsingleton.elim qp bp
  have hlen_eq : q.length = rev.bypass.length := congrArg (fun r => r.1.length) heq
  have hbp_le : rev.bypass.length ≤ p.length := by
    calc rev.bypass.length
      _ ≤ rev.length := rev.length_bypass_le_length
      _ = p.length := p.length_reverse
  omega

private lemma preserve_untouched_component {n T : ℕ}
    (A : DynamicLocalThreeColorAlg n T) (P : ForestHistory n)
    {t₁ t₂ t : RTree n}
    (hemb₁ : ComponentEmb P.state t₁) (hemb₂ : ComponentEmb P.state t₂)
    (hemb : ComponentEmb P.state t)
    (hdisj₁₂ : Disjoint t₁.supp t₂.supp)
    (hdisj₁ : Disjoint t.supp t₁.supp) (hdisj₂ : Disjoint t.supp t₂.supp) :
    let hnot : ¬ P.state.graph.Reachable t₁.root t₂.root :=
      not_reachable_of_closed_disjoint hemb₁ t₁.root_mem_supp
        (Finset.disjoint_right.mp hdisj₁₂ t₂.root_mem_supp)
    let s := addEdgeOfNotReach P.state
      (hemb₁.supp_sub t₁.root_mem_supp) (hemb₂.supp_sub t₂.root_mem_supp) hnot
    ComponentEmb (P.snoc s).state t ∧
      RTree.profileSet (A.color (P.snoc s)) T t = RTree.profileSet (A.color P) T t := by
  intro hnot s
  have hu_not : t₁.root ∉ t.supp :=
    Finset.disjoint_right.mp hdisj₁ t₁.root_mem_supp
  have hw_not : t₂.root ∉ t.supp :=
    Finset.disjoint_right.mp hdisj₂ t₂.root_mem_supp
  constructor
  · refine ⟨hemb.supp_sub, RTree.treeEmbedded_mono le_sup_left hemb.tree_emb, ?_⟩
    intro x y hx hadj
    rcases hadj with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hemb.closed hx hG
    · exact False.elim (hu_not hx)
    · exact False.elim (hw_not hx)
  · apply RTree.profile_eq_of_atDepth_eq t (T + 1)
    intro v hv_depth
    have hv_supp : v ∈ t.supp := RTree.atDepth_subset_supp t (T + 1) hv_depth
    have hv_verts : v ∈ P.state.verts := hemb.supp_sub hv_supp
    have hvu : ¬ WithinDist P.state T v t₁.root := by
      rintro ⟨_, _, p, _⟩
      exact not_reachable_of_closed_disjoint hemb hv_supp hu_not ⟨p⟩
    have hvw : ¬ WithinDist P.state T v t₂.root := by
      rintro ⟨_, _, p, _⟩
      exact not_reachable_of_closed_disjoint hemb hv_supp hw_not ⟨p⟩
    exact A.local_update P s v hv_verts
      (neighborhoodUnchanged_addEdge P.state T _ _ _ _ _ hv_verts hvu hvw)

private lemma merge_matching_components {n T : ℕ}
    (A : DynamicLocalThreeColorAlg n T) (P : ForestHistory n)
    {t₁ t₂ : RTree n}
    (hemb₁ : ComponentEmb P.state t₁) (hemb₂ : ComponentEmb P.state t₂)
    (hdisj : Disjoint t₁.supp t₂.supp)
    (hmatch : RTree.profileSet (A.color P) T t₁ = RTree.profileSet (A.color P) T t₂) :
    let hnot : ¬ P.state.graph.Reachable t₁.root t₂.root :=
      not_reachable_of_closed_disjoint hemb₁ t₁.root_mem_supp
        (Finset.disjoint_right.mp hdisj t₂.root_mem_supp)
    let s := addEdgeOfNotReach P.state
      (hemb₁.supp_sub t₁.root_mem_supp) (hemb₂.supp_sub t₂.root_mem_supp) hnot
    ComponentEmb (P.snoc s).state (.attach t₁ t₂) ∧
      (RTree.profileSet (A.color P) T t₁).card + 1 ≤
        (RTree.profileSet (A.color (P.snoc s)) T (.attach t₁ t₂)).card := by
  intro hnot s
  let P' := P.snoc s
  have hemb_merged : ComponentEmb P'.state (.attach t₁ t₂) := by
    refine ⟨Finset.union_subset hemb₁.supp_sub hemb₂.supp_sub, ?_, ?_⟩
    · refine ⟨RTree.treeEmbedded_mono le_sup_left hemb₁.tree_emb,
        RTree.treeEmbedded_mono le_sup_left hemb₂.tree_emb, hdisj, ?_⟩
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro x y hx hadj
      rcases hadj with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · exact Finset.mem_union_left _ (hemb₁.closed hx₁ hG)
        · exact Finset.mem_union_right _ (hemb₂.closed hx₂ hG)
      · exact Finset.mem_union_right _ t₂.root_mem_supp
      · exact Finset.mem_union_left _ t₁.root_mem_supp
  refine ⟨hemb_merged, ?_⟩
  have hprof₁ : RTree.profileSet (A.color P') T t₁ = RTree.profileSet (A.color P) T t₁ := by
    apply RTree.profile_eq_of_atDepth_eq t₁ (T + 1)
    intro v hv_depth
    have hv_supp : v ∈ t₁.supp := RTree.atDepth_subset_supp t₁ (T + 1) hv_depth
    have hv_verts : v ∈ P.state.verts := hemb₁.supp_sub hv_supp
    have hvu : ¬ WithinDist P.state T v t₁.root :=
      not_withinDist_root_of_atDepth_succ hemb₁ T hv_depth
    have hvw : ¬ WithinDist P.state T v t₂.root := by
      rintro ⟨_, _, p, _⟩
      exact not_reachable_of_closed_disjoint hemb₁ hv_supp
        (Finset.disjoint_right.mp hdisj t₂.root_mem_supp) ⟨p⟩
    exact A.local_update P s v hv_verts
      (neighborhoodUnchanged_addEdge P.state T _ _ _ _ _ hv_verts hvu hvw)
  have hprof₂ : RTree.profileSet (A.color P') T t₂ = RTree.profileSet (A.color P) T t₂ := by
    apply RTree.profile_eq_of_atDepth_eq t₂ (T + 1)
    intro v hv_depth
    have hv_supp : v ∈ t₂.supp := RTree.atDepth_subset_supp t₂ (T + 1) hv_depth
    have hv_verts : v ∈ P.state.verts := hemb₂.supp_sub hv_supp
    have hvu : ¬ WithinDist P.state T v t₁.root := by
      rintro ⟨_, _, p, _⟩
      exact not_reachable_of_closed_disjoint hemb₂ hv_supp
        (Finset.disjoint_left.mp hdisj t₁.root_mem_supp) ⟨p⟩
    have hvw : ¬ WithinDist P.state T v t₂.root :=
      not_withinDist_root_of_atDepth_succ hemb₂ T hv_depth
    exact A.local_update P s v hv_verts
      (neighborhoodUnchanged_addEdge P.state T _ _ _ _ _ hv_verts hvu hvw)
  have hprop₂ : RTree.ProperOn (A.color P') t₂ :=
    RTree.properOn_of_treeEmbedded (A.proper P') hemb₂.supp_sub
      (RTree.treeEmbedded_mono le_sup_left hemb₂.tree_emb)
  have hnot_mem₂ : RTree.profile (A.color P') t₂ T ∉ RTree.profileSet (A.color P') T t₂ :=
    RTree.profile_not_mem_succ T t₂ hprop₂
  have hnot_mem₁ : RTree.profile (A.color P') t₂ T ∉ RTree.profileSet (A.color P') T t₁ := by
    rw [hprof₁, hmatch, ← hprof₂]
    exact hnot_mem₂
  change (RTree.profileSet (A.color P) T t₁).card + 1 ≤
    (insert (RTree.profile (A.color P') t₂ T) (RTree.profileSet (A.color P') T t₁)).card
  rw [Finset.card_insert_of_notMem hnot_mem₁, hprof₁]

private lemma sum_filter_length_eq {α β : Type} [Fintype β] [DecidableEq β]
    (f : α → β) :
    ∀ ts : List α,
      (∑ b : β, (ts.filter (fun a => decide (f a = b))).length) = ts.length
  | [] => by simp
  | a :: rest => by
    have hstep : ∀ b : β,
        ((a :: rest).filter (fun x => decide (f x = b))).length =
          (if f a = b then 1 else 0) +
            (rest.filter (fun x => decide (f x = b))).length := by
      intro b
      by_cases h : f a = b <;> simp [List.filter, h, Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, sum_filter_length_eq f rest]
    simp [Nat.add_comm]

private lemma exists_pigeonhole_filter {α β : Type} [Fintype β] [DecidableEq β]
    (hβ : 0 < Fintype.card β) (f : α → β) (ts : List α) (m : ℕ)
    (hlen : Fintype.card β * m ≤ ts.length) :
    ∃ b : β, m ≤ (ts.filter (fun a => decide (f a = b))).length := by
  by_contra hnot
  have hlt : ∀ b : β, (ts.filter (fun a => decide (f a = b))).length < m :=
    fun b => Nat.lt_of_not_ge (fun hb => hnot ⟨b, hb⟩)
  have hne : (Finset.univ : Finset β).Nonempty := Finset.card_pos.mp (by simpa using hβ)
  have hsum_lt :
      (∑ b : β, (ts.filter (fun a => decide (f a = b))).length) <
        ∑ _ : β, m :=
    Finset.sum_lt_sum_of_nonempty hne (fun b _ => hlt b)
  rw [sum_filter_length_eq f ts, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
  omega

private lemma pair_same_profile_batch {n T : ℕ}
    (A : DynamicLocalThreeColorAlg n T) (K : Finset (RawProfile T)) :
    ∀ (q : ℕ) (P : ForestHistory n) (waiting done : List (RTree n)),
      2 * q ≤ waiting.length →
      (waiting ++ done).Pairwise (fun a b : RTree n => Disjoint a.supp b.supp) →
      (∀ t ∈ waiting ++ done, ComponentEmb P.state t) →
      (∀ t ∈ waiting, RTree.profileSet (A.color P) T t = K) →
      (∀ t ∈ done, K.card + 1 ≤ (RTree.profileSet (A.color P) T t).card) →
      ∃ (P' : ForestHistory n) (done' : List (RTree n)),
        done.length + q ≤ done'.length ∧
        done'.Pairwise (fun a b : RTree n => Disjoint a.supp b.supp) ∧
        (∀ t ∈ done', ComponentEmb P'.state t) ∧
        (∀ t ∈ done', K.card + 1 ≤ (RTree.profileSet (A.color P') T t).card)
  | 0, P, _, done, _, hpair, hemb, _, hdone => by
    rw [List.pairwise_append] at hpair
    exact ⟨P, done, by omega, hpair.2.1,
      fun t ht => hemb t (List.mem_append_right _ ht), hdone⟩
  | q + 1, P, waiting, done, hlen, hpair, hemb, hwait, hdone => by
    rcases waiting with _ | ⟨t₁, _ | ⟨t₂, rest⟩⟩
    · simp at hlen
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons] at hlen
      have hrest_len : 2 * q ≤ rest.length := by omega
      have h1_mem : t₁ ∈ (t₁ :: t₂ :: rest) ++ done := by simp
      have h2_mem : t₂ ∈ (t₁ :: t₂ :: rest) ++ done := by simp
      have hemb₁ : ComponentEmb P.state t₁ := hemb t₁ h1_mem
      have hemb₂ : ComponentEmb P.state t₂ := hemb t₂ h2_mem
      rw [List.cons_append, List.pairwise_cons] at hpair
      rcases hpair with ⟨hdisj₁_all, hpair_tail⟩
      rw [List.cons_append, List.pairwise_cons] at hpair_tail
      rcases hpair_tail with ⟨hdisj₂_all, hpair_rest_done⟩
      have hdisj₁₂ : Disjoint t₁.supp t₂.supp := hdisj₁_all t₂ (by simp)
      have hK₁ : RTree.profileSet (A.color P) T t₁ = K := hwait t₁ (by simp)
      have hK₂ : RTree.profileSet (A.color P) T t₂ = K := hwait t₂ (by simp)
      have hmatch : RTree.profileSet (A.color P) T t₁ =
          RTree.profileSet (A.color P) T t₂ := hK₁.trans hK₂.symm
      have hmerged := merge_matching_components A P hemb₁ hemb₂ hdisj₁₂ hmatch
      dsimp only at hmerged
      let hnot : ¬ P.state.graph.Reachable t₁.root t₂.root :=
        not_reachable_of_closed_disjoint hemb₁ t₁.root_mem_supp
          (Finset.disjoint_right.mp hdisj₁₂ t₂.root_mem_supp)
      let s := addEdgeOfNotReach P.state
        (hemb₁.supp_sub t₁.root_mem_supp) (hemb₂.supp_sub t₂.root_mem_supp) hnot
      let P₁ := P.snoc s
      let tm := RTree.attach t₁ t₂
      have hother : ∀ t ∈ rest ++ done,
          ComponentEmb P₁.state t ∧
            RTree.profileSet (A.color P₁) T t = RTree.profileSet (A.color P) T t := by
        intro t ht
        have hd₁ : Disjoint t.supp t₁.supp :=
          (hdisj₁_all t (List.mem_cons_of_mem t₂ ht)).symm
        have hd₂ : Disjoint t.supp t₂.supp := (hdisj₂_all t ht).symm
        have hemb_t : ComponentEmb P.state t :=
          hemb t (List.mem_cons_of_mem t₁ (List.mem_cons_of_mem t₂ ht))
        exact preserve_untouched_component A P hemb₁ hemb₂ hemb_t hdisj₁₂ hd₁ hd₂
      have hnew_pair :
          (rest ++ (tm :: done)).Pairwise (fun a b : RTree n => Disjoint a.supp b.supp) := by
        rw [List.pairwise_append] at hpair_rest_done ⊢
        rcases hpair_rest_done with ⟨hp_rest, hp_done, hcross⟩
        refine ⟨hp_rest, List.pairwise_cons.mpr ⟨?_, hp_done⟩, ?_⟩
        · intro b hb
          have hd₁ : Disjoint t₁.supp b.supp :=
            hdisj₁_all b (List.mem_cons_of_mem t₂ (List.mem_append_right _ hb))
          have hd₂ : Disjoint t₂.supp b.supp :=
            hdisj₂_all b (List.mem_append_right _ hb)
          exact Finset.disjoint_union_left.mpr ⟨hd₁, hd₂⟩
        · intro a ha b hb
          rcases List.mem_cons.mp hb with rfl | hb_done
          · have hd₁ : Disjoint a.supp t₁.supp :=
              (hdisj₁_all a (List.mem_cons_of_mem t₂ (List.mem_append_left _ ha))).symm
            have hd₂ : Disjoint a.supp t₂.supp :=
              (hdisj₂_all a (List.mem_append_left _ ha)).symm
            exact Finset.disjoint_union_right.mpr ⟨hd₁, hd₂⟩
          · exact hcross a ha b hb_done
      have hnew_emb : ∀ t ∈ rest ++ (tm :: done), ComponentEmb P₁.state t := by
        intro t ht
        rcases List.mem_append.mp ht with ht_rest | ht_done
        · exact (hother t (List.mem_append_left _ ht_rest)).1
        · rcases List.mem_cons.mp ht_done with rfl | ht_d
          · exact hmerged.1
          · exact (hother t (List.mem_append_right _ ht_d)).1
      have hnew_wait : ∀ t ∈ rest, RTree.profileSet (A.color P₁) T t = K := by
        intro t ht
        rw [(hother t (List.mem_append_left _ ht)).2]
        exact hwait t (List.mem_cons_of_mem t₁ (List.mem_cons_of_mem t₂ ht))
      have hnew_done : ∀ t ∈ tm :: done,
          K.card + 1 ≤ (RTree.profileSet (A.color P₁) T t).card := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht_d
        · simpa [hK₁] using hmerged.2
        · rw [(hother t (List.mem_append_right _ ht_d)).2]
          exact hdone t ht_d
      rcases pair_same_profile_batch A K q P₁ rest (tm :: done)
        hrest_len hnew_pair hnew_emb hnew_wait hnew_done with
        ⟨P', done', hlen', hpair', hemb', hdone'⟩
      exact ⟨P', done', by simpa [Nat.add_assoc, Nat.add_comm] using hlen',
        hpair', hemb', hdone'⟩

private lemma execute_pairing_rounds {n T : ℕ}
    (A : DynamicLocalThreeColorAlg n T) :
    ∀ (s r : ℕ) (P : ForestHistory n) (ts : List (RTree n)),
      (2 * Fintype.card (Finset (RawProfile T))) ^ s ≤ ts.length →
      ts.Pairwise (fun a b : RTree n => Disjoint a.supp b.supp) →
      (∀ t ∈ ts, ComponentEmb P.state t) →
      (∀ t ∈ ts, r ≤ (RTree.profileSet (A.color P) T t).card) →
      ∃ (P' : ForestHistory n) (t_fin : RTree n),
        r + s ≤ (RTree.profileSet (A.color P') T t_fin).card
  | 0, r, P, ts, hlen, _, _, hmin => by
    rcases ts with _ | ⟨t₀, _⟩
    · simp at hlen
    · exact ⟨P, t₀, by simpa using hmin t₀ (by simp)⟩
  | s + 1, r, P, ts, hlen, hpair, hemb, hmin => by
    let M := Fintype.card (Finset (RawProfile T))
    let Q := (2 * M) ^ s
    have hM_pos : 0 < M := by
      dsimp [M]
      rw [Fintype.card_finset]
      exact Nat.two_pow_pos _
    have hmul : M * (2 * Q) ≤ ts.length := by
      have hcomm : M * (2 * Q) = (2 * M) * Q := by
        rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
      calc M * (2 * Q)
        _ = (2 * M) * Q := hcomm
        _ = (2 * M) ^ (s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ ts.length := hlen
    rcases exists_pigeonhole_filter hM_pos
      (fun t : RTree n => RTree.profileSet (A.color P) T t) ts (2 * Q) hmul with
      ⟨K, hK_len⟩
    let sub := ts.filter (fun t => decide (RTree.profileSet (A.color P) T t = K))
    have hQ_pos : 0 < Q := Nat.pow_pos (by omega)
    have hsub_nonempty : ∃ t₀, t₀ ∈ sub := by
      rcases hsub_eq : sub with _ | ⟨t₀, _⟩
      · have h0 : sub.length = 0 := by simp [hsub_eq]
        change 2 * Q ≤ sub.length at hK_len
        omega
      · exact ⟨t₀, by simp⟩
    rcases hsub_nonempty with ⟨t₀, ht₀⟩
    have ht₀_ts : t₀ ∈ ts := (List.mem_filter.mp ht₀).1
    have ht₀_K : RTree.profileSet (A.color P) T t₀ = K :=
      of_decide_eq_true (List.mem_filter.mp ht₀).2
    have hr_le_K : r ≤ K.card := by
      rw [← ht₀_K]
      exact hmin t₀ ht₀_ts
    have hsub_pair :
        (sub ++ []).Pairwise (fun a b : RTree n => Disjoint a.supp b.supp) := by
      rw [List.append_nil]
      exact hpair.filter _
    have hsub_emb : ∀ t ∈ sub ++ [], ComponentEmb P.state t := by
      intro t ht
      rw [List.append_nil] at ht
      exact hemb t (List.mem_filter.mp ht).1
    have hsub_wait : ∀ t ∈ sub, RTree.profileSet (A.color P) T t = K :=
      fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2
    rcases pair_same_profile_batch A K Q P sub []
      hK_len hsub_pair hsub_emb hsub_wait (by simp) with
      ⟨P₁, done₁, hdone_len, hdone_pair, hdone_emb, hdone_card⟩
    have hQ_le : (2 * M) ^ s ≤ done₁.length := by simpa using hdone_len
    have hdone_min : ∀ t ∈ done₁, r + 1 ≤ (RTree.profileSet (A.color P₁) T t).card :=
      fun t ht => le_trans (Nat.add_le_add_right hr_le_K 1) (hdone_card t ht)
    rcases execute_pairing_rounds A s (r + 1) P₁ done₁
      hQ_le hdone_pair hdone_emb hdone_min with ⟨P', t_fin, hfin⟩
    exact ⟨P', t_fin, by omega⟩

private lemma init_isolated_trees {n : ℕ} :
    ∀ (k : ℕ), k ≤ n →
      ∃ (P : ForestHistory n) (ts : List (RTree n)),
        P.state.verts = Finset.univ.filter (fun v : Fin n => v.1 < k) ∧
        P.state.graph = ⊥ ∧
        ts.length = k ∧
        ts.Pairwise (fun a b : RTree n => Disjoint a.supp b.supp) ∧
        (∀ t ∈ ts, ComponentEmb P.state t)
  | 0, _ =>
    ⟨ForestHistory.init n, [], by ext v; simp [ForestHistory.init, DynamicForestState.empty],
     rfl, rfl, .nil, by simp⟩
  | k + 1, hk => by
    rcases init_isolated_trees k (Nat.le_of_succ_le hk) with
      ⟨P, ts, hverts, hgraph, hlen, hpair, hemb⟩
    let vk : Fin n := ⟨k, hk⟩
    have hvk_not : vk ∉ P.state.verts := by
      rw [hverts]
      simp [vk]
    let P' := P.snoc (.addVertex vk hvk_not)
    let tk := RTree.single vk
    refine ⟨P', tk :: ts, ?_, hgraph, by simp [hlen], ?_, ?_⟩
    · ext x
      simp only [P', ForestHistory.snoc, ForestStep.apply, Finset.mem_insert,
        hverts, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, vk]
      omega
    · rw [List.pairwise_cons]
      refine ⟨?_, hpair⟩
      intro t ht
      change Disjoint {vk} t.supp
      rw [Finset.disjoint_singleton_left]
      exact fun hmem => hvk_not ((hemb t ht).supp_sub hmem)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht_old
      · refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self vk _), trivial, ?_⟩
        intro x y _ hadj
        rw [show P'.state.graph = ⊥ from hgraph] at hadj
        exact False.elim hadj
      · rcases hemb t ht_old with ⟨hsub, htree, _⟩
        refine ⟨hsub.trans (Finset.subset_insert vk _), htree, ?_⟩
        intro x y _ hadj
        rw [show P'.state.graph = ⊥ from hgraph] at hadj
        exact False.elim hadj

private lemma exp2Tower_ge_eight : ∀ k : ℕ, 8 ≤ exp2Tower k
  | 0 => le_rfl
  | k + 1 => by
    have ih := exp2Tower_ge_eight k
    have h8 : 8 ≤ 2 ^ 8 := by decide
    exact le_trans h8 (Nat.pow_le_pow_right (by decide) ih)

private lemma sq_succ_lt_two_pow : ∀ d : ℕ, (d + 8 + 1) * (d + 8 + 1) < 2 ^ (d + 8)
  | 0 => by decide
  | d + 1 => by
    have ih := sq_succ_lt_two_pow d
    have hstep : (d + 1 + 8 + 1) * (d + 1 + 8 + 1) < 2 * ((d + 8 + 1) * (d + 8 + 1)) := by
      have hmul : 8 * 8 ≤ (d + 8) * (d + 8) :=
        Nat.mul_le_mul (Nat.le_add_left 8 d) (Nat.le_add_left 8 d)
      have h1 : (d + 1 + 8 + 1) * (d + 1 + 8 + 1) = (d + 8) * (d + 8) + 4 * (d + 8) + 4 := by
        ring
      have h2 : 2 * ((d + 8 + 1) * (d + 8 + 1)) = 2 * ((d + 8) * (d + 8)) + 4 * (d + 8) + 2 := by
        ring
      omega
    calc (d + 1 + 8 + 1) * (d + 1 + 8 + 1)
      _ < 2 * ((d + 8 + 1) * (d + 8 + 1)) := hstep
      _ < 2 * 2 ^ (d + 8) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (d + 8) * 2 := Nat.mul_comm _ _
      _ = 2 ^ ((d + 8) + 1) := (Nat.pow_succ 2 (d + 8)).symm
      _ = 2 ^ (d + 1 + 8) := by congr 1

private lemma pairing_budget_lt_exp2Tower (T : ℕ) :
    (2 * Fintype.card (Finset (RawProfile T))) ^ (Fintype.card (RawProfile T) + 1) <
      exp2Tower (T + 2) := by
  let E := exp2Tower T
  have hE8 : 8 ≤ E := exp2Tower_ge_eight T
  have hM_le : Fintype.card (Finset (RawProfile T)) ≤ 2 ^ E := by
    rw [Fintype.card_finset]
    exact Nat.pow_le_pow_right (by decide) (card_rawProfile_le_exp2Tower T)
  have hS_le : Fintype.card (RawProfile T) + 1 ≤ E + 1 :=
    Nat.add_le_add_right (card_rawProfile_le_exp2Tower T) 1
  have h2M_le : 2 * Fintype.card (Finset (RawProfile T)) ≤ 2 ^ (E + 1) := by
    calc 2 * Fintype.card (Finset (RawProfile T))
      _ ≤ 2 * 2 ^ E := Nat.mul_le_mul_left 2 hM_le
      _ = 2 ^ (E + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow_le :
      (2 * Fintype.card (Finset (RawProfile T))) ^ (Fintype.card (RawProfile T) + 1) ≤
        2 ^ ((E + 1) * (E + 1)) := by
    calc (2 * Fintype.card (Finset (RawProfile T))) ^ (Fintype.card (RawProfile T) + 1)
      _ ≤ (2 ^ (E + 1)) ^ (Fintype.card (RawProfile T) + 1) :=
        Nat.pow_le_pow_left h2M_le _
      _ ≤ (2 ^ (E + 1)) ^ (E + 1) :=
        Nat.pow_le_pow_right (Nat.two_pow_pos _) hS_le
      _ = 2 ^ ((E + 1) * (E + 1)) := (Nat.pow_mul 2 (E + 1) (E + 1)).symm
  have hsq_lt : (E + 1) * (E + 1) < 2 ^ E := by
    have hd : (E - 8) + 8 = E := Nat.sub_add_cancel hE8
    simpa [hd] using sq_succ_lt_two_pow (E - 8)
  have hlt : 2 ^ ((E + 1) * (E + 1)) < 2 ^ (2 ^ E) :=
    Nat.pow_lt_pow_right (by decide) hsq_lt
  exact lt_of_le_of_lt hpow_le hlt

/-- Implementation of `dynamic_tree_three_coloring_tower_lower_bound`. -/
theorem dynamic_tree_three_coloring_tower_lower_boundImpl {n T : ℕ} (hn : 0 < n)
    (h : Nonempty (DynamicLocalConnectedTreeAlg n T)) :
    n < exp2Tower (T + 2) := by
  rcases h with ⟨A₀⟩
  let A : DynamicLocalThreeColorAlg n T :=
    { color := fun P => A₀.color P (exists_tree_completionImpl hn P)
      proper := fun P => A₀.proper P (exists_tree_completionImpl hn P)
      local_update := fun P s v hv hU =>
        A₀.local_update P s (exists_tree_completionImpl hn P)
          (exists_tree_completionImpl hn (P.snoc s)) v hv hU }
  by_contra h_not_lt
  have h_ge : exp2Tower (T + 2) ≤ n := Nat.le_of_not_lt h_not_lt
  let S_max := Fintype.card (RawProfile T) + 1
  let N₀ := (2 * Fintype.card (Finset (RawProfile T))) ^ S_max
  have hN₀_lt : N₀ < exp2Tower (T + 2) := pairing_budget_lt_exp2Tower T
  have hN₀_le : N₀ ≤ n := le_trans (Nat.le_of_lt hN₀_lt) h_ge
  rcases init_isolated_trees N₀ hN₀_le with ⟨P₀, ts₀, _, _, hlen₀, hpair₀, hemb₀⟩
  rcases execute_pairing_rounds A S_max 0 P₀ ts₀
    (by omega) hpair₀ hemb₀ (fun _ _ => Nat.zero_le _) with
    ⟨P_fin, t_fin, hcard_fin⟩
  have hcard_ub : (RTree.profileSet (A.color P_fin) T t_fin).card ≤ Fintype.card (RawProfile T) :=
    Finset.card_le_univ _
  omega


theorem no_constant_locality_dynamic_tree_three_coloringImpl :
    Claim.no_constant_locality_dynamic_tree_three_coloring := by
  intro T
  refine ⟨exp2Tower (T + 2), ?_, fun n hn => ?_⟩
  · unfold exp2Tower
    exact Nat.two_pow_pos _
  · have hn_pos : 0 < n := by
      have h0 : 0 < exp2Tower (T + 2) := by
        unfold exp2Tower
        exact Nat.two_pow_pos _
      exact lt_of_lt_of_le h0 hn
    refine ⟨⟨fun A => ?_⟩, ⟨fun A => ?_⟩⟩
    · exact Nat.not_lt.mpr hn (dynamic_tree_three_coloring_tower_lower_boundImpl hn_pos ⟨A⟩)
    · exact Nat.not_lt.mpr hn
        (dynamic_tree_three_coloring_tower_lower_boundImpl hn_pos ⟨A.toConnectedTreeAlg⟩)

end TruthMines.Results.DynamicLocalTreeColoring
