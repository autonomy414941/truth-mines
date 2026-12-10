import TruthMines.CaccettaHaggkvistGirth.DigraphGirth
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chudnovsky–Seymour–Sullivan Feedback Arc Theorem and Fork Density Lower Bound

Complete, self-contained proof of Theorem 1.1 of Chudnovsky, Seymour, and Sullivan
(*Cycles in dense digraphs*, *Combinatorica* 28 (2008), 1–18), together with the
Hamburger–Haxell–Kostochka minimum-outdegree corollary and the finitary fork lower bound for
out-regular `3`-free digraphs:

* `exists_acyclic_deleteEdges_two_mul_card_le` and `exists_acyclic_deleteEdges_card_le_nonedgeCount`:
  every finite `3`-free digraph `D` admits an arc set `X` with `|X| ≤ γ(D)` whose deletion makes `D`
  acyclic (`β(D) ≤ γ(D)`).
* `minOutDegree_mul_succ_le_two_mul_card`: if `D \ X` is acyclic on a nonempty finite vertex set and
  `δ⁺(D) ≥ δ`, then `δ (δ + 1) ≤ 2 |X|` (proved by sink peeling without topological sorting).
* `sum_orderedForksAt_ge`: in any finite `d`-out-regular `3`-free digraph `D` on `N` vertices with
  `N ≤ 3 d + 1`, the number of ordered forks `(u → x, u → y, x..y nonadjacent)` is at least
  `N (3 d + 1 - N)²`.
-/

namespace TruthMines.CaccettaHaggkvistGirth

namespace Digraph

section CSS

instance instDecidableRelInduce {W : Type*} (D : Digraph W) [DecidableRel D.Adj] (P : W → Prop) :
    DecidableRel (D.induce P).Adj :=
  fun u v => ‹DecidableRel D.Adj› u.1 v.1

variable {V : Type*} [Fintype V]

/-- Number of ordered pairs `(u, v)` of distinct nonadjacent vertices in `D` (`= 2 γ(D)`). -/
def orderedNonedges (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1).card

/-- Number of unordered pairs `{u, v}` of distinct nonadjacent vertices in `D` (`γ(D)`). -/
def nonedgeCount (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] : ℕ :=
  D.orderedNonedges / 2

/-- Set of vertices distinct from `u` and nonadjacent to `u` in both directions. -/
def nonNeighbors (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v => v ≠ u ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u

@[simp]
theorem mem_nonNeighbors {D : Digraph V} [DecidableEq V] [DecidableRel D.Adj] {u v : V} :
    v ∈ D.nonNeighbors u ↔ v ≠ u ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u := by
  simp [nonNeighbors]

/-- Number of ordered forks `(x, y)` rooted at `u`: `u → x`, `u → y`, `x ≠ y`, and `x, y`
nonadjacent in `D`. -/
def orderedForksAt (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] (u : V) : ℕ :=
  (Finset.univ.filter fun p : V × V =>
    D.Adj u p.1 ∧ D.Adj u p.2 ∧ p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1).card

private theorem isWalk_stay_in_closed {W : Type*} {H : Digraph W} {P : W → Prop}
    (hclosed : ∀ a b, P a → H.Adj a b → P b) :
    ∀ {u v : W} {l : List W}, P u → H.IsWalk u v l → (∀ x ∈ l, P x) ∧ P v := by
  intro u v l
  induction l generalizing u with
  | nil =>
    intro hpu hw
    simp only [IsWalk] at hw
    subst hw
    exact ⟨fun _ hx => absurd hx List.not_mem_nil, hpu⟩
  | cons w t ih =>
    intro hpu ⟨huw, hwt⟩
    have hpw : P w := hclosed u w hpu huw
    obtain ⟨ht, hpv⟩ := ih hpw hwt
    refine ⟨?_, hpv⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hpw
    · exact ht x hxt

private theorem lift_walk_subtype {W : Type*} {H : Digraph W} {P : W → Prop} :
    ∀ {l : List W} {u v : W} (hu : P u) (hv : P v) (hl : ∀ x ∈ l, P x),
      H.IsWalk u v l →
      (H.induce P).IsWalk ⟨u, hu⟩ ⟨v, hv⟩ (l.attach.map fun x => ⟨x.1, hl x.1 x.2⟩)
  | [], u, v, hu, hv, _, hw => by
    simp only [IsWalk] at hw
    subst hw
    rfl
  | w :: t, u, v, hu, hv, hl, ⟨huw, hwt⟩ => by
    have hpw : P w := hl w List.mem_cons_self
    have hlt : ∀ x ∈ t, P x := fun x hx => hl x (List.mem_cons_of_mem w hx)
    have hcons :
        ((w :: t).attach.map fun x => (⟨x.1, hl x.1 x.2⟩ : {z // P z})) =
          ⟨w, hpw⟩ :: (t.attach.map fun x => ⟨x.1, hlt x.1 x.2⟩) := by
      simp [List.attach_cons]
    rw [hcons]
    exact ⟨huw, lift_walk_subtype hpw hv hlt hwt⟩

private theorem exists_cycle_induce_of_subset {W : Type*} {H : Digraph W} {P : W → Prop}
    {c : List W} (hc : H.IsCycle c) (hsub : ∀ x ∈ c, P x) :
    ∃ c', (H.induce P).IsCycle c' := by
  cases c with
  | nil => exact False.elim hc
  | cons u t =>
    have hpu : P u := hsub u List.mem_cons_self
    have hlt : ∀ x ∈ t ++ [u], P x := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hxt | hxu
      · exact hsub x (List.mem_cons_of_mem u hxt)
      · simp only [List.mem_singleton] at hxu
        subst hxu
        exact hpu
    have hw := lift_walk_subtype hpu hpu hlt hc.2
    have hne : (t ++ [u]).attach.map (fun x => (⟨x.1, hlt x.1 x.2⟩ : {w // P w})) ≠ [] := by
      simp
    obtain ⟨c', hc', _⟩ := exists_isCycle_le_of_closedWalk rfl hne hw
    exact ⟨c', hc'⟩

/-- **Chudnovsky–Seymour–Sullivan Theorem 1.1** (ordered-nonedge form): every finite `3`-free
digraph `D` admits a finite arc subset `X` with `2 |X| ≤ orderedNonedges D` such that `D \ X` is
acyclic. -/
theorem exists_acyclic_deleteEdges_two_mul_card_le :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      Fintype.card V = n → D.IsThreeFree →
      ∃ X : Finset (V × V),
        (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧ 2 * X.card ≤ D.orderedNonedges := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro V _ _ D _ hcard h3f
  rcases isEmpty_or_nonempty V with hemp | hneV
  · refine ⟨∅, ?_, by simp⟩
    intro c hc
    cases c with
    | nil => exact hc
    | cons u _ => exact IsEmpty.false u
  · let twoPaths : Finset (V × V × V) :=
      Finset.univ.filter fun t =>
        D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2 ∧ ¬ D.Adj t.1 t.2.2 ∧ ¬ D.Adj t.2.2 t.1
    let f : V → ℕ := fun v => (twoPaths.filter fun t => t.1 = v).card
    let g : V → ℕ := fun v => (twoPaths.filter fun t => t.2.1 = v).card
    have hsum_f : (∑ v : V, f v) = twoPaths.card := by
      simpa [f] using
        (Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.1)
          (s := twoPaths) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hsum_g : (∑ v : V, g v) = twoPaths.card := by
      simpa [g] using
        (Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.2.1)
          (s := twoPaths) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hex_v : ∃ v : V, f v ≤ g v := by
      by_contra hno
      have hlt : ∀ v ∈ (Finset.univ : Finset V), g v < f v := fun v _ =>
        Nat.lt_of_not_ge fun hle => hno ⟨v, hle⟩
      have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
      omega
    obtain ⟨v₀, hfg⟩ := hex_v
    let P₁ : V → Prop := fun u => D.Adj v₀ u
    let P₂ : V → Prop := fun u => u ≠ v₀ ∧ ¬ D.Adj v₀ u
    have hcard₁ : Fintype.card {u : V // P₁ u} < n := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (p := P₁) (x := v₀) (D.loopless v₀)
    have hcard₂ : Fintype.card {u : V // P₂ u} < n := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (p := P₂) (x := v₀) (fun h => h.1 rfl)
    obtain ⟨X₁, hacyc₁, hle₁⟩ := ih _ hcard₁ (D.induce P₁) rfl (h3f.induce P₁)
    obtain ⟨X₂, hacyc₂, hle₂⟩ := ih _ hcard₂ (D.induce P₂) rfl (h3f.induce P₂)
    let map₁ : {u // P₁ u} × {u // P₁ u} ↪ V × V :=
      ⟨fun p => (p.1.1, p.2.1), fun p q h => by
        ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]⟩
    let map₂ : {u // P₂ u} × {u // P₂ u} ↪ V × V :=
      ⟨fun p => (p.1.1, p.2.1), fun p q h => by
        ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]⟩
    let X₃ : Finset (V × V) :=
      Finset.univ.filter fun p =>
        D.Adj v₀ p.1 ∧ D.Adj p.1 p.2 ∧ p.2 ≠ v₀ ∧ ¬ D.Adj v₀ p.2 ∧ ¬ D.Adj p.2 v₀
    let X : Finset (V × V) := X₁.map map₁ ∪ X₂.map map₂ ∪ X₃
    have hX₃_le : X₃.card ≤ f v₀ := by
      refine Finset.card_le_card_of_injOn (fun p : V × V => (v₀, p.1, p.2)) ?_ ?_
      · intro p hp
        have hp' : p ∈ X₃ := Finset.mem_coe.mp hp
        obtain ⟨_, hp1, hp2, hp3, hp4, hp5⟩ := Finset.mem_filter.mp hp'
        apply Finset.mem_coe.mpr
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact ⟨hp1, hp2, hp3.symm, hp4, hp5⟩
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq] at heq
        ext
        · exact heq.2.1
        · exact heq.2.2
    have hnonedge_split :
        (D.induce P₁).orderedNonedges + (D.induce P₂).orderedNonedges + 2 * g v₀ ≤
          D.orderedNonedges := by
      let NE : Finset (V × V) :=
        Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1
      let S₁ : Finset (V × V) :=
        (Finset.univ.filter fun p : {u // P₁ u} × {u // P₁ u} =>
          p.1 ≠ p.2 ∧ ¬ (D.induce P₁).Adj p.1 p.2 ∧ ¬ (D.induce P₁).Adj p.2 p.1).map map₁
      let S₂ : Finset (V × V) :=
        (Finset.univ.filter fun p : {u // P₂ u} × {u // P₂ u} =>
          p.1 ≠ p.2 ∧ ¬ (D.induce P₂).Adj p.1 p.2 ∧ ¬ (D.induce P₂).Adj p.2 p.1).map map₂
      let Gset := twoPaths.filter fun t => t.2.1 = v₀
      let S₃a : Finset (V × V) := Gset.image fun t => (t.1, t.2.2)
      let S₃b : Finset (V × V) := Gset.image fun t => (t.2.2, t.1)
      have hS₃a_card : S₃a.card = g v₀ := by
        refine Finset.card_image_of_injOn ?_
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁.2.1 = v₀ := (Finset.mem_filter.mp ht₁).2
        have h2 : t₂.2.1 = v₀ := (Finset.mem_filter.mp ht₂).2
        simp only [Prod.mk.injEq] at heq
        rcases t₁ with ⟨a₁, b₁, c₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂⟩
        simp only at h1 h2 heq
        subst h1 h2
        simp [heq.1, heq.2]
      have hS₃b_card : S₃b.card = g v₀ := by
        refine Finset.card_image_of_injOn ?_
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁.2.1 = v₀ := (Finset.mem_filter.mp ht₁).2
        have h2 : t₂.2.1 = v₀ := (Finset.mem_filter.mp ht₂).2
        simp only [Prod.mk.injEq] at heq
        rcases t₁ with ⟨a₁, b₁, c₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂⟩
        simp only at h1 h2 heq
        subst h1 h2
        simp [heq.1, heq.2]
      have hP12_disj : ∀ x : V, P₁ x → ¬ P₂ x := fun x h1 h2 => h2.2 h1
      have hmem_G : ∀ t ∈ Gset, P₂ t.1 ∧ P₁ t.2.2 ∧ t.1 ≠ t.2.2 ∧
          ¬ D.Adj t.1 t.2.2 ∧ ¬ D.Adj t.2.2 t.1 := by
        intro t ht
        obtain ⟨htp, hmid⟩ := Finset.mem_filter.mp ht
        simp only [twoPaths, Finset.mem_filter, Finset.mem_univ, true_and] at htp
        rw [hmid] at htp
        refine ⟨⟨fun heq => D.loopless v₀ (heq ▸ htp.1), h3f.not_adj_symm htp.1⟩,
          htp.2.1, htp.2.2.1, htp.2.2.2.1, htp.2.2.2.2⟩
      have hsub : S₁ ∪ S₂ ∪ S₃a ∪ S₃b ⊆ NE := by
        intro p hp
        simp only [Finset.mem_union] at hp
        simp only [NE, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hp with ((h1 | h2) | h3a) | h3b
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨fun heq => hq.1 (Subtype.ext heq), hq.2.1, hq.2.2⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨fun heq => hq.1 (Subtype.ext heq), hq.2.1, hq.2.2⟩
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h3a
          obtain ⟨_, _, hne_t, hn1, hn2⟩ := hmem_G t ht
          exact ⟨hne_t, hn1, hn2⟩
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h3b
          obtain ⟨_, _, hne_t, hn1, hn2⟩ := hmem_G t ht
          exact ⟨hne_t.symm, hn2, hn1⟩
      have hS1_quad : ∀ p ∈ S₁, P₁ p.1 ∧ P₁ p.2 := by
        intro p hp
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
        exact ⟨q.1.2, q.2.2⟩
      have hS2_quad : ∀ p ∈ S₂, P₂ p.1 ∧ P₂ p.2 := by
        intro p hp
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
        exact ⟨q.1.2, q.2.2⟩
      have hS3a_quad : ∀ p ∈ S₃a, P₂ p.1 ∧ P₁ p.2 := by
        intro p hp
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨(hmem_G t ht).1, (hmem_G t ht).2.1⟩
      have hS3b_quad : ∀ p ∈ S₃b, P₁ p.1 ∧ P₂ p.2 := by
        intro p hp
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨(hmem_G t ht).2.1, (hmem_G t ht).1⟩
      have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 =>
        hP12_disj p.1 (hS1_quad p h1).1 (hS2_quad p h2).1
      have hd12_3a : Disjoint (S₁ ∪ S₂) S₃a := Finset.disjoint_left.mpr fun p h12 h3 => by
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hP12_disj p.1 (hS1_quad p h1).1 (hS3a_quad p h3).1
        · exact hP12_disj p.2 (hS3a_quad p h3).2 (hS2_quad p h2).2
      have hd123a_3b : Disjoint (S₁ ∪ S₂ ∪ S₃a) S₃b := Finset.disjoint_left.mpr fun p h123 h3b => by
        rcases Finset.mem_union.mp h123 with h12 | h3a
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact hP12_disj p.2 (hS1_quad p h1).2 (hS3b_quad p h3b).2
          · exact hP12_disj p.1 (hS3b_quad p h3b).1 (hS2_quad p h2).1
        · exact hP12_disj p.1 (hS3b_quad p h3b).1 (hS3a_quad p h3a).1
      have hle_ne := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd123a_3b,
          Finset.card_union_of_disjoint hd12_3a,
          Finset.card_union_of_disjoint hd12] at hle_ne
      simp only [S₁, S₂, Finset.card_map] at hle_ne
      rw [hS₃a_card, hS₃b_card] at hle_ne
      unfold orderedNonedges
      change _ ≤ NE.card
      omega
    have hX_card : 2 * X.card ≤ D.orderedNonedges := by
      have hcu : X.card ≤ X₁.card + X₂.card + X₃.card := by
        calc X.card ≤ (X₁.map map₁ ∪ X₂.map map₂).card + X₃.card := Finset.card_union_le _ _
          _ ≤ (X₁.map map₁).card + (X₂.map map₂).card + X₃.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = X₁.card + X₂.card + X₃.card := by simp
      omega
    refine ⟨X, ?_, hX_card⟩
    -- Acyclicity of `D' = D.deleteEdges X`
    let D' := D.deleteEdges (X : Set (V × V))
    have hclosed_P₁ : ∀ a b : V, P₁ a → D'.Adj a b → P₁ b := by
      intro a b ha ⟨hab, hnotX⟩
      by_contra hnb
      by_cases hbv : b = v₀
      · subst hbv
        exact h3f.not_adj_symm ha hab
      · by_cases hbv₀ : D.Adj b v₀
        · exact h3f.not_triangle ha hab hbv₀
        · apply hnotX
          have hmem3 : (a, b) ∈ X₃ := by
            simp only [X₃, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨ha, hab, hbv, hnb, hbv₀⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_right _ hmem3)
    intro c hc
    cases c with
    | nil => exact hc
    | cons u t =>
      by_cases hpu : P₁ u
      · obtain ⟨ht_in, _⟩ := isWalk_stay_in_closed hclosed_P₁ hpu hc.2
        have hall_P₁ : ∀ x ∈ u :: t, P₁ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hpu
          · exact ht_in x (List.mem_append_left _ hxt)
        obtain ⟨c₁, hc₁⟩ := exists_cycle_induce_of_subset hc hall_P₁
        have hsub₁ : ∀ p q : {w // P₁ w},
            (D'.induce P₁).Adj p q → ((D.induce P₁).deleteEdges (X₁ : Set _)).Adj p q := by
          intro p q ⟨hpq, hnotX⟩
          refine ⟨hpq, fun hmem₁ => hnotX ?_⟩
          have : (p.1, q.1) ∈ X₁.map map₁ := Finset.mem_map.mpr ⟨(p, q), hmem₁, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ this))
        have hc₁' := hc₁.map_injective id Function.injective_id hsub₁
        rw [List.map_id] at hc₁'
        exact hacyc₁ c₁ hc₁'
      · have hnone_P₁ : ∀ x ∈ u :: t, ¬ P₁ x := by
          intro x hx hpx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hpu hpx
          · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hxt
            have hdecomp : (t₁ ++ x :: t₂) ++ [u] = (t₁ ++ [x]) ++ (t₂ ++ [u]) := by
              simp [List.append_assoc]
            have hw := hc.2
            rw [hdecomp] at hw
            obtain ⟨z, hw₁, hw₂⟩ := hw.split
            have hne₁ : t₁ ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])
            have hzx : z = x := by
              have := hw₁.getLast_eq hne₁
              simpa using this.symm
            rw [hzx] at hw₂
            obtain ⟨_, hp_end⟩ := isWalk_stay_in_closed hclosed_P₁ hpx hw₂
            exact hpu hp_end
        have hnone_v₀ : ∀ x ∈ u :: t, x ≠ v₀ := by
          intro x hx hxv
          subst hxv
          rcases List.mem_cons.mp hx with hEq | hxt
          · cases t with
            | nil => exact D'.loopless u hc.2.1
            | cons w t' =>
              have hpw : P₁ w := by
                have hadj : D.Adj u w := hc.2.1.1
                simpa [P₁, hEq] using hadj
              exact hnone_P₁ w (List.mem_cons_of_mem u List.mem_cons_self) hpw
          · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hxt
            cases t₂ with
            | nil =>
              obtain ⟨z, hw₁, hw₂⟩ := hc.2.split
              have hne₁ : t₁ ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])
              have hzx : z = x := by
                have := hw₁.getLast_eq hne₁
                simpa using this.symm
              rw [hzx] at hw₂
              exact hpu hw₂.1.1
            | cons w t₂' =>
              have hdecomp : (t₁ ++ x :: w :: t₂') ++ [u] = (t₁ ++ [x]) ++ (w :: (t₂' ++ [u])) := by
                simp [List.append_assoc]
              have hw := hc.2
              rw [hdecomp] at hw
              obtain ⟨z, hw₁, hw₂⟩ := hw.split
              have hne₁ : t₁ ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])
              have hzx : z = x := by
                have := hw₁.getLast_eq hne₁
                simpa using this.symm
              rw [hzx] at hw₂
              have hmem_w : w ∈ u :: (t₁ ++ x :: w :: t₂') := by simp
              exact hnone_P₁ w hmem_w hw₂.1.1
        have hall_P₂ : ∀ x ∈ u :: t, P₂ x := fun x hx => ⟨hnone_v₀ x hx, hnone_P₁ x hx⟩
        obtain ⟨c₂, hc₂⟩ := exists_cycle_induce_of_subset hc hall_P₂
        have hsub₂ : ∀ p q : {w // P₂ w},
            (D'.induce P₂).Adj p q → ((D.induce P₂).deleteEdges (X₂ : Set _)).Adj p q := by
          intro p q ⟨hpq, hnotX⟩
          refine ⟨hpq, fun hmem₂ => hnotX ?_⟩
          have : (p.1, q.1) ∈ X₂.map map₂ := Finset.mem_map.mpr ⟨(p, q), hmem₂, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ this))
        have hc₂' := hc₂.map_injective id Function.injective_id hsub₂
        rw [List.map_id] at hc₂'
        exact hacyc₂ c₂ hc₂'

/-- **Chudnovsky–Seymour–Sullivan Theorem 1.1** (`β(D) ≤ γ(D)`): every finite `3`-free digraph `D`
admits a finite arc set `X` of cardinality at most `D.nonedgeCount` such that `D \ X` is acyclic. -/
theorem exists_acyclic_deleteEdges_card_le_nonedgeCount [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (h3f : D.IsThreeFree) :
    ∃ X : Finset (V × V),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧ X.card ≤ D.nonedgeCount := by
  obtain ⟨X, hacyc, hle⟩ := exists_acyclic_deleteEdges_two_mul_card_le (Fintype.card V) D rfl h3f
  exact ⟨X, hacyc, by unfold nonedgeCount; omega⟩

/-- **Sink-peeling minimum out-degree lemma**: if deleting `X` from a nonempty finite digraph `D`
with minimum out-degree at least `δ` produces an acyclic digraph, then `δ (δ + 1) ≤ 2 |X|`. -/
theorem minOutDegree_mul_succ_le_two_mul_card :
    ∀ (δ : ℕ) {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : Digraph V) [DecidableRel D.Adj] (X : Finset (V × V)),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic → D.HasMinOutDegree δ →
      δ * (δ + 1) ≤ 2 * X.card := by
  intro δ
  induction δ with
  | zero =>
    intro V _ _ _ D _ X _ _
    simp
  | succ δ ih =>
    intro V _ _ _ D _ X hacyc hmin
    classical
    let H := D.deleteEdges (X : Set (V × V))
    obtain ⟨v₀, hsink⟩ := exists_outDegree_eq_zero_of_isAcyclic H hacyc
    let X_head : Finset (V × V) := X.filter fun p => p.1 = v₀
    let X_rest : Finset (V × V) := X.filter fun p => p.1 ≠ v₀ ∧ p.2 ≠ v₀
    have hdisj : Disjoint X_head X_rest :=
      Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hcard_split : X_head.card + X_rest.card ≤ X.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hhead_ge : δ + 1 ≤ X_head.card := by
      have hdeg := hmin v₀
      refine le_trans hdeg (Finset.card_le_card_of_injOn (fun w : V => (v₀, w)) ?_ ?_)
      · intro w hw
        have hadj : D.Adj v₀ w := D.mem_outNeighbors.mp hw
        have hnotH : ¬ H.Adj v₀ w := by
          intro hH
          have hmemH : w ∈ H.outNeighbors v₀ := H.mem_outNeighbors.mpr hH
          have hne0 : (H.outNeighbors v₀).card ≠ 0 :=
            Finset.card_ne_zero.mpr ⟨w, hmemH⟩
          exact hne0 hsink
        have hmemX : (v₀, w) ∈ X := by
          by_contra hnotX
          exact hnotH ⟨hadj, hnotX⟩
        exact Finset.mem_filter.mpr ⟨hmemX, rfl⟩
      · intro w₁ _ w₂ _ heq
        exact (Prod.mk.injEq _ _ _ _).mp heq |>.2
    rcases Nat.eq_zero_or_pos δ with rfl | hδpos
    · omega
    · have hex_other : ∃ u₁ : V, u₁ ≠ v₀ := by
        have hdeg : δ + 1 ≤ (D.outNeighbors v₀).card := hmin v₀
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (D.outNeighbors v₀).card)
        have hadj₁ : D.Adj v₀ u₁ := D.mem_outNeighbors.mp hu₁
        exact ⟨u₁, fun heq => D.loopless v₀ (heq ▸ hadj₁)⟩
      obtain ⟨u₁, hu₁⟩ := hex_other
      let P : V → Prop := fun u => u ≠ v₀
      have : Nonempty {u : V // P u} := ⟨⟨u₁, hu₁⟩⟩
      let D' := D.induce P
      let X' : Finset ({u // P u} × {u // P u}) :=
        Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ X
      have hX'_le : X'.card ≤ X_rest.card := by
        refine Finset.card_le_card_of_injOn (fun p : {u // P u} × {u // P u} => (p.1.1, p.2.1)) ?_ ?_
        · intro p hp
          have hmemX := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨hmemX, p.1.2, p.2.2⟩
        · intro p₁ _ p₂ _ heq
          simp only [Prod.mk.injEq] at heq
          ext
          · exact heq.1
          · exact heq.2
      have hacyc' : (D'.deleteEdges (X' : Set _)).IsAcyclic := by
        intro c hc
        have hsub : ∀ p q : {u // P u},
            (D'.deleteEdges (X' : Set _)).Adj p q → (H.induce P).Adj p q := by
          intro p q ⟨hpq, hnotX'⟩
          refine ⟨hpq, fun hmemX => hnotX' ?_⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemX⟩)
        have hc' := hc.map_injective id Function.injective_id hsub
        rw [List.map_id] at hc'
        exact (hacyc.induce P) c hc'
      have hmin' : D'.HasMinOutDegree δ := by
        intro u
        have hdeg := hmin u.1
        have hsub_out : D.outNeighbors u.1 \ {v₀} ⊆
            (D'.outNeighbors u).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          intro w hw
          obtain ⟨hw_out, hw_ne⟩ := Finset.mem_sdiff.mp hw
          have hpw : P w := Finset.mem_singleton.not.mp hw_ne
          exact Finset.mem_map.mpr ⟨⟨w, hpw⟩, D'.mem_outNeighbors.mpr (D.mem_outNeighbors.mp hw_out), rfl⟩
        have h1 := Finset.card_le_card hsub_out
        rw [Finset.card_map] at h1
        have h2 : (D.outNeighbors u.1).card - 1 ≤ (D.outNeighbors u.1 \ {v₀}).card := by
          have := Finset.card_sdiff_add_card_inter (D.outNeighbors u.1) {v₀}
          have hinter : (D.outNeighbors u.1 ∩ {v₀}).card ≤ ({v₀} : Finset V).card :=
            Finset.card_le_card Finset.inter_subset_right
          simp only [Finset.card_singleton] at hinter
          omega
        change δ ≤ (D'.outNeighbors u).card
        unfold outDegree at hdeg
        omega
      have hih := ih D' X' hacyc' hmin'
      calc (δ + 1) * (δ + 1 + 1) = δ * (δ + 1) + 2 * (δ + 1) := by ring
        _ ≤ 2 * X'.card + 2 * X_head.card := by omega
        _ ≤ 2 * X_rest.card + 2 * X_head.card := by omega
        _ ≤ 2 * X.card := by omega

/-- **Hamburger–Haxell–Kostochka degree bound**: every nonempty finite `3`-free digraph `D` with
minimum out-degree at least `δ` satisfies `δ (δ + 1) ≤ D.orderedNonedges` (`= 2 γ(D)`). -/
theorem minOutDegree_mul_succ_le_orderedNonedges [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] (h3f : D.IsThreeFree) {δ : ℕ}
    (hmin : D.HasMinOutDegree δ) :
    δ * (δ + 1) ≤ D.orderedNonedges := by
  obtain ⟨X, hacyc, hX⟩ := exists_acyclic_deleteEdges_two_mul_card_le (Fintype.card V) D rfl h3f
  exact le_trans (minOutDegree_mul_succ_le_two_mul_card δ D X hacyc hmin) hX

/-- In any finite `d`-out-regular `3`-free digraph `D` on `N` vertices with `N ≤ 3 d + 1`,
`N * (3 d + 1 - N)² ≤ ∑ u, orderedForksAt D u`. -/
theorem sum_orderedForksAt_ge [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) {d : ℕ} (hreg : D.IsOutRegular d)
    (hdense : Fintype.card V ≤ 3 * d + 1) :
    (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) ^ 2 ≤
      ∑ u : V, (D.orderedForksAt u : ℝ) := by
  rcases isEmpty_or_nonempty V with hemp | hneV
  · simp [Fintype.card_eq_zero]
  · have hpart : ∀ u : V, 1 + D.outDegree u + D.inDegree u + (D.nonNeighbors u).card =
        Fintype.card V := by
      intro u
      have huniv : (Finset.univ : Finset V) =
          ({u} ∪ D.outNeighbors u) ∪ (D.inNeighbors u ∪ D.nonNeighbors u) := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
          mem_outNeighbors, mem_inNeighbors, mem_nonNeighbors, true_iff]
        by_cases hwu : w = u
        · left; left; exact hwu
        · by_cases huw : D.Adj u w
          · left; right; exact huw
          · by_cases hwu' : D.Adj w u
            · right; left; exact hwu'
            · right; right; exact ⟨hwu, huw, hwu'⟩
      have hd1 : Disjoint ({u} : Finset V) (D.outNeighbors u) :=
        Finset.disjoint_singleton_left.mpr (D.not_mem_outNeighbors_self u)
      have hd2 : Disjoint (D.inNeighbors u) (D.nonNeighbors u) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 =>
          (D.mem_nonNeighbors.mp hw2).2.2 (D.mem_inNeighbors.mp hw1)
      have hd3 : Disjoint ({u} ∪ D.outNeighbors u) (D.inNeighbors u ∪ D.nonNeighbors u) := by
        refine Finset.disjoint_left.mpr fun w hwL hwR => ?_
        rcases Finset.mem_union.mp hwL with hwu | huw
        · rw [Finset.mem_singleton.mp hwu] at hwR
          rcases Finset.mem_union.mp hwR with hin | hnon
          · exact D.loopless u (D.mem_inNeighbors.mp hin)
          · exact (D.mem_nonNeighbors.mp hnon).1 rfl
        · have hadj : D.Adj u w := D.mem_outNeighbors.mp huw
          rcases Finset.mem_union.mp hwR with hin | hnon
          · exact h3f.not_adj_symm hadj (D.mem_inNeighbors.mp hin)
          · exact (D.mem_nonNeighbors.mp hnon).2.1 hadj
      have hcard_u : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
      rw [huniv, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2, Finset.card_singleton] at hcard_u
      unfold outDegree inDegree
      omega
    have hpoint : ∀ u : V,
        (d : ℝ) - ((D.nonNeighbors u).card : ℝ) ≤ Real.sqrt (D.orderedForksAt u : ℝ) := by
      intro u
      by_cases hle : d ≤ (D.nonNeighbors u).card
      · have hneg : (d : ℝ) - ((D.nonNeighbors u).card : ℝ) ≤ 0 := by
          have : (d : ℝ) ≤ ((D.nonNeighbors u).card : ℝ) := Nat.cast_le.mpr hle
          linarith
        exact le_trans hneg (Real.sqrt_nonneg _)
      · have hgt : (D.nonNeighbors u).card < d := Nat.lt_of_not_ge hle
        have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
        let PA : V → Prop := fun x => D.Adj u x
        have hexA : ∃ x : V, PA x := by
          have hcardA : (D.outNeighbors u).card = d := hreg u
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (hcardA ▸ hd_pos)
          exact ⟨x, D.mem_outNeighbors.mp hx⟩
        obtain ⟨x₀, hx₀⟩ := hexA
        have : Nonempty {x : V // PA x} := ⟨⟨x₀, hx₀⟩⟩
        let DA := D.induce PA
        obtain ⟨w, _, hw_min⟩ :=
          Finset.exists_min_image (Finset.univ : Finset {x : V // PA x})
            (fun y => DA.outDegree y) Finset.univ_nonempty
        let δ := DA.outDegree w
        have hminDA : DA.HasMinOutDegree δ := fun y => hw_min y (Finset.mem_univ y)
        have hδ_sq : δ * (δ + 1) ≤ DA.orderedNonedges :=
          minOutDegree_mul_succ_le_orderedNonedges DA (h3f.induce PA) hminDA
        have hfork_eq : DA.orderedNonedges = D.orderedForksAt u := by
          unfold orderedNonedges orderedForksAt
          refine Finset.card_bij (fun (p : {x // PA x} × {x // PA x}) _ => (p.1.1, p.2.1)) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨p.1.2, p.2.2, fun heq => hp.1 (Subtype.ext heq), hp.2.1, hp.2.2⟩
          · intro p₁ _ p₂ _ heq
            simp only [Prod.mk.injEq] at heq
            ext
            · exact heq.1
            · exact heq.2
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            refine ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2.1⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun heq => hq.2.2.1 (congrArg Subtype.val heq), hq.2.2.2.1, hq.2.2.2.2⟩
        have hw_deg : d ≤ δ + (D.nonNeighbors u).card := by
          have hsub_w : D.outNeighbors w.1 ⊆
              (DA.outNeighbors w).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D.nonNeighbors u := by
            intro z hz
            have hwz : D.Adj w.1 z := D.mem_outNeighbors.mp hz
            by_cases huz : D.Adj u z
            · exact Finset.mem_union_left _
                (Finset.mem_map.mpr ⟨⟨z, huz⟩, DA.mem_outNeighbors.mpr hwz, rfl⟩)
            · apply Finset.mem_union_right
              rw [D.mem_nonNeighbors]
              refine ⟨?_, huz, ?_⟩
              · intro hzu_eq
                subst hzu_eq
                exact h3f.not_adj_symm w.2 hwz
              · intro hzu
                exact h3f.not_triangle w.2 hwz hzu
          calc d = D.outDegree w.1 := (hreg w.1).symm
            _ ≤ ((DA.outNeighbors w).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D.nonNeighbors u).card :=
                Finset.card_le_card hsub_w
            _ ≤ ((DA.outNeighbors w).map ⟨Subtype.val, Subtype.val_injective⟩).card +
                (D.nonNeighbors u).card := Finset.card_union_le _ _
            _ = δ + (D.nonNeighbors u).card := by simp [δ]; rfl
        have hdiff_le_δ : (d : ℝ) - ((D.nonNeighbors u).card : ℝ) ≤ (δ : ℝ) := by
          have : (d : ℝ) ≤ (δ : ℝ) + ((D.nonNeighbors u).card : ℝ) := by exact_mod_cast hw_deg
          linarith
        have hδ_le_sqrt : (δ : ℝ) ≤ Real.sqrt (D.orderedForksAt u : ℝ) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg δ)]
          apply Real.sqrt_le_sqrt
          have h1 : δ * δ ≤ D.orderedForksAt u := by
            rw [← hfork_eq]
            exact le_trans (Nat.mul_le_mul_left δ (Nat.le_succ δ)) hδ_sq
          have h2 : ((δ * δ : ℕ) : ℝ) ≤ (D.orderedForksAt u : ℝ) := Nat.cast_le.mpr h1
          simpa [sq] using h2
        exact le_trans hdiff_le_δ hδ_le_sqrt
    have hsum_lhs :
        (∑ u : V, ((d : ℝ) - ((D.nonNeighbors u).card : ℝ))) =
          (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) := by
      have hpoint_eq : ∀ u : V,
          (d : ℝ) - ((D.nonNeighbors u).card : ℝ) =
            2 * (d : ℝ) + (D.inDegree u : ℝ) - (Fintype.card V : ℝ) + 1 := by
        intro u
        have hp : (1 : ℝ) + (D.outDegree u : ℝ) + (D.inDegree u : ℝ) +
            ((D.nonNeighbors u).card : ℝ) = (Fintype.card V : ℝ) := by
          exact_mod_cast hpart u
        have hr : (D.outDegree u : ℝ) = (d : ℝ) := by exact_mod_cast hreg u
        linarith
      have hsum_in : (∑ u : V, (D.inDegree u : ℝ)) = (Fintype.card V : ℝ) * (d : ℝ) := by
        have h1 : (∑ u : V, D.inDegree u) = Fintype.card V * d := by
          rw [D.sum_inDegree_eq_sum_outDegree]
          calc (∑ u : V, D.outDegree u) = ∑ _u : V, d := Finset.sum_congr rfl fun u _ => hreg u
            _ = Fintype.card V * d := by simp
        exact_mod_cast h1
      calc (∑ u : V, ((d : ℝ) - ((D.nonNeighbors u).card : ℝ)))
          = ∑ u : V, (2 * (d : ℝ) + (D.inDegree u : ℝ) - (Fintype.card V : ℝ) + 1) :=
              Finset.sum_congr rfl fun u _ => hpoint_eq u
        _ = (∑ _u : V, (2 * (d : ℝ) - (Fintype.card V : ℝ) + 1)) + ∑ u : V, (D.inDegree u : ℝ) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => by ring
        _ = (Fintype.card V : ℝ) * (2 * (d : ℝ) - (Fintype.card V : ℝ) + 1) +
            (Fintype.card V : ℝ) * (d : ℝ) := by
              rw [hsum_in, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) := by ring
    have hsum_le :
        (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) ≤
          ∑ u : V, Real.sqrt (D.orderedForksAt u : ℝ) := by
      rw [← hsum_lhs]
      exact Finset.sum_le_sum fun u _ => hpoint u
    have hnonneg_lhs : 0 ≤ (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) := by
      apply mul_nonneg (Nat.cast_nonneg _)
      have : (Fintype.card V : ℝ) ≤ 3 * (d : ℝ) + 1 := by exact_mod_cast hdense
      linarith
    have hcs :
        (∑ u : V, Real.sqrt (D.orderedForksAt u : ℝ)) ^ 2 ≤
          (Fintype.card V : ℝ) * ∑ u : V, (Real.sqrt (D.orderedForksAt u : ℝ)) ^ 2 := by
      let g : V → ℝ := fun u => Real.sqrt (D.orderedForksAt u : ℝ)
      have hdiff_nonneg : (0 : ℝ) ≤ ∑ u : V, ∑ v : V, (g u - g v) ^ 2 :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
      have hdiff_eq :
          (∑ u : V, ∑ v : V, (g u - g v) ^ 2) =
            2 * (Fintype.card V : ℝ) * (∑ u : V, g u ^ 2) - 2 * (∑ u : V, g u) ^ 2 := by
        have hexp : ∀ u : V, (∑ v : V, (g u - g v) ^ 2) =
            (Fintype.card V : ℝ) * g u ^ 2 - 2 * g u * (∑ v : V, g v) + ∑ v : V, g v ^ 2 := by
          intro u
          have h1 : (∑ v : V, (g u - g v) ^ 2) =
              ∑ v : V, ((g u ^ 2 - 2 * g u * g v) + g v ^ 2) :=
            Finset.sum_congr rfl fun v _ => by ring
          have h2 : (∑ v : V, (g u ^ 2 - 2 * g u * g v)) =
              (∑ _v : V, g u ^ 2) - ∑ v : V, (2 * g u * g v) := Finset.sum_sub_distrib _ _
          have h3 : (∑ v : V, (2 * g u * g v)) = 2 * g u * ∑ v : V, g v := by
            rw [← Finset.mul_sum]
          rw [h1, Finset.sum_add_distrib, h2, h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have houter : (∑ u : V, ((Fintype.card V : ℝ) * g u ^ 2 - 2 * g u * (∑ v : V, g v) + ∑ v : V, g v ^ 2)) =
            (∑ u : V, (Fintype.card V : ℝ) * g u ^ 2) - (∑ u : V, 2 * g u * (∑ v : V, g v)) +
              ∑ _u : V, (∑ v : V, g v ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hm1 : (∑ u : V, (Fintype.card V : ℝ) * g u ^ 2) = (Fintype.card V : ℝ) * ∑ u : V, g u ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        have hm2 : (∑ u : V, 2 * g u * (∑ v : V, g v)) = 2 * (∑ u : V, g u) ^ 2 := by
          have : (∑ u : V, 2 * g u * (∑ v : V, g v)) = (∑ u : V, g u) * (2 * ∑ v : V, g v) := by
            calc (∑ u : V, 2 * g u * (∑ v : V, g v))
                = ∑ u : V, g u * (2 * ∑ v : V, g v) := Finset.sum_congr rfl fun u _ => by ring
              _ = (∑ u : V, g u) * (2 * ∑ v : V, g v) := (Finset.sum_mul _ _ _).symm
          rw [this]; ring
        rw [Finset.sum_congr rfl fun u _ => hexp u, houter, hm1, hm2, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring
      linarith
    have hsq_le :
        ((Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1)) ^ 2 ≤
          (Fintype.card V : ℝ) * ∑ u : V, (D.orderedForksAt u : ℝ) := by
      calc ((Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1)) ^ 2
          ≤ (∑ u : V, Real.sqrt (D.orderedForksAt u : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hnonneg_lhs hsum_le 2
        _ ≤ (Fintype.card V : ℝ) * ∑ u : V, (Real.sqrt (D.orderedForksAt u : ℝ)) ^ 2 := hcs
        _ = (Fintype.card V : ℝ) * ∑ u : V, (D.orderedForksAt u : ℝ) := by
              congr 1
              refine Finset.sum_congr rfl fun u _ =>
                Real.sq_sqrt (Nat.cast_nonneg (D.orderedForksAt u))
    have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith

end CSS

end Digraph

end TruthMines.CaccettaHaggkvistGirth
