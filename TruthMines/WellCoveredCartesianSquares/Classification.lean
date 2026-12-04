import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Minimal

/-!
# Well-covered Cartesian squares

A graph is well-covered when all its maximal independent sets have the same size. For a graph `G`
on a finite vertex type, this file proves:

* `isWellCovered_square_iff`: the Cartesian square `G □ G` is well-covered if and only if every
  connected component of `G` is complete, that is, two distinct vertices joined by a walk are
  adjacent;
* `isCluster_of_isWellCovered_square`: the "only if" direction, which is the new part;
* `isWellCovered_square_iff_eq_top`: for connected `G`, the square `G □ G` is well-covered if and
  only if `G` is complete;
* `hasWellCoveredPowers_square_iff_eq_top`: for connected `G`, every power of `G □ G` is
  well-covered if and only if `G` is complete. The "only if" part answers Question 1.2 of Ma, Vu,
  and Zhang, "Well-Covered Powers: Cartesian Products and Cayley Graphs" (arXiv:2611.03956).

The proof is the one in `experiments/well-covered-cartesian-squares/README.md`, and the names of
the lemmas and steps below are the names used there.

## How the file is organised

The induction removes a maximal independent set `I` from `G`. To avoid subtypes, the file works
with a graph `G` on a fixed vertex type together with a finite set `A` that contains every vertex
with a neighbour, and with maximal independent sets inside the region `A ×ˢ A` of `G □ G`
(`MaxIndepIn`, `WellCoveredIn`). Removing `I` replaces `G` by `deleteVertices G I` and `A` by
`A \ I`. `maxIndepIn_univ_iff` shows that for the region `Finset.univ` the definition agrees with
Mathlib's `Maximal` and `SimpleGraph.IsIndepSet`, which the final statements use.
-/

namespace TruthMines.WellCoveredCartesianSquares

section Regions

variable {W : Type*}

/-- `s` is a maximal independent set of the subgraph of `H` induced on `U`. -/
def MaxIndepIn (H : SimpleGraph W) (U s : Finset W) : Prop :=
  s ⊆ U ∧ (∀ a ∈ s, ∀ b ∈ s, ¬H.Adj a b) ∧ ∀ a ∈ U, a ∉ s → ∃ b ∈ s, H.Adj a b

/-- All maximal independent sets of the subgraph of `H` induced on `U` have the same size. -/
def WellCoveredIn (H : SimpleGraph W) (U : Finset W) : Prop :=
  ∀ s t, MaxIndepIn H U s → MaxIndepIn H U t → s.card = t.card

/-- An independent set inside `U` extends to a maximal independent set inside `U`. -/
theorem exists_maxIndepIn (H : SimpleGraph W) {U s₀ : Finset W} (hsub : s₀ ⊆ U)
    (hind : ∀ a ∈ s₀, ∀ b ∈ s₀, ¬H.Adj a b) : ∃ s, s₀ ⊆ s ∧ MaxIndepIn H U s := by
  classical
  obtain ⟨s, hs, hmax⟩ :=
    (U.powerset.filter fun t => s₀ ⊆ t ∧ ∀ c ∈ t, ∀ d ∈ t, ¬H.Adj c d).exists_max_image
      Finset.card
      ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, Finset.Subset.refl _, hind⟩⟩
  obtain ⟨hsU, hs₀, hsind⟩ := Finset.mem_filter.mp hs
  rw [Finset.mem_powerset] at hsU
  refine ⟨s, hs₀, hsU, hsind, fun a haU has => ?_⟩
  by_contra hno
  have hno' : ∀ b ∈ s, ¬H.Adj a b := fun b hb hab => hno ⟨b, hb, hab⟩
  have hmem : insert a s ∈
      U.powerset.filter fun t => s₀ ⊆ t ∧ ∀ c ∈ t, ∀ d ∈ t, ¬H.Adj c d := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · exact Finset.insert_subset haU hsU
    · exact fun x hx => Finset.mem_insert_of_mem (hs₀ hx)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hy with hy | hy
      · rw [hx, hy] at hxy
        exact H.irrefl hxy
      · rw [hx] at hxy
        exact hno' y hy hxy
      · rw [hy] at hxy
        exact hno' x hx hxy.symm
      · exact hsind x hx y hy hxy
  have hle := hmax _ hmem
  rw [Finset.card_insert_of_notMem has] at hle
  omega

/-- Well-coveredness of a region depends only on the adjacency inside the region. -/
theorem WellCoveredIn.congr {H H' : SimpleGraph W} {U : Finset W} (h : WellCoveredIn H U)
    (hadj : ∀ a ∈ U, ∀ b ∈ U, (H.Adj a b ↔ H'.Adj a b)) : WellCoveredIn H' U := by
  have key : ∀ s, MaxIndepIn H' U s → MaxIndepIn H U s := by
    rintro s ⟨hsU, hind, hmax⟩
    refine ⟨hsU, fun a ha b hb hab => hind a ha b hb ((hadj a (hsU ha) b (hsU hb)).mp hab),
      fun a haU has => ?_⟩
    obtain ⟨b, hb, hab⟩ := hmax a haU has
    exact ⟨b, hb, (hadj a haU b (hsU hb)).mpr hab⟩
  exact fun s t hs ht => h s t (key s hs) (key t ht)

/-- Lemma 1 (removal). `S` is an independent set inside `U`, and `U'` is the part of `U` outside
the closed neighbourhood of `S`. -/
theorem WellCoveredIn.of_removal {H : SimpleGraph W} {U U' S : Finset W}
    (h : WellCoveredIn H U) (hU' : U' ⊆ U) (hSU : S ⊆ U)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ¬H.Adj a b) (hdisj : ∀ a ∈ U', a ∉ S)
    (hno : ∀ a ∈ U', ∀ b ∈ S, ¬H.Adj a b)
    (hcov : ∀ a ∈ U, a ∉ U' → a ∉ S → ∃ b ∈ S, H.Adj a b) : WellCoveredIn H U' := by
  classical
  have key : ∀ M, MaxIndepIn H U' M →
      MaxIndepIn H U (S ∪ M) ∧ (S ∪ M).card = S.card + M.card := by
    rintro M ⟨hMU, hMind, hMmax⟩
    refine ⟨⟨Finset.union_subset hSU (hMU.trans hU'), ?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact hS a ha b hb hab
      · exact hno b (hMU hb) a ha hab.symm
      · exact hno a (hMU ha) b hb hab
      · exact hMind a ha b hb hab
    · intro a haU ha
      have haS : a ∉ S := fun h => ha (Finset.mem_union_left _ h)
      have haM : a ∉ M := fun h => ha (Finset.mem_union_right _ h)
      by_cases haU' : a ∈ U'
      · obtain ⟨b, hb, hab⟩ := hMmax a haU' haM
        exact ⟨b, Finset.mem_union_right _ hb, hab⟩
      · obtain ⟨b, hb, hab⟩ := hcov a haU haU' haS
        exact ⟨b, Finset.mem_union_left _ hb, hab⟩
    · exact Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun a haS haM => hdisj a (hMU haM) haS)
  intro s t hs ht
  have h1 := h _ _ (key s hs).1 (key t ht).1
  rw [(key s hs).2, (key t ht).2] at h1
  omega

/-- Lemma 2 (swap). -/
theorem not_wellCoveredIn_of_swap {H : SimpleGraph W} {U B : Finset W} {p q₁ q₂ : W}
    (hBU : B ⊆ U) (hB : ∀ a ∈ B, ∀ b ∈ B, ¬H.Adj a b) (hp : p ∈ B)
    (hq₁U : q₁ ∈ U) (hq₂U : q₂ ∈ U) (hq : q₁ ≠ q₂) (hqq : ¬H.Adj q₁ q₂)
    (hpq₁ : H.Adj p q₁) (hpq₂ : H.Adj p q₂)
    (hcov₁ : ∀ n ∈ U, H.Adj q₁ n → n = p ∨ ∃ b ∈ B, H.Adj n b)
    (hcov₂ : ∀ n ∈ U, H.Adj q₂ n → n = p ∨ ∃ b ∈ B, H.Adj n b) : ¬WellCoveredIn H U := by
  classical
  intro hwc
  obtain ⟨O, hBO, hOU, hOind, hOmax⟩ := exists_maxIndepIn H hBU hB
  have hpO : p ∈ O := hBO hp
  have hq₁O : q₁ ∉ O := fun h => hOind p hpO q₁ h hpq₁
  have hq₂O : q₂ ∉ O := fun h => hOind p hpO q₂ h hpq₂
  have key : ∀ q, (∀ n ∈ U, H.Adj q n → n = p ∨ ∃ b ∈ B, H.Adj n b) →
      ∀ x ∈ O.erase p, ¬H.Adj q x := by
    intro q hcov x hx hadj
    have hxO := Finset.mem_of_mem_erase hx
    rcases hcov x (hOU hxO) hadj with h | ⟨b, hb, hxb⟩
    · exact Finset.ne_of_mem_erase hx h
    · exact hOind x hxO b (hBO hb) hxb
  have hq₂E : q₂ ∉ O.erase p := fun h => hq₂O (Finset.mem_of_mem_erase h)
  have hq₁I : q₁ ∉ insert q₂ (O.erase p) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hq h
    · exact hq₁O (Finset.mem_of_mem_erase h)
  have hsub : insert q₁ (insert q₂ (O.erase p)) ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | hx
    · rw [h]
      exact hq₁U
    rcases Finset.mem_insert.mp hx with h | hx
    · rw [h]
      exact hq₂U
    · exact hOU (Finset.mem_of_mem_erase hx)
  have hind : ∀ a ∈ insert q₁ (insert q₂ (O.erase p)),
      ∀ b ∈ insert q₁ (insert q₂ (O.erase p)), ¬H.Adj a b := by
    intro a ha b hb hab
    rw [Finset.mem_insert, Finset.mem_insert] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · rw [ha, hb] at hab
      exact H.irrefl hab
    · rw [ha, hb] at hab
      exact hqq hab
    · rw [ha] at hab
      exact key q₁ hcov₁ b hb hab
    · rw [ha, hb] at hab
      exact hqq hab.symm
    · rw [ha, hb] at hab
      exact H.irrefl hab
    · rw [ha] at hab
      exact key q₂ hcov₂ b hb hab
    · rw [hb] at hab
      exact key q₁ hcov₁ a ha hab.symm
    · rw [hb] at hab
      exact key q₂ hcov₂ a ha hab.symm
    · exact hOind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
  obtain ⟨O', hO₀O', hO'⟩ := exists_maxIndepIn H hsub hind
  have h1 := hwc O O' ⟨hOU, hOind, hOmax⟩ hO'
  have h2 := Finset.card_le_card hO₀O'
  rw [Finset.card_insert_of_notMem hq₁I, Finset.card_insert_of_notMem hq₂E,
    Finset.card_erase_of_mem hpO] at h2
  have h3 : 0 < O.card := Finset.card_pos.mpr ⟨p, hpO⟩
  omega

/-- For the region of all vertices, `MaxIndepIn` is maximality among independent sets in the
sense of Mathlib. -/
theorem maxIndepIn_univ_iff [Fintype W] {H : SimpleGraph W} {s : Finset W} :
    MaxIndepIn H Finset.univ s ↔ Maximal (fun u : Finset W => H.IsIndepSet (u : Set W)) s := by
  classical
  constructor
  · rintro ⟨-, hind, hmax⟩
    refine ⟨fun a ha b hb _ => hind a ha b hb, fun t ht hst a hat => ?_⟩
    by_contra has
    obtain ⟨b, hb, hab⟩ := hmax a (Finset.mem_univ a) has
    exact ht hat (hst hb) (H.ne_of_adj hab) hab
  · rintro ⟨hind, hmax⟩
    refine ⟨Finset.subset_univ s, fun a ha b hb hab => hind ha hb (H.ne_of_adj hab) hab,
      fun a _ has => ?_⟩
    by_contra hno
    have hins : H.IsIndepSet ((insert a s : Finset W) : Set W) := by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hxy (hx.trans hy.symm)
      · rw [hx] at hadj
        exact hno ⟨y, hy, hadj⟩
      · rw [hy] at hadj
        exact hno ⟨x, hx, hadj.symm⟩
      · exact hind hx hy hxy hadj
    exact has (hmax hins (Finset.subset_insert a s) (Finset.mem_insert_self a s))

end Regions

/-- A graph is well-covered when all its maximal independent sets have the same size. -/
def IsWellCovered {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ s t : Finset W, Maximal (fun u : Finset W => H.IsIndepSet (u : Set W)) s →
    Maximal (fun u : Finset W => H.IsIndepSet (u : Set W)) t → s.card = t.card

theorem wellCoveredIn_univ_iff {W : Type*} [Fintype W] {H : SimpleGraph W} :
    WellCoveredIn H Finset.univ ↔ IsWellCovered H :=
  ⟨fun h s t hs ht => h s t (maxIndepIn_univ_iff.mpr hs) (maxIndepIn_univ_iff.mpr ht),
    fun h s t hs ht => h s t (maxIndepIn_univ_iff.mp hs) (maxIndepIn_univ_iff.mp ht)⟩

section Squares

variable {V : Type*}

/-- Adjacency in the Cartesian square, for explicit pairs. -/
theorem box_adj {G : SimpleGraph V} {a b c d : V} :
    (G □ G).Adj (a, b) (c, d) ↔ G.Adj a c ∧ b = d ∨ G.Adj b d ∧ a = c :=
  Iff.rfl

theorem mem_square_of_adj {G : SimpleGraph V} {A : Finset V}
    (hsupp : ∀ x y, G.Adj x y → x ∈ A) {x y : V × V} (hx : x ∈ A ×ˢ A)
    (h : (G □ G).Adj x y) : y ∈ A ×ˢ A := by
  rw [Finset.mem_product] at hx ⊢
  rcases SimpleGraph.boxProd_adj.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hsupp _ _ h1.symm, by rw [← h2]; exact hx.2⟩
  · exact ⟨by rw [← h2]; exact hx.1, hsupp _ _ h1.symm⟩

/-- Lemma 2 for the Cartesian square. The set `B` consists of the pairs `(a, b)` with `P a b`,
the pair `p` is `(c, d)`, and the two swapped pairs are `(c', d)` and `(c, d')`. The last four
hypotheses say that every neighbour of a swapped pair other than `p` has a neighbour in `B`. -/
theorem not_wellCoveredIn_square {G : SimpleGraph V} {A : Finset V}
    (hsupp : ∀ x y, G.Adj x y → x ∈ A) (P : V → V → Prop) {c d c' d' : V}
    (hind : ∀ a b a' b', P a b → P a' b' → ¬(G □ G).Adj (a, b) (a', b'))
    (hp : P c d) (hc : G.Adj c c') (hd : G.Adj d d')
    (h₁₁ : ∀ w, G.Adj c' w → w = c ∨ ∃ a b, P a b ∧ (G □ G).Adj (w, d) (a, b))
    (h₁₂ : ∀ w, G.Adj d w → ∃ a b, P a b ∧ (G □ G).Adj (c', w) (a, b))
    (h₂₁ : ∀ w, G.Adj c w → ∃ a b, P a b ∧ (G □ G).Adj (w, d') (a, b))
    (h₂₂ : ∀ w, G.Adj d' w → w = d ∨ ∃ a b, P a b ∧ (G □ G).Adj (c, w) (a, b)) :
    ¬WellCoveredIn (G □ G) (A ×ˢ A) := by
  classical
  have hcA : c ∈ A := hsupp _ _ hc
  have hc'A : c' ∈ A := hsupp _ _ hc.symm
  have hdA : d ∈ A := hsupp _ _ hd
  have hd'A : d' ∈ A := hsupp _ _ hd.symm
  have cover : ∀ n : V × V, n ∈ A ×ˢ A → (∃ a b, P a b ∧ (G □ G).Adj n (a, b)) →
      ∃ b ∈ (A ×ˢ A).filter (fun x => P x.1 x.2), (G □ G).Adj n b := by
    rintro n hn ⟨a, b, hab, hadj⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨mem_square_of_adj hsupp hn hadj, hab⟩, hadj⟩
  refine not_wellCoveredIn_of_swap (B := (A ×ˢ A).filter (fun x => P x.1 x.2)) (p := (c, d))
    (q₁ := (c', d)) (q₂ := (c, d')) (Finset.filter_subset _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy hadj
    exact hind x.1 x.2 y.1 y.2 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hadj
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcA, hdA⟩, hp⟩
  · exact Finset.mem_product.mpr ⟨hc'A, hdA⟩
  · exact Finset.mem_product.mpr ⟨hcA, hd'A⟩
  · intro h
    have e : c' = c := (Prod.mk.inj h).1
    rw [e] at hc
    exact G.irrefl hc
  · intro h
    rcases box_adj.mp h with ⟨_, e⟩ | ⟨_, e⟩
    · rw [e] at hd
      exact G.irrefl hd
    · rw [e] at hc
      exact G.irrefl hc
  · exact box_adj.mpr (Or.inl ⟨hc, rfl⟩)
  · exact box_adj.mpr (Or.inr ⟨hd, rfl⟩)
  · rintro ⟨n₁, n₂⟩ hn hadj
    rcases box_adj.mp hadj with ⟨h, e⟩ | ⟨h, e⟩
    · subst e
      rcases h₁₁ n₁ h with h | h
      · left
        rw [h]
      · right
        exact cover _ hn h
    · subst e
      right
      exact cover _ hn (h₁₂ n₂ h)
  · rintro ⟨n₁, n₂⟩ hn hadj
    rcases box_adj.mp hadj with ⟨h, e⟩ | ⟨h, e⟩
    · subst e
      right
      exact cover _ hn (h₂₁ n₁ h)
    · subst e
      rcases h₂₂ n₂ h with h | h
      · left
        rw [h]
      · right
        exact cover _ hn h

/-- Lemma 3 (pendant vertex). -/
theorem not_wellCoveredIn_of_pendant {G : SimpleGraph V} {A : Finset V}
    (hsupp : ∀ x y, G.Adj x y → x ∈ A) {l s t : V} (hl : ∀ w, G.Adj l w → w = s)
    (hls : G.Adj l s) (hst : G.Adj s t) (htl : t ≠ l) : ¬WellCoveredIn (G □ G) (A ×ˢ A) := by
  have hsymm : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have hirr : ∀ x, ¬G.Adj x x := fun _ h => G.irrefl h
  refine not_wellCoveredIn_square hsupp
    (fun a b => (a = s ∧ b = l) ∨ (a = l ∧ b = t) ∨ (a = b ∧ G.Adj s a ∧ a ≠ l))
    (c := s) (d := l) (c' := l) (d' := s) ?_ (Or.inl ⟨rfl, rfl⟩) hls.symm hls ?_ ?_ ?_ ?_
  · rintro a b a' b' (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩)
      (⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, f3⟩) hadj <;>
      rcases box_adj.mp hadj with ⟨g, e⟩ | ⟨g, e⟩ <;> grind
  · intro w hw
    exact Or.inl (hl w hw)
  · intro w hw
    rw [hl w hw]
    exact ⟨l, t, Or.inr (Or.inl ⟨rfl, rfl⟩), box_adj.mpr (Or.inr ⟨hst, rfl⟩)⟩
  · intro w hw
    by_cases hwl : w = l
    · rw [hwl]
      exact ⟨l, t, Or.inr (Or.inl ⟨rfl, rfl⟩), box_adj.mpr (Or.inr ⟨hst, rfl⟩)⟩
    · exact ⟨w, w, Or.inr (Or.inr ⟨rfl, hw, hwl⟩), box_adj.mpr (Or.inr ⟨hw, rfl⟩)⟩
  · intro w hw
    by_cases hwl : w = l
    · exact Or.inl hwl
    · exact Or.inr ⟨w, w, Or.inr (Or.inr ⟨rfl, hw, hwl⟩), box_adj.mpr (Or.inl ⟨hw, rfl⟩)⟩

/-- Lemma 4 (twins). -/
theorem not_wellCoveredIn_of_twins {G : SimpleGraph V} {A : Finset V}
    (hsupp : ∀ x y, G.Adj x y → x ∈ A) {x₀ x₁ y₀ y₁ : V} (hxy : G.Adj x₀ y₀)
    (hx : ∀ w, G.Adj x₀ w → G.Adj x₁ w) (hy : ∀ w, G.Adj y₀ w → G.Adj y₁ w)
    (hx₁ : x₁ ≠ x₀) (hy₁ : y₁ ≠ y₀)
    (hix : ∀ w w', G.Adj x₀ w → G.Adj x₀ w' → ¬G.Adj w w')
    (hiy : ∀ w w', G.Adj y₀ w → G.Adj y₀ w' → ¬G.Adj w w') :
    ¬WellCoveredIn (G □ G) (A ×ˢ A) := by
  have hsymm : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have hirr : ∀ x, ¬G.Adj x x := fun _ h => G.irrefl h
  refine not_wellCoveredIn_square hsupp
    (fun a b => (a = x₀ ∧ b = y₀) ∨ (b = x₀ ∧ G.Adj y₀ a ∧ a ≠ x₀) ∨
      (a = y₀ ∧ G.Adj x₀ b ∧ b ≠ y₀))
    (c := x₀) (d := y₀) (c' := y₀) (d' := x₀) ?_ (Or.inl ⟨rfl, rfl⟩) hxy hxy.symm ?_ ?_ ?_ ?_
  · rintro a b a' b' (⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩)
      (⟨f1, f2⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩) hadj <;>
      rcases box_adj.mp hadj with ⟨g, e⟩ | ⟨g, e⟩ <;> grind
  · intro w hw
    by_cases hwx : w = x₀
    · exact Or.inl hwx
    · exact Or.inr ⟨w, x₀, Or.inr (Or.inl ⟨rfl, hw, hwx⟩),
        box_adj.mpr (Or.inr ⟨hxy.symm, rfl⟩)⟩
  · intro w hw
    exact ⟨y₀, y₁, Or.inr (Or.inr ⟨rfl, (hy x₀ hxy.symm).symm, hy₁⟩),
      box_adj.mpr (Or.inr ⟨(hy w hw).symm, rfl⟩)⟩
  · intro w hw
    exact ⟨x₁, x₀, Or.inr (Or.inl ⟨rfl, (hx y₀ hxy).symm, hx₁⟩),
      box_adj.mpr (Or.inl ⟨(hx w hw).symm, rfl⟩)⟩
  · intro w hw
    by_cases hwy : w = y₀
    · exact Or.inl hwy
    · exact Or.inr ⟨y₀, w, Or.inr (Or.inr ⟨rfl, hw, hwy⟩), box_adj.mpr (Or.inl ⟨hxy, rfl⟩)⟩

/-- Lemma 5 (two adjacent vertices of degree two). -/
theorem not_wellCoveredIn_of_degree_two {G : SimpleGraph V} {A : Finset V}
    (hsupp : ∀ x y, G.Adj x y → x ∈ A) {a' a u v b : V}
    (hu : ∀ w, G.Adj u w → w = a ∨ w = v) (hv : ∀ w, G.Adj v w → w = u ∨ w = b)
    (ha'a : G.Adj a' a) (hau : G.Adj a u) (huv : G.Adj u v) (hvb : G.Adj v b)
    (hav : a ≠ v) (hbu : b ≠ u) (hab : a ≠ b) (ha'u : a' ≠ u) :
    ¬WellCoveredIn (G □ G) (A ×ˢ A) := by
  have hsymm : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have hirr : ∀ x, ¬G.Adj x x := fun _ h => G.irrefl h
  refine not_wellCoveredIn_square hsupp
    (fun x y => (x = u ∧ y = u) ∨ (x = v ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = a' ∧ y = v))
    (c := u) (d := u) (c' := v) (d' := v) ?_ (Or.inl ⟨rfl, rfl⟩) huv huv ?_ ?_ ?_ ?_
  · rintro x y x' y' (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩)
      (⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩) hadj <;>
      rcases box_adj.mp hadj with ⟨g, e⟩ | ⟨g, e⟩ <;> grind
  · intro w hw
    rcases hv w hw with h | h
    · exact Or.inl h
    · rw [h]
      exact Or.inr ⟨b, a, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        box_adj.mpr (Or.inr ⟨hau.symm, rfl⟩)⟩
  · intro w hw
    rcases hu w hw with h | h
    · rw [h]
      exact ⟨b, a, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), box_adj.mpr (Or.inl ⟨hvb, rfl⟩)⟩
    · rw [h]
      exact ⟨v, b, Or.inr (Or.inl ⟨rfl, rfl⟩), box_adj.mpr (Or.inr ⟨hvb, rfl⟩)⟩
  · intro w hw
    rcases hu w hw with h | h
    · rw [h]
      exact ⟨a', v, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
        box_adj.mpr (Or.inl ⟨ha'a.symm, rfl⟩)⟩
    · rw [h]
      exact ⟨v, b, Or.inr (Or.inl ⟨rfl, rfl⟩), box_adj.mpr (Or.inr ⟨hvb, rfl⟩)⟩
  · intro w hw
    rcases hv w hw with h | h
    · exact Or.inl h
    · rw [h]
      exact Or.inr ⟨v, b, Or.inr (Or.inl ⟨rfl, rfl⟩), box_adj.mpr (Or.inl ⟨huv, rfl⟩)⟩

/-- Adjacency is transitive on distinct vertices: every connected component is complete. -/
def IsCluster (G : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z

/-- The vertex `y` has two non-adjacent neighbours. This is the set `Z` of the README. -/
def InZ (G : SimpleGraph V) (y : V) : Prop :=
  ∃ x z, G.Adj y x ∧ G.Adj y z ∧ x ≠ z ∧ ¬G.Adj x z

/-- The graph `G` without the edges that meet `I`. -/
def deleteVertices (G : SimpleGraph V) (I : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ I ∧ y ∉ I
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem deleteVertices_adj {G : SimpleGraph V} {I : Finset V} {x y : V} :
    (deleteVertices G I).Adj x y ↔ G.Adj x y ∧ x ∉ I ∧ y ∉ I :=
  Iff.rfl

/-- Step 1. Removing a maximal independent set `I` of `G` keeps the square well-covered. -/
theorem wellCoveredIn_deleteVertices [DecidableEq V] {G : SimpleGraph V} {A I : Finset V}
    (hI : MaxIndepIn G A I) (h : WellCoveredIn (G □ G) (A ×ˢ A)) :
    WellCoveredIn (deleteVertices G I □ deleteVertices G I) ((A \ I) ×ˢ (A \ I)) := by
  obtain ⟨hIA, hIind, hImax⟩ := hI
  have h1 : WellCoveredIn (G □ G) ((A \ I) ×ˢ (A \ I)) := by
    refine h.of_removal (S := I ×ˢ I) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset
    · exact Finset.product_subset_product hIA hIA
    · intro x hx y hy hadj
      rw [Finset.mem_product] at hx hy
      rcases SimpleGraph.boxProd_adj.mp hadj with ⟨g, _⟩ | ⟨g, _⟩
      · exact hIind _ hx.1 _ hy.1 g
      · exact hIind _ hx.2 _ hy.2 g
    · intro x hx hxS
      rw [Finset.mem_product] at hx hxS
      exact (Finset.mem_sdiff.mp hx.1).2 hxS.1
    · intro x hx y hy hadj
      rw [Finset.mem_product] at hx hy
      rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, e⟩ | ⟨_, e⟩
      · exact (Finset.mem_sdiff.mp hx.2).2 (by rw [e]; exact hy.2)
      · exact (Finset.mem_sdiff.mp hx.1).2 (by rw [e]; exact hy.1)
    · intro x hxU hxU' hxS
      rw [Finset.mem_product] at hxU hxU' hxS
      by_cases h1 : x.1 ∈ I
      · have h2 : x.2 ∉ I := fun h2 => hxS ⟨h1, h2⟩
        obtain ⟨j, hj, hadj⟩ := hImax x.2 hxU.2 h2
        exact ⟨(x.1, j), Finset.mem_product.mpr ⟨h1, hj⟩,
          SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hadj, rfl⟩)⟩
      · obtain ⟨i, hi, hadj⟩ := hImax x.1 hxU.1 h1
        have h2 : x.2 ∈ I := by
          by_contra h2
          exact hxU' ⟨Finset.mem_sdiff.mpr ⟨hxU.1, h1⟩, Finset.mem_sdiff.mpr ⟨hxU.2, h2⟩⟩
        exact ⟨(i, x.2), Finset.mem_product.mpr ⟨hi, h2⟩,
          SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩)⟩
  refine h1.congr ?_
  intro x hx y hy
  rw [Finset.mem_product] at hx hy
  have hx1 := (Finset.mem_sdiff.mp hx.1).2
  have hx2 := (Finset.mem_sdiff.mp hx.2).2
  have hy1 := (Finset.mem_sdiff.mp hy.1).2
  have hy2 := (Finset.mem_sdiff.mp hy.2).2
  constructor
  · intro hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨g, e⟩ | ⟨g, e⟩
    · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨deleteVertices_adj.mpr ⟨g, hx1, hy1⟩, e⟩)
    · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨deleteVertices_adj.mpr ⟨g, hx2, hy2⟩, e⟩)
  · intro hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨g, e⟩ | ⟨g, e⟩
    · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨(deleteVertices_adj.mp g).1, e⟩)
    · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨(deleteVertices_adj.mp g).1, e⟩)

/-- The statement (✻) of the README, for an independent set with at most three vertices: there
is no induced path `(x, y, z)` whose three vertices have neighbours `a`, `b`, `c` that are
pairwise non-adjacent. The hypothesis `ih` is the induction hypothesis. -/
theorem star_of_ih {G : SimpleGraph V} {A : Finset V} (hsupp : ∀ x y, G.Adj x y → x ∈ A)
    (hwc : WellCoveredIn (G □ G) (A ×ˢ A))
    (ih : ∀ (A' : Finset V) (G' : SimpleGraph V), A'.card < A.card →
      (∀ x y, G'.Adj x y → x ∈ A') → WellCoveredIn (G' □ G') (A' ×ˢ A') → IsCluster G')
    {x y z a b c : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) (hnxz : ¬G.Adj x z)
    (hab : ¬G.Adj a b) (hac : ¬G.Adj a c) (hbc : ¬G.Adj b c)
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hzc : G.Adj z c) : False := by
  classical
  have haA : a ∈ A := hsupp _ _ hxa.symm
  have hbA : b ∈ A := hsupp _ _ hyb.symm
  have hcA : c ∈ A := hsupp _ _ hzc.symm
  have hD : insert a (insert b ({c} : Finset V)) ⊆ A :=
    Finset.insert_subset haA (Finset.insert_subset hbA (Finset.singleton_subset_iff.mpr hcA))
  have hDind : ∀ p ∈ insert a (insert b ({c} : Finset V)),
      ∀ q ∈ insert a (insert b ({c} : Finset V)), ¬G.Adj p q := by
    intro p hp q hq hpq
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rw [hp, hq] at hpq
    · exact G.irrefl hpq
    · exact hab hpq
    · exact hac hpq
    · exact hab hpq.symm
    · exact G.irrefl hpq
    · exact hbc hpq
    · exact hac hpq.symm
    · exact hbc hpq.symm
    · exact G.irrefl hpq
  obtain ⟨I, hDI, hI⟩ := exists_maxIndepIn G hD hDind
  have haI : a ∈ I := hDI (Finset.mem_insert_self _ _)
  have hbI : b ∈ I := hDI (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcI : c ∈ I :=
    hDI (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hxI : x ∉ I := fun h => hI.2.1 x h a haI hxa
  have hyI : y ∉ I := fun h => hI.2.1 y h b hbI hyb
  have hzI : z ∉ I := fun h => hI.2.1 z h c hcI hzc
  have hlt : (A \ I).card < A.card := Finset.card_lt_card (Finset.sdiff_ssubset hI.1 ⟨a, haI⟩)
  have hsupp' : ∀ x y, (deleteVertices G I).Adj x y → x ∈ A \ I := fun x y h =>
    Finset.mem_sdiff.mpr ⟨hsupp x y (deleteVertices_adj.mp h).1, (deleteVertices_adj.mp h).2.1⟩
  have hcl := ih (A \ I) (deleteVertices G I) hlt hsupp' (wellCoveredIn_deleteVertices hI hwc)
  exact hnxz (deleteVertices_adj.mp (hcl x y z (deleteVertices_adj.mpr ⟨hxy, hxI, hyI⟩)
    (deleteVertices_adj.mpr ⟨hyz, hyI, hzI⟩) hxz)).1

/-- Steps 2 to 9. A graph whose square is well-covered and that satisfies (✻) has no induced
path on three vertices. -/
theorem isCluster_of_star {G : SimpleGraph V} {A : Finset V} (hsupp : ∀ x y, G.Adj x y → x ∈ A)
    (hwc : WellCoveredIn (G □ G) (A ×ˢ A))
    (star : ∀ x y z a b c : V, G.Adj x y → G.Adj y z → x ≠ z → ¬G.Adj x z → ¬G.Adj a b →
      ¬G.Adj a c → ¬G.Adj b c → G.Adj x a → G.Adj y b → G.Adj z c → False) :
    IsCluster G := by
  -- Step 2: two non-adjacent vertices have no two adjacent common neighbours.
  have hdiam : ∀ x z y w : V, G.Adj x y → G.Adj y z → G.Adj x w → G.Adj w z → x ≠ z →
      ¬G.Adj x z → ¬G.Adj y w := by
    intro x z y w hxy hyz hxw hwz hxz hnxz hyw
    exact star x y z w w w hxy hyz hxz hnxz G.irrefl G.irrefl G.irrefl hxw hyw hwz.symm
  -- Step 3: a vertex whose neighbour has a second neighbour has a second neighbour itself.
  have hpend : ∀ l s t : V, G.Adj l s → G.Adj s t → t ≠ l → ∃ w, G.Adj l w ∧ w ≠ s := by
    intro l s t hls hst htl
    by_contra hno
    have hl : ∀ w, G.Adj l w → w = s := by
      intro w hw
      by_contra hws
      exact hno ⟨w, hw, hws⟩
    exact not_wellCoveredIn_of_pendant hsupp hl hls hst htl hwc
  -- Step 4: if two neighbours `x`, `w` of `y` are adjacent, every other neighbour of `y` is
  -- adjacent to `x`.
  have hclique : ∀ y x w z : V, G.Adj y x → G.Adj y w → G.Adj x w → G.Adj y z → z ≠ x →
      G.Adj z x := by
    intro y x w z hyx hyw hxw hyz hzx
    by_contra hnzx
    have hnxz : ¬G.Adj x z := fun h => hnzx h.symm
    have hzw : z ≠ w := by
      intro h
      rw [h] at hnxz
      exact hnxz hxw
    have hnzw : ¬G.Adj z w := fun h =>
      hdiam x z y w hyx.symm hyz hxw h.symm (Ne.symm hzx) hnxz hyw
    have hz : ∀ v, G.Adj z v → v = y := by
      intro v hzv
      by_contra hvy
      have hwv : G.Adj w v := by
        by_contra hnwv
        exact star x y z w w v hyx.symm hyz (Ne.symm hzx) hnxz G.irrefl hnwv hnwv hxw hyw hzv
      have hxv : G.Adj x v := by
        by_contra hnxv
        exact star w y z x x v hyw.symm hyz (Ne.symm hzw) (fun h => hnzw h.symm) G.irrefl
          hnxv hnxv hxw.symm hyx hzv
      by_cases hvy' : G.Adj v y
      · exact hdiam z w y v hyz.symm hyw hzv hwv.symm hzw hnzw hvy'.symm
      · exact hdiam v y x w hxv.symm hyx.symm hwv.symm hyw.symm hvy hvy' hxw
    obtain ⟨w', hzw', hw'y⟩ := hpend z y x hyz.symm hyx (Ne.symm hzx)
    exact hw'y (hz w' hzw')
  -- Step 5: the neighbourhood of a vertex of `Z` is independent, and lies in `Z`.
  have hZind : ∀ y, InZ G y → ∀ x w, G.Adj y x → G.Adj y w → ¬G.Adj x w := by
    rintro y ⟨x₀, z₀, hyx₀, hyz₀, hne, hnadj⟩ x w hyx hyw hxw
    by_cases h : x₀ = x
    · have hz₀x : z₀ ≠ x := fun h' => hne (h.trans h'.symm)
      have h1 : G.Adj z₀ x := hclique y x w z₀ hyx hyw hxw hyz₀ hz₀x
      rw [h] at hnadj
      exact hnadj h1.symm
    · have h1 : G.Adj x₀ x := hclique y x w x₀ hyx hyw hxw hyx₀ h
      have h2 : G.Adj z₀ x₀ := hclique y x₀ x z₀ hyx₀ hyx h1 hyz₀ (Ne.symm hne)
      exact hnadj h2.symm
  have hZnbr : ∀ y u, InZ G y → G.Adj y u → InZ G u := by
    intro y u hy hyu
    have hind := hZind y hy
    obtain ⟨x₀, z₀, hyx₀, hyz₀, hne, -⟩ := hy
    obtain ⟨t, hyt, htu⟩ : ∃ t, G.Adj y t ∧ t ≠ u := by
      by_cases h : x₀ = u
      · exact ⟨z₀, hyz₀, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨x₀, hyx₀, h⟩
    obtain ⟨u', huu', hu'y⟩ := hpend u y t hyu.symm hyt htu
    exact ⟨y, u', hyu.symm, huu', Ne.symm hu'y, fun h => hind u u' hyu h huu'⟩
  -- Step 6: two vertices with two common neighbours, one of them in `Z`, are twins.
  have htwin : ∀ x x' y v : V, InZ G x → y ≠ v → G.Adj x y → G.Adj x v → G.Adj x' y →
      G.Adj x' v → ∀ w, G.Adj x w → G.Adj x' w := by
    intro x x' y v hx hyv hxy hxv hx'y hx'v w hxw
    by_contra hnx'w
    exact star y x v x' w x' hxy.symm hxv hyv (hZind x hx y v hxy hxv) hnx'w G.irrefl
      (fun h => hnx'w h.symm) hx'y.symm hxw hx'v.symm
  -- Step 7: no two distinct vertices of `Z` have two common neighbours.
  have hno2 : ∀ x₀ x₁ y₀ y₁ : V, InZ G x₀ → x₀ ≠ x₁ → y₀ ≠ y₁ → G.Adj x₀ y₀ → G.Adj x₀ y₁ →
      G.Adj x₁ y₀ → G.Adj x₁ y₁ → False := by
    intro x₀ x₁ y₀ y₁ hx₀ hx hy h00 h01 h10 h11
    have hy₀ : InZ G y₀ := hZnbr x₀ y₀ hx₀ h00
    exact not_wellCoveredIn_of_twins hsupp h00 (htwin x₀ x₁ y₀ y₁ hx₀ hy h00 h01 h10 h11)
      (htwin y₀ y₁ x₀ x₁ hy₀ hx h00.symm h10.symm h01.symm h11.symm) (Ne.symm hx) (Ne.symm hy)
      (hZind x₀ hx₀) (hZind y₀ hy₀) hwc
  -- Step 8: a vertex of `Z` has no three neighbours.
  have hdeg : ∀ y x₁ x₂ x₃ : V, InZ G y → G.Adj y x₁ → G.Adj y x₂ → G.Adj y x₃ → x₁ ≠ x₂ →
      x₁ ≠ x₃ → x₂ ≠ x₃ → False := by
    intro y x₁ x₂ x₃ hy h1 h2 h3 h12 h13 h23
    have hind := hZind y hy
    have other : ∀ x, G.Adj y x → ∃ v, G.Adj x v ∧
        ∀ x', G.Adj y x' → x' ≠ x → ¬G.Adj x' v := by
      intro x hyx
      have hxZ : InZ G x := hZnbr y x hy hyx
      obtain ⟨p, q, hxp, hxq, hpq, -⟩ := hxZ
      obtain ⟨v, hxv, hvy⟩ : ∃ v, G.Adj x v ∧ v ≠ y := by
        by_cases h : p = y
        · exact ⟨q, hxq, fun h' => hpq (h.trans h'.symm)⟩
        · exact ⟨p, hxp, h⟩
      exact ⟨v, hxv, fun x' hyx' hx'x hx'v =>
        hno2 x x' y v (hZnbr y x hy hyx) (Ne.symm hx'x) (Ne.symm hvy) hyx.symm hxv hyx'.symm
          hx'v⟩
    obtain ⟨v₁, hx₁v₁, hv₁⟩ := other x₁ h1
    obtain ⟨v₂, hx₂v₂, hv₂⟩ := other x₂ h2
    obtain ⟨v₃, hx₃v₃, hv₃⟩ := other x₃ h3
    have h12' : G.Adj v₁ v₂ := by
      by_contra hn
      exact star x₁ y x₂ v₁ x₃ v₂ h1.symm h2 h12 (hind x₁ x₂ h1 h2)
        (fun h => hv₁ x₃ h3 (Ne.symm h13) h.symm) hn (hv₂ x₃ h3 (Ne.symm h23)) hx₁v₁ h3 hx₂v₂
    have h13' : G.Adj v₁ v₃ := by
      by_contra hn
      exact star x₁ y x₃ v₁ x₂ v₃ h1.symm h3 h13 (hind x₁ x₃ h1 h3)
        (fun h => hv₁ x₂ h2 (Ne.symm h12) h.symm) hn (hv₃ x₂ h2 h23) hx₁v₁ h2 hx₃v₃
    have h23' : G.Adj v₂ v₃ := by
      by_contra hn
      exact star x₂ y x₃ v₂ x₁ v₃ h2.symm h3 h23 (hind x₂ x₃ h2 h3)
        (fun h => hv₂ x₁ h1 h12 h.symm) hn (hv₃ x₁ h1 h13) hx₂v₂ h1 hx₃v₃
    exact hZind v₁ (hZnbr x₁ v₁ (hZnbr y x₁ hy h1) hx₁v₁) v₂ v₃ h12' h13' h23'
  have htwo : ∀ u, InZ G u → ∃ a v, G.Adj u a ∧ G.Adj u v ∧ a ≠ v ∧ ¬G.Adj a v ∧
      ∀ w, G.Adj u w → w = a ∨ w = v := by
    intro u hu
    obtain ⟨a, v, hua, huv, hav, hnav⟩ := hu
    refine ⟨a, v, hua, huv, hav, hnav, fun w huw => ?_⟩
    by_contra hw
    obtain ⟨hwa, hwv⟩ := not_or.mp hw
    exact hdeg u a v w ⟨a, v, hua, huv, hav, hnav⟩ hua huv huw hav (Ne.symm hwa) (Ne.symm hwv)
  -- Step 9.
  intro x y z hxy hyz hxz
  by_contra hnxz
  have hyZ : InZ G y := ⟨x, z, hxy.symm, hyz, hxz, hnxz⟩
  obtain ⟨a, v, hya, hyv, hav, hnav, hu⟩ := htwo y hyZ
  obtain ⟨p, q, hvp, hvq, hpq, -, hv⟩ := htwo v (hZnbr y v hyZ hyv)
  obtain ⟨b, hvb, hby, hv'⟩ : ∃ b, G.Adj v b ∧ b ≠ y ∧ ∀ w, G.Adj v w → w = y ∨ w = b := by
    rcases hv y hyv.symm with h | h
    · exact ⟨q, hvq, fun h' => hpq (h.symm.trans h'.symm), fun w hw =>
        (hv w hw).elim (fun h1 => Or.inl (h1.trans h.symm)) Or.inr⟩
    · exact ⟨p, hvp, fun h' => hpq (h'.trans h), fun w hw =>
        (hv w hw).elim Or.inr (fun h1 => Or.inl (h1.trans h.symm))⟩
  obtain ⟨p', q', hap', haq', hp'q', -⟩ := hZnbr y a hyZ hya
  obtain ⟨a', haa', ha'y⟩ : ∃ a', G.Adj a a' ∧ a' ≠ y := by
    by_cases h : p' = y
    · exact ⟨q', haq', fun h' => hp'q' (h.trans h'.symm)⟩
    · exact ⟨p', hap', h⟩
  have hab : a ≠ b := by
    intro h
    rw [h] at hnav
    exact hnav hvb.symm
  exact not_wellCoveredIn_of_degree_two hsupp hu hv' haa'.symm hya.symm hyv hvb hav hby hab
    ha'y hwc

/-- Theorem 1, "only if" direction, for regions: induction on the number of vertices. -/
theorem isCluster_of_wellCoveredIn : ∀ (n : ℕ) (A : Finset V) (G : SimpleGraph V),
    A.card = n → (∀ x y, G.Adj x y → x ∈ A) → WellCoveredIn (G □ G) (A ×ˢ A) →
      IsCluster G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A G hA hsupp hwc
    refine isCluster_of_star hsupp hwc ?_
    intro x y z a b c hxy hyz hxz hnxz hab hac hbc hxa hyb hzc
    exact star_of_ih hsupp hwc
      (fun A' G' hlt hsupp' hwc' => ih A'.card (by omega) A' G' rfl hsupp' hwc')
      hxy hyz hxz hnxz hab hac hbc hxa hyb hzc

/-- In a graph whose adjacency is transitive on distinct vertices, distinct vertices of one
connected component are adjacent. -/
theorem IsCluster.adj_of_reachable {G : SimpleGraph V} (hG : IsCluster G) {x y : V}
    (h : G.Reachable x y) (hxy : x ≠ y) : G.Adj x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact absurd rfl hxy
  | @cons u v w hadj p ih =>
    by_cases hvw : v = w
    · rw [← hvw]
      exact hadj
    · exact hG u v w hadj (ih hvw) hxy

theorem isCluster_iff_adj_of_reachable {G : SimpleGraph V} :
    IsCluster G ↔ ∀ x y, G.Reachable x y → x ≠ y → G.Adj x y :=
  ⟨fun h _ _ hr hxy => h.adj_of_reachable hr hxy,
    fun h x _ z hxy hyz hxz => h x z (hxy.reachable.trans hyz.reachable) hxz⟩

/-- **Theorem 1, "only if" direction.** If the Cartesian square of a finite graph is
well-covered, adjacency in the graph is transitive on distinct vertices. -/
theorem isCluster_of_isWellCovered_square [Fintype V] (G : SimpleGraph V)
    (h : IsWellCovered (G □ G)) : IsCluster G := by
  have h' : WellCoveredIn (G □ G) ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)) := by
    rw [Finset.univ_product_univ]
    exact wellCoveredIn_univ_iff.mpr h
  exact isCluster_of_wellCoveredIn _ Finset.univ G rfl (fun x _ _ => Finset.mem_univ x) h'

/-- **Theorem 1, "only if" direction.** If the Cartesian square of a finite graph is
well-covered, every connected component of the graph is complete. -/
theorem adj_of_reachable_of_isWellCovered_square [Fintype V] (G : SimpleGraph V)
    (h : IsWellCovered (G □ G)) {x y : V} (hr : G.Reachable x y) (hxy : x ≠ y) : G.Adj x y :=
  (isCluster_of_isWellCovered_square G h).adj_of_reachable hr hxy

/-- Every maximal independent set of the square of a complete graph has one vertex in each
row. -/
theorem card_of_maxIndepIn_top_square [Fintype V] {s : Finset (V × V)}
    (hs : MaxIndepIn ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph V)) Finset.univ s) :
    s.card = Fintype.card V := by
  classical
  obtain ⟨-, hind, hmax⟩ := hs
  have inj1 : Set.InjOn Prod.fst (s : Set (V × V)) := by
    intro x hx y hy hxy
    by_contra hne
    have h2 : x.2 ≠ y.2 := fun h => hne (Prod.ext hxy h)
    exact hind x hx y hy
      (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨(SimpleGraph.top_adj _ _).mpr h2, hxy⟩))
  have inj2 : Set.InjOn Prod.snd (s : Set (V × V)) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 : x.1 ≠ y.1 := fun h => hne (Prod.ext h hxy)
    exact hind x hx y hy
      (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨(SimpleGraph.top_adj _ _).mpr h1, hxy⟩))
  have c1 : (s.image Prod.fst).card = s.card := Finset.card_image_of_injOn inj1
  have c2 : (s.image Prod.snd).card = s.card := Finset.card_image_of_injOn inj2
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, a ∉ s.image Prod.fst := by
    by_contra hall
    have hu : s.image Prod.fst = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun a => by
        by_contra ha
        exact hall ⟨a, ha⟩
    rw [hu, Finset.card_univ] at c1
    exact hne c1.symm
  obtain ⟨b, hb⟩ : ∃ b, b ∉ s.image Prod.snd := by
    by_contra hall
    have hu : s.image Prod.snd = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun b => by
        by_contra hb
        exact hall ⟨b, hb⟩
    rw [hu, Finset.card_univ] at c2
    exact hne c2.symm
  have hab : (a, b) ∉ s := fun h => ha (Finset.mem_image.mpr ⟨(a, b), h, rfl⟩)
  obtain ⟨y, hy, hadj⟩ := hmax (a, b) (Finset.mem_univ _) hab
  rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, e⟩ | ⟨_, e⟩
  · exact hb (Finset.mem_image.mpr ⟨y, hy, e.symm⟩)
  · exact ha (Finset.mem_image.mpr ⟨y, hy, e.symm⟩)

/-- **Theorem 1, "if" direction, for a complete graph.** -/
theorem isWellCovered_top_square [Fintype V] :
    IsWellCovered ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph V)) := by
  intro s t hs ht
  rw [card_of_maxIndepIn_top_square (maxIndepIn_univ_iff.mpr hs),
    card_of_maxIndepIn_top_square (maxIndepIn_univ_iff.mpr ht)]

/-- If the square of a finite connected graph is well-covered, the graph is complete. -/
theorem eq_top_of_isWellCovered_square [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (h : IsWellCovered (G □ G)) : G = ⊤ := by
  have hcl := isCluster_of_isWellCovered_square G h
  ext x y
  rw [SimpleGraph.top_adj]
  exact ⟨fun hadj => G.ne_of_adj hadj,
    fun hne => hcl.adj_of_reachable (hconn.preconnected x y) hne⟩

/-- **Corollary 2.** The Cartesian square of a finite connected graph is well-covered if and
only if the graph is complete. -/
theorem isWellCovered_square_iff_eq_top [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    IsWellCovered (G □ G) ↔ G = ⊤ := by
  constructor
  · exact eq_top_of_isWellCovered_square hconn
  · intro h
    rw [h]
    exact isWellCovered_top_square

end Squares

section Clusters

variable {V : Type*} [Fintype V]

open Classical in
/-- The vertices that are equal or adjacent to `x`. When adjacency is transitive on distinct
vertices, this is the connected component of `x`. -/
noncomputable def clusterOf (G : SimpleGraph V) (x : V) : Finset V :=
  Finset.univ.filter fun y => y = x ∨ G.Adj x y

theorem mem_clusterOf {G : SimpleGraph V} {x y : V} :
    y ∈ clusterOf G x ↔ y = x ∨ G.Adj x y := by
  classical
  unfold clusterOf
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem self_mem_clusterOf {G : SimpleGraph V} {x : V} : x ∈ clusterOf G x :=
  mem_clusterOf.mpr (Or.inl rfl)

theorem clusterOf_eq_of_mem {G : SimpleGraph V} (hG : IsCluster G) {x y : V}
    (h : y ∈ clusterOf G x) : clusterOf G y = clusterOf G x := by
  rcases mem_clusterOf.mp h with h | h
  · rw [h]
  · ext z
    rw [mem_clusterOf, mem_clusterOf]
    constructor
    · rintro (hz | hz)
      · right
        rw [hz]
        exact h
      · by_cases hzx : z = x
        · exact Or.inl hzx
        · exact Or.inr (hG x y z h hz (Ne.symm hzx))
    · rintro (hz | hz)
      · right
        rw [hz]
        exact h.symm
      · by_cases hzy : z = y
        · exact Or.inl hzy
        · exact Or.inr (hG y x z h.symm hz (Ne.symm hzy))

/-- When every component of `G` is complete, a maximal independent set of `G □ G` meets the
block of the components of `x` and `y` in as many pairs as the smaller component has
vertices. The set `T` is the part of `s` in that block. -/
theorem card_block_of_maxIndepIn {G : SimpleGraph V} (hG : IsCluster G) {s T : Finset (V × V)}
    (hs : MaxIndepIn (G □ G) Finset.univ s) (x y : V)
    (hT : ∀ p, p ∈ T ↔
      p ∈ s ∧ clusterOf G p.1 = clusterOf G x ∧ clusterOf G p.2 = clusterOf G y) :
    T.card = min (clusterOf G x).card (clusterOf G y).card := by
  classical
  obtain ⟨-, hind, hmax⟩ := hs
  have inj1 : Set.InjOn Prod.fst (T : Set (V × V)) := by
    intro p hp q hq hpq
    obtain ⟨hps, -, hp2⟩ := (hT p).mp hp
    obtain ⟨hqs, -, hq2⟩ := (hT q).mp hq
    by_contra hne
    have h2 : p.2 ≠ q.2 := fun h => hne (Prod.ext hpq h)
    have hmem : q.2 ∈ clusterOf G p.2 := by
      rw [hp2, ← hq2]
      exact self_mem_clusterOf
    rcases mem_clusterOf.mp hmem with h | h
    · exact h2 h.symm
    · exact hind p hps q hqs (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨h, hpq⟩))
  have inj2 : Set.InjOn Prod.snd (T : Set (V × V)) := by
    intro p hp q hq hpq
    obtain ⟨hps, hp1, -⟩ := (hT p).mp hp
    obtain ⟨hqs, hq1, -⟩ := (hT q).mp hq
    by_contra hne
    have h1 : p.1 ≠ q.1 := fun h => hne (Prod.ext h hpq)
    have hmem : q.1 ∈ clusterOf G p.1 := by
      rw [hp1, ← hq1]
      exact self_mem_clusterOf
    rcases mem_clusterOf.mp hmem with h | h
    · exact h1 h.symm
    · exact hind p hps q hqs (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨h, hpq⟩))
  have c1 : (T.image Prod.fst).card = T.card := Finset.card_image_of_injOn inj1
  have c2 : (T.image Prod.snd).card = T.card := Finset.card_image_of_injOn inj2
  have sub1 : T.image Prod.fst ⊆ clusterOf G x := by
    intro a ha
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha
    rw [← hpa, ← ((hT p).mp hp).2.1]
    exact self_mem_clusterOf
  have sub2 : T.image Prod.snd ⊆ clusterOf G y := by
    intro b hb
    obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hb
    rw [← hpb, ← ((hT p).mp hp).2.2]
    exact self_mem_clusterOf
  have le1 := Finset.card_le_card sub1
  have le2 := Finset.card_le_card sub2
  have ge : (clusterOf G x).card ≤ T.card ∨ (clusterOf G y).card ≤ T.card := by
    by_contra hlt
    obtain ⟨h1, h2⟩ := not_or.mp hlt
    obtain ⟨a, haK, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := T.image Prod.fst) (t := clusterOf G x) (by omega)
    obtain ⟨b, hbL, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := T.image Prod.snd) (t := clusterOf G y) (by omega)
    have hKa := clusterOf_eq_of_mem hG haK
    have hLb := clusterOf_eq_of_mem hG hbL
    have habs : (a, b) ∉ s := fun h =>
      ha (Finset.mem_image.mpr ⟨(a, b), (hT (a, b)).mpr ⟨h, hKa, hLb⟩, rfl⟩)
    obtain ⟨q, hqs, hadj⟩ := hmax (a, b) (Finset.mem_univ _) habs
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨g, e⟩ | ⟨g, e⟩
    · have g' : G.Adj a q.1 := g
      have e' : b = q.2 := e
      have hq1 : clusterOf G q.1 = clusterOf G x :=
        (clusterOf_eq_of_mem hG (mem_clusterOf.mpr (Or.inr g'))).trans hKa
      have hq2 : clusterOf G q.2 = clusterOf G y := by
        rw [← e']
        exact hLb
      exact hb (Finset.mem_image.mpr ⟨q, (hT q).mpr ⟨hqs, hq1, hq2⟩, e'.symm⟩)
    · have g' : G.Adj b q.2 := g
      have e' : a = q.1 := e
      have hq2 : clusterOf G q.2 = clusterOf G y :=
        (clusterOf_eq_of_mem hG (mem_clusterOf.mpr (Or.inr g'))).trans hLb
      have hq1 : clusterOf G q.1 = clusterOf G x := by
        rw [← e']
        exact hKa
      exact ha (Finset.mem_image.mpr ⟨q, (hT q).mpr ⟨hqs, hq1, hq2⟩, e'.symm⟩)
  omega

/-- **Theorem 1, "if" direction.** If every component of a finite graph is complete, its
Cartesian square is well-covered. -/
theorem isWellCovered_square_of_isCluster {G : SimpleGraph V} (hG : IsCluster G) :
    IsWellCovered (G □ G) := by
  classical
  have key : ∀ s : Finset (V × V), MaxIndepIn (G □ G) Finset.univ s →
      s.card = ∑ b ∈ (Finset.univ : Finset (V × V)).image
        (fun p => (clusterOf G p.1, clusterOf G p.2)), min b.1.card b.2.card := by
    intro s hs
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : V × V => (clusterOf G p.1, clusterOf G p.2))
      (t := (Finset.univ : Finset (V × V)).image (fun p => (clusterOf G p.1, clusterOf G p.2)))
      (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p))]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨q, -, hqb⟩ := Finset.mem_image.mp hb
    rw [← hqb]
    exact card_block_of_maxIndepIn hG hs q.1 q.2 fun p => by
      simp only [Finset.mem_filter, Prod.mk.injEq]
  intro s t hs ht
  rw [key s (maxIndepIn_univ_iff.mpr hs), key t (maxIndepIn_univ_iff.mpr ht)]

/-- **Theorem 1.** The Cartesian square of a finite graph is well-covered if and only if
adjacency in the graph is transitive on distinct vertices. -/
theorem isWellCovered_square_iff_isCluster (G : SimpleGraph V) :
    IsWellCovered (G □ G) ↔ IsCluster G :=
  ⟨isCluster_of_isWellCovered_square G, isWellCovered_square_of_isCluster⟩

/-- **Theorem 1.** The Cartesian square of a finite graph is well-covered if and only if every
connected component of the graph is complete: two distinct vertices joined by a walk are
adjacent. -/
theorem isWellCovered_square_iff (G : SimpleGraph V) :
    IsWellCovered (G □ G) ↔ ∀ x y, G.Reachable x y → x ≠ y → G.Adj x y :=
  (isWellCovered_square_iff_isCluster G).trans isCluster_iff_adj_of_reachable

end Clusters

section Powers

variable {W : Type*}

/-- The `d`-th power of a graph: two vertices are adjacent when their distance is at least one
and at most `d`. Mathlib's `SimpleGraph.dist` is zero for vertices in different components, so
such vertices are not adjacent in any power. -/
def distancePower (H : SimpleGraph W) (d : ℕ) : SimpleGraph W where
  Adj x y := 0 < H.dist x y ∧ H.dist x y ≤ d
  symm := ⟨fun x y h =>
    ⟨by rw [SimpleGraph.dist_comm]; exact h.1, by rw [SimpleGraph.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => by
    have h0 := h.1
    rw [SimpleGraph.dist_self] at h0
    exact lt_irrefl 0 h0⟩

theorem distancePower_adj {H : SimpleGraph W} {d : ℕ} {x y : W} :
    (distancePower H d).Adj x y ↔ 0 < H.dist x y ∧ H.dist x y ≤ d :=
  Iff.rfl

theorem distancePower_one (H : SimpleGraph W) : distancePower H 1 = H := by
  ext x y
  rw [distancePower_adj]
  constructor
  · rintro ⟨h0, h1⟩
    exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  · intro h
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]
    exact ⟨Nat.one_pos, le_refl 1⟩

/-- The well-covered powers property: the `d`-th power is well-covered for every `d ≥ 1`. -/
def HasWellCoveredPowers (H : SimpleGraph W) : Prop :=
  ∀ d, 1 ≤ d → IsWellCovered (distancePower H d)

/-- A complete graph is well-covered. -/
theorem isWellCovered_top [Fintype W] : IsWellCovered (⊤ : SimpleGraph W) := by
  have key : ∀ s : Finset W, MaxIndepIn (⊤ : SimpleGraph W) Finset.univ s →
      s.card ≤ 1 ∧ (s.card = 0 → ∀ t : Finset W, t.card = 0) := by
    rintro s ⟨-, hind, hmax⟩
    constructor
    · rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      exact hind a ha b hb ((SimpleGraph.top_adj a b).mpr hab)
    · intro hs t
      rw [Finset.card_eq_zero] at hs ⊢
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a _
      have has : a ∉ s := by
        rw [hs]
        exact Finset.notMem_empty a
      obtain ⟨b, hb, -⟩ := hmax a (Finset.mem_univ a) has
      rw [hs] at hb
      exact Finset.notMem_empty b hb
  intro s t hs ht
  obtain ⟨hs1, hs0⟩ := key s (maxIndepIn_univ_iff.mpr hs)
  obtain ⟨ht1, ht0⟩ := key t (maxIndepIn_univ_iff.mpr ht)
  by_cases h : s.card = 0
  · rw [h, hs0 h t]
  · by_cases h' : t.card = 0
    · exact absurd (ht0 h' s) h
    · omega

end Powers

section PowersOfSquares

variable {V : Type*}

/-- The square of a complete graph has the well-covered powers property: its first power is
the square itself, and its higher powers are complete. -/
theorem hasWellCoveredPowers_top_square [Fintype V] :
    HasWellCoveredPowers ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph V)) := by
  intro d hd
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · have hd1 : d = 1 := by omega
    rw [hd1, distancePower_one]
    exact isWellCovered_top_square
  · have htop : distancePower ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph V)) d = ⊤ := by
      ext x y
      rw [distancePower_adj, SimpleGraph.top_adj]
      constructor
      · rintro ⟨h0, -⟩ hxy
        rw [hxy, SimpleGraph.dist_self] at h0
        exact lt_irrefl 0 h0
      · intro hxy
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        by_cases h1 : x1 = y1
        · have h2 : x2 ≠ y2 := by
            intro h2
            apply hxy
            rw [h1, h2]
          have hadj : ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph V)).Adj (x1, x2) (y1, y2) :=
            box_adj.mpr (Or.inr ⟨(SimpleGraph.top_adj _ _).mpr h2, h1⟩)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
          exact ⟨Nat.one_pos, by omega⟩
        · have hmid : ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph V)).Adj (x1, x2) (y1, x2) :=
            box_adj.mpr (Or.inl ⟨(SimpleGraph.top_adj _ _).mpr h1, rfl⟩)
          by_cases h2 : x2 = y2
          · rw [← h2, SimpleGraph.dist_eq_one_iff_adj.mpr hmid]
            exact ⟨Nat.one_pos, by omega⟩
          · have hend : ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph V)).Adj (y1, x2) (y1, y2) :=
              box_adj.mpr (Or.inr ⟨(SimpleGraph.top_adj _ _).mpr h2, rfl⟩)
            have hle := SimpleGraph.dist_le
              (SimpleGraph.Walk.cons hmid (SimpleGraph.Walk.cons hend SimpleGraph.Walk.nil))
            have hpos := (SimpleGraph.Walk.cons hmid
              (SimpleGraph.Walk.cons hend SimpleGraph.Walk.nil)).reachable.pos_dist_of_ne hxy
            rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
              SimpleGraph.Walk.length_nil] at hle
            exact ⟨hpos, by omega⟩
    rw [htop]
    exact isWellCovered_top

/-- **Question 1.2 of Ma, Vu, and Zhang.** If `G` is a finite connected graph and every power of
`G □ G` is well-covered, then `G` is complete. -/
theorem eq_top_of_hasWellCoveredPowers_square [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (h : HasWellCoveredPowers (G □ G)) : G = ⊤ := by
  have h1 := h 1 (le_refl 1)
  rw [distancePower_one] at h1
  exact eq_top_of_isWellCovered_square hconn h1

/-- **Corollary 3.** For a finite connected graph `G`, the square `G □ G` has the well-covered
powers property if and only if `G` is complete. -/
theorem hasWellCoveredPowers_square_iff_eq_top [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : HasWellCoveredPowers (G □ G) ↔ G = ⊤ := by
  constructor
  · exact eq_top_of_hasWellCoveredPowers_square hconn
  · intro h
    rw [h]
    exact hasWellCoveredPowers_top_square

end PowersOfSquares

end TruthMines.WellCoveredCartesianSquares
