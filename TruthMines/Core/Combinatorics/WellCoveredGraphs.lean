module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Minimal

/-!
# Shared Theory of Well-Covered Graphs, Isolatable Vertices, and Graph Distance Powers

Foundational graph-theoretic definitions and certificate lemmas shared across
`TruthMines.Results.WellCoveredCartesianSquares`, `TruthMines.Results.WellCoveredPrisms`, and
`TruthMines.Results.WellCoveredProductPowers`:

* **Induced-region and global well-coveredness** (`MaxIndepIn`, `WellCoveredIn`,
  `exists_maxIndepIn`, `maxIndepIn_univ_iff`, `IsWellCovered`, `wellCoveredIn_univ_iff`,
  `isWellCovered_top`): maximal independent sets on finite induced regions and equivalence on
  `Finset.univ` with Mathlib's `Maximal (fun u => H.IsIndepSet (u : Set W))`.
* **Two-leaf swap non-well-coveredness certificates** (`not_wellCoveredIn_of_swap`,
  `not_isWellCovered_of_leaves`): deleting one vertex `p` from a maximal independent set and
  inserting two nonadjacent neighbours `q₁ ≠ q₂` whose remaining neighbourhoods are dominated.
* **Isolatable vertices and isolating sets** (`IsIsolatable`, `Isolates`, `isIsolatable_iff`):
  vertices `x` admitting an independent set `J` with `V(G) \ N[J] = {x}`.
* **Graph distance powers and well-covered powers** (`distancePower`, `distancePower_adj`,
  `distancePower_one`, `HasWellCoveredPowers`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.WellCoveredGraphs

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

/-- Induced-region two-leaf swap certificate refuting `WellCoveredIn H U`. -/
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

/-- A complete graph is well-covered. -/
theorem isWellCovered_top {W : Type*} [Fintype W] : IsWellCovered (⊤ : SimpleGraph W) := by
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

section Isolatable

variable {V : Type*}

/-- `x` is an isolatable vertex of `G`: some independent set `J` has `V \ N[J] = {x}`. -/
def IsIsolatable (G : SimpleGraph V) (x : V) : Prop :=
  ∃ J : Set V, G.IsIndepSet J ∧ {v | v ∉ J ∧ ∀ u ∈ J, ¬G.Adj v u} = {x}

/-- `J` is an isolating set of `x`: `J` is independent, and the vertices in `J` or with a neighbour
in `J` are exactly the vertices other than `x`. -/
def Isolates (G : SimpleGraph V) (x : V) (J : Set V) : Prop :=
  (∀ a ∈ J, ∀ b ∈ J, ¬G.Adj a b) ∧ ∀ v, (v ∈ J ∨ ∃ u ∈ J, G.Adj v u) ↔ v ≠ x

theorem Isolates.not_mem {G : SimpleGraph V} {x : V} {J : Set V} (hJ : Isolates G x J) :
    x ∉ J :=
  fun h => (hJ.2 x).mp (Or.inl h) rfl

theorem Isolates.not_adj {G : SimpleGraph V} {x u : V} {J : Set V} (hJ : Isolates G x J)
    (hu : u ∈ J) : ¬G.Adj x u :=
  fun h => (hJ.2 x).mp (Or.inr ⟨u, hu, h⟩) rfl

theorem Isolates.ne {G : SimpleGraph V} {x u : V} {J : Set V} (hJ : Isolates G x J)
    (hu : u ∈ J) : u ≠ x := by
  intro h
  rw [h] at hu
  exact hJ.not_mem hu

theorem Isolates.dom {G : SimpleGraph V} {x v : V} {J : Set V} (hJ : Isolates G x J)
    (hv : v ≠ x) : v ∈ J ∨ ∃ u ∈ J, G.Adj v u :=
  (hJ.2 v).mpr hv

theorem isIsolatable_iff {G : SimpleGraph V} {x : V} :
    IsIsolatable G x ↔ ∃ J, Isolates G x J := by
  constructor
  · rintro ⟨J, hJ, hx⟩
    refine ⟨J, fun a ha b hb hab => hJ ha hb (G.ne_of_adj hab) hab, fun v => ?_⟩
    have hv : (v ∉ J ∧ ∀ u ∈ J, ¬G.Adj v u) ↔ v = x := by
      have := Set.ext_iff.mp hx v
      simpa using this
    constructor
    · rintro (h | ⟨u, hu, hvu⟩) hvx
      · exact (hv.mpr hvx).1 h
      · exact (hv.mpr hvx).2 u hu hvu
    · intro hvx
      by_contra hno
      exact hvx (hv.mp ⟨fun h => hno (Or.inl h), fun u hu hvu => hno (Or.inr ⟨u, hu, hvu⟩)⟩)
  · rintro ⟨J, hJ, hx⟩
    refine ⟨J, fun a ha b hb _ hab => hJ a ha b hb hab, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hvx
      rcases (hx v).mpr hvx with h | ⟨u, hu, hvu⟩
      · exact h1 h
      · exact h2 u hu hvu
    · rintro rfl
      exact ⟨fun h => (hx v).mp (Or.inl h) rfl,
        fun u hu hvu => (hx v).mp (Or.inr ⟨u, hu, hvu⟩) rfl⟩

/-- Global two-leaf swap certificate: if `S ∪ {p}` is independent, `q₁` and `q₂` are distinct
nonadjacent neighbours of `p`, and every other neighbour of `q₁` or `q₂` has a neighbour in `S`,
then `H` is not well-covered. -/
theorem not_isWellCovered_of_leaves {W : Type*} [Fintype W] {H : SimpleGraph W} (S : Set W)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ¬H.Adj a b) {p q₁ q₂ : W} (hpS : ∀ s ∈ S, ¬H.Adj p s)
    (hq : q₁ ≠ q₂) (hqq : ¬H.Adj q₁ q₂) (hpq₁ : H.Adj p q₁) (hpq₂ : H.Adj p q₂)
    (hcov₁ : ∀ n, H.Adj q₁ n → n = p ∨ ∃ b ∈ S, H.Adj n b)
    (hcov₂ : ∀ n, H.Adj q₂ n → n = p ∨ ∃ b ∈ S, H.Adj n b) : ¬IsWellCovered H := by
  classical
  intro hwc
  have hmem : ∀ a, a ∈ insert p (Finset.univ.filter (· ∈ S)) ↔ a = p ∨ a ∈ S := by
    intro a
    simp
  refine not_wellCoveredIn_of_swap (U := Finset.univ)
    (B := insert p (Finset.univ.filter (· ∈ S))) (Finset.subset_univ _) ?_
    (Finset.mem_insert_self _ _) (Finset.mem_univ _) (Finset.mem_univ _) hq hqq hpq₁ hpq₂ ?_ ?_
    (wellCoveredIn_univ_iff.mpr hwc)
  · intro a ha b hb hab
    rcases (hmem a).mp ha with ha | ha <;> rcases (hmem b).mp hb with hb | hb
    · rw [ha, hb] at hab
      exact H.irrefl hab
    · rw [ha] at hab
      exact hpS b hb hab
    · rw [hb] at hab
      exact hpS a ha hab.symm
    · exact hS a ha b hb hab
  · intro n _ hn
    rcases hcov₁ n hn with h | ⟨b, hb, hnb⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, (hmem b).mpr (Or.inr hb), hnb⟩
  · intro n _ hn
    rcases hcov₂ n hn with h | ⟨b, hb, hnb⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, (hmem b).mpr (Or.inr hb), hnb⟩

end Isolatable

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

end Powers

end TruthMines.Core.Combinatorics.WellCoveredGraphs
