import TruthMines.Frontier
import TruthMines.MooreGraphDegree57.NonabelianAutomorphisms

/-!
# Frontier Registrations for the Degree-57 Moore Graph Problem

Registers the settled exclusion of all abelian automorphism subgroups of maximal odd candidate
order `135` (`C_{135}`, `C_{45} × C_3`, `C_{15} × C_3 × C_3`), the modular rank-sandwich Brauer
displacement laws (`p ∈ {2, 7, 11, 13, 19}`), the odd-order automorphism theorem
(`Odd (Nat.card (G ≃g G))`), the non-abelian odd-order automorphism exclusions across orders
`21, 39, 49, 57, 75, 147, 171, 275, 375`, and the Hoffman–Singleton spectral/geodetic bounds,
alongside the open degree-57 Moore graph existence question, the remaining non-abelian order-`135`
exclusion question, and the asymmetry conjecture.
-/

set_option autoImplicit false

namespace TruthMines.MooreGraphDegree57

/-- **Exclusion of All Abelian Automorphism Subgroups of Order 135 (`C_{135}`, `C_{45} × C_3`,
`C_{15} × C_3 × C_3`)**:
for every diameter-2 Moore graph `G` of degree `57`, no finite commutative group `A` of
cardinality `135` embeds into `G ≃g G`, and no automorphism of `G` has order `135`. This
eliminates three of the five open candidate groups of maximal odd order `135` in the
Mačaj–Širáň (2010) / Ishida (2026) classification. -/
@[open_question, search_keys "Moore graph of degree 57" "automorphism group order 135"
  "10.1016/j.laa.2009.07.018" "2606.29183" "Hoffman-Singleton"]
def MooreGraphDegree57NoAbelianOrder135 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMooreGraph G 57 →
    (∀ (A : Type) [CommGroup A] [Fintype A] [DecidableEq A],
      Fintype.card A = 135 → ∀ (φ : A →* (G ≃g G)), ¬ Function.Injective φ) ∧
    (∀ g : G ≃g G, orderOf g ≠ 135)

theorem mooreGraphDegree57NoAbelianOrder135_proved :
    MooreGraphDegree57NoAbelianOrder135 :=
  fun _ _ _ _ _ hG =>
    ⟨fun _ _ _ _ hA φ hφ => hG.no_commGroup_card_135_injective hA φ hφ,
     fun g => hG.orderOf_aut_ne_135 g⟩

/-- **Brauer Modular Displacement Laws, Odd Automorphism Group Order, and Non-Abelian Odd-Order
Subgroup Exclusions (`IsMooreGraph G 57`)**:
on any diameter-2 Moore graph `G` of degree `57`:
1. `Nat.card (G ≃g G)` is odd (`orderOf g ≠ 2`);
2. prime-order automorphisms satisfy the unconditional Brauer displacement laws for orders `7`
   (`a_1 = 7 a_0 + 35`, `a_0 ∈ {2, 9, 16, 23, 30, 37}`), `11` (`a_0 = 5`, `a_1 = 55`),
   `13` (`a_0 = 0`, `a_1 = 65`), and `19` (`a_0 = 1`, `a_1 = 57`), and order `55` satisfies
   `a_0 ∈ {0, 5}`;
3. element orders `21, 39, 49, 57, 75, 147, 171, 275, 375` cannot occur in `G ≃g G` (ruling out
   every group containing an element of any of these orders, including `SmallGroup(147, 3) ≅
   C_7 × (C_7 ⋊ C_3)` via order `21` and non-faithful `SmallGroup(171, 1) ≅ C_{19} ⋊ C_9` via
   order `57`);
4. subgroups of order `171` with exponent dividing `57` (`SmallGroup(171, 4) ≅ C_3 × (C_{19} ⋊ C_3)`,
   `SmallGroup(171, 5) ≅ C_{57} × C_3`), subgroups with an element of order `49`
   (`SmallGroup(147, 1) ≅ C_{49} ⋊ C_3`, `SmallGroup(147, 2) ≅ C_{147}`,
   `SmallGroup(49, 1) ≅ C_{49}`), subgroups of order `75` or `375` with normal `C_3` (`n_3 = 1`,
   forcing `n_3 = 25` and excluding `SmallGroup(375, 4) ≅ C_3 × Heis_5`,
   `SmallGroup(375, 5) ≅ C_3 × (C_{25} ⋊ C_5)`, `C_{375}`, `C_{75} × C_5`, `C_{15} × C_5^2`,
   `C_{75}`, `C_{15} × C_5`), and abelian or order-`25`-containing subgroups of order `275`
   (`SmallGroup(275, 1) ≅ C_{11} ⋊ C_{25}`, `SmallGroup(275, 2) ≅ C_{275}`,
   `SmallGroup(275, 4) ≅ C_{55} × C_5`) cannot embed into `G ≃g G`. -/
@[open_question, search_keys "Moore graph of degree 57" "non-abelian automorphism exclusion"
  "Brauer modular character" "10.1016/0021-8693(71)90087-1" "2606.29183"]
def MooreGraphDegree57BrauerAndNonabelianExclusions : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMooreGraph G 57 →
    Odd (Nat.card (G ≃g G)) ∧
    (∀ g : G ≃g G, orderOf g = 7 →
      a1 G g = 7 * a0 g + 35 ∧ a0 g ∈ ({2, 9, 16, 23, 30, 37} : Finset ℕ)) ∧
    (∀ g : G ≃g G, orderOf g = 11 → a0 g = 5 ∧ a1 G g = 55) ∧
    (∀ g : G ≃g G, orderOf g = 13 → a0 g = 0 ∧ a1 G g = 65) ∧
    (∀ g : G ≃g G, orderOf g = 19 → a0 g = 1 ∧ a1 G g = 57) ∧
    (∀ g : G ≃g G, orderOf g = 55 → a0 g = 0 ∨ a0 g = 5) ∧
    (∀ g : G ≃g G,
      orderOf g ≠ 2 ∧ orderOf g ≠ 21 ∧ orderOf g ≠ 39 ∧ orderOf g ≠ 49 ∧
      orderOf g ≠ 57 ∧ orderOf g ≠ 75 ∧ orderOf g ≠ 147 ∧ orderOf g ≠ 171 ∧
      orderOf g ≠ 275 ∧ orderOf g ≠ 375) ∧
    (∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H = 171 → (∀ h : H, h ^ 57 = 1) →
      ∀ (φ : H →* (G ≃g G)), ¬ Function.Injective φ) ∧
    (∀ (H : Type) [Group H],
      ∀ (φ : H →* (G ≃g G)), Function.Injective φ → ∀ x : H, orderOf x ≠ 49) ∧
    (∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H = 75 → ∀ (φ : H →* (G ≃g G)), Function.Injective φ →
      Nat.card (Sylow 3 H) = 25) ∧
    (∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H = 375 → ∀ (φ : H →* (G ≃g G)), Function.Injective φ →
      Nat.card (Sylow 3 H) = 25) ∧
    (∀ (A : Type) [CommGroup A] [Fintype A],
      Fintype.card A = 275 → ∀ (φ : A →* (G ≃g G)), ¬ Function.Injective φ) ∧
    (∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H = 275 → (∃ y : H, orderOf y = 25) →
      ∀ (φ : H →* (G ≃g G)), ¬ Function.Injective φ)

theorem mooreGraphDegree57BrauerAndNonabelianExclusions_proved :
    MooreGraphDegree57BrauerAndNonabelianExclusions :=
  fun _ _ _ _ _ hG =>
    ⟨hG.odd_natCard_aut,
     fun _ hg7 => ⟨hG.order7_brauer_displacement hg7, hG.order7_a0_unconditional hg7⟩,
     fun _ hg11 => hG.order11_brauer_displacement hg11,
     fun _ hg13 => hG.order13_brauer_displacement hg13,
     fun _ hg19 => hG.order19_brauer_displacement hg19,
     fun _ hg55 => hG.order55_fixSet_card hg55,
     fun g =>
       ⟨hG.no_involution g, hG.orderOf_aut_ne_21 g, hG.orderOf_aut_ne_39 g,
        hG.orderOf_aut_ne_49 g, hG.orderOf_aut_ne_57 g, hG.orderOf_aut_ne_75 g,
        hG.orderOf_aut_ne_147 g, hG.orderOf_aut_ne_171 g, hG.orderOf_aut_ne_275 g,
        hG.orderOf_aut_ne_375 g⟩,
     fun _ _ _ hH hexp φ hφ => hG.no_group_card_171_exponent_57_injective hH hexp φ hφ,
     fun _ _ φ hφ _ hx => hG.no_order49_in_group_injective φ hφ hx,
     fun _ _ _ hH φ hφ => hG.card_75_sylow3_count_eq_25 hH φ hφ,
     fun _ _ _ hH φ hφ => hG.card_375_sylow3_count_eq_25 hH φ hφ,
     fun _ _ _ hA φ hφ => hG.no_commGroup_card_275_injective hA φ hφ,
     fun _ _ _ hH ⟨_, hy⟩ φ hφ => hG.no_group_card_275_with_order25_injective hH hy φ hφ⟩

/-- **Hoffman–Singleton Degree Classification, PSD Displacement Bound `a_1(g) ≤ 500`,
Cyclotomic Rational-Class Invariance, and Order-3 / Order-5 Fixed-Point Theorems**:
every diameter-2 Moore graph has degree `d ∈ {2, 3, 7, 57}`; on any putative degree-57 Moore
graph `G`, every automorphism `g` satisfies `a_1(g) ≤ 500`, preserves `(a_0, a_1)` under coprime
powers, fixes an induced `10`-vertex `3`-regular subgraph when `orderOf g = 3`, and satisfies
`a_0(g) ∈ {0, 5, 50}` when `orderOf g = 5`. -/
@[open_question, search_keys "Moore graph of degree 57" "Hoffman-Singleton theorem"
  "automorphism fixed points" "2606.29183" "10.1147/rd.45.0497"]
def MooreGraphDegree57SpectralAndGeodeticBounds : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    IsMooreGraph G d → d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMooreGraph G 57 →
    (∀ g : G ≃g G, a1 G g ≤ 500) ∧
    (∀ (g : G ≃g G) (m t : ℕ), 0 < m → g ^ m = 1 → Nat.Coprime t m →
      a0 (g ^ t) = a0 g ∧ a1 G (g ^ t) = a1 G g) ∧
    (∀ g : G ≃g G, orderOf g = 3 →
      a0 g = 10 ∧ ∀ u ∈ fixSet g, internalDeg G (fixSet g) u = 3) ∧
    (∀ g : G ≃g G, orderOf g = 5 → a0 g = 0 ∨ a0 g = 5 ∨ a0 g = 50))

theorem mooreGraphDegree57SpectralAndGeodeticBounds_proved :
    MooreGraphDegree57SpectralAndGeodeticBounds :=
  ⟨fun _ _ _ _ _ _ hG => hG.degree_mem,
   fun _ _ _ G _ hG =>
     ⟨fun g => hG.a1_le_500 g,
      fun g _ _ hm hgm htm => hG.a0_a1_pow_coprime g hm hgm htm,
      fun _ hg3 => hG.order3_fixSet_petersen hg3,
      fun g hg5 => by
        rcases hG.order5_fixSet_card hg5 with h0 | ⟨h5, _⟩ | h50
        · exact Or.inl h0
        · exact Or.inr (Or.inl h5)
        · exact Or.inr (Or.inr h50)⟩⟩

/-- **Existence of a Moore Graph of Degree 57** (Hoffman & Singleton, 1960):
does there exist a `57`-regular simple graph of diameter `2` and girth `5` on `3250` vertices? -/
@[open_question, search_keys "Moore graph of degree 57" "Hoffman-Singleton"
  "10.1147/rd.45.0497" "srg(3250, 57, 0, 1)" "missing Moore graph"]
def MooreGraphDegree57Existence : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    @IsMooreGraph (Fin 3250) _ G _ 57

/-- **Non-Abelian Order-135 Automorphism Exclusion Question**
(`SmallGroup(135, 3) ≅ C_5 × ((C_3 × C_3) ⋊ C_3) ≅ C_5 × Heis_3` and
`SmallGroup(135, 4) ≅ C_5 × (C_9 ⋊ C_3)`):
given the exclusion of all three abelian groups of order `135`, is every finite group `H`
of cardinality `135` excluded from embedding into the automorphism group of a degree-57
Moore graph? -/
@[open_question, search_keys "Moore graph of degree 57" "automorphism group order 135"
  "10.1016/j.laa.2009.07.018" "2606.29183" "Heisenberg group order 27"]
def MooreGraphDegree57NoGroupOrder135 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMooreGraph G 57 →
    ∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H = 135 → ∀ (φ : H →* (G ≃g G)), ¬ Function.Injective φ

/-- **Asymmetry Conjecture for a Degree-57 Moore Graph**:
does every putative degree-57 Moore graph have a trivial automorphism group? -/
@[open_question, search_keys "Moore graph of degree 57" "automorphism group"
  "asymmetric Moore graph" "10.1016/j.laa.2009.07.018" "2606.29183"]
def MooreGraphDegree57Asymmetric : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMooreGraph G 57 → Subsingleton (G ≃g G)

end TruthMines.MooreGraphDegree57
