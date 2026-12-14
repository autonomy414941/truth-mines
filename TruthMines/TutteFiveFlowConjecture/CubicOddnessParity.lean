import TruthMines.TutteFiveFlowConjecture.ZModFlowEquiv
import TruthMines.TutteFiveFlowConjecture.FiveFlowAugmentation
import TruthMines.TutteFiveFlowConjecture.OddnessTwoFiveFlow

/-!
# Even Parity of Cubic `2`-Factor Oddness and `5`-Flow Counterexample Lower Bounds

Proves evenness of `oddComponentCount`, `weakOddness`, and `oddness` on loopless cubic graphs,
and deduces `2 ≤ flowResistance G` and `4 ≤ oddness G` for any hypothetical counterexample to
Tutte's `5`-Flow Conjecture.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Part 2: Parity of Cubic `2`-Factor Oddness and `5`-Flow Counterexample Lower Bounds -/

private lemma three_mul_card_vert_eq_two_mul_card_edge
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) :
    3 * Fintype.card V = 2 * Fintype.card E := by
  have hsum_v : ∑ v : V, (incidentEdges G v).card = 3 * Fintype.card V := by
    simp_rw [card_incidentEdges_of_isLooplessCubic hcubic]
    simp [mul_comm]
  have hrew : ∀ v : V,
      (incidentEdges G v).card =
      ∑ e : E, (if G.dst e = v ∨ G.src e = v then 1 else 0) := by
    intro v
    rw [incidentEdges, Finset.card_filter]
  rw [← hsum_v, Finset.sum_congr rfl (fun v _ => hrew v), Finset.sum_comm]
  have hedge : ∀ e : E,
      (∑ v : V, (if G.dst e = v ∨ G.src e = v then 1 else 0)) = 2 := by
    intro e
    rw [← Finset.card_filter]
    have hpair :
        Finset.univ.filter (fun v : V => G.dst e = v ∨ G.src e = v) = {G.dst e, G.src e} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    rw [hpair, Finset.card_pair (hcubic.1 e).symm]
  rw [Finset.sum_congr rfl (fun e _ => hedge e)]
  simp [mul_comm]

/-- **Component Odd-Count Parity on Loopless Cubic Graphs**:
for every finite loopless cubic graph `G` and *every* spanning edge subset `F ⊆ E` (in particular,
every even factor and every `2`-factor), the number of odd-cardinality connected components
`oddComponentCount G F` is even. -/
theorem even_oddComponentCount_of_isLooplessCubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (F : Finset E) :
    Even (oddComponentCount G F) := by
  have h32 := three_mul_card_vert_eq_two_mul_card_edge hcubic
  have heven_V : Even (Fintype.card V) := ⟨Fintype.card E - Fintype.card V, by omega⟩
  have hpart_V : (factorComponents G F).biUnion (fun C => C) = (Finset.univ : Finset V) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨compOf G F v, Finset.mem_image_of_mem _ (Finset.mem_univ v), mem_compOf_self G F v⟩
  have hpw_disj :
      ∀ C₁ ∈ factorComponents G F, ∀ C₂ ∈ factorComponents G F, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [factorComponents, Finset.mem_image] at hC₁ hC₂
    rcases hC₁ with ⟨v₁, _, rfl⟩
    rcases hC₂ with ⟨v₂, _, rfl⟩
    exact disjoint_compOf_of_ne G F hne
  have hcard_V : Fintype.card V = ∑ C ∈ factorComponents G F, C.card := by
    change (Finset.univ : Finset V).card = _
    rw [← hpart_V, Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => hpw_disj C₁ h1 C₂ h2 hne)]
  let OddComps := (factorComponents G F).filter (fun C => Odd C.card)
  let EvenComps := (factorComponents G F).filter (fun C => ¬ Odd C.card)
  have hunion : OddComps ∪ EvenComps = factorComponents G F := by
    ext C
    simp only [OddComps, EvenComps, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint OddComps EvenComps := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← hunion, Finset.sum_union hdisj] at hcard_V
  have heven_part : (∑ C ∈ EvenComps, C.card) % 2 = 0 := by
    have hdiv : ∀ C ∈ EvenComps, C.card % 2 = 0 := by
      intro C hC
      have hno : ¬ Odd C.card := (Finset.mem_filter.mp hC).2
      rcases Nat.not_odd_iff_even.mp hno with ⟨k, hk⟩
      omega
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl hdiv, Finset.sum_const_zero, Nat.zero_mod]
  have hodd_part : (∑ C ∈ OddComps, C.card) % 2 = OddComps.card % 2 := by
    have hmod1 : ∀ C ∈ OddComps, C.card % 2 = 1 := by
      intro C hC
      rcases (Finset.mem_filter.mp hC).2 with ⟨k, hk⟩
      omega
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl hmod1, Finset.sum_const, smul_eq_mul, mul_one]
  have hV_mod : Fintype.card V % 2 = 0 := by
    rcases heven_V with ⟨k, hk⟩; omega
  have hmod0 : OddComps.card % 2 = 0 := by omega
  change Even OddComps.card
  exact Nat.even_iff.mpr hmod0

/-- Every `2`-factor of a finite loopless cubic graph has an even number of odd components. -/
theorem even_oddComponentCount_of_isLooplessCubic_of_isTwoFactor
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {F : Finset E} (_hF : IsTwoFactor G F) :
    Even (oddComponentCount G F) :=
  even_oddComponentCount_of_isLooplessCubic hcubic F

/-- Both `weakOddness G` and `oddness G` are even on every finite loopless cubic graph. -/
theorem even_weakOddness_of_isLooplessCubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) :
    Even (weakOddness G) := by
  classical
  have hex := exists_hasWeakOddnessLe G
  rcases Nat.find_spec hex with ⟨F, hF, hle⟩
  have hge : Nat.find hex ≤ oddComponentCount G F :=
    Nat.find_min' hex ⟨F, hF, le_rfl⟩
  have heq : weakOddness G = oddComponentCount G F := by
    change Nat.find hex = _
    omega
  rw [heq]
  exact even_oddComponentCount_of_isLooplessCubic hcubic F

/-- `oddness G` is even on every finite loopless cubic graph. -/
theorem even_oddness_of_isLooplessCubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) :
    Even (oddness G) := by
  classical
  by_cases hex : ∃ k : ℕ, HasOddnessLe G k
  · rcases Nat.find_spec hex with ⟨F, hF, hle⟩
    have hge : Nat.find hex ≤ oddComponentCount G F :=
      Nat.find_min' hex ⟨F, hF, le_rfl⟩
    have heq : oddness G = oddComponentCount G F := by
      simp only [oddness, hex, ↓reduceDIte]
      omega
    rw [heq]
    exact even_oddComponentCount_of_isLooplessCubic hcubic F
  · simp [oddness, hex]

/-- **Flow-Resistance Lower Bound on `5`-Flow Counterexamples**:
every finite bridgeless multigraph `G` without a nowhere-zero `5`-flow satisfies
`2 ≤ flowResistance G`. -/
theorem two_le_flowResistance_of_not_fiveFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hno5 : ¬ HasNowhereZeroIntFlow G 5) :
    2 ≤ flowResistance G := by
  by_contra hlt
  exact hno5 (hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_one hbr (by omega))

/-- **Six-Cut-Free Flow-Resistance Lower Bound on `5`-Flow Counterexamples**:
every finite bridgeless multigraph `G` without a nowhere-zero `5`-flow and without `6`-edge cuts
(e.g. any cyclically `7`-edge-connected cubic graph, or any graph with no `6`-edge cut) satisfies
`3 ≤ flowResistance G`. -/
theorem three_le_flowResistance_of_not_fiveFlow_of_no_sixCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    (hno6 : ∀ S : Finset V, (cutEdges G S).card ≠ 6)
    (hno5 : ¬ HasNowhereZeroIntFlow G 5) :
    3 ≤ flowResistance G := by
  by_contra hlt
  have hle2 : HasFlowResistanceLe G 2 := (flowResistance_le_iff G 2).mp (by omega)
  rcases hle2 with ⟨f, hf, hcard⟩
  exact hno5 (hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_le_two_of_no_sixCut
    hbr hf hcard (fun S _ => hno6 S))

/-- **Unconditional Weak-Oddness Lower Bound (`4 ≤ weakOddness G`) on Cubic `5`-Flow Counterexamples**:
every finite bridgeless loopless cubic multigraph `G` with `¬ HasNowhereZeroIntFlow G 5`
unconditionally satisfies `4 ≤ weakOddness G` (requiring no external `2`-factor hypothesis). -/
theorem four_le_weakOddness_of_not_fiveFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hno5 : ¬ HasNowhereZeroIntFlow G 5) :
    4 ≤ weakOddness G := by
  have hgt2 : ¬ weakOddness G ≤ 2 :=
    fun hle => hno5 (hasNowhereZeroIntFlow_five_of_isBridgeless_of_weakOddness_le_two hbr hcubic hle)
  rcases even_weakOddness_of_isLooplessCubic hcubic with ⟨k, hk⟩
  omega

/-- **Oddness Lower Bound (`4 ≤ oddness G`) on Cubic `5`-Flow Counterexamples**:
every finite bridgeless loopless cubic graph `G` admitting a `2`-factor (guaranteed on all
bridgeless cubic graphs by Petersen's theorem) and having no nowhere-zero `5`-flow satisfies
`4 ≤ oddness G`. -/
theorem four_le_oddness_of_not_fiveFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hex : ∃ F : Finset E, IsTwoFactor G F)
    (hno5 : ¬ HasNowhereZeroIntFlow G 5) :
    4 ≤ oddness G := by
  have hgt2 : ¬ oddness G ≤ 2 :=
    fun hle => hno5 (hasNowhereZeroIntFlow_five_of_isBridgeless_of_oddness_le_two hbr hcubic hex hle)
  rcases even_oddness_of_isLooplessCubic hcubic with ⟨k, hk⟩
  omega

end TruthMines.TutteFiveFlowConjecture
