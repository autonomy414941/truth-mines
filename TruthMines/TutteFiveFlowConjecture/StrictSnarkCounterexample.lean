import TruthMines.TutteFiveFlowConjecture.CubicOddnessParity
import TruthMines.TutteFiveFlowConjecture.CyclicFourCutReduction
import TruthMines.TutteFiveFlowConjecture.FiveCycleCubicSmoothing
import TruthMines.TutteFiveFlowConjecture.FourCycleCubicSmoothing
import TruthMines.TutteFiveFlowConjecture.ThreeEdgeCutReduction
import TruthMines.TutteFiveFlowConjecture.TriangleContraction
import TruthMines.TutteFiveFlowConjecture.TwoEdgeCutCubicSmoothing
import TruthMines.TutteFiveFlowConjecture.ZeroAndDipoleReduction

/-!
# Every Minimal Cubic Counterexample Is Cyclically `5`-Edge-Connected of Girth at Least `6`

Combines all eight cubic-preserving reductions and low-defect `5`-flow theorems:
- `0`-edge-cut induced decomposition & `3`-connected dipole simplicity (`ZeroAndDipoleReduction`),
- `2`-edge-cut chord-closing (`TwoEdgeCutCubicSmoothing`),
- `3`-edge-cut contraction equivalence via degree-`3` `(ZMod 5)` orbit equidistribution
  (`ThreeEdgeCutReduction`),
- cyclic `4`-edge-cut reduction via double-tripod completions and the universal `(ZMod 5)` degree-`4`
  partition-weight formula (`CyclicFourCutReduction`),
- triangle contraction (`TriangleContraction`),
- horizontal `4`-cycle smoothing (`FourCycleCubicSmoothing`),
- `5`-cycle tripod-and-chord suppression (`FiveCycleCubicSmoothing`),
- `r_f(G) ≤ 1` (`LowResistanceFiveFlow`) and `ω'(G) ≤ 2` (`OddnessTwoToggle`, `CubicOddnessParity`),

to prove **unconditionally** (`isStrictSnark_of_minimal_cubic_counterexample` and
`bridgeless_cubic_fiveFlow_iff_cyclicallyFiveConnected_girthSix_snark_fiveFlow`) that every
vertex-minimal bridgeless loopless cubic counterexample `G` to Tutte's `5`-Flow Conjecture is a
**cyclically `5`-edge-connected, girth-`≥ 6`**, quasi-`4`-edge-connected strict snark satisfying
`2 ≤ flowResistance G` and `4 ≤ weakOddness G ≤ oddness G`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- `G` is a **vertex-minimal bridgeless loopless cubic counterexample** to Tutte's `5`-Flow
Conjecture: `G` is bridgeless, loopless cubic, admits no nowhere-zero integer `5`-flow, and every
finite bridgeless loopless cubic multigraph on strictly fewer vertices admits a nowhere-zero
integer `5`-flow. -/
def IsMinimalCubicFiveFlowCounterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : Prop :=
  IsBridgeless G ∧
  IsLooplessCubic G ∧
  ¬ HasNowhereZeroIntFlow G 5 ∧
  ∀ ⦃W F : Type⦄ [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
    (H : OrientedGraph W F),
    Fintype.card W < Fintype.card V →
    IsBridgeless H → IsLooplessCubic H → HasNowhereZeroIntFlow H 5

private lemma cutEdges_compl_eq
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    cutEdges G (Finset.univ \ S) = cutEdges G S := by
  have hout : outCutEdges G (Finset.univ \ S) = inCutEdges G S := by
    ext e; simp [outCutEdges, inCutEdges]
  have hin : inCutEdges G (Finset.univ \ S) = outCutEdges G S := by
    ext e; simp [outCutEdges, inCutEdges]
  dsimp [cutEdges]
  rw [hout, hin, Finset.union_comm]

/-- Every vertex-minimal bridgeless loopless cubic counterexample to Tutte's `5`-Flow Conjecture is
connected and `3`-edge-connected. -/
theorem three_le_cutEdges_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (cutEdges G S).card := by
  rcases hmin with ⟨hbr, hcubic, hno5, hsmall⟩
  intro S hS hSc
  let Sc := Finset.univ \ S
  have hSc_compl : (Finset.univ \ Sc).Nonempty := by
    have heq : Finset.univ \ Sc = S := by
      ext v; simp [Sc]
    rwa [heq]
  by_contra hlt3
  have hcases : (cutEdges G S).card = 0 ∨ (cutEdges G S).card = 1 ∨ (cutEdges G S).card = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · -- `0`-edge cut
    have hemp : cutEdges G S = ∅ := Finset.card_eq_zero.mp h0
    have hemp_Sc : cutEdges G Sc = ∅ := (cutEdges_compl_eq G S).trans hemp
    have hf1 := hsmall (inducedSubgraph G S) (card_inducedVerts_lt hSc)
      (isBridgeless_inducedSubgraph_of_cutEdges_empty hbr hemp)
      (isLooplessCubic_inducedSubgraph_of_cutEdges_empty hcubic hemp)
    have hf2 := hsmall (inducedSubgraph G Sc) (card_inducedVerts_lt hSc_compl)
      (isBridgeless_inducedSubgraph_of_cutEdges_empty hbr hemp_Sc)
      (isLooplessCubic_inducedSubgraph_of_cutEdges_empty hcubic hemp_Sc)
    exact hno5 (hasNowhereZeroIntFlow_five_of_cutEdges_empty hemp hf1 hf2)
  · -- `1`-edge cut contradicts `IsBridgeless G`
    rcases Finset.card_eq_one.mp h1 with ⟨e₀, he₀⟩
    have hc₀ : CrossesCut G S e₀ :=
      (mem_cutEdges_iff G S e₀).mp (he₀ ▸ Finset.mem_singleton_self e₀)
    rcases hbr S e₀ hc₀ with ⟨e', hne, hc'⟩
    have hm' : e' ∈ ({e₀} : Finset E) := he₀ ▸ (mem_cutEdges_iff G S e').mpr hc'
    exact hne (Finset.mem_singleton.mp hm')
  · -- `2`-edge cut contradicts minimality via `closeTwoCut` + `twoEdgeCut_contractions`
    rcases Finset.card_eq_two.mp h2 with ⟨e₁, e₂, hne12, hcut⟩
    have hcut_Sc : cutEdges G Sc = {e₁, e₂} := (cutEdges_compl_eq G S).trans hcut
    have hf_close_S := hsmall _ (card_inducedVerts_lt hSc)
      (isBridgeless_closeTwoCut hbr hne12 hcut)
      (isLooplessCubic_closeTwoCut hbr hcubic hne12 hcut)
    have hf_close_Sc := hsmall _ (card_inducedVerts_lt hSc_compl)
      (isBridgeless_closeTwoCut hbr hne12 hcut_Sc)
      (isLooplessCubic_closeTwoCut hbr hcubic hne12 hcut_Sc)
    have hf_contr_S := hasNowhereZeroIntFlow_contractOutside_of_closeTwoCut hne12 hcut hf_close_S
    have hf_contr_Sc :=
      hasNowhereZeroIntFlow_contractOutside_of_closeTwoCut hne12 hcut_Sc hf_close_Sc
    exact hno5 (hasNowhereZeroIntFlow_five_of_twoEdgeCut_contractions G S h2
      hf_contr_S hf_contr_Sc)

/-- Every vertex-minimal bridgeless loopless cubic counterexample is simple (`HasGirthAtLeast G 3`). -/
theorem hasGirthAtLeast_three_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    HasGirthAtLeast G 3 :=
  hasGirthAtLeast_three_of_threeEdgeConnected_cubic_no_fiveFlow
    hmin.2.1 (three_le_cutEdges_of_minimal_cubic_counterexample hmin) hmin.2.2.1

/-- Every vertex-minimal bridgeless loopless cubic counterexample is **quasi-`4`-edge-connected**:
every cut of size `≤ 3` is trivial (`|S| ≤ 1` or `|V \ S| ≤ 1`). -/
theorem quasiFourEdgeConnected_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    ∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1 := by
  have hconn3 := three_le_cutEdges_of_minimal_cubic_counterexample hmin
  rcases hmin with ⟨hbr, hcubic, hno5, hsmall⟩
  intro S hle3
  by_contra hboth_ge2
  push Not at hboth_ge2
  rcases hboth_ge2 with ⟨hS_gt1, hSc_gt1⟩
  set Sc := Finset.univ \ S
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSc_ne : Sc.Nonempty := Finset.card_pos.mp (by omega)
  have hge3 := hconn3 S hS_ne hSc_ne
  have hcut3 : (cutEdges G S).card = 3 := by omega
  have hcut3_Sc : (cutEdges G Sc).card = 3 := by rw [cutEdges_compl_eq]; exact hcut3
  have hSc_compl_eq : Finset.univ \ Sc = S := by ext v; simp [Sc]
  have hlt_S : Fintype.card (ContractOutVerts S) < Fintype.card V :=
    card_contractOutVerts_lt (show 2 ≤ Sc.card by omega)
  have hlt_Sc : Fintype.card (ContractOutVerts Sc) < Fintype.card V :=
    card_contractOutVerts_lt (by rw [hSc_compl_eq]; omega)
  have hf_S := hsmall (contractOutside G S) hlt_S
    (isBridgeless_contractOutside hbr S)
    (isLooplessCubic_contractOutside_of_cutEdges_card_three hcubic hcut3)
  have hf_Sc := hsmall (contractOutside G Sc) hlt_Sc
    (isBridgeless_contractOutside hbr Sc)
    (isLooplessCubic_contractOutside_of_cutEdges_card_three hcubic hcut3_Sc)
  exact hno5 (hasNowhereZeroIntFlow_five_of_threeEdgeCut_contractions G S hcut3 hf_S hf_Sc)

/-- Every loopless graph whose induced subgraph `G[S]` contains a cycle satisfies `2 ≤ S.card`. -/
lemma two_le_card_of_containsCycleIn_of_loopless
    {V E : Type} [DecidableEq V] {G : OrientedGraph V E}
    (hloop : ∀ e : E, G.src e ≠ G.dst e) {S : Finset V} (hcyc : ContainsCycleIn G S) :
    2 ≤ S.card := by
  rcases hcyc with ⟨m, _, v, cEdge, _, hvS, _, hcycle⟩
  by_contra hlt2
  have hle1 : S.card ≤ 1 := by omega
  have hv_eq : v 0 = v (0 + 1) :=
    Finset.card_le_one.mp hle1 (v 0) (hvS 0) (v (0 + 1)) (hvS (0 + 1))
  rcases hcycle 0 with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact hloop (cEdge 0) (hs.trans (hv_eq.trans hd.symm))
  · exact hloop (cEdge 0) (hs.trans (hv_eq.symm.trans hd.symm))

/-- Every vertex-minimal bridgeless loopless cubic counterexample is cyclically `4`-edge-connected. -/
theorem isCyclicallyFourEdgeConnected_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    IsCyclicallyKEdgeConnected G 4 := by
  have hquasi := quasiFourEdgeConnected_of_minimal_cubic_counterexample hmin
  intro S hcycS hcycSc
  have h2S := two_le_card_of_containsCycleIn_of_loopless hmin.2.1.1 hcycS
  have h2Sc := two_le_card_of_containsCycleIn_of_loopless hmin.2.1.1 hcycSc
  by_contra hlt4
  rcases hquasi S (by omega) with hle1 | hle1 <;> omega

/-- Every vertex-minimal bridgeless loopless cubic counterexample is triangle-free
(`HasGirthAtLeast G 4`). -/
theorem hasGirthAtLeast_four_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    HasGirthAtLeast G 4 := by
  have hgirth3 := hasGirthAtLeast_three_of_minimal_cubic_counterexample hmin
  rcases hmin with ⟨hbr, hcubic, hno5, hsmall⟩
  intro m hm1 hm4 htrail
  by_cases hm_lt3 : m < 3
  · exact hgirth3 m hm1 hm_lt3 htrail
  · have hm_eq3 : m = 3 := by omega
    subst hm_eq3
    rcases htrail with ⟨_, v, cEdge, _, hcycle⟩
    have hv_adj_ne : ∀ j : ZMod 3, v j ≠ v (j + 1) := by
      intro j heq
      rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact hcubic.1 (cEdge j) (hs.trans (heq.trans hd.symm))
      · exact hcubic.1 (cEdge j) (hs.trans (heq.symm.trans hd.symm))
    have hz3_rel : ∀ x y : ZMod 3, x ≠ y → y = x + 1 ∨ x = y + 1 := by decide
    have hv_inj : Function.Injective v := by
      intro i j hij
      by_contra hne
      rcases hz3_rel i j hne with rfl | rfl
      · exact hv_adj_ne i hij
      · exact hv_adj_ne j hij.symm
    let C := Finset.univ.image v
    let T := Finset.univ \ C
    have hcompl_T : (Finset.univ \ T).card = 3 := by
      have heq : Finset.univ \ T = C := by ext x; simp [T]
      rw [heq, Finset.card_image_of_injective _ hv_inj, Finset.card_univ]
      exact ZMod.card 3
    have hlt : Fintype.card (ContractOutVerts T) < Fintype.card V :=
      card_contractOutVerts_lt (by omega)
    have hf_T := hsmall (contractOutside G T) hlt
      (isBridgeless_contractOutside hbr T)
      (isLooplessCubic_contractOutside_triangle hbr hcubic v hv_inj cEdge hcycle)
    exact hno5 (hasNowhereZeroIntFlow_five_of_triangle_contraction hbr hcubic v hv_inj cEdge
      hcycle hf_T)

/-- Every vertex-minimal bridgeless loopless cubic counterexample has girth at least `5`
(`HasGirthAtLeast G 5`). -/
theorem hasGirthAtLeast_five_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    HasGirthAtLeast G 5 := by
  have hgirth4 := hasGirthAtLeast_four_of_minimal_cubic_counterexample hmin
  have hquasi4 := quasiFourEdgeConnected_of_minimal_cubic_counterexample hmin
  rcases hmin with ⟨hbr, hcubic, hno5, hsmall⟩
  intro m hm1 hm5 htrail
  by_cases hm_lt4 : m < 4
  · exact hgirth4 m hm1 hm_lt4 htrail
  · have hm_eq4 : m = 4 := by omega
    subst hm_eq4
    rcases exists_smaller_bridgeless_cubic_of_fourCycle hbr hcubic hgirth4 hquasi4 htrail with
      ⟨W, F, _, _, _, _, H, hlt, hbrH, hcubH, hlift⟩
    exact hno5 (hlift (hsmall H hlt hbrH hcubH))

/-- Every vertex-minimal bridgeless loopless cubic counterexample has **girth at least `6`**
(`HasGirthAtLeast G 6`). -/
theorem hasGirthAtLeast_six_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    HasGirthAtLeast G 6 := by
  have hgirth5 := hasGirthAtLeast_five_of_minimal_cubic_counterexample hmin
  have hquasi4 := quasiFourEdgeConnected_of_minimal_cubic_counterexample hmin
  rcases hmin with ⟨hbr, hcubic, hno5, hsmall⟩
  intro m hm1 hm6 htrail
  by_cases hm_lt5 : m < 5
  · exact hgirth5 m hm1 hm_lt5 htrail
  · have hm_eq5 : m = 5 := by omega
    subst hm_eq5
    rcases exists_smaller_bridgeless_cubic_of_fiveCycle hbr hcubic hgirth5 hquasi4 htrail with
      ⟨W, F, _, _, _, _, H, hlt, hbrH, hcubH, hlift⟩
    exact hno5 (hlift (hsmall H hlt hbrH hcubH))

/-- Every vertex-minimal bridgeless loopless cubic counterexample is **cyclically `5`-edge-connected**
(`IsCyclicallyKEdgeConnected G 5`). -/
theorem isCyclicallyFiveEdgeConnected_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    IsCyclicallyKEdgeConnected G 5 := by
  have hcyc4 := isCyclicallyFourEdgeConnected_of_minimal_cubic_counterexample hmin
  have hgirth5 := hasGirthAtLeast_five_of_minimal_cubic_counterexample hmin
  have hquasi4 := quasiFourEdgeConnected_of_minimal_cubic_counterexample hmin
  rcases hmin with ⟨hbr, hcubic, hno5, hsmall⟩
  intro S hcycS hcycSc
  have hge4 := hcyc4 S hcycS hcycSc
  by_contra hlt5
  have hcut4 : (cutEdges G S).card = 4 := by omega
  exact hno5 (hasNowhereZeroIntFlow_five_of_cyclicFourCut_smaller_cubics
    hbr hcubic hgirth5 hquasi4 hsmall hcycS hcycSc hcut4)

/-- Any nowhere-zero integer `4`-flow is immediately a nowhere-zero integer `5`-flow. -/
lemma hasNowhereZeroIntFlow_five_of_four
    {V E : Type} [Fintype E] [DecidableEq V] {G : OrientedGraph V E}
    (h4 : HasNowhereZeroIntFlow G 4) :
    HasNowhereZeroIntFlow G 5 := by
  rcases h4 with ⟨f, hcirc, hnz_bnd⟩
  exact ⟨f, hcirc, fun e => ⟨(hnz_bnd e).1, (hnz_bnd e).2.trans (by norm_num)⟩⟩

/-- **Minimal Counterexample Is a Cyclically `5`-Edge-Connected, Girth-`≥ 6` Strict Snark**:
every vertex-minimal bridgeless loopless cubic counterexample `G` to Tutte's `5`-Flow Conjecture
unconditionally satisfies:
- `IsStrictSnark G` (`3`-edge-connected, cyclically `4`-edge-connected, girth `≥ 5`, class `2` cubic),
- `IsCyclicallyKEdgeConnected G 5` and `HasGirthAtLeast G 6`,
- quasi-`4`-edge-connectivity (`(cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (univ \ S).card ≤ 1`),
- `2 ≤ flowResistance G`,
- `Even (weakOddness G)`, `Even (oddness G)`, and `4 ≤ weakOddness G ≤ oddness G`. -/
theorem isStrictSnark_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    IsStrictSnark G ∧
    IsCyclicallyKEdgeConnected G 5 ∧
    HasGirthAtLeast G 6 ∧
    (∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1) ∧
    2 ≤ flowResistance G ∧
    Even (weakOddness G) ∧
    Even (oddness G) ∧
    4 ≤ weakOddness G ∧
    4 ≤ oddness G := by
  have hconn3 := three_le_cutEdges_of_minimal_cubic_counterexample hmin
  have hquasi4 := quasiFourEdgeConnected_of_minimal_cubic_counterexample hmin
  have hcyc4 := isCyclicallyFourEdgeConnected_of_minimal_cubic_counterexample hmin
  have hcyc5 := isCyclicallyFiveEdgeConnected_of_minimal_cubic_counterexample hmin
  have hgirth5 := hasGirthAtLeast_five_of_minimal_cubic_counterexample hmin
  have hgirth6 := hasGirthAtLeast_six_of_minimal_cubic_counterexample hmin
  rcases hmin with ⟨hbr, hcubic, hno5, _⟩
  have hno4 : ¬ HasNowhereZeroIntFlow G 4 := fun h4 => hno5 (hasNowhereZeroIntFlow_five_of_four h4)
  have hrf2 : 2 ≤ flowResistance G := two_le_flowResistance_of_not_fiveFlow hbr hno5
  have heven_wo : Even (weakOddness G) := even_weakOddness_of_isLooplessCubic hcubic
  have heven_o : Even (oddness G) := even_oddness_of_isLooplessCubic hcubic
  have hwo4 : 4 ≤ weakOddness G := four_le_weakOddness_of_not_fiveFlow hbr hcubic hno5
  have ho4 : 4 ≤ oddness G := four_le_oddness_of_not_fiveFlow hbr hcubic hno5
  exact ⟨⟨hcubic, hconn3, hcyc4, hgirth5, hno4⟩, hcyc5, hgirth6, hquasi4, hrf2,
    heven_wo, heven_o, hwo4, ho4⟩

/-- **Cyclically `5`-Edge-Connected, Girth-`≥ 6` Snark Equivalence of Tutte's `5`-Flow Conjecture**:
every finite bridgeless loopless cubic multigraph admits a nowhere-zero integer `5`-flow **if and
only if** every finite cyclically `5`-edge-connected, girth-`≥ 6`, quasi-`4`-edge-connected strict
snark `G` with `2 ≤ flowResistance G`, `4 ≤ weakOddness G`, and `4 ≤ oddness G` admits a
nowhere-zero integer `5`-flow. -/
theorem bridgeless_cubic_fiveFlow_iff_cyclicallyFiveConnected_girthSix_snark_fiveFlow :
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsBridgeless G → IsLooplessCubic G → HasNowhereZeroIntFlow G 5) ↔
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsStrictSnark G →
      IsCyclicallyKEdgeConnected G 5 →
      HasGirthAtLeast G 6 →
      (∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1) →
      2 ≤ flowResistance G →
      4 ≤ weakOddness G →
      4 ≤ oddness G →
      HasNowhereZeroIntFlow G 5) := by
  constructor
  · intro hall V E _ _ _ _ G hsnark _ _ _ _ _ _
    refine hall V E G ?_ hsnark.1
    intro S e₀ hc₀
    have he₀ : e₀ ∈ cutEdges G S := (mem_cutEdges_iff G S e₀).mpr hc₀
    have hS_ne : S.Nonempty := by
      rcases hc₀ with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact ⟨G.src e₀, hs⟩
      · exact ⟨G.dst e₀, hd⟩
    have hSc_ne : (Finset.univ \ S).Nonempty := by
      rcases hc₀ with ⟨_, hd⟩ | ⟨hs, _⟩
      · exact ⟨G.dst e₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩⟩
      · exact ⟨G.src e₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩⟩
    have hge3 := hsnark.2.1 S hS_ne hSc_ne
    have hgt1 : 1 < (cutEdges G S).card := by omega
    rcases Finset.exists_mem_ne hgt1 e₀ with ⟨e', he', hne⟩
    exact ⟨e', hne, (mem_cutEdges_iff G S e').mp he'⟩
  · intro hsnark_flow
    suffices hind : ∀ n : ℕ,
        ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
          (G : OrientedGraph V E),
          Fintype.card V = n → IsBridgeless G → IsLooplessCubic G → HasNowhereZeroIntFlow G 5 by
      intro V E _ _ _ _ G hbr hcubic
      exact hind (Fintype.card V) V E G rfl hbr hcubic
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ _ G hcard hbr hcubic
      by_contra hno5
      have hmin : IsMinimalCubicFiveFlowCounterexample G := by
        refine ⟨hbr, hcubic, hno5, ?_⟩
        intro W F _ _ _ _ H hlt hbrH hcubH
        exact ih (Fintype.card W) (hcard ▸ hlt) W F H rfl hbrH hcubH
      rcases isStrictSnark_of_minimal_cubic_counterexample hmin with
        ⟨hstrict, hcyc5, hgirth6, hquasi4, hrf2, _, _, hwo4, ho4⟩
      exact hno5 (hsnark_flow V E G hstrict hcyc5 hgirth6 hquasi4 hrf2 hwo4 ho4)

/-- **Strict-Snark Equivalence Corollary**:
every finite bridgeless loopless cubic multigraph admits a nowhere-zero integer `5`-flow if and
only if every finite quasi-`4`-edge-connected strict snark `G` with `2 ≤ flowResistance G`,
`4 ≤ weakOddness G`, and `4 ≤ oddness G` admits a nowhere-zero integer `5`-flow. -/
theorem bridgeless_cubic_fiveFlow_iff_strictSnark_fiveFlow :
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsBridgeless G → IsLooplessCubic G → HasNowhereZeroIntFlow G 5) ↔
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsStrictSnark G →
      (∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1) →
      2 ≤ flowResistance G →
      4 ≤ weakOddness G →
      4 ≤ oddness G →
      HasNowhereZeroIntFlow G 5) := by
  rw [bridgeless_cubic_fiveFlow_iff_cyclicallyFiveConnected_girthSix_snark_fiveFlow]
  constructor
  · intro h56
    rw [← bridgeless_cubic_fiveFlow_iff_cyclicallyFiveConnected_girthSix_snark_fiveFlow] at h56
    intro V E _ _ _ _ G hsnark _ _ _ _
    refine h56 V E G ?_ hsnark.1
    intro S e₀ hc₀
    have he₀ : e₀ ∈ cutEdges G S := (mem_cutEdges_iff G S e₀).mpr hc₀
    have hS_ne : S.Nonempty := by
      rcases hc₀ with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact ⟨G.src e₀, hs⟩
      · exact ⟨G.dst e₀, hd⟩
    have hSc_ne : (Finset.univ \ S).Nonempty := by
      rcases hc₀ with ⟨_, hd⟩ | ⟨hs, _⟩
      · exact ⟨G.dst e₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩⟩
      · exact ⟨G.src e₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩⟩
    have hge3 := hsnark.2.1 S hS_ne hSc_ne
    rcases Finset.exists_mem_ne (show 1 < (cutEdges G S).card by omega) e₀ with ⟨e', he', hne⟩
    exact ⟨e', hne, (mem_cutEdges_iff G S e').mp he'⟩
  · intro h45 V E _ _ _ _ G hstrict _ _ hquasi4 hrf2 hwo4 ho4
    exact h45 V E G hstrict hquasi4 hrf2 hwo4 ho4

end TruthMines.TutteFiveFlowConjecture
