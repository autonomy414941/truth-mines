import TruthMines.TutteFiveFlowConjecture.CubicCutParity
import TruthMines.TutteFiveFlowConjecture.DoubleTripodGraph
import TruthMines.TutteFiveFlowConjecture.FourEdgeCutGluing

/-!
# Cyclic `4`-Edge-Cut Reduction via Double-Tripod Completions and Degree-`4` Partition Gluing

Combines the double-tripod cubic completions (`DoubleTripodGraph.lean`), the universal `(ZMod 5)`
degree-`4` partition-weight gluing theorem (`FourEdgeCutGluing.lean`), and the `4`-cut cycle-side
cardinality theorem (`containsCycleIn_iff_three_le_card_of_cutEdges_eq_four` in
`CubicCutParity.lean`) to prove:

1. `hasNowhereZeroIntFlow_five_of_fourEdgeCut_doubleTripods`: for any `4`-edge cut
   `cutEdges G S = {e₀, e₁, e₂, e₃}` of any finite oriented multigraph `G`, if the three
   double-tripod completions on `S` and the three double-tripod completions on `univ \ S` each
   admit nowhere-zero integer `5`-flows, then `G` admits a nowhere-zero integer `5`-flow.
2. `hasNowhereZeroIntFlow_five_of_cyclicFourCut_smaller_cubics`: on any bridgeless, triangle-free,
   quasi-`4`-edge-connected loopless cubic graph `G`, if every strictly smaller bridgeless loopless
   cubic graph admits a nowhere-zero `5`-flow, then any cycle-separating `4`-edge cut of `G` lifts
   to a nowhere-zero `5`-flow on `G`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private def cutVec4 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e₀ e₁ e₂ e₃ : E}
    (hcut : cutEdges G S = {e₀, e₁, e₂, e₃}) : Fin 4 → ContractOutEdges G S
  | ⟨0, _⟩ => ⟨e₀, mem_S_or_of_mem_cutEdges (hcut ▸ by simp)⟩
  | ⟨1, _⟩ => ⟨e₁, mem_S_or_of_mem_cutEdges (hcut ▸ by simp)⟩
  | ⟨2, _⟩ => ⟨e₂, mem_S_or_of_mem_cutEdges (hcut ▸ by simp)⟩
  | ⟨3, _⟩ => ⟨e₃, mem_S_or_of_mem_cutEdges (hcut ▸ by simp)⟩

private lemma incidentEdges_contractOutside_none_of_cutEdges_quadruple
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e₀ e₁ e₂ e₃ : E}
    (hcut : cutEdges G S = {e₀, e₁, e₂, e₃}) :
    let ev := cutVec4 hcut
    incidentEdges (contractOutside G S) none = {ev 0, ev 1, ev 2, ev 3} := by
  dsimp only
  ext d
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, cutVec4]
  have hnone_iff :
      ((contractOutside G S).dst d = none ∨ (contractOutside G S).src d = none) ↔
        d.1 ∈ cutEdges G S := by
    rw [mem_cutEdges_iff]
    dsimp [contractOutside, CrossesCut]
    by_cases hs : G.src d.1 ∈ S <;> by_cases hd : G.dst d.1 ∈ S
    · simp [hs, hd]
    · simp [hs, hd]
    · simp [hs, hd]
    · exact False.elim (d.2.elim hs hd)
  rw [hnone_iff, hcut]
  simp

/-- **`4`-Edge-Cut Double-Tripod Gluing Theorem for Nowhere-Zero `5`-Flows**:
for any `4`-edge cut `cutEdges G S = {e₀, e₁, e₂, e₃}` of four distinct edges in `G`, if the three
double-tripod completions on `S` (`doubleTripod G S e₀ e₁`, `e₀ e₂`, `e₀ e₃`) and the three
double-tripod completions on `Finset.univ \ S` each admit nowhere-zero integer `5`-flows, then `G`
admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_fourEdgeCut_doubleTripods
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) {e₀ e₁ e₂ e₃ : E}
    (hne01 : e₀ ≠ e₁) (hne02 : e₀ ≠ e₂) (hne03 : e₀ ≠ e₃)
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (hne23 : e₂ ≠ e₃)
    (hcut : cutEdges G S = {e₀, e₁, e₂, e₃})
    (hS01 : HasNowhereZeroIntFlow (doubleTripod G S e₀ e₁) 5)
    (hS02 : HasNowhereZeroIntFlow (doubleTripod G S e₀ e₂) 5)
    (hS03 : HasNowhereZeroIntFlow (doubleTripod G S e₀ e₃) 5)
    (hT01 : HasNowhereZeroIntFlow (doubleTripod G (Finset.univ \ S) e₀ e₁) 5)
    (hT02 : HasNowhereZeroIntFlow (doubleTripod G (Finset.univ \ S) e₀ e₂) 5)
    (hT03 : HasNowhereZeroIntFlow (doubleTripod G (Finset.univ \ S) e₀ e₃) 5) :
    HasNowhereZeroIntFlow G 5 := by
  let Sc : Finset V := Finset.univ \ S
  set G₁ := contractOutside G S
  set G₂ := contractOutside G Sc
  rw [hasNowhereZeroIntFlow_iff_zmod G (by norm_num : 2 ≤ 5)]
  have hcut_Sc : cutEdges G Sc = {e₀, e₁, e₂, e₃} := by
    have hsym : cutEdges G Sc = cutEdges G S := by
      ext d; simp only [mem_cutEdges_iff, CrossesCut, Sc, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    exact hsym.trans hcut
  have hcut_S_02 : cutEdges G S = {e₀, e₂, e₁, e₃} := by
    rw [hcut]; ext d; simp; tauto
  have hcut_S_03 : cutEdges G S = {e₀, e₃, e₁, e₂} := by
    rw [hcut]; ext d; simp; tauto
  have hcut_Sc_02 : cutEdges G Sc = {e₀, e₂, e₁, e₃} := by
    rw [hcut_Sc]; ext d; simp; tauto
  have hcut_Sc_03 : cutEdges G Sc = {e₀, e₃, e₁, e₂} := by
    rw [hcut_Sc]; ext d; simp; tauto
  let ev₁ := cutVec4 hcut
  let ev₂ := cutVec4 hcut_Sc
  have hf4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hev₁_inj : Function.Injective ev₁ := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    rcases hf4 i with rfl | rfl | rfl | rfl <;>
    rcases hf4 j with rfl | rfl | rfl | rfl <;>
    dsimp [ev₁, cutVec4] at hval <;>
    first | rfl | exact False.elim (by tauto)
  have hev₂_inj : Function.Injective ev₂ := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    rcases hf4 i with rfl | rfl | rfl | rfl <;>
    rcases hf4 j with rfl | rfl | rfl | rfl <;>
    dsimp [ev₂, cutVec4] at hval <;>
    first | rfl | exact False.elim (by tauto)
  have hloop₁ : ∀ i : Fin 4, G₁.src (ev₁ i) ≠ G₁.dst (ev₁ i) := by
    intro i; rcases hf4 i with rfl | rfl | rfl | rfl <;>
      exact contractOutside_nonloop_of_mem_cutEdges (hcut ▸ by simp)
  have hloop₂ : ∀ i : Fin 4, G₂.src (ev₂ i) ≠ G₂.dst (ev₂ i) := by
    intro i; rcases hf4 i with rfl | rfl | rfl | rfl <;>
      exact contractOutside_nonloop_of_mem_cutEdges (hcut_Sc ▸ by simp)
  have hunp₁ : ∀ k : Fin 4, k ≠ 0 →
      ∃ φ : ContractOutEdges G S → ZMod 5, IsCirculation G₁ φ ∧
        (∀ d : ContractOutEdges G S, φ d ≠ 0) ∧
        outFromVertex G₁ none φ (ev₁ 0) + outFromVertex G₁ none φ (ev₁ k) ≠ 0 := by
    intro k hk0
    rcases hf4 k with rfl | rfl | rfl | rfl
    · exact False.elim (hk0 rfl)
    · exact exists_unpaired_zmod5_flow_of_doubleTripod
        hne01 hne02 hne03 hne12 hne13 hne23 hcut hS01
    · exact exists_unpaired_zmod5_flow_of_doubleTripod
        hne02 hne01 hne03 hne12.symm hne23 hne13 hcut_S_02 hS02
    · exact exists_unpaired_zmod5_flow_of_doubleTripod
        hne03 hne01 hne02 hne13.symm hne23.symm hne12 hcut_S_03 hS03
  have hunp₂ : ∀ k : Fin 4, k ≠ 0 →
      ∃ ψ : ContractOutEdges G Sc → ZMod 5, IsCirculation G₂ ψ ∧
        (∀ d : ContractOutEdges G Sc, ψ d ≠ 0) ∧
        outFromVertex G₂ none ψ (ev₂ 0) + outFromVertex G₂ none ψ (ev₂ k) ≠ 0 := by
    intro k hk0
    rcases hf4 k with rfl | rfl | rfl | rfl
    · exact False.elim (hk0 rfl)
    · exact exists_unpaired_zmod5_flow_of_doubleTripod
        hne01 hne02 hne03 hne12 hne13 hne23 hcut_Sc hT01
    · exact exists_unpaired_zmod5_flow_of_doubleTripod
        hne02 hne01 hne03 hne12.symm hne23 hne13 hcut_Sc_02 hT02
    · exact exists_unpaired_zmod5_flow_of_doubleTripod
        hne03 hne01 hne02 hne13.symm hne23.symm hne12 hcut_Sc_03 hT03
  rcases exists_common_degreeFour_ray_of_unpaired_flows
      G₁ none ev₁ hev₁_inj (incidentEdges_contractOutside_none_of_cutEdges_quadruple hcut) hloop₁
      G₂ none ev₂ hev₂_inj (incidentEdges_contractOutside_none_of_cutEdges_quadruple hcut_Sc) hloop₂
      hunp₁ hunp₂ with
    ⟨r, φ₁, φ₂, _hr_nz, hφ₁_circ, hφ₁_nz, hφ₂_circ, hφ₂_nz, hout₁, hout₂⟩
  -- Glue `φ₁` and `φ₂` directly across `{e₀, e₁, e₂, e₃}`!
  let sgn : E → ZMod 5 := fun d => if d ∈ outCutEdges G S then 1 else -1
  have hout₁_sgn : ∀ (d : E) (hd : d ∈ cutEdges G S),
      outFromVertex G₁ none φ₁ ⟨d, mem_S_or_of_mem_cutEdges hd⟩ =
        -(sgn d * φ₁ ⟨d, mem_S_or_of_mem_cutEdges hd⟩) := by
    intro d hd
    rcases Finset.mem_union.mp hd with hout | hin
    · have hs : G.src d ∈ S := (Finset.mem_filter.mp hout).2.1
      dsimp [outFromVertex, G₁, contractOutside, sgn]; simp [hout, hs]
    · have hout_not : d ∉ outCutEdges G S :=
        fun ho => Finset.disjoint_left.mp (disjoint_outCutEdges_inCutEdges G S) ho hin
      have hs : G.src d ∉ S := (Finset.mem_filter.mp hin).2.1
      dsimp [outFromVertex, G₁, contractOutside, sgn]; simp [hout_not, hs]
  have hout₂_sgn : ∀ (d : E) (hd : d ∈ cutEdges G S) (hdSc : d ∈ cutEdges G Sc),
      outFromVertex G₂ none φ₂ ⟨d, mem_S_or_of_mem_cutEdges hdSc⟩ =
        sgn d * φ₂ ⟨d, mem_S_or_of_mem_cutEdges hdSc⟩ := by
    intro d hd _
    rcases Finset.mem_union.mp hd with hout | hin
    · have hs_notSc : G.src d ∉ Sc := by
        have hs : G.src d ∈ S := (Finset.mem_filter.mp hout).2.1; simp [Sc, hs]
      dsimp [outFromVertex, G₂, contractOutside, sgn]; simp [hout, hs_notSc]
    · have hout_not : d ∉ outCutEdges G S :=
        fun ho => Finset.disjoint_left.mp (disjoint_outCutEdges_inCutEdges G S) ho hin
      have hs_Sc : G.src d ∈ Sc := by
        have hs : G.src d ∉ S := (Finset.mem_filter.mp hin).2.1; simp [Sc, hs]
      dsimp [outFromVertex, G₂, contractOutside, sgn]; simp [hout_not, hs_Sc]
  have hmatch : ∀ i : Fin 4, φ₂ (ev₂ i) = φ₁ (ev₁ i) := by
    intro i
    have hi1 := hout₁ i
    have hi2 := hout₂ i
    have hsq : ∀ d : E, sgn d * sgn d = 1 := fun d => by dsimp [sgn]; split_ifs <;> decide
    have hcancel : ∀ {d : E} {x y : ZMod 5}, sgn d * x = sgn d * y → x = y := by
      intro d x y h
      calc x = (sgn d * sgn d) * x := by rw [hsq d, one_mul]
        _ = sgn d * (sgn d * x) := by ring
        _ = sgn d * (sgn d * y) := by rw [h]
        _ = (sgn d * sgn d) * y := by ring
        _ = y := by rw [hsq d, one_mul]
    rcases hf4 i with rfl | rfl | rfl | rfl
    · have hs1 := hout₁_sgn e₀ (hcut ▸ by simp)
      have hs2 := hout₂_sgn e₀ (hcut ▸ by simp) (hcut_Sc ▸ by simp)
      change outFromVertex G₁ none φ₁ (ev₁ 0) = _ at hs1
      change outFromVertex G₂ none φ₂ (ev₂ 0) = _ at hs2
      rw [hs1] at hi1; rw [hs2] at hi2
      exact hcancel (hi2.trans (neg_inj.mp hi1).symm)
    · have hs1 := hout₁_sgn e₁ (hcut ▸ by simp)
      have hs2 := hout₂_sgn e₁ (hcut ▸ by simp) (hcut_Sc ▸ by simp)
      change outFromVertex G₁ none φ₁ (ev₁ 1) = _ at hs1
      change outFromVertex G₂ none φ₂ (ev₂ 1) = _ at hs2
      rw [hs1] at hi1; rw [hs2] at hi2
      exact hcancel (hi2.trans (neg_inj.mp hi1).symm)
    · have hs1 := hout₁_sgn e₂ (hcut ▸ by simp)
      have hs2 := hout₂_sgn e₂ (hcut ▸ by simp) (hcut_Sc ▸ by simp)
      change outFromVertex G₁ none φ₁ (ev₁ 2) = _ at hs1
      change outFromVertex G₂ none φ₂ (ev₂ 2) = _ at hs2
      rw [hs1] at hi1; rw [hs2] at hi2
      exact hcancel (hi2.trans (neg_inj.mp hi1).symm)
    · have hs1 := hout₁_sgn e₃ (hcut ▸ by simp)
      have hs2 := hout₂_sgn e₃ (hcut ▸ by simp) (hcut_Sc ▸ by simp)
      change outFromVertex G₁ none φ₁ (ev₁ 3) = _ at hs1
      change outFromVertex G₂ none φ₂ (ev₂ 3) = _ at hs2
      rw [hs1] at hi1; rw [hs2] at hi2
      exact hcancel (hi2.trans (neg_inj.mp hi1).symm)
  let Ψ₁ : E → ZMod 5 := fun d =>
    if h : G.src d ∈ S ∨ G.dst d ∈ S then φ₁ ⟨d, h⟩ else 0
  let Ψ₂ : E → ZMod 5 := fun d =>
    if h : G.src d ∈ Sc ∨ G.dst d ∈ Sc then φ₂ ⟨d, h⟩ else 0
  let φ : E → ZMod 5 := fun d =>
    if G.src d ∈ S ∨ G.dst d ∈ S then Ψ₁ d else Ψ₂ d
  have hφ_S : ∀ d : ContractOutEdges G S, φ d.1 = φ₁ d := fun d => by simp [φ, Ψ₁, d.2]
  have hφ_Sc : ∀ d : ContractOutEdges G Sc, φ d.1 = φ₂ d := by
    intro d
    by_cases hS_mem : G.src d.1 ∈ S ∨ G.dst d.1 ∈ S
    · have hcross : CrossesCut G S d.1 := by
        rcases hS_mem with hs | hd <;> rcases d.2 with hs' | hd'
        · exact False.elim ((Finset.mem_sdiff.mp hs').2 hs)
        · exact Or.inl ⟨hs, (Finset.mem_sdiff.mp hd').2⟩
        · exact Or.inr ⟨(Finset.mem_sdiff.mp hs').2, hd⟩
        · exact False.elim ((Finset.mem_sdiff.mp hd').2 hd)
      have hmem_cut : d.1 ∈ ({e₀, e₁, e₂, e₃} : Finset E) :=
        hcut ▸ (mem_cutEdges_iff G S d.1).mpr hcross
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_cut
      dsimp [φ, Ψ₁]
      simp only [hS_mem, ↓reduceIte, ↓reduceDIte]
      rcases d with ⟨d_val, hd_Sc⟩
      dsimp at hmem_cut hS_mem ⊢
      rcases hmem_cut with rfl | rfl | rfl | rfl
      · exact (hmatch 0).symm
      · exact (hmatch 1).symm
      · exact (hmatch 2).symm
      · exact (hmatch 3).symm
    · dsimp [φ, Ψ₂]; simp [hS_mem, d.2]
  refine ⟨φ, fun v => ?_, fun d => ?_⟩
  · by_cases hv : v ∈ S
    · rw [contractOutside_sum_dst_some G S φ φ₁ hφ_S hv,
        contractOutside_sum_src_some G S φ φ₁ hφ_S hv]
      exact hφ₁_circ (some ⟨v, hv⟩)
    · have hvSc : v ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [contractOutside_sum_dst_some G Sc φ φ₂ hφ_Sc hvSc,
        contractOutside_sum_src_some G Sc φ φ₂ hφ_Sc hvSc]
      exact hφ₂_circ (some ⟨v, hvSc⟩)
  · by_cases hS_mem : G.src d ∈ S ∨ G.dst d ∈ S
    · dsimp [φ, Ψ₁]; simp [hS_mem, hφ₁_nz ⟨d, hS_mem⟩]
    · have hSc_mem : G.src d ∈ Sc ∨ G.dst d ∈ Sc := by
        push Not at hS_mem
        exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS_mem.1⟩)
      dsimp [φ, Ψ₂]; simp [hS_mem, hSc_mem, hφ₂_nz ⟨d, hSc_mem⟩]
/-- **Cyclic `4`-Edge-Cut Reduction Theorem for Bridgeless Cubic Graphs**:
on any finite bridgeless, girth-`≥ 5` (`HasGirthAtLeast G 5`), quasi-`4`-edge-connected loopless
cubic graph `G`, if `S ⊆ V` is a cycle-separating `4`-edge cut (`ContainsCycleIn G S`,
`ContainsCycleIn G (Finset.univ \ S)`, `(cutEdges G S).card = 4`) and every finite bridgeless
loopless cubic multigraph on strictly fewer than `Fintype.card V` vertices admits a nowhere-zero
integer `5`-flow, then `G` admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_cyclicFourCut_smaller_cubics
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hgirth5 : HasGirthAtLeast G 5)
    (hquasi4 : ∀ X : Finset V, (cutEdges G X).card ≤ 3 → X.card ≤ 1 ∨ (Finset.univ \ X).card ≤ 1)
    (hsmall : ∀ ⦃W F : Type⦄ [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
      (H : OrientedGraph W F),
      Fintype.card W < Fintype.card V →
      IsBridgeless H → IsLooplessCubic H → HasNowhereZeroIntFlow H 5)
    {S : Finset V} (hcycS : ContainsCycleIn G S) (hcycSc : ContainsCycleIn G (Finset.univ \ S))
    (hcut4 : (cutEdges G S).card = 4) :
    HasNowhereZeroIntFlow G 5 := by
  let Sc : Finset V := Finset.univ \ S
  have hcut4_Sc : (cutEdges G Sc).card = 4 := by
    have hsym : cutEdges G Sc = cutEdges G S := by
      ext d; simp only [mem_cutEdges_iff, CrossesCut, Sc, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [hsym, hcut4]
  have hcardS_ge3 : 3 ≤ S.card :=
    (containsCycleIn_iff_three_le_card_of_cutEdges_eq_four hcubic hgirth5 hcut4).1.mp hcycS
  have hcardSc_ge3 : 3 ≤ Sc.card :=
    (containsCycleIn_iff_three_le_card_of_cutEdges_eq_four hcubic hgirth5 hcut4_Sc).1.mp hcycSc
  have hSc_compl : Finset.univ \ Sc = S := by ext v; simp [Sc]
  have hlt_S : Fintype.card ({u : V // u ∈ S} ⊕ Bool) < Fintype.card V :=
    card_doubleTripodVerts_lt hcardSc_ge3
  have hlt_Sc : Fintype.card ({u : V // u ∈ Sc} ⊕ Bool) < Fintype.card V :=
    card_doubleTripodVerts_lt (hSc_compl.symm ▸ hcardS_ge3)
  -- Unpack `{e₀, e₁, e₂, e₃} = cutEdges G S`!
  rcases Finset.card_pos.mp (show 0 < (cutEdges G S).card by omega) with ⟨e₀, he₀⟩
  have hc3 : ((cutEdges G S).erase e₀).card = 3 := by
    rw [Finset.card_erase_of_mem he₀, hcut4]
  rcases Finset.card_eq_three.mp hc3 with ⟨e₁, e₂, e₃, hne12, hne13, hne23, herase_eq⟩
  have hne01 : e₀ ≠ e₁ := by
    rintro rfl; exact Finset.notMem_erase e₀ (cutEdges G S) (herase_eq.symm ▸ by simp)
  have hne02 : e₀ ≠ e₂ := by
    rintro rfl; exact Finset.notMem_erase e₀ (cutEdges G S) (herase_eq.symm ▸ by simp)
  have hne03 : e₀ ≠ e₃ := by
    rintro rfl; exact Finset.notMem_erase e₀ (cutEdges G S) (herase_eq.symm ▸ by simp)
  have hcut_eq : cutEdges G S = {e₀, e₁, e₂, e₃} := by
    rw [← Finset.insert_erase he₀, herase_eq]
  have hcut_Sc_eq : cutEdges G Sc = {e₀, e₁, e₂, e₃} := by
    have hsym : cutEdges G Sc = cutEdges G S := by
      ext d; simp only [mem_cutEdges_iff, CrossesCut, Sc, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    exact hsym.trans hcut_eq
  have hcut_S_02 : cutEdges G S = {e₀, e₂, e₁, e₃} := by rw [hcut_eq]; ext d; simp; tauto
  have hcut_S_03 : cutEdges G S = {e₀, e₃, e₁, e₂} := by rw [hcut_eq]; ext d; simp; tauto
  have hcut_Sc_02 : cutEdges G Sc = {e₀, e₂, e₁, e₃} := by rw [hcut_Sc_eq]; ext d; simp; tauto
  have hcut_Sc_03 : cutEdges G Sc = {e₀, e₃, e₁, e₂} := by rw [hcut_Sc_eq]; ext d; simp; tauto
  exact hasNowhereZeroIntFlow_five_of_fourEdgeCut_doubleTripods G S
    hne01 hne02 hne03 hne12 hne13 hne23 hcut_eq
    (hsmall _ hlt_S
      (isBridgeless_doubleTripod hbr hcubic hquasi4 hne01 hne02 hne03 hne12 hne13 hne23 hcut_eq)
      (isLooplessCubic_doubleTripod hcubic hne01 hne02 hne03 hne12 hne13 hne23 hcut_eq))
    (hsmall _ hlt_S
      (isBridgeless_doubleTripod hbr hcubic hquasi4 hne02 hne01 hne03 hne12.symm hne23 hne13 hcut_S_02)
      (isLooplessCubic_doubleTripod hcubic hne02 hne01 hne03 hne12.symm hne23 hne13 hcut_S_02))
    (hsmall _ hlt_S
      (isBridgeless_doubleTripod hbr hcubic hquasi4 hne03 hne01 hne02 hne13.symm hne23.symm hne12 hcut_S_03)
      (isLooplessCubic_doubleTripod hcubic hne03 hne01 hne02 hne13.symm hne23.symm hne12 hcut_S_03))
    (hsmall _ hlt_Sc
      (isBridgeless_doubleTripod hbr hcubic hquasi4 hne01 hne02 hne03 hne12 hne13 hne23 hcut_Sc_eq)
      (isLooplessCubic_doubleTripod hcubic hne01 hne02 hne03 hne12 hne13 hne23 hcut_Sc_eq))
    (hsmall _ hlt_Sc
      (isBridgeless_doubleTripod hbr hcubic hquasi4 hne02 hne01 hne03 hne12.symm hne23 hne13 hcut_Sc_02)
      (isLooplessCubic_doubleTripod hcubic hne02 hne01 hne03 hne12.symm hne23 hne13 hcut_Sc_02))
    (hsmall _ hlt_Sc
      (isBridgeless_doubleTripod hbr hcubic hquasi4 hne03 hne01 hne02 hne13.symm hne23.symm hne12 hcut_Sc_03)
      (isLooplessCubic_doubleTripod hcubic hne03 hne01 hne02 hne13.symm hne23.symm hne12 hcut_Sc_03))

end TruthMines.TutteFiveFlowConjecture
