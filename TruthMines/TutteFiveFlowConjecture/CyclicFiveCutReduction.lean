import TruthMines.TutteFiveFlowConjecture.TripodChordGraph
import TruthMines.TutteFiveFlowConjecture.FiveEdgeCutGluing

/-!
# Cyclic `5`-Edge-Cut Reduction via Tripod-and-Chord Completions and Degree-`5` Partition Gluing

Combines the `(|S| + 1)`-vertex tripod-and-chord cubic completions (`TripodChordGraph.lean`),
the universal `(ZMod 5)` degree-`5` `11`-parameter partition-weight gluing theorem
(`FiveEdgeCutGluing.lean`), and the `5`-cut cycle-side cardinality theorem
(`containsCycleIn_iff_four_le_card_of_cutEdges_eq_five` in `CubicCutParity.lean`) to prove:

1. `containsCycleIn_iff_seven_le_card_of_cutEdges_eq_five_of_girth_six`: on any girth-`≥ 6`
   loopless cubic graph, every `5`-edge cut `S` either is cycle-free with `S.card = 3` (`P₃`) or
   contains a cycle with `7 ≤ S.card`.
2. `hasNowhereZeroIntFlow_five_of_fiveEdgeCut_tripodChords`: for any `5`-edge cut
   `cutEdges G S = {e 0, e 1, e 2, e 3, e 4}` of `G`, if the `10` tripod-and-chord completions on
   `S` and the `10` tripod-and-chord completions on `Finset.univ \ S` each admit nowhere-zero
   integer `5`-flows, then `G` admits a nowhere-zero integer `5`-flow.
3. `hasNowhereZeroIntFlow_five_of_cyclicFiveCut_smaller_cubics`: on any cyclically
   `5`-edge-connected, girth-`≥ 5`, quasi-`4`-edge-connected loopless cubic graph `G`, if every
   strictly smaller bridgeless loopless cubic multigraph admits a nowhere-zero `5`-flow, then any
   cycle-separating `5`-edge cut of `G` lifts to a nowhere-zero `5`-flow on `G`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Sharp girth-`≥ 6` vertex-cardinality dichotomy for `5`-edge cuts in loopless cubic graphs:
because `S.card = 5` with `(cutEdges G S).card = 5` forces `(internalEdges G S).card = 5 = S.card`
and hence a closed trail of length `≤ 5`, every `5`-edge cut in a girth-`≥ 6` loopless cubic graph
has `7 ≤ S.card` if `ContainsCycleIn G S`, and `S.card = 3` otherwise. -/
theorem containsCycleIn_iff_seven_le_card_of_cutEdges_eq_five_of_girth_six
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hg6 : HasGirthAtLeast G 6)
    {S : Finset V} (hcut5 : (cutEdges G S).card = 5) :
    (ContainsCycleIn G S ↔ 7 ≤ S.card) ∧
    (¬ ContainsCycleIn G S → S.card = 3) := by
  have hg5 : HasGirthAtLeast G 5 := fun m hm1 hm4 hc => hg6 m hm1 (by omega) hc
  have hbase := containsCycleIn_iff_four_le_card_of_cutEdges_eq_five hcubic hg5 hcut5
  have hodd : Odd S.card :=
    (odd_cutEdges_iff_odd_card_of_isLooplessCubic hcubic S).mp (hcut5 ▸ by decide)
  have hne5 : S.card ≠ 5 := by
    intro h5
    have hdeg := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
    rw [h5, hcut5] at hdeg
    have hint5 : (internalEdges G S).card = 5 := by omega
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases exists_short_closedTrailIn_of_card_le_internalEdges hcubic.1 hne (by omega) with
      ⟨m, hm1, hmle, hclosed, _⟩
    exact hg6 m hm1 (by omega) hclosed
  refine ⟨⟨fun hcyc => ?_, fun h7 => hbase.1.mpr (by omega)⟩, hbase.2.2⟩
  have h5 : 5 ≤ S.card := hbase.2.1 hcyc
  rcases hodd with ⟨k, hk⟩
  omega

private def pairRem0 : Fin 10 → Fin 5
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0 | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => 0

private def pairRem1 : Fin 10 → Fin 5
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 1

private def pairRem2 : Fin 10 → Fin 5
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 2

private lemma pairPerm_univ :
    ∀ p : Fin 10,
      ({pairFst p, pairSnd p, pairRem0 p, pairRem1 p, pairRem2 p} : Finset (Fin 5)) =
        Finset.univ := by
  decide

private lemma pairPerm_distinct :
    ∀ p : Fin 10,
      pairFst p ≠ pairSnd p ∧
      pairFst p ≠ pairRem0 p ∧ pairFst p ≠ pairRem1 p ∧ pairFst p ≠ pairRem2 p ∧
      pairSnd p ≠ pairRem0 p ∧ pairSnd p ≠ pairRem1 p ∧ pairSnd p ≠ pairRem2 p ∧
      pairRem0 p ≠ pairRem1 p ∧ pairRem0 p ≠ pairRem2 p ∧ pairRem1 p ≠ pairRem2 p := by
  decide

private def cutVec5 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} (e : Fin 5 → E)
    (hmem : ∀ i : Fin 5, e i ∈ cutEdges G S) (i : Fin 5) : ContractOutEdges G S :=
  ⟨e i, mem_S_or_of_mem_cutEdges (hmem i)⟩

private lemma incidentEdges_contractOutside_none_of_cutEdges_quintuple
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e : Fin 5 → E}
    (hcut : cutEdges G S = {e 0, e 1, e 2, e 3, e 4}) :
    let hmem : ∀ i : Fin 5, e i ∈ cutEdges G S := fun i => by
      have hf5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
      rcases hf5 i with rfl | rfl | rfl | rfl | rfl <;> (rw [hcut]; simp)
    let ev := cutVec5 e hmem
    incidentEdges (contractOutside G S) none = {ev 0, ev 1, ev 2, ev 3, ev 4} := by
  dsimp only
  ext d
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, cutVec5]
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

/-- **`5`-Edge-Cut Tripod-and-Chord Gluing Theorem for Nowhere-Zero `5`-Flows**:
for any `5`-edge cut `cutEdges G S = {e 0, e 1, e 2, e 3, e 4}` of five distinct edges in `G`,
if the `10` tripod-and-chord completions on `S` and the `10` tripod-and-chord completions on
`Finset.univ \ S` each admit nowhere-zero integer `5`-flows, then `G` admits a nowhere-zero integer
`5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_fiveEdgeCut_tripodChords
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (e : Fin 5 → E)
    (he_inj : Function.Injective e)
    (hcut : cutEdges G S = {e 0, e 1, e 2, e 3, e 4})
    (uS : Fin 5 → {u : V // u ∈ S})
    (huS : ∀ i : Fin 5, (uS i).1 = twoCutEnd G S (e i))
    (uT : Fin 5 → {u : V // u ∈ Finset.univ \ S})
    (huT : ∀ i : Fin 5, (uT i).1 = twoCutEnd G (Finset.univ \ S) (e i))
    (hS : ∀ p : Fin 10,
      HasNowhereZeroIntFlow
        (tripodChord G S (e (pairFst p)) (e (pairSnd p)) (uS (pairFst p)) (uS (pairSnd p))) 5)
    (hT : ∀ p : Fin 10,
      HasNowhereZeroIntFlow
        (tripodChord G (Finset.univ \ S) (e (pairFst p)) (e (pairSnd p))
          (uT (pairFst p)) (uT (pairSnd p))) 5) :
    HasNowhereZeroIntFlow G 5 := by
  let Sc : Finset V := Finset.univ \ S
  set G₁ := contractOutside G S
  set G₂ := contractOutside G Sc
  rw [hasNowhereZeroIntFlow_iff_zmod G (by norm_num : 2 ≤ 5)]
  have hcut_Sc : cutEdges G Sc = {e 0, e 1, e 2, e 3, e 4} := by
    have hsym : cutEdges G Sc = cutEdges G S := by
      ext d; simp only [mem_cutEdges_iff, CrossesCut, Sc, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    exact hsym.trans hcut
  have hf5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  have hmem_S : ∀ i : Fin 5, e i ∈ cutEdges G S := fun i => by
    rcases hf5 i with rfl | rfl | rfl | rfl | rfl <;> (rw [hcut]; simp)
  have hmem_Sc : ∀ i : Fin 5, e i ∈ cutEdges G Sc := fun i => by
    rcases hf5 i with rfl | rfl | rfl | rfl | rfl <;> (rw [hcut_Sc]; simp)
  let ev₁ := cutVec5 e hmem_S
  let ev₂ := cutVec5 e hmem_Sc
  have hev₁_inj : Function.Injective ev₁ := fun i j h => he_inj (congrArg Subtype.val h)
  have hev₂_inj : Function.Injective ev₂ := fun i j h => he_inj (congrArg Subtype.val h)
  have hloop₁ : ∀ i : Fin 5, G₁.src (ev₁ i) ≠ G₁.dst (ev₁ i) :=
    fun i => contractOutside_nonloop_of_mem_cutEdges (hmem_S i)
  have hloop₂ : ∀ i : Fin 5, G₂.src (ev₂ i) ≠ G₂.dst (ev₂ i) :=
    fun i => contractOutside_nonloop_of_mem_cutEdges (hmem_Sc i)
  have hpair₁ : ∀ p : Fin 10,
      ∃ φ : ContractOutEdges G S → ZMod 5, IsCirculation G₁ φ ∧
        (∀ d : ContractOutEdges G S, φ d ≠ 0) ∧
        outFromVertex G₁ none φ (ev₁ (pairFst p)) + outFromVertex G₁ none φ (ev₁ (pairSnd p)) = 0 := by
    intro p
    exact exists_paired_zmod5_flow_of_tripodChord
      (hmem_S (pairFst p)) (hmem_S (pairSnd p))
      (he_inj.ne (ne_of_lt (pairFst_lt_pairSnd p)))
      (huS (pairFst p)) (huS (pairSnd p)) (hS p)
  have hpair₂ : ∀ p : Fin 10,
      ∃ ψ : ContractOutEdges G Sc → ZMod 5, IsCirculation G₂ ψ ∧
        (∀ d : ContractOutEdges G Sc, ψ d ≠ 0) ∧
        outFromVertex G₂ none ψ (ev₂ (pairFst p)) + outFromVertex G₂ none ψ (ev₂ (pairSnd p)) = 0 := by
    intro p
    exact exists_paired_zmod5_flow_of_tripodChord
      (hmem_Sc (pairFst p)) (hmem_Sc (pairSnd p))
      (he_inj.ne (ne_of_lt (pairFst_lt_pairSnd p)))
      (huT (pairFst p)) (huT (pairSnd p)) (hT p)
  rcases exists_common_degreeFive_ray_of_paired_flows
      G₁ none ev₁ hev₁_inj (incidentEdges_contractOutside_none_of_cutEdges_quintuple hcut) hloop₁
      G₂ none ev₂ hev₂_inj (incidentEdges_contractOutside_none_of_cutEdges_quintuple hcut_Sc) hloop₂
      hpair₁ hpair₂ with
    ⟨_r, φ₁, φ₂, _hr_nz, hφ₁_circ, hφ₁_nz, hφ₂_circ, hφ₂_nz, hout₁, hout₂⟩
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
  have hmatch : ∀ i : Fin 5, φ₂ (ev₂ i) = φ₁ (ev₁ i) := by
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
    have hs1 := hout₁_sgn (e i) (hmem_S i)
    have hs2 := hout₂_sgn (e i) (hmem_S i) (hmem_Sc i)
    change outFromVertex G₁ none φ₁ (ev₁ i) = _ at hs1
    change outFromVertex G₂ none φ₂ (ev₂ i) = _ at hs2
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
      have hmem_cut : d.1 ∈ ({e 0, e 1, e 2, e 3, e 4} : Finset E) :=
        hcut ▸ (mem_cutEdges_iff G S d.1).mpr hcross
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_cut
      dsimp [φ, Ψ₁]
      simp only [hS_mem, ↓reduceIte, ↓reduceDIte]
      rcases d with ⟨d_val, hd_Sc⟩
      dsimp at hmem_cut hS_mem ⊢
      rcases hmem_cut with rfl | rfl | rfl | rfl | rfl
      · exact (hmatch 0).symm
      · exact (hmatch 1).symm
      · exact (hmatch 2).symm
      · exact (hmatch 3).symm
      · exact (hmatch 4).symm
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

/-- **Cyclic `5`-Edge-Cut Reduction Theorem for Cyclically `5`-Edge-Connected Cubic Graphs**:
on any finite cyclically `5`-edge-connected (`IsCyclicallyKEdgeConnected G 5`), girth-`≥ 5`
(`HasGirthAtLeast G 5`), quasi-`4`-edge-connected loopless cubic graph `G`, if `S ⊆ V` is a
cycle-separating `5`-edge cut (`ContainsCycleIn G S`, `ContainsCycleIn G (Finset.univ \ S)`,
`(cutEdges G S).card = 5`) and every finite bridgeless loopless cubic multigraph on strictly fewer
than `Fintype.card V` vertices admits a nowhere-zero integer `5`-flow, then `G` admits a
nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_cyclicFiveCut_smaller_cubics
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    (hcubic : IsLooplessCubic G)
    (hgirth5 : HasGirthAtLeast G 5)
    (hquasi4 : ∀ X : Finset V, (cutEdges G X).card ≤ 3 → X.card ≤ 1 ∨ (Finset.univ \ X).card ≤ 1)
    (hcyc5 : IsCyclicallyKEdgeConnected G 5)
    (hsmall : ∀ ⦃W F : Type⦄ [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
      (H : OrientedGraph W F),
      Fintype.card W < Fintype.card V →
      IsBridgeless H → IsLooplessCubic H → HasNowhereZeroIntFlow H 5)
    {S : Finset V} (hcycS : ContainsCycleIn G S) (hcycSc : ContainsCycleIn G (Finset.univ \ S))
    (hcut5 : (cutEdges G S).card = 5) :
    HasNowhereZeroIntFlow G 5 := by
  let Sc : Finset V := Finset.univ \ S
  have hSc_compl : Finset.univ \ Sc = S := by ext v; simp [Sc]
  have hcut5_Sc : (cutEdges G Sc).card = 5 := by
    have hsym : cutEdges G Sc = cutEdges G S := by
      ext d; simp only [mem_cutEdges_iff, CrossesCut, Sc, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [hsym, hcut5]
  have hcardS_ge5 : 5 ≤ S.card :=
    (containsCycleIn_iff_four_le_card_of_cutEdges_eq_five hcubic hgirth5 hcut5).2.1 hcycS
  have hcardSc_ge5 : 5 ≤ (Finset.univ \ S).card :=
    (containsCycleIn_iff_four_le_card_of_cutEdges_eq_five hcubic hgirth5 hcut5_Sc).2.1 hcycSc
  have hlt_S : Fintype.card (ContractOutVerts S) < Fintype.card V :=
    card_contractOutVerts_lt (by omega)
  have hlt_Sc : Fintype.card (ContractOutVerts Sc) < Fintype.card V :=
    card_contractOutVerts_lt (by rw [hSc_compl]; omega)
  -- Enumerate `{e 0, e 1, e 2, e 3, e 4} = cutEdges G S`!
  rcases Finset.card_pos.mp (show 0 < (cutEdges G S).card by omega) with ⟨e₀, he₀⟩
  have hc4 : ((cutEdges G S).erase e₀).card = 4 := by
    rw [Finset.card_erase_of_mem he₀, hcut5]
  rcases Finset.card_pos.mp (show 0 < ((cutEdges G S).erase e₀).card by omega) with ⟨e₁, he₁⟩
  have hc3 : (((cutEdges G S).erase e₀).erase e₁).card = 3 := by
    rw [Finset.card_erase_of_mem he₁, hc4]
  rcases Finset.card_eq_three.mp hc3 with ⟨e₂, e₃, e₄, hne23, hne24, hne34, herase2⟩
  have hne01 : e₀ ≠ e₁ := (Finset.mem_erase.mp he₁).1.symm
  have hne12 : e₁ ≠ e₂ := by
    rintro rfl
    exact Finset.notMem_erase e₁ ((cutEdges G S).erase e₀) (herase2.symm ▸ by simp)
  have hne13 : e₁ ≠ e₃ := by
    rintro rfl
    exact Finset.notMem_erase e₁ ((cutEdges G S).erase e₀) (herase2.symm ▸ by simp)
  have hne14 : e₁ ≠ e₄ := by
    rintro rfl
    exact Finset.notMem_erase e₁ ((cutEdges G S).erase e₀) (herase2.symm ▸ by simp)
  have hne02 : e₀ ≠ e₂ := by
    rintro rfl
    have h2 : e₀ ∈ ((cutEdges G S).erase e₀).erase e₁ := herase2.symm ▸ by simp
    exact Finset.notMem_erase e₀ _ (Finset.erase_subset e₁ _ h2)
  have hne03 : e₀ ≠ e₃ := by
    rintro rfl
    have h3 : e₀ ∈ ((cutEdges G S).erase e₀).erase e₁ := herase2.symm ▸ by simp
    exact Finset.notMem_erase e₀ _ (Finset.erase_subset e₁ _ h3)
  have hne04 : e₀ ≠ e₄ := by
    rintro rfl
    have h4 : e₀ ∈ ((cutEdges G S).erase e₀).erase e₁ := herase2.symm ▸ by simp
    exact Finset.notMem_erase e₀ _ (Finset.erase_subset e₁ _ h4)
  have hcut_eq : cutEdges G S = {e₀, e₁, e₂, e₃, e₄} := by
    rw [← Finset.insert_erase he₀, ← Finset.insert_erase he₁, herase2]
  have hcut_Sc_eq : cutEdges G Sc = {e₀, e₁, e₂, e₃, e₄} := by
    have hsym : cutEdges G Sc = cutEdges G S := by
      ext d; simp only [mem_cutEdges_iff, CrossesCut, Sc, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    exact hsym.trans hcut_eq
  let e : Fin 5 → E
    | ⟨0, _⟩ => e₀ | ⟨1, _⟩ => e₁ | ⟨2, _⟩ => e₂ | ⟨3, _⟩ => e₃ | ⟨4, _⟩ => e₄
  have hf5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  have he_inj : Function.Injective e := by
    intro i j hij
    rcases hf5 i with rfl | rfl | rfl | rfl | rfl <;>
    rcases hf5 j with rfl | rfl | rfl | rfl | rfl <;>
    dsimp [e] at hij <;>
    first | rfl | exact False.elim (by tauto)
  have hcut_e : cutEdges G S = {e 0, e 1, e 2, e 3, e 4} := hcut_eq
  have hcut_Sc_e : cutEdges G Sc = {e 0, e 1, e 2, e 3, e 4} := hcut_Sc_eq
  have hmem_S : ∀ i : Fin 5, e i ∈ cutEdges G S := fun i => by
    rcases hf5 i with rfl | rfl | rfl | rfl | rfl <;> (rw [hcut_e]; simp)
  have hmem_Sc : ∀ i : Fin 5, e i ∈ cutEdges G Sc := fun i => by
    rcases hf5 i with rfl | rfl | rfl | rfl | rfl <;> (rw [hcut_Sc_e]; simp)
  let uS (i : Fin 5) : {u : V // u ∈ S} := ⟨twoCutEnd G S (e i), (twoCutEnd_spec (hmem_S i)).1⟩
  let uT (i : Fin 5) : {u : V // u ∈ Sc} := ⟨twoCutEnd G Sc (e i), (twoCutEnd_spec (hmem_Sc i)).1⟩
  have hperm_cut : ∀ p : Fin 10,
      ({e 0, e 1, e 2, e 3, e 4} : Finset E) =
        {e (pairFst p), e (pairSnd p), e (pairRem0 p), e (pairRem1 p), e (pairRem2 p)} := by
    intro p
    have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    have himg1 : (Finset.univ : Finset (Fin 5)).image e = {e 0, e 1, e 2, e 3, e 4} := by
      rw [hu]; simp
    have himg2 :
        ({pairFst p, pairSnd p, pairRem0 p, pairRem1 p, pairRem2 p} : Finset (Fin 5)).image e =
          {e (pairFst p), e (pairSnd p), e (pairRem0 p), e (pairRem1 p), e (pairRem2 p)} := by
      simp
    rw [← himg1, ← pairPerm_univ p, himg2]
  exact hasNowhereZeroIntFlow_five_of_fiveEdgeCut_tripodChords G S e he_inj hcut_e
    uS (fun _ => rfl) uT (fun _ => rfl)
    (fun p => by
      have hd := pairPerm_distinct p
      have hu_ne : uS (pairFst p) ≠ uS (pairSnd p) := fun h =>
        fiveCutEnd_ne_of_cyclicallyFiveConnected hcubic hgirth5 hquasi4 hcyc5 hcycS hcycSc hcut5
          (hmem_S (pairFst p)) (hmem_S (pairSnd p)) (he_inj.ne hd.1) (congrArg Subtype.val h)
      exact hsmall _ hlt_S
        (isBridgeless_tripodChord hcubic hquasi4 (by omega)
          (hmem_S (pairFst p)) (hmem_S (pairSnd p)) (he_inj.ne hd.1) rfl rfl hu_ne)
        (isLooplessCubic_tripodChord hcubic
          (he_inj.ne hd.1) (he_inj.ne hd.2.1) (he_inj.ne hd.2.2.1) (he_inj.ne hd.2.2.2.1)
          (he_inj.ne hd.2.2.2.2.1) (he_inj.ne hd.2.2.2.2.2.1) (he_inj.ne hd.2.2.2.2.2.2.1)
          (he_inj.ne hd.2.2.2.2.2.2.2.1) (he_inj.ne hd.2.2.2.2.2.2.2.2.1)
          (he_inj.ne hd.2.2.2.2.2.2.2.2.2)
          (hcut_e.trans (hperm_cut p)) rfl rfl hu_ne))
    (fun p => by
      have hd := pairPerm_distinct p
      have hcyc_compl_Sc : ContainsCycleIn G (Finset.univ \ Sc) := hSc_compl.symm ▸ hcycS
      have hu_ne : uT (pairFst p) ≠ uT (pairSnd p) := fun h =>
        fiveCutEnd_ne_of_cyclicallyFiveConnected hcubic hgirth5 hquasi4 hcyc5
          hcycSc hcyc_compl_Sc hcut5_Sc
          (hmem_Sc (pairFst p)) (hmem_Sc (pairSnd p)) (he_inj.ne hd.1) (congrArg Subtype.val h)
      exact hsmall _ hlt_Sc
        (isBridgeless_tripodChord hcubic hquasi4 (by rw [hSc_compl]; omega)
          (hmem_Sc (pairFst p)) (hmem_Sc (pairSnd p)) (he_inj.ne hd.1) rfl rfl hu_ne)
        (isLooplessCubic_tripodChord hcubic
          (he_inj.ne hd.1) (he_inj.ne hd.2.1) (he_inj.ne hd.2.2.1) (he_inj.ne hd.2.2.2.1)
          (he_inj.ne hd.2.2.2.2.1) (he_inj.ne hd.2.2.2.2.2.1) (he_inj.ne hd.2.2.2.2.2.2.1)
          (he_inj.ne hd.2.2.2.2.2.2.2.1) (he_inj.ne hd.2.2.2.2.2.2.2.2.1)
          (he_inj.ne hd.2.2.2.2.2.2.2.2.2)
          (hcut_Sc_e.trans (hperm_cut p)) rfl rfl hu_ne))

end TruthMines.TutteFiveFlowConjecture
