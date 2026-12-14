import TruthMines.TutteFiveFlowConjecture.GraphContraction
import TruthMines.TutteFiveFlowConjecture.ThreeEdgeCutOrbit

/-!
# Unconditional `3`-Edge-Cut Contraction Equivalence and Cubic Preservation

Combines subset contraction (`contractOutside G S` in `GraphContraction.lean`) with the universal
`(ZMod 5)` degree-`3` boundary orbit equidistribution theorem (`ThreeEdgeCutOrbit.lean`) to prove:

1. **Forward Contraction Preservation (`hasNowhereZeroIntFlow_contractOutside`)**:
   for every `k ≥ 2` and `S ⊆ V`, `HasNowhereZeroIntFlow G k → HasNowhereZeroIntFlow (contractOutside G S) k`.
2. **Cubic Preservation Across `3`-Edge Cuts (`isLooplessCubic_contractOutside_of_cutEdges_card_three`)**:
   if `G` is loopless cubic and `(cutEdges G S).card = 3`, then `contractOutside G S` is loopless cubic.
3. **Unconditional `3`-Edge-Cut Contraction Equivalence (`hasNowhereZeroIntFlow_five_iff_threeEdgeCut_contractions`)**:
   on **any** finite oriented multigraph `G` and any `3`-edge cut `(cutEdges G S).card = 3`,
   `HasNowhereZeroIntFlow G 5 ↔ HasNowhereZeroIntFlow (contractOutside G S) 5 ∧ HasNowhereZeroIntFlow (contractOutside G (Finset.univ \ S)) 5`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- **Forward Contraction Flow Preservation**: restricting a nowhere-zero `k`-flow (`k ≥ 2`) on `G`
to `ContractOutEdges G S` yields a nowhere-zero `k`-flow on `contractOutside G S`. -/
theorem hasNowhereZeroIntFlow_contractOutside
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {k : ℕ} (hk : 2 ≤ k) (S : Finset V)
    (hflow : HasNowhereZeroIntFlow G k) :
    HasNowhereZeroIntFlow (contractOutside G S) k := by
  rw [hasNowhereZeroIntFlow_iff_zmod G hk] at hflow
  rw [hasNowhereZeroIntFlow_iff_zmod (contractOutside G S) hk]
  rcases hflow with ⟨φ, hφ_circ, hφ_nz⟩
  let φ_S : ContractOutEdges G S → ZMod k := fun e => φ e.1
  have hagree : ∀ e : ContractOutEdges G S, φ e.1 = φ_S e := fun _ => rfl
  refine ⟨φ_S, fun u => ?_, fun e => hφ_nz e.1⟩
  cases u with
  | some v =>
    rw [← contractOutside_sum_dst_some G S φ φ_S hagree v.2,
      ← contractOutside_sum_src_some G S φ φ_S hagree v.2]
    exact hφ_circ v.1
  | none =>
    rw [← contractOutside_sum_dst_none G S φ φ_S hagree,
      ← contractOutside_sum_src_none G S φ φ_S hagree]
    exact (circulation_cut_eq hφ_circ S).symm

/-- Every edge in `cutEdges G S` belongs to `ContractOutEdges G S`. -/
lemma mem_S_or_of_mem_cutEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e : E} (he : e ∈ cutEdges G S) :
    G.src e ∈ S ∨ G.dst e ∈ S := by
  rcases (mem_cutEdges_iff G S e).mp he with ⟨hs, _⟩ | ⟨_, hd⟩
  · exact Or.inl hs
  · exact Or.inr hd

/-- Every edge crossing `S` becomes a non-loop incident to `none` in `contractOutside G S`. -/
lemma contractOutside_nonloop_of_mem_cutEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e : E} (he : e ∈ cutEdges G S) :
    (contractOutside G S).src ⟨e, mem_S_or_of_mem_cutEdges he⟩ ≠
      (contractOutside G S).dst ⟨e, mem_S_or_of_mem_cutEdges he⟩ := by
  dsimp [contractOutside]
  rcases (mem_cutEdges_iff G S e).mp he with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simp [hs, hd]
  · simp [hs, hd]

/-- Exact characterization of `incidentEdges (contractOutside G S) none` when
`cutEdges G S = {e₁, e₂, e₃}`. -/
lemma incidentEdges_contractOutside_none_of_cutEdges_triple
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e₁ e₂ e₃ : E}
    (hcut : cutEdges G S = {e₁, e₂, e₃}) :
    let he₁ : G.src e₁ ∈ S ∨ G.dst e₁ ∈ S :=
      mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
    let he₂ : G.src e₂ ∈ S ∨ G.dst e₂ ∈ S :=
      mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
    let he₃ : G.src e₃ ∈ S ∨ G.dst e₃ ∈ S :=
      mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
    incidentEdges (contractOutside G S) none =
      {⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩} := by
  dsimp only
  ext e
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
  have hnone_iff :
      ((contractOutside G S).dst e = none ∨ (contractOutside G S).src e = none) ↔
        e.1 ∈ cutEdges G S := by
    rw [mem_cutEdges_iff]
    dsimp [contractOutside, CrossesCut]
    by_cases hs : G.src e.1 ∈ S <;> by_cases hd : G.dst e.1 ∈ S
    · simp [hs, hd]
    · simp [hs, hd]
    · simp [hs, hd]
    · exact False.elim (e.2.elim hs hd)
  rw [hnone_iff, hcut]
  simp

/-- **Cubic Preservation Across `3`-Edge Cuts**: if `G` is loopless cubic and
`(cutEdges G S).card = 3`, then `contractOutside G S` is loopless cubic. -/
theorem isLooplessCubic_contractOutside_of_cutEdges_card_three
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) {S : Finset V}
    (hcut3 : (cutEdges G S).card = 3) :
    IsLooplessCubic (contractOutside G S) := by
  set G' := contractOutside G S
  refine ⟨isLoopless_contractOutside hcubic.1 S, fun w => ?_⟩
  cases w with
  | some u =>
    rcases hcubic.2 u.1 with ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩
    have hmem_S : ∀ {e : E}, e ∈ ({e₁, e₂, e₃} : Finset E) → G.src e ∈ S ∨ G.dst e ∈ S := by
      intro e he
      have hf : e ∈ Finset.univ.filter (fun e => G.dst e = u.1 ∨ G.src e = u.1) := hinc ▸ he
      rcases (Finset.mem_filter.mp hf).2 with hd | hs
      · exact Or.inr (hd.symm ▸ u.2)
      · exact Or.inl (hs.symm ▸ u.2)
    let e₁' : ContractOutEdges G S := ⟨e₁, hmem_S (by simp)⟩
    let e₂' : ContractOutEdges G S := ⟨e₂, hmem_S (by simp)⟩
    let e₃' : ContractOutEdges G S := ⟨e₃, hmem_S (by simp)⟩
    refine ⟨e₁', e₂', e₃',
      fun h => h12 (congrArg Subtype.val h),
      fun h => h13 (congrArg Subtype.val h),
      fun h => h23 (congrArg Subtype.val h), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hiff_ep : ∀ ep : E → V,
        (if h : ep e.1 ∈ S then (some ⟨ep e.1, h⟩ : ContractOutVerts S) else none) = some u ↔
        ep e.1 = u.1 := by
      intro ep
      by_cases hep : ep e.1 ∈ S
      · simp [hep, Subtype.ext_iff]
      · simp only [hep, ↓reduceDIte, reduceCtorEq, false_iff]
        intro heq; exact hep (heq ▸ u.2)
    dsimp [G', contractOutside]
    rw [hiff_ep G.dst, hiff_ep G.src]
    have hmem_orig : (G.dst e.1 = u.1 ∨ G.src e.1 = u.1) ↔ e.1 ∈ ({e₁, e₂, e₃} : Finset E) := by
      rw [← hinc, Finset.mem_filter]
      simp
    rw [hmem_orig]
    simp [Subtype.ext_iff, e₁', e₂', e₃']
  | none =>
    rcases Finset.card_eq_three.mp hcut3 with ⟨e₁, e₂, e₃, h12, h13, h23, hcut⟩
    have he₁ : G.src e₁ ∈ S ∨ G.dst e₁ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
    have he₂ : G.src e₂ ∈ S ∨ G.dst e₂ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
    have he₃ : G.src e₃ ∈ S ∨ G.dst e₃ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
    refine ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩,
      fun h => h12 (congrArg Subtype.val h),
      fun h => h13 (congrArg Subtype.val h),
      fun h => h23 (congrArg Subtype.val h), ?_⟩
    exact incidentEdges_contractOutside_none_of_cutEdges_triple hcut

private lemma exists_unit_scale_zmod5' {a b : ZMod 5} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : ZMod 5, c ≠ 0 ∧ c * b = a := by
  revert a b ha hb
  decide

/-- **`3`-Edge-Cut Contraction Gluing Theorem for Nowhere-Zero `5`-Flows**:
if `(cutEdges G S).card = 3` and both contractions `contractOutside G S` and
`contractOutside G (Finset.univ \ S)` admit nowhere-zero integer `5`-flows, then `G` admits a
nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_threeEdgeCut_contractions
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V)
    (hcut3 : (cutEdges G S).card = 3)
    (hS : HasNowhereZeroIntFlow (contractOutside G S) 5)
    (hSc : HasNowhereZeroIntFlow (contractOutside G (Finset.univ \ S)) 5) :
    HasNowhereZeroIntFlow G 5 := by
  let Sc : Finset V := Finset.univ \ S
  set G₁ := contractOutside G S
  set G₂ := contractOutside G Sc
  rw [hasNowhereZeroIntFlow_iff_zmod G (by norm_num : 2 ≤ 5)]
  rw [hasNowhereZeroIntFlow_iff_zmod G₁ (by norm_num : 2 ≤ 5)] at hS
  rw [hasNowhereZeroIntFlow_iff_zmod G₂ (by norm_num : 2 ≤ 5)] at hSc
  have hcut_Sc : cutEdges G Sc = cutEdges G S := by
    have hout : outCutEdges G Sc = inCutEdges G S := by
      ext e; simp [outCutEdges, inCutEdges, Sc]
    have hin : inCutEdges G Sc = outCutEdges G S := by
      ext e; simp [outCutEdges, inCutEdges, Sc]
    dsimp [cutEdges]
    rw [hout, hin, Finset.union_comm]
  rcases Finset.card_eq_three.mp hcut3 with ⟨e₁, e₂, e₃, hne12, hne13, hne23, hcut_eq⟩
  have hcut_eq_Sc : cutEdges G Sc = {e₁, e₂, e₃} := hcut_Sc.trans hcut_eq
  have he₁_cut : e₁ ∈ cutEdges G S := hcut_eq ▸ by simp
  have he₂_cut : e₂ ∈ cutEdges G S := hcut_eq ▸ by simp
  have he₃_cut : e₃ ∈ cutEdges G S := hcut_eq ▸ by simp
  have he₁_cut_Sc : e₁ ∈ cutEdges G Sc := hcut_eq_Sc ▸ by simp
  have he₂_cut_Sc : e₂ ∈ cutEdges G Sc := hcut_eq_Sc ▸ by simp
  have he₃_cut_Sc : e₃ ∈ cutEdges G Sc := hcut_eq_Sc ▸ by simp
  let e₁' : ContractOutEdges G S := ⟨e₁, mem_S_or_of_mem_cutEdges he₁_cut⟩
  let e₂' : ContractOutEdges G S := ⟨e₂, mem_S_or_of_mem_cutEdges he₂_cut⟩
  let e₃' : ContractOutEdges G S := ⟨e₃, mem_S_or_of_mem_cutEdges he₃_cut⟩
  let e₁'' : ContractOutEdges G Sc := ⟨e₁, mem_S_or_of_mem_cutEdges he₁_cut_Sc⟩
  let e₂'' : ContractOutEdges G Sc := ⟨e₂, mem_S_or_of_mem_cutEdges he₂_cut_Sc⟩
  let e₃'' : ContractOutEdges G Sc := ⟨e₃, mem_S_or_of_mem_cutEdges he₃_cut_Sc⟩
  -- Use `exists_zmod5_flow_degreeThree_prescribed_pair` at `none` in both `G₁` and `G₂`!
  rcases exists_zmod5_flow_degreeThree_prescribed_pair hS none
      (e₁ := e₁') (e₂ := e₂') (e₃ := e₃')
      (fun h => hne12 (congrArg Subtype.val h))
      (fun h => hne13 (congrArg Subtype.val h))
      (fun h => hne23 (congrArg Subtype.val h))
      (incidentEdges_contractOutside_none_of_cutEdges_triple hcut_eq)
      (contractOutside_nonloop_of_mem_cutEdges he₁_cut)
      (contractOutside_nonloop_of_mem_cutEdges he₂_cut)
      (contractOutside_nonloop_of_mem_cutEdges he₃_cut) with
    ⟨φ₁, hφ₁_circ, hφ₁_nz, horb₁_12, horb₁_3⟩
  rcases exists_zmod5_flow_degreeThree_prescribed_pair hSc none
      (e₁ := e₁'') (e₂ := e₂'') (e₃ := e₃'')
      (fun h => hne12 (congrArg Subtype.val h))
      (fun h => hne13 (congrArg Subtype.val h))
      (fun h => hne23 (congrArg Subtype.val h))
      (incidentEdges_contractOutside_none_of_cutEdges_triple hcut_eq_Sc)
      (contractOutside_nonloop_of_mem_cutEdges he₁_cut_Sc)
      (contractOutside_nonloop_of_mem_cutEdges he₂_cut_Sc)
      (contractOutside_nonloop_of_mem_cutEdges he₃_cut_Sc) with
    ⟨φ₂, hφ₂_circ, hφ₂_nz, horb₂_12, horb₂_3⟩
  let sgn : E → ZMod 5 := fun e => if e ∈ outCutEdges G S then 1 else -1
  have hout₁_eq : ∀ (e : E) (he : e ∈ cutEdges G S),
      outFromVertex G₁ none φ₁ ⟨e, mem_S_or_of_mem_cutEdges he⟩ =
        -(sgn e * φ₁ ⟨e, mem_S_or_of_mem_cutEdges he⟩) := by
    intro e he
    rcases Finset.mem_union.mp he with hout | hin
    · have hs : G.src e ∈ S := (Finset.mem_filter.mp hout).2.1
      dsimp [outFromVertex, G₁, contractOutside, sgn]
      simp [hout, hs]
    · have hout_not : e ∉ outCutEdges G S :=
        fun ho => Finset.disjoint_left.mp (disjoint_outCutEdges_inCutEdges G S) ho hin
      have hs : G.src e ∉ S := (Finset.mem_filter.mp hin).2.1
      dsimp [outFromVertex, G₁, contractOutside, sgn]
      simp [hout_not, hs]
  have hout₂_eq : ∀ (e : E) (he : e ∈ cutEdges G S) (heSc : e ∈ cutEdges G Sc),
      outFromVertex G₂ none φ₂ ⟨e, mem_S_or_of_mem_cutEdges heSc⟩ =
        sgn e * φ₂ ⟨e, mem_S_or_of_mem_cutEdges heSc⟩ := by
    intro e he _
    rcases Finset.mem_union.mp he with hout | hin
    · have hs_notSc : G.src e ∉ Sc := by
        have hs : G.src e ∈ S := (Finset.mem_filter.mp hout).2.1
        simp [Sc, hs]
      dsimp [outFromVertex, G₂, contractOutside, sgn]
      simp [hout, hs_notSc]
    · have hout_not : e ∉ outCutEdges G S :=
        fun ho => Finset.disjoint_left.mp (disjoint_outCutEdges_inCutEdges G S) ho hin
      have hs_Sc : G.src e ∈ Sc := by
        have hs : G.src e ∉ S := (Finset.mem_filter.mp hin).2.1
        simp [Sc, hs]
      dsimp [outFromVertex, G₂, contractOutside, sgn]
      simp [hout_not, hs_Sc]
  set a₁ := -outFromVertex G₁ none φ₁ e₁'
  set a₂ := outFromVertex G₂ none φ₂ e₁''
  have ha₁_nz : a₁ ≠ 0 := by
    dsimp [a₁, outFromVertex]; split_ifs <;> simp [hφ₁_nz e₁']
  have ha₂_nz : a₂ ≠ 0 := by
    dsimp [a₂, outFromVertex]; split_ifs <;> simp [hφ₂_nz e₁'']
  rcases exists_unit_scale_zmod5' ha₁_nz ha₂_nz with ⟨c, hc_nz, hc_scale⟩
  let Ψ₁ : E → ZMod 5 := fun e =>
    if h : G.src e ∈ S ∨ G.dst e ∈ S then φ₁ ⟨e, h⟩ else 0
  let Ψ₂ : E → ZMod 5 := fun e =>
    if h : G.src e ∈ Sc ∨ G.dst e ∈ Sc then c * φ₂ ⟨e, h⟩ else 0
  have hΨ₁_agree : ∀ e : ContractOutEdges G S, Ψ₁ e.1 = φ₁ e := fun e => by simp [Ψ₁, e.2]
  have hΨ₂_agree : ∀ e : ContractOutEdges G Sc, Ψ₂ e.1 = c * φ₂ e := fun e => by simp [Ψ₂, e.2]
  have hsgn_cancel : ∀ {e : E} {x y : ZMod 5}, sgn e * x = sgn e * y → x = y := by
    intro e x y h
    have hsq : sgn e * sgn e = 1 := by dsimp [sgn]; split_ifs <;> decide
    calc
      x = (sgn e * sgn e) * x := by rw [hsq, one_mul]
      _ = sgn e * (sgn e * x) := by ring
      _ = sgn e * (sgn e * y) := by rw [h]
      _ = (sgn e * sgn e) * y := by ring
      _ = y := by rw [hsq, one_mul]
  have hmatch₁ : Ψ₂ e₁ = Ψ₁ e₁ := by
    have h1 : sgn e₁ * Ψ₁ e₁ = a₁ := by
      rw [hΨ₁_agree e₁']
      have := hout₁_eq e₁ he₁_cut
      change outFromVertex G₁ none φ₁ e₁' = -(sgn e₁ * φ₁ e₁') at this
      dsimp [a₁]; rw [this, neg_neg]
    have h2 : sgn e₁ * Ψ₂ e₁ = a₁ := by
      rw [hΨ₂_agree e₁'']
      have := hout₂_eq e₁ he₁_cut he₁_cut_Sc
      change outFromVertex G₂ none φ₂ e₁'' = sgn e₁ * φ₂ e₁'' at this
      calc
        sgn e₁ * (c * φ₂ e₁'') = c * (sgn e₁ * φ₂ e₁'') := by ring
        _ = c * a₂ := by dsimp [a₂]; rw [this]
        _ = a₁ := hc_scale
    exact hsgn_cancel (h2.trans h1.symm)
  have hmatch₂ : Ψ₂ e₂ = Ψ₁ e₂ := by
    have h1 : sgn e₂ * Ψ₁ e₂ = a₁ := by
      rw [hΨ₁_agree e₂']
      have := hout₁_eq e₂ he₂_cut
      change outFromVertex G₁ none φ₁ e₂' = -(sgn e₂ * φ₁ e₂') at this
      dsimp [a₁]; rw [horb₁_12, this, neg_neg]
    have h2 : sgn e₂ * Ψ₂ e₂ = a₁ := by
      rw [hΨ₂_agree e₂'']
      have := hout₂_eq e₂ he₂_cut he₂_cut_Sc
      change outFromVertex G₂ none φ₂ e₂'' = sgn e₂ * φ₂ e₂'' at this
      calc
        sgn e₂ * (c * φ₂ e₂'') = c * (sgn e₂ * φ₂ e₂'') := by ring
        _ = c * a₂ := by rw [← this, ← horb₂_12]
        _ = a₁ := hc_scale
    exact hsgn_cancel (h2.trans h1.symm)
  have hmatch₃ : Ψ₂ e₃ = Ψ₁ e₃ := by
    have h1 : sgn e₃ * Ψ₁ e₃ = 3 * a₁ := by
      rw [hΨ₁_agree e₃']
      have := hout₁_eq e₃ he₃_cut
      change outFromVertex G₁ none φ₁ e₃' = -(sgn e₃ * φ₁ e₃') at this
      dsimp [a₁]
      calc
        sgn e₃ * φ₁ e₃' = -outFromVertex G₁ none φ₁ e₃' := by rw [this, neg_neg]
        _ = -(3 * outFromVertex G₁ none φ₁ e₁') := by rw [horb₁_3]
        _ = 3 * (-outFromVertex G₁ none φ₁ e₁') := by ring
    have h2 : sgn e₃ * Ψ₂ e₃ = 3 * a₁ := by
      rw [hΨ₂_agree e₃'']
      have := hout₂_eq e₃ he₃_cut he₃_cut_Sc
      change outFromVertex G₂ none φ₂ e₃'' = sgn e₃ * φ₂ e₃'' at this
      calc
        sgn e₃ * (c * φ₂ e₃'') = c * (sgn e₃ * φ₂ e₃'') := by ring
        _ = c * (3 * a₂) := by dsimp [a₂]; rw [← this, horb₂_3]
        _ = 3 * (c * a₂) := by ring
        _ = 3 * a₁ := by rw [hc_scale]
    exact hsgn_cancel (h2.trans h1.symm)
  let φ : E → ZMod 5 := fun e =>
    if G.src e ∈ S ∨ G.dst e ∈ S then Ψ₁ e else Ψ₂ e
  have hφ_S : ∀ e : ContractOutEdges G S, φ e.1 = φ₁ e := fun e => by simp [φ, Ψ₁, e.2]
  have hφ_Sc : ∀ e : ContractOutEdges G Sc, φ e.1 = c * φ₂ e := by
    intro e
    by_cases hS_mem : G.src e.1 ∈ S ∨ G.dst e.1 ∈ S
    · have hcross : CrossesCut G S e.1 := by
        rcases hS_mem with hs | hd <;> rcases e.2 with hs' | hd'
        · exact False.elim ((Finset.mem_sdiff.mp hs').2 hs)
        · exact Or.inl ⟨hs, (Finset.mem_sdiff.mp hd').2⟩
        · exact Or.inr ⟨(Finset.mem_sdiff.mp hs').2, hd⟩
        · exact False.elim ((Finset.mem_sdiff.mp hd').2 hd)
      have hmem_cut : e.1 ∈ ({e₁, e₂, e₃} : Finset E) :=
        hcut_eq ▸ (mem_cutEdges_iff G S e.1).mpr hcross
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_cut
      dsimp [φ]
      simp only [hS_mem, ↓reduceIte]
      rcases hmem_cut with h1 | h2 | h3
      · rw [h1, ← hmatch₁]; simpa [h1] using hΨ₂_agree e
      · rw [h2, ← hmatch₂]; simpa [h2] using hΨ₂_agree e
      · rw [h3, ← hmatch₃]; simpa [h3] using hΨ₂_agree e
    · dsimp [φ]
      simp only [hS_mem, ↓reduceIte]
      exact hΨ₂_agree e
  refine ⟨φ, fun v => ?_, fun e => ?_⟩
  · by_cases hv : v ∈ S
    · rw [contractOutside_sum_dst_some G S φ φ₁ hφ_S hv,
        contractOutside_sum_src_some G S φ φ₁ hφ_S hv]
      exact hφ₁_circ (some ⟨v, hv⟩)
    · have hvSc : v ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [contractOutside_sum_dst_some G Sc φ (fun e => c * φ₂ e) hφ_Sc hvSc,
        contractOutside_sum_src_some G Sc φ (fun e => c * φ₂ e) hφ_Sc hvSc,
        ← Finset.mul_sum, ← Finset.mul_sum, hφ₂_circ (some ⟨v, hvSc⟩)]
  · by_cases hS_mem : G.src e ∈ S ∨ G.dst e ∈ S
    · dsimp [φ, Ψ₁]
      simp [hS_mem, hφ₁_nz ⟨e, hS_mem⟩]
    · have hSc_mem : G.src e ∈ Sc ∨ G.dst e ∈ Sc := by
        push Not at hS_mem
        exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS_mem.1⟩)
      have hmul_nz : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
      dsimp [φ, Ψ₂]
      simp only [hS_mem, ↓reduceIte, hSc_mem, ↓reduceDIte]
      exact hmul_nz c _ hc_nz (hφ₂_nz _)

/-- **Unconditional `3`-Edge-Cut Contraction Equivalence Theorem (`k = 5`)**:
on **any** finite oriented multigraph `G` and any `3`-edge cut `(cutEdges G S).card = 3`,
`G` admits a nowhere-zero integer `5`-flow if and only if both contractions
`contractOutside G S` and `contractOutside G (Finset.univ \ S)` admit nowhere-zero integer `5`-flows. -/
theorem hasNowhereZeroIntFlow_five_iff_threeEdgeCut_contractions
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V)
    (hcut3 : (cutEdges G S).card = 3) :
    HasNowhereZeroIntFlow G 5 ↔
      HasNowhereZeroIntFlow (contractOutside G S) 5 ∧
      HasNowhereZeroIntFlow (contractOutside G (Finset.univ \ S)) 5 := by
  constructor
  · intro h
    exact ⟨hasNowhereZeroIntFlow_contractOutside (by norm_num) S h,
      hasNowhereZeroIntFlow_contractOutside (by norm_num) (Finset.univ \ S) h⟩
  · rintro ⟨h1, h2⟩
    exact hasNowhereZeroIntFlow_five_of_threeEdgeCut_contractions G S hcut3 h1 h2

end TruthMines.TutteFiveFlowConjecture
