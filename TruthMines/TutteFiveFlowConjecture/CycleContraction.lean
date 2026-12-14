import TruthMines.TutteFiveFlowConjecture.GraphContraction

/-!
# General Induced `m`-Cycle Contraction (`2 ≤ m < k`) and `4`-Cycle `5`-Flow Reduction

Proves `hasNowhereZeroIntFlow_of_inducedCycle_contraction` for any chordless `m`-cycle (`2 ≤ m < k`)
by pigeonhole flow avoidance over `ZMod k`, yielding `hasNowhereZeroIntFlow_five_of_fourCycle_contraction`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Induced-Cycle Contraction Theorem (`2 ≤ m < k`) and 3- and 4-Cycle Corollaries -/

/-- **General Induced-Cycle Contraction Theorem (`2 ≤ m < k`)**:
if `C = {v 0, …, v (m - 1)}` (`2 ≤ m`) induces a chordless `m`-cycle in `G` (every edge with both
endpoints in `C` is one of the `m` cycle edges `cEdge j` between `v j` and `v (j + 1)`), `m < k`,
and `contractOutside G (Finset.univ \ C)` admits a nowhere-zero integer `k`-flow, then `G` admits a
nowhere-zero integer `k`-flow. -/
theorem hasNowhereZeroIntFlow_of_inducedCycle_contraction
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {m k : ℕ} [NeZero m] (hm : 2 ≤ m) (hmk : m < k)
    (v : ZMod m → V) (hv_inj : Function.Injective v)
    (cEdge : ZMod m → E) (he_inj : Function.Injective cEdge)
    (hcycle : ∀ j : ZMod m,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j))
    (hinduced : ∀ e : E,
      G.src e ∈ Finset.univ.image v → G.dst e ∈ Finset.univ.image v →
      ∃ j : ZMod m, cEdge j = e)
    (hcontr : HasNowhereZeroIntFlow
      (contractOutside G (Finset.univ \ Finset.univ.image v)) k) :
    HasNowhereZeroIntFlow G k := by
  have : NeZero k := ⟨by omega⟩
  have hk2 : 2 ≤ k := by omega
  let C : Finset V := Finset.univ.image v
  let T : Finset V := Finset.univ \ C
  rw [hasNowhereZeroIntFlow_iff_zmod G hk2]
  rw [hasNowhereZeroIntFlow_iff_zmod (contractOutside G T) hk2] at hcontr
  rcases hcontr with ⟨φ', hφ'_circ, hφ'_nz⟩
  let Ψ' : E → ZMod k := fun e =>
    if hT : G.src e ∈ T ∨ G.dst e ∈ T then φ' ⟨e, hT⟩ else 0
  have hΨ'_agree : ∀ e : ContractOutEdges G T, Ψ' e.1 = φ' e := by
    intro e; simp [Ψ', e.2]
  let E_ext : Finset E := Finset.univ.filter (fun e => G.src e ∈ T ∨ G.dst e ∈ T)
  let E_int : Finset E := Finset.univ.image cEdge
  have hcEdge_in_C : ∀ j : ZMod m, G.src (cEdge j) ∈ C ∧ G.dst (cEdge j) ∈ C := by
    intro j
    rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact ⟨hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ j),
        hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ (j + 1))⟩
    · exact ⟨hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ (j + 1)),
        hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)⟩
  have hcEdge_not_T : ∀ j : ZMod m, ¬ (G.src (cEdge j) ∈ T ∨ G.dst (cEdge j) ∈ T) := by
    intro j hT
    rcases hcEdge_in_C j with ⟨hsC, hdC⟩
    rcases hT with hsT | hdT
    · exact (Finset.mem_sdiff.mp hsT).2 hsC
    · exact (Finset.mem_sdiff.mp hdT).2 hdC
  have hdisj_ext_int : Disjoint E_ext E_int := by
    rw [Finset.disjoint_left]
    intro e he_ext he_int
    rw [Finset.mem_filter] at he_ext
    rw [Finset.mem_image] at he_int
    rcases he_int with ⟨j, _, rfl⟩
    exact hcEdge_not_T j he_ext.2
  have hunion_ext_int : E_ext ∪ E_int = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hT : G.src e ∈ T ∨ G.dst e ∈ T
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hT⟩)
    · refine Or.inr ?_
      have hsC : G.src e ∈ C := by
        by_contra h
        exact hT (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
      have hdC : G.dst e ∈ C := by
        by_contra h
        exact hT (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
      rcases hinduced e hsC hdC with ⟨j, rfl⟩
      exact Finset.mem_image_of_mem cEdge (Finset.mem_univ j)
  let d : ZMod m → ZMod k := fun i =>
    ∑ e ∈ E_ext,
      ((if G.dst e = v i then Ψ' e else 0) - (if G.src e = v i then Ψ' e else 0))
  have hd_sum_zero : ∑ i : ZMod m, d i = 0 := by
    dsimp [d]
    rw [Finset.sum_comm]
    have hsum_v : ∀ (ep : E → V) (e : E),
        (∑ i : ZMod m, if ep e = v i then Ψ' e else 0) =
        (if ep e ∈ C then Ψ' e else 0) := by
      intro ep e
      by_cases hmem : ep e ∈ C
      · simp only [hmem, ↓reduceIte]
        have hmem' : ep e ∈ Finset.univ.image v := hmem
        rw [Finset.mem_image] at hmem'
        rcases hmem' with ⟨i₀, _, hi₀⟩
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hne
          have hne_v : ep e ≠ v i := fun h => hne (hv_inj (hi₀.trans h)).symm
          simp [hne_v]
        · intro hn; exact False.elim (hn (Finset.mem_univ i₀))
      · simp only [hmem, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne_v : ep e ≠ v i :=
          fun h => hmem (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
        simp [hne_v]
    have hterm : ∀ e ∈ E_ext,
        (∑ i : ZMod m,
          ((if G.dst e = v i then Ψ' e else 0) - (if G.src e = v i then Ψ' e else 0))) =
        (if e ∈ outCutEdges G T then Ψ' e else 0) -
        (if e ∈ inCutEdges G T then Ψ' e else 0) := by
      intro e he
      rw [Finset.sum_sub_distrib, hsum_v G.dst e, hsum_v G.src e]
      rw [Finset.mem_filter] at he
      rcases he with ⟨_, hT_ep⟩
      have hout_iff : e ∈ outCutEdges G T ↔ G.dst e ∈ C := by
        rw [outCutEdges, Finset.mem_filter]
        constructor
        · intro h
          by_contra hdC
          exact h.2.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdC⟩)
        · intro hdC
          have hd_not_T : G.dst e ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hdC
          exact ⟨Finset.mem_univ _, hT_ep.resolve_right hd_not_T, hd_not_T⟩
      have hin_iff : e ∈ inCutEdges G T ↔ G.src e ∈ C := by
        rw [inCutEdges, Finset.mem_filter]
        constructor
        · intro h
          by_contra hsC
          exact h.2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsC⟩)
        · intro hsC
          have hs_not_T : G.src e ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hsC
          exact ⟨Finset.mem_univ _, hs_not_T, hT_ep.resolve_left hs_not_T⟩
      by_cases hdC : G.dst e ∈ C <;> by_cases hsC : G.src e ∈ C <;>
        simp [hout_iff, hin_iff, hdC, hsC]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hout_sub : outCutEdges G T ⊆ E_ext := by
      intro e he
      rw [outCutEdges, Finset.mem_filter] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl he.2.1⟩
    have hin_sub : inCutEdges G T ⊆ E_ext := by
      intro e he
      rw [inCutEdges, Finset.mem_filter] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr he.2.2⟩
    have hL : ∑ x ∈ E_ext, (if x ∈ outCutEdges G T then Ψ' x else 0) =
        ∑ x ∈ outCutEdges G T, Ψ' x := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hout_sub]
    have hR : ∑ x ∈ E_ext, (if x ∈ inCutEdges G T then Ψ' x else 0) =
        ∑ x ∈ inCutEdges G T, Ψ' x := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hin_sub]
    rw [hL, hR,
      contractOutside_sum_dst_none G T Ψ' φ' hΨ'_agree,
      contractOutside_sum_src_none G T Ψ' φ' hΨ'_agree]
    exact sub_eq_zero.mpr (hφ'_circ none)
  let P : ZMod m → ZMod k := fun j => ∑ r ∈ Finset.range j.val, d (r : ZMod m)
  have hP_step : ∀ j : ZMod m, P (j + 1) = P j + d j := by
    intro j
    have hj_lt : j.val < m := ZMod.val_lt j
    have hj_cast : ((j.val : ℕ) : ZMod m) = j := ZMod.natCast_zmod_val j
    by_cases hlt : j.val + 1 < m
    · have hval_succ : (j + 1).val = j.val + 1 := by
        have h1 : j + 1 = ((j.val + 1 : ℕ) : ZMod m) := by
          push_cast; rw [hj_cast]
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      dsimp [P]
      rw [hval_succ, Finset.sum_range_succ, hj_cast]
    · have heq_m : j.val + 1 = m := by omega
      have hj1_zero : j + 1 = 0 := by
        have h1 : j + 1 = ((j.val + 1 : ℕ) : ZMod m) := by
          push_cast; rw [hj_cast]
        rw [h1, heq_m, ZMod.natCast_self]
      have hP0 : P (j + 1) = 0 := by
        rw [hj1_zero]; simp [P]
      have hrange_m : ∑ r ∈ Finset.range m, d (r : ZMod m) = ∑ i : ZMod m, d i := by
        refine Finset.sum_bij (fun (r : ℕ) _ => (r : ZMod m))
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ h => ?_)
          (fun i _ => ⟨i.val, Finset.mem_range.mpr (ZMod.val_lt i), ZMod.natCast_zmod_val i⟩)
          (fun _ _ => rfl)
        rw [Finset.mem_range] at hr₁ hr₂
        have hv := congrArg ZMod.val h
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] using hv
      rw [hP0]
      dsimp [P]
      have hsum_succ :
          (∑ r ∈ Finset.range j.val, d (r : ZMod m)) + d j =
          ∑ r ∈ Finset.range m, d (r : ZMod m) := by
        calc
          (∑ r ∈ Finset.range j.val, d (r : ZMod m)) + d j
            = (∑ r ∈ Finset.range j.val, d (r : ZMod m)) + d ((j.val : ℕ) : ZMod m) := by
                rw [hj_cast]
          _ = ∑ r ∈ Finset.range (j.val + 1), d (r : ZMod m) :=
                (Finset.sum_range_succ _ j.val).symm
          _ = ∑ r ∈ Finset.range m, d (r : ZMod m) := by
                congr 1
                exact congrArg Finset.range heq_m
      rw [hsum_succ, hrange_m, hd_sum_zero]
  let forb : Finset (ZMod k) := Finset.univ.image (fun j : ZMod m => -P (j + 1))
  have hforb_card : forb.card < (Finset.univ : Finset (ZMod k)).card := by
    have hle : forb.card ≤ m := by
      calc
        forb.card ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_image_le
        _ = m := by simp [ZMod.card]
    have hcard_k : (Finset.univ : Finset (ZMod k)).card = k := by simp [ZMod.card]
    rw [hcard_k]
    exact lt_of_le_of_lt hle hmk
  have hex_x : ∃ x : ZMod k, x ∉ forb := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (ZMod k)) ⊆ forb := fun x _ => hall x
    exact not_le_of_gt hforb_card (Finset.card_le_card hsub)
  rcases hex_x with ⟨x, hx_not⟩
  let y : ZMod m → ZMod k := fun j => x + P (j + 1)
  have hy_nz : ∀ j : ZMod m, y j ≠ 0 := by
    intro j h0
    apply hx_not
    rw [Finset.mem_image]
    exact ⟨j, Finset.mem_univ j, (eq_neg_of_add_eq_zero_left h0).symm⟩
  have hone_ne_zero : (1 : ZMod m) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    have h1 : (1 : ZMod m).val = 1 := by
      have : (1 : ZMod m) = ((1 : ℕ) : ZMod m) := by simp
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp [h1] at hv
  let valC : ZMod m → ZMod k := fun j =>
    if G.src (cEdge j) = v j then y j else -y j
  let φ : E → ZMod k := fun e =>
    if hT : G.src e ∈ T ∨ G.dst e ∈ T then
      φ' ⟨e, hT⟩
    else
      valC (Classical.choose (hinduced e
        (by
          by_contra h
          exact hT (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)))
        (by
          by_contra h
          exact hT (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)))))
  have hφ_ext : ∀ e : ContractOutEdges G T, φ e.1 = φ' e := by
    intro e; simp [φ, e.2]
  have hφ_cEdge : ∀ j : ZMod m, φ (cEdge j) = valC j := by
    intro j
    have hnT := hcEdge_not_T j
    dsimp [φ]
    simp only [hnT, ↓reduceDIte]
    rcases hcEdge_in_C j with ⟨hsC, hdC⟩
    have hch := Classical.choose_spec (hinduced (cEdge j) hsC hdC)
    rw [he_inj hch]
  refine ⟨φ, fun w => ?_, fun e => ?_⟩
  · by_cases hw : w ∈ T
    · rw [contractOutside_sum_dst_some G T φ φ' hφ_ext hw,
        contractOutside_sum_src_some G T φ φ' hφ_ext hw]
      exact hφ'_circ (some ⟨w, hw⟩)
    · have hwC : w ∈ Finset.univ.image v := by
        by_contra hnot
        exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
      rw [Finset.mem_image] at hwC
      rcases hwC with ⟨i, _, rfl⟩
      apply sub_eq_zero.mp
      have hnet_split :
          (∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v i), φ e) -
          (∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v i), φ e) =
          ∑ e : E, ((if G.dst e = v i then φ e else 0) - (if G.src e = v i then φ e else 0)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]
      rw [hnet_split, ← hunion_ext_int, Finset.sum_union hdisj_ext_int]
      have hext_eq :
          (∑ e ∈ E_ext,
            ((if G.dst e = v i then φ e else 0) - (if G.src e = v i then φ e else 0))) = d i := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hT_e := (Finset.mem_filter.mp he).2
        have h1 : φ e = Ψ' e := by simp [φ, Ψ', hT_e]
        rw [h1]
      have hint_eq :
          (∑ e ∈ E_int,
            ((if G.dst e = v i then φ e else 0) - (if G.src e = v i then φ e else 0))) = -d i := by
        dsimp [E_int]
        rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
        have hterm_j : ∀ j : ZMod m,
            ((if G.dst (cEdge j) = v i then φ (cEdge j) else 0) -
             (if G.src (cEdge j) = v i then φ (cEdge j) else 0)) =
            (if j + 1 = i then y j else 0) - (if j = i then y j else 0) := by
          intro j
          rw [hφ_cEdge j]
          have hv_succ_ne : v (j + 1) ≠ v j := by
            intro h
            have hj_eq := hv_inj h
            have : (1 : ZMod m) = 0 := by
              have h' : j + 1 - j = j - j := congrArg (fun z => z - j) hj_eq
              simpa using h'
            exact hone_ne_zero this
          have hdst_iff : ∀ k₁ : ZMod m, v k₁ = v i ↔ k₁ = i :=
            fun k₁ => ⟨fun h => hv_inj h, fun h => h ▸ rfl⟩
          rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · have hval : valC j = y j := by simp [valC, hs]
            rw [hval, hs, hd]
            simp only [hdst_iff]
          · have hval : valC j = -y j := by simp [valC, hs, hv_succ_ne]
            rw [hval, hs, hd]
            simp only [hdst_iff]
            by_cases h1 : j + 1 = i <;> by_cases h2 : j = i <;> simp [h1, h2, hone_ne_zero]
        rw [Finset.sum_congr rfl (fun j _ => hterm_j j), Finset.sum_sub_distrib]
        have hsum_left : ∑ j : ZMod m, (if j + 1 = i then y j else 0) = y (i - 1) := by
          rw [Finset.sum_eq_single (i - 1)]
          · simp
          · intro j _ hne
            have hne' : j + 1 ≠ i := fun h => hne (by rw [← h]; ring)
            simp [hne']
          · intro hn; exact False.elim (hn (Finset.mem_univ _))
        have hsum_right : ∑ j : ZMod m, (if j = i then y j else 0) = y i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; simp [hne]
          · intro hn; exact False.elim (hn (Finset.mem_univ _))
        rw [hsum_left, hsum_right]
        dsimp [y]
        have hsub1 : i - 1 + 1 = i := by ring
        rw [hsub1, hP_step i]
        ring
      rw [hext_eq, hint_eq, add_neg_cancel]
  · by_cases hT : G.src e ∈ T ∨ G.dst e ∈ T
    · dsimp [φ]
      simp [hT, hφ'_nz ⟨e, hT⟩]
    · dsimp [φ]
      simp only [hT, ↓reduceDIte]
      set j₀ := Classical.choose (hinduced e
        (by
          by_contra h
          exact hT (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)))
        (by
          by_contra h
          exact hT (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))))
      dsimp [valC]
      split_ifs
      · exact hy_nz j₀
      · exact neg_ne_zero.mpr (hy_nz j₀)

/-- **Chordless `4`-Cycle Contraction Theorem for Nowhere-Zero `5`-Flows (`|𝔽₅| = 5 > 4`)**:
contracting any induced `4`-cycle `C` of `G` (`contractOutside G (Finset.univ \ C)`) preserves
bridgelessness (`isBridgeless_contractOutside`), reduces vertex count by `3` and edge count by `4`,
and lifts every nowhere-zero integer `5`-flow on the contraction back to `G`. -/
theorem hasNowhereZeroIntFlow_five_of_fourCycle_contraction
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E)
    (v : ZMod 4 → V) (hv_inj : Function.Injective v)
    (cEdge : ZMod 4 → E) (he_inj : Function.Injective cEdge)
    (hcycle : ∀ j : ZMod 4,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j))
    (hinduced : ∀ e : E,
      G.src e ∈ Finset.univ.image v → G.dst e ∈ Finset.univ.image v →
      ∃ j : ZMod 4, cEdge j = e)
    (hcontr : HasNowhereZeroIntFlow
      (contractOutside G (Finset.univ \ Finset.univ.image v)) 5) :
    HasNowhereZeroIntFlow G 5 :=
  hasNowhereZeroIntFlow_of_inducedCycle_contraction G (by norm_num) (by norm_num)
    v hv_inj cEdge he_inj hcycle hinduced hcontr

end TruthMines.TutteFiveFlowConjecture
