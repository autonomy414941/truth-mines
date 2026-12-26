module

public import TruthMines.Results.B2AffineCorrelation26n.Case4Splitting

@[expose] public section

/-!
# `Lemma 3AN.2` — Case `5.1` (`B = C'`) and Case `5.2.1` (At Least One `AND` Second Gate)

This module proves:
1. `extractSecondReader`: exact 2-reader decomposition `C.readersOf (.var v) = {A.id, B.id}` for any
   `2`-variable `v` read by `A`.
2. `twoConstGates_branch_drop`: whenever fixing `xi ← b` (`C.varDeg xi = 2`) makes two distinct
   gates `G₁, G₂ ∈ C.gates` (`G₁.reads (.gate G₂.id) = 0`) collapse to constants, and
   `¬ (C.readersOf (.gate G₁.id) = {G₂.id} ∧ C.outdeg (.gate G₂.id) = 1)`, there is a post-folding
   DAG `D_hi` achieving measure drop `≥ 48/5 = 9.6`.
3. `case5_1_plan` and `case5_2_1_left_and_plan`: certified pure-affine `8.6`-gain `SplitPlan` for
   `Subcases 5.1.1`, `5.1.2`, and `5.2.1` (including the 3-gate nonlinear gadget `A → B → C'`
   resolved by `xi ← xj ⊕ c`).
-/

namespace TruthMines.Results.B2AffineCorrelation26n

open Classical

/-! ### Exact 2-Reader Extraction for `2`-Variables -/

lemma zmod2_mul_self (u : ZMod 2) : u * u = u := by
  rcases zmod2_cases u with rfl | rfl <;> decide

lemma zmod2_mul_add_one_self (u : ZMod 2) : (u + 1) * u = 0 := by
  rcases zmod2_cases u with rfl | rfl <;> decide

/-- Given a normalized DAG `C`, a `2`-variable `v` (`C.varDeg v = 2`), and a gate `A ∈ C.gates`
with `A.reads (.var v) = 1`, extract `v`'s unique second reader `B ∈ C.gates` (`B.id ≠ A.id`,
`B.reads (.var v) = 1`, `C.readersOf (.var v) = {A.id, B.id}`). -/
lemma extractSecondReader {n : ℕ} {C : B2Dag n} (hWF : C.WF) (hnorm : C.normStep = none)
    {v : Fin n} (hdeg2 : C.varDeg v = 2)
    {A : GateNode n} (hA_mem : A ∈ C.gates) (hA_rv : A.reads (.var v) = 1) :
    ∃ B ∈ C.gates,
      B.id ≠ A.id ∧
      B.reads (.var v) = 1 ∧
      C.readersOf (.var v) = ({A.id, B.id} : Finset ℕ) ∧
      ∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ B.id → g.reads (.var v) = 0 := by
  have hcard : (C.readersOf (.var v)).card = 2 :=
    (C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.var v)).trans hdeg2
  have hA_in : A.id ∈ C.readersOf (.var v) := by
    simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨A, ⟨hA_mem, by omega⟩, rfl⟩
  have hne_er : ((C.readersOf (.var v)).erase A.id).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := Finset.card_erase_add_one hA_in
    rw [hemp, Finset.card_empty] at hc; omega
  obtain ⟨bid, hbid⟩ := hne_er
  obtain ⟨hbid_ne, hbid_in⟩ := Finset.mem_erase.mp hbid
  have hmem_b := hbid_in
  simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hmem_b
  obtain ⟨B, ⟨hB_mem, hB_ge1⟩, hB_id⟩ := hmem_b
  subst hB_id
  have hB_le1 : B.reads (.var v) ≤ 1 := C.reads_le_one_of_norm hnorm hB_mem (.var v)
  have hB_rv : B.reads (.var v) = 1 := by omega
  have hpair_sub : ({A.id, B.id} : Finset ℕ) ⊆ C.readersOf (.var v) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact hA_in
    · rw [Finset.mem_singleton.mp hxb]; exact hbid_in
  have hpair_card : ({A.id, B.id} : Finset ℕ).card = 2 := Finset.card_pair hbid_ne.symm
  have hset_eq : C.readersOf (.var v) = ({A.id, B.id} : Finset ℕ) :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by omega)).symm
  refine ⟨B, hB_mem, hbid_ne, hB_rv, hset_eq, ?_⟩
  intro g hg_mem hneA hneB
  by_contra hpos
  have h1 : 1 ≤ g.reads (.var v) := Nat.pos_of_ne_zero hpos
  have hgin : g.id ∈ C.readersOf (.var v) := by
    simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨g, ⟨hg_mem, h1⟩, rfl⟩
  rw [hset_eq] at hgin
  simp [hneA, hneB] at hgin

/-! ### Reusable Multi-Consumer Measure Drop When Two Gates Collapse to Constants -/

/-- Whenever fixing `xi ← b` (`C.varDeg xi = 2`) makes `G₁, G₂ ∈ C.gates` (`G₁.id ≠ G₂.id`,
`G₁.reads (.gate G₂.id) = 0`) collapse to constants `c₁, c₂` (with `G₁` folded first, then `G₂`),
and `¬ (C.readersOf (.gate G₁.id) = {G₂.id} ∧ C.outdeg (.gate G₂.id) = 1)`, there is a valid
post-folding DAG `D_hi` achieving measure drop `≥ 48/5 = 9.6`. -/
theorem twoConstGates_branch_drop {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true)
    {xi : Fin n} (hxi_deg2 : C.varDeg xi = 2) (b : ZMod 2)
    {G₁ G₂ : GateNode n} (hG₁_mem : G₁ ∈ C.gates) (hG₂_mem : G₂ ∈ C.gates)
    (hne12 : G₁.id ≠ G₂.id)
    (hG₁_no_G₂ : G₁.reads (.gate G₂.id) = 0)
    (c₁ c₂ : ZMod 2)
    (hev₁ : ∀ x : Fin n → ZMod 2,
      B2Dag.evalBase x (C.substAffine ⟨xi, ∅, b⟩).gates (.gate G₁.id) = c₁)
    (hev₂ : ∀ x : Fin n → ZMod 2,
      B2Dag.evalBase x ((C.substAffine ⟨xi, ∅, b⟩).foldGate G₁.id (.const c₁)).gates
        (.gate G₂.id) = c₂)
    (hnot_chain11 : ¬ (C.readersOf (.gate G₁.id) = ({G₂.id} : Finset ℕ) ∧
      C.outdeg (.gate G₂.id) = 1)) :
    ∃ D_hi : B2Dag n,
      D_hi.WF ∧
      D_hi.usedVars ⊆ C.usedVars \ {xi} ∧
      (∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b).Sat x → D_hi.eval x = C.eval x) ∧
      (D_hi.isNontrivial = true →
        (∃ gid : ℕ, D_hi.out.reads (.gate gid) = 1) →
        (48 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D_hi.gates.length : ℝ)) +
          ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight (D_hi.varDeg v)))) := by
  let C₁ := C.substAffine ⟨xi, ∅, b⟩
  obtain ⟨hWF₁, hC₁_gates, hids₁, hlen₁, hxi0₁, hv_other₁, _, _, _, _⟩ :=
    substBit_props hWF hnorm xi b
  have hG₁_C₁ : G₁.id ∈ gateIds C₁.gates := hids₁.symm ▸ mem_gateIds_iff.mpr ⟨G₁, hG₁_mem, rfl⟩
  let D_a := C₁.foldGate G₁.id (.const c₁)
  obtain ⟨hWF_Da, hlen_Da, heval_Da_at⟩ := C₁.foldGate_const_wf_and_eval_at hWF₁ hG₁_C₁ c₁
  have hG₂_Da : G₂.id ∈ gateIds D_a.gates := by
    change G₂.id ∈ gateIds (foldGateList G₁.id (.const c₁) C₁.gates)
    rw [gateIds_foldGateList G₁.id (.const c₁) hWF₁.1]
    exact Finset.mem_erase.mpr ⟨hne12.symm, hids₁.symm ▸ mem_gateIds_iff.mpr ⟨G₂, hG₂_mem, rfl⟩⟩
  let D₀ := D_a.foldGate G₂.id (.const c₂)
  obtain ⟨hWF₀, hlen₀, heval₀_at⟩ := D_a.foldGate_const_wf_and_eval_at hWF_Da hG₂_Da c₂
  have heval₀ : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b).Sat x → D₀.eval x = C.eval x :=
    fun x hsat => (heval₀_at (hev₂ x)).trans
      ((heval_Da_at (hev₁ x)).trans (C.substAffine_eval hWF ⟨xi, ∅, b⟩ hsat))
  obtain ⟨g₁_c, hg₁_c_mem, hg₁_c_id⟩ := mem_gateIds_iff.mp hG₁_C₁
  obtain ⟨rest₁_c, hf₁_c⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁.1 hg₁_c_mem
  rw [hg₁_c_id] at hf₁_c
  obtain ⟨g₂_d, hg₂_d_mem, hg₂_d_id⟩ := mem_gateIds_iff.mp hG₂_Da
  obtain ⟨rest₂_d, hf₂_d⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_Da.1 hg₂_d_mem
  rw [hg₂_d_id] at hf₂_d
  have hused₀ : D₀.usedVars ⊆ C.usedVars \ {xi} := by
    have h1 : D₀.usedVars ⊆ D_a.usedVars :=
      D_a.foldGate_usedVars_subset hWF_Da hf₂_d fun v hv => by simp [Wire.reads] at hv
    have h2 : D_a.usedVars ⊆ C₁.usedVars :=
      C₁.foldGate_usedVars_subset hWF₁ hf₁_c fun v hv => by simp [Wire.reads] at hv
    have h3 : C₁.usedVars ⊆ C.usedVars \ {xi} := by
      have h := C.substAffine_usedVars_subset (eq := ⟨xi, ∅, b⟩) (Finset.notMem_empty xi)
      simpa using h
    exact Finset.Subset.trans h1 (Finset.Subset.trans h2 h3)
  have hlen_D₀ : D₀.gates.length + 2 = C.gates.length := by
    change D₀.gates.length + 1 = D_a.gates.length at hlen₀
    change D_a.gates.length + 1 = C₁.gates.length at hlen_Da
    have hl₁ : C₁.gates.length = C.gates.length := hlen₁
    omega
  have hw_C_D₀ :
      (6 : ℝ) ≤ (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (D₀.varDeg v)) := by
    have hD₀_le_C₁ : ∀ v : Fin n, D₀.varDeg v ≤ C₁.varDeg v := by
      intro v
      have ho2 := D_a.foldGate_outdeg hWF_Da (.const c₂) hf₂_d (r := .var v)
        (by intro hc; cases hc)
      have ho1 := C₁.foldGate_outdeg hWF₁ (.const c₁) hf₁_c (r := .var v)
        (by intro hc; cases hc)
      have hw2 : (Wire.const c₂ : Wire n).reads (.var v) = 0 := rfl
      have hw1 : (Wire.const c₁ : Wire n).reads (.var v) = 0 := rfl
      rw [hw2, Nat.mul_zero, add_zero] at ho2
      rw [hw1, Nat.mul_zero, add_zero] at ho1
      change D₀.varDeg v + g₂_d.reads (.var v) = D_a.varDeg v at ho2
      change D_a.varDeg v + g₁_c.reads (.var v) = C₁.varDeg v at ho1
      omega
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xi)]
    have hxi0 : D₀.varDeg xi = 0 := by have := hD₀_le_C₁ xi; have h0 : C₁.varDeg xi = 0 := hxi0₁; omega
    have h1 : B2Dag.varWeight (C.varDeg xi) - B2Dag.varWeight (D₀.varDeg xi) = 6 := by
      rw [hxi_deg2, hxi0]; simp [B2Dag.varWeight]
    have h2 : 0 ≤ ((Finset.univ.erase xi).sum fun v =>
        B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₀.varDeg v)) := by
      refine Finset.sum_nonneg fun v hv => ?_
      have hvne := (Finset.mem_erase.mp hv).1
      have hle : D₀.varDeg v ≤ C.varDeg v := by
        rw [← hv_other₁ v hvne]; exact hD₀_le_C₁ v
      linarith [B2Dag.varWeight_mono hle]
    linarith
  by_cases hout12 : C.out.reads (.gate G₁.id) = 1 ∨ C.out.reads (.gate G₂.id) = 1
  · refine ⟨D₀, hWF₀, hused₀, heval₀, fun _ ⟨gid, hrg⟩ => ?_⟩
    rcases hout12 with ho1 | ho2
    · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt ho1
      have hout_D₀ : D₀.out = .const (c₁ + c_out) := by
        change ((C₁.out.substGate G₁.id (.const c₁)).substGate G₂.id (.const c₂)) = _
        dsimp [C₁]
        simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
          Wire.addConst, Wire.substVar, Wire.substGate]
      rw [hout_D₀] at hrg; simp [Wire.reads] at hrg
    · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt ho2
      have hne21 : G₂.id ≠ G₁.id := hne12.symm
      have hout_D₀ : D₀.out = .const (c₂ + c_out) := by
        change ((C₁.out.substGate G₁.id (.const c₁)).substGate G₂.id (.const c₂)) = _
        dsimp [C₁]
        simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
          Wire.addConst, Wire.substVar, Wire.substGate, hne21]
      rw [hout_D₀] at hrg; simp [Wire.reads] at hrg
  · push Not at hout12
    have hout_G1_0 : C.out.reads (.gate G₁.id) = 0 := by
      have hle : C.out.reads (.gate G₁.id) ≤ 1 := by
        cases C.out with
        | const _ => simp [Wire.reads]
        | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
      omega
    have hout_G2_0 : C.out.reads (.gate G₂.id) = 0 := by
      have hle : C.out.reads (.gate G₂.id) ≤ 1 := by
        cases C.out with
        | const _ => simp [Wire.reads]
        | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
      omega
    have hd1_pos : 1 ≤ C.outdeg (.gate G₁.id) := by
      have hal := C.gate_alive_of_norm hnorm hG₁_mem; omega
    have hd2_pos : 1 ≤ C.outdeg (.gate G₂.id) := by
      have hal := C.gate_alive_of_norm hnorm hG₂_mem; omega
    let R₁ := C.readersOf (.gate G₁.id)
    let R₂ := C.readersOf (.gate G₂.id)
    let U : Finset ℕ := (R₁ ∪ R₂) \ ({G₁.id, G₂.id} : Finset ℕ)
    have hU_survives : ∀ uid ∈ U,
        ∃ g₀ ∈ D₀.gates, g₀.id = uid ∧ hasConstInput g₀ ∧
          ∃ g ∈ C.gates, g.id = uid ∧
            g₀ = ((g.substVar xi (.const b)).substGate G₁.id (.const c₁)).substGate
              G₂.id (.const c₂) := by
      intro uid huid
      obtain ⟨huid_union, huid_not12⟩ := Finset.mem_sdiff.mp huid
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huid_not12
      obtain ⟨huid_ne1, huid_ne2⟩ := huid_not12
      have hex_g : ∃ g ∈ C.gates, g.id = uid ∧ (1 ≤ g.reads (.gate G₁.id) ∨ 1 ≤ g.reads (.gate G₂.id)) := by
        rcases Finset.mem_union.mp huid_union with h1 | h2
        · simp only [R₁, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at h1
          obtain ⟨g, ⟨hg_mem, hgr⟩, hgid⟩ := h1
          exact ⟨g, hg_mem, hgid, Or.inl hgr⟩
        · simp only [R₂, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at h2
          obtain ⟨g, ⟨hg_mem, hgr⟩, hgid⟩ := h2
          exact ⟨g, hg_mem, hgid, Or.inr hgr⟩
      obtain ⟨g, hg_mem, hg_id, hgr12⟩ := hex_g
      let g_c1 := g.substVar xi (.const b)
      have hg_c1_mem : g_c1 ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hg_mem
      let g_da := g_c1.substGate G₁.id (.const c₁)
      have hg_da_mem : g_da ∈ D_a.gates :=
        mem_foldGateList_of_ne (.const c₁) hWF₁.1 hg_c1_mem (hg_id ▸ huid_ne1)
      let g₀ := g_da.substGate G₂.id (.const c₂)
      have hg₀_mem : g₀ ∈ D₀.gates :=
        mem_foldGateList_of_ne (.const c₂) hWF_Da.1 hg_da_mem (hg_id ▸ huid_ne2)
      obtain ⟨q₁, n₁, q₂, n₂, hi1, hi2, _, hraw⟩ := C.gate_lit_inputs_of_norm hnorm hg_mem
      have hg₀_const : hasConstInput g₀ := by
        rcases hgr12 with hr1 | hr2
        · have h := hraw (.gate G₁.id)
          by_cases hq1 : q₁ = .gate G₁.id
          · exact Or.inl ⟨c₁ + n₁, by simp [g₀, g_da, g_c1, GateNode.substVar, GateNode.substGate,
              hi1, hq1, Wire.substVar, Wire.substGate, Wire.addConst]⟩
          · have hq2 : q₂ = .gate G₁.id := by
              by_cases h2 : q₂ = .gate G₁.id; exact h2; simp [hq1, h2] at h; omega
            exact Or.inr ⟨c₁ + n₂, by simp [g₀, g_da, g_c1, GateNode.substVar, GateNode.substGate,
              hi2, hq2, Wire.substVar, Wire.substGate, Wire.addConst]⟩
        · have h := hraw (.gate G₂.id)
          have hne_21 : G₂.id ≠ G₁.id := hne12.symm
          by_cases hq1 : q₁ = .gate G₂.id
          · exact Or.inl ⟨c₂ + n₁, by simp [g₀, g_da, g_c1, GateNode.substVar, GateNode.substGate,
              hi1, hq1, hne_21, Wire.substVar, Wire.substGate, Wire.addConst]⟩
          · have hq2 : q₂ = .gate G₂.id := by
              by_cases h2 : q₂ = .gate G₂.id; exact h2; simp [hq1, h2] at h; omega
            exact Or.inr ⟨c₂ + n₂, by simp [g₀, g_da, g_c1, GateNode.substVar, GateNode.substGate,
              hi2, hq2, hne_21, Wire.substVar, Wire.substGate, Wire.addConst]⟩
      exact ⟨g₀, hg₀_mem, hg_id, hg₀_const, g, hg_mem, hg_id, rfl⟩
    have hR₂_sub_U : R₂ ⊆ U := by
      obtain ⟨restG₂, hfG₂⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hG₂_mem
      have hsub2 := readersOf_gate_subset_aboveIds hWF hfG₂
      intro uid huid
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ huid, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, fun hc => (Finset.mem_sdiff.mp (hsub2 huid)).2 (hc ▸ Finset.mem_insert_self _ _)⟩
      intro hc
      simp only [R₂, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at huid
      obtain ⟨g, ⟨hg_mem, hgr⟩, hgid⟩ := huid
      have heq := gate_eq_of_mem_wf hWF.1 hg_mem hG₁_mem (hgid.trans hc)
      subst heq; omega
    have hR₂_card : R₂.card = C.outdeg (.gate G₂.id) :=
      C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate G₂.id)
    have hU_pos : 1 ≤ U.card := by
      have hle := Finset.card_le_card hR₂_sub_U; omega
    by_cases hU_ge2 : 2 ≤ U.card
    · obtain ⟨u₁, hu₁_U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      have hne_er : (U.erase u₁).Nonempty := by
        have hc := Finset.card_erase_add_one hu₁_U
        exact Finset.card_pos.mp (by omega)
      obtain ⟨u₂, hu₂_er⟩ := hne_er
      obtain ⟨hu₂_ne_u₁, hu₂_U⟩ := Finset.mem_erase.mp hu₂_er
      obtain ⟨g₁_0, hg₁_0_mem, hg₁_0_id, hg₁_0_const, _⟩ := hU_survives u₁ hu₁_U
      obtain ⟨g₂_0, hg₂_0_mem, hg₂_0_id, hg₂_0_const, _⟩ := hU_survives u₂ hu₂_U
      let D₁ := D₀.foldGate g₁_0.id (collapseConstWire g₁_0)
      obtain ⟨hWF_D1, heval_D1, hused_D1, hlen_D1, hw_D0_D1, hsurv_D1⟩ :=
        foldGate_collapseConstWire_spec hWF₀ hg₁_0_mem hg₁_0_const
      have hg₂_ne_g₁ : g₂_0.id ≠ g₁_0.id := by rw [hg₂_0_id, hg₁_0_id]; exact hu₂_ne_u₁
      obtain ⟨g₂_1, hg₂_1_mem, _, hg₂_1_const⟩ := hsurv_D1 hg₂_0_mem hg₂_ne_g₁ hg₂_0_const
      let D₂ := D₁.foldGate g₂_1.id (collapseConstWire g₂_1)
      obtain ⟨hWF_D2, heval_D2, hused_D2, hlen_D2, hw_D1_D2, _⟩ :=
        foldGate_collapseConstWire_spec hWF_D1 hg₂_1_mem hg₂_1_const
      refine ⟨D₂, hWF_D2, Finset.Subset.trans hused_D2 (Finset.Subset.trans hused_D1 hused₀),
        fun x hsat => (heval_D2 x).trans ((heval_D1 x).trans (heval₀ x hsat)),
        fun _ _ => ?_⟩
      have hlen_tot : D₂.gates.length + 4 = C.gates.length := by
        change D₂.gates.length + 1 = D₁.gates.length at hlen_D2
        change D₁.gates.length + 1 = D₀.gates.length at hlen_D1
        omega
      have hgate_drop : (4 : ℝ) = (C.gates.length : ℝ) - (D₂.gates.length : ℝ) := by
        have hcast : (D₂.gates.length : ℝ) + 4 = (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
        linarith
      linarith
    · have hU_eq1 : U.card = 1 := by omega
      obtain ⟨eid, hU_sing⟩ := Finset.card_eq_one.mp hU_eq1
      have heid_U : eid ∈ U := by rw [hU_sing]; exact Finset.mem_singleton_self _
      have hR₂_eq : R₂ = {eid} :=
        Finset.eq_of_subset_of_card_le (hU_sing ▸ hR₂_sub_U) (by rw [Finset.card_singleton, hR₂_card]; exact hd2_pos)
      have houtdeg2_1 : C.outdeg (.gate G₂.id) = 1 := by
        rw [← hR₂_card, hR₂_eq, Finset.card_singleton]
      have heid_R₂ : eid ∈ R₂ := by rw [hR₂_eq]; exact Finset.mem_singleton_self _
      have heid_R₁ : eid ∈ R₁ := by
        by_contra hnot_R1
        obtain ⟨restG₁, hfG₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hG₁_mem
        have hsub1 := readersOf_gate_subset_aboveIds hWF hfG₁
        have hG₁_not_R₁ : G₁.id ∉ R₁ := fun hm =>
          (Finset.mem_sdiff.mp (hsub1 hm)).2 (Finset.mem_insert_self _ _)
        have hR₁_sub_G₂ : R₁ ⊆ {G₂.id} := by
          intro x hx
          by_cases hx2 : x = G₂.id
          · exact Finset.mem_singleton.mpr hx2
          · have hx1 : x ≠ G₁.id := fun hc => hG₁_not_R₁ (hc ▸ hx)
            have hxU : x ∈ U := Finset.mem_sdiff.mpr
              ⟨Finset.mem_union_left _ hx, by simp [hx1, hx2]⟩
            rw [hU_sing, Finset.mem_singleton] at hxU
            subst hxU
            exact False.elim (hnot_R1 hx)
        have hR₁_card : R₁.card = C.outdeg (.gate G₁.id) :=
          C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate G₁.id)
        have hR₁_ne : R₁.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨z, hz⟩ := hR₁_ne
        have hz2 : z = G₂.id := Finset.mem_singleton.mp (hR₁_sub_G₂ hz)
        have hG₂_in_R₁ : G₂.id ∈ R₁ := hz2 ▸ hz
        have hR₁_eq : R₁ = {G₂.id} :=
          Finset.Subset.antisymm hR₁_sub_G₂ (Finset.singleton_subset_iff.mpr hG₂_in_R₁)
        exact hnot_chain11 ⟨hR₁_eq, houtdeg2_1⟩
      obtain ⟨E₀, hE₀_mem, hE₀_id, _, E, hE_mem, hE_id, hE₀_def⟩ := hU_survives eid heid_U
      subst hE_id
      have hE_r1 : 1 ≤ E.reads (.gate G₁.id) := by
        simp only [R₁, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at heid_R₁
        obtain ⟨E', ⟨hE'_mem, hr⟩, hid⟩ := heid_R₁
        have heq := gate_eq_of_mem_wf hWF.1 hE_mem hE'_mem hid.symm
        subst heq; exact hr
      have hE_r2 : 1 ≤ E.reads (.gate G₂.id) := by
        simp only [R₂, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at heid_R₂
        obtain ⟨E', ⟨hE'_mem, hr⟩, hid⟩ := heid_R₂
        have heq := gate_eq_of_mem_wf hWF.1 hE_mem hE'_mem hid.symm
        subst heq; exact hr
      obtain ⟨qe1, ne1, qe2, ne2, hin1E, hin2E, _, hrawE⟩ :=
        C.gate_lit_inputs_of_norm hnorm hE_mem
      have hne_G12_ref : (BaseRef.gate G₁.id : BaseRef n) ≠ .gate G₂.id := by
        intro hc; injection hc with hc'; exact hne12 hc'
      have hE₀_both_const : ∃ u₁ u₂ : ZMod 2, E₀.in1 = .const u₁ ∧ E₀.in2 = .const u₂ := by
        have h1 := hrawE (.gate G₁.id)
        have h2 := hrawE (.gate G₂.id)
        have hqe1 : qe1 = .gate G₁.id ∨ qe1 = .gate G₂.id := by
          by_cases ha : qe1 = .gate G₁.id
          · exact Or.inl ha
          · by_cases hb2 : qe1 = .gate G₂.id
            · exact Or.inr hb2
            · have ha2 : qe2 = .gate G₁.id := by
                by_cases h : qe2 = .gate G₁.id; exact h; simp [ha, h] at h1; omega
              have hb2' : qe2 = .gate G₂.id := by
                by_cases h : qe2 = .gate G₂.id; exact h; simp [hb2, h] at h2; omega
              exact False.elim (hne_G12_ref (ha2.symm.trans hb2'))
        have hqe2 : qe2 = .gate G₁.id ∨ qe2 = .gate G₂.id := by
          by_cases ha : qe2 = .gate G₁.id
          · exact Or.inl ha
          · by_cases hb2 : qe2 = .gate G₂.id
            · exact Or.inr hb2
            · have ha1 : qe1 = .gate G₁.id := by
                by_cases h : qe1 = .gate G₁.id; exact h; simp [h, ha] at h1; omega
              have hb1 : qe1 = .gate G₂.id := by
                by_cases h : qe1 = .gate G₂.id; exact h; simp [h, hb2] at h2; omega
              exact False.elim (hne_G12_ref (ha1.symm.trans hb1))
        have hne21 : G₂.id ≠ G₁.id := hne12.symm
        have hc1 : ∃ u₁ : ZMod 2, E₀.in1 = .const u₁ := by
          rcases hqe1 with hq | hq
          · exact ⟨c₁ + ne1, by simp [hE₀_def, GateNode.substVar, GateNode.substGate, hin1E, hq,
              Wire.substVar, Wire.substGate, Wire.addConst]⟩
          · exact ⟨c₂ + ne1, by simp [hE₀_def, GateNode.substVar, GateNode.substGate, hin1E, hq,
              hne21, Wire.substVar, Wire.substGate, Wire.addConst]⟩
        have hc2 : ∃ u₂ : ZMod 2, E₀.in2 = .const u₂ := by
          rcases hqe2 with hq | hq
          · exact ⟨c₁ + ne2, by simp [hE₀_def, GateNode.substVar, GateNode.substGate, hin2E, hq,
              Wire.substVar, Wire.substGate, Wire.addConst]⟩
          · exact ⟨c₂ + ne2, by simp [hE₀_def, GateNode.substVar, GateNode.substGate, hin2E, hq,
              hne21, Wire.substVar, Wire.substGate, Wire.addConst]⟩
        obtain ⟨u₁, hu₁⟩ := hc1; obtain ⟨u₂, hu₂⟩ := hc2
        exact ⟨u₁, u₂, hu₁, hu₂⟩
      obtain ⟨u₁, u₂, hE0_in1, hE0_in2⟩ := hE₀_both_const
      let cE : ZMod 2 := E₀.op u₁ u₂
      have hE0_eval_const : ∀ x : Fin n → ZMod 2,
          B2Dag.evalBase x D₀.gates (.gate E.id) = cE := by
        intro x
        have hev := B2Dag.evalBase_eq_of_mem x hWF₀.1 hE₀_mem
        rw [hE₀_id] at hev; rw [hev]
        simp [GateNode.evalEnv, hE0_in1, hE0_in2, Wire.evalEnv, cE]
      have hE_in_D0 : E.id ∈ gateIds D₀.gates := mem_gateIds_iff.mpr ⟨E₀, hE₀_mem, hE₀_id⟩
      let D₁ := D₀.foldGate E.id (.const cE)
      obtain ⟨hWF_D1, hlen_D1, heval_D1_at⟩ := D₀.foldGate_const_wf_and_eval_at hWF₀ hE_in_D0 cE
      have heval_D1 : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b).Sat x → D₁.eval x = C.eval x :=
        fun x hsat => (heval_D1_at (hE0_eval_const x)).trans (heval₀ x hsat)
      obtain ⟨gE, hgE_mem, hgE_id⟩ := mem_gateIds_iff.mp hE_in_D0
      obtain ⟨rest_gE, hfgE⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₀.1 hgE_mem
      rw [hgE_id] at hfgE
      have hused_D1 : D₁.usedVars ⊆ C.usedVars \ {xi} :=
        Finset.Subset.trans
          (D₀.foldGate_usedVars_subset hWF₀ hfgE fun v hv => by simp [Wire.reads] at hv)
          hused₀
      have hw_D0_D1 : 0 ≤ (Finset.univ.sum fun v => B2Dag.varWeight (D₀.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (D₁.varDeg v)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun v _ => ?_
        have ho := D₀.foldGate_outdeg hWF₀ (.const cE) hfgE (r := .var v)
          (by intro hc; cases hc)
        have hw0 : (Wire.const cE : Wire n).reads (.var v) = 0 := rfl
        rw [hw0, Nat.mul_zero, add_zero] at ho
        change D₁.varDeg v + gE.reads (.var v) = D₀.varDeg v at ho
        linarith [B2Dag.varWeight_mono (by omega : D₁.varDeg v ≤ D₀.varDeg v)]
      have hE_ne1 : E.id ≠ G₁.id := by
        have h2 := (Finset.mem_sdiff.mp heid_U).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2; exact h2.1
      have hE_ne2 : E.id ≠ G₂.id := by
        have h2 := (Finset.mem_sdiff.mp heid_U).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2; exact h2.2
      by_cases houtE1 : C.out.reads (.gate E.id) = 1
      · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt houtE1
        refine ⟨D₁, hWF_D1, hused_D1, heval_D1, fun _ ⟨gid, hrg⟩ => ?_⟩
        have hout_D1 : D₁.out = .const (cE + c_out) := by
          change (((C₁.out.substGate G₁.id (.const c₁)).substGate G₂.id (.const c₂)).substGate
            E.id (.const cE)) = _
          dsimp [C₁]
          simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
            Wire.addConst, Wire.substVar, Wire.substGate, hE_ne1, hE_ne2]
        rw [hout_D1] at hrg; simp [Wire.reads] at hrg
      · have houtE0 : C.out.reads (.gate E.id) = 0 := by
          have hle : C.out.reads (.gate E.id) ≤ 1 := by
            cases C.out with
            | const _ => simp [Wire.reads]
            | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
          omega
        have hdE_pos : 1 ≤ C.outdeg (.gate E.id) := by
          have hal := C.gate_alive_of_norm hnorm hE_mem; omega
        have hne_rE : (C.readersOf (.gate E.id)).Nonempty := by
          have hc := C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate E.id)
          exact Finset.card_pos.mp (by omega)
        obtain ⟨fid, hfid⟩ := hne_rE
        obtain ⟨restE_C, hfE_C⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hE_mem
        have hfid_aboveE : fid ∈ aboveIds C E restE_C :=
          readersOf_gate_subset_aboveIds hWF hfE_C hfid
        simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hfid
        obtain ⟨F, ⟨hF_mem, hF_readsE⟩, rfl⟩ := hfid
        have hF_ne_E : F.id ≠ E.id := fun hc =>
          (Finset.mem_sdiff.mp hfid_aboveE).2 (hc ▸ Finset.mem_insert_self _ _)
        obtain ⟨restG₁_C, hfG₁_C⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hG₁_mem
        obtain ⟨restG₂_C, hfG₂_C⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hG₂_mem
        have hE_above1 : E.id ∈ aboveIds C G₁ restG₁_C :=
          readersOf_gate_subset_aboveIds hWF hfG₁_C heid_R₁
        have hE_above2 : E.id ∈ aboveIds C G₂ restG₂_C :=
          readersOf_gate_subset_aboveIds hWF hfG₂_C heid_R₂
        have hF_ne1 : F.id ≠ G₁.id := by
          intro hc
          have h0 := reads_aboveIds_zero_of_below hWF hfG₁_C hF_mem
            (by simp [aboveIds, hc]) hE_above1
          omega
        have hF_ne2 : F.id ≠ G₂.id := by
          intro hc
          have h0 := reads_aboveIds_zero_of_below hWF hfG₂_C hF_mem
            (by simp [aboveIds, hc]) hE_above2
          omega
        let F_c1 := F.substVar xi (.const b)
        have hF_c1_mem : F_c1 ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hF_mem
        let F_da := F_c1.substGate G₁.id (.const c₁)
        have hF_da_mem : F_da ∈ D_a.gates :=
          mem_foldGateList_of_ne (.const c₁) hWF₁.1 hF_c1_mem hF_ne1
        let F_d0 := F_da.substGate G₂.id (.const c₂)
        have hF_d0_mem : F_d0 ∈ D₀.gates :=
          mem_foldGateList_of_ne (.const c₂) hWF_Da.1 hF_da_mem hF_ne2
        let F₁ := F_d0.substGate E.id (.const cE)
        have hF₁_mem : F₁ ∈ D₁.gates :=
          mem_foldGateList_of_ne (.const cE) hWF₀.1 hF_d0_mem hF_ne_E
        obtain ⟨qf1, nf1, qf2, nf2, hi1F, hi2F, _, hrawF⟩ := C.gate_lit_inputs_of_norm hnorm hF_mem
        have hF₁_const : hasConstInput F₁ := by
          have h := hrawF (.gate E.id)
          by_cases hq1 : qf1 = .gate E.id
          · exact Or.inl ⟨cE + nf1, by simp [F₁, F_d0, F_da, F_c1, GateNode.substVar,
              GateNode.substGate, hi1F, hq1, hE_ne1, hE_ne2, Wire.substVar, Wire.substGate,
              Wire.addConst]⟩
          · have hq2 : qf2 = .gate E.id := by
              by_cases h2 : qf2 = .gate E.id; exact h2; simp [hq1, h2] at h; omega
            exact Or.inr ⟨cE + nf2, by simp [F₁, F_d0, F_da, F_c1, GateNode.substVar,
              GateNode.substGate, hi2F, hq2, hE_ne1, hE_ne2, Wire.substVar, Wire.substGate,
              Wire.addConst]⟩
        let D₂ := D₁.foldGate F₁.id (collapseConstWire F₁)
        obtain ⟨hWF_D2, heval_D2, hused_D2, hlen_D2, hw_D1_D2, _⟩ :=
          foldGate_collapseConstWire_spec hWF_D1 hF₁_mem hF₁_const
        refine ⟨D₂, hWF_D2, Finset.Subset.trans hused_D2 hused_D1,
          fun x hsat => (heval_D2 x).trans (heval_D1 x hsat), fun _ _ => ?_⟩
        have hlen_tot : D₂.gates.length + 4 = C.gates.length := by
          change D₂.gates.length + 1 = D₁.gates.length at hlen_D2
          change D₁.gates.length + 1 = D₀.gates.length at hlen_D1
          omega
        have hgate_drop : (4 : ℝ) = (C.gates.length : ℝ) - (D₂.gates.length : ℝ) := by
          have hcast : (D₂.gates.length : ℝ) + 4 = (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
          linarith
        linarith

/-! ### Helper: Two `AND`-Gates on `xi` With Opposite Trivializing Bits (`a₁ ≠ a₂`) -/

/-- If `xi` (`C.varDeg xi = 2`) feeds two distinct `AND`-gates `G₁ = (xi ⊕ a₁)(r₁ ⊕ b₁) ⊕ c₁` and
`G₂ = (xi ⊕ a₂)(r₂ ⊕ b₂) ⊕ c₂` with `a₁ ≠ a₂`, then fixing `xi ← b` for ANY `b : ZMod 2`
achieves measure drop `≥ 43/5 = 8.6` (`(43/5, 43/5)` symmetric plan)! -/
private lemma twoAndGates_diffBit_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    {xi : Fin n} (hxi_deg2 : S.1.varDeg xi = 2)
    {G₁ G₂ : GateNode n} (hG₁_mem : G₁ ∈ S.1.gates) (hG₂_mem : G₂ ∈ S.1.gates)
    (hne12 : G₁.id ≠ G₂.id)
    {r₁ r₂ : BaseRef n} {a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 2}
    (hand₁ : IsAnd2Gate G₁ (.var xi) r₁ a₁ b₁ c₁)
    (hand₂ : IsAnd2Gate G₂ (.var xi) r₂ a₂ b₂ c₂)
    (hne_a : a₁ ≠ a₂) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change C.varDeg xi = 2 at hxi_deg2
  change G₁ ∈ C.gates at hG₁_mem
  change G₂ ∈ C.gates at hG₂_mem
  have hxi_used : xi ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  have hbranch_triv : ∀ (b : ZMod 2)
      (Gt Go : GateNode n) (hGt : Gt ∈ C.gates) (hGo : Go ∈ C.gates) (hne : Gt.id ≠ Go.id)
      (rt ro : BaseRef n) (bt ct ao bo co : ZMod 2),
      IsAnd2Gate Gt (.var xi) rt b bt ct →
      IsAnd2Gate Go (.var xi) ro ao bo co →
      ∃ D : B2Dag n,
        D.WF ∧
        D.usedVars ⊆ C.usedVars \ {xi} ∧
        (∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b).Sat x → D.eval x = C.eval x) ∧
        (D.isNontrivial = true →
          (∃ gid : ℕ, D.out.reads (.gate gid) = 1) →
          (43 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D.gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)))) := by
    intro b Gt Go hGt hGo hne rt ro bt ct ao bo co hand_t hand_o
    obtain ⟨restGt, hfGt⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hGt
    obtain ⟨qt1, nt1, qt2, nt2, hi1_t, hi2_t, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hGt
    obtain ⟨qo1, no1, qo2, no2, hi1_o, hi2_o, _, hraw_o⟩ := C.gate_lit_inputs_of_norm hnorm hGo
    have ht_xi : exclTreeOfRef C.isExclGate C.gates (.var xi) = some (∅, [xi], 0) := by
      cases C.gates <;> rfl
    have hxi_sing : xi ∈ ([xi] : List (Fin n)).toFinset := by simp
    have hxi_val_rest : (Wire.lit (.var xi : BaseRef n) 0).Valid (gateIds restGt) := trivial
    let C₁ := C.substExclTree (.var xi) ∅ [xi] 0 xi b
    have hC₁_eq : C₁ = C.substAffine ⟨xi, ∅, b⟩ := by dsimp [C₁, B2Dag.substExclTree]; simp
    obtain ⟨hWF₁, hC₁_gates, hids₁, hlen₁, hxi0₁, hv_other₁, _, _, _, _⟩ :=
      substBit_props hWF hnorm xi b
    have hWF_C1 : C₁.WF := hC₁_eq.symm ▸ hWF₁
    have hGt_C1 : Gt.id ∈ gateIds C₁.gates := by
      rw [hC₁_eq, hids₁]; exact mem_gateIds_iff.mpr ⟨Gt, hGt, rfl⟩
    let D₀ := C₁.foldGate Gt.id (.const ct)
    obtain ⟨hWF_D0, hlen_D0, heval_D0_at⟩ := C₁.foldGate_const_wf_and_eval_at hWF_C1 hGt_C1 ct
    have hGt_eval_ct : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₁.gates (.gate Gt.id) = ct := by
      intro x
      let Gt₁ := Gt.substVar xi (.const b)
      have hGt₁_mem : Gt₁ ∈ C₁.gates := by
        rw [hC₁_eq, hC₁_gates]; exact List.mem_map_of_mem hGt
      have h1 := B2Dag.evalBase_eq_of_mem x hWF_C1.1 hGt₁_mem
      change B2Dag.evalBase x C₁.gates (.gate Gt.id) = Gt₁.evalEnv (B2Dag.evalBase x C₁.gates) at h1
      rw [h1]
      have hcw := collapseConstWire_of_isAnd2 hand_t hi1_t hi2_t (g' := Gt₁) (u := b) rfl
        (fun hq1 => by simp [Gt₁, GateNode.substVar, hi1_t, hq1, Wire.substVar, Wire.addConst])
        (fun hq2 => by simp [Gt₁, GateNode.substVar, hi2_t, hq2, Wire.substVar, Wire.addConst])
      have hev_cw := (collapseConstWire_spec hcw.1).1 (B2Dag.evalBase x C₁.gates)
      rw [hcw.2.1 rfl] at hev_cw; dsimp [Wire.evalEnv] at hev_cw; exact hev_cw
    have heval_D0 : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b).Sat x → D₀.eval x = C.eval x :=
      fun x hsat => (heval_D0_at (hGt_eval_ct x)).trans
        (by rw [hC₁_eq]; exact C.substAffine_eval hWF ⟨xi, ∅, b⟩ hsat)
    obtain ⟨g_t, hg_t_mem, hg_t_id⟩ := mem_gateIds_iff.mp hGt_C1
    obtain ⟨rest_gt, hf_gt⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_C1.1 hg_t_mem
    rw [hg_t_id] at hf_gt
    have hused_D0 : D₀.usedVars ⊆ C.usedVars \ {xi} := by
      have h1 : D₀.usedVars ⊆ C₁.usedVars :=
        C₁.foldGate_usedVars_subset hWF_C1 hf_gt fun v hv => by simp [Wire.reads] at hv
      have h2 : C₁.usedVars ⊆ C.usedVars \ {xi} := by
        rw [hC₁_eq]
        have h := C.substAffine_usedVars_subset (eq := ⟨xi, ∅, b⟩) (Finset.notMem_empty xi)
        simpa using h
      exact Finset.Subset.trans h1 h2
    have hw_C_D0 :
        (6 : ℝ) ≤ (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (D₀.varDeg v)) := by
      have hle_C1 : ∀ v : Fin n, D₀.varDeg v ≤ C₁.varDeg v := by
        intro v
        have ho := C₁.foldGate_outdeg hWF_C1 (.const ct) hf_gt (r := .var v)
          (by intro hc; cases hc)
        have hw0 : (Wire.const ct : Wire n).reads (.var v) = 0 := rfl
        rw [hw0, Nat.mul_zero, add_zero] at ho
        change D₀.varDeg v + g_t.reads (.var v) = C₁.varDeg v at ho; omega
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xi)]
      have hxi0 : D₀.varDeg xi = 0 := by have h := hle_C1 xi; rw [hC₁_eq] at h; omega
      have h1 : B2Dag.varWeight (C.varDeg xi) - B2Dag.varWeight (D₀.varDeg xi) = 6 := by
        rw [hxi_deg2, hxi0]; simp [B2Dag.varWeight]
      have h2 : 0 ≤ ((Finset.univ.erase xi).sum fun v =>
          B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₀.varDeg v)) := by
        refine Finset.sum_nonneg fun v hv => ?_
        have hvne := (Finset.mem_erase.mp hv).1
        have hle : D₀.varDeg v ≤ C.varDeg v := by
          have h := hle_C1 v; rw [hC₁_eq, hv_other₁ v hvne] at h; exact h
        linarith [B2Dag.varWeight_mono hle]
      linarith
    by_cases hout_t1 : C.out.reads (.gate Gt.id) = 1
    · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt hout_t1
      refine ⟨D₀, hWF_D0, hused_D0, heval_D0, fun _ ⟨gid, hrg⟩ => ?_⟩
      have hout_D0 : D₀.out = .const (ct + c_out) := by
        change (C₁.out.substGate Gt.id (.const ct)) = _
        rw [hC₁_eq]
        simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
          Wire.addConst, Wire.substVar, Wire.substGate]
      rw [hout_D0] at hrg; simp [Wire.reads] at hrg
    · have hout_t0 : C.out.reads (.gate Gt.id) = 0 := by
        have hle : C.out.reads (.gate Gt.id) ≤ 1 := by
          cases C.out with
          | const _ => simp [Wire.reads]
          | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
        omega
      have hdt_pos : 1 ≤ C.outdeg (.gate Gt.id) := by
        have hal := C.gate_alive_of_norm hnorm hGt; omega
      have hpres_D0 : PreservesConsumersOf C Gt restGt true D₀ :=
        (preservesConsumersOf_substExclTree hWF hnorm hnt hfGt hxi_val_rest ht_xi hxi_sing
          (by omega) b).foldGate_target_const ct
      let K := C.readersOf (.gate Gt.id)
      obtain ⟨hK_card, hK_sub_D0, hK_const, hK_noChain⟩ :=
        readersOf_ready_of_preserves hWF hnorm hfGt hpres_D0
      let Go₁ := Go.substVar xi (.const b)
      have hGo₁_mem_sub : Go₁ ∈ (C.substAffine ⟨xi, ∅, b⟩).gates := by
        rw [hC₁_gates]; exact List.mem_map_of_mem hGo
      have hGo₁_mem : Go₁ ∈ C₁.gates := hC₁_eq.symm ▸ hGo₁_mem_sub
      have hGo_reads_xi : 1 ≤ Go.reads (.var xi) := by
        rw [hand_o.reads_eq (.var xi)]; simp
      have hGo₁_const : hasConstInput Go₁ :=
        (substBit_props hWF hnorm xi b).2.2.2.2.2.2.2.2.1 Go₁ hGo₁_mem_sub
          (by simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
                decide_eq_true_eq]
              exact ⟨Go, ⟨hGo, hGo_reads_xi⟩, rfl⟩)
      let Go₀ := Go₁.substGate Gt.id (.const ct)
      have hGo₀_mem : Go₀ ∈ D₀.gates :=
        mem_foldGateList_of_ne (.const ct) hWF_C1.1 hGo₁_mem hne.symm
      have hGo₀_const : hasConstInput Go₀ := hasConstInput_substGate Gt.id (.const ct) hGo₁_const
      by_cases hGo_in_K : Go.id ∈ K
      · by_cases hdt_ge2 : 2 ≤ C.outdeg (.gate Gt.id)
        · let D₁ := foldConstSet K D₀
          have hfsp := foldConstSet_spec K D₀ hWF_D0 hK_sub_D0 hK_const hK_noChain
          have hfw := foldConstSet_weight_drop K D₀ hWF_D0 hK_sub_D0 hK_const hK_noChain
          refine ⟨D₁, hfsp.1, Finset.Subset.trans hfsp.2.2.1 hused_D0,
            fun x hsat => (hfsp.2.1 x).trans (heval_D0 x hsat), fun _ _ => ?_⟩
          have hlen_tot : D₁.gates.length + (1 + C.outdeg (.gate Gt.id)) = C.gates.length := by
            have hl : D₁.gates.length + K.card = D₀.gates.length := hfsp.2.2.2.1
            have hk : K.card = C.outdeg (.gate Gt.id) := hK_card
            change D₀.gates.length + 1 = C₁.gates.length at hlen_D0
            have hl₁ : C₁.gates.length = C.gates.length := hC₁_eq ▸ hlen₁
            omega
          have hgate_drop : (1 : ℝ) + (C.outdeg (.gate Gt.id) : ℝ) =
              (C.gates.length : ℝ) - (D₁.gates.length : ℝ) := by
            have hcast : (D₁.gates.length : ℝ) + (1 + (C.outdeg (.gate Gt.id) : ℝ)) =
                (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
            linarith
          have huns_le : ((unsafeConstGates K D₀).card : ℝ) ≤ (C.outdeg (.gate Gt.id) : ℝ) := by
            rw [← hK_card]
            exact Nat.cast_le.mpr (Finset.card_le_card (unsafeConstGates_subset K D₀))
          have hdt_r : (2 : ℝ) ≤ (C.outdeg (.gate Gt.id) : ℝ) := by exact_mod_cast hdt_ge2
          linarith
        · have hGo_reads_Gt : 1 ≤ Go.reads (.gate Gt.id) := by
            simp only [K, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
              decide_eq_true_eq] at hGo_in_K
            obtain ⟨Go', ⟨hGo'_mem, hr⟩, hid⟩ := hGo_in_K
            have heq := gate_eq_of_mem_wf hWF.1 hGo hGo'_mem hid.symm
            subst heq; exact hr
          have hGo₀_both_const : ∃ u₁ u₂ : ZMod 2, Go₀.in1 = .const u₁ ∧ Go₀.in2 = .const u₂ := by
            have h1 := hraw_o (.var xi)
            have h2 := hraw_o (.gate Gt.id)
            have hq1_c : qo1 = .var xi ∨ qo1 = .gate Gt.id := by
              by_cases hx : qo1 = .var xi
              · exact Or.inl hx
              · by_cases ha : qo1 = .gate Gt.id
                  <;> [exact Or.inr ha; skip]
                have hx2 : qo2 = .var xi := by
                  by_cases h : qo2 = .var xi; exact h; simp [hx, h] at h1; omega
                have ha2 : qo2 = .gate Gt.id := by
                  by_cases h : qo2 = .gate Gt.id; exact h; simp [ha, h] at h2; omega
                rw [hx2] at ha2; cases ha2
            have hq2_c : qo2 = .var xi ∨ qo2 = .gate Gt.id := by
              by_cases hx : qo2 = .var xi
              · exact Or.inl hx
              · by_cases ha : qo2 = .gate Gt.id
                  <;> [exact Or.inr ha; skip]
                have hx1 : qo1 = .var xi := by
                  by_cases h : qo1 = .var xi; exact h; simp [h, hx] at h1; omega
                have ha1 : qo1 = .gate Gt.id := by
                  by_cases h : qo1 = .gate Gt.id; exact h; simp [h, ha] at h2; omega
                rw [hx1] at ha1; cases ha1
            have hc1 : ∃ u₁ : ZMod 2, Go₀.in1 = .const u₁ := by
              rcases hq1_c with hq | hq
              · exact ⟨b + no1, by simp [Go₀, Go₁, GateNode.substVar, GateNode.substGate,
                  hi1_o, hq, Wire.substVar, Wire.substGate, Wire.addConst]⟩
              · exact ⟨ct + no1, by simp [Go₀, Go₁, GateNode.substVar, GateNode.substGate,
                  hi1_o, hq, Wire.substVar, Wire.substGate, Wire.addConst]⟩
            have hc2 : ∃ u₂ : ZMod 2, Go₀.in2 = .const u₂ := by
              rcases hq2_c with hq | hq
              · exact ⟨b + no2, by simp [Go₀, Go₁, GateNode.substVar, GateNode.substGate,
                  hi2_o, hq, Wire.substVar, Wire.substGate, Wire.addConst]⟩
              · exact ⟨ct + no2, by simp [Go₀, Go₁, GateNode.substVar, GateNode.substGate,
                  hi2_o, hq, Wire.substVar, Wire.substGate, Wire.addConst]⟩
            obtain ⟨u₁, hu₁⟩ := hc1; obtain ⟨u₂, hu₂⟩ := hc2
            exact ⟨u₁, u₂, hu₁, hu₂⟩
          obtain ⟨u₁, u₂, hGo0_in1, hGo0_in2⟩ := hGo₀_both_const
          let c_go : ZMod 2 := Go₀.op u₁ u₂
          have hGo0_ev : ∀ x : Fin n → ZMod 2,
              B2Dag.evalBase x D₀.gates (.gate Go.id) = c_go := by
            intro x
            have hev := B2Dag.evalBase_eq_of_mem x hWF_D0.1 hGo₀_mem
            change B2Dag.evalBase x D₀.gates (.gate Go.id) = Go₀.evalEnv (B2Dag.evalBase x D₀.gates) at hev
            rw [hev]; simp [GateNode.evalEnv, hGo0_in1, hGo0_in2, Wire.evalEnv, c_go]
          have hGo_above_Gt : Go.id ∈ aboveIds C Gt restGt :=
            readersOf_gate_subset_aboveIds hWF hfGt hGo_in_K
          have hGo_in_D0 : Go.id ∈ gateIds D₀.gates := mem_gateIds_iff.mpr ⟨Go₀, hGo₀_mem, rfl⟩
          let D₁ := D₀.foldGate Go.id (.const c_go)
          obtain ⟨hWF_D1, hlen_D1, heval_D1_at⟩ := D₀.foldGate_const_wf_and_eval_at hWF_D0 hGo_in_D0 c_go
          have heval_D1 : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b).Sat x → D₁.eval x = C.eval x :=
            fun x hsat => (heval_D1_at (hGo0_ev x)).trans (heval_D0 x hsat)
          obtain ⟨g_o, hg_o_mem, hg_o_id⟩ := mem_gateIds_iff.mp hGo_in_D0
          obtain ⟨rest_go, hf_go⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_D0.1 hg_o_mem
          rw [hg_o_id] at hf_go
          have hused_D1 : D₁.usedVars ⊆ C.usedVars \ {xi} :=
            Finset.Subset.trans
              (D₀.foldGate_usedVars_subset hWF_D0 hf_go fun v hv => by simp [Wire.reads] at hv)
              hused_D0
          have hw_D0_D1 : 0 ≤ (Finset.univ.sum fun v => B2Dag.varWeight (D₀.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (D₁.varDeg v)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_nonneg fun v _ => ?_
            have ho := D₀.foldGate_outdeg hWF_D0 (.const c_go) hf_go (r := .var v)
              (by intro hc; cases hc)
            have hw0 : (Wire.const c_go : Wire n).reads (.var v) = 0 := rfl
            rw [hw0, Nat.mul_zero, add_zero] at ho
            change D₁.varDeg v + g_o.reads (.var v) = D₀.varDeg v at ho
            linarith [B2Dag.varWeight_mono (by omega : D₁.varDeg v ≤ D₀.varDeg v)]
          by_cases hout_o1 : C.out.reads (.gate Go.id) = 1
          · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt hout_o1
            refine ⟨D₁, hWF_D1, hused_D1, heval_D1, fun _ ⟨gid, hrg⟩ => ?_⟩
            have hne_ot : Go.id ≠ Gt.id := hne.symm
            have hout_D1 : D₁.out = .const (c_go + c_out) := by
              change ((C₁.out.substGate Gt.id (.const ct)).substGate Go.id (.const c_go)) = _
              rw [hC₁_eq]
              simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
                Wire.addConst, Wire.substVar, Wire.substGate, hne_ot]
            rw [hout_D1] at hrg; simp [Wire.reads] at hrg
          · have hout_o0 : C.out.reads (.gate Go.id) = 0 := by
              have hle : C.out.reads (.gate Go.id) ≤ 1 := by
                cases C.out with
                | const _ => simp [Wire.reads]
                | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
              omega
            have hdo_pos : 1 ≤ C.outdeg (.gate Go.id) := by
              have hal := C.gate_alive_of_norm hnorm hGo; omega
            have hne_rGo : (C.readersOf (.gate Go.id)).Nonempty := by
              have hc := C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate Go.id)
              exact Finset.card_pos.mp (by omega)
            obtain ⟨fid, hfid⟩ := hne_rGo
            obtain ⟨restGo_C, hfGo_C⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hGo
            have hfid_aboveGo : fid ∈ aboveIds C Go restGo_C :=
              readersOf_gate_subset_aboveIds hWF hfGo_C hfid
            simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
              decide_eq_true_eq] at hfid
            obtain ⟨F, ⟨hF_mem, hF_readsGo⟩, rfl⟩ := hfid
            have hF_ne_Go : F.id ≠ Go.id := fun hc =>
              (Finset.mem_sdiff.mp hfid_aboveGo).2 (hc ▸ Finset.mem_insert_self _ _)
            have hF_aboveGt : F.id ∈ aboveIds C Gt restGt := by
              refine Finset.mem_sdiff.mpr ⟨mem_gateIds_iff.mpr ⟨F, hF_mem, rfl⟩, ?_⟩
              intro hbel
              have h0 := reads_aboveIds_zero_of_below hWF hfGt hF_mem
                (fun hab => (Finset.mem_sdiff.mp hab).2 hbel) hGo_above_Gt
              omega
            obtain ⟨F₀, hF₀_mem, hF₀_id, _, hF₀_reads⟩ := hpres_D0.above_gates F hF_mem hF_aboveGt
            have hF₀_rGo : 1 ≤ F₀.reads (.gate Go.id) := by
              rw [hF₀_reads Go.id hGo_above_Gt]; exact hF_readsGo
            have hF₀_ne_Go : F₀.id ≠ Go.id := by rw [hF₀_id]; exact hF_ne_Go
            let F₁ := F₀.substGate Go.id (.const c_go)
            have hF₁_mem : F₁ ∈ D₁.gates :=
              mem_foldGateList_of_ne (.const c_go) hWF_D0.1 hF₀_mem hF₀_ne_Go
            have hF₁_const : hasConstInput F₁ := by
              dsimp [GateNode.reads] at hF₀_rGo
              have hwc : ∀ w : Wire n, 1 ≤ w.reads (.gate Go.id) →
                  ∃ c' : ZMod 2, w.substGate Go.id (.const c_go) = .const c' := by
                intro w hw
                cases w with
                | const _ => simp [Wire.reads] at hw
                | lit src neg =>
                    cases src with
                    | var _ => simp [Wire.reads] at hw
                    | gate gid =>
                        have heq : gid = Go.id := by
                          by_cases h : gid = Go.id; exact h; simp [Wire.reads, h] at hw
                        subst heq
                        exact ⟨c_go + neg, by simp [Wire.substGate, Wire.addConst]⟩
              by_cases hw1 : 1 ≤ F₀.in1.reads (.gate Go.id)
              · obtain ⟨c', hc'⟩ := hwc F₀.in1 hw1; exact Or.inl ⟨c', hc'⟩
              · obtain ⟨c', hc'⟩ := hwc F₀.in2 (by omega); exact Or.inr ⟨c', hc'⟩
            let D₂ := D₁.foldGate F₁.id (collapseConstWire F₁)
            obtain ⟨hWF_D2, heval_D2, hused_D2, hlen_D2, hw_D1_D2, _⟩ :=
              foldGate_collapseConstWire_spec hWF_D1 hF₁_mem hF₁_const
            refine ⟨D₂, hWF_D2, Finset.Subset.trans hused_D2 hused_D1,
              fun x hsat => (heval_D2 x).trans (heval_D1 x hsat), fun _ _ => ?_⟩
            have hlen_tot : D₂.gates.length + 3 = C.gates.length := by
              change D₂.gates.length + 1 = D₁.gates.length at hlen_D2
              change D₁.gates.length + 1 = D₀.gates.length at hlen_D1
              change D₀.gates.length + 1 = C₁.gates.length at hlen_D0
              have hl₁ : C₁.gates.length = C.gates.length := hC₁_eq ▸ hlen₁
              omega
            have hgate_drop : (3 : ℝ) = (C.gates.length : ℝ) - (D₂.gates.length : ℝ) := by
              have hcast : (D₂.gates.length : ℝ) + 3 = (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
              linarith
            linarith
      · let D₁ := foldConstSet K D₀
        have hfsp := foldConstSet_spec K D₀ hWF_D0 hK_sub_D0 hK_const hK_noChain
        have hfw := foldConstSet_weight_drop K D₀ hWF_D0 hK_sub_D0 hK_const hK_noChain
        obtain ⟨Go_f, hGo_f_mem, _, hGo_f_const⟩ :=
          foldConstSet_preserves_constGate_outside K D₀ hWF_D0 hK_const hGo_in_K
            ⟨Go₀, hGo₀_mem, rfl, hGo₀_const⟩
        let D₂ := D₁.foldGate Go_f.id (collapseConstWire Go_f)
        obtain ⟨hWF_D2, heval_D2, hused_D2, hlen_D2, hw_D1_D2, _⟩ :=
          foldGate_collapseConstWire_spec hfsp.1 hGo_f_mem hGo_f_const
        refine ⟨D₂, hWF_D2,
          Finset.Subset.trans hused_D2 (Finset.Subset.trans hfsp.2.2.1 hused_D0),
          fun x hsat => (heval_D2 x).trans ((hfsp.2.1 x).trans (heval_D0 x hsat)),
          fun _ _ => ?_⟩
        have hlen_tot : D₂.gates.length + (2 + C.outdeg (.gate Gt.id)) = C.gates.length := by
          have hl : D₁.gates.length + K.card = D₀.gates.length := hfsp.2.2.2.1
          have hk : K.card = C.outdeg (.gate Gt.id) := hK_card
          change D₂.gates.length + 1 = D₁.gates.length at hlen_D2
          change D₀.gates.length + 1 = C₁.gates.length at hlen_D0
          have hl₁ : C₁.gates.length = C.gates.length := hC₁_eq ▸ hlen₁
          omega
        have hgate_drop : (2 : ℝ) + (C.outdeg (.gate Gt.id) : ℝ) =
            (C.gates.length : ℝ) - (D₂.gates.length : ℝ) := by
          have hcast : (D₂.gates.length : ℝ) + (2 + (C.outdeg (.gate Gt.id) : ℝ)) =
              (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
          linarith
        have huns_le : ((unsafeConstGates K D₀).card : ℝ) ≤ (C.outdeg (.gate Gt.id) : ℝ) := by
          rw [← hK_card]
          exact Nat.cast_le.mpr (Finset.card_le_card (unsafeConstGates_subset K D₀))
        have hdt_r : (1 : ℝ) ≤ (C.outdeg (.gate Gt.id) : ℝ) := by exact_mod_cast hdt_pos
        linarith
  have hd_hi := hbranch_triv a₁ G₁ G₂ hG₁_mem hG₂_mem hne12 r₁ r₂ b₁ c₁ a₂ b₂ c₂ hand₁ hand₂
  have hd_lo := hbranch_triv a₂ G₂ G₁ hG₂_mem hG₁_mem hne12.symm r₂ r₁ b₂ c₂ a₁ b₁ c₁ hand₂ hand₁
  let Sbranch : ZMod 2 → NormState n := fun b =>
    if b = a₁ then NormState.ofDag hd_hi.choose hd_hi.choose_spec.1
    else NormState.ofDag hd_lo.choose hd_lo.choose_spec.1
  refine ⟨mkPlan1_ordered xi ∅ a₁ Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5), ?_⟩
  refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ a₁ Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5)
    hxi_used (Finset.empty_subset _)
    (fun b => ?_) (fun b x hsat => ?_)
    (by norm_num) (by norm_num) (by norm_num)
    (fun hnt_hi => ?_) (fun b hne => ?_)
  · dsimp [Sbranch]
    by_cases hb : b = a₁
    · rw [ite_pos_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hd_hi.choose_spec.2.1
    · rw [ite_neg_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hd_lo.choose_spec.2.1
  · dsimp [Sbranch]
    by_cases hb : b = a₁
    · subst hb; rw [ite_pos_eq rfl]
      exact (NormState.ofDag_eval _ _ x).trans (hd_hi.choose_spec.2.2.1 x hsat)
    · rw [ite_neg_eq hb]
      have hba2 : b = a₂ := by
        have h1 := zmod2_ne_imp_eq_add_one hb
        have h2 := zmod2_ne_imp_eq_add_one hne_a.symm
        exact h1.trans h2.symm
      subst hba2
      exact (NormState.ofDag_eval _ _ x).trans (hd_lo.choose_spec.2.2.1 x hsat)
  · dsimp [Sbranch] at hnt_hi ⊢; rw [ite_pos_eq rfl] at hnt_hi ⊢
    exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt hd_hi.choose hd_hi.choose_spec.1
      hd_hi.choose_spec.2.2.2 hnt_hi
  · dsimp [Sbranch]; rw [ite_neg_eq hne]
    exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt hd_lo.choose hd_lo.choose_spec.1
      hd_lo.choose_spec.2.2.2

/-! ### Subcases `5.1.1`, `5.1.2`, and `5.2.1` -/

/-- Extract symmetric `IsXor2Gate G (.var v) r_other c` or `IsAnd2Gate G (.var v) r_other a b c`
for any normalized gate `G ∈ C.gates` with `1 ≤ G.reads (.var v)`. -/
lemma classify_reader_of_var {n : ℕ} {C : B2Dag n} (hnorm : C.normStep = none)
    {G : GateNode n} (hG_mem : G ∈ C.gates) {v : Fin n} (hGv : 1 ≤ G.reads (.var v)) :
    (∃ (r_o : BaseRef n) (c : ZMod 2), IsXor2Gate G (.var v) r_o c) ∨
    (∃ (r_o : BaseRef n) (a b c : ZMod 2), IsAnd2Gate G (.var v) r_o a b c) := by
  rcases C.gate_xor2_or_and2_of_norm hnorm hG_mem with
    ⟨r₁, r₂, cg, hcl⟩ | ⟨r₁, r₂, ag, bg, cg, hcl⟩
  · have hx := isXor2Gate_of_classify hcl
    have hr := hx.reads_eq (.var v)
    by_cases h1 : r₁ = .var v
    · subst h1; exact Or.inl ⟨r₂, cg, hx⟩
    · have h2 : r₂ = .var v := by
        by_cases h : r₂ = .var v; exact h; simp [h1, h] at hr; omega
      subst h2; exact Or.inl ⟨r₁, cg, hx.symm⟩
  · have ha := isAnd2Gate_of_classify hcl
    have hr := ha.reads_eq (.var v)
    by_cases h1 : r₁ = .var v
    · subst h1; exact Or.inr ⟨r₂, ag, bg, cg, ha⟩
    · have h2 : r₂ = .var v := by
        by_cases h : r₂ = .var v; exact h; simp [h1, h] at hr; omega
      subst h2; exact Or.inr ⟨r₁, bg, ag, cg, ha.symm⟩

/-- **Subcase 5.1 (`B.id = C'.id`)**: both `xi` and `xj` share the SAME second gate `B`. -/
theorem case5_1_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot1 : ¬ IsCase1 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A B : GateNode n} (hA_mem : A ∈ S.1.gates) (hB_mem : B ∈ S.1.gates)
    (hB_ne_A : B.id ≠ A.id)
    {xi xj : Fin n} (hne_ij : xi ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2) (hxj_deg2 : S.1.varDeg xj = 2)
    {aA bA cA : ZMod 2} (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA)
    (hB_rxi : B.reads (.var xi) = 1) (hB_rxj : B.reads (.var xj) = 1) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change ¬ IsCase0 C at hnot0; change ¬ IsCase1 C at hnot1; change ¬ IsCase3 C at hnot3
  change A ∈ C.gates at hA_mem; change B ∈ C.gates at hB_mem
  change C.varDeg xi = 2 at hxi_deg2; change C.varDeg xj = 2 at hxj_deg2
  have hxi_used : xi ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  have hxj_used : xj ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  have hne_ij_ref : (BaseRef.var xi : BaseRef n) ≠ .var xj := by
    intro hc; injection hc with hc'; exact hne_ij hc'
  rcases classify_reader_of_var hnorm hB_mem (by omega : 1 ≤ B.reads (.var xi)) with
    ⟨r_o, cB, hxorB⟩ | ⟨r_o, aB, bB, cB, handB⟩
  · -- **Subcase 5.1.1**: `B` is `.xor2 (.var xi) (.var xj) cB`!
    have hro_xj : r_o = .var xj := by
      have hr := hxorB.reads_eq (.var xj)
      rw [ite_neg_eq hne_ij_ref] at hr
      by_cases h : r_o = .var xj; exact h; simp [h] at hr; omega
    subst hro_xj
    let c_hi : ZMod 2 := aA + bA + 1
    have hJ_sub : ({xj} : Finset (Fin n)) ⊆ C.usedVars \ {xi} := by
      intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact Finset.mem_sdiff.mpr ⟨hxj_used, Finset.notMem_singleton.mpr hne_ij.symm⟩
    have hbranch : ∀ c : ZMod 2,
        ∃ D : B2Dag n,
          D.WF ∧
          D.usedVars ⊆ C.usedVars \ {xi} ∧
          (∀ x : Fin n → ZMod 2, (AffineEq.mk xi {xj} c).Sat x → D.eval x = C.eval x) ∧
          (D.isNontrivial = true →
            (if c = c_hi then (63 : ℝ) / 5 else (33 : ℝ) / 5) ≤
              ((C.gates.length : ℝ) - (D.gates.length : ℝ)) +
                ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                  (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)))) := by
      intro c
      let eq : AffineEq n := ⟨xi, {xj}, c⟩
      let C₀ := C.substAffine eq
      have hself_not : eq.lhs ∉ eq.rhs := by simp [eq, hne_ij]
      have hWF₀ : C₀.WF := C.substAffine_wf hWF eq
      have hwRep_eq : (buildXorChain C.freshGateId eq.rhs.toList).2.addConst eq.cst =
          .lit (.var xj) c := by
        dsimp [eq]; simp [Finset.toList_singleton, buildXorChain, Wire.addConst]
      have hsub_nil : (buildXorChain C.freshGateId eq.rhs.toList).1 = [] := by
        dsimp [eq]; simp [Finset.toList_singleton, buildXorChain]
      have hC₀_gates : C₀.gates = C.gates.map (fun g => g.substVar xi (.lit (.var xj) c)) := by
        change (C.gates.map _) ++ (buildXorChain C.freshGateId eq.rhs.toList).1 = _
        rw [hwRep_eq, hsub_nil, List.append_nil]
      have hlen₀ : C₀.gates.length = C.gates.length := by
        rw [hC₀_gates, List.length_map]
      have hxi0₀ : C₀.varDeg xi = 0 := (C.substAffine_varDeg_lhs hself_not).1
      have hv_other₀ : ∀ v : Fin n, v ≠ xi → v ≠ xj → C₀.varDeg v = C.varDeg v := by
        intro v hvi hvj
        have hd := C.substAffine_varDeg_other eq hvi
        change C₀.varDeg v = C.varDeg v +
          (if ({xj} : Finset (Fin n)).card ≤ 1 then
            C.varDeg xi * (if v ∈ ({xj} : Finset (Fin n)) then 1 else 0)
           else if v ∈ ({xj} : Finset (Fin n)) then 1 else 0) at hd
        simp [hvj] at hd; exact hd
      have hxj_deg₀ : C₀.varDeg xj = 4 := by
        have hd := C.substAffine_varDeg_other eq hne_ij.symm
        change C₀.varDeg xj = C.varDeg xj +
          (if ({xj} : Finset (Fin n)).card ≤ 1 then
            C.varDeg xi * (if xj ∈ ({xj} : Finset (Fin n)) then 1 else 0)
           else if xj ∈ ({xj} : Finset (Fin n)) then 1 else 0) at hd
        simp [hxi_deg2, hxj_deg2] at hd; exact hd
      have heval_subst_ij : ∀ {g : GateNode n}, g ∈ C.gates →
          ∀ env : BaseRef n → ZMod 2,
            (g.substVar xi (.lit (.var xj) c)).evalEnv env =
              g.evalEnv (fun r => if r = .var xi then env (.var xj) + c else env r) := by
        intro g hg env
        let env₂ : BaseRef n → ZMod 2 := fun r => if r = .var xi then env (.var xj) + c else env r
        obtain ⟨rest_g, hfg⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hg
        obtain ⟨_, _, _, hvalg, _, _, hsubg⟩ := findGateSuffix_some_props hWF.1 hfg
        have hval_all : g.InputsValid (gateIds C.gates) :=
          GateNode.inputsValid_mono (Finset.Subset.trans hsubg (Finset.erase_subset _ _)) hvalg
        have h1 : (g.in1.substVar xi (.lit (.var xj) c)).evalEnv env = g.in1.evalEnv env₂ := by
          refine Wire.evalEnv_substVar _ _ xi (.lit (.var xj) c) g.in1 hval_all.1
            (fun u hu => ?_) (fun _ _ => by dsimp [env₂]) (by dsimp [env₂, Wire.evalEnv]; rw [ite_pos_eq rfl])
          have hne_r : (BaseRef.var u : BaseRef n) ≠ .var xi := fun hc => by injection hc with hc'; exact hu hc'
          dsimp [env₂]; rw [ite_neg_eq hne_r]
        have h2 : (g.in2.substVar xi (.lit (.var xj) c)).evalEnv env = g.in2.evalEnv env₂ := by
          refine Wire.evalEnv_substVar _ _ xi (.lit (.var xj) c) g.in2 hval_all.2
            (fun u hu => ?_) (fun _ _ => by dsimp [env₂]) (by dsimp [env₂, Wire.evalEnv]; rw [ite_pos_eq rfl])
          have hne_r : (BaseRef.var u : BaseRef n) ≠ .var xi := fun hc => by injection hc with hc'; exact hu hc'
          dsimp [env₂]; rw [ite_neg_eq hne_r]
        dsimp [GateNode.substVar, GateNode.evalEnv]; rw [h1, h2]
      let B₀ := B.substVar xi (.lit (.var xj) c)
      have hB₀_mem : B₀ ∈ C₀.gates := by rw [hC₀_gates]; exact List.mem_map_of_mem hB_mem
      have hBid_C₀ : B.id ∈ gateIds C₀.gates := mem_gateIds_iff.mpr ⟨B₀, hB₀_mem, rfl⟩
      have hB₀_ev_all : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₀.gates (.gate B.id) = c + cB := by
        intro x
        have h1 := B2Dag.evalBase_eq_of_mem x hWF₀.1 hB₀_mem
        change B2Dag.evalBase x C₀.gates (.gate B.id) = B₀.evalEnv (B2Dag.evalBase x C₀.gates) at h1
        rw [h1, heval_subst_ij hB_mem, hxorB.eval_eq]
        rw [ite_pos_eq rfl, ite_neg_eq hne_ij_ref.symm, B2Dag.evalBase_var]
        rw [add_comm (x xj) c, add_assoc c (x xj) (x xj), zmod2_add_self, add_zero]
      let D₁ := C₀.foldGate B.id (.const (c + cB))
      obtain ⟨hWF_D1, hlen_D1, heval_D1_at⟩ := C₀.foldGate_const_wf_and_eval_at hWF₀ hBid_C₀ (c + cB)
      have hB₀_reads_var : ∀ v : Fin n, B₀.reads (.var v) = if v = xj then 2 else 0 := by
        intro v
        by_cases hv_xi : v = xi
        · subst hv_xi
          have hw0 : (Wire.lit (.var xj : BaseRef n) c).reads (.var v) = 0 := by
            simp [Wire.reads, hne_ij_ref.symm]
          rw [GateNode.reads_substVar_self B v hw0, ite_neg_eq hne_ij]
        · have hne_r : (BaseRef.var v : BaseRef n) ≠ .var xi := fun hc => by injection hc with hc'; exact hv_xi hc'
          rw [GateNode.reads_substVar B xi (.lit (.var xj) c) hne_r,
            hxorB.reads_eq (.var v), hxorB.reads_eq (.var xi)]
          by_cases hv_xj : v = xj
          · subst hv_xj; simp [Wire.reads, hne_ij_ref, hne_ij_ref.symm]
          · have hne_j : (BaseRef.var xj : BaseRef n) ≠ .var v := fun hc => by injection hc with hc'; exact hv_xj hc'.symm
            simp [Wire.reads, hne_r.symm, hne_j, hv_xj]
      obtain ⟨gB₀, hgB₀_mem, hgB₀_id⟩ := mem_gateIds_iff.mp hBid_C₀
      have hgB₀_eq : gB₀ = B₀ := gate_eq_of_mem_wf hWF₀.1 hgB₀_mem hB₀_mem hgB₀_id
      subst hgB₀_eq
      obtain ⟨restB₀, hfB₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₀.1 hB₀_mem
      change findGateSuffix B.id C₀.gates = some (B₀, restB₀) at hfB₀
      have hdeg_D1 : ∀ v : Fin n, D₁.varDeg v + B₀.reads (.var v) = C₀.varDeg v := by
        intro v
        have ho := C₀.foldGate_outdeg hWF₀ (.const (c + cB)) hfB₀ (r := .var v)
          (by intro hc; cases hc)
        have hw0 : (Wire.const (c + cB) : Wire n).reads (.var v) = 0 := rfl
        rw [hw0, Nat.mul_zero, add_zero] at ho; exact ho
      let A₀ := A.substVar xi (.lit (.var xj) c)
      have hA₀_mem : A₀ ∈ C₀.gates := by rw [hC₀_gates]; exact List.mem_map_of_mem hA_mem
      have hA₀_no_B : A₀.reads (.gate B.id) = 0 := by
        rw [GateNode.reads_substVar A xi (.lit (.var xj) c) (by intro hc; cases hc)]
        have hAB0 : A.reads (.gate B.id) = 0 := by rw [handA.reads_eq (.gate B.id)]; simp
        rw [hAB0]; rfl
      have hA₁_eq_A₀ : A₀.substGate B.id (.const (c + cB)) = A₀ := by
        rcases hA₀_eq : A₀ with ⟨aid, aop, in1, in2⟩
        rw [hA₀_eq] at hA₀_no_B
        dsimp [GateNode.reads] at hA₀_no_B
        have hw1 : in1.substGate B.id (.const (c + cB)) = in1 := by
          cases in1 with
          | const _ => rfl
          | lit src neg =>
              cases src with
              | var _ => rfl
              | gate gid =>
                  have hne : gid ≠ B.id := fun hc => by subst hc; simp [Wire.reads] at hA₀_no_B
                  simp [Wire.substGate, hne]
        have hw2 : in2.substGate B.id (.const (c + cB)) = in2 := by
          cases in2 with
          | const _ => rfl
          | lit src neg =>
              cases src with
              | var _ => rfl
              | gate gid =>
                  have hne : gid ≠ B.id := fun hc => by subst hc; simp [Wire.reads] at hA₀_no_B
                  simp [Wire.substGate, hne]
        simp [GateNode.substGate, hw1, hw2]
      have hA₀_in_D1 : A₀ ∈ D₁.gates := by
        have hm := mem_foldGateList_of_ne (.const (c + cB)) hWF₀.1 hA₀_mem hB_ne_A.symm
        rwa [hA₁_eq_A₀] at hm
      have hA₀_reads_var : ∀ v : Fin n, A₀.reads (.var v) = if v = xj then 2 else 0 := by
        intro v
        by_cases hv_xi : v = xi
        · subst hv_xi
          have hw0 : (Wire.lit (.var xj : BaseRef n) c).reads (.var v) = 0 := by
            simp [Wire.reads, hne_ij_ref.symm]
          rw [GateNode.reads_substVar_self A v hw0, ite_neg_eq hne_ij]
        · have hne_r : (BaseRef.var v : BaseRef n) ≠ .var xi := fun hc => by injection hc with hc'; exact hv_xi hc'
          rw [GateNode.reads_substVar A xi (.lit (.var xj) c) hne_r,
            handA.reads_eq (.var v), handA.reads_eq (.var xi)]
          by_cases hv_xj : v = xj
          · subst hv_xj; simp [Wire.reads, hne_ij_ref, hne_ij_ref.symm]
          · have hne_j : (BaseRef.var xj : BaseRef n) ≠ .var v := fun hc => by injection hc with hc'; exact hv_xj hc'.symm
            simp [Wire.reads, hne_r.symm, hne_j, hv_xj]
      obtain ⟨restA₀_D1, hfA₀_D1⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_D1.1 hA₀_in_D1
      change findGateSuffix A.id D₁.gates = some (A₀, restA₀_D1) at hfA₀_D1
      have hused_D1 : D₁.usedVars ⊆ C.usedVars \ {xi} := by
        have h1 : D₁.usedVars ⊆ C₀.usedVars :=
          C₀.foldGate_usedVars_subset hWF₀ hfB₀ fun v hv => by simp [Wire.reads] at hv
        have h2 : C₀.usedVars ⊆ (C.usedVars \ {xi}) ∪ {xj} :=
          C.substAffine_usedVars_subset hself_not
        exact Finset.Subset.trans h1 (Finset.Subset.trans h2 (Finset.union_subset (Finset.Subset.refl _) hJ_sub))
      by_cases hc_eq : c = c_hi
      · have hA₀_ev_cA : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x D₁.gates (.gate A.id) = cA := by
          intro x
          have h1 := B2Dag.evalBase_eq_of_mem x hWF_D1.1 hA₀_in_D1
          change B2Dag.evalBase x D₁.gates (.gate A.id) = A₀.evalEnv (B2Dag.evalBase x D₁.gates) at h1
          rw [h1, heval_subst_ij hA_mem, handA.eval_eq]
          rw [ite_pos_eq rfl, ite_neg_eq hne_ij_ref.symm, B2Dag.evalBase_var]
          have halg : ∀ u a b : ZMod 2, ((u + (a + b + 1)) + a) * (u + b) + cA = cA := by
            intro u a b
            have h0 : ((u + (a + b + 1)) + a) * (u + b) = 0 := by revert u a b; decide
            rw [h0, zero_add]
          rw [hc_eq]; exact halg (x xj) aA bA
        have hAid_D1 : A.id ∈ gateIds D₁.gates := mem_gateIds_iff.mpr ⟨A₀, hA₀_in_D1, rfl⟩
        let D₂ := D₁.foldGate A.id (.const cA)
        obtain ⟨hWF_D2, hlen_D2, heval_D2_at⟩ := D₁.foldGate_const_wf_and_eval_at hWF_D1 hAid_D1 cA
        have hused_D2 : D₂.usedVars ⊆ C.usedVars \ {xi} :=
          Finset.Subset.trans
            (D₁.foldGate_usedVars_subset hWF_D1 hfA₀_D1 fun v hv => by simp [Wire.reads] at hv)
            hused_D1
        refine ⟨D₂, hWF_D2, hused_D2,
          fun x hsat => (heval_D2_at (hA₀_ev_cA x)).trans
            ((heval_D1_at (hB₀_ev_all x)).trans (C.substAffine_eval hWF eq hsat)),
          fun _ => ?_⟩
        rw [ite_pos_eq hc_eq]
        have hlen_tot : D₂.gates.length + 2 = C.gates.length := by
          change D₂.gates.length + 1 = D₁.gates.length at hlen_D2
          change D₁.gates.length + 1 = C₀.gates.length at hlen_D1
          omega
        have hgate_drop : (2 : ℝ) = (C.gates.length : ℝ) - (D₂.gates.length : ℝ) := by
          have hcast : (D₂.gates.length : ℝ) + 2 = (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
          linarith
        have hdeg_D2 : ∀ v : Fin n, D₂.varDeg v + A₀.reads (.var v) = D₁.varDeg v := by
          intro v
          have ho := D₁.foldGate_outdeg hWF_D1 (.const cA) hfA₀_D1 (r := .var v)
            (by intro hc; cases hc)
          have hw0 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
          rw [hw0, Nat.mul_zero, add_zero] at ho; exact ho
        have hD2_xi : D₂.varDeg xi = 0 := by
          have h1 := hdeg_D2 xi; have h2 := hdeg_D1 xi; omega
        have hD2_xj : D₂.varDeg xj = 0 := by
          have h1 := hdeg_D2 xj; have h2 := hdeg_D1 xj
          rw [hA₀_reads_var xj, ite_pos_eq rfl] at h1
          rw [hB₀_reads_var xj, ite_pos_eq rfl] at h2
          omega
        have hD2_other : ∀ v : Fin n, v ≠ xi → v ≠ xj → D₂.varDeg v = C.varDeg v := by
          intro v hvi hvj
          have h1 := hdeg_D2 v; have h2 := hdeg_D1 v
          rw [hA₀_reads_var v, ite_neg_eq hvj, add_zero] at h1
          rw [hB₀_reads_var v, ite_neg_eq hvj, add_zero] at h2
          exact h1.trans (h2.trans (hv_other₀ v hvi hvj))
        let Q : Finset (Fin n) := {xi, xj}
        have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
        have hrest0 : ((Finset.univ \ Q).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₂.varDeg v)) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hv
          rw [hD2_other v hv.1 hv.2, sub_self]
        have hQ_sum : (Q.sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₂.varDeg v)) = 12 := by
          dsimp [Q]
          rw [Finset.sum_pair hne_ij, hxi_deg2, hxj_deg2, hD2_xi, hD2_xj]
          simp [B2Dag.varWeight]; norm_num
        linarith
      · have hc_lo : c = aA + bA := by
          have h := zmod2_ne_imp_eq_add_one hc_eq
          dsimp [c_hi] at h
          rw [h, add_assoc (aA + bA) 1 1, zmod2_add_self, add_zero]
        let wA : Wire n := .lit (.var xj) (bA + cA)
        have hA₀_ev_wA : ∀ x : Fin n → ZMod 2,
            wA.evalEnv (B2Dag.evalBase x restA₀_D1) = A₀.evalEnv (B2Dag.evalBase x restA₀_D1) := by
          intro x
          rw [heval_subst_ij hA_mem, handA.eval_eq]
          rw [ite_pos_eq rfl, ite_neg_eq hne_ij_ref.symm]
          dsimp [wA, Wire.evalEnv]
          rw [B2Dag.evalBase_var, hc_lo]
          have halg : ∀ u a b : ZMod 2, u + (b + cA) = ((u + (a + b)) + a) * (u + b) + cA := by
            intro u a b
            have h0 : ((u + (a + b)) + a) * (u + b) = u + b := by revert u a b; decide
            rw [h0, add_assoc]
          exact halg (x xj) aA bA
        let D₂ := D₁.foldGate A.id wA
        have hWF_D2 : D₂.WF := D₁.foldGate_wf hWF_D1 hfA₀_D1 trivial
        have heval_D2 : ∀ x : Fin n → ZMod 2, D₂.eval x = D₁.eval x :=
          D₁.foldGate_eval hWF_D1 hfA₀_D1 trivial hA₀_ev_wA
        have hused_D2 : D₂.usedVars ⊆ C.usedVars \ {xi} :=
          Finset.Subset.trans
            (D₁.foldGate_usedVars_subset hWF_D1 hfA₀_D1 fun v hv => by
              dsimp [wA, Wire.reads] at hv
              by_cases h : v = xj
              · subst h; rw [hA₀_reads_var v, ite_pos_eq rfl]; omega
              · have hne_j : (BaseRef.var xj : BaseRef n) ≠ .var v := fun hc => by injection hc with hc'; exact h hc'.symm
                simp [hne_j] at hv)
            hused_D1
        refine ⟨D₂, hWF_D2, hused_D2,
          fun x hsat => (heval_D2 x).trans
            ((heval_D1_at (hB₀_ev_all x)).trans (C.substAffine_eval hWF eq hsat)),
          fun _ => ?_⟩
        rw [ite_neg_eq hc_eq]
        have hlen_D2 : D₂.gates.length + 1 = D₁.gates.length :=
          D₁.foldGate_gates_length hWF_D1 wA hfA₀_D1
        have hlen_tot : D₂.gates.length + 2 = C.gates.length := by
          change D₁.gates.length + 1 = C₀.gates.length at hlen_D1; omega
        have hgate_drop : (2 : ℝ) = (C.gates.length : ℝ) - (D₂.gates.length : ℝ) := by
          have hcast : (D₂.gates.length : ℝ) + 2 = (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
          linarith
        have hD2_other : ∀ v : Fin n, v ≠ xj → D₂.varDeg v + A₀.reads (.var v) = D₁.varDeg v := by
          intro v hvj
          have ho := D₁.foldGate_outdeg hWF_D1 wA hfA₀_D1 (r := .var v) (by intro hc; cases hc)
          have hne_j : (BaseRef.var xj : BaseRef n) ≠ .var v := fun hc => by injection hc with hc'; exact hvj hc'.symm
          have hw0 : wA.reads (.var v) = 0 := by simp [wA, Wire.reads, hne_j]
          rw [hw0, Nat.mul_zero, add_zero] at ho; exact ho
        have hD2_xi : D₂.varDeg xi = 0 := by
          have h1 := hD2_other xi hne_ij; have h2 := hdeg_D1 xi; omega
        let Q : Finset (Fin n) := {xi, xj}
        have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
        have hrest0 : ((Finset.univ \ Q).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₂.varDeg v)) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hv
          have h1 := hD2_other v hv.2; have h2 := hdeg_D1 v
          rw [hA₀_reads_var v, ite_neg_eq hv.2, add_zero] at h1
          rw [hB₀_reads_var v, ite_neg_eq hv.2, add_zero] at h2
          rw [h1.trans (h2.trans (hv_other₀ v hv.1 hv.2)), sub_self]
        have hQ_ge : (29 : ℝ) / 5 ≤ (Q.sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₂.varDeg v)) := by
          dsimp [Q]
          rw [Finset.sum_pair hne_ij, hxi_deg2, hD2_xi]
          have hxi_w : B2Dag.varWeight 2 - B2Dag.varWeight 0 = 6 := by simp [B2Dag.varWeight]
          have hxj_w : -(1 : ℝ) / 5 ≤ B2Dag.varWeight (C.varDeg xj) - B2Dag.varWeight (D₂.varDeg xj) :=
            B2Dag.varWeight_pos_drop_ge (by omega)
          linarith
        linarith
    let Sbranch : ZMod 2 → NormState n := fun c =>
      NormState.ofDag (hbranch c).choose (hbranch c).choose_spec.1
    refine ⟨mkPlan1_ordered xi {xj} c_hi Sbranch ((63 : ℝ) / 5) ((33 : ℝ) / 5), ?_⟩
    refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi {xj} c_hi Sbranch ((63 : ℝ) / 5) ((33 : ℝ) / 5)
      hxi_used hJ_sub
      (fun c => Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hbranch c).choose_spec.2.1)
      (fun c x hsat => (NormState.ofDag_eval _ _ x).trans ((hbranch c).choose_spec.2.2.1 x hsat))
      (by norm_num) (by norm_num) (by norm_num)
      (normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (hbranch c_hi).choose (hbranch c_hi).choose_spec.1
        fun hntD _ => by simpa using (hbranch c_hi).choose_spec.2.2.2 hntD)
      (fun c hne => normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (hbranch c).choose
        (hbranch c).choose_spec.1 fun hntD _ => by
          have hb := (hbranch c).choose_spec.2.2.2 hntD
          have hite : (if c = c_hi then (63 : ℝ) / 5 else 33 / 5) = 33 / 5 := by simp [hne]
          linarith)
  · -- **Subcase 5.1.2**: `B` is `.and2 (.var xi) (.var xj) aB bB cB`!
    have hro_xj : r_o = .var xj := by
      have hr := handB.reads_eq (.var xj)
      rw [ite_neg_eq hne_ij_ref] at hr
      by_cases h : r_o = .var xj; exact h; simp [h] at hr; omega
    subst hro_xj
    by_cases ha_eq : aA = aB
    · subst ha_eq
      have hlo : ∀ b : ZMod 2,
          let D := foldConstSet (C.readersOf (.var xi)) (C.substAffine ⟨xi, ∅, b⟩)
          D.WF ∧
          D.usedVars ⊆ C.usedVars \ {xi} ∧
          (∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b).Sat x → D.eval x = C.eval x) ∧
          (D.isNontrivial = true →
            (33 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D.gates.length : ℝ)) +
              ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)))) := by
        intro b
        let C₁ := C.substAffine ⟨xi, ∅, b⟩
        let K_xi := C.readersOf (.var xi)
        obtain ⟨hWF₁, _, hids₁, hlen₁, hxi0₁, hv_other₁, _, _, hconst₁, hnoChain₁⟩ :=
          substBit_props hWF hnorm xi b
        have hK_sub₁ : K_xi ⊆ gateIds C₁.gates := hids₁.symm ▸ C.readersOf_subset_gateIds (.var xi)
        have hK_card : K_xi.card = 2 :=
          (C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.var xi)).trans hxi_deg2
        have hfsp := foldConstSet_spec K_xi C₁ hWF₁ hK_sub₁ hconst₁ hnoChain₁
        have hfw := foldConstSet_weight_drop K_xi C₁ hWF₁ hK_sub₁ hconst₁ hnoChain₁
        have huns0 : unsafeConstGates K_xi C₁ = ∅ :=
          unsafeConstGates_readersOf_var_empty hWF hnorm hnot0 hnot1 hnot3 xi b
        have hused₁ : C₁.usedVars ⊆ C.usedVars \ {xi} := by
          have h := C.substAffine_usedVars_subset (eq := ⟨xi, ∅, b⟩) (Finset.notMem_empty xi)
          simpa using h
        refine ⟨hfsp.1, Finset.Subset.trans hfsp.2.2.1 hused₁,
          fun x hsat => (hfsp.2.1 x).trans (C.substAffine_eval hWF ⟨xi, ∅, b⟩ hsat), fun _ => ?_⟩
        have hlen_D : (foldConstSet K_xi C₁).gates.length + 2 = C.gates.length := by
          have hl := hfsp.2.2.2.1; have hl₁ : C₁.gates.length = C.gates.length := hlen₁; omega
        have hgate_drop : (2 : ℝ) = (C.gates.length : ℝ) - ((foldConstSet K_xi C₁).gates.length : ℝ) := by
          have hcast : ((foldConstSet K_xi C₁).gates.length : ℝ) + 2 = (C.gates.length : ℝ) := by
            exact_mod_cast hlen_D
          linarith
        have hC_C₁_w :
            (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (C₁.varDeg v)) = 6 := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xi)]
          have h1 : B2Dag.varWeight (C.varDeg xi) - B2Dag.varWeight (C₁.varDeg xi) = 6 := by
            rw [hxi_deg2, hxi0₁]; simp [B2Dag.varWeight]
          have h2 : ((Finset.univ.erase xi).sum fun v =>
              B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C₁.varDeg v)) = 0 :=
            Finset.sum_eq_zero fun v hv => by rw [hv_other₁ v (Finset.mem_erase.mp hv).1, sub_self]
          rw [h1, h2, add_zero]
        rw [huns0] at hfw; simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hfw
        linarith
      let C₁ := C.substAffine ⟨xi, ∅, aA⟩
      obtain ⟨hWF₁, hC₁_gates, hids₁, hlen₁, hxi0₁, hv_other₁, _, _, _, _⟩ :=
        substBit_props hWF hnorm xi aA
      have hA_C1 : A.id ∈ gateIds C₁.gates := hids₁.symm ▸ mem_gateIds_iff.mpr ⟨A, hA_mem, rfl⟩
      let D_a := C₁.foldGate A.id (.const cA)
      obtain ⟨hWF_Da, hlen_Da, heval_Da_at⟩ := C₁.foldGate_const_wf_and_eval_at hWF₁ hA_C1 cA
      have hB_Da : B.id ∈ gateIds D_a.gates := by
        change B.id ∈ gateIds (foldGateList A.id (.const cA) C₁.gates)
        rw [gateIds_foldGateList A.id (.const cA) hWF₁.1]
        exact Finset.mem_erase.mpr ⟨hB_ne_A, hids₁.symm ▸ mem_gateIds_iff.mpr ⟨B, hB_mem, rfl⟩⟩
      let D_hi := D_a.foldGate B.id (.const cB)
      obtain ⟨hWF_hi, hlen_hi, heval_hi_at⟩ := D_a.foldGate_const_wf_and_eval_at hWF_Da hB_Da cB
      obtain ⟨qa1, na1, qa2, na2, hi1A, hi2A, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hA_mem
      obtain ⟨qb1, nb1, qb2, nb2, hi1B, hi2B, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hB_mem
      have hA_ev : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₁.gates (.gate A.id) = cA := by
        intro x
        let A₁ := A.substVar xi (.const aA)
        have hm : A₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hA_mem
        have h1 := B2Dag.evalBase_eq_of_mem x hWF₁.1 hm
        change B2Dag.evalBase x C₁.gates (.gate A.id) = A₁.evalEnv (B2Dag.evalBase x C₁.gates) at h1
        rw [h1]
        have hcw := collapseConstWire_of_isAnd2 handA hi1A hi2A (g' := A₁) (u := aA) rfl
          (fun hq => by simp [A₁, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
          (fun hq => by simp [A₁, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
        have hev := (collapseConstWire_spec hcw.1).1 (B2Dag.evalBase x C₁.gates)
        rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
      let B₁ := B.substVar xi (.const aA)
      have hB₁_mem : B₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hB_mem
      have hB₁_no_A : B₁.reads (.gate A.id) = 0 := by
        rw [GateNode.reads_substVar B xi (.const aA) (by intro hc; cases hc)]
        have h0 : B.reads (.gate A.id) = 0 := by rw [handB.reads_eq (.gate A.id)]; simp
        rw [h0]; rfl
      have hB₁_subA : B₁.substGate A.id (.const cA) = B₁ := by
        rcases hB₁_eq : B₁ with ⟨bid, bop, in1, in2⟩
        rw [hB₁_eq] at hB₁_no_A; dsimp [GateNode.reads] at hB₁_no_A
        have hw1 : in1.substGate A.id (.const cA) = in1 := by
          cases in1 with
          | const _ => rfl
          | lit src neg =>
              cases src with
              | var _ => rfl
              | gate gid =>
                  have hne : gid ≠ A.id := fun hc => by subst hc; simp [Wire.reads] at hB₁_no_A
                  simp [Wire.substGate, hne]
        have hw2 : in2.substGate A.id (.const cA) = in2 := by
          cases in2 with
          | const _ => rfl
          | lit src neg =>
              cases src with
              | var _ => rfl
              | gate gid =>
                  have hne : gid ≠ A.id := fun hc => by subst hc; simp [Wire.reads] at hB₁_no_A
                  simp [Wire.substGate, hne]
        simp [GateNode.substGate, hw1, hw2]
      have hB₁_in_Da : B₁ ∈ D_a.gates := by
        have hm := mem_foldGateList_of_ne (.const cA) hWF₁.1 hB₁_mem hB_ne_A
        rwa [hB₁_subA] at hm
      have hB_ev : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x D_a.gates (.gate B.id) = cB := by
        intro x
        have h1 := B2Dag.evalBase_eq_of_mem x hWF_Da.1 hB₁_in_Da
        change B2Dag.evalBase x D_a.gates (.gate B.id) = B₁.evalEnv (B2Dag.evalBase x D_a.gates) at h1
        rw [h1]
        have hcw := collapseConstWire_of_isAnd2 handB hi1B hi2B (g' := B₁) (u := aA) rfl
          (fun hq => by simp [B₁, GateNode.substVar, hi1B, hq, Wire.substVar, Wire.addConst])
          (fun hq => by simp [B₁, GateNode.substVar, hi2B, hq, Wire.substVar, Wire.addConst])
        have hev := (collapseConstWire_spec hcw.1).1 (B2Dag.evalBase x D_a.gates)
        rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
      let A₁ := A.substVar xi (.const aA)
      have hA₁_mem : A₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hA_mem
      obtain ⟨restA₁, hfA₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁.1 hA₁_mem
      change findGateSuffix A.id C₁.gates = some (A₁, restA₁) at hfA₁
      obtain ⟨restB₁_Da, hfB₁_Da⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_Da.1 hB₁_in_Da
      change findGateSuffix B.id D_a.gates = some (B₁, restB₁_Da) at hfB₁_Da
      have hused_hi : D_hi.usedVars ⊆ C.usedVars \ {xi} := by
        have h1 : D_hi.usedVars ⊆ D_a.usedVars :=
          D_a.foldGate_usedVars_subset hWF_Da hfB₁_Da fun v hv => by simp [Wire.reads] at hv
        have h2 : D_a.usedVars ⊆ C₁.usedVars :=
          C₁.foldGate_usedVars_subset hWF₁ hfA₁ fun v hv => by simp [Wire.reads] at hv
        have h3 : C₁.usedVars ⊆ C.usedVars \ {xi} := by
          have h := C.substAffine_usedVars_subset (eq := ⟨xi, ∅, aA⟩) (Finset.notMem_empty xi)
          simpa using h
        exact Finset.Subset.trans h1 (Finset.Subset.trans h2 h3)
      have hdrop_hi : D_hi.isNontrivial = true →
          (63 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D_hi.gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (D_hi.varDeg v))) := by
        intro _
        have hlen_tot : D_hi.gates.length + 2 = C.gates.length := by
          change D_hi.gates.length + 1 = D_a.gates.length at hlen_hi
          change D_a.gates.length + 1 = C₁.gates.length at hlen_Da
          have hl₁ : C₁.gates.length = C.gates.length := hlen₁
          omega
        have hgate_drop : (2 : ℝ) = (C.gates.length : ℝ) - (D_hi.gates.length : ℝ) := by
          have hcast : (D_hi.gates.length : ℝ) + 2 = (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
          linarith
        have hdeg_hi : ∀ v : Fin n, D_hi.varDeg v + B₁.reads (.var v) + A₁.reads (.var v) = C₁.varDeg v := by
          intro v
          have ho2 := D_a.foldGate_outdeg hWF_Da (.const cB) hfB₁_Da (r := .var v) (by intro hc; cases hc)
          have ho1 := C₁.foldGate_outdeg hWF₁ (.const cA) hfA₁ (r := .var v) (by intro hc; cases hc)
          have hw2 : (Wire.const cB : Wire n).reads (.var v) = 0 := rfl
          have hw1 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
          rw [hw2, Nat.mul_zero, add_zero] at ho2
          rw [hw1, Nat.mul_zero, add_zero] at ho1
          change D_hi.varDeg v + B₁.reads (.var v) = D_a.varDeg v at ho2
          change D_a.varDeg v + A₁.reads (.var v) = C₁.varDeg v at ho1
          omega
        have hhi_xi : D_hi.varDeg xi = 0 := by have := hdeg_hi xi; have h0 : C₁.varDeg xi = 0 := hxi0₁; omega
        have hhi_xj : D_hi.varDeg xj = 0 := by
          have h := hdeg_hi xj
          have hA_xj : A₁.reads (.var xj) = 1 := by
            rw [GateNode.reads_substVar A xi (.const aA) hne_ij_ref.symm,
              handA.reads_eq (.var xj), ite_neg_eq hne_ij_ref, ite_pos_eq rfl]
            rfl
          have hB_xj : B₁.reads (.var xj) = 1 := by
            rw [GateNode.reads_substVar B xi (.const aA) hne_ij_ref.symm, hB_rxj]
            rfl
          have hC1_xj : C₁.varDeg xj = 2 := (hv_other₁ xj hne_ij.symm).trans hxj_deg2
          omega
        have hhi_other : ∀ v : Fin n, v ≠ xi → v ≠ xj → D_hi.varDeg v = C.varDeg v := by
          intro v hvi hvj
          have h := hdeg_hi v
          have hne_r : (BaseRef.var v : BaseRef n) ≠ .var xi := fun hc => by injection hc with hc'; exact hvi hc'
          have hne_rj : (BaseRef.var v : BaseRef n) ≠ .var xj := fun hc => by injection hc with hc'; exact hvj hc'
          have hA_v0 : A₁.reads (.var v) = 0 := by
            rw [GateNode.reads_substVar A xi (.const aA) hne_r, handA.reads_eq (.var v),
              ite_neg_eq hne_r.symm, ite_neg_eq hne_rj.symm]
            rfl
          have hB_v0 : B₁.reads (.var v) = 0 := by
            rw [GateNode.reads_substVar B xi (.const aA) hne_r, handB.reads_eq (.var v),
              ite_neg_eq hne_r.symm, ite_neg_eq hne_rj.symm]
            rfl
          rw [hA_v0, hB_v0, add_zero, add_zero, hv_other₁ v hvi] at h
          exact h
        let Q : Finset (Fin n) := {xi, xj}
        have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
        have hrest0 : ((Finset.univ \ Q).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D_hi.varDeg v)) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hv
          rw [hhi_other v hv.1 hv.2, sub_self]
        have hQ_sum : (Q.sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D_hi.varDeg v)) = 12 := by
          dsimp [Q]
          rw [Finset.sum_pair hne_ij, hxi_deg2, hxj_deg2, hhi_xi, hhi_xj]
          simp [B2Dag.varWeight]; norm_num
        linarith
      let Sbranch : ZMod 2 → NormState n := fun b =>
        if b = aA then NormState.ofDag D_hi hWF_hi
        else NormState.ofDag (foldConstSet (C.readersOf (.var xi)) (C.substAffine ⟨xi, ∅, b⟩)) (hlo b).1
      refine ⟨mkPlan1_ordered xi ∅ aA Sbranch ((63 : ℝ) / 5) ((33 : ℝ) / 5), ?_⟩
      refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ aA Sbranch ((63 : ℝ) / 5) ((33 : ℝ) / 5)
        hxi_used (Finset.empty_subset _)
        (fun b => ?_) (fun b x hsat => ?_)
        (by norm_num) (by norm_num) (by norm_num)
        (fun hnt_hi => ?_) (fun b hne => ?_)
      · dsimp [Sbranch]
        by_cases hb : b = aA
        · rw [ite_pos_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_hi
        · rw [ite_neg_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hlo b).2.1
      · dsimp [Sbranch]
        by_cases hb : b = aA
        · subst hb; rw [ite_pos_eq rfl]
          exact (NormState.ofDag_eval _ _ x).trans
            ((heval_hi_at (hB_ev x)).trans ((heval_Da_at (hA_ev x)).trans
              (C.substAffine_eval hWF ⟨xi, ∅, b⟩ hsat)))
        · rw [ite_neg_eq hb]
          exact (NormState.ofDag_eval _ _ x).trans ((hlo b).2.2.1 x hsat)
      · dsimp [Sbranch] at hnt_hi ⊢; rw [ite_pos_eq rfl] at hnt_hi ⊢
        exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt D_hi hWF_hi
          (fun hntD _ => hdrop_hi hntD) hnt_hi
      · dsimp [Sbranch]; rw [ite_neg_eq hne]
        exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _ (hlo b).1
          fun hntD _ => (hlo b).2.2.2 hntD
    · exact twoAndGates_diffBit_plan ⟨C, hWF, hnorm⟩ hnt hxi_deg2 hA_mem hB_mem
        hB_ne_A.symm handA handB ha_eq

/-- **Subcase 5.2.1 (`B.id ≠ C'.id`, at least one of `B, C'` is an `AND`-gate)**:
handles `B` as an `AND`-gate `(xi ⊕ aB)(rB ⊕ bB) ⊕ cB` (symmetric in `(xi, B)` vs `(xj, C')`). -/
theorem case5_2_1_left_and_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot1 : ¬ IsCase1 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A B Cp : GateNode n}
    (hA_mem : A ∈ S.1.gates) (hB_mem : B ∈ S.1.gates) (hCp_mem : Cp ∈ S.1.gates)
    (hB_ne_A : B.id ≠ A.id) (hCp_ne_A : Cp.id ≠ A.id) (hB_ne_Cp : B.id ≠ Cp.id)
    {xi xj : Fin n} (hne_ij : xi ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2) (hxj_deg2 : S.1.varDeg xj = 2)
    {aA bA cA : ZMod 2} (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA)
    {rB : BaseRef n} {aB bB cB : ZMod 2}
    (handB : IsAnd2Gate B (.var xi) rB aB bB cB)
    (hCp_rxj : Cp.reads (.var xj) = 1)
    (hno_other_xi : ∀ g ∈ S.1.gates, g.id ≠ A.id → g.id ≠ B.id → g.reads (.var xi) = 0)
    (hno_other_xj : ∀ g ∈ S.1.gates, g.id ≠ A.id → g.id ≠ Cp.id → g.reads (.var xj) = 0) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  by_cases ha_ne : aA ≠ aB
  · exact twoAndGates_diffBit_plan S hnt hxi_deg2 hA_mem hB_mem hB_ne_A.symm handA handB ha_ne
  · push Not at ha_ne
    subst ha_ne
    rcases S with ⟨C, hWF, hnorm⟩
    change C.isNontrivial = true at hnt
    change ¬ IsCase0 C at hnot0; change ¬ IsCase1 C at hnot1; change ¬ IsCase3 C at hnot3
    change A ∈ C.gates at hA_mem; change B ∈ C.gates at hB_mem; change Cp ∈ C.gates at hCp_mem
    change C.varDeg xi = 2 at hxi_deg2; change C.varDeg xj = 2 at hxj_deg2
    have hxi_used : xi ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
    have hxj_used : xj ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
    have hne_ij_ref : (BaseRef.var xi : BaseRef n) ≠ .var xj := by
      intro hc; injection hc with hc'; exact hne_ij hc'
    have hbit_lo : ∀ (v : Fin n), C.varDeg v = 2 → ∀ (b : ZMod 2),
        let D := foldConstSet (C.readersOf (.var v)) (C.substAffine ⟨v, ∅, b⟩)
        D.WF ∧
        D.usedVars ⊆ C.usedVars \ {v} ∧
        (∀ x : Fin n → ZMod 2, (AffineEq.mk v ∅ b).Sat x → D.eval x = C.eval x) ∧
        (D.isNontrivial = true →
          (40 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D.gates.length : ℝ)) +
            ((Finset.univ.sum fun u => B2Dag.varWeight (C.varDeg u)) -
              (Finset.univ.sum fun u => B2Dag.varWeight (D.varDeg u)))) := by
      intro v hv2 b
      let C₁ := C.substAffine ⟨v, ∅, b⟩
      let K_v := C.readersOf (.var v)
      obtain ⟨hWF₁, _, hids₁, hlen₁, hv0₁, hv_other₁, _, _, hconst₁, hnoChain₁⟩ :=
        substBit_props hWF hnorm v b
      have hK_sub₁ : K_v ⊆ gateIds C₁.gates := hids₁.symm ▸ C.readersOf_subset_gateIds (.var v)
      have hK_card : K_v.card = 2 :=
        (C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.var v)).trans hv2
      have hfsp := foldConstSet_spec K_v C₁ hWF₁ hK_sub₁ hconst₁ hnoChain₁
      have hfw := foldConstSet_weight_drop K_v C₁ hWF₁ hK_sub₁ hconst₁ hnoChain₁
      have huns0 : unsafeConstGates K_v C₁ = ∅ :=
        unsafeConstGates_readersOf_var_empty hWF hnorm hnot0 hnot1 hnot3 v b
      have hused₁ : C₁.usedVars ⊆ C.usedVars \ {v} := by
        have h := C.substAffine_usedVars_subset (eq := ⟨v, ∅, b⟩) (Finset.notMem_empty v)
        simpa using h
      refine ⟨hfsp.1, Finset.Subset.trans hfsp.2.2.1 hused₁,
        fun x hsat => (hfsp.2.1 x).trans (C.substAffine_eval hWF ⟨v, ∅, b⟩ hsat), fun _ => ?_⟩
      have hlen_D : (foldConstSet K_v C₁).gates.length + 2 = C.gates.length := by
        have hl := hfsp.2.2.2.1; have hl₁ : C₁.gates.length = C.gates.length := hlen₁; omega
      have hgate_drop : (2 : ℝ) = (C.gates.length : ℝ) - ((foldConstSet K_v C₁).gates.length : ℝ) := by
        have hcast : ((foldConstSet K_v C₁).gates.length : ℝ) + 2 = (C.gates.length : ℝ) := by
          exact_mod_cast hlen_D
        linarith
      have hC_C₁_w :
          (Finset.univ.sum fun u => B2Dag.varWeight (C.varDeg u)) -
            (Finset.univ.sum fun u => B2Dag.varWeight (C₁.varDeg u)) = 6 := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        have h1 : B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C₁.varDeg v) = 6 := by
          rw [hv2, hv0₁]; simp [B2Dag.varWeight]
        have h2 : ((Finset.univ.erase v).sum fun u =>
            B2Dag.varWeight (C.varDeg u) - B2Dag.varWeight (C₁.varDeg u)) = 0 :=
          Finset.sum_eq_zero fun u hu => by rw [hv_other₁ u (Finset.mem_erase.mp hu).1, sub_self]
        rw [h1, h2, add_zero]
      rw [huns0] at hfw; simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hfw
      linarith
    obtain ⟨qa1, na1, qa2, na2, hi1A, hi2A, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hA_mem
    obtain ⟨qb1, nb1, qb2, nb2, hi1B, hi2B, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hB_mem
    have hA_no_B : A.reads (.gate B.id) = 0 := by rw [handA.reads_eq (.gate B.id)]; simp
    by_cases hchain11 : C.readersOf (.gate A.id) = ({B.id} : Finset ℕ) ∧ C.outdeg (.gate B.id) = 1
    · obtain ⟨hRA_eq, hdB_1⟩ := hchain11
      have hB_in_RA : B.id ∈ C.readersOf (.gate A.id) := by
        rw [hRA_eq]; exact Finset.mem_singleton_self _
      have hB_rA : 1 ≤ B.reads (.gate A.id) := by
        simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hB_in_RA
        obtain ⟨B', ⟨hB'_mem, hr⟩, hid⟩ := hB_in_RA
        have heq := gate_eq_of_mem_wf hWF.1 hB_mem hB'_mem hid.symm
        subst heq; exact hr
      have hrB_eq : rB = .gate A.id := by
        have hr := handB.reads_eq (.gate A.id)
        by_cases h : rB = .gate A.id; exact h; simp [h] at hr; omega
      subst hrB_eq
      rcases classify_reader_of_var hnorm hCp_mem (by omega : 1 ≤ Cp.reads (.var xj)) with
        ⟨rCp, cCp, hxorCp⟩ | ⟨rCp, aCp, bCp, cCp, handCp⟩
      · by_cases hgadget : cA ≠ bB ∧ rCp = .gate B.id ∧ C.out.reads (.gate A.id) = 0 ∧
            C.out.reads (.gate B.id) = 0
        · obtain ⟨hcA_ne_bB, hrCp_B, houtA0, houtB0⟩ := hgadget
          subst hrCp_B
          have hcA_bB_1 : cA + bB = 1 := by
            have h := zmod2_ne_imp_eq_add_one hcA_ne_bB
            rw [h, add_comm bB 1, add_assoc, zmod2_add_self, add_zero]
          let c_hi : ZMod 2 := aA + bA + 1
          have hJ_sub : ({xj} : Finset (Fin n)) ⊆ C.usedVars \ {xi} := by
            intro v hv; rw [Finset.mem_singleton.mp hv]
            exact Finset.mem_sdiff.mpr ⟨hxj_used, Finset.notMem_singleton.mpr hne_ij.symm⟩
          have hgad_branch : ∀ c : ZMod 2,
              ∃ D : B2Dag n,
                D.WF ∧
                D.usedVars ⊆ C.usedVars \ {xi} ∧
                (∀ x : Fin n → ZMod 2, (AffineEq.mk xi {xj} c).Sat x → D.eval x = C.eval x) ∧
                (D.isNontrivial = true →
                  (if c = c_hi then (63 : ℝ) / 5 else (33 : ℝ) / 5) ≤
                    ((C.gates.length : ℝ) - (D.gates.length : ℝ)) +
                      ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                        (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)))) := by
            intro c
            let eq : AffineEq n := ⟨xi, {xj}, c⟩
            let C₀ := C.substAffine eq
            have hself_not : eq.lhs ∉ eq.rhs := by simp [eq, hne_ij]
            have hWF₀ : C₀.WF := C.substAffine_wf hWF eq
            have hwRep_eq : (buildXorChain C.freshGateId eq.rhs.toList).2.addConst eq.cst =
                .lit (.var xj) c := by
              dsimp [eq]; simp [Finset.toList_singleton, buildXorChain, Wire.addConst]
            have hsub_nil : (buildXorChain C.freshGateId eq.rhs.toList).1 = [] := by
              dsimp [eq]; simp [Finset.toList_singleton, buildXorChain]
            have hC₀_gates : C₀.gates = C.gates.map (fun g => g.substVar xi (.lit (.var xj) c)) := by
              change (C.gates.map _) ++ (buildXorChain C.freshGateId eq.rhs.toList).1 = _
              rw [hwRep_eq, hsub_nil, List.append_nil]
            have hlen₀ : C₀.gates.length = C.gates.length := by rw [hC₀_gates, List.length_map]
            have hxi0₀ : C₀.varDeg xi = 0 := (C.substAffine_varDeg_lhs hself_not).1
            have hv_other₀ : ∀ v : Fin n, v ≠ xi → v ≠ xj → C₀.varDeg v = C.varDeg v := by
              intro v hvi hvj
              have hd := C.substAffine_varDeg_other eq hvi
              change C₀.varDeg v = C.varDeg v +
                (if ({xj} : Finset (Fin n)).card ≤ 1 then
                  C.varDeg xi * (if v ∈ ({xj} : Finset (Fin n)) then 1 else 0)
                 else if v ∈ ({xj} : Finset (Fin n)) then 1 else 0) at hd
              simp [hvj] at hd; exact hd
            have heval_subst_ij : ∀ {g : GateNode n}, g ∈ C.gates →
                ∀ env : BaseRef n → ZMod 2,
                  (g.substVar xi (.lit (.var xj) c)).evalEnv env =
                    g.evalEnv (fun r => if r = .var xi then env (.var xj) + c else env r) := by
              intro g hg env
              let env₂ : BaseRef n → ZMod 2 := fun r => if r = .var xi then env (.var xj) + c else env r
              obtain ⟨rest_g, hfg⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hg
              obtain ⟨_, _, _, hvalg, _, _, hsubg⟩ := findGateSuffix_some_props hWF.1 hfg
              have hval_all : g.InputsValid (gateIds C.gates) :=
                GateNode.inputsValid_mono (Finset.Subset.trans hsubg (Finset.erase_subset _ _)) hvalg
              have h1 : (g.in1.substVar xi (.lit (.var xj) c)).evalEnv env = g.in1.evalEnv env₂ := by
                refine Wire.evalEnv_substVar _ _ xi (.lit (.var xj) c) g.in1 hval_all.1
                  (fun u hu => ?_) (fun _ _ => by dsimp [env₂]) (by dsimp [env₂, Wire.evalEnv]; rw [ite_pos_eq rfl])
                have hne_r : (BaseRef.var u : BaseRef n) ≠ .var xi := fun hc => by injection hc with hc'; exact hu hc'
                dsimp [env₂]; rw [ite_neg_eq hne_r]
              have h2 : (g.in2.substVar xi (.lit (.var xj) c)).evalEnv env = g.in2.evalEnv env₂ := by
                refine Wire.evalEnv_substVar _ _ xi (.lit (.var xj) c) g.in2 hval_all.2
                  (fun u hu => ?_) (fun _ _ => by dsimp [env₂]) (by dsimp [env₂, Wire.evalEnv]; rw [ite_pos_eq rfl])
                have hne_r : (BaseRef.var u : BaseRef n) ≠ .var xi := fun hc => by injection hc with hc'; exact hu hc'
                dsimp [env₂]; rw [ite_neg_eq hne_r]
              dsimp [GateNode.substVar, GateNode.evalEnv]; rw [h1, h2]
            let A₀ := A.substVar xi (.lit (.var xj) c)
            let B₀ := B.substVar xi (.lit (.var xj) c)
            let Cp₀ := Cp.substVar xi (.lit (.var xj) c)
            have hA₀_mem : A₀ ∈ C₀.gates := by rw [hC₀_gates]; exact List.mem_map_of_mem hA_mem
            have hB₀_mem : B₀ ∈ C₀.gates := by rw [hC₀_gates]; exact List.mem_map_of_mem hB_mem
            have hCp₀_mem : Cp₀ ∈ C₀.gates := by rw [hC₀_gates]; exact List.mem_map_of_mem hCp_mem
            have hA₀_ev : ∀ x : Fin n → ZMod 2,
                B2Dag.evalBase x C₀.gates (.gate A.id) = ((x xj + c) + aA) * (x xj + bA) + cA := by
              intro x
              have h1 := B2Dag.evalBase_eq_of_mem x hWF₀.1 hA₀_mem
              change B2Dag.evalBase x C₀.gates (.gate A.id) = A₀.evalEnv (B2Dag.evalBase x C₀.gates) at h1
              rw [h1, heval_subst_ij hA_mem, handA.eval_eq,
                ite_pos_eq rfl, ite_neg_eq hne_ij_ref.symm, B2Dag.evalBase_var]
            have hB₀_ev : ∀ x : Fin n → ZMod 2,
                B2Dag.evalBase x C₀.gates (.gate B.id) =
                  ((x xj + c) + aA) * (B2Dag.evalBase x C₀.gates (.gate A.id) + bB) + cB := by
              intro x
              have h1 := B2Dag.evalBase_eq_of_mem x hWF₀.1 hB₀_mem
              change B2Dag.evalBase x C₀.gates (.gate B.id) = B₀.evalEnv (B2Dag.evalBase x C₀.gates) at h1
              rw [h1, heval_subst_ij hB_mem, handB.eval_eq,
                ite_pos_eq rfl, ite_neg_eq (by intro hc; cases hc), B2Dag.evalBase_var]
            have hCp₀_ev : ∀ x : Fin n → ZMod 2,
                B2Dag.evalBase x C₀.gates (.gate Cp.id) =
                  x xj + B2Dag.evalBase x C₀.gates (.gate B.id) + cCp := by
              intro x
              have h1 := B2Dag.evalBase_eq_of_mem x hWF₀.1 hCp₀_mem
              change B2Dag.evalBase x C₀.gates (.gate Cp.id) = Cp₀.evalEnv (B2Dag.evalBase x C₀.gates) at h1
              rw [h1, heval_subst_ij hCp_mem, hxorCp.eval_eq,
                ite_neg_eq hne_ij_ref.symm, ite_neg_eq (by intro hc; cases hc), B2Dag.evalBase_var]
            by_cases hc_eq : c = c_hi
            · let c_cp_val : ZMod 2 := bA + 1 + cB + cCp
              have hA_val : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₀.gates (.gate A.id) = cA := by
                intro x; rw [hA₀_ev x, hc_eq]
                have halg : ∀ u a b : ZMod 2, ((u + (a + b + 1)) + a) * (u + b) + cA = cA := by
                  intro u a b
                  have h0 : ((u + (a + b + 1)) + a) * (u + b) = 0 := by revert u a b; decide
                  rw [h0, zero_add]
                exact halg (x xj) aA bA
              have hCp_val : ∀ x : Fin n → ZMod 2,
                  B2Dag.evalBase x C₀.gates (.gate Cp.id) = c_cp_val := by
                intro x
                rw [hCp₀_ev x, hB₀_ev x, hA_val x, hcA_bB_1, mul_one, hc_eq]
                dsimp [c_cp_val]
                have halg : ∀ u a b cb cp : ZMod 2,
                    u + (((u + (a + b + 1)) + a) + cb) + cp = b + 1 + cb + cp := by
                  intro u a b cb cp
                  rcases zmod2_cases u with rfl | rfl <;>
                    rcases zmod2_cases a with rfl | rfl <;>
                    rcases zmod2_cases b with rfl | rfl <;>
                    rcases zmod2_cases cb with rfl | rfl <;>
                    rcases zmod2_cases cp with rfl | rfl <;> rfl
                exact halg (x xj) aA bA cB cCp
              have hCp_in_C0 : Cp.id ∈ gateIds C₀.gates := mem_gateIds_iff.mpr ⟨Cp₀, hCp₀_mem, rfl⟩
              let D₁ := C₀.foldGate Cp.id (.const c_cp_val)
              obtain ⟨hWF_D1, hlen_D1, heval_D1_at⟩ :=
                C₀.foldGate_const_wf_and_eval_at hWF₀ hCp_in_C0 c_cp_val
              have hA₀_no_Cp : A₀.reads (.gate Cp.id) = 0 := by
                rw [GateNode.reads_substVar A xi (.lit (.var xj) c) (by intro hc; cases hc)]
                have h0 : A.reads (.gate Cp.id) = 0 := by rw [handA.reads_eq (.gate Cp.id)]; simp
                rw [h0]; rfl
              have hA₀_subCp : A₀.substGate Cp.id (.const c_cp_val) = A₀ := by
                rcases hA_eq : A₀ with ⟨aid, aop, in1, in2⟩
                rw [hA_eq] at hA₀_no_Cp; dsimp [GateNode.reads] at hA₀_no_Cp
                have hw1 : in1.substGate Cp.id (.const c_cp_val) = in1 := by
                  cases in1 with
                  | const _ => rfl
                  | lit src neg =>
                      cases src with
                      | var _ => rfl
                      | gate gid =>
                          have hne : gid ≠ Cp.id := fun hc => by subst hc; simp [Wire.reads] at hA₀_no_Cp
                          simp [Wire.substGate, hne]
                have hw2 : in2.substGate Cp.id (.const c_cp_val) = in2 := by
                  cases in2 with
                  | const _ => rfl
                  | lit src neg =>
                      cases src with
                      | var _ => rfl
                      | gate gid =>
                          have hne : gid ≠ Cp.id := fun hc => by subst hc; simp [Wire.reads] at hA₀_no_Cp
                          simp [Wire.substGate, hne]
                simp [GateNode.substGate, hw1, hw2]
              have hA₀_in_D1 : A₀ ∈ D₁.gates := by
                have hm := mem_foldGateList_of_ne (.const c_cp_val) hWF₀.1 hA₀_mem hCp_ne_A.symm
                rwa [hA₀_subCp] at hm
              have hA_val_D1 : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x D₁.gates (.gate A.id) = cA := by
                intro x
                have h1 := B2Dag.evalBase_eq_of_mem x hWF_D1.1 hA₀_in_D1
                change B2Dag.evalBase x D₁.gates (.gate A.id) = A₀.evalEnv (B2Dag.evalBase x D₁.gates) at h1
                rw [h1, heval_subst_ij hA_mem, handA.eval_eq,
                  ite_pos_eq rfl, ite_neg_eq hne_ij_ref.symm, B2Dag.evalBase_var, hc_eq]
                have halg : ∀ u a b : ZMod 2, ((u + (a + b + 1)) + a) * (u + b) + cA = cA := by
                  intro u a b
                  have h0 : ((u + (a + b + 1)) + a) * (u + b) = 0 := by revert u a b; decide
                  rw [h0, zero_add]
                exact halg (x xj) aA bA
              have hA_in_D1 : A.id ∈ gateIds D₁.gates := mem_gateIds_iff.mpr ⟨A₀, hA₀_in_D1, rfl⟩
              let D₂ := D₁.foldGate A.id (.const cA)
              obtain ⟨hWF_D2, hlen_D2, heval_D2_at⟩ := D₁.foldGate_const_wf_and_eval_at hWF_D1 hA_in_D1 cA
              have hB_closed_D2 : ∀ g₂ ∈ D₂.gates, g₂.id ∉ ({B.id} : Finset ℕ) →
                  ∀ gid ∈ ({B.id} : Finset ℕ), g₂.reads (.gate gid) = 0 := by
                intro g₂ hg₂ _ gid hgid
                rw [Finset.mem_singleton.mp hgid]
                obtain ⟨g₁, hg₁, _, rfl⟩ := mem_foldGateList_inv hWF_D1.1 hg₂
                obtain ⟨g₀, hg₀, hg₀_ne_Cp, rfl⟩ := mem_foldGateList_inv hWF₀.1 hg₁
                rw [hC₀_gates] at hg₀
                obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hg₀
                have hne_BA : (BaseRef.gate B.id : BaseRef n) ≠ .gate A.id := fun hc => by
                  injection hc with hc'; exact hB_ne_A hc'
                have hne_BCp : (BaseRef.gate B.id : BaseRef n) ≠ .gate Cp.id := fun hc => by
                  injection hc with hc'; exact hB_ne_Cp hc'
                rw [GateNode.reads_substGate _ A.id (.const cA) hne_BA,
                  GateNode.reads_substGate _ Cp.id (.const c_cp_val) hne_BCp,
                  GateNode.reads_substVar g xi (.lit (.var xj) c) (by intro hc; cases hc)]
                have hCp_rB : 1 ≤ Cp.reads (.gate B.id) := by rw [hxorCp.reads_eq (.gate B.id)]; simp
                have hRB_card : (C.readersOf (.gate B.id)).card = 1 :=
                  (C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate B.id)).trans hdB_1
                have hCp_in_RB : Cp.id ∈ C.readersOf (.gate B.id) := by
                  simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
                    decide_eq_true_eq]
                  exact ⟨Cp, ⟨hCp_mem, hCp_rB⟩, rfl⟩
                have hRB_eq : C.readersOf (.gate B.id) = {Cp.id} :=
                  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hCp_in_RB)
                    (by rw [hRB_card]; simp)).symm
                have hg_rB0 : g.reads (.gate B.id) = 0 := by
                  by_contra hpos
                  have hgin : g.id ∈ C.readersOf (.gate B.id) := by
                    simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
                      decide_eq_true_eq]
                    exact ⟨g, ⟨hg_mem, Nat.pos_of_ne_zero hpos⟩, rfl⟩
                  rw [hRB_eq, Finset.mem_singleton] at hgin
                  exact hg₀_ne_Cp hgin
                rw [hg_rB0]; rfl
              have hout_D2_B0 : ∀ gid ∈ ({B.id} : Finset ℕ), D₂.out.reads (.gate gid) = 0 := by
                intro gid hgid; rw [Finset.mem_singleton.mp hgid]
                have hne_BA : (BaseRef.gate B.id : BaseRef n) ≠ .gate A.id := fun hc => by
                  injection hc with hc'; exact hB_ne_A hc'
                have hne_BCp : (BaseRef.gate B.id : BaseRef n) ≠ .gate Cp.id := fun hc => by
                  injection hc with hc'; exact hB_ne_Cp hc'
                change (((C.out.substVar xi _).substGate Cp.id (.const c_cp_val)).substGate
                  A.id (.const cA)).reads (.gate B.id) = 0
                rw [hwRep_eq, Wire.reads_substGate A.id (.const cA) _ hne_BA,
                  Wire.reads_substGate Cp.id (.const c_cp_val) _ hne_BCp]
                have hw0 : (Wire.const cA : Wire n).reads (.gate B.id) = 0 := rfl
                have hw0' : (Wire.const c_cp_val : Wire n).reads (.gate B.id) = 0 := rfl
                rw [hw0, hw0', Nat.mul_zero, Nat.mul_zero, add_zero, add_zero,
                  Wire.reads_substVar C.out xi (.lit (.var xj) c) (by intro hc; cases hc),
                  houtB0]
                rfl
              have hB_in_D2 : ({B.id} : Finset ℕ) ⊆ gateIds D₂.gates := by
                rw [Finset.singleton_subset_iff]
                change B.id ∈ gateIds (foldGateList A.id (.const cA) D₁.gates)
                rw [gateIds_foldGateList A.id (.const cA) hWF_D1.1]
                refine Finset.mem_erase.mpr ⟨hB_ne_A, ?_⟩
                change B.id ∈ gateIds (foldGateList Cp.id (.const c_cp_val) C₀.gates)
                rw [gateIds_foldGateList Cp.id (.const c_cp_val) hWF₀.1]
                exact Finset.mem_erase.mpr ⟨hB_ne_Cp, mem_gateIds_iff.mpr ⟨B₀, hB₀_mem, rfl⟩⟩
              let D₃ := D₂.pruneDeadSet {B.id}
              have hWF_D3 : D₃.WF := D₂.pruneDeadSet_wf hWF_D2 hB_closed_D2 hout_D2_B0
              obtain ⟨restCp₀, hfCp₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₀.1 hCp₀_mem
              change findGateSuffix Cp.id C₀.gates = some (Cp₀, restCp₀) at hfCp₀
              obtain ⟨restA₀_D1, hfA₀_D1⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_D1.1 hA₀_in_D1
              change findGateSuffix A.id D₁.gates = some (A₀, restA₀_D1) at hfA₀_D1
              have hused_D3 : D₃.usedVars ⊆ C.usedVars \ {xi} := by
                have h0 : D₃.usedVars ⊆ D₂.usedVars := D₂.pruneDeadSet_usedVars_subset {B.id}
                have h1 : D₂.usedVars ⊆ D₁.usedVars :=
                  D₁.foldGate_usedVars_subset hWF_D1 hfA₀_D1 fun v hv => by simp [Wire.reads] at hv
                have h2 : D₁.usedVars ⊆ C₀.usedVars :=
                  C₀.foldGate_usedVars_subset hWF₀ hfCp₀ fun v hv => by simp [Wire.reads] at hv
                have h3 : C₀.usedVars ⊆ (C.usedVars \ {xi}) ∪ {xj} :=
                  C.substAffine_usedVars_subset hself_not
                exact Finset.Subset.trans h0 (Finset.Subset.trans h1
                  (Finset.Subset.trans h2 (Finset.Subset.trans h3
                    (Finset.union_subset (Finset.Subset.refl _) hJ_sub))))
              refine ⟨D₃, hWF_D3, hused_D3,
                fun x hsat => (D₂.pruneDeadSet_eval hWF_D2 hB_closed_D2 hout_D2_B0 x).trans
                  ((heval_D2_at (hA_val_D1 x)).trans
                    ((heval_D1_at (hCp_val x)).trans (C.substAffine_eval hWF eq hsat))),
                fun _ => ?_⟩
              rw [ite_pos_eq hc_eq]
              have hlen_D3 : D₃.gates.length + 1 = D₂.gates.length := by
                have hpr := D₂.pruneDeadSet_length hWF_D2 hB_in_D2
                simpa using hpr
              have hlen_tot : D₃.gates.length + 3 = C.gates.length := by
                change D₂.gates.length + 1 = D₁.gates.length at hlen_D2
                change D₁.gates.length + 1 = C₀.gates.length at hlen_D1
                omega
              have hgate_drop : (3 : ℝ) = (C.gates.length : ℝ) - (D₃.gates.length : ℝ) := by
                have hcast : (D₃.gates.length : ℝ) + 3 = (C.gates.length : ℝ) := by
                  exact_mod_cast hlen_tot
                linarith
              have hD3_le : ∀ v : Fin n, D₃.varDeg v ≤ C₀.varDeg v := by
                intro v
                have h0 : D₃.varDeg v ≤ D₂.varDeg v := D₂.pruneDeadSet_outdeg_le {B.id} (.var v)
                have ho2 := D₁.foldGate_outdeg hWF_D1 (.const cA) hfA₀_D1 (r := .var v) (by intro hc; cases hc)
                have ho1 := C₀.foldGate_outdeg hWF₀ (.const c_cp_val) hfCp₀ (r := .var v) (by intro hc; cases hc)
                have hw2 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
                have hw1 : (Wire.const c_cp_val : Wire n).reads (.var v) = 0 := rfl
                rw [hw2, Nat.mul_zero, add_zero] at ho2; rw [hw1, Nat.mul_zero, add_zero] at ho1
                change D₂.varDeg v + A₀.reads (.var v) = D₁.varDeg v at ho2
                change D₁.varDeg v + Cp₀.reads (.var v) = C₀.varDeg v at ho1
                omega
              have hD3_xi : D₃.varDeg xi = 0 := by have := hD3_le xi; omega
              have hD3_xj : D₃.varDeg xj = 0 := by
                suffices hsum0 : (D₃.gates.map (GateNode.reads (.var xj))).sum = 0 by exact hsum0
                refine List.sum_eq_zero fun x hx => ?_
                obtain ⟨g₃, hg₃_mem, rfl⟩ := List.mem_map.mp hx
                have hg₃_notB : g₃.id ≠ B.id := by
                  have hd := (List.mem_filter.mp hg₃_mem).2
                  simpa using of_decide_eq_true hd
                have hg₃_D2 := (List.mem_filter.mp hg₃_mem).1
                obtain ⟨g₁, hg₁_mem, hg₁_neA, rfl⟩ := mem_foldGateList_inv hWF_D1.1 hg₃_D2
                obtain ⟨g₀, hg₀_mem, hg₀_neCp, rfl⟩ := mem_foldGateList_inv hWF₀.1 hg₁_mem
                rw [hC₀_gates] at hg₀_mem
                obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hg₀_mem
                have hg_xi0 : g.reads (.var xi) = 0 := hno_other_xi g hg_mem hg₁_neA hg₃_notB
                have hg_xj0 : g.reads (.var xj) = 0 := hno_other_xj g hg_mem hg₁_neA hg₀_neCp
                rw [GateNode.reads_substGate _ A.id (.const cA) (by intro hc; cases hc),
                  GateNode.reads_substGate _ Cp.id (.const c_cp_val) (by intro hc; cases hc)]
                have hw0 : (Wire.const cA : Wire n).reads (.var xj) = 0 := rfl
                have hw0' : (Wire.const c_cp_val : Wire n).reads (.var xj) = 0 := rfl
                rw [hw0, hw0', Nat.mul_zero, Nat.mul_zero, add_zero, add_zero,
                  GateNode.reads_substVar g xi (.lit (.var xj) c) hne_ij_ref.symm,
                  hg_xj0, hg_xi0, Nat.zero_mul]
                rfl
              let Q : Finset (Fin n) := {xi, xj}
              have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
              have hrest_nn : 0 ≤ ((Finset.univ \ Q).sum fun v =>
                  B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₃.varDeg v)) := by
                refine Finset.sum_nonneg fun v hv => ?_
                simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, not_or] at hv
                have hle : D₃.varDeg v ≤ C.varDeg v := by
                  rw [← hv_other₀ v hv.1 hv.2]; exact hD3_le v
                linarith [B2Dag.varWeight_mono hle]
              have hQ_sum : (Q.sum fun v =>
                  B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₃.varDeg v)) = 12 := by
                dsimp [Q]
                rw [Finset.sum_pair hne_ij, hxi_deg2, hxj_deg2, hD3_xi, hD3_xj]
                simp [B2Dag.varWeight]; norm_num
              linarith
            · have hc_lo : c = aA + bA := by
                have h := zmod2_ne_imp_eq_add_one hc_eq; dsimp [c_hi] at h
                rw [h, add_assoc (aA + bA) 1 1, zmod2_add_self, add_zero]
              have hB_val : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₀.gates (.gate B.id) = cB := by
                intro x
                rw [hB₀_ev x, hA₀_ev x, hc_lo]
                have hstep1 : ((x xj + (aA + bA)) + aA) = x xj + bA := by
                  rcases zmod2_cases (x xj) with h1 | h1 <;>
                    rcases zmod2_cases aA with h2 | h2 <;>
                    rcases zmod2_cases bA with h3 | h3 <;>
                    rw [h1, h2, h3] <;> rfl
                rw [hstep1, zmod2_mul_self (x xj + bA), add_assoc (x xj + bA) cA bB,
                  hcA_bB_1, mul_comm (x xj + bA) (x xj + bA + 1),
                  zmod2_mul_add_one_self (x xj + bA), zero_add]
              have hB_in_C0 : B.id ∈ gateIds C₀.gates := mem_gateIds_iff.mpr ⟨B₀, hB₀_mem, rfl⟩
              let D₁ := C₀.foldGate B.id (.const cB)
              obtain ⟨hWF_D1, hlen_D1, heval_D1_at⟩ := C₀.foldGate_const_wf_and_eval_at hWF₀ hB_in_C0 cB
              let Cp₁ := Cp₀.substGate B.id (.const cB)
              have hCp₁_mem : Cp₁ ∈ D₁.gates :=
                mem_foldGateList_of_ne (.const cB) hWF₀.1 hCp₀_mem hB_ne_Cp.symm
              obtain ⟨qcp1, ncp1, qcp2, ncp2, hi1Cp, hi2Cp, _, hrawCp⟩ :=
                C.gate_lit_inputs_of_norm hnorm hCp_mem
              have hCp₁_const : hasConstInput Cp₁ := by
                have h := hrawCp (.gate B.id)
                have hCp_rB : 1 ≤ Cp.reads (.gate B.id) := by rw [hxorCp.reads_eq (.gate B.id)]; simp
                by_cases hq1 : qcp1 = .gate B.id
                · exact Or.inl ⟨cB + ncp1, by simp [Cp₁, Cp₀, GateNode.substVar, GateNode.substGate,
                    hi1Cp, hq1, Wire.substVar, Wire.substGate, Wire.addConst]⟩
                · have hq2 : qcp2 = .gate B.id := by
                    by_cases h2 : qcp2 = .gate B.id; exact h2; simp [hq1, h2] at h; omega
                  exact Or.inr ⟨cB + ncp2, by simp [Cp₁, Cp₀, GateNode.substVar, GateNode.substGate,
                    hi2Cp, hq2, Wire.substVar, Wire.substGate, Wire.addConst]⟩
              let D₂ := D₁.foldGate Cp₁.id (collapseConstWire Cp₁)
              obtain ⟨hWF_D2, heval_D2, hused_D2, hlen_D2, hw_D1_D2, _⟩ :=
                foldGate_collapseConstWire_spec hWF_D1 hCp₁_mem hCp₁_const
              obtain ⟨restB₀, hfB₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₀.1 hB₀_mem
              change findGateSuffix B.id C₀.gates = some (B₀, restB₀) at hfB₀
              have hused_tot : D₂.usedVars ⊆ C.usedVars \ {xi} := by
                have h1 : D₁.usedVars ⊆ C₀.usedVars :=
                  C₀.foldGate_usedVars_subset hWF₀ hfB₀ fun v hv => by simp [Wire.reads] at hv
                have h2 : C₀.usedVars ⊆ (C.usedVars \ {xi}) ∪ {xj} :=
                  C.substAffine_usedVars_subset hself_not
                exact Finset.Subset.trans hused_D2
                  (Finset.Subset.trans h1 (Finset.Subset.trans h2
                    (Finset.union_subset (Finset.Subset.refl _) hJ_sub)))
              refine ⟨D₂, hWF_D2, hused_tot,
                fun x hsat => (heval_D2 x).trans
                  ((heval_D1_at (hB_val x)).trans (C.substAffine_eval hWF eq hsat)),
                fun _ => ?_⟩
              rw [ite_neg_eq hc_eq]
              have hlen_tot : D₂.gates.length + 2 = C.gates.length := by
                change D₂.gates.length + 1 = D₁.gates.length at hlen_D2
                change D₁.gates.length + 1 = C₀.gates.length at hlen_D1
                omega
              have hgate_drop : (2 : ℝ) = (C.gates.length : ℝ) - (D₂.gates.length : ℝ) := by
                have hcast : (D₂.gates.length : ℝ) + 2 = (C.gates.length : ℝ) := by
                  exact_mod_cast hlen_tot
                linarith
              have hD1_le_C0 : ∀ v : Fin n, D₁.varDeg v ≤ C₀.varDeg v := by
                intro v
                have ho := C₀.foldGate_outdeg hWF₀ (.const cB) hfB₀ (r := .var v) (by intro hc; cases hc)
                have hw0 : (Wire.const cB : Wire n).reads (.var v) = 0 := rfl
                rw [hw0, Nat.mul_zero, add_zero] at ho
                change D₁.varDeg v + B₀.reads (.var v) = C₀.varDeg v at ho; omega
              have hw_C_D1 : (6 : ℝ) ≤ (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                  (Finset.univ.sum fun v => B2Dag.varWeight (D₁.varDeg v)) := by
                let Q : Finset (Fin n) := {xi, xj}
                have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
                rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
                have hD1_xi : D₁.varDeg xi = 0 := by have := hD1_le_C0 xi; omega
                have hrest_nn : 0 ≤ ((Finset.univ \ Q).sum fun v =>
                    B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₁.varDeg v)) := by
                  refine Finset.sum_nonneg fun v hv => ?_
                  simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, not_or] at hv
                  have hle : D₁.varDeg v ≤ C.varDeg v := by
                    rw [← hv_other₀ v hv.1 hv.2]; exact hD1_le_C0 v
                  linarith [B2Dag.varWeight_mono hle]
                have hQ_ge6 : (6 : ℝ) ≤ (Q.sum fun v =>
                    B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₁.varDeg v)) := by
                  dsimp [Q]
                  rw [Finset.sum_pair hne_ij, hxi_deg2, hxj_deg2, hD1_xi]
                  have hw_le6 : B2Dag.varWeight (D₁.varDeg xj) ≤ 6 := by
                    cases D₁.varDeg xj with
                    | zero => simp [B2Dag.varWeight]
                    | succ m =>
                        cases m with
                        | zero => simp [B2Dag.varWeight]; norm_num
                        | succ _ => simp [B2Dag.varWeight]
                  have hw2_6 : B2Dag.varWeight 2 = 6 := by simp [B2Dag.varWeight]
                  have hw0_0 : B2Dag.varWeight 0 = 0 := by simp [B2Dag.varWeight]
                  linarith
                linarith
              linarith
          let Sbranch : ZMod 2 → NormState n := fun c =>
            NormState.ofDag (hgad_branch c).choose (hgad_branch c).choose_spec.1
          refine ⟨mkPlan1_ordered xi {xj} c_hi Sbranch ((63 : ℝ) / 5) ((33 : ℝ) / 5), ?_⟩
          refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi {xj} c_hi Sbranch ((63 : ℝ) / 5) ((33 : ℝ) / 5)
            hxi_used hJ_sub
            (fun c => Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
              (hgad_branch c).choose_spec.2.1)
            (fun c x hsat => (NormState.ofDag_eval _ _ x).trans
              ((hgad_branch c).choose_spec.2.2.1 x hsat))
            (by norm_num) (by norm_num) (by norm_num)
            (normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (hgad_branch c_hi).choose
              (hgad_branch c_hi).choose_spec.1 fun hntD _ => by
                simpa using (hgad_branch c_hi).choose_spec.2.2.2 hntD)
            (fun c hne => normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (hgad_branch c).choose
              (hgad_branch c).choose_spec.1 fun hntD _ => by
                have hb := (hgad_branch c).choose_spec.2.2.2 hntD
                have hite : (if c = c_hi then (63 : ℝ) / 5 else 33 / 5) = 33 / 5 := by simp [hne]
                linarith)
        · have hhi_xj : ∃ D_hi : B2Dag n,
              D_hi.WF ∧
              D_hi.usedVars ⊆ C.usedVars \ {xj} ∧
              (∀ x : Fin n → ZMod 2, (AffineEq.mk xj ∅ bA).Sat x → D_hi.eval x = C.eval x) ∧
              (D_hi.isNontrivial = true →
                (∃ gid : ℕ, D_hi.out.reads (.gate gid) = 1) →
                (46 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D_hi.gates.length : ℝ)) +
                  ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                    (Finset.univ.sum fun v => B2Dag.varWeight (D_hi.varDeg v)))) := by
            let C₁ := C.substAffine ⟨xj, ∅, bA⟩
            obtain ⟨hWF₁, hC₁_gates, hids₁, hlen₁, hxj0₁, hv_other₁, hexcl₁, _, hconst₁, hnoChain₁⟩ :=
              substBit_props hWF hnorm xj bA
            have hused₁ : C₁.usedVars ⊆ C.usedVars \ {xj} := by
              have h := C.substAffine_usedVars_subset (eq := ⟨xj, ∅, bA⟩) (Finset.notMem_empty xj)
              simpa using h
            have hC_C₁_w :
                (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                  (Finset.univ.sum fun v => B2Dag.varWeight (C₁.varDeg v)) = 6 := by
              rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xj)]
              have h1 : B2Dag.varWeight (C.varDeg xj) - B2Dag.varWeight (C₁.varDeg xj) = 6 := by
                rw [hxj_deg2, hxj0₁]; simp [B2Dag.varWeight]
              have h2 : ((Finset.univ.erase xj).sum fun v =>
                  B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C₁.varDeg v)) = 0 :=
                Finset.sum_eq_zero fun v hv => by rw [hv_other₁ v (Finset.mem_erase.mp hv).1, sub_self]
              rw [h1, h2, add_zero]
            by_cases houtA1 : C.out.reads (.gate A.id) = 1
            · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt houtA1
              have hA_C1 : A.id ∈ gateIds C₁.gates := hids₁.symm ▸ mem_gateIds_iff.mpr ⟨A, hA_mem, rfl⟩
              let D_a := C₁.foldGate A.id (.const cA)
              obtain ⟨hWF_Da, _, heval_Da_at⟩ := C₁.foldGate_const_wf_and_eval_at hWF₁ hA_C1 cA
              have hA_ev : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₁.gates (.gate A.id) = cA := by
                intro x
                let A₁ := A.substVar xj (.const bA)
                have hm : A₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hA_mem
                have h1 := B2Dag.evalBase_eq_of_mem x hWF₁.1 hm
                change B2Dag.evalBase x C₁.gates (.gate A.id) = A₁.evalEnv (B2Dag.evalBase x C₁.gates) at h1
                rw [h1]
                have hcw := collapseConstWire_of_isAnd2 handA.symm hi1A hi2A (g' := A₁) (u := bA) rfl
                  (fun hq => by simp [A₁, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
                  (fun hq => by simp [A₁, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
                have hev := (collapseConstWire_spec hcw.1).1 (B2Dag.evalBase x C₁.gates)
                rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
              obtain ⟨gA, hgA_mem, hgA_id⟩ := mem_gateIds_iff.mp hA_C1
              obtain ⟨restA₁, hfA₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁.1 hgA_mem
              rw [hgA_id] at hfA₁
              refine ⟨D_a, hWF_Da,
                Finset.Subset.trans (C₁.foldGate_usedVars_subset hWF₁ hfA₁ fun v hv => by simp [Wire.reads] at hv) hused₁,
                fun x hsat => (heval_Da_at (hA_ev x)).trans (C.substAffine_eval hWF ⟨xj, ∅, bA⟩ hsat),
                fun _ ⟨gid, hrg⟩ => ?_⟩
              have hout_Da : D_a.out = .const (cA + c_out) := by
                change (C₁.out.substGate A.id (.const cA)) = _
                dsimp [C₁]
                simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
                  Wire.addConst, Wire.substVar, Wire.substGate]
              rw [hout_Da] at hrg; simp [Wire.reads] at hrg
            · have houtA0 : C.out.reads (.gate A.id) = 0 := by
                have hle : C.out.reads (.gate A.id) ≤ 1 := by
                  cases C.out with
                  | const _ => simp [Wire.reads]
                  | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
                omega
              have hCp_rxj_set : Cp.id ∈ C.readersOf (.var xj) := by
                simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
                  decide_eq_true_eq]
                exact ⟨Cp, ⟨hCp_mem, by omega⟩, rfl⟩
              have hKcp_sub : ({Cp.id} : Finset ℕ) ⊆ gateIds C₁.gates := by
                rw [Finset.singleton_subset_iff, hids₁]; exact mem_gateIds_iff.mpr ⟨Cp, hCp_mem, rfl⟩
              have hKcp_const : ∀ g₁ ∈ C₁.gates, g₁.id ∈ ({Cp.id} : Finset ℕ) → hasConstInput g₁ :=
                fun g₁ hg₁ hmem => hconst₁ g₁ hg₁ (Finset.mem_singleton.mp hmem ▸ hCp_rxj_set)
              have hKcp_noChain : ∀ g₁ ∈ C₁.gates, g₁.id ∈ ({Cp.id} : Finset ℕ) →
                  C₁.isExclGate g₁.id = true →
                  ∀ z₁ ∈ C₁.gates, z₁.id ∈ ({Cp.id} : Finset ℕ) → z₁.reads (.gate g₁.id) = 0 :=
                fun g₁ hg₁ hm1 hex z₁ hz₁ hm2 =>
                  hnoChain₁ g₁ hg₁ (Finset.mem_singleton.mp hm1 ▸ hCp_rxj_set) hex
                    z₁ hz₁ (Finset.mem_singleton.mp hm2 ▸ hCp_rxj_set)
              let C₂ := foldConstSet ({Cp.id} : Finset ℕ) C₁
              have hfsp_cp := foldConstSet_spec ({Cp.id} : Finset ℕ) C₁ hWF₁ hKcp_sub hKcp_const hKcp_noChain
              have hfw_cp := foldConstSet_weight_drop ({Cp.id} : Finset ℕ) C₁ hWF₁ hKcp_sub hKcp_const hKcp_noChain
              have huns_cp0 : unsafeConstGates ({Cp.id} : Finset ℕ) C₁ = ∅ := by
                have hsub_uns : unsafeConstGates ({Cp.id} : Finset ℕ) C₁ ⊆
                    unsafeConstGates (C.readersOf (.var xj)) C₁ := by
                  intro x hx
                  simp only [unsafeConstGates, Finset.mem_filter] at hx ⊢
                  exact ⟨Finset.mem_singleton.mp hx.1 ▸ hCp_rxj_set, hx.2⟩
                rw [unsafeConstGates_readersOf_var_empty hWF hnorm hnot0 hnot1 hnot3 xj bA] at hsub_uns
                exact Finset.subset_empty.mp hsub_uns
              rw [huns_cp0] at hfw_cp
              simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hfw_cp
              let Cp₁ := Cp.substVar xj (.const bA)
              have hCp₁_mem : Cp₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hCp_mem
              have hC₂_eq : C₂ = C₁.foldGate Cp.id (collapseConstWire Cp₁) := by
                dsimp [C₂, foldConstSet]
                rw [Finset.card_singleton]
                dsimp [foldConstSetAux]
                cases hb : bottomGateInSet? ({Cp.id} : Finset ℕ) C₁.gates with
                | none =>
                    exfalso
                    exact (bottomGateInSet?_none_iff ({Cp.id} : Finset ℕ) C₁.gates).mp hb
                      Cp₁ hCp₁_mem (Finset.mem_singleton_self _)
                | some e =>
                    obtain ⟨he_mem, he_K, _⟩ := bottomGateInSet?_some_props hWF₁.1 hb
                    have he_id : e.id = Cp.id := Finset.mem_singleton.mp he_K
                    have he_eq : e = Cp₁ := gate_eq_of_mem_wf hWF₁.1 he_mem hCp₁_mem he_id
                    subst he_eq; rfl
              have hA_no_Cp : A.reads (.gate Cp.id) = 0 := by rw [handA.reads_eq (.gate Cp.id)]; simp
              have hB_no_Cp : B.reads (.gate Cp.id) = 0 := by
                rw [handB.reads_eq (.gate Cp.id)]; simp [hCp_ne_A.symm]
              let A₁ := A.substVar xj (.const bA)
              let B₁ := B.substVar xj (.const bA)
              have hA₁_mem : A₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hA_mem
              have hB₁_mem : B₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hB_mem
              have hB₁_eq_B : B₁ = B := by
                have hBxj0 : B.reads (.var xj) = 0 := hno_other_xj B hB_mem hB_ne_A hB_ne_Cp
                rcases hBeq : B with ⟨bid, bop, in1, in2⟩
                rw [hBeq] at hBxj0; dsimp [GateNode.reads] at hBxj0
                have hw1 : in1.substVar xj (.const bA) = in1 := by
                  cases in1 with
                  | const _ => rfl
                  | lit src neg =>
                      cases src with
                      | gate _ => rfl
                      | var u =>
                          have hne : u ≠ xj := fun hc => by subst hc; simp [Wire.reads] at hBxj0
                          simp [Wire.substVar, hne]
                have hw2 : in2.substVar xj (.const bA) = in2 := by
                  cases in2 with
                  | const _ => rfl
                  | lit src neg =>
                      cases src with
                      | gate _ => rfl
                      | var u =>
                          have hne : u ≠ xj := fun hc => by subst hc; simp [Wire.reads] at hBxj0
                          simp [Wire.substVar, hne]
                dsimp [B₁]; rw [hBeq]; simp [GateNode.substVar, hw1, hw2]
              have hA₁_subCp : A₁.substGate Cp.id (collapseConstWire Cp₁) = A₁ := by
                have hA₁_no_Cp : A₁.reads (.gate Cp.id) = 0 := by
                  rw [GateNode.reads_substVar A xj (.const bA) (by intro hc; cases hc), hA_no_Cp]; rfl
                rcases hAeq : A₁ with ⟨aid, aop, in1, in2⟩
                rw [hAeq] at hA₁_no_Cp; dsimp [GateNode.reads] at hA₁_no_Cp
                have hw1 : in1.substGate Cp.id (collapseConstWire Cp₁) = in1 := by
                  cases in1 with
                  | const _ => rfl
                  | lit src neg =>
                      cases src with
                      | var _ => rfl
                      | gate gid =>
                          have hne : gid ≠ Cp.id := fun hc => by subst hc; simp [Wire.reads] at hA₁_no_Cp
                          simp [Wire.substGate, hne]
                have hw2 : in2.substGate Cp.id (collapseConstWire Cp₁) = in2 := by
                  cases in2 with
                  | const _ => rfl
                  | lit src neg =>
                      cases src with
                      | var _ => rfl
                      | gate gid =>
                          have hne : gid ≠ Cp.id := fun hc => by subst hc; simp [Wire.reads] at hA₁_no_Cp
                          simp [Wire.substGate, hne]
                simp [GateNode.substGate, hw1, hw2]
              have hB_subCp : B.substGate Cp.id (collapseConstWire Cp₁) = B := by
                rcases hBeq : B with ⟨bid, bop, in1, in2⟩
                rw [hBeq] at hB_no_Cp; dsimp [GateNode.reads] at hB_no_Cp
                have hw1 : in1.substGate Cp.id (collapseConstWire Cp₁) = in1 := by
                  cases in1 with
                  | const _ => rfl
                  | lit src neg =>
                      cases src with
                      | var _ => rfl
                      | gate gid =>
                          have hne : gid ≠ Cp.id := fun hc => by subst hc; simp [Wire.reads] at hB_no_Cp
                          simp [Wire.substGate, hne]
                have hw2 : in2.substGate Cp.id (collapseConstWire Cp₁) = in2 := by
                  cases in2 with
                  | const _ => rfl
                  | lit src neg =>
                      cases src with
                      | var _ => rfl
                      | gate gid =>
                          have hne : gid ≠ Cp.id := fun hc => by subst hc; simp [Wire.reads] at hB_no_Cp
                          simp [Wire.substGate, hne]
                simp [GateNode.substGate, hw1, hw2]
              have hA₁_in_C2 : A₁ ∈ C₂.gates := by
                rw [hC₂_eq]
                have hm := mem_foldGateList_of_ne (collapseConstWire Cp₁) hWF₁.1 hA₁_mem hCp_ne_A.symm
                rwa [hA₁_subCp] at hm
              have hB_in_C2 : B ∈ C₂.gates := by
                rw [hC₂_eq]
                have hm := mem_foldGateList_of_ne (collapseConstWire Cp₁) hWF₁.1
                  (hB₁_eq_B ▸ hB₁_mem) hB_ne_Cp
                rwa [hB_subCp] at hm
              have hA_in_C2_ids : A.id ∈ gateIds C₂.gates := mem_gateIds_iff.mpr ⟨A₁, hA₁_in_C2, rfl⟩
              let C₃ := C₂.foldGate A.id (.const cA)
              obtain ⟨hWF_C3, hlen_C3, heval_C3_at⟩ := C₂.foldGate_const_wf_and_eval_at hfsp_cp.1 hA_in_C2_ids cA
              have hA₁_ev_C2 : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₂.gates (.gate A.id) = cA := by
                intro x
                have h1 := B2Dag.evalBase_eq_of_mem x hfsp_cp.1.1 hA₁_in_C2
                change B2Dag.evalBase x C₂.gates (.gate A.id) = A₁.evalEnv (B2Dag.evalBase x C₂.gates) at h1
                rw [h1]
                have hcw := collapseConstWire_of_isAnd2 handA.symm hi1A hi2A (g' := A₁) (u := bA) rfl
                  (fun hq => by simp [A₁, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
                  (fun hq => by simp [A₁, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
                have hev := (collapseConstWire_spec hcw.1).1 (B2Dag.evalBase x C₂.gates)
                rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
              let B₃ := B.substGate A.id (.const cA)
              have hB₃_mem : B₃ ∈ C₃.gates :=
                mem_foldGateList_of_ne (.const cA) hfsp_cp.1.1 hB_in_C2 hB_ne_A
              have hcwB := collapseConstWire_of_isAnd2 handB.symm hi1B hi2B (g' := B₃) (u := cA) rfl
                (fun hq => by simp [B₃, GateNode.substGate, hi1B, hq, Wire.substGate, Wire.addConst])
                (fun hq => by simp [B₃, GateNode.substGate, hi2B, hq, Wire.substGate, Wire.addConst])
              let C₄ := C₃.foldGate B₃.id (collapseConstWire B₃)
              obtain ⟨hWF_C4, heval_C4, hused_C4, hlen_C4, _, _⟩ :=
                foldGate_collapseConstWire_spec hWF_C3 hB₃_mem hcwB.1
              obtain ⟨restA₁_C2, hfA₁_C2⟩ := B2Dag.findGateSuffix_of_mem_wf hfsp_cp.1.1 hA₁_in_C2
              change findGateSuffix A.id C₂.gates = some (A₁, restA₁_C2) at hfA₁_C2
              obtain ⟨restB₃_C3, hfB₃_C3⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_C3.1 hB₃_mem
              have hused_C3 : C₃.usedVars ⊆ C.usedVars \ {xj} :=
                Finset.Subset.trans
                  (C₂.foldGate_usedVars_subset hfsp_cp.1 hfA₁_C2 fun v hv => by simp [Wire.reads] at hv)
                  (Finset.Subset.trans hfsp_cp.2.2.1 hused₁)
              refine ⟨C₄, hWF_C4, Finset.Subset.trans hused_C4 hused_C3,
                fun x hsat => (heval_C4 x).trans
                  ((heval_C3_at (hA₁_ev_C2 x)).trans
                    ((hfsp_cp.2.1 x).trans (C.substAffine_eval hWF ⟨xj, ∅, bA⟩ hsat))),
                fun _ ⟨gid_out, hrg_out⟩ => ?_⟩
              have hlen_tot : C₄.gates.length + 3 = C.gates.length := by
                have hl_cp : C₂.gates.length + 1 = C₁.gates.length := by
                  have h := hfsp_cp.2.2.2.1; rw [Finset.card_singleton] at h; exact h
                change C₄.gates.length + 1 = C₃.gates.length at hlen_C4
                change C₃.gates.length + 1 = C₂.gates.length at hlen_C3
                have hl₁ : C₁.gates.length = C.gates.length := hlen₁
                omega
              have hgate_drop : (3 : ℝ) = (C.gates.length : ℝ) - (C₄.gates.length : ℝ) := by
                have hcast : (C₄.gates.length : ℝ) + 3 = (C.gates.length : ℝ) := by
                  exact_mod_cast hlen_tot
                linarith
              obtain ⟨restCp₁, hfCp₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁.1 hCp₁_mem
              change findGateSuffix Cp.id C₁.gates = some (Cp₁, restCp₁) at hfCp₁
              have hCp₁_xi0 : Cp₁.reads (.var xi) = 0 := by
                rw [GateNode.reads_substVar Cp xj (.const bA) hne_ij_ref]
                rw [hno_other_xi Cp hCp_mem hCp_ne_A hB_ne_Cp.symm]; rfl
              have hcwCp_xi0 : (collapseConstWire Cp₁).reads (.var xi) = 0 := by
                have hcc := hKcp_const Cp₁ hCp₁_mem (Finset.mem_singleton_self _)
                have hle_r := (collapseConstWire_spec hcc).2.2 (.var xi)
                by_contra hp; have := hle_r (Nat.pos_of_ne_zero hp); omega
              have hC2_xi2 : C₂.varDeg xi = 2 := by
                have ho : (C₁.foldGate Cp.id (collapseConstWire Cp₁)).varDeg xi + Cp₁.reads (.var xi) =
                    C₁.varDeg xi + C₁.outdeg (.gate Cp.id) * (collapseConstWire Cp₁).reads (.var xi) :=
                  C₁.foldGate_outdeg hWF₁ (collapseConstWire Cp₁) hfCp₁ (r := .var xi)
                    (by intro hc; cases hc)
                rw [← hC₂_eq, hCp₁_xi0, hcwCp_xi0, Nat.mul_zero, add_zero, add_zero] at ho
                exact ho.trans ((hv_other₁ xi hne_ij).trans hxi_deg2)
              have hA₁_rxi : A₁.reads (.var xi) = 1 := by
                rw [GateNode.reads_substVar A xj (.const bA) hne_ij_ref,
                  handA.reads_eq (.var xi), ite_pos_eq rfl, ite_neg_eq hne_ij_ref.symm]
                simp [Wire.reads]
              have hC3_xi1 : C₃.varDeg xi = 1 := by
                have ho : C₃.varDeg xi + A₁.reads (.var xi) = C₂.varDeg xi := by
                  have h := C₂.foldGate_outdeg hfsp_cp.1 (.const cA) hfA₁_C2 (r := .var xi)
                    (by intro hc; cases hc)
                  have hw0 : (Wire.const cA : Wire n).reads (.var xi) = 0 := rfl
                  rw [hw0, Nat.mul_zero, add_zero] at h; exact h
                omega
              have hC3_le_C2 : ∀ v : Fin n, C₃.varDeg v ≤ C₂.varDeg v := by
                intro v
                have h := C₂.foldGate_outdeg hfsp_cp.1 (.const cA) hfA₁_C2 (r := .var v)
                  (by intro hc; cases hc)
                have hw0 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
                rw [hw0, Nat.mul_zero, add_zero] at h
                change C₃.varDeg v + A₁.reads (.var v) = C₂.varDeg v at h; omega
              by_cases hcAbB : cA = bB
              · have hcw_eq : collapseConstWire B₃ = .const cB := hcwB.2.1 hcAbB
                have hB₃_rxi : B₃.reads (.var xi) = 1 := by
                  rw [GateNode.reads_substGate B A.id (.const cA) (by intro hc; cases hc),
                    handB.reads_eq (.var xi), ite_pos_eq rfl]
                  simp [Wire.reads]
                have hC4_deg : ∀ v : Fin n, C₄.varDeg v + B₃.reads (.var v) = C₃.varDeg v := by
                  intro v
                  have ho := C₃.foldGate_outdeg hWF_C3 (collapseConstWire B₃) hfB₃_C3 (r := .var v)
                    (by intro hc; cases hc)
                  have hw0 : (collapseConstWire B₃).reads (.var v) = 0 := by
                    rw [hcw_eq]; rfl
                  rw [hw0, Nat.mul_zero, add_zero] at ho; exact ho
                have hC4_xi0 : C₄.varDeg xi = 0 := by have h := hC4_deg xi; omega
                have hw_C2_C4 : (6 : ℝ) ≤ (Finset.univ.sum fun v => B2Dag.varWeight (C₂.varDeg v)) -
                    (Finset.univ.sum fun v => B2Dag.varWeight (C₄.varDeg v)) := by
                  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xi)]
                  have h1 : B2Dag.varWeight (C₂.varDeg xi) - B2Dag.varWeight (C₄.varDeg xi) = 6 := by
                    rw [hC2_xi2, hC4_xi0]; simp [B2Dag.varWeight]
                  have h2 : 0 ≤ ((Finset.univ.erase xi).sum fun v =>
                      B2Dag.varWeight (C₂.varDeg v) - B2Dag.varWeight (C₄.varDeg v)) := by
                    refine Finset.sum_nonneg fun v _ => ?_
                    have h1' := hC4_deg v; have h2' := hC3_le_C2 v
                    linarith [B2Dag.varWeight_mono (by omega : C₄.varDeg v ≤ C₂.varDeg v)]
                  linarith
                linarith
              · have hcw_eq : collapseConstWire B₃ = .lit (.var xi) (aA + cB) := by
                  refine hcwB.2.2 hcAbB (fun hq1 => ?_) (fun hq2 => ?_)
                  · simp [B₃, GateNode.substGate, hi1B, hq1, Wire.substGate]
                  · simp [B₃, GateNode.substGate, hi2B, hq2, Wire.substGate]
                by_cases houtB1 : C.out.reads (.gate B.id) = 1
                · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt houtB1
                  have hne_BCp : B.id ≠ Cp.id := hB_ne_Cp
                  have hout_C4 : C₄.out = .lit (.var xi) ((aA + cB) + c_out) := by
                    have hC2_out : C₂.out = C₁.out.substGate Cp.id (collapseConstWire Cp₁) := by
                      rw [hC₂_eq]; rfl
                    change ((C₂.out.substGate A.id (.const cA)).substGate B.id (collapseConstWire B₃)) = _
                    rw [hC2_out, hcw_eq]
                    dsimp [C₁]
                    simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
                      Wire.addConst, Wire.substVar, Wire.substGate, hne_BCp, hB_ne_A]
                  rw [hout_C4] at hrg_out; simp [Wire.reads] at hrg_out
                · have houtB0 : C.out.reads (.gate B.id) = 0 := by
                    have hle : C.out.reads (.gate B.id) ≤ 1 := by
                      cases C.out with
                      | const _ => simp [Wire.reads]
                      | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
                    omega
                  have hrCp_ne_B : rCp ≠ .gate B.id := fun hr =>
                    hgadget ⟨hcAbB, hr, houtA0, houtB0⟩
                  have hCp_rB0 : Cp.reads (.gate B.id) = 0 := by
                    rw [hxorCp.reads_eq (.gate B.id)]; simp [hrCp_ne_B]
                  have hCp₁_rB0 : Cp₁.reads (.gate B.id) = 0 := by
                    rw [GateNode.reads_substVar Cp xj (.const bA) (by intro hc; cases hc), hCp_rB0]; rfl
                  have hcwCp_rB0 : (collapseConstWire Cp₁).reads (.gate B.id) = 0 := by
                    have hcc := hKcp_const Cp₁ hCp₁_mem (Finset.mem_singleton_self _)
                    have hle_r := (collapseConstWire_spec hcc).2.2 (.gate B.id)
                    by_contra hp; have := hle_r (Nat.pos_of_ne_zero hp); omega
                  have hC2_outB1 : C₂.outdeg (.gate B.id) = 1 := by
                    have ho := C₁.foldGate_outdeg hWF₁ (collapseConstWire Cp₁) hfCp₁
                      (r := .gate B.id) (fun hc => by injection hc with hc'; exact hB_ne_Cp hc')
                    rw [← hC₂_eq, hCp₁_rB0, hcwCp_rB0, Nat.mul_zero, add_zero, add_zero] at ho
                    exact ho.trans ((hexcl₁ B.id).1.trans hdB_1)
                  have hA₁_rB0 : A₁.reads (.gate B.id) = 0 := by
                    rw [GateNode.reads_substVar A xj (.const bA) (by intro hc; cases hc), hA_no_B]; rfl
                  have hC3_outB1 : C₃.outdeg (.gate B.id) = 1 := by
                    have ho := C₂.foldGate_outdeg hfsp_cp.1 (.const cA) hfA₁_C2
                      (r := .gate B.id) (fun hc => by injection hc with hc'; exact hB_ne_A hc')
                    have hw0 : (Wire.const cA : Wire n).reads (.gate B.id) = 0 := rfl
                    rw [hA₁_rB0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
                    exact ho.trans hC2_outB1
                  have hB₃_rxi : B₃.reads (.var xi) = 1 := by
                    rw [GateNode.reads_substGate B A.id (.const cA) (by intro hc; cases hc),
                      handB.reads_eq (.var xi), ite_pos_eq rfl]
                    simp [Wire.reads]
                  have hC4_xi1 : C₄.varDeg xi = 1 := by
                    have ho := C₃.foldGate_outdeg hWF_C3 (collapseConstWire B₃) hfB₃_C3
                      (r := .var xi) (by intro hc; cases hc)
                    have hC3_outB3 : C₃.outdeg (.gate B₃.id) = 1 := hC3_outB1
                    have hw1 : (collapseConstWire B₃).reads (.var xi) = 1 := by
                      rw [hcw_eq]; simp [Wire.reads]
                    rw [hC3_outB3, hB₃_rxi, hw1] at ho
                    change C₄.varDeg xi + 1 = C₃.varDeg xi + 1 * 1 at ho; omega
                  have hC4_other_le : ∀ v : Fin n, v ≠ xi → C₄.varDeg v ≤ C₂.varDeg v := by
                    intro v hvne
                    have ho := C₃.foldGate_outdeg hWF_C3 (collapseConstWire B₃) hfB₃_C3
                      (r := .var v) (by intro hc; cases hc)
                    have hne_r : (BaseRef.var xi : BaseRef n) ≠ .var v := fun hc => by
                      injection hc with hc'; exact hvne hc'.symm
                    have hw0 : (collapseConstWire B₃).reads (.var v) = 0 := by
                      rw [hcw_eq]; simp [Wire.reads, hne_r]
                    rw [hw0, Nat.mul_zero, add_zero] at ho
                    change C₄.varDeg v + B₃.reads (.var v) = C₃.varDeg v at ho
                    have h2' := hC3_le_C2 v
                    omega
                  have hw_C2_C4 : (1 : ℝ) / 5 ≤
                      (Finset.univ.sum fun v => B2Dag.varWeight (C₂.varDeg v)) -
                        (Finset.univ.sum fun v => B2Dag.varWeight (C₄.varDeg v)) := by
                    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xi)]
                    have h1 : B2Dag.varWeight (C₂.varDeg xi) - B2Dag.varWeight (C₄.varDeg xi) = (1 : ℝ) / 5 := by
                      rw [hC2_xi2, hC4_xi1]; simp [B2Dag.varWeight]; norm_num
                    have h2 : 0 ≤ ((Finset.univ.erase xi).sum fun v =>
                        B2Dag.varWeight (C₂.varDeg v) - B2Dag.varWeight (C₄.varDeg v)) := by
                      refine Finset.sum_nonneg fun v hv => ?_
                      linarith [B2Dag.varWeight_mono (hC4_other_le v (Finset.mem_erase.mp hv).1)]
                    linarith
                  linarith
          obtain ⟨D_hi, hWF_hi, hused_hi, heval_hi, hdrop_hi⟩ := hhi_xj
          let Sbranch : ZMod 2 → NormState n := fun b =>
            if b = bA then NormState.ofDag D_hi hWF_hi
            else NormState.ofDag _ (hbit_lo xj hxj_deg2 b).1
          refine ⟨mkPlan1_ordered xj ∅ bA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
          refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xj ∅ bA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5)
            hxj_used (Finset.empty_subset _)
            (fun b => ?_) (fun b x hsat => ?_)
            (by norm_num) (by norm_num) (by norm_num)
            (fun hnt_hi => ?_) (fun b hne => ?_)
          · dsimp [Sbranch]
            by_cases hb : b = bA
            · rw [ite_pos_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_hi
            · rw [ite_neg_eq hb]
              exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hbit_lo xj hxj_deg2 b).2.1
          · dsimp [Sbranch]
            by_cases hb : b = bA
            · subst hb; rw [ite_pos_eq rfl]
              exact (NormState.ofDag_eval _ _ x).trans (heval_hi x hsat)
            · rw [ite_neg_eq hb]
              exact (NormState.ofDag_eval _ _ x).trans ((hbit_lo xj hxj_deg2 b).2.2.1 x hsat)
          · dsimp [Sbranch] at hnt_hi ⊢; rw [ite_pos_eq rfl] at hnt_hi ⊢
            exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt D_hi hWF_hi hdrop_hi hnt_hi
          · dsimp [Sbranch]; rw [ite_neg_eq hne]
            exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _ (hbit_lo xj hxj_deg2 b).1
              fun hntD _ => (hbit_lo xj hxj_deg2 b).2.2.2 hntD
      · by_cases hb_ne : bA ≠ aCp
        · exact twoAndGates_diffBit_plan ⟨C, hWF, hnorm⟩ hnt hxj_deg2 hA_mem hCp_mem
            hCp_ne_A.symm handA.symm handCp hb_ne
        · push Not at hb_ne; subst hb_ne
          have hnot_ch_ACp : ¬ (C.readersOf (.gate A.id) = ({Cp.id} : Finset ℕ) ∧
              C.outdeg (.gate Cp.id) = 1) := by
            rintro ⟨heq, _⟩
            rw [hRA_eq] at heq
            exact hB_ne_Cp (Finset.singleton_injective heq)
          have hA_no_Cp : A.reads (.gate Cp.id) = 0 := by rw [handA.reads_eq (.gate Cp.id)]; simp
          obtain ⟨qcp1, ncp1, qcp2, ncp2, hi1Cp, hi2Cp, _, _⟩ :=
            C.gate_lit_inputs_of_norm hnorm hCp_mem
          have hevA_xj : ∀ x : Fin n → ZMod 2,
              B2Dag.evalBase x (C.substAffine ⟨xj, ∅, bA⟩).gates (.gate A.id) = cA := by
            intro x
            obtain ⟨hWF₁, hC₁_gates, _⟩ := substBit_props hWF hnorm xj bA
            let A₁ := A.substVar xj (.const bA)
            have hm : A₁ ∈ (C.substAffine ⟨xj, ∅, bA⟩).gates := by
              rw [hC₁_gates]; exact List.mem_map_of_mem hA_mem
            have h1 := B2Dag.evalBase_eq_of_mem x hWF₁.1 hm
            change B2Dag.evalBase x (C.substAffine ⟨xj, ∅, bA⟩).gates (.gate A.id) =
              A₁.evalEnv (B2Dag.evalBase x (C.substAffine ⟨xj, ∅, bA⟩).gates) at h1
            rw [h1]
            have hcw := collapseConstWire_of_isAnd2 handA.symm hi1A hi2A (g' := A₁) (u := bA) rfl
              (fun hq => by simp [A₁, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
              (fun hq => by simp [A₁, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
            have hev := (collapseConstWire_spec hcw.1).1
              (B2Dag.evalBase x (C.substAffine ⟨xj, ∅, bA⟩).gates)
            rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
          have hevCp_xj : ∀ x : Fin n → ZMod 2,
              B2Dag.evalBase x ((C.substAffine ⟨xj, ∅, bA⟩).foldGate A.id (.const cA)).gates
                (.gate Cp.id) = cCp := by
            intro x
            obtain ⟨hWF₁, hC₁_gates, hids₁, _⟩ := substBit_props hWF hnorm xj bA
            have hA_C1 : A.id ∈ gateIds (C.substAffine ⟨xj, ∅, bA⟩).gates :=
              hids₁.symm ▸ mem_gateIds_iff.mpr ⟨A, hA_mem, rfl⟩
            obtain ⟨hWF_Da, _⟩ := (C.substAffine ⟨xj, ∅, bA⟩).foldGate_const_wf_and_eval_at hWF₁ hA_C1 cA
            let Cp₁ := Cp.substVar xj (.const bA)
            have hm1 : Cp₁ ∈ (C.substAffine ⟨xj, ∅, bA⟩).gates := by
              rw [hC₁_gates]; exact List.mem_map_of_mem hCp_mem
            let Cp₂ := Cp₁.substGate A.id (.const cA)
            have hm2 : Cp₂ ∈ ((C.substAffine ⟨xj, ∅, bA⟩).foldGate A.id (.const cA)).gates :=
              mem_foldGateList_of_ne (.const cA) hWF₁.1 hm1 hCp_ne_A
            have h1 := B2Dag.evalBase_eq_of_mem x hWF_Da.1 hm2
            change B2Dag.evalBase x ((C.substAffine ⟨xj, ∅, bA⟩).foldGate A.id (.const cA)).gates
              (.gate Cp.id) = Cp₂.evalEnv _ at h1
            rw [h1]
            have hcw := collapseConstWire_of_isAnd2 handCp hi1Cp hi2Cp (g' := Cp₂) (u := bA) rfl
              (fun hq => by simp [Cp₂, Cp₁, GateNode.substVar, GateNode.substGate, hi1Cp, hq,
                Wire.substVar, Wire.substGate, Wire.addConst])
              (fun hq => by simp [Cp₂, Cp₁, GateNode.substVar, GateNode.substGate, hi2Cp, hq,
                Wire.substVar, Wire.substGate, Wire.addConst])
            have hev := (collapseConstWire_spec hcw.1).1
              (B2Dag.evalBase x ((C.substAffine ⟨xj, ∅, bA⟩).foldGate A.id (.const cA)).gates)
            rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
          obtain ⟨D_hi, hWF_hi, hused_hi, heval_hi, hdrop_hi⟩ :=
            twoConstGates_branch_drop hWF hnorm hnt hxj_deg2 bA hA_mem hCp_mem
              hCp_ne_A.symm hA_no_Cp cA cCp hevA_xj hevCp_xj hnot_ch_ACp
          let Sbranch : ZMod 2 → NormState n := fun b =>
            if b = bA then NormState.ofDag D_hi hWF_hi
            else NormState.ofDag _ (hbit_lo xj hxj_deg2 b).1
          refine ⟨mkPlan1_ordered xj ∅ bA Sbranch ((48 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
          refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xj ∅ bA Sbranch ((48 : ℝ) / 5) ((40 : ℝ) / 5)
            hxj_used (Finset.empty_subset _)
            (fun b => ?_) (fun b x hsat => ?_)
            (by norm_num) (by norm_num) (by norm_num)
            (fun hnt_hi => ?_) (fun b hne => ?_)
          · dsimp [Sbranch]
            by_cases hb : b = bA
            · rw [ite_pos_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_hi
            · rw [ite_neg_eq hb]
              exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hbit_lo xj hxj_deg2 b).2.1
          · dsimp [Sbranch]
            by_cases hb : b = bA
            · subst hb; rw [ite_pos_eq rfl]
              exact (NormState.ofDag_eval _ _ x).trans (heval_hi x hsat)
            · rw [ite_neg_eq hb]
              exact (NormState.ofDag_eval _ _ x).trans ((hbit_lo xj hxj_deg2 b).2.2.1 x hsat)
          · dsimp [Sbranch] at hnt_hi ⊢; rw [ite_pos_eq rfl] at hnt_hi ⊢
            exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt D_hi hWF_hi hdrop_hi hnt_hi
          · dsimp [Sbranch]; rw [ite_neg_eq hne]
            exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _ (hbit_lo xj hxj_deg2 b).1
              fun hntD _ => (hbit_lo xj hxj_deg2 b).2.2.2 hntD
    · have hevA_xi : ∀ x : Fin n → ZMod 2,
          B2Dag.evalBase x (C.substAffine ⟨xi, ∅, aA⟩).gates (.gate A.id) = cA := by
        intro x
        obtain ⟨hWF₁, hC₁_gates, _⟩ := substBit_props hWF hnorm xi aA
        let A₁ := A.substVar xi (.const aA)
        have hm : A₁ ∈ (C.substAffine ⟨xi, ∅, aA⟩).gates := by
          rw [hC₁_gates]; exact List.mem_map_of_mem hA_mem
        have h1 := B2Dag.evalBase_eq_of_mem x hWF₁.1 hm
        change B2Dag.evalBase x (C.substAffine ⟨xi, ∅, aA⟩).gates (.gate A.id) =
          A₁.evalEnv (B2Dag.evalBase x (C.substAffine ⟨xi, ∅, aA⟩).gates) at h1
        rw [h1]
        have hcw := collapseConstWire_of_isAnd2 handA hi1A hi2A (g' := A₁) (u := aA) rfl
          (fun hq => by simp [A₁, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
          (fun hq => by simp [A₁, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
        have hev := (collapseConstWire_spec hcw.1).1
          (B2Dag.evalBase x (C.substAffine ⟨xi, ∅, aA⟩).gates)
        rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
      have hevB_xi : ∀ x : Fin n → ZMod 2,
          B2Dag.evalBase x ((C.substAffine ⟨xi, ∅, aA⟩).foldGate A.id (.const cA)).gates
            (.gate B.id) = cB := by
        intro x
        obtain ⟨hWF₁, hC₁_gates, hids₁, _⟩ := substBit_props hWF hnorm xi aA
        have hA_C1 : A.id ∈ gateIds (C.substAffine ⟨xi, ∅, aA⟩).gates :=
          hids₁.symm ▸ mem_gateIds_iff.mpr ⟨A, hA_mem, rfl⟩
        obtain ⟨hWF_Da, _⟩ := (C.substAffine ⟨xi, ∅, aA⟩).foldGate_const_wf_and_eval_at hWF₁ hA_C1 cA
        let B₁ := B.substVar xi (.const aA)
        have hm1 : B₁ ∈ (C.substAffine ⟨xi, ∅, aA⟩).gates := by
          rw [hC₁_gates]; exact List.mem_map_of_mem hB_mem
        let B₂ := B₁.substGate A.id (.const cA)
        have hm2 : B₂ ∈ ((C.substAffine ⟨xi, ∅, aA⟩).foldGate A.id (.const cA)).gates :=
          mem_foldGateList_of_ne (.const cA) hWF₁.1 hm1 hB_ne_A
        have h1 := B2Dag.evalBase_eq_of_mem x hWF_Da.1 hm2
        change B2Dag.evalBase x ((C.substAffine ⟨xi, ∅, aA⟩).foldGate A.id (.const cA)).gates
          (.gate B.id) = B₂.evalEnv _ at h1
        rw [h1]
        have hcw := collapseConstWire_of_isAnd2 handB hi1B hi2B (g' := B₂) (u := aA) rfl
          (fun hq => by simp [B₂, B₁, GateNode.substVar, GateNode.substGate, hi1B, hq,
            Wire.substVar, Wire.substGate, Wire.addConst])
          (fun hq => by simp [B₂, B₁, GateNode.substVar, GateNode.substGate, hi2B, hq,
            Wire.substVar, Wire.substGate, Wire.addConst])
        have hev := (collapseConstWire_spec hcw.1).1
          (B2Dag.evalBase x ((C.substAffine ⟨xi, ∅, aA⟩).foldGate A.id (.const cA)).gates)
        rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
      obtain ⟨D_hi, hWF_hi, hused_hi, heval_hi, hdrop_hi⟩ :=
        twoConstGates_branch_drop hWF hnorm hnt hxi_deg2 aA hA_mem hB_mem
          hB_ne_A.symm hA_no_B cA cB hevA_xi hevB_xi hchain11
      let Sbranch : ZMod 2 → NormState n := fun b =>
        if b = aA then NormState.ofDag D_hi hWF_hi
        else NormState.ofDag _ (hbit_lo xi hxi_deg2 b).1
      refine ⟨mkPlan1_ordered xi ∅ aA Sbranch ((48 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
      refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ aA Sbranch ((48 : ℝ) / 5) ((40 : ℝ) / 5)
        hxi_used (Finset.empty_subset _)
        (fun b => ?_) (fun b x hsat => ?_)
        (by norm_num) (by norm_num) (by norm_num)
        (fun hnt_hi => ?_) (fun b hne => ?_)
      · dsimp [Sbranch]
        by_cases hb : b = aA
        · rw [ite_pos_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_hi
        · rw [ite_neg_eq hb]
          exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hbit_lo xi hxi_deg2 b).2.1
      · dsimp [Sbranch]
        by_cases hb : b = aA
        · subst hb; rw [ite_pos_eq rfl]
          exact (NormState.ofDag_eval _ _ x).trans (heval_hi x hsat)
        · rw [ite_neg_eq hb]
          exact (NormState.ofDag_eval _ _ x).trans ((hbit_lo xi hxi_deg2 b).2.2.1 x hsat)
      · dsimp [Sbranch] at hnt_hi ⊢; rw [ite_pos_eq rfl] at hnt_hi ⊢
        exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt D_hi hWF_hi hdrop_hi hnt_hi
      · dsimp [Sbranch]; rw [ite_neg_eq hne]
        exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _ (hbit_lo xi hxi_deg2 b).1
          fun hntD _ => (hbit_lo xi hxi_deg2 b).2.2.2 hntD

end TruthMines.Results.B2AffineCorrelation26n
