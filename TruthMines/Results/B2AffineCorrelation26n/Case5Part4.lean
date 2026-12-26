module

public import TruthMines.Results.B2AffineCorrelation26n.Case5Cascade

/-!
# Case 5.2.2 Master Assembly (`case5_2_2_plan`) and Complete `Case 5` (`case5_plan`)

This file connects `case5_2_2_out_or_ge2_plan`, `case5_2_2_feeds_coReader_plan`,
`case5_2_2_c_plan`, `case5_2_2_d_mge3_plan`, and `case5_2_2_d_m2_plan` via the post-`B`-fold
intermediate circuits `C_mid(b)`, `C_a0`, and `C_b`, establishing `case5_2_2_plan` and the
complete `Case 5` dispatcher `case5_plan`.
-/

@[expose] public section

namespace TruthMines.Results.B2AffineCorrelation26n

/-! ### Post-`B`-Fold Setup `C_mid(b)`, High-Branch `C_a0`, and Low-Branch `C_b` -/

lemma cmid_general_522_props {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true)
    (hnot0 : ¬ IsCase0 C) (hnot3 : ¬ IsCase3 C)
    {A B D : GateNode n}
    (hA_mem : A ∈ C.gates) (hB_mem : B ∈ C.gates) (hD_mem : D ∈ C.gates)
    (hB_ne_A : B.id ≠ A.id) (hD_ne_A : D.id ≠ A.id) (hD_ne_B : D.id ≠ B.id)
    {xi xj : Fin n} (_hne_ij : xi ≠ xj)
    (hxi_deg2 : C.varDeg xi = 2)
    {aA bA cA : ZMod 2} (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA)
    {rB : BaseRef n} {cB : ZMod 2} (hxorB : IsXor2Gate B (.var xi) rB cB)
    (hrB_ne_xi : rB ≠ .var xi) (hrB_ne_A : rB ≠ .gate A.id)
    (hno_other_xi : ∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ B.id → g.reads (.var xi) = 0)
    (houtA0 : C.out.reads (.gate A.id) = 0)
    (hdA1 : C.outdeg (.gate A.id) = 1)
    (_hD_rA1 : D.reads (.gate A.id) = 1)
    (b : ZMod 2) :
    let C_mid := (C.substAffine ⟨xi, ∅, b⟩).foldGate B.id (.lit rB (b + cB))
    C_mid.WF ∧
    C_mid.usedVars ⊆ C.usedVars \ {xi} ∧
    (∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b).Sat x → C_mid.eval x = C.eval x) ∧
    C_mid.gates.length + 1 = C.gates.length ∧
    C_mid.varDeg xi = 0 ∧
    (∀ v : Fin n, v ≠ xi → C_mid.varDeg v = C.varDeg v) ∧
    C_mid.outdeg (.gate A.id) = 1 ∧
    C_mid.out.reads (.gate A.id) = 0 ∧
    (∀ v : Fin n, rB ≠ .var v → C_mid.out.reads (.var v) = 0) ∧
    A.substVar xi (.const b) ∈ C_mid.gates ∧
    D.substGate B.id (.lit rB (b + cB)) ∈ C_mid.gates ∧
    (∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ B.id →
      g.substGate B.id (.lit rB (b + cB)) ∈ C_mid.gates) ∧
    (∀ g' ∈ C_mid.gates, g'.id ≠ A.id →
      ∃ g ∈ C.gates, g.id ≠ A.id ∧ g.id ≠ B.id ∧
        g' = g.substGate B.id (.lit rB (b + cB))) := by
  let C₁ := C.substAffine ⟨xi, ∅, b⟩
  obtain ⟨hWF₁, hC₁_gates, _, _, _, _, hexcl₁, _, _, _⟩ := substBit_props hWF hnorm xi b
  obtain ⟨hWF_mid, hused_mid, heval_mid, hlen_mid, hmid_xi0, hmid_other, _⟩ :=
    foldSingleXorReader_spec hWF hnorm hnot0 hnot3 hxi_deg2 hB_mem hxorB hrB_ne_xi b
  let C_mid := C₁.foldGate B.id (.lit rB (b + cB))
  let B₁ := B.substVar xi (.const b)
  have hB₁_mem : B₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hB_mem
  obtain ⟨restB₁, hfB₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁.1 hB₁_mem
  change findGateSuffix B.id C₁.gates = some (B₁, restB₁) at hfB₁
  -- `C_mid.outdeg (.gate A.id) = 1`
  have hmid_outA : C_mid.outdeg (.gate A.id) = 1 := by
    have ho := C₁.foldGate_outdeg hWF₁ (.lit rB (b + cB)) hfB₁ (r := .gate A.id)
      (fun hc => by injection hc with hc'; exact hB_ne_A hc'.symm)
    have hB1_A0 : B₁.reads (.gate A.id) = 0 := by
      rw [GateNode.reads_substVar B xi (.const b) (by intro hc; cases hc),
        hxorB.reads_eq (.gate A.id)]
      simp [Wire.reads, hrB_ne_A]
    have hw0 : (Wire.lit rB (b + cB)).reads (.gate A.id) = 0 := by
      simp [Wire.reads, hrB_ne_A]
    rw [hB1_A0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
    exact ho.trans ((hexcl₁ A.id).1.trans hdA1)
  -- `C_mid.out.reads (.gate A.id) = 0` and `(rB ≠ .var v → C_mid.out.reads (.var v) = 0)`
  obtain ⟨hout_var0, outId, c_out, hout_eq, _⟩ := C.out_lit_gate_of_norm hWF hnorm hnt
  have hC1_out : C₁.out = .lit (.gate outId) c_out := by
    dsimp [C₁, B2Dag.substAffine]
    simp [hout_eq, Wire.substVar]
  have hmid_out_A0 : C_mid.out.reads (.gate A.id) = 0 := by
    change (C₁.out.substGate B.id (.lit rB (b + cB))).reads (.gate A.id) = 0
    rw [Wire.reads_substGate B.id (.lit rB (b + cB)) C₁.out
      (fun hc => by injection hc with hc'; exact hB_ne_A hc'.symm)]
    have hw0 : (Wire.lit rB (b + cB)).reads (.gate A.id) = 0 := by simp [Wire.reads, hrB_ne_A]
    rw [hw0, Nat.mul_zero, add_zero, (hexcl₁ A.id).2.1, houtA0]
  have hmid_out_var0 : ∀ v : Fin n, rB ≠ .var v → C_mid.out.reads (.var v) = 0 := by
    intro v hrv
    change (C₁.out.substGate B.id (.lit rB (b + cB))).reads (.var v) = 0
    rw [Wire.reads_substGate B.id (.lit rB (b + cB)) C₁.out (by intro hc; cases hc)]
    have hw0 : (Wire.lit rB (b + cB)).reads (.var v) = 0 := by simp [Wire.reads, hrv]
    have hc1_v0 : C₁.out.reads (.var v) = 0 := by rw [hC1_out]; rfl
    rw [hw0, Nat.mul_zero, add_zero, hc1_v0]
  -- `A.substVar xi (.const b) ∈ C_mid.gates`
  obtain ⟨qa1, na1, qa2, na2, hi1A, hi2A, _, hreadsA⟩ := C.gate_lit_inputs_of_norm hnorm hA_mem
  have hA1_mem : A.substVar xi (.const b) ∈ C₁.gates := by
    rw [hC₁_gates]; exact List.mem_map_of_mem hA_mem
  have hA_no_B : (A.substVar xi (.const b)).reads (.gate B.id) = 0 := by
    rw [GateNode.reads_substVar A xi (.const b) (by intro hc; cases hc),
      handA.reads_eq (.gate B.id)]
    rfl
  have hA_subB : (A.substVar xi (.const b)).substGate B.id (.lit rB (b + cB)) =
      A.substVar xi (.const b) := by
    have hq1_notB : qa1 ≠ .gate B.id := by
      intro hc; have hr := handA.reads_eq (.gate B.id); rw [hreadsA] at hr; simp [hc] at hr
    have hq2_notB : qa2 ≠ .gate B.id := by
      intro hc; have hr := handA.reads_eq (.gate B.id); rw [hreadsA] at hr; simp [hc] at hr
    have hw1 : ((A.substVar xi (.const b)).in1).substGate B.id (.lit rB (b + cB)) =
        (A.substVar xi (.const b)).in1 := by
      dsimp [GateNode.substVar]; rw [hi1A]
      cases qa1 with
      | var u =>
          by_cases hu : u = xi <;> simp [Wire.substVar, Wire.addConst, Wire.substGate, hu]
      | gate gid =>
          have hg : gid ≠ B.id := fun hc => hq1_notB (congrArg BaseRef.gate hc)
          simp [Wire.substVar, Wire.substGate, hg]
    have hw2 : ((A.substVar xi (.const b)).in2).substGate B.id (.lit rB (b + cB)) =
        (A.substVar xi (.const b)).in2 := by
      dsimp [GateNode.substVar]; rw [hi2A]
      cases qa2 with
      | var u =>
          by_cases hu : u = xi <;> simp [Wire.substVar, Wire.addConst, Wire.substGate, hu]
      | gate gid =>
          have hg : gid ≠ B.id := fun hc => hq2_notB (congrArg BaseRef.gate hc)
          simp [Wire.substVar, Wire.substGate, hg]
    rcases hAs : A.substVar xi (.const b) with ⟨idA, opA, i1A, i2A⟩
    rw [hAs] at hw1 hw2
    simp [GateNode.substGate, hw1, hw2]
  have hA_in_mid : A.substVar xi (.const b) ∈ C_mid.gates := by
    have hm := mem_foldGateList_of_ne (.lit rB (b + cB)) hWF₁.1 hA1_mem hB_ne_A.symm
    rwa [hA_subB] at hm
  -- Every `g ∈ C.gates` (`g.id ≠ A.id`, `g.id ≠ B.id`) becomes `g.substGate B.id (.lit rB (b + cB))`
  have hother_in_mid : ∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ B.id →
      g.substGate B.id (.lit rB (b + cB)) ∈ C_mid.gates := by
    intro g hg_m hg_neA hg_neB
    obtain ⟨q1, n1, q2, n2, hi1, hi2, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hg_m
    have hg_xi0 := hno_other_xi g hg_m hg_neA hg_neB
    have hg_sub : g.substVar xi (.const b) = g :=
      substVar_eq_self_of_reads_zero hi1 hi2 hg_xi0 (.const b)
    have hg_C1 : g ∈ C₁.gates := by
      rw [hC₁_gates, ← hg_sub]; exact List.mem_map_of_mem hg_m
    exact mem_foldGateList_of_ne (.lit rB (b + cB)) hWF₁.1 hg_C1 hg_neB
  have hinv_mid : ∀ g' ∈ C_mid.gates, g'.id ≠ A.id →
      ∃ g ∈ C.gates, g.id ≠ A.id ∧ g.id ≠ B.id ∧
        g' = g.substGate B.id (.lit rB (b + cB)) := by
    intro g' hg'_m hg'_neA
    obtain ⟨g₁, hg₁_m, hg₁_neB, rfl⟩ := mem_foldGateList_inv hWF₁.1 hg'_m
    rw [hC₁_gates] at hg₁_m
    obtain ⟨g, hg_m, rfl⟩ := List.mem_map.mp hg₁_m
    have hgid_neA : g.id ≠ A.id := hg'_neA
    have hgid_neB : g.id ≠ B.id := hg₁_neB
    obtain ⟨q1, n1, q2, n2, hi1, hi2, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hg_m
    have hg_sub : g.substVar xi (.const b) = g :=
      substVar_eq_self_of_reads_zero hi1 hi2 (hno_other_xi g hg_m hgid_neA hgid_neB) (.const b)
    rw [hg_sub]
    exact ⟨g, hg_m, hgid_neA, hgid_neB, rfl⟩
  exact ⟨hWF_mid, hused_mid, heval_mid, hlen_mid, hmid_xi0, hmid_other, hmid_outA,
    hmid_out_A0, hmid_out_var0, hA_in_mid, hother_in_mid D hD_mem hD_ne_A hD_ne_B,
    hother_in_mid, hinv_mid⟩

lemma cmid_ca0_setup {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true)
    (hnot0 : ¬ IsCase0 C) (hnot3 : ¬ IsCase3 C)
    {A B D : GateNode n}
    (hA_mem : A ∈ C.gates) (hB_mem : B ∈ C.gates) (hD_mem : D ∈ C.gates)
    (hB_ne_A : B.id ≠ A.id) (hD_ne_A : D.id ≠ A.id) (hD_ne_B : D.id ≠ B.id)
    {xi xj : Fin n} (hne_ij : xi ≠ xj)
    (hxi_deg2 : C.varDeg xi = 2) (hxj_deg2 : C.varDeg xj = 2)
    {aA bA cA : ZMod 2} (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA)
    {rB : BaseRef n} {cB : ZMod 2} (hxorB : IsXor2Gate B (.var xi) rB cB)
    (hrB_ne_xi : rB ≠ .var xi) (hrB_ne_A : rB ≠ .gate A.id)
    (hno_other_xi : ∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ B.id → g.reads (.var xi) = 0)
    (hno_other_A : ∀ g ∈ C.gates, g.id ≠ D.id → g.reads (.gate A.id) = 0)
    (houtA0 : C.out.reads (.gate A.id) = 0)
    (hdA1 : C.outdeg (.gate A.id) = 1)
    (hD_rA1 : D.reads (.gate A.id) = 1) :
    let C_mid := (C.substAffine ⟨xi, ∅, aA⟩).foldGate B.id (.lit rB (aA + cB))
    let C_a0 := C_mid.foldGate A.id (.const cA)
    C_a0.WF ∧
    C_a0.usedVars ⊆ C.usedVars \ {xi} ∧
    (∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ aA).Sat x → C_a0.eval x = C.eval x) ∧
    C_a0.gates.length + 2 = C.gates.length ∧
    C_a0.varDeg xi = 0 ∧
    C_a0.varDeg xj = 1 ∧
    (∀ v : Fin n, v ≠ xi → v ≠ xj → C_a0.varDeg v = C.varDeg v) ∧
    (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
      (Finset.univ.sum fun v => B2Dag.varWeight (C_a0.varDeg v)) = (31 : ℝ) / 5 ∧
    C_a0.out = C_mid.out.substGate A.id (.const cA) ∧
    C_a0.outdeg (.gate D.id) = C_mid.outdeg (.gate D.id) ∧
    (D.substGate B.id (.lit rB (aA + cB))).substGate A.id (.const cA) ∈ C_a0.gates ∧
    (∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ B.id → g.id ≠ D.id →
      g.substGate B.id (.lit rB (aA + cB)) ∈ C_a0.gates) := by
  obtain ⟨hWF_mid, hused_mid, heval_mid, hlen_mid, hmid_xi0, hmid_other, hmid_outA,
    _, _, hA_in_mid, hD_in_mid, hother_in_mid, _⟩ :=
    cmid_general_522_props hWF hnorm hnt hnot0 hnot3 hA_mem hB_mem hD_mem
      hB_ne_A hD_ne_A hD_ne_B hne_ij hxi_deg2 handA hxorB hrB_ne_xi hrB_ne_A
      hno_other_xi houtA0 hdA1 hD_rA1 aA
  let C_mid := (C.substAffine ⟨xi, ∅, aA⟩).foldGate B.id (.lit rB (aA + cB))
  change C_mid.WF at hWF_mid
  let A_mid := A.substVar xi (.const aA)
  change A_mid ∈ C_mid.gates at hA_in_mid
  obtain ⟨qa1, na1, qa2, na2, hi1A, hi2A, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hA_mem
  have hcwA := collapseConstWire_of_isAnd2 handA hi1A hi2A (g' := A_mid) (u := aA) rfl
    (fun hq => by simp [A_mid, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
    (fun hq => by simp [A_mid, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
  have hcwA_eq : collapseConstWire A_mid = .const cA := hcwA.2.1 rfl
  obtain ⟨restA, hfA⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_mid.1 hA_in_mid
  change findGateSuffix A.id C_mid.gates = some (A_mid, restA) at hfA
  let C_a0 := C_mid.foldGate A.id (.const cA)
  have hWF_a0 : C_a0.WF := C_mid.foldGate_wf hWF_mid hfA trivial
  have heval_a0 : ∀ x : Fin n → ZMod 2, C_a0.eval x = C_mid.eval x :=
    C_mid.foldGate_eval hWF_mid hfA trivial fun x => by
      have hev := (collapseConstWire_spec hcwA.1).1 (B2Dag.evalBase x restA)
      rw [hcwA_eq] at hev; exact hev.symm
  have hused_a0 : C_a0.usedVars ⊆ C.usedVars \ {xi} :=
    Finset.Subset.trans
      (C_mid.foldGate_usedVars_subset hWF_mid hfA fun v hv => by simp [Wire.reads] at hv)
      hused_mid
  have hlen_a0 : C_a0.gates.length + 2 = C.gates.length := by
    have hl := C_mid.foldGate_gates_length hWF_mid (.const cA) hfA
    change C_a0.gates.length + 1 = C_mid.gates.length at hl
    change C_mid.gates.length + 1 = C.gates.length at hlen_mid
    omega
  have hAmid_reads_var : ∀ v : Fin n, A_mid.reads (.var v) = if v = xj then 1 else 0 := by
    intro v
    by_cases hvi : v = xi
    · subst hvi
      rw [GateNode.reads_substVar_self A v (w := .const aA) rfl, ite_neg_eq hne_ij]
    · have hne_ref : (BaseRef.var v : BaseRef n) ≠ .var xi := fun hc => by
        injection hc with hc'; exact hvi hc'
      rw [GateNode.reads_substVar A xi (.const aA) hne_ref, handA.reads_eq (.var v)]
      simp [Wire.reads, hne_ref.symm, eq_comm]
  have ha0_xi0 : C_a0.varDeg xi = 0 := by
    have ho := C_mid.foldGate_outdeg hWF_mid (.const cA) hfA (r := .var xi) (by intro hc; cases hc)
    have hw0 : (Wire.const cA : Wire n).reads (.var xi) = 0 := rfl
    rw [hw0, Nat.mul_zero, add_zero, hAmid_reads_var xi, ite_neg_eq hne_ij, add_zero] at ho
    exact ho.trans hmid_xi0
  have ha0_xj1 : C_a0.varDeg xj = 1 := by
    have ho := C_mid.foldGate_outdeg hWF_mid (.const cA) hfA (r := .var xj) (by intro hc; cases hc)
    have hw0 : (Wire.const cA : Wire n).reads (.var xj) = 0 := rfl
    rw [hw0, Nat.mul_zero, add_zero, hAmid_reads_var xj, ite_pos_eq rfl] at ho
    change C_a0.varDeg xj + 1 = C_mid.varDeg xj at ho
    rw [hmid_other xj hne_ij.symm, hxj_deg2] at ho
    omega
  have ha0_other : ∀ v : Fin n, v ≠ xi → v ≠ xj → C_a0.varDeg v = C.varDeg v := by
    intro v hvi hvj
    have ho := C_mid.foldGate_outdeg hWF_mid (.const cA) hfA (r := .var v) (by intro hc; cases hc)
    have hw0 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
    rw [hw0, Nat.mul_zero, add_zero, hAmid_reads_var v, ite_neg_eq hvj, add_zero] at ho
    exact ho.trans (hmid_other v hvi)
  have hw_a0 :
      (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (C_a0.varDeg v)) = (31 : ℝ) / 5 := by
    rw [← Finset.sum_sub_distrib]
    have h1 := (Finset.add_sum_erase Finset.univ
      (fun v => B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C_a0.varDeg v))
      (Finset.mem_univ xi)).symm
    have hxj_er : xj ∈ Finset.univ.erase xi :=
      Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ xj⟩
    have h2 := (Finset.add_sum_erase (Finset.univ.erase xi)
      (fun v => B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C_a0.varDeg v))
      hxj_er).symm
    rw [h1, h2]
    have hrest0 : (((Finset.univ.erase xi).erase xj).sum fun v =>
        B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C_a0.varDeg v)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      obtain ⟨hvj, hvi⟩ := by
        simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using hv
      rw [ha0_other v hvi hvj, sub_self]
    rw [hrest0, add_zero, hxi_deg2, ha0_xi0, hxj_deg2, ha0_xj1]
    simp [B2Dag.varWeight]
    norm_num
  have ha0_outD : C_a0.outdeg (.gate D.id) = C_mid.outdeg (.gate D.id) := by
    have ho := C_mid.foldGate_outdeg hWF_mid (.const cA) hfA (r := .gate D.id)
      (fun hc => by injection hc with hc'; exact hD_ne_A hc')
    have hAmid_D0 : A_mid.reads (.gate D.id) = 0 := by
      rw [GateNode.reads_substVar A xi (.const aA) (by intro hc; cases hc),
        handA.reads_eq (.gate D.id)]
      rfl
    have hw0 : (Wire.const cA : Wire n).reads (.gate D.id) = 0 := rfl
    rw [hAmid_D0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
    exact ho
  have hDa0_mem : (D.substGate B.id (.lit rB (aA + cB))).substGate A.id (.const cA) ∈ C_a0.gates :=
    mem_foldGateList_of_ne (.const cA) hWF_mid.1 hD_in_mid hD_ne_A
  have hsurv_a0 : ∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ B.id → g.id ≠ D.id →
      g.substGate B.id (.lit rB (aA + cB)) ∈ C_a0.gates := by
    intro g hg_m hg_neA hg_neB hg_neD
    obtain ⟨q1, n1, q2, n2, hi1, hi2, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hg_m
    let g_mid := g.substGate B.id (.lit rB (aA + cB))
    have hg_mid_m : g_mid ∈ C_mid.gates := hother_in_mid g hg_m hg_neA hg_neB
    have hi1_m : g_mid.in1 = .lit (subRef B.id rB q1) (n1 + subShift B.id (aA + cB) q1) := by
      dsimp [g_mid, GateNode.substGate]; rw [hi1]; exact wire_substGate_lit_eq _ _ _ _ _
    have hi2_m : g_mid.in2 = .lit (subRef B.id rB q2) (n2 + subShift B.id (aA + cB) q2) := by
      dsimp [g_mid, GateNode.substGate]; rw [hi2]; exact wire_substGate_lit_eq _ _ _ _ _
    have hg_mid_A0 : g_mid.reads (.gate A.id) = 0 := by
      rw [GateNode.reads_substGate g B.id (.lit rB (aA + cB))
        (fun hc => by injection hc with hc'; exact hB_ne_A hc'.symm),
        hno_other_A g hg_m hg_neD]
      have hw0 : (Wire.lit rB (aA + cB)).reads (.gate A.id) = 0 := by simp [Wire.reads, hrB_ne_A]
      rw [hw0, Nat.mul_zero, add_zero]
    have hsub := substGate_eq_self_of_reads_zero hi1_m hi2_m hg_mid_A0 (.const cA)
    have hm := mem_foldGateList_of_ne (.const cA) hWF_mid.1 hg_mid_m hg_neA
    rwa [hsub] at hm
  exact ⟨hWF_a0, hused_a0, fun x hs => (heval_a0 x).trans (heval_mid x hs), hlen_a0,
    ha0_xi0, ha0_xj1, ha0_other, hw_a0, rfl, ha0_outD, hDa0_mem, hsurv_a0⟩

lemma bitFix_hi_of_dag_plan {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true)
    (hnot0 : ¬ IsCase0 C) (hnot1 : ¬ IsCase1 C) (hnot3 : ¬ IsCase3 C)
    {xi : Fin n} (hxi_deg2 : C.varDeg xi = 2) (aA : ZMod 2)
    (M_hi : B2Dag n) (hWF_hi : M_hi.WF)
    (hused_hi : M_hi.usedVars ⊆ C.usedVars \ {xi})
    (heval_hi : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ aA).Sat x → M_hi.eval x = C.eval x)
    (hdrop_or_triv :
      (∀ gid : ℕ, M_hi.out.reads (.gate gid) = 0) ∨
      (46 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (M_hi.gates.length : ℝ)) +
        ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (M_hi.varDeg v)))) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS ⟨C, hWF, hnorm⟩ [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS ⟨C, hWF, hnorm⟩ := by
  have hxi_used : xi ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  let Sbranch : ZMod 2 → NormState n := fun b =>
    if b = aA then NormState.ofDag M_hi hWF_hi
    else NormState.ofDag _ (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
  refine ⟨mkPlan1_ordered xi ∅ aA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
  refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ aA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5)
    hxi_used (Finset.empty_subset _)
    (fun b => by
      dsimp [Sbranch]; split_ifs with hb
      · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_hi
      · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
          (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.1)
    (fun b x hsat => by
      dsimp [Sbranch]; split_ifs with hb
      · rw [hb] at hsat
        exact (NormState.ofDag_eval _ _ x).trans (heval_hi x hsat)
      · exact (NormState.ofDag_eval _ _ x).trans
          ((lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.1 x hsat))
    (by norm_num) (by norm_num) (by norm_num)
    (fun hnt_hi => by
      have hS : Sbranch aA = NormState.ofDag M_hi hWF_hi := by simp [Sbranch]
      rw [hS] at hnt_hi ⊢
      rcases hdrop_or_triv with hno_gate | hdrop
      · obtain ⟨_, gid, hrg⟩ := NormState.ofDag_nontrivial_imp M_hi hWF_hi hnt_hi
        rw [hno_gate gid] at hrg; cases hrg
      · exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt M_hi hWF_hi
          (fun _ _ => hdrop) hnt_hi)
    (fun b hne => by
      dsimp only [Sbranch]; simp only [hne, ↓reduceIte]
      exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _
        (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
        fun hntD _ => (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.2 hntD)

lemma cmid_cb_setup {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true)
    (hnot0 : ¬ IsCase0 C) (hnot3 : ¬ IsCase3 C)
    {A B D : GateNode n}
    (hA_mem : A ∈ C.gates) (hB_mem : B ∈ C.gates) (hD_mem : D ∈ C.gates)
    (hB_ne_A : B.id ≠ A.id) (hD_ne_A : D.id ≠ A.id) (hD_ne_B : D.id ≠ B.id)
    {xi xj xk : Fin n} (hik : xi ≠ xk) (hij : xi ≠ xj) (hkj : xk ≠ xj)
    (hxi_deg2 : C.varDeg xi = 2) (hxj_deg2 : C.varDeg xj = 2) (hxk_deg1 : C.varDeg xk = 1)
    {aA bA cA : ZMod 2} (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA)
    {rB : BaseRef n} {cB : ZMod 2} (hxorB : IsXor2Gate B (.var xi) rB cB)
    (hrB_ne_xi : rB ≠ .var xi) (hrB_ne_A : rB ≠ .gate A.id)
    (hno_other_xi : ∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ B.id → g.reads (.var xi) = 0)
    (hno_other_A : ∀ g ∈ C.gates, g.id ≠ D.id → g.reads (.gate A.id) = 0)
    (houtA0 : C.out.reads (.gate A.id) = 0)
    (hdA1 : C.outdeg (.gate A.id) = 1)
    (hD_rA1 : D.reads (.gate A.id) = 1)
    {u_D : BaseRef n} {cD : ZMod 2}
    (hxorD : IsXor2Gate D (.gate A.id) u_D cD)
    (huD'_eq : subRef B.id rB u_D = .var xk)
    (hmid_hi_out_xk0 :
      ((C.substAffine ⟨xi, ∅, aA⟩).foldGate B.id (.lit rB (aA + cB))).out.reads (.var xk) = 0) :
    let C_mid_hi := (C.substAffine ⟨xi, ∅, aA⟩).foldGate B.id (.lit rB (aA + cB))
    let C_mid_lo := (C.substAffine ⟨xi, ∅, aA + 1⟩).foldGate B.id (.lit rB ((aA + 1) + cB))
    let C_b := C_mid_lo.foldGate A.id (.lit (.var xj) (bA + cA))
    let cD_lo := cD + subShift B.id ((aA + 1) + cB) u_D
    let D_b := (D.substGate B.id (.lit rB ((aA + 1) + cB))).substGate A.id (.lit (.var xj) (bA + cA))
    C_b.WF ∧
    C_b.usedVars ⊆ C.usedVars \ {xi} ∧
    (∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ (aA + 1)).Sat x → C_b.eval x = C.eval x) ∧
    C_b.gates.length + 2 = C.gates.length ∧
    C_b.varDeg xi = 0 ∧
    C_b.varDeg xk = 1 ∧
    C_b.varDeg xj = 2 ∧
    (∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → C_b.varDeg v = C.varDeg v) ∧
    C_b.out.reads (.var xk) = 0 ∧
    C_b.outdeg (.gate D.id) = C_mid_hi.outdeg (.gate D.id) ∧
    D_b ∈ C_b.gates ∧
    IsXor2Gate D_b (.var xj) (.var xk) (cD_lo + (bA + cA)) ∧
    (∀ g' ∈ C_b.gates, g'.id ≠ D.id →
      ∃ g ∈ C.gates, g.id ≠ A.id ∧ g.id ≠ B.id ∧ g.id ≠ D.id ∧
        g' = g.substGate B.id (.lit rB ((aA + 1) + cB))) := by
  let b_lo : ZMod 2 := aA + 1
  obtain ⟨hWF_lo, hused_lo, heval_lo, hlen_lo, hlo_xi0, hlo_other, hlo_outA,
    hlo_out_A0, _, hA_in_lo, hD_in_lo, hother_in_lo, hinv_lo⟩ :=
    cmid_general_522_props hWF hnorm hnt hnot0 hnot3 hA_mem hB_mem hD_mem
      hB_ne_A hD_ne_A hD_ne_B hij hxi_deg2 handA hxorB hrB_ne_xi hrB_ne_A
      hno_other_xi houtA0 hdA1 hD_rA1 b_lo
  let C_mid_lo := (C.substAffine ⟨xi, ∅, b_lo⟩).foldGate B.id (.lit rB (b_lo + cB))
  change C_mid_lo.WF at hWF_lo
  let A_lo := A.substVar xi (.const b_lo)
  change A_lo ∈ C_mid_lo.gates at hA_in_lo
  obtain ⟨qa1, na1, qa2, na2, hi1A, hi2A, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hA_mem
  have hne_blo : b_lo ≠ aA := by
    dsimp [b_lo]
    have halg : ∀ x : ZMod 2, x + 1 ≠ x := by decide
    exact halg aA
  have hne_ij_ref : (BaseRef.var xj : BaseRef n) ≠ .var xi := fun hc => by
    injection hc with hc'; exact hij hc'.symm
  have h1_lit : qa1 = .var xj → A_lo.in1 = .lit (.var xj) na1 := by
    rintro rfl; simp [A_lo, GateNode.substVar, hi1A, Wire.substVar, hij.symm]
  have h2_lit : qa2 = .var xj → A_lo.in2 = .lit (.var xj) na2 := by
    rintro rfl; simp [A_lo, GateNode.substVar, hi2A, Wire.substVar, hij.symm]
  have hcwA := collapseConstWire_of_isAnd2 handA hi1A hi2A (g' := A_lo) (u := b_lo) rfl
    (fun hq => by simp [A_lo, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
    (fun hq => by simp [A_lo, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
  have hcwA_eq : collapseConstWire A_lo = .lit (.var xj) (bA + cA) :=
    hcwA.2.2 hne_blo h1_lit h2_lit
  obtain ⟨restA, hfA⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_lo.1 hA_in_lo
  change findGateSuffix A.id C_mid_lo.gates = some (A_lo, restA) at hfA
  let C_b := C_mid_lo.foldGate A.id (.lit (.var xj) (bA + cA))
  have hWF_b : C_b.WF := C_mid_lo.foldGate_wf hWF_lo hfA trivial
  have heval_b : ∀ x : Fin n → ZMod 2, C_b.eval x = C_mid_lo.eval x :=
    C_mid_lo.foldGate_eval hWF_lo hfA trivial fun x => by
      have hev := (collapseConstWire_spec hcwA.1).1 (B2Dag.evalBase x restA)
      rw [hcwA_eq] at hev; exact hev.symm
  have hxj_used : xj ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  have hused_b : C_b.usedVars ⊆ C.usedVars \ {xi} := by
    have h1 : C_b.usedVars ⊆ C_mid_lo.usedVars :=
      C_mid_lo.foldGate_usedVars_subset hWF_lo hfA fun v hv => by
        rw [← hcwA_eq] at hv; exact (collapseConstWire_spec hcwA.1).2.2 (.var v) hv
    exact Finset.Subset.trans h1 hused_lo
  have hlen_b : C_b.gates.length + 2 = C.gates.length := by
    have hl := C_mid_lo.foldGate_gates_length hWF_lo (.lit (.var xj) (bA + cA)) hfA
    change C_b.gates.length + 1 = C_mid_lo.gates.length at hl
    change C_mid_lo.gates.length + 1 = C.gates.length at hlen_lo
    omega
  have hAlo_reads_var : ∀ v : Fin n, A_lo.reads (.var v) = if v = xj then 1 else 0 := by
    intro v
    by_cases hvi : v = xi
    · subst hvi
      rw [GateNode.reads_substVar_self A v (w := .const b_lo) rfl, ite_neg_eq hij]
    · have hne_ref : (BaseRef.var v : BaseRef n) ≠ .var xi := fun hc => by
        injection hc with hc'; exact hvi hc'
      rw [GateNode.reads_substVar A xi (.const b_lo) hne_ref, handA.reads_eq (.var v)]
      simp [Wire.reads, hne_ref.symm, eq_comm]
  have hb_varDeg : ∀ v : Fin n, C_b.varDeg v = C_mid_lo.varDeg v := by
    intro v
    have ho := C_mid_lo.foldGate_outdeg hWF_lo (.lit (.var xj) (bA + cA)) hfA
      (r := .var v) (by intro hc; cases hc)
    rw [hlo_outA, Nat.one_mul, hAlo_reads_var v] at ho
    by_cases hvj : v = xj
    · subst hvj
      have hw1 : (Wire.lit (.var v : BaseRef n) (bA + cA)).reads (.var v) = 1 := by
        simp [Wire.reads]
      rw [ite_pos_eq rfl, hw1] at ho
      change C_b.varDeg v + 1 = C_mid_lo.varDeg v + 1 at ho; omega
    · have hw0 : (Wire.lit (.var xj : BaseRef n) (bA + cA)).reads (.var v) = 0 := by
        have hne_jv : (BaseRef.var xj : BaseRef n) ≠ .var v := fun hc => by
          injection hc with hc'; exact hvj hc'.symm
        simp [Wire.reads, hne_jv]
      rw [ite_neg_eq hvj, hw0, add_zero, add_zero] at ho
      exact ho
  have hb_xi0 : C_b.varDeg xi = 0 := (hb_varDeg xi).trans hlo_xi0
  have hb_xk1 : C_b.varDeg xk = 1 := (hb_varDeg xk).trans ((hlo_other xk hik.symm).trans hxk_deg1)
  have hb_xj2 : C_b.varDeg xj = 2 := (hb_varDeg xj).trans ((hlo_other xj hij.symm).trans hxj_deg2)
  have hb_other : ∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → C_b.varDeg v = C.varDeg v :=
    fun v hvi _ _ => (hb_varDeg v).trans (hlo_other v hvi)
  -- `C_b.out.reads (.var xk) = 0`
  have _ := hmid_hi_out_xk0
  have hlo_out_xk0 : C_mid_lo.out.reads (.var xk) = 0 := by
    obtain ⟨_, outId, c_out, hout_eq, _⟩ := C.out_lit_gate_of_norm hWF hnorm hnt
    let C₁ := C.substAffine ⟨xi, ∅, b_lo⟩
    have hC1_out : C₁.out = .lit (.gate outId) c_out := by
      dsimp [C₁, B2Dag.substAffine]
      simp [hout_eq, Wire.substVar]
    change (C₁.out.substGate B.id (.lit rB (b_lo + cB))).reads (.var xk) = 0
    rw [Wire.reads_substGate B.id (.lit rB (b_lo + cB)) C₁.out (by intro hc; cases hc)]
    have hc1_v0 : C₁.out.reads (.var xk) = 0 := by rw [hC1_out]; rfl
    rw [hc1_v0, zero_add]
    cases hr_c : rB with
    | gate _ => rfl
    | var v₀ =>
        have hxorB_v : IsXor2Gate B (.var xi) (.var v₀) cB := hr_c ▸ hxorB
        have hexB := xorGate_isExcl_of_exclTrees hnorm hnot0 hnot3 hB_mem hxorB_v
          (by simp [exclTreeOfRef]) (by simp [exclTreeOfRef])
        have hc1_B0 : C₁.out.reads (.gate B.id) = 0 := by
          have h0 := hexB.2.1; rw [hout_eq] at h0; rw [hC1_out]; exact h0
        rw [hc1_B0, zero_mul]
  have hb_out_xk0 : C_b.out.reads (.var xk) = 0 := by
    change (C_mid_lo.out.substGate A.id (.lit (.var xj) (bA + cA))).reads (.var xk) = 0
    rw [Wire.reads_substGate A.id (.lit (.var xj) (bA + cA)) C_mid_lo.out (by intro hc; cases hc),
      hlo_out_A0, zero_mul, add_zero]
    exact hlo_out_xk0
  -- `C_b.outdeg (.gate D.id) = C_mid_hi.outdeg (.gate D.id)`
  have hmid_outD_eq : ∀ b : ZMod 2,
      ((C.substAffine ⟨xi, ∅, b⟩).foldGate B.id (.lit rB (b + cB))).outdeg (.gate D.id) +
        B.reads (.gate D.id) =
      C.outdeg (.gate D.id) +
        C.outdeg (.gate B.id) * (if rB = .gate D.id then 1 else 0) := by
    intro b
    let C₁ := C.substAffine ⟨xi, ∅, b⟩
    obtain ⟨hWF₁, hC₁_g, _, _, _, _, hexcl₁, _, _, _⟩ := substBit_props hWF hnorm xi b
    let B₁ := B.substVar xi (.const b)
    have hB₁_m : B₁ ∈ C₁.gates := by rw [hC₁_g]; exact List.mem_map_of_mem hB_mem
    obtain ⟨_, hfB₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁.1 hB₁_m
    change findGateSuffix B.id C₁.gates = some (B₁, _) at hfB₁
    have ho := C₁.foldGate_outdeg hWF₁ (.lit rB (b + cB)) hfB₁ (r := .gate D.id)
      (fun hc => by injection hc with hc'; exact hD_ne_B hc')
    have hB1_D : B₁.reads (.gate D.id) = B.reads (.gate D.id) := by
      rw [GateNode.reads_substVar B xi (.const b) (by intro hc; cases hc)]; rfl
    rw [hB1_D, (hexcl₁ D.id).1, (hexcl₁ B.id).1] at ho
    simpa [Wire.reads] using ho
  have hb_outD : C_b.outdeg (.gate D.id) =
      ((C.substAffine ⟨xi, ∅, aA⟩).foldGate B.id (.lit rB (aA + cB))).outdeg (.gate D.id) := by
    have ho := C_mid_lo.foldGate_outdeg hWF_lo (.lit (.var xj) (bA + cA)) hfA
      (r := .gate D.id) (fun hc => by injection hc with hc'; exact hD_ne_A hc')
    have hAlo_D0 : A_lo.reads (.gate D.id) = 0 := by
      rw [GateNode.reads_substVar A xi (.const b_lo) (by intro hc; cases hc),
        handA.reads_eq (.gate D.id)]
      rfl
    have hw0 : (Wire.lit (.var xj : BaseRef n) (bA + cA)).reads (.gate D.id) = 0 := rfl
    rw [hAlo_D0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
    change C_b.outdeg (.gate D.id) = C_mid_lo.outdeg (.gate D.id) at ho
    have h1 := hmid_outD_eq b_lo
    change C_mid_lo.outdeg (.gate D.id) + B.reads (.gate D.id) =
      C.outdeg (.gate D.id) + C.outdeg (.gate B.id) * (if rB = .gate D.id then 1 else 0) at h1
    have h2 := hmid_outD_eq aA
    omega
  -- `D_b ∈ C_b.gates` and `IsXor2Gate D_b (.var xj) (.var xk) _`
  obtain ⟨qd1, nd1, qd2, nd2, hi1D, hi2D, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hD_mem
  let D_lo := D.substGate B.id (.lit rB (b_lo + cB))
  let D_b := D_lo.substGate A.id (.lit (.var xj) (bA + cA))
  have hDb_mem : D_b ∈ C_b.gates :=
    mem_foldGateList_of_ne (.lit (.var xj) (bA + cA)) hWF_lo.1 hD_in_lo hD_ne_A
  have hsubA : subRef B.id rB (.gate A.id) = .gate A.id := by
    dsimp [subRef]
    have hne : (BaseRef.gate A.id : BaseRef n) ≠ .gate B.id := fun hc => by
      injection hc with hc'; exact hB_ne_A hc'.symm
    rw [ite_neg_eq hne]
  have hshA : subShift B.id (b_lo + cB) (.gate A.id : BaseRef n) = 0 := by
    dsimp [subShift]
    have hne : (BaseRef.gate A.id : BaseRef n) ≠ .gate B.id := fun hc => by
      injection hc with hc'; exact hB_ne_A hc'.symm
    rw [ite_neg_eq hne]
  have hx_Dlo := isXor2Gate_substGate_lit hi1D hi2D hxorD B.id rB (b_lo + cB)
    (by rw [hsubA, huD'_eq]; intro hc; cases hc)
  rw [hsubA, huD'_eq, hshA, add_zero] at hx_Dlo
  have hi1_Dlo : D_lo.in1 = .lit (subRef B.id rB qd1) (nd1 + subShift B.id (b_lo + cB) qd1) := by
    dsimp [D_lo, GateNode.substGate]; rw [hi1D]; exact wire_substGate_lit_eq _ _ _ _ _
  have hi2_Dlo : D_lo.in2 = .lit (subRef B.id rB qd2) (nd2 + subShift B.id (b_lo + cB) qd2) := by
    dsimp [D_lo, GateNode.substGate]; rw [hi2D]; exact wire_substGate_lit_eq _ _ _ _ _
  have hsub_AA : subRef A.id (.var xj) (.gate A.id) = .var xj := by simp [subRef]
  have hsub_Axk : subRef A.id (.var xj) (.var xk) = .var xk := rfl
  have hsh_AA : subShift A.id (bA + cA) (.gate A.id : BaseRef n) = bA + cA := by simp [subShift]
  have hsh_Axk : subShift A.id (bA + cA) (.var xk) = 0 := rfl
  have hne_jk_ref : (BaseRef.var xj : BaseRef n) ≠ .var xk := fun hc => by
    injection hc with hc'; exact hkj hc'.symm
  have hx_Db := isXor2Gate_substGate_lit hi1_Dlo hi2_Dlo hx_Dlo A.id (.var xj) (bA + cA)
    (by rw [hsub_AA, hsub_Axk]; exact hne_jk_ref)
  rw [hsub_AA, hsub_Axk, hsh_AA, hsh_Axk, add_zero] at hx_Db
  -- Inverse characterization of `g' ∈ C_b.gates` (`g'.id ≠ D.id`)
  have hinv_b : ∀ g' ∈ C_b.gates, g'.id ≠ D.id →
      ∃ g ∈ C.gates, g.id ≠ A.id ∧ g.id ≠ B.id ∧ g.id ≠ D.id ∧
        g' = g.substGate B.id (.lit rB (b_lo + cB)) := by
    intro g' hg'_m hg'_neD
    obtain ⟨g_lo, hglo_m, hglo_neA, rfl⟩ := mem_foldGateList_inv hWF_lo.1 hg'_m
    obtain ⟨g, hg_m, hg_neA, hg_neB, rfl⟩ := hinv_lo g_lo hglo_m hglo_neA
    have hg_neD : g.id ≠ D.id := hg'_neD
    obtain ⟨q1, n1, q2, n2, hi1, hi2, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hg_m
    let g_mid := g.substGate B.id (.lit rB (b_lo + cB))
    have hi1_m : g_mid.in1 = .lit (subRef B.id rB q1) (n1 + subShift B.id (b_lo + cB) q1) := by
      dsimp [g_mid, GateNode.substGate]; rw [hi1]; exact wire_substGate_lit_eq _ _ _ _ _
    have hi2_m : g_mid.in2 = .lit (subRef B.id rB q2) (n2 + subShift B.id (b_lo + cB) q2) := by
      dsimp [g_mid, GateNode.substGate]; rw [hi2]; exact wire_substGate_lit_eq _ _ _ _ _
    have hg_mid_A0 : g_mid.reads (.gate A.id) = 0 := by
      rw [GateNode.reads_substGate g B.id (.lit rB (b_lo + cB))
        (fun hc => by injection hc with hc'; exact hB_ne_A hc'.symm),
        hno_other_A g hg_m hg_neD]
      have hw0 : (Wire.lit rB (b_lo + cB)).reads (.gate A.id) = 0 := by simp [Wire.reads, hrB_ne_A]
      rw [hw0, Nat.mul_zero, add_zero]
    have hsub := substGate_eq_self_of_reads_zero hi1_m hi2_m hg_mid_A0 (.lit (.var xj) (bA + cA))
    exact ⟨g, hg_m, hg_neA, hg_neB, hg_neD, hsub⟩
  exact ⟨hWF_b, hused_b, fun x hs => (heval_b x).trans (heval_lo x hs), hlen_b,
    hb_xi0, hb_xk1, hb_xj2, hb_other, hb_out_xk0, hb_outD, hDb_mem, hx_Db, hinv_b⟩

/-! ### Master `case5_2_2_plan` and Complete `case5_plan` -/

theorem case5_2_2_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot1 : ¬ IsCase1 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A B Cp : GateNode n}
    (hA_mem : A ∈ S.1.gates) (hB_mem : B ∈ S.1.gates) (hCp_mem : Cp ∈ S.1.gates)
    (hB_ne_A : B.id ≠ A.id) (hCp_ne_A : Cp.id ≠ A.id) (hB_ne_Cp : B.id ≠ Cp.id)
    {xi xj : Fin n} (hne_ij : xi ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2) (hxj_deg2 : S.1.varDeg xj = 2)
    {aA bA cA : ZMod 2} (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA)
    {rB rCp : BaseRef n} {cB cCp : ZMod 2}
    (hxorB : IsXor2Gate B (.var xi) rB cB)
    (hxorCp : IsXor2Gate Cp (.var xj) rCp cCp)
    (hno_other_xi : ∀ g ∈ S.1.gates, g.id ≠ A.id → g.id ≠ B.id → g.reads (.var xi) = 0)
    (hno_other_xj : ∀ g ∈ S.1.gates, g.id ≠ A.id → g.id ≠ Cp.id → g.reads (.var xj) = 0) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  by_cases hout_or_ge2 : S.1.out.reads (.gate A.id) = 1 ∨ 2 ≤ S.1.outdeg (.gate A.id)
  · exact case5_2_2_out_or_ge2_plan S hnt hnot0 hnot1 hnot3 hA_mem hB_mem hB_ne_A
      hne_ij hxi_deg2 handA hxorB hout_or_ge2
  -- Now `S.1.out.reads (.gate A.id) = 0` and `S.1.outdeg (.gate A.id) = 1`
  have houtA0 : S.1.out.reads (.gate A.id) = 0 := by
    have hle := Wire.reads_le_one (.gate A.id) S.1.out
    omega
  have hdA1 : S.1.outdeg (.gate A.id) = 1 := by
    have hal := S.1.gate_alive_of_norm S.2.2 hA_mem
    omega
  have hRA_card : (S.1.readersOf (.gate A.id)).card = 1 :=
    (S.1.card_readersOf_eq_outdeg_of_norm S.2.1 S.2.2 (.gate A.id)).trans hdA1
  obtain ⟨did, hRA_eq⟩ := Finset.card_eq_one.mp hRA_card
  have hdid_mem : did ∈ S.1.readersOf (.gate A.id) := by
    rw [hRA_eq]; exact Finset.mem_singleton_self did
  obtain ⟨D, hD_mem, hD_id_eq, hD_rA_pos⟩ := (S.1.mem_readersOf_iff (.gate A.id)).mp hdid_mem
  subst hD_id_eq
  -- Check co-reader collisions `D = B` and `D = Cp`
  by_cases hDB : D.id = B.id
  · rw [hDB] at hRA_eq
    exact case5_2_2_feeds_coReader_plan S hnt hnot0 hnot1 hnot3 hA_mem hB_mem hCp_mem
      hB_ne_A hCp_ne_A hB_ne_Cp hne_ij hxi_deg2 hxj_deg2 handA hxorB hxorCp
      hno_other_xi hno_other_xj houtA0 hRA_eq
  by_cases hDCp : D.id = Cp.id
  · rw [hDCp] at hRA_eq
    exact case5_2_2_feeds_coReader_plan S hnt hnot0 hnot1 hnot3 hA_mem hCp_mem hB_mem
      hCp_ne_A hB_ne_A hB_ne_Cp.symm hne_ij.symm hxj_deg2 hxi_deg2 handA.symm hxorCp hxorB
      hno_other_xj hno_other_xi houtA0 hRA_eq
  -- General unique-consumer case: `D ∉ {A, B, Cp}`
  have hD_ne_A : D.id ≠ A.id := by
    intro hc
    obtain ⟨restA, hfA⟩ := B2Dag.findGateSuffix_of_mem_wf S.2.1.1 hA_mem
    obtain ⟨_, _, _, hvalA, _, hnotA_rest, _⟩ := findGateSuffix_some_props S.2.1.1 hfA
    have hD_eq : D = A := eq_of_mem_of_id_eq S.2.1.1 hD_mem hA_mem hc
    subst hD_eq
    have hr0 := GateNode.reads_gate_zero_of_valid hnotA_rest hvalA
    omega
  have hno_other_A : ∀ g ∈ S.1.gates, g.id ≠ D.id → g.reads (.gate A.id) = 0 := by
    intro g hg_m hg_neD
    by_contra hpos
    have hmem : g.id ∈ S.1.readersOf (.gate A.id) :=
      (S.1.mem_readersOf_iff (.gate A.id)).mpr ⟨g, hg_m, rfl, Nat.pos_of_ne_zero hpos⟩
    rw [hRA_eq, Finset.mem_singleton] at hmem
    exact hg_neD hmem
  have hD_rA1 : D.reads (.gate A.id) = 1 := by
    have hle : D.reads (.gate A.id) ≤ S.1.outdeg (.gate A.id) :=
      List.le_sum_of_mem (List.mem_map_of_mem hD_mem)
    omega
  have hD_xi0 : D.reads (.var xi) = 0 := hno_other_xi D hD_mem hD_ne_A hDB
  have hD_xj0 : D.reads (.var xj) = 0 := hno_other_xj D hD_mem hD_ne_A hDCp
  have hCp_xi0 : Cp.reads (.var xi) = 0 := hno_other_xi Cp hCp_mem hCp_ne_A hB_ne_Cp.symm
  have hB_xj0 : B.reads (.var xj) = 0 := hno_other_xj B hB_mem hB_ne_A hB_ne_Cp
  have hrB_ne_xi : rB ≠ .var xi := hxorB.ne_inputs.symm
  have hrB_ne_xj : rB ≠ .var xj := by
    intro hc; have hr := hxorB.reads_eq (.var xj); rw [hB_xj0, hc] at hr; simp at hr
  have hrB_ne_A : rB ≠ .gate A.id := by
    intro hc
    have hr := hxorB.reads_eq (.gate A.id)
    rw [hno_other_A B hB_mem (Ne.symm hDB), hc] at hr; simp at hr
  have hrCp_ne_xj : rCp ≠ .var xj := hxorCp.ne_inputs.symm
  have hrCp_ne_xi : rCp ≠ .var xi := by
    intro hc; have hr := hxorCp.reads_eq (.var xi); rw [hCp_xi0, hc] at hr; simp at hr
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change ¬ IsCase0 C at hnot0; change ¬ IsCase1 C at hnot1; change ¬ IsCase3 C at hnot3
  change A ∈ C.gates at hA_mem; change B ∈ C.gates at hB_mem
  change Cp ∈ C.gates at hCp_mem; change D ∈ C.gates at hD_mem
  change C.varDeg xi = 2 at hxi_deg2; change C.varDeg xj = 2 at hxj_deg2
  change C.out.reads (.gate A.id) = 0 at houtA0; change C.outdeg (.gate A.id) = 1 at hdA1
  change ∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ B.id → g.reads (.var xi) = 0 at hno_other_xi
  change ∀ g ∈ C.gates, g.id ≠ A.id → g.id ≠ Cp.id → g.reads (.var xj) = 0 at hno_other_xj
  change ∀ g ∈ C.gates, g.id ≠ D.id → g.reads (.gate A.id) = 0 at hno_other_A
  -- Build `C_a0` via `cmid_ca0_setup`
  obtain ⟨hWF_a0, hused_a0, heval_a0, hlen_a0, ha0_xi0, ha0_xj1, ha0_other, hw_a0,
    hout_a0_eq, ha0_outD, hDa0_mem, hsurv_a0⟩ :=
    cmid_ca0_setup hWF hnorm hnt hnot0 hnot3 hA_mem hB_mem hD_mem
      hB_ne_A hD_ne_A hDB hne_ij hxi_deg2 hxj_deg2 handA hxorB hrB_ne_xi hrB_ne_A
      hno_other_xi hno_other_A houtA0 hdA1 hD_rA1
  let C_mid_hi := (C.substAffine ⟨xi, ∅, aA⟩).foldGate B.id (.lit rB (aA + cB))
  let C_a0 := C_mid_hi.foldGate A.id (.const cA)
  change C_a0.WF at hWF_a0
  -- `(C_mid_hi).out.reads (.var v) = 0` and `C_a0.out.reads (.var v) = 0` for ALL `v : Fin n`
  have hmid_hi_out_var0 : ∀ v : Fin n, C_mid_hi.out.reads (.var v) = 0 := by
    intro v
    obtain ⟨_, outId, c_out, hout_eq, _⟩ := C.out_lit_gate_of_norm hWF hnorm hnt
    let C₁ := C.substAffine ⟨xi, ∅, aA⟩
    have hC1_out : C₁.out = .lit (.gate outId) c_out := by
      dsimp [C₁, B2Dag.substAffine]
      simp [hout_eq, Wire.substVar]
    change (C₁.out.substGate B.id (.lit rB (aA + cB))).reads (.var v) = 0
    rw [Wire.reads_substGate B.id (.lit rB (aA + cB)) C₁.out (by intro hc; cases hc)]
    have hc1_v0 : C₁.out.reads (.var v) = 0 := by rw [hC1_out]; rfl
    rw [hc1_v0, zero_add]
    cases hr_c : rB with
    | gate _ => rfl
    | var v₀ =>
        have hxorB_v : IsXor2Gate B (.var xi) (.var v₀) cB := hr_c ▸ hxorB
        have hexB := xorGate_isExcl_of_exclTrees hnorm hnot0 hnot3 hB_mem hxorB_v
          (by simp [exclTreeOfRef]) (by simp [exclTreeOfRef])
        have hc1_B0 : C₁.out.reads (.gate B.id) = 0 := by
          have h0 := hexB.2.1; rw [hout_eq] at h0; rw [hC1_out]; exact h0
        rw [hc1_B0, zero_mul]
  have ha0_out_var0 : ∀ v : Fin n, C_a0.out.reads (.var v) = 0 := by
    intro v
    rw [hout_a0_eq, Wire.reads_substGate A.id (.const cA) C_mid_hi.out (by intro hc; cases hc)]
    have hw0 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
    rw [hw0, Nat.mul_zero, add_zero, hmid_hi_out_var0 v]
  -- Pre-filter `5.2.2(dup)`: duplicate-wire consumer `H` of `D` in `C_mid_hi`
  by_cases hdup : ∃ H ∈ C.gates,
      H.id ≠ A.id ∧ H.id ≠ B.id ∧ H.id ≠ D.id ∧
      2 ≤ (H.substGate B.id (.lit rB (aA + cB))).reads (.gate D.id)
  · obtain ⟨H, hH_m, hH_neA, hH_neB, hH_neD, hH_ge2⟩ := hdup
    obtain ⟨qh1, nh1, qh2, nh2, hi1H, hi2H, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hH_m
    let H_mid := H.substGate B.id (.lit rB (aA + cB))
    have hHm_a0 : H_mid ∈ C_a0.gates := hsurv_a0 H hH_m hH_neA hH_neB hH_neD
    have hi1_m : H_mid.in1 = .lit (subRef B.id rB qh1) (nh1 + subShift B.id (aA + cB) qh1) := by
      dsimp [H_mid, GateNode.substGate]; rw [hi1H]; exact wire_substGate_lit_eq _ _ _ _ _
    have hi2_m : H_mid.in2 = .lit (subRef B.id rB qh2) (nh2 + subShift B.id (aA + cB) qh2) := by
      dsimp [H_mid, GateNode.substGate]; rw [hi2H]; exact wire_substGate_lit_eq _ _ _ _ _
    have hq_both : subRef B.id rB qh1 = .gate D.id ∧ subRef B.id rB qh2 = .gate D.id := by
      change 2 ≤ H_mid.reads (.gate D.id) at hH_ge2
      simp only [GateNode.reads, hi1_m, hi2_m, Wire.reads] at hH_ge2
      split_ifs at hH_ge2 with h1 h2
      · exact ⟨h1, h2⟩
      all_goals omega
    rw [hq_both.1] at hi1_m; rw [hq_both.2] at hi2_m
    obtain ⟨M_dup, hWF_dup, heval_dup, hused_dup, hlen_dup, hdeg_dup, _, _⟩ :=
      duplicateGateWire_fold_spec hWF_a0 hHm_a0 hi1_m hi2_m
    refine bitFix_hi_of_dag_plan hWF hnorm hnt hnot0 hnot1 hnot3 hxi_deg2 aA
      M_dup hWF_dup (Finset.Subset.trans hused_dup hused_a0)
      (fun x hs => (heval_dup x).trans (heval_a0 x hs)) (Or.inr ?_)
    have hlen_tot : M_dup.gates.length + 3 = C.gates.length := by
      change C_a0.gates.length + 2 = C.gates.length at hlen_a0; omega
    have hcast : ((M_dup.gates.length : ℝ) + 3) = (C.gates.length : ℝ) := by
      exact_mod_cast hlen_tot
    have hw_eq : (Finset.univ.sum fun v => B2Dag.varWeight (M_dup.varDeg v)) =
        (Finset.univ.sum fun v => B2Dag.varWeight (C_a0.varDeg v)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hdeg_dup v]
    linarith
  -- Classify `D` in `C` (`D` reads `.gate A.id` once)
  obtain ⟨qd1, nd1, qd2, nd2, hi1D, hi2D, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hD_mem
  let D_mid_hi := D.substGate B.id (.lit rB (aA + cB))
  let D_a0 := D_mid_hi.substGate A.id (.const cA)
  change D_a0 ∈ C_a0.gates at hDa0_mem
  have hi1_Dhi : D_mid_hi.in1 = .lit (subRef B.id rB qd1) (nd1 + subShift B.id (aA + cB) qd1) := by
    dsimp [D_mid_hi, GateNode.substGate]; rw [hi1D]; exact wire_substGate_lit_eq _ _ _ _ _
  have hi2_Dhi : D_mid_hi.in2 = .lit (subRef B.id rB qd2) (nd2 + subShift B.id (aA + cB) qd2) := by
    dsimp [D_mid_hi, GateNode.substGate]; rw [hi2D]; exact wire_substGate_lit_eq _ _ _ _ _
  have hsubA_B : subRef B.id rB (.gate A.id) = .gate A.id := by
    dsimp [subRef]
    have hne : (BaseRef.gate A.id : BaseRef n) ≠ .gate B.id := fun hc => by
      injection hc with hc'; exact hB_ne_A hc'.symm
    rw [ite_neg_eq hne]
  have hshA_B : subShift B.id (aA + cB) (.gate A.id : BaseRef n) = 0 := by
    dsimp [subShift]
    have hne : (BaseRef.gate A.id : BaseRef n) ≠ .gate B.id := fun hc => by
      injection hc with hc'; exact hB_ne_A hc'.symm
    rw [ite_neg_eq hne]
  -- Extract `D` as either `IsXor2Gate D (.gate A.id) u_D cD` or `IsAnd2Gate D (.gate A.id) u_D aD bD cD`
  have hD_class :
      (∃ (u_D : BaseRef n) (cD : ZMod 2), IsXor2Gate D (.gate A.id) u_D cD) ∨
      (∃ (u_D : BaseRef n) (aD bD cD : ZMod 2), IsAnd2Gate D (.gate A.id) u_D aD bD cD) := by
    rcases C.gate_xor2_or_and2_of_norm hnorm hD_mem with
      ⟨p₁, p₂, cg, hclD⟩ | ⟨p₁, p₂, ag, bg, cg, hclD⟩
    · have hx := isXor2Gate_of_classify hclD
      have hr := hx.reads_eq (.gate A.id); rw [hD_rA1] at hr
      by_cases h1 : p₁ = .gate A.id
      · subst h1; exact Or.inl ⟨p₂, cg, hx⟩
      · have h2 : p₂ = .gate A.id := by by_contra hc; simp [h1, hc] at hr
        subst h2; exact Or.inl ⟨p₁, cg, hx.symm⟩
    · have ha := isAnd2Gate_of_classify hclD
      have hr := ha.reads_eq (.gate A.id); rw [hD_rA1] at hr
      by_cases h1 : p₁ = .gate A.id
      · subst h1; exact Or.inr ⟨p₂, ag, bg, cg, ha⟩
      · have h2 : p₂ = .gate A.id := by by_contra hc; simp [h1, hc] at hr
        subst h2; exact Or.inr ⟨p₁, bg, ag, cg, ha.symm⟩
  -- Pre-filter `5.2.2(out-D)`: `1 ≤ C_a0.out.reads (.gate D.id)`
  by_cases houtD1 : 1 ≤ C_a0.out.reads (.gate D.id)
  · have hDa0_const : hasConstInput D_a0 := by
      have hrD_A : 1 ≤ D_mid_hi.reads (.gate A.id) := by
        rw [GateNode.reads_substGate D B.id (.lit rB (aA + cB))
          (fun hc => by injection hc with hc'; exact hB_ne_A hc'.symm), hD_rA1]
        omega
      simp only [GateNode.reads, hi1_Dhi, hi2_Dhi, Wire.reads] at hrD_A
      by_cases h1 : subRef B.id rB qd1 = .gate A.id
      · exact Or.inl ⟨cA + (nd1 + subShift B.id (aA + cB) qd1), by
          simp [D_a0, GateNode.substGate, hi1_Dhi, h1, Wire.substGate, Wire.addConst]⟩
      · have h2 : subRef B.id rB qd2 = .gate A.id := by by_contra hc; simp [h1, hc] at hrD_A
        exact Or.inr ⟨cA + (nd2 + subShift B.id (aA + cB) qd2), by
          simp [D_a0, GateNode.substGate, hi2_Dhi, h2, Wire.substGate, Wire.addConst]⟩
    obtain ⟨hWF_Ca, heval_Ca, hused_Ca, hlen_Ca, _, _⟩ :=
      foldGate_collapseConstWire_spec hWF_a0 hDa0_mem hDa0_const
    let wD := collapseConstWire D_a0
    let C_a := C_a0.foldGate D.id wD
    have hout_a0_lit : ∃ neg_out : ZMod 2, C_a0.out = .lit (.gate D.id) neg_out := by
      cases ho : C_a0.out with
      | const _ => rw [ho] at houtD1; simp [Wire.reads] at houtD1
      | lit src neg_out =>
          rw [ho] at houtD1; dsimp [Wire.reads] at houtD1
          by_cases hs : src = .gate D.id
          · subst hs; exact ⟨neg_out, rfl⟩
          · simp [hs] at houtD1
    obtain ⟨neg_out, hCa0_out_eq⟩ := hout_a0_lit
    have hCa_out : C_a.out = wD.addConst neg_out := by
      change C_a0.out.substGate D.id wD = _; rw [hCa0_out_eq]; simp [Wire.substGate]
    refine bitFix_hi_of_dag_plan hWF hnorm hnt hnot0 hnot1 hnot3 hxi_deg2 aA
      C_a hWF_Ca (Finset.Subset.trans hused_Ca hused_a0)
      (fun x hs => (heval_Ca x).trans (heval_a0 x hs)) ?_
    cases hw : wD with
    | const c =>
        left; intro gid; rw [hCa_out, hw]; rfl
    | lit src neg =>
        cases src with
        | var v =>
            left; intro gid; rw [hCa_out, hw]; rfl
        | gate gid₀ =>
            right
            obtain ⟨_, hfD⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_a0.1 hDa0_mem
            have hw_nn : 0 ≤ (Finset.univ.sum fun v => B2Dag.varWeight (C_a0.varDeg v)) -
                (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_nonneg fun v _ => ?_
              have ho := C_a0.foldGate_outdeg hWF_a0 wD hfD (r := .var v) (by intro hc; cases hc)
              have hw0 : wD.reads (.var v) = 0 := by rw [hw]; rfl
              rw [hw0, Nat.mul_zero, add_zero] at ho
              change C_a.varDeg v + D_a0.reads (.var v) = C_a0.varDeg v at ho
              linarith [B2Dag.varWeight_mono (by omega : C_a.varDeg v ≤ C_a0.varDeg v)]
            change C_a.gates.length + 1 = C_a0.gates.length at hlen_Ca
            change C_a0.gates.length + 2 = C.gates.length at hlen_a0
            have hcast : ((C_a.gates.length : ℝ) + 3) = (C.gates.length : ℝ) := by
              exact_mod_cast (by omega : C_a.gates.length + 3 = C.gates.length)
            linarith
  have houtD0 : C_a0.out.reads (.gate D.id) = 0 := by omega
  rcases hD_class with ⟨u_D, cD, hxorD⟩ | ⟨u_D, aD, bD, cD, handD⟩
  · -- Case 6B: `D` is `IsXor2Gate D (.gate A.id) u_D cD`
    let u_D' := subRef B.id rB u_D
    have huD'_ne_A : u_D' ≠ .gate A.id := by
      dsimp [u_D', subRef]; split_ifs
      · exact hrB_ne_A
      · exact hxorD.ne_inputs.symm
    have hu_D_ne_xi : u_D ≠ .var xi := by
      intro hc; have hr := hxorD.reads_eq (.var xi); rw [hD_xi0, hc] at hr; simp at hr
    have hu_D_ne_xj : u_D ≠ .var xj := by
      intro hc; have hr := hxorD.reads_eq (.var xj); rw [hD_xj0, hc] at hr; simp at hr
    have huD'_ne_xi : u_D' ≠ .var xi := by
      dsimp [u_D', subRef]; split_ifs
      · exact hrB_ne_xi
      · exact hu_D_ne_xi
    have huD'_ne_xj : u_D' ≠ .var xj := by
      dsimp [u_D', subRef]; split_ifs
      · exact hrB_ne_xj
      · exact hu_D_ne_xj
    have hx_Dhi := isXor2Gate_substGate_lit hi1D hi2D hxorD B.id rB (aA + cB)
      (by rw [hsubA_B]; exact huD'_ne_A.symm)
    rw [hsubA_B, hshA_B, add_zero] at hx_Dhi
    let cD_hi := cD + subShift B.id (aA + cB) u_D
    change IsXor2Gate D_mid_hi (.gate A.id) u_D' cD_hi at hx_Dhi
    have h1_litD : subRef B.id rB qd1 = u_D' → D_a0.in1 = .lit u_D' (nd1 + subShift B.id (aA + cB) qd1) := by
      intro hq1; dsimp [D_a0, GateNode.substGate]; rw [hi1_Dhi, hq1]
      cases hu_c : u_D' with
      | var _ => rfl
      | gate gid =>
          have hne : gid ≠ A.id := fun hc => huD'_ne_A (hu_c.trans (congrArg BaseRef.gate hc))
          simp [Wire.substGate, hne]
    have h2_litD : subRef B.id rB qd2 = u_D' → D_a0.in2 = .lit u_D' (nd2 + subShift B.id (aA + cB) qd2) := by
      intro hq2; dsimp [D_a0, GateNode.substGate]; rw [hi2_Dhi, hq2]
      cases hu_c : u_D' with
      | var _ => rfl
      | gate gid =>
          have hne : gid ≠ A.id := fun hc => huD'_ne_A (hu_c.trans (congrArg BaseRef.gate hc))
          simp [Wire.substGate, hne]
    have hcwD := collapseConstWire_of_isXor2 (u := cA) hx_Dhi hi1_Dhi hi2_Dhi
      (g' := D_a0) rfl
      (fun hq => by simp [D_a0, GateNode.substGate, hi1_Dhi, hq, Wire.substGate, Wire.addConst])
      (fun hq => by simp [D_a0, GateNode.substGate, hi2_Dhi, hq, Wire.substGate, Wire.addConst])
      h1_litD h2_litD
    have hDa0_ru : D_a0.reads u_D' = 1 := by
      rw [GateNode.reads_substGate D_mid_hi A.id (.const cA) huD'_ne_A]
      have h1 : D_mid_hi.reads u_D' = 1 := by rw [hx_Dhi.reads_eq u_D']; simp [huD'_ne_A.symm]
      have hw0 : (Wire.const cA : Wire n).reads u_D' = 0 := rfl
      rw [h1, hw0, Nat.mul_zero, add_zero]
    by_cases hlossy : ∃ xk : Fin n, u_D' = .var xk ∧ C_a0.varDeg xk = 1 ∧ 2 ≤ C_a0.outdeg (.gate D.id)
    · -- `Subcases 5.2.2(d-ii)` (`m' = 2`) and `5.2.2(d-iii)` (`m' ≥ 3`)
      obtain ⟨xk, huD'_xk, ha0_xk1, hm_ge2⟩ := hlossy
      have hik : xi ≠ xk := fun hc => huD'_ne_xi (huD'_xk.trans (congrArg BaseRef.var hc.symm))
      have hkj : xk ≠ xj := fun hc => huD'_ne_xj (huD'_xk.trans (congrArg BaseRef.var hc))
      have hxk_deg1 : C.varDeg xk = 1 := (ha0_other xk hik.symm hkj).symm.trans ha0_xk1
      -- Build `C_a := C_a0.foldGate D.id (collapseConstWire D_a0)`
      obtain ⟨hWF_Ca, heval_Ca, hused_Ca0, hlen_Ca0, _, _⟩ :=
        foldGate_collapseConstWire_spec hWF_a0 hDa0_mem hcwD.1
      let C_a := C_a0.foldGate D.id (collapseConstWire D_a0)
      change C_a.WF at hWF_Ca
      have hused_Ca : C_a.usedVars ⊆ C.usedVars \ {xi} :=
        Finset.Subset.trans hused_Ca0 hused_a0
      have hlen_Ca : C_a.gates.length + 3 = C.gates.length := by
        change C_a.gates.length + 1 = C_a0.gates.length at hlen_Ca0
        change C_a0.gates.length + 2 = C.gates.length at hlen_a0
        omega
      have hcwD_xk : collapseConstWire D_a0 = .lit (.var xk) (cA + cD_hi) := by
        rw [hcwD.2, huD'_xk]
      obtain ⟨_, hfD_a0⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_a0.1 hDa0_mem
      have hDa0_reads_var : ∀ v : Fin n, D_a0.reads (.var v) = if v = xk then 1 else 0 := by
        intro v
        rw [GateNode.reads_substGate D_mid_hi A.id (.const cA) (by intro hc; cases hc)]
        have hw0 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
        rw [hw0, Nat.mul_zero, add_zero, hx_Dhi.reads_eq (.var v), huD'_xk]
        simp [eq_comm]
      have ha_xk_eq : C_a.varDeg xk = C_a0.outdeg (.gate D.id) := by
        have ho := C_a0.foldGate_outdeg hWF_a0 (collapseConstWire D_a0) hfD_a0
          (r := .var xk) (by intro hc; cases hc)
        change C_a.varDeg xk + D_a0.reads (.var xk) =
          C_a0.varDeg xk + C_a0.outdeg (.gate D.id) * (collapseConstWire D_a0).reads (.var xk) at ho
        have hw1 : (collapseConstWire D_a0).reads (.var xk) = 1 := by
          rw [hcwD_xk]; simp [Wire.reads]
        rw [hDa0_reads_var xk, ite_pos_eq rfl, ha0_xk1, hw1, Nat.mul_one] at ho
        change C_a.varDeg xk + 1 = 1 + C_a0.outdeg (.gate D.id) at ho; omega
      have ha_not_xk : ∀ v : Fin n, v ≠ xk → C_a.varDeg v = C_a0.varDeg v := by
        intro v hvk
        have ho := C_a0.foldGate_outdeg hWF_a0 (collapseConstWire D_a0) hfD_a0
          (r := .var v) (by intro hc; cases hc)
        have hne_kv : (BaseRef.var xk : BaseRef n) ≠ .var v := fun hc => by
          injection hc with hc'; exact hvk hc'.symm
        have hw0 : (collapseConstWire D_a0).reads (.var v) = 0 := by
          rw [hcwD_xk]; simp [Wire.reads, hne_kv]
        rw [hDa0_reads_var v, ite_neg_eq hvk, hw0, Nat.mul_zero, add_zero, add_zero] at ho
        exact ho
      have ha_xi0 : C_a.varDeg xi = 0 := (ha_not_xk xi hik).trans ha0_xi0
      have ha_xj1 : C_a.varDeg xj = 1 := (ha_not_xk xj hkj.symm).trans ha0_xj1
      have ha_other : ∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → C_a.varDeg v = C.varDeg v :=
        fun v hvi hvk hvj => (ha_not_xk v hvk).trans (ha0_other v hvi hvj)
      have ha_out_var0 : ∀ v : Fin n, C_a.out.reads (.var v) = 0 := by
        intro v
        change (C_a0.out.substGate D.id (collapseConstWire D_a0)).reads (.var v) = 0
        rw [Wire.reads_substGate D.id (collapseConstWire D_a0) C_a0.out (by intro hc; cases hc),
          ha0_out_var0 v, houtD0, zero_mul, add_zero]
      have hdrop_Ca : (9 : ℝ) ≤ ((C.gates.length : ℝ) - (C_a.gates.length : ℝ)) +
          ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v))) := by
        have hw_a0_a :
            (Finset.univ.sum fun v => B2Dag.varWeight (C_a0.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v)) = -(1 : ℝ) / 5 := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xk)]
          have hrest0 : ((Finset.univ.erase xk).sum fun v =>
              B2Dag.varWeight (C_a0.varDeg v) - B2Dag.varWeight (C_a.varDeg v)) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            rw [ha_not_xk v (Finset.mem_erase.mp hv).1, sub_self]
          have hxk_ge2 : 2 ≤ C_a.varDeg xk := by omega
          have hw_xk6 : B2Dag.varWeight (C_a.varDeg xk) = 6 := by
            have heq := B2Dag.varWeight_two_le_same hxk_ge2 (le_refl 2)
            simpa [B2Dag.varWeight] using heq
          rw [hrest0, add_zero, ha0_xk1, hw_xk6]
          simp [B2Dag.varWeight]; norm_num
        have hcast : ((C_a.gates.length : ℝ) + 3) = (C.gates.length : ℝ) := by
          exact_mod_cast hlen_Ca
        linarith
      -- Build `C_b` via `cmid_cb_setup`
      obtain ⟨hWF_b, hused_b, heval_b, hlen_b, hb_xi0, hb_xk1, hb_xj2, hb_other,
        hb_out_xk0, hb_outD, hDb_mem, hx_Db, hinv_b⟩ :=
        cmid_cb_setup hWF hnorm hnt hnot0 hnot3 hA_mem hB_mem hD_mem
          hB_ne_A hD_ne_A hDB hik hne_ij hkj hxi_deg2 hxj_deg2 hxk_deg1
          handA hxorB hrB_ne_xi hrB_ne_A hno_other_xi hno_other_A
          houtA0 hdA1 hD_rA1 hxorD huD'_xk (hmid_hi_out_var0 xk)
      let C_mid_lo := (C.substAffine ⟨xi, ∅, aA + 1⟩).foldGate B.id (.lit rB ((aA + 1) + cB))
      let C_b := C_mid_lo.foldGate A.id (.lit (.var xj) (bA + cA))
      let D_b := (D.substGate B.id (.lit rB ((aA + 1) + cB))).substGate A.id (.lit (.var xj) (bA + cA))
      change C_b.WF at hWF_b
      change D_b ∈ C_b.gates at hDb_mem
      have hDb_id : D_b.id = D.id := rfl
      -- Every gate `g' ∈ C_b.gates` has `g'.reads (.gate D.id) ≤ 1` and literal inputs!
      have hreads_le1_b : ∀ g' ∈ C_b.gates, g'.reads (.gate D.id) ≤ 1 := by
        intro g' hg'_m
        by_cases hgd : g'.id = D.id
        · have hgeq : g' = D_b := eq_of_mem_of_id_eq hWF_b.1 hg'_m hDb_mem hgd
          rw [hgeq, hx_Db.reads_eq (.gate D.id)]; simp
        · obtain ⟨g, hg_m, hg_neA, hg_neB, hg_neD, rfl⟩ := hinv_b g' hg'_m hgd
          have hr_same :
              (g.substGate B.id (.lit rB ((aA + 1) + cB))).reads (.gate D.id) =
                (g.substGate B.id (.lit rB (aA + cB))).reads (.gate D.id) := by
            rw [GateNode.reads_substGate g B.id (.lit rB ((aA + 1) + cB))
                (fun hc => by injection hc with hc'; exact hDB hc'),
              GateNode.reads_substGate g B.id (.lit rB (aA + cB))
                (fun hc => by injection hc with hc'; exact hDB hc')]
            rfl
          rw [hr_same]
          by_contra hgt
          exact hdup ⟨g, hg_m, hg_neA, hg_neB, hg_neD, by omega⟩
      have hlit_Cb : ∀ g' ∈ C_b.gates, g'.id ∈ C_b.readersOf (.gate D_b.id) →
          ∃ (q₁ : BaseRef n) (n₁ : ZMod 2) (q₂ : BaseRef n) (n₂ : ZMod 2),
            g'.in1 = .lit q₁ n₁ ∧ g'.in2 = .lit q₂ n₂ := by
        intro g' hg'_m hgid_in
        have hg'_neD : g'.id ≠ D.id := by
          intro hc
          obtain ⟨g0, hg0_m, hg0_id, hgr0⟩ := (C_b.mem_readersOf_iff (.gate D_b.id)).mp hgid_in
          have hgeq : g0 = D_b := eq_of_mem_of_id_eq hWF_b.1 hg0_m hDb_mem (hg0_id.trans hc)
          rw [hgeq, hDb_id, hx_Db.reads_eq (.gate D.id)] at hgr0
          simp at hgr0
        obtain ⟨g, hg_m, _, _, _, rfl⟩ := hinv_b g' hg'_m hg'_neD
        obtain ⟨q1, n1, q2, n2, hi1, hi2, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hg_m
        refine ⟨subRef B.id rB q1, n1 + subShift B.id ((aA + 1) + cB) q1,
          subRef B.id rB q2, n2 + subShift B.id ((aA + 1) + cB) q2, ?_, ?_⟩
        · dsimp [GateNode.substGate]; rw [hi1]; exact wire_substGate_lit_eq _ _ _ _ _
        · dsimp [GateNode.substGate]; rw [hi2]; exact wire_substGate_lit_eq _ _ _ _ _
      have hcard_KD : (C_b.readersOf (.gate D_b.id)).card = C_a0.outdeg (.gate D.id) := by
        rw [hDb_id, card_readersOf_eq_outdeg_of_le_one hWF_b (.gate D.id) hreads_le1_b,
          hb_outD, ha0_outD]
      by_cases hm_ge3 : 3 ≤ (C_b.readersOf (.gate D_b.id)).card
      · exact case5_2_2_d_mge3_plan ⟨C, hWF, hnorm⟩ hnt hik hne_ij hkj
          hxi_deg2 hxj_deg2 hxk_deg1 aA C_a C_b
          hWF_Ca hused_Ca (fun x hs => (heval_Ca x).trans (heval_a0 x hs)) hdrop_Ca
          hWF_b hused_b heval_b hlen_b hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0
          hDb_mem hx_Db hm_ge3 hlit_Cb
      · -- `m' = 2`!
        have hm2 : (C_b.readersOf (.gate D_b.id)).card = 2 := by omega
        have ha_xk2 : C_a.varDeg xk = 2 := by omega
        obtain ⟨id₁, id₂, hid_ne, hKD_pair⟩ := Finset.card_eq_two.mp hm2
        have hid1_in : id₁ ∈ C_b.readersOf (.gate D_b.id) := by
          rw [hKD_pair]; exact Finset.mem_insert_self _ _
        have hid2_in : id₂ ∈ C_b.readersOf (.gate D_b.id) := by
          rw [hKD_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        obtain ⟨H₁_b, hH₁_b_m, hH₁_b_id, hH₁_rD⟩ :=
          (C_b.mem_readersOf_iff (.gate D_b.id)).mp hid1_in
        obtain ⟨H₂_b, hH₂_b_m, hH₂_b_id, hH₂_rD⟩ :=
          (C_b.mem_readersOf_iff (.gate D_b.id)).mp hid2_in
        have hne12 : H₁_b.id ≠ H₂_b.id := by rw [hH₁_b_id, hH₂_b_id]; exact hid_ne
        have hH₁_ne_D : H₁_b.id ≠ D_b.id := by
          intro hc
          have hgeq := eq_of_mem_of_id_eq hWF_b.1 hH₁_b_m hDb_mem hc
          rw [hgeq, hDb_id, hx_Db.reads_eq (.gate D.id)] at hH₁_rD; simp at hH₁_rD
        have hH₂_ne_D : H₂_b.id ≠ D_b.id := by
          intro hc
          have hgeq := eq_of_mem_of_id_eq hWF_b.1 hH₂_b_m hDb_mem hc
          rw [hgeq, hDb_id, hx_Db.reads_eq (.gate D.id)] at hH₂_rD; simp at hH₂_rD
        obtain ⟨q11, n11, q12, n12, hi1_1, hi2_1⟩ :=
          hlit_Cb H₁_b hH₁_b_m (hH₁_b_id ▸ hid1_in)
        obtain ⟨q21, n21, q22, n22, hi1_2, hi2_2⟩ :=
          hlit_Cb H₂_b hH₂_b_m (hH₂_b_id ▸ hid2_in)
        -- Classify each consumer `H_r_b` simultaneously across `C_b` and `C_a`
        have hclassify_for : ∀ H_b ∈ C_b.gates, H_b.id ≠ D_b.id →
            1 ≤ H_b.reads (.gate D_b.id) →
            ∃ u : BaseRef n,
              (∃ c_b : ZMod 2, IsXor2Gate H_b (.gate D_b.id) u c_b ∧
                (∀ z : Fin n, u = .var z → z ≠ xk →
                  ∃ H_a ∈ C_a.gates, H_a.id = H_b.id ∧
                    ∃ c_a : ZMod 2, IsXor2Gate H_a (.var xk) (.var z) c_a)) ∨
              (∃ a_g b_g c_g : ZMod 2, IsAnd2Gate H_b (.gate D_b.id) u a_g b_g c_g) := by
          intro H_b hHb_m hHb_neD hHb_rD
          have hHb_rD1 : H_b.reads (.gate D.id) = 1 := by
            have hle := hreads_le1_b H_b hHb_m
            rw [hDb_id] at hHb_rD; omega
          obtain ⟨H, hH_m, hH_neA, hH_neB, hH_neD, rfl⟩ :=
            hinv_b H_b hHb_m (hDb_id ▸ hHb_neD)
          obtain ⟨u, _, hcl_u⟩ := classify_indep_consumer hnorm hH_m B.id D.id rB
            ((aA + 1) + cB) (aA + cB) hHb_rD1
          refine ⟨u, ?_⟩
          rcases hcl_u with ⟨c_lo, c_hi, hxor_lo, hxor_hi⟩ | ⟨a_g, b_g, c_g, hand_lo⟩
          · left
            refine ⟨c_lo, by rwa [hDb_id], ?_⟩
            intro z huz hzk
            let H_hi := H.substGate B.id (.lit rB (aA + cB))
            have hHhi_m : H_hi ∈ C_a0.gates := hsurv_a0 H hH_m hH_neA hH_neB hH_neD
            obtain ⟨qh1, nh1, qh2, nh2, hi1H, hi2H, _, _⟩ :=
              C.gate_lit_inputs_of_norm hnorm hH_m
            have hi1_hi : H_hi.in1 =
                .lit (subRef B.id rB qh1) (nh1 + subShift B.id (aA + cB) qh1) := by
              dsimp [H_hi, GateNode.substGate]; rw [hi1H]; exact wire_substGate_lit_eq _ _ _ _ _
            have hi2_hi : H_hi.in2 =
                .lit (subRef B.id rB qh2) (nh2 + subShift B.id (aA + cB) qh2) := by
              dsimp [H_hi, GateNode.substGate]; rw [hi2H]; exact wire_substGate_lit_eq _ _ _ _ _
            let H_a := H_hi.substGate D.id (collapseConstWire D_a0)
            have hHa_m : H_a ∈ C_a.gates :=
              mem_foldGateList_of_ne (collapseConstWire D_a0) hWF_a0.1 hHhi_m hH_neD
            rw [huz] at hxor_hi
            have hHa_eq : H_a = H_hi.substGate D.id (.lit (.var xk) (cA + cD_hi)) := by
              dsimp [H_a]; rw [hcwD_xk]
            have hsub_DD : subRef D.id (.var xk) (.gate D.id) = .var xk := by simp [subRef]
            have hsub_Dz : subRef D.id (.var xk) (.var z) = .var z := rfl
            have hsh_DD : subShift D.id (cA + cD_hi) (.gate D.id : BaseRef n) = cA + cD_hi := by
              simp [subShift]
            have hsh_Dz : subShift D.id (cA + cD_hi) (.var z) = 0 := rfl
            have hne_kz_ref : (BaseRef.var xk : BaseRef n) ≠ .var z := fun hc => by
              injection hc with hc'; exact hzk hc'.symm
            have hx_Ha := isXor2Gate_substGate_lit hi1_hi hi2_hi hxor_hi
              D.id (.var xk) (cA + cD_hi) (by rw [hsub_DD, hsub_Dz]; exact hne_kz_ref)
            rw [hsub_DD, hsub_Dz, hsh_DD, hsh_Dz, add_zero, ← hHa_eq] at hx_Ha
            exact ⟨H_a, hHa_m, rfl, c_hi + (cA + cD_hi), hx_Ha⟩
          · right
            exact ⟨a_g, b_g, c_g, by rwa [hDb_id]⟩
        obtain ⟨u₁, hcl₁⟩ := hclassify_for H₁_b hH₁_b_m hH₁_ne_D hH₁_rD
        obtain ⟨u₂, hcl₂⟩ := hclassify_for H₂_b hH₂_b_m hH₂_ne_D hH₂_rD
        exact case5_2_2_d_m2_plan ⟨C, hWF, hnorm⟩ hnt hik hne_ij hkj
          hxi_deg2 hxj_deg2 hxk_deg1 aA C_a C_b
          hWF_Ca hused_Ca (fun x hs => (heval_Ca x).trans (heval_a0 x hs))
          hlen_Ca ha_xi0 ha_xj1 ha_xk2 ha_other ha_out_var0
          hWF_b hused_b heval_b hlen_b hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0
          hDb_mem hx_Db hH₁_b_m hH₂_b_m hne12 hH₁_ne_D hH₂_ne_D hH₁_rD hH₂_rD
          hi1_1 hi2_1 hi1_2 hi2_2 hcl₁ hcl₂
    · -- `5.2.2(b)` / `5.2.2(d-i)` (`m' ≤ 1` or `u_D'` not a `1`-variable)
      obtain ⟨hWF_Ca, heval_Ca, hused_Ca, hlen_Ca, hw_Ca, _⟩ :=
        nonLossyConsumer_fold_spec hWF_a0 hDa0_mem hcwD.1
          (Or.inr ⟨cA + cD_hi, hcwD.2, by omega⟩) hlossy
      let C_a := C_a0.foldGate D_a0.id (collapseConstWire D_a0)
      refine bitFix_hi_of_dag_plan hWF hnorm hnt hnot0 hnot1 hnot3 hxi_deg2 aA
        C_a hWF_Ca (Finset.Subset.trans hused_Ca hused_a0)
        (fun x hs => (heval_Ca x).trans (heval_a0 x hs)) (Or.inr ?_)
      change C_a.gates.length + 1 = C_a0.gates.length at hlen_Ca
      change C_a0.gates.length + 2 = C.gates.length at hlen_a0
      have hcast : ((C_a.gates.length : ℝ) + 3) = (C.gates.length : ℝ) := by
        exact_mod_cast (by omega : C_a.gates.length + 3 = C.gates.length)
      linarith
  · -- Case 6A: `D` is `IsAnd2Gate D (.gate A.id) u_D aD bD cD`
    let u_D' := subRef B.id rB u_D
    have huD'_ne_A : u_D' ≠ .gate A.id := by
      dsimp [u_D', subRef]; split_ifs
      · exact hrB_ne_A
      · exact handD.ne_inputs.symm
    have hu_D_ne_xi : u_D ≠ .var xi := by
      intro hc; have hr := handD.reads_eq (.var xi); rw [hD_xi0, hc] at hr; simp at hr
    have hu_D_ne_xj : u_D ≠ .var xj := by
      intro hc; have hr := handD.reads_eq (.var xj); rw [hD_xj0, hc] at hr; simp at hr
    have huD'_ne_xi : u_D' ≠ .var xi := by
      dsimp [u_D', subRef]; split_ifs
      · exact hrB_ne_xi
      · exact hu_D_ne_xi
    have huD'_ne_xj : u_D' ≠ .var xj := by
      dsimp [u_D', subRef]; split_ifs
      · exact hrB_ne_xj
      · exact hu_D_ne_xj
    by_cases hex_xk : ∃ xk : Fin n, u_D' = .var xk ∧ C.varDeg xk = 1
    · obtain ⟨xk, huD'_xk, hxk_deg1⟩ := hex_xk
      have hxk_ne_xi : xk ≠ xi := fun hc => huD'_ne_xi (huD'_xk.trans (congrArg BaseRef.var hc))
      have hxk_ne_xj : xk ≠ xj := fun hc => huD'_ne_xj (huD'_xk.trans (congrArg BaseRef.var hc))
      exact case5_2_2_c_plan ⟨C, hWF, hnorm⟩ hnt hnot0 hnot3
        hA_mem hB_mem hCp_mem hD_mem hB_ne_A hCp_ne_A hB_ne_Cp hD_ne_A hDB hDCp
        hne_ij hxk_ne_xi hxk_ne_xj hxi_deg2 hxj_deg2 hxk_deg1
        handA hxorB hxorCp hrB_ne_xi hrB_ne_xj hrCp_ne_xj hrCp_ne_xi
        hCp_xi0 hD_xi0 handD huD'_xk
    · have ha_Dhi := isAnd2Gate_substGate_lit hi1D hi2D handD B.id rB (aA + cB)
        (by rw [hsubA_B]; exact huD'_ne_A.symm)
      rw [hsubA_B, hshA_B, add_zero] at ha_Dhi
      let bD_hi := bD + subShift B.id (aA + cB) u_D
      change IsAnd2Gate D_mid_hi (.gate A.id) u_D' aD bD_hi cD at ha_Dhi
      have h1_litD : subRef B.id rB qd1 = u_D' →
          D_a0.in1 = .lit u_D' (nd1 + subShift B.id (aA + cB) qd1) := by
        intro hq1; dsimp [D_a0, GateNode.substGate]; rw [hi1_Dhi, hq1]
        cases hu_c : u_D' with
        | var _ => rfl
        | gate gid =>
            have hne : gid ≠ A.id := fun hc => huD'_ne_A (hu_c.trans (congrArg BaseRef.gate hc))
            simp [Wire.substGate, hne]
      have h2_litD : subRef B.id rB qd2 = u_D' →
          D_a0.in2 = .lit u_D' (nd2 + subShift B.id (aA + cB) qd2) := by
        intro hq2; dsimp [D_a0, GateNode.substGate]; rw [hi2_Dhi, hq2]
        cases hu_c : u_D' with
        | var _ => rfl
        | gate gid =>
            have hne : gid ≠ A.id := fun hc => huD'_ne_A (hu_c.trans (congrArg BaseRef.gate hc))
            simp [Wire.substGate, hne]
      have hcwD := collapseConstWire_of_isAnd2 (u := cA) ha_Dhi hi1_Dhi hi2_Dhi
        (g' := D_a0) rfl
        (fun hq => by simp [D_a0, GateNode.substGate, hi1_Dhi, hq, Wire.substGate, Wire.addConst])
        (fun hq => by simp [D_a0, GateNode.substGate, hi2_Dhi, hq, Wire.substGate, Wire.addConst])
      have hDa0_ru : D_a0.reads u_D' = 1 := by
        rw [GateNode.reads_substGate D_mid_hi A.id (.const cA) huD'_ne_A]
        have h1 : D_mid_hi.reads u_D' = 1 := by rw [ha_Dhi.reads_eq u_D']; simp [huD'_ne_A.symm]
        have hw0 : (Wire.const cA : Wire n).reads u_D' = 0 := rfl
        rw [h1, hw0, Nat.mul_zero, add_zero]
      have hw_caseD :
          (∃ cst : ZMod 2, collapseConstWire D_a0 = .const cst) ∨
          (∃ neg : ZMod 2, collapseConstWire D_a0 = .lit u_D' neg ∧ 1 ≤ D_a0.reads u_D') := by
        by_cases hc : cA = aD
        · exact Or.inl ⟨cD, hcwD.2.1 hc⟩
        · exact Or.inr ⟨bD_hi + cD, hcwD.2.2 hc h1_litD h2_litD, by omega⟩
      have hnot_lossyD :
          ¬ ∃ z : Fin n, u_D' = .var z ∧ C_a0.varDeg z = 1 ∧ 2 ≤ C_a0.outdeg (.gate D_a0.id) := by
        rintro ⟨z, huz, hz_a0, _⟩
        have hzi : z ≠ xi := fun hc => huD'_ne_xi (huz.trans (congrArg BaseRef.var hc))
        have hzj : z ≠ xj := fun hc => huD'_ne_xj (huz.trans (congrArg BaseRef.var hc))
        exact hex_xk ⟨z, huz, (ha0_other z hzi hzj).symm.trans hz_a0⟩
      obtain ⟨hWF_Ca, heval_Ca, hused_Ca, hlen_Ca, hw_Ca, _⟩ :=
        nonLossyConsumer_fold_spec hWF_a0 hDa0_mem hcwD.1 hw_caseD hnot_lossyD
      let C_a := C_a0.foldGate D_a0.id (collapseConstWire D_a0)
      refine bitFix_hi_of_dag_plan hWF hnorm hnt hnot0 hnot1 hnot3 hxi_deg2 aA
        C_a hWF_Ca (Finset.Subset.trans hused_Ca hused_a0)
        (fun x hs => (heval_Ca x).trans (heval_a0 x hs)) (Or.inr ?_)
      change C_a.gates.length + 1 = C_a0.gates.length at hlen_Ca
      change C_a0.gates.length + 2 = C.gates.length at hlen_a0
      have hcast : ((C_a.gates.length : ℝ) + 3) = (C.gates.length : ℝ) := by
        exact_mod_cast (by omega : C_a.gates.length + 3 = C.gates.length)
      linarith

/-- Complete `Case 5` dispatcher (`|I| = |J| = 1`, top `AND`-gate `A` on two primary variables
`x_i, x_j` when `¬ IsCase0`, `¬ IsCase1`, `¬ IsCase2`, `¬ IsCase3`). -/
theorem case5_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot1 : ¬ IsCase1 S.1)
    (hnot2 : ¬ IsCase2 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A : GateNode n} (hA_mem : A ∈ S.1.gates)
    {xi xj : Fin n} {aA bA cA : ZMod 2}
    (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  have hne_ij : xi ≠ xj := fun hc => handA.ne_inputs (congrArg BaseRef.var hc)
  have hA_rxi : A.reads (.var xi) = 1 := by
    rw [handA.reads_eq (.var xi)]; simp [handA.ne_inputs.symm]
  have hA_rxj : A.reads (.var xj) = 1 := by
    rw [handA.reads_eq (.var xj)]; simp [handA.ne_inputs]
  have hxi_deg2 : S.1.varDeg xi = 2 := by
    have hge1 : 1 ≤ S.1.varDeg xi := by
      have hle : A.reads (.var xi) ≤ S.1.varDeg xi :=
        List.le_sum_of_mem (List.mem_map_of_mem hA_mem)
      omega
    have hle2 : S.1.varDeg xi ≤ 2 := by
      by_contra hgt; exact hnot2 ⟨xi, by omega⟩
    have hne1 : S.1.varDeg xi ≠ 1 := fun h1 =>
      hnot1 ⟨A, hA_mem, .var xj, xi, bA, aA, cA, handA.symm, h1, by simp [exclTreeOfRef]⟩
    omega
  have hxj_deg2 : S.1.varDeg xj = 2 := by
    have hge1 : 1 ≤ S.1.varDeg xj := by
      have hle : A.reads (.var xj) ≤ S.1.varDeg xj :=
        List.le_sum_of_mem (List.mem_map_of_mem hA_mem)
      omega
    have hle2 : S.1.varDeg xj ≤ 2 := by
      by_contra hgt; exact hnot2 ⟨xj, by omega⟩
    have hne1 : S.1.varDeg xj ≠ 1 := fun h1 =>
      hnot1 ⟨A, hA_mem, .var xi, xj, aA, bA, cA, handA, h1, by simp [exclTreeOfRef]⟩
    omega
  obtain ⟨B, hB_mem, hB_ne_A, hB_rxi, _, hno_other_xi⟩ :=
    extractSecondReader S.2.1 S.2.2 hxi_deg2 hA_mem hA_rxi
  obtain ⟨Cp, hCp_mem, hCp_ne_A, hCp_rxj, _, hno_other_xj⟩ :=
    extractSecondReader S.2.1 S.2.2 hxj_deg2 hA_mem hA_rxj
  by_cases hBCp : B.id = Cp.id
  · have hBeq : B = Cp := eq_of_mem_of_id_eq S.2.1.1 hB_mem hCp_mem hBCp
    rw [← hBeq] at hCp_rxj
    exact case5_1_plan S hnt hnot0 hnot1 hnot3 hA_mem hB_mem hB_ne_A
      hne_ij hxi_deg2 hxj_deg2 handA hB_rxi hCp_rxj
  · rcases classify_reader_of_var S.2.2 hB_mem (by omega : 1 ≤ B.reads (.var xi)) with
      ⟨rB, cB, hxorB⟩ | ⟨rB, aB, bB, cB, handB⟩
    · rcases classify_reader_of_var S.2.2 hCp_mem (by omega : 1 ≤ Cp.reads (.var xj)) with
        ⟨rCp, cCp, hxorCp⟩ | ⟨rCp, aCp, bCp, cCp, handCp⟩
      · exact case5_2_2_plan S hnt hnot0 hnot1 hnot3 hA_mem hB_mem hCp_mem
          hB_ne_A hCp_ne_A hBCp hne_ij hxi_deg2 hxj_deg2 handA hxorB hxorCp
          hno_other_xi hno_other_xj
      · exact case5_2_1_left_and_plan S hnt hnot0 hnot1 hnot3 hA_mem hCp_mem hB_mem
          hCp_ne_A hB_ne_A (Ne.symm hBCp) hne_ij.symm hxj_deg2 hxi_deg2
          handA.symm handCp hB_rxi hno_other_xj hno_other_xi
    · exact case5_2_1_left_and_plan S hnt hnot0 hnot1 hnot3 hA_mem hB_mem hCp_mem
        hB_ne_A hCp_ne_A hBCp hne_ij hxi_deg2 hxj_deg2 handA handB hCp_rxj
        hno_other_xi hno_other_xj

end TruthMines.Results.B2AffineCorrelation26n
