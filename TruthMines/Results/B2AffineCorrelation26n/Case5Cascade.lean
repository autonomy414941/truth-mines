module

public import TruthMines.Results.B2AffineCorrelation26n.Case5Part3

@[expose] public section

namespace TruthMines.Results.B2AffineCorrelation26n

/-! ### Abstract Cascade Engines for `Subcase 5.2.2(d-ii)` (`m' = 2`) and `5.2.2(d-iii)` (`m' ≥ 3`) -/

lemma projectOneVarXorOntoHub_consumer_mem {n : ℕ} {D : B2Dag n} {hub y : Fin n}
    (hWF : D.WF) (_hne_yh : y ≠ hub)
    {bid : ℕ} (c_B b : ZMod 2)
    {H : GateNode n} (hH_mem : H ∈ D.gates) (hH_ne : H.id ≠ bid)
    (hHy0 : H.reads (.var y) = 0)
    {q₁ q₂ : BaseRef n} {n₁ n₂ : ZMod 2}
    (hi1 : H.in1 = .lit q₁ n₁) (hi2 : H.in2 = .lit q₂ n₂) :
    H.substGate bid (.const (b + c_B)) ∈
      (projectOneVarXorOntoHub D hub y bid c_B b).gates ∧
    (1 ≤ H.reads (.gate bid) → hasConstInput (H.substGate bid (.const (b + c_B)))) := by
  let eq : AffineEq n := ⟨y, {hub}, b⟩
  let D₀ := D.substAffine eq
  have hWF₀ : D₀.WF := D.substAffine_wf hWF eq
  have hwRep_eq : (buildXorChain D.freshGateId eq.rhs.toList).2.addConst eq.cst =
      .lit (.var hub) b := by
    dsimp [eq]; simp [Finset.toList_singleton, buildXorChain, Wire.addConst]
  have hsub_nil : (buildXorChain D.freshGateId eq.rhs.toList).1 = [] := by
    dsimp [eq]; simp [Finset.toList_singleton, buildXorChain]
  have hD₀_gates : D₀.gates = D.gates.map (fun g => g.substVar y (.lit (.var hub) b)) := by
    change (D.gates.map _) ++ (buildXorChain D.freshGateId eq.rhs.toList).1 = _
    rw [hwRep_eq, hsub_nil, List.append_nil]
  have hH_sub : H.substVar y (.lit (.var hub) b) = H :=
    substVar_eq_self_of_reads_zero hi1 hi2 hHy0 (.lit (.var hub) b)
  have hH_in_D₀ : H ∈ D₀.gates := by
    rw [hD₀_gates, ← hH_sub]; exact List.mem_map_of_mem hH_mem
  refine ⟨mem_foldGateList_of_ne (.const (b + c_B)) hWF₀.1 hH_in_D₀ hH_ne, ?_⟩
  intro hpos
  simp only [GateNode.reads, hi1, hi2, Wire.reads] at hpos
  by_cases h1 : q₁ = .gate bid
  · subst h1
    exact Or.inl ⟨b + c_B + n₁, by simp [GateNode.substGate, hi1, Wire.substGate, Wire.addConst]⟩
  · have h2 : q₂ = .gate bid := by by_contra hc; simp [h1, hc] at hpos
    subst h2
    exact Or.inr ⟨b + c_B + n₂, by simp [GateNode.substGate, hi2, Wire.substGate, Wire.addConst]⟩

lemma twoConsumer_caseA_drop {n : ℕ} {M : B2Dag n} (hWF : M.WF)
    {G₁ G₂ : GateNode n} (hG₁_mem : G₁ ∈ M.gates) (hG₂_mem : G₂ ∈ M.gates)
    (hne : G₁.id ≠ G₂.id)
    (hG₁_c : hasConstInput G₁) (hG₂_c : hasConstInput G₂)
    {u : BaseRef n}
    (hw_case : (∃ c : ZMod 2, collapseConstWire G₁ = .const c) ∨
      (∃ neg : ZMod 2, collapseConstWire G₁ = .lit u neg ∧ 1 ≤ G₁.reads u))
    (hnot_z1 : ¬ ∃ z : Fin n, u = .var z ∧ M.varDeg z = 1) :
    ∃ M₂ : B2Dag n,
      M₂.WF ∧
      (∀ x : Fin n → ZMod 2, M₂.eval x = M.eval x) ∧
      M₂.usedVars ⊆ M.usedVars ∧
      M₂.gates.length + 2 = M.gates.length ∧
      -(1 : ℝ) / 5 ≤
        (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (M₂.varDeg v)) := by
  have hnot_lossy : ¬ ∃ z : Fin n, u = .var z ∧ M.varDeg z = 1 ∧ 2 ≤ M.outdeg (.gate G₁.id) := by
    rintro ⟨z, hu, hz1, _⟩
    exact hnot_z1 ⟨z, hu, hz1⟩
  obtain ⟨hWF₁, heval₁, hused₁, hlen₁, hw₁, hpres₁⟩ :=
    nonLossyConsumer_fold_spec hWF hG₁_mem hG₁_c hw_case hnot_lossy
  let M₁ := M.foldGate G₁.id (collapseConstWire G₁)
  obtain ⟨G₂', hG₂'_m, _, hG₂'_c⟩ := hpres₁ hG₂_mem hne.symm hG₂_c
  obtain ⟨hWF₂, heval₂, hused₂, hlen₂, hw₂, _⟩ :=
    foldGate_collapseConstWire_spec hWF₁ hG₂'_m hG₂'_c
  let M₂ := M₁.foldGate G₂'.id (collapseConstWire G₂')
  refine ⟨M₂, hWF₂, fun x => (heval₂ x).trans (heval₁ x),
    Finset.Subset.trans hused₂ hused₁, ?_, ?_⟩
  · change M₂.gates.length + 1 = M₁.gates.length at hlen₂
    change M₁.gates.length + 1 = M.gates.length at hlen₁
    omega
  · linarith

lemma twoConsumer_caseB_drop {n : ℕ} {M : B2Dag n} (hWF : M.WF)
    {G₁ G₂ : GateNode n} (hG₁_mem : G₁ ∈ M.gates) (hG₂_mem : G₂ ∈ M.gates)
    (hne : G₁.id ≠ G₂.id)
    (hG₁_c : hasConstInput G₁) (hG₂_c : hasConstInput G₂)
    {c₁ : ZMod 2} (hwc : collapseConstWire G₁ = .const c₁)
    {z₁ : Fin n} (hz1_deg : M.varDeg z₁ = 1) (hG1_z1 : 1 ≤ G₁.reads (.var z₁)) :
    ∃ M₂ : B2Dag n,
      M₂.WF ∧
      (∀ x : Fin n → ZMod 2, M₂.eval x = M.eval x) ∧
      M₂.usedVars ⊆ M.usedVars ∧
      M₂.gates.length + 2 = M.gates.length ∧
      (28 : ℝ) / 5 ≤
        (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (M₂.varDeg v)) := by
  obtain ⟨hWF₁, heval₁, hused₁, hlen₁, _, hpres₁⟩ :=
    foldGate_collapseConstWire_spec hWF hG₁_mem hG₁_c
  let M₁ := M.foldGate G₁.id (collapseConstWire G₁)
  obtain ⟨rest₁, hf₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hG₁_mem
  have hw₁_29 : (29 : ℝ) / 5 ≤
      (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (M₁.varDeg v)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₁)]
    have ho_z := M.foldGate_outdeg hWF (collapseConstWire G₁) hf₁
      (r := .var z₁) (by intro hc; cases hc)
    have h0 : (collapseConstWire G₁).reads (.var z₁) = 0 := by rw [hwc]; rfl
    rw [h0, Nat.mul_zero, add_zero] at ho_z
    change M₁.varDeg z₁ + G₁.reads (.var z₁) = M.varDeg z₁ at ho_z
    have hz1_0 : M₁.varDeg z₁ = 0 := by omega
    have hterm_z1 : B2Dag.varWeight (M.varDeg z₁) - B2Dag.varWeight (M₁.varDeg z₁) = (29 : ℝ) / 5 := by
      rw [hz1_deg, hz1_0]; simp [B2Dag.varWeight]
    have hrest_nn : 0 ≤ ((Finset.univ.erase z₁).sum fun v =>
        B2Dag.varWeight (M.varDeg v) - B2Dag.varWeight (M₁.varDeg v)) := by
      refine Finset.sum_nonneg fun v _ => ?_
      have ho_v := M.foldGate_outdeg hWF (collapseConstWire G₁) hf₁
        (r := .var v) (by intro hc; cases hc)
      have hv0 : (collapseConstWire G₁).reads (.var v) = 0 := by rw [hwc]; rfl
      rw [hv0, Nat.mul_zero, add_zero] at ho_v
      change M₁.varDeg v + G₁.reads (.var v) = M.varDeg v at ho_v
      linarith [B2Dag.varWeight_mono (by omega : M₁.varDeg v ≤ M.varDeg v)]
    linarith
  obtain ⟨G₂', hG₂'_m, _, hG₂'_c⟩ := hpres₁ hG₂_mem hne.symm hG₂_c
  obtain ⟨hWF₂, heval₂, hused₂, hlen₂, hw₂, _⟩ :=
    foldGate_collapseConstWire_spec hWF₁ hG₂'_m hG₂'_c
  let M₂ := M₁.foldGate G₂'.id (collapseConstWire G₂')
  refine ⟨M₂, hWF₂, fun x => (heval₂ x).trans (heval₁ x),
    Finset.Subset.trans hused₂ hused₁, ?_, ?_⟩
  · change M₂.gates.length + 1 = M₁.gates.length at hlen₂
    change M₁.gates.length + 1 = M.gates.length at hlen₁
    omega
  · linarith

lemma cb_to_cb2_base_spec {n : ℕ} {C C_b : B2Dag n}
    {xi xk xj : Fin n} (hik : xi ≠ xk) (hij : xi ≠ xj) (hkj : xk ≠ xj)
    (hxi_deg2 : C.varDeg xi = 2) (hxj_deg2 : C.varDeg xj = 2) (hxk_deg1 : C.varDeg xk = 1)
    (hWF_b : C_b.WF)
    (hused_b : C_b.usedVars ⊆ C.usedVars \ {xi})
    (hlen_b : C_b.gates.length + 2 = C.gates.length)
    (hb_xi0 : C_b.varDeg xi = 0) (hb_xk1 : C_b.varDeg xk = 1) (hb_xj2 : C_b.varDeg xj = 2)
    (hb_other : ∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → C_b.varDeg v = C.varDeg v)
    (hb_out_xk0 : C_b.out.reads (.var xk) = 0)
    {D_b : GateNode n} (hDb_mem : D_b ∈ C_b.gates)
    {c_Db : ZMod 2} (hxorDb : IsXor2Gate D_b (.var xj) (.var xk) c_Db)
    (c : ZMod 2) :
    let M := projectOneVarXorOntoHub C_b xj xk D_b.id c_Db c
    M.WF ∧
    M.usedVars ⊆ C.usedVars \ ({xi, xk} : Finset (Fin n)) ∧
    (∀ x : Fin n → ZMod 2, (AffineEq.mk xk {xj} c).Sat x → M.eval x = C_b.eval x) ∧
    M.gates.length + 3 = C.gates.length ∧
    M.varDeg xi = 0 ∧
    M.varDeg xk = 0 ∧
    M.varDeg xj = 1 ∧
    (∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → M.varDeg v = C.varDeg v) ∧
    (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
      (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) = 12 ∧
    (∀ g ∈ C_b.gates, g.id ≠ D_b.id → g.reads (.var xk) = 0) := by
  obtain ⟨hWF_M, hused_M0, _, heval_M, hlen_M0, hM_xk0, hM_xj_add, hM_other0, _⟩ :=
    projectOneVarXorOntoHub_spec hWF_b hb_out_xk0 hkj hb_xk1 hDb_mem hxorDb c
  let M := projectOneVarXorOntoHub C_b xj xk D_b.id c_Db c
  change M.WF at hWF_M
  have hxj_used : xj ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  have hused_M : M.usedVars ⊆ C.usedVars \ ({xi, xk} : Finset (Fin n)) := by
    intro v hv
    rcases Finset.mem_union.mp (hused_M0 hv) with h1 | h2
    · obtain ⟨hvb, hv_ne_xk⟩ := Finset.mem_sdiff.mp h1
      obtain ⟨hvC, hv_ne_xi⟩ := Finset.mem_sdiff.mp (hused_b hvb)
      rw [Finset.mem_singleton] at hv_ne_xk hv_ne_xi
      refine Finset.mem_sdiff.mpr ⟨hvC, ?_⟩
      simp [hv_ne_xi, hv_ne_xk]
    · rcases Finset.mem_singleton.mp h2 with rfl
      refine Finset.mem_sdiff.mpr ⟨hxj_used, ?_⟩
      simp [hij.symm, hkj.symm]
  have hlen_M : M.gates.length + 3 = C.gates.length := by
    change M.gates.length + 1 = C_b.gates.length at hlen_M0
    omega
  have hM_xi0 : M.varDeg xi = 0 := (hM_other0 xi hik hij).trans hb_xi0
  have hM_xj1 : M.varDeg xj = 1 := by
    change M.varDeg xj + 1 = C_b.varDeg xj at hM_xj_add
    omega
  have hM_other : ∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → M.varDeg v = C.varDeg v :=
    fun v hvi hvk hvj => (hM_other0 v hvk hvj).trans (hb_other v hvi hvk hvj)
  have hw_diff :
      (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) = 12 := by
    rw [← Finset.sum_sub_distrib]
    have h1 := (Finset.add_sum_erase Finset.univ
      (fun v => B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (M.varDeg v))
      (Finset.mem_univ xi)).symm
    have hxk_er1 : xk ∈ Finset.univ.erase xi :=
      Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ xk⟩
    have h2 := (Finset.add_sum_erase (Finset.univ.erase xi)
      (fun v => B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (M.varDeg v))
      hxk_er1).symm
    have hxj_er2 : xj ∈ (Finset.univ.erase xi).erase xk :=
      Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ xj⟩⟩
    have h3 := (Finset.add_sum_erase ((Finset.univ.erase xi).erase xk)
      (fun v => B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (M.varDeg v))
      hxj_er2).symm
    rw [h1, h2, h3]
    have hrest0 : ((((Finset.univ.erase xi).erase xk).erase xj).sum fun v =>
        B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (M.varDeg v)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      obtain ⟨hvj, hvk, hvi⟩ := by
        simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using hv
      rw [hM_other v hvi hvk hvj, sub_self]
    rw [hrest0, add_zero, hxi_deg2, hM_xi0, hxk_deg1, hM_xk0, hxj_deg2, hM_xj1]
    simp [B2Dag.varWeight]
    norm_num
  have hno_other_xk : ∀ g ∈ C_b.gates, g.id ≠ D_b.id → g.reads (.var xk) = 0 := by
    intro g hg_m hg_ne
    have hDb_xk : D_b.reads (.var xk) = 1 := by
      rw [hxorDb.reads_eq (.var xk)]
      simp [hkj.symm]
    have hle := two_gates_reads_le_varDeg hWF_b hDb_mem hg_m hg_ne.symm xk
    omega
  exact ⟨hWF_M, hused_M, heval_M, hlen_M, hM_xi0, hM_xk0, hM_xj1, hM_other,
    hw_diff, hno_other_xk⟩

theorem case5_2_2_d_mge3_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    {xi xk xj : Fin n} (hik : xi ≠ xk) (hij : xi ≠ xj) (hkj : xk ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2) (hxj_deg2 : S.1.varDeg xj = 2) (hxk_deg1 : S.1.varDeg xk = 1)
    (b_a : ZMod 2)
    (C_a C_b : B2Dag n)
    (hWF_a : C_a.WF) (hused_a : C_a.usedVars ⊆ S.1.usedVars \ {xi})
    (heval_a : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b_a).Sat x → C_a.eval x = S.1.eval x)
    (hdrop_a : (9 : ℝ) ≤ ((S.1.gates.length : ℝ) - (C_a.gates.length : ℝ)) +
      ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v))))
    (hWF_b : C_b.WF) (hused_b : C_b.usedVars ⊆ S.1.usedVars \ {xi})
    (heval_b : ∀ x : Fin n → ZMod 2,
      (AffineEq.mk xi ∅ (b_a + 1)).Sat x → C_b.eval x = S.1.eval x)
    (hlen_b : C_b.gates.length + 2 = S.1.gates.length)
    (hb_xi0 : C_b.varDeg xi = 0) (hb_xk1 : C_b.varDeg xk = 1) (hb_xj2 : C_b.varDeg xj = 2)
    (hb_other : ∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → C_b.varDeg v = S.1.varDeg v)
    (hb_out_xk0 : C_b.out.reads (.var xk) = 0)
    {D_b : GateNode n} (hDb_mem : D_b ∈ C_b.gates)
    {c_Db : ZMod 2} (hxorDb : IsXor2Gate D_b (.var xj) (.var xk) c_Db)
    (hm_ge3 : 3 ≤ (C_b.readersOf (.gate D_b.id)).card)
    (hlit_b : ∀ g ∈ C_b.gates, g.id ∈ C_b.readersOf (.gate D_b.id) →
      ∃ (q₁ : BaseRef n) (n₁ : ZMod 2) (q₂ : BaseRef n) (n₂ : ZMod 2),
        g.in1 = .lit q₁ n₁ ∧ g.in2 = .lit q₂ n₂) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  have hxi_used : xi ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
  have hxj_used : xj ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
  have hxk_used : xk ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
  let K_D := C_b.readersOf (.gate D_b.id)
  have hDb_not_KD : D_b.id ∉ K_D := by
    intro hm
    obtain ⟨g, hg_m, hg_id, hgr⟩ := (C_b.mem_readersOf_iff (.gate D_b.id)).mp hm
    have hgeq := eq_of_mem_of_id_eq hWF_b.1 hg_m hDb_mem hg_id
    subst hgeq
    rw [hxorDb.reads_eq (.gate g.id)] at hgr; simp at hgr
  have hbranch_b : ∀ c : ZMod 2,
      ∃ M' : B2Dag n,
        M'.WF ∧
        M'.usedVars ⊆ S.1.usedVars \ ({xi, xk} : Finset (Fin n)) ∧
        (∀ x : Fin n → ZMod 2,
          (AffineEq.mk xi ∅ (b_a + 1)).Sat x → (AffineEq.mk xk {xj} c).Sat x →
          M'.eval x = S.1.eval x) ∧
        (87 : ℝ) / 5 ≤ ((S.1.gates.length : ℝ) - (M'.gates.length : ℝ)) +
          ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight (M'.varDeg v))) := by
    intro c
    obtain ⟨hWF_M, hused_M, heval_M, hlen_M, _, _, _, _, hw_M, hno_xk⟩ :=
      cb_to_cb2_base_spec hik hij hkj hxi_deg2 hxj_deg2 hxk_deg1 hWF_b hused_b hlen_b
        hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0 hDb_mem hxorDb c
    let M := projectOneVarXorOntoHub C_b xj xk D_b.id c_Db c
    change M.gates.length + 3 = S.1.gates.length at hlen_M
    have hKD_sub_M : K_D ⊆ gateIds M.gates := by
      intro gid hgid
      obtain ⟨g, hg_m, hg_id, _⟩ := (C_b.mem_readersOf_iff (.gate D_b.id)).mp hgid
      have hne : g.id ≠ D_b.id := fun hc => hDb_not_KD (hc ▸ hg_id ▸ hgid)
      obtain ⟨q₁, n₁, q₂, n₂, hi1, hi2⟩ := hlit_b g hg_m (hg_id ▸ hgid)
      have hm_g := (projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db c hg_m hne
        (hno_xk g hg_m hne) hi1 hi2).1
      exact mem_gateIds_iff.mpr ⟨g.substGate D_b.id (.const (c + c_Db)), hm_g, hg_id⟩
    have hKD_const_M : ∀ g' ∈ M.gates, g'.id ∈ K_D → hasConstInput g' := by
      intro g' hg'_m hg'_in
      obtain ⟨g, hg_m, hg_id, hgr⟩ := (C_b.mem_readersOf_iff (.gate D_b.id)).mp hg'_in
      have hne : g.id ≠ D_b.id := fun hc => hDb_not_KD (hc ▸ hg_id ▸ hg'_in)
      obtain ⟨q₁, n₁, q₂, n₂, hi1, hi2⟩ := hlit_b g hg_m (hg_id ▸ hg'_in)
      obtain ⟨hm_sub, hconst_sub⟩ := projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db c hg_m hne
        (hno_xk g hg_m hne) hi1 hi2
      have hgeq : g' = g.substGate D_b.id (.const (c + c_Db)) :=
        eq_of_mem_of_id_eq hWF_M.1 hg'_m hm_sub hg_id.symm
      rw [hgeq]
      exact hconst_sub hgr
    obtain ⟨M', hWF', heval', hused', hlen', hw', _⟩ :=
      foldConstUncond_spec K_D M hWF_M hKD_sub_M hKD_const_M
    refine ⟨M', hWF', Finset.Subset.trans hused' hused_M,
      fun x hs1 hs2 => (heval' x).trans ((heval_M x hs2).trans (heval_b x hs1)), ?_⟩
    have hcard_eq : K_D.card = (C_b.readersOf (.gate D_b.id)).card := rfl
    have hlen_tot : M'.gates.length + K_D.card + 3 = S.1.gates.length := by omega
    have hcast_len : ((M'.gates.length : ℝ) + (K_D.card : ℝ) + 3) = (S.1.gates.length : ℝ) := by
      exact_mod_cast hlen_tot
    have hcard_ge3 : (3 : ℝ) ≤ (K_D.card : ℝ) := by exact_mod_cast hm_ge3
    linarith
  let Sa := NormState.ofDag C_a hWF_a
  let Sb : ZMod 2 → NormState n := fun c =>
    NormState.ofDag (hbranch_b c).choose (hbranch_b c).choose_spec.1
  refine ⟨mkPlan_3way_ordered xi xk xj b_a 0 Sa Sb ((87 : ℝ) / 5) ((87 : ℝ) / 5), ?_⟩
  exact mkPlan_3way_ordered_valid S xi xk xj hik hij hkj b_a 0 Sa Sb
    ((87 : ℝ) / 5) ((87 : ℝ) / 5)
    hxi_used hxk_used hxj_used
    (Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_a)
    (fun x hs => (NormState.ofDag_eval _ _ x).trans (heval_a x hs))
    (fun c => Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
      (hbranch_b c).choose_spec.2.1)
    (fun c x hs1 hs2 => (NormState.ofDag_eval _ _ x).trans
      ((hbranch_b c).choose_spec.2.2.1 x hs1 hs2))
    (by norm_num) (by norm_num) (by norm_num)
    (normState_mu_drop_of_dag S hnt C_a hWF_a fun _ _ => hdrop_a)
    (normState_mu_drop_of_dag S hnt _ (hbranch_b 0).choose_spec.1
      fun _ _ => (hbranch_b 0).choose_spec.2.2.2)
    (fun c _ => normState_mu_drop_of_dag S hnt _ (hbranch_b c).choose_spec.1
      fun _ _ => (hbranch_b c).choose_spec.2.2.2)

lemma andConsumer_plan_of_pair {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    {xi xk xj : Fin n} (hik : xi ≠ xk) (hij : xi ≠ xj) (hkj : xk ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2) (hxj_deg2 : S.1.varDeg xj = 2) (hxk_deg1 : S.1.varDeg xk = 1)
    (b_a : ZMod 2)
    (C_a C_b : B2Dag n)
    (hWF_a : C_a.WF) (hused_a : C_a.usedVars ⊆ S.1.usedVars \ {xi})
    (heval_a : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b_a).Sat x → C_a.eval x = S.1.eval x)
    (hdrop_a : (9 : ℝ) ≤ ((S.1.gates.length : ℝ) - (C_a.gates.length : ℝ)) +
      ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v))))
    (hWF_b : C_b.WF) (hused_b : C_b.usedVars ⊆ S.1.usedVars \ {xi})
    (heval_b : ∀ x : Fin n → ZMod 2,
      (AffineEq.mk xi ∅ (b_a + 1)).Sat x → C_b.eval x = S.1.eval x)
    (hlen_b : C_b.gates.length + 2 = S.1.gates.length)
    (hb_xi0 : C_b.varDeg xi = 0) (hb_xk1 : C_b.varDeg xk = 1) (hb_xj2 : C_b.varDeg xj = 2)
    (hb_other : ∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → C_b.varDeg v = S.1.varDeg v)
    (hb_out_xk0 : C_b.out.reads (.var xk) = 0)
    {D_b : GateNode n} (hDb_mem : D_b ∈ C_b.gates)
    {c_Db : ZMod 2} (hxorDb : IsXor2Gate D_b (.var xj) (.var xk) c_Db)
    {G₁ G₂ : GateNode n} (hG₁_mem : G₁ ∈ C_b.gates) (hG₂_mem : G₂ ∈ C_b.gates)
    (hne12 : G₁.id ≠ G₂.id) (hG₁_ne_D : G₁.id ≠ D_b.id) (hG₂_ne_D : G₂.id ≠ D_b.id)
    (hG₂_rD : 1 ≤ G₂.reads (.gate D_b.id))
    {q11 q12 q21 q22 : BaseRef n} {n11 n12 n21 n22 : ZMod 2}
    (hi1_1 : G₁.in1 = .lit q11 n11) (hi2_1 : G₁.in2 = .lit q12 n12)
    (hi1_2 : G₂.in1 = .lit q21 n21) (hi2_2 : G₂.in2 = .lit q22 n22)
    {u₁ : BaseRef n} {a₁ b₁_g c₁_g : ZMod 2}
    (hand1 : IsAnd2Gate G₁ (.gate D_b.id) u₁ a₁ b₁_g c₁_g) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  have hxi_used : xi ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
  have hxj_used : xj ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
  have hxk_used : xk ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
  have hbase := fun c => cb_to_cb2_base_spec hik hij hkj hxi_deg2 hxj_deg2 hxk_deg1
    hWF_b hused_b hlen_b hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0 hDb_mem hxorDb c
  let M : ZMod 2 → B2Dag n := fun c => projectOneVarXorOntoHub C_b xj xk D_b.id c_Db c
  have hM_deg_eq : ∀ (c : ZMod 2) (v : Fin n), (M c).varDeg v = (M 0).varDeg v := by
    intro c v
    obtain ⟨_, _, _, _, hxi_c, hxk_c, hxj_c, hoth_c, _, _⟩ := hbase c
    obtain ⟨_, _, _, _, hxi_0, hxk_0, hxj_0, hoth_0, _, _⟩ := hbase 0
    by_cases hvi : v = xi
    · subst hvi; exact hxi_c.trans hxi_0.symm
    · by_cases hvk : v = xk
      · subst hvk; exact hxk_c.trans hxk_0.symm
      · by_cases hvj : v = xj
        · subst hvj; exact hxj_c.trans hxj_0.symm
        · exact (hoth_c v hvi hvk hvj).trans (hoth_0 v hvi hvk hvj).symm
  have hG1_sub : ∀ c : ZMod 2,
      let G₁' := G₁.substGate D_b.id (.const (c + c_Db))
      let G₂' := G₂.substGate D_b.id (.const (c + c_Db))
      G₁' ∈ (M c).gates ∧ G₂' ∈ (M c).gates ∧
      hasConstInput G₁' ∧ hasConstInput G₂' ∧
      G₁'.reads u₁ = 1 ∧
      (c + c_Db = a₁ → collapseConstWire G₁' = .const c₁_g) ∧
      (c + c_Db ≠ a₁ → collapseConstWire G₁' = .lit u₁ (b₁_g + c₁_g)) := by
    intro c
    have hno_xk := (hbase c).2.2.2.2.2.2.2.2.2
    obtain ⟨hm1, _⟩ := projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db c
      hG₁_mem hG₁_ne_D (hno_xk G₁ hG₁_mem hG₁_ne_D) hi1_1 hi2_1
    obtain ⟨hm2, hc2⟩ := projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db c
      hG₂_mem hG₂_ne_D (hno_xk G₂ hG₂_mem hG₂_ne_D) hi1_2 hi2_2
    have hcw1 := collapseConstWire_of_isAnd2 (u := c + c_Db) hand1 hi1_1 hi2_1
      (g' := G₁.substGate D_b.id (.const (c + c_Db))) rfl
      (fun hq => by simp [GateNode.substGate, hi1_1, hq, Wire.substGate, Wire.addConst])
      (fun hq => by simp [GateNode.substGate, hi2_1, hq, Wire.substGate, Wire.addConst])
    have hu_ne : u₁ ≠ .gate D_b.id := hand1.ne_inputs.symm
    have h1_lit : q11 = u₁ → (G₁.substGate D_b.id (.const (c + c_Db))).in1 = .lit u₁ n11 := by
      intro hq1; rw [GateNode.substGate, hi1_1, hq1]
      cases u₁ with
      | var _ => rfl
      | gate gid =>
          have hne : gid ≠ D_b.id := fun hc => hu_ne (congrArg BaseRef.gate hc)
          simp [Wire.substGate, hne]
    have h2_lit : q12 = u₁ → (G₁.substGate D_b.id (.const (c + c_Db))).in2 = .lit u₁ n12 := by
      intro hq2; rw [GateNode.substGate, hi2_1, hq2]
      cases u₁ with
      | var _ => rfl
      | gate gid =>
          have hne : gid ≠ D_b.id := fun hc => hu_ne (congrArg BaseRef.gate hc)
          simp [Wire.substGate, hne]
    have hr_u1 : (G₁.substGate D_b.id (.const (c + c_Db))).reads u₁ = 1 := by
      rw [GateNode.reads_substGate G₁ D_b.id (.const (c + c_Db)) hu_ne]
      have hr1 : G₁.reads u₁ = 1 := by rw [hand1.reads_eq u₁]; simp [hand1.ne_inputs]
      have hw0 : (Wire.const (c + c_Db) : Wire n).reads u₁ = 0 := rfl
      rw [hr1, hw0, Nat.mul_zero, add_zero]
    exact ⟨hm1, hm2, hcw1.1, hc2 hG₂_rD, hr_u1, hcw1.2.1,
      fun hne => hcw1.2.2 hne h1_lit h2_lit⟩
  let Sa := NormState.ofDag C_a hWF_a
  by_cases hex_z : ∃ z : Fin n, u₁ = .var z ∧ (M 0).varDeg z = 1
  · obtain ⟨z₁, hu₁_z, hz₁_deg1⟩ := hex_z
    let c_hi : ZMod 2 := a₁ + c_Db
    have hchi_eq : c_hi + c_Db = a₁ := by
      dsimp [c_hi]; rw [add_assoc, zmod2_add_self, add_zero]
    have hbranch_b : ∀ c : ZMod 2,
        ∃ M' : B2Dag n,
          M'.WF ∧
          M'.usedVars ⊆ S.1.usedVars \ ({xi, xk} : Finset (Fin n)) ∧
          (∀ x : Fin n → ZMod 2,
            (AffineEq.mk xi ∅ (b_a + 1)).Sat x → (AffineEq.mk xk {xj} c).Sat x →
            M'.eval x = S.1.eval x) ∧
          (if c = c_hi then (95 : ℝ) / 5 else (83 : ℝ) / 5) ≤
            ((S.1.gates.length : ℝ) - (M'.gates.length : ℝ)) +
              ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
                (Finset.univ.sum fun v => B2Dag.varWeight (M'.varDeg v))) := by
      intro c
      obtain ⟨hWF_Mc, hused_Mc, heval_Mc, hlen_Mc, _, _, _, _, hw_Mc, _⟩ := hbase c
      obtain ⟨hm1, hm2, hc1, hc2, hr_u1, hcw_triv, _⟩ := hG1_sub c
      by_cases hc_eq : c = c_hi
      · subst hc_eq
        have hz_c : (M c_hi).varDeg z₁ = 1 := (hM_deg_eq c_hi z₁).trans hz₁_deg1
        have hr_z1 : 1 ≤ (G₁.substGate D_b.id (.const (c_hi + c_Db))).reads (.var z₁) := by
          rw [← hu₁_z, hr_u1]
        obtain ⟨M₂, hWF₂, heval₂, hused₂, hlen₂, hw₂⟩ :=
          twoConsumer_caseB_drop hWF_Mc hm1 hm2 hne12 hc1 hc2 (hcw_triv hchi_eq) hz_c hr_z1
        refine ⟨M₂, hWF₂, Finset.Subset.trans hused₂ hused_Mc,
          fun x hs1 hs2 => (heval₂ x).trans ((heval_Mc x hs2).trans (heval_b x hs1)), ?_⟩
        rw [ite_pos_eq rfl]
        have hlen_tot : M₂.gates.length + 5 = S.1.gates.length := by omega
        have hcast : ((M₂.gates.length : ℝ) + 5) = (S.1.gates.length : ℝ) := by
          exact_mod_cast hlen_tot
        linarith
      · let K₂ : Finset ℕ := {G₁.id, G₂.id}
        have hK₂_card : K₂.card = 2 := Finset.card_pair hne12
        have hK₂_sub : K₂ ⊆ gateIds (M c).gates := by
          intro gid hgid
          rcases Finset.mem_insert.mp hgid with rfl | h2
          · exact mem_gateIds_iff.mpr ⟨_, hm1, rfl⟩
          · rcases Finset.mem_singleton.mp h2 with rfl
            exact mem_gateIds_iff.mpr ⟨_, hm2, rfl⟩
        have hK₂_const : ∀ g' ∈ (M c).gates, g'.id ∈ K₂ → hasConstInput g' := by
          intro g' hg'_m hg'_in
          rcases Finset.mem_insert.mp hg'_in with h1 | h2
          · have hgeq := eq_of_mem_of_id_eq hWF_Mc.1 hg'_m hm1 h1
            rw [hgeq]; exact hc1
          · have h2' := Finset.mem_singleton.mp h2
            have hgeq := eq_of_mem_of_id_eq hWF_Mc.1 hg'_m hm2 h2'
            rw [hgeq]; exact hc2
        obtain ⟨M₂, hWF₂, heval₂, hused₂, hlen₂, hw₂, _⟩ :=
          foldConstUncond_spec K₂ (M c) hWF_Mc hK₂_sub hK₂_const
        refine ⟨M₂, hWF₂, Finset.Subset.trans hused₂ hused_Mc,
          fun x hs1 hs2 => (heval₂ x).trans ((heval_Mc x hs2).trans (heval_b x hs1)), ?_⟩
        rw [ite_neg_eq hc_eq]
        rw [hK₂_card] at hw₂ hlen₂
        change (M c).gates.length + 3 = S.1.gates.length at hlen_Mc
        have hlen_tot : M₂.gates.length + 5 = S.1.gates.length := by omega
        have hcast : ((M₂.gates.length : ℝ) + 5) = (S.1.gates.length : ℝ) := by
          exact_mod_cast hlen_tot
        norm_num at hw₂
        linarith
    let Sb : ZMod 2 → NormState n := fun c =>
      NormState.ofDag (hbranch_b c).choose (hbranch_b c).choose_spec.1
    refine ⟨mkPlan_3way_ordered xi xk xj b_a c_hi Sa Sb ((95 : ℝ) / 5) ((83 : ℝ) / 5), ?_⟩
    exact mkPlan_3way_ordered_valid S xi xk xj hik hij hkj b_a c_hi Sa Sb
      ((95 : ℝ) / 5) ((83 : ℝ) / 5)
      hxi_used hxk_used hxj_used
      (Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_a)
      (fun x hs => (NormState.ofDag_eval _ _ x).trans (heval_a x hs))
      (fun c => Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
        (hbranch_b c).choose_spec.2.1)
      (fun c x hs1 hs2 => (NormState.ofDag_eval _ _ x).trans
        ((hbranch_b c).choose_spec.2.2.1 x hs1 hs2))
      (by norm_num) (by norm_num) (by norm_num)
      (normState_mu_drop_of_dag S hnt C_a hWF_a fun _ _ => hdrop_a)
      (normState_mu_drop_of_dag S hnt _ (hbranch_b c_hi).choose_spec.1 fun _ _ => by
        have h := (hbranch_b c_hi).choose_spec.2.2.2
        have hite : (if c_hi = c_hi then (95 : ℝ) / 5 else 83 / 5) = 95 / 5 := by simp
        linarith)
      (fun c hne => normState_mu_drop_of_dag S hnt _ (hbranch_b c).choose_spec.1 fun _ _ => by
        have h := (hbranch_b c).choose_spec.2.2.2
        have hite : (if c = c_hi then (95 : ℝ) / 5 else 83 / 5) = 83 / 5 := by simp [hne]
        linarith)
  · have hbranch_b : ∀ c : ZMod 2,
        ∃ M' : B2Dag n,
          M'.WF ∧
          M'.usedVars ⊆ S.1.usedVars \ ({xi, xk} : Finset (Fin n)) ∧
          (∀ x : Fin n → ZMod 2,
            (AffineEq.mk xi ∅ (b_a + 1)).Sat x → (AffineEq.mk xk {xj} c).Sat x →
            M'.eval x = S.1.eval x) ∧
          (84 : ℝ) / 5 ≤ ((S.1.gates.length : ℝ) - (M'.gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (M'.varDeg v))) := by
      intro c
      obtain ⟨hWF_Mc, hused_Mc, heval_Mc, hlen_Mc, _, _, _, _, hw_Mc, _⟩ := hbase c
      obtain ⟨hm1, hm2, hc1, hc2, hr_u1, hcw_triv, hcw_lit⟩ := hG1_sub c
      have hnot_zc : ¬ ∃ z : Fin n, u₁ = .var z ∧ (M c).varDeg z = 1 := by
        rintro ⟨z, huz, hzd⟩
        exact hex_z ⟨z, huz, (hM_deg_eq c z).symm.trans hzd⟩
      have hw_case :
          (∃ cst : ZMod 2, collapseConstWire (G₁.substGate D_b.id (.const (c + c_Db))) = .const cst) ∨
          (∃ neg : ZMod 2, collapseConstWire (G₁.substGate D_b.id (.const (c + c_Db))) = .lit u₁ neg ∧
            1 ≤ (G₁.substGate D_b.id (.const (c + c_Db))).reads u₁) := by
        by_cases hd : c + c_Db = a₁
        · exact Or.inl ⟨c₁_g, hcw_triv hd⟩
        · exact Or.inr ⟨b₁_g + c₁_g, hcw_lit hd, by omega⟩
      obtain ⟨M₂, hWF₂, heval₂, hused₂, hlen₂, hw₂⟩ :=
        twoConsumer_caseA_drop hWF_Mc hm1 hm2 hne12 hc1 hc2 hw_case hnot_zc
      refine ⟨M₂, hWF₂, Finset.Subset.trans hused₂ hused_Mc,
        fun x hs1 hs2 => (heval₂ x).trans ((heval_Mc x hs2).trans (heval_b x hs1)), ?_⟩
      have hlen_tot : M₂.gates.length + 5 = S.1.gates.length := by omega
      have hcast : ((M₂.gates.length : ℝ) + 5) = (S.1.gates.length : ℝ) := by
        exact_mod_cast hlen_tot
      linarith
    let Sb : ZMod 2 → NormState n := fun c =>
      NormState.ofDag (hbranch_b c).choose (hbranch_b c).choose_spec.1
    refine ⟨mkPlan_3way_ordered xi xk xj b_a 0 Sa Sb ((84 : ℝ) / 5) ((84 : ℝ) / 5), ?_⟩
    exact mkPlan_3way_ordered_valid S xi xk xj hik hij hkj b_a 0 Sa Sb
      ((84 : ℝ) / 5) ((84 : ℝ) / 5)
      hxi_used hxk_used hxj_used
      (Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_a)
      (fun x hs => (NormState.ofDag_eval _ _ x).trans (heval_a x hs))
      (fun c => Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
        (hbranch_b c).choose_spec.2.1)
      (fun c x hs1 hs2 => (NormState.ofDag_eval _ _ x).trans
        ((hbranch_b c).choose_spec.2.2.1 x hs1 hs2))
      (by norm_num) (by norm_num) (by norm_num)
      (normState_mu_drop_of_dag S hnt C_a hWF_a fun _ _ => hdrop_a)
      (normState_mu_drop_of_dag S hnt _ (hbranch_b 0).choose_spec.1
        fun _ _ => (hbranch_b 0).choose_spec.2.2.2)
      (fun c _ => normState_mu_drop_of_dag S hnt _ (hbranch_b c).choose_spec.1
        fun _ _ => (hbranch_b c).choose_spec.2.2.2)

lemma xorNonOneVar_plan_of_pair {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    {xi xk xj : Fin n} (hik : xi ≠ xk) (hij : xi ≠ xj) (hkj : xk ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2) (hxj_deg2 : S.1.varDeg xj = 2) (hxk_deg1 : S.1.varDeg xk = 1)
    (b_a : ZMod 2)
    (C_a C_b : B2Dag n)
    (hWF_a : C_a.WF) (hused_a : C_a.usedVars ⊆ S.1.usedVars \ {xi})
    (heval_a : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b_a).Sat x → C_a.eval x = S.1.eval x)
    (hdrop_a : (9 : ℝ) ≤ ((S.1.gates.length : ℝ) - (C_a.gates.length : ℝ)) +
      ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v))))
    (hWF_b : C_b.WF) (hused_b : C_b.usedVars ⊆ S.1.usedVars \ {xi})
    (heval_b : ∀ x : Fin n → ZMod 2,
      (AffineEq.mk xi ∅ (b_a + 1)).Sat x → C_b.eval x = S.1.eval x)
    (hlen_b : C_b.gates.length + 2 = S.1.gates.length)
    (hb_xi0 : C_b.varDeg xi = 0) (hb_xk1 : C_b.varDeg xk = 1) (hb_xj2 : C_b.varDeg xj = 2)
    (hb_other : ∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → C_b.varDeg v = S.1.varDeg v)
    (hb_out_xk0 : C_b.out.reads (.var xk) = 0)
    {D_b : GateNode n} (hDb_mem : D_b ∈ C_b.gates)
    {c_Db : ZMod 2} (hxorDb : IsXor2Gate D_b (.var xj) (.var xk) c_Db)
    {G₁ G₂ : GateNode n} (hG₁_mem : G₁ ∈ C_b.gates) (hG₂_mem : G₂ ∈ C_b.gates)
    (hne12 : G₁.id ≠ G₂.id) (hG₁_ne_D : G₁.id ≠ D_b.id) (hG₂_ne_D : G₂.id ≠ D_b.id)
    (hG₂_rD : 1 ≤ G₂.reads (.gate D_b.id))
    {q11 q12 q21 q22 : BaseRef n} {n11 n12 n21 n22 : ZMod 2}
    (hi1_1 : G₁.in1 = .lit q11 n11) (hi2_1 : G₁.in2 = .lit q12 n12)
    (hi1_2 : G₂.in1 = .lit q21 n21) (hi2_2 : G₂.in2 = .lit q22 n22)
    {u₁ : BaseRef n} {c₁_g : ZMod 2}
    (hxor1 : IsXor2Gate G₁ (.gate D_b.id) u₁ c₁_g)
    (hnot_z : ¬ ∃ z : Fin n, u₁ = .var z ∧
      (projectOneVarXorOntoHub C_b xj xk D_b.id c_Db 0).varDeg z = 1) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  have hxi_used : xi ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
  have hxj_used : xj ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
  have hxk_used : xk ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
  have hbase := fun c => cb_to_cb2_base_spec hik hij hkj hxi_deg2 hxj_deg2 hxk_deg1
    hWF_b hused_b hlen_b hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0 hDb_mem hxorDb c
  let M : ZMod 2 → B2Dag n := fun c => projectOneVarXorOntoHub C_b xj xk D_b.id c_Db c
  have hM_deg_eq : ∀ (c : ZMod 2) (v : Fin n), (M c).varDeg v = (M 0).varDeg v := by
    intro c v
    obtain ⟨_, _, _, _, hxi_c, hxk_c, hxj_c, hoth_c, _, _⟩ := hbase c
    obtain ⟨_, _, _, _, hxi_0, hxk_0, hxj_0, hoth_0, _, _⟩ := hbase 0
    by_cases hvi : v = xi
    · subst hvi; exact hxi_c.trans hxi_0.symm
    · by_cases hvk : v = xk
      · subst hvk; exact hxk_c.trans hxk_0.symm
      · by_cases hvj : v = xj
        · subst hvj; exact hxj_c.trans hxj_0.symm
        · exact (hoth_c v hvi hvk hvj).trans (hoth_0 v hvi hvk hvj).symm
  have hbranch_b : ∀ c : ZMod 2,
      ∃ M' : B2Dag n,
        M'.WF ∧
        M'.usedVars ⊆ S.1.usedVars \ ({xi, xk} : Finset (Fin n)) ∧
        (∀ x : Fin n → ZMod 2,
          (AffineEq.mk xi ∅ (b_a + 1)).Sat x → (AffineEq.mk xk {xj} c).Sat x →
          M'.eval x = S.1.eval x) ∧
        (84 : ℝ) / 5 ≤ ((S.1.gates.length : ℝ) - (M'.gates.length : ℝ)) +
          ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight (M'.varDeg v))) := by
    intro c
    obtain ⟨hWF_Mc, hused_Mc, heval_Mc, hlen_Mc, _, _, _, _, hw_Mc, hno_xk⟩ := hbase c
    obtain ⟨hm1, _⟩ := projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db c
      hG₁_mem hG₁_ne_D (hno_xk G₁ hG₁_mem hG₁_ne_D) hi1_1 hi2_1
    obtain ⟨hm2, hc2⟩ := projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db c
      hG₂_mem hG₂_ne_D (hno_xk G₂ hG₂_mem hG₂_ne_D) hi1_2 hi2_2
    have hu_ne : u₁ ≠ .gate D_b.id := hxor1.ne_inputs.symm
    have h1_lit : q11 = u₁ → (G₁.substGate D_b.id (.const (c + c_Db))).in1 = .lit u₁ n11 := by
      intro hq1; rw [GateNode.substGate, hi1_1, hq1]
      cases u₁ with
      | var _ => rfl
      | gate gid =>
          have hne : gid ≠ D_b.id := fun hc => hu_ne (congrArg BaseRef.gate hc)
          simp [Wire.substGate, hne]
    have h2_lit : q12 = u₁ → (G₁.substGate D_b.id (.const (c + c_Db))).in2 = .lit u₁ n12 := by
      intro hq2; rw [GateNode.substGate, hi2_1, hq2]
      cases u₁ with
      | var _ => rfl
      | gate gid =>
          have hne : gid ≠ D_b.id := fun hc => hu_ne (congrArg BaseRef.gate hc)
          simp [Wire.substGate, hne]
    have hcw1 := collapseConstWire_of_isXor2 (u := c + c_Db) hxor1 hi1_1 hi2_1
      (g' := G₁.substGate D_b.id (.const (c + c_Db))) rfl
      (fun hq => by simp [GateNode.substGate, hi1_1, hq, Wire.substGate, Wire.addConst])
      (fun hq => by simp [GateNode.substGate, hi2_1, hq, Wire.substGate, Wire.addConst])
      h1_lit h2_lit
    have hr_u1 : (G₁.substGate D_b.id (.const (c + c_Db))).reads u₁ = 1 := by
      rw [GateNode.reads_substGate G₁ D_b.id (.const (c + c_Db)) hu_ne]
      have hr1 : G₁.reads u₁ = 1 := by rw [hxor1.reads_eq u₁]; simp [hxor1.ne_inputs]
      have hw0 : (Wire.const (c + c_Db) : Wire n).reads u₁ = 0 := rfl
      rw [hr1, hw0, Nat.mul_zero, add_zero]
    have hnot_zc : ¬ ∃ z : Fin n, u₁ = .var z ∧ (M c).varDeg z = 1 := by
      rintro ⟨z, huz, hzd⟩
      exact hnot_z ⟨z, huz, (hM_deg_eq c z).symm.trans hzd⟩
    obtain ⟨M₂, hWF₂, heval₂, hused₂, hlen₂, hw₂⟩ :=
      twoConsumer_caseA_drop hWF_Mc hm1 hm2 hne12 hcw1.1 (hc2 hG₂_rD)
        (Or.inr ⟨(c + c_Db) + c₁_g, hcw1.2, by omega⟩) hnot_zc
    refine ⟨M₂, hWF₂, Finset.Subset.trans hused₂ hused_Mc,
      fun x hs1 hs2 => (heval₂ x).trans ((heval_Mc x hs2).trans (heval_b x hs1)), ?_⟩
    have hlen_tot : M₂.gates.length + 5 = S.1.gates.length := by omega
    have hcast : ((M₂.gates.length : ℝ) + 5) = (S.1.gates.length : ℝ) := by
      exact_mod_cast hlen_tot
    linarith
  let Sa := NormState.ofDag C_a hWF_a
  let Sb : ZMod 2 → NormState n := fun c =>
    NormState.ofDag (hbranch_b c).choose (hbranch_b c).choose_spec.1
  refine ⟨mkPlan_3way_ordered xi xk xj b_a 0 Sa Sb ((84 : ℝ) / 5) ((84 : ℝ) / 5), ?_⟩
  exact mkPlan_3way_ordered_valid S xi xk xj hik hij hkj b_a 0 Sa Sb
    ((84 : ℝ) / 5) ((84 : ℝ) / 5)
    hxi_used hxk_used hxj_used
    (Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_a)
    (fun x hs => (NormState.ofDag_eval _ _ x).trans (heval_a x hs))
    (fun c => Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
      (hbranch_b c).choose_spec.2.1)
    (fun c x hs1 hs2 => (NormState.ofDag_eval _ _ x).trans
      ((hbranch_b c).choose_spec.2.2.1 x hs1 hs2))
    (by norm_num) (by norm_num) (by norm_num)
    (normState_mu_drop_of_dag S hnt C_a hWF_a fun _ _ => hdrop_a)
    (normState_mu_drop_of_dag S hnt _ (hbranch_b 0).choose_spec.1
      fun _ _ => (hbranch_b 0).choose_spec.2.2.2)
    (fun c _ => normState_mu_drop_of_dag S hnt _ (hbranch_b c).choose_spec.1
      fun _ _ => (hbranch_b c).choose_spec.2.2.2)

theorem case5_2_2_d_m2_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    {xi xk xj : Fin n} (hik : xi ≠ xk) (hij : xi ≠ xj) (hkj : xk ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2) (hxj_deg2 : S.1.varDeg xj = 2) (hxk_deg1 : S.1.varDeg xk = 1)
    (b_a : ZMod 2)
    (C_a C_b : B2Dag n)
    (hWF_a : C_a.WF) (hused_a : C_a.usedVars ⊆ S.1.usedVars \ {xi})
    (heval_a : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b_a).Sat x → C_a.eval x = S.1.eval x)
    (hlen_a : C_a.gates.length + 3 = S.1.gates.length)
    (ha_xi0 : C_a.varDeg xi = 0) (ha_xj1 : C_a.varDeg xj = 1) (ha_xk2 : C_a.varDeg xk = 2)
    (ha_other : ∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → C_a.varDeg v = S.1.varDeg v)
    (ha_out_var0 : ∀ v : Fin n, C_a.out.reads (.var v) = 0)
    (hWF_b : C_b.WF) (hused_b : C_b.usedVars ⊆ S.1.usedVars \ {xi})
    (heval_b : ∀ x : Fin n → ZMod 2,
      (AffineEq.mk xi ∅ (b_a + 1)).Sat x → C_b.eval x = S.1.eval x)
    (hlen_b : C_b.gates.length + 2 = S.1.gates.length)
    (hb_xi0 : C_b.varDeg xi = 0) (hb_xk1 : C_b.varDeg xk = 1) (hb_xj2 : C_b.varDeg xj = 2)
    (hb_other : ∀ v : Fin n, v ≠ xi → v ≠ xk → v ≠ xj → C_b.varDeg v = S.1.varDeg v)
    (hb_out_xk0 : C_b.out.reads (.var xk) = 0)
    {D_b : GateNode n} (hDb_mem : D_b ∈ C_b.gates)
    {c_Db : ZMod 2} (hxorDb : IsXor2Gate D_b (.var xj) (.var xk) c_Db)
    {H₁_b H₂_b : GateNode n} (hH₁_mem : H₁_b ∈ C_b.gates) (hH₂_mem : H₂_b ∈ C_b.gates)
    (hne12 : H₁_b.id ≠ H₂_b.id) (hH₁_ne_D : H₁_b.id ≠ D_b.id) (hH₂_ne_D : H₂_b.id ≠ D_b.id)
    (hH₁_rD : 1 ≤ H₁_b.reads (.gate D_b.id)) (hH₂_rD : 1 ≤ H₂_b.reads (.gate D_b.id))
    {q11 q12 q21 q22 : BaseRef n} {n11 n12 n21 n22 : ZMod 2}
    (hi1_1 : H₁_b.in1 = .lit q11 n11) (hi2_1 : H₁_b.in2 = .lit q12 n12)
    (hi1_2 : H₂_b.in1 = .lit q21 n21) (hi2_2 : H₂_b.in2 = .lit q22 n22)
    {u₁ u₂ : BaseRef n}
    (hclass1 :
      (∃ c₁_b : ZMod 2, IsXor2Gate H₁_b (.gate D_b.id) u₁ c₁_b ∧
        (∀ z₁ : Fin n, u₁ = .var z₁ → z₁ ≠ xk →
          ∃ H₁_a ∈ C_a.gates, H₁_a.id = H₁_b.id ∧
            ∃ c₁_a : ZMod 2, IsXor2Gate H₁_a (.var xk) (.var z₁) c₁_a)) ∨
      (∃ a₁ b₁_g c₁_g : ZMod 2, IsAnd2Gate H₁_b (.gate D_b.id) u₁ a₁ b₁_g c₁_g))
    (hclass2 :
      (∃ c₂_b : ZMod 2, IsXor2Gate H₂_b (.gate D_b.id) u₂ c₂_b ∧
        (∀ z₂ : Fin n, u₂ = .var z₂ → z₂ ≠ xk →
          ∃ H₂_a ∈ C_a.gates, H₂_a.id = H₂_b.id ∧
            ∃ c₂_a : ZMod 2, IsXor2Gate H₂_a (.var xk) (.var z₂) c₂_a)) ∨
      (∃ a₂ b₂_g c₂_g : ZMod 2, IsAnd2Gate H₂_b (.gate D_b.id) u₂ a₂ b₂_g c₂_g)) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  have hw_S_Ca :
      (Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v)) = 6 := by
    rw [← Finset.sum_sub_distrib]
    have h1 := (Finset.add_sum_erase Finset.univ
      (fun v => B2Dag.varWeight (S.1.varDeg v) - B2Dag.varWeight (C_a.varDeg v))
      (Finset.mem_univ xi)).symm
    have hxk_er1 : xk ∈ Finset.univ.erase xi :=
      Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ xk⟩
    have h2 := (Finset.add_sum_erase (Finset.univ.erase xi)
      (fun v => B2Dag.varWeight (S.1.varDeg v) - B2Dag.varWeight (C_a.varDeg v))
      hxk_er1).symm
    have hxj_er2 : xj ∈ (Finset.univ.erase xi).erase xk :=
      Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ xj⟩⟩
    have h3 := (Finset.add_sum_erase ((Finset.univ.erase xi).erase xk)
      (fun v => B2Dag.varWeight (S.1.varDeg v) - B2Dag.varWeight (C_a.varDeg v))
      hxj_er2).symm
    rw [h1, h2, h3]
    have hrest0 : ((((Finset.univ.erase xi).erase xk).erase xj).sum fun v =>
        B2Dag.varWeight (S.1.varDeg v) - B2Dag.varWeight (C_a.varDeg v)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      obtain ⟨hvj, hvk, hvi⟩ := by
        simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using hv
      rw [ha_other v hvi hvk hvj, sub_self]
    rw [hrest0, add_zero, hxi_deg2, ha_xi0, hxk_deg1, ha_xk2, hxj_deg2, ha_xj1]
    simp [B2Dag.varWeight]
  have hdrop_a : (9 : ℝ) ≤ ((S.1.gates.length : ℝ) - (C_a.gates.length : ℝ)) +
      ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v))) := by
    have hcast : ((C_a.gates.length : ℝ) + 3) = (S.1.gates.length : ℝ) := by
      exact_mod_cast hlen_a
    linarith
  rcases hclass1 with ⟨c₁_b, hxor1_b, hlift1_a⟩ | ⟨a₁, b₁_g, c₁_g, hand1⟩
  · rcases hclass2 with ⟨c₂_b, hxor2_b, hlift2_a⟩ | ⟨a₂, b₂_g, c₂_g, hand2⟩
    · -- Both `H₁_b` and `H₂_b` are `XOR` consumers!
      let M₀ := projectOneVarXorOntoHub C_b xj xk D_b.id c_Db 0
      by_cases hex1 : ∃ z : Fin n, u₁ = .var z ∧ M₀.varDeg z = 1
      · by_cases hex2 : ∃ z : Fin n, u₂ = .var z ∧ M₀.varDeg z = 1
        · -- Piece 4: 6-way cascade (`z₁ ← xk ⊕ b₁`, `z₂ ← xk ⊕ b₂` on `C_a`; `xk ← xj ⊕ c` on `C_b`)
          obtain ⟨z₁, hu₁_z, hz₁_M0⟩ := hex1
          obtain ⟨z₂, hu₂_z, hz₂_M0⟩ := hex2
          have hxi_used : xi ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
          have hxj_used : xj ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
          have hxk_used : xk ∈ S.1.usedVars := S.1.mem_usedVars_of_pos_varDeg (by omega)
          have hbase := fun c => cb_to_cb2_base_spec hik hij hkj hxi_deg2 hxj_deg2 hxk_deg1
            hWF_b hused_b hlen_b hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0 hDb_mem hxorDb c
          obtain ⟨hWF_M0, hused_M0, _, _, hM0_xi0, hM0_xk0, hM0_xj1, hM0_other, _, hno_xk⟩ :=
            hbase 0
          change M₀.WF at hWF_M0
          change M₀.usedVars ⊆ S.1.usedVars \ ({xi, xk} : Finset (Fin n)) at hused_M0
          change M₀.varDeg xi = 0 at hM0_xi0
          change M₀.varDeg xk = 0 at hM0_xk0
          change M₀.varDeg xj = 1 at hM0_xj1
          have hiz1 : xi ≠ z₁ := fun hc => by subst hc; omega
          have hiz2 : xi ≠ z₂ := fun hc => by subst hc; omega
          have hz1k : z₁ ≠ xk := fun hc => by subst hc; omega
          have hz2k : z₂ ≠ xk := fun hc => by subst hc; omega
          have hz₁_used : z₁ ∈ S.1.usedVars :=
            (Finset.mem_sdiff.mp (hused_M0 (M₀.mem_usedVars_of_pos_varDeg (by omega)))).1
          have hz₂_used : z₂ ∈ S.1.usedVars :=
            (Finset.mem_sdiff.mp (hused_M0 (M₀.mem_usedVars_of_pos_varDeg (by omega)))).1
          have hz12 : z₁ ≠ z₂ := by
            intro hsame; subst hsame
            obtain ⟨hm1, _⟩ := projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db 0
              hH₁_mem hH₁_ne_D (hno_xk H₁_b hH₁_mem hH₁_ne_D) hi1_1 hi2_1
            obtain ⟨hm2, _⟩ := projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db 0
              hH₂_mem hH₂_ne_D (hno_xk H₂_b hH₂_mem hH₂_ne_D) hi1_2 hi2_2
            have hne_z_D : (BaseRef.var z₁ : BaseRef n) ≠ .gate D_b.id := by intro hc; cases hc
            have hr1 : (H₁_b.substGate D_b.id (.const (0 + c_Db))).reads (.var z₁) = 1 := by
              rw [GateNode.reads_substGate H₁_b D_b.id (.const (0 + c_Db)) hne_z_D]
              have h1 : H₁_b.reads (.var z₁) = 1 := by
                rw [hxor1_b.reads_eq (.var z₁), hu₁_z]; simp
              have hw0 : (Wire.const (0 + c_Db) : Wire n).reads (.var z₁) = 0 := rfl
              rw [h1, hw0, Nat.mul_zero, add_zero]
            have hr2 : (H₂_b.substGate D_b.id (.const (0 + c_Db))).reads (.var z₁) = 1 := by
              rw [GateNode.reads_substGate H₂_b D_b.id (.const (0 + c_Db)) hne_z_D]
              have h2 : H₂_b.reads (.var z₁) = 1 := by
                rw [hxor2_b.reads_eq (.var z₁), hu₂_z]; simp
              have hw0 : (Wire.const (0 + c_Db) : Wire n).reads (.var z₁) = 0 := rfl
              rw [h2, hw0, Nat.mul_zero, add_zero]
            have hle := two_gates_reads_le_varDeg hWF_M0 hm1 hm2 hne12 z₁
            omega
          have hCa_eq_M0 : ∀ v : Fin n, v ≠ xk → C_a.varDeg v = M₀.varDeg v := by
            intro v hvk
            by_cases hvi : v = xi
            · subst hvi; exact ha_xi0.trans hM0_xi0.symm
            · by_cases hvj : v = xj
              · subst hvj; exact ha_xj1.trans hM0_xj1.symm
              · exact (ha_other v hvi hvk hvj).trans (hM0_other v hvi hvk hvj).symm
          have ha_z1_1 : C_a.varDeg z₁ = 1 := (hCa_eq_M0 z₁ hz1k).trans hz₁_M0
          have ha_z2_1 : C_a.varDeg z₂ = 1 := (hCa_eq_M0 z₂ hz2k).trans hz₂_M0
          obtain ⟨H₁_a, hH₁_a_m, hH₁_a_id, c₁_a, hxor1_a⟩ := hlift1_a z₁ hu₁_z hz1k
          obtain ⟨H₂_a, hH₂_a_m, hH₂_a_id, c₂_a, hxor2_a⟩ := hlift2_a z₂ hu₂_z hz2k
          -- Branch `a`: `C_a → C_a1 b₁ → C_a2 b₁ b₂` (`143 / 5`)
          have hbranch_a : ∀ b₁ b₂ : ZMod 2,
              ∃ A₂ : B2Dag n,
                A₂.WF ∧
                A₂.usedVars ⊆ S.1.usedVars \ ({xi, z₁, z₂} : Finset (Fin n)) ∧
                (∀ x : Fin n → ZMod 2,
                  (AffineEq.mk xi ∅ b_a).Sat x →
                  (AffineEq.mk z₁ {xk} b₁).Sat x →
                  (AffineEq.mk z₂ {xk} b₂).Sat x →
                  A₂.eval x = S.1.eval x) ∧
                (143 : ℝ) / 5 ≤ ((S.1.gates.length : ℝ) - (A₂.gates.length : ℝ)) +
                  ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
                    (Finset.univ.sum fun v => B2Dag.varWeight (A₂.varDeg v))) := by
            intro b₁ b₂
            obtain ⟨hWF_a1, hused_a1, hout_a1, heval_a1, hlen_a1, ha1_z1_0, ha1_xk_add,
              ha1_other, hsurv_a1⟩ :=
              projectOneVarXorOntoHub_spec hWF_a (ha_out_var0 z₁) hz1k ha_z1_1
                hH₁_a_m hxor1_a b₁
            let A₁ := projectOneVarXorOntoHub C_a xk z₁ H₁_a.id c₁_a b₁
            change A₁.WF at hWF_a1
            have ha1_xk1 : A₁.varDeg xk = 1 := by
              change A₁.varDeg xk + 1 = C_a.varDeg xk at ha1_xk_add; omega
            have ha1_z2_1 : A₁.varDeg z₂ = 1 :=
              (ha1_other z₂ hz12.symm hz2k).trans ha_z2_1
            have hH₂_ne_H₁a : H₂_a.id ≠ H₁_a.id := by
              rw [hH₁_a_id, hH₂_a_id]; exact hne12.symm
            have hH₂_z1_0 : H₂_a.reads (.var z₁) = 0 := by
              rw [hxor2_a.reads_eq (.var z₁)]
              have h1 : (BaseRef.var xk : BaseRef n) ≠ .var z₁ := fun hc => by
                injection hc with hc'; exact hz1k hc'.symm
              have h2 : (BaseRef.var z₂ : BaseRef n) ≠ .var z₁ := fun hc => by
                injection hc with hc'; exact hz12 hc'.symm
              simp [h1, h2]
            have hH₂_H₁_0 : H₂_a.reads (.gate H₁_a.id) = 0 := by
              rw [hxor2_a.reads_eq (.gate H₁_a.id)]; rfl
            have hH₂_in_A₁ : H₂_a ∈ A₁.gates :=
              hsurv_a1 H₂_a hH₂_a_m hH₂_ne_H₁a hH₂_z1_0 hH₂_H₁_0
            have hout_a1_z2 : A₁.out.reads (.var z₂) = 0 :=
              (hout_a1 z₂).trans (ha_out_var0 z₂)
            obtain ⟨hWF_a2, hused_a2_0, _, heval_a2, hlen_a2, ha2_z2_0, ha2_xk_add,
              ha2_other, _⟩ :=
              projectOneVarXorOntoHub_spec hWF_a1 hout_a1_z2 hz2k ha1_z2_1
                hH₂_in_A₁ hxor2_a b₂
            let A₂ := projectOneVarXorOntoHub A₁ xk z₂ H₂_a.id c₂_a b₂
            change A₂.WF at hWF_a2
            have ha2_xk0 : A₂.varDeg xk = 0 := by
              change A₂.varDeg xk + 1 = A₁.varDeg xk at ha2_xk_add; omega
            have hused_A₂ : A₂.usedVars ⊆ S.1.usedVars \ ({xi, z₁, z₂} : Finset (Fin n)) := by
              intro v hv
              rcases Finset.mem_union.mp (hused_a2_0 hv) with h1 | h2
              · obtain ⟨hv_a1, hv_ne_z2⟩ := Finset.mem_sdiff.mp h1
                rw [Finset.mem_singleton] at hv_ne_z2
                rcases Finset.mem_union.mp (hused_a1 hv_a1) with h11 | h12
                · obtain ⟨hv_a, hv_ne_z1⟩ := Finset.mem_sdiff.mp h11
                  obtain ⟨hv_S, hv_ne_xi⟩ := Finset.mem_sdiff.mp (hused_a hv_a)
                  rw [Finset.mem_singleton] at hv_ne_z1 hv_ne_xi
                  refine Finset.mem_sdiff.mpr ⟨hv_S, ?_⟩
                  simp [hv_ne_xi, hv_ne_z1, hv_ne_z2]
                · rcases Finset.mem_singleton.mp h12 with rfl
                  refine Finset.mem_sdiff.mpr ⟨hxk_used, ?_⟩
                  simp [hik.symm, hz1k.symm, hz2k.symm]
              · rcases Finset.mem_singleton.mp h2 with rfl
                refine Finset.mem_sdiff.mpr ⟨hxk_used, ?_⟩
                simp [hik.symm, hz1k.symm, hz2k.symm]
            have hw_Ca_A1 :
                (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v)) -
                  (Finset.univ.sum fun v => B2Dag.varWeight (A₁.varDeg v)) = 6 := by
              rw [← Finset.sum_sub_distrib]
              have h1 := (Finset.add_sum_erase Finset.univ
                (fun v => B2Dag.varWeight (C_a.varDeg v) - B2Dag.varWeight (A₁.varDeg v))
                (Finset.mem_univ z₁)).symm
              have hxk_er : xk ∈ Finset.univ.erase z₁ :=
                Finset.mem_erase.mpr ⟨hz1k.symm, Finset.mem_univ xk⟩
              have h2 := (Finset.add_sum_erase (Finset.univ.erase z₁)
                (fun v => B2Dag.varWeight (C_a.varDeg v) - B2Dag.varWeight (A₁.varDeg v))
                hxk_er).symm
              rw [h1, h2]
              have hrest0 : (((Finset.univ.erase z₁).erase xk).sum fun v =>
                  B2Dag.varWeight (C_a.varDeg v) - B2Dag.varWeight (A₁.varDeg v)) = 0 := by
                refine Finset.sum_eq_zero fun v hv => ?_
                obtain ⟨hvk, hvz1⟩ := by
                  simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using hv
                rw [ha1_other v hvz1 hvk, sub_self]
              rw [hrest0, add_zero, ha_z1_1, ha1_z1_0, ha_xk2, ha1_xk1]
              simp [B2Dag.varWeight]
            have hw_A1_A2 :
                (Finset.univ.sum fun v => B2Dag.varWeight (A₁.varDeg v)) -
                  (Finset.univ.sum fun v => B2Dag.varWeight (A₂.varDeg v)) = (58 : ℝ) / 5 := by
              rw [← Finset.sum_sub_distrib]
              have h1 := (Finset.add_sum_erase Finset.univ
                (fun v => B2Dag.varWeight (A₁.varDeg v) - B2Dag.varWeight (A₂.varDeg v))
                (Finset.mem_univ z₂)).symm
              have hxk_er : xk ∈ Finset.univ.erase z₂ :=
                Finset.mem_erase.mpr ⟨hz2k.symm, Finset.mem_univ xk⟩
              have h2 := (Finset.add_sum_erase (Finset.univ.erase z₂)
                (fun v => B2Dag.varWeight (A₁.varDeg v) - B2Dag.varWeight (A₂.varDeg v))
                hxk_er).symm
              rw [h1, h2]
              have hrest0 : (((Finset.univ.erase z₂).erase xk).sum fun v =>
                  B2Dag.varWeight (A₁.varDeg v) - B2Dag.varWeight (A₂.varDeg v)) = 0 := by
                refine Finset.sum_eq_zero fun v hv => ?_
                obtain ⟨hvk, hvz2⟩ := by
                  simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using hv
                rw [ha2_other v hvz2 hvk, sub_self]
              rw [hrest0, add_zero, ha1_z2_1, ha2_z2_0, ha1_xk1, ha2_xk0]
              simp [B2Dag.varWeight]
              norm_num
            refine ⟨A₂, hWF_a2, hused_A₂,
              fun x hs0 hs1 hs2 =>
                (heval_a2 x hs2).trans ((heval_a1 x hs1).trans (heval_a x hs0)), ?_⟩
            change A₁.gates.length + 1 = C_a.gates.length at hlen_a1
            change A₂.gates.length + 1 = A₁.gates.length at hlen_a2
            have hlen_tot : A₂.gates.length + 5 = S.1.gates.length := by omega
            have hcast : ((A₂.gates.length : ℝ) + 5) = (S.1.gates.length : ℝ) := by
              exact_mod_cast hlen_tot
            linarith
          -- Branch `b`: `C_b → M c → foldConstUncond_spec {H₁_b.id, H₂_b.id}` (`83 / 5`)
          have hbranch_b : ∀ c : ZMod 2,
              ∃ M' : B2Dag n,
                M'.WF ∧
                M'.usedVars ⊆ S.1.usedVars \ ({xi, xk} : Finset (Fin n)) ∧
                (∀ x : Fin n → ZMod 2,
                  (AffineEq.mk xi ∅ (b_a + 1)).Sat x → (AffineEq.mk xk {xj} c).Sat x →
                  M'.eval x = S.1.eval x) ∧
                (83 : ℝ) / 5 ≤ ((S.1.gates.length : ℝ) - (M'.gates.length : ℝ)) +
                  ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
                    (Finset.univ.sum fun v => B2Dag.varWeight (M'.varDeg v))) := by
            intro c
            obtain ⟨hWF_Mc, hused_Mc, heval_Mc, hlen_Mc, _, _, _, _, hw_Mc, hno_xkc⟩ := hbase c
            let Mc := projectOneVarXorOntoHub C_b xj xk D_b.id c_Db c
            change Mc.gates.length + 3 = S.1.gates.length at hlen_Mc
            obtain ⟨hm1, hc1⟩ := projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db c
              hH₁_mem hH₁_ne_D (hno_xkc H₁_b hH₁_mem hH₁_ne_D) hi1_1 hi2_1
            obtain ⟨hm2, hc2⟩ := projectOneVarXorOntoHub_consumer_mem hWF_b hkj c_Db c
              hH₂_mem hH₂_ne_D (hno_xkc H₂_b hH₂_mem hH₂_ne_D) hi1_2 hi2_2
            let K₂ : Finset ℕ := {H₁_b.id, H₂_b.id}
            have hK₂_card : K₂.card = 2 := Finset.card_pair hne12
            have hK₂_sub : K₂ ⊆ gateIds Mc.gates := by
              intro gid hgid
              rcases Finset.mem_insert.mp hgid with rfl | h2
              · exact mem_gateIds_iff.mpr ⟨_, hm1, rfl⟩
              · rcases Finset.mem_singleton.mp h2 with rfl
                exact mem_gateIds_iff.mpr ⟨_, hm2, rfl⟩
            have hK₂_const : ∀ g' ∈ Mc.gates, g'.id ∈ K₂ → hasConstInput g' := by
              intro g' hg'_m hg'_in
              rcases Finset.mem_insert.mp hg'_in with h1 | h2
              · have hgeq := eq_of_mem_of_id_eq hWF_Mc.1 hg'_m hm1 h1
                rw [hgeq]; exact hc1 hH₁_rD
              · have h2' := Finset.mem_singleton.mp h2
                have hgeq := eq_of_mem_of_id_eq hWF_Mc.1 hg'_m hm2 h2'
                rw [hgeq]; exact hc2 hH₂_rD
            obtain ⟨M₂, hWF₂, heval₂, hused₂, hlen₂, hw₂, _⟩ :=
              foldConstUncond_spec K₂ Mc hWF_Mc hK₂_sub hK₂_const
            refine ⟨M₂, hWF₂, Finset.Subset.trans hused₂ hused_Mc,
              fun x hs1 hs2 => (heval₂ x).trans ((heval_Mc x hs2).trans (heval_b x hs1)), ?_⟩
            rw [hK₂_card] at hlen₂ hw₂
            have hlen_tot : M₂.gates.length + 5 = S.1.gates.length := by omega
            have hcast : ((M₂.gates.length : ℝ) + 5) = (S.1.gates.length : ℝ) := by
              exact_mod_cast hlen_tot
            norm_num at hw₂
            linarith
          let Sa : ZMod 2 → ZMod 2 → NormState n := fun b₁ b₂ =>
            NormState.ofDag (hbranch_a b₁ b₂).choose (hbranch_a b₁ b₂).choose_spec.1
          let Sb : ZMod 2 → NormState n := fun c =>
            NormState.ofDag (hbranch_b c).choose (hbranch_b c).choose_spec.1
          refine ⟨mkPlan_6way_ordered xi xk xj z₁ z₂ b_a Sa Sb, ?_⟩
          exact mkPlan_6way_ordered_valid S xi xk xj z₁ z₂ hik hij hkj hiz1 hiz2
            hz1k hz2k hz12 b_a Sa Sb
            hxi_used hxk_used hxj_used hz₁_used hz₂_used
            (fun b₁ b₂ => Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
              (hbranch_a b₁ b₂).choose_spec.2.1)
            (fun b₁ b₂ x hs0 hs1 hs2 => (NormState.ofDag_eval _ _ x).trans
              ((hbranch_a b₁ b₂).choose_spec.2.2.1 x hs0 hs1 hs2))
            (fun c => Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
              (hbranch_b c).choose_spec.2.1)
            (fun c x hs1 hs2 => (NormState.ofDag_eval _ _ x).trans
              ((hbranch_b c).choose_spec.2.2.1 x hs1 hs2))
            (fun b₁ b₂ => normState_mu_drop_of_dag S hnt _
              (hbranch_a b₁ b₂).choose_spec.1 fun _ _ => (hbranch_a b₁ b₂).choose_spec.2.2.2)
            (fun c => normState_mu_drop_of_dag S hnt _
              (hbranch_b c).choose_spec.1 fun _ _ => (hbranch_b c).choose_spec.2.2.2)
        · exact xorNonOneVar_plan_of_pair S hnt hik hij hkj hxi_deg2 hxj_deg2 hxk_deg1
            b_a C_a C_b hWF_a hused_a heval_a hdrop_a hWF_b hused_b heval_b hlen_b
            hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0 hDb_mem hxorDb
            hH₂_mem hH₁_mem hne12.symm hH₂_ne_D hH₁_ne_D hH₁_rD
            hi1_2 hi2_2 hi1_1 hi2_1 hxor2_b hex2
      · exact xorNonOneVar_plan_of_pair S hnt hik hij hkj hxi_deg2 hxj_deg2 hxk_deg1
          b_a C_a C_b hWF_a hused_a heval_a hdrop_a hWF_b hused_b heval_b hlen_b
          hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0 hDb_mem hxorDb
          hH₁_mem hH₂_mem hne12 hH₁_ne_D hH₂_ne_D hH₂_rD
          hi1_1 hi2_1 hi1_2 hi2_2 hxor1_b hex1
    · exact andConsumer_plan_of_pair S hnt hik hij hkj hxi_deg2 hxj_deg2 hxk_deg1
        b_a C_a C_b hWF_a hused_a heval_a hdrop_a hWF_b hused_b heval_b hlen_b
        hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0 hDb_mem hxorDb
        hH₂_mem hH₁_mem hne12.symm hH₂_ne_D hH₁_ne_D hH₁_rD
        hi1_2 hi2_2 hi1_1 hi2_1 hand2
  · exact andConsumer_plan_of_pair S hnt hik hij hkj hxi_deg2 hxj_deg2 hxk_deg1
      b_a C_a C_b hWF_a hused_a heval_a hdrop_a hWF_b hused_b heval_b hlen_b
      hb_xi0 hb_xk1 hb_xj2 hb_other hb_out_xk0 hDb_mem hxorDb
      hH₁_mem hH₂_mem hne12 hH₁_ne_D hH₂_ne_D hH₂_rD
      hi1_1 hi2_1 hi1_2 hi2_2 hand1

end TruthMines.Results.B2AffineCorrelation26n
