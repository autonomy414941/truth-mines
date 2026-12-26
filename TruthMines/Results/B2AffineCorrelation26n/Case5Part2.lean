module

public import TruthMines.Results.B2AffineCorrelation26n.Case4Splitting
public import TruthMines.Results.B2AffineCorrelation26n.Case5Part1

/-!
# Case 5.2.2 (`AND`-Gate Fed by Two `2`-Variables with Distinct `XOR` Co-Readers)

This file completes the pure-affine splitting case analysis for normalized `B₂`-DAGs by proving
`case5_2_2_plan`: when `A = (x_i ⊕ a_A)(x_j ⊕ b_A) ⊕ c_A` reads two distinct `2`-variables
`x_i ≠ x_j` whose second readers `B` (for `x_i`) and `Cp` (for `x_j`) are distinct (`B.id ≠ Cp.id`)
and are both `XOR`-gates (`B = x_i ⊕ r_B ⊕ c_B`, `Cp = x_j ⊕ r_{Cp} ⊕ c_{Cp}`), there always
exists a `SplitPlan` achieving the certified `(43/5)`-per-codimension potential drop (`Subcases
5.2.2(a)–5.2.2(d)`, including all topological collisions among `A`, `B`, `Cp`, `D`, and `D`'s
consumers).
-/

@[expose] public section

namespace TruthMines.Results.B2AffineCorrelation26n

/-! ### Unconditional Finite-Set Constant-Input Folding & Reusable Helpers -/

/-- Iterating `foldGate_collapseConstWire_spec` over any subset `K ⊆ gateIds M.gates` of
constant-input gates unconditionally deletes `K.card` gates, loses at most `(1/5) * K.card` in
total `varWeight` (with no inter-gate chain restriction), and preserves `hasConstInput` on every
surviving gate outside `K`. -/
lemma foldConstUncond_spec {n : ℕ} (K : Finset ℕ) :
    ∀ (M : B2Dag n),
      M.WF →
      K ⊆ gateIds M.gates →
      (∀ g ∈ M.gates, g.id ∈ K → hasConstInput g) →
      ∃ M' : B2Dag n,
        M'.WF ∧
        (∀ x : Fin n → ZMod 2, M'.eval x = M.eval x) ∧
        M'.usedVars ⊆ M.usedVars ∧
        M'.gates.length + K.card = M.gates.length ∧
        -(1 : ℝ) / 5 * (K.card : ℝ) ≤
          (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight (M'.varDeg v)) ∧
        (∀ {H : GateNode n}, H ∈ M.gates → H.id ∉ K → hasConstInput H →
          ∃ H' ∈ M'.gates, H'.id = H.id ∧ hasConstInput H') := by
  induction K using Finset.induction_on with
  | empty =>
      intro M hWF _ _
      refine ⟨M, hWF, fun _ => rfl, Finset.Subset.refl _, by simp, by simp, ?_⟩
      intro H hH _ hHc
      exact ⟨H, hH, rfl, hHc⟩
  | @insert gid K' hnotMem ih =>
      intro M hWF hsub hconst
      have hgid_mem : gid ∈ gateIds M.gates := hsub (Finset.mem_insert_self gid K')
      obtain ⟨G, hG_mem, hG_id⟩ := mem_gateIds_iff.mp hgid_mem
      have hG_const : hasConstInput G := hconst G hG_mem (hG_id ▸ Finset.mem_insert_self gid K')
      let M₁ := M.foldGate G.id (collapseConstWire G)
      obtain ⟨hWF₁, heval₁, hused₁, hlen₁, hw₁, hpres₁⟩ :=
        foldGate_collapseConstWire_spec hWF hG_mem hG_const
      have hK'_sub₁ : K' ⊆ gateIds M₁.gates := by
        intro kid hkid
        have hne : kid ≠ G.id := by rintro rfl; rw [hG_id] at hkid; exact hnotMem hkid
        have hkid_M : kid ∈ gateIds M.gates := hsub (Finset.mem_insert_of_mem hkid)
        change kid ∈ gateIds (foldGateList G.id (collapseConstWire G) M.gates)
        rw [gateIds_foldGateList G.id (collapseConstWire G) hWF.1]
        exact Finset.mem_erase.mpr ⟨hne, hkid_M⟩
      have hK'_const₁ : ∀ g₁ ∈ M₁.gates, g₁.id ∈ K' → hasConstInput g₁ := by
        intro g₁ hg₁ hgid₁
        obtain ⟨g, hg_mem, _, rfl⟩ := mem_foldGateList_inv hWF.1 hg₁
        have hg_in : g.id ∈ insert gid K' := Finset.mem_insert_of_mem hgid₁
        exact hasConstInput_substGate G.id (collapseConstWire G) (hconst g hg_mem hg_in)
      obtain ⟨M', hWF', heval', hused', hlen', hw', hpres'⟩ :=
        ih M₁ hWF₁ hK'_sub₁ hK'_const₁
      refine ⟨M', hWF', fun x => (heval' x).trans (heval₁ x),
        Finset.Subset.trans hused' hused₁, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnotMem]
        change M₁.gates.length + 1 = M.gates.length at hlen₁
        omega
      · rw [Finset.card_insert_of_notMem hnotMem, Nat.cast_add, Nat.cast_one]
        linarith
      · intro H hH_mem hH_not hH_const
        have hne_G : H.id ≠ G.id := fun hc =>
          hH_not (hc.trans hG_id ▸ Finset.mem_insert_self gid K')
        have hnot_K' : H.id ∉ K' := fun hk => hH_not (Finset.mem_insert_of_mem hk)
        obtain ⟨H₁, hH₁_mem, hH₁_id, hH₁_const⟩ := hpres₁ hH_mem hne_G hH_const
        obtain ⟨H', hH'_mem, hH'_id, hH'_const⟩ :=
          hpres' hH₁_mem (hH₁_id ▸ hnot_K') hH₁_const
        exact ⟨H', hH'_mem, hH'_id.trans hH₁_id, hH'_const⟩

/-- Reusable low-branch bit-fixing bound: fixing any `2`-variable `u ← b` when
`¬ IsCase0 C ∧ ¬ IsCase1 C ∧ ¬ IsCase3 C` and folding `C.readersOf (.var u)` drops `μ` by at
least `40/5 = 8`. -/
lemma lowBranch_bitFix_drop {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    (hnot0 : ¬ IsCase0 C) (hnot1 : ¬ IsCase1 C) (hnot3 : ¬ IsCase3 C)
    {u : Fin n} (hu_deg2 : C.varDeg u = 2) (b : ZMod 2) :
    let D := foldConstSet (C.readersOf (.var u)) (C.substAffine ⟨u, ∅, b⟩)
    D.WF ∧
    D.usedVars ⊆ C.usedVars \ {u} ∧
    (∀ x : Fin n → ZMod 2, (AffineEq.mk u ∅ b).Sat x → D.eval x = C.eval x) ∧
    (D.isNontrivial = true →
      (40 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D.gates.length : ℝ)) +
        ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)))) := by
  let K := C.readersOf (.var u)
  let C₁ := C.substAffine ⟨u, ∅, b⟩
  obtain ⟨hWF₁, _, hids₁, hlen₁, hu0₁, hv_other₁, _, _, hconst₁, hnoChain₁⟩ :=
    substBit_props hWF hnorm u b
  have hK_sub₁ : K ⊆ gateIds C₁.gates :=
    hids₁.symm ▸ C.readersOf_subset_gateIds (.var u)
  have hK_card : K.card = 2 :=
    (C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.var u)).trans hu_deg2
  obtain ⟨hWF_D, heval_D, hused_D, hlen_D, hdeg0_D, hsafe_D, _⟩ :=
    foldConstSet_spec K C₁ hWF₁ hK_sub₁ hconst₁ hnoChain₁
  have hused_C₁ : C₁.usedVars ⊆ C.usedVars \ {u} := by
    have h := C.substAffine_usedVars_subset (eq := ⟨u, ∅, b⟩) (Finset.notMem_empty u)
    simpa using h
  refine ⟨hWF_D, Finset.Subset.trans hused_D hused_C₁,
    fun x hsat => (heval_D x).trans (C.substAffine_eval hWF ⟨u, ∅, b⟩ hsat),
    fun _ => ?_⟩
  have hlen_tot : (foldConstSet K C₁).gates.length + 2 = C.gates.length := by
    have hl₁ : C₁.gates.length = C.gates.length := hlen₁
    omega
  have hgate_drop : (2 : ℝ) = (C.gates.length : ℝ) - ((foldConstSet K C₁).gates.length : ℝ) := by
    have hcast : ((foldConstSet K C₁).gates.length : ℝ) + 2 = (C.gates.length : ℝ) := by
      exact_mod_cast hlen_tot
    linarith
  have hU_empty : unsafeConstGates K C₁ = ∅ :=
    unsafeConstGates_readersOf_var_empty hWF hnorm hnot0 hnot1 hnot3 u b
  have hw := foldConstSet_weight_drop K C₁ hWF₁ hK_sub₁ hconst₁ hnoChain₁
  rw [hU_empty, Finset.card_empty, Nat.cast_zero, mul_zero] at hw
  have hw_C_C₁ :
      (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (C₁.varDeg v)) = 6 := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have h1 : B2Dag.varWeight (C.varDeg u) - B2Dag.varWeight (C₁.varDeg u) = 6 := by
      rw [hu_deg2, hu0₁]; simp [B2Dag.varWeight]
    have h2 : ((Finset.univ.erase u).sum fun v =>
        B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C₁.varDeg v)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [hv_other₁ v (Finset.mem_erase.mp hv).1, sub_self]
    linarith
  linarith

/-- Under `¬ IsCase0 C ∧ ¬ IsCase3 C`, any `XOR`-gate `G ∈ C.gates` whose two inputs both lie in
`T_{1-⊕}(C)` must be an exclusive gate (`C.isExclGate G.id = true`), hence satisfies
`C.out.reads (.gate G.id) = 0` and `C.outdeg (.gate G.id) = 1`. -/
lemma xorGate_isExcl_of_exclTrees {n : ℕ} {C : B2Dag n}
    (hnorm : C.normStep = none)
    (hnot0 : ¬ IsCase0 C) (hnot3 : ¬ IsCase3 C)
    {G : GateNode n} (hG_mem : G ∈ C.gates)
    {r₁ r₂ : BaseRef n} {cG : ZMod 2} (hxorG : IsXor2Gate G r₁ r₂ cG)
    (ht1 : (exclTreeOfRef C.isExclGate C.gates r₁).isSome)
    (ht2 : (exclTreeOfRef C.isExclGate C.gates r₂).isSome) :
    C.isExclGate G.id = true ∧
    C.out.reads (.gate G.id) = 0 ∧
    C.outdeg (.gate G.id) = 1 := by
  obtain ⟨q₁, n₁, q₂, n₂, hi1, hi2, hne_q, hreadsG⟩ := C.gate_lit_inputs_of_norm hnorm hG_mem
  have hcl : ∃ c' : ZMod 2,
      classifyGate G = .xor2 r₁ r₂ c' ∨ classifyGate G = .xor2 r₂ r₁ c' := by
    rcases C.gate_xor2_or_and2_of_norm hnorm hG_mem with
      ⟨p₁, p₂, cg, hclG⟩ | ⟨p₁, p₂, ag, bg, cg, hclG⟩
    · refine ⟨cg, ?_⟩
      have hx := isXor2Gate_of_classify hclG
      have hr1_le : G.reads r₁ ≤ 1 := by
        rw [hreadsG r₁]; split_ifs with h1 h2
        · exfalso; exact hne_q (h1.trans h2.symm)
        · omega
        · omega
        · omega
      have hne_r : r₁ ≠ r₂ := by
        intro hc; subst hc
        have hr := hxorG.reads_eq r₁; simp at hr; omega
      have hp1_reads : G.reads p₁ = 1 := by
        have h := hx.reads_eq p₁
        have hle : G.reads p₁ ≤ 1 := by
          rw [hreadsG p₁]; split_ifs with h1 h2
          · exfalso; exact hne_q (h1.trans h2.symm)
          · omega
          · omega
          · omega
        simp at h; omega
      have hp_ne : p₁ ≠ p₂ := by
        intro hc; subst hc
        have h := hx.reads_eq p₁; simp at h; omega
      have hp2_reads : G.reads p₂ = 1 := by
        have h := hx.reads_eq p₂; simp [hp_ne] at h; exact h
      rw [hxorG.reads_eq p₁] at hp1_reads
      rw [hxorG.reads_eq p₂] at hp2_reads
      by_cases h1 : p₁ = r₁
      · subst h1
        have h2 : p₂ = r₂ := by
          by_cases h2' : p₂ = r₂; exact h2'
          simp [hp_ne, Ne.symm h2'] at hp2_reads
        subst h2; exact Or.inl hclG
      · have h1' : p₁ = r₂ := by
          by_cases h1'' : p₁ = r₂; exact h1''
          simp [Ne.symm h1, Ne.symm h1''] at hp1_reads
        subst h1'
        have h2 : p₂ = r₁ := by
          by_cases h2' : p₂ = r₁; exact h2'
          simp [Ne.symm h2', hp_ne] at hp2_reads
        subst h2; exact Or.inr hclG
    · exfalso
      have ha := isAnd2Gate_of_classify hclG
      have hp_ne : p₁ ≠ p₂ := by
        intro hc; subst hc
        have h := ha.reads_eq p₁
        have hle : G.reads p₁ ≤ 1 := by
          rw [hreadsG p₁]; split_ifs with h1 h2
          · exfalso; exact hne_q (h1.trans h2.symm)
          · omega
          · omega
          · omega
        simp at h; omega
      let e₀ : BaseRef n → ZMod 2 := fun _ => 0
      let e₁ : BaseRef n → ZMod 2 := fun r => if r = p₁ then 1 else 0
      let e₂ : BaseRef n → ZMod 2 := fun r => if r = p₂ then 1 else 0
      let e₃ : BaseRef n → ZMod 2 := fun r => if r = p₁ ∨ r = p₂ then 1 else 0
      have hsum_e : ∀ r : BaseRef n, e₀ r + e₁ r + e₂ r + e₃ r = 0 := by
        intro r; dsimp [e₀, e₁, e₂, e₃]
        by_cases h1 : r = p₁
        · subst h1; simp [hp_ne]; decide
        · by_cases h2 : r = p₂
          · subst h2; simp [Ne.symm hp_ne]; decide
          · simp [h1, h2]
      have hxor_sum : G.evalEnv e₀ + G.evalEnv e₁ + G.evalEnv e₂ + G.evalEnv e₃ = 0 := by
        rw [hxorG.eval_eq e₀, hxorG.eval_eq e₁, hxorG.eval_eq e₂, hxorG.eval_eq e₃]
        have hlin : ∀ a0 b0 a1 b1 a2 b2 a3 b3 c : ZMod 2,
            (a0 + b0 + c) + (a1 + b1 + c) + (a2 + b2 + c) + (a3 + b3 + c) =
              (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) := by decide
        rw [hlin, hsum_e r₁, hsum_e r₂, zero_add]
      have hand_sum : G.evalEnv e₀ + G.evalEnv e₁ + G.evalEnv e₂ + G.evalEnv e₃ = 1 := by
        rw [ha.eval_eq e₀, ha.eval_eq e₁, ha.eval_eq e₂, ha.eval_eq e₃]
        dsimp [e₀, e₁, e₂, e₃]
        simp [hp_ne, Ne.symm hp_ne]
        have halg : ∀ a b c : ZMod 2,
            (a * b + c) + ((1 + a) * b + c) + (a * (1 + b) + c) + ((1 + a) * (1 + b) + c) = 1 := by
          decide
        exact halg ag bg cg
      have h01 : (0 : ZMod 2) = 1 := hxor_sum.symm.trans hand_sum
      exact absurd h01 (by decide)
  obtain ⟨c', hcl_or⟩ := hcl
  have hout0 : C.out.reads (.gate G.id) = 0 := by
    have hle := Wire.reads_le_one (.gate G.id) C.out
    by_cases h1 : C.out.reads (.gate G.id) = 1
    · exfalso
      rcases hcl_or with hc | hc
      · exact hnot0 ⟨G, hG_mem, h1, r₁, r₂, c', hc, ht1, ht2⟩
      · exact hnot0 ⟨G, hG_mem, h1, r₂, r₁, c', hc, ht2, ht1⟩
    · omega
  have hex : C.isExclGate G.id = true := by
    by_contra hnot_ex
    rcases hcl_or with hc | hc
    · exact hnot3 ⟨G, hG_mem, hout0, hnot_ex, r₁, r₂, c', hc, ht1, ht2⟩
    · exact hnot3 ⟨G, hG_mem, hout0, hnot_ex, r₂, r₁, c', hc, ht2, ht1⟩
  have hex_props : C.out.reads (.gate G.id) = 0 ∧ C.outdeg (.gate G.id) = 1 := by
    simpa [B2Dag.isExclGate] using hex
  exact ⟨hex, hout0, hex_props.2⟩

/-- Substituting `u ← b` for a `2`-variable `u` and folding an `XOR` reader
`B = u ⊕ r_B ⊕ c_B` (`r_B ≠ .var u`) under `¬ IsCase0 C ∧ ¬ IsCase3 C` deletes `1` gate, sets
`varDeg u = 0`, and preserves `varDeg v = C.varDeg v` for **every** `v ≠ u` (dropping `varWeight`
by `6` exactly). -/
lemma foldSingleXorReader_spec {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    (hnot0 : ¬ IsCase0 C) (hnot3 : ¬ IsCase3 C)
    {u : Fin n} (hu_deg2 : C.varDeg u = 2)
    {B : GateNode n} (hB_mem : B ∈ C.gates)
    {rB : BaseRef n} {cB : ZMod 2} (hxorB : IsXor2Gate B (.var u) rB cB)
    (hrB_ne_u : rB ≠ .var u) (b : ZMod 2) :
    let C₁ := C.substAffine ⟨u, ∅, b⟩
    let C_mid := C₁.foldGate B.id (.lit rB (b + cB))
    C_mid.WF ∧
    C_mid.usedVars ⊆ C.usedVars \ {u} ∧
    (∀ x : Fin n → ZMod 2, (AffineEq.mk u ∅ b).Sat x → C_mid.eval x = C.eval x) ∧
    C_mid.gates.length + 1 = C.gates.length ∧
    C_mid.varDeg u = 0 ∧
    (∀ v : Fin n, v ≠ u → C_mid.varDeg v = C.varDeg v) ∧
    ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
      (Finset.univ.sum fun v => B2Dag.varWeight (C_mid.varDeg v)) = 6) := by
  let C₁ := C.substAffine ⟨u, ∅, b⟩
  obtain ⟨hWF₁, hC₁_gates, _, hlen₁, hu0₁, hv_other₁, hexcl₁, _, _, _⟩ :=
    substBit_props hWF hnorm u b
  obtain ⟨q₁, n₁, q₂, n₂, hi1B, hi2B, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hB_mem
  let B₁ := B.substVar u (.const b)
  have hB₁_mem : B₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hB_mem
  obtain ⟨restB₁, hfB₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁.1 hB₁_mem
  change findGateSuffix B.id C₁.gates = some (B₁, restB₁) at hfB₁
  have hcwB := collapseConstWire_of_isXor2 hxorB hi1B hi2B (g' := B₁) (u := b) rfl
    (fun hq => by simp [B₁, GateNode.substVar, hi1B, hq, Wire.substVar, Wire.addConst])
    (fun hq => by simp [B₁, GateNode.substVar, hi2B, hq, Wire.substVar, Wire.addConst])
    (fun hq => by
      have hne : rB ≠ .var u := hrB_ne_u
      cases hrB_c : rB with
      | gate gid => simp [B₁, GateNode.substVar, hi1B, hq, hrB_c, Wire.substVar]
      | var y =>
          have hy : y ≠ u := fun hc => hne (hrB_c.trans (congrArg BaseRef.var hc))
          simp [B₁, GateNode.substVar, hi1B, hq, hrB_c, Wire.substVar, hy])
    (fun hq => by
      have hne : rB ≠ .var u := hrB_ne_u
      cases hrB_c : rB with
      | gate gid => simp [B₁, GateNode.substVar, hi2B, hq, hrB_c, Wire.substVar]
      | var y =>
          have hy : y ≠ u := fun hc => hne (hrB_c.trans (congrArg BaseRef.var hc))
          simp [B₁, GateNode.substVar, hi2B, hq, hrB_c, Wire.substVar, hy])
  obtain ⟨_, _, _, hvalB₁, _, _, _⟩ := findGateSuffix_some_props hWF₁.1 hfB₁
  obtain ⟨hev_w, hval_w, hreads_w⟩ := collapseConstWire_spec hcwB.1
  have hw_valid : (Wire.lit rB (b + cB)).Valid (gateIds restB₁) := by
    rw [← hcwB.2]; exact hval_w hvalB₁
  let C_mid := C₁.foldGate B.id (.lit rB (b + cB))
  have hWF_mid : C_mid.WF := C₁.foldGate_wf hWF₁ hfB₁ hw_valid
  have heval_mid : ∀ x : Fin n → ZMod 2, C_mid.eval x = C₁.eval x :=
    C₁.foldGate_eval hWF₁ hfB₁ hw_valid fun x => by
      have h := hev_w (B2Dag.evalBase x restB₁)
      rw [hcwB.2] at h; exact h.symm
  have hused_C₁ : C₁.usedVars ⊆ C.usedVars \ {u} := by
    have h := C.substAffine_usedVars_subset (eq := ⟨u, ∅, b⟩) (Finset.notMem_empty u)
    simpa using h
  have hused_mid : C_mid.usedVars ⊆ C.usedVars \ {u} :=
    Finset.Subset.trans
      (C₁.foldGate_usedVars_subset hWF₁ hfB₁ fun v hv => by
        rw [← hcwB.2] at hv; exact hreads_w (.var v) hv)
      hused_C₁
  have hlen_mid : C_mid.gates.length + 1 = C.gates.length := by
    have hl := C₁.foldGate_gates_length hWF₁ (.lit rB (b + cB)) hfB₁
    change C_mid.gates.length + 1 = C₁.gates.length at hl
    have hl₁ : C₁.gates.length = C.gates.length := hlen₁
    omega
  have hmid_u0 : C_mid.varDeg u = 0 := by
    have ho := C₁.foldGate_outdeg hWF₁ (.lit rB (b + cB)) hfB₁ (r := .var u)
      (by intro hc; cases hc)
    have hw0 : (Wire.lit rB (b + cB)).reads (.var u) = 0 := by
      simp [Wire.reads, hrB_ne_u]
    rw [hw0, Nat.mul_zero, add_zero] at ho
    change C_mid.varDeg u + B₁.reads (.var u) = C₁.varDeg u at ho
    have h0 : C₁.varDeg u = 0 := hu0₁
    omega
  have hmid_other : ∀ v : Fin n, v ≠ u → C_mid.varDeg v = C.varDeg v := by
    intro v hvu
    have ho := C₁.foldGate_outdeg hWF₁ (.lit rB (b + cB)) hfB₁ (r := .var v)
      (by intro hc; cases hc)
    change C_mid.varDeg v + B₁.reads (.var v) =
      C₁.varDeg v + C₁.outdeg (.gate B.id) * (Wire.lit rB (b + cB)).reads (.var v) at ho
    have hne_vu : (BaseRef.var v : BaseRef n) ≠ .var u := fun hc => by
      injection hc with hc'; exact hvu hc'
    have hB₁_rv : B₁.reads (.var v) = B.reads (.var v) := by
      rw [GateNode.reads_substVar B u (.const b) hne_vu]
      simp [Wire.reads]
    cases hrB_case : rB with
    | gate gid =>
        have hw0 : (Wire.lit rB (b + cB)).reads (.var v) = 0 := by rw [hrB_case]; rfl
        have hB_rv0 : B.reads (.var v) = 0 := by
          rw [hxorB.reads_eq (.var v), hrB_case, ite_neg_eq hne_vu.symm]; rfl
        rw [hB₁_rv, hB_rv0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
        exact ho.trans (hv_other₁ v hvu)
    | var y =>
        have hxorBy : IsXor2Gate B (.var u) (.var y) cB := hrB_case ▸ hxorB
        have hexB := xorGate_isExcl_of_exclTrees hnorm hnot0 hnot3 hB_mem hxorBy
          (by simp [exclTreeOfRef]) (by simp [exclTreeOfRef])
        have houtB₁ : C₁.outdeg (.gate B.id) = 1 := (hexcl₁ B.id).1.trans hexB.2.2
        rw [hB₁_rv, houtB₁, Nat.one_mul] at ho
        by_cases hvy : v = y
        · subst hvy
          have hBy : B.reads (.var v) = 1 := by
            rw [hxorBy.reads_eq (.var v), ite_neg_eq hne_vu.symm, ite_pos_eq rfl]
          have hwy : (Wire.lit rB (b + cB)).reads (.var v) = 1 := by
            rw [hrB_case]; simp [Wire.reads]
          rw [hBy, hwy] at ho
          have heq1 : C_mid.varDeg v = C₁.varDeg v := by omega
          exact heq1.trans (hv_other₁ v hvu)
        · have hne_yv : (BaseRef.var y : BaseRef n) ≠ .var v := fun hc => by
            injection hc with hc'; exact hvy hc'.symm
          have hBy : B.reads (.var v) = 0 := by
            rw [hxorBy.reads_eq (.var v), ite_neg_eq hne_vu.symm, ite_neg_eq hne_yv]
          have hwy : (Wire.lit rB (b + cB)).reads (.var v) = 0 := by
            rw [hrB_case]; simp [Wire.reads, hne_yv]
          rw [hBy, hwy] at ho
          have heq1 : C_mid.varDeg v = C₁.varDeg v := by omega
          exact heq1.trans (hv_other₁ v hvu)
  have hw_drop :
      (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (C_mid.varDeg v)) = 6 := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have h1 : B2Dag.varWeight (C.varDeg u) - B2Dag.varWeight (C_mid.varDeg u) = 6 := by
      rw [hu_deg2, hmid_u0]; simp [B2Dag.varWeight]
    have h2 : ((Finset.univ.erase u).sum fun v =>
        B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C_mid.varDeg v)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [hmid_other v (Finset.mem_erase.mp hv).1, sub_self]
    linarith
  exact ⟨hWF_mid, hused_mid,
    fun x hsat => (heval_mid x).trans (C.substAffine_eval hWF ⟨u, ∅, b⟩ hsat),
    hlen_mid, hmid_u0, hmid_other, hw_drop⟩

/-! ### Subcase 5.2.2(out) & 5.2.2(a): `C.out` Reads `A` or `2 ≤ C.outdeg (.gate A.id)` -/

theorem case5_2_2_out_or_ge2_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot1 : ¬ IsCase1 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A B : GateNode n} (hA_mem : A ∈ S.1.gates) (hB_mem : B ∈ S.1.gates)
    (hB_ne_A : B.id ≠ A.id)
    {xi xj : Fin n} (hne_ij : xi ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2)
    {aA bA cA : ZMod 2} (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA)
    {rB : BaseRef n} {cB : ZMod 2} (hxorB : IsXor2Gate B (.var xi) rB cB)
    (hout_or_ge2 : S.1.out.reads (.gate A.id) = 1 ∨ 2 ≤ S.1.outdeg (.gate A.id)) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change ¬ IsCase0 C at hnot0; change ¬ IsCase1 C at hnot1; change ¬ IsCase3 C at hnot3
  change A ∈ C.gates at hA_mem; change B ∈ C.gates at hB_mem
  change C.varDeg xi = 2 at hxi_deg2
  change C.out.reads (.gate A.id) = 1 ∨ 2 ≤ C.outdeg (.gate A.id) at hout_or_ge2
  have hxi_used : xi ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  have hne_ij_ref : (BaseRef.var xi : BaseRef n) ≠ .var xj := fun hc => by
    injection hc with hc'; exact hne_ij hc'
  obtain ⟨qa1, na1, qa2, na2, hi1A, hi2A, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hA_mem
  let C₁_hi := C.substAffine ⟨xi, ∅, aA⟩
  obtain ⟨hWF₁, hC₁_gates, hids₁, hlen₁, hxi0₁, hv_other₁, _, hinv₁, hconst₁, _⟩ :=
    substBit_props hWF hnorm xi aA
  have hused₁ : C₁_hi.usedVars ⊆ C.usedVars \ {xi} := by
    have h := C.substAffine_usedVars_subset (eq := ⟨xi, ∅, aA⟩) (Finset.notMem_empty xi)
    simpa using h
  let A₁ := A.substVar xi (.const aA)
  have hA₁_mem : A₁ ∈ C₁_hi.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hA_mem
  have hA₁_ev : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₁_hi.gates (.gate A.id) = cA := by
    intro x
    have h1 := B2Dag.evalBase_eq_of_mem x hWF₁.1 hA₁_mem
    change B2Dag.evalBase x C₁_hi.gates (.gate A.id) = A₁.evalEnv (B2Dag.evalBase x C₁_hi.gates) at h1
    rw [h1]
    have hcw := collapseConstWire_of_isAnd2 handA hi1A hi2A (g' := A₁) (u := aA) rfl
      (fun hq => by simp [A₁, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
      (fun hq => by simp [A₁, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
    have hev := (collapseConstWire_spec hcw.1).1 (B2Dag.evalBase x C₁_hi.gates)
    rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
  have hAid_C₁ : A.id ∈ gateIds C₁_hi.gates := mem_gateIds_iff.mpr ⟨A₁, hA₁_mem, rfl⟩
  let C_a := C₁_hi.foldGate A.id (.const cA)
  obtain ⟨hWF_Ca, hlen_Ca, heval_Ca_at⟩ := C₁_hi.foldGate_const_wf_and_eval_at hWF₁ hAid_C₁ cA
  obtain ⟨restA₁, hfA₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁.1 hA₁_mem
  change findGateSuffix A.id C₁_hi.gates = some (A₁, restA₁) at hfA₁
  have hused_Ca : C_a.usedVars ⊆ C.usedVars \ {xi} :=
    Finset.Subset.trans
      (C₁_hi.foldGate_usedVars_subset hWF₁ hfA₁ fun v hv => by simp [Wire.reads] at hv)
      hused₁
  rcases hout_or_ge2 with houtA1 | hdA_ge2
  · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt houtA1
    have hout_Ca : C_a.out = .const (cA + c_out) := by
      change (C₁_hi.out.substGate A.id (.const cA)) = _
      dsimp [C₁_hi]
      simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
        Wire.addConst, Wire.substVar, Wire.substGate]
    let Sbranch : ZMod 2 → NormState n := fun b =>
      if b = aA then NormState.ofDag C_a hWF_Ca
      else NormState.ofDag _ (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
    refine ⟨mkPlan1_ordered xi ∅ aA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
    refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ aA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5)
      hxi_used (Finset.empty_subset _)
      (fun b => by
        dsimp [Sbranch]; split_ifs with hb
        · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_Ca
        · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
            (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.1)
      (fun b x hsat => by
        dsimp [Sbranch]; split_ifs with hb
        · rw [hb] at hsat
          exact (NormState.ofDag_eval _ _ x).trans
            ((heval_Ca_at (hA₁_ev x)).trans (C.substAffine_eval hWF ⟨xi, ∅, aA⟩ hsat))
        · exact (NormState.ofDag_eval _ _ x).trans
            ((lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.1 x hsat))
      (by norm_num) (by norm_num) (by norm_num)
      (fun hnt_hi => by
        have hS : Sbranch aA = NormState.ofDag C_a hWF_Ca := by simp [Sbranch]
        rw [hS] at hnt_hi
        obtain ⟨_, gid, hrg⟩ := NormState.ofDag_nontrivial_imp C_a hWF_Ca hnt_hi
        rw [hout_Ca] at hrg; simp [Wire.reads] at hrg)
      (fun b hne => by
        dsimp only [Sbranch]; simp only [hne, ↓reduceIte]
        exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _
          (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
          fun hntD _ => (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.2 hntD)
  · by_cases hB_rA : 1 ≤ B.reads (.gate A.id)
    · have hrB_eq : rB = .gate A.id := by
        have hr := hxorB.reads_eq (.gate A.id)
        rw [ite_neg_eq (by intro hc; cases hc)] at hr
        by_cases h : rB = .gate A.id; exact h; simp [h] at hr; omega
      subst hrB_eq
      have hA_no_B : A.reads (.gate B.id) = 0 := by rw [handA.reads_eq (.gate B.id)]; simp
      have hnot_chain : ¬ (C.readersOf (.gate A.id) = ({B.id} : Finset ℕ) ∧
          C.outdeg (.gate B.id) = 1) := by
        rintro ⟨heq, _⟩
        have hcard := C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate A.id)
        rw [heq, Finset.card_singleton] at hcard
        omega
      obtain ⟨qb1, nb1, qb2, nb2, hi1B, hi2B, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hB_mem
      have hB_ev_Ca : ∀ x : Fin n → ZMod 2,
          B2Dag.evalBase x C_a.gates (.gate B.id) = aA + cA + cB := by
        intro x
        let B₁ := B.substVar xi (.const aA)
        have hB₁_mem : B₁ ∈ C₁_hi.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hB_mem
        let B_a := B₁.substGate A.id (.const cA)
        have hBa_mem : B_a ∈ C_a.gates :=
          mem_foldGateList_of_ne (.const cA) hWF₁.1 hB₁_mem hB_ne_A
        have h1 := B2Dag.evalBase_eq_of_mem x hWF_Ca.1 hBa_mem
        change B2Dag.evalBase x C_a.gates (.gate B.id) = B_a.evalEnv (B2Dag.evalBase x C_a.gates) at h1
        rw [h1]
        have hpair : (qb1 = .var xi ∧ qb2 = .gate A.id) ∨ (qb1 = .gate A.id ∧ qb2 = .var xi) := by
          have h1' : B.reads (.var xi) = 1 := by rw [hxorB.reads_eq (.var xi)]; simp
          have h2' : B.reads (.gate A.id) = 1 := by rw [hxorB.reads_eq (.gate A.id)]; simp
          simp only [GateNode.reads, hi1B, hi2B, Wire.reads] at h1' h2'
          by_cases hq1 : qb1 = .var xi
          · subst hq1
            have hq2 : qb2 = .gate A.id := by by_contra hc; simp [hc] at h2'
            exact Or.inl ⟨rfl, hq2⟩
          · have hq2 : qb2 = .var xi := by
              by_contra hc; simp [hq1, hc] at h1'
            subst hq2
            have hq1' : qb1 = .gate A.id := by by_contra hc; simp [hc] at h2'
            exact Or.inr ⟨hq1', rfl⟩
        have hBa_eval : B_a.evalEnv (B2Dag.evalBase x C_a.gates) =
            B.evalEnv (fun r => if r = .var xi then aA else if r = .gate A.id then cA else
              B2Dag.evalBase x C_a.gates r) := by
          rcases hpair with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
          · simp [B_a, B₁, GateNode.substGate, GateNode.substVar, hi1B, hi2B, hq1, hq2,
              Wire.substVar, Wire.substGate, Wire.addConst, GateNode.evalEnv, Wire.evalEnv]
          · simp [B_a, B₁, GateNode.substGate, GateNode.substVar, hi1B, hi2B, hq1, hq2,
              Wire.substVar, Wire.substGate, Wire.addConst, GateNode.evalEnv, Wire.evalEnv]
        rw [hBa_eval, hxorB.eval_eq, ite_pos_eq rfl, ite_neg_eq (by intro hc; cases hc),
          ite_pos_eq rfl]
      obtain ⟨D_hi, hWF_hi, hused_hi, heval_hi, hdrop_hi⟩ :=
        twoConstGates_branch_drop hWF hnorm hnt hxi_deg2 aA hA_mem hB_mem hB_ne_A.symm hA_no_B
          cA (aA + cA + cB) hA₁_ev hB_ev_Ca hnot_chain
      let Sbranch : ZMod 2 → NormState n := fun b =>
        if b = aA then NormState.ofDag D_hi hWF_hi
        else NormState.ofDag _ (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
      refine ⟨mkPlan1_ordered xi ∅ aA Sbranch ((48 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
      refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ aA Sbranch ((48 : ℝ) / 5) ((40 : ℝ) / 5)
        hxi_used (Finset.empty_subset _)
        (fun b => by
          dsimp [Sbranch]; split_ifs with hb
          · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_hi
          · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
              (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.1)
        (fun b x hsat => by
          dsimp [Sbranch]; split_ifs with hb
          · subst hb; exact (NormState.ofDag_eval _ _ x).trans (heval_hi x hsat)
          · exact (NormState.ofDag_eval _ _ x).trans
              ((lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.1 x hsat))
        (by norm_num) (by norm_num) (by norm_num)
        (fun hnt_hi => by
          have hS : Sbranch aA = NormState.ofDag D_hi hWF_hi := by simp [Sbranch]
          rw [hS] at hnt_hi ⊢
          exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt D_hi hWF_hi hdrop_hi hnt_hi)
        (fun b hne => by
          dsimp only [Sbranch]; simp only [hne, ↓reduceIte]
          exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _
            (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
            fun hntD _ => (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.2 hntD)
    · have hB_no_A : B.reads (.gate A.id) = 0 := by omega
      let R_A := C.readersOf (.gate A.id)
      have hRA_card : R_A.card = C.outdeg (.gate A.id) :=
        C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate A.id)
      obtain ⟨restA, hfA⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hA_mem
      have hA_not_RA : A.id ∉ R_A := fun hm =>
        (Finset.mem_sdiff.mp (readersOf_gate_subset_aboveIds hWF hfA hm)).2
          (Finset.mem_insert_self _ _)
      have hB_not_RA : B.id ∉ R_A := by
        intro hm
        simp only [R_A, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hm
        obtain ⟨g, ⟨hg_mem, hgr⟩, hgid⟩ := hm
        have hgeq := gate_eq_of_mem_wf hWF.1 hg_mem hB_mem hgid
        rw [hgeq] at hgr; omega
      have hRA_sub_Ca : R_A ⊆ gateIds C_a.gates := by
        intro rid hrid
        have hne_rA : rid ≠ A.id := fun hc => hA_not_RA (hc ▸ hrid)
        change rid ∈ gateIds (foldGateList A.id (.const cA) C₁_hi.gates)
        rw [gateIds_foldGateList A.id (.const cA) hWF₁.1]
        exact Finset.mem_erase.mpr ⟨hne_rA, hids₁.symm ▸ C.readersOf_subset_gateIds (.gate A.id) hrid⟩
      have hRA_const_Ca : ∀ g_a ∈ C_a.gates, g_a.id ∈ R_A → hasConstInput g_a := by
        intro g_a hga hrid
        obtain ⟨g₁, hg₁, _, rfl⟩ := mem_foldGateList_inv hWF₁.1 hga
        obtain ⟨g, hg_mem, rfl⟩ := hinv₁ g₁ hg₁
        simp only [R_A, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hrid
        obtain ⟨g', ⟨hg'_mem, hgr⟩, hg'id⟩ := hrid
        have hgeq := gate_eq_of_mem_wf hWF.1 hg'_mem hg_mem hg'id
        rw [hgeq] at hgr
        obtain ⟨qg1, ng1, qg2, ng2, hi1g, hi2g, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hg_mem
        have hqg : qg1 = .gate A.id ∨ qg2 = .gate A.id := by
          simp only [GateNode.reads, hi1g, hi2g, Wire.reads] at hgr
          by_cases h1 : qg1 = .gate A.id
          · exact Or.inl h1
          · by_cases h2 : qg2 = .gate A.id
            · exact Or.inr h2
            · simp [h1, h2] at hgr
        rcases hqg with hq | hq
        · exact Or.inl ⟨cA + ng1, by
            simp [GateNode.substGate, GateNode.substVar, hi1g, hq,
              Wire.substVar, Wire.substGate, Wire.addConst]⟩
        · exact Or.inr ⟨cA + ng2, by
            simp [GateNode.substGate, GateNode.substVar, hi2g, hq,
              Wire.substVar, Wire.substGate, Wire.addConst]⟩
      let B₁ := B.substVar xi (.const aA)
      have hB₁_mem : B₁ ∈ C₁_hi.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hB_mem
      have hB₁_in_Rxi : B.id ∈ C.readersOf (.var xi) := by
        simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        refine ⟨B, ⟨hB_mem, ?_⟩, rfl⟩
        rw [hxorB.reads_eq (.var xi)]; simp
      have hB₁_const : hasConstInput B₁ := hconst₁ B₁ hB₁_mem hB₁_in_Rxi
      let B_a := B₁.substGate A.id (.const cA)
      have hBa_mem : B_a ∈ C_a.gates :=
        mem_foldGateList_of_ne (.const cA) hWF₁.1 hB₁_mem hB_ne_A
      have hBa_const : hasConstInput B_a := hasConstInput_substGate A.id (.const cA) hB₁_const
      obtain ⟨M₁, hWF_M1, heval_M1, hused_M1, hlen_M1, hw_M1, hpres_M1⟩ :=
        foldConstUncond_spec R_A C_a hWF_Ca hRA_sub_Ca hRA_const_Ca
      obtain ⟨B_m1, hBm1_mem, hBm1_id, hBm1_const⟩ :=
        hpres_M1 hBa_mem hB_not_RA hBa_const
      let M₂ := M₁.foldGate B_m1.id (collapseConstWire B_m1)
      obtain ⟨hWF_M2, heval_M2, hused_M2, hlen_M2, hw_M2, _⟩ :=
        foldGate_collapseConstWire_spec hWF_M1 hBm1_mem hBm1_const
      have hdrop_M2 :
          (47 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (M₂.gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (M₂.varDeg v))) := by
        have hlen_tot : M₂.gates.length + (R_A.card + 2) = C.gates.length := by
          change M₂.gates.length + 1 = M₁.gates.length at hlen_M2
          change C_a.gates.length + 1 = C₁_hi.gates.length at hlen_Ca
          have hl₁ : C₁_hi.gates.length = C.gates.length := hlen₁
          omega
        have hgate_drop : ((R_A.card : ℝ) + 2) =
            (C.gates.length : ℝ) - (M₂.gates.length : ℝ) := by
          have hcast : (M₂.gates.length : ℝ) + ((R_A.card : ℝ) + 2) = (C.gates.length : ℝ) := by
            exact_mod_cast hlen_tot
          linarith
        have hw_C_C1 :
            (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (C₁_hi.varDeg v)) = 6 := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xi)]
          have h1 : B2Dag.varWeight (C.varDeg xi) - B2Dag.varWeight (C₁_hi.varDeg xi) = 6 := by
            rw [hxi_deg2, hxi0₁]; simp [B2Dag.varWeight]
          have h2 : ((Finset.univ.erase xi).sum fun v =>
              B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C₁_hi.varDeg v)) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            rw [hv_other₁ v (Finset.mem_erase.mp hv).1, sub_self]
          linarith
        have hw_C1_Ca :
            0 ≤ (Finset.univ.sum fun v => B2Dag.varWeight (C₁_hi.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (C_a.varDeg v)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_nonneg fun v _ => ?_
          have ho := C₁_hi.foldGate_outdeg hWF₁ (.const cA) hfA₁ (r := .var v)
            (by intro hc; cases hc)
          have hw0 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
          rw [hw0, Nat.mul_zero, add_zero] at ho
          change C_a.varDeg v + A₁.reads (.var v) = C₁_hi.varDeg v at ho
          linarith [B2Dag.varWeight_mono (by omega : C_a.varDeg v ≤ C₁_hi.varDeg v)]
        have hdA_real : (2 : ℝ) ≤ (R_A.card : ℝ) := by
          rw [hRA_card]; exact_mod_cast hdA_ge2
        linarith
      let Sbranch : ZMod 2 → NormState n := fun b =>
        if b = aA then NormState.ofDag M₂ hWF_M2
        else NormState.ofDag _ (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
      refine ⟨mkPlan1_ordered xi ∅ aA Sbranch ((47 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
      refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ aA Sbranch ((47 : ℝ) / 5) ((40 : ℝ) / 5)
        hxi_used (Finset.empty_subset _)
        (fun b => by
          dsimp [Sbranch]; split_ifs with hb
          · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
              (Finset.Subset.trans hused_M2 (Finset.Subset.trans hused_M1 hused_Ca))
          · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
              (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.1)
        (fun b x hsat => by
          dsimp [Sbranch]; split_ifs with hb
          · rw [hb] at hsat
            exact (NormState.ofDag_eval _ _ x).trans
              ((heval_M2 x).trans ((heval_M1 x).trans
                ((heval_Ca_at (hA₁_ev x)).trans (C.substAffine_eval hWF ⟨xi, ∅, aA⟩ hsat))))
          · exact (NormState.ofDag_eval _ _ x).trans
              ((lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.1 x hsat))
        (by norm_num) (by norm_num) (by norm_num)
        (fun hnt_hi => by
          have hS : Sbranch aA = NormState.ofDag M₂ hWF_M2 := by simp [Sbranch]
          rw [hS] at hnt_hi ⊢
          exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt M₂ hWF_M2
            (fun _ _ => hdrop_M2) hnt_hi)
        (fun b hne => by
          dsimp only [Sbranch]; simp only [hne, ↓reduceIte]
          exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _
            (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
            fun hntD _ => (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.2 hntD)

/-! ### Collision Case (`D ∈ {B, Cp}`): `C.readersOf (.gate A.id) = {B.id}` -/

theorem case5_2_2_feeds_coReader_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot1 : ¬ IsCase1 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A B Cp : GateNode n} (hA_mem : A ∈ S.1.gates) (hB_mem : B ∈ S.1.gates)
    (hCp_mem : Cp ∈ S.1.gates)
    (hB_ne_A : B.id ≠ A.id) (hCp_ne_A : Cp.id ≠ A.id) (hB_ne_Cp : B.id ≠ Cp.id)
    {xi xj : Fin n} (hne_ij : xi ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2) (hxj_deg2 : S.1.varDeg xj = 2)
    {aA bA cA : ZMod 2} (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA)
    {rB : BaseRef n} {cB : ZMod 2} (hxorB : IsXor2Gate B (.var xi) rB cB)
    {rCp : BaseRef n} {cCp : ZMod 2} (hxorCp : IsXor2Gate Cp (.var xj) rCp cCp)
    (hno_other_xi : ∀ g ∈ S.1.gates, g.id ≠ A.id → g.id ≠ B.id → g.reads (.var xi) = 0)
    (hno_other_xj : ∀ g ∈ S.1.gates, g.id ≠ A.id → g.id ≠ Cp.id → g.reads (.var xj) = 0)
    (houtA0 : S.1.out.reads (.gate A.id) = 0)
    (hRA_eq_B : S.1.readersOf (.gate A.id) = ({B.id} : Finset ℕ)) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change ¬ IsCase0 C at hnot0; change ¬ IsCase1 C at hnot1; change ¬ IsCase3 C at hnot3
  change A ∈ C.gates at hA_mem; change B ∈ C.gates at hB_mem; change Cp ∈ C.gates at hCp_mem
  change C.varDeg xi = 2 at hxi_deg2; change C.varDeg xj = 2 at hxj_deg2
  change C.out.reads (.gate A.id) = 0 at houtA0
  change C.readersOf (.gate A.id) = ({B.id} : Finset ℕ) at hRA_eq_B
  have hxi_used : xi ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  have hxj_used : xj ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  have hne_ij_ref : (BaseRef.var xi : BaseRef n) ≠ .var xj := fun hc => by
    injection hc with hc'; exact hne_ij hc'
  have hB_in_RA : B.id ∈ C.readersOf (.gate A.id) := by
    rw [hRA_eq_B]; exact Finset.mem_singleton_self _
  have hB_rA : 1 ≤ B.reads (.gate A.id) := by
    simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hB_in_RA
    obtain ⟨g, ⟨hg_mem, hgr⟩, hgid⟩ := hB_in_RA
    have hgeq := gate_eq_of_mem_wf hWF.1 hg_mem hB_mem hgid
    rwa [hgeq] at hgr
  have hrB_eq : rB = .gate A.id := by
    have hr := hxorB.reads_eq (.gate A.id)
    rw [ite_neg_eq (by intro hc; cases hc)] at hr
    by_cases h : rB = .gate A.id; exact h; simp [h] at hr; omega
  subst hrB_eq
  have hA_no_B : A.reads (.gate B.id) = 0 := by rw [handA.reads_eq (.gate B.id)]; simp
  obtain ⟨qa1, na1, qa2, na2, hi1A, hi2A, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hA_mem
  obtain ⟨qb1, nb1, qb2, nb2, hi1B, hi2B, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hB_mem
  have hpairB : (qb1 = .var xi ∧ qb2 = .gate A.id) ∨ (qb1 = .gate A.id ∧ qb2 = .var xi) := by
    have h1' : B.reads (.var xi) = 1 := by rw [hxorB.reads_eq (.var xi)]; simp
    have h2' : B.reads (.gate A.id) = 1 := by rw [hxorB.reads_eq (.gate A.id)]; simp
    simp only [GateNode.reads, hi1B, hi2B, Wire.reads] at h1' h2'
    by_cases hq1 : qb1 = .var xi
    · subst hq1
      have hq2 : qb2 = .gate A.id := by by_contra hc; simp [hc] at h2'
      exact Or.inl ⟨rfl, hq2⟩
    · have hq2 : qb2 = .var xi := by
        by_contra hc; simp [hq1, hc] at h1'
      subst hq2
      have hq1' : qb1 = .gate A.id := by by_contra hc; simp [hc] at h2'
      exact Or.inr ⟨hq1', rfl⟩
  let C₁_xi := C.substAffine ⟨xi, ∅, aA⟩
  obtain ⟨hWF₁_xi, hC₁_xi_gates, hids₁_xi, _, _, _, _, _, _, _⟩ := substBit_props hWF hnorm xi aA
  let A₁_xi := A.substVar xi (.const aA)
  have hA₁_xi_mem : A₁_xi ∈ C₁_xi.gates := by rw [hC₁_xi_gates]; exact List.mem_map_of_mem hA_mem
  have hA₁_xi_ev : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₁_xi.gates (.gate A.id) = cA := by
    intro x
    have h1 := B2Dag.evalBase_eq_of_mem x hWF₁_xi.1 hA₁_xi_mem
    change B2Dag.evalBase x C₁_xi.gates (.gate A.id) =
      A₁_xi.evalEnv (B2Dag.evalBase x C₁_xi.gates) at h1
    rw [h1]
    have hcw := collapseConstWire_of_isAnd2 handA hi1A hi2A (g' := A₁_xi) (u := aA) rfl
      (fun hq => by simp [A₁_xi, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
      (fun hq => by simp [A₁_xi, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
    have hev := (collapseConstWire_spec hcw.1).1 (B2Dag.evalBase x C₁_xi.gates)
    rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
  have hAid_C₁_xi : A.id ∈ gateIds C₁_xi.gates := mem_gateIds_iff.mpr ⟨A₁_xi, hA₁_xi_mem, rfl⟩
  let C_a_xi := C₁_xi.foldGate A.id (.const cA)
  obtain ⟨hWF_Ca_xi, _, heval_Ca_xi_at⟩ :=
    C₁_xi.foldGate_const_wf_and_eval_at hWF₁_xi hAid_C₁_xi cA
  have hB_ev_Ca_xi : ∀ x : Fin n → ZMod 2,
      B2Dag.evalBase x C_a_xi.gates (.gate B.id) = aA + cA + cB := by
    intro x
    let B₁ := B.substVar xi (.const aA)
    have hB₁_mem : B₁ ∈ C₁_xi.gates := by rw [hC₁_xi_gates]; exact List.mem_map_of_mem hB_mem
    let B_a := B₁.substGate A.id (.const cA)
    have hBa_mem : B_a ∈ C_a_xi.gates :=
      mem_foldGateList_of_ne (.const cA) hWF₁_xi.1 hB₁_mem hB_ne_A
    have h1 := B2Dag.evalBase_eq_of_mem x hWF_Ca_xi.1 hBa_mem
    change B2Dag.evalBase x C_a_xi.gates (.gate B.id) =
      B_a.evalEnv (B2Dag.evalBase x C_a_xi.gates) at h1
    rw [h1]
    have hBa_eval : B_a.evalEnv (B2Dag.evalBase x C_a_xi.gates) =
        B.evalEnv (fun r => if r = .var xi then aA else if r = .gate A.id then cA else
          B2Dag.evalBase x C_a_xi.gates r) := by
      rcases hpairB with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
      · simp [B_a, B₁, GateNode.substGate, GateNode.substVar, hi1B, hi2B, hq1, hq2,
          Wire.substVar, Wire.substGate, Wire.addConst, GateNode.evalEnv, Wire.evalEnv]
      · simp [B_a, B₁, GateNode.substGate, GateNode.substVar, hi1B, hi2B, hq1, hq2,
          Wire.substVar, Wire.substGate, Wire.addConst, GateNode.evalEnv, Wire.evalEnv]
    rw [hBa_eval, hxorB.eval_eq, ite_pos_eq rfl, ite_neg_eq (by intro hc; cases hc),
      ite_pos_eq rfl]
  by_cases hdB_ne1 : C.outdeg (.gate B.id) ≠ 1
  · have hnot_chain : ¬ (C.readersOf (.gate A.id) = ({B.id} : Finset ℕ) ∧
        C.outdeg (.gate B.id) = 1) := fun h => hdB_ne1 h.2
    obtain ⟨D_hi, hWF_hi, hused_hi, heval_hi, hdrop_hi⟩ :=
      twoConstGates_branch_drop hWF hnorm hnt hxi_deg2 aA hA_mem hB_mem hB_ne_A.symm hA_no_B
        cA (aA + cA + cB) hA₁_xi_ev hB_ev_Ca_xi hnot_chain
    let Sbranch : ZMod 2 → NormState n := fun b =>
      if b = aA then NormState.ofDag D_hi hWF_hi
      else NormState.ofDag _ (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
    refine ⟨mkPlan1_ordered xi ∅ aA Sbranch ((48 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
    refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ aA Sbranch ((48 : ℝ) / 5) ((40 : ℝ) / 5)
      hxi_used (Finset.empty_subset _)
      (fun b => by
        dsimp [Sbranch]; split_ifs with hb
        · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_hi
        · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
            (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.1)
      (fun b x hsat => by
        dsimp [Sbranch]; split_ifs with hb
        · subst hb; exact (NormState.ofDag_eval _ _ x).trans (heval_hi x hsat)
        · exact (NormState.ofDag_eval _ _ x).trans
            ((lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.1 x hsat))
      (by norm_num) (by norm_num) (by norm_num)
      (fun hnt_hi => by
        have hS : Sbranch aA = NormState.ofDag D_hi hWF_hi := by simp [Sbranch]
        rw [hS] at hnt_hi ⊢
        exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt D_hi hWF_hi hdrop_hi hnt_hi)
      (fun b hne => by
        dsimp only [Sbranch]; simp only [hne, ↓reduceIte]
        exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _
          (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
          fun hntD _ => (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.2 hntD)
  · push Not at hdB_ne1
    by_cases houtB1 : C.out.reads (.gate B.id) = 1
    · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt houtB1
      have hBid_Ca : B.id ∈ gateIds C_a_xi.gates := by
        change B.id ∈ gateIds (foldGateList A.id (.const cA) C₁_xi.gates)
        rw [gateIds_foldGateList A.id (.const cA) hWF₁_xi.1]
        exact Finset.mem_erase.mpr ⟨hB_ne_A, hids₁_xi.symm ▸ mem_gateIds_iff.mpr ⟨B, hB_mem, rfl⟩⟩
      let D_b := C_a_xi.foldGate B.id (.const (aA + cA + cB))
      obtain ⟨hWF_Db, _, heval_Db_at⟩ :=
        C_a_xi.foldGate_const_wf_and_eval_at hWF_Ca_xi hBid_Ca (aA + cA + cB)
      obtain ⟨g_ca, hgca_mem, hgca_id⟩ := mem_gateIds_iff.mp hBid_Ca
      obtain ⟨rest_gca, hfgca⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_Ca_xi.1 hgca_mem
      rw [hgca_id] at hfgca
      obtain ⟨restA₁_xi, hfA₁_xi⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁_xi.1 hA₁_xi_mem
      change findGateSuffix A.id C₁_xi.gates = some (A₁_xi, restA₁_xi) at hfA₁_xi
      have hused_Db : D_b.usedVars ⊆ C.usedVars \ {xi} := by
        have h1 : D_b.usedVars ⊆ C_a_xi.usedVars :=
          C_a_xi.foldGate_usedVars_subset hWF_Ca_xi hfgca fun v hv => by simp [Wire.reads] at hv
        have h2 : C_a_xi.usedVars ⊆ C₁_xi.usedVars :=
          C₁_xi.foldGate_usedVars_subset hWF₁_xi hfA₁_xi fun v hv => by simp [Wire.reads] at hv
        have h3 : C₁_xi.usedVars ⊆ C.usedVars \ {xi} := by
          have h := C.substAffine_usedVars_subset (eq := ⟨xi, ∅, aA⟩) (Finset.notMem_empty xi)
          simpa using h
        exact Finset.Subset.trans h1 (Finset.Subset.trans h2 h3)
      have hout_Db : D_b.out = .const ((aA + cA + cB) + c_out) := by
        change ((C₁_xi.out.substGate A.id (.const cA)).substGate B.id (.const (aA + cA + cB))) = _
        dsimp [C₁_xi]
        simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
          Wire.addConst, Wire.substVar, Wire.substGate, hB_ne_A]
      let Sbranch : ZMod 2 → NormState n := fun b =>
        if b = aA then NormState.ofDag D_b hWF_Db
        else NormState.ofDag _ (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
      refine ⟨mkPlan1_ordered xi ∅ aA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
      refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ aA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5)
        hxi_used (Finset.empty_subset _)
        (fun b => by
          dsimp [Sbranch]; split_ifs with hb
          · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_Db
          · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
              (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.1)
        (fun b x hsat => by
          dsimp [Sbranch]; split_ifs with hb
          · rw [hb] at hsat
            exact (NormState.ofDag_eval _ _ x).trans
              ((heval_Db_at (hB_ev_Ca_xi x)).trans
                ((heval_Ca_xi_at (hA₁_xi_ev x)).trans (C.substAffine_eval hWF ⟨xi, ∅, aA⟩ hsat)))
          · exact (NormState.ofDag_eval _ _ x).trans
              ((lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.1 x hsat))
        (by norm_num) (by norm_num) (by norm_num)
        (fun hnt_hi => by
          have hS : Sbranch aA = NormState.ofDag D_b hWF_Db := by simp [Sbranch]
          rw [hS] at hnt_hi
          obtain ⟨_, gid, hrg⟩ := NormState.ofDag_nontrivial_imp D_b hWF_Db hnt_hi
          rw [hout_Db] at hrg; simp [Wire.reads] at hrg)
        (fun b hne => by
          dsimp only [Sbranch]; simp only [hne, ↓reduceIte]
          exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _
            (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).1
            fun hntD _ => (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxi_deg2 b).2.2.2 hntD)
    · have houtB0 : C.out.reads (.gate B.id) = 0 := by
        have hle := Wire.reads_le_one (.gate B.id) C.out; omega
      have hrCp_ne_xj : rCp ≠ .var xj := by
        intro hc; subst hc
        obtain ⟨q1, _, q2, _, _, _, hne_q, hreadsCp⟩ := C.gate_lit_inputs_of_norm hnorm hCp_mem
        have hr := hxorCp.reads_eq (.var xj)
        have hle : Cp.reads (.var xj) ≤ 1 := by
          rw [hreadsCp (.var xj)]; split_ifs with h1 h2
          · exfalso; exact hne_q (h1.trans h2.symm)
          · omega
          · omega
          · omega
        simp at hr; omega
      by_cases hCp_rB : Cp.reads (.gate B.id) = 0
      · -- Subcheck B1c: `Cp.reads (.gate B.id) = 0` -> branch on `xj ← {bA, bA + 1}` (`(46/5, 40/5)`)!
        have hrCp_ne_B : rCp ≠ .gate B.id := by
          intro hc; subst hc
          have hr := hxorCp.reads_eq (.gate B.id)
          simp at hr; omega
        let C₁_xj := C.substAffine ⟨xj, ∅, bA⟩
        obtain ⟨hWF₁_xj, hC₁_xj_gates, _, _, _, _, hexcl₁_xj, _, _, _⟩ :=
          substBit_props hWF hnorm xj bA
        let C_mid := C₁_xj.foldGate Cp.id (.lit rCp (bA + cCp))
        obtain ⟨hWF_mid, hused_mid, heval_mid, hlen_mid, hmid_xj0, hmid_other, _⟩ :=
          foldSingleXorReader_spec hWF hnorm hnot0 hnot3 hxj_deg2 hCp_mem hxorCp hrCp_ne_xj bA
        change C_mid.gates.length + 1 = C.gates.length at hlen_mid
        change C_mid.varDeg xj = 0 at hmid_xj0
        change ∀ v : Fin n, v ≠ xj → C_mid.varDeg v = C.varDeg v at hmid_other
        let Cp₁ := Cp.substVar xj (.const bA)
        have hCp₁_mem : Cp₁ ∈ C₁_xj.gates := by rw [hC₁_xj_gates]; exact List.mem_map_of_mem hCp_mem
        obtain ⟨restCp₁, hfCp₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁_xj.1 hCp₁_mem
        change findGateSuffix Cp.id C₁_xj.gates = some (Cp₁, restCp₁) at hfCp₁
        have hmid_outB1 : C_mid.outdeg (.gate B.id) = 1 := by
          have ho := C₁_xj.foldGate_outdeg hWF₁_xj (.lit rCp (bA + cCp)) hfCp₁
            (r := .gate B.id) (fun hc => by injection hc with hc'; exact hB_ne_Cp hc')
          have hCp₁_rB0 : Cp₁.reads (.gate B.id) = 0 := by
            rw [GateNode.reads_substVar Cp xj (.const bA) (by intro hc; cases hc), hCp_rB]; rfl
          have hw0 : (Wire.lit rCp (bA + cCp)).reads (.gate B.id) = 0 := by
            simp [Wire.reads, hrCp_ne_B]
          rw [hCp₁_rB0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
          exact ho.trans ((hexcl₁_xj B.id).1.trans hdB_ne1)
        let A₁_xj := A.substVar xj (.const bA)
        have hA₁_xj_mem : A₁_xj ∈ C₁_xj.gates := by rw [hC₁_xj_gates]; exact List.mem_map_of_mem hA_mem
        have hA_no_Cp : A.reads (.gate Cp.id) = 0 := by rw [handA.reads_eq (.gate Cp.id)]; simp
        have hA₁_no_Cp : A₁_xj.reads (.gate Cp.id) = 0 := by
          rw [GateNode.reads_substVar A xj (.const bA) (by intro hc; cases hc), hA_no_Cp]; rfl
        have hA₁_subCp : A₁_xj.substGate Cp.id (.lit rCp (bA + cCp)) = A₁_xj := by
          rcases hA_eq : A₁_xj with ⟨aid, aop, in1, in2⟩
          rw [hA_eq] at hA₁_no_Cp; dsimp [GateNode.reads] at hA₁_no_Cp
          have hw1 : in1.substGate Cp.id (.lit rCp (bA + cCp)) = in1 := by
            cases in1 with
            | const _ => rfl
            | lit src neg =>
                cases src with
                | var _ => rfl
                | gate gid =>
                    have hne : gid ≠ Cp.id := fun hc => by subst hc; simp [Wire.reads] at hA₁_no_Cp
                    simp [Wire.substGate, hne]
          have hw2 : in2.substGate Cp.id (.lit rCp (bA + cCp)) = in2 := by
            cases in2 with
            | const _ => rfl
            | lit src neg =>
                cases src with
                | var _ => rfl
                | gate gid =>
                    have hne : gid ≠ Cp.id := fun hc => by subst hc; simp [Wire.reads] at hA₁_no_Cp
                    simp [Wire.substGate, hne]
          simp [GateNode.substGate, hw1, hw2]
        have hA₁_in_mid : A₁_xj ∈ C_mid.gates := by
          have hm := mem_foldGateList_of_ne (.lit rCp (bA + cCp)) hWF₁_xj.1 hA₁_xj_mem hCp_ne_A.symm
          rwa [hA₁_subCp] at hm
        have hA₁_ev_mid : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C_mid.gates (.gate A.id) = cA := by
          intro x
          have h1 := B2Dag.evalBase_eq_of_mem x hWF_mid.1 hA₁_in_mid
          change B2Dag.evalBase x C_mid.gates (.gate A.id) =
            A₁_xj.evalEnv (B2Dag.evalBase x C_mid.gates) at h1
          rw [h1]
          have hcw := collapseConstWire_of_isAnd2 handA.symm hi1A hi2A (g' := A₁_xj) (u := bA) rfl
            (fun hq => by simp [A₁_xj, GateNode.substVar, hi1A, hq, Wire.substVar, Wire.addConst])
            (fun hq => by simp [A₁_xj, GateNode.substVar, hi2A, hq, Wire.substVar, Wire.addConst])
          have hev := (collapseConstWire_spec hcw.1).1 (B2Dag.evalBase x C_mid.gates)
          rw [hcw.2.1 rfl] at hev; dsimp [Wire.evalEnv] at hev; exact hev
        have hAid_mid : A.id ∈ gateIds C_mid.gates := mem_gateIds_iff.mpr ⟨A₁_xj, hA₁_in_mid, rfl⟩
        let C₃ := C_mid.foldGate A.id (.const cA)
        obtain ⟨hWF_C3, hlen_C3, heval_C3_at⟩ := C_mid.foldGate_const_wf_and_eval_at hWF_mid hAid_mid cA
        obtain ⟨restA₁_mid, hfA₁_mid⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_mid.1 hA₁_in_mid
        change findGateSuffix A.id C_mid.gates = some (A₁_xj, restA₁_mid) at hfA₁_mid
        have hused_C3 : C₃.usedVars ⊆ C.usedVars \ {xj} :=
          Finset.Subset.trans
            (C_mid.foldGate_usedVars_subset hWF_mid hfA₁_mid fun v hv => by simp [Wire.reads] at hv)
            hused_mid
        have hA₁_rB0 : A₁_xj.reads (.gate B.id) = 0 := by
          rw [GateNode.reads_substVar A xj (.const bA) (by intro hc; cases hc), hA_no_B]; rfl
        have hC3_outB1 : C₃.outdeg (.gate B.id) = 1 := by
          have ho := C_mid.foldGate_outdeg hWF_mid (.const cA) hfA₁_mid
            (r := .gate B.id) (fun hc => by injection hc with hc'; exact hB_ne_A hc')
          have hw0 : (Wire.const cA : Wire n).reads (.gate B.id) = 0 := rfl
          rw [hA₁_rB0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
          exact ho.trans hmid_outB1
        have hB_xj0 : B.reads (.var xj) = 0 := hno_other_xj B hB_mem hB_ne_A hB_ne_Cp
        have hB_no_Cp : B.reads (.gate Cp.id) = 0 := by
          rw [hxorB.reads_eq (.gate Cp.id)]; simp [hCp_ne_A.symm]
        have hB_in_mid : B ∈ C_mid.gates := by
          have hB₁_eq : B.substVar xj (.const bA) = B := by
            rcases hpairB with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
            · cases B; dsimp at hi1B hi2B
              simp [GateNode.substVar, hi1B, hi2B, hq1, hq2, Wire.substVar, hne_ij]
            · cases B; dsimp at hi1B hi2B
              simp [GateNode.substVar, hi1B, hi2B, hq1, hq2, Wire.substVar, hne_ij]
          have hB₁_mem : B ∈ C₁_xj.gates := by
            rw [hC₁_xj_gates, ← hB₁_eq]; exact List.mem_map_of_mem hB_mem
          have hB_subCp : B.substGate Cp.id (.lit rCp (bA + cCp)) = B := by
            rcases hpairB with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
            · cases B; dsimp at hi1B hi2B
              simp [GateNode.substGate, hi1B, hi2B, hq1, hq2, Wire.substGate, hCp_ne_A.symm]
            · cases B; dsimp at hi1B hi2B
              simp [GateNode.substGate, hi1B, hi2B, hq1, hq2, Wire.substGate, hCp_ne_A.symm]
          have hm := mem_foldGateList_of_ne (.lit rCp (bA + cCp)) hWF₁_xj.1 hB₁_mem hB_ne_Cp
          rwa [hB_subCp] at hm
        let B₃ := B.substGate A.id (.const cA)
        have hB₃_mem : B₃ ∈ C₃.gates :=
          mem_foldGateList_of_ne (.const cA) hWF_mid.1 hB_in_mid hB_ne_A
        have hcwB3 := collapseConstWire_of_isXor2 hxorB.symm hi1B hi2B (g' := B₃) (u := cA) rfl
          (fun hq => by simp [B₃, GateNode.substGate, hi1B, hq, Wire.substGate, Wire.addConst])
          (fun hq => by simp [B₃, GateNode.substGate, hi2B, hq, Wire.substGate, Wire.addConst])
          (fun hq => by simp [B₃, GateNode.substGate, hi1B, hq, Wire.substGate])
          (fun hq => by simp [B₃, GateNode.substGate, hi2B, hq, Wire.substGate])
        let C₄ := C₃.foldGate B₃.id (collapseConstWire B₃)
        obtain ⟨hWF_C4, heval_C4, hused_C4, hlen_C4, _, _⟩ :=
          foldGate_collapseConstWire_spec hWF_C3 hB₃_mem hcwB3.1
        obtain ⟨restB₃, hfB₃⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_C3.1 hB₃_mem
        have hC3_deg : ∀ v : Fin n, C₃.varDeg v + A₁_xj.reads (.var v) = C_mid.varDeg v := by
          intro v
          have ho := C_mid.foldGate_outdeg hWF_mid (.const cA) hfA₁_mid
            (r := .var v) (by intro hc; cases hc)
          have hw0 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
          rw [hw0, Nat.mul_zero, add_zero] at ho; exact ho
        have hA₁_rxi : A₁_xj.reads (.var xi) = 1 := by
          rw [GateNode.reads_substVar A xj (.const bA) hne_ij_ref,
            handA.reads_eq (.var xi), ite_pos_eq rfl, ite_neg_eq hne_ij_ref.symm]
          simp [Wire.reads]
        have hC3_xi1 : C₃.varDeg xi = 1 := by
          have h1 := hC3_deg xi
          have h2 := (hmid_other xi hne_ij).trans hxi_deg2
          omega
        have hB₃_rxi : B₃.reads (.var xi) = 1 := by
          rw [GateNode.reads_substGate B A.id (.const cA) (by intro hc; cases hc),
            hxorB.reads_eq (.var xi), ite_pos_eq rfl]
          simp [Wire.reads]
        have hC4_xi1 : C₄.varDeg xi = 1 := by
          have ho := C₃.foldGate_outdeg hWF_C3 (collapseConstWire B₃) hfB₃
            (r := .var xi) (by intro hc; cases hc)
          have hC3_outB3 : C₃.outdeg (.gate B₃.id) = 1 := hC3_outB1
          have hw1 : (collapseConstWire B₃).reads (.var xi) = 1 := by
            rw [hcwB3.2]; simp [Wire.reads]
          rw [hC3_outB3, hB₃_rxi, hw1] at ho
          change C₄.varDeg xi + 1 = C₃.varDeg xi + 1 * 1 at ho; omega
        have hC4_xj0 : C₄.varDeg xj = 0 := by
          have ho := C₃.foldGate_outdeg hWF_C3 (collapseConstWire B₃) hfB₃
            (r := .var xj) (by intro hc; cases hc)
          have hw0 : (collapseConstWire B₃).reads (.var xj) = 0 := by
            rw [hcwB3.2]; simp [Wire.reads, hne_ij_ref]
          rw [hw0, Nat.mul_zero, add_zero] at ho
          change C₄.varDeg xj + B₃.reads (.var xj) = C₃.varDeg xj at ho
          have h3 := hC3_deg xj
          omega
        have hC4_other_le : ∀ v : Fin n, v ≠ xi → v ≠ xj → C₄.varDeg v ≤ C.varDeg v := by
          intro v hvi hvj
          have ho := C₃.foldGate_outdeg hWF_C3 (collapseConstWire B₃) hfB₃
            (r := .var v) (by intro hc; cases hc)
          have hne_iv : (BaseRef.var xi : BaseRef n) ≠ .var v := fun hc => by
            injection hc with hc'; exact hvi hc'.symm
          have hw0 : (collapseConstWire B₃).reads (.var v) = 0 := by
            rw [hcwB3.2]; simp [Wire.reads, hne_iv]
          rw [hw0, Nat.mul_zero, add_zero] at ho
          change C₄.varDeg v + B₃.reads (.var v) = C₃.varDeg v at ho
          have h3 := hC3_deg v
          have hm := hmid_other v hvj
          omega
        have hdrop_C4 :
            (46 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (C₄.gates.length : ℝ)) +
              ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                (Finset.univ.sum fun v => B2Dag.varWeight (C₄.varDeg v))) := by
          have hlen_tot : C₄.gates.length + 3 = C.gates.length := by
            change C₄.gates.length + 1 = C₃.gates.length at hlen_C4
            change C₃.gates.length + 1 = C_mid.gates.length at hlen_C3
            omega
          have hgate_drop : (3 : ℝ) = (C.gates.length : ℝ) - (C₄.gates.length : ℝ) := by
            have hcast : (C₄.gates.length : ℝ) + 3 = (C.gates.length : ℝ) := by
              exact_mod_cast hlen_tot
            linarith
          let Q : Finset (Fin n) := {xi, xj}
          have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
          have hrest_nn : 0 ≤ ((Finset.univ \ Q).sum fun v =>
              B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C₄.varDeg v)) := by
            refine Finset.sum_nonneg fun v hv => ?_
            simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or] at hv
            linarith [B2Dag.varWeight_mono (hC4_other_le v hv.1 hv.2)]
          have hQ_sum : (Q.sum fun v =>
              B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (C₄.varDeg v)) = (31 : ℝ) / 5 := by
            dsimp [Q]
            rw [Finset.sum_pair hne_ij, hxi_deg2, hxj_deg2, hC4_xi1, hC4_xj0]
            simp [B2Dag.varWeight]; norm_num
          linarith
        let Sbranch : ZMod 2 → NormState n := fun b =>
          if b = bA then NormState.ofDag C₄ hWF_C4
          else NormState.ofDag _ (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxj_deg2 b).1
        refine ⟨mkPlan1_ordered xj ∅ bA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
        refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xj ∅ bA Sbranch ((46 : ℝ) / 5) ((40 : ℝ) / 5)
          hxj_used (Finset.empty_subset _)
          (fun b => by
            dsimp [Sbranch]; split_ifs with hb
            · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
                (Finset.Subset.trans hused_C4 hused_C3)
            · exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
                (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxj_deg2 b).2.1)
          (fun b x hsat => by
            dsimp [Sbranch]; split_ifs with hb
            · rw [hb] at hsat
              exact (NormState.ofDag_eval _ _ x).trans
                ((heval_C4 x).trans ((heval_C3_at (hA₁_ev_mid x)).trans (heval_mid x hsat)))
            · exact (NormState.ofDag_eval _ _ x).trans
                ((lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxj_deg2 b).2.2.1 x hsat))
          (by norm_num) (by norm_num) (by norm_num)
          (fun hnt_hi => by
            have hS : Sbranch bA = NormState.ofDag C₄ hWF_C4 := by simp [Sbranch]
            rw [hS] at hnt_hi ⊢
            exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt C₄ hWF_C4
              (fun _ _ => hdrop_C4) hnt_hi)
          (fun b hne => by
            dsimp only [Sbranch]; simp only [hne, ↓reduceIte]
            exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _
              (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxj_deg2 b).1
              fun hntD _ => (lowBranch_bitFix_drop hWF hnorm hnot0 hnot1 hnot3 hxj_deg2 b).2.2.2 hntD)
      · -- Subcheck B1d: `1 ≤ Cp.reads (.gate B.id)` (`Cp = xj ⊕ B ⊕ cCp`) -> `xi ← xj ⊕ c` (`(63/5, 33/5)`)!
        have hrCp_eq : rCp = .gate B.id := by
          have hr := hxorCp.reads_eq (.gate B.id)
          rw [ite_neg_eq (by intro hc; cases hc)] at hr
          by_cases h : rCp = .gate B.id; exact h; simp [h] at hr; omega
        subst hrCp_eq
        let c_hi : ZMod 2 := aA + bA + 1
        have hJ_sub : ({xj} : Finset (Fin n)) ⊆ C.usedVars \ {xi} := by
          rw [Finset.singleton_subset_iff]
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
              Wire.lit (.var xj) c := by
            simp [eq, Finset.toList_singleton, buildXorChain, Wire.addConst]
          have hsub_nil : (buildXorChain C.freshGateId eq.rhs.toList).1 = [] := by
            simp [eq, Finset.toList_singleton, buildXorChain]
          have hC₀_gates : C₀.gates =
              C.gates.map (fun g => g.substVar xi (.lit (.var xj) c)) := by
            dsimp [C₀, B2Dag.substAffine]
            rw [hsub_nil, hwRep_eq, List.append_nil]
          have hlen₀ : C₀.gates.length = C.gates.length := by rw [hC₀_gates, List.length_map]
          have hxi0₀ : C₀.varDeg xi = 0 := by
            dsimp [B2Dag.varDeg, B2Dag.outdeg]
            rw [hC₀_gates, List.map_map]
            refine List.sum_eq_zero fun x hx => ?_
            obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
            exact GateNode.reads_substVar_self g xi (w := .lit (.var xj) c) (by simp [Wire.reads, hne_ij.symm])
          have hv_other₀ : ∀ v : Fin n, v ≠ xi → v ≠ xj → C₀.varDeg v = C.varDeg v := by
            intro v hvi hvj
            dsimp [B2Dag.varDeg, B2Dag.outdeg]
            rw [hC₀_gates, List.map_map]
            congr 1; refine List.map_congr_left fun g _ => ?_
            have hne_i : (BaseRef.var v : BaseRef n) ≠ .var xi := fun hc => by
              injection hc with hc'; exact hvi hc'
            have hne_j : (BaseRef.var xj : BaseRef n) ≠ .var v := fun hc => by
              injection hc with hc'; exact hvj hc'.symm
            dsimp only [Function.comp]
            rw [GateNode.reads_substVar g xi (.lit (.var xj) c) hne_i]
            have hw0 : (Wire.lit (.var xj : BaseRef n) c).reads (.var v) = 0 := by
              simp [Wire.reads, hne_j]
            rw [hw0, Nat.mul_zero, add_zero]
          have heval_subst_ij : ∀ {g : GateNode n}, g ∈ C.gates →
              ∀ env : BaseRef n → ZMod 2,
                (g.substVar xi (.lit (.var xj) c)).evalEnv env =
                  g.evalEnv (fun r => if r = .var xi then env (.var xj) + c else env r) := by
            intro g hg env
            let env₂ : BaseRef n → ZMod 2 :=
              fun r => if r = .var xi then env (.var xj) + c else env r
            obtain ⟨rest_g, hfg⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hg
            obtain ⟨_, _, _, hvalg, _, _, hsubg⟩ := findGateSuffix_some_props hWF.1 hfg
            have hval_all : g.InputsValid (gateIds C.gates) :=
              GateNode.inputsValid_mono (Finset.Subset.trans hsubg (Finset.erase_subset _ _)) hvalg
            have h1 : (g.in1.substVar xi (.lit (.var xj) c)).evalEnv env = g.in1.evalEnv env₂ := by
              refine Wire.evalEnv_substVar _ _ xi (.lit (.var xj) c) g.in1 hval_all.1
                (fun u hu => ?_) (fun _ _ => by dsimp [env₂])
                (by dsimp [env₂, Wire.evalEnv]; rw [ite_pos_eq rfl])
              have hne_r : (BaseRef.var u : BaseRef n) ≠ .var xi := fun hc => by
                injection hc with hc'; exact hu hc'
              dsimp [env₂]; rw [ite_neg_eq hne_r]
            have h2 : (g.in2.substVar xi (.lit (.var xj) c)).evalEnv env = g.in2.evalEnv env₂ := by
              refine Wire.evalEnv_substVar _ _ xi (.lit (.var xj) c) g.in2 hval_all.2
                (fun u hu => ?_) (fun _ _ => by dsimp [env₂])
                (by dsimp [env₂, Wire.evalEnv]; rw [ite_pos_eq rfl])
              have hne_r : (BaseRef.var u : BaseRef n) ≠ .var xi := fun hc => by
                injection hc with hc'; exact hu hc'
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
            change B2Dag.evalBase x C₀.gates (.gate A.id) =
              A₀.evalEnv (B2Dag.evalBase x C₀.gates) at h1
            rw [h1, heval_subst_ij hA_mem, handA.eval_eq,
              ite_pos_eq rfl, ite_neg_eq hne_ij_ref.symm, B2Dag.evalBase_var]
          have hB₀_ev : ∀ x : Fin n → ZMod 2,
              B2Dag.evalBase x C₀.gates (.gate B.id) =
                (x xj + c) + B2Dag.evalBase x C₀.gates (.gate A.id) + cB := by
            intro x
            have h1 := B2Dag.evalBase_eq_of_mem x hWF₀.1 hB₀_mem
            change B2Dag.evalBase x C₀.gates (.gate B.id) =
              B₀.evalEnv (B2Dag.evalBase x C₀.gates) at h1
            rw [h1, heval_subst_ij hB_mem, hxorB.eval_eq,
              ite_pos_eq rfl, ite_neg_eq (by intro hc; cases hc), B2Dag.evalBase_var]
          have hCp₀_ev : ∀ x : Fin n → ZMod 2,
              B2Dag.evalBase x C₀.gates (.gate Cp.id) =
                x xj + B2Dag.evalBase x C₀.gates (.gate B.id) + cCp := by
            intro x
            have h1 := B2Dag.evalBase_eq_of_mem x hWF₀.1 hCp₀_mem
            change B2Dag.evalBase x C₀.gates (.gate Cp.id) =
              Cp₀.evalEnv (B2Dag.evalBase x C₀.gates) at h1
            rw [h1, heval_subst_ij hCp_mem, hxorCp.eval_eq,
              ite_neg_eq hne_ij_ref.symm, ite_neg_eq (by intro hc; cases hc), B2Dag.evalBase_var]
          by_cases hc_eq : c = c_hi
          · let c_cp_val : ZMod 2 := c_hi + cA + cB + cCp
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
              rw [hCp₀_ev x, hB₀_ev x, hA_val x, hc_eq]
              dsimp [c_cp_val]
              have halg : ∀ u h ca cb cp : ZMod 2,
                  u + ((u + h) + ca + cb) + cp = h + ca + cb + cp := by decide
              exact halg (x xj) c_hi cA cB cCp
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
              change B2Dag.evalBase x D₁.gates (.gate A.id) =
                A₀.evalEnv (B2Dag.evalBase x D₁.gates) at h1
              rw [h1, heval_subst_ij hA_mem, handA.eval_eq,
                ite_pos_eq rfl, ite_neg_eq hne_ij_ref.symm, B2Dag.evalBase_var, hc_eq]
              have halg : ∀ u a b : ZMod 2, ((u + (a + b + 1)) + a) * (u + b) = 0 := by decide
              rw [halg (x xj) aA bA, zero_add]
            have hA_in_D1 : A.id ∈ gateIds D₁.gates := mem_gateIds_iff.mpr ⟨A₀, hA₀_in_D1, rfl⟩
            let D₂ := D₁.foldGate A.id (.const cA)
            obtain ⟨hWF_D2, hlen_D2, heval_D2_at⟩ := D₁.foldGate_const_wf_and_eval_at hWF_D1 hA_in_D1 cA
            have hCp_rB1 : 1 ≤ Cp.reads (.gate B.id) := by rw [hxorCp.reads_eq (.gate B.id)]; simp
            have hRB_card : (C.readersOf (.gate B.id)).card = 1 :=
              (C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate B.id)).trans hdB_ne1
            have hCp_in_RB : Cp.id ∈ C.readersOf (.gate B.id) := by
              simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
                decide_eq_true_eq]
              exact ⟨Cp, ⟨hCp_mem, hCp_rB1⟩, rfl⟩
            have hRB_eq : C.readersOf (.gate B.id) = {Cp.id} :=
              (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hCp_in_RB)
                (by rw [hRB_card]; simp)).symm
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
              change ((C₀.out.substGate Cp.id (.const c_cp_val)).substGate
                A.id (.const cA)).reads (.gate B.id) = 0
              rw [Wire.reads_substGate A.id (.const cA) _ hne_BA,
                Wire.reads_substGate Cp.id (.const c_cp_val) _ hne_BCp]
              have hC0_out : C₀.out = C.out.substVar xi (.lit (.var xj) c) := by
                dsimp [C₀, B2Dag.substAffine]; rw [hwRep_eq]
              rw [hC0_out, Wire.reads_substVar C.out xi (.lit (.var xj) c) (by intro hc; cases hc),
                houtB0]; rfl
            have hB_in_D2 : ({B.id} : Finset ℕ) ⊆ gateIds D₂.gates := by
              rw [Finset.singleton_subset_iff]
              have h1 := mem_foldGateList_of_ne (.const c_cp_val) hWF₀.1 hB₀_mem hB_ne_Cp
              have h2 := mem_foldGateList_of_ne (.const cA) hWF_D1.1 h1 hB_ne_A
              exact mem_gateIds_iff.mpr ⟨_, h2, rfl⟩
            let D₃ := D₂.pruneDeadSet {B.id}
            have hWF_D3 : D₃.WF := D₂.pruneDeadSet_wf hWF_D2 hB_closed_D2 hout_D2_B0
            obtain ⟨restCp₀, hfCp₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₀.1 hCp₀_mem
            change findGateSuffix Cp.id C₀.gates = some (Cp₀, restCp₀) at hfCp₀
            obtain ⟨restA₀_D1, hfA₀_D1⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_D1.1 hA₀_in_D1
            change findGateSuffix A.id D₁.gates = some (A₀, restA₀_D1) at hfA₀_D1
            have hused_D3 : D₃.usedVars ⊆ C.usedVars \ {xi} := by
              have h1 : D₃.usedVars ⊆ D₂.usedVars := D₂.pruneDeadSet_usedVars_subset {B.id}
              have h2 : D₂.usedVars ⊆ D₁.usedVars :=
                D₁.foldGate_usedVars_subset hWF_D1 hfA₀_D1 fun v hv => by simp [Wire.reads] at hv
              have h3 : D₁.usedVars ⊆ C₀.usedVars :=
                C₀.foldGate_usedVars_subset hWF₀ hfCp₀ fun v hv => by simp [Wire.reads] at hv
              have h4 : C₀.usedVars ⊆ (C.usedVars \ {xi}) ∪ {xj} :=
                C.substAffine_usedVars_subset hself_not
              exact Finset.Subset.trans h1 (Finset.Subset.trans h2
                (Finset.Subset.trans h3 (Finset.Subset.trans h4
                  (Finset.union_subset (Finset.Subset.refl _) hJ_sub))))
            refine ⟨D₃, hWF_D3, hused_D3,
              fun x hsat => (D₂.pruneDeadSet_eval hWF_D2 hB_closed_D2 hout_D2_B0 x).trans
                ((heval_D2_at (hA_val_D1 x)).trans
                  ((heval_D1_at (hCp_val x)).trans (C.substAffine_eval hWF eq hsat))),
              fun _ => ?_⟩
            rw [ite_pos_eq hc_eq]
            have hlen_D3 : D₃.gates.length + 1 = D₂.gates.length := by
              simpa using D₂.pruneDeadSet_length hWF_D2 hB_in_D2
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
              have ho2 := D₁.foldGate_outdeg hWF_D1 (.const cA) hfA₀_D1
                (r := .var v) (by intro hc; cases hc)
              have ho1 := C₀.foldGate_outdeg hWF₀ (.const c_cp_val) hfCp₀
                (r := .var v) (by intro hc; cases hc)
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
            let c_b_val : ZMod 2 := aA + cA + cB
            have hB_val : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₀.gates (.gate B.id) = c_b_val := by
              intro x
              rw [hB₀_ev x, hA₀_ev x, hc_lo]
              dsimp [c_b_val]
              have halg : ∀ u a b ca cb : ZMod 2,
                  (u + (a + b)) + (((u + (a + b)) + a) * (u + b) + ca) + cb = a + ca + cb := by
                decide
              exact halg (x xj) aA bA cA cB
            have hB_in_C0 : B.id ∈ gateIds C₀.gates := mem_gateIds_iff.mpr ⟨B₀, hB₀_mem, rfl⟩
            let D₁ := C₀.foldGate B.id (.const c_b_val)
            obtain ⟨hWF_D1, hlen_D1, heval_D1_at⟩ :=
              C₀.foldGate_const_wf_and_eval_at hWF₀ hB_in_C0 c_b_val
            have hA_closed_D1 : ∀ g₁ ∈ D₁.gates, g₁.id ∉ ({A.id} : Finset ℕ) →
                ∀ gid ∈ ({A.id} : Finset ℕ), g₁.reads (.gate gid) = 0 := by
              intro g₁ hg₁ hg₁_not gid hgid
              rw [Finset.mem_singleton.mp hgid]
              obtain ⟨g₀, hg₀, hg₀_ne_B, rfl⟩ := mem_foldGateList_inv hWF₀.1 hg₁
              rw [hC₀_gates] at hg₀
              obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hg₀
              have hne_gA : g.id ≠ A.id := fun hc => hg₁_not (Finset.mem_singleton.mpr hc)
              have hne_AB : (BaseRef.gate A.id : BaseRef n) ≠ .gate B.id := fun hc => by
                injection hc with hc'; exact hB_ne_A.symm hc'
              rw [GateNode.reads_substGate _ B.id (.const c_b_val) hne_AB,
                GateNode.reads_substVar g xi (.lit (.var xj) c) (by intro hc; cases hc)]
              have hg_rA0 : g.reads (.gate A.id) = 0 := by
                by_contra hpos
                have hgin : g.id ∈ C.readersOf (.gate A.id) := by
                  simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
                    decide_eq_true_eq]
                  exact ⟨g, ⟨hg_mem, Nat.pos_of_ne_zero hpos⟩, rfl⟩
                rw [hRA_eq_B, Finset.mem_singleton] at hgin
                exact hg₀_ne_B hgin
              rw [hg_rA0]; rfl
            have hout_D1_A0 : ∀ gid ∈ ({A.id} : Finset ℕ), D₁.out.reads (.gate gid) = 0 := by
              intro gid hgid; rw [Finset.mem_singleton.mp hgid]
              have hne_AB : (BaseRef.gate A.id : BaseRef n) ≠ .gate B.id := fun hc => by
                injection hc with hc'; exact hB_ne_A.symm hc'
              change (C₀.out.substGate B.id (.const c_b_val)).reads (.gate A.id) = 0
              rw [Wire.reads_substGate B.id (.const c_b_val) _ hne_AB]
              have hC0_out : C₀.out = C.out.substVar xi (.lit (.var xj) c) := by
                dsimp [C₀, B2Dag.substAffine]; rw [hwRep_eq]
              rw [hC0_out, Wire.reads_substVar C.out xi (.lit (.var xj) c) (by intro hc; cases hc),
                houtA0]; rfl
            have hA_in_D1 : ({A.id} : Finset ℕ) ⊆ gateIds D₁.gates := by
              rw [Finset.singleton_subset_iff]
              exact mem_gateIds_iff.mpr ⟨_, mem_foldGateList_of_ne (.const c_b_val) hWF₀.1 hA₀_mem hB_ne_A.symm, rfl⟩
            let D₂ := D₁.pruneDeadSet {A.id}
            have hWF_D2 : D₂.WF := D₁.pruneDeadSet_wf hWF_D1 hA_closed_D1 hout_D1_A0
            obtain ⟨qcp1, ncp1, qcp2, ncp2, hi1Cp, hi2Cp, _, _⟩ :=
              C.gate_lit_inputs_of_norm hnorm hCp_mem
            let Cp₁ := Cp₀.substGate B.id (.const c_b_val)
            have hCp₁_in_D2 : Cp₁ ∈ D₂.gates := by
              have hm1 := mem_foldGateList_of_ne (.const c_b_val) hWF₀.1 hCp₀_mem hB_ne_Cp.symm
              exact List.mem_filter.mpr ⟨hm1, decide_eq_true (by simp [Cp₁, Cp₀, GateNode.substGate, GateNode.substVar, hCp_ne_A])⟩
            have hCp₁_const : hasConstInput Cp₁ := by
              have hqB : qcp1 = .gate B.id ∨ qcp2 = .gate B.id := by
                have hr : Cp.reads (.gate B.id) = 1 := by rw [hxorCp.reads_eq (.gate B.id)]; simp
                simp only [GateNode.reads, hi1Cp, hi2Cp, Wire.reads] at hr
                by_cases h1 : qcp1 = .gate B.id
                · exact Or.inl h1
                · by_cases h2 : qcp2 = .gate B.id
                  · exact Or.inr h2
                  · simp [h1, h2] at hr
              rcases hqB with hq | hq
              · exact Or.inl ⟨c_b_val + ncp1, by
                  simp [Cp₁, Cp₀, GateNode.substGate, GateNode.substVar, hi1Cp, hq,
                    Wire.substVar, Wire.substGate, Wire.addConst]⟩
              · exact Or.inr ⟨c_b_val + ncp2, by
                  simp [Cp₁, Cp₀, GateNode.substGate, GateNode.substVar, hi2Cp, hq,
                    Wire.substVar, Wire.substGate, Wire.addConst]⟩
            let D₃ := D₂.foldGate Cp₁.id (collapseConstWire Cp₁)
            obtain ⟨hWF_D3, heval_D3, hused_D3_sub, hlen_D3, hw_D2_D3, _⟩ :=
              foldGate_collapseConstWire_spec hWF_D2 hCp₁_in_D2 hCp₁_const
            obtain ⟨restB₀, hfB₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₀.1 hB₀_mem
            change findGateSuffix B.id C₀.gates = some (B₀, restB₀) at hfB₀
            have hused_D3 : D₃.usedVars ⊆ C.usedVars \ {xi} := by
              have h1 : D₂.usedVars ⊆ D₁.usedVars := D₁.pruneDeadSet_usedVars_subset {A.id}
              have h2 : D₁.usedVars ⊆ C₀.usedVars :=
                C₀.foldGate_usedVars_subset hWF₀ hfB₀ fun v hv => by simp [Wire.reads] at hv
              have h3 : C₀.usedVars ⊆ (C.usedVars \ {xi}) ∪ {xj} :=
                C.substAffine_usedVars_subset hself_not
              exact Finset.Subset.trans hused_D3_sub (Finset.Subset.trans h1
                (Finset.Subset.trans h2 (Finset.Subset.trans h3
                  (Finset.union_subset (Finset.Subset.refl _) hJ_sub))))
            refine ⟨D₃, hWF_D3, hused_D3,
              fun x hsat => (heval_D3 x).trans
                ((D₁.pruneDeadSet_eval hWF_D1 hA_closed_D1 hout_D1_A0 x).trans
                  ((heval_D1_at (hB_val x)).trans (C.substAffine_eval hWF eq hsat))),
              fun _ => ?_⟩
            rw [ite_neg_eq hc_eq]
            have hlen_D2 : D₂.gates.length + 1 = D₁.gates.length := by
              simpa using D₁.pruneDeadSet_length hWF_D1 hA_in_D1
            have hlen_tot : D₃.gates.length + 3 = C.gates.length := by
              change D₃.gates.length + 1 = D₂.gates.length at hlen_D3
              change D₁.gates.length + 1 = C₀.gates.length at hlen_D1
              omega
            have hgate_drop : (3 : ℝ) = (C.gates.length : ℝ) - (D₃.gates.length : ℝ) := by
              have hcast : (D₃.gates.length : ℝ) + 3 = (C.gates.length : ℝ) := by
                exact_mod_cast hlen_tot
              linarith
            have hD2_le : ∀ v : Fin n, D₂.varDeg v ≤ C₀.varDeg v := by
              intro v
              have h0 : D₂.varDeg v ≤ D₁.varDeg v := D₁.pruneDeadSet_outdeg_le {A.id} (.var v)
              have ho1 := C₀.foldGate_outdeg hWF₀ (.const c_b_val) hfB₀
                (r := .var v) (by intro hc; cases hc)
              have hw1 : (Wire.const c_b_val : Wire n).reads (.var v) = 0 := rfl
              rw [hw1, Nat.mul_zero, add_zero] at ho1
              change D₁.varDeg v + B₀.reads (.var v) = C₀.varDeg v at ho1
              omega
            have hD2_xi : D₂.varDeg xi = 0 := by have := hD2_le xi; omega
            have hw_C_D2 :
                (6 : ℝ) - (1 : ℝ) / 5 ≤
                  (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                    (Finset.univ.sum fun v => B2Dag.varWeight (D₂.varDeg v)) := by
              let Q : Finset (Fin n) := {xi, xj}
              have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
              have hrest_nn : 0 ≤ ((Finset.univ \ Q).sum fun v =>
                  B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₂.varDeg v)) := by
                refine Finset.sum_nonneg fun v hv => ?_
                simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, not_or] at hv
                have hle : D₂.varDeg v ≤ C.varDeg v := by
                  rw [← hv_other₀ v hv.1 hv.2]; exact hD2_le v
                linarith [B2Dag.varWeight_mono hle]
              have hQ_ge : (6 : ℝ) - (1 : ℝ) / 5 ≤ (Q.sum fun v =>
                  B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₂.varDeg v)) := by
                dsimp [Q]
                rw [Finset.sum_pair hne_ij, hxi_deg2, hD2_xi]
                have hxi_w : B2Dag.varWeight 2 - B2Dag.varWeight 0 = 6 := by simp [B2Dag.varWeight]
                have hxj_w : -(1 : ℝ) / 5 ≤
                    B2Dag.varWeight (C.varDeg xj) - B2Dag.varWeight (D₂.varDeg xj) :=
                  B2Dag.varWeight_pos_drop_ge (by omega)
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

end TruthMines.Results.B2AffineCorrelation26n
