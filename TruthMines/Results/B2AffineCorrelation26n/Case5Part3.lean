module

public import TruthMines.Results.B2AffineCorrelation26n.Case5Part2

/-!
# Case 5.2.2 General Unique-Consumer Cascade (`D ∉ {A, B, Cp}`) & Master `case5_2_2_plan`

This file proves `case5_2_2_general_plan` (covering `Subcases 5.2.2(b)`, `5.2.2(c)` 4-way bit-fixing,
and `5.2.2(d)` 2-way, 3-way, and 6-way survival-isomorphism cascade on the post-`B`-fold circuit
`C_mid`) and combines it with `case5_2_2_out_or_ge2_plan` and `case5_2_2_feeds_coReader_plan` from
`Case5Part2.lean` to establish `case5_2_2_plan`.
-/

@[expose] public section

namespace TruthMines.Results.B2AffineCorrelation26n

/-! ### Wire & Gate-Classification Transport Across `substVar` and `substGate (.lit ...)` -/

def subRef {n : ℕ} (bid : ℕ) (rB : BaseRef n) (p : BaseRef n) : BaseRef n :=
  if p = .gate bid then rB else p

def subShift {n : ℕ} (bid : ℕ) (negB : ZMod 2) (p : BaseRef n) : ZMod 2 :=
  if p = .gate bid then negB else 0

lemma substVar_eq_self_of_reads_zero {n : ℕ} {g : GateNode n}
    {q₁ q₂ : BaseRef n} {n₁ n₂ : ZMod 2}
    (hi1 : g.in1 = .lit q₁ n₁) (hi2 : g.in2 = .lit q₂ n₂)
    {u : Fin n} (h0 : g.reads (.var u) = 0) (w : Wire n) :
    g.substVar u w = g := by
  have hq1 : q₁ ≠ .var u := by
    intro hc; subst hc; simp [GateNode.reads, hi1, Wire.reads] at h0
  have hq2 : q₂ ≠ .var u := by
    intro hc; subst hc; simp [GateNode.reads, hi2, Wire.reads] at h0
  have hw1 : g.in1.substVar u w = g.in1 := by
    rw [hi1]; cases q₁ with
    | gate _ => rfl
    | var v =>
        have hv : v ≠ u := fun hc => hq1 (congrArg BaseRef.var hc)
        simp [Wire.substVar, hv]
  have hw2 : g.in2.substVar u w = g.in2 := by
    rw [hi2]; cases q₂ with
    | gate _ => rfl
    | var v =>
        have hv : v ≠ u := fun hc => hq2 (congrArg BaseRef.var hc)
        simp [Wire.substVar, hv]
  cases g; dsimp [GateNode.substVar] at hw1 hw2 ⊢; rw [hw1, hw2]

lemma substGate_eq_self_of_reads_zero {n : ℕ} {g : GateNode n}
    {q₁ q₂ : BaseRef n} {n₁ n₂ : ZMod 2}
    (hi1 : g.in1 = .lit q₁ n₁) (hi2 : g.in2 = .lit q₂ n₂)
    {bid : ℕ} (h0 : g.reads (.gate bid) = 0) (w : Wire n) :
    g.substGate bid w = g := by
  have hq1 : q₁ ≠ .gate bid := by
    intro hc; subst hc; simp [GateNode.reads, hi1, Wire.reads] at h0
  have hq2 : q₂ ≠ .gate bid := by
    intro hc; subst hc; simp [GateNode.reads, hi2, Wire.reads] at h0
  have hw1 : g.in1.substGate bid w = g.in1 := by
    rw [hi1]; cases q₁ with
    | var _ => rfl
    | gate gid =>
        have hg : gid ≠ bid := fun hc => hq1 (congrArg BaseRef.gate hc)
        simp [Wire.substGate, hg]
  have hw2 : g.in2.substGate bid w = g.in2 := by
    rw [hi2]; cases q₂ with
    | var _ => rfl
    | gate gid =>
        have hg : gid ≠ bid := fun hc => hq2 (congrArg BaseRef.gate hc)
        simp [Wire.substGate, hg]
  cases g; dsimp [GateNode.substGate] at hw1 hw2 ⊢; rw [hw1, hw2]

lemma wire_substGate_lit_eq {n : ℕ} (bid : ℕ) (rB : BaseRef n) (negB : ZMod 2)
    (q : BaseRef n) (nq : ZMod 2) :
    (Wire.lit q nq).substGate bid (.lit rB negB) =
      .lit (subRef bid rB q) (nq + subShift bid negB q) := by
  cases q with
  | var v =>
      dsimp [Wire.substGate, subRef, subShift]
      rw [add_zero]
  | gate gid =>
      by_cases h : gid = bid
      · subst h
        simp [Wire.substGate, Wire.addConst, subRef, subShift, add_comm]
      · have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate bid := fun hc => by
          injection hc with hc'; exact h hc'
        simp [Wire.substGate, subRef, subShift, h, hne]

lemma gate_substGate_lit_evalEnv {n : ℕ} {g : GateNode n}
    {q₁ q₂ : BaseRef n} {n₁ n₂ : ZMod 2}
    (hi1 : g.in1 = .lit q₁ n₁) (hi2 : g.in2 = .lit q₂ n₂)
    (bid : ℕ) (rB : BaseRef n) (negB : ZMod 2) (env : BaseRef n → ZMod 2) :
    (g.substGate bid (.lit rB negB)).evalEnv env =
      g.evalEnv (fun r => if r = .gate bid then env rB + negB else env r) := by
  have hw : ∀ (q : BaseRef n) (nq : ZMod 2),
      ((Wire.lit q nq).substGate bid (.lit rB negB)).evalEnv env =
        (Wire.lit q nq).evalEnv (fun r => if r = .gate bid then env rB + negB else env r) := by
    intro q nq
    rw [wire_substGate_lit_eq]
    by_cases h : q = .gate bid
    · subst h; simp [subRef, subShift, Wire.evalEnv, add_comm, add_left_comm]
    · simp [subRef, subShift, Wire.evalEnv, h]
  dsimp [GateNode.substGate, GateNode.evalEnv]
  rw [hi1, hi2, hw q₁ n₁, hw q₂ n₂]

lemma isXor2Gate_substGate_lit {n : ℕ} {g : GateNode n}
    {q₁ q₂ : BaseRef n} {n₁ n₂ : ZMod 2}
    (hi1 : g.in1 = .lit q₁ n₁) (hi2 : g.in2 = .lit q₂ n₂)
    {p₁ p₂ : BaseRef n} {cg : ZMod 2} (hxor : IsXor2Gate g p₁ p₂ cg)
    (bid : ℕ) (rB : BaseRef n) (negB : ZMod 2)
    (hne_sub : subRef bid rB p₁ ≠ subRef bid rB p₂) :
    IsXor2Gate (g.substGate bid (.lit rB negB))
      (subRef bid rB p₁) (subRef bid rB p₂)
      (cg + subShift bid negB p₁ + subShift bid negB p₂) := by
  have hp_ne : p₁ ≠ p₂ := fun hc => hne_sub (congrArg _ hc)
  have hp1_r : g.reads p₁ = 1 := by rw [hxor.reads_eq p₁]; simp [Ne.symm hp_ne]
  have hp2_r : g.reads p₂ = 1 := by rw [hxor.reads_eq p₂]; simp [hp_ne]
  have hpair : (q₁ = p₁ ∧ q₂ = p₂) ∨ (q₁ = p₂ ∧ q₂ = p₁) := by
    simp only [GateNode.reads, hi1, hi2, Wire.reads] at hp1_r hp2_r
    by_cases h1 : q₁ = p₁
    · subst h1
      have h2 : q₂ = p₂ := by by_contra hc; simp [hp_ne, hc] at hp2_r
      exact Or.inl ⟨rfl, h2⟩
    · have h2 : q₂ = p₁ := by by_contra hc; simp [h1, hc] at hp1_r
      subst h2
      have h1' : q₁ = p₂ := by by_contra hc; simp [hc, hp_ne] at hp2_r
      exact Or.inr ⟨h1', rfl⟩
  refine ⟨hne_sub, ?_, ?_⟩
  · intro env
    rw [gate_substGate_lit_evalEnv hi1 hi2, hxor.eval_eq]
    have he : ∀ p : BaseRef n,
        (if p = .gate bid then env rB + negB else env p) =
          env (subRef bid rB p) + subShift bid negB p := by
      intro p
      by_cases hp : p = .gate bid
      · simp [subRef, subShift, hp]
      · simp [subRef, subShift, hp]
    rw [he p₁, he p₂]
    have halg : ∀ a s1 b s2 c : ZMod 2,
        (a + s1) + (b + s2) + c = a + b + (c + s1 + s2) := by decide
    exact halg _ _ _ _ _
  · intro r
    dsimp [GateNode.reads, GateNode.substGate]
    rw [hi1, hi2, wire_substGate_lit_eq, wire_substGate_lit_eq]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [Wire.reads]
    · dsimp [Wire.reads]; exact Nat.add_comm _ _

lemma isAnd2Gate_substGate_lit {n : ℕ} {g : GateNode n}
    {q₁ q₂ : BaseRef n} {n₁ n₂ : ZMod 2}
    (hi1 : g.in1 = .lit q₁ n₁) (hi2 : g.in2 = .lit q₂ n₂)
    {p₁ p₂ : BaseRef n} {ag bg cg : ZMod 2} (hand : IsAnd2Gate g p₁ p₂ ag bg cg)
    (bid : ℕ) (rB : BaseRef n) (negB : ZMod 2)
    (hne_sub : subRef bid rB p₁ ≠ subRef bid rB p₂) :
    IsAnd2Gate (g.substGate bid (.lit rB negB))
      (subRef bid rB p₁) (subRef bid rB p₂)
      (ag + subShift bid negB p₁) (bg + subShift bid negB p₂) cg := by
  have hp_ne : p₁ ≠ p₂ := fun hc => hne_sub (congrArg _ hc)
  have hp1_r : g.reads p₁ = 1 := by rw [hand.reads_eq p₁]; simp [Ne.symm hp_ne]
  have hp2_r : g.reads p₂ = 1 := by rw [hand.reads_eq p₂]; simp [hp_ne]
  have hpair : (q₁ = p₁ ∧ q₂ = p₂) ∨ (q₁ = p₂ ∧ q₂ = p₁) := by
    simp only [GateNode.reads, hi1, hi2, Wire.reads] at hp1_r hp2_r
    by_cases h1 : q₁ = p₁
    · subst h1
      have h2 : q₂ = p₂ := by by_contra hc; simp [hp_ne, hc] at hp2_r
      exact Or.inl ⟨rfl, h2⟩
    · have h2 : q₂ = p₁ := by by_contra hc; simp [h1, hc] at hp1_r
      subst h2
      have h1' : q₁ = p₂ := by by_contra hc; simp [hc, hp_ne] at hp2_r
      exact Or.inr ⟨h1', rfl⟩
  refine ⟨hne_sub, ?_, ?_⟩
  · intro env
    rw [gate_substGate_lit_evalEnv hi1 hi2, hand.eval_eq]
    have he : ∀ p : BaseRef n,
        (if p = .gate bid then env rB + negB else env p) =
          env (subRef bid rB p) + subShift bid negB p := by
      intro p
      by_cases hp : p = .gate bid
      · simp [subRef, subShift, hp]
      · simp [subRef, subShift, hp]
    rw [he p₁, he p₂]
    have halg : ∀ a s1 ag' b s2 bg' c : ZMod 2,
        ((a + s1) + ag') * ((b + s2) + bg') + c =
          (a + (ag' + s1)) * (b + (bg' + s2)) + c := by decide
    exact halg _ _ _ _ _ _ _
  · intro r
    dsimp [GateNode.reads, GateNode.substGate]
    rw [hi1, hi2, wire_substGate_lit_eq, wire_substGate_lit_eq]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [Wire.reads]
    · dsimp [Wire.reads]; exact Nat.add_comm _ _

/-- Folding a gate `G ∈ M.gates` whose two input wires both read `.gate gid` (`G.in1 = .lit (.gate gid) n₁`,
`G.in2 = .lit (.gate gid) n₂`) deletes `1` gate, preserves `.WF`, `.eval`, `.usedVars`, and **every**
variable out-degree `varDeg v`, and leaves unchanged every gate `H` with `H.id ≠ G.id` and
`H.reads (.gate G.id) = 0`, as well as `outdeg r` for every `r ∉ {.gate G.id, .gate gid}`. -/
lemma duplicateGateWire_fold_spec {n : ℕ} {M : B2Dag n} (hWF : M.WF)
    {G : GateNode n} (hG_mem : G ∈ M.gates)
    {gid : ℕ} {n₁ n₂ : ZMod 2}
    (hi1 : G.in1 = .lit (.gate gid) n₁) (hi2 : G.in2 = .lit (.gate gid) n₂) :
    ∃ M' : B2Dag n,
      M'.WF ∧
      (∀ x : Fin n → ZMod 2, M'.eval x = M.eval x) ∧
      M'.usedVars ⊆ M.usedVars ∧
      M'.gates.length + 1 = M.gates.length ∧
      (∀ v : Fin n, M'.varDeg v = M.varDeg v) ∧
      (∀ r : BaseRef n, r ≠ .gate G.id → r ≠ .gate gid → M'.outdeg r = M.outdeg r) ∧
      (∀ {H : GateNode n}, H ∈ M.gates → H.id ≠ G.id →
        {q1 q2 : BaseRef n} → {m1 m2 : ZMod 2} →
        H.in1 = .lit q1 m1 → H.in2 = .lit q2 m2 →
        H.reads (.gate G.id) = 0 → H ∈ M'.gates) := by
  obtain ⟨restG, hfG⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hG_mem
  obtain ⟨_, _, _, hvalG, _, _, _⟩ := findGateSuffix_some_props hWF.1 hfG
  have hgid_rest : gid ∈ gateIds restG := by
    have hv1 := hvalG.1; rw [hi1] at hv1; exact hv1
  let v₀ : ZMod 2 := G.op n₁ n₂
  let v₁ : ZMod 2 := G.op (1 + n₁) (1 + n₂)
  let w : Wire n := if v₀ = v₁ then .const v₀ else .lit (.gate gid) v₀
  have hw_val : w.Valid (gateIds restG) := by
    dsimp [w]; split_ifs
    · trivial
    · exact hgid_rest
  have hw_ev : ∀ env : BaseRef n → ZMod 2, w.evalEnv env = G.evalEnv env := by
    intro env
    dsimp [w, v₀, v₁, GateNode.evalEnv]
    rw [hi1, hi2]
    dsimp [Wire.evalEnv]
    rcases zmod2_cases (env (.gate gid)) with hu | hu
    · rw [hu, zero_add, zero_add]
      split_ifs with h
      · rfl
      · dsimp [Wire.evalEnv]; rw [hu, zero_add]
    · rw [hu]
      split_ifs with h
      · dsimp [Wire.evalEnv]; exact h
      · dsimp [Wire.evalEnv]; rw [hu]
        have hne : G.op (1 + n₁) (1 + n₂) ≠ G.op n₁ n₂ := Ne.symm h
        have h1 := zmod2_ne_imp_eq_add_one hne
        rw [h1, add_comm]
  have hw_var0 : ∀ v : Fin n, w.reads (.var v) = 0 := by
    intro v; dsimp [w]; split_ifs <;> rfl
  have hG_var0 : ∀ v : Fin n, G.reads (.var v) = 0 := by
    intro v; simp [GateNode.reads, hi1, hi2, Wire.reads]
  let M' := M.foldGate G.id w
  refine ⟨M', M.foldGate_wf hWF hfG hw_val,
    M.foldGate_eval hWF hfG hw_val fun x => hw_ev (B2Dag.evalBase x restG),
    M.foldGate_usedVars_subset hWF hfG fun v hv => by rw [hw_var0 v] at hv; omega,
    M.foldGate_gates_length hWF w hfG, ?_, ?_, ?_⟩
  · intro v
    have ho := M.foldGate_outdeg hWF w hfG (r := .var v) (by intro hc; cases hc)
    rw [hw_var0 v, hG_var0 v, Nat.mul_zero, add_zero, add_zero] at ho
    exact ho
  · intro r hrG hrgid
    have ho := M.foldGate_outdeg hWF w hfG (r := r) hrG
    have hw_r0 : w.reads r = 0 := by
      dsimp [w]; split_ifs
      · rfl
      · simp [Wire.reads, Ne.symm hrgid]
    have hG_r0 : G.reads r = 0 := by
      simp [GateNode.reads, hi1, hi2, Wire.reads, Ne.symm hrgid]
    rw [hw_r0, hG_r0, Nat.mul_zero, add_zero, add_zero] at ho
    exact ho
  · intro H hH_mem hH_ne q1 q2 m1 m2 hHi1 hHi2 hH0
    have hsub := substGate_eq_self_of_reads_zero hHi1 hHi2 hH0 w
    have hm := mem_foldGateList_of_ne w hWF.1 hH_mem hH_ne
    rwa [hsub] at hm

/-- In `5.2.2(d-ii)` (`m' = 2`), folding a single constant-input gate `H ∈ M.gates` whose collapse
wire `collapseConstWire H` is NOT `.lit (.var z) _` for a `1`-variable `z` of `M` with
`2 ≤ M.outdeg (.gate H.id)` incurs **zero** `varWeight` loss (`0 ≤ varWeight(M) - varWeight(M')`). -/
lemma nonLossyConsumer_fold_spec {n : ℕ} {M : B2Dag n} (hWF : M.WF)
    {H : GateNode n} (hH_mem : H ∈ M.gates) (hH_const : hasConstInput H)
    {u : BaseRef n}
    (hw_case : (∃ c : ZMod 2, collapseConstWire H = .const c) ∨
      (∃ neg : ZMod 2, collapseConstWire H = .lit u neg ∧ 1 ≤ H.reads u))
    (hnot_lossy : ¬ ∃ z : Fin n, u = .var z ∧ M.varDeg z = 1 ∧ 2 ≤ M.outdeg (.gate H.id)) :
    let M' := M.foldGate H.id (collapseConstWire H)
    M'.WF ∧
    (∀ x : Fin n → ZMod 2, M'.eval x = M.eval x) ∧
    M'.usedVars ⊆ M.usedVars ∧
    M'.gates.length + 1 = M.gates.length ∧
    0 ≤ (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (M'.varDeg v)) ∧
    (∀ {G : GateNode n}, G ∈ M.gates → G.id ≠ H.id → hasConstInput G →
      ∃ G' ∈ M'.gates, G'.id = G.id ∧ hasConstInput G') := by
  obtain ⟨hWF', heval', hused', hlen', _, hpres'⟩ :=
    foldGate_collapseConstWire_spec hWF hH_mem hH_const
  let M' := M.foldGate H.id (collapseConstWire H)
  obtain ⟨restH, hfH⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hH_mem
  refine ⟨hWF', heval', hused', hlen', ?_, hpres'⟩
  rw [← Finset.sum_sub_distrib]
  rcases hw_case with ⟨c, hwc⟩ | ⟨neg, hwl, hHu⟩
  · refine Finset.sum_nonneg fun v _ => ?_
    have ho := M.foldGate_outdeg hWF (collapseConstWire H) hfH (r := .var v) (by intro hc; cases hc)
    have hw0 : (collapseConstWire H).reads (.var v) = 0 := by rw [hwc]; rfl
    rw [hw0, Nat.mul_zero, add_zero] at ho
    change M'.varDeg v + H.reads (.var v) = M.varDeg v at ho
    linarith [B2Dag.varWeight_mono (by omega : M'.varDeg v ≤ M.varDeg v)]
  · cases hu_c : u with
    | gate gid =>
        refine Finset.sum_nonneg fun v _ => ?_
        have ho := M.foldGate_outdeg hWF (collapseConstWire H) hfH (r := .var v) (by intro hc; cases hc)
        have hw0 : (collapseConstWire H).reads (.var v) = 0 := by rw [hwl, hu_c]; rfl
        rw [hw0, Nat.mul_zero, add_zero] at ho
        change M'.varDeg v + H.reads (.var v) = M.varDeg v at ho
        linarith [B2Dag.varWeight_mono (by omega : M'.varDeg v ≤ M.varDeg v)]
    | var z =>
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
        have hrest_nn : 0 ≤ (Finset.univ.erase z).sum (fun v =>
            B2Dag.varWeight (M.varDeg v) - B2Dag.varWeight (M'.varDeg v)) := by
          refine Finset.sum_nonneg fun v hv => ?_
          have hvne : v ≠ z := (Finset.mem_erase.mp hv).1
          have hne_zv : (BaseRef.var z : BaseRef n) ≠ .var v := fun hc => by
            injection hc with hc'; exact hvne hc'.symm
          have ho := M.foldGate_outdeg hWF (collapseConstWire H) hfH (r := .var v) (by intro hc; cases hc)
          have hw0 : (collapseConstWire H).reads (.var v) = 0 := by
            rw [hwl, hu_c]; simp [Wire.reads, hne_zv]
          rw [hw0, Nat.mul_zero, add_zero] at ho
          change M'.varDeg v + H.reads (.var v) = M.varDeg v at ho
          linarith [B2Dag.varWeight_mono (by omega : M'.varDeg v ≤ M.varDeg v)]
        have hz_pos : 1 ≤ M.varDeg z := by
          rw [hu_c] at hHu
          have hle : H.reads (.var z) ≤ (M.gates.map (GateNode.reads (.var z))).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hH_mem)
          change H.reads (.var z) ≤ M.varDeg z at hle
          omega
        have ho_z := M.foldGate_outdeg hWF (collapseConstWire H) hfH
          (r := .var z) (by intro hc; cases hc)
        have hw1 : (collapseConstWire H).reads (.var z) = 1 := by
          rw [hwl, hu_c]; simp [Wire.reads]
        rw [hw1, Nat.mul_one] at ho_z
        change M'.varDeg z + H.reads (.var z) = M.varDeg z + M.outdeg (.gate H.id) at ho_z
        rw [hu_c] at hHu
        have hz_nn : 0 ≤ B2Dag.varWeight (M.varDeg z) - B2Dag.varWeight (M'.varDeg z) := by
          by_cases hdeg1 : M.varDeg z = 1
          · have hout_le1 : M.outdeg (.gate H.id) ≤ 1 := by
              by_contra hgt
              exact hnot_lossy ⟨z, hu_c, hdeg1, by omega⟩
            have hle_z : M'.varDeg z ≤ M.varDeg z := by omega
            linarith [B2Dag.varWeight_mono hle_z]
          · have hdeg_ge2 : 2 ≤ M.varDeg z := by omega
            have hMz_w : B2Dag.varWeight (M.varDeg z) = 6 := by
              rcases hm : M.varDeg z with _ | _ | m
              · omega
              · omega
              · rfl
            have hle6 : B2Dag.varWeight (M'.varDeg z) ≤ 6 := by
              rcases hm : M'.varDeg z with _ | _ | m
              · simp [B2Dag.varWeight]
              · simp [B2Dag.varWeight]; norm_num
              · simp [B2Dag.varWeight]
            linarith
        linarith

/-! ### Subcase 5.2.2(c): 4-Way Bit-Fixing (`D` is `.and2` on `(A, x_k)` with `C.varDeg x_k = 1`) -/

lemma exclTreeOfRef_isSome_of_xor2_vars {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    {G : GateNode n} (hG_mem : G ∈ C.gates) (hexG : C.isExclGate G.id = true)
    {u y : Fin n} {cG : ZMod 2} (hxorG : IsXor2Gate G (.var u) (.var y) cG) :
    (exclTreeOfRef C.isExclGate C.gates (.gate G.id)).isSome = true := by
  obtain ⟨q₁, n₁, q₂, n₂, hi1, hi2, hne_q, hreadsG⟩ := C.gate_lit_inputs_of_norm hnorm hG_mem
  have hcl : ∃ c' : ZMod 2,
      classifyGate G = .xor2 (.var u) (.var y) c' ∨
      classifyGate G = .xor2 (.var y) (.var u) c' := by
    rcases C.gate_xor2_or_and2_of_norm hnorm hG_mem with
      ⟨p₁, p₂, cg, hclG⟩ | ⟨p₁, p₂, ag, bg, cg, hclG⟩
    · refine ⟨cg, ?_⟩
      have hx := isXor2Gate_of_classify hclG
      have hp_ne : p₁ ≠ p₂ := by
        intro hc; subst hc
        have h := hx.reads_eq p₁
        have hle : G.reads p₁ ≤ 1 := by
          rw [hreadsG p₁]; split_ifs with h1 h2
          · exfalso; exact hne_q (h1.trans h2.symm)
          · omega
          · omega
          · omega
        simp at h; omega
      have hp1_r : G.reads p₁ = 1 := by have h := hx.reads_eq p₁; simp [Ne.symm hp_ne] at h; exact h
      have hp2_r : G.reads p₂ = 1 := by have h := hx.reads_eq p₂; simp [hp_ne] at h; exact h
      rw [hxorG.reads_eq p₁] at hp1_r; rw [hxorG.reads_eq p₂] at hp2_r
      by_cases h1 : p₁ = .var u
      · subst h1
        have h2 : p₂ = .var y := by
          by_cases h2' : p₂ = .var y; exact h2'
          simp [hp_ne, Ne.symm h2'] at hp2_r
        subst h2; exact Or.inl hclG
      · have h1' : p₁ = .var y := by
          by_cases h1'' : p₁ = .var y; exact h1''
          simp [Ne.symm h1, Ne.symm h1''] at hp1_r
        subst h1'
        have h2 : p₂ = .var u := by
          by_cases h2' : p₂ = .var u; exact h2'
          simp [Ne.symm h2', hp_ne] at hp2_r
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
        rw [hlin, hsum_e (.var u), hsum_e (.var y), zero_add]
      have hand_sum : G.evalEnv e₀ + G.evalEnv e₁ + G.evalEnv e₂ + G.evalEnv e₃ = 1 := by
        rw [ha.eval_eq e₀, ha.eval_eq e₁, ha.eval_eq e₂, ha.eval_eq e₃]
        dsimp [e₀, e₁, e₂, e₃]; simp [hp_ne, Ne.symm hp_ne]
        have halg : ∀ a b c : ZMod 2,
            (a * b + c) + ((1 + a) * b + c) + (a * (1 + b) + c) + ((1 + a) * (1 + b) + c) = 1 := by
          decide
        exact halg ag bg cg
      exact absurd (hxor_sum.symm.trans hand_sum) (by decide)
  obtain ⟨c', hcl_or⟩ := hcl
  have hwalk : ∀ gs : List (GateNode n), GatesWF gs → G ∈ gs →
      (exclTreeOfRef C.isExclGate gs (.gate G.id)).isSome = true := by
    intro gs hwf_gs hmem
    induction gs with
    | nil => cases hmem
    | cons g rest ih =>
        obtain ⟨hg_not_rest, _, hwf_rest⟩ := hwf_gs
        rcases List.mem_cons.mp hmem with rfl | hrest
        · dsimp [exclTreeOfRef]
          rw [ite_pos_eq rfl, ite_pos_eq hexG]
          rcases hcl_or with hc | hc
          · rw [hc]; simp [exclTreeOfRef]
          · rw [hc]; simp [exclTreeOfRef]
        · have hne_id : G.id ≠ g.id := fun hc =>
            hg_not_rest (mem_gateIds_iff.mpr ⟨G, hrest, hc⟩)
          dsimp [exclTreeOfRef]
          rw [ite_neg_eq hne_id]
          exact ih hwf_rest hrest
  exact hwalk C.gates hWF.1 hG_mem

/-- Substituting `(x_i, x_j) ← (b₁, b₂)` and sequentially folding the two distinct `XOR`
co-readers `B` and `Cp` deletes `2` gates, sets `varDeg x_i = 0` and `varDeg x_j = 0`, and
preserves `varDeg v = C.varDeg v` for **every** `v ∉ {x_i, x_j}` (dropping `varWeight` by `12`). -/
lemma foldTwoXorReaders_spec {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    (hnot0 : ¬ IsCase0 C) (hnot3 : ¬ IsCase3 C)
    {xi xj : Fin n} (hne_ij : xi ≠ xj)
    (hxi_deg2 : C.varDeg xi = 2) (_hxj_deg2 : C.varDeg xj = 2)
    {B Cp : GateNode n} (hB_mem : B ∈ C.gates) (hCp_mem : Cp ∈ C.gates)
    (hB_ne_Cp : B.id ≠ Cp.id)
    {rB rCp : BaseRef n} {cB cCp : ZMod 2}
    (hxorB : IsXor2Gate B (.var xi) rB cB)
    (hxorCp : IsXor2Gate Cp (.var xj) rCp cCp)
    (hrB_ne_xi : rB ≠ .var xi) (hrB_ne_xj : rB ≠ .var xj)
    (hrCp_ne_xj : rCp ≠ .var xj) (hrCp_ne_xi : rCp ≠ .var xi)
    (hCp_xi0 : Cp.reads (.var xi) = 0)
    (b₁ b₂ : ZMod 2) :
    let C_mid := (C.substAffine ⟨xi, ∅, b₁⟩).foldGate B.id (.lit rB (b₁ + cB))
    let rCp' := subRef B.id rB rCp
    let cCp' := cCp + subShift B.id (b₁ + cB) rCp
    let M₁ := C_mid.substAffine ⟨xj, ∅, b₂⟩
    let M₂ := M₁.foldGate Cp.id (.lit rCp' (b₂ + cCp'))
    C_mid.WF ∧
    M₂.WF ∧
    M₂.usedVars ⊆ C.usedVars \ ({xi, xj} : Finset (Fin n)) ∧
    (∀ x : Fin n → ZMod 2,
      (AffineEq.mk xi ∅ b₁).Sat x → (AffineEq.mk xj ∅ b₂).Sat x → M₂.eval x = C.eval x) ∧
    M₂.gates.length + 2 = C.gates.length ∧
    M₂.varDeg xi = 0 ∧
    M₂.varDeg xj = 0 ∧
    (∀ v : Fin n, v ≠ xi → v ≠ xj → M₂.varDeg v = C.varDeg v) ∧
    M₂.gates = foldGateList Cp.id (.lit rCp' (b₂ + cCp'))
      (C_mid.gates.map fun g => g.substVar xj (.const b₂)) := by
  let C₁ := C.substAffine ⟨xi, ∅, b₁⟩
  obtain ⟨hWF₁, hC₁_gates, _, _, _, _, hexcl₁, _, _, _⟩ := substBit_props hWF hnorm xi b₁
  let C_mid := C₁.foldGate B.id (.lit rB (b₁ + cB))
  obtain ⟨hWF_mid, hused_mid, heval_mid, hlen_mid, hmid_xi0, hmid_other, _⟩ :=
    foldSingleXorReader_spec hWF hnorm hnot0 hnot3 hxi_deg2 hB_mem hxorB hrB_ne_xi b₁
  change C_mid.gates.length + 1 = C.gates.length at hlen_mid
  change C_mid.varDeg xi = 0 at hmid_xi0
  change ∀ v : Fin n, v ≠ xi → C_mid.varDeg v = C.varDeg v at hmid_other
  obtain ⟨qcp1, ncp1, qcp2, ncp2, hi1Cp, hi2Cp, _, _⟩ :=
    C.gate_lit_inputs_of_norm hnorm hCp_mem
  have hCp_sub_xi : Cp.substVar xi (.const b₁) = Cp :=
    substVar_eq_self_of_reads_zero hi1Cp hi2Cp hCp_xi0 (.const b₁)
  have hCp_in_C1 : Cp ∈ C₁.gates := by
    rw [hC₁_gates, ← hCp_sub_xi]; exact List.mem_map_of_mem hCp_mem
  let Cp_mid := Cp.substGate B.id (.lit rB (b₁ + cB))
  have hCpmid_mem : Cp_mid ∈ C_mid.gates :=
    mem_foldGateList_of_ne (.lit rB (b₁ + cB)) hWF₁.1 hCp_in_C1 hB_ne_Cp.symm
  let rCp' := subRef B.id rB rCp
  let cCp' := cCp + subShift B.id (b₁ + cB) rCp
  have hrCp'_ne_xj : rCp' ≠ .var xj := by
    dsimp [rCp', subRef]; split_ifs
    · exact hrB_ne_xj
    · exact hrCp_ne_xj
  have hrCp'_ne_xi : rCp' ≠ .var xi := by
    dsimp [rCp', subRef]; split_ifs
    · exact hrB_ne_xi
    · exact hrCp_ne_xi
  have hxorCp_mid : IsXor2Gate Cp_mid (.var xj) rCp' cCp' := by
    have h1 : subRef B.id rB (.var xj) = .var xj := rfl
    have h2 : subShift B.id (b₁ + cB) (.var xj) = 0 := rfl
    have hx := isXor2Gate_substGate_lit hi1Cp hi2Cp hxorCp B.id rB (b₁ + cB)
      (by rw [h1]; exact hrCp'_ne_xj.symm)
    rw [h1, h2, add_zero] at hx
    exact hx
  have hi1Cp_mid : Cp_mid.in1 =
      .lit (subRef B.id rB qcp1) (ncp1 + subShift B.id (b₁ + cB) qcp1) := by
    dsimp [Cp_mid, GateNode.substGate]; rw [hi1Cp]; exact wire_substGate_lit_eq _ _ _ _ _
  have hi2Cp_mid : Cp_mid.in2 =
      .lit (subRef B.id rB qcp2) (ncp2 + subShift B.id (b₁ + cB) qcp2) := by
    dsimp [Cp_mid, GateNode.substGate]; rw [hi2Cp]; exact wire_substGate_lit_eq _ _ _ _ _
  -- Check `C_mid.outdeg (.gate Cp.id) = 1` whenever `rCp' = .var y`!
  let B₁ := B.substVar xi (.const b₁)
  have hB₁_mem : B₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hB_mem
  obtain ⟨restB₁, hfB₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₁.1 hB₁_mem
  change findGateSuffix B.id C₁.gates = some (B₁, restB₁) at hfB₁
  have hCpmid_out1_of_var : ∀ y : Fin n, rCp' = .var y → C_mid.outdeg (.gate Cp.id) = 1 := by
    intro y hr_y
    have ho := C₁.foldGate_outdeg hWF₁ (.lit rB (b₁ + cB)) hfB₁ (r := .gate Cp.id)
      (fun hc => by injection hc with hc'; exact hB_ne_Cp hc'.symm)
    change C_mid.outdeg (.gate Cp.id) + B₁.reads (.gate Cp.id) =
      C₁.outdeg (.gate Cp.id) + C₁.outdeg (.gate B.id) *
        (Wire.lit rB (b₁ + cB)).reads (.gate Cp.id) at ho
    have hB₁_rCp : B₁.reads (.gate Cp.id) = B.reads (.gate Cp.id) := by
      rw [GateNode.reads_substVar B xi (.const b₁) (by intro hc; cases hc)]; simp [Wire.reads]
    by_cases hrCp_B : rCp = .gate B.id
    · have hrB_y : rB = .var y := by
        dsimp [rCp', subRef] at hr_y; rw [ite_pos_eq hrCp_B] at hr_y; exact hr_y
      have hxorBy : IsXor2Gate B (.var xi) (.var y) cB := hrB_y ▸ hxorB
      have hexB := xorGate_isExcl_of_exclTrees hnorm hnot0 hnot3 hB_mem hxorBy
        (by simp [exclTreeOfRef]) (by simp [exclTreeOfRef])
      have hsomeB := exclTreeOfRef_isSome_of_xor2_vars hWF hnorm hB_mem hexB.1 hxorBy
      have hxorCpB : IsXor2Gate Cp (.var xj) (.gate B.id) cCp := hrCp_B ▸ hxorCp
      have hexCp := xorGate_isExcl_of_exclTrees hnorm hnot0 hnot3 hCp_mem hxorCpB
        (by simp [exclTreeOfRef]) hsomeB
      have hB_no_Cp : B.reads (.gate Cp.id) = 0 := by
        rw [hxorBy.reads_eq (.gate Cp.id)]; rfl
      have hw0 : (Wire.lit rB (b₁ + cB)).reads (.gate Cp.id) = 0 := by rw [hrB_y]; rfl
      have hC1_Cp : C₁.outdeg (.gate Cp.id) = 1 := (hexcl₁ Cp.id).1.trans hexCp.2.2
      rw [hB₁_rCp, hB_no_Cp, hw0, Nat.mul_zero, add_zero, add_zero] at ho
      exact ho.trans hC1_Cp
    · have hrCp_y : rCp = .var y := by
        dsimp [rCp', subRef] at hr_y; rw [ite_neg_eq hrCp_B] at hr_y; exact hr_y
      have hxorCpy : IsXor2Gate Cp (.var xj) (.var y) cCp := hrCp_y ▸ hxorCp
      have hexCp := xorGate_isExcl_of_exclTrees hnorm hnot0 hnot3 hCp_mem hxorCpy
        (by simp [exclTreeOfRef]) (by simp [exclTreeOfRef])
      have hC1_Cp : C₁.outdeg (.gate Cp.id) = 1 := (hexcl₁ Cp.id).1.trans hexCp.2.2
      by_cases hrB_Cp : rB = .gate Cp.id
      · have hsomeCp := exclTreeOfRef_isSome_of_xor2_vars hWF hnorm hCp_mem hexCp.1 hxorCpy
        have hxorBCp : IsXor2Gate B (.var xi) (.gate Cp.id) cB := hrB_Cp ▸ hxorB
        have hexB := xorGate_isExcl_of_exclTrees hnorm hnot0 hnot3 hB_mem hxorBCp
          (by simp [exclTreeOfRef]) hsomeCp
        have hC1_B : C₁.outdeg (.gate B.id) = 1 := (hexcl₁ B.id).1.trans hexB.2.2
        have hB_rCp1 : B.reads (.gate Cp.id) = 1 := by
          rw [hxorBCp.reads_eq (.gate Cp.id)]; simp
        have hw1 : (Wire.lit rB (b₁ + cB)).reads (.gate Cp.id) = 1 := by
          rw [hrB_Cp]; simp [Wire.reads]
        rw [hB₁_rCp, hB_rCp1, hC1_Cp, hC1_B, hw1] at ho
        omega
      · have hB_rCp0 : B.reads (.gate Cp.id) = 0 := by
          rw [hxorB.reads_eq (.gate Cp.id)]; simp [hrB_Cp]
        have hw0 : (Wire.lit rB (b₁ + cB)).reads (.gate Cp.id) = 0 := by
          simp [Wire.reads, hrB_Cp]
        rw [hB₁_rCp, hB_rCp0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
        exact ho.trans hC1_Cp
  -- Now substitute `xj ← b₂` in `C_mid` and fold `Cp_mid`!
  let M₁ := C_mid.substAffine ⟨xj, ∅, b₂⟩
  have hWF_M1 : M₁.WF := C_mid.substAffine_wf hWF_mid ⟨xj, ∅, b₂⟩
  have hM1_gates : M₁.gates = C_mid.gates.map (fun g => g.substVar xj (.const b₂)) := by
    dsimp [M₁, B2Dag.substAffine]
    simp [Finset.toList_empty, buildXorChain, Wire.addConst]
  have hlen_M1 : M₁.gates.length = C_mid.gates.length := by rw [hM1_gates, List.length_map]
  have hM1_xj0 : M₁.varDeg xj = 0 := by
    dsimp [B2Dag.varDeg, B2Dag.outdeg]
    rw [hM1_gates, List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    exact GateNode.reads_substVar_self g xj (w := .const b₂) rfl
  have hM1_other : ∀ v : Fin n, v ≠ xj → M₁.varDeg v = C_mid.varDeg v := by
    intro v hvj
    dsimp [B2Dag.varDeg, B2Dag.outdeg]
    rw [hM1_gates, List.map_map]
    congr 1; refine List.map_congr_left fun g _ => ?_
    dsimp only [Function.comp]
    have hne : (BaseRef.var v : BaseRef n) ≠ .var xj := fun hc => by
      injection hc with hc'; exact hvj hc'
    rw [GateNode.reads_substVar g xj (.const b₂) hne]
    simp [Wire.reads]
  have hM1_outCp : M₁.outdeg (.gate Cp.id) = C_mid.outdeg (.gate Cp.id) := by
    dsimp [B2Dag.outdeg]
    rw [hM1_gates, List.map_map]
    congr 1; refine List.map_congr_left fun g _ => ?_
    dsimp only [Function.comp]
    rw [GateNode.reads_substVar g xj (.const b₂) (by intro hc; cases hc)]
    simp [Wire.reads]
  let Cp_m1 := Cp_mid.substVar xj (.const b₂)
  have hCpm1_mem : Cp_m1 ∈ M₁.gates := by rw [hM1_gates]; exact List.mem_map_of_mem hCpmid_mem
  obtain ⟨restCp_m1, hfCp_m1⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_M1.1 hCpm1_mem
  change findGateSuffix Cp.id M₁.gates = some (Cp_m1, restCp_m1) at hfCp_m1
  have hcwCp := collapseConstWire_of_isXor2 hxorCp_mid hi1Cp_mid hi2Cp_mid
    (g' := Cp_m1) (u := b₂) rfl
    (fun hq => by simp [Cp_m1, GateNode.substVar, hi1Cp_mid, hq, Wire.substVar, Wire.addConst])
    (fun hq => by simp [Cp_m1, GateNode.substVar, hi2Cp_mid, hq, Wire.substVar, Wire.addConst])
    (fun hq => by
      cases hr_c : rCp' with
      | gate gid => simp [Cp_m1, GateNode.substVar, hi1Cp_mid, hq, hr_c, Wire.substVar]
      | var y =>
          have hy : y ≠ xj := fun hc => hrCp'_ne_xj (hr_c.trans (congrArg BaseRef.var hc))
          simp [Cp_m1, GateNode.substVar, hi1Cp_mid, hq, hr_c, Wire.substVar, hy])
    (fun hq => by
      cases hr_c : rCp' with
      | gate gid => simp [Cp_m1, GateNode.substVar, hi2Cp_mid, hq, hr_c, Wire.substVar]
      | var y =>
          have hy : y ≠ xj := fun hc => hrCp'_ne_xj (hr_c.trans (congrArg BaseRef.var hc))
          simp [Cp_m1, GateNode.substVar, hi2Cp_mid, hq, hr_c, Wire.substVar, hy])
  obtain ⟨_, _, _, hvalCp_m1, _, _, _⟩ := findGateSuffix_some_props hWF_M1.1 hfCp_m1
  obtain ⟨hev_wcp, hval_wcp, hreads_wcp⟩ := collapseConstWire_spec hcwCp.1
  have hwcp_valid : (Wire.lit rCp' (b₂ + cCp')).Valid (gateIds restCp_m1) := by
    rw [← hcwCp.2]; exact hval_wcp hvalCp_m1
  let M₂ := M₁.foldGate Cp.id (.lit rCp' (b₂ + cCp'))
  have hWF_M2 : M₂.WF := M₁.foldGate_wf hWF_M1 hfCp_m1 hwcp_valid
  have heval_M2 : ∀ x : Fin n → ZMod 2, M₂.eval x = M₁.eval x :=
    M₁.foldGate_eval hWF_M1 hfCp_m1 hwcp_valid fun x => by
      have h := hev_wcp (B2Dag.evalBase x restCp_m1)
      rw [hcwCp.2] at h; exact h.symm
  have hused_M1 : M₁.usedVars ⊆ C_mid.usedVars \ {xj} := by
    have h := C_mid.substAffine_usedVars_subset (eq := ⟨xj, ∅, b₂⟩) (Finset.notMem_empty xj)
    simpa using h
  have hused_M2 : M₂.usedVars ⊆ C.usedVars \ ({xi, xj} : Finset (Fin n)) := by
    have h1 : M₂.usedVars ⊆ M₁.usedVars :=
      M₁.foldGate_usedVars_subset hWF_M1 hfCp_m1 fun v hv => by
        rw [← hcwCp.2] at hv; exact hreads_wcp (.var v) hv
    intro v hv
    have hm1 := hused_M1 (h1 hv)
    obtain ⟨hmid_v, hv_ne_xj⟩ := Finset.mem_sdiff.mp hm1
    obtain ⟨hC_v, hv_ne_xi⟩ := Finset.mem_sdiff.mp (hused_mid hmid_v)
    rw [Finset.mem_singleton] at hv_ne_xj hv_ne_xi
    refine Finset.mem_sdiff.mpr ⟨hC_v, ?_⟩
    simp [hv_ne_xi, hv_ne_xj]
  have hlen_M2 : M₂.gates.length + 2 = C.gates.length := by
    have hl := M₁.foldGate_gates_length hWF_M1 (.lit rCp' (b₂ + cCp')) hfCp_m1
    change M₂.gates.length + 1 = M₁.gates.length at hl
    omega
  have hM2_xj0 : M₂.varDeg xj = 0 := by
    have ho := M₁.foldGate_outdeg hWF_M1 (.lit rCp' (b₂ + cCp')) hfCp_m1 (r := .var xj)
      (by intro hc; cases hc)
    have hw0 : (Wire.lit rCp' (b₂ + cCp')).reads (.var xj) = 0 := by
      simp [Wire.reads, hrCp'_ne_xj]
    rw [hw0, Nat.mul_zero, add_zero] at ho
    change M₂.varDeg xj + Cp_m1.reads (.var xj) = M₁.varDeg xj at ho
    omega
  have hM2_xi0 : M₂.varDeg xi = 0 := by
    have ho := M₁.foldGate_outdeg hWF_M1 (.lit rCp' (b₂ + cCp')) hfCp_m1 (r := .var xi)
      (by intro hc; cases hc)
    have hw0 : (Wire.lit rCp' (b₂ + cCp')).reads (.var xi) = 0 := by
      simp [Wire.reads, hrCp'_ne_xi]
    rw [hw0, Nat.mul_zero, add_zero] at ho
    change M₂.varDeg xi + Cp_m1.reads (.var xi) = M₁.varDeg xi at ho
    have hm1_xi : M₁.varDeg xi = 0 := (hM1_other xi hne_ij).trans hmid_xi0
    omega
  have hM2_other : ∀ v : Fin n, v ≠ xi → v ≠ xj → M₂.varDeg v = C.varDeg v := by
    intro v hvi hvj
    have ho := M₁.foldGate_outdeg hWF_M1 (.lit rCp' (b₂ + cCp')) hfCp_m1 (r := .var v)
      (by intro hc; cases hc)
    change M₂.varDeg v + Cp_m1.reads (.var v) =
      M₁.varDeg v + M₁.outdeg (.gate Cp.id) * (Wire.lit rCp' (b₂ + cCp')).reads (.var v) at ho
    have hne_vj : (BaseRef.var v : BaseRef n) ≠ .var xj := fun hc => by
      injection hc with hc'; exact hvj hc'
    have hCpm1_rv : Cp_m1.reads (.var v) = Cp_mid.reads (.var v) := by
      rw [GateNode.reads_substVar Cp_mid xj (.const b₂) hne_vj]; simp [Wire.reads]
    cases hr_case : rCp' with
    | gate gid =>
        have hw0 : (Wire.lit rCp' (b₂ + cCp')).reads (.var v) = 0 := by rw [hr_case]; rfl
        have hCp_rv0 : Cp_mid.reads (.var v) = 0 := by
          rw [hxorCp_mid.reads_eq (.var v), hr_case, ite_neg_eq hne_vj.symm]; rfl
        rw [hCpm1_rv, hCp_rv0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
        exact ho.trans ((hM1_other v hvj).trans (hmid_other v hvi))
    | var y =>
        have hout_m1 : M₁.outdeg (.gate Cp.id) = 1 :=
          hM1_outCp.trans (hCpmid_out1_of_var y hr_case)
        rw [hCpm1_rv, hout_m1, Nat.one_mul] at ho
        by_cases hvy : v = y
        · subst hvy
          have hCpy : Cp_mid.reads (.var v) = 1 := by
            rw [hxorCp_mid.reads_eq (.var v), hr_case, ite_neg_eq hne_vj.symm, ite_pos_eq rfl]
          have hwy : (Wire.lit rCp' (b₂ + cCp')).reads (.var v) = 1 := by
            rw [hr_case]; simp [Wire.reads]
          rw [hCpy, hwy] at ho
          have heq1 : M₂.varDeg v = M₁.varDeg v := by omega
          exact heq1.trans ((hM1_other v hvj).trans (hmid_other v hvi))
        · have hne_yv : (BaseRef.var y : BaseRef n) ≠ .var v := fun hc => by
            injection hc with hc'; exact hvy hc'.symm
          have hCpy : Cp_mid.reads (.var v) = 0 := by
            rw [hxorCp_mid.reads_eq (.var v), hr_case, ite_neg_eq hne_vj.symm, ite_neg_eq hne_yv]
          have hwy : (Wire.lit rCp' (b₂ + cCp')).reads (.var v) = 0 := by
            rw [hr_case]; simp [Wire.reads, hne_yv]
          rw [hCpy, hwy] at ho
          have heq1 : M₂.varDeg v = M₁.varDeg v := by omega
          exact heq1.trans ((hM1_other v hvj).trans (hmid_other v hvi))
  have hg_M2 : M₂.gates = foldGateList Cp.id (.lit rCp' (b₂ + cCp'))
      (C_mid.gates.map fun g => g.substVar xj (.const b₂)) := by
    change foldGateList Cp.id (.lit rCp' (b₂ + cCp')) M₁.gates = _
    rw [hM1_gates]
  refine ⟨hWF_mid, hWF_M2, hused_M2,
    fun x hsat1 hsat2 => (heval_M2 x).trans
      ((C_mid.substAffine_eval hWF_mid ⟨xj, ∅, b₂⟩ hsat2).trans (heval_mid x hsat1)),
    hlen_M2, hM2_xi0, hM2_xj0, hM2_other, hg_M2⟩

theorem case5_2_2_c_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A B Cp D : GateNode n}
    (hA_mem : A ∈ S.1.gates) (hB_mem : B ∈ S.1.gates)
    (hCp_mem : Cp ∈ S.1.gates) (hD_mem : D ∈ S.1.gates)
    (hB_ne_A : B.id ≠ A.id) (hCp_ne_A : Cp.id ≠ A.id) (hB_ne_Cp : B.id ≠ Cp.id)
    (hD_ne_A : D.id ≠ A.id) (hD_ne_B : D.id ≠ B.id) (hD_ne_Cp : D.id ≠ Cp.id)
    {xi xj xk : Fin n} (hne_ij : xi ≠ xj) (hxk_ne_xi : xk ≠ xi) (hxk_ne_xj : xk ≠ xj)
    (hxi_deg2 : S.1.varDeg xi = 2) (hxj_deg2 : S.1.varDeg xj = 2) (hxk_deg1 : S.1.varDeg xk = 1)
    {aA bA cA : ZMod 2} (handA : IsAnd2Gate A (.var xi) (.var xj) aA bA cA)
    {rB rCp : BaseRef n} {cB cCp : ZMod 2}
    (hxorB : IsXor2Gate B (.var xi) rB cB)
    (hxorCp : IsXor2Gate Cp (.var xj) rCp cCp)
    (hrB_ne_xi : rB ≠ .var xi) (hrB_ne_xj : rB ≠ .var xj)
    (hrCp_ne_xj : rCp ≠ .var xj) (hrCp_ne_xi : rCp ≠ .var xi)
    (hCp_xi0 : Cp.reads (.var xi) = 0) (hD_xi0 : D.reads (.var xi) = 0)
    {u_D : BaseRef n} {aD bD cD : ZMod 2}
    (handD : IsAnd2Gate D (.gate A.id) u_D aD bD cD)
    (huD'_eq : subRef B.id rB u_D = .var xk) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change ¬ IsCase0 C at hnot0; change ¬ IsCase3 C at hnot3
  change A ∈ C.gates at hA_mem; change B ∈ C.gates at hB_mem
  change Cp ∈ C.gates at hCp_mem; change D ∈ C.gates at hD_mem
  change C.varDeg xi = 2 at hxi_deg2; change C.varDeg xj = 2 at hxj_deg2
  change C.varDeg xk = 1 at hxk_deg1
  have hxi_used : xi ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  have hxj_used : xj ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  obtain ⟨qa1, na1, qa2, na2, hi1A, hi2A, hne_qA, hreadsA⟩ :=
    C.gate_lit_inputs_of_norm hnorm hA_mem
  obtain ⟨qd1, nd1, qd2, nd2, hi1D, hi2D, _, _⟩ :=
    C.gate_lit_inputs_of_norm hnorm hD_mem
  let b₁_hi : ZMod 2 := if cA = aD then aA else aA + 1
  let b₂_hi : ZMod 2 := if cA = aD then bA else bA + 1
  have hhi_val : (b₁_hi + aA) * (b₂_hi + bA) + cA = aD := by
    dsimp [b₁_hi, b₂_hi]
    by_cases h : cA = aD
    · rw [ite_pos_eq h, ite_pos_eq h, zmod2_add_self, zero_mul, zero_add, h]
    · rw [ite_neg_eq h, ite_neg_eq h]
      have h1 := zmod2_ne_imp_eq_add_one h
      have halg : ∀ a b ad : ZMod 2, ((a + 1) + a) * ((b + 1) + b) + (ad + 1) = ad := by decide
      rw [h1]; exact halg aA bA aD
  have hbranch4 : ∀ b₁ b₂ : ZMod 2,
      ∃ M₄ : B2Dag n,
        M₄.WF ∧
        M₄.usedVars ⊆ C.usedVars \ ({xi, xj} : Finset (Fin n)) ∧
        (∀ x : Fin n → ZMod 2,
          (AffineEq.mk xi ∅ b₁).Sat x → (AffineEq.mk xj ∅ b₂).Sat x → M₄.eval x = C.eval x) ∧
        ((if b₁ = b₁_hi ∧ b₂ = b₂_hi then (109 : ℝ) / 5 else (79 : ℝ) / 5) ≤
          ((C.gates.length : ℝ) - (M₄.gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (M₄.varDeg v)))) := by
    intro b₁ b₂
    obtain ⟨hWF_mid, hWF_M2, hused_M2, heval_M2, hlen_M2, hM2_xi0, hM2_xj0, hM2_other, hM2_gates⟩ :=
      foldTwoXorReaders_spec hWF hnorm hnot0 hnot3 hne_ij hxi_deg2 hxj_deg2
        hB_mem hCp_mem hB_ne_Cp hxorB hxorCp hrB_ne_xi hrB_ne_xj hrCp_ne_xj hrCp_ne_xi
        hCp_xi0 b₁ b₂
    let C_mid := (C.substAffine ⟨xi, ∅, b₁⟩).foldGate B.id (.lit rB (b₁ + cB))
    let rCp' := subRef B.id rB rCp
    let cCp' := cCp + subShift B.id (b₁ + cB) rCp
    let M₂ := (C_mid.substAffine ⟨xj, ∅, b₂⟩).foldGate Cp.id (.lit rCp' (b₂ + cCp'))
    change M₂.WF at hWF_M2
    change M₂.gates.length + 2 = C.gates.length at hlen_M2
    change M₂.varDeg xi = 0 at hM2_xi0; change M₂.varDeg xj = 0 at hM2_xj0
    change ∀ v : Fin n, v ≠ xi → v ≠ xj → M₂.varDeg v = C.varDeg v at hM2_other
    -- Track `A` into `M₂`: `A` reads only `xi, xj`, so `A_m2` has two `.const` inputs!
    have hpairA : (qa1 = .var xi ∧ qa2 = .var xj) ∨ (qa1 = .var xj ∧ qa2 = .var xi) := by
      have h1 : A.reads (.var xi) = 1 := by rw [handA.reads_eq (.var xi)]; simp [hne_ij.symm]
      have h2 : A.reads (.var xj) = 1 := by rw [handA.reads_eq (.var xj)]; simp [hne_ij]
      rw [hreadsA (.var xi)] at h1; rw [hreadsA (.var xj)] at h2
      by_cases hq1 : qa1 = .var xi
      · subst hq1
        have hq2 : qa2 = .var xj := by
          by_contra hc; simp [hc] at h2; exact hne_ij h2
        exact Or.inl ⟨rfl, hq2⟩
      · have hq2 : qa2 = .var xi := by by_contra hc; simp [hq1, hc] at h1
        subst hq2
        have hq1' : qa1 = .var xj := by
          by_contra hc; simp [hc] at h2; exact hne_ij h2
        exact Or.inr ⟨hq1', rfl⟩
    let A_m2 := (A.substVar xi (.const b₁)).substVar xj (.const b₂)
    have hAm2_consts : (A_m2.in1 = .const (b₁ + na1) ∧ A_m2.in2 = .const (b₂ + na2)) ∨
        (A_m2.in1 = .const (b₂ + na1) ∧ A_m2.in2 = .const (b₁ + na2)) := by
      rcases hpairA with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
      · exact Or.inl ⟨by simp [A_m2, GateNode.substVar, hi1A, hq1, Wire.substVar, Wire.addConst],
          by simp [A_m2, GateNode.substVar, hi2A, hq2, Wire.substVar, Wire.addConst, hne_ij.symm]⟩
      · exact Or.inr ⟨by simp [A_m2, GateNode.substVar, hi1A, hq1, Wire.substVar, Wire.addConst, hne_ij.symm],
          by simp [A_m2, GateNode.substVar, hi2A, hq2, Wire.substVar, Wire.addConst]⟩
    have hAm2_mem : A_m2 ∈ M₂.gates := by
      let C₁ := C.substAffine ⟨xi, ∅, b₁⟩
      obtain ⟨hWF₁, hC₁_gates, _, _, _, _, _, _, _, _⟩ := substBit_props hWF hnorm xi b₁
      let A₁ := A.substVar xi (.const b₁)
      have hA₁_mem : A₁ ∈ C₁.gates := by rw [hC₁_gates]; exact List.mem_map_of_mem hA_mem
      have hA₁_subB : A₁.substGate B.id (.lit rB (b₁ + cB)) = A₁ := by
        cases A; dsimp at hi1A hi2A
        rcases hpairA with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
        · simp [A₁, GateNode.substVar, GateNode.substGate, hi1A, hi2A, hq1, hq2,
            Wire.substVar, Wire.substGate, Wire.addConst, hne_ij.symm]
        · simp [A₁, GateNode.substVar, GateNode.substGate, hi1A, hi2A, hq1, hq2,
            Wire.substVar, Wire.substGate, Wire.addConst, hne_ij.symm]
      have hA₁_mid : A₁ ∈ C_mid.gates := by
        have hm := mem_foldGateList_of_ne (.lit rB (b₁ + cB)) hWF₁.1 hA₁_mem hB_ne_A.symm
        rwa [hA₁_subB] at hm
      have hAm2_in_map : A_m2 ∈ C_mid.gates.map (fun g => g.substVar xj (.const b₂)) :=
        List.mem_map_of_mem hA₁_mid
      have hAm2_subCp : A_m2.substGate Cp.id (.lit rCp' (b₂ + cCp')) = A_m2 := by
        cases ha : A_m2 with | mk id op i1 i2 =>
        rcases hAm2_consts with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · rw [ha] at hc1 hc2; dsimp at hc1 hc2
          simp [GateNode.substGate, hc1, hc2, Wire.substGate]
        · rw [ha] at hc1 hc2; dsimp at hc1 hc2
          simp [GateNode.substGate, hc1, hc2, Wire.substGate]
      have hWF_map : GatesWF (C_mid.gates.map fun g => g.substVar xj (.const b₂)) := by
        have hwf := (C_mid.substAffine_wf hWF_mid ⟨xj, ∅, b₂⟩).1
        have heq : (C_mid.substAffine ⟨xj, ∅, b₂⟩).gates =
            C_mid.gates.map (fun g => g.substVar xj (.const b₂)) := by
          simp [B2Dag.substAffine, Finset.toList_empty, buildXorChain, Wire.addConst]
        rwa [heq] at hwf
      have hm2 := mem_foldGateList_of_ne (.lit rCp' (b₂ + cCp')) hWF_map hAm2_in_map hCp_ne_A.symm
      rw [hM2_gates]; rwa [hAm2_subCp] at hm2
    let valA : ZMod 2 := (b₁ + aA) * (b₂ + bA) + cA
    have hAm2_ev : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x M₂.gates (.gate A.id) = valA := by
      intro x
      have h1 := B2Dag.evalBase_eq_of_mem x hWF_M2.1 hAm2_mem
      change B2Dag.evalBase x M₂.gates (.gate A.id) = A_m2.evalEnv (B2Dag.evalBase x M₂.gates) at h1
      rw [h1]
      have heq_env : A_m2.evalEnv (B2Dag.evalBase x M₂.gates) =
          A.evalEnv (fun r => if r = .var xi then b₁ else if r = .var xj then b₂ else 0) := by
        rcases hpairA with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
        · simp [A_m2, GateNode.substVar, GateNode.evalEnv, hi1A, hi2A, hq1, hq2,
            Wire.substVar, Wire.addConst, Wire.evalEnv, hne_ij.symm]
        · simp [A_m2, GateNode.substVar, GateNode.evalEnv, hi1A, hi2A, hq1, hq2,
            Wire.substVar, Wire.addConst, Wire.evalEnv, hne_ij.symm]
      rw [heq_env, handA.eval_eq]
      simp [valA, hne_ij.symm]
    have hAm2_var0 : ∀ v : Fin n, A_m2.reads (.var v) = 0 := by
      intro v
      rcases hAm2_consts with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · simp [GateNode.reads, hc1, hc2, Wire.reads]
      · simp [GateNode.reads, hc1, hc2, Wire.reads]
    have hAid_M2 : A.id ∈ gateIds M₂.gates := mem_gateIds_iff.mpr ⟨A_m2, hAm2_mem, rfl⟩
    let M₃ := M₂.foldGate A.id (.const valA)
    obtain ⟨hWF_M3, hlen_M3, heval_M3_at⟩ := M₂.foldGate_const_wf_and_eval_at hWF_M2 hAid_M2 valA
    obtain ⟨restAm2, hfAm2⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_M2.1 hAm2_mem
    change findGateSuffix A.id M₂.gates = some (A_m2, restAm2) at hfAm2
    have hused_M3 : M₃.usedVars ⊆ C.usedVars \ ({xi, xj} : Finset (Fin n)) :=
      Finset.Subset.trans
        (M₂.foldGate_usedVars_subset hWF_M2 hfAm2 fun v hv => by simp [Wire.reads] at hv)
        hused_M2
    have hM3_deg : ∀ v : Fin n, M₃.varDeg v = M₂.varDeg v := by
      intro v
      have ho := M₂.foldGate_outdeg hWF_M2 (.const valA) hfAm2 (r := .var v)
        (by intro hc; cases hc)
      have hw0 : (Wire.const valA : Wire n).reads (.var v) = 0 := rfl
      rw [hw0, hAm2_var0 v, Nat.mul_zero, add_zero, add_zero] at ho
      exact ho
    -- Track `D` into `M₂` and `M₃`: `D_mid1 = D.substGate B.id (.lit rB (b₁ + cB))` has inputs `(.gate A.id, .var xk)`!
    let D_mid1 := D.substGate B.id (.lit rB (b₁ + cB))
    have hsubA_id : subRef B.id rB (.gate A.id) = .gate A.id := by
      simp [subRef, hB_ne_A.symm]
    have hshiftA_0 : subShift (n := n) B.id (b₁ + cB) (.gate A.id) = 0 := by
      simp [subShift, hB_ne_A.symm]
    have handD_mid1 : IsAnd2Gate D_mid1 (.gate A.id) (.var xk)
        aD (bD + subShift B.id (b₁ + cB) u_D) cD := by
      have ha := isAnd2Gate_substGate_lit hi1D hi2D handD B.id rB (b₁ + cB)
        (by rw [hsubA_id, huD'_eq]; intro hc; cases hc)
      rw [hsubA_id, huD'_eq, hshiftA_0, add_zero] at ha
      exact ha
    have hi1D_mid1 : D_mid1.in1 =
        .lit (subRef B.id rB qd1) (nd1 + subShift B.id (b₁ + cB) qd1) := by
      dsimp [D_mid1, GateNode.substGate]; rw [hi1D]; exact wire_substGate_lit_eq _ _ _ _ _
    have hi2D_mid1 : D_mid1.in2 =
        .lit (subRef B.id rB qd2) (nd2 + subShift B.id (b₁ + cB) qd2) := by
      dsimp [D_mid1, GateNode.substGate]; rw [hi2D]; exact wire_substGate_lit_eq _ _ _ _ _
    have hDmid1_xj0 : D_mid1.reads (.var xj) = 0 := by
      rw [handD_mid1.reads_eq (.var xj)]; simp [hxk_ne_xj]
    have hDmid1_Cp0 : D_mid1.reads (.gate Cp.id) = 0 := by
      rw [handD_mid1.reads_eq (.gate Cp.id)]; simp [hCp_ne_A.symm]
    have hDmid1_in_M2 : D_mid1 ∈ M₂.gates := by
      let C₁ := C.substAffine ⟨xi, ∅, b₁⟩
      obtain ⟨hWF₁, hC₁_gates, _, _, _, _, _, _, _, _⟩ := substBit_props hWF hnorm xi b₁
      have hD_sub_xi : D.substVar xi (.const b₁) = D :=
        substVar_eq_self_of_reads_zero hi1D hi2D hD_xi0 (.const b₁)
      have hD_C1 : D ∈ C₁.gates := by rw [hC₁_gates, ← hD_sub_xi]; exact List.mem_map_of_mem hD_mem
      have hD_Cmid : D_mid1 ∈ C_mid.gates :=
        mem_foldGateList_of_ne (.lit rB (b₁ + cB)) hWF₁.1 hD_C1 hD_ne_B
      have hD_sub_xj : D_mid1.substVar xj (.const b₂) = D_mid1 :=
        substVar_eq_self_of_reads_zero hi1D_mid1 hi2D_mid1 hDmid1_xj0 (.const b₂)
      have hD_map : D_mid1 ∈ C_mid.gates.map (fun g => g.substVar xj (.const b₂)) := by
        rw [← hD_sub_xj]; exact List.mem_map_of_mem hD_Cmid
      have hD_sub_Cp : D_mid1.substGate Cp.id (.lit rCp' (b₂ + cCp')) = D_mid1 :=
        substGate_eq_self_of_reads_zero hi1D_mid1 hi2D_mid1 hDmid1_Cp0 _
      have hWF_map : GatesWF (C_mid.gates.map fun g => g.substVar xj (.const b₂)) := by
        have hwf := (C_mid.substAffine_wf hWF_mid ⟨xj, ∅, b₂⟩).1
        have heq : (C_mid.substAffine ⟨xj, ∅, b₂⟩).gates =
            C_mid.gates.map (fun g => g.substVar xj (.const b₂)) := by
          simp [B2Dag.substAffine, Finset.toList_empty, buildXorChain, Wire.addConst]
        rwa [heq] at hwf
      have hm := mem_foldGateList_of_ne (.lit rCp' (b₂ + cCp')) hWF_map hD_map hD_ne_Cp
      rw [hM2_gates]; rwa [hD_sub_Cp] at hm
    let D_m3 := D_mid1.substGate A.id (.const valA)
    have hDm3_mem : D_m3 ∈ M₃.gates :=
      mem_foldGateList_of_ne (.const valA) hWF_M2.1 hDmid1_in_M2 hD_ne_A
    have hcwD := collapseConstWire_of_isAnd2 handD_mid1 hi1D_mid1 hi2D_mid1
      (g' := D_m3) (u := valA) rfl
      (fun hq => by simp [D_m3, GateNode.substGate, hi1D_mid1, hq, Wire.substGate, Wire.addConst])
      (fun hq => by simp [D_m3, GateNode.substGate, hi2D_mid1, hq, Wire.substGate, Wire.addConst])
    let M₄ := M₃.foldGate D_m3.id (collapseConstWire D_m3)
    obtain ⟨hWF_M4, heval_M4, hused_M4, hlen_M4, hw_M3_M4, _⟩ :=
      foldGate_collapseConstWire_spec hWF_M3 hDm3_mem hcwD.1
    have hlen_tot : M₄.gates.length + 4 = C.gates.length := by
      change M₄.gates.length + 1 = M₃.gates.length at hlen_M4
      change M₃.gates.length + 1 = M₂.gates.length at hlen_M3
      omega
    have hgate_drop : (4 : ℝ) = (C.gates.length : ℝ) - (M₄.gates.length : ℝ) := by
      have hcast : (M₄.gates.length : ℝ) + 4 = (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
      linarith
    have hw_C_M3 :
        (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (M₃.varDeg v)) = 12 := by
      have hM3_eq_M2 : (Finset.univ.sum fun v => B2Dag.varWeight (M₃.varDeg v)) =
          (Finset.univ.sum fun v => B2Dag.varWeight (M₂.varDeg v)) :=
        Finset.sum_congr rfl fun v _ => by rw [hM3_deg v]
      rw [hM3_eq_M2]
      let Q : Finset (Fin n) := {xi, xj}
      have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
      have hrest0 : ((Finset.univ \ Q).sum fun v =>
          B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (M₂.varDeg v)) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hv
        rw [hM2_other v hv.1 hv.2, sub_self]
      have hQ12 : (Q.sum fun v =>
          B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (M₂.varDeg v)) = 12 := by
        dsimp [Q]
        rw [Finset.sum_pair hne_ij, hxi_deg2, hxj_deg2, hM2_xi0, hM2_xj0]
        simp [B2Dag.varWeight]; norm_num
      linarith
    refine ⟨M₄, hWF_M4, Finset.Subset.trans hused_M4 hused_M3,
      fun x hsat1 hsat2 => (heval_M4 x).trans
        ((heval_M3_at (hAm2_ev x)).trans (heval_M2 x hsat1 hsat2)),
      ?_⟩
    by_cases hhi : b₁ = b₁_hi ∧ b₂ = b₂_hi
    · rw [ite_pos_eq hhi]
      have hval_eq : valA = aD := by
        dsimp [valA]; rw [hhi.1, hhi.2]; exact hhi_val
      have hcw_const : collapseConstWire D_m3 = .const cD := hcwD.2.1 hval_eq
      obtain ⟨restDm3, hfDm3⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_M3.1 hDm3_mem
      have hM4_deg : ∀ v : Fin n, M₄.varDeg v + D_m3.reads (.var v) = M₃.varDeg v := by
        intro v
        have ho := M₃.foldGate_outdeg hWF_M3 (collapseConstWire D_m3) hfDm3
          (r := .var v) (by intro hc; cases hc)
        have hw0 : (collapseConstWire D_m3).reads (.var v) = 0 := by rw [hcw_const]; rfl
        rw [hw0, Nat.mul_zero, add_zero] at ho; exact ho
      have hDm3_xk1 : D_m3.reads (.var xk) = 1 := by
        rw [GateNode.reads_substGate D_mid1 A.id (.const valA) (by intro hc; cases hc),
          handD_mid1.reads_eq (.var xk)]
        simp [Wire.reads]
      have hM3_xk1 : M₃.varDeg xk = 1 :=
        (hM3_deg xk).trans ((hM2_other xk hxk_ne_xi hxk_ne_xj).trans hxk_deg1)
      have hM4_xk0 : M₄.varDeg xk = 0 := by have h := hM4_deg xk; omega
      have hw_M3_M4_hi :
          (29 : ℝ) / 5 ≤
            (Finset.univ.sum fun v => B2Dag.varWeight (M₃.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (M₄.varDeg v)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xk)]
        have h1 : B2Dag.varWeight (M₃.varDeg xk) - B2Dag.varWeight (M₄.varDeg xk) = (29 : ℝ) / 5 := by
          rw [hM3_xk1, hM4_xk0]; simp [B2Dag.varWeight]
        have h2 : 0 ≤ ((Finset.univ.erase xk).sum fun v =>
            B2Dag.varWeight (M₃.varDeg v) - B2Dag.varWeight (M₄.varDeg v)) := by
          refine Finset.sum_nonneg fun v _ => ?_
          have h := hM4_deg v
          linarith [B2Dag.varWeight_mono (by omega : M₄.varDeg v ≤ M₃.varDeg v)]
        linarith
      linarith
    · rw [ite_neg_eq hhi]
      linarith
  let Sbranch : ZMod 2 → ZMod 2 → NormState n := fun b₁ b₂ =>
    NormState.ofDag (hbranch4 b₁ b₂).choose (hbranch4 b₁ b₂).choose_spec.1
  refine ⟨mkPlan2_4way_ordered xi xj b₁_hi b₂_hi Sbranch, ?_⟩
  exact mkPlan2_4way_ordered_valid ⟨C, hWF, hnorm⟩ xi xj hne_ij b₁_hi b₂_hi Sbranch
    hxi_used hxj_used
    (fun b₁ b₂ => Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
      (hbranch4 b₁ b₂).choose_spec.2.1)
    (fun b₁ b₂ x hs1 hs2 => (NormState.ofDag_eval _ _ x).trans
      ((hbranch4 b₁ b₂).choose_spec.2.2.1 x hs1 hs2))
    (normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _ (hbranch4 b₁_hi b₂_hi).choose_spec.1
      fun _ _ => by simpa using (hbranch4 b₁_hi b₂_hi).choose_spec.2.2.2)
    (fun b₁ b₂ hne_hi => normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt _
      (hbranch4 b₁ b₂).choose_spec.1 fun _ _ => by
        have hb := (hbranch4 b₁ b₂).choose_spec.2.2.2
        have hite : (if b₁ = b₁_hi ∧ b₂ = b₂_hi then (109 : ℝ) / 5 else 79 / 5) = 79 / 5 := by
          simp [hne_hi]
        linarith)

/-! ### Subcase 5.2.2(d): `D` is `.xor2` on `(A, x_k)` (`2`-Way, `3`-Way, and `6`-Way Cascade) -/

lemma card_readersOf_eq_outdeg_of_le_one {n : ℕ} {M : B2Dag n} (hWF : M.WF) (r : BaseRef n)
    (hle1 : ∀ g ∈ M.gates, g.reads r ≤ 1) :
    (M.readersOf r).card = M.outdeg r := by
  dsimp [B2Dag.readersOf, B2Dag.outdeg]
  have haux : ∀ gs : List (GateNode n), GatesWF gs →
      (∀ g ∈ gs, g.reads r ≤ 1) →
      ((gs.filter fun g => decide (1 ≤ g.reads r)).map GateNode.id).toFinset.card =
        (gs.map (GateNode.reads r)).sum := by
    intro gs hwf hle
    induction gs with
    | nil => simp
    | cons g rest ih =>
        obtain ⟨hg_not_rest, _, hwf_rest⟩ := hwf
        have hle_g : g.reads r ≤ 1 := hle g (List.mem_cons_self ..)
        have hle_rest : ∀ g' ∈ rest, g'.reads r ≤ 1 :=
          fun g' hg' => hle g' (List.mem_cons_of_mem _ hg')
        have hih := ih hwf_rest hle_rest
        by_cases hpos : 1 ≤ g.reads r
        · have hg1 : g.reads r = 1 := by omega
          have hnot_mem : g.id ∉
              ((rest.filter fun g' => decide (1 ≤ g'.reads r)).map GateNode.id).toFinset := by
            simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
            rintro ⟨g', ⟨hg'_rest, _⟩, hgid⟩
            exact hg_not_rest (mem_gateIds_iff.mpr ⟨g', hg'_rest, hgid⟩)
          have hdec1 : decide (1 ≤ g.reads r) = true := decide_eq_true hpos
          rw [List.filter_cons, hdec1]
          simp only [ ↓reduceIte, List.map_cons, List.toFinset_cons,
            Finset.card_insert_of_notMem hnot_mem, List.sum_cons, hg1, hih]
          omega
        · have hg0 : g.reads r = 0 := by omega
          have hdec : decide (1 ≤ g.reads r) = false := decide_eq_false hpos
          rw [List.filter_cons, hdec]
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
            hg0, zero_add, hih]
  exact haux M.gates hWF.1 hle1

/-- For any two distinct gates `g₁, g₂ ∈ M.gates` (`g₁.id ≠ g₂.id`) in a well-formed `B2Dag`,
`g₁.reads (.var v) + g₂.reads (.var v) ≤ M.varDeg v`. -/
lemma two_gates_reads_le_varDeg {n : ℕ} {M : B2Dag n} (hWF : M.WF)
    {g₁ g₂ : GateNode n} (hm1 : g₁ ∈ M.gates) (hm2 : g₂ ∈ M.gates) (hne : g₁.id ≠ g₂.id)
    (v : Fin n) :
    g₁.reads (.var v) + g₂.reads (.var v) ≤ M.varDeg v := by
  dsimp [B2Dag.varDeg, B2Dag.outdeg]
  have haux : ∀ gs : List (GateNode n), GatesWF gs →
      g₁ ∈ gs → g₂ ∈ gs →
      g₁.reads (.var v) + g₂.reads (.var v) ≤ (gs.map (GateNode.reads (.var v))).sum := by
    intro gs hwf h1 h2
    induction gs with
    | nil => cases h1
    | cons g rest ih =>
        obtain ⟨hg_not, _, hwf_r⟩ := hwf
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp h1 with rfl | h1'
        · rcases List.mem_cons.mp h2 with h2eq | h2'
          · exact absurd (congrArg GateNode.id h2eq).symm hne
          · have hle2 : g₂.reads (.var v) ≤ (rest.map (GateNode.reads (.var v))).sum :=
              List.le_sum_of_mem (List.mem_map_of_mem h2')
            omega
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · have hle1 : g₁.reads (.var v) ≤ (rest.map (GateNode.reads (.var v))).sum :=
              List.le_sum_of_mem (List.mem_map_of_mem h1')
            omega
          · have hih := ih hwf_r h1' h2'
            omega
  exact haux M.gates hWF.1 hm1 hm2

/-- In any well-formed `B2Dag`, given two gates `G₁, G₂ ∈ M.gates` with `G₁.id ≠ G₂.id`, at least
one of them does not read the other (`G₁.reads (.gate G₂.id) = 0 ∨ G₂.reads (.gate G₁.id) = 0`). -/
lemma gatesWF_acyclic_pair {n : ℕ} {M : B2Dag n} (hWF : M.WF)
    {G₁ G₂ : GateNode n} (hm1 : G₁ ∈ M.gates) (hm2 : G₂ ∈ M.gates) (hne : G₁.id ≠ G₂.id) :
    G₁.reads (.gate G₂.id) = 0 ∨ G₂.reads (.gate G₁.id) = 0 := by
  have haux : ∀ gs : List (GateNode n), GatesWF gs →
      G₁ ∈ gs → G₂ ∈ gs →
      G₁.reads (.gate G₂.id) = 0 ∨ G₂.reads (.gate G₁.id) = 0 := by
    intro gs hwf h1 h2
    induction gs with
    | nil => cases h1
    | cons g rest ih =>
        obtain ⟨hg_not, _, hwf_r⟩ := hwf
        rcases List.mem_cons.mp h1 with rfl | h1'
        · rcases List.mem_cons.mp h2 with h2eq | h2'
          · exact absurd (congrArg GateNode.id h2eq).symm hne
          · right
            obtain ⟨rest2, hf2⟩ := B2Dag.findGateSuffix_of_mem_wf hwf_r h2'
            obtain ⟨_, _, _, hval2, _, _, hsub2⟩ := findGateSuffix_some_props hwf_r hf2
            have hnot2 : G₁.id ∉ gateIds rest2 := fun hm =>
              hg_not (Finset.mem_of_mem_erase (hsub2 hm))
            exact GateNode.reads_gate_zero_of_valid hnot2 hval2
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · left
            obtain ⟨rest1, hf1⟩ := B2Dag.findGateSuffix_of_mem_wf hwf_r h1'
            obtain ⟨_, _, _, hval1, _, _, hsub1⟩ := findGateSuffix_some_props hwf_r hf1
            have hnot1 : G₂.id ∉ gateIds rest1 := fun hm =>
              hg_not (Finset.mem_of_mem_erase (hsub1 hm))
            exact GateNode.reads_gate_zero_of_valid hnot1 hval1
          · exact ih hwf_r h1' h2'
  exact haux M.gates hWF.1 hm1 hm2

/-- When two gates `H₁, H₂ ∈ M.gates` (`H₁.id ≠ H₂.id`) both have `hasConstInput`, `H₂` reads `0`
variables, and `H₁` reads at most one variable `u₁`, sequentially folding `H₁` then `H₂` deletes
`2` gates and loses at most `1/5` in total `varWeight`. -/
lemma foldChainedPair_spec {n : ℕ} {M : B2Dag n} (hWF : M.WF)
    {H₁ H₂ : GateNode n} (hH₁_mem : H₁ ∈ M.gates) (hH₂_mem : H₂ ∈ M.gates)
    (hne12 : H₁.id ≠ H₂.id)
    (hH₁_const : hasConstInput H₁) (hH₂_const : hasConstInput H₂)
    (hH₂_var0 : ∀ v : Fin n, H₂.reads (.var v) = 0)
    (hex_u : ∀ v : Fin n, 1 ≤ H₁.reads (.var v) →
      ∃ u : Fin n, v = u ∧ ∀ w : Fin n, w ≠ u → H₁.reads (.var w) = 0) :
    ∃ M'' : B2Dag n,
      M''.WF ∧
      (∀ x : Fin n → ZMod 2, M''.eval x = M.eval x) ∧
      M''.usedVars ⊆ M.usedVars ∧
      M''.gates.length + 2 = M.gates.length ∧
      -(1 : ℝ) / 5 ≤
        (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (M''.varDeg v)) := by
  let w₁ := collapseConstWire H₁
  let M' := M.foldGate H₁.id w₁
  obtain ⟨hWF', heval', hused', hlen', _, hpres'⟩ :=
    foldGate_collapseConstWire_spec hWF hH₁_mem hH₁_const
  obtain ⟨H₂', hH₂'_mem, hH₂'_id, hH₂'_const⟩ := hpres' hH₂_mem hne12.symm hH₂_const
  have hH₂'_eq : H₂' = H₂.substGate H₁.id w₁ := by
    obtain ⟨g, hg_mem, _, rfl⟩ := mem_foldGateList_inv hWF.1 hH₂'_mem
    have hgeq := gate_eq_of_mem_wf hWF.1 hg_mem hH₂_mem hH₂'_id
    rw [hgeq]
  let w₂ := collapseConstWire H₂'
  let M'' := M'.foldGate H₂'.id w₂
  obtain ⟨hWF'', heval'', hused'', hlen'', _, _⟩ :=
    foldGate_collapseConstWire_spec hWF' hH₂'_mem hH₂'_const
  obtain ⟨rest₁, hf₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hH₁_mem
  obtain ⟨rest₂, hf₂⟩ := B2Dag.findGateSuffix_of_mem_wf hWF'.1 hH₂'_mem
  obtain ⟨_, _, hr_w1⟩ := collapseConstWire_spec hH₁_const
  obtain ⟨_, _, hr_w2⟩ := collapseConstWire_spec hH₂'_const
  have hdeg_le_of_H1_0 : ∀ v : Fin n, H₁.reads (.var v) = 0 → M''.varDeg v ≤ M.varDeg v := by
    intro v hv0
    have hw1_0 : w₁.reads (.var v) = 0 := by
      by_contra hp; have := hr_w1 (.var v) (Nat.pos_of_ne_zero hp); omega
    have hH2'_0 : H₂'.reads (.var v) = 0 := by
      rw [hH₂'_eq, GateNode.reads_substGate H₂ H₁.id w₁ (by intro hc; cases hc),
        hH₂_var0 v, hw1_0, Nat.mul_zero]
    have hw2_0 : w₂.reads (.var v) = 0 := by
      by_contra hp; have := hr_w2 (.var v) (Nat.pos_of_ne_zero hp); omega
    have ho1 := M.foldGate_outdeg hWF w₁ hf₁ (r := .var v) (by intro hc; cases hc)
    have ho2 := M'.foldGate_outdeg hWF' w₂ hf₂ (r := .var v) (by intro hc; cases hc)
    rw [hw1_0, Nat.mul_zero, add_zero] at ho1
    rw [hw2_0, Nat.mul_zero, add_zero] at ho2
    change M'.varDeg v + H₁.reads (.var v) = M.varDeg v at ho1
    change M''.varDeg v + H₂'.reads (.var v) = M'.varDeg v at ho2
    omega
  refine ⟨M'', hWF'', fun x => (heval'' x).trans (heval' x),
    Finset.Subset.trans hused'' hused', ?_, ?_⟩
  · change M''.gates.length + 1 = M'.gates.length at hlen''
    change M'.gates.length + 1 = M.gates.length at hlen'
    omega
  · by_cases hex : ∃ v : Fin n, 1 ≤ H₁.reads (.var v)
    · obtain ⟨v₀, hv₀⟩ := hex
      obtain ⟨u, rfl, hother0⟩ := hex_u v₀ hv₀
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      have hu_pos : 1 ≤ M.varDeg v₀ := by
        have hle : H₁.reads (.var v₀) ≤ (M.gates.map (GateNode.reads (.var v₀))).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hH₁_mem)
        change H₁.reads (.var v₀) ≤ M.varDeg v₀ at hle
        omega
      have hu_drop : -(1 : ℝ) / 5 ≤
          B2Dag.varWeight (M.varDeg v₀) - B2Dag.varWeight (M''.varDeg v₀) :=
        B2Dag.varWeight_pos_drop_ge hu_pos
      have hrest_nn : 0 ≤ ((Finset.univ.erase v₀).sum fun v =>
          B2Dag.varWeight (M.varDeg v) - B2Dag.varWeight (M''.varDeg v)) := by
        refine Finset.sum_nonneg fun v hv => ?_
        linarith [B2Dag.varWeight_mono (hdeg_le_of_H1_0 v (hother0 v (Finset.mem_erase.mp hv).1))]
      linarith
    · push Not at hex
      rw [← Finset.sum_sub_distrib]
      have hnn : 0 ≤ (Finset.univ.sum fun v =>
          B2Dag.varWeight (M.varDeg v) - B2Dag.varWeight (M''.varDeg v)) := by
        refine Finset.sum_nonneg fun v _ => ?_
        have hv0 : H₁.reads (.var v) = 0 := by have := hex v; omega
        linarith [B2Dag.varWeight_mono (hdeg_le_of_H1_0 v hv0)]
      linarith

/-- Standalone consumer classifier for `5.2.2(d-ii)`: classifies `H.substGate bid (.lit rB neg_lo)`
(when it reads `.gate did` once) simultaneously with `H.substGate bid (.lit rB neg_hi)`. -/
lemma classify_indep_consumer {n : ℕ} {C : B2Dag n} (hnorm : C.normStep = none)
    {H : GateNode n} (hH_m : H ∈ C.gates)
    (bid did : ℕ) (rB : BaseRef n) (neg_lo neg_hi : ZMod 2)
    (hHlo_D1 : (H.substGate bid (.lit rB neg_lo)).reads (.gate did) = 1) :
    ∃ u : BaseRef n, u ≠ .gate did ∧
      ((∃ (c_lo c_hi : ZMod 2),
          IsXor2Gate (H.substGate bid (.lit rB neg_lo)) (.gate did) u c_lo ∧
          IsXor2Gate (H.substGate bid (.lit rB neg_hi)) (.gate did) u c_hi) ∨
       (∃ (a_lo b_lo' c_g : ZMod 2),
          IsAnd2Gate (H.substGate bid (.lit rB neg_lo)) (.gate did) u a_lo b_lo' c_g)) := by
  obtain ⟨qh1, nh1, qh2, nh2, hi1H, hi2H, _, hreadsH⟩ := C.gate_lit_inputs_of_norm hnorm hH_m
  let H_lo := H.substGate bid (.lit rB neg_lo)
  have hi1_lo : H_lo.in1 = .lit (subRef bid rB qh1) (nh1 + subShift bid neg_lo qh1) := by
    dsimp [H_lo, GateNode.substGate]; rw [hi1H]; exact wire_substGate_lit_eq _ _ _ _ _
  have hi2_lo : H_lo.in2 = .lit (subRef bid rB qh2) (nh2 + subShift bid neg_lo qh2) := by
    dsimp [H_lo, GateNode.substGate]; rw [hi2H]; exact wire_substGate_lit_eq _ _ _ _ _
  have hsub_ne : subRef bid rB qh1 ≠ subRef bid rB qh2 := by
    intro hsame
    change H_lo.reads (.gate did) = 1 at hHlo_D1
    simp only [GateNode.reads, hi1_lo, hi2_lo, Wire.reads] at hHlo_D1
    rw [hsame] at hHlo_D1
    split_ifs at hHlo_D1 <;> omega
  rcases C.gate_xor2_or_and2_of_norm hnorm hH_m with
    ⟨p₁, p₂, cg, hclH⟩ | ⟨p₁, p₂, ag, bg, cg, hclH⟩
  · have hx := isXor2Gate_of_classify hclH
    have hp_ne := hx.ne_inputs
    have hp1_r : H.reads p₁ = 1 := by rw [hx.reads_eq p₁]; simp [Ne.symm hp_ne]
    have hp2_r : H.reads p₂ = 1 := by rw [hx.reads_eq p₂]; simp [hp_ne]
    rw [hreadsH p₁] at hp1_r; rw [hreadsH p₂] at hp2_r
    have hpair_p : (qh1 = p₁ ∧ qh2 = p₂) ∨ (qh1 = p₂ ∧ qh2 = p₁) := by
      by_cases h1 : qh1 = p₁
      · subst h1
        have h2 : qh2 = p₂ := by by_contra hc; simp [hp_ne, hc] at hp2_r
        exact Or.inl ⟨rfl, h2⟩
      · have h2 : qh2 = p₁ := by by_contra hc; simp [h1, hc] at hp1_r
        subst h2
        have h1' : qh1 = p₂ := by by_contra hc; simp [hc, hp_ne] at hp2_r
        exact Or.inr ⟨h1', rfl⟩
    have hsub_p_ne : subRef bid rB p₁ ≠ subRef bid rB p₂ := by
      rcases hpair_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsub_ne
      · exact hsub_ne.symm
    have hx_lo := isXor2Gate_substGate_lit hi1H hi2H hx bid rB neg_lo hsub_p_ne
    have hx_hi := isXor2Gate_substGate_lit hi1H hi2H hx bid rB neg_hi hsub_p_ne
    have hr_lo := hx_lo.reads_eq (.gate did)
    rw [hHlo_D1] at hr_lo
    by_cases hd1 : subRef bid rB p₁ = .gate did
    · refine ⟨subRef bid rB p₂, fun hc => hsub_p_ne (hd1.trans hc.symm),
        Or.inl ⟨cg + subShift bid neg_lo p₁ + subShift bid neg_lo p₂,
          cg + subShift bid neg_hi p₁ + subShift bid neg_hi p₂, ?_, ?_⟩⟩
      · rwa [hd1] at hx_lo
      · rwa [hd1] at hx_hi
    · have hd2 : subRef bid rB p₂ = .gate did := by by_contra hc; simp [hd1, hc] at hr_lo
      refine ⟨subRef bid rB p₁, fun hc => hsub_p_ne (hc.trans hd2.symm),
        Or.inl ⟨cg + subShift bid neg_lo p₁ + subShift bid neg_lo p₂,
          cg + subShift bid neg_hi p₁ + subShift bid neg_hi p₂, ?_, ?_⟩⟩
      · rw [hd2] at hx_lo; exact hx_lo.symm
      · rw [hd2] at hx_hi; exact hx_hi.symm
  · have ha := isAnd2Gate_of_classify hclH
    have hp_ne := ha.ne_inputs
    have hp1_r : H.reads p₁ = 1 := by rw [ha.reads_eq p₁]; simp [Ne.symm hp_ne]
    have hp2_r : H.reads p₂ = 1 := by rw [ha.reads_eq p₂]; simp [hp_ne]
    rw [hreadsH p₁] at hp1_r; rw [hreadsH p₂] at hp2_r
    have hpair_p : (qh1 = p₁ ∧ qh2 = p₂) ∨ (qh1 = p₂ ∧ qh2 = p₁) := by
      by_cases h1 : qh1 = p₁
      · subst h1
        have h2 : qh2 = p₂ := by by_contra hc; simp [hp_ne, hc] at hp2_r
        exact Or.inl ⟨rfl, h2⟩
      · have h2 : qh2 = p₁ := by by_contra hc; simp [h1, hc] at hp1_r
        subst h2
        have h1' : qh1 = p₂ := by by_contra hc; simp [hc, hp_ne] at hp2_r
        exact Or.inr ⟨h1', rfl⟩
    have hsub_p_ne : subRef bid rB p₁ ≠ subRef bid rB p₂ := by
      rcases hpair_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsub_ne
      · exact hsub_ne.symm
    have ha_lo := isAnd2Gate_substGate_lit hi1H hi2H ha bid rB neg_lo hsub_p_ne
    have hr_lo := ha_lo.reads_eq (.gate did)
    rw [hHlo_D1] at hr_lo
    by_cases hd1 : subRef bid rB p₁ = .gate did
    · refine ⟨subRef bid rB p₂, fun hc => hsub_p_ne (hd1.trans hc.symm),
        Or.inr ⟨ag + subShift bid neg_lo p₁, bg + subShift bid neg_lo p₂, cg, ?_⟩⟩
      rwa [hd1] at ha_lo
    · have hd2 : subRef bid rB p₂ = .gate did := by by_contra hc; simp [hd1, hc] at hr_lo
      refine ⟨subRef bid rB p₁, fun hc => hsub_p_ne (hc.trans hd2.symm),
        Or.inr ⟨bg + subShift bid neg_lo p₂, ag + subShift bid neg_lo p₁, cg, ?_⟩⟩
      rw [hd2] at ha_lo; exact ha_lo.symm

end TruthMines.Results.B2AffineCorrelation26n
