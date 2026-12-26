module

public import TruthMines.Results.B2AffineCorrelation26n.SplittingPrimitives

@[expose] public section

/-!
# `Lemma 3AN.2` — Cases `0`, `1`, `2`, `3` and First Non-`T_{1-⊕}` `AND`-Gate Finder

This module proves Cases `0`, `1`, `2` (`2.1` & `2.2`), and `3` (`3.1` & `3.2`) of the mixed-depth
pure-affine `8.6`-gain splitting lemma (`Lemma 3AN.2`), together with the bottom-up existence
theorem extracting the first non-`T_{1-⊕}` internal gate as an `AND`-gate `A` fed by two disjoint
exclusive `1-XOR` trees whenever Cases `0` and `3` do not apply.
-/

namespace TruthMines.Results.B2AffineCorrelation26n

open Classical

/-! ### Symmetric `XOR`-2 and `AND`-2 Gate Specifications -/

/-- Order-symmetric specification of a normalized 2-input `XOR` gate `r₁ ⊕ r₂ ⊕ c`. -/
structure IsXor2Gate {n : ℕ} (g : GateNode n) (r₁ r₂ : BaseRef n) (c : ZMod 2) : Prop where
  ne_inputs : r₁ ≠ r₂
  eval_eq : ∀ env : BaseRef n → ZMod 2, g.evalEnv env = env r₁ + env r₂ + c
  reads_eq : ∀ r : BaseRef n, g.reads r = (if r₁ = r then 1 else 0) + (if r₂ = r then 1 else 0)

lemma isXor2Gate_of_classify {n : ℕ} {g : GateNode n} {r₁ r₂ : BaseRef n} {c : ZMod 2}
    (h : classifyGate g = .xor2 r₁ r₂ c) :
    IsXor2Gate g r₁ r₂ c := by
  obtain ⟨hne, hev, hr⟩ := classifyGate_xor2_spec h
  exact ⟨hne, hev, hr⟩

lemma IsXor2Gate.symm {n : ℕ} {g : GateNode n} {r₁ r₂ : BaseRef n} {c : ZMod 2}
    (h : IsXor2Gate g r₁ r₂ c) :
    IsXor2Gate g r₂ r₁ c :=
  ⟨h.ne_inputs.symm,
   fun env => by rw [h.eval_eq env, add_comm (env r₁) (env r₂)],
   fun r => by rw [h.reads_eq r, Nat.add_comm]⟩

/-- Order-symmetric specification of a normalized 2-input `AND` gate `(r₁ ⊕ a)(r₂ ⊕ b) ⊕ c`. -/
structure IsAnd2Gate {n : ℕ} (g : GateNode n) (r₁ r₂ : BaseRef n) (a b c : ZMod 2) : Prop where
  ne_inputs : r₁ ≠ r₂
  eval_eq : ∀ env : BaseRef n → ZMod 2, g.evalEnv env = (env r₁ + a) * (env r₂ + b) + c
  reads_eq : ∀ r : BaseRef n, g.reads r = (if r₁ = r then 1 else 0) + (if r₂ = r then 1 else 0)

lemma isAnd2Gate_of_classify {n : ℕ} {g : GateNode n} {r₁ r₂ : BaseRef n} {a b c : ZMod 2}
    (h : classifyGate g = .and2 r₁ r₂ a b c) :
    IsAnd2Gate g r₁ r₂ a b c := by
  obtain ⟨hne, hev, hr⟩ := classifyGate_and2_spec h
  exact ⟨hne, hev, hr⟩

lemma IsAnd2Gate.symm {n : ℕ} {g : GateNode n} {r₁ r₂ : BaseRef n} {a b c : ZMod 2}
    (h : IsAnd2Gate g r₁ r₂ a b c) :
    IsAnd2Gate g r₂ r₁ b a c :=
  ⟨h.ne_inputs.symm,
   fun env => by rw [h.eval_eq env, mul_comm],
   fun r => by rw [h.reads_eq r, Nat.add_comm]⟩

lemma Wire.valid_lit_zero {n : ℕ} {defined : Finset ℕ} {r : BaseRef n} {neg : ZMod 2}
    (h : (Wire.lit r neg).Valid defined) :
    (Wire.lit r 0).Valid defined := by
  cases r <;> exact h

lemma zmod2_ne_imp_eq_add_one {u a : ZMod 2} (hne : u ≠ a) : u = a + 1 := by
  rcases zmod2_cases u with rfl | rfl <;>
    rcases zmod2_cases a with rfl | rfl
  all_goals first | exact False.elim (hne rfl) | decide

/-- Measure-drop bridge from `S : NormState n` to `NormState.ofDag D hWFD`. -/
lemma normState_mu_drop_of_dag {n : ℕ} (S : NormState n) (hntS : S.nontrivialS = true)
    (D : B2Dag n) (hWFD : D.WF) {a : ℝ}
    (hbound : D.isNontrivial = true →
      (∃ gid : ℕ, D.out.reads (.gate gid) = 1) →
      a ≤ ((S.1.gates.length : ℝ) - (D.gates.length : ℝ)) +
        ((Finset.univ.sum fun v => B2Dag.varWeight (S.1.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)))) :
    (NormState.ofDag D hWFD).nontrivialS = true →
      a ≤ S.muS - (NormState.ofDag D hWFD).muS := by
  intro hnt'
  obtain ⟨hD_nt, hD_out⟩ := NormState.ofDag_nontrivial_imp D hWFD hnt'
  have hle : (NormState.ofDag D hWFD).muS ≤ D.mu := NormState.ofDag_mu_le D hWFD
  have hmuS : S.muS = (S.1.gates.length : ℝ) +
      Finset.univ.sum (fun v => B2Dag.varWeight (S.1.varDeg v)) :=
    B2Dag.mu_eq_of_nontrivial hntS
  have hmuD : D.mu = (D.gates.length : ℝ) +
      Finset.univ.sum (fun v => B2Dag.varWeight (D.varDeg v)) :=
    B2Dag.mu_eq_of_nontrivial hD_nt
  have hb := hbound hD_nt hD_out
  linarith

/-- Determine the exact `collapseConstWire` of a gate `g'` obtained from `IsAnd2Gate g r₁ r₂ a b c`
by replacing `r₁`'s wire `(r₁, n₁)` with `.const (u + n₁)`. -/
lemma collapseConstWire_of_isAnd2 {n : ℕ} {g g' : GateNode n}
    {r₁ r₂ : BaseRef n} {a b c u : ZMod 2}
    (hand : IsAnd2Gate g r₁ r₂ a b c)
    {q₁ q₂ : BaseRef n} {n₁ n₂ : ZMod 2}
    (hin1 : g.in1 = .lit q₁ n₁) (hin2 : g.in2 = .lit q₂ n₂)
    (hop : g'.op = g.op)
    (h1_const : q₁ = r₁ → g'.in1 = .const (u + n₁))
    (h2_const : q₂ = r₁ → g'.in2 = .const (u + n₂)) :
    hasConstInput g' ∧
    (u = a → collapseConstWire g' = .const c) ∧
    (u ≠ a →
      (q₁ = r₂ → g'.in1 = .lit r₂ n₁) →
      (q₂ = r₂ → g'.in2 = .lit r₂ n₂) →
      collapseConstWire g' = .lit r₂ (b + c)) := by
  have hr1_one : g.reads r₁ = 1 := by
    rw [hand.reads_eq r₁, ite_pos_eq rfl, ite_neg_eq hand.ne_inputs.symm]
  have hr2_one : g.reads r₂ = 1 := by
    rw [hand.reads_eq r₂, ite_neg_eq hand.ne_inputs, ite_pos_eq rfl]
  have hq_cases : (q₁ = r₁ ∧ q₂ = r₂) ∨ (q₁ = r₂ ∧ q₂ = r₁) := by
    have hraw : ∀ r : BaseRef n, g.reads r = (if q₁ = r then 1 else 0) + (if q₂ = r then 1 else 0) := by
      intro r; simp [GateNode.reads, hin1, hin2, Wire.reads]
    have h1 := hraw r₁; rw [hr1_one] at h1
    have h2 := hraw r₂; rw [hr2_one] at h2
    by_cases hq11 : q₁ = r₁
    · subst hq11
      have hq21 : q₂ ≠ q₁ := by
        intro hc; subst hc; simp at h1
      have hq22 : q₂ = r₂ := by
        by_cases h : q₂ = r₂
        · exact h
        · simp [hand.ne_inputs, h] at h2
      exact Or.inl ⟨rfl, hq22⟩
    · have hq21 : q₂ = r₁ := by
        by_cases h : q₂ = r₁
        · exact h
        · simp [hq11, h] at h1
      subst hq21
      have hq12 : q₁ = r₂ := by
        by_cases h : q₁ = r₂
        · exact h
        · simp [h, hand.ne_inputs] at h2
      exact Or.inr ⟨hq12, rfl⟩
  have hconst : hasConstInput g' := by
    rcases hq_cases with ⟨hq1, _⟩ | ⟨_, hq2⟩
    · exact Or.inl ⟨u + n₁, h1_const hq1⟩
    · exact Or.inr ⟨u + n₂, h2_const hq2⟩
  have hev_cw := (collapseConstWire_spec hconst).1
  refine ⟨hconst, ?_, ?_⟩
  · rintro rfl
    refine wire_eq_const_of_evalEnv fun env => ?_
    rw [← hev_cw env]
    rcases hq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let env' : BaseRef n → ZMod 2 := fun r =>
        if r = q₁ then u else if r = q₂ then g'.in2.evalEnv env + n₂ else 0
      have hq1_ev : env' q₁ = u := by simp [env']
      have hq2_ne : q₂ ≠ q₁ := hand.ne_inputs.symm
      have hq2_ev : env' q₂ = g'.in2.evalEnv env + n₂ := by
        dsimp [env']; rw [ite_neg_eq hq2_ne, ite_pos_eq rfl]
      have hcancel2 : (g'.in2.evalEnv env + n₂) + n₂ = g'.in2.evalEnv env := by
        rw [add_assoc, zmod2_add_self, add_zero]
      have hg_ev2 := hand.eval_eq env'
      dsimp [GateNode.evalEnv] at hg_ev2 ⊢
      rw [hin1, hin2] at hg_ev2
      dsimp [Wire.evalEnv] at hg_ev2
      rw [hq1_ev, hq2_ev, hcancel2] at hg_ev2
      rw [hop, h1_const rfl]
      change g.op (u + n₁) (g'.in2.evalEnv env) = c
      rw [hg_ev2, zmod2_add_self, zero_mul, zero_add]
    · let env' : BaseRef n → ZMod 2 := fun r =>
        if r = q₂ then u else if r = q₁ then g'.in1.evalEnv env + n₁ else 0
      have hq2_ev : env' q₂ = u := by simp [env']
      have hq1_ne : q₁ ≠ q₂ := hand.ne_inputs.symm
      have hq1_ev : env' q₁ = g'.in1.evalEnv env + n₁ := by
        dsimp [env']; rw [ite_neg_eq hq1_ne, ite_pos_eq rfl]
      have hcancel1 : (g'.in1.evalEnv env + n₁) + n₁ = g'.in1.evalEnv env := by
        rw [add_assoc, zmod2_add_self, add_zero]
      have hg_ev2 := hand.eval_eq env'
      dsimp [GateNode.evalEnv] at hg_ev2 ⊢
      rw [hin1, hin2] at hg_ev2
      dsimp [Wire.evalEnv] at hg_ev2
      rw [hq1_ev, hq2_ev, hcancel1] at hg_ev2
      rw [hop, h2_const rfl]
      change g.op (g'.in1.evalEnv env) (u + n₂) = c
      rw [hg_ev2, zmod2_add_self, zero_mul, zero_add]
  · intro hne h1_lit h2_lit
    have hu : u = a + 1 := zmod2_ne_imp_eq_add_one hne
    have hua : u + a = 1 := by
      rw [hu, add_comm a 1, add_assoc, zmod2_add_self, add_zero]
    refine wire_eq_lit_of_evalEnv fun env => ?_
    rw [← hev_cw env]
    let env' : BaseRef n → ZMod 2 := fun r => if r = r₁ then u else env r
    have hr1_ev : env' r₁ = u := by simp [env']
    have hr2_ev : env' r₂ = env r₂ := by simp [env', hand.ne_inputs.symm]
    have hg_ev := hand.eval_eq env'
    dsimp [GateNode.evalEnv] at hg_ev ⊢
    rw [hin1, hin2] at hg_ev
    dsimp [Wire.evalEnv] at hg_ev
    rcases hq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hr1_ev, hr2_ev] at hg_ev
      rw [hop, h1_const rfl, h2_lit rfl]
      dsimp [Wire.evalEnv]
      rw [hg_ev, hua, one_mul, add_assoc]
    · rw [hr1_ev, hr2_ev] at hg_ev
      rw [hop, h1_lit rfl, h2_const rfl]
      dsimp [Wire.evalEnv]
      rw [hg_ev, hua, one_mul, add_assoc]

/-- Determine the exact `collapseConstWire` of a gate `g'` obtained from `IsXor2Gate g r₁ r₂ c`
by replacing `r₁`'s wire `(r₁, n₁)` with `.const (u + n₁)` and keeping `r₂`'s wire. -/
lemma collapseConstWire_of_isXor2 {n : ℕ} {g g' : GateNode n}
    {r₁ r₂ : BaseRef n} {c u : ZMod 2}
    (hxor : IsXor2Gate g r₁ r₂ c)
    {q₁ q₂ : BaseRef n} {n₁ n₂ : ZMod 2}
    (hin1 : g.in1 = .lit q₁ n₁) (hin2 : g.in2 = .lit q₂ n₂)
    (hop : g'.op = g.op)
    (h1_const : q₁ = r₁ → g'.in1 = .const (u + n₁))
    (h2_const : q₂ = r₁ → g'.in2 = .const (u + n₂))
    (h1_lit : q₁ = r₂ → g'.in1 = .lit r₂ n₁)
    (h2_lit : q₂ = r₂ → g'.in2 = .lit r₂ n₂) :
    hasConstInput g' ∧ collapseConstWire g' = .lit r₂ (u + c) := by
  have hr1_one : g.reads r₁ = 1 := by
    rw [hxor.reads_eq r₁, ite_pos_eq rfl, ite_neg_eq hxor.ne_inputs.symm]
  have hr2_one : g.reads r₂ = 1 := by
    rw [hxor.reads_eq r₂, ite_neg_eq hxor.ne_inputs, ite_pos_eq rfl]
  have hq_cases : (q₁ = r₁ ∧ q₂ = r₂) ∨ (q₁ = r₂ ∧ q₂ = r₁) := by
    have hraw : ∀ r : BaseRef n, g.reads r = (if q₁ = r then 1 else 0) + (if q₂ = r then 1 else 0) := by
      intro r; simp [GateNode.reads, hin1, hin2, Wire.reads]
    have h1 := hraw r₁; rw [hr1_one] at h1
    have h2 := hraw r₂; rw [hr2_one] at h2
    by_cases hq11 : q₁ = r₁
    · subst hq11
      have hq22 : q₂ = r₂ := by
        by_cases h : q₂ = r₂
        · exact h
        · simp [hxor.ne_inputs, h] at h2
      exact Or.inl ⟨rfl, hq22⟩
    · have hq21 : q₂ = r₁ := by
        by_cases h : q₂ = r₁
        · exact h
        · simp [hq11, h] at h1
      subst hq21
      have hq12 : q₁ = r₂ := by
        by_cases h : q₁ = r₂
        · exact h
        · simp [h, hxor.ne_inputs] at h2
      exact Or.inr ⟨hq12, rfl⟩
  have hconst : hasConstInput g' := by
    rcases hq_cases with ⟨hq1, _⟩ | ⟨_, hq2⟩
    · exact Or.inl ⟨u + n₁, h1_const hq1⟩
    · exact Or.inr ⟨u + n₂, h2_const hq2⟩
  have hev_cw := (collapseConstWire_spec hconst).1
  refine ⟨hconst, wire_eq_lit_of_evalEnv fun env => ?_⟩
  rw [← hev_cw env]
  let env' : BaseRef n → ZMod 2 := fun r => if r = r₁ then u else env r
  have hr1_ev : env' r₁ = u := by simp [env']
  have hr2_ev : env' r₂ = env r₂ := by simp [env', hxor.ne_inputs.symm]
  have hg_ev := hxor.eval_eq env'
  dsimp [GateNode.evalEnv] at hg_ev ⊢
  rw [hin1, hin2] at hg_ev
  dsimp [Wire.evalEnv] at hg_ev
  rcases hq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hr1_ev, hr2_ev] at hg_ev
    rw [hop, h1_const rfl, h2_lit rfl]
    dsimp [Wire.evalEnv]
    rw [hg_ev, add_comm u (env q₂), add_assoc]
  · rw [hr1_ev, hr2_ev] at hg_ev
    rw [hop, h1_lit rfl, h2_const rfl]
    dsimp [Wire.evalEnv]
    rw [hg_ev, add_comm u (env q₁), add_assoc]

/-- Every leaf variable `v ∈ lvs.toFinset` of a global exclusive `1-XOR` tree at an input `r_T`
read by some gate `G ∈ C.gates` has `1 ≤ C.varDeg v` (and hence `v ∈ C.usedVars`). -/
lemma pos_varDeg_of_mem_exclTree_input {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {G : GateNode n} (hG : G ∈ C.gates) {r_T : BaseRef n} (hGr : 1 ≤ G.reads r_T)
    (hval_r : (Wire.lit r_T 0).Valid (gateIds C.gates))
    {ids : Finset ℕ} {lvs : List (Fin n)} {c_T : ZMod 2}
    (ht : exclTreeOfRef C.isExclGate C.gates r_T = some (ids, lvs, c_T))
    {v : Fin n} (hv : v ∈ lvs.toFinset) :
    1 ≤ C.varDeg v := by
  cases r_T with
  | var j =>
      have hht : lvs = [j] := by
        cases hgs : C.gates with
        | nil => rw [hgs] at hG; cases hG
        | cons _ _ =>
            rw [hgs] at ht
            simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
            exact ht.2.1.symm
      subst hht
      have hvj : v = j := by simpa using hv
      subst hvj
      have hle : G.reads (.var v) ≤ C.varDeg v :=
        List.le_sum_of_mem (List.mem_map_of_mem hG)
      omega
  | gate rootId =>
      obtain ⟨_, _, _, _, hv_T, _⟩ := exclTreeOfRef_props C.isExclGate hWF.1 hval_r ht
      have h1 := hv_T v
      have hwr0 : (Wire.lit (.gate rootId : BaseRef n) 0).reads (.var v) = 0 := rfl
      have hcnt_pos : 1 ≤ lvs.count v := List.count_pos_iff.mpr (List.mem_toFinset.mp hv)
      rw [hwr0, add_zero] at h1
      have hpart := sum_reads_pruneGates ids (.var v) C.gates
      change ((pruneGates ids C.gates).map (GateNode.reads (.var v))).sum +
        ((C.gates.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum =
          C.varDeg v at hpart
      omega

/-! ### Case 0: Output Gate Is an `XOR`-Gate on Two `T_{1-⊕}` Inputs -/

def IsCase0 {n : ℕ} (C : B2Dag n) : Prop :=
  ∃ G ∈ C.gates,
    C.out.reads (.gate G.id) = 1 ∧
    ∃ (r₁ r₂ : BaseRef n) (cg : ZMod 2),
      classifyGate G = .xor2 r₁ r₂ cg ∧
      (exclTreeOfRef C.isExclGate C.gates r₁).isSome ∧
      (exclTreeOfRef C.isExclGate C.gates r₂).isSome

theorem case0_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hc0 : IsCase0 S.1) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  obtain ⟨_, outId, c_out, hout_eq, _⟩ := C.out_lit_gate_of_norm hWF hnorm hnt
  obtain ⟨G, hG_mem, hout_G, r₁, r₂, cg, hcl, hsome1, hsome2⟩ := hc0
  have hG_outId : G.id = outId := by
    rw [hout_eq] at hout_G
    dsimp [Wire.reads] at hout_G
    by_cases h : BaseRef.gate outId = (BaseRef.gate G.id : BaseRef n)
    · injection h with h'; exact h'.symm
    · simp [h] at hout_G
  obtain ⟨restG, hfG⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hG_mem
  obtain ⟨_, _, _, hvalG, _, _, hsub_restG⟩ := findGateSuffix_some_props hWF.1 hfG
  obtain ⟨_, hevG, hreadsG⟩ := classifyGate_xor2_spec hcl
  have hr1_val_rest : (Wire.lit r₁ 0).Valid (gateIds restG) := by
    obtain ⟨q₁, _, q₂, _, hi1, hi2, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hG_mem
    have hr1 : 1 ≤ G.reads r₁ := by rw [hreadsG r₁]; simp
    have hraw : G.reads r₁ = (if q₁ = r₁ then 1 else 0) + (if q₂ = r₁ then 1 else 0) := by
      simp [GateNode.reads, hi1, hi2, Wire.reads]
    rw [hraw] at hr1
    by_cases h1 : q₁ = r₁
    · subst h1; have hv := hvalG.1; rw [hi1] at hv; exact Wire.valid_lit_zero hv
    · have h2 : q₂ = r₁ := by by_cases h : q₂ = r₁; exact h; simp [h1, h] at hr1
      subst h2; have hv := hvalG.2; rw [hi2] at hv; exact Wire.valid_lit_zero hv
  have hr2_val_rest : (Wire.lit r₂ 0).Valid (gateIds restG) := by
    obtain ⟨q₁, _, q₂, _, hi1, hi2, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hG_mem
    have hr2 : 1 ≤ G.reads r₂ := by rw [hreadsG r₂]; simp
    have hraw : G.reads r₂ = (if q₁ = r₂ then 1 else 0) + (if q₂ = r₂ then 1 else 0) := by
      simp [GateNode.reads, hi1, hi2, Wire.reads]
    rw [hraw] at hr2
    by_cases h1 : q₁ = r₂
    · subst h1; have hv := hvalG.1; rw [hi1] at hv; exact Wire.valid_lit_zero hv
    · have h2 : q₂ = r₂ := by by_cases h : q₂ = r₂; exact h; simp [h1, h] at hr2
      subst h2; have hv := hvalG.2; rw [hi2] at hv; exact Wire.valid_lit_zero hv
  have hr1_val : (Wire.lit r₁ 0).Valid (gateIds C.gates) :=
    Wire.valid_mono (Finset.Subset.trans hsub_restG (Finset.erase_subset _ _)) hr1_val_rest
  have hr2_val : (Wire.lit r₂ 0).Valid (gateIds C.gates) :=
    Wire.valid_mono (Finset.Subset.trans hsub_restG (Finset.erase_subset _ _)) hr2_val_rest
  obtain ⟨⟨ids₁, lvs₁, c₁⟩, ht1⟩ := Option.isSome_iff_exists.mp hsome1
  obtain ⟨⟨ids₂, lvs₂, c₂⟩, ht2⟩ := Option.isSome_iff_exists.mp hsome2
  have ht1_rest : exclTreeOfRef C.isExclGate restG r₁ = some (ids₁, lvs₁, c₁) := by
    rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfG hr1_val_rest]; exact ht1
  have ht2_rest : exclTreeOfRef C.isExclGate restG r₂ = some (ids₂, lvs₂, c₂) := by
    rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfG hr2_val_rest]; exact ht2
  obtain ⟨_, hnd_L⟩ := C.xor_exclTrees_nodup_of_norm hWF hnorm hfG hcl ht1_rest ht2_rest
  obtain ⟨_, hne1, _⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hr1_val ht1
  obtain ⟨_, _, _, hev1, _, _⟩ := exclTreeOfRef_props C.isExclGate hWF.1 hr1_val ht1
  obtain ⟨_, _, _, hev2, _, _⟩ := exclTreeOfRef_props C.isExclGate hWF.1 hr2_val ht2
  let L := lvs₁ ++ lvs₂
  let i : Fin n := lvs₁.head hne1
  have hi_lvs1 : i ∈ lvs₁ := List.head_mem hne1
  have hi_L : i ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_append_left _ hi_lvs1)
  let J := L.toFinset.erase i
  have hL_used : L.toFinset ⊆ C.usedVars := by
    intro v hv
    have hmem : v ∈ lvs₁ ∨ v ∈ lvs₂ := List.mem_append.mp (List.mem_toFinset.mp hv)
    rcases hmem with hm1 | hm2
    · exact C.mem_usedVars_of_pos_varDeg
        (pos_varDeg_of_mem_exclTree_input hWF hG_mem (by rw [hreadsG r₁]; simp) hr1_val ht1
          (List.mem_toFinset.mpr hm1))
    · exact C.mem_usedVars_of_pos_varDeg
        (pos_varDeg_of_mem_exclTree_input hWF hG_mem (by rw [hreadsG r₂]; simp) hr2_val ht2
          (List.mem_toFinset.mpr hm2))
  have hi_used : i ∈ C.usedVars := hL_used hi_L
  have hJ_sub : J ⊆ C.usedVars \ {i} := by
    intro v hv
    obtain ⟨hne_vi, hvL⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_sdiff.mpr ⟨hL_used hvL, Finset.notMem_singleton.mpr hne_vi⟩
  let c_tot : ZMod 2 := c₁ + c₂ + cg + c_out
  let Sbranch : ZMod 2 → NormState n := fun b => NormState.constState n (b + c_tot)
  refine ⟨mkPlan1_ordered i J 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5), ?_⟩
  refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ i J 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5)
    hi_used hJ_sub
    (fun b => by simp [Sbranch])
    (fun b x hsat => ?_)
    (by norm_num) (by norm_num) (by norm_num)
    (fun hnt0 => by simp [Sbranch] at hnt0)
    (fun b _ hntb => by simp [Sbranch] at hntb)
  simp only [Sbranch, NormState.evalS]
  unfold B2Dag.eval
  rw [hout_eq, ← hG_outId]
  dsimp [Wire.evalEnv]
  rw [B2Dag.evalBase_eq_of_mem x hWF.1 hG_mem, hevG (B2Dag.evalBase x C.gates), hev1 x, hev2 x]
  have hsum_L : (lvs₁.map x).sum + (lvs₂.map x).sum = L.toFinset.sum (fun v => x v) := by
    rw [← List.sum_append, ← List.map_append]
    exact zmod2_list_sum_eq_finset_sum hnd_L x
  have hrearr :
      ((lvs₁.map x).sum + c₁) + ((lvs₂.map x).sum + c₂) + cg + c_out =
        ((lvs₁.map x).sum + (lvs₂.map x).sum) + c_tot := by
    dsimp [c_tot]; ring
  rw [hrearr, hsum_L, ← Finset.add_sum_erase L.toFinset (fun v => x v) hi_L]
  have hs : x i = J.sum (fun v => x v) + b := hsat
  rw [hs]
  dsimp [J]
  have hcan : ∀ u v d : ZMod 2, (u + v) + u + d = v + d := by
    intro u v d
    rcases zmod2_cases u with rfl | rfl <;>
      rcases zmod2_cases v with rfl | rfl <;>
      rcases zmod2_cases d with rfl | rfl <;> decide
  exact (hcan _ b c_tot).symm

/-! ### Case 1: Generalized 1-Variable `AND`-Gate (`G = (r_T ⊕ aG)(x_k ⊕ bG) ⊕ cG`) -/

def IsCase1 {n : ℕ} (C : B2Dag n) : Prop :=
  ∃ G ∈ C.gates,
    ∃ (r_T : BaseRef n) (x_k : Fin n) (aG bG cG : ZMod 2),
      IsAnd2Gate G r_T (.var x_k) aG bG cG ∧
      C.varDeg x_k = 1 ∧
      (exclTreeOfRef C.isExclGate C.gates r_T).isSome

theorem case1_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hc1 : IsCase1 S.1) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change IsCase1 C at hc1
  obtain ⟨G, hG_mem, r_T, x_k, aG, bG, cG, handG, hdeg_xk, hsomeT⟩ := hc1
  obtain ⟨restG, hfG⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hG_mem
  obtain ⟨_, _, _, hvalG, _, _, hsub_restG⟩ := findGateSuffix_some_props hWF.1 hfG
  obtain ⟨q₁, n₁, q₂, n₂, hin1, hin2, _, hrawG⟩ := C.gate_lit_inputs_of_norm hnorm hG_mem
  have hrT_val : (Wire.lit r_T 0).Valid (gateIds C.gates) := by
    have hr1 : 1 ≤ G.reads r_T := by rw [handG.reads_eq r_T]; simp
    rw [hrawG r_T] at hr1
    have hsub : gateIds restG ⊆ gateIds C.gates :=
      Finset.Subset.trans hsub_restG (Finset.erase_subset _ _)
    by_cases h1 : q₁ = r_T
    · subst h1; have hv := hvalG.1; rw [hin1] at hv; exact Wire.valid_mono hsub (Wire.valid_lit_zero hv)
    · have h2 : q₂ = r_T := by by_cases h : q₂ = r_T; exact h; simp [h1, h] at hr1
      subst h2; have hv := hvalG.2; rw [hin2] at hv; exact Wire.valid_mono hsub (Wire.valid_lit_zero hv)
  obtain ⟨⟨ids, lvs, c_T⟩, ht⟩ := Option.isSome_iff_exists.mp hsomeT
  obtain ⟨hnodup, hne_lvs, _⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hrT_val ht
  -- `G` is an `.and2` gate, whereas every gate in `ids` is an `.xor2` gate!
  have hG_not_ids : G.id ∉ ids := by
    intro hG_ids
    cases r_T with
    | var _ =>
        cases hgs : C.gates with
        | nil => rw [hgs] at hG_mem; cases hG_mem
        | cons _ _ =>
            rw [hgs] at ht
            simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
            rw [← ht.1] at hG_ids
            exact Finset.notMem_empty _ hG_ids
    | gate rootId =>
        -- Any gate in `ids` has `classifyGate = .xor2`! Let's check via `handG` vs `classifyGate G`:
        -- Even simpler: if `r_T = .gate rootId`, `ids ⊆ gateIds restG`!
        have hrT_rest : (Wire.lit (.gate rootId : BaseRef n) 0).Valid (gateIds restG) := by
          have hr1 : 1 ≤ G.reads (.gate rootId) := by rw [handG.reads_eq (.gate rootId)]; simp
          rw [hrawG (.gate rootId)] at hr1
          by_cases h1 : q₁ = .gate rootId
          · subst h1; have hv := hvalG.1; rw [hin1] at hv; exact Wire.valid_lit_zero hv
          · have h2 : q₂ = .gate rootId := by
              by_cases h : q₂ = .gate rootId; exact h; simp [h1, h] at hr1
            subst h2; have hv := hvalG.2; rw [hin2] at hv; exact Wire.valid_lit_zero hv
        have ht_rest : exclTreeOfRef C.isExclGate restG (.gate rootId) = some (ids, lvs, c_T) := by
          rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfG hrT_rest]; exact ht
        have hsub_ids_rest := (exclTreeOfRef_props C.isExclGate
          (findGateSuffix_some_props hWF.1 hfG).2.2.2.2.1 hrT_rest ht_rest).1
        have hnot_G_rest := (findGateSuffix_some_props hWF.1 hfG).2.2.2.2.2.1
        exact hnot_G_rest (hsub_ids_rest hG_ids)
  -- Since `C.varDeg x_k = 1` and `G ∉ ids` reads `.var x_k`, `x_k ∉ lvs.toFinset`!
  have hG_reads_xk : G.reads (.var x_k) = 1 := by
    rw [handG.reads_eq (.var x_k), ite_neg_eq handG.ne_inputs, ite_pos_eq rfl, zero_add]
  have hxk_not_I : x_k ∉ lvs.toFinset := by
    intro hxk_I
    cases r_T with
    | var u =>
        have hlvs : lvs = [u] := by
          cases hgs : C.gates with
          | nil => rw [hgs] at hG_mem; cases hG_mem
          | cons _ _ =>
              rw [hgs] at ht
              simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
              exact ht.2.1.symm
        rw [hlvs] at hxk_I
        have hku : x_k = u := by simpa using hxk_I
        exact handG.ne_inputs (hku ▸ rfl)
    | gate rootId =>
        obtain ⟨_, _, _, _, hv_T, _⟩ := exclTreeOfRef_props C.isExclGate hWF.1 hrT_val ht
        have h1 := hv_T x_k
        have hwr0 : (Wire.lit (.gate rootId : BaseRef n) 0).reads (.var x_k) = 0 := rfl
        have hcnt1 : lvs.count x_k = 1 :=
          List.count_eq_one_of_mem hnodup (List.mem_toFinset.mp hxk_I)
        rw [hwr0, add_zero, hcnt1] at h1
        have hpart := sum_reads_pruneGates ids (.var x_k) C.gates
        change ((pruneGates ids C.gates).map (GateNode.reads (.var x_k))).sum +
          ((C.gates.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var x_k))).sum =
            C.varDeg x_k at hpart
        have hG_pr : G ∈ pruneGates ids C.gates :=
          List.mem_filter.mpr ⟨hG_mem, decide_eq_true hG_not_ids⟩
        have hle : G.reads (.var x_k) ≤
            ((pruneGates ids C.gates).map (GateNode.reads (.var x_k))).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hG_pr)
        omega
  let j : Fin n := lvs.head hne_lvs
  have hj_I : j ∈ lvs.toFinset := List.mem_toFinset.mpr (List.head_mem hne_lvs)
  have hj_ne_xk : j ≠ x_k := fun hc => hxk_not_I (hc ▸ hj_I)
  have hj_pos : 1 ≤ C.varDeg j :=
    pos_varDeg_of_mem_exclTree_input hWF hG_mem (by rw [handG.reads_eq r_T]; simp) hrT_val ht hj_I
  let J := lvs.toFinset.erase j
  let C_T : ZMod 2 → B2Dag n := fun b => C.substExclTree r_T ids lvs c_T j b
  have hCT_sp := fun b => C.substExclTree_spec hWF hnorm hnt hrT_val ht hj_I hj_pos b
  have hsurv := fun b =>
    C.substExclTree_surviving_gate hWF hnorm hrT_val ht hj_I b hG_mem hG_not_ids
  let C_mid : ZMod 2 → B2Dag n := fun b =>
    let G' := (hsurv b).choose
    (C_T b).foldGate G.id (collapseConstWire G')
  have hmid_props : ∀ b : ZMod 2,
      (C_mid b).WF ∧
      (C_mid b).usedVars ⊆ C.usedVars \ {j} ∧
      (∀ x : Fin n → ZMod 2, (AffineEq.mk j J b).Sat x → (C_mid b).eval x = C.eval x) ∧
      ((C_mid b).isNontrivial = true →
        (if b = aG + c_T then (63 : ℝ) / 5 else (33 : ℝ) / 5) ≤
          ((C.gates.length : ℝ) - ((C_mid b).gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight ((C_mid b).varDeg v)))) := by
    intro b
    have hsp := hCT_sp b
    have hWF_CT : (C_T b).WF := hsp.1
    let G' := (hsurv b).choose
    obtain ⟨hG'_mem, hG'_id, hG'_op, _, hwires⟩ := (hsurv b).choose_spec
    have hw_inst := hwires q₁ q₂ n₁ n₂ hin1 hin2
    have hxk_ne_j_ref : (BaseRef.var x_k : BaseRef n) ≠ .var j := by
      intro hc; injection hc with hc'; exact hj_ne_xk hc'.symm
    have hand_cw := collapseConstWire_of_isAnd2 (u := b + c_T) handG hin1 hin2 hG'_op
      hw_inst.1 hw_inst.2.1
    obtain ⟨hG'_const, hcw_triv, hcw_lit⟩ := hand_cw
    obtain ⟨hev_cw, hval_cw, hreads_cw⟩ := collapseConstWire_spec hG'_const
    obtain ⟨restG', hfG'⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_CT.1 hG'_mem
    rw [hG'_id] at hfG'
    obtain ⟨_, _, _, hvalG', _, _, _⟩ := findGateSuffix_some_props hWF_CT.1 hfG'
    have hWF_mid : (C_mid b).WF := (C_T b).foldGate_wf hWF_CT hfG' (hval_cw hvalG')
    have hused_mid : (C_mid b).usedVars ⊆ C.usedVars \ {j} :=
      Finset.Subset.trans
        ((C_T b).foldGate_usedVars_subset hWF_CT hfG' fun v hv => hreads_cw (.var v) hv)
        hsp.2.2.2.1
    have heval_mid : ∀ x : Fin n → ZMod 2,
        (AffineEq.mk j J b).Sat x → (C_mid b).eval x = C.eval x := by
      intro x hsat
      have h1 := (C_T b).foldGate_eval hWF_CT hfG' (hval_cw hvalG')
        (fun y => (hev_cw (B2Dag.evalBase y restG')).symm) x
      exact h1.trans (hsp.2.2.2.2.1 x hsat)
    -- Gate count drop `≥ 1`
    have hlen_mid : (C_mid b).gates.length + 1 ≤ C.gates.length := by
      have hfg : (C_mid b).gates.length + 1 = (C_T b).gates.length :=
        (C_T b).foldGate_gates_length hWF_CT (collapseConstWire G') hfG'
      cases hrT_cases : r_T with
      | var u =>
          have hu : u = j := by
            cases hgs : C.gates with
            | nil => rw [hgs] at hG_mem; cases hG_mem
            | cons _ _ =>
                have ht' := ht; rw [hrT_cases, hgs] at ht'
                simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht'
                have hmem : j ∈ [u] := by rw [ht'.2.1]; exact List.head_mem hne_lvs
                exact (List.mem_singleton.mp hmem).symm
          have hl := (hsp.2.2.2.2.2.2.1 (hrT_cases.trans (hu ▸ rfl))).2.2.2.2.1
          change (C_T b).gates.length = C.gates.length at hl
          omega
      | gate rootId =>
          have hl := (hsp.2.2.2.2.2.2.2 ⟨rootId, hrT_cases⟩).2.1
          change (C_T b).gates.length + 1 ≤ C.gates.length at hl
          omega
    -- `G'` in `C_T b` has `x_k`-wire `.lit (.var x_k) _` and `.const` on its other wire!
    have h1_lit_xk : q₁ = .var x_k → G'.in1 = .lit (.var x_k) n₁ := by
      rintro rfl
      exact hw_inst.2.2.1 handG.ne_inputs.symm (Or.inl hxk_ne_j_ref)
    have h2_lit_xk : q₂ = .var x_k → G'.in2 = .lit (.var x_k) n₂ := by
      rintro rfl
      exact hw_inst.2.2.2 handG.ne_inputs.symm (Or.inl hxk_ne_j_ref)
    have hG'_reads_var : ∀ v : Fin n, G'.reads (.var v) = if v = x_k then 1 else 0 := by
      intro v
      have h1 := hrawG r_T
      have h2 := hrawG (.var x_k)
      rw [handG.reads_eq r_T, ite_pos_eq rfl, ite_neg_eq handG.ne_inputs.symm] at h1
      rw [hG_reads_xk] at h2
      by_cases hq1 : q₁ = r_T
      · have hq2 : q₂ = .var x_k := by
          by_cases h : q₂ = .var x_k; exact h
          have hne : q₁ ≠ .var x_k := hq1 ▸ handG.ne_inputs
          simp [hne, h] at h2
        rw [GateNode.reads, hw_inst.1 hq1, h2_lit_xk hq2]
        simp [Wire.reads, eq_comm]
      · have hq2 : q₂ = r_T := by
          by_cases h : q₂ = r_T; exact h; simp [hq1, h] at h1
        have hq1_xk : q₁ = .var x_k := by
          by_cases h : q₁ = .var x_k; exact h
          have hne : q₂ ≠ .var x_k := hq2 ▸ handG.ne_inputs
          simp [h, hne] at h2
        rw [GateNode.reads, h1_lit_xk hq1_xk, hw_inst.2.1 hq2]
        simp [Wire.reads, eq_comm]
    -- `(C_T b).varDeg x_k = 1`
    have hCT_xk : (C_T b).varDeg x_k = 1 := by
      cases hrT_cases : r_T with
      | var u =>
          have hu : u = j := by
            cases hgs : C.gates with
            | nil => rw [hgs] at hG_mem; cases hG_mem
            | cons _ _ =>
                have ht' := ht; rw [hrT_cases, hgs] at ht'
                simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht'
                have hmem : j ∈ [u] := by rw [ht'.2.1]; exact List.head_mem hne_lvs
                exact (List.mem_singleton.mp hmem).symm
          rw [(hsp.2.2.2.2.2.2.1 (hrT_cases.trans (hu ▸ rfl))).2.2.2.2.2 x_k hj_ne_xk.symm]
          exact hdeg_xk
      | gate rootId =>
          have hgate := hsp.2.2.2.2.2.2.2 ⟨rootId, hrT_cases⟩
          by_cases hd1 : C.varDeg j = 1
          · rw [(hgate.2.2.1 hd1).2.2 x_k hxk_not_I, hdeg_xk]
          · have hd2 : 2 ≤ C.varDeg j := by omega
            have hxk_not_J : x_k ∉ J := fun hm => hxk_not_I (Finset.mem_of_mem_erase hm)
            rw [(hgate.2.2.2 hd2).2.1 x_k hj_ne_xk.symm (Or.inr hxk_not_J), hdeg_xk]
    have hdeg_fold : ∀ v : Fin n,
        (C_mid b).varDeg v + G'.reads (.var v) =
          (C_T b).varDeg v +
            (C_T b).outdeg (.gate G.id) * (collapseConstWire G').reads (.var v) := fun v =>
      (C_T b).foldGate_outdeg hWF_CT (collapseConstWire G') hfG' (by intro hc; cases hc)
    refine ⟨hWF_mid, hused_mid, heval_mid, fun _ => ?_⟩
    have hgate_drop : (1 : ℝ) ≤ (C.gates.length : ℝ) - ((C_mid b).gates.length : ℝ) := by
      have hcast : (((C_mid b).gates.length : ℝ) + 1) ≤ (C.gates.length : ℝ) := by
        exact_mod_cast hlen_mid
      linarith
    have hj_mid0 : (C_mid b).varDeg j = 0 := by
      have hd := hdeg_fold j
      have hCT_j0 : (C_T b).varDeg j = 0 := hsp.2.2.2.2.2.1
      have hGj0 : G'.reads (.var j) = 0 := by rw [hG'_reads_var j, ite_neg_eq hj_ne_xk]
      have hcw_j0 : (collapseConstWire G').reads (.var j) = 0 := by
        by_contra hne
        have h1 : 1 ≤ G'.reads (.var j) := hreads_cw (.var j) (Nat.pos_of_ne_zero hne)
        omega
      rw [hCT_j0, hGj0, hcw_j0, Nat.mul_zero] at hd
      omega
    have hother_fold_eq : ∀ v : Fin n, v ≠ x_k → (C_mid b).varDeg v = (C_T b).varDeg v := by
      intro v hvne
      have hd := hdeg_fold v
      have hGv0 : G'.reads (.var v) = 0 := by rw [hG'_reads_var v, ite_neg_eq hvne]
      have hcw_v0 : (collapseConstWire G').reads (.var v) = 0 := by
        by_contra hne
        have h1 : 1 ≤ G'.reads (.var v) := hreads_cw (.var v) (Nat.pos_of_ne_zero hne)
        omega
      rw [hGv0, hcw_v0, Nat.mul_zero, add_zero, add_zero] at hd
      exact hd
    -- Bound `(∑_{v ∉ {j, x_k}} (varWeight (C.varDeg v) - varWeight ((C_mid b).varDeg v)))`:
    -- `≥ 0` if `C.varDeg j = 1`, and `≥ -1/5` if `2 ≤ C.varDeg j`!
    have hrest_sum :
        (if C.varDeg j = 1 then (0 : ℝ) else -(1 : ℝ) / 5) ≤
          ((Finset.univ \ ({j, x_k} : Finset (Fin n))).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_mid b).varDeg v)) := by
      by_cases hdj1 : C.varDeg j = 1
      · rw [ite_pos_eq hdj1]
        refine Finset.sum_nonneg fun v hv => ?_
        have hv_ne_j : v ≠ j := by simp at hv; exact hv.1
        have hv_ne_xk : v ≠ x_k := by simp at hv; exact hv.2
        rw [hother_fold_eq v hv_ne_xk]
        have hle_v : (C_T b).varDeg v ≤ C.varDeg v := by
          cases hrT_cases : r_T with
          | var u =>
              have hu : u = j := by
                cases hgs : C.gates with
                | nil => rw [hgs] at hG_mem; cases hG_mem
                | cons _ _ =>
                    have ht' := ht; rw [hrT_cases, hgs] at ht'
                    simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht'
                    have hmem : j ∈ [u] := by rw [ht'.2.1]; exact List.head_mem hne_lvs
                    exact (List.mem_singleton.mp hmem).symm
              rw [(hsp.2.2.2.2.2.2.1 (hrT_cases.trans (hu ▸ rfl))).2.2.2.2.2 v hv_ne_j]
          | gate rootId =>
              have hgate := (hsp.2.2.2.2.2.2.2 ⟨rootId, hrT_cases⟩).2.2.1 hdj1
              by_cases hvJ : v ∈ J
              · have h1 : (C_T b).varDeg v + 1 = C.varDeg v := hgate.2.1 v hvJ; omega
              · have hvNotI : v ∉ lvs.toFinset := fun hm =>
                  hvJ (Finset.mem_erase.mpr ⟨hv_ne_j, hm⟩)
                rw [hgate.2.2 v hvNotI]
        linarith [B2Dag.varWeight_mono hle_v]
      · rw [ite_neg_eq hdj1]
        have hdj2 : 2 ≤ C.varDeg j := by omega
        by_cases hJ1 : J.card = 1 ∧ ∃ rootId : ℕ, r_T = .gate rootId
        · obtain ⟨hJ_card1, rootId, hrT_gate⟩ := hJ1
          obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hJ_card1
          have hr₀_mem_J : r₀ ∈ J := by rw [hr₀_eq]; exact Finset.mem_singleton_self r₀
          have hr₀_ne_j : r₀ ≠ j := (Finset.mem_erase.mp hr₀_mem_J).1
          have hr₀_ne_xk : r₀ ≠ x_k := fun hc =>
            hxk_not_I (Finset.mem_of_mem_erase (hc ▸ hr₀_mem_J))
          have hr₀_in_S : r₀ ∈ Finset.univ \ ({j, x_k} : Finset (Fin n)) := by
            simp [hr₀_ne_j, hr₀_ne_xk]
          rw [← Finset.add_sum_erase _ _ hr₀_in_S]
          have hr₀_pos : 1 ≤ C.varDeg r₀ :=
            pos_varDeg_of_mem_exclTree_input hWF hG_mem
              (by rw [handG.reads_eq r_T]; simp) hrT_val ht (Finset.mem_of_mem_erase hr₀_mem_J)
          have hr₀_term : -(1 : ℝ) / 5 ≤
              B2Dag.varWeight (C.varDeg r₀) - B2Dag.varWeight ((C_mid b).varDeg r₀) :=
            B2Dag.varWeight_pos_drop_ge hr₀_pos
          have herase_nonneg : 0 ≤
              (((Finset.univ \ ({j, x_k} : Finset (Fin n))).erase r₀).sum fun v =>
                B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_mid b).varDeg v)) := by
            refine Finset.sum_nonneg fun v hv => ?_
            obtain ⟨hv_ne_r₀, hv_in⟩ := Finset.mem_erase.mp hv
            have hv_ne_j : v ≠ j := by simp at hv_in; exact hv_in.1
            have hv_ne_xk : v ≠ x_k := by simp at hv_in; exact hv_in.2
            have hv_not_J : v ∉ J := by rw [hr₀_eq]; simp [hv_ne_r₀]
            rw [hother_fold_eq v hv_ne_xk,
              ((hsp.2.2.2.2.2.2.2 ⟨rootId, hrT_gate⟩).2.2.2 hdj2).2.1 v hv_ne_j (Or.inr hv_not_J)]
            norm_num
          linarith
        · have hall_eq : ∀ v ∈ Finset.univ \ ({j, x_k} : Finset (Fin n)),
              (C_mid b).varDeg v = C.varDeg v := by
            intro v hv
            have hv_ne_j : v ≠ j := by simp at hv; exact hv.1
            have hv_ne_xk : v ≠ x_k := by simp at hv; exact hv.2
            rw [hother_fold_eq v hv_ne_xk]
            cases hrT_cases : r_T with
            | var u =>
                have hu : u = j := by
                  cases hgs : C.gates with
                  | nil => rw [hgs] at hG_mem; cases hG_mem
                  | cons _ _ =>
                      have ht' := ht; rw [hrT_cases, hgs] at ht'
                      simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht'
                      have hmem : j ∈ [u] := by rw [ht'.2.1]; exact List.head_mem hne_lvs
                      exact (List.mem_singleton.mp hmem).symm
                exact (hsp.2.2.2.2.2.2.1 (hrT_cases.trans (hu ▸ rfl))).2.2.2.2.2 v hv_ne_j
            | gate rootId =>
                have hgate := hsp.2.2.2.2.2.2.2 ⟨rootId, hrT_cases⟩
                have hJ_pos : 1 ≤ J.card := by
                  have h1 := Finset.card_erase_add_one hj_I
                  have h2 := (C.exclTreeOfRef_nodup_of_norm hWF hnorm hrT_val ht).2.2
                  have h3 := hgate.1
                  dsimp [J]
                  omega
                have hJ_ne1 : J.card ≠ 1 := fun hc => hJ1 ⟨hc, rootId, hrT_cases⟩
                have hJ2 : 2 ≤ J.card := by omega
                exact (hgate.2.2.2 hdj2).2.1 v hv_ne_j (Or.inl hJ2)
          have h0 : ((Finset.univ \ ({j, x_k} : Finset (Fin n))).sum fun v =>
              B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_mid b).varDeg v)) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            rw [hall_eq v hv, sub_self]
          linarith
    -- Decompose total `varWeight` difference into `j`, `x_k`, and `Finset.univ \ {j, x_k}`
    have hsum_decomp :
        (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight ((C_mid b).varDeg v)) =
        (B2Dag.varWeight (C.varDeg j) - B2Dag.varWeight ((C_mid b).varDeg j)) +
          (B2Dag.varWeight (C.varDeg x_k) - B2Dag.varWeight ((C_mid b).varDeg x_k)) +
          ((Finset.univ \ ({j, x_k} : Finset (Fin n))).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_mid b).varDeg v)) := by
      rw [← Finset.sum_sub_distrib]
      have h1 := (Finset.add_sum_erase Finset.univ
        (fun v => B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_mid b).varDeg v))
        (Finset.mem_univ j)).symm
      have hxk_er : x_k ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨hj_ne_xk.symm, Finset.mem_univ x_k⟩
      have h2 := (Finset.add_sum_erase (Finset.univ.erase j)
        (fun v => B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_mid b).varDeg v))
        hxk_er).symm
      have hset_eq : (Finset.univ.erase j).erase x_k = Finset.univ \ ({j, x_k} : Finset (Fin n)) := by
        ext v; simp [and_comm]
      rw [h1, h2, hset_eq, add_assoc]
    rw [hsum_decomp, hj_mid0, hdeg_xk]
    have hw0 : B2Dag.varWeight 0 = 0 := rfl
    have hw1 : B2Dag.varWeight 1 = (29 : ℝ) / 5 := rfl
    by_cases hb_triv : b = aG + c_T
    · rw [ite_pos_eq hb_triv]
      have hbc : b + c_T = aG := by
        rw [hb_triv, add_assoc, zmod2_add_self, add_zero]
      have hcw_eq : collapseConstWire G' = .const cG := hcw_triv hbc
      have hxk_mid0 : (C_mid b).varDeg x_k = 0 := by
        have hd := hdeg_fold x_k
        rw [hG'_reads_var x_k, ite_pos_eq rfl, hCT_xk, hcw_eq] at hd
        have hr0 : (Wire.const cG : Wire n).reads (.var x_k) = 0 := rfl
        rw [hr0, Nat.mul_zero, add_zero] at hd
        omega
      rw [hxk_mid0, hw0, hw1]
      by_cases hdj1 : C.varDeg j = 1
      · rw [ite_pos_eq hdj1] at hrest_sum
        rw [hdj1, hw1]
        linarith
      · rw [ite_neg_eq hdj1] at hrest_sum
        have hdj2 : 2 ≤ C.varDeg j := by omega
        have hwj : B2Dag.varWeight (C.varDeg j) = 6 := by
          have heq := B2Dag.varWeight_two_le_same hdj2 (le_refl 2)
          simpa [B2Dag.varWeight] using heq
        rw [hwj]
        linarith
    · rw [ite_neg_eq hb_triv]
      have hxk_drop : -(1 : ℝ) / 5 ≤ (29 : ℝ) / 5 - B2Dag.varWeight ((C_mid b).varDeg x_k) := by
        rw [← hw1]
        exact B2Dag.varWeight_pos_drop_ge (le_refl 1)
      rw [hw0, hw1]
      by_cases hdj1 : C.varDeg j = 1
      · rw [ite_pos_eq hdj1] at hrest_sum
        rw [hdj1, hw1]
        linarith
      · rw [ite_neg_eq hdj1] at hrest_sum
        have hdj2 : 2 ≤ C.varDeg j := by omega
        have hwj : B2Dag.varWeight (C.varDeg j) = 6 := by
          have heq := B2Dag.varWeight_two_le_same hdj2 (le_refl 2)
          simpa [B2Dag.varWeight] using heq
        rw [hwj]
        linarith
  let Sbranch : ZMod 2 → NormState n := fun b => NormState.ofDag (C_mid b) (hmid_props b).1
  have hsp0 := hCT_sp 0
  refine ⟨mkPlan1_ordered j J (aG + c_T) Sbranch ((63 : ℝ) / 5) ((33 : ℝ) / 5), ?_⟩
  refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ j J (aG + c_T) Sbranch
    ((63 : ℝ) / 5) ((33 : ℝ) / 5)
    hsp0.2.1 hsp0.2.2.1
    (fun b => Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hmid_props b).2.1)
    (fun b x hsat => (NormState.ofDag_eval _ _ x).trans ((hmid_props b).2.2.1 x hsat))
    (by norm_num) (by norm_num) (by norm_num)
    (normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (C_mid (aG + c_T))
      (hmid_props (aG + c_T)).1 fun hntD _ => by
        have h := (hmid_props (aG + c_T)).2.2.2 hntD
        rwa [ite_pos_eq rfl] at h)
    (fun b hne => normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (C_mid b)
      (hmid_props b).1 fun hntD _ => by
        have h := (hmid_props b).2.2.2 hntD
        rwa [ite_neg_eq hne] at h)

/-! ### Atomic 1-Variable `XOR` Hub-Projection Step (`projectOneVarXorOntoHub`) -/

/-- Project a 1-variable `y` (`D.varDeg y = 1`) whose unique reader is `B = hub ⊕ y ⊕ c_B`
onto `hub` via `y ← hub ⊕ b` and fold `B` to `Wire.const (b + c_B)`.
Decrements `D.gates.length` by `1`, sets `varDeg y = 0`, decrements `varDeg hub` by `1`,
leaves all other `varDeg v` unchanged, and preserves any other gate `H` reading only variables
distinct from `y`. -/
noncomputable def projectOneVarXorOntoHub {n : ℕ} (D : B2Dag n)
    (hub y : Fin n) (bid : ℕ) (c_B b : ZMod 2) : B2Dag n :=
  (D.substAffine ⟨y, {hub}, b⟩).foldGate bid (.const (b + c_B))

lemma projectOneVarXorOntoHub_spec {n : ℕ} {D : B2Dag n} {hub y : Fin n} (hWF : D.WF)
    (hout_y0 : D.out.reads (.var y) = 0)
    (hne_yh : y ≠ hub) (hdeg_y : D.varDeg y = 1)
    {B : GateNode n} (hB_mem : B ∈ D.gates)
    {c_B : ZMod 2} (hxorB : IsXor2Gate B (.var hub) (.var y) c_B)
    (b : ZMod 2) :
    let D' := projectOneVarXorOntoHub D hub y B.id c_B b
    D'.WF ∧
    D'.usedVars ⊆ (D.usedVars \ {y}) ∪ {hub} ∧
    (∀ v : Fin n, D'.out.reads (.var v) = D.out.reads (.var v)) ∧
    (∀ x : Fin n → ZMod 2, (AffineEq.mk y {hub} b).Sat x → D'.eval x = D.eval x) ∧
    D'.gates.length + 1 = D.gates.length ∧
    D'.varDeg y = 0 ∧
    D'.varDeg hub + 1 = D.varDeg hub ∧
    (∀ v : Fin n, v ≠ y → v ≠ hub → D'.varDeg v = D.varDeg v) ∧
    (∀ H ∈ D.gates, H.id ≠ B.id → H.reads (.var y) = 0 → H.reads (.gate B.id) = 0 →
      H ∈ D'.gates) := by
  intro D'
  let eq : AffineEq n := ⟨y, {hub}, b⟩
  let D₀ := D.substAffine eq
  have hself_not : eq.lhs ∉ eq.rhs := by simp [eq, hne_yh]
  have hWF₀ : D₀.WF := D.substAffine_wf hWF eq
  have hlen₀ : D₀.gates.length = D.gates.length := by
    have hl := D.substAffine_gates_length eq
    simpa [eq] using hl
  have hwRep_eq : (buildXorChain D.freshGateId eq.rhs.toList).2.addConst eq.cst =
      .lit (.var hub) b := by
    dsimp [eq]
    simp [Finset.toList_singleton, buildXorChain, Wire.addConst]
  have hsub_nil : (buildXorChain D.freshGateId eq.rhs.toList).1 = [] := by
    dsimp [eq]
    simp [Finset.toList_singleton, buildXorChain]
  have hD₀_gates : D₀.gates = D.gates.map (fun g => g.substVar y (.lit (.var hub) b)) := by
    change (D.gates.map _) ++ (buildXorChain D.freshGateId eq.rhs.toList).1 = _
    rw [hwRep_eq, hsub_nil, List.append_nil]
  let B₀ := B.substVar y (.lit (.var hub) b)
  have hB₀_mem : B₀ ∈ D₀.gates := by
    rw [hD₀_gates]; exact List.mem_map_of_mem hB_mem
  have hBid_D₀ : B.id ∈ gateIds D₀.gates := mem_gateIds_iff.mpr ⟨B₀, hB₀_mem, rfl⟩
  obtain ⟨hWF', hlen', heval'_at⟩ := D₀.foldGate_const_wf_and_eval_at hWF₀ hBid_D₀ (b + c_B)
  -- In `D₀`, `B₀` evaluates to `b + c_B` on EVERY `x : Fin n → ZMod 2`!
  have hB₀_eval_all : ∀ x : Fin n → ZMod 2,
      B2Dag.evalBase x D₀.gates (.gate B.id) = b + c_B := by
    intro x
    have h1 := B2Dag.evalBase_eq_of_mem x hWF₀.1 hB₀_mem
    change B2Dag.evalBase x D₀.gates (.gate B.id) = B₀.evalEnv (B2Dag.evalBase x D₀.gates) at h1
    rw [h1]
    -- `B₀ = B.substVar y (.lit (.var hub) b)` evaluates `B` with `.var y ↦ x hub + b`!
    let env₂ : BaseRef n → ZMod 2 := fun r =>
      if r = .var y then x hub + b else B2Dag.evalBase x D₀.gates r
    obtain ⟨restB, hfB⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hB_mem
    obtain ⟨_, _, _, hvalB, _, _, hsubB⟩ := findGateSuffix_some_props hWF.1 hfB
    have hvalB_all : B.InputsValid (gateIds D₀.gates) := by
      have hids_eq : gateIds D₀.gates = gateIds D.gates := by
        rw [hD₀_gates, gateIds_map_substVar]
      rw [hids_eq]
      exact GateNode.inputsValid_mono
        (Finset.Subset.trans hsubB (Finset.erase_subset _ _)) hvalB
    have hin1_ev : (B.in1.substVar y (.lit (.var hub) b)).evalEnv (B2Dag.evalBase x D₀.gates) =
        B.in1.evalEnv env₂ := by
      refine Wire.evalEnv_substVar _ _ y (.lit (.var hub) b) B.in1 hvalB_all.1
        (fun j hj => ?_) (fun gid _ => ?_) ?_
      · have hne_ref : (BaseRef.var j : BaseRef n) ≠ .var y := by
          intro hc; injection hc with hc'; exact hj hc'
        dsimp [env₂]; rw [ite_neg_eq hne_ref]
      · dsimp [env₂]
      · dsimp [env₂, Wire.evalEnv]; rw [ite_pos_eq rfl, B2Dag.evalBase_var]
    have hin2_ev : (B.in2.substVar y (.lit (.var hub) b)).evalEnv (B2Dag.evalBase x D₀.gates) =
        B.in2.evalEnv env₂ := by
      refine Wire.evalEnv_substVar _ _ y (.lit (.var hub) b) B.in2 hvalB_all.2
        (fun j hj => ?_) (fun gid _ => ?_) ?_
      · have hne_ref : (BaseRef.var j : BaseRef n) ≠ .var y := by
          intro hc; injection hc with hc'; exact hj hc'
        dsimp [env₂]; rw [ite_neg_eq hne_ref]
      · dsimp [env₂]
      · dsimp [env₂, Wire.evalEnv]; rw [ite_pos_eq rfl, B2Dag.evalBase_var]
    have hB₀_ev : B₀.evalEnv (B2Dag.evalBase x D₀.gates) = B.evalEnv env₂ := by
      dsimp [B₀, GateNode.substVar, GateNode.evalEnv]
      rw [hin1_ev, hin2_ev]
    rw [hB₀_ev, hxorB.eval_eq env₂]
    have hne_hy : (BaseRef.var hub : BaseRef n) ≠ .var y := by
      intro hc; injection hc with hc'; exact hne_yh hc'.symm
    have hhub_ev : env₂ (.var hub) = x hub := by
      dsimp [env₂]; rw [ite_neg_eq hne_hy, B2Dag.evalBase_var]
    have hy_ev : env₂ (.var y) = x hub + b := by
      dsimp [env₂]; rw [ite_pos_eq rfl]
    rw [hhub_ev, hy_ev, ← add_assoc, zmod2_add_cancel_self (x hub) b]
  -- Exact reads of `B₀` on variables: `2` on `hub`, `0` on all `v ≠ hub`
  have hB₀_reads_var : ∀ v : Fin n, B₀.reads (.var v) = if v = hub then 2 else 0 := by
    intro v
    by_cases hvy : v = y
    · subst hvy
      have hw0 : (Wire.lit (.var hub : BaseRef n) b).reads (.var v) = 0 := by
        have hne : (BaseRef.var hub : BaseRef n) ≠ .var v := by
          intro hc; injection hc with hc'; exact hne_yh hc'.symm
        simp [Wire.reads, hne]
      rw [GateNode.reads_substVar_self B v hw0, ite_neg_eq hne_yh]
    · have hne_ref : (BaseRef.var v : BaseRef n) ≠ .var y := by
        intro hc; injection hc with hc'; exact hvy hc'
      rw [GateNode.reads_substVar B y (.lit (.var hub) b) hne_ref,
        hxorB.reads_eq (.var v), hxorB.reads_eq (.var y)]
      by_cases hvh : v = hub
      · subst hvh
        simp [Wire.reads, hne_yh, hne_yh.symm]
      · have h1 : (BaseRef.var hub : BaseRef n) ≠ .var v := by
          intro hc; injection hc with hc'; exact hvh hc'.symm
        simp [Wire.reads, h1, hne_ref.symm, hvh]
  obtain ⟨restB₀, hfB₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₀.1 hB₀_mem
  have hBid_eq : B₀.id = B.id := rfl
  rw [hBid_eq] at hfB₀
  have hdeg_fold : ∀ v : Fin n, D'.varDeg v + B₀.reads (.var v) = D₀.varDeg v := by
    intro v
    have ho := D₀.foldGate_outdeg hWF₀ (.const (b + c_B)) hfB₀ (r := .var v)
      (by intro hc; cases hc)
    have hr0 : (Wire.const (b + c_B) : Wire n).reads (.var v) = 0 := rfl
    rw [hr0, Nat.mul_zero, add_zero] at ho
    exact ho
  have hout_eq : ∀ v : Fin n, D'.out.reads (.var v) = D.out.reads (.var v) := by
    intro v
    change ((D.out.substVar y _).substGate B.id (.const (b + c_B))).reads (.var v) = _
    rw [hwRep_eq, Wire.reads_substGate B.id (.const (b + c_B)) _ (by intro hc; cases hc)]
    have hr0 : (Wire.const (b + c_B) : Wire n).reads (.var v) = 0 := rfl
    rw [hr0, Nat.mul_zero, add_zero]
    by_cases hvy : v = y
    · subst hvy
      have hw0 : (Wire.lit (.var hub : BaseRef n) b).reads (.var v) = 0 := by
        have hne : (BaseRef.var hub : BaseRef n) ≠ .var v := by
          intro hc; injection hc with hc'; exact hne_yh hc'.symm
        simp [Wire.reads, hne]
      rw [Wire.reads_substVar_self D.out v hw0, hout_y0]
    · have hne_ref : (BaseRef.var v : BaseRef n) ≠ .var y := by
        intro hc; injection hc with hc'; exact hvy hc'
      rw [Wire.reads_substVar D.out y (.lit (.var hub) b) hne_ref, hout_y0, zero_mul, add_zero]
  refine ⟨hWF', ?_, hout_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : D'.usedVars ⊆ D₀.usedVars :=
      D₀.foldGate_usedVars_subset hWF₀ hfB₀ fun v hv => by simp [Wire.reads] at hv
    have h2 : D₀.usedVars ⊆ (D.usedVars \ {y}) ∪ {hub} :=
      D.substAffine_usedVars_subset hself_not
    exact Finset.Subset.trans h1 h2
  · intro x hsat
    exact (heval'_at (hB₀_eval_all x)).trans (D.substAffine_eval hWF eq hsat)
  · exact hlen'.trans hlen₀
  · have hd := hdeg_fold y
    have h0 : D₀.varDeg y = 0 := (D.substAffine_varDeg_lhs hself_not).1
    omega
  · have hd := hdeg_fold hub
    rw [hB₀_reads_var hub, ite_pos_eq rfl] at hd
    have hdeg₀ := D.substAffine_varDeg_other eq hne_yh.symm
    change D₀.varDeg hub = D.varDeg hub +
      (if ({hub} : Finset (Fin n)).card ≤ 1 then
        D.varDeg y * (if hub ∈ ({hub} : Finset (Fin n)) then 1 else 0)
       else if hub ∈ ({hub} : Finset (Fin n)) then 1 else 0) at hdeg₀
    simp only [Finset.card_singleton, le_refl, ite_true, Finset.mem_singleton,
      hdeg_y, Nat.mul_one] at hdeg₀
    omega
  · intro v hvy hvh
    have hd := hdeg_fold v
    rw [hB₀_reads_var v, ite_neg_eq hvh, add_zero] at hd
    have hdeg₀ := D.substAffine_varDeg_other eq hvy
    change D₀.varDeg v = D.varDeg v +
      (if ({hub} : Finset (Fin n)).card ≤ 1 then
        D.varDeg y * (if v ∈ ({hub} : Finset (Fin n)) then 1 else 0)
       else if v ∈ ({hub} : Finset (Fin n)) then 1 else 0) at hdeg₀
    simp only [Finset.card_singleton, le_refl, ite_true, Finset.mem_singleton,
      hvh, ite_false, Nat.mul_zero, add_zero] at hdeg₀
    exact hd.trans hdeg₀
  · intro H hH_mem hH_ne hHy0 hHB0
    have hH_subVar : H.substVar y (.lit (.var hub) b) = H := by
      rcases H with ⟨hid, hop, in1, in2⟩
      dsimp [GateNode.reads] at hHy0
      have hw1 : in1.substVar y (.lit (.var hub) b) = in1 := by
        cases in1 with
        | const _ => rfl
        | lit src neg =>
            cases src with
            | gate _ => rfl
            | var u =>
                have huy : u ≠ y := by
                  intro hc; subst hc; simp [Wire.reads] at hHy0
                simp [Wire.substVar, huy]
      have hw2 : in2.substVar y (.lit (.var hub) b) = in2 := by
        cases in2 with
        | const _ => rfl
        | lit src neg =>
            cases src with
            | gate _ => rfl
            | var u =>
                have huy : u ≠ y := by
                  intro hc; subst hc; simp [Wire.reads] at hHy0
                simp [Wire.substVar, huy]
      simp [GateNode.substVar, hw1, hw2]
    have hH_subGate : H.substGate B.id (.const (b + c_B)) = H := by
      rcases H with ⟨hid, hop, in1, in2⟩
      dsimp [GateNode.reads] at hHB0
      have hw1 : in1.substGate B.id (.const (b + c_B)) = in1 := by
        cases in1 with
        | const _ => rfl
        | lit src neg =>
            cases src with
            | var _ => rfl
            | gate gid =>
                have hne : gid ≠ B.id := by
                  intro hc; subst hc; simp [Wire.reads] at hHB0
                simp [Wire.substGate, hne]
      have hw2 : in2.substGate B.id (.const (b + c_B)) = in2 := by
        cases in2 with
        | const _ => rfl
        | lit src neg =>
            cases src with
            | var _ => rfl
            | gate gid =>
                have hne : gid ≠ B.id := by
                  intro hc; subst hc; simp [Wire.reads] at hHB0
                simp [Wire.substGate, hne]
      simp [GateNode.substGate, hw1, hw2]
    have hH_in_D₀ : H ∈ D₀.gates := by
      rw [hD₀_gates, ← hH_subVar]
      exact List.mem_map_of_mem hH_mem
    have hm := mem_foldGateList_of_ne (.const (b + c_B)) hWF₀.1 hH_in_D₀ hH_ne
    rwa [hH_subGate] at hm

/-! ### Helper for Pure Bit-Fixing `C.substAffine ⟨x_i, ∅, b⟩` -/

lemma substBit_props {n : ℕ} {C : B2Dag n} (hWF : C.WF) (hnorm : C.normStep = none)
    (xi : Fin n) (b : ZMod 2) :
    let C₁ := C.substAffine ⟨xi, ∅, b⟩
    C₁.WF ∧
    C₁.gates = C.gates.map (fun g => g.substVar xi (.const b)) ∧
    gateIds C₁.gates = gateIds C.gates ∧
    C₁.gates.length = C.gates.length ∧
    C₁.varDeg xi = 0 ∧
    (∀ v : Fin n, v ≠ xi → C₁.varDeg v = C.varDeg v) ∧
    (∀ gid : ℕ, C₁.outdeg (.gate gid) = C.outdeg (.gate gid) ∧
      C₁.out.reads (.gate gid) = C.out.reads (.gate gid) ∧
      C₁.isExclGate gid = C.isExclGate gid) ∧
    (∀ g₁ ∈ C₁.gates, ∃ g ∈ C.gates, g₁ = g.substVar xi (.const b)) ∧
    (∀ g₁ ∈ C₁.gates, g₁.id ∈ C.readersOf (.var xi) → hasConstInput g₁) ∧
    (∀ g₁ ∈ C₁.gates, g₁.id ∈ C.readersOf (.var xi) → C₁.isExclGate g₁.id = true →
      ∀ z₁ ∈ C₁.gates, z₁.id ∈ C.readersOf (.var xi) → z₁.reads (.gate g₁.id) = 0) := by
  intro C₁
  have hWF₁ : C₁.WF := C.substAffine_wf hWF ⟨xi, ∅, b⟩
  have hg_eq : C₁.gates = C.gates.map (fun g => g.substVar xi (.const b)) := by
    dsimp [C₁, B2Dag.substAffine]
    simp [Finset.toList_empty, buildXorChain, Wire.addConst]
  have hout_eq : C₁.out = C.out.substVar xi (.const b) := by
    dsimp [C₁, B2Dag.substAffine]
    simp [Finset.toList_empty, buildXorChain, Wire.addConst]
  have hids_eq : gateIds C₁.gates = gateIds C.gates := by
    rw [hg_eq, gateIds_map_substVar]
  have hlen_eq : C₁.gates.length = C.gates.length := by
    rw [hg_eq, List.length_map]
  have hxi0 : C₁.varDeg xi = 0 :=
    (C.substAffine_varDeg_lhs (eq := ⟨xi, ∅, b⟩) (Finset.notMem_empty xi)).1
  have hv_other : ∀ v : Fin n, v ≠ xi → C₁.varDeg v = C.varDeg v := by
    intro v hv
    have h := C.substAffine_varDeg_other ⟨xi, ∅, b⟩ hv
    simpa using h
  have hgate_reads : ∀ (g : GateNode n) (gid : ℕ),
      (g.substVar xi (.const b)).reads (.gate gid) = g.reads (.gate gid) := by
    intro g gid
    rw [GateNode.reads_substVar g xi (.const b) (by intro hc; cases hc)]
    rfl
  have hexcl_all : ∀ gid : ℕ,
      C₁.outdeg (.gate gid) = C.outdeg (.gate gid) ∧
      C₁.out.reads (.gate gid) = C.out.reads (.gate gid) ∧
      C₁.isExclGate gid = C.isExclGate gid := by
    intro gid
    have ho : C₁.outdeg (.gate gid) = C.outdeg (.gate gid) := by
      dsimp [B2Dag.outdeg]
      rw [hg_eq, List.map_map]
      have hfun : (GateNode.reads (.gate gid) ∘ fun g : GateNode n => g.substVar xi (.const b)) =
          GateNode.reads (.gate gid) := by
        funext g; exact hgate_reads g gid
      rw [hfun]
    have hr : C₁.out.reads (.gate gid) = C.out.reads (.gate gid) := by
      rw [hout_eq, Wire.reads_substVar C.out xi (.const b) (by intro hc; cases hc)]
      rfl
    refine ⟨ho, hr, ?_⟩
    simp only [B2Dag.isExclGate, ho, hr]
  have hmem_inv : ∀ g₁ ∈ C₁.gates, ∃ g ∈ C.gates, g₁ = g.substVar xi (.const b) := by
    intro g₁ hg₁
    rw [hg_eq] at hg₁
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₁
    exact ⟨g, hg, rfl⟩
  have hconst_K : ∀ g₁ ∈ C₁.gates, g₁.id ∈ C.readersOf (.var xi) → hasConstInput g₁ := by
    intro g₁ hg₁ hK
    obtain ⟨g, hg_mem, rfl⟩ := hmem_inv g₁ hg₁
    obtain ⟨g', hg'_mem, hg'_id, hrg'⟩ := (C.mem_readersOf_iff (.var xi)).mp hK
    have hgeq : g = g' := eq_of_mem_of_id_eq hWF.1 hg_mem hg'_mem hg'_id.symm
    subst hgeq
    obtain ⟨r₁, n₁, r₂, n₂, hi1, hi2, _, hraw⟩ := C.gate_lit_inputs_of_norm hnorm hg_mem
    rw [hraw (.var xi)] at hrg'
    by_cases h1 : r₁ = .var xi
    · subst h1
      exact Or.inl ⟨b + n₁, by simp [GateNode.substVar, hi1, Wire.substVar, Wire.addConst]⟩
    · have h2 : r₂ = .var xi := by
        by_cases h : r₂ = .var xi; exact h; simp [h1, h] at hrg'
      subst h2
      exact Or.inr ⟨b + n₂, by simp [GateNode.substVar, hi2, Wire.substVar, Wire.addConst]⟩
  have hnoChain_K : ∀ g₁ ∈ C₁.gates, g₁.id ∈ C.readersOf (.var xi) →
      C₁.isExclGate g₁.id = true →
      ∀ z₁ ∈ C₁.gates, z₁.id ∈ C.readersOf (.var xi) → z₁.reads (.gate g₁.id) = 0 := by
    intro g₁ hg₁ hg₁K hex₁ z₁ hz₁ hz₁K
    obtain ⟨g, hg_mem, rfl⟩ := hmem_inv g₁ hg₁
    obtain ⟨z, hz_mem, rfl⟩ := hmem_inv z₁ hz₁
    have hgid : (g.substVar xi (.const b)).id = g.id := rfl
    have hzid : (z.substVar xi (.const b)).id = z.id := rfl
    rw [hgid] at hg₁K hex₁ ⊢
    rw [hzid] at hz₁K
    rw [hgate_reads z g.id]
    have hexC : C.isExclGate g.id = true := by rwa [← (hexcl_all g.id).2.2]
    obtain ⟨g', hg'_mem, hg'_id, hrg'⟩ := (C.mem_readersOf_iff (.var xi)).mp hg₁K
    have hgeq : g = g' := eq_of_mem_of_id_eq hWF.1 hg_mem hg'_mem hg'_id.symm
    subst hgeq
    obtain ⟨z', hz'_mem, hz'_id, hrz'⟩ := (C.mem_readersOf_iff (.var xi)).mp hz₁K
    have hzeq : z = z' := eq_of_mem_of_id_eq hWF.1 hz_mem hz'_mem hz'_id.symm
    subst hzeq
    by_contra hpos
    have h0 := C.no_shared_input_of_isExclGate hWF hnorm hg_mem hz_mem hexC
      (Nat.pos_of_ne_zero hpos) hrg'
    omega
  exact ⟨hWF₁, hg_eq, hids_eq, hlen_eq, hxi0, hv_other, hexcl_all, hmem_inv,
    hconst_K, hnoChain_K⟩

/-! ### Case 2: Active Variable of Out-Degree `d ≥ 3` (`Subcases 2.1 & 2.2`) -/

def IsCase2 {n : ℕ} (C : B2Dag n) : Prop :=
  ∃ xi : Fin n, 3 ≤ C.varDeg xi

theorem case2_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot1 : ¬ IsCase1 S.1) (hc2 : IsCase2 S.1) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change ¬ IsCase1 C at hnot1
  change IsCase2 C at hc2
  obtain ⟨xi, hdeg_xi⟩ := hc2
  obtain ⟨hout_var0, _, _, _, _⟩ := C.out_lit_gate_of_norm hWF hnorm hnt
  have hxi_used : xi ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  let K := C.readersOf (.var xi)
  have hK_sub : K ⊆ gateIds C.gates := C.readersOf_subset_gateIds (.var xi)
  have hK_card : K.card = C.varDeg xi := C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.var xi)
  let Bad2 : Finset ℕ := K.filter fun gid =>
    ¬ (C.isExclGate gid = true) ∧
    ∃ g ∈ C.gates, g.id = gid ∧
      ∃ y : Fin n, y ≠ xi ∧ C.varDeg y = 1 ∧ 1 ≤ g.reads (.var y)
  have hBad2_sub : Bad2 ⊆ K := Finset.filter_subset _ _
  have hBad2_le : Bad2.card ≤ C.varDeg xi := hK_card ▸ Finset.card_le_card hBad2_sub
  by_cases h21 : 4 ≤ C.varDeg xi ∨ Bad2.card ≤ 2
  · -- Subcase 2.1: 1-step bit-fixing `xi ← b ∈ {0, 1}`
    let C₁ : ZMod 2 → B2Dag n := fun b => C.substAffine ⟨xi, ∅, b⟩
    let C_mid : ZMod 2 → B2Dag n := fun b => foldConstSet K (C₁ b)
    have hmid : ∀ b : ZMod 2,
        (C_mid b).WF ∧
        (C_mid b).usedVars ⊆ C.usedVars \ {xi} ∧
        (∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b).Sat x → (C_mid b).eval x = C.eval x) ∧
        ((C_mid b).isNontrivial = true →
          (43 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - ((C_mid b).gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight ((C_mid b).varDeg v)))) := by
      intro b
      obtain ⟨hWF₁, _, hids₁, hlen₁, hxi0₁, hv_other₁, hexcl₁, hinv₁, hconst₁, hnoChain₁⟩ :=
        substBit_props hWF hnorm xi b
      have hK_sub₁ : K ⊆ gateIds (C₁ b).gates := hids₁.symm ▸ hK_sub
      have hfsp := foldConstSet_spec K (C₁ b) hWF₁ hK_sub₁ hconst₁ hnoChain₁
      have hfw := foldConstSet_weight_drop K (C₁ b) hWF₁ hK_sub₁ hconst₁ hnoChain₁
      have huns_sub : unsafeConstGates K (C₁ b) ⊆ Bad2 := by
        intro gid hgid
        simp only [unsafeConstGates, Finset.mem_filter] at hgid
        obtain ⟨hgidK, hnot_ex₁, g₁, hg₁_mem, rfl, y, hy1₁, hwy⟩ := hgid
        obtain ⟨g, hg_mem, rfl⟩ := hinv₁ g₁ hg₁_mem
        have hy_ne_xi : y ≠ xi := by
          intro hc; subst hc
          have h0 := hxi0₁
          dsimp [C₁] at hy1₁ h0
          omega
        have hy1_C : C.varDeg y = 1 := by
          rw [← hv_other₁ y hy_ne_xi]; exact hy1₁
        have hry : 1 ≤ (g.substVar xi (.const b)).reads (.var y) :=
          (collapseConstWire_spec (hconst₁ _ hg₁_mem hgidK)).2.2 (.var y) hwy
        have hy_ne_ref : (BaseRef.var y : BaseRef n) ≠ .var xi := by
          intro hc; injection hc with hc'; exact hy_ne_xi hc'
        rw [GateNode.reads_substVar g xi (.const b) hy_ne_ref] at hry
        have hr0 : (Wire.const b : Wire n).reads (.var y) = 0 := rfl
        rw [hr0, Nat.mul_zero, add_zero] at hry
        have hgid_id : (g.substVar xi (.const b)).id = g.id := rfl
        rw [hgid_id] at hgidK hnot_ex₁ ⊢
        rw [(hexcl₁ g.id).2.2] at hnot_ex₁
        simp only [Bad2, Finset.mem_filter]
        exact ⟨hgidK, hnot_ex₁, g, hg_mem, rfl, y, hy_ne_xi, hy1_C, hry⟩
      have huns_le : ((unsafeConstGates K (C₁ b)).card : ℝ) ≤ (Bad2.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card huns_sub)
      have hused₁ : (C₁ b).usedVars ⊆ C.usedVars \ {xi} := by
        have h := C.substAffine_usedVars_subset (eq := ⟨xi, ∅, b⟩) (Finset.notMem_empty xi)
        simpa using h
      refine ⟨hfsp.1, Finset.Subset.trans hfsp.2.2.1 hused₁,
        fun x hsat => (hfsp.2.1 x).trans (C.substAffine_eval hWF ⟨xi, ∅, b⟩ hsat),
        fun _ => ?_⟩
      -- Gate count drop `= C.varDeg xi`
      have hlen_mid : (C_mid b).gates.length + C.varDeg xi = C.gates.length := by
        have hl : (C_mid b).gates.length + K.card = (C₁ b).gates.length := hfsp.2.2.2.1
        have hl₁ : (C₁ b).gates.length = C.gates.length := hlen₁
        omega
      have hgate_drop : ((C.varDeg xi : ℕ) : ℝ) =
          (C.gates.length : ℝ) - ((C_mid b).gates.length : ℝ) := by
        have hcast : ((C_mid b).gates.length : ℝ) + (C.varDeg xi : ℝ) = (C.gates.length : ℝ) := by
          exact_mod_cast hlen_mid
        linarith
      -- `varWeight` drop from `C` to `C₁ b` is EXACTLY `+6` (on `xi`)!
      have hC_C₁_w :
          (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight ((C₁ b).varDeg v)) = 6 := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xi)]
        have hxi_w : B2Dag.varWeight (C.varDeg xi) = 6 := by
          have heq := B2Dag.varWeight_two_le_same (by omega : 2 ≤ C.varDeg xi) (le_refl 2)
          simpa [B2Dag.varWeight] using heq
        have herase0 : ((Finset.univ.erase xi).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C₁ b).varDeg v)) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          rw [hv_other₁ v (Finset.mem_erase.mp hv).1, sub_self]
        rw [hxi_w, hxi0₁, herase0]
        simp [B2Dag.varWeight]
      have hbad_cast_le : (Bad2.card : ℝ) ≤ (C.varDeg xi : ℝ) := Nat.cast_le.mpr hBad2_le
      rcases h21 with hd4 | hbad2
      · have hd4_r : (4 : ℝ) ≤ (C.varDeg xi : ℝ) := Nat.cast_le.mpr hd4
        linarith
      · have hd3_r : (3 : ℝ) ≤ (C.varDeg xi : ℝ) := Nat.cast_le.mpr hdeg_xi
        have hbad2_r : (Bad2.card : ℝ) ≤ 2 := Nat.cast_le.mpr hbad2
        linarith
    let Sbranch : ZMod 2 → NormState n := fun b => NormState.ofDag (C_mid b) (hmid b).1
    refine ⟨mkPlan1_ordered xi ∅ 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5), ?_⟩
    exact mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi ∅ 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5)
      hxi_used (Finset.empty_subset _)
      (fun b => Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hmid b).2.1)
      (fun b x hsat => (NormState.ofDag_eval _ _ x).trans ((hmid b).2.2.1 x hsat))
      (by norm_num) (by norm_num) (by norm_num)
      (normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (C_mid 0) (hmid 0).1 fun hntD _ =>
        (hmid 0).2.2.2 hntD)
      (fun b _ => normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (C_mid b) (hmid b).1 fun hntD _ =>
        (hmid b).2.2.2 hntD)
  · -- Subcase 2.2: `C.varDeg xi = 3` and `Bad2.card = 3`, so `Bad2 = K` (`3` distinct XOR gates
    -- `B₁, B₂, B₃` reading `xi` and three distinct 1-variables `y₁, y₂, y₃`)!
    have hd_eq3 : C.varDeg xi = 3 := by omega
    have hBad2_card3 : Bad2.card = 3 := by omega
    have hK_card3 : K.card = 3 := hK_card.trans hd_eq3
    have hBad2_eq_K : Bad2 = K :=
      Finset.eq_of_subset_of_card_le hBad2_sub (by omega)
    obtain ⟨id₁, id₂, id₃, hid12, hid13, hid23, hK_eq⟩ := Finset.card_eq_three.mp hK_card3
    -- Helper extracting `(B_r, y_r, c_r)` with `IsXor2Gate B_r (.var xi) (.var y_r) c_r`
    have hextract : ∀ gid ∈ K,
        ∃ (B : GateNode n) (y : Fin n) (cB : ZMod 2),
          B ∈ C.gates ∧ B.id = gid ∧ y ≠ xi ∧ C.varDeg y = 1 ∧
          IsXor2Gate B (.var xi) (.var y) cB := by
      intro gid hgidK
      have hgidB : gid ∈ Bad2 := hBad2_eq_K ▸ hgidK
      simp only [Bad2, Finset.mem_filter] at hgidB
      obtain ⟨_, _, B, hB_mem, hB_id, y, hy_ne, hy_deg1, hBy⟩ := hgidB
      obtain ⟨B', hB'_mem, hB'_id, hBxi⟩ := (C.mem_readersOf_iff (.var xi)).mp hgidK
      have hBeq : B = B' := eq_of_mem_of_id_eq hWF.1 hB_mem hB'_mem (hB_id.trans hB'_id.symm)
      subst hBeq
      have hne_ref : (BaseRef.var xi : BaseRef n) ≠ .var y := by
        intro hc; injection hc with hc'; exact hy_ne hc'.symm
      rcases C.gate_xor2_or_and2_of_norm hnorm hB_mem with ⟨r₁, r₂, cB, hxor⟩ | ⟨r₁, r₂, aB, bB, cB, hand⟩
      · have hx := isXor2Gate_of_classify hxor
        have h1 := hx.reads_eq (.var xi)
        have h2 := hx.reads_eq (.var y)
        by_cases hr1 : r₁ = .var xi
        · subst hr1
          have hr2 : r₂ = .var y := by
            by_cases h : r₂ = .var y; exact h
            rw [ite_neg_eq hne_ref, ite_neg_eq h] at h2; omega
          subst hr2
          exact ⟨B, y, cB, hB_mem, hB_id, hy_ne, hy_deg1, hx⟩
        · have hr2 : r₂ = .var xi := by
            by_cases h : r₂ = .var xi; exact h
            rw [ite_neg_eq hr1, ite_neg_eq h] at h1; omega
          subst hr2
          have hr1_y : r₁ = .var y := by
            by_cases h : r₁ = .var y; exact h
            rw [ite_neg_eq h, ite_neg_eq hne_ref] at h2; omega
          subst hr1_y
          exact ⟨B, y, cB, hB_mem, hB_id, hy_ne, hy_deg1, hx.symm⟩
      · exfalso
        have ha := isAnd2Gate_of_classify hand
        have h1 := ha.reads_eq (.var xi)
        have h2 := ha.reads_eq (.var y)
        have hsome_xi : (exclTreeOfRef C.isExclGate C.gates (.var xi)).isSome = true := by
          cases C.gates <;> rfl
        by_cases hr1 : r₁ = .var xi
        · subst hr1
          have hr2 : r₂ = .var y := by
            by_cases h : r₂ = .var y; exact h
            rw [ite_neg_eq hne_ref, ite_neg_eq h] at h2; omega
          subst hr2
          exact hnot1 ⟨B, hB_mem, .var xi, y, aB, bB, cB, ha, hy_deg1, hsome_xi⟩
        · have hr2 : r₂ = .var xi := by
            by_cases h : r₂ = .var xi; exact h
            rw [ite_neg_eq hr1, ite_neg_eq h] at h1; omega
          subst hr2
          have hr1_y : r₁ = .var y := by
            by_cases h : r₁ = .var y; exact h
            rw [ite_neg_eq h, ite_neg_eq hne_ref] at h2; omega
          subst hr1_y
          exact hnot1 ⟨B, hB_mem, .var xi, y, bB, aB, cB, ha.symm, hy_deg1, hsome_xi⟩
    have hm1 : id₁ ∈ K := by rw [hK_eq]; simp
    have hm2 : id₂ ∈ K := by rw [hK_eq]; simp
    have hm3 : id₃ ∈ K := by rw [hK_eq]; simp
    obtain ⟨B₁, y₁, c₁, hB₁_mem, hB₁_id, hy1i, hy1_deg, hxor₁⟩ := hextract id₁ hm1
    obtain ⟨B₂, y₂, c₂, hB₂_mem, hB₂_id, hy2i, hy2_deg, hxor₂⟩ := hextract id₂ hm2
    obtain ⟨B₃, y₃, c₃, hB₃_mem, hB₃_id, hy3i, hy3_deg, hxor₃⟩ := hextract id₃ hm3
    -- Pairwise distinctness of `y₁, y₂, y₃` from `varDeg y_r = 1` and distinct gate IDs
    have hdistinct_y : ∀ {Ga Gb : GateNode n} {ya yb : Fin n} {ca cb : ZMod 2},
        Ga ∈ C.gates → Gb ∈ C.gates → Ga.id ≠ Gb.id → C.varDeg ya = 1 →
        IsXor2Gate Ga (.var xi) (.var ya) ca →
        IsXor2Gate Gb (.var xi) (.var yb) cb → ya ≠ yb := by
      intro Ga Gb ya yb ca cb hGa hGb hne_id hya1 hxa hxb heq_y
      subst heq_y
      have hra : Ga.reads (.var ya) = 1 := by
        rw [hxa.reads_eq (.var ya), ite_neg_eq hxa.ne_inputs, ite_pos_eq rfl, zero_add]
      have hrb : Gb.reads (.var ya) = 1 := by
        rw [hxb.reads_eq (.var ya), ite_neg_eq hxb.ne_inputs, ite_pos_eq rfl, zero_add]
      obtain ⟨restA, hfA⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hGa
      obtain ⟨prefA, hsplitA⟩ := B2Dag.eq_append_cons_of_findGateSuffix hfA
      have h2 : 2 ≤ C.varDeg ya := by
        dsimp [B2Dag.varDeg, B2Dag.outdeg]
        rw [hsplitA, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have hother : Gb ∈ prefA ∨ Gb ∈ restA := by
          rw [hsplitA] at hGb
          rcases List.mem_append.mp hGb with hp | hcr
          · exact Or.inl hp
          · rcases List.mem_cons.mp hcr with rfl | hr
            · exact False.elim (hne_id rfl)
            · exact Or.inr hr
        rcases hother with hp | hr
        · have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := GateNode.reads (.var ya)) hp)
          omega
        · have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := GateNode.reads (.var ya)) hr)
          omega
      omega
    have hy12 : y₁ ≠ y₂ :=
      hdistinct_y hB₁_mem hB₂_mem (by rw [hB₁_id, hB₂_id]; exact hid12) hy1_deg hxor₁ hxor₂
    have hy13 : y₁ ≠ y₃ :=
      hdistinct_y hB₁_mem hB₃_mem (by rw [hB₁_id, hB₃_id]; exact hid13) hy1_deg hxor₁ hxor₃
    have hy23 : y₂ ≠ y₃ :=
      hdistinct_y hB₂_mem hB₃_mem (by rw [hB₂_id, hB₃_id]; exact hid23) hy2_deg hxor₂ hxor₃
    -- Chain 3 applications of `projectOneVarXorOntoHub`!
    let D_step1 : ZMod 2 → B2Dag n := fun b₁ =>
      projectOneVarXorOntoHub C xi y₁ B₁.id c₁ b₁
    let D_step2 : ZMod 2 → ZMod 2 → B2Dag n := fun b₁ b₂ =>
      projectOneVarXorOntoHub (D_step1 b₁) xi y₂ B₂.id c₂ b₂
    let D_step3 : ZMod 2 → ZMod 2 → ZMod 2 → B2Dag n := fun b₁ b₂ b₃ =>
      projectOneVarXorOntoHub (D_step2 b₁ b₂) xi y₃ B₃.id c₃ b₃
    have hstep3_props : ∀ b₁ b₂ b₃ : ZMod 2,
        let D := D_step3 b₁ b₂ b₃
        D.WF ∧
        D.usedVars ⊆ C.usedVars \ ({y₁, y₂, y₃} : Finset (Fin n)) ∧
        (∀ x : Fin n → ZMod 2,
          (AffineEq.mk y₁ {xi} b₁).Sat x →
          (AffineEq.mk y₂ {xi} b₂).Sat x →
          (AffineEq.mk y₃ {xi} b₃).Sat x →
          D.eval x = C.eval x) ∧
        (D.isNontrivial = true →
          (132 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D.gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)))) := by
      intro b₁ b₂ b₃
      -- Step 1 (`y₁ ← xi ⊕ b₁`, fold `B₁`)
      have hs1 := projectOneVarXorOntoHub_spec hWF (hout_var0 y₁) hy1i hy1_deg hB₁_mem hxor₁ b₁
      have hB₂_in1 : B₂ ∈ (D_step1 b₁).gates := by
        refine hs1.2.2.2.2.2.2.2.2 B₂ hB₂_mem (by rw [hB₂_id, hB₁_id]; exact hid12.symm) ?_ ?_
        · rw [hxor₂.reads_eq (.var y₁)]
          have h1 : (BaseRef.var xi : BaseRef n) ≠ .var y₁ := by
            intro hc; injection hc with hc'; exact hy1i hc'.symm
          have h2 : (BaseRef.var y₂ : BaseRef n) ≠ .var y₁ := by
            intro hc; injection hc with hc'; exact hy12 hc'.symm
          simp [h1, h2]
        · rw [hxor₂.reads_eq (.gate B₁.id)]; simp
      have hB₃_in1 : B₃ ∈ (D_step1 b₁).gates := by
        refine hs1.2.2.2.2.2.2.2.2 B₃ hB₃_mem (by rw [hB₃_id, hB₁_id]; exact hid13.symm) ?_ ?_
        · rw [hxor₃.reads_eq (.var y₁)]
          have h1 : (BaseRef.var xi : BaseRef n) ≠ .var y₁ := by
            intro hc; injection hc with hc'; exact hy1i hc'.symm
          have h2 : (BaseRef.var y₃ : BaseRef n) ≠ .var y₁ := by
            intro hc; injection hc with hc'; exact hy13 hc'.symm
          simp [h1, h2]
        · rw [hxor₃.reads_eq (.gate B₁.id)]; simp
      -- Step 2 (`y₂ ← xi ⊕ b₂`, fold `B₂`)
      have hy2_deg1 : (D_step1 b₁).varDeg y₂ = 1 :=
        (hs1.2.2.2.2.2.2.2.1 y₂ hy12.symm hy2i).trans hy2_deg
      have hout2_y2 : (D_step1 b₁).out.reads (.var y₂) = 0 :=
        (hs1.2.2.1 y₂).trans (hout_var0 y₂)
      have hs2 := projectOneVarXorOntoHub_spec hs1.1 hout2_y2 hy2i hy2_deg1 hB₂_in1 hxor₂ b₂
      have hB₃_in2 : B₃ ∈ (D_step2 b₁ b₂).gates := by
        refine hs2.2.2.2.2.2.2.2.2 B₃ hB₃_in1 (by rw [hB₃_id, hB₂_id]; exact hid23.symm) ?_ ?_
        · rw [hxor₃.reads_eq (.var y₂)]
          have h1 : (BaseRef.var xi : BaseRef n) ≠ .var y₂ := by
            intro hc; injection hc with hc'; exact hy2i hc'.symm
          have h2 : (BaseRef.var y₃ : BaseRef n) ≠ .var y₂ := by
            intro hc; injection hc with hc'; exact hy23 hc'.symm
          simp [h1, h2]
        · rw [hxor₃.reads_eq (.gate B₂.id)]; simp
      -- Step 3 (`y₃ ← xi ⊕ b₃`, fold `B₃`)
      have hy3_deg2 : (D_step2 b₁ b₂).varDeg y₃ = 1 :=
        (hs2.2.2.2.2.2.2.2.1 y₃ hy23.symm hy3i).trans
          ((hs1.2.2.2.2.2.2.2.1 y₃ hy13.symm hy3i).trans hy3_deg)
      have hout3_y3 : (D_step2 b₁ b₂).out.reads (.var y₃) = 0 :=
        (hs2.2.2.1 y₃).trans ((hs1.2.2.1 y₃).trans (hout_var0 y₃))
      have hs3 := projectOneVarXorOntoHub_spec hs2.1 hout3_y3 hy3i hy3_deg2 hB₃_in2 hxor₃ b₃
      let D := D_step3 b₁ b₂ b₃
      -- Degrees in `D`: `y₁, y₂, y₃, xi` all `0`, all other `v` equal `C.varDeg v`!
      have hD_y3 : D.varDeg y₃ = 0 := hs3.2.2.2.2.2.1
      have hD_y2 : D.varDeg y₂ = 0 :=
        (hs3.2.2.2.2.2.2.2.1 y₂ hy23 hy2i).trans hs2.2.2.2.2.2.1
      have hD_y1 : D.varDeg y₁ = 0 :=
        (hs3.2.2.2.2.2.2.2.1 y₁ hy13 hy1i).trans
          ((hs2.2.2.2.2.2.2.2.1 y₁ hy12 hy1i).trans hs1.2.2.2.2.2.1)
      have hD_xi : D.varDeg xi = 0 := by
        have h1 : (D_step1 b₁).varDeg xi + 1 = C.varDeg xi := hs1.2.2.2.2.2.2.1
        have h2 : (D_step2 b₁ b₂).varDeg xi + 1 = (D_step1 b₁).varDeg xi := hs2.2.2.2.2.2.2.1
        have h3 : D.varDeg xi + 1 = (D_step2 b₁ b₂).varDeg xi := hs3.2.2.2.2.2.2.1
        omega
      have hD_other : ∀ v : Fin n, v ≠ xi → v ≠ y₁ → v ≠ y₂ → v ≠ y₃ →
          D.varDeg v = C.varDeg v := by
        intro v hvi hv1 hv2 hv3
        exact (hs3.2.2.2.2.2.2.2.1 v hv3 hvi).trans
          ((hs2.2.2.2.2.2.2.2.1 v hv2 hvi).trans (hs1.2.2.2.2.2.2.2.1 v hv1 hvi))
      have hD_out0 : ∀ v : Fin n, D.out.reads (.var v) = 0 := by
        intro v
        exact (hs3.2.2.1 v).trans ((hs2.2.2.1 v).trans ((hs1.2.2.1 v).trans (hout_var0 v)))
      have hD_used : D.usedVars ⊆ C.usedVars \ ({y₁, y₂, y₃} : Finset (Fin n)) := by
        intro v hv
        have hv_pos : 1 ≤ D.varDeg v := by
          simp only [B2Dag.usedVars, Finset.mem_filter, Finset.mem_univ, true_and,
            hD_out0 v, add_zero] at hv
          exact hv
        have hvy1 : v ≠ y₁ := fun hc => by subst hc; omega
        have hvy2 : v ≠ y₂ := fun hc => by subst hc; omega
        have hvy3 : v ≠ y₃ := fun hc => by subst hc; omega
        have hvxi : v ≠ xi := fun hc => by subst hc; omega
        have hCv_pos : 1 ≤ C.varDeg v := by
          rw [← hD_other v hvxi hvy1 hvy2 hvy3]; exact hv_pos
        refine Finset.mem_sdiff.mpr ⟨C.mem_usedVars_of_pos_varDeg hCv_pos, ?_⟩
        simp [hvy1, hvy2, hvy3]
      have hD_len : D.gates.length + 3 = C.gates.length := by
        have l1 : (D_step1 b₁).gates.length + 1 = C.gates.length := hs1.2.2.2.2.1
        have l2 : (D_step2 b₁ b₂).gates.length + 1 = (D_step1 b₁).gates.length := hs2.2.2.2.2.1
        have l3 : D.gates.length + 1 = (D_step2 b₁ b₂).gates.length := hs3.2.2.2.2.1
        omega
      refine ⟨hs3.1, hD_used, ?_, fun _ => ?_⟩
      · intro x hsat1 hsat2 hsat3
        exact (hs3.2.2.2.1 x hsat3).trans ((hs2.2.2.2.1 x hsat2).trans (hs1.2.2.2.1 x hsat1))
      · have hgate_drop : (3 : ℝ) = (C.gates.length : ℝ) - (D.gates.length : ℝ) := by
          have hcast : (D.gates.length : ℝ) + 3 = (C.gates.length : ℝ) := by
            exact_mod_cast hD_len
          linarith
        -- Sum of `varWeight` drops across `{xi, y₁, y₂, y₃}` is `6 + 3 * (29/5) = 117/5`!
        let Q : Finset (Fin n) := {xi, y₁, y₂, y₃}
        have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
        have hrest0 : ((Finset.univ \ Q).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D.varDeg v)) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hv
          rw [hD_other v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2, sub_self]
        have hxi_not : xi ∉ ({y₁, y₂, y₃} : Finset (Fin n)) := by
          simp [hy1i.symm, hy2i.symm, hy3i.symm]
        have hy1_not : y₁ ∉ ({y₂, y₃} : Finset (Fin n)) := by
          simp [hy12, hy13]
        have hy2_not : y₂ ∉ ({y₃} : Finset (Fin n)) := by
          simp [hy23]
        have hQ_sum : (Q.sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D.varDeg v)) = (117 : ℝ) / 5 := by
          dsimp [Q]
          rw [Finset.sum_insert hxi_not, Finset.sum_insert hy1_not,
            Finset.sum_insert hy2_not, Finset.sum_singleton]
          rw [hd_eq3, hy1_deg, hy2_deg, hy3_deg, hD_xi, hD_y1, hD_y2, hD_y3]
          simp [B2Dag.varWeight]
          norm_num
        rw [hrest0, hQ_sum, zero_add]
        linarith
    let Sbranch : ZMod 2 → ZMod 2 → ZMod 2 → NormState n := fun b₁ b₂ b₃ =>
      NormState.ofDag (D_step3 b₁ b₂ b₃) (hstep3_props b₁ b₂ b₃).1
    refine ⟨mkPlan3_8way xi y₁ y₂ y₃ Sbranch, ?_⟩
    exact mkPlan3_8way_valid ⟨C, hWF, hnorm⟩ xi y₁ y₂ y₃
      hy1i hy2i hy3i hy12 hy13 hy23 Sbranch
      hxi_used
      (C.mem_usedVars_of_pos_varDeg (by omega))
      (C.mem_usedVars_of_pos_varDeg (by omega))
      (C.mem_usedVars_of_pos_varDeg (by omega))
      (fun b₁ b₂ b₃ =>
        Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hstep3_props b₁ b₂ b₃).2.1)
      (fun b₁ b₂ b₃ x h1 h2 h3 =>
        (NormState.ofDag_eval _ _ x).trans ((hstep3_props b₁ b₂ b₃).2.2.1 x h1 h2 h3))
      (fun b₁ b₂ b₃ =>
        normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (D_step3 b₁ b₂ b₃)
          (hstep3_props b₁ b₂ b₃).1 fun hntD _ => (hstep3_props b₁ b₂ b₃).2.2.2 hntD)


/-! ### Compositional Consumer-Preservation Invariant for `foldConstSet` -/

lemma eq_append_cons_of_findGateSuffix {n : ℕ} {tid : ℕ} {g : GateNode n}
    {gs rest : List (GateNode n)} (hf : findGateSuffix tid gs = some (g, rest)) :
    ∃ pref : List (GateNode n), gs = pref ++ g :: rest := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons h tail ih =>
      dsimp [findGateSuffix] at hf
      by_cases heq : h.id = tid
      · rw [ite_pos_eq heq] at hf
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl⟩
        exact ⟨[], rfl⟩
      · rw [ite_neg_eq heq] at hf
        obtain ⟨pref, htail⟩ := ih hf
        exact ⟨h :: pref, by simp [htail]⟩

lemma gate_eq_of_mem_wf {n : ℕ} {gs : List (GateNode n)} (hwf : GatesWF gs)
    {g₁ g₂ : GateNode n} (h1 : g₁ ∈ gs) (h2 : g₂ ∈ gs) (hid : g₁.id = g₂.id) :
    g₁ = g₂ := by
  induction gs with
  | nil => cases h1
  | cons h rest ih =>
      obtain ⟨hnot, _, hrest⟩ := hwf
      rcases List.mem_cons.mp h1 with rfl | hm1 <;>
        rcases List.mem_cons.mp h2 with rfl | hm2
      · rfl
      · exact False.elim (hnot (mem_gateIds_iff.mpr ⟨g₂, hm2, hid.symm⟩))
      · exact False.elim (hnot (mem_gateIds_iff.mpr ⟨g₁, hm1, hid⟩))
      · exact ih hrest hm1 hm2

/-- Gate IDs strictly above `A` in topological order (`C.gates` has consumers before inputs). -/
def aboveIds {n : ℕ} (C : B2Dag n) (A : GateNode n) (restA : List (GateNode n)) : Finset ℕ :=
  gateIds C.gates \ insert A.id (gateIds restA)

lemma readersOf_gate_subset_aboveIds {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {A : GateNode n} {restA : List (GateNode n)}
    (hfA : findGateSuffix A.id C.gates = some (A, restA)) :
    C.readersOf (.gate A.id) ⊆ aboveIds C A restA := by
  obtain ⟨_, _, _, hvalA, hwfRestA, hA_not_rest, _⟩ := findGateSuffix_some_props hWF.1 hfA
  obtain ⟨prefA, hsplitA⟩ := eq_append_cons_of_findGateSuffix hfA
  intro gid hgid
  simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hgid
  obtain ⟨g, ⟨hg_mem, hg_reads⟩, rfl⟩ := hgid
  refine Finset.mem_sdiff.mpr ⟨mem_gateIds_iff.mpr ⟨g, hg_mem, rfl⟩, ?_⟩
  intro hmem_below
  rcases Finset.mem_insert.mp hmem_below with hid_eq | hmem_rest
  · have hgA : g = A := gate_eq_of_mem_wf hWF.1 hg_mem
      (by rw [hsplitA]; exact List.mem_append_right _ (List.mem_cons_self ..)) hid_eq
    subst hgA
    have h0 := GateNode.reads_gate_zero_of_valid hA_not_rest hvalA
    omega
  · obtain ⟨g', hg'_rest, hg'_id⟩ := mem_gateIds_iff.mp hmem_rest
    have hg'_C : g' ∈ C.gates := by
      rw [hsplitA]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hg'_rest)
    have hg_eq : g = g' := gate_eq_of_mem_wf hWF.1 hg_mem hg'_C hg'_id.symm
    subst hg_eq
    obtain ⟨rest_g, hfg⟩ := B2Dag.findGateSuffix_of_mem_wf hwfRestA hg'_rest
    obtain ⟨_, _, _, hval_g, _, _, hsub_g⟩ := findGateSuffix_some_props hwfRestA hfg
    have hA_not_g : A.id ∉ gateIds rest_g := fun hm =>
      hA_not_rest (Finset.mem_of_mem_erase (hsub_g hm))
    have h0 := GateNode.reads_gate_zero_of_valid hA_not_g hval_g
    omega

lemma reads_aboveIds_zero_of_below {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {A : GateNode n} {restA : List (GateNode n)}
    (hfA : findGateSuffix A.id C.gates = some (A, restA))
    {h : GateNode n} (hh_mem : h ∈ C.gates) (hh_not_above : h.id ∉ aboveIds C A restA)
    {gid : ℕ} (hgid_above : gid ∈ aboveIds C A restA) :
    h.reads (.gate gid) = 0 := by
  obtain ⟨_, _, _, hvalA, hwfRestA, _, _⟩ := findGateSuffix_some_props hWF.1 hfA
  obtain ⟨prefA, hsplitA⟩ := eq_append_cons_of_findGateSuffix hfA
  have hgid_not_below : gid ∉ insert A.id (gateIds restA) := (Finset.mem_sdiff.mp hgid_above).2
  have hgid_not_rest : gid ∉ gateIds restA := fun hm =>
    hgid_not_below (Finset.mem_insert_of_mem hm)
  have hh_in_C : h.id ∈ gateIds C.gates := mem_gateIds_iff.mpr ⟨h, hh_mem, rfl⟩
  have hh_below : h.id ∈ insert A.id (gateIds restA) := by
    by_contra hc
    exact hh_not_above (Finset.mem_sdiff.mpr ⟨hh_in_C, hc⟩)
  rcases Finset.mem_insert.mp hh_below with hid_eq | hmem_rest
  · have hhA : h = A := gate_eq_of_mem_wf hWF.1 hh_mem
      (by rw [hsplitA]; exact List.mem_append_right _ (List.mem_cons_self ..)) hid_eq
    subst hhA
    exact GateNode.reads_gate_zero_of_valid hgid_not_rest hvalA
  · obtain ⟨h', hh'_rest, hh'_id⟩ := mem_gateIds_iff.mp hmem_rest
    have hh'_C : h' ∈ C.gates := by
      rw [hsplitA]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hh'_rest)
    have hh_eq : h = h' := gate_eq_of_mem_wf hWF.1 hh_mem hh'_C hh'_id.symm
    subst hh_eq
    obtain ⟨rest_h, hfh⟩ := B2Dag.findGateSuffix_of_mem_wf hwfRestA hh'_rest
    obtain ⟨_, _, _, hval_h, _, _, hsub_h⟩ := findGateSuffix_some_props hwfRestA hfh
    have hgid_not_h : gid ∉ gateIds rest_h := fun hm =>
      hgid_not_rest (Finset.mem_of_mem_erase (hsub_h hm))
    exact GateNode.reads_gate_zero_of_valid hgid_not_h hval_h

/-- Structural invariant tracking gates in `aboveIds C A restA` across affine substitutions,
constant gate foldings at or below `A`, and dead-gate prunings below `A`. -/
structure PreservesConsumersOf {n : ℕ} (C : B2Dag n) (A : GateNode n)
    (restA : List (GateNode n)) (foldedA : Bool) (D : B2Dag n) : Prop where
  wf : D.WF
  target_mem : foldedA = false → A.id ∈ gateIds D.gates
  out_above : ∀ gid ∈ aboveIds C A restA, D.out.reads (.gate gid) = C.out.reads (.gate gid)
  outdeg_above : ∀ gid ∈ aboveIds C A restA, D.outdeg (.gate gid) = C.outdeg (.gate gid)
  below_zero : ∀ h' ∈ D.gates, h'.id ∉ aboveIds C A restA →
    ∀ gid ∈ aboveIds C A restA, h'.reads (.gate gid) = 0
  above_gates : ∀ g ∈ C.gates, g.id ∈ aboveIds C A restA →
    ∃ g' ∈ D.gates,
      g'.id = g.id ∧
      (if foldedA then (1 ≤ g.reads (.gate A.id) → hasConstInput g')
       else g'.reads (.gate A.id) = g.reads (.gate A.id)) ∧
      (∀ gid ∈ aboveIds C A restA, g'.reads (.gate gid) = g.reads (.gate gid))

lemma preservesConsumersOf_refl {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {A : GateNode n} {restA : List (GateNode n)}
    (hfA : findGateSuffix A.id C.gates = some (A, restA)) :
    PreservesConsumersOf C A restA false C where
  wf := hWF
  target_mem := fun _ => by
    obtain ⟨prefA, hsplitA⟩ := eq_append_cons_of_findGateSuffix hfA
    refine mem_gateIds_iff.mpr ⟨A, ?_, rfl⟩
    rw [hsplitA]; exact List.mem_append_right _ (List.mem_cons_self ..)
  out_above := fun _ _ => rfl
  outdeg_above := fun _ _ => rfl
  below_zero := fun _ hh hnot _ hgid => reads_aboveIds_zero_of_below hWF hfA hh hnot hgid
  above_gates := fun g hg _ => ⟨g, hg, rfl, rfl, fun _ _ => rfl⟩

lemma PreservesConsumersOf.above_subset_gateIds {n : ℕ} {C D : B2Dag n}
    {A : GateNode n} {restA : List (GateNode n)} {foldedA : Bool}
    (hp : PreservesConsumersOf C A restA foldedA D) :
    aboveIds C A restA ⊆ gateIds D.gates := by
  intro gid hgid
  obtain ⟨g, hg_mem, hg_id⟩ := mem_gateIds_iff.mp (Finset.mem_sdiff.mp hgid).1
  subst hg_id
  obtain ⟨g', hg'_mem, hg'_id, _, _⟩ := hp.above_gates g hg_mem hgid
  exact mem_gateIds_iff.mpr ⟨g', hg'_mem, hg'_id⟩

lemma PreservesConsumersOf.substAffine {n : ℕ} {C D : B2Dag n}
    {A : GateNode n} {restA : List (GateNode n)} {foldedA : Bool}
    (hp : PreservesConsumersOf C A restA foldedA D) (eq : AffineEq n) :
    PreservesConsumersOf C A restA foldedA (D.substAffine eq) := by
  let vs := eq.rhs.toList
  let sub := buildXorChain D.freshGateId vs
  let wRep := sub.2.addConst eq.cst
  obtain ⟨hwf_ch, hval_ch⟩ := buildXorChain_wf D.freshGateId vs
  have hwRep_val : wRep.Valid (gateIds sub.1) := Wire.valid_addConst eq.cst hval_ch
  have hwRep_zero_of_mem : ∀ gid ∈ gateIds D.gates,
      wRep.reads (.gate gid) = 0 ∧ (sub.1.map (GateNode.reads (.gate gid))).sum = 0 := by
    intro gid hgid
    have hlt : gid < D.freshGateId := D.lt_freshGateId hgid
    have hnot_ch : gid ∉ gateIds sub.1 := fun hm => by
      have hge := (buildXorChain_gateIds_bounds D.freshGateId vs hm).1
      omega
    exact ⟨Wire.reads_gate_zero_of_valid hnot_ch hwRep_val,
      (buildXorChain_reads_lt_gate hlt vs).1⟩
  have hD'_gates : (D.substAffine eq).gates =
      (D.gates.map fun g => g.substVar eq.lhs wRep) ++ sub.1 := rfl
  refine
    { wf := D.substAffine_wf hp.wf eq
      target_mem := fun hf => by
        rw [hD'_gates, gateIds_append, gateIds_map_substVar]
        exact Finset.mem_union_left _ (hp.target_mem hf)
      out_above := fun gid hgid => by
        have hw0 := (hwRep_zero_of_mem gid (hp.above_subset_gateIds hgid)).1
        change (D.out.substVar eq.lhs wRep).reads (.gate gid) = _
        rw [Wire.reads_substVar D.out eq.lhs wRep (by intro hc; cases hc),
          hp.out_above gid hgid, hw0, Nat.mul_zero, add_zero]
      outdeg_above := fun gid hgid => by
        obtain ⟨hw0, hsub0⟩ := hwRep_zero_of_mem gid (hp.above_subset_gateIds hgid)
        change (((D.gates.map fun g => g.substVar eq.lhs wRep) ++ sub.1).map
          (GateNode.reads (.gate gid))).sum = _
        rw [List.map_append, List.sum_append, hsub0, add_zero]
        have hmap_eq : ((D.gates.map fun g => g.substVar eq.lhs wRep).map
            (GateNode.reads (.gate gid))) = D.gates.map (GateNode.reads (.gate gid)) := by
          rw [List.map_map]
          refine List.map_congr_left fun g _ => ?_
          dsimp
          rw [GateNode.reads_substVar g eq.lhs wRep (by intro hc; cases hc),
            hw0, Nat.mul_zero, add_zero]
        rw [hmap_eq]
        exact hp.outdeg_above gid hgid
      below_zero := fun h' hh' hnot gid hgid => by
        obtain ⟨hw0, hsub0⟩ := hwRep_zero_of_mem gid (hp.above_subset_gateIds hgid)
        rw [hD'_gates] at hh'
        rcases List.mem_append.mp hh' with hmap | hch
        · obtain ⟨h, hh_mem, rfl⟩ := List.mem_map.mp hmap
          rw [GateNode.reads_substVar h eq.lhs wRep (by intro hc; cases hc),
            hp.below_zero h hh_mem hnot gid hgid, hw0, Nat.mul_zero]
        · have hle : h'.reads (.gate gid) ≤ (sub.1.map (GateNode.reads (.gate gid))).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hch)
          omega
      above_gates := fun g hg_mem hg_above => by
        obtain ⟨g', hg'_mem, hg'_id, hA_prop, hreads_prop⟩ := hp.above_gates g hg_mem hg_above
        refine ⟨g'.substVar eq.lhs wRep, ?_, hg'_id, ?_, ?_⟩
        · rw [hD'_gates]
          exact List.mem_append_left _ (List.mem_map_of_mem hg'_mem)
        · cases hfold : foldedA
          · simp only [hfold, Bool.false_eq_true, ↓reduceIte] at hA_prop ⊢
            have hwA0 := (hwRep_zero_of_mem A.id (hp.target_mem hfold)).1
            rw [GateNode.reads_substVar g' eq.lhs wRep (by intro hc; cases hc),
              hA_prop, hwA0, Nat.mul_zero, add_zero]
          · simp only [hfold, ↓reduceIte] at hA_prop ⊢
            intro h1
            rcases hA_prop h1 with ⟨c, hc⟩ | ⟨c, hc⟩
            · exact Or.inl ⟨c, by simp [GateNode.substVar, hc, Wire.substVar]⟩
            · exact Or.inr ⟨c, by simp [GateNode.substVar, hc, Wire.substVar]⟩
        · intro gid hgid
          have hw0 := (hwRep_zero_of_mem gid (hp.above_subset_gateIds hgid)).1
          rw [GateNode.reads_substVar g' eq.lhs wRep (by intro hc; cases hc),
            hreads_prop gid hgid, hw0, Nat.mul_zero, add_zero] }

lemma PreservesConsumersOf.foldGate_below_const {n : ℕ} {C D : B2Dag n}
    {A : GateNode n} {restA : List (GateNode n)} {foldedA : Bool}
    (hp : PreservesConsumersOf C A restA foldedA D)
    {tid : ℕ} (htid_mem : tid ∈ gateIds D.gates) (htid_not_above : tid ∉ aboveIds C A restA)
    (htid_ne_A : foldedA = false → tid ≠ A.id) (c : ZMod 2) :
    PreservesConsumersOf C A restA foldedA (D.foldGate tid (.const c)) := by
  obtain ⟨hWF', _, _⟩ := D.foldGate_const_wf_and_eval_at hp.wf htid_mem c
  obtain ⟨tG, htG_mem, htG_id⟩ := mem_gateIds_iff.mp htid_mem
  obtain ⟨rest_t, hft⟩ := B2Dag.findGateSuffix_of_mem_wf hp.wf.1 htG_mem
  rw [htG_id] at hft
  refine
    { wf := hWF'
      target_mem := fun hf => by
        change A.id ∈ gateIds (foldGateList tid (.const c) D.gates)
        rw [gateIds_foldGateList tid (.const c) hp.wf.1]
        exact Finset.mem_erase.mpr ⟨(htid_ne_A hf).symm, hp.target_mem hf⟩
      out_above := fun gid hgid => by
        have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate tid := by
          intro hc; injection hc with hc'; subst hc'; exact htid_not_above hgid
        change (D.out.substGate tid (.const c)).reads (.gate gid) = _
        rw [Wire.reads_substGate tid (.const c) D.out hne, hp.out_above gid hgid]
        rfl
      outdeg_above := fun gid hgid => by
        have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate tid := by
          intro hc; injection hc with hc'; subst hc'; exact htid_not_above hgid
        have ho := D.foldGate_outdeg hp.wf (.const c) hft hne
        have ht0 : tG.reads (.gate gid) = 0 :=
          hp.below_zero tG htG_mem (htG_id.symm ▸ htid_not_above) gid hgid
        have hw0 : (Wire.const c : Wire n).reads (.gate gid) = 0 := rfl
        rw [ht0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
        exact ho.trans (hp.outdeg_above gid hgid)
      below_zero := fun h' hh' hnot gid hgid => by
        obtain ⟨h, hh_mem, _, rfl⟩ := mem_foldGateList_inv hp.wf.1 hh'
        have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate tid := by
          intro hc; injection hc with hc'; subst hc'; exact htid_not_above hgid
        rw [GateNode.reads_substGate h tid (.const c) hne,
          hp.below_zero h hh_mem hnot gid hgid]
        rfl
      above_gates := fun g hg_mem hg_above => by
        obtain ⟨g', hg'_mem, hg'_id, hA_prop, hreads_prop⟩ := hp.above_gates g hg_mem hg_above
        have hg'_ne_tid : g'.id ≠ tid := by
          intro hc; rw [hg'_id] at hc; subst hc; exact htid_not_above hg_above
        refine ⟨g'.substGate tid (.const c),
          mem_foldGateList_of_ne (.const c) hp.wf.1 hg'_mem hg'_ne_tid, hg'_id, ?_, ?_⟩
        · cases hfold : foldedA
          · simp only [hfold, Bool.false_eq_true, ↓reduceIte] at hA_prop ⊢
            have hneA : (BaseRef.gate A.id : BaseRef n) ≠ .gate tid := by
              intro hc; injection hc with hc'; exact (htid_ne_A hfold) hc'.symm
            rw [GateNode.reads_substGate g' tid (.const c) hneA, hA_prop]
            rfl
          · simp only [hfold, ↓reduceIte] at hA_prop ⊢
            intro h1
            rcases hA_prop h1 with ⟨c₀, hc₀⟩ | ⟨c₀, hc₀⟩
            · exact Or.inl ⟨c₀, by simp [GateNode.substGate, hc₀, Wire.substGate]⟩
            · exact Or.inr ⟨c₀, by simp [GateNode.substGate, hc₀, Wire.substGate]⟩
        · intro gid hgid
          have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate tid := by
            intro hc; injection hc with hc'; subst hc'; exact htid_not_above hgid
          rw [GateNode.reads_substGate g' tid (.const c) hne, hreads_prop gid hgid]
          rfl }

lemma PreservesConsumersOf.foldGate_target_const {n : ℕ} {C D : B2Dag n}
    {A : GateNode n} {restA : List (GateNode n)}
    (hp : PreservesConsumersOf C A restA false D) (c : ZMod 2) :
    PreservesConsumersOf C A restA true (D.foldGate A.id (.const c)) := by
  have hA_mem : A.id ∈ gateIds D.gates := hp.target_mem rfl
  have hA_not_above : A.id ∉ aboveIds C A restA := by
    simp [aboveIds]
  obtain ⟨hWF', _, _⟩ := D.foldGate_const_wf_and_eval_at hp.wf hA_mem c
  obtain ⟨tA, htA_mem, htA_id⟩ := mem_gateIds_iff.mp hA_mem
  obtain ⟨rest_tA, hftA⟩ := B2Dag.findGateSuffix_of_mem_wf hp.wf.1 htA_mem
  rw [htA_id] at hftA
  refine
    { wf := hWF'
      target_mem := fun hf => by cases hf
      out_above := fun gid hgid => by
        have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
          intro hc; injection hc with hc'; subst hc'; exact hA_not_above hgid
        change (D.out.substGate A.id (.const c)).reads (.gate gid) = _
        rw [Wire.reads_substGate A.id (.const c) D.out hne, hp.out_above gid hgid]
        rfl
      outdeg_above := fun gid hgid => by
        have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
          intro hc; injection hc with hc'; subst hc'; exact hA_not_above hgid
        have ho := D.foldGate_outdeg hp.wf (.const c) hftA hne
        have ht0 : tA.reads (.gate gid) = 0 :=
          hp.below_zero tA htA_mem (htA_id.symm ▸ hA_not_above) gid hgid
        have hw0 : (Wire.const c : Wire n).reads (.gate gid) = 0 := rfl
        rw [ht0, hw0, Nat.mul_zero, add_zero, add_zero] at ho
        exact ho.trans (hp.outdeg_above gid hgid)
      below_zero := fun h' hh' hnot gid hgid => by
        obtain ⟨h, hh_mem, _, rfl⟩ := mem_foldGateList_inv hp.wf.1 hh'
        have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
          intro hc; injection hc with hc'; subst hc'; exact hA_not_above hgid
        rw [GateNode.reads_substGate h A.id (.const c) hne,
          hp.below_zero h hh_mem hnot gid hgid]
        rfl
      above_gates := fun g hg_mem hg_above => by
        obtain ⟨g', hg'_mem, hg'_id, hA_prop, hreads_prop⟩ := hp.above_gates g hg_mem hg_above
        simp only [Bool.false_eq_true, ↓reduceIte] at hA_prop
        have hg'_ne_A : g'.id ≠ A.id := by
          intro hc; rw [hg'_id] at hc; exact hA_not_above (hc ▸ hg_above)
        refine ⟨g'.substGate A.id (.const c),
          mem_foldGateList_of_ne (.const c) hp.wf.1 hg'_mem hg'_ne_A, hg'_id, ?_, ?_⟩
        · simp only [↓reduceIte]
          intro h1
          rw [← hA_prop] at h1
          dsimp [GateNode.reads] at h1
          have hw_const : ∀ w : Wire n, 1 ≤ w.reads (.gate A.id) →
              ∃ c' : ZMod 2, w.substGate A.id (.const c) = .const c' := by
            intro w hw
            cases w with
            | const _ => simp [Wire.reads] at hw
            | lit src neg =>
                cases src with
                | var _ => simp [Wire.reads] at hw
                | gate gid =>
                    have heq : gid = A.id := by
                      by_cases h : gid = A.id
                      · exact h
                      · simp [Wire.reads, h] at hw
                    subst heq
                    exact ⟨c + neg, by simp [Wire.substGate, Wire.addConst]⟩
          by_cases hw1 : 1 ≤ g'.in1.reads (.gate A.id)
          · obtain ⟨c', hc'⟩ := hw_const g'.in1 hw1
            exact Or.inl ⟨c', hc'⟩
          · have hw2 : 1 ≤ g'.in2.reads (.gate A.id) := by omega
            obtain ⟨c', hc'⟩ := hw_const g'.in2 hw2
            exact Or.inr ⟨c', hc'⟩
        · intro gid hgid
          have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
            intro hc; injection hc with hc'; subst hc'; exact hA_not_above hgid
          rw [GateNode.reads_substGate g' A.id (.const c) hne, hreads_prop gid hgid]
          rfl }

lemma PreservesConsumersOf.pruneDeadSet_below {n : ℕ} {C D : B2Dag n}
    {A : GateNode n} {restA : List (GateNode n)} {foldedA : Bool}
    (hp : PreservesConsumersOf C A restA foldedA D)
    {deadIds : Finset ℕ}
    (hdisj : Disjoint deadIds (aboveIds C A restA))
    (hnotA : foldedA = false → A.id ∉ deadIds)
    (hWF_pr : (D.pruneDeadSet deadIds).WF) :
    PreservesConsumersOf C A restA foldedA (D.pruneDeadSet deadIds) where
  wf := hWF_pr
  target_mem := fun hf => by
    change A.id ∈ gateIds (pruneGates deadIds D.gates)
    rw [gateIds_pruneGates]
    exact Finset.mem_sdiff.mpr ⟨hp.target_mem hf, hnotA hf⟩
  out_above := fun gid hgid => hp.out_above gid hgid
  outdeg_above := fun gid hgid => by
    have hpart := sum_reads_pruneGates deadIds (.gate gid) D.gates
    have hdead0 : ((D.gates.filter fun h => decide (h.id ∈ deadIds)).map
        (GateNode.reads (.gate gid))).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨h', hh'_filt, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hh'_mem, hh'_dead_b⟩ := List.mem_filter.mp hh'_filt
      have hh'_dead : h'.id ∈ deadIds := of_decide_eq_true hh'_dead_b
      have hh'_not_above : h'.id ∉ aboveIds C A restA :=
        Finset.disjoint_left.mp hdisj hh'_dead
      exact hp.below_zero h' hh'_mem hh'_not_above gid hgid
    change ((pruneGates deadIds D.gates).map (GateNode.reads (.gate gid))).sum = _
    have ho : (D.gates.map (GateNode.reads (.gate gid))).sum = C.outdeg (.gate gid) :=
      hp.outdeg_above gid hgid
    omega
  below_zero := fun h' hh' hnot gid hgid =>
    hp.below_zero h' (List.mem_of_mem_filter hh') hnot gid hgid
  above_gates := fun g hg_mem hg_above => by
    obtain ⟨g', hg'_mem, hg'_id, hA_prop, hreads_prop⟩ := hp.above_gates g hg_mem hg_above
    have hg'_not_dead : g'.id ∉ deadIds := by
      rw [hg'_id]; exact fun hd => Finset.disjoint_left.mp hdisj hd hg_above
    refine ⟨g', List.mem_filter.mpr ⟨hg'_mem, decide_eq_true hg'_not_dead⟩,
      hg'_id, hA_prop, hreads_prop⟩

/-- `substExclTree` on an input `r_T` of `A` (`1 ≤ A.reads r_T`) preserves `aboveIds C A restA`. -/
lemma preservesConsumersOf_substExclTree {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true)
    {A : GateNode n} {restA : List (GateNode n)}
    (hfA : findGateSuffix A.id C.gates = some (A, restA))
    {r_T : BaseRef n} (hval_rest : (Wire.lit r_T 0).Valid (gateIds restA))
    {ids : Finset ℕ} {lvs : List (Fin n)} {c_T : ZMod 2}
    (ht : exclTreeOfRef C.isExclGate C.gates r_T = some (ids, lvs, c_T))
    {i : Fin n} (hi : i ∈ lvs.toFinset) (hi_pos : 1 ≤ C.varDeg i) (b : ZMod 2) :
    PreservesConsumersOf C A restA false (C.substExclTree r_T ids lvs c_T i b) := by
  obtain ⟨_, _, _, _, hwfRestA, hA_not_rest, hsub_restA⟩ := findGateSuffix_some_props hWF.1 hfA
  have hval_r : (Wire.lit r_T 0).Valid (gateIds C.gates) :=
    Wire.valid_mono (Finset.Subset.trans hsub_restA (Finset.erase_subset _ _)) hval_rest
  have hsp := C.substExclTree_spec hWF hnorm hnt hval_r ht hi hi_pos b
  have hWF_CT : (C.substExclTree r_T ids lvs c_T i b).WF := hsp.1
  have ht_rest : exclTreeOfRef C.isExclGate restA r_T = some (ids, lvs, c_T) := by
    rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfA hval_rest]; exact ht
  obtain ⟨hids_sub_rest, _, _, _, _, _⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestA hval_rest ht_rest
  have hids_not_above : ∀ gid ∈ ids, gid ∉ aboveIds C A restA := by
    intro gid hgid hab
    exact (Finset.mem_sdiff.mp hab).2 (Finset.mem_insert_of_mem (hids_sub_rest hgid))
  have hA_not_ids : A.id ∉ ids := fun hm => hA_not_rest (hids_sub_rest hm)
  have hbase := preservesConsumersOf_refl hWF hfA
  cases hrT : r_T with
  | var j =>
      change PreservesConsumersOf C A restA false
        (C.substAffine ⟨i, lvs.toFinset.erase i, b⟩)
      exact hbase.substAffine ⟨i, lvs.toFinset.erase i, b⟩
  | gate rootId =>
      have hroot_rest : rootId ∈ gateIds restA := by
        simpa [hrT, Wire.Valid] using hval_rest
      have hroot_C : rootId ∈ gateIds C.gates := by
        simpa [hrT, Wire.Valid] using hval_r
      have hroot_not_above : rootId ∉ aboveIds C A restA := fun hab =>
        (Finset.mem_sdiff.mp hab).2 (Finset.mem_insert_of_mem hroot_rest)
      have hroot_ne_A : rootId ≠ A.id := fun hc => by subst hc; exact hA_not_rest hroot_rest
      have hdisj_er : Disjoint (ids.erase rootId) (aboveIds C A restA) := by
        rw [Finset.disjoint_left]
        intro gid hgid
        exact hids_not_above gid (Finset.mem_of_mem_erase hgid)
      have hA_not_er : A.id ∉ ids.erase rootId := fun hm =>
        hA_not_ids (Finset.mem_of_mem_erase hm)
      let eq : AffineEq n := ⟨i, lvs.toFinset.erase i, b⟩
      by_cases hdeg1 : C.varDeg i = 1
      · have hdef : C.substExclTree (.gate rootId) ids lvs c_T i b =
            (C.foldGate rootId (.const (b + c_T))).pruneDeadSet (ids.erase rootId) := by
          dsimp [B2Dag.substExclTree]; rw [ite_pos_eq hdeg1]
        rw [hrT] at hWF_CT
        rw [hdef] at hWF_CT ⊢
        exact (hbase.foldGate_below_const hroot_C hroot_not_above
          (fun _ => hroot_ne_A) (b + c_T)).pruneDeadSet_below
          hdisj_er (fun _ => hA_not_er) hWF_CT
      · have hdef : C.substExclTree (.gate rootId) ids lvs c_T i b =
            ((C.substAffine eq).foldGate rootId (.const (b + c_T))).pruneDeadSet
              (ids.erase rootId) := by
          dsimp [B2Dag.substExclTree, eq]; rw [ite_neg_eq hdeg1]
        rw [hrT] at hWF_CT
        rw [hdef] at hWF_CT ⊢
        have h1 := hbase.substAffine eq
        have hroot_C₀ : rootId ∈ gateIds (C.substAffine eq).gates := by
          change rootId ∈ gateIds ((C.gates.map _) ++ _)
          rw [gateIds_append, gateIds_map_substVar]
          exact Finset.mem_union_left _ hroot_C
        exact (h1.foldGate_below_const hroot_C₀ hroot_not_above
          (fun _ => hroot_ne_A) (b + c_T)).pruneDeadSet_below
          hdisj_er (fun _ => hA_not_er) hWF_CT

/-- Whenever `PreservesConsumersOf C A restA true D` holds (`A` has been folded to a constant),
`K := C.readersOf (.gate A.id)` satisfies all hypotheses of `foldConstSet_spec K D` and
`foldConstSet_weight_drop K D`. -/
lemma readersOf_ready_of_preserves {n : ℕ} {C D : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    {A : GateNode n} {restA : List (GateNode n)}
    (hfA : findGateSuffix A.id C.gates = some (A, restA))
    (hp : PreservesConsumersOf C A restA true D) :
    let K := C.readersOf (.gate A.id)
    K.card = C.outdeg (.gate A.id) ∧
    K ⊆ gateIds D.gates ∧
    (∀ g' ∈ D.gates, g'.id ∈ K → hasConstInput g') ∧
    (∀ g' ∈ D.gates, g'.id ∈ K → D.isExclGate g'.id = true →
      ∀ z' ∈ D.gates, z'.id ∈ K → z'.reads (.gate g'.id) = 0) := by
  intro K
  have hK_above : K ⊆ aboveIds C A restA := readersOf_gate_subset_aboveIds hWF hfA
  have hK_card : K.card = C.outdeg (.gate A.id) :=
    C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate A.id)
  have hK_sub_D : K ⊆ gateIds D.gates := Finset.Subset.trans hK_above hp.above_subset_gateIds
  have hinv_K : ∀ g' ∈ D.gates, g'.id ∈ K →
      ∃ g ∈ C.gates, g.id = g'.id ∧ 1 ≤ g.reads (.gate A.id) ∧
        hasConstInput g' ∧
        (∀ gid ∈ aboveIds C A restA, g'.reads (.gate gid) = g.reads (.gate gid)) := by
    intro g' hg'_mem hg'_K
    have hg'_above : g'.id ∈ aboveIds C A restA := hK_above hg'_K
    have hmem_K := hg'_K
    simp only [K, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hmem_K
    obtain ⟨g, ⟨hg_mem, hg_reads⟩, hg_id⟩ := hmem_K
    obtain ⟨g'', hg''_mem, hg''_id, hA_prop, hreads_prop⟩ :=
      hp.above_gates g hg_mem (hg_id.symm ▸ hg'_above)
    simp only [↓reduceIte] at hA_prop
    have heq_g' : g' = g'' :=
      gate_eq_of_mem_wf hp.wf.1 hg'_mem hg''_mem (hg_id.symm.trans hg''_id.symm)
    subst heq_g'
    exact ⟨g, hg_mem, hg''_id.symm, hg_reads, hA_prop hg_reads, hreads_prop⟩
  refine ⟨hK_card, hK_sub_D, ?_, ?_⟩
  · intro g' hg'_mem hg'_K
    exact (hinv_K g' hg'_mem hg'_K).choose_spec.2.2.2.1
  · intro g' hg'_mem hg'_K hex_D z' hz'_mem hz'_K
    obtain ⟨g, hg_mem, hg_id, hg_readsA, _, _⟩ := hinv_K g' hg'_mem hg'_K
    obtain ⟨z, hz_mem, hz_id, hz_readsA, _, hz_reads_above⟩ := hinv_K z' hz'_mem hz'_K
    have hg_above : g.id ∈ aboveIds C A restA := hg_id.symm ▸ (hK_above hg'_K)
    have hex_C : C.isExclGate g.id = true := by
      simp only [B2Dag.isExclGate, decide_eq_true_eq] at hex_D ⊢
      rw [← hg_id] at hex_D
      rwa [hp.out_above g.id hg_above, hp.outdeg_above g.id hg_above] at hex_D
    rw [← hg_id, hz_reads_above g.id hg_above]
    by_contra hpos
    have h1 : 1 ≤ z.reads (.gate g.id) := Nat.pos_of_ne_zero hpos
    have h0 := C.no_shared_input_of_isExclGate hWF hnorm hg_mem hz_mem hex_C h1 hg_readsA
    omega

/-! ### Case 3 Predicate, Bottom-Up `AND`-Gate Finder, and Bit-Fixing Safety -/

def IsCase3 {n : ℕ} (C : B2Dag n) : Prop :=
  ∃ A ∈ C.gates,
    C.out.reads (.gate A.id) = 0 ∧
    ¬ (C.isExclGate A.id = true) ∧
    ∃ (r₁ r₂ : BaseRef n) (cA : ZMod 2),
      classifyGate A = .xor2 r₁ r₂ cA ∧
      (exclTreeOfRef C.isExclGate C.gates r₁).isSome ∧
      (exclTreeOfRef C.isExclGate C.gates r₂).isSome

private lemma exclTreeOfRef_none_of_not_isExcl {n : ℕ} (isExcl : ℕ → Bool)
    {gid : ℕ} (hnot : ¬ (isExcl gid = true)) :
    ∀ gs : List (GateNode n), exclTreeOfRef isExcl gs (.gate gid) = none
  | [] => rfl
  | g :: rest => by
      dsimp [exclTreeOfRef]
      by_cases h : gid = g.id
      · subst h
        rw [ite_pos_eq rfl, ite_neg_eq hnot]
      · rw [ite_neg_eq h]
        exact exclTreeOfRef_none_of_not_isExcl isExcl hnot rest

private lemma exclTreeOfRef_append_cons_self {n : ℕ} (isExcl : ℕ → Bool)
    {pref : List (GateNode n)} {G : GateNode n} {restG : List (GateNode n)}
    (hwf : GatesWF (pref ++ G :: restG)) :
    exclTreeOfRef isExcl (pref ++ G :: restG) (.gate G.id) =
      exclTreeOfRef isExcl (G :: restG) (.gate G.id) := by
  induction pref with
  | nil => rfl
  | cons u p ih =>
      obtain ⟨hu_not, _, hrest⟩ := hwf
      have hne : G.id ≠ u.id := by
        intro hc
        exact hu_not (mem_gateIds_iff.mpr ⟨G, List.mem_append_right _ (List.mem_cons_self ..), hc⟩)
      dsimp [exclTreeOfRef]
      rw [ite_neg_eq hne]
      exact ih hrest

/-- Whenever `Case 0` and `Case 3` do not hold on a nontrivial normalized DAG `C`, the bottom-most
internal gate outside `T_{1-⊕}(C)` is an `AND`-gate `A` whose two inputs both lie in
`T_{1-⊕}(C)`. -/
theorem firstNonExclAndGate_of_not_case0_case3 {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true)
    (hnot0 : ¬ IsCase0 C) (hnot3 : ¬ IsCase3 C) :
    ∃ A ∈ C.gates,
      ∃ (r₁ r₂ : BaseRef n) (aA bA cA : ZMod 2),
        classifyGate A = .and2 r₁ r₂ aA bA cA ∧
        (exclTreeOfRef C.isExclGate C.gates r₁).isSome ∧
        (exclTreeOfRef C.isExclGate C.gates r₂).isSome := by
  obtain ⟨_, outId, c_out, hout_eq, hout_mem⟩ := C.out_lit_gate_of_norm hWF hnorm hnt
  obtain ⟨G_out, hGout_mem, hGout_id⟩ := mem_gateIds_iff.mp hout_mem
  have hout_reads_1 : C.out.reads (.gate outId) = 1 := by
    rw [hout_eq]; simp [Wire.reads]
  have hout_not_excl : ¬ (C.isExclGate outId = true) := by
    simp [B2Dag.isExclGate, hout_reads_1]
  have hout_none : exclTreeOfRef C.isExclGate C.gates (.gate G_out.id) = none := by
    rw [hGout_id]
    exact exclTreeOfRef_none_of_not_isExcl C.isExclGate hout_not_excl C.gates
  obtain ⟨restOut, hfOut⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hGout_mem
  -- Strong induction on `rest.length` among gates `G ∈ C.gates` with `exclTreeOfRef = none`
  have hdescend : ∀ (k : ℕ) (G : GateNode n) (restG : List (GateNode n)),
      restG.length ≤ k →
      G ∈ C.gates →
      findGateSuffix G.id C.gates = some (G, restG) →
      exclTreeOfRef C.isExclGate C.gates (.gate G.id) = none →
      ∃ A ∈ C.gates,
        ∃ (r₁ r₂ : BaseRef n) (aA bA cA : ZMod 2),
          classifyGate A = .and2 r₁ r₂ aA bA cA ∧
          (exclTreeOfRef C.isExclGate C.gates r₁).isSome ∧
          (exclTreeOfRef C.isExclGate C.gates r₂).isSome := by
    intro k
    induction k with
    | zero =>
        intro G restG hk hG_mem hfG hnoneG
        obtain ⟨_, _, _, hvalG, hwfRestG, _, _⟩ := findGateSuffix_some_props hWF.1 hfG
        have hrest_nil : restG = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
        have hinputs_var : ∀ r : BaseRef n, 1 ≤ G.reads r → (exclTreeOfRef C.isExclGate C.gates r).isSome := by
          intro r hr
          cases r with
          | var _ => simp [exclTreeOfRef]
          | gate gid =>
              have hmem_rest : gid ∈ gateIds restG := by
                by_contra hni
                have h0 := GateNode.reads_gate_zero_of_valid hni hvalG
                omega
              rw [hrest_nil] at hmem_rest
              simp [gateIds] at hmem_rest
        rcases C.gate_xor2_or_and2_of_norm hnorm hG_mem with
          ⟨r₁, r₂, cg, hcl⟩ | ⟨r₁, r₂, ag, bg, cg, hcl⟩
        · obtain ⟨_, _, hreads⟩ := classifyGate_xor2_spec hcl
          have hs1 : (exclTreeOfRef C.isExclGate C.gates r₁).isSome :=
            hinputs_var r₁ (by rw [hreads r₁]; simp)
          have hs2 : (exclTreeOfRef C.isExclGate C.gates r₂).isSome :=
            hinputs_var r₂ (by rw [hreads r₂]; simp)
          by_cases hexG : C.isExclGate G.id = true
          · obtain ⟨prefG, hsplitG⟩ := eq_append_cons_of_findGateSuffix hfG
            have ht_tail : exclTreeOfRef C.isExclGate (G :: restG) (.gate G.id) = none := by
              rw [← exclTreeOfRef_append_cons_self C.isExclGate (hsplitG ▸ hWF.1), ← hsplitG]
              exact hnoneG
            obtain ⟨⟨ids₁, lvs₁, c₁⟩, ht1⟩ := Option.isSome_iff_exists.mp hs1
            obtain ⟨⟨ids₂, lvs₂, c₂⟩, ht2⟩ := Option.isSome_iff_exists.mp hs2
            have hr1_rest : (Wire.lit r₁ 0).Valid (gateIds restG) := by
              cases r₁ with
              | var _ => trivial
              | gate id1 =>
                  have h1 : 1 ≤ G.reads (.gate id1) := by rw [hreads]; simp
                  by_contra hni; have h0 := GateNode.reads_gate_zero_of_valid hni hvalG; omega
            have hr2_rest : (Wire.lit r₂ 0).Valid (gateIds restG) := by
              cases r₂ with
              | var _ => trivial
              | gate id2 =>
                  have h1 : 1 ≤ G.reads (.gate id2) := by rw [hreads]; simp
                  by_contra hni; have h0 := GateNode.reads_gate_zero_of_valid hni hvalG; omega
            have ht1_rest : exclTreeOfRef C.isExclGate restG r₁ = some (ids₁, lvs₁, c₁) := by
              rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfG hr1_rest]; exact ht1
            have ht2_rest : exclTreeOfRef C.isExclGate restG r₂ = some (ids₂, lvs₂, c₂) := by
              rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfG hr2_rest]; exact ht2
            have hdisj := C.disjoint_exclTreeOfRef hWF hfG (fun d => hreads (.gate d)) ht1_rest ht2_rest
            simp only [exclTreeOfRef, ite_true, hexG, hcl, ht1_rest, ht2_rest, hdisj] at ht_tail
            cases ht_tail
          · have hout_le : C.out.reads (.gate G.id) ≤ 1 := by
              rw [hout_eq]; dsimp [Wire.reads]; split_ifs <;> omega
            by_cases hout1 : C.out.reads (.gate G.id) = 1
            · exact False.elim (hnot0 ⟨G, hG_mem, hout1, r₁, r₂, cg, hcl, hs1, hs2⟩)
            · have hout0 : C.out.reads (.gate G.id) = 0 := by omega
              exact False.elim (hnot3 ⟨G, hG_mem, hout0, hexG, r₁, r₂, cg, hcl, hs1, hs2⟩)
        · obtain ⟨_, _, hreads⟩ := classifyGate_and2_spec hcl
          exact ⟨G, hG_mem, r₁, r₂, ag, bg, cg, hcl,
            hinputs_var r₁ (by rw [hreads r₁]; simp),
            hinputs_var r₂ (by rw [hreads r₂]; simp)⟩
    | succ k ih =>
        intro G restG hk hG_mem hfG hnoneG
        obtain ⟨_, _, _, hvalG, hwfRestG, _, _⟩ := findGateSuffix_some_props hWF.1 hfG
        obtain ⟨prefG, hsplitG⟩ := eq_append_cons_of_findGateSuffix hfG
        -- Helper to step into an input `r` of `G` if `exclTreeOfRef ... r = none`
        have hstep_input : ∀ r : BaseRef n, 1 ≤ G.reads r →
            exclTreeOfRef C.isExclGate C.gates r = none →
            ∃ A ∈ C.gates,
              ∃ (r₁ r₂ : BaseRef n) (aA bA cA : ZMod 2),
                classifyGate A = .and2 r₁ r₂ aA bA cA ∧
                (exclTreeOfRef C.isExclGate C.gates r₁).isSome ∧
                (exclTreeOfRef C.isExclGate C.gates r₂).isSome := by
          intro r hr hnr
          cases r with
          | var _ => simp [exclTreeOfRef] at hnr
          | gate gid =>
              have hmem_rest : gid ∈ gateIds restG := by
                by_contra hni
                have h0 := GateNode.reads_gate_zero_of_valid hni hvalG
                omega
              obtain ⟨B, hB_rest, hB_id⟩ := mem_gateIds_iff.mp hmem_rest
              subst hB_id
              have hB_C : B ∈ C.gates := by
                rw [hsplitG]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hB_rest)
              obtain ⟨restB, hfB_C⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hB_C
              obtain ⟨restB', hfB_rest⟩ := B2Dag.findGateSuffix_of_mem_wf hwfRestG hB_rest
              obtain ⟨prefB', hsplit_rest⟩ := eq_append_cons_of_findGateSuffix hfB_rest
              have hB_in_suf : findGateSuffix B.id C.gates = some (B, restB') := by
                have hC_eq : C.gates = (prefG ++ [G] ++ prefB') ++ B :: restB' := by
                  rw [hsplitG, hsplit_rest]; simp [List.append_assoc]
                obtain ⟨prefB_C, hsplitB_C⟩ := eq_append_cons_of_findGateSuffix hfB_C
                -- Both `restB` and `restB'` are suffixes after the unique `B` in `C.gates`!
                have hlen_lt : restB'.length < restG.length := by
                  rw [hsplit_rest, List.length_append, List.length_cons]; omega
                -- Prove `restB = restB'` via `findGateSuffix` uniqueness
                have hf_eq : findGateSuffix B.id ((prefG ++ [G] ++ prefB') ++ B :: restB') =
                    some (B, restB') := by
                  have hnot_pref : B.id ∉ gateIds (prefG ++ [G] ++ prefB') := by
                    intro hm
                    obtain ⟨B₀, hB₀_pref, hB₀_id⟩ := mem_gateIds_iff.mp hm
                    have hwf_eq : GatesWF ((prefG ++ [G] ++ prefB') ++ B :: restB') :=
                      hC_eq ▸ hWF.1
                    have hdisj : B.id ∉ gateIds (B :: restB') → False := fun hn =>
                      hn (by rw [gateIds_cons]; exact Finset.mem_insert_self _ _)
                    -- Any gate in `pref` cannot share ID with `B` in `B :: restB'`
                    have haux : ∀ (p s : List (GateNode n)), GatesWF (p ++ s) →
                        ∀ x ∈ p, ∀ y ∈ s, x.id ≠ y.id := by
                      intro p s hwf_ps
                      induction p with
                      | nil => intro x hx; cases hx
                      | cons u p' ihp =>
                          obtain ⟨hu_not, _, hrest_ps⟩ := hwf_ps
                          intro x hx y hy hid
                          rcases List.mem_cons.mp hx with rfl | hxp
                          · exact hu_not (mem_gateIds_iff.mpr ⟨y, List.mem_append_right _ hy, hid.symm⟩)
                          · exact ihp hrest_ps x hxp y hy hid
                    exact haux _ _ hwf_eq B₀ hB₀_pref B (List.mem_cons_self ..) hB₀_id
                  have hf_app : ∀ (p s : List (GateNode n)), B.id ∉ gateIds p →
                      findGateSuffix B.id (p ++ s) = findGateSuffix B.id s := by
                    intro p s hnp
                    induction p with
                    | nil => rfl
                    | cons u p' ihp =>
                        rw [gateIds_cons, Finset.mem_insert, not_or] at hnp
                        dsimp [findGateSuffix]
                        rw [ite_neg_eq (Ne.symm hnp.1)]
                        exact ihp hnp.2
                  rw [hf_app _ _ hnot_pref]
                  simp [findGateSuffix]
                rwa [← hC_eq] at hf_eq
              have hlen_le : restB'.length ≤ k := by
                rw [hsplit_rest, List.length_append, List.length_cons] at hk
                omega
              exact ih B restB' hlen_le hB_C hB_in_suf hnr
        rcases C.gate_xor2_or_and2_of_norm hnorm hG_mem with
          ⟨r₁, r₂, cg, hcl⟩ | ⟨r₁, r₂, ag, bg, cg, hcl⟩
        · obtain ⟨_, _, hreads⟩ := classifyGate_xor2_spec hcl
          cases ht1 : exclTreeOfRef C.isExclGate C.gates r₁ with
          | none => exact hstep_input r₁ (by rw [hreads r₁]; simp) ht1
          | some p1 =>
              cases ht2 : exclTreeOfRef C.isExclGate C.gates r₂ with
              | none => exact hstep_input r₂ (by rw [hreads r₂]; simp) ht2
              | some p2 =>
                  have hs1 : (exclTreeOfRef C.isExclGate C.gates r₁).isSome := by simp [ht1]
                  have hs2 : (exclTreeOfRef C.isExclGate C.gates r₂).isSome := by simp [ht2]
                  by_cases hexG : C.isExclGate G.id = true
                  · rcases p1 with ⟨ids₁, lvs₁, c₁⟩
                    rcases p2 with ⟨ids₂, lvs₂, c₂⟩
                    have ht_tail : exclTreeOfRef C.isExclGate (G :: restG) (.gate G.id) = none := by
                      rw [← exclTreeOfRef_append_cons_self C.isExclGate (hsplitG ▸ hWF.1), ← hsplitG]
                      exact hnoneG
                    have hr1_rest : (Wire.lit r₁ 0).Valid (gateIds restG) := by
                      cases r₁ with
                      | var _ => trivial
                      | gate id1 =>
                          have h1 : 1 ≤ G.reads (.gate id1) := by rw [hreads]; simp
                          by_contra hni; have h0 := GateNode.reads_gate_zero_of_valid hni hvalG; omega
                    have hr2_rest : (Wire.lit r₂ 0).Valid (gateIds restG) := by
                      cases r₂ with
                      | var _ => trivial
                      | gate id2 =>
                          have h1 : 1 ≤ G.reads (.gate id2) := by rw [hreads]; simp
                          by_contra hni; have h0 := GateNode.reads_gate_zero_of_valid hni hvalG; omega
                    have ht1_rest : exclTreeOfRef C.isExclGate restG r₁ = some (ids₁, lvs₁, c₁) := by
                      rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfG hr1_rest]; exact ht1
                    have ht2_rest : exclTreeOfRef C.isExclGate restG r₂ = some (ids₂, lvs₂, c₂) := by
                      rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfG hr2_rest]; exact ht2
                    have hdisj := C.disjoint_exclTreeOfRef hWF hfG (fun d => hreads (.gate d)) ht1_rest ht2_rest
                    simp only [exclTreeOfRef, ite_true, hexG, hcl, ht1_rest, ht2_rest, hdisj] at ht_tail
                    cases ht_tail
                  · have hout_le : C.out.reads (.gate G.id) ≤ 1 := by
                      rw [hout_eq]; dsimp [Wire.reads]; split_ifs <;> omega
                    by_cases hout1 : C.out.reads (.gate G.id) = 1
                    · exact False.elim (hnot0 ⟨G, hG_mem, hout1, r₁, r₂, cg, hcl, hs1, hs2⟩)
                    · have hout0 : C.out.reads (.gate G.id) = 0 := by omega
                      exact False.elim (hnot3 ⟨G, hG_mem, hout0, hexG, r₁, r₂, cg, hcl, hs1, hs2⟩)
        · obtain ⟨_, _, hreads⟩ := classifyGate_and2_spec hcl
          cases ht1 : exclTreeOfRef C.isExclGate C.gates r₁ with
          | none => exact hstep_input r₁ (by rw [hreads r₁]; simp) ht1
          | some _ =>
              cases ht2 : exclTreeOfRef C.isExclGate C.gates r₂ with
              | none => exact hstep_input r₂ (by rw [hreads r₂]; simp) ht2
              | some _ =>
                  exact ⟨G, hG_mem, r₁, r₂, ag, bg, cg, hcl, by simp [ht1], by simp [ht2]⟩
  exact hdescend restOut.length G_out restOut (le_refl _) hGout_mem hfOut hout_none

/-- Whenever `Case 0`, `Case 1`, and `Case 3` do not hold, fixing ANY variable `xi ← b`
produces zero unsafe constant gates among `C.readersOf (.var xi)`: no reader of `xi` can
decrement a 1-variable upon constant-input folding except an exclusive `1-xor` gate (which
keeps the 1-variable at degree `1`). -/
lemma unsafeConstGates_readersOf_var_empty {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    (hnot0 : ¬ IsCase0 C) (hnot1 : ¬ IsCase1 C) (hnot3 : ¬ IsCase3 C)
    (xi : Fin n) (b : ZMod 2) :
    unsafeConstGates (C.readersOf (.var xi)) (C.substAffine ⟨xi, ∅, b⟩) = ∅ := by
  let C₁ := C.substAffine ⟨xi, ∅, b⟩
  obtain ⟨_, _, _, _, hxi0₁, hv_other₁, hexcl₁, hinv₁, hconst₁, _⟩ :=
    substBit_props hWF hnorm xi b
  refine Finset.eq_empty_iff_forall_notMem.mpr fun gid hgid => ?_
  simp only [unsafeConstGates, Finset.mem_filter] at hgid
  obtain ⟨hgidK, hnot_ex₁, g₁, hg₁_mem, rfl, y, hy1₁, hwy⟩ := hgid
  obtain ⟨g, hg_mem, rfl⟩ := hinv₁ g₁ hg₁_mem
  have hy_ne_xi : y ≠ xi := by
    intro hc; subst hc
    have h0 : C₁.varDeg y = 0 := hxi0₁
    omega
  have hy1_C : C.varDeg y = 1 := by
    rw [← hv_other₁ y hy_ne_xi]; exact hy1₁
  have hry : 1 ≤ (g.substVar xi (.const b)).reads (.var y) :=
    (collapseConstWire_spec (hconst₁ _ hg₁_mem hgidK)).2.2 (.var y) hwy
  have hy_ne_ref : (BaseRef.var y : BaseRef n) ≠ .var xi := by
    intro hc; injection hc with hc'; exact hy_ne_xi hc'
  rw [GateNode.reads_substVar g xi (.const b) hy_ne_ref] at hry
  have hr0 : (Wire.const b : Wire n).reads (.var y) = 0 := rfl
  rw [hr0, Nat.mul_zero, add_zero] at hry
  have hgid_id : (g.substVar xi (.const b)).id = g.id := rfl
  rw [hgid_id] at hgidK hnot_ex₁
  rw [(hexcl₁ g.id).2.2] at hnot_ex₁
  -- `g ∈ C.gates` reads both `.var xi` (`g.id ∈ C.readersOf (.var xi)`) and `.var y` (`y ≠ xi`)!
  have hrxi : 1 ≤ g.reads (.var xi) := by
    simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hgidK
    obtain ⟨g', ⟨hg'_mem, hg'_r⟩, hg'_id⟩ := hgidK
    have heq := gate_eq_of_mem_wf hWF.1 hg_mem hg'_mem hg'_id.symm
    subst heq; exact hg'_r
  rcases C.gate_xor2_or_and2_of_norm hnorm hg_mem with
    ⟨r₁, r₂, cg, hcl⟩ | ⟨r₁, r₂, ag, bg, cg, hcl⟩
  · obtain ⟨_, _, hreads⟩ := classifyGate_xor2_spec hcl
    have hxi_eq : r₁ = .var xi ∨ r₂ = .var xi := by
      by_cases h1 : r₁ = .var xi
      · exact Or.inl h1
      · by_cases h2 : r₂ = .var xi
        · exact Or.inr h2
        · have h := hreads (.var xi); simp [h1, h2] at h; omega
    have hy_eq : r₁ = .var y ∨ r₂ = .var y := by
      by_cases h1 : r₁ = .var y
      · exact Or.inl h1
      · by_cases h2 : r₂ = .var y
        · exact Or.inr h2
        · have h := hreads (.var y); simp [h1, h2] at h; omega
    have hpair : (r₁ = .var xi ∧ r₂ = .var y) ∨ (r₁ = .var y ∧ r₂ = .var xi) := by
      rcases hxi_eq with h1 | h2 <;> rcases hy_eq with h3 | h4
      · exact False.elim (hy_ne_ref (h3.symm.trans h1))
      · exact Or.inl ⟨h1, h4⟩
      · exact Or.inr ⟨h3, h2⟩
      · exact False.elim (hy_ne_ref (h4.symm.trans h2))
    have hs1 : (exclTreeOfRef C.isExclGate C.gates r₁).isSome := by
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [exclTreeOfRef]
    have hs2 : (exclTreeOfRef C.isExclGate C.gates r₂).isSome := by
      rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [exclTreeOfRef]
    have hout_le : C.out.reads (.gate g.id) ≤ 1 := by
      cases C.out with
      | const _ => simp [Wire.reads]
      | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
    by_cases hout1 : C.out.reads (.gate g.id) = 1
    · exact hnot0 ⟨g, hg_mem, hout1, r₁, r₂, cg, hcl, hs1, hs2⟩
    · have hout0 : C.out.reads (.gate g.id) = 0 := by omega
      exact hnot3 ⟨g, hg_mem, hout0, hnot_ex₁, r₁, r₂, cg, hcl, hs1, hs2⟩
  · have hand := isAnd2Gate_of_classify hcl
    have hxi_eq : r₁ = .var xi ∨ r₂ = .var xi := by
      by_cases h1 : r₁ = .var xi
      · exact Or.inl h1
      · by_cases h2 : r₂ = .var xi
        · exact Or.inr h2
        · have h := hand.reads_eq (.var xi); simp [h1, h2] at h; omega
    have hy_eq : r₁ = .var y ∨ r₂ = .var y := by
      by_cases h1 : r₁ = .var y
      · exact Or.inl h1
      · by_cases h2 : r₂ = .var y
        · exact Or.inr h2
        · have h := hand.reads_eq (.var y); simp [h1, h2] at h; omega
    rcases hxi_eq with h1 | h2 <;> rcases hy_eq with h3 | h4
    · exact hy_ne_ref (h3.symm.trans h1)
    · subst h1; subst h4
      exact hnot1 ⟨g, hg_mem, .var xi, y, ag, bg, cg, hand, hy1_C, by simp [exclTreeOfRef]⟩
    · subst h3; subst h2
      exact hnot1 ⟨g, hg_mem, .var xi, y, bg, ag, cg, hand.symm, hy1_C, by simp [exclTreeOfRef]⟩
    · exact hy_ne_ref (h4.symm.trans h2)


/-! ### Case 3: Non-Top Multi-Consumer `XOR`-Gate Fed by Two `T_{1-⊕}` Trees (`Subcases 3.1 & 3.2`) -/

private lemma sum_filter_disjoint_ids {n : ℕ} (gs : List (GateNode n))
    {s₁ s₂ : Finset ℕ} (hdisj : Disjoint s₁ s₂) (f : GateNode n → ℕ) :
    ((gs.filter fun g => decide (g.id ∈ s₁ ∪ s₂)).map f).sum =
      ((gs.filter fun g => decide (g.id ∈ s₁)).map f).sum +
        ((gs.filter fun g => decide (g.id ∈ s₂)).map f).sum := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      by_cases h1 : g.id ∈ s₁
      · have h2 : g.id ∉ s₂ := Finset.disjoint_left.mp hdisj h1
        have hu : g.id ∈ s₁ ∪ s₂ := Finset.mem_union_left _ h1
        simp only [List.filter_cons, decide_eq_true hu, decide_eq_true h1,
          decide_eq_false h2, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
        omega
      · by_cases h2 : g.id ∈ s₂
        · have hu : g.id ∈ s₁ ∪ s₂ := Finset.mem_union_right _ h2
          simp only [List.filter_cons, decide_eq_true hu, decide_eq_false h1,
            decide_eq_true h2, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
          omega
        · have hu : g.id ∉ s₁ ∪ s₂ := by rw [Finset.mem_union, not_or]; exact ⟨h1, h2⟩
          simp only [List.filter_cons, decide_eq_false hu, decide_eq_false h1,
            decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
          exact ih

private lemma sum_filter_singleton_id {n : ℕ} {gs : List (GateNode n)} (hwf : GatesWF gs)
    {A : GateNode n} (hA : A ∈ gs) (f : GateNode n → ℕ) :
    ((gs.filter fun g => decide (g.id ∈ ({A.id} : Finset ℕ))).map f).sum = f A := by
  induction gs with
  | nil => cases hA
  | cons g rest ih =>
      obtain ⟨hnot, _, hrest⟩ := hwf
      rcases List.mem_cons.mp hA with rfl | hm
      · have hrest_nil : (rest.filter fun h => decide (h.id ∈ ({A.id} : Finset ℕ))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro h hh
          simp only [decide_eq_true_eq, Finset.mem_singleton]
          intro hid
          exact hnot (mem_gateIds_iff.mpr ⟨h, hh, hid⟩)
        have hself : decide (A.id ∈ ({A.id} : Finset ℕ)) = true := by simp
        rw [List.filter_cons, ite_pos_eq hself, hrest_nil]
        simp
      · have hne : g.id ∉ ({A.id} : Finset ℕ) := by
          rw [Finset.mem_singleton]
          intro hid
          exact hnot (mem_gateIds_iff.mpr ⟨A, hm, hid.symm⟩)
        simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        exact ih hrest hm

private lemma foldGateList_const_varReads_prune {n : ℕ} (tid : ℕ) (c : ZMod 2)
    (deadIds : Finset ℕ) (v : Fin n) {gs : List (GateNode n)} (hnot : tid ∉ gateIds gs) :
    ((pruneGates deadIds (foldGateList tid (.const c) gs)).map (GateNode.reads (.var v))).sum =
      ((pruneGates deadIds gs).map (GateNode.reads (.var v))).sum := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      rw [gateIds_cons, Finset.mem_insert, not_or] at hnot
      have hne : g.id ≠ tid := Ne.symm hnot.1
      dsimp [foldGateList, pruneGates] at ih ⊢
      rw [ite_neg_eq hne]
      have hid : (g.substGate tid (.const c)).id = g.id := rfl
      have hr : (g.substGate tid (.const c)).reads (.var v) = g.reads (.var v) := by
        rw [GateNode.reads_substGate g tid (.const c) (by intro hc; cases hc)]; rfl
      rw [List.filter_cons, List.filter_cons, hid]
      by_cases hd : decide (g.id ∉ deadIds) = true
      · rw [ite_pos_eq hd, ite_pos_eq hd, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
          hr, ih hnot.2]
      · rw [ite_neg_eq hd, ite_neg_eq hd]
        exact ih hnot.2

private lemma sum_varReads_foldConst_prune {n : ℕ} (tid : ℕ) (c : ZMod 2)
    (deadIds : Finset ℕ) (v : Fin n) :
    ∀ {gs : List (GateNode n)}, GatesWF gs →
      ((pruneGates deadIds (foldGateList tid (.const c) gs)).map (GateNode.reads (.var v))).sum =
        ((pruneGates (insert tid deadIds) gs).map (GateNode.reads (.var v))).sum
  | [], _ => rfl
  | g :: rest, hwf => by
      obtain ⟨hnot_rest, _, hrest⟩ := hwf
      have ih := sum_varReads_foldConst_prune tid c deadIds v hrest
      dsimp [foldGateList, pruneGates] at ih ⊢
      by_cases htid : g.id = tid
      · subst htid
        rw [ite_pos_eq rfl, List.filter_cons,
          ite_neg_eq (by simp), ← ih]
        exact (foldGateList_const_varReads_prune g.id c deadIds v hnot_rest).symm
      · rw [ite_neg_eq htid]
        have hid : (g.substGate tid (.const c)).id = g.id := rfl
        have hr : (g.substGate tid (.const c)).reads (.var v) = g.reads (.var v) := by
          rw [GateNode.reads_substGate g tid (.const c) (by intro hc; cases hc)]; rfl
        rw [List.filter_cons, List.filter_cons, hid]
        by_cases hd : g.id ∈ deadIds
        · have hmem : g.id ∈ insert tid deadIds := Finset.mem_insert_of_mem hd
          rw [ite_neg_eq (by simp [hd]), ite_neg_eq (by simp [hmem])]
          exact ih
        · have hnot : g.id ∉ insert tid deadIds := by
            rw [Finset.mem_insert, not_or]; exact ⟨htid, hd⟩
          rw [ite_pos_eq (decide_eq_true hd), ite_pos_eq (decide_eq_true hnot),
            List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hr, ih]

theorem case3_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot2 : ¬ IsCase2 S.1) (hc3 : IsCase3 S.1) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change ¬ IsCase2 C at hnot2
  change IsCase3 C at hc3
  have hdeg_le2 : ∀ v : Fin n, C.varDeg v ≤ 2 := by
    intro v
    by_contra hgt
    exact hnot2 ⟨v, by omega⟩
  obtain ⟨hout_var0, _, _, _, _⟩ := C.out_lit_gate_of_norm hWF hnorm hnt
  obtain ⟨A, hA_mem, hout_A0, hnot_exA, r₁, r₂, cA, hclA, hsome1, hsome2⟩ := hc3
  have hdA_ge2 : 2 ≤ C.outdeg (.gate A.id) := by
    have hal := C.gate_alive_of_norm hnorm hA_mem
    have hne1 : C.outdeg (.gate A.id) ≠ 1 := by
      intro h1
      exact hnot_exA (decide_eq_true ⟨hout_A0, h1⟩)
    omega
  obtain ⟨restA, hfA⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hA_mem
  obtain ⟨_, _, hA_in_C, hvalA, hwfRestA, hA_not_rest, hsub_restA⟩ :=
    findGateSuffix_some_props hWF.1 hfA
  obtain ⟨_, hevA, hreadsA⟩ := classifyGate_xor2_spec hclA
  have hr1_val_rest : (Wire.lit r₁ 0).Valid (gateIds restA) := by
    cases r₁ with
    | var _ => trivial
    | gate id1 =>
        have h1 : 1 ≤ A.reads (.gate id1) := by rw [hreadsA]; simp
        by_contra hni; have h0 := GateNode.reads_gate_zero_of_valid hni hvalA; omega
  have hr2_val_rest : (Wire.lit r₂ 0).Valid (gateIds restA) := by
    cases r₂ with
    | var _ => trivial
    | gate id2 =>
        have h1 : 1 ≤ A.reads (.gate id2) := by rw [hreadsA]; simp
        by_contra hni; have h0 := GateNode.reads_gate_zero_of_valid hni hvalA; omega
  have hr1_val : (Wire.lit r₁ 0).Valid (gateIds C.gates) :=
    Wire.valid_mono (Finset.Subset.trans hsub_restA (Finset.erase_subset _ _)) hr1_val_rest
  have hr2_val : (Wire.lit r₂ 0).Valid (gateIds C.gates) :=
    Wire.valid_mono (Finset.Subset.trans hsub_restA (Finset.erase_subset _ _)) hr2_val_rest
  obtain ⟨⟨ids₁, lvs₁, c₁⟩, ht1⟩ := Option.isSome_iff_exists.mp hsome1
  obtain ⟨⟨ids₂, lvs₂, c₂⟩, ht2⟩ := Option.isSome_iff_exists.mp hsome2
  have ht1_rest : exclTreeOfRef C.isExclGate restA r₁ = some (ids₁, lvs₁, c₁) := by
    rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfA hr1_val_rest]; exact ht1
  have ht2_rest : exclTreeOfRef C.isExclGate restA r₂ = some (ids₂, lvs₂, c₂) := by
    rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfA hr2_val_rest]; exact ht2
  obtain ⟨hdisj_12, hnd_L⟩ := C.xor_exclTrees_nodup_of_norm hWF hnorm hfA hclA ht1_rest ht2_rest
  obtain ⟨_, hne1, hcard1⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hr1_val ht1
  obtain ⟨_, hne2, hcard2⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hr2_val ht2
  obtain ⟨hids1_sub_rest, _, _, _, _, _⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestA hr1_val_rest ht1_rest
  obtain ⟨hids2_sub_rest, _, _, _, _, _⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestA hr2_val_rest ht2_rest
  obtain ⟨hids1_sub_C, hex1, _, hev1, hv1, hg1⟩ :=
    exclTreeOfRef_props C.isExclGate hWF.1 hr1_val ht1
  obtain ⟨hids2_sub_C, hex2, _, hev2, hv2, hg2⟩ :=
    exclTreeOfRef_props C.isExclGate hWF.1 hr2_val ht2
  let deadIds : Finset ℕ := ids₁ ∪ ids₂
  let ids : Finset ℕ := insert A.id deadIds
  let L : List (Fin n) := lvs₁ ++ lvs₂
  let c_T : ZMod 2 := c₁ + c₂ + cA
  have hdead_sub_rest : deadIds ⊆ gateIds restA := Finset.union_subset hids1_sub_rest hids2_sub_rest
  have hdead_sub_C : deadIds ⊆ gateIds C.gates := Finset.union_subset hids1_sub_C hids2_sub_C
  have hA_not_dead : A.id ∉ deadIds := fun hm => hA_not_rest (hdead_sub_rest hm)
  have hids_sub_C : ids ⊆ gateIds C.gates := Finset.insert_subset hA_in_C hdead_sub_C
  have hids_card : ids.card = ids₁.card + ids₂.card + 1 := by
    dsimp [ids, deadIds]
    rw [Finset.card_insert_of_notMem hA_not_dead, Finset.card_union_of_disjoint hdisj_12,
      Nat.add_comm]
  -- Variable reads summed over `ids = insert A.id (ids₁ ∪ ids₂)` equals `if v ∈ L.toFinset then 1 else 0`!
  have hfilt_ids_var : ∀ v : Fin n,
      ((C.gates.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum =
        if v ∈ L.toFinset then 1 else 0 := by
    intro v
    have hdisj_A : Disjoint ({A.id} : Finset ℕ) deadIds :=
      Finset.disjoint_singleton_left.mpr hA_not_dead
    have hids_eq : ids = ({A.id} : Finset ℕ) ∪ deadIds := by
      ext x; simp [ids]
    rw [hids_eq, sum_filter_disjoint_ids C.gates hdisj_A,
      sum_filter_singleton_id hWF.1 hA_mem,
      sum_filter_disjoint_ids C.gates hdisj_12]
    have hA_v : A.reads (.var v) =
        (Wire.lit r₁ 0).reads (.var v) + (Wire.lit r₂ 0).reads (.var v) := by
      rw [hreadsA (.var v)]
      simp [Wire.reads]
    have h1 := hv1 v
    have h2 := hv2 v
    have hcnt : lvs₁.count v + lvs₂.count v = if v ∈ L.toFinset then 1 else 0 := by
      rw [← List.count_append]
      change L.count v = _
      by_cases hm : v ∈ L.toFinset
      · rw [ite_pos_eq hm]
        exact List.count_eq_one_of_mem hnd_L (List.mem_toFinset.mp hm)
      · rw [ite_neg_eq hm]
        exact List.count_eq_zero.mpr fun h => hm (List.mem_toFinset.mpr h)
    omega
  have hL_pos : ∀ v ∈ L.toFinset, 1 ≤ C.varDeg v := by
    intro v hv
    have hp := sum_reads_pruneGates ids (.var v) C.gates
    change ((pruneGates ids C.gates).map (GateNode.reads (.var v))).sum +
      ((C.gates.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum =
        C.varDeg v at hp
    rw [hfilt_ids_var v, ite_pos_eq hv] at hp
    omega
  have hL_used : L.toFinset ⊆ C.usedVars := fun v hv => C.mem_usedVars_of_pos_varDeg (hL_pos v hv)
  -- Closedness of `deadIds = ids₁ ∪ ids₂` outside `ids` in `C`
  have hdead_out0 : ∀ gid ∈ ids, C.out.reads (.gate gid) = 0 := by
    intro gid hgid
    rcases Finset.mem_insert.mp hgid with rfl | hdead
    · exact hout_A0
    · rcases Finset.mem_union.mp hdead with h1 | h2
      · have hex := hex1 gid h1; simp only [B2Dag.isExclGate, decide_eq_true_eq] at hex; exact hex.1
      · have hex := hex2 gid h2; simp only [B2Dag.isExclGate, decide_eq_true_eq] at hex; exact hex.1
  have hdead_closed_C : ∀ g ∈ C.gates, g.id ∉ ids →
      ∀ gid ∈ deadIds, g.reads (.gate gid) = 0 := by
    intro g hg_mem hg_not_ids gid hgid_dead
    have hout1 : C.outdeg (.gate gid) = 1 ∧
        1 ≤ ((C.gates.filter fun h => decide (h.id ∈ ids)).map
          (GateNode.reads (.gate gid))).sum := by
      have hdisj_A : Disjoint ({A.id} : Finset ℕ) deadIds :=
        Finset.disjoint_singleton_left.mpr hA_not_dead
      have hids_eq : ids = ({A.id} : Finset ℕ) ∪ deadIds := by ext x; simp [ids]
      have hsum_split :
          ((C.gates.filter fun h => decide (h.id ∈ ids)).map (GateNode.reads (.gate gid))).sum =
            A.reads (.gate gid) +
              ((C.gates.filter fun h => decide (h.id ∈ ids₁)).map (GateNode.reads (.gate gid))).sum +
              ((C.gates.filter fun h => decide (h.id ∈ ids₂)).map (GateNode.reads (.gate gid))).sum := by
        rw [hids_eq, sum_filter_disjoint_ids C.gates hdisj_A,
          sum_filter_singleton_id hWF.1 hA_mem,
          sum_filter_disjoint_ids C.gates hdisj_12]
        omega
      rcases Finset.mem_union.mp hgid_dead with h1 | h2
      · have hex := hex1 gid h1; simp only [B2Dag.isExclGate, decide_eq_true_eq] at hex
        have hin := hg1 gid h1
        have hw_le : (Wire.lit r₁ 0).reads (.gate gid) ≤ A.reads (.gate gid) := by
          rw [hreadsA (.gate gid)]; simp [Wire.reads]
        exact ⟨hex.2, by omega⟩
      · have hex := hex2 gid h2; simp only [B2Dag.isExclGate, decide_eq_true_eq] at hex
        have hin := hg2 gid h2
        have hw_le : (Wire.lit r₂ 0).reads (.gate gid) ≤ A.reads (.gate gid) := by
          rw [hreadsA (.gate gid)]; simp [Wire.reads]
        exact ⟨hex.2, by omega⟩
    have hp := sum_reads_pruneGates ids (.gate gid) C.gates
    change ((pruneGates ids C.gates).map (GateNode.reads (.gate gid))).sum +
      ((C.gates.filter fun h => decide (h.id ∈ ids)).map (GateNode.reads (.gate gid))).sum =
        C.outdeg (.gate gid) at hp
    have hpr0 : ((pruneGates ids C.gates).map (GateNode.reads (.gate gid))).sum = 0 := by omega
    have hg_pr : g ∈ pruneGates ids C.gates :=
      List.mem_filter.mpr ⟨hg_mem, decide_eq_true hg_not_ids⟩
    have hle : g.reads (.gate gid) ≤
        ((pruneGates ids C.gates).map (GateNode.reads (.gate gid))).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hg_pr)
    omega
  -- Evaluation of `A` on `eq.Sat x` for ANY `i ∈ L.toFinset`
  have hA_eval_at : ∀ (i : Fin n) (hi : i ∈ L.toFinset) (b : ZMod 2) {x : Fin n → ZMod 2},
      (AffineEq.mk i (L.toFinset.erase i) b).Sat x →
      B2Dag.evalBase x C.gates (.gate A.id) = b + c_T := by
    intro i hi b x hsat
    rw [B2Dag.evalBase_eq_of_mem x hWF.1 hA_mem, hevA (B2Dag.evalBase x C.gates), hev1 x, hev2 x]
    have hsum_L : (lvs₁.map x).sum + (lvs₂.map x).sum = L.toFinset.sum (fun v => x v) := by
      rw [← List.sum_append, ← List.map_append]
      exact zmod2_list_sum_eq_finset_sum hnd_L x
    have hrearr :
        ((lvs₁.map x).sum + c₁) + ((lvs₂.map x).sum + c₂) + cA =
          ((lvs₁.map x).sum + (lvs₂.map x).sum) + c_T := by
      dsimp [c_T]; ring
    rw [hrearr, hsum_L, ← Finset.add_sum_erase L.toFinset (fun v => x v) hi]
    have hs : x i = (L.toFinset.erase i).sum (fun v => x v) + b := hsat
    rw [hs]
    have hcan : ∀ u v d : ZMod 2, (u + v) + u + d = v + d := by
      intro u v d
      rcases zmod2_cases u with rfl | rfl <;>
        rcases zmod2_cases v with rfl | rfl <;>
        rcases zmod2_cases d with rfl | rfl <;> decide
    exact hcan _ b c_T
  -- Split between Subcase 3.2 (`∃ i ∈ L.toFinset, C.varDeg i = 2`) and Subcase 3.1 (all `= 1`)!
  by_cases hex2_var : ∃ i ∈ L.toFinset, C.varDeg i = 2
  · -- **Subcase 3.2**: some `i ∈ L.toFinset` has `C.varDeg i = 2`!
    obtain ⟨i, hi_L, hi_deg2⟩ := hex2_var
    let J : Finset (Fin n) := L.toFinset.erase i
    have hJ_sub : J ⊆ C.usedVars \ {i} := by
      intro v hv
      obtain ⟨hne_vi, hvL⟩ := Finset.mem_erase.mp hv
      exact Finset.mem_sdiff.mpr ⟨hL_used hvL, Finset.notMem_singleton.mpr hne_vi⟩
    have hL_card : L.toFinset.card = ids.card + 1 := by
      rw [List.toFinset_card_of_nodup hnd_L, List.length_append]
      have hl1 : lvs₁.length = ids₁.card + 1 := by
        have hnd1 := (List.nodup_append.mp hnd_L).1
        rw [← List.toFinset_card_of_nodup hnd1]; exact hcard1
      have hl2 : lvs₂.length = ids₂.card + 1 := by
        have hnd2 := (List.nodup_append.mp hnd_L).2.1
        rw [← List.toFinset_card_of_nodup hnd2]; exact hcard2
      omega
    have hJ_card : J.card = ids.card := by
      have h1 : J.card + 1 = L.toFinset.card := Finset.card_erase_add_one hi_L
      omega
    have hJ_pos : 1 ≤ J.card := by
      have h1 : 1 ≤ ids.card := Finset.card_pos.mpr ⟨A.id, Finset.mem_insert_self _ _⟩
      omega
    let eq_fn : ZMod 2 → AffineEq n := fun b => ⟨i, J, b⟩
    let C_T : ZMod 2 → B2Dag n := fun b =>
      ((C.substAffine (eq_fn b)).foldGate A.id (.const (b + c_T))).pruneDeadSet deadIds
    let K : Finset ℕ := C.readersOf (.gate A.id)
    let D_mid : ZMod 2 → B2Dag n := fun b => foldConstSet K (C_T b)
    have hD_props : ∀ b : ZMod 2,
        let D := D_mid b
        D.WF ∧
        D.usedVars ⊆ C.usedVars \ {i} ∧
        (∀ x : Fin n → ZMod 2, (eq_fn b).Sat x → D.eval x = C.eval x) ∧
        (D.isNontrivial = true →
          (43 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D.gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)))) := by
      intro b
      let eq := eq_fn b
      let C₀ := C.substAffine eq
      let C₁ := C₀.foldGate A.id (.const (b + c_T))
      have hWF₀ : C₀.WF := C.substAffine_wf hWF eq
      let vs := J.toList
      let sub := buildXorChain C.freshGateId vs
      let wRep := sub.2.addConst b
      obtain ⟨_, hval_ch⟩ := buildXorChain_wf C.freshGateId vs
      have hwRep_val : wRep.Valid (gateIds sub.1) := Wire.valid_addConst b hval_ch
      have hdisj_ch : Disjoint (gateIds C.gates) (gateIds sub.1) := by
        rw [Finset.disjoint_left]
        intro gid hgid1 hgid2
        have h1 := C.lt_freshGateId hgid1
        have h2 := (buildXorChain_gateIds_bounds C.freshGateId vs hgid2).1
        omega
      have hids_C₀ : gateIds C₀.gates = gateIds C.gates ∪ gateIds sub.1 := by
        change gateIds ((C.gates.map fun g => g.substVar i wRep) ++ sub.1) = _
        rw [gateIds_append, gateIds_map_substVar]
      have hsub_ids_C₀ : ids ⊆ gateIds C₀.gates := by
        rw [hids_C₀]; exact Finset.Subset.trans hids_sub_C Finset.subset_union_left
      have hA_C₀ : A.id ∈ gateIds C₀.gates := hsub_ids_C₀ (Finset.mem_insert_self _ _)
      obtain ⟨hWF₁, hlen₁, heval₁_at⟩ :=
        C₀.foldGate_const_wf_and_eval_at hWF₀ hA_C₀ (b + c_T)
      have hwRep_ids0 : ∀ gid ∈ ids, wRep.reads (.gate gid) = 0 := by
        intro gid hgid
        have hnot : gid ∉ gateIds sub.1 :=
          Finset.disjoint_left.mp hdisj_ch (hids_sub_C hgid)
        exact Wire.reads_gate_zero_of_valid hnot hwRep_val
      have hclosed₁ : ∀ g₁ ∈ C₁.gates, g₁.id ∉ deadIds →
          ∀ gid ∈ deadIds, g₁.reads (.gate gid) = 0 := by
        intro g₁ hg₁ hg₁_not gid hgid_dead
        have hgid_ids : gid ∈ ids := Finset.mem_insert_of_mem hgid_dead
        obtain ⟨g₀, hg₀_mem, hg₀_ne_A, rfl⟩ := mem_foldGateList_inv hWF₀.1 hg₁
        have hg₀_not_ids : g₀.id ∉ ids := by
          rw [Finset.mem_insert, not_or]; exact ⟨hg₀_ne_A, hg₁_not⟩
        have hgid_ne_A : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
          intro hc; injection hc with hc'; subst hc'; exact hA_not_dead hgid_dead
        rw [GateNode.reads_substGate g₀ A.id (.const (b + c_T)) hgid_ne_A]
        have hr0 : (Wire.const (b + c_T) : Wire n).reads (.gate gid) = 0 := rfl
        rw [hr0, Nat.mul_zero, add_zero]
        change g₀ ∈ (C.gates.map fun g => g.substVar i wRep) ++ sub.1 at hg₀_mem
        rcases List.mem_append.mp hg₀_mem with hmap | hch
        · obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hmap
          rw [GateNode.reads_substVar g i wRep (by intro hc; cases hc),
            hdead_closed_C g hg_mem hg₀_not_ids gid hgid_dead,
            hwRep_ids0 gid hgid_ids, Nat.mul_zero]
        · have hlt : gid < C.freshGateId := C.lt_freshGateId (hids_sub_C hgid_ids)
          have h0 : (sub.1.map (GateNode.reads (.gate gid))).sum = 0 :=
            (buildXorChain_reads_lt_gate hlt vs).1
          have hle : g₀.reads (.gate gid) ≤ (sub.1.map (GateNode.reads (.gate gid))).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hch)
          omega
      have hout₁ : ∀ gid ∈ deadIds, C₁.out.reads (.gate gid) = 0 := by
        intro gid hgid_dead
        have hgid_ids : gid ∈ ids := Finset.mem_insert_of_mem hgid_dead
        have hgid_ne_A : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
          intro hc; injection hc with hc'; subst hc'; exact hA_not_dead hgid_dead
        change ((C.out.substVar i wRep).substGate A.id (.const (b + c_T))).reads (.gate gid) = 0
        rw [Wire.reads_substGate A.id (.const (b + c_T)) _ hgid_ne_A]
        have hr0 : (Wire.const (b + c_T) : Wire n).reads (.gate gid) = 0 := rfl
        rw [hr0, Nat.mul_zero, add_zero,
          Wire.reads_substVar C.out i wRep (by intro hc; cases hc),
          hdead_out0 gid hgid_ids, hwRep_ids0 gid hgid_ids, Nat.mul_zero]
      have hWF_CT : (C_T b).WF := C₁.pruneDeadSet_wf hWF₁ hclosed₁ hout₁
      have hdead_sub_C₁ : deadIds ⊆ gateIds C₁.gates := by
        change deadIds ⊆ gateIds (foldGateList A.id (.const (b + c_T)) C₀.gates)
        rw [gateIds_foldGateList A.id (.const (b + c_T)) hWF₀.1]
        intro gid hgid
        refine Finset.mem_erase.mpr ⟨?_, hsub_ids_C₀ (Finset.mem_insert_of_mem hgid)⟩
        intro hc; subst hc; exact hA_not_dead hgid
      have hlen_CT : (C_T b).gates.length + 1 = C.gates.length := by
        have hpr := C₁.pruneDeadSet_length hWF₁ hdead_sub_C₁
        have hlen₀ : C₀.gates.length = C.gates.length + (J.card - 1) :=
          C.substAffine_gates_length eq
        have hdead_card : deadIds.card + 1 = ids.card := by
          dsimp [ids]; rw [Finset.card_insert_of_notMem hA_not_dead, Nat.add_comm]
        change C₁.gates.length + 1 = C₀.gates.length at hlen₁
        change (C_T b).gates.length + deadIds.card = C₁.gates.length at hpr
        omega
      -- Degree of `i` in `C_T b` is `0`, and `varDeg v = C.varDeg v` for all `v ≠ i`!
      have hdeg_CT_eq : ∀ v : Fin n,
          (C_T b).varDeg v +
            ((C₀.gates.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum =
            C₀.varDeg v := by
        intro v
        have h1 := sum_varReads_foldConst_prune A.id (b + c_T) deadIds v hWF₀.1
        have h2 := sum_reads_pruneGates ids (.var v) C₀.gates
        change (C_T b).varDeg v = ((pruneGates ids C₀.gates).map (GateNode.reads (.var v))).sum at h1
        rw [← h1] at h2
        exact h2
      have hself_not : eq.lhs ∉ eq.rhs := Finset.notMem_erase i L.toFinset
      have hCT_i0 : (C_T b).varDeg i = 0 := by
        have h := hdeg_CT_eq i
        have h0 : C₀.varDeg i = 0 := (C.substAffine_varDeg_lhs hself_not).1
        omega
      have hfilt_C₀ :
          (C₀.gates.filter fun g => decide (g.id ∈ ids)) =
            (C.gates.filter fun g => decide (g.id ∈ ids)).map (fun g => g.substVar i wRep) := by
        change (((C.gates.map fun g => g.substVar i wRep) ++ sub.1).filter
          fun g => decide (g.id ∈ ids)) = _
        rw [List.filter_append]
        have hsub_nil : (sub.1.filter fun g => decide (g.id ∈ ids)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro g hg; simp only [decide_eq_true_eq]; intro hgid
          exact Finset.disjoint_left.mp hdisj_ch (hids_sub_C hgid)
            (mem_gateIds_iff.mpr ⟨g, hg, rfl⟩)
        rw [hsub_nil, List.append_nil, List.filter_map]; rfl
      have hCT_other : ∀ v : Fin n, v ≠ i → (C_T b).varDeg v = C.varDeg v := by
        intro v hvne
        have hsum_v := hdeg_CT_eq v
        rw [hfilt_C₀] at hsum_v
        have hne_ref : (BaseRef.var v : BaseRef n) ≠ .var i := by
          intro hc; injection hc with hc'; exact hvne hc'
        have haux : ∀ l : List (GateNode n),
            ((l.map (fun g => g.substVar i wRep)).map (GateNode.reads (.var v))).sum =
              (l.map (GateNode.reads (.var v))).sum +
                (l.map (GateNode.reads (.var i))).sum * wRep.reads (.var v) := by
          intro l
          induction l with
          | nil => simp
          | cons g rest ih =>
              simp only [List.map_cons, List.sum_cons,
                GateNode.reads_substVar g i wRep hne_ref, ih]
              ring
        rw [haux, hfilt_ids_var v, hfilt_ids_var i, ite_pos_eq hi_L, one_mul] at hsum_v
        have hdeg₀ := C.substAffine_varDeg_other eq hvne
        change C₀.varDeg v = C.varDeg v +
          (if J.card ≤ 1 then C.varDeg i * (if v ∈ J then 1 else 0)
           else if v ∈ J then 1 else 0) at hdeg₀
        rw [hi_deg2] at hdeg₀
        have hwRep_v :
            (J.card = 1 → wRep.reads (.var v) = if v ∈ J then 1 else 0) ∧
            (2 ≤ J.card → wRep.reads (.var v) = 0) := by
          dsimp [wRep]; rw [Wire.reads_addConst]
          have hlen_vs : vs.length = J.card := Finset.length_toList J
          have hbr := buildXorChain_reads_var C.freshGateId v vs
          have hcnt_vs : vs.count v = if v ∈ J then 1 else 0 := by
            by_cases hvJ : v ∈ J
            · rw [ite_pos_eq hvJ]
              exact List.count_eq_one_of_mem (Finset.nodup_toList J) (Finset.mem_toList.mpr hvJ)
            · rw [ite_neg_eq hvJ]
              exact List.count_eq_zero.mpr fun hm => hvJ (Finset.mem_toList.mp hm)
          refine ⟨fun h1 => ?_, fun h2 => (hbr.2 (by omega)).2⟩
          rw [(hbr.1 (by omega)).2, hcnt_vs]
        have hvL_iff : (v ∈ L.toFinset) ↔ (v ∈ J) :=
          ⟨fun hm => Finset.mem_erase.mpr ⟨hvne, hm⟩, Finset.mem_of_mem_erase⟩
        by_cases hJ1 : J.card = 1
        · have hle1 : J.card ≤ 1 := by omega
          rw [ite_pos_eq hle1] at hdeg₀
          rw [hwRep_v.1 hJ1] at hsum_v
          by_cases hvJ : v ∈ J
          · have hvL : v ∈ L.toFinset := hvL_iff.mpr hvJ
            simp only [hvL, hvJ, ↓reduceIte] at hsum_v hdeg₀; omega
          · have hvL : v ∉ L.toFinset := fun hm => hvJ (hvL_iff.mp hm)
            simp only [hvL, hvJ, ↓reduceIte] at hsum_v hdeg₀; omega
        · have hJ2 : 2 ≤ J.card := by omega
          have hnot1 : ¬ (J.card ≤ 1) := by omega
          rw [ite_neg_eq hnot1] at hdeg₀
          rw [hwRep_v.2 hJ2, add_zero] at hsum_v
          by_cases hvJ : v ∈ J
          · have hvL : v ∈ L.toFinset := hvL_iff.mpr hvJ
            simp only [hvL, hvJ, ↓reduceIte] at hsum_v hdeg₀; omega
          · have hvL : v ∉ L.toFinset := fun hm => hvJ (hvL_iff.mp hm)
            simp only [hvL, hvJ, ↓reduceIte] at hsum_v hdeg₀; omega
      have hused_CT : (C_T b).usedVars ⊆ C.usedVars \ {i} := by
        have h1 : (C_T b).usedVars ⊆ C₁.usedVars := C₁.pruneDeadSet_usedVars_subset deadIds
        obtain ⟨g₀, hg₀_mem, hgid₀⟩ := mem_gateIds_iff.mp hA_C₀
        obtain ⟨rest₀, hf₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF₀.1 hg₀_mem
        rw [hgid₀] at hf₀
        have h2 : C₁.usedVars ⊆ C₀.usedVars :=
          C₀.foldGate_usedVars_subset hWF₀ hf₀ fun v hv => by simp [Wire.reads] at hv
        have h3 : C₀.usedVars ⊆ (C.usedVars \ {i}) ∪ J :=
          C.substAffine_usedVars_subset hself_not
        refine Finset.Subset.trans h1 (Finset.Subset.trans h2 (Finset.Subset.trans h3 ?_))
        exact Finset.union_subset (Finset.Subset.refl _) hJ_sub
      have heval_CT : ∀ x : Fin n → ZMod 2, eq.Sat x → (C_T b).eval x = C.eval x := by
        intro x hsat
        rw [C₁.pruneDeadSet_eval hWF₁ hclosed₁ hout₁ x]
        have hC₀_ev : C₀.eval x = C.eval x := C.substAffine_eval hWF eq hsat
        rw [← hC₀_ev]
        refine heval₁_at ?_
        have hwRep_ev : wRep.evalEnv (B2Dag.evalBase x sub.1) = x i := by
          dsimp [wRep]
          rw [Wire.evalEnv_addConst, buildXorChain_eval]
          have hsum : (vs.map x).sum = J.sum (fun v => x v) := by
            dsimp [vs]
            rw [zmod2_list_sum_eq_finset_sum (Finset.nodup_toList J), Finset.toList_toFinset]
          rw [hsum]; exact hsat.symm
        change B2Dag.evalBase x ((C.gates.map fun g => g.substVar i wRep) ++ sub.1) (.gate A.id) =
          b + c_T
        rw [evalBase_map_substVar_append x i hWF.1 hdisj_ch hwRep_val hwRep_ev A.id hA_in_C]
        exact hA_eval_at i hi_L b hsat
      -- `PreservesConsumersOf` gives instant `foldConstSet K (C_T b)`!
      have hdisj_dead_above : Disjoint deadIds (aboveIds C A restA) := by
        rw [Finset.disjoint_left]
        intro gid hgid hab
        exact (Finset.mem_sdiff.mp hab).2 (Finset.mem_insert_of_mem (hdead_sub_rest hgid))
      have hpres : PreservesConsumersOf C A restA true (C_T b) :=
        (((preservesConsumersOf_refl hWF hfA).substAffine eq).foldGate_target_const
          (b + c_T)).pruneDeadSet_below hdisj_dead_above (fun hf => by cases hf) hWF_CT
      obtain ⟨hK_card, hK_sub_CT, hK_const, hK_noChain⟩ :=
        readersOf_ready_of_preserves hWF hnorm hfA hpres
      have hfsp := foldConstSet_spec K (C_T b) hWF_CT hK_sub_CT hK_const hK_noChain
      have hfw := foldConstSet_weight_drop K (C_T b) hWF_CT hK_sub_CT hK_const hK_noChain
      refine ⟨hfsp.1, Finset.Subset.trans hfsp.2.2.1 hused_CT,
        fun x hsat => (hfsp.2.1 x).trans (heval_CT x hsat), fun _ => ?_⟩
      have hlen_D : (D_mid b).gates.length + (1 + C.outdeg (.gate A.id)) = C.gates.length := by
        have hl : (D_mid b).gates.length + K.card = (C_T b).gates.length := hfsp.2.2.2.1
        have hk : K.card = C.outdeg (.gate A.id) := hK_card
        omega
      have hgate_drop : (1 : ℝ) + (C.outdeg (.gate A.id) : ℝ) =
          (C.gates.length : ℝ) - ((D_mid b).gates.length : ℝ) := by
        have hcast : ((D_mid b).gates.length : ℝ) + (1 + (C.outdeg (.gate A.id) : ℝ)) =
            (C.gates.length : ℝ) := by
          exact_mod_cast hlen_D
        linarith
      have hC_CT_w :
          (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight ((C_T b).varDeg v)) = 6 := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hi_w : B2Dag.varWeight (C.varDeg i) - B2Dag.varWeight ((C_T b).varDeg i) = 6 := by
          rw [hi_deg2, hCT_i0]; simp [B2Dag.varWeight]
        have hrest0 : ((Finset.univ.erase i).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_T b).varDeg v)) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          rw [hCT_other v (Finset.mem_erase.mp hv).1, sub_self]
        rw [hi_w, hrest0, add_zero]
      have huns_le : ((unsafeConstGates K (C_T b)).card : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by
        rw [← hK_card]
        exact Nat.cast_le.mpr (Finset.card_le_card (unsafeConstGates_subset K (C_T b)))
      have hdA_real : (2 : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by exact_mod_cast hdA_ge2
      linarith
    let Sbranch : ZMod 2 → NormState n := fun b =>
      NormState.ofDag (D_mid b) (hD_props b).1
    refine ⟨mkPlan1_ordered i J 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5), ?_⟩
    exact mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ i J 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5)
      (hL_used hi_L) hJ_sub
      (fun b => Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hD_props b).2.1)
      (fun b x hsat => (NormState.ofDag_eval _ _ x).trans ((hD_props b).2.2.1 x hsat))
      (by norm_num) (by norm_num) (by norm_num)
      (normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (D_mid 0) (hD_props 0).1
        fun hntD _ => (hD_props 0).2.2.2 hntD)
      (fun b _ => normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (D_mid b) (hD_props b).1
        fun hntD _ => (hD_props b).2.2.2 hntD)
  · -- **Subcase 3.1**: every `v ∈ L.toFinset` has `C.varDeg v = 1`!
    have hL_deg1 : ∀ v ∈ L.toFinset, C.varDeg v = 1 := by
      intro v hv
      have h1 := hL_pos v hv
      have h2 := hdeg_le2 v
      have hne2 : C.varDeg v ≠ 2 := fun h => hex2_var ⟨v, hv, h⟩
      omega
    let i : Fin n := lvs₁.head hne1
    let j₂ : Fin n := lvs₂.head hne2
    have hi_lvs1 : i ∈ lvs₁ := List.head_mem hne1
    have hj2_lvs2 : j₂ ∈ lvs₂ := List.head_mem hne2
    have hi_L : i ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_append_left _ hi_lvs1)
    have hj2_L : j₂ ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_append_right _ hj2_lvs2)
    have hj2_ne_i : j₂ ≠ i := fun hc =>
      (List.nodup_append.mp hnd_L).2.2 i hi_lvs1 j₂ hj2_lvs2 hc.symm
    let J : Finset (Fin n) := L.toFinset.erase i
    have hJ_sub : J ⊆ C.usedVars \ {i} := by
      intro v hv
      obtain ⟨hne_vi, hvL⟩ := Finset.mem_erase.mp hv
      exact Finset.mem_sdiff.mpr ⟨hL_used hvL, Finset.notMem_singleton.mpr hne_vi⟩
    let C_T : ZMod 2 → B2Dag n := fun b =>
      (C.foldGate A.id (.const (b + c_T))).pruneDeadSet deadIds
    have hCT_props : ∀ b : ZMod 2,
        let D := C_T b
        D.WF ∧
        D.usedVars ⊆ C.usedVars \ {i} ∧
        (∀ x : Fin n → ZMod 2, (AffineEq.mk i J b).Sat x → D.eval x = C.eval x) ∧
        (D.isNontrivial = true →
          (43 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D.gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)))) := by
      intro b
      let C₁ := C.foldGate A.id (.const (b + c_T))
      obtain ⟨hWF₁, hlen₁, heval₁_at⟩ := C.foldGate_const_wf_and_eval_at hWF hA_in_C (b + c_T)
      have hclosed₁ : ∀ g₁ ∈ C₁.gates, g₁.id ∉ deadIds →
          ∀ gid ∈ deadIds, g₁.reads (.gate gid) = 0 := by
        intro g₁ hg₁ hg₁_not gid hgid_dead
        obtain ⟨g, hg_mem, hg_ne_A, rfl⟩ := mem_foldGateList_inv hWF.1 hg₁
        have hg_not_ids : g.id ∉ ids := by
          rw [Finset.mem_insert, not_or]; exact ⟨hg_ne_A, hg₁_not⟩
        have hgid_ne_A : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
          intro hc; injection hc with hc'; subst hc'; exact hA_not_dead hgid_dead
        rw [GateNode.reads_substGate g A.id (.const (b + c_T)) hgid_ne_A,
          hdead_closed_C g hg_mem hg_not_ids gid hgid_dead]
        rfl
      have hout₁ : ∀ gid ∈ deadIds, C₁.out.reads (.gate gid) = 0 := by
        intro gid hgid_dead
        have hgid_ne_A : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
          intro hc; injection hc with hc'; subst hc'; exact hA_not_dead hgid_dead
        change (C.out.substGate A.id (.const (b + c_T))).reads (.gate gid) = 0
        rw [Wire.reads_substGate A.id (.const (b + c_T)) C.out hgid_ne_A,
          hdead_out0 gid (Finset.mem_insert_of_mem hgid_dead)]
        rfl
      have hWF_CT : (C_T b).WF := C₁.pruneDeadSet_wf hWF₁ hclosed₁ hout₁
      have hdead_sub_C₁ : deadIds ⊆ gateIds C₁.gates := by
        change deadIds ⊆ gateIds (foldGateList A.id (.const (b + c_T)) C.gates)
        rw [gateIds_foldGateList A.id (.const (b + c_T)) hWF.1]
        intro gid hgid
        refine Finset.mem_erase.mpr ⟨?_, hdead_sub_C hgid⟩
        intro hc; subst hc; exact hA_not_dead hgid
      have hlen_CT : (C_T b).gates.length + 1 ≤ C.gates.length := by
        have hpr := C₁.pruneDeadSet_length hWF₁ hdead_sub_C₁
        change C₁.gates.length + 1 = C.gates.length at hlen₁
        change (C_T b).gates.length + deadIds.card = C₁.gates.length at hpr
        omega
      have hdeg_CT : ∀ v : Fin n,
          (C_T b).varDeg v + (if v ∈ L.toFinset then 1 else 0) = C.varDeg v := by
        intro v
        have h1 := sum_varReads_foldConst_prune A.id (b + c_T) deadIds v hWF.1
        have h2 := sum_reads_pruneGates ids (.var v) C.gates
        change (C_T b).varDeg v = ((pruneGates ids C.gates).map (GateNode.reads (.var v))).sum at h1
        rw [← h1, hfilt_ids_var v] at h2
        exact h2
      have hCT_i0 : (C_T b).varDeg i = 0 := by
        have h := hdeg_CT i; rw [ite_pos_eq hi_L, hL_deg1 i hi_L] at h; omega
      have hCT_j2_0 : (C_T b).varDeg j₂ = 0 := by
        have h := hdeg_CT j₂; rw [ite_pos_eq hj2_L, hL_deg1 j₂ hj2_L] at h; omega
      have hout_CT_i0 : (C_T b).out.reads (.var i) = 0 := by
        change (C.out.substGate A.id (.const (b + c_T))).reads (.var i) = 0
        rw [Wire.reads_substGate A.id (.const (b + c_T)) C.out (by intro hc; cases hc),
          hout_var0 i]
        rfl
      have hused_CT : (C_T b).usedVars ⊆ C.usedVars \ {i} := by
        have h1 : (C_T b).usedVars ⊆ C₁.usedVars := C₁.pruneDeadSet_usedVars_subset deadIds
        have h2 : C₁.usedVars ⊆ C.usedVars :=
          C.foldGate_usedVars_subset hWF hfA fun v hv => by simp [Wire.reads] at hv
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨h2 (h1 hv), ?_⟩
        rw [Finset.mem_singleton]
        rintro rfl
        simp only [B2Dag.usedVars, Finset.mem_filter, Finset.mem_univ, true_and,
          hCT_i0, hout_CT_i0] at hv
        omega
      refine ⟨hWF_CT, hused_CT, ?_, fun _ => ?_⟩
      · intro x hsat
        rw [C₁.pruneDeadSet_eval hWF₁ hclosed₁ hout₁ x]
        exact heval₁_at (hA_eval_at i hi_L b hsat)
      · have hgate_drop : (1 : ℝ) ≤ (C.gates.length : ℝ) - ((C_T b).gates.length : ℝ) := by
          have hcast : ((C_T b).gates.length : ℝ) + 1 ≤ (C.gates.length : ℝ) := by
            exact_mod_cast hlen_CT
          linarith
        let Q : Finset (Fin n) := {i, j₂}
        have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
        have hrest_nonneg : 0 ≤ ((Finset.univ \ Q).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_T b).varDeg v)) := by
          refine Finset.sum_nonneg fun v _ => ?_
          by_cases hvL : v ∈ L.toFinset
          · have h := hdeg_CT v; rw [ite_pos_eq hvL, hL_deg1 v hvL] at h
            have h0 : (C_T b).varDeg v = 0 := by omega
            rw [hL_deg1 v hvL, h0]; simp [B2Dag.varWeight]; norm_num
          · have h := hdeg_CT v; rw [ite_neg_eq hvL, add_zero] at h
            rw [h, sub_self]
        have hQ_sum : (Q.sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_T b).varDeg v)) = (58 : ℝ) / 5 := by
          dsimp [Q]
          rw [Finset.sum_pair hj2_ne_i.symm, hL_deg1 i hi_L, hL_deg1 j₂ hj2_L, hCT_i0, hCT_j2_0]
          simp [B2Dag.varWeight]; norm_num
        linarith
    let Sbranch : ZMod 2 → NormState n := fun b =>
      NormState.ofDag (C_T b) (hCT_props b).1
    refine ⟨mkPlan1_ordered i J 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5), ?_⟩
    exact mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ i J 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5)
      (hL_used hi_L) hJ_sub
      (fun b => Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hCT_props b).2.1)
      (fun b x hsat => (NormState.ofDag_eval _ _ x).trans ((hCT_props b).2.2.1 x hsat))
      (by norm_num) (by norm_num) (by norm_num)
      (normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (C_T 0) (hCT_props 0).1
        fun hntD _ => (hCT_props 0).2.2.2 hntD)
      (fun b _ => normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (C_T b) (hCT_props b).1
        fun hntD _ => (hCT_props b).2.2.2 hntD)

end TruthMines.Results.B2AffineCorrelation26n
