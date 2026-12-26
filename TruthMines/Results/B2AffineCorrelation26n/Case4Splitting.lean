module

public import TruthMines.Results.B2AffineCorrelation26n.Cases0To3

@[expose] public section

/-!
# `Lemma 3AN.2` — Case `4` (`max(|I|, |J|) ≥ 2`) and Unconditional Single-Gate Constant Folding

This module establishes:
1. `foldGate_collapseConstWire_spec`: folding any gate `G ∈ M.gates` with `hasConstInput G`
   unconditionally deletes `1` gate, changes total `varWeight` by at least `-1/5`, and preserves
   `hasConstInput` on every surviving gate with a `.const` wire.
2. `foldConstSet_preserves_constGate_outside`: any gate `bid ∉ K` with `hasConstInput` in `D`
   survives `foldConstSet K D` with `hasConstInput` intact.
3. `case4_plan`: certified pure-affine `8.6`-gain `SplitPlan` for Case `4` (`Subcases 4.1, 4.2, 4.3`)
   whenever `A` is an `AND`-gate fed by two `T_{1-⊕}` trees `(r₁, r₂)` with
   `2 ≤ max |I| |J|`.
-/

namespace TruthMines.Results.B2AffineCorrelation26n

open Classical

/-! ### Unconditional Single-Gate Constant-Input Folding & `foldConstSet` Survival -/

lemma hasConstInput_substVar {n : ℕ} {g : GateNode n} (hg : hasConstInput g)
    (v : Fin n) (w : Wire n) :
    hasConstInput (g.substVar v w) := by
  rcases hg with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨c, by simp [GateNode.substVar, hc, Wire.substVar]⟩
  · exact Or.inr ⟨c, by simp [GateNode.substVar, hc, Wire.substVar]⟩

/-- Folding a single gate `G ∈ M.gates` satisfying `hasConstInput G` unconditionally deletes `1`
gate, preserves `.WF`, `.eval`, and `.usedVars`, decreases total `varWeight` by at most `1/5`, and
preserves `hasConstInput` on every other gate `H.id ≠ G.id`. -/
theorem foldGate_collapseConstWire_spec {n : ℕ} {M : B2Dag n} (hWF : M.WF)
    {G : GateNode n} (hG_mem : G ∈ M.gates) (hG_const : hasConstInput G) :
    let M' := M.foldGate G.id (collapseConstWire G)
    M'.WF ∧
    (∀ x : Fin n → ZMod 2, M'.eval x = M.eval x) ∧
    M'.usedVars ⊆ M.usedVars ∧
    M'.gates.length + 1 = M.gates.length ∧
    -(1 : ℝ) / 5 ≤
      (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (M'.varDeg v)) ∧
    (∀ {H : GateNode n}, H ∈ M.gates → H.id ≠ G.id → hasConstInput H →
      ∃ H' ∈ M'.gates, H'.id = H.id ∧ hasConstInput H') := by
  intro M'
  obtain ⟨restG, hfG⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hG_mem
  obtain ⟨_, _, _, hvalG, _, _, _⟩ := findGateSuffix_some_props hWF.1 hfG
  obtain ⟨hev_w, hval_w, hreads_w⟩ := collapseConstWire_spec hG_const
  let w := collapseConstWire G
  have hw_valid : w.Valid (gateIds restG) := hval_w hvalG
  have hWF' : M'.WF := M.foldGate_wf hWF hfG hw_valid
  have heval' : ∀ x : Fin n → ZMod 2, M'.eval x = M.eval x :=
    M.foldGate_eval hWF hfG hw_valid fun x => (hev_w (B2Dag.evalBase x restG)).symm
  have hused' : M'.usedVars ⊆ M.usedVars :=
    M.foldGate_usedVars_subset hWF hfG fun v hv => hreads_w (.var v) hv
  have hlen' : M'.gates.length + 1 = M.gates.length := M.foldGate_gates_length hWF w hfG
  have hdeg_le_of_w0 : ∀ v : Fin n, w.reads (.var v) = 0 → M'.varDeg v ≤ M.varDeg v := by
    intro v hw0
    have ho := M.foldGate_outdeg hWF w hfG (r := .var v) (by intro hc; cases hc)
    rw [hw0, Nat.mul_zero, add_zero] at ho
    change M'.varDeg v + G.reads (.var v) = M.varDeg v at ho
    omega
  have hw_drop :
      -(1 : ℝ) / 5 ≤
        (Finset.univ.sum fun v => B2Dag.varWeight (M.varDeg v)) -
          (Finset.univ.sum fun v => B2Dag.varWeight (M'.varDeg v)) := by
    rw [← Finset.sum_sub_distrib]
    cases hw_cases : w with
    | const c =>
        have hnn : 0 ≤ Finset.univ.sum (fun v =>
            B2Dag.varWeight (M.varDeg v) - B2Dag.varWeight (M'.varDeg v)) := by
          refine Finset.sum_nonneg fun v _ => ?_
          have hle := hdeg_le_of_w0 v (by simp [hw_cases, Wire.reads])
          linarith [B2Dag.varWeight_mono hle]
        linarith
    | lit src neg =>
        cases src with
        | gate gid =>
            have hnn : 0 ≤ Finset.univ.sum (fun v =>
                B2Dag.varWeight (M.varDeg v) - B2Dag.varWeight (M'.varDeg v)) := by
              refine Finset.sum_nonneg fun v _ => ?_
              have hle := hdeg_le_of_w0 v (by simp [hw_cases, Wire.reads])
              linarith [B2Dag.varWeight_mono hle]
            linarith
        | var u =>
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
            have hu_w : 1 ≤ w.reads (.var u) := by simp [hw_cases, Wire.reads]
            have hu_G : 1 ≤ G.reads (.var u) := hreads_w (.var u) hu_w
            have hu_pos : 1 ≤ M.varDeg u := by
              have hle : G.reads (.var u) ≤ (M.gates.map (GateNode.reads (.var u))).sum :=
                List.le_sum_of_mem (List.mem_map_of_mem hG_mem)
              change G.reads (.var u) ≤ M.varDeg u at hle
              omega
            have hu_drop : -(1 : ℝ) / 5 ≤
                B2Dag.varWeight (M.varDeg u) - B2Dag.varWeight (M'.varDeg u) :=
              B2Dag.varWeight_pos_drop_ge hu_pos
            have hrest_nn : 0 ≤ (Finset.univ.erase u).sum (fun v =>
                B2Dag.varWeight (M.varDeg v) - B2Dag.varWeight (M'.varDeg v)) := by
              refine Finset.sum_nonneg fun v hv => ?_
              have hvne : v ≠ u := (Finset.mem_erase.mp hv).1
              have hne_ref : (BaseRef.var u : BaseRef n) ≠ .var v := by
                intro hc; injection hc with hc'; exact hvne hc'.symm
              have hle := hdeg_le_of_w0 v (by simp [hw_cases, Wire.reads, hne_ref])
              linarith [B2Dag.varWeight_mono hle]
            linarith
  refine ⟨hWF', heval', hused', hlen', hw_drop, ?_⟩
  intro H hH_mem hH_ne hH_const
  exact ⟨H.substGate G.id w,
    mem_foldGateList_of_ne w hWF.1 hH_mem hH_ne, rfl,
    hasConstInput_substGate G.id w hH_const⟩

private lemma foldConstSetAux_preserves_constGate_outside {n : ℕ} :
    ∀ (fuel : ℕ) (K : Finset ℕ) (D : B2Dag n),
      D.WF →
      (∀ g ∈ D.gates, g.id ∈ K → hasConstInput g) →
      ∀ {bid : ℕ}, bid ∉ K →
        (∃ B ∈ D.gates, B.id = bid ∧ hasConstInput B) →
        ∃ B' ∈ (foldConstSetAux fuel K D).gates, B'.id = bid ∧ hasConstInput B'
  | 0, _, _, _, _, _, _, hex => hex
  | fuel + 1, K, D, hWF, hconst, bid, hbid_not, hex => by
      dsimp [foldConstSetAux]
      cases hb : bottomGateInSet? K D.gates with
      | none => exact hex
      | some e =>
          obtain ⟨he_mem, he_K, rest_e, hfe, _⟩ := bottomGateInSet?_some_props hWF.1 hb
          obtain ⟨_, _, _, hval_e, _, _, _⟩ := findGateSuffix_some_props hWF.1 hfe
          have hce : hasConstInput e := hconst e he_mem he_K
          obtain ⟨_, hval_we, _⟩ := collapseConstWire_spec hce
          let w_e := collapseConstWire e
          let D₁ := D.foldGate e.id w_e
          have hWF₁ : D₁.WF := D.foldGate_wf hWF hfe (hval_we hval_e)
          have hconst₁ : ∀ g₁ ∈ D₁.gates, g₁.id ∈ K.erase e.id → hasConstInput g₁ := by
            intro g₁ hg₁_mem hg₁_K
            obtain ⟨g, hg_mem, _, rfl⟩ := mem_foldGateList_inv hWF.1 hg₁_mem
            have hg_K : g.id ∈ K := Finset.mem_of_mem_erase hg₁_K
            exact hasConstInput_substGate e.id w_e (hconst g hg_mem hg_K)
          obtain ⟨B, hB_mem, hB_id, hB_const⟩ := hex
          have hB_ne_e : B.id ≠ e.id := by
            rw [hB_id]; exact fun hc => hbid_not (hc ▸ he_K)
          have hex₁ : ∃ B₁ ∈ D₁.gates, B₁.id = bid ∧ hasConstInput B₁ :=
            ⟨B.substGate e.id w_e,
              mem_foldGateList_of_ne w_e hWF.1 hB_mem hB_ne_e,
              hB_id,
              hasConstInput_substGate e.id w_e hB_const⟩
          have hbid_not₁ : bid ∉ K.erase e.id := fun hm =>
            hbid_not (Finset.mem_of_mem_erase hm)
          exact foldConstSetAux_preserves_constGate_outside fuel (K.erase e.id) D₁
            hWF₁ hconst₁ hbid_not₁ hex₁

/-- Any gate `bid ∉ K` with `hasConstInput` in `D` survives `foldConstSet K D` with
`hasConstInput` intact. -/
theorem foldConstSet_preserves_constGate_outside {n : ℕ} (K : Finset ℕ) (D : B2Dag n)
    (hWF : D.WF)
    (hconst : ∀ g ∈ D.gates, g.id ∈ K → hasConstInput g)
    {bid : ℕ} (hbid_not : bid ∉ K)
    (hex : ∃ B ∈ D.gates, B.id = bid ∧ hasConstInput B) :
    ∃ B' ∈ (foldConstSet K D).gates, B'.id = bid ∧ hasConstInput B' :=
  foldConstSetAux_preserves_constGate_outside K.card K D hWF hconst hbid_not hex

/-- If `C.out.reads (.gate tid) = 1`, then after folding `tid` to `.const c` (and optionally
running `pruneDeadSet` and `foldConstSet`), `.out` has zero gate reads! -/
lemma out_const_of_out_reads_one {n : ℕ} {C : B2Dag n} (hWF : C.WF) (hnorm : C.normStep = none)
    (hnt : C.isNontrivial = true) {tid : ℕ} (hout1 : C.out.reads (.gate tid) = 1) :
    ∃ c_out : ZMod 2, C.out = .lit (.gate tid) c_out := by
  obtain ⟨_, outId, c_out, hout_eq, _⟩ := C.out_lit_gate_of_norm hWF hnorm hnt
  rw [hout_eq] at hout1 ⊢
  dsimp [Wire.reads] at hout1
  have heq : outId = tid := by
    by_cases h : (BaseRef.gate outId : BaseRef n) = .gate tid
    · injection h
    · simp [h] at hout1
  subst heq
  exact ⟨c_out, rfl⟩

lemma foldConstSet_out_const {n : ℕ} (K : Finset ℕ) (D : B2Dag n) (c : ZMod 2)
    (hout : D.out = .const c) :
    (foldConstSet K D).out = .const c := by
  have haux : ∀ (fuel : ℕ) (K' : Finset ℕ) (D' : B2Dag n),
      D'.out = .const c → (foldConstSetAux fuel K' D').out = .const c := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h; exact h
    | succ f ih =>
        intro K' D' h
        dsimp [foldConstSetAux]
        cases bottomGateInSet? K' D'.gates with
        | none => exact h
        | some e =>
            refine ih (K'.erase e.id) (D'.foldGate e.id (collapseConstWire e)) ?_
            dsimp [B2Dag.foldGate]
            rw [h]
            rfl
  exact haux K.card K D hout

/-! ### Closedness of Opposite Exclusive Tree `ids₂` After `substExclTree` + `foldGate A.id` -/

/-- When `A ∈ C.gates` reads two disjoint exclusive trees `(r₁, ids₁)` and `(.gate root₂, ids₂)`,
after `C_T := C.substExclTree r₁ ids₁ lvs₁ c₁ i b` and `D₁ := C_T.foldGate A.id (.const cA)`,
the opposite tree `ids₂` is completely dead (`closed`) in `D₁` and `ids₂ ⊆ gateIds D₁.gates`. -/
private lemma opposite_exclTree_dead_after_foldA {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true)
    {A : GateNode n} (hA_mem : A ∈ C.gates) {restA : List (GateNode n)}
    (hfA : findGateSuffix A.id C.gates = some (A, restA))
    {r₁ : BaseRef n} {root₂ : ℕ}
    (hreadsA_gate : ∀ d : ℕ,
      A.reads (.gate d) = (if r₁ = .gate d then 1 else 0) + (if (BaseRef.gate root₂ : BaseRef n) = .gate d then 1 else 0))
    (hr1_rest : (Wire.lit r₁ 0).Valid (gateIds restA))
    (hroot2_rest : root₂ ∈ gateIds restA)
    {ids₁ ids₂ : Finset ℕ} {lvs₁ lvs₂ : List (Fin n)} {c₁ c₂ : ZMod 2}
    (ht1 : exclTreeOfRef C.isExclGate C.gates r₁ = some (ids₁, lvs₁, c₁))
    (ht2 : exclTreeOfRef C.isExclGate C.gates (.gate root₂) = some (ids₂, lvs₂, c₂))
    {i : Fin n} (hi : i ∈ lvs₁.toFinset) (hi_pos : 1 ≤ C.varDeg i) (b cA : ZMod 2) :
    let C_T := C.substExclTree r₁ ids₁ lvs₁ c₁ i b
    let D₁ := C_T.foldGate A.id (.const cA)
    1 ≤ ids₂.card ∧
    ids₂ ⊆ gateIds D₁.gates ∧
    (∀ g₁ ∈ D₁.gates, g₁.id ∉ ids₂ → ∀ gid ∈ ids₂, g₁.reads (.gate gid) = 0) ∧
    (∀ gid ∈ ids₂, D₁.out.reads (.gate gid) = 0) ∧
    Disjoint ids₂ (aboveIds C A restA) := by
  intro C_T D₁
  obtain ⟨_, _, _, _, hwfRestA, hA_not_rest, hsub_restA⟩ := findGateSuffix_some_props hWF.1 hfA
  have hr1_val : (Wire.lit r₁ 0).Valid (gateIds C.gates) :=
    Wire.valid_mono (Finset.Subset.trans hsub_restA (Finset.erase_subset _ _)) hr1_rest
  have hroot2_C : root₂ ∈ gateIds C.gates :=
    Finset.mem_of_mem_erase (hsub_restA hroot2_rest)
  have hr2_val_rest : (Wire.lit (.gate root₂ : BaseRef n) 0).Valid (gateIds restA) := hroot2_rest
  have hr2_val_C : (Wire.lit (.gate root₂ : BaseRef n) 0).Valid (gateIds C.gates) := hroot2_C
  have ht1_rest : exclTreeOfRef C.isExclGate restA r₁ = some (ids₁, lvs₁, c₁) := by
    rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfA hr1_rest]; exact ht1
  have ht2_rest : exclTreeOfRef C.isExclGate restA (.gate root₂) = some (ids₂, lvs₂, c₂) := by
    rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfA hr2_val_rest]; exact ht2
  have hdisj_12 : Disjoint ids₁ ids₂ :=
    C.disjoint_exclTreeOfRef hWF hfA hreadsA_gate ht1_rest ht2_rest
  obtain ⟨hids1_sub_rest, _, _, _, _, _⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestA hr1_rest ht1_rest
  obtain ⟨hids2_sub_rest, _, _, _, _, _⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestA hr2_val_rest ht2_rest
  obtain ⟨hids2_sub_C, hex2, _, _, _, hg2⟩ :=
    exclTreeOfRef_props C.isExclGate hWF.1 hr2_val_C ht2
  have hA_not_ids1 : A.id ∉ ids₁ := fun hm => hA_not_rest (hids1_sub_rest hm)
  have hA_not_ids2 : A.id ∉ ids₂ := fun hm => hA_not_rest (hids2_sub_rest hm)
  -- `root₂ ∈ ids₂`, so `1 ≤ ids₂.card`
  have hroot2_in_ids2 : root₂ ∈ ids₂ := by
    obtain ⟨R₂, hR₂_rest, hR₂_id⟩ := mem_gateIds_iff.mp hroot2_rest
    subst hR₂_id
    obtain ⟨restR₂, hfR₂⟩ := B2Dag.findGateSuffix_of_mem_wf hwfRestA hR₂_rest
    obtain ⟨prefR₂, hsplitR₂⟩ := eq_append_cons_of_findGateSuffix hfR₂
    have ht_tail : exclTreeOfRef C.isExclGate (R₂ :: restR₂) (.gate R₂.id) =
        some (ids₂, lvs₂, c₂) := by
      have haux : ∀ (p : List (GateNode n)), GatesWF (p ++ R₂ :: restR₂) →
          exclTreeOfRef C.isExclGate (p ++ R₂ :: restR₂) (.gate R₂.id) =
            exclTreeOfRef C.isExclGate (R₂ :: restR₂) (.gate R₂.id) := by
        intro p
        induction p with
        | nil => intro _; rfl
        | cons u p' ih =>
            intro hwf_p
            obtain ⟨hu_not, _, hrest_p⟩ := hwf_p
            have hne : R₂.id ≠ u.id := fun hc =>
              hu_not (mem_gateIds_iff.mpr ⟨R₂, List.mem_append_right _ (List.mem_cons_self ..), hc⟩)
            dsimp [exclTreeOfRef]
            rw [ite_neg_eq hne]
            exact ih hrest_p
      rw [← haux prefR₂ (hsplitR₂ ▸ hwfRestA), ← hsplitR₂]
      exact ht2_rest
    dsimp [exclTreeOfRef] at ht_tail
    rw [ite_pos_eq rfl] at ht_tail
    by_cases hexR : C.isExclGate R₂.id = true
    · rw [ite_pos_eq hexR] at ht_tail
      cases hcl : classifyGate R₂ with
      | collapsible _ => rw [hcl] at ht_tail; simp at ht_tail
      | and2 _ _ _ _ _ => rw [hcl] at ht_tail; simp at ht_tail
      | xor2 q₁ q₂ cq =>
          rw [hcl] at ht_tail; dsimp only at ht_tail
          cases hq1 : exclTreeOfRef C.isExclGate restR₂ q₁ with
          | none => rw [hq1] at ht_tail; simp at ht_tail
          | some p1 =>
              rcases p1 with ⟨s₁, l₁, d₁⟩; rw [hq1] at ht_tail
              cases hq2 : exclTreeOfRef C.isExclGate restR₂ q₂ with
              | none => rw [hq2] at ht_tail; simp at ht_tail
              | some p2 =>
                  rcases p2 with ⟨s₂, l₂, d₂⟩; rw [hq2] at ht_tail; dsimp only at ht_tail
                  by_cases hd : Disjoint s₁ s₂
                  · rw [ite_pos_eq hd] at ht_tail
                    simp only [Option.some.injEq, Prod.mk.injEq] at ht_tail
                    rcases ht_tail with ⟨rfl, _, _⟩
                    exact Finset.mem_insert_self _ _
                  · rw [ite_neg_eq hd] at ht_tail; simp at ht_tail
    · rw [ite_neg_eq hexR] at ht_tail; simp at ht_tail
  have hids2_pos : 1 ≤ ids₂.card := Finset.card_pos.mpr ⟨root₂, hroot2_in_ids2⟩
  -- In `C`, every `g ∈ C.gates` with `g.id ∉ insert A.id ids₂` reads `0` of every `gid ∈ ids₂`!
  have hclosed_C_ids2 : ∀ g ∈ C.gates, g.id ∉ insert A.id ids₂ →
      ∀ gid ∈ ids₂, g.reads (.gate gid) = 0 := by
    intro g hg_mem hg_not gid hgid
    have hex := hex2 gid hgid
    simp only [B2Dag.isExclGate, decide_eq_true_eq] at hex
    have hin := hg2 gid hgid
    have hw_le : (Wire.lit (.gate root₂ : BaseRef n) 0).reads (.gate gid) ≤ A.reads (.gate gid) := by
      rw [hreadsA_gate gid]; simp [Wire.reads]
    -- Filter sum over `insert A.id ids₂` is `≥ 1`!
    have hge1 : 1 ≤ ((C.gates.filter fun h => decide (h.id ∈ insert A.id ids₂)).map
        (GateNode.reads (.gate gid))).sum := by
      have hdisj_A2 : Disjoint ({A.id} : Finset ℕ) ids₂ :=
        Finset.disjoint_singleton_left.mpr hA_not_ids2
      have hins_eq : insert A.id ids₂ = ({A.id} : Finset ℕ) ∪ ids₂ := by ext x; simp
      have hsplit : ∀ (gs : List (GateNode n)),
          ((gs.filter fun h => decide (h.id ∈ ({A.id} : Finset ℕ) ∪ ids₂)).map
            (GateNode.reads (.gate gid))).sum =
          ((gs.filter fun h => decide (h.id ∈ ({A.id} : Finset ℕ))).map
            (GateNode.reads (.gate gid))).sum +
          ((gs.filter fun h => decide (h.id ∈ ids₂)).map
            (GateNode.reads (.gate gid))).sum := by
        intro gs
        induction gs with
        | nil => rfl
        | cons u rest ih =>
            by_cases h1 : u.id ∈ ({A.id} : Finset ℕ)
            · have h2 : u.id ∉ ids₂ := Finset.disjoint_left.mp hdisj_A2 h1
              have hu : u.id ∈ ({A.id} : Finset ℕ) ∪ ids₂ := Finset.mem_union_left _ h1
              simp only [List.filter_cons, decide_eq_true hu, decide_eq_true h1,
                decide_eq_false h2, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
              omega
            · by_cases h2 : u.id ∈ ids₂
              · have hu : u.id ∈ ({A.id} : Finset ℕ) ∪ ids₂ := Finset.mem_union_right _ h2
                simp only [List.filter_cons, decide_eq_true hu, decide_eq_false h1,
                  decide_eq_true h2, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
                omega
              · have hu : u.id ∉ ({A.id} : Finset ℕ) ∪ ids₂ := by
                  rw [Finset.mem_union, not_or]; exact ⟨h1, h2⟩
                simp only [List.filter_cons, decide_eq_false hu, decide_eq_false h1,
                  decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
                exact ih
      have hA_in_filt : A ∈ C.gates.filter (fun h => decide (h.id ∈ ({A.id} : Finset ℕ))) :=
        List.mem_filter.mpr ⟨hA_mem, by simp⟩
      have hA_le : A.reads (.gate gid) ≤
          ((C.gates.filter fun h => decide (h.id ∈ ({A.id} : Finset ℕ))).map
            (GateNode.reads (.gate gid))).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hA_in_filt)
      rw [hins_eq, hsplit C.gates]
      omega
    have hp := sum_reads_pruneGates (insert A.id ids₂) (.gate gid) C.gates
    change ((pruneGates (insert A.id ids₂) C.gates).map (GateNode.reads (.gate gid))).sum +
      ((C.gates.filter fun h => decide (h.id ∈ insert A.id ids₂)).map
        (GateNode.reads (.gate gid))).sum = C.outdeg (.gate gid) at hp
    have hpr0 : ((pruneGates (insert A.id ids₂) C.gates).map (GateNode.reads (.gate gid))).sum = 0 := by
      omega
    have hg_pr : g ∈ pruneGates (insert A.id ids₂) C.gates :=
      List.mem_filter.mpr ⟨hg_mem, decide_eq_true hg_not⟩
    have hle : g.reads (.gate gid) ≤
        ((pruneGates (insert A.id ids₂) C.gates).map (GateNode.reads (.gate gid))).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hg_pr)
    omega
  have hWF_CT : C_T.WF := (C.substExclTree_spec hWF hnorm hnt hr1_val ht1 hi hi_pos b).1
  -- Every gate in `ids₂` survives into `C_T` (`Disjoint ids₁ ids₂`) and then into `D₁` (`A.id ∉ ids₂`)!
  have hids2_sub_CT : ids₂ ⊆ gateIds C_T.gates := by
    intro gid hgid
    obtain ⟨g, hg_mem, hg_id⟩ := mem_gateIds_iff.mp (hids2_sub_C hgid)
    subst hg_id
    have hg_not1 : g.id ∉ ids₁ := Finset.disjoint_right.mp hdisj_12 hgid
    obtain ⟨g', hg'_mem, hg'_id, _⟩ :=
      C.substExclTree_surviving_gate hWF hnorm hr1_val ht1 hi b hg_mem hg_not1
    exact mem_gateIds_iff.mpr ⟨g', hg'_mem, hg'_id⟩
  have hids2_sub_D1 : ids₂ ⊆ gateIds D₁.gates := by
    change ids₂ ⊆ gateIds (foldGateList A.id (.const cA) C_T.gates)
    rw [gateIds_foldGateList A.id (.const cA) hWF_CT.1]
    intro gid hgid
    refine Finset.mem_erase.mpr ⟨?_, hids2_sub_CT hgid⟩
    intro hc; subst hc; exact hA_not_ids2 hgid
  -- Show every gate in `C_T` outside `insert A.id ids₂` reads `0` of every `gid ∈ ids₂`
  have hCT_closed_ids2 :
      (∀ g_T ∈ C_T.gates, g_T.id ∉ insert A.id ids₂ → ∀ gid ∈ ids₂, g_T.reads (.gate gid) = 0) ∧
      (∀ gid ∈ ids₂, C_T.out.reads (.gate gid) = 0) := by
    let eq : AffineEq n := ⟨i, lvs₁.toFinset.erase i, b⟩
    let vs := eq.rhs.toList
    let sub := buildXorChain C.freshGateId vs
    let wRep := sub.2.addConst eq.cst
    obtain ⟨_, hval_ch⟩ := buildXorChain_wf C.freshGateId vs
    have hwRep_val : wRep.Valid (gateIds sub.1) := Wire.valid_addConst eq.cst hval_ch
    have hwRep_ids2_0 : ∀ gid ∈ ids₂,
        wRep.reads (.gate gid) = 0 ∧ (sub.1.map (GateNode.reads (.gate gid))).sum = 0 := by
      intro gid hgid
      have hlt : gid < C.freshGateId := C.lt_freshGateId (hids2_sub_C hgid)
      have hnot : gid ∉ gateIds sub.1 := fun hm => by
        have hge := (buildXorChain_gateIds_bounds C.freshGateId vs hm).1
        omega
      exact ⟨Wire.reads_gate_zero_of_valid hnot hwRep_val,
        (buildXorChain_reads_lt_gate hlt vs).1⟩
    have hout_ids2_C : ∀ gid ∈ ids₂, C.out.reads (.gate gid) = 0 := by
      intro gid hgid
      have hex := hex2 gid hgid
      simp only [B2Dag.isExclGate, decide_eq_true_eq] at hex
      exact hex.1
    cases hr1 : r₁ with
    | var _ =>
        have hdef : C_T = C.substAffine eq := by
          dsimp [C_T, B2Dag.substExclTree]; rw [hr1]
        refine ⟨fun g_T hg_T hnot gid hgid => ?_, fun gid hgid => ?_⟩
        · rw [hdef] at hg_T
          rcases List.mem_append.mp hg_T with hmap | hch
          · obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hmap
            rw [GateNode.reads_substVar g eq.lhs wRep (by intro hc; cases hc),
              hclosed_C_ids2 g hg_mem hnot gid hgid,
              (hwRep_ids2_0 gid hgid).1, Nat.mul_zero]
          · have hle : g_T.reads (.gate gid) ≤ (sub.1.map (GateNode.reads (.gate gid))).sum :=
              List.le_sum_of_mem (List.mem_map_of_mem hch)
            have h0 := (hwRep_ids2_0 gid hgid).2
            omega
        · rw [hdef]
          change (C.out.substVar eq.lhs wRep).reads (.gate gid) = 0
          rw [Wire.reads_substVar C.out eq.lhs wRep (by intro hc; cases hc),
            hout_ids2_C gid hgid, (hwRep_ids2_0 gid hgid).1, Nat.mul_zero]
    | gate root₁ =>
        have hroot1_not_ids2 : root₁ ∉ ids₂ := by
          have hr1_in_ids1 : root₁ ∈ ids₁ := by
            -- `root₁ ∈ ids₁` because if not, Wait: if `root₁ ∈ ids₂`, check `ht1`!
            obtain ⟨R₁, hR₁_rest, hR₁_id⟩ := mem_gateIds_iff.mp (by simpa [hr1, Wire.Valid] using hr1_rest)
            subst hR₁_id
            obtain ⟨restR₁, hfR₁⟩ := B2Dag.findGateSuffix_of_mem_wf hwfRestA hR₁_rest
            obtain ⟨prefR₁, hsplitR₁⟩ := eq_append_cons_of_findGateSuffix hfR₁
            have ht_tail : exclTreeOfRef C.isExclGate (R₁ :: restR₁) (.gate R₁.id) =
                some (ids₁, lvs₁, c₁) := by
              have haux : ∀ (p : List (GateNode n)), GatesWF (p ++ R₁ :: restR₁) →
                  exclTreeOfRef C.isExclGate (p ++ R₁ :: restR₁) (.gate R₁.id) =
                    exclTreeOfRef C.isExclGate (R₁ :: restR₁) (.gate R₁.id) := by
                intro p
                induction p with
                | nil => intro _; rfl
                | cons u p' ih =>
                    intro hwf_p
                    obtain ⟨hu_not, _, hrest_p⟩ := hwf_p
                    have hne : R₁.id ≠ u.id := fun hc =>
                      hu_not (mem_gateIds_iff.mpr ⟨R₁, List.mem_append_right _ (List.mem_cons_self ..), hc⟩)
                    dsimp [exclTreeOfRef]; rw [ite_neg_eq hne]; exact ih hrest_p
              rw [← haux prefR₁ (hsplitR₁ ▸ hwfRestA), ← hsplitR₁, ← hr1]
              exact ht1_rest
            dsimp [exclTreeOfRef] at ht_tail
            rw [ite_pos_eq rfl] at ht_tail
            by_cases hexR : C.isExclGate R₁.id = true
            · rw [ite_pos_eq hexR] at ht_tail
              cases hcl : classifyGate R₁ with
              | collapsible _ => rw [hcl] at ht_tail; simp at ht_tail
              | and2 _ _ _ _ _ => rw [hcl] at ht_tail; simp at ht_tail
              | xor2 q₁ q₂ cq =>
                  rw [hcl] at ht_tail; dsimp only at ht_tail
                  cases hq1 : exclTreeOfRef C.isExclGate restR₁ q₁ with
                  | none => rw [hq1] at ht_tail; simp at ht_tail
                  | some p1 =>
                      rcases p1 with ⟨s₁, l₁, d₁⟩; rw [hq1] at ht_tail
                      cases hq2 : exclTreeOfRef C.isExclGate restR₁ q₂ with
                      | none => rw [hq2] at ht_tail; simp at ht_tail
                      | some p2 =>
                          rcases p2 with ⟨s₂, l₂, d₂⟩; rw [hq2] at ht_tail; dsimp only at ht_tail
                          by_cases hd : Disjoint s₁ s₂
                          · rw [ite_pos_eq hd] at ht_tail
                            simp only [Option.some.injEq, Prod.mk.injEq] at ht_tail
                            rcases ht_tail with ⟨rfl, _, _⟩
                            exact Finset.mem_insert_self _ _
                          · rw [ite_neg_eq hd] at ht_tail; simp at ht_tail
            · rw [ite_neg_eq hexR] at ht_tail; simp at ht_tail
          exact Finset.disjoint_left.mp hdisj_12 hr1_in_ids1
        by_cases hdeg1 : C.varDeg i = 1
        · have hdef : C_T =
              (C.foldGate root₁ (.const (b + c₁))).pruneDeadSet (ids₁.erase root₁) := by
            dsimp [C_T, B2Dag.substExclTree]; rw [hr1]; dsimp only; rw [ite_pos_eq hdeg1]
          refine ⟨fun g_T hg_T hnot gid hgid => ?_, fun gid hgid => ?_⟩
          · rw [hdef] at hg_T
            have hg_f := List.mem_of_mem_filter hg_T
            obtain ⟨g, hg_mem, _, rfl⟩ := mem_foldGateList_inv hWF.1 hg_f
            have hne1 : (BaseRef.gate gid : BaseRef n) ≠ .gate root₁ := by
              intro hc; injection hc with hc'; subst hc'; exact hroot1_not_ids2 hgid
            rw [GateNode.reads_substGate g root₁ (.const (b + c₁)) hne1,
              hclosed_C_ids2 g hg_mem hnot gid hgid]
            rfl
          · rw [hdef]
            have hne1 : (BaseRef.gate gid : BaseRef n) ≠ .gate root₁ := by
              intro hc; injection hc with hc'; subst hc'; exact hroot1_not_ids2 hgid
            change (C.out.substGate root₁ (.const (b + c₁))).reads (.gate gid) = 0
            rw [Wire.reads_substGate root₁ (.const (b + c₁)) C.out hne1, hout_ids2_C gid hgid]
            rfl
        · have hdef : C_T =
              ((C.substAffine eq).foldGate root₁ (.const (b + c₁))).pruneDeadSet
                (ids₁.erase root₁) := by
            dsimp [C_T, B2Dag.substExclTree, eq]; rw [hr1]; dsimp only; rw [ite_neg_eq hdeg1]
          have hWF₀ : (C.substAffine eq).WF := C.substAffine_wf hWF eq
          refine ⟨fun g_T hg_T hnot gid hgid => ?_, fun gid hgid => ?_⟩
          · rw [hdef] at hg_T
            have hg_f := List.mem_of_mem_filter hg_T
            obtain ⟨g₀, hg₀_mem, _, rfl⟩ := mem_foldGateList_inv hWF₀.1 hg_f
            have hne1 : (BaseRef.gate gid : BaseRef n) ≠ .gate root₁ := by
              intro hc; injection hc with hc'; subst hc'; exact hroot1_not_ids2 hgid
            rw [GateNode.reads_substGate g₀ root₁ (.const (b + c₁)) hne1]
            have hr0 : (Wire.const (b + c₁) : Wire n).reads (.gate gid) = 0 := rfl
            rw [hr0, Nat.mul_zero, add_zero]
            rcases List.mem_append.mp hg₀_mem with hmap | hch
            · obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hmap
              rw [GateNode.reads_substVar g eq.lhs wRep (by intro hc; cases hc),
                hclosed_C_ids2 g hg_mem hnot gid hgid,
                (hwRep_ids2_0 gid hgid).1, Nat.mul_zero]
            · have hle : g₀.reads (.gate gid) ≤ (sub.1.map (GateNode.reads (.gate gid))).sum :=
                List.le_sum_of_mem (List.mem_map_of_mem hch)
              have h0 := (hwRep_ids2_0 gid hgid).2
              omega
          · rw [hdef]
            have hne1 : (BaseRef.gate gid : BaseRef n) ≠ .gate root₁ := by
              intro hc; injection hc with hc'; subst hc'; exact hroot1_not_ids2 hgid
            change ((C.out.substVar eq.lhs wRep).substGate root₁ (.const (b + c₁))).reads
              (.gate gid) = 0
            rw [Wire.reads_substGate root₁ (.const (b + c₁)) _ hne1]
            have hr0 : (Wire.const (b + c₁) : Wire n).reads (.gate gid) = 0 := rfl
            rw [hr0, Nat.mul_zero, add_zero,
              Wire.reads_substVar C.out eq.lhs wRep (by intro hc; cases hc),
              hout_ids2_C gid hgid, (hwRep_ids2_0 gid hgid).1, Nat.mul_zero]
  refine ⟨hids2_pos, hids2_sub_D1, ?_, ?_, ?_⟩
  · intro g₁ hg₁ hg₁_not gid hgid
    obtain ⟨g_T, hgT_mem, hgT_ne_A, rfl⟩ := mem_foldGateList_inv hWF_CT.1 hg₁
    have hgT_not : g_T.id ∉ insert A.id ids₂ := by
      rw [Finset.mem_insert, not_or]; exact ⟨hgT_ne_A, hg₁_not⟩
    have hgid_ne_A : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
      intro hc; injection hc with hc'; subst hc'; exact hA_not_ids2 hgid
    rw [GateNode.reads_substGate g_T A.id (.const cA) hgid_ne_A,
      hCT_closed_ids2.1 g_T hgT_mem hgT_not gid hgid]
    rfl
  · intro gid hgid
    have hgid_ne_A : (BaseRef.gate gid : BaseRef n) ≠ .gate A.id := by
      intro hc; injection hc with hc'; subst hc'; exact hA_not_ids2 hgid
    change (C_T.out.substGate A.id (.const cA)).reads (.gate gid) = 0
    rw [Wire.reads_substGate A.id (.const cA) C_T.out hgid_ne_A, hCT_closed_ids2.2 gid hgid]
    rfl
  · rw [Finset.disjoint_left]
    intro gid hgid hab
    exact (Finset.mem_sdiff.mp hab).2 (Finset.mem_insert_of_mem (hids2_sub_rest hgid))

/-! ### Case 4 Core Splitting Lemmas (`case4_tree_var`, `case4_two_trees`, `case4_plan`) -/

/-- **Subcase 4.3 (and `|J| = 1` half of 4.1)**: `A` is an `AND`-gate fed by an exclusive tree
`r₁ = .gate root₁` (`2 ≤ lvs₁.toFinset.card`) and a primary variable `r₂ = .var xj`. -/
private lemma case4_tree_var {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot1 : ¬ IsCase1 S.1)
    (hnot2 : ¬ IsCase2 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A : GateNode n} (hA_mem : A ∈ S.1.gates)
    {r₁ : BaseRef n} {xj : Fin n} {aA bA cA : ZMod 2}
    (handA : IsAnd2Gate A r₁ (.var xj) aA bA cA)
    {ids₁ : Finset ℕ} {lvs₁ : List (Fin n)} {c₁ : ZMod 2}
    (ht1 : exclTreeOfRef S.1.isExclGate S.1.gates r₁ = some (ids₁, lvs₁, c₁))
    (hcard_ge2 : 2 ≤ lvs₁.toFinset.card) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change ¬ IsCase0 C at hnot0
  change ¬ IsCase1 C at hnot1
  change ¬ IsCase2 C at hnot2
  change ¬ IsCase3 C at hnot3
  change A ∈ C.gates at hA_mem
  change exclTreeOfRef C.isExclGate C.gates r₁ = some (ids₁, lvs₁, c₁) at ht1
  -- `r₁` MUST be `.gate root₁` since `2 ≤ lvs₁.toFinset.card`!
  have hr1_gate : ∃ root₁ : ℕ, r₁ = .gate root₁ := by
    cases hr : r₁ with
    | gate root₁ => exact ⟨root₁, rfl⟩
    | var u =>
        cases hgs : C.gates with
        | nil => rw [hgs] at hA_mem; cases hA_mem
        | cons _ _ =>
            rw [hr, hgs] at ht1
            simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht1
            rcases ht1 with ⟨_, hlv, _⟩
            rw [← hlv] at hcard_ge2
            simp at hcard_ge2
  obtain ⟨root₁, rfl⟩ := hr1_gate
  -- `C.varDeg xj = 2`: `≥ 1` since `A` reads `.var xj`, `≠ 1` by `¬ IsCase1 C`, `≤ 2` by `¬ IsCase2 C`!
  have hA_reads_xj : A.reads (.var xj) = 1 := by
    rw [handA.reads_eq (.var xj), ite_neg_eq handA.ne_inputs, ite_pos_eq rfl]
  have hxj_pos : 1 ≤ C.varDeg xj := by
    have hle : A.reads (.var xj) ≤ (C.gates.map (GateNode.reads (.var xj))).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hA_mem)
    change A.reads (.var xj) ≤ C.varDeg xj at hle; omega
  have hxj_ne1 : C.varDeg xj ≠ 1 := fun h1 =>
    hnot1 ⟨A, hA_mem, .gate root₁, xj, aA, bA, cA, handA, h1, by simp [ht1]⟩
  have hxj_le2 : C.varDeg xj ≤ 2 := by
    by_contra hgt; exact hnot2 ⟨xj, by omega⟩
  have hxj_deg2 : C.varDeg xj = 2 := by omega
  have hxj_used : xj ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg (by omega)
  obtain ⟨restA, hfA⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hA_mem
  obtain ⟨_, _, _, hvalA, hwfRestA, hA_not_rest, hsub_restA⟩ := findGateSuffix_some_props hWF.1 hfA
  obtain ⟨q₁, n₁, q₂, n₂, hin1A, hin2A, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hA_mem
  have hroot1_rest : root₁ ∈ gateIds restA := by
    have h1 : 1 ≤ A.reads (.gate root₁) := by rw [handA.reads_eq]; simp
    by_contra hni; have h0 := GateNode.reads_gate_zero_of_valid hni hvalA; omega
  have hroot1_C : root₁ ∈ gateIds C.gates :=
    Finset.mem_of_mem_erase (hsub_restA hroot1_rest)
  have hr1_val_C : (Wire.lit (.gate root₁ : BaseRef n) 0).Valid (gateIds C.gates) := hroot1_C
  obtain ⟨_, _, hcard1⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hr1_val_C ht1
  have hids1_pos : 1 ≤ ids₁.card := by omega
  -- Low branch (`b ≠ bA`): `foldConstSet (C.readersOf (.var xj)) (C.substAffine ⟨xj, ∅, b⟩)` gives `≥ 8`!
  let D_lo : ZMod 2 → B2Dag n := fun b =>
    foldConstSet (C.readersOf (.var xj)) (C.substAffine ⟨xj, ∅, b⟩)
  have hlo_props : ∀ b : ZMod 2,
      (D_lo b).WF ∧
      (D_lo b).usedVars ⊆ C.usedVars \ {xj} ∧
      (∀ x : Fin n → ZMod 2, (AffineEq.mk xj ∅ b).Sat x → (D_lo b).eval x = C.eval x) ∧
      ((D_lo b).isNontrivial = true →
        (40 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - ((D_lo b).gates.length : ℝ)) +
          ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight ((D_lo b).varDeg v)))) := by
    intro b
    let C₁ := C.substAffine ⟨xj, ∅, b⟩
    let K_xj := C.readersOf (.var xj)
    obtain ⟨hWF₁, _, hids₁_eq, hlen₁, hxj0₁, hv_other₁, _, _, hconst₁, hnoChain₁⟩ :=
      substBit_props hWF hnorm xj b
    have hK_sub₁ : K_xj ⊆ gateIds C₁.gates :=
      hids₁_eq.symm ▸ C.readersOf_subset_gateIds (.var xj)
    have hK_card : K_xj.card = 2 :=
      (C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.var xj)).trans hxj_deg2
    have hfsp := foldConstSet_spec K_xj C₁ hWF₁ hK_sub₁ hconst₁ hnoChain₁
    have hfw := foldConstSet_weight_drop K_xj C₁ hWF₁ hK_sub₁ hconst₁ hnoChain₁
    have huns_empty : unsafeConstGates K_xj C₁ = ∅ :=
      unsafeConstGates_readersOf_var_empty hWF hnorm hnot0 hnot1 hnot3 xj b
    have hused₁ : C₁.usedVars ⊆ C.usedVars \ {xj} := by
      have h := C.substAffine_usedVars_subset (eq := ⟨xj, ∅, b⟩) (Finset.notMem_empty xj)
      simpa using h
    refine ⟨hfsp.1, Finset.Subset.trans hfsp.2.2.1 hused₁,
      fun x hsat => (hfsp.2.1 x).trans (C.substAffine_eval hWF ⟨xj, ∅, b⟩ hsat), fun _ => ?_⟩
    have hlen_D : (D_lo b).gates.length + 2 = C.gates.length := by
      have hl : (D_lo b).gates.length + K_xj.card = C₁.gates.length := hfsp.2.2.2.1
      have hl₁ : C₁.gates.length = C.gates.length := hlen₁
      omega
    have hgate_drop : (2 : ℝ) = (C.gates.length : ℝ) - ((D_lo b).gates.length : ℝ) := by
      have hcast : ((D_lo b).gates.length : ℝ) + 2 = (C.gates.length : ℝ) := by exact_mod_cast hlen_D
      linarith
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
    rw [huns_empty] at hfw
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hfw
    linarith
  -- High branch (`b = bA`): apply `opposite_exclTree_dead_after_foldA` with `(r₂ = .var xj, r₁ = .gate root₁)`!
  have hreadsA_symm_gate : ∀ d : ℕ,
      A.reads (.gate d) =
        (if (BaseRef.var xj : BaseRef n) = .gate d then 1 else 0) +
          (if BaseRef.gate root₁ = BaseRef.gate d then 1 else 0) :=
    fun d => handA.symm.reads_eq (.gate d)
  have ht_xj : exclTreeOfRef C.isExclGate C.gates (.var xj) = some (∅, [xj], 0) := by
    cases C.gates <;> rfl
  have hxj_in_sing : xj ∈ ([xj] : List (Fin n)).toFinset := by simp
  have hxj_val_rest : (Wire.lit (.var xj : BaseRef n) 0).Valid (gateIds restA) := trivial
  have hopp := opposite_exclTree_dead_after_foldA hWF hnorm hnt hA_mem hfA
    hreadsA_symm_gate hxj_val_rest hroot1_rest ht_xj ht1 hxj_in_sing (by omega) bA cA
  let C₁_hi := C.substExclTree (.var xj) ∅ [xj] 0 xj bA
  have hC₁_hi_eq : C₁_hi = C.substAffine ⟨xj, ∅, bA⟩ := by
    dsimp [C₁_hi, B2Dag.substExclTree]; simp
  let D₁_hi := C₁_hi.foldGate A.id (.const cA)
  let D₂_hi := D₁_hi.pruneDeadSet ids₁
  -- `D₁_hi` and `D₂_hi` are well-formed and agree with `C` when `x xj = bA`!
  have hWF_C1_hi : C₁_hi.WF := by rw [hC₁_hi_eq]; exact C.substAffine_wf hWF ⟨xj, ∅, bA⟩
  have hA_in_C1 : A.id ∈ gateIds C₁_hi.gates := by
    rw [hC₁_hi_eq, (substBit_props hWF hnorm xj bA).2.2.1]
    exact mem_gateIds_iff.mpr ⟨A, hA_mem, rfl⟩
  obtain ⟨hWF_D1, hlen_D1, heval_D1_at⟩ := C₁_hi.foldGate_const_wf_and_eval_at hWF_C1_hi hA_in_C1 cA
  have hA_eval_cA : ∀ x : Fin n → ZMod 2, B2Dag.evalBase x C₁_hi.gates (.gate A.id) = cA := by
    intro x
    let A₁ := A.substVar xj (.const bA)
    have hA₁_mem : A₁ ∈ C₁_hi.gates := by
      rw [hC₁_hi_eq, (substBit_props hWF hnorm xj bA).2.1]
      exact List.mem_map_of_mem hA_mem
    have h1 := B2Dag.evalBase_eq_of_mem x hWF_C1_hi.1 hA₁_mem
    change B2Dag.evalBase x C₁_hi.gates (.gate A.id) = A₁.evalEnv (B2Dag.evalBase x C₁_hi.gates) at h1
    rw [h1]
    have hcw := collapseConstWire_of_isAnd2 handA.symm hin1A hin2A (g' := A₁) (u := bA) rfl
      (fun hq1 => by simp [A₁, GateNode.substVar, hin1A, hq1, Wire.substVar, Wire.addConst])
      (fun hq2 => by simp [A₁, GateNode.substVar, hin2A, hq2, Wire.substVar, Wire.addConst])
    have hev_cw := (collapseConstWire_spec hcw.1).1 (B2Dag.evalBase x C₁_hi.gates)
    rw [hcw.2.1 rfl] at hev_cw
    dsimp [Wire.evalEnv] at hev_cw
    exact hev_cw
  have hWF_D2 : D₂_hi.WF := D₁_hi.pruneDeadSet_wf hWF_D1 hopp.2.2.1 hopp.2.2.2.1
  have heval_D2 : ∀ x : Fin n → ZMod 2, (AffineEq.mk xj ∅ bA).Sat x → D₂_hi.eval x = C.eval x := by
    intro x hsat
    rw [D₁_hi.pruneDeadSet_eval hWF_D1 hopp.2.2.1 hopp.2.2.2.1 x,
      heval_D1_at (hA_eval_cA x), hC₁_hi_eq]
    exact C.substAffine_eval hWF ⟨xj, ∅, bA⟩ hsat
  have hused_D2 : D₂_hi.usedVars ⊆ C.usedVars \ {xj} := by
    have h1 : D₂_hi.usedVars ⊆ D₁_hi.usedVars := D₁_hi.pruneDeadSet_usedVars_subset ids₁
    obtain ⟨g₀, hg₀_mem, hgid₀⟩ := mem_gateIds_iff.mp hA_in_C1
    obtain ⟨rest₀, hf₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_C1_hi.1 hg₀_mem
    rw [hgid₀] at hf₀
    have h2 : D₁_hi.usedVars ⊆ C₁_hi.usedVars :=
      C₁_hi.foldGate_usedVars_subset hWF_C1_hi hf₀ fun v hv => by simp [Wire.reads] at hv
    have h3 : C₁_hi.usedVars ⊆ C.usedVars \ {xj} := by
      rw [hC₁_hi_eq]
      have h := C.substAffine_usedVars_subset (eq := ⟨xj, ∅, bA⟩) (Finset.notMem_empty xj)
      simpa using h
    exact Finset.Subset.trans h1 (Finset.Subset.trans h2 h3)
  have hlen_D2 : D₂_hi.gates.length + (1 + ids₁.card) = C.gates.length := by
    have hpr := D₁_hi.pruneDeadSet_length hWF_D1 hopp.2.1
    have hlC1 : C₁_hi.gates.length = C.gates.length := by
      rw [hC₁_hi_eq]; exact (substBit_props hWF hnorm xj bA).2.2.2.1
    change D₂_hi.gates.length + ids₁.card = D₁_hi.gates.length at hpr
    change D₁_hi.gates.length + 1 = C₁_hi.gates.length at hlen_D1
    omega
  have hw_C_D2 :
      (6 : ℝ) ≤ (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight (D₂_hi.varDeg v)) := by
    obtain ⟨_, _, _, _, hxj0₁, hv_other₁, _⟩ := substBit_props hWF hnorm xj bA
    obtain ⟨g₀, hg₀_mem, hgid₀⟩ := mem_gateIds_iff.mp hA_in_C1
    obtain ⟨rest₀, hf₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_C1_hi.1 hg₀_mem
    rw [hgid₀] at hf₀
    have hD2_le_C1 : ∀ v : Fin n, D₂_hi.varDeg v ≤ C₁_hi.varDeg v := by
      intro v
      have h1 : D₂_hi.varDeg v ≤ D₁_hi.varDeg v := D₁_hi.pruneDeadSet_outdeg_le ids₁ (.var v)
      have ho := C₁_hi.foldGate_outdeg hWF_C1_hi (.const cA) hf₀ (r := .var v)
        (by intro hc; cases hc)
      have hw0 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
      rw [hw0, Nat.mul_zero, add_zero] at ho
      change D₁_hi.varDeg v + g₀.reads (.var v) = C₁_hi.varDeg v at ho
      omega
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xj)]
    have hxj_0 : D₂_hi.varDeg xj = 0 := by
      have hle := hD2_le_C1 xj; rw [hC₁_hi_eq] at hle; omega
    have h1 : B2Dag.varWeight (C.varDeg xj) - B2Dag.varWeight (D₂_hi.varDeg xj) = 6 := by
      rw [hxj_deg2, hxj_0]; simp [B2Dag.varWeight]
    have h2 : 0 ≤ ((Finset.univ.erase xj).sum fun v =>
        B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₂_hi.varDeg v)) := by
      refine Finset.sum_nonneg fun v hv => ?_
      have hvne : v ≠ xj := (Finset.mem_erase.mp hv).1
      have hle : D₂_hi.varDeg v ≤ C.varDeg v := by
        have h := hD2_le_C1 v; rw [hC₁_hi_eq, hv_other₁ v hvne] at h; exact h
      linarith [B2Dag.varWeight_mono hle]
    linarith
  have hpres_D2 : PreservesConsumersOf C A restA true D₂_hi :=
    ((preservesConsumersOf_substExclTree hWF hnorm hnt hfA hxj_val_rest ht_xj hxj_in_sing
      (by omega) bA).foldGate_target_const cA).pruneDeadSet_below
      hopp.2.2.2.2 (fun hf => by cases hf) hWF_D2
  let K := C.readersOf (.gate A.id)
  obtain ⟨hK_card, hK_sub_D2, hK_const, hK_noChain⟩ :=
    readersOf_ready_of_preserves hWF hnorm hfA hpres_D2
  -- Construct the final high-branch DAG `D_hi` achieving `≥ 47/5` (`9.4`)!
  have hhi_exist : ∃ D_hi : B2Dag n,
      D_hi.WF ∧
      D_hi.usedVars ⊆ C.usedVars \ {xj} ∧
      (∀ x : Fin n → ZMod 2, (AffineEq.mk xj ∅ bA).Sat x → D_hi.eval x = C.eval x) ∧
      (D_hi.isNontrivial = true →
        (∃ gid : ℕ, D_hi.out.reads (.gate gid) = 1) →
        (47 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D_hi.gates.length : ℝ)) +
          ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight (D_hi.varDeg v)))) := by
    by_cases houtA1 : C.out.reads (.gate A.id) = 1
    · -- `D₂_hi.out = .const (cA + c_out)`, so no gate is read by `D₂_hi.out`!
      obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt houtA1
      refine ⟨D₂_hi, hWF_D2, hused_D2, heval_D2, fun _ ⟨gid, hrg⟩ => ?_⟩
      have hout_D2 : D₂_hi.out = .const (cA + c_out) := by
        change (C₁_hi.out.substGate A.id (.const cA)) = .const (cA + c_out)
        rw [hC₁_hi_eq]
        simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
          Wire.addConst, Wire.substVar, Wire.substGate]
      rw [hout_D2] at hrg; simp [Wire.reads] at hrg
    · have houtA0 : C.out.reads (.gate A.id) = 0 := by
        have hle : C.out.reads (.gate A.id) ≤ 1 := by
          cases C.out with
          | const _ => simp [Wire.reads]
          | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
        omega
      have hdA_pos : 1 ≤ C.outdeg (.gate A.id) := by
        have hal := C.gate_alive_of_norm hnorm hA_mem; omega
      by_cases hids1_ge2 : 2 ≤ ids₁.card
      · -- `1 + ids₁.card ≥ 3` ALREADY, so `foldConstSet K D₂_hi` gives `3 + (4/5) d_A + 6 ≥ 49/5 ≥ 47/5`!
        let D₃ := foldConstSet K D₂_hi
        have hfsp := foldConstSet_spec K D₂_hi hWF_D2 hK_sub_D2 hK_const hK_noChain
        have hfw := foldConstSet_weight_drop K D₂_hi hWF_D2 hK_sub_D2 hK_const hK_noChain
        refine ⟨D₃, hfsp.1, Finset.Subset.trans hfsp.2.2.1 hused_D2,
          fun x hsat => (hfsp.2.1 x).trans (heval_D2 x hsat), fun _ _ => ?_⟩
        have hlen_D3 : D₃.gates.length + (1 + ids₁.card + C.outdeg (.gate A.id)) = C.gates.length := by
          have hl : D₃.gates.length + K.card = D₂_hi.gates.length := hfsp.2.2.2.1
          have hk : K.card = C.outdeg (.gate A.id) := hK_card
          omega
        have hgate_drop : (1 : ℝ) + (ids₁.card : ℝ) + (C.outdeg (.gate A.id) : ℝ) =
            (C.gates.length : ℝ) - (D₃.gates.length : ℝ) := by
          have hcast : (D₃.gates.length : ℝ) + (1 + (ids₁.card : ℝ) + (C.outdeg (.gate A.id) : ℝ)) =
              (C.gates.length : ℝ) := by exact_mod_cast hlen_D3
          linarith
        have huns_le : ((unsafeConstGates K D₂_hi).card : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by
          rw [← hK_card]
          exact Nat.cast_le.mpr (Finset.card_le_card (unsafeConstGates_subset K D₂_hi))
        have hids_r : (2 : ℝ) ≤ (ids₁.card : ℝ) := by exact_mod_cast hids1_ge2
        have hdA_r : (1 : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by exact_mod_cast hdA_pos
        linarith
      · -- `ids₁.card = 1` (`ids₁ = {root₁}`): by `(N3)`, `xj ∉ lvs₁.toFinset`, so `xj`'s second gate `B` has `B.id ∉ ids₁`!
        have hids1_eq1 : ids₁.card = 1 := by omega
        -- Extract `B ∈ C.gates` with `B.id ≠ A.id` and `1 ≤ B.reads (.var xj)`!
        have hexB : ∃ B ∈ C.gates, B.id ≠ A.id ∧ 1 ≤ B.reads (.var xj) := by
          have hcard_rxj : (C.readersOf (.var xj)).card = 2 :=
            (C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.var xj)).trans hxj_deg2
          have hA_rxj : A.id ∈ C.readersOf (.var xj) := by
            simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
              decide_eq_true_eq]
            exact ⟨A, ⟨hA_mem, by omega⟩, rfl⟩
          have hne_er : ((C.readersOf (.var xj)).erase A.id).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hc := Finset.card_erase_add_one hA_rxj
            rw [hemp, Finset.card_empty] at hc; omega
          obtain ⟨bid, hbid⟩ := hne_er
          obtain ⟨hbid_ne, hbid_mem⟩ := Finset.mem_erase.mp hbid
          simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at hbid_mem
          obtain ⟨B, ⟨hB_mem, hB_r⟩, hB_id⟩ := hbid_mem
          exact ⟨B, hB_mem, hB_id ▸ hbid_ne, hB_r⟩
        obtain ⟨B, hB_mem, hB_ne_A, hB_reads_xj⟩ := hexB
        -- Show `B.id ∉ ids₁`: if `B.id ∈ ids₁`, since `ids₁.card = 1`, `B` is the root `R₁` of `ids₁` (`isExclGate B.id = true`),
        -- sharing `.var xj` with its consumer `A`, contradicting `no_shared_input_of_isExclGate`!
        have hB_not_ids1 : B.id ∉ ids₁ := by
          intro hB_in1
          obtain ⟨_, hex1, _, _, _, _⟩ := exclTreeOfRef_props C.isExclGate hWF.1 hr1_val_C ht1
          -- `root₁ ∈ ids₁` and `ids₁.card = 1` implies `B.id = root₁`!
          have hroot1_in1 : root₁ ∈ ids₁ := by
            obtain ⟨R₁, hR₁_C, hR₁_id⟩ := mem_gateIds_iff.mp hroot1_C
            by_contra hnr
            -- If `root₁ ∉ ids₁`, `ids₁` cannot have `1 ≤ sum + Wire.reads (.gate root₁)`? Even simpler:
            obtain ⟨restR₁, hfR₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hR₁_C
            obtain ⟨prefR₁, hsplitR₁⟩ := eq_append_cons_of_findGateSuffix hfR₁
            have ht_tail : exclTreeOfRef C.isExclGate (R₁ :: restR₁) (.gate R₁.id) =
                some (ids₁, lvs₁, c₁) := by
              have haux : ∀ (p : List (GateNode n)), GatesWF (p ++ R₁ :: restR₁) →
                  exclTreeOfRef C.isExclGate (p ++ R₁ :: restR₁) (.gate R₁.id) =
                    exclTreeOfRef C.isExclGate (R₁ :: restR₁) (.gate R₁.id) := by
                intro p; induction p with
                | nil => intro _; rfl
                | cons u p' ih =>
                    intro hwf_p; obtain ⟨hu_not, _, hrest_p⟩ := hwf_p
                    have hne : R₁.id ≠ u.id := fun hc =>
                      hu_not (mem_gateIds_iff.mpr ⟨R₁, List.mem_append_right _ (List.mem_cons_self ..), hc⟩)
                    dsimp [exclTreeOfRef]; rw [ite_neg_eq hne]; exact ih hrest_p
              rw [← haux prefR₁ (hsplitR₁ ▸ hWF.1), ← hsplitR₁, hR₁_id]
              exact ht1
            dsimp [exclTreeOfRef] at ht_tail; rw [ite_pos_eq rfl] at ht_tail
            by_cases hexR : C.isExclGate R₁.id = true
            · rw [ite_pos_eq hexR] at ht_tail
              cases hcl : classifyGate R₁ with
              | collapsible _ => rw [hcl] at ht_tail; simp at ht_tail
              | and2 _ _ _ _ _ => rw [hcl] at ht_tail; simp at ht_tail
              | xor2 q₁ q₂ cq =>
                  rw [hcl] at ht_tail; dsimp only at ht_tail
                  cases hq1 : exclTreeOfRef C.isExclGate restR₁ q₁ with
                  | none => rw [hq1] at ht_tail; simp at ht_tail
                  | some p1 =>
                      rcases p1 with ⟨s₁, l₁, d₁⟩; rw [hq1] at ht_tail
                      cases hq2 : exclTreeOfRef C.isExclGate restR₁ q₂ with
                      | none => rw [hq2] at ht_tail; simp at ht_tail
                      | some p2 =>
                          rcases p2 with ⟨s₂, l₂, d₂⟩; rw [hq2] at ht_tail; dsimp only at ht_tail
                          by_cases hd : Disjoint s₁ s₂
                          · rw [ite_pos_eq hd] at ht_tail
                            simp only [Option.some.injEq, Prod.mk.injEq] at ht_tail
                            rcases ht_tail with ⟨rfl, _, _⟩
                            exact hnr (hR₁_id ▸ Finset.mem_insert_self _ _)
                          · rw [ite_neg_eq hd] at ht_tail; simp at ht_tail
            · rw [ite_neg_eq hexR] at ht_tail; simp at ht_tail
          have hids1_sing : ids₁ = {root₁} :=
            Finset.card_eq_one.mp hids1_eq1 |>.elim fun z hz => by
              have hrz : root₁ = z := Finset.mem_singleton.mp (hz ▸ hroot1_in1)
              rwa [hrz]
          have hBid_eq : B.id = root₁ := Finset.mem_singleton.mp (hids1_sing ▸ hB_in1)
          have hexB_true : C.isExclGate B.id = true := hex1 B.id hB_in1
          have hA_reads_B : 1 ≤ A.reads (.gate B.id) := by
            rw [hBid_eq, handA.reads_eq (.gate root₁)]; simp
          have h0 := C.no_shared_input_of_isExclGate hWF hnorm hB_mem hA_mem hexB_true hA_reads_B hB_reads_xj
          omega
        -- `B` survives in `D₂_hi` with a `.const` wire!
        have hB_in_D2 : ∃ B₂ ∈ D₂_hi.gates, B₂.id = B.id ∧ hasConstInput B₂ ∧
            B₂ = (B.substVar xj (.const bA)).substGate A.id (.const cA) := by
          let B₁ := B.substVar xj (.const bA)
          have hB₁_mem_sub : B₁ ∈ (C.substAffine ⟨xj, ∅, bA⟩).gates := by
            rw [(substBit_props hWF hnorm xj bA).2.1]
            exact List.mem_map_of_mem hB_mem
          have hB₁_mem : B₁ ∈ C₁_hi.gates := hC₁_hi_eq.symm ▸ hB₁_mem_sub
          have hB₁_const : hasConstInput B₁ :=
            (substBit_props hWF hnorm xj bA).2.2.2.2.2.2.2.2.1 B₁ hB₁_mem_sub
              (by simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
                    decide_eq_true_eq]
                  exact ⟨B, ⟨hB_mem, hB_reads_xj⟩, rfl⟩)
          let B₂ := B₁.substGate A.id (.const cA)
          have hB₂_D1 : B₂ ∈ D₁_hi.gates :=
            mem_foldGateList_of_ne (.const cA) hWF_C1_hi.1 hB₁_mem hB_ne_A
          have hB₂_D2 : B₂ ∈ D₂_hi.gates :=
            List.mem_filter.mpr ⟨hB₂_D1, decide_eq_true hB_not_ids1⟩
          exact ⟨B₂, hB₂_D2, rfl, hasConstInput_substGate A.id (.const cA) hB₁_const, rfl⟩
        obtain ⟨B₂, hB₂_mem, hB₂_id, hB₂_const, hB₂_def⟩ := hB_in_D2
        by_cases hB_in_K : B.id ∈ K
        · -- `B.id ∈ K` (`B` reads BOTH `.var xj` AND `.gate A.id`!):
          by_cases hdA_ge2 : 2 ≤ C.outdeg (.gate A.id)
          · -- `d_A ≥ 2`: `foldConstSet K D₂_hi` deletes `1 + 1 + d_A ≥ 4` gates at cost `≤ (1/5) d_A` -> `≥ 48/5 ≥ 47/5`!
            let D₃ := foldConstSet K D₂_hi
            have hfsp := foldConstSet_spec K D₂_hi hWF_D2 hK_sub_D2 hK_const hK_noChain
            have hfw := foldConstSet_weight_drop K D₂_hi hWF_D2 hK_sub_D2 hK_const hK_noChain
            refine ⟨D₃, hfsp.1, Finset.Subset.trans hfsp.2.2.1 hused_D2,
              fun x hsat => (hfsp.2.1 x).trans (heval_D2 x hsat), fun _ _ => ?_⟩
            have hlen_D3 : D₃.gates.length + (2 + C.outdeg (.gate A.id)) = C.gates.length := by
              have hl : D₃.gates.length + K.card = D₂_hi.gates.length := hfsp.2.2.2.1
              have hk : K.card = C.outdeg (.gate A.id) := hK_card
              omega
            have hgate_drop : (2 : ℝ) + (C.outdeg (.gate A.id) : ℝ) =
                (C.gates.length : ℝ) - (D₃.gates.length : ℝ) := by
              have hcast : (D₃.gates.length : ℝ) + (2 + (C.outdeg (.gate A.id) : ℝ)) =
                  (C.gates.length : ℝ) := by exact_mod_cast hlen_D3
              linarith
            have huns_le : ((unsafeConstGates K D₂_hi).card : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by
              rw [← hK_card]
              exact Nat.cast_le.mpr (Finset.card_le_card (unsafeConstGates_subset K D₂_hi))
            have hdA_r : (2 : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by exact_mod_cast hdA_ge2
            linarith
          · -- `d_A = 1` (`K = {B.id}`): BOTH wires of `B₂` are `.const`, so `B₂` folds to `.const cB`!
            have hB_reads_A : 1 ≤ B.reads (.gate A.id) := by
              simp only [K, B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
                decide_eq_true_eq] at hB_in_K
              obtain ⟨B', ⟨hB'_mem, hB'_r⟩, hB'_id⟩ := hB_in_K
              have heq := gate_eq_of_mem_wf hWF.1 hB_mem hB'_mem hB'_id.symm
              subst heq; exact hB'_r
            obtain ⟨qb1, nb1, qb2, nb2, hin1B, hin2B, hneB, hrawB⟩ :=
              C.gate_lit_inputs_of_norm hnorm hB_mem
            -- `{qb1, qb2} = {.var xj, .gate A.id}`, so both `B₂.in1` and `B₂.in2` are `.const`!
            have hB₂_both_const : ∃ u₁ u₂ : ZMod 2, B₂.in1 = .const u₁ ∧ B₂.in2 = .const u₂ := by
              have h1 := hrawB (.var xj)
              have h2 := hrawB (.gate A.id)
              have hqb1_cases : qb1 = .var xj ∨ qb1 = .gate A.id := by
                by_cases hx : qb1 = .var xj
                · exact Or.inl hx
                · by_cases ha : qb1 = .gate A.id
                  · exact Or.inr ha
                  · have hx2 : qb2 = .var xj := by
                      by_cases h : qb2 = .var xj; exact h; simp [hx, h] at h1; omega
                    have ha2 : qb2 = .gate A.id := by
                      by_cases h : qb2 = .gate A.id; exact h; simp [ha, h] at h2; omega
                    rw [hx2] at ha2; cases ha2
              have hqb2_cases : qb2 = .var xj ∨ qb2 = .gate A.id := by
                by_cases hx : qb2 = .var xj
                · exact Or.inl hx
                · by_cases ha : qb2 = .gate A.id
                  · exact Or.inr ha
                  · have hx1 : qb1 = .var xj := by
                      by_cases h : qb1 = .var xj; exact h; simp [h, hx] at h1; omega
                    have ha1 : qb1 = .gate A.id := by
                      by_cases h : qb1 = .gate A.id; exact h; simp [h, ha] at h2; omega
                    rw [hx1] at ha1; cases ha1
              have hc1 : ∃ u₁ : ZMod 2, B₂.in1 = .const u₁ := by
                rcases hqb1_cases with hq1 | hq1
                · exact ⟨bA + nb1, by simp [hB₂_def, GateNode.substVar, GateNode.substGate, hin1B,
                    hq1, Wire.substVar, Wire.substGate, Wire.addConst]⟩
                · exact ⟨cA + nb1, by simp [hB₂_def, GateNode.substVar, GateNode.substGate, hin1B,
                    hq1, Wire.substVar, Wire.substGate, Wire.addConst]⟩
              have hc2 : ∃ u₂ : ZMod 2, B₂.in2 = .const u₂ := by
                rcases hqb2_cases with hq2 | hq2
                · exact ⟨bA + nb2, by simp [hB₂_def, GateNode.substVar, GateNode.substGate, hin2B,
                    hq2, Wire.substVar, Wire.substGate, Wire.addConst]⟩
                · exact ⟨cA + nb2, by simp [hB₂_def, GateNode.substVar, GateNode.substGate, hin2B,
                    hq2, Wire.substVar, Wire.substGate, Wire.addConst]⟩
              obtain ⟨u₁, hu₁⟩ := hc1
              obtain ⟨u₂, hu₂⟩ := hc2
              exact ⟨u₁, u₂, hu₁, hu₂⟩
            obtain ⟨u₁, u₂, hB2_in1, hB2_in2⟩ := hB₂_both_const
            let cB : ZMod 2 := B₂.op u₁ u₂
            have hB2_eval_const : ∀ x : Fin n → ZMod 2,
                B2Dag.evalBase x D₂_hi.gates (.gate B.id) = cB := by
              intro x
              have hev := B2Dag.evalBase_eq_of_mem x hWF_D2.1 hB₂_mem
              rw [hB₂_id] at hev
              rw [hev]
              simp [GateNode.evalEnv, hB2_in1, hB2_in2, Wire.evalEnv, cB]
            -- Fold `B.id` to `.const cB` using `PreservesConsumersOf`!
            have hB_above : B.id ∈ aboveIds C A restA :=
              readersOf_gate_subset_aboveIds hWF hfA hB_in_K
            have hB_in_D2_ids : B.id ∈ gateIds D₂_hi.gates :=
              mem_gateIds_iff.mpr ⟨B₂, hB₂_mem, hB₂_id⟩
            let D₃ := D₂_hi.foldGate B.id (.const cB)
            obtain ⟨hWF_D3, hlen_D3, heval_D3_at⟩ :=
              D₂_hi.foldGate_const_wf_and_eval_at hWF_D2 hB_in_D2_ids cB
            have heval_D3 : ∀ x : Fin n → ZMod 2, (AffineEq.mk xj ∅ bA).Sat x →
                D₃.eval x = C.eval x :=
              fun x hsat => (heval_D3_at (hB2_eval_const x)).trans (heval_D2 x hsat)
            obtain ⟨gB, hgB_mem, hgB_id⟩ := mem_gateIds_iff.mp hB_in_D2_ids
            obtain ⟨rest_gB, hfgB⟩ := B2Dag.findGateSuffix_of_mem_wf hWF_D2.1 hgB_mem
            rw [hgB_id] at hfgB
            have hused_D3 : D₃.usedVars ⊆ C.usedVars \ {xj} :=
              Finset.Subset.trans
                (D₂_hi.foldGate_usedVars_subset hWF_D2 hfgB fun v hv => by simp [Wire.reads] at hv)
                hused_D2
            have hw_D2_D3 : 0 ≤ (Finset.univ.sum fun v => B2Dag.varWeight (D₂_hi.varDeg v)) -
                (Finset.univ.sum fun v => B2Dag.varWeight (D₃.varDeg v)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_nonneg fun v _ => ?_
              have ho := D₂_hi.foldGate_outdeg hWF_D2 (.const cB) hfgB (r := .var v)
                (by intro hc; cases hc)
              have hw0 : (Wire.const cB : Wire n).reads (.var v) = 0 := rfl
              rw [hw0, Nat.mul_zero, add_zero] at ho
              change D₃.varDeg v + gB.reads (.var v) = D₂_hi.varDeg v at ho
              linarith [B2Dag.varWeight_mono (by omega : D₃.varDeg v ≤ D₂_hi.varDeg v)]
            by_cases houtB1 : C.out.reads (.gate B.id) = 1
            · -- `D₃.out = .const (cB + c_out)`, vacuous!
              obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt houtB1
              refine ⟨D₃, hWF_D3, hused_D3, heval_D3, fun _ ⟨gid, hrg⟩ => ?_⟩
              have hne_BA : (BaseRef.gate B.id : BaseRef n) ≠ .gate A.id := fun hc => by
                injection hc with hc'; exact hB_ne_A hc'
              have hout_D3 : D₃.out = .const (cB + c_out) := by
                change ((C₁_hi.out.substGate A.id (.const cA)).substGate B.id (.const cB)) = _
                rw [hC₁_hi_eq]
                have hne_AB : B.id ≠ A.id := hB_ne_A
                simp [B2Dag.substAffine, hout_eq, Finset.toList_empty, buildXorChain,
                  Wire.addConst, Wire.substVar, Wire.substGate, hne_AB]
              rw [hout_D3] at hrg; simp [Wire.reads] at hrg
            · -- `C.out.reads (.gate B.id) = 0`, so `B` has a consumer `F ∈ C.gates` (`1 ≤ F.reads (.gate B.id)`)!
              have houtB0 : C.out.reads (.gate B.id) = 0 := by
                have hle : C.out.reads (.gate B.id) ≤ 1 := by
                  cases C.out with
                  | const _ => simp [Wire.reads]
                  | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
                omega
              have hdB_pos : 1 ≤ C.outdeg (.gate B.id) := by
                have hal := C.gate_alive_of_norm hnorm hB_mem; omega
              have hne_rB : (C.readersOf (.gate B.id)).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                have hc := C.card_readersOf_eq_outdeg_of_norm hWF hnorm (.gate B.id)
                rw [hemp, Finset.card_empty] at hc; omega
              obtain ⟨fid, hfid⟩ := hne_rB
              obtain ⟨restB_C, hfB_C⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hB_mem
              have hfid_aboveB : fid ∈ aboveIds C B restB_C :=
                readersOf_gate_subset_aboveIds hWF hfB_C hfid
              -- Since `B.id ∈ aboveIds C A restA` and `1 ≤ F.reads (.gate B.id)`, `F.id ∈ aboveIds C A restA` and `F.id ≠ B.id`!
              simp only [B2Dag.readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
                decide_eq_true_eq] at hfid
              obtain ⟨F, ⟨hF_mem, hF_readsB⟩, rfl⟩ := hfid
              have hF_ne_B : F.id ≠ B.id := fun hc =>
                (Finset.mem_sdiff.mp hfid_aboveB).2 (hc ▸ Finset.mem_insert_self _ _)
              have hF_aboveA : F.id ∈ aboveIds C A restA := by
                refine Finset.mem_sdiff.mpr ⟨mem_gateIds_iff.mpr ⟨F, hF_mem, rfl⟩, ?_⟩
                intro hF_belowA
                have h0 := reads_aboveIds_zero_of_below hWF hfA hF_mem
                  (fun hab => (Finset.mem_sdiff.mp hab).2 hF_belowA) hB_above
                omega
              obtain ⟨F₂, hF₂_mem, hF₂_id, _, hF₂_reads⟩ :=
                hpres_D2.above_gates F hF_mem hF_aboveA
              have hF₂_readsB : 1 ≤ F₂.reads (.gate B.id) := by
                rw [hF₂_reads B.id hB_above]; exact hF_readsB
              have hF₂_ne_B : F₂.id ≠ B.id := by rw [hF₂_id]; exact hF_ne_B
              let F₃ := F₂.substGate B.id (.const cB)
              have hF₃_mem : F₃ ∈ D₃.gates :=
                mem_foldGateList_of_ne (.const cB) hWF_D2.1 hF₂_mem hF₂_ne_B
              have hF₃_const : hasConstInput F₃ := by
                dsimp [GateNode.reads] at hF₂_readsB
                have hwc : ∀ w : Wire n, 1 ≤ w.reads (.gate B.id) →
                    ∃ c' : ZMod 2, w.substGate B.id (.const cB) = .const c' := by
                  intro w hw
                  cases w with
                  | const _ => simp [Wire.reads] at hw
                  | lit src neg =>
                      cases src with
                      | var _ => simp [Wire.reads] at hw
                      | gate gid =>
                          have heq : gid = B.id := by
                            by_cases h : gid = B.id; exact h; simp [Wire.reads, h] at hw
                          subst heq
                          exact ⟨cB + neg, by simp [Wire.substGate, Wire.addConst]⟩
                by_cases hw1 : 1 ≤ F₂.in1.reads (.gate B.id)
                · obtain ⟨c', hc'⟩ := hwc F₂.in1 hw1; exact Or.inl ⟨c', hc'⟩
                · obtain ⟨c', hc'⟩ := hwc F₂.in2 (by omega); exact Or.inr ⟨c', hc'⟩
              let D₄ := D₃.foldGate F₃.id (collapseConstWire F₃)
              obtain ⟨hWF_D4, heval_D4, hused_D4, hlen_D4, hw_D3_D4, _⟩ :=
                foldGate_collapseConstWire_spec hWF_D3 hF₃_mem hF₃_const
              refine ⟨D₄, hWF_D4, Finset.Subset.trans hused_D4 hused_D3,
                fun x hsat => (heval_D4 x).trans (heval_D3 x hsat), fun _ _ => ?_⟩
              have hlen_tot : D₄.gates.length + 4 = C.gates.length := by
                change D₄.gates.length + 1 = D₃.gates.length at hlen_D4
                change D₃.gates.length + 1 = D₂_hi.gates.length at hlen_D3
                omega
              have hgate_drop : (4 : ℝ) = (C.gates.length : ℝ) - (D₄.gates.length : ℝ) := by
                have hcast : (D₄.gates.length : ℝ) + 4 = (C.gates.length : ℝ) := by
                  exact_mod_cast hlen_tot
                linarith
              linarith
        · -- `B.id ∉ K`: run `D₃ := foldConstSet K D₂_hi`, then fold surviving `B₃` via `foldGate_collapseConstWire_spec`!
          let D₃ := foldConstSet K D₂_hi
          have hfsp := foldConstSet_spec K D₂_hi hWF_D2 hK_sub_D2 hK_const hK_noChain
          have hfw := foldConstSet_weight_drop K D₂_hi hWF_D2 hK_sub_D2 hK_const hK_noChain
          obtain ⟨B₃, hB₃_mem, _, hB₃_const⟩ :=
            foldConstSet_preserves_constGate_outside K D₂_hi hWF_D2 hK_const hB_in_K
              ⟨B₂, hB₂_mem, hB₂_id, hB₂_const⟩
          let D₄ := D₃.foldGate B₃.id (collapseConstWire B₃)
          obtain ⟨hWF_D4, heval_D4, hused_D4, hlen_D4, hw_D3_D4, _⟩ :=
            foldGate_collapseConstWire_spec hfsp.1 hB₃_mem hB₃_const
          refine ⟨D₄, hWF_D4,
            Finset.Subset.trans hused_D4 (Finset.Subset.trans hfsp.2.2.1 hused_D2),
            fun x hsat => (heval_D4 x).trans ((hfsp.2.1 x).trans (heval_D2 x hsat)),
            fun _ _ => ?_⟩
          have hlen_tot : D₄.gates.length + (3 + C.outdeg (.gate A.id)) = C.gates.length := by
            have hl : D₃.gates.length + K.card = D₂_hi.gates.length := hfsp.2.2.2.1
            have hk : K.card = C.outdeg (.gate A.id) := hK_card
            change D₄.gates.length + 1 = D₃.gates.length at hlen_D4
            omega
          have hgate_drop : (3 : ℝ) + (C.outdeg (.gate A.id) : ℝ) =
              (C.gates.length : ℝ) - (D₄.gates.length : ℝ) := by
            have hcast : (D₄.gates.length : ℝ) + (3 + (C.outdeg (.gate A.id) : ℝ)) =
                (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
            linarith
          have huns_le : ((unsafeConstGates K D₂_hi).card : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by
            rw [← hK_card]
            exact Nat.cast_le.mpr (Finset.card_le_card (unsafeConstGates_subset K D₂_hi))
          have hdA_r : (1 : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by exact_mod_cast hdA_pos
          linarith
  obtain ⟨D_hi, hWF_hi, hused_hi, heval_hi, hdrop_hi⟩ := hhi_exist
  let Sbranch : ZMod 2 → NormState n := fun b =>
    if b = bA then NormState.ofDag D_hi hWF_hi
    else NormState.ofDag (D_lo b) (hlo_props b).1
  refine ⟨mkPlan1_ordered xj ∅ bA Sbranch ((47 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
  refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xj ∅ bA Sbranch ((47 : ℝ) / 5) ((40 : ℝ) / 5)
    hxj_used (Finset.empty_subset _)
    (fun b => ?_) (fun b x hsat => ?_)
    (by norm_num) (by norm_num) (by norm_num)
    (fun hnt_hi => ?_) (fun b hne => ?_)
  · dsimp [Sbranch]
    by_cases hb : b = bA
    · rw [ite_pos_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_hi
    · rw [ite_neg_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hlo_props b).2.1
  · dsimp [Sbranch]
    by_cases hb : b = bA
    · subst hb; rw [ite_pos_eq rfl]
      exact (NormState.ofDag_eval _ _ x).trans (heval_hi x hsat)
    · rw [ite_neg_eq hb]
      exact (NormState.ofDag_eval _ _ x).trans ((hlo_props b).2.2.1 x hsat)
  · dsimp [Sbranch] at hnt_hi ⊢
    rw [ite_pos_eq rfl] at hnt_hi ⊢
    exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt D_hi hWF_hi hdrop_hi hnt_hi
  · dsimp [Sbranch]
    rw [ite_neg_eq hne]
    exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (D_lo b) (hlo_props b).1
      fun hntD _ => (hlo_props b).2.2.2 hntD

/-- **Subcases 4.1 & 4.2 (`|I| ≥ 2` and `|J| ≥ 2`)**: `A` is an `AND`-gate fed by TWO internal
exclusive `1-xor` trees `r₁ = .gate root₁` and `r₂ = .gate root₂`. -/
private lemma case4_two_trees {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot2 : ¬ IsCase2 S.1)
    {A : GateNode n} (hA_mem : A ∈ S.1.gates)
    {root₁ root₂ : ℕ} {aA bA cA : ZMod 2}
    (handA : IsAnd2Gate A (.gate root₁) (.gate root₂) aA bA cA)
    {ids₁ ids₂ : Finset ℕ} {lvs₁ lvs₂ : List (Fin n)} {c₁ c₂ : ZMod 2}
    (ht1 : exclTreeOfRef S.1.isExclGate S.1.gates (.gate root₁) = some (ids₁, lvs₁, c₁))
    (ht2 : exclTreeOfRef S.1.isExclGate S.1.gates (.gate root₂) = some (ids₂, lvs₂, c₂)) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  rcases S with ⟨C, hWF, hnorm⟩
  change C.isNontrivial = true at hnt
  change ¬ IsCase2 C at hnot2
  change A ∈ C.gates at hA_mem
  change exclTreeOfRef C.isExclGate C.gates (.gate root₁) = some (ids₁, lvs₁, c₁) at ht1
  change exclTreeOfRef C.isExclGate C.gates (.gate root₂) = some (ids₂, lvs₂, c₂) at ht2
  have hdeg_le2 : ∀ v : Fin n, C.varDeg v ≤ 2 := by
    intro v; by_contra hgt; exact hnot2 ⟨v, by omega⟩
  obtain ⟨restA, hfA⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hA_mem
  obtain ⟨_, _, _, hvalA, hwfRestA, hA_not_rest, hsub_restA⟩ := findGateSuffix_some_props hWF.1 hfA
  obtain ⟨q₁, n₁, q₂, n₂, hin1A, hin2A, _, _⟩ := C.gate_lit_inputs_of_norm hnorm hA_mem
  have hroot1_rest : root₁ ∈ gateIds restA := by
    have h1 : 1 ≤ A.reads (.gate root₁) := by rw [handA.reads_eq]; simp
    by_contra hni; have h0 := GateNode.reads_gate_zero_of_valid hni hvalA; omega
  have hroot2_rest : root₂ ∈ gateIds restA := by
    have h1 : 1 ≤ A.reads (.gate root₂) := by rw [handA.reads_eq]; simp
    by_contra hni; have h0 := GateNode.reads_gate_zero_of_valid hni hvalA; omega
  have hroot1_C : root₁ ∈ gateIds C.gates := Finset.mem_of_mem_erase (hsub_restA hroot1_rest)
  have hroot2_C : root₂ ∈ gateIds C.gates := Finset.mem_of_mem_erase (hsub_restA hroot2_rest)
  have hr1_val_rest : (Wire.lit (.gate root₁ : BaseRef n) 0).Valid (gateIds restA) := hroot1_rest
  have hr2_val_rest : (Wire.lit (.gate root₂ : BaseRef n) 0).Valid (gateIds restA) := hroot2_rest
  have hr1_val_C : (Wire.lit (.gate root₁ : BaseRef n) 0).Valid (gateIds C.gates) := hroot1_C
  have ht1_rest : exclTreeOfRef C.isExclGate restA (.gate root₁) = some (ids₁, lvs₁, c₁) := by
    rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfA hr1_val_rest]; exact ht1
  have ht2_rest : exclTreeOfRef C.isExclGate restA (.gate root₂) = some (ids₂, lvs₂, c₂) := by
    rw [C.exclTreeOfRef_eq_global_of_findGateSuffix hWF hfA hr2_val_rest]; exact ht2
  have hdisj_12 : Disjoint ids₁ ids₂ :=
    C.disjoint_exclTreeOfRef hWF hfA (fun d => handA.reads_eq (.gate d)) ht1_rest ht2_rest
  obtain ⟨hids1_sub_rest, _, _, _, _, _⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestA hr1_val_rest ht1_rest
  obtain ⟨hids2_sub_rest, _, _, _, _, _⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestA hr2_val_rest ht2_rest
  have hA_not_ids1 : A.id ∉ ids₁ := fun hm => hA_not_rest (hids1_sub_rest hm)
  obtain ⟨_, hne1, hcard1⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hr1_val_C ht1
  have hI_pos_deg : ∀ v ∈ lvs₁.toFinset, 1 ≤ C.varDeg v := fun v hv =>
    pos_varDeg_of_mem_exclTree_input hWF hA_mem (by rw [handA.reads_eq]; simp) hr1_val_C ht1 hv
  -- Check whether `lvs₁.toFinset` has a 2-variable (`Subcase 4.2` / `4.1` with a 2-var) or all 1-variables (`Subcase 4.1`)!
  by_cases hex2_I : ∃ xi ∈ lvs₁.toFinset, C.varDeg xi = 2
  · obtain ⟨xi, hxi_I, hxi_deg2⟩ := hex2_I
    let J₁ := lvs₁.toFinset.erase xi
    let b_hi : ZMod 2 := aA + c₁
    let C_T : ZMod 2 → B2Dag n := fun b =>
      C.substExclTree (.gate root₁) ids₁ lvs₁ c₁ xi b
    -- Helper: in `C_T b`, `A` survives as `A_T` with `.gate root₁` replaced by `.const (b + c₁)`
    -- and `.gate root₂` preserved as `.lit (.gate root₂) _`!
    have hAT_collapse : ∀ b : ZMod 2,
        ∃ A_T ∈ (C_T b).gates, A_T.id = A.id ∧
          hasConstInput A_T ∧
          (b = b_hi → collapseConstWire A_T = .const cA) ∧
          (b ≠ b_hi → collapseConstWire A_T = .lit (.gate root₂) (bA + cA)) := by
      intro b
      obtain ⟨A_T, hAT_mem, hAT_id, hAT_op, _, hw_inst⟩ :=
        C.substExclTree_surviving_gate hWF hnorm hr1_val_C ht1 hxi_I b hA_mem hA_not_ids1
      have hw := hw_inst q₁ q₂ n₁ n₂ hin1A hin2A
      have hcw := collapseConstWire_of_isAnd2 handA hin1A hin2A (u := b + c₁) hAT_op hw.1 hw.2.1
      refine ⟨A_T, hAT_mem, hAT_id, hcw.1, ?_, ?_⟩
      · rintro rfl
        have hu : b_hi + c₁ = aA := by
          dsimp [b_hi]; rw [add_assoc, zmod2_add_self, add_zero]
        exact hcw.2.1 hu
      · intro hne_b
        have hu_ne : b + c₁ ≠ aA := by
          intro hc
          apply hne_b
          dsimp [b_hi]
          rw [← hc, add_assoc, zmod2_add_self, add_zero]
        refine hcw.2.2 hu_ne (fun hq1 => ?_) (fun hq2 => ?_)
        · have h := hw.2.2.1 (hq1 ▸ handA.ne_inputs.symm) (Or.inl (by rw [hq1]; intro hc; cases hc))
          rwa [hq1] at h
        · have h := hw.2.2.2 (hq2 ▸ handA.ne_inputs.symm) (Or.inl (by rw [hq2]; intro hc; cases hc))
          rwa [hq2] at h
    -- Non-trivializing branch (`b ≠ b_hi`): fold `A_T` to `.lit (.gate root₂) (bA + cA)` -> `2 + 6 = 8`!
    have hlo_exist : ∀ b : ZMod 2, b ≠ b_hi →
        ∃ D_lo : B2Dag n,
          D_lo.WF ∧
          D_lo.usedVars ⊆ C.usedVars \ {xi} ∧
          (∀ x : Fin n → ZMod 2, (AffineEq.mk xi J₁ b).Sat x → D_lo.eval x = C.eval x) ∧
          (D_lo.isNontrivial = true →
            (40 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D_lo.gates.length : ℝ)) +
              ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                (Finset.univ.sum fun v => B2Dag.varWeight (D_lo.varDeg v)))) := by
      intro b hne_b
      have hsp := C.substExclTree_spec hWF hnorm hnt hr1_val_C ht1 hxi_I (by omega) b
      obtain ⟨A_T, hAT_mem, hAT_id, hAT_const, _, hAT_lo⟩ := hAT_collapse b
      let D_lo := (C_T b).foldGate A_T.id (collapseConstWire A_T)
      obtain ⟨restAT, hfAT⟩ := B2Dag.findGateSuffix_of_mem_wf hsp.1.1 hAT_mem
      obtain ⟨_, _, _, hvalAT, _, _, _⟩ := findGateSuffix_some_props hsp.1.1 hfAT
      obtain ⟨hev_w, hval_w, hreads_w⟩ := collapseConstWire_spec hAT_const
      have hw_val : (collapseConstWire A_T).Valid (gateIds restAT) := hval_w hvalAT
      have hWF_lo : D_lo.WF := (C_T b).foldGate_wf hsp.1 hfAT hw_val
      have heval_lo : ∀ x : Fin n → ZMod 2, D_lo.eval x = (C_T b).eval x :=
        (C_T b).foldGate_eval hsp.1 hfAT hw_val fun x => (hev_w (B2Dag.evalBase x restAT)).symm
      have hused_lo : D_lo.usedVars ⊆ (C_T b).usedVars :=
        (C_T b).foldGate_usedVars_subset hsp.1 hfAT fun v hv => hreads_w (.var v) hv
      have hlen_lo : D_lo.gates.length + 1 = (C_T b).gates.length :=
        (C_T b).foldGate_gates_length hsp.1 (collapseConstWire A_T) hfAT
      refine ⟨D_lo, hWF_lo, Finset.Subset.trans hused_lo hsp.2.2.2.1,
        fun x hsat => (heval_lo x).trans (hsp.2.2.2.2.1 x hsat), fun _ => ?_⟩
      have hsp_g := hsp.2.2.2.2.2.2.2 ⟨root₁, rfl⟩
      have hsp_d2 := hsp_g.2.2.2 (by omega)
      have hlen_CT : (C_T b).gates.length + 1 = C.gates.length := hsp_d2.1
      have hlen_tot : D_lo.gates.length + 2 = C.gates.length := by omega
      have hgate_drop : (2 : ℝ) = (C.gates.length : ℝ) - (D_lo.gates.length : ℝ) := by
        have hcast : (D_lo.gates.length : ℝ) + 2 = (C.gates.length : ℝ) := by exact_mod_cast hlen_tot
        linarith
      -- `C_T b` has `varDeg xi = 0` and `varDeg v = C.varDeg v` for all `v ≠ xi`!
      have hCT_other : ∀ v : Fin n, v ≠ xi → (C_T b).varDeg v = C.varDeg v := by
        intro v hvne
        by_cases hJ2 : 2 ≤ J₁.card
        · exact hsp_d2.2.1 v hvne (Or.inl hJ2)
        · by_cases hvJ : v ∈ J₁
          · have hJ1 : J₁.card = 1 := by
              have h1 : 1 ≤ ids₁.card := hsp_g.1
              have h2 := Finset.card_erase_add_one hxi_I
              dsimp [J₁] at hJ2 ⊢
              omega
            have heq : (C_T _).varDeg v + 2 = C.varDeg v + C.varDeg xi := hsp_d2.2.2 v hvJ hJ1
            rw [hxi_deg2] at heq; omega
          · exact hsp_d2.2.1 v hvne (Or.inr hvJ)
      -- Folding `A_T` to `.lit (.gate root₂) (bA + cA)` adds `0` variable reads!
      have hDlo_le_CT : ∀ v : Fin n, D_lo.varDeg v ≤ (C_T b).varDeg v := by
        intro v
        have ho := (C_T b).foldGate_outdeg hsp.1 (collapseConstWire A_T) hfAT (r := .var v)
          (by intro hc; cases hc)
        have hw0 : (collapseConstWire A_T).reads (.var v) = 0 := by
          rw [hAT_lo hne_b]; rfl
        rw [hw0, Nat.mul_zero, add_zero] at ho
        change D_lo.varDeg v + A_T.reads (.var v) = (C_T b).varDeg v at ho
        omega
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xi)]
      have hxi0_CT : (C_T b).varDeg xi = 0 := hsp.2.2.2.2.2.1
      have hxi0_lo : D_lo.varDeg xi = 0 := by have := hDlo_le_CT xi; omega
      have h1 : B2Dag.varWeight (C.varDeg xi) - B2Dag.varWeight (D_lo.varDeg xi) = 6 := by
        rw [hxi_deg2, hxi0_lo]; simp [B2Dag.varWeight]
      have h2 : 0 ≤ ((Finset.univ.erase xi).sum fun v =>
          B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D_lo.varDeg v)) := by
        refine Finset.sum_nonneg fun v hv => ?_
        have hvne := (Finset.mem_erase.mp hv).1
        have hle : D_lo.varDeg v ≤ C.varDeg v := by
          rw [← hCT_other v hvne]; exact hDlo_le_CT v
        linarith [B2Dag.varWeight_mono hle]
      linarith
    -- Trivializing branch (`b = b_hi`): fold `A` to `.const cA`, prune `ids₂`, fold `K` -> `≥ 49/5 ≥ 47/5`!
    have hhi_exist :
        ∃ D_hi : B2Dag n,
          D_hi.WF ∧
          D_hi.usedVars ⊆ C.usedVars \ {xi} ∧
          (∀ x : Fin n → ZMod 2, (AffineEq.mk xi J₁ b_hi).Sat x → D_hi.eval x = C.eval x) ∧
          (D_hi.isNontrivial = true →
            (∃ gid : ℕ, D_hi.out.reads (.gate gid) = 1) →
            (47 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - (D_hi.gates.length : ℝ)) +
              ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
                (Finset.univ.sum fun v => B2Dag.varWeight (D_hi.varDeg v)))) := by
      have hsp := C.substExclTree_spec hWF hnorm hnt hr1_val_C ht1 hxi_I (by omega) b_hi
      obtain ⟨A_T, hAT_mem, hAT_id, hAT_const, hAT_hi, _⟩ := hAT_collapse b_hi
      have hopp := opposite_exclTree_dead_after_foldA hWF hnorm hnt hA_mem hfA
        (fun d => handA.reads_eq (.gate d)) hr1_val_rest hroot2_rest ht1 ht2
        hxi_I (by omega) b_hi cA
      let D₁ := (C_T b_hi).foldGate A.id (.const cA)
      let D₂ := D₁.pruneDeadSet ids₂
      have hA_in_CT : A.id ∈ gateIds (C_T b_hi).gates :=
        mem_gateIds_iff.mpr ⟨A_T, hAT_mem, hAT_id⟩
      obtain ⟨hWF_D1, hlen_D1, heval_D1_at⟩ :=
        (C_T b_hi).foldGate_const_wf_and_eval_at hsp.1 hA_in_CT cA
      have hAT_eval_cA : ∀ x : Fin n → ZMod 2,
          B2Dag.evalBase x (C_T b_hi).gates (.gate A.id) = cA := by
        intro x
        have hev := B2Dag.evalBase_eq_of_mem x hsp.1.1 hAT_mem
        rw [hAT_id] at hev; rw [hev]
        have hev_cw := (collapseConstWire_spec hAT_const).1 (B2Dag.evalBase x (C_T b_hi).gates)
        rw [hAT_hi rfl] at hev_cw
        dsimp [Wire.evalEnv] at hev_cw
        exact hev_cw
      have hWF_D2 : D₂.WF := D₁.pruneDeadSet_wf hWF_D1 hopp.2.2.1 hopp.2.2.2.1
      have heval_D2 : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi J₁ b_hi).Sat x →
          D₂.eval x = C.eval x := by
        intro x hsat
        rw [D₁.pruneDeadSet_eval hWF_D1 hopp.2.2.1 hopp.2.2.2.1 x,
          heval_D1_at (hAT_eval_cA x)]
        exact hsp.2.2.2.2.1 x hsat
      obtain ⟨gA, hgA_mem, hgA_id⟩ := mem_gateIds_iff.mp hA_in_CT
      obtain ⟨rest_gA, hfgA⟩ := B2Dag.findGateSuffix_of_mem_wf hsp.1.1 hgA_mem
      rw [hgA_id] at hfgA
      have hused_D2 : D₂.usedVars ⊆ C.usedVars \ {xi} :=
        Finset.Subset.trans (D₁.pruneDeadSet_usedVars_subset ids₂)
          (Finset.Subset.trans
            ((C_T b_hi).foldGate_usedVars_subset hsp.1 hfgA fun v hv => by simp [Wire.reads] at hv)
            hsp.2.2.2.1)
      have hsp_g := hsp.2.2.2.2.2.2.2 ⟨root₁, rfl⟩
      have hsp_d2 := hsp_g.2.2.2 (by omega)
      have hlen_D2 : D₂.gates.length + (2 + ids₂.card) = C.gates.length := by
        have hpr := D₁.pruneDeadSet_length hWF_D1 hopp.2.1
        have hlCT : (C_T b_hi).gates.length + 1 = C.gates.length := hsp_d2.1
        change D₂.gates.length + ids₂.card = D₁.gates.length at hpr
        change D₁.gates.length + 1 = (C_T b_hi).gates.length at hlen_D1
        omega
      have hCT_other : ∀ v : Fin n, v ≠ xi → (C_T b_hi).varDeg v = C.varDeg v := by
        intro v hvne
        by_cases hJ2 : 2 ≤ J₁.card
        · exact hsp_d2.2.1 v hvne (Or.inl hJ2)
        · by_cases hvJ : v ∈ J₁
          · have hJ1 : J₁.card = 1 := by
              have h1 : 1 ≤ ids₁.card := hsp_g.1
              have h2 := Finset.card_erase_add_one hxi_I
              dsimp [J₁] at hJ2 ⊢; omega
            have heq : (C_T _).varDeg v + 2 = C.varDeg v + C.varDeg xi := hsp_d2.2.2 v hvJ hJ1
            rw [hxi_deg2] at heq; omega
          · exact hsp_d2.2.1 v hvne (Or.inr hvJ)
      have hw_C_D2 :
          (6 : ℝ) ≤ (Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
            (Finset.univ.sum fun v => B2Dag.varWeight (D₂.varDeg v)) := by
        have hD2_le_CT : ∀ v : Fin n, D₂.varDeg v ≤ (C_T b_hi).varDeg v := by
          intro v
          have h1 : D₂.varDeg v ≤ D₁.varDeg v := D₁.pruneDeadSet_outdeg_le ids₂ (.var v)
          have ho := (C_T b_hi).foldGate_outdeg hsp.1 (.const cA) hfgA (r := .var v)
            (by intro hc; cases hc)
          have hw0 : (Wire.const cA : Wire n).reads (.var v) = 0 := rfl
          rw [hw0, Nat.mul_zero, add_zero] at ho
          change D₁.varDeg v + gA.reads (.var v) = (C_T b_hi).varDeg v at ho
          omega
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xi)]
        have hxi0 : D₂.varDeg xi = 0 := by
          have := hD2_le_CT xi; have h0 : (C_T b_hi).varDeg xi = 0 := hsp.2.2.2.2.2.1; omega
        have h1 : B2Dag.varWeight (C.varDeg xi) - B2Dag.varWeight (D₂.varDeg xi) = 6 := by
          rw [hxi_deg2, hxi0]; simp [B2Dag.varWeight]
        have h2 : 0 ≤ ((Finset.univ.erase xi).sum fun v =>
            B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight (D₂.varDeg v)) := by
          refine Finset.sum_nonneg fun v hv => ?_
          have hvne := (Finset.mem_erase.mp hv).1
          have hle : D₂.varDeg v ≤ C.varDeg v := by
            rw [← hCT_other v hvne]; exact hD2_le_CT v
          linarith [B2Dag.varWeight_mono hle]
        linarith
      by_cases houtA1 : C.out.reads (.gate A.id) = 1
      · obtain ⟨c_out, hout_eq⟩ := out_const_of_out_reads_one hWF hnorm hnt houtA1
        refine ⟨D₂, hWF_D2, hused_D2, heval_D2, fun _ ⟨gid, hrg⟩ => ?_⟩
        -- `C_T b_hi` preserves `C.out.reads (.gate A.id)` — in fact `C.out = .lit (.gate A.id) c_out`
        -- becomes `.lit (.gate A.id) c_out` in `C_T b_hi` (`A.id ∉ ids₁`) and `.const (cA + c_out)` in `D₂`!
        have hout_CT : (C_T b_hi).out = .lit (.gate A.id) c_out := by
          by_cases hd1 : C.varDeg xi = 1
          · omega
          · dsimp [C_T, B2Dag.substExclTree]
            rw [ite_neg_eq hd1]
            dsimp [B2Dag.pruneDeadSet, B2Dag.foldGate, B2Dag.substAffine]
            have hne1 : A.id ≠ root₁ := fun hc => by
              -- `root₁ ∈ ids₁`, `A.id ∉ ids₁`
              have hA_ne_r1 : (BaseRef.gate root₁ : BaseRef n) ≠ .gate A.id := fun h => by
                injection h with h'; exact hA_not_rest (h' ▸ hroot1_rest)
              exact hA_ne_r1 (hc ▸ rfl)
            rw [hout_eq]
            simp [Wire.substVar, Wire.substGate, hne1]
        have hout_D2 : D₂.out = .const (cA + c_out) := by
          change ((C_T b_hi).out.substGate A.id (.const cA)) = _
          rw [hout_CT]; simp [Wire.substGate, Wire.addConst]
        rw [hout_D2] at hrg; simp [Wire.reads] at hrg
      · have houtA0 : C.out.reads (.gate A.id) = 0 := by
          have hle : C.out.reads (.gate A.id) ≤ 1 := by
            cases C.out with
            | const _ => simp [Wire.reads]
            | lit _ _ => dsimp [Wire.reads]; split_ifs <;> omega
          omega
        have hdA_pos : 1 ≤ C.outdeg (.gate A.id) := by
          have hal := C.gate_alive_of_norm hnorm hA_mem; omega
        have hpres : PreservesConsumersOf C A restA true D₂ :=
          ((preservesConsumersOf_substExclTree hWF hnorm hnt hfA hr1_val_rest ht1 hxi_I
            (by omega) b_hi).foldGate_target_const cA).pruneDeadSet_below
            hopp.2.2.2.2 (fun hf => by cases hf) hWF_D2
        let K := C.readersOf (.gate A.id)
        obtain ⟨hK_card, hK_sub_D2, hK_const, hK_noChain⟩ :=
          readersOf_ready_of_preserves hWF hnorm hfA hpres
        let D₃ := foldConstSet K D₂
        have hfsp := foldConstSet_spec K D₂ hWF_D2 hK_sub_D2 hK_const hK_noChain
        have hfw := foldConstSet_weight_drop K D₂ hWF_D2 hK_sub_D2 hK_const hK_noChain
        refine ⟨D₃, hfsp.1, Finset.Subset.trans hfsp.2.2.1 hused_D2,
          fun x hsat => (hfsp.2.1 x).trans (heval_D2 x hsat), fun _ _ => ?_⟩
        have hlen_D3 : D₃.gates.length + (2 + ids₂.card + C.outdeg (.gate A.id)) = C.gates.length := by
          have hl : D₃.gates.length + K.card = D₂.gates.length := hfsp.2.2.2.1
          have hk : K.card = C.outdeg (.gate A.id) := hK_card
          omega
        have hgate_drop : (2 : ℝ) + (ids₂.card : ℝ) + (C.outdeg (.gate A.id) : ℝ) =
            (C.gates.length : ℝ) - (D₃.gates.length : ℝ) := by
          have hcast : (D₃.gates.length : ℝ) + (2 + (ids₂.card : ℝ) + (C.outdeg (.gate A.id) : ℝ)) =
              (C.gates.length : ℝ) := by exact_mod_cast hlen_D3
          linarith
        have huns_le : ((unsafeConstGates K D₂).card : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by
          rw [← hK_card]
          exact Nat.cast_le.mpr (Finset.card_le_card (unsafeConstGates_subset K D₂))
        have hids2_r : (1 : ℝ) ≤ (ids₂.card : ℝ) := by exact_mod_cast hopp.1
        have hdA_r : (1 : ℝ) ≤ (C.outdeg (.gate A.id) : ℝ) := by exact_mod_cast hdA_pos
        linarith
    obtain ⟨D_hi, hWF_hi, hused_hi, heval_hi, hdrop_hi⟩ := hhi_exist
    have hsp0 := C.substExclTree_spec hWF hnorm hnt hr1_val_C ht1 hxi_I (by omega) b_hi
    let Sbranch : ZMod 2 → NormState n := fun b =>
      if hb : b = b_hi then NormState.ofDag D_hi hWF_hi
      else NormState.ofDag (hlo_exist b hb).choose (hlo_exist b hb).choose_spec.1
    refine ⟨mkPlan1_ordered xi J₁ b_hi Sbranch ((47 : ℝ) / 5) ((40 : ℝ) / 5), ?_⟩
    refine mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ xi J₁ b_hi Sbranch ((47 : ℝ) / 5) ((40 : ℝ) / 5)
      hsp0.2.1 hsp0.2.2.1
      (fun b => ?_) (fun b x hsat => ?_)
      (by norm_num) (by norm_num) (by norm_num)
      (fun hnt_hi => ?_) (fun b hne => ?_)
    · dsimp [Sbranch]
      by_cases hb : b = b_hi
      · rw [dite_pos_eq hb]; exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _) hused_hi
      · rw [dite_neg_eq hb]
        exact Finset.Subset.trans (NormState.ofDag_vars_subset _ _)
          (hlo_exist b hb).choose_spec.2.1
    · dsimp [Sbranch]
      by_cases hb : b = b_hi
      · subst hb; rw [dite_pos_eq rfl]
        exact (NormState.ofDag_eval _ _ x).trans (heval_hi x hsat)
      · rw [dite_neg_eq hb]
        exact (NormState.ofDag_eval _ _ x).trans ((hlo_exist b hb).choose_spec.2.2.1 x hsat)
    · dsimp [Sbranch] at hnt_hi ⊢
      rw [dite_pos_eq rfl] at hnt_hi ⊢
      exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt D_hi hWF_hi hdrop_hi hnt_hi
    · dsimp [Sbranch]; rw [dite_neg_eq hne]
      exact normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (hlo_exist b hne).choose
        (hlo_exist b hne).choose_spec.1 fun hntD _ => (hlo_exist b hne).choose_spec.2.2.2 hntD
  · -- **All `v ∈ lvs₁.toFinset` have `C.varDeg v = 1`!**
    have hI_deg1 : ∀ v ∈ lvs₁.toFinset, C.varDeg v = 1 := by
      intro v hv
      have h1 := hI_pos_deg v hv
      have h2 := hdeg_le2 v
      have hne2 : C.varDeg v ≠ 2 := fun h => hex2_I ⟨v, hv, h⟩
      omega
    let j : Fin n := lvs₁.head hne1
    have hj_I : j ∈ lvs₁.toFinset := List.mem_toFinset.mpr (List.head_mem hne1)
    let J₁ := lvs₁.toFinset.erase j
    -- Since `r₁ = .gate root₁`, `1 ≤ ids₁.card`, so `lvs₁.toFinset.card = ids₁.card + 1 ≥ 2`, hence `J₁.Nonempty`!
    have hJ1_ne : J₁.Nonempty := by
      have hsp0 := C.substExclTree_spec hWF hnorm hnt hr1_val_C ht1 hj_I (hI_pos_deg j hj_I) 0
      have h1 : 1 ≤ ids₁.card := (hsp0.2.2.2.2.2.2.2 ⟨root₁, rfl⟩).1
      have h2 : J₁.card + 1 = lvs₁.toFinset.card := Finset.card_erase_add_one hj_I
      exact Finset.card_pos.mp (by omega)
    obtain ⟨j', hj'_J1⟩ := hJ1_ne
    obtain ⟨hj'_ne_j, hj'_I⟩ := Finset.mem_erase.mp hj'_J1
    let C_T : ZMod 2 → B2Dag n := fun b =>
      C.substExclTree (.gate root₁) ids₁ lvs₁ c₁ j b
    -- In BOTH branches `b ∈ {0, 1}`, `C_T b` ALREADY deletes `ids₁.card ≥ 1` gates and disconnects BOTH `j` and `j'` (`+58/5 = 11.6`), giving `1 + 58/5 = 63/5 = 12.6 ≥ 43/5` without even folding `A`!
    have hCT_props : ∀ b : ZMod 2,
        (C_T b).WF ∧
        (C_T b).usedVars ⊆ C.usedVars \ {j} ∧
        (∀ x : Fin n → ZMod 2, (AffineEq.mk j J₁ b).Sat x → (C_T b).eval x = C.eval x) ∧
        ((C_T b).isNontrivial = true →
          (43 : ℝ) / 5 ≤ ((C.gates.length : ℝ) - ((C_T b).gates.length : ℝ)) +
            ((Finset.univ.sum fun v => B2Dag.varWeight (C.varDeg v)) -
              (Finset.univ.sum fun v => B2Dag.varWeight ((C_T b).varDeg v)))) := by
      intro b
      have hsp := C.substExclTree_spec hWF hnorm hnt hr1_val_C ht1 hj_I (hI_pos_deg j hj_I) b
      have hsp_g := hsp.2.2.2.2.2.2.2 ⟨root₁, rfl⟩
      have hsp_d1 := hsp_g.2.2.1 (hI_deg1 j hj_I)
      refine ⟨hsp.1, hsp.2.2.2.1, hsp.2.2.2.2.1, fun _ => ?_⟩
      have hlen_le : (C_T b).gates.length + 1 ≤ C.gates.length := hsp_g.2.1
      have hgate_drop : (1 : ℝ) ≤ (C.gates.length : ℝ) - ((C_T b).gates.length : ℝ) := by
        have hcast : ((C_T b).gates.length : ℝ) + 1 ≤ (C.gates.length : ℝ) := by
          exact_mod_cast hlen_le
        linarith
      have hj0 : (C_T b).varDeg j = 0 := hsp.2.2.2.2.2.1
      have hj'0 : (C_T b).varDeg j' = 0 := by
        have h : (C_T b).varDeg j' + 1 = C.varDeg j' := hsp_d1.2.1 j' hj'_J1
        rw [hI_deg1 j' hj'_I] at h; omega
      let Q : Finset (Fin n) := {j, j'}
      have hQ_sub : Q ⊆ Finset.univ := Finset.subset_univ Q
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hQ_sub]
      have hrest_nn : 0 ≤ ((Finset.univ \ Q).sum fun v =>
          B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_T b).varDeg v)) := by
        refine Finset.sum_nonneg fun v _ => ?_
        by_cases hvI : v ∈ lvs₁.toFinset
        · by_cases hvj : v = j
          · subst hvj; rw [hI_deg1 j hvI, hj0]; simp [B2Dag.varWeight]; norm_num
          · have hvJ : v ∈ J₁ := Finset.mem_erase.mpr ⟨hvj, hvI⟩
            have h : (C_T b).varDeg v + 1 = C.varDeg v := hsp_d1.2.1 v hvJ
            rw [hI_deg1 v hvI] at h
            have h0 : (C_T b).varDeg v = 0 := by omega
            rw [hI_deg1 v hvI, h0]; simp [B2Dag.varWeight]; norm_num
        · rw [hsp_d1.2.2 v hvI, sub_self]
      have hQ_sum : (Q.sum fun v =>
          B2Dag.varWeight (C.varDeg v) - B2Dag.varWeight ((C_T b).varDeg v)) = (58 : ℝ) / 5 := by
        dsimp [Q]
        rw [Finset.sum_pair hj'_ne_j.symm, hI_deg1 j hj_I, hI_deg1 j' hj'_I, hj0, hj'0]
        simp [B2Dag.varWeight]; norm_num
      linarith
    have hsp0 := C.substExclTree_spec hWF hnorm hnt hr1_val_C ht1 hj_I (hI_pos_deg j hj_I) 0
    let Sbranch : ZMod 2 → NormState n := fun b =>
      NormState.ofDag (C_T b) (hCT_props b).1
    refine ⟨mkPlan1_ordered j J₁ 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5), ?_⟩
    exact mkPlan1_ordered_valid ⟨C, hWF, hnorm⟩ j J₁ 0 Sbranch ((43 : ℝ) / 5) ((43 : ℝ) / 5)
      hsp0.2.1 hsp0.2.2.1
      (fun b => Finset.Subset.trans (NormState.ofDag_vars_subset _ _) (hCT_props b).2.1)
      (fun b x hsat => (NormState.ofDag_eval _ _ x).trans ((hCT_props b).2.2.1 x hsat))
      (by norm_num) (by norm_num) (by norm_num)
      (normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (C_T 0) (hCT_props 0).1
        fun hntD _ => (hCT_props 0).2.2.2 hntD)
      (fun b _ => normState_mu_drop_of_dag ⟨C, hWF, hnorm⟩ hnt (C_T b) (hCT_props b).1
        fun hntD _ => (hCT_props b).2.2.2 hntD)

/-- Asymmetric `Case 4` dispatcher assuming `2 ≤ lvs₁.toFinset.card`. -/
private lemma case4_of_left_ge2 {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot1 : ¬ IsCase1 S.1)
    (hnot2 : ¬ IsCase2 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A : GateNode n} (hA_mem : A ∈ S.1.gates)
    {r₁ r₂ : BaseRef n} {aA bA cA : ZMod 2}
    (handA : IsAnd2Gate A r₁ r₂ aA bA cA)
    {ids₁ ids₂ : Finset ℕ} {lvs₁ lvs₂ : List (Fin n)} {c₁ c₂ : ZMod 2}
    (ht1 : exclTreeOfRef S.1.isExclGate S.1.gates r₁ = some (ids₁, lvs₁, c₁))
    (ht2 : exclTreeOfRef S.1.isExclGate S.1.gates r₂ = some (ids₂, lvs₂, c₂))
    (hcard1_ge2 : 2 ≤ lvs₁.toFinset.card) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  cases hr2 : r₂ with
  | var xj =>
      rw [hr2] at handA
      exact case4_tree_var S hnt hnot0 hnot1 hnot2 hnot3 hA_mem handA ht1 hcard1_ge2
  | gate root₂ =>
      cases hr1 : r₁ with
      | var u =>
          cases hgs : S.1.gates with
          | nil => rw [hgs] at hA_mem; cases hA_mem
          | cons _ _ =>
              rw [hr1, hgs] at ht1
              simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht1
              rcases ht1 with ⟨_, hlv, _⟩
              rw [← hlv] at hcard1_ge2; simp at hcard1_ge2
      | gate root₁ =>
          rw [hr1, hr2] at handA
          rw [hr1] at ht1
          rw [hr2] at ht2
          exact case4_two_trees S hnt hnot2 hA_mem handA ht1 ht2

/-- **Case 4 (`max(|I|, |J|) ≥ 2`)**: certified pure-affine `8.6`-gain `SplitPlan` for any
`AND`-gate `A` fed by two `T_{1-⊕}` trees `(r₁, r₂)` with `2 ≤ max |I| |J|`. -/
theorem case4_plan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true)
    (hnot0 : ¬ IsCase0 S.1) (hnot1 : ¬ IsCase1 S.1)
    (hnot2 : ¬ IsCase2 S.1) (hnot3 : ¬ IsCase3 S.1)
    {A : GateNode n} (hA_mem : A ∈ S.1.gates)
    {r₁ r₂ : BaseRef n} {aA bA cA : ZMod 2}
    (handA : IsAnd2Gate A r₁ r₂ aA bA cA)
    {ids₁ ids₂ : Finset ℕ} {lvs₁ lvs₂ : List (Fin n)} {c₁ c₂ : ZMod 2}
    (ht1 : exclTreeOfRef S.1.isExclGate S.1.gates r₁ = some (ids₁, lvs₁, c₁))
    (ht2 : exclTreeOfRef S.1.isExclGate S.1.gates r₂ = some (ids₂, lvs₂, c₂))
    (hmax_ge2 : 2 ≤ max lvs₁.toFinset.card lvs₂.toFinset.card) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  by_cases h1 : 2 ≤ lvs₁.toFinset.card
  · exact case4_of_left_ge2 S hnt hnot0 hnot1 hnot2 hnot3 hA_mem handA ht1 ht2 h1
  · have h2 : 2 ≤ lvs₂.toFinset.card := by omega
    exact case4_of_left_ge2 S hnt hnot0 hnot1 hnot2 hnot3 hA_mem handA.symm ht2 ht1 h2

end TruthMines.Results.B2AffineCorrelation26n
