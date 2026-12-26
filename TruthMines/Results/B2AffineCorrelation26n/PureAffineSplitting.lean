module

public import TruthMines.Results.B2AffineCorrelation26n.Case5Part4

/-!
# Master Pure-Affine Splitting Engine & Proof of `Theorem 3AN` (`2.6n - o(n)`)

This file assembles the exhaustive case analysis (`Cases 0`–`5`) into the certified
`PureAffineEngine n (NormState n)` (`b2PureAffineEngine`) and connects it to `FullBinaryCircuit n`
via `ofFullBinaryCircuit`, proving both exported claims in `Statement.lean`:
1. `b2_pureAffine_subspace_partition_26n_holds : Claim.b2_pureAffine_subspace_partition_26n`
2. `b2_affineExtractor_correlation_bound_26n_holds : Claim.b2_affineExtractor_correlation_bound_26n`
-/

@[expose] public section

namespace TruthMines.Results.B2AffineCorrelation26n

open scoped BigOperators
open TruthMines.Results.PvsNPCircuitReductions

/-- In a canonically normalized `B2Dag`, any exclusive `1-XOR` tree input `r` with
`lvs.toFinset.card ≤ 1` has `ids = ∅` and therefore must be a primary variable `r = .var u`. -/
lemma ref_eq_var_of_exclTree_card_le_one {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    {r : BaseRef n} (hval : (Wire.lit r 0).Valid (gateIds C.gates))
    {ids : Finset ℕ} {lvs : List (Fin n)} {c : ZMod 2}
    (ht : exclTreeOfRef C.isExclGate C.gates r = some (ids, lvs, c))
    (hle1 : lvs.toFinset.card ≤ 1) :
    ∃ u : Fin n, r = .var u := by
  obtain ⟨_, hne_lvs, hcard⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hval ht
  have hids0 : ids = ∅ := Finset.card_eq_zero.mp (by omega)
  cases r with
  | var u => exact ⟨u, rfl⟩
  | gate rootId =>
      exfalso
      obtain ⟨_, _, _, _, hv_T, _⟩ := exclTreeOfRef_props C.isExclGate hWF.1 hval ht
      let v₀ : Fin n := lvs.head hne_lvs
      have hv₀_cnt : 1 ≤ lvs.count v₀ := List.count_pos_iff.mpr (List.head_mem hne_lvs)
      have hv₀_eq := hv_T v₀
      rw [hids0] at hv₀_eq
      have hfilt : C.gates.filter (fun g => decide (g.id ∈ (∅ : Finset ℕ))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g _; simp
      have hw0 : (Wire.lit (.gate rootId : BaseRef n) 0).reads (.var v₀) = 0 := rfl
      rw [hfilt, List.map_nil, List.sum_nil, hw0] at hv₀_eq
      omega

/-- Master pure-affine `8.6`-gain splitting theorem (`Lemma 3AN.2`) over `NormState n`. -/
theorem normState_splitPlan {n : ℕ} (S : NormState n) (hnt : S.nontrivialS = true) :
    ∃ P : SplitPlan n (NormState n),
      P.LocalValid NormState.evalS NormState.varsS S [] ∧
      P.QuantValid (fun T => T.nontrivialS = true) NormState.muS S := by
  by_cases hc0 : IsCase0 S.1
  · exact case0_plan S hnt hc0
  by_cases hc1 : IsCase1 S.1
  · exact case1_plan S hnt hc1
  by_cases hc2 : IsCase2 S.1
  · exact case2_plan S hnt hc1 hc2
  by_cases hc3 : IsCase3 S.1
  · exact case3_plan S hnt hc2 hc3
  obtain ⟨A, hA_mem, r₁, r₂, aA, bA, cA, hclA, hsome1, hsome2⟩ :=
    firstNonExclAndGate_of_not_case0_case3 S.2.1 S.2.2 hnt hc0 hc3
  have handA : IsAnd2Gate A r₁ r₂ aA bA cA := isAnd2Gate_of_classify hclA
  obtain ⟨⟨ids₁, lvs₁, c₁⟩, ht1⟩ := Option.isSome_iff_exists.mp hsome1
  obtain ⟨⟨ids₂, lvs₂, c₂⟩, ht2⟩ := Option.isSome_iff_exists.mp hsome2
  by_cases hmax : 2 ≤ max lvs₁.toFinset.card lvs₂.toFinset.card
  · exact case4_plan S hnt hc0 hc1 hc2 hc3 hA_mem handA ht1 ht2 hmax
  · obtain ⟨restA, hfA⟩ := B2Dag.findGateSuffix_of_mem_wf S.2.1.1 hA_mem
    obtain ⟨_, _, _, hvalA, _, _, hsub_restA⟩ := findGateSuffix_some_props S.2.1.1 hfA
    obtain ⟨q₁, _, q₂, _, hi1A, hi2A, _, hrawA⟩ := S.1.gate_lit_inputs_of_norm S.2.2 hA_mem
    have hsub_all : gateIds restA ⊆ gateIds S.1.gates :=
      Finset.Subset.trans hsub_restA (Finset.erase_subset _ _)
    have hr1_val : (Wire.lit r₁ 0).Valid (gateIds S.1.gates) := by
      have hr1 : 1 ≤ A.reads r₁ := by rw [handA.reads_eq r₁]; simp
      rw [hrawA r₁] at hr1
      by_cases h1 : q₁ = r₁
      · subst h1; have hv := hvalA.1; rw [hi1A] at hv; exact Wire.valid_mono hsub_all (Wire.valid_lit_zero hv)
      · have h2 : q₂ = r₁ := by by_contra hc; simp [h1, hc] at hr1
        subst h2; have hv := hvalA.2; rw [hi2A] at hv; exact Wire.valid_mono hsub_all (Wire.valid_lit_zero hv)
    have hr2_val : (Wire.lit r₂ 0).Valid (gateIds S.1.gates) := by
      have hr2 : 1 ≤ A.reads r₂ := by rw [handA.reads_eq r₂]; simp
      rw [hrawA r₂] at hr2
      by_cases h1 : q₁ = r₂
      · subst h1; have hv := hvalA.1; rw [hi1A] at hv; exact Wire.valid_mono hsub_all (Wire.valid_lit_zero hv)
      · have h2 : q₂ = r₂ := by by_contra hc; simp [h1, hc] at hr2
        subst h2; have hv := hvalA.2; rw [hi2A] at hv; exact Wire.valid_mono hsub_all (Wire.valid_lit_zero hv)
    have hle1_1 : lvs₁.toFinset.card ≤ 1 := by omega
    have hle1_2 : lvs₂.toFinset.card ≤ 1 := by omega
    obtain ⟨xi, rfl⟩ := ref_eq_var_of_exclTree_card_le_one S.2.1 S.2.2 hr1_val ht1 hle1_1
    obtain ⟨xj, rfl⟩ := ref_eq_var_of_exclTree_card_le_one S.2.1 S.2.2 hr2_val ht2 hle1_2
    exact case5_plan S hnt hc0 hc1 hc2 hc3 hA_mem handA

/-- Certified `PureAffineEngine` over `NormState n`. -/
noncomputable def b2PureAffineEngine (n : ℕ) : PureAffineEngine n (NormState n) where
  evalS := NormState.evalS
  varsS := NormState.varsS
  nontrivialS := NormState.nontrivialS
  muS := NormState.muS
  mu_nonneg := fun S hnt => by
    change 0 ≤ S.1.mu
    rw [B2Dag.mu_eq_of_nontrivial hnt]
    refine add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun v _ => ?_)
    rcases S.1.varDeg v with _ | _ | _ <;> norm_num [B2Dag.varWeight]
  trivialOut := fun S hnot_nt => by
    have hnil : S.1.gates = [] := by
      by_contra hne
      exact hnot_nt ((S.1.isNontrivial_iff).mpr hne)
    have hval : S.1.out.Valid (gateIds S.1.gates) := S.2.1.2
    rw [hnil] at hval
    cases hout : S.1.out with
    | const c =>
        exact TrivialSpec.const c fun x => by
          change S.1.out.evalEnv (B2Dag.evalBase x S.1.gates) = c
          rw [hout]; rfl
    | lit src neg =>
        cases src with
        | gate gid =>
            rw [hout] at hval
            exact False.elim (Finset.notMem_empty gid hval)
        | var i =>
            refine TrivialSpec.literal i neg ?_ fun x => ?_
            · change i ∈ S.1.usedVars
              simp only [B2Dag.usedVars, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hout]; simp [Wire.reads]
            · change S.1.out.evalEnv (B2Dag.evalBase x S.1.gates) = x i + neg
              rw [hout]; dsimp [Wire.evalEnv]; rw [B2Dag.evalBase_var]
  stepOracle := fun S hnt => (normState_splitPlan S hnt).choose
  stepOracle_spec := fun S hnt => (normState_splitPlan S hnt).choose_spec

/-- Proof of `Claim.b2_pureAffine_subspace_partition_26n` (`Lemma 3AN.3`). -/
theorem b2_pureAffine_subspace_partition_26n_holds :
    Claim.b2_pureAffine_subspace_partition_26n := by
  intro n k hk3 hkn Δ hΔ C hsize
  let D₀ := ofFullBinaryCircuit C
  have hWF₀ : D₀.WF := ofFullBinaryCircuit_wf C
  let S₀ : NormState n := NormState.ofDag D₀ hWF₀
  refine (b2PureAffineEngine n).run_partition hk3 hkn hΔ S₀ C.eval
    (fun x => (NormState.ofDag_eval D₀ hWF₀ x).trans (ofFullBinaryCircuit_eval C x))
    (fun _ => (NormState.ofDag_mu_le D₀ hWF₀).trans (ofFullBinaryCircuit_mu_le C hsize))

/-- Proof of `Claim.b2_affineExtractor_correlation_bound_26n` (`Theorem 3AN`). -/
theorem b2_affineExtractor_correlation_bound_26n_holds :
    Claim.b2_affineExtractor_correlation_bound_26n :=
  extractor_correlation_of_partition b2_pureAffine_subspace_partition_26n_holds

end TruthMines.Results.B2AffineCorrelation26n
