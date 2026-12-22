module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.PerfectCompletenessQPCP.UniformCompilerTM

/-!
# Constant-Query Non-Adaptive Simulation and Single-Copy Soundness Amplification for Perfect-Completeness Quantum PCPs

Addresses the perfect-completeness open question posed by Buhrman, Helsen, and Weggemans
(*Quantum* **9**, 1791 (2025), `arXiv:2403.04841v3`, Section 1.4, p. 9, *"Quantum PCPs with perfect
completeness"*):

> *"A major downside of our technique—leveraging the QPCP to local Hamiltonian quantum reduction—is
> that it fails to preserve perfect completeness, which is due to the Hamiltonian being learned only
> up to some small error. It is an open question whether other techniques can be used to obtain
> similar results in the perfect completeness setting, for example whether non-adaptive quantum PCPs
> can simulate adaptive ones when the number of quantum proof queries is only allowed to be
> constant."*

Buhrman–Helsen–Weggemans's Theorem 3 (pp. 30–31) applies to general `0 ≤ s < c ≤ 1`: it learns
the induced local Hamiltonian via Hadamard-test tomography (`Algorithm 1` / Theorem 1), degrading
`c = 1` to `2/3` due to additive estimation error `ϵ > 0` and failure probability `δ > 0`, and
applies parallel repetition across `R` tensor copies `ξ^{\otimes R}` (`Lemma 2`, `R · M` proof
qubits in total) so its `q' = O(q · 16^q / (c - s)^2)` queries are drawn uniformly from a subset of
index combinations across the `R`-copy `R · M`-qubit witness register (`Remark 3`, p. 31). (The separate
Marriott–Watrous strong-error-reduction question for general imperfect completeness `c < 1` in
Section 1.4 is outside our `c = 1` scope.)

Bypassing Hamiltonian tomography, `compileGateNonAdaptive` instantiates the fixed
verifier-independent templates `(selectTemplate, verifyTemplate)` over the exact universal gate set
`UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}` in polynomial time on a `Turing.FinTM2`
(`[∀ k, Fintype (tm.Γ k)]`) in the per-instance hardcoded-input model (`x ↦ V_x`, cf. BHW25
Remark 1):

1. **Stage 1 (`selectGates`, zero proof queries)**: runs `R` independent Bell-pair dummy trials,
   retaining all `R` sampled paths in `selPathWire` while reversibly deduplicating and `< M`-padding
   their union into `q' = min (R * q) M` distinct non-adaptive query indices (`ValidDistinctQueriesNA`,
   inducing an `x`-dependent query distribution).
2. **Stage 2 (`verifyGates`, `min (R * q) M` queries on a single `M`-qubit witness `ξ`)**:
   for each round `r < R`, runs `T` dummy workspace trials to compute the integer hit count `N_r`,
   executes `K = integerGroverSteps q T N_r` controlled Jordan reflections (for `N_r ≥ 1` and
   `0 ≤ λ ≤ B := min 1 (2^(q + 1) * N_r / T)`, `2 * T < 9 * 2^(q + 1) * N_r` yields `K = 0`
   directly, while `9 * 2^(q + 1) * N_r ≤ 2 * T` gives `K ≥ 1`, `B ≤ 2 / 9`, and squared amplified
   angle `φ^2 = ((2 K + 1) * arcsin √λ)^2 ≤ 242 / 100 = 2.42 < (π / 2)^2`), records rejection into
   `roundFlag[r]`, and coherently uncomputes the round simulation. Honest `c = 1` initial-subspace
   vectors satisfy `P_in *ᵥ v = v` and `(P_rej * U) *ᵥ v = 0`, so `(P_rej * U * W^K) *ᵥ v = 0` for
   all `K : ℕ` (`jordan_reflection_ker_zero`), yielding **exact perfect completeness `c' = 1`** and
   **exact single-copy witness restoration `outputWitnessState ξ = ξ`**. Under
   `(1 - s) * T ≥ 16 * 2^q * M^q` and universal NO-state soundness `s`, acceptance decays as
   `(1 - (1 - s) / (54 · 2^q))^R`, reaching any target soundness `s' > 0` in
   `R = max 1 ⌈(54 · 2^q / (1 - s)) log(1 / s')⌉₊` rounds and
   `q' = min (R * q) M ≤ R * q = O(q + (q · 2^q / (1 - s)) max(0, log(1 / s')))` non-adaptive
   queries (equivalently `O(q + (q · 2^q / (1 - s)) log(1 / s'))` for `0 < s' ≤ 1`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Constant Round Schedule and Explicit `Polynomial ℕ` Complexity Combinators -/

/-- Number of witness-preserving rounds required to drive soundness below `s' > 0` from
single-round rejection gap `(1 - s) / (54 · 2^q)` (depends **only** on `q, s, s'`, independent of
input length `n`, witness size `M`, and workspace size `w`). -/
noncomputable def amplificationRounds (q : ℕ) (s s' : ℝ) : ℕ :=
  max 1 ⌈(54 * (2 : ℝ) ^ q / (1 - s)) * Real.log (1 / s')⌉₊

/-- Number of dummy workspace trials `T = max 1 ⌈16 · 2^q · M^q / (1 - s)⌉` ensuring Chebyshev
two-sided path-frequency concentration across all paths with `Q(S) ≥ (1 - s) / (2 · 2^q · M^q)`. -/
noncomputable def requiredDummyTrials (M q : ℕ) (s : ℝ) : ℕ :=
  max 1 ⌈(16 * (2 : ℝ) ^ q * (M : ℝ) ^ q) / (1 - s)⌉₊

private lemma amplified_soundness_pow_le_target {q : ℕ} (hq : 1 ≤ q)
    {s s' : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hs'0 : 0 < s') :
    (1 - (1 - s) / (54 * (2 : ℝ) ^ q)) ^ amplificationRounds q s s' ≤ s' := by
  let R := amplificationRounds q s s'
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  set δ : ℝ := (1 - s) / (54 * (2 : ℝ) ^ q)
  have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
  have hdenom : (1 : ℝ) < 54 * (2 : ℝ) ^ q := by linarith
  have hδ_pos : 0 < δ := div_pos h1ms (by linarith)
  have hδ_lt1 : δ < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hbase_nonneg : 0 ≤ 1 - δ := by linarith
  have hstep_exp : 1 - δ ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ)
    linarith
  have hR_ge : ((54 * (2 : ℝ) ^ q / (1 - s)) * Real.log (1 / s')) ≤ (R : ℝ) := by
    have hceil : ⌈(54 * (2 : ℝ) ^ q / (1 - s)) * Real.log (1 / s')⌉₊ ≤ R :=
      le_max_right 1 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hRδ : Real.log (1 / s') ≤ (R : ℝ) * δ := by
    have hmul := mul_le_mul_of_nonneg_right hR_ge (le_of_lt hδ_pos)
    have hcancel : ((54 * (2 : ℝ) ^ q / (1 - s)) * Real.log (1 / s')) * δ =
        Real.log (1 / s') := by
      dsimp [δ]
      have hne1 : (1 - s) ≠ 0 := ne_of_gt h1ms
      have hne2 : (54 * (2 : ℝ) ^ q) ≠ 0 := ne_of_gt (by linarith)
      field_simp [hne1, hne2]
    linarith
  have hneg : -((R : ℝ) * δ) ≤ Real.log s' := by
    have hlog : Real.log (1 / s') = -Real.log s' := by
      rw [one_div, Real.log_inv]
    linarith
  calc
    (1 - δ) ^ R ≤ (Real.exp (-δ)) ^ R := pow_le_pow_left₀ hbase_nonneg hstep_exp R
    _ = Real.exp (-((R : ℝ) * δ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ Real.exp (Real.log s') := Real.exp_le_exp.mpr hneg
    _ = s' := Real.exp_log hs'0

/-- Explicit `Polynomial ℕ` upper bound on `compiledWorkspaceWidth M q w L R T` given polynomial
bounds `pM, pw, pL, pT` in input length `n`. -/
noncomputable def compiledWorkspacePoly (q R : ℕ)
    (pM pw pL pT : Polynomial ℕ) : Polynomial ℕ :=
  let qMax := Polynomial.C (R * q)
  let C := qMax + pM
  let dum := Polynomial.C q * pL + (pL + Polynomial.C 1 + pw) + Polynomial.C (2 * q)
  let rsim := (pL + Polynomial.C 1 + pw) + Polynomial.C q * pL + Polynomial.C q + Polynomial.C 1
  let dscr := C * pL + C * C + C + (C + Polynomial.C 1) * (C + Polynomial.C 1) +
    C * qMax + (Polynomial.C 2 * pL + Polynomial.C 1) + (C + Polynomial.C 1)
  let vscr := pT + (pT + Polynomial.C 1) * (pT + Polynomial.C 1) + pT +
    (Polynomial.C 2 * (Polynomial.C q * pL) + Polynomial.C 1) + Polynomial.C 1 +
    ((pL + Polynomial.C 1 + pw + Polynomial.C q * pL) + Polynomial.C 1) +
    Polynomial.C 1 + Polynomial.C (R + 1)
  Polynomial.C 2 + Polynomial.C R * dum + dscr +
    (Polynomial.C R * pT) * dum + Polynomial.C R * rsim + vscr

lemma compiledWorkspaceWidth_le_poly_eval {M q w L R T n : ℕ}
    {pM pw pL pT : Polynomial ℕ}
    (hM : M ≤ pM.eval n) (hw : w ≤ pw.eval n) (hL : L ≤ pL.eval n) (hT : T ≤ pT.eval n) :
    compiledWorkspaceWidth M q w L R T ≤ (compiledWorkspacePoly q R pM pw pL pT).eval n := by
  have hmono := compiledWorkspaceWidth_mono (q := q) hM hw hL (le_refl R) hT
  refine le_trans hmono ?_
  have hq' : compiledQueryCount (pM.eval n) q R ≤ R * q := Nat.min_le_left _ _
  unfold compiledWorkspaceWidth verifyScratchWidth dedupScratchWidth roundSimWidth dummyTrialWidth
    dedupCandCount compiledWorkspacePoly
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  repeat first
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | exact hq' | exact le_refl _

/-- Explicit `Polynomial ℕ` matching `selectTemplatePolyBound`. -/
noncomputable def selectTemplatePoly (q R : ℕ) (pM pL : Polynomial ℕ) : Polynomial ℕ :=
  let C := Polynomial.C (R * q) + pM
  let dedupComp :=
    Polynomial.C R * (Polynomial.C q * pL) + pM * pL +
      C * (C * (Polynomial.C 12 * pL + Polynomial.C 3)) +
      C * (Polynomial.C 2 * (Polynomial.C 1 + C * Polynomial.C 3) + Polynomial.C 1) +
      (Polynomial.C 1 + C * ((C + Polynomial.C 1) * Polynomial.C 4)) +
      C * C
  Polynomial.C 2 +
    Polynomial.C R * (Polynomial.C (q * 2) + Polynomial.C q * (Polynomial.C 1 + pL)) +
    (Polynomial.C 2 * dedupComp + C * (C * pL))

lemma selectTemplatePolyBound_le_poly_eval {M q L R n : ℕ}
    {pM pL : Polynomial ℕ} (hM : M ≤ pM.eval n) (hL : L ≤ pL.eval n) :
    selectTemplatePolyBound M q L R ≤ (selectTemplatePoly q R pM pL).eval n := by
  refine le_trans (selectTemplatePolyBound_mono hM hL (le_refl R)) ?_
  unfold selectTemplatePolyBound selectTemplatePoly
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  exact le_refl _

/-- Explicit `Polynomial ℕ` matching `verifyTemplatePolyBound`. -/
noncomputable def verifyTemplatePoly (q R : ℕ)
    (pM pw pL pT : Polynomial ℕ) : Polynomial ℕ :=
  let qL := Polynomial.C q * pL
  let sched := pT * (Polynomial.C 12 * qL + Polynomial.C 3) +
    (Polynomial.C 1 + pT * ((pT + Polynomial.C 1) * Polynomial.C 4)) +
    (pT + Polynomial.C 1) * pT
  let route := Polynomial.C q *
    (pM * (Polynomial.C 2 * (Polynomial.C 12 * pL + Polynomial.C 3) + Polynomial.C 3))
  let pathSim := Polynomial.C q * (Polynomial.C 1 + pL) + Polynomial.C 1
  let rejPred := Polynomial.C 2 * (Polynomial.C 12 * qL + Polynomial.C 3) + Polynomial.C 3
  let reflRej := Polynomial.C 2 * rejPred + Polynomial.C 3
  let reflIn := Polynomial.C 2 *
    (Polynomial.C 1 + (pL + Polynomial.C 1 + pw + qL) * Polynomial.C 3) + Polynomial.C 4
  let jordan := Polynomial.C 2 * pathSim + reflRej + reflIn
  let recFlag := Polynomial.C 2 * rejPred + Polynomial.C 1
  let roundSim := Polynomial.C 2 * sched + Polynomial.C 2 * route +
    pT * jordan + Polynomial.C 2 * pathSim + recFlag
  let finOut := Polynomial.C 2 * (Polynomial.C 1 + Polynomial.C (R * 3)) + Polynomial.C 1
  Polynomial.C 2 +
    Polynomial.C R * (pT * (Polynomial.C (q * 2) + Polynomial.C q * (Polynomial.C 1 + pL))) +
    Polynomial.C R * roundSim + finOut

lemma verifyTemplatePolyBound_le_poly_eval {M q w L R T n : ℕ}
    {pM pw pL pT : Polynomial ℕ}
    (hM : M ≤ pM.eval n) (hw : w ≤ pw.eval n) (hL : L ≤ pL.eval n) (hT : T ≤ pT.eval n) :
    verifyTemplatePolyBound M q w L R T ≤ (verifyTemplatePoly q R pM pw pL pT).eval n := by
  refine le_trans (verifyTemplatePolyBound_mono hM hw hL (le_refl R) hT) ?_
  unfold verifyTemplatePolyBound verifyTemplatePoly
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  exact le_refl _

/-! ## 2. Concrete Gate-Level Non-Adaptive Compilation & Pointwise Error Reduction -/

/-- **Instance-Level Zero-Error `UnivGate` Non-Adaptive Compilation Theorem**:
For any `R ≥ 1`, `T ≥ 1`, and any duplicate-free `q`-query gate-level adaptive verifier
`D : GateAdaptiveVerifier q` over `UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}`, the
compiled non-adaptive verifier `D_NA := compileGateNonAdaptive R T D` over `UnivGate` satisfies:
1. **Unchanged single-copy proof & explicit polynomial circuit size**: `D_NA.M = D.M`,
   `D_NA.q' = min (R * q) D.M`, `D_NA.L' = D.L`,
   `D_NA.w' = compiledWorkspaceWidth D.M q D.w D.L R T`, and explicit `{+, *}`-polynomial
   elementary gate bounds on `D_NA.selectGates` and `D_NA.verifyGates`;
2. **Duplicate-free in-range simultaneous queries (Definition 4a)**:
   `ValidDistinctQueriesNA D_NA.toVerifier`;
3. **Exact perfect completeness (`c = 1`) and untouched single-copy witness restoration**:
   every `M`-qubit density matrix `ξ` with `D.toVerifier.acceptProb ξ = 1` satisfies
   `D_NA.toVerifier.acceptProbNA ξ = 1` and `D_NA.toVerifier.outputWitnessState ξ = ξ`;
4. **Pointwise single-state rejection lower bound**: for **every** `M`-qubit density matrix `ξ`
   (without assuming uniform soundness across all witnesses),
   `(D.toVerifier.rejectProb ξ - (8 * 2^q * D.M^q) / T) / (27 * 2^q) ≤ D_NA.toVerifier.rejectProbNA ξ`;
5. **Multi-round exponential soundness amplification**: whenever
   `16 * 2^q * D.M^q ≤ (1 - s) * T` and `D.toVerifier` accepts every `M`-qubit state with
   probability at most `s`, `D_NA.toVerifier.acceptProbNA ξ ≤ (1 - (1 - s) / (54 * 2^q)) ^ R`. -/
theorem compileGateNonAdaptive_simulation {q R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (D : GateAdaptiveVerifier q) (hvalid : ValidDistinctQueries D.toVerifier) :
    let D_NA := compileGateNonAdaptive R T D
    D_NA.M = D.M ∧
    D_NA.q' = min (R * q) D.M ∧
    D_NA.L' = D.L ∧
    D_NA.w' = compiledWorkspaceWidth D.M q D.w D.L R T ∧
    D_NA.selectGates.length ≤
      selectTemplatePolyBound D.M q D.L R * (1 + 7 * totalStageGates D) ∧
    D_NA.verifyGates.length ≤
      verifyTemplatePolyBound D.M q D.w D.L R T * (1 + 7 * totalStageGates D) ∧
    ValidDistinctQueriesNA D_NA.toVerifier ∧
    (∀ ξ : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ,
      IsDensityMatrix ξ → D.toVerifier.acceptProb ξ = 1 →
        D_NA.toVerifier.acceptProbNA ξ = 1 ∧
        D_NA.toVerifier.outputWitnessState ξ = ξ) ∧
    (∀ ξ : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ,
      IsDensityMatrix ξ →
        (D.toVerifier.rejectProb ξ - (8 * (2 : ℝ) ^ q * (D.M : ℝ) ^ q) / (T : ℝ)) /
          (27 * (2 : ℝ) ^ q) ≤
          D_NA.toVerifier.rejectProbNA ξ) ∧
    (∀ s : ℝ,
      16 * (2 : ℝ) ^ q * (D.M : ℝ) ^ q ≤ (1 - s) * (T : ℝ) →
      (∀ ρ : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ,
        IsDensityMatrix ρ → D.toVerifier.acceptProb ρ ≤ s) →
      ∀ ξ : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ,
        IsDensityMatrix ξ →
          D_NA.toVerifier.acceptProbNA ξ ≤
            (1 - (1 - s) / (54 * (2 : ℝ) ^ q)) ^ R) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_,
    validDistinctQueriesNA_compileGateNonAdaptive R T D hvalid, ?_, ?_, ?_⟩
  · exact le_trans (compileGateNonAdaptive_selectGates_length_le R T D)
      (Nat.mul_le_mul_right _ (length_selectTemplate_le D.M q D.w D.L R T))
  · exact le_trans (compileGateNonAdaptive_verifyGates_length_le R T D)
      (Nat.mul_le_mul_right _ (length_verifyTemplate_le D.M q D.w D.L R T))
  · intro ξ hξ hacc
    rw [compileGateNonAdaptive_acceptProbNA_eq R T D hvalid ξ,
      compileGateNonAdaptive_outputWitnessState_eq R T D hvalid ξ]
    exact compileNonAdaptive_completeness_and_restoration R T D.toVerifier hvalid hξ hacc
  · intro ξ hξ
    rw [compileGateNonAdaptive_rejectProbNA_eq R T D hvalid ξ]
    exact compileNonAdaptive_pointwise_reject_lower hR hT D.toVerifier hvalid hξ
  · intro s hT_bound hsound ξ hξ
    rw [compileGateNonAdaptive_acceptProbNA_eq R T D hvalid ξ]
    exact compileNonAdaptive_amplified_soundness R hT hT_bound D.toVerifier hvalid hsound hξ

/-! ## 3. Supporting Verifier-Independent Template Interface for Indexed Families -/

/-- **Supporting Verifier-Independent Template Interface for Indexed Families**:
For any promise problem `P : PromiseProblem X`, any constant adaptive query bound `q ≥ 1`, any
soundness `s ∈ [0, 1)`, and any target soundness `s' > 0`, instantiating the fixed computable
circuit templates `(selectTemplate, verifyTemplate)` via `compileNonAdaptive` compiles every
`q`-query adaptive verifier family `V` deciding `P` with perfect completeness `c = 1` and soundness
`s` into a non-adaptive verifier family making `min (amplificationRounds q s s' * q) (M x)` queries
to the unchanged `M x`-qubit witness with exact perfect completeness `c' = 1`, untouched witness
restoration `outputWitnessState ξ = ξ`, and soundness `s'`. -/
theorem qpcp_adaptive_perfect_completeness_to_nonadaptive_family
    {X : Type*} (P : PromiseProblem X)
    (M w L : X → ℕ) (q : ℕ) (hq : 1 ≤ q)
    {s s' : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hs'0 : 0 < s')
    (V : ∀ x : X, AdaptiveQPCPVerifier (M x) q (w x) (L x))
    (hdec : DecidesAdaptivePerfectCompleteness P M (fun _ => q) w L (fun _ => s) V) :
    let R := amplificationRounds q s s'
    let T : X → ℕ := fun x => requiredDummyTrials (M x) q s
    let w' : X → ℕ := fun x => compiledWorkspaceWidth (M x) q (w x) (L x) R (T x)
    let V_NA : ∀ x : X, NonAdaptiveQPCPVerifier (M x) (min (R * q) (M x)) (w' x) (L x) :=
      fun x => compileNonAdaptive R (T x) (V x)
    DecidesNonAdaptivePerfectCompleteness P M (fun x => min (R * q) (M x)) w' L
      (fun _ => s') V_NA ∧
    (∀ x : X,
      (selectTemplate (M x) q (w x) (L x) R (T x)).length ≤
        selectTemplatePolyBound (M x) q (L x) R ∧
      (verifyTemplate (M x) q (w x) (L x) R (T x)).length ≤
        verifyTemplatePolyBound (M x) q (w x) (L x) R (T x)) := by
  intro R T w' V_NA
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  have hpow := amplified_soundness_pow_le_target hq hs0 hs1 hs'0
  refine ⟨⟨fun x => validDistinctQueriesNA_compileNonAdaptive R (T x) (V x) (hdec.1 x), ?_, ?_⟩,
    fun x => ⟨length_selectTemplate_le _ _ _ _ _ _, length_verifyTemplate_le _ _ _ _ _ _⟩⟩
  · intro x hx
    rcases hdec.2.1 x hx with ⟨ξ, hξ_dm, hξ_acc⟩
    obtain ⟨h1, h2⟩ := compileNonAdaptive_completeness_and_restoration R (T x) (V x)
      (hdec.1 x) hξ_dm hξ_acc
    exact ⟨ξ, hξ_dm, h1, h2⟩
  · intro x hx ξ hξ_dm
    have hTx : 1 ≤ T x := le_max_left 1 _
    have hT_bound : 16 * (2 : ℝ) ^ q * (M x : ℝ) ^ q ≤ (1 - s) * (T x : ℝ) := by
      have hceil : ⌈(16 * (2 : ℝ) ^ q * (M x : ℝ) ^ q) / (1 - s)⌉₊ ≤ T x := le_max_right 1 _
      have hdiv : (16 * (2 : ℝ) ^ q * (M x : ℝ) ^ q) / (1 - s) ≤ (T x : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hmul := (div_le_iff₀ h1ms).mp hdiv
      linarith
    exact (compileNonAdaptive_amplified_soundness R hTx hT_bound (V x) (hdec.1 x)
      (hdec.2.2 x hx) hξ_dm).trans hpow

/-! ## 4. Uniform Non-Adaptive Simulation in the Per-Instance `UnivGate` Model -/

/-- **Constant-Query Uniform Non-Adaptive Simulation of Perfect-Completeness Adaptive Quantum PCPs**
(resolving the perfect-completeness adaptive-vs.-non-adaptive simulation question of Buhrman,
Helsen, and Weggemans, *Quantum* **9**, 1791 (2025), `arXiv:2403.04841v3`, Section 1.4, p. 9, in the
per-instance hardcoded-input `UnivGate` model `UniformAdaptiveQPCP1` / `UniformNonAdaptiveQPCP1`):

For every constant adaptive query count `q ≥ 1`, every soundness parameter `s ∈ [0, 1)`, every
target soundness `s' > 0`, and every bitstring promise problem `P : PromiseProblem (List Bool)`,
`UniformAdaptiveQPCP1 q (fun _ => s) P` is contained in
`UniformNonAdaptiveQPCP1 (amplificationRounds q s s' * q) (fun _ => s') P` — with zero-error
`UnivGate` synthesis, polynomial-time circuit generation via `FinStackTM2ComputableInPolyTime`,
explicit `Polynomial ℕ` register and gate bounds in `n = x.length`, exact perfect completeness
`c' = 1`, and untouched single-copy quantum witnesses (`outputWitnessState ξ = ξ`). -/
theorem uniform_adaptive_to_nonadaptive_perfect_completeness
    {q : ℕ} (hq : 1 ≤ q) {s s' : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hs'0 : 0 < s')
    {P : PromiseProblem (List Bool)}
    (hAdapt : UniformAdaptiveQPCP1 q (fun _ => s) P) :
    UniformNonAdaptiveQPCP1 (amplificationRounds q s s' * q) (fun _ => s') P := by
  rcases hAdapt with ⟨pM, pw, pL, pGates, gen, _hinjA, ⟨hGenTM⟩, hBounds, hValid, hYes, hNo⟩
  let R : ℕ := amplificationRounds q s s'
  have hR : 1 ≤ R := le_max_left 1 _
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  let C_T : ℕ := max 1 ⌈(16 * (2 : ℝ) ^ q) / (1 - s)⌉₊
  let pT : Polynomial ℕ := Polynomial.C C_T * (pM ^ q + Polynomial.C 1)
  let pw' : Polynomial ℕ := compiledWorkspacePoly q R pM pw pL pT
  let pGates' : Polynomial ℕ :=
    (selectTemplatePoly q R pM pL + verifyTemplatePoly q R pM pw pL pT) *
      (Polynomial.C 1 + Polynomial.C 7 * pGates)
  let genNA : List Bool → GateNonAdaptiveVerifier :=
    fun x => compileGateNonAdaptive R (pT.eval x.length) (gen x)
  have hTx_pos : ∀ x : List Bool, 1 ≤ pT.eval x.length := by
    intro x
    have hCT : 1 ≤ C_T := le_max_left 1 _
    dsimp [pT]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C]
    exact Nat.mul_pos hCT (Nat.succ_pos _)
  refine ⟨pM, pw', pL, pGates', genNA, encodeGateNonAdaptive_injective,
    ⟨composeUniformCompilerTM R pT gen hGenTM⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hMx, hwx, hLx, hGx⟩ := hBounds x
    have hsim := compileGateNonAdaptive_simulation hR (hTx_pos x) (gen x) (hValid x)
    refine ⟨Nat.min_le_left _ _, hMx,
      compiledWorkspaceWidth_le_poly_eval hMx hwx hLx (le_refl _), hLx, ?_⟩
    have hsel_le : (genNA x).selectGates.length ≤
        (selectTemplatePoly q R pM pL).eval x.length *
          (1 + 7 * pGates.eval x.length) :=
      le_trans hsim.2.2.2.2.1
        (Nat.mul_le_mul (selectTemplatePolyBound_le_poly_eval hMx hLx)
          (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hGx) 1))
    have hver_le : (genNA x).verifyGates.length ≤
        (verifyTemplatePoly q R pM pw pL pT).eval x.length *
          (1 + 7 * pGates.eval x.length) :=
      le_trans hsim.2.2.2.2.2.1
        (Nat.mul_le_mul (verifyTemplatePolyBound_le_poly_eval hMx hwx hLx (le_refl _))
          (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hGx) 1))
    dsimp only [pGates']
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    calc
      (genNA x).selectGates.length + (genNA x).verifyGates.length
          ≤ (selectTemplatePoly q R pM pL).eval x.length * (1 + 7 * pGates.eval x.length) +
            (verifyTemplatePoly q R pM pw pL pT).eval x.length *
              (1 + 7 * pGates.eval x.length) := Nat.add_le_add hsel_le hver_le
      _ = ((selectTemplatePoly q R pM pL).eval x.length +
            (verifyTemplatePoly q R pM pw pL pT).eval x.length) *
            (1 + 7 * pGates.eval x.length) := by ring
  · intro x
    exact (compileGateNonAdaptive_simulation hR (hTx_pos x) (gen x) (hValid x)).2.2.2.2.2.2.1
  · intro x hx
    rcases hYes x hx with ⟨ξ, hξ_dm, hξ_acc⟩
    have hsim := compileGateNonAdaptive_simulation hR (hTx_pos x) (gen x) (hValid x)
    obtain ⟨h1, h2⟩ := hsim.2.2.2.2.2.2.2.1 ξ hξ_dm hξ_acc
    exact ⟨ξ, hξ_dm, h1, h2⟩
  · intro x hx ξ hξ_dm
    obtain ⟨hMx, _, _, _⟩ := hBounds x
    have hsim := compileGateNonAdaptive_simulation hR (hTx_pos x) (gen x) (hValid x)
    let Mx_bound : ℕ := pM.eval x.length
    let Tx_val : ℕ := pT.eval x.length
    have hCT_ge : (16 * (2 : ℝ) ^ q) / (1 - s) ≤ (C_T : ℝ) := by
      have hc : ⌈(16 * (2 : ℝ) ^ q) / (1 - s)⌉₊ ≤ C_T := le_max_right 1 _
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hCT_mul : 16 * (2 : ℝ) ^ q ≤ (1 - s) * (C_T : ℝ) := by
      have := (div_le_iff₀ h1ms).mp hCT_ge
      linarith
    have hMq_le : ((gen x).M : ℝ) ^ q ≤ (Mx_bound : ℝ) ^ q + 1 := by
      have hM_real : ((gen x).M : ℝ) ≤ (Mx_bound : ℝ) := by exact_mod_cast hMx
      have hpowM : ((gen x).M : ℝ) ^ q ≤ (Mx_bound : ℝ) ^ q :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hM_real q
      linarith
    have hT_eval : (Tx_val : ℝ) = (C_T : ℝ) * ((Mx_bound : ℝ) ^ q + 1) := by
      have hnat : Tx_val = C_T * (Mx_bound ^ q + 1) := by
        dsimp [Tx_val, Mx_bound, pT]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C]
      rw [hnat]; push_cast; ring
    have hT_bound : 16 * (2 : ℝ) ^ q * ((gen x).M : ℝ) ^ q ≤ (1 - s) * (Tx_val : ℝ) := by
      rw [hT_eval, ← mul_assoc]
      exact mul_le_mul hCT_mul hMq_le (by positivity)
        (mul_nonneg (le_of_lt h1ms) (Nat.cast_nonneg C_T))
    exact (hsim.2.2.2.2.2.2.2.2.2 s hT_bound (hNo x hx) ξ hξ_dm).trans
      (amplified_soundness_pow_le_target hq hs0 hs1 hs'0)

end TruthMines.PerfectCompletenessQPCP
end
