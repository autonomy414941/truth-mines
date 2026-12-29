module

public import TruthMines.Results.StrongErrorReductionQPCP.MarriottWatrousTeleport
public import TruthMines.Results.StrongErrorReductionQPCP.CircuitTemplateStrong
public import TruthMines.Results.StrongErrorReductionQPCP.UniformCompilerTM

/-!
# Semantic Bridge: Postselected Bell-Teleportation Circuit Evaluation and Main Compiler Proof

Connects the concrete gate-level compiler `compileGateStrong` / `compileStrongInstance` from
`CircuitTemplateStrong.lean` and `UniformCompilerTM.lean` to the quantitative analytical theorems
`marriottWatrous_filter_trace` and `strong_error_reduction_analytic_core` in
`MarriottWatrousTeleport.lean`:

1. **Adaptive Verifier Local POVM Normalization (`scaledPathEffect`)**: proves `0 ≼ E_S ≼ I` and
   `∑_S p_S E_S = 2^{-q} H₀` directly from unitarity of `stage q`, Cauchy–Schwarz, and
   `rawLocalPrefixOp_dummyPathProb`.
2. **Full Bell-Pair Dummy Trial & Bell-Measurement Primitives**: evaluates `fullDummyTrialCircuit`,
   `r₀`-wire Hadamard index preparation, and `q`-pair Bell-basis rotation `mwBellRotCircuit`.
3. **Single-Step First-Hit Teleportation Identity**: evaluates `mwStepTemplate` on the invariant
   fixed-selection active subspace and proves `V₀ᴴ P₁ V₀ = empHam (2 ^ r₀) E_scaled S`.
4. **Deferred-Measurement `2 * N_half`-Step Marriott–Watrous Filter & `stayCount` Popcount**:
   proves that `verifyTemplateStrong` implements `mwStepsOp P₀ P₁ (2 * N_half) rec` followed by
   thresholding `k_thresh ≤ stayCount (2 * N_half) rec`, discharging `compileStrongInstance_correct`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.StrongErrorReductionQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder
open TruthMines.Core.InformationTheory.Quantum

/-! ## 1. Input Adaptive Verifier Hamiltonian `H₀` and Normalized Local Effects `E_S` -/

section AdaptiveEffects

private lemma posSemidef_sum_finset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma posSemidef_ofReal_smul' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  have heq : ((c : ℂ) • A) = c • A := by ext i j; simp [Complex.real_smul]
  rw [heq]
  exact hA.smul hc

/-- Overall acceptance POVM element `H₀ = ∑_S A_{S,true}ᴴ A_{S,true}` of `D : GateAdaptiveVerifier q`. -/
def adaptiveHam {q : ℕ} (D : GateAdaptiveVerifier q) :
    Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ :=
  ∑ S : Fin q ↪ Fin D.M, (adaptiveOutcomeOp D S true)ᴴ * adaptiveOutcomeOp D S true

lemma adaptiveHam_posSemidef {q : ℕ} (D : GateAdaptiveVerifier q) :
    (adaptiveHam D).PosSemidef :=
  posSemidef_sum_finset Finset.univ _ fun S _ =>
    Matrix.posSemidef_conjTranspose_mul_self (adaptiveOutcomeOp D S true)

lemma adaptiveHam_trace_eq_acceptProb {q : ℕ} (D : GateAdaptiveVerifier q)
    (ξ : DensityMatrix (QubitBasis D.M)) :
    (adaptiveHam D * ξ.mat).trace.re = D.acceptProb ξ := by
  unfold adaptiveHam GateAdaptiveVerifier.acceptProb
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

lemma adaptiveHam_trace_le_one {q : ℕ} (D : GateAdaptiveVerifier q)
    (hvalid : D.ValidDistinctQueries) (ξ : DensityMatrix (QubitBasis D.M)) :
    (adaptiveHam D * ξ.mat).trace.re ≤ 1 := by
  rw [adaptiveHam_trace_eq_acceptProb, acceptProb_eq_pc]
  set V := (toPCGateAdaptive D).toVerifier
  have hvalidV : Results.PerfectCompletenessQPCP.ValidDistinctQueries V :=
    (validDistinctQueries_iff_pc D).mp hvalid
  have hdm : Results.PerfectCompletenessQPCP.IsDensityMatrix ξ.mat := ⟨ξ.posSemidef, ξ.trace_one⟩
  have hsum := Results.PerfectCompletenessQPCP.acceptProb_add_rejectProb_eq_one V hvalidV hdm
  have hrej : 0 ≤ V.rejectProb ξ.mat :=
    Finset.sum_nonneg fun S _ => Results.PerfectCompletenessQPCP.pathOutcomeProb_nonneg V hdm S false
  linarith

/-- Local `q`-qubit accepting branch operator on `AdaptiveWorkspace L w × QubitBasis q`. -/
def locAcceptOp {M q w L : ℕ} (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) :
    Matrix (AdaptiveWorkspace L w × QubitBasis q) (QubitBasis q) ℂ :=
  Matrix.of fun p u₂ =>
    if p.1.2.1 = true then
      (V.stage ⟨q, Nat.lt_succ_self q⟩ *
        Results.PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q)
          (Results.PerfectCompletenessQPCP.encodePathBits L S)) p u₂
    else 0

lemma adaptiveOutcomeOp_eq_locAcceptOp_merge {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M) (ws : AdaptiveWorkspace D.L D.w)
    (u₁ u₂ : QubitBasis q) (v₁ v₂ : Results.PerfectCompletenessQPCP.ComplWires S → Bool) :
    adaptiveOutcomeOp D S true
        (ws, Results.PerfectCompletenessQPCP.mergeWires S u₁ v₁)
        (Results.PerfectCompletenessQPCP.mergeWires S u₂ v₂) =
      if v₁ = v₂ then locAcceptOp (toPCGateAdaptive D).toVerifier S (ws, u₁) u₂ else 0 := by
  rw [adaptiveOutcomeOp_eq_pc]
  have h := Results.PerfectCompletenessQPCP.adaptiveOutcomeOp_eq_rawLocalPrefixOp_merge
    (toPCGateAdaptive D).toVerifier S true ws u₁ u₂ v₁ v₂
  dsimp [locAcceptOp]
  exact h

lemma adaptiveOutcomeOp_gram_merge {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M)
    (u₁ u₂ : QubitBasis q) (v₁ v₂ : Results.PerfectCompletenessQPCP.ComplWires S → Bool) :
    ((adaptiveOutcomeOp D S true)ᴴ * adaptiveOutcomeOp D S true)
        (Results.PerfectCompletenessQPCP.mergeWires S u₁ v₁)
        (Results.PerfectCompletenessQPCP.mergeWires S u₂ v₂) =
      if v₁ = v₂ then
        ((locAcceptOp (toPCGateAdaptive D).toVerifier S)ᴴ *
          locAcceptOp (toPCGateAdaptive D).toVerifier S) u₁ u₂
      else 0 := by
  set V := (toPCGateAdaptive D).toVerifier
  let eM : (QubitBasis q × (Results.PerfectCompletenessQPCP.ComplWires S → Bool)) ≃ QubitBasis D.M :=
    { toFun := fun p => Results.PerfectCompletenessQPCP.mergeWires S p.1 p.2
      invFun := (Results.PerfectCompletenessQPCP.splitWiresEquiv S).symm
      left_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv S).left_inv
      right_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv S).right_inv }
  rw [Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := AdaptiveWorkspace D.L D.w) (α₂ := QubitBasis D.M)]
  have hrow : ∀ ws : AdaptiveWorkspace D.L D.w,
      (∑ x : QubitBasis D.M,
        (adaptiveOutcomeOp D S true)ᴴ (Results.PerfectCompletenessQPCP.mergeWires S u₁ v₁) (ws, x) *
          adaptiveOutcomeOp D S true (ws, x) (Results.PerfectCompletenessQPCP.mergeWires S u₂ v₂)) =
      if v₁ = v₂ then
        ∑ u : QubitBasis q,
          star (locAcceptOp V S (ws, u) u₁) * locAcceptOp V S (ws, u) u₂
      else 0 := by
    intro ws
    rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
    have hpt : ∀ (u : QubitBasis q) (v : Results.PerfectCompletenessQPCP.ComplWires S → Bool),
        (adaptiveOutcomeOp D S true)ᴴ (Results.PerfectCompletenessQPCP.mergeWires S u₁ v₁) (ws, eM (u, v)) *
          adaptiveOutcomeOp D S true (ws, eM (u, v)) (Results.PerfectCompletenessQPCP.mergeWires S u₂ v₂) =
        star (if v₁ = v then locAcceptOp V S (ws, u) u₁ else 0) *
          (if v = v₂ then locAcceptOp V S (ws, u) u₂ else 0) := fun u v => by
      change star (adaptiveOutcomeOp D S true (ws, Results.PerfectCompletenessQPCP.mergeWires S u v)
          (Results.PerfectCompletenessQPCP.mergeWires S u₁ v₁)) *
        adaptiveOutcomeOp D S true (ws, Results.PerfectCompletenessQPCP.mergeWires S u v)
          (Results.PerfectCompletenessQPCP.mergeWires S u₂ v₂) = _
      rw [adaptiveOutcomeOp_eq_locAcceptOp_merge, adaptiveOutcomeOp_eq_locAcceptOp_merge]
      by_cases hv1 : v = v₁
      · subst hv1; simp; rfl
      · have hv1' : v₁ ≠ v := Ne.symm hv1; simp [hv1, hv1']
    simp_rw [hpt]
    rw [Finset.sum_comm]
    by_cases hv : v₁ = v₂
    · subst hv
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single v₁]
      · simp
      · intro v _ hne
        have hne' : v₁ ≠ v := Ne.symm hne
        simp [hne, hne']
      · simp
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => ?_
      by_cases h1 : v = v₂
      · subst h1; simp [hv]
      · simp [h1]
  simp_rw [hrow]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [↓reduceIte]
    rw [Matrix.mul_apply]
    exact (Fintype.sum_prod_type fun p : AdaptiveWorkspace D.L D.w × QubitBasis q =>
      (locAcceptOp V S)ᴴ u₁ p * locAcceptOp V S p u₂).symm
  · simp [hv]

lemma locAcceptOp_frobenius_le {M q w L : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    (∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q,
      ‖locAcceptOp V S p u₂‖ ^ 2) ≤
      (2 : ℝ) ^ q * Results.PerfectCompletenessQPCP.dummyPathProb V S := by
  let Uq := V.stage ⟨q, Nat.lt_succ_self q⟩
  let Pq := Results.PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q)
    (Results.PerfectCompletenessQPCP.encodePathBits L S)
  have hUq : Uqᴴ * Uq = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (V.stage_unitary ⟨q, Nat.lt_succ_self q⟩)
  have hle_full :
      (∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q,
        ‖locAcceptOp V S p u₂‖ ^ 2) ≤
      ∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q,
        ‖(Uq * Pq) p u₂‖ ^ 2 := by
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun u₂ _ => ?_
    dsimp [locAcceptOp]
    split_ifs
    · exact le_refl _
    · rw [norm_zero, sq, mul_zero]; exact sq_nonneg _
  have hunit_frob :
      (∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q,
        ‖(Uq * Pq) p u₂‖ ^ 2) =
      ∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q,
        ‖Pq p u₂‖ ^ 2 := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    let col : AdaptiveWorkspace L w × QubitBasis q → ℂ := fun p => Pq p u₂
    have hmul : ∀ p, (Uq * Pq) p u₂ = (Uq *ᵥ col) p := fun p => by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, col]
    simp_rw [hmul, ← l2Norm_sq]
    have hsq_c : ((l2Norm (Uq *ᵥ col) ^ 2 : ℝ) : ℂ) = ((l2Norm col ^ 2 : ℝ) : ℂ) := by
      rw [← dotProduct_self_eq_l2Norm_sq, ← dotProduct_self_eq_l2Norm_sq,
        Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUq, Matrix.vecMul_one]
    exact Complex.ofReal_injective hsq_c
  have hprob := Results.PerfectCompletenessQPCP.rawLocalPrefixOp_dummyPathProb V S
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hfrob_eq :
      (∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q, ‖Pq p u₂‖ ^ 2) =
        (2 : ℝ) ^ q * Results.PerfectCompletenessQPCP.dummyPathProb V S := by
    have := congrArg ((2 : ℝ) ^ q * ·) hprob
    rw [← mul_assoc, mul_one_div_cancel (ne_of_gt h2q_pos), one_mul] at this
    exact this
  linarith

lemma l2Norm_sq_locAcceptOp_mulVec_le {M q w L : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M)
    (u : QubitBasis q → ℂ) :
    l2Norm (locAcceptOp V S *ᵥ u) ^ 2 ≤
      ((2 : ℝ) ^ q * Results.PerfectCompletenessQPCP.dummyPathProb V S) * l2Norm u ^ 2 := by
  rw [l2Norm_sq, l2Norm_sq]
  calc (∑ p : AdaptiveWorkspace L w × QubitBasis q, ‖(locAcceptOp V S *ᵥ u) p‖ ^ 2)
      ≤ ∑ p : AdaptiveWorkspace L w × QubitBasis q,
          (∑ u₂ : QubitBasis q, ‖locAcceptOp V S p u₂‖ ^ 2) * (∑ u₂ : QubitBasis q, ‖u u₂‖ ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have htri : ‖(locAcceptOp V S *ᵥ u) p‖ ≤
            ∑ u₂ : QubitBasis q, ‖locAcceptOp V S p u₂‖ * ‖u u₂‖ := by
          dsimp [Matrix.mulVec, dotProduct]
          calc ‖∑ u₂ : QubitBasis q, locAcceptOp V S p u₂ * u u₂‖
              ≤ ∑ u₂ : QubitBasis q, ‖locAcceptOp V S p u₂ * u u₂‖ := norm_sum_le _ _
            _ = ∑ u₂ : QubitBasis q, ‖locAcceptOp V S p u₂‖ * ‖u u₂‖ :=
                Finset.sum_congr rfl fun _ _ => norm_mul _ _
        calc ‖(locAcceptOp V S *ᵥ u) p‖ ^ 2
            ≤ (∑ u₂ : QubitBasis q, ‖locAcceptOp V S p u₂‖ * ‖u u₂‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (∑ u₂ : QubitBasis q, ‖locAcceptOp V S p u₂‖ ^ 2) *
                (∑ u₂ : QubitBasis q, ‖u u₂‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun u₂ => ‖locAcceptOp V S p u₂‖) (fun u₂ => ‖u u₂‖)
    _ = (∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q,
          ‖locAcceptOp V S p u₂‖ ^ 2) *
          (∑ u₂ : QubitBasis q, ‖u u₂‖ ^ 2) := (Finset.sum_mul ..).symm
    _ ≤ ((2 : ℝ) ^ q * Results.PerfectCompletenessQPCP.dummyPathProb V S) *
          (∑ u₂ : QubitBasis q, ‖u u₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (locAcceptOp_frobenius_le V S)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma l2Norm_sq_adaptiveOutcomeOp_mulVec_le {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M) (x : QubitBasis D.M → ℂ) :
    l2Norm (adaptiveOutcomeOp D S true *ᵥ x) ^ 2 ≤
      ((2 : ℝ) ^ q * Results.PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S) *
        l2Norm x ^ 2 := by
  set V := (toPCGateAdaptive D).toVerifier
  let eM : (QubitBasis q × (Results.PerfectCompletenessQPCP.ComplWires S → Bool)) ≃ QubitBasis D.M :=
    { toFun := fun p => Results.PerfectCompletenessQPCP.mergeWires S p.1 p.2
      invFun := (Results.PerfectCompletenessQPCP.splitWiresEquiv S).symm
      left_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv S).left_inv
      right_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv S).right_inv }
  rw [l2Norm_sq,
    Fintype.sum_prod_type (α₁ := AdaptiveWorkspace D.L D.w) (α₂ := QubitBasis D.M)]
  have hswap :
      (∑ ws : AdaptiveWorkspace D.L D.w, ∑ y : QubitBasis D.M,
        ‖(adaptiveOutcomeOp D S true *ᵥ x) (ws, y)‖ ^ 2) =
      ∑ v : Results.PerfectCompletenessQPCP.ComplWires S → Bool,
        l2Norm (locAcceptOp V S *ᵥ (fun u => x (Results.PerfectCompletenessQPCP.mergeWires S u v))) ^ 2 := by
    have hinner : ∀ ws : AdaptiveWorkspace D.L D.w,
        (∑ y : QubitBasis D.M, ‖(adaptiveOutcomeOp D S true *ᵥ x) (ws, y)‖ ^ 2) =
        ∑ v : Results.PerfectCompletenessQPCP.ComplWires S → Bool, ∑ u₁ : QubitBasis q,
          ‖(locAcceptOp V S *ᵥ (fun u => x (Results.PerfectCompletenessQPCP.mergeWires S u v))) (ws, u₁)‖ ^ 2 := by
      intro ws
      rw [← Equiv.sum_comp eM, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u₁ _ => ?_
      congr 2
      change (∑ y₂ : QubitBasis D.M,
          adaptiveOutcomeOp D S true (ws, Results.PerfectCompletenessQPCP.mergeWires S u₁ v) y₂ * x y₂) = _
      rw [← Equiv.sum_comp eM, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single v]
      · refine Finset.sum_congr rfl fun u₂ _ => ?_
        change adaptiveOutcomeOp D S true (ws, Results.PerfectCompletenessQPCP.mergeWires S u₁ v)
            (Results.PerfectCompletenessQPCP.mergeWires S u₂ v) * _ = _
        rw [adaptiveOutcomeOp_eq_locAcceptOp_merge]; simp only [↓reduceIte]
        rfl
      · intro v₂ _ hne
        refine Finset.sum_eq_zero fun u₂ _ => ?_
        change adaptiveOutcomeOp D S true (ws, Results.PerfectCompletenessQPCP.mergeWires S u₁ v)
            (Results.PerfectCompletenessQPCP.mergeWires S u₂ v₂) * _ = 0
        have hne' : v ≠ v₂ := Ne.symm hne
        rw [adaptiveOutcomeOp_eq_locAcceptOp_merge, ite_eq_right_iff.mpr fun h => False.elim (hne' h),
          zero_mul]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [l2Norm_sq]
    exact (Fintype.sum_prod_type fun p : AdaptiveWorkspace D.L D.w × QubitBasis q =>
      ‖(locAcceptOp V S *ᵥ fun u => x (Results.PerfectCompletenessQPCP.mergeWires S u v)) p‖ ^ 2).symm
  have hx_norm : l2Norm x ^ 2 =
      ∑ v : Results.PerfectCompletenessQPCP.ComplWires S → Bool,
        l2Norm (fun u => x (Results.PerfectCompletenessQPCP.mergeWires S u v)) ^ 2 := by
    rw [l2Norm_sq, ← Equiv.sum_comp eM, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [l2Norm_sq]; rfl
  rw [hswap, hx_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => l2Norm_sq_locAcceptOp_mulVec_le V S _

lemma adaptiveOutcomeOp_eq_zero_of_dummyPathProb_zero {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M)
    (hp0 : Results.PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S = 0) :
    adaptiveOutcomeOp D S true = 0 := by
  ext p j
  let e_j : QubitBasis D.M → ℂ := fun k => if k = j then 1 else 0
  have hcol : (adaptiveOutcomeOp D S true *ᵥ e_j) p = adaptiveOutcomeOp D S true p j := by
    simp [Matrix.mulVec, dotProduct, e_j]
  have hle := l2Norm_sq_adaptiveOutcomeOp_mulVec_le D S e_j
  rw [hp0, mul_zero, zero_mul, l2Norm_sq] at hle
  have hterm : ‖(adaptiveOutcomeOp D S true *ᵥ e_j) p‖ ^ 2 ≤ 0 :=
    le_trans (Finset.single_le_sum
      (f := fun q => ‖(adaptiveOutcomeOp D S true *ᵥ e_j) q‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)) hle
  have hnorm0 : ‖(adaptiveOutcomeOp D S true *ᵥ e_j) p‖ = 0 := by
    nlinarith [sq_nonneg ‖(adaptiveOutcomeOp D S true *ᵥ e_j) p‖, norm_nonneg ((adaptiveOutcomeOp D S true *ᵥ e_j) p)]
  rw [← hcol]
  exact norm_eq_zero.mp hnorm0

/-- Normalized local POVM effect `E_S = (2^q p_S)⁻¹ A_{S,true}ᴴ A_{S,true}` (or `0` when `p_S = 0`). -/
def scaledPathEffect {q : ℕ} (D : GateAdaptiveVerifier q) (S : Fin q ↪ Fin D.M) :
    Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ :=
  let pS := Results.PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S
  if pS = 0 then 0
  else ((((2 : ℝ) ^ q * pS)⁻¹ : ℝ) : ℂ) • ((adaptiveOutcomeOp D S true)ᴴ * adaptiveOutcomeOp D S true)

lemma scaledPathEffect_posSemidef {q : ℕ} (D : GateAdaptiveVerifier q) (S : Fin q ↪ Fin D.M) :
    (scaledPathEffect D S).PosSemidef := by
  unfold scaledPathEffect
  dsimp only
  split_ifs with hp0
  · exact Matrix.PosSemidef.zero
  · have hp_nn := Results.PerfectCompletenessQPCP.dummyPathProb_nonneg (toPCGateAdaptive D).toVerifier S
    exact posSemidef_ofReal_smul'
      (Matrix.posSemidef_conjTranspose_mul_self (adaptiveOutcomeOp D S true))
      (inv_nonneg.mpr (mul_nonneg (by positivity) hp_nn))

lemma one_sub_scaledPathEffect_posSemidef {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M) :
    (1 - scaledPathEffect D S).PosSemidef := by
  unfold scaledPathEffect
  dsimp only
  set pS := Results.PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S
  by_cases hp0 : pS = 0
  · simp [hp0, Matrix.PosSemidef.one]
  · simp only [hp0, ↓reduceIte]
    have hp_pos : 0 < pS :=
      lt_of_le_of_ne (Results.PerfectCompletenessQPCP.dummyPathProb_nonneg _ S) (Ne.symm hp0)
    have hden_pos : 0 < (2 : ℝ) ^ q * pS := mul_pos (by positivity) hp_pos
    let A := adaptiveOutcomeOp D S true
    have hE_herm : (((((2 : ℝ) ^ q * pS)⁻¹ : ℝ) : ℂ) • (Aᴴ * A)).IsHermitian :=
      (posSemidef_ofReal_smul' (Matrix.posSemidef_conjTranspose_mul_self A)
        (le_of_lt (inv_pos.mpr hden_pos))).isHermitian
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub hE_herm, fun x => ?_⟩
    have hdot_A : star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = ((l2Norm (A *ᵥ x) ^ 2 : ℝ) : ℂ) := by
      calc star x ⬝ᵥ ((Aᴴ * A) *ᵥ x)
          = (star x ᵥ* (Aᴴ * A)) ⬝ᵥ x := Matrix.dotProduct_mulVec (star x) (Aᴴ * A) x
        _ = ((star x ᵥ* Aᴴ) ᵥ* A) ⬝ᵥ x := by rw [Matrix.vecMul_vecMul]
        _ = (star x ᵥ* Aᴴ) ⬝ᵥ (A *ᵥ x) := (Matrix.dotProduct_mulVec (star x ᵥ* Aᴴ) A x).symm
        _ = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by rw [Matrix.star_mulVec]
        _ = ((l2Norm (A *ᵥ x) ^ 2 : ℝ) : ℂ) := dotProduct_self_eq_l2Norm_sq _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_self_eq_l2Norm_sq, hdot_A, smul_eq_mul]
    have hval :
        ((l2Norm x ^ 2 : ℝ) : ℂ) -
          ((((2 : ℝ) ^ q * pS)⁻¹ : ℝ) : ℂ) * ((l2Norm (A *ᵥ x) ^ 2 : ℝ) : ℂ) =
        (((l2Norm x ^ 2 - ((2 : ℝ) ^ q * pS)⁻¹ * l2Norm (A *ᵥ x) ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hval]
    refine Complex.nonneg_iff.mpr ⟨?_, (Complex.ofReal_im (l2Norm x ^ 2 - ((2 : ℝ) ^ q * pS)⁻¹ * l2Norm (A *ᵥ x) ^ 2)).symm⟩
    simp only [Complex.ofReal_re, sub_nonneg]
    have hmul := mul_le_mul_of_nonneg_left
      (l2Norm_sq_adaptiveOutcomeOp_mulVec_le D S x) (le_of_lt (inv_pos.mpr hden_pos))
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hden_pos), one_mul] at hmul
    exact hmul

lemma meanHam_scaledPathEffect_eq {q : ℕ} (D : GateAdaptiveVerifier q) :
    meanHam (Results.PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier)
      (scaledPathEffect D) =
      ((((2 : ℝ) ^ q)⁻¹ : ℝ) : ℂ) • adaptiveHam D := by
  unfold meanHam adaptiveHam scaledPathEffect
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  set pS := Results.PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S
  by_cases hp0 : pS = 0
  · have hA0 := adaptiveOutcomeOp_eq_zero_of_dummyPathProb_zero D S hp0
    simp [hp0, hA0]
  · simp only [hp0, ↓reduceIte, smul_smul]
    congr 1
    have h2q : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
    have hreal : pS * ((2 : ℝ) ^ q * pS)⁻¹ = ((2 : ℝ) ^ q)⁻¹ := by
      field_simp [hp0, h2q]
    exact_mod_cast hreal

end AdaptiveEffects

/-! ## 2. Full Bell-Pair Dummy Trial, Hadamard Block, and Bell-Rotation Circuit Evaluation -/

section SubcircuitEval

/-- Local `(dummyTrialWidth q w L + 1)`-wire full dummy trial circuit including final stage `q`. -/
def localFullDummyTrialCircuit (q w L : ℕ) :
    Results.PerfectCompletenessQPCP.TemplateCircuit q L w (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + 1) :=
  let oneLoc : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + 1) := ⟨0, by omega⟩
  let blkLoc : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪
      Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + 1) :=
    ⟨fun u => ⟨u.val + 1, by omega⟩, fun u₁ u₂ h => Fin.ext (by
      have hv := congrArg Fin.val h
      change u₁.val + 1 = u₂.val + 1 at hv; omega)⟩
  fullDummyTrialCircuit oneLoc blkLoc (fun u h => by
    have hv := congrArg Fin.val h
    change u.val + 1 = 0 at hv; omega)

lemma fullDummyTrialCircuit_eq_mapTemplateCircuit {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW) :
    fullDummyTrialCircuit oneW blk hone =
      Results.PerfectCompletenessQPCP.mapTemplateCircuit
        (Results.PerfectCompletenessQPCP.embDummyBlock oneW blk hone)
        (localFullDummyTrialCircuit q w L) := by
  unfold localFullDummyTrialCircuit fullDummyTrialCircuit Results.PerfectCompletenessQPCP.mapTemplateCircuit
  dsimp only
  rw [List.map_append]
  refine congrArg₂ List.append
    (Results.PerfectCompletenessQPCP.dummyTrialCircuit_eq_mapTemplateCircuit oneW blk hone) rfl

/-- Exact complex amplitude of outcome `d : QubitBasis (dummyTrialWidth q w L)` after running
`localFullDummyTrialCircuit q w L` from `(true, zeroQubits)`. -/
def fullDummyAmp {M q w L : ℕ} (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) : ℂ :=
  let p := Results.PerfectCompletenessQPCP.decodeDummyWires d
  (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) *
    (V.stage ⟨q, Nat.lt_succ_self q⟩ *
      Results.PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q) p.1) (p.2.1, p.2.2.1) p.2.2.2

private lemma evalTemplateStep_ctrlStage_false {M q w L N : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (t : Fin (q + 1)) (ctrl : Fin N) (wires : Fin (L + 1 + w + t.val) ↪ Fin N)
    (hdisj : ∀ i, wires i ≠ ctrl) (x y : QubitBasis N) :
    Results.PerfectCompletenessQPCP.evalTemplateStep V (.ctrlStage t false ctrl wires hdisj) x y =
      if x ctrl = y ctrl then
        if y ctrl = true then
          if ∀ j : Fin N, (∀ i, wires i ≠ j) → x j = y j then
            V.stage t (Results.PerfectCompletenessQPCP.decodeAdaptiveWires L w t.val fun i => x (wires i))
              (Results.PerfectCompletenessQPCP.decodeAdaptiveWires L w t.val fun i => y (wires i))
          else 0
        else if x = y then 1 else 0
      else 0 := rfl

theorem evalTemplateCircuit_localFullDummyTrialCircuit_cons {M q w L : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (c : Bool) (d : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V (localFullDummyTrialCircuit q w L)
        (Results.PerfectCompletenessQPCP.consWireEquiv (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) (c, d))
        (Results.PerfectCompletenessQPCP.consWireEquiv (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)
          (true, Results.PerfectCompletenessQPCP.zeroQubits (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))) =
      if c = true then fullDummyAmp V d else 0 := by
  classical
  let W := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  let oneLoc : Fin (W + 1) := ⟨0, by omega⟩
  let blkLoc : Fin W ↪ Fin (W + 1) :=
    ⟨fun u => ⟨u.val + 1, by omega⟩, fun _ _ h => Fin.ext (by
      have hv := congrArg Fin.val h; change _ + 1 = _ + 1 at hv; omega)⟩
  let tLast : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
  let stageWires : Fin (L + 1 + w + tLast.val) ↪ Fin (W + 1) :=
    ⟨fun idx => blkLoc ⟨q * L + idx.val, by unfold W Results.PerfectCompletenessQPCP.dummyTrialWidth; omega⟩,
     fun _ _ h => Fin.ext (by
       have hv := congrArg Fin.val (blkLoc.injective h); dsimp at hv; omega)⟩
  have hdisj_loc : ∀ idx : Fin (L + 1 + w + tLast.val), stageWires idx ≠ oneLoc := fun idx h => by
    have hv := congrArg Fin.val h; change (q * L + idx.val) + 1 = 0 at hv; omega
  let stepLast : Results.PerfectCompletenessQPCP.TemplateStep q L w (W + 1) :=
    .ctrlStage tLast false oneLoc stageWires hdisj_loc
  have hdecomp : localFullDummyTrialCircuit q w L =
      Results.PerfectCompletenessQPCP.localDummyTrialCircuit q w L ++ [stepLast] := rfl
  rw [hdecomp, Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
    Results.PerfectCompletenessQPCP.evalTemplateCircuit_singleton, Matrix.mul_apply,
    ← Equiv.sum_comp (Results.PerfectCompletenessQPCP.consWireEquiv W), Fintype.sum_prod_type,
    Fintype.sum_bool]
  have hfalse : (∑ d' : QubitBasis W,
      Results.PerfectCompletenessQPCP.evalTemplateStep V stepLast
        (Results.PerfectCompletenessQPCP.consWireEquiv W (c, d))
        (Results.PerfectCompletenessQPCP.consWireEquiv W (false, d')) *
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (Results.PerfectCompletenessQPCP.localDummyTrialCircuit q w L)
        (Results.PerfectCompletenessQPCP.consWireEquiv W (false, d'))
        (Results.PerfectCompletenessQPCP.consWireEquiv W (true, Results.PerfectCompletenessQPCP.zeroQubits W))) = 0 := by
    refine Finset.sum_eq_zero fun d' _ => ?_
    rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_localDummyTrialCircuit_cons V false d']
    simp
  change _ + (∑ d' : QubitBasis W,
      Results.PerfectCompletenessQPCP.evalTemplateStep V stepLast
        (Results.PerfectCompletenessQPCP.consWireEquiv W (c, d))
        (Results.PerfectCompletenessQPCP.consWireEquiv W (false, d')) *
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (Results.PerfectCompletenessQPCP.localDummyTrialCircuit q w L)
        (Results.PerfectCompletenessQPCP.consWireEquiv W (false, d'))
        (Results.PerfectCompletenessQPCP.consWireEquiv W (true, Results.PerfectCompletenessQPCP.zeroQubits W))) = _
  rw [hfalse, add_zero]
  have hctrl_val : ∀ (b : Bool) (x : QubitBasis W),
      Results.PerfectCompletenessQPCP.consWireEquiv W (b, x) oneLoc = b := fun _ _ => rfl
  by_cases hc : c = true
  · subst hc
    simp only [↓reduceIte]
    rw [← Equiv.sum_comp (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L), Fintype.sum_prod_type]
    rcases (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).surjective d with
      ⟨⟨P, ws, u_sys, u_env⟩, rfl⟩
    have hdec_L : Results.PerfectCompletenessQPCP.decodeDummyWires
        ((Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P, (ws, (u_sys, u_env)))) =
        (P, (ws, (u_sys, u_env))) :=
      (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P, (ws, (u_sys, u_env)))
    unfold fullDummyAmp
    dsimp only
    rw [hdec_L]
    dsimp only
    -- Only `P' = P` and `u_env' = u_env` survive untouched wires of `stageWires`!
    have hP_sum : ∀ P' : Fin q → QubitBasis L,
        (∑ rest : AdaptiveWorkspace L w × QubitBasis q × QubitBasis q,
          Results.PerfectCompletenessQPCP.evalTemplateStep V stepLast
            (Results.PerfectCompletenessQPCP.consWireEquiv W
              (true, Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L (P, (ws, (u_sys, u_env)))))
            (Results.PerfectCompletenessQPCP.consWireEquiv W
              (true, Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', rest))) *
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            (Results.PerfectCompletenessQPCP.localDummyTrialCircuit q w L)
            (Results.PerfectCompletenessQPCP.consWireEquiv W
              (true, Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', rest)))
            (Results.PerfectCompletenessQPCP.consWireEquiv W (true, Results.PerfectCompletenessQPCP.zeroQubits W))) =
        if P' = P then
          ∑ ws' : AdaptiveWorkspace L w, ∑ u_sys' : QubitBasis q,
            (V.stage tLast (ws, u_sys) (ws', u_sys')) *
              ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) *
                Results.PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q) P (ws', u_sys') u_env)
        else 0 := by
      intro P'
      rw [Fintype.sum_prod_type]
      conv_lhs =>
        arg 2; ext ws'
        rw [Fintype.sum_prod_type]
      by_cases hPP : P' = P
      · subst hPP
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun ws' _ => Finset.sum_congr rfl fun u_sys' _ => ?_
        rw [Finset.sum_eq_single u_env]
        · rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_localDummyTrialCircuit_cons]
          simp only [↓reduceIte]
          rw [Results.PerfectCompletenessQPCP.dummyTrialAmp_eq_rawLocalPrefixOp]
          have hdec_R : Results.PerfectCompletenessQPCP.decodeDummyWires
              ((Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws', (u_sys', u_env)))) =
              (P', (ws', (u_sys', u_env))) :=
            (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P', (ws', (u_sys', u_env)))
          rw [hdec_R]
          congr 1
          rw [evalTemplateStep_ctrlStage_false]
          rw [hctrl_val, hctrl_val]
          simp only [↓reduceIte]
          have hall : ∀ j : Fin (W + 1), (∀ i, stageWires i ≠ j) →
              Results.PerfectCompletenessQPCP.consWireEquiv W
                (true, (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws, (u_sys, u_env)))) j =
              Results.PerfectCompletenessQPCP.consWireEquiv W
                (true, (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws', (u_sys', u_env)))) j := by
            intro j hj
            by_cases hj0 : j.val = 0
            · have hj_eq : j = oneLoc := Fin.ext hj0
              rw [hj_eq]; rfl
            · let k := j.val - 1
              have hk_lt : k < W := by omega
              have hjk : j = blkLoc ⟨k, hk_lt⟩ := Fin.ext (by change j.val = k + 1; dsimp [k]; omega)
              rw [hjk]
              change Results.PerfectCompletenessQPCP.encodeDummyWires (P', (ws, (u_sys, u_env))) ⟨k, hk_lt⟩ =
                Results.PerfectCompletenessQPCP.encodeDummyWires (P', (ws', (u_sys', u_env))) ⟨k, hk_lt⟩
              by_cases hk1 : k < q * L
              · simp [Results.PerfectCompletenessQPCP.encodeDummyWires, hk1]
              · by_cases hk2 : k < q * L + (L + 1 + w + q)
                · exfalso
                  let idx : Fin (L + 1 + w + tLast.val) := ⟨k - q * L, by dsimp [tLast]; omega⟩
                  rw [hjk] at hj
                  refine hj idx (Fin.ext ?_)
                  change (q * L + idx.val) + 1 = k + 1
                  dsimp [idx]; omega
                · have hn1 : ¬ (k < q * L + (L + 1 + w)) := by omega
                  have hn2 : ¬ (k < q * L + (L + 1 + w) + q) := by omega
                  simp [Results.PerfectCompletenessQPCP.encodeDummyWires, hk1, hn1, hn2]
          rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hall)]
          congr 1
          · suffices hfn :
                (fun i : Fin (L + 1 + w + q) =>
                  (Results.PerfectCompletenessQPCP.consWireEquiv W)
                    (true, (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws, (u_sys, u_env))))
                    (stageWires i)) =
                (Results.PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv L w q).symm (ws, u_sys) by
              have h1 := congrArg (Results.PerfectCompletenessQPCP.decodeAdaptiveWires L w q) hfn
              exact h1.trans ((Results.PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv L w q).apply_symm_apply (ws, u_sys))
            funext idx
            change Results.PerfectCompletenessQPCP.encodeDummyWires (P', (ws, (u_sys, u_env)))
                ⟨q * L + idx.val, _⟩ =
              encodeAdaptiveWires L w q (ws, u_sys) idx
            dsimp [Results.PerfectCompletenessQPCP.encodeDummyWires,
              encodeAdaptiveWires]
            have hn1 : ¬ (q * L + idx.val < q * L) := by omega
            have hsub : (q * L + idx.val) - q * L = idx.val := by omega
            by_cases h1 : idx.val < L
            · have h2 : q * L + idx.val < q * L + (L + 1 + w) := by omega
              simp only [hn1, h2, hsub, h1, ↓reduceDIte]
            · by_cases h2 : idx.val = L
              · have h3 : q * L + idx.val < q * L + (L + 1 + w) := by omega
                simp only [hn1, h3, hsub, h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
              · by_cases h3 : idx.val < L + 1 + w
                · have h4 : q * L + idx.val < q * L + (L + 1 + w) := by omega
                  simp only [hn1, h4, hsub, h1, h2, h3, ↓reduceDIte]
                · have hn4 : ¬ (q * L + idx.val < q * L + (L + 1 + w)) := by omega
                  have h5 : q * L + idx.val < q * L + (L + 1 + w) + q := by omega
                  have hsub2 : (q * L + idx.val) - (q * L + (L + 1 + w)) = idx.val - (L + 1 + w) := by
                    omega
                  simp only [hn1, hn4, h5, h1, h2, h3, hsub2, ↓reduceDIte]
          · suffices hfn :
                (fun i : Fin (L + 1 + w + q) =>
                  (Results.PerfectCompletenessQPCP.consWireEquiv W)
                    (true, (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws', (u_sys', u_env))))
                    (stageWires i)) =
                (Results.PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv L w q).symm (ws', u_sys') by
              have h1 := congrArg (Results.PerfectCompletenessQPCP.decodeAdaptiveWires L w q) hfn
              exact h1.trans ((Results.PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv L w q).apply_symm_apply (ws', u_sys'))
            funext idx
            change Results.PerfectCompletenessQPCP.encodeDummyWires (P', (ws', (u_sys', u_env)))
                ⟨q * L + idx.val, _⟩ =
              encodeAdaptiveWires L w q (ws', u_sys') idx
            dsimp [Results.PerfectCompletenessQPCP.encodeDummyWires,
              encodeAdaptiveWires]
            have hn1 : ¬ (q * L + idx.val < q * L) := by omega
            have hsub : (q * L + idx.val) - q * L = idx.val := by omega
            by_cases h1 : idx.val < L
            · have h2 : q * L + idx.val < q * L + (L + 1 + w) := by omega
              simp only [hn1, h2, hsub, h1, ↓reduceDIte]
            · by_cases h2 : idx.val = L
              · have h3 : q * L + idx.val < q * L + (L + 1 + w) := by omega
                simp only [hn1, h3, hsub, h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
              · by_cases h3 : idx.val < L + 1 + w
                · have h4 : q * L + idx.val < q * L + (L + 1 + w) := by omega
                  simp only [hn1, h4, hsub, h1, h2, h3, ↓reduceDIte]
                · have hn4 : ¬ (q * L + idx.val < q * L + (L + 1 + w)) := by omega
                  have h5 : q * L + idx.val < q * L + (L + 1 + w) + q := by omega
                  have hsub2 : (q * L + idx.val) - (q * L + (L + 1 + w)) = idx.val - (L + 1 + w) := by
                    omega
                  simp only [hn1, hn4, h5, h1, h2, h3, hsub2, ↓reduceDIte]
        · intro u_env' _ hne
          have hstep0 :
              Results.PerfectCompletenessQPCP.evalTemplateStep V stepLast
                (Results.PerfectCompletenessQPCP.consWireEquiv W
                  (true, Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', (ws, (u_sys, u_env)))))
                (Results.PerfectCompletenessQPCP.consWireEquiv W
                  (true, Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', (ws', (u_sys', u_env'))))) = 0 := by
            rw [evalTemplateStep_ctrlStage_false]
            rw [hctrl_val, hctrl_val]
            simp only [↓reduceIte]
            refine ite_eq_right_iff.mpr fun hall => False.elim (hne ?_)
            funext s
            let j : Fin (W + 1) := blkLoc ⟨q * L + (L + 1 + w) + q + s.val, by
              unfold W Results.PerfectCompletenessQPCP.dummyTrialWidth; omega⟩
            have hj_disj : ∀ i, stageWires i ≠ j := fun i hi => by
              have hv : (q * L + i.val) + 1 = (q * L + (L + 1 + w) + q + s.val) + 1 :=
                congrArg Fin.val hi
              have hi_lt : i.val < L + 1 + w + q := i.isLt
              omega
            have heq := hall j hj_disj
            have hl := congrFun (congrArg (fun x => x.2.2.2)
              ((Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P', (ws, (u_sys, u_env))))) s
            have hr := congrFun (congrArg (fun x => x.2.2.2)
              ((Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P', (ws', (u_sys', u_env'))))) s
            dsimp [Results.PerfectCompletenessQPCP.decodeDummyWires] at hl hr
            exact hr.symm.trans (heq.symm.trans hl)
          rw [hstep0, zero_mul]
        · simp
      · simp only [hPP, ↓reduceIte]
        refine Finset.sum_eq_zero fun ws' _ => Finset.sum_eq_zero fun u_sys' _ =>
          Finset.sum_eq_zero fun u_env' _ => ?_
        have hstep0 :
            Results.PerfectCompletenessQPCP.evalTemplateStep V stepLast
              (Results.PerfectCompletenessQPCP.consWireEquiv W
                (true, Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L (P, (ws, (u_sys, u_env)))))
              (Results.PerfectCompletenessQPCP.consWireEquiv W
                (true, Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', (ws', (u_sys', u_env'))))) = 0 := by
          rw [evalTemplateStep_ctrlStage_false]
          rw [hctrl_val, hctrl_val]
          simp only [↓reduceIte]
          refine ite_eq_right_iff.mpr fun hall => False.elim (hPP ?_)
          funext s bit
          let j : Fin (W + 1) := blkLoc ⟨s.val * L + bit.val, by
            have := Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
            unfold W Results.PerfectCompletenessQPCP.dummyTrialWidth; omega⟩
          have hj_disj : ∀ i, stageWires i ≠ j := fun i hi => by
            have hv : (q * L + i.val) + 1 = (s.val * L + bit.val) + 1 :=
              congrArg Fin.val hi
            have hsb := Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
            omega
          have heq := hall j hj_disj
          have hl := congrFun (congrFun (congrArg Prod.fst
            ((Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P, (ws, (u_sys, u_env))))) s) bit
          have hr := congrFun (congrFun (congrArg Prod.fst
            ((Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P', (ws', (u_sys', u_env'))))) s) bit
          dsimp [Results.PerfectCompletenessQPCP.decodeDummyWires] at hl hr
          exact hr.symm.trans (heq.symm.trans hl)
        rw [hstep0, zero_mul]
    rw [Finset.sum_congr rfl fun P' _ => hP_sum P']
    rw [Finset.sum_eq_single P
      (fun P' _ hne => ite_eq_right_iff.mpr fun h => False.elim (hne h))
      (fun h => False.elim (h (Finset.mem_univ P)))]
    rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl)]
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (α₁ := AdaptiveWorkspace L w) (α₂ := QubitBasis q),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ws' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u_sys' _ => by ring
  · have hcf : c = false := Bool.eq_false_iff.mpr hc
    subst hcf
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun d' _ => ?_
    have hstep0 :
        Results.PerfectCompletenessQPCP.evalTemplateStep V stepLast
          (Results.PerfectCompletenessQPCP.consWireEquiv W (false, d))
          (Results.PerfectCompletenessQPCP.consWireEquiv W (true, d')) = 0 := by
      rw [evalTemplateStep_ctrlStage_false]
      rw [hctrl_val, hctrl_val]
      simp
    rw [hstep0, zero_mul]

theorem sum_norm_sq_fullDummyAmp_eq_one {M q w L : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) :
    (∑ d : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L),
      ‖fullDummyAmp V d‖ ^ 2) = 1 := by
  let W := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  set U := Results.PerfectCompletenessQPCP.evalTemplateCircuit V (localFullDummyTrialCircuit q w L)
  have hU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (Results.PerfectCompletenessQPCP.evalTemplateCircuit_mem_unitaryGroup V
        (localFullDummyTrialCircuit q w L))
  let y₀ := Results.PerfectCompletenessQPCP.consWireEquiv W (true, Results.PerfectCompletenessQPCP.zeroQubits W)
  have hdiag : (Uᴴ * U) y₀ y₀ = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Results.PerfectCompletenessQPCP.consWireEquiv W),
    Fintype.sum_prod_type, Fintype.sum_bool] at hdiag
  have hfalse : (∑ d : QubitBasis W,
      (Uᴴ y₀ (Results.PerfectCompletenessQPCP.consWireEquiv W (false, d))) *
        U (Results.PerfectCompletenessQPCP.consWireEquiv W (false, d)) y₀) = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    have hz : U (Results.PerfectCompletenessQPCP.consWireEquiv W (false, d)) y₀ = 0 := by
      simpa [U, y₀] using evalTemplateCircuit_localFullDummyTrialCircuit_cons V false d
    rw [Matrix.conjTranspose_apply, hz, mul_zero]
  rw [hfalse, add_zero] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.conjTranspose_apply]
  have hval : U (Results.PerfectCompletenessQPCP.consWireEquiv W (true, d)) y₀ = fullDummyAmp V d := by
    simpa [U, y₀] using evalTemplateCircuit_localFullDummyTrialCircuit_cons V true d
  rw [hval]
  have hmul : star (fullDummyAmp V d) * fullDummyAmp V d =
      ((‖fullDummyAmp V d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, Complex.ofReal_re]

theorem sum_norm_sq_fullDummyAmp_path {M q w L : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    (∑ d : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L),
      if (Results.PerfectCompletenessQPCP.decodeDummyWires d).1 = Results.PerfectCompletenessQPCP.encodePathBits L S then
        ‖fullDummyAmp V d‖ ^ 2
      else 0) =
      Results.PerfectCompletenessQPCP.dummyPathProb V S := by
  rw [← Results.PerfectCompletenessQPCP.sum_norm_sq_dummyTrialAmp_path V S]
  rw [← Equiv.sum_comp (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L), Fintype.sum_prod_type]
  conv_rhs =>
    rw [← Equiv.sum_comp (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hdec1 : ∀ rest,
      (Results.PerfectCompletenessQPCP.decodeDummyWires
        (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L (P, rest))).1 = P :=
    fun rest => congrArg Prod.fst ((Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P, rest))
  simp_rw [hdec1]
  by_cases hP : P = Results.PerfectCompletenessQPCP.encodePathBits L S
  · simp only [hP, ↓reduceIte]
    let Uq := V.stage ⟨q, Nat.lt_succ_self q⟩
    let Pq := Results.PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q)
      (Results.PerfectCompletenessQPCP.encodePathBits L S)
    have hUq : Uqᴴ * Uq = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (V.stage_unitary ⟨q, Nat.lt_succ_self q⟩)
    let eRest : (AdaptiveWorkspace L w × QubitBasis q × QubitBasis q) ≃
        (QubitBasis q × (AdaptiveWorkspace L w × QubitBasis q)) :=
      { toFun := fun ⟨ws, us, ue⟩ => (ue, (ws, us))
        invFun := fun ⟨ue, ⟨ws, us⟩⟩ => (ws, us, ue)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [← Equiv.sum_comp eRest.symm, Fintype.sum_prod_type]
    conv_rhs => rw [← Equiv.sum_comp eRest.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ue _ => ?_
    have hfactor : ∀ (ws : AdaptiveWorkspace L w) (us : QubitBasis q),
        ‖fullDummyAmp V (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L
          (Results.PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))))‖ ^ 2 =
          ‖(((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q)‖ ^ 2 * ‖(Uq * Pq) (ws, us) ue‖ ^ 2 ∧
        ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L
          (Results.PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))))‖ ^ 2 =
          ‖(((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q)‖ ^ 2 * ‖Pq (ws, us) ue‖ ^ 2 := by
      intro ws us
      have hl : Results.PerfectCompletenessQPCP.decodeDummyWires
          (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L
            (Results.PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue)))) =
          (Results.PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))) :=
        (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv _
      refine ⟨?_, ?_⟩
      · unfold fullDummyAmp; dsimp only; rw [hl, norm_mul, mul_pow]
      · rw [Results.PerfectCompletenessQPCP.dummyTrialAmp_eq_rawLocalPrefixOp]
        rw [hl, norm_mul, mul_pow]
    dsimp [eRest]
    simp_rw [fun p : AdaptiveWorkspace L w × QubitBasis q => (hfactor p.1 p.2).1,
      fun p : AdaptiveWorkspace L w × QubitBasis q => (hfactor p.1 p.2).2,
      ← Finset.mul_sum]
    congr 1
    let col : AdaptiveWorkspace L w × QubitBasis q → ℂ := fun p => Pq p ue
    have hmul : ∀ p, (Uq * Pq) p ue = (Uq *ᵥ col) p := fun p => by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, col]
    simp_rw [hmul, ← l2Norm_sq]
    have hsq_c : ((l2Norm (Uq *ᵥ col) ^ 2 : ℝ) : ℂ) = ((l2Norm col ^ 2 : ℝ) : ℂ) := by
      rw [← dotProduct_self_eq_l2Norm_sq, ← dotProduct_self_eq_l2Norm_sq,
        Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUq, Matrix.vecMul_one]
    exact Complex.ofReal_injective hsq_c
  · simp [hP]

theorem sum_norm_sq_fullDummyAmp_ne_path {M q w L : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    (∑ d : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L),
      if (Results.PerfectCompletenessQPCP.decodeDummyWires d).1 ≠ Results.PerfectCompletenessQPCP.encodePathBits L S then
        ‖fullDummyAmp V d‖ ^ 2
      else 0) =
      1 - Results.PerfectCompletenessQPCP.dummyPathProb V S := by
  have h1 := sum_norm_sq_fullDummyAmp_eq_one V
  have h2 := sum_norm_sq_fullDummyAmp_path V S
  have hadd :
      (∑ d : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L),
        if (Results.PerfectCompletenessQPCP.decodeDummyWires d).1 = Results.PerfectCompletenessQPCP.encodePathBits L S then
          ‖fullDummyAmp V d‖ ^ 2 else 0) +
      (∑ d : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L),
        if (Results.PerfectCompletenessQPCP.decodeDummyWires d).1 ≠ Results.PerfectCompletenessQPCP.encodePathBits L S then
          ‖fullDummyAmp V d‖ ^ 2 else 0) =
      ∑ d : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L),
        ‖fullDummyAmp V d‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : (Results.PerfectCompletenessQPCP.decodeDummyWires d).1 =
        Results.PerfectCompletenessQPCP.encodePathBits L S <;> simp [h]
  linarith

/-- Multi-block disjoint evaluation of `K` independent `fullDummyTrialCircuit` blocks. -/
theorem evalTemplateCircuit_multiFullDummyTrials {M q w L N K : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (oneW : Fin N)
    (blk : Fin K → (Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N))
    (hone : ∀ (k : Fin K) (u : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)), blk k u ≠ oneW)
    (hdisj : ∀ (k₁ k₂ : Fin K) (u₁ u₂ : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)),
      blk k₁ u₁ = blk k₂ u₂ → k₁ = k₂)
    (y₀ : QubitBasis N) (hy₀_one : y₀ oneW = true)
    (hy₀_blk : ∀ (k : Fin K) (u : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)),
      y₀ (blk k u) = false)
    (x : QubitBasis N) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        ((List.finRange K).flatMap fun k => fullDummyTrialCircuit oneW (blk k) (hone k)) x y₀ =
      if x oneW = true ∧
          (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x z = y₀ z) then
        ∏ k : Fin K, fullDummyAmp V (fun u => x (blk k u))
      else 0 := by
  classical
  let W := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  let trialFn (k : Fin K) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    fullDummyTrialCircuit oneW (blk k) (hone k)
  rw [show (List.finRange K).flatMap trialFn =
      Results.PerfectCompletenessQPCP.finPrefixFlatMap trialFn K (le_refl K) from
    Results.PerfectCompletenessQPCP.finRange_flatMap_eq_finPrefixFlatMap trialFn]
  suffices hind : ∀ (t : ℕ) (ht : t ≤ K) (x₀ : QubitBasis N),
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (Results.PerfectCompletenessQPCP.finPrefixFlatMap trialFn t ht) x₀ y₀ =
        if x₀ oneW = true ∧
            (∀ (k : Fin K), t ≤ k.val → ∀ u, x₀ (blk k u) = false) ∧
            (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x₀ z = y₀ z) then
          ∏ s : Fin t, fullDummyAmp V (fun u => x₀ (blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt ht⟩ u))
        else 0 by
    rw [hind K (le_refl K) x]
    have hvac : ∀ (k : Fin K), K ≤ k.val → ∀ u, x (blk k u) = false :=
      fun k hk => False.elim (Nat.not_le_of_gt k.isLt hk)
    by_cases h1 : x oneW = true ∧
        (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x z = y₀ z)
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨h1.1, hvac, h1.2⟩),
        ite_eq_left_iff.mpr fun hn => False.elim (hn h1)]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (h1 ⟨hn.1, hn.2.2⟩),
        ite_eq_right_iff.mpr fun hn => False.elim (h1 hn)]
  intro t
  induction t with
  | zero =>
      intro ht x₀
      simp only [Results.PerfectCompletenessQPCP.finPrefixFlatMap,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply,
        Finset.univ_eq_empty, Finset.prod_empty]
      have heq_iff : (x₀ = y₀) ↔
          (x₀ oneW = true ∧
           (∀ (k : Fin K), 0 ≤ k.val → ∀ u, x₀ (blk k u) = false) ∧
           (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x₀ z = y₀ z)) := by
        constructor
        · rintro rfl
          exact ⟨hy₀_one, fun k _ u => hy₀_blk k u, fun _ _ _ => rfl⟩
        · rintro ⟨h1, h2, h3⟩
          funext z
          by_cases hz1 : z = oneW
          · subst hz1; exact h1.trans hy₀_one.symm
          · by_cases hzb : ∃ (k : Fin K) (u : Fin W), z = blk k u
            · rcases hzb with ⟨k, u, rfl⟩
              exact (h2 k (Nat.zero_le _) u).trans (hy₀_blk k u).symm
            · push Not at hzb
              exact h3 z hz1 hzb
      by_cases hx : x₀ = y₀
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hx),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (heq_iff.mp hx))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hx hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hx (heq_iff.mpr hn))]
  | succ t ih =>
      intro ht x₀
      let kt : Fin K := ⟨t, ht⟩
      let emb := Results.PerfectCompletenessQPCP.embDummyBlock oneW (blk kt) (hone kt)
      have hpref : Results.PerfectCompletenessQPCP.finPrefixFlatMap trialFn (t + 1) ht =
          Results.PerfectCompletenessQPCP.finPrefixFlatMap trialFn t (Nat.le_of_lt ht) ++
            trialFn kt := rfl
      rw [hpref, Results.PerfectCompletenessQPCP.evalTemplateCircuit_append, Matrix.mul_apply]
      dsimp [trialFn]
      rw [fullDummyTrialCircuit_eq_mapTemplateCircuit]
      obtain ⟨⟨u_x, v_x⟩, hx_split⟩ := (Results.PerfectCompletenessQPCP.splitWiresEquiv emb).surjective x₀
      change Results.PerfectCompletenessQPCP.mergeWires emb u_x v_x = x₀ at hx_split
      let eEmb : (QubitBasis (W + 1) × (Results.PerfectCompletenessQPCP.ComplWires emb → Bool)) ≃ QubitBasis N :=
        { toFun := fun p => Results.PerfectCompletenessQPCP.mergeWires emb p.1 p.2
          invFun := (Results.PerfectCompletenessQPCP.splitWiresEquiv emb).symm
          left_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv emb).left_inv
          right_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv emb).right_inv }
      rw [← Equiv.sum_comp eEmb, Fintype.sum_prod_type]
      change (∑ u_m : QubitBasis (W + 1), ∑ v_m : Results.PerfectCompletenessQPCP.ComplWires emb → Bool,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V
          (Results.PerfectCompletenessQPCP.mapTemplateCircuit emb (localFullDummyTrialCircuit q w L))
          x₀ (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_m) *
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V
          (Results.PerfectCompletenessQPCP.finPrefixFlatMap trialFn t (Nat.le_of_lt ht))
          (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_m) y₀) = _
      have hsum_v :
          (∑ u_m : QubitBasis (W + 1), ∑ v_m : Results.PerfectCompletenessQPCP.ComplWires emb → Bool,
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (Results.PerfectCompletenessQPCP.mapTemplateCircuit emb (localFullDummyTrialCircuit q w L))
              x₀ (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_m) *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (Results.PerfectCompletenessQPCP.finPrefixFlatMap trialFn t (Nat.le_of_lt ht))
              (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_m) y₀) =
          ∑ u_m : QubitBasis (W + 1),
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V (localFullDummyTrialCircuit q w L)
              u_x u_m *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (Results.PerfectCompletenessQPCP.finPrefixFlatMap trialFn t (Nat.le_of_lt ht))
              (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_x) y₀ := by
        refine Finset.sum_congr rfl fun u_m _ => ?_
        rw [← hx_split]
        simp_rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_mapTemplateCircuit]
        rw [Finset.sum_eq_single v_x]
        · simp
        · intro v_m _ hne
          have hne' : v_x ≠ v_m := Ne.symm hne
          simp [hne']
        · simp
      rw [hsum_v]
      simp_rw [ih (Nat.le_of_lt ht)]
      -- Only `u_m = consWireEquiv W (true, zeroQubits W)` survives the `ih` condition!
      let u_zero := Results.PerfectCompletenessQPCP.consWireEquiv W (true, Results.PerfectCompletenessQPCP.zeroQubits W)
      have hum_other : ∀ u_m : QubitBasis (W + 1), u_m ≠ u_zero →
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V (localFullDummyTrialCircuit q w L) u_x u_m *
            (if (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_x) oneW = true ∧
                (∀ (k : Fin K), t ≤ k.val → ∀ u,
                  (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_x) (blk k u) = false) ∧
                (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) →
                  (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_x) z = y₀ z) then
              ∏ s : Fin t, fullDummyAmp V (fun u =>
                (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_x)
                  (blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩ u))
             else 0) = 0 := by
        intro u_m hne
        suffices hnot : ¬ ((Results.PerfectCompletenessQPCP.mergeWires emb u_m v_x) oneW = true ∧
            (∀ (k : Fin K), t ≤ k.val → ∀ u,
              (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_x) (blk k u) = false) ∧
            (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) →
              (Results.PerfectCompletenessQPCP.mergeWires emb u_m v_x) z = y₀ z)) by
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hnot hn), mul_zero]
        rintro ⟨hm1, hm2, _⟩
        apply hne
        funext idx
        by_cases hi0 : idx.val = 0
        · have hidx : idx = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hidx]
          have he0 : emb ⟨0, by omega⟩ = oneW := rfl
          rw [← he0, Results.PerfectCompletenessQPCP.mergeWires_wires] at hm1
          exact hm1
        · let u : Fin W := ⟨idx.val - 1, by omega⟩
          have hidx : idx = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
          rw [hidx]
          have heu : emb ⟨u.val + 1, by omega⟩ = blk kt u := rfl
          have hkt := hm2 kt (le_refl t) u
          rw [← heu, Results.PerfectCompletenessQPCP.mergeWires_wires] at hkt
          exact hkt
      rw [Finset.sum_eq_single u_zero (fun u_m _ hne => hum_other u_m hne) (by simp)]
      rcases (Results.PerfectCompletenessQPCP.consWireEquiv W).surjective u_x with ⟨⟨c_x, d_x⟩, hux⟩
      rw [← hux, evalTemplateCircuit_localFullDummyTrialCircuit_cons]
      have hx_one : x₀ oneW = c_x := by
        have he0 : emb ⟨0, by omega⟩ = oneW := rfl
        rw [← hx_split, ← he0, Results.PerfectCompletenessQPCP.mergeWires_wires, ← hux]; rfl
      have hx_kt : (fun u => x₀ (blk kt u)) = d_x := by
        funext u
        have heu : emb ⟨u.val + 1, by omega⟩ = blk kt u := rfl
        rw [← hx_split, ← heu, Results.PerfectCompletenessQPCP.mergeWires_wires, ← hux]; rfl
      have hm_compl : ∀ {z : Fin N}, z ≠ oneW → (∀ u, z ≠ blk kt u) →
          Results.PerfectCompletenessQPCP.mergeWires emb u_zero v_x z = x₀ z := by
        intro z hz1 hzb
        have hnot_emb : ∀ i : Fin (W + 1), emb i ≠ z := by
          intro i hi
          by_cases hi0 : i.val = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [this] at hi; exact hz1 hi.symm
          · let u : Fin W := ⟨i.val - 1, by omega⟩
            have : i = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
            rw [this] at hi; exact hzb u hi.symm
        let cz : Results.PerfectCompletenessQPCP.ComplWires emb := ⟨z, hnot_emb⟩
        have h1 : Results.PerfectCompletenessQPCP.mergeWires emb u_zero v_x cz.1 = v_x cz :=
          Results.PerfectCompletenessQPCP.mergeWires_compl emb u_zero v_x cz
        have h2 : Results.PerfectCompletenessQPCP.mergeWires emb u_x v_x cz.1 = v_x cz :=
          Results.PerfectCompletenessQPCP.mergeWires_compl emb u_x v_x cz
        rw [hx_split] at h2
        exact h1.trans h2.symm
      have hm_one : Results.PerfectCompletenessQPCP.mergeWires emb u_zero v_x oneW = true := by
        have he0 : emb ⟨0, by omega⟩ = oneW := rfl
        rw [← he0, Results.PerfectCompletenessQPCP.mergeWires_wires]; rfl
      have hm_kt : ∀ u, Results.PerfectCompletenessQPCP.mergeWires emb u_zero v_x (blk kt u) = false := by
        intro u
        have heu : emb ⟨u.val + 1, by omega⟩ = blk kt u := rfl
        rw [← heu, Results.PerfectCompletenessQPCP.mergeWires_wires]; rfl
      have hdisj_lt : ∀ (s : Fin t) u, blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩ u ≠ oneW ∧
          ∀ u', blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩ u ≠ blk kt u' := by
        intro s u
        refine ⟨hone _ u, fun u' h => ?_⟩
        have hkeq := hdisj _ kt u u' h
        have hv : s.val = t := congrArg Fin.val hkeq
        exact Nat.ne_of_lt s.isLt hv
      by_cases hc_x : c_x = true
      · subst hc_x
        simp only [↓reduceIte]
        have hcond_iff :
            (Results.PerfectCompletenessQPCP.mergeWires emb u_zero v_x oneW = true ∧
              (∀ (k : Fin K), t ≤ k.val → ∀ u,
                Results.PerfectCompletenessQPCP.mergeWires emb u_zero v_x (blk k u) = false) ∧
              (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) →
                Results.PerfectCompletenessQPCP.mergeWires emb u_zero v_x z = y₀ z)) ↔
            (x₀ oneW = true ∧
              (∀ (k : Fin K), t + 1 ≤ k.val → ∀ u, x₀ (blk k u) = false) ∧
              (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x₀ z = y₀ z)) := by
          constructor
          · rintro ⟨_, h2, h3⟩
            refine ⟨hx_one, fun k hk u => ?_, fun z hz1 hzb => ?_⟩
            · have hne_kt : ∀ u', blk k u ≠ blk kt u' := fun u' h => by
                have hv := congrArg Fin.val (hdisj k kt u u' h)
                change k.val = t at hv; omega
              rw [← hm_compl (hone k u) hne_kt]
              exact h2 k (by omega) u
            · rw [← hm_compl hz1 (hzb kt)]
              exact h3 z hz1 hzb
          · rintro ⟨_, h2, h3⟩
            refine ⟨hm_one, fun k hk u => ?_, fun z hz1 hzb => ?_⟩
            · by_cases hkt : k.val = t
              · have hk_eq : k = kt := Fin.ext hkt
                rw [hk_eq]; exact hm_kt u
              · have hne_kt : ∀ u', blk k u ≠ blk kt u' := fun u' h => by
                  have hv := congrArg Fin.val (hdisj k kt u u' h)
                  exact hkt hv
                rw [hm_compl (hone k u) hne_kt]
                exact h2 k (by omega) u
            · rw [hm_compl hz1 (hzb kt)]
              exact h3 z hz1 hzb
        by_cases hR : x₀ oneW = true ∧
            (∀ (k : Fin K), t + 1 ≤ k.val → ∀ u, x₀ (blk k u) = false) ∧
            (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x₀ z = y₀ z)
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hcond_iff.mpr hR)),
              ite_eq_left_iff.mpr fun hn => False.elim (hn hR)]
          rw [Fin.prod_univ_castSucc, ← hx_kt, mul_comm (fullDummyAmp V _)]
          congr 1
          refine Finset.prod_congr rfl fun s _ => ?_
          congr 1; funext u
          exact hm_compl (hdisj_lt s u).1 (hdisj_lt s u).2
        · rw [ite_eq_right_iff.mpr fun hn => False.elim (hR (hcond_iff.mp hn)),
              ite_eq_right_iff.mpr fun hn => False.elim (hR hn), mul_zero]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hc_x hn), zero_mul]
        have hnot : ¬ (x₀ oneW = true ∧
            (∀ (k : Fin K), t + 1 ≤ k.val → ∀ u, x₀ (blk k u) = false) ∧
            (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x₀ z = y₀ z)) :=
          fun h => hc_x (hx_one.symm.trans h.1)
        exact (ite_eq_right_iff.mpr fun hn => False.elim (hnot hn)).symm

/-- Matrix evaluation of `(List.finRange r₀).map fun b => .hadamard (wires b)` starting from `y₀`
with `∀ b, y₀ (wires b) = false`. -/
theorem evalTemplateCircuit_hadamardBlock {M q w L N r₀ : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (wires : Fin r₀ ↪ Fin N)
    (y₀ : QubitBasis N) (hy₀ : ∀ b : Fin r₀, y₀ (wires b) = false)
    (x : QubitBasis N) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        ((List.finRange r₀).map fun b => .hadamard (wires b)) x y₀ =
      if ∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → x z = y₀ z then
        (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀)
      else 0 := by
  let stepFn (b : Fin r₀) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N := [.hadamard (wires b)]
  have hmap : ((List.finRange r₀).map fun b =>
      (Results.PerfectCompletenessQPCP.TemplateStep.hadamard (wires b) :
        Results.PerfectCompletenessQPCP.TemplateStep q L w N)) =
      (List.finRange r₀).flatMap stepFn := by
    induction (List.finRange r₀) with
    | nil => rfl
    | cons a l ih => simp [stepFn, ih]
  rw [hmap, Results.PerfectCompletenessQPCP.finRange_flatMap_eq_finPrefixFlatMap stepFn]
  suffices hind : ∀ (t : ℕ) (ht : t ≤ r₀) (x₀ : QubitBasis N),
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (Results.PerfectCompletenessQPCP.finPrefixFlatMap stepFn t ht) x₀ y₀ =
        if (∀ b : Fin r₀, t ≤ b.val → x₀ (wires b) = false) ∧
            (∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → x₀ z = y₀ z) then
          (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ t)
        else 0 by
    rw [hind r₀ (le_refl r₀) x]
    have hvac : ∀ b : Fin r₀, r₀ ≤ b.val → x (wires b) = false :=
      fun b hb => False.elim (Nat.not_le_of_gt b.isLt hb)
    by_cases h : ∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → x z = y₀ z
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨hvac, h⟩),
          ite_eq_left_iff.mpr fun hn => False.elim (hn h)]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn.2),
          ite_eq_right_iff.mpr fun hn => False.elim (h hn)]
  intro t
  induction t with
  | zero =>
      intro ht x₀
      simp only [Results.PerfectCompletenessQPCP.finPrefixFlatMap,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply, pow_zero]
      have hiff : (x₀ = y₀) ↔
          ((∀ b : Fin r₀, 0 ≤ b.val → x₀ (wires b) = false) ∧
           (∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → x₀ z = y₀ z)) := by
        constructor
        · rintro rfl; exact ⟨fun b _ => hy₀ b, fun _ _ => rfl⟩
        · rintro ⟨h1, h2⟩; funext z
          by_cases hz : ∃ b : Fin r₀, wires b = z
          · rcases hz with ⟨b, rfl⟩; exact (h1 b (Nat.zero_le _)).trans (hy₀ b).symm
          · push Not at hz; exact h2 z hz
      by_cases hx : x₀ = y₀
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hx),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp hx))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hx hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hx (hiff.mpr hn))]
  | succ t ih =>
      intro ht x₀
      let bt : Fin r₀ := ⟨t, ht⟩
      have hpref : Results.PerfectCompletenessQPCP.finPrefixFlatMap stepFn (t + 1) ht =
          Results.PerfectCompletenessQPCP.finPrefixFlatMap stepFn t (Nat.le_of_lt ht) ++ stepFn bt := rfl
      rw [hpref, Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_singleton, Matrix.mul_apply]
      simp_rw [ih (Nat.le_of_lt ht)]
      let y_mid := updateWire x₀ (wires bt) false
      have hother : ∀ y : QubitBasis N, y ≠ y_mid →
          Results.PerfectCompletenessQPCP.evalTemplateStep V (.hadamard (wires bt)) x₀ y *
            (if (∀ b : Fin r₀, t ≤ b.val → y (wires b) = false) ∧
                (∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → y z = y₀ z) then
              (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ t) else 0) = 0 := by
        intro y hne
        dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
        by_cases hall : ∀ i : Fin N, i ≠ wires bt → x₀ i = y i
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hall)]
          suffices hnot : ¬ ((∀ b : Fin r₀, t ≤ b.val → y (wires b) = false) ∧
              (∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → y z = y₀ z)) by
            rw [ite_eq_right_iff.mpr fun hn => False.elim (hnot hn), mul_zero]
          rintro ⟨h1, _⟩
          apply hne; funext i
          by_cases hi : i = wires bt
          · subst hi; simp [y_mid, updateWire, h1 bt (le_refl t)]
          · simp [y_mid, updateWire, hi, (hall i hi).symm]
        · rw [ite_eq_right_iff.mpr fun hn => False.elim (hall hn), zero_mul]
      rw [Finset.sum_eq_single y_mid (fun y _ hne => hother y hne) (by simp)]
      have hstep_mid :
          Results.PerfectCompletenessQPCP.evalTemplateStep V (.hadamard (wires bt)) x₀ y_mid =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep, y_mid]
        have hall : ∀ i : Fin N, i ≠ wires bt → x₀ i = updateWire x₀ (wires bt) false i :=
          fun i hi => by simp [updateWire, hi]
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hall)]
        simp [updateWire]
      rw [hstep_mid]
      have hcond_iff :
          ((∀ b : Fin r₀, t ≤ b.val → y_mid (wires b) = false) ∧
           (∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → y_mid z = y₀ z)) ↔
          ((∀ b : Fin r₀, t + 1 ≤ b.val → x₀ (wires b) = false) ∧
           (∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → x₀ z = y₀ z)) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun b hb => ?_, fun z hz => ?_⟩
          · have hne : wires b ≠ wires bt := fun h => by
              have hv := congrArg Fin.val (wires.injective h); dsimp [bt] at hv; omega
            have hm := h1 b (by omega)
            simpa [y_mid, updateWire, hne] using hm
          · have hm := h2 z hz
            simpa [y_mid, updateWire, (hz bt).symm] using hm
        · rintro ⟨h1, h2⟩
          refine ⟨fun b hb => ?_, fun z hz => ?_⟩
          · by_cases hbt : b.val = t
            · have hb_eq : b = bt := Fin.ext hbt
              rw [hb_eq]; simp [y_mid, updateWire]
            · have hne : wires b ≠ wires bt := fun h =>
                hbt (congrArg Fin.val (wires.injective h))
              simp [y_mid, updateWire, hne, h1 b (by omega)]
          · simp [y_mid, updateWire, (hz bt).symm, h2 z hz]
      by_cases hR : (∀ b : Fin r₀, t + 1 ≤ b.val → x₀ (wires b) = false) ∧
          (∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → x₀ z = y₀ z)
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hcond_iff.mpr hR)),
            ite_eq_left_iff.mpr fun hn => False.elim (hn hR), pow_succ']
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hR (hcond_iff.mp hn)),
            ite_eq_right_iff.mpr fun hn => False.elim (hR hn), mul_zero]

/-- Two-qubit Bell-rotation matrix entry `<x_ref, x_pf | (H_ref * CNOT_{ref → pf}) | y_ref, y_pf>`. -/
def bellPairRotAmp (x_ref x_pf y_ref y_pf : Bool) : ℂ :=
  if x_pf = xor y_ref y_pf then
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x_ref && y_ref then -1 else 1)
  else 0

@[simp]
lemma bellPairRotAmp_false_false (y_ref y_pf : Bool) :
    bellPairRotAmp false false y_ref y_pf =
      if y_ref = y_pf then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  unfold bellPairRotAmp
  cases y_ref <;> cases y_pf <;> simp

/-- Exact full-matrix evaluation of `mwBellRotCircuit`: acts independently on each pair
`(mwActRefWire s, mwActPfWire s)` via `bellPairRotAmp` and leaves all other wires untouched. -/
theorem evalTemplateCircuit_mwBellRotCircuit (M q w L r₀ T N_half : ℕ)
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (x y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwBellRotCircuit M q w L r₀ T N_half) x y =
      if ∀ z : Fin (strongVerTotalWires M q w L r₀ T N_half),
          (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) → x z = y z then
        ∏ s : Fin q,
          bellPairRotAmp
            (x (mwActRefWire M q w L r₀ T N_half s))
            (x (mwActPfWire M q w L r₀ T N_half s))
            (y (mwActRefWire M q w L r₀ T N_half s))
            (y (mwActPfWire M q w L r₀ T N_half s))
      else 0 := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let refW (s : Fin q) := mwActRefWire M q w L r₀ T N_half s
  let pfW (s : Fin q) := mwActPfWire M q w L r₀ T N_half s
  let pairStep (s : Fin q) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    [.cnot (refW s) (pfW s)
      (fin_ne_of_val_ne (by
        simp only [refW, pfW, mwActRefWire, mwActPfWire, mwActBellWire,
          Results.PerfectCompletenessQPCP.mkBlockWire_val]; omega)),
     .hadamard (refW s)]
  change Results.PerfectCompletenessQPCP.evalTemplateCircuit V ((List.finRange q).flatMap pairStep) x y = _
  rw [Results.PerfectCompletenessQPCP.finRange_flatMap_eq_finPrefixFlatMap pairStep]
  suffices hind : ∀ (t : ℕ) (ht : t ≤ q) (x₀ : QubitBasis N),
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (Results.PerfectCompletenessQPCP.finPrefixFlatMap pairStep t ht) x₀ y =
        if (∀ s : Fin q, t ≤ s.val → x₀ (refW s) = y (refW s) ∧ x₀ (pfW s) = y (pfW s)) ∧
            (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
              x₀ z = y z) then
          ∏ s : Fin t,
            let sf : Fin q := ⟨s.val, Nat.lt_of_lt_of_le s.isLt ht⟩
            bellPairRotAmp (x₀ (refW sf)) (x₀ (pfW sf)) (y (refW sf)) (y (pfW sf))
        else 0 by
    rw [hind q (le_refl q) x]
    have hvac : ∀ s : Fin q, q ≤ s.val → x (refW s) = y (refW s) ∧ x (pfW s) = y (pfW s) :=
      fun s hs => False.elim (Nat.not_le_of_gt s.isLt hs)
    by_cases h : ∀ z : Fin N,
        (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) → x z = y z
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨hvac, h⟩),
          ite_eq_left_iff.mpr fun hn => False.elim (hn h)]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn.2),
          ite_eq_right_iff.mpr fun hn => False.elim (h hn)]
  intro t
  induction t with
  | zero =>
      intro ht x₀
      simp only [Results.PerfectCompletenessQPCP.finPrefixFlatMap,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply,
        Finset.univ_eq_empty, Finset.prod_empty]
      have hiff : (x₀ = y) ↔
          ((∀ s : Fin q, 0 ≤ s.val → x₀ (refW s) = y (refW s) ∧ x₀ (pfW s) = y (pfW s)) ∧
           (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
             x₀ z = y z)) := by
        constructor
        · rintro rfl; exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
        · rintro ⟨h1, h2⟩; funext z
          by_cases hz : ∃ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k = z
          · rcases hz with ⟨k, rfl⟩
            by_cases hkq : k.val < q
            · have hk_eq : mwActBellWire M q w L r₀ T N_half k = refW ⟨k.val, hkq⟩ := rfl
              rw [hk_eq]; exact (h1 ⟨k.val, hkq⟩ (Nat.zero_le _)).1
            · let s : Fin q := ⟨k.val - q, by omega⟩
              have hk_eq : mwActBellWire M q w L r₀ T N_half k = pfW s := by
                apply Fin.ext
                simp [pfW, mwActPfWire, mwActBellWire, s]; omega
              rw [hk_eq]; exact (h1 s (Nat.zero_le _)).2
          · push Not at hz; exact h2 z hz
      by_cases hx : x₀ = y
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hx),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp hx))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hx hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hx (hiff.mpr hn))]
  | succ t ih =>
      intro ht x₀
      let st : Fin q := ⟨t, ht⟩
      have hne_rp : refW st ≠ pfW st := fin_ne_of_val_ne (by
        simp [refW, pfW, mwActRefWire, mwActPfWire, mwActBellWire]; omega)
      have hpref : Results.PerfectCompletenessQPCP.finPrefixFlatMap pairStep (t + 1) ht =
          Results.PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht) ++
            [.cnot (refW st) (pfW st) hne_rp] ++ [.hadamard (refW st)] := by
        change Results.PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht) ++ pairStep st = _
        dsimp [pairStep]; rw [List.append_assoc]; rfl
      rw [hpref, Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_singleton,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_singleton]
      -- Evaluate `H_{refW st}` then `CNOT_{refW st → pfW st}` on the left!
      rw [Matrix.mul_apply]
      let x_had (b_ref : Bool) : QubitBasis N := updateWire x₀ (refW st) b_ref
      -- Only `z_mid = x_had b_ref` (`b_ref : Bool`) has nonzero `<x₀ | H_{refW st} | z_mid>`!
      have hhad_sum : ∀ f : QubitBasis N → ℂ,
          (∑ z_mid : QubitBasis N,
            Results.PerfectCompletenessQPCP.evalTemplateStep V (.hadamard (refW st)) x₀ z_mid * f z_mid) =
          ∑ b_ref : Bool,
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && b_ref then -1 else 1)) *
              f (x_had b_ref) := by
        intro f
        have hpt : ∀ z_mid : QubitBasis N,
            Results.PerfectCompletenessQPCP.evalTemplateStep V (.hadamard (refW st)) x₀ z_mid * f z_mid =
              if z_mid = x_had (z_mid (refW st)) then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && z_mid (refW st) then -1 else 1)) *
                  f z_mid
              else 0 := by
          intro z_mid
          dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
          have hiff : (∀ i : Fin N, i ≠ refW st → x₀ i = z_mid i) ↔
              z_mid = x_had (z_mid (refW st)) := by
            constructor
            · intro h; funext i
              by_cases hi : i = refW st
              · subst hi; simp [x_had, updateWire]
              · simp [x_had, updateWire, hi, (h i hi).symm]
            · intro hz i hi
              have := congrFun hz i
              simpa [x_had, updateWire, hi] using this.symm
          by_cases hc : ∀ i : Fin N, i ≠ refW st → x₀ i = z_mid i
          · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc),
                ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp hc))]
          · rw [ite_eq_right_iff.mpr fun hn => False.elim (hc hn),
                ite_eq_right_iff.mpr fun hn => False.elim (hc (hiff.mpr hn)), zero_mul]
        simp_rw [hpt]
        have hinj : Function.Injective x_had := fun b₁ b₂ h => by
          have := congrFun h (refW st)
          simpa [x_had, updateWire] using this
        rw [Fintype.sum_bool]
        have hsplit :
            (∑ z_mid : QubitBasis N,
              if z_mid = x_had (z_mid (refW st)) then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && z_mid (refW st) then -1 else 1)) *
                  f z_mid
              else 0) =
            (∑ z_mid : QubitBasis N,
              if z_mid = x_had true then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && true then -1 else 1)) *
                  f (x_had true)
              else 0) +
            (∑ z_mid : QubitBasis N,
              if z_mid = x_had false then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && false then -1 else 1)) *
                  f (x_had false)
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z_mid _ => ?_
          cases hb : z_mid (refW st)
          · have hne_t : z_mid ≠ x_had true := fun h => by
              have := congrFun h (refW st)
              simp [x_had, updateWire, hb] at this
            simp only [hne_t, ↓reduceIte, zero_add]
            by_cases hzf : z_mid = x_had false
            · subst hzf; simp [x_had]
            · simp [hzf]
          · have hne_f : z_mid ≠ x_had false := fun h => by
              have := congrFun h (refW st)
              simp [x_had, updateWire, hb] at this
            simp only [hne_f, ↓reduceIte, add_zero]
            by_cases hzt : z_mid = x_had true
            · subst hzt; simp [x_had]
            · simp [hzt]
        rw [hsplit, Finset.sum_ite_eq' Finset.univ (x_had true),
          Finset.sum_ite_eq' Finset.univ (x_had false)]
        simp
      rw [hhad_sum]
      -- Now evaluate `CNOT (refW st) (pfW st)` on `x_had b_ref`: classical involution!
      have hcnot_apply : ∀ b_ref : Bool,
          (Results.PerfectCompletenessQPCP.evalTemplateStep V (.cnot (refW st) (pfW st) hne_rp) *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (Results.PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht)))
            (x_had b_ref) y =
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            (Results.PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht))
            (updateWire (x_had b_ref) (pfW st) (xor b_ref (x₀ (pfW st)))) y := by
        intro b_ref
        have hcl : Results.PerfectCompletenessQPCP.IsClassicalCircuit
            ([.cnot (refW st) (pfW st) hne_rp] : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N) := by
          intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
        have h1 := Results.PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_left V hcl
          (Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            (Results.PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht)))
          (x_had b_ref) y
        rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_singleton, List.reverse_singleton] at h1
        rw [h1]
        congr 1
        funext i
        dsimp [Results.PerfectCompletenessQPCP.runClassicalCircuit,
          Results.PerfectCompletenessQPCP.runClassicalStep, Results.PerfectCompletenessQPCP.updateWire,
          updateWire, x_had]
        by_cases hip : i = pfW st
        · subst hip
          simp [hne_rp.symm]
        · simp [hip]
      simp_rw [hcnot_apply, ih (Nat.le_of_lt ht)]
      -- Only `b_ref = y (refW st)` can satisfy `t ≤ st.val → z (refW st) = y (refW st)`!
      rw [Fintype.sum_bool]
      let z_of (b_ref : Bool) := updateWire (x_had b_ref) (pfW st) (xor b_ref (x₀ (pfW st)))
      have hz_ref : ∀ b_ref, z_of b_ref (refW st) = b_ref := fun b_ref => by
        simp [z_of, x_had, updateWire, hne_rp]
      have hz_pf : ∀ b_ref, z_of b_ref (pfW st) = xor b_ref (x₀ (pfW st)) := fun b_ref => by
        simp [z_of, updateWire]
      have hz_other : ∀ b_ref (w_idx : Fin N), w_idx ≠ refW st → w_idx ≠ pfW st →
          z_of b_ref w_idx = x₀ w_idx := fun b_ref w_idx h1 h2 => by
        simp [z_of, x_had, updateWire, h1, h2]
      have hdisj_lt : ∀ s : Fin q, s.val ≠ t →
          refW s ≠ refW st ∧ refW s ≠ pfW st ∧ pfW s ≠ refW st ∧ pfW s ≠ pfW st := by
        intro s hne
        refine ⟨fin_ne_of_val_ne (by simp [refW, mwActRefWire, mwActBellWire]; omega),
                fin_ne_of_val_ne (by simp [refW, pfW, mwActRefWire, mwActPfWire, mwActBellWire]; omega),
                fin_ne_of_val_ne (by simp [refW, pfW, mwActRefWire, mwActPfWire, mwActBellWire]; omega),
                fin_ne_of_val_ne (by simp [pfW, mwActPfWire, mwActBellWire]; omega)⟩
      have hwrong_b : ∀ b_ref : Bool, b_ref ≠ y (refW st) →
          ¬ ((∀ s : Fin q, t ≤ s.val →
              z_of b_ref (refW s) = y (refW s) ∧ z_of b_ref (pfW s) = y (pfW s)) ∧
            (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
              z_of b_ref z = y z)) := by
        intro b_ref hne ⟨h1, _⟩
        have hst := (h1 st (le_refl t)).1
        rw [hz_ref] at hst
        exact hne hst
      -- Collapse the Bool sum to `b_ref = y (refW st)`
      have hbool_collapse :
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && true then -1 else 1)) *
            if (∀ s : Fin q, t ≤ s.val →
                  z_of true (refW s) = y (refW s) ∧ z_of true (pfW s) = y (pfW s)) ∧
                (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
                  z_of true z = y z) then
              ∏ s : Fin t,
                let sf : Fin q := ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩
                bellPairRotAmp (z_of true (refW sf)) (z_of true (pfW sf)) (y (refW sf)) (y (pfW sf))
            else 0) +
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && false then -1 else 1)) *
            if (∀ s : Fin q, t ≤ s.val →
                  z_of false (refW s) = y (refW s) ∧ z_of false (pfW s) = y (pfW s)) ∧
                (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
                  z_of false z = y z) then
              ∏ s : Fin t,
                let sf : Fin q := ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩
                bellPairRotAmp (z_of false (refW sf)) (z_of false (pfW sf)) (y (refW sf)) (y (pfW sf))
            else 0) =
          let b₀ := y (refW st)
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && b₀ then -1 else 1)) *
            if (∀ s : Fin q, t ≤ s.val →
                  z_of b₀ (refW s) = y (refW s) ∧ z_of b₀ (pfW s) = y (pfW s)) ∧
                (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
                  z_of b₀ z = y z) then
              ∏ s : Fin t,
                let sf : Fin q := ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩
                bellPairRotAmp (z_of b₀ (refW sf)) (z_of b₀ (pfW sf)) (y (refW sf)) (y (pfW sf))
            else 0 := by
        cases hyr : y (refW st)
        · have hwt := hwrong_b true (by rw [hyr]; decide)
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hwt hn), mul_zero, zero_add]
        · have hwf := hwrong_b false (by rw [hyr]; decide)
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hwf hn), mul_zero, add_zero]
      change _ = _
      rw [hbool_collapse]
      dsimp only
      let b₀ := y (refW st)
      have hnonbell : ∀ z : Fin N,
          (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
          z ≠ refW st ∧ z ≠ pfW st := fun z hz =>
        ⟨(hz ⟨st.val, by omega⟩).symm, (hz ⟨q + st.val, by omega⟩).symm⟩
      by_cases hcond_out :
          (∀ s : Fin q, t + 1 ≤ s.val → x₀ (refW s) = y (refW s) ∧ x₀ (pfW s) = y (pfW s)) ∧
          (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) → x₀ z = y z)
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcond_out)]
        rw [Fin.prod_univ_castSucc, mul_comm _ (bellPairRotAmp _ _ _ _)]
        have hlast_eq : (⟨(Fin.last t).val, Nat.lt_of_lt_of_le (Fin.last t).isLt ht⟩ : Fin q) = st := rfl
        rw [hlast_eq]
        unfold bellPairRotAmp
        by_cases hpf_match : x₀ (pfW st) = xor (y (refW st)) (y (pfW st))
        · have hz_cond :
              (∀ s : Fin q, t ≤ s.val →
                z_of b₀ (refW s) = y (refW s) ∧ z_of b₀ (pfW s) = y (pfW s)) ∧
              (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
                z_of b₀ z = y z) := by
            refine ⟨fun s hs => ?_, fun z hz => ?_⟩
            · by_cases hst : s.val = t
              · have hs_eq : s = st := Fin.ext hst
                rw [hs_eq, hz_ref, hz_pf]
                refine ⟨rfl, ?_⟩
                dsimp [b₀]; rw [hpf_match]
                cases y (refW st) <;> cases y (pfW st) <;> rfl
              · obtain ⟨d1, d2, d3, d4⟩ := hdisj_lt s hst
                rw [hz_other b₀ _ d1 d2, hz_other b₀ _ d3 d4]
                exact hcond_out.1 s (by omega)
            · obtain ⟨d1, d2⟩ := hnonbell z hz
              rw [hz_other b₀ z d1 d2]
              exact hcond_out.2 z hz
          rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hz_cond),
              ite_eq_left_iff.mpr fun hn => False.elim (hn hpf_match)]
          congr 1
          refine Finset.prod_congr rfl fun s _ => ?_
          let sf : Fin q := ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩
          obtain ⟨d1, d2, d3, d4⟩ := hdisj_lt sf (Nat.ne_of_lt s.isLt)
          change bellPairRotAmp (z_of b₀ (refW sf)) (z_of b₀ (pfW sf)) _ _ = _
          rw [hz_other b₀ _ d1 d2, hz_other b₀ _ d3 d4]
          rfl
        · have hz_not : ¬ ((∀ s : Fin q, t ≤ s.val →
              z_of b₀ (refW s) = y (refW s) ∧ z_of b₀ (pfW s) = y (pfW s)) ∧
            (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
              z_of b₀ z = y z)) := by
            rintro ⟨h1, _⟩
            have hp := (h1 st (le_refl t)).2
            rw [hz_pf] at hp
            apply hpf_match
            dsimp [b₀] at hp
            rw [← hp]
            cases y (refW st) <;> cases x₀ (pfW st) <;> rfl
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hz_not hn),
              ite_eq_right_iff.mpr fun hn => False.elim (hpf_match hn), mul_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcond_out hn)]
        have hz_not : ¬ ((∀ s : Fin q, t ≤ s.val →
            z_of b₀ (refW s) = y (refW s) ∧ z_of b₀ (pfW s) = y (pfW s)) ∧
          (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
            z_of b₀ z = y z)) := by
          rintro ⟨h1, h2⟩
          apply hcond_out
          refine ⟨fun s hs => ?_, fun z hz => ?_⟩
          · obtain ⟨d1, d2, d3, d4⟩ := hdisj_lt s (by omega)
            have h1s := h1 s (by omega)
            rwa [hz_other b₀ _ d1 d2, hz_other b₀ _ d3 d4] at h1s
          · obtain ⟨d1, d2⟩ := hnonbell z hz
            have h2z := h2 z hz
            rwa [hz_other b₀ z d1 d2] at h2z
        rw [ite_eq_right_iff.mpr fun hn => False.elim (hz_not hn), mul_zero]

end SubcircuitEval

/-! ## 3. Active Subspace Invariance and Reversible Routing Semantics -/

section RoutingAndSubspace

lemma bitVecToNat_lt_two_pow : ∀ {r₀ : ℕ} (b : QubitBasis r₀),
    Results.PerfectCompletenessQPCP.bitVecToNat b < 2 ^ r₀
  | 0, b => by simp [Results.PerfectCompletenessQPCP.bitVecToNat]
  | n + 1, b => by
      have hsplit : Results.PerfectCompletenessQPCP.bitVecToNat b =
          (if b 0 then 1 else 0) +
            2 * Results.PerfectCompletenessQPCP.bitVecToNat (fun i : Fin n => b i.succ) := by
        unfold Results.PerfectCompletenessQPCP.bitVecToNat
        rw [Fin.sum_univ_succ]
        have h0 : (if b 0 then 2 ^ (0 : Fin (n + 1)).val else 0) = if b 0 then 1 else 0 := rfl
        rw [h0]; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hval : (i.succ : ℕ) = i.val + 1 := rfl
        rw [hval]
        cases hbi : b i.succ <;> simp [hbi, Nat.pow_succ, Nat.mul_comm]
      have ih := bitVecToNat_lt_two_pow (fun i : Fin n => b i.succ)
      rw [hsplit, Nat.pow_succ]
      cases b 0 <;> simp <;> omega

/-- Bijection `QubitBasis r₀ ≃ Fin (2 ^ r₀)` via little-endian `bitVecToNat` / `natToBitVec`. -/
def bitVecEquivFin (r₀ : ℕ) : QubitBasis r₀ ≃ Fin (2 ^ r₀) where
  toFun b := ⟨Results.PerfectCompletenessQPCP.bitVecToNat b, bitVecToNat_lt_two_pow b⟩
  invFun r := Results.PerfectCompletenessQPCP.natToBitVec r₀ r.val
  left_inv b := Results.PerfectCompletenessQPCP.natToBitVec_bitVecToNat b
  right_inv r := Fin.ext (Results.PerfectCompletenessQPCP.bitVecToNat_natToBitVec r.isLt)

/-- Predicate asserting that `g : TemplateStep q L w N` never modifies wire `z : Fin N`. -/
def stepPreservesWire {q L w N : ℕ} (g : Results.PerfectCompletenessQPCP.TemplateStep q L w N)
    (z : Fin N) : Prop :=
  match g with
  | .hadamard a => a ≠ z
  | .pauliX a => a ≠ z
  | .pauliZ _ => True
  | .cnot _ t _ => t ≠ z
  | .toffoli _ _ t _ _ _ => t ≠ z
  | .ctrlStage _ _ _ wires _ => ∀ i, wires i ≠ z

lemma stepPreservesWire_of_disjoint {q L w N : ℕ}
    {g : Results.PerfectCompletenessQPCP.TemplateStep q L w N} {z : Fin N}
    (h : Results.PerfectCompletenessQPCP.stepDisjointWire g z) :
    stepPreservesWire g z := by
  cases g with
  | hadamard a => exact Ne.symm h
  | pauliX a => exact Ne.symm h
  | pauliZ _ => trivial
  | cnot _ _ _ => exact Ne.symm h.2
  | toffoli _ _ _ _ _ _ => exact Ne.symm h.2.2
  | ctrlStage _ _ _ _ _ => exact fun i => h.2 i

lemma evalTemplateStep_eq_zero_of_ne_preserved {M q w L N : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    {g : Results.PerfectCompletenessQPCP.TemplateStep q L w N} {z : Fin N}
    (hg : stepPreservesWire g z) {x y : QubitBasis N} (hne : x z ≠ y z) :
    Results.PerfectCompletenessQPCP.evalTemplateStep V g x y = 0 := by
  cases g with
  | hadamard a =>
      dsimp [stepPreservesWire] at hg
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      exact ite_eq_right_iff.mpr fun hall => False.elim (hne (hall z (Ne.symm hg)))
  | pauliX a =>
      dsimp [stepPreservesWire] at hg
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      refine ite_eq_right_iff.mpr fun hxy => False.elim (hne ?_)
      have := congrFun hxy z
      simpa [Results.PerfectCompletenessQPCP.updateWire, Ne.symm hg] using this
  | pauliZ a =>
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      exact ite_eq_right_iff.mpr fun hxy => False.elim (hne (congrFun hxy z))
  | cnot c t _ =>
      dsimp [stepPreservesWire] at hg
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      refine ite_eq_right_iff.mpr fun hxy => False.elim (hne ?_)
      have := congrFun hxy z
      simpa [Results.PerfectCompletenessQPCP.updateWire, Ne.symm hg] using this
  | toffoli c₁ c₂ t _ _ _ =>
      dsimp [stepPreservesWire] at hg
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      refine ite_eq_right_iff.mpr fun hxy => False.elim (hne ?_)
      have := congrFun hxy z
      simpa [Results.PerfectCompletenessQPCP.updateWire, Ne.symm hg] using this
  | ctrlStage t inv ctrl wires _ =>
      dsimp [stepPreservesWire] at hg
      unfold Results.PerfectCompletenessQPCP.evalTemplateStep
      dsimp only [Matrix.of_apply]
      by_cases hc : x ctrl = y ctrl
      · simp only [hc, ↓reduceIte]
        by_cases hy : y ctrl = true
        · simp only [hy, ↓reduceIte]
          exact ite_eq_right_iff.mpr fun hall => False.elim (hne (hall z hg))
        · simp only [hy, Bool.false_eq_true, ↓reduceIte]
          exact ite_eq_right_iff.mpr fun hxy => False.elim (hne (congrFun hxy z))
      · simp [hc]

lemma evalTemplateCircuit_eq_zero_of_ne_preserved {M q w L N : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (C : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N) {z : Fin N}
    (hC : ∀ g ∈ C, stepPreservesWire g z) :
    ∀ {x y : QubitBasis N}, x z ≠ y z → Results.PerfectCompletenessQPCP.evalTemplateCircuit V C x y = 0 := by
  induction C with
  | nil =>
      intro x y hne
      simp only [Results.PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply]
      exact ite_eq_right_iff.mpr fun hxy => False.elim (hne (congrFun hxy z))
  | cons g rest ih =>
      intro x y hne
      have hsplit : g :: rest = [g] ++ rest := rfl
      rw [hsplit, Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_singleton, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun mid _ => ?_
      by_cases hmz : mid z = y z
      · have hxm : x z ≠ mid z := fun h => hne (h.trans hmz)
        rw [ih (fun g' hg' => hC g' (List.mem_cons_of_mem g hg')) hxm, zero_mul]
      · rw [evalTemplateStep_eq_zero_of_ne_preserved V (hC g List.mem_cons_self) hmz, mul_zero]

/-- If every step in `C` is completely disjoint from an embedded block `emb : Fin K ↪ Fin N`, then
`evalTemplateCircuit V C (mergeWires emb u₁ v₁) (mergeWires emb u₂ v₂)` vanishes when `u₁ ≠ u₂`
and is independent of `u₁` when `u₁ = u₂`. -/
lemma evalTemplateStep_mergeWires_disjoint {M q w L K N : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (emb : Fin K ↪ Fin N)
    {g : Results.PerfectCompletenessQPCP.TemplateStep q L w N}
    (hg : ∀ i : Fin K, Results.PerfectCompletenessQPCP.stepDisjointWire g (emb i))
    (u u' : QubitBasis K) (v₁ v₂ : Results.PerfectCompletenessQPCP.ComplWires emb → Bool) :
    Results.PerfectCompletenessQPCP.evalTemplateStep V g
        (Results.PerfectCompletenessQPCP.mergeWires emb u v₁)
        (Results.PerfectCompletenessQPCP.mergeWires emb u v₂) =
      Results.PerfectCompletenessQPCP.evalTemplateStep V g
        (Results.PerfectCompletenessQPCP.mergeWires emb u' v₁)
        (Results.PerfectCompletenessQPCP.mergeWires emb u' v₂) := by
  have hne_emb : ∀ (a : Fin N) (ha : ∀ i : Fin K, a ≠ emb i),
      ∀ (w_u : QubitBasis K) (w_v : Results.PerfectCompletenessQPCP.ComplWires emb → Bool),
        Results.PerfectCompletenessQPCP.mergeWires emb w_u w_v a =
          w_v ⟨a, fun i h => ha i h.symm⟩ :=
    fun a ha w_u w_v => Results.PerfectCompletenessQPCP.mergeWires_compl emb w_u w_v ⟨a, fun i h => ha i h.symm⟩
  have hupd_iff : ∀ (t : Fin N) (ht : ∀ i : Fin K, t ≠ emb i) (b₁ b₂ : Bool),
      b₁ = b₂ →
      ((Results.PerfectCompletenessQPCP.mergeWires emb u v₁ =
          Results.PerfectCompletenessQPCP.updateWire (Results.PerfectCompletenessQPCP.mergeWires emb u v₂) t b₁) ↔
       (Results.PerfectCompletenessQPCP.mergeWires emb u' v₁ =
          Results.PerfectCompletenessQPCP.updateWire (Results.PerfectCompletenessQPCP.mergeWires emb u' v₂) t b₂)) := by
    intro t ht b₁ b₂ hb; subst hb
    constructor <;> intro h <;> funext z
    · by_cases hzt : z = t
      · subst hzt
        have h1 := congrFun h z
        simp only [Results.PerfectCompletenessQPCP.updateWire, ↓reduceIte] at h1 ⊢
        rwa [hne_emb z ht u v₁, ← hne_emb z ht u' v₁] at h1
      · simp only [Results.PerfectCompletenessQPCP.updateWire, hzt, ↓reduceIte]
        by_cases hze : ∃ i : Fin K, emb i = z
        · rcases hze with ⟨i, rfl⟩
          simp [Results.PerfectCompletenessQPCP.mergeWires_wires]
        · push Not at hze
          have h1 := congrFun h z
          simp only [Results.PerfectCompletenessQPCP.updateWire, hzt, ↓reduceIte] at h1
          have hz' : ∀ i : Fin K, z ≠ emb i := fun i hi => hze i hi.symm
          rw [hne_emb z hz' u v₁, hne_emb z hz' u v₂] at h1
          rw [hne_emb z hz' u' v₁, hne_emb z hz' u' v₂, h1]
    · by_cases hzt : z = t
      · subst hzt
        have h1 := congrFun h z
        simp only [Results.PerfectCompletenessQPCP.updateWire, ↓reduceIte] at h1 ⊢
        rwa [hne_emb z ht u' v₁, ← hne_emb z ht u v₁] at h1
      · simp only [Results.PerfectCompletenessQPCP.updateWire, hzt, ↓reduceIte]
        by_cases hze : ∃ i : Fin K, emb i = z
        · rcases hze with ⟨i, rfl⟩
          simp [Results.PerfectCompletenessQPCP.mergeWires_wires]
        · push Not at hze
          have h1 := congrFun h z
          simp only [Results.PerfectCompletenessQPCP.updateWire, hzt, ↓reduceIte] at h1
          have hz' : ∀ i : Fin K, z ≠ emb i := fun i hi => hze i hi.symm
          rw [hne_emb z hz' u' v₁, hne_emb z hz' u' v₂] at h1
          rw [hne_emb z hz' u v₁, hne_emb z hz' u v₂, h1]
  cases g with
  | hadamard a =>
      have ha : ∀ i : Fin K, a ≠ emb i := fun i => (hg i).symm
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      have hcond :
          (∀ j : Fin N, j ≠ a →
            Results.PerfectCompletenessQPCP.mergeWires emb u v₁ j =
              Results.PerfectCompletenessQPCP.mergeWires emb u v₂ j) ↔
          (∀ j : Fin N, j ≠ a →
            Results.PerfectCompletenessQPCP.mergeWires emb u' v₁ j =
              Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ j) := by
        constructor <;> intro hall j hj
        · by_cases hje : ∃ i : Fin K, emb i = j
          · rcases hje with ⟨i, rfl⟩; simp [Results.PerfectCompletenessQPCP.mergeWires_wires]
          · push Not at hje
            have hj' : ∀ i : Fin K, j ≠ emb i := fun i hi => hje i hi.symm
            have h1 := hall j hj
            rw [hne_emb j hj' u v₁, hne_emb j hj' u v₂] at h1
            rw [hne_emb j hj' u' v₁, hne_emb j hj' u' v₂, h1]
        · by_cases hje : ∃ i : Fin K, emb i = j
          · rcases hje with ⟨i, rfl⟩; simp [Results.PerfectCompletenessQPCP.mergeWires_wires]
          · push Not at hje
            have hj' : ∀ i : Fin K, j ≠ emb i := fun i hi => hje i hi.symm
            have h1 := hall j hj
            rw [hne_emb j hj' u' v₁, hne_emb j hj' u' v₂] at h1
            rw [hne_emb j hj' u v₁, hne_emb j hj' u v₂, h1]
      rw [hne_emb a ha u v₁, hne_emb a ha u v₂, hne_emb a ha u' v₁, hne_emb a ha u' v₂]
      by_cases hc : ∀ j : Fin N, j ≠ a →
          Results.PerfectCompletenessQPCP.mergeWires emb u v₁ j =
            Results.PerfectCompletenessQPCP.mergeWires emb u v₂ j
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hcond.mp hc))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hc hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hc (hcond.mpr hn))]
  | pauliX a =>
      have ha : ∀ i : Fin K, a ≠ emb i := fun i => (hg i).symm
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      have hiff := hupd_iff a ha
        (!(Results.PerfectCompletenessQPCP.mergeWires emb u v₂ a))
        (!(Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ a))
        (by rw [hne_emb a ha u v₂, hne_emb a ha u' v₂])
      by_cases hc : Results.PerfectCompletenessQPCP.mergeWires emb u v₁ =
          Results.PerfectCompletenessQPCP.updateWire (Results.PerfectCompletenessQPCP.mergeWires emb u v₂) a
            (!(Results.PerfectCompletenessQPCP.mergeWires emb u v₂ a))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp hc))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hc hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hc (hiff.mpr hn))]
  | pauliZ a =>
      have ha : ∀ i : Fin K, a ≠ emb i := fun i => (hg i).symm
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      rw [hne_emb a ha u v₂, hne_emb a ha u' v₂]
      by_cases hv : v₁ = v₂
      · subst hv
        rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl),
            ite_eq_left_iff.mpr fun h => False.elim (h rfl)]
      · have h1 : Results.PerfectCompletenessQPCP.mergeWires emb u v₁ ≠
            Results.PerfectCompletenessQPCP.mergeWires emb u v₂ :=
          fun h => hv ((Results.PerfectCompletenessQPCP.mergeWires_inj emb).mp h).2
        have h2 : Results.PerfectCompletenessQPCP.mergeWires emb u' v₁ ≠
            Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ :=
          fun h => hv ((Results.PerfectCompletenessQPCP.mergeWires_inj emb).mp h).2
        rw [ite_eq_right_iff.mpr fun h => False.elim (h1 h),
            ite_eq_right_iff.mpr fun h => False.elim (h2 h)]
  | cnot c t _ =>
      have hc : ∀ i : Fin K, c ≠ emb i := fun i => (hg i).1.symm
      have ht : ∀ i : Fin K, t ≠ emb i := fun i => (hg i).2.symm
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      have hiff := hupd_iff t ht
        (xor (Results.PerfectCompletenessQPCP.mergeWires emb u v₂ c)
          (Results.PerfectCompletenessQPCP.mergeWires emb u v₂ t))
        (xor (Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ c)
          (Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ t))
        (by rw [hne_emb c hc u v₂, hne_emb c hc u' v₂, hne_emb t ht u v₂, hne_emb t ht u' v₂])
      by_cases hcond : Results.PerfectCompletenessQPCP.mergeWires emb u v₁ =
          Results.PerfectCompletenessQPCP.updateWire (Results.PerfectCompletenessQPCP.mergeWires emb u v₂) t
            (xor (Results.PerfectCompletenessQPCP.mergeWires emb u v₂ c)
              (Results.PerfectCompletenessQPCP.mergeWires emb u v₂ t))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcond),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp hcond))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcond hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hcond (hiff.mpr hn))]
  | toffoli c₁ c₂ t _ _ _ =>
      have hc₁ : ∀ i : Fin K, c₁ ≠ emb i := fun i => (hg i).1.symm
      have hc₂ : ∀ i : Fin K, c₂ ≠ emb i := fun i => (hg i).2.1.symm
      have ht : ∀ i : Fin K, t ≠ emb i := fun i => (hg i).2.2.symm
      dsimp [Results.PerfectCompletenessQPCP.evalTemplateStep]
      have hiff := hupd_iff t ht
        (xor (Results.PerfectCompletenessQPCP.mergeWires emb u v₂ c₁ &&
            Results.PerfectCompletenessQPCP.mergeWires emb u v₂ c₂)
          (Results.PerfectCompletenessQPCP.mergeWires emb u v₂ t))
        (xor (Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ c₁ &&
            Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ c₂)
          (Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ t))
        (by rw [hne_emb c₁ hc₁ u v₂, hne_emb c₁ hc₁ u' v₂,
                hne_emb c₂ hc₂ u v₂, hne_emb c₂ hc₂ u' v₂,
                hne_emb t ht u v₂, hne_emb t ht u' v₂])
      by_cases hcond : Results.PerfectCompletenessQPCP.mergeWires emb u v₁ =
          Results.PerfectCompletenessQPCP.updateWire (Results.PerfectCompletenessQPCP.mergeWires emb u v₂) t
            (xor (Results.PerfectCompletenessQPCP.mergeWires emb u v₂ c₁ &&
                Results.PerfectCompletenessQPCP.mergeWires emb u v₂ c₂)
              (Results.PerfectCompletenessQPCP.mergeWires emb u v₂ t))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcond),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp hcond))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcond hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hcond (hiff.mpr hn))]
  | ctrlStage t inv ctrl wires _ =>
      have hctrl : ∀ i : Fin K, ctrl ≠ emb i := fun i => (hg i).1.symm
      have hw : ∀ idx (i : Fin K), wires idx ≠ emb i := fun idx i => (hg i).2 idx
      unfold Results.PerfectCompletenessQPCP.evalTemplateStep
      dsimp only [Matrix.of_apply]
      rw [hne_emb ctrl hctrl u v₁, hne_emb ctrl hctrl u v₂,
          hne_emb ctrl hctrl u' v₁, hne_emb ctrl hctrl u' v₂]
      have hcond :
          (∀ j : Fin N, (∀ idx, wires idx ≠ j) →
            Results.PerfectCompletenessQPCP.mergeWires emb u v₁ j =
              Results.PerfectCompletenessQPCP.mergeWires emb u v₂ j) ↔
          (∀ j : Fin N, (∀ idx, wires idx ≠ j) →
            Results.PerfectCompletenessQPCP.mergeWires emb u' v₁ j =
              Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ j) := by
        constructor <;> intro hall j hj
        · by_cases hje : ∃ i : Fin K, emb i = j
          · rcases hje with ⟨i, rfl⟩; simp [Results.PerfectCompletenessQPCP.mergeWires_wires]
          · push Not at hje
            have hj' : ∀ i : Fin K, j ≠ emb i := fun i hi => hje i hi.symm
            have h1 := hall j hj
            rw [hne_emb j hj' u v₁, hne_emb j hj' u v₂] at h1
            rw [hne_emb j hj' u' v₁, hne_emb j hj' u' v₂, h1]
        · by_cases hje : ∃ i : Fin K, emb i = j
          · rcases hje with ⟨i, rfl⟩; simp [Results.PerfectCompletenessQPCP.mergeWires_wires]
          · push Not at hje
            have hj' : ∀ i : Fin K, j ≠ emb i := fun i hi => hje i hi.symm
            have h1 := hall j hj
            rw [hne_emb j hj' u' v₁, hne_emb j hj' u' v₂] at h1
            rw [hne_emb j hj' u v₁, hne_emb j hj' u v₂, h1]
      have hw1 : (fun idx => Results.PerfectCompletenessQPCP.mergeWires emb u v₁ (wires idx)) =
          (fun idx => Results.PerfectCompletenessQPCP.mergeWires emb u' v₁ (wires idx)) := by
        funext idx; rw [hne_emb (wires idx) (hw idx) u v₁, hne_emb (wires idx) (hw idx) u' v₁]
      have hw2 : (fun idx => Results.PerfectCompletenessQPCP.mergeWires emb u v₂ (wires idx)) =
          (fun idx => Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ (wires idx)) := by
        funext idx; rw [hne_emb (wires idx) (hw idx) u v₂, hne_emb (wires idx) (hw idx) u' v₂]
      rw [hw1, hw2]
      let ctrlC : Results.PerfectCompletenessQPCP.ComplWires emb := ⟨ctrl, fun i h => hctrl i h.symm⟩
      change (if v₁ ctrlC = v₂ ctrlC then _ else 0) = (if v₁ ctrlC = v₂ ctrlC then _ else 0)
      by_cases hc1 : v₁ ctrlC = v₂ ctrlC
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h hc1),
            ite_eq_left_iff.mpr fun h => False.elim (h hc1)]
        by_cases hc2 : v₂ ctrlC = true
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hc2),
              ite_eq_left_iff.mpr fun h => False.elim (h hc2)]
          by_cases ha : ∀ j : Fin N, (∀ idx, wires idx ≠ j) →
              Results.PerfectCompletenessQPCP.mergeWires emb u v₁ j =
                Results.PerfectCompletenessQPCP.mergeWires emb u v₂ j
          · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ha),
                ite_eq_left_iff.mpr fun hn => False.elim (hn (hcond.mp ha))]
          · rw [ite_eq_right_iff.mpr fun hn => False.elim (ha hn),
                ite_eq_right_iff.mpr fun hn => False.elim (ha (hcond.mpr hn))]
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hc2 h),
              ite_eq_right_iff.mpr fun h => False.elim (hc2 h)]
          by_cases hv : v₁ = v₂
          · subst hv
            rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl),
                ite_eq_left_iff.mpr fun h => False.elim (h rfl)]
          · have h1 : Results.PerfectCompletenessQPCP.mergeWires emb u v₁ ≠
                Results.PerfectCompletenessQPCP.mergeWires emb u v₂ :=
              fun h => hv ((Results.PerfectCompletenessQPCP.mergeWires_inj emb).mp h).2
            have h2 : Results.PerfectCompletenessQPCP.mergeWires emb u' v₁ ≠
                Results.PerfectCompletenessQPCP.mergeWires emb u' v₂ :=
              fun h => hv ((Results.PerfectCompletenessQPCP.mergeWires_inj emb).mp h).2
            rw [ite_eq_right_iff.mpr fun h => False.elim (h1 h),
                ite_eq_right_iff.mpr fun h => False.elim (h2 h)]
      · rw [ite_eq_right_iff.mpr fun h => False.elim (hc1 h),
            ite_eq_right_iff.mpr fun h => False.elim (hc1 h)]

lemma evalTemplateCircuit_mergeWires_disjoint {M q w L K N : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (emb : Fin K ↪ Fin N)
    (C : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N)
    (hC : ∀ g ∈ C, ∀ i : Fin K, Results.PerfectCompletenessQPCP.stepDisjointWire g (emb i))
    (u u' : QubitBasis K) (v₁ v₂ : Results.PerfectCompletenessQPCP.ComplWires emb → Bool) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V C
        (Results.PerfectCompletenessQPCP.mergeWires emb u v₁)
        (Results.PerfectCompletenessQPCP.mergeWires emb u v₂) =
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V C
        (Results.PerfectCompletenessQPCP.mergeWires emb u' v₁)
        (Results.PerfectCompletenessQPCP.mergeWires emb u' v₂) := by
  induction C generalizing v₁ v₂ with
  | nil =>
      simp only [Results.PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply,
        Results.PerfectCompletenessQPCP.mergeWires_inj, true_and]
  | cons g rest ih =>
      have hsplit : g :: rest = [g] ++ rest := rfl
      rw [hsplit, Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_singleton, Matrix.mul_apply, Matrix.mul_apply]
      let eEmb : (QubitBasis K × (Results.PerfectCompletenessQPCP.ComplWires emb → Bool)) ≃ QubitBasis N :=
        { toFun := fun p => Results.PerfectCompletenessQPCP.mergeWires emb p.1 p.2
          invFun := (Results.PerfectCompletenessQPCP.splitWiresEquiv emb).symm
          left_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv emb).left_inv
          right_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv emb).right_inv }
      rw [← Equiv.sum_comp eEmb, Fintype.sum_prod_type]
      conv_rhs => rw [← Equiv.sum_comp eEmb, Fintype.sum_prod_type]
      have hkill : ∀ (w_base : QubitBasis K) (w_m : QubitBasis K)
          (v_m : Results.PerfectCompletenessQPCP.ComplWires emb → Bool),
          w_m ≠ w_base →
          Results.PerfectCompletenessQPCP.evalTemplateStep V g
            (Results.PerfectCompletenessQPCP.mergeWires emb w_m v_m)
            (Results.PerfectCompletenessQPCP.mergeWires emb w_base v₂) = 0 := by
        intro w_base w_m v_m hne
        have hex : ∃ i : Fin K, w_m i ≠ w_base i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨i, hi⟩
        refine evalTemplateStep_eq_zero_of_ne_preserved V
          (stepPreservesWire_of_disjoint (hC g List.mem_cons_self i)) ?_
        simpa [Results.PerfectCompletenessQPCP.mergeWires_wires] using hi
      rw [Finset.sum_eq_single u (fun w_m _ hne => Finset.sum_eq_zero fun v_m _ => by
        change _ * Results.PerfectCompletenessQPCP.evalTemplateStep V g (Results.PerfectCompletenessQPCP.mergeWires emb w_m v_m) _ = 0
        rw [hkill u w_m v_m hne, mul_zero]) (by simp)]
      conv_rhs =>
        rw [Finset.sum_eq_single u' (fun w_m _ hne => Finset.sum_eq_zero fun v_m _ => by
          change _ * Results.PerfectCompletenessQPCP.evalTemplateStep V g (Results.PerfectCompletenessQPCP.mergeWires emb w_m v_m) _ = 0
          rw [hkill u' w_m v_m hne, mul_zero]) (by simp)]
      refine Finset.sum_congr rfl fun v_m _ => ?_
      change Results.PerfectCompletenessQPCP.evalTemplateCircuit V rest _
          (Results.PerfectCompletenessQPCP.mergeWires emb u v_m) *
        Results.PerfectCompletenessQPCP.evalTemplateStep V g
          (Results.PerfectCompletenessQPCP.mergeWires emb u v_m) _ =
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V rest _
          (Results.PerfectCompletenessQPCP.mergeWires emb u' v_m) *
        Results.PerfectCompletenessQPCP.evalTemplateStep V g
          (Results.PerfectCompletenessQPCP.mergeWires emb u' v_m) _
      rw [ih (fun g' hg' => hC g' (List.mem_cons_of_mem g hg')) v₁ v_m,
        evalTemplateStep_mergeWires_disjoint V emb (hC g List.mem_cons_self) u u' v_m v₂]

/-- Finite-dimensional unitary subspace-restriction lemma: if `U ∈ unitaryGroup γ ℂ` maps
`Set.range emb` (`emb : β ↪ γ`) into `Set.range emb`, then the restricted matrix
`U_sub b₁ b₂ = U (emb b₁) (emb b₂)` is unitary AND `Uᴴ y (emb b) = 0` for all `y ∉ Set.range emb`. -/
theorem unitary_restrict_range {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (emb : β ↪ γ) {U : Matrix γ γ ℂ} (hU : U ∈ Matrix.unitaryGroup γ ℂ)
    (hfwd : ∀ (a : β) (y : γ), (∀ b : β, y ≠ emb b) → U y (emb a) = 0) :
    let U_sub : Matrix β β ℂ := Matrix.of fun b₁ b₂ => U (emb b₁) (emb b₂)
    U_sub ∈ Matrix.unitaryGroup β ℂ ∧
    (U_subᴴ * U_sub = 1 ∧ U_sub * U_subᴴ = 1) ∧
    ∀ (a : β) (y : γ), (∀ b : β, y ≠ emb b) → Uᴴ y (emb a) = 0 := by
  classical
  intro U_sub
  have hU_left : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_right : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hsub_left : U_subᴴ * U_sub = 1 := by
    ext b₁ b₂
    rw [Matrix.mul_apply]
    have hsum_eq :
        (∑ b : β, (U_subᴴ b₁ b) * U_sub b b₂) =
        ∑ y : γ, (Uᴴ (emb b₁) y) * U y (emb b₂) := by
      have hsub_entry : ∀ b : β, U_subᴴ b₁ b * U_sub b b₂ =
          (Uᴴ (emb b₁) (emb b)) * U (emb b) (emb b₂) := fun _ => rfl
      simp_rw [hsub_entry]
      rw [← Finset.sum_image (f := fun y => (Uᴴ (emb b₁) y) * U y (emb b₂))
        (fun _ _ _ _ h => emb.injective h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
      have hne : ∀ b : β, y ≠ emb b := fun b hb =>
        hnot (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb.symm⟩)
      rw [hfwd b₂ y hne, mul_zero]
    rw [hsum_eq, ← Matrix.mul_apply, hU_left]
    simp [Matrix.one_apply, emb.injective.eq_iff]
  have hsub_right : U_sub * U_subᴴ = 1 := mul_eq_one_comm.mp hsub_left
  have hsub_unit : U_sub ∈ Matrix.unitaryGroup β ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hsub_left
  refine ⟨hsub_unit, ⟨hsub_left, hsub_right⟩, fun a y₀ hy₀ => ?_⟩
  have hrow_full : (∑ y : γ, ‖U (emb a) y‖ ^ 2) = 1 := by
    have hd : (U * Uᴴ) (emb a) (emb a) = 1 := by rw [hU_right]; simp
    have hre := congrArg Complex.re hd
    rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : (U (emb a) y * Uᴴ y (emb a)).re = ‖U (emb a) y‖ ^ 2 := by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact h1.symm
  have hrow_sub : (∑ b : β, ‖U (emb a) (emb b)‖ ^ 2) = 1 := by
    have hd : (U_sub * U_subᴴ) a a = 1 := by rw [hsub_right]; simp
    have hre := congrArg Complex.re hd
    rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : (U_sub a b * U_subᴴ b a).re = ‖U (emb a) (emb b)‖ ^ 2 := by
      change (U (emb a) (emb b) * (starRingEnd ℂ) (U (emb a) (emb b))).re = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact h1.symm
  have himg_sum : (∑ y ∈ Finset.univ.image emb, ‖U (emb a) y‖ ^ 2) = 1 := by
    rw [Finset.sum_image fun _ _ _ _ h => emb.injective h]
    exact hrow_sub
  have hsdiff :
      (∑ y ∈ Finset.univ \ Finset.univ.image emb, ‖U (emb a) y‖ ^ 2) = 0 := by
    have hpart := Finset.sum_sdiff (s₁ := Finset.univ.image emb) (s₂ := Finset.univ)
      (f := fun y : γ => ‖U (emb a) y‖ ^ 2) (Finset.subset_univ _)
    linarith
  have hmem : y₀ ∈ Finset.univ \ Finset.univ.image emb := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₀, fun hm => ?_⟩
    rcases Finset.mem_image.mp hm with ⟨b, _, hb⟩
    exact hy₀ b hb.symm
  have hle0 : ‖U (emb a) y₀‖ ^ 2 ≤ 0 := by
    rw [← hsdiff]
    exact Finset.single_le_sum (f := fun y : γ => ‖U (emb a) y‖ ^ 2)
      (fun _ _ => sq_nonneg _) hmem
  have hn0 : ‖U (emb a) y₀‖ = 0 := by
    nlinarith [sq_nonneg ‖U (emb a) y₀‖, norm_nonneg (U (emb a) y₀)]
  rw [Matrix.conjTranspose_apply, norm_eq_zero.mp hn0, star_zero]

/-! ### Structured Decomposition of `mwWork` and Active Subspace Embedding `embStep` -/

/-- Structured view of the `mwWorkWidth q w L r₀ T`-qubit Stinespring ancilla register. -/
structure MWWorkStruct (q w L r₀ T : ℕ) where
  idx : QubitBasis r₀
  trials : Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)
  pathHit : Fin T → Bool
  firstHit : Fin T → Bool
  goodAcc : Bool
  actRef : QubitBasis q
  actPf : QubitBasis q

/-- Encode `MWWorkStruct` onto `QubitBasis (mwWorkWidth q w L r₀ T)`. -/
def encodeMwWork {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) :
    QubitBasis (mwWorkWidth q w L r₀ T) :=
  fun i =>
    if h1 : i.val < r₀ then
      st.idx ⟨i.val, h1⟩
    else if h2 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L then
      have hWd : 0 < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L := by
        unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega
      let k := i.val - r₀
      st.trials ⟨k / Results.PerfectCompletenessQPCP.dummyTrialWidth q w L,
          (Nat.div_lt_iff_lt_mul hWd).mpr (by omega)⟩
        ⟨k % Results.PerfectCompletenessQPCP.dummyTrialWidth q w L, Nat.mod_lt k hWd⟩
    else if h3 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T then
      st.pathHit ⟨i.val - (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L), by omega⟩
    else if h4 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T then
      st.firstHit ⟨i.val - (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T), by omega⟩
    else if _ : i.val = r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T then
      st.goodAcc
    else if h6 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q then
      st.actRef ⟨i.val - (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1), by omega⟩
    else
      st.actPf ⟨i.val - (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q), by
        have := i.isLt; unfold mwWorkWidth at this; omega⟩

/-- Decode `QubitBasis (mwWorkWidth q w L r₀ T)` into `MWWorkStruct`. -/
def decodeMwWork {q w L r₀ T : ℕ} (wk : QubitBasis (mwWorkWidth q w L r₀ T)) :
    MWWorkStruct q w L r₀ T :=
  { idx := fun b => wk ⟨b.val, by unfold mwWorkWidth; omega⟩
    trials := fun t u => wk ⟨r₀ + (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val), by
      have := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt; unfold mwWorkWidth; omega⟩
    pathHit := fun t => wk ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val, by
      unfold mwWorkWidth; omega⟩
    firstHit := fun t => wk ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val, by
      unfold mwWorkWidth; omega⟩
    goodAcc := wk ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T, by
      unfold mwWorkWidth; omega⟩
    actRef := fun s => wk ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val, by
      unfold mwWorkWidth; omega⟩
    actPf := fun s => wk ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val, by
      unfold mwWorkWidth; omega⟩ }

/-- Bijection `MWWorkStruct q w L r₀ T ≃ QubitBasis (mwWorkWidth q w L r₀ T)`. -/
def mwWorkEquiv (q w L r₀ T : ℕ) :
    MWWorkStruct q w L r₀ T ≃ QubitBasis (mwWorkWidth q w L r₀ T) where
  toFun := encodeMwWork
  invFun := decodeMwWork
  left_inv st := by
    have hWd : 0 < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L := by unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega
    cases st with
    | mk idx tr ph fh ga ar ap =>
      dsimp [decodeMwWork, encodeMwWork]
      congr 1
      · funext b; simp [b.isLt]
      · funext t u
        have h1 : ¬ (r₀ + (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) < r₀) := by omega
        have hlt := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
        have h2 : r₀ + (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L := by omega
        have hsub : r₀ + (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) - r₀ = t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val := by omega
        simp only [h1, h2, ↓reduceDIte, hsub]
        have hdiv : (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) / Results.PerfectCompletenessQPCP.dummyTrialWidth q w L = t.val := by
          rw [Nat.mul_comm t.val (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L), Nat.mul_add_div hWd, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
        have hmod : (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) % Results.PerfectCompletenessQPCP.dummyTrialWidth q w L = u.val := by
          rw [Nat.mul_comm t.val (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L), Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
        congr 1 <;> exact Fin.ext (by assumption)
      · funext t
        have h1 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val < r₀) := by omega
        have h2 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        exact congrArg ph (Fin.ext (by dsimp; omega))
      · funext t
        have h1 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val < r₀) := by omega
        have h2 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T) := by omega
        have h4 : r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        exact congrArg fh (Fin.ext (by dsimp; omega))
      · have h1 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T < r₀) := by omega
        have h2 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T) := by omega
        have h4 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
      · funext s
        have h1 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀) := by omega
        have h2 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T) := by omega
        have h4 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        have h5 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val = r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        have h6 : r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q := by omega
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
        exact congrArg ar (Fin.ext (by dsimp; omega))
      · funext s
        have h1 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀) := by omega
        have h2 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T) := by omega
        have h4 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        have h5 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val = r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        have h6 : ¬ (r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q) := by omega
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
        exact congrArg ap (Fin.ext (by dsimp; omega))
  right_inv wk := by
    have hWd : 0 < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L := by unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega
    funext i
    dsimp [encodeMwWork, decodeMwWork]
    by_cases h1 : i.val < r₀
    · simp [h1]
    · by_cases h2 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext
        dsimp
        have hdm := Nat.div_add_mod (i.val - r₀) (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)
        rw [Nat.mul_comm] at hdm; omega
      · by_cases h3 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T
        · simp only [h1, h2, h3, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · by_cases h4 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · by_cases h5 : i.val = r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T
            · simp only [h1, h2, h3, h4, ↓reduceDIte]
              rw [dite_eq_left_iff.mpr fun h => False.elim (h h5)]
              congr 1; exact Fin.ext h5.symm
            · by_cases h6 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q
              · simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              · simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)

instance instFintypeMWWorkStruct (q w L r₀ T : ℕ) : Fintype (MWWorkStruct q w L r₀ T) :=
  Fintype.ofEquiv (QubitBasis (mwWorkWidth q w L r₀ T)) (mwWorkEquiv q w L r₀ T).symm

/-- All-zero `MWWorkStruct`. -/
instance instDecidableEqMWWorkStruct (q w L r₀ T : ℕ) :
    DecidableEq (MWWorkStruct q w L r₀ T) :=
  Equiv.decidableEq (mwWorkEquiv q w L r₀ T)

def initMwWork (q w L r₀ T : ℕ) : MWWorkStruct q w L r₀ T where
  idx := zeroQubits r₀
  trials := fun _ => zeroQubits (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)
  pathHit := fun _ => false
  firstHit := fun _ => false
  goodAcc := false
  actRef := zeroQubits q
  actPf := zeroQubits q

@[simp]
lemma encodeMwWork_init (q w L r₀ T : ℕ) :
    encodeMwWork (initMwWork q w L r₀ T) = zeroQubits (mwWorkWidth q w L r₀ T) := by
  funext i
  dsimp [encodeMwWork, initMwWork, zeroQubits]
  split_ifs <;> rfl

/-- Acceptance predicate on `mwWork` measured by `mwMeasGoodCopyCircuit`:
`goodAcc == true` and all `2 * q` active Bell-measurement wires (`actRef`, `actPf`) are `false`. -/
def isGoodWk {q w L r₀ T : ℕ} (wk : QubitBasis (mwWorkWidth q w L r₀ T)) : Bool :=
  let st := decodeMwWork wk
  st.goodAcc && decide (∀ s : Fin q, st.actRef s = false ∧ st.actPf s = false)

/-- Overwrite the `q`-bit Bell-environment half of a dummy-trial bitstring `tr` with `newEnv`. -/
def setEnvDummy {q w L : ℕ}
    (tr : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (newEnv : QubitBasis q) :
    QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
  let p := Results.PerfectCompletenessQPCP.decodeDummyWires tr
  Results.PerfectCompletenessQPCP.encodeDummyWires (p.1, (p.2.1, (p.2.2.1, newEnv)))

@[simp]
lemma decodeDummyWires_setEnvDummy {q w L : ℕ}
    (tr : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) (newEnv : QubitBasis q) :
    Results.PerfectCompletenessQPCP.decodeDummyWires (setEnvDummy tr newEnv) =
      let p := Results.PerfectCompletenessQPCP.decodeDummyWires tr
      (p.1, (p.2.1, (p.2.2.1, newEnv))) :=
  (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv _

/-- Canonical wire configuration on `strongVerTotalWires M q w L r₀ T N_half` with `cleanScratch = 0`
and fixed selection outcome `d`. -/
def mkStrongVerState {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (oneBit outBit : Bool)
    (meas stay : Fin (2 * N_half) → Bool)
    (dp : (Fin (2 * N_half + 1) × Fin (2 * N_half + 1)) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T))
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    QubitBasis (strongVerTotalWires M q w L r₀ T N_half) :=
  let W₀ := baseSelWires M q w L r₀
  let baseBits := Results.PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
  fun z =>
    if h0 : z.val < W₀ then
      if z.val = (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val then oneBit
      else if z.val = (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val then outBit
      else baseBits ⟨z.val, h0⟩
    else if h1 : z.val < offCleanScr M q w L r₀ T then
      wk ⟨z.val - offMwWork M q w L r₀, by dsimp only [W₀] at h0; unfold offCleanScr at h1; unfold offMwWork at h1 ⊢; omega⟩
    else if h2 : z.val < offMwDeferred M q w L r₀ T then
      false
    else if h3 : z.val < offMwStay M q w L r₀ T N_half then
      meas ⟨z.val - offMwDeferred M q w L r₀ T, by unfold offMwStay offMwMeas at h3; omega⟩
    else if h4 : z.val < offMwDP M q w L r₀ T N_half then
      stay ⟨z.val - offMwStay M q w L r₀ T N_half, by unfold offMwDP at h4; omega⟩
    else if h5 : z.val < strongSelTotalWires M q w L r₀ T N_half then
      let m := 2 * N_half + 1
      let hm : 0 < m := by omega
      let k := z.val - offMwDP M q w L r₀ T N_half
      have hk : k < m * m := by
        have hend := offMwDP_end M q w L r₀ T N_half
        dsimp [m]; omega
      dp (⟨k / m, (Nat.div_lt_iff_lt_mul hm).mpr hk⟩, ⟨k % m, Nat.mod_lt k hm⟩)
    else
      u_pf ⟨z.val - strongSelTotalWires M q w L r₀ T N_half, by
        have := z.isLt; unfold strongVerTotalWires at this; omega⟩

/-- Active-step subspace embedding `(wk, u_pf) ↦ mkStrongVerState d false false meas 0 0 wk u_pf`. -/
def embStep {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool) :
    (QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) ↪
      QubitBasis (strongVerTotalWires M q w L r₀ T N_half) where
  toFun p := mkStrongVerState d false false meas (fun _ => false) (fun _ => false) p.1 p.2
  inj' p₁ p₂ h := by
    refine Prod.ext (funext fun i => ?_) (funext fun a => ?_)
    · have hi := congrFun h (mwWorkWire M q w L r₀ T N_half i)
      have hn0 : ¬ ((mwWorkWire M q w L r₀ T N_half i).val < baseSelWires M q w L r₀) := by
        simp [mwWorkWire, offMwWork]
      have h1 : (mwWorkWire M q w L r₀ T N_half i).val < offCleanScr M q w L r₀ T := by
        simp [mwWorkWire, offCleanScr]
      unfold mkStrongVerState at hi; dsimp only at hi
      simp only [hn0, h1, ↓reduceDIte] at hi
      have hidx : (⟨(mwWorkWire M q w L r₀ T N_half i).val - offMwWork M q w L r₀, by simp [mwWorkWire]⟩ : Fin (mwWorkWidth q w L r₀ T)) = i := Fin.ext (by simp [mwWorkWire])
      simpa [hidx] using hi
    · have ha := congrFun h (strongVerProofWire M q w L r₀ T N_half a)
      have hpv : (strongVerProofWire M q w L r₀ T N_half a).val =
          strongSelTotalWires M q w L r₀ T N_half + a.val := rfl
      have h2_end := offMwDP_end M q w L r₀ T N_half
      unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork at h2_end
      have hn0 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < baseSelWires M q w L r₀) := by
        rw [hpv]; omega
      have hn1 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < offCleanScr M q w L r₀ T) := by
        rw [hpv]; unfold offCleanScr offMwWork; omega
      have hn2 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < offMwDeferred M q w L r₀ T) := by
        rw [hpv]; unfold offMwDeferred offCleanScr offMwWork; omega
      have hn3 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < offMwStay M q w L r₀ T N_half) := by
        rw [hpv]; unfold offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega
      have hn4 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < offMwDP M q w L r₀ T N_half) := by
        rw [hpv]; unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega
      have hn5 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val <
          strongSelTotalWires M q w L r₀ T N_half) := by
        rw [hpv]; omega
      unfold mkStrongVerState at ha; dsimp only at ha
      simp only [hn0, hn1, hn2, hn3, hn4, hn5, ↓reduceDIte] at ha
      have hidx : (⟨(strongVerProofWire M q w L r₀ T N_half a).val - strongSelTotalWires M q w L r₀ T N_half, by dsimp [strongVerProofWire]; omega⟩ : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) = a := Fin.ext (by dsimp [strongVerProofWire]; omega)
      simpa [hidx] using ha

@[simp]
lemma embStep_apply {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    embStep d meas p =
      mkStrongVerState d false false meas (fun _ => false) (fun _ => false) p.1 p.2 := rfl

section MkStrongVerStateSimp

variable {M q w L r₀ T N_half : ℕ}
  (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
  (oneBit outBit : Bool)
  (meas stay : Fin (2 * N_half) → Bool)
  (dp : (Fin (2 * N_half + 1) × Fin (2 * N_half + 1)) → Bool)
  (wk : QubitBasis (mwWorkWidth q w L r₀ T))
  (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))

@[simp]
lemma mkStrongVerState_one :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (strongVerOneWire M q w L r₀ T N_half) = oneBit := by
  have hlt : (strongVerOneWire M q w L r₀ T N_half).val < baseSelWires M q w L r₀ :=
    (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
  unfold mkStrongVerState; dsimp only
  have heq : (strongVerOneWire M q w L r₀ T N_half).val =
      (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val := rfl
  simp only [hlt, ↓reduceDIte]; simp only [heq, ↓reduceIte]

@[simp]
lemma mkStrongVerState_naOut :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (strongVerNAOutWire M q w L r₀ T N_half) = outBit := by
  have hlt : (strongVerNAOutWire M q w L r₀ T N_half).val < baseSelWires M q w L r₀ :=
    (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).isLt
  have hne : (strongVerNAOutWire M q w L r₀ T N_half).val ≠
      (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerNAOutWire, embBaseToStrongVer, Results.PerfectCompletenessQPCP.selNAOutWire,
      Results.PerfectCompletenessQPCP.selOneWire, Results.PerfectCompletenessQPCP.offCtrlConsts,
      Results.PerfectCompletenessQPCP.offNAOut]
  unfold mkStrongVerState; dsimp only
  have heq : (strongVerNAOutWire M q w L r₀ T N_half).val =
      (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val := rfl
  simp only [hlt, ↓reduceDIte]; simp only [hne, ↓reduceIte]; simp only [heq, ↓reduceIte]

@[simp]
lemma mkStrongVerState_naQuery
    (a : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) (bit : Fin L) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (strongVerNAQueryWire M q w L r₀ T N_half a bit) =
    Results.PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
      (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit) := by
  have hlt : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
    (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
  have hab := Results.PerfectCompletenessQPCP.pairIdx_lt a.isLt bit.isLt
  have hne1 : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val ≠
      (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerNAQueryWire, embBaseToStrongVer, Results.PerfectCompletenessQPCP.selNAQueryWire,
      Results.PerfectCompletenessQPCP.selOneWire, Results.PerfectCompletenessQPCP.offCtrlConsts,
      Results.PerfectCompletenessQPCP.offNAOut]; omega
  have hne2 : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val ≠
      (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerNAQueryWire, embBaseToStrongVer, Results.PerfectCompletenessQPCP.selNAQueryWire,
      Results.PerfectCompletenessQPCP.selNAOutWire, Results.PerfectCompletenessQPCP.offNAOut]; omega
  unfold mkStrongVerState; dsimp only
  simp only [hlt, ↓reduceDIte, hne1, hne2, ↓reduceIte]
  rfl

@[simp]
lemma mkStrongVerState_path (r : Fin (2 ^ r₀)) (s : Fin q) (bit : Fin L) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (strongVerPathWire M q w L r₀ T N_half r s bit) =
    Results.PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
      (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit) := by
  have hlt : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
    (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
  have hne1 : (strongVerPathWire M q w L r₀ T N_half r s bit).val ≠
      (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerPathWire, embBaseToStrongVer, Results.PerfectCompletenessQPCP.selPathWire,
      Results.PerfectCompletenessQPCP.selDummyBlockWire, Results.PerfectCompletenessQPCP.selOneWire,
      Results.PerfectCompletenessQPCP.offSelDummy, Results.PerfectCompletenessQPCP.offCtrlConsts,
      Results.PerfectCompletenessQPCP.offNAOut]; omega
  have hne2 : (strongVerPathWire M q w L r₀ T N_half r s bit).val ≠
      (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerPathWire, embBaseToStrongVer, Results.PerfectCompletenessQPCP.selPathWire,
      Results.PerfectCompletenessQPCP.selDummyBlockWire, Results.PerfectCompletenessQPCP.selNAOutWire,
      Results.PerfectCompletenessQPCP.offSelDummy, Results.PerfectCompletenessQPCP.offCtrlConsts,
      Results.PerfectCompletenessQPCP.offNAOut]; omega
  unfold mkStrongVerState; dsimp only
  simp only [hlt, ↓reduceDIte, hne1, hne2, ↓reduceIte]
  rfl

@[simp]
lemma mkStrongVerState_mwWork (i : Fin (mwWorkWidth q w L r₀ T)) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (mwWorkWire M q w L r₀ T N_half i) = wk i := by
  have hn0 : ¬ ((mwWorkWire M q w L r₀ T N_half i).val < baseSelWires M q w L r₀) := by
    simp [mwWorkWire, offMwWork]
  have h1 : (mwWorkWire M q w L r₀ T N_half i).val < offCleanScr M q w L r₀ T := by
    simp [mwWorkWire, offCleanScr]
  unfold mkStrongVerState; dsimp only
  simp only [hn0, h1, ↓reduceDIte]
  congr 1; ext; simp [mwWorkWire]

lemma mkStrongVerState_cleanScr {z : Fin (strongVerTotalWires M q w L r₀ T N_half)}
    (hlo : offCleanScr M q w L r₀ T ≤ z.val) (hhi : z.val < offMwDeferred M q w L r₀ T) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf z = false := by
  have hn0 : ¬ (z.val < baseSelWires M q w L r₀) := by
    unfold offCleanScr offMwWork at hlo; omega
  have hn1 : ¬ (z.val < offCleanScr M q w L r₀ T) := by omega
  unfold mkStrongVerState; dsimp only
  simp [hn0, hn1, hhi]

@[simp]
lemma mkStrongVerState_mwMeas (step : Fin (2 * N_half)) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (mwMeasWire M q w L r₀ T N_half step) = meas step := by
  have hn0 : ¬ ((mwMeasWire M q w L r₀ T N_half step).val < baseSelWires M q w L r₀) := by
    simp [mwMeasWire, offMwMeas, offMwDeferred, offCleanScr, offMwWork]; omega
  have hn1 : ¬ ((mwMeasWire M q w L r₀ T N_half step).val < offCleanScr M q w L r₀ T) := by
    simp [mwMeasWire, offMwMeas, offMwDeferred]; omega
  have hn2 : ¬ ((mwMeasWire M q w L r₀ T N_half step).val < offMwDeferred M q w L r₀ T) := by
    simp [mwMeasWire, offMwMeas]
  have h3 : (mwMeasWire M q w L r₀ T N_half step).val < offMwStay M q w L r₀ T N_half := by
    simp [mwMeasWire, offMwStay]
  unfold mkStrongVerState; dsimp only
  simp only [hn0, hn1, hn2, h3, ↓reduceDIte]
  congr 1; ext; simp [mwMeasWire]

@[simp]
lemma mkStrongVerState_mwStay (step : Fin (2 * N_half)) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (mwStayWire M q w L r₀ T N_half step) = stay step := by
  have hn0 : ¬ ((mwStayWire M q w L r₀ T N_half step).val < baseSelWires M q w L r₀) := by
    simp [mwStayWire, offMwStay, offMwMeas, offMwDeferred, offCleanScr, offMwWork]; omega
  have hn1 : ¬ ((mwStayWire M q w L r₀ T N_half step).val < offCleanScr M q w L r₀ T) := by
    simp [mwStayWire, offMwStay, offMwMeas, offMwDeferred]; omega
  have hn2 : ¬ ((mwStayWire M q w L r₀ T N_half step).val < offMwDeferred M q w L r₀ T) := by
    simp [mwStayWire, offMwStay, offMwMeas]; omega
  have hn3 : ¬ ((mwStayWire M q w L r₀ T N_half step).val < offMwStay M q w L r₀ T N_half) := by
    simp [mwStayWire]
  have h4 : (mwStayWire M q w L r₀ T N_half step).val < offMwDP M q w L r₀ T N_half := by
    simp [mwStayWire, offMwDP]
  unfold mkStrongVerState; dsimp only
  simp only [hn0, hn1, hn2, hn3, h4, ↓reduceDIte]
  congr 1; ext; simp [mwStayWire]

@[simp]
lemma mkStrongVerState_mwDP (p : Fin (2 * N_half + 1) × Fin (2 * N_half + 1)) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (mwDPWire M q w L r₀ T N_half p) = dp p := by
  let m := 2 * N_half + 1
  have hm : 0 < m := by omega
  have hlt_p := Results.PerfectCompletenessQPCP.pairIdx_lt p.1.isLt p.2.isLt
  have hend := offMwDP_end M q w L r₀ T N_half
  have hn0 : ¬ ((mwDPWire M q w L r₀ T N_half p).val < baseSelWires M q w L r₀) := by
    simp [mwDPWire, offMwDP, offMwStay, offMwMeas, offMwDeferred, offCleanScr, offMwWork]; omega
  have hn1 : ¬ ((mwDPWire M q w L r₀ T N_half p).val < offCleanScr M q w L r₀ T) := by
    simp [mwDPWire, offMwDP, offMwStay, offMwMeas, offMwDeferred]; omega
  have hn2 : ¬ ((mwDPWire M q w L r₀ T N_half p).val < offMwDeferred M q w L r₀ T) := by
    simp [mwDPWire, offMwDP, offMwStay, offMwMeas]; omega
  have hn3 : ¬ ((mwDPWire M q w L r₀ T N_half p).val < offMwStay M q w L r₀ T N_half) := by
    simp [mwDPWire, offMwDP]; omega
  have hn4 : ¬ ((mwDPWire M q w L r₀ T N_half p).val < offMwDP M q w L r₀ T N_half) := by
    simp [mwDPWire]
  have h5 : (mwDPWire M q w L r₀ T N_half p).val < strongSelTotalWires M q w L r₀ T N_half := by
    simp [mwDPWire]; omega
  unfold mkStrongVerState; dsimp only
  simp only [hn0, hn1, hn2, hn3, hn4, h5, ↓reduceDIte]
  have hsub : (mwDPWire M q w L r₀ T N_half p).val - offMwDP M q w L r₀ T N_half =
      p.1.val * m + p.2.val := by
    simp [mwDPWire, m]
  have hdiv : ((mwDPWire M q w L r₀ T N_half p).val - offMwDP M q w L r₀ T N_half) / m = p.1.val := by
    rw [hsub, Nat.mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
  have hmod : ((mwDPWire M q w L r₀ T N_half p).val - offMwDP M q w L r₀ T N_half) % m = p.2.val := by
    rw [hsub, Nat.mul_comm p.1.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  congr 1; exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

@[simp]
lemma mkStrongVerState_proof
    (a : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (strongVerProofWire M q w L r₀ T N_half a) = u_pf a := by
  have hpv : (strongVerProofWire M q w L r₀ T N_half a).val =
      strongSelTotalWires M q w L r₀ T N_half + a.val := rfl
  have h2_end := offMwDP_end M q w L r₀ T N_half
  unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork at h2_end
  have hn0 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < baseSelWires M q w L r₀) := by
    rw [hpv]; omega
  have hn1 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < offCleanScr M q w L r₀ T) := by
    rw [hpv]; unfold offCleanScr offMwWork; omega
  have hn2 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < offMwDeferred M q w L r₀ T) := by
    rw [hpv]; unfold offMwDeferred offCleanScr offMwWork; omega
  have hn3 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < offMwStay M q w L r₀ T N_half) := by
    rw [hpv]; unfold offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega
  have hn4 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val < offMwDP M q w L r₀ T N_half) := by
    rw [hpv]; unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega
  have hn5 : ¬ ((strongVerProofWire M q w L r₀ T N_half a).val <
      strongSelTotalWires M q w L r₀ T N_half) := by
    rw [hpv]; omega
  unfold mkStrongVerState; dsimp only
  simp only [hn0, hn1, hn2, hn3, hn4, hn5, ↓reduceDIte]
  congr 1; ext; dsimp; omega

-- Link sub-wires of `mwWork` to `mwWorkWire` & `decodeMwWork`!
lemma mwIdxWire_eq_mwWorkWire (b : Fin r₀) :
    mwIdxWire M q w L r₀ T N_half b =
      mwWorkWire M q w L r₀ T N_half ⟨b.val, by unfold mwWorkWidth; omega⟩ := rfl

lemma mwTrialWire_eq_mwWorkWire (t : Fin T)
    (u : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    mwTrialWire M q w L r₀ T N_half t u =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val), by
          have := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwTrialWire, mwWorkWire, offMwTrials, offMwIdx]; omega

lemma mwPathHitWire_eq_mwWorkWire (t : Fin T) :
    mwPathHitWire M q w L r₀ T N_half t =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwPathHitWire, mwWorkWire, offMwPathHit, offMwTrials, offMwIdx]; omega

lemma mwFirstHitWire_eq_mwWorkWire (t : Fin T) :
    mwFirstHitWire M q w L r₀ T N_half t =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwFirstHitWire, mwWorkWire, offMwFirstHit, offMwPathHit, offMwTrials, offMwIdx]; omega

lemma mwGoodAccWire_eq_mwWorkWire :
    mwGoodAccWire M q w L r₀ T N_half =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwGoodAccWire, mwWorkWire, offMwGoodAcc, offMwFirstHit, offMwPathHit, offMwTrials,
    offMwIdx]; omega

lemma mwActBellWire_eq_mwWorkWire (k : Fin (2 * q)) :
    mwActBellWire M q w L r₀ T N_half k =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + k.val, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwActBellWire, mwWorkWire, offMwActBell, offMwGoodAcc, offMwFirstHit, offMwPathHit,
    offMwTrials, offMwIdx]; omega

end MkStrongVerStateSimp

/-! ### Classicality and Exact Action of `mwRoutingFullCircuit` -/

lemma isClassicalCircuit_compCurPathCircuit (M q w L r₀ T N_half : ℕ) :
    Results.PerfectCompletenessQPCP.IsClassicalCircuit (compCurPathCircuit M q w L r₀ T N_half) := by
  unfold compCurPathCircuit
  refine Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun r _ => ?_
  dsimp only
  refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_append ?hcomp ?_)
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_reverse ?hcomp)
  case hcomp =>
    refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append ?_
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _)
    refine Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun b _ g hg => ?_
    split_ifs at hg
    · simp only [List.mem_singleton] at hg; subst hg; rfl
    · exact False.elim (List.not_mem_nil hg)
  · refine Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun s _ g hg => ?_
    rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩; rfl

lemma isClassicalCircuit_mwRoutingFullCircuit (M q w L r₀ T N_half : ℕ) :
    Results.PerfectCompletenessQPCP.IsClassicalCircuit (mwRoutingFullCircuit M q w L r₀ T N_half) := by
  unfold mwRoutingFullCircuit
  refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_append
      (isClassicalCircuit_compCurPathCircuit M q w L r₀ T N_half) ?_)
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_reverse
      (isClassicalCircuit_compCurPathCircuit M q w L r₀ T N_half))
  refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_append
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_append ?_ ?_) ?_) ?_
  · unfold mwPathHitCircuit
    exact Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun _ _ =>
      Results.PerfectCompletenessQPCP.isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _
  · unfold mwFirstHitCircuit
    refine Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun t _ => ?_
    dsimp only
    refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_append
        (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _) ?_)
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_reverse
        (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _))
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
  · unfold mwSelectTrialRefCircuit
    refine Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun t _ => ?_
    dsimp only
    refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append ?_
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun _ _ =>
        Results.PerfectCompletenessQPCP.isClassicalCircuit_cswapCircuit _ _ _ _ _ _)
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
  · unfold mwRouteProofCircuit
    refine Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun s _ =>
      Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun a _ => ?_
    dsimp only
    refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_append
        (Results.PerfectCompletenessQPCP.isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _)
        (Results.PerfectCompletenessQPCP.isClassicalCircuit_cswapCircuit _ _ _ _ _ _))
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_reverse
        (Results.PerfectCompletenessQPCP.isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _))

/-- Mathematical state transformation performed by `mwSelectTrialRefCircuit` on
`(goodAcc, trials, actRef)` given fixed `firstHit : Fin T → Bool`. -/
def runSelectTrialRefPure {q w L T : ℕ} (firstHit : Fin T → Bool)
    (init : Bool × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q) :
    Bool × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q :=
  (List.finRange T).foldl
    (fun ⟨ga, tr, ar⟩ t =>
      if firstHit t then
        let dec := Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)
        (xor dec.2.1.2.1 ga,
         fun t' => if t' = t then setEnvDummy (tr t) ar else tr t',
         dec.2.2.2)
      else (ga, tr, ar))
    init

/-- Mathematical state transformation performed by `mwRouteProofCircuit` on `(actPf, u_pf)` given
injective slot map `slot_r : Fin q ↪ Fin q'`. -/
def runRouteProofPure {q q' : ℕ} (slot_r : Fin q ↪ Fin q')
    (init : QubitBasis q × QubitBasis q') : QubitBasis q × QubitBasis q' :=
  (List.finRange q).foldl
    (fun ⟨ap, up⟩ s =>
      let a := slot_r s
      (updateWire ap s (up a), updateWire up a (ap s)))
    init

/-- Closed-form routed `(MWWorkStruct, QubitBasis q')` produced by `mwRoutingFullCircuit` on any
active-subspace basis state `(st, u_pf)` for valid selection outcomes `d`. -/
def routedStatePure {M q w L r₀ T : ℕ} (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    MWWorkStruct q w L r₀ T ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) :=
  let r : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
  let S_r := Results.PerfectCompletenessQPCP.pathOfValidDummy (d r) (hd r)
  let ph : Fin T → Bool := fun t =>
    xor (decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (st.trials t)).1 =
          Results.PerfectCompletenessQPCP.encodePathBits L S_r))
      (st.pathHit t)
  let fh : Fin T → Bool := fun t =>
    xor (decide (ph t = true ∧ ∀ i : Fin T, i.val < t.val → ph i = false))
      (st.firstHit t)
  let ⟨ga', tr', ar'⟩ := runSelectTrialRefPure fh (st.goodAcc, st.trials, st.actRef)
  let slot_r := Results.PerfectCompletenessQPCP.selRoundSlotOf 0 hML d hd r
  let ⟨ap', up'⟩ := runRouteProofPure slot_r (st.actPf, u_pf)
  ({ idx := st.idx
     trials := tr'
     pathHit := ph
     firstHit := fh
     goodAcc := ga'
     actRef := ar'
     actPf := ap' }, up')


/-! ### Wire-Update Helpers on `embStep` and `withCurPath` -/

/-- Overlay `curP : QubitBasis (q * L)` onto the `scrCurPath` scratch block `[offScrCurPath, + q * L)`. -/
def withCurPath {M q w L r₀ T N_half : ℕ}
    (curP : QubitBasis (q * L))
    (x : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)) :
    QubitBasis (strongVerTotalWires M q w L r₀ T N_half) :=
  fun z =>
    if h1 : offScrCurPath M q w L r₀ T ≤ z.val then
      if h2 : z.val < offScrCurPath M q w L r₀ T + q * L then
        curP ⟨z.val - offScrCurPath M q w L r₀ T, by omega⟩
      else x z
    else x z

@[simp]
lemma withCurPath_scrCurPathFlat {M q w L r₀ T N_half : ℕ}
    (curP : QubitBasis (q * L))
    (x : QubitBasis (strongVerTotalWires M q w L r₀ T N_half))
    (k : Fin (q * L)) :
    withCurPath curP x (scrCurPathFlatWire M q w L r₀ T N_half k) = curP k := by
  have h1 : offScrCurPath M q w L r₀ T ≤ (scrCurPathFlatWire M q w L r₀ T N_half k).val := by
    simp [scrCurPathFlatWire]
  have h2 : (scrCurPathFlatWire M q w L r₀ T N_half k).val <
      offScrCurPath M q w L r₀ T + q * L := by
    simp [scrCurPathFlatWire]
  unfold withCurPath
  simp only [h1, h2, ↓reduceDIte]
  congr 1; ext; simp [scrCurPathFlatWire]

lemma withCurPath_other {M q w L r₀ T N_half : ℕ}
    (curP : QubitBasis (q * L))
    (x : QubitBasis (strongVerTotalWires M q w L r₀ T N_half))
    {z : Fin (strongVerTotalWires M q w L r₀ T N_half)}
    (hz : z.val < offScrCurPath M q w L r₀ T ∨ offScrCurPath M q w L r₀ T + q * L ≤ z.val) :
    withCurPath curP x z = x z := by
  unfold withCurPath
  rcases hz with hlt | hge
  · have hn1 : ¬ (offScrCurPath M q w L r₀ T ≤ z.val) := by omega
    simp [hn1]
  · by_cases h1 : offScrCurPath M q w L r₀ T ≤ z.val
    · have hn2 : ¬ (z.val < offScrCurPath M q w L r₀ T + q * L) := by omega
      simp [h1, hn2]
    · simp [h1]

lemma withCurPath_zero_embStep {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T))
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    withCurPath (zeroQubits (q * L)) (embStep d meas (wk, u_pf)) = embStep d meas (wk, u_pf) := by
  funext z
  by_cases hin : offScrCurPath M q w L r₀ T ≤ z.val ∧ z.val < offScrCurPath M q w L r₀ T + q * L
  · unfold withCurPath
    simp only [hin.1, hin.2, ↓reduceDIte]
    have h1_end := offScrZero_end M q w L r₀ T
    unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL at h1_end
    have hlo : offCleanScr M q w L r₀ T ≤ z.val := by
      unfold offScrCurPath offScrPrefR0 at hin; omega
    have hhi : z.val < offMwDeferred M q w L r₀ T := by omega
    exact (mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) wk u_pf
      hlo hhi).symm
  · refine withCurPath_other _ _ ?_
    by_cases h1 : offScrCurPath M q w L r₀ T ≤ z.val
    · exact Or.inr (Nat.le_of_not_lt fun h2 => hin ⟨h1, h2⟩)
    · exact Or.inl (Nat.lt_of_not_le h1)

lemma updateWire_withCurPath_comm {M q w L r₀ T N_half : ℕ}
    (curP : QubitBasis (q * L))
    (x : QubitBasis (strongVerTotalWires M q w L r₀ T N_half))
    {w_idx : Fin (strongVerTotalWires M q w L r₀ T N_half)} (b : Bool)
    (hw : w_idx.val < offScrCurPath M q w L r₀ T ∨
      offScrCurPath M q w L r₀ T + q * L ≤ w_idx.val) :
    Results.PerfectCompletenessQPCP.updateWire (withCurPath curP x) w_idx b =
      withCurPath curP (Results.PerfectCompletenessQPCP.updateWire x w_idx b) := by
  funext z
  by_cases hzw : z = w_idx
  · subst hzw
    rw [withCurPath_other curP _ hw]
    simp [Results.PerfectCompletenessQPCP.updateWire]
  · by_cases h1 : offScrCurPath M q w L r₀ T ≤ z.val
    · by_cases h2 : z.val < offScrCurPath M q w L r₀ T + q * L
      · unfold withCurPath
        simp [Results.PerfectCompletenessQPCP.updateWire, hzw, h1, h2]
      · rw [withCurPath_other curP _ (Or.inr (Nat.le_of_not_lt h2))]
        simp [Results.PerfectCompletenessQPCP.updateWire, hzw,
          withCurPath_other curP x (Or.inr (Nat.le_of_not_lt h2))]
    · rw [withCurPath_other curP _ (Or.inl (Nat.lt_of_not_le h1))]
      simp [Results.PerfectCompletenessQPCP.updateWire, hzw,
        withCurPath_other curP x (Or.inl (Nat.lt_of_not_le h1))]

lemma updateWire_embStep_mwWork {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T))
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    (i : Fin (mwWorkWidth q w L r₀ T)) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (embStep d meas (wk, u_pf))
      (mwWorkWire M q w L r₀ T N_half i) b =
    embStep d meas (updateWire wk i b, u_pf) := by
  funext z
  simp only [embStep_apply]
  by_cases hzi : z = mwWorkWire M q w L r₀ T N_half i
  · subst hzi
    simp [Results.PerfectCompletenessQPCP.updateWire, mkStrongVerState_mwWork, updateWire]
  · simp only [Results.PerfectCompletenessQPCP.updateWire, hzi, ↓reduceIte]
    unfold mkStrongVerState; dsimp only
    by_cases h0 : z.val < baseSelWires M q w L r₀
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : z.val < offCleanScr M q w L r₀ T
      · simp only [h1, ↓reduceDIte]
        have hne_i : (⟨z.val - offMwWork M q w L r₀, by
            unfold offCleanScr at h1; unfold offMwWork at h1 ⊢; omega⟩ :
            Fin (mwWorkWidth q w L r₀ T)) ≠ i := fun heq => hzi (Fin.ext (by
          have hv := congrArg Fin.val heq
          dsimp [mwWorkWire] at hv ⊢
          unfold offMwWork at hv ⊢; omega))
        simp [updateWire, hne_i]
      · simp only [h1, ↓reduceDIte]

lemma updateWire_embStep_proof {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T))
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    (a : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (embStep d meas (wk, u_pf))
      (strongVerProofWire M q w L r₀ T N_half a) b =
    embStep d meas (wk, updateWire u_pf a b) := by
  funext z
  simp only [embStep_apply]
  by_cases hza : z = strongVerProofWire M q w L r₀ T N_half a
  · subst hza
    simp [Results.PerfectCompletenessQPCP.updateWire, mkStrongVerState_proof, updateWire]
  · simp only [Results.PerfectCompletenessQPCP.updateWire, hza, ↓reduceIte]
    unfold mkStrongVerState; dsimp only
    by_cases h0 : z.val < baseSelWires M q w L r₀
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : z.val < offCleanScr M q w L r₀ T
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : z.val < offMwDeferred M q w L r₀ T
        · simp only [h2, ↓reduceDIte]
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : z.val < offMwStay M q w L r₀ T N_half
          · simp only [h3, ↓reduceDIte]
          · simp only [h3, ↓reduceDIte]
            by_cases h4 : z.val < offMwDP M q w L r₀ T N_half
            · simp only [h4, ↓reduceDIte]
            · simp only [h4, ↓reduceDIte]
              by_cases h5 : z.val < strongSelTotalWires M q w L r₀ T N_half
              · simp only [h5, ↓reduceDIte]
              · simp only [h5, ↓reduceDIte]
                have hne_a : (⟨z.val - strongSelTotalWires M q w L r₀ T N_half, by
                    have := z.isLt; unfold strongVerTotalWires at this; omega⟩ :
                    Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) ≠ a :=
                  fun heq => hza (Fin.ext (by
                    have hv := congrArg Fin.val heq
                    dsimp [strongVerProofWire] at hv ⊢; omega))
                simp [updateWire, hne_a]

@[simp]
lemma decodeMwWork_encodeMwWork {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) :
    decodeMwWork (encodeMwWork st) = st :=
  (mwWorkEquiv q w L r₀ T).left_inv st

lemma encodeMwWork_idx {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (b : Fin r₀) :
    encodeMwWork st ⟨b.val, by unfold mwWorkWidth; omega⟩ = st.idx b :=
  congrFun (congrArg MWWorkStruct.idx (decodeMwWork_encodeMwWork st)) b

lemma encodeMwWork_trials {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T)
    (t : Fin T) (u : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    encodeMwWork st
      ⟨r₀ + (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val), by
        have := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt; unfold mwWorkWidth; omega⟩ =
    st.trials t u :=
  congrFun (congrFun (congrArg MWWorkStruct.trials (decodeMwWork_encodeMwWork st)) t) u

lemma encodeMwWork_pathHit {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (t : Fin T) :
    encodeMwWork st
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val, by
        unfold mwWorkWidth; omega⟩ = st.pathHit t :=
  congrFun (congrArg MWWorkStruct.pathHit (decodeMwWork_encodeMwWork st)) t

lemma encodeMwWork_firstHit {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (t : Fin T) :
    encodeMwWork st
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val, by
        unfold mwWorkWidth; omega⟩ = st.firstHit t :=
  congrFun (congrArg MWWorkStruct.firstHit (decodeMwWork_encodeMwWork st)) t

lemma encodeMwWork_goodAcc {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) :
    encodeMwWork st
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T, by
        unfold mwWorkWidth; omega⟩ = st.goodAcc :=
  congrArg MWWorkStruct.goodAcc (decodeMwWork_encodeMwWork st)

lemma encodeMwWork_actRef {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (s : Fin q) :
    encodeMwWork st
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val, by
        unfold mwWorkWidth; omega⟩ = st.actRef s :=
  congrFun (congrArg MWWorkStruct.actRef (decodeMwWork_encodeMwWork st)) s

lemma encodeMwWork_actPf {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (s : Fin q) :
    encodeMwWork st
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val, by
        unfold mwWorkWidth; omega⟩ = st.actPf s :=
  congrFun (congrArg MWWorkStruct.actPf (decodeMwWork_encodeMwWork st)) s

private lemma updateWire_of_ne {W : ℕ} (x : QubitBasis W) {a b : ℕ}
    (ha : a < W) (hb : b < W) (val : Bool) (hne : a ≠ b) :
    updateWire x ⟨b, hb⟩ val ⟨a, ha⟩ = x ⟨a, ha⟩ := by
  have h : (⟨a, ha⟩ : Fin W) ≠ ⟨b, hb⟩ := fun heq => hne (congrArg Fin.val heq)
  simp [updateWire, h]

lemma updateWire_encodeMwWork_pathHit {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T)
    (t : Fin T) (b : Bool) :
    updateWire (encodeMwWork st)
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with pathHit := updateWire st.pathHit t b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := Results.PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
    rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
  · funext t'
    by_cases htt : t' = t
    · subst htt; simp [updateWire]
    · have hne : t'.val ≠ t.val := fun hv => htt (Fin.ext hv)
      rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_pathHit]
      simp [updateWire, htt]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_firstHit]
  · rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_goodAcc]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actRef]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actPf]

lemma updateWire_encodeMwWork_firstHit {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T)
    (t : Fin T) (b : Bool) :
    updateWire (encodeMwWork st)
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with firstHit := updateWire st.firstHit t b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := Results.PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
    rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_pathHit]
  · funext t'
    by_cases htt : t' = t
    · subst htt; simp [updateWire]
    · have hne : t'.val ≠ t.val := fun hv => htt (Fin.ext hv)
      rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_firstHit]
      simp [updateWire, htt]
  · rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_goodAcc]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actRef]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actPf]

lemma updateWire_encodeMwWork_goodAcc {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (b : Bool) :
    updateWire (encodeMwWork st)
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with goodAcc := b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := Results.PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
    rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_pathHit]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_firstHit]
  · simp [updateWire]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actRef]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actPf]

lemma updateWire_encodeMwWork_actRef {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T)
    (s : Fin q) (b : Bool) :
    updateWire (encodeMwWork st)
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with actRef := updateWire st.actRef s b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := Results.PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
    rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_pathHit]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_firstHit]
  · rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_goodAcc]
  · funext s'
    by_cases hss : s' = s
    · subst hss; simp [updateWire]
    · have hne : s'.val ≠ s.val := fun hv => hss (Fin.ext hv)
      rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actRef]
      simp [updateWire, hss]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actPf]

lemma updateWire_encodeMwWork_actPf {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T)
    (s : Fin q) (b : Bool) :
    updateWire (encodeMwWork st)
      ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with actPf := updateWire st.actPf s b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := Results.PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
    rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_pathHit]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_firstHit]
  · rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_goodAcc]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actRef]
  · funext s'
    by_cases hss : s' = s
    · subst hss; simp [updateWire]
    · have hne : s'.val ≠ s.val := fun hv => hss (Fin.ext hv)
      rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actPf]
      simp [updateWire, hss]

lemma updateWire_encodeMwWork_trial {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T)
    (t : Fin T) (u : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) (b : Bool) :
    updateWire (encodeMwWork st)
      ⟨r₀ + (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val), by
        have := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt; unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with trials := fun t' => if t' = t then updateWire (st.trials t) u b else st.trials t' } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt' := Results.PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
    by_cases htt : t' = t
    · subst htt
      simp only [↓reduceIte]
      by_cases huu : u' = u
      · subst huu; simp [updateWire]
      · have hne_u : u'.val ≠ u.val := fun hv => huu (Fin.ext hv)
        rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
        simp [updateWire, huu]
    · simp only [htt, ↓reduceIte]
      have hne_pair : t'.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u'.val ≠
          t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val := fun heq =>
        htt (Fin.ext (Results.PerfectCompletenessQPCP.pairIdx_inj u'.isLt u.isLt heq).1)
      rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_pathHit]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_firstHit]
  · rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_goodAcc]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actRef]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actPf]

lemma mwActRefWire_eq_mwWorkWire {M q w L r₀ T N_half : ℕ} (s : Fin q) :
    mwActRefWire M q w L r₀ T N_half s =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwActRefWire, mwActBellWire, mwWorkWire, offMwActBell, offMwGoodAcc, offMwFirstHit,
    offMwPathHit, offMwTrials, offMwIdx]; omega

lemma mwActPfWire_eq_mwWorkWire {M q w L r₀ T N_half : ℕ} (s : Fin q) :
    mwActPfWire M q w L r₀ T N_half s =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwActPfWire, mwActBellWire, mwWorkWire, offMwActBell, offMwGoodAcc, offMwFirstHit,
    offMwPathHit, offMwTrials, offMwIdx]; omega

lemma pos_L_of_fin_q_mul_L {q L : ℕ} (k : Fin (q * L)) : 0 < L :=
  Nat.pos_of_ne_zero fun h0 => by
    let kv := k.val
    have hk : kv < q * L := k.isLt
    rw [h0, Nat.mul_zero] at hk
    exact Nat.not_lt_zero kv hk

/-- Flattened `q * L`-bit path of selection outcome `d r`. -/
def curPathBitsOf {q w L r₀ : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (r : Fin (2 ^ r₀)) : QubitBasis (q * L) :=
  fun k =>
    have hL : 0 < L := pos_L_of_fin_q_mul_L k
    (Results.PerfectCompletenessQPCP.decodeDummyWires (d r)).1
      ⟨k.val / L, (Nat.div_lt_iff_lt_mul hL).mpr k.isLt⟩
      ⟨k.val % L, Nat.mod_lt k.val hL⟩

@[simp]
lemma curPathBitsOf_pair {q w L r₀ : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (r : Fin (2 ^ r₀)) (s : Fin q) (bit : Fin L) :
    curPathBitsOf d r ⟨s.val * L + bit.val, Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩ =
      (Results.PerfectCompletenessQPCP.decodeDummyWires (d r)).1 s bit := by
  have hL : 0 < L := Nat.zero_lt_of_lt bit.isLt
  unfold curPathBitsOf
  dsimp only
  have hdiv : (s.val * L + bit.val) / L = s.val := by
    rw [Nat.mul_comm s.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
  have hmod : (s.val * L + bit.val) % L = bit.val := by
    rw [Nat.mul_comm s.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
  have hs_eq : (⟨(s.val * L + bit.val) / L,
      (Nat.div_lt_iff_lt_mul (pos_L_of_fin_q_mul_L ⟨s.val * L + bit.val, Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩)).mpr
        (Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt)⟩ : Fin q) = s := Fin.ext hdiv
  have hb_eq : (⟨(s.val * L + bit.val) % L,
      Nat.mod_lt (s.val * L + bit.val) (pos_L_of_fin_q_mul_L ⟨s.val * L + bit.val, Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩)⟩ : Fin L) = bit := Fin.ext hmod
  rw [hs_eq, hb_eq]

/-- Intermediate classical state during `mwRoutingFullCircuit` with `curP` on `scrCurPath` and
all other clean-scratch wires `false`. -/
def routingState {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (curP : QubitBasis (q * L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    QubitBasis (strongVerTotalWires M q w L r₀ T N_half) :=
  withCurPath curP (embStep d meas (encodeMwWork st, u_pf))

section RoutingStateLemmas

variable {M q w L r₀ T N_half : ℕ}
  (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
  (meas : Fin (2 * N_half) → Bool)
  (curP : QubitBasis (q * L))
  (st : MWWorkStruct q w L r₀ T)
  (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))

lemma routingState_zero :
    routingState d meas (zeroQubits (q * L)) st u_pf = embStep d meas (encodeMwWork st, u_pf) :=
  withCurPath_zero_embStep d meas (encodeMwWork st) u_pf

lemma routingState_not_curPath {z : Fin (strongVerTotalWires M q w L r₀ T N_half)}
    (hz : z.val < offScrCurPath M q w L r₀ T ∨ offScrCurPath M q w L r₀ T + q * L ≤ z.val) :
    routingState d meas curP st u_pf z =
      mkStrongVerState d false false meas (fun _ => false) (fun _ => false)
        (encodeMwWork st) u_pf z := by
  unfold routingState
  rw [withCurPath_other _ _ hz, embStep_apply]

@[simp]
lemma routingState_scrCurPathFlat (k : Fin (q * L)) :
    routingState d meas curP st u_pf (scrCurPathFlatWire M q w L r₀ T N_half k) = curP k :=
  withCurPath_scrCurPathFlat curP _ k

@[simp]
lemma routingState_scrCurPath (s : Fin q) (bit : Fin L) :
    routingState d meas curP st u_pf (scrCurPathWire M q w L r₀ T N_half s bit) =
      curP ⟨s.val * L + bit.val, Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩ :=
  withCurPath_scrCurPathFlat curP _ _

@[simp]
lemma routingState_mwIdx (b : Fin r₀) :
    routingState d meas curP st u_pf (mwIdxWire M q w L r₀ T N_half b) = st.idx b := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp [mwIdxWire, offMwIdx, offMwWork, offScrCurPath, offScrPrefR0, offCleanScr]; omega))]
  rw [mwIdxWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_idx]

@[simp]
lemma routingState_mwTrial (t : Fin T)
    (u : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    routingState d meas curP st u_pf (mwTrialWire M q w L r₀ T N_half t u) = st.trials t u := by
  have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwTrialWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwTrialWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_trials]

@[simp]
lemma routingState_mwPathHit (t : Fin T) :
    routingState d meas curP st u_pf (mwPathHitWire M q w L r₀ T N_half t) = st.pathHit t := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwPathHitWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwPathHitWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_pathHit]

@[simp]
lemma routingState_mwFirstHit (t : Fin T) :
    routingState d meas curP st u_pf (mwFirstHitWire M q w L r₀ T N_half t) = st.firstHit t := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwFirstHitWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwFirstHit offMwPathHit offMwTrials offMwIdx
      mwWorkWidth; omega))]
  rw [mwFirstHitWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_firstHit]

@[simp]
lemma routingState_mwGoodAcc :
    routingState d meas curP st u_pf (mwGoodAccWire M q w L r₀ T N_half) = st.goodAcc := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwGoodAccWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwGoodAcc offMwFirstHit offMwPathHit
      offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwGoodAccWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_goodAcc]

@[simp]
lemma routingState_mwActRef (s : Fin q) :
    routingState d meas curP st u_pf (mwActRefWire M q w L r₀ T N_half s) = st.actRef s := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwActRefWire, mwActBellWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwActBell offMwGoodAcc offMwFirstHit
      offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwActRefWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_actRef]

@[simp]
lemma routingState_mwActPf (s : Fin q) :
    routingState d meas curP st u_pf (mwActPfWire M q w L r₀ T N_half s) = st.actPf s := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwActPfWire, mwActBellWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwActBell offMwGoodAcc offMwFirstHit
      offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwActPfWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_actPf]

@[simp]
lemma routingState_proof (a : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    routingState d meas curP st u_pf (strongVerProofWire M q w L r₀ T N_half a) = u_pf a := by
  have h1 := offScrZero_end M q w L r₀ T
  have h2 := offMwDP_end M q w L r₀ T N_half
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL at h1
  unfold offMwDP offMwStay offMwMeas at h2
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    dsimp [strongVerProofWire]; omega))]
  exact mkStrongVerState_proof d false false meas (fun _ => false) (fun _ => false) _ u_pf a

@[simp]
lemma routingState_naQuery (a : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    (bit : Fin L) :
    routingState d meas curP st u_pf (strongVerNAQueryWire M q w L r₀ T N_half a bit) =
      Results.PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
        (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit) := by
  have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
    (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))]
  exact mkStrongVerState_naQuery d false false meas (fun _ => false) (fun _ => false) _ u_pf a bit

@[simp]
lemma routingState_path (r : Fin (2 ^ r₀)) (s : Fin q) (bit : Fin L) :
    routingState d meas curP st u_pf (strongVerPathWire M q w L r₀ T N_half r s bit) =
      Results.PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
        (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit) := by
  have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
    (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))]
  exact mkStrongVerState_path d false false meas (fun _ => false) (fun _ => false) _ u_pf r s bit

@[simp]
lemma routingState_scrPrefR0 (s : Fin (r₀ + 1)) :
    routingState d meas curP st u_pf (scrPrefR0Wire M q w L r₀ T N_half s) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [scrPrefR0Wire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrPrefR0Wire, Results.PerfectCompletenessQPCP.mkBlockWire_val]; unfold offScrPrefR0; omega)
    (by simp only [scrPrefR0Wire, Results.PerfectCompletenessQPCP.mkBlockWire_val]; omega)

@[simp]
lemma routingState_scrEqQL (s : Fin (2 * (q * L) + 1)) :
    routingState d meas curP st u_pf (scrEqQLWire M q w L r₀ T N_half s) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    simp only [scrEqQLWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrEqQL; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrEqQLWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrEqQL offScrCurPath offScrPrefR0; omega)
    (by simp only [scrEqQLWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]; omega)

@[simp]
lemma routingState_scrPrefT (s : Fin (T + 1)) :
    routingState d meas curP st u_pf (scrPrefTWire M q w L r₀ T N_half s) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    simp only [scrPrefTWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrPrefT offScrEqQL; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrPrefTWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega)
    (by simp only [scrPrefTWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]; omega)

@[simp]
lemma routingState_scrEqL (s : Fin (2 * L + 1)) :
    routingState d meas curP st u_pf (scrEqLWire M q w L r₀ T N_half s) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood offScrRouteMatch at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    simp only [scrEqLWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrEqL offScrPrefT offScrEqQL; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrEqLWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega)
    (by simp only [scrEqLWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]; omega)

@[simp]
lemma routingState_scrRouteMatch :
    routingState d meas curP st u_pf (scrRouteMatchWire M q w L r₀ T N_half) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    simp only [scrRouteMatchWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrRouteMatchWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega)
    (by simp only [scrRouteMatchWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]; omega)

lemma updateWire_routingState_scrCurPathFlat (k : Fin (q * L)) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (scrCurPathFlatWire M q w L r₀ T N_half k) b =
    routingState d meas (updateWire curP k b) st u_pf := by
  funext z
  by_cases hzk : z = scrCurPathFlatWire M q w L r₀ T N_half k
  · subst hzk
    simp [Results.PerfectCompletenessQPCP.updateWire, routingState, updateWire]
  · simp only [Results.PerfectCompletenessQPCP.updateWire, hzk, ↓reduceIte, routingState]
    unfold withCurPath
    by_cases h1 : offScrCurPath M q w L r₀ T ≤ z.val
    · by_cases h2 : z.val < offScrCurPath M q w L r₀ T + q * L
      · simp only [h1, h2, ↓reduceDIte]
        have hne : (⟨z.val - offScrCurPath M q w L r₀ T, by omega⟩ : Fin (q * L)) ≠ k :=
          fun heq => hzk (Fin.ext (by
            have hv := congrArg Fin.val heq
            simp [scrCurPathFlatWire] at hv ⊢; omega))
        simp [updateWire, hne]
      · simp [h1, h2]
    · simp [h1]

lemma updateWire_routingState_pathHit (t : Fin T) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwPathHitWire M q w L r₀ T N_half t) b =
    routingState d meas curP { st with pathHit := updateWire st.pathHit t b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwPathHitWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwPathHit offMwTrials offMwIdx
        mwWorkWidth; omega)),
    mwPathHitWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_pathHit]

lemma updateWire_routingState_firstHit (t : Fin T) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwFirstHitWire M q w L r₀ T N_half t) b =
    routingState d meas curP { st with firstHit := updateWire st.firstHit t b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwFirstHitWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwFirstHit offMwPathHit offMwTrials offMwIdx
        mwWorkWidth; omega)),
    mwFirstHitWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_firstHit]

lemma updateWire_routingState_goodAcc (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwGoodAccWire M q w L r₀ T N_half) b =
    routingState d meas curP { st with goodAcc := b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwGoodAccWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwGoodAcc offMwFirstHit offMwPathHit
        offMwTrials offMwIdx mwWorkWidth; omega)),
    mwGoodAccWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_goodAcc]

lemma updateWire_routingState_actRef (s : Fin q) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwActRefWire M q w L r₀ T N_half s) b =
    routingState d meas curP { st with actRef := updateWire st.actRef s b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwActRefWire, mwActBellWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwActBell offMwGoodAcc offMwFirstHit
        offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega)),
    mwActRefWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_actRef]

lemma updateWire_routingState_actPf (s : Fin q) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwActPfWire M q w L r₀ T N_half s) b =
    routingState d meas curP { st with actPf := updateWire st.actPf s b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwActPfWire, mwActBellWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwActBell offMwGoodAcc offMwFirstHit
        offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega)),
    mwActPfWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_actPf]

lemma updateWire_routingState_trial (t : Fin T)
    (u : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwTrialWire M q w L r₀ T N_half t u) b =
    routingState d meas curP
      { st with trials := fun t' => if t' = t then updateWire (st.trials t) u b else st.trials t' }
      u_pf := by
  have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwTrialWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwTrials offMwIdx mwWorkWidth; omega)),
    mwTrialWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_trial]

lemma updateWire_routingState_proof
    (a : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (strongVerProofWire M q w L r₀ T N_half a) b =
    routingState d meas curP st (updateWire u_pf a b) := by
  have h1 := offScrZero_end M q w L r₀ T
  have h2 := offMwDP_end M q w L r₀ T N_half
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL at h1
  unfold offMwDP offMwStay offMwMeas at h2
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inr (by dsimp [strongVerProofWire]; omega)),
    updateWire_embStep_proof]

end RoutingStateLemmas

private lemma runClassicalCircuit_flatMap_eq_foldl {α β : Type*} {q L w N : ℕ}
    (l : List α) (stepC : α → Results.PerfectCompletenessQPCP.TemplateCircuit q L w N)
    (emb : β → QubitBasis N) (stepP : β → α → β) (b : β)
    (hstep : ∀ (b' : β) (a : α), a ∈ l →
      Results.PerfectCompletenessQPCP.runClassicalCircuit (stepC a) (emb b') = emb (stepP b' a)) :
    Results.PerfectCompletenessQPCP.runClassicalCircuit (l.flatMap stepC) (emb b) =
      emb (l.foldl stepP b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a rest ih =>
      rw [List.flatMap_cons, Results.PerfectCompletenessQPCP.runClassicalCircuit_append,
        hstep b a List.mem_cons_self, List.foldl_cons]
      exact ih (stepP b a) fun b' a' ha' => hstep b' a' (List.mem_cons_of_mem a ha')

/-- Step 0 of `mwRoutingFullCircuit`: `compCurPathCircuit` XORs `curPathBitsOf d (bitVecEquivFin r₀ st.idx)`
onto `scrCurPath` while restoring `mwIdx` and `scrPrefR0`. -/
theorem runClassicalCircuit_compCurPathCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (curP : QubitBasis (q * L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (compCurPathCircuit M q w L r₀ T N_half)
        (routingState d meas curP st u_pf) =
      routingState d meas
        (fun k => xor (curPathBitsOf d (bitVecEquivFin r₀ st.idx) k) (curP k))
        st u_pf := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let r_st : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
  let isTarg (z : Fin N) : Prop :=
    offScrCurPath M q w L r₀ T ≤ z.val ∧ z.val < offScrCurPath M q w L r₀ T + q * L
  let roundFn (r : Fin (2 ^ r₀)) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    let flipR : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange r₀).flatMap fun b =>
        if r.val.testBit b.val then [.pauliX (mwIdxWire M q w L r₀ T N_half b)] else []
    let pmZero : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      Results.PerfectCompletenessQPCP.prefixMatchCircuit
        (mwIdxWire M q w L r₀ T N_half)
        (fun _ => false)
        (scrPrefR0Emb M q w L r₀ T N_half)
        (fun b s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials at h0
          change offMwIdx M q w L r₀ + b.val ≠ offScrPrefR0 M q w L r₀ T + s.val
          unfold offScrPrefR0; omega))
    let compR := flipR ++ pmZero
    let ctrlR := scrPrefR0Wire M q w L r₀ T N_half (Fin.last r₀)
    let copyR : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange q).flatMap fun s =>
        (List.finRange L).map fun bit =>
          .toffoli ctrlR
            (strongVerPathWire M q w L r₀ T N_half r s bit)
            (scrCurPathWire M q w L r₀ T N_half s bit)
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                (strongVerPathWire M q w L r₀ T N_half r s bit).val
              unfold offScrPrefR0 offCleanScr offMwWork; omega))
            (fin_ne_of_val_ne (by
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath; omega))
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              change (strongVerPathWire M q w L r₀ T N_half r s bit).val ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))
    compR ++ copyR ++ compR.reverse
  have hround : ∀ (r : Fin (2 ^ r₀)) (p : QubitBasis (q * L)),
      Results.PerfectCompletenessQPCP.runClassicalCircuit (roundFn r) (routingState d meas p st u_pf) =
        routingState d meas
          (if r = r_st then (fun k => xor (curPathBitsOf d r k) (p k)) else p)
          st u_pf := by
    intro r p
    dsimp only [roundFn]
    set flipR : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange r₀).flatMap fun b =>
        if r.val.testBit b.val then [.pauliX (mwIdxWire M q w L r₀ T N_half b)] else []
    have hpm_disj : ∀ (b : Fin r₀) (s : Fin (r₀ + 1)),
        mwIdxWire M q w L r₀ T N_half b ≠ scrPrefR0Emb M q w L r₀ T N_half s :=
      fun b s => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials at h0
        change offMwIdx M q w L r₀ + b.val ≠ offScrPrefR0 M q w L r₀ T + s.val
        unfold offScrPrefR0; omega)
    set pmZero : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      Results.PerfectCompletenessQPCP.prefixMatchCircuit
        (mwIdxWire M q w L r₀ T N_half) (fun _ => false) (scrPrefR0Emb M q w L r₀ T N_half) hpm_disj
    set compR := flipR ++ pmZero
    let ctrlR := scrPrefR0Wire M q w L r₀ T N_half (Fin.last r₀)
    set copyR : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange q).flatMap _
    let y₀ := routingState d meas p st u_pf
    have hdisj_compR : ∀ z : Fin N, isTarg z → ∀ g ∈ compR,
        Results.PerfectCompletenessQPCP.stepDisjointWire g z := by
      intro z hz
      refine Results.PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_
      · refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ z fun b _ g hg => ?_
        split_ifs at hg
        · simp only [List.mem_singleton] at hg; subst hg
          refine fin_ne_of_val_ne ?_
          have hb : (mwIdxWire M q w L r₀ T N_half b).val < offCleanScr M q w L r₀ T := by
            change offMwIdx M q w L r₀ + b.val < offCleanScr M q w L r₀ T
            unfold offCleanScr offMwIdx offMwWork mwWorkWidth; omega
          have := hz.1; unfold offScrCurPath offScrPrefR0 at this; omega
        · exact False.elim (List.not_mem_nil hg)
      · refine Results.PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ z
          (fun b => fin_ne_of_val_ne (by
            have hb : (mwIdxWire M q w L r₀ T N_half b).val < offCleanScr M q w L r₀ T := by
              change offMwIdx M q w L r₀ + b.val < offCleanScr M q w L r₀ T
              unfold offCleanScr offMwIdx offMwWork mwWorkWidth; omega
            have := hz.1; unfold offScrCurPath offScrPrefR0 at this; omega))
          (fun s => fin_ne_of_val_ne (by
            have := hz.1
            change z.val ≠ offScrPrefR0 M q w L r₀ T + s.val
            unfold offScrCurPath at this; omega))
    have hcopy_untouched : ∀ (u : QubitBasis N) (z : Fin N), ¬ isTarg z →
        Results.PerfectCompletenessQPCP.runClassicalCircuit copyR u z = u z := by
      intro u z hnz
      refine Results.PerfectCompletenessQPCP.runClassicalCircuit_untouched copyR z (fun g hg => ?_) u
      rcases List.mem_flatMap.mp hg with ⟨s, _, hs⟩
      rcases List.mem_map.mp hs with ⟨bit, _, rfl⟩
      intro hsome
      have hzv : scrCurPathWire M q w L r₀ T N_half s bit = z :=
        Option.some.inj hsome
      apply hnz
      rw [← hzv]
      have hsb := Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
      change offScrCurPath M q w L r₀ T ≤ offScrCurPath M q w L r₀ T + (s.val * L + bit.val) ∧
        offScrCurPath M q w L r₀ T + (s.val * L + bit.val) < offScrCurPath M q w L r₀ T + q * L
      omega
    have hflip :
        (∀ z : Fin N, (∀ b : Fin r₀, z ≠ mwIdxWire M q w L r₀ T N_half b) →
          Results.PerfectCompletenessQPCP.runClassicalCircuit flipR y₀ z = y₀ z) ∧
        (∀ b : Fin r₀,
          Results.PerfectCompletenessQPCP.runClassicalCircuit flipR y₀ (mwIdxWire M q w L r₀ T N_half b) =
            xor (r.val.testBit b.val) (st.idx b)) := by
      refine Results.PerfectCompletenessQPCP.runClassicalCircuit_finRange_pointwise
        (fun b : Fin r₀ =>
          if r.val.testBit b.val then [.pauliX (mwIdxWire M q w L r₀ T N_half b)] else [])
        (mwIdxWire M q w L r₀ T N_half)
        (fun _ _ h => Fin.ext (Results.PerfectCompletenessQPCP.mkBlockWire_inj h))
        (fun b => xor (r.val.testBit b.val) (st.idx b))
        y₀ (fun b st' _ hstb => ?_)
      have hy0_idx : y₀ (mwIdxWire M q w L r₀ T N_half b) = st.idx b :=
        routingState_mwIdx d meas p st u_pf b
      by_cases htb : r.val.testBit b.val
      · simp only [htb, ↓reduceIte, Results.PerfectCompletenessQPCP.runClassicalCircuit,
          List.foldl, Results.PerfectCompletenessQPCP.runClassicalStep]
        rw [hstb, hy0_idx]
        cases st.idx b <;> rfl
      · simp only [htb, Bool.false_eq_true, ↓reduceIte,
          Results.PerfectCompletenessQPCP.runClassicalCircuit_nil]
        funext z
        by_cases hzb : z = mwIdxWire M q w L r₀ T N_half b
        · subst hzb; simp [Results.PerfectCompletenessQPCP.updateWire, hstb, hy0_idx]
        · simp [Results.PerfectCompletenessQPCP.updateWire, hzb]
    let y₁ := Results.PerfectCompletenessQPCP.runClassicalCircuit flipR y₀
    have hy₁_scr0 : ∀ s : Fin (r₀ + 1), y₁ (scrPrefR0Emb M q w L r₀ T N_half s) = false := by
      intro s
      dsimp [y₁]
      rw [hflip.1 _ (fun b => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials at h0
        change offScrPrefR0 M q w L r₀ T + s.val ≠ offMwIdx M q w L r₀ + b.val
        unfold offScrPrefR0; omega))]
      exact routingState_scrPrefR0 d meas p st u_pf s
    have hpm := Results.PerfectCompletenessQPCP.runClassicalCircuit_prefixMatchCircuit
      (q := q) (L := L) (w := w)
      (mwIdxWire M q w L r₀ T N_half) (fun _ => false) (scrPrefR0Emb M q w L r₀ T N_half) hpm_disj
      y₁ hy₁_scr0
    let y₂ := Results.PerfectCompletenessQPCP.runClassicalCircuit compR y₀
    have hy₂_eq : y₂ = Results.PerfectCompletenessQPCP.runClassicalCircuit pmZero y₁ :=
      Results.PerfectCompletenessQPCP.runClassicalCircuit_append flipR pmZero y₀
    have hy₂_ctrl : y₂ ctrlR = decide (r = r_st) := by
      rw [hy₂_eq]
      have hlast := hpm.2 (Fin.last r₀)
      change Results.PerfectCompletenessQPCP.runClassicalCircuit pmZero y₁ ctrlR = _ at hlast
      rw [hlast]
      apply Bool.decide_congr
      dsimp [y₁]
      simp_rw [hflip.2]
      constructor
      · intro hall
        apply (bitVecEquivFin r₀).symm.injective
        rw [show (bitVecEquivFin r₀).symm r_st = st.idx from (bitVecEquivFin r₀).left_inv st.idx]
        funext b
        have hb := hall b b.isLt
        change (r.val.testBit b.val ^^ st.idx b) = false at hb
        change r.val.testBit b.val = st.idx b
        cases h1 : r.val.testBit b.val <;> cases h2 : st.idx b <;>
          rw [h1, h2] at hb <;> cases hb
      · rintro rfl b _
        have hb : r_st.val.testBit b.val = st.idx b :=
          congrFun ((bitVecEquivFin r₀).left_inv st.idx) b
        rw [hb]; simp
    have hy₂_path : ∀ (s : Fin q) (bit : Fin L),
        y₂ (strongVerPathWire M q w L r₀ T N_half r s bit) =
          (Results.PerfectCompletenessQPCP.decodeDummyWires (d r)).1 s bit := by
      intro s bit
      have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
        (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
      rw [hy₂_eq, hpm.1 _ (fun u => fin_ne_of_val_ne (by
          change offScrPrefR0 M q w L r₀ T + u.val ≠
            (strongVerPathWire M q w L r₀ T N_half r s bit).val
          unfold offScrPrefR0 offCleanScr offMwWork; omega))]
      dsimp [y₁]
      rw [hflip.1 _ (fun b => fin_ne_of_val_ne (by
          change (strongVerPathWire M q w L r₀ T N_half r s bit).val ≠ offMwIdx M q w L r₀ + b.val
          unfold offMwIdx offMwWork; omega))]
      dsimp [y₀]
      rw [routingState_path]
      exact (Results.PerfectCompletenessQPCP.selFinalBits_props 0 rfl hML d hd).1 r _
    have hy₂_curP : ∀ k : Fin (q * L),
        y₂ (scrCurPathFlatWire M q w L r₀ T N_half k) = p k := by
      intro k
      rw [hy₂_eq, hpm.1 _ (fun u => fin_ne_of_val_ne (by
          change offScrPrefR0 M q w L r₀ T + u.val ≠ offScrCurPath M q w L r₀ T + k.val
          unfold offScrCurPath; omega))]
      dsimp [y₁]
      rw [hflip.1 _ (fun b => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials at h0
          change offScrCurPath M q w L r₀ T + k.val ≠ offMwIdx M q w L r₀ + b.val
          unfold offScrCurPath offScrPrefR0; omega))]
      exact routingState_scrCurPathFlat d meas p st u_pf k
    have hcopy_val : ∀ k : Fin (q * L),
        Results.PerfectCompletenessQPCP.runClassicalCircuit copyR y₂
          (scrCurPathFlatWire M q w L r₀ T N_half k) =
        if r = r_st then xor (curPathBitsOf d r k) (p k) else p k := by
      let rowC (s : Fin q) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        (List.finRange L).map fun bit =>
          .toffoli ctrlR
            (strongVerPathWire M q w L r₀ T N_half r s bit)
            (scrCurPathWire M q w L r₀ T N_half s bit)
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                (strongVerPathWire M q w L r₀ T N_half r s bit).val
              unfold offScrPrefR0 offCleanScr offMwWork; omega))
            (fin_ne_of_val_ne (by
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath; omega))
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              change (strongVerPathWire M q w L r₀ T N_half r s bit).val ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))
      have hinv := Results.PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv rowC
        (fun m st_m =>
          st_m ctrlR = y₂ ctrlR ∧
          (∀ (s : Fin q) (bit : Fin L),
            st_m (strongVerPathWire M q w L r₀ T N_half r s bit) =
              y₂ (strongVerPathWire M q w L r₀ T N_half r s bit)) ∧
          (∀ (s : Fin q) (bit : Fin L),
            st_m (scrCurPathWire M q w L r₀ T N_half s bit) =
              if s.val < m then
                xor (y₂ ctrlR && y₂ (strongVerPathWire M q w L r₀ T N_half r s bit))
                  (y₂ (scrCurPathWire M q w L r₀ T N_half s bit))
              else y₂ (scrCurPathWire M q w L r₀ T N_half s bit)))
        y₂ ⟨rfl, fun _ _ => rfl, fun _ _ => by simp⟩
        (fun m hm st_m ⟨hc_m, hp_m, hcur_m⟩ => by
          let sm : Fin q := ⟨m, hm⟩
          let bitStep (bit : Fin L) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
            [.toffoli ctrlR
              (strongVerPathWire M q w L r₀ T N_half r sm bit)
              (scrCurPathWire M q w L r₀ T N_half sm bit)
              (fin_ne_of_val_ne (by
                have hp : (strongVerPathWire M q w L r₀ T N_half r sm bit).val < baseSelWires M q w L r₀ :=
                  (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r sm bit).isLt
                change offScrPrefR0 M q w L r₀ T + r₀ ≠
                  (strongVerPathWire M q w L r₀ T N_half r sm bit).val
                unfold offScrPrefR0 offCleanScr offMwWork; omega))
              (fin_ne_of_val_ne (by
                change offScrPrefR0 M q w L r₀ T + r₀ ≠
                  offScrCurPath M q w L r₀ T + (sm.val * L + bit.val)
                unfold offScrCurPath; omega))
              (fin_ne_of_val_ne (by
                have hp : (strongVerPathWire M q w L r₀ T N_half r sm bit).val < baseSelWires M q w L r₀ :=
                  (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r sm bit).isLt
                change (strongVerPathWire M q w L r₀ T N_half r sm bit).val ≠
                  offScrCurPath M q w L r₀ T + (sm.val * L + bit.val)
                unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))]
          have hmap_eq : rowC sm = (List.finRange L).flatMap bitStep := by
            dsimp only [rowC, bitStep]
            induction (List.finRange L) with
            | nil => rfl
            | cons a l ih => simp [ih]
          rw [hmap_eq]
          have hrow := Results.PerfectCompletenessQPCP.runClassicalCircuit_finRange_pointwise bitStep
            (scrCurPathWire M q w L r₀ T N_half sm)
            (fun b₁ b₂ h => Fin.ext (by
              have hv := Results.PerfectCompletenessQPCP.mkBlockWire_inj h; dsimp at hv; omega))
            (fun bit => xor (y₂ ctrlR && y₂ (strongVerPathWire M q w L r₀ T N_half r sm bit))
              (st_m (scrCurPathWire M q w L r₀ T N_half sm bit)))
            st_m
            (fun bit st' hother hself => by
              have hctrl_ne : ∀ b' : Fin L, ctrlR ≠ scrCurPathWire M q w L r₀ T N_half sm b' :=
                fun b' => fin_ne_of_val_ne (by
                  change offScrPrefR0 M q w L r₀ T + r₀ ≠
                    offScrCurPath M q w L r₀ T + (sm.val * L + b'.val)
                  unfold offScrCurPath; omega)
              have hpath_ne : ∀ b' : Fin L,
                  strongVerPathWire M q w L r₀ T N_half r sm bit ≠
                    scrCurPathWire M q w L r₀ T N_half sm b' :=
                fun b' => fin_ne_of_val_ne (by
                  have hp : (strongVerPathWire M q w L r₀ T N_half r sm bit).val < baseSelWires M q w L r₀ :=
                    (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r sm bit).isLt
                  change (strongVerPathWire M q w L r₀ T N_half r sm bit).val ≠
                    offScrCurPath M q w L r₀ T + (sm.val * L + b'.val)
                  unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega)
              dsimp [bitStep, Results.PerfectCompletenessQPCP.runClassicalCircuit,
                Results.PerfectCompletenessQPCP.runClassicalStep]
              rw [hother ctrlR hctrl_ne, hother _ hpath_ne, hc_m, hp_m sm bit, hself])
          refine ⟨?_, fun s' b' => ?_, fun s' b' => ?_⟩
          · rw [hrow.1 ctrlR (fun b' => fin_ne_of_val_ne (by
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                offScrCurPath M q w L r₀ T + (sm.val * L + b'.val)
              unfold offScrCurPath; omega)), hc_m]
          · rw [hrow.1 _ (fun b'' => fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s' b').val < baseSelWires M q w L r₀ :=
                (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s' b').isLt
              change (strongVerPathWire M q w L r₀ T N_half r s' b').val ≠
                offScrCurPath M q w L r₀ T + (sm.val * L + b''.val)
              unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega)), hp_m s' b']
          · by_cases hsm : s' = sm
            · subst hsm
              rw [hrow.2 b', hcur_m sm b']
              have hnot_lt : ¬ (sm.val < m) := by dsimp [sm]; omega
              have hlt1 : sm.val < m + 1 := by dsimp [sm]; omega
              simp [hnot_lt, hlt1]
            · have hne_w : ∀ b'' : Fin L,
                  scrCurPathWire M q w L r₀ T N_half s' b' ≠
                    scrCurPathWire M q w L r₀ T N_half sm b'' :=
                fun b'' h => hsm (Fin.ext (Results.PerfectCompletenessQPCP.pairIdx_inj b'.isLt b''.isLt
                  (Results.PerfectCompletenessQPCP.mkBlockWire_inj h)).1)
              rw [hrow.1 _ hne_w, hcur_m s' b']
              have hiff : s'.val < m ↔ s'.val < m + 1 := by
                have hne_val : s'.val ≠ m := fun hv => hsm (Fin.ext hv)
                omega
              by_cases hlt : s'.val < m
              · simp [hlt, hiff.mp hlt]
              · have hn1 : ¬ (s'.val < m + 1) := fun h1 => hlt (hiff.mpr h1)
                simp [hlt, hn1])
      intro k
      have hL : 0 < L := pos_L_of_fin_q_mul_L k
      let s : Fin q := ⟨k.val / L, (Nat.div_lt_iff_lt_mul hL).mpr k.isLt⟩
      let bit : Fin L := ⟨k.val % L, Nat.mod_lt k.val hL⟩
      have hk_eq : scrCurPathFlatWire M q w L r₀ T N_half k =
          scrCurPathWire M q w L r₀ T N_half s bit := by
        apply Fin.ext
        dsimp [scrCurPathWire, scrCurPathFlatWire, s, bit]
        have hdm := Nat.div_add_mod k.val L
        rw [Nat.mul_comm] at hdm; omega
      have hpair_k : (⟨s.val * L + bit.val, Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩ :
          Fin (q * L)) = k := by
        apply Fin.ext; dsimp [s, bit]
        have hdm := Nat.div_add_mod k.val L
        rw [Nat.mul_comm] at hdm; omega
      rw [hk_eq]
      have hres := hinv.2.2 s bit
      change Results.PerfectCompletenessQPCP.runClassicalCircuit copyR y₂
          (scrCurPathWire M q w L r₀ T N_half s bit) = _ at hres
      rw [hres, ite_eq_left_iff.mpr (fun hn => False.elim (hn s.isLt)), hy₂_ctrl, hy₂_path s bit]
      have hcur_eq : y₂ (scrCurPathWire M q w L r₀ T N_half s bit) = p k := by
        unfold scrCurPathWire; rw [hpair_k]; exact hy₂_curP k
      rw [hcur_eq]
      have hbits : (Results.PerfectCompletenessQPCP.decodeDummyWires (d r)).1 s bit = curPathBitsOf d r k := by
        rw [← hpair_k, curPathBitsOf_pair]
      rw [hbits]
      by_cases hrr : r = r_st <;> simp [hrr]
    have hmcu := Results.PerfectCompletenessQPCP.runClassicalCircuit_compute_multiCopy_uncompute
      compR copyR isTarg hdisj_compR hcopy_untouched y₀
    rw [hmcu]
    funext z
    by_cases hz : isTarg z
    · simp only [hz, ↓reduceIte]
      let k : Fin (q * L) := ⟨z.val - offScrCurPath M q w L r₀ T, by
        dsimp [isTarg] at hz; omega⟩
      have hzk : z = scrCurPathFlatWire M q w L r₀ T N_half k := by
        apply Fin.ext; dsimp [scrCurPathFlatWire, k]; dsimp [isTarg] at hz; omega
      rw [hzk]
      change Results.PerfectCompletenessQPCP.runClassicalCircuit copyR y₂
          (scrCurPathFlatWire M q w L r₀ T N_half k) = _
      rw [hcopy_val k, routingState_scrCurPathFlat]
      by_cases hrr : r = r_st <;> simp [hrr]
    · simp only [hz, ↓reduceIte]
      have hout : z.val < offScrCurPath M q w L r₀ T ∨
          offScrCurPath M q w L r₀ T + q * L ≤ z.val := by
        dsimp [isTarg] at hz
        by_cases h1 : offScrCurPath M q w L r₀ T ≤ z.val
        · exact Or.inr (Nat.le_of_not_lt fun h2 => hz ⟨h1, h2⟩)
        · exact Or.inl (Nat.lt_of_not_le h1)
      dsimp [y₀]
      rw [routingState_not_curPath _ _ _ _ _ hout, routingState_not_curPath _ _ _ _ _ hout]
  have hfull := Results.PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv roundFn
    (fun m y_m =>
      y_m = routingState d meas
        (if r_st.val < m then (fun k => xor (curPathBitsOf d r_st k) (curP k)) else curP)
        st u_pf)
    (routingState d meas curP st u_pf) (by simp)
    (fun m hm y_m hy_m => by
      rw [hy_m, hround ⟨m, hm⟩]
      by_cases hrm : (⟨m, hm⟩ : Fin (2 ^ r₀)) = r_st
      · have hm_eq : r_st.val = m := (congrArg Fin.val hrm).symm
        have hnlt : ¬ (r_st.val < m) := by omega
        have hlt1 : r_st.val < m + 1 := by omega
        rw [hrm]; simp [hnlt, hlt1]
      · have hne_val : r_st.val ≠ m := fun hv => hrm (Fin.ext hv.symm)
        have hiff : r_st.val < m ↔ r_st.val < m + 1 := by omega
        simp only [hrm, ↓reduceIte]
        by_cases hlt : r_st.val < m
        · simp [hlt, hiff.mp hlt]
        · have hn1 : ¬ (r_st.val < m + 1) := fun h1 => hlt (hiff.mpr h1)
          simp [hlt, hn1])
  change Results.PerfectCompletenessQPCP.runClassicalCircuit
      ((List.finRange (2 ^ r₀)).flatMap roundFn) (routingState d meas curP st u_pf) = _
  rw [hfull, ite_eq_left_iff.mpr (fun hn => False.elim (hn r_st.isLt))]

/-- Step (a) of `mwRoutingFullCircuit`: `mwPathHitCircuit` XORs path-match flags into `st.pathHit`. -/
theorem runClassicalCircuit_mwPathHitCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let r : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
    let S_r := Results.PerfectCompletenessQPCP.pathOfValidDummy (d r) (hd r)
    let curP₀ := curPathBitsOf d r
    let ph : Fin T → Bool := fun t =>
      xor (decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (st.trials t)).1 =
            Results.PerfectCompletenessQPCP.encodePathBits L S_r))
        (st.pathHit t)
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwPathHitCircuit M q w L r₀ T N_half)
        (routingState d meas curP₀ st u_pf) =
      routingState d meas curP₀ { st with pathHit := ph } u_pf := by
  intro r S_r curP₀ ph
  let _ := hML
  let N := strongVerTotalWires M q w L r₀ T N_half
  let stepFn (t : Fin T) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    Results.PerfectCompletenessQPCP.eqBitBlockCircuit
      (mwTrialPathFlatWire M q w L r₀ T N_half t)
      (scrCurPathFlatWire M q w L r₀ T N_half)
      (scrEqQLEmb M q w L r₀ T N_half)
      (mwPathHitWire M q w L r₀ T N_half t)
      (fun k s => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt
          (show k.val < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L by
            unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega)
        unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit at h0
        change offMwTrials M q w L r₀ +
          (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + k.val) ≠
          offScrEqQL M q w L r₀ T + s.val
        unfold offScrEqQL offScrCurPath offScrPrefR0; omega))
      (fun k s => fin_ne_of_val_ne (by
        change offScrCurPath M q w L r₀ T + k.val ≠ offScrEqQL M q w L r₀ T + s.val
        unfold offScrEqQL; omega))
      (fun k => fin_ne_of_val_ne (by
        have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt
          (show k.val < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L by
            unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega)
        change offMwTrials M q w L r₀ +
          (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + k.val) ≠
          offMwPathHit M q w L r₀ T + t.val
        unfold offMwPathHit; omega))
      (fun k => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
        change offScrCurPath M q w L r₀ T + k.val ≠ offMwPathHit M q w L r₀ T + t.val
        unfold offScrCurPath offScrPrefR0; omega))
      (fun s => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
        change offScrEqQL M q w L r₀ T + s.val ≠ offMwPathHit M q w L r₀ T + t.val
        unfold offScrEqQL offScrCurPath offScrPrefR0; omega))
  have hfull := Results.PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv stepFn
    (fun m y_m =>
      y_m = routingState d meas curP₀
        { st with pathHit := fun t => if t.val < m then ph t else st.pathHit t } u_pf)
    (routingState d meas curP₀ st u_pf) (by simp)
    (fun m hm y_m hy_m => by
      let tm : Fin T := ⟨m, hm⟩
      let curSt : MWWorkStruct q w L r₀ T :=
        { st with pathHit := fun t => if t.val < m then ph t else st.pathHit t }
      rw [hy_m]
      change Results.PerfectCompletenessQPCP.runClassicalCircuit (stepFn tm)
          (routingState d meas curP₀ curSt u_pf) = _
      dsimp only [stepFn]
      rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_eqBitBlockCircuit
          (mwTrialPathFlatWire M q w L r₀ T N_half tm)
          (scrCurPathFlatWire M q w L r₀ T N_half)
          (scrEqQLEmb M q w L r₀ T N_half)
          (mwPathHitWire M q w L r₀ T N_half tm) _ _ _ _ _
          (routingState d meas curP₀ curSt u_pf)
          (fun s => routingState_scrEqQL d meas curP₀ curSt u_pf s),
        updateWire_routingState_pathHit]
      congr 1; congr 1; funext t'
      by_cases htt : t' = tm
      · subst htt
        have hnlt : ¬ (tm.val < m) := by dsimp [tm]; omega
        have hlt1 : tm.val < m + 1 := by dsimp [tm]; omega
        simp only [updateWire, ↓reduceIte, hlt1, routingState_mwPathHit]
        dsimp [curSt, ph]
        simp only [hnlt, ↓reduceIte]
        congr 1
        apply Bool.decide_congr
        rw [Results.PerfectCompletenessQPCP.encodePathBits_pathOfValidDummy (d r) (hd r)]
        constructor
        · intro hall
          funext s bit
          let k : Fin (q * L) := ⟨s.val * L + bit.val, Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩
          have hk := hall k
          simp only [mwTrialPathFlatWire, routingState_mwTrial, routingState_scrCurPathFlat] at hk
          dsimp [curP₀] at hk
          rw [curPathBitsOf_pair] at hk
          exact hk
        · intro hpath k
          have hL : 0 < L := pos_L_of_fin_q_mul_L k
          let s : Fin q := ⟨k.val / L, (Nat.div_lt_iff_lt_mul hL).mpr k.isLt⟩
          let bit : Fin L := ⟨k.val % L, Nat.mod_lt k.val hL⟩
          have hk_val : s.val * L + bit.val = k.val := by
            dsimp [s, bit]; have hdm := Nat.div_add_mod k.val L; rw [Nat.mul_comm] at hdm; omega
          have h1 := congrFun (congrFun hpath s) bit
          simp only [mwTrialPathFlatWire, routingState_mwTrial, routingState_scrCurPathFlat]
          dsimp [curP₀, curPathBitsOf]
          change st.trials tm ⟨k.val, _⟩ = (Results.PerfectCompletenessQPCP.decodeDummyWires (d r)).1 s bit
          rw [← h1]
          dsimp [Results.PerfectCompletenessQPCP.decodeDummyWires]
          congr 1; exact Fin.ext hk_val.symm
      · have hne_val : t'.val ≠ m := fun hv => htt (Fin.ext hv)
        have hiff : t'.val < m ↔ t'.val < m + 1 := by omega
        simp only [updateWire, htt, ↓reduceIte]
        dsimp [curSt]
        by_cases hlt : t'.val < m
        · simp [hlt, hiff.mp hlt]
        · have hn1 : ¬ (t'.val < m + 1) := fun h1 => hlt (hiff.mpr h1)
          simp [hlt, hn1])
  change Results.PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange T).flatMap stepFn) _ = _
  rw [hfull]
  congr 1; congr 1; funext t
  exact ite_eq_left_iff.mpr (fun hn => False.elim (hn t.isLt))

/-- Step (b) of `mwRoutingFullCircuit`: `mwFirstHitCircuit` XORs first-hit flags into `st.firstHit`. -/
theorem runClassicalCircuit_mwFirstHitCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (curP : QubitBasis (q * L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let fh : Fin T → Bool := fun t =>
      xor (decide (st.pathHit t = true ∧ ∀ i : Fin T, i.val < t.val → st.pathHit i = false))
        (st.firstHit t)
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwFirstHitCircuit M q w L r₀ T N_half)
        (routingState d meas curP st u_pf) =
      routingState d meas curP { st with firstHit := fh } u_pf := by
  intro fh
  let N := strongVerTotalWires M q w L r₀ T N_half
  let stepFn (t : Fin T) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    let subAcc : Fin (t.val + 1) ↪ Fin N :=
      ⟨fun s => scrPrefTWire M q w L r₀ T N_half ⟨s.val, by omega⟩,
       fun s₁ s₂ h => Fin.ext (Results.PerfectCompletenessQPCP.mkBlockWire_inj h)⟩
    let pmPrev : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      Results.PerfectCompletenessQPCP.prefixMatchCircuit
        (fun i : Fin t.val => mwPathHitWire M q w L r₀ T N_half ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
        (fun _ => false) subAcc
        (fun i s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
          change offMwPathHit M q w L r₀ T + i.val ≠ offScrPrefT M q w L r₀ T + s.val
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
    let writeFirst : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      [.toffoli (subAcc (Fin.last t.val))
        (mwPathHitWire M q w L r₀ T N_half t)
        (mwFirstHitWire M q w L r₀ T N_half t)
        (fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
          change offScrPrefT M q w L r₀ T + t.val ≠ offMwPathHit M q w L r₀ T + t.val
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
        (fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc at h0
          change offScrPrefT M q w L r₀ T + t.val ≠ offMwFirstHit M q w L r₀ T + t.val
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
        (fin_ne_of_val_ne (by
          change offMwPathHit M q w L r₀ T + t.val ≠ offMwFirstHit M q w L r₀ T + t.val
          unfold offMwFirstHit; omega))]
    pmPrev ++ writeFirst ++ pmPrev.reverse
  have hfull := Results.PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv stepFn
    (fun m y_m =>
      y_m = routingState d meas curP
        { st with firstHit := fun t => if t.val < m then fh t else st.firstHit t } u_pf)
    (routingState d meas curP st u_pf) (by simp)
    (fun m hm y_m hy_m => by
      let tm : Fin T := ⟨m, hm⟩
      let curSt : MWWorkStruct q w L r₀ T :=
        { st with firstHit := fun t => if t.val < m then fh t else st.firstHit t }
      rw [hy_m]
      change Results.PerfectCompletenessQPCP.runClassicalCircuit (stepFn tm)
          (routingState d meas curP curSt u_pf) = _
      let subAcc : Fin (tm.val + 1) ↪ Fin N :=
        ⟨fun s => scrPrefTWire M q w L r₀ T N_half ⟨s.val, by omega⟩,
         fun s₁ s₂ h => Fin.ext (Results.PerfectCompletenessQPCP.mkBlockWire_inj h)⟩
      let isTarg (z : Fin N) : Prop := z = mwFirstHitWire M q w L r₀ T N_half tm
      let y₀ := routingState d meas curP curSt u_pf
      have hsub_disj : ∀ (i : Fin tm.val) (s : Fin (tm.val + 1)),
          mwPathHitWire M q w L r₀ T N_half ⟨i.val, Nat.lt_trans i.isLt tm.isLt⟩ ≠ subAcc s :=
        fun i s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
          change offMwPathHit M q w L r₀ T + i.val ≠ offScrPrefT M q w L r₀ T + s.val
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega)
      dsimp only [stepFn]
      set pmPrev : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        Results.PerfectCompletenessQPCP.prefixMatchCircuit _ _ subAcc hsub_disj
      set writeFirst : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N := [.toffoli _ _ _ _ _ _]
      have hdisj_pm : ∀ z : Fin N, isTarg z → ∀ g ∈ pmPrev,
          Results.PerfectCompletenessQPCP.stepDisjointWire g z := by
        intro z hz
        rw [hz]
        exact Results.PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ _
          (fun i => fin_ne_of_val_ne (by
            change offMwFirstHit M q w L r₀ T + m ≠ offMwPathHit M q w L r₀ T + i.val
            unfold offMwFirstHit; omega))
          (fun s => fin_ne_of_val_ne (by
            have h0 := offMwActBell_end M q w L r₀ T
            unfold offMwActBell offMwGoodAcc at h0
            change offMwFirstHit M q w L r₀ T + m ≠ offScrPrefT M q w L r₀ T + s.val
            unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
      have hcopy_untouched : ∀ (u : QubitBasis N) (z : Fin N), ¬ isTarg z →
          Results.PerfectCompletenessQPCP.runClassicalCircuit writeFirst u z = u z := by
        intro u z hnz
        dsimp [writeFirst, Results.PerfectCompletenessQPCP.runClassicalCircuit,
          Results.PerfectCompletenessQPCP.runClassicalStep, Results.PerfectCompletenessQPCP.updateWire]
        exact ite_eq_right_iff.mpr fun h => False.elim (hnz h)
      have hmcu := Results.PerfectCompletenessQPCP.runClassicalCircuit_compute_multiCopy_uncompute
        pmPrev writeFirst isTarg hdisj_pm hcopy_untouched y₀
      have hpm := Results.PerfectCompletenessQPCP.runClassicalCircuit_prefixMatchCircuit
        (q := q) (L := L) (w := w)
        (fun i : Fin tm.val => mwPathHitWire M q w L r₀ T N_half ⟨i.val, Nat.lt_trans i.isLt tm.isLt⟩)
        (fun _ => false) subAcc hsub_disj y₀
        (fun s => routingState_scrPrefT d meas curP curSt u_pf ⟨s.val, by omega⟩)
      have hpm_last := hpm.2 (Fin.last tm.val)
      have hpm_ph : Results.PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀
          (mwPathHitWire M q w L r₀ T N_half tm) = st.pathHit tm := by
        rw [hpm.1 _ (fun s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
          change offScrPrefT M q w L r₀ T + s.val ≠ offMwPathHit M q w L r₀ T + m
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))]
        exact routingState_mwPathHit d meas curP curSt u_pf tm
      have hpm_fh : Results.PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀
          (mwFirstHitWire M q w L r₀ T N_half tm) = curSt.firstHit tm := by
        rw [hpm.1 _ (fun s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc at h0
          change offScrPrefT M q w L r₀ T + s.val ≠ offMwFirstHit M q w L r₀ T + m
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))]
        exact routingState_mwFirstHit d meas curP curSt u_pf tm
      have hval_tm : Results.PerfectCompletenessQPCP.runClassicalCircuit writeFirst
          (Results.PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀)
          (mwFirstHitWire M q w L r₀ T N_half tm) = fh tm := by
        let y₁ := Results.PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀
        change Results.PerfectCompletenessQPCP.runClassicalCircuit writeFirst y₁
            (mwFirstHitWire M q w L r₀ T N_half tm) = fh tm
        dsimp only [writeFirst]
        have htof : ∀ (c₁ c₂ tg : Fin N) h1 h2 h3 (u : QubitBasis N),
            Results.PerfectCompletenessQPCP.runClassicalStep
              (.toffoli c₁ c₂ tg h1 h2 h3 : Results.PerfectCompletenessQPCP.TemplateStep q L w N) u tg =
              (u c₁ && u c₂ ^^ u tg) :=
          fun _ _ _ _ _ _ _ => by simp [Results.PerfectCompletenessQPCP.runClassicalStep, Results.PerfectCompletenessQPCP.updateWire]
        rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_cons,
          Results.PerfectCompletenessQPCP.runClassicalCircuit_nil, htof]
        change (y₁ (subAcc (Fin.last tm.val)) && y₁ (mwPathHitWire M q w L r₀ T N_half tm) ^^
            y₁ (mwFirstHitWire M q w L r₀ T N_half tm)) = fh tm
        dsimp only [y₁]
        rw [hpm_ph, hpm_fh]
        have hnlt : ¬ (tm.val < m) := by dsimp [tm]; omega
        dsimp only [y₀] at hpm_last
        simp only [routingState_mwPathHit, Fin.val_last] at hpm_last
        dsimp only [curSt] at hpm_last
        rw [hpm_last]
        dsimp [curSt, fh]
        simp only [hnlt, ↓reduceIte]
        congr 1
        have hprev_eq :
            decide (∀ i : Fin tm.val, i.val < tm.val →
              st.pathHit ⟨i.val, Nat.lt_trans i.isLt tm.isLt⟩ = false) =
            decide (∀ i : Fin T, i.val < tm.val → st.pathHit i = false) := by
          apply Bool.decide_congr
          constructor
          · intro h i hi
            have := h ⟨i.val, hi⟩ hi
            simpa using this
          · intro h i _
            exact h ⟨i.val, Nat.lt_trans i.isLt tm.isLt⟩ i.isLt
        rw [hprev_eq]
        exact Bool.and_comm _ _
      have heq_upd :
          (fun z : Fin N =>
            if isTarg z then
              Results.PerfectCompletenessQPCP.runClassicalCircuit writeFirst
                (Results.PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀) z
            else y₀ z) =
          Results.PerfectCompletenessQPCP.updateWire y₀ (mwFirstHitWire M q w L r₀ T N_half tm) (fh tm) := by
        funext z
        by_cases hz : z = mwFirstHitWire M q w L r₀ T N_half tm
        · subst hz
          have ht : isTarg (mwFirstHitWire M q w L r₀ T N_half tm) := rfl
          simp [ht, hval_tm, Results.PerfectCompletenessQPCP.updateWire]
        · have hnt : ¬ isTarg z := hz
          simp [hnt, hz, Results.PerfectCompletenessQPCP.updateWire]
      change Results.PerfectCompletenessQPCP.runClassicalCircuit (pmPrev ++ writeFirst ++ pmPrev.reverse) y₀ = _
      rw [hmcu, heq_upd]
      dsimp [y₀]
      rw [updateWire_routingState_firstHit]
      congr 1; congr 1; funext t'
      by_cases htt : t' = tm
      · subst htt
        have hlt1 : tm.val < m + 1 := by dsimp [tm]; omega
        simp [updateWire, hlt1]
      · have hne_val : t'.val ≠ m := fun hv => htt (Fin.ext hv)
        have hiff : t'.val < m ↔ t'.val < m + 1 := by omega
        simp only [updateWire, htt, ↓reduceIte]
        dsimp [curSt]
        by_cases hlt : t'.val < m
        · simp [hlt, hiff.mp hlt]
        · have hn1 : ¬ (t'.val < m + 1) := fun h1 => hlt (hiff.mpr h1)
          simp [hlt, hn1])
  change Results.PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange T).flatMap stepFn) _ = _
  rw [hfull]
  congr 1; congr 1; funext t
  exact ite_eq_left_iff.mpr (fun hn => False.elim (hn t.isLt))

/-- Step (c) of `mwRoutingFullCircuit`: `mwSelectTrialRefCircuit` implements `runSelectTrialRefPure`. -/
theorem runClassicalCircuit_mwSelectTrialRefCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (curP : QubitBasis (q * L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let res := runSelectTrialRefPure st.firstHit (st.goodAcc, st.trials, st.actRef)
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwSelectTrialRefCircuit M q w L r₀ T N_half)
        (routingState d meas curP st u_pf) =
      routingState d meas curP
        { st with goodAcc := res.1, trials := res.2.1, actRef := res.2.2 } u_pf := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let fh := st.firstHit
  let stepC (t : Fin T) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    let copyAcc : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      [.toffoli (mwFirstHitWire M q w L r₀ T N_half t)
        (mwTrialAccWire M q w L r₀ T N_half t)
        (mwGoodAccWire M q w L r₀ T N_half)
        (fin_ne_of_val_ne (by
          have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt
            (show q * L + L < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L by
              unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega)
          change offMwFirstHit M q w L r₀ T + t.val ≠
            offMwTrials M q w L r₀ +
              (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + (q * L + L))
          unfold offMwFirstHit offMwPathHit; omega))
        (fin_ne_of_val_ne (by
          change offMwFirstHit M q w L r₀ T + t.val ≠ offMwGoodAcc M q w L r₀ T + 0
          unfold offMwGoodAcc; omega))
        (fin_ne_of_val_ne (by
          have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt
            (show q * L + L < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L by
              unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega)
          change offMwTrials M q w L r₀ +
              (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + (q * L + L)) ≠
            offMwGoodAcc M q w L r₀ T + 0
          unfold offMwGoodAcc offMwFirstHit offMwPathHit; omega))]
    let swapEnv : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange q).flatMap fun s =>
        Results.PerfectCompletenessQPCP.cswapCircuit
          (mwFirstHitWire M q w L r₀ T N_half t)
          (mwTrialEnvWire M q w L r₀ T N_half t s)
          (mwActRefWire M q w L r₀ T N_half s)
          (fin_ne_of_val_ne (by
            have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega)
            change offMwFirstHit M q w L r₀ T + t.val ≠
              offMwTrials M q w L r₀ +
                (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L +
                  (q * L + (L + 1 + w) + q + s.val))
            unfold offMwFirstHit offMwPathHit; omega))
          (fin_ne_of_val_ne (by
            change offMwFirstHit M q w L r₀ T + t.val ≠ offMwActBell M q w L r₀ T + s.val
            unfold offMwActBell offMwGoodAcc; omega))
          (fin_ne_of_val_ne (by
            have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega)
            change offMwTrials M q w L r₀ +
                (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L +
                  (q * L + (L + 1 + w) + q + s.val)) ≠
              offMwActBell M q w L r₀ T + s.val
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit; omega))
    copyAcc ++ swapEnv
  let embB (b : Bool × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q) :
      QubitBasis N :=
    routingState d meas curP { st with goodAcc := b.1, trials := b.2.1, actRef := b.2.2 } u_pf
  let stepP
      (b : Bool × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q)
      (t : Fin T) :
      Bool × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q :=
    if fh t then
      let dec := Results.PerfectCompletenessQPCP.decodeDummyWires (b.2.1 t)
      (xor dec.2.1.2.1 b.1,
       fun t' => if t' = t then setEnvDummy (b.2.1 t) b.2.2 else b.2.1 t',
       dec.2.2.2)
    else b
  have hfold := runClassicalCircuit_flatMap_eq_foldl (List.finRange T) stepC embB stepP
    (st.goodAcc, st.trials, st.actRef)
    (fun ⟨ga, tr, ar⟩ t _ => by
      dsimp only [stepC, embB, stepP]
      set copyAcc : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N := [.toffoli _ _ _ _ _ _]
      set swapEnv : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N := (List.finRange q).flatMap _
      rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_append]
      let st₀ : MWWorkStruct q w L r₀ T := { st with goodAcc := ga, trials := tr, actRef := ar }
      have hfh_val : st₀.firstHit = fh := rfl
      let ga₁ : Bool :=
        if fh t then xor (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.1.2.1 ga else ga
      have hcopyAcc :
          Results.PerfectCompletenessQPCP.runClassicalCircuit copyAcc
            (routingState d meas curP st₀ u_pf) =
          routingState d meas curP { st₀ with goodAcc := ga₁ } u_pf := by
        dsimp [copyAcc, Results.PerfectCompletenessQPCP.runClassicalCircuit,
          Results.PerfectCompletenessQPCP.runClassicalStep]
        rw [routingState_mwFirstHit, routingState_mwTrial, routingState_mwGoodAcc,
          updateWire_routingState_goodAcc]
        dsimp [st₀, ga₁]
        rw [hfh_val]
        have hacc_bit : tr t ⟨q * L + L, by unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega⟩ =
            (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.1.2.1 := rfl
        rw [hacc_bit]
        cases fh t <;> simp
      rw [hcopyAcc]
      let st₁ : MWWorkStruct q w L r₀ T := { st₀ with goodAcc := ga₁ }
      let swapStep (s : Fin q) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        Results.PerfectCompletenessQPCP.cswapCircuit
          (mwFirstHitWire M q w L r₀ T N_half t)
          (mwTrialEnvWire M q w L r₀ T N_half t s)
          (mwActRefWire M q w L r₀ T N_half s)
          (fin_ne_of_val_ne (by
            have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega)
            change offMwFirstHit M q w L r₀ T + t.val ≠
              offMwTrials M q w L r₀ +
                (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L +
                  (q * L + (L + 1 + w) + q + s.val))
            unfold offMwFirstHit offMwPathHit; omega))
          (fin_ne_of_val_ne (by
            change offMwFirstHit M q w L r₀ T + t.val ≠ offMwActBell M q w L r₀ T + s.val
            unfold offMwActBell offMwGoodAcc; omega))
          (fin_ne_of_val_ne (by
            have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega)
            change offMwTrials M q w L r₀ +
                (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L +
                  (q * L + (L + 1 + w) + q + s.val)) ≠
              offMwActBell M q w L r₀ T + s.val
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit; omega))
      by_cases hft : fh t
      · simp only [hft, ↓reduceIte]
        let u_env (s : Fin q) : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
          ⟨q * L + (L + 1 + w) + q + s.val, by unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega⟩
        let partialTr (m : ℕ) (hm : m ≤ q) :
            QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
          fun u =>
            if h : q * L + (L + 1 + w) + q ≤ u.val ∧ u.val < q * L + (L + 1 + w) + q + m then
              ar ⟨u.val - (q * L + (L + 1 + w) + q), by omega⟩
            else tr t u
        have hswap := Results.PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv swapStep
          (fun m y_m =>
            ∀ hm : m ≤ q,
              y_m = routingState d meas curP
                { st₁ with
                  trials := fun t' => if t' = t then partialTr m hm else tr t'
                  actRef := fun s => if s.val < m then tr t (u_env s) else ar s } u_pf)
          (routingState d meas curP st₁ u_pf)
          (fun hm0 => by
            have htr0 : (fun t' => if t' = t then partialTr 0 hm0 else tr t') = st₁.trials := by
              funext t'
              by_cases htt : t' = t
              · subst htt; simp only [↓reduceIte]; funext u; dsimp [partialTr, st₁, st₀]
                exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
              · simp [htt, st₁, st₀]
            have har0 : (fun s : Fin q => if s.val < 0 then tr t (u_env s) else ar s) = st₁.actRef := by
              funext s; simp [st₁, st₀]
            rw [htr0, har0])
          (fun m hm y_m hy_m _ => by
            let sm : Fin q := ⟨m, hm⟩
            let curS : MWWorkStruct q w L r₀ T :=
              { st₁ with
                trials := fun t' => if t' = t then partialTr m (Nat.le_of_lt hm) else tr t'
                actRef := fun s => if s.val < m then tr t (u_env s) else ar s }
            rw [hy_m (Nat.le_of_lt hm)]
            change Results.PerfectCompletenessQPCP.runClassicalCircuit (swapStep sm)
                (routingState d meas curP curS u_pf) = _
            dsimp [swapStep]
            rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit]
            have hctrl_t : routingState d meas curP curS u_pf
                (mwFirstHitWire M q w L r₀ T N_half t) = true := by
              rw [routingState_mwFirstHit]; exact hft
            rw [hctrl_t, ite_eq_left_iff.mpr (fun hn => False.elim (hn rfl))]
            have href_m : routingState d meas curP curS u_pf
                (mwActRefWire M q w L r₀ T N_half sm) = ar sm := by
              rw [routingState_mwActRef]; dsimp [curS, sm]; simp
            have henv_m : routingState d meas curP curS u_pf
                (mwTrialEnvWire M q w L r₀ T N_half t sm) = tr t (u_env sm) := by
              change routingState d meas curP curS u_pf
                  (mwTrialWire M q w L r₀ T N_half t (u_env sm)) = _
              rw [routingState_mwTrial]; dsimp [curS, partialTr, u_env, sm]; simp
            rw [href_m, henv_m]
            change Results.PerfectCompletenessQPCP.updateWire
                (Results.PerfectCompletenessQPCP.updateWire (routingState d meas curP curS u_pf)
                  (mwTrialWire M q w L r₀ T N_half t (u_env sm)) (ar sm))
                (mwActRefWire M q w L r₀ T N_half sm) (tr t (u_env sm)) = _
            rw [updateWire_routingState_trial, updateWire_routingState_actRef]
            congr 1; congr 1
            · funext t'
              by_cases htt : t' = t
              · subst htt; simp only [↓reduceIte]; funext u
                by_cases hu : u = u_env sm
                · subst hu
                  simp only [updateWire, ↓reduceIte]
                  dsimp [partialTr, u_env, sm]
                  have hh : q * L + (L + 1 + w) + q ≤ q * L + (L + 1 + w) + q + m ∧
                      q * L + (L + 1 + w) + q + m < q * L + (L + 1 + w) + q + (m + 1) := by omega
                  split_ifs
                  congr 1; apply Fin.ext; dsimp; omega
                · simp only [updateWire, hu, ↓reduceIte]
                  have hne_u : u.val ≠ q * L + (L + 1 + w) + q + m :=
                    fun hv => hu (Fin.ext hv)
                  dsimp [curS, partialTr]; simp only [↓reduceIte]
                  split_ifs <;> first | rfl | omega
              · simp [htt, curS]
            · funext s'
              by_cases hsm : s' = sm
              · subst hsm
                have hlt1 : sm.val < m + 1 := by dsimp [sm]; omega
                simp [updateWire, hlt1]
              · have hne_val : s'.val ≠ m := fun hv => hsm (Fin.ext hv)
                have hiff : s'.val < m ↔ s'.val < m + 1 := by omega
                simp only [updateWire, hsm, ↓reduceIte]
                dsimp [curS]
                by_cases hlt : s'.val < m
                · simp [hlt, hiff.mp hlt]
                · have hn1 : ¬ (s'.val < m + 1) := fun h1 => hlt (hiff.mpr h1)
                  simp [hlt, hn1])
        change Results.PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange q).flatMap swapStep) _ = _
        rw [hswap (le_refl q)]
        have htr_end : partialTr q (le_refl q) = setEnvDummy (tr t) ar := by
          apply (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).symm.injective
          change Results.PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q)) =
            Results.PerfectCompletenessQPCP.decodeDummyWires (setEnvDummy (tr t) ar)
          rw [decodeDummyWires_setEnvDummy]
          have hd1 : (Results.PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q))).1 =
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 := by
            funext s bit
            have hsb := Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
            dsimp [Results.PerfectCompletenessQPCP.decodeDummyWires, partialTr]
            exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
          have hd2 : (Results.PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q))).2.1 =
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.1 := by
            refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun j => ?_))
            · dsimp [Results.PerfectCompletenessQPCP.decodeDummyWires, partialTr]
              exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
            · dsimp [Results.PerfectCompletenessQPCP.decodeDummyWires, partialTr]
              exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
            · dsimp [Results.PerfectCompletenessQPCP.decodeDummyWires, partialTr]
              exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
          have hd3 : (Results.PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q))).2.2.1 =
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.2.1 := by
            funext s
            dsimp [Results.PerfectCompletenessQPCP.decodeDummyWires, partialTr]
            exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
          have hd4 : (Results.PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q))).2.2.2 = ar := by
            funext s
            dsimp [Results.PerfectCompletenessQPCP.decodeDummyWires, partialTr]
            have hh : q * L + (L + 1 + w) + q ≤ q * L + (L + 1 + w) + q + s.val ∧
                q * L + (L + 1 + w) + q + s.val < q * L + (L + 1 + w) + q + q := by omega
            split_ifs
            congr 1; apply Fin.ext; dsimp; omega
          exact Prod.ext hd1 (Prod.ext hd2 (Prod.ext hd3 hd4))
        have har_end : (fun s : Fin q => if s.val < q then tr t (u_env s) else ar s) =
            (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.2.2 := by
          funext s; exact ite_eq_left_iff.mpr (fun hn => False.elim (hn s.isLt))
        dsimp [st₁, st₀, ga₁]
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hft)), htr_end, har_end]
      · simp only [hft, Bool.false_eq_true, ↓reduceIte]
        have hswap_id := Results.PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv swapStep
          (fun _ y_m => y_m = routingState d meas curP st₁ u_pf)
          (routingState d meas curP st₁ u_pf) rfl
          (fun m hm y_m hy_m => by
            rw [hy_m]
            dsimp [swapStep]
            rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit,
              routingState_mwFirstHit]
            have hctrl_f : st₁.firstHit t = false := Bool.eq_false_iff.mpr hft
            rw [hctrl_f]; rfl)
        change Results.PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange q).flatMap swapStep) _ = _
        rw [hswap_id]
        dsimp [st₁, st₀, ga₁]
        simp [hft])
  have hfold_eq : List.foldl stepP (st.goodAcc, st.trials, st.actRef) (List.finRange T) =
      runSelectTrialRefPure st.firstHit (st.goodAcc, st.trials, st.actRef) := rfl
  change Results.PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange T).flatMap stepC)
      (embB (st.goodAcc, st.trials, st.actRef)) = _
  rw [hfold, hfold_eq]

/-- Step (d) of `mwRoutingFullCircuit`: `mwRouteProofCircuit` implements `runRouteProofPure`. -/
theorem runClassicalCircuit_mwRouteProofCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let r : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
    let curP₀ := curPathBitsOf d r
    let slot_r := Results.PerfectCompletenessQPCP.selRoundSlotOf 0 hML d hd r
    let res := runRouteProofPure slot_r (st.actPf, u_pf)
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwRouteProofCircuit M q w L r₀ T N_half)
        (routingState d meas curP₀ st u_pf) =
      routingState d meas curP₀ { st with actPf := res.1 } res.2 := by
  intro r curP₀ slot_r res
  let N := strongVerTotalWires M q w L r₀ T N_half
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
  let innerSA (s : Fin q) (a : Fin q') : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    let eqSA : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      Results.PerfectCompletenessQPCP.eqBitBlockCircuit
        (scrCurPathWire M q w L r₀ T N_half s)
        (strongVerNAQueryWire M q w L r₀ T N_half a)
        (scrEqLEmb M q w L r₀ T N_half)
        (scrRouteMatchWire M q w L r₀ T N_half)
        (fun bit u => fin_ne_of_val_ne (by
          have hsb := Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
          change offScrCurPath M q w L r₀ T + (s.val * L + bit.val) ≠
            offScrEqL M q w L r₀ T + u.val
          unfold offScrEqL offScrPrefT offScrEqQL; omega))
        (fun bit u => fin_ne_of_val_ne (by
          have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
            (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
          change (strongVerNAQueryWire M q w L r₀ T N_half a bit).val ≠
            offScrEqL M q w L r₀ T + u.val
          unfold offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0 offCleanScr
            offMwWork; omega))
        (fun bit => fin_ne_of_val_ne (by
          have hsb := Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
          change offScrCurPath M q w L r₀ T + (s.val * L + bit.val) ≠
            offScrRouteMatch M q w L r₀ T + 0
          unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL; omega))
        (fun bit => fin_ne_of_val_ne (by
          have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
            (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
          change (strongVerNAQueryWire M q w L r₀ T N_half a bit).val ≠
            offScrRouteMatch M q w L r₀ T + 0
          unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0
            offCleanScr offMwWork; omega))
        (fun u => fin_ne_of_val_ne (by
          change offScrEqL M q w L r₀ T + u.val ≠ offScrRouteMatch M q w L r₀ T + 0
          unfold offScrRouteMatch; omega))
    let swapSA : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      Results.PerfectCompletenessQPCP.cswapCircuit
        (scrRouteMatchWire M q w L r₀ T N_half)
        (strongVerProofWire M q w L r₀ T N_half a)
        (mwActPfWire M q w L r₀ T N_half s)
        (fin_ne_of_val_ne (by
          have h1 := offScrZero_end M q w L r₀ T
          have h2 := offMwDP_end M q w L r₀ T N_half
          unfold offScrZero offScrGood at h1
          unfold offMwDP offMwStay offMwMeas at h2
          change offScrRouteMatch M q w L r₀ T + 0 ≠
            strongSelTotalWires M q w L r₀ T N_half + a.val
          omega))
        (fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          change offScrRouteMatch M q w L r₀ T + 0 ≠ offMwActBell M q w L r₀ T + (q + s.val)
          unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0
          omega))
        (fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          have h1 := offScrZero_end M q w L r₀ T
          have h2 := offMwDP_end M q w L r₀ T N_half
          unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
            offScrCurPath offScrPrefR0 at h1
          unfold offMwDP offMwStay offMwMeas at h2
          change strongSelTotalWires M q w L r₀ T N_half + a.val ≠
            offMwActBell M q w L r₀ T + (q + s.val)
          omega))
    eqSA ++ swapSA ++ eqSA.reverse
  let rowS (s : Fin q) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    (List.finRange q').flatMap (innerSA s)
  have hrowS : ∀ (s : Fin q) (ap : QubitBasis q) (up : QubitBasis q'),
      Results.PerfectCompletenessQPCP.runClassicalCircuit (rowS s)
        (routingState d meas curP₀ { st with actPf := ap } up) =
      routingState d meas curP₀
        { st with actPf := updateWire ap s (up (slot_r s)) }
        (updateWire up (slot_r s) (ap s)) := by
    intro s ap up
    have hsingleSA : ∀ (a : Fin q') (ap' : QubitBasis q) (up' : QubitBasis q'),
        Results.PerfectCompletenessQPCP.runClassicalCircuit (innerSA s a)
          (routingState d meas curP₀ { st with actPf := ap' } up') =
        if a = slot_r s then
          routingState d meas curP₀
            { st with actPf := updateWire ap' s (up' a) }
            (updateWire up' a (ap' s))
        else routingState d meas curP₀ { st with actPf := ap' } up' := by
      intro a ap' up'
      let stA : MWWorkStruct q w L r₀ T := { st with actPf := ap' }
      let y₀ := routingState d meas curP₀ stA up'
      let isTarg (z : Fin N) : Prop :=
        z = strongVerProofWire M q w L r₀ T N_half a ∨ z = mwActPfWire M q w L r₀ T N_half s
      dsimp only [innerSA]
      set eqSA : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        Results.PerfectCompletenessQPCP.eqBitBlockCircuit _ _ _ _ _ _ _ _ _
      set swapSA : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        Results.PerfectCompletenessQPCP.cswapCircuit _ _ _ _ _ _
      have hdisj_eq : ∀ z : Fin N, isTarg z → ∀ g ∈ eqSA,
          Results.PerfectCompletenessQPCP.stepDisjointWire g z := by
        intro z hz
        have h1 := offScrZero_end M q w L r₀ T
        have h2 := offMwDP_end M q w L r₀ T N_half
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwDP offMwStay offMwMeas at h2
        rcases hz with rfl | rfl
        · exact Results.PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
            (fun bit => fin_ne_of_val_ne (by
              have hsb := Results.PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
              unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL at h1
              change strongSelTotalWires M q w L r₀ T N_half + a.val ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              omega))
            (fun bit => fin_ne_of_val_ne (by
              have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
                (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
              have hb := baseSelWires_le_strongSel M q w L r₀ T N_half
              change strongSelTotalWires M q w L r₀ T N_half + a.val ≠
                (strongVerNAQueryWire M q w L r₀ T N_half a bit).val
              omega))
            (fun u => fin_ne_of_val_ne (by
              unfold offScrZero offScrGood offScrRouteMatch at h1
              change strongSelTotalWires M q w L r₀ T N_half + a.val ≠
                offScrEqL M q w L r₀ T + u.val
              omega))
            (fin_ne_of_val_ne (by
              unfold offScrZero offScrGood at h1
              change strongSelTotalWires M q w L r₀ T N_half + a.val ≠
                offScrRouteMatch M q w L r₀ T + 0
              omega))
        · exact Results.PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
            (fun bit => fin_ne_of_val_ne (by
              change offMwActBell M q w L r₀ T + (q + s.val) ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath offScrPrefR0; omega))
            (fun bit => fin_ne_of_val_ne (by
              have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
                (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
              change offMwActBell M q w L r₀ T + (q + s.val) ≠
                (strongVerNAQueryWire M q w L r₀ T N_half a bit).val
              unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx
                offMwWork; omega))
            (fun u => fin_ne_of_val_ne (by
              change offMwActBell M q w L r₀ T + (q + s.val) ≠ offScrEqL M q w L r₀ T + u.val
              unfold offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
            (fin_ne_of_val_ne (by
              change offMwActBell M q w L r₀ T + (q + s.val) ≠ offScrRouteMatch M q w L r₀ T + 0
              unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0
              omega))
      have hswap_untouched : ∀ (u : QubitBasis N) (z : Fin N), ¬ isTarg z →
          Results.PerfectCompletenessQPCP.runClassicalCircuit swapSA u z = u z := by
        intro u z hnz
        dsimp [swapSA]
        rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit]
        split_ifs
        · have hne1 : z ≠ strongVerProofWire M q w L r₀ T N_half a := fun h => hnz (Or.inl h)
          have hne2 : z ≠ mwActPfWire M q w L r₀ T N_half s := fun h => hnz (Or.inr h)
          simp [Results.PerfectCompletenessQPCP.updateWire, hne1, hne2]
        · rfl
      have hmcu := Results.PerfectCompletenessQPCP.runClassicalCircuit_compute_multiCopy_uncompute
        eqSA swapSA isTarg hdisj_eq hswap_untouched y₀
      have heqB :
          Results.PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀ =
            Results.PerfectCompletenessQPCP.updateWire y₀ (scrRouteMatchWire M q w L r₀ T N_half)
              (xor (decide (∀ bit : Fin L,
                    y₀ (scrCurPathWire M q w L r₀ T N_half s bit) =
                      y₀ (strongVerNAQueryWire M q w L r₀ T N_half a bit)))
                (y₀ (scrRouteMatchWire M q w L r₀ T N_half))) :=
        Results.PerfectCompletenessQPCP.runClassicalCircuit_eqBitBlockCircuit
          (scrCurPathWire M q w L r₀ T N_half s)
          (strongVerNAQueryWire M q w L r₀ T N_half a)
          (scrEqLEmb M q w L r₀ T N_half)
          (scrRouteMatchWire M q w L r₀ T N_half) _ _ _ _ _ y₀
          (fun u => routingState_scrEqL d meas curP₀ stA up' u)
      have hmatch_val :
          (Results.PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀)
            (scrRouteMatchWire M q w L r₀ T N_half) = decide (a = slot_r s) := by
        dsimp [eqSA]
        rw [heqB]
        dsimp only [y₀]
        simp only [Results.PerfectCompletenessQPCP.updateWire, ↓reduceIte, routingState_scrRouteMatch,
          Bool.xor_false]
        apply Bool.decide_congr
        have hiff := Results.PerfectCompletenessQPCP.selRoundSlotOf_match_iff 0 hML d hd r s a
        rw [← hiff]
        refine forall_congr' fun bit => ?_
        dsimp [y₀, curP₀]
        rw [routingState_scrCurPath, curPathBitsOf_pair, routingState_naQuery,
          (Results.PerfectCompletenessQPCP.selFinalBits_props 0 rfl hML d hd).1 r _]
        rfl
      have hrm_ne_pf : strongVerProofWire M q w L r₀ T N_half a ≠
          scrRouteMatchWire M q w L r₀ T N_half := fin_ne_of_val_ne (by
        have h1 := offScrZero_end M q w L r₀ T
        have h2 := offMwDP_end M q w L r₀ T N_half
        unfold offScrZero offScrGood at h1
        unfold offMwDP offMwStay offMwMeas at h2
        change strongSelTotalWires M q w L r₀ T N_half + a.val ≠ offScrRouteMatch M q w L r₀ T + 0
        omega)
      have hrm_ne_ap : mwActPfWire M q w L r₀ T N_half s ≠
          scrRouteMatchWire M q w L r₀ T N_half := fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        change offMwActBell M q w L r₀ T + (q + s.val) ≠ offScrRouteMatch M q w L r₀ T + 0
        unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega)
      have hpf_ne_ap : strongVerProofWire M q w L r₀ T N_half a ≠
          mwActPfWire M q w L r₀ T N_half s := fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        have h1 := offScrZero_end M q w L r₀ T
        have h2 := offMwDP_end M q w L r₀ T N_half
        unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
          offScrCurPath offScrPrefR0 at h1
        unfold offMwDP offMwStay offMwMeas at h2
        change strongSelTotalWires M q w L r₀ T N_half + a.val ≠
          offMwActBell M q w L r₀ T + (q + s.val)
        omega)
      have hy1_pf : Results.PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀
          (strongVerProofWire M q w L r₀ T N_half a) = up' a := by
        dsimp [eqSA]; rw [heqB]
        simp [Results.PerfectCompletenessQPCP.updateWire, hrm_ne_pf, y₀]
      have hy1_ap : Results.PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀
          (mwActPfWire M q w L r₀ T N_half s) = ap' s := by
        dsimp [eqSA]; rw [heqB]
        simp [Results.PerfectCompletenessQPCP.updateWire, hrm_ne_ap, y₀, stA]
      change Results.PerfectCompletenessQPCP.runClassicalCircuit (eqSA ++ swapSA ++ eqSA.reverse) y₀ = _
      rw [hmcu]
      by_cases has : a = slot_r s
      · subst has
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn rfl))]
        have hrew :
            (fun z : Fin N =>
              if isTarg z then
                Results.PerfectCompletenessQPCP.runClassicalCircuit swapSA
                  (Results.PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀) z
              else y₀ z) =
            Results.PerfectCompletenessQPCP.updateWire
              (Results.PerfectCompletenessQPCP.updateWire y₀
                (strongVerProofWire M q w L r₀ T N_half (slot_r s)) (ap' s))
              (mwActPfWire M q w L r₀ T N_half s) (up' (slot_r s)) := by
          funext z
          dsimp [swapSA]
          rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit, hmatch_val]
          simp only [decide_true, ↓reduceIte, hy1_pf, hy1_ap]
          by_cases hz1 : z = strongVerProofWire M q w L r₀ T N_half (slot_r s)
          · subst hz1
            have ht : isTarg (strongVerProofWire M q w L r₀ T N_half (slot_r s)) := Or.inl rfl
            simp [ht, Results.PerfectCompletenessQPCP.updateWire, hpf_ne_ap]
          · by_cases hz2 : z = mwActPfWire M q w L r₀ T N_half s
            · subst hz2
              have ht : isTarg (mwActPfWire M q w L r₀ T N_half s) := Or.inr rfl
              simp [ht, Results.PerfectCompletenessQPCP.updateWire]
            · have hnt : ¬ isTarg z := fun h => h.elim hz1 hz2
              simp only [hnt, ↓reduceIte, Results.PerfectCompletenessQPCP.updateWire, hz1, hz2]
        rw [hrew]
        dsimp only [y₀, stA]
        rw [updateWire_routingState_proof, updateWire_routingState_actPf]
      · rw [ite_eq_right_iff.mpr (fun hn => False.elim (has hn))]
        funext z
        by_cases hz : isTarg z
        · simp only [hz, ↓reduceIte]
          dsimp [swapSA]
          rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit, hmatch_val]
          simp only [has, decide_false, Bool.false_eq_true, ↓reduceIte]
          rcases hz with rfl | rfl
          · rw [hy1_pf]; exact (routingState_proof d meas curP₀ stA up' a).symm
          · rw [hy1_ap]; exact (routingState_mwActPf d meas curP₀ stA up' s).symm
        · simp only [hz, ↓reduceIte]; rfl
    have hinv := Results.PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv (innerSA s)
      (fun m y_m =>
        y_m = routingState d meas curP₀
          { st with actPf := if (slot_r s).val < m then updateWire ap s (up (slot_r s)) else ap }
          (if (slot_r s).val < m then updateWire up (slot_r s) (ap s) else up))
      (routingState d meas curP₀ { st with actPf := ap } up) (by simp)
      (fun m hm y_m hy_m => by
        rw [hy_m, hsingleSA ⟨m, hm⟩]
        by_cases ham : (⟨m, hm⟩ : Fin q') = slot_r s
        · have hm_eq : (slot_r s).val = m := (congrArg Fin.val ham).symm
          have hnlt : ¬ ((slot_r s).val < m) := by omega
          have hlt1 : (slot_r s).val < m + 1 := by omega
          rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn ham)), ham]; simp [hnlt, hlt1]
        · have hne_val : (slot_r s).val ≠ m := fun hv => ham (Fin.ext hv.symm)
          have hiff : (slot_r s).val < m ↔ (slot_r s).val < m + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun hn => False.elim (ham hn))]
          by_cases hlt : (slot_r s).val < m
          · simp [hlt, hiff.mp hlt]
          · have hn1 : ¬ ((slot_r s).val < m + 1) := fun h1 => hlt (hiff.mpr h1)
            simp [hlt, hn1])
    change Results.PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange q').flatMap (innerSA s)) _ = _
    rw [hinv,
      ite_eq_left_iff.mpr (fun hn => False.elim (hn (slot_r s).isLt)),
      ite_eq_left_iff.mpr (fun hn => False.elim (hn (slot_r s).isLt))]
  let embP (p : QubitBasis q × QubitBasis q') : QubitBasis N :=
    routingState d meas curP₀ { st with actPf := p.1 } p.2
  let stepP (p : QubitBasis q × QubitBasis q') (s : Fin q) : QubitBasis q × QubitBasis q' :=
    let a := slot_r s
    (updateWire p.1 s (p.2 a), updateWire p.2 a (p.1 s))
  have hfold := runClassicalCircuit_flatMap_eq_foldl (List.finRange q) rowS embP stepP
    (st.actPf, u_pf) (fun ⟨ap, up⟩ s _ => hrowS s ap up)
  have hfold_eq : List.foldl stepP (st.actPf, u_pf) (List.finRange q) = res := rfl
  change Results.PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange q).flatMap rowS)
      (embP (st.actPf, u_pf)) = _
  rw [hfold, hfold_eq]

/-- **Complete Classical Evaluation of `mwRoutingFullCircuit` on `embStep`**:
for any valid selection outcome `d` and active-subspace basis state `(st, u_pf)`,
`mwRoutingFullCircuit` preserves `Set.range (embStep d meas)`, cleans all scratch wires back to
`false`, and implements `routedStatePure hML d hd st u_pf`. -/
theorem runClassicalCircuit_mwRoutingFullCircuit_embStep {M q w L r₀ T N_half : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwRoutingFullCircuit M q w L r₀ T N_half)
        (embStep d meas (encodeMwWork st, u_pf)) =
      let res := routedStatePure hML d hd st u_pf
      embStep d meas (encodeMwWork res.1, res.2) := by
  unfold mwRoutingFullCircuit
  rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_append,
    Results.PerfectCompletenessQPCP.runClassicalCircuit_append,
    Results.PerfectCompletenessQPCP.runClassicalCircuit_append,
    Results.PerfectCompletenessQPCP.runClassicalCircuit_append,
    Results.PerfectCompletenessQPCP.runClassicalCircuit_append]
  let r : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
  let curP₀ := curPathBitsOf d r
  have h0 : Results.PerfectCompletenessQPCP.runClassicalCircuit
      (compCurPathCircuit M q w L r₀ T N_half)
      (embStep d meas (encodeMwWork st, u_pf)) =
      routingState d meas curP₀ st u_pf := by
    rw [← routingState_zero d meas st u_pf,
      runClassicalCircuit_compCurPathCircuit_routingState hML d hd meas (zeroQubits (q * L)) st u_pf]
    congr 1; funext k; change xor (curP₀ k) false = curP₀ k; simp
  rw [h0]
  rw [runClassicalCircuit_mwPathHitCircuit_routingState hML d hd meas st u_pf]
  rw [runClassicalCircuit_mwFirstHitCircuit_routingState d meas curP₀ _ u_pf]
  rw [runClassicalCircuit_mwSelectTrialRefCircuit_routingState d meas curP₀ _ u_pf]
  let st_c : MWWorkStruct q w L r₀ T :=
    let S_r := Results.PerfectCompletenessQPCP.pathOfValidDummy (d r) (hd r)
    let ph : Fin T → Bool := fun t =>
      xor (decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (st.trials t)).1 =
            Results.PerfectCompletenessQPCP.encodePathBits L S_r))
        (st.pathHit t)
    let fh : Fin T → Bool := fun t =>
      xor (decide (ph t = true ∧ ∀ i : Fin T, i.val < t.val → ph i = false))
        (st.firstHit t)
    let resSel := runSelectTrialRefPure fh (st.goodAcc, st.trials, st.actRef)
    { st with trials := resSel.2.1, pathHit := ph, firstHit := fh,
              goodAcc := resSel.1, actRef := resSel.2.2 }
  change Results.PerfectCompletenessQPCP.runClassicalCircuit
      (compCurPathCircuit M q w L r₀ T N_half).reverse
      (Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwRouteProofCircuit M q w L r₀ T N_half)
        (routingState d meas (curPathBitsOf d (bitVecEquivFin r₀ st_c.idx)) st_c u_pf)) = _
  rw [runClassicalCircuit_mwRouteProofCircuit_routingState hML d hd meas st_c u_pf]
  let res := routedStatePure hML d hd st u_pf
  have hres_idx : res.1.idx = st.idx := rfl
  have hfwd_out :
      Results.PerfectCompletenessQPCP.runClassicalCircuit
        (compCurPathCircuit M q w L r₀ T N_half)
        (embStep d meas (encodeMwWork res.1, res.2)) =
      routingState d meas (curPathBitsOf d (bitVecEquivFin r₀ st_c.idx)) res.1 res.2 := by
    rw [← routingState_zero d meas res.1 res.2,
      runClassicalCircuit_compCurPathCircuit_routingState hML d hd meas (zeroQubits (q * L)) res.1 res.2]
    congr 1; funext k
    rw [hres_idx]; change xor (curP₀ k) false = curP₀ k; simp
  change Results.PerfectCompletenessQPCP.runClassicalCircuit
      (compCurPathCircuit M q w L r₀ T N_half).reverse
      (routingState d meas (curPathBitsOf d (bitVecEquivFin r₀ st_c.idx)) res.1 res.2) =
    embStep d meas (encodeMwWork res.1, res.2)
  rw [← hfwd_out, Results.PerfectCompletenessQPCP.runClassicalCircuit_reverse]

end RoutingAndSubspace

/-! ## 4. Single-Step First-Hit Postselected Bell Teleportation (`V₀ᴴ P₁ V₀ = empHam`) -/

section SingleStepTeleport

/-- Embedding of the `2 * N_half` deferred Marriott–Watrous measurement wires into `strongVerTotalWires`. -/
def embMeas (M q w L r₀ T N_half : ℕ) :
    Fin (2 * N_half) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) where
  toFun := mwMeasWire M q w L r₀ T N_half
  inj' _ _ h := Fin.ext (Results.PerfectCompletenessQPCP.mkBlockWire_inj h)

lemma stepDisjointWire_mwStepTemplate_mwMeas (M q w L r₀ T N_half : ℕ)
    (step : Fin (2 * N_half)) :
    ∀ g ∈ mwStepTemplate M q w L r₀ T N_half,
      Results.PerfectCompletenessQPCP.stepDisjointWire g (mwMeasWire M q w L r₀ T N_half step) := by
  let ms := mwMeasWire M q w L r₀ T N_half step
  have hms_val : ms.val = offMwDeferred M q w L r₀ T + step.val := rfl
  have h0_end := offMwActBell_end M q w L r₀ T
  have h1_end := offScrZero_end M q w L r₀ T
  have h2_end := offMwDP_end M q w L r₀ T N_half
  have hlt_def : ∀ {u : Fin (strongVerTotalWires M q w L r₀ T N_half)},
      u.val < offMwDeferred M q w L r₀ T → ms ≠ u :=
    fun hu => fin_ne_of_val_ne (by rw [hms_val]; omega)
  have hbase_lt : baseSelWires M q w L r₀ < offMwDeferred M q w L r₀ T := by
    unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
      offScrCurPath offScrPrefR0 offCleanScr offMwWork at h1_end; omega
  have hwk_lt : offCleanScr M q w L r₀ T < offMwDeferred M q w L r₀ T := by
    unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
      offScrCurPath offScrPrefR0 at h1_end; omega
  have hone_lt : (strongVerOneWire M q w L r₀ T N_half).val < offMwDeferred M q w L r₀ T :=
    Nat.lt_trans (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt hbase_lt
  have hnaq_lt : ∀ a bit, (strongVerNAQueryWire M q w L r₀ T N_half a bit).val <
      offMwDeferred M q w L r₀ T :=
    fun a bit => Nat.lt_trans (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt hbase_lt
  have hpath_lt : ∀ r s bit, (strongVerPathWire M q w L r₀ T N_half r s bit).val <
      offMwDeferred M q w L r₀ T :=
    fun r s bit => Nat.lt_trans (Results.PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt hbase_lt
  have hidx_lt : ∀ b, (mwIdxWire M q w L r₀ T N_half b).val < offMwDeferred M q w L r₀ T :=
    fun b => Nat.lt_trans (by
      change offMwIdx M q w L r₀ + b.val < offCleanScr M q w L r₀ T
      unfold offCleanScr offMwIdx offMwWork mwWorkWidth; omega) hwk_lt
  have htr_lt : ∀ t u, (mwTrialWire M q w L r₀ T N_half t u).val < offMwDeferred M q w L r₀ T :=
    fun t u => Nat.lt_trans (by
      have := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
      change offMwTrials M q w L r₀ + (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) <
        offCleanScr M q w L r₀ T
      unfold offCleanScr offMwTrials offMwIdx offMwWork mwWorkWidth; omega) hwk_lt
  have hph_lt : ∀ t, (mwPathHitWire M q w L r₀ T N_half t).val < offMwDeferred M q w L r₀ T :=
    fun t => Nat.lt_trans (by
      change offMwPathHit M q w L r₀ T + t.val < offCleanScr M q w L r₀ T
      unfold offCleanScr offMwPathHit offMwTrials offMwIdx offMwWork mwWorkWidth; omega) hwk_lt
  have hfh_lt : ∀ t, (mwFirstHitWire M q w L r₀ T N_half t).val < offMwDeferred M q w L r₀ T :=
    fun t => Nat.lt_trans (by
      change offMwFirstHit M q w L r₀ T + t.val < offCleanScr M q w L r₀ T
      unfold offCleanScr offMwFirstHit offMwPathHit offMwTrials offMwIdx offMwWork mwWorkWidth; omega) hwk_lt
  have hga_lt : (mwGoodAccWire M q w L r₀ T N_half).val < offMwDeferred M q w L r₀ T :=
    Nat.lt_trans (by
      change offMwGoodAcc M q w L r₀ T + 0 < offCleanScr M q w L r₀ T
      unfold offCleanScr offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx
        offMwWork mwWorkWidth; omega) hwk_lt
  have hab_lt : ∀ k, (mwActBellWire M q w L r₀ T N_half k).val < offMwDeferred M q w L r₀ T :=
    fun k => Nat.lt_trans (by
      change offMwActBell M q w L r₀ T + k.val < offCleanScr M q w L r₀ T
      unfold offCleanScr at h0_end ⊢; omega) hwk_lt
  have hpr0_lt : ∀ s, (scrPrefR0Wire M q w L r₀ T N_half s).val < offMwDeferred M q w L r₀ T :=
    fun s => by
      change offScrPrefR0 M q w L r₀ T + s.val < offMwDeferred M q w L r₀ T
      unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
        offScrCurPath at h1_end; omega
  have hcp_lt : ∀ k, (scrCurPathFlatWire M q w L r₀ T N_half k).val < offMwDeferred M q w L r₀ T :=
    fun k => by
      change offScrCurPath M q w L r₀ T + k.val < offMwDeferred M q w L r₀ T
      unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL at h1_end; omega
  have heqql_lt : ∀ s, (scrEqQLWire M q w L r₀ T N_half s).val < offMwDeferred M q w L r₀ T :=
    fun s => by
      change offScrEqQL M q w L r₀ T + s.val < offMwDeferred M q w L r₀ T
      unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT at h1_end; omega
  have hpt_lt : ∀ s, (scrPrefTWire M q w L r₀ T N_half s).val < offMwDeferred M q w L r₀ T :=
    fun s => by
      change offScrPrefT M q w L r₀ T + s.val < offMwDeferred M q w L r₀ T
      unfold offScrZero offScrGood offScrRouteMatch offScrEqL at h1_end; omega
  have heql_lt : ∀ s, (scrEqLWire M q w L r₀ T N_half s).val < offMwDeferred M q w L r₀ T :=
    fun s => by
      change offScrEqL M q w L r₀ T + s.val < offMwDeferred M q w L r₀ T
      unfold offScrZero offScrGood offScrRouteMatch at h1_end; omega
  have hrm_lt : (scrRouteMatchWire M q w L r₀ T N_half).val < offMwDeferred M q w L r₀ T := by
    change offScrRouteMatch M q w L r₀ T + 0 < offMwDeferred M q w L r₀ T
    unfold offScrZero offScrGood at h1_end; omega
  have hpf_ne : ∀ a, ms ≠ strongVerProofWire M q w L r₀ T N_half a :=
    fun a => fin_ne_of_val_ne (by
      rw [hms_val]; dsimp [strongVerProofWire]
      unfold offMwDP offMwStay offMwMeas at h2_end; omega)
  have hCompCur : ∀ g ∈ compCurPathCircuit M q w L r₀ T N_half,
      Results.PerfectCompletenessQPCP.stepDisjointWire g ms := by
    unfold compCurPathCircuit
    refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun r _ => ?_
    dsimp only
    refine Results.PerfectCompletenessQPCP.stepDisjointWire_append
      (Results.PerfectCompletenessQPCP.stepDisjointWire_append ?hcomp ?_)
      (stepDisjointWire_reverse_strong _ ms ?hcomp)
    case hcomp =>
      refine Results.PerfectCompletenessQPCP.stepDisjointWire_append ?_
        (Results.PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ ms
          (fun b => hlt_def (hidx_lt b)) (fun s => hlt_def (hpr0_lt s)))
      refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun b _ g hg => ?_
      split_ifs at hg
      · simp only [List.mem_singleton] at hg; subst hg; exact hlt_def (hidx_lt b)
      · exact False.elim (List.not_mem_nil hg)
    · refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun s _ g hg => ?_
      rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩
      exact ⟨hlt_def (hpr0_lt _), hlt_def (hpath_lt r s bit), hlt_def (hcp_lt _)⟩
  unfold mwStepTemplate
  refine Results.PerfectCompletenessQPCP.stepDisjointWire_append
    (Results.PerfectCompletenessQPCP.stepDisjointWire_append
      (Results.PerfectCompletenessQPCP.stepDisjointWire_append
        (Results.PerfectCompletenessQPCP.stepDisjointWire_append
          (Results.PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_) ?_) ?_) ?_) ?_
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hlt_def hone_lt
  · intro g hg; rcases List.mem_map.mp hg with ⟨b, _, rfl⟩; exact hlt_def (hidx_lt b)
  · refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun t _ =>
      stepDisjointWire_fullDummyTrialCircuit _ _ _ ms (hlt_def hone_lt)
        (fun u => hlt_def (htr_lt t u))
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hlt_def hone_lt
  · unfold mwRoutingFullCircuit
    refine Results.PerfectCompletenessQPCP.stepDisjointWire_append
      (Results.PerfectCompletenessQPCP.stepDisjointWire_append hCompCur ?_)
      (stepDisjointWire_reverse_strong _ ms hCompCur)
    refine Results.PerfectCompletenessQPCP.stepDisjointWire_append
      (Results.PerfectCompletenessQPCP.stepDisjointWire_append
        (Results.PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_) ?_) ?_
    · refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun t _ =>
        Results.PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ ms
          (fun k => hlt_def (htr_lt t _)) (fun k => hlt_def (hcp_lt k))
          (fun s => hlt_def (heqql_lt s)) (hlt_def (hph_lt t))
    · unfold mwFirstHitCircuit
      refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun t _ => ?_
      dsimp only
      refine Results.PerfectCompletenessQPCP.stepDisjointWire_append
        (Results.PerfectCompletenessQPCP.stepDisjointWire_append ?hpm ?_)
        (stepDisjointWire_reverse_strong _ ms ?hpm)
      case hpm =>
        exact Results.PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ ms
          (fun _ => hlt_def (hph_lt _)) (fun _ => hlt_def (hpt_lt _))
      · intro g hg; simp only [List.mem_singleton] at hg; subst hg
        exact ⟨hlt_def (hpt_lt _), hlt_def (hph_lt t), hlt_def (hfh_lt t)⟩
    · refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun t _ =>
        Results.PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_
      · intro g hg; simp only [List.mem_singleton] at hg; subst hg
        exact ⟨hlt_def (hfh_lt t), hlt_def (htr_lt t _), hlt_def hga_lt⟩
      · refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun s _ =>
          stepDisjointWire_cswapCircuit_strong _ _ _ _ _ _ ms
            (hlt_def (hfh_lt t)) (hlt_def (htr_lt t _)) (hlt_def (hab_lt _))
    · refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun s _ =>
        Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun a _ => ?_
      dsimp only
      refine Results.PerfectCompletenessQPCP.stepDisjointWire_append
        (Results.PerfectCompletenessQPCP.stepDisjointWire_append ?heq ?_)
        (stepDisjointWire_reverse_strong _ ms ?heq)
      case heq =>
        exact Results.PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ ms
          (fun _ => hlt_def (hcp_lt _)) (fun bit => hlt_def (hnaq_lt a bit))
          (fun u => hlt_def (heql_lt u)) (hlt_def hrm_lt)
      · exact stepDisjointWire_cswapCircuit_strong _ _ _ _ _ _ ms
          (hlt_def hrm_lt) (hpf_ne a) (hlt_def (hab_lt _))
  · refine Results.PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun s _ g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨hlt_def (hab_lt _), hlt_def (hab_lt _)⟩
    · exact hlt_def (hab_lt _)

lemma embStep_eq_mergeWires_embMeas {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    embStep d meas p =
      Results.PerfectCompletenessQPCP.mergeWires (embMeas M q w L r₀ T N_half) meas
        (fun z => embStep d (fun _ => false) p z.1) := by
  funext z
  by_cases hze : ∃ step : Fin (2 * N_half), embMeas M q w L r₀ T N_half step = z
  · rcases hze with ⟨step, rfl⟩
    rw [Results.PerfectCompletenessQPCP.mergeWires_wires]
    change embStep d meas p (mwMeasWire M q w L r₀ T N_half step) = meas step
    rw [embStep_apply, mkStrongVerState_mwMeas]
  · push Not at hze
    let cz : Results.PerfectCompletenessQPCP.ComplWires (embMeas M q w L r₀ T N_half) := ⟨z, hze⟩
    have hr := Results.PerfectCompletenessQPCP.mergeWires_compl (embMeas M q w L r₀ T N_half) meas
      (fun w_c => embStep d (fun _ => false) p w_c.1) cz
    change embStep d meas p z = Results.PerfectCompletenessQPCP.mergeWires _ _ _ cz.1
    rw [hr]
    dsimp [cz]
    unfold mkStrongVerState; dsimp only
    by_cases h0 : z.val < baseSelWires M q w L r₀
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : z.val < offCleanScr M q w L r₀ T
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : z.val < offMwDeferred M q w L r₀ T
        · simp only [h2, ↓reduceDIte]
        · simp only [h2, ↓reduceDIte]
          have hn3 : ¬ (z.val < offMwStay M q w L r₀ T N_half) := by
            intro h3
            let step : Fin (2 * N_half) := ⟨z.val - offMwDeferred M q w L r₀ T, by
              unfold offMwStay offMwMeas at h3; omega⟩
            apply hze step
            apply Fin.ext
            change offMwDeferred M q w L r₀ T + (z.val - offMwDeferred M q w L r₀ T) = z.val
            omega
          simp only [hn3, ↓reduceDIte]

lemma evalTemplateCircuit_mwStepTemplate_meas_indep {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas₁ meas₂ : Fin (2 * N_half) → Bool)
    (p₁ p₂ : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwStepTemplate M q w L r₀ T N_half) (embStep d meas₁ p₁) (embStep d meas₁ p₂) =
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwStepTemplate M q w L r₀ T N_half) (embStep d meas₂ p₁) (embStep d meas₂ p₂) := by
  rw [embStep_eq_mergeWires_embMeas d meas₁ p₁, embStep_eq_mergeWires_embMeas d meas₁ p₂,
    embStep_eq_mergeWires_embMeas d meas₂ p₁, embStep_eq_mergeWires_embMeas d meas₂ p₂]
  exact evalTemplateCircuit_mergeWires_disjoint V (embMeas M q w L r₀ T N_half)
    (mwStepTemplate M q w L r₀ T N_half)
    (fun g hg step => stepDisjointWire_mwStepTemplate_mwMeas M q w L r₀ T N_half step g hg)
    meas₁ meas₂ _ _

/-- Preparation subcircuit `[.pauliX one] ++ idxHad ++ trials ++ [.pauliX one]` of `mwStepTemplate`. -/
def mwPrepCircuit (M q w L r₀ T N_half : ℕ) :
    Results.PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  let idxHad : Results.PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    (List.finRange r₀).map fun b => .hadamard (mwIdxWire M q w L r₀ T N_half b)
  let trials : Results.PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    (List.finRange T).flatMap fun t =>
      fullDummyTrialCircuit
        (strongVerOneWire M q w L r₀ T N_half)
        (mwTrialEmb M q w L r₀ T N_half t)
        (fun u => fin_ne_of_val_ne (by
          have hone : (strongVerOneWire M q w L r₀ T N_half).val < baseSelWires M q w L r₀ :=
            (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
          simp only [mwTrialEmb_apply, mwTrialWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offMwTrials offMwIdx offMwWork; omega))
  [.pauliX (strongVerOneWire M q w L r₀ T N_half)] ++
    idxHad ++ trials ++
    [.pauliX (strongVerOneWire M q w L r₀ T N_half)]

lemma mwStepTemplate_eq_prep_route_bell (M q w L r₀ T N_half : ℕ) :
    mwStepTemplate M q w L r₀ T N_half =
      mwPrepCircuit M q w L r₀ T N_half ++
        mwRoutingFullCircuit M q w L r₀ T N_half ++
        mwBellRotCircuit M q w L r₀ T N_half := rfl

/-- If `y` lies outside `Set.range (embStep d meas)`, some wire `z` outside both `mwWorkWire` and
`strongVerProofWire` disagrees between `y` and `embStep d meas p`. -/
lemma exists_wire_ne_of_not_range_embStep {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    {y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)}
    (hy : ∀ b, y ≠ embStep d meas b) :
    ∃ z : Fin (strongVerTotalWires M q w L r₀ T N_half),
      (∀ i, z ≠ mwWorkWire M q w L r₀ T N_half i) ∧
      (∀ a, z ≠ strongVerProofWire M q w L r₀ T N_half a) ∧
      y z ≠ embStep d meas p z := by
  let b_y : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) :=
    (fun i => y (mwWorkWire M q w L r₀ T N_half i),
     fun a => y (strongVerProofWire M q w L r₀ T N_half a))
  have hne : y ≠ embStep d meas b_y := hy b_y
  have hex : ∃ z, y z ≠ embStep d meas b_y z := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨z, hz⟩
  have hnw : ∀ i, z ≠ mwWorkWire M q w L r₀ T N_half i := by
    intro i hzi; subst hzi
    apply hz
    rw [embStep_apply, mkStrongVerState_mwWork]
  have hnp : ∀ a, z ≠ strongVerProofWire M q w L r₀ T N_half a := by
    intro a hza; subst hza
    apply hz
    rw [embStep_apply, mkStrongVerState_proof]
  refine ⟨z, hnw, hnp, ?_⟩
  have hsame : embStep d meas b_y z = embStep d meas p z := by
    simp only [embStep_apply]
    unfold mkStrongVerState; dsimp only
    by_cases h0 : z.val < baseSelWires M q w L r₀
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : z.val < offCleanScr M q w L r₀ T
      · exfalso
        let i : Fin (mwWorkWidth q w L r₀ T) := ⟨z.val - offMwWork M q w L r₀, by
          unfold offCleanScr at h1; unfold offMwWork at h1 ⊢; omega⟩
        refine hnw i (Fin.ext ?_)
        change z.val = offMwWork M q w L r₀ + (z.val - offMwWork M q w L r₀)
        unfold offMwWork; omega
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : z.val < offMwDeferred M q w L r₀ T
        · simp only [h2, ↓reduceDIte]
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : z.val < offMwStay M q w L r₀ T N_half
          · simp only [h3, ↓reduceDIte]
          · simp only [h3, ↓reduceDIte]
            by_cases h4 : z.val < offMwDP M q w L r₀ T N_half
            · simp only [h4, ↓reduceDIte]
            · simp only [h4, ↓reduceDIte]
              by_cases h5 : z.val < strongSelTotalWires M q w L r₀ T N_half
              · simp only [h5, ↓reduceDIte]
              · exfalso
                let a : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) :=
                  ⟨z.val - strongSelTotalWires M q w L r₀ T N_half, by
                    have := z.isLt; unfold strongVerTotalWires at this; omega⟩
                refine hnp a (Fin.ext ?_)
                dsimp [strongVerProofWire, a]; omega
  rwa [← hsame]

private lemma stepPreservesWire_fullDummyTrialCircuit {q L w N : ℕ}
    (oneW : Fin N) (blk : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW) {z : Fin N} (hzb : ∀ u, blk u ≠ z) :
    ∀ g ∈ (fullDummyTrialCircuit oneW blk hone : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N),
      stepPreservesWire g z := by
  intro g hg
  unfold fullDummyTrialCircuit Results.PerfectCompletenessQPCP.dummyTrialCircuit at hg
  rcases List.mem_append.mp hg with hg1 | hg2
  · rcases List.mem_append.mp hg1 with hbell | hstages
    · rcases List.mem_flatMap.mp hbell with ⟨s, _, hs⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hzb _
      · exact hzb _
    · rcases List.mem_flatMap.mp hstages with ⟨s, _, hs⟩
      rcases List.mem_append.mp hs with hst | hcp
      · simp only [List.mem_singleton] at hst; subst hst
        exact fun _ => hzb _
      · rcases List.mem_map.mp hcp with ⟨_, _, rfl⟩
        exact hzb _
  · simp only [List.mem_singleton] at hg2; subst hg2
    exact fun _ => hzb _

lemma evalTemplateCircuit_mwPrepCircuit_out_of_range {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    {y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)}
    (hy : ∀ b, y ≠ embStep d meas b) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwPrepCircuit M q w L r₀ T N_half) y (embStep d meas p) = 0 := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let oneW := strongVerOneWire M q w L r₀ T N_half
  obtain ⟨z, hnw, _, hzy⟩ := exists_wire_ne_of_not_range_embStep d meas p hy
  have hnw_idx : ∀ b : Fin r₀, mwIdxWire M q w L r₀ T N_half b ≠ z :=
    fun b h => hnw _ (h.symm.trans (mwIdxWire_eq_mwWorkWire b))
  have hnw_tr : ∀ (t : Fin T) u, mwTrialEmb M q w L r₀ T N_half t u ≠ z :=
    fun t u h => hnw _ (h.symm.trans (mwTrialWire_eq_mwWorkWire t u))
  by_cases hzo : z = oneW
  · subst hzo
    have hp_one : embStep d meas p oneW = false := by
      rw [embStep_apply, mkStrongVerState_one]
    have hy_one : y oneW = true := by
      rw [hp_one] at hzy
      cases h : y oneW
      · exact False.elim (hzy h)
      · rfl
    have hone_disj : ∀ (t : Fin T) u, mwTrialEmb M q w L r₀ T N_half t u ≠ oneW := fun t u =>
      fin_ne_of_val_ne (by
        have hone : oneW.val < baseSelWires M q w L r₀ :=
          (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
        simp only [mwTrialEmb_apply, mwTrialWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offMwTrials offMwIdx offMwWork; omega)
    unfold mwPrepCircuit
    dsimp only
    set midC := ((List.finRange r₀).map fun b =>
        (Results.PerfectCompletenessQPCP.TemplateStep.hadamard (mwIdxWire M q w L r₀ T N_half b) :
          Results.PerfectCompletenessQPCP.TemplateStep q L w N)) ++
      ((List.finRange T).flatMap fun t =>
        fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t) (hone_disj t))
    have hassoc : ([.pauliX oneW] : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N) ++
        ((List.finRange r₀).map fun b => .hadamard (mwIdxWire M q w L r₀ T N_half b)) ++
        ((List.finRange T).flatMap fun t =>
          fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t) (hone_disj t)) ++
        [.pauliX oneW] =
        [.pauliX oneW] ++ midC ++ [.pauliX oneW] := by
      simp [midC, List.append_assoc]
    rw [hassoc, Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
      Results.PerfectCompletenessQPCP.evalTemplateCircuit_append]
    have hclX : Results.PerfectCompletenessQPCP.IsClassicalCircuit
        ([.pauliX oneW] : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N) := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
    rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_left V hclX,
      Results.PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_right V _ hclX]
    refine evalTemplateCircuit_eq_zero_of_ne_preserved V midC (z := oneW) (fun g hg => ?_) ?_
    · rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩
        exact fin_ne_of_val_ne (by
          have ho : oneW.val < baseSelWires M q w L r₀ :=
            (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
          change offMwIdx M q w L r₀ + b.val ≠ oneW.val
          unfold offMwIdx offMwWork; omega)
      · rcases List.mem_flatMap.mp h2 with ⟨t, _, ht⟩
        exact stepPreservesWire_fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t) (hone_disj t)
          (fun u => fin_ne_of_val_ne (by
            have ho : oneW.val < baseSelWires M q w L r₀ :=
              (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
            change offMwTrials M q w L r₀ +
              (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) ≠ oneW.val
            unfold offMwTrials offMwIdx offMwWork; omega)) g ht
    · simp [Results.PerfectCompletenessQPCP.runClassicalCircuit,
        Results.PerfectCompletenessQPCP.runClassicalStep, Results.PerfectCompletenessQPCP.updateWire,
        oneW, hy_one, embStep_apply, mkStrongVerState_one]
  · refine evalTemplateCircuit_eq_zero_of_ne_preserved V (mwPrepCircuit M q w L r₀ T N_half)
      (z := z) (fun g hg => ?_) hzy
    unfold mwPrepCircuit at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · rcases List.mem_append.mp hg1 with hg11 | htr
      · rcases List.mem_append.mp hg11 with hx1 | hhad
        · simp only [List.mem_singleton] at hx1; subst hx1; exact Ne.symm hzo
        · rcases List.mem_map.mp hhad with ⟨b, _, rfl⟩; exact hnw_idx b
      · rcases List.mem_flatMap.mp htr with ⟨t, _, ht⟩
        exact stepPreservesWire_fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t) _
          (hnw_tr t) g ht
    · simp only [List.mem_singleton] at hg2; subst hg2; exact Ne.symm hzo

lemma evalTemplateCircuit_mwBellRotCircuit_out_of_range {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    {y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)}
    (hy : ∀ b, y ≠ embStep d meas b) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwBellRotCircuit M q w L r₀ T N_half) y (embStep d meas p) = 0 := by
  obtain ⟨z, hnw, _, hzy⟩ := exists_wire_ne_of_not_range_embStep d meas p hy
  refine evalTemplateCircuit_eq_zero_of_ne_preserved V (mwBellRotCircuit M q w L r₀ T N_half)
    (z := z) (fun g hg => ?_) hzy
  unfold mwBellRotCircuit at hg
  rcases List.mem_flatMap.mp hg with ⟨s, _, hs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact fun h => hnw _ (h.symm.trans (mwActPfWire_eq_mwWorkWire s))
  · exact fun h => hnw _ (h.symm.trans (mwActRefWire_eq_mwWorkWire s))

lemma evalTemplateCircuit_mwStepTemplate_out_of_range {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    {y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)}
    (hy : ∀ b, y ≠ embStep d meas b) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwStepTemplate M q w L r₀ T N_half) y (embStep d meas p) = 0 := by
  rw [mwStepTemplate_eq_prep_route_bell, Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
    Results.PerfectCompletenessQPCP.evalTemplateCircuit_append, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x₂ _ => ?_
  by_cases hx₂ : ∃ b₂, x₂ = embStep d meas b₂
  · rcases hx₂ with ⟨b₂, rfl⟩
    rw [evalTemplateCircuit_mwBellRotCircuit_out_of_range V d meas b₂ hy, zero_mul]
  · push Not at hx₂
    suffices hmid0 :
        (Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwRoutingFullCircuit M q w L r₀ T N_half) *
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwPrepCircuit M q w L r₀ T N_half))
          x₂ (embStep d meas p) = 0 by
      rw [hmid0, mul_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x₁ _ => ?_
    by_cases hx₁ : ∃ b₁, x₁ = embStep d meas b₁
    · rcases hx₁ with ⟨⟨wk₁, up₁⟩, rfl⟩
      rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_of_isClassical V
        (isClassicalCircuit_mwRoutingFullCircuit M q w L r₀ T N_half)]
      simp only [Matrix.of_apply]
      have hwk₁ : wk₁ = encodeMwWork (decodeMwWork wk₁) :=
        ((mwWorkEquiv q w L r₀ T).right_inv wk₁).symm
      have hroute :
          Results.PerfectCompletenessQPCP.runClassicalCircuit (mwRoutingFullCircuit M q w L r₀ T N_half)
            (embStep d meas (wk₁, up₁)) =
          embStep d meas
            (encodeMwWork (routedStatePure V.hML d hd (decodeMwWork wk₁) up₁).1,
             (routedStatePure V.hML d hd (decodeMwWork wk₁) up₁).2) := by
        conv_lhs => rw [hwk₁]
        exact runClassicalCircuit_mwRoutingFullCircuit_embStep V.hML d hd meas
          (decodeMwWork wk₁) up₁
      rw [hroute, ite_eq_right_iff.mpr (fun h => False.elim (hx₂ _ h)), zero_mul]
    · push Not at hx₁
      rw [evalTemplateCircuit_mwPrepCircuit_out_of_range V d meas p hx₁, mul_zero]

/-- Restricted unitary matrix of `mwStepTemplate` on the active subspace
`QubitBasis (mwWorkWidth q w L r₀ T) × QubitBasis (compiledQueryCount M q (2 ^ r₀))`. -/
def mwStepSubUnitary {M q w L : ℕ} (r₀ T N_half : ℕ)
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    Matrix
      (QubitBasis (mwWorkWidth q w L r₀ T) ×
        QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
      (QubitBasis (mwWorkWidth q w L r₀ T) ×
        QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) ℂ :=
  Matrix.of fun p₁ p₂ =>
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwStepTemplate M q w L r₀ T N_half)
      (embStep d (fun _ => false) p₁) (embStep d (fun _ => false) p₂)

theorem mwStepSubUnitary_props {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r)) :
    let U_sub := mwStepSubUnitary r₀ T N_half V d
    U_sub ∈ Matrix.unitaryGroup _ ℂ ∧
    (U_subᴴ * U_sub = 1 ∧ U_sub * U_subᴴ = 1) ∧
    ∀ (meas : Fin (2 * N_half) → Bool),
      (∀ p₁ p₂,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwStepTemplate M q w L r₀ T N_half)
          (embStep d meas p₁) (embStep d meas p₂) = U_sub p₁ p₂) ∧
      (∀ p₁ p₂,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V
          (Results.PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half))
          (embStep d meas p₁) (embStep d meas p₂) = U_subᴴ p₁ p₂) ∧
      (∀ p y, (∀ b, y ≠ embStep d meas b) →
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V
          (Results.PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half))
          y (embStep d meas p) = 0) := by
  intro U_sub
  have hU_full := Results.PerfectCompletenessQPCP.evalTemplateCircuit_mem_unitaryGroup V
    (mwStepTemplate M q w L r₀ T N_half)
  have h0 := unitary_restrict_range (embStep d (fun _ => false)) hU_full
    (fun a y hy => evalTemplateCircuit_mwStepTemplate_out_of_range V d hd (fun _ => false) a hy)
  refine ⟨h0.1, h0.2.1, fun meas => ?_⟩
  have hm := unitary_restrict_range (embStep d meas) hU_full
    (fun a y hy => evalTemplateCircuit_mwStepTemplate_out_of_range V d hd meas a hy)
  refine ⟨fun p₁ p₂ => evalTemplateCircuit_mwStepTemplate_meas_indep V d meas (fun _ => false) p₁ p₂,
          fun p₁ p₂ => ?_,
          fun p y hy => ?_⟩
  · rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_invert, Matrix.conjTranspose_apply,
      evalTemplateCircuit_mwStepTemplate_meas_indep V d meas (fun _ => false) p₂ p₁]
    rfl
  · rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_invert]
    exact hm.2.2 p y hy

/-- `MWWorkStruct` state right after `mwPrepCircuit` (before routing). -/
def prepMwWork {q w L r₀ T : ℕ}
    (b_idx : QubitBasis r₀)
    (tr : Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    MWWorkStruct q w L r₀ T where
  idx := b_idx
  trials := tr
  pathHit := fun _ => false
  firstHit := fun _ => false
  goodAcc := false
  actRef := zeroQubits q
  actPf := zeroQubits q

/-- Exact matrix entry of `mwPrepCircuit` starting from `(zeroQubits, u_pf)`. -/
theorem evalTemplateCircuit_mwPrepCircuit_init {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf' u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwPrepCircuit M q w L r₀ T N_half)
        (embStep d (fun _ => false) (encodeMwWork st, u_pf'))
        (embStep d (fun _ => false) (zeroQubits (mwWorkWidth q w L r₀ T), u_pf)) =
      if st = prepMwWork st.idx st.trials ∧ u_pf' = u_pf then
        (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (st.trials t)
      else 0 := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let oneW := strongVerOneWire M q w L r₀ T N_half
  let yTrue (wk : QubitBasis (mwWorkWidth q w L r₀ T))
      (up : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) : QubitBasis N :=
    mkStrongVerState d true false (fun _ => false) (fun _ => false) (fun _ => false) wk up
  have hflipX : ∀ wk up,
      Results.PerfectCompletenessQPCP.runClassicalCircuit
        ([.pauliX oneW] : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N)
        (embStep d (fun _ => false) (wk, up)) = yTrue wk up := by
    intro wk up
    funext z
    simp only [Results.PerfectCompletenessQPCP.runClassicalCircuit, List.foldl,
      Results.PerfectCompletenessQPCP.runClassicalStep, Results.PerfectCompletenessQPCP.updateWire]
    by_cases hzo : z = oneW
    · subst hzo
      simp only [↓reduceIte, embStep_apply]
      dsimp only [yTrue]
      rw [mkStrongVerState_one, mkStrongVerState_one]
      rfl
    · simp only [hzo, ↓reduceIte, embStep_apply, yTrue]
      unfold mkStrongVerState; dsimp only
      have hne_val : z.val ≠ (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val :=
        fun hv => hzo (Fin.ext hv)
      by_cases h0 : z.val < baseSelWires M q w L r₀
      · simp only [h0, ↓reduceDIte, hne_val, ↓reduceIte]
      · simp only [h0, ↓reduceDIte]
  have hclX : Results.PerfectCompletenessQPCP.IsClassicalCircuit
      ([.pauliX oneW] : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N) := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
  let idxEmb : Fin r₀ ↪ Fin N :=
    ⟨mwIdxWire M q w L r₀ T N_half, fun _ _ h => Fin.ext (Results.PerfectCompletenessQPCP.mkBlockWire_inj h)⟩
  have hone_disj : ∀ (t : Fin T) u, mwTrialEmb M q w L r₀ T N_half t u ≠ oneW := fun t u =>
    fin_ne_of_val_ne (by
      have hone : oneW.val < baseSelWires M q w L r₀ :=
        (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
      change offMwTrials M q w L r₀ +
        (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) ≠ oneW.val
      unfold offMwTrials offMwIdx offMwWork; omega)
  let idxHad : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    (List.finRange r₀).map fun b => .hadamard (idxEmb b)
  let trials : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    (List.finRange T).flatMap fun t =>
      fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t) (hone_disj t)
  have hprep_eq : mwPrepCircuit M q w L r₀ T N_half =
      [.pauliX oneW] ++ (idxHad ++ trials) ++ [.pauliX oneW] := by
    unfold mwPrepCircuit
    dsimp only [idxHad, trials, idxEmb, oneW]
    simp only [List.append_assoc]
    rfl
  rw [hprep_eq, Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
    Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
    Results.PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_left V hclX,
    Results.PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_right V _ hclX]
  simp only [List.reverse_singleton]
  rw [hflipX (encodeMwWork st) u_pf', hflipX (zeroQubits _) u_pf,
    Results.PerfectCompletenessQPCP.evalTemplateCircuit_append, Matrix.mul_apply]
  have hy0_idx : ∀ b : Fin r₀, yTrue (zeroQubits _) u_pf (idxEmb b) = false := by
    intro b
    change mkStrongVerState _ _ _ _ _ _ _ _ (mwIdxWire M q w L r₀ T N_half b) = false
    rw [mwIdxWire_eq_mwWorkWire, mkStrongVerState_mwWork]; rfl
  refine Eq.trans (Finset.sum_congr rfl fun mid _ => by
    rw [evalTemplateCircuit_hadamardBlock V idxEmb (yTrue (zeroQubits _) u_pf) hy0_idx mid]) ?_
  have hdisj_tr : ∀ (t₁ t₂ : Fin T) u₁ u₂,
      mwTrialEmb M q w L r₀ T N_half t₁ u₁ = mwTrialEmb M q w L r₀ T N_half t₂ u₂ → t₁ = t₂ :=
    fun t₁ t₂ u₁ u₂ h => by
      have h' : mwTrialWire M q w L r₀ T N_half t₁ u₁ =
          mwTrialWire M q w L r₀ T N_half t₂ u₂ := h
      exact Fin.ext (Results.PerfectCompletenessQPCP.pairIdx_inj u₁.isLt u₂.isLt
        (Results.PerfectCompletenessQPCP.mkBlockWire_inj h')).1
  -- Unique surviving intermediate state `mid_star = yTrue (encodeMwWork (prepMwWork st.idx 0)) u_pf`
  let mid_star : QubitBasis N :=
    yTrue (encodeMwWork (prepMwWork st.idx (fun _ => zeroQubits _))) u_pf
  have hmid_cond : ∀ z : Fin N, (∀ b : Fin r₀, idxEmb b ≠ z) →
      mid_star z = yTrue (zeroQubits _) u_pf z := by
    intro z hnz
    dsimp [mid_star, yTrue]
    unfold mkStrongVerState; dsimp only
    by_cases h0 : z.val < baseSelWires M q w L r₀
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : z.val < offCleanScr M q w L r₀ T
      · simp only [h1, ↓reduceDIte]
        have hge_r0 : ¬ (z.val - offMwWork M q w L r₀ < r₀) := by
          intro hlt
          let b : Fin r₀ := ⟨z.val - offMwWork M q w L r₀, hlt⟩
          refine hnz b (Fin.ext ?_)
          change offMwIdx M q w L r₀ + (z.val - offMwWork M q w L r₀) = z.val
          unfold offMwIdx offMwWork; omega
        dsimp [encodeMwWork, prepMwWork, zeroQubits]
        split_ifs with hr
        · exact False.elim (hge_r0 hr)
        all_goals rfl
      · simp only [h1, ↓reduceDIte]
  have hother_zero : ∀ mid : QubitBasis N, mid ≠ mid_star →
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V trials (yTrue (encodeMwWork st) u_pf') mid *
        (if ∀ z : Fin N, (∀ b : Fin r₀, idxEmb b ≠ z) → mid z = yTrue (zeroQubits _) u_pf z then
          (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) else 0) = 0 := by
    intro mid hne
    by_cases hc : ∀ z : Fin N, (∀ b : Fin r₀, idxEmb b ≠ z) →
        mid z = yTrue (zeroQubits _) u_pf z
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc))]
      -- `mid` differs from `mid_star` on some `idxEmb b`!
      have hex_b : ∃ b : Fin r₀, mid (idxEmb b) ≠ st.idx b := by
        by_contra hall; push Not at hall
        apply hne; funext z
        by_cases hzb : ∃ b : Fin r₀, idxEmb b = z
        · rcases hzb with ⟨b, rfl⟩
          rw [hall b]
          change st.idx b = mkStrongVerState _ _ _ _ _ _ _ _ (mwIdxWire M q w L r₀ T N_half b)
          rw [mwIdxWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_idx]; rfl
        · push Not at hzb
          exact (hc z hzb).trans (hmid_cond z hzb).symm
      rcases hex_b with ⟨b, hne_b⟩
      have hpres_b : ∀ g ∈ trials, stepPreservesWire g (idxEmb b) := by
        intro g hg
        rcases List.mem_flatMap.mp hg with ⟨t, _, ht⟩
        exact stepPreservesWire_fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t)
          (hone_disj t) (fun u => fin_ne_of_val_ne (by
            change offMwTrials M q w L r₀ +
              (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) ≠
              offMwIdx M q w L r₀ + b.val
            unfold offMwTrials; omega)) g ht
      have hl_b : yTrue (encodeMwWork st) u_pf' (idxEmb b) = st.idx b := by
        change mkStrongVerState _ _ _ _ _ _ _ _ (mwIdxWire M q w L r₀ T N_half b) = st.idx b
        rw [mwIdxWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_idx]
      rw [evalTemplateCircuit_eq_zero_of_ne_preserved V trials hpres_b
        (fun heq => hne_b (heq.symm.trans hl_b)), zero_mul]
    · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hc hn)), mul_zero]
  rw [Finset.sum_eq_single mid_star (fun mid _ hne => hother_zero mid hne) (by simp),
    ite_eq_left_iff.mpr (fun hn => False.elim (hn hmid_cond))]
  have hmid_one : mid_star oneW = true := mkStrongVerState_one _ _ _ _ _ _ _ _
  have hmid_blk : ∀ (t : Fin T) u, mid_star (mwTrialEmb M q w L r₀ T N_half t u) = false := by
    intro t u
    change mkStrongVerState _ _ _ _ _ _ _ _ (mwTrialWire M q w L r₀ T N_half t u) = false
    rw [mwTrialWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_trials]; rfl
  rw [evalTemplateCircuit_multiFullDummyTrials V oneW (mwTrialEmb M q w L r₀ T N_half) hone_disj
    hdisj_tr mid_star hmid_one hmid_blk (yTrue (encodeMwWork st) u_pf')]
  have htr_read : ∀ t : Fin T,
      (fun u => yTrue (encodeMwWork st) u_pf' (mwTrialEmb M q w L r₀ T N_half t u)) = st.trials t := by
    intro t; funext u
    change mkStrongVerState _ _ _ _ _ _ _ _ (mwTrialWire M q w L r₀ T N_half t u) = st.trials t u
    rw [mwTrialWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_trials]
  have hprod_read :
      (∏ t : Fin T, fullDummyAmp V
        (fun u => yTrue (encodeMwWork st) u_pf' (mwTrialEmb M q w L r₀ T N_half t u))) =
      ∏ t : Fin T, fullDummyAmp V (st.trials t) :=
    Finset.prod_congr rfl fun t _ => by rw [htr_read t]
  rw [hprod_read]
  have hcond_iff :
      (yTrue (encodeMwWork st) u_pf' oneW = true ∧
        ∀ z : Fin N, z ≠ oneW → (∀ (t : Fin T) u, z ≠ mwTrialEmb M q w L r₀ T N_half t u) →
          yTrue (encodeMwWork st) u_pf' z = mid_star z) ↔
      (st = prepMwWork st.idx st.trials ∧ u_pf' = u_pf) := by
    constructor
    · rintro ⟨_, hall⟩
      have hup : u_pf' = u_pf := by
        funext a
        have ha_ne1 : strongVerProofWire M q w L r₀ T N_half a ≠ oneW := fin_ne_of_val_ne (by
          have ho : oneW.val < baseSelWires M q w L r₀ :=
            (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
          have hb := baseSelWires_le_strongSel M q w L r₀ T N_half
          dsimp [strongVerProofWire]; omega)
        have ha_netr : ∀ (t : Fin T) u,
            strongVerProofWire M q w L r₀ T N_half a ≠ mwTrialEmb M q w L r₀ T N_half t u :=
          fun t u => fin_ne_of_val_ne (by
            have h0 := offMwActBell_end M q w L r₀ T
            have h1 := offScrZero_end M q w L r₀ T
            have h2 := offMwDP_end M q w L r₀ T N_half
            have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit at h0
            unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
              offScrCurPath offScrPrefR0 at h1
            unfold offMwDP offMwStay offMwMeas at h2
            change strongSelTotalWires M q w L r₀ T N_half + a.val ≠
              offMwTrials M q w L r₀ + (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val)
            omega)
        have h1 := hall _ ha_ne1 ha_netr
        simpa [yTrue, mid_star, mkStrongVerState_proof] using h1
      have hst : st = prepMwWork st.idx st.trials := by
        apply (mwWorkEquiv q w L r₀ T).injective
        funext i
        change encodeMwWork st i = encodeMwWork (prepMwWork st.idx st.trials) i
        by_cases h1 : i.val < r₀
        · unfold encodeMwWork prepMwWork; simp only [h1, ↓reduceDIte]
        · by_cases h2 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
          · unfold encodeMwWork prepMwWork; simp only [h1, h2, ↓reduceDIte]
          · have hi_ne1 : mwWorkWire M q w L r₀ T N_half i ≠ oneW := fin_ne_of_val_ne (by
              have ho : oneW.val < baseSelWires M q w L r₀ :=
                (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
              change offMwWork M q w L r₀ + i.val ≠ oneW.val
              unfold offMwWork; omega)
            have hi_netr : ∀ (t : Fin T) u,
                mwWorkWire M q w L r₀ T N_half i ≠ mwTrialEmb M q w L r₀ T N_half t u :=
              fun t u => fin_ne_of_val_ne (by
                have htu := Results.PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
                change offMwWork M q w L r₀ + i.val ≠
                  offMwTrials M q w L r₀ +
                    (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val)
                unfold offMwTrials offMwIdx; omega)
            have hmw := hall _ hi_ne1 hi_netr
            simp only [yTrue, mid_star, mkStrongVerState_mwWork] at hmw
            rw [hmw]
            unfold encodeMwWork prepMwWork
            simp only [h1, h2, ↓reduceDIte]
      exact ⟨hst, hup⟩
    · rintro ⟨hst, rfl⟩
      refine ⟨mkStrongVerState_one _ _ _ _ _ _ _ _, fun z hz1 hztr => ?_⟩
      dsimp [yTrue, mid_star]
      unfold mkStrongVerState; dsimp only
      by_cases h0 : z.val < baseSelWires M q w L r₀
      · simp only [h0, ↓reduceDIte]
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : z.val < offCleanScr M q w L r₀ T
        · simp only [h1, ↓reduceDIte]
          let idx : Fin (mwWorkWidth q w L r₀ T) := ⟨z.val - offMwWork M q w L r₀, by
            unfold offCleanScr at h1; unfold offMwWork at h1 ⊢; omega⟩
          change encodeMwWork st idx = encodeMwWork (prepMwWork st.idx (fun _ => zeroQubits _)) idx
          conv_lhs => rw [hst]
          unfold encodeMwWork prepMwWork
          by_cases ha1 : idx.val < r₀
          · simp only [ha1, ↓reduceDIte]
          · by_cases ha2 : idx.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
            · exfalso
              have hWd : 0 < Results.PerfectCompletenessQPCP.dummyTrialWidth q w L := by
                unfold Results.PerfectCompletenessQPCP.dummyTrialWidth; omega
              let k := idx.val - r₀
              let t : Fin T := ⟨k / Results.PerfectCompletenessQPCP.dummyTrialWidth q w L,
                (Nat.div_lt_iff_lt_mul hWd).mpr (by omega)⟩
              let u : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
                ⟨k % Results.PerfectCompletenessQPCP.dummyTrialWidth q w L, Nat.mod_lt k hWd⟩
              refine hztr t u (Fin.ext ?_)
              change z.val = offMwTrials M q w L r₀ +
                (t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val)
              have hdm := Nat.div_add_mod k (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)
              rw [Nat.mul_comm] at hdm
              have hk_val : k = z.val - offMwWork M q w L r₀ - r₀ := rfl
              have htv : t.val * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val = k := hdm
              have h0_wk : offMwWork M q w L r₀ ≤ z.val := by unfold offMwWork; omega
              have ha1_wk : r₀ ≤ z.val - offMwWork M q w L r₀ := Nat.not_lt.mp ha1
              rw [htv, hk_val]
              unfold offMwTrials offMwIdx; omega
            · simp only [ha1, ha2, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
  by_cases hR : st = prepMwWork st.idx st.trials ∧ u_pf' = u_pf
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn (hcond_iff.mpr hR))),
        ite_eq_left_iff.mpr (fun hn => False.elim (hn hR)), mul_comm]
  · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hR (hcond_iff.mp hn))),
        ite_eq_right_iff.mpr (fun hn => False.elim (hR hn)), zero_mul]

/-! ### Local Active-Subspace Postselection (`V₀_subᴴ P₁_sub V₀_sub`) -/

/-- Orthogonal projector onto `isGoodWk wk = true` on the active subspace
`QubitBasis (mwWorkWidth q w L r₀ T) × QubitBasis (compiledQueryCount M q (2 ^ r₀))`. -/
def mwGoodSubProj (M q w L r₀ T : ℕ) :
    Matrix
      (QubitBasis (mwWorkWidth q w L r₀ T) ×
        QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
      (QubitBasis (mwWorkWidth q w L r₀ T) ×
        QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) ℂ :=
  Matrix.diagonal fun p => if isGoodWk p.1 then 1 else 0

lemma mwGoodSubProj_isHermitian (M q w L r₀ T : ℕ) :
    (mwGoodSubProj M q w L r₀ T).IsHermitian := by
  ext p₁ p₂
  simp only [mwGoodSubProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : p₁ = p₂
  · subst h
    by_cases hg : isGoodWk p₁.1 <;> simp [hg]
  · have h' : p₂ ≠ p₁ := Ne.symm h
    simp [h, h']

lemma mwGoodSubProj_idem (M q w L r₀ T : ℕ) :
    mwGoodSubProj M q w L r₀ T * mwGoodSubProj M q w L r₀ T = mwGoodSubProj M q w L r₀ T := by
  unfold mwGoodSubProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext p
  by_cases hg : isGoodWk p.1 <;> simp [hg]

/-- Pulled-back single-step Marriott–Watrous projector `P₁_sub = U_stepᴴ P_good U_step` on the
`q'`-qubit active subspace. -/
def mwP1Sub {M q w L : ℕ} (r₀ T N_half : ℕ)
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    Matrix
      (QubitBasis (mwWorkWidth q w L r₀ T) ×
        QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
      (QubitBasis (mwWorkWidth q w L r₀ T) ×
        QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) ℂ :=
  (mwStepSubUnitary r₀ T N_half V d)ᴴ *
    mwGoodSubProj M q w L r₀ T *
    mwStepSubUnitary r₀ T N_half V d

lemma mwP1Sub_herm_and_idem {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r)) :
    (mwP1Sub r₀ T N_half V d).IsHermitian ∧
    mwP1Sub r₀ T N_half V d * mwP1Sub r₀ T N_half V d = mwP1Sub r₀ T N_half V d := by
  have hU := (mwStepSubUnitary_props (T := T) (N_half := N_half) V d hd).2.1
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, mwP1Sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (mwGoodSubProj_isHermitian M q w L r₀ T).eq,
      Matrix.mul_assoc]
  · calc mwP1Sub r₀ T N_half V d * mwP1Sub r₀ T N_half V d
        = (mwStepSubUnitary r₀ T N_half V d)ᴴ * mwGoodSubProj M q w L r₀ T *
            (mwStepSubUnitary r₀ T N_half V d * (mwStepSubUnitary r₀ T N_half V d)ᴴ) *
            mwGoodSubProj M q w L r₀ T * mwStepSubUnitary r₀ T N_half V d := by
              simp only [mwP1Sub, Matrix.mul_assoc]
      _ = (mwStepSubUnitary r₀ T N_half V d)ᴴ *
            (mwGoodSubProj M q w L r₀ T * mwGoodSubProj M q w L r₀ T) *
            mwStepSubUnitary r₀ T N_half V d := by
              rw [hU.2, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = mwP1Sub r₀ T N_half V d := by
              rw [mwGoodSubProj_idem, mwP1Sub]

/-- Predicate that dummy-trial tuple `tr` hits path `S` for the first time at trial `t_star`. -/
def FirstHitAt (L : ℕ) {M q w T : ℕ} (S : Fin q ↪ Fin M)
    (tr : Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (t_star : Fin T) : Prop :=
  (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).1 =
      Results.PerfectCompletenessQPCP.encodePathBits L S ∧
    ∀ i : Fin T, i.val < t_star.val →
      (Results.PerfectCompletenessQPCP.decodeDummyWires (tr i)).1 ≠
        Results.PerfectCompletenessQPCP.encodePathBits L S

lemma firstHitAt_unique {M q w L T : ℕ} {S : Fin q ↪ Fin M}
    {tr : Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)}
    {t₁ t₂ : Fin T} (h₁ : FirstHitAt L S tr t₁) (h₂ : FirstHitAt L S tr t₂) :
    t₁ = t₂ := by
  by_contra hne
  have hval : t₁.val ≠ t₂.val := fun hv => hne (Fin.ext hv)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact h₂.2 t₁ hlt h₁.1
  · exact h₁.2 t₂ hgt h₂.1

lemma exists_firstHitAt_of_exists_hit {M q w L T : ℕ} (S : Fin q ↪ Fin M)
    (tr : Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hex : ∃ t : Fin T,
      (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 =
        Results.PerfectCompletenessQPCP.encodePathBits L S) :
    ∃ t_star : Fin T, FirstHitAt L S tr t_star := by
  classical
  let hitSet : Finset (Fin T) :=
    Finset.univ.filter fun t =>
      (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 =
        Results.PerfectCompletenessQPCP.encodePathBits L S
  rcases hex with ⟨t₀, ht₀⟩
  have hne : hitSet.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
  let t_star := hitSet.min' hne
  refine ⟨t_star, (Finset.mem_filter.mp (Finset.min'_mem hitSet hne)).2, fun i hilt hhit => ?_⟩
  have hle : t_star ≤ i := Finset.min'_le hitSet i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhit⟩)
  exact Nat.not_lt_of_ge hle hilt

private lemma foldl_selectTrial_all_false {q w L T : ℕ} (fh : Fin T → Bool)
    (l : List (Fin T)) (hl : ∀ t ∈ l, fh t = false)
    (init : Bool × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q) :
    l.foldl
      (fun ⟨ga, tr, ar⟩ t =>
        if fh t then
          let dec := Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)
          (xor dec.2.1.2.1 ga,
           fun t' => if t' = t then setEnvDummy (tr t) ar else tr t',
           dec.2.2.2)
        else (ga, tr, ar))
      init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
      have ha : fh a = false := hl a List.mem_cons_self
      simp only [List.foldl_cons, ha, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun t ht => hl t (List.mem_cons_of_mem a ht)) init

lemma runSelectTrialRefPure_noHit {q w L T : ℕ} {fh : Fin T → Bool}
    (hno : ∀ t : Fin T, fh t = false)
    (init : Bool × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q) :
    runSelectTrialRefPure fh init = init :=
  foldl_selectTrial_all_false fh (List.finRange T) (fun t _ => hno t) init

lemma runSelectTrialRefPure_single {q w L T : ℕ} {fh : Fin T → Bool} {t_star : Fin T}
    (hfh : ∀ t : Fin T, fh t = decide (t = t_star))
    (init : Bool × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q) :
    runSelectTrialRefPure fh init =
      let dec := Results.PerfectCompletenessQPCP.decodeDummyWires (init.2.1 t_star)
      (xor dec.2.1.2.1 init.1,
       fun t' => if t' = t_star then setEnvDummy (init.2.1 t_star) init.2.2 else init.2.1 t',
       dec.2.2.2) := by
  unfold runSelectTrialRefPure
  suffices hlist : ∀ (l : List (Fin T)), l.Nodup → t_star ∈ l →
      ∀ st : Bool × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q,
      l.foldl
        (fun ⟨ga, tr, ar⟩ t =>
          if fh t then
            let dec := Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)
            (xor dec.2.1.2.1 ga,
             fun t' => if t' = t then setEnvDummy (tr t) ar else tr t',
             dec.2.2.2)
          else (ga, tr, ar))
        st =
        let dec := Results.PerfectCompletenessQPCP.decodeDummyWires (st.2.1 t_star)
        (xor dec.2.1.2.1 st.1,
         fun t' => if t' = t_star then setEnvDummy (st.2.1 t_star) st.2.2 else st.2.1 t',
         dec.2.2.2) from
    hlist (List.finRange T) (List.nodup_finRange T) (List.mem_finRange t_star) init
  intro l
  induction l with
  | nil => intro _ hm; exact False.elim (List.not_mem_nil hm)
  | cons a tl ih =>
      intro hnd hm st
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tl⟩
      by_cases hat : a = t_star
      · subst hat
        have htrue : fh a = true := by rw [hfh]; simp
        simp only [List.foldl_cons, htrue, ↓reduceIte]
        exact foldl_selectTrial_all_false fh tl
          (fun t ht => by rw [hfh]; exact decide_eq_false (fun h => ha_not (h ▸ ht))) _
      · have hfalse : fh a = false := by rw [hfh]; exact decide_eq_false hat
        have hmem_tl : t_star ∈ tl := by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact False.elim (hat h1.symm)
          · exact h2
        simp only [List.foldl_cons, hfalse, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd_tl hmem_tl st

lemma runRouteProofPure_zero {q q' : ℕ} (slot_r : Fin q ↪ Fin q') (u_pf : QubitBasis q') :
    runRouteProofPure slot_r (zeroQubits q, u_pf) =
      (fun s => u_pf (slot_r s),
       fun a => if ∃ s : Fin q, slot_r s = a then false else u_pf a) := by
  classical
  unfold runRouteProofPure
  suffices hlist : ∀ (l : List (Fin q)), l.Nodup →
      ∀ (ap : QubitBasis q) (up : QubitBasis q'),
      (∀ s ∈ l, ap s = false) →
      let res := l.foldl
        (fun ⟨ap0, up0⟩ s =>
          let a := slot_r s
          (updateWire ap0 s (up0 a), updateWire up0 a (ap0 s)))
        (ap, up)
      (∀ s ∈ l, res.1 s = up (slot_r s)) ∧
      (∀ s ∉ l, res.1 s = ap s) ∧
      (∀ s ∈ l, res.2 (slot_r s) = false) ∧
      (∀ a : Fin q', (∀ s ∈ l, slot_r s ≠ a) → res.2 a = up a) by
    have hfull := hlist (List.finRange q) (List.nodup_finRange q) (zeroQubits q) u_pf
      (fun _ _ => rfl)
    refine Prod.ext (funext fun s => hfull.1 s (List.mem_finRange s)) (funext fun a => ?_)
    by_cases hex : ∃ s : Fin q, slot_r s = a
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨s, rfl⟩
      exact hfull.2.2.1 s (List.mem_finRange s)
    · simp only [hex, ↓reduceIte]
      push Not at hex
      exact hfull.2.2.2 a (fun s _ => hex s)
  intro l
  induction l with
  | nil =>
      intro _ ap up _
      exact ⟨fun _ hm => False.elim (List.not_mem_nil hm),
             fun _ _ => rfl,
             fun _ hm => False.elim (List.not_mem_nil hm),
             fun _ _ => rfl⟩
  | cons s₀ tl ih =>
      intro hnd ap up hap0
      rcases List.nodup_cons.mp hnd with ⟨hs₀_not, hnd_tl⟩
      let ap₁ := updateWire ap s₀ (up (slot_r s₀))
      let up₁ := updateWire up (slot_r s₀) (ap s₀)
      have hs₀_zero : ap s₀ = false := hap0 s₀ List.mem_cons_self
      have hap₁_tl : ∀ s ∈ tl, ap₁ s = false := fun s hs => by
        have hne : s ≠ s₀ := fun h => hs₀_not (h ▸ hs)
        simp [ap₁, updateWire, hne, hap0 s (List.mem_cons_of_mem s₀ hs)]
      have hih := ih hnd_tl ap₁ up₁ hap₁_tl
      simp only [List.foldl_cons]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · rw [hih.2.1 s hs₀_not]
          simp [ap₁, updateWire]
        · rw [hih.1 s htl]
          have hne_slot : slot_r s ≠ slot_r s₀ :=
            fun h => hs₀_not ((slot_r.injective h) ▸ htl)
          simp [up₁, updateWire, hne_slot]
      · intro s hns
        have hne : s ≠ s₀ := fun h => hns (h ▸ List.mem_cons_self)
        have hnot_tl : s ∉ tl := fun h => hns (List.mem_cons_of_mem s₀ h)
        rw [hih.2.1 s hnot_tl]
        simp [ap₁, updateWire, hne]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · rw [hih.2.2.2 (slot_r s) (fun s' hs' h => hs₀_not ((slot_r.injective h) ▸ hs'))]
          simp [up₁, updateWire, hs₀_zero]
        · exact hih.2.2.1 s htl
      · intro a ha
        rw [hih.2.2.2 a (fun s hs => ha s (List.mem_cons_of_mem s₀ hs))]
        have hne0 : a ≠ slot_r s₀ := Ne.symm (ha s₀ List.mem_cons_self)
        simp [up₁, updateWire, hne0]

/-- Closed-form matrix entry of `mwStepSubUnitary` starting from `(zeroQubits, u_pf)`. -/
lemma mwStepSubUnitary_init_entry {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (st_out : MWWorkStruct q w L r₀ T)
    (up_out u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    mwStepSubUnitary r₀ T N_half V d
        (encodeMwWork st_out, up_out)
        (zeroQubits (mwWorkWidth q w L r₀ T), u_pf) =
      ∑ b_idx : QubitBasis r₀,
        ∑ tr : Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L),
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (tr t)) *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (mwBellRotCircuit M q w L r₀ T N_half)
              (embStep d (fun _ => false) (encodeMwWork st_out, up_out))
              (embStep d (fun _ => false)
                (encodeMwWork (routedStatePure V.hML d hd (prepMwWork b_idx tr) u_pf).1,
                 (routedStatePure V.hML d hd (prepMwWork b_idx tr) u_pf).2)) := by
  classical
  let N := strongVerTotalWires M q w L r₀ T N_half
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
  unfold mwStepSubUnitary
  simp only [Matrix.of_apply]
  rw [mwStepTemplate_eq_prep_route_bell,
    Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
    Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
    ← Matrix.mul_assoc, Matrix.mul_apply]
  let emb0 := embStep (M := M) (T := T) (N_half := N_half) d (fun _ => false)
  have hrestrict :
      (∑ y₀ : QubitBasis N,
        (Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwBellRotCircuit M q w L r₀ T N_half) *
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwRoutingFullCircuit M q w L r₀ T N_half))
          (emb0 (encodeMwWork st_out, up_out)) y₀ *
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwPrepCircuit M q w L r₀ T N_half)
          y₀ (emb0 (zeroQubits (mwWorkWidth q w L r₀ T), u_pf))) =
      ∑ y₀ ∈ Finset.univ.map emb0,
        (Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwBellRotCircuit M q w L r₀ T N_half) *
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwRoutingFullCircuit M q w L r₀ T N_half))
          (emb0 (encodeMwWork st_out, up_out)) y₀ *
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwPrepCircuit M q w L r₀ T N_half)
          y₀ (emb0 (zeroQubits (mwWorkWidth q w L r₀ T), u_pf)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y₀ _ hnot => ?_
    have hout : ∀ b, y₀ ≠ emb0 b := fun b hb =>
      hnot (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, hb.symm⟩)
    rw [evalTemplateCircuit_mwPrepCircuit_out_of_range V d (fun _ => false) _ hout, mul_zero]
  rw [hrestrict, Finset.sum_map]
  dsimp only [emb0]
  let ePair : (MWWorkStruct q w L r₀ T × QubitBasis q') ≃
      (QubitBasis (mwWorkWidth q w L r₀ T) × QubitBasis q') :=
    (mwWorkEquiv q w L r₀ T).prodCongr (Equiv.refl _)
  rw [← Equiv.sum_comp ePair, Fintype.sum_prod_type]
  have hclR := isClassicalCircuit_mwRoutingFullCircuit M q w L r₀ T N_half
  have hpt : ∀ (st₀ : MWWorkStruct q w L r₀ T) (up₀ : QubitBasis q'),
      (Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwBellRotCircuit M q w L r₀ T N_half) *
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwRoutingFullCircuit M q w L r₀ T N_half))
        (embStep d (fun _ => false) (encodeMwWork st_out, up_out))
        (embStep d (fun _ => false) (ePair (st₀, up₀))) *
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwPrepCircuit M q w L r₀ T N_half)
        (embStep d (fun _ => false) (ePair (st₀, up₀)))
        (embStep d (fun _ => false) (zeroQubits (mwWorkWidth q w L r₀ T), u_pf)) =
      if st₀ = prepMwWork st₀.idx st₀.trials ∧ up₀ = u_pf then
        ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (st₀.trials t)) *
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            (mwBellRotCircuit M q w L r₀ T N_half)
            (embStep d (fun _ => false) (encodeMwWork st_out, up_out))
            (embStep d (fun _ => false)
              (encodeMwWork (routedStatePure V.hML d hd st₀ up₀).1,
               (routedStatePure V.hML d hd st₀ up₀).2))
      else 0 := by
    intro st₀ up₀
    change _ * Results.PerfectCompletenessQPCP.evalTemplateCircuit V (mwPrepCircuit M q w L r₀ T N_half)
      (embStep d (fun _ => false) (encodeMwWork st₀, up₀)) _ = _
    rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_right V _ hclR,
      show ePair (st₀, up₀) = (encodeMwWork st₀, up₀) from rfl,
      runClassicalCircuit_mwRoutingFullCircuit_embStep V.hML d hd (fun _ => false) st₀ up₀,
      evalTemplateCircuit_mwPrepCircuit_init V d st₀ up₀ u_pf]
    by_cases hc : st₀ = prepMwWork st₀.idx st₀.trials ∧ up₀ = u_pf
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc)),
          ite_eq_left_iff.mpr (fun hn => False.elim (hn hc)), mul_comm]
    · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hc hn)),
          ite_eq_right_iff.mpr (fun hn => False.elim (hc hn)), mul_zero]
  simp_rw [hpt]
  have hcollapse_up : ∀ st₀ : MWWorkStruct q w L r₀ T,
      (∑ up₀ : QubitBasis q',
        if st₀ = prepMwWork st₀.idx st₀.trials ∧ up₀ = u_pf then
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (st₀.trials t)) *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (mwBellRotCircuit M q w L r₀ T N_half)
              (embStep d (fun _ => false) (encodeMwWork st_out, up_out))
              (embStep d (fun _ => false)
                (encodeMwWork (routedStatePure V.hML d hd st₀ up₀).1,
                 (routedStatePure V.hML d hd st₀ up₀).2))
        else 0) =
      if st₀ = prepMwWork st₀.idx st₀.trials then
        ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (st₀.trials t)) *
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            (mwBellRotCircuit M q w L r₀ T N_half)
            (embStep d (fun _ => false) (encodeMwWork st_out, up_out))
            (embStep d (fun _ => false)
              (encodeMwWork (routedStatePure V.hML d hd st₀ u_pf).1,
               (routedStatePure V.hML d hd st₀ u_pf).2))
      else 0 := by
    intro st₀
    rw [Finset.sum_eq_single u_pf
      (fun up₀ _ hne => ite_eq_right_iff.mpr (fun hc => False.elim (hne hc.2)))
      (by simp)]
    by_cases hs : st₀ = prepMwWork st₀.idx st₀.trials
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn ⟨hs, rfl⟩)),
          ite_eq_left_iff.mpr (fun hn => False.elim (hn hs))]
    · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hs hn.1)),
          ite_eq_right_iff.mpr (fun hn => False.elim (hs hn))]
  simp_rw [hcollapse_up]
  let prepEmb :
      (QubitBasis r₀ × (Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))) ↪
      MWWorkStruct q w L r₀ T :=
    { toFun := fun p => prepMwWork p.1 p.2
      inj' := fun p₁ p₂ h => Prod.ext (congrArg MWWorkStruct.idx h) (congrArg MWWorkStruct.trials h) }
  have hsub_prep :
      (∑ st₀ : MWWorkStruct q w L r₀ T,
        if st₀ = prepMwWork st₀.idx st₀.trials then
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (st₀.trials t)) *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (mwBellRotCircuit M q w L r₀ T N_half)
              (embStep d (fun _ => false) (encodeMwWork st_out, up_out))
              (embStep d (fun _ => false)
                (encodeMwWork (routedStatePure V.hML d hd st₀ u_pf).1,
                 (routedStatePure V.hML d hd st₀ u_pf).2))
        else 0) =
      ∑ st₀ ∈ Finset.univ.map prepEmb,
        if st₀ = prepMwWork st₀.idx st₀.trials then
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (st₀.trials t)) *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (mwBellRotCircuit M q w L r₀ T N_half)
              (embStep d (fun _ => false) (encodeMwWork st_out, up_out))
              (embStep d (fun _ => false)
                (encodeMwWork (routedStatePure V.hML d hd st₀ u_pf).1,
                 (routedStatePure V.hML d hd st₀ u_pf).2))
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun st₀ _ hnot => ?_
    refine ite_eq_right_iff.mpr fun hs => False.elim (hnot ?_)
    exact Finset.mem_map.mpr ⟨(st₀.idx, st₀.trials), Finset.mem_univ _, hs.symm⟩
  rw [hsub_prep, Finset.sum_map, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b_idx _ => Finset.sum_congr rfl fun tr _ => ?_
  have hpe : prepEmb (b_idx, tr) = prepMwWork b_idx tr := rfl
  rw [hpe]
  have hself : prepMwWork b_idx tr =
      prepMwWork (prepMwWork b_idx tr).idx (prepMwWork b_idx tr).trials := rfl
  exact ite_eq_left_iff.mpr (fun hn => False.elim (hn hself))

/-- Closed-form postselected Bell-rotation matrix entry `isGoodWk * mwBellRotCircuit`. -/
lemma good_bell_entry {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (st_out st_mid : MWWorkStruct q w L r₀ T)
    (up_out up_mid : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    (if isGoodWk (encodeMwWork st_out) then (1 : ℂ) else 0) *
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwBellRotCircuit M q w L r₀ T N_half)
        (embStep d (fun _ => false) (encodeMwWork st_out, up_out))
        (embStep d (fun _ => false) (encodeMwWork st_mid, up_mid)) =
      if st_out = { st_mid with actRef := zeroQubits q, actPf := zeroQubits q } ∧
         up_out = up_mid ∧
         st_mid.goodAcc = true ∧
         st_mid.actRef = st_mid.actPf then
        (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q)
      else 0 := by
  classical
  let N := strongVerTotalWires M q w L r₀ T N_half
  have hgood_iff :
      isGoodWk (encodeMwWork st_out) = true ↔
      (st_out.goodAcc = true ∧ st_out.actRef = zeroQubits q ∧ st_out.actPf = zeroQubits q) := by
    unfold isGoodWk
    rw [decodeMwWork_encodeMwWork, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨fun ⟨hga, hall⟩ => ⟨hga, funext fun s => (hall s).1, funext fun s => (hall s).2⟩,
           fun ⟨hga, har, hap⟩ => ⟨hga, fun s => ⟨congrFun har s, congrFun hap s⟩⟩⟩
  rw [evalTemplateCircuit_mwBellRotCircuit]
  have hclean_nonbell : ∀ (i : Fin (mwWorkWidth q w L r₀ T)),
      i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 →
      ∀ st : MWWorkStruct q w L r₀ T,
        encodeMwWork { st with actRef := zeroQubits q, actPf := zeroQubits q } i =
          encodeMwWork st i := by
    intro i hilt st
    unfold encodeMwWork
    by_cases c1 : i.val < r₀
    · simp only [c1, ↓reduceDIte]
    · by_cases c2 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
      · simp only [c1, c2, ↓reduceDIte]
      · by_cases c3 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T
        · simp only [c1, c2, c3, ↓reduceDIte]
        · by_cases c4 : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T
          · simp only [c1, c2, c3, c4, ↓reduceDIte]
          · have hi_eq : i.val = r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T := by omega
            simp only [c1, c2, c3, c4, ↓reduceDIte]
            simp only [hi_eq, ↓reduceDIte]
  have hnonbell_iff :
      (∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
        embStep d (fun _ => false) (encodeMwWork st_out, up_out) z =
          embStep d (fun _ => false) (encodeMwWork st_mid, up_mid) z) ↔
      ({ st_out with actRef := zeroQubits q, actPf := zeroQubits q } =
        { st_mid with actRef := zeroQubits q, actPf := zeroQubits q } ∧ up_out = up_mid) := by
    constructor
    · intro hall
      have hup : up_out = up_mid := by
        funext a
        have ha : ∀ k : Fin (2 * q),
            mwActBellWire M q w L r₀ T N_half k ≠ strongVerProofWire M q w L r₀ T N_half a :=
          fun k => fin_ne_of_val_ne (by
            have h0 := offMwActBell_end M q w L r₀ T
            have h1 := offScrZero_end M q w L r₀ T
            have h2 := offMwDP_end M q w L r₀ T N_half
            dsimp [strongVerProofWire, mwActBellWire]
            unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
              offScrCurPath offScrPrefR0 offCleanScr at h1
            unfold offMwDP offMwStay offMwMeas offMwDeferred at h2
            omega)
        have h := hall (strongVerProofWire M q w L r₀ T N_half a) ha
        simpa [embStep_apply, mkStrongVerState_proof] using h
      have hst : { st_out with actRef := zeroQubits q, actPf := zeroQubits q } =
          { st_mid with actRef := zeroQubits q, actPf := zeroQubits q } := by
        apply (mwWorkEquiv q w L r₀ T).injective
        funext i
        change encodeMwWork { st_out with actRef := zeroQubits q, actPf := zeroQubits q } i =
          encodeMwWork { st_mid with actRef := zeroQubits q, actPf := zeroQubits q } i
        by_cases hbell : offMwActBell M q w L r₀ T ≤ offMwWork M q w L r₀ + i.val
        · have hn1 : ¬ (i.val < r₀) := by
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx at hbell
            omega
          have hn2 : ¬ (i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) := by
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx at hbell
            omega
          have hn3 : ¬ (i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T) := by
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx at hbell
            omega
          have hn4 : ¬ (i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx at hbell
            omega
          have hn5 : i.val ≠ r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T := by
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx at hbell
            omega
          unfold encodeMwWork
          simp only [hn1, hn2, hn3, hn4, hn5, ↓reduceDIte]
        · have hnb : ∀ k : Fin (2 * q),
              mwActBellWire M q w L r₀ T N_half k ≠ mwWorkWire M q w L r₀ T N_half i :=
            fun k => fin_ne_of_val_ne (by
              change offMwActBell M q w L r₀ T + k.val ≠ offMwWork M q w L r₀ + i.val
              omega)
          have h := hall (mwWorkWire M q w L r₀ T N_half i) hnb
          simp only [embStep_apply, mkStrongVerState_mwWork] at h
          have hilt : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 := by
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx at hbell
            omega
          rw [hclean_nonbell i hilt st_out, hclean_nonbell i hilt st_mid]
          exact h
      exact ⟨hst, hup⟩
    · rintro ⟨hst, rfl⟩ z hnz
      simp only [embStep_apply]
      unfold mkStrongVerState; dsimp only
      by_cases h0 : z.val < baseSelWires M q w L r₀
      · simp only [h0, ↓reduceDIte]
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : z.val < offCleanScr M q w L r₀ T
        · simp only [h1, ↓reduceDIte]
          let i : Fin (mwWorkWidth q w L r₀ T) := ⟨z.val - offMwWork M q w L r₀, by
            unfold offCleanScr at h1; unfold offMwWork at h1 ⊢; omega⟩
          change encodeMwWork st_out i = encodeMwWork st_mid i
          have hn_bell : ¬ (offMwActBell M q w L r₀ T ≤ z.val) := by
            intro hge
            have hend := offMwActBell_end M q w L r₀ T
            let k : Fin (2 * q) := ⟨z.val - offMwActBell M q w L r₀ T, by omega⟩
            refine hnz k (Fin.ext ?_)
            change offMwActBell M q w L r₀ T + (z.val - offMwActBell M q w L r₀ T) = z.val
            omega
          have hilt : i.val < r₀ + T * Results.PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 := by
            dsimp [i]
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx at hn_bell
            omega
          rw [← hclean_nonbell i hilt st_out, ← hclean_nonbell i hilt st_mid, hst]
        · simp only [h1, ↓reduceDIte]
  by_cases hg : isGoodWk (encodeMwWork st_out) = true
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hg)), one_mul]
    rcases hgood_iff.mp hg with ⟨hga_out, har_out, hap_out⟩
    have hself_out : { st_out with actRef := zeroQubits q, actPf := zeroQubits q } = st_out := by
      cases st_out; dsimp at har_out hap_out ⊢; subst har_out; subst hap_out; rfl
    by_cases hnb : ∀ z : Fin N, (∀ k : Fin (2 * q), mwActBellWire M q w L r₀ T N_half k ≠ z) →
        embStep d (fun _ => false) (encodeMwWork st_out, up_out) z =
          embStep d (fun _ => false) (encodeMwWork st_mid, up_mid) z
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hnb))]
      rcases hnonbell_iff.mp hnb with ⟨hst_eq, hup_eq⟩
      rw [hself_out] at hst_eq
      have hga_mid : st_mid.goodAcc = true := by
        have := congrArg MWWorkStruct.goodAcc hst_eq
        dsimp at this
        exact this.symm.trans hga_out
      have hread_out : ∀ s : Fin q,
          embStep d (fun _ => false) (encodeMwWork st_out, up_out)
            (mwActRefWire M q w L r₀ T N_half s) = false ∧
          embStep d (fun _ => false) (encodeMwWork st_out, up_out)
            (mwActPfWire M q w L r₀ T N_half s) = false := by
        intro s
        rw [mwActRefWire_eq_mwWorkWire, mwActPfWire_eq_mwWorkWire,
          embStep_apply, mkStrongVerState_mwWork, mkStrongVerState_mwWork]
        dsimp only
        rw [encodeMwWork_actRef, encodeMwWork_actPf, har_out, hap_out]
        exact ⟨rfl, rfl⟩
      have hread_mid : ∀ s : Fin q,
          embStep d (fun _ => false) (encodeMwWork st_mid, up_mid)
            (mwActRefWire M q w L r₀ T N_half s) = st_mid.actRef s ∧
          embStep d (fun _ => false) (encodeMwWork st_mid, up_mid)
            (mwActPfWire M q w L r₀ T N_half s) = st_mid.actPf s := by
        intro s
        rw [mwActRefWire_eq_mwWorkWire, mwActPfWire_eq_mwWorkWire,
          embStep_apply, mkStrongVerState_mwWork, mkStrongVerState_mwWork]
        dsimp only
        rw [encodeMwWork_actRef, encodeMwWork_actPf]
        exact ⟨rfl, rfl⟩
      have hprod :
          (∏ s : Fin q,
            bellPairRotAmp
              (embStep d (fun _ => false) (encodeMwWork st_out, up_out)
                (mwActRefWire M q w L r₀ T N_half s))
              (embStep d (fun _ => false) (encodeMwWork st_out, up_out)
                (mwActPfWire M q w L r₀ T N_half s))
              (embStep d (fun _ => false) (encodeMwWork st_mid, up_mid)
                (mwActRefWire M q w L r₀ T N_half s))
              (embStep d (fun _ => false) (encodeMwWork st_mid, up_mid)
                (mwActPfWire M q w L r₀ T N_half s))) =
          if st_mid.actRef = st_mid.actPf then (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) else 0 := by
        have hterm : ∀ s : Fin q,
            bellPairRotAmp
              (embStep d (fun _ => false) (encodeMwWork st_out, up_out)
                (mwActRefWire M q w L r₀ T N_half s))
              (embStep d (fun _ => false) (encodeMwWork st_out, up_out)
                (mwActPfWire M q w L r₀ T N_half s))
              (embStep d (fun _ => false) (encodeMwWork st_mid, up_mid)
                (mwActRefWire M q w L r₀ T N_half s))
              (embStep d (fun _ => false) (encodeMwWork st_mid, up_mid)
                (mwActPfWire M q w L r₀ T N_half s)) =
            if st_mid.actRef s = st_mid.actPf s then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
          intro s
          rw [(hread_out s).1, (hread_out s).2, (hread_mid s).1, (hread_mid s).2,
            bellPairRotAmp_false_false]
        simp_rw [hterm]
        by_cases heq_bell : st_mid.actRef = st_mid.actPf
        · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn heq_bell))]
          have hall_s : ∀ s : Fin q, st_mid.actRef s = st_mid.actPf s := congrFun heq_bell
          simp [hall_s]
        · rw [ite_eq_right_iff.mpr (fun hn => False.elim (heq_bell hn))]
          have hex_s : ∃ s : Fin q, st_mid.actRef s ≠ st_mid.actPf s := by
            by_contra hall_s; push Not at hall_s; exact heq_bell (funext hall_s)
          rcases hex_s with ⟨s, hs⟩
          exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
      rw [hprod]
      by_cases heq_bell : st_mid.actRef = st_mid.actPf
      · have hR : st_out = { st_mid with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            up_out = up_mid ∧ st_mid.goodAcc = true ∧ st_mid.actRef = st_mid.actPf :=
          ⟨hst_eq, hup_eq, hga_mid, heq_bell⟩
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn heq_bell)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn hR))]
      · simp [heq_bell]
    · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hnb hn))]
      refine (ite_eq_right_iff.mpr fun hR => False.elim (hnb ?_)).symm
      refine hnonbell_iff.mpr ⟨?_, hR.2.1⟩
      rw [hself_out]
      exact hR.1
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hg h)), zero_mul]
    refine (ite_eq_right_iff.mpr fun hR => False.elim (hg ?_)).symm
    refine hgood_iff.mpr ?_
    rw [hR.1]
    exact ⟨hR.2.2.1, rfl, rfl⟩

/-! ### Star-Algebra Lifting Properties of `embedLocalOp` -/

lemma embedLocalOp_one {W : Type*} [DecidableEq W] {t M : ℕ}
    (wires : Fin t ↪ Fin M) :
    Results.PerfectCompletenessQPCP.embedLocalOp (W := W) wires 1 = 1 := by
  ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
  unfold Results.PerfectCompletenessQPCP.embedLocalOp
  simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc))]
    have hx_iff : ((fun a : Fin t => x₁ (wires a)) = (fun a : Fin t => x₂ (wires a))) ↔ x₁ = x₂ := by
      constructor
      · intro hloc; funext j
        by_cases hj : ∃ a : Fin t, wires a = j
        · rcases hj with ⟨a, rfl⟩; exact congrFun hloc a
        · push Not at hj; exact hc j hj
      · intro h; subst h; rfl
    by_cases hw : w₁ = w₂
    · by_cases hx : x₁ = x₂
      · simp [hw, hx]
      · have hnx : (fun a : Fin t => x₁ (wires a)) ≠ (fun a : Fin t => x₂ (wires a)) :=
          fun h => hx (hx_iff.mp h)
        simp [hw, hx, hnx]
    · simp [hw]
  · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hc hn))]
    have hnx : x₁ ≠ x₂ := fun h => hc (fun j _ => by rw [h])
    simp [hnx]

lemma embedLocalOp_sub {W : Type*} {t M : ℕ}
    (wires : Fin t ↪ Fin M)
    (A B : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ) :
    Results.PerfectCompletenessQPCP.embedLocalOp wires (A - B) =
      Results.PerfectCompletenessQPCP.embedLocalOp wires A -
        Results.PerfectCompletenessQPCP.embedLocalOp wires B := by
  ext wx wy
  unfold Results.PerfectCompletenessQPCP.embedLocalOp
  simp only [Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> ring

lemma embedLocalOp_conjTranspose {W : Type*} {t M : ℕ}
    (wires : Fin t ↪ Fin M)
    (A : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ) :
    Results.PerfectCompletenessQPCP.embedLocalOp wires Aᴴ =
      (Results.PerfectCompletenessQPCP.embedLocalOp wires A)ᴴ := by
  ext wx wy
  unfold Results.PerfectCompletenessQPCP.embedLocalOp
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply]
  have hiff :
      (∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → wx.2 j = wy.2 j) ↔
      (∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → wy.2 j = wx.2 j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases hc : ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → wx.2 j = wy.2 j
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc)),
        ite_eq_left_iff.mpr (fun hn => False.elim (hn (hiff.mp hc)))]
  · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hc hn)),
        ite_eq_right_iff.mpr (fun hn => False.elim (hc (hiff.mpr hn))), star_zero]

lemma embedLocalOp_mul {W : Type*} [Fintype W] {t M : ℕ}
    (wires : Fin t ↪ Fin M)
    (A B : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ) :
    Results.PerfectCompletenessQPCP.embedLocalOp wires (A * B) =
      Results.PerfectCompletenessQPCP.embedLocalOp wires A *
        Results.PerfectCompletenessQPCP.embedLocalOp wires B := by
  classical
  ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
  symm
  let eM : (QubitBasis t × (Results.PerfectCompletenessQPCP.ComplWires wires → Bool)) ≃ QubitBasis M :=
    { toFun := fun p => Results.PerfectCompletenessQPCP.mergeWires wires p.1 p.2
      invFun := (Results.PerfectCompletenessQPCP.splitWiresEquiv wires).symm
      left_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv wires).left_inv
      right_inv := (Results.PerfectCompletenessQPCP.splitWiresEquiv wires).right_inv }
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow : ∀ w_m : W,
      (∑ z : QubitBasis M,
        Results.PerfectCompletenessQPCP.embedLocalOp wires A (w₁, x₁) (w_m, z) *
          Results.PerfectCompletenessQPCP.embedLocalOp wires B (w_m, z) (w₂, x₂)) =
      if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j then
        ∑ u : QubitBasis t,
          A (w₁, fun a => x₁ (wires a)) (w_m, u) * B (w_m, u) (w₂, fun a => x₂ (wires a))
      else 0 := by
    intro w_m
    rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
    let v₁ : Results.PerfectCompletenessQPCP.ComplWires wires → Bool := fun c => x₁ c.1
    let v₂ : Results.PerfectCompletenessQPCP.ComplWires wires → Bool := fun c => x₂ c.1
    have hpt : ∀ (u : QubitBasis t) (v : Results.PerfectCompletenessQPCP.ComplWires wires → Bool),
        Results.PerfectCompletenessQPCP.embedLocalOp wires A (w₁, x₁) (w_m, eM (u, v)) *
          Results.PerfectCompletenessQPCP.embedLocalOp wires B (w_m, eM (u, v)) (w₂, x₂) =
        if v = v₁ ∧ v = v₂ then
          A (w₁, fun a => x₁ (wires a)) (w_m, u) * B (w_m, u) (w₂, fun a => x₂ (wires a))
        else 0 := by
      intro u v
      unfold Results.PerfectCompletenessQPCP.embedLocalOp
      simp only [Matrix.of_apply]
      have hread : (fun a : Fin t => (eM (u, v)) (wires a)) = u :=
        funext fun a => Results.PerfectCompletenessQPCP.mergeWires_wires wires u v a
      have hc1 : (∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = (eM (u, v)) j) ↔ v = v₁ := by
        constructor
        · intro h; funext c
          have hc := h c.1 c.2
          have hm := Results.PerfectCompletenessQPCP.mergeWires_compl wires u v c
          exact hm.symm.trans hc.symm
        · intro hv j hj; subst hv
          exact (Results.PerfectCompletenessQPCP.mergeWires_compl wires u v₁ ⟨j, hj⟩).symm
      have hc2 : (∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → (eM (u, v)) j = x₂ j) ↔ v = v₂ := by
        constructor
        · intro h; funext c
          have hc := h c.1 c.2
          have hm := Results.PerfectCompletenessQPCP.mergeWires_compl wires u v c
          exact hm.symm.trans hc
        · intro hv j hj; subst hv
          exact Results.PerfectCompletenessQPCP.mergeWires_compl wires u v₂ ⟨j, hj⟩
      by_cases h1 : v = v₁
      · by_cases h2 : v = v₂
        · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn (hc1.mpr h1))),
              ite_eq_left_iff.mpr (fun hn => False.elim (hn (hc2.mpr h2))),
              ite_eq_left_iff.mpr (fun hn => False.elim (hn ⟨h1, h2⟩)), hread]
        · rw [ite_eq_right_iff.mpr (fun hn => False.elim (h2 (hc2.mp hn))), mul_zero]
          simp [h2]
      · rw [ite_eq_right_iff.mpr (fun hn => False.elim (h1 (hc1.mp hn))), zero_mul]
        simp [h1]
    simp_rw [hpt]
    have hv_sum : ∀ u : QubitBasis t,
        (∑ v : Results.PerfectCompletenessQPCP.ComplWires wires → Bool,
          if v = v₁ ∧ v = v₂ then
            A (w₁, fun a => x₁ (wires a)) (w_m, u) * B (w_m, u) (w₂, fun a => x₂ (wires a))
          else 0) =
        if v₁ = v₂ then
          A (w₁, fun a => x₁ (wires a)) (w_m, u) * B (w_m, u) (w₂, fun a => x₂ (wires a))
        else 0 := by
      intro u
      rw [Finset.sum_eq_single v₁
        (fun v _ hne => ite_eq_right_iff.mpr (fun hc => False.elim (hne hc.1)))
        (by simp)]
      by_cases hv : v₁ = v₂ <;> simp [hv]
    simp_rw [hv_sum]
    have hv_iff : v₁ = v₂ ↔ ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j :=
      ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun c => h c.1 c.2⟩
    by_cases hc : ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc))]
      simp [hv_iff.mpr hc]
    · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hc hn))]
      have hnv : v₁ ≠ v₂ := fun h => hc (hv_iff.mp h)
      simp [hnv]
  rw [Finset.sum_congr rfl fun w_m _ => hrow w_m]
  unfold Results.PerfectCompletenessQPCP.embedLocalOp
  simp only [Matrix.of_apply]
  by_cases hc : ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j
  · have hrow_hc : ∀ w_m : W,
        (if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j then
          ∑ u : QubitBasis t,
            A (w₁, fun a => x₁ (wires a)) (w_m, u) * B (w_m, u) (w₂, fun a => x₂ (wires a))
         else 0) =
        ∑ u : QubitBasis t,
          A (w₁, fun a => x₁ (wires a)) (w_m, u) * B (w_m, u) (w₂, fun a => x₂ (wires a)) :=
      fun _ => ite_eq_left_iff.mpr (fun hn => False.elim (hn hc))
    have hsum_hc :
        (∑ w_m : W,
          if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j then
            ∑ u : QubitBasis t,
              A (w₁, fun a => x₁ (wires a)) (w_m, u) * B (w_m, u) (w₂, fun a => x₂ (wires a))
          else 0) =
        ∑ w_m : W, ∑ u : QubitBasis t,
          A (w₁, fun a => x₁ (wires a)) (w_m, u) * B (w_m, u) (w₂, fun a => x₂ (wires a)) :=
      Finset.sum_congr rfl fun w_m _ => hrow_hc w_m
    rw [hsum_hc, ite_eq_left_iff.mpr (fun hn => False.elim (hn hc)), Matrix.mul_apply]
    exact (Fintype.sum_prod_type (fun p : W × QubitBasis t =>
      A (w₁, fun a => x₁ (wires a)) p * B p (w₂, fun a => x₂ (wires a)))).symm
  · have hrhs0 :
        (if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j then
          (A * B) (w₁, fun a => x₁ (wires a)) (w₂, fun a => x₂ (wires a))
         else (0 : ℂ)) = 0 :=
      ite_eq_right_iff.mpr (fun hn => False.elim (hc hn))
    have hsum0 :
        (∑ w_m : W,
          if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j then
            ∑ u : QubitBasis t,
              A (w₁, fun a => x₁ (wires a)) (w_m, u) * B (w_m, u) (w₂, fun a => x₂ (wires a))
          else (0 : ℂ)) = 0 :=
      Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr (fun hn => False.elim (hc hn))
    rw [hrhs0, hsum0]

lemma embedLocalOp_ancillaInitProj {W : Type*} [DecidableEq W] {t M : ℕ}
    (wires : Fin t ↪ Fin M) (w₀ : W) :
    Results.PerfectCompletenessQPCP.embedLocalOp wires (ancillaInitProj (ι := QubitBasis t) w₀) =
      ancillaInitProj (ι := QubitBasis M) w₀ := by
  ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
  unfold Results.PerfectCompletenessQPCP.embedLocalOp ancillaInitProj
  simp only [Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hc : ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x₁ j = x₂ j
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc))]
    have hx_iff : ((fun a : Fin t => x₁ (wires a)) = (fun a : Fin t => x₂ (wires a))) ↔ x₁ = x₂ := by
      constructor
      · intro hloc; funext j
        by_cases hj : ∃ a : Fin t, wires a = j
        · rcases hj with ⟨a, rfl⟩; exact congrFun hloc a
        · push Not at hj; exact hc j hj
      · intro h; subst h; rfl
    by_cases hw : w₁ = w₂
    · by_cases hx : x₁ = x₂
      · simp [hw, hx]
      · have hnx : (fun a : Fin t => x₁ (wires a)) ≠ (fun a : Fin t => x₂ (wires a)) :=
          fun h => hx (hx_iff.mp h)
        simp [hw, hx, hnx]
    · simp [hw]
  · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hc hn))]
    have hnx : x₁ ≠ x₂ := fun h => hc (fun j _ => by rw [h])
    simp [hnx]

lemma embedLocalOp_mwStepsOp {W : Type*} [Fintype W] [DecidableEq W] {t M : ℕ}
    (wires : Fin t ↪ Fin M) (w₀ : W)
    (P₁_sub : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ) :
    ∀ (m : ℕ) (rec : Fin m → Bool),
      Results.PerfectCompletenessQPCP.embedLocalOp wires
          (mwStepsOp (ancillaInitProj (ι := QubitBasis t) w₀) P₁_sub m rec) =
        mwStepsOp (ancillaInitProj (ι := QubitBasis M) w₀)
          (Results.PerfectCompletenessQPCP.embedLocalOp wires P₁_sub) m rec
  | 0, _ => embedLocalOp_one wires
  | m + 1, rec => by
      simp only [mwStepsOp, embedLocalOp_mul, embedLocalOp_mwStepsOp wires w₀ P₁_sub m]
      congr 1
      unfold mwStepProj projBranch
      split_ifs <;> simp [embedLocalOp_sub, embedLocalOp_one, embedLocalOp_ancillaInitProj]

private lemma ancillaInitEmbed_conj_entry {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}
    (w₀ : W) (C : Matrix (W × QubitBasis k) (W × QubitBasis k) ℂ)
    (u₁ u₂ : QubitBasis k) :
    ((ancillaInitEmbed (ι := QubitBasis k) w₀)ᴴ * C *
      ancillaInitEmbed (ι := QubitBasis k) w₀) u₁ u₂ =
      C (w₀, u₁) (w₀, u₂) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w₀
    (fun w₂ _ hw₂ => Finset.sum_eq_zero fun z₂ _ => by simp [ancillaInitEmbed, hw₂])
    (by simp)]
  rw [Finset.sum_eq_single u₂
    (fun z₂ _ hz₂ => by simp [ancillaInitEmbed, hz₂])
    (by simp)]
  simp only [ancillaInitEmbed, Matrix.of_apply, true_and, ↓reduceIte, mul_one]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w₀
    (fun w₁ _ hw₁ => Finset.sum_eq_zero fun z₁ _ => by
      simp [Matrix.conjTranspose_apply, hw₁])
    (by simp)]
  rw [Finset.sum_eq_single u₁
    (fun z₁ _ hz₁ => by simp [Matrix.conjTranspose_apply, hz₁])
    (by simp)]
  simp [Matrix.conjTranspose_apply]

lemma embedLocalOp_effOp {W : Type*} [Fintype W] [DecidableEq W] {t M : ℕ}
    (wires : Fin t ↪ Fin M) (w₀ : W)
    (B : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ)
    (x y : QubitBasis M) :
    ((ancillaInitEmbed (ι := QubitBasis M) w₀)ᴴ *
      Results.PerfectCompletenessQPCP.embedLocalOp wires B *
      ancillaInitEmbed (ι := QubitBasis M) w₀) x y =
    if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → x j = y j then
      ((ancillaInitEmbed (ι := QubitBasis t) w₀)ᴴ * B *
        ancillaInitEmbed (ι := QubitBasis t) w₀)
        (fun a => x (wires a)) (fun a => y (wires a))
    else 0 := by
  rw [ancillaInitEmbed_conj_entry w₀ (Results.PerfectCompletenessQPCP.embedLocalOp wires B) x y,
    ancillaInitEmbed_conj_entry w₀ B (fun a => x (wires a)) (fun a => y (wires a))]
  rfl

/-! ### Exact Empirical Hamiltonian Identity `V₀_Mᴴ P₁_M V₀_M = empHam` -/

private lemma star_inv_sqrt2_pow_mul (k : ℕ) :
    star (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ k) * (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ k) =
      (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← mul_pow]
  have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [hsq]

private lemma geom_sum_one_sub_mul : ∀ (T : ℕ) (p : ℝ),
    (∑ t : Fin T, (1 - p) ^ t.val) * p = 1 - (1 - p) ^ T
  | 0, _ => by simp
  | T + 1, p => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [add_mul, geom_sum_one_sub_mul T p, pow_succ]
      ring

private lemma sum_fullDummyAmp_hit_accept {M q w L : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (v₁ v₂ : QubitBasis q) :
    (∑ d_t : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L),
      if (Results.PerfectCompletenessQPCP.decodeDummyWires d_t).1 =
           Results.PerfectCompletenessQPCP.encodePathBits L S ∧
         (Results.PerfectCompletenessQPCP.decodeDummyWires d_t).2.1.2.1 = true ∧
         (Results.PerfectCompletenessQPCP.decodeDummyWires d_t).2.2.2 = v₁ then
        star (fullDummyAmp V d_t) * fullDummyAmp V (setEnvDummy d_t v₂)
      else 0) =
    (((1 / 2 : ℝ) ^ q : ℝ) : ℂ) * ((locAcceptOp V S)ᴴ * locAcceptOp V S) v₁ v₂ := by
  classical
  rw [← Equiv.sum_comp (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L), Fintype.sum_prod_type]
  have hdec : ∀ (P : Fin q → QubitBasis L)
      (rest : AdaptiveWorkspace L w × QubitBasis q × QubitBasis q),
      Results.PerfectCompletenessQPCP.decodeDummyWires
        (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L (P, rest)) = (P, rest) :=
    fun P rest => (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P, rest)
  rw [Finset.sum_eq_single (Results.PerfectCompletenessQPCP.encodePathBits L S)
    (fun P _ hne => Finset.sum_eq_zero fun rest _ => by
      rw [hdec]; exact ite_eq_right_iff.mpr fun hc => False.elim (hne hc.1))
    (by simp)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := QubitBasis q) (α₂ := QubitBasis q)]
  have hinner : ∀ (ws : AdaptiveWorkspace L w) (us : QubitBasis q),
      (∑ ue : QubitBasis q,
        if (Results.PerfectCompletenessQPCP.decodeDummyWires
              (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L
                (Results.PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))))).1 =
             Results.PerfectCompletenessQPCP.encodePathBits L S ∧
           (Results.PerfectCompletenessQPCP.decodeDummyWires
              (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L
                (Results.PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))))).2.1.2.1 = true ∧
           (Results.PerfectCompletenessQPCP.decodeDummyWires
              (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L
                (Results.PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))))).2.2.2 = v₁ then
          star (fullDummyAmp V
            (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L
              (Results.PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))))) *
            fullDummyAmp V (setEnvDummy
              (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L
                (Results.PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue)))) v₂)
        else 0) =
      (((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
        (star (locAcceptOp V S (ws, us) v₁) * locAcceptOp V S (ws, us) v₂) := by
    intro ws us
    rw [Finset.sum_eq_single v₁
      (fun ue _ hne => by
        rw [hdec]; exact ite_eq_right_iff.mpr fun hc => False.elim (hne hc.2.2))
      (by simp)]
    unfold fullDummyAmp locAcceptOp
    dsimp only
    rw [decodeDummyWires_setEnvDummy, hdec]
    dsimp only
    by_cases hw : ws.2.1 = true
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn ⟨rfl, hw, rfl⟩)),
        Matrix.of_apply, Matrix.of_apply,
        ite_eq_left_iff.mpr (fun hn => False.elim (hn hw)),
        ite_eq_left_iff.mpr (fun hn => False.elim (hn hw)),
        star_mul', ← star_inv_sqrt2_pow_mul q]
      ring
    · simp [hw]
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := AdaptiveWorkspace L w)]
  rfl

open scoped Classical in
private lemma sum_trials_at_firstHit_eq {M q w L T : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (t_star : Fin T) (v₁ v₂ : QubitBasis q) :
    (∑ tr : Fin T → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L),
      if FirstHitAt L S tr t_star ∧
         (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.1.2.1 = true ∧
         (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.2.2 = v₁ then
        (∏ t : Fin T,
          star (fullDummyAmp V (tr t)) *
            fullDummyAmp V (if t = t_star then setEnvDummy (tr t_star) v₂ else tr t))
      else 0) =
    (((1 - Results.PerfectCompletenessQPCP.dummyPathProb V S : ℝ) : ℂ) ^ t_star.val) *
      ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) * ((locAcceptOp V S)ᴴ * locAcceptOp V S) v₁ v₂) := by
  classical
  let W_d := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  let factorFn (t : Fin T) (d_t : QubitBasis W_d) : ℂ :=
    if t.val < t_star.val then
      if (Results.PerfectCompletenessQPCP.decodeDummyWires d_t).1 ≠
          Results.PerfectCompletenessQPCP.encodePathBits L S then
        ((‖fullDummyAmp V d_t‖ ^ 2 : ℝ) : ℂ)
      else 0
    else if t = t_star then
      if (Results.PerfectCompletenessQPCP.decodeDummyWires d_t).1 =
           Results.PerfectCompletenessQPCP.encodePathBits L S ∧
         (Results.PerfectCompletenessQPCP.decodeDummyWires d_t).2.1.2.1 = true ∧
         (Results.PerfectCompletenessQPCP.decodeDummyWires d_t).2.2.2 = v₁ then
        star (fullDummyAmp V d_t) * fullDummyAmp V (setEnvDummy d_t v₂)
      else 0
    else ((‖fullDummyAmp V d_t‖ ^ 2 : ℝ) : ℂ)
  have hnorm_sq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpt : ∀ tr : Fin T → QubitBasis W_d,
      (if FirstHitAt L S tr t_star ∧
          (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.1.2.1 = true ∧
          (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.2.2 = v₁ then
        (∏ t : Fin T,
          star (fullDummyAmp V (tr t)) *
            fullDummyAmp V (if t = t_star then setEnvDummy (tr t_star) v₂ else tr t))
       else 0) =
      ∏ t : Fin T, factorFn t (tr t) := by
    intro tr
    by_cases hc : FirstHitAt L S tr t_star ∧
        (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.1.2.1 = true ∧
        (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.2.2 = v₁
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc))]
      refine Finset.prod_congr rfl fun t _ => ?_
      dsimp [factorFn]
      by_cases hlt : t.val < t_star.val
      · have hne : t ≠ t_star := fun h => by subst h; omega
        have hnp : (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 ≠
            Results.PerfectCompletenessQPCP.encodePathBits L S := hc.1.2 t hlt
        simp only [hlt, hne, hnp, not_false_eq_true, ↓reduceIte]
        exact hnorm_sq _
      · simp only [hlt, ↓reduceIte]
        by_cases heq : t = t_star
        · subst heq
          have h3 : (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 =
              Results.PerfectCompletenessQPCP.encodePathBits L S ∧
            (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.1.2.1 = true ∧
            (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.2.2 = v₁ :=
            ⟨hc.1.1, hc.2.1, hc.2.2⟩
          rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn rfl)),
              ite_eq_left_iff.mpr (fun hn => False.elim (hn h3))]
          simp
        · simp only [heq, ↓reduceIte]
          exact hnorm_sq _
    · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hc hn))]
      symm
      by_cases hfh : FirstHitAt L S tr t_star
      · have hbad : ¬ ((Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).1 =
             Results.PerfectCompletenessQPCP.encodePathBits L S ∧
           (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.1.2.1 = true ∧
           (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.2.2 = v₁) :=
          fun h3 => hc ⟨hfh, h3.2.1, h3.2.2⟩
        refine Finset.prod_eq_zero (Finset.mem_univ t_star) ?_
        dsimp [factorFn]
        simp [hbad]
      · unfold FirstHitAt at hfh
        by_cases hh : (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).1 =
            Results.PerfectCompletenessQPCP.encodePathBits L S
        · have hex : ∃ i : Fin T, i.val < t_star.val ∧
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr i)).1 =
                Results.PerfectCompletenessQPCP.encodePathBits L S := by
            by_contra hall; push Not at hall
            exact hfh ⟨hh, hall⟩
          rcases hex with ⟨i, hilt, hi_eq⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          dsimp [factorFn]
          simp [hilt, hi_eq]
        · refine Finset.prod_eq_zero (Finset.mem_univ t_star) ?_
          dsimp [factorFn]
          simp [hh]
  simp_rw [hpt, ← Fintype.prod_sum]
  have hsum_t : ∀ t : Fin T,
      (∑ d_t : QubitBasis W_d, factorFn t d_t) =
        if t.val < t_star.val then
          ((1 - Results.PerfectCompletenessQPCP.dummyPathProb V S : ℝ) : ℂ)
        else if t = t_star then
          (((1 / 2 : ℝ) ^ q : ℝ) : ℂ) * ((locAcceptOp V S)ᴴ * locAcceptOp V S) v₁ v₂
        else 1 := by
    intro t
    dsimp [factorFn]
    by_cases hlt : t.val < t_star.val
    · simp only [hlt, ↓reduceIte]
      have hne_p := sum_norm_sq_fullDummyAmp_ne_path V S
      rw [← hne_p, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d_t _ => ?_
      by_cases hnp : (Results.PerfectCompletenessQPCP.decodeDummyWires d_t).1 ≠
          Results.PerfectCompletenessQPCP.encodePathBits L S <;> simp [hnp]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : t = t_star
      · simp only [heq, ↓reduceIte]
        exact sum_fullDummyAmp_hit_accept V S v₁ v₂
      · simp only [heq, ↓reduceIte]
        have h1 := sum_norm_sq_fullDummyAmp_eq_one V
        rw [← Complex.ofReal_one, ← h1, Complex.ofReal_sum]
  rw [Finset.prod_congr rfl fun t _ => hsum_t t]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t_star)]
  have hnlt_self : ¬ (t_star.val < t_star.val) := Nat.lt_irrefl _
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hnlt_self h)),
    ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
  have herase : ∀ t ∈ Finset.univ.erase t_star,
      (if t.val < t_star.val then
        ((1 - Results.PerfectCompletenessQPCP.dummyPathProb V S : ℝ) : ℂ)
       else if t = t_star then
        (((1 / 2 : ℝ) ^ q : ℝ) : ℂ) * ((locAcceptOp V S)ᴴ * locAcceptOp V S) v₁ v₂
       else 1) =
      if t.val < t_star.val then
        ((1 - Results.PerfectCompletenessQPCP.dummyPathProb V S : ℝ) : ℂ)
      else 1 := by
    intro t ht
    have hne : t ≠ t_star := (Finset.mem_erase.mp ht).1
    simp [hne]
  rw [Finset.prod_congr rfl herase, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  let embLt : Fin t_star.val ↪ Fin T :=
    ⟨fun i => ⟨i.val, Nat.lt_trans i.isLt t_star.isLt⟩, fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
  have hfilter_eq :
      ((Finset.univ.erase t_star).filter fun t : Fin T => t.val < t_star.val) =
        Finset.univ.map embLt := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      true_and]
    constructor
    · intro ⟨_, hlt⟩
      exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h), i.isLt⟩
  rw [hfilter_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Exact `q'`-qubit active-subspace evaluation of `V₀_subᴴ * mwP1Sub r₀ T N_half V d * V₀_sub`. -/
theorem effOp_mwP1Sub_eq {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (u₁ u₂ : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let W_wk := mwWorkWidth q w L r₀ T
    let V₀_sub := ancillaInitEmbed
      (ι := QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
      (zeroQubits W_wk)
    (V₀_subᴴ * mwP1Sub r₀ T N_half V d * V₀_sub) u₁ u₂ =
      (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
        ∑ r : Fin (2 ^ r₀),
          let S_r := Results.PerfectCompletenessQPCP.pathOfValidDummy (d r) (hd r)
          let slot_r := Results.PerfectCompletenessQPCP.selRoundSlotOf 0 V.hML d hd r
          if ∀ a : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)),
              (∀ s : Fin q, slot_r s ≠ a) → u₁ a = u₂ a then
            (∑ t_star : Fin T,
              (((1 - Results.PerfectCompletenessQPCP.dummyPathProb V S_r : ℝ) : ℂ) ^ t_star.val)) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                  ((locAcceptOp V S_r)ᴴ * locAcceptOp V S_r)
                    (fun s => u₁ (slot_r s)) (fun s => u₂ (slot_r s))))
          else 0 := by
  classical
  intro W_wk V₀_sub
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
  let W_d := Results.PerfectCompletenessQPCP.dummyTrialWidth q w L
  let K_sub := mwGoodSubProj M q w L r₀ T * mwStepSubUnitary r₀ T N_half V d * V₀_sub
  have hgram : V₀_subᴴ * mwP1Sub r₀ T N_half V d * V₀_sub = K_subᴴ * K_sub := by
    dsimp [K_sub, mwP1Sub]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (mwGoodSubProj_isHermitian M q w L r₀ T).eq]
    calc V₀_subᴴ *
          ((mwStepSubUnitary r₀ T N_half V d)ᴴ * mwGoodSubProj M q w L r₀ T *
            mwStepSubUnitary r₀ T N_half V d) * V₀_sub
        = V₀_subᴴ *
            ((mwStepSubUnitary r₀ T N_half V d)ᴴ *
              (mwGoodSubProj M q w L r₀ T * mwGoodSubProj M q w L r₀ T) *
              mwStepSubUnitary r₀ T N_half V d) * V₀_sub := by
                rw [mwGoodSubProj_idem]
      _ = (V₀_subᴴ * ((mwStepSubUnitary r₀ T N_half V d)ᴴ * mwGoodSubProj M q w L r₀ T)) *
            (mwGoodSubProj M q w L r₀ T * mwStepSubUnitary r₀ T N_half V d * V₀_sub) := by
                simp only [Matrix.mul_assoc]
  rw [hgram, Matrix.mul_apply]
  let ePair : (MWWorkStruct q w L r₀ T × QubitBasis q') ≃ (QubitBasis W_wk × QubitBasis q') :=
    (mwWorkEquiv q w L r₀ T).prodCongr (Equiv.refl _)
  rw [← Equiv.sum_comp ePair, Fintype.sum_prod_type]
  have hK_entry : ∀ (st_out : MWWorkStruct q w L r₀ T) (up_out u : QubitBasis q'),
      K_sub (ePair (st_out, up_out)) u =
        ∑ b_idx : QubitBasis r₀,
          ∑ tr : Fin T → QubitBasis W_d,
            ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (tr t)) *
              (if st_out =
                    { (routedStatePure V.hML d hd (prepMwWork b_idx tr) u).1 with
                        actRef := zeroQubits q, actPf := zeroQubits q } ∧
                  up_out = (routedStatePure V.hML d hd (prepMwWork b_idx tr) u).2 ∧
                  (routedStatePure V.hML d hd (prepMwWork b_idx tr) u).1.goodAcc = true ∧
                  (routedStatePure V.hML d hd (prepMwWork b_idx tr) u).1.actRef =
                    (routedStatePure V.hML d hd (prepMwWork b_idx tr) u).1.actPf then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q)
               else 0) := by
    intro st_out up_out u
    have hV0 : (mwStepSubUnitary r₀ T N_half V d * V₀_sub) (ePair (st_out, up_out)) u =
        mwStepSubUnitary r₀ T N_half V d (encodeMwWork st_out, up_out)
          (zeroQubits W_wk, u) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (zeroQubits W_wk)
        (fun w₀ _ hw₀ => Finset.sum_eq_zero fun z₀ _ => by simp [V₀_sub, ancillaInitEmbed, hw₀])
        (by simp)]
      rw [Finset.sum_eq_single u
        (fun z₀ _ hz₀ => by simp [V₀_sub, ancillaInitEmbed, hz₀])
        (by simp)]
      simp only [V₀_sub, ancillaInitEmbed, Matrix.of_apply, true_and, ↓reduceIte, mul_one]
      rfl
    have hK_assoc : K_sub =
        mwGoodSubProj M q w L r₀ T * (mwStepSubUnitary r₀ T N_half V d * V₀_sub) := by
      simp [K_sub, Matrix.mul_assoc]
    rw [hK_assoc, mwGoodSubProj, Matrix.diagonal_mul, hV0]
    change (if isGoodWk (encodeMwWork st_out) then (1 : ℂ) else 0) *
        mwStepSubUnitary r₀ T N_half V d (encodeMwWork st_out, up_out)
          (zeroQubits W_wk, u) = _
    rw [mwStepSubUnitary_init_entry V d hd st_out up_out u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b_idx _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun tr _ => ?_
    rw [← mul_assoc, mul_comm (if isGoodWk (encodeMwWork st_out) then (1 : ℂ) else 0),
      mul_assoc, good_bell_entry]
  have hterm : ∀ (st_out : MWWorkStruct q w L r₀ T) (up_out : QubitBasis q'),
      K_subᴴ u₁ (ePair (st_out, up_out)) * K_sub (ePair (st_out, up_out)) u₂ =
        ∑ b₁ : QubitBasis r₀, ∑ tr₁ : Fin T → QubitBasis W_d,
          ∑ b₂ : QubitBasis r₀, ∑ tr₂ : Fin T → QubitBasis W_d,
            let r₁ := routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁
            let r₂ := routedStatePure V.hML d hd (prepMwWork b₂ tr₂) u₂
            star (((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (tr₁ t)) *
              (if st_out = { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
                  up_out = r₁.2 ∧ r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) else 0)) *
            (((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (tr₂ t)) *
              (if st_out = { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
                  up_out = r₂.2 ∧ r₂.1.goodAcc = true ∧ r₂.1.actRef = r₂.1.actPf then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) else 0)) := by
    intro st_out up_out
    rw [Matrix.conjTranspose_apply, hK_entry st_out up_out u₁, hK_entry st_out up_out u₂,
      star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun tr₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hterm]
  have hswap24 : ∀ (F : MWWorkStruct q w L r₀ T → QubitBasis q' →
      QubitBasis r₀ → (Fin T → QubitBasis W_d) → QubitBasis r₀ → (Fin T → QubitBasis W_d) → ℂ),
      (∑ st_out, ∑ up_out, ∑ b₁, ∑ tr₁, ∑ b₂, ∑ tr₂, F st_out up_out b₁ tr₁ b₂ tr₂) =
      (∑ b₁, ∑ tr₁, ∑ b₂, ∑ tr₂, ∑ st_out, ∑ up_out, F st_out up_out b₁ tr₁ b₂ tr₂) := by
    intro F
    calc (∑ st_out, ∑ up_out, ∑ b₁, ∑ tr₁, ∑ b₂, ∑ tr₂, F st_out up_out b₁ tr₁ b₂ tr₂)
        = ∑ p : MWWorkStruct q w L r₀ T × QubitBasis q',
            ∑ q_idx : (QubitBasis r₀ × (Fin T → QubitBasis W_d)) ×
              (QubitBasis r₀ × (Fin T → QubitBasis W_d)),
              F p.1 p.2 q_idx.1.1 q_idx.1.2 q_idx.2.1 q_idx.2.2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun st_out _ => Finset.sum_congr rfl fun up_out _ => ?_
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun tr₁ _ => ?_
          rw [Fintype.sum_prod_type]
      _ = ∑ q_idx : (QubitBasis r₀ × (Fin T → QubitBasis W_d)) ×
              (QubitBasis r₀ × (Fin T → QubitBasis W_d)),
            ∑ p : MWWorkStruct q w L r₀ T × QubitBasis q',
              F p.1 p.2 q_idx.1.1 q_idx.1.2 q_idx.2.1 q_idx.2.2 := Finset.sum_comm
      _ = _ := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun tr₁ _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun tr₂ _ => ?_
          rw [Fintype.sum_prod_type]
  rw [hswap24]
  have hstep1 :
      (∑ b₁ : QubitBasis r₀, ∑ tr₁ : Fin T → QubitBasis W_d,
        ∑ b₂ : QubitBasis r₀, ∑ tr₂ : Fin T → QubitBasis W_d,
          ∑ st_out : MWWorkStruct q w L r₀ T, ∑ up_out : QubitBasis q',
            let r₁ := routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁
            let r₂ := routedStatePure V.hML d hd (prepMwWork b₂ tr₂) u₂
            star (((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (tr₁ t)) *
              (if st_out = { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
                  up_out = r₁.2 ∧ r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) else 0)) *
            (((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (tr₂ t)) *
              (if st_out = { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
                  up_out = r₂.2 ∧ r₂.1.goodAcc = true ∧ r₂.1.actRef = r₂.1.actPf then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) else 0))) =
      ∑ b₁ : QubitBasis r₀, ∑ tr₁ : Fin T → QubitBasis W_d,
        ∑ b₂ : QubitBasis r₀, ∑ tr₂ : Fin T → QubitBasis W_d,
          let r₁ := routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁
          let r₂ := routedStatePure V.hML d hd (prepMwWork b₂ tr₂) u₂
          if { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
                { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
              r₁.2 = r₂.2 ∧
              r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf ∧ r₂.1.actRef = r₂.1.actPf then
            (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                (∏ t : Fin T, star (fullDummyAmp V (tr₁ t)) * fullDummyAmp V (tr₂ t)))
          else 0 := by
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    refine Finset.sum_congr rfl fun tr₁ _ => ?_
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    refine Finset.sum_congr rfl fun tr₂ _ => ?_
    let r₁ := routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁
    let r₂ := routedStatePure V.hML d hd (prepMwWork b₂ tr₂) u₂
    rw [Finset.sum_eq_single ({ r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q })
      (fun st_out _ hne => Finset.sum_eq_zero fun up_out _ => by
        dsimp only
        have hf : ¬ (st_out = { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            up_out = r₁.2 ∧ r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf) :=
          fun hc => hne hc.1
        rw [ite_eq_right_iff.mpr (fun hn => False.elim (hf hn)), mul_zero, star_zero, zero_mul])
      (by simp)]
    rw [Finset.sum_eq_single r₁.2
      (fun up_out _ hne => by
        dsimp only
        have hf : ¬ ({ r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
              { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            up_out = r₁.2 ∧ r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf) :=
          fun hc => hne hc.2.1
        rw [ite_eq_right_iff.mpr (fun hn => False.elim (hf hn)), mul_zero, star_zero, zero_mul])
      (by simp)]
    have hcollapse_out :
        star (((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (tr₁ t)) *
          (if { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
                { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
              r₁.2 = r₁.2 ∧ r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf then
            (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) else 0)) *
        (((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (tr₂ t)) *
          (if { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
                { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
              r₁.2 = r₂.2 ∧ r₂.1.goodAcc = true ∧ r₂.1.actRef = r₂.1.actPf then
            (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) else 0)) =
        if { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
              { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            r₁.2 = r₂.2 ∧
            r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf ∧ r₂.1.actRef = r₂.1.actPf then
          (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
            ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
              (∏ t : Fin T, star (fullDummyAmp V (tr₁ t)) * fullDummyAmp V (tr₂ t)))
        else 0 := by
      by_cases hcond : { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
            { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
          r₁.2 = r₂.2 ∧
          r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf ∧ r₂.1.actRef = r₂.1.actPf
      · rcases hcond with ⟨hst12, hup12, hga1, hb1, hb2⟩
        have hga2 : r₂.1.goodAcc = true := by
          have := congrArg MWWorkStruct.goodAcc hst12
          dsimp at this; exact this.symm.trans hga1
        have hc1 : { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
              { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            r₁.2 = r₁.2 ∧ r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf :=
          ⟨rfl, rfl, hga1, hb1⟩
        have hc2 : { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
              { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            r₁.2 = r₂.2 ∧ r₂.1.goodAcc = true ∧ r₂.1.actRef = r₂.1.actPf :=
          ⟨hst12, hup12, hga2, hb2⟩
        have hcond' : { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
              { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            r₁.2 = r₂.2 ∧
            r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf ∧ r₂.1.actRef = r₂.1.actPf :=
          ⟨hst12, hup12, hga1, hb1, hb2⟩
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc1)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn hc2)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn hcond'))]
        rw [star_mul, star_mul, star_prod, Finset.prod_mul_distrib,
          ← star_inv_sqrt2_pow_mul r₀, ← star_inv_sqrt2_pow_mul q]
        ring
      · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hcond hn))]
        by_cases hc1 : { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
              { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            r₁.2 = r₁.2 ∧ r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf
        · have hnc2 : ¬ ({ r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
                { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
              r₁.2 = r₂.2 ∧ r₂.1.goodAcc = true ∧ r₂.1.actRef = r₂.1.actPf) :=
            fun hc2 => hcond ⟨hc2.1, hc2.2.1, hc1.2.2.1, hc1.2.2.2, hc2.2.2.2⟩
          rw [ite_eq_right_iff.mpr (fun hn => False.elim (hnc2 hn)), mul_zero, mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hc1 hn)), mul_zero, star_zero, zero_mul]
    exact hcollapse_out
  rw [hstep1]
  rw [← Equiv.sum_comp (bitVecEquivFin r₀).symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let b₁ : QubitBasis r₀ := (bitVecEquivFin r₀).symm r
  have hb₁_r : bitVecEquivFin r₀ b₁ = r := (bitVecEquivFin r₀).apply_symm_apply r
  let S_r := Results.PerfectCompletenessQPCP.pathOfValidDummy (d r) (hd r)
  let slot_r := Results.PerfectCompletenessQPCP.selRoundSlotOf 0 V.hML d hd r
  have hcollapse_b₂ : ∀ tr₁ : Fin T → QubitBasis W_d,
      (∑ b₂ : QubitBasis r₀, ∑ tr₂ : Fin T → QubitBasis W_d,
        let r₁ := routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁
        let r₂ := routedStatePure V.hML d hd (prepMwWork b₂ tr₂) u₂
        if { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
              { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            r₁.2 = r₂.2 ∧
            r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf ∧ r₂.1.actRef = r₂.1.actPf then
          (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
            ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
              (∏ t : Fin T, star (fullDummyAmp V (tr₁ t)) * fullDummyAmp V (tr₂ t)))
        else 0) =
      ∑ tr₂ : Fin T → QubitBasis W_d,
        let r₁ := routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁
        let r₂ := routedStatePure V.hML d hd (prepMwWork b₁ tr₂) u₂
        if { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
              { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
            r₁.2 = r₂.2 ∧
            r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf ∧ r₂.1.actRef = r₂.1.actPf then
          (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
            ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
              (∏ t : Fin T, star (fullDummyAmp V (tr₁ t)) * fullDummyAmp V (tr₂ t)))
        else 0 := by
    intro tr₁
    refine Finset.sum_eq_single b₁ (fun b₂ _ hne => Finset.sum_eq_zero fun tr₂ _ => ?_) (by simp)
    refine ite_eq_right_iff.mpr fun hc => False.elim (hne ?_)
    have hidx := congrArg MWWorkStruct.idx hc.1
    simpa [routedStatePure, prepMwWork] using hidx.symm
  change (∑ tr₁ : Fin T → QubitBasis W_d,
      ∑ b₂ : QubitBasis r₀, ∑ tr₂ : Fin T → QubitBasis W_d, _) = _
  rw [Finset.sum_congr rfl fun tr₁ _ => hcollapse_b₂ tr₁]
  have hup_eq_iff : ∀ (tr₁ tr₂ : Fin T → QubitBasis W_d),
      (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).2 =
        (routedStatePure V.hML d hd (prepMwWork b₁ tr₂) u₂).2 ↔
      (∀ a : Fin q', (∀ s : Fin q, slot_r s ≠ a) → u₁ a = u₂ a) := by
    intro tr₁ tr₂
    dsimp only [routedStatePure, prepMwWork]
    simp only [hb₁_r]
    change (runRouteProofPure slot_r (zeroQubits q, u₁)).2 =
      (runRouteProofPure slot_r (zeroQubits q, u₂)).2 ↔ _
    rw [runRouteProofPure_zero, runRouteProofPure_zero]
    dsimp only
    constructor
    · intro h a ha
      have ha' : ¬ ∃ s : Fin q, slot_r s = a := fun ⟨s, hs⟩ => ha s hs
      have h1 := congrFun h a
      simpa [ha'] using h1
    · intro h; funext a
      by_cases hex : ∃ s : Fin q, slot_r s = a
      · simp [hex]
      · simp only [hex, ↓reduceIte]
        push Not at hex
        exact h a hex
  by_cases hcompl : ∀ a : Fin q', (∀ s : Fin q, slot_r s ≠ a) → u₁ a = u₂ a
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hcompl))]
    have hrouted_noHit : ∀ (tr : Fin T → QubitBasis W_d) (u : QubitBasis q'),
        (¬ ∃ t_star : Fin T, FirstHitAt L S_r tr t_star) →
        (routedStatePure V.hML d hd (prepMwWork b₁ tr) u).1.goodAcc = false := by
      intro tr u hno
      have hno_hit : ∀ t : Fin T,
          (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 ≠
            Results.PerfectCompletenessQPCP.encodePathBits L S_r := by
        intro t hhit
        exact hno (exists_firstHitAt_of_exists_hit S_r tr ⟨t, hhit⟩)
      dsimp only [routedStatePure, prepMwWork]
      simp only [hb₁_r, Bool.xor_false]
      have hfh0 : ∀ t : Fin T,
          decide (decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 =
              Results.PerfectCompletenessQPCP.encodePathBits L S_r) = true ∧
            ∀ i : Fin T, i.val < t.val →
              decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (tr i)).1 =
                Results.PerfectCompletenessQPCP.encodePathBits L S_r) = false) = false := by
        intro t
        exact decide_eq_false (fun hc => hno_hit t (of_decide_eq_true hc.1))
      rw [runSelectTrialRefPure_noHit hfh0]
    have hrouted_hit : ∀ (tr : Fin T → QubitBasis W_d) (u : QubitBasis q') (t_star : Fin T),
        FirstHitAt L S_r tr t_star →
        routedStatePure V.hML d hd (prepMwWork b₁ tr) u =
          ({ idx := b₁
             trials := fun t' => if t' = t_star then setEnvDummy (tr t_star) (zeroQubits q) else tr t'
             pathHit := fun t => decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 =
               Results.PerfectCompletenessQPCP.encodePathBits L S_r)
             firstHit := fun t => decide (t = t_star)
             goodAcc := (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.1.2.1
             actRef := (Results.PerfectCompletenessQPCP.decodeDummyWires (tr t_star)).2.2.2
             actPf := fun s => u (slot_r s) },
           fun a => if ∃ s : Fin q, slot_r s = a then false else u a) := by
      intro tr u t_star hfh_star
      dsimp only [routedStatePure, prepMwWork]
      simp only [hb₁_r, Bool.xor_false]
      have hfh_eq : ∀ t : Fin T,
          decide (decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 =
              Results.PerfectCompletenessQPCP.encodePathBits L S_r) = true ∧
            ∀ i : Fin T, i.val < t.val →
              decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (tr i)).1 =
                Results.PerfectCompletenessQPCP.encodePathBits L S_r) = false) =
          decide (t = t_star) := by
        intro t
        by_cases ht : t = t_star
        · subst ht
          simp only [decide_true]
          refine decide_eq_true ⟨decide_eq_true hfh_star.1, fun i hilt => ?_⟩
          exact decide_eq_false (hfh_star.2 i hilt)
        · rw [decide_eq_false ht]
          refine decide_eq_false fun hc => ht ?_
          have hfh_t : FirstHitAt L S_r tr t :=
            ⟨of_decide_eq_true hc.1, fun i hilt => of_decide_eq_false (hc.2 i hilt)⟩
          exact firstHitAt_unique hfh_t hfh_star
      rw [runSelectTrialRefPure_single hfh_eq, runRouteProofPure_zero]
      have hfh_fun :
          (fun t : Fin T =>
            decide (decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 =
                Results.PerfectCompletenessQPCP.encodePathBits L S_r) = true ∧
              ∀ i : Fin T, i.val < t.val →
                decide ((Results.PerfectCompletenessQPCP.decodeDummyWires (tr i)).1 =
                  Results.PerfectCompletenessQPCP.encodePathBits L S_r) = false)) =
          (fun t : Fin T => decide (t = t_star)) := funext hfh_eq
      dsimp only [S_r, slot_r] at hfh_fun ⊢
      simp only [Bool.xor_false, hfh_fun]
    have hpart_tstar : ∀ tr₁ : Fin T → QubitBasis W_d,
        (∑ tr₂ : Fin T → QubitBasis W_d,
          let r₁ := routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁
          let r₂ := routedStatePure V.hML d hd (prepMwWork b₁ tr₂) u₂
          if { r₁.1 with actRef := zeroQubits q, actPf := zeroQubits q } =
                { r₂.1 with actRef := zeroQubits q, actPf := zeroQubits q } ∧
              r₁.2 = r₂.2 ∧
              r₁.1.goodAcc = true ∧ r₁.1.actRef = r₁.1.actPf ∧ r₂.1.actRef = r₂.1.actPf then
            (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                (∏ t : Fin T, star (fullDummyAmp V (tr₁ t)) * fullDummyAmp V (tr₂ t)))
          else 0) =
        ∑ t_star : Fin T,
          if FirstHitAt L S_r tr₁ t_star ∧
             (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.1.2.1 = true ∧
             (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.2.2 =
               (fun s => u₁ (slot_r s)) then
            (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                (∏ t : Fin T,
                  star (fullDummyAmp V (tr₁ t)) *
                    fullDummyAmp V
                      (if t = t_star then setEnvDummy (tr₁ t_star) (fun s => u₂ (slot_r s))
                       else tr₁ t)))
          else 0 := by
      intro tr₁
      by_cases hex_t : ∃ t_star : Fin T, FirstHitAt L S_r tr₁ t_star
      · rcases hex_t with ⟨t_star, hfh₁⟩
        rw [Finset.sum_eq_single t_star
          (fun t' _ hne => ite_eq_right_iff.mpr fun hc =>
            False.elim (hne (firstHitAt_unique hc.1 hfh₁)))
          (by simp)]
        have hr₁ := hrouted_hit tr₁ u₁ t_star hfh₁
        let tr₂_star : Fin T → QubitBasis W_d :=
          fun t => if t = t_star then setEnvDummy (tr₁ t_star) (fun s => u₂ (slot_r s)) else tr₁ t
        rw [Finset.sum_eq_single tr₂_star
          (fun tr₂ _ hne => by
            refine ite_eq_right_iff.mpr fun hc => False.elim (hne ?_)
            have hex₂ : ∃ t₂ : Fin T, FirstHitAt L S_r tr₂ t₂ := by
              by_contra hno₂
              have hga₂ : (routedStatePure V.hML d hd (prepMwWork b₁ tr₂) u₂).1.goodAcc = false :=
                hrouted_noHit tr₂ u₂ hno₂
              have hga_eq := congrArg MWWorkStruct.goodAcc hc.1
              dsimp at hga_eq
              have := (hc.2.2.1.symm.trans hga_eq).trans hga₂
              exact Bool.noConfusion this
            rcases hex₂ with ⟨t₂, hfh₂⟩
            have hr₂ := hrouted_hit tr₂ u₂ t₂ hfh₂
            have hfh_field := congrArg MWWorkStruct.firstHit hc.1
            rw [hr₁, hr₂] at hfh_field
            dsimp at hfh_field
            have ht₂_eq : t₂ = t_star := by
              have := congrFun hfh_field t₂
              simpa using this
            subst ht₂_eq
            have htr_field := congrArg MWWorkStruct.trials hc.1
            rw [hr₁, hr₂] at htr_field
            dsimp at htr_field
            have har₂ := hc.2.2.2.2
            rw [hr₂] at har₂
            dsimp at har₂
            funext t
            by_cases ht : t = t₂
            · subst ht
              dsimp [tr₂_star]
              simp only [↓reduceIte]
              have h0 := congrFun htr_field t
              simp only [↓reduceIte] at h0
              apply (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).symm.injective
              change Results.PerfectCompletenessQPCP.decodeDummyWires (tr₂ t) =
                Results.PerfectCompletenessQPCP.decodeDummyWires (setEnvDummy (tr₁ t) (fun s => u₂ (slot_r s)))
              have hd0 := congrArg Results.PerfectCompletenessQPCP.decodeDummyWires h0
              rw [decodeDummyWires_setEnvDummy, decodeDummyWires_setEnvDummy] at hd0
              rw [decodeDummyWires_setEnvDummy]
              refine Prod.ext (congrArg Prod.fst hd0).symm
                (Prod.ext (congrArg (fun p => p.2.1) hd0).symm
                  (Prod.ext (congrArg (fun p => p.2.2.1) hd0).symm har₂))
            · have h0 := congrFun htr_field t
              simpa [tr₂_star, ht] using h0.symm)
          (by simp)]
        have hfh₂ : FirstHitAt L S_r tr₂_star t_star := by
          refine ⟨?_, fun i hilt => ?_⟩
          · dsimp [tr₂_star]; simp [decodeDummyWires_setEnvDummy, hfh₁.1]
          · have hne_i : i ≠ t_star := fun h => by subst h; omega
            dsimp [tr₂_star]; simp [hne_i, hfh₁.2 i hilt]
        have hr₂ := hrouted_hit tr₂_star u₂ t_star hfh₂
        have hup12 : (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).2 =
            (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).2 :=
          (hup_eq_iff tr₁ tr₂_star).mpr hcompl
        have hst12 :
            { (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).1 with
                actRef := zeroQubits q, actPf := zeroQubits q } =
            { (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).1 with
                actRef := zeroQubits q, actPf := zeroQubits q } := by
          rw [hr₁, hr₂]
          dsimp only
          congr 1
          · funext t'
            by_cases ht' : t' = t_star
            · subst ht'
              dsimp [tr₂_star]; simp only [↓reduceIte]
              apply (Results.PerfectCompletenessQPCP.dummyWiresEquiv q w L).symm.injective
              change Results.PerfectCompletenessQPCP.decodeDummyWires (setEnvDummy (tr₁ t') (zeroQubits q)) =
                Results.PerfectCompletenessQPCP.decodeDummyWires
                  (setEnvDummy (setEnvDummy (tr₁ t') (fun s => u₂ (slot_r s))) (zeroQubits q))
              simp [decodeDummyWires_setEnvDummy]
            · dsimp [tr₂_star]; simp [ht']
          · funext t
            by_cases ht : t = t_star
            · subst ht; dsimp [tr₂_star]; simp [decodeDummyWires_setEnvDummy]
            · dsimp [tr₂_star]; simp [ht]
          · dsimp [tr₂_star]; simp [decodeDummyWires_setEnvDummy]
        have hb₂ : (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).1.actRef =
            (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).1.actPf := by
          rw [hr₂]; dsimp [tr₂_star]; simp [decodeDummyWires_setEnvDummy]
        by_cases h3 : (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.1.2.1 = true ∧
            (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.2.2 =
              (fun s => u₁ (slot_r s))
        · have hL :
              { (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).1 with
                  actRef := zeroQubits q, actPf := zeroQubits q } =
                { (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).1 with
                    actRef := zeroQubits q, actPf := zeroQubits q } ∧
              (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).2 =
                (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).2 ∧
              (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).1.goodAcc = true ∧
              (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).1.actRef =
                (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).1.actPf ∧
              (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).1.actRef =
                (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).1.actPf := by
            refine ⟨hst12, hup12, ?_, ?_, hb₂⟩
            · rw [hr₁]; exact h3.1
            · rw [hr₁]; exact h3.2
          have hR : FirstHitAt L S_r tr₁ t_star ∧
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.1.2.1 = true ∧
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.2.2 =
                (fun s => u₁ (slot_r s)) := ⟨hfh₁, h3.1, h3.2⟩
          dsimp only
          rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hL)),
              ite_eq_left_iff.mpr (fun hn => False.elim (hn hR))]
        · have hnL :
              ¬ ({ (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).1 with
                    actRef := zeroQubits q, actPf := zeroQubits q } =
                  { (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).1 with
                      actRef := zeroQubits q, actPf := zeroQubits q } ∧
                (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).2 =
                  (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).2 ∧
                (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).1.goodAcc = true ∧
                (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).1.actRef =
                  (routedStatePure V.hML d hd (prepMwWork b₁ tr₁) u₁).1.actPf ∧
                (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).1.actRef =
                  (routedStatePure V.hML d hd (prepMwWork b₁ tr₂_star) u₂).1.actPf) := by
            intro hL
            apply h3
            have hga := hL.2.2.1; have har := hL.2.2.2.1
            rw [hr₁] at hga har
            exact ⟨hga, har⟩
          have hnR : ¬ (FirstHitAt L S_r tr₁ t_star ∧
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.1.2.1 = true ∧
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.2.2 =
                (fun s => u₁ (slot_r s))) := fun hR => h3 ⟨hR.2.1, hR.2.2⟩
          dsimp only
          rw [ite_eq_right_iff.mpr (fun hn => False.elim (hnL hn)),
              ite_eq_right_iff.mpr (fun hn => False.elim (hnR hn))]
      · have hga_false := hrouted_noHit tr₁ u₁ hex_t
        rw [Finset.sum_eq_zero fun tr₂ _ => by
          dsimp only
          exact ite_eq_right_iff.mpr fun hc => Bool.noConfusion (hga_false.symm.trans hc.2.2.1)]
        symm
        exact Finset.sum_eq_zero fun t_star _ =>
          ite_eq_right_iff.mpr fun hc => False.elim (hex_t ⟨t_star, hc.1⟩)
    rw [Finset.sum_congr rfl fun tr₁ _ => hpart_tstar tr₁]
    rw [Finset.sum_comm]
    have hpull : ∀ t_star : Fin T,
        (∑ tr₁ : Fin T → QubitBasis W_d,
          if FirstHitAt L S_r tr₁ t_star ∧
             (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.1.2.1 = true ∧
             (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.2.2 =
               (fun s => u₁ (slot_r s)) then
            (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                (∏ t : Fin T,
                  star (fullDummyAmp V (tr₁ t)) *
                    fullDummyAmp V
                      (if t = t_star then setEnvDummy (tr₁ t_star) (fun s => u₂ (slot_r s))
                       else tr₁ t)))
          else 0) =
        (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
          ((((1 - Results.PerfectCompletenessQPCP.dummyPathProb V S_r : ℝ) : ℂ) ^ t_star.val) *
            ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                ((locAcceptOp V S_r)ᴴ * locAcceptOp V S_r)
                  (fun s => u₁ (slot_r s)) (fun s => u₂ (slot_r s))))) := by
      intro t_star
      have hfactor : ∀ tr₁ : Fin T → QubitBasis W_d,
          (if FirstHitAt L S_r tr₁ t_star ∧
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.1.2.1 = true ∧
              (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.2.2 =
                (fun s => u₁ (slot_r s)) then
            (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                (∏ t : Fin T,
                  star (fullDummyAmp V (tr₁ t)) *
                    fullDummyAmp V
                      (if t = t_star then setEnvDummy (tr₁ t_star) (fun s => u₂ (slot_r s))
                       else tr₁ t)))
           else 0) =
          ((((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ q : ℝ) : ℂ)) *
            (if FirstHitAt L S_r tr₁ t_star ∧
                (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.1.2.1 = true ∧
                (Results.PerfectCompletenessQPCP.decodeDummyWires (tr₁ t_star)).2.2.2 =
                  (fun s => u₁ (slot_r s)) then
              (∏ t : Fin T,
                star (fullDummyAmp V (tr₁ t)) *
                  fullDummyAmp V
                    (if t = t_star then setEnvDummy (tr₁ t_star) (fun s => u₂ (slot_r s))
                     else tr₁ t))
             else 0) := by
        intro tr₁
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun tr₁ _ => hfactor tr₁, ← Finset.mul_sum,
        sum_trials_at_firstHit_eq V S_r t_star (fun s => u₁ (slot_r s)) (fun s => u₂ (slot_r s))]
      ring
    rw [Finset.sum_congr rfl fun t_star _ => hpull t_star, ← Finset.mul_sum, ← Finset.sum_mul]
  · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hcompl hn)), mul_zero]
    refine Finset.sum_eq_zero fun tr₁ _ => Finset.sum_eq_zero fun tr₂ _ => ?_
    dsimp only
    exact ite_eq_right_iff.mpr fun hc => False.elim (hcompl ((hup_eq_iff tr₁ tr₂).mp hc.2.1))
/-- **Full `M`-Qubit Single-Step Teleportation Identity**:
lifting `mwP1Sub` along `J = selQueryTupleOf 0 V.hML d hd` yields the exact truncated empirical
Hamiltonian `empHam (2 ^ r₀) (fun ω => 2^{-q} • (1 - (1 - p ω)^T) • scaledPathEffect D ω) S`. -/
theorem effOp_mwP1M_eq_empHam {q : ℕ} (r₀ T N_half : ℕ)
    (D : GateAdaptiveVerifier q)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q D.w D.L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome D.M (d r)) :
    let V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier D.M q D.w D.L := (toPCGateAdaptive D).toVerifier
    let W_wk := mwWorkWidth q D.w D.L r₀ T
    let J := Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d hd
    let P₁_M := Results.PerfectCompletenessQPCP.embedLocalOp J (mwP1Sub r₀ T N_half V d)
    let V₀_M := ancillaInitEmbed (ι := QubitBasis D.M) (zeroQubits W_wk)
    let p := Results.PerfectCompletenessQPCP.dummyPathProb V
    let S : Fin (2 ^ r₀) → (Fin q ↪ Fin D.M) :=
      fun r => Results.PerfectCompletenessQPCP.pathOfValidDummy (d r) (hd r)
    V₀_Mᴴ * P₁_M * V₀_M =
      empHam (2 ^ r₀)
        (fun ω => ((((2 : ℝ) ^ q)⁻¹ : ℝ) : ℂ) •
          ((((1 - (1 - p ω) ^ T : ℝ)) : ℂ) • scaledPathEffect D ω))
        S := by
  classical
  intro V W_wk J P₁_M V₀_M p S
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀)
  ext x y
  rw [embedLocalOp_effOp J (zeroQubits W_wk) (mwP1Sub r₀ T N_half V d) x y,
    effOp_mwP1Sub_eq V d hd (fun a => x (J a)) (fun a => y (J a))]
  unfold empHam
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hr0_inv : (((1 / 2 : ℝ) ^ r₀ : ℝ) : ℂ) = (((2 ^ r₀ : ℕ) : ℂ)⁻¹) := by
    rw [one_div_pow, one_div, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Nat.cast_pow, Nat.cast_ofNat]
  by_cases hJ_compl : ∀ j : Fin D.M, (∀ a : Fin q', J a ≠ j) → x j = y j
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hJ_compl)), hr0_inv]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    let slot_r := Results.PerfectCompletenessQPCP.selRoundSlotOf 0 V.hML d hd r
    have hcomp_r : ∀ s : Fin q, J (slot_r s) = S r s :=
      Results.PerfectCompletenessQPCP.selQueryTupleOf_comp_roundSlot 0 V.hML d hd r
    have hS_compl_iff :
        (∀ a : Fin q', (∀ s : Fin q, slot_r s ≠ a) → x (J a) = y (J a)) ↔
        (∀ j : Fin D.M, (∀ s : Fin q, S r s ≠ j) → x j = y j) := by
      constructor
      · intro h j hj
        by_cases hja : ∃ a : Fin q', J a = j
        · rcases hja with ⟨a, rfl⟩
          exact h a fun s hs => hj s ((hcomp_r s).symm.trans (congrArg J hs))
        · push Not at hja
          exact hJ_compl j hja
      · intro h a ha
        exact h (J a) fun s hs => ha s (J.injective ((hcomp_r s).trans hs))
    have hgram_Sr :
        ((adaptiveOutcomeOp D (S r) true)ᴴ * adaptiveOutcomeOp D (S r) true) x y =
          if ∀ j : Fin D.M, (∀ s : Fin q, S r s ≠ j) → x j = y j then
            ((locAcceptOp V (S r))ᴴ * locAcceptOp V (S r))
              (fun s => x (S r s)) (fun s => y (S r s))
          else 0 := by
      obtain ⟨⟨ux, vx⟩, hx⟩ := (Results.PerfectCompletenessQPCP.splitWiresEquiv (S r)).surjective x
      obtain ⟨⟨uy, vy⟩, hy⟩ := (Results.PerfectCompletenessQPCP.splitWiresEquiv (S r)).surjective y
      change Results.PerfectCompletenessQPCP.mergeWires (S r) ux vx = x at hx
      change Results.PerfectCompletenessQPCP.mergeWires (S r) uy vy = y at hy
      rw [← hx, ← hy, adaptiveOutcomeOp_gram_merge D (S r) ux uy vx vy]
      have hux : (fun s : Fin q => (Results.PerfectCompletenessQPCP.mergeWires (S r) ux vx) (S r s)) = ux :=
        funext fun s => Results.PerfectCompletenessQPCP.mergeWires_wires (S r) ux vx s
      have huy : (fun s : Fin q => (Results.PerfectCompletenessQPCP.mergeWires (S r) uy vy) (S r s)) = uy :=
        funext fun s => Results.PerfectCompletenessQPCP.mergeWires_wires (S r) uy vy s
      have hv_iff :
          (vx = vy) ↔
          (∀ j : Fin D.M, (∀ s : Fin q, S r s ≠ j) →
            Results.PerfectCompletenessQPCP.mergeWires (S r) ux vx j =
              Results.PerfectCompletenessQPCP.mergeWires (S r) uy vy j) := by
        constructor
        · intro hv j hj
          rw [Results.PerfectCompletenessQPCP.mergeWires_compl (S r) ux vx ⟨j, hj⟩,
            Results.PerfectCompletenessQPCP.mergeWires_compl (S r) uy vy ⟨j, hj⟩, hv]
        · intro h; funext c
          have hc := h c.1 c.2
          rwa [Results.PerfectCompletenessQPCP.mergeWires_compl (S r) ux vx c,
            Results.PerfectCompletenessQPCP.mergeWires_compl (S r) uy vy c] at hc
      rw [hux, huy]
      by_cases hv : vx = vy
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hv)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn (hv_iff.mp hv)))]
        rfl
      · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hv hn)),
            ite_eq_right_iff.mpr (fun hn => False.elim (hv (hv_iff.mpr hn)))]
    have hread_x : (fun s : Fin q => x (J (slot_r s))) = (fun s : Fin q => x (S r s)) :=
      funext fun s => congrArg x (hcomp_r s)
    have hread_y : (fun s : Fin q => y (J (slot_r s))) = (fun s : Fin q => y (S r s)) :=
      funext fun s => congrArg y (hcomp_r s)
    rw [hread_x, hread_y]
    have hscaled_def :
        scaledPathEffect D (S r) x y =
          if p (S r) = 0 then 0
          else ((((2 : ℝ) ^ q * p (S r))⁻¹ : ℝ) : ℂ) *
            ((adaptiveOutcomeOp D (S r) true)ᴴ * adaptiveOutcomeOp D (S r) true) x y := by
      unfold scaledPathEffect
      change (if p (S r) = 0 then (0 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)
        else ((((2 : ℝ) ^ q * p (S r))⁻¹ : ℝ) : ℂ) •
          ((adaptiveOutcomeOp D (S r) true)ᴴ * adaptiveOutcomeOp D (S r) true)) x y = _
      by_cases hz : p (S r) = 0 <;> simp [hz]
    rw [hscaled_def]
    by_cases hp0 : p (S r) = 0
    · have hA0 := adaptiveOutcomeOp_eq_zero_of_dummyPathProb_zero D (S r) hp0
      have hloc0 : ((locAcceptOp V (S r))ᴴ * locAcceptOp V (S r))
          (fun s => x (S r s)) (fun s => y (S r s)) = 0 := by
        have hg := adaptiveOutcomeOp_gram_merge D (S r)
          (fun s => x (S r s)) (fun s => y (S r s)) (fun _ => false) (fun _ => false)
        rw [hA0] at hg
        have hg' : (0 : ℂ) =
            ((locAcceptOp (toPCGateAdaptive D).toVerifier (S r))ᴴ *
              locAcceptOp (toPCGateAdaptive D).toVerifier (S r))
              (fun s => x (S r s)) (fun s => y (S r s)) := by
          simpa using hg
        exact hg'.symm
      change (if ∀ a : Fin q', (∀ s : Fin q, slot_r s ≠ a) → x (J a) = y (J a) then
          (∑ t_star : Fin T, (((1 - p (S r) : ℝ) : ℂ) ^ t_star.val)) *
            ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                ((locAcceptOp V (S r))ᴴ * locAcceptOp V (S r))
                  (fun s => x (S r s)) (fun s => y (S r s))))
        else 0) = _
      rw [hloc0, ite_eq_left_iff.mpr (fun hn => False.elim (hn hp0)),
        mul_zero, mul_zero, mul_zero, mul_zero, mul_zero]
      split_ifs <;> rfl
    · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hp0 hn)), hgram_Sr]
      change (if ∀ a : Fin q', (∀ s : Fin q, slot_r s ≠ a) → x (J a) = y (J a) then
          (∑ t_star : Fin T, (((1 - p (S r) : ℝ) : ℂ) ^ t_star.val)) *
            ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                ((locAcceptOp V (S r))ᴴ * locAcceptOp V (S r))
                  (fun s => x (S r s)) (fun s => y (S r s))))
        else 0) = _
      by_cases hSc : ∀ j : Fin D.M, (∀ s : Fin q, S r s ≠ j) → x j = y j
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn (hS_compl_iff.mpr hSc))),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn hSc))]
        have hgeom : (∑ t_star : Fin T, (1 - p (S r)) ^ t_star.val) =
            (1 - (1 - p (S r)) ^ T) * (p (S r))⁻¹ := by
          calc (∑ t_star : Fin T, (1 - p (S r)) ^ t_star.val)
              = ((∑ t_star : Fin T, (1 - p (S r)) ^ t_star.val) * p (S r)) * (p (S r))⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hp0, mul_one]
            _ = (1 - (1 - p (S r)) ^ T) * (p (S r))⁻¹ := by
                  rw [geom_sum_one_sub_mul]
        have hsum_cast :
            (∑ t_star : Fin T, (((1 - p (S r) : ℝ) : ℂ) ^ t_star.val)) =
              ((((1 - (1 - p (S r)) ^ T) * (p (S r))⁻¹ : ℝ)) : ℂ) := by
          rw [← hgeom, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun t_star _ => ?_
          rw [Complex.ofReal_pow]
        rw [hsum_cast]
        have hscalar :
            ((((1 - (1 - p (S r)) ^ T) * (p (S r))⁻¹ : ℝ)) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ q : ℝ) : ℂ)) =
            ((((2 : ℝ) ^ q)⁻¹ : ℝ) : ℂ) *
              ((((1 - (1 - p (S r)) ^ T : ℝ)) : ℂ) *
                (((((2 : ℝ) ^ q * p (S r))⁻¹ : ℝ)) : ℂ)) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          rw [one_div_pow, mul_inv]
          ring
        calc ((((1 - (1 - p (S r)) ^ T) * (p (S r))⁻¹ : ℝ)) : ℂ) *
              ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) *
                  ((locAcceptOp V (S r))ᴴ * locAcceptOp V (S r))
                    (fun s => x (S r s)) (fun s => y (S r s))))
            = (((((1 - (1 - p (S r)) ^ T) * (p (S r))⁻¹ : ℝ)) : ℂ) *
                ((((1 / 2 : ℝ) ^ q : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ q : ℝ) : ℂ))) *
              ((locAcceptOp V (S r))ᴴ * locAcceptOp V (S r))
                (fun s => x (S r s)) (fun s => y (S r s)) := by ring
          _ = _ := by rw [hscalar]; ring
      · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hSc (hS_compl_iff.mp hn))),
            ite_eq_right_iff.mpr (fun hn => False.elim (hSc hn)), mul_zero, mul_zero, mul_zero]
  · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hJ_compl hn))]
    symm
    suffices hsum0 :
        (∑ r : Fin (2 ^ r₀),
          ((((2 : ℝ) ^ q)⁻¹ : ℝ) : ℂ) *
            ((((1 - (1 - p (S r)) ^ T : ℝ)) : ℂ) *
              scaledPathEffect D (S r) x y)) = 0 by
      rw [hsum0, mul_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hnot_Sr : ¬ (∀ j : Fin D.M, (∀ s : Fin q, S r s ≠ j) → x j = y j) := by
      intro hSr
      apply hJ_compl
      intro j hj
      exact hSr j fun s hs =>
        hj (Results.PerfectCompletenessQPCP.selRoundSlotOf 0 V.hML d hd r s)
          ((Results.PerfectCompletenessQPCP.selQueryTupleOf_comp_roundSlot 0 V.hML d hd r s).trans hs)
    have hA0 : ((adaptiveOutcomeOp D (S r) true)ᴴ * adaptiveOutcomeOp D (S r) true) x y = 0 := by
      obtain ⟨⟨ux, vx⟩, hx⟩ := (Results.PerfectCompletenessQPCP.splitWiresEquiv (S r)).surjective x
      obtain ⟨⟨uy, vy⟩, hy⟩ := (Results.PerfectCompletenessQPCP.splitWiresEquiv (S r)).surjective y
      change Results.PerfectCompletenessQPCP.mergeWires (S r) ux vx = x at hx
      change Results.PerfectCompletenessQPCP.mergeWires (S r) uy vy = y at hy
      have hne_v : vx ≠ vy := by
        intro hv
        apply hnot_Sr
        intro j hj
        rw [← hx, ← hy,
          Results.PerfectCompletenessQPCP.mergeWires_compl (S r) ux vx ⟨j, hj⟩,
          Results.PerfectCompletenessQPCP.mergeWires_compl (S r) uy vy ⟨j, hj⟩, hv]
      rw [← hx, ← hy, adaptiveOutcomeOp_gram_merge D (S r) ux uy vx vy]
      exact ite_eq_right_iff.mpr fun hv => False.elim (hne_v hv)
    change ((((2 : ℝ) ^ q)⁻¹ : ℝ) : ℂ) *
        ((((1 - (1 - p (S r)) ^ T : ℝ)) : ℂ) *
          (if p (S r) = 0 then (0 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)
           else ((((2 : ℝ) ^ q * p (S r))⁻¹ : ℝ) : ℂ) •
             ((adaptiveOutcomeOp D (S r) true)ᴴ * adaptiveOutcomeOp D (S r) true)) x y) = 0
    by_cases hp0 : p (S r) = 0 <;> simp [hp0, hA0]

end SingleStepTeleport


/-! ## 5. Multi-Step Deferred Marriott–Watrous Filter and Main Strong Error Reduction Theorem -/

section MultiStepFilterAndMain

/-- Zero-padded `m`-bit measurement record representing an `s`-step prefix `rec : Fin s → Bool`
(`s ≤ m`). -/
def embMeasPrefix (m s : ℕ) (_hs : s ≤ m) (rec : Fin s → Bool) : Fin m → Bool :=
  fun i => if h : i.val < s then rec ⟨i.val, h⟩ else false

lemma embMeasPrefix_zero (m : ℕ) (rec : Fin 0 → Bool) :
    embMeasPrefix m 0 (Nat.zero_le m) rec = fun _ => false := by
  funext i; simp [embMeasPrefix]

lemma embMeasPrefix_full (m : ℕ) (rec : Fin m → Bool) :
    embMeasPrefix m m (le_refl m) rec = rec := by
  funext i; simp [embMeasPrefix, i.isLt]

lemma embMeasPrefix_at_step {m s : ℕ} (hs1 : s + 1 ≤ m) (rec : Fin s → Bool) :
    embMeasPrefix m s (Nat.le_of_succ_le hs1) rec ⟨s, hs1⟩ = false := by
  simp [embMeasPrefix]

lemma updateWire_embMeasPrefix {m s : ℕ} (hs1 : s + 1 ≤ m) (rec : Fin (s + 1) → Bool) :
    updateWire (embMeasPrefix m s (Nat.le_of_succ_le hs1) (fun i => rec i.castSucc))
      ⟨s, hs1⟩ (rec (Fin.last s)) =
      embMeasPrefix m (s + 1) hs1 rec := by
  funext j
  unfold updateWire embMeasPrefix
  by_cases hj : j = ⟨s, hs1⟩
  · subst hj
    have hnlt : ¬ (s < s) := Nat.lt_irrefl s
    have hlt1 : s < s + 1 := Nat.lt_succ_self s
    simp only [↓reduceIte, hlt1, ↓reduceDIte]
    rfl
  · have hne_val : j.val ≠ s := fun hv => hj (Fin.ext hv)
    simp only [hj, ↓reduceIte]
    by_cases hlt1 : j.val < s + 1
    · have hlt0 : j.val < s := by omega
      simp only [hlt0, hlt1, ↓reduceDIte]
      rfl
    · have hnlt0 : ¬ (j.val < s) := by omega
      simp only [hnlt0, hlt1, ↓reduceDIte]

lemma embStep_embMeasPrefix_inj {M q w L r₀ T N_half s : ℕ} (hs : s ≤ 2 * N_half)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    {rec₁ rec₂ : Fin s → Bool}
    {p₁ p₂ : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))}
    (h : embStep d (embMeasPrefix (2 * N_half) s hs rec₁) p₁ =
         embStep d (embMeasPrefix (2 * N_half) s hs rec₂) p₂) :
    rec₁ = rec₂ ∧ p₁ = p₂ := by
  have hrec : rec₁ = rec₂ := by
    funext i
    let step_i : Fin (2 * N_half) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩
    have hi := congrFun h (mwMeasWire M q w L r₀ T N_half step_i)
    rw [embStep_apply, mkStrongVerState_mwMeas, embStep_apply, mkStrongVerState_mwMeas] at hi
    simpa [embMeasPrefix, step_i, i.isLt] using hi
  subst hrec
  exact ⟨rfl, (embStep d _).injective h⟩

lemma updateWire_embStep_mwMeas {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    (step : Fin (2 * N_half)) (b : Bool) :
    Results.PerfectCompletenessQPCP.updateWire (embStep d meas p)
        (mwMeasWire M q w L r₀ T N_half step) b =
      embStep d (updateWire meas step b) p := by
  funext z
  unfold Results.PerfectCompletenessQPCP.updateWire updateWire
  by_cases hz : z = mwMeasWire M q w L r₀ T N_half step
  · subst hz
    simp [embStep_apply, mkStrongVerState_mwMeas]
  · simp only [hz, ↓reduceIte, embStep_apply]
    unfold mkStrongVerState; dsimp only
    by_cases h0 : z.val < baseSelWires M q w L r₀
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : z.val < offCleanScr M q w L r₀ T
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : z.val < offMwDeferred M q w L r₀ T
        · simp only [h2, ↓reduceDIte]
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : z.val < offMwStay M q w L r₀ T N_half
          · simp only [h3, ↓reduceDIte]
            have hne_idx : (⟨z.val - offMwDeferred M q w L r₀ T, by
                unfold offMwStay offMwMeas at h3; omega⟩ : Fin (2 * N_half)) ≠ step := by
              intro heq
              apply hz
              apply Fin.ext
              have hv := congrArg Fin.val heq
              dsimp at hv
              change z.val = offMwDeferred M q w L r₀ T + step.val
              omega
            simp only [hne_idx, ↓reduceIte]
          · simp only [h3, ↓reduceDIte]

lemma isClassicalCircuit_mwMeasGoodCopyCircuit (M q w L r₀ T N_half : ℕ)
    (step : Fin (2 * N_half)) :
    Results.PerfectCompletenessQPCP.IsClassicalCircuit
      (mwMeasGoodCopyCircuit M q w L r₀ T N_half step) := by
  unfold mwMeasGoodCopyCircuit
  dsimp only
  refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_append
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _) ?_)
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_reverse
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _))
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl

lemma isClassicalCircuit_mwMeasZeroCopyCircuit (M q w L r₀ T N_half : ℕ)
    (step : Fin (2 * N_half)) :
    Results.PerfectCompletenessQPCP.IsClassicalCircuit
      (mwMeasZeroCopyCircuit M q w L r₀ T N_half step) := by
  unfold mwMeasZeroCopyCircuit
  dsimp only
  refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_append
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _) ?_)
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_reverse
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _))
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl

lemma runClassicalCircuit_mwMeasGoodCopyCircuit_embStep {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool) (step : Fin (2 * N_half))
    (hmeas0 : meas step = false)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwMeasGoodCopyCircuit M q w L r₀ T N_half step) (embStep d meas p) =
      embStep d (updateWire meas step (isGoodWk p.1)) p := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let ms := mwMeasWire M q w L r₀ T N_half step
  let isTarg : Fin N → Prop := fun z => z = ms
  unfold mwMeasGoodCopyCircuit
  dsimp only
  set pmBell : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    Results.PerfectCompletenessQPCP.prefixMatchCircuit
      (mwActBellWire M q w L r₀ T N_half) (fun _ => false)
      (scrGoodEmb M q w L r₀ T N_half) _
  set writeMeas : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    [.toffoli (scrGoodWire M q w L r₀ T N_half (Fin.last (2 * q)))
      (mwGoodAccWire M q w L r₀ T N_half) ms _ _ _]
  have h1_end := offScrZero_end M q w L r₀ T
  have h0_end := offMwActBell_end M q w L r₀ T
  have hdisj_pm : ∀ z : Fin N, isTarg z →
      ∀ g ∈ pmBell, Results.PerfectCompletenessQPCP.stepDisjointWire g z := by
    intro z hz; subst hz
    refine Results.PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ ms
      (fun k => fin_ne_of_val_ne (by
        change offMwDeferred M q w L r₀ T + step.val ≠ offMwActBell M q w L r₀ T + k.val
        unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
          offScrCurPath offScrPrefR0 at h1_end
        unfold offCleanScr at h0_end h1_end; omega))
      (fun u => fin_ne_of_val_ne (by
        change offMwDeferred M q w L r₀ T + step.val ≠ offScrGood M q w L r₀ T + u.val
        unfold offScrZero at h1_end; omega))
  have hcopy_untouched : ∀ (u : QubitBasis N) (z : Fin N), ¬ isTarg z →
      Results.PerfectCompletenessQPCP.runClassicalCircuit writeMeas u z = u z := by
    intro u z hnz
    dsimp [writeMeas, Results.PerfectCompletenessQPCP.runClassicalCircuit,
      Results.PerfectCompletenessQPCP.runClassicalStep, Results.PerfectCompletenessQPCP.updateWire]
    exact ite_eq_right_iff.mpr fun h => False.elim (hnz h)
  have hmcu := Results.PerfectCompletenessQPCP.runClassicalCircuit_compute_multiCopy_uncompute
    pmBell writeMeas isTarg hdisj_pm hcopy_untouched (embStep d meas p)
  have hdisj_bell : ∀ (k : Fin (2 * q)) (u : Fin (2 * q + 1)),
      mwActBellWire M q w L r₀ T N_half k ≠ scrGoodEmb M q w L r₀ T N_half u :=
    fun k u => fin_ne_of_val_ne (by
      simp only [scrGoodEmb_apply, mwActBellWire, scrGoodWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath
        offScrPrefR0; omega)
  have hpm := Results.PerfectCompletenessQPCP.runClassicalCircuit_prefixMatchCircuit
    (q := q) (L := L) (w := w)
    (mwActBellWire M q w L r₀ T N_half) (fun _ => false)
    (scrGoodEmb M q w L r₀ T N_half) hdisj_bell (embStep d meas p)
    (fun s => by
      rw [scrGoodEmb_apply, embStep_apply]
      refine mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false)
        p.1 p.2 ?_ ?_
      · change offCleanScr M q w L r₀ T ≤ offScrGood M q w L r₀ T + s.val
        unfold offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
          offScrCurPath offScrPrefR0; omega
      · change offScrGood M q w L r₀ T + s.val < offMwDeferred M q w L r₀ T
        unfold offScrZero at h1_end; omega)
  let y₁ := Results.PerfectCompletenessQPCP.runClassicalCircuit pmBell (embStep d meas p)
  have hy₁_last : y₁ (scrGoodWire M q w L r₀ T N_half (Fin.last (2 * q))) =
      decide (∀ k : Fin (2 * q),
        embStep d meas p (mwActBellWire M q w L r₀ T N_half k) = false) := by
    have h2 := hpm.2 (Fin.last (2 * q))
    change y₁ (scrGoodWire M q w L r₀ T N_half (Fin.last (2 * q))) = _ at h2
    rw [h2]
    apply Bool.decide_congr
    simp [Fin.val_last, fun k : Fin (2 * q) => k.isLt]
  have hy₁_ga : y₁ (mwGoodAccWire M q w L r₀ T N_half) =
      (decodeMwWork p.1).goodAcc := by
    change Results.PerfectCompletenessQPCP.runClassicalCircuit
      (Results.PerfectCompletenessQPCP.prefixMatchCircuit (mwActBellWire M q w L r₀ T N_half)
        (fun _ => false) (scrGoodEmb M q w L r₀ T N_half) hdisj_bell)
      (embStep d meas p) (mwGoodAccWire M q w L r₀ T N_half) = _
    rw [hpm.1 (mwGoodAccWire M q w L r₀ T N_half) (fun s => fin_ne_of_val_ne (by
      rw [scrGoodEmb_apply]
      change offScrGood M q w L r₀ T + s.val ≠ offMwGoodAcc M q w L r₀ T + 0
      unfold offMwActBell at h0_end
      unfold offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
        offScrCurPath offScrPrefR0; omega))]
    have hwk : p.1 = encodeMwWork (decodeMwWork p.1) :=
      ((mwWorkEquiv q w L r₀ T).right_inv p.1).symm
    rw [mwGoodAccWire_eq_mwWorkWire, embStep_apply, mkStrongVerState_mwWork]
    conv_lhs => rw [hwk]
    exact encodeMwWork_goodAcc (decodeMwWork p.1)
  have hy₁_ms : y₁ ms = false := by
    change Results.PerfectCompletenessQPCP.runClassicalCircuit
      (Results.PerfectCompletenessQPCP.prefixMatchCircuit (mwActBellWire M q w L r₀ T N_half)
        (fun _ => false) (scrGoodEmb M q w L r₀ T N_half) hdisj_bell)
      (embStep d meas p) ms = false
    rw [hpm.1 ms (fun s => fin_ne_of_val_ne (by
      rw [scrGoodEmb_apply]
      change offScrGood M q w L r₀ T + s.val ≠ offMwDeferred M q w L r₀ T + step.val
      unfold offScrZero at h1_end; omega))]
    rw [embStep_apply, mkStrongVerState_mwMeas, hmeas0]
  have hbell_iff :
      (∀ k : Fin (2 * q),
        embStep d meas p (mwActBellWire M q w L r₀ T N_half k) = false) ↔
      (∀ s : Fin q,
        (decodeMwWork p.1).actRef s = false ∧ (decodeMwWork p.1).actPf s = false) := by
    have hwk : p.1 = encodeMwWork (decodeMwWork p.1) :=
      ((mwWorkEquiv q w L r₀ T).right_inv p.1).symm
    constructor
    · intro hall s
      have href := hall ⟨s.val, by omega⟩
      have hpf := hall ⟨q + s.val, by omega⟩
      have hrw1 : mwActBellWire M q w L r₀ T N_half ⟨s.val, by omega⟩ =
          mwActRefWire M q w L r₀ T N_half s := rfl
      have hrw2 : mwActBellWire M q w L r₀ T N_half ⟨q + s.val, by omega⟩ =
          mwActPfWire M q w L r₀ T N_half s := rfl
      rw [hrw1, mwActRefWire_eq_mwWorkWire, embStep_apply, mkStrongVerState_mwWork] at href
      rw [hrw2, mwActPfWire_eq_mwWorkWire, embStep_apply, mkStrongVerState_mwWork] at hpf
      conv at href => lhs; rw [hwk]
      conv at hpf => lhs; rw [hwk]
      rw [encodeMwWork_actRef] at href
      rw [encodeMwWork_actPf] at hpf
      exact ⟨href, hpf⟩
    · intro hall k
      by_cases hk : k.val < q
      · let s : Fin q := ⟨k.val, hk⟩
        have hrw : mwActBellWire M q w L r₀ T N_half k =
            mwActRefWire M q w L r₀ T N_half s := Fin.ext rfl
        rw [hrw, mwActRefWire_eq_mwWorkWire, embStep_apply, mkStrongVerState_mwWork]
        conv_lhs => rw [hwk]
        rw [encodeMwWork_actRef]
        exact (hall s).1
      · let s : Fin q := ⟨k.val - q, by omega⟩
        have hrw : mwActBellWire M q w L r₀ T N_half k =
            mwActPfWire M q w L r₀ T N_half s := Fin.ext (by
          change offMwActBell M q w L r₀ T + k.val =
            offMwActBell M q w L r₀ T + (q + (k.val - q))
          omega)
        rw [hrw, mwActPfWire_eq_mwWorkWire, embStep_apply, mkStrongVerState_mwWork]
        conv_lhs => rw [hwk]
        rw [encodeMwWork_actPf]
        exact (hall s).2
  have hval_ms : Results.PerfectCompletenessQPCP.runClassicalCircuit writeMeas y₁ ms = isGoodWk p.1 := by
    dsimp [writeMeas, Results.PerfectCompletenessQPCP.runClassicalCircuit,
      Results.PerfectCompletenessQPCP.runClassicalStep, Results.PerfectCompletenessQPCP.updateWire]
    rw [ite_eq_left rfl, hy₁_last, hy₁_ga, hy₁_ms, Bool.xor_false, Bool.decide_congr hbell_iff,
      Bool.and_comm]
    rfl
  rw [hmcu, ← updateWire_embStep_mwMeas]
  funext z
  unfold Results.PerfectCompletenessQPCP.updateWire
  by_cases hz : z = ms
  · rw [hz, ite_eq_left (rfl : isTarg ms),
      ite_eq_left (rfl : ms = mwMeasWire M q w L r₀ T N_half step)]
    exact hval_ms
  · rw [ite_eq_right hz, ite_eq_right hz]

lemma runClassicalCircuit_mwMeasZeroCopyCircuit_embStep {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool) (step : Fin (2 * N_half))
    (hmeas0 : meas step = false)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwMeasZeroCopyCircuit M q w L r₀ T N_half step) (embStep d meas p) =
      embStep d (updateWire meas step (decide (p.1 = zeroQubits (mwWorkWidth q w L r₀ T)))) p := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let W_wk := mwWorkWidth q w L r₀ T
  let ms := mwMeasWire M q w L r₀ T N_half step
  let isTarg : Fin N → Prop := fun z => z = ms
  unfold mwMeasZeroCopyCircuit
  dsimp only
  set pmWork : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    Results.PerfectCompletenessQPCP.prefixMatchCircuit
      (mwWorkWire M q w L r₀ T N_half) (fun _ => false)
      (scrZeroEmb M q w L r₀ T N_half) _
  set writeMeas : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    [.cnot (scrZeroWire M q w L r₀ T N_half (Fin.last W_wk)) ms _]
  have h1_end := offScrZero_end M q w L r₀ T
  have hdisj_pm : ∀ z : Fin N, isTarg z →
      ∀ g ∈ pmWork, Results.PerfectCompletenessQPCP.stepDisjointWire g z := by
    intro z hz; subst hz
    refine Results.PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ ms
      (fun i => fin_ne_of_val_ne (by
        change offMwDeferred M q w L r₀ T + step.val ≠ offMwWork M q w L r₀ + i.val
        unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
          offScrCurPath offScrPrefR0 offCleanScr at h1_end; omega))
      (fun u => fin_ne_of_val_ne (by
        change offMwDeferred M q w L r₀ T + step.val ≠ offScrZero M q w L r₀ T + u.val
        omega))
  have hcopy_untouched : ∀ (u : QubitBasis N) (z : Fin N), ¬ isTarg z →
      Results.PerfectCompletenessQPCP.runClassicalCircuit writeMeas u z = u z := by
    intro u z hnz
    dsimp [writeMeas, Results.PerfectCompletenessQPCP.runClassicalCircuit,
      Results.PerfectCompletenessQPCP.runClassicalStep, Results.PerfectCompletenessQPCP.updateWire]
    exact ite_eq_right_iff.mpr fun h => False.elim (hnz h)
  have hmcu := Results.PerfectCompletenessQPCP.runClassicalCircuit_compute_multiCopy_uncompute
    pmWork writeMeas isTarg hdisj_pm hcopy_untouched (embStep d meas p)
  have hdisj_work : ∀ (i : Fin W_wk) (u : Fin (W_wk + 1)),
      mwWorkWire M q w L r₀ T N_half i ≠ scrZeroEmb M q w L r₀ T N_half u :=
    fun i u => fin_ne_of_val_ne (by
      simp only [scrZeroEmb_apply, mwWorkWire, scrZeroWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
        offScrCurPath offScrPrefR0 offCleanScr; omega)
  have hpm := Results.PerfectCompletenessQPCP.runClassicalCircuit_prefixMatchCircuit
    (q := q) (L := L) (w := w)
    (mwWorkWire M q w L r₀ T N_half) (fun _ => false)
    (scrZeroEmb M q w L r₀ T N_half) hdisj_work (embStep d meas p)
    (fun s => by
      rw [scrZeroEmb_apply, embStep_apply]
      refine mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false)
        p.1 p.2 ?_ ?_
      · change offCleanScr M q w L r₀ T ≤ offScrZero M q w L r₀ T + s.val
        unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
          offScrCurPath offScrPrefR0; omega
      · change offScrZero M q w L r₀ T + s.val < offMwDeferred M q w L r₀ T
        omega)
  let y₁ := Results.PerfectCompletenessQPCP.runClassicalCircuit pmWork (embStep d meas p)
  have hy₁_last : y₁ (scrZeroWire M q w L r₀ T N_half (Fin.last W_wk)) =
      decide (p.1 = zeroQubits W_wk) := by
    have h2 := hpm.2 (Fin.last W_wk)
    change y₁ (scrZeroWire M q w L r₀ T N_half (Fin.last W_wk)) = _ at h2
    rw [h2]
    apply Bool.decide_congr
    constructor
    · intro hall; funext i
      have hi := hall i (by rw [Fin.val_last]; exact i.isLt)
      rw [embStep_apply, mkStrongVerState_mwWork] at hi
      exact hi
    · intro hp0 i _
      rw [embStep_apply, mkStrongVerState_mwWork, hp0]
      rfl
  have hy₁_ms : y₁ ms = false := by
    change Results.PerfectCompletenessQPCP.runClassicalCircuit
      (Results.PerfectCompletenessQPCP.prefixMatchCircuit (mwWorkWire M q w L r₀ T N_half)
        (fun _ => false) (scrZeroEmb M q w L r₀ T N_half) hdisj_work)
      (embStep d meas p) ms = false
    rw [hpm.1 ms (fun s => fin_ne_of_val_ne (by
      rw [scrZeroEmb_apply]
      change offScrZero M q w L r₀ T + s.val ≠ offMwDeferred M q w L r₀ T + step.val
      omega))]
    rw [embStep_apply, mkStrongVerState_mwMeas, hmeas0]
  have hval_ms : Results.PerfectCompletenessQPCP.runClassicalCircuit writeMeas y₁ ms =
      decide (p.1 = zeroQubits W_wk) := by
    dsimp [writeMeas, Results.PerfectCompletenessQPCP.runClassicalCircuit,
      Results.PerfectCompletenessQPCP.runClassicalStep, Results.PerfectCompletenessQPCP.updateWire]
    rw [ite_eq_left rfl, hy₁_last, hy₁_ms, Bool.xor_false]
  rw [hmcu, ← updateWire_embStep_mwMeas]
  funext z
  unfold Results.PerfectCompletenessQPCP.updateWire
  by_cases hz : z = ms
  · rw [hz, ite_eq_left (rfl : isTarg ms),
      ite_eq_left (rfl : ms = mwMeasWire M q w L r₀ T N_half step)]
    exact hval_ms
  · rw [ite_eq_right hz, ite_eq_right hz]

/-- Exact single-step evaluation of `mwDeferredStepCircuit step` from `embStep d meas p_in`
when `meas step = false`. -/
theorem evalTemplateCircuit_mwDeferredStepCircuit {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (step : Fin (2 * N_half))
    (meas : Fin (2 * N_half) → Bool) (hmeas0 : meas step = false)
    (p_in : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let W_wk := mwWorkWidth q w L r₀ T
    let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
    let P₀_sub := ancillaInitProj (ι := QubitBasis q') (zeroQubits W_wk)
    let P₁_sub := mwP1Sub r₀ T N_half V d
    (∀ y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half),
      (∀ (b : Bool) (p_out : QubitBasis W_wk × QubitBasis q'),
        y ≠ embStep d (updateWire meas step b) p_out) →
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwDeferredStepCircuit M q w L r₀ T N_half step) y (embStep d meas p_in) = 0) ∧
    (∀ (b : Bool) (p_out : QubitBasis W_wk × QubitBasis q'),
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwDeferredStepCircuit M q w L r₀ T N_half step)
        (embStep d (updateWire meas step b) p_out) (embStep d meas p_in) =
      mwStepProj P₀_sub P₁_sub step.val b p_out p_in) := by
  classical
  intro W_wk q' P₀_sub P₁_sub
  unfold mwDeferredStepCircuit
  by_cases hpar : step.val % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hU := mwStepSubUnitary_props (T := T) (N_half := N_half) V d hd
    have hclG := isClassicalCircuit_mwMeasGoodCopyCircuit M q w L r₀ T N_half step
    let embM := embStep (M := M) (T := T) (N_half := N_half) d meas
    -- Common expansion of `(U_inv * (U_copy * U_step)) y (embStep d meas p_in)` over `p_mid`
    have hexpand : ∀ y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half),
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V
          (mwStepTemplate M q w L r₀ T N_half ++
            mwMeasGoodCopyCircuit M q w L r₀ T N_half step ++
            Results.PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half))
          y (embStep d meas p_in) =
        ∑ p_mid : QubitBasis W_wk × QubitBasis q',
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            (Results.PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half))
            y (embStep d (updateWire meas step (isGoodWk p_mid.1)) p_mid) *
          mwStepSubUnitary r₀ T N_half V d p_mid p_in := by
      intro y
      rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
        ← Matrix.mul_assoc,
        Matrix.mul_apply]
      have hsub :
          (∑ x₁ : QubitBasis (strongVerTotalWires M q w L r₀ T N_half),
            (Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (Results.PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half)) *
              Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (mwMeasGoodCopyCircuit M q w L r₀ T N_half step)) y x₁ *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (mwStepTemplate M q w L r₀ T N_half) x₁ (embM p_in)) =
          ∑ x₁ ∈ Finset.univ.map embM,
            (Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (Results.PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half)) *
              Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (mwMeasGoodCopyCircuit M q w L r₀ T N_half step)) y x₁ *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (mwStepTemplate M q w L r₀ T N_half) x₁ (embM p_in) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x₁ _ hnot => ?_
        have hout : ∀ b, x₁ ≠ embM b := fun b hb =>
          hnot (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, hb.symm⟩)
        rw [evalTemplateCircuit_mwStepTemplate_out_of_range V d hd meas p_in hout, mul_zero]
      change (∑ x₁, _ * Results.PerfectCompletenessQPCP.evalTemplateCircuit V _ x₁ (embM p_in)) = _
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun p_mid _ => ?_
      dsimp only [embM]
      rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_right V _ hclG,
        runClassicalCircuit_mwMeasGoodCopyCircuit_embStep d meas step hmeas0 p_mid,
        (hU.2.2 meas).1 p_mid p_in]
    refine ⟨fun y hy => ?_, fun b p_out => ?_⟩
    · rw [hexpand y]
      refine Finset.sum_eq_zero fun p_mid _ => ?_
      have hnot_b : ∀ p', y ≠ embStep d (updateWire meas step (isGoodWk p_mid.1)) p' :=
        fun p' => hy (isGoodWk p_mid.1) p'
      rw [(hU.2.2 (updateWire meas step (isGoodWk p_mid.1))).2.2 p_mid y hnot_b, zero_mul]
    · rw [hexpand (embStep d (updateWire meas step b) p_out)]
      have hterm : ∀ p_mid : QubitBasis W_wk × QubitBasis q',
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            (Results.PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half))
            (embStep d (updateWire meas step b) p_out)
            (embStep d (updateWire meas step (isGoodWk p_mid.1)) p_mid) *
          mwStepSubUnitary r₀ T N_half V d p_mid p_in =
          (mwStepSubUnitary r₀ T N_half V d)ᴴ p_out p_mid *
            ((if isGoodWk p_mid.1 = b then (1 : ℂ) else 0) *
              mwStepSubUnitary r₀ T N_half V d p_mid p_in) := by
        intro p_mid
        by_cases hb : isGoodWk p_mid.1 = b
        · have hinv :
              Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (Results.PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half))
                (embStep d (updateWire meas step b) p_out)
                (embStep d (updateWire meas step (isGoodWk p_mid.1)) p_mid) =
              (mwStepSubUnitary r₀ T N_half V d)ᴴ p_out p_mid := by
            rw [hb]
            exact (hU.2.2 (updateWire meas step b)).2.1 p_out p_mid
          rw [hinv, ite_eq_left_iff.mpr (fun hn => False.elim (hn hb)), one_mul]
        · have hdisj_b : ∀ p',
              embStep d (updateWire meas step b) p_out ≠
                embStep d (updateWire meas step (isGoodWk p_mid.1)) p' := by
            intro p' heq
            have hms := congrFun heq (mwMeasWire M q w L r₀ T N_half step)
            rw [embStep_apply, mkStrongVerState_mwMeas,
              embStep_apply, mkStrongVerState_mwMeas] at hms
            simp only [updateWire, ↓reduceIte] at hms
            exact hb hms.symm
          rw [(hU.2.2 (updateWire meas step (isGoodWk p_mid.1))).2.2 p_mid _ hdisj_b,
            ite_eq_right_iff.mpr (fun hn => False.elim (hb hn))]
          ring
      rw [Finset.sum_congr rfl fun p_mid _ => hterm p_mid]
      unfold mwStepProj projBranch
      simp only [hpar, ↓reduceIte]
      cases b
      · -- `b = false`: `1 - mwP1Sub`
        simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply]
        have h1 : (if p_out = p_in then (1 : ℂ) else 0) =
            ((mwStepSubUnitary r₀ T N_half V d)ᴴ * mwStepSubUnitary r₀ T N_half V d) p_out p_in := by
          rw [hU.2.1.1, Matrix.one_apply]
        rw [h1]
        dsimp only [P₁_sub]
        unfold mwP1Sub mwGoodSubProj
        rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p_mid _ => ?_
        rw [Matrix.diagonal_mul]
        by_cases hg : isGoodWk p_mid.1 = true
        · simp [hg]
        · have hgf : isGoodWk p_mid.1 = false := Bool.eq_false_iff.mpr hg
          simp [hgf]
      · -- `b = true`: `mwP1Sub`
        simp only [↓reduceIte]
        dsimp only [P₁_sub]
        unfold mwP1Sub mwGoodSubProj
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p_mid _ => ?_
        rw [Matrix.diagonal_mul]
  · simp only [hpar, ↓reduceIte]
    have hclZ := isClassicalCircuit_mwMeasZeroCopyCircuit M q w L r₀ T N_half step
    rw [Results.PerfectCompletenessQPCP.evalTemplateCircuit_of_isClassical V hclZ]
    refine ⟨fun y hy => ?_, fun b p_out => ?_⟩
    · simp only [Matrix.of_apply]
      rw [runClassicalCircuit_mwMeasZeroCopyCircuit_embStep d meas step hmeas0 p_in]
      exact ite_eq_right_iff.mpr fun heq => False.elim (hy _ p_in heq)
    · simp only [Matrix.of_apply]
      rw [runClassicalCircuit_mwMeasZeroCopyCircuit_embStep d meas step hmeas0 p_in]
      unfold mwStepProj projBranch
      simp only [hpar, ↓reduceIte]
      have hlhs_iff :
          (embStep d (updateWire meas step b) p_out =
            embStep d (updateWire meas step (decide (p_in.1 = zeroQubits W_wk))) p_in) ↔
          (p_out = p_in ∧ b = decide (p_in.1 = zeroQubits W_wk)) := by
        constructor
        · intro heq
          have hms := congrFun heq (mwMeasWire M q w L r₀ T N_half step)
          rw [embStep_apply, mkStrongVerState_mwMeas,
            embStep_apply, mkStrongVerState_mwMeas] at hms
          simp only [updateWire, ↓reduceIte] at hms
          rw [hms] at heq
          exact ⟨(embStep d _).injective heq, hms⟩
        · rintro ⟨rfl, rfl⟩; rfl
      dsimp only [P₀_sub]
      unfold ancillaInitProj
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply,
          Matrix.diagonal_apply]
        by_cases hp : p_out = p_in
        · subst hp
          by_cases hz : p_out.1 = zeroQubits W_wk
          · have hfalse : ¬ (embStep d (updateWire meas step false) p_out =
                embStep d (updateWire meas step (decide (p_out.1 = zeroQubits W_wk))) p_out) := by
              intro heq
              have hb := (hlhs_iff.mp heq).2
              simp [hz] at hb
            rw [ite_eq_right_iff.mpr (fun hn => False.elim (hfalse hn))]
            simp [hz]
          · have htrue : embStep d (updateWire meas step false) p_out =
                embStep d (updateWire meas step (decide (p_out.1 = zeroQubits W_wk))) p_out :=
              hlhs_iff.mpr ⟨rfl, (decide_eq_false hz).symm⟩
            rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn htrue))]
            simp [hz]
        · have hfalse : ¬ (embStep d (updateWire meas step false) p_out =
              embStep d (updateWire meas step (decide (p_in.1 = zeroQubits W_wk))) p_in) :=
            fun heq => hp (hlhs_iff.mp heq).1
          rw [ite_eq_right_iff.mpr (fun hn => False.elim (hfalse hn))]
          simp [hp]
      · simp only [↓reduceIte, Matrix.diagonal_apply]
        by_cases hp : p_out = p_in
        · subst hp
          by_cases hz : p_out.1 = zeroQubits W_wk
          · have htrue : embStep d (updateWire meas step true) p_out =
                embStep d (updateWire meas step (decide (p_out.1 = zeroQubits W_wk))) p_out :=
              hlhs_iff.mpr ⟨rfl, (decide_eq_true hz).symm⟩
            rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn htrue))]
            simp [hz]
          · have hfalse : ¬ (embStep d (updateWire meas step true) p_out =
                embStep d (updateWire meas step (decide (p_out.1 = zeroQubits W_wk))) p_out) := by
              intro heq
              have hb := (hlhs_iff.mp heq).2
              simp [hz] at hb
            rw [ite_eq_right_iff.mpr (fun hn => False.elim (hfalse hn))]
            simp [hz]
        · have hfalse : ¬ (embStep d (updateWire meas step true) p_out =
              embStep d (updateWire meas step (decide (p_in.1 = zeroQubits W_wk))) p_in) :=
            fun heq => hp (hlhs_iff.mp heq).1
          rw [ite_eq_right_iff.mpr (fun hn => False.elim (hfalse hn))]
          simp [hp]

/-- Prefix induction across `0 ≤ s ≤ 2 * N_half` deferred Marriott–Watrous measurement steps. -/
theorem evalTemplateCircuit_mwDeferredSteps_prefix {M q w L r₀ T N_half : ℕ}
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (u_pf_in : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let W_wk := mwWorkWidth q w L r₀ T
    let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
    let P₀_sub := ancillaInitProj (ι := QubitBasis q') (zeroQubits W_wk)
    let P₁_sub := mwP1Sub r₀ T N_half V d
    let V₀_sub := ancillaInitEmbed (ι := QubitBasis q') (zeroQubits W_wk)
    ∀ (s : ℕ) (hs : s ≤ 2 * N_half),
      let C_pref := ((List.finRange (2 * N_half)).take s).flatMap
        (mwDeferredStepCircuit M q w L r₀ T N_half)
      (∀ y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half),
        (∀ (rec : Fin s → Bool) (p_out : QubitBasis W_wk × QubitBasis q'),
          y ≠ embStep d (embMeasPrefix (2 * N_half) s hs rec) p_out) →
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V C_pref
          y (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) = 0) ∧
      (∀ (rec : Fin s → Bool) (p_out : QubitBasis W_wk × QubitBasis q'),
        Results.PerfectCompletenessQPCP.evalTemplateCircuit V C_pref
          (embStep d (embMeasPrefix (2 * N_half) s hs rec) p_out)
          (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) =
        (mwStepsOp P₀_sub P₁_sub s rec * V₀_sub) p_out u_pf_in) := by
  classical
  intro W_wk q' P₀_sub P₁_sub V₀_sub s
  induction s with
  | zero =>
      intro hs
      dsimp only
      simp only [List.take_zero, List.flatMap_nil]
      refine ⟨fun y hy => ?_, fun rec p_out => ?_⟩
      · change (1 : Matrix _ _ ℂ) y (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) = 0
        rw [Matrix.one_apply]
        refine ite_eq_right_iff.mpr fun heq => False.elim ?_
        apply hy (fun i => Fin.elim0 i) (zeroQubits W_wk, u_pf_in)
        rwa [embMeasPrefix_zero]
      · rw [embMeasPrefix_zero]
        change (1 : Matrix _ _ ℂ) (embStep d (fun _ => false) p_out)
            (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) =
          ((1 : Matrix (QubitBasis W_wk × QubitBasis q') (QubitBasis W_wk × QubitBasis q') ℂ) *
            V₀_sub) p_out u_pf_in
        rw [Matrix.one_mul, Matrix.one_apply]
        dsimp only [V₀_sub]
        unfold ancillaInitEmbed
        simp only [Matrix.of_apply]
        by_cases hp : p_out = (zeroQubits W_wk, u_pf_in)
        · subst hp; simp
        · have hne_emb : embStep d (fun _ : Fin (2 * N_half) => false) p_out ≠
              embStep d (fun _ : Fin (2 * N_half) => false) (zeroQubits W_wk, u_pf_in) :=
            fun h => hp ((embStep d (fun _ : Fin (2 * N_half) => false)).injective h)
          rw [ite_eq_right_iff.mpr (fun hn => False.elim (hne_emb hn))]
          exact (ite_eq_right_iff.mpr fun hc => False.elim (hp (Prod.ext hc.1 hc.2))).symm
  | succ s ih =>
      intro hs1
      have hs : s ≤ 2 * N_half := Nat.le_of_succ_le hs1
      have hih := ih hs
      let step_s : Fin (2 * N_half) := ⟨s, hs1⟩
      have htake : (List.finRange (2 * N_half)).take (s + 1) =
          (List.finRange (2 * N_half)).take s ++ [step_s] := by
        have hlt_len : s < (List.finRange (2 * N_half)).length := by
          rw [List.length_finRange]; exact hs1
        rw [List.take_add_one, List.getElem?_eq_getElem hlt_len, Option.toList_some,
          List.getElem_finRange]
        rfl
      dsimp only
      rw [htake, List.flatMap_append, List.flatMap_singleton,
        Results.PerfectCompletenessQPCP.evalTemplateCircuit_append]
      let embPrefS : ((Fin s → Bool) × (QubitBasis W_wk × QubitBasis q')) ↪
          QubitBasis (strongVerTotalWires M q w L r₀ T N_half) :=
        { toFun := fun ⟨rec0, pm⟩ => embStep d (embMeasPrefix (2 * N_half) s hs rec0) pm
          inj' := fun ⟨r1, p1⟩ ⟨r2, p2⟩ h => by
            rcases embStep_embMeasPrefix_inj hs d h with ⟨hr, hp⟩
            exact Prod.ext hr hp }
      have hexpand : ∀ y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half),
          (Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (mwDeferredStepCircuit M q w L r₀ T N_half step_s) *
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (((List.finRange (2 * N_half)).take s).flatMap
                (mwDeferredStepCircuit M q w L r₀ T N_half)))
            y (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) =
          ∑ rec0 : Fin s → Bool, ∑ p_mid : QubitBasis W_wk × QubitBasis q',
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (mwDeferredStepCircuit M q w L r₀ T N_half step_s)
              y (embStep d (embMeasPrefix (2 * N_half) s hs rec0) p_mid) *
            (mwStepsOp P₀_sub P₁_sub s rec0 * V₀_sub) p_mid u_pf_in := by
        intro y
        rw [Matrix.mul_apply]
        have hsub :
            (∑ mid : QubitBasis (strongVerTotalWires M q w L r₀ T N_half),
              Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (mwDeferredStepCircuit M q w L r₀ T N_half step_s) y mid *
              Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (((List.finRange (2 * N_half)).take s).flatMap
                  (mwDeferredStepCircuit M q w L r₀ T N_half))
                mid (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in))) =
            ∑ mid ∈ Finset.univ.map embPrefS,
              Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (mwDeferredStepCircuit M q w L r₀ T N_half step_s) y mid *
              Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (((List.finRange (2 * N_half)).take s).flatMap
                  (mwDeferredStepCircuit M q w L r₀ T N_half))
                mid (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun mid _ hnot => ?_
          have hout : ∀ (rec0 : Fin s → Bool) p_mid,
              mid ≠ embStep d (embMeasPrefix (2 * N_half) s hs rec0) p_mid :=
            fun rec0 p_mid hm =>
              hnot (Finset.mem_map.mpr ⟨(rec0, p_mid), Finset.mem_univ _, hm.symm⟩)
          rw [hih.1 mid hout, mul_zero]
        rw [hsub, Finset.sum_map, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun rec0 _ => Finset.sum_congr rfl fun p_mid _ => ?_
        have hemb_eq : embPrefS (rec0, p_mid) =
            embStep d (embMeasPrefix (2 * N_half) s hs rec0) p_mid := rfl
        rw [hemb_eq, hih.2 rec0 p_mid]
      refine ⟨fun y hy => ?_, fun rec p_out => ?_⟩
      · rw [hexpand y]
        refine Finset.sum_eq_zero fun rec0 _ => Finset.sum_eq_zero fun p_mid _ => ?_
        have hstep := evalTemplateCircuit_mwDeferredStepCircuit V d hd step_s
          (embMeasPrefix (2 * N_half) s hs rec0) (embMeasPrefix_at_step hs1 rec0) p_mid
        have hout_step : ∀ (b : Bool) (p_out : QubitBasis W_wk × QubitBasis q'),
            y ≠ embStep d (updateWire (embMeasPrefix (2 * N_half) s hs rec0) step_s b) p_out := by
          intro b p_out
          let rec1 : Fin (s + 1) → Bool := Fin.snoc rec0 b
          have hcast : (fun i : Fin s => rec1 i.castSucc) = rec0 :=
            funext fun i => by simp [rec1]
          have hlast : rec1 (Fin.last s) = b := by simp [rec1]
          have hupd := updateWire_embMeasPrefix hs1 rec1
          rw [hcast, hlast] at hupd
          rw [show step_s = ⟨s, hs1⟩ from rfl, hupd]
          exact hy rec1 p_out
        rw [hstep.1 y hout_step, zero_mul]
      · rw [hexpand (embStep d (embMeasPrefix (2 * N_half) (s + 1) hs1 rec) p_out)]
        let rec_init : Fin s → Bool := fun i => rec i.castSucc
        let b_last : Bool := rec (Fin.last s)
        have hy_upd : embStep d (embMeasPrefix (2 * N_half) (s + 1) hs1 rec) p_out =
            embStep d (updateWire (embMeasPrefix (2 * N_half) s hs rec_init) step_s b_last)
              p_out := by
          rw [show step_s = ⟨s, hs1⟩ from rfl, updateWire_embMeasPrefix hs1 rec]
        rw [Finset.sum_eq_single rec_init
          (fun rec0 _ hne => Finset.sum_eq_zero fun p_mid _ => by
            have hstep := evalTemplateCircuit_mwDeferredStepCircuit V d hd step_s
              (embMeasPrefix (2 * N_half) s hs rec0) (embMeasPrefix_at_step hs1 rec0) p_mid
            have hnot_y : ∀ (b : Bool) (p' : QubitBasis W_wk × QubitBasis q'),
                embStep d (embMeasPrefix (2 * N_half) (s + 1) hs1 rec) p_out ≠
                  embStep d (updateWire (embMeasPrefix (2 * N_half) s hs rec0) step_s b) p' := by
              intro b p' heq
              let rec1 : Fin (s + 1) → Bool := Fin.snoc rec0 b
              have hcast : (fun i : Fin s => rec1 i.castSucc) = rec0 :=
                funext fun i => by simp [rec1]
              have hlast : rec1 (Fin.last s) = b := by simp [rec1]
              have hupd := updateWire_embMeasPrefix hs1 rec1
              rw [hcast, hlast] at hupd
              rw [show step_s = ⟨s, hs1⟩ from rfl, hupd] at heq
              have hrec_eq := (embStep_embMeasPrefix_inj hs1 d heq).1
              apply hne
              funext i
              have hi := congrFun hrec_eq i.castSucc
              simpa [rec_init, rec1] using hi.symm
            rw [hstep.1 _ hnot_y, zero_mul])
          (by simp)]
        rw [hy_upd]
        have hpt : ∀ p_mid : QubitBasis W_wk × QubitBasis q',
            Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (mwDeferredStepCircuit M q w L r₀ T N_half step_s)
              (embStep d (updateWire (embMeasPrefix (2 * N_half) s hs rec_init) step_s b_last)
                p_out)
              (embStep d (embMeasPrefix (2 * N_half) s hs rec_init) p_mid) *
            (mwStepsOp P₀_sub P₁_sub s rec_init * V₀_sub) p_mid u_pf_in =
            mwStepProj P₀_sub P₁_sub s b_last p_out p_mid *
              (mwStepsOp P₀_sub P₁_sub s rec_init * V₀_sub) p_mid u_pf_in := by
          intro p_mid
          have hstep := evalTemplateCircuit_mwDeferredStepCircuit V d hd step_s
            (embMeasPrefix (2 * N_half) s hs rec_init) (embMeasPrefix_at_step hs1 rec_init) p_mid
          rw [hstep.2 b_last p_out]
        rw [Finset.sum_congr rfl fun p_mid _ => hpt p_mid]
        change (mwStepProj P₀_sub P₁_sub s b_last *
            (mwStepsOp P₀_sub P₁_sub s rec_init * V₀_sub)) p_out u_pf_in =
          ((mwStepProj P₀_sub P₁_sub s b_last *
            mwStepsOp P₀_sub P₁_sub s rec_init) * V₀_sub) p_out u_pf_in
        rw [Matrix.mul_assoc]

/-! ### Stay-Count Popcount Suffix and Full `verifyTemplateStrong` Evaluation -/

/-- Classical stay-indicator bit at step `step` of an `m`-bit measurement record `rec`:
`rec 0` at `step = 0`, and `(rec step == rec (step - 1))` for `step > 0`. -/
def stayBitsOf {m : ℕ} (rec : Fin m → Bool) (step : Fin m) : Bool :=
  if h0 : step.val = 0 then rec step
  else (rec step == rec ⟨step.val - 1, by omega⟩)

lemma card_stayBitsOf_eq_stayCount : ∀ (m : ℕ) (rec : Fin m → Bool),
    (Finset.univ.filter fun step : Fin m => stayBitsOf rec step = true).card =
      stayCount m rec
  | 0, _ => rfl
  | m + 1, rec => by
      rw [Finset.card_filter, Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin m,
          stayBitsOf rec i.castSucc = stayBitsOf (fun j => rec j.castSucc) i := by
        intro i
        unfold stayBitsOf
        by_cases h0 : i.val = 0
        · have h0' : i.castSucc.val = 0 := h0
          simp only [h0, h0', ↓reduceDIte]
        · have h0' : i.castSucc.val ≠ 0 := h0
          simp only [h0, h0', ↓reduceDIte]
          rfl
      have hsum_init :
          (∑ i : Fin m, if stayBitsOf rec i.castSucc = true then 1 else 0) =
            stayCount m (fun j => rec j.castSucc) := by
        rw [Finset.sum_congr rfl fun i _ => by rw [hcast i], ← Finset.card_filter]
        exact card_stayBitsOf_eq_stayCount m (fun j => rec j.castSucc)
      rw [hsum_init]
      dsimp only [stayCount]
      congr 1
      cases m with
      | zero =>
          unfold stayBitsOf mwLastBit
          have h0 : (Fin.last 0).val = 0 := rfl
          simp only [h0, ↓reduceDIte]
          cases rec (Fin.last 0) <;> rfl
      | succ k =>
          unfold stayBitsOf mwLastBit
          have hne0 : (Fin.last (k + 1)).val ≠ 0 := by simp [Fin.val_last]
          simp only [hne0, ↓reduceDIte]
          have hprev : (⟨(Fin.last (k + 1)).val - 1, by omega⟩ : Fin (k + 2)) =
              (Fin.last k).castSucc := Fin.ext (by simp [Fin.val_last])
          rw [hprev]

/-- DP table bits produced by `oneHotCountCircuit` on `stayBitsOf rec`. -/
def dpBitsOf {m : ℕ} (rec : Fin m → Bool) (cell : Fin (m + 1) × Fin (m + 1)) : Bool :=
  decide ((Finset.univ.filter fun i : Fin m =>
    i.val < cell.1.val ∧ stayBitsOf rec i = true).card = cell.2.val)

/-- Final wire configuration produced by `verifyTemplateStrong k_thresh` on outcome branch
`(rec, p_out)`. -/
def finalStrongVerState {M q w L r₀ T N_half : ℕ} (k_thresh : ℕ)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (rec : Fin (2 * N_half) → Bool)
    (p_out : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    QubitBasis (strongVerTotalWires M q w L r₀ T N_half) :=
  mkStrongVerState d false (decide (k_thresh ≤ stayCount (2 * N_half) rec))
    rec (stayBitsOf rec) (dpBitsOf rec) p_out.1 p_out.2

lemma finalStrongVerState_inj {M q w L r₀ T N_half : ℕ} (k_thresh : ℕ)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    Function.Injective
      (fun q_pair : (Fin (2 * N_half) → Bool) ×
          (QubitBasis (mwWorkWidth q w L r₀ T) ×
            QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) =>
        finalStrongVerState k_thresh d q_pair.1 q_pair.2) := by
  intro ⟨rec₁, wk₁, up₁⟩ ⟨rec₂, wk₂, up₂⟩ h
  have hrec : rec₁ = rec₂ := by
    funext step
    have hs := congrFun h (mwMeasWire M q w L r₀ T N_half step)
    simpa [finalStrongVerState, mkStrongVerState_mwMeas] using hs
  have hwk : wk₁ = wk₂ := by
    funext i
    have hi := congrFun h (mwWorkWire M q w L r₀ T N_half i)
    simpa [finalStrongVerState, mkStrongVerState_mwWork] using hi
  have hup : up₁ = up₂ := by
    funext a
    have ha := congrFun h (strongVerProofWire M q w L r₀ T N_half a)
    simpa [finalStrongVerState, mkStrongVerState_proof] using ha
  subst hrec; subst hwk; subst hup; rfl

/-- Classical post-measurement suffix `mwStayComputeCircuit ++ popcount ++ threshOut` of
`verifyTemplateStrong`. -/
def mwSuffixCircuit (M q w L r₀ T N_half k_thresh : ℕ) :
    Results.PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  let m := 2 * N_half
  let popcount : Results.PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    Results.PerfectCompletenessQPCP.oneHotCountCircuit
      (mwStayWire M q w L r₀ T N_half)
      (mwDPEmb M q w L r₀ T N_half)
      (fun step p => fin_ne_of_val_ne (by
        simp only [mwDPEmb_apply, mwStayWire, mwDPWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offMwDP; omega))
  let threshOut : Results.PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    (List.finRange (m + 1)).flatMap fun c =>
      if k_thresh ≤ c.val then
        [.cnot (mwDPWire M q w L r₀ T N_half (Fin.last m, c))
          (strongVerNAOutWire M q w L r₀ T N_half)
          (fin_ne_of_val_ne (by
            have hout : (strongVerNAOutWire M q w L r₀ T N_half).val < baseSelWires M q w L r₀ :=
              (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).isLt
            simp only [mwDPWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega))]
      else []
  mwStayComputeCircuit M q w L r₀ T N_half ++ popcount ++ threshOut

lemma verifyTemplateStrong_eq_steps_append_suffix (M q w L r₀ T N_half k_thresh : ℕ) :
    verifyTemplateStrong M q w L r₀ T N_half k_thresh =
      (List.finRange (2 * N_half)).flatMap (mwDeferredStepCircuit M q w L r₀ T N_half) ++
        mwSuffixCircuit M q w L r₀ T N_half k_thresh := by
  simp [verifyTemplateStrong, mwSuffixCircuit, List.append_assoc]

lemma isClassicalCircuit_mwStayComputeCircuit (M q w L r₀ T N_half : ℕ) :
    Results.PerfectCompletenessQPCP.IsClassicalCircuit
      (mwStayComputeCircuit M q w L r₀ T N_half) := by
  unfold mwStayComputeCircuit
  refine Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun step _ => ?_
  by_cases h0 : step.val = 0
  · simp only [h0, ↓reduceDIte]
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
  · simp only [h0, ↓reduceDIte]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl

lemma isClassicalCircuit_mwSuffixCircuit (M q w L r₀ T N_half k_thresh : ℕ) :
    Results.PerfectCompletenessQPCP.IsClassicalCircuit
      (mwSuffixCircuit M q w L r₀ T N_half k_thresh) := by
  unfold mwSuffixCircuit
  dsimp only
  refine Results.PerfectCompletenessQPCP.isClassicalCircuit_append
    (Results.PerfectCompletenessQPCP.isClassicalCircuit_append
      (isClassicalCircuit_mwStayComputeCircuit M q w L r₀ T N_half)
      (Results.PerfectCompletenessQPCP.isClassicalCircuit_oneHotCountCircuit _ _ _)) ?_
  refine Results.PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun c _ g hg => ?_
  split_ifs at hg
  · simp only [List.mem_singleton] at hg; subst hg; rfl
  · exact False.elim (List.not_mem_nil hg)

private lemma runClassicalCircuit_flatMap_foldl {α : Type*} {q L w N : ℕ}
    (l : List α) (f : α → Results.PerfectCompletenessQPCP.TemplateCircuit q L w N)
    (y : QubitBasis N) :
    Results.PerfectCompletenessQPCP.runClassicalCircuit (l.flatMap f) y =
      l.foldl (fun acc a => Results.PerfectCompletenessQPCP.runClassicalCircuit (f a) acc) y := by
  induction l generalizing y with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.flatMap_cons, Results.PerfectCompletenessQPCP.runClassicalCircuit_append,
        List.foldl_cons]
      exact ih _

lemma runClassicalCircuit_mwStayComputeCircuit_embStep {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (rec : Fin (2 * N_half) → Bool)
    (p_out : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwStayComputeCircuit M q w L r₀ T N_half) (embStep d rec p_out) =
      mkStrongVerState d false false rec (stayBitsOf rec) (fun _ => false) p_out.1 p_out.2 := by
  let m := 2 * N_half
  let N := strongVerTotalWires M q w L r₀ T N_half
  let stepFn (step : Fin m) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    if h0 : step.val = 0 then
      [.cnot (mwMeasWire M q w L r₀ T N_half step) (mwStayWire M q w L r₀ T N_half step)
        (fin_ne_of_val_ne (by
          simp only [mwMeasWire, mwStayWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offMwStay; omega))]
    else
      let prev : Fin m := ⟨step.val - 1, by omega⟩
      [.pauliX (mwStayWire M q w L r₀ T N_half step),
       .cnot (mwMeasWire M q w L r₀ T N_half prev) (mwStayWire M q w L r₀ T N_half step)
         (fin_ne_of_val_ne (by
           simp only [mwMeasWire, mwStayWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
           unfold offMwStay; omega)),
       .cnot (mwMeasWire M q w L r₀ T N_half step) (mwStayWire M q w L r₀ T N_half step)
         (fin_ne_of_val_ne (by
           simp only [mwMeasWire, mwStayWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
           unfold offMwStay; omega))]
  have hupd_stay : ∀ (stay : Fin m → Bool) (sk : Fin m) (b : Bool),
      Results.PerfectCompletenessQPCP.updateWire
        (mkStrongVerState d false false rec stay (fun _ => false) p_out.1 p_out.2)
        (mwStayWire M q w L r₀ T N_half sk) b =
      mkStrongVerState d false false rec (updateWire stay sk b) (fun _ => false)
        p_out.1 p_out.2 := by
    intro stay sk b; funext z
    unfold Results.PerfectCompletenessQPCP.updateWire updateWire
    by_cases hz : z = mwStayWire M q w L r₀ T N_half sk
    · subst hz; simp [mkStrongVerState_mwStay]
    · simp only [hz, ↓reduceIte]
      unfold mkStrongVerState; dsimp only
      by_cases h0 : z.val < baseSelWires M q w L r₀
      · simp only [h0, ↓reduceDIte]
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : z.val < offCleanScr M q w L r₀ T
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : z.val < offMwDeferred M q w L r₀ T
          · simp only [h2, ↓reduceDIte]
          · simp only [h2, ↓reduceDIte]
            by_cases h3 : z.val < offMwStay M q w L r₀ T N_half
            · simp only [h3, ↓reduceDIte]
            · simp only [h3, ↓reduceDIte]
              by_cases h4 : z.val < offMwDP M q w L r₀ T N_half
              · simp only [h4, ↓reduceDIte]
                have hne_sk : (⟨z.val - offMwStay M q w L r₀ T N_half, by
                    unfold offMwDP at h4; omega⟩ : Fin m) ≠ sk := by
                  intro heq; apply hz; apply Fin.ext
                  have hv := congrArg Fin.val heq; dsimp at hv
                  change z.val = offMwStay M q w L r₀ T N_half + sk.val
                  omega
                simp only [hne_sk, ↓reduceIte]
              · simp only [h4, ↓reduceDIte]
  unfold mwStayComputeCircuit
  rw [runClassicalCircuit_flatMap_foldl]
  suffices hpref : ∀ (k : ℕ) (hk : k ≤ m),
      ((List.finRange m).take k).foldl
        (fun acc step => Results.PerfectCompletenessQPCP.runClassicalCircuit (stepFn step) acc)
        (embStep d rec p_out) =
      mkStrongVerState d false false rec
        (fun step => if step.val < k then stayBitsOf rec step else false)
        (fun _ => false) p_out.1 p_out.2 by
    have hfull := hpref m (le_refl m)
    have htake_all : (List.finRange m).take m = List.finRange m :=
      List.take_of_length_le (by simp [List.length_finRange])
    rw [htake_all] at hfull
    rw [hfull]
    have hst_eq : (fun step : Fin m => if step.val < m then stayBitsOf rec step else false) =
        stayBitsOf rec := funext fun step => by simp [step.isLt]
    rw [hst_eq]
  intro k
  induction k with
  | zero =>
      intro _
      simp [embStep_apply]
  | succ k ih =>
      intro hk1
      have hk : k ≤ m := Nat.le_of_succ_le hk1
      let sk : Fin m := ⟨k, hk1⟩
      have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [sk] := by
        have hlt : k < (List.finRange m).length := by rw [List.length_finRange]; exact hk1
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.getElem_finRange]
        rfl
      let st_k : Fin m → Bool := fun step => if step.val < k then stayBitsOf rec step else false
      have hsk0 : st_k sk = false := by dsimp [st_k, sk]; simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hk]
      have hstep_run :
          Results.PerfectCompletenessQPCP.runClassicalCircuit (stepFn sk)
            (mkStrongVerState d false false rec st_k (fun _ => false) p_out.1 p_out.2) =
          mkStrongVerState d false false rec
            (updateWire st_k sk (stayBitsOf rec sk)) (fun _ => false) p_out.1 p_out.2 := by
        dsimp only [stepFn]
        by_cases h0 : sk.val = 0
        · simp only [h0, ↓reduceDIte, Results.PerfectCompletenessQPCP.runClassicalCircuit_cons,
            Results.PerfectCompletenessQPCP.runClassicalCircuit_nil]
          change Results.PerfectCompletenessQPCP.updateWire _ (mwStayWire M q w L r₀ T N_half sk) _ = _
          rw [mkStrongVerState_mwMeas, mkStrongVerState_mwStay, hsk0, Bool.xor_false,
            hupd_stay]
          congr 2
          unfold stayBitsOf
          simp [h0]
        · simp only [h0, ↓reduceDIte, Results.PerfectCompletenessQPCP.runClassicalCircuit_cons,
            Results.PerfectCompletenessQPCP.runClassicalCircuit_nil]
          let prev : Fin m := ⟨sk.val - 1, by omega⟩
          set y₀ := mkStrongVerState d false false rec st_k (fun _ => false) p_out.1 p_out.2
          have hc1 : Results.PerfectCompletenessQPCP.runClassicalStep
              (.pauliX (mwStayWire M q w L r₀ T N_half sk) :
                Results.PerfectCompletenessQPCP.TemplateStep q L w N) y₀ =
              mkStrongVerState d false false rec (updateWire st_k sk true) (fun _ => false)
                p_out.1 p_out.2 := by
            change Results.PerfectCompletenessQPCP.updateWire y₀ (mwStayWire M q w L r₀ T N_half sk)
              (!y₀ (mwStayWire M q w L r₀ T N_half sk)) = _
            dsimp only [y₀]
            rw [mkStrongVerState_mwStay, hsk0, hupd_stay]
            rfl
          rw [hc1]
          set y₁ := mkStrongVerState d false false rec (updateWire st_k sk true)
            (fun _ => false) p_out.1 p_out.2
          have hne_prev_sk : mwMeasWire M q w L r₀ T N_half prev ≠
              mwStayWire M q w L r₀ T N_half sk :=
            fin_ne_of_val_ne (by
              simp only [mwMeasWire, mwStayWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
              unfold offMwStay; omega)
          have hc2 : Results.PerfectCompletenessQPCP.runClassicalStep
              (.cnot (mwMeasWire M q w L r₀ T N_half prev)
                (mwStayWire M q w L r₀ T N_half sk) hne_prev_sk :
                Results.PerfectCompletenessQPCP.TemplateStep q L w N) y₁ =
              mkStrongVerState d false false rec
                (updateWire st_k sk (xor (rec prev) true)) (fun _ => false)
                p_out.1 p_out.2 := by
            change Results.PerfectCompletenessQPCP.updateWire y₁ (mwStayWire M q w L r₀ T N_half sk)
              (xor (y₁ (mwMeasWire M q w L r₀ T N_half prev))
                (y₁ (mwStayWire M q w L r₀ T N_half sk))) = _
            dsimp only [y₁]
            rw [mkStrongVerState_mwMeas, mkStrongVerState_mwStay, hupd_stay]
            exact congrArg
              (fun st => mkStrongVerState d false false rec st (fun _ => false) p_out.1 p_out.2)
              (by funext j; unfold updateWire; by_cases hj : j = sk <;> simp [hj])
          rw [hc2]
          set y₂ := mkStrongVerState d false false rec
            (updateWire st_k sk (xor (rec prev) true)) (fun _ => false) p_out.1 p_out.2
          change Results.PerfectCompletenessQPCP.updateWire y₂ (mwStayWire M q w L r₀ T N_half sk)
            (xor (y₂ (mwMeasWire M q w L r₀ T N_half sk))
              (y₂ (mwStayWire M q w L r₀ T N_half sk))) = _
          dsimp only [y₂]
          rw [mkStrongVerState_mwMeas, mkStrongVerState_mwStay, hupd_stay]
          have hup_id : ∀ b : Bool,
              updateWire (updateWire st_k sk (xor (rec prev) true)) sk b =
                updateWire st_k sk b := by
            intro b; funext j; unfold updateWire; by_cases hj : j = sk <;> simp [hj]
          simp only [updateWire, ↓reduceIte]
          change mkStrongVerState d false false rec
              (updateWire (updateWire st_k sk (xor (rec prev) true)) sk
                (xor (rec sk) (xor (rec prev) true)))
              (fun _ => false) p_out.1 p_out.2 = _
          rw [hup_id]
          congr 2
          unfold stayBitsOf
          simp only [h0, ↓reduceDIte]
          change xor (rec sk) (xor (rec prev) true) = (rec sk == rec prev)
          cases rec sk <;> cases rec prev <;> rfl
      rw [hstep_run]
      congr 1
      funext j
      unfold updateWire
      dsimp only [st_k]
      by_cases hj : j = sk
      · subst hj
        have hlt1 : k < k + 1 := Nat.lt_succ_self k
        simp [sk, hlt1]
      · have hne_val : j.val ≠ k := fun hv => hj (Fin.ext hv)
        simp only [hj, ↓reduceIte]
        by_cases hlt1 : j.val < k + 1
        · have hlt0 : j.val < k := by omega
          simp [hlt1, hlt0]
        · have hnlt0 : ¬ (j.val < k) := by omega
          simp [hlt1, hnlt0]

lemma runClassicalCircuit_mwSuffixCircuit_embStep {M q w L r₀ T N_half : ℕ} (k_thresh : ℕ)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (rec : Fin (2 * N_half) → Bool)
    (p_out : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    Results.PerfectCompletenessQPCP.runClassicalCircuit
        (mwSuffixCircuit M q w L r₀ T N_half k_thresh) (embStep d rec p_out) =
      finalStrongVerState k_thresh d rec p_out := by
  let m := 2 * N_half
  let N := strongVerTotalWires M q w L r₀ T N_half
  unfold mwSuffixCircuit
  dsimp only
  rw [Results.PerfectCompletenessQPCP.runClassicalCircuit_append,
    Results.PerfectCompletenessQPCP.runClassicalCircuit_append,
    runClassicalCircuit_mwStayComputeCircuit_embStep d rec p_out]
  let y_stay := mkStrongVerState d false false rec (stayBitsOf rec) (fun _ => false)
    p_out.1 p_out.2
  have hdisj_dp : ∀ (step : Fin m) (cell : Fin (m + 1) × Fin (m + 1)),
      mwStayWire M q w L r₀ T N_half step ≠ mwDPEmb M q w L r₀ T N_half cell :=
    fun step cell => fin_ne_of_val_ne (by
      simp only [mwDPEmb_apply, mwStayWire, mwDPWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offMwDP; omega)
  have hoh := Results.PerfectCompletenessQPCP.runClassicalCircuit_oneHotCountCircuit
    (q := q) (L := L) (w := w)
    (mwStayWire M q w L r₀ T N_half) (mwDPEmb M q w L r₀ T N_half) hdisj_dp y_stay
    (fun cell => by
      rw [mwDPEmb_apply]
      exact mkStrongVerState_mwDP _ _ _ _ _ _ _ _ cell)
  let y_dp := mkStrongVerState d false false rec (stayBitsOf rec) (dpBitsOf rec)
    p_out.1 p_out.2
  have hy_dp_eq :
      Results.PerfectCompletenessQPCP.runClassicalCircuit (q := q) (L := L) (w := w)
        (Results.PerfectCompletenessQPCP.oneHotCountCircuit (q := q) (L := L) (w := w)
          (mwStayWire M q w L r₀ T N_half) (mwDPEmb M q w L r₀ T N_half) hdisj_dp) y_stay =
        y_dp := by
    funext z
    by_cases hzc : ∃ cell, mwDPEmb M q w L r₀ T N_half cell = z
    · rcases hzc with ⟨⟨j, c⟩, rfl⟩
      rw [hoh.2 j c, mwDPEmb_apply]
      dsimp only [y_dp]
      rw [mkStrongVerState_mwDP]
      unfold dpBitsOf
      apply Bool.decide_congr
      have hread : ∀ i : Fin m,
          y_stay (mwStayWire M q w L r₀ T N_half i) = stayBitsOf rec i :=
        fun i => mkStrongVerState_mwStay _ _ _ _ _ _ _ _ i
      simp [hread]
    · push Not at hzc
      rw [hoh.1 z hzc]
      dsimp only [y_stay, y_dp]
      unfold mkStrongVerState; dsimp only
      by_cases h0 : z.val < baseSelWires M q w L r₀
      · simp only [h0, ↓reduceDIte]
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : z.val < offCleanScr M q w L r₀ T
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : z.val < offMwDeferred M q w L r₀ T
          · simp only [h2, ↓reduceDIte]
          · simp only [h2, ↓reduceDIte]
            by_cases h3 : z.val < offMwStay M q w L r₀ T N_half
            · simp only [h3, ↓reduceDIte]
            · simp only [h3, ↓reduceDIte]
              by_cases h4 : z.val < offMwDP M q w L r₀ T N_half
              · simp only [h4, ↓reduceDIte]
              · simp only [h4, ↓reduceDIte]
                have hn5 : ¬ (z.val < strongSelTotalWires M q w L r₀ T N_half) := by
                  intro h5
                  let m1 := m + 1
                  have hm1 : 0 < m1 := by omega
                  let k := z.val - offMwDP M q w L r₀ T N_half
                  have hk : k < m1 * m1 := by
                    have hend := offMwDP_end M q w L r₀ T N_half
                    dsimp [m1, m] at hend ⊢; omega
                  let cell : Fin (m + 1) × Fin (m + 1) :=
                    (⟨k / m1, (Nat.div_lt_iff_lt_mul hm1).mpr hk⟩,
                     ⟨k % m1, Nat.mod_lt k hm1⟩)
                  apply hzc cell
                  rw [mwDPEmb_apply]
                  apply Fin.ext
                  have hdm := Nat.div_add_mod k m1
                  rw [Nat.mul_comm] at hdm
                  change offMwDP M q w L r₀ T N_half +
                    ((k / m1) * m1 + k % m1) = z.val
                  omega
                simp only [hn5, ↓reduceDIte]
  rw [hy_dp_eq]
  -- Evaluate `threshOut` on `y_dp`
  let outW := strongVerNAOutWire M q w L r₀ T N_half
  have hupd_out : ∀ (ob b : Bool),
      Results.PerfectCompletenessQPCP.updateWire
        (mkStrongVerState d false ob rec (stayBitsOf rec) (dpBitsOf rec) p_out.1 p_out.2)
        outW b =
      mkStrongVerState d false b rec (stayBitsOf rec) (dpBitsOf rec) p_out.1 p_out.2 := by
    intro ob b; funext z
    unfold Results.PerfectCompletenessQPCP.updateWire
    by_cases hz : z = outW
    · subst hz; simp [outW, mkStrongVerState_naOut]
    · simp only [hz, ↓reduceIte]
      have hne_val : z.val ≠ (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val :=
        fun hv => hz (Fin.ext hv)
      unfold mkStrongVerState; dsimp only
      by_cases h0 : z.val < baseSelWires M q w L r₀
      · simp only [h0, ↓reduceDIte]
        by_cases h1w : z.val = (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val
        · rw [ite_eq_left h1w, ite_eq_left h1w]
        · rw [ite_eq_right h1w, ite_eq_right h1w, ite_eq_right hne_val, ite_eq_right hne_val]
      · simp only [h0, ↓reduceDIte]
  let c_star : Fin (m + 1) := ⟨stayCount m rec, Nat.lt_succ_of_le (stayCount_le m rec)⟩
  have hdp_last : ∀ c : Fin (m + 1),
      dpBitsOf rec (Fin.last m, c) = decide (c = c_star) := by
    intro c
    unfold dpBitsOf
    apply Bool.decide_congr
    have hfilt_eq :
        (Finset.univ.filter fun i : Fin m =>
          i.val < (Fin.last m).val ∧ stayBitsOf rec i = true) =
        (Finset.univ.filter fun i : Fin m => stayBitsOf rec i = true) := by
      ext i; simp [Fin.val_last]
    rw [hfilt_eq, card_stayBitsOf_eq_stayCount]
    exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
  let threshStep (c : Fin (m + 1)) : Results.PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    if k_thresh ≤ c.val then
      [.cnot (mwDPWire M q w L r₀ T N_half (Fin.last m, c)) outW
        (fin_ne_of_val_ne (by
          have hout : outW.val < baseSelWires M q w L r₀ :=
            (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).isLt
          simp only [mwDPWire, Results.PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega))]
    else []
  change Results.PerfectCompletenessQPCP.runClassicalCircuit
      ((List.finRange (m + 1)).flatMap threshStep) y_dp =
    finalStrongVerState k_thresh d rec p_out
  rw [runClassicalCircuit_flatMap_foldl]
  have hstep_ob : ∀ (c : Fin (m + 1)) (ob : Bool),
      Results.PerfectCompletenessQPCP.runClassicalCircuit (threshStep c)
        (mkStrongVerState d false ob rec (stayBitsOf rec) (dpBitsOf rec) p_out.1 p_out.2) =
      mkStrongVerState d false
        (if c = c_star ∧ k_thresh ≤ c.val then !ob else ob)
        rec (stayBitsOf rec) (dpBitsOf rec) p_out.1 p_out.2 := by
    intro c ob
    dsimp only [threshStep]
    by_cases hkc : k_thresh ≤ c.val
    · simp only [hkc, ↓reduceIte, Results.PerfectCompletenessQPCP.runClassicalCircuit_cons,
        Results.PerfectCompletenessQPCP.runClassicalCircuit_nil]
      change Results.PerfectCompletenessQPCP.updateWire _ outW _ = _
      rw [mkStrongVerState_mwDP, mkStrongVerState_naOut, hdp_last c, hupd_out]
      by_cases hc : c = c_star
      · subst hc; simp
      · simp [hc]
    · simp [hkc, Results.PerfectCompletenessQPCP.runClassicalCircuit_nil]
  have hfold_no : ∀ (l : List (Fin (m + 1))), c_star ∉ l → ∀ ob : Bool,
      l.foldl
        (fun acc c => Results.PerfectCompletenessQPCP.runClassicalCircuit (threshStep c) acc)
        (mkStrongVerState d false ob rec (stayBitsOf rec) (dpBitsOf rec) p_out.1 p_out.2) =
      mkStrongVerState d false ob rec (stayBitsOf rec) (dpBitsOf rec) p_out.1 p_out.2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a tl ih =>
        intro hnot ob
        have hne : a ≠ c_star := fun h => hnot (h ▸ List.mem_cons_self)
        have hnot_tl : c_star ∉ tl := fun h => hnot (List.mem_cons_of_mem a h)
        simp only [List.foldl_cons, hstep_ob a ob, hne, false_and, ↓reduceIte]
        exact ih hnot_tl ob
  suffices hfold_in : ∀ (l : List (Fin (m + 1))), l.Nodup → c_star ∈ l → ∀ ob : Bool,
      l.foldl
        (fun acc c => Results.PerfectCompletenessQPCP.runClassicalCircuit (threshStep c) acc)
        (mkStrongVerState d false ob rec (stayBitsOf rec) (dpBitsOf rec) p_out.1 p_out.2) =
      mkStrongVerState d false
        (if k_thresh ≤ c_star.val then !ob else ob)
        rec (stayBitsOf rec) (dpBitsOf rec) p_out.1 p_out.2 by
    have hres := hfold_in (List.finRange (m + 1)) (List.nodup_finRange (m + 1))
      (List.mem_finRange c_star) false
    dsimp only [y_dp] at hres ⊢
    rw [hres]
    unfold finalStrongVerState
    by_cases hk : k_thresh ≤ stayCount m rec
    · have hk' : k_thresh ≤ c_star.val := hk
      rw [ite_eq_left hk', decide_eq_true hk]; rfl
    · have hk' : ¬ (k_thresh ≤ c_star.val) := hk
      rw [ite_eq_right hk', decide_eq_false hk]
  intro l
  induction l with
  | nil => intro _ hm; exact False.elim (List.not_mem_nil hm)
  | cons a tl ih =>
      intro hnd hm ob
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tl⟩
      by_cases hac : a = c_star
      · rw [List.foldl_cons, hac, hstep_ob c_star ob]
        simp only [true_and]
        exact hfold_no tl (hac ▸ ha_not) _
      · have hmem_tl : c_star ∈ tl := by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact False.elim (hac h1.symm)
          · exact h2
        simp only [List.foldl_cons, hstep_ob a ob, hac, false_and, ↓reduceIte]
        exact ih hnd_tl hmem_tl ob

/-- **Complete Matrix Evaluation of `verifyTemplateStrong`** starting from
`embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)`. -/
theorem evalTemplateCircuit_verifyTemplateStrong {M q w L r₀ T N_half : ℕ} (k_thresh : ℕ)
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (u_pf_in : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let W_wk := mwWorkWidth q w L r₀ T
    let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
    let P₀_sub := ancillaInitProj (ι := QubitBasis q') (zeroQubits W_wk)
    let P₁_sub := mwP1Sub r₀ T N_half V d
    let V₀_sub := ancillaInitEmbed (ι := QubitBasis q') (zeroQubits W_wk)
    (∀ y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half),
      (∀ (rec : Fin (2 * N_half) → Bool) (p_out : QubitBasis W_wk × QubitBasis q'),
        y ≠ finalStrongVerState k_thresh d rec p_out) →
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (verifyTemplateStrong M q w L r₀ T N_half k_thresh)
        y (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) = 0) ∧
    (∀ (rec : Fin (2 * N_half) → Bool) (p_out : QubitBasis W_wk × QubitBasis q'),
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (verifyTemplateStrong M q w L r₀ T N_half k_thresh)
        (finalStrongVerState k_thresh d rec p_out)
        (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) =
      (mwStepsOp P₀_sub P₁_sub (2 * N_half) rec * V₀_sub) p_out u_pf_in) := by
  classical
  intro W_wk q' P₀_sub P₁_sub V₀_sub
  let m := 2 * N_half
  have hall := evalTemplateCircuit_mwDeferredSteps_prefix (T := T) V d hd u_pf_in m (le_refl m)
  have htake_m : (List.finRange m).take m = List.finRange m :=
    List.take_of_length_le (by simp [List.length_finRange])
  dsimp only at hall
  rw [htake_m] at hall
  have hclS := isClassicalCircuit_mwSuffixCircuit M q w L r₀ T N_half k_thresh
  let embFull : ((Fin m → Bool) × (QubitBasis W_wk × QubitBasis q')) ↪
      QubitBasis (strongVerTotalWires M q w L r₀ T N_half) :=
    { toFun := fun ⟨rec0, pm⟩ => embStep d rec0 pm
      inj' := fun ⟨r1, p1⟩ ⟨r2, p2⟩ h => by
        have h' : embStep d (embMeasPrefix m m (le_refl m) r1) p1 =
            embStep d (embMeasPrefix m m (le_refl m) r2) p2 := by
          simpa [embMeasPrefix_full] using h
        rcases embStep_embMeasPrefix_inj (le_refl m) d h' with ⟨hr, hp⟩
        exact Prod.ext hr hp }
  have hexpand : ∀ y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half),
      Results.PerfectCompletenessQPCP.evalTemplateCircuit V
        (verifyTemplateStrong M q w L r₀ T N_half k_thresh)
        y (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) =
      ∑ rec0 : Fin m → Bool, ∑ p_mid : QubitBasis W_wk × QubitBasis q',
        (if y = finalStrongVerState k_thresh d rec0 p_mid then (1 : ℂ) else 0) *
          (mwStepsOp P₀_sub P₁_sub m rec0 * V₀_sub) p_mid u_pf_in := by
    intro y
    rw [verifyTemplateStrong_eq_steps_append_suffix,
      Results.PerfectCompletenessQPCP.evalTemplateCircuit_append,
      Matrix.mul_apply]
    have hsub :
        (∑ mid : QubitBasis (strongVerTotalWires M q w L r₀ T N_half),
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            (mwSuffixCircuit M q w L r₀ T N_half k_thresh) y mid *
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            ((List.finRange m).flatMap (mwDeferredStepCircuit M q w L r₀ T N_half))
            mid (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in))) =
        ∑ mid ∈ Finset.univ.map embFull,
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            (mwSuffixCircuit M q w L r₀ T N_half k_thresh) y mid *
          Results.PerfectCompletenessQPCP.evalTemplateCircuit V
            ((List.finRange m).flatMap (mwDeferredStepCircuit M q w L r₀ T N_half))
            mid (embStep d (fun _ => false) (zeroQubits W_wk, u_pf_in)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun mid _ hnot => ?_
      have hout : ∀ (rec0 : Fin m → Bool) p_mid,
          mid ≠ embStep d (embMeasPrefix m m (le_refl m) rec0) p_mid := by
        intro rec0 p_mid hm
        rw [embMeasPrefix_full] at hm
        exact hnot (Finset.mem_map.mpr ⟨(rec0, p_mid), Finset.mem_univ _, hm.symm⟩)
      rw [hall.1 mid hout, mul_zero]
    rw [hsub, Finset.sum_map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun rec0 _ => Finset.sum_congr rfl fun p_mid _ => ?_
    have hemb_eq : embFull (rec0, p_mid) = embStep d rec0 p_mid := rfl
    have h2 := hall.2 rec0 p_mid
    rw [embMeasPrefix_full] at h2
    rw [hemb_eq, h2, Results.PerfectCompletenessQPCP.evalTemplateCircuit_of_isClassical V hclS]
    simp only [Matrix.of_apply]
    rw [runClassicalCircuit_mwSuffixCircuit_embStep k_thresh d rec0 p_mid]
  refine ⟨fun y hy => ?_, fun rec p_out => ?_⟩
  · rw [hexpand y]
    refine Finset.sum_eq_zero fun rec0 _ => Finset.sum_eq_zero fun p_mid _ => ?_
    rw [ite_eq_right_iff.mpr (fun heq => False.elim (hy rec0 p_mid heq)), zero_mul]
  · rw [hexpand (finalStrongVerState k_thresh d rec p_out)]
    rw [Finset.sum_eq_single rec
      (fun rec0 _ hne => Finset.sum_eq_zero fun p_mid _ => by
        have hne_y : finalStrongVerState k_thresh d rec p_out ≠
            finalStrongVerState k_thresh d rec0 p_mid :=
          fun heq => hne (congrArg Prod.fst
            (@finalStrongVerState_inj M q w L r₀ T N_half k_thresh d
              (rec, p_out) (rec0, p_mid) heq)).symm
        rw [ite_eq_right hne_y, zero_mul])
      (by simp)]
    rw [Finset.sum_eq_single p_out
      (fun p_mid _ hne => by
        have hne_y : finalStrongVerState k_thresh d rec p_out ≠
            finalStrongVerState k_thresh d rec p_mid :=
          fun heq => hne (congrArg Prod.snd
            (@finalStrongVerState_inj M q w L r₀ T N_half k_thresh d
              (rec, p_out) (rec, p_mid) heq)).symm
        rw [ite_eq_right hne_y, zero_mul])
      (by simp)]
    rw [ite_eq_left rfl, one_mul]

/-! ### `naOutcomeOp` Factorization, `acceptProbNA` Filter Trace, and Main Compiler Theorem -/

/-- Canonical final `NAWorkspace` state produced by `compileTemplateStrong` on valid dummy outcomes
`d`, measurement record `rec`, and final `mwWork` configuration `wk`. -/
def mkStrongFinalWorkspace {M q w L r₀ T N_half : ℕ} (k_thresh : ℕ)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (rec : Fin (2 * N_half) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T)) :
    Results.PerfectCompletenessQPCP.NAWorkspace
      (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) L
      (strongWorkspaceWidth M q w L r₀ T N_half) :=
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
  let w' := strongWorkspaceWidth M q w L r₀ T N_half
  Results.PerfectCompletenessQPCP.decodeNAWorkspaceWires q' L w'
    (fun z : Fin (strongSelTotalWires M q w L r₀ T N_half) =>
      finalStrongVerState (N_half := N_half) k_thresh d rec (wk, zeroQubits q')
        ⟨z.val, Nat.lt_of_lt_of_le z.isLt (strongSel_le_strongVer M q w L r₀ T N_half)⟩)

lemma mkStrongFinalWorkspace_out {M q w L r₀ T N_half : ℕ} (k_thresh : ℕ)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (rec : Fin (2 * N_half) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T)) :
    (mkStrongFinalWorkspace (M := M) k_thresh d rec wk).2.1 =
      decide (k_thresh ≤ stayCount (2 * N_half) rec) := by
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
  have hwire :
      (⟨q' * L, Nat.lt_of_lt_of_le
          (by change q' * L < q' * L + 1 + strongWorkspaceWidth M q w L r₀ T N_half; omega)
          (strongSel_le_strongVer M q w L r₀ T N_half)⟩ :
        Fin (strongVerTotalWires M q w L r₀ T N_half)) =
      strongVerNAOutWire M q w L r₀ T N_half := Fin.ext (by
    simp [strongVerNAOutWire, embBaseToStrongVer, Results.PerfectCompletenessQPCP.selNAOutWire,
      Results.PerfectCompletenessQPCP.offNAOut, q'])
  change finalStrongVerState (M := M) k_thresh d rec (wk, zeroQubits q') ⟨q' * L, _⟩ = _
  rw [hwire]
  exact mkStrongVerState_naOut _ _ _ _ _ _ _ _

lemma decodeNAVerifyWires_symm_mkStrongFinalWorkspace {M q w L r₀ T N_half : ℕ} (k_thresh : ℕ)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (rec : Fin (2 * N_half) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T))
    (u_pf : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    (Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv
        (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) L
        (strongWorkspaceWidth M q w L r₀ T N_half)).symm
      (mkStrongFinalWorkspace (M := M) k_thresh d rec wk, u_pf) =
    finalStrongVerState (M := M) k_thresh d rec (wk, u_pf) := by
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
  let w' := strongWorkspaceWidth M q w L r₀ T N_half
  let e_ws := Results.PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv q' L w'
  funext z
  dsimp only [Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv, Equiv.coe_fn_symm_mk]
  by_cases hz : z.val < q' * L + 1 + w'
  · rw [dite_eq_left hz]
    change e_ws.symm (e_ws (fun idx : Fin (strongSelTotalWires M q w L r₀ T N_half) =>
      finalStrongVerState (M := M) (N_half := N_half) k_thresh d rec (wk, zeroQubits q')
        ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (strongSel_le_strongVer M q w L r₀ T N_half)⟩))
      ⟨z.val, hz⟩ = _
    rw [e_ws.symm_apply_apply]
    have hidx : (⟨z.val, _⟩ : Fin (strongVerTotalWires M q w L r₀ T N_half)) = z := Fin.ext rfl
    rw [hidx]
    have hz_sel : z.val < strongSelTotalWires M q w L r₀ T N_half := hz
    unfold finalStrongVerState mkStrongVerState; dsimp only
    by_cases h0 : z.val < baseSelWires M q w L r₀
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      by_cases h1' : z.val < offCleanScr M q w L r₀ T
      · simp only [h1', ↓reduceDIte]
      · simp only [h1', ↓reduceDIte]
        by_cases h2 : z.val < offMwDeferred M q w L r₀ T
        · simp only [h2, ↓reduceDIte]
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : z.val < offMwStay M q w L r₀ T N_half
          · simp only [h3, ↓reduceDIte]
          · simp only [h3, ↓reduceDIte]
            by_cases h4 : z.val < offMwDP M q w L r₀ T N_half
            · simp only [h4, ↓reduceDIte]
            · simp only [h4, ↓reduceDIte, hz_sel]
  · rw [dite_eq_right hz]
    have hge : ¬ (z.val < strongSelTotalWires M q w L r₀ T N_half) := hz
    have h2_end := offMwDP_end M q w L r₀ T N_half
    unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork at h2_end
    have hn0 : ¬ (z.val < baseSelWires M q w L r₀) := by omega
    have hn1 : ¬ (z.val < offCleanScr M q w L r₀ T) := by unfold offCleanScr offMwWork; omega
    have hn2 : ¬ (z.val < offMwDeferred M q w L r₀ T) := by
      unfold offMwDeferred offCleanScr offMwWork; omega
    have hn3 : ¬ (z.val < offMwStay M q w L r₀ T N_half) := by
      unfold offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega
    have hn4 : ¬ (z.val < offMwDP M q w L r₀ T N_half) := by
      unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega
    unfold finalStrongVerState mkStrongVerState; dsimp only
    simp only [hn0, hn1, hn2, hn3, hn4, hge, ↓reduceDIte]

lemma decodeNAVerifyWires_symm_strongSelFinalBits {M q w L r₀ T N_half : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (u_pf_in : QubitBasis (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
    let w' := strongWorkspaceWidth M q w L r₀ T N_half
    (Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv q' L w').symm
      (Results.PerfectCompletenessQPCP.decodeNAWorkspaceWires q' L w'
        (strongSelFinalBits M q w L r₀ T N_half d), u_pf_in) =
    embStep d (fun _ => false) (zeroQubits (mwWorkWidth q w L r₀ T), u_pf_in) := by
  intro q' w'
  let e_ws := Results.PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv q' L w'
  have hp_props := Results.PerfectCompletenessQPCP.selFinalBits_props 0 rfl hML d hd
  funext z
  dsimp only [Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv, Equiv.coe_fn_symm_mk]
  by_cases hz : z.val < q' * L + 1 + w'
  · rw [dite_eq_left hz]
    change e_ws.symm (e_ws (strongSelFinalBits M q w L r₀ T N_half d)) ⟨z.val, hz⟩ = _
    rw [e_ws.symm_apply_apply, embStep_apply]
    have hz_sel : z.val < strongSelTotalWires M q w L r₀ T N_half := hz
    unfold strongSelFinalBits mkStrongVerState; dsimp only
    by_cases h0 : z.val < baseSelWires M q w L r₀
    · simp only [h0, ↓reduceDIte]
      have hw : (⟨z.val, hz⟩ : Fin (strongSelTotalWires M q w L r₀ T N_half)) =
          embBaseToStrongSel M q w L r₀ T N_half ⟨z.val, h0⟩ := rfl
      rw [hw, Results.PerfectCompletenessQPCP.mergeWires_wires]
      by_cases hone : z.val = (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val
      · rw [ite_eq_left hone]
        have h1 : (⟨z.val, h0⟩ : Fin (baseSelWires M q w L r₀)) =
            Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0 := Fin.ext hone
        rw [h1]; exact hp_props.2.2.2.2.2.1
      · rw [ite_eq_right hone]
        by_cases hout : z.val = (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val
        · rw [ite_eq_left hout]
          have h2 : (⟨z.val, h0⟩ : Fin (baseSelWires M q w L r₀)) =
              Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0 := Fin.ext hout
          rw [h2]; exact hp_props.2.2.2.2.1
        · rw [ite_eq_right hout]
    · simp only [h0, ↓reduceDIte]
      have hnot_base : ∀ b : Fin (baseSelWires M q w L r₀),
          embBaseToStrongSel M q w L r₀ T N_half b ≠ ⟨z.val, hz⟩ :=
        fun b hb => h0 (by have := congrArg Fin.val hb; dsimp [embBaseToStrongSel] at this; omega)
      have hc := Results.PerfectCompletenessQPCP.mergeWires_compl
        (embBaseToStrongSel M q w L r₀ T N_half)
        (Results.PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d) (fun _ => false)
        ⟨⟨z.val, hz⟩, hnot_base⟩
      change Results.PerfectCompletenessQPCP.mergeWires _ _ _ (⟨⟨z.val, hz⟩, hnot_base⟩ :
          Results.PerfectCompletenessQPCP.ComplWires _).1 = _
      rw [hc]
      by_cases h1 : z.val < offCleanScr M q w L r₀ T
      · simp [h1, zeroQubits]
      · by_cases h2 : z.val < offMwDeferred M q w L r₀ T
        · simp [h1, h2]
        · by_cases h3 : z.val < offMwStay M q w L r₀ T N_half
          · simp [h1, h2, h3]
          · by_cases h4 : z.val < offMwDP M q w L r₀ T N_half
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4, hz_sel]
  · rw [dite_eq_right hz, embStep_apply]
    have hge : ¬ (z.val < strongSelTotalWires M q w L r₀ T N_half) := hz
    have h2_end := offMwDP_end M q w L r₀ T N_half
    unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork at h2_end
    have hn0 : ¬ (z.val < baseSelWires M q w L r₀) := by omega
    have hn1 : ¬ (z.val < offCleanScr M q w L r₀ T) := by unfold offCleanScr offMwWork; omega
    have hn2 : ¬ (z.val < offMwDeferred M q w L r₀ T) := by
      unfold offMwDeferred offCleanScr offMwWork; omega
    have hn3 : ¬ (z.val < offMwStay M q w L r₀ T N_half) := by
      unfold offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega
    have hn4 : ¬ (z.val < offMwDP M q w L r₀ T N_half) := by
      unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega
    unfold mkStrongVerState; dsimp only
    simp only [hn0, hn1, hn2, hn3, hn4, hge, ↓reduceDIte]
    rfl

/-- Branch index type `(d_valid, rec, wk)` indexing all non-zero output workspace states of
`compileTemplateStrong`. -/
abbrev StrongBranchIdx (M q w L r₀ T N_half : ℕ) : Type :=
  (Fin (2 ^ r₀) →
    { d_r : QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) //
      Results.PerfectCompletenessQPCP.ValidDummyOutcome M d_r }) ×
  (Fin (2 * N_half) → Bool) ×
  QubitBasis (mwWorkWidth q w L r₀ T)

def mkBranchStrongWorkspace {M q w L r₀ T N_half : ℕ} (k_thresh : ℕ)
    (b : StrongBranchIdx M q w L r₀ T N_half) :
    Results.PerfectCompletenessQPCP.NAWorkspace
      (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) L
      (strongWorkspaceWidth M q w L r₀ T N_half) :=
  mkStrongFinalWorkspace (M := M) k_thresh (fun r => (b.1 r).1) b.2.1 b.2.2

lemma mkBranchStrongWorkspace_inj {M q w L r₀ T N_half : ℕ} (k_thresh : ℕ)
    (hML : M ≤ 2 ^ L) :
    Function.Injective
      (mkBranchStrongWorkspace (M := M) (q := q) (w := w) (L := L)
        (r₀ := r₀) (T := T) (N_half := N_half) k_thresh) := by
  intro ⟨d₁, rec₁, wk₁⟩ ⟨d₂, rec₂, wk₂⟩ h
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
  let w' := strongWorkspaceWidth M q w L r₀ T N_half
  let e_ws := Results.PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv q' L w'
  have hbits :
      (fun z : Fin (strongSelTotalWires M q w L r₀ T N_half) =>
        finalStrongVerState (M := M) (N_half := N_half) k_thresh (fun r => (d₁ r).1) rec₁
          (wk₁, zeroQubits q')
          ⟨z.val, Nat.lt_of_lt_of_le z.isLt (strongSel_le_strongVer M q w L r₀ T N_half)⟩) =
      (fun z : Fin (strongSelTotalWires M q w L r₀ T N_half) =>
        finalStrongVerState (M := M) (N_half := N_half) k_thresh (fun r => (d₂ r).1) rec₂
          (wk₂, zeroQubits q')
          ⟨z.val, Nat.lt_of_lt_of_le z.isLt (strongSel_le_strongVer M q w L r₀ T N_half)⟩) := by
    have h0 := congrArg e_ws.symm h
    change e_ws.symm (e_ws _) = e_ws.symm (e_ws _) at h0
    rwa [e_ws.symm_apply_apply, e_ws.symm_apply_apply] at h0
  have hd_eq : d₁ = d₂ := by
    funext r
    apply Subtype.ext
    funext u
    let db := Results.PerfectCompletenessQPCP.selDummyBlockWire M q w L (2 ^ r₀) 0 r u
    have hlt_base : db.val < baseSelWires M q w L r₀ := db.isLt
    have hlt_sel : db.val < strongSelTotalWires M q w L r₀ T N_half :=
      Nat.lt_of_lt_of_le hlt_base (baseSelWires_le_strongSel M q w L r₀ T N_half)
    have hne_one : db.val ≠ (Results.PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val := by
      simp only [db, Results.PerfectCompletenessQPCP.selDummyBlockWire, Results.PerfectCompletenessQPCP.selOneWire,
        Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold Results.PerfectCompletenessQPCP.offSelDummy Results.PerfectCompletenessQPCP.offCtrlConsts; omega
    have hne_out : db.val ≠ (Results.PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val := by
      simp only [db, Results.PerfectCompletenessQPCP.selDummyBlockWire, Results.PerfectCompletenessQPCP.selNAOutWire,
        Results.PerfectCompletenessQPCP.mkBlockWire_val]
      unfold Results.PerfectCompletenessQPCP.offSelDummy Results.PerfectCompletenessQPCP.offCtrlConsts
        Results.PerfectCompletenessQPCP.offNAOut; omega
    have hw := congrFun hbits ⟨db.val, hlt_sel⟩
    dsimp only [finalStrongVerState] at hw
    unfold mkStrongVerState at hw; dsimp only at hw
    simp only [hlt_base, ↓reduceDIte, hne_one, hne_out, ↓reduceIte] at hw
    have hdb_fin : (⟨db.val, hlt_base⟩ : Fin (baseSelWires M q w L r₀)) = db := Fin.ext rfl
    rw [hdb_fin,
      (Results.PerfectCompletenessQPCP.selFinalBits_props 0 rfl hML
        (fun r' => (d₁ r').1) (fun r' => (d₁ r').2)).1 r u,
      (Results.PerfectCompletenessQPCP.selFinalBits_props 0 rfl hML
        (fun r' => (d₂ r').1) (fun r' => (d₂ r').2)).1 r u] at hw
    exact hw
  subst hd_eq
  have hver_eq :
      finalStrongVerState (N_half := N_half) k_thresh (fun r => (d₁ r).1) rec₁ (wk₁, zeroQubits q') =
        finalStrongVerState (N_half := N_half) k_thresh (fun r => (d₁ r).1) rec₂ (wk₂, zeroQubits q') := by
    rw [← decodeNAVerifyWires_symm_mkStrongFinalWorkspace,
      ← decodeNAVerifyWires_symm_mkStrongFinalWorkspace]
    exact congrArg (fun ws =>
      (Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv q' L w').symm (ws, zeroQubits q')) h
  have hinj := @finalStrongVerState_inj M q w L r₀ T N_half k_thresh (fun r => (d₁ r).1)
    (rec₁, (wk₁, zeroQubits q')) (rec₂, (wk₂, zeroQubits q')) hver_eq
  have hrec_eq : rec₁ = rec₂ := congrArg Prod.fst hinj
  have hwk_eq : wk₁ = wk₂ := congrArg (fun p => p.2.1) hinj
  subst hrec_eq; subst hwk_eq; rfl

/-- Exact branch-by-branch matrix evaluation of `naOutcomeOp (compileTemplateStrong ...) J true`. -/
theorem naOutcomeOp_compileTemplateStrong_true {M q w L : ℕ} (r₀ T N_half k_thresh : ℕ)
    (V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (hvalid : Results.PerfectCompletenessQPCP.ValidDistinctQueries V)
    (J : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) ↪ Fin M)
    (ws_out : Results.PerfectCompletenessQPCP.NAWorkspace
      (Results.PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) L
      (strongWorkspaceWidth M q w L r₀ T N_half))
    (p_out p_in : QubitBasis M) :
    let R := 2 ^ r₀
    let m := 2 * N_half
    let W_wk := mwWorkWidth q w L r₀ T
    let q' := Results.PerfectCompletenessQPCP.compiledQueryCount M q R
    let V_T := compileTemplateStrong r₀ T N_half k_thresh V
    ((∀ b : StrongBranchIdx M q w L r₀ T N_half,
        ws_out ≠ mkBranchStrongWorkspace k_thresh b) →
      Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true (ws_out, p_out) p_in = 0) ∧
    (∀ b : StrongBranchIdx M q w L r₀ T N_half,
      let d_raw := fun r : Fin R => (b.1 r).1
      let hd := fun r : Fin R => (b.1 r).2
      let P₀_sub := ancillaInitProj (ι := QubitBasis q') (zeroQubits W_wk)
      let P₁_sub := mwP1Sub r₀ T N_half V d_raw
      let V₀_M := ancillaInitEmbed (ι := QubitBasis M) (zeroQubits W_wk)
      Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true
        (mkBranchStrongWorkspace k_thresh b, p_out) p_in =
      if Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_raw hd = J ∧
          k_thresh ≤ stayCount m b.2.1 then
        (∏ r : Fin R, Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_raw r)) *
          (Results.PerfectCompletenessQPCP.embedLocalOp J (mwStepsOp P₀_sub P₁_sub m b.2.1) * V₀_M)
            (b.2.2, p_out) p_in
      else 0) := by
  classical
  intro R m W_wk q' V_T
  let w' := strongWorkspaceWidth M q w L r₀ T N_half
  let e_ws := Results.PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv q' L w'
  let e_ver := Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv q' L w'
  -- Step 1: evaluate `((naTupleProj * selectUnitary) ⊗ 1_M) * workspaceInitEmbed`
  have hSJ : ∀ (ws_m : Results.PerfectCompletenessQPCP.NAWorkspace q' L w') (pm : QubitBasis M),
      (((Results.PerfectCompletenessQPCP.naTupleProj q' L w' J * V_T.selectUnitary) ⊗ₖ
        (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
        Results.PerfectCompletenessQPCP.workspaceInitEmbed
          (Results.PerfectCompletenessQPCP.initNAWorkspace q' L w') M)
        (ws_m, pm) p_in =
      if pm = p_in then
        let x_m := e_ws.symm ws_m
        let d_m : Fin R → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
          fun r u => x_m (embBaseToStrongSel M q w L r₀ T N_half
            (Results.PerfectCompletenessQPCP.selDummyBlockWire M q w L R 0 r u))
        if hd_m : ∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d_m r) then
          if ws_m = e_ws (strongSelFinalBits M q w L r₀ T N_half d_m) ∧
              Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_m hd_m = J then
            ∏ r : Fin R, Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_m r)
          else 0
        else 0
      else 0 := by
    intro ws_m pm
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (Results.PerfectCompletenessQPCP.initNAWorkspace q' L w')
      (fun w₀ _ hw₀ => Finset.sum_eq_zero fun q₀ _ => by
        simp [Results.PerfectCompletenessQPCP.workspaceInitEmbed, hw₀])
      (by simp)]
    rw [Finset.sum_eq_single p_in
      (fun q₀ _ hq₀ => by simp [Results.PerfectCompletenessQPCP.workspaceInitEmbed, hq₀])
      (by simp)]
    simp only [Results.PerfectCompletenessQPCP.workspaceInitEmbed, Matrix.of_apply, true_and, ↓reduceIte,
      mul_one, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hpm : pm = p_in
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hpm)),
          ite_eq_left_iff.mpr (fun hn => False.elim (hn hpm)), mul_one]
      simp only [Results.PerfectCompletenessQPCP.naTupleProj, Results.PerfectCompletenessQPCP.naRawTupleProj,
        Matrix.diagonal_mul]
      have hinit : e_ws.symm (Results.PerfectCompletenessQPCP.initNAWorkspace q' L w') =
          Results.PerfectCompletenessQPCP.zeroQubits (strongSelTotalWires M q w L r₀ T N_half) := by
        apply e_ws.injective; rw [e_ws.apply_symm_apply]; rfl
      change (if ws_m.1 = _ then (1 : ℂ) else 0) *
          (Matrix.reindex e_ws e_ws
            (Results.PerfectCompletenessQPCP.evalTemplateCircuit V
              (selectTemplateStrong M q w L r₀ T N_half)))
            ws_m (Results.PerfectCompletenessQPCP.initNAWorkspace q' L w') = _
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hinit,
        evalTemplateCircuit_selectTemplateStrong r₀ T N_half V hvalid (e_ws.symm ws_m)]
      let x_m := e_ws.symm ws_m
      let d_m : Fin R → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
        fun r u => x_m (embBaseToStrongSel M q w L r₀ T N_half
          (Results.PerfectCompletenessQPCP.selDummyBlockWire M q w L R 0 r u))
      dsimp only
      by_cases hd_m : ∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d_m r)
      · rw [dite_eq_left hd_m]
        by_cases hws_eq : x_m = strongSelFinalBits M q w L r₀ T N_half d_m
        · have hws_m : ws_m = e_ws (strongSelFinalBits M q w L r₀ T N_half d_m) := by
            rw [← hws_eq]; exact (e_ws.apply_symm_apply ws_m).symm
          have hcond_sel : (∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d_m r)) ∧
              x_m = strongSelFinalBits M q w L r₀ T N_half d_m := ⟨hd_m, hws_eq⟩
          rw [ite_eq_left hcond_sel]
          have hraw_iff :
              (ws_m.1 = fun a => Results.PerfectCompletenessQPCP.natToBitVec L (J a).val) ↔
              Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_m hd_m = J := by
            have hws1 : ws_m.1 = fun a => Results.PerfectCompletenessQPCP.natToBitVec L
                ((Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_m hd_m) a).val := by
              rw [hws_m, ← Results.PerfectCompletenessQPCP.selFinalBits_naQuery_eq 0 V.hML d_m hd_m]
              funext a bit
              dsimp [e_ws, Results.PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv,
                Results.PerfectCompletenessQPCP.decodeNAWorkspaceWires, strongSelFinalBits]
              have hlt : a.val * L + bit.val < baseSelWires M q w L r₀ := by
                simpa [Results.PerfectCompletenessQPCP.selNAQueryWire] using
                  (Results.PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
              have h1 : (⟨a.val * L + bit.val, _⟩ : Fin (q' * L + 1 + w')) =
                  embBaseToStrongSel M q w L r₀ T N_half ⟨a.val * L + bit.val, hlt⟩ := rfl
              rw [h1, Results.PerfectCompletenessQPCP.mergeWires_wires]
            rw [hws1]
            constructor
            · intro hraw
              ext a
              have ha := congrFun hraw a
              have h1 := Results.PerfectCompletenessQPCP.bitVecToNat_natToBitVec
                (Nat.lt_of_lt_of_le
                  ((Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_m hd_m) a).isLt V.hML)
              have h2 := Results.PerfectCompletenessQPCP.bitVecToNat_natToBitVec
                (Nat.lt_of_lt_of_le (J a).isLt V.hML)
              rw [← h1, ha, h2]
            · intro hJ; rw [hJ]
          by_cases hJ : Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_m hd_m = J
          · rw [ite_eq_left (hraw_iff.mpr hJ), ite_eq_left ⟨hws_m, hJ⟩, one_mul]
          · rw [ite_eq_right (fun hn => hJ (hraw_iff.mp hn)), ite_eq_right (fun hn => hJ hn.2), zero_mul]
        · have hnot_ws : ws_m ≠ e_ws (strongSelFinalBits M q w L r₀ T N_half d_m) :=
            fun h => hws_eq (by dsimp [x_m]; rw [h, e_ws.symm_apply_apply])
          have h2_zero :
              (if (∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d_m r)) ∧
                  x_m = strongSelFinalBits M q w L r₀ T N_half d_m then
                ∏ r : Fin R, Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_m r)
               else 0) = 0 := ite_eq_right (fun hn => hws_eq hn.2)
          rw [h2_zero, mul_zero, eq_comm]
          exact ite_eq_right (fun hn => hnot_ws hn.1)
      · rw [dite_eq_right hd_m]
        have h2_zero :
            (if (∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d_m r)) ∧
                x_m = strongSelFinalBits M q w L r₀ T N_half d_m then
              ∏ r : Fin R, Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_m r)
             else 0) = 0 := ite_eq_right (fun hn => hd_m hn.1)
        rw [h2_zero, mul_zero]
    · rw [ite_eq_right hpm, ite_eq_right hpm, mul_zero]
  -- Step 2: expand `naOutcomeOp V_T J true (ws_0, p_out) p_in`
  have hmain : ∀ ws_0 : Results.PerfectCompletenessQPCP.NAWorkspace q' L w',
      Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true (ws_0, p_out) p_in =
        if ws_0.2.1 = true then
          ∑ ws_m : Results.PerfectCompletenessQPCP.NAWorkspace q' L w',
            Results.PerfectCompletenessQPCP.embedLocalOp J V_T.verifyUnitary (ws_0, p_out) (ws_m, p_in) *
              (((Results.PerfectCompletenessQPCP.naTupleProj q' L w' J * V_T.selectUnitary) ⊗ₖ
                (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
                Results.PerfectCompletenessQPCP.workspaceInitEmbed
                  (Results.PerfectCompletenessQPCP.initNAWorkspace q' L w') M) (ws_m, p_in) p_in
        else 0 := by
    intro ws_0
    unfold Results.PerfectCompletenessQPCP.naOutcomeOp
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ws_0
      (fun w₁ _ hw₁ => Finset.sum_eq_zero fun q₁ _ => by
        simp [Matrix.kroneckerMap_apply, Results.PerfectCompletenessQPCP.naOutProj, hw₁.symm])
      (by simp)]
    rw [Finset.sum_eq_single p_out
      (fun q₁ _ hq₁ => by
        simp [Matrix.kroneckerMap_apply, hq₁.symm])
      (by simp)]
    simp only [Matrix.kroneckerMap_apply, Results.PerfectCompletenessQPCP.naOutProj,
      Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply, mul_one]
    by_cases hout : ws_0.2.1 = true
    · rw [ite_eq_left hout, ite_eq_left hout, one_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ws_m _ => ?_
      rw [Finset.sum_eq_single p_in
        (fun pm _ hne => by
          rw [hSJ ws_m pm, ite_eq_right hne, mul_zero])
        (by simp)]
    · rw [ite_eq_right hout, ite_eq_right hout, zero_mul]
  -- Step 3: evaluate `embedLocalOp J V_T.verifyUnitary (ws_0, p_out) (e_ws (strongSelFinalBits d), p_in)`
  have hread_d_strongSel : ∀ (d : Fin R → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L))
      (hd : ∀ r, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d r)),
      (fun (r : Fin R) (u : Fin (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) =>
        (e_ws.symm (e_ws (strongSelFinalBits M q w L r₀ T N_half d)))
          (embBaseToStrongSel M q w L r₀ T N_half
            (Results.PerfectCompletenessQPCP.selDummyBlockWire M q w L R 0 r u))) = d := by
    intro d hd
    funext r u
    rw [e_ws.symm_apply_apply]
    unfold strongSelFinalBits
    rw [Results.PerfectCompletenessQPCP.mergeWires_wires]
    exact (Results.PerfectCompletenessQPCP.selFinalBits_props 0 rfl V.hML d hd).1 r u
  refine ⟨fun hnotin => ?_, fun b => ?_⟩
  · rw [hmain ws_out]
    by_cases ha : ws_out.2.1 = true
    · rw [ite_eq_left ha]
      refine Finset.sum_eq_zero fun ws_m _ => ?_
      rw [hSJ ws_m p_in, ite_eq_left rfl]
      let x_m := e_ws.symm ws_m
      let d_m : Fin R → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
        fun r u => x_m (embBaseToStrongSel M q w L r₀ T N_half
          (Results.PerfectCompletenessQPCP.selDummyBlockWire M q w L R 0 r u))
      dsimp only
      by_cases hd_m : ∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d_m r)
      · rw [dite_eq_left hd_m]
        by_cases hws_m : ws_m = e_ws (strongSelFinalBits M q w L r₀ T N_half d_m) ∧
            Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_m hd_m = J
        · suffices hfirst : Results.PerfectCompletenessQPCP.embedLocalOp J V_T.verifyUnitary
              (ws_out, p_out) (ws_m, p_in) = 0 by rw [hfirst, zero_mul]
          rw [hws_m.1]
          unfold Results.PerfectCompletenessQPCP.embedLocalOp
          simp only [Matrix.of_apply]
          by_cases hcompl : ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j
          · rw [ite_eq_left hcompl]
            change (Matrix.reindex e_ver e_ver
                (Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                  (verifyTemplateStrong M q w L r₀ T N_half k_thresh)))
                (ws_out, fun a => p_out (J a))
                (e_ws (strongSelFinalBits M q w L r₀ T N_half d_m), fun a => p_in (J a)) = 0
            rw [Matrix.reindex_apply, Matrix.submatrix_apply,
              show e_ws (strongSelFinalBits M q w L r₀ T N_half d_m) =
                Results.PerfectCompletenessQPCP.decodeNAWorkspaceWires q' L w'
                  (strongSelFinalBits M q w L r₀ T N_half d_m) from rfl,
              decodeNAVerifyWires_symm_strongSelFinalBits V.hML d_m hd_m (fun a => p_in (J a))]
            have hver := evalTemplateCircuit_verifyTemplateStrong (T := T) (N_half := N_half) k_thresh V d_m hd_m
              (fun a => p_in (J a))
            have hnot_ver : ∀ (rec : Fin m → Bool) (p_pair : QubitBasis W_wk × QubitBasis q'),
                e_ver.symm (ws_out, fun a => p_out (J a)) ≠
                  finalStrongVerState k_thresh d_m rec p_pair := by
              intro rec ⟨wk, up⟩ heq
              let b₀ : StrongBranchIdx M q w L r₀ T N_half :=
                (fun r => ⟨d_m r, hd_m r⟩, rec, wk)
              apply hnotin b₀
              apply e_ws.symm.injective
              funext z
              have hz_lt : z.val < q' * L + 1 + w' := z.isLt
              have h1 := congrFun heq ⟨z.val, Nat.lt_of_lt_of_le z.isLt
                (strongSel_le_strongVer M q w L r₀ T N_half)⟩
              dsimp only [e_ver, Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv,
                Equiv.coe_fn_symm_mk] at h1
              rw [dite_eq_left hz_lt] at h1
              have h2 := congrFun (decodeNAVerifyWires_symm_mkStrongFinalWorkspace
                (N_half := N_half) k_thresh d_m rec wk up)
                ⟨z.val, Nat.lt_of_lt_of_le z.isLt
                  (strongSel_le_strongVer M q w L r₀ T N_half)⟩
              dsimp only [Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv,
                Equiv.coe_fn_symm_mk] at h2
              rw [dite_eq_left hz_lt] at h2
              exact h1.trans h2.symm
            exact hver.1 _ hnot_ver
          · rw [ite_eq_right hcompl]
        · rw [ite_eq_right hws_m, mul_zero]
      · rw [dite_eq_right hd_m, mul_zero]
    · rw [ite_eq_right ha]
  · rcases b with ⟨d_val, rec, wk⟩
    let d_raw : Fin R → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
      fun r => (d_val r).1
    have hd : ∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d_raw r) :=
      fun r => (d_val r).2
    let P₀_sub := ancillaInitProj (ι := QubitBasis q') (zeroQubits W_wk)
    let P₁_sub := mwP1Sub r₀ T N_half V d_raw
    let V₀_sub := ancillaInitEmbed (ι := QubitBasis q') (zeroQubits W_wk)
    let V₀_M := ancillaInitEmbed (ι := QubitBasis M) (zeroQubits W_wk)
    rw [hmain (mkBranchStrongWorkspace k_thresh (d_val, rec, wk))]
    change (if (mkStrongFinalWorkspace (M := M) k_thresh d_raw rec wk).2.1 = true then _ else 0) = _
    rw [mkStrongFinalWorkspace_out]
    by_cases hstay : k_thresh ≤ stayCount m rec
    · have hstay_dec : decide (k_thresh ≤ stayCount m rec) = true := decide_eq_true hstay
      rw [ite_eq_left hstay_dec]
      let ws_t := e_ws (strongSelFinalBits M q w L r₀ T N_half d_raw)
      rw [Finset.sum_eq_single ws_t
        (fun ws_m _ hne => by
          rw [hSJ ws_m p_in, ite_eq_left rfl]
          let x_m := e_ws.symm ws_m
          let d_m : Fin R → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
            fun r u => x_m (embBaseToStrongSel M q w L r₀ T N_half
              (Results.PerfectCompletenessQPCP.selDummyBlockWire M q w L R 0 r u))
          dsimp only
          by_cases hd_m : ∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d_m r)
          · rw [dite_eq_left hd_m]
            by_cases hws_m : ws_m = e_ws (strongSelFinalBits M q w L r₀ T N_half d_m) ∧
                Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_m hd_m = J
            · suffices hfirst : Results.PerfectCompletenessQPCP.embedLocalOp J V_T.verifyUnitary
                  (mkBranchStrongWorkspace k_thresh (d_val, rec, wk), p_out) (ws_m, p_in) = 0 by
                rw [hfirst, zero_mul]
              rw [hws_m.1]
              unfold Results.PerfectCompletenessQPCP.embedLocalOp
              simp only [Matrix.of_apply]
              by_cases hcompl : ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j
              · rw [ite_eq_left hcompl]
                change (Matrix.reindex e_ver e_ver
                    (Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                      (verifyTemplateStrong M q w L r₀ T N_half k_thresh)))
                    (mkBranchStrongWorkspace k_thresh (d_val, rec, wk), fun a => p_out (J a))
                    (e_ws (strongSelFinalBits M q w L r₀ T N_half d_m), fun a => p_in (J a)) = 0
                rw [Matrix.reindex_apply, Matrix.submatrix_apply,
                  show e_ws (strongSelFinalBits M q w L r₀ T N_half d_m) =
                    Results.PerfectCompletenessQPCP.decodeNAWorkspaceWires q' L w'
                      (strongSelFinalBits M q w L r₀ T N_half d_m) from rfl,
                  decodeNAVerifyWires_symm_strongSelFinalBits V.hML d_m hd_m (fun a => p_in (J a))]
                have hver := evalTemplateCircuit_verifyTemplateStrong (T := T) (N_half := N_half) k_thresh V d_m hd_m
                  (fun a => p_in (J a))
                have hnot_ver : ∀ (rec' : Fin m → Bool) (p_pair : QubitBasis W_wk × QubitBasis q'),
                    e_ver.symm (mkBranchStrongWorkspace k_thresh (d_val, rec, wk),
                      fun a => p_out (J a)) ≠
                      finalStrongVerState k_thresh d_m rec' p_pair := by
                  intro rec' ⟨wk', up'⟩ heq
                  have hws_eq : mkBranchStrongWorkspace k_thresh (d_val, rec, wk) =
                      mkBranchStrongWorkspace k_thresh
                        (fun r => ⟨d_m r, hd_m r⟩, rec', wk') := by
                    apply e_ws.symm.injective
                    funext z
                    have hz_lt : z.val < q' * L + 1 + w' := z.isLt
                    have h1 := congrFun heq ⟨z.val, Nat.lt_of_lt_of_le z.isLt
                      (strongSel_le_strongVer M q w L r₀ T N_half)⟩
                    dsimp only [e_ver, Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv,
                      Equiv.coe_fn_symm_mk] at h1
                    rw [dite_eq_left hz_lt] at h1
                    have h2 := congrFun (decodeNAVerifyWires_symm_mkStrongFinalWorkspace
                      (N_half := N_half) k_thresh d_m rec' wk' up')
                      ⟨z.val, Nat.lt_of_lt_of_le z.isLt
                        (strongSel_le_strongVer M q w L r₀ T N_half)⟩
                    dsimp only [Results.PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv,
                      Equiv.coe_fn_symm_mk] at h2
                    rw [dite_eq_left hz_lt] at h2
                    exact h1.trans h2.symm
                  have hd_val_eq := congrArg Prod.fst
                    (mkBranchStrongWorkspace_inj k_thresh V.hML hws_eq)
                  have hd_raw_eq : d_raw = d_m :=
                    funext fun r => congrArg Subtype.val (congrFun hd_val_eq r)
                  apply hne
                  rw [hws_m.1, ← hd_raw_eq]
                exact hver.1 _ hnot_ver
              · rw [ite_eq_right hcompl]
            · rw [ite_eq_right hws_m, mul_zero]
          · rw [dite_eq_right hd_m, mul_zero])
        (by simp)]
      -- Evaluate surviving `ws_t` term
      rw [hSJ ws_t p_in, ite_eq_left rfl]
      have hdm_t := hread_d_strongSel d_raw hd
      have hSJ_val :
          (let x_m := e_ws.symm ws_t
           let d_m : Fin R → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
             fun r u => x_m (embBaseToStrongSel M q w L r₀ T N_half
               (Results.PerfectCompletenessQPCP.selDummyBlockWire M q w L R 0 r u))
           if hd_m : ∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d_m r) then
             if ws_t = e_ws (strongSelFinalBits M q w L r₀ T N_half d_m) ∧
                 Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_m hd_m = J then
               ∏ r : Fin R, Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_m r)
             else 0
           else 0) =
          if Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_raw hd = J then
            ∏ r : Fin R, Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_raw r)
          else 0 := by
        let evalBr (d' : Fin R → QubitBasis (Results.PerfectCompletenessQPCP.dummyTrialWidth q w L)) : ℂ :=
          if hd' : ∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome M (d' r) then
            if ws_t = e_ws (strongSelFinalBits M q w L r₀ T N_half d') ∧
                Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d' hd' = J then
              ∏ r : Fin R, Results.PerfectCompletenessQPCP.dummyTrialAmp V (d' r)
            else 0
          else 0
        change evalBr (fun r u => (e_ws.symm ws_t)
            (embBaseToStrongSel M q w L r₀ T N_half
              (Results.PerfectCompletenessQPCP.selDummyBlockWire M q w L R 0 r u))) = _
        rw [hdm_t]
        dsimp only [evalBr]
        rw [dite_eq_left hd]
        have hws_t : ws_t = e_ws (strongSelFinalBits M q w L r₀ T N_half d_raw) := rfl
        by_cases hJ : Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_raw hd = J
        · rw [ite_eq_left ⟨hws_t, hJ⟩, ite_eq_left hJ]
        · rw [ite_eq_right (fun hn => hJ hn.2), ite_eq_right hJ]
      rw [hSJ_val]
      by_cases hJ : Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_raw hd = J
      · rw [ite_eq_left hJ, ite_eq_left ⟨hJ, hstay⟩, mul_comm]
        congr 1
        -- Show `embedLocalOp J V_T.verifyUnitary (...) = (embedLocalOp J (mwStepsOp ...) * V₀_M) ...`
        have hv0_entry :
            (Results.PerfectCompletenessQPCP.embedLocalOp J (mwStepsOp P₀_sub P₁_sub m rec) * V₀_M)
              (wk, p_out) p_in =
            if ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j then
              (mwStepsOp P₀_sub P₁_sub m rec * V₀_sub)
                (wk, fun a => p_out (J a)) (fun a => p_in (J a))
            else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (zeroQubits W_wk)
            (fun w₀ _ hw₀ => Finset.sum_eq_zero fun z₀ _ => by
              simp [V₀_M, ancillaInitEmbed, hw₀])
            (by simp)]
          rw [Finset.sum_eq_single p_in
            (fun z₀ _ hz₀ => by simp [V₀_M, ancillaInitEmbed, hz₀])
            (by simp)]
          simp only [V₀_M, ancillaInitEmbed, Matrix.of_apply, true_and, ↓reduceIte, mul_one]
          unfold Results.PerfectCompletenessQPCP.embedLocalOp
          simp only [Matrix.of_apply]
          by_cases hc : ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j
          · rw [ite_eq_left hc, ite_eq_left hc]
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (zeroQubits W_wk)
              (fun w₀ _ hw₀ => Finset.sum_eq_zero fun z₀ _ => by
                simp [V₀_sub, ancillaInitEmbed, hw₀])
              (by simp)]
            rw [Finset.sum_eq_single (fun a : Fin q' => p_in (J a))
              (fun z₀ _ hz₀ => by
                dsimp only [V₀_sub, ancillaInitEmbed, Matrix.of_apply]
                rw [ite_eq_right (fun hc_eq => hz₀ hc_eq.2), mul_zero])
              (by simp)]
            dsimp only [V₀_sub, ancillaInitEmbed, Matrix.of_apply]
            rw [ite_eq_left ⟨rfl, rfl⟩, mul_one]
          · rw [ite_eq_right hc, ite_eq_right hc]
        rw [hv0_entry]
        unfold Results.PerfectCompletenessQPCP.embedLocalOp
        simp only [Matrix.of_apply]
        by_cases hc : ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j
        · rw [ite_eq_left hc, ite_eq_left hc]
          change (Matrix.reindex e_ver e_ver
              (Results.PerfectCompletenessQPCP.evalTemplateCircuit V
                (verifyTemplateStrong M q w L r₀ T N_half k_thresh)))
              (mkStrongFinalWorkspace (M := M) k_thresh d_raw rec wk, fun a => p_out (J a))
              (e_ws (strongSelFinalBits M q w L r₀ T N_half d_raw), fun a => p_in (J a)) = _
          rw [Matrix.reindex_apply, Matrix.submatrix_apply,
            decodeNAVerifyWires_symm_mkStrongFinalWorkspace,
            show e_ws (strongSelFinalBits M q w L r₀ T N_half d_raw) =
              Results.PerfectCompletenessQPCP.decodeNAWorkspaceWires q' L w'
                (strongSelFinalBits M q w L r₀ T N_half d_raw) from rfl,
            decodeNAVerifyWires_symm_strongSelFinalBits V.hML d_raw hd (fun a => p_in (J a))]
          exact (evalTemplateCircuit_verifyTemplateStrong (T := T) (N_half := N_half) k_thresh V d_raw hd
            (fun a => p_in (J a))).2 rec (wk, fun a => p_out (J a))
        · rw [ite_eq_right hc, ite_eq_right hc]
      · rw [ite_eq_right hJ, mul_zero, ite_eq_right (fun hn => hJ hn.1)]
    · have hstay_dec : decide (k_thresh ≤ stayCount m rec) = false := decide_eq_false hstay
      have hnot_true : ¬ (decide (k_thresh ≤ stayCount m rec) = true) := by
        rw [hstay_dec]; decide
      rw [ite_eq_right hnot_true, ite_eq_right (fun hn => hstay hn.2)]

private lemma mwBinomFilterTrace_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℂ} (hEq : M₁ = M₂)
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (m k_thresh : ℕ) (ξ : DensityMatrix ι) :
    mwBinomFilterTrace hM₁ m k_thresh ξ = mwBinomFilterTrace hM₂ m k_thresh ξ := by
  subst hEq
  rfl

/-- Total acceptance Hamiltonian `H_NA = ∑_J A_Jᴴ A_J` of `compileTemplateStrong`. -/
def compiledAcceptHam {q : ℕ} (r₀ T N_half k_thresh : ℕ) (D : GateAdaptiveVerifier q) :
    Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ :=
  let V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier D.M q D.w D.L :=
    (toPCGateAdaptive D).toVerifier
  let V_T := compileTemplateStrong r₀ T N_half k_thresh V
  ∑ J : Fin (Results.PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀)) ↪ Fin D.M,
    (Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true)ᴴ *
      Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true

lemma compiledAcceptHam_posSemidef {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : GateAdaptiveVerifier q) :
    (compiledAcceptHam r₀ T N_half k_thresh D).PosSemidef :=
  posSemidef_sum_finset Finset.univ _ fun _ _ =>
    Matrix.posSemidef_conjTranspose_mul_self _

lemma compiledAcceptHam_trace_eq_acceptProbNA {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : GateAdaptiveVerifier q) (hvalid : D.ValidDistinctQueries)
    (ξ : DensityMatrix (QubitBasis D.M)) :
    (compiledAcceptHam r₀ T N_half k_thresh D * ξ.mat).trace.re =
      (compileGateStrong r₀ T N_half k_thresh D).acceptProbNA ξ := by
  rw [compileGateStrong_acceptProbNA_eq r₀ T N_half k_thresh D hvalid ξ]
  unfold compiledAcceptHam Results.PerfectCompletenessQPCP.NonAdaptiveQPCPVerifier.acceptProbNA
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rfl

/-- **Exact Marriott–Watrous Binomial Filter Trace Formula for `compiledAcceptHam`**:
connects the circuit-level operator `compiledAcceptHam r₀ T N_half k_thresh D` directly to the
expectation over `S : Fin (2 ^ r₀) → (Fin q ↪ Fin D.M)` of `mwBinomFilterTrace`. -/
theorem compiledAcceptHam_trace_eq_mwBinomFilter {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : GateAdaptiveVerifier q) (hvalid : D.ValidDistinctQueries)
    (ξ : DensityMatrix (QubitBasis D.M)) :
    let R := 2 ^ r₀
    let V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier D.M q D.w D.L :=
      (toPCGateAdaptive D).toVerifier
    let p := Results.PerfectCompletenessQPCP.dummyPathProb V
    let hp0 := Results.PerfectCompletenessQPCP.dummyPathProb_nonneg V
    let hp1 := Results.PerfectCompletenessQPCP.sum_dummyPathProb_eq_one V
      ((validDistinctQueries_iff_pc D).mp hvalid)
    let hE0 := scaledPathEffect_posSemidef D
    (compiledAcceptHam r₀ T N_half k_thresh D * ξ.mat).trace.re =
      ∑ S : Fin R → (Fin q ↪ Fin D.M),
        iidWeight R p S *
          mwBinomFilterTrace
            (empHam_scaled_trunc_posSemidef (q := q) (R := R) (T := T) hp0 hp1 hE0 S).isHermitian
            (2 * N_half) k_thresh ξ := by
  classical
  intro R V p hp0 hp1 hE0
  let m := 2 * N_half
  let W_wk := mwWorkWidth q D.w D.L r₀ T
  let W_d := Results.PerfectCompletenessQPCP.dummyTrialWidth q D.w D.L
  let q' := Results.PerfectCompletenessQPCP.compiledQueryCount D.M q R
  let w' := strongWorkspaceWidth D.M q D.w D.L r₀ T N_half
  let V_T := compileTemplateStrong r₀ T N_half k_thresh V
  have hvalidV : Results.PerfectCompletenessQPCP.ValidDistinctQueries V :=
    (validDistinctQueries_iff_pc D).mp hvalid
  let P₀_M := ancillaInitProj (ι := QubitBasis D.M) (zeroQubits W_wk)
  let V₀_M := ancillaInitEmbed (ι := QubitBasis D.M) (zeroQubits W_wk)
  let ValD := { d_r : QubitBasis W_d // Results.PerfectCompletenessQPCP.ValidDummyOutcome D.M d_r }
  -- Step 1: decompose `compiledAcceptHam` across `(d_val : Fin R → ValD, rec)`
  have hHam_decomp :
      compiledAcceptHam r₀ T N_half k_thresh D =
        ∑ d_val : Fin R → ValD,
          ((∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_val r).1‖ ^ 2 : ℝ) : ℂ) •
            (∑ rec ∈ Finset.univ.filter (fun r : Fin m → Bool => k_thresh ≤ stayCount m r),
              let d_raw := fun r => (d_val r).1
              let hd := fun r => (d_val r).2
              let J_d := Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_raw hd
              let P₁_M := Results.PerfectCompletenessQPCP.embedLocalOp J_d (mwP1Sub r₀ T N_half V d_raw)
              (mwStepsOp P₀_M P₁_M m rec * V₀_M)ᴴ * (mwStepsOp P₀_M P₁_M m rec * V₀_M)) := by
    ext p₁ p₂
    change (∑ J : Fin q' ↪ Fin D.M,
        ((Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true)ᴴ *
          Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true)) p₁ p₂ = _
    rw [Matrix.sum_apply,
      Finset.sum_congr rfl fun J _ => by rw [Matrix.mul_apply, Fintype.sum_prod_type],
      Finset.sum_comm]
    let embB : StrongBranchIdx D.M q D.w D.L r₀ T N_half ↪
        Results.PerfectCompletenessQPCP.NAWorkspace q' D.L w' :=
      ⟨mkBranchStrongWorkspace k_thresh, mkBranchStrongWorkspace_inj k_thresh V.hML⟩
    have hsub_ws :
        (∑ ws_out : Results.PerfectCompletenessQPCP.NAWorkspace q' D.L w',
          ∑ J : Fin q' ↪ Fin D.M, ∑ p_out : QubitBasis D.M,
            (Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true)ᴴ p₁ (ws_out, p_out) *
              Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true (ws_out, p_out) p₂) =
        ∑ ws_out ∈ Finset.univ.map embB,
          ∑ J : Fin q' ↪ Fin D.M, ∑ p_out : QubitBasis D.M,
            (Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true)ᴴ p₁ (ws_out, p_out) *
              Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true (ws_out, p_out) p₂ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ws_out _ hnot => ?_
      have hnotin : ∀ b : StrongBranchIdx D.M q D.w D.L r₀ T N_half,
          ws_out ≠ mkBranchStrongWorkspace k_thresh b :=
        fun b hb => hnot (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, hb.symm⟩)
      refine Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun p_out _ => ?_
      rw [Matrix.conjTranspose_apply,
        (naOutcomeOp_compileTemplateStrong_true r₀ T N_half k_thresh V hvalidV J
          ws_out p_out p₁).1 hnotin,
        star_zero, zero_mul]
    rw [hsub_ws, Finset.sum_map, Fintype.sum_prod_type]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun d_val _ => ?_
    rw [Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    let d_raw : Fin R → QubitBasis W_d := fun r => (d_val r).1
    have hd : ∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome D.M (d_raw r) :=
      fun r => (d_val r).2
    let J_d := Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_raw hd
    let P₀_sub := ancillaInitProj (ι := QubitBasis q') (zeroQubits W_wk)
    let P₁_sub := mwP1Sub r₀ T N_half V d_raw
    let P₁_M := Results.PerfectCompletenessQPCP.embedLocalOp J_d P₁_sub
    let α : ℂ := ∏ r : Fin R, Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_raw r)
    have hα_sq : star α * α =
        ((∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_raw r)‖ ^ 2 : ℝ) : ℂ) := by
      have hz : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hz]
      congr 1
      dsimp [α]
      rw [norm_prod, ← Finset.prod_pow]
    have hlift_steps : ∀ rec : Fin m → Bool,
        Results.PerfectCompletenessQPCP.embedLocalOp J_d (mwStepsOp P₀_sub P₁_sub m rec) =
          mwStepsOp P₀_M P₁_M m rec :=
      fun rec => embedLocalOp_mwStepsOp J_d (zeroQubits W_wk) P₁_sub m rec
    have hrec_eval : ∀ rec : Fin m → Bool,
        (∑ wk : QubitBasis W_wk, ∑ J : Fin q' ↪ Fin D.M, ∑ p_out : QubitBasis D.M,
          (Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true)ᴴ p₁
            (embB (d_val, rec, wk), p_out) *
          Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true
            (embB (d_val, rec, wk), p_out) p₂) =
        if k_thresh ≤ stayCount m rec then
          ((∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_raw r)‖ ^ 2 : ℝ) : ℂ) *
            ((mwStepsOp P₀_M P₁_M m rec * V₀_M)ᴴ * (mwStepsOp P₀_M P₁_M m rec * V₀_M)) p₁ p₂
        else 0 := by
      intro rec
      have hwk_J : ∀ wk : QubitBasis W_wk,
          (∑ J : Fin q' ↪ Fin D.M, ∑ p_out : QubitBasis D.M,
            (Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true)ᴴ p₁
              (embB (d_val, rec, wk), p_out) *
            Results.PerfectCompletenessQPCP.naOutcomeOp V_T J true
              (embB (d_val, rec, wk), p_out) p₂) =
          if k_thresh ≤ stayCount m rec then
            ((∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_raw r)‖ ^ 2 : ℝ) : ℂ) *
              ∑ p_out : QubitBasis D.M,
                star ((mwStepsOp P₀_M P₁_M m rec * V₀_M) (wk, p_out) p₁) *
                  (mwStepsOp P₀_M P₁_M m rec * V₀_M) (wk, p_out) p₂
          else 0 := by
        intro wk
        have hb_eq : embB (d_val, rec, wk) = mkBranchStrongWorkspace k_thresh (d_val, rec, wk) := rfl
        rw [Finset.sum_eq_single J_d
          (fun J _ hneJ => Finset.sum_eq_zero fun p_out _ => by
            rw [Matrix.conjTranspose_apply, hb_eq,
              (naOutcomeOp_compileTemplateStrong_true r₀ T N_half k_thresh V hvalidV J
                (mkBranchStrongWorkspace k_thresh (d_val, rec, wk)) p_out p₁).2 (d_val, rec, wk)]
            dsimp only
            rw [ite_eq_right_iff.mpr (fun hc => False.elim (hneJ hc.1.symm)), star_zero, zero_mul])
          (by simp)]
        by_cases hst : k_thresh ≤ stayCount m rec
        · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hst)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun p_out _ => ?_
          rw [Matrix.conjTranspose_apply, hb_eq,
            (naOutcomeOp_compileTemplateStrong_true r₀ T N_half k_thresh V hvalidV J_d
              (mkBranchStrongWorkspace k_thresh (d_val, rec, wk)) p_out p₁).2 (d_val, rec, wk),
            (naOutcomeOp_compileTemplateStrong_true r₀ T N_half k_thresh V hvalidV J_d
              (mkBranchStrongWorkspace k_thresh (d_val, rec, wk)) p_out p₂).2 (d_val, rec, wk)]
          dsimp only
          have hcJ : Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_raw hd = J_d ∧
              k_thresh ≤ stayCount m rec := ⟨rfl, hst⟩
          rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hcJ)),
              ite_eq_left_iff.mpr (fun hn => False.elim (hn hcJ)),
              hlift_steps rec, star_mul, ← hα_sq]
          ring
        · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hst hn))]
          refine Finset.sum_eq_zero fun p_out _ => ?_
          rw [Matrix.conjTranspose_apply, hb_eq,
            (naOutcomeOp_compileTemplateStrong_true r₀ T N_half k_thresh V hvalidV J_d
              (mkBranchStrongWorkspace k_thresh (d_val, rec, wk)) p_out p₁).2 (d_val, rec, wk)]
          dsimp only
          rw [ite_eq_right_iff.mpr (fun hc => False.elim (hst hc.2)), star_zero, zero_mul]
      rw [Finset.sum_congr rfl fun wk _ => hwk_J wk]
      by_cases hst : k_thresh ≤ stayCount m rec
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hst)),
          Finset.sum_congr rfl fun wk _ => ite_eq_left_iff.mpr (fun hn => False.elim (hn hst)),
          ← Finset.mul_sum]
        congr 1
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rfl
      · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hst hn))]
        exact Finset.sum_eq_zero fun wk _ => ite_eq_right_iff.mpr (fun hn => False.elim (hst hn))
    rw [Finset.sum_congr rfl fun rec _ => hrec_eval rec, ← Finset.sum_filter, ← Finset.mul_sum]
  -- Step 2: take trace against `ξ.mat`, apply `marriottWatrous_filter_trace` + `effOp_mwP1M_eq_empHam`
  rw [hHam_decomp, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hd_trace : ∀ d_val : Fin R → ValD,
      let S_d : Fin R → (Fin q ↪ Fin D.M) :=
        fun r => Results.PerfectCompletenessQPCP.pathOfValidDummy (d_val r).1 (d_val r).2
      ((((∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_val r).1‖ ^ 2 : ℝ) : ℂ) •
        (∑ rec ∈ Finset.univ.filter (fun r : Fin m → Bool => k_thresh ≤ stayCount m r),
          let d_raw := fun r => (d_val r).1
          let hd := fun r => (d_val r).2
          let J_d := Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_raw hd
          let P₁_M := Results.PerfectCompletenessQPCP.embedLocalOp J_d (mwP1Sub r₀ T N_half V d_raw)
          (mwStepsOp P₀_M P₁_M m rec * V₀_M)ᴴ * (mwStepsOp P₀_M P₁_M m rec * V₀_M))) *
        ξ.mat).trace.re =
      (∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_val r).1‖ ^ 2) *
        mwBinomFilterTrace
          (empHam_scaled_trunc_posSemidef (q := q) (R := R) (T := T) hp0 hp1 hE0 S_d).isHermitian
          m k_thresh ξ := by
    intro d_val S_d
    let d_raw : Fin R → QubitBasis W_d := fun r => (d_val r).1
    have hd : ∀ r : Fin R, Results.PerfectCompletenessQPCP.ValidDummyOutcome D.M (d_raw r) :=
      fun r => (d_val r).2
    let J_d := Results.PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_raw hd
    let P₁_sub := mwP1Sub r₀ T N_half V d_raw
    let P₁_M := Results.PerfectCompletenessQPCP.embedLocalOp J_d P₁_sub
    have hP₁_sub := mwP1Sub_herm_and_idem (T := T) (N_half := N_half) V d_raw hd
    have hP₁_M_herm : P₁_M.IsHermitian := by
      rw [Matrix.IsHermitian, ← embedLocalOp_conjTranspose, hP₁_sub.1.eq]
    have hP₁_M_idem : P₁_M * P₁_M = P₁_M := by
      dsimp [P₁_M]
      rw [← embedLocalOp_mul, hP₁_sub.2]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    congr 1
    have hmw := marriottWatrous_filter_trace (zeroQubits W_wk) hP₁_M_herm hP₁_M_idem m k_thresh ξ
    change (∑ rec ∈ Finset.univ.filter (fun r : Fin m → Bool => k_thresh ≤ stayCount m r),
        (((mwStepsOp P₀_M P₁_M m rec * V₀_M)ᴴ * (mwStepsOp P₀_M P₁_M m rec * V₀_M)) *
          ξ.mat).trace.re) = _
    rw [hmw]
    change mwBinomFilterTrace
        (effOp_posSemidef_and_le_one (zeroQubits W_wk) hP₁_M_herm hP₁_M_idem).1.isHermitian
        m k_thresh ξ = _
    exact mwBinomFilterTrace_congr
      (effOp_mwP1M_eq_empHam r₀ T N_half D d_raw hd) _ _ m k_thresh ξ
  rw [Finset.sum_congr rfl fun d_val _ => hd_trace d_val]
  -- Step 3: group `d_val : Fin R → ValD` by path tuple `S : Fin R → (Fin q ↪ Fin D.M)`
  let f_filt (S : Fin R → (Fin q ↪ Fin D.M)) : ℝ :=
    mwBinomFilterTrace
      (empHam_scaled_trunc_posSemidef (q := q) (R := R) (T := T) hp0 hp1 hE0 S).isHermitian
      m k_thresh ξ
  have hgroup : ∀ d_val : Fin R → ValD,
      (∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_val r).1‖ ^ 2) *
        f_filt (fun r => Results.PerfectCompletenessQPCP.pathOfValidDummy (d_val r).1 (d_val r).2) =
      ∑ S : Fin R → (Fin q ↪ Fin D.M),
        (if ∀ r : Fin R, Results.PerfectCompletenessQPCP.pathOfValidDummy (d_val r).1 (d_val r).2 = S r then
          ∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_val r).1‖ ^ 2
         else 0) * f_filt S := by
    intro d_val
    let S_d : Fin R → (Fin q ↪ Fin D.M) :=
      fun r => Results.PerfectCompletenessQPCP.pathOfValidDummy (d_val r).1 (d_val r).2
    rw [Finset.sum_eq_single S_d
      (fun S _ hne => by
        have hnot : ¬ (∀ r : Fin R, S_d r = S r) := fun hall => hne (funext hall).symm
        rw [ite_eq_right_iff.mpr (fun hn => False.elim (hnot hn)), zero_mul])
      (by simp)]
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn fun _ => rfl))]
  change (∑ d_val : Fin R → ValD,
      (∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_val r).1‖ ^ 2) *
        f_filt (fun r => Results.PerfectCompletenessQPCP.pathOfValidDummy (d_val r).1 (d_val r).2)) =
    ∑ S : Fin R → (Fin q ↪ Fin D.M), iidWeight R p S * f_filt S
  rw [Finset.sum_congr rfl fun d_val _ => hgroup d_val, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  -- Factor `∑ d_val : Fin R → ValD` into `∏ r : Fin R`
  have hprod_ite : ∀ d_val : Fin R → ValD,
      (if ∀ r : Fin R, Results.PerfectCompletenessQPCP.pathOfValidDummy (d_val r).1 (d_val r).2 = S r then
        ∏ r : Fin R, ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_val r).1‖ ^ 2
       else 0) =
      ∏ r : Fin R,
        (if Results.PerfectCompletenessQPCP.pathOfValidDummy (d_val r).1 (d_val r).2 = S r then
          ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V (d_val r).1‖ ^ 2
         else 0) := by
    intro d_val
    by_cases hall : ∀ r : Fin R,
        Results.PerfectCompletenessQPCP.pathOfValidDummy (d_val r).1 (d_val r).2 = S r
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hall))]
      exact Finset.prod_congr rfl fun r _ =>
        (ite_eq_left_iff.mpr fun hn => False.elim (hn (hall r))).symm
    · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hall hn))]
      push Not at hall
      rcases hall with ⟨r₀_bad, hbad⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r₀_bad)
        (ite_eq_right_iff.mpr fun hn => False.elim (hbad hn))
  rw [Finset.sum_congr rfl fun d_val _ => hprod_ite d_val]
  let g (r : Fin R) (dv : ValD) : ℝ :=
    if Results.PerfectCompletenessQPCP.pathOfValidDummy dv.1 dv.2 = S r then
      ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V dv.1‖ ^ 2
    else 0
  change (∑ d_val : Fin R → ValD, ∏ r : Fin R, g r (d_val r)) = iidWeight R p S
  rw [← Fintype.prod_sum g]
  dsimp only [g]
  unfold iidWeight
  refine Finset.prod_congr rfl fun r _ => ?_
  -- Single-round sum over `ValD` matches `sum_norm_sq_dummyTrialAmp_path V (S r)`
  dsimp only [p]
  rw [← Results.PerfectCompletenessQPCP.sum_norm_sq_dummyTrialAmp_path V (S r)]
  let valEmb : ValD ↪ QubitBasis W_d := ⟨Subtype.val, Subtype.val_injective⟩
  have hvalid_of_path : ∀ d_r : QubitBasis W_d,
      (Results.PerfectCompletenessQPCP.decodeDummyWires d_r).1 =
        Results.PerfectCompletenessQPCP.encodePathBits D.L (S r) →
      ∃ hd_r : Results.PerfectCompletenessQPCP.ValidDummyOutcome D.M d_r,
        Results.PerfectCompletenessQPCP.pathOfValidDummy d_r hd_r = S r := by
    intro d_r hbits
    have hnat : ∀ s : Fin q,
        Results.PerfectCompletenessQPCP.bitVecToNat ((Results.PerfectCompletenessQPCP.decodeDummyWires d_r).1 s) =
          (S r s).val := by
      intro s
      rw [hbits]
      exact Results.PerfectCompletenessQPCP.bitVecToNat_natToBitVec
        (Nat.lt_of_lt_of_le (S r s).isLt V.hML)
    have hd_r : Results.PerfectCompletenessQPCP.ValidDummyOutcome D.M d_r := by
      refine ⟨fun s => ?_, fun s₁ s₂ hs => ?_⟩
      · rw [hnat s]; exact (S r s).isLt
      · dsimp only at hs
        rw [hnat s₁, hnat s₂] at hs
        exact (S r).injective (Fin.ext hs)
    refine ⟨hd_r, ?_⟩
    ext s
    exact hnat s
  have hsub_d :
      (∑ d_r : QubitBasis W_d,
        if (Results.PerfectCompletenessQPCP.decodeDummyWires d_r).1 =
            Results.PerfectCompletenessQPCP.encodePathBits D.L (S r) then
          ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V d_r‖ ^ 2
        else 0) =
      ∑ d_r ∈ Finset.univ.map valEmb,
        if (Results.PerfectCompletenessQPCP.decodeDummyWires d_r).1 =
            Results.PerfectCompletenessQPCP.encodePathBits D.L (S r) then
          ‖Results.PerfectCompletenessQPCP.dummyTrialAmp V d_r‖ ^ 2
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun d_r _ hnot => ?_
    refine ite_eq_right_iff.mpr fun hbits => False.elim ?_
    rcases hvalid_of_path d_r hbits with ⟨hd_r, _⟩
    exact hnot (Finset.mem_map.mpr ⟨⟨d_r, hd_r⟩, Finset.mem_univ _, rfl⟩)
  rw [hsub_d, Finset.sum_map]
  refine Finset.sum_congr rfl fun dv _ => ?_
  dsimp only [valEmb, Function.Embedding.coeFn_mk]
  have hiff :
      (Results.PerfectCompletenessQPCP.pathOfValidDummy dv.1 dv.2 = S r) ↔
      ((Results.PerfectCompletenessQPCP.decodeDummyWires dv.1).1 =
        Results.PerfectCompletenessQPCP.encodePathBits D.L (S r)) := by
    constructor
    · intro hp_eq
      rw [← hp_eq, Results.PerfectCompletenessQPCP.encodePathBits_pathOfValidDummy]
    · intro hbits
      rcases hvalid_of_path dv.1 hbits with ⟨_, hp_eq⟩
      exact hp_eq
  by_cases hp_eq : Results.PerfectCompletenessQPCP.pathOfValidDummy dv.1 dv.2 = S r
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hp_eq)),
        ite_eq_left_iff.mpr (fun hn => False.elim (hn (hiff.mp hp_eq)))]
  · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hp_eq hn)),
        ite_eq_right_iff.mpr (fun hn => False.elim (hp_eq (hiff.mpr hn)))]

/-- **Main Uniform Witness-Preserving QPCP Strong Error Reduction Proof**. -/
theorem compileStrongInstance_correct :
    Claim.uniform_qpcp_witness_preserving_strong_error_reduction := by
  intro q p_s_num p_c_num p_den p_c_err p_s_exp c_in s_in pM pw pL pGates gen
    hq hGap hGen hSpec
  refine ⟨polyStrongWorkspace q pM pw pL p_den p_c_err p_s_exp,
          pL,
          polyStrongGates q pM pw pL pGates p_den p_c_err p_s_exp,
          compileStrongInstance p_s_num p_c_num p_den p_c_err p_s_exp gen,
          encodeGateAdaptive_injective,
          encodeGateNonAdaptive_injective,
          composeStrongUniformCompilerTM_nonempty p_s_num p_c_num p_den p_c_err p_s_exp gen hGen,
          fun x => ?_⟩
  rcases hSpec x with ⟨hs_in, hc_in, hM_le, hw_le, hL_le, hG_le, hvalid⟩
  rcases hGap x.length with ⟨hsc, hcd⟩
  have hpoly := compileStrongInstance_poly_bounds
    p_s_num p_c_num p_den p_c_err p_s_exp pM pw pL pGates gen x
    hsc hcd hM_le hw_le hL_le hG_le
  let n := x.length
  let s_num := p_s_num.eval n
  let c_num := p_c_num.eval n
  let den := p_den.eval n
  let ec_err := p_c_err.eval n
  let es_exp := p_s_exp.eval n
  let D := gen x
  let r₀ := strongLogR q s_num c_num den ec_err es_exp
  let R := strongR q s_num c_num den ec_err es_exp
  let T := strongT q D.M den ec_err
  let N_half := strongN q den ec_err es_exp
  let k_th := strongKThresh q s_num c_num den ec_err es_exp
  have hvalidNA : (compileStrongInstance p_s_num p_c_num p_den p_c_err p_s_exp gen x).ValidDistinctQueriesNA :=
    validDistinctQueriesNA_compileGateStrong r₀ T N_half k_th D hvalid
  have hne_ι : Nonempty (QubitBasis D.M) := ⟨zeroQubits D.M⟩
  have hΩ_card : Fintype.card (Fin q ↪ Fin D.M) ≤ D.M ^ q := by
    calc Fintype.card (Fin q ↪ Fin D.M)
        ≤ Fintype.card (Fin q → Fin D.M) :=
          Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
      _ = D.M ^ q := by simp [Fintype.card_pi, Fintype.card_fin]
  let V : Results.PerfectCompletenessQPCP.AdaptiveQPCPVerifier D.M q D.w D.L :=
    (toPCGateAdaptive D).toVerifier
  have hvalidV : Results.PerfectCompletenessQPCP.ValidDistinctQueries V :=
    (validDistinctQueries_iff_pc D).mp hvalid
  have hsc_cast : ((((2 : ℝ) ^ q)⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ q)⁻¹ := by
    push_cast; rfl
  have hmean_eq :
      meanHam (Results.PerfectCompletenessQPCP.dummyPathProb V) (scaledPathEffect D) =
        ((2 : ℂ) ^ q)⁻¹ • adaptiveHam D :=
    (meanHam_scaledPathEffect_eq D).trans (congrArg (· • adaptiveHam D) hsc_cast)
  have hcore := @strong_error_reduction_analytic_core
    (QubitBasis D.M) (Fin q ↪ Fin D.M) Pi.instFintype _ hne_ι Function.Embedding.fintype
    q D.M s_num c_num den ec_err es_exp
    hq hvalid.1 hsc hcd hΩ_card
    (Results.PerfectCompletenessQPCP.dummyPathProb V)
    (Results.PerfectCompletenessQPCP.dummyPathProb_nonneg V)
    (Results.PerfectCompletenessQPCP.sum_dummyPathProb_eq_one V hvalidV)
    (adaptiveHam D)
    (adaptiveHam_posSemidef D)
    (adaptiveHam_trace_le_one D hvalid)
    (scaledPathEffect D)
    (scaledPathEffect_posSemidef D)
    (one_sub_scaledPathEffect_posSemidef D)
    hmean_eq
    (compiledAcceptHam r₀ T N_half k_th D)
    (compiledAcceptHam_posSemidef r₀ T N_half k_th D)
    (fun ξ => compiledAcceptHam_trace_eq_mwBinomFilter r₀ T N_half k_th D hvalid ξ)
  dsimp only at hpoly hcore
  refine ⟨hpoly.1, hvalidNA, hpoly.2.1, hpoly.2.2.1, hpoly.2.2.2, ?_, ?_, ?_⟩
  · exact hcore.1
  · intro hYes
    have hy := hcore.2.1 (c_in x) hc_in (by
      rcases hYes with ⟨ξ, hξ⟩
      exact ⟨ξ, by rwa [adaptiveHam_trace_eq_acceptProb]⟩)
    refine ⟨?_, ?_⟩
    · rcases hy.1 with ⟨ψ, hψ, hψ_in, hψ_na⟩
      have heq_ψ := compiledAcceptHam_trace_eq_acceptProbNA r₀ T N_half k_th D hvalid
        (DensityMatrix.pureVec hψ)
      refine ⟨ψ, hψ, by rwa [← adaptiveHam_trace_eq_acceptProb],
        fun _ => le_of_le_of_eq hψ_na heq_ψ⟩
    · have hunif := hy.2
      have hcard : (Fintype.card (QubitBasis D.M) : ℝ) = (2 : ℝ) ^ D.M := by
        have hc_nat : Fintype.card (QubitBasis D.M) = 2 ^ D.M := by
          unfold QubitBasis
          simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
        rw [hc_nat, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcard] at hunif
      exact le_of_le_of_eq hunif
        (compiledAcceptHam_trace_eq_acceptProbNA r₀ T N_half k_th D hvalid
          (DensityMatrix.uniform (QubitBasis D.M)))
  · intro hNo ξ'
    have hn := hcore.2.2 (s_in x) hs_in
      (fun ξ => by rw [adaptiveHam_trace_eq_acceptProb]; exact hNo ξ) ξ'
    exact le_of_eq_of_le
      (compiledAcceptHam_trace_eq_acceptProbNA r₀ T N_half k_th D hvalid ξ').symm hn

end MultiStepFilterAndMain

end TruthMines.Results.StrongErrorReductionQPCP
end
