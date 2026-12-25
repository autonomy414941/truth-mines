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
  have hvalidV : PerfectCompletenessQPCP.ValidDistinctQueries V :=
    (validDistinctQueries_iff_pc D).mp hvalid
  have hdm : PerfectCompletenessQPCP.IsDensityMatrix ξ.mat := ⟨ξ.posSemidef, ξ.trace_one⟩
  have hsum := PerfectCompletenessQPCP.acceptProb_add_rejectProb_eq_one V hvalidV hdm
  have hrej : 0 ≤ V.rejectProb ξ.mat :=
    Finset.sum_nonneg fun S _ => PerfectCompletenessQPCP.pathOutcomeProb_nonneg V hdm S false
  linarith

/-- Local `q`-qubit accepting branch operator on `AdaptiveWorkspace L w × QubitBasis q`. -/
def locAcceptOp {M q w L : ℕ} (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) :
    Matrix (AdaptiveWorkspace L w × QubitBasis q) (QubitBasis q) ℂ :=
  Matrix.of fun p u₂ =>
    if p.1.2.1 = true then
      (V.stage ⟨q, Nat.lt_succ_self q⟩ *
        PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q)
          (PerfectCompletenessQPCP.encodePathBits L S)) p u₂
    else 0

lemma adaptiveOutcomeOp_eq_locAcceptOp_merge {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M) (ws : AdaptiveWorkspace D.L D.w)
    (u₁ u₂ : QubitBasis q) (v₁ v₂ : PerfectCompletenessQPCP.ComplWires S → Bool) :
    adaptiveOutcomeOp D S true
        (ws, PerfectCompletenessQPCP.mergeWires S u₁ v₁)
        (PerfectCompletenessQPCP.mergeWires S u₂ v₂) =
      if v₁ = v₂ then locAcceptOp (toPCGateAdaptive D).toVerifier S (ws, u₁) u₂ else 0 := by
  rw [adaptiveOutcomeOp_eq_pc]
  have h := PerfectCompletenessQPCP.adaptiveOutcomeOp_eq_rawLocalPrefixOp_merge
    (toPCGateAdaptive D).toVerifier S true ws u₁ u₂ v₁ v₂
  dsimp [locAcceptOp]
  exact h

lemma adaptiveOutcomeOp_gram_merge {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M)
    (u₁ u₂ : QubitBasis q) (v₁ v₂ : PerfectCompletenessQPCP.ComplWires S → Bool) :
    ((adaptiveOutcomeOp D S true)ᴴ * adaptiveOutcomeOp D S true)
        (PerfectCompletenessQPCP.mergeWires S u₁ v₁)
        (PerfectCompletenessQPCP.mergeWires S u₂ v₂) =
      if v₁ = v₂ then
        ((locAcceptOp (toPCGateAdaptive D).toVerifier S)ᴴ *
          locAcceptOp (toPCGateAdaptive D).toVerifier S) u₁ u₂
      else 0 := by
  set V := (toPCGateAdaptive D).toVerifier
  let eM : (QubitBasis q × (PerfectCompletenessQPCP.ComplWires S → Bool)) ≃ QubitBasis D.M :=
    { toFun := fun p => PerfectCompletenessQPCP.mergeWires S p.1 p.2
      invFun := (PerfectCompletenessQPCP.splitWiresEquiv S).symm
      left_inv := (PerfectCompletenessQPCP.splitWiresEquiv S).left_inv
      right_inv := (PerfectCompletenessQPCP.splitWiresEquiv S).right_inv }
  rw [Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := AdaptiveWorkspace D.L D.w) (α₂ := QubitBasis D.M)]
  have hrow : ∀ ws : AdaptiveWorkspace D.L D.w,
      (∑ x : QubitBasis D.M,
        (adaptiveOutcomeOp D S true)ᴴ (PerfectCompletenessQPCP.mergeWires S u₁ v₁) (ws, x) *
          adaptiveOutcomeOp D S true (ws, x) (PerfectCompletenessQPCP.mergeWires S u₂ v₂)) =
      if v₁ = v₂ then
        ∑ u : QubitBasis q,
          star (locAcceptOp V S (ws, u) u₁) * locAcceptOp V S (ws, u) u₂
      else 0 := by
    intro ws
    rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
    have hpt : ∀ (u : QubitBasis q) (v : PerfectCompletenessQPCP.ComplWires S → Bool),
        (adaptiveOutcomeOp D S true)ᴴ (PerfectCompletenessQPCP.mergeWires S u₁ v₁) (ws, eM (u, v)) *
          adaptiveOutcomeOp D S true (ws, eM (u, v)) (PerfectCompletenessQPCP.mergeWires S u₂ v₂) =
        star (if v₁ = v then locAcceptOp V S (ws, u) u₁ else 0) *
          (if v = v₂ then locAcceptOp V S (ws, u) u₂ else 0) := fun u v => by
      change star (adaptiveOutcomeOp D S true (ws, PerfectCompletenessQPCP.mergeWires S u v)
          (PerfectCompletenessQPCP.mergeWires S u₁ v₁)) *
        adaptiveOutcomeOp D S true (ws, PerfectCompletenessQPCP.mergeWires S u v)
          (PerfectCompletenessQPCP.mergeWires S u₂ v₂) = _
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    (∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q,
      ‖locAcceptOp V S p u₂‖ ^ 2) ≤
      (2 : ℝ) ^ q * PerfectCompletenessQPCP.dummyPathProb V S := by
  let Uq := V.stage ⟨q, Nat.lt_succ_self q⟩
  let Pq := PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q)
    (PerfectCompletenessQPCP.encodePathBits L S)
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
  have hprob := PerfectCompletenessQPCP.rawLocalPrefixOp_dummyPathProb V S
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hfrob_eq :
      (∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q, ‖Pq p u₂‖ ^ 2) =
        (2 : ℝ) ^ q * PerfectCompletenessQPCP.dummyPathProb V S := by
    have := congrArg ((2 : ℝ) ^ q * ·) hprob
    rw [← mul_assoc, mul_one_div_cancel (ne_of_gt h2q_pos), one_mul] at this
    exact this
  linarith

lemma l2Norm_sq_locAcceptOp_mulVec_le {M q w L : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M)
    (u : QubitBasis q → ℂ) :
    l2Norm (locAcceptOp V S *ᵥ u) ^ 2 ≤
      ((2 : ℝ) ^ q * PerfectCompletenessQPCP.dummyPathProb V S) * l2Norm u ^ 2 := by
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
    _ ≤ ((2 : ℝ) ^ q * PerfectCompletenessQPCP.dummyPathProb V S) *
          (∑ u₂ : QubitBasis q, ‖u u₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (locAcceptOp_frobenius_le V S)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma l2Norm_sq_adaptiveOutcomeOp_mulVec_le {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M) (x : QubitBasis D.M → ℂ) :
    l2Norm (adaptiveOutcomeOp D S true *ᵥ x) ^ 2 ≤
      ((2 : ℝ) ^ q * PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S) *
        l2Norm x ^ 2 := by
  set V := (toPCGateAdaptive D).toVerifier
  let eM : (QubitBasis q × (PerfectCompletenessQPCP.ComplWires S → Bool)) ≃ QubitBasis D.M :=
    { toFun := fun p => PerfectCompletenessQPCP.mergeWires S p.1 p.2
      invFun := (PerfectCompletenessQPCP.splitWiresEquiv S).symm
      left_inv := (PerfectCompletenessQPCP.splitWiresEquiv S).left_inv
      right_inv := (PerfectCompletenessQPCP.splitWiresEquiv S).right_inv }
  rw [l2Norm_sq,
    Fintype.sum_prod_type (α₁ := AdaptiveWorkspace D.L D.w) (α₂ := QubitBasis D.M)]
  have hswap :
      (∑ ws : AdaptiveWorkspace D.L D.w, ∑ y : QubitBasis D.M,
        ‖(adaptiveOutcomeOp D S true *ᵥ x) (ws, y)‖ ^ 2) =
      ∑ v : PerfectCompletenessQPCP.ComplWires S → Bool,
        l2Norm (locAcceptOp V S *ᵥ (fun u => x (PerfectCompletenessQPCP.mergeWires S u v))) ^ 2 := by
    have hinner : ∀ ws : AdaptiveWorkspace D.L D.w,
        (∑ y : QubitBasis D.M, ‖(adaptiveOutcomeOp D S true *ᵥ x) (ws, y)‖ ^ 2) =
        ∑ v : PerfectCompletenessQPCP.ComplWires S → Bool, ∑ u₁ : QubitBasis q,
          ‖(locAcceptOp V S *ᵥ (fun u => x (PerfectCompletenessQPCP.mergeWires S u v))) (ws, u₁)‖ ^ 2 := by
      intro ws
      rw [← Equiv.sum_comp eM, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u₁ _ => ?_
      congr 2
      change (∑ y₂ : QubitBasis D.M,
          adaptiveOutcomeOp D S true (ws, PerfectCompletenessQPCP.mergeWires S u₁ v) y₂ * x y₂) = _
      rw [← Equiv.sum_comp eM, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single v]
      · refine Finset.sum_congr rfl fun u₂ _ => ?_
        change adaptiveOutcomeOp D S true (ws, PerfectCompletenessQPCP.mergeWires S u₁ v)
            (PerfectCompletenessQPCP.mergeWires S u₂ v) * _ = _
        rw [adaptiveOutcomeOp_eq_locAcceptOp_merge]; simp only [↓reduceIte]
        rfl
      · intro v₂ _ hne
        refine Finset.sum_eq_zero fun u₂ _ => ?_
        change adaptiveOutcomeOp D S true (ws, PerfectCompletenessQPCP.mergeWires S u₁ v)
            (PerfectCompletenessQPCP.mergeWires S u₂ v₂) * _ = 0
        have hne' : v ≠ v₂ := Ne.symm hne
        rw [adaptiveOutcomeOp_eq_locAcceptOp_merge, ite_eq_right_iff.mpr fun h => False.elim (hne' h),
          zero_mul]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [l2Norm_sq]
    exact (Fintype.sum_prod_type fun p : AdaptiveWorkspace D.L D.w × QubitBasis q =>
      ‖(locAcceptOp V S *ᵥ fun u => x (PerfectCompletenessQPCP.mergeWires S u v)) p‖ ^ 2).symm
  have hx_norm : l2Norm x ^ 2 =
      ∑ v : PerfectCompletenessQPCP.ComplWires S → Bool,
        l2Norm (fun u => x (PerfectCompletenessQPCP.mergeWires S u v)) ^ 2 := by
    rw [l2Norm_sq, ← Equiv.sum_comp eM, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [l2Norm_sq]; rfl
  rw [hswap, hx_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => l2Norm_sq_locAcceptOp_mulVec_le V S _

lemma adaptiveOutcomeOp_eq_zero_of_dummyPathProb_zero {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M)
    (hp0 : PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S = 0) :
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
  let pS := PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S
  if pS = 0 then 0
  else ((((2 : ℝ) ^ q * pS)⁻¹ : ℝ) : ℂ) • ((adaptiveOutcomeOp D S true)ᴴ * adaptiveOutcomeOp D S true)

lemma scaledPathEffect_posSemidef {q : ℕ} (D : GateAdaptiveVerifier q) (S : Fin q ↪ Fin D.M) :
    (scaledPathEffect D S).PosSemidef := by
  unfold scaledPathEffect
  dsimp only
  split_ifs with hp0
  · exact Matrix.PosSemidef.zero
  · have hp_nn := PerfectCompletenessQPCP.dummyPathProb_nonneg (toPCGateAdaptive D).toVerifier S
    exact posSemidef_ofReal_smul'
      (Matrix.posSemidef_conjTranspose_mul_self (adaptiveOutcomeOp D S true))
      (inv_nonneg.mpr (mul_nonneg (by positivity) hp_nn))

lemma one_sub_scaledPathEffect_posSemidef {q : ℕ} (D : GateAdaptiveVerifier q)
    (S : Fin q ↪ Fin D.M) :
    (1 - scaledPathEffect D S).PosSemidef := by
  unfold scaledPathEffect
  dsimp only
  set pS := PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S
  by_cases hp0 : pS = 0
  · simp [hp0, Matrix.PosSemidef.one]
  · simp only [hp0, ↓reduceIte]
    have hp_pos : 0 < pS :=
      lt_of_le_of_ne (PerfectCompletenessQPCP.dummyPathProb_nonneg _ S) (Ne.symm hp0)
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
    meanHam (PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier)
      (scaledPathEffect D) =
      ((((2 : ℝ) ^ q)⁻¹ : ℝ) : ℂ) • adaptiveHam D := by
  unfold meanHam adaptiveHam scaledPathEffect
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  set pS := PerfectCompletenessQPCP.dummyPathProb (toPCGateAdaptive D).toVerifier S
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
    PerfectCompletenessQPCP.TemplateCircuit q L w (PerfectCompletenessQPCP.dummyTrialWidth q w L + 1) :=
  let oneLoc : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L + 1) := ⟨0, by omega⟩
  let blkLoc : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪
      Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L + 1) :=
    ⟨fun u => ⟨u.val + 1, by omega⟩, fun u₁ u₂ h => Fin.ext (by
      have hv := congrArg Fin.val h
      change u₁.val + 1 = u₂.val + 1 at hv; omega)⟩
  fullDummyTrialCircuit oneLoc blkLoc (fun u h => by
    have hv := congrArg Fin.val h
    change u.val + 1 = 0 at hv; omega)

lemma fullDummyTrialCircuit_eq_mapTemplateCircuit {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW) :
    fullDummyTrialCircuit oneW blk hone =
      PerfectCompletenessQPCP.mapTemplateCircuit
        (PerfectCompletenessQPCP.embDummyBlock oneW blk hone)
        (localFullDummyTrialCircuit q w L) := by
  unfold localFullDummyTrialCircuit fullDummyTrialCircuit PerfectCompletenessQPCP.mapTemplateCircuit
  dsimp only
  rw [List.map_append]
  refine congrArg₂ List.append
    (PerfectCompletenessQPCP.dummyTrialCircuit_eq_mapTemplateCircuit oneW blk hone) rfl

/-- Exact complex amplitude of outcome `d : QubitBasis (dummyTrialWidth q w L)` after running
`localFullDummyTrialCircuit q w L` from `(true, zeroQubits)`. -/
def fullDummyAmp {M q w L : ℕ} (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) : ℂ :=
  let p := PerfectCompletenessQPCP.decodeDummyWires d
  (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) *
    (V.stage ⟨q, Nat.lt_succ_self q⟩ *
      PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q) p.1) (p.2.1, p.2.2.1) p.2.2.2

private lemma evalTemplateStep_ctrlStage_false {M q w L N : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (t : Fin (q + 1)) (ctrl : Fin N) (wires : Fin (L + 1 + w + t.val) ↪ Fin N)
    (hdisj : ∀ i, wires i ≠ ctrl) (x y : QubitBasis N) :
    PerfectCompletenessQPCP.evalTemplateStep V (.ctrlStage t false ctrl wires hdisj) x y =
      if x ctrl = y ctrl then
        if y ctrl = true then
          if ∀ j : Fin N, (∀ i, wires i ≠ j) → x j = y j then
            V.stage t (PerfectCompletenessQPCP.decodeAdaptiveWires L w t.val fun i => x (wires i))
              (PerfectCompletenessQPCP.decodeAdaptiveWires L w t.val fun i => y (wires i))
          else 0
        else if x = y then 1 else 0
      else 0 := rfl

theorem evalTemplateCircuit_localFullDummyTrialCircuit_cons {M q w L : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (c : Bool) (d : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    PerfectCompletenessQPCP.evalTemplateCircuit V (localFullDummyTrialCircuit q w L)
        (PerfectCompletenessQPCP.consWireEquiv (PerfectCompletenessQPCP.dummyTrialWidth q w L) (c, d))
        (PerfectCompletenessQPCP.consWireEquiv (PerfectCompletenessQPCP.dummyTrialWidth q w L)
          (true, PerfectCompletenessQPCP.zeroQubits (PerfectCompletenessQPCP.dummyTrialWidth q w L))) =
      if c = true then fullDummyAmp V d else 0 := by
  classical
  let W := PerfectCompletenessQPCP.dummyTrialWidth q w L
  let oneLoc : Fin (W + 1) := ⟨0, by omega⟩
  let blkLoc : Fin W ↪ Fin (W + 1) :=
    ⟨fun u => ⟨u.val + 1, by omega⟩, fun _ _ h => Fin.ext (by
      have hv := congrArg Fin.val h; change _ + 1 = _ + 1 at hv; omega)⟩
  let tLast : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
  let stageWires : Fin (L + 1 + w + tLast.val) ↪ Fin (W + 1) :=
    ⟨fun idx => blkLoc ⟨q * L + idx.val, by unfold W PerfectCompletenessQPCP.dummyTrialWidth; omega⟩,
     fun _ _ h => Fin.ext (by
       have hv := congrArg Fin.val (blkLoc.injective h); dsimp at hv; omega)⟩
  have hdisj_loc : ∀ idx : Fin (L + 1 + w + tLast.val), stageWires idx ≠ oneLoc := fun idx h => by
    have hv := congrArg Fin.val h; change (q * L + idx.val) + 1 = 0 at hv; omega
  let stepLast : PerfectCompletenessQPCP.TemplateStep q L w (W + 1) :=
    .ctrlStage tLast false oneLoc stageWires hdisj_loc
  have hdecomp : localFullDummyTrialCircuit q w L =
      PerfectCompletenessQPCP.localDummyTrialCircuit q w L ++ [stepLast] := rfl
  rw [hdecomp, PerfectCompletenessQPCP.evalTemplateCircuit_append,
    PerfectCompletenessQPCP.evalTemplateCircuit_singleton, Matrix.mul_apply,
    ← Equiv.sum_comp (PerfectCompletenessQPCP.consWireEquiv W), Fintype.sum_prod_type,
    Fintype.sum_bool]
  have hfalse : (∑ d' : QubitBasis W,
      PerfectCompletenessQPCP.evalTemplateStep V stepLast
        (PerfectCompletenessQPCP.consWireEquiv W (c, d))
        (PerfectCompletenessQPCP.consWireEquiv W (false, d')) *
      PerfectCompletenessQPCP.evalTemplateCircuit V
        (PerfectCompletenessQPCP.localDummyTrialCircuit q w L)
        (PerfectCompletenessQPCP.consWireEquiv W (false, d'))
        (PerfectCompletenessQPCP.consWireEquiv W (true, PerfectCompletenessQPCP.zeroQubits W))) = 0 := by
    refine Finset.sum_eq_zero fun d' _ => ?_
    rw [PerfectCompletenessQPCP.evalTemplateCircuit_localDummyTrialCircuit_cons V false d']
    simp
  change _ + (∑ d' : QubitBasis W,
      PerfectCompletenessQPCP.evalTemplateStep V stepLast
        (PerfectCompletenessQPCP.consWireEquiv W (c, d))
        (PerfectCompletenessQPCP.consWireEquiv W (false, d')) *
      PerfectCompletenessQPCP.evalTemplateCircuit V
        (PerfectCompletenessQPCP.localDummyTrialCircuit q w L)
        (PerfectCompletenessQPCP.consWireEquiv W (false, d'))
        (PerfectCompletenessQPCP.consWireEquiv W (true, PerfectCompletenessQPCP.zeroQubits W))) = _
  rw [hfalse, add_zero]
  have hctrl_val : ∀ (b : Bool) (x : QubitBasis W),
      PerfectCompletenessQPCP.consWireEquiv W (b, x) oneLoc = b := fun _ _ => rfl
  by_cases hc : c = true
  · subst hc
    simp only [↓reduceIte]
    rw [← Equiv.sum_comp (PerfectCompletenessQPCP.dummyWiresEquiv q w L), Fintype.sum_prod_type]
    rcases (PerfectCompletenessQPCP.dummyWiresEquiv q w L).surjective d with
      ⟨⟨P, ws, u_sys, u_env⟩, rfl⟩
    have hdec_L : PerfectCompletenessQPCP.decodeDummyWires
        ((PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P, (ws, (u_sys, u_env)))) =
        (P, (ws, (u_sys, u_env))) :=
      (PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P, (ws, (u_sys, u_env)))
    unfold fullDummyAmp
    dsimp only
    rw [hdec_L]
    dsimp only
    -- Only `P' = P` and `u_env' = u_env` survive untouched wires of `stageWires`!
    have hP_sum : ∀ P' : Fin q → QubitBasis L,
        (∑ rest : AdaptiveWorkspace L w × QubitBasis q × QubitBasis q,
          PerfectCompletenessQPCP.evalTemplateStep V stepLast
            (PerfectCompletenessQPCP.consWireEquiv W
              (true, PerfectCompletenessQPCP.dummyWiresEquiv q w L (P, (ws, (u_sys, u_env)))))
            (PerfectCompletenessQPCP.consWireEquiv W
              (true, PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', rest))) *
          PerfectCompletenessQPCP.evalTemplateCircuit V
            (PerfectCompletenessQPCP.localDummyTrialCircuit q w L)
            (PerfectCompletenessQPCP.consWireEquiv W
              (true, PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', rest)))
            (PerfectCompletenessQPCP.consWireEquiv W (true, PerfectCompletenessQPCP.zeroQubits W))) =
        if P' = P then
          ∑ ws' : AdaptiveWorkspace L w, ∑ u_sys' : QubitBasis q,
            (V.stage tLast (ws, u_sys) (ws', u_sys')) *
              ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) *
                PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q) P (ws', u_sys') u_env)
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
        · rw [PerfectCompletenessQPCP.evalTemplateCircuit_localDummyTrialCircuit_cons]
          simp only [↓reduceIte]
          rw [PerfectCompletenessQPCP.dummyTrialAmp_eq_rawLocalPrefixOp]
          have hdec_R : PerfectCompletenessQPCP.decodeDummyWires
              ((PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws', (u_sys', u_env)))) =
              (P', (ws', (u_sys', u_env))) :=
            (PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P', (ws', (u_sys', u_env)))
          rw [hdec_R]
          congr 1
          rw [evalTemplateStep_ctrlStage_false]
          rw [hctrl_val, hctrl_val]
          simp only [↓reduceIte]
          have hall : ∀ j : Fin (W + 1), (∀ i, stageWires i ≠ j) →
              PerfectCompletenessQPCP.consWireEquiv W
                (true, (PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws, (u_sys, u_env)))) j =
              PerfectCompletenessQPCP.consWireEquiv W
                (true, (PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws', (u_sys', u_env)))) j := by
            intro j hj
            by_cases hj0 : j.val = 0
            · have hj_eq : j = oneLoc := Fin.ext hj0
              rw [hj_eq]; rfl
            · let k := j.val - 1
              have hk_lt : k < W := by omega
              have hjk : j = blkLoc ⟨k, hk_lt⟩ := Fin.ext (by change j.val = k + 1; dsimp [k]; omega)
              rw [hjk]
              change PerfectCompletenessQPCP.encodeDummyWires (P', (ws, (u_sys, u_env))) ⟨k, hk_lt⟩ =
                PerfectCompletenessQPCP.encodeDummyWires (P', (ws', (u_sys', u_env))) ⟨k, hk_lt⟩
              by_cases hk1 : k < q * L
              · simp [PerfectCompletenessQPCP.encodeDummyWires, hk1]
              · by_cases hk2 : k < q * L + (L + 1 + w + q)
                · exfalso
                  let idx : Fin (L + 1 + w + tLast.val) := ⟨k - q * L, by dsimp [tLast]; omega⟩
                  rw [hjk] at hj
                  refine hj idx (Fin.ext ?_)
                  change (q * L + idx.val) + 1 = k + 1
                  dsimp [idx]; omega
                · have hn1 : ¬ (k < q * L + (L + 1 + w)) := by omega
                  have hn2 : ¬ (k < q * L + (L + 1 + w) + q) := by omega
                  simp [PerfectCompletenessQPCP.encodeDummyWires, hk1, hn1, hn2]
          rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hall)]
          congr 1
          · suffices hfn :
                (fun i : Fin (L + 1 + w + q) =>
                  (PerfectCompletenessQPCP.consWireEquiv W)
                    (true, (PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws, (u_sys, u_env))))
                    (stageWires i)) =
                (PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv L w q).symm (ws, u_sys) by
              have h1 := congrArg (PerfectCompletenessQPCP.decodeAdaptiveWires L w q) hfn
              exact h1.trans ((PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv L w q).apply_symm_apply (ws, u_sys))
            funext idx
            change PerfectCompletenessQPCP.encodeDummyWires (P', (ws, (u_sys, u_env)))
                ⟨q * L + idx.val, _⟩ =
              encodeAdaptiveWires L w q (ws, u_sys) idx
            dsimp [PerfectCompletenessQPCP.encodeDummyWires,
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
                  (PerfectCompletenessQPCP.consWireEquiv W)
                    (true, (PerfectCompletenessQPCP.dummyWiresEquiv q w L) (P', (ws', (u_sys', u_env))))
                    (stageWires i)) =
                (PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv L w q).symm (ws', u_sys') by
              have h1 := congrArg (PerfectCompletenessQPCP.decodeAdaptiveWires L w q) hfn
              exact h1.trans ((PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv L w q).apply_symm_apply (ws', u_sys'))
            funext idx
            change PerfectCompletenessQPCP.encodeDummyWires (P', (ws', (u_sys', u_env)))
                ⟨q * L + idx.val, _⟩ =
              encodeAdaptiveWires L w q (ws', u_sys') idx
            dsimp [PerfectCompletenessQPCP.encodeDummyWires,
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
              PerfectCompletenessQPCP.evalTemplateStep V stepLast
                (PerfectCompletenessQPCP.consWireEquiv W
                  (true, PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', (ws, (u_sys, u_env)))))
                (PerfectCompletenessQPCP.consWireEquiv W
                  (true, PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', (ws', (u_sys', u_env'))))) = 0 := by
            rw [evalTemplateStep_ctrlStage_false]
            rw [hctrl_val, hctrl_val]
            simp only [↓reduceIte]
            refine ite_eq_right_iff.mpr fun hall => False.elim (hne ?_)
            funext s
            let j : Fin (W + 1) := blkLoc ⟨q * L + (L + 1 + w) + q + s.val, by
              unfold W PerfectCompletenessQPCP.dummyTrialWidth; omega⟩
            have hj_disj : ∀ i, stageWires i ≠ j := fun i hi => by
              have hv : (q * L + i.val) + 1 = (q * L + (L + 1 + w) + q + s.val) + 1 :=
                congrArg Fin.val hi
              have hi_lt : i.val < L + 1 + w + q := i.isLt
              omega
            have heq := hall j hj_disj
            have hl := congrFun (congrArg (fun x => x.2.2.2)
              ((PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P', (ws, (u_sys, u_env))))) s
            have hr := congrFun (congrArg (fun x => x.2.2.2)
              ((PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P', (ws', (u_sys', u_env'))))) s
            dsimp [PerfectCompletenessQPCP.decodeDummyWires] at hl hr
            exact hr.symm.trans (heq.symm.trans hl)
          rw [hstep0, zero_mul]
        · simp
      · simp only [hPP, ↓reduceIte]
        refine Finset.sum_eq_zero fun ws' _ => Finset.sum_eq_zero fun u_sys' _ =>
          Finset.sum_eq_zero fun u_env' _ => ?_
        have hstep0 :
            PerfectCompletenessQPCP.evalTemplateStep V stepLast
              (PerfectCompletenessQPCP.consWireEquiv W
                (true, PerfectCompletenessQPCP.dummyWiresEquiv q w L (P, (ws, (u_sys, u_env)))))
              (PerfectCompletenessQPCP.consWireEquiv W
                (true, PerfectCompletenessQPCP.dummyWiresEquiv q w L (P', (ws', (u_sys', u_env'))))) = 0 := by
          rw [evalTemplateStep_ctrlStage_false]
          rw [hctrl_val, hctrl_val]
          simp only [↓reduceIte]
          refine ite_eq_right_iff.mpr fun hall => False.elim (hPP ?_)
          funext s bit
          let j : Fin (W + 1) := blkLoc ⟨s.val * L + bit.val, by
            have := PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
            unfold W PerfectCompletenessQPCP.dummyTrialWidth; omega⟩
          have hj_disj : ∀ i, stageWires i ≠ j := fun i hi => by
            have hv : (q * L + i.val) + 1 = (s.val * L + bit.val) + 1 :=
              congrArg Fin.val hi
            have hsb := PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
            omega
          have heq := hall j hj_disj
          have hl := congrFun (congrFun (congrArg Prod.fst
            ((PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P, (ws, (u_sys, u_env))))) s) bit
          have hr := congrFun (congrFun (congrArg Prod.fst
            ((PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P', (ws', (u_sys', u_env'))))) s) bit
          dsimp [PerfectCompletenessQPCP.decodeDummyWires] at hl hr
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
        PerfectCompletenessQPCP.evalTemplateStep V stepLast
          (PerfectCompletenessQPCP.consWireEquiv W (false, d))
          (PerfectCompletenessQPCP.consWireEquiv W (true, d')) = 0 := by
      rw [evalTemplateStep_ctrlStage_false]
      rw [hctrl_val, hctrl_val]
      simp
    rw [hstep0, zero_mul]

theorem sum_norm_sq_fullDummyAmp_eq_one {M q w L : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) :
    (∑ d : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L),
      ‖fullDummyAmp V d‖ ^ 2) = 1 := by
  let W := PerfectCompletenessQPCP.dummyTrialWidth q w L
  set U := PerfectCompletenessQPCP.evalTemplateCircuit V (localFullDummyTrialCircuit q w L)
  have hU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (PerfectCompletenessQPCP.evalTemplateCircuit_mem_unitaryGroup V
        (localFullDummyTrialCircuit q w L))
  let y₀ := PerfectCompletenessQPCP.consWireEquiv W (true, PerfectCompletenessQPCP.zeroQubits W)
  have hdiag : (Uᴴ * U) y₀ y₀ = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply, ← Equiv.sum_comp (PerfectCompletenessQPCP.consWireEquiv W),
    Fintype.sum_prod_type, Fintype.sum_bool] at hdiag
  have hfalse : (∑ d : QubitBasis W,
      (Uᴴ y₀ (PerfectCompletenessQPCP.consWireEquiv W (false, d))) *
        U (PerfectCompletenessQPCP.consWireEquiv W (false, d)) y₀) = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    have hz : U (PerfectCompletenessQPCP.consWireEquiv W (false, d)) y₀ = 0 := by
      simpa [U, y₀] using evalTemplateCircuit_localFullDummyTrialCircuit_cons V false d
    rw [Matrix.conjTranspose_apply, hz, mul_zero]
  rw [hfalse, add_zero] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.conjTranspose_apply]
  have hval : U (PerfectCompletenessQPCP.consWireEquiv W (true, d)) y₀ = fullDummyAmp V d := by
    simpa [U, y₀] using evalTemplateCircuit_localFullDummyTrialCircuit_cons V true d
  rw [hval]
  have hmul : star (fullDummyAmp V d) * fullDummyAmp V d =
      ((‖fullDummyAmp V d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, Complex.ofReal_re]

theorem sum_norm_sq_fullDummyAmp_path {M q w L : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    (∑ d : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L),
      if (PerfectCompletenessQPCP.decodeDummyWires d).1 = PerfectCompletenessQPCP.encodePathBits L S then
        ‖fullDummyAmp V d‖ ^ 2
      else 0) =
      PerfectCompletenessQPCP.dummyPathProb V S := by
  rw [← PerfectCompletenessQPCP.sum_norm_sq_dummyTrialAmp_path V S]
  rw [← Equiv.sum_comp (PerfectCompletenessQPCP.dummyWiresEquiv q w L), Fintype.sum_prod_type]
  conv_rhs =>
    rw [← Equiv.sum_comp (PerfectCompletenessQPCP.dummyWiresEquiv q w L), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hdec1 : ∀ rest,
      (PerfectCompletenessQPCP.decodeDummyWires
        (PerfectCompletenessQPCP.dummyWiresEquiv q w L (P, rest))).1 = P :=
    fun rest => congrArg Prod.fst ((PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv (P, rest))
  simp_rw [hdec1]
  by_cases hP : P = PerfectCompletenessQPCP.encodePathBits L S
  · simp only [hP, ↓reduceIte]
    let Uq := V.stage ⟨q, Nat.lt_succ_self q⟩
    let Pq := PerfectCompletenessQPCP.rawLocalPrefixOp V q (le_refl q)
      (PerfectCompletenessQPCP.encodePathBits L S)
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
        ‖fullDummyAmp V (PerfectCompletenessQPCP.dummyWiresEquiv q w L
          (PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))))‖ ^ 2 =
          ‖(((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q)‖ ^ 2 * ‖(Uq * Pq) (ws, us) ue‖ ^ 2 ∧
        ‖PerfectCompletenessQPCP.dummyTrialAmp V (PerfectCompletenessQPCP.dummyWiresEquiv q w L
          (PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))))‖ ^ 2 =
          ‖(((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q)‖ ^ 2 * ‖Pq (ws, us) ue‖ ^ 2 := by
      intro ws us
      have hl : PerfectCompletenessQPCP.decodeDummyWires
          (PerfectCompletenessQPCP.dummyWiresEquiv q w L
            (PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue)))) =
          (PerfectCompletenessQPCP.encodePathBits L S, (ws, (us, ue))) :=
        (PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv _
      refine ⟨?_, ?_⟩
      · unfold fullDummyAmp; dsimp only; rw [hl, norm_mul, mul_pow]
      · rw [PerfectCompletenessQPCP.dummyTrialAmp_eq_rawLocalPrefixOp]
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    (∑ d : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L),
      if (PerfectCompletenessQPCP.decodeDummyWires d).1 ≠ PerfectCompletenessQPCP.encodePathBits L S then
        ‖fullDummyAmp V d‖ ^ 2
      else 0) =
      1 - PerfectCompletenessQPCP.dummyPathProb V S := by
  have h1 := sum_norm_sq_fullDummyAmp_eq_one V
  have h2 := sum_norm_sq_fullDummyAmp_path V S
  have hadd :
      (∑ d : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L),
        if (PerfectCompletenessQPCP.decodeDummyWires d).1 = PerfectCompletenessQPCP.encodePathBits L S then
          ‖fullDummyAmp V d‖ ^ 2 else 0) +
      (∑ d : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L),
        if (PerfectCompletenessQPCP.decodeDummyWires d).1 ≠ PerfectCompletenessQPCP.encodePathBits L S then
          ‖fullDummyAmp V d‖ ^ 2 else 0) =
      ∑ d : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L),
        ‖fullDummyAmp V d‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : (PerfectCompletenessQPCP.decodeDummyWires d).1 =
        PerfectCompletenessQPCP.encodePathBits L S <;> simp [h]
  linarith

/-- Multi-block disjoint evaluation of `K` independent `fullDummyTrialCircuit` blocks. -/
theorem evalTemplateCircuit_multiFullDummyTrials {M q w L N K : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (oneW : Fin N)
    (blk : Fin K → (Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N))
    (hone : ∀ (k : Fin K) (u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)), blk k u ≠ oneW)
    (hdisj : ∀ (k₁ k₂ : Fin K) (u₁ u₂ : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)),
      blk k₁ u₁ = blk k₂ u₂ → k₁ = k₂)
    (y₀ : QubitBasis N) (hy₀_one : y₀ oneW = true)
    (hy₀_blk : ∀ (k : Fin K) (u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)),
      y₀ (blk k u) = false)
    (x : QubitBasis N) :
    PerfectCompletenessQPCP.evalTemplateCircuit V
        ((List.finRange K).flatMap fun k => fullDummyTrialCircuit oneW (blk k) (hone k)) x y₀ =
      if x oneW = true ∧
          (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x z = y₀ z) then
        ∏ k : Fin K, fullDummyAmp V (fun u => x (blk k u))
      else 0 := by
  classical
  let W := PerfectCompletenessQPCP.dummyTrialWidth q w L
  let trialFn (k : Fin K) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    fullDummyTrialCircuit oneW (blk k) (hone k)
  rw [show (List.finRange K).flatMap trialFn =
      PerfectCompletenessQPCP.finPrefixFlatMap trialFn K (le_refl K) from
    PerfectCompletenessQPCP.finRange_flatMap_eq_finPrefixFlatMap trialFn]
  suffices hind : ∀ (t : ℕ) (ht : t ≤ K) (x₀ : QubitBasis N),
      PerfectCompletenessQPCP.evalTemplateCircuit V
        (PerfectCompletenessQPCP.finPrefixFlatMap trialFn t ht) x₀ y₀ =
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
      simp only [PerfectCompletenessQPCP.finPrefixFlatMap,
        PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply,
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
      let emb := PerfectCompletenessQPCP.embDummyBlock oneW (blk kt) (hone kt)
      have hpref : PerfectCompletenessQPCP.finPrefixFlatMap trialFn (t + 1) ht =
          PerfectCompletenessQPCP.finPrefixFlatMap trialFn t (Nat.le_of_lt ht) ++
            trialFn kt := rfl
      rw [hpref, PerfectCompletenessQPCP.evalTemplateCircuit_append, Matrix.mul_apply]
      dsimp [trialFn]
      rw [fullDummyTrialCircuit_eq_mapTemplateCircuit]
      obtain ⟨⟨u_x, v_x⟩, hx_split⟩ := (PerfectCompletenessQPCP.splitWiresEquiv emb).surjective x₀
      change PerfectCompletenessQPCP.mergeWires emb u_x v_x = x₀ at hx_split
      let eEmb : (QubitBasis (W + 1) × (PerfectCompletenessQPCP.ComplWires emb → Bool)) ≃ QubitBasis N :=
        { toFun := fun p => PerfectCompletenessQPCP.mergeWires emb p.1 p.2
          invFun := (PerfectCompletenessQPCP.splitWiresEquiv emb).symm
          left_inv := (PerfectCompletenessQPCP.splitWiresEquiv emb).left_inv
          right_inv := (PerfectCompletenessQPCP.splitWiresEquiv emb).right_inv }
      rw [← Equiv.sum_comp eEmb, Fintype.sum_prod_type]
      change (∑ u_m : QubitBasis (W + 1), ∑ v_m : PerfectCompletenessQPCP.ComplWires emb → Bool,
        PerfectCompletenessQPCP.evalTemplateCircuit V
          (PerfectCompletenessQPCP.mapTemplateCircuit emb (localFullDummyTrialCircuit q w L))
          x₀ (PerfectCompletenessQPCP.mergeWires emb u_m v_m) *
        PerfectCompletenessQPCP.evalTemplateCircuit V
          (PerfectCompletenessQPCP.finPrefixFlatMap trialFn t (Nat.le_of_lt ht))
          (PerfectCompletenessQPCP.mergeWires emb u_m v_m) y₀) = _
      have hsum_v :
          (∑ u_m : QubitBasis (W + 1), ∑ v_m : PerfectCompletenessQPCP.ComplWires emb → Bool,
            PerfectCompletenessQPCP.evalTemplateCircuit V
              (PerfectCompletenessQPCP.mapTemplateCircuit emb (localFullDummyTrialCircuit q w L))
              x₀ (PerfectCompletenessQPCP.mergeWires emb u_m v_m) *
            PerfectCompletenessQPCP.evalTemplateCircuit V
              (PerfectCompletenessQPCP.finPrefixFlatMap trialFn t (Nat.le_of_lt ht))
              (PerfectCompletenessQPCP.mergeWires emb u_m v_m) y₀) =
          ∑ u_m : QubitBasis (W + 1),
            PerfectCompletenessQPCP.evalTemplateCircuit V (localFullDummyTrialCircuit q w L)
              u_x u_m *
            PerfectCompletenessQPCP.evalTemplateCircuit V
              (PerfectCompletenessQPCP.finPrefixFlatMap trialFn t (Nat.le_of_lt ht))
              (PerfectCompletenessQPCP.mergeWires emb u_m v_x) y₀ := by
        refine Finset.sum_congr rfl fun u_m _ => ?_
        rw [← hx_split]
        simp_rw [PerfectCompletenessQPCP.evalTemplateCircuit_mapTemplateCircuit]
        rw [Finset.sum_eq_single v_x]
        · simp
        · intro v_m _ hne
          have hne' : v_x ≠ v_m := Ne.symm hne
          simp [hne']
        · simp
      rw [hsum_v]
      simp_rw [ih (Nat.le_of_lt ht)]
      -- Only `u_m = consWireEquiv W (true, zeroQubits W)` survives the `ih` condition!
      let u_zero := PerfectCompletenessQPCP.consWireEquiv W (true, PerfectCompletenessQPCP.zeroQubits W)
      have hum_other : ∀ u_m : QubitBasis (W + 1), u_m ≠ u_zero →
          PerfectCompletenessQPCP.evalTemplateCircuit V (localFullDummyTrialCircuit q w L) u_x u_m *
            (if (PerfectCompletenessQPCP.mergeWires emb u_m v_x) oneW = true ∧
                (∀ (k : Fin K), t ≤ k.val → ∀ u,
                  (PerfectCompletenessQPCP.mergeWires emb u_m v_x) (blk k u) = false) ∧
                (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) →
                  (PerfectCompletenessQPCP.mergeWires emb u_m v_x) z = y₀ z) then
              ∏ s : Fin t, fullDummyAmp V (fun u =>
                (PerfectCompletenessQPCP.mergeWires emb u_m v_x)
                  (blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩ u))
             else 0) = 0 := by
        intro u_m hne
        suffices hnot : ¬ ((PerfectCompletenessQPCP.mergeWires emb u_m v_x) oneW = true ∧
            (∀ (k : Fin K), t ≤ k.val → ∀ u,
              (PerfectCompletenessQPCP.mergeWires emb u_m v_x) (blk k u) = false) ∧
            (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) →
              (PerfectCompletenessQPCP.mergeWires emb u_m v_x) z = y₀ z)) by
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hnot hn), mul_zero]
        rintro ⟨hm1, hm2, _⟩
        apply hne
        funext idx
        by_cases hi0 : idx.val = 0
        · have hidx : idx = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hidx]
          have he0 : emb ⟨0, by omega⟩ = oneW := rfl
          rw [← he0, PerfectCompletenessQPCP.mergeWires_wires] at hm1
          exact hm1
        · let u : Fin W := ⟨idx.val - 1, by omega⟩
          have hidx : idx = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
          rw [hidx]
          have heu : emb ⟨u.val + 1, by omega⟩ = blk kt u := rfl
          have hkt := hm2 kt (le_refl t) u
          rw [← heu, PerfectCompletenessQPCP.mergeWires_wires] at hkt
          exact hkt
      rw [Finset.sum_eq_single u_zero (fun u_m _ hne => hum_other u_m hne) (by simp)]
      rcases (PerfectCompletenessQPCP.consWireEquiv W).surjective u_x with ⟨⟨c_x, d_x⟩, hux⟩
      rw [← hux, evalTemplateCircuit_localFullDummyTrialCircuit_cons]
      have hx_one : x₀ oneW = c_x := by
        have he0 : emb ⟨0, by omega⟩ = oneW := rfl
        rw [← hx_split, ← he0, PerfectCompletenessQPCP.mergeWires_wires, ← hux]; rfl
      have hx_kt : (fun u => x₀ (blk kt u)) = d_x := by
        funext u
        have heu : emb ⟨u.val + 1, by omega⟩ = blk kt u := rfl
        rw [← hx_split, ← heu, PerfectCompletenessQPCP.mergeWires_wires, ← hux]; rfl
      have hm_compl : ∀ {z : Fin N}, z ≠ oneW → (∀ u, z ≠ blk kt u) →
          PerfectCompletenessQPCP.mergeWires emb u_zero v_x z = x₀ z := by
        intro z hz1 hzb
        have hnot_emb : ∀ i : Fin (W + 1), emb i ≠ z := by
          intro i hi
          by_cases hi0 : i.val = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [this] at hi; exact hz1 hi.symm
          · let u : Fin W := ⟨i.val - 1, by omega⟩
            have : i = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
            rw [this] at hi; exact hzb u hi.symm
        let cz : PerfectCompletenessQPCP.ComplWires emb := ⟨z, hnot_emb⟩
        have h1 : PerfectCompletenessQPCP.mergeWires emb u_zero v_x cz.1 = v_x cz :=
          PerfectCompletenessQPCP.mergeWires_compl emb u_zero v_x cz
        have h2 : PerfectCompletenessQPCP.mergeWires emb u_x v_x cz.1 = v_x cz :=
          PerfectCompletenessQPCP.mergeWires_compl emb u_x v_x cz
        rw [hx_split] at h2
        exact h1.trans h2.symm
      have hm_one : PerfectCompletenessQPCP.mergeWires emb u_zero v_x oneW = true := by
        have he0 : emb ⟨0, by omega⟩ = oneW := rfl
        rw [← he0, PerfectCompletenessQPCP.mergeWires_wires]; rfl
      have hm_kt : ∀ u, PerfectCompletenessQPCP.mergeWires emb u_zero v_x (blk kt u) = false := by
        intro u
        have heu : emb ⟨u.val + 1, by omega⟩ = blk kt u := rfl
        rw [← heu, PerfectCompletenessQPCP.mergeWires_wires]; rfl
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
            (PerfectCompletenessQPCP.mergeWires emb u_zero v_x oneW = true ∧
              (∀ (k : Fin K), t ≤ k.val → ∀ u,
                PerfectCompletenessQPCP.mergeWires emb u_zero v_x (blk k u) = false) ∧
              (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) →
                PerfectCompletenessQPCP.mergeWires emb u_zero v_x z = y₀ z)) ↔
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (wires : Fin r₀ ↪ Fin N)
    (y₀ : QubitBasis N) (hy₀ : ∀ b : Fin r₀, y₀ (wires b) = false)
    (x : QubitBasis N) :
    PerfectCompletenessQPCP.evalTemplateCircuit V
        ((List.finRange r₀).map fun b => .hadamard (wires b)) x y₀ =
      if ∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → x z = y₀ z then
        (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀)
      else 0 := by
  let stepFn (b : Fin r₀) : PerfectCompletenessQPCP.TemplateCircuit q L w N := [.hadamard (wires b)]
  have hmap : ((List.finRange r₀).map fun b =>
      (PerfectCompletenessQPCP.TemplateStep.hadamard (wires b) :
        PerfectCompletenessQPCP.TemplateStep q L w N)) =
      (List.finRange r₀).flatMap stepFn := by
    induction (List.finRange r₀) with
    | nil => rfl
    | cons a l ih => simp [stepFn, ih]
  rw [hmap, PerfectCompletenessQPCP.finRange_flatMap_eq_finPrefixFlatMap stepFn]
  suffices hind : ∀ (t : ℕ) (ht : t ≤ r₀) (x₀ : QubitBasis N),
      PerfectCompletenessQPCP.evalTemplateCircuit V
        (PerfectCompletenessQPCP.finPrefixFlatMap stepFn t ht) x₀ y₀ =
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
      simp only [PerfectCompletenessQPCP.finPrefixFlatMap,
        PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply, pow_zero]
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
      have hpref : PerfectCompletenessQPCP.finPrefixFlatMap stepFn (t + 1) ht =
          PerfectCompletenessQPCP.finPrefixFlatMap stepFn t (Nat.le_of_lt ht) ++ stepFn bt := rfl
      rw [hpref, PerfectCompletenessQPCP.evalTemplateCircuit_append,
        PerfectCompletenessQPCP.evalTemplateCircuit_singleton, Matrix.mul_apply]
      simp_rw [ih (Nat.le_of_lt ht)]
      let y_mid := updateWire x₀ (wires bt) false
      have hother : ∀ y : QubitBasis N, y ≠ y_mid →
          PerfectCompletenessQPCP.evalTemplateStep V (.hadamard (wires bt)) x₀ y *
            (if (∀ b : Fin r₀, t ≤ b.val → y (wires b) = false) ∧
                (∀ z : Fin N, (∀ b : Fin r₀, wires b ≠ z) → y z = y₀ z) then
              (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ t) else 0) = 0 := by
        intro y hne
        dsimp [PerfectCompletenessQPCP.evalTemplateStep]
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
          PerfectCompletenessQPCP.evalTemplateStep V (.hadamard (wires bt)) x₀ y_mid =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        dsimp [PerfectCompletenessQPCP.evalTemplateStep, y_mid]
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (x y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)) :
    PerfectCompletenessQPCP.evalTemplateCircuit V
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
  let pairStep (s : Fin q) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    [.cnot (refW s) (pfW s)
      (fin_ne_of_val_ne (by
        simp only [refW, pfW, mwActRefWire, mwActPfWire, mwActBellWire,
          PerfectCompletenessQPCP.mkBlockWire_val]; omega)),
     .hadamard (refW s)]
  change PerfectCompletenessQPCP.evalTemplateCircuit V ((List.finRange q).flatMap pairStep) x y = _
  rw [PerfectCompletenessQPCP.finRange_flatMap_eq_finPrefixFlatMap pairStep]
  suffices hind : ∀ (t : ℕ) (ht : t ≤ q) (x₀ : QubitBasis N),
      PerfectCompletenessQPCP.evalTemplateCircuit V
        (PerfectCompletenessQPCP.finPrefixFlatMap pairStep t ht) x₀ y =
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
      simp only [PerfectCompletenessQPCP.finPrefixFlatMap,
        PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply,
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
      have hpref : PerfectCompletenessQPCP.finPrefixFlatMap pairStep (t + 1) ht =
          PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht) ++
            [.cnot (refW st) (pfW st) hne_rp] ++ [.hadamard (refW st)] := by
        change PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht) ++ pairStep st = _
        dsimp [pairStep]; rw [List.append_assoc]; rfl
      rw [hpref, PerfectCompletenessQPCP.evalTemplateCircuit_append,
        PerfectCompletenessQPCP.evalTemplateCircuit_append,
        PerfectCompletenessQPCP.evalTemplateCircuit_singleton,
        PerfectCompletenessQPCP.evalTemplateCircuit_singleton]
      -- Evaluate `H_{refW st}` then `CNOT_{refW st → pfW st}` on the left!
      rw [Matrix.mul_apply]
      let x_had (b_ref : Bool) : QubitBasis N := updateWire x₀ (refW st) b_ref
      -- Only `z_mid = x_had b_ref` (`b_ref : Bool`) has nonzero `<x₀ | H_{refW st} | z_mid>`!
      have hhad_sum : ∀ f : QubitBasis N → ℂ,
          (∑ z_mid : QubitBasis N,
            PerfectCompletenessQPCP.evalTemplateStep V (.hadamard (refW st)) x₀ z_mid * f z_mid) =
          ∑ b_ref : Bool,
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && b_ref then -1 else 1)) *
              f (x_had b_ref) := by
        intro f
        have hpt : ∀ z_mid : QubitBasis N,
            PerfectCompletenessQPCP.evalTemplateStep V (.hadamard (refW st)) x₀ z_mid * f z_mid =
              if z_mid = x_had (z_mid (refW st)) then
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x₀ (refW st) && z_mid (refW st) then -1 else 1)) *
                  f z_mid
              else 0 := by
          intro z_mid
          dsimp [PerfectCompletenessQPCP.evalTemplateStep]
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
          (PerfectCompletenessQPCP.evalTemplateStep V (.cnot (refW st) (pfW st) hne_rp) *
            PerfectCompletenessQPCP.evalTemplateCircuit V
              (PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht)))
            (x_had b_ref) y =
          PerfectCompletenessQPCP.evalTemplateCircuit V
            (PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht))
            (updateWire (x_had b_ref) (pfW st) (xor b_ref (x₀ (pfW st)))) y := by
        intro b_ref
        have hcl : PerfectCompletenessQPCP.IsClassicalCircuit
            ([.cnot (refW st) (pfW st) hne_rp] : PerfectCompletenessQPCP.TemplateCircuit q L w N) := by
          intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
        have h1 := PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_left V hcl
          (PerfectCompletenessQPCP.evalTemplateCircuit V
            (PerfectCompletenessQPCP.finPrefixFlatMap pairStep t (Nat.le_of_lt ht)))
          (x_had b_ref) y
        rw [PerfectCompletenessQPCP.evalTemplateCircuit_singleton, List.reverse_singleton] at h1
        rw [h1]
        congr 1
        funext i
        dsimp [PerfectCompletenessQPCP.runClassicalCircuit,
          PerfectCompletenessQPCP.runClassicalStep, PerfectCompletenessQPCP.updateWire,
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
    PerfectCompletenessQPCP.bitVecToNat b < 2 ^ r₀
  | 0, b => by simp [PerfectCompletenessQPCP.bitVecToNat]
  | n + 1, b => by
      have hsplit : PerfectCompletenessQPCP.bitVecToNat b =
          (if b 0 then 1 else 0) +
            2 * PerfectCompletenessQPCP.bitVecToNat (fun i : Fin n => b i.succ) := by
        unfold PerfectCompletenessQPCP.bitVecToNat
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
  toFun b := ⟨PerfectCompletenessQPCP.bitVecToNat b, bitVecToNat_lt_two_pow b⟩
  invFun r := PerfectCompletenessQPCP.natToBitVec r₀ r.val
  left_inv b := PerfectCompletenessQPCP.natToBitVec_bitVecToNat b
  right_inv r := Fin.ext (PerfectCompletenessQPCP.bitVecToNat_natToBitVec r.isLt)

/-- Predicate asserting that `g : TemplateStep q L w N` never modifies wire `z : Fin N`. -/
def stepPreservesWire {q L w N : ℕ} (g : PerfectCompletenessQPCP.TemplateStep q L w N)
    (z : Fin N) : Prop :=
  match g with
  | .hadamard a => a ≠ z
  | .pauliX a => a ≠ z
  | .pauliZ _ => True
  | .cnot _ t _ => t ≠ z
  | .toffoli _ _ t _ _ _ => t ≠ z
  | .ctrlStage _ _ _ wires _ => ∀ i, wires i ≠ z

lemma stepPreservesWire_of_disjoint {q L w N : ℕ}
    {g : PerfectCompletenessQPCP.TemplateStep q L w N} {z : Fin N}
    (h : PerfectCompletenessQPCP.stepDisjointWire g z) :
    stepPreservesWire g z := by
  cases g with
  | hadamard a => exact Ne.symm h
  | pauliX a => exact Ne.symm h
  | pauliZ _ => trivial
  | cnot _ _ _ => exact Ne.symm h.2
  | toffoli _ _ _ _ _ _ => exact Ne.symm h.2.2
  | ctrlStage _ _ _ _ _ => exact fun i => h.2 i

lemma evalTemplateStep_eq_zero_of_ne_preserved {M q w L N : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    {g : PerfectCompletenessQPCP.TemplateStep q L w N} {z : Fin N}
    (hg : stepPreservesWire g z) {x y : QubitBasis N} (hne : x z ≠ y z) :
    PerfectCompletenessQPCP.evalTemplateStep V g x y = 0 := by
  cases g with
  | hadamard a =>
      dsimp [stepPreservesWire] at hg
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      exact ite_eq_right_iff.mpr fun hall => False.elim (hne (hall z (Ne.symm hg)))
  | pauliX a =>
      dsimp [stepPreservesWire] at hg
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      refine ite_eq_right_iff.mpr fun hxy => False.elim (hne ?_)
      have := congrFun hxy z
      simpa [PerfectCompletenessQPCP.updateWire, Ne.symm hg] using this
  | pauliZ a =>
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      exact ite_eq_right_iff.mpr fun hxy => False.elim (hne (congrFun hxy z))
  | cnot c t _ =>
      dsimp [stepPreservesWire] at hg
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      refine ite_eq_right_iff.mpr fun hxy => False.elim (hne ?_)
      have := congrFun hxy z
      simpa [PerfectCompletenessQPCP.updateWire, Ne.symm hg] using this
  | toffoli c₁ c₂ t _ _ _ =>
      dsimp [stepPreservesWire] at hg
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      refine ite_eq_right_iff.mpr fun hxy => False.elim (hne ?_)
      have := congrFun hxy z
      simpa [PerfectCompletenessQPCP.updateWire, Ne.symm hg] using this
  | ctrlStage t inv ctrl wires _ =>
      dsimp [stepPreservesWire] at hg
      unfold PerfectCompletenessQPCP.evalTemplateStep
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (C : PerfectCompletenessQPCP.TemplateCircuit q L w N) {z : Fin N}
    (hC : ∀ g ∈ C, stepPreservesWire g z) :
    ∀ {x y : QubitBasis N}, x z ≠ y z → PerfectCompletenessQPCP.evalTemplateCircuit V C x y = 0 := by
  induction C with
  | nil =>
      intro x y hne
      simp only [PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply]
      exact ite_eq_right_iff.mpr fun hxy => False.elim (hne (congrFun hxy z))
  | cons g rest ih =>
      intro x y hne
      have hsplit : g :: rest = [g] ++ rest := rfl
      rw [hsplit, PerfectCompletenessQPCP.evalTemplateCircuit_append,
        PerfectCompletenessQPCP.evalTemplateCircuit_singleton, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun mid _ => ?_
      by_cases hmz : mid z = y z
      · have hxm : x z ≠ mid z := fun h => hne (h.trans hmz)
        rw [ih (fun g' hg' => hC g' (List.mem_cons_of_mem g hg')) hxm, zero_mul]
      · rw [evalTemplateStep_eq_zero_of_ne_preserved V (hC g List.mem_cons_self) hmz, mul_zero]

/-- If every step in `C` is completely disjoint from an embedded block `emb : Fin K ↪ Fin N`, then
`evalTemplateCircuit V C (mergeWires emb u₁ v₁) (mergeWires emb u₂ v₂)` vanishes when `u₁ ≠ u₂`
and is independent of `u₁` when `u₁ = u₂`. -/
lemma evalTemplateStep_mergeWires_disjoint {M q w L K N : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (emb : Fin K ↪ Fin N)
    {g : PerfectCompletenessQPCP.TemplateStep q L w N}
    (hg : ∀ i : Fin K, PerfectCompletenessQPCP.stepDisjointWire g (emb i))
    (u u' : QubitBasis K) (v₁ v₂ : PerfectCompletenessQPCP.ComplWires emb → Bool) :
    PerfectCompletenessQPCP.evalTemplateStep V g
        (PerfectCompletenessQPCP.mergeWires emb u v₁)
        (PerfectCompletenessQPCP.mergeWires emb u v₂) =
      PerfectCompletenessQPCP.evalTemplateStep V g
        (PerfectCompletenessQPCP.mergeWires emb u' v₁)
        (PerfectCompletenessQPCP.mergeWires emb u' v₂) := by
  have hne_emb : ∀ (a : Fin N) (ha : ∀ i : Fin K, a ≠ emb i),
      ∀ (w_u : QubitBasis K) (w_v : PerfectCompletenessQPCP.ComplWires emb → Bool),
        PerfectCompletenessQPCP.mergeWires emb w_u w_v a =
          w_v ⟨a, fun i h => ha i h.symm⟩ :=
    fun a ha w_u w_v => PerfectCompletenessQPCP.mergeWires_compl emb w_u w_v ⟨a, fun i h => ha i h.symm⟩
  have hupd_iff : ∀ (t : Fin N) (ht : ∀ i : Fin K, t ≠ emb i) (b₁ b₂ : Bool),
      b₁ = b₂ →
      ((PerfectCompletenessQPCP.mergeWires emb u v₁ =
          PerfectCompletenessQPCP.updateWire (PerfectCompletenessQPCP.mergeWires emb u v₂) t b₁) ↔
       (PerfectCompletenessQPCP.mergeWires emb u' v₁ =
          PerfectCompletenessQPCP.updateWire (PerfectCompletenessQPCP.mergeWires emb u' v₂) t b₂)) := by
    intro t ht b₁ b₂ hb; subst hb
    constructor <;> intro h <;> funext z
    · by_cases hzt : z = t
      · subst hzt
        have h1 := congrFun h z
        simp only [PerfectCompletenessQPCP.updateWire, ↓reduceIte] at h1 ⊢
        rwa [hne_emb z ht u v₁, ← hne_emb z ht u' v₁] at h1
      · simp only [PerfectCompletenessQPCP.updateWire, hzt, ↓reduceIte]
        by_cases hze : ∃ i : Fin K, emb i = z
        · rcases hze with ⟨i, rfl⟩
          simp [PerfectCompletenessQPCP.mergeWires_wires]
        · push Not at hze
          have h1 := congrFun h z
          simp only [PerfectCompletenessQPCP.updateWire, hzt, ↓reduceIte] at h1
          have hz' : ∀ i : Fin K, z ≠ emb i := fun i hi => hze i hi.symm
          rw [hne_emb z hz' u v₁, hne_emb z hz' u v₂] at h1
          rw [hne_emb z hz' u' v₁, hne_emb z hz' u' v₂, h1]
    · by_cases hzt : z = t
      · subst hzt
        have h1 := congrFun h z
        simp only [PerfectCompletenessQPCP.updateWire, ↓reduceIte] at h1 ⊢
        rwa [hne_emb z ht u' v₁, ← hne_emb z ht u v₁] at h1
      · simp only [PerfectCompletenessQPCP.updateWire, hzt, ↓reduceIte]
        by_cases hze : ∃ i : Fin K, emb i = z
        · rcases hze with ⟨i, rfl⟩
          simp [PerfectCompletenessQPCP.mergeWires_wires]
        · push Not at hze
          have h1 := congrFun h z
          simp only [PerfectCompletenessQPCP.updateWire, hzt, ↓reduceIte] at h1
          have hz' : ∀ i : Fin K, z ≠ emb i := fun i hi => hze i hi.symm
          rw [hne_emb z hz' u' v₁, hne_emb z hz' u' v₂] at h1
          rw [hne_emb z hz' u v₁, hne_emb z hz' u v₂, h1]
  cases g with
  | hadamard a =>
      have ha : ∀ i : Fin K, a ≠ emb i := fun i => (hg i).symm
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      have hcond :
          (∀ j : Fin N, j ≠ a →
            PerfectCompletenessQPCP.mergeWires emb u v₁ j =
              PerfectCompletenessQPCP.mergeWires emb u v₂ j) ↔
          (∀ j : Fin N, j ≠ a →
            PerfectCompletenessQPCP.mergeWires emb u' v₁ j =
              PerfectCompletenessQPCP.mergeWires emb u' v₂ j) := by
        constructor <;> intro hall j hj
        · by_cases hje : ∃ i : Fin K, emb i = j
          · rcases hje with ⟨i, rfl⟩; simp [PerfectCompletenessQPCP.mergeWires_wires]
          · push Not at hje
            have hj' : ∀ i : Fin K, j ≠ emb i := fun i hi => hje i hi.symm
            have h1 := hall j hj
            rw [hne_emb j hj' u v₁, hne_emb j hj' u v₂] at h1
            rw [hne_emb j hj' u' v₁, hne_emb j hj' u' v₂, h1]
        · by_cases hje : ∃ i : Fin K, emb i = j
          · rcases hje with ⟨i, rfl⟩; simp [PerfectCompletenessQPCP.mergeWires_wires]
          · push Not at hje
            have hj' : ∀ i : Fin K, j ≠ emb i := fun i hi => hje i hi.symm
            have h1 := hall j hj
            rw [hne_emb j hj' u' v₁, hne_emb j hj' u' v₂] at h1
            rw [hne_emb j hj' u v₁, hne_emb j hj' u v₂, h1]
      rw [hne_emb a ha u v₁, hne_emb a ha u v₂, hne_emb a ha u' v₁, hne_emb a ha u' v₂]
      by_cases hc : ∀ j : Fin N, j ≠ a →
          PerfectCompletenessQPCP.mergeWires emb u v₁ j =
            PerfectCompletenessQPCP.mergeWires emb u v₂ j
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hcond.mp hc))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hc hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hc (hcond.mpr hn))]
  | pauliX a =>
      have ha : ∀ i : Fin K, a ≠ emb i := fun i => (hg i).symm
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      have hiff := hupd_iff a ha
        (!(PerfectCompletenessQPCP.mergeWires emb u v₂ a))
        (!(PerfectCompletenessQPCP.mergeWires emb u' v₂ a))
        (by rw [hne_emb a ha u v₂, hne_emb a ha u' v₂])
      by_cases hc : PerfectCompletenessQPCP.mergeWires emb u v₁ =
          PerfectCompletenessQPCP.updateWire (PerfectCompletenessQPCP.mergeWires emb u v₂) a
            (!(PerfectCompletenessQPCP.mergeWires emb u v₂ a))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp hc))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hc hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hc (hiff.mpr hn))]
  | pauliZ a =>
      have ha : ∀ i : Fin K, a ≠ emb i := fun i => (hg i).symm
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      rw [hne_emb a ha u v₂, hne_emb a ha u' v₂]
      by_cases hv : v₁ = v₂
      · subst hv
        rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl),
            ite_eq_left_iff.mpr fun h => False.elim (h rfl)]
      · have h1 : PerfectCompletenessQPCP.mergeWires emb u v₁ ≠
            PerfectCompletenessQPCP.mergeWires emb u v₂ :=
          fun h => hv ((PerfectCompletenessQPCP.mergeWires_inj emb).mp h).2
        have h2 : PerfectCompletenessQPCP.mergeWires emb u' v₁ ≠
            PerfectCompletenessQPCP.mergeWires emb u' v₂ :=
          fun h => hv ((PerfectCompletenessQPCP.mergeWires_inj emb).mp h).2
        rw [ite_eq_right_iff.mpr fun h => False.elim (h1 h),
            ite_eq_right_iff.mpr fun h => False.elim (h2 h)]
  | cnot c t _ =>
      have hc : ∀ i : Fin K, c ≠ emb i := fun i => (hg i).1.symm
      have ht : ∀ i : Fin K, t ≠ emb i := fun i => (hg i).2.symm
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      have hiff := hupd_iff t ht
        (xor (PerfectCompletenessQPCP.mergeWires emb u v₂ c)
          (PerfectCompletenessQPCP.mergeWires emb u v₂ t))
        (xor (PerfectCompletenessQPCP.mergeWires emb u' v₂ c)
          (PerfectCompletenessQPCP.mergeWires emb u' v₂ t))
        (by rw [hne_emb c hc u v₂, hne_emb c hc u' v₂, hne_emb t ht u v₂, hne_emb t ht u' v₂])
      by_cases hcond : PerfectCompletenessQPCP.mergeWires emb u v₁ =
          PerfectCompletenessQPCP.updateWire (PerfectCompletenessQPCP.mergeWires emb u v₂) t
            (xor (PerfectCompletenessQPCP.mergeWires emb u v₂ c)
              (PerfectCompletenessQPCP.mergeWires emb u v₂ t))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcond),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp hcond))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcond hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hcond (hiff.mpr hn))]
  | toffoli c₁ c₂ t _ _ _ =>
      have hc₁ : ∀ i : Fin K, c₁ ≠ emb i := fun i => (hg i).1.symm
      have hc₂ : ∀ i : Fin K, c₂ ≠ emb i := fun i => (hg i).2.1.symm
      have ht : ∀ i : Fin K, t ≠ emb i := fun i => (hg i).2.2.symm
      dsimp [PerfectCompletenessQPCP.evalTemplateStep]
      have hiff := hupd_iff t ht
        (xor (PerfectCompletenessQPCP.mergeWires emb u v₂ c₁ &&
            PerfectCompletenessQPCP.mergeWires emb u v₂ c₂)
          (PerfectCompletenessQPCP.mergeWires emb u v₂ t))
        (xor (PerfectCompletenessQPCP.mergeWires emb u' v₂ c₁ &&
            PerfectCompletenessQPCP.mergeWires emb u' v₂ c₂)
          (PerfectCompletenessQPCP.mergeWires emb u' v₂ t))
        (by rw [hne_emb c₁ hc₁ u v₂, hne_emb c₁ hc₁ u' v₂,
                hne_emb c₂ hc₂ u v₂, hne_emb c₂ hc₂ u' v₂,
                hne_emb t ht u v₂, hne_emb t ht u' v₂])
      by_cases hcond : PerfectCompletenessQPCP.mergeWires emb u v₁ =
          PerfectCompletenessQPCP.updateWire (PerfectCompletenessQPCP.mergeWires emb u v₂) t
            (xor (PerfectCompletenessQPCP.mergeWires emb u v₂ c₁ &&
                PerfectCompletenessQPCP.mergeWires emb u v₂ c₂)
              (PerfectCompletenessQPCP.mergeWires emb u v₂ t))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcond),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp hcond))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcond hn),
            ite_eq_right_iff.mpr fun hn => False.elim (hcond (hiff.mpr hn))]
  | ctrlStage t inv ctrl wires _ =>
      have hctrl : ∀ i : Fin K, ctrl ≠ emb i := fun i => (hg i).1.symm
      have hw : ∀ idx (i : Fin K), wires idx ≠ emb i := fun idx i => (hg i).2 idx
      unfold PerfectCompletenessQPCP.evalTemplateStep
      dsimp only [Matrix.of_apply]
      rw [hne_emb ctrl hctrl u v₁, hne_emb ctrl hctrl u v₂,
          hne_emb ctrl hctrl u' v₁, hne_emb ctrl hctrl u' v₂]
      have hcond :
          (∀ j : Fin N, (∀ idx, wires idx ≠ j) →
            PerfectCompletenessQPCP.mergeWires emb u v₁ j =
              PerfectCompletenessQPCP.mergeWires emb u v₂ j) ↔
          (∀ j : Fin N, (∀ idx, wires idx ≠ j) →
            PerfectCompletenessQPCP.mergeWires emb u' v₁ j =
              PerfectCompletenessQPCP.mergeWires emb u' v₂ j) := by
        constructor <;> intro hall j hj
        · by_cases hje : ∃ i : Fin K, emb i = j
          · rcases hje with ⟨i, rfl⟩; simp [PerfectCompletenessQPCP.mergeWires_wires]
          · push Not at hje
            have hj' : ∀ i : Fin K, j ≠ emb i := fun i hi => hje i hi.symm
            have h1 := hall j hj
            rw [hne_emb j hj' u v₁, hne_emb j hj' u v₂] at h1
            rw [hne_emb j hj' u' v₁, hne_emb j hj' u' v₂, h1]
        · by_cases hje : ∃ i : Fin K, emb i = j
          · rcases hje with ⟨i, rfl⟩; simp [PerfectCompletenessQPCP.mergeWires_wires]
          · push Not at hje
            have hj' : ∀ i : Fin K, j ≠ emb i := fun i hi => hje i hi.symm
            have h1 := hall j hj
            rw [hne_emb j hj' u' v₁, hne_emb j hj' u' v₂] at h1
            rw [hne_emb j hj' u v₁, hne_emb j hj' u v₂, h1]
      have hw1 : (fun idx => PerfectCompletenessQPCP.mergeWires emb u v₁ (wires idx)) =
          (fun idx => PerfectCompletenessQPCP.mergeWires emb u' v₁ (wires idx)) := by
        funext idx; rw [hne_emb (wires idx) (hw idx) u v₁, hne_emb (wires idx) (hw idx) u' v₁]
      have hw2 : (fun idx => PerfectCompletenessQPCP.mergeWires emb u v₂ (wires idx)) =
          (fun idx => PerfectCompletenessQPCP.mergeWires emb u' v₂ (wires idx)) := by
        funext idx; rw [hne_emb (wires idx) (hw idx) u v₂, hne_emb (wires idx) (hw idx) u' v₂]
      rw [hw1, hw2]
      let ctrlC : PerfectCompletenessQPCP.ComplWires emb := ⟨ctrl, fun i h => hctrl i h.symm⟩
      change (if v₁ ctrlC = v₂ ctrlC then _ else 0) = (if v₁ ctrlC = v₂ ctrlC then _ else 0)
      by_cases hc1 : v₁ ctrlC = v₂ ctrlC
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h hc1),
            ite_eq_left_iff.mpr fun h => False.elim (h hc1)]
        by_cases hc2 : v₂ ctrlC = true
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hc2),
              ite_eq_left_iff.mpr fun h => False.elim (h hc2)]
          by_cases ha : ∀ j : Fin N, (∀ idx, wires idx ≠ j) →
              PerfectCompletenessQPCP.mergeWires emb u v₁ j =
                PerfectCompletenessQPCP.mergeWires emb u v₂ j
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
          · have h1 : PerfectCompletenessQPCP.mergeWires emb u v₁ ≠
                PerfectCompletenessQPCP.mergeWires emb u v₂ :=
              fun h => hv ((PerfectCompletenessQPCP.mergeWires_inj emb).mp h).2
            have h2 : PerfectCompletenessQPCP.mergeWires emb u' v₁ ≠
                PerfectCompletenessQPCP.mergeWires emb u' v₂ :=
              fun h => hv ((PerfectCompletenessQPCP.mergeWires_inj emb).mp h).2
            rw [ite_eq_right_iff.mpr fun h => False.elim (h1 h),
                ite_eq_right_iff.mpr fun h => False.elim (h2 h)]
      · rw [ite_eq_right_iff.mpr fun h => False.elim (hc1 h),
            ite_eq_right_iff.mpr fun h => False.elim (hc1 h)]

lemma evalTemplateCircuit_mergeWires_disjoint {M q w L K N : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (emb : Fin K ↪ Fin N)
    (C : PerfectCompletenessQPCP.TemplateCircuit q L w N)
    (hC : ∀ g ∈ C, ∀ i : Fin K, PerfectCompletenessQPCP.stepDisjointWire g (emb i))
    (u u' : QubitBasis K) (v₁ v₂ : PerfectCompletenessQPCP.ComplWires emb → Bool) :
    PerfectCompletenessQPCP.evalTemplateCircuit V C
        (PerfectCompletenessQPCP.mergeWires emb u v₁)
        (PerfectCompletenessQPCP.mergeWires emb u v₂) =
      PerfectCompletenessQPCP.evalTemplateCircuit V C
        (PerfectCompletenessQPCP.mergeWires emb u' v₁)
        (PerfectCompletenessQPCP.mergeWires emb u' v₂) := by
  induction C generalizing v₁ v₂ with
  | nil =>
      simp only [PerfectCompletenessQPCP.evalTemplateCircuit_nil, Matrix.one_apply,
        PerfectCompletenessQPCP.mergeWires_inj, true_and]
  | cons g rest ih =>
      have hsplit : g :: rest = [g] ++ rest := rfl
      rw [hsplit, PerfectCompletenessQPCP.evalTemplateCircuit_append,
        PerfectCompletenessQPCP.evalTemplateCircuit_singleton, Matrix.mul_apply, Matrix.mul_apply]
      let eEmb : (QubitBasis K × (PerfectCompletenessQPCP.ComplWires emb → Bool)) ≃ QubitBasis N :=
        { toFun := fun p => PerfectCompletenessQPCP.mergeWires emb p.1 p.2
          invFun := (PerfectCompletenessQPCP.splitWiresEquiv emb).symm
          left_inv := (PerfectCompletenessQPCP.splitWiresEquiv emb).left_inv
          right_inv := (PerfectCompletenessQPCP.splitWiresEquiv emb).right_inv }
      rw [← Equiv.sum_comp eEmb, Fintype.sum_prod_type]
      conv_rhs => rw [← Equiv.sum_comp eEmb, Fintype.sum_prod_type]
      have hkill : ∀ (w_base : QubitBasis K) (w_m : QubitBasis K)
          (v_m : PerfectCompletenessQPCP.ComplWires emb → Bool),
          w_m ≠ w_base →
          PerfectCompletenessQPCP.evalTemplateStep V g
            (PerfectCompletenessQPCP.mergeWires emb w_m v_m)
            (PerfectCompletenessQPCP.mergeWires emb w_base v₂) = 0 := by
        intro w_base w_m v_m hne
        have hex : ∃ i : Fin K, w_m i ≠ w_base i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨i, hi⟩
        refine evalTemplateStep_eq_zero_of_ne_preserved V
          (stepPreservesWire_of_disjoint (hC g List.mem_cons_self i)) ?_
        simpa [PerfectCompletenessQPCP.mergeWires_wires] using hi
      rw [Finset.sum_eq_single u (fun w_m _ hne => Finset.sum_eq_zero fun v_m _ => by
        change _ * PerfectCompletenessQPCP.evalTemplateStep V g (PerfectCompletenessQPCP.mergeWires emb w_m v_m) _ = 0
        rw [hkill u w_m v_m hne, mul_zero]) (by simp)]
      conv_rhs =>
        rw [Finset.sum_eq_single u' (fun w_m _ hne => Finset.sum_eq_zero fun v_m _ => by
          change _ * PerfectCompletenessQPCP.evalTemplateStep V g (PerfectCompletenessQPCP.mergeWires emb w_m v_m) _ = 0
          rw [hkill u' w_m v_m hne, mul_zero]) (by simp)]
      refine Finset.sum_congr rfl fun v_m _ => ?_
      change PerfectCompletenessQPCP.evalTemplateCircuit V rest _
          (PerfectCompletenessQPCP.mergeWires emb u v_m) *
        PerfectCompletenessQPCP.evalTemplateStep V g
          (PerfectCompletenessQPCP.mergeWires emb u v_m) _ =
        PerfectCompletenessQPCP.evalTemplateCircuit V rest _
          (PerfectCompletenessQPCP.mergeWires emb u' v_m) *
        PerfectCompletenessQPCP.evalTemplateStep V g
          (PerfectCompletenessQPCP.mergeWires emb u' v_m) _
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
  trials : Fin T → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)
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
    else if h2 : i.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L then
      have hWd : 0 < PerfectCompletenessQPCP.dummyTrialWidth q w L := by
        unfold PerfectCompletenessQPCP.dummyTrialWidth; omega
      let k := i.val - r₀
      st.trials ⟨k / PerfectCompletenessQPCP.dummyTrialWidth q w L,
          (Nat.div_lt_iff_lt_mul hWd).mpr (by omega)⟩
        ⟨k % PerfectCompletenessQPCP.dummyTrialWidth q w L, Nat.mod_lt k hWd⟩
    else if h3 : i.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T then
      st.pathHit ⟨i.val - (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L), by omega⟩
    else if h4 : i.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T then
      st.firstHit ⟨i.val - (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T), by omega⟩
    else if _ : i.val = r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T then
      st.goodAcc
    else if h6 : i.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q then
      st.actRef ⟨i.val - (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1), by omega⟩
    else
      st.actPf ⟨i.val - (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q), by
        have := i.isLt; unfold mwWorkWidth at this; omega⟩

/-- Decode `QubitBasis (mwWorkWidth q w L r₀ T)` into `MWWorkStruct`. -/
def decodeMwWork {q w L r₀ T : ℕ} (wk : QubitBasis (mwWorkWidth q w L r₀ T)) :
    MWWorkStruct q w L r₀ T :=
  { idx := fun b => wk ⟨b.val, by unfold mwWorkWidth; omega⟩
    trials := fun t u => wk ⟨r₀ + (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val), by
      have := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt; unfold mwWorkWidth; omega⟩
    pathHit := fun t => wk ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val, by
      unfold mwWorkWidth; omega⟩
    firstHit := fun t => wk ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val, by
      unfold mwWorkWidth; omega⟩
    goodAcc := wk ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T, by
      unfold mwWorkWidth; omega⟩
    actRef := fun s => wk ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val, by
      unfold mwWorkWidth; omega⟩
    actPf := fun s => wk ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val, by
      unfold mwWorkWidth; omega⟩ }

/-- Bijection `MWWorkStruct q w L r₀ T ≃ QubitBasis (mwWorkWidth q w L r₀ T)`. -/
def mwWorkEquiv (q w L r₀ T : ℕ) :
    MWWorkStruct q w L r₀ T ≃ QubitBasis (mwWorkWidth q w L r₀ T) where
  toFun := encodeMwWork
  invFun := decodeMwWork
  left_inv st := by
    have hWd : 0 < PerfectCompletenessQPCP.dummyTrialWidth q w L := by unfold PerfectCompletenessQPCP.dummyTrialWidth; omega
    cases st with
    | mk idx tr ph fh ga ar ap =>
      dsimp [decodeMwWork, encodeMwWork]
      congr 1
      · funext b; simp [b.isLt]
      · funext t u
        have h1 : ¬ (r₀ + (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) < r₀) := by omega
        have hlt := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
        have h2 : r₀ + (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L := by omega
        have hsub : r₀ + (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) - r₀ = t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val := by omega
        simp only [h1, h2, ↓reduceDIte, hsub]
        have hdiv : (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) / PerfectCompletenessQPCP.dummyTrialWidth q w L = t.val := by
          rw [Nat.mul_comm t.val (PerfectCompletenessQPCP.dummyTrialWidth q w L), Nat.mul_add_div hWd, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
        have hmod : (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) % PerfectCompletenessQPCP.dummyTrialWidth q w L = u.val := by
          rw [Nat.mul_comm t.val (PerfectCompletenessQPCP.dummyTrialWidth q w L), Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
        congr 1 <;> exact Fin.ext (by assumption)
      · funext t
        have h1 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val < r₀) := by omega
        have h2 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        exact congrArg ph (Fin.ext (by dsimp; omega))
      · funext t
        have h1 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val < r₀) := by omega
        have h2 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T) := by omega
        have h4 : r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        exact congrArg fh (Fin.ext (by dsimp; omega))
      · have h1 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T < r₀) := by omega
        have h2 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T) := by omega
        have h4 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
      · funext s
        have h1 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀) := by omega
        have h2 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T) := by omega
        have h4 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        have h5 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val = r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        have h6 : r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q := by omega
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
        exact congrArg ar (Fin.ext (by dsimp; omega))
      · funext s
        have h1 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀) := by omega
        have h2 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L) := by omega
        have h3 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T) := by omega
        have h4 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        have h5 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val = r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T) := by omega
        have h6 : ¬ (r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q) := by omega
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
        exact congrArg ap (Fin.ext (by dsimp; omega))
  right_inv wk := by
    have hWd : 0 < PerfectCompletenessQPCP.dummyTrialWidth q w L := by unfold PerfectCompletenessQPCP.dummyTrialWidth; omega
    funext i
    dsimp [encodeMwWork, decodeMwWork]
    by_cases h1 : i.val < r₀
    · simp [h1]
    · by_cases h2 : i.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext
        dsimp
        have hdm := Nat.div_add_mod (i.val - r₀) (PerfectCompletenessQPCP.dummyTrialWidth q w L)
        rw [Nat.mul_comm] at hdm; omega
      · by_cases h3 : i.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T
        · simp only [h1, h2, h3, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · by_cases h4 : i.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · by_cases h5 : i.val = r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T
            · simp only [h1, h2, h3, h4, ↓reduceDIte]
              rw [dite_eq_left_iff.mpr fun h => False.elim (h h5)]
              congr 1; exact Fin.ext h5.symm
            · by_cases h6 : i.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q
              · simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              · simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)

instance instFintypeMWWorkStruct (q w L r₀ T : ℕ) : Fintype (MWWorkStruct q w L r₀ T) :=
  Fintype.ofEquiv (QubitBasis (mwWorkWidth q w L r₀ T)) (mwWorkEquiv q w L r₀ T).symm

/-- All-zero `MWWorkStruct`. -/
def initMwWork (q w L r₀ T : ℕ) : MWWorkStruct q w L r₀ T where
  idx := zeroQubits r₀
  trials := fun _ => zeroQubits (PerfectCompletenessQPCP.dummyTrialWidth q w L)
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
    (tr : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (newEnv : QubitBasis q) :
    QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
  let p := PerfectCompletenessQPCP.decodeDummyWires tr
  PerfectCompletenessQPCP.encodeDummyWires (p.1, (p.2.1, (p.2.2.1, newEnv)))

@[simp]
lemma decodeDummyWires_setEnvDummy {q w L : ℕ}
    (tr : QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) (newEnv : QubitBasis q) :
    PerfectCompletenessQPCP.decodeDummyWires (setEnvDummy tr newEnv) =
      let p := PerfectCompletenessQPCP.decodeDummyWires tr
      (p.1, (p.2.1, (p.2.2.1, newEnv))) :=
  (PerfectCompletenessQPCP.dummyWiresEquiv q w L).left_inv _

/-- Canonical wire configuration on `strongVerTotalWires M q w L r₀ T N_half` with `cleanScratch = 0`
and fixed selection outcome `d`. -/
def mkStrongVerState {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (oneBit outBit : Bool)
    (meas stay : Fin (2 * N_half) → Bool)
    (dp : (Fin (2 * N_half + 1) × Fin (2 * N_half + 1)) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T))
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    QubitBasis (strongVerTotalWires M q w L r₀ T N_half) :=
  let W₀ := baseSelWires M q w L r₀
  let baseBits := PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
  fun z =>
    if h0 : z.val < W₀ then
      if z.val = (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val then oneBit
      else if z.val = (PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val then outBit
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
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool) :
    (QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) ↪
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
      have hidx : (⟨(strongVerProofWire M q w L r₀ T N_half a).val - strongSelTotalWires M q w L r₀ T N_half, by dsimp [strongVerProofWire]; omega⟩ : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) = a := Fin.ext (by dsimp [strongVerProofWire]; omega)
      simpa [hidx] using ha

@[simp]
lemma embStep_apply {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    embStep d meas p =
      mkStrongVerState d false false meas (fun _ => false) (fun _ => false) p.1 p.2 := rfl

section MkStrongVerStateSimp

variable {M q w L r₀ T N_half : ℕ}
  (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
  (oneBit outBit : Bool)
  (meas stay : Fin (2 * N_half) → Bool)
  (dp : (Fin (2 * N_half + 1) × Fin (2 * N_half + 1)) → Bool)
  (wk : QubitBasis (mwWorkWidth q w L r₀ T))
  (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))

@[simp]
lemma mkStrongVerState_one :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (strongVerOneWire M q w L r₀ T N_half) = oneBit := by
  have hlt : (strongVerOneWire M q w L r₀ T N_half).val < baseSelWires M q w L r₀ :=
    (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
  unfold mkStrongVerState; dsimp only
  have heq : (strongVerOneWire M q w L r₀ T N_half).val =
      (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val := rfl
  simp only [hlt, ↓reduceDIte]; simp only [heq, ↓reduceIte]

@[simp]
lemma mkStrongVerState_naOut :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (strongVerNAOutWire M q w L r₀ T N_half) = outBit := by
  have hlt : (strongVerNAOutWire M q w L r₀ T N_half).val < baseSelWires M q w L r₀ :=
    (PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).isLt
  have hne : (strongVerNAOutWire M q w L r₀ T N_half).val ≠
      (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerNAOutWire, embBaseToStrongVer, PerfectCompletenessQPCP.selNAOutWire,
      PerfectCompletenessQPCP.selOneWire, PerfectCompletenessQPCP.offCtrlConsts,
      PerfectCompletenessQPCP.offNAOut]
  unfold mkStrongVerState; dsimp only
  have heq : (strongVerNAOutWire M q w L r₀ T N_half).val =
      (PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val := rfl
  simp only [hlt, ↓reduceDIte]; simp only [hne, ↓reduceIte]; simp only [heq, ↓reduceIte]

@[simp]
lemma mkStrongVerState_naQuery
    (a : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) (bit : Fin L) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (strongVerNAQueryWire M q w L r₀ T N_half a bit) =
    PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
      (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit) := by
  have hlt : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
    (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
  have hab := PerfectCompletenessQPCP.pairIdx_lt a.isLt bit.isLt
  have hne1 : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val ≠
      (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerNAQueryWire, embBaseToStrongVer, PerfectCompletenessQPCP.selNAQueryWire,
      PerfectCompletenessQPCP.selOneWire, PerfectCompletenessQPCP.offCtrlConsts,
      PerfectCompletenessQPCP.offNAOut]; omega
  have hne2 : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val ≠
      (PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerNAQueryWire, embBaseToStrongVer, PerfectCompletenessQPCP.selNAQueryWire,
      PerfectCompletenessQPCP.selNAOutWire, PerfectCompletenessQPCP.offNAOut]; omega
  unfold mkStrongVerState; dsimp only
  simp only [hlt, ↓reduceDIte, hne1, hne2, ↓reduceIte]
  rfl

@[simp]
lemma mkStrongVerState_path (r : Fin (2 ^ r₀)) (s : Fin q) (bit : Fin L) :
    mkStrongVerState d oneBit outBit meas stay dp wk u_pf
      (strongVerPathWire M q w L r₀ T N_half r s bit) =
    PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
      (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit) := by
  have hlt : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
    (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
  have hne1 : (strongVerPathWire M q w L r₀ T N_half r s bit).val ≠
      (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerPathWire, embBaseToStrongVer, PerfectCompletenessQPCP.selPathWire,
      PerfectCompletenessQPCP.selDummyBlockWire, PerfectCompletenessQPCP.selOneWire,
      PerfectCompletenessQPCP.offSelDummy, PerfectCompletenessQPCP.offCtrlConsts,
      PerfectCompletenessQPCP.offNAOut]; omega
  have hne2 : (strongVerPathWire M q w L r₀ T N_half r s bit).val ≠
      (PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).val := by
    simp [strongVerPathWire, embBaseToStrongVer, PerfectCompletenessQPCP.selPathWire,
      PerfectCompletenessQPCP.selDummyBlockWire, PerfectCompletenessQPCP.selNAOutWire,
      PerfectCompletenessQPCP.offSelDummy, PerfectCompletenessQPCP.offCtrlConsts,
      PerfectCompletenessQPCP.offNAOut]; omega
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
  have hlt_p := PerfectCompletenessQPCP.pairIdx_lt p.1.isLt p.2.isLt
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
    (a : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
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
    (u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    mwTrialWire M q w L r₀ T N_half t u =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val), by
          have := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwTrialWire, mwWorkWire, offMwTrials, offMwIdx]; omega

lemma mwPathHitWire_eq_mwWorkWire (t : Fin T) :
    mwPathHitWire M q w L r₀ T N_half t =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwPathHitWire, mwWorkWire, offMwPathHit, offMwTrials, offMwIdx]; omega

lemma mwFirstHitWire_eq_mwWorkWire (t : Fin T) :
    mwFirstHitWire M q w L r₀ T N_half t =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwFirstHitWire, mwWorkWire, offMwFirstHit, offMwPathHit, offMwTrials, offMwIdx]; omega

lemma mwGoodAccWire_eq_mwWorkWire :
    mwGoodAccWire M q w L r₀ T N_half =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwGoodAccWire, mwWorkWire, offMwGoodAcc, offMwFirstHit, offMwPathHit, offMwTrials,
    offMwIdx]; omega

lemma mwActBellWire_eq_mwWorkWire (k : Fin (2 * q)) :
    mwActBellWire M q w L r₀ T N_half k =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + k.val, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwActBellWire, mwWorkWire, offMwActBell, offMwGoodAcc, offMwFirstHit, offMwPathHit,
    offMwTrials, offMwIdx]; omega

end MkStrongVerStateSimp

/-! ### Classicality and Exact Action of `mwRoutingFullCircuit` -/

lemma isClassicalCircuit_compCurPathCircuit (M q w L r₀ T N_half : ℕ) :
    PerfectCompletenessQPCP.IsClassicalCircuit (compCurPathCircuit M q w L r₀ T N_half) := by
  unfold compCurPathCircuit
  refine PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun r _ => ?_
  dsimp only
  refine PerfectCompletenessQPCP.isClassicalCircuit_append
    (PerfectCompletenessQPCP.isClassicalCircuit_append ?hcomp ?_)
    (PerfectCompletenessQPCP.isClassicalCircuit_reverse ?hcomp)
  case hcomp =>
    refine PerfectCompletenessQPCP.isClassicalCircuit_append ?_
      (PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _)
    refine PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun b _ g hg => ?_
    split_ifs at hg
    · simp only [List.mem_singleton] at hg; subst hg; rfl
    · exact False.elim (List.not_mem_nil hg)
  · refine PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun s _ g hg => ?_
    rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩; rfl

lemma isClassicalCircuit_mwRoutingFullCircuit (M q w L r₀ T N_half : ℕ) :
    PerfectCompletenessQPCP.IsClassicalCircuit (mwRoutingFullCircuit M q w L r₀ T N_half) := by
  unfold mwRoutingFullCircuit
  refine PerfectCompletenessQPCP.isClassicalCircuit_append
    (PerfectCompletenessQPCP.isClassicalCircuit_append
      (isClassicalCircuit_compCurPathCircuit M q w L r₀ T N_half) ?_)
    (PerfectCompletenessQPCP.isClassicalCircuit_reverse
      (isClassicalCircuit_compCurPathCircuit M q w L r₀ T N_half))
  refine PerfectCompletenessQPCP.isClassicalCircuit_append
    (PerfectCompletenessQPCP.isClassicalCircuit_append
      (PerfectCompletenessQPCP.isClassicalCircuit_append ?_ ?_) ?_) ?_
  · unfold mwPathHitCircuit
    exact PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun _ _ =>
      PerfectCompletenessQPCP.isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _
  · unfold mwFirstHitCircuit
    refine PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun t _ => ?_
    dsimp only
    refine PerfectCompletenessQPCP.isClassicalCircuit_append
      (PerfectCompletenessQPCP.isClassicalCircuit_append
        (PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _) ?_)
      (PerfectCompletenessQPCP.isClassicalCircuit_reverse
        (PerfectCompletenessQPCP.isClassicalCircuit_prefixMatchCircuit _ _ _ _))
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
  · unfold mwSelectTrialRefCircuit
    refine PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun t _ => ?_
    dsimp only
    refine PerfectCompletenessQPCP.isClassicalCircuit_append ?_
      (PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun _ _ =>
        PerfectCompletenessQPCP.isClassicalCircuit_cswapCircuit _ _ _ _ _ _)
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
  · unfold mwRouteProofCircuit
    refine PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun s _ =>
      PerfectCompletenessQPCP.isClassicalCircuit_flatMap _ _ fun a _ => ?_
    dsimp only
    refine PerfectCompletenessQPCP.isClassicalCircuit_append
      (PerfectCompletenessQPCP.isClassicalCircuit_append
        (PerfectCompletenessQPCP.isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _)
        (PerfectCompletenessQPCP.isClassicalCircuit_cswapCircuit _ _ _ _ _ _))
      (PerfectCompletenessQPCP.isClassicalCircuit_reverse
        (PerfectCompletenessQPCP.isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _))

/-- Mathematical state transformation performed by `mwSelectTrialRefCircuit` on
`(goodAcc, trials, actRef)` given fixed `firstHit : Fin T → Bool`. -/
def runSelectTrialRefPure {q w L T : ℕ} (firstHit : Fin T → Bool)
    (init : Bool × (Fin T → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q) :
    Bool × (Fin T → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q :=
  (List.finRange T).foldl
    (fun ⟨ga, tr, ar⟩ t =>
      if firstHit t then
        let dec := PerfectCompletenessQPCP.decodeDummyWires (tr t)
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
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    MWWorkStruct q w L r₀ T ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) :=
  let r : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
  let S_r := PerfectCompletenessQPCP.pathOfValidDummy (d r) (hd r)
  let ph : Fin T → Bool := fun t =>
    xor (decide ((PerfectCompletenessQPCP.decodeDummyWires (st.trials t)).1 =
          PerfectCompletenessQPCP.encodePathBits L S_r))
      (st.pathHit t)
  let fh : Fin T → Bool := fun t =>
    xor (decide (ph t = true ∧ ∀ i : Fin T, i.val < t.val → ph i = false))
      (st.firstHit t)
  let ⟨ga', tr', ar'⟩ := runSelectTrialRefPure fh (st.goodAcc, st.trials, st.actRef)
  let slot_r := PerfectCompletenessQPCP.selRoundSlotOf 0 hML d hd r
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
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T))
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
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
    PerfectCompletenessQPCP.updateWire (withCurPath curP x) w_idx b =
      withCurPath curP (PerfectCompletenessQPCP.updateWire x w_idx b) := by
  funext z
  by_cases hzw : z = w_idx
  · subst hzw
    rw [withCurPath_other curP _ hw]
    simp [PerfectCompletenessQPCP.updateWire]
  · by_cases h1 : offScrCurPath M q w L r₀ T ≤ z.val
    · by_cases h2 : z.val < offScrCurPath M q w L r₀ T + q * L
      · unfold withCurPath
        simp [PerfectCompletenessQPCP.updateWire, hzw, h1, h2]
      · rw [withCurPath_other curP _ (Or.inr (Nat.le_of_not_lt h2))]
        simp [PerfectCompletenessQPCP.updateWire, hzw,
          withCurPath_other curP x (Or.inr (Nat.le_of_not_lt h2))]
    · rw [withCurPath_other curP _ (Or.inl (Nat.lt_of_not_le h1))]
      simp [PerfectCompletenessQPCP.updateWire, hzw,
        withCurPath_other curP x (Or.inl (Nat.lt_of_not_le h1))]

lemma updateWire_embStep_mwWork {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T))
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    (i : Fin (mwWorkWidth q w L r₀ T)) (b : Bool) :
    PerfectCompletenessQPCP.updateWire (embStep d meas (wk, u_pf))
      (mwWorkWire M q w L r₀ T N_half i) b =
    embStep d meas (updateWire wk i b, u_pf) := by
  funext z
  simp only [embStep_apply]
  by_cases hzi : z = mwWorkWire M q w L r₀ T N_half i
  · subst hzi
    simp [PerfectCompletenessQPCP.updateWire, mkStrongVerState_mwWork, updateWire]
  · simp only [PerfectCompletenessQPCP.updateWire, hzi, ↓reduceIte]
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
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (wk : QubitBasis (mwWorkWidth q w L r₀ T))
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    (a : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) (b : Bool) :
    PerfectCompletenessQPCP.updateWire (embStep d meas (wk, u_pf))
      (strongVerProofWire M q w L r₀ T N_half a) b =
    embStep d meas (wk, updateWire u_pf a b) := by
  funext z
  simp only [embStep_apply]
  by_cases hza : z = strongVerProofWire M q w L r₀ T N_half a
  · subst hza
    simp [PerfectCompletenessQPCP.updateWire, mkStrongVerState_proof, updateWire]
  · simp only [PerfectCompletenessQPCP.updateWire, hza, ↓reduceIte]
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
                    Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) ≠ a :=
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
    (t : Fin T) (u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    encodeMwWork st
      ⟨r₀ + (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val), by
        have := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt; unfold mwWorkWidth; omega⟩ =
    st.trials t u :=
  congrFun (congrFun (congrArg MWWorkStruct.trials (decodeMwWork_encodeMwWork st)) t) u

lemma encodeMwWork_pathHit {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (t : Fin T) :
    encodeMwWork st
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val, by
        unfold mwWorkWidth; omega⟩ = st.pathHit t :=
  congrFun (congrArg MWWorkStruct.pathHit (decodeMwWork_encodeMwWork st)) t

lemma encodeMwWork_firstHit {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (t : Fin T) :
    encodeMwWork st
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val, by
        unfold mwWorkWidth; omega⟩ = st.firstHit t :=
  congrFun (congrArg MWWorkStruct.firstHit (decodeMwWork_encodeMwWork st)) t

lemma encodeMwWork_goodAcc {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) :
    encodeMwWork st
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T, by
        unfold mwWorkWidth; omega⟩ = st.goodAcc :=
  congrArg MWWorkStruct.goodAcc (decodeMwWork_encodeMwWork st)

lemma encodeMwWork_actRef {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (s : Fin q) :
    encodeMwWork st
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val, by
        unfold mwWorkWidth; omega⟩ = st.actRef s :=
  congrFun (congrArg MWWorkStruct.actRef (decodeMwWork_encodeMwWork st)) s

lemma encodeMwWork_actPf {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T) (s : Fin q) :
    encodeMwWork st
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val, by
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
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + t.val, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with pathHit := updateWire st.pathHit t b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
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
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + t.val, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with firstHit := updateWire st.firstHit t b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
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
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with goodAcc := b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
    rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_pathHit]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_firstHit]
  · simp [updateWire]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actRef]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actPf]

lemma updateWire_encodeMwWork_actRef {q w L r₀ T : ℕ} (st : MWWorkStruct q w L r₀ T)
    (s : Fin q) (b : Bool) :
    updateWire (encodeMwWork st)
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with actRef := updateWire st.actRef s b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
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
      ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val, by
        unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with actPf := updateWire st.actPf s b } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt := PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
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
    (t : Fin T) (u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)) (b : Bool) :
    updateWire (encodeMwWork st)
      ⟨r₀ + (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val), by
        have := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt; unfold mwWorkWidth; omega⟩ b =
    encodeMwWork { st with trials := fun t' => if t' = t then updateWire (st.trials t) u b else st.trials t' } := by
  apply (mwWorkEquiv q w L r₀ T).symm.injective
  change decodeMwWork _ = decodeMwWork _
  rw [decodeMwWork_encodeMwWork]
  have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
  dsimp [decodeMwWork]
  congr 1
  · funext b'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_idx]
  · funext t' u'
    have hlt' := PerfectCompletenessQPCP.pairIdx_lt t'.isLt u'.isLt
    by_cases htt : t' = t
    · subst htt
      simp only [↓reduceIte]
      by_cases huu : u' = u
      · subst huu; simp [updateWire]
      · have hne_u : u'.val ≠ u.val := fun hv => huu (Fin.ext hv)
        rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
        simp [updateWire, huu]
    · simp only [htt, ↓reduceIte]
      have hne_pair : t'.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u'.val ≠
          t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val := fun heq =>
        htt (Fin.ext (PerfectCompletenessQPCP.pairIdx_inj u'.isLt u.isLt heq).1)
      rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_trials]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_pathHit]
  · funext t'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_firstHit]
  · rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_goodAcc]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actRef]
  · funext s'; rw [updateWire_of_ne _ _ _ _ (by omega), encodeMwWork_actPf]

lemma mwActRefWire_eq_mwWorkWire {M q w L r₀ T N_half : ℕ} (s : Fin q) :
    mwActRefWire M q w L r₀ T N_half s =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + s.val, by
          unfold mwWorkWidth; omega⟩ := by
  ext; simp [mwActRefWire, mwActBellWire, mwWorkWire, offMwActBell, offMwGoodAcc, offMwFirstHit,
    offMwPathHit, offMwTrials, offMwIdx]; omega

lemma mwActPfWire_eq_mwWorkWire {M q w L r₀ T N_half : ℕ} (s : Fin q) :
    mwActPfWire M q w L r₀ T N_half s =
      mwWorkWire M q w L r₀ T N_half
        ⟨r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + q + s.val, by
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
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (r : Fin (2 ^ r₀)) : QubitBasis (q * L) :=
  fun k =>
    have hL : 0 < L := pos_L_of_fin_q_mul_L k
    (PerfectCompletenessQPCP.decodeDummyWires (d r)).1
      ⟨k.val / L, (Nat.div_lt_iff_lt_mul hL).mpr k.isLt⟩
      ⟨k.val % L, Nat.mod_lt k.val hL⟩

@[simp]
lemma curPathBitsOf_pair {q w L r₀ : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (r : Fin (2 ^ r₀)) (s : Fin q) (bit : Fin L) :
    curPathBitsOf d r ⟨s.val * L + bit.val, PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩ =
      (PerfectCompletenessQPCP.decodeDummyWires (d r)).1 s bit := by
  have hL : 0 < L := Nat.zero_lt_of_lt bit.isLt
  unfold curPathBitsOf
  dsimp only
  have hdiv : (s.val * L + bit.val) / L = s.val := by
    rw [Nat.mul_comm s.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
  have hmod : (s.val * L + bit.val) % L = bit.val := by
    rw [Nat.mul_comm s.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
  have hs_eq : (⟨(s.val * L + bit.val) / L,
      (Nat.div_lt_iff_lt_mul (pos_L_of_fin_q_mul_L ⟨s.val * L + bit.val, PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩)).mpr
        (PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt)⟩ : Fin q) = s := Fin.ext hdiv
  have hb_eq : (⟨(s.val * L + bit.val) % L,
      Nat.mod_lt (s.val * L + bit.val) (pos_L_of_fin_q_mul_L ⟨s.val * L + bit.val, PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩)⟩ : Fin L) = bit := Fin.ext hmod
  rw [hs_eq, hb_eq]

/-- Intermediate classical state during `mwRoutingFullCircuit` with `curP` on `scrCurPath` and
all other clean-scratch wires `false`. -/
def routingState {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (curP : QubitBasis (q * L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    QubitBasis (strongVerTotalWires M q w L r₀ T N_half) :=
  withCurPath curP (embStep d meas (encodeMwWork st, u_pf))

section RoutingStateLemmas

variable {M q w L r₀ T N_half : ℕ}
  (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
  (meas : Fin (2 * N_half) → Bool)
  (curP : QubitBasis (q * L))
  (st : MWWorkStruct q w L r₀ T)
  (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))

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
      curP ⟨s.val * L + bit.val, PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩ :=
  withCurPath_scrCurPathFlat curP _ _

@[simp]
lemma routingState_mwIdx (b : Fin r₀) :
    routingState d meas curP st u_pf (mwIdxWire M q w L r₀ T N_half b) = st.idx b := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp [mwIdxWire, offMwIdx, offMwWork, offScrCurPath, offScrPrefR0, offCleanScr]; omega))]
  rw [mwIdxWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_idx]

@[simp]
lemma routingState_mwTrial (t : Fin T)
    (u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    routingState d meas curP st u_pf (mwTrialWire M q w L r₀ T N_half t u) = st.trials t u := by
  have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwTrialWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwTrialWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_trials]

@[simp]
lemma routingState_mwPathHit (t : Fin T) :
    routingState d meas curP st u_pf (mwPathHitWire M q w L r₀ T N_half t) = st.pathHit t := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwPathHitWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwPathHitWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_pathHit]

@[simp]
lemma routingState_mwFirstHit (t : Fin T) :
    routingState d meas curP st u_pf (mwFirstHitWire M q w L r₀ T N_half t) = st.firstHit t := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwFirstHitWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwFirstHit offMwPathHit offMwTrials offMwIdx
      mwWorkWidth; omega))]
  rw [mwFirstHitWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_firstHit]

@[simp]
lemma routingState_mwGoodAcc :
    routingState d meas curP st u_pf (mwGoodAccWire M q w L r₀ T N_half) = st.goodAcc := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwGoodAccWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwGoodAcc offMwFirstHit offMwPathHit
      offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwGoodAccWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_goodAcc]

@[simp]
lemma routingState_mwActRef (s : Fin q) :
    routingState d meas curP st u_pf (mwActRefWire M q w L r₀ T N_half s) = st.actRef s := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwActRefWire, mwActBellWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwActBell offMwGoodAcc offMwFirstHit
      offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwActRefWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_actRef]

@[simp]
lemma routingState_mwActPf (s : Fin q) :
    routingState d meas curP st u_pf (mwActPfWire M q w L r₀ T N_half s) = st.actPf s := by
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [mwActPfWire, mwActBellWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwActBell offMwGoodAcc offMwFirstHit
      offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega))]
  rw [mwActPfWire_eq_mwWorkWire, mkStrongVerState_mwWork, encodeMwWork_actPf]

@[simp]
lemma routingState_proof (a : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    routingState d meas curP st u_pf (strongVerProofWire M q w L r₀ T N_half a) = u_pf a := by
  have h1 := offScrZero_end M q w L r₀ T
  have h2 := offMwDP_end M q w L r₀ T N_half
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL at h1
  unfold offMwDP offMwStay offMwMeas at h2
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    dsimp [strongVerProofWire]; omega))]
  exact mkStrongVerState_proof d false false meas (fun _ => false) (fun _ => false) _ u_pf a

@[simp]
lemma routingState_naQuery (a : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    (bit : Fin L) :
    routingState d meas curP st u_pf (strongVerNAQueryWire M q w L r₀ T N_half a bit) =
      PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
        (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit) := by
  have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
    (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))]
  exact mkStrongVerState_naQuery d false false meas (fun _ => false) (fun _ => false) _ u_pf a bit

@[simp]
lemma routingState_path (r : Fin (2 ^ r₀)) (s : Fin q) (bit : Fin L) :
    routingState d meas curP st u_pf (strongVerPathWire M q w L r₀ T N_half r s bit) =
      PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d
        (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit) := by
  have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
    (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))]
  exact mkStrongVerState_path d false false meas (fun _ => false) (fun _ => false) _ u_pf r s bit

@[simp]
lemma routingState_scrPrefR0 (s : Fin (r₀ + 1)) :
    routingState d meas curP st u_pf (scrPrefR0Wire M q w L r₀ T N_half s) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inl (by
    simp only [scrPrefR0Wire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrCurPath; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrPrefR0Wire, PerfectCompletenessQPCP.mkBlockWire_val]; unfold offScrPrefR0; omega)
    (by simp only [scrPrefR0Wire, PerfectCompletenessQPCP.mkBlockWire_val]; omega)

@[simp]
lemma routingState_scrEqQL (s : Fin (2 * (q * L) + 1)) :
    routingState d meas curP st u_pf (scrEqQLWire M q w L r₀ T N_half s) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    simp only [scrEqQLWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrEqQL; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrEqQLWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrEqQL offScrCurPath offScrPrefR0; omega)
    (by simp only [scrEqQLWire, PerfectCompletenessQPCP.mkBlockWire_val]; omega)

@[simp]
lemma routingState_scrPrefT (s : Fin (T + 1)) :
    routingState d meas curP st u_pf (scrPrefTWire M q w L r₀ T N_half s) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    simp only [scrPrefTWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrPrefT offScrEqQL; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrPrefTWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega)
    (by simp only [scrPrefTWire, PerfectCompletenessQPCP.mkBlockWire_val]; omega)

@[simp]
lemma routingState_scrEqL (s : Fin (2 * L + 1)) :
    routingState d meas curP st u_pf (scrEqLWire M q w L r₀ T N_half s) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood offScrRouteMatch at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    simp only [scrEqLWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrEqL offScrPrefT offScrEqQL; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrEqLWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega)
    (by simp only [scrEqLWire, PerfectCompletenessQPCP.mkBlockWire_val]; omega)

@[simp]
lemma routingState_scrRouteMatch :
    routingState d meas curP st u_pf (scrRouteMatchWire M q w L r₀ T N_half) = false := by
  have h1 := offScrZero_end M q w L r₀ T
  unfold offScrZero offScrGood at h1
  rw [routingState_not_curPath d meas curP st u_pf (Or.inr (by
    simp only [scrRouteMatchWire, PerfectCompletenessQPCP.mkBlockWire_val]
    unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL; omega))]
  exact mkStrongVerState_cleanScr d false false meas (fun _ => false) (fun _ => false) _ u_pf
    (by simp only [scrRouteMatchWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega)
    (by simp only [scrRouteMatchWire, PerfectCompletenessQPCP.mkBlockWire_val]; omega)

lemma updateWire_routingState_scrCurPathFlat (k : Fin (q * L)) (b : Bool) :
    PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (scrCurPathFlatWire M q w L r₀ T N_half k) b =
    routingState d meas (updateWire curP k b) st u_pf := by
  funext z
  by_cases hzk : z = scrCurPathFlatWire M q w L r₀ T N_half k
  · subst hzk
    simp [PerfectCompletenessQPCP.updateWire, routingState, updateWire]
  · simp only [PerfectCompletenessQPCP.updateWire, hzk, ↓reduceIte, routingState]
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
    PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwPathHitWire M q w L r₀ T N_half t) b =
    routingState d meas curP { st with pathHit := updateWire st.pathHit t b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwPathHitWire, PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwPathHit offMwTrials offMwIdx
        mwWorkWidth; omega)),
    mwPathHitWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_pathHit]

lemma updateWire_routingState_firstHit (t : Fin T) (b : Bool) :
    PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwFirstHitWire M q w L r₀ T N_half t) b =
    routingState d meas curP { st with firstHit := updateWire st.firstHit t b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwFirstHitWire, PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwFirstHit offMwPathHit offMwTrials offMwIdx
        mwWorkWidth; omega)),
    mwFirstHitWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_firstHit]

lemma updateWire_routingState_goodAcc (b : Bool) :
    PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwGoodAccWire M q w L r₀ T N_half) b =
    routingState d meas curP { st with goodAcc := b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwGoodAccWire, PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwGoodAcc offMwFirstHit offMwPathHit
        offMwTrials offMwIdx mwWorkWidth; omega)),
    mwGoodAccWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_goodAcc]

lemma updateWire_routingState_actRef (s : Fin q) (b : Bool) :
    PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwActRefWire M q w L r₀ T N_half s) b =
    routingState d meas curP { st with actRef := updateWire st.actRef s b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwActRefWire, mwActBellWire, PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwActBell offMwGoodAcc offMwFirstHit
        offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega)),
    mwActRefWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_actRef]

lemma updateWire_routingState_actPf (s : Fin q) (b : Bool) :
    PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwActPfWire M q w L r₀ T N_half s) b =
    routingState d meas curP { st with actPf := updateWire st.actPf s b } u_pf := by
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwActPfWire, mwActBellWire, PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwActBell offMwGoodAcc offMwFirstHit
        offMwPathHit offMwTrials offMwIdx mwWorkWidth; omega)),
    mwActPfWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_actPf]

lemma updateWire_routingState_trial (t : Fin T)
    (u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)) (b : Bool) :
    PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
      (mwTrialWire M q w L r₀ T N_half t u) b =
    routingState d meas curP
      { st with trials := fun t' => if t' = t then updateWire (st.trials t) u b else st.trials t' }
      u_pf := by
  have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
  unfold routingState
  rw [updateWire_withCurPath_comm _ _ b (Or.inl (by
      simp only [mwTrialWire, PerfectCompletenessQPCP.mkBlockWire_val]
      unfold offScrCurPath offScrPrefR0 offCleanScr offMwTrials offMwIdx mwWorkWidth; omega)),
    mwTrialWire_eq_mwWorkWire, updateWire_embStep_mwWork, updateWire_encodeMwWork_trial]

lemma updateWire_routingState_proof
    (a : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) (b : Bool) :
    PerfectCompletenessQPCP.updateWire (routingState d meas curP st u_pf)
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
    (l : List α) (stepC : α → PerfectCompletenessQPCP.TemplateCircuit q L w N)
    (emb : β → QubitBasis N) (stepP : β → α → β) (b : β)
    (hstep : ∀ (b' : β) (a : α), a ∈ l →
      PerfectCompletenessQPCP.runClassicalCircuit (stepC a) (emb b') = emb (stepP b' a)) :
    PerfectCompletenessQPCP.runClassicalCircuit (l.flatMap stepC) (emb b) =
      emb (l.foldl stepP b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a rest ih =>
      rw [List.flatMap_cons, PerfectCompletenessQPCP.runClassicalCircuit_append,
        hstep b a List.mem_cons_self, List.foldl_cons]
      exact ih (stepP b a) fun b' a' ha' => hstep b' a' (List.mem_cons_of_mem a ha')

/-- Step 0 of `mwRoutingFullCircuit`: `compCurPathCircuit` XORs `curPathBitsOf d (bitVecEquivFin r₀ st.idx)`
onto `scrCurPath` while restoring `mwIdx` and `scrPrefR0`. -/
theorem runClassicalCircuit_compCurPathCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (curP : QubitBasis (q * L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    PerfectCompletenessQPCP.runClassicalCircuit
        (compCurPathCircuit M q w L r₀ T N_half)
        (routingState d meas curP st u_pf) =
      routingState d meas
        (fun k => xor (curPathBitsOf d (bitVecEquivFin r₀ st.idx) k) (curP k))
        st u_pf := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let r_st : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
  let isTarg (z : Fin N) : Prop :=
    offScrCurPath M q w L r₀ T ≤ z.val ∧ z.val < offScrCurPath M q w L r₀ T + q * L
  let roundFn (r : Fin (2 ^ r₀)) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    let flipR : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange r₀).flatMap fun b =>
        if r.val.testBit b.val then [.pauliX (mwIdxWire M q w L r₀ T N_half b)] else []
    let pmZero : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      PerfectCompletenessQPCP.prefixMatchCircuit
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
    let copyR : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange q).flatMap fun s =>
        (List.finRange L).map fun bit =>
          .toffoli ctrlR
            (strongVerPathWire M q w L r₀ T N_half r s bit)
            (scrCurPathWire M q w L r₀ T N_half s bit)
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                (strongVerPathWire M q w L r₀ T N_half r s bit).val
              unfold offScrPrefR0 offCleanScr offMwWork; omega))
            (fin_ne_of_val_ne (by
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath; omega))
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              change (strongVerPathWire M q w L r₀ T N_half r s bit).val ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))
    compR ++ copyR ++ compR.reverse
  have hround : ∀ (r : Fin (2 ^ r₀)) (p : QubitBasis (q * L)),
      PerfectCompletenessQPCP.runClassicalCircuit (roundFn r) (routingState d meas p st u_pf) =
        routingState d meas
          (if r = r_st then (fun k => xor (curPathBitsOf d r k) (p k)) else p)
          st u_pf := by
    intro r p
    dsimp only [roundFn]
    set flipR : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange r₀).flatMap fun b =>
        if r.val.testBit b.val then [.pauliX (mwIdxWire M q w L r₀ T N_half b)] else []
    have hpm_disj : ∀ (b : Fin r₀) (s : Fin (r₀ + 1)),
        mwIdxWire M q w L r₀ T N_half b ≠ scrPrefR0Emb M q w L r₀ T N_half s :=
      fun b s => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials at h0
        change offMwIdx M q w L r₀ + b.val ≠ offScrPrefR0 M q w L r₀ T + s.val
        unfold offScrPrefR0; omega)
    set pmZero : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      PerfectCompletenessQPCP.prefixMatchCircuit
        (mwIdxWire M q w L r₀ T N_half) (fun _ => false) (scrPrefR0Emb M q w L r₀ T N_half) hpm_disj
    set compR := flipR ++ pmZero
    let ctrlR := scrPrefR0Wire M q w L r₀ T N_half (Fin.last r₀)
    set copyR : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange q).flatMap _
    let y₀ := routingState d meas p st u_pf
    have hdisj_compR : ∀ z : Fin N, isTarg z → ∀ g ∈ compR,
        PerfectCompletenessQPCP.stepDisjointWire g z := by
      intro z hz
      refine PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_
      · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ z fun b _ g hg => ?_
        split_ifs at hg
        · simp only [List.mem_singleton] at hg; subst hg
          refine fin_ne_of_val_ne ?_
          have hb : (mwIdxWire M q w L r₀ T N_half b).val < offCleanScr M q w L r₀ T := by
            change offMwIdx M q w L r₀ + b.val < offCleanScr M q w L r₀ T
            unfold offCleanScr offMwIdx offMwWork mwWorkWidth; omega
          have := hz.1; unfold offScrCurPath offScrPrefR0 at this; omega
        · exact False.elim (List.not_mem_nil hg)
      · refine PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ z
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
        PerfectCompletenessQPCP.runClassicalCircuit copyR u z = u z := by
      intro u z hnz
      refine PerfectCompletenessQPCP.runClassicalCircuit_untouched copyR z (fun g hg => ?_) u
      rcases List.mem_flatMap.mp hg with ⟨s, _, hs⟩
      rcases List.mem_map.mp hs with ⟨bit, _, rfl⟩
      intro hsome
      have hzv : scrCurPathWire M q w L r₀ T N_half s bit = z :=
        Option.some.inj hsome
      apply hnz
      rw [← hzv]
      have hsb := PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
      change offScrCurPath M q w L r₀ T ≤ offScrCurPath M q w L r₀ T + (s.val * L + bit.val) ∧
        offScrCurPath M q w L r₀ T + (s.val * L + bit.val) < offScrCurPath M q w L r₀ T + q * L
      omega
    have hflip :
        (∀ z : Fin N, (∀ b : Fin r₀, z ≠ mwIdxWire M q w L r₀ T N_half b) →
          PerfectCompletenessQPCP.runClassicalCircuit flipR y₀ z = y₀ z) ∧
        (∀ b : Fin r₀,
          PerfectCompletenessQPCP.runClassicalCircuit flipR y₀ (mwIdxWire M q w L r₀ T N_half b) =
            xor (r.val.testBit b.val) (st.idx b)) := by
      refine PerfectCompletenessQPCP.runClassicalCircuit_finRange_pointwise
        (fun b : Fin r₀ =>
          if r.val.testBit b.val then [.pauliX (mwIdxWire M q w L r₀ T N_half b)] else [])
        (mwIdxWire M q w L r₀ T N_half)
        (fun _ _ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h))
        (fun b => xor (r.val.testBit b.val) (st.idx b))
        y₀ (fun b st' _ hstb => ?_)
      have hy0_idx : y₀ (mwIdxWire M q w L r₀ T N_half b) = st.idx b :=
        routingState_mwIdx d meas p st u_pf b
      by_cases htb : r.val.testBit b.val
      · simp only [htb, ↓reduceIte, PerfectCompletenessQPCP.runClassicalCircuit,
          List.foldl, PerfectCompletenessQPCP.runClassicalStep]
        rw [hstb, hy0_idx]
        cases st.idx b <;> rfl
      · simp only [htb, Bool.false_eq_true, ↓reduceIte,
          PerfectCompletenessQPCP.runClassicalCircuit_nil]
        funext z
        by_cases hzb : z = mwIdxWire M q w L r₀ T N_half b
        · subst hzb; simp [PerfectCompletenessQPCP.updateWire, hstb, hy0_idx]
        · simp [PerfectCompletenessQPCP.updateWire, hzb]
    let y₁ := PerfectCompletenessQPCP.runClassicalCircuit flipR y₀
    have hy₁_scr0 : ∀ s : Fin (r₀ + 1), y₁ (scrPrefR0Emb M q w L r₀ T N_half s) = false := by
      intro s
      dsimp [y₁]
      rw [hflip.1 _ (fun b => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials at h0
        change offScrPrefR0 M q w L r₀ T + s.val ≠ offMwIdx M q w L r₀ + b.val
        unfold offScrPrefR0; omega))]
      exact routingState_scrPrefR0 d meas p st u_pf s
    have hpm := PerfectCompletenessQPCP.runClassicalCircuit_prefixMatchCircuit
      (q := q) (L := L) (w := w)
      (mwIdxWire M q w L r₀ T N_half) (fun _ => false) (scrPrefR0Emb M q w L r₀ T N_half) hpm_disj
      y₁ hy₁_scr0
    let y₂ := PerfectCompletenessQPCP.runClassicalCircuit compR y₀
    have hy₂_eq : y₂ = PerfectCompletenessQPCP.runClassicalCircuit pmZero y₁ :=
      PerfectCompletenessQPCP.runClassicalCircuit_append flipR pmZero y₀
    have hy₂_ctrl : y₂ ctrlR = decide (r = r_st) := by
      rw [hy₂_eq]
      have hlast := hpm.2 (Fin.last r₀)
      change PerfectCompletenessQPCP.runClassicalCircuit pmZero y₁ ctrlR = _ at hlast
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
          (PerfectCompletenessQPCP.decodeDummyWires (d r)).1 s bit := by
      intro s bit
      have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
        (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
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
      exact (PerfectCompletenessQPCP.selFinalBits_props 0 rfl hML d hd).1 r _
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
        PerfectCompletenessQPCP.runClassicalCircuit copyR y₂
          (scrCurPathFlatWire M q w L r₀ T N_half k) =
        if r = r_st then xor (curPathBitsOf d r k) (p k) else p k := by
      let rowC (s : Fin q) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        (List.finRange L).map fun bit =>
          .toffoli ctrlR
            (strongVerPathWire M q w L r₀ T N_half r s bit)
            (scrCurPathWire M q w L r₀ T N_half s bit)
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                (strongVerPathWire M q w L r₀ T N_half r s bit).val
              unfold offScrPrefR0 offCleanScr offMwWork; omega))
            (fin_ne_of_val_ne (by
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath; omega))
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              change (strongVerPathWire M q w L r₀ T N_half r s bit).val ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))
      have hinv := PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv rowC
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
          let bitStep (bit : Fin L) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
            [.toffoli ctrlR
              (strongVerPathWire M q w L r₀ T N_half r sm bit)
              (scrCurPathWire M q w L r₀ T N_half sm bit)
              (fin_ne_of_val_ne (by
                have hp : (strongVerPathWire M q w L r₀ T N_half r sm bit).val < baseSelWires M q w L r₀ :=
                  (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r sm bit).isLt
                change offScrPrefR0 M q w L r₀ T + r₀ ≠
                  (strongVerPathWire M q w L r₀ T N_half r sm bit).val
                unfold offScrPrefR0 offCleanScr offMwWork; omega))
              (fin_ne_of_val_ne (by
                change offScrPrefR0 M q w L r₀ T + r₀ ≠
                  offScrCurPath M q w L r₀ T + (sm.val * L + bit.val)
                unfold offScrCurPath; omega))
              (fin_ne_of_val_ne (by
                have hp : (strongVerPathWire M q w L r₀ T N_half r sm bit).val < baseSelWires M q w L r₀ :=
                  (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r sm bit).isLt
                change (strongVerPathWire M q w L r₀ T N_half r sm bit).val ≠
                  offScrCurPath M q w L r₀ T + (sm.val * L + bit.val)
                unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))]
          have hmap_eq : rowC sm = (List.finRange L).flatMap bitStep := by
            dsimp only [rowC, bitStep]
            induction (List.finRange L) with
            | nil => rfl
            | cons a l ih => simp [ih]
          rw [hmap_eq]
          have hrow := PerfectCompletenessQPCP.runClassicalCircuit_finRange_pointwise bitStep
            (scrCurPathWire M q w L r₀ T N_half sm)
            (fun b₁ b₂ h => Fin.ext (by
              have hv := PerfectCompletenessQPCP.mkBlockWire_inj h; dsimp at hv; omega))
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
                    (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r sm bit).isLt
                  change (strongVerPathWire M q w L r₀ T N_half r sm bit).val ≠
                    offScrCurPath M q w L r₀ T + (sm.val * L + b'.val)
                  unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega)
              dsimp [bitStep, PerfectCompletenessQPCP.runClassicalCircuit,
                PerfectCompletenessQPCP.runClassicalStep]
              rw [hother ctrlR hctrl_ne, hother _ hpath_ne, hc_m, hp_m sm bit, hself])
          refine ⟨?_, fun s' b' => ?_, fun s' b' => ?_⟩
          · rw [hrow.1 ctrlR (fun b' => fin_ne_of_val_ne (by
              change offScrPrefR0 M q w L r₀ T + r₀ ≠
                offScrCurPath M q w L r₀ T + (sm.val * L + b'.val)
              unfold offScrCurPath; omega)), hc_m]
          · rw [hrow.1 _ (fun b'' => fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s' b').val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s' b').isLt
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
                fun b'' h => hsm (Fin.ext (PerfectCompletenessQPCP.pairIdx_inj b'.isLt b''.isLt
                  (PerfectCompletenessQPCP.mkBlockWire_inj h)).1)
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
      have hpair_k : (⟨s.val * L + bit.val, PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩ :
          Fin (q * L)) = k := by
        apply Fin.ext; dsimp [s, bit]
        have hdm := Nat.div_add_mod k.val L
        rw [Nat.mul_comm] at hdm; omega
      rw [hk_eq]
      have hres := hinv.2.2 s bit
      change PerfectCompletenessQPCP.runClassicalCircuit copyR y₂
          (scrCurPathWire M q w L r₀ T N_half s bit) = _ at hres
      rw [hres, ite_eq_left_iff.mpr (fun hn => False.elim (hn s.isLt)), hy₂_ctrl, hy₂_path s bit]
      have hcur_eq : y₂ (scrCurPathWire M q w L r₀ T N_half s bit) = p k := by
        unfold scrCurPathWire; rw [hpair_k]; exact hy₂_curP k
      rw [hcur_eq]
      have hbits : (PerfectCompletenessQPCP.decodeDummyWires (d r)).1 s bit = curPathBitsOf d r k := by
        rw [← hpair_k, curPathBitsOf_pair]
      rw [hbits]
      by_cases hrr : r = r_st <;> simp [hrr]
    have hmcu := PerfectCompletenessQPCP.runClassicalCircuit_compute_multiCopy_uncompute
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
      change PerfectCompletenessQPCP.runClassicalCircuit copyR y₂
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
  have hfull := PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv roundFn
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
  change PerfectCompletenessQPCP.runClassicalCircuit
      ((List.finRange (2 ^ r₀)).flatMap roundFn) (routingState d meas curP st u_pf) = _
  rw [hfull, ite_eq_left_iff.mpr (fun hn => False.elim (hn r_st.isLt))]

/-- Step (a) of `mwRoutingFullCircuit`: `mwPathHitCircuit` XORs path-match flags into `st.pathHit`. -/
theorem runClassicalCircuit_mwPathHitCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let r : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
    let S_r := PerfectCompletenessQPCP.pathOfValidDummy (d r) (hd r)
    let curP₀ := curPathBitsOf d r
    let ph : Fin T → Bool := fun t =>
      xor (decide ((PerfectCompletenessQPCP.decodeDummyWires (st.trials t)).1 =
            PerfectCompletenessQPCP.encodePathBits L S_r))
        (st.pathHit t)
    PerfectCompletenessQPCP.runClassicalCircuit
        (mwPathHitCircuit M q w L r₀ T N_half)
        (routingState d meas curP₀ st u_pf) =
      routingState d meas curP₀ { st with pathHit := ph } u_pf := by
  intro r S_r curP₀ ph
  let _ := hML
  let N := strongVerTotalWires M q w L r₀ T N_half
  let stepFn (t : Fin T) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    PerfectCompletenessQPCP.eqBitBlockCircuit
      (mwTrialPathFlatWire M q w L r₀ T N_half t)
      (scrCurPathFlatWire M q w L r₀ T N_half)
      (scrEqQLEmb M q w L r₀ T N_half)
      (mwPathHitWire M q w L r₀ T N_half t)
      (fun k s => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
          (show k.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
            unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
        unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit at h0
        change offMwTrials M q w L r₀ +
          (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + k.val) ≠
          offScrEqQL M q w L r₀ T + s.val
        unfold offScrEqQL offScrCurPath offScrPrefR0; omega))
      (fun k s => fin_ne_of_val_ne (by
        change offScrCurPath M q w L r₀ T + k.val ≠ offScrEqQL M q w L r₀ T + s.val
        unfold offScrEqQL; omega))
      (fun k => fin_ne_of_val_ne (by
        have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
          (show k.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
            unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
        change offMwTrials M q w L r₀ +
          (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + k.val) ≠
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
  have hfull := PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv stepFn
    (fun m y_m =>
      y_m = routingState d meas curP₀
        { st with pathHit := fun t => if t.val < m then ph t else st.pathHit t } u_pf)
    (routingState d meas curP₀ st u_pf) (by simp)
    (fun m hm y_m hy_m => by
      let tm : Fin T := ⟨m, hm⟩
      let curSt : MWWorkStruct q w L r₀ T :=
        { st with pathHit := fun t => if t.val < m then ph t else st.pathHit t }
      rw [hy_m]
      change PerfectCompletenessQPCP.runClassicalCircuit (stepFn tm)
          (routingState d meas curP₀ curSt u_pf) = _
      dsimp only [stepFn]
      rw [PerfectCompletenessQPCP.runClassicalCircuit_eqBitBlockCircuit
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
        rw [PerfectCompletenessQPCP.encodePathBits_pathOfValidDummy (d r) (hd r)]
        constructor
        · intro hall
          funext s bit
          let k : Fin (q * L) := ⟨s.val * L + bit.val, PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩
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
          change st.trials tm ⟨k.val, _⟩ = (PerfectCompletenessQPCP.decodeDummyWires (d r)).1 s bit
          rw [← h1]
          dsimp [PerfectCompletenessQPCP.decodeDummyWires]
          congr 1; exact Fin.ext hk_val.symm
      · have hne_val : t'.val ≠ m := fun hv => htt (Fin.ext hv)
        have hiff : t'.val < m ↔ t'.val < m + 1 := by omega
        simp only [updateWire, htt, ↓reduceIte]
        dsimp [curSt]
        by_cases hlt : t'.val < m
        · simp [hlt, hiff.mp hlt]
        · have hn1 : ¬ (t'.val < m + 1) := fun h1 => hlt (hiff.mpr h1)
          simp [hlt, hn1])
  change PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange T).flatMap stepFn) _ = _
  rw [hfull]
  congr 1; congr 1; funext t
  exact ite_eq_left_iff.mpr (fun hn => False.elim (hn t.isLt))

/-- Step (b) of `mwRoutingFullCircuit`: `mwFirstHitCircuit` XORs first-hit flags into `st.firstHit`. -/
theorem runClassicalCircuit_mwFirstHitCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (curP : QubitBasis (q * L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let fh : Fin T → Bool := fun t =>
      xor (decide (st.pathHit t = true ∧ ∀ i : Fin T, i.val < t.val → st.pathHit i = false))
        (st.firstHit t)
    PerfectCompletenessQPCP.runClassicalCircuit
        (mwFirstHitCircuit M q w L r₀ T N_half)
        (routingState d meas curP st u_pf) =
      routingState d meas curP { st with firstHit := fh } u_pf := by
  intro fh
  let N := strongVerTotalWires M q w L r₀ T N_half
  let stepFn (t : Fin T) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    let subAcc : Fin (t.val + 1) ↪ Fin N :=
      ⟨fun s => scrPrefTWire M q w L r₀ T N_half ⟨s.val, by omega⟩,
       fun s₁ s₂ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)⟩
    let pmPrev : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      PerfectCompletenessQPCP.prefixMatchCircuit
        (fun i : Fin t.val => mwPathHitWire M q w L r₀ T N_half ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
        (fun _ => false) subAcc
        (fun i s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
          change offMwPathHit M q w L r₀ T + i.val ≠ offScrPrefT M q w L r₀ T + s.val
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
    let writeFirst : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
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
  have hfull := PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv stepFn
    (fun m y_m =>
      y_m = routingState d meas curP
        { st with firstHit := fun t => if t.val < m then fh t else st.firstHit t } u_pf)
    (routingState d meas curP st u_pf) (by simp)
    (fun m hm y_m hy_m => by
      let tm : Fin T := ⟨m, hm⟩
      let curSt : MWWorkStruct q w L r₀ T :=
        { st with firstHit := fun t => if t.val < m then fh t else st.firstHit t }
      rw [hy_m]
      change PerfectCompletenessQPCP.runClassicalCircuit (stepFn tm)
          (routingState d meas curP curSt u_pf) = _
      let subAcc : Fin (tm.val + 1) ↪ Fin N :=
        ⟨fun s => scrPrefTWire M q w L r₀ T N_half ⟨s.val, by omega⟩,
         fun s₁ s₂ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)⟩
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
      set pmPrev : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        PerfectCompletenessQPCP.prefixMatchCircuit _ _ subAcc hsub_disj
      set writeFirst : PerfectCompletenessQPCP.TemplateCircuit q L w N := [.toffoli _ _ _ _ _ _]
      have hdisj_pm : ∀ z : Fin N, isTarg z → ∀ g ∈ pmPrev,
          PerfectCompletenessQPCP.stepDisjointWire g z := by
        intro z hz
        rw [hz]
        exact PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ _
          (fun i => fin_ne_of_val_ne (by
            change offMwFirstHit M q w L r₀ T + m ≠ offMwPathHit M q w L r₀ T + i.val
            unfold offMwFirstHit; omega))
          (fun s => fin_ne_of_val_ne (by
            have h0 := offMwActBell_end M q w L r₀ T
            unfold offMwActBell offMwGoodAcc at h0
            change offMwFirstHit M q w L r₀ T + m ≠ offScrPrefT M q w L r₀ T + s.val
            unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
      have hcopy_untouched : ∀ (u : QubitBasis N) (z : Fin N), ¬ isTarg z →
          PerfectCompletenessQPCP.runClassicalCircuit writeFirst u z = u z := by
        intro u z hnz
        dsimp [writeFirst, PerfectCompletenessQPCP.runClassicalCircuit,
          PerfectCompletenessQPCP.runClassicalStep, PerfectCompletenessQPCP.updateWire]
        exact ite_eq_right_iff.mpr fun h => False.elim (hnz h)
      have hmcu := PerfectCompletenessQPCP.runClassicalCircuit_compute_multiCopy_uncompute
        pmPrev writeFirst isTarg hdisj_pm hcopy_untouched y₀
      have hpm := PerfectCompletenessQPCP.runClassicalCircuit_prefixMatchCircuit
        (q := q) (L := L) (w := w)
        (fun i : Fin tm.val => mwPathHitWire M q w L r₀ T N_half ⟨i.val, Nat.lt_trans i.isLt tm.isLt⟩)
        (fun _ => false) subAcc hsub_disj y₀
        (fun s => routingState_scrPrefT d meas curP curSt u_pf ⟨s.val, by omega⟩)
      have hpm_last := hpm.2 (Fin.last tm.val)
      have hpm_ph : PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀
          (mwPathHitWire M q w L r₀ T N_half tm) = st.pathHit tm := by
        rw [hpm.1 _ (fun s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
          change offScrPrefT M q w L r₀ T + s.val ≠ offMwPathHit M q w L r₀ T + m
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))]
        exact routingState_mwPathHit d meas curP curSt u_pf tm
      have hpm_fh : PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀
          (mwFirstHitWire M q w L r₀ T N_half tm) = curSt.firstHit tm := by
        rw [hpm.1 _ (fun s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc at h0
          change offScrPrefT M q w L r₀ T + s.val ≠ offMwFirstHit M q w L r₀ T + m
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))]
        exact routingState_mwFirstHit d meas curP curSt u_pf tm
      have hval_tm : PerfectCompletenessQPCP.runClassicalCircuit writeFirst
          (PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀)
          (mwFirstHitWire M q w L r₀ T N_half tm) = fh tm := by
        let y₁ := PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀
        change PerfectCompletenessQPCP.runClassicalCircuit writeFirst y₁
            (mwFirstHitWire M q w L r₀ T N_half tm) = fh tm
        dsimp only [writeFirst]
        have htof : ∀ (c₁ c₂ tg : Fin N) h1 h2 h3 (u : QubitBasis N),
            PerfectCompletenessQPCP.runClassicalStep
              (.toffoli c₁ c₂ tg h1 h2 h3 : PerfectCompletenessQPCP.TemplateStep q L w N) u tg =
              (u c₁ && u c₂ ^^ u tg) :=
          fun _ _ _ _ _ _ _ => by simp [PerfectCompletenessQPCP.runClassicalStep, PerfectCompletenessQPCP.updateWire]
        rw [PerfectCompletenessQPCP.runClassicalCircuit_cons,
          PerfectCompletenessQPCP.runClassicalCircuit_nil, htof]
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
        by_cases hp1 : st.pathHit tm = true
        · by_cases hp2 : ∀ i : Fin T, i.val < tm.val → st.pathHit i = false <;> simp [hp1, hp2]
        · simp [hp1]
      have heq_upd :
          (fun z : Fin N =>
            if isTarg z then
              PerfectCompletenessQPCP.runClassicalCircuit writeFirst
                (PerfectCompletenessQPCP.runClassicalCircuit pmPrev y₀) z
            else y₀ z) =
          PerfectCompletenessQPCP.updateWire y₀ (mwFirstHitWire M q w L r₀ T N_half tm) (fh tm) := by
        funext z
        by_cases hz : z = mwFirstHitWire M q w L r₀ T N_half tm
        · subst hz
          have ht : isTarg (mwFirstHitWire M q w L r₀ T N_half tm) := rfl
          simp [ht, hval_tm, PerfectCompletenessQPCP.updateWire]
        · have hnt : ¬ isTarg z := hz
          simp [hnt, hz, PerfectCompletenessQPCP.updateWire]
      change PerfectCompletenessQPCP.runClassicalCircuit (pmPrev ++ writeFirst ++ pmPrev.reverse) y₀ = _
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
  change PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange T).flatMap stepFn) _ = _
  rw [hfull]
  congr 1; congr 1; funext t
  exact ite_eq_left_iff.mpr (fun hn => False.elim (hn t.isLt))

/-- Step (c) of `mwRoutingFullCircuit`: `mwSelectTrialRefCircuit` implements `runSelectTrialRefPure`. -/
theorem runClassicalCircuit_mwSelectTrialRefCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (curP : QubitBasis (q * L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let res := runSelectTrialRefPure st.firstHit (st.goodAcc, st.trials, st.actRef)
    PerfectCompletenessQPCP.runClassicalCircuit
        (mwSelectTrialRefCircuit M q w L r₀ T N_half)
        (routingState d meas curP st u_pf) =
      routingState d meas curP
        { st with goodAcc := res.1, trials := res.2.1, actRef := res.2.2 } u_pf := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let fh := st.firstHit
  let stepC (t : Fin T) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    let copyAcc : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      [.toffoli (mwFirstHitWire M q w L r₀ T N_half t)
        (mwTrialAccWire M q w L r₀ T N_half t)
        (mwGoodAccWire M q w L r₀ T N_half)
        (fin_ne_of_val_ne (by
          have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
            (show q * L + L < PerfectCompletenessQPCP.dummyTrialWidth q w L by
              unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
          change offMwFirstHit M q w L r₀ T + t.val ≠
            offMwTrials M q w L r₀ +
              (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + (q * L + L))
          unfold offMwFirstHit offMwPathHit; omega))
        (fin_ne_of_val_ne (by
          change offMwFirstHit M q w L r₀ T + t.val ≠ offMwGoodAcc M q w L r₀ T + 0
          unfold offMwGoodAcc; omega))
        (fin_ne_of_val_ne (by
          have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
            (show q * L + L < PerfectCompletenessQPCP.dummyTrialWidth q w L by
              unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
          change offMwTrials M q w L r₀ +
              (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + (q * L + L)) ≠
            offMwGoodAcc M q w L r₀ T + 0
          unfold offMwGoodAcc offMwFirstHit offMwPathHit; omega))]
    let swapEnv : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      (List.finRange q).flatMap fun s =>
        PerfectCompletenessQPCP.cswapCircuit
          (mwFirstHitWire M q w L r₀ T N_half t)
          (mwTrialEnvWire M q w L r₀ T N_half t s)
          (mwActRefWire M q w L r₀ T N_half s)
          (fin_ne_of_val_ne (by
            have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
            change offMwFirstHit M q w L r₀ T + t.val ≠
              offMwTrials M q w L r₀ +
                (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L +
                  (q * L + (L + 1 + w) + q + s.val))
            unfold offMwFirstHit offMwPathHit; omega))
          (fin_ne_of_val_ne (by
            change offMwFirstHit M q w L r₀ T + t.val ≠ offMwActBell M q w L r₀ T + s.val
            unfold offMwActBell offMwGoodAcc; omega))
          (fin_ne_of_val_ne (by
            have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
            change offMwTrials M q w L r₀ +
                (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L +
                  (q * L + (L + 1 + w) + q + s.val)) ≠
              offMwActBell M q w L r₀ T + s.val
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit; omega))
    copyAcc ++ swapEnv
  let embB (b : Bool × (Fin T → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q) :
      QubitBasis N :=
    routingState d meas curP { st with goodAcc := b.1, trials := b.2.1, actRef := b.2.2 } u_pf
  let stepP
      (b : Bool × (Fin T → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q)
      (t : Fin T) :
      Bool × (Fin T → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) × QubitBasis q :=
    if fh t then
      let dec := PerfectCompletenessQPCP.decodeDummyWires (b.2.1 t)
      (xor dec.2.1.2.1 b.1,
       fun t' => if t' = t then setEnvDummy (b.2.1 t) b.2.2 else b.2.1 t',
       dec.2.2.2)
    else b
  have hfold := runClassicalCircuit_flatMap_eq_foldl (List.finRange T) stepC embB stepP
    (st.goodAcc, st.trials, st.actRef)
    (fun ⟨ga, tr, ar⟩ t _ => by
      dsimp only [stepC, embB, stepP]
      set copyAcc : PerfectCompletenessQPCP.TemplateCircuit q L w N := [.toffoli _ _ _ _ _ _]
      set swapEnv : PerfectCompletenessQPCP.TemplateCircuit q L w N := (List.finRange q).flatMap _
      rw [PerfectCompletenessQPCP.runClassicalCircuit_append]
      let st₀ : MWWorkStruct q w L r₀ T := { st with goodAcc := ga, trials := tr, actRef := ar }
      have hfh_val : st₀.firstHit = fh := rfl
      let ga₁ : Bool :=
        if fh t then xor (PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.1.2.1 ga else ga
      have hcopyAcc :
          PerfectCompletenessQPCP.runClassicalCircuit copyAcc
            (routingState d meas curP st₀ u_pf) =
          routingState d meas curP { st₀ with goodAcc := ga₁ } u_pf := by
        dsimp [copyAcc, PerfectCompletenessQPCP.runClassicalCircuit,
          PerfectCompletenessQPCP.runClassicalStep]
        rw [routingState_mwFirstHit, routingState_mwTrial, routingState_mwGoodAcc,
          updateWire_routingState_goodAcc]
        dsimp [st₀, ga₁]
        rw [hfh_val]
        have hacc_bit : tr t ⟨q * L + L, by unfold PerfectCompletenessQPCP.dummyTrialWidth; omega⟩ =
            (PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.1.2.1 := rfl
        rw [hacc_bit]
        cases fh t <;> simp
      rw [hcopyAcc]
      let st₁ : MWWorkStruct q w L r₀ T := { st₀ with goodAcc := ga₁ }
      let swapStep (s : Fin q) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        PerfectCompletenessQPCP.cswapCircuit
          (mwFirstHitWire M q w L r₀ T N_half t)
          (mwTrialEnvWire M q w L r₀ T N_half t s)
          (mwActRefWire M q w L r₀ T N_half s)
          (fin_ne_of_val_ne (by
            have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
            change offMwFirstHit M q w L r₀ T + t.val ≠
              offMwTrials M q w L r₀ +
                (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L +
                  (q * L + (L + 1 + w) + q + s.val))
            unfold offMwFirstHit offMwPathHit; omega))
          (fin_ne_of_val_ne (by
            change offMwFirstHit M q w L r₀ T + t.val ≠ offMwActBell M q w L r₀ T + s.val
            unfold offMwActBell offMwGoodAcc; omega))
          (fin_ne_of_val_ne (by
            have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
            change offMwTrials M q w L r₀ +
                (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L +
                  (q * L + (L + 1 + w) + q + s.val)) ≠
              offMwActBell M q w L r₀ T + s.val
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit; omega))
      by_cases hft : fh t
      · simp only [hft, ↓reduceIte]
        let u_env (s : Fin q) : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
          ⟨q * L + (L + 1 + w) + q + s.val, by unfold PerfectCompletenessQPCP.dummyTrialWidth; omega⟩
        let partialTr (m : ℕ) (hm : m ≤ q) :
            QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
          fun u =>
            if h : q * L + (L + 1 + w) + q ≤ u.val ∧ u.val < q * L + (L + 1 + w) + q + m then
              ar ⟨u.val - (q * L + (L + 1 + w) + q), by omega⟩
            else tr t u
        have hswap := PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv swapStep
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
            change PerfectCompletenessQPCP.runClassicalCircuit (swapStep sm)
                (routingState d meas curP curS u_pf) = _
            dsimp [swapStep]
            rw [PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit]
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
            change PerfectCompletenessQPCP.updateWire
                (PerfectCompletenessQPCP.updateWire (routingState d meas curP curS u_pf)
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
        change PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange q).flatMap swapStep) _ = _
        rw [hswap (le_refl q)]
        have htr_end : partialTr q (le_refl q) = setEnvDummy (tr t) ar := by
          apply (PerfectCompletenessQPCP.dummyWiresEquiv q w L).symm.injective
          change PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q)) =
            PerfectCompletenessQPCP.decodeDummyWires (setEnvDummy (tr t) ar)
          rw [decodeDummyWires_setEnvDummy]
          have hd1 : (PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q))).1 =
              (PerfectCompletenessQPCP.decodeDummyWires (tr t)).1 := by
            funext s bit
            have hsb := PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
            dsimp [PerfectCompletenessQPCP.decodeDummyWires, partialTr]
            exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
          have hd2 : (PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q))).2.1 =
              (PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.1 := by
            refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun j => ?_))
            · dsimp [PerfectCompletenessQPCP.decodeDummyWires, partialTr]
              exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
            · dsimp [PerfectCompletenessQPCP.decodeDummyWires, partialTr]
              exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
            · dsimp [PerfectCompletenessQPCP.decodeDummyWires, partialTr]
              exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
          have hd3 : (PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q))).2.2.1 =
              (PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.2.1 := by
            funext s
            dsimp [PerfectCompletenessQPCP.decodeDummyWires, partialTr]
            exact dite_eq_right_iff.mpr fun h => False.elim (by omega)
          have hd4 : (PerfectCompletenessQPCP.decodeDummyWires (partialTr q (le_refl q))).2.2.2 = ar := by
            funext s
            dsimp [PerfectCompletenessQPCP.decodeDummyWires, partialTr]
            have hh : q * L + (L + 1 + w) + q ≤ q * L + (L + 1 + w) + q + s.val ∧
                q * L + (L + 1 + w) + q + s.val < q * L + (L + 1 + w) + q + q := by omega
            split_ifs
            congr 1; apply Fin.ext; dsimp; omega
          exact Prod.ext hd1 (Prod.ext hd2 (Prod.ext hd3 hd4))
        have har_end : (fun s : Fin q => if s.val < q then tr t (u_env s) else ar s) =
            (PerfectCompletenessQPCP.decodeDummyWires (tr t)).2.2.2 := by
          funext s; exact ite_eq_left_iff.mpr (fun hn => False.elim (hn s.isLt))
        dsimp [st₁, st₀, ga₁]
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hft)), htr_end, har_end]
      · simp only [hft, Bool.false_eq_true, ↓reduceIte]
        have hswap_id := PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv swapStep
          (fun _ y_m => y_m = routingState d meas curP st₁ u_pf)
          (routingState d meas curP st₁ u_pf) rfl
          (fun m hm y_m hy_m => by
            rw [hy_m]
            dsimp [swapStep]
            rw [PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit,
              routingState_mwFirstHit]
            have hctrl_f : st₁.firstHit t = false := Bool.eq_false_iff.mpr hft
            rw [hctrl_f]; rfl)
        change PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange q).flatMap swapStep) _ = _
        rw [hswap_id]
        dsimp [st₁, st₀, ga₁]
        simp [hft])
  have hfold_eq : List.foldl stepP (st.goodAcc, st.trials, st.actRef) (List.finRange T) =
      runSelectTrialRefPure st.firstHit (st.goodAcc, st.trials, st.actRef) := rfl
  change PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange T).flatMap stepC)
      (embB (st.goodAcc, st.trials, st.actRef)) = _
  rw [hfold, hfold_eq]

/-- Step (d) of `mwRoutingFullCircuit`: `mwRouteProofCircuit` implements `runRouteProofPure`. -/
theorem runClassicalCircuit_mwRouteProofCircuit_routingState {M q w L r₀ T N_half : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    let r : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
    let curP₀ := curPathBitsOf d r
    let slot_r := PerfectCompletenessQPCP.selRoundSlotOf 0 hML d hd r
    let res := runRouteProofPure slot_r (st.actPf, u_pf)
    PerfectCompletenessQPCP.runClassicalCircuit
        (mwRouteProofCircuit M q w L r₀ T N_half)
        (routingState d meas curP₀ st u_pf) =
      routingState d meas curP₀ { st with actPf := res.1 } res.2 := by
  intro r curP₀ slot_r res
  let N := strongVerTotalWires M q w L r₀ T N_half
  let q' := PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
  let innerSA (s : Fin q) (a : Fin q') : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    let eqSA : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      PerfectCompletenessQPCP.eqBitBlockCircuit
        (scrCurPathWire M q w L r₀ T N_half s)
        (strongVerNAQueryWire M q w L r₀ T N_half a)
        (scrEqLEmb M q w L r₀ T N_half)
        (scrRouteMatchWire M q w L r₀ T N_half)
        (fun bit u => fin_ne_of_val_ne (by
          have hsb := PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
          change offScrCurPath M q w L r₀ T + (s.val * L + bit.val) ≠
            offScrEqL M q w L r₀ T + u.val
          unfold offScrEqL offScrPrefT offScrEqQL; omega))
        (fun bit u => fin_ne_of_val_ne (by
          have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
            (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
          change (strongVerNAQueryWire M q w L r₀ T N_half a bit).val ≠
            offScrEqL M q w L r₀ T + u.val
          unfold offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0 offCleanScr
            offMwWork; omega))
        (fun bit => fin_ne_of_val_ne (by
          have hsb := PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
          change offScrCurPath M q w L r₀ T + (s.val * L + bit.val) ≠
            offScrRouteMatch M q w L r₀ T + 0
          unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL; omega))
        (fun bit => fin_ne_of_val_ne (by
          have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
            (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
          change (strongVerNAQueryWire M q w L r₀ T N_half a bit).val ≠
            offScrRouteMatch M q w L r₀ T + 0
          unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0
            offCleanScr offMwWork; omega))
        (fun u => fin_ne_of_val_ne (by
          change offScrEqL M q w L r₀ T + u.val ≠ offScrRouteMatch M q w L r₀ T + 0
          unfold offScrRouteMatch; omega))
    let swapSA : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
      PerfectCompletenessQPCP.cswapCircuit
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
  let rowS (s : Fin q) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    (List.finRange q').flatMap (innerSA s)
  have hrowS : ∀ (s : Fin q) (ap : QubitBasis q) (up : QubitBasis q'),
      PerfectCompletenessQPCP.runClassicalCircuit (rowS s)
        (routingState d meas curP₀ { st with actPf := ap } up) =
      routingState d meas curP₀
        { st with actPf := updateWire ap s (up (slot_r s)) }
        (updateWire up (slot_r s) (ap s)) := by
    intro s ap up
    have hsingleSA : ∀ (a : Fin q') (ap' : QubitBasis q) (up' : QubitBasis q'),
        PerfectCompletenessQPCP.runClassicalCircuit (innerSA s a)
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
      set eqSA : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        PerfectCompletenessQPCP.eqBitBlockCircuit _ _ _ _ _ _ _ _ _
      set swapSA : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
        PerfectCompletenessQPCP.cswapCircuit _ _ _ _ _ _
      have hdisj_eq : ∀ z : Fin N, isTarg z → ∀ g ∈ eqSA,
          PerfectCompletenessQPCP.stepDisjointWire g z := by
        intro z hz
        have h1 := offScrZero_end M q w L r₀ T
        have h2 := offMwDP_end M q w L r₀ T N_half
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwDP offMwStay offMwMeas at h2
        rcases hz with rfl | rfl
        · exact PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
            (fun bit => fin_ne_of_val_ne (by
              have hsb := PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
              unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL at h1
              change strongSelTotalWires M q w L r₀ T N_half + a.val ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              omega))
            (fun bit => fin_ne_of_val_ne (by
              have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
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
        · exact PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
            (fun bit => fin_ne_of_val_ne (by
              change offMwActBell M q w L r₀ T + (q + s.val) ≠
                offScrCurPath M q w L r₀ T + (s.val * L + bit.val)
              unfold offScrCurPath offScrPrefR0; omega))
            (fun bit => fin_ne_of_val_ne (by
              have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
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
          PerfectCompletenessQPCP.runClassicalCircuit swapSA u z = u z := by
        intro u z hnz
        dsimp [swapSA]
        rw [PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit]
        split_ifs
        · have hne1 : z ≠ strongVerProofWire M q w L r₀ T N_half a := fun h => hnz (Or.inl h)
          have hne2 : z ≠ mwActPfWire M q w L r₀ T N_half s := fun h => hnz (Or.inr h)
          simp [PerfectCompletenessQPCP.updateWire, hne1, hne2]
        · rfl
      have hmcu := PerfectCompletenessQPCP.runClassicalCircuit_compute_multiCopy_uncompute
        eqSA swapSA isTarg hdisj_eq hswap_untouched y₀
      have heqB :
          PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀ =
            PerfectCompletenessQPCP.updateWire y₀ (scrRouteMatchWire M q w L r₀ T N_half)
              (xor (decide (∀ bit : Fin L,
                    y₀ (scrCurPathWire M q w L r₀ T N_half s bit) =
                      y₀ (strongVerNAQueryWire M q w L r₀ T N_half a bit)))
                (y₀ (scrRouteMatchWire M q w L r₀ T N_half))) :=
        PerfectCompletenessQPCP.runClassicalCircuit_eqBitBlockCircuit
          (scrCurPathWire M q w L r₀ T N_half s)
          (strongVerNAQueryWire M q w L r₀ T N_half a)
          (scrEqLEmb M q w L r₀ T N_half)
          (scrRouteMatchWire M q w L r₀ T N_half) _ _ _ _ _ y₀
          (fun u => routingState_scrEqL d meas curP₀ stA up' u)
      have hmatch_val :
          (PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀)
            (scrRouteMatchWire M q w L r₀ T N_half) = decide (a = slot_r s) := by
        dsimp [eqSA]
        rw [heqB]
        dsimp only [y₀]
        simp only [PerfectCompletenessQPCP.updateWire, ↓reduceIte, routingState_scrRouteMatch,
          Bool.xor_false]
        apply Bool.decide_congr
        have hiff := PerfectCompletenessQPCP.selRoundSlotOf_match_iff 0 hML d hd r s a
        rw [← hiff]
        refine forall_congr' fun bit => ?_
        dsimp [y₀, curP₀]
        rw [routingState_scrCurPath, curPathBitsOf_pair, routingState_naQuery,
          (PerfectCompletenessQPCP.selFinalBits_props 0 rfl hML d hd).1 r _]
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
      have hy1_pf : PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀
          (strongVerProofWire M q w L r₀ T N_half a) = up' a := by
        dsimp [eqSA]; rw [heqB]
        simp [PerfectCompletenessQPCP.updateWire, hrm_ne_pf, y₀]
      have hy1_ap : PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀
          (mwActPfWire M q w L r₀ T N_half s) = ap' s := by
        dsimp [eqSA]; rw [heqB]
        simp [PerfectCompletenessQPCP.updateWire, hrm_ne_ap, y₀, stA]
      change PerfectCompletenessQPCP.runClassicalCircuit (eqSA ++ swapSA ++ eqSA.reverse) y₀ = _
      rw [hmcu]
      by_cases has : a = slot_r s
      · subst has
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn rfl))]
        have hrew :
            (fun z : Fin N =>
              if isTarg z then
                PerfectCompletenessQPCP.runClassicalCircuit swapSA
                  (PerfectCompletenessQPCP.runClassicalCircuit eqSA y₀) z
              else y₀ z) =
            PerfectCompletenessQPCP.updateWire
              (PerfectCompletenessQPCP.updateWire y₀
                (strongVerProofWire M q w L r₀ T N_half (slot_r s)) (ap' s))
              (mwActPfWire M q w L r₀ T N_half s) (up' (slot_r s)) := by
          funext z
          dsimp [swapSA]
          rw [PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit, hmatch_val]
          simp only [decide_true, ↓reduceIte, hy1_pf, hy1_ap]
          by_cases hz1 : z = strongVerProofWire M q w L r₀ T N_half (slot_r s)
          · subst hz1
            have ht : isTarg (strongVerProofWire M q w L r₀ T N_half (slot_r s)) := Or.inl rfl
            simp [ht, PerfectCompletenessQPCP.updateWire, hpf_ne_ap]
          · by_cases hz2 : z = mwActPfWire M q w L r₀ T N_half s
            · subst hz2
              have ht : isTarg (mwActPfWire M q w L r₀ T N_half s) := Or.inr rfl
              simp [ht, PerfectCompletenessQPCP.updateWire]
            · have hnt : ¬ isTarg z := fun h => h.elim hz1 hz2
              simp only [hnt, ↓reduceIte, PerfectCompletenessQPCP.updateWire, hz1, hz2]
        rw [hrew]
        dsimp only [y₀, stA]
        rw [updateWire_routingState_proof, updateWire_routingState_actPf]
      · rw [ite_eq_right_iff.mpr (fun hn => False.elim (has hn))]
        funext z
        by_cases hz : isTarg z
        · simp only [hz, ↓reduceIte]
          dsimp [swapSA]
          rw [PerfectCompletenessQPCP.runClassicalCircuit_cswapCircuit, hmatch_val]
          simp only [has, decide_false, Bool.false_eq_true, ↓reduceIte]
          rcases hz with rfl | rfl
          · rw [hy1_pf]; exact (routingState_proof d meas curP₀ stA up' a).symm
          · rw [hy1_ap]; exact (routingState_mwActPf d meas curP₀ stA up' s).symm
        · simp only [hz, ↓reduceIte]; rfl
    have hinv := PerfectCompletenessQPCP.runClassicalCircuit_finRange_flatMap_inv (innerSA s)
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
    change PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange q').flatMap (innerSA s)) _ = _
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
  change PerfectCompletenessQPCP.runClassicalCircuit ((List.finRange q).flatMap rowS)
      (embP (st.actPf, u_pf)) = _
  rw [hfold, hfold_eq]

/-- **Complete Classical Evaluation of `mwRoutingFullCircuit` on `embStep`**:
for any valid selection outcome `d` and active-subspace basis state `(st, u_pf)`,
`mwRoutingFullCircuit` preserves `Set.range (embStep d meas)`, cleans all scratch wires back to
`false`, and implements `routedStatePure hML d hd st u_pf`. -/
theorem runClassicalCircuit_mwRoutingFullCircuit_embStep {M q w L r₀ T N_half : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (st : MWWorkStruct q w L r₀ T)
    (u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    PerfectCompletenessQPCP.runClassicalCircuit
        (mwRoutingFullCircuit M q w L r₀ T N_half)
        (embStep d meas (encodeMwWork st, u_pf)) =
      let res := routedStatePure hML d hd st u_pf
      embStep d meas (encodeMwWork res.1, res.2) := by
  unfold mwRoutingFullCircuit
  rw [PerfectCompletenessQPCP.runClassicalCircuit_append,
    PerfectCompletenessQPCP.runClassicalCircuit_append,
    PerfectCompletenessQPCP.runClassicalCircuit_append,
    PerfectCompletenessQPCP.runClassicalCircuit_append,
    PerfectCompletenessQPCP.runClassicalCircuit_append]
  let r : Fin (2 ^ r₀) := bitVecEquivFin r₀ st.idx
  let curP₀ := curPathBitsOf d r
  have h0 : PerfectCompletenessQPCP.runClassicalCircuit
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
    let S_r := PerfectCompletenessQPCP.pathOfValidDummy (d r) (hd r)
    let ph : Fin T → Bool := fun t =>
      xor (decide ((PerfectCompletenessQPCP.decodeDummyWires (st.trials t)).1 =
            PerfectCompletenessQPCP.encodePathBits L S_r))
        (st.pathHit t)
    let fh : Fin T → Bool := fun t =>
      xor (decide (ph t = true ∧ ∀ i : Fin T, i.val < t.val → ph i = false))
        (st.firstHit t)
    let resSel := runSelectTrialRefPure fh (st.goodAcc, st.trials, st.actRef)
    { st with trials := resSel.2.1, pathHit := ph, firstHit := fh,
              goodAcc := resSel.1, actRef := resSel.2.2 }
  change PerfectCompletenessQPCP.runClassicalCircuit
      (compCurPathCircuit M q w L r₀ T N_half).reverse
      (PerfectCompletenessQPCP.runClassicalCircuit
        (mwRouteProofCircuit M q w L r₀ T N_half)
        (routingState d meas (curPathBitsOf d (bitVecEquivFin r₀ st_c.idx)) st_c u_pf)) = _
  rw [runClassicalCircuit_mwRouteProofCircuit_routingState hML d hd meas st_c u_pf]
  let res := routedStatePure hML d hd st u_pf
  have hres_idx : res.1.idx = st.idx := rfl
  have hfwd_out :
      PerfectCompletenessQPCP.runClassicalCircuit
        (compCurPathCircuit M q w L r₀ T N_half)
        (embStep d meas (encodeMwWork res.1, res.2)) =
      routingState d meas (curPathBitsOf d (bitVecEquivFin r₀ st_c.idx)) res.1 res.2 := by
    rw [← routingState_zero d meas res.1 res.2,
      runClassicalCircuit_compCurPathCircuit_routingState hML d hd meas (zeroQubits (q * L)) res.1 res.2]
    congr 1; funext k
    rw [hres_idx]; change xor (curP₀ k) false = curP₀ k; simp
  change PerfectCompletenessQPCP.runClassicalCircuit
      (compCurPathCircuit M q w L r₀ T N_half).reverse
      (routingState d meas (curPathBitsOf d (bitVecEquivFin r₀ st_c.idx)) res.1 res.2) =
    embStep d meas (encodeMwWork res.1, res.2)
  rw [← hfwd_out, PerfectCompletenessQPCP.runClassicalCircuit_reverse]

end RoutingAndSubspace

/-! ## 4. Single-Step First-Hit Postselected Bell Teleportation (`V₀ᴴ P₁ V₀ = empHam`) -/

section SingleStepTeleport

/-- Embedding of the `2 * N_half` deferred Marriott–Watrous measurement wires into `strongVerTotalWires`. -/
def embMeas (M q w L r₀ T N_half : ℕ) :
    Fin (2 * N_half) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) where
  toFun := mwMeasWire M q w L r₀ T N_half
  inj' _ _ h := Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)

lemma stepDisjointWire_mwStepTemplate_mwMeas (M q w L r₀ T N_half : ℕ)
    (step : Fin (2 * N_half)) :
    ∀ g ∈ mwStepTemplate M q w L r₀ T N_half,
      PerfectCompletenessQPCP.stepDisjointWire g (mwMeasWire M q w L r₀ T N_half step) := by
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
    Nat.lt_trans (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt hbase_lt
  have hnaq_lt : ∀ a bit, (strongVerNAQueryWire M q w L r₀ T N_half a bit).val <
      offMwDeferred M q w L r₀ T :=
    fun a bit => Nat.lt_trans (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt hbase_lt
  have hpath_lt : ∀ r s bit, (strongVerPathWire M q w L r₀ T N_half r s bit).val <
      offMwDeferred M q w L r₀ T :=
    fun r s bit => Nat.lt_trans (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt hbase_lt
  have hidx_lt : ∀ b, (mwIdxWire M q w L r₀ T N_half b).val < offMwDeferred M q w L r₀ T :=
    fun b => Nat.lt_trans (by
      change offMwIdx M q w L r₀ + b.val < offCleanScr M q w L r₀ T
      unfold offCleanScr offMwIdx offMwWork mwWorkWidth; omega) hwk_lt
  have htr_lt : ∀ t u, (mwTrialWire M q w L r₀ T N_half t u).val < offMwDeferred M q w L r₀ T :=
    fun t u => Nat.lt_trans (by
      have := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
      change offMwTrials M q w L r₀ + (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) <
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
      PerfectCompletenessQPCP.stepDisjointWire g ms := by
    unfold compCurPathCircuit
    refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun r _ => ?_
    dsimp only
    refine PerfectCompletenessQPCP.stepDisjointWire_append
      (PerfectCompletenessQPCP.stepDisjointWire_append ?hcomp ?_)
      (stepDisjointWire_reverse_strong _ ms ?hcomp)
    case hcomp =>
      refine PerfectCompletenessQPCP.stepDisjointWire_append ?_
        (PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ ms
          (fun b => hlt_def (hidx_lt b)) (fun s => hlt_def (hpr0_lt s)))
      refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun b _ g hg => ?_
      split_ifs at hg
      · simp only [List.mem_singleton] at hg; subst hg; exact hlt_def (hidx_lt b)
      · exact False.elim (List.not_mem_nil hg)
    · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun s _ g hg => ?_
      rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩
      exact ⟨hlt_def (hpr0_lt _), hlt_def (hpath_lt r s bit), hlt_def (hcp_lt _)⟩
  unfold mwStepTemplate
  refine PerfectCompletenessQPCP.stepDisjointWire_append
    (PerfectCompletenessQPCP.stepDisjointWire_append
      (PerfectCompletenessQPCP.stepDisjointWire_append
        (PerfectCompletenessQPCP.stepDisjointWire_append
          (PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_) ?_) ?_) ?_) ?_
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hlt_def hone_lt
  · intro g hg; rcases List.mem_map.mp hg with ⟨b, _, rfl⟩; exact hlt_def (hidx_lt b)
  · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun t _ =>
      stepDisjointWire_fullDummyTrialCircuit _ _ _ ms (hlt_def hone_lt)
        (fun u => hlt_def (htr_lt t u))
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hlt_def hone_lt
  · unfold mwRoutingFullCircuit
    refine PerfectCompletenessQPCP.stepDisjointWire_append
      (PerfectCompletenessQPCP.stepDisjointWire_append hCompCur ?_)
      (stepDisjointWire_reverse_strong _ ms hCompCur)
    refine PerfectCompletenessQPCP.stepDisjointWire_append
      (PerfectCompletenessQPCP.stepDisjointWire_append
        (PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_) ?_) ?_
    · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun t _ =>
        PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ ms
          (fun k => hlt_def (htr_lt t _)) (fun k => hlt_def (hcp_lt k))
          (fun s => hlt_def (heqql_lt s)) (hlt_def (hph_lt t))
    · unfold mwFirstHitCircuit
      refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun t _ => ?_
      dsimp only
      refine PerfectCompletenessQPCP.stepDisjointWire_append
        (PerfectCompletenessQPCP.stepDisjointWire_append ?hpm ?_)
        (stepDisjointWire_reverse_strong _ ms ?hpm)
      case hpm =>
        exact PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ ms
          (fun _ => hlt_def (hph_lt _)) (fun _ => hlt_def (hpt_lt _))
      · intro g hg; simp only [List.mem_singleton] at hg; subst hg
        exact ⟨hlt_def (hpt_lt _), hlt_def (hph_lt t), hlt_def (hfh_lt t)⟩
    · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun t _ =>
        PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_
      · intro g hg; simp only [List.mem_singleton] at hg; subst hg
        exact ⟨hlt_def (hfh_lt t), hlt_def (htr_lt t _), hlt_def hga_lt⟩
      · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun s _ =>
          stepDisjointWire_cswapCircuit_strong _ _ _ _ _ _ ms
            (hlt_def (hfh_lt t)) (hlt_def (htr_lt t _)) (hlt_def (hab_lt _))
    · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun s _ =>
        PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun a _ => ?_
      dsimp only
      refine PerfectCompletenessQPCP.stepDisjointWire_append
        (PerfectCompletenessQPCP.stepDisjointWire_append ?heq ?_)
        (stepDisjointWire_reverse_strong _ ms ?heq)
      case heq =>
        exact PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ ms
          (fun _ => hlt_def (hcp_lt _)) (fun bit => hlt_def (hnaq_lt a bit))
          (fun u => hlt_def (heql_lt u)) (hlt_def hrm_lt)
      · exact stepDisjointWire_cswapCircuit_strong _ _ _ _ _ _ ms
          (hlt_def hrm_lt) (hpf_ne a) (hlt_def (hab_lt _))
  · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ ms fun s _ g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨hlt_def (hab_lt _), hlt_def (hab_lt _)⟩
    · exact hlt_def (hab_lt _)

lemma embStep_eq_mergeWires_embMeas {M q w L r₀ T N_half : ℕ}
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    embStep d meas p =
      PerfectCompletenessQPCP.mergeWires (embMeas M q w L r₀ T N_half) meas
        (fun z => embStep d (fun _ => false) p z.1) := by
  funext z
  by_cases hze : ∃ step : Fin (2 * N_half), embMeas M q w L r₀ T N_half step = z
  · rcases hze with ⟨step, rfl⟩
    rw [PerfectCompletenessQPCP.mergeWires_wires]
    change embStep d meas p (mwMeasWire M q w L r₀ T N_half step) = meas step
    rw [embStep_apply, mkStrongVerState_mwMeas]
  · push Not at hze
    let cz : PerfectCompletenessQPCP.ComplWires (embMeas M q w L r₀ T N_half) := ⟨z, hze⟩
    have hr := PerfectCompletenessQPCP.mergeWires_compl (embMeas M q w L r₀ T N_half) meas
      (fun w_c => embStep d (fun _ => false) p w_c.1) cz
    change embStep d meas p z = PerfectCompletenessQPCP.mergeWires _ _ _ cz.1
    rw [hr]
    dsimp [cz]
    simp only [embStep_apply]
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas₁ meas₂ : Fin (2 * N_half) → Bool)
    (p₁ p₂ : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwStepTemplate M q w L r₀ T N_half) (embStep d meas₁ p₁) (embStep d meas₁ p₂) =
      PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwStepTemplate M q w L r₀ T N_half) (embStep d meas₂ p₁) (embStep d meas₂ p₂) := by
  rw [embStep_eq_mergeWires_embMeas d meas₁ p₁, embStep_eq_mergeWires_embMeas d meas₁ p₂,
    embStep_eq_mergeWires_embMeas d meas₂ p₁, embStep_eq_mergeWires_embMeas d meas₂ p₂]
  exact evalTemplateCircuit_mergeWires_disjoint V (embMeas M q w L r₀ T N_half)
    (fun g hg step => stepDisjointWire_mwStepTemplate_mwMeas M q w L r₀ T N_half step g hg)
    meas₁ meas₂ _ _

/-- Preparation subcircuit `[.pauliX one] ++ idxHad ++ trials ++ [.pauliX one]` of `mwStepTemplate`. -/
def mwPrepCircuit (M q w L r₀ T N_half : ℕ) :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  let idxHad : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    (List.finRange r₀).map fun b => .hadamard (mwIdxWire M q w L r₀ T N_half b)
  let trials : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    (List.finRange T).flatMap fun t =>
      fullDummyTrialCircuit
        (strongVerOneWire M q w L r₀ T N_half)
        (mwTrialEmb M q w L r₀ T N_half t)
        (fun u => fin_ne_of_val_ne (by
          have hone : (strongVerOneWire M q w L r₀ T N_half).val < baseSelWires M q w L r₀ :=
            (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
          simp only [mwTrialEmb_apply, mwTrialWire, PerfectCompletenessQPCP.mkBlockWire_val]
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
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    {y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)}
    (hy : ∀ b, y ≠ embStep d meas b) :
    ∃ z : Fin (strongVerTotalWires M q w L r₀ T N_half),
      (∀ i, z ≠ mwWorkWire M q w L r₀ T N_half i) ∧
      (∀ a, z ≠ strongVerProofWire M q w L r₀ T N_half a) ∧
      y z ≠ embStep d meas p z := by
  let b_y : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) :=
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
                let a : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) :=
                  ⟨z.val - strongSelTotalWires M q w L r₀ T N_half, by
                    have := z.isLt; unfold strongVerTotalWires at this; omega⟩
                refine hnp a (Fin.ext ?_)
                dsimp [strongVerProofWire, a]; omega
  rwa [← hsame]

private lemma stepPreservesWire_fullDummyTrialCircuit {q L w N : ℕ}
    (oneW : Fin N) (blk : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW) {z : Fin N} (hzb : ∀ u, blk u ≠ z) :
    ∀ g ∈ (fullDummyTrialCircuit oneW blk hone : PerfectCompletenessQPCP.TemplateCircuit q L w N),
      stepPreservesWire g z := by
  intro g hg
  unfold fullDummyTrialCircuit PerfectCompletenessQPCP.dummyTrialCircuit at hg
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    {y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)}
    (hy : ∀ b, y ≠ embStep d meas b) :
    PerfectCompletenessQPCP.evalTemplateCircuit V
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
    unfold mwPrepCircuit
    dsimp only
    set midC := ((List.finRange r₀).map fun b =>
        (PerfectCompletenessQPCP.TemplateStep.hadamard (mwIdxWire M q w L r₀ T N_half b) :
          PerfectCompletenessQPCP.TemplateStep q L w N)) ++
      ((List.finRange T).flatMap fun t =>
        fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t) _)
    have hassoc : ([.pauliX oneW] : PerfectCompletenessQPCP.TemplateCircuit q L w N) ++
        ((List.finRange r₀).map fun b => .hadamard (mwIdxWire M q w L r₀ T N_half b)) ++
        ((List.finRange T).flatMap fun t =>
          fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t) _) ++
        [.pauliX oneW] =
        [.pauliX oneW] ++ midC ++ [.pauliX oneW] := by
      simp [midC, List.append_assoc]
    rw [hassoc, PerfectCompletenessQPCP.evalTemplateCircuit_append,
      PerfectCompletenessQPCP.evalTemplateCircuit_append]
    have hclX : PerfectCompletenessQPCP.IsClassicalCircuit
        ([.pauliX oneW] : PerfectCompletenessQPCP.TemplateCircuit q L w N) := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
    rw [Matrix.mul_assoc,
      PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_left V hclX,
      PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_right V hclX]
    refine evalTemplateCircuit_eq_zero_of_ne_preserved V midC (z := oneW) (fun g hg => ?_) ?_
    · rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩
        exact fin_ne_of_val_ne (by
          have ho : oneW.val < baseSelWires M q w L r₀ :=
            (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
          change offMwIdx M q w L r₀ + b.val ≠ oneW.val
          unfold offMwIdx offMwWork; omega)
      · rcases List.mem_flatMap.mp h2 with ⟨t, _, ht⟩
        exact stepPreservesWire_fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t) _
          (fun u => fin_ne_of_val_ne (by
            have ho : oneW.val < baseSelWires M q w L r₀ :=
              (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
            change offMwTrials M q w L r₀ +
              (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) ≠ oneW.val
            unfold offMwTrials offMwIdx offMwWork; omega)) g ht
    · simp [PerfectCompletenessQPCP.runClassicalCircuit,
        PerfectCompletenessQPCP.runClassicalStep, PerfectCompletenessQPCP.updateWire,
        hy_one, hp_one]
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    {y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)}
    (hy : ∀ b, y ≠ embStep d meas b) :
    PerfectCompletenessQPCP.evalTemplateCircuit V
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, PerfectCompletenessQPCP.ValidDummyOutcome M (d r))
    (meas : Fin (2 * N_half) → Bool)
    (p : QubitBasis (mwWorkWidth q w L r₀ T) ×
      QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
    {y : QubitBasis (strongVerTotalWires M q w L r₀ T N_half)}
    (hy : ∀ b, y ≠ embStep d meas b) :
    PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwStepTemplate M q w L r₀ T N_half) y (embStep d meas p) = 0 := by
  rw [mwStepTemplate_eq_prep_route_bell, PerfectCompletenessQPCP.evalTemplateCircuit_append,
    PerfectCompletenessQPCP.evalTemplateCircuit_append, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x₂ _ => ?_
  by_cases hx₂ : ∃ b₂, x₂ = embStep d meas b₂
  · rcases hx₂ with ⟨b₂, rfl⟩
    rw [evalTemplateCircuit_mwBellRotCircuit_out_of_range V d meas b₂ hy, zero_mul]
  · push Not at hx₂
    suffices hmid0 :
        (PerfectCompletenessQPCP.evalTemplateCircuit V (mwRoutingFullCircuit M q w L r₀ T N_half) *
          PerfectCompletenessQPCP.evalTemplateCircuit V (mwPrepCircuit M q w L r₀ T N_half))
          x₂ (embStep d meas p) = 0 by
      rw [hmid0, mul_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x₁ _ => ?_
    by_cases hx₁ : ∃ b₁, x₁ = embStep d meas b₁
    · rcases hx₁ with ⟨⟨wk₁, up₁⟩, rfl⟩
      rw [PerfectCompletenessQPCP.evalTemplateCircuit_of_isClassical V
        (isClassicalCircuit_mwRoutingFullCircuit M q w L r₀ T N_half)]
      have hwk₁ : wk₁ = encodeMwWork (decodeMwWork wk₁) :=
        ((mwWorkEquiv q w L r₀ T).right_inv wk₁).symm
      rw [hwk₁, runClassicalCircuit_mwRoutingFullCircuit_embStep V.hML d hd meas (decodeMwWork wk₁) up₁]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hx₂ _ h)), zero_mul]
    · push Not at hx₁
      rw [evalTemplateCircuit_mwPrepCircuit_out_of_range V d meas p hx₁, mul_zero]

/-- Restricted unitary matrix of `mwStepTemplate` on the active subspace
`QubitBasis (mwWorkWidth q w L r₀ T) × QubitBasis (compiledQueryCount M q (2 ^ r₀))`. -/
def mwStepSubUnitary {M q w L : ℕ} (r₀ T N_half : ℕ)
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    Matrix
      (QubitBasis (mwWorkWidth q w L r₀ T) ×
        QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)))
      (QubitBasis (mwWorkWidth q w L r₀ T) ×
        QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) ℂ :=
  Matrix.of fun p₁ p₂ =>
    PerfectCompletenessQPCP.evalTemplateCircuit V (mwStepTemplate M q w L r₀ T N_half)
      (embStep d (fun _ => false) p₁) (embStep d (fun _ => false) p₂)

theorem mwStepSubUnitary_props {M q w L r₀ T N_half : ℕ}
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (hd : ∀ r, PerfectCompletenessQPCP.ValidDummyOutcome M (d r)) :
    let U_sub := mwStepSubUnitary r₀ T N_half V d
    U_sub ∈ Matrix.unitaryGroup _ ℂ ∧
    (U_subᴴ * U_sub = 1 ∧ U_sub * U_subᴴ = 1) ∧
    ∀ (meas : Fin (2 * N_half) → Bool),
      (∀ p₁ p₂,
        PerfectCompletenessQPCP.evalTemplateCircuit V (mwStepTemplate M q w L r₀ T N_half)
          (embStep d meas p₁) (embStep d meas p₂) = U_sub p₁ p₂) ∧
      (∀ p₁ p₂,
        PerfectCompletenessQPCP.evalTemplateCircuit V
          (PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half))
          (embStep d meas p₁) (embStep d meas p₂) = U_subᴴ p₁ p₂) ∧
      (∀ p y, (∀ b, y ≠ embStep d meas b) →
        PerfectCompletenessQPCP.evalTemplateCircuit V
          (PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half))
          y (embStep d meas p) = 0) := by
  intro U_sub
  have hU_full := PerfectCompletenessQPCP.evalTemplateCircuit_mem_unitaryGroup V
    (mwStepTemplate M q w L r₀ T N_half)
  have h0 := unitary_restrict_range (embStep d (fun _ => false)) hU_full
    (fun a y hy => evalTemplateCircuit_mwStepTemplate_out_of_range V d hd (fun _ => false) a hy)
  refine ⟨h0.1, h0.2.1, fun meas => ?_⟩
  have hm := unitary_restrict_range (embStep d meas) hU_full
    (fun a y hy => evalTemplateCircuit_mwStepTemplate_out_of_range V d hd meas a hy)
  refine ⟨fun p₁ p₂ => evalTemplateCircuit_mwStepTemplate_meas_indep V d meas (fun _ => false) p₁ p₂,
          fun p₁ p₂ => ?_,
          fun p y hy => ?_⟩
  · rw [PerfectCompletenessQPCP.evalTemplateCircuit_invert, Matrix.conjTranspose_apply,
      evalTemplateCircuit_mwStepTemplate_meas_indep V d meas (fun _ => false) p₂ p₁]
    rfl
  · rw [PerfectCompletenessQPCP.evalTemplateCircuit_invert]
    exact hm.2.2 p y hy

/-- `MWWorkStruct` state right after `mwPrepCircuit` (before routing). -/
def prepMwWork {q w L r₀ T : ℕ}
    (b_idx : QubitBasis r₀)
    (tr : Fin T → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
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
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L))
    (st : MWWorkStruct q w L r₀ T)
    (u_pf' u_pf : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    PerfectCompletenessQPCP.evalTemplateCircuit V
        (mwPrepCircuit M q w L r₀ T N_half)
        (embStep d (fun _ => false) (encodeMwWork st, u_pf'))
        (embStep d (fun _ => false) (zeroQubits (mwWorkWidth q w L r₀ T), u_pf)) =
      if st = prepMwWork st.idx st.trials ∧ u_pf' = u_pf then
        (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ r₀) * ∏ t : Fin T, fullDummyAmp V (st.trials t)
      else 0 := by
  let N := strongVerTotalWires M q w L r₀ T N_half
  let oneW := strongVerOneWire M q w L r₀ T N_half
  let yTrue (wk : QubitBasis (mwWorkWidth q w L r₀ T))
      (up : QubitBasis (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) : QubitBasis N :=
    mkStrongVerState d true false (fun _ => false) (fun _ => false) (fun _ => false) wk up
  have hflipX : ∀ wk up,
      PerfectCompletenessQPCP.runClassicalCircuit
        ([.pauliX oneW] : PerfectCompletenessQPCP.TemplateCircuit q L w N)
        (embStep d (fun _ => false) (wk, up)) = yTrue wk up := by
    intro wk up
    funext z
    simp only [PerfectCompletenessQPCP.runClassicalCircuit, List.foldl,
      PerfectCompletenessQPCP.runClassicalStep, PerfectCompletenessQPCP.updateWire]
    by_cases hzo : z = oneW
    · subst hzo
      simp [embStep_apply, yTrue, mkStrongVerState_one]
    · simp only [hzo, ↓reduceIte, embStep_apply, yTrue]
      unfold mkStrongVerState; dsimp only
      have hne_val : z.val ≠ (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).val :=
        fun hv => hzo (Fin.ext hv)
      by_cases h0 : z.val < baseSelWires M q w L r₀
      · simp [h0, hne_val]
      · simp [h0]
  have hclX : PerfectCompletenessQPCP.IsClassicalCircuit
      ([.pauliX oneW] : PerfectCompletenessQPCP.TemplateCircuit q L w N) := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
  let idxEmb : Fin r₀ ↪ Fin N :=
    ⟨mwIdxWire M q w L r₀ T N_half, fun _ _ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)⟩
  have hone_disj : ∀ (t : Fin T) u, mwTrialEmb M q w L r₀ T N_half t u ≠ oneW := fun t u =>
    fin_ne_of_val_ne (by
      have hone : oneW.val < baseSelWires M q w L r₀ :=
        (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
      change offMwTrials M q w L r₀ +
        (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) ≠ oneW.val
      unfold offMwTrials offMwIdx offMwWork; omega)
  let idxHad : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    (List.finRange r₀).map fun b => .hadamard (idxEmb b)
  let trials : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
    (List.finRange T).flatMap fun t =>
      fullDummyTrialCircuit oneW (mwTrialEmb M q w L r₀ T N_half t) (hone_disj t)
  have hprep_eq : mwPrepCircuit M q w L r₀ T N_half =
      [.pauliX oneW] ++ (idxHad ++ trials) ++ [.pauliX oneW] := by
    simp [mwPrepCircuit, idxHad, trials, idxEmb, oneW, List.append_assoc]
  rw [hprep_eq, PerfectCompletenessQPCP.evalTemplateCircuit_append,
    PerfectCompletenessQPCP.evalTemplateCircuit_append, Matrix.mul_assoc,
    PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_left V hclX,
    PerfectCompletenessQPCP.evalTemplateCircuit_mul_classical_right V hclX]
  simp only [List.reverse_singleton]
  rw [hflipX (encodeMwWork st) u_pf', hflipX (zeroQubits _) u_pf,
    PerfectCompletenessQPCP.evalTemplateCircuit_append, Matrix.mul_apply]
  have hy0_idx : ∀ b : Fin r₀, yTrue (zeroQubits _) u_pf (idxEmb b) = false := by
    intro b
    change mkStrongVerState _ _ _ _ _ _ _ _ (mwIdxWire M q w L r₀ T N_half b) = false
    rw [mwIdxWire_eq_mwWorkWire, mkStrongVerState_mwWork]; rfl
  simp_rw [evalTemplateCircuit_hadamardBlock V idxEmb (yTrue (zeroQubits _) u_pf) hy0_idx]
  have hdisj_tr : ∀ (t₁ t₂ : Fin T) u₁ u₂,
      mwTrialEmb M q w L r₀ T N_half t₁ u₁ = mwTrialEmb M q w L r₀ T N_half t₂ u₂ → t₁ = t₂ :=
    fun t₁ t₂ u₁ u₂ h => Fin.ext (PerfectCompletenessQPCP.pairIdx_inj u₁.isLt u₂.isLt
      (PerfectCompletenessQPCP.mkBlockWire_inj h)).1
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
          unfold offMwIdx offMwWork at h0 ⊢; omega
        dsimp [encodeMwWork, prepMwWork, zeroQubits]
        split_ifs with hr
        · exact False.elim (hge_r0 hr)
        all_goals rfl
      · simp only [h1, ↓reduceDIte]
  have hother_zero : ∀ mid : QubitBasis N, mid ≠ mid_star →
      PerfectCompletenessQPCP.evalTemplateCircuit V trials (yTrue (encodeMwWork st) u_pf') mid *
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
              (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) ≠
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
  simp_rw [htr_read]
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
            (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
          have hb := baseSelWires_le_strongSel M q w L r₀ T N_half
          dsimp [strongVerProofWire]; omega)
        have ha_netr : ∀ (t : Fin T) u,
            strongVerProofWire M q w L r₀ T N_half a ≠ mwTrialEmb M q w L r₀ T N_half t u :=
          fun t u => fin_ne_of_val_ne (by
            have h0 := offMwActBell_end M q w L r₀ T
            have h1 := offScrZero_end M q w L r₀ T
            have h2 := offMwDP_end M q w L r₀ T N_half
            have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit at h0
            unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
              offScrCurPath offScrPrefR0 at h1
            unfold offMwDP offMwStay offMwMeas at h2
            change strongSelTotalWires M q w L r₀ T N_half + a.val ≠
              offMwTrials M q w L r₀ + (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val)
            omega)
        have h1 := hall _ ha_ne1 ha_netr
        simpa [yTrue, mid_star, mkStrongVerState_proof] using h1
      have hst : st = prepMwWork st.idx st.trials := by
        apply (mwWorkEquiv q w L r₀ T).injective
        funext i
        by_cases h1 : i.val < r₀
        · have hi_eq : encodeMwWork st i = st.idx ⟨i.val, h1⟩ := by
            dsimp [encodeMwWork]; simp [h1]
          have hp_eq : encodeMwWork (prepMwWork st.idx st.trials) i = st.idx ⟨i.val, h1⟩ := by
            dsimp [encodeMwWork, prepMwWork]; simp [h1]
          rw [hi_eq, hp_eq]
        · by_cases h2 : i.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L
          · dsimp [encodeMwWork, prepMwWork]; simp [h1, h2]
          · have hi_ne1 : mwWorkWire M q w L r₀ T N_half i ≠ oneW := fin_ne_of_val_ne (by
              have ho : oneW.val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
              change offMwWork M q w L r₀ + i.val ≠ oneW.val
              unfold offMwWork; omega)
            have hi_netr : ∀ (t : Fin T) u,
                mwWorkWire M q w L r₀ T N_half i ≠ mwTrialEmb M q w L r₀ T N_half t u :=
              fun t u => fin_ne_of_val_ne (by
                have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt
                change offMwWork M q w L r₀ + i.val ≠
                  offMwTrials M q w L r₀ +
                    (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val)
                unfold offMwTrials offMwIdx; omega)
            have hmw := hall _ hi_ne1 hi_netr
            simp only [yTrue, mid_star, mkStrongVerState_mwWork] at hmw
            rw [hmw]
            dsimp [encodeMwWork, prepMwWork, zeroQubits]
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
          dsimp [encodeMwWork, prepMwWork, zeroQubits]
          by_cases ha1 : idx.val < r₀
          · simp [ha1]
          · by_cases ha2 : idx.val < r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L
            · exfalso
              have hWd : 0 < PerfectCompletenessQPCP.dummyTrialWidth q w L := by
                unfold PerfectCompletenessQPCP.dummyTrialWidth; omega
              let k := idx.val - r₀
              let t : Fin T := ⟨k / PerfectCompletenessQPCP.dummyTrialWidth q w L,
                (Nat.div_lt_iff_lt_mul hWd).mpr (by omega)⟩
              let u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
                ⟨k % PerfectCompletenessQPCP.dummyTrialWidth q w L, Nat.mod_lt k hWd⟩
              refine hztr t u (Fin.ext ?_)
              change z.val = offMwTrials M q w L r₀ +
                (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val)
              have hdm := Nat.div_add_mod k (PerfectCompletenessQPCP.dummyTrialWidth q w L)
              rw [Nat.mul_comm] at hdm
              dsimp [t, u, k, idx] at hdm ⊢
              unfold offMwTrials offMwIdx offMwWork; omega
            · simp only [ha1, ha2, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
  by_cases hR : st = prepMwWork st.idx st.trials ∧ u_pf' = u_pf
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn (hcond_iff.mpr hR))),
        ite_eq_left_iff.mpr (fun hn => False.elim (hn hR)), mul_comm]
  · rw [ite_eq_right_iff.mpr (fun hn => False.elim (hR (hcond_iff.mp hn))),
        ite_eq_right_iff.mpr (fun hn => False.elim (hR hn)), zero_mul]

end SingleStepTeleport

end TruthMines.Results.StrongErrorReductionQPCP
end
