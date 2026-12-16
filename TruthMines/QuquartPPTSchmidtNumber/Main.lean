import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality
import TruthMines.QuquartPPTSchmidtNumber.ConeSeparation
import TruthMines.QuquartPPTSchmidtNumber.LocalProjection
import TruthMines.QuquartPPTSchmidtNumber.DirectAndMapReductions
import TruthMines.QuquartPPTSchmidtNumber.ChoiPeelOff
import TruthMines.QuquartPPTSchmidtNumber.RankBoundedPeelOff
import TruthMines.QuquartPPTSchmidtNumber.SchurAndCompressionObstructions
import TruthMines.QuquartPPTSchmidtNumber.CoCPAndRankThreeElimination
import TruthMines.QuquartPPTSchmidtNumber.TwoQubitAndAnisotropicPeel
import TruthMines.QuquartPPTSchmidtNumber.WoronowiczAndQutritDecomposability
import TruthMines.QuquartPPTSchmidtNumber.HodgeDualAndFourDimensionalSplit
import TruthMines.QuquartPPTSchmidtNumber.KrylovLowRankAndSchurGraph
import TruthMines.QuquartPPTSchmidtNumber.SchurGraphGaugeAndHyperplane
import TruthMines.QuquartPPTSchmidtNumber.NoGoAndWindingObstructions
import TruthMines.QuquartPPTSchmidtNumber.TwoByFourSchurReduction
import TruthMines.QuquartPPTSchmidtNumber.KernelPTDescent
import TruthMines.QuquartPPTSchmidtNumber.ExtremalBirankCanonicalForm
import TruthMines.QuquartPPTSchmidtNumber.HankelExtremalReduction
import TruthMines.QuquartPPTSchmidtNumber.IrreducibleCramerAndThreeDimIntersection
import TruthMines.QuquartPPTSchmidtNumber.LowMorseAndCoHankelReduction
import TruthMines.QuquartPPTSchmidtNumber.FixedRangeDescentAndHyperplaneCurve
import TruthMines.QuquartPPTSchmidtNumber.BordigaPolynomialAndAlicePencil
import TruthMines.QuquartPPTSchmidtNumber.AlicePullbackConeAndCommonKernel
import TruthMines.QuquartPPTSchmidtNumber.PPTCompatibleSchurAndCounterexample

/-!
# Yang–Leung–Tang (2016) Question 3.9 (`3 ⊗ 4` PPT Schmidt Number): `3 ⊗ 4 → 2 ⊗ 4` Projection-Completion Schur-Graph Reduction, Hyperplane-Coupling Settlements, and Universal Lift Obstructions

Machine-checked structural reductions, hyperplane-coupling settlements, and lift obstructions for
**Yang–Leung–Tang (2016) Question 3.9** (*Linear Algebra Appl.* **503**, 233–247,
`arXiv:1603.03534`: whether every `2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is
decomposable, equivalently whether every `3 ⊗ 4` `IsPPT` state lies in `InSchmidtCone 2`).

Note on two-ququart prior art: the `4 ⊗ 4` companion problem (`M_PPT(4, 4)`) was settled in
December 2026 by Soojoon Lee (`arXiv:2612.11228v2`, proving `M_PPT(4, 4) ≤ 3`) and Gurvir Singh
(`arXiv:2612.20617v1`, constructing a rank-`8` `4 ⊗ 4` PPT state of Schmidt number `3` by locally
extending a `2 ⊗ 4` PPT entangled state along a linear hyperplane `f(y) = 0`), while Singh
explicitly notes that `3 ⊗ 4` (Yang–Leung–Tang Question 3.9) remains open.

1. **Rank-Assumption-Free `3 ⊗ 4 → 2 ⊗ 4` Projection-Completion Schur-Graph Reduction & Dimensional
   Obstruction to Singh-Type `2 ⊗ 4` Hyperplane Extensions (`TwoByFourSchurReduction.lean`)**:
   * `isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate` &
     `inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate`: reduces all of
     Question 3.9 unconditionally (with zero pure-output rank side conditions, via orthogonal
     projection completion `choiRankLift P D + choiRankLift (1 - P) 0 = choiRankLift 1 D`) to
     showing `InSchmidtCone 2 (schurGraphDilate D τ)` for entangled `2 ⊗ 4` `IsPPT` states `τ` of
     birank `≥ (5, 5)` and couplings `D : Fin 2 → M_4(ℂ)`.
   * `inSchmidtCone_two_schurGraphDilate_twoByFour_of_orthog_eigenspace`: settles unconditionally
     across *all* entangled `2 ⊗ 4` `IsPPT` states (including Singh's birank-`(5, 8)` / `(5, 6)`
     states and all Horodecki / Chen–Đoković `2 ⊗ 4` edge states) every scalar-plus-rank-one
     hyperplane coupling `D : Fin 2 → M_4(ℂ)` acting as scalars on `w_0ᗮ ⊂ ℂ⁴` (`dim(w_0ᗮ) = 3`),
     via `2 ⊗ 3` Woronowicz separability + Hughston–Jozsa–Wootters unitary Gram freedom —
     rigorously establishing why Singh's `2 ⊗ 4` hyperplane extension fails in `3 ⊗ 4`.

2. **Choi-Swapped `3 ⊗ 3` `I_3`-Schur-Lift Equivalence & Universal Lift Impossibility Theorems**:
   * `qutritQuquartSN3_iff_exists_swapped_qutrit_identity_schurLift`: two-way (`↔`) equivalence on
     the swapped `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` side eliminating the constant-rank-`2` / singular branch.
   * `qutrit_ppt_orthog_eigenspace_schurGraphDilate_inSchmidtCone_two`,
     `qutrit_fourDim_neg_subspace_no_twoPositive_identitySchurLift`,
     `qutrit_upbWitness_no_twoPositive_identitySchurLift`,
     `choiKyeLee_no_twoPositive_identitySchurLift`, and
     `qutrit_slice_twoDim_neg_no_twoPositive_identitySchurLift`: unconditional settlements of
     common-eigenspace couplings on `3 ⊗ 3` and universal `54`-parameter `I_3`-Schur lift no-go
     theorems for Morse-index-`≥ 4`, `3 ⊗ 3` UPB, Choi–Kye–Lee `Φ_{[a, b, c]}`, and slice-negative
     maps.

3. **Self-Contained Low-Rank (`≤ 5`), Product-Kernel, and Hook-Compression `3 ⊗ 4` Foundations**:
   * First-principles proofs (with zero external literature axioms) of Woronowicz `2 ⊗ 3`,
     Yang–Leung–Tang `3 ⊗ 3`, `2 ⊗ 4` rank-`≤ 4` PPT separability, and `3 ⊗ 4` rank-`≤ 5` /
     product-kernel / oblique hook-compression `InSchmidtCone 2` theorems.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Target propositions & biconjugate equivalence for Yang–Leung–Tang (2016) Question 3.9 (`3 ⊗ 4`) -/

/-- **Yang–Leung–Tang (2016) Question 3.9 (State-Side Formulation)**:
whether there exists a normalized qutrit–ququart (`ℂ³ ⊗ ℂ⁴`) `IsPPT` density state outside
`InSchmidtCone 2`. -/
def QutritQuquartPPTSchmidtNumberThree : Prop :=
  ∃ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
    IsDensityState ρ ∧ IsPPT ρ ∧ ¬ InSchmidtCone 2 ρ

/-- **Yang–Leung–Tang (2016) Question 3.9 (Dual Map-Side Formulation)**:
whether every `2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable. -/
def QutritQuquartTwoPositiveMapsDecomposable : Prop :=
  ∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
    IsKPositive 2 Φ → IsDecomposableMap Φ

theorem posSemidef_trace_eq_zero_iff {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) :
    M.trace = 0 ↔ M = 0 := by
  constructor
  · intro htr
    obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj M).mp hM
    have hsum : (∑ i : Fin t, ∑ a : α, Complex.normSq (ψ i a)) = 0 := by
      have h1 : (∑ i : Fin t, pureProj (ψ i)).trace =
          ∑ i : Fin t, ∑ a : α, ((Complex.normSq (ψ i a) : ℝ) : ℂ) := by
        rw [Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pureProj_trace]
        unfold dotProduct
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [htr] at h1
      have h2 : ((∑ i : Fin t, ∑ a : α, Complex.normSq (ψ i a) : ℝ) : ℂ) = 0 := by
        simpa using h1.symm
      exact Complex.ofReal_eq_zero.mp h2
    have hall : ∀ (i : Fin t) (a : α), ψ i a = 0 := by
      intro i a
      have hi : (∑ b : α, Complex.normSq (ψ i b)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hsum i (Finset.mem_univ i)
      have ha : Complex.normSq (ψ i a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp hi a
          (Finset.mem_univ a)
      exact Complex.normSq_eq_zero.mp ha
    refine Finset.sum_eq_zero fun i _ => ?_
    have hψ0 : ψ i = 0 := funext (hall i)
    rw [hψ0, pureProj_zero]
  · rintro rfl
    exact Matrix.trace_zero _ _

private theorem posSemidef_complex_smul_of_nonneg {α : Type*} [Fintype α]
    {c : ℝ} (hc : 0 ≤ c) {M : Matrix α α ℂ} (hM : M.PosSemidef) :
    ((c : ℂ) • M).PosSemidef := by
  obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj M).mp hM
  have h : (c : ℂ) • ∑ i : Fin t, pureProj (ψ i) =
      ∑ i : Fin t, pureProj ((Real.sqrt c : ℂ) • ψ i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pureProj_smul, Complex.normSq_ofReal, Real.mul_self_sqrt hc]
  rw [h]
  exact posSemidef_sum_pureProj Finset.univ _

theorem not_exists_densityState_isPPT_not_inSchmidtCone_iff {m n : Type*}
    [Fintype m] [Fintype n] (k : ℕ) :
    (¬ ∃ ρ : Matrix (m × n) (m × n) ℂ, IsDensityState ρ ∧ IsPPT ρ ∧ ¬ InSchmidtCone k ρ) ↔
      (∀ ρ : Matrix (m × n) (m × n) ℂ, IsPPT ρ → InSchmidtCone k ρ) := by
  constructor
  · intro hno ρ hPPT
    by_cases hzero : ρ = 0
    · subst hzero; exact inSchmidtCone_zero k
    · have htr_ne : ρ.trace ≠ 0 := fun h => hzero ((posSemidef_trace_eq_zero_iff hPPT.1).mp h)
      have htr_nn : 0 ≤ ρ.trace := hPPT.1.trace_nonneg
      have htr_im : ρ.trace.im = 0 := (Complex.nonneg_iff.mp htr_nn).2.symm
      have htr_eq : ρ.trace = (ρ.trace.re : ℂ) := Complex.ext rfl (by simpa using htr_im)
      have htr_re_pos : 0 < ρ.trace.re := lt_of_le_of_ne (Complex.nonneg_iff.mp htr_nn).1
        (fun h => htr_ne (by rw [htr_eq, ← h]; simp))
      let tInv : ℝ := (ρ.trace.re)⁻¹
      let cInv : ℂ := (tInv : ℂ)
      let ρNorm : Matrix (m × n) (m × n) ℂ := cInv • ρ
      have hposInv : 0 ≤ tInv := inv_nonneg.mpr (le_of_lt htr_re_pos)
      have hDens : IsDensityState ρNorm := by
        refine ⟨posSemidef_complex_smul_of_nonneg hposInv hPPT.1, ?_⟩
        change (cInv • ρ).trace = 1
        rw [Matrix.trace_smul, htr_eq, smul_eq_mul]
        dsimp [cInv, tInv]
        exact_mod_cast inv_mul_cancel₀ (ne_of_gt htr_re_pos)
      have hPPTNorm : IsPPT ρNorm := by
        refine ⟨hDens.1, ?_⟩
        change (partialTransposeB (cInv • ρ)).PosSemidef
        rw [partialTransposeB_smul]
        exact posSemidef_complex_smul_of_nonneg hposInv hPPT.2
      have hConeNorm : InSchmidtCone k ρNorm := by
        by_contra hnot
        exact hno ⟨ρNorm, hDens, hPPTNorm, hnot⟩
      have hrecover : ρ = (ρ.trace.re : ℂ) • ρNorm := by
        have hmul : (ρ.trace.re : ℂ) * ((ρ.trace.re⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (ne_of_gt htr_re_pos)
        simp only [ρNorm, cInv, tInv, smul_smul, hmul, one_smul]
      rw [hrecover]
      exact inSchmidtCone_smul_of_nonneg (le_of_lt htr_re_pos) hConeNorm
  · rintro hall ⟨ρ, _, hPPT, hnot⟩
    exact hnot (hall ρ hPPT)

/-- **Two-Way Biconjugate Equivalence for Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
every `2`-positive linear map `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable iff
`¬ QutritQuquartPPTSchmidtNumberThree`. -/
theorem qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3 :
    QutritQuquartTwoPositiveMapsDecomposable ↔
      ¬ QutritQuquartPPTSchmidtNumberThree := by
  unfold QutritQuquartTwoPositiveMapsDecomposable QutritQuquartPPTSchmidtNumberThree
  rw [forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (by decide : 1 ≤ 2),
    ← not_exists_densityState_isPPT_not_inSchmidtCone_iff 2]

/-! ### `3 ⊗ 4 → 2 ⊗ 4` projection-completion Schur-graph reduction & hyperplane-coupling settlement -/

/-- **Rank-Assumption-Free Reduction of Yang–Leung–Tang Question 3.9 to Entangled Birank-`≥ (5, 5)`
`2 ⊗ 4` Schur-Graph Dilation**:
if every entangled `2 ⊗ 4` `IsPPT` operator `τ` of birank `≥ (5, 5)` satisfies
`InSchmidtCone 2 (schurGraphDilate D τ)` for all `D : Fin 2 → M_4(ℂ)`, then
`QutritQuquartTwoPositiveMapsDecomposable` and `¬ QutritQuquartPPTSchmidtNumberThree` both hold
unconditionally. -/
theorem qutritQuquartQuestion39_of_forall_twoByFour_schurGraphDilate
    (hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ →
      ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  have hmap : QutritQuquartTwoPositiveMapsDecomposable :=
    isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate hall
  exact ⟨hmap, qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3.mp hmap⟩

/-- **Minimum-Trace PPT Descent Reduction of Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
if every nonzero entangled `2 ⊗ 4` `IsPPT` operator `τ` of birank `≥ (5, 5)` admits a nonzero `σ`
such that `InSchmidtCone 2 (schurGraphDilate D σ)` and `IsPPT (τ - σ)`, then
`QutritQuquartTwoPositiveMapsDecomposable` and `¬ QutritQuquartPPTSchmidtNumberThree` both hold
unconditionally. -/
theorem qutritQuquartQuestion39_of_forall_twoByFour_ppt_descent
    (hdesc : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ →
      ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ)) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree :=
  qutritQuquartQuestion39_of_forall_twoByFour_schurGraphDilate fun D _ hPPT _ _ _ =>
    inSchmidtCone_two_schurGraphDilate_of_forall_ppt_descent D (hdesc D) hPPT

/-- **Unconditional `2 ⊗ 4` Hyperplane-Coupling Settlement Across All Entangled `2 ⊗ 4` PPT States**
(explaining why Gurvir Singh's `arXiv:2612.20617v1` `2 ⊗ 4` hyperplane extension fails in `3 ⊗ 4`):
for every `2 ⊗ 4` `IsPPT` operator `τ` and every coupling `D : Fin 2 → M_4(ℂ)` acting as scalars
`α_i` on `w_0ᗮ ⊂ ℂ⁴` (`w_0 ≠ 0`), `schurGraphDilate D τ` lies unconditionally in
`InSchmidtCone 2`. -/
theorem qubitQuquart_ppt_orthog_eigenspace_schurGraphDilate_inSchmidtCone_two
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {w₀ : Fin 4 → ℂ} (hw₀ : w₀ ≠ 0)
    (α : Fin 2 → ℂ)
    (heig : ∀ (i : Fin 2) (u : Fin 4 → ℂ), star w₀ ⬝ᵥ u = 0 → (D i).mulVec u = α i • u)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ) :
    InSchmidtCone 2 (schurGraphDilate D τ) :=
  inSchmidtCone_two_schurGraphDilate_twoByFour_of_orthog_eigenspace D hw₀ α heig hPPT

/-! ### Choi-swapped `3 ⊗ 3` `I_3`-Schur-lift equivalence for Question 3.9 (`3 ⊗ 4`) -/

/-- **Unconditional Choi-Swapped `I_3` `St(2, 3)` Schur-Lift Equivalence for Yang–Leung–Tang
Question 3.9 (`3 ⊗ 4`)**:
`QutritQuquartPPTSchmidtNumberThree` holds if and only if there exist an **indecomposable
`1`-positive two-qutrit map `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)`** and coupling blocks `D' : Fin 3 → M_3(ℂ)`
such that `(grassmannSchurMatrix κ' D' V).PosSemidef` holds for every `V ∈ St(2, 3)`, every nonzero
pure state maps under `trivialLift Fin.castSuccEmb κ' + choiRankLift 1 D'` to full rank `3`, and
every `3 × 3` anisotropic factor split leaves `anisotropicFactorPeeledMap κ' D' N M`
indecomposable. -/
theorem qutritQuquartSN3_iff_exists_swapped_qutrit_identity_schurLift :
    QutritQuquartPPTSchmidtNumberThree ↔
      ∃ (κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
        (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
        IsKPositive 1 κ' ∧ ¬ IsDecomposableMap κ' ∧
          (∀ V : Matrix (Fin 3) (Fin 2) ℂ, Vᴴ * V = 1 →
            (grassmannSchurMatrix κ' D' V).PosSemidef) ∧
          (∀ v : Fin 4 → ℂ, v ≠ 0 →
            ¬ HasOperatorRankAtMost 2
              ((trivialLift Fin.castSuccEmb κ' +
                choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') (pureProj v))) ∧
          (∀ (C T : Matrix (Fin 3) (Fin 3) ℂ)
            (N M : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
            C * Cᴴ + T * Tᴴ = 1 →
            (∀ i : Fin 3, N i * Cᴴ + T * (M i)ᴴ = D' i) →
            ¬ IsDecomposableMap (anisotropicFactorPeeledMap κ' D' N M)) := by
  classical
  have h1 : QutritQuquartPPTSchmidtNumberThree ↔
      ∃ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
        IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ := by
    rw [← not_iff_not, ← qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3]
    unfold QutritQuquartTwoPositiveMapsDecomposable
    push Not; rfl
  exact h1.trans exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift

/-! ### Self-contained low-rank, product-kernel, hook-compression, and `3 ⊗ 3` lift-obstruction results -/

theorem qutritQuquart_ppt_rank_or_ptRank_le_five_inSchmidtCone_two
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 5 ρ ∨ HasOperatorRankAtMost 5 (partialTransposeB ρ)) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_two_of_isPPT_fin3_fin4_of_rank_or_ptRank_le_five hPPT hrank

theorem qutritQuquart_ppt_product_kernel_inSchmidtCone_two
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 3 → ℂ} (hu : u ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_two_of_isPPT_fin3_fin4_of_product_kernel hPPT hu hw hker

theorem qubitQuquart_ppt_product_kernel_isSeparable
    {ρ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    IsSeparable ρ :=
  isSeparable_twoByFour_of_product_kernel hPPT hu hw hker

theorem qubitQuquart_ppt_rank_or_ptRank_le_four_isSeparable
    {ρ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 4 ρ ∨ HasOperatorRankAtMost 4 (partialTransposeB ρ)) :
    IsSeparable ρ :=
  isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four hPPT hrank

theorem qutritQuquart_isPPT_inSchmidtCone_two_of_hook_compression_union
    {A A_inv : Matrix (Fin 3) (Fin 3) ℂ} (hA : A_inv * A = 1)
    {B B_inv : Matrix (Fin 4) (Fin 4) ℂ} (hB : B_inv * B = 1)
    {P : Matrix (Fin 3) (Fin 3) ℂ} (hPHerm : P.IsHermitian) (hPIdem : P * P = P)
    (hPRank : HasOperatorRankAtMost 2 P)
    {Q : Matrix (Fin 4) (Fin 4) ℂ} (hQHerm : Q.IsHermitian) (hQIdem : Q * Q = Q)
    (hQRank : HasOperatorRankAtMost 2 Q)
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hρ : IsPPT ρ)
    (hcorner : localCongruence ((1 - P) * A) ((1 - Q) * B) ρ = 0) :
    InSchmidtCone 2 ρ := by
  simpa using
    inSchmidtCone_of_isPPT_general_hook_compression_union hA hB hPHerm hPIdem hPRank
      hQHerm hQIdem hQRank hρ hcorner

theorem qutrit_ppt_orthog_eigenspace_schurGraphDilate_inSchmidtCone_two
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    {w₀ : Fin 3 → ℂ} (hw₀ : w₀ ≠ 0)
    (α : Fin 3 → ℂ)
    (heig : ∀ (i : Fin 3) (u : Fin 3 → ℂ), star w₀ ⬝ᵥ u = 0 → (D' i).mulVec u = α i • u)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hPPT : IsPPT ρ) :
    InSchmidtCone 2 (schurGraphDilate D' ρ) :=
  inSchmidtCone_two_schurGraphDilate_of_orthog_eigenspace D' hw₀ α heig hPPT

theorem qutrit_fourDim_neg_subspace_no_twoPositive_identitySchurLift
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (hφ_lin : ∀ c : Fin 4 → ℂ, (∑ k : Fin 4, c k • φ k) = 0 → c = 0)
    (hneg : ∀ c : Fin 4 → ℂ, c ≠ 0 →
      (star (∑ k : Fin 4, c k • φ k) ⬝ᵥ
        (choiMatrix κ').mulVec (∑ k : Fin 4, c k • φ k)).re < 0)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb κ' +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') :=
  not_isTwoPositive_choiIdentityLift_of_fourDim_neg_subspace φ hφ_lin hneg D'

theorem qutrit_upbWitness_no_twoPositive_identitySchurLift
    (x y : Fin 5 → Fin 3 → ℂ) (w : Fin 5 → ℂ)
    {ε : ℝ} (hε : 0 < ε)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb
          (mapOfChoi ((∑ a : Fin 5, w a • pureProj (vecTensor (x a) (y a))) -
            (ε : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ))) +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') :=
  not_isTwoPositive_choiIdentityLift_upbWitness x y w hε D'

theorem choiKyeLee_no_twoPositive_identitySchurLift
    {a b c : ℝ} (h10 : 6 * a + b + c < 10) (hbc : 0 ≤ 2 * a + 2 - b - c)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb (choiKyeLeeMap a b c) +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') :=
  not_isTwoPositive_choiIdentityLift_choiKyeLeeMap h10 hbc D'

theorem qutrit_slice_twoDim_neg_no_twoPositive_identitySchurLift
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    {u : Fin 3 → ℂ} (hu : u ≠ 0)
    (ψ₀ ψ₁ : Fin 3 × Fin 3 → ℂ)
    (hslice₀ : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ₀ (i, b)) = 0)
    (hslice₁ : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ₁ (i, b)) = 0)
    (hneg : ∀ c₀ c₁ : ℂ, (c₀ ≠ 0 ∨ c₁ ≠ 0) →
      (star (c₀ • ψ₀ + c₁ • ψ₁) ⬝ᵥ (choiMatrix κ').mulVec (c₀ • ψ₀ + c₁ • ψ₁)).re < 0)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb κ' +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') :=
  not_isTwoPositive_choiIdentityLift_of_slice_twoDim_neg hu ψ₀ ψ₁ hslice₀ hslice₁ hneg D'

theorem qutritQuquartQuestion39_kernelPTWitness_reduction
    (hker_pt : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
        ∃ v : Fin 2 × Fin 4 → ℂ,
          HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) ∧
          (star (τ.mulVec v) ⬝ᵥ (partialTransposeB Q₀).mulVec (τ.mulVec v)).re < 0) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  obtain ⟨hdec, hcone⟩ := qutritQuquartQuestion39_of_forall_ker_pt_witness_neg hker_pt
  exact ⟨hdec, (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone⟩

theorem qutritQuquartQuestion39_extremalBirankKCKL_reduction
    (hkckl_ext : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ → IsKCKLCanonical τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      HasOperatorRankAtMost 6 τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
      (HasOperatorRankAtMost 5 τ ∨ HasOperatorRankAtMost 5 (partialTransposeB τ)) →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  obtain ⟨hdec, hcone⟩ := qutritQuquartQuestion39_of_extremal_birank_kckl_schurGraphDilate hkckl_ext
  exact ⟨hdec, (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone⟩

theorem qutritQuquartQuestion39_kcklKernelPTWitness_reduction
    (hkckl_wit : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ → IsKCKLCanonical τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
        ∃ v : Fin 2 × Fin 4 → ℂ,
          HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) ∧
          (star (τ.mulVec v) ⬝ᵥ (partialTransposeB Q₀).mulVec (τ.mulVec v)).re < 0) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  obtain ⟨hdec, hcone⟩ := qutritQuquartQuestion39_of_kckl_ker_pt_witness_neg hkckl_wit
  exact ⟨hdec, (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone⟩

theorem qutritQuquartQuestion39_hankelAndCoHankel_reduction
    (hhankel : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
      K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
      let τ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
      IsPPT τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
      InSchmidtCone 2 (schurGraphDilate D τ))
    (hcoHankel : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
      K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
      let τ := partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
      IsPPT τ → HasOperatorRankAtMost 6 τ →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  obtain ⟨hdec, hcone⟩ := qutritQuquartQuestion39_of_hankel_and_coHankel hhankel hcoHankel
  exact ⟨hdec, (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone⟩

theorem qutritQuquartQuestion39_irreducibleHankelAndCoHankel_reduction
    (hhankel : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let τ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
        IsPPT τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
        InSchmidtCone 2 (schurGraphDilate D τ))
    (hcoHankel : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let τ := partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
        IsPPT τ → HasOperatorRankAtMost 6 τ →
        InSchmidtCone 2 (schurGraphDilate D τ)) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  obtain ⟨hdec, hcone⟩ :=
    qutritQuquartQuestion39_of_irreducible_hankel_and_coHankel hhankel hcoHankel
  exact ⟨hdec, (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone⟩

theorem qutritQuquartQuestion39_lowMorseIrreducible_reduction
    (hhankel_low : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let F₅ := hankelEmbed24 * K₅
        let τ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
        IsPPT τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
        ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
          Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
          ∀ hJ₅ : (F₅ᴴ * partialTransposeB Q₀ * F₅).IsHermitian,
            (F₅ᴴ * partialTransposeB Q₀ * F₅) ≠ 0 →
            (F₅ᴴ * partialTransposeB Q₀ * F₅).trace = 0 →
            1 ≤ negEigCount hJ₅ → negEigCount hJ₅ ≤ 2 →
            ∃ w : Fin 5 → ℂ,
              HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F₅.mulVec w)) ∧
              (star (F₅.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₅.mulVec w)).re < 0)
    (hcoHankel_low : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let τ := partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
        IsPPT τ → ¬ HasOperatorRankAtMost 5 τ → HasOperatorRankAtMost 6 τ →
        ∀ (F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ) (L₆ : Matrix (Fin 6) (Fin 2 × Fin 4) ℂ),
          F₆ * F₆ᴴ = τ → L₆ * F₆ = 1 → τ * L₆ᴴ = F₆ →
          ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
            Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * hankelEmbed24 = 0 →
            ∀ hJ₆ : (F₆ᴴ * partialTransposeB Q₀ * F₆).IsHermitian,
              (F₆ᴴ * partialTransposeB Q₀ * F₆).trace = 0 →
              negEigCount hJ₆ ≤ 2 →
              ∃ w : Fin 6 → ℂ,
                HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F₆.mulVec w)) ∧
                (star (F₆.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₆.mulVec w)).re < 0) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  obtain ⟨hdec, hcone⟩ :=
    qutritQuquartQuestion39_of_irreducible_lowMorse_hankel_and_strictCoHankel_witness
      hhankel_low hcoHankel_low
  exact ⟨hdec, (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone⟩

theorem qutritQuquartQuestion39_denseLowMorse_reduction
    {U₅ : Set (Matrix (Fin 4) (Fin 5) ℂ)} (hU₅ : Dense U₅)
    (U₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ → Set (Matrix (Fin 4) (Fin 6) ℂ))
    (hU₆ : ∀ F₆, Dense (U₆ F₆))
    (hhankel_low : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      factorCouplingMatrix D hankelEmbed24 ∈ U₅ →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let F₅ := hankelEmbed24 * K₅
        let τ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
        IsPPT τ → ¬ IsSeparable τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
        ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
          Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
          ∀ hJ₅ : (F₅ᴴ * partialTransposeB Q₀ * F₅).IsHermitian,
            (F₅ᴴ * partialTransposeB Q₀ * F₅) ≠ 0 →
            (F₅ᴴ * partialTransposeB Q₀ * F₅).trace = 0 →
            1 ≤ negEigCount hJ₅ → negEigCount hJ₅ ≤ 2 →
            ∃ w : Fin 5 → ℂ,
              HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F₅.mulVec w)) ∧
              (star (F₅.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₅.mulVec w)).re < 0)
    (hcoHankel_low : ∀ (F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ)
      (L₆ : Matrix (Fin 6) (Fin 2 × Fin 4) ℂ),
      L₆ * F₆ = 1 → (F₆ * F₆ᴴ) * L₆ᴴ = F₆ →
      IsPPT (F₆ * F₆ᴴ) →
      (∃ K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ,
        K₅ * K₅_inv = 1 ∧ K₅_inv * K₅ = 1 ∧
        F₆ * F₆ᴴ = partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)) →
      ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
        factorCouplingMatrix D F₆ ∈ U₆ F₆ →
        ∀ (K₆ K₆_inv : Matrix (Fin 6) (Fin 6) ℂ),
          K₆ * K₆_inv = 1 → K₆_inv * K₆ = 1 →
          let F'₆ := F₆ * K₆
          let τ := F₆ * (K₆ * K₆ᴴ) * F₆ᴴ
          IsPPT τ → ¬ IsSeparable τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
          ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
            Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
            ∀ hJ₆ : (F'₆ᴴ * partialTransposeB Q₀ * F'₆).IsHermitian,
              (F'₆ᴴ * partialTransposeB Q₀ * F'₆) ≠ 0 →
              (F'₆ᴴ * partialTransposeB Q₀ * F'₆).trace = 0 →
              1 ≤ negEigCount hJ₆ → negEigCount hJ₆ ≤ 2 →
              ∃ w : Fin 6 → ℂ,
                HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F'₆.mulVec w)) ∧
                (star (F'₆.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F'₆.mulVec w)).re < 0) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  obtain ⟨hdec, hcone⟩ :=
    qutritQuquartQuestion39_of_dense_lowMorse_hankel_and_strictCoHankel
      hU₅ U₆ hU₆ hhankel_low hcoHankel_low
  exact ⟨hdec, (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone⟩

theorem qutritQuquartQuestion39_aliceKernelDualCone_reduction
    (hdual : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (C : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      InAliceKernelDualCone D C →
      ∃ P Q : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        P.PosSemidef ∧ Q.PosSemidef ∧ C = P + partialTransposeB Q) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  obtain ⟨hdec, hcone⟩ := qutritQuquartQuestion39_of_aliceKernelDualCone_decomposable hdual
  exact ⟨hdec, (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone⟩

theorem qutritQuquartQuestion39_offDiagBlockCommonKernel_reduction
    (hkern : ∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ →
      (∀ (u : Fin 3 → ℂ) (w : Fin 4 → ℂ), u ≠ 0 → w ≠ 0 → ρ.mulVec (vecTensor u w) ≠ 0) →
      ∃ (u v : Fin 3 → ℂ) (w : Fin 4 → ℂ),
        (∀ a b : ℂ, a • u + b • v = 0 → a = 0 ∧ b = 0) ∧
        w ≠ 0 ∧
        (offDiagBlock ρ u v).mulVec w = 0 ∧
        (offDiagBlock ρ v u).mulVec w = 0) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  obtain ⟨hdec, hcone⟩ := qutritQuquartQuestion39_of_forall_offDiagBlock_common_kernel hkern
  exact ⟨hdec, (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone⟩

theorem qutritQuquartQuestion39_pptCompatibleSchur_reduction
    (hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → IsPPTCompatSchurCoupling D τ →
      ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ →
      ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    QutritQuquartTwoPositiveMapsDecomposable ∧ ¬ QutritQuquartPPTSchmidtNumberThree := by
  have hcone : ∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ, IsPPT ρ → InSchmidtCone 2 ρ :=
    inSchmidtCone_two_fin3_fin4_of_forall_isPPTCompat_twoByFour_schurGraphDilate hall
  have hno : ¬ QutritQuquartPPTSchmidtNumberThree :=
    (not_exists_densityState_isPPT_not_inSchmidtCone_iff 2).mpr hcone
  exact ⟨qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3.mpr hno, hno⟩

end TruthMines.QuquartPPTSchmidtNumber
