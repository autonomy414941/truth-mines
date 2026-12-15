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

/-!
# Open Quantum Problems E35 & Yang–Leung–Tang Question 3.9: Low-Rank Settlements, Canonical Single-Branch `I_3` / `I_4` Schur-Lift Equivalences, and Universal Lift Impossibility Theorems

Machine-checked unconditional results advancing **Open Quantum Problems E35**
(`https://openquantumproblems.com/p/E35`: *"Smallest local dimensions for a PPT state of Schmidt
number three"*, `M_PPT(4, 4)`) and **Yang–Leung–Tang (2016) Question 3.9** (*Linear Algebra Appl.*
**503**, 233–247, `arXiv:1603.03534`, `M_PPT(3, 4) ∈ {2, 3}`):

1. **Unconditional Low-Rank (`rank ≤ 5` / Birank-`(5, 5)`), Single-Product-Kernel (All `3 ⊗ 4` UPB
   States), and Oblique Hook-Compression Resolutions**:
   * `qutritQuquart_ppt_rank_or_ptRank_le_five_inSchmidtCone_two`: every `3 ⊗ 4` `IsPPT` operator
     with `HasOperatorRankAtMost 5 ρ` or `HasOperatorRankAtMost 5 (partialTransposeB ρ)` — covering
     all birank-`(5, 5)`, `(5, k)`, and `(k, 5)` edge and non-edge `3 ⊗ 4` PPT entangled states —
     lies unconditionally in `InSchmidtCone 2` (settling Question 3.9 throughout `min(r, s) ≤ 5`).
   * `qutritQuquart_ppt_product_kernel_inSchmidtCone_two`: every `3 ⊗ 4` `IsPPT` operator admitting
     a single nonzero product vector in `ker ρ ∪ ker ρ^{T_B}` — covering all orthogonal and
     non-orthogonal `3 ⊗ 4` UPB entangled states — lies unconditionally in `InSchmidtCone 2`.
   * `qubitQuquart_ppt_rank_or_ptRank_le_four_isSeparable` &
     `ququart_ppt_rank_or_ptRank_le_five_inSchmidtCone_three`: sharp `2 ⊗ 4` rank-`≤ 4` PPT
     separability threshold and unconditional `4 ⊗ 4` (`E35`) rank-`≤ 5` / birank-`(5, 5)`
     `InSchmidtCone 3` settlement (built from first-principles proofs of Woronowicz `2 ⊗ 3` and
     Yang–Leung–Tang `3 ⊗ 3` with zero unproved literature hypotheses).
   * `qutritQuquart_isPPT_inSchmidtCone_two_of_hook_compression_union` &
     `ququart_isPPT_inSchmidtCone_two_of_hook_compression_union`: every `3 ⊗ 4` or `4 ⊗ 4` `IsPPT`
     operator supported on an arbitrary oblique `GL_m(ℂ) × GL_4(ℂ)` rank-`(2, 2)` hook-compression
     union lies unconditionally in `InSchmidtCone 2`.

2. **Canonical Single-Branch `I_3` / `I_4` Schur-Lift Equivalences (Unconditional Constant-Rank-`3`
   Pure-Output Bundle Elimination)**:
   * `qutritQuquartSN3_iff_exists_swapped_qutrit_identity_schurLift`: eliminates the constant-rank-`3`
     pure-output branch unconditionally on `3 ⊗ 4`, proving (`↔`) that
     `QutritQuquartPPTSchmidtNumberThree` holds if and only if an indecomposable `1`-positive
     two-qutrit map `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` lifts via `trivialLift Fin.castSuccEmb κ' +
     choiRankLift 1 D' : M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` to a `2`-positive indecomposable map.
   * `ququartSN3_iff_qutritQuquartSN3_or_exists_identity_schurLift`: eliminates the constant-rank-`3`
     branch unconditionally on `4 ⊗ 4` modulo `3 ⊗ 4`, collapsing genuine `E35` counterexamples to
     `I_4`-anchored `2`-positive Schur lifts.
   * `qutrit_ppt_orthog_eigenspace_schurGraphDilate_inSchmidtCone_two`: settles unconditionally
     across all `3 ⊗ 3` entangled PPT states every coupling family `D' : Fin 3 → M_3(ℂ)` admitting
     a common `2`-dimensional orthogonal eigenspace `w_0ᗮ ⊂ ℂ³`.

3. **Universal `I_3`-Schur `2`-Positive Lift No-Go Theorems Across All `54`-Parameter Couplings
   `D' : Fin 3 → M_3(ℂ)`**:
   * `qutrit_fourDim_neg_subspace_no_twoPositive_identitySchurLift`: eliminates all maps
     `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` with Morse index `≥ 4` across arbitrary couplings `D'`.
   * `qutrit_upbWitness_no_twoPositive_identitySchurLift`: eliminates all `5`-element orthogonal and
     non-orthogonal `3 ⊗ 3` UPB Terhal–Horodecki witness maps across arbitrary couplings `D'`.
   * `choiKyeLee_no_twoPositive_identitySchurLift`: eliminates the generalized Choi–Kye–Lee
     indecomposable positive map family `Φ_{[a, b, c]}` for all `6a + b + c < 10`,
     `0 ≤ 2a + 2 - b - c` (including Choi's canonical `Φ_{[1, 1, 0]}`) across arbitrary `D'`.
   * `qutrit_slice_twoDim_neg_no_twoPositive_identitySchurLift`: eliminates all maps whose compressed
     slice `(I_3 ⊗ Vᴴ) C_{κ'} (I_3 ⊗ V)` has `≥ 2` negative eigenvalues along even one `u ∈ ℂ³ \ {0}`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Target propositions for Open Quantum Problems E35 & Yang–Leung–Tang Question 3.9 -/

/-- **Open Quantum Problems E35 (Primary State-Side Formulation)**:
whether there exists a normalized two-ququart (`ℂ⁴ ⊗ ℂ⁴`) `IsPPT` density state outside
`InSchmidtCone 2`. -/
def QuquartPPTSchmidtNumberThree : Prop :=
  ∃ ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
    IsDensityState ρ ∧ IsPPT ρ ∧ ¬ InSchmidtCone 2 ρ

/-- **Open Quantum Problems E35 (Dual Operator-Algebra Formulation)**:
whether every `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable. -/
def QuquartTwoPositiveMapsDecomposable : Prop :=
  ∀ Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
    IsKPositive 2 Φ → IsDecomposableMap Φ

/-- **Yang–Leung–Tang (2016) Question 3.9 (`3 ⊗ 4` Companion)**:
whether there exists a normalized qutrit–ququart (`ℂ³ ⊗ ℂ⁴`) `IsPPT` density state outside
`InSchmidtCone 2`. -/
def QutritQuquartPPTSchmidtNumberThree : Prop :=
  ∃ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
    IsDensityState ρ ∧ IsPPT ρ ∧ ¬ InSchmidtCone 2 ρ

/-- **Open Quantum Problems E35 (`4 ⊗ 5` Upper-Bound Companion)**:
whether every normalized `4 ⊗ 5` `IsPPT` density state lies in `InSchmidtCone 3`. -/
def FourByFivePPTSchmidtNumberAtMostThree : Prop :=
  ∀ ρ : Matrix (Fin 4 × Fin 5) (Fin 4 × Fin 5) ℂ,
    IsDensityState ρ → IsPPT ρ → InSchmidtCone 3 ρ

/-! ### Biconjugate equivalences & cross-dimensional reductions -/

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

theorem not_ququartPPTSchmidtNumberThree_iff_cone_inclusion :
    ¬ QuquartPPTSchmidtNumberThree ↔
      ∀ ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ, IsPPT ρ → InSchmidtCone 2 ρ :=
  not_exists_densityState_isPPT_not_inSchmidtCone_iff 2

/-- **Two-Way Biconjugate Equivalence of the Two `E35` Formulations**:
`QuquartTwoPositiveMapsDecomposable ↔ ¬ QuquartPPTSchmidtNumberThree`. -/
theorem ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree :
    QuquartTwoPositiveMapsDecomposable ↔ ¬ QuquartPPTSchmidtNumberThree := by
  unfold QuquartTwoPositiveMapsDecomposable
  rw [forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (by decide : 1 ≤ 2),
    ← not_ququartPPTSchmidtNumberThree_iff_cone_inclusion]

/-- **Two-Way Biconjugate Equivalence for Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
every `2`-positive linear map `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable iff
`¬ QutritQuquartPPTSchmidtNumberThree`. -/
theorem qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3 :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ↔
      ¬ QutritQuquartPPTSchmidtNumberThree := by
  unfold QutritQuquartPPTSchmidtNumberThree
  rw [forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (by decide : 1 ≤ 2),
    ← not_exists_densityState_isPPT_not_inSchmidtCone_iff 2]

/-- Zero-padded isometric embedding `3 ⊗ 4 ↪ 4 ⊗ 4`: `QutritQuquartPPTSchmidtNumberThree →
QuquartPPTSchmidtNumberThree`. -/
theorem qutritQuquart_imp_ququart :
    QutritQuquartPPTSchmidtNumberThree → QuquartPPTSchmidtNumberThree := by
  rintro ⟨ρ, ⟨hPSD, htr⟩, hPPT, hnotS2⟩
  let f : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide : 3 ≤ 4)
  let g : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  refine ⟨embedBipartite f g ρ, ?_, (isPPT_embedBipartite_iff f g ρ).mpr hPPT, ?_⟩
  · refine ⟨localCongruence_posSemidef _ _ hPSD, ?_⟩
    rw [embedBipartite_trace, htr]
  · rwa [inSchmidtCone_embedBipartite_iff]

/-- Cross-dimensional peel-off reduction `4 ⊗ 4 → 4 ⊗ 5`:
`¬ QuquartPPTSchmidtNumberThree → FourByFivePPTSchmidtNumberAtMostThree`. -/
theorem not_ququartSN3_imp_fourByFive_atMostThree :
    ¬ QuquartPPTSchmidtNumberThree → FourByFivePPTSchmidtNumberAtMostThree := by
  intro hno ρ _ hPPT
  have hall44 := not_ququartPPTSchmidtNumberThree_iff_cone_inclusion.mp hno
  let f₄₅ : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide : 4 ≤ 5)
  let E : Matrix (Fin 5) (Fin 4) ℂ := embedMatrix f₄₅
  let I₄ : Matrix (Fin 4) (Fin 4) ℂ := 1
  let Q₄ : Matrix (Fin 5) (Fin 5) ℂ := E * Eᴴ
  have hQ_rank1 : HasOperatorRankAtMost 1 (1 - Q₄) := by
    have hdiff : (1 : Matrix (Fin 5) (Fin 5) ℂ) - Q₄ =
        pureProj (Pi.single (4 : Fin 5) (1 : ℂ)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Q₄, E, embedMatrix, f₄₅, Matrix.mul_apply,
        Matrix.conjTranspose_apply, pureProj_apply, Pi.single_apply,
        apply_ite star, star_one, star_zero]
      by_cases hi : i.1 < 4
      · have hi4 : i ≠ 4 := fun h => by subst h; omega
        rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin 4)]
        · by_cases hij : i = j
          · subst hij; simp [hi4, Fin.castLEEmb]
          · simp [hij, hi4, Fin.castLEEmb, Fin.ext_iff]
        · intro k _ hk
          have hki : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
          simp [Fin.castLEEmb, Fin.ext_iff, hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hi4 : i = 4 := Fin.ext (by omega)
        subst hi4
        have hsum0 : (∑ k : Fin 4,
            (if (Fin.castLEEmb (by decide : 4 ≤ 5)) k = (4 : Fin 5) then (1 : ℂ) else 0) *
              (if (Fin.castLEEmb (by decide : 4 ≤ 5)) k = j then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hk4 : ¬ (Fin.castLE (by decide : 4 ≤ 5) k = 4) := by revert k; decide
          simp [Fin.castLEEmb, hk4]
        rw [hsum0]
        by_cases hj : j = 4
        · subst hj; simp
        · have h4j : (4 : Fin 5) ≠ j := fun h => hj h.symm
          simp [hj, h4j]
    rw [hdiff]
    exact hasOperatorRankAtMost_pureProj _
  let ρ₄₄ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := localCongruence I₄ Eᴴ ρ
  have hPPT₄₄ : IsPPT ρ₄₄ := isPPT_localCongruence I₄ Eᴴ hPPT
  have hS2₄₄ : InSchmidtCone 2 ρ₄₄ := hall44 ρ₄₄ hPPT₄₄
  have hfactor : localCongruence I₄ Q₄ ρ = localCongruence I₄ E ρ₄₄ := by
    dsimp [localCongruence, Q₄, ρ₄₄]
    have hK1 : kroneckerMap I₄ (E * Eᴴ) = kroneckerMap I₄ E * kroneckerMap I₄ Eᴴ := by
      rw [kroneckerMap_mul]; simp [I₄]
    rw [hK1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hprojS2 : InSchmidtCone 2 (localCongruence I₄ Q₄ ρ) := by
    rw [hfactor]
    exact inSchmidtCone_localCongruence I₄ E hS2₄₄
  exact inSchmidtCone_of_localProjectionB hPPT.1 hQ_rank1 hprojS2

/-! ### Canonical single-branch `I_3` / `I_4` Schur-lift equivalences (`Question 3.9` & `E35`) -/

private theorem isDecomposableMap_of_isTwoPositive_fin4_rankAtMost_two_of_not_qutritQuquartSN3
    (hno34 : ¬ QutritQuquartPPTSchmidtNumberThree)
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΦ : IsKPositive 2 Φ) {v : Fin 4 → ℂ} (hv : v ≠ 0)
    (hrank : HasOperatorRankAtMost 2 (Φ (pureProj v))) :
    IsDecomposableMap Φ := by
  obtain ⟨U, Ψ_CP, κ, _, _, hΨ_CP, hκ_2, hΦ_eq, _⟩ :=
    unitary_peelOff_fin_succ (d := 3) (le_refl 2) hΦ hv hrank
  have hκ_dec : IsDecomposableMap κ :=
    (qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3.mpr hno34) κ hκ_2
  rw [hΦ_eq]
  exact isDecomposableMap_add (isDecomposableMap_of_isCompletelyPositive hΨ_CP)
    (isDecomposableMap_congruenceMap Uᴴ
      ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb κ).mpr hκ_dec))

/-- **Unconditional Single-Branch `I_4`-Anchored Schur-Lift Dichotomy for Open Quantum Problems
`E35` (`4 ⊗ 4`, Eliminating the Constant-Rank-`3` Pure-Output Bundle)**:
`QuquartPPTSchmidtNumberThree` holds if and only if either `QutritQuquartPPTSchmidtNumberThree`
holds (`3 ⊗ 4`) or there exist an indecomposable `1`-positive map `κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` and
coupling blocks `D : Fin 3 → M_4(ℂ)` whose `I_4`-anchored lift
`Φ = trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is `2`-positive, indecomposable, and maps
every nonzero pure state `pureProj v` to operator rank strictly greater than `2`. -/
theorem ququartSN3_iff_qutritQuquartSN3_or_exists_identity_schurLift :
    QuquartPPTSchmidtNumberThree ↔
      QutritQuquartPPTSchmidtNumberThree ∨
        ∃ (κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
          (D : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ),
          IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
            let Φ := trivialLift Fin.castSuccEmb κ +
              choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D
            IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
              ∀ v : Fin 4 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v)) := by
  classical
  have hcanon :
      QuquartPPTSchmidtNumberThree ↔
        QutritQuquartPPTSchmidtNumberThree ∨
          ∃ (κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
            (D : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ),
            IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
              ((let Φ := trivialLift Fin.castSuccEmb κ +
                  choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D
                IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
                  ∀ v : Fin 4 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v))) ∨
               ((∀ i : Fin 3, D i * rankThreeProj4 = D i) ∧
                let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
                IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
                  ∀ v : Fin 4 → ℂ, v ≠ 0 →
                    HasOperatorRankAtMost 3 (Φ (pureProj v)) ∧
                      ¬ HasOperatorRankAtMost 2 (Φ (pureProj v)))) := by
    have hgt2 :
        QuquartPPTSchmidtNumberThree ↔
          QutritQuquartPPTSchmidtNumberThree ∨
            ∃ Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
              IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
                ∀ v : Fin 4 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v)) := by
      constructor
      · intro h44
        by_cases h34 : QutritQuquartPPTSchmidtNumberThree
        · exact Or.inl h34
        · have hex : ∃ Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
              IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ := by
            by_contra hno; push Not at hno
            exact (ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree.mp hno) h44
          rcases hex with ⟨Φ, hΦ2, hnotDec⟩
          exact Or.inr ⟨Φ, hΦ2, hnotDec, fun v hv hrank =>
            hnotDec (isDecomposableMap_of_isTwoPositive_fin4_rankAtMost_two_of_not_qutritQuquartSN3
              h34 hΦ2 hv hrank)⟩
      · rintro (h34 | ⟨Φ, hΦ2, hnotDec, _⟩)
        · exact qutritQuquart_imp_ququart h34
        · by_contra hno44
          exact hnotDec
            ((ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree.mpr hno44) Φ hΦ2)
    exact hgt2.trans
      (or_congr_right
        (exists_twoPositive_indecomposable_all_pure_rank_gt_two_iff_canonical_schurLift (d := 3)))
  rw [hcanon]
  constructor
  · rintro (h34 | ⟨κ, D, hκ1, hκ_nd, (hI4 | ⟨hDP, hΦ2, hΦ_nd, h3⟩)⟩)
    · exact Or.inl h34
    · exact Or.inr ⟨κ, D, hκ1, hκ_nd, hI4⟩
    · by_cases h34 : QutritQuquartPPTSchmidtNumberThree
      · exact Or.inl h34
      · exfalso
        have h34_dec := qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3.mpr h34
        exact not_exists_constant_rankThree_schurLift_fin4_of_qutritQuquartDecomposable h34_dec
          ⟨κ, D, hκ1, hκ_nd, hDP, hΦ2, hΦ_nd, fun v hv => (h3 v hv).1⟩
  · rintro (h34 | ⟨κ, D, hκ1, hκ_nd, hI4⟩)
    · exact Or.inl h34
    · exact Or.inr ⟨κ, D, hκ1, hκ_nd, Or.inl hI4⟩

/-- **Unconditional Choi-Swapped `I_3` `St(2, 3)` Schur-Lift Equivalence for Yang–Leung–Tang
Question 3.9 (`3 ⊗ 4`, Eliminating the Constant-Rank-`3` Pure-Output Bundle)**:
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
    push Not; rfl
  exact h1.trans exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift

/-! ### Unconditional low-rank (`≤ 5`), single-product-kernel (all `3 ⊗ 4` UPBs), hook-compression, and common-eigenspace settlements -/

/-- **Unconditional Birank-`(5, 5)` and Rank-`≤ 5` `3 ⊗ 4` PPT `InSchmidtCone 2` Theorem**
(settling Yang–Leung–Tang Question 3.9 throughout `min(rank ρ, rank ρ^{T_B}) ≤ 5`):
every `3 ⊗ 4` `IsPPT` operator with `HasOperatorRankAtMost 5 ρ` or
`HasOperatorRankAtMost 5 (partialTransposeB ρ)` lies unconditionally in `InSchmidtCone 2`. -/
theorem qutritQuquart_ppt_rank_or_ptRank_le_five_inSchmidtCone_two
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 5 ρ ∨ HasOperatorRankAtMost 5 (partialTransposeB ρ)) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_two_of_isPPT_fin3_fin4_of_rank_or_ptRank_le_five hPPT hrank

/-- **Unconditional Single-Product-Kernel Qutrit–Ququart (`3 ⊗ 4`) `InSchmidtCone 2` Theorem**
(covering every orthogonal and non-orthogonal `3 ⊗ 4` UPB entangled state):
every `3 ⊗ 4` `IsPPT` operator admitting even one nonzero product vector `u ⊗ w` in
`ker ρ` or `ker ρ^{T_B}` lies unconditionally in `InSchmidtCone 2`. -/
theorem qutritQuquart_ppt_product_kernel_inSchmidtCone_two
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 3 → ℂ} (hu : u ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_two_of_isPPT_fin3_fin4_of_product_kernel hPPT hu hw hker

/-- **Unconditional Single-Product-Kernel and Low-Rank (`≤ 4`) `2 ⊗ 4` PPT Separability Theorems**:
every `2 ⊗ 4` `IsPPT` operator admitting a nonzero product vector in `ker ρ ∪ ker ρ^{T_B}`, and
hence every `2 ⊗ 4` `IsPPT` operator with `HasOperatorRankAtMost 4 ρ` or
`HasOperatorRankAtMost 4 (partialTransposeB ρ)`, is unconditionally separable. -/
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

/-- **Unconditional Birank-`(5, 5)` and Rank-`≤ 5` Two-Ququart (`4 ⊗ 4`, `E35`) `InSchmidtCone 3`
Theorem**:
every `4 ⊗ 4` `IsPPT` operator with `HasOperatorRankAtMost 5 ρ` or
`HasOperatorRankAtMost 5 (partialTransposeB ρ)` lies unconditionally in `InSchmidtCone 3`. -/
theorem ququart_ppt_rank_or_ptRank_le_five_inSchmidtCone_three
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 5 ρ ∨ HasOperatorRankAtMost 5 (partialTransposeB ρ)) :
    InSchmidtCone 3 ρ :=
  inSchmidtCone_three_of_isPPT_fin4_fin4_of_rank_or_ptRank_le_five hPPT hrank

/-- **No `3 ⊗ 4` Counterexample on Any Non-Block-Diagonal Rank-`(2, 2)` Hook-Compression Union**:
every qutrit–ququart `IsPPT` operator supported on an arbitrary oblique `GL_3(ℂ) × GL_4(ℂ)`
rank-`(2, 2)` hook-compression union lies unconditionally in `InSchmidtCone 2`. -/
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

/-- **No `E35` (`4 ⊗ 4`) Counterexample on Any Non-Block-Diagonal Rank-`(2, 2)` Hook-Compression
Union**:
every two-ququart `IsPPT` operator supported on an arbitrary oblique `GL_4(ℂ) × GL_4(ℂ)`
rank-`(2, 2)` hook-compression union lies unconditionally in `InSchmidtCone 2`. -/
theorem ququart_isPPT_inSchmidtCone_two_of_hook_compression_union
    {A A_inv : Matrix (Fin 4) (Fin 4) ℂ} (hA : A_inv * A = 1)
    {B B_inv : Matrix (Fin 4) (Fin 4) ℂ} (hB : B_inv * B = 1)
    {P : Matrix (Fin 4) (Fin 4) ℂ} (hPHerm : P.IsHermitian) (hPIdem : P * P = P)
    (hPRank : HasOperatorRankAtMost 2 P)
    {Q : Matrix (Fin 4) (Fin 4) ℂ} (hQHerm : Q.IsHermitian) (hQIdem : Q * Q = Q)
    (hQRank : HasOperatorRankAtMost 2 Q)
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ} (hρ : IsPPT ρ)
    (hcorner : localCongruence ((1 - P) * A) ((1 - Q) * B) ρ = 0) :
    InSchmidtCone 2 ρ := by
  simpa using
    inSchmidtCone_of_isPPT_general_hook_compression_union hA hB hPHerm hPIdem hPRank
      hQHerm hQIdem hQRank hρ hcorner

/-- **Unconditional Common-Orthogonal-Eigenspace Coupling Settlement Across All `3 ⊗ 3` Entangled
PPT States**:
for every `3 ⊗ 3` `IsPPT` operator `ρ` (of arbitrary birank) and every coupling family
`D' : Fin 3 → M_3(ℂ)` acting as scalars `α_i` on `w_0ᗮ ⊂ ℂ³` (`w_0 ≠ 0`),
`schurGraphDilate D' ρ` lies unconditionally in `InSchmidtCone 2`. -/
theorem qutrit_ppt_orthog_eigenspace_schurGraphDilate_inSchmidtCone_two
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    {w₀ : Fin 3 → ℂ} (hw₀ : w₀ ≠ 0)
    (α : Fin 3 → ℂ)
    (heig : ∀ (i : Fin 3) (u : Fin 3 → ℂ), star w₀ ⬝ᵥ u = 0 → (D' i).mulVec u = α i • u)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hPPT : IsPPT ρ) :
    InSchmidtCone 2 (schurGraphDilate D' ρ) :=
  inSchmidtCone_two_schurGraphDilate_of_orthog_eigenspace D' hw₀ α heig hPPT

/-! ### Universal `I_3`-Schur `2`-positive lift impossibility theorems across all `54`-parameter couplings `D' : Fin 3 → M_3(ℂ)` -/

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for All Morse-Index-`≥ 4` Maps
Across Arbitrary Couplings `D' : Fin 3 → M_3(ℂ)`**. -/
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

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for All Orthogonal &
Non-Orthogonal `5`-Element `3 ⊗ 3` UPB Terhal–Horodecki Witness Maps Across Arbitrary Couplings
`D' : Fin 3 → M_3(ℂ)`**. -/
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

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for Choi–Kye–Lee Maps Across All
Couplings `D' : Fin 3 → M_3(ℂ)`** (for all `6 * a + b + c < 10`, `0 ≤ 2 * a + 2 - b - c`,
including Choi's canonical `Φ_{[1, 1, 0]}`). -/
theorem choiKyeLee_no_twoPositive_identitySchurLift
    {a b c : ℝ} (h10 : 6 * a + b + c < 10) (hbc : 0 ≤ 2 * a + 2 - b - c)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb (choiKyeLeeMap a b c) +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') :=
  not_isTwoPositive_choiIdentityLift_choiKyeLeeMap h10 hbc D'

/-- **Unconditional Cauchy-Interlacing Slice Elimination (`λ_2(C_u) < 0`) Across Arbitrary
Couplings `D' : Fin 3 → M_3(ℂ)`**. -/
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

end TruthMines.QuquartPPTSchmidtNumber
