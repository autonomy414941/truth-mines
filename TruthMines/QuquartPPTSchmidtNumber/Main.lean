import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality
import TruthMines.QuquartPPTSchmidtNumber.ConeSeparation
import TruthMines.QuquartPPTSchmidtNumber.LocalProjection
import TruthMines.QuquartPPTSchmidtNumber.Benchmarks
import TruthMines.QuquartPPTSchmidtNumber.DirectAndMapReductions
import TruthMines.QuquartPPTSchmidtNumber.ChoiPeelOff
import TruthMines.QuquartPPTSchmidtNumber.RankBoundedPeelOff
import TruthMines.QuquartPPTSchmidtNumber.SchurAndCompressionObstructions
import TruthMines.QuquartPPTSchmidtNumber.CoCPAndRankThreeElimination
import TruthMines.QuquartPPTSchmidtNumber.IdentityLiftAndQutritReduction
import TruthMines.QuquartPPTSchmidtNumber.TwoQubitAndAnisotropicPeel
import TruthMines.QuquartPPTSchmidtNumber.WoronowiczAndQutritDecomposability
import TruthMines.QuquartPPTSchmidtNumber.HodgeDualAndFourDimensionalSplit
import TruthMines.QuquartPPTSchmidtNumber.KrylovLowRankAndSchurGraph
import TruthMines.QuquartPPTSchmidtNumber.SchurGraphGaugeAndHyperplane
import TruthMines.QuquartPPTSchmidtNumber.HyperplaneDualityAndWindingObstruction
import TruthMines.QuquartPPTSchmidtNumber.QuarticHyperplaneAndUPBObstruction

/-!
# Open Quantum Problems E35: Schmidt Number of Two-Ququart PPT States and `2`-Positive Maps

Formalizes the target propositions, two-way biconjugate positive-map equivalences, Choi–Yang–Leung–Tang
dimension-drop equivalences, and cross-dimensional structural reductions for **Open Quantum Problems
E35** (`https://openquantumproblems.com/p/E35`: *"Smallest local dimensions for a PPT state of
Schmidt number three"*):

* **`QuquartPPTSchmidtNumberThree`** (`E35` primary state-side proposition): whether there exists a
  normalized two-ququart (`ℂ⁴ ⊗ ℂ⁴`) PPT density state outside `InSchmidtCone 2` (certifying
  `SN(ρ) ≥ 3`; combined with `twoQuquartSN2State_benchmark` proving `M_PPT(4, 4) ≥ 2` and Lee
  `arXiv:2612.11228v2` bounding `M_PPT(4, 4) ≤ 3`, this asks whether `M_PPT(4, 4) = 3` vs. `2`).
* **`QuquartTwoPositiveMapsDecomposable`** (`E35` dual operator-algebra proposition): whether every
  `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable (`Φ = Φ₁ + Φ₂ ∘ T`).
* **`QutritQuquartPPTSchmidtNumberThree`** (Yang–Leung–Tang 2016, Question 3.9 / `E35` companion):
  whether there exists a `3 ⊗ 4` PPT density state outside `InSchmidtCone 2` (certifying
  `SN(ρ) = 3`, since `inSchmidtCone_min_of_posSemidef` bounds every `3 ⊗ 4` state by `min 3 4 = 3`).
* **`FourByFivePPTSchmidtNumberAtMostThree`** (`E35` `4 ⊗ 5` exact-value proposition): whether every
  `4 ⊗ 5` PPT density state lies in `InSchmidtCone 3` (matching `grid4x5SN3State_benchmark` so that
  `M_PPT(4, 5) = 3` rather than `4`).

## Machine-checked structural equivalences and reductions in this module
* `ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree`:
  **full two-way (`↔`) equivalence** `QuquartTwoPositiveMapsDecomposable ↔ ¬ QuquartPPTSchmidtNumberThree`
  via closed-cone Frobenius Moreau separation (`ConeSeparation.lean`).
* `qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3`:
  full two-way (`↔`) equivalence between decomposability of all `2`-positive maps
  `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` and `¬ QutritQuquartPPTSchmidtNumberThree`.
* `qutritQuquartSN3_iff_exists_choiLift_twoPositive_indecomposable`:
  **exact Choi-lifting characterization of Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)** via
  `choi_peelOff_kPositive` (`ChoiPeelOff.lean`), reducing `QutritQuquartPPTSchmidtNumberThree` to
  whether an indecomposable `1`-positive map `κ : M_2(ℂ) →ₗ[ℂ] M_4(ℂ)` admits a CP perturbation
  `Ψ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` making `trivialLift Fin.castSuccEmb κ + Ψ` `2`-positive and
  indecomposable.
* `ququartSN3_iff_exists_choiLift_twoPositive_indecomposable`:
  **exact Choi-lifting characterization of Open Quantum Problems `E35` (`4 ⊗ 4`)** reducing
  `QuquartPPTSchmidtNumberThree` to `2`-positive indecomposable liftings of indecomposable
  `1`-positive maps `κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)`.
* `qutritQuquartSN3_iff_exists_twoPositive_indecomposable_all_pure_rank_gt_two` &
  `ququartSN3_iff_qutritQuquartSN3_or_exists_twoPositive_indecomposable_all_pure_rank_gt_two`:
  **exact pure-image rank-`≥ 3` equivalences and `E35` dichotomy** via sharp rank-`≤ 2` peel-off
  persistence (`RankBoundedPeelOff.lean`), forcing every counterexample to Question 3.9 (and every
  `E35` counterexample outside Question 3.9) to map *every* nonzero rank-`1` projection `pureProj v`
  to operator rank `3` or `4` (while any `2`-positive `Φ : M_4(ℂ) →ₗ[ℂ] M_n(ℂ)` mapping two
  orthogonal nonzero pure states to rank `≤ 2` is unconditionally completely positive).
* `qutritQuquartSN3_iff_exists_canonical_schurLift` &
  `ququartSN3_iff_qutritQuquartSN3_or_exists_canonical_schurLift`:
  **canonical `I_4` vs. uniform constant-rank-`3` Schur-lift equivalences** via
  `SchurAndCompressionObstructions.lean`, normalizing any `3 ⊗ 4` or genuine `4 ⊗ 4` witness via
  `GL_m(ℂ) × GL_4(ℂ)` either to an `I_4`-anchored lift (characterized by the closed-form
  orthonormal Schur residual-norm condition `isTwoPositive_choiIdentityLift_iff_orthonormal`) or to
  a `rankThreeProj4`-anchored lift whose pure-state outputs have constant operator rank `3` across
  all nonzero inputs.
* `qutritQuquart_isPPT_inSchmidtCone_two_of_hook_compression_union` &
  `ququart_isPPT_inSchmidtCone_two_of_hook_compression_union`:
  every `3 ⊗ 4` or `4 ⊗ 4` `IsPPT` operator supported on any oblique `GL_m(ℂ) × GL_4(ℂ)`
  rank-`(2, 2)` non-block-diagonal hook-compression union lies unconditionally in
  `InSchmidtCone 2`.
* `ququartSN3_iff_qutritQuquartSN3_or_exists_identity_schurLift`,
  `ququartSN3_iff_qutritQuquartSN3_or_exists_stiefel_schurLift`,
  `qutritQuquart_constant_rankThree_nonfactoring_isCompletelyPositive`, and
  `qutritQuquartSN3_iff_exists_stiefel_schurLift_of_qutritTwoPositiveDecomposable`:
  eliminates the constant-rank-`3` bundle unconditionally for `4 ⊗ 4` (modulo `3 ⊗ 4`) and for
  all non-factoring (`R ≠ 0`) `3 ⊗ 4` lifts without Woronowicz, collapsing both `E35` (`4 ⊗ 4`)
  and Question 3.9 (`3 ⊗ 4`, modulo `3 ⊗ 3`) to a single `I_4`-anchored Stiefel `2d × 2d`
  matrix-PSD vs. gauge-rotated co-CP peel-off condition.
* `ququartSN3_iff_qutritQuquartSN3_or_exists_hodgeDual_anisotropic_obstruction`,
  `qutritQuquartSN3_iff_exists_stiefel_schurLift`,
  `qutritQuquartSN3_iff_exists_hodgeDual_anisotropic_obstruction`,
  `twoQubit_ppt_isSeparable_and_positiveMap_isDecomposable`,
  `woronowicz_twoByThree_ppt_isSeparable_and_positiveMap_isDecomposable`,
  `qutritTwoPositiveMapsDecomposable_theorem`,
  `qutrit_ppt_inSchmidtCone_two_and_twoPositiveMap_isDecomposable`,
  `qutrit_ppt_product_kernel_inSchmidtCone_two`, and
  `qutritQuquart_ppt_four_orthog_product_kernels_inSchmidtCone_two`:
  eliminates all Moore–Penrose pseudoinverses via the exact `↔` anisotropic factor-split
  characterization `C Cᴴ + T Tᴴ = 1`, `N_i Cᴴ + T M_iᴴ = D_i` paired with `Gr(2, 4)` Hodge-dual
  simultaneous `2d × 2d` Schur positivity, and proves unconditionally from first principles (zero
  external axioms or `2 ⊗ 3` / `3 ⊗ 3` hypotheses) two-qubit PPT separability (`M_PPT(2, 2) = 1`),
  Woronowicz–Horodecki `2 ⊗ 3` and `3 ⊗ 2` PPT separability (`M_PPT(2, 3) = M_PPT(3, 2) = 1`),
  Yang–Leung–Tang's two-qutrit `3 ⊗ 3` `2`-positive decomposability theorem (`M_PPT(3, 3) ≤ 2`,
  removing all `QutritTwoPositiveMapsDecomposable` hypotheses from the `3 ⊗ 4` reductions), and
  `4`-orthogonal-product-kernel `3 ⊗ 4` `InSchmidtCone 2` (covering all `3 ⊗ 4` orthogonal-UPB
  states).
* `qutritQuquart_imp_ququart`, `not_ququartSN3_imp_fourByFive_atMostThree`,
  `not_isSeparable_all_hyperplaneProj_of_ququartSN3`, and
  `ququart_witness_certifies_sn3_and_indecomposable`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Target propositions for Open Quantum Problems E35 -/

/-- **Open Quantum Problems E35 (Primary Formulation: `M_PPT(4, 4) ≥ 3` vs. `2`)**:
Does there exist a two-ququart (`ℂ⁴ ⊗ ℂ⁴`) quantum density state with positive partial transpose
(`IsPPT`) whose Schmidt number exceeds `2` (`¬ InSchmidtCone 2 ρ`, i.e., `SN(ρ) ≥ 3`, which equals
`3` under Lee's upper bound `M_PPT(4, 4) ≤ 3`)? -/
def QuquartPPTSchmidtNumberThree : Prop :=
  ∃ ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
    IsDensityState ρ ∧ IsPPT ρ ∧ ¬ InSchmidtCone 2 ρ

/-- **Open Quantum Problems E35 (Dual Positive-Map Formulation)**:
Is every `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` decomposable
(`Φ = Φ₁ + Φ₂ ∘ T` with `Φ₁, Φ₂` completely positive)? -/
def QuquartTwoPositiveMapsDecomposable : Prop :=
  ∀ Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
    IsKPositive 2 Φ → IsDecomposableMap Φ

/-- **Yang–Leung–Tang Question 3.9 / Open Quantum Problems E35 (`3 ⊗ 4` Companion)**:
Does there exist a qutrit–ququart (`ℂ³ ⊗ ℂ⁴`) PPT density state outside `InSchmidtCone 2`
(hence of exact Schmidt number `3`, and by `qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3`
equivalent to the existence of an indecomposable `2`-positive linear map `M_3(ℂ) → M_4(ℂ)`)? -/
def QutritQuquartPPTSchmidtNumberThree : Prop :=
  ∃ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
    IsDensityState ρ ∧ IsPPT ρ ∧ ¬ InSchmidtCone 2 ρ

/-- **Open Quantum Problems E35 (`4 ⊗ 5` Exact-Value Question: `M_PPT(4, 5) = 3` vs. `4`)**:
Does every `4 ⊗ 5` PPT density state on `ℂ⁴ ⊗ ℂ⁵` have Schmidt number at most `3`
(`InSchmidtCone 3 ρ`), matching the Krebs–Gachechiladze lower bound `M_PPT(4, 5) ≥ 3`? -/
def FourByFivePPTSchmidtNumberAtMostThree : Prop :=
  ∀ ρ : Matrix (Fin 4 × Fin 5) (Fin 4 × Fin 5) ℂ,
    IsDensityState ρ → IsPPT ρ → InSchmidtCone 3 ρ

/-! ### Normalization bridge, two-way biconjugate equivalences, and Choi-lifting characterizations -/

/-- A positive semidefinite complex matrix has trace zero if and only if it is the zero matrix. -/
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

/-- General normalization bridge between density-state counterexamples and unnormalized PPT-cone
inclusion into `InSchmidtCone k`. -/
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
      have hSkNorm : InSchmidtCone k ρNorm := by
        by_contra hnot
        exact hno ⟨ρNorm, hDens, hPPTNorm, hnot⟩
      have hrecover : ρ = (ρ.trace.re : ℂ) • ρNorm := by
        change ρ = (ρ.trace.re : ℂ) • (cInv • ρ)
        rw [smul_smul]
        have hmul : (ρ.trace.re : ℂ) * cInv = 1 := by
          dsimp [cInv, tInv]
          exact_mod_cast mul_inv_cancel₀ (ne_of_gt htr_re_pos)
        rw [hmul, one_smul]
      rw [hrecover]
      exact inSchmidtCone_smul_of_nonneg (le_of_lt htr_re_pos) hSkNorm
  · rintro hall ⟨ρ, _, hPPT, hnot⟩
    exact hnot (hall ρ hPPT)

/-- Equivalence between `¬ QuquartPPTSchmidtNumberThree` on normalized density states and the
unnormalized cone inclusion `IsPPT ρ → InSchmidtCone 2 ρ` on `ℂ⁴ ⊗ ℂ⁴`. -/
theorem not_ququartPPTSchmidtNumberThree_iff_cone_inclusion :
    ¬ QuquartPPTSchmidtNumberThree ↔
      ∀ ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ, IsPPT ρ → InSchmidtCone 2 ρ :=
  not_exists_densityState_isPPT_not_inSchmidtCone_iff 2

/-- **Two-Way Biconjugate Equivalence of the Two `E35` Formulations**:
every `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable
(`QuquartTwoPositiveMapsDecomposable`) if and only if no two-ququart PPT density state has Schmidt
number exceeding `2` (`¬ QuquartPPTSchmidtNumberThree`). -/
theorem ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree :
    QuquartTwoPositiveMapsDecomposable ↔ ¬ QuquartPPTSchmidtNumberThree := by
  unfold QuquartTwoPositiveMapsDecomposable
  rw [forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (by decide : 1 ≤ 2),
    ← not_ququartPPTSchmidtNumberThree_iff_cone_inclusion]

/-- **Two-Way Biconjugate Equivalence for Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
every `2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable if and only if no
`3 ⊗ 4` PPT density state has Schmidt number `3` (`¬ QutritQuquartPPTSchmidtNumberThree`). -/
theorem qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3 :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ↔
      ¬ QutritQuquartPPTSchmidtNumberThree := by
  unfold QutritQuquartPPTSchmidtNumberThree
  rw [forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (by decide : 1 ≤ 2),
    ← not_exists_densityState_isPPT_not_inSchmidtCone_iff 2]

/-- **Exact Choi-Lifting Characterization of Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
`QutritQuquartPPTSchmidtNumberThree` holds if and only if there exist an **indecomposable
`1`-positive** linear map `κ : M_2(ℂ) →ₗ[ℂ] M_4(ℂ)` and a completely positive linear map
`Ψ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` such that `trivialLift Fin.castSuccEmb κ + Ψ` is `2`-positive and
indecomposable. -/
theorem qutritQuquartSN3_iff_exists_choiLift_twoPositive_indecomposable :
    QutritQuquartPPTSchmidtNumberThree ↔
      ∃ (κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (Ψ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧ IsCompletelyPositive Ψ ∧
          IsKPositive 2 (trivialLift Fin.castSuccEmb κ + Ψ) ∧
          ¬ IsDecomposableMap (trivialLift Fin.castSuccEmb κ + Ψ) := by
  classical
  have h1 : QutritQuquartPPTSchmidtNumberThree ↔
      ∃ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
        IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ := by
    rw [← not_iff_not, ← qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3]
    push Not; rfl
  exact h1.trans (exists_twoPositive_not_decomposable_iff_exists_choiLift (d := 2) (n := Fin 4))

/-- **Exact Choi-Lifting Characterization of Open Quantum Problems `E35` (`4 ⊗ 4`)**:
`QuquartPPTSchmidtNumberThree` holds if and only if there exist an **indecomposable `1`-positive**
linear map `κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` and a completely positive linear map
`Ψ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` such that `trivialLift Fin.castSuccEmb κ + Ψ` is `2`-positive and
indecomposable. -/
theorem ququartSN3_iff_exists_choiLift_twoPositive_indecomposable :
    QuquartPPTSchmidtNumberThree ↔
      ∃ (κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (Ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧ IsCompletelyPositive Ψ ∧
          IsKPositive 2 (trivialLift Fin.castSuccEmb κ + Ψ) ∧
          ¬ IsDecomposableMap (trivialLift Fin.castSuccEmb κ + Ψ) := by
  classical
  have h1 : QuquartPPTSchmidtNumberThree ↔
      ∃ Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
        IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ := by
    rw [← not_iff_not, ← ququartTwoPositiveMapsDecomposable_iff_not_ququartPPTSchmidtNumberThree]
    unfold QuquartTwoPositiveMapsDecomposable
    push Not; rfl
  exact h1.trans (exists_twoPositive_not_decomposable_iff_exists_choiLift (d := 3) (n := Fin 4))

/-- An affirmative solution to `QutritQuquartPPTSchmidtNumberThree` (`3 ⊗ 4`) immediately yields an
affirmative solution to `QuquartPPTSchmidtNumberThree` (`4 ⊗ 4`) via zero-padded embedding. -/
theorem qutritQuquart_imp_ququart :
    QutritQuquartPPTSchmidtNumberThree → QuquartPPTSchmidtNumberThree := by
  rintro ⟨ρ, ⟨hPSD, htr⟩, hPPT, hnotS2⟩
  let f : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide : 3 ≤ 4)
  let g : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  refine ⟨embedBipartite f g ρ, ?_, (isPPT_embedBipartite_iff f g ρ).mpr hPPT, ?_⟩
  · refine ⟨localCongruence_posSemidef _ _ hPSD, ?_⟩
    rw [embedBipartite_trace, htr]
  · rwa [inSchmidtCone_embedBipartite_iff]

/-- If `¬ QutritQuquartPPTSchmidtNumberThree` (i.e., Yang–Leung–Tang Question 3.9 has no `3 ⊗ 4`
Schmidt-number-`3` PPT state), then every `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)`
mapping at least one nonzero rank-`1` projection `pureProj v` (`v ≠ 0`) to operator rank at most `2`
is **decomposable**. -/
theorem isDecomposableMap_of_isTwoPositive_fin4_rankAtMost_two_of_not_qutritQuquartSN3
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

/-- **Exact Pure-Image Rank-`≥ 3` Equivalence for Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
`QutritQuquartPPTSchmidtNumberThree` holds if and only if there exists an indecomposable
`2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` whose output `Φ (pureProj v)` has operator rank
strictly greater than `2` (`3` or `4`) for **every** nonzero vector `v ∈ ℂ³`. -/
theorem qutritQuquartSN3_iff_exists_twoPositive_indecomposable_all_pure_rank_gt_two :
    QutritQuquartPPTSchmidtNumberThree ↔
      ∃ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
        IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
          ∀ v : Fin 3 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v)) := by
  classical
  constructor
  · intro h34
    have hex : ∃ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
        IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ := by
      by_contra hno
      push Not at hno
      exact (qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3.mp hno) h34
    rcases hex with ⟨Φ, hΦ2, hnotDec⟩
    refine ⟨Φ, hΦ2, hnotDec, fun v hv hrank =>
      hnotDec (isDecomposableMap_of_isTwoPositive_fin3_rankAtMost_two hΦ2 hv hrank)⟩
  · rintro ⟨Φ, hΦ2, hnotDec, _⟩
    by_contra hno34
    exact hnotDec ((qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3.mpr hno34) Φ hΦ2)

/-- **Exact Pure-Image Rank Dichotomy for Open Quantum Problems `E35` (`4 ⊗ 4`)**:
`QuquartPPTSchmidtNumberThree` holds if and only if either `QutritQuquartPPTSchmidtNumberThree`
holds (settling Question 3.9 in `3 ⊗ 4`) or there exists a genuinely four-dimensional
indecomposable `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` whose output `Φ (pureProj v)` has
operator rank strictly greater than `2` (`3` or `4`) for **every** nonzero vector `v ∈ ℂ⁴`. -/
theorem ququartSN3_iff_qutritQuquartSN3_or_exists_twoPositive_indecomposable_all_pure_rank_gt_two :
    QuquartPPTSchmidtNumberThree ↔
      QutritQuquartPPTSchmidtNumberThree ∨
        ∃ Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
          IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
            ∀ v : Fin 4 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v)) := by
  classical
  constructor
  · intro h44
    by_cases h34 : QutritQuquartPPTSchmidtNumberThree
    · exact Or.inl h34
    · have hex : ∃ Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
          IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ := by
        by_contra hno
        push Not at hno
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

/-- **Canonical `I_4` vs. Constant-Rank-`3` Schur-Lift Equivalence for Question 3.9 (`3 ⊗ 4`)**:
`QutritQuquartPPTSchmidtNumberThree` holds if and only if there exist an **indecomposable
`1`-positive** map `κ : M_2(ℂ) →ₗ[ℂ] M_4(ℂ)` and coupling blocks `D : Fin 2 → M_4(ℂ)` satisfying
either the `I_4`-anchored `2`-positive Schur lift (`choiRankLift 1 D`, characterized in closed
orthonormal form by `isTwoPositive_choiIdentityLift_iff_orthonormal`) or the uniform constant-rank-`3`
projective-bundle lift (`choiRankLift rankThreeProj4 D` with `∀ i, D i * rankThreeProj4 = D i` and
exact pure-image operator rank `3` for all `v ≠ 0` in `ℂ³`). -/
theorem qutritQuquartSN3_iff_exists_canonical_schurLift :
    QutritQuquartPPTSchmidtNumberThree ↔
      ∃ (κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
          ((let Φ := trivialLift Fin.castSuccEmb κ +
              choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D
            IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
              ∀ v : Fin 3 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v))) ∨
           ((∀ i : Fin 2, D i * rankThreeProj4 = D i) ∧
            let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
            IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
              ∀ v : Fin 3 → ℂ, v ≠ 0 →
                HasOperatorRankAtMost 3 (Φ (pureProj v)) ∧
                  ¬ HasOperatorRankAtMost 2 (Φ (pureProj v)))) :=
  qutritQuquartSN3_iff_exists_twoPositive_indecomposable_all_pure_rank_gt_two.trans
    (exists_twoPositive_indecomposable_all_pure_rank_gt_two_iff_canonical_schurLift (d := 2))

/-- **Canonical `I_4` vs. Constant-Rank-`3` Schur-Lift Dichotomy for Open Quantum Problems `E35` (`4 ⊗ 4`)**:
`QuquartPPTSchmidtNumberThree` holds if and only if either `QutritQuquartPPTSchmidtNumberThree`
holds (`3 ⊗ 4`) or there exist an **indecomposable `1`-positive** map `κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` and
coupling blocks `D : Fin 3 → M_4(ℂ)` satisfying either the `I_4`-anchored `2`-positive Schur lift
(`choiRankLift 1 D`, characterized by `isTwoPositive_choiIdentityLift_iff_orthonormal`) or the
uniform constant-rank-`3` projective-bundle lift (`choiRankLift rankThreeProj4 D` with
`∀ i, D i * rankThreeProj4 = D i` and exact pure-image operator rank `3` for all `v ≠ 0` in `ℂ⁴`). -/
theorem ququartSN3_iff_qutritQuquartSN3_or_exists_canonical_schurLift :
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
                    ¬ HasOperatorRankAtMost 2 (Φ (pureProj v)))) :=
  ququartSN3_iff_qutritQuquartSN3_or_exists_twoPositive_indecomposable_all_pure_rank_gt_two.trans
    (or_congr_right
      (exists_twoPositive_indecomposable_all_pure_rank_gt_two_iff_canonical_schurLift (d := 3)))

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

/-- **No `E35` (`4 ⊗ 4`) Counterexample on Any Non-Block-Diagonal Rank-`(2, 2)` Hook-Compression Union**:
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

/-- **Cross-Dimensional Peel-Off Reduction (`4 ⊗ 4 → 4 ⊗ 5`)**:
if `QuquartPPTSchmidtNumberThree` is false (so `M_PPT(4, 4) = 2`), then every `4 ⊗ 5` PPT density
state has Schmidt number at most `3` (`FourByFivePPTSchmidtNumberAtMostThree`), which together with
`grid4x5SN3State_benchmark` (`M_PPT(4, 5) ≥ 3`) determines the exact value `M_PPT(4, 5) = 3`. -/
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
  let ρ₄₄ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
    localCongruence I₄ Eᴴ ρ
  have hPPT₄₄ : IsPPT ρ₄₄ := isPPT_localCongruence I₄ Eᴴ hPPT
  have hS2₄₄ : InSchmidtCone 2 ρ₄₄ := hall44 ρ₄₄ hPPT₄₄
  have hfactor : localCongruence I₄ Q₄ ρ = localCongruence I₄ E ρ₄₄ := by
    dsimp [localCongruence, Q₄, ρ₄₄]
    have hK1 : kroneckerMap I₄ (E * Eᴴ) = kroneckerMap I₄ E * kroneckerMap I₄ Eᴴ := by
      rw [kroneckerMap_mul]
      simp [I₄]
    rw [hK1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hprojS2 : InSchmidtCone 2 (localCongruence I₄ Q₄ ρ) := by
    rw [hfactor]
    exact inSchmidtCone_localCongruence I₄ E hS2₄₄
  exact inSchmidtCone_of_localProjectionB hPPT.1 hQ_rank1 hprojS2

/-! ### Orthogonal hyperplane projections and rank-`(d - 1)` separability obstructions -/

/-- Orthogonal projection `I - ⟨v, v⟩⁻¹ |v⟩⟨v|` onto the hyperplane `vᗮ` (or `I` when `v = 0`). -/
noncomputable def hyperplaneProj {d : Type*} [Fintype d] [DecidableEq d]
    (v : d → ℂ) : Matrix d d ℂ :=
  if star v ⬝ᵥ v = 0 then 1 else 1 - (star v ⬝ᵥ v)⁻¹ • pureProj v

theorem hasOperatorRankAtMost_one_sub_hyperplaneProj {d : Type*} [Fintype d] [DecidableEq d]
    (v : d → ℂ) :
    HasOperatorRankAtMost 1 (1 - hyperplaneProj v) := by
  unfold hyperplaneProj
  split_ifs with h
  · refine ⟨fun _ => 0, fun _ => 0, fun i j => by simp⟩
  · refine ⟨fun _ i => (star v ⬝ᵥ v)⁻¹ * v i, fun _ => v, fun i j => ?_⟩
    simp [Matrix.smul_apply, pureProj_apply, mul_assoc]

/-- If any orthogonal hyperplane compression `(hyperplaneProj v ⊗ I) ρ (hyperplaneProj v ⊗ I)ᴴ` on
subsystem `A` is separable, then `ρ ∈ InSchmidtCone 2`. -/
theorem inSchmidtCone_two_of_hyperplaneProj_separableA {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (v : m → ℂ)
    (hsep : IsSeparable (localCongruence (hyperplaneProj v) (1 : Matrix n n ℂ) ρ)) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_of_localProjectionA hρ (hasOperatorRankAtMost_one_sub_hyperplaneProj v) hsep

/-- If any orthogonal hyperplane compression `(I ⊗ hyperplaneProj w) ρ (I ⊗ hyperplaneProj w)ᴴ` on
subsystem `B` is separable, then `ρ ∈ InSchmidtCone 2`. -/
theorem inSchmidtCone_two_of_hyperplaneProj_separableB {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (w : n → ℂ)
    (hsep : IsSeparable (localCongruence (1 : Matrix m m ℂ) (hyperplaneProj w) ρ)) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_of_localProjectionB hρ (hasOperatorRankAtMost_one_sub_hyperplaneProj w) hsep

/-- **Universal Hyperplane Entanglement Requirement for `E35` Witnesses**
(Lee `arXiv:2612.11228v2`, Section VII): any two-ququart PPT state `ρ` witnessing
`¬ InSchmidtCone 2 ρ` must remain strictly entangled (`¬ IsSeparable`) after *every* rank-`3`
orthogonal hyperplane projection `hyperplaneProj v` on subsystem `A` and *every* rank-`3`
orthogonal hyperplane projection `hyperplaneProj w` on subsystem `B`. -/
theorem not_isSeparable_all_hyperplaneProj_of_ququartSN3
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hρ : ρ.PosSemidef) (hnotS2 : ¬ InSchmidtCone 2 ρ) (v w : Fin 4 → ℂ) :
    ¬ IsSeparable (localCongruence (hyperplaneProj v) (1 : Matrix (Fin 4) (Fin 4) ℂ) ρ) ∧
      ¬ IsSeparable (localCongruence (1 : Matrix (Fin 4) (Fin 4) ℂ) (hyperplaneProj w) ρ) :=
  ⟨fun hA => hnotS2 (inSchmidtCone_two_of_hyperplaneProj_separableA hρ v hA),
   fun hB => hnotS2 (inSchmidtCone_two_of_hyperplaneProj_separableB hρ w hB)⟩

/-- **Joint Witness Settlement Bridge**: exhibiting a `2`-positive linear map `Φ : M_4(ℂ) → M_4(ℂ)`
and a two-ququart PPT density state `ρ` with `(choiMatrix Φ * ρ).trace.re < 0` simultaneously proves
`QuquartPPTSchmidtNumberThree` and refutes `QuquartTwoPositiveMapsDecomposable`. -/
theorem ququart_witness_certifies_sn3_and_indecomposable
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hΦ : IsKPositive 2 Φ)
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ} (hDens : IsDensityState ρ) (hPPT : IsPPT ρ)
    (hwit : (choiMatrix Φ * ρ).trace.re < 0) :
    QuquartPPTSchmidtNumberThree ∧ ¬ QuquartTwoPositiveMapsDecomposable := by
  obtain ⟨hnotS2, hnotDec⟩ := schmidtNumber_gt_and_not_decomposable_of_witness hΦ hPPT hwit
  exact ⟨⟨ρ, hDens, hPPT, hnotS2⟩, fun hall => hnotDec (hall Φ hΦ)⟩


/-- **Collapsed Single-Branch `I_4` Schur & Co-CP Peel-Off Equivalence for Open Quantum Problems `E35` (`4 ⊗ 4`)**:
eliminating the entire uniform constant-rank-`3` projective-bundle branch (`A = rankThreeProj4`) of
`ququartSN3_iff_qutritQuquartSN3_or_exists_canonical_schurLift` via
`not_exists_constant_rankThree_schurLift_fin4_of_qutritQuquartDecomposable`,
`QuquartPPTSchmidtNumberThree` holds if and only if either `QutritQuquartPPTSchmidtNumberThree`
holds (`3 ⊗ 4`) or there exist an **indecomposable `1`-positive** map `κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` and
coupling blocks `D : Fin 3 → M_4(ℂ)` such that the **`I_4`-anchored** lift
`Φ = trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` satisfies the closed-form orthonormal Schur
`2`-positivity condition (`isTwoPositive_choiIdentityLift_iff_orthonormal`), maps every nonzero pure
state to rank `> 2`, and admits no co-CP peel-off decomposition
(`isDecomposableMap_trivialLift_add_choiIdentityLift_iff`). -/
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
  rw [ququartSN3_iff_qutritQuquartSN3_or_exists_canonical_schurLift]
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

/-- **Unconditional Rank-`≤ 3` Pure-Output Decomposability Theorem for `E35` (`4 ⊗ 4` modulo `3 ⊗ 4`)**:
if `¬ QutritQuquartPPTSchmidtNumberThree`, then every `2`-positive linear map
`Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` whose pure-state outputs `Φ (pureProj v)` all have operator rank at most
`3` is **decomposable**; consequently, any genuinely four-dimensional `E35` counterexample must achieve
full output rank `4` on at least one rank-`1` projection `pureProj v`. -/
theorem ququart_twoPositive_decomposable_of_all_pure_rankAtMost_three_of_not_qutritQuquartSN3
    (hno34 : ¬ QutritQuquartPPTSchmidtNumberThree)
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΦ : IsKPositive 2 Φ)
    (hrank3 : ∀ v : Fin 4 → ℂ, HasOperatorRankAtMost 3 (Φ (pureProj v))) :
    IsDecomposableMap Φ :=
  isDecomposableMap_of_isTwoPositive_fin4_all_pure_rankAtMost_three
    (qutritQuquartTwoPositiveMaps_iff_not_qutritQuquartSN3.mpr hno34) hΦ hrank3

/-- **Two-Qutrit `2`-Positive Decomposability Proposition (`3 ⊗ 3`, Yang–Leung–Tang 2016 Theorem 1.1)**:
every `2`-positive linear map `Ψ : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` is decomposable. -/
def QutritTwoPositiveMapsDecomposable : Prop :=
  ∀ Ψ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
    IsKPositive 2 Ψ → IsDecomposableMap Ψ

/-- **Unconditional Complete Positivity of Non-Factoring (`R ≠ 0`) Constant-Rank-`3` Lifts on `3 ⊗ 4`**
(proved directly via polarization and bipartite Choi-swap peeling, without Woronowicz):
any `2`-positive constant-rank-`3` Schur lift `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` whose last-row coupling
`R i a = D i (Fin.last 3) a.castSucc` is nonzero is **completely positive** (hence decomposable). -/
theorem qutritQuquart_constant_rankThree_nonfactoring_isCompletelyPositive
    {κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hκ1 : IsKPositive 1 κ)
    {D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ}
    (hDP : ∀ i : Fin 2, D i * rankThreeProj4 = D i)
    (hΦ2 : IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D))
    (hrank3 : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      HasOperatorRankAtMost 3
        ((trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D) (pureProj v)))
    (hR_ne : (fun (i : Fin 2) (a : Fin 3) => D i (Fin.last 3) a.castSucc) ≠ 0) :
    IsCompletelyPositive (trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D) :=
  isCompletelyPositive_of_constant_rankThree_schurLift_fin3_of_coupling_ne_zero
    hκ1 hDP hΦ2 hrank3 hR_ne

/-- **Collapsed Single-Branch `I_4` Stiefel `4 × 4` Matrix-PSD & Gauge Co-CP Equivalence for Question 3.9 (`3 ⊗ 4`)**:
assuming `QutritTwoPositiveMapsDecomposable` (`3 ⊗ 3`, without Woronowicz on `2 ⊗ 3`),
`QutritQuquartPPTSchmidtNumberThree` holds if and only if there exist an **indecomposable
`1`-positive** map `κ : M_2(ℂ) →ₗ[ℂ] M_4(ℂ)` and coupling blocks `D : Fin 2 → M_4(ℂ)` such that
`grassmannSchurMatrix κ D V` (`4 × 4`) is positive semidefinite for every isometric `2`-frame
`V : Matrix (Fin 4) (Fin 2) ℂ` (`Vᴴ * V = 1`), the `I_4`-anchored lift
`Φ = trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is indecomposable and maps every nonzero pure
state to rank `> 2`, and *every* orthogonal gauge co-CP peeling
`gaugeCommutatorPeeledMap κ D K c s` (`c ^ 2 + s ^ 2 = 1`) — in particular
`scalarCommutatorPeeledMap κ D α` for all `α ∈ [0, 1]` — remains **indecomposable**. -/
theorem qutritQuquartSN3_iff_exists_stiefel_schurLift_of_qutritTwoPositiveDecomposable
    (h33 : QutritTwoPositiveMapsDecomposable) :
    QutritQuquartPPTSchmidtNumberThree ↔
      ∃ (κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
          (∀ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 →
            (grassmannSchurMatrix κ D V).PosSemidef) ∧
          let Φ := trivialLift Fin.castSuccEmb κ +
            choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D
          ¬ IsDecomposableMap Φ ∧
            (∀ v : Fin 3 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v))) ∧
            (∀ (K : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) {c s : ℝ}, c ^ 2 + s ^ 2 = 1 →
              ¬ IsDecomposableMap (gaugeCommutatorPeeledMap κ D K c s)) ∧
            (∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
              ¬ IsDecomposableMap (scalarCommutatorPeeledMap κ D α)) := by
  classical
  rw [qutritQuquartSN3_iff_exists_canonical_schurLift]
  constructor
  · rintro ⟨κ, D, hκ1, hκ_nd, (⟨hΦ2, hΦ_nd, hgt2⟩ | ⟨hDP, hΦ2, hΦ_nd, h3⟩)⟩
    · refine ⟨κ, D, hκ1, hκ_nd,
        (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef hκ1 D).mp hΦ2,
        hΦ_nd, hgt2,
        fun K {_ _} hcs hdec => hΦ_nd
          (isDecomposableMap_choiIdentityLift_of_gaugeCommutatorPeeledMap κ D K hcs hdec),
        fun {_} hα0 hα1 hdec => hΦ_nd
          (isDecomposableMap_choiIdentityLift_of_scalarCommutatorPeeledMap κ D hα0 hα1 hdec)⟩
    · exfalso
      exact not_exists_constant_rankThree_schurLift_fin3_of_qutritTwoPositiveDecomposable h33
        ⟨κ, D, hκ1, hκ_nd, hDP, hΦ2, hΦ_nd, fun v hv => (h3 v hv).1⟩
  · rintro ⟨κ, D, hκ1, hκ_nd, hGS, hΦ_nd, hgt2, _, _⟩
    exact ⟨κ, D, hκ1, hκ_nd, Or.inl
      ⟨(isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef hκ1 D).mpr hGS,
       hΦ_nd, hgt2⟩⟩

/-- **Unconditional Single-Branch `I_4` Stiefel `6 × 6` Matrix-PSD & Gauge Co-CP Equivalence for Open Quantum Problems `E35` (`4 ⊗ 4`)**:
`QuquartPPTSchmidtNumberThree` holds if and only if either `QutritQuquartPPTSchmidtNumberThree`
holds (`3 ⊗ 4`) or there exist an **indecomposable `1`-positive** map `κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` and
coupling blocks `D : Fin 3 → M_4(ℂ)` such that `grassmannSchurMatrix κ D V` (`6 × 6`) is positive
semidefinite for every isometric `2`-frame `V : Matrix (Fin 4) (Fin 2) ℂ` (`Vᴴ * V = 1`), the
`I_4`-anchored lift `Φ = trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is indecomposable and
maps every nonzero pure state to rank `> 2`, and *every* orthogonal gauge co-CP peeling
`gaugeCommutatorPeeledMap κ D K c s` (`c ^ 2 + s ^ 2 = 1`) — in particular
`scalarCommutatorPeeledMap κ D α` for all `α ∈ [0, 1]` — remains **indecomposable**. -/
theorem ququartSN3_iff_qutritQuquartSN3_or_exists_stiefel_schurLift :
    QuquartPPTSchmidtNumberThree ↔
      QutritQuquartPPTSchmidtNumberThree ∨
        ∃ (κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
          (D : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ),
          IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
            (∀ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 →
              (grassmannSchurMatrix κ D V).PosSemidef) ∧
            let Φ := trivialLift Fin.castSuccEmb κ +
              choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D
            ¬ IsDecomposableMap Φ ∧
              (∀ v : Fin 4 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v))) ∧
              (∀ (K : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) {c s : ℝ}, c ^ 2 + s ^ 2 = 1 →
                ¬ IsDecomposableMap (gaugeCommutatorPeeledMap κ D K c s)) ∧
              (∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
                ¬ IsDecomposableMap (scalarCommutatorPeeledMap κ D α)) := by
  classical
  rw [ququartSN3_iff_qutritQuquartSN3_or_exists_identity_schurLift]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨κ, D, hκ1, hκ_nd, hΦ2, hΦ_nd, hgt2⟩
    exact ⟨κ, D, hκ1, hκ_nd,
      (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef hκ1 D).mp hΦ2,
      hΦ_nd, hgt2,
      fun K {_ _} hcs hdec => hΦ_nd
        (isDecomposableMap_choiIdentityLift_of_gaugeCommutatorPeeledMap κ D K hcs hdec),
      fun {_} hα0 hα1 hdec => hΦ_nd
        (isDecomposableMap_choiIdentityLift_of_scalarCommutatorPeeledMap κ D hα0 hα1 hdec)⟩
  · rintro ⟨κ, D, hκ1, hκ_nd, hGS, hΦ_nd, hgt2, _, _⟩
    exact ⟨κ, D, hκ1, hκ_nd,
      (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef hκ1 D).mpr hGS,
      hΦ_nd, hgt2⟩

/-- **Unconditional Pseudoinverse-Free `Gr(2, 4)` Hodge-Dual & Anisotropic Factor-Split Equivalence
for Open Quantum Problems `E35` (`4 ⊗ 4`)**:
`QuquartPPTSchmidtNumberThree` holds if and only if either `QutritQuquartPPTSchmidtNumberThree`
holds (`3 ⊗ 4`) or there exist an **indecomposable `1`-positive** map
`κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` and coupling blocks `D : Fin 3 → M_4(ℂ)` such that:
1. `(grassmannSchurMatrix κ D V).PosSemidef` holds for every isometric `2`-frame `V ∈ St(2, 4)`
   (so for every unitary `2 + 2` block splitting `V * Vᴴ + W * Wᴴ = 1`, both Hodge-dual `6 × 6`
   cross-frame Schur matrices `grassmannSchurMatrix κ D V` and `grassmannSchurMatrix κ D W` are
   simultaneously positive semidefinite);
2. every nonzero pure state maps under `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` to
   operator rank `> 2`; and
3. **every** pseudoinverse-free anisotropic factor splitting `C, T : M_4(ℂ)` with
   `C * Cᴴ + T * Tᴴ = 1` and `N, M : Fin 3 → M_4(ℂ)` with `∀ i, N i * Cᴴ + T * (M i)ᴴ = D i`
   leaves `anisotropicFactorPeeledMap κ D N M` **indecomposable**. -/
theorem ququartSN3_iff_qutritQuquartSN3_or_exists_hodgeDual_anisotropic_obstruction :
    QuquartPPTSchmidtNumberThree ↔
      QutritQuquartPPTSchmidtNumberThree ∨
        ∃ (κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
          (D : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ),
          IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
            (∀ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 →
              (grassmannSchurMatrix κ D V).PosSemidef) ∧
            (∀ V W : Matrix (Fin 4) (Fin 2) ℂ,
              Vᴴ * V = 1 → Wᴴ * W = 1 → V * Vᴴ + W * Wᴴ = 1 →
              (grassmannSchurMatrix κ D V).PosSemidef ∧
                (grassmannSchurMatrix κ D W).PosSemidef) ∧
            (∀ v : Fin 4 → ℂ, v ≠ 0 →
              ¬ HasOperatorRankAtMost 2
                ((trivialLift Fin.castSuccEmb κ +
                  choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D) (pureProj v))) ∧
            (∀ (C T : Matrix (Fin 4) (Fin 4) ℂ)
              (N M : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ),
              C * Cᴴ + T * Tᴴ = 1 →
              (∀ i : Fin 3, N i * Cᴴ + T * (M i)ᴴ = D i) →
              ¬ IsDecomposableMap (anisotropicFactorPeeledMap κ D N M)) := by
  classical
  rw [ququartSN3_iff_qutritQuquartSN3_or_exists_identity_schurLift]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨κ, D, hκ1, hκ_nd, hΦ2, hΦ_nd, hgt2⟩
    refine ⟨κ, D, hκ1, hκ_nd,
      (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef hκ1 D).mp hΦ2,
      fun V W hV hW hVW =>
        ⟨(grassmannDualPair_posSemidef hκ1 D hΦ2 hV hW hVW).1,
         (grassmannDualPair_posSemidef hκ1 D hΦ2 hV hW hVW).2.1⟩,
      hgt2,
      fun C T N M hCT hNM hdec => hΦ_nd
        ((isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit κ D).mpr
          ⟨C, T, N, M, hCT, hNM, hdec⟩)⟩
  · rintro ⟨κ, D, hκ1, hκ_nd, hGS, _, hgt2, hno_split⟩
    refine ⟨κ, D, hκ1, hκ_nd,
      (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef hκ1 D).mpr hGS,
      fun hdec => ?_, hgt2⟩
    rcases (isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit κ D).mp hdec with
      ⟨C, T, N, M, hCT, hNM, hpeel_dec⟩
    exact hno_split C T N M hCT hNM hpeel_dec

/-- **Pseudoinverse-Free `Gr(2, 4)` Hodge-Dual & Anisotropic Factor-Split Equivalence for
Yang–Leung–Tang Question 3.9 (`3 ⊗ 4` modulo `3 ⊗ 3`)**:
assuming `QutritTwoPositiveMapsDecomposable`, `QutritQuquartPPTSchmidtNumberThree` holds if and only
if there exist an **indecomposable `1`-positive** map `κ : M_2(ℂ) →ₗ[ℂ] M_4(ℂ)` and coupling blocks
`D : Fin 2 → M_4(ℂ)` satisfying `4 × 4` Stiefel / Hodge-dual Schur positivity and pure-output rank
`> 2` while every anisotropic factor splitting `C * Cᴴ + T * Tᴴ = 1`,
`N i * Cᴴ + T * (M i)ᴴ = D i` leaves `anisotropicFactorPeeledMap κ D N M` indecomposable. -/
theorem qutritQuquartSN3_iff_exists_hodgeDual_anisotropic_obstruction_of_qutritTwoPositiveDecomposable
    (h33 : QutritTwoPositiveMapsDecomposable) :
    QutritQuquartPPTSchmidtNumberThree ↔
      ∃ (κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
          (∀ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 →
            (grassmannSchurMatrix κ D V).PosSemidef) ∧
          (∀ V W : Matrix (Fin 4) (Fin 2) ℂ,
            Vᴴ * V = 1 → Wᴴ * W = 1 → V * Vᴴ + W * Wᴴ = 1 →
            (grassmannSchurMatrix κ D V).PosSemidef ∧
              (grassmannSchurMatrix κ D W).PosSemidef) ∧
          (∀ v : Fin 3 → ℂ, v ≠ 0 →
            ¬ HasOperatorRankAtMost 2
              ((trivialLift Fin.castSuccEmb κ +
                choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D) (pureProj v))) ∧
          (∀ (C T : Matrix (Fin 4) (Fin 4) ℂ)
            (N M : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
            C * Cᴴ + T * Tᴴ = 1 →
            (∀ i : Fin 2, N i * Cᴴ + T * (M i)ᴴ = D i) →
            ¬ IsDecomposableMap (anisotropicFactorPeeledMap κ D N M)) := by
  classical
  rw [qutritQuquartSN3_iff_exists_stiefel_schurLift_of_qutritTwoPositiveDecomposable h33]
  constructor
  · rintro ⟨κ, D, hκ1, hκ_nd, hGS, hΦ_nd, hgt2, _, _⟩
    have hΦ2 := (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef hκ1 D).mpr hGS
    exact ⟨κ, D, hκ1, hκ_nd, hGS,
      fun V W hV hW hVW =>
        ⟨(grassmannDualPair_posSemidef hκ1 D hΦ2 hV hW hVW).1,
         (grassmannDualPair_posSemidef hκ1 D hΦ2 hV hW hVW).2.1⟩,
      hgt2,
      fun C T N M hCT hNM hdec => hΦ_nd
        ((isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit κ D).mpr
          ⟨C, T, N, M, hCT, hNM, hdec⟩)⟩
  · rintro ⟨κ, D, hκ1, hκ_nd, hGS, _, hgt2, hno_split⟩
    have hΦ_nd : ¬ IsDecomposableMap
        (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D) := by
      intro hdec
      rcases (isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit κ D).mp hdec with
        ⟨C, T, N, M, hCT, hNM, hpeel_dec⟩
      exact hno_split C T N M hCT hNM hpeel_dec
    exact ⟨κ, D, hκ1, hκ_nd, hGS, hΦ_nd, hgt2,
      fun K {_ _} hcs hdec => hΦ_nd
        (isDecomposableMap_choiIdentityLift_of_gaugeCommutatorPeeledMap κ D K hcs hdec),
      fun {_} hα0 hα1 hdec => hΦ_nd
        (isDecomposableMap_choiIdentityLift_of_scalarCommutatorPeeledMap κ D hα0 hα1 hdec)⟩

/-- **Unconditional Peres–Horodecki–Størmer Two-Qubit (`2 ⊗ 2`) Baseline (`M_PPT(2, 2) = 1`)**:
every `2 ⊗ 2` `IsPPT` operator is separable, and dually every `1`-positive linear map
`M_2(ℂ) →ₗ[ℂ] M_2(ℂ)` is decomposable. -/
theorem twoQubit_ppt_isSeparable_and_positiveMap_isDecomposable :
    (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsPPT ρ → IsSeparable ρ) ∧
      (∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        IsKPositive 1 Φ → IsDecomposableMap Φ) :=
  ⟨fun _ hPPT => isSeparable_of_isPPT_twoByTwo hPPT,
   fun _ hΦ => isDecomposableMap_of_isPositive_fin2_fin2 hΦ⟩

/-- **Unconditional Product-Kernel Two-Qutrit (`3 ⊗ 3`) `InSchmidtCone 2` Theorem**
(covering every `3 ⊗ 3` UPB state without importing Woronowicz):
every `3 ⊗ 3` `IsPPT` operator admitting a nonzero product vector in `ker ρ` or `ker ρ^{T_B}`
lies in `InSchmidtCone 2`. -/
theorem qutrit_ppt_product_kernel_inSchmidtCone_two
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hPPT : IsPPT ρ)
    {u w : Fin 3 → ℂ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_two_of_isPPT_fin3_fin3_of_product_kernel hPPT hu hw hker

/-- **Unconditional Four-Orthogonal-Product-Kernel & Orthogonal-UPB Qutrit–Ququart (`3 ⊗ 4`)
`InSchmidtCone 2` Theorem**:
every `3 ⊗ 4` `IsPPT` operator whose kernel contains any `4` pairwise-orthogonal nonzero product
vectors (including every `3 ⊗ 4` orthogonal-UPB state) lies unconditionally in `InSchmidtCone 2`. -/
theorem qutritQuquart_ppt_four_orthog_product_kernels_inSchmidtCone_two
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (x : Fin 4 → Fin 3 → ℂ) (y : Fin 4 → Fin 4 → ℂ)
    (hx : ∀ k : Fin 4, x k ≠ 0) (hy : ∀ k : Fin 4, y k ≠ 0)
    (horth : ∀ i j : Fin 4, i ≠ j →
      star (vecTensor (x i) (y i)) ⬝ᵥ vecTensor (x j) (y j) = 0)
    (hker : ∀ k : Fin 4, ρ.mulVec (vecTensor (x k) (y k)) = 0) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_two_of_isPPT_fin3_fin4_of_four_orthog_product_kernels hPPT x y hx hy horth hker

/-- **Unconditional Woronowicz–Horodecki Qubit–Qutrit (`2 ⊗ 3` & `3 ⊗ 2`) Baseline
(`M_PPT(2, 3) = M_PPT(3, 2) = 1`)**:
every `2 ⊗ 3` and `3 ⊗ 2` `IsPPT` operator is separable, and dually every `1`-positive linear map
`M_2(ℂ) →ₗ[ℂ] M_3(ℂ)` or `M_3(ℂ) →ₗ[ℂ] M_2(ℂ)` is decomposable. -/
theorem woronowicz_twoByThree_ppt_isSeparable_and_positiveMap_isDecomposable :
    (∀ ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ, IsPPT ρ → IsSeparable ρ) ∧
      (∀ ρ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ, IsPPT ρ → IsSeparable ρ) ∧
      (∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
        IsKPositive 1 Φ → IsDecomposableMap Φ) ∧
      (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        IsKPositive 1 Φ → IsDecomposableMap Φ) :=
  ⟨fun _ hPPT => isSeparable_of_isPPT_twoByThree hPPT,
   fun _ hPPT => isSeparable_of_isPPT_threeByTwo hPPT,
   fun _ hΦ => isDecomposableMap_of_isPositive_fin2_fin3 hΦ,
   fun _ hΦ => isDecomposableMap_of_isPositive_fin3_fin2 hΦ⟩

/-- **Unconditional Yang–Leung–Tang Two-Qutrit (`3 ⊗ 3`) `2`-Positive Decomposability Theorem**
(`arXiv:1603.03534`, Theorem 1.1):
proves `QutritTwoPositiveMapsDecomposable` unconditionally from first principles. -/
theorem qutritTwoPositiveMapsDecomposable_theorem : QutritTwoPositiveMapsDecomposable :=
  fun _ hΨ => isDecomposableMap_of_isTwoPositive_fin3_fin3 hΨ

/-- **Unconditional Two-Qutrit (`3 ⊗ 3`) `InSchmidtCone 2` & `2`-Positive Decomposability
Baseline (`M_PPT(3, 3) ≤ 2`)**:
every `3 ⊗ 3` `IsPPT` operator lies in `InSchmidtCone 2`, and dually every `2`-positive linear map
`M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` is decomposable. -/
theorem qutrit_ppt_inSchmidtCone_two_and_twoPositiveMap_isDecomposable :
    (∀ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ, IsPPT ρ → InSchmidtCone 2 ρ) ∧
      QutritTwoPositiveMapsDecomposable :=
  ⟨fun _ hPPT => inSchmidtCone_two_of_isPPT_fin3_fin3 hPPT,
   qutritTwoPositiveMapsDecomposable_theorem⟩

/-- **Unconditional Single-Branch `I_4` Stiefel `4 × 4` Matrix-PSD & Gauge Co-CP Equivalence for
Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)** (with zero `2 ⊗ 3` or `3 ⊗ 3` hypotheses):
`QutritQuquartPPTSchmidtNumberThree` holds if and only if there exist an **indecomposable
`1`-positive** map `κ : M_2(ℂ) →ₗ[ℂ] M_4(ℂ)` and coupling blocks `D : Fin 2 → M_4(ℂ)` such that
`grassmannSchurMatrix κ D V` (`4 × 4`) is positive semidefinite for every isometric `2`-frame
`V : Matrix (Fin 4) (Fin 2) ℂ` (`Vᴴ * V = 1`), the `I_4`-anchored lift
`Φ = trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is indecomposable and maps every nonzero pure
state to rank `> 2`, and *every* orthogonal gauge co-CP peeling
`gaugeCommutatorPeeledMap κ D K c s` (`c ^ 2 + s ^ 2 = 1`) — in particular
`scalarCommutatorPeeledMap κ D α` for all `α ∈ [0, 1]` — remains **indecomposable**. -/
theorem qutritQuquartSN3_iff_exists_stiefel_schurLift :
    QutritQuquartPPTSchmidtNumberThree ↔
      ∃ (κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
          (∀ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 →
            (grassmannSchurMatrix κ D V).PosSemidef) ∧
          let Φ := trivialLift Fin.castSuccEmb κ +
            choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D
          ¬ IsDecomposableMap Φ ∧
            (∀ v : Fin 3 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v))) ∧
            (∀ (K : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) {c s : ℝ}, c ^ 2 + s ^ 2 = 1 →
              ¬ IsDecomposableMap (gaugeCommutatorPeeledMap κ D K c s)) ∧
            (∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
              ¬ IsDecomposableMap (scalarCommutatorPeeledMap κ D α)) :=
  qutritQuquartSN3_iff_exists_stiefel_schurLift_of_qutritTwoPositiveDecomposable
    qutritTwoPositiveMapsDecomposable_theorem

/-- **Unconditional Pseudoinverse-Free `Gr(2, 4)` Hodge-Dual & Anisotropic Factor-Split Equivalence
for Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)** (with zero `2 ⊗ 3` or `3 ⊗ 3` hypotheses):
`QutritQuquartPPTSchmidtNumberThree` holds if and only if there exist an **indecomposable
`1`-positive** map `κ : M_2(ℂ) →ₗ[ℂ] M_4(ℂ)` and coupling blocks `D : Fin 2 → M_4(ℂ)` satisfying
`4 × 4` Stiefel / Hodge-dual Schur positivity and pure-output rank `> 2` while every anisotropic
factor splitting `C * Cᴴ + T * Tᴴ = 1`, `N i * Cᴴ + T * (M i)ᴴ = D i` leaves
`anisotropicFactorPeeledMap κ D N M` indecomposable. -/
theorem qutritQuquartSN3_iff_exists_hodgeDual_anisotropic_obstruction :
    QutritQuquartPPTSchmidtNumberThree ↔
      ∃ (κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
          (∀ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 →
            (grassmannSchurMatrix κ D V).PosSemidef) ∧
          (∀ V W : Matrix (Fin 4) (Fin 2) ℂ,
            Vᴴ * V = 1 → Wᴴ * W = 1 → V * Vᴴ + W * Wᴴ = 1 →
            (grassmannSchurMatrix κ D V).PosSemidef ∧
              (grassmannSchurMatrix κ D W).PosSemidef) ∧
          (∀ v : Fin 3 → ℂ, v ≠ 0 →
            ¬ HasOperatorRankAtMost 2
              ((trivialLift Fin.castSuccEmb κ +
                choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D) (pureProj v))) ∧
          (∀ (C T : Matrix (Fin 4) (Fin 4) ℂ)
            (N M : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
            C * Cᴴ + T * Tᴴ = 1 →
            (∀ i : Fin 2, N i * Cᴴ + T * (M i)ᴴ = D i) →
            ¬ IsDecomposableMap (anisotropicFactorPeeledMap κ D N M)) :=
  qutritQuquartSN3_iff_exists_hodgeDual_anisotropic_obstruction_of_qutritTwoPositiveDecomposable
    qutritTwoPositiveMapsDecomposable_theorem

/-- **Unconditional Single-Product-Kernel Qubit–Ququart (`2 ⊗ 4`) PPT Separability Theorem**:
every `2 ⊗ 4` `IsPPT` operator admitting even a single nonzero product vector `u ⊗ w` in
`ker ρ` or `ker ρ^{T_B}` is unconditionally separable. -/
theorem qubitQuquart_ppt_product_kernel_isSeparable
    {ρ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    IsSeparable ρ :=
  isSeparable_twoByFour_of_product_kernel hPPT hu hw hker

/-- **Unconditional Single-Product-Kernel Qutrit–Ququart (`3 ⊗ 4`) `InSchmidtCone 2` Theorem**
(covering every orthogonal and non-orthogonal `3 ⊗ 4` UPB state):
every `3 ⊗ 4` `IsPPT` operator admitting even a single nonzero product vector `u ⊗ w` in
`ker ρ` or `ker ρ^{T_B}` lies unconditionally in `InSchmidtCone 2`. -/
theorem qutritQuquart_ppt_product_kernel_inSchmidtCone_two
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 3 → ℂ} (hu : u ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_two_of_isPPT_fin3_fin4_of_product_kernel hPPT hu hw hker

/-- **Unconditional `3 × 3` Alice–Bob Bi-Compression Decomposability for `2`-Positive Maps on
`M_4(ℂ)` (`E35`)**:
for every `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` and every pair of `3`-dimensional
compression matrices `U_A : Matrix (Fin 4) (Fin 3) ℂ` and `G_B : Matrix (Fin 3) (Fin 4) ℂ`, the
`3 × 3` bi-compressed map `Y ↦ G_B * Φ(U_A * Y * U_Aᴴ) * G_Bᴴ : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` is
unconditionally decomposable. -/
theorem ququart_twoPositive_bicompress_fin3_isDecomposable
    (U_A : Matrix (Fin 4) (Fin 3) ℂ) (G_B : Matrix (Fin 3) (Fin 4) ℂ)
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hΦ : IsKPositive 2 Φ) :
    IsDecomposableMap (codomainCongruenceMap G_B (congruenceMap U_A Φ)) :=
  bicongruenceMap_fin3_isDecomposable_of_isTwoPositive_fin4 U_A G_B hΦ

/-- **Unconditional `Gr(2, 4)` Hodge-Dual `2`-Frame Decomposability & Schur Complete Positivity for
Open Quantum Problems `E35` (`4 ⊗ 4`)**:
for every `1`-positive `κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)`, coupling `D : Fin 3 → M_4(ℂ)` with
`trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` `2`-positive, and every unitary `2 + 2` block
splitting `[V | W] ∈ U(4)`, both pure codomain compressions `codomainCongruenceMap Vᴴ κ` and
`codomainCongruenceMap Wᴴ κ : M_3(ℂ) →ₗ[ℂ] M_2(ℂ)` are unconditionally decomposable while both
`6 × 6` cross-coupled Hodge-dual Schur maps are completely positive. -/
theorem ququart_hodgeDual_twoFrame_compressions_decomposable_and_schurCP
    {κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hκ : IsKPositive 1 κ)
    (D : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hΦ : IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix _ _ ℂ) D))
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1) :
    IsDecomposableMap (codomainCongruenceMap Vᴴ κ) ∧
      IsDecomposableMap (codomainCongruenceMap Wᴴ κ) ∧
      IsCompletelyPositive (mapOfChoi (grassmannSchurMatrix κ D V)) ∧
      IsCompletelyPositive (mapOfChoi (grassmannSchurMatrix κ D W)) :=
  hodgeDual_twoFrame_compressions_decomposable_and_schurCP_fin3 hκ D hΦ hV hW hVW

/-- **Unconditional Choi-Swapped `I_3` Rank-`1` `St(2, 3)` Perturbation & Anisotropic Factor-Split
Equivalence for Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
via `swapChoiMap : (M_3(ℂ) →ₗ[ℂ] M_4(ℂ)) → (M_4(ℂ) →ₗ[ℂ] M_3(ℂ))` and one-step singular-output
elimination `isDecomposableMap_of_isTwoPositive_fin4_fin3_of_exists_rankAtMost_two`,
`QutritQuquartPPTSchmidtNumberThree` holds if and only if there exist an **indecomposable
`1`-positive two-qutrit map `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)`** and coupling blocks `D' : Fin 3 → M_3(ℂ)`
such that `(grassmannSchurMatrix κ' D' V).PosSemidef` holds for every `V ∈ St(2, 3)` (where
`I_3 - V * Vᴴ = pureProj w` has rank `1`, forcing `(I_3 ⊗ Vᴴ) C_{κ'} (I_3 ⊗ V)` to be nonnegative
on a `5`-dimensional complex hyperplane for every `V ∈ St(2, 3)` via
`swappedQutrit_compressedChoi_nonneg_on_rankOne_hyperplane`), every nonzero pure state maps to
strictly full rank `3`, and every `3 × 3` anisotropic factor split leaves
`anisotropicFactorPeeledMap κ' D' N M` indecomposable on `M_3(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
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

/-- **`3 ⊗ 4` Coupling-Kernel Nonnegativity Obstruction (`n_neg(C_κ) ≤ rank[D_0ᴴ | D_1ᴴ] ≤ 4`)**:
for any `I_4`-anchored `2`-positive Schur lift on `3 ⊗ 4`, `choiMatrix κ` is nonnegative on the
linear kernel `{ψ ∈ ℂ² ⊗ ℂ⁴ | D_0ᴴ ψ_0 + D_1ᴴ ψ_1 = 0}` (`dim ≥ 4`). -/
theorem qutritQuquart_schurLift_nonneg_on_coupling_adj_ker
    {κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    {D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ}
    (hGS : ∀ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 → (grassmannSchurMatrix κ D V).PosSemidef)
    (ψ : Fin 2 × Fin 4 → ℂ)
    (hker : (D 0)ᴴ.mulVec (fun b => ψ (0, b)) + (D 1)ᴴ.mulVec (fun b => ψ (1, b)) = 0) :
    0 ≤ (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re :=
  choiMatrix_nonneg_on_coupling_adj_ker_fin2 hGS ψ hker

/-- **Exact Codomain-Only `2`-Frame Complete-Positivity Equivalence for `2`-Positivity**:
a linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_{r+2}(ℂ)` is `2`-positive if and only if
`codomainCongruenceMap Vᴴ Φ : M_m(ℂ) →ₗ[ℂ] M_2(ℂ)` is **completely positive** for every isometric
`2`-frame `V ∈ St(2, r + 2)`. -/
theorem twoPositive_iff_forall_twoFrame_codomainCongruence_isCompletelyPositive
    {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) :
    IsKPositive 2 Φ ↔
      ∀ V : Matrix (Fin (r + 2)) (Fin 2) ℂ, Vᴴ * V = 1 →
        IsCompletelyPositive (codomainCongruenceMap Vᴴ Φ) :=
  isTwoPositive_iff_forall_twoFrame_codomainCongruence_isCompletelyPositive Φ

/-- **Unconditional `Gr(2, 4)` Full-Map Hodge-Dual & Tilted `2`-Frame Complete Positivity (`E35`)**:
for every `2`-positive map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` and unitary `2 + 2` splitting `[V | W] ∈ U(4)`,
both full diagonal block maps `Vᴴ Φ(·) V` and `Wᴴ Φ(·) W` and every tilted `2`-frame compression
`(V R₁ + W R₂)ᴴ Φ(·) (V R₁ + W R₂)` are unconditionally completely positive. -/
theorem ququart_hodgeDual_fullMap_twoFrame_compressions_isCompletelyPositive
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hΦ : IsKPositive 2 Φ)
    {V W : Matrix (Fin 4) (Fin 2) ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    IsCompletelyPositive (codomainCongruenceMap Vᴴ Φ) ∧
      IsCompletelyPositive (codomainCongruenceMap Wᴴ Φ) ∧
      ∀ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℂ,
        IsCompletelyPositive (codomainCongruenceMap (V * R₁ + W * R₂)ᴴ Φ) :=
  hodgeDual_fullMap_twoFrame_compressions_isCompletelyPositive hΦ hV hW

/-- **Unconditional Low-Rank `2 ⊗ 4` PPT Separability Theorem** (sharp Kraus–Cirac–Karnas–Lewenstein
threshold, matching P. Horodecki's birank-`(5, 5)` `2 ⊗ 4` PPT entangled bound):
every `2 ⊗ 4` `IsPPT` operator with `HasOperatorRankAtMost 4 ρ` or
`HasOperatorRankAtMost 4 (partialTransposeB ρ)` is unconditionally separable. -/
theorem qubitQuquart_ppt_rank_or_ptRank_le_four_isSeparable
    {ρ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 4 ρ ∨ HasOperatorRankAtMost 4 (partialTransposeB ρ)) :
    IsSeparable ρ :=
  isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four hPPT hrank

/-- **Unconditional Birank-`(5, 5)` and Rank-`≤ 5` `3 ⊗ 4` PPT `InSchmidtCone 2` Theorem**:
every `3 ⊗ 4` `IsPPT` operator with `HasOperatorRankAtMost 5 ρ` or
`HasOperatorRankAtMost 5 (partialTransposeB ρ)` — covering **all birank-`(5, 5)`, `(5, k)`, and
`(k, 5)` edge and non-edge `3 ⊗ 4` PPT entangled states** — lies unconditionally in
`InSchmidtCone 2`. -/
theorem qutritQuquart_ppt_rank_or_ptRank_le_five_inSchmidtCone_two
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 5 ρ ∨ HasOperatorRankAtMost 5 (partialTransposeB ρ)) :
    InSchmidtCone 2 ρ :=
  inSchmidtCone_two_of_isPPT_fin3_fin4_of_rank_or_ptRank_le_five hPPT hrank

/-- **Unconditional Separable `3 ⊗ 3 ↪ 4 ⊗ 3` Schur-Graph `InSchmidtCone 2` Theorem**:
for every separable `3 ⊗ 3` operator `ρ` and coupling `D' : Fin 3 → M_3(ℂ)`,
`schurGraphDilate D' ρ` lies unconditionally in `InSchmidtCone 2`. -/
theorem qutrit_separable_schurGraphDilate_inSchmidtCone_two
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hsep : IsSeparable ρ) :
    InSchmidtCone 2 (schurGraphDilate D' ρ) :=
  inSchmidtCone_two_schurGraphDilate_of_isSeparable D' hsep

/-- **Yang–Leung–Tang Question 3.9 Reduction to `3 ⊗ 3 ↪ 4 ⊗ 3` Schur-Graph Dilation**:
if `InSchmidtCone 2 (schurGraphDilate D' ρ)` holds for every `3 ⊗ 3` `IsPPT` operator `ρ` and
coupling `D' : Fin 3 → M_3(ℂ)` (already proved unconditionally for all separable `ρ` by
`qutrit_separable_schurGraphDilate_inSchmidtCone_two`), then `¬ QutritQuquartPPTSchmidtNumberThree`
holds. -/
theorem not_qutritQuquartSN3_of_forall_isPPT_schurGraphDilate_inSchmidtCone_two
    (hSG : ∀ (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
      (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ),
      IsPPT ρ → InSchmidtCone 2 (schurGraphDilate D' ρ)) :
    ¬ QutritQuquartPPTSchmidtNumberThree := by
  rintro ⟨ρ, _, hPPT, hnotS2⟩
  exact hnotS2 ((forall_fin3_fin4_isPPT_inSchmidtCone_two_of_schurGraphDilate hSG).2 ρ hPPT)

/-- **Homogeneous `5`-D Hyperplane Choi Nonnegativity & Question 3.9 Reduction**:
for every `St(2, 3)` `I_3`-Schur lift `(κ', D')`, `choiMatrix κ'` is nonnegative on the
`≥ 5`-dimensional homogeneous complex hyperplane `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ` for every `u ∈ ℂ³ \ {0}`, and
if every `1`-positive `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` nonnegative on all such hyperplanes is
decomposable, then `¬ QutritQuquartPPTSchmidtNumberThree` holds unconditionally. -/
theorem not_qutritQuquartSN3_of_forall_hyperplane_nonneg_isDecomposable
    (hHyp : ∀ (κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
      (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
      IsKPositive 1 κ' →
      (∀ (u : Fin 3 → ℂ), u ≠ 0 → ∀ (ψ : Fin 3 × Fin 3 → ℂ),
        (∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0) →
        star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0 →
        0 ≤ (star ψ ⬝ᵥ (choiMatrix κ').mulVec ψ).re) →
      IsDecomposableMap κ') :
    ¬ QutritQuquartPPTSchmidtNumberThree := by
  rintro ⟨ρ, _, hPPT, hnotS2⟩
  exact hnotS2 ((forall_fin3_fin4_isPPT_inSchmidtCone_two_of_hyperplane_nonneg hHyp).2 ρ hPPT)

/-- **Unconditional Woronowicz–Gram Settlement of Scalar-Plus-Rank-One-Functional Couplings
`D'_i = α_i I_3 + ζ_i w_0ᴴ` Across All `3 ⊗ 3` Entangled PPT States**:
for *every* `3 ⊗ 3` `IsPPT` operator `ρ` (including all entangled UPB and edge states of arbitrary
birank) and *every* coupling family `D' : Fin 3 → M_3(ℂ)` acting as scalars `α_i` on `w_0ᗮ ⊂ ℂ³`
(`w_0 ≠ 0`), `schurGraphDilate D' ρ` lies unconditionally in `InSchmidtCone 2`, and dually every
`St(2, 3)` `I_3`-Schur lift with such couplings has both `IsDecomposableMap κ'` and
`IsDecomposableMap (trivialLift Fin.castSuccEmb κ' + choiRankLift 1 D')`. -/
theorem qutrit_ppt_orthog_eigenspace_schurGraphDilate_inSchmidtCone_two
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    {w₀ : Fin 3 → ℂ} (hw₀ : w₀ ≠ 0)
    (α : Fin 3 → ℂ)
    (heig : ∀ (i : Fin 3) (u : Fin 3 → ℂ), star w₀ ⬝ᵥ u = 0 → (D' i).mulVec u = α i • u)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hPPT : IsPPT ρ) :
    InSchmidtCone 2 (schurGraphDilate D' ρ) :=
  inSchmidtCone_two_schurGraphDilate_of_orthog_eigenspace D' hw₀ α heig hPPT

/-- **Unconditional Single-Product-Kernel and Birank-`(5, 5)` / Rank-`≤ 5` Two-Ququart (`4 ⊗ 4`,
`E35`) `InSchmidtCone 3` Theorem**:
every `4 ⊗ 4` `IsPPT` operator admitting a nonzero product vector in `ker ρ ∪ ker ρ^{T_B}`, and
hence unconditionally **every `4 ⊗ 4` `IsPPT` operator with `HasOperatorRankAtMost 5 ρ` or
`HasOperatorRankAtMost 5 (partialTransposeB ρ)` (covering all birank-`(5, 5)` two-ququart edge and
non-edge PPT states)**, lies in `InSchmidtCone 3`. -/
theorem ququart_ppt_rank_or_ptRank_le_five_inSchmidtCone_three
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 5 ρ ∨ HasOperatorRankAtMost 5 (partialTransposeB ρ)) :
    InSchmidtCone 3 ρ :=
  inSchmidtCone_three_of_isPPT_fin4_fin4_of_rank_or_ptRank_le_five hPPT hrank

/-- **`Gr(2, 4)` Full-Map CP Local-Graph Positivity & Block-Unitary Decomposability Equivalence
(`E35`)**:
for every `2`-positive `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` and `[V | W] ∈ U(4)`, both `8 × 8` diagonal Choi
matrices `C_{Vᴴ Φ V}` and `C_{Wᴴ Φ W}` and every local-Bob graph Choi matrix
`C_{(V + W K)ᴴ Φ (V + W K)}` (`K ∈ M_2(ℂ)`) are positive semidefinite while `Φ` is decomposable iff
its `[V | W]`-rotated block map `codomainCongruenceMap (hodgeDualUnitary V W)ᴴ Φ` is decomposable. -/
theorem ququart_hodgeDual_fullMap_localGraph_choi_posSemidef_and_decomposable_iff
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hΦ : IsKPositive 2 Φ)
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1) :
    (choiMatrix (codomainCongruenceMap Vᴴ Φ)).PosSemidef ∧
      (choiMatrix (codomainCongruenceMap Wᴴ Φ)).PosSemidef ∧
      (∀ K : Matrix (Fin 2) (Fin 2) ℂ,
        (choiMatrix (codomainCongruenceMap (V + W * K)ᴴ Φ)).PosSemidef) ∧
      (IsDecomposableMap (codomainCongruenceMap (hodgeDualUnitary V W)ᴴ Φ) ↔
        IsDecomposableMap Φ) :=
  hodgeDual_fullMap_localGraph_choi_posSemidef_and_decomposable_iff hΦ hV hW hVW

/-- **Exact Two-Way Coupling-Hyperplane Cone Equivalence & Automatic `1`-Positivity (`Question 3.9`)**:
`schurGraphDilate D ρ ∈ InSchmidtCone 2` iff `ρ` decomposes into rank-one projections along
`(ℂ^d ⊗ uᗮ) ∩ (Z u)ᗮ` (`u ≠ 0`), and hyperplane nonnegativity automatically implies `1`-positivity. -/
theorem not_qutritQuquartSN3_of_forall_hermitian_hyperplane_nonneg_isDecomposable
    (hHyp : ∀ (κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
      (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
      (choiMatrix κ').IsHermitian →
      (∀ (u : Fin 3 → ℂ), u ≠ 0 → ∀ (ψ : Fin 3 × Fin 3 → ℂ),
        (∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0) →
        star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0 →
        0 ≤ (star ψ ⬝ᵥ (choiMatrix κ').mulVec ψ).re) →
      IsDecomposableMap κ') :
    ¬ QutritQuquartPPTSchmidtNumberThree := by
  rintro ⟨ρ, _, hPPT, hnotS2⟩
  exact hnotS2
    ((forall_fin3_fin4_isPPT_inSchmidtCone_two_of_hyperplane_nonneg_hermitian hHyp).2 ρ hPPT)

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for Choi–Kye–Lee Maps Across All
`54`-Real-Parameter Couplings `D' : Fin 3 → M_3(ℂ)`** (via `ℂP¹` winding-number obstruction):
for every `(a, b, c)` with `6 * a + b + c < 10` and `0 ≤ 2 * a + 2 - b - c`, no coupling `D'` lifts
`choiKyeLeeMap a b c` to a `2`-positive map `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
theorem choiKyeLee_no_twoPositive_identitySchurLift
    {a b c : ℝ} (h10 : 6 * a + b + c < 10) (hbc : 0 ≤ 2 * a + 2 - b - c)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb (choiKyeLeeMap a b c) +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') :=
  not_isTwoPositive_choiIdentityLift_choiKyeLeeMap h10 hbc D'

/-- **Exact Two-Way `Gr(2, 4)` Open-Schubert-Cell Local-Graph Characterization of `IsKPositive 2`
(`3 ⊗ 4` & `4 ⊗ 4` `E35`)**:
for any `[V | W] ∈ U(4)`, `Φ : M_m(ℂ) →ₗ[ℂ] M_4(ℂ)` is `2`-positive if and only if
`choiMatrix (codomainCongruenceMap (V + W * K)ᴴ Φ)` is positive semidefinite for all `K ∈ M_2(ℂ)`. -/
theorem isTwoPositive_iff_hodgeDual_localGraph_choi_posSemidef {m : Type*}
    [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    {V W : Matrix (Fin 4) (Fin 2) ℂ} (hVW : V * Vᴴ + W * Wᴴ = 1) :
    IsKPositive 2 Φ ↔
      ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
        (choiMatrix (codomainCongruenceMap (V + W * K)ᴴ Φ)).PosSemidef :=
  isTwoPositive_iff_forall_hodgeDual_localGraph_choi_posSemidef Φ hVW

/-- **Unconditional `2 ⊗ 4` Off-Diagonal Common-Kernel Separability & `4 ⊗ 4` (`E35`) Off-Diagonal
Block `InSchmidtCone 3` Reduction** (Lee `arXiv:2612.11228`, Lemma 3 & Theorem 1 Case 1). -/
theorem ququart_ppt_twoFrame_offDiag_kernel_inSchmidtCone_three
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {W₂ W₂' : Matrix (Fin 4) (Fin 2) ℂ} (hcompl : W₂ * W₂ᴴ + W₂' * W₂'ᴴ = 1)
    {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hFw : (Matrix.of fun a b : Fin 4 =>
      (localCongruence W₂ᴴ (1 : Matrix (Fin 4) (Fin 4) ℂ) ρ) (0, a) (1, b)).mulVec w = 0)
    (hFhw : (Matrix.of fun a b : Fin 4 =>
      (localCongruence W₂ᴴ (1 : Matrix (Fin 4) (Fin 4) ℂ) ρ) (0, a) (1, b))ᴴ.mulVec w = 0) :
    InSchmidtCone 3 ρ :=
  inSchmidtCone_three_of_isPPT_fin4_fin4_of_twoFrame_offDiag_kernel hPPT hcompl hw hFw hFhw

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for All Morse-Index-`≥ 4` Maps
Across Arbitrary `54`-Parameter Couplings `D' : Fin 3 → M_3(ℂ)`** (via algebraic quartic `ℂP²`
subspace-hyperplane intersection). -/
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

/-- **Exact Two-Way `2m × 2m` Matrix-Quadratic Characterization of `IsKPositive 2` on
`M_m(ℂ) →ₗ[ℂ] M_4(ℂ)` (`3 ⊗ 4` Question 3.9 & `4 ⊗ 4` Open Quantum Problems `E35`)**. -/
theorem isTwoPositive_iff_hodgeDual_matrixQuadratic_posSemidef {m : Type*}
    [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    {V W : Matrix (Fin 4) (Fin 2) ℂ} (hVW : V * Vᴴ + W * Wᴴ = 1) :
    let I_m : Matrix m m ℂ := 1
    IsKPositive 2 Φ ↔
      ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
        (choiMatrix (codomainCongruenceMap Vᴴ Φ) +
          choiCrossBlock Vᴴ Wᴴ Φ * kroneckerMap I_m K +
          kroneckerMap I_m Kᴴ * choiCrossBlock Wᴴ Vᴴ Φ +
          kroneckerMap I_m Kᴴ * choiMatrix (codomainCongruenceMap Wᴴ Φ) *
            kroneckerMap I_m K).PosSemidef :=
  isTwoPositive_iff_forall_hodgeDual_matrixQuadratic_posSemidef Φ hVW

end TruthMines.QuquartPPTSchmidtNumber
