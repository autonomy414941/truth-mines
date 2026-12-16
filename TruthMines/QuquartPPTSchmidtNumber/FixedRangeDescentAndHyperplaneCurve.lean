import Mathlib.Topology.MetricSpace.Basic
import TruthMines.QuquartPPTSchmidtNumber.LowMorseAndCoHankelReduction

/-!
# Fixed-Factor Range-Invariant PPT Descent, Dense Factor-Coupling Reduction, Strict-`(6, 5)` Co-Hankel Witness Indefiniteness, and Hyperplane Right-Inverse Eigenvector Embedding

Eliminates the `GL_2(ℂ) × GL_4(ℂ)` local-congruence coordinate-drift barrier along minimum-trace
`2 ⊗ 4` PPT descent, establishes nonvanishing and strict indefiniteness (`1 ≤ negEigCount`) for
strict-`(6, 5)` Co-Hankel partial-transpose witnesses, and constructs the unimodular Hankel
right-inverse `[m(z) | R_z]`, top-eigenvector hyperplane right-inverse `R_{z, p}`, and bottom-`4`
whitened eigenspace pencil for Yang–Leung–Tang (2016) Question 3.9:

1. **Fixed-Factor PSD Range Domination & Coordinate-Drift-Free Rank-Bounded PPT Descent
   (`exists_factor_gram_of_posSemidef_sub`, `inSchmidtCone_two_schurGraphDilate_of_fixed_factor_ppt_descent`)**:
   Whenever `L * F = 1`, `τ₀ = F * G₀ * Fᴴ` (`G₀ ≥ 0`), `τ ≥ 0`, and `τ₀ - τ ≥ 0`, the projection
   defect `(1 - F * L) * τ * (1 - F * L)ᴴ` vanishes identically, forcing `τ = F * (L * τ * Lᴴ) * Fᴴ`
   inside the *exact same* range `range(F)` with the *exact same* Bob coupling `D`. Along
   minimum-trace compactness descent on `Kflat`, every candidate `τ` either drops strictly in rank
   (`HasOperatorRankAtMost m τ`) or retains full factor rank `r = m + 1` (`τ = F * (K'_r * K'_rᴴ) * Fᴴ`,
   `K'_r * K'_{r,inv} = 1`) with zero `(A_loc, B_loc)` drift.

2. **Surjective Factor-Coupling Matrix & Topological Density Transfer
   (`factorBlock`, `factorCouplingMatrix`, `exists_coupling_with_factorCouplingMatrix`,
   `inSchmidtCone_two_schurGraphDilate_of_dense_factorCoupling`)**:
   For fixed `F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ` (`L * F = 1`), `schurGraphMatrix D * F` depends
   on `D : Fin 2 → M_4(ℂ)` solely through the `4 × r` matrix
   `factorCouplingMatrix D F = -((D 0)ᴴ * F_0 + (D 1)ᴴ * F_1)`, which surjects linearly onto
   `Matrix (Fin 4) (Fin r) ℂ`. Closedness of `InSchmidtCone 2` reduces `InSchmidtCone 2 (schurGraphDilate D (F * G * Fᴴ))`
   for all `D` to `factorCouplingMatrix D F ∈ U` for *any* topologically dense subset
   `U ⊆ Matrix (Fin 4) (Fin r) ℂ`.

3. **Unconditional Strict-`(6, 5)` Co-Hankel Witness Nonvanishing & Indefiniteness
   (`coHankelPosShiftVec`, `coHankel_quad_partialTransposeB_posShift_sos`,
   `coHankel_factor_witness_ne_zero_and_trace_zero`)**:
   Constructs the `5`-dimensional shift subspace `P_5 = {((u_0, u_1, u_2, u_3), (v_0, -u_0, -u_1, -u_2))}`
   on which `(pureProj ψ)^{T_B}` decomposes as a sum of three positive squares for every
   `ψ ∈ ker(hankelEmbed24ᴴ)`, extracts an explicit `3`-dimensional strictly positive subspace
   `P_3 ⊆ P_5`, and intersects `P_3` with any `6`-dimensional Co-Hankel factor `range(F_6)`
   (`6 + 3 = 9 > 8`) to prove `F_6ᴴ * Q_0^{T_B} * F_6 ≠ 0` and `1 ≤ negEigCount` unconditionally.

4. **Bottom-`4` Eigenvalue Sum Negativity & Hyperplane Right-Inverse Eigenvector Embedding
   (`sum_four_bottom_eigenvalues_neg_of_trace_zero`, `hankelMomentVec`, `hankelRightInv`,
   `hankelHyperplaneRightInv`, `hasSchmidtRankAtMost_two_of_eigenvector_hankelHyperplaneRightInv`,
   `qutritQuquartQuestion39_of_dense_lowMorse_hankel_and_strictCoHankel`)**:
   Proves strict negativity of the sum of the bottom `4` eigenvalues of any nonzero traceless
   Hermitian matrix in dimension `≥ 5`, constructs the polynomial right inverse `R_z` and hyperplane
   right inverse `R_{z, p} : ℂ⁴ → p⊥` satisfying `(-z H_0 + H_1) R_{z, p} = I_4`, proves that every
   eigenvector of `M_2 R_{z, p}` maps into `X_{M_2} ∩ p⊥`, and synthesizes the coordinate-drift-free
   dense Low-Morse Master Reduction of Question 3.9.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Fixed-factor PSD range domination & coordinate-drift-free rank-bounded PPT descent -/

private theorem eq_zero_of_posSemidef_and_neg_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (hneg : (-M).PosSemidef) : M = 0 := by
  have hmv : ∀ x : α → ℂ, M.mulVec x = 0 := by
    intro x
    have h1 : 0 ≤ (star x ⬝ᵥ M.mulVec x).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x)).1
    have h2 : 0 ≤ (star x ⬝ᵥ (-M).mulVec x).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hneg).2 x)).1
    rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re] at h2
    exact posSemidef_mulVec_eq_zero_of_quad_zero hM (by linarith)
  ext i j
  have h := congrFun (hmv (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- **Fixed-Factor PSD Range-Domination Theorem**:
if `L * F = 1`, `τ₀ = F * G₀ * Fᴴ` (`G₀` arbitrary), `τ.PosSemidef`, and `(τ₀ - τ).PosSemidef`,
then `τ = F * (L * τ * Lᴴ) * Fᴴ` with `(L * τ * Lᴴ).PosSemidef`. -/
theorem exists_factor_gram_of_posSemidef_sub {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {F : Matrix α β ℂ} {L : Matrix β α ℂ} (hLF : L * F = 1)
    (G₀ : Matrix β β ℂ) {τ : Matrix α α ℂ}
    (hτ : τ.PosSemidef) (hsub : (F * G₀ * Fᴴ - τ).PosSemidef) :
    (L * τ * Lᴴ).PosSemidef ∧ τ = F * (L * τ * Lᴴ) * Fᴴ := by
  let P : Matrix α α ℂ := 1 - F * L
  have hPF : P * F = 0 := by
    dsimp [P]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hLF, Matrix.mul_one, sub_self]
  have hPτ₀ : P * (F * G₀ * Fᴴ) * Pᴴ = 0 := by
    calc P * (F * G₀ * Fᴴ) * Pᴴ
        = (P * F) * G₀ * (P * F)ᴴ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPF, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hP_pos : (P * τ * Pᴴ).PosSemidef := hτ.mul_mul_conjTranspose_same P
  have hP_neg : (-(P * τ * Pᴴ)).PosSemidef := by
    have h1 : (P * (F * G₀ * Fᴴ - τ) * Pᴴ).PosSemidef := hsub.mul_mul_conjTranspose_same P
    rw [Matrix.mul_sub, Matrix.sub_mul, hPτ₀, zero_sub] at h1
    exact h1
  have hPτP : P * τ * Pᴴ = 0 := eq_zero_of_posSemidef_and_neg_posSemidef hP_pos hP_neg
  obtain ⟨t, ψ, hτ_sum⟩ := (posSemidef_iff_exists_sum_pureProj τ).mp hτ
  have hPψ : ∀ i : Fin t, P.mulVec (ψ i) = 0 := by
    intro i
    have htr0 : (P * τ * Pᴴ).trace.re = 0 := by rw [hPτP, Matrix.trace_zero, Complex.zero_re]
    have hre : (P * τ * Pᴴ).trace.re =
        ∑ j : Fin t, ∑ a : α, Complex.normSq (P.mulVec (ψ j) a) := by
      rw [hτ_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pureProj_mul_conjTranspose, pureProj_trace]
      unfold dotProduct
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [htr0] at hre
    have hi0 : (∑ a : α, Complex.normSq (P.mulVec (ψ i) a)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _).mp hre.symm i (Finset.mem_univ i)
    ext a
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp hi0 a
        (Finset.mem_univ a))
  have hFLψ : ∀ i : Fin t, (F * L).mulVec (ψ i) = ψ i := by
    intro i
    have h0 := hPψ i
    dsimp [P] at h0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
    exact h0.symm
  have hFLτ : (F * L) * τ * (F * L)ᴴ = τ := by
    rw [hτ_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pureProj_mul_conjTranspose, hFLψ i]
  refine ⟨hτ.mul_mul_conjTranspose_same L, ?_⟩
  calc τ = (F * L) * τ * (F * L)ᴴ := hFLτ.symm
    _ = F * (L * τ * Lᴴ) * Fᴴ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

private theorem hasOperatorRankAtMost_conj_factor {α β : Type*}
    [Fintype α] [Fintype β] {d : ℕ}
    (F : Matrix α β ℂ) {G : Matrix β β ℂ} (hG : HasOperatorRankAtMost d G) :
    HasOperatorRankAtMost d (F * G * Fᴴ) := by
  rcases hG with ⟨u, v, huv⟩
  refine ⟨fun k => F.mulVec (u k), fun k => F.mulVec (v k), fun p q => ?_⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
  calc (∑ b : β, (∑ a : β, F p a * G a b) * star (F q b))
      = ∑ b : β, ∑ a : β, F p a * (∑ k : Fin d, u k a * star (v k b)) * star (F q b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by rw [huv a b]
    _ = ∑ k : Fin d, (∑ a : β, F p a * u k a) * star (∑ b : β, F q b * v k b) := by
        have h1 : ∀ b : β,
            ∑ a : β, F p a * (∑ k : Fin d, u k a * star (v k b)) * star (F q b) =
              ∑ k : Fin d, (∑ a : β, F p a * u k a) * (star (F q b) * star (v k b)) := fun b => by
          calc ∑ a : β, F p a * (∑ k : Fin d, u k a * star (v k b)) * star (F q b)
              = ∑ a : β, ∑ k : Fin d, (F p a * u k a) * (star (F q b) * star (v k b)) :=
                Finset.sum_congr rfl fun a _ => by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ k : Fin d, ∑ a : β, (F p a * u k a) * (star (F q b) * star (v k b)) :=
                Finset.sum_comm
            _ = ∑ k : Fin d, (∑ a : β, F p a * u k a) * (star (F q b) * star (v k b)) :=
                Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, star_sum]
        congr 1
        exact Finset.sum_congr rfl fun b _ => by rw [star_mul']

/-- Every PSD `G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ` either has `HasOperatorRankAtMost m G`
or factors as `G = K * Kᴴ` with `K * K_inv = 1` and `K_inv * K = 1`. -/
theorem rank_le_or_exists_invertible_cholesky {m : ℕ}
    {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hG : G.PosSemidef) :
    HasOperatorRankAtMost m G ∨
      ∃ K K_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
        K * K_inv = 1 ∧ K_inv * K = 1 ∧ G = K * Kᴴ := by
  classical
  by_cases hlt : posEigCount hG.isHermitian ≤ m
  · exact Or.inl (hasOperatorRankAtMost_of_posEigCount_le hG hlt)
  · right
    have hle : posEigCount hG.isHermitian ≤ m + 1 := by
      unfold posEigCount
      exact (Finset.card_le_univ _).trans (by simp)
    have heq : posEigCount hG.isHermitian = m + 1 := by omega
    have hall_pos : ∀ i : Fin (m + 1), 0 < hG.isHermitian.eigenvalues i := by
      have hfull : Finset.univ.filter (fun i : Fin (m + 1) => 0 < hG.isHermitian.eigenvalues i) =
          Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_univ, Fintype.card_fin]; exact le_of_eq heq.symm)
      intro i
      have hi : i ∈ Finset.univ.filter (fun j => 0 < hG.isHermitian.eigenvalues j) := by
        rw [hfull]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      (hG.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
    let e : Fin (m + 1) → ℝ := hG.isHermitian.eigenvalues
    have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.2
    have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hG.isHermitian.eigenvectorUnitary.2
    have hspec : G = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
      have h := hG.isHermitian.spectral_theorem
      simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
    let dSqrt : Fin (m + 1) → ℂ := fun i => ((Real.sqrt (e i) : ℝ) : ℂ)
    let dInv : Fin (m + 1) → ℂ := fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)
    have hd_mul : Matrix.diagonal dSqrt * Matrix.diagonal dInv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        have hne : (Real.sqrt (e i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hall_pos i)))
        simp [dSqrt, dInv, mul_inv_cancel₀ hne]
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    have hd_mul' : Matrix.diagonal dInv * Matrix.diagonal dSqrt = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        have hne : (Real.sqrt (e i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hall_pos i)))
        simp [dSqrt, dInv, inv_mul_cancel₀ hne]
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    let K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U * Matrix.diagonal dSqrt
    let K_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal dInv * Uᴴ
    refine ⟨K, K_inv, ?_, ?_, ?_⟩
    · calc K * K_inv = U * (Matrix.diagonal dSqrt * Matrix.diagonal dInv) * Uᴴ := by
            dsimp [K, K_inv]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hd_mul, Matrix.mul_one, hUUh]
    · calc K_inv * K = Matrix.diagonal dInv * (Uᴴ * U) * Matrix.diagonal dSqrt := by
            dsimp [K, K_inv]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUhU, Matrix.mul_one, hd_mul']
    · have hst : (Matrix.diagonal dSqrt)ᴴ = Matrix.diagonal dSqrt := by
        rw [Matrix.diagonal_conjTranspose]
        congr 1; ext i; simp [dSqrt]
      have hsq : Matrix.diagonal dSqrt * Matrix.diagonal dSqrt =
          Matrix.diagonal (RCLike.ofReal ∘ e) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        dsimp [dSqrt]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hall_pos i))]
      calc G = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := hspec
        _ = U * (Matrix.diagonal dSqrt * (Matrix.diagonal dSqrt)ᴴ) * Uᴴ := by rw [hst, hsq]
        _ = K * Kᴴ := by dsimp [K]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- **Coordinate-Drift-Free Fixed-Factor PPT Compactness Descent Theorem**:
for fixed Bob coupling `D : Fin 2 → M_4(ℂ)`, fixed left-invertible factor
`F : Matrix (Fin 2 × Fin 4) (Fin (m + 1)) ℂ` (`L * F = 1`), and any PPT operator
`τ₀ = F * G₀ * Fᴴ` (`IsPPT τ₀`), if:
1. every `τ ∈ PPT(2, 4)` of rank `≤ m` satisfies `InSchmidtCone 2 (schurGraphDilate D τ)`, and
2. every full-factor-rank `τ = F * (K * Kᴴ) * Fᴴ` (`K * K_inv = 1`, `K_inv * K = 1`, `IsPPT τ`,
   `¬ IsSeparable τ`) with *the exact same `F` and `D`* admits a nonzero PPT descent step `σ`,
then `InSchmidtCone 2 (schurGraphDilate D τ₀)` holds unconditionally. -/
theorem inSchmidtCone_two_schurGraphDilate_of_fixed_factor_ppt_descent {m : ℕ}
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {F : Matrix (Fin 2 × Fin 4) (Fin (m + 1)) ℂ}
    {L : Matrix (Fin (m + 1)) (Fin 2 × Fin 4) ℂ} (hLF : L * F = 1)
    (hlow : ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      IsPPT τ → HasOperatorRankAtMost m τ → InSchmidtCone 2 (schurGraphDilate D τ))
    (hdesc : ∀ K K_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      K * K_inv = 1 → K_inv * K = 1 →
      let τ := F * (K * Kᴴ) * Fᴴ
      IsPPT τ → ¬ IsSeparable τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ))
    (G₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hPPT₀ : IsPPT (F * G₀ * Fᴴ)) :
    InSchmidtCone 2 (schurGraphDilate D (F * G₀ * Fᴴ)) := by
  let τ₀ := F * G₀ * Fᴴ
  let Flat24 := (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ
  let Flat34 := (Fin 3 × Fin 4) × (Fin 3 × Fin 4) → ℂ
  let PSD24 : Set Flat24 := toFlat '' {P : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ | P.PosSemidef}
  let Cone34 : Set Flat34 := toFlat '' {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ | InSchmidtCone 2 ρ}
  let ptMap : Flat24 → Flat24 := fun f => toFlat (partialTransposeB (ofFlat f))
  let dilMap : Flat24 → Flat34 := fun f => toFlat (schurGraphDilate D (τ₀ - ofFlat f))
  have hcont_pt : Continuous ptMap :=
    continuous_pi fun ⟨⟨i₁, b₁⟩, ⟨i₂, b₂⟩⟩ => continuous_apply ((i₁, b₂), (i₂, b₁))
  have hcont_dil : Continuous dilMap := by
    refine continuous_pi fun ⟨p₁, p₂⟩ => ?_
    let S := schurGraphMatrix D
    have hval : (fun f : Flat24 => dilMap f (p₁, p₂)) =
        fun f => ∑ q₂ : Fin 2 × Fin 4, ∑ q₁ : Fin 2 × Fin 4,
          S p₁ q₁ * (τ₀ q₁ q₂ - f (q₁, q₂)) * star (S p₂ q₂) := by
      ext f
      simp only [dilMap, toFlat, ofFlat, schurGraphDilate, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply, Finset.sum_mul, S]
    rw [hval]
    exact continuous_finsetSum _ fun q₂ _ => continuous_finsetSum _ fun q₁ _ =>
      (continuous_const.mul (continuous_const.sub (continuous_apply (q₁, q₂)))).mul continuous_const
  let Kflat : Set Flat24 := PSD24 ∩ (ptMap ⁻¹' PSD24) ∩ (dilMap ⁻¹' Cone34)
  have hK_closed : IsClosed Kflat :=
    ((isClosed_posSemidefFlat.inter (isClosed_posSemidefFlat.preimage hcont_pt)).inter
      ((isClosed_inSchmidtConeFlat 2).preimage hcont_dil))
  have hmem_iff : ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      toFlat τ ∈ Kflat ↔ IsPPT τ ∧ InSchmidtCone 2 (schurGraphDilate D (τ₀ - τ)) := by
    intro τ
    constructor
    · rintro ⟨⟨⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩, ⟨R, hR, h3⟩⟩
      have hτ1 : τ = P₁ := toFlat_injective h1.symm
      have hτ2 : partialTransposeB τ = P₂ :=
        toFlat_injective (by simpa [ptMap] using h2.symm)
      have hτ3 : schurGraphDilate D (τ₀ - τ) = R :=
        toFlat_injective (by simpa [dilMap] using h3.symm)
      exact ⟨⟨hτ1 ▸ hP₁, hτ2 ▸ hP₂⟩, hτ3 ▸ hR⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨τ, h1, rfl⟩, ⟨partialTransposeB τ, h2, by simp [ptMap]⟩⟩,
             ⟨_, h3, by simp [dilMap]⟩⟩
  let R₀ : ℝ := max 0 τ₀.trace.re
  have hK_sub_ball : Kflat ⊆ Metric.closedBall 0 R₀ := by
    intro f hf
    rw [← toFlat_ofFlat f] at hf ⊢
    obtain ⟨hτ_ppt, hτ_dil⟩ := (hmem_iff (ofFlat f)).mp hf
    have hdiff_psd : (τ₀ - ofFlat f).PosSemidef :=
      posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hτ_dil)
    have hdiff_tr : 0 ≤ (τ₀ - ofFlat f).trace.re := (Complex.nonneg_iff.mp hdiff_psd.trace_nonneg).1
    have htr_le : (ofFlat f).trace.re ≤ R₀ := by
      have hsub : (τ₀ - ofFlat f).trace.re = τ₀.trace.re - (ofFlat f).trace.re := by
        rw [Matrix.trace_sub, Complex.sub_re]
      exact (by linarith : (ofFlat f).trace.re ≤ τ₀.trace.re).trans (le_max_right 0 τ₀.trace.re)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_toFlat_le_trace_re_of_posSemidef hτ_ppt.1).trans htr_le
  have hK_comp : IsCompact Kflat := by
    rw [(Set.inter_eq_self_of_subset_left hK_sub_ball).symm]
    exact (isCompact_closedBall (0 : Flat24) R₀).inter_left hK_closed
  have hτ₀_mem : toFlat τ₀ ∈ Kflat := by
    rw [hmem_iff]
    refine ⟨hPPT₀, ?_⟩
    have h0 : schurGraphDilate D (τ₀ - τ₀) = 0 := by rw [sub_self]; unfold schurGraphDilate; simp
    rw [h0]; exact inSchmidtCone_zero 2
  let trFun : Flat24 → ℝ := fun f => (ofFlat f).trace.re
  have hcont_tr : Continuous trFun := by
    have hval : trFun = fun f : Flat24 => ∑ p : Fin 2 × Fin 4, (f (p, p)).re := by
      ext f; simp [trFun, ofFlat, Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [hval]
    exact continuous_finsetSum _ fun p _ => Complex.continuous_re.comp (continuous_apply (p, p))
  obtain ⟨f_min, hf_min_mem, hf_min_le⟩ :=
    hK_comp.exists_isMinOn ⟨toFlat τ₀, hτ₀_mem⟩ hcont_tr.continuousOn
  let τ := ofFlat f_min
  obtain ⟨hτ_ppt, hτ_dil⟩ := (hmem_iff τ).mp (by simpa [τ] using hf_min_mem)
  by_cases hτ0 : τ = 0
  · rw [hτ0, sub_zero] at hτ_dil; exact hτ_dil
  · exfalso
    have hpos_tr : ∀ {M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ},
        M.PosSemidef → M ≠ 0 → 0 < M.trace.re := by
      intro M hM hne
      have hnn := Complex.nonneg_iff.mp hM.trace_nonneg
      refine lt_of_le_of_ne hnn.1 fun h0 => hne ?_
      obtain ⟨tM, ψM, rfl⟩ := (posSemidef_iff_exists_sum_pureProj M).mp hM
      have hsum0 : (∑ i : Fin tM, ∑ p : Fin 2 × Fin 4, Complex.normSq (ψM i p)) = 0 := by
        have h1 : (∑ i : Fin tM, pureProj (ψM i)).trace.re =
            ∑ i : Fin tM, ∑ p : Fin 2 × Fin 4, Complex.normSq (ψM i p) := by
          rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pureProj_trace]; unfold dotProduct; rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun p _ => by
            rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        linarith
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (∑ p : Fin 2 × Fin 4, Complex.normSq (ψM i p)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      have hψ0 : ψM i = 0 := funext fun p =>
        Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
          Complex.normSq_nonneg _).mp hi p (Finset.mem_univ p))
      rw [hψ0, pureProj_zero]
    have hkill_self : InSchmidtCone 2 (schurGraphDilate D τ) → False := by
      intro hτ_cone
      have h0_mem : toFlat (0 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) ∈ Kflat := by
        rw [hmem_iff]
        refine ⟨⟨Matrix.PosSemidef.zero, by rw [partialTransposeB_zero]; exact Matrix.PosSemidef.zero⟩, ?_⟩
        have hsplit : τ₀ - 0 = (τ₀ - τ) + τ := by simp
        rw [hsplit, schurGraphDilate_add]
        exact inSchmidtCone_add hτ_dil hτ_cone
      have hle : trFun (toFlat 0) ≥ trFun f_min := hf_min_le h0_mem
      have h0_tr : trFun (toFlat 0) = 0 := by
        change (ofFlat (toFlat (0 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ))).trace.re = 0
        rw [ofFlat_toFlat, Matrix.trace_zero, Complex.zero_re]
      have hτ_tr : 0 < trFun f_min := hpos_tr hτ_ppt.1 hτ0
      linarith
    by_cases hsep : IsSeparable τ
    · exact hkill_self (inSchmidtCone_two_schurGraphDilate_of_isSeparable D hsep)
    by_cases hpt4 : HasOperatorRankAtMost 4 (partialTransposeB τ)
    · exact hkill_self (inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D
        hτ_ppt (Or.inr hpt4))
    -- Use `0 ≤ τ₀ - τ` to factor `τ = F * (L * τ * Lᴴ) * Fᴴ` inside `range(F)`!
    have hdiff_psd : (F * G₀ * Fᴴ - τ).PosSemidef :=
      posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hτ_dil)
    obtain ⟨hG_psd, hτ_fac⟩ := exists_factor_gram_of_posSemidef_sub hLF G₀ hτ_ppt.1 hdiff_psd
    rcases rank_le_or_exists_invertible_cholesky hG_psd with hG_low | ⟨K, K_inv, hK1, hK2, hGK⟩
    · exact hkill_self (hlow τ hτ_ppt
        (by rw [hτ_fac]; exact hasOperatorRankAtMost_conj_factor F hG_low))
    · have hτ_K : τ = F * (K * Kᴴ) * Fᴴ := by rw [hτ_fac, hGK]
      obtain ⟨σ, hσ_ne, hσ_cone, hτσ_ppt⟩ :=
        hdesc K K_inv hK1 hK2 (by rwa [← hτ_K]) (by rwa [← hτ_K]) (by rwa [← hτ_K])
      rw [← hτ_K] at hτσ_ppt
      have hσ_psd : σ.PosSemidef :=
        posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hσ_cone)
      have hσ_tr : 0 < σ.trace.re := hpos_tr hσ_psd hσ_ne
      have hτσ_mem : toFlat (τ - σ) ∈ Kflat := by
        rw [hmem_iff]
        refine ⟨hτσ_ppt, ?_⟩
        have hsplit : τ₀ - (τ - σ) = (τ₀ - τ) + σ := by abel
        rw [hsplit, schurGraphDilate_add]
        exact inSchmidtCone_add hτ_dil hσ_cone
      have hle : trFun (toFlat (τ - σ)) ≥ trFun f_min := hf_min_le hτσ_mem
      have hsub_tr : trFun (toFlat (τ - σ)) = trFun f_min - σ.trace.re := by
        change (τ - σ).trace.re = τ.trace.re - σ.trace.re
        rw [Matrix.trace_sub, Complex.sub_re]
      linarith

/-! ### Section 2: Surjective `4 × r` factor-coupling matrix & topological density transfer -/

/-- Alice block `i ∈ Fin 2` (`4 × r` submatrix) of an `(Fin 2 × Fin 4) × Fin r` factor `F`. -/
def factorBlock {r : ℕ} (F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ) (i : Fin 2) :
    Matrix (Fin 4) (Fin r) ℂ :=
  fun b k => F (i, b) k

/-- The `4 × r` third-row coupling matrix `-((D 0)ᴴ * F_0 + (D 1)ᴴ * F_1)` through which `D`
exclusively enters `schurGraphMatrix D * F`. -/
def factorCouplingMatrix {r : ℕ} (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ) : Matrix (Fin 4) (Fin r) ℂ :=
  -((D 0)ᴴ * factorBlock F 0 + (D 1)ᴴ * factorBlock F 1)

theorem schurGraphMatrix_mul_factor_apply {r : ℕ}
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ)
    (p : Fin 3 × Fin 4) (k : Fin r) :
    (schurGraphMatrix D * F) p k =
      if p.1 = 0 then factorBlock F 0 p.2 k
      else if p.1 = 1 then factorBlock F 1 p.2 k
      else factorCouplingMatrix D F p.2 k := by
  rcases p with ⟨i, b⟩
  dsimp only
  by_cases hi0 : i = 0
  · subst hi0
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∀ (j : Fin 2) (x : Fin 4),
        schurGraphMatrix D (0, b) (j, x) = if (0 : Fin 2) = j ∧ b = x then 1 else 0 :=
      fun j x => by
        rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl, schurGraphMatrix,
          Matrix.of_apply, Fin.lastCases_castSucc]
    simp [h0, factorBlock]
  · by_cases hi1 : i = 1
    · subst hi1
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h1 : ∀ (j : Fin 2) (x : Fin 4),
          schurGraphMatrix D (1, b) (j, x) = if (1 : Fin 2) = j ∧ b = x then 1 else 0 :=
        fun j x => by
          rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, schurGraphMatrix,
            Matrix.of_apply, Fin.lastCases_castSucc]
      simp [h1, factorBlock, eq_comm]
    · have hi2 : i = 2 := by omega
      subst hi2
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h2 : ∀ (j : Fin 2) (x : Fin 4), schurGraphMatrix D (2, b) (j, x) = -star (D j x b) :=
        fun j x => by
          rw [show (2 : Fin 3) = Fin.last 2 from rfl, schurGraphMatrix, Matrix.of_apply,
            Fin.lastCases_last, Matrix.conjTranspose_apply]
      have hsum0 : (∑ x : Fin 4, schurGraphMatrix D (2, b) (0, x) * F (0, x) k) =
          -((D 0)ᴴ * factorBlock F 0) b k := by
        simp [h2, factorBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, neg_mul,
          Finset.sum_neg_distrib]
      have hsum1 : (∑ x : Fin 4, schurGraphMatrix D (2, b) (1, x) * F (1, x) k) =
          -((D 1)ᴴ * factorBlock F 1) b k := by
        simp [h2, factorBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, neg_mul,
          Finset.sum_neg_distrib]
      rw [hsum0, hsum1]
      simp only [(by decide : ¬ ((2 : Fin 3) = 0)), (by decide : ¬ ((2 : Fin 3) = 1)), ↓reduceIte,
        factorCouplingMatrix, Matrix.neg_apply, Matrix.add_apply, neg_add]

/-- Right-inverse lifting of any `4 × r` matrix `M` to a Bob coupling `D : Fin 2 → M_4(ℂ)`
satisfying `factorCouplingMatrix D F = M` whenever `L * F = 1`. -/
def couplingOfFactorMatrix {r : ℕ}
    (L : Matrix (Fin r) (Fin 2 × Fin 4) ℂ)
    (M : Matrix (Fin 4) (Fin r) ℂ) : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i c b => -star ((M * L) b (i, c))

theorem factorCouplingMatrix_couplingOfFactorMatrix {r : ℕ}
    {F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ}
    {L : Matrix (Fin r) (Fin 2 × Fin 4) ℂ} (hLF : L * F = 1)
    (M : Matrix (Fin 4) (Fin r) ℂ) :
    factorCouplingMatrix (couplingOfFactorMatrix L M) F = M := by
  ext b k
  have hsum : (∑ c : Fin 4, (M * L) b (0, c) * F (0, c) k) +
      (∑ c : Fin 4, (M * L) b (1, c) * F (1, c) k) =
      ((M * L) * F) b k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hrw : factorCouplingMatrix (couplingOfFactorMatrix L M) F b k =
      (∑ c : Fin 4, (M * L) b (0, c) * F (0, c) k) +
        (∑ c : Fin 4, (M * L) b (1, c) * F (1, c) k) := by
    simp only [factorCouplingMatrix, couplingOfFactorMatrix, factorBlock,
      Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_neg, star_star, neg_mul, Finset.sum_neg_distrib, ← neg_add, neg_neg]
  rw [hrw, hsum, Matrix.mul_assoc, hLF, Matrix.mul_one]

/-- **Dense Factor-Coupling Transfer Theorem**:
for any left-invertible `F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ` (`L * F = 1`), any `G : Matrix (Fin r) (Fin r) ℂ`,
and *any* topologically dense subset `U ⊆ Matrix (Fin 4) (Fin r) ℂ` (`Dense U`), if
`InSchmidtCone 2 (schurGraphDilate D' (F * G * Fᴴ))` holds whenever `factorCouplingMatrix D' F ∈ U`,
then `InSchmidtCone 2 (schurGraphDilate D (F * G * Fᴴ))` holds for **every** `D : Fin 2 → M_4(ℂ)`. -/
theorem inSchmidtCone_two_schurGraphDilate_of_dense_factorCoupling {r : ℕ}
    {F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ}
    {L : Matrix (Fin r) (Fin 2 × Fin 4) ℂ} (hLF : L * F = 1)
    (G : Matrix (Fin r) (Fin r) ℂ)
    {U : Set (Matrix (Fin 4) (Fin r) ℂ)} (hU : Dense U)
    (hdense : ∀ D' : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ,
      factorCouplingMatrix D' F ∈ U →
      InSchmidtCone 2 (schurGraphDilate D' (F * G * Fᴴ)))
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) :
    InSchmidtCone 2 (schurGraphDilate D (F * G * Fᴴ)) := by
  let M₀ : Matrix (Fin 4) (Fin r) ℂ := factorCouplingMatrix D F
  let V : ℕ → Set (Matrix (Fin 4) (Fin r) ℂ) := fun n =>
    ⋂ b : Fin 4, ⋂ k : Fin r, {M : Matrix (Fin 4) (Fin r) ℂ | ‖M b k - M₀ b k‖ < 1 / ((n : ℝ) + 1)}
  have hV_open : ∀ n : ℕ, IsOpen (V n) := fun n =>
    isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun k => by
      have hc : Continuous fun M : Matrix (Fin 4) (Fin r) ℂ => M b k :=
        (continuous_apply k).comp (continuous_apply b)
      exact isOpen_lt (hc.sub continuous_const).norm continuous_const
  have hM₀_V : ∀ n : ℕ, M₀ ∈ V n := fun n => by
    simp only [V, Set.mem_iInter]
    intro b k
    change ‖M₀ b k - M₀ b k‖ < 1 / ((n : ℝ) + 1)
    rw [sub_self, norm_zero]
    exact one_div_pos.mpr (by positivity)
  have hex_seq : ∀ n : ℕ, ∃ M ∈ U, ∀ (b : Fin 4) (k : Fin r),
      ‖M b k - M₀ b k‖ < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨M, hMV, hMU⟩ := hU.inter_open_nonempty (V n) (hV_open n) ⟨M₀, hM₀_V n⟩
    exact ⟨M, hMU, fun b k => by
      simp only [V, Set.mem_iInter] at hMV
      exact hMV b k⟩
  choose M_seq hM_mem hM_dist using hex_seq
  have hM_entry_tendsto : ∀ (b : Fin 4) (k : Fin r),
      Filter.Tendsto (fun n => M_seq n b k) Filter.atTop (nhds (M₀ b k)) := fun b k => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (hM_dist n b k).trans (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  let D_seq : ℕ → Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
    fun n => couplingOfFactorMatrix L (M_seq n)
  have hSF_tendsto : ∀ (p : Fin 3 × Fin 4) (k : Fin r),
      Filter.Tendsto (fun n => (schurGraphMatrix (D_seq n) * F) p k) Filter.atTop
        (nhds ((schurGraphMatrix D * F) p k)) := by
    intro p k
    simp only [schurGraphMatrix_mul_factor_apply]
    split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · have hEq : ∀ n, factorCouplingMatrix (D_seq n) F = M_seq n := fun n =>
        factorCouplingMatrix_couplingOfFactorMatrix hLF (M_seq n)
      simp only [hEq]
      exact hM_entry_tendsto p.2 k
  have hDil_eq : ∀ D' : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ,
      schurGraphDilate D' (F * G * Fᴴ) =
        (schurGraphMatrix D' * F) * G * (schurGraphMatrix D' * F)ᴴ := fun D' => by
    unfold schurGraphDilate
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hDil_tendsto : Filter.Tendsto
      (fun n => toFlat (schurGraphDilate (D_seq n) (F * G * Fᴴ))) Filter.atTop
      (nhds (toFlat (schurGraphDilate D (F * G * Fᴴ)))) := by
    rw [tendsto_pi_nhds]
    intro ⟨u, v⟩
    simp only [toFlat, hDil_eq, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine tendsto_finsetSum _ fun j _ => Filter.Tendsto.mul ?_ ?_
    · exact tendsto_finsetSum _ fun i _ => (hSF_tendsto u i).mul tendsto_const_nhds
    · exact Complex.continuous_conj.continuousAt.tendsto.comp (hSF_tendsto v j)
  have hmem_all : ∀ n : ℕ,
      toFlat (schurGraphDilate (D_seq n) (F * G * Fᴴ)) ∈
        toFlat '' {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ | InSchmidtCone 2 ρ} := fun n =>
    ⟨_, hdense (D_seq n) (by
      rw [factorCouplingMatrix_couplingOfFactorMatrix hLF]; exact hM_mem n), rfl⟩
  obtain ⟨ρ, hρ_cone, hEq⟩ :=
    (isClosed_inSchmidtConeFlat 2).mem_of_tendsto hDil_tendsto (Filter.Eventually.of_forall hmem_all)
  rwa [toFlat_injective hEq] at hρ_cone

/-! ### Section 3: Unconditional strict-`(6, 5)` Co-Hankel witness nonvanishing & indefiniteness -/

/-- The `5`-dimensional shift subspace vector `((u_0, u_1, u_2, u_3), (v_0, -u_0, -u_1, -u_2))` on
`ℂ² ⊗ ℂ⁴` on which `(pureProj ψ)^{T_B}` is positive semidefinite for every `ψ ∈ ker(hankelEmbed24ᴴ)`. -/
def coHankelPosShiftVec (v₀ : ℂ) (u : Fin 4 → ℂ) : Fin 2 × Fin 4 → ℂ :=
  fun p =>
    if p.1 = 0 then u p.2
    else if p.2 = 0 then v₀
    else if p.2 = 1 then -u 0
    else if p.2 = 2 then -u 1
    else -u 2

/-- **Exact `3`-Square Nonnegativity Identity on `coHankelPosShiftVec` for `ker(hankelEmbed24ᴴ)`**:
for every `ψ` with `hankelEmbed24ᴴ.mulVec ψ = 0` and every `(v₀, u) ∈ ℂ × ℂ⁴`, the negative square
in `rankOne_partialTransposeB_quadForm_sos` vanishes identically and `(pureProj ψ)^{T_B}` evaluates
to a sum of three nonnegative squares. -/
theorem coHankel_quad_partialTransposeB_posShift_sos
    {ψ : Fin 2 × Fin 4 → ℂ} (hψ : hankelEmbed24ᴴ.mulVec ψ = 0)
    (v₀ : ℂ) (u : Fin 4 → ℂ) :
    let c₀ := ψ (0, 1)
    let c₁ := ψ (0, 2)
    let c₂ := ψ (0, 3)
    (star (coHankelPosShiftVec v₀ u) ⬝ᵥ
      (partialTransposeB (pureProj ψ)).mulVec (coHankelPosShiftVec v₀ u)).re =
      Complex.normSq (c₀ * u 1 + c₁ * u 2 + c₂ * u 3) +
      Complex.normSq (-c₀ * v₀ + c₁ * u 0 + c₂ * u 1) +
      2 * Complex.normSq (c₀ * u 0 + c₁ * u 1 + c₂ * u 2) := by
  have hψ_exp := (hankelEmbed24_conjTranspose_mulVec_eq_zero_iff ψ).mp hψ
  let c₀ := ψ (0, 1)
  let c₁ := ψ (0, 2)
  let c₂ := ψ (0, 3)
  change (star (coHankelPosShiftVec v₀ u) ⬝ᵥ
      (partialTransposeB (pureProj ψ)).mulVec (coHankelPosShiftVec v₀ u)).re =
    Complex.normSq (c₀ * u 1 + c₁ * u 2 + c₂ * u 3) +
    Complex.normSq (-c₀ * v₀ + c₁ * u 0 + c₂ * u 1) +
    2 * Complex.normSq (c₀ * u 0 + c₁ * u 1 + c₂ * u 2)
  have h00 : ψ (0, 0) = 0 := by
    have h := congrFun hψ_exp (0, 0)
    simpa [Fin.sum_univ_three, coHankelKerVec] using h
  have h10 : ψ (1, 0) = -c₀ := by
    have h := congrFun hψ_exp (1, 0)
    simpa [Fin.sum_univ_three, coHankelKerVec, c₀] using h
  have h11 : ψ (1, 1) = -c₁ := by
    have h := congrFun hψ_exp (1, 1)
    simpa [Fin.sum_univ_three, coHankelKerVec, c₁] using h
  have h12 : ψ (1, 2) = -c₂ := by
    have h := congrFun hψ_exp (1, 2)
    simpa [Fin.sum_univ_three, coHankelKerVec, c₂] using h
  have h13 : ψ (1, 3) = 0 := by
    have h := congrFun hψ_exp (1, 3)
    simpa [Fin.sum_univ_three, coHankelKerVec] using h
  rw [rankOne_partialTransposeB_quadForm_sos]
  let φ := coHankelPosShiftVec v₀ u
  have hs00 : (∑ b : Fin 4, ψ (0, b) * φ (0, b)) = c₀ * u 1 + c₁ * u 2 + c₂ * u 3 := by
    simp only [Fin.sum_univ_four, h00, φ, coHankelPosShiftVec, ↓reduceIte, c₀, c₁, c₂]
    ring
  have hs11 : (∑ b : Fin 4, ψ (1, b) * φ (1, b)) = -c₀ * v₀ + c₁ * u 0 + c₂ * u 1 := by
    simp only [Fin.sum_univ_four, h10, h11, h12, h13, φ, coHankelPosShiftVec,
      (by decide : ¬ ((1 : Fin 2) = 0)), ↓reduceIte]
    change (-c₀) * v₀ + (-c₁) * (-u 0) + (-c₂) * (-u 1) + 0 * (-u 2) = _
    ring
  have hs01 : (∑ b : Fin 4, ψ (0, b) * φ (1, b)) = -(c₀ * u 0 + c₁ * u 1 + c₂ * u 2) := by
    simp only [Fin.sum_univ_four, h00, φ, coHankelPosShiftVec,
      (by decide : ¬ ((1 : Fin 2) = 0)), ↓reduceIte, c₀, c₁, c₂]
    change 0 * v₀ + c₀ * (-u 0) + c₁ * (-u 1) + c₂ * (-u 2) = _
    ring
  have hs10 : (∑ b : Fin 4, ψ (1, b) * φ (0, b)) = -(c₀ * u 0 + c₁ * u 1 + c₂ * u 2) := by
    simp only [Fin.sum_univ_four, h10, h11, h12, h13, φ, coHankelPosShiftVec, ↓reduceIte]
    ring
  change Complex.normSq (∑ b : Fin 4, ψ (0, b) * φ (0, b)) +
      Complex.normSq (∑ b : Fin 4, ψ (1, b) * φ (1, b)) +
      (1 / 2 : ℝ) * Complex.normSq
        ((∑ b : Fin 4, ψ (0, b) * φ (1, b)) + (∑ b : Fin 4, ψ (1, b) * φ (0, b))) -
      (1 / 2 : ℝ) * Complex.normSq
        ((∑ b : Fin 4, ψ (0, b) * φ (1, b)) - (∑ b : Fin 4, ψ (1, b) * φ (0, b))) = _
  rw [hs00, hs11, hs01, hs10, sub_self, Complex.normSq_zero]
  have h2 : -(c₀ * u 0 + c₁ * u 1 + c₂ * u 2) + -(c₀ * u 0 + c₁ * u 1 + c₂ * u 2) =
      (-2 : ℂ) * (c₀ * u 0 + c₁ * u 1 + c₂ * u 2) := by ring
  rw [h2, Complex.normSq_mul]
  have hns : Complex.normSq (-2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [hns]
  ring

/-- **Strict-`(6, 5)` Co-Hankel Factor Witness Nonvanishing Theorem (`6 + 3 = 9 > 8`)**:
for any left-invertible `6`-column factor `F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ` (`L₆ * F₆ = 1`)
and any nonzero PSD `Q₀` with `Q₀ * hankelEmbed24 = 0`, the `6 × 6` pulled-back witness
`F₆ᴴ * partialTransposeB Q₀ * F₆` is nonzero (and in fact takes a strictly positive value on
`range(F₆) ∩ P_5`). -/
theorem coHankel_factor_witness_ne_zero
    {F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ}
    {L₆ : Matrix (Fin 6) (Fin 2 × Fin 4) ℂ} (hLF₆ : L₆ * F₆ = 1)
    {Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hQ₀_psd : Q₀.PosSemidef) (hQ₀_ne : Q₀ ≠ 0)
    (hQH : Q₀ * hankelEmbed24 = 0) :
    F₆ᴴ * partialTransposeB Q₀ * F₆ ≠ 0 := by
  classical
  obtain ⟨t, ψ, hQ_sum⟩ := (posSemidef_iff_exists_sum_pureProj Q₀).mp hQ₀_psd
  have hex_i₀ : ∃ i₀ : Fin t, ψ i₀ ≠ 0 := by
    by_contra hno; push Not at hno
    apply hQ₀_ne
    rw [hQ_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [hno i, pureProj_zero]
  obtain ⟨i₀, hψ₀_ne⟩ := hex_i₀
  have hψ_ker : ∀ i : Fin t, hankelEmbed24ᴴ.mulVec (ψ i) = 0 := by
    intro i
    ext m
    let h_m : Fin 2 × Fin 4 → ℂ := fun p => hankelEmbed24 p m
    have hQh0 : Q₀.mulVec h_m = 0 := by
      ext p
      have hp := congr_fun (congr_fun hQH p) m
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, h_m] using hp
    have hdot0 : (star h_m ⬝ᵥ Q₀.mulVec h_m).re = 0 := by simp [hQh0]
    have hsum_re : (star h_m ⬝ᵥ Q₀.mulVec h_m).re =
        ∑ j : Fin t, Complex.normSq (star (ψ j) ⬝ᵥ h_m) := by
      rw [hQ_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : star h_m ⬝ᵥ (pureProj (ψ j)).mulVec h_m =
          (star h_m ⬝ᵥ ψ j) * (star (ψ j) ⬝ᵥ h_m) := by
        simp only [pureProj, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      have h2 : star h_m ⬝ᵥ ψ j = star (star (ψ j) ⬝ᵥ h_m) := by simp [dotProduct, mul_comm]
      rw [h1, h2, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum_re] at hdot0
    have hi0 : Complex.normSq (star (ψ i) ⬝ᵥ h_m) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hdot0 i
        (Finset.mem_univ i)
    have hst0 : star (star (ψ i) ⬝ᵥ h_m) = 0 := by
      rw [Complex.normSq_eq_zero.mp hi0, star_zero]
    have heq : star (star (ψ i) ⬝ᵥ h_m) = (hankelEmbed24ᴴ.mulVec (ψ i)) m := by
      simp [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, h_m, mul_comm]
    rw [← heq, hst0]; rfl
  let c₀ := ψ i₀ (0, 1)
  let c₁ := ψ i₀ (0, 2)
  let c₂ := ψ i₀ (0, 3)
  have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra hno; push Not at hno
    apply hψ₀_ne
    rw [(hankelEmbed24_conjTranspose_mulVec_eq_zero_iff (ψ i₀)).mp (hψ_ker i₀)]
    simp [Fin.sum_univ_three, c₀, c₁, c₂, hno.1, hno.2.1, hno.2.2]
  -- Choose an explicit `3`-D linear subspace `P_map : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 4 → ℂ)` inside `P_5`:
  let pFun : (Fin 3 → ℂ) → (Fin 2 × Fin 4 → ℂ) :=
    if c₀ ≠ 0 then fun a => coHankelPosShiftVec (a 0) ![a 1, a 2, 0, 0]
    else if c₁ ≠ 0 then fun a => coHankelPosShiftVec 0 ![a 0, a 1, a 2, 0]
    else fun a => coHankelPosShiftVec 0 ![0, a 0, a 1, a 2]
  let P_map : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 4 → ℂ) :=
    { toFun := pFun
      map_add' := fun a b => by
        dsimp [pFun]
        split_ifs <;>
          (ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;> simp [coHankelPosShiftVec] <;> ring)
      map_smul' := fun r a => by
        dsimp [pFun]
        split_ifs <;>
          (ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;> simp [coHankelPosShiftVec]) }
  have hP_pos : ∀ a : Fin 3 → ℂ, a ≠ 0 →
      0 < (star (P_map a) ⬝ᵥ (partialTransposeB (pureProj (ψ i₀))).mulVec (P_map a)).re := by
    intro a ha_ne
    change 0 < (star (pFun a) ⬝ᵥ (partialTransposeB (pureProj (ψ i₀))).mulVec (pFun a)).re
    by_cases h0 : c₀ ≠ 0
    · have hp : pFun a = coHankelPosShiftVec (a 0) ![a 1, a 2, 0, 0] := by simp [pFun, h0]
      rw [hp, coHankel_quad_partialTransposeB_posShift_sos (hψ_ker i₀)]
      by_contra hle; push Not at hle
      have hn1 := Complex.normSq_nonneg (c₀ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 1 +
        c₁ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 2 + c₂ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 3)
      have hn2 := Complex.normSq_nonneg (-c₀ * a 0 + c₁ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 0 +
        c₂ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 1)
      have hn3 := Complex.normSq_nonneg (c₀ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 0 +
        c₁ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 1 + c₂ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 2)
      have hz1 : c₀ * a 2 = 0 := Complex.normSq_eq_zero.mp
        (by simpa using (by linarith : Complex.normSq (c₀ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 1 +
          c₁ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 2 + c₂ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 3) = 0))
      have ha2 : a 2 = 0 := (mul_eq_zero.mp hz1).resolve_left h0
      have hz3 : c₀ * a 1 + c₁ * a 2 = 0 := Complex.normSq_eq_zero.mp
        (by simpa using (by linarith : Complex.normSq (c₀ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 0 +
          c₁ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 1 + c₂ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 2) = 0))
      rw [ha2, mul_zero, add_zero] at hz3
      have ha1 : a 1 = 0 := (mul_eq_zero.mp hz3).resolve_left h0
      have hz2 : -c₀ * a 0 + c₁ * a 1 + c₂ * a 2 = 0 := Complex.normSq_eq_zero.mp
        (by simpa using (by linarith : Complex.normSq (-c₀ * a 0 +
          c₁ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 0 + c₂ * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 1) = 0))
      rw [ha1, ha2, mul_zero, mul_zero, add_zero, add_zero, neg_mul, neg_eq_zero] at hz2
      have ha0 : a 0 = 0 := (mul_eq_zero.mp hz2).resolve_left h0
      exact ha_ne (funext fun k => by fin_cases k <;> assumption)
    · by_cases h1 : c₁ ≠ 0
      · have hp : pFun a = coHankelPosShiftVec 0 ![a 0, a 1, a 2, 0] := by
          simp [pFun, not_not.mp h0, h1]
        push Not at h0
        rw [hp, coHankel_quad_partialTransposeB_posShift_sos (hψ_ker i₀)]
        by_contra hle; push Not at hle
        have hn1 := Complex.normSq_nonneg (c₀ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 1 +
          c₁ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 2 + c₂ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 3)
        have hn2 := Complex.normSq_nonneg (-c₀ * 0 + c₁ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 0 +
          c₂ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 1)
        have hn3 := Complex.normSq_nonneg (c₀ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 0 +
          c₁ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 1 + c₂ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 2)
        have hz1 : c₁ * a 2 = 0 := Complex.normSq_eq_zero.mp
          (by simpa [c₀, h0] using (by linarith : Complex.normSq (c₀ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 1 +
            c₁ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 2 + c₂ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 3) = 0))
        have ha2 : a 2 = 0 := (mul_eq_zero.mp hz1).resolve_left h1
        have hz3 : c₁ * a 1 + c₂ * a 2 = 0 := Complex.normSq_eq_zero.mp
          (by simpa [c₀, h0] using (by linarith : Complex.normSq (c₀ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 0 +
            c₁ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 1 + c₂ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 2) = 0))
        rw [ha2, mul_zero, add_zero] at hz3
        have ha1 : a 1 = 0 := (mul_eq_zero.mp hz3).resolve_left h1
        have hz2 : c₁ * a 0 + c₂ * a 1 = 0 := Complex.normSq_eq_zero.mp
          (by simpa [c₀, h0] using (by linarith : Complex.normSq (-c₀ * 0 +
            c₁ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 0 + c₂ * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 1) = 0))
        rw [ha1, mul_zero, add_zero] at hz2
        have ha0 : a 0 = 0 := (mul_eq_zero.mp hz2).resolve_left h1
        exact ha_ne (funext fun k => by fin_cases k <;> assumption)
      · have hp : pFun a = coHankelPosShiftVec 0 ![0, a 0, a 1, a 2] := by
          simp [pFun, not_not.mp h0, not_not.mp h1]
        push Not at h0 h1
        have h2 : c₂ ≠ 0 := by
          rcases hc_ne with hc0 | hc1 | hc2
          · exact absurd h0 hc0
          · exact absurd h1 hc1
          · exact hc2
        rw [hp, coHankel_quad_partialTransposeB_posShift_sos (hψ_ker i₀)]
        by_contra hle; push Not at hle
        have hn1 := Complex.normSq_nonneg (c₀ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 1 +
          c₁ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 2 + c₂ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 3)
        have hn2 := Complex.normSq_nonneg (-c₀ * 0 + c₁ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 0 +
          c₂ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 1)
        have hn3 := Complex.normSq_nonneg (c₀ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 0 +
          c₁ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 1 + c₂ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 2)
        have ha2 : a 2 = 0 := (mul_eq_zero.mp (Complex.normSq_eq_zero.mp
          (by simpa [c₀, c₁, h0, h1] using (by linarith : Complex.normSq (c₀ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 1 +
            c₁ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 2 + c₂ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 3) = 0)))).resolve_left h2
        have ha0 : a 0 = 0 := (mul_eq_zero.mp (Complex.normSq_eq_zero.mp
          (by simpa [c₀, c₁, h0, h1] using (by linarith : Complex.normSq (-c₀ * 0 +
            c₁ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 0 + c₂ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 1) = 0)))).resolve_left h2
        have ha1 : a 1 = 0 := (mul_eq_zero.mp (Complex.normSq_eq_zero.mp
          (by simpa [c₀, c₁, h0, h1] using (by linarith : Complex.normSq (c₀ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 0 +
            c₁ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 1 + c₂ * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 2) = 0)))).resolve_left h2
        exact ha_ne (funext fun k => by fin_cases k <;> assumption)
  -- Intersect `range(F₆)` (`dim = 6`) with `range(P_map)` (`dim = 3`) inside `ℂ² ⊗ ℂ⁴` (`dim = 8`):
  let diffMap : ((Fin 6 → ℂ) × (Fin 3 → ℂ)) →ₗ[ℂ] (Fin 2 × Fin 4 → ℂ) :=
    { toFun := fun x => F₆.mulVec x.1 - P_map x.2
      map_add' := fun x y => by simp [Matrix.mulVec_add, map_add]; abel
      map_smul' := fun r x => by simp [Matrix.mulVec_smul, map_smul, smul_sub] }
  have hrn := LinearMap.finrank_range_add_finrank_ker diffMap
  have hdom : Module.finrank ℂ ((Fin 6 → ℂ) × (Fin 3 → ℂ)) = 9 := by
    rw [Module.finrank_prod]; simp
  have hcod : Module.finrank ℂ (LinearMap.range diffMap) ≤ 8 := by
    calc Module.finrank ℂ (LinearMap.range diffMap)
        ≤ Module.finrank ℂ (Fin 2 × Fin 4 → ℂ) := Submodule.finrank_le _
      _ = 8 := by simp
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker diffMap) := by omega
  have hex_ker : ∃ x ∈ LinearMap.ker diffMap, x ≠ 0 := by
    by_contra hno; push Not at hno
    have hbot : LinearMap.ker diffMap = ⊥ := (Submodule.eq_bot_iff _).mpr hno
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨⟨w, a⟩, hwa_ker, hwa_ne⟩ := hex_ker
  have hFw_eq : F₆.mulVec w = P_map a := sub_eq_zero.mp hwa_ker
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hwa_ne
    have hFw0 : F₆.mulVec w = 0 := by rw [hFw_eq, ha0, map_zero]
    have hw0 : w = 0 := by
      have h1 : (L₆ * F₆).mulVec w = 0 := by rw [← Matrix.mulVec_mulVec, hFw0, Matrix.mulVec_zero]
      rwa [hLF₆, Matrix.one_mulVec] at h1
    exact Prod.ext hw0 ha0
  -- All terms `j ∈ Fin t` in `Q₀ = ∑ j, pureProj (ψ j)` are `≥ 0` on `P_map a`, and `i₀` is `> 0`!
  have hterm_nn : ∀ j : Fin t,
      0 ≤ (star (P_map a) ⬝ᵥ (partialTransposeB (pureProj (ψ j))).mulVec (P_map a)).re := by
    intro j
    change 0 ≤ (star (pFun a) ⬝ᵥ (partialTransposeB (pureProj (ψ j))).mulVec (pFun a)).re
    by_cases h0 : c₀ ≠ 0
    · have hp : pFun a = coHankelPosShiftVec (a 0) ![a 1, a 2, 0, 0] := by
        simp [pFun, h0]
      rw [hp, coHankel_quad_partialTransposeB_posShift_sos (hψ_ker j)]
      nlinarith [Complex.normSq_nonneg (ψ j (0, 1) * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 1 +
          ψ j (0, 2) * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 2 + ψ j (0, 3) * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 3),
        Complex.normSq_nonneg (-ψ j (0, 1) * a 0 + ψ j (0, 2) * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 0 +
          ψ j (0, 3) * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 1),
        Complex.normSq_nonneg (ψ j (0, 1) * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 0 +
          ψ j (0, 2) * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 1 + ψ j (0, 3) * (![a 1, a 2, 0, 0] : Fin 4 → ℂ) 2)]
    · by_cases h1 : c₁ ≠ 0
      · have hp : pFun a = coHankelPosShiftVec 0 ![a 0, a 1, a 2, 0] := by
          simp [pFun, not_not.mp h0, h1]
        rw [hp, coHankel_quad_partialTransposeB_posShift_sos (hψ_ker j)]
        nlinarith [Complex.normSq_nonneg (ψ j (0, 1) * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 1 +
            ψ j (0, 2) * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 2 + ψ j (0, 3) * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 3),
          Complex.normSq_nonneg (-ψ j (0, 1) * 0 + ψ j (0, 2) * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 0 +
            ψ j (0, 3) * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 1),
          Complex.normSq_nonneg (ψ j (0, 1) * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 0 +
            ψ j (0, 2) * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 1 + ψ j (0, 3) * (![a 0, a 1, a 2, 0] : Fin 4 → ℂ) 2)]
      · have hp : pFun a = coHankelPosShiftVec 0 ![0, a 0, a 1, a 2] := by
          simp [pFun, not_not.mp h0, not_not.mp h1]
        rw [hp, coHankel_quad_partialTransposeB_posShift_sos (hψ_ker j)]
        nlinarith [Complex.normSq_nonneg (ψ j (0, 1) * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 1 +
            ψ j (0, 2) * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 2 + ψ j (0, 3) * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 3),
          Complex.normSq_nonneg (-ψ j (0, 1) * 0 + ψ j (0, 2) * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 0 +
            ψ j (0, 3) * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 1),
          Complex.normSq_nonneg (ψ j (0, 1) * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 0 +
            ψ j (0, 2) * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 1 + ψ j (0, 3) * (![0, a 0, a 1, a 2] : Fin 4 → ℂ) 2)]
  have hQ_pos : 0 < (star (F₆.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₆.mulVec w)).re := by
    rw [hFw_eq]
    have hpt_sum : partialTransposeB Q₀ = ∑ j : Fin t, partialTransposeB (pureProj (ψ j)) := by
      rw [hQ_sum]; ext ⟨i, b⟩ ⟨k, d⟩; simp [partialTransposeB, Matrix.sum_apply]
    rw [hpt_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i₀,
        (star (P_map a) ⬝ᵥ (partialTransposeB (pureProj (ψ j))).mulVec (P_map a)).re :=
      Finset.sum_nonneg fun j _ => hterm_nn j
    have hi₀_pos := hP_pos a ha_ne
    linarith
  intro hJ0
  have hquad0 : star (F₆.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₆.mulVec w) = 0 := by
    calc star (F₆.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₆.mulVec w)
        = star w ⬝ᵥ (F₆ᴴ * partialTransposeB Q₀ * F₆).mulVec w := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec]
      _ = 0 := by rw [hJ0, Matrix.zero_mulVec, dotProduct_zero]
  rw [hquad0, Complex.zero_re] at hQ_pos
  exact lt_irrefl 0 hQ_pos

/-! ### Section 4: Bottom-`4` eigenvalue sum negativity, hyperplane right-inverse `R_{z, p}`, & coordinate-drift-free dense Low-Morse Master Reduction -/

/-- **Bottom-`4` Eigenvalue Sum Negativity Theorem**:
for any nonzero Hermitian matrix `M` on `α` (`5 ≤ Fintype.card α`) with `M.trace.re = 0`, any `4`
indices `S` (`S.card = 4`) whose eigenvalues bound all remaining eigenvalues from below satisfy
`(∑ i ∈ S, hM.eigenvalues i) < 0`. -/
theorem sum_four_bottom_eigenvalues_neg_of_trace_zero {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α)
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (hne : M ≠ 0) (htr : M.trace.re = 0)
    {S : Finset α} (hS_card : S.card = 4)
    (hbot : ∀ i ∈ S, ∀ j ∉ S, hM.eigenvalues i ≤ hM.eigenvalues j) :
    (∑ i ∈ S, hM.eigenvalues i) < 0 := by
  have htr_sum : (∑ i : α, hM.eigenvalues i) = M.trace.re := by
    have h1 : M.trace = ∑ i : α, ((hM.eigenvalues i : ℝ) : ℂ) := hM.trace_eq_sum_eigenvalues
    rw [h1, Complex.re_sum]; simp
  have hsum_all : (∑ i ∈ S, hM.eigenvalues i) + (∑ j ∈ Finset.univ \ S, hM.eigenvalues j) = 0 := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), htr_sum, htr]
  have hcomp_card : 1 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_card]; omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i_max, hi_max_mem, hi_max_ge⟩ := S.exists_max_image hM.eigenvalues hS_ne
  by_cases hpos : 0 < hM.eigenvalues i_max
  · have hcomp_ge : ((Finset.univ \ S).card : ℝ) * hM.eigenvalues i_max ≤
        ∑ j ∈ Finset.univ \ S, hM.eigenvalues j := by
      calc ((Finset.univ \ S).card : ℝ) * hM.eigenvalues i_max
          = ∑ _j ∈ Finset.univ \ S, hM.eigenvalues i_max := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ \ S, hM.eigenvalues j :=
          Finset.sum_le_sum fun j hj => hbot i_max hi_max_mem j (Finset.mem_sdiff.mp hj).2
    have h1 : 1 * hM.eigenvalues i_max ≤ ((Finset.univ \ S).card : ℝ) * hM.eigenvalues i_max := by
      have hc1 : (1 : ℝ) ≤ ((Finset.univ \ S).card : ℝ) := by exact_mod_cast hcomp_card
      exact mul_le_mul_of_nonneg_right hc1 (le_of_lt hpos)
    linarith
  · push Not at hpos
    have hall_np : ∀ i ∈ S, hM.eigenvalues i ≤ 0 := fun i hi => (hi_max_ge i hi).trans hpos
    have h1_le := one_le_negEigCount_of_ne_zero_trace_nonpos hM hne (le_of_eq htr)
    obtain ⟨k, hk_filt⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1_le)
    have hk_neg : hM.eigenvalues k < 0 := (Finset.mem_filter.mp hk_filt).2
    by_cases hkS : k ∈ S
    · have hsub : (∑ i ∈ S.erase k, hM.eigenvalues i) ≤ 0 :=
        Finset.sum_nonpos fun i hi => hall_np i (Finset.mem_of_mem_erase hi)
      rw [← Finset.add_sum_erase S hM.eigenvalues hkS]; linarith
    · obtain ⟨i₀, hi₀S⟩ := hS_ne
      have hi₀_neg : hM.eigenvalues i₀ < 0 := lt_of_le_of_lt (hbot i₀ hi₀S k hkS) hk_neg
      have hsub : (∑ i ∈ S.erase i₀, hM.eigenvalues i) ≤ 0 :=
        Finset.sum_nonpos fun i hi => hall_np i (Finset.mem_of_mem_erase hi)
      rw [← Finset.add_sum_erase S hM.eigenvalues hi₀S]; linarith

/-- Rational normal moment curve `m(z) = (1, z, z², z³, z⁴)` in `ker(-z H_0 + H_1)`. -/
def hankelMomentVec (z : ℂ) : Fin 5 → ℂ :=
  ![1, z, z ^ 2, z ^ 3, z ^ 4]

/-- Polynomial lower-triangular `5 × 4` right inverse `R_z` satisfying `(-z H_0 + H_1) R_z = I_4`. -/
def hankelRightInv (z : ℂ) : Matrix (Fin 5) (Fin 4) ℂ :=
  ![![0, 0, 0, 0],
    ![1, 0, 0, 0],
    ![z, 1, 0, 0],
    ![z ^ 2, z, 1, 0],
    ![z ^ 3, z ^ 2, z, 1]]

theorem hankelPencil_mulVec_momentVec (z : ℂ) :
    ((-z) • factorBlock hankelEmbed24 0 + factorBlock hankelEmbed24 1).mulVec
      (hankelMomentVec z) = 0 := by
  ext b
  fin_cases b <;>
    simp [factorBlock, hankelEmbed24, hankelMomentVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five] <;>
    ring

theorem hankelPencil_mul_hankelRightInv (z : ℂ) :
    ((-z) • factorBlock hankelEmbed24 0 + factorBlock hankelEmbed24 1) * hankelRightInv z = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases a <;> fin_cases b <;>
    simp [factorBlock, hankelEmbed24, hankelRightInv] <;>
    ring

/-- Hyperplane-projected `5 × 4` right inverse
`R_{z, p} w := R_z w - ((pᴴ R_z w) / (pᴴ m(z))) • m(z)` mapping `ℂ⁴ → p⊥`. -/
noncomputable def hankelHyperplaneRightInv (z : ℂ) (p : Fin 5 → ℂ) : Matrix (Fin 5) (Fin 4) ℂ :=
  let c : Fin 4 → ℂ := fun j => (star p ⬝ᵥ fun k => hankelRightInv z k j) / (star p ⬝ᵥ hankelMomentVec z)
  fun k j => hankelRightInv z k j - hankelMomentVec z k * c j

theorem star_dotProduct_hankelHyperplaneRightInv_mulVec
    (z : ℂ) {p : Fin 5 → ℂ} (hp : star p ⬝ᵥ hankelMomentVec z ≠ 0) (w : Fin 4 → ℂ) :
    star p ⬝ᵥ (hankelHyperplaneRightInv z p).mulVec w = 0 := by
  have hrw : (hankelHyperplaneRightInv z p).mulVec w =
      (hankelRightInv z).mulVec w -
        ((star p ⬝ᵥ (hankelRightInv z).mulVec w) / (star p ⬝ᵥ hankelMomentVec z)) •
          hankelMomentVec z := by
    ext k
    simp only [hankelHyperplaneRightInv, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hrw, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hp, sub_self]

theorem hankelPencil_mul_hankelHyperplaneRightInv
    (z : ℂ) (p : Fin 5 → ℂ) :
    ((-z) • factorBlock hankelEmbed24 0 + factorBlock hankelEmbed24 1) *
      hankelHyperplaneRightInv z p = 1 := by
  let P := (-z) • factorBlock hankelEmbed24 0 + factorBlock hankelEmbed24 1
  have hPm : P.mulVec (hankelMomentVec z) = 0 := hankelPencil_mulVec_momentVec z
  have hPR : P * hankelRightInv z = 1 := hankelPencil_mul_hankelRightInv z
  ext a b
  have hcol : (P * hankelHyperplaneRightInv z p) a b =
      (P * hankelRightInv z) a b -
        (P.mulVec (hankelMomentVec z)) a *
          ((star p ⬝ᵥ fun k => hankelRightInv z k b) / (star p ⬝ᵥ hankelMomentVec z)) := by
    have h1 : (P * hankelHyperplaneRightInv z p) a b =
        ∑ k : Fin 5, P a k * (hankelRightInv z k b -
          hankelMomentVec z k *
            ((star p ⬝ᵥ fun m => hankelRightInv z m b) / (star p ⬝ᵥ hankelMomentVec z))) := by
      rw [Matrix.mul_apply]; rfl
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  change (P * hankelHyperplaneRightInv z p) a b = (1 : Matrix (Fin 4) (Fin 4) ℂ) a b
  rw [hcol, hPR, hPm, Pi.zero_apply, zero_mul, sub_zero]

/-- **Hyperplane Right-Inverse Eigenvector `SR ≤ 2` Theorem (`M_2 R_{z, p} w = s w ⟹ y ∈ X_{M_2} ∩ p⊥`)**:
every eigenvector `w : Fin 4 → ℂ` of `factorCouplingMatrix D hankelEmbed24 * hankelHyperplaneRightInv z p`
with eigenvalue `s ∈ ℂ` maps via `y = (hankelHyperplaneRightInv z p).mulVec w` to a vector in `p⊥`
whose dilated image `(schurGraphMatrix D).mulVec (hankelEmbed24.mulVec y)` has Schmidt rank `≤ 2`. -/
theorem hasSchmidtRankAtMost_two_of_eigenvector_hankelHyperplaneRightInv
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (z : ℂ) (p : Fin 5 → ℂ) {w : Fin 4 → ℂ} {s : ℂ}
    (heig : (factorCouplingMatrix D hankelEmbed24 * hankelHyperplaneRightInv z p).mulVec w =
      s • w) :
    let y := (hankelHyperplaneRightInv z p).mulVec w
    HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (hankelEmbed24.mulVec y)) := by
  intro y
  rw [hasSchmidtRankAtMost_two_fin3_iff]
  let a : Fin 3 → ℂ := ![-z * s, s, -1]
  have ha_ne : a ≠ 0 := fun h => by simpa [a] using congrFun h 2
  refine ⟨a, ha_ne, fun b => ?_⟩
  have hSF : ∀ (i : Fin 3) (c : Fin 4),
      (schurGraphMatrix D).mulVec (hankelEmbed24.mulVec y) (i, c) =
        ((schurGraphMatrix D * hankelEmbed24).mulVec y) (i, c) := fun i c => by
    rw [Matrix.mulVec_mulVec]
  rw [hSF 0 b, hSF 1 b, hSF 2 b]
  have hr0 : ((schurGraphMatrix D * hankelEmbed24).mulVec y) (0, b) =
      (factorBlock hankelEmbed24 0).mulVec y b := by
    simp [Matrix.mulVec, dotProduct, schurGraphMatrix_mul_factor_apply]
  have hr1 : ((schurGraphMatrix D * hankelEmbed24).mulVec y) (1, b) =
      (factorBlock hankelEmbed24 1).mulVec y b := by
    simp [Matrix.mulVec, dotProduct, schurGraphMatrix_mul_factor_apply]
  have hr2 : ((schurGraphMatrix D * hankelEmbed24).mulVec y) (2, b) =
      (factorCouplingMatrix D hankelEmbed24).mulVec y b := by
    simp [Matrix.mulVec, dotProduct, schurGraphMatrix_mul_factor_apply]
  rw [hr0, hr1, hr2]
  have hP_id : ((-z) • factorBlock hankelEmbed24 0 + factorBlock hankelEmbed24 1).mulVec y = w := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, hankelPencil_mul_hankelHyperplaneRightInv, Matrix.one_mulVec]
  have hP_b := congrFun hP_id b
  have hM_b : (factorCouplingMatrix D hankelEmbed24).mulVec y b = s * w b := by
    have h1 := congrFun heig b
    rw [← Matrix.mulVec_mulVec] at h1
    simpa [y] using h1
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hP_b
  dsimp [a]
  rw [hM_b]
  linear_combination s * hP_b

/-- **Unified `4`-Dimensional Subspace Pencil Eigenvector `SR ≤ 2` Theorem (`r = 5` & `r = 6`)**:
for any `r : ℕ`, any factor `F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ`, and any `4`-column subspace
frame `B₄ : Matrix (Fin r) (Fin 4) ℂ` (e.g., the bottom-`4` eigenspace of `Fᴴ * Q₀^{T_B} * F`),
every generalized eigenvector `x : Fin 4 → ℂ` solving
`((factorBlock F 0 * B₄) + z • (factorBlock F 1 * B₄)).mulVec x = s • ((factorCouplingMatrix D F * B₄).mulVec x)`
maps via `w = B₄.mulVec x` to a vector with `HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F.mulVec w))`. -/
theorem hasSchmidtRankAtMost_two_of_fourCol_pencil {r : ℕ}
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ)
    (B₄ : Matrix (Fin r) (Fin 4) ℂ)
    (z s : ℂ) (x : Fin 4 → ℂ)
    (heig : ((factorBlock F 0 * B₄) + z • (factorBlock F 1 * B₄)).mulVec x =
      s • ((factorCouplingMatrix D F * B₄).mulVec x)) :
    HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F.mulVec (B₄.mulVec x))) := by
  let w := B₄.mulVec x
  rw [hasSchmidtRankAtMost_two_fin3_iff]
  let a : Fin 3 → ℂ := ![1, z, -s]
  have ha_ne : a ≠ 0 := fun h => by simpa [a] using congrFun h 0
  refine ⟨a, ha_ne, fun b => ?_⟩
  have hSF : ∀ (i : Fin 3) (c : Fin 4),
      (schurGraphMatrix D).mulVec (F.mulVec w) (i, c) =
        ((schurGraphMatrix D * F).mulVec w) (i, c) := fun i c => by
    rw [Matrix.mulVec_mulVec]
  rw [hSF 0 b, hSF 1 b, hSF 2 b]
  have hr0 : ((schurGraphMatrix D * F).mulVec w) (0, b) = (factorBlock F 0 * B₄).mulVec x b := by
    change ((schurGraphMatrix D * F).mulVec (B₄.mulVec x)) (0, b) = _
    have h1 : ((schurGraphMatrix D * F).mulVec (B₄.mulVec x)) (0, b) =
        (factorBlock F 0).mulVec (B₄.mulVec x) b := by
      simp [Matrix.mulVec, dotProduct, schurGraphMatrix_mul_factor_apply]
    rw [h1, Matrix.mulVec_mulVec]
  have hr1 : ((schurGraphMatrix D * F).mulVec w) (1, b) = (factorBlock F 1 * B₄).mulVec x b := by
    change ((schurGraphMatrix D * F).mulVec (B₄.mulVec x)) (1, b) = _
    have h1 : ((schurGraphMatrix D * F).mulVec (B₄.mulVec x)) (1, b) =
        (factorBlock F 1).mulVec (B₄.mulVec x) b := by
      simp [Matrix.mulVec, dotProduct, schurGraphMatrix_mul_factor_apply]
    rw [h1, Matrix.mulVec_mulVec]
  have hr2 : ((schurGraphMatrix D * F).mulVec w) (2, b) =
      (factorCouplingMatrix D F * B₄).mulVec x b := by
    change ((schurGraphMatrix D * F).mulVec (B₄.mulVec x)) (2, b) = _
    have h1 : ((schurGraphMatrix D * F).mulVec (B₄.mulVec x)) (2, b) =
        (factorCouplingMatrix D F).mulVec (B₄.mulVec x) b := by
      simp [Matrix.mulVec, dotProduct, schurGraphMatrix_mul_factor_apply]
    rw [h1, Matrix.mulVec_mulVec]
  rw [hr0, hr1, hr2]
  have hb := congrFun heig b
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hb
  dsimp [a]
  linear_combination hb

/-- **Coordinate-Drift-Free Dense Low-Morse (`1 ≤ negEigCount ≤ 2`) Master Reduction of
Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
for *any* topologically dense subset `U₅ ⊆ Matrix (Fin 4) (Fin 5) ℂ` and *any* family of
topologically dense subsets `U₆ F₆ ⊆ Matrix (Fin 4) (Fin 6) ℂ`, eliminating `(A_loc, B_loc)`
drift along fixed-factor descent (`inSchmidtCone_two_schurGraphDilate_of_fixed_factor_ppt_descent`)
and establishing `1 ≤ negEigCount hJ₆` on strict-`(6, 5)` Co-Hankel states
(`coHankel_factor_witness_ne_zero`), Yang–Leung–Tang Question 3.9 reduces unconditionally to
witness negativity for `1 ≤ negEigCount ≤ 2` traceless whitened witnesses with `M_2 ∈ U₅` (Hankel)
and `N_2 ∈ U₆ F₆` (strict-`(6, 5)` Co-Hankel). -/
theorem qutritQuquartQuestion39_of_dense_lowMorse_hankel_and_strictCoHankel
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
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) := by
  -- Step 1: Settle ALL Hankel PPT states `hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ` for ALL `D`!
  have hhankel_all : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (K₅₀ K₅₀_inv : Matrix (Fin 5) (Fin 5) ℂ),
      K₅₀ * K₅₀_inv = 1 → K₅₀_inv * K₅₀ = 1 →
      let τ₀ := hankelEmbed24 * (K₅₀ * K₅₀ᴴ) * hankelEmbed24ᴴ
      IsPPT τ₀ → InSchmidtCone 2 (schurGraphDilate D τ₀) := by
    intro D K₅₀ K₅₀_inv _ _ τ₀ hPPT₀
    refine inSchmidtCone_two_schurGraphDilate_of_dense_factorCoupling
      hankelLeftInv24_mul_hankelEmbed24 (K₅₀ * K₅₀ᴴ) hU₅ ?_ D
    intro D' hD'_U
    refine inSchmidtCone_two_schurGraphDilate_of_fixed_factor_ppt_descent D'
      hankelLeftInv24_mul_hankelEmbed24
      (fun τ hP hr4 => inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D' hP (Or.inl hr4))
      ?_ (K₅₀ * K₅₀ᴴ) hPPT₀
    intro K₅ K₅_inv hK1 hK2 τ hP hnot_sep hpt4
    have hr4 : ¬ HasOperatorRankAtMost 4 τ := fun h4 =>
      hnot_sep (isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four hP (Or.inl h4))
    refine exists_ppt_descent_of_forall_ker_pt_witness_neg D' hP hr4 ?_
    intro Q₀ hQ₀_psd hQ₀_ne hQ₀_ker
    let F₅ : Matrix (Fin 2 × Fin 4) (Fin 5) ℂ := hankelEmbed24 * K₅
    let L₅ : Matrix (Fin 5) (Fin 2 × Fin 4) ℂ := K₅_inv * hankelLeftInv24
    have hLF₅ : L₅ * F₅ = 1 := by
      dsimp [L₅, F₅]
      calc (K₅_inv * hankelLeftInv24) * (hankelEmbed24 * K₅)
          = K₅_inv * (hankelLeftInv24 * hankelEmbed24) * K₅ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hankelLeftInv24_mul_hankelEmbed24, Matrix.mul_one, hK2]
    have hτL₅ : τ * L₅ᴴ = F₅ := by
      have hFF₅ : F₅ * F₅ᴴ = τ := by
        dsimp [F₅, τ]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      calc τ * L₅ᴴ = (F₅ * F₅ᴴ) * L₅ᴴ := by rw [← hFF₅]
        _ = F₅ * (F₅ᴴ * L₅ᴴ) := by rw [Matrix.mul_assoc]
        _ = F₅ * (L₅ * F₅)ᴴ := by rw [← Matrix.conjTranspose_mul]
        _ = F₅ := by rw [hLF₅, Matrix.conjTranspose_one, Matrix.mul_one]
    have hJt_eq : F₅ᴴ * partialTransposeB Q₀ * F₅ =
        K₅ᴴ * (hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24) * K₅ := by
      dsimp [F₅]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    obtain ⟨hJt_h0, hJt_ne0, hJt_tr0⟩ :=
      hankel_whitened_witness_ne_zero_and_trace_zero hK1 hQ₀_psd hQ₀_ne hQ₀_ker
    have hJ₅ : (F₅ᴴ * partialTransposeB Q₀ * F₅).IsHermitian := by rwa [hJt_eq]
    have hJ₅_ne : F₅ᴴ * partialTransposeB Q₀ * F₅ ≠ 0 := by rwa [hJt_eq]
    have hJ₅_tr : (F₅ᴴ * partialTransposeB Q₀ * F₅).trace = 0 := by rwa [hJt_eq]
    have h1_le : 1 ≤ negEigCount hJ₅ :=
      one_le_negEigCount_of_ne_zero_trace_nonpos hJ₅ hJ₅_ne (by rw [hJ₅_tr, Complex.zero_re])
    have hex_w : ∃ w : Fin 5 → ℂ,
        HasSchmidtRankAtMost 2 ((schurGraphMatrix D').mulVec (F₅.mulVec w)) ∧
        (star (F₅.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₅.mulVec w)).re < 0 := by
      by_cases h3 : 3 ≤ negEigCount hJ₅
      · exact exists_factor_sr_le_two_neg_of_three_le_negEigCount D' F₅ Q₀ hJ₅ h3
      · exact hhankel_low D' hD'_U K₅ K₅_inv hK1 hK2 hP hnot_sep hpt4 Q₀ hQ₀_psd hQ₀_ne hQ₀_ker
          hJ₅ hJ₅_ne hJ₅_tr h1_le (by omega)
    obtain ⟨w, hsr_w, hneg_w⟩ := hex_w
    have hτw₅ : τ.mulVec (L₅ᴴ.mulVec w) = F₅.mulVec w := by rw [Matrix.mulVec_mulVec, hτL₅]
    exact ⟨L₅ᴴ.mulVec w, by rwa [hτw₅], by rwa [hτw₅]⟩
  -- Consequence of Step 1: EVERY `2 ⊗ 4` `IsPPT` operator of rank `≤ 5` lies in `InSchmidtCone 2` under ANY `D`!
  have hrank5_all : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → HasOperatorRankAtMost 5 τ → InSchmidtCone 2 (schurGraphDilate D τ) := by
    intro D τ hPPT hr5
    by_cases hsep : IsSeparable τ
    · exact inSchmidtCone_two_schurGraphDilate_of_isSeparable D hsep
    · obtain ⟨A_loc, A_inv, B_loc, B_inv, K₅, K₅_inv, hA1, hA2, hB1, hB2, hK1, hK2, hEq⟩ :=
        exists_hankel_cholesky_of_isPPT_rank_five hPPT hsep hr5
      let τ₀ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
      have hP₀ : IsPPT τ₀ := by dsimp [τ₀]; rw [← hEq]; exact isPPT_localCongruence A_loc B_loc hPPT
      have hrec : τ = localCongruence A_inv B_inv τ₀ := by
        dsimp [τ₀]; rw [← hEq]; unfold localCongruence
        have hK : kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc = 1 := by
          rw [kroneckerMap_mul, hA2, hB2, kroneckerMap_one]
        calc τ = (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc) * τ *
                (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc)ᴴ := by
                rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      have hdec : localCongruence A_inv B_inv τ₀ =
          localCongruence A_inv (1 : Matrix (Fin 4) (Fin 4) ℂ)
            (localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) B_inv τ₀) := by
        unfold localCongruence
        have hK : kroneckerMap A_inv (1 : Matrix (Fin 4) (Fin 4) ℂ) *
            kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) B_inv = kroneckerMap A_inv B_inv := by
          rw [kroneckerMap_mul, Matrix.mul_one, Matrix.one_mul]
        calc kroneckerMap A_inv B_inv * τ₀ * (kroneckerMap A_inv B_inv)ᴴ
            = (kroneckerMap A_inv 1 * kroneckerMap 1 B_inv) * τ₀ *
                (kroneckerMap A_inv 1 * kroneckerMap 1 B_inv)ᴴ := by rw [hK]
          _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hrec, hdec]
      refine (inSchmidtCone_schurGraphDilate_localCongruence_left_iff D hA1 _).mpr ?_
      refine (inSchmidtCone_schurGraphDilate_localCongruence_right_iff _ hB2 hB1 τ₀).mpr ?_
      exact hhankel_all _ K₅ K₅_inv hK1 hK2 hP₀
  -- Step 2: Settle ALL Co-Hankel PPT states of rank `≤ 6` via fixed-factor descent (`m = 5`)!
  refine qutritQuquartQuestion39_of_hankel_and_coHankel
    (fun D K₅ K₅_inv hK1 hK2 hP _ => hhankel_all D K₅ K₅_inv hK1 hK2 hP) ?_
  intro D K₅₀ K₅₀_inv hK01 hK02 τ₀ hPPT₀ hr6₀
  by_cases hr5₀ : HasOperatorRankAtMost 5 τ₀
  · exact hrank5_all D τ₀ hPPT₀ hr5₀
  · -- Extract full-rank `6 × 8` factor `F₆ * F₆ᴴ = τ₀` with `L₆ * F₆ = 1`:
    have hle6 : posEigCount hPPT₀.1.isHermitian ≤ 6 :=
      posEigCount_le_of_hasOperatorRankAtMost hPPT₀.1 hr6₀
    have hgt5 : 5 < posEigCount hPPT₀.1.isHermitian := by
      by_contra hle5; exact hr5₀ (hasOperatorRankAtMost_of_posEigCount_le hPPT₀.1 (by omega))
    have heq6 : posEigCount hPPT₀.1.isHermitian = 6 := by omega
    let U_τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
      (hPPT₀.1.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
    let e_τ : Fin 2 × Fin 4 → ℝ := hPPT₀.1.isHermitian.eigenvalues
    have he_nn : ∀ p, 0 ≤ e_τ p := hPPT₀.1.eigenvalues_nonneg
    have hUhU : U_τᴴ * U_τ = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hPPT₀.1.isHermitian.eigenvectorUnitary.2
    have hspec : τ₀ = U_τ * Matrix.diagonal (RCLike.ofReal ∘ e_τ) * U_τᴴ := by
      have h := hPPT₀.1.isHermitian.spectral_theorem
      simpa [U_τ, e_τ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
    let S_τ : Finset (Fin 2 × Fin 4) := Finset.univ.filter fun p => 0 < e_τ p
    have hcard : Fintype.card S_τ = 6 := by rw [Fintype.card_coe]; exact heq6
    let eS : Fin 6 ≃ S_τ := (Fintype.equivFinOfCardEq hcard).symm
    let F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ :=
      fun p a => ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * U_τ p (eS a).1
    let L₆ : Matrix (Fin 6) (Fin 2 × Fin 4) ℂ :=
      fun a p => (((Real.sqrt (e_τ (eS a).1))⁻¹ : ℝ) : ℂ) * star (U_τ p (eS a).1)
    have hFF₆ : F₆ * F₆ᴴ = τ₀ := by
      ext p q
      rw [Matrix.mul_apply]
      have hsum1 : (∑ a : Fin 6, F₆ p a * (F₆ᴴ) a q) =
          ∑ x : S_τ, ((e_τ x.1 : ℝ) : ℂ) * U_τ p x.1 * star (U_τ q x.1) := by
        rw [← Equiv.sum_comp eS (fun x : S_τ => ((e_τ x.1 : ℝ) : ℂ) * U_τ p x.1 * star (U_τ q x.1))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.conjTranspose_apply, star_mul']
        have hst : star ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) =
            ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
        rw [hst]
        have hsq : ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) =
            ((e_τ (eS a).1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (he_nn _)]
        calc ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * U_τ p (eS a).1 *
                (((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * star (U_τ q (eS a).1))
            = (((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ)) *
                U_τ p (eS a).1 * star (U_τ q (eS a).1) := by ring
          _ = ((e_τ (eS a).1 : ℝ) : ℂ) * U_τ p (eS a).1 * star (U_τ q (eS a).1) := by rw [hsq]
      rw [hsum1, Finset.sum_coe_sort S_τ (fun y => ((e_τ y : ℝ) : ℂ) * U_τ p y * star (U_τ q y))]
      have hsum_all : (∑ y ∈ S_τ, ((e_τ y : ℝ) : ℂ) * U_τ p y * star (U_τ q y)) =
          ∑ y : Fin 2 × Fin 4, ((e_τ y : ℝ) : ℂ) * U_τ p y * star (U_τ q y) := by
        refine Finset.sum_subset (Finset.subset_univ S_τ) fun y _ hy_not => ?_
        have hey0 : e_τ y = 0 :=
          le_antisymm (not_lt.mp fun h => hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
            (he_nn y)
        simp [hey0]
      rw [hsum_all]
      conv_rhs => rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Matrix.conjTranspose_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun y _ => congr_arg (· * star (U_τ q y)) (mul_comm _ _)
    have hLF₆ : L₆ * F₆ = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      have hsum : (∑ p : Fin 2 × Fin 4, L₆ a p * F₆ p b) =
          (((Real.sqrt (e_τ (eS a).1))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (e_τ (eS b).1) : ℝ) : ℂ) *
            (U_τᴴ * U_τ) (eS a).1 (eS b).1 := by
        simp only [L₆, F₆, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsum, hUhU, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        have hpos : 0 < e_τ (eS a).1 := (Finset.mem_filter.mp (eS a).2).2
        have hne : (Real.sqrt (e_τ (eS a).1) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
        simp [inv_mul_cancel₀ hne]
      · have hne_idx : (eS a).1 ≠ (eS b).1 := fun h => hab (eS.injective (Subtype.ext h))
        simp [hab, hne_idx]
    have hτL₆ : (F₆ * F₆ᴴ) * L₆ᴴ = F₆ := by
      calc (F₆ * F₆ᴴ) * L₆ᴴ = F₆ * (L₆ * F₆)ᴴ := by
            rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul]
        _ = F₆ := by rw [hLF₆, Matrix.conjTranspose_one, Matrix.mul_one]
    have hFF1 : F₆ * (1 : Matrix (Fin 6) (Fin 6) ℂ) * F₆ᴴ = τ₀ := by rw [Matrix.mul_one, hFF₆]
    rw [← hFF1]
    refine inSchmidtCone_two_schurGraphDilate_of_dense_factorCoupling hLF₆ 1 (hU₆ F₆) ?_ D
    intro D' hD'_U
    refine inSchmidtCone_two_schurGraphDilate_of_fixed_factor_ppt_descent D' hLF₆
      (hrank5_all D') ?_ 1 (by rwa [hFF1])
    intro K₆ K₆_inv hK61 hK62 τ hP hnot_sep hpt4
    have hr4 : ¬ HasOperatorRankAtMost 4 τ := fun h4 =>
      hnot_sep (isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four hP (Or.inl h4))
    refine exists_ppt_descent_of_forall_ker_pt_witness_neg D' hP hr4 ?_
    intro Q₀ hQ₀_psd hQ₀_ne hQ₀_ker
    let F'₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ := F₆ * K₆
    let L'₆ : Matrix (Fin 6) (Fin 2 × Fin 4) ℂ := K₆_inv * L₆
    have hLF'₆ : L'₆ * F'₆ = 1 := by
      dsimp [L'₆, F'₆]
      calc (K₆_inv * L₆) * (F₆ * K₆) = K₆_inv * (L₆ * F₆) * K₆ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLF₆, Matrix.mul_one, hK62]
    have hτL'₆ : τ * L'₆ᴴ = F'₆ := by
      have hFF'₆ : F'₆ * F'₆ᴴ = τ := by
        dsimp [F'₆, τ]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      calc τ * L'₆ᴴ = (F'₆ * F'₆ᴴ) * L'₆ᴴ := by rw [← hFF'₆]
        _ = F'₆ * (L'₆ * F'₆)ᴴ := by rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul]
        _ = F'₆ := by rw [hLF'₆, Matrix.conjTranspose_one, Matrix.mul_one]
    have hJ₆ : (F'₆ᴴ * partialTransposeB Q₀ * F'₆).IsHermitian := by
      have hH : ∀ {α β : Type} [Fintype α] [Fintype β]
          {M : Matrix α α ℂ}, M.IsHermitian → ∀ (A : Matrix α β ℂ), (Aᴴ * M * A).IsHermitian :=
        fun hM A => by
          change (Aᴴ * _ * A)ᴴ = _
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hM.eq, Matrix.mul_assoc]
      exact hH (partialTransposeB_isHermitian hQ₀_psd.isHermitian) F'₆
    have hJ₆_tr : (F'₆ᴴ * partialTransposeB Q₀ * F'₆).trace = 0 := by
      have hFF'₆ : F'₆ * F'₆ᴴ = τ := by
        dsimp [F'₆, τ]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      calc (F'₆ᴴ * partialTransposeB Q₀ * F'₆).trace
          = (F'₆ * (F'₆ᴴ * partialTransposeB Q₀)).trace :=
              Matrix.trace_mul_comm (F'₆ᴴ * partialTransposeB Q₀) F'₆
        _ = (partialTransposeB Q₀ * (F'₆ * F'₆ᴴ)).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (F'₆ * F'₆ᴴ)]
        _ = (Q₀ * partialTransposeB τ).trace := by
              rw [hFF'₆, ← trace_mul_partialTransposeB Q₀ τ]
        _ = 0 := by rw [hQ₀_ker, Matrix.trace_zero]
    have hJ₆_ne : F'₆ᴴ * partialTransposeB Q₀ * F'₆ ≠ 0 := by
      intro hJ'0
      have hJ0 : F₆ᴴ * partialTransposeB Q₀ * F₆ = 0 := by
        have h1 : K₆_invᴴ * (F'₆ᴴ * partialTransposeB Q₀ * F'₆) * K₆_inv =
            F₆ᴴ * partialTransposeB Q₀ * F₆ := by
          dsimp [F'₆]
          calc K₆_invᴴ * ((F₆ * K₆)ᴴ * partialTransposeB Q₀ * (F₆ * K₆)) * K₆_inv
              = (K₆ * K₆_inv)ᴴ * (F₆ᴴ * partialTransposeB Q₀ * F₆) * (K₆ * K₆_inv) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = F₆ᴴ * partialTransposeB Q₀ * F₆ := by
                rw [hK61, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [← h1, hJ'0, Matrix.mul_zero, Matrix.zero_mul]
      have htr_Qτ₀ : (Q₀ * partialTransposeB τ₀).trace = 0 := by
        calc (Q₀ * partialTransposeB τ₀).trace
            = (partialTransposeB Q₀ * τ₀).trace := trace_mul_partialTransposeB Q₀ τ₀
          _ = (partialTransposeB Q₀ * (F₆ * F₆ᴴ)).trace := by rw [hFF₆]
          _ = (F₆ᴴ * partialTransposeB Q₀ * F₆).trace := by
                rw [Matrix.trace_mul_comm (partialTransposeB Q₀) (F₆ * F₆ᴴ), Matrix.mul_assoc,
                  Matrix.trace_mul_comm F₆ (F₆ᴴ * partialTransposeB Q₀), Matrix.mul_assoc]
          _ = 0 := by rw [hJ0, Matrix.trace_zero]
      have hQτ₀_zero : Q₀ * partialTransposeB τ₀ = 0 := by
        obtain ⟨tQ, ψQ, hQ_s⟩ := (posSemidef_iff_exists_sum_pureProj Q₀).mp hQ₀_psd
        have hsum0 : (∑ i : Fin tQ, (star (ψQ i) ⬝ᵥ (partialTransposeB τ₀).mulVec (ψQ i)).re) = 0 := by
          have h1 : (Q₀ * partialTransposeB τ₀).trace.re =
              ∑ i : Fin tQ, (star (ψQ i) ⬝ᵥ (partialTransposeB τ₀).mulVec (ψQ i)).re := by
            rw [hQ_s, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.trace_mul_comm (pureProj (ψQ i)) (partialTransposeB τ₀),
              trace_mul_pureProj]
          rw [htr_Qτ₀, Complex.zero_re] at h1
          exact h1.symm
        have hall_ker : ∀ i : Fin tQ, (partialTransposeB τ₀).mulVec (ψQ i) = 0 := by
          intro i
          have hq0 : (star (ψQ i) ⬝ᵥ (partialTransposeB τ₀).mulVec (ψQ i)).re = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
              (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPPT₀.2).2 (ψQ j))).1).mp
              hsum0 i (Finset.mem_univ i)
          exact posSemidef_mulVec_eq_zero_of_quad_zero hPPT₀.2 hq0
        have hpt_Q : partialTransposeB τ₀ * Q₀ = 0 := by
          rw [hQ_s, Matrix.mul_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          ext p q
          have hp : ((partialTransposeB τ₀ * pureProj (ψQ i)) p q) =
              ((partialTransposeB τ₀).mulVec (ψQ i)) p * star (ψQ i q) := by
            simp only [Matrix.mul_apply, pureProj, Matrix.mulVec, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hp, hall_ker i, Pi.zero_apply, zero_mul, Matrix.zero_apply]
        have hc := congrArg Matrix.conjTranspose hpt_Q
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
          hQ₀_psd.isHermitian.eq, hPPT₀.2.isHermitian.eq] at hc
        exact hc
      have hQH : Q₀ * hankelEmbed24 = 0 :=
        (coHankel_ker_pt_iff_mul_hankelEmbed24_eq_zero hK01 hK02 Q₀).mp hQτ₀_zero
      exact coHankel_factor_witness_ne_zero hLF₆ hQ₀_psd hQ₀_ne hQH hJ0
    have h1_le : 1 ≤ negEigCount hJ₆ :=
      one_le_negEigCount_of_ne_zero_trace_nonpos hJ₆ hJ₆_ne (by rw [hJ₆_tr, Complex.zero_re])
    have hex_w : ∃ w : Fin 6 → ℂ,
        HasSchmidtRankAtMost 2 ((schurGraphMatrix D').mulVec (F'₆.mulVec w)) ∧
        (star (F'₆.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F'₆.mulVec w)).re < 0 := by
      by_cases h3 : 3 ≤ negEigCount hJ₆
      · exact exists_factor_sr_le_two_neg_of_three_le_negEigCount D' F'₆ Q₀ hJ₆ h3
      · exact hcoHankel_low F₆ L₆ hLF₆ hτL₆ (by rwa [hFF₆]) ⟨K₅₀, K₅₀_inv, hK01, hK02, hFF₆⟩
          D' hD'_U K₆ K₆_inv hK61 hK62 hP hnot_sep hpt4 Q₀ hQ₀_psd hQ₀_ne hQ₀_ker
          hJ₆ hJ₆_ne hJ₆_tr h1_le (by omega)
    obtain ⟨w, hsr_w, hneg_w⟩ := hex_w
    have hτw₆ : τ.mulVec (L'₆ᴴ.mulVec w) = F'₆.mulVec w := by rw [Matrix.mulVec_mulVec, hτL'₆]
    exact ⟨L'₆ᴴ.mulVec w, by rwa [hτw₆], by rwa [hτw₆]⟩

end TruthMines.QuquartPPTSchmidtNumber
