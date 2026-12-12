import TruthMines.ArtinDedekindGramBarriers.GaloisGramAndIcosahedralBarriers
import TruthMines.ArtinGRHStepanovBarriers.FixedEmbeddingAndCompositumBarriers
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.RingTheory.Ideal.Operations

/-!
# Non-CM Partner-Embedding Gram Determinants, Fischer–Poincaré Cofactor Cancellation, and Split-Place CRT Twists

This module formalizes the non-CM Gram-determinant, greedy Poincaré spreading, cofactor
baseline-cancellation, and conditional split-place local-twist reduction mechanisms of Alpöge's
L-function framework (cf. Rubinstein, *An outline of the shortened proof of the Riemann Hypothesis*,
v1.5.7, §§6, 8, 9, 13, 14, and Rubinstein et al., *Forty-one statements and a missing definition*,
§12), addressing the non-CM central-conjugation barrier of
`TruthMines.ErhCmTwoScaleAndNonCmBarriers` and conditionally reducing elimination of the
`ord ζ_L = 4` Galois-orbit conjugate dipole barrier `Θ_blind = ![0, -1, 1, 1, 0]` of
`TruthMines.ArtinDedekindGramBarriers` to asymmetric `(n 1, n 2)` split-place twist inequalities:

1. **Non-CM Partner-Embedding Algebraic Gram Identity & Cross-Gram Cauchy–Schwarz**
   (`noncm_partner_gram_det_eq`, `hermitian_posSemidef_det_le_det_add`,
    `complex_cross_gram_det_norm_sq_le`, `noncm_partner_gram_archimedean_bound`,
    `noncm_bijective_partner_product_le_single_gram_product`; `rh-outline.pdf` Eq. `(8.24)–(8.25)`):
   for any commutative ring `E`, any ring endomorphism `conjMap : E →+* E` (not required to commute
   with complex embeddings `σ : E →+* ℂ`), and `partnerEmbedding conjMap σ = star ∘ σ ∘ conjMap`,
   `σ (det ((X.map conjMap)ᵀ * X)) = det ((X.map (partnerEmbedding conjMap σ))ᴴ * X.map σ)`.
   For arbitrary complex matrices `U, W : Matrix μ ν ℂ`,
   `‖det (Uᴴ * W)‖² ≤ (det (Uᴴ * U)).re * (det (Wᴴ * W)).re`, so across any finite family of
   embeddings permuted bijectively by `σ ↦ partnerEmbedding conjMap σ`,
   `∏_e ‖emb e (det G(X))‖ ≤ ∏_e (det ((X.map (emb e))ᴴ * X.map (emb e))).re`.
2. **Fischer–Hadamard Block-Gram Basis Completion Inequality**
   (`fischer_hermitian_block_det_le`, `hadamard_gram_det_le_column_norm_prod`,
    `fischer_block_gram_completion_det_le`; `rh-outline.pdf` Eq. `(8.7)`):
   appending `k` auxiliary completion columns `U : Matrix μ (Fin k) ℂ` to primary evaluation columns
   `V : Matrix μ ν ℂ` satisfies
   `0 ≤ (det Gram(V, U)).re ≤ (det (Vᴴ * V)).re * ∏ j : Fin k, ∑ r : μ, ‖U r j‖²`.
3. **Poincaré Second-Moment Greedy Spreading & Theorems A+B+C Cofactor Baseline Cancellation**
   (`poincare_second_moment_projection_lower_bound`,
    `greedy_translate_exists_above_poincare_floor`,
    `theorems_abc_baseline_cofactor_cancellation`,
    `theorems_abc_cofactor_nonneg_necessity`; `rh-outline.pdf` §§9, 13):
   bounds subspace projection trace from below by `tr(A) * (1 - √((1 - η)(1 + κ)))`, guarantees a
   group translate above that floor whenever `(1 - η)(1 + κ) < 1`, and proves exact cancellation of
   any non-negative cofactor baseline `h ≥ 0` (`m * rem ≤ 7 E + 4 δ / D`) once `D / 2 ≤ n ≤ D`
   together with sharpness failure whenever negative cofactor baselines `h < 0` are permitted.
4. **Conditional Product-Formula Dichotomy, Algebraic CRT Congruence & Split-Place Reduction on `A₅`**
   (`covariant_determinant_orbit_collapse_despite_place_twists`,
    `noncovariant_seed_single_embedding_concentration`,
    `noncovariant_seed_integer_order_nonneg_of_subquantum_error`,
    `crt_comaximal_split_place_fixed_determinant`,
    `goldenInteger_eleven_split_bezout`,
    `icosahedral_split_place_twist_eliminates_poles`,
    `icosahedral_quartic_pole_passes_split_place_twists`; `rh-outline.pdf` §§6, 8, 14):
   - On a `Γ`-covariant determinant family, even arbitrary place-dependent local twist bounds
     `localTwistBound w i` that capture the full archimedean baseline collapse onto the
     `Gal(ℚ(χ)/ℚ)`-orbit sum `∑_{γ ∈ Γ} n(γ • i)`.
   - Conditionally on single-embedding archimedean upper bounds (`htarget`, `haux`), the global
     product-formula inequality (`hpf`), and local baseline capture (`hbase_capture`) with strict
     sub-quantum error `δ + ∑ γ, err γ < α`, a non-covariant seed isolates `0 ≤ n(i₀)`.
   - Algebraically, Chinese Remainder Theorem interpolation across comaximal split prime powers
     `I_plus^k` and `I_minus^k` individually preserved by `conjMap` (`hstab_plus`, `hstab_minus`)
     produces one matrix `X` whose Gram determinant `det G(X) ∈ R` is simultaneously congruent to
     `det G(M_plus) mod I_plus^k` and `det G(M_minus) mod I_minus^k` (instantiated with
     `conjMap = RingHom.id` and comaximality certified in `ℤ[φ]` at `11 = (3 + φ)(4 - φ)`), while
     the analytic archimedean and baseline-capture hypotheses on `X` remain separate unproved inputs.
   - On `A₅`, assuming `IsA5RationalOrbitNonneg n` (which explicitly includes `0 ≤ n 3`),
     `IsA5MonomialNonneg n`, and asymmetric `(n 1, n 2)` twist inequalities refutes the conjugate
     dipole `Θ_blind = ![0, -1, 1, 1, 0]` and forces `0 ≤ n i` across `ord ζ_L ≤ 5` (or arbitrary
     `ord ζ_L` when `α_lo = 0 < α_hi`); conversely, `a5RationalQuarticPole = ![1, 1, 1, -1, 0]`
     passes all non-negative `(n 1, n 2)` twist tests and requires independent `0 ≤ n 3`
     justification.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.StepanovWeilEquivariantGramBreakthrough

open TruthMines.ArtinDedekindGramBarriers
open TruthMines.ArtinGRHStepanovBarriers
open Matrix
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

noncomputable section

section NonCmPartnerGramIdentity

/-- Partner complex homomorphism `σ_c = conj ∘ σ ∘ conjMap : E →+* ℂ` associated to a ring
endomorphism `conjMap : E →+* E` and a complex homomorphism `σ : E →+* ℂ` (`rh-outline.pdf` §8.4).
Crucially, `σ` is **not** assumed to commute with `conjMap`, allowing non-CM number fields. -/
def partnerEmbedding {E : Type*} [CommRing E] (conjMap : E →+* E) (σ : E →+* ℂ) : E →+* ℂ :=
  (starRingEnd ℂ).comp (σ.comp conjMap)

/-- Algebraic `E`-valued Gram matrix `(X.map conjMap)ᵀ * X` of an evaluation matrix
`X : Matrix μ ν E` with respect to `conjMap : E →+* E`. -/
def algebraicGramMatrix {E μ ν : Type*} [CommRing E] [Fintype μ]
    (conjMap : E →+* E) (X : Matrix μ ν E) : Matrix ν ν E :=
  (X.map conjMap).transpose * X

/-- Entrywise and matrix-level Non-CM Partner-Embedding Identity:
mapping `algebraicGramMatrix conjMap X` along `σ : E →+* ℂ` yields the complex cross-Gram matrix
`(X.map (partnerEmbedding conjMap σ))ᴴ * X.map σ`. -/
theorem noncm_partner_gram_matrix_map {E μ ν : Type*} [CommRing E] [Fintype μ]
    (conjMap : E →+* E) (σ : E →+* ℂ) (X : Matrix μ ν E) :
    (algebraicGramMatrix conjMap X).map σ =
      (X.map (partnerEmbedding conjMap σ)).conjTranspose * X.map σ := by
  ext i j
  simp [algebraicGramMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, partnerEmbedding]

/-- **Non-CM Partner-Embedding Determinant Identity** (`rh-outline.pdf` Eq. `(8.24)`):
`σ (det ((X.map conjMap)ᵀ * X)) = det ((X.map (partnerEmbedding conjMap σ))ᴴ * X.map σ)`. -/
theorem noncm_partner_gram_det_eq {E μ ν : Type*} [CommRing E] [Fintype μ] [Fintype ν]
    [DecidableEq ν] (conjMap : E →+* E) (σ : E →+* ℂ) (X : Matrix μ ν E) :
    σ (algebraicGramMatrix conjMap X).det =
      ((X.map (partnerEmbedding conjMap σ)).conjTranspose * X.map σ).det := by
  rw [RingHom.map_det σ (algebraicGramMatrix conjMap X), RingHom.mapMatrix_apply,
    noncm_partner_gram_matrix_map]

end NonCmPartnerGramIdentity

section CrossGramAndFischerCompletion

/-- Every positive-semidefinite complex matrix `A` has real, non-negative determinant. -/
theorem hermitian_posSemidef_det_re_nonneg_and_im_zero {ν : Type*} [Fintype ν] [DecidableEq ν]
    {A : Matrix ν ν ℂ} (hA : A.PosSemidef) :
    0 ≤ A.det.re ∧ A.det.im = 0 ∧ A.det = (A.det.re : ℂ) := by
  rcases RCLike.nonneg_iff.mp hA.det_nonneg with ⟨hre, him⟩
  refine ⟨hre, him, ?_⟩
  apply Complex.ext
  · simp
  · simpa using him

/-- **Positive-Semidefinite Determinant Monotonicity**:
for any two positive-semidefinite complex matrices `A, B : Matrix ν ν ℂ`,
`A.det.re ≤ (A + B).det.re`. -/
theorem hermitian_posSemidef_det_le_det_add {ν : Type*} [Fintype ν] [DecidableEq ν]
    {A B : Matrix ν ν ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det.re ≤ (A + B).det.re := by
  have hAB : (A + B).PosSemidef := hA.add hB
  rcases hermitian_posSemidef_det_re_nonneg_and_im_zero hA with ⟨_hAre, _hAim, hAeq⟩
  rcases hermitian_posSemidef_det_re_nonneg_and_im_zero hAB with ⟨hABre, _hABim, hABeq⟩
  by_cases hAdet : A.det = 0
  · rw [hAdet, Complex.zero_re]
    exact hABre
  · let lam : ν → ℝ := hA.isHermitian.eigenvalues
    have hAeig : A.det = ∏ i : ν, ((lam i : ℝ) : ℂ) := hA.isHermitian.det_eq_prod_eigenvalues
    have hlam_pos : ∀ i : ν, 0 < lam i := by
      intro i
      have hge : 0 ≤ lam i := hA.eigenvalues_nonneg i
      refine lt_of_le_of_ne hge fun heq => hAdet ?_
      rw [hAeig]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [← heq])
    let U : Matrix ν ν ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ν ν ℂ)
    have hU_star_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    let D_inv : Matrix ν ν ℂ :=
      Matrix.diagonal (fun i : ν => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ))
    have hD_herm : D_invᴴ = D_inv := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D_inv]
      · simp [D_inv, hij, Ne.symm hij]
    let S : Matrix ν ν ℂ := U * D_inv
    have hSAS : Sᴴ * A * S = 1 := by
      have hspec : A = U * Matrix.diagonal (fun i : ν => ((lam i : ℝ) : ℂ)) * Uᴴ := by
        simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
      have hS_conj : Sᴴ = D_inv * Uᴴ := by
        rw [Matrix.conjTranspose_mul, hD_herm]
      calc Sᴴ * A * S
          = D_inv * ((Uᴴ * U) * (Matrix.diagonal (fun i : ν => ((lam i : ℝ) : ℂ)) *
              ((Uᴴ * U) * D_inv))) := by
            rw [hS_conj, hspec]
            simp only [S, Matrix.mul_assoc]
        _ = D_inv * Matrix.diagonal (fun i : ν => ((lam i : ℝ) : ℂ)) * D_inv := by
            rw [hU_star_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 1 := by
            simp only [D_inv, Matrix.diagonal_mul_diagonal]
            rw [← Matrix.diagonal_one]
            refine congrArg Matrix.diagonal (funext fun i => ?_)
            have hne : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i))
            have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
              Real.mul_self_sqrt (le_of_lt (hlam_pos i))
            norm_cast
            calc (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
                = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) *
                    (Real.sqrt (lam i))⁻¹ := by rw [hsq]
              _ = 1 := by field_simp [hne]
    have hdet_scale : ∀ M : Matrix ν ν ℂ, (M.det = (M.det.re : ℂ)) →
        (Sᴴ * M * S).det.re = Complex.normSq S.det * M.det.re := by
      intro M hMreal
      have hdm : (Sᴴ * M * S).det = ((Complex.normSq S.det * M.det.re : ℝ) : ℂ) := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hMreal]
        have hnorm : starRingEnd ℂ S.det * S.det = (Complex.normSq S.det : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        calc starRingEnd ℂ S.det * (M.det.re : ℂ) * S.det
            = (starRingEnd ℂ S.det * S.det) * (M.det.re : ℂ) := by ring
          _ = ((Complex.normSq S.det * M.det.re : ℝ) : ℂ) := by
              rw [hnorm]; push_cast; rfl
      rw [hdm, Complex.ofReal_re]
    have hSA_one : Complex.normSq S.det * A.det.re = 1 := by
      have h1 := hdet_scale A hAeq
      rw [hSAS, Matrix.det_one, Complex.one_re] at h1
      exact h1.symm
    have hS_pos : 0 < Complex.normSq S.det := by
      have hge : 0 ≤ Complex.normSq S.det := Complex.normSq_nonneg S.det
      refine lt_of_le_of_ne hge fun h0 => ?_
      rw [← h0, zero_mul] at hSA_one
      norm_num at hSA_one
    let C : Matrix ν ν ℂ := Sᴴ * B * S
    have hC : C.PosSemidef := hB.conjTranspose_mul_mul_same S
    have h1C_eq : Sᴴ * (A + B) * S = 1 + C := by
      simp [C, Matrix.mul_add, Matrix.add_mul, hSAS]
    have h1C : (1 + C).PosSemidef := Matrix.PosSemidef.one.add hC
    have h1C_eig_ge_one : ∀ i : ν, 1 ≤ h1C.isHermitian.eigenvalues i := by
      intro i
      let mu := h1C.isHermitian.eigenvalues
      let V : Matrix ν ν ℂ := (h1C.isHermitian.eigenvectorUnitary : Matrix ν ν ℂ)
      have hV_unit : Vᴴ * V = 1 := Unitary.coe_star_mul_self h1C.isHermitian.eigenvectorUnitary
      have hV_spec : (1 + C) * V = V * Matrix.diagonal (fun k : ν => ((mu k : ℝ) : ℂ)) := by
        have hsp : (1 + C) = V * Matrix.diagonal (fun k : ν => ((mu k : ℝ) : ℂ)) * Vᴴ := by
          simpa [V, mu, Unitary.conjStarAlgAut_apply, Function.comp_def,
            Matrix.star_eq_conjTranspose] using h1C.isHermitian.spectral_theorem
        calc (1 + C) * V
            = V * Matrix.diagonal (fun k : ν => ((mu k : ℝ) : ℂ)) * (Vᴴ * V) := by
                conv_lhs => rw [hsp]
                rw [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun k : ν => ((mu k : ℝ) : ℂ)) := by
                rw [hV_unit, Matrix.mul_one]
      let v : ν → ℂ := fun j => V j i
      have hv_norm : star v ⬝ᵥ v = 1 := by
        have hii := congrFun (congrFun hV_unit i) i
        simpa [v, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply] using hii
      have hv_eig : (1 + C) *ᵥ v = ((mu i : ℝ) : ℂ) • v := by
        ext j
        have hji := congrFun (congrFun hV_spec j) i
        simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
          mul_comm] using hji
      have hdot1 : star v ⬝ᵥ ((1 + C) *ᵥ v) = ((mu i : ℝ) : ℂ) := by
        rw [hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
      have hdot2 : star v ⬝ᵥ ((1 + C) *ᵥ v) = 1 + star v ⬝ᵥ (C *ᵥ v) := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hv_norm]
      have hre_eq : mu i = 1 + (star v ⬝ᵥ (C *ᵥ v)).re := by
        have hr := congrArg Complex.re (hdot1.symm.trans hdot2)
        simpa using hr
      have hC_nn : 0 ≤ (star v ⬝ᵥ (C *ᵥ v)).re := hC.re_dotProduct_nonneg v
      linarith
    have h1C_det_ge_one : 1 ≤ (1 + C).det.re := by
      have hprod : (1 + C).det = ∏ i : ν, ((h1C.isHermitian.eigenvalues i : ℝ) : ℂ) :=
        h1C.isHermitian.det_eq_prod_eigenvalues
      have hre_prod : (1 + C).det.re = ∏ i : ν, h1C.isHermitian.eigenvalues i := by
        rw [hprod]
        norm_cast
      rw [hre_prod]
      refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
        (fun _ _ ha hb => by nlinarith) le_rfl fun i _ => h1C_eig_ge_one i
    have hSAB_ge : 1 ≤ Complex.normSq S.det * (A + B).det.re := by
      have h2 := hdet_scale (A + B) hABeq
      rw [h1C_eq] at h2
      linarith [h1C_det_ge_one, h2]
    nlinarith [hSA_one, hSAB_ge, hS_pos]

private lemma mem_span_range_exists_linear_comb {ν E : Type*} [Fintype ν] [DecidableEq ν]
    [AddCommGroup E] [Module ℂ E] (u : ν → E) {x : E}
    (hx : x ∈ Submodule.span ℂ (Set.range u)) :
    ∃ c : ν → ℂ, ∑ j : ν, c j • u j = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j₀, rfl⟩
    refine ⟨fun j => if j = j₀ then 1 else 0, ?_⟩
    simp
  · exact ⟨fun _ => 0, by simp⟩
  · rintro y z _ _ ⟨cy, rfl⟩ ⟨cz, rfl⟩
    refine ⟨fun j => cy j + cz j, ?_⟩
    simp_rw [add_smul, Finset.sum_add_distrib]
  · rintro a y _ ⟨cy, rfl⟩
    refine ⟨fun j => a * cy j, ?_⟩
    simp_rw [mul_smul, ← Finset.smul_sum]

/-- Orthogonal column-span decomposition helper: given matrices `U : Matrix μ ν ℂ` and
`W : Matrix μ κ ℂ`, `W` decomposes as `U * C + Q` with `C : Matrix ν κ ℂ`, `Uᴴ * Q = 0`, and
`Wᴴ * W = (U * C)ᴴ * (U * C) + Qᴴ * Q`. -/
private lemma exists_orthogonal_column_span_decomp {μ ν κ : Type*}
    [Fintype μ] [Fintype ν] [Fintype κ] [DecidableEq ν]
    (U : Matrix μ ν ℂ) (W : Matrix μ κ ℂ) :
    ∃ (C : Matrix ν κ ℂ) (Q : Matrix μ κ ℂ),
      W = U * C + Q ∧
      Uᴴ * Q = 0 ∧
      Wᴴ * W = (U * C)ᴴ * (U * C) + Qᴴ * Q := by
  let uVec : ν → EuclideanSpace ℂ μ := fun j => WithLp.toLp 2 (fun r => U r j)
  let wVec : κ → EuclideanSpace ℂ μ := fun k => WithLp.toLp 2 (fun r => W r k)
  let S : Submodule ℂ (EuclideanSpace ℂ μ) := Submodule.span ℂ (Set.range uVec)
  let pVec : κ → EuclideanSpace ℂ μ := fun k => S.starProjection (wVec k)
  have hp_mem : ∀ k : κ, pVec k ∈ S := fun k => S.starProjection_apply_mem (wVec k)
  have hC_ex : ∀ k : κ, ∃ c : ν → ℂ, ∑ j : ν, c j • uVec j = pVec k :=
    fun k => mem_span_range_exists_linear_comb uVec (hp_mem k)
  choose cFun hcFun using hC_ex
  let C : Matrix ν κ ℂ := fun j k => cFun k j
  let Q : Matrix μ κ ℂ := W - U * C
  have hUC_eq : ∀ (r : μ) (k : κ), (U * C) r k = (pVec k).ofLp r := by
    intro r k
    have hk := congrFun (congrArg WithLp.ofLp (hcFun k)) r
    rw [Matrix.mul_apply, ← hk]
    simp only [C, uVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hQ_eq : ∀ (r : μ) (k : κ), Q r k = (wVec k - pVec k).ofLp r := by
    intro r k
    simp [Q, hUC_eq r k, wVec]
  have hortho_S : ∀ (x : EuclideanSpace ℂ μ), x ∈ S → ∀ k : κ, ⟪x, wVec k - pVec k⟫_ℂ = 0 := by
    intro x hx k
    have h0 : ⟪wVec k - S.starProjection (wVec k), x⟫_ℂ = 0 :=
      S.starProjection_inner_eq_zero (wVec k) x hx
    have hc0 := congrArg (starRingEnd ℂ) h0
    rwa [inner_conj_symm, map_zero] at hc0
  have hUQ : Uᴴ * Q = 0 := by
    ext j k
    have hj_mem : uVec j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have h0 := hortho_S (uVec j) hj_mem k
    change (∑ r : μ, (wVec k - pVec k).ofLp r * starRingEnd ℂ ((uVec j).ofLp r)) = 0 at h0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, hQ_eq]
    rw [← h0]
    refine Finset.sum_congr rfl fun r _ => ?_
    change starRingEnd ℂ (U r j) * (wVec k - pVec k).ofLp r =
      (wVec k - pVec k).ofLp r * starRingEnd ℂ (U r j)
    exact mul_comm _ _
  have hPQ : (U * C)ᴴ * Q = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hUQ, Matrix.mul_zero]
  have hQP : Qᴴ * (U * C) = 0 := by
    have h := congrArg Matrix.conjTranspose hPQ
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hW_split : W = U * C + Q := by
    simp [Q]
  refine ⟨C, Q, hW_split, hUQ, ?_⟩
  calc Wᴴ * W
      = (U * C + Q)ᴴ * (U * C + Q) := by rw [← hW_split]
    _ = ((U * C)ᴴ + Qᴴ) * (U * C + Q) := by rw [Matrix.conjTranspose_add]
    _ = (U * C)ᴴ * (U * C) + (U * C)ᴴ * Q + (Qᴴ * (U * C) + Qᴴ * Q) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    _ = (U * C)ᴴ * (U * C) + Qᴴ * Q := by
        rw [hPQ, hQP, add_zero, zero_add]

/-- **Complex Cross-Gram Cauchy–Schwarz Determinant Inequality** (`rh-outline.pdf` Eq. `(8.25)`):
for any two complex matrices `U, W : Matrix μ ν ℂ`,
`‖det (Uᴴ * W)‖² ≤ (det (Uᴴ * U)).re * (det (Wᴴ * W)).re`. -/
theorem complex_cross_gram_det_norm_sq_le {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (U W : Matrix μ ν ℂ) :
    ‖(Uᴴ * W).det‖ ^ 2 ≤ (Uᴴ * U).det.re * (Wᴴ * W).det.re := by
  obtain ⟨C, Q, hW, hUQ, hWW⟩ := exists_orthogonal_column_span_decomp U W
  have hUW : Uᴴ * W = (Uᴴ * U) * C := by
    rw [hW, Matrix.mul_add, hUQ, add_zero, Matrix.mul_assoc]
  have hU_psd : (Uᴴ * U).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self U
  have hP_psd : ((U * C)ᴴ * (U * C)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (U * C)
  have hQ_psd : (Qᴴ * Q).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Q
  rcases hermitian_posSemidef_det_re_nonneg_and_im_zero hU_psd with ⟨hU_nn, _, hU_real⟩
  have hPP_le_WW : ((U * C)ᴴ * (U * C)).det.re ≤ (Wᴴ * W).det.re := by
    rw [hWW]
    exact hermitian_posSemidef_det_le_det_add hP_psd hQ_psd
  have hPP_eq : ((U * C)ᴴ * (U * C)).det.re = (Uᴴ * U).det.re * ‖C.det‖ ^ 2 := by
    have hmat : (U * C)ᴴ * (U * C) = Cᴴ * (Uᴴ * U) * C := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hdet : (Cᴴ * (Uᴴ * U) * C).det =
        (((Uᴴ * U).det.re * ‖C.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hU_real]
      have hc_norm : starRingEnd ℂ C.det * C.det = ((‖C.det‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc starRingEnd ℂ C.det * ((Uᴴ * U).det.re : ℂ) * C.det
          = ((Uᴴ * U).det.re : ℂ) * (starRingEnd ℂ C.det * C.det) := by ring
        _ = (((Uᴴ * U).det.re * ‖C.det‖ ^ 2 : ℝ) : ℂ) := by rw [hc_norm]; push_cast; rfl
    rw [hmat, hdet, Complex.ofReal_re]
  have hUW_norm : ‖(Uᴴ * W).det‖ ^ 2 = (Uᴴ * U).det.re * ((U * C)ᴴ * (U * C)).det.re := by
    rw [hUW, Matrix.det_mul, norm_mul, mul_pow, hPP_eq]
    have hUnorm : ‖(Uᴴ * U).det‖ = (Uᴴ * U).det.re := by
      calc ‖(Uᴴ * U).det‖
          = ‖((Uᴴ * U).det.re : ℂ)‖ := by rw [← hU_real]
        _ = (Uᴴ * U).det.re := by rw [Complex.norm_real, Real.norm_of_nonneg hU_nn]
    rw [hUnorm]
    ring
  rw [hUW_norm]
  exact mul_le_mul_of_nonneg_left hPP_le_WW hU_nn

/-- **Non-CM Partner-Embedding Archimedean Gram Bound** (`rh-outline.pdf` Eq. `(8.25)`):
for any commutative ring `E`, endomorphism `conjMap : E →+* E`, complex homomorphism `σ : E →+* ℂ`,
and evaluation matrix `X : Matrix μ ν E`,
`‖σ (det G(X))‖² ≤ (det ((X.map σ_c)ᴴ (X.map σ_c))).re * (det ((X.map σ)ᴴ (X.map σ))).re`. -/
theorem noncm_partner_gram_archimedean_bound {E μ ν : Type*} [CommRing E] [Fintype μ]
    [Fintype ν] [DecidableEq ν] (conjMap : E →+* E) (σ : E →+* ℂ) (X : Matrix μ ν E) :
    ‖σ (algebraicGramMatrix conjMap X).det‖ ^ 2 ≤
      ((X.map (partnerEmbedding conjMap σ))ᴴ * X.map (partnerEmbedding conjMap σ)).det.re *
        ((X.map σ)ᴴ * X.map σ).det.re := by
  rw [noncm_partner_gram_det_eq]
  exact complex_cross_gram_det_norm_sq_le (X.map (partnerEmbedding conjMap σ)) (X.map σ)

/-- **Global Archimedean Product Collapse Across Bijective Non-CM Partner Embeddings**:
whenever `σ ↦ partnerEmbedding conjMap σ` permutes a finite family `emb : ι → (E →+* ℂ)` of complex
embeddings via `perm : Equiv.Perm ι`, the non-CM product `∏_e ‖emb e (det G(X))‖` is bounded by the
single-embedding Hermitian Gram product `∏_e (det ((X.map (emb e))ᴴ * X.map (emb e))).re`. -/
theorem noncm_bijective_partner_product_le_single_gram_product {E μ ν ι : Type*} [CommRing E]
    [Fintype μ] [Fintype ν] [DecidableEq ν] [Fintype ι]
    (conjMap : E →+* E) (emb : ι → (E →+* ℂ)) (perm : Equiv.Perm ι)
    (hpart : ∀ e : ι, partnerEmbedding conjMap (emb e) = emb (perm e))
    (X : Matrix μ ν E) :
    (∏ e : ι, ‖emb e (algebraicGramMatrix conjMap X).det‖) ≤
      ∏ e : ι, (((X.map (emb e))ᴴ * X.map (emb e)).det).re := by
  let g : ι → ℝ := fun e => (((X.map (emb e))ᴴ * X.map (emb e)).det).re
  have hg_nn : ∀ e : ι, 0 ≤ g e := fun e =>
    (hermitian_posSemidef_det_re_nonneg_and_im_zero
      (Matrix.posSemidef_conjTranspose_mul_self (X.map (emb e)))).1
  have hsq_le :
      (∏ e : ι, ‖emb e (algebraicGramMatrix conjMap X).det‖) ^ 2 ≤ (∏ e : ι, g e) ^ 2 := by
    rw [← Finset.prod_pow]
    have hprod_le :
        ∀ S : Finset ι,
          (∏ e ∈ S, ‖emb e (algebraicGramMatrix conjMap X).det‖ ^ 2) ≤
            ∏ e ∈ S, (g (perm e) * g e) := by
      classical
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert a S' ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hb := noncm_partner_gram_archimedean_bound conjMap (emb a) X
        rw [hpart a] at hb
        exact mul_le_mul hb ih (Finset.prod_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (hg_nn (perm a)) (hg_nn a))
    calc (∏ e : ι, ‖emb e (algebraicGramMatrix conjMap X).det‖ ^ 2)
        ≤ ∏ e : ι, (g (perm e) * g e) := hprod_le Finset.univ
      _ = (∏ e : ι, g (perm e)) * (∏ e : ι, g e) := Finset.prod_mul_distrib
      _ = (∏ e : ι, g e) ^ 2 := by
          have hperm : (∏ e : ι, g (perm e)) = ∏ e : ι, g e := Equiv.prod_comp perm g
          rw [hperm, sq]
  have hlhs_nn : 0 ≤ ∏ e : ι, ‖emb e (algebraicGramMatrix conjMap X).det‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hrhs_nn : 0 ≤ ∏ e : ι, g e := Finset.prod_nonneg fun e _ => hg_nn e
  nlinarith [hsq_le, hlhs_nn, hrhs_nn]

/-- **Fischer Block-Gram Determinant Inequality**:
for any primary complex matrix `V : Matrix μ ν ℂ` and auxiliary matrix `U : Matrix μ κ ℂ`,
`0 ≤ (det (fromBlocks (Vᴴ V) (Vᴴ U) (Uᴴ V) (Uᴴ U))).re ≤ (det (Vᴴ V)).re * (det (Uᴴ U)).re`. -/
theorem fischer_hermitian_block_det_le {μ ν κ : Type*} [Fintype μ] [Fintype ν] [Fintype κ]
    [DecidableEq ν] [DecidableEq κ]
    (V : Matrix μ ν ℂ) (U : Matrix μ κ ℂ) :
    let G_full := Matrix.fromBlocks (Vᴴ * V) (Vᴴ * U) (Uᴴ * V) (Uᴴ * U)
    0 ≤ G_full.det.re ∧ G_full.det.re ≤ (Vᴴ * V).det.re * (Uᴴ * U).det.re := by
  intro G_full
  obtain ⟨C, Q, hU, hVQ, hUU⟩ := exists_orthogonal_column_span_decomp V U
  let T : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ := Matrix.fromBlocks 1 (-C) 0 1
  have hT_det : T.det = 1 := by
    simp [T]
  have hT_conj_det : (Tᴴ).det = 1 := by
    rw [Matrix.det_conjTranspose, hT_det]
    simp
  have hblock_diag : Tᴴ * G_full * T = Matrix.fromBlocks (Vᴴ * V) 0 0 (Qᴴ * Q) := by
    have hT_conj : Tᴴ = Matrix.fromBlocks 1 0 (-Cᴴ) 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · by_cases h : i = j <;> simp [T, Matrix.conjTranspose_apply, h, eq_comm]
      · simp [T, Matrix.conjTranspose_apply]
      · simp [T, Matrix.conjTranspose_apply]
      · by_cases h : i = j <;> simp [T, Matrix.conjTranspose_apply, h, eq_comm]
    have hVU : Vᴴ * U = (Vᴴ * V) * C := by
      rw [hU, Matrix.mul_add, hVQ, add_zero, Matrix.mul_assoc]
    have hUV : Uᴴ * V = Cᴴ * (Vᴴ * V) := by
      have h := congrArg Matrix.conjTranspose hVU
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
    have hUU_expand : Uᴴ * U = Cᴴ * (Vᴴ * V) * C + Qᴴ * Q := by
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hUU
    dsimp [G_full, T]
    rw [hT_conj, hVU, hUV, hUU_expand]
    simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  have hdet_eq : G_full.det = (Vᴴ * V).det * (Qᴴ * Q).det := by
    have hd := congrArg Matrix.det hblock_diag
    rw [Matrix.det_mul, Matrix.det_mul, hT_conj_det, hT_det, one_mul, mul_one,
      Matrix.det_fromBlocks_zero₁₂] at hd
    exact hd
  rcases hermitian_posSemidef_det_re_nonneg_and_im_zero
    (Matrix.posSemidef_conjTranspose_mul_self V) with ⟨hV_nn, _, hV_real⟩
  rcases hermitian_posSemidef_det_re_nonneg_and_im_zero
    (Matrix.posSemidef_conjTranspose_mul_self Q) with ⟨hQ_nn, _, hQ_real⟩
  have hG_re : G_full.det.re = (Vᴴ * V).det.re * (Qᴴ * Q).det.re := by
    rw [hdet_eq, hV_real, hQ_real]
    norm_cast
  have hQ_le_U : (Qᴴ * Q).det.re ≤ (Uᴴ * U).det.re := by
    rw [hUU, add_comm]
    exact hermitian_posSemidef_det_le_det_add
      (Matrix.posSemidef_conjTranspose_mul_self Q)
      (Matrix.posSemidef_conjTranspose_mul_self (V * C))
  rw [hG_re]
  exact ⟨mul_nonneg hV_nn hQ_nn, mul_le_mul_of_nonneg_left hQ_le_U hV_nn⟩

/-- **Hadamard Gram Determinant Inequality**:
for any complex matrix `U : Matrix μ (Fin k) ℂ`,
`0 ≤ (det (Uᴴ * U)).re ≤ ∏ j : Fin k, ∑ r : μ, ‖U r j‖²`. -/
theorem hadamard_gram_det_le_column_norm_prod {μ : Type*} [Fintype μ] :
    ∀ {k : ℕ} (U : Matrix μ (Fin k) ℂ),
      0 ≤ (Uᴴ * U).det.re ∧
        (Uᴴ * U).det.re ≤ ∏ j : Fin k, (∑ r : μ, ‖U r j‖ ^ 2)
  | 0, U => by
      simp [Matrix.det_isEmpty]
  | k + 1, U => by
      let V : Matrix μ (Fin k) ℂ := fun r j => U r j.castSucc
      let w : Matrix μ (Fin 1) ℂ := fun r _ => U r (Fin.last k)
      let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
      have hcast_eq : ∀ i : Fin k, Fin.castAdd 1 i = i.castSucc := fun _ => rfl
      have hnat_eq : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
      have hsub :
          Matrix.fromBlocks (Vᴴ * V) (Vᴴ * w) (wᴴ * V) (wᴴ * w) =
            (Uᴴ * U).submatrix e e := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · dsimp [Matrix.fromBlocks, Matrix.submatrix, e, finSumFinEquiv]
          rw [Matrix.mul_apply, Matrix.mul_apply, hcast_eq i, hcast_eq j]
          rfl
        · fin_cases j
          dsimp [Matrix.fromBlocks, Matrix.submatrix, e, finSumFinEquiv]
          rw [Matrix.mul_apply, Matrix.mul_apply, hcast_eq i, hnat_eq]
          rfl
        · fin_cases i
          dsimp [Matrix.fromBlocks, Matrix.submatrix, e, finSumFinEquiv]
          rw [Matrix.mul_apply, Matrix.mul_apply, hnat_eq, hcast_eq j]
          rfl
        · fin_cases i; fin_cases j
          dsimp [Matrix.fromBlocks, Matrix.submatrix, e, finSumFinEquiv]
          rw [Matrix.mul_apply, Matrix.mul_apply, hnat_eq]
          rfl
      have hdet_sub :
          (Matrix.fromBlocks (Vᴴ * V) (Vᴴ * w) (wᴴ * V) (wᴴ * w)).det = (Uᴴ * U).det := by
        rw [hsub, Matrix.det_submatrix_equiv_self e]
      obtain ⟨hG_nn, hG_le⟩ := fischer_hermitian_block_det_le V w
      rw [hdet_sub] at hG_nn hG_le
      have hw_det : (wᴴ * w).det.re = ∑ r : μ, ‖U r (Fin.last k)‖ ^ 2 := by
        rw [Matrix.det_fin_one]
        have hentry : (wᴴ * w) 0 0 = ((∑ r : μ, ‖U r (Fin.last k)‖ ^ 2 : ℝ) : ℂ) := by
          change (∑ r : μ, starRingEnd ℂ (U r (Fin.last k)) * U r (Fin.last k)) = _
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hentry, Complex.ofReal_re]
      obtain ⟨_hV_nn, hV_ih⟩ := hadamard_gram_det_le_column_norm_prod V
      have hw_nn : 0 ≤ ∑ r : μ, ‖U r (Fin.last k)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine ⟨hG_nn, ?_⟩
      rw [Fin.prod_univ_castSucc]
      rw [hw_det] at hG_le
      exact hG_le.trans (mul_le_mul_of_nonneg_right hV_ih hw_nn)

/-- **Fischer Block-Gram Basis Completion Inequality** (`rh-outline.pdf` Eq. `(8.7)`):
completing primary section vectors `V : Matrix μ ν ℂ` with `k` auxiliary basis vectors
`U : Matrix μ (Fin k) ℂ` satisfies
`0 ≤ (det Gram(V, U)).re ≤ (det (Vᴴ * V)).re * ∏ j : Fin k, ∑ r : μ, ‖U r j‖²`. -/
theorem fischer_block_gram_completion_det_le {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    {k : ℕ} (V : Matrix μ ν ℂ) (U : Matrix μ (Fin k) ℂ) :
    let G_full := Matrix.fromBlocks (Vᴴ * V) (Vᴴ * U) (Uᴴ * V) (Uᴴ * U)
    0 ≤ G_full.det.re ∧
      G_full.det.re ≤ (Vᴴ * V).det.re * ∏ j : Fin k, (∑ r : μ, ‖U r j‖ ^ 2) := by
  intro G_full
  obtain ⟨hnn, hle⟩ := fischer_hermitian_block_det_le V U
  obtain ⟨_, hhad⟩ := hadamard_gram_det_le_column_norm_prod U
  have hV_nn :=
    (hermitian_posSemidef_det_re_nonneg_and_im_zero
      (Matrix.posSemidef_conjTranspose_mul_self V)).1
  exact ⟨hnn, hle.trans (mul_le_mul_of_nonneg_left hhad hV_nn)⟩

end CrossGramAndFischerCompletion

section PoincareSpreadingAndCofactorCancellation

/-- **Poincaré Second-Moment Subspace Projection Lower Bound** (`rh-outline.pdf` §13(4),
Eq. `(13.2)–(13.3)`):
given non-negative basis masses `diagMass : ι → ℝ` (`|ι| = D ≥ 1`) with positive total trace
`trA = ∑ i, diagMass i > 0` and second moment `∑ i, (diagMass i)² ≤ (1 + κ) * trA² / D` (`κ ≥ 0`),
for every coordinate subset `W ⊆ Finset.univ` of density `(W.card : ℝ) ≥ η * D` (`0 ≤ η ≤ 1`),
`trA * (1 - √((1 - η) * (1 + κ))) ≤ ∑ i ∈ W, diagMass i`. -/
theorem poincare_second_moment_projection_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (diagMass : ι → ℝ) (W : Finset ι) {η κ : ℝ}
    (hnn : ∀ i : ι, 0 ≤ diagMass i)
    (htr_pos : 0 < ∑ i : ι, diagMass i)
    (_hη_lo : 0 ≤ η) (hη_hi : η ≤ 1) (hκ : 0 ≤ κ)
    (hW_card : η * (Fintype.card ι : ℝ) ≤ (W.card : ℝ))
    (hmom : (∑ i : ι, (diagMass i) ^ 2) ≤
      (1 + κ) * (∑ i : ι, diagMass i) ^ 2 / (Fintype.card ι : ℝ)) :
    (∑ i : ι, diagMass i) * (1 - Real.sqrt ((1 - η) * (1 + κ))) ≤
      ∑ i ∈ W, diagMass i := by
  set D : ℝ := (Fintype.card ι : ℝ)
  set trA : ℝ := ∑ i : ι, diagMass i
  have hD_pos : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hsplit : (∑ i ∈ W, diagMass i) + (∑ i ∈ Wᶜ, diagMass i) = trA :=
    Finset.sum_add_sum_compl W diagMass
  have hcompl_card : ((Wᶜ).card : ℝ) ≤ (1 - η) * D := by
    have hcard_nat : W.card + (Wᶜ).card = Fintype.card ι := Finset.card_add_card_compl W
    have hcard_sum : (W.card : ℝ) + ((Wᶜ).card : ℝ) = D := by
      dsimp [D]
      exact_mod_cast hcard_nat
    linarith [hcard_sum, hW_card]
  have hcs : (∑ i ∈ Wᶜ, diagMass i) ^ 2 ≤ ((Wᶜ).card : ℝ) * ∑ i ∈ Wᶜ, (diagMass i) ^ 2 := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq Wᶜ (fun _ => (1 : ℝ)) diagMass)
  have hsub_sq : (∑ i ∈ Wᶜ, (diagMass i) ^ 2) ≤ ∑ i : ι, (diagMass i) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hcompl_sq :
      (∑ i ∈ Wᶜ, diagMass i) ^ 2 ≤ ((1 - η) * (1 + κ)) * trA ^ 2 := by
    have h1 : ((Wᶜ).card : ℝ) * (∑ i ∈ Wᶜ, (diagMass i) ^ 2) ≤
        ((1 - η) * D) * ((1 + κ) * trA ^ 2 / D) :=
      mul_le_mul hcompl_card (hsub_sq.trans hmom)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by linarith) (le_of_lt hD_pos))
    have hcancel : ((1 - η) * D) * ((1 + κ) * trA ^ 2 / D) = ((1 - η) * (1 + κ)) * trA ^ 2 := by
      field_simp [ne_of_gt hD_pos]
    exact hcs.trans (hcancel ▸ h1)
  have hcompl_nn : 0 ≤ ∑ i ∈ Wᶜ, diagMass i := Finset.sum_nonneg fun i _ => hnn i
  have hrad_nn : 0 ≤ (1 - η) * (1 + κ) := mul_nonneg (by linarith) (by linarith)
  have hrhs_eq :
      (Real.sqrt ((1 - η) * (1 + κ)) * trA) ^ 2 = ((1 - η) * (1 + κ)) * trA ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nn]
  have hrhs_nn : 0 ≤ Real.sqrt ((1 - η) * (1 + κ)) * trA :=
    mul_nonneg (Real.sqrt_nonneg _) (le_of_lt htr_pos)
  have hcompl_le : (∑ i ∈ Wᶜ, diagMass i) ≤ Real.sqrt ((1 - η) * (1 + κ)) * trA := by
    rw [← hrhs_eq] at hcompl_sq
    nlinarith [hcompl_sq, hcompl_nn, hrhs_nn]
  linarith [hsplit, hcompl_le]

/-- **Greedy Group-Translate Existence Above the Poincaré Floor** (`rh-outline.pdf` §13(4)):
when `diagMass i = ∑_{g ∈ G} stepMass g i` across a finite group `G` and `(1 - η)(1 + κ) < 1`,
there exists `g ∈ G` whose projected mass on `W` satisfies
`0 < (trA / |G|) * (1 - √((1 - η)(1 + κ))) ≤ ∑_{i ∈ W} stepMass g i`. -/
theorem greedy_translate_exists_above_poincare_floor {G ι : Type*} [Group G] [Fintype G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (stepMass : G → ι → ℝ) (W : Finset ι) {η κ : ℝ}
    (hstep_nn : ∀ (g : G) (i : ι), 0 ≤ stepMass g i)
    (htr_pos : 0 < ∑ i : ι, ∑ g : G, stepMass g i)
    (hη_lo : 0 ≤ η) (hη_hi : η ≤ 1) (hκ : 0 ≤ κ)
    (hW_card : η * (Fintype.card ι : ℝ) ≤ (W.card : ℝ))
    (hmom : (∑ i : ι, (∑ g : G, stepMass g i) ^ 2) ≤
      (1 + κ) * (∑ i : ι, ∑ g : G, stepMass g i) ^ 2 / (Fintype.card ι : ℝ))
    (hspread : (1 - η) * (1 + κ) < 1) :
    let trA := ∑ i : ι, ∑ g : G, stepMass g i
    0 < (trA / (Fintype.card G : ℝ)) * (1 - Real.sqrt ((1 - η) * (1 + κ))) ∧
    ∃ g : G,
      (trA / (Fintype.card G : ℝ)) * (1 - Real.sqrt ((1 - η) * (1 + κ))) ≤
        ∑ i ∈ W, stepMass g i := by
  intro trA
  have hpoinc :=
    poincare_second_moment_projection_lower_bound (fun i => ∑ g : G, stepMass g i) W
      (fun i => Finset.sum_nonneg fun g _ => hstep_nn g i) htr_pos hη_lo hη_hi hκ hW_card hmom
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_lt : Real.sqrt ((1 - η) * (1 + κ)) < 1 := by
    calc Real.sqrt ((1 - η) * (1 + κ))
        < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith)) hspread
      _ = 1 := Real.sqrt_one
  have hfloor_pos : 0 < (trA / (Fintype.card G : ℝ)) * (1 - Real.sqrt ((1 - η) * (1 + κ))) :=
    mul_pos (div_pos htr_pos hG_pos) (by linarith)
  refine ⟨hfloor_pos, ?_⟩
  by_contra hall
  simp only [not_exists, not_le] at hall
  have hsum_lt2 :
      (∑ g : G, ∑ i ∈ W, stepMass g i) <
        (Fintype.card G : ℝ) *
          ((trA / (Fintype.card G : ℝ)) * (1 - Real.sqrt ((1 - η) * (1 + κ)))) := by
    calc (∑ g : G, ∑ i ∈ W, stepMass g i)
        < ∑ _g : G, ((trA / (Fintype.card G : ℝ)) * (1 - Real.sqrt ((1 - η) * (1 + κ)))) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => hall g
      _ = (Fintype.card G : ℝ) *
            ((trA / (Fintype.card G : ℝ)) * (1 - Real.sqrt ((1 - η) * (1 + κ)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcancel :
      (Fintype.card G : ℝ) *
        ((trA / (Fintype.card G : ℝ)) * (1 - Real.sqrt ((1 - η) * (1 + κ)))) =
      trA * (1 - Real.sqrt ((1 - η) * (1 + κ))) := by
    field_simp [ne_of_gt hG_pos]
  rw [hcancel, Finset.sum_comm] at hsum_lt2
  linarith [hpoinc, hsum_lt2]

/-- **Theorems A + B + C Uncomputed Cofactor Baseline Cancellation** (`rh-outline.pdf` §9,
Eq. `(9.13)–(9.16)`):
if `c ≤ n * (h - m * rem + E)` (Theorem A upper bound at greedy rank `n`),
`D * (h - 3 * E) ≤ c + 2 * δ` (Theorems B + C lower bound and comparison twist),
`D / 2 ≤ n ≤ D`, `0 < D`, and `0 ≤ h` (non-negative cofactor main term), then `h` cancels cleanly
to give `m * rem ≤ 7 * E + 4 * δ / D`. -/
theorem theorems_abc_baseline_cofactor_cancellation {D n m c h rem E δ : ℝ}
    (hD_pos : 0 < D) (hn_lo : D / 2 ≤ n) (hn_hi : n ≤ D)
    (hh_nn : 0 ≤ h) (hE_nn : 0 ≤ E) (hδ_nn : 0 ≤ δ)
    (hThmA : c ≤ n * (h - m * rem + E))
    (hThmBC : D * (h - 3 * E) ≤ c + 2 * δ) :
    m * rem ≤ 7 * E + 4 * δ / D := by
  have hn_pos : 0 < n := by linarith
  have hcomb : D * (h - 3 * E) - 2 * δ ≤ n * (h - m * rem + E) := by linarith
  have hdrop_h : (n - D) * h ≤ 0 := by nlinarith [hn_hi, hh_nn]
  have hrem_n : n * (m * rem) ≤ (3 * D + n) * E + 2 * δ := by
    nlinarith [hcomb, hdrop_h]
  have hE_bound : (3 * D + n) * E ≤ (7 * n) * E := by
    have hDn : 3 * D + n ≤ 7 * n := by linarith [hn_lo]
    exact mul_le_mul_of_nonneg_right hDn hE_nn
  have hδ_bound : 2 * δ ≤ n * (4 * δ / D) := by
    have hscale : (D / 2) * (4 * δ / D) = 2 * δ := by
      field_simp [ne_of_gt hD_pos]
      ring
    have h4nn : 0 ≤ 4 * δ / D := div_nonneg (by linarith) (le_of_lt hD_pos)
    calc 2 * δ
        = (D / 2) * (4 * δ / D) := hscale.symm
      _ ≤ n * (4 * δ / D) := mul_le_mul_of_nonneg_right hn_lo h4nn
  have hprod_le : n * (m * rem) ≤ n * (7 * E + 4 * δ / D) := by
    linarith [hrem_n, hE_bound, hδ_bound]
  nlinarith [hprod_le, hn_pos]

/-- **Sharpness / Necessity of Cofactor Non-Negativity `0 ≤ h` when `n < D`**:
if `0 < n < D`, `0 < m`, and negative cofactor baselines `h < 0` are permitted, then for **every**
arbitrarily large threshold `R : ℝ`, there exist `h < 0`, `c : ℝ`, and `rem > R / m` satisfying
both `c ≤ n * (h - m * rem + E)` and `D * (h - 3 * E) ≤ c + 2 * δ`. -/
theorem theorems_abc_cofactor_nonneg_necessity {D n m E δ : ℝ}
    (hn_pos : 0 < n) (hn_lt : n < D) (hm_pos : 0 < m)
    (R : ℝ) :
    ∃ h c rem : ℝ,
      h < 0 ∧
      R < m * rem ∧
      c ≤ n * (h - m * rem + E) ∧
      D * (h - 3 * E) ≤ c + 2 * δ := by
  let M : ℝ := max 0 R + 1
  let B : ℝ := 3 * D * E + n * E + 2 * δ
  let h : ℝ := -((n * M + |B| + 1) / (D - n))
  have hgap : 0 < D - n := by linarith
  have hh_neg : h < 0 := by
    dsimp [h]
    have hnum_pos : 0 < n * M + |B| + 1 := by
      have hM_pos : 0 < M := by dsimp [M]; positivity
      nlinarith [abs_nonneg B]
    exact neg_lt_zero.mpr (div_pos hnum_pos hgap)
  let rem : ℝ := M / m
  have hm_rem : m * rem = M := mul_div_cancel₀ M (ne_of_gt hm_pos)
  let c : ℝ := n * (h - M + E)
  refine ⟨h, c, rem, hh_neg, ?_, ?_, ?_⟩
  · rw [hm_rem]
    dsimp [M]
    linarith [le_max_right 0 R]
  · rw [hm_rem]
  · have hmul : (D - n) * h = -(n * M + |B| + 1) := by
      dsimp [h]
      field_simp [ne_of_gt hgap]
    have habs : -|B| ≤ B := neg_abs_le B
    have hdiff :
        D * (h - 3 * E) - (c + 2 * δ) = (D - n) * h + n * M - B := by
      dsimp [c, B]
      ring
    linarith [hdiff, hmul, habs]

end PoincareSpreadingAndCofactorCancellation

section SplitPlaceTwistsAndIcosahedralElimination

/-- **Place-Dependent Twist Collapse on `Γ`-Covariant Determinant Families**:
if a family of fixed algebraic determinants is `Γ`-covariant (`archLogMag i γ ≤ h_base (γ • i) + α * n(γ • i) + err(γ • i)`),
then **even when** the local valuation lower bounds `localTwistBound w i` depend arbitrarily on the
place `w : Places`, any product-formula inequality `∑ w, localTwistBound w i ≤ ∑ γ, archLogMag i γ`
whose local twists capture the full baseline `∑ γ, h_base (γ • i) - δ ≤ ∑ w, localTwistBound w i`
collapses onto `galoisOrbitOrderSum n i = ∑_{γ ∈ Γ} n(γ • i)`. -/
theorem covariant_determinant_orbit_collapse_despite_place_twists
    {Γ ι Places : Type*} [Group Γ] [Fintype Γ] [Fintype Places] [MulAction Γ ι]
    (archLogMag : ι → Γ → ℝ) (localTwistBound : Places → ι → ℝ)
    (h_base err : ι → ℝ) (α δ : ℝ) (n : ι → ℤ)
    (hcov_ub : ∀ (i : ι) (γ : Γ),
      archLogMag i γ ≤ h_base (γ • i) + α * (n (γ • i) : ℝ) + err (γ • i))
    (hpf : ∀ i : ι, (∑ w : Places, localTwistBound w i) ≤ ∑ γ : Γ, archLogMag i γ)
    (hbase_capture : ∀ i : ι,
      (∑ γ : Γ, h_base (γ • i)) - δ ≤ ∑ w : Places, localTwistBound w i)
    (i : ι) :
    -(δ + ∑ γ : Γ, err (γ • i)) ≤ α * (galoisOrbitOrderSum (Γ := Γ) n i : ℝ) := by
  have hchain : (∑ γ : Γ, h_base (γ • i)) - δ ≤
      ∑ γ : Γ, (h_base (γ • i) + α * (n (γ • i) : ℝ) + err (γ • i)) :=
    (hbase_capture i).trans ((hpf i).trans (Finset.sum_le_sum fun γ _ => hcov_ub i γ))
  have hexp :
      (∑ γ : Γ, (h_base (γ • i) + α * (n (γ • i) : ℝ) + err (γ • i))) =
        (∑ γ : Γ, h_base (γ • i)) + α * (galoisOrbitOrderSum (Γ := Γ) n i : ℝ) +
          ∑ γ : Γ, err (γ • i) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, galoisOrbitOrderSum]
    push_cast
    rfl
  linarith [hchain, hexp]

/-- **Conditional Non-Covariant Seed Single-Embedding Order Concentration**:
**given** the analytic hypotheses that an evaluation seed breaks `Γ`-covariance so the distinguished
embedding `γ₀ : Γ` satisfies `archLogMag γ₀ ≤ h_base γ₀ + α * n(i₀) + err γ₀` (`htarget`), all
other embeddings `γ ≠ γ₀` satisfy `archLogMag γ ≤ h_base γ + err γ` (`haux`), the global product
formula `∑ w, localTwistBound w ≤ ∑ γ, archLogMag γ` (`hpf`) holds, and the local twist bounds
capture the baseline `(∑ γ, h_base γ) - δ ≤ ∑ w, localTwistBound w` (`hbase_capture`), the baseline
`∑ γ, h_base γ` cancels identically and isolates `-(δ + ∑ γ, err γ) ≤ α * n(i₀)`. -/
theorem noncovariant_seed_single_embedding_concentration
    {Γ ι Places : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Places]
    (archLogMag h_base err : Γ → ℝ) (localTwistBound : Places → ℝ)
    (γ₀ : Γ) (i₀ : ι) (α δ : ℝ) (n : ι → ℤ)
    (htarget : archLogMag γ₀ ≤ h_base γ₀ + α * (n i₀ : ℝ) + err γ₀)
    (haux : ∀ γ : Γ, γ ≠ γ₀ → archLogMag γ ≤ h_base γ + err γ)
    (hpf : (∑ w : Places, localTwistBound w) ≤ ∑ γ : Γ, archLogMag γ)
    (hbase_capture : (∑ γ : Γ, h_base γ) - δ ≤ ∑ w : Places, localTwistBound w) :
    -(δ + ∑ γ : Γ, err γ) ≤ α * (n i₀ : ℝ) := by
  have hub_all :
      (∑ γ : Γ, archLogMag γ) ≤
        (∑ γ : Γ, h_base γ) + α * (n i₀ : ℝ) + ∑ γ : Γ, err γ := by
    have hsplit_lhs :
        archLogMag γ₀ + ∑ γ ∈ Finset.univ.erase γ₀, archLogMag γ = ∑ γ : Γ, archLogMag γ :=
      Finset.add_sum_erase Finset.univ archLogMag (Finset.mem_univ γ₀)
    have hsplit_base :
        h_base γ₀ + ∑ γ ∈ Finset.univ.erase γ₀, h_base γ = ∑ γ : Γ, h_base γ :=
      Finset.add_sum_erase Finset.univ h_base (Finset.mem_univ γ₀)
    have hsplit_err :
        err γ₀ + ∑ γ ∈ Finset.univ.erase γ₀, err γ = ∑ γ : Γ, err γ :=
      Finset.add_sum_erase Finset.univ err (Finset.mem_univ γ₀)
    have hrest :
        (∑ γ ∈ Finset.univ.erase γ₀, archLogMag γ) ≤
          (∑ γ ∈ Finset.univ.erase γ₀, h_base γ) + ∑ γ ∈ Finset.univ.erase γ₀, err γ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun γ hγ => haux γ (Finset.mem_erase.mp hγ).1
    linarith [hsplit_lhs, hsplit_base, hsplit_err, htarget, hrest]
  linarith [hbase_capture, hpf, hub_all]

/-- **Conditional Integer Order Non-Negativity under Sub-Quantum Total Error**:
under all hypotheses of `noncovariant_seed_single_embedding_concentration` together with `0 < α`
and the strict sub-quantum error threshold `δ + ∑ γ : Γ, err γ < α`, integrality of `n i₀ : ℤ`
upgrades `-(δ + ∑ γ, err γ) ≤ α * n i₀` to `0 ≤ n i₀`. -/
theorem noncovariant_seed_integer_order_nonneg_of_subquantum_error
    {Γ ι Places : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Places]
    (archLogMag h_base err : Γ → ℝ) (localTwistBound : Places → ℝ)
    (γ₀ : Γ) (i₀ : ι) (α δ : ℝ) (n : ι → ℤ)
    (hα : 0 < α)
    (herr : δ + ∑ γ : Γ, err γ < α)
    (htarget : archLogMag γ₀ ≤ h_base γ₀ + α * (n i₀ : ℝ) + err γ₀)
    (haux : ∀ γ : Γ, γ ≠ γ₀ → archLogMag γ ≤ h_base γ + err γ)
    (hpf : (∑ w : Places, localTwistBound w) ≤ ∑ γ : Γ, archLogMag γ)
    (hbase_capture : (∑ γ : Γ, h_base γ) - δ ≤ ∑ w : Places, localTwistBound w) :
    0 ≤ n i₀ := by
  have hconc :=
    noncovariant_seed_single_embedding_concentration archLogMag h_base err localTwistBound
      γ₀ i₀ α δ n htarget haux hpf hbase_capture
  have hgt_neg_one_real : (-1 : ℝ) < (n i₀ : ℝ) := by
    nlinarith [hconc, herr, hα]
  have hgt_neg_one_int : (-1 : ℤ) < n i₀ := by
    exact_mod_cast hgt_neg_one_real
  omega

/-- **Algebraic Chinese Remainder Theorem Split-Place Determinant Congruence**:
for **any** commutative ring `R`, ring endomorphism `conjMap : R →+* R`, comaximal ideals
`I_plus, I_minus : Ideal R` (`IsCoprime I_plus I_minus`, e.g. split primes above `ℓ` in `𝓞_E`)
stabilized by `conjMap` (in particular for `conjMap = RingHom.id R` on totally real `E = ℚ(√5)`),
valuation exponent `k : ℕ`, and input matrices `M_plus, M_minus : Matrix μ ν R`, there exists a
single matrix `X : Matrix μ ν R` whose algebraic Gram determinant
`H_tilde = (algebraicGramMatrix conjMap X).det ∈ R` simultaneously satisfies
`H_tilde - (algebraicGramMatrix conjMap M_plus).det ∈ I_plus ^ k` and
`H_tilde - (algebraicGramMatrix conjMap M_minus).det ∈ I_minus ^ k`.
(Note: this theorem is purely algebraic; controlling the archimedean norm and baseline capture of
`X` as required by `noncovariant_seed_single_embedding_concentration` requires separate analytic
estimates.) -/
theorem crt_comaximal_split_place_fixed_determinant {R μ ν : Type*} [CommRing R]
    [Fintype μ] [Fintype ν] [DecidableEq ν]
    (conjMap : R →+* R) (I_plus I_minus : Ideal R)
    (hcoprime : IsCoprime I_plus I_minus)
    (hstab_plus : ∀ x ∈ I_plus, conjMap x ∈ I_plus)
    (hstab_minus : ∀ x ∈ I_minus, conjMap x ∈ I_minus)
    (k : ℕ) (M_plus M_minus : Matrix μ ν R) :
    ∃ X : Matrix μ ν R,
      (∀ (r : μ) (c : ν), X r c - M_plus r c ∈ I_plus ^ k) ∧
      (∀ (r : μ) (c : ν), X r c - M_minus r c ∈ I_minus ^ k) ∧
      (algebraicGramMatrix conjMap X).det - (algebraicGramMatrix conjMap M_plus).det ∈
        I_plus ^ k ∧
      (algebraicGramMatrix conjMap X).det - (algebraicGramMatrix conjMap M_minus).det ∈
        I_minus ^ k := by
  have hcop_pow : IsCoprime (I_plus ^ k) (I_minus ^ k) := hcoprime.pow
  rw [Ideal.isCoprime_iff_exists] at hcop_pow
  obtain ⟨a, ha, b, hb, hab⟩ := hcop_pow
  let X : Matrix μ ν R := fun r c => b * M_plus r c + a * M_minus r c
  have hX_plus : ∀ (r : μ) (c : ν), X r c - M_plus r c ∈ I_plus ^ k := by
    intro r c
    have heq : X r c - M_plus r c = a * (M_minus r c - M_plus r c) := by
      dsimp [X]
      linear_combination (M_plus r c) * hab
    rw [heq]
    exact (I_plus ^ k).mul_mem_right _ ha
  have hX_minus : ∀ (r : μ) (c : ν), X r c - M_minus r c ∈ I_minus ^ k := by
    intro r c
    have heq : X r c - M_minus r c = b * (M_plus r c - M_minus r c) := by
      dsimp [X]
      linear_combination (M_minus r c) * hab
    rw [heq]
    exact (I_minus ^ k).mul_mem_right _ hb
  have hpow_stab : ∀ (J : Ideal R), (∀ x ∈ J, conjMap x ∈ J) →
      ∀ x ∈ J ^ k, conjMap x ∈ J ^ k := by
    intro J hJ x hx
    have hle : (J ^ k).map conjMap ≤ J ^ k := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' (Ideal.map_le_iff_le_comap.mpr hJ) k
    exact hle (Ideal.mem_map_of_mem conjMap hx)
  have hdet_cong : ∀ (J : Ideal R) (M : Matrix μ ν R),
      (∀ x ∈ J ^ k, conjMap x ∈ J ^ k) →
      (∀ (r : μ) (c : ν), X r c - M r c ∈ J ^ k) →
      (algebraicGramMatrix conjMap X).det - (algebraicGramMatrix conjMap M).det ∈ J ^ k := by
    intro J M hJk hXM
    rw [← Ideal.Quotient.eq]
    let q : R →+* R ⧸ (J ^ k) := Ideal.Quotient.mk (J ^ k)
    rw [RingHom.map_det q, RingHom.map_det q, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp only [algebraicGramMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : q (X r j) = q (M r j) := Ideal.Quotient.eq.mpr (hXM r j)
    have h2 : q (conjMap (X r i)) = q (conjMap (M r i)) := by
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      exact hJk _ (hXM r i)
    rw [h1, h2]
  exact ⟨X, hX_plus, hX_minus,
    hdet_cong I_plus M_plus (hpow_stab I_plus hstab_plus) hX_plus,
    hdet_cong I_minus M_minus (hpow_stab I_minus hstab_minus) hX_minus⟩

/-- **Explicit Golden-Integer Split-Prime Bezout Certificate at `ℓ = 11` in `ℤ[φ]`**:
in any commutative ring `R` containing an element `φ` with `φ² = φ + 1` (modeling `𝓞_{ℚ(√5)} = ℤ[φ]`),
the conjugate split factors `3 + φ` and `4 - φ` satisfy `(3 + φ) * (4 - φ) = 11` and the exact
Bezout comaximality identity `(3 + φ) * (14 - 7 * φ) + (4 - φ) * (-8 + 2 * φ) = 1`, certifying
`IsCoprime (Ideal.span {3 + φ}) (Ideal.span {4 - φ})`. -/
theorem goldenInteger_eleven_split_bezout {R : Type*} [CommRing R] (φ : R)
    (hφ : φ ^ 2 = φ + 1) :
    (3 + φ) * (4 - φ) = (11 : R) ∧
    (3 + φ) * (14 - 7 * φ) + (4 - φ) * (-8 + 2 * φ) = 1 ∧
    IsCoprime (Ideal.span ({3 + φ} : Set R)) (Ideal.span ({4 - φ} : Set R)) := by
  have hprod : (3 + φ) * (4 - φ) = (11 : R) := by
    linear_combination -hφ
  have hbez : (3 + φ) * (14 - 7 * φ) + (4 - φ) * (-8 + 2 * φ) = 1 := by
    linear_combination -9 * hφ
  refine ⟨hprod, hbez, ?_⟩
  rw [Ideal.isCoprime_iff_exists]
  exact ⟨(3 + φ) * (14 - 7 * φ), Ideal.mem_span_singleton.mpr ⟨14 - 7 * φ, rfl⟩,
         (4 - φ) * (-8 + 2 * φ), Ideal.mem_span_singleton.mpr ⟨-8 + 2 * φ, rfl⟩,
         hbez⟩

/-- **Conditional Icosahedral (`A₅`) Split-Place Asymmetric Twist Dipole Reduction**:
1. For **any** strictly asymmetric split-place weights `0 ≤ α_lo < α_hi`:
   - the `ord ζ_L = 4` Galois-orbit conjugate dipole `Θ_blind = ![0, -1, 1, 1, 0]` of
     `a5_galois_dipole_barrier_at_zetaOrder_four` violates the `(n 1, n 2)` split-place twist
     inequality (`α_hi * (-1) + α_lo * 1 < 0`);
   - **conditionally** on `IsA5MonomialNonneg n`, `IsA5RationalOrbitNonneg n` (which explicitly
     requires `0 ≤ n 0`, `0 ≤ n 1 + n 2`, `0 ≤ n 3`, `0 ≤ n 4`),
     `0 ≤ α_hi * n 1 + α_lo * n 2`, and `0 ≤ α_lo * n 1 + α_hi * n 2`, every `n : Fin 5 → ℤ` with
     `heilbronnZetaOrder a5CharacterSystem n ≤ 5` satisfies `0 ≤ n i` for all `i : Fin 5`.
2. Conditionally on `IsA5RationalOrbitNonneg n` (including `0 ≤ n 3`) and single-branch `(n 1, n 2)`
   inequalities `0 ≤ α_hi * n 1` and `0 ≤ α_hi * n 2` (`0 < α_hi`), `0 ≤ n i` holds for all
   `i : Fin 5` at arbitrary `heilbronnZetaOrder a5CharacterSystem n ∈ ℤ`. -/
theorem icosahedral_split_place_twist_eliminates_poles :
    (∀ {α_lo α_hi : ℝ}, 0 ≤ α_lo → α_lo < α_hi →
      (let n_blind : Fin 5 → ℤ := ![0, -1, 1, 1, 0]
       α_hi * (n_blind 1 : ℝ) + α_lo * (n_blind 2 : ℝ) < 0) ∧
      (∀ n : Fin 5 → ℤ,
        IsA5MonomialNonneg n →
        IsA5RationalOrbitNonneg n →
        heilbronnZetaOrder a5CharacterSystem n ≤ 5 →
        0 ≤ α_hi * (n 1 : ℝ) + α_lo * (n 2 : ℝ) →
        0 ≤ α_lo * (n 1 : ℝ) + α_hi * (n 2 : ℝ) →
        ∀ i : Fin 5, 0 ≤ n i)) ∧
    (∀ {α_hi : ℝ}, 0 < α_hi →
      ∀ n : Fin 5 → ℤ,
        IsA5RationalOrbitNonneg n →
        0 ≤ α_hi * (n 1 : ℝ) →
        0 ≤ α_hi * (n 2 : ℝ) →
        ∀ i : Fin 5, 0 ≤ n i) := by
  refine ⟨?_, ?_⟩
  · intro α_lo α_hi _hlo_nn hlt
    refine ⟨by simp; linarith, ?_⟩
    intro n hmon hrat hzeta htw1 htw2
    rw [a5_heilbronnZetaOrder_eq] at hzeta
    rcases hrat with ⟨hr0, hr12, hr3, hr4⟩
    have h8 := hmon 8
    simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h8
    have h9 := hmon 9
    simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h9
    have hn12 : 0 ≤ n 1 ∧ 0 ≤ n 2 := by
      by_cases hsum_pos : 1 ≤ n 1 + n 2
      · omega
      · have hsum_zero : n 1 + n 2 = 0 := by omega
        have hsum_real : (n 1 : ℝ) + (n 2 : ℝ) = 0 := by exact_mod_cast hsum_zero
        have hn2_eq : (n 2 : ℝ) = -(n 1 : ℝ) := by linarith
        rw [hn2_eq] at htw1 htw2
        have hgap : 0 < α_hi - α_lo := by linarith
        have hn1_real_zero : (n 1 : ℝ) = 0 := by nlinarith [htw1, htw2, hgap]
        have hn1_zero : n 1 = 0 := by exact_mod_cast hn1_real_zero
        omega
    intro i
    fin_cases i
    · exact hr0
    · exact hn12.1
    · exact hn12.2
    · exact hr3
    · exact hr4
  · intro α_hi hhi n hrat htw1 htw2
    rcases hrat with ⟨hr0, _hr12, hr3, hr4⟩
    have hn1_real : 0 ≤ (n 1 : ℝ) := by nlinarith [htw1, hhi]
    have hn2_real : 0 ≤ (n 2 : ℝ) := by nlinarith [htw2, hhi]
    have hn1 : 0 ≤ n 1 := by exact_mod_cast hn1_real
    have hn2 : 0 ≤ n 2 := by exact_mod_cast hn2_real
    intro i
    fin_cases i
    · exact hr0
    · exact hn1
    · exact hn2
    · exact hr3
    · exact hr4

/-- **Independence of Rational Quartic `χ₄`-Positivity from `(n 1, n 2)` Split-Place Twists**:
the base-field-zero rational quartic pole `a5RationalQuarticPole = ![1, 1, 1, -1, 0]`
(`a5_fixed_embedding_rational_quartic_pole_barrier`) satisfies `IsA5MonomialNonneg`, has
`n 1 = n 2 = 1`, and passes **both** `(n 1, n 2)` split-place twist inequalities
`0 ≤ α_hi * n 1 + α_lo * n 2` and `0 ≤ α_lo * n 1 + α_hi * n 2` for every `0 ≤ α_lo, α_hi`, while
violating `IsA5RationalOrbitNonneg` specifically at `n 3 = -1 < 0`. Consequently, `(n 1, n 2)`
split-place twists resolve only the conjugate `(χ_{3a}, χ_{3b})` dipole `![0, -1, 1, 1, 0]`;
excluding `a5RationalQuarticPole` (which itself satisfies `n 0 + n 3 = 0`) requires an independent
`0 ≤ n 3` certification (such as unshifted Weil–Schur positivity in
`icosahedral_equivariant_gram_breaks_all_three_barriers`, `n 0 = 0` together with `n 0 + n 3 = 0`,
or joint quintic and sextic subfield Dedekind-zeta non-vanishing `n 0 + n 3 = 0 ∧ n 0 + n 4 = 0`
under `IsA5MonomialNonneg` in `icosahedral_monomial_quintic_sextic_nonvanishing_eliminates_poles`). -/
theorem icosahedral_quartic_pole_passes_split_place_twists :
    IsA5MonomialNonneg a5RationalQuarticPole ∧
    (∀ (α_lo α_hi : ℝ), 0 ≤ α_lo → 0 ≤ α_hi →
      0 ≤ α_hi * (a5RationalQuarticPole 1 : ℝ) + α_lo * (a5RationalQuarticPole 2 : ℝ) ∧
      0 ≤ α_lo * (a5RationalQuarticPole 1 : ℝ) + α_hi * (a5RationalQuarticPole 2 : ℝ)) ∧
    a5RationalQuarticPole 3 = -1 ∧
    ¬ IsA5RationalOrbitNonneg a5RationalQuarticPole := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro m
    fin_cases m <;> decide
  · intro α_lo α_hi hlo hhi
    dsimp [a5RationalQuarticPole]
    push_cast
    exact ⟨by linarith, by linarith⟩
  · unfold IsA5RationalOrbitNonneg a5RationalQuarticPole
    decide

end SplitPlaceTwistsAndIcosahedralElimination

end

end TruthMines.StepanovWeilEquivariantGramBreakthrough
