import TruthMines.YauMinimalHypersurfaceEigenvalue.QuarticFKMBogomolnyAndFiberMean

/-!
# Unconditional Second Distinct Laplace–Beltrami Eigenvalue (`λ_next = 2n`) and Low Spectrum of the Infinite Quartic `(1, k)` FKM Minimal Hypersurface Family

For every integer `k ≥ 1`, let `M_{1,k}^{2k+2} = quarticFKM1k k hk ⊂ S^{2k+3}` (`n = 2k + 2`) be the
quartic `(1, k)` Ferus–Karcher–Münzner minimal isoparametric hypersurface. While `λ₁(M_{1,k}^{2k+2}) = n`
with multiplicity `n + 2` (`ker(Δ + n) = V_X`) is known in the literature via R. Takagi's
homogeneity classification (*J. Differential Geom.* 11 (1976), 225–233) and H. Muto, Y. Ohnita,
and H. Urakawa (*Tohoku Math. J.* 36 (1984), 253–267; cited in Z. Tang and W. Yan,
*J. Differential Geom.* 94 (2013), 521–540, Theorem 1.1 and Remark 1.1), whether B. Solomon's
universal eigenvalue `2n` (*Math. Ann.* 293 (1992), 387–398) is the **second distinct positive
eigenvalue** `λ_next(M^n) = 2n`—highlighted in J. Ge's discussion following **Problem 2**
(`arXiv:1910.12229v1`, 2019, p. 3; cf. J. Ge and Z. Tang, `arXiv:1709.07235`)—was previously proved
in the `(1, k)` family only for `k = 1` (G. Ball, J. Madnick, and U. Semmelmann,
`arXiv:2310.19404v3`, 2023) and remained open for all `k ≥ 2`.

This file completes the mode-by-mode Stiefel `S¹`-Fourier spectral analysis across all `k ≥ 1`,
formalizing the supporting first-eigenvalue and first-eigenspace characterization needed to
identify `V_X^⊥` with the true orthogonal complement of the `λ₁`-eigenspace and unconditionally
proving `λ_next(M_{1,k}^{2k+2}) = 2n = 4(k + 1)` (giving partial progress on Ge's Problem 2 by
determining the exact low spectrum up to `2n`):

1. **Section 1 (`fkm_mode_zero_lower`)**: Every `R_π`-periodic mean-zero `C¹` mode `A_0` on
   `StiefelV2 k` satisfies `4(k + 1) ∫_{V_2} A_0² ≤ ∫_{V_2} E_0(A_0)`.
2. **Section 2 (`quarticFKM1k_trueFirstEigenvalue`)**: Supporting formalization of the known first
   eigenvalue `trueFirstEigenvalue (quarticFKM1k k hk) = ((2 * k + 2 : ℕ) : ℝ)` (`= n`).
3. **Section 3 (`fkm_mode_one_lower`)**: Every `R_π`-antiperiodic `C¹` mode `(A_1, B_1)` satisfying
   the `2k + 4` coordinate orthogonality relations satisfies
   `4(k + 1) ∫_{V_2} (A_1² + B_1²) ≤ ∫_{V_2} E_1(A_1, B_1)`.
4. **Section 4 (`quarticFKM1k_first_eigenspace_eq_coord_span`,
   `quarticFKM1k_secondDistinctEigenvalue`, `quarticFKM1k_eigenvalue_spectrum_gap`)**:
   - Supporting first-eigenspace characterization `ker(Δ_{M_{1,k}} + (2k + 2)) = V_X` (multiplicity
     `2k + 4 = n + 2`; Muto–Ohnita–Urakawa 1984), certifying that `secondDistinctEigenvalue`
     (defined over mean-zero `C¹` functions orthogonal to `V_X`) is the genuine second distinct
     positive eigenvalue,
   - **Main new advance**: unconditional proof of the Solomon second-eigenvalue conjecture for the
     entire `(1, k)` quartic FKM family (`∀ k ≥ 1`, new for all `k ≥ 2`):
     `secondDistinctEigenvalue (quarticFKM1k k hk) = 4 * ((k : ℝ) + 1)` (`= 2n`), attained by the
     Clifford quadratic forms `fkmQ0 k` and `fkmQ1 k`,
   - Ambient-`C²` PDE spectral gap trichotomy `λ = 0 ∨ λ = 2k + 2 ∨ 4(k + 1) ≤ λ` for all
     global `C²` ambient extensions (`TwiceDiffAmbientFunction (2 * k + 4)`).
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Mode `m = 0` Spectral Bound (`4(k + 1) ∫ A² ≤ ∫ E_0(A)`) -/

lemma SurfaceIntegralFunctional.eval_add {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    (f g : Sigma → ℝ) (hf : Continuous f) (hg : Continuous g) :
    I.eval (fun p => f p + g p) (pcont_add hf hg) = I.eval f hf + I.eval g hg :=
  I.map_add f g hf hg (hab := pcont_add hf hg)

lemma SurfaceIntegralFunctional.eval_sub {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    (f g : Sigma → ℝ) (hf : Continuous f) (hg : Continuous g) :
    I.eval (fun p => f p - g p) (pcont_sub hf hg) = I.eval f hf - I.eval g hg :=
  I.map_sub f g hf hg (hs := pcont_sub hf hg)

lemma SurfaceIntegralFunctional.eval_smul {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    (c : ℝ) (f : Sigma → ℝ) (hf : Continuous f) :
    I.eval (fun p => c * f p) (pcont_const_mul c hf) = c * I.eval f hf :=
  I.map_const_mul c f hf (hcf := pcont_const_mul c hf)

lemma stiefelFlip1_invol {k : ℕ} (p : StiefelV2 k) :
    stiefelFlip1 (stiefelFlip1 p) = p := by
  apply Subtype.ext; ext i <;> simp [stiefelFlip1]

lemma stiefelFlip2_invol {k : ℕ} (p : StiefelV2 k) :
    stiefelFlip2 (stiefelFlip2 p) = p := by
  apply Subtype.ext; ext i <;> simp [stiefelFlip2]

lemma stiefelSwap_invol {k : ℕ} (p : StiefelV2 k) :
    stiefelSwap (stiefelSwap p) = p := by
  apply Subtype.ext; ext i <;> simp [stiefelSwap]

lemma stiefelFlip1_flip2_comm {k : ℕ} (p : StiefelV2 k) :
    stiefelFlip1 (stiefelFlip2 p) = stiefelFlip2 (stiefelFlip1 p) := by
  apply Subtype.ext; ext i <;> simp [stiefelFlip1, stiefelFlip2]

lemma stiefelRot_pi_eq_flip1_flip2 {k : ℕ} (p : StiefelV2 k) :
    stiefelRot Real.pi p = stiefelFlip1 (stiefelFlip2 p) := by
  apply Subtype.ext; ext i <;>
    simp [stiefelRot, stiefelRightAct, o2RotMat, stiefelFlip1, stiefelFlip2,
      Real.cos_pi, Real.sin_pi]

lemma stiefelRot_half_pi_eq_flip2_swap {k : ℕ} (p : StiefelV2 k) :
    stiefelRot (Real.pi / 2) p = stiefelFlip2 (stiefelSwap p) := by
  apply Subtype.ext; ext i <;>
    simp [stiefelRot, stiefelRightAct, o2RotMat, stiefelFlip2, stiefelSwap,
      Real.cos_pi_div_two, Real.sin_pi_div_two]

lemma stiefelSwap_flip1 {k : ℕ} (p : StiefelV2 k) :
    stiefelSwap (stiefelFlip1 p) = stiefelFlip2 (stiefelSwap p) := by
  apply Subtype.ext; ext i <;> simp [stiefelSwap, stiefelFlip1, stiefelFlip2]

lemma stiefelSwap_flip2 {k : ℕ} (p : StiefelV2 k) :
    stiefelSwap (stiefelFlip2 p) = stiefelFlip1 (stiefelSwap p) := by
  apply Subtype.ext; ext i <;> simp [stiefelSwap, stiefelFlip1, stiefelFlip2]

/-- Pointwise linearity of `stiefelRotGrad`, `stiefelD1`, and `stiefelD2` in the ambient gradient field. -/
lemma stiefelOps_linear {k : ℕ} (a b : ℝ)
    (dF dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (p : StiefelV2 k) :
    let dH : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y c => a * dF y c + b * dG y c
    stiefelRotGrad dH p = a * stiefelRotGrad dF p + b * stiefelRotGrad dG p ∧
    (∀ i : Fin (k + 2), stiefelD1 dH p i = a * stiefelD1 dF p i + b * stiefelD1 dG p i) ∧
    (∀ i : Fin (k + 2), stiefelD2 dH p i = a * stiefelD2 dF p i + b * stiefelD2 dG p i) := by
  intro dH
  have hdotL : ∀ v : Fin (k + 2) → ℝ,
      vecDot (fkmLeft k (dH (fkmStiefelEmbed k p))) v =
        a * vecDot (fkmLeft k (dF (fkmStiefelEmbed k p))) v +
        b * vecDot (fkmLeft k (dG (fkmStiefelEmbed k p))) v := by
    intro v; unfold vecDot fkmLeft; dsimp [dH]
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdotR : ∀ v : Fin (k + 2) → ℝ,
      vecDot (fkmRight k (dH (fkmStiefelEmbed k p))) v =
        a * vecDot (fkmRight k (dF (fkmStiefelEmbed k p))) v +
        b * vecDot (fkmRight k (dG (fkmStiefelEmbed k p))) v := by
    intro v; unfold vecDot fkmRight; dsimp [dH]
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · unfold stiefelRotGrad; rw [hdotL, hdotR]; ring
  · unfold stiefelD1 stiefelHorizProj; rw [hdotL, hdotL]; dsimp [fkmLeft, dH]; ring
  · unfold stiefelD2 stiefelHorizProj; rw [hdotR, hdotR]; dsimp [fkmRight, dH]; ring

/-- Integral of an odd continuous function under an involution preserving a `SurfaceIntegralFunctional` vanishes. -/
lemma SurfaceIntegralFunctional.eval_eq_zero_of_invol_odd {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    {τ : Sigma → Sigma} (hτ : Continuous τ)
    (hinv : ∀ (g : Sigma → ℝ) (hg : Continuous g), I.eval (fun p => g (τ p)) (hg.comp hτ) = I.eval g hg)
    {f : Sigma → ℝ} (hf : Continuous f) (hodd : ∀ p : Sigma, f (τ p) = -f p) :
    I.eval f hf = 0 := by
  have h1 : I.eval (fun p => f (τ p)) (hf.comp hτ) = -I.eval f hf := by
    have hneg : I.eval (fun p => -f p) (pcont_neg hf) = -I.eval f hf := by
      have h := I.eval_smul (-1 : ℝ) f hf
      have hc : I.eval (fun p => (-1 : ℝ) * f p) (pcont_const_mul (-1) hf) =
          I.eval (fun p => -f p) (pcont_neg hf) :=
        I.eval_congr _ _ (fun _ => by ring)
      linarith
    exact (I.eval_congr _ (pcont_neg hf) hodd).trans hneg
  linarith [hinv f hf, h1]

/-- Key FKM harmonic-mean algebraic inequality: since `fkmC1 k + fkmC2 k = fkmC1 k * fkmC2 k > 0`,
`4 * u² ≤ fkmC1 k * (u + w)² + fkmC2 k * (u - w)²` for all `u, w ∈ ℝ`. -/
lemma fkm_c1_c2_harmonic_sq_le {k : ℕ} (hk : 1 ≤ k) (u w : ℝ) :
    4 * u ^ 2 ≤ fkmC1 k * (u + w) ^ 2 + fkmC2 k * (u - w) ^ 2 := by
  have hrad := fkm_radii_identities hk
  have hr1 : 0 < fkmR1 k := hrad.2.2.2.1
  have hr2 : 0 < fkmR2 k := hrad.2.2.2.2.1
  have hc1_pos : 0 < fkmC1 k := by unfold fkmC1; positivity
  have hc2_pos : 0 < fkmC2 k := by unfold fkmC2; positivity
  have hsum_pos : 0 < fkmC1 k + fkmC2 k := add_pos hc1_pos hc2_pos
  have hsum_eq_prod : fkmC1 k + fkmC2 k = fkmC1 k * fkmC2 k :=
    hrad.2.2.2.2.2.2.2.2.2.2.1.trans hrad.2.2.2.2.2.2.2.2.2.2.2.symm
  have hident :
      (fkmC1 k + fkmC2 k) * (fkmC1 k * (u + w) ^ 2 + fkmC2 k * (u - w) ^ 2 - 4 * u ^ 2) =
        ((fkmC1 k + fkmC2 k) * w + (fkmC1 k - fkmC2 k) * u) ^ 2 +
          4 * (fkmC1 k * fkmC2 k - (fkmC1 k + fkmC2 k)) * u ^ 2 := by ring
  rw [hsum_eq_prod] at hident
  have hmul_nn : 0 ≤ (fkmC1 k * fkmC2 k) *
      (fkmC1 k * (u + w) ^ 2 + fkmC2 k * (u - w) ^ 2 - 4 * u ^ 2) := by
    rw [hident]
    nlinarith [sq_nonneg ((fkmC1 k * fkmC2 k) * w + (fkmC1 k - fkmC2 k) * u)]
  rw [← hsum_eq_prod] at hmul_nn
  have hsub_nn : 0 ≤ fkmC1 k * (u + w) ^ 2 + fkmC2 k * (u - w) ^ 2 - 4 * u ^ 2 :=
    nonneg_of_mul_nonneg_right hmul_nn hsum_pos
  linarith

/-- **Mode `m = 0` Lower Bound (`∀ k ≥ 1`)**:
For every `R_π`-periodic `C¹` function `A` on an open neighborhood `U` of `StiefelV2 k` with
`∫_{V_2} A = 0`, `4(k + 1) ∫_{V_2} A² ≤ ∫_{V_2} E_0(A)`. -/
theorem fkm_mode_zero_lower {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {A : (Fin (2 * k + 4) → ℝ) → ℝ} {dA : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hA : HasContPartialsOn U A dA)
    (hpi : ∀ p : StiefelV2 k,
      A (fkmStiefelEmbed k (stiefelRot Real.pi p)) = A (fkmStiefelEmbed k p))
    (hmean : (stiefelV2Integral k).eval
      (fun p => A (fkmStiefelEmbed k p))
      ((hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub) = 0) :
    let hAc : Continuous (fun p : StiefelV2 k => A (fkmStiefelEmbed k p)) :=
      (hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (4 * ((k : ℝ) + 1)) *
      (stiefelV2Integral k).eval (fun p => (A (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAc) ≤
    (stiefelV2Integral k).eval (fkmModeZeroDensity k dA)
      (continuous_fkmModeZeroDensity hsub hA) := by
  intro hAc
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hrad := fkm_radii_identities hk
  have hr1 : 0 < fkmR1 k := hrad.2.2.2.1
  have hr2 : 0 < fkmR2 k := hrad.2.2.2.2.1
  have hc1_nn : 0 ≤ fkmC1 k := by unfold fkmC1; positivity
  have hc2_nn : 0 ≤ fkmC2 k := by unfold fkmC2; positivity
  have hc_sum : fkmC1 k + fkmC2 k = 4 * ((k : ℝ) + 1) / (k : ℝ) := hrad.2.2.2.2.2.2.2.2.2.2.1
  -- Step 1: Split `A = Aee + Aoo` under `fkmBlockFlip1 k` on `U₁ = U ∩ (fkmBlockFlip1 k ⁻¹' U)`:
  let U₁ : Set (Fin (2 * k + 4) → ℝ) := U ∩ (fkmBlockFlip1 k ⁻¹' U)
  have hU₁ : IsOpen U₁ := hU.inter (hU.preimage (continuous_fkmBlockFlip1 k))
  have hsub₁ : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U₁ := fun p =>
    ⟨hsub p, by change fkmBlockFlip1 k (fkmStiefelEmbed k p) ∈ U; rw [fkmBlockFlip1_embed]; exact hsub _⟩
  let A₁ : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => A (fkmBlockFlip1 k y)
  let dA₁ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => if a.1 < k + 2 then -dA (fkmBlockFlip1 k y) a else dA (fkmBlockFlip1 k y) a
  have hA_U₁ : HasContPartialsOn U₁ A dA := hA.mono Set.inter_subset_left
  have hA₁_U₁ : HasContPartialsOn U₁ A₁ dA₁ :=
    (hasContPartialsOn_comp_fkmBlockFlip1 hA).mono Set.inter_subset_right
  let Aee : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (1 / 2 : ℝ) * (A y + A₁ y)
  let dAee : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => (1 / 2 : ℝ) * (dA y a + dA₁ y a)
  let Aoo : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (1 / 2 : ℝ) * (A y - A₁ y)
  let dAoo : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => (1 / 2 : ℝ) * (dA y a - dA₁ y a)
  have hAee : HasContPartialsOn U₁ Aee dAee := (hA_U₁.add hA₁_U₁).const_mul (1 / 2)
  have hAoo : HasContPartialsOn U₁ Aoo dAoo := (hA_U₁.sub hA₁_U₁).const_mul (1 / 2)
  have hA₁c : Continuous (fun p : StiefelV2 k => A₁ (fkmStiefelEmbed k p)) :=
    (hA₁_U₁.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  have hAeec : Continuous (fun p : StiefelV2 k => Aee (fkmStiefelEmbed k p)) :=
    (hAee.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  have hAooc : Continuous (fun p : StiefelV2 k => Aoo (fkmStiefelEmbed k p)) :=
    (hAoo.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  -- Parallelogram L² and E_0 decoupling for `A = Aee + Aoo`:
  have hL2_split₁ :
      (stiefelV2Integral k).eval (fun p => (A (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAc) =
        (stiefelV2Integral k).eval (fun p => (Aee (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAeec) +
        (stiefelV2Integral k).eval (fun p => (Aoo (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAooc) := by
    have hflip_sq :
        (stiefelV2Integral k).eval (fun p => (A₁ (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hA₁c) =
          (stiefelV2Integral k).eval (fun p => (A (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAc) := by
      refine ((stiefelV2Integral k).eval_congr _ ((pcont_sq hAc).comp (continuous_stiefelFlip1 k)) (fun p => ?_)).trans
        (stiefelV2Integral_flip1_inv hk _ (pcont_sq hAc))
      dsimp [A₁]; rw [fkmBlockFlip1_embed]
    have hpar :
        (stiefelV2Integral k).eval (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (A₁ (fkmStiefelEmbed k p)) ^ 2)
            (pcont_add (pcont_sq hAc) (pcont_sq hA₁c)) =
          (stiefelV2Integral k).eval (fun p => 2 * ((Aee (fkmStiefelEmbed k p)) ^ 2 + (Aoo (fkmStiefelEmbed k p)) ^ 2))
            (pcont_const_mul 2 (pcont_add (pcont_sq hAeec) (pcont_sq hAooc))) :=
      (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [Aee, Aoo]; ring)
    rw [(stiefelV2Integral k).eval_add _ _ (pcont_sq hAc) (pcont_sq hA₁c),
      (stiefelV2Integral k).eval_smul 2 _ (pcont_add (pcont_sq hAeec) (pcont_sq hAooc)),
      (stiefelV2Integral k).eval_add _ _ (pcont_sq hAeec) (pcont_sq hAooc), hflip_sq] at hpar
    linarith
  have hE0_split₁ :
      (stiefelV2Integral k).eval (fkmModeZeroDensity k dA) (continuous_fkmModeZeroDensity hsub hA) =
        (stiefelV2Integral k).eval (fkmModeZeroDensity k dAee) (continuous_fkmModeZeroDensity hsub₁ hAee) +
        (stiefelV2Integral k).eval (fkmModeZeroDensity k dAoo) (continuous_fkmModeZeroDensity hsub₁ hAoo) := by
    have hcA := continuous_fkmModeZeroDensity hsub hA
    have hcA₁ := continuous_fkmModeZeroDensity hsub₁ hA₁_U₁
    have hcAee := continuous_fkmModeZeroDensity hsub₁ hAee
    have hcAoo := continuous_fkmModeZeroDensity hsub₁ hAoo
    have hflip_E0 :
        (stiefelV2Integral k).eval (fkmModeZeroDensity k dA₁) hcA₁ =
          (stiefelV2Integral k).eval (fkmModeZeroDensity k dA) hcA := by
      refine ((stiefelV2Integral k).eval_congr _ (hcA.comp (continuous_stiefelFlip1 k)) (fun p => ?_)).trans
        (stiefelV2Integral_flip1_inv hk _ hcA)
      obtain ⟨hr, hd1, hd2⟩ := stiefelOps_comp_fkmBlockFlip1 dA p
      dsimp [dA₁] at hr hd1 hd2 ⊢
      unfold fkmModeZeroDensity vecNormSq
      rw [hr, hd1, hd2]; dsimp
      simp_rw [neg_sq]
    have hpar_pt : ∀ p : StiefelV2 k,
        fkmModeZeroDensity k dA p + fkmModeZeroDensity k dA₁ p =
          2 * (fkmModeZeroDensity k dAee p + fkmModeZeroDensity k dAoo p) := by
      intro p
      have hlin_ee := stiefelOps_linear (1 / 2) (1 / 2) dA dA₁ p
      have hlin_oo := stiefelOps_linear (1 / 2) (-1 / 2) dA dA₁ p
      have hee_eq : dAee = fun y c => (1 / 2 : ℝ) * dA y c + (1 / 2 : ℝ) * dA₁ y c := by
        funext y c; dsimp [dAee]; ring
      have hoo_eq : dAoo = fun y c => (1 / 2 : ℝ) * dA y c + (-1 / 2 : ℝ) * dA₁ y c := by
        funext y c; dsimp [dAoo]; ring
      unfold fkmModeZeroDensity vecNormSq
      rw [hee_eq, hoo_eq, hlin_ee.1, hlin_oo.1]
      simp_rw [hlin_ee.2.1, hlin_ee.2.2, hlin_oo.2.1, hlin_oo.2.2]
      have hs0 :
          (stiefelRotGrad dA p) ^ 2 + (stiefelRotGrad dA₁ p) ^ 2 =
          2 * ((1 / 2 * stiefelRotGrad dA p + 1 / 2 * stiefelRotGrad dA₁ p) ^ 2 +
               (1 / 2 * stiefelRotGrad dA p + (-1 / 2) * stiefelRotGrad dA₁ p) ^ 2) := by ring
      have hs1 :
          (∑ i : Fin (k + 2), (stiefelD1 dA p i) ^ 2) +
            (∑ i : Fin (k + 2), (stiefelD1 dA₁ p i) ^ 2) =
          2 * ((∑ i : Fin (k + 2), (1 / 2 * stiefelD1 dA p i + 1 / 2 * stiefelD1 dA₁ p i) ^ 2) +
               (∑ i : Fin (k + 2), (1 / 2 * stiefelD1 dA p i + (-1 / 2) * stiefelD1 dA₁ p i) ^ 2)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hs2 :
          (∑ i : Fin (k + 2), (stiefelD2 dA p i) ^ 2) +
            (∑ i : Fin (k + 2), (stiefelD2 dA₁ p i) ^ 2) =
          2 * ((∑ i : Fin (k + 2), (1 / 2 * stiefelD2 dA p i + 1 / 2 * stiefelD2 dA₁ p i) ^ 2) +
               (∑ i : Fin (k + 2), (1 / 2 * stiefelD2 dA p i + (-1 / 2) * stiefelD2 dA₁ p i) ^ 2)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      linear_combination ((k : ℝ) + 1) * hs0 + fkmC1 k * hs1 + fkmC2 k * hs2
    have hpar := (stiefelV2Integral k).eval_congr (pcont_add hcA hcA₁)
      (pcont_const_mul 2 (pcont_add hcAee hcAoo)) hpar_pt
    rw [(stiefelV2Integral k).eval_add _ _ hcA hcA₁,
      (stiefelV2Integral k).eval_smul 2 _ (pcont_add hcAee hcAoo),
      (stiefelV2Integral k).eval_add _ _ hcAee hcAoo, hflip_E0] at hpar
    linarith
  -- Parity properties of `Aee` and `Aoo`:
  have hA_flip2_eq_flip1 : ∀ p : StiefelV2 k,
      A (fkmStiefelEmbed k (stiefelFlip2 p)) = A (fkmStiefelEmbed k (stiefelFlip1 p)) := by
    intro p
    have h1 := hpi (stiefelFlip1 p)
    rw [stiefelRot_pi_eq_flip1_flip2, stiefelFlip1_flip2_comm, stiefelFlip1_invol] at h1
    exact h1
  have hAee_flip1 : ∀ p : StiefelV2 k,
      Aee (fkmStiefelEmbed k (stiefelFlip1 p)) = Aee (fkmStiefelEmbed k p) := by
    intro p; dsimp [Aee, A₁]
    rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, stiefelFlip1_invol]; ring
  have hAee_flip2 : ∀ p : StiefelV2 k,
      Aee (fkmStiefelEmbed k (stiefelFlip2 p)) = Aee (fkmStiefelEmbed k p) := by
    intro p; dsimp [Aee, A₁]
    rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, hA_flip2_eq_flip1 p,
      ← stiefelRot_pi_eq_flip1_flip2, hpi p]; ring
  have hAoo_flip1 : ∀ p : StiefelV2 k,
      Aoo (fkmStiefelEmbed k (stiefelFlip1 p)) = -Aoo (fkmStiefelEmbed k p) := by
    intro p; dsimp [Aoo, A₁]
    rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, stiefelFlip1_invol]; ring
  have hAoo_flip2 : ∀ p : StiefelV2 k,
      Aoo (fkmStiefelEmbed k (stiefelFlip2 p)) = -Aoo (fkmStiefelEmbed k p) := by
    intro p; dsimp [Aoo, A₁]
    rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, hA_flip2_eq_flip1 p,
      ← stiefelRot_pi_eq_flip1_flip2, hpi p]; ring
  -- Step 2: Bound `Aoo` (`4(k + 1) ∫ Aoo² ≤ ∫ E_0(Aoo)`):
  have hAoo_bound :
      (4 * ((k : ℝ) + 1)) *
        (stiefelV2Integral k).eval (fun p => (Aoo (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAooc) ≤
      (stiefelV2Integral k).eval (fkmModeZeroDensity k dAoo)
        (continuous_fkmModeZeroDensity hsub₁ hAoo) := by
    have hD2_oo := stiefel_fiber_poincare_first_of_flip2_odd hk hU₁ hsub₁ hAoo hAoo_flip2
    let U₁S : Set (Fin (2 * k + 4) → ℝ) := U₁ ∩ (fkmBlockSwap k ⁻¹' U₁)
    have hU₁S : IsOpen U₁S := hU₁.inter (hU₁.preimage (continuous_fkmBlockSwap k))
    have hsub₁S : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U₁S := fun p =>
      ⟨hsub₁ p, by change fkmBlockSwap k (fkmStiefelEmbed k p) ∈ U₁; rw [fkmBlockSwap_embed]; exact hsub₁ _⟩
    let AooS : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => Aoo (fkmBlockSwap k y)
    let dAooS : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => dAoo (fkmBlockSwap k y) (fkmFlipIdx k a)
    have hAooS : HasContPartialsOn U₁S AooS dAooS :=
      (hasContPartialsOn_comp_fkmBlockSwap hAoo).mono Set.inter_subset_right
    have hAooS_odd2 : ∀ p : StiefelV2 k,
        AooS (fkmStiefelEmbed k (stiefelFlip2 p)) = -AooS (fkmStiefelEmbed k p) := by
      intro p; dsimp [AooS]
      rw [fkmBlockSwap_embed, fkmBlockSwap_embed, stiefelSwap_flip2, hAoo_flip1]
    have hD2_ooS := stiefel_fiber_poincare_first_of_flip2_odd hk hU₁S hsub₁S hAooS hAooS_odd2
    have hAooSc : Continuous (fun p : StiefelV2 k => AooS (fkmStiefelEmbed k p)) :=
      (hAooS.continuousOn_of_isOpen hU₁S).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁S
    have hL2_ooS :
        (stiefelV2Integral k).eval (fun p => (AooS (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAooSc) =
          (stiefelV2Integral k).eval (fun p => (Aoo (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAooc) := by
      refine ((stiefelV2Integral k).eval_congr _ ((pcont_sq hAooc).comp (continuous_stiefelSwap k)) (fun p => ?_)).trans
        (stiefelV2Integral_swap_inv hk _ (pcont_sq hAooc))
      dsimp [AooS]; rw [fkmBlockSwap_embed]
    have hcD1_oo : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dAoo p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub₁ hAoo i))
    have hcD2_oo : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dAoo p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub₁ hAoo i))
    have hcD2_ooS : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dAooS p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub₁S hAooS i))
    have hD1_eq_D2S :
        (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dAooS p)) hcD2_ooS =
          (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAoo p)) hcD1_oo := by
      refine ((stiefelV2Integral k).eval_congr _ (hcD1_oo.comp (continuous_stiefelSwap k)) (fun p => ?_)).trans
        (stiefelV2Integral_swap_inv hk _ hcD1_oo)
      dsimp; rw [(stiefelOps_comp_fkmBlockSwap dAoo p).2.2]
    dsimp only at hD2_oo hD2_ooS
    rw [hL2_ooS, hD1_eq_D2S] at hD2_ooS
    have hcRot_oo : Continuous (fun p : StiefelV2 k => (stiefelRotGrad dAoo p) ^ 2) :=
      pcont_sq (continuous_stiefelRotGrad hsub₁ hAoo)
    have hE0_oo_decomp :
        (stiefelV2Integral k).eval (fkmModeZeroDensity k dAoo)
          (continuous_fkmModeZeroDensity hsub₁ hAoo) =
          ((k : ℝ) + 1) * (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAoo p) ^ 2) hcRot_oo +
            fkmC1 k * (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAoo p)) hcD1_oo +
            fkmC2 k * (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dAoo p)) hcD2_oo := by
      have h1 := pcont_const_mul ((k : ℝ) + 1) hcRot_oo
      have h2 := pcont_const_mul (fkmC1 k) hcD1_oo
      have h3 := pcont_const_mul (fkmC2 k) hcD2_oo
      refine ((stiefelV2Integral k).eval_congr _ (pcont_add (pcont_add h1 h2) h3) (fun _ => rfl)).trans ?_
      rw [(stiefelV2Integral k).eval_add _ _ (pcont_add h1 h2) h3,
        (stiefelV2Integral k).eval_add _ _ h1 h2,
        (stiefelV2Integral k).eval_smul ((k : ℝ) + 1) _ hcRot_oo,
        (stiefelV2Integral k).eval_smul (fkmC1 k) _ hcD1_oo,
        (stiefelV2Integral k).eval_smul (fkmC2 k) _ hcD2_oo]
    have hrot_nn : 0 ≤ ((k : ℝ) + 1) *
        (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAoo p) ^ 2) hcRot_oo :=
      mul_nonneg (by positivity) ((stiefelV2Integral k).nonneg_of_pointwise _ _ (fun _ => sq_nonneg _))
    have hc_prod_k : (fkmC1 k + fkmC2 k) * (k : ℝ) = 4 * ((k : ℝ) + 1) := by
      rw [hc_sum]; exact div_mul_cancel₀ _ hk_ne
    rw [hE0_oo_decomp]
    have hm1 := mul_le_mul_of_nonneg_left hD2_ooS hc1_nn
    have hm2 := mul_le_mul_of_nonneg_left hD2_oo hc2_nn
    have hcomb : (4 * ((k : ℝ) + 1)) *
        (stiefelV2Integral k).eval (fun p => (Aoo (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAooc) =
        fkmC1 k * ((k : ℝ) * (stiefelV2Integral k).eval (fun p => (Aoo (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAooc)) +
        fkmC2 k * ((k : ℝ) * (stiefelV2Integral k).eval (fun p => (Aoo (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAooc)) := by
      rw [← hc_prod_k]; ring
    linarith [hrot_nn, hm1, hm2, hcomb]
  -- Step 3: Bound `Aee` (`4(k + 1) ∫ Aee² ≤ ∫ E_0(Aee)`):
  have hAee_mean : (stiefelV2Integral k).eval (fun p => Aee (fkmStiefelEmbed k p)) hAeec = 0 := by
    have hflip_int :
        (stiefelV2Integral k).eval (fun p => A₁ (fkmStiefelEmbed k p)) hA₁c =
          (stiefelV2Integral k).eval (fun p => A (fkmStiefelEmbed k p)) hAc := by
      refine ((stiefelV2Integral k).eval_congr _ (hAc.comp (continuous_stiefelFlip1 k)) (fun p => ?_)).trans
        (stiefelV2Integral_flip1_inv hk _ hAc)
      dsimp [A₁]; rw [fkmBlockFlip1_embed]
    have hsum_eq :
        (stiefelV2Integral k).eval (fun p => Aee (fkmStiefelEmbed k p)) hAeec =
          (1 / 2 : ℝ) * ((stiefelV2Integral k).eval (fun p => A (fkmStiefelEmbed k p)) hAc +
            (stiefelV2Integral k).eval (fun p => A₁ (fkmStiefelEmbed k p)) hA₁c) := by
      refine ((stiefelV2Integral k).eval_congr _ (pcont_const_mul (1 / 2) (pcont_add hAc hA₁c)) (fun _ => rfl)).trans ?_
      rw [(stiefelV2Integral k).eval_smul (1 / 2) _ (pcont_add hAc hA₁c),
        (stiefelV2Integral k).eval_add _ _ hAc hA₁c]
    rw [hsum_eq, hflip_int, hmean]; ring
  have hAee_bound :
      (4 * ((k : ℝ) + 1)) *
        (stiefelV2Integral k).eval (fun p => (Aee (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAeec) ≤
      (stiefelV2Integral k).eval (fkmModeZeroDensity k dAee)
        (continuous_fkmModeZeroDensity hsub₁ hAee) := by
    let U₂ : Set (Fin (2 * k + 4) → ℝ) := U₁ ∩ (fkmBlockSwap k ⁻¹' U₁)
    have hU₂ : IsOpen U₂ := hU₁.inter (hU₁.preimage (continuous_fkmBlockSwap k))
    have hsub₂ : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U₂ := fun p =>
      ⟨hsub₁ p, by change fkmBlockSwap k (fkmStiefelEmbed k p) ∈ U₁; rw [fkmBlockSwap_embed]; exact hsub₁ _⟩
    let AeeS : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => Aee (fkmBlockSwap k y)
    let dAeeS : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => dAee (fkmBlockSwap k y) (fkmFlipIdx k a)
    have hAee_U₂ : HasContPartialsOn U₂ Aee dAee := hAee.mono Set.inter_subset_left
    have hAeeS_U₂ : HasContPartialsOn U₂ AeeS dAeeS :=
      (hasContPartialsOn_comp_fkmBlockSwap hAee).mono Set.inter_subset_right
    let Ap : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (1 / 2 : ℝ) * (Aee y + AeeS y)
    let dAp : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => (1 / 2 : ℝ) * (dAee y a + dAeeS y a)
    let Am : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (1 / 2 : ℝ) * (Aee y - AeeS y)
    let dAm : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
      fun y a => (1 / 2 : ℝ) * (dAee y a - dAeeS y a)
    have hAp : HasContPartialsOn U₂ Ap dAp := (hAee_U₂.add hAeeS_U₂).const_mul (1 / 2)
    have hAm : HasContPartialsOn U₂ Am dAm := (hAee_U₂.sub hAeeS_U₂).const_mul (1 / 2)
    have hAeeSc : Continuous (fun p : StiefelV2 k => AeeS (fkmStiefelEmbed k p)) :=
      (hAeeS_U₂.continuousOn_of_isOpen hU₂).comp_continuous (continuous_fkmStiefelEmbed k) hsub₂
    have hApc : Continuous (fun p : StiefelV2 k => Ap (fkmStiefelEmbed k p)) :=
      (hAp.continuousOn_of_isOpen hU₂).comp_continuous (continuous_fkmStiefelEmbed k) hsub₂
    have hAmc : Continuous (fun p : StiefelV2 k => Am (fkmStiefelEmbed k p)) :=
      (hAm.continuousOn_of_isOpen hU₂).comp_continuous (continuous_fkmStiefelEmbed k) hsub₂
    -- Parallelogram L² and `(stiefelRotGrad)²` decoupling under `fkmBlockSwap k`:
    have hL2_split₂ :
        (stiefelV2Integral k).eval (fun p => (Aee (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAeec) =
          (stiefelV2Integral k).eval (fun p => (Ap (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hApc) +
          (stiefelV2Integral k).eval (fun p => (Am (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAmc) := by
      have hsw_sq :
          (stiefelV2Integral k).eval (fun p => (AeeS (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAeeSc) =
            (stiefelV2Integral k).eval (fun p => (Aee (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hAeec) := by
        refine ((stiefelV2Integral k).eval_congr _ ((pcont_sq hAeec).comp (continuous_stiefelSwap k)) (fun p => ?_)).trans
          (stiefelV2Integral_swap_inv hk _ (pcont_sq hAeec))
        dsimp [AeeS]; rw [fkmBlockSwap_embed]
      have hpar := (stiefelV2Integral k).eval_congr (pcont_add (pcont_sq hAeec) (pcont_sq hAeeSc))
        (pcont_const_mul 2 (pcont_add (pcont_sq hApc) (pcont_sq hAmc)))
        (fun p => by dsimp [Ap, Am]; ring)
      rw [(stiefelV2Integral k).eval_add _ _ (pcont_sq hAeec) (pcont_sq hAeeSc),
        (stiefelV2Integral k).eval_smul 2 _ (pcont_add (pcont_sq hApc) (pcont_sq hAmc)),
        (stiefelV2Integral k).eval_add _ _ (pcont_sq hApc) (pcont_sq hAmc), hsw_sq] at hpar
      linarith
    have hcRot_ee := pcont_sq (continuous_stiefelRotGrad hsub₁ hAee)
    have hcRot_eeS := pcont_sq (continuous_stiefelRotGrad hsub₂ hAeeS_U₂)
    have hcRot_p := pcont_sq (continuous_stiefelRotGrad hsub₂ hAp)
    have hcRot_m := pcont_sq (continuous_stiefelRotGrad hsub₂ hAm)
    have hRot_split₂ :
        (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAee p) ^ 2) hcRot_ee =
          (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAp p) ^ 2) hcRot_p +
          (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAm p) ^ 2) hcRot_m := by
      have hsw_rot :
          (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAeeS p) ^ 2) hcRot_eeS =
            (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAee p) ^ 2) hcRot_ee := by
        refine ((stiefelV2Integral k).eval_congr _ (hcRot_ee.comp (continuous_stiefelSwap k)) (fun p => ?_)).trans
          (stiefelV2Integral_swap_inv hk _ hcRot_ee)
        dsimp; rw [(stiefelOps_comp_fkmBlockSwap dAee p).1, neg_sq]
      have hpar_pt : ∀ p : StiefelV2 k,
          (stiefelRotGrad dAee p) ^ 2 + (stiefelRotGrad dAeeS p) ^ 2 =
            2 * ((stiefelRotGrad dAp p) ^ 2 + (stiefelRotGrad dAm p) ^ 2) := by
        intro p
        have hlp := (stiefelOps_linear (1 / 2) (1 / 2) dAee dAeeS p).1
        have hlm := (stiefelOps_linear (1 / 2) (-1 / 2) dAee dAeeS p).1
        have hp_eq : dAp = fun y c => (1 / 2 : ℝ) * dAee y c + (1 / 2 : ℝ) * dAeeS y c := by
          funext y c; dsimp [dAp]; ring
        have hm_eq : dAm = fun y c => (1 / 2 : ℝ) * dAee y c + (-1 / 2 : ℝ) * dAeeS y c := by
          funext y c; dsimp [dAm]; ring
        rw [hp_eq, hm_eq, hlp, hlm]; ring
      have hpar := (stiefelV2Integral k).eval_congr (pcont_add hcRot_ee hcRot_eeS)
        (pcont_const_mul 2 (pcont_add hcRot_p hcRot_m)) hpar_pt
      rw [(stiefelV2Integral k).eval_add _ _ hcRot_ee hcRot_eeS,
        (stiefelV2Integral k).eval_smul 2 _ (pcont_add hcRot_p hcRot_m),
        (stiefelV2Integral k).eval_add _ _ hcRot_p hcRot_m, hsw_rot] at hpar
      linarith
    -- Horizontal harmonic-mean lower bound `4 ∫ |D₁ Ap|² ≤ c₁ ∫ |D₁ Aee|² + c₂ ∫ |D₂ Aee|²`:
    have hcD1_ee : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dAee p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub₁ hAee i))
    have hcD2_ee : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dAee p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub₁ hAee i))
    have hcD1_eeS : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dAeeS p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub₂ hAeeS_U₂ i))
    have hcD1_p : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dAp p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub₂ hAp i))
    have hcD2_p : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dAp p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub₂ hAp i))
    have hHoriz_lower :
        4 * (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAp p)) hcD1_p ≤
          fkmC1 k * (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAee p)) hcD1_ee +
          fkmC2 k * (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dAee p)) hcD2_ee := by
      have hD2_eq_D1S :
          (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAeeS p)) hcD1_eeS =
            (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dAee p)) hcD2_ee := by
        refine ((stiefelV2Integral k).eval_congr _ (hcD2_ee.comp (continuous_stiefelSwap k)) (fun p => ?_)).trans
          (stiefelV2Integral_swap_inv hk _ hcD2_ee)
        dsimp; rw [(stiefelOps_comp_fkmBlockSwap dAee p).2.1]
      rw [← hD2_eq_D1S,
        ← (stiefelV2Integral k).eval_smul 4 _ hcD1_p,
        ← (stiefelV2Integral k).eval_smul (fkmC1 k) _ hcD1_ee,
        ← (stiefelV2Integral k).eval_smul (fkmC2 k) _ hcD1_eeS,
        ← (stiefelV2Integral k).eval_add _ _
            (pcont_const_mul (fkmC1 k) hcD1_ee) (pcont_const_mul (fkmC2 k) hcD1_eeS)]
      refine (stiefelV2Integral k).mono (pcont_const_mul 4 hcD1_p) _ (fun p => ?_)
      unfold vecNormSq
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hlp := (stiefelOps_linear (1 / 2) (1 / 2) dAee dAeeS p).2.1 i
      have hlm := (stiefelOps_linear (1 / 2) (-1 / 2) dAee dAeeS p).2.1 i
      have hp_eq : dAp = fun y c => (1 / 2 : ℝ) * dAee y c + (1 / 2 : ℝ) * dAeeS y c := by
        funext y c; dsimp [dAp]; ring
      have hm_eq : dAm = fun y c => (1 / 2 : ℝ) * dAee y c + (-1 / 2 : ℝ) * dAeeS y c := by
        funext y c; dsimp [dAm]; ring
      set u := stiefelD1 dAp p i
      set w := stiefelD1 dAm p i
      have hu : u = 1 / 2 * stiefelD1 dAee p i + 1 / 2 * stiefelD1 dAeeS p i := by
        dsimp [u]; rw [hp_eq]; exact hlp
      have hw : w = 1 / 2 * stiefelD1 dAee p i + (-1 / 2) * stiefelD1 dAeeS p i := by
        dsimp [w]; rw [hm_eq]; exact hlm
      have huw1 : stiefelD1 dAee p i = u + w := by linarith
      have huw2 : stiefelD1 dAeeS p i = u - w := by linarith
      rw [huw1, huw2]
      exact fkm_c1_c2_harmonic_sq_le hk u w
    -- Bound `Am` via `stiefel_rot_poincare_half_pi_antiperiodic`:
    have hAm_anti_half : ∀ p : StiefelV2 k,
        Am (fkmStiefelEmbed k (stiefelRot (Real.pi / 2) p)) = -Am (fkmStiefelEmbed k p) := by
      intro p; dsimp [Am, AeeS]
      rw [fkmBlockSwap_embed, fkmBlockSwap_embed, stiefelRot_half_pi_eq_flip2_swap,
        hAee_flip2 (stiefelSwap p), stiefelSwap_flip2, stiefelSwap_invol, hAee_flip1 p]
      ring
    have hAm_rot := stiefel_rot_poincare_half_pi_antiperiodic hk hU₂ hsub₂ hAm hAm_anti_half
    dsimp only at hAm_rot
    -- Bound `Ap` via `stiefelFiberMean_extension` + `sphere_poincare_second` + `stiefel_fiber_poincare_second_of_flip2_even`:
    have hAp_flip1 : ∀ p : StiefelV2 k,
        Ap (fkmStiefelEmbed k (stiefelFlip1 p)) = Ap (fkmStiefelEmbed k p) := by
      intro p; dsimp [Ap, AeeS]
      rw [fkmBlockSwap_embed, fkmBlockSwap_embed, stiefelSwap_flip1,
        hAee_flip1 p, hAee_flip2 (stiefelSwap p)]
    have hAp_flip2 : ∀ p : StiefelV2 k,
        Ap (fkmStiefelEmbed k (stiefelFlip2 p)) = Ap (fkmStiefelEmbed k p) := by
      intro p; dsimp [Ap, AeeS]
      rw [fkmBlockSwap_embed, fkmBlockSwap_embed, stiefelSwap_flip2,
        hAee_flip2 p, hAee_flip1 (stiefelSwap p)]
    have hAp_mean : (stiefelV2Integral k).eval (fun p => Ap (fkmStiefelEmbed k p)) hApc = 0 := by
      have hsw_int :
          (stiefelV2Integral k).eval (fun p => AeeS (fkmStiefelEmbed k p)) hAeeSc =
            (stiefelV2Integral k).eval (fun p => Aee (fkmStiefelEmbed k p)) hAeec := by
        refine ((stiefelV2Integral k).eval_congr _ (hAeec.comp (continuous_stiefelSwap k)) (fun p => ?_)).trans
          (stiefelV2Integral_swap_inv hk _ hAeec)
        dsimp [AeeS]; rw [fkmBlockSwap_embed]
      have h1 : (stiefelV2Integral k).eval (fun p => Ap (fkmStiefelEmbed k p)) hApc =
          (1 / 2 : ℝ) * ((stiefelV2Integral k).eval (fun p => Aee (fkmStiefelEmbed k p)) hAeec +
            (stiefelV2Integral k).eval (fun p => AeeS (fkmStiefelEmbed k p)) hAeeSc) := by
        refine ((stiefelV2Integral k).eval_congr _ (pcont_const_mul (1 / 2) (pcont_add hAeec hAeeSc)) (fun _ => rfl)).trans ?_
        rw [(stiefelV2Integral k).eval_smul (1 / 2) _ (pcont_add hAeec hAeeSc),
          (stiefelV2Integral k).eval_add _ _ hAeec hAeeSc]
      rw [h1, hsw_int, hAee_mean]; ring
    have hAp_D1_eq_D2 :
        (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dAp p)) hcD2_p =
          (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAp p)) hcD1_p := by
      refine ((stiefelV2Integral k).eval_congr _ (hcD1_p.comp (continuous_stiefelSwap k)) (fun p => ?_)).trans
        (stiefelV2Integral_swap_inv hk _ hcD1_p)
      unfold vecNormSq
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h1 := (stiefelOps_linear (1 / 2) (1 / 2) dAee dAeeS p).2.2 i
      have h2 := (stiefelOps_linear (1 / 2) (1 / 2) dAee dAeeS (stiefelSwap p)).2.1 i
      have hp_eq : dAp = fun y c => (1 / 2 : ℝ) * dAee y c + (1 / 2 : ℝ) * dAeeS y c := by
        funext y c; dsimp [dAp]; ring
      have hsw1 := congrFun (stiefelOps_comp_fkmBlockSwap dAee p).2.2 i
      have hsw2 := congrFun (stiefelOps_comp_fkmBlockSwap dAee (stiefelSwap p)).2.1 i
      rw [stiefelSwap_invol] at hsw2
      rw [hp_eq, h1, h2]
      dsimp [dAeeS] at hsw1 hsw2 ⊢
      rw [hsw1, hsw2]; ring
    obtain ⟨ν, dν, hν_c, hν_part, hν_eval, hν_int, hν_lin, _, hν_pyth, hν_grad⟩ :=
      stiefelFiberMean_extension hk hU₂ hsub₂ hAp
    let volSk : ℝ := (anySphereIntegral k).eval (fun _ => (1 : ℝ)) (pcont_const 1)
    have hvol_pos : 0 < volSk := anySphereIntegral_vol_pos k
    have hvol_ne : volSk ≠ 0 := ne_of_gt hvol_pos
    have hν_mean :
        (sphereRiemannianIntegral k).eval (fun e => ν e.1)
          (hν_c.comp (continuous_unitSphere_val (k + 1))) = 0 := by
      have h := hν_int; rw [hAp_mean] at h
      exact (mul_eq_zero.mp h).resolve_left hvol_ne
    have hν_orth_coord : ∀ i : Fin (k + 2),
        (sphereRiemannianIntegral k).eval (fun e => e.1 i * ν e.1)
          (pcont_mul (continuous_unitSphere_coord (k + 1) i)
            (hν_c.comp (continuous_unitSphere_val (k + 1)))) = 0 := by
      intro i
      have hodd_p : (stiefelV2Integral k).eval (fun p => p.1.1 i * Ap (fkmStiefelEmbed k p))
          (pcont_mul ((continuous_apply i).comp
            ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst)) hApc) = 0 :=
        (stiefelV2Integral k).eval_eq_zero_of_invol_odd (continuous_stiefelFlip1 k)
          (stiefelV2Integral_flip1_inv hk) _
          (fun p => by change (-p.1.1 i) * Ap (fkmStiefelEmbed k (stiefelFlip1 p)) = _; rw [hAp_flip1]; ring)
      have h := hν_lin i; rw [hodd_p] at h
      exact (mul_eq_zero.mp h).resolve_left hvol_ne
    have hbase_poinc := sphere_poincare_second k isOpen_univ (fun _ => trivial) hν_part
      hν_mean hν_orth_coord
    have hfib_poinc := stiefel_fiber_poincare_second_of_flip2_even hk hU₂ hsub₂ hAp
      hAp_flip2 hν_c hν_eval
    dsimp only at hfib_poinc
    rw [hAp_D1_eq_D2] at hfib_poinc
    have hsum_rot_D1 :
        (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAp p) ^ 2 + vecNormSq (stiefelD1 dAp p))
          (pcont_add hcRot_p hcD1_p) =
        (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAp p) ^ 2) hcRot_p +
          (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAp p)) hcD1_p :=
      (stiefelV2Integral k).eval_add _ _ hcRot_p hcD1_p
    rw [hsum_rot_D1] at hν_grad
    have hbase_scaled :
        (2 * ((k + 2 : ℕ) : ℝ)) *
          (volSk * (sphereRiemannianIntegral k).eval (fun e => (ν e.1) ^ 2)
            (pcont_sq (hν_c.comp (continuous_unitSphere_val (k + 1))))) ≤
        (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAp p) ^ 2) hcRot_p +
          (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAp p)) hcD1_p := by
      have hm := mul_le_mul_of_nonneg_left hbase_poinc (le_of_lt hvol_pos)
      have hrw : volSk * ((2 * ((k + 2 : ℕ) : ℝ)) *
          (sphereRiemannianIntegral k).eval (fun e => (ν e.1) ^ 2)
            (pcont_sq (hν_c.comp (continuous_unitSphere_val (k + 1))))) =
        (2 * ((k + 2 : ℕ) : ℝ)) *
          (volSk * (sphereRiemannianIntegral k).eval (fun e => (ν e.1) ^ 2)
            (pcont_sq (hν_c.comp (continuous_unitSphere_val (k + 1))))) := by ring
      rw [hrw] at hm
      exact le_trans hm hν_grad
    have hν_sq_nn : 0 ≤ volSk * (sphereRiemannianIntegral k).eval (fun e => (ν e.1) ^ 2)
        (pcont_sq (hν_c.comp (continuous_unitSphere_val (k + 1)))) :=
      mul_nonneg (le_of_lt hvol_pos)
        ((sphereRiemannianIntegral k).nonneg_of_pointwise _ _ (fun _ => sq_nonneg _))
    have hrot_p_nn : 0 ≤ (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAp p) ^ 2) hcRot_p :=
      (stiefelV2Integral k).nonneg_of_pointwise _ _ (fun _ => sq_nonneg _)
    have hk2_cast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [hk2_cast] at hbase_scaled
    have hAp_bound :
        (4 * ((k : ℝ) + 1)) *
          (stiefelV2Integral k).eval (fun p => (Ap (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hApc) ≤
        ((k : ℝ) + 1) * (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAp p) ^ 2) hcRot_p +
          4 * (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAp p)) hcD1_p := by
      rw [hν_pyth]
      have hk_minus1 : 0 ≤ ((k : ℝ) - 1) *
          (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAp p) ^ 2) hcRot_p :=
        mul_nonneg (by linarith only [hk_real]) hrot_p_nn
      linarith only [hbase_scaled, hfib_poinc, hν_sq_nn, hk_minus1]
    have hE0_ee_decomp :
        (stiefelV2Integral k).eval (fkmModeZeroDensity k dAee)
          (continuous_fkmModeZeroDensity hsub₁ hAee) =
          ((k : ℝ) + 1) * (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dAee p) ^ 2) hcRot_ee +
            fkmC1 k * (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dAee p)) hcD1_ee +
            fkmC2 k * (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dAee p)) hcD2_ee := by
      have h1 := pcont_const_mul ((k : ℝ) + 1) hcRot_ee
      have h2 := pcont_const_mul (fkmC1 k) hcD1_ee
      have h3 := pcont_const_mul (fkmC2 k) hcD2_ee
      refine ((stiefelV2Integral k).eval_congr _ (pcont_add (pcont_add h1 h2) h3) (fun _ => rfl)).trans ?_
      rw [(stiefelV2Integral k).eval_add _ _ (pcont_add h1 h2) h3,
        (stiefelV2Integral k).eval_add _ _ h1 h2,
        (stiefelV2Integral k).eval_smul ((k : ℝ) + 1) _ hcRot_ee,
        (stiefelV2Integral k).eval_smul (fkmC1 k) _ hcD1_ee,
        (stiefelV2Integral k).eval_smul (fkmC2 k) _ hcD2_ee]
    rw [hL2_split₂, hE0_ee_decomp, hRot_split₂]
    have hAm_scaled := mul_le_mul_of_nonneg_left hAm_rot (by linarith only [hk_real] : (0 : ℝ) ≤ (k : ℝ) + 1)
    linarith only [hAp_bound, hAm_scaled, hHoriz_lower]
  rw [hL2_split₁, hE0_split₁]
  linarith only [hAee_bound, hAoo_bound]

/-! ## Section 2: Unconditional First Eigenvalue `λ₁(M_{1,k}^{2k+2}) = 2k + 2` (`∀ k ≥ 1`) -/

/-- Mean-zero equivalence between `M_{1,k}^{2k+2}` and the `m = 0` Stiefel Fourier mode `fkmMeanModeAmb`. -/
lemma quarticFKM1k_mean_zero_iff_mode0 {k : ℕ} (hk : 1 ≤ k)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hA0c : Continuous (fun p : StiefelV2 k => fkmMeanModeAmb k u (fkmStiefelEmbed k p))) :
    (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
      (fun x : (quarticFKM1k k hk).carrier => u x.1)
      (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) huCont) = 0 ↔
    (stiefelV2Integral k).eval
      (fun p : StiefelV2 k => fkmMeanModeAmb k u (fkmStiefelEmbed k p)) hA0c = 0 := by
  let S := quarticFKM1k k hk
  have hVM_pos : 0 < (minimalSurfaceRiemannianIntegral S).eval (fun _ => (1 : ℝ)) (pcont_const 1) :=
    minimalSurfaceRiemannianIntegral_vol_pos S
  have hVV_pos : 0 < (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) :=
    stiefelV2Integral_vol_pos k
  have hprop := quarticFKM1k_integral_eq_stiefel hk
    (fun x : S.carrier => u x.1) (continuous_on_carrier_of_regularOpenSet S huCont)
  have hrhs_eq :
      (stiefelV2Integral k).eval
        (fun p => cInt 0 (2 * Real.pi) (fun φ => u (quarticFKMCarrierParam k hk (φ, p)).1))
        (cInt_continuous_param (le_of_lt Real.two_pi_pos)
          (F := fun q : ℝ × StiefelV2 k => u (quarticFKMCarrierParam k hk q).1)
          ((continuous_on_carrier_of_regularOpenSet S huCont).comp
            (continuous_quarticFKMCarrierParam k hk))) =
      (2 * Real.pi) * (stiefelV2Integral k).eval (fun p => fkmMeanModeAmb k u (fkmStiefelEmbed k p)) hA0c := by
    rw [← (stiefelV2Integral k).eval_smul (2 * Real.pi) _ hA0c]
    refine (stiefelV2Integral k).eval_congr _ _ (fun p => ?_)
    unfold fkmMeanModeAmb
    simp_rw [fkmParamAmbient_embed]
    have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt Real.two_pi_pos
    field_simp [h2pi_ne]
    rfl
  rw [hrhs_eq] at hprop
  constructor
  · intro h0
    rw [h0, mul_zero] at hprop
    have h1 := (mul_eq_zero.mp hprop.symm).resolve_left (ne_of_gt hVM_pos)
    exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt Real.two_pi_pos)
  · intro h0
    rw [h0, mul_zero, mul_zero] at hprop
    exact (mul_eq_zero.mp hprop).resolve_left (ne_of_gt (mul_pos Real.two_pi_pos hVV_pos))

/-- **Mode `m = 1` Unconditional First-Eigenvalue Bound (`2(k + 1) ∫ (A² + B²) ≤ ∫ E_1(A, B)`)**:
At `m = 1`, `stiefel_bogomolny_sos` cancels the cross term `(m - 1) = 0` identically, and
`stiefel_rot_poincare_antiperiodic` bounds `∫ ((∂_s A)² + (∂_s B)²) ≥ ∫ (A² + B²)`. -/
theorem fkm_mode_one_first_lower {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {A B : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hA : HasContPartialsOn U A dA) (hB : HasContPartialsOn U B dB)
    (hantiA : ∀ p : StiefelV2 k,
      A (fkmStiefelEmbed k (stiefelRot Real.pi p)) = -A (fkmStiefelEmbed k p))
    (hantiB : ∀ p : StiefelV2 k,
      B (fkmStiefelEmbed k (stiefelRot Real.pi p)) = -B (fkmStiefelEmbed k p)) :
    let hAc : Continuous (fun p : StiefelV2 k => A (fkmStiefelEmbed k p)) :=
      (hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let hBc : Continuous (fun p : StiefelV2 k => B (fkmStiefelEmbed k p)) :=
      (hB.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (2 * ((k : ℝ) + 1)) * (stiefelV2Integral k).eval
      (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2)
      (pcont_add (pcont_sq hAc) (pcont_sq hBc)) ≤
    (stiefelV2Integral k).eval (fkmModePosDensity k 1 A B dA dB)
      (continuous_fkmModePosDensity 1 hU hsub hA hB) := by
  intro hAc hBc
  have hbog_eq := stiefel_bogomolny_sos hk 1 hU hsub hA hB
  dsimp only at hbog_eq
  rw [hbog_eq]
  have hpA := stiefel_rot_poincare_antiperiodic hk hU hsub hA hantiA
  have hpB := stiefel_rot_poincare_antiperiodic hk hU hsub hB hantiB
  dsimp only at hpA hpB
  have hcA_sq := pcont_sq hAc
  have hcB_sq := pcont_sq hBc
  have hc_ab := pcont_add hcA_sq hcB_sq
  have hcsA := pcont_sq (continuous_stiefelRotGrad hsub hA)
  have hcsB := pcont_sq (continuous_stiefelRotGrad hsub hB)
  have hc_sab := pcont_add hcsA hcsB
  have hc_lhs := pcont_add (pcont_const_mul ((k : ℝ) + 1) hc_ab) (pcont_const_mul ((k : ℝ) + 1) hc_sab)
  have hsum_ab : (stiefelV2Integral k).eval (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2) hc_ab =
      (stiefelV2Integral k).eval (fun p => (A (fkmStiefelEmbed k p)) ^ 2) hcA_sq +
      (stiefelV2Integral k).eval (fun p => (B (fkmStiefelEmbed k p)) ^ 2) hcB_sq :=
    (stiefelV2Integral k).eval_add _ _ hcA_sq hcB_sq
  have hsum_sab : (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dA p) ^ 2 + (stiefelRotGrad dB p) ^ 2) hc_sab =
      (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dA p) ^ 2) hcsA +
      (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dB p) ^ 2) hcsB :=
    (stiefelV2Integral k).eval_add _ _ hcsA hcsB
  have hrot_sum :
      (2 * ((k : ℝ) + 1)) * (stiefelV2Integral k).eval
        (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2) hc_ab ≤
      (stiefelV2Integral k).eval
        (fun p => ((k : ℝ) + 1) * ((A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2) +
          ((k : ℝ) + 1) * ((stiefelRotGrad dA p) ^ 2 + (stiefelRotGrad dB p) ^ 2)) hc_lhs := by
    rw [(stiefelV2Integral k).eval_add _ _
          (pcont_const_mul ((k : ℝ) + 1) hc_ab) (pcont_const_mul ((k : ℝ) + 1) hc_sab),
      (stiefelV2Integral k).eval_smul ((k : ℝ) + 1) _ hc_ab,
      (stiefelV2Integral k).eval_smul ((k : ℝ) + 1) _ hc_sab]
    have h1 : ((k : ℝ) + 1) * (stiefelV2Integral k).eval
          (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2) hc_ab ≤
        ((k : ℝ) + 1) * (stiefelV2Integral k).eval
          (fun p => (stiefelRotGrad dA p) ^ 2 + (stiefelRotGrad dB p) ^ 2) hc_sab := by
      rw [hsum_ab, hsum_sab]
      exact mul_le_mul_of_nonneg_left (add_le_add hpA hpB) (by positivity)
    linarith
  refine le_trans hrot_sum ((stiefelV2Integral k).mono hc_lhs _ (fun p => ?_))
  have hbog := stiefelBogomolnySq_nonneg k dA dB p
  nlinarith

/-- **First Positive Eigenvalue `λ₁(M_{1,k}^{2k+2}) = 2k + 2` (`∀ k ≥ 1`)**:
Pure-kernel formalization of the known first eigenvalue `λ₁ = n = 2k + 2` for the `(1, k)` quartic
FKM family (established in the literature via R. Takagi 1976 and H. Muto, Y. Ohnita, and H. Urakawa
1984; see Z. Tang and W. Yan 2013, Theorem 1.1 and Remark 1.1), used as supporting foundation for
the second distinct eigenvalue theorem `quarticFKM1k_secondDistinctEigenvalue`. -/
theorem quarticFKM1k_trueFirstEigenvalue (k : ℕ) (hk : 1 ≤ k) :
    trueFirstEigenvalue (quarticFKM1k k hk) = ((2 * k + 2 : ℕ) : ℝ) := by
  let S := quarticFKM1k k hk
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdim_cast : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
  refine le_antisymm (trueFirstEigenvalue_le_dim S) ?_
  refine le_csInf ⟨((2 * k + 2 : ℕ) : ℝ), dim_mem_rayleighQuotientSet S⟩ ?_
  intro q hq
  rcases hq with ⟨u, du, huCont, hdu, hmean_M, hL2_pos, rfl⟩
  have hU := isOpen_fkmParamOpenSet k
  have hsub := fkmStiefelEmbed_mem_fkmParamOpenSet hk
  have hA0 := fkmMeanModeAmb_hasContPartialsOn k huCont hdu
  have hA0c : Continuous (fun p : StiefelV2 k => fkmMeanModeAmb k u (fkmStiefelEmbed k p)) :=
    (hA0.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have hA0_mean : (stiefelV2Integral k).eval
      (fun p => fkmMeanModeAmb k u (fkmStiefelEmbed k p)) hA0c = 0 :=
    (quarticFKM1k_mean_zero_iff_mode0 hk huCont hA0c).mp hmean_M
  have hray := quarticFKM1k_rayleigh_lower_of_modes hk
    (Λ := ((2 * k + 2 : ℕ) : ℝ)) (by positivity) huCont hdu
    (by
      have hm0 := fkm_mode_zero_lower hk hU hsub hA0
        (fun p => (fkmModes_rot_pi_parity hk huCont p).1) hA0_mean
      dsimp only at hm0
      have hsq_nn : 0 ≤ (stiefelV2Integral k).eval
          (fun p => (fkmMeanModeAmb k u (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hA0c) :=
        (stiefelV2Integral k).nonneg_of_pointwise _ _ (fun _ => sq_nonneg _)
      rw [hdim_cast]
      nlinarith [hm0, hsq_nn])
    (fun l => by
      have hAl := fkmCosModeAmb_hasContPartialsOn k huCont hdu l
      have hBl := fkmSinModeAmb_hasContPartialsOn k huCont hdu l
      have hAlc : Continuous (fun p : StiefelV2 k => fkmCosModeAmb k u l (fkmStiefelEmbed k p)) :=
        (hAl.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
      have hBlc : Continuous (fun p : StiefelV2 k => fkmSinModeAmb k u l (fkmStiefelEmbed k p)) :=
        (hBl.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
      have hsq_nn : 0 ≤ (stiefelV2Integral k).eval
          (fun p => (fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ^ 2 +
            (fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ^ 2)
          (pcont_add (pcont_sq hAlc) (pcont_sq hBlc)) :=
        (stiefelV2Integral k).nonneg_of_pointwise _ _
          (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      rcases l with _ | _ | l'
      · -- `l = 0` (`m = 1`):
        have hm1 := fkm_mode_one_first_lower hk hU hsub hAl hBl
          (fun p => by have h := (fkmModes_rot_pi_parity hk huCont p).2.1 0; norm_num at h; exact h)
          (fun p => by have h := (fkmModes_rot_pi_parity hk huCont p).2.2 0; norm_num at h; exact h)
        dsimp only at hm1
        have h1_cast : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
        rw [hdim_cast, h1_cast]
        exact hm1
      · -- `l = 1` (`m = 2`):
        have hm2 := fkm_mode_two_lower hk hU hsub hAl hBl
          (fun p => by have h := (fkmModes_rot_pi_parity hk huCont p).2.1 1; norm_num at h; exact h)
          (fun p => by have h := (fkmModes_rot_pi_parity hk huCont p).2.2 1; norm_num at h; exact h)
        dsimp only at hm2
        have h2_cast : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
        rw [hdim_cast, h2_cast]
        nlinarith [hm2, hsq_nn]
      · -- `l = l' + 2` (`m = l' + 3 ≥ 3`):
        have hm3 := fkm_mode_ge_three_lower hk (m := ((l' + 2 + 1 : ℕ) : ℝ))
          (by
            have : (3 : ℕ) ≤ l' + 2 + 1 := by omega
            exact_mod_cast this)
          hU hsub hAl hBl
        dsimp only at hm3
        rw [hdim_cast]
        nlinarith [hm3, hsq_nn])
  exact (le_div_iff₀ hL2_pos).mpr hray


/-! ## Section 3: Mode `m = 1` Orthogonal to Ambient Linear Coordinates (`fkm_mode_one_lower`) -/

lemma continuous_stiefel_e1Coord (k : ℕ) (i : Fin (k + 2)) :
    Continuous (fun p : StiefelV2 k => p.1.1 i) :=
  (continuous_apply i).comp
    ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst)

lemma continuous_stiefel_e2Coord (k : ℕ) (i : Fin (k + 2)) :
    Continuous (fun p : StiefelV2 k => p.1.2 i) :=
  (continuous_apply i).comp
    ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).snd)

/-- Exact Stiefel coordinate orthogonality:
`∫_{V_2} e_{1,i} e_{1,j} = ∫_{V_2} e_{2,i} e_{2,j} = δ_{ij} Vol(V_2) / (k + 2)`. -/
lemma stiefel_coord_orth (k : ℕ) (hk : 1 ≤ k) (i j : Fin (k + 2)) :
    let V := (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1)
    (stiefelV2Integral k).eval (fun p => p.1.1 i * p.1.1 j)
      (pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e1Coord k j)) =
      (if i = j then V / ((k + 2 : ℕ) : ℝ) else 0) ∧
    (stiefelV2Integral k).eval (fun p => p.1.2 i * p.1.2 j)
      (pcont_mul (continuous_stiefel_e2Coord k i) (continuous_stiefel_e2Coord k j)) =
      (if i = j then V / ((k + 2 : ℕ) : ℝ) else 0) := by
  intro V
  have he1 :
      (stiefelV2Integral k).eval (fun p => p.1.1 i * p.1.1 j)
        (pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e1Coord k j)) =
      (if i = j then V / ((k + 2 : ℕ) : ℝ) else 0) := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsame : ∀ a : Fin (k + 2),
          (stiefelV2Integral k).eval (fun p => (p.1.1 a) ^ 2)
            (pcont_sq (continuous_stiefel_e1Coord k a)) =
          (stiefelV2Integral k).eval (fun p => (p.1.1 0) ^ 2)
            (pcont_sq (continuous_stiefel_e1Coord k 0)) := by
        intro a
        have hinv := stiefelV2Integral_left_orth_inv k (isOrthogonalMatrix_swapCoordMat a 0)
          (fun p => (p.1.1 0) ^ 2) (pcont_sq (continuous_stiefel_e1Coord k 0))
        refine ((stiefelV2Integral k).eval_congr _ _ (fun p => ?_)).trans hinv
        dsimp [stiefelLeftAct]
        rw [matVecMul_swapCoordMat a 0 p.1.1 0]
        by_cases ha0 : a = 0
        · subst ha0; simp
        · have h0a : (0 : Fin (k + 2)) ≠ a := Ne.symm ha0
          simp [h0a]
      have hsum_all :
          ∑ a : Fin (k + 2),
            (stiefelV2Integral k).eval (fun p => (p.1.1 a) ^ 2)
              (pcont_sq (continuous_stiefel_e1Coord k a)) = V := by
        rw [← (stiefelV2Integral k).eval_finset_sum Finset.univ
          (fun a p => (p.1.1 a) ^ 2) (fun a => pcont_sq (continuous_stiefel_e1Coord k a))]
        exact (stiefelV2Integral k).eval_congr _ (pcont_const 1) (fun p => p.2.1)
      simp_rw [hsame] at hsum_all
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
      have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hsq_eq :
          (stiefelV2Integral k).eval (fun p => p.1.1 i * p.1.1 i)
            (pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e1Coord k i)) =
          (stiefelV2Integral k).eval (fun p => (p.1.1 i) ^ 2)
            (pcont_sq (continuous_stiefel_e1Coord k i)) :=
        (stiefelV2Integral k).eval_congr _ _ (fun _ => (sq _).symm)
      rw [hsq_eq, hsame i, eq_div_iff (ne_of_gt hk2_pos), mul_comm]
      exact hsum_all
    · simp only [hij, ↓reduceIte]
      let f : StiefelV2 k → ℝ := fun p => p.1.1 i * p.1.1 j
      have hfc : Continuous f :=
        pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e1Coord k j)
      have hinv := stiefelV2Integral_left_orth_inv k (isOrthogonalMatrix_flipCoordMat i) f hfc
      have hneg :
          (stiefelV2Integral k).eval (fun p => f (stiefelLeftAct (flipCoordMat i)
              (isOrthogonalMatrix_flipCoordMat i) p))
            (hfc.comp (continuous_stiefelLeftAct (flipCoordMat i) (isOrthogonalMatrix_flipCoordMat i))) =
          -(stiefelV2Integral k).eval f hfc := by
        have h1 : (stiefelV2Integral k).eval (fun p => (-1 : ℝ) * f p) (pcont_const_mul (-1) hfc) =
            (-1 : ℝ) * (stiefelV2Integral k).eval f hfc :=
          (stiefelV2Integral k).eval_smul (-1) f hfc
        refine ((stiefelV2Integral k).eval_congr _ (pcont_const_mul (-1) hfc) (fun p => ?_)).trans
          (h1.trans (by ring))
        dsimp [f, stiefelLeftAct]
        rw [matVecMul_flipCoordMat, matVecMul_flipCoordMat]
        have hji : j ≠ i := Ne.symm hij
        simp [hji]
      linarith
  refine ⟨he1, ?_⟩
  have hsw := stiefelV2Integral_swap_inv hk (fun p => p.1.1 i * p.1.1 j)
    (pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e1Coord k j))
  exact ((stiefelV2Integral k).eval_congr _ _ (fun _ => rfl)).trans (hsw.trans he1)

/-- Linear combination of `p.1.1` (resp. `p.1.2`) coordinates: exact `L²` norm on `StiefelV2 k`. -/
lemma stiefel_linear_coord_int (k : ℕ) (hk : 1 ≤ k)
    (γ δ : Fin (k + 2) → ℝ) :
    let V := (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1)
    let I₀ := V / ((k + 2 : ℕ) : ℝ)
    (stiefelV2Integral k).eval
      (fun p => (∑ i : Fin (k + 2), γ i * p.1.1 i) * (∑ j : Fin (k + 2), δ j * p.1.1 j))
      (pcont_mul
        (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e1Coord k i)))
        (continuous_finsetSum Finset.univ (fun j _ => pcont_const_mul (δ j) (continuous_stiefel_e1Coord k j)))) =
      I₀ * ∑ i : Fin (k + 2), γ i * δ i ∧
    (stiefelV2Integral k).eval
      (fun p => (∑ i : Fin (k + 2), γ i * p.1.2 i) * (∑ j : Fin (k + 2), δ j * p.1.2 j))
      (pcont_mul
        (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e2Coord k i)))
        (continuous_finsetSum Finset.univ (fun j _ => pcont_const_mul (δ j) (continuous_stiefel_e2Coord k j)))) =
      I₀ * ∑ i : Fin (k + 2), γ i * δ i := by
  intro V I₀
  constructor
  · have hc_row : ∀ i : Fin (k + 2),
        Continuous (fun p : StiefelV2 k => ∑ j : Fin (k + 2), (γ i * δ j) * (p.1.1 i * p.1.1 j)) :=
      fun i => continuous_finsetSum Finset.univ (fun j _ =>
        pcont_const_mul (γ i * δ j)
          (pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e1Coord k j)))
    have hexp :
        (stiefelV2Integral k).eval
          (fun p => (∑ i : Fin (k + 2), γ i * p.1.1 i) * (∑ j : Fin (k + 2), δ j * p.1.1 j))
          (pcont_mul
            (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e1Coord k i)))
            (continuous_finsetSum Finset.univ (fun j _ => pcont_const_mul (δ j) (continuous_stiefel_e1Coord k j)))) =
        (stiefelV2Integral k).eval
          (fun p => ∑ i : Fin (k + 2), ∑ j : Fin (k + 2), (γ i * δ j) * (p.1.1 i * p.1.1 j))
          (continuous_finsetSum Finset.univ (fun i _ => hc_row i)) :=
      (stiefelV2Integral k).eval_congr _ _ (fun p => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring))
    rw [hexp, (stiefelV2Integral k).eval_finset_sum Finset.univ _ hc_row, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(stiefelV2Integral k).eval_finset_sum Finset.univ
      (fun j p => (γ i * δ j) * (p.1.1 i * p.1.1 j))
      (fun j => pcont_const_mul (γ i * δ j)
        (pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e1Coord k j)))]
    have hrow : ∀ j : Fin (k + 2),
        (stiefelV2Integral k).eval (fun p => (γ i * δ j) * (p.1.1 i * p.1.1 j))
          (pcont_const_mul (γ i * δ j)
            (pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e1Coord k j))) =
        if i = j then I₀ * (γ i * δ i) else 0 := by
      intro j
      rw [(stiefelV2Integral k).eval_smul (γ i * δ j) _
        (pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e1Coord k j)),
        (stiefel_coord_orth k hk i j).1]
      by_cases hij : i = j
      · subst hij; simp [I₀]; ring
      · simp [hij]
    simp_rw [hrow]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then I₀ * (γ i * δ i) else 0) = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
    rw [hoff, add_zero]; simp
  · have hc_row : ∀ i : Fin (k + 2),
        Continuous (fun p : StiefelV2 k => ∑ j : Fin (k + 2), (γ i * δ j) * (p.1.2 i * p.1.2 j)) :=
      fun i => continuous_finsetSum Finset.univ (fun j _ =>
        pcont_const_mul (γ i * δ j)
          (pcont_mul (continuous_stiefel_e2Coord k i) (continuous_stiefel_e2Coord k j)))
    have hexp :
        (stiefelV2Integral k).eval
          (fun p => (∑ i : Fin (k + 2), γ i * p.1.2 i) * (∑ j : Fin (k + 2), δ j * p.1.2 j))
          (pcont_mul
            (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e2Coord k i)))
            (continuous_finsetSum Finset.univ (fun j _ => pcont_const_mul (δ j) (continuous_stiefel_e2Coord k j)))) =
        (stiefelV2Integral k).eval
          (fun p => ∑ i : Fin (k + 2), ∑ j : Fin (k + 2), (γ i * δ j) * (p.1.2 i * p.1.2 j))
          (continuous_finsetSum Finset.univ (fun i _ => hc_row i)) :=
      (stiefelV2Integral k).eval_congr _ _ (fun p => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring))
    rw [hexp, (stiefelV2Integral k).eval_finset_sum Finset.univ _ hc_row, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(stiefelV2Integral k).eval_finset_sum Finset.univ
      (fun j p => (γ i * δ j) * (p.1.2 i * p.1.2 j))
      (fun j => pcont_const_mul (γ i * δ j)
        (pcont_mul (continuous_stiefel_e2Coord k i) (continuous_stiefel_e2Coord k j)))]
    have hrow : ∀ j : Fin (k + 2),
        (stiefelV2Integral k).eval (fun p => (γ i * δ j) * (p.1.2 i * p.1.2 j))
          (pcont_const_mul (γ i * δ j)
            (pcont_mul (continuous_stiefel_e2Coord k i) (continuous_stiefel_e2Coord k j))) =
        if i = j then I₀ * (γ i * δ i) else 0 := by
      intro j
      rw [(stiefelV2Integral k).eval_smul (γ i * δ j) _
        (pcont_mul (continuous_stiefel_e2Coord k i) (continuous_stiefel_e2Coord k j)),
        (stiefel_coord_orth k hk i j).2]
      by_cases hij : i = j
      · subst hij; simp [I₀]; ring
      · simp [hij]
    simp_rw [hrow]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then I₀ * (γ i * δ i) else 0) = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
    rw [hoff, add_zero]; simp

/-- Tail-column row orthogonality of `R ∈ O(d + 1)` with `R(e_0) = e`:
`∑ s : Fin d, R i s.succ * R j s.succ = δ_{ij} - e_i e_j`. -/
lemma orth_matrix_tail_row_dot {d : ℕ}
    {R : Fin (d + 1) → Fin (d + 1) → ℝ} (hR : IsOrthogonalMatrix R)
    {e : Fin (d + 1) → ℝ} (hR0 : matVecMul R (stdBasisVec 0) = e)
    (i j : Fin (d + 1)) :
    (∑ s : Fin d, R i s.succ * R j s.succ) = (if i = j then (1 : ℝ) else 0) - e i * e j := by
  have hRT : IsOrthogonalMatrix (matTranspose R) := isOrthogonalMatrix_transpose hR
  have hinv := congrFun (isOrthogonalMatrix_transpose_left_inv hRT (stdBasisVec j)) i
  have hTT : matTranspose (matTranspose R) = R := rfl
  rw [hTT] at hinv
  have hcol : matVecMul (matTranspose R) (stdBasisVec j) = fun a => R j a := by
    funext a; rw [matVecMul_stdBasis]; rfl
  rw [hcol] at hinv
  unfold matVecMul stdBasisVec at hinv
  rw [Fin.sum_univ_succ] at hinv
  dsimp at hinv
  have h0i : R i 0 = e i := by
    have h := congrFun hR0 i; rw [matVecMul_stdBasis] at h; exact h
  have h0j : R j 0 = e j := by
    have h := congrFun hR0 j; rw [matVecMul_stdBasis] at h; exact h
  rw [h0i, h0j] at hinv
  have hdelta : (if i = j then (1 : ℝ) else 0) = (if j = i then (1 : ℝ) else 0) := by
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
  linarith [hinv, hdelta]

/-- **Fiberwise Horizontal Green Identity for `stiefelD2` on `StiefelV2 k` (`∀ k ≥ 1`)**:
`∫_{V_2} stiefelD2 dG p i = k ∫_{V_2} e_{2,i}(p) G(p)`. -/
theorem stiefel_D2_int_eq_coord {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {G : (Fin (2 * k + 4) → ℝ) → ℝ} {dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hG : HasContPartialsOn U G dG) (i : Fin (k + 2)) :
    let hGc : Continuous (fun p : StiefelV2 k => G (fkmStiefelEmbed k p)) :=
      (hG.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (stiefelV2Integral k).eval (fun p => stiefelD2 dG p i)
      (continuous_stiefelD2_coord hsub hG i) =
    (k : ℝ) * (stiefelV2Integral k).eval
      (fun p => p.1.2 i * G (fkmStiefelEmbed k p))
      (pcont_mul (continuous_stiefel_e2Coord k i) hGc) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  intro hGc
  let lhsFn : StiefelV2 (k' + 1) → ℝ := fun p => stiefelD2 dG p i
  have hlhs_c : Continuous lhsFn := continuous_stiefelD2_coord hsub hG i
  let rhsFn : StiefelV2 (k' + 1) → ℝ := fun p => p.1.2 i * G (fkmStiefelEmbed (k' + 1) p)
  have hrhs_c : Continuous rhsFn := pcont_mul (continuous_stiefel_e2Coord (k' + 1) i) hGc
  have hfib_eq : ∀ e : UnitSphere (k' + 2),
      stiefelFiberEval (k' + 1) lhsFn hlhs_c e =
        ((k' + 1 : ℕ) : ℝ) * stiefelFiberEval (k' + 1) rhsFn hrhs_c e := by
    intro e
    have hR_ex : ∃ R : Fin (k' + 3) → Fin (k' + 3) → ℝ,
        IsOrthogonalMatrix R ∧ matVecMul R (stdBasisVec 0) = e.1 := by
      rcases le_or_gt (e.1 0) 0 with he0 | he0
      · exact ⟨householderMinus e.1, isOrthogonalMatrix_householderMinus e.1,
          householderMinus_col0 e.2 (by linarith)⟩
      · exact ⟨householderPlus e.1, isOrthogonalMatrix_householderPlus e.1,
          householderPlus_col0 e.2 (by linarith)⟩
    obtain ⟨R, hR, hR0⟩ := hR_ex
    rw [stiefelFiberEval_eq_of_orth (k' + 1) lhsFn hlhs_c e hR hR0,
      stiefelFiberEval_eq_of_orth (k' + 1) rhsFn hrhs_c e hR hR0]
    let cVec : Fin (2 * (k' + 1) + 4) → ℝ := fkmJoin (k' + 1) e.1 (fun _ => 0)
    let M : Fin (2 * (k' + 1) + 4) → Fin (k' + 2) → ℝ := fun b s =>
      if b.1 < (k' + 1) + 2 then 0 else R ⟨b.1 - ((k' + 1) + 2), by omega⟩ s.succ
    let yMap : (Fin (k' + 2) → ℝ) → Fin (2 * (k' + 1) + 4) → ℝ :=
      fun z b => cVec b + ∑ s : Fin (k' + 2), M b s * z s
    have hyMap_c : Continuous yMap :=
      continuous_pi (fun b => pcont_add (pcont_const _)
        (continuous_finsetSum Finset.univ (fun s _ => pcont_const_mul _ (continuous_apply s))))
    have hyMap_orth : ∀ ω : UnitSphere (k' + 1),
        yMap ω.1 = fkmStiefelEmbed (k' + 1) (orthFrameStiefel R hR ω) := by
      intro ω; funext b
      dsimp [yMap, cVec, M, fkmStiefelEmbed, fkmJoin, orthFrameStiefel]
      by_cases hb : b.1 < (k' + 1) + 2
      · simp only [hb, ↓reduceDIte, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]; rw [hR0]
      · simp only [hb, ↓reduceDIte, ↓reduceIte, zero_add]
        symm; unfold matVecMul embedZeroHead; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    let Uω : Set (Fin (k' + 2) → ℝ) := yMap ⁻¹' U
    have hUω : IsOpen Uω := hU.preimage hyMap_c
    have hsub_ω : ∀ ω : UnitSphere (k' + 1), ω.1 ∈ Uω := fun ω => by
      show yMap ω.1 ∈ U; rw [hyMap_orth]; exact hsub _
    let dG_ω : (Fin (k' + 2) → ℝ) → Fin (k' + 2) → ℝ :=
      fun z s => ∑ b, dG (yMap z) b * M b s
    have hG_ω : HasContPartialsOn Uω (fun z => G (yMap z)) dG_ω :=
      hG.comp_affine cVec M (fun _ hz => hz)
    have hGs_c : Continuous (fun ω : UnitSphere (k' + 1) => G (yMap ω.1)) :=
      (hG_ω.continuousOn_of_isOpen hUω).comp_continuous (continuous_unitSphere_val (k' + 1)) hsub_ω
    let cross : Fin (k' + 2) → UnitSphere (k' + 1) → ℝ :=
      fun s ω => dG_ω ω.1 s - vecDot (dG_ω ω.1) ω.1 * ω.1 s
    have hcross_c : ∀ s : Fin (k' + 2), Continuous (cross s) := fun s =>
      pcont_sub ((hG_ω.grad_contOn s).comp_continuous (continuous_unitSphere_val (k' + 1)) hsub_ω)
        (pcont_mul
          (continuous_finsetSum Finset.univ (fun r _ =>
            pcont_mul ((hG_ω.grad_contOn r).comp_continuous (continuous_unitSphere_val (k' + 1)) hsub_ω)
              (continuous_unitSphere_coord (k' + 1) r)))
          (continuous_unitSphere_coord (k' + 1) s))
    have hstokes_s : ∀ s : Fin (k' + 2),
        (sphereRiemannianIntegral k').eval (cross s) (hcross_c s) =
          ((k' + 1 : ℕ) : ℝ) *
            (sphereRiemannianIntegral k').eval (fun ω => ω.1 s * G (yMap ω.1))
              (pcont_mul (continuous_unitSphere_coord (k' + 1) s) hGs_c) :=
      fun s => sphere_int_stokes_coord_cross k' hUω hsub_ω hG_ω s
    have hlhs_pt : ∀ ω : UnitSphere (k' + 1),
        (∑ s : Fin (k' + 2), R i s.succ * cross s ω) = lhsFn (orthFrameStiefel R hR ω) := by
      intro ω
      let p := orthFrameStiefel R hR ω
      let uR : Fin (k' + 3) → ℝ := fkmRight (k' + 1) (dG (fkmStiefelEmbed (k' + 1) p))
      have hdGω_eq : ∀ s : Fin (k' + 2),
          dG_ω ω.1 s = ∑ j : Fin (k' + 3), uR j * R j s.succ := by
        intro s; dsimp [dG_ω]
        rw [hyMap_orth ω, fkm_sum_split (k' + 1)]
        have hl : (∑ j : Fin (k' + 3),
            dG (fkmStiefelEmbed (k' + 1) p) (fkmLeftIdx (k' + 1) j) *
              M (fkmLeftIdx (k' + 1) j) s) = 0 :=
          Finset.sum_eq_zero (fun j _ => by
            dsimp [M]; have hj : (fkmLeftIdx (k' + 1) j).1 < (k' + 1) + 2 := j.2; simp [hj])
        have hr : (∑ j : Fin (k' + 3),
            dG (fkmStiefelEmbed (k' + 1) p) (fkmRightIdx (k' + 1) j) *
              M (fkmRightIdx (k' + 1) j) s) =
            ∑ j : Fin (k' + 3), uR j * R j s.succ := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          dsimp [M]
          have hnj : ¬ (fkmRightIdx (k' + 1) j).1 < (k' + 1) + 2 := by
            unfold fkmRightIdx; dsimp; omega
          simp only [hnj, ↓reduceIte]
          have hfin : (⟨(fkmRightIdx (k' + 1) j).1 - ((k' + 1) + 2), by omega⟩ : Fin (k' + 3)) = j := by
            apply Fin.ext; unfold fkmRightIdx; dsimp; omega
          rw [hfin]; rfl
        rw [hl, zero_add, hr]
      have hR_ω : ∀ j : Fin (k' + 3), (∑ s : Fin (k' + 2), R j s.succ * ω.1 s) = p.1.2 j := by
        intro j
        symm
        change matVecMul R (embedZeroHead ω.1) j = _
        unfold matVecMul embedZeroHead
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
      have hdot_ω : vecDot (dG_ω ω.1) ω.1 = vecDot uR p.1.2 := by
        unfold vecDot
        simp_rw [hdGω_eq, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp_rw [mul_assoc, ← Finset.mul_sum, hR_ω]
      have hsum1 : (∑ s : Fin (k' + 2), R i s.succ * dG_ω ω.1 s) =
          uR i - vecDot uR p.1.1 * p.1.1 i := by
        have hp1 : p.1.1 = e.1 := hR0
        simp_rw [hdGω_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ j : Fin (k' + 3),
            (∑ s : Fin (k' + 2), R i s.succ * (uR j * R j s.succ)) =
              uR j * (if i = j then (1 : ℝ) else 0) - (uR j * e.1 j) * e.1 i := by
          intro j
          have h1 : (∑ s : Fin (k' + 2), R i s.succ * (uR j * R j s.succ)) =
              uR j * (∑ s : Fin (k' + 2), R i s.succ * R j s.succ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
          rw [h1, orth_matrix_tail_row_dot hR hR0 i j]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hdelta : (∑ j : Fin (k' + 3), uR j * (if i = j then (1 : ℝ) else 0)) = uR i := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hoff : ∑ j ∈ Finset.univ.erase i, uR j * (if i = j then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
          rw [hoff, add_zero]; simp
        rw [hdelta, hp1]; unfold vecDot; ring
      dsimp [cross, lhsFn]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hdot_ω]
      have hsum2 : (∑ s : Fin (k' + 2), R i s.succ * (vecDot uR p.1.2 * ω.1 s)) =
          vecDot uR p.1.2 * p.1.2 i := by
        rw [← hR_ω i, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hsum1, hsum2]; rfl
    have hrhs_pt : ∀ ω : UnitSphere (k' + 1),
        (∑ s : Fin (k' + 2), R i s.succ * (ω.1 s * G (yMap ω.1))) =
          rhsFn (orthFrameStiefel R hR ω) := by
      intro ω; dsimp [rhsFn]
      rw [hyMap_orth ω]
      have h1 : (∑ s : Fin (k' + 2), R i s.succ * (ω.1 s *
          G (fkmStiefelEmbed (k' + 1) (orthFrameStiefel R hR ω)))) =
          (∑ s : Fin (k' + 2), R i s.succ * ω.1 s) *
            G (fkmStiefelEmbed (k' + 1) (orthFrameStiefel R hR ω)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]
      congr 1
      symm
      change matVecMul R (embedZeroHead ω.1) i = _
      unfold matVecMul embedZeroHead
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    have horth_c : Continuous (orthFrameStiefel R hR) :=
      Continuous.subtype_mk
        (continuous_const.prodMk ((continuous_matVecMul R).comp
          ((continuous_embedZeroHead (k' + 2)).comp (continuous_unitSphere_val (k' + 1))))) _
    have hlhs_int :
        (anySphereIntegral (k' + 1)).eval (fun ω => lhsFn (orthFrameStiefel R hR ω))
          (hlhs_c.comp horth_c) =
        ∑ s : Fin (k' + 2), R i s.succ *
          (sphereRiemannianIntegral k').eval (cross s) (hcross_c s) := by
      change (sphereRiemannianIntegral k').eval (fun ω => lhsFn (orthFrameStiefel R hR ω)) _ = _
      rw [(sphereRiemannianIntegral k').eval_congr _
        (continuous_finsetSum Finset.univ (fun s _ => pcont_const_mul (R i s.succ) (hcross_c s)))
        (fun ω => (hlhs_pt ω).symm),
        (sphereRiemannianIntegral k').eval_finset_sum Finset.univ _
          (fun s => pcont_const_mul (R i s.succ) (hcross_c s))]
      exact Finset.sum_congr rfl (fun s _ =>
        (sphereRiemannianIntegral k').eval_smul (R i s.succ) (cross s) (hcross_c s))
    have hrhs_int :
        (anySphereIntegral (k' + 1)).eval (fun ω => rhsFn (orthFrameStiefel R hR ω))
          (hrhs_c.comp horth_c) =
        ∑ s : Fin (k' + 2), R i s.succ *
          (sphereRiemannianIntegral k').eval (fun ω => ω.1 s * G (yMap ω.1))
            (pcont_mul (continuous_unitSphere_coord (k' + 1) s) hGs_c) := by
      change (sphereRiemannianIntegral k').eval (fun ω => rhsFn (orthFrameStiefel R hR ω)) _ = _
      rw [(sphereRiemannianIntegral k').eval_congr _
        (continuous_finsetSum Finset.univ (fun s _ =>
          pcont_const_mul (R i s.succ) (pcont_mul (continuous_unitSphere_coord (k' + 1) s) hGs_c)))
        (fun ω => (hrhs_pt ω).symm),
        (sphereRiemannianIntegral k').eval_finset_sum Finset.univ _
          (fun s => pcont_const_mul (R i s.succ)
            (pcont_mul (continuous_unitSphere_coord (k' + 1) s) hGs_c))]
      exact Finset.sum_congr rfl (fun s _ =>
        (sphereRiemannianIntegral k').eval_smul (R i s.succ) _
          (pcont_mul (continuous_unitSphere_coord (k' + 1) s) hGs_c))
    rw [hlhs_int, hrhs_int, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hstokes_s s]; ring
  change (sphereRiemannianIntegral (k' + 1)).eval (stiefelFiberEval (k' + 1) lhsFn hlhs_c)
      (continuous_stiefelFiberEval (k' + 1) lhsFn hlhs_c) =
    ((k' + 1 : ℕ) : ℝ) *
      (sphereRiemannianIntegral (k' + 1)).eval (stiefelFiberEval (k' + 1) rhsFn hrhs_c)
        (continuous_stiefelFiberEval (k' + 1) rhsFn hrhs_c)
  rw [(sphereRiemannianIntegral (k' + 1)).eval_congr _
    (pcont_const_mul ((k' + 1 : ℕ) : ℝ) (continuous_stiefelFiberEval (k' + 1) rhsFn hrhs_c))
    hfib_eq,
    (sphereRiemannianIntegral (k' + 1)).eval_smul ((k' + 1 : ℕ) : ℝ) _
      (continuous_stiefelFiberEval (k' + 1) rhsFn hrhs_c)]

/-- **Fiberwise Horizontal Green Identity for `stiefelD1` on `StiefelV2 k` (`∀ k ≥ 1`)**:
`∫_{V_2} stiefelD1 dG p i = k ∫_{V_2} e_{1,i}(p) G(p)`. -/
theorem stiefel_D1_int_eq_coord {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {G : (Fin (2 * k + 4) → ℝ) → ℝ} {dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hG : HasContPartialsOn U G dG) (i : Fin (k + 2)) :
    let hGc : Continuous (fun p : StiefelV2 k => G (fkmStiefelEmbed k p)) :=
      (hG.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (stiefelV2Integral k).eval (fun p => stiefelD1 dG p i)
      (continuous_stiefelD1_coord hsub hG i) =
    (k : ℝ) * (stiefelV2Integral k).eval
      (fun p => p.1.1 i * G (fkmStiefelEmbed k p))
      (pcont_mul (continuous_stiefel_e1Coord k i) hGc) := by
  intro hGc
  let US : Set (Fin (2 * k + 4) → ℝ) := U ∩ (fkmBlockSwap k ⁻¹' U)
  have hUS : IsOpen US := hU.inter (hU.preimage (continuous_fkmBlockSwap k))
  have hsubS : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ US := fun p =>
    ⟨hsub p, by change fkmBlockSwap k (fkmStiefelEmbed k p) ∈ U; rw [fkmBlockSwap_embed]; exact hsub _⟩
  let GS : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => G (fkmBlockSwap k y)
  let dGS : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => dG (fkmBlockSwap k y) (fkmFlipIdx k a)
  have hGS : HasContPartialsOn US GS dGS :=
    (hasContPartialsOn_comp_fkmBlockSwap hG).mono Set.inter_subset_right
  have hGSc : Continuous (fun p : StiefelV2 k => GS (fkmStiefelEmbed k p)) :=
    (hGS.continuousOn_of_isOpen hUS).comp_continuous (continuous_fkmStiefelEmbed k) hsubS
  have hd2 := stiefel_D2_int_eq_coord hk hUS hsubS hGS i
  dsimp only at hd2
  have hlhs :
      (stiefelV2Integral k).eval (fun p => stiefelD2 dGS p i)
        (continuous_stiefelD2_coord hsubS hGS i) =
      (stiefelV2Integral k).eval (fun p => stiefelD1 dG p i)
        (continuous_stiefelD1_coord hsub hG i) := by
    refine ((stiefelV2Integral k).eval_congr _
      ((continuous_stiefelD1_coord hsub hG i).comp (continuous_stiefelSwap k)) (fun p => ?_)).trans
      (stiefelV2Integral_swap_inv hk _ (continuous_stiefelD1_coord hsub hG i))
    dsimp; exact congrFun (stiefelOps_comp_fkmBlockSwap dG p).2.2 i
  have hrhs :
      (stiefelV2Integral k).eval (fun p => p.1.2 i * GS (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hGSc) =
      (stiefelV2Integral k).eval (fun p => p.1.1 i * G (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hGc) := by
    refine ((stiefelV2Integral k).eval_congr _
      ((pcont_mul (continuous_stiefel_e1Coord k i) hGc).comp (continuous_stiefelSwap k))
      (fun p => ?_)).trans
      (stiefelV2Integral_swap_inv hk _ (pcont_mul (continuous_stiefel_e1Coord k i) hGc))
    dsimp [GS]; rw [fkmBlockSwap_embed]; rfl
  rw [hlhs, hrhs] at hd2
  exact hd2

/-- Two-regime rational lower bounds on `fkmC1 k` and `fkmC2 k`:
- for `1 ≤ k ≤ 7`: `7 / 6 ≤ fkmC1 k` and `3 ≤ fkmC2 k`;
- for `8 ≤ k`: `3 / 2 ≤ fkmC1 k` and `2 ≤ fkmC2 k`. -/
lemma fkm_c1_c2_rational_bounds {k : ℕ} (hk : 1 ≤ k) :
    (k ≤ 7 → (7 / 6 : ℝ) ≤ fkmC1 k ∧ (3 : ℝ) ≤ fkmC2 k) ∧
    (8 ≤ k → (3 / 2 : ℝ) ≤ fkmC1 k ∧ (2 : ℝ) ≤ fkmC2 k) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsq_k1 : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (le_of_lt hk1_pos)
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
  obtain ⟨hg_pos, hg_lt1, _, _, _, hr1_sq, hr2_sq, _, _, _, _, _⟩ := fkm_radii_identities hk
  have hc1_eq : fkmC1 k = 2 / (1 + fkmGamma k) := by
    unfold fkmC1; rw [hr1_sq]; field_simp [ne_of_gt (by linarith : 0 < 1 + fkmGamma k)]
  have hc2_eq : fkmC2 k = 2 / (1 - fkmGamma k) := by
    unfold fkmC2; rw [hr2_sq]; field_simp [ne_of_gt (by linarith : 0 < 1 - fkmGamma k)]
  constructor
  · intro hk7
    have hk7_real : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
    have hs_gt : (7 / 5 : ℝ) < Real.sqrt ((k : ℝ) + 1) := by nlinarith [hsq_k1, hsqrt_pos]
    have hs_lt : Real.sqrt ((k : ℝ) + 1) < 3 := by nlinarith [hsq_k1, hsqrt_pos]
    have hg_lt : fkmGamma k < 5 / 7 := by
      unfold fkmGamma; rw [div_lt_iff₀ hsqrt_pos]; linarith
    have hg_gt : (1 / 3 : ℝ) < fkmGamma k := by
      unfold fkmGamma; rw [lt_div_iff₀ hsqrt_pos]; linarith
    constructor
    · rw [hc1_eq, le_div_iff₀ (by linarith)]; linarith
    · rw [hc2_eq, le_div_iff₀ (by linarith)]; linarith
  · intro hk8
    have hk8_real : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    have hs_ge : (3 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by nlinarith [hsq_k1, hsqrt_pos]
    have hg_le : fkmGamma k ≤ 1 / 3 := by
      unfold fkmGamma; rw [div_le_iff₀ hsqrt_pos]; linarith
    constructor
    · rw [hc1_eq, le_div_iff₀ (by linarith)]; linarith
    · rw [hc2_eq, le_div_iff₀ (by linarith)]; linarith

/-- Combined single-component Poincaré package for any `(oe)` `C¹` function `P`
(`P(stiefelFlip1 p) = -P(p)`, `P(stiefelFlip2 p) = P(p)`) orthogonal to `e_{1,i}` (`∀ i`):
decomposes `∫ P² = X + Y` (`X ≥ 0, Y ≥ 0`) with
`X + Y ≤ SP`, `3(k + 3) X ≤ SP + D1P`, `k(X + Y) ≤ D1P`, and `2(k + 1) Y ≤ D2P`. -/
lemma stiefel_sector1_oe_bounds {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {P : (Fin (2 * k + 4) → ℝ) → ℝ} {dP : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hP : HasContPartialsOn U P dP)
    (hflip1 : ∀ p : StiefelV2 k, P (fkmStiefelEmbed k (stiefelFlip1 p)) = -P (fkmStiefelEmbed k p))
    (hflip2 : ∀ p : StiefelV2 k, P (fkmStiefelEmbed k (stiefelFlip2 p)) = P (fkmStiefelEmbed k p))
    (horth : ∀ i : Fin (k + 2),
      (stiefelV2Integral k).eval (fun p => p.1.1 i * P (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i)
          ((hP.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub)) = 0) :
    let hPc : Continuous (fun p : StiefelV2 k => P (fkmStiefelEmbed k p)) :=
      (hP.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let SP := (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dP p) ^ 2)
      (pcont_sq (continuous_stiefelRotGrad hsub hP))
    let D1P := (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dP p))
      (continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hP i)))
    let D2P := (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dP p))
      (continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hP i)))
    ∃ X Y : ℝ,
      0 ≤ X ∧ 0 ≤ Y ∧
      (stiefelV2Integral k).eval (fun p => (P (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hPc) = X + Y ∧
      X + Y ≤ SP ∧
      3 * ((k : ℝ) + 3) * X ≤ SP + D1P ∧
      (k : ℝ) * (X + Y) ≤ D1P ∧
      2 * ((k : ℝ) + 1) * Y ≤ D2P := by
  intro hPc SP D1P D2P
  have hanti_P : ∀ p : StiefelV2 k,
      P (fkmStiefelEmbed k (stiefelRot Real.pi p)) = -P (fkmStiefelEmbed k p) := by
    intro p; rw [stiefelRot_pi_eq_flip1_flip2, hflip1, hflip2]
  have hrot := stiefel_rot_poincare_antiperiodic hk hU hsub hP hanti_P
  dsimp only at hrot
  obtain ⟨ν, dν, hν_c, hν_part, hν_eval, _, hν_lin, hν_odd_imp, hν_pyth, hν_grad⟩ :=
    stiefelFiberMean_extension hk hU hsub hP
  let volSk : ℝ := (anySphereIntegral k).eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hvol_pos : 0 < volSk := anySphereIntegral_vol_pos k
  have hvol_ne : volSk ≠ 0 := ne_of_gt hvol_pos
  let X : ℝ := volSk * (sphereRiemannianIntegral k).eval (fun e => (ν e.1) ^ 2)
    (pcont_sq (hν_c.comp (continuous_unitSphere_val (k + 1))))
  let Y : ℝ := (stiefelV2Integral k).eval
    (fun p => (P (fkmStiefelEmbed k p) - ν p.1.1) ^ 2)
    (pcont_sq (pcont_sub hPc
      (hν_c.comp ((continuous_subtype_val : Continuous (fun p : StiefelV2 k => p.1)).fst))))
  have hX_nn : 0 ≤ X :=
    mul_nonneg (le_of_lt hvol_pos)
      ((sphereRiemannianIntegral k).nonneg_of_pointwise _ _ (fun _ => sq_nonneg _))
  have hY_nn : 0 ≤ Y :=
    (stiefelV2Integral k).nonneg_of_pointwise _ _ (fun _ => sq_nonneg _)
  have hν_odd : ∀ e : UnitSphere (k + 1), ν (unitSphereAntipode e).1 = -ν e.1 :=
    hν_odd_imp hflip1
  have hν_coord : ∀ j : Fin (k + 2),
      (sphereRiemannianIntegral k).eval (fun e => e.1 j * ν e.1)
        (pcont_mul (continuous_unitSphere_coord (k + 1) j)
          (hν_c.comp (continuous_unitSphere_val (k + 1)))) = 0 := by
    intro j
    have h := hν_lin j; rw [horth j] at h
    exact (mul_eq_zero.mp h).resolve_left hvol_ne
  have hpoinc3 := sphere_poincare_third_odd k isOpen_univ (fun _ => trivial) hν_part hν_odd hν_coord
  have hcRot_P : Continuous (fun p : StiefelV2 k => (stiefelRotGrad dP p) ^ 2) :=
    pcont_sq (continuous_stiefelRotGrad hsub hP)
  have hcD1_P : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dP p)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hP i))
  have hsum_SP_D1 :
      (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dP p) ^ 2 + vecNormSq (stiefelD1 dP p))
        (pcont_add hcRot_P hcD1_P) = SP + D1P :=
    (stiefelV2Integral k).eval_add _ _ hcRot_P hcD1_P
  rw [hsum_SP_D1] at hν_grad
  have h3X : 3 * ((k : ℝ) + 3) * X ≤ SP + D1P := by
    have hm := mul_le_mul_of_nonneg_left hpoinc3 (le_of_lt hvol_pos)
    have hk3_cast : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
    rw [hk3_cast] at hm
    have hrw : volSk * ((3 * ((k : ℝ) + 3)) *
        (sphereRiemannianIntegral k).eval (fun e => (ν e.1) ^ 2)
          (pcont_sq (hν_c.comp (continuous_unitSphere_val (k + 1))))) =
      3 * ((k : ℝ) + 3) * X := by dsimp [X]; ring
    rw [hrw] at hm
    exact le_trans hm hν_grad
  let US : Set (Fin (2 * k + 4) → ℝ) := U ∩ (fkmBlockSwap k ⁻¹' U)
  have hUS : IsOpen US := hU.inter (hU.preimage (continuous_fkmBlockSwap k))
  have hsubS : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ US := fun p =>
    ⟨hsub p, by change fkmBlockSwap k (fkmStiefelEmbed k p) ∈ U; rw [fkmBlockSwap_embed]; exact hsub _⟩
  let PS : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => P (fkmBlockSwap k y)
  let dPS : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => dP (fkmBlockSwap k y) (fkmFlipIdx k a)
  have hPS : HasContPartialsOn US PS dPS :=
    (hasContPartialsOn_comp_fkmBlockSwap hP).mono Set.inter_subset_right
  have hPSc : Continuous (fun p : StiefelV2 k => PS (fkmStiefelEmbed k p)) :=
    (hPS.continuousOn_of_isOpen hUS).comp_continuous (continuous_fkmStiefelEmbed k) hsubS
  have hPS_odd2 : ∀ p : StiefelV2 k,
      PS (fkmStiefelEmbed k (stiefelFlip2 p)) = -PS (fkmStiefelEmbed k p) := by
    intro p; dsimp [PS]
    rw [fkmBlockSwap_embed, fkmBlockSwap_embed, stiefelSwap_flip2, hflip1]
  have hfib1 := stiefel_fiber_poincare_first_of_flip2_odd hk hUS hsubS hPS hPS_odd2
  dsimp only at hfib1
  have hPS_L2 :
      (stiefelV2Integral k).eval (fun p => (PS (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hPSc) =
        X + Y := by
    refine ((stiefelV2Integral k).eval_congr _ ((pcont_sq hPc).comp (continuous_stiefelSwap k))
      (fun p => by dsimp [PS]; rw [fkmBlockSwap_embed])).trans
      ((stiefelV2Integral_swap_inv hk _ (pcont_sq hPc)).trans hν_pyth)
  have hcD2_PS : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dPS p)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsubS hPS i))
  have hPS_D2 :
      (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dPS p)) hcD2_PS = D1P := by
    refine ((stiefelV2Integral k).eval_congr _ (hcD1_P.comp (continuous_stiefelSwap k))
      (fun p => by dsimp; rw [(stiefelOps_comp_fkmBlockSwap dP p).2.2])).trans
      (stiefelV2Integral_swap_inv hk _ hcD1_P)
  rw [hPS_L2, hPS_D2] at hfib1
  have hfib2 := stiefel_fiber_poincare_second_of_flip2_even hk hU hsub hP hflip2 hν_c hν_eval
  rw [hν_pyth] at hrot
  exact ⟨X, Y, hX_nn, hY_nn, hν_pyth, hrot, h3X, hfib1, hfib2⟩

/-- Pure real-algebraic Sector-1 residual lower bound (`∀ k ≥ 1`), separated from Stiefel integral
terms for instant elaboration. -/
lemma fkm_sector1_perp_algebra {k : ℕ} (hk : 1 ≤ k)
    {XP YP XQ YQ SP SQ D1P D2P D1Q D2Q E1 : ℝ}
    (hXP_nn : 0 ≤ XP) (hYP_nn : 0 ≤ YP) (hXQ_nn : 0 ≤ XQ) (hYQ_nn : 0 ≤ YQ)
    (hSP_ge : XP + YP ≤ SP) (h3XP : 3 * ((k : ℝ) + 3) * XP ≤ SP + D1P)
    (hk_D1P : (k : ℝ) * (XP + YP) ≤ D1P) (h2_D2P : 2 * ((k : ℝ) + 1) * YP ≤ D2P)
    (hSQS_ge : XQ + YQ ≤ SQ) (h3XQ : 3 * ((k : ℝ) + 3) * XQ ≤ SQ + D2Q)
    (hk_D1QS : (k : ℝ) * (XQ + YQ) ≤ D2Q) (h2_D2QS : 2 * ((k : ℝ) + 1) * YQ ≤ D1Q)
    (hCS_tau : ∀ {τ : ℝ}, 0 < τ →
      (((k : ℝ) + 1) * τ - (k : ℝ)) * (XP + YP + XQ + YQ) +
        (τ * (1 - τ) * ((k : ℝ) + 1)) * (SP + SQ) +
        τ * (fkmC1 k * (D1P + D1Q) + fkmC2 k * (D2P + D2Q)) ≤
      τ * E1) :
    (4 * ((k : ℝ) + 1)) * (XP + YP + XQ + YQ) ≤ E1 := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hrad := fkm_radii_identities hk
  have hc_sum_k : (fkmC1 k + fkmC2 k) * (k : ℝ) = 4 * ((k : ℝ) + 1) := by
    rw [hrad.2.2.2.2.2.2.2.2.2.2.1]; exact div_mul_cancel₀ _ hk_ne
  obtain ⟨hc_le7, hc_ge8⟩ := fkm_c1_c2_rational_bounds hk
  by_cases hk7 : k ≤ 7
  · obtain ⟨hc1_lo, hc2_lo⟩ := hc_le7 hk7
    have hk7_real : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
    let τ : ℝ := (3 * (k : ℝ) + 1) / (3 * (k : ℝ) + 7)
    have hden_pos : 0 < 3 * (k : ℝ) + 7 := by linarith only [hk_real]
    have hnum_pos : 0 < 3 * (k : ℝ) + 1 := by linarith only [hk_real]
    have hτ_pos : 0 < τ := div_pos hnum_pos hden_pos
    have hτ_nn : 0 ≤ τ := le_of_lt hτ_pos
    have hcs := hCS_tau hτ_pos
    have hS_ge_a : (7 / 6 : ℝ) ≤ (1 - τ) * ((k : ℝ) + 1) := by
      dsimp [τ]; rw [← sub_nonneg]
      have hex : (1 - (3 * (k : ℝ) + 1) / (3 * (k : ℝ) + 7)) * ((k : ℝ) + 1) - 7 / 6 =
          (15 * (k : ℝ) - 13) / (6 * (3 * (k : ℝ) + 7)) := by
        field_simp [ne_of_gt hden_pos]; ring
      rw [hex]; exact div_nonneg (by linarith only [hk_real]) (by positivity)
    have hP_comb :
        (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (7 / 6) * (3 * ((k : ℝ) + 3))) * XP +
          (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (fkmC1 k - 7 / 6) * (k : ℝ) +
            fkmC2 k * (2 * ((k : ℝ) + 1))) * YP ≤
        ((1 - τ) * ((k : ℝ) + 1)) * SP + fkmC1 k * D1P + fkmC2 k * D2P := by
      have h1 := mul_le_mul_of_nonneg_left hSP_ge (sub_nonneg.mpr hS_ge_a)
      have h2 := mul_le_mul_of_nonneg_left h3XP (by norm_num : (0 : ℝ) ≤ 7 / 6)
      have h3 := mul_le_mul_of_nonneg_left hk_D1P (sub_nonneg.mpr hc1_lo)
      have h4 := mul_le_mul_of_nonneg_left h2_D2P (by linarith only [hc2_lo] : 0 ≤ fkmC2 k)
      have h5 : 0 ≤ (fkmC1 k - 7 / 6) * (k : ℝ) * XP :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1_lo) (le_of_lt hk_pos)) hXP_nn
      linarith only [h1, h2, h3, h4, h5]
    have hQ_comb :
        (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (7 / 6) * (3 * ((k : ℝ) + 3)) +
            (fkmC2 k - 7 / 6) * (k : ℝ)) * XQ +
          (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (fkmC2 k - 7 / 6) * (k : ℝ) +
            fkmC1 k * (2 * ((k : ℝ) + 1))) * YQ ≤
        ((1 - τ) * ((k : ℝ) + 1)) * SQ + fkmC1 k * D1Q + fkmC2 k * D2Q := by
      have hc2_ge_a : (7 / 6 : ℝ) ≤ fkmC2 k := by linarith only [hc2_lo]
      have h1 := mul_le_mul_of_nonneg_left hSQS_ge (sub_nonneg.mpr hS_ge_a)
      have h2 := mul_le_mul_of_nonneg_left h3XQ (by norm_num : (0 : ℝ) ≤ 7 / 6)
      have h3 := mul_le_mul_of_nonneg_left hk_D1QS (sub_nonneg.mpr hc2_ge_a)
      have h4 := mul_le_mul_of_nonneg_left h2_D2QS (by linarith only [hc1_lo] : 0 ≤ fkmC1 k)
      linarith only [h1, h2, h3, h4]
    have hYQ_alg :
        (4 * ((k : ℝ) + 1) - (7 / 6) * (k : ℝ) + (7 / 6) * ((k : ℝ) + 2)) ≤
          (fkmC2 k - 7 / 6) * (k : ℝ) + fkmC1 k * (2 * ((k : ℝ) + 1)) := by
      have hid : (fkmC2 k - 7 / 6) * (k : ℝ) + fkmC1 k * (2 * ((k : ℝ) + 1)) =
          (fkmC1 k + fkmC2 k) * (k : ℝ) - (7 / 6) * (k : ℝ) + fkmC1 k * ((k : ℝ) + 2) := by ring
      rw [hid, hc_sum_k]
      have hm := mul_le_mul_of_nonneg_right hc1_lo (by linarith only [hk_real] : (0 : ℝ) ≤ (k : ℝ) + 2)
      linarith only [hm]
    have hcXP_ge : 4 * ((k : ℝ) + 1) * τ ≤
        (((k : ℝ) + 1) * τ - (k : ℝ)) +
          τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (7 / 6) * (3 * ((k : ℝ) + 3))) := by
      have hm : 0 ≤ (3 * (k : ℝ) + 7) ^ 2 *
          ((((k : ℝ) + 1) * τ - (k : ℝ)) +
            τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (7 / 6) * (3 * ((k : ℝ) + 3))) -
            4 * ((k : ℝ) + 1) * τ) := by
        have hexp : (3 * (k : ℝ) + 7) ^ 2 *
            ((((k : ℝ) + 1) * τ - (k : ℝ)) +
              τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (7 / 6) * (3 * ((k : ℝ) + 3))) -
              4 * ((k : ℝ) + 1) * τ) =
            (9 / 2) * (7 - (k : ℝ)) * (k : ℝ) ^ 2 + (27 / 2) * (k : ℝ) ^ 2 +
              (261 / 2) * (k : ℝ) + 151 / 3 := by
          dsimp [τ]; field_simp [ne_of_gt hden_pos]; ring
        rw [hexp]
        have h7k : 0 ≤ 7 - (k : ℝ) := sub_nonneg.mpr hk7_real
        positivity
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (pow_pos hden_pos 2))
    have hcYP_ge : 4 * ((k : ℝ) + 1) * τ ≤
        (((k : ℝ) + 1) * τ - (k : ℝ)) +
          τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (fkmC1 k - 7 / 6) * (k : ℝ) +
            fkmC2 k * (2 * ((k : ℝ) + 1))) := by
      have hlo : 6 * ((k : ℝ) + 1) ≤ (fkmC1 k - 7 / 6) * (k : ℝ) + fkmC2 k * (2 * ((k : ℝ) + 1)) := by
        have h1 : 0 ≤ (fkmC1 k - 7 / 6) * (k : ℝ) :=
          mul_nonneg (sub_nonneg.mpr hc1_lo) (le_of_lt hk_pos)
        have h2 := mul_le_mul_of_nonneg_right hc2_lo (by linarith only [hk_real] : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))
        linarith only [h1, h2]
      have hm : 0 ≤ (3 * (k : ℝ) + 7) ^ 2 *
          ((((k : ℝ) + 1) * τ - (k : ℝ)) +
            τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + 6 * ((k : ℝ) + 1)) -
            4 * ((k : ℝ) + 1) * τ) := by
        have hexp : (3 * (k : ℝ) + 7) ^ 2 *
            ((((k : ℝ) + 1) * τ - (k : ℝ)) +
              τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + 6 * ((k : ℝ) + 1)) -
              4 * ((k : ℝ) + 1) * τ) =
            18 * (k : ℝ) ^ 3 + (129 / 2) * (k : ℝ) ^ 2 + 40 * (k : ℝ) + 113 / 6 := by
          dsimp [τ]; field_simp [ne_of_gt hden_pos]; ring
        rw [hexp]; positivity
      have h1 := sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (pow_pos hden_pos 2))
      have h2 := mul_le_mul_of_nonneg_left hlo hτ_nn
      linarith only [h1, h2]
    have hcXQ_ge : 4 * ((k : ℝ) + 1) * τ ≤
        (((k : ℝ) + 1) * τ - (k : ℝ)) +
          τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (7 / 6) * (3 * ((k : ℝ) + 3)) +
            (fkmC2 k - 7 / 6) * (k : ℝ)) := by
      have hextra : 0 ≤ τ * ((fkmC2 k - 7 / 6) * (k : ℝ)) :=
        mul_nonneg hτ_nn (mul_nonneg (by linarith only [hc2_lo]) (le_of_lt hk_pos))
      linarith only [hcXP_ge, hextra]
    have hcYQ_ge : 4 * ((k : ℝ) + 1) * τ ≤
        (((k : ℝ) + 1) * τ - (k : ℝ)) +
          τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) + (fkmC2 k - 7 / 6) * (k : ℝ) +
            fkmC1 k * (2 * ((k : ℝ) + 1))) := by
      have hm : 0 ≤ (3 * (k : ℝ) + 7) ^ 2 *
          ((((k : ℝ) + 1) * τ - (k : ℝ)) +
            τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) +
              (4 * ((k : ℝ) + 1) - (7 / 6) * (k : ℝ) + (7 / 6) * ((k : ℝ) + 2))) -
            4 * ((k : ℝ) + 1) * τ) := by
        have hexp : (3 * (k : ℝ) + 7) ^ 2 *
            ((((k : ℝ) + 1) * τ - (k : ℝ)) +
              τ * (((1 - τ) * ((k : ℝ) + 1) - 7 / 6) +
                (4 * ((k : ℝ) + 1) - (7 / 6) * (k : ℝ) + (7 / 6) * ((k : ℝ) + 2))) -
              4 * ((k : ℝ) + 1) * τ) =
            (39 / 2) * (k : ℝ) ^ 2 + 34 * (k : ℝ) + 127 / 6 := by
          dsimp [τ]; field_simp [ne_of_gt hden_pos]; ring
        rw [hexp]; positivity
      have h1 := sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (pow_pos hden_pos 2))
      have h2 := mul_le_mul_of_nonneg_left hYQ_alg hτ_nn
      linarith only [h1, h2]
    have htot_tau :
        τ * ((4 * ((k : ℝ) + 1)) * (XP + YP + XQ + YQ)) ≤ τ * E1 := by
      have hP_t := mul_le_mul_of_nonneg_left hP_comb hτ_nn
      have hQ_t := mul_le_mul_of_nonneg_left hQ_comb hτ_nn
      have hmXP := mul_le_mul_of_nonneg_right hcXP_ge hXP_nn
      have hmYP := mul_le_mul_of_nonneg_right hcYP_ge hYP_nn
      have hmXQ := mul_le_mul_of_nonneg_right hcXQ_ge hXQ_nn
      have hmYQ := mul_le_mul_of_nonneg_right hcYQ_ge hYQ_nn
      linarith only [hcs, hP_t, hQ_t, hmXP, hmYP, hmXQ, hmYQ]
    exact le_of_mul_le_mul_left htot_tau hτ_pos
  · have hk8 : 8 ≤ k := by omega
    obtain ⟨hc1_lo, hc2_lo⟩ := hc_ge8 hk8
    have hk8_real : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    let τ : ℝ := (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 5)
    have hden_pos : 0 < 2 * (k : ℝ) + 5 := by linarith only [hk8_real]
    have hnum_pos : 0 < 2 * (k : ℝ) + 1 := by linarith only [hk8_real]
    have hτ_pos : 0 < τ := div_pos hnum_pos hden_pos
    have hτ_nn : 0 ≤ τ := le_of_lt hτ_pos
    have hcs := hCS_tau hτ_pos
    have hS_ge_a : (4 / 3 : ℝ) ≤ (1 - τ) * ((k : ℝ) + 1) := by
      dsimp [τ]; rw [← sub_nonneg]
      have hex : (1 - (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 5)) * ((k : ℝ) + 1) - 4 / 3 =
          (4 * (k : ℝ) - 8) / (3 * (2 * (k : ℝ) + 5)) := by
        field_simp [ne_of_gt hden_pos]; ring
      rw [hex]; exact div_nonneg (by linarith only [hk8_real]) (by positivity)
    have hP_comb :
        (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (4 / 3) * (3 * ((k : ℝ) + 3)) +
            (fkmC1 k - 4 / 3) * (k : ℝ)) * XP +
          (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (fkmC1 k - 4 / 3) * (k : ℝ) +
            fkmC2 k * (2 * ((k : ℝ) + 1))) * YP ≤
        ((1 - τ) * ((k : ℝ) + 1)) * SP + fkmC1 k * D1P + fkmC2 k * D2P := by
      have hc1_ge_a : (4 / 3 : ℝ) ≤ fkmC1 k := by linarith only [hc1_lo]
      have h1 := mul_le_mul_of_nonneg_left hSP_ge (sub_nonneg.mpr hS_ge_a)
      have h2 := mul_le_mul_of_nonneg_left h3XP (by norm_num : (0 : ℝ) ≤ 4 / 3)
      have h3 := mul_le_mul_of_nonneg_left hk_D1P (sub_nonneg.mpr hc1_ge_a)
      have h4 := mul_le_mul_of_nonneg_left h2_D2P (by linarith only [hc2_lo] : 0 ≤ fkmC2 k)
      linarith only [h1, h2, h3, h4]
    have hQ_comb :
        (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (4 / 3) * (3 * ((k : ℝ) + 3)) +
            (fkmC2 k - 4 / 3) * (k : ℝ)) * XQ +
          (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (fkmC2 k - 4 / 3) * (k : ℝ) +
            fkmC1 k * (2 * ((k : ℝ) + 1))) * YQ ≤
        ((1 - τ) * ((k : ℝ) + 1)) * SQ + fkmC1 k * D1Q + fkmC2 k * D2Q := by
      have hc2_ge_a : (4 / 3 : ℝ) ≤ fkmC2 k := by linarith only [hc2_lo]
      have h1 := mul_le_mul_of_nonneg_left hSQS_ge (sub_nonneg.mpr hS_ge_a)
      have h2 := mul_le_mul_of_nonneg_left h3XQ (by norm_num : (0 : ℝ) ≤ 4 / 3)
      have h3 := mul_le_mul_of_nonneg_left hk_D1QS (sub_nonneg.mpr hc2_ge_a)
      have h4 := mul_le_mul_of_nonneg_left h2_D2QS (by linarith only [hc1_lo] : 0 ≤ fkmC1 k)
      linarith only [h1, h2, h3, h4]
    have hYQ_alg :
        (4 * ((k : ℝ) + 1) - (4 / 3) * (k : ℝ) + (3 / 2) * ((k : ℝ) + 2)) ≤
          (fkmC2 k - 4 / 3) * (k : ℝ) + fkmC1 k * (2 * ((k : ℝ) + 1)) := by
      have hid : (fkmC2 k - 4 / 3) * (k : ℝ) + fkmC1 k * (2 * ((k : ℝ) + 1)) =
          (fkmC1 k + fkmC2 k) * (k : ℝ) - (4 / 3) * (k : ℝ) + fkmC1 k * ((k : ℝ) + 2) := by ring
      rw [hid, hc_sum_k]
      have hm := mul_le_mul_of_nonneg_right hc1_lo (by linarith only [hk8_real] : (0 : ℝ) ≤ (k : ℝ) + 2)
      linarith only [hm]
    have hcXP_ge : 4 * ((k : ℝ) + 1) * τ ≤
        (((k : ℝ) + 1) * τ - (k : ℝ)) +
          τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (4 / 3) * (3 * ((k : ℝ) + 3)) +
            (fkmC1 k - 4 / 3) * (k : ℝ)) := by
      have hlo : (1 / 6 : ℝ) * (k : ℝ) ≤ (fkmC1 k - 4 / 3) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hc1_lo]) (le_of_lt hk_pos)
      have hm : 0 ≤ (2 * (k : ℝ) + 5) ^ 2 *
          ((((k : ℝ) + 1) * τ - (k : ℝ)) +
            τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (4 / 3) * (3 * ((k : ℝ) + 3)) +
              (1 / 6) * (k : ℝ)) -
            4 * ((k : ℝ) + 1) * τ) := by
        have hexp : (2 * (k : ℝ) + 5) ^ 2 *
            ((((k : ℝ) + 1) * τ - (k : ℝ)) +
              τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (4 / 3) * (3 * ((k : ℝ) + 3)) +
                (1 / 6) * (k : ℝ)) -
              4 * ((k : ℝ) + 1) * τ) =
            (2 / 3) * (k : ℝ) ^ 3 + (98 / 3) * (k : ℝ) ^ 2 + (509 / 6) * (k : ℝ) + 127 / 3 := by
          dsimp [τ]; field_simp [ne_of_gt hden_pos]; ring
        rw [hexp]; positivity
      have h1 := sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (pow_pos hden_pos 2))
      have h2 := mul_le_mul_of_nonneg_left hlo hτ_nn
      linarith only [h1, h2]
    have hcYP_ge : 4 * ((k : ℝ) + 1) * τ ≤
        (((k : ℝ) + 1) * τ - (k : ℝ)) +
          τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (fkmC1 k - 4 / 3) * (k : ℝ) +
            fkmC2 k * (2 * ((k : ℝ) + 1))) := by
      have hlo : (1 / 6 : ℝ) * (k : ℝ) + 4 * ((k : ℝ) + 1) ≤
          (fkmC1 k - 4 / 3) * (k : ℝ) + fkmC2 k * (2 * ((k : ℝ) + 1)) := by
        have h1 : (1 / 6 : ℝ) * (k : ℝ) ≤ (fkmC1 k - 4 / 3) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hc1_lo]) (le_of_lt hk_pos)
        have h2 := mul_le_mul_of_nonneg_right hc2_lo (by linarith only [hk8_real] : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))
        linarith only [h1, h2]
      have hm : 0 ≤ (2 * (k : ℝ) + 5) ^ 2 *
          ((((k : ℝ) + 1) * τ - (k : ℝ)) +
            τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (1 / 6) * (k : ℝ) + 4 * ((k : ℝ) + 1)) -
            4 * ((k : ℝ) + 1) * τ) := by
        have hexp : (2 * (k : ℝ) + 5) ^ 2 *
            ((((k : ℝ) + 1) * τ - (k : ℝ)) +
              τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (1 / 6) * (k : ℝ) + 4 * ((k : ℝ) + 1)) -
              4 * ((k : ℝ) + 1) * τ) =
            (2 / 3) * ((k : ℝ) - 8) * (k : ℝ) ^ 2 + 6 * ((k : ℝ) - 8) * (k : ℝ) +
              (221 / 6) * (k : ℝ) + 7 / 3 := by
          dsimp [τ]; field_simp [ne_of_gt hden_pos]; ring
        rw [hexp]
        have hk8_sub : 0 ≤ (k : ℝ) - 8 := sub_nonneg.mpr hk8_real
        positivity
      have h1 := sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (pow_pos hden_pos 2))
      have h2 := mul_le_mul_of_nonneg_left hlo hτ_nn
      linarith only [h1, h2]
    have hcXQ_ge : 4 * ((k : ℝ) + 1) * τ ≤
        (((k : ℝ) + 1) * τ - (k : ℝ)) +
          τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (4 / 3) * (3 * ((k : ℝ) + 3)) +
            (fkmC2 k - 4 / 3) * (k : ℝ)) := by
      have hlo : (fkmC1 k - 4 / 3) * (k : ℝ) ≤ (fkmC2 k - 4 / 3) * (k : ℝ) := by
        have hc12 : fkmC1 k ≤ fkmC2 k := by
          unfold fkmC1 fkmC2; rw [hrad.2.2.2.2.2.1, hrad.2.2.2.2.2.2.1]
          rw [div_le_div_iff₀ (by linarith only [hrad.1]) (by linarith only [hrad.2.1])]
          linarith only [hrad.1]
        exact mul_le_mul_of_nonneg_right (by linarith only [hc12]) (le_of_lt hk_pos)
      have h2 := mul_le_mul_of_nonneg_left hlo hτ_nn
      linarith only [hcXP_ge, h2]
    have hcYQ_ge : 4 * ((k : ℝ) + 1) * τ ≤
        (((k : ℝ) + 1) * τ - (k : ℝ)) +
          τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) + (fkmC2 k - 4 / 3) * (k : ℝ) +
            fkmC1 k * (2 * ((k : ℝ) + 1))) := by
      have hm : 0 ≤ (2 * (k : ℝ) + 5) ^ 2 *
          ((((k : ℝ) + 1) * τ - (k : ℝ)) +
            τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) +
              (4 * ((k : ℝ) + 1) - (4 / 3) * (k : ℝ) + (3 / 2) * ((k : ℝ) + 2))) -
            4 * ((k : ℝ) + 1) * τ) := by
        have hexp : (2 * (k : ℝ) + 5) ^ 2 *
            ((((k : ℝ) + 1) * τ - (k : ℝ)) +
              τ * (((1 - τ) * ((k : ℝ) + 1) - 4 / 3) +
                (4 * ((k : ℝ) + 1) - (4 / 3) * (k : ℝ) + (3 / 2) * ((k : ℝ) + 2))) -
              4 * ((k : ℝ) + 1) * τ) =
            (2 / 3) * (k : ℝ) ^ 3 + (38 / 3) * (k : ℝ) ^ 2 + (149 / 6) * (k : ℝ) + 52 / 3 := by
          dsimp [τ]; field_simp [ne_of_gt hden_pos]; ring
        rw [hexp]; positivity
      have h1 := sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (pow_pos hden_pos 2))
      have h2 := mul_le_mul_of_nonneg_left hYQ_alg hτ_nn
      linarith only [h1, h2]
    have htot_tau :
        τ * ((4 * ((k : ℝ) + 1)) * (XP + YP + XQ + YQ)) ≤ τ * E1 := by
      have hP_t := mul_le_mul_of_nonneg_left hP_comb hτ_nn
      have hQ_t := mul_le_mul_of_nonneg_left hQ_comb hτ_nn
      have hmXP := mul_le_mul_of_nonneg_right hcXP_ge hXP_nn
      have hmYP := mul_le_mul_of_nonneg_right hcYP_ge hYP_nn
      have hmXQ := mul_le_mul_of_nonneg_right hcXQ_ge hXQ_nn
      have hmYQ := mul_le_mul_of_nonneg_right hcYQ_ge hYQ_nn
      linarith only [hcs, hP_t, hQ_t, hmXP, hmYP, hmXQ, hmYQ]
    exact le_of_mul_le_mul_left htot_tau hτ_pos

/-- **Sector 1 Orthogonal-to-All-Coordinates Lower Bound (`4(k + 1) ∫ (P² + Q²) ≤ ∫ E_1(P, Q)`)**:
When `P` is `(oe)` with `∀ i, ∫ e_{1,i} P = 0` and `Q` is `(eo)` with `∀ i, ∫ e_{2,i} Q = 0`. -/
theorem fkm_mode_one_sector1_perp_lower {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {P Q : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dP dQ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hP : HasContPartialsOn U P dP) (hQ : HasContPartialsOn U Q dQ)
    (hP_flip1 : ∀ p : StiefelV2 k, P (fkmStiefelEmbed k (stiefelFlip1 p)) = -P (fkmStiefelEmbed k p))
    (hP_flip2 : ∀ p : StiefelV2 k, P (fkmStiefelEmbed k (stiefelFlip2 p)) = P (fkmStiefelEmbed k p))
    (hQ_flip1 : ∀ p : StiefelV2 k, Q (fkmStiefelEmbed k (stiefelFlip1 p)) = Q (fkmStiefelEmbed k p))
    (hQ_flip2 : ∀ p : StiefelV2 k, Q (fkmStiefelEmbed k (stiefelFlip2 p)) = -Q (fkmStiefelEmbed k p))
    (hP_orth : ∀ i : Fin (k + 2),
      (stiefelV2Integral k).eval (fun p => p.1.1 i * P (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i)
          ((hP.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub)) = 0)
    (hQ_orth : ∀ i : Fin (k + 2),
      (stiefelV2Integral k).eval (fun p => p.1.2 i * Q (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i)
          ((hQ.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub)) = 0) :
    let hPc : Continuous (fun p : StiefelV2 k => P (fkmStiefelEmbed k p)) :=
      (hP.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let hQc : Continuous (fun p : StiefelV2 k => Q (fkmStiefelEmbed k p)) :=
      (hQ.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (4 * ((k : ℝ) + 1)) * (stiefelV2Integral k).eval
      (fun p => (P (fkmStiefelEmbed k p)) ^ 2 + (Q (fkmStiefelEmbed k p)) ^ 2)
      (pcont_add (pcont_sq hPc) (pcont_sq hQc)) ≤
    (stiefelV2Integral k).eval (fkmModePosDensity k 1 P Q dP dQ)
      (continuous_fkmModePosDensity 1 hU hsub hP hQ) := by
  intro hPc hQc
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hrad := fkm_radii_identities hk
  have hc_sum_k : (fkmC1 k + fkmC2 k) * (k : ℝ) = 4 * ((k : ℝ) + 1) := by
    rw [hrad.2.2.2.2.2.2.2.2.2.2.1]; exact div_mul_cancel₀ _ hk_ne
  obtain ⟨hc_le7, hc_ge8⟩ := fkm_c1_c2_rational_bounds hk
  obtain ⟨XP, YP, hXP_nn, hYP_nn, hLP_eq, hSP_ge, h3XP, hk_D1P, h2_D2P⟩ :=
    stiefel_sector1_oe_bounds hk hU hsub hP hP_flip1 hP_flip2 hP_orth
  let US : Set (Fin (2 * k + 4) → ℝ) := U ∩ (fkmBlockSwap k ⁻¹' U)
  have hUS : IsOpen US := hU.inter (hU.preimage (continuous_fkmBlockSwap k))
  have hsubS : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ US := fun p =>
    ⟨hsub p, by change fkmBlockSwap k (fkmStiefelEmbed k p) ∈ U; rw [fkmBlockSwap_embed]; exact hsub _⟩
  let QS : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => Q (fkmBlockSwap k y)
  let dQS : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => dQ (fkmBlockSwap k y) (fkmFlipIdx k a)
  have hQS : HasContPartialsOn US QS dQS :=
    (hasContPartialsOn_comp_fkmBlockSwap hQ).mono Set.inter_subset_right
  have hQSc : Continuous (fun p : StiefelV2 k => QS (fkmStiefelEmbed k p)) :=
    (hQS.continuousOn_of_isOpen hUS).comp_continuous (continuous_fkmStiefelEmbed k) hsubS
  have hQS_flip1 : ∀ p : StiefelV2 k,
      QS (fkmStiefelEmbed k (stiefelFlip1 p)) = -QS (fkmStiefelEmbed k p) := by
    intro p; dsimp [QS]; rw [fkmBlockSwap_embed, fkmBlockSwap_embed, stiefelSwap_flip1, hQ_flip2]
  have hQS_flip2 : ∀ p : StiefelV2 k,
      QS (fkmStiefelEmbed k (stiefelFlip2 p)) = QS (fkmStiefelEmbed k p) := by
    intro p; dsimp [QS]; rw [fkmBlockSwap_embed, fkmBlockSwap_embed, stiefelSwap_flip2, hQ_flip1]
  have hQS_orth : ∀ i : Fin (k + 2),
      (stiefelV2Integral k).eval (fun p => p.1.1 i * QS (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hQSc) = 0 := by
    intro i
    refine ((stiefelV2Integral k).eval_congr _
      ((pcont_mul (continuous_stiefel_e2Coord k i) hQc).comp (continuous_stiefelSwap k))
      (fun p => by dsimp [QS]; rw [fkmBlockSwap_embed]; rfl)).trans
      ((stiefelV2Integral_swap_inv hk _ (pcont_mul (continuous_stiefel_e2Coord k i) hQc)).trans
        (hQ_orth i))
  obtain ⟨XQ, YQ, hXQ_nn, hYQ_nn, hLQS_eq, hSQS_ge, h3XQ, hk_D1QS, h2_D2QS⟩ :=
    stiefel_sector1_oe_bounds hk hUS hsubS hQS hQS_flip1 hQS_flip2 hQS_orth
  have hcRot_P : Continuous (fun p : StiefelV2 k => (stiefelRotGrad dP p) ^ 2) :=
    pcont_sq (continuous_stiefelRotGrad hsub hP)
  have hcRot_Q : Continuous (fun p : StiefelV2 k => (stiefelRotGrad dQ p) ^ 2) :=
    pcont_sq (continuous_stiefelRotGrad hsub hQ)
  have hcRot_QS : Continuous (fun p : StiefelV2 k => (stiefelRotGrad dQS p) ^ 2) :=
    pcont_sq (continuous_stiefelRotGrad hsubS hQS)
  have hcD1_P : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dP p)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hP i))
  have hcD2_P : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dP p)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hP i))
  have hcD1_Q : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dQ p)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hQ i))
  have hcD2_Q : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dQ p)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hQ i))
  have hcD1_QS : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dQS p)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsubS hQS i))
  have hcD2_QS : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dQS p)) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsubS hQS i))
  have hLQ_eq : (stiefelV2Integral k).eval (fun p => (Q (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hQc) =
      XQ + YQ := by
    rw [← hLQS_eq]
    exact (stiefelV2Integral_swap_inv hk _ (pcont_sq hQc)).symm.trans
      ((stiefelV2Integral k).eval_congr _ (pcont_sq hQSc)
        (fun p => by dsimp [QS]; rw [fkmBlockSwap_embed]))
  have hSQ_eq : (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dQS p) ^ 2) hcRot_QS =
      (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dQ p) ^ 2) hcRot_Q := by
    refine ((stiefelV2Integral k).eval_congr _ (hcRot_Q.comp (continuous_stiefelSwap k))
      (fun p => by dsimp; rw [(stiefelOps_comp_fkmBlockSwap dQ p).1, neg_sq])).trans
      (stiefelV2Integral_swap_inv hk _ hcRot_Q)
  have hD1QS_eq : (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dQS p)) hcD1_QS =
      (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dQ p)) hcD2_Q := by
    refine ((stiefelV2Integral k).eval_congr _ (hcD2_Q.comp (continuous_stiefelSwap k))
      (fun p => by dsimp; rw [(stiefelOps_comp_fkmBlockSwap dQ p).2.1])).trans
      (stiefelV2Integral_swap_inv hk _ hcD2_Q)
  have hD2QS_eq : (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dQS p)) hcD2_QS =
      (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dQ p)) hcD1_Q := by
    refine ((stiefelV2Integral k).eval_congr _ (hcD1_Q.comp (continuous_stiefelSwap k))
      (fun p => by dsimp; rw [(stiefelOps_comp_fkmBlockSwap dQ p).2.2])).trans
      (stiefelV2Integral_swap_inv hk _ hcD1_Q)
  rw [hSQ_eq] at hSQS_ge h3XQ
  rw [hD1QS_eq] at h3XQ hk_D1QS
  rw [hD2QS_eq] at h2_D2QS
  set SP := (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dP p) ^ 2) hcRot_P
  set SQ := (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dQ p) ^ 2) hcRot_Q
  set D1P := (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dP p)) hcD1_P
  set D2P := (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dP p)) hcD2_P
  set D1Q := (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dQ p)) hcD1_Q
  set D2Q := (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dQ p)) hcD2_Q
  set E1 := (stiefelV2Integral k).eval (fkmModePosDensity k 1 P Q dP dQ)
    (continuous_fkmModePosDensity 1 hU hsub hP hQ)
  have hL_tot :
      (stiefelV2Integral k).eval
        (fun p => (P (fkmStiefelEmbed k p)) ^ 2 + (Q (fkmStiefelEmbed k p)) ^ 2)
        (pcont_add (pcont_sq hPc) (pcont_sq hQc)) =
      XP + YP + XQ + YQ := by
    rw [(stiefelV2Integral k).eval_add _ _ (pcont_sq hPc) (pcont_sq hQc), hLP_eq, hLQ_eq]; ring
  rw [hL_tot]
  refine fkm_sector1_perp_algebra hk hXP_nn hYP_nn hXQ_nn hYQ_nn
    hSP_ge h3XP hk_D1P h2_D2P hSQS_ge h3XQ hk_D1QS h2_D2QS (fun {τ} _hτ => ?_)
  have hsqrt_mul : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) =
      Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) := Real.sqrt_mul (le_of_lt hk_pos) _
  have hsq_k : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
  have hsq_k1 : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1_nn
  have hc_pq := pcont_add (pcont_sq hPc) (pcont_sq hQc)
  have hc_spq := pcont_add hcRot_P hcRot_Q
  have hc_d1pq := pcont_add hcD1_P hcD1_Q
  have hc_d2pq := pcont_add hcD2_P hcD2_Q
  have hc_h := pcont_add (pcont_const_mul (fkmC1 k) hc_d1pq) (pcont_const_mul (fkmC2 k) hc_d2pq)
  have hc_12 := pcont_add
    (pcont_const_mul (((k : ℝ) + 1) * τ - (k : ℝ)) hc_pq)
    (pcont_const_mul (τ * (1 - τ) * ((k : ℝ) + 1)) hc_spq)
  have hc_lhs := pcont_add hc_12 (pcont_const_mul τ hc_h)
  have hlhs_eval :
      (stiefelV2Integral k).eval
        (fun p =>
          ((((k : ℝ) + 1) * τ - (k : ℝ)) *
            ((P (fkmStiefelEmbed k p)) ^ 2 + (Q (fkmStiefelEmbed k p)) ^ 2) +
          (τ * (1 - τ) * ((k : ℝ) + 1)) *
            ((stiefelRotGrad dP p) ^ 2 + (stiefelRotGrad dQ p) ^ 2)) +
          τ * (fkmC1 k * (vecNormSq (stiefelD1 dP p) + vecNormSq (stiefelD1 dQ p)) +
            fkmC2 k * (vecNormSq (stiefelD2 dP p) + vecNormSq (stiefelD2 dQ p)))) hc_lhs =
      (((k : ℝ) + 1) * τ - (k : ℝ)) * (XP + YP + XQ + YQ) +
        (τ * (1 - τ) * ((k : ℝ) + 1)) * (SP + SQ) +
        τ * (fkmC1 k * (D1P + D1Q) + fkmC2 k * (D2P + D2Q)) := by
    rw [(stiefelV2Integral k).eval_add _ _ hc_12 (pcont_const_mul τ hc_h),
      (stiefelV2Integral k).eval_add _ _
        (pcont_const_mul (((k : ℝ) + 1) * τ - (k : ℝ)) hc_pq)
        (pcont_const_mul (τ * (1 - τ) * ((k : ℝ) + 1)) hc_spq),
      (stiefelV2Integral k).eval_smul (((k : ℝ) + 1) * τ - (k : ℝ)) _ hc_pq,
      (stiefelV2Integral k).eval_smul (τ * (1 - τ) * ((k : ℝ) + 1)) _ hc_spq,
      (stiefelV2Integral k).eval_smul τ _ hc_h,
      (stiefelV2Integral k).eval_add _ _
        (pcont_const_mul (fkmC1 k) hc_d1pq) (pcont_const_mul (fkmC2 k) hc_d2pq),
      (stiefelV2Integral k).eval_smul (fkmC1 k) _ hc_d1pq,
      (stiefelV2Integral k).eval_smul (fkmC2 k) _ hc_d2pq,
      (stiefelV2Integral k).eval_add _ _ hcRot_P hcRot_Q,
      (stiefelV2Integral k).eval_add _ _ hcD1_P hcD1_Q,
      (stiefelV2Integral k).eval_add _ _ hcD2_P hcD2_Q,
      hL_tot]
  rw [← hlhs_eval,
    ← (stiefelV2Integral k).eval_smul τ _ (continuous_fkmModePosDensity 1 hU hsub hP hQ)]
  refine (stiefelV2Integral k).mono hc_lhs _ (fun p => ?_)
  unfold fkmModePosDensity
  set a := P (fkmStiefelEmbed k p)
  set b := Q (fkmStiefelEmbed k p)
  set sa := stiefelRotGrad dP p
  set sb := stiefelRotGrad dQ p
  have hcs1 : 0 ≤ (τ * Real.sqrt ((k : ℝ) + 1) * sa + Real.sqrt (k : ℝ) * b) ^ 2 := sq_nonneg _
  have hcs2 : 0 ≤ (τ * Real.sqrt ((k : ℝ) + 1) * sb - Real.sqrt (k : ℝ) * a) ^ 2 := sq_nonneg _
  have hexp :
      (τ * Real.sqrt ((k : ℝ) + 1) * sa + Real.sqrt (k : ℝ) * b) ^ 2 +
        (τ * Real.sqrt ((k : ℝ) + 1) * sb - Real.sqrt (k : ℝ) * a) ^ 2 =
      τ ^ 2 * ((k : ℝ) + 1) * (sa ^ 2 + sb ^ 2) + (k : ℝ) * (a ^ 2 + b ^ 2) +
        2 * τ * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * (b * sa - a * sb) := by
    rw [hsqrt_mul]
    calc (τ * Real.sqrt ((k : ℝ) + 1) * sa + Real.sqrt (k : ℝ) * b) ^ 2 +
          (τ * Real.sqrt ((k : ℝ) + 1) * sb - Real.sqrt (k : ℝ) * a) ^ 2
        = τ ^ 2 * (Real.sqrt ((k : ℝ) + 1)) ^ 2 * (sa ^ 2 + sb ^ 2) +
            (Real.sqrt (k : ℝ)) ^ 2 * (a ^ 2 + b ^ 2) +
            2 * τ * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * (b * sa - a * sb) := by ring
      _ = _ := by rw [hsq_k, hsq_k1]
  linarith only [hcs1, hcs2, hexp]

/-- Ambient linear coordinate combinations on the Left and Right `ℝ^{k+2}` blocks of `ℝ^{2k+4}`. -/
def fkmLinLeft (k : ℕ) (α : Fin (k + 2) → ℝ) (y : Fin (2 * k + 4) → ℝ) : ℝ :=
  ∑ i : Fin (k + 2), α i * y (fkmLeftIdx k i)

def fkmLinLeftGrad (k : ℕ) (α : Fin (k + 2) → ℝ) (_y : Fin (2 * k + 4) → ℝ)
    (a : Fin (2 * k + 4)) : ℝ :=
  if h : a.1 < k + 2 then α ⟨a.1, h⟩ else 0

def fkmLinRight (k : ℕ) (β : Fin (k + 2) → ℝ) (y : Fin (2 * k + 4) → ℝ) : ℝ :=
  ∑ i : Fin (k + 2), β i * y (fkmRightIdx k i)

def fkmLinRightGrad (k : ℕ) (β : Fin (k + 2) → ℝ) (_y : Fin (2 * k + 4) → ℝ)
    (a : Fin (2 * k + 4)) : ℝ :=
  if h : a.1 < k + 2 then 0 else β ⟨a.1 - (k + 2), by omega⟩

lemma hasContPartialsOn_fkmLinLeft (k : ℕ) (U : Set (Fin (2 * k + 4) → ℝ))
    (α : Fin (k + 2) → ℝ) :
    HasContPartialsOn U (fkmLinLeft k α) (fkmLinLeftGrad k α) := by
  have hfn : (fun y : Fin (2 * k + 4) → ℝ =>
      (0 : ℝ) + ∑ a : Fin (2 * k + 4), fkmLinLeftGrad k α 0 a * y a) = fkmLinLeft k α := by
    funext y; rw [zero_add, fkm_sum_split k]
    have hl : (∑ i : Fin (k + 2), fkmLinLeftGrad k α 0 (fkmLeftIdx k i) * y (fkmLeftIdx k i)) =
        fkmLinLeft k α y := by
      unfold fkmLinLeft
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold fkmLinLeftGrad fkmLeftIdx; simp [i.2]
    have hr : (∑ i : Fin (k + 2), fkmLinLeftGrad k α 0 (fkmRightIdx k i) * y (fkmRightIdx k i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => by
        unfold fkmLinLeftGrad fkmRightIdx
        have hni : ¬ (k + 2 + i.1 < k + 2) := by omega
        simp [hni])
    rw [hl, hr, add_zero]
  have haff := HasContPartialsOn.affineFn U 0 (fkmLinLeftGrad k α 0)
  rw [hfn] at haff
  exact haff.congr_grad (fun _ _ _ => rfl)

lemma hasContPartialsOn_fkmLinRight (k : ℕ) (U : Set (Fin (2 * k + 4) → ℝ))
    (β : Fin (k + 2) → ℝ) :
    HasContPartialsOn U (fkmLinRight k β) (fkmLinRightGrad k β) := by
  have hfn : (fun y : Fin (2 * k + 4) → ℝ =>
      (0 : ℝ) + ∑ a : Fin (2 * k + 4), fkmLinRightGrad k β 0 a * y a) = fkmLinRight k β := by
    funext y; rw [zero_add, fkm_sum_split k]
    have hl : (∑ i : Fin (k + 2), fkmLinRightGrad k β 0 (fkmLeftIdx k i) * y (fkmLeftIdx k i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => by unfold fkmLinRightGrad fkmLeftIdx; simp [i.2])
    have hr : (∑ i : Fin (k + 2), fkmLinRightGrad k β 0 (fkmRightIdx k i) * y (fkmRightIdx k i)) =
        fkmLinRight k β y := by
      unfold fkmLinRight
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold fkmLinRightGrad fkmRightIdx
      have hni : ¬ (k + 2 + i.1 < k + 2) := by omega
      simp only [hni, ↓reduceDIte]
      have hidx : (⟨k + 2 + i.1 - (k + 2), by omega⟩ : Fin (k + 2)) = i := by ext; dsimp; omega
      rw [hidx]
    rw [hl, zero_add, hr]
  have haff := HasContPartialsOn.affineFn U 0 (fkmLinRightGrad k β 0)
  rw [hfn] at haff
  exact haff.congr_grad (fun _ _ _ => rfl)

lemma stiefelOps_fkmLin (k : ℕ) (α β : Fin (k + 2) → ℝ) (p : StiefelV2 k) :
    fkmLinLeft k α (fkmStiefelEmbed k p) = (∑ i : Fin (k + 2), α i * p.1.1 i) ∧
    fkmLinRight k β (fkmStiefelEmbed k p) = (∑ i : Fin (k + 2), β i * p.1.2 i) ∧
    stiefelRotGrad (fkmLinLeftGrad k α) p = (∑ i : Fin (k + 2), α i * p.1.2 i) ∧
    stiefelD1 (fkmLinLeftGrad k α) p = stiefelHorizProj p α ∧
    stiefelD2 (fkmLinLeftGrad k α) p = (fun _ => 0) ∧
    stiefelRotGrad (fkmLinRightGrad k β) p = -(∑ i : Fin (k + 2), β i * p.1.1 i) ∧
    stiefelD1 (fkmLinRightGrad k β) p = (fun _ => 0) ∧
    stiefelD2 (fkmLinRightGrad k β) p = stiefelHorizProj p β := by
  have hLL : fkmLeft k (fkmLinLeftGrad k α (fkmStiefelEmbed k p)) = α := by
    funext i; unfold fkmLeft fkmLinLeftGrad fkmLeftIdx; simp [i.2]
  have hLR : fkmRight k (fkmLinLeftGrad k α (fkmStiefelEmbed k p)) = fun _ => 0 := by
    funext i; unfold fkmRight fkmLinLeftGrad fkmRightIdx
    have hni : ¬ (k + 2 + i.1 < k + 2) := by omega
    simp [hni]
  have hRL : fkmLeft k (fkmLinRightGrad k β (fkmStiefelEmbed k p)) = fun _ => 0 := by
    funext i; unfold fkmLeft fkmLinRightGrad fkmLeftIdx; simp [i.2]
  have hRR : fkmRight k (fkmLinRightGrad k β (fkmStiefelEmbed k p)) = β := by
    funext i; unfold fkmRight fkmLinRightGrad fkmRightIdx
    have hni : ¬ (k + 2 + i.1 < k + 2) := by omega
    simp only [hni, ↓reduceDIte]
    have hidx : (⟨k + 2 + i.1 - (k + 2), by omega⟩ : Fin (k + 2)) = i := by ext; dsimp; omega
    rw [hidx]
  have hz_dot : ∀ v : Fin (k + 2) → ℝ, vecDot (fun _ => (0 : ℝ)) v = 0 := fun _ => by
    unfold vecDot; simp
  have hz_proj : stiefelHorizProj p (fun _ => (0 : ℝ)) = fun _ => 0 := by
    funext i; unfold stiefelHorizProj; rw [hz_dot, hz_dot]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fkmLinLeft fkmStiefelEmbed; simp_rw [fkmJoin_leftIdx]
  · unfold fkmLinRight fkmStiefelEmbed; simp_rw [fkmJoin_rightIdx]
  · unfold stiefelRotGrad; rw [hLL, hLR, hz_dot, sub_zero]; rfl
  · unfold stiefelD1; rw [hLL]
  · unfold stiefelD2; rw [hLR, hz_proj]
  · unfold stiefelRotGrad; rw [hRL, hRR, hz_dot, zero_sub]; rfl
  · unfold stiefelD1; rw [hRL, hz_proj]
  · unfold stiefelD2; rw [hRR]

/-- **Sector 1 Full Mode `m = 1` Lower Bound (`4(k + 1) ∫ (P² + Q²) ≤ ∫ E_1(P, Q)`)**:
When `P` is `(oe)`, `Q` is `(eo)`, and `∀ i, r₁ ∫ e_{1,i} P - r₂ ∫ e_{2,i} Q = 0`. -/
theorem fkm_mode_one_sector1_lower {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {P Q : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dP dQ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hP : HasContPartialsOn U P dP) (hQ : HasContPartialsOn U Q dQ)
    (hP_flip1 : ∀ p : StiefelV2 k, P (fkmStiefelEmbed k (stiefelFlip1 p)) = -P (fkmStiefelEmbed k p))
    (hP_flip2 : ∀ p : StiefelV2 k, P (fkmStiefelEmbed k (stiefelFlip2 p)) = P (fkmStiefelEmbed k p))
    (hQ_flip1 : ∀ p : StiefelV2 k, Q (fkmStiefelEmbed k (stiefelFlip1 p)) = Q (fkmStiefelEmbed k p))
    (hQ_flip2 : ∀ p : StiefelV2 k, Q (fkmStiefelEmbed k (stiefelFlip2 p)) = -Q (fkmStiefelEmbed k p))
    (horth_X : ∀ i : Fin (k + 2),
      fkmR1 k * (stiefelV2Integral k).eval (fun p => p.1.1 i * P (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i)
          ((hP.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub)) -
      fkmR2 k * (stiefelV2Integral k).eval (fun p => p.1.2 i * Q (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i)
          ((hQ.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub)) = 0) :
    let hPc : Continuous (fun p : StiefelV2 k => P (fkmStiefelEmbed k p)) :=
      (hP.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let hQc : Continuous (fun p : StiefelV2 k => Q (fkmStiefelEmbed k p)) :=
      (hQ.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (4 * ((k : ℝ) + 1)) * (stiefelV2Integral k).eval
      (fun p => (P (fkmStiefelEmbed k p)) ^ 2 + (Q (fkmStiefelEmbed k p)) ^ 2)
      (pcont_add (pcont_sq hPc) (pcont_sq hQc)) ≤
    (stiefelV2Integral k).eval (fkmModePosDensity k 1 P Q dP dQ)
      (continuous_fkmModePosDensity 1 hU hsub hP hQ) := by
  intro hPc hQc
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  let V := (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hV_pos : 0 < V := stiefelV2Integral_vol_pos k
  let I₀ : ℝ := V / ((k + 2 : ℕ) : ℝ)
  have hI₀_pos : 0 < I₀ := div_pos hV_pos (by positivity)
  have hI₀_ne : I₀ ≠ 0 := ne_of_gt hI₀_pos
  let α : Fin (k + 2) → ℝ := fun i =>
    (1 / I₀) * (stiefelV2Integral k).eval (fun p => p.1.1 i * P (fkmStiefelEmbed k p))
      (pcont_mul (continuous_stiefel_e1Coord k i) hPc)
  let β : Fin (k + 2) → ℝ := fun i =>
    (1 / I₀) * (stiefelV2Integral k).eval (fun p => p.1.2 i * Q (fkmStiefelEmbed k p))
      (pcont_mul (continuous_stiefel_e2Coord k i) hQc)
  have hαβ_rel : ∀ i : Fin (k + 2), fkmR1 k * α i = fkmR2 k * β i := by
    intro i; dsimp [α, β]
    have h := horth_X i
    linear_combination (1 / I₀) * h
  let Plin := fkmLinLeft k α
  let dPlin := fkmLinLeftGrad k α
  let Qlin := fkmLinRight k β
  let dQlin := fkmLinRightGrad k β
  have hPlin : HasContPartialsOn U Plin dPlin := hasContPartialsOn_fkmLinLeft k U α
  have hQlin : HasContPartialsOn U Qlin dQlin := hasContPartialsOn_fkmLinRight k U β
  let Pperp : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => P y - Plin y
  let dPperp : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ := fun y a => dP y a - dPlin y a
  let Qperp : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => Q y - Qlin y
  let dQperp : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ := fun y a => dQ y a - dQlin y a
  have hPperp : HasContPartialsOn U Pperp dPperp := hP.sub hPlin
  have hQperp : HasContPartialsOn U Qperp dQperp := hQ.sub hQlin
  have hPlinc : Continuous (fun p : StiefelV2 k => Plin (fkmStiefelEmbed k p)) :=
    (hPlin.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have hQlinc : Continuous (fun p : StiefelV2 k => Qlin (fkmStiefelEmbed k p)) :=
    (hQlin.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have hPperpc : Continuous (fun p : StiefelV2 k => Pperp (fkmStiefelEmbed k p)) :=
    (hPperp.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have hQperpc : Continuous (fun p : StiefelV2 k => Qperp (fkmStiefelEmbed k p)) :=
    (hQperp.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have hPperp_orth : ∀ i : Fin (k + 2),
      (stiefelV2Integral k).eval (fun p => p.1.1 i * Pperp (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hPperpc) = 0 := by
    intro i
    let δi : Fin (k + 2) → ℝ := fun j => if j = i then 1 else 0
    have hPlin_i :
        (stiefelV2Integral k).eval (fun p => p.1.1 i * Plin (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hPlinc) = I₀ * α i := by
      have hlin := (stiefel_linear_coord_int k hk δi α).1
      have hc_lin_prod1 : Continuous (fun p : StiefelV2 k =>
          (∑ r : Fin (k + 2), δi r * p.1.1 r) * (∑ j : Fin (k + 2), α j * p.1.1 j)) :=
        pcont_mul
          (continuous_finsetSum Finset.univ (fun r _ => pcont_const_mul (δi r) (continuous_stiefel_e1Coord k r)))
          (continuous_finsetSum Finset.univ (fun j _ => pcont_const_mul (α j) (continuous_stiefel_e1Coord k j)))
      have h1 : (stiefelV2Integral k).eval (fun p => p.1.1 i * Plin (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hPlinc) =
        (stiefelV2Integral k).eval
          (fun p => (∑ r : Fin (k + 2), δi r * p.1.1 r) * (∑ j : Fin (k + 2), α j * p.1.1 j)) hc_lin_prod1 := by
        refine (stiefelV2Integral k).eval_congr _ hc_lin_prod1 (fun p => ?_)
        dsimp [Plin]; rw [(stiefelOps_fkmLin k α β p).1]
        congr 1
        dsimp [δi]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff : ∑ r ∈ Finset.univ.erase i, (if r = i then (1 : ℝ) else 0) * p.1.1 r = 0 :=
          Finset.sum_eq_zero (fun r hr => by simp [Finset.ne_of_mem_erase hr])
        rw [hoff, add_zero]; simp
      rw [h1, hlin]
      congr 1
      dsimp [δi]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff : ∑ r ∈ Finset.univ.erase i, (if r = i then (1 : ℝ) else 0) * α r = 0 :=
        Finset.sum_eq_zero (fun r hr => by simp [Finset.ne_of_mem_erase hr])
      rw [hoff, add_zero]; simp
    have hsub_eq :
        (stiefelV2Integral k).eval (fun p => p.1.1 i * Pperp (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hPperpc) =
        (stiefelV2Integral k).eval (fun p => p.1.1 i * P (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hPc) -
        (stiefelV2Integral k).eval (fun p => p.1.1 i * Plin (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hPlinc) := by
      rw [← (stiefelV2Integral k).eval_sub _ _
        (pcont_mul (continuous_stiefel_e1Coord k i) hPc)
        (pcont_mul (continuous_stiefel_e1Coord k i) hPlinc)]
      exact (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [Pperp]; ring)
    rw [hsub_eq, hPlin_i]; dsimp [α]; field_simp [hI₀_ne]; ring
  have hQperp_orth : ∀ i : Fin (k + 2),
      (stiefelV2Integral k).eval (fun p => p.1.2 i * Qperp (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hQperpc) = 0 := by
    intro i
    let δi : Fin (k + 2) → ℝ := fun j => if j = i then 1 else 0
    have hQlin_i :
        (stiefelV2Integral k).eval (fun p => p.1.2 i * Qlin (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hQlinc) = I₀ * β i := by
      have hlin := (stiefel_linear_coord_int k hk δi β).2
      have hc_lin_prod2 : Continuous (fun p : StiefelV2 k =>
          (∑ r : Fin (k + 2), δi r * p.1.2 r) * (∑ j : Fin (k + 2), β j * p.1.2 j)) :=
        pcont_mul
          (continuous_finsetSum Finset.univ (fun r _ => pcont_const_mul (δi r) (continuous_stiefel_e2Coord k r)))
          (continuous_finsetSum Finset.univ (fun j _ => pcont_const_mul (β j) (continuous_stiefel_e2Coord k j)))
      have h1 : (stiefelV2Integral k).eval (fun p => p.1.2 i * Qlin (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hQlinc) =
        (stiefelV2Integral k).eval
          (fun p => (∑ r : Fin (k + 2), δi r * p.1.2 r) * (∑ j : Fin (k + 2), β j * p.1.2 j)) hc_lin_prod2 := by
        refine (stiefelV2Integral k).eval_congr _ hc_lin_prod2 (fun p => ?_)
        dsimp [Qlin]; rw [(stiefelOps_fkmLin k α β p).2.1]
        congr 1
        dsimp [δi]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff : ∑ r ∈ Finset.univ.erase i, (if r = i then (1 : ℝ) else 0) * p.1.2 r = 0 :=
          Finset.sum_eq_zero (fun r hr => by simp [Finset.ne_of_mem_erase hr])
        rw [hoff, add_zero]; simp
      rw [h1, hlin]
      congr 1
      dsimp [δi]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff : ∑ r ∈ Finset.univ.erase i, (if r = i then (1 : ℝ) else 0) * β r = 0 :=
        Finset.sum_eq_zero (fun r hr => by simp [Finset.ne_of_mem_erase hr])
      rw [hoff, add_zero]; simp
    have hsub_eq :
        (stiefelV2Integral k).eval (fun p => p.1.2 i * Qperp (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hQperpc) =
        (stiefelV2Integral k).eval (fun p => p.1.2 i * Q (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hQc) -
        (stiefelV2Integral k).eval (fun p => p.1.2 i * Qlin (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hQlinc) := by
      rw [← (stiefelV2Integral k).eval_sub _ _
        (pcont_mul (continuous_stiefel_e2Coord k i) hQc)
        (pcont_mul (continuous_stiefel_e2Coord k i) hQlinc)]
      exact (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [Qperp]; ring)
    rw [hsub_eq, hQlin_i]; dsimp [β]; field_simp [hI₀_ne]; ring
  have hPperp_flip1 : ∀ p : StiefelV2 k,
      Pperp (fkmStiefelEmbed k (stiefelFlip1 p)) = -Pperp (fkmStiefelEmbed k p) := by
    intro p; dsimp [Pperp, Plin]
    rw [hP_flip1 p, (stiefelOps_fkmLin k α β (stiefelFlip1 p)).1, (stiefelOps_fkmLin k α β p).1]
    dsimp [stiefelFlip1]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
  have hPperp_flip2 : ∀ p : StiefelV2 k,
      Pperp (fkmStiefelEmbed k (stiefelFlip2 p)) = Pperp (fkmStiefelEmbed k p) := by
    intro p; dsimp [Pperp, Plin]
    rw [hP_flip2 p, (stiefelOps_fkmLin k α β (stiefelFlip2 p)).1, (stiefelOps_fkmLin k α β p).1]; rfl
  have hQperp_flip1 : ∀ p : StiefelV2 k,
      Qperp (fkmStiefelEmbed k (stiefelFlip1 p)) = Qperp (fkmStiefelEmbed k p) := by
    intro p; dsimp [Qperp, Qlin]
    rw [hQ_flip1 p, (stiefelOps_fkmLin k α β (stiefelFlip1 p)).2.1, (stiefelOps_fkmLin k α β p).2.1]; rfl
  have hQperp_flip2 : ∀ p : StiefelV2 k,
      Qperp (fkmStiefelEmbed k (stiefelFlip2 p)) = -Qperp (fkmStiefelEmbed k p) := by
    intro p; dsimp [Qperp, Qlin]
    rw [hQ_flip2 p, (stiefelOps_fkmLin k α β (stiefelFlip2 p)).2.1, (stiefelOps_fkmLin k α β p).2.1]
    dsimp [stiefelFlip2]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
  have hperp_bound := fkm_mode_one_sector1_perp_lower hk hU hsub hPperp hQperp
    hPperp_flip1 hPperp_flip2 hQperp_flip1 hQperp_flip2 hPperp_orth hQperp_orth
  dsimp only at hperp_bound
  have hint_lin1_Pperp : ∀ γ : Fin (k + 2) → ℝ,
      (stiefelV2Integral k).eval
        (fun p => (∑ i : Fin (k + 2), γ i * p.1.1 i) * Pperp (fkmStiefelEmbed k p))
        (pcont_mul
          (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e1Coord k i)))
          hPperpc) = 0 := by
    intro γ
    have hc_i : ∀ i : Fin (k + 2), Continuous (fun p : StiefelV2 k => γ i * (p.1.1 i * Pperp (fkmStiefelEmbed k p))) :=
      fun i => pcont_const_mul (γ i) (pcont_mul (continuous_stiefel_e1Coord k i) hPperpc)
    rw [(stiefelV2Integral k).eval_congr _ (continuous_finsetSum Finset.univ (fun i _ => hc_i i))
      (fun p => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)),
      (stiefelV2Integral k).eval_finset_sum Finset.univ _ hc_i]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [(stiefelV2Integral k).eval_smul (γ i) _ (pcont_mul (continuous_stiefel_e1Coord k i) hPperpc),
      hPperp_orth i, mul_zero]
  have hint_lin2_Qperp : ∀ γ : Fin (k + 2) → ℝ,
      (stiefelV2Integral k).eval
        (fun p => (∑ i : Fin (k + 2), γ i * p.1.2 i) * Qperp (fkmStiefelEmbed k p))
        (pcont_mul
          (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e2Coord k i)))
          hQperpc) = 0 := by
    intro γ
    have hc_i : ∀ i : Fin (k + 2), Continuous (fun p : StiefelV2 k => γ i * (p.1.2 i * Qperp (fkmStiefelEmbed k p))) :=
      fun i => pcont_const_mul (γ i) (pcont_mul (continuous_stiefel_e2Coord k i) hQperpc)
    rw [(stiefelV2Integral k).eval_congr _ (continuous_finsetSum Finset.univ (fun i _ => hc_i i))
      (fun p => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)),
      (stiefelV2Integral k).eval_finset_sum Finset.univ _ hc_i]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [(stiefelV2Integral k).eval_smul (γ i) _ (pcont_mul (continuous_stiefel_e2Coord k i) hQperpc),
      hQperp_orth i, mul_zero]
  have hint_rot_Pperp : ∀ γ : Fin (k + 2) → ℝ,
      (stiefelV2Integral k).eval
        (fun p => (∑ i : Fin (k + 2), γ i * p.1.2 i) * stiefelRotGrad dPperp p)
        (pcont_mul
          (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e2Coord k i)))
          (continuous_stiefelRotGrad hsub hPperp)) = 0 := by
    intro γ
    have hibp := stiefel_rot_ibp hk hU hsub (hasContPartialsOn_fkmLinRight k U γ) hPperp
    dsimp only at hibp
    have hc1 := pcont_mul hPperpc (continuous_stiefelRotGrad hsub (hasContPartialsOn_fkmLinRight k U γ))
    have hc2 : Continuous (fun p : StiefelV2 k =>
        fkmLinRight k γ (fkmStiefelEmbed k p) * stiefelRotGrad dPperp p) := pcont_mul
      (((hasContPartialsOn_fkmLinRight k U γ).continuousOn_of_isOpen hU).comp_continuous
        (continuous_fkmStiefelEmbed k) hsub)
      (continuous_stiefelRotGrad hsub hPperp)
    rw [(stiefelV2Integral k).eval_add _ _ hc1 hc2] at hibp
    have h1_zero : (stiefelV2Integral k).eval
        (fun p => Pperp (fkmStiefelEmbed k p) * stiefelRotGrad (fkmLinRightGrad k γ) p) hc1 = 0 := by
      have hneg_eq : (stiefelV2Integral k).eval
          (fun p => Pperp (fkmStiefelEmbed k p) * stiefelRotGrad (fkmLinRightGrad k γ) p) hc1 =
        (stiefelV2Integral k).eval
          (fun p => (∑ i : Fin (k + 2), (-γ i) * p.1.1 i) * Pperp (fkmStiefelEmbed k p))
          (pcont_mul
            (continuous_finsetSum Finset.univ (fun i _ =>
              pcont_const_mul (-γ i) (continuous_stiefel_e1Coord k i))) hPperpc) :=
        (stiefelV2Integral k).eval_congr _ _ (fun p => by
          rw [(stiefelOps_fkmLin k α γ p).2.2.2.2.2.1, ← Finset.sum_neg_distrib]
          simp_rw [neg_mul]; ring)
      rw [hneg_eq, hint_lin1_Pperp]
    have hc_rotP_target := pcont_mul
      (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e2Coord k i)))
      (continuous_stiefelRotGrad hsub hPperp)
    have h2_eq : (stiefelV2Integral k).eval
        (fun p => fkmLinRight k γ (fkmStiefelEmbed k p) * stiefelRotGrad dPperp p) hc2 =
      (stiefelV2Integral k).eval
        (fun p => (∑ i : Fin (k + 2), γ i * p.1.2 i) * stiefelRotGrad dPperp p) hc_rotP_target :=
      (stiefelV2Integral k).eval_congr hc2 hc_rotP_target (fun p => by rw [(stiefelOps_fkmLin k α γ p).2.1])
    linarith
  have hint_rot_Qperp : ∀ γ : Fin (k + 2) → ℝ,
      (stiefelV2Integral k).eval
        (fun p => (∑ i : Fin (k + 2), γ i * p.1.1 i) * stiefelRotGrad dQperp p)
        (pcont_mul
          (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e1Coord k i)))
          (continuous_stiefelRotGrad hsub hQperp)) = 0 := by
    intro γ
    have hibp := stiefel_rot_ibp hk hU hsub (hasContPartialsOn_fkmLinLeft k U γ) hQperp
    dsimp only at hibp
    have hc1 := pcont_mul hQperpc (continuous_stiefelRotGrad hsub (hasContPartialsOn_fkmLinLeft k U γ))
    have hc2 : Continuous (fun p : StiefelV2 k =>
        fkmLinLeft k γ (fkmStiefelEmbed k p) * stiefelRotGrad dQperp p) := pcont_mul
      (((hasContPartialsOn_fkmLinLeft k U γ).continuousOn_of_isOpen hU).comp_continuous
        (continuous_fkmStiefelEmbed k) hsub)
      (continuous_stiefelRotGrad hsub hQperp)
    rw [(stiefelV2Integral k).eval_add _ _ hc1 hc2] at hibp
    have h1_zero : (stiefelV2Integral k).eval
        (fun p => Qperp (fkmStiefelEmbed k p) * stiefelRotGrad (fkmLinLeftGrad k γ) p) hc1 = 0 := by
      have heq : (stiefelV2Integral k).eval
          (fun p => Qperp (fkmStiefelEmbed k p) * stiefelRotGrad (fkmLinLeftGrad k γ) p) hc1 =
        (stiefelV2Integral k).eval
          (fun p => (∑ i : Fin (k + 2), γ i * p.1.2 i) * Qperp (fkmStiefelEmbed k p))
          (pcont_mul
            (continuous_finsetSum Finset.univ (fun i _ =>
              pcont_const_mul (γ i) (continuous_stiefel_e2Coord k i))) hQperpc) :=
        (stiefelV2Integral k).eval_congr _ _ (fun p => by
          rw [(stiefelOps_fkmLin k γ β p).2.2.1]; ring)
      rw [heq, hint_lin2_Qperp]
    have hc_rotQ_target := pcont_mul
      (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (γ i) (continuous_stiefel_e1Coord k i)))
      (continuous_stiefelRotGrad hsub hQperp)
    have h2_eq : (stiefelV2Integral k).eval
        (fun p => fkmLinLeft k γ (fkmStiefelEmbed k p) * stiefelRotGrad dQperp p) hc2 =
      (stiefelV2Integral k).eval
        (fun p => (∑ i : Fin (k + 2), γ i * p.1.1 i) * stiefelRotGrad dQperp p) hc_rotQ_target :=
      (stiefelV2Integral k).eval_congr hc2 hc_rotQ_target (fun p => by rw [(stiefelOps_fkmLin k γ β p).1])
    linarith
  have hD1_dot_lin : ∀ {G : (Fin (2 * k + 4) → ℝ) → ℝ} {dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
      (hG : HasContPartialsOn U G dG),
      let hGc := (hG.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
      (stiefelV2Integral k).eval
        (fun p => vecDot (stiefelD1 dPlin p) (stiefelD1 dG p))
        (continuous_finsetSum Finset.univ (fun i _ =>
          pcont_mul (continuous_stiefelD1_coord hsub hPlin i) (continuous_stiefelD1_coord hsub hG i)) :
          Continuous (fun p => vecDot (stiefelD1 dPlin p) (stiefelD1 dG p))) =
      (k : ℝ) * ∑ i : Fin (k + 2), α i *
        (stiefelV2Integral k).eval (fun p => p.1.1 i * G (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hGc) := by
    intro G dG hG hGc
    have hpt : ∀ p : StiefelV2 k,
        vecDot (stiefelD1 dPlin p) (stiefelD1 dG p) = ∑ i : Fin (k + 2), α i * stiefelD1 dG p i := by
      intro p
      rw [(stiefelOps_fkmLin k α β p).2.2.2.1]
      unfold stiefelD1
      rw [vecDot_stiefelHorizProj_left]; rfl
    have hc_i : ∀ i : Fin (k + 2), Continuous (fun p : StiefelV2 k => α i * stiefelD1 dG p i) :=
      fun i => pcont_const_mul (α i) (continuous_stiefelD1_coord hsub hG i)
    refine ((stiefelV2Integral k).eval_congr _ (continuous_finsetSum Finset.univ (fun i _ => hc_i i)) hpt).trans ?_
    rw [(stiefelV2Integral k).eval_finset_sum Finset.univ _ hc_i, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(stiefelV2Integral k).eval_smul (α i) _ (continuous_stiefelD1_coord hsub hG i),
      stiefel_D1_int_eq_coord hk hU hsub hG i]; ring
  have hD2_dot_lin : ∀ {G : (Fin (2 * k + 4) → ℝ) → ℝ} {dG : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
      (hG : HasContPartialsOn U G dG),
      let hGc := (hG.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
      (stiefelV2Integral k).eval
        (fun p => vecDot (stiefelD2 dQlin p) (stiefelD2 dG p))
        (continuous_finsetSum Finset.univ (fun i _ =>
          pcont_mul (continuous_stiefelD2_coord hsub hQlin i) (continuous_stiefelD2_coord hsub hG i)) :
          Continuous (fun p => vecDot (stiefelD2 dQlin p) (stiefelD2 dG p))) =
      (k : ℝ) * ∑ i : Fin (k + 2), β i *
        (stiefelV2Integral k).eval (fun p => p.1.2 i * G (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hGc) := by
    intro G dG hG hGc
    have hpt : ∀ p : StiefelV2 k,
        vecDot (stiefelD2 dQlin p) (stiefelD2 dG p) = ∑ i : Fin (k + 2), β i * stiefelD2 dG p i := by
      intro p
      rw [(stiefelOps_fkmLin k α β p).2.2.2.2.2.2.2]
      unfold stiefelD2
      rw [vecDot_stiefelHorizProj_left]; rfl
    have hc_i : ∀ i : Fin (k + 2), Continuous (fun p : StiefelV2 k => β i * stiefelD2 dG p i) :=
      fun i => pcont_const_mul (β i) (continuous_stiefelD2_coord hsub hG i)
    refine ((stiefelV2Integral k).eval_congr _ (continuous_finsetSum Finset.univ (fun i _ => hc_i i)) hpt).trans ?_
    rw [(stiefelV2Integral k).eval_finset_sum Finset.univ _ hc_i, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(stiefelV2Integral k).eval_smul (β i) _ (continuous_stiefelD2_coord hsub hG i),
      stiefel_D2_int_eq_coord hk hU hsub hG i]; ring
  have hL2_decouple :
      (stiefelV2Integral k).eval
        (fun p => (P (fkmStiefelEmbed k p)) ^ 2 + (Q (fkmStiefelEmbed k p)) ^ 2)
        (pcont_add (pcont_sq hPc) (pcont_sq hQc)) =
      I₀ * (∑ i : Fin (k + 2), ((α i) ^ 2 + (β i) ^ 2)) +
      (stiefelV2Integral k).eval
        (fun p => (Pperp (fkmStiefelEmbed k p)) ^ 2 + (Qperp (fkmStiefelEmbed k p)) ^ 2)
        (pcont_add (pcont_sq hPperpc) (pcont_sq hQperpc)) := by
    have hc_crossP := pcont_mul
      (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (α i) (continuous_stiefel_e1Coord k i)))
      hPperpc
    have hc_crossQ := pcont_mul
      (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (β i) (continuous_stiefel_e2Coord k i)))
      hQperpc
    have hc_lin := pcont_add (pcont_sq hPlinc) (pcont_sq hQlinc)
    have hc_perp := pcont_add (pcont_sq hPperpc) (pcont_sq hQperpc)
    have hc_cr := pcont_const_mul 2 (pcont_add hc_crossP hc_crossQ)
    have hpt : ∀ p : StiefelV2 k,
        (P (fkmStiefelEmbed k p)) ^ 2 + (Q (fkmStiefelEmbed k p)) ^ 2 =
          ((Plin (fkmStiefelEmbed k p)) ^ 2 + (Qlin (fkmStiefelEmbed k p)) ^ 2) +
          ((Pperp (fkmStiefelEmbed k p)) ^ 2 + (Qperp (fkmStiefelEmbed k p)) ^ 2) +
          2 * ((∑ i, α i * p.1.1 i) * Pperp (fkmStiefelEmbed k p) +
               (∑ i, β i * p.1.2 i) * Qperp (fkmStiefelEmbed k p)) := by
      intro p
      have h1 : P (fkmStiefelEmbed k p) = Plin (fkmStiefelEmbed k p) + Pperp (fkmStiefelEmbed k p) := by
        dsimp [Pperp]; ring
      have h2 : Q (fkmStiefelEmbed k p) = Qlin (fkmStiefelEmbed k p) + Qperp (fkmStiefelEmbed k p) := by
        dsimp [Qperp]; ring
      rw [h1, h2]
      have h3 := (stiefelOps_fkmLin k α β p).1
      have h4 := (stiefelOps_fkmLin k α β p).2.1
      dsimp [Plin, Qlin] at h1 h2 ⊢
      rw [h3, h4]; ring
    rw [(stiefelV2Integral k).eval_congr _ (pcont_add (pcont_add hc_lin hc_perp) hc_cr) hpt,
      (stiefelV2Integral k).eval_add _ _ (pcont_add hc_lin hc_perp) hc_cr,
      (stiefelV2Integral k).eval_add _ _ hc_lin hc_perp,
      (stiefelV2Integral k).eval_smul 2 _ (pcont_add hc_crossP hc_crossQ),
      (stiefelV2Integral k).eval_add _ _ hc_crossP hc_crossQ,
      hint_lin1_Pperp α, hint_lin2_Qperp β]
    have hPlin_sq :
        (stiefelV2Integral k).eval (fun p => (Plin (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hPlinc) =
          I₀ * ∑ i, (α i) ^ 2 := by
      refine ((stiefelV2Integral k).eval_congr _ _ (fun p => by
        dsimp [Plin]; rw [(stiefelOps_fkmLin k α β p).1, sq])).trans
        ((stiefel_linear_coord_int k hk α α).1.trans ?_)
      congr 1; exact Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    have hQlin_sq :
        (stiefelV2Integral k).eval (fun p => (Qlin (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hQlinc) =
          I₀ * ∑ i, (β i) ^ 2 := by
      refine ((stiefelV2Integral k).eval_congr _ _ (fun p => by
        dsimp [Qlin]; rw [(stiefelOps_fkmLin k α β p).2.1, sq])).trans
        ((stiefel_linear_coord_int k hk β β).2.trans ?_)
      congr 1; exact Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    rw [(stiefelV2Integral k).eval_add _ _ (pcont_sq hPlinc) (pcont_sq hQlinc),
      hPlin_sq, hQlin_sq, ← mul_add, ← Finset.sum_add_distrib]
    ring
  have hE1_decouple :
      (stiefelV2Integral k).eval (fkmModePosDensity k 1 P Q dP dQ)
        (continuous_fkmModePosDensity 1 hU hsub hP hQ) =
      (stiefelV2Integral k).eval (fkmModePosDensity k 1 Plin Qlin dPlin dQlin)
        (continuous_fkmModePosDensity 1 hU hsub hPlin hQlin) +
      (stiefelV2Integral k).eval (fkmModePosDensity k 1 Pperp Qperp dPperp dQperp)
        (continuous_fkmModePosDensity 1 hU hsub hPperp hQperp) := by
    have hc_Elin := continuous_fkmModePosDensity 1 hU hsub hPlin hQlin
    have hc_Eperp := continuous_fkmModePosDensity 1 hU hsub hPperp hQperp
    let cL1 := continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (α i) (continuous_stiefel_e1Coord k i))
    let cL2 := continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (β i) (continuous_stiefel_e2Coord k i))
    let cR1 := continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (α i) (continuous_stiefel_e2Coord k i))
    let cR2 := continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (β i) (continuous_stiefel_e1Coord k i))
    have cD1 : Continuous (fun p : StiefelV2 k => vecDot (stiefelD1 dPlin p) (stiefelD1 dPperp p)) :=
      continuous_finsetSum Finset.univ (fun i _ =>
        pcont_mul (continuous_stiefelD1_coord hsub hPlin i) (continuous_stiefelD1_coord hsub hPperp i))
    have cD2 : Continuous (fun p : StiefelV2 k => vecDot (stiefelD2 dQlin p) (stiefelD2 dQperp p)) :=
      continuous_finsetSum Finset.univ (fun i _ =>
        pcont_mul (continuous_stiefelD2_coord hsub hQlin i) (continuous_stiefelD2_coord hsub hQperp i))
    let Cross : StiefelV2 k → ℝ := fun p =>
      (2 * ((k : ℝ) + 1)) *
        ((∑ i, α i * p.1.1 i) * Pperp (fkmStiefelEmbed k p) +
         (∑ i, β i * p.1.2 i) * Qperp (fkmStiefelEmbed k p)) +
      (2 * ((k : ℝ) + 1)) *
        ((∑ i, α i * p.1.2 i) * stiefelRotGrad dPperp p -
         (∑ i, β i * p.1.1 i) * stiefelRotGrad dQperp p) +
      (2 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) *
        (((∑ i, β i * p.1.2 i) * stiefelRotGrad dPperp p +
          (∑ i, α i * p.1.2 i) * Qperp (fkmStiefelEmbed k p)) +
         ((∑ i, β i * p.1.1 i) * Pperp (fkmStiefelEmbed k p) -
          (∑ i, α i * p.1.1 i) * stiefelRotGrad dQperp p)) +
      (2 * fkmC1 k) * vecDot (stiefelD1 dPlin p) (stiefelD1 dPperp p) +
      (2 * fkmC2 k) * vecDot (stiefelD2 dQlin p) (stiefelD2 dQperp p)
    have hc_Cross : Continuous Cross :=
      pcont_add
        (pcont_add
          (pcont_add
            (pcont_add
              (pcont_const_mul _ (pcont_add (pcont_mul cL1 hPperpc) (pcont_mul cL2 hQperpc)))
              (pcont_const_mul _ (pcont_sub (pcont_mul cR1 (continuous_stiefelRotGrad hsub hPperp))
                (pcont_mul cR2 (continuous_stiefelRotGrad hsub hQperp)))))
            (pcont_const_mul _ (pcont_add
              (pcont_add (pcont_mul cL2 (continuous_stiefelRotGrad hsub hPperp)) (pcont_mul cR1 hQperpc))
              (pcont_sub (pcont_mul cR2 hPperpc) (pcont_mul cL1 (continuous_stiefelRotGrad hsub hQperp))))))
          (pcont_const_mul _ cD1))
        (pcont_const_mul _ cD2)
    have hpt_E1 : ∀ p : StiefelV2 k,
        fkmModePosDensity k 1 P Q dP dQ p =
          (fkmModePosDensity k 1 Plin Qlin dPlin dQlin p +
            fkmModePosDensity k 1 Pperp Qperp dPperp dQperp p) + Cross p := by
      intro p
      have hdP_eq : dP = fun y c => (1 : ℝ) * dPlin y c + (1 : ℝ) * dPperp y c := by
        funext y c; dsimp [dPperp]; ring
      have hdQ_eq : dQ = fun y c => (1 : ℝ) * dQlin y c + (1 : ℝ) * dQperp y c := by
        funext y c; dsimp [dQperp]; ring
      have hlP := stiefelOps_linear 1 1 dPlin dPperp p
      have hlQ := stiefelOps_linear 1 1 dQlin dQperp p
      obtain ⟨hPl_v, hQl_v, hPl_r, _, hPl_d2, hQl_r, hQl_d1, _⟩ := stiefelOps_fkmLin k α β p
      have hP_v : P (fkmStiefelEmbed k p) = Plin (fkmStiefelEmbed k p) + Pperp (fkmStiefelEmbed k p) := by
        dsimp [Pperp]; ring
      have hQ_v : Q (fkmStiefelEmbed k p) = Qlin (fkmStiefelEmbed k p) + Qperp (fkmStiefelEmbed k p) := by
        dsimp [Qperp]; ring
      have hd1P_sq : vecNormSq (stiefelD1 dP p) =
          vecNormSq (stiefelD1 dPlin p) + vecNormSq (stiefelD1 dPperp p) +
            2 * vecDot (stiefelD1 dPlin p) (stiefelD1 dPperp p) := by
        unfold vecNormSq vecDot
        have h1 : ∀ i, stiefelD1 dP p i = stiefelD1 dPlin p i + stiefelD1 dPperp p i := fun i => by
          rw [hdP_eq, hlP.2.1 i]; ring
        simp_rw [h1]
        have h2 : (∑ i : Fin (k + 2), (stiefelD1 dPlin p i + stiefelD1 dPperp p i) ^ 2) =
            ∑ i : Fin (k + 2), ((stiefelD1 dPlin p i) ^ 2 + (stiefelD1 dPperp p i) ^ 2 +
              2 * (stiefelD1 dPlin p i * stiefelD1 dPperp p i)) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hd2P_sq : vecNormSq (stiefelD2 dP p) =
          vecNormSq (stiefelD2 dPlin p) + vecNormSq (stiefelD2 dPperp p) := by
        unfold vecNormSq
        have h1 : ∀ i, stiefelD2 dP p i = stiefelD2 dPperp p i := fun i => by
          rw [hdP_eq, hlP.2.2 i]; dsimp [dPlin] at hPl_d2 ⊢; rw [congrFun hPl_d2 i]; ring
        have h0 : (∑ i : Fin (k + 2), (stiefelD2 dPlin p i) ^ 2) = 0 :=
          Finset.sum_eq_zero (fun i _ => by dsimp [dPlin]; rw [congrFun hPl_d2 i]; ring)
        simp_rw [h1]; rw [h0, zero_add]
      have hd1Q_sq : vecNormSq (stiefelD1 dQ p) =
          vecNormSq (stiefelD1 dQlin p) + vecNormSq (stiefelD1 dQperp p) := by
        unfold vecNormSq
        have h1 : ∀ i, stiefelD1 dQ p i = stiefelD1 dQperp p i := fun i => by
          rw [hdQ_eq, hlQ.2.1 i]; dsimp [dQlin] at hQl_d1 ⊢; rw [congrFun hQl_d1 i]; ring
        have h0 : (∑ i : Fin (k + 2), (stiefelD1 dQlin p i) ^ 2) = 0 :=
          Finset.sum_eq_zero (fun i _ => by dsimp [dQlin]; rw [congrFun hQl_d1 i]; ring)
        simp_rw [h1]; rw [h0, zero_add]
      have hd2Q_sq : vecNormSq (stiefelD2 dQ p) =
          vecNormSq (stiefelD2 dQlin p) + vecNormSq (stiefelD2 dQperp p) +
            2 * vecDot (stiefelD2 dQlin p) (stiefelD2 dQperp p) := by
        unfold vecNormSq vecDot
        have h1 : ∀ i, stiefelD2 dQ p i = stiefelD2 dQlin p i + stiefelD2 dQperp p i := fun i => by
          rw [hdQ_eq, hlQ.2.2 i]; ring
        simp_rw [h1]
        have h2 : (∑ i : Fin (k + 2), (stiefelD2 dQlin p i + stiefelD2 dQperp p i) ^ 2) =
            ∑ i : Fin (k + 2), ((stiefelD2 dQlin p i) ^ 2 + (stiefelD2 dQperp p i) ^ 2 +
              2 * (stiefelD2 dQlin p i * stiefelD2 dQperp p i)) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hrP : stiefelRotGrad dP p = stiefelRotGrad dPlin p + stiefelRotGrad dPperp p := by
        rw [hdP_eq, hlP.1]; ring
      have hrQ : stiefelRotGrad dQ p = stiefelRotGrad dQlin p + stiefelRotGrad dQperp p := by
        rw [hdQ_eq, hlQ.1]; ring
      unfold fkmModePosDensity
      dsimp [Cross]
      rw [hP_v, hQ_v, hrP, hrQ, hd1P_sq, hd2P_sq, hd1Q_sq, hd2Q_sq]
      dsimp [Plin, Qlin, dPlin, dQlin]
      rw [hPl_v, hQl_v, hPl_r, hQl_r]
      ring
    have hCross_zero : (stiefelV2Integral k).eval Cross hc_Cross = 0 := by
      have hd1_zero : (stiefelV2Integral k).eval
          (fun p => vecDot (stiefelD1 dPlin p) (stiefelD1 dPperp p)) cD1 = 0 := by
        rw [hD1_dot_lin hPperp]
        simp_rw [hPperp_orth, mul_zero, Finset.sum_const_zero, mul_zero]
      have hd2_zero : (stiefelV2Integral k).eval
          (fun p => vecDot (stiefelD2 dQlin p) (stiefelD2 dQperp p)) cD2 = 0 := by
        rw [hD2_dot_lin hQperp]
        simp_rw [hQperp_orth, mul_zero, Finset.sum_const_zero, mul_zero]
      have hcT1 := pcont_const_mul (2 * ((k : ℝ) + 1))
        (pcont_add (pcont_mul cL1 hPperpc) (pcont_mul cL2 hQperpc))
      have hcT2 := pcont_const_mul (2 * ((k : ℝ) + 1))
        (pcont_sub (pcont_mul cR1 (continuous_stiefelRotGrad hsub hPperp))
          (pcont_mul cR2 (continuous_stiefelRotGrad hsub hQperp)))
      have hcT3_in := pcont_add
        (pcont_add (pcont_mul cL2 (continuous_stiefelRotGrad hsub hPperp)) (pcont_mul cR1 hQperpc))
        (pcont_sub (pcont_mul cR2 hPperpc) (pcont_mul cL1 (continuous_stiefelRotGrad hsub hQperp)))
      have hcT3 := pcont_const_mul (2 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) hcT3_in
      have hcT4 := pcont_const_mul (2 * fkmC1 k) cD1
      have hcT5 := pcont_const_mul (2 * fkmC2 k) cD2
      dsimp [Cross]
      rw [(stiefelV2Integral k).eval_add _ _ (pcont_add (pcont_add (pcont_add hcT1 hcT2) hcT3) hcT4) hcT5,
        (stiefelV2Integral k).eval_add _ _ (pcont_add (pcont_add hcT1 hcT2) hcT3) hcT4,
        (stiefelV2Integral k).eval_add _ _ (pcont_add hcT1 hcT2) hcT3,
        (stiefelV2Integral k).eval_add _ _ hcT1 hcT2,
        (stiefelV2Integral k).eval_smul (2 * ((k : ℝ) + 1)) _
          (pcont_add (pcont_mul cL1 hPperpc) (pcont_mul cL2 hQperpc)),
        (stiefelV2Integral k).eval_add _ _ (pcont_mul cL1 hPperpc) (pcont_mul cL2 hQperpc),
        (stiefelV2Integral k).eval_smul (2 * ((k : ℝ) + 1)) _
          (pcont_sub (pcont_mul cR1 (continuous_stiefelRotGrad hsub hPperp))
            (pcont_mul cR2 (continuous_stiefelRotGrad hsub hQperp))),
        (stiefelV2Integral k).eval_sub _ _
          (pcont_mul cR1 (continuous_stiefelRotGrad hsub hPperp))
          (pcont_mul cR2 (continuous_stiefelRotGrad hsub hQperp)),
        (stiefelV2Integral k).eval_smul (2 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) _ hcT3_in,
        (stiefelV2Integral k).eval_add _ _
          (pcont_add (pcont_mul cL2 (continuous_stiefelRotGrad hsub hPperp)) (pcont_mul cR1 hQperpc))
          (pcont_sub (pcont_mul cR2 hPperpc) (pcont_mul cL1 (continuous_stiefelRotGrad hsub hQperp))),
        (stiefelV2Integral k).eval_add _ _
          (pcont_mul cL2 (continuous_stiefelRotGrad hsub hPperp)) (pcont_mul cR1 hQperpc),
        (stiefelV2Integral k).eval_sub _ _
          (pcont_mul cR2 hPperpc) (pcont_mul cL1 (continuous_stiefelRotGrad hsub hQperp)),
        (stiefelV2Integral k).eval_smul (2 * fkmC1 k) _ cD1,
        (stiefelV2Integral k).eval_smul (2 * fkmC2 k) _ cD2,
        hint_lin1_Pperp α, hint_lin2_Qperp β, hint_rot_Pperp α, hint_rot_Qperp β,
        hint_rot_Pperp β, hint_lin2_Qperp α, hint_lin1_Pperp β, hint_rot_Qperp α,
        hd1_zero, hd2_zero]
      ring
    rw [(stiefelV2Integral k).eval_congr _ (pcont_add (pcont_add hc_Elin hc_Eperp) hc_Cross) hpt_E1,
      (stiefelV2Integral k).eval_add _ _ (pcont_add hc_Elin hc_Eperp) hc_Cross,
      (stiefelV2Integral k).eval_add _ _ hc_Elin hc_Eperp, hCross_zero, add_zero]
  have hE1_lin_bound :
      (4 * ((k : ℝ) + 1)) * (I₀ * ∑ i : Fin (k + 2), ((α i) ^ 2 + (β i) ^ 2)) ≤
        (stiefelV2Integral k).eval (fkmModePosDensity k 1 Plin Qlin dPlin dQlin)
          (continuous_fkmModePosDensity 1 hU hsub hPlin hQlin) := by
    have hPlin_sq :
        (stiefelV2Integral k).eval (fun p => (Plin (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hPlinc) =
          I₀ * ∑ i, (α i) ^ 2 := by
      refine ((stiefelV2Integral k).eval_congr _ _ (fun p => by
        dsimp [Plin]; rw [(stiefelOps_fkmLin k α β p).1, sq])).trans
        ((stiefel_linear_coord_int k hk α α).1.trans ?_)
      congr 1; exact Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    have hQlin_sq :
        (stiefelV2Integral k).eval (fun p => (Qlin (fkmStiefelEmbed k p)) ^ 2) (pcont_sq hQlinc) =
          I₀ * ∑ i, (β i) ^ 2 := by
      refine ((stiefelV2Integral k).eval_congr _ _ (fun p => by
        dsimp [Qlin]; rw [(stiefelOps_fkmLin k α β p).2.1, sq])).trans
        ((stiefel_linear_coord_int k hk β β).2.trans ?_)
      congr 1; exact Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    have hRotP_sq :
        (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dPlin p) ^ 2)
          (pcont_sq (continuous_stiefelRotGrad hsub hPlin)) =
          I₀ * ∑ i, (α i) ^ 2 := by
      refine ((stiefelV2Integral k).eval_congr _ _ (fun p => by
        dsimp [dPlin]; rw [(stiefelOps_fkmLin k α β p).2.2.1, sq])).trans
        ((stiefel_linear_coord_int k hk α α).2.trans ?_)
      congr 1; exact Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    have hRotQ_sq :
        (stiefelV2Integral k).eval (fun p => (stiefelRotGrad dQlin p) ^ 2)
          (pcont_sq (continuous_stiefelRotGrad hsub hQlin)) =
          I₀ * ∑ i, (β i) ^ 2 := by
      refine ((stiefelV2Integral k).eval_congr _ _ (fun p => by
        dsimp [dQlin]; rw [(stiefelOps_fkmLin k α β p).2.2.2.2.2.1, neg_sq, sq])).trans
        ((stiefel_linear_coord_int k hk β β).1.trans ?_)
      congr 1; exact Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    have hCross_lin :
        (stiefelV2Integral k).eval
          (fun p => Qlin (fkmStiefelEmbed k p) * stiefelRotGrad dPlin p -
            Plin (fkmStiefelEmbed k p) * stiefelRotGrad dQlin p)
          (pcont_sub
            (pcont_mul hQlinc (continuous_stiefelRotGrad hsub hPlin))
            (pcont_mul hPlinc (continuous_stiefelRotGrad hsub hQlin))) =
          2 * I₀ * ∑ i, α i * β i := by
      have hc1 := pcont_mul
        (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (β i) (continuous_stiefel_e2Coord k i)))
        (continuous_finsetSum Finset.univ (fun j _ => pcont_const_mul (α j) (continuous_stiefel_e2Coord k j)))
      have hc2 := pcont_mul
        (continuous_finsetSum Finset.univ (fun i _ => pcont_const_mul (α i) (continuous_stiefel_e1Coord k i)))
        (continuous_finsetSum Finset.univ (fun j _ => pcont_const_mul (β j) (continuous_stiefel_e1Coord k j)))
      rw [(stiefelV2Integral k).eval_congr _ (pcont_add hc1 hc2) (fun p => by
          dsimp [Plin, Qlin, dPlin, dQlin]
          rw [(stiefelOps_fkmLin k α β p).1, (stiefelOps_fkmLin k α β p).2.1,
            (stiefelOps_fkmLin k α β p).2.2.1, (stiefelOps_fkmLin k α β p).2.2.2.2.2.1]
          ring),
        (stiefelV2Integral k).eval_add _ _ hc1 hc2,
        (stiefel_linear_coord_int k hk β α).2, (stiefel_linear_coord_int k hk α β).1]
      have hcomm : (∑ i : Fin (k + 2), β i * α i) = ∑ i : Fin (k + 2), α i * β i :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [hcomm]; ring
    have hcN1P : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dPlin p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hPlin i))
    have hcN2P : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dPlin p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hPlin i))
    have hcN1Q : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD1 dQlin p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hQlin i))
    have hcN2Q : Continuous (fun p : StiefelV2 k => vecNormSq (stiefelD2 dQlin p)) :=
      continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hQlin i))
    have hD1_Plin :
        (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dPlin p)) hcN1P =
          (k : ℝ) * I₀ * ∑ i, (α i) ^ 2 := by
      have hd := hD1_dot_lin hPlin
      dsimp only at hd
      have hcDot1P : Continuous (fun p => vecDot (stiefelD1 dPlin p) (stiefelD1 dPlin p)) :=
        continuous_finsetSum Finset.univ (fun i _ =>
          pcont_mul (continuous_stiefelD1_coord hsub hPlin i) (continuous_stiefelD1_coord hsub hPlin i))
      have hnorm :
          (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dPlin p)) hcN1P =
          (stiefelV2Integral k).eval (fun p => vecDot (stiefelD1 dPlin p) (stiefelD1 dPlin p)) hcDot1P :=
        (stiefelV2Integral k).eval_congr hcN1P hcDot1P (fun _ => by
          unfold vecNormSq vecDot; exact Finset.sum_congr rfl (fun _ _ => sq _))
      rw [hnorm, hd]
      have heach : ∀ i : Fin (k + 2),
          (stiefelV2Integral k).eval (fun p => p.1.1 i * Plin (fkmStiefelEmbed k p))
            (pcont_mul (continuous_stiefel_e1Coord k i) hPlinc) = I₀ * α i := by
        intro i
        have h0 := hPperp_orth i
        have hsub_eq :
            (stiefelV2Integral k).eval (fun p => p.1.1 i * Pperp (fkmStiefelEmbed k p))
              (pcont_mul (continuous_stiefel_e1Coord k i) hPperpc) =
            (stiefelV2Integral k).eval (fun p => p.1.1 i * P (fkmStiefelEmbed k p))
              (pcont_mul (continuous_stiefel_e1Coord k i) hPc) -
            (stiefelV2Integral k).eval (fun p => p.1.1 i * Plin (fkmStiefelEmbed k p))
              (pcont_mul (continuous_stiefel_e1Coord k i) hPlinc) := by
          rw [← (stiefelV2Integral k).eval_sub _ _
            (pcont_mul (continuous_stiefel_e1Coord k i) hPc)
            (pcont_mul (continuous_stiefel_e1Coord k i) hPlinc)]
          exact (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [Pperp]; ring)
        have hP_i : (stiefelV2Integral k).eval (fun p => p.1.1 i * P (fkmStiefelEmbed k p))
            (pcont_mul (continuous_stiefel_e1Coord k i) hPc) = I₀ * α i := by
          dsimp [α]; field_simp [hI₀_ne]
        linarith
      simp_rw [heach]
      rw [Finset.mul_sum, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hD2_Qlin :
        (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dQlin p)) hcN2Q =
          (k : ℝ) * I₀ * ∑ i, (β i) ^ 2 := by
      have hd := hD2_dot_lin hQlin
      dsimp only at hd
      have hcDot2Q : Continuous (fun p => vecDot (stiefelD2 dQlin p) (stiefelD2 dQlin p)) :=
        continuous_finsetSum Finset.univ (fun i _ =>
          pcont_mul (continuous_stiefelD2_coord hsub hQlin i) (continuous_stiefelD2_coord hsub hQlin i))
      have hnorm :
          (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dQlin p)) hcN2Q =
          (stiefelV2Integral k).eval (fun p => vecDot (stiefelD2 dQlin p) (stiefelD2 dQlin p)) hcDot2Q :=
        (stiefelV2Integral k).eval_congr hcN2Q hcDot2Q (fun _ => by
          unfold vecNormSq vecDot; exact Finset.sum_congr rfl (fun _ _ => sq _))
      rw [hnorm, hd]
      have heach : ∀ i : Fin (k + 2),
          (stiefelV2Integral k).eval (fun p => p.1.2 i * Qlin (fkmStiefelEmbed k p))
            (pcont_mul (continuous_stiefel_e2Coord k i) hQlinc) = I₀ * β i := by
        intro i
        have h0 := hQperp_orth i
        have hsub_eq :
            (stiefelV2Integral k).eval (fun p => p.1.2 i * Qperp (fkmStiefelEmbed k p))
              (pcont_mul (continuous_stiefel_e2Coord k i) hQperpc) =
            (stiefelV2Integral k).eval (fun p => p.1.2 i * Q (fkmStiefelEmbed k p))
              (pcont_mul (continuous_stiefel_e2Coord k i) hQc) -
            (stiefelV2Integral k).eval (fun p => p.1.2 i * Qlin (fkmStiefelEmbed k p))
              (pcont_mul (continuous_stiefel_e2Coord k i) hQlinc) := by
          rw [← (stiefelV2Integral k).eval_sub _ _
            (pcont_mul (continuous_stiefel_e2Coord k i) hQc)
            (pcont_mul (continuous_stiefel_e2Coord k i) hQlinc)]
          exact (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [Qperp]; ring)
        have hQ_i : (stiefelV2Integral k).eval (fun p => p.1.2 i * Q (fkmStiefelEmbed k p))
            (pcont_mul (continuous_stiefel_e2Coord k i) hQc) = I₀ * β i := by
          dsimp [β]; field_simp [hI₀_ne]
        linarith
      simp_rw [heach]
      rw [Finset.mul_sum, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hD2_Plin :
        (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD2 dPlin p)) hcN2P = 0 :=
      ((stiefelV2Integral k).eval_congr hcN2P (pcont_const 0) (fun p => by
        dsimp [dPlin]; rw [(stiefelOps_fkmLin k α β p).2.2.2.2.1]; unfold vecNormSq; simp)).trans
        (stiefelV2Integral k).map_zero
    have hD1_Qlin :
        (stiefelV2Integral k).eval (fun p => vecNormSq (stiefelD1 dQlin p)) hcN1Q = 0 :=
      ((stiefelV2Integral k).eval_congr hcN1Q (pcont_const 0) (fun p => by
        dsimp [dQlin]; rw [(stiefelOps_fkmLin k α β p).2.2.2.2.2.2.1]; unfold vecNormSq; simp)).trans
        (stiefelV2Integral k).map_zero
    have hc_a := pcont_add (pcont_sq hPlinc) (pcont_sq hQlinc)
    have hc_s := pcont_add
      (pcont_sq (continuous_stiefelRotGrad hsub hPlin))
      (pcont_sq (continuous_stiefelRotGrad hsub hQlin))
    have hc_cr := pcont_sub
      (pcont_mul hQlinc (continuous_stiefelRotGrad hsub hPlin))
      (pcont_mul hPlinc (continuous_stiefelRotGrad hsub hQlin))
    have hc_1 := pcont_add hcN1P hcN1Q
    have hc_2 := pcont_add hcN2P hcN2Q
    have hE_eval :
        (stiefelV2Integral k).eval (fkmModePosDensity k 1 Plin Qlin dPlin dQlin)
          (continuous_fkmModePosDensity 1 hU hsub hPlin hQlin) =
        I₀ * ∑ i : Fin (k + 2),
          (2 * ((k : ℝ) + 1) * ((α i) ^ 2 + (β i) ^ 2) +
            4 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * (α i * β i) +
            (k : ℝ) * (fkmC1 k * (α i) ^ 2 + fkmC2 k * (β i) ^ 2)) := by
      have hc_ma := pcont_const_mul ((1 : ℝ) ^ 2 * ((k : ℝ) + 1)) hc_a
      have hc_ms := pcont_const_mul ((k : ℝ) + 1) hc_s
      have hc_mcr := pcont_const_mul (2 * 1 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) hc_cr
      have hc_m1 := pcont_const_mul (fkmC1 k) hc_1
      have hc_m2 := pcont_const_mul (fkmC2 k) hc_2
      have hc_as := pcont_add hc_ma hc_ms
      have hc_asc := pcont_add hc_as hc_mcr
      have hc_asc1 := pcont_add hc_asc hc_m1
      have hc_all := pcont_add hc_asc1 hc_m2
      refine ((stiefelV2Integral k).eval_congr _ hc_all (fun _ => rfl)).trans ?_
      rw [(stiefelV2Integral k).eval_add _ _ hc_asc1 hc_m2,
        (stiefelV2Integral k).eval_add _ _ hc_asc hc_m1,
        (stiefelV2Integral k).eval_add _ _ hc_as hc_mcr,
        (stiefelV2Integral k).eval_add _ _ hc_ma hc_ms,
        (stiefelV2Integral k).eval_smul _ _ hc_a,
        (stiefelV2Integral k).eval_smul _ _ hc_s,
        (stiefelV2Integral k).eval_smul _ _ hc_cr,
        (stiefelV2Integral k).eval_smul _ _ hc_1,
        (stiefelV2Integral k).eval_smul _ _ hc_2,
        (stiefelV2Integral k).eval_add _ _ (pcont_sq hPlinc) (pcont_sq hQlinc),
        (stiefelV2Integral k).eval_add _ _
          (pcont_sq (continuous_stiefelRotGrad hsub hPlin))
          (pcont_sq (continuous_stiefelRotGrad hsub hQlin)),
        (stiefelV2Integral k).eval_add _ _ hcN1P hcN1Q,
        (stiefelV2Integral k).eval_add _ _ hcN2P hcN2Q,
        hPlin_sq, hQlin_sq, hRotP_sq, hRotQ_sq, hCross_lin, hD1_Plin, hD1_Qlin, hD2_Plin, hD2_Qlin]
      have hpull :
          ((1 : ℝ) ^ 2 * ((k : ℝ) + 1) * (I₀ * ∑ i, (α i) ^ 2 + I₀ * ∑ i, (β i) ^ 2) +
            ((k : ℝ) + 1) * (I₀ * ∑ i, (α i) ^ 2 + I₀ * ∑ i, (β i) ^ 2) +
            2 * 1 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * (2 * I₀ * ∑ i, α i * β i) +
            fkmC1 k * ((k : ℝ) * I₀ * ∑ i, (α i) ^ 2 + 0) +
            fkmC2 k * (0 + (k : ℝ) * I₀ * ∑ i, (β i) ^ 2)) =
          ((2 * ((k : ℝ) + 1) + (k : ℝ) * fkmC1 k) * I₀) * (∑ i, (α i) ^ 2) +
            ((2 * ((k : ℝ) + 1) + (k : ℝ) * fkmC2 k) * I₀) * (∑ i, (β i) ^ 2) +
            (4 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * I₀) * (∑ i, α i * β i) := by ring
      rw [hpull, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hE_eval]
    obtain ⟨_, _, _, hr1_pos, hr2_pos, _, _, hr_sum, _, hprod, _, hc_prod⟩ := fkm_radii_identities hk
    have hr1_ne : fkmR1 k ≠ 0 := ne_of_gt hr1_pos
    have hr2_ne : fkmR2 k ≠ 0 := ne_of_gt hr2_pos
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hsqrt_mul : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) =
        Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) := Real.sqrt_mul (le_of_lt hk_pos) _
    have hsq_k : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
    have hsq_k1_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk1_pos)
    have hcross_r12 : 4 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * (fkmR1 k * fkmR2 k) = 2 * (k : ℝ) := by
      have h1 : 4 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * (fkmR1 k * fkmR2 k) =
          2 * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * (2 * fkmR1 k * fkmR2 k) := by
        rw [hsqrt_mul]; ring
      rw [h1, hprod]
      field_simp [hsq_k1_ne]; linarith [hsq_k]
    have hhoriz_r12 : (k : ℝ) * (fkmC1 k * (fkmR2 k) ^ 2 + fkmC2 k * (fkmR1 k) ^ 2) =
        4 * ((k : ℝ) + 1) - 2 * (k : ℝ) := by
      have h1 : fkmC1 k * (fkmR2 k) ^ 2 + fkmC2 k * (fkmR1 k) ^ 2 = fkmC1 k * fkmC2 k - 2 := by
        unfold fkmC1 fkmC2
        have hr1s : (fkmR1 k) ^ 2 ≠ 0 := pow_ne_zero 2 hr1_ne
        have hr2s : (fkmR2 k) ^ 2 ≠ 0 := pow_ne_zero 2 hr2_ne
        have hsum_sq : ((fkmR1 k) ^ 2) ^ 2 + ((fkmR2 k) ^ 2) ^ 2 =
            1 - 2 * ((fkmR1 k) ^ 2 * (fkmR2 k) ^ 2) := by
          calc ((fkmR1 k) ^ 2) ^ 2 + ((fkmR2 k) ^ 2) ^ 2
              = ((fkmR1 k) ^ 2 + (fkmR2 k) ^ 2) ^ 2 - 2 * ((fkmR1 k) ^ 2 * (fkmR2 k) ^ 2) := by ring
            _ = _ := by rw [hr_sum]; ring
        field_simp [hr1s, hr2s]
        linarith [hsum_sq]
      rw [h1, hc_prod]; field_simp [hk_ne]
    have hterm_eq : ∀ i : Fin (k + 2),
        2 * ((k : ℝ) + 1) * ((α i) ^ 2 + (β i) ^ 2) +
          4 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * (α i * β i) +
          (k : ℝ) * (fkmC1 k * (α i) ^ 2 + fkmC2 k * (β i) ^ 2) =
        6 * ((k : ℝ) + 1) * ((α i) ^ 2 + (β i) ^ 2) := by
      intro i
      let t : ℝ := fkmR2 k * α i + fkmR1 k * β i
      have hα_t : α i = t * fkmR2 k := by
        calc α i = ((fkmR1 k) ^ 2 + (fkmR2 k) ^ 2) * α i := by rw [hr_sum, one_mul]
          _ = fkmR1 k * (fkmR1 k * α i) + (fkmR2 k) ^ 2 * α i := by ring
          _ = fkmR1 k * (fkmR2 k * β i) + (fkmR2 k) ^ 2 * α i := by rw [hαβ_rel i]
          _ = t * fkmR2 k := by dsimp [t]; ring
      have hβ_t : β i = t * fkmR1 k := by
        calc β i = ((fkmR1 k) ^ 2 + (fkmR2 k) ^ 2) * β i := by rw [hr_sum, one_mul]
          _ = (fkmR1 k) ^ 2 * β i + fkmR2 k * (fkmR2 k * β i) := by ring
          _ = (fkmR1 k) ^ 2 * β i + fkmR2 k * (fkmR1 k * α i) := by rw [← hαβ_rel i]
          _ = t * fkmR1 k := by dsimp [t]; ring
      have hsq_t : (α i) ^ 2 + (β i) ^ 2 = t ^ 2 := by
        rw [hα_t, hβ_t]
        calc (t * fkmR2 k) ^ 2 + (t * fkmR1 k) ^ 2 = t ^ 2 * ((fkmR1 k) ^ 2 + (fkmR2 k) ^ 2) := by ring
          _ = t ^ 2 := by rw [hr_sum, mul_one]
      rw [hsq_t, hα_t, hβ_t]
      calc 2 * ((k : ℝ) + 1) * t ^ 2 +
            4 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * ((t * fkmR2 k) * (t * fkmR1 k)) +
            (k : ℝ) * (fkmC1 k * (t * fkmR2 k) ^ 2 + fkmC2 k * (t * fkmR1 k) ^ 2)
          = (2 * ((k : ℝ) + 1) +
              4 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * (fkmR1 k * fkmR2 k) +
              (k : ℝ) * (fkmC1 k * (fkmR2 k) ^ 2 + fkmC2 k * (fkmR1 k) ^ 2)) * t ^ 2 := by ring
        _ = 6 * ((k : ℝ) + 1) * t ^ 2 := by rw [hcross_r12, hhoriz_r12]; ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    have hsum_nn : 0 ≤ ∑ i : Fin (k + 2), ((α i) ^ 2 + (β i) ^ 2) :=
      Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hprod_nn : 0 ≤ I₀ * (((k : ℝ) + 1) * ∑ i : Fin (k + 2), ((α i) ^ 2 + (β i) ^ 2)) :=
      mul_nonneg (le_of_lt hI₀_pos) (mul_nonneg (le_of_lt hk1_pos) hsum_nn)
    linarith [hprod_nn]
  rw [hL2_decouple, hE1_decouple]
  linarith [hE1_lin_bound, hperp_bound]

/-- **Full Mode `m = 1` Lower Bound Orthogonal to All `2k + 4` Ambient Coordinates (`∀ k ≥ 1`)**:
For any `R_π`-antiperiodic `C¹` pair `(A, B)` satisfying
`r₁ ∫ e_{1,i} A - r₂ ∫ e_{2,i} B = 0` and `r₂ ∫ e_{2,i} A + r₁ ∫ e_{1,i} B = 0` for all `i`,
`4(k + 1) ∫_{V_2} (A² + B²) ≤ ∫_{V_2} E_1(A, B)`. -/
theorem fkm_mode_one_lower {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {A B : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hA : HasContPartialsOn U A dA) (hB : HasContPartialsOn U B dB)
    (hantiA : ∀ p : StiefelV2 k,
      A (fkmStiefelEmbed k (stiefelRot Real.pi p)) = -A (fkmStiefelEmbed k p))
    (hantiB : ∀ p : StiefelV2 k,
      B (fkmStiefelEmbed k (stiefelRot Real.pi p)) = -B (fkmStiefelEmbed k p))
    (horth_L : ∀ i : Fin (k + 2),
      fkmR1 k * (stiefelV2Integral k).eval (fun p => p.1.1 i * A (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i)
          ((hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub)) -
      fkmR2 k * (stiefelV2Integral k).eval (fun p => p.1.2 i * B (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i)
          ((hB.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub)) = 0)
    (horth_R : ∀ i : Fin (k + 2),
      fkmR2 k * (stiefelV2Integral k).eval (fun p => p.1.2 i * A (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i)
          ((hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub)) +
      fkmR1 k * (stiefelV2Integral k).eval (fun p => p.1.1 i * B (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i)
          ((hB.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub)) = 0) :
    let hAc : Continuous (fun p : StiefelV2 k => A (fkmStiefelEmbed k p)) :=
      (hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    let hBc : Continuous (fun p : StiefelV2 k => B (fkmStiefelEmbed k p)) :=
      (hB.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
    (4 * ((k : ℝ) + 1)) * (stiefelV2Integral k).eval
      (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2)
      (pcont_add (pcont_sq hAc) (pcont_sq hBc)) ≤
    (stiefelV2Integral k).eval (fkmModePosDensity k 1 A B dA dB)
      (continuous_fkmModePosDensity 1 hU hsub hA hB) := by
  intro hAc hBc
  let U₁ : Set (Fin (2 * k + 4) → ℝ) := U ∩ (fkmBlockFlip1 k ⁻¹' U)
  have hU₁ : IsOpen U₁ := hU.inter (hU.preimage (continuous_fkmBlockFlip1 k))
  have hsub₁ : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U₁ := fun p =>
    ⟨hsub p, by change fkmBlockFlip1 k (fkmStiefelEmbed k p) ∈ U; rw [fkmBlockFlip1_embed]; exact hsub _⟩
  let A₁ : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => A (fkmBlockFlip1 k y)
  let dA₁ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => if a.1 < k + 2 then -dA (fkmBlockFlip1 k y) a else dA (fkmBlockFlip1 k y) a
  let B₁ : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => B (fkmBlockFlip1 k y)
  let dB₁ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ :=
    fun y a => if a.1 < k + 2 then -dB (fkmBlockFlip1 k y) a else dB (fkmBlockFlip1 k y) a
  have hA_U₁ : HasContPartialsOn U₁ A dA := hA.mono Set.inter_subset_left
  have hB_U₁ : HasContPartialsOn U₁ B dB := hB.mono Set.inter_subset_left
  have hA₁_U₁ : HasContPartialsOn U₁ A₁ dA₁ :=
    (hasContPartialsOn_comp_fkmBlockFlip1 hA).mono Set.inter_subset_right
  have hB₁_U₁ : HasContPartialsOn U₁ B₁ dB₁ :=
    (hasContPartialsOn_comp_fkmBlockFlip1 hB).mono Set.inter_subset_right
  let P1 : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (1 / 2 : ℝ) * (A y - A₁ y)
  let dP1 : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ := fun y a => (1 / 2 : ℝ) * (dA y a - dA₁ y a)
  let Q1 : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (1 / 2 : ℝ) * (B y + B₁ y)
  let dQ1 : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ := fun y a => (1 / 2 : ℝ) * (dB y a + dB₁ y a)
  let P2 : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (1 / 2 : ℝ) * (A y + A₁ y)
  let dP2 : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ := fun y a => (1 / 2 : ℝ) * (dA y a + dA₁ y a)
  let Q2 : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (1 / 2 : ℝ) * (B y - B₁ y)
  let dQ2 : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ := fun y a => (1 / 2 : ℝ) * (dB y a - dB₁ y a)
  have hP1 : HasContPartialsOn U₁ P1 dP1 := (hA_U₁.sub hA₁_U₁).const_mul (1 / 2)
  have hQ1 : HasContPartialsOn U₁ Q1 dQ1 := (hB_U₁.add hB₁_U₁).const_mul (1 / 2)
  have hP2 : HasContPartialsOn U₁ P2 dP2 := (hA_U₁.add hA₁_U₁).const_mul (1 / 2)
  have hQ2 : HasContPartialsOn U₁ Q2 dQ2 := (hB_U₁.sub hB₁_U₁).const_mul (1 / 2)
  have hA₁c : Continuous (fun p : StiefelV2 k => A₁ (fkmStiefelEmbed k p)) :=
    (hA₁_U₁.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  have hB₁c : Continuous (fun p : StiefelV2 k => B₁ (fkmStiefelEmbed k p)) :=
    (hB₁_U₁.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  have hP1c : Continuous (fun p : StiefelV2 k => P1 (fkmStiefelEmbed k p)) :=
    (hP1.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  have hQ1c : Continuous (fun p : StiefelV2 k => Q1 (fkmStiefelEmbed k p)) :=
    (hQ1.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  have hP2c : Continuous (fun p : StiefelV2 k => P2 (fkmStiefelEmbed k p)) :=
    (hP2.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  have hQ2c : Continuous (fun p : StiefelV2 k => Q2 (fkmStiefelEmbed k p)) :=
    (hQ2.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  have hL2_split :
      (stiefelV2Integral k).eval
        (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2)
        (pcont_add (pcont_sq hAc) (pcont_sq hBc)) =
      (stiefelV2Integral k).eval
        (fun p => (P1 (fkmStiefelEmbed k p)) ^ 2 + (Q1 (fkmStiefelEmbed k p)) ^ 2)
        (pcont_add (pcont_sq hP1c) (pcont_sq hQ1c)) +
      (stiefelV2Integral k).eval
        (fun p => (P2 (fkmStiefelEmbed k p)) ^ 2 + (Q2 (fkmStiefelEmbed k p)) ^ 2)
        (pcont_add (pcont_sq hP2c) (pcont_sq hQ2c)) := by
    have hc_ab := pcont_add (pcont_sq hAc) (pcont_sq hBc)
    have hc_a1b1 := pcont_add (pcont_sq hA₁c) (pcont_sq hB₁c)
    have hc_1 := pcont_add (pcont_sq hP1c) (pcont_sq hQ1c)
    have hc_2 := pcont_add (pcont_sq hP2c) (pcont_sq hQ2c)
    have hfl : (stiefelV2Integral k).eval
        (fun p => (A₁ (fkmStiefelEmbed k p)) ^ 2 + (B₁ (fkmStiefelEmbed k p)) ^ 2) hc_a1b1 =
      (stiefelV2Integral k).eval
        (fun p => (A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2) hc_ab := by
      refine ((stiefelV2Integral k).eval_congr _ (hc_ab.comp (continuous_stiefelFlip1 k))
        (fun p => by dsimp [A₁, B₁]; rw [fkmBlockFlip1_embed])).trans
        (stiefelV2Integral_flip1_inv hk _ hc_ab)
    have hpar := (stiefelV2Integral k).eval_congr (pcont_add hc_ab hc_a1b1)
      (pcont_const_mul 2 (pcont_add hc_1 hc_2))
      (fun p => by dsimp [P1, Q1, P2, Q2]; ring)
    rw [(stiefelV2Integral k).eval_add _ _ hc_ab hc_a1b1,
      (stiefelV2Integral k).eval_smul 2 _ (pcont_add hc_1 hc_2),
      (stiefelV2Integral k).eval_add _ _ hc_1 hc_2, hfl] at hpar
    linarith
  have hE1_split :
      (stiefelV2Integral k).eval (fkmModePosDensity k 1 A B dA dB)
        (continuous_fkmModePosDensity 1 hU hsub hA hB) =
      (stiefelV2Integral k).eval (fkmModePosDensity k 1 P1 Q1 dP1 dQ1)
        (continuous_fkmModePosDensity 1 hU₁ hsub₁ hP1 hQ1) +
      (stiefelV2Integral k).eval (fkmModePosDensity k 1 P2 Q2 dP2 dQ2)
        (continuous_fkmModePosDensity 1 hU₁ hsub₁ hP2 hQ2) := by
    let nA₁ : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (-1 : ℝ) * A₁ y
    let dnA₁ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ := fun y a => (-1 : ℝ) * dA₁ y a
    have hnA₁ : HasContPartialsOn U₁ nA₁ dnA₁ := hA₁_U₁.const_mul (-1)
    have hcE := continuous_fkmModePosDensity 1 hU hsub hA hB
    have hcEn := continuous_fkmModePosDensity 1 hU₁ hsub₁ hnA₁ hB₁_U₁
    have hcE1 := continuous_fkmModePosDensity 1 hU₁ hsub₁ hP1 hQ1
    have hcE2 := continuous_fkmModePosDensity 1 hU₁ hsub₁ hP2 hQ2
    have hfl_E1 :
        (stiefelV2Integral k).eval (fkmModePosDensity k 1 nA₁ B₁ dnA₁ dB₁) hcEn =
        (stiefelV2Integral k).eval (fkmModePosDensity k 1 A B dA dB) hcE := by
      refine ((stiefelV2Integral k).eval_congr _ (hcE.comp (continuous_stiefelFlip1 k))
        (fun p => ?_)).trans (stiefelV2Integral_flip1_inv hk _ hcE)
      obtain ⟨hrA, hd1A, hd2A⟩ := stiefelOps_comp_fkmBlockFlip1 dA p
      obtain ⟨hrB, hd1B, hd2B⟩ := stiefelOps_comp_fkmBlockFlip1 dB p
      have hln := stiefelOps_linear (-1) 0 dA₁ dA₁ p
      have hdn_eq : dnA₁ = fun y c => (-1 : ℝ) * dA₁ y c + (0 : ℝ) * dA₁ y c := by
        funext y c; dsimp [dnA₁]; ring
      unfold fkmModePosDensity vecNormSq
      dsimp [nA₁, A₁, B₁]
      rw [fkmBlockFlip1_embed, hdn_eq, hln.1, hrA, hrB]
      simp_rw [hln.2.1, hln.2.2]
      have h1 : ∀ i, (-1 * stiefelD1 dA₁ p i + 0 * stiefelD1 dA₁ p i) ^ 2 =
          (stiefelD1 dA (stiefelFlip1 p) i) ^ 2 := fun i => by
        have := congrFun hd1A i; rw [this]; ring
      have h2 : ∀ i, (-1 * stiefelD2 dA₁ p i + 0 * stiefelD2 dA₁ p i) ^ 2 =
          (stiefelD2 dA (stiefelFlip1 p) i) ^ 2 := fun i => by
        have := congrFun hd2A i; rw [this]; ring
      have h3 : ∀ i, (stiefelD1 dB₁ p i) ^ 2 = (stiefelD1 dB (stiefelFlip1 p) i) ^ 2 := fun i => by
        rw [congrFun hd1B i, neg_sq]
      have h4 : ∀ i, (stiefelD2 dB₁ p i) ^ 2 = (stiefelD2 dB (stiefelFlip1 p) i) ^ 2 := fun i => by
        rw [congrFun hd2B i]
      simp_rw [h1, h2, h3, h4]
      ring
    have hpar_pt : ∀ p : StiefelV2 k,
        fkmModePosDensity k 1 A B dA dB p + fkmModePosDensity k 1 nA₁ B₁ dnA₁ dB₁ p =
          2 * (fkmModePosDensity k 1 P1 Q1 dP1 dQ1 p + fkmModePosDensity k 1 P2 Q2 dP2 dQ2 p) := by
      intro p
      have hlP1 := stiefelOps_linear (1 / 2) (-1 / 2) dA dA₁ p
      have hlP2 := stiefelOps_linear (1 / 2) (1 / 2) dA dA₁ p
      have hlQ1 := stiefelOps_linear (1 / 2) (1 / 2) dB dB₁ p
      have hlQ2 := stiefelOps_linear (1 / 2) (-1 / 2) dB dB₁ p
      have hln := stiefelOps_linear (-1) 0 dA₁ dA₁ p
      have heqP1 : dP1 = fun y c => (1 / 2 : ℝ) * dA y c + (-1 / 2 : ℝ) * dA₁ y c := by
        funext y c; dsimp [dP1]; ring
      have heqP2 : dP2 = fun y c => (1 / 2 : ℝ) * dA y c + (1 / 2 : ℝ) * dA₁ y c := by
        funext y c; dsimp [dP2]; ring
      have heqQ1 : dQ1 = fun y c => (1 / 2 : ℝ) * dB y c + (1 / 2 : ℝ) * dB₁ y c := by
        funext y c; dsimp [dQ1]; ring
      have heqQ2 : dQ2 = fun y c => (1 / 2 : ℝ) * dB y c + (-1 / 2 : ℝ) * dB₁ y c := by
        funext y c; dsimp [dQ2]; ring
      have heqn : dnA₁ = fun y c => (-1 : ℝ) * dA₁ y c + (0 : ℝ) * dA₁ y c := by
        funext y c; dsimp [dnA₁]; ring
      unfold fkmModePosDensity vecNormSq
      dsimp [nA₁, P1, Q1, P2, Q2]
      rw [heqP1, heqP2, heqQ1, heqQ2, heqn, hlP1.1, hlP2.1, hlQ1.1, hlQ2.1, hln.1]
      simp_rw [hlP1.2.1, hlP1.2.2, hlP2.2.1, hlP2.2.2, hlQ1.2.1, hlQ1.2.2, hlQ2.2.1, hlQ2.2.2,
        hln.2.1, hln.2.2]
      have hs1 :
          ((∑ i : Fin (k + 2), (stiefelD1 dA p i) ^ 2) + (∑ i : Fin (k + 2), (stiefelD1 dB p i) ^ 2)) +
            ((∑ i : Fin (k + 2), (-1 * stiefelD1 dA₁ p i + 0 * stiefelD1 dA₁ p i) ^ 2) +
             (∑ i : Fin (k + 2), (stiefelD1 dB₁ p i) ^ 2)) =
          2 * (((∑ i : Fin (k + 2), (1 / 2 * stiefelD1 dA p i + (-1 / 2) * stiefelD1 dA₁ p i) ^ 2) +
                (∑ i : Fin (k + 2), (1 / 2 * stiefelD1 dB p i + 1 / 2 * stiefelD1 dB₁ p i) ^ 2)) +
               ((∑ i : Fin (k + 2), (1 / 2 * stiefelD1 dA p i + 1 / 2 * stiefelD1 dA₁ p i) ^ 2) +
                (∑ i : Fin (k + 2), (1 / 2 * stiefelD1 dB p i + (-1 / 2) * stiefelD1 dB₁ p i) ^ 2))) := by
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hs2 :
          ((∑ i : Fin (k + 2), (stiefelD2 dA p i) ^ 2) + (∑ i : Fin (k + 2), (stiefelD2 dB p i) ^ 2)) +
            ((∑ i : Fin (k + 2), (-1 * stiefelD2 dA₁ p i + 0 * stiefelD2 dA₁ p i) ^ 2) +
             (∑ i : Fin (k + 2), (stiefelD2 dB₁ p i) ^ 2)) =
          2 * (((∑ i : Fin (k + 2), (1 / 2 * stiefelD2 dA p i + (-1 / 2) * stiefelD2 dA₁ p i) ^ 2) +
                (∑ i : Fin (k + 2), (1 / 2 * stiefelD2 dB p i + 1 / 2 * stiefelD2 dB₁ p i) ^ 2)) +
               ((∑ i : Fin (k + 2), (1 / 2 * stiefelD2 dA p i + 1 / 2 * stiefelD2 dA₁ p i) ^ 2) +
                (∑ i : Fin (k + 2), (1 / 2 * stiefelD2 dB p i + (-1 / 2) * stiefelD2 dB₁ p i) ^ 2))) := by
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hs0 :
          (1 ^ 2 * ((k : ℝ) + 1) * ((A (fkmStiefelEmbed k p)) ^ 2 + (B (fkmStiefelEmbed k p)) ^ 2) +
            ((k : ℝ) + 1) * ((stiefelRotGrad dA p) ^ 2 + (stiefelRotGrad dB p) ^ 2) +
            2 * 1 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) *
              (B (fkmStiefelEmbed k p) * stiefelRotGrad dA p -
                A (fkmStiefelEmbed k p) * stiefelRotGrad dB p)) +
          (1 ^ 2 * ((k : ℝ) + 1) * (((-1) * A₁ (fkmStiefelEmbed k p)) ^ 2 + (B₁ (fkmStiefelEmbed k p)) ^ 2) +
            ((k : ℝ) + 1) * (((-1) * stiefelRotGrad dA₁ p + 0 * stiefelRotGrad dA₁ p) ^ 2 +
              (stiefelRotGrad dB₁ p) ^ 2) +
            2 * 1 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) *
              (B₁ (fkmStiefelEmbed k p) * ((-1) * stiefelRotGrad dA₁ p + 0 * stiefelRotGrad dA₁ p) -
                (-1) * A₁ (fkmStiefelEmbed k p) * stiefelRotGrad dB₁ p)) =
          2 * ((1 ^ 2 * ((k : ℝ) + 1) *
                ((1 / 2 * (A (fkmStiefelEmbed k p) - A₁ (fkmStiefelEmbed k p))) ^ 2 +
                 (1 / 2 * (B (fkmStiefelEmbed k p) + B₁ (fkmStiefelEmbed k p))) ^ 2) +
              ((k : ℝ) + 1) *
                ((1 / 2 * stiefelRotGrad dA p + (-1 / 2) * stiefelRotGrad dA₁ p) ^ 2 +
                 (1 / 2 * stiefelRotGrad dB p + 1 / 2 * stiefelRotGrad dB₁ p) ^ 2) +
              2 * 1 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) *
                (1 / 2 * (B (fkmStiefelEmbed k p) + B₁ (fkmStiefelEmbed k p)) *
                  (1 / 2 * stiefelRotGrad dA p + (-1 / 2) * stiefelRotGrad dA₁ p) -
                 1 / 2 * (A (fkmStiefelEmbed k p) - A₁ (fkmStiefelEmbed k p)) *
                  (1 / 2 * stiefelRotGrad dB p + 1 / 2 * stiefelRotGrad dB₁ p))) +
            (1 ^ 2 * ((k : ℝ) + 1) *
                ((1 / 2 * (A (fkmStiefelEmbed k p) + A₁ (fkmStiefelEmbed k p))) ^ 2 +
                 (1 / 2 * (B (fkmStiefelEmbed k p) - B₁ (fkmStiefelEmbed k p))) ^ 2) +
              ((k : ℝ) + 1) *
                ((1 / 2 * stiefelRotGrad dA p + 1 / 2 * stiefelRotGrad dA₁ p) ^ 2 +
                 (1 / 2 * stiefelRotGrad dB p + (-1 / 2) * stiefelRotGrad dB₁ p) ^ 2) +
              2 * 1 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) *
                (1 / 2 * (B (fkmStiefelEmbed k p) - B₁ (fkmStiefelEmbed k p)) *
                  (1 / 2 * stiefelRotGrad dA p + 1 / 2 * stiefelRotGrad dA₁ p) -
                 1 / 2 * (A (fkmStiefelEmbed k p) + A₁ (fkmStiefelEmbed k p)) *
                  (1 / 2 * stiefelRotGrad dB p + (-1 / 2) * stiefelRotGrad dB₁ p)))) := by ring
      linear_combination hs0 + fkmC1 k * hs1 + fkmC2 k * hs2
    have hpar := (stiefelV2Integral k).eval_congr (pcont_add hcE hcEn)
      (pcont_const_mul 2 (pcont_add hcE1 hcE2)) hpar_pt
    rw [(stiefelV2Integral k).eval_add _ _ hcE hcEn,
      (stiefelV2Integral k).eval_smul 2 _ (pcont_add hcE1 hcE2),
      (stiefelV2Integral k).eval_add _ _ hcE1 hcE2, hfl_E1] at hpar
    linarith
  have hA_flip2_eq : ∀ p : StiefelV2 k,
      A (fkmStiefelEmbed k (stiefelFlip2 p)) = -A (fkmStiefelEmbed k (stiefelFlip1 p)) := by
    intro p
    have h1 := hantiA (stiefelFlip1 p)
    rw [stiefelRot_pi_eq_flip1_flip2, stiefelFlip1_flip2_comm, stiefelFlip1_invol] at h1
    exact h1
  have hB_flip2_eq : ∀ p : StiefelV2 k,
      B (fkmStiefelEmbed k (stiefelFlip2 p)) = -B (fkmStiefelEmbed k (stiefelFlip1 p)) := by
    intro p
    have h1 := hantiB (stiefelFlip1 p)
    rw [stiefelRot_pi_eq_flip1_flip2, stiefelFlip1_flip2_comm, stiefelFlip1_invol] at h1
    exact h1
  have hP1_flip1 : ∀ p, P1 (fkmStiefelEmbed k (stiefelFlip1 p)) = -P1 (fkmStiefelEmbed k p) := by
    intro p; dsimp [P1, A₁]; rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, stiefelFlip1_invol]; ring
  have hP1_flip2 : ∀ p, P1 (fkmStiefelEmbed k (stiefelFlip2 p)) = P1 (fkmStiefelEmbed k p) := by
    intro p; dsimp [P1, A₁]
    rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, hA_flip2_eq p, ← stiefelRot_pi_eq_flip1_flip2, hantiA p]; ring
  have hQ1_flip1 : ∀ p, Q1 (fkmStiefelEmbed k (stiefelFlip1 p)) = Q1 (fkmStiefelEmbed k p) := by
    intro p; dsimp [Q1, B₁]; rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, stiefelFlip1_invol]; ring
  have hQ1_flip2 : ∀ p, Q1 (fkmStiefelEmbed k (stiefelFlip2 p)) = -Q1 (fkmStiefelEmbed k p) := by
    intro p; dsimp [Q1, B₁]
    rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, hB_flip2_eq p, ← stiefelRot_pi_eq_flip1_flip2, hantiB p]; ring
  have hP2_flip1 : ∀ p, P2 (fkmStiefelEmbed k (stiefelFlip1 p)) = P2 (fkmStiefelEmbed k p) := by
    intro p; dsimp [P2, A₁]; rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, stiefelFlip1_invol]; ring
  have hP2_flip2 : ∀ p, P2 (fkmStiefelEmbed k (stiefelFlip2 p)) = -P2 (fkmStiefelEmbed k p) := by
    intro p; dsimp [P2, A₁]
    rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, hA_flip2_eq p, ← stiefelRot_pi_eq_flip1_flip2, hantiA p]; ring
  have hQ2_flip1 : ∀ p, Q2 (fkmStiefelEmbed k (stiefelFlip1 p)) = -Q2 (fkmStiefelEmbed k p) := by
    intro p; dsimp [Q2, B₁]; rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, stiefelFlip1_invol]; ring
  have hQ2_flip2 : ∀ p, Q2 (fkmStiefelEmbed k (stiefelFlip2 p)) = Q2 (fkmStiefelEmbed k p) := by
    intro p; dsimp [Q2, B₁]
    rw [fkmBlockFlip1_embed, fkmBlockFlip1_embed, hB_flip2_eq p, ← stiefelRot_pi_eq_flip1_flip2, hantiB p]; ring
  have horth_S1 : ∀ i : Fin (k + 2),
      fkmR1 k * (stiefelV2Integral k).eval (fun p => p.1.1 i * P1 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hP1c) -
      fkmR2 k * (stiefelV2Integral k).eval (fun p => p.1.2 i * Q1 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hQ1c) = 0 := by
    intro i
    have hP2_zero : (stiefelV2Integral k).eval (fun p => p.1.1 i * P2 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hP2c) = 0 :=
      (stiefelV2Integral k).eval_eq_zero_of_invol_odd (continuous_stiefelFlip1 k)
        (stiefelV2Integral_flip1_inv hk) _
        (fun p => by change (-p.1.1 i) * P2 (fkmStiefelEmbed k (stiefelFlip1 p)) = _; rw [hP2_flip1]; ring)
    have hQ2_zero : (stiefelV2Integral k).eval (fun p => p.1.2 i * Q2 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hQ2c) = 0 :=
      (stiefelV2Integral k).eval_eq_zero_of_invol_odd (continuous_stiefelFlip2 k)
        (stiefelV2Integral_flip2_inv hk) _
        (fun p => by change (-p.1.2 i) * Q2 (fkmStiefelEmbed k (stiefelFlip2 p)) = _; rw [hQ2_flip2]; ring)
    have hA_eq : (stiefelV2Integral k).eval (fun p => p.1.1 i * A (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hAc) =
      (stiefelV2Integral k).eval (fun p => p.1.1 i * P1 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hP1c) := by
      have h1 : (stiefelV2Integral k).eval (fun p => p.1.1 i * A (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hAc) =
        (stiefelV2Integral k).eval (fun p => p.1.1 i * P1 (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hP1c) +
        (stiefelV2Integral k).eval (fun p => p.1.1 i * P2 (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hP2c) := by
        rw [← (stiefelV2Integral k).eval_add _ _
          (pcont_mul (continuous_stiefel_e1Coord k i) hP1c)
          (pcont_mul (continuous_stiefel_e1Coord k i) hP2c)]
        exact (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [P1, P2]; ring)
      linarith
    have hB_eq : (stiefelV2Integral k).eval (fun p => p.1.2 i * B (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hBc) =
      (stiefelV2Integral k).eval (fun p => p.1.2 i * Q1 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hQ1c) := by
      have h1 : (stiefelV2Integral k).eval (fun p => p.1.2 i * B (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hBc) =
        (stiefelV2Integral k).eval (fun p => p.1.2 i * Q1 (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hQ1c) +
        (stiefelV2Integral k).eval (fun p => p.1.2 i * Q2 (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hQ2c) := by
        rw [← (stiefelV2Integral k).eval_add _ _
          (pcont_mul (continuous_stiefel_e2Coord k i) hQ1c)
          (pcont_mul (continuous_stiefel_e2Coord k i) hQ2c)]
        exact (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [Q1, Q2]; ring)
      linarith
    rw [← hA_eq, ← hB_eq]; exact horth_L i
  have hS1_bound := fkm_mode_one_sector1_lower hk hU₁ hsub₁ hP1 hQ1
    hP1_flip1 hP1_flip2 hQ1_flip1 hQ1_flip2 horth_S1
  dsimp only at hS1_bound
  let nP2 : (Fin (2 * k + 4) → ℝ) → ℝ := fun y => (-1 : ℝ) * P2 y
  let dnP2 : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ := fun y a => (-1 : ℝ) * dP2 y a
  have hnP2 : HasContPartialsOn U₁ nP2 dnP2 := hP2.const_mul (-1)
  have hnP2c : Continuous (fun p : StiefelV2 k => nP2 (fkmStiefelEmbed k p)) :=
    (hnP2.continuousOn_of_isOpen hU₁).comp_continuous (continuous_fkmStiefelEmbed k) hsub₁
  have hnP2_flip1 : ∀ p, nP2 (fkmStiefelEmbed k (stiefelFlip1 p)) = nP2 (fkmStiefelEmbed k p) := by
    intro p; dsimp [nP2]; rw [hP2_flip1]
  have hnP2_flip2 : ∀ p, nP2 (fkmStiefelEmbed k (stiefelFlip2 p)) = -nP2 (fkmStiefelEmbed k p) := by
    intro p; dsimp [nP2]; rw [hP2_flip2]; ring
  have horth_S2 : ∀ i : Fin (k + 2),
      fkmR1 k * (stiefelV2Integral k).eval (fun p => p.1.1 i * Q2 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hQ2c) -
      fkmR2 k * (stiefelV2Integral k).eval (fun p => p.1.2 i * nP2 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hnP2c) = 0 := by
    intro i
    have hP1_zero : (stiefelV2Integral k).eval (fun p => p.1.2 i * P1 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hP1c) = 0 :=
      (stiefelV2Integral k).eval_eq_zero_of_invol_odd (continuous_stiefelFlip2 k)
        (stiefelV2Integral_flip2_inv hk) _
        (fun p => by change (-p.1.2 i) * P1 (fkmStiefelEmbed k (stiefelFlip2 p)) = _; rw [hP1_flip2]; ring)
    have hQ1_zero : (stiefelV2Integral k).eval (fun p => p.1.1 i * Q1 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hQ1c) = 0 :=
      (stiefelV2Integral k).eval_eq_zero_of_invol_odd (continuous_stiefelFlip1 k)
        (stiefelV2Integral_flip1_inv hk) _
        (fun p => by change (-p.1.1 i) * Q1 (fkmStiefelEmbed k (stiefelFlip1 p)) = _; rw [hQ1_flip1]; ring)
    have hA_eq : (stiefelV2Integral k).eval (fun p => p.1.2 i * A (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hAc) =
      -(stiefelV2Integral k).eval (fun p => p.1.2 i * nP2 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hnP2c) := by
      have h1 : (stiefelV2Integral k).eval (fun p => p.1.2 i * A (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hAc) =
        (stiefelV2Integral k).eval (fun p => p.1.2 i * P1 (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hP1c) -
        (stiefelV2Integral k).eval (fun p => p.1.2 i * nP2 (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e2Coord k i) hnP2c) := by
        rw [← (stiefelV2Integral k).eval_sub _ _
          (pcont_mul (continuous_stiefel_e2Coord k i) hP1c)
          (pcont_mul (continuous_stiefel_e2Coord k i) hnP2c)]
        exact (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [P1, P2, nP2]; ring)
      linarith
    have hB_eq : (stiefelV2Integral k).eval (fun p => p.1.1 i * B (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hBc) =
      (stiefelV2Integral k).eval (fun p => p.1.1 i * Q2 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hQ2c) := by
      have h1 : (stiefelV2Integral k).eval (fun p => p.1.1 i * B (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hBc) =
        (stiefelV2Integral k).eval (fun p => p.1.1 i * Q1 (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hQ1c) +
        (stiefelV2Integral k).eval (fun p => p.1.1 i * Q2 (fkmStiefelEmbed k p))
          (pcont_mul (continuous_stiefel_e1Coord k i) hQ2c) := by
        rw [← (stiefelV2Integral k).eval_add _ _
          (pcont_mul (continuous_stiefel_e1Coord k i) hQ1c)
          (pcont_mul (continuous_stiefel_e1Coord k i) hQ2c)]
        exact (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [Q1, Q2]; ring)
      linarith
    have hr := horth_R i
    rw [hA_eq, hB_eq] at hr
    linarith
  have hS2_raw := fkm_mode_one_sector1_lower hk hU₁ hsub₁ hQ2 hnP2
    hQ2_flip1 hQ2_flip2 hnP2_flip1 hnP2_flip2 horth_S2
  dsimp only at hS2_raw
  have hS2_L2 :
      (stiefelV2Integral k).eval
        (fun p => (Q2 (fkmStiefelEmbed k p)) ^ 2 + (nP2 (fkmStiefelEmbed k p)) ^ 2)
        (pcont_add (pcont_sq hQ2c) (pcont_sq hnP2c)) =
      (stiefelV2Integral k).eval
        (fun p => (P2 (fkmStiefelEmbed k p)) ^ 2 + (Q2 (fkmStiefelEmbed k p)) ^ 2)
        (pcont_add (pcont_sq hP2c) (pcont_sq hQ2c)) :=
    (stiefelV2Integral k).eval_congr _ _ (fun p => by dsimp [nP2]; ring)
  have hS2_E1 :
      (stiefelV2Integral k).eval (fkmModePosDensity k 1 Q2 nP2 dQ2 dnP2)
        (continuous_fkmModePosDensity 1 hU₁ hsub₁ hQ2 hnP2) =
      (stiefelV2Integral k).eval (fkmModePosDensity k 1 P2 Q2 dP2 dQ2)
        (continuous_fkmModePosDensity 1 hU₁ hsub₁ hP2 hQ2) := by
    refine (stiefelV2Integral k).eval_congr _ _ (fun p => ?_)
    have hln := stiefelOps_linear (-1) 0 dP2 dP2 p
    have heqn : dnP2 = fun y c => (-1 : ℝ) * dP2 y c + (0 : ℝ) * dP2 y c := by
      funext y c; dsimp [dnP2]; ring
    unfold fkmModePosDensity vecNormSq
    dsimp [nP2]
    rw [heqn, hln.1]
    simp_rw [hln.2.1, hln.2.2]
    have h1 : (∑ i : Fin (k + 2), ((stiefelD1 dQ2 p i) ^ 2 + (-1 * stiefelD1 dP2 p i + 0 * stiefelD1 dP2 p i) ^ 2)) =
        (∑ i : Fin (k + 2), ((stiefelD1 dP2 p i) ^ 2 + (stiefelD1 dQ2 p i) ^ 2)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    have h2 : (∑ i : Fin (k + 2), ((stiefelD2 dQ2 p i) ^ 2 + (-1 * stiefelD2 dP2 p i + 0 * stiefelD2 dP2 p i) ^ 2)) =
        (∑ i : Fin (k + 2), ((stiefelD2 dP2 p i) ^ 2 + (stiefelD2 dQ2 p i) ^ 2)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    simp only [← Finset.sum_add_distrib]
    rw [h1, h2]; ring
  rw [hS2_L2, hS2_E1] at hS2_raw
  rw [hL2_split, hE1_split]
  linarith [hS1_bound, hS2_raw]

/-! ## Section 4: First Eigenspace Rigidity, Second Distinct Eigenvalue `4(k + 1) = 2n`, and Spectral Gap -/

lemma pcont_carrier_coord {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) (a : Fin (m + 2)) :
    Continuous (fun p : S.carrier => p.1 a) :=
  (continuous_apply a).comp (continuous_subtype_val : Continuous (fun p : S.carrier => p.1))

lemma pcont_carrier_val {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (f : TwiceDiffAmbientFunction (m + 2)) :
    Continuous (fun p : S.carrier => f.val p.1) :=
  f.continuous_val.comp (continuous_subtype_val : Continuous (fun p : S.carrier => p.1))

private lemma s4_hd_add {f g : ℝ → ℝ} {f' g' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t => f t + g t) (f' + g') t₀ :=
  hf.add hg

private lemma s4_hd_mul {f g : ℝ → ℝ} {f' g' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t => f t * g t) (f' * g t₀ + f t₀ * g') t₀ :=
  hf.mul hg

private lemma s4_hd_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ → ℝ} {F' : ι → ℝ} {t₀ : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (F i) (F' i) t₀) :
    HasDerivAt (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, F' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (hasDerivAt_const t₀ (0 : ℝ))
  | @insert a s' ha ih =>
      have h1 := h a (Finset.mem_insert_self a s')
      have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert ha] using s4_hd_add h1 h2

/-- Ambient linear coordinate combination `x ↦ ∑_a c_a x_a` on `ℝ^d` as a `TwiceDiffAmbientFunction d`. -/
def ambientLinearFunction {d : ℕ} (c : Fin d → ℝ) : TwiceDiffAmbientFunction d where
  val := fun x => ∑ a : Fin d, c a * x a
  grad := fun _ a => c a
  hess := fun _ _ _ => 0
  grad_continuous := continuous_const
  hess_continuous := continuous_const
  hess_symm := fun _ _ _ => rfl
  hasDerivAt_val := fun x v => by
    have hterm : ∀ a : Fin d, HasDerivAt (fun t : ℝ => c a * (x a + t * v a)) (c a * v a) 0 := by
      intro a
      have hlin : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0 :=
        (s4_hd_add (hasDerivAt_const (0 : ℝ) (x a))
          (s4_hd_mul (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (v a)))).congr_deriv (by ring)
      exact (s4_hd_mul (hasDerivAt_const (0 : ℝ) (c a)) hlin).congr_deriv (by ring)
    exact s4_hd_finset_sum Finset.univ (fun a _ => hterm a)
  hasDerivAt_grad := fun _ _ a => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) (c a)

lemma minimalSurfaceLaplaceBeltrami_sub {m : ℕ}
    (Phi f g : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) :
    minimalSurfaceLaplaceBeltrami Phi (TwiceDiffAmbientFunction.sub f g) x =
      minimalSurfaceLaplaceBeltrami Phi f x - minimalSurfaceLaplaceBeltrami Phi g x := by
  unfold minimalSurfaceLaplaceBeltrami TwiceDiffAmbientFunction.sub
  dsimp only
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Every ambient linear combination `∑_a c_a x_a` satisfies `Δ_Σ L + m L = 0` identically. -/
lemma takahashi_linear_eigenvalue_identity {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (c : Fin (m + 2) → ℝ) (x : Fin (m + 2) → ℝ) :
    minimalSurfaceLaplaceBeltrami Phi (ambientLinearFunction c) x +
      (m : ℝ) * (ambientLinearFunction c).val x = 0 := by
  unfold minimalSurfaceLaplaceBeltrami ambientLinearFunction
  dsimp only
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, zero_sub]
  ring

/-- Green-identity orthogonality and Dirichlet-energy identities for any `C²` eigenfunction
`Δ_S f + lam f = 0` on `S : EmbeddedMinimalSphereHypersurface m`. -/
lemma minimalSurface_eigenfunction_green_props {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (f : TwiceDiffAmbientFunction (m + 2)) (lam : ℝ)
    (heig : ∀ p : S.carrier, minimalSurfaceLaplaceBeltrami S.Phi f p.1 + lam * f.val p.1 = 0) :
    let hfCont : ContinuousOn f.val (regularOpenSet S.Phi) := f.continuous_val.continuousOn
    let hfp : HasContPartialsOn (regularOpenSet S.Phi) f.val f.grad :=
      twiceDiff_val_hasContPartialsOn f (regularOpenSet S.Phi)
    let hfc : Continuous (fun p : S.carrier => f.val p.1) :=
      continuous_on_carrier_of_regularOpenSet S hfCont
    (lam * (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => f.val p.1) hfc = 0) ∧
    (∀ a : Fin (m + 2),
      (lam - (m : ℝ)) *
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => p.1 a * f.val p.1)
          (pcont_mul (pcont_carrier_coord S a) hfc) = 0) ∧
    ((minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier =>
        vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi p.1 i j * f.grad p.1 j))
      (continuous_tangentialGradNormSq_on_carrier S hfp) =
      lam * (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier => (f.val p.1) ^ 2) (pcont_sq hfc)) := by
  intro hfCont hfp hfc
  have hlb_eq : ∀ p : S.carrier, minimalSurfaceLaplaceBeltrami S.Phi f p.1 = -lam * f.val p.1 :=
    fun p => by linarith [heig p]
  have hg_cont : ∀ (q : TwiceDiffAmbientFunction (m + 2)) (i : Fin (m + 2)),
      Continuous (fun p : S.carrier => tangentialGradVec S.Phi q p.1 i) :=
    fun q i => continuous_on_carrier_of_regularOpenSet S
      (tangentialGradVec_hasContPartialsOn S.Phi q i).1
  refine ⟨?_, ?_, ?_⟩
  · -- `lam * ∫_S f = 0` via Green's first identity against `1`:
    have hgr := minimalSurface_green_first_identity S (ambientConstOneFunction (m + 2)) f
    dsimp only at hgr
    have hc1 := continuous_finsetSum Finset.univ
      (fun i _ => pcont_mul (hg_cont (ambientConstOneFunction (m + 2)) i) (hg_cont f i))
    have hc2 : Continuous (fun p : S.carrier =>
        (ambientConstOneFunction (m + 2)).val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1) :=
      pcont_mul (pcont_carrier_val S (ambientConstOneFunction (m + 2)))
        (continuous_laplaceBeltrami_on_carrier S f)
    have h1 : (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier =>
          ∑ i : Fin (m + 2),
            tangentialGradVec S.Phi (ambientConstOneFunction (m + 2)) p.1 i *
              tangentialGradVec S.Phi f p.1 i) hc1 = 0 :=
      ((minimalSurfaceRiemannianIntegral S).eval_congr hc1 (pcont_const 0) (fun p => by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hz : tangentialGradVec S.Phi (ambientConstOneFunction (m + 2)) p.1 i = 0 := by
          unfold tangentialGradVec ambientConstOneFunction; simp
        rw [hz, zero_mul])).trans (minimalSurfaceRiemannianIntegral S).map_zero
    have h2 : (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier =>
          (ambientConstOneFunction (m + 2)).val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1) hc2 =
        -lam * (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => f.val p.1) hfc := by
      refine ((minimalSurfaceRiemannianIntegral S).eval_congr hc2 (pcont_const_mul (-lam) hfc)
        (fun p => by change (1 : ℝ) * minimalSurfaceLaplaceBeltrami S.Phi f p.1 = -lam * f.val p.1; rw [hlb_eq p]; ring)).trans ?_
      exact (minimalSurfaceRiemannianIntegral S).eval_smul (-lam) _ hfc
    rw [h1, h2, zero_add] at hgr
    linarith
  · -- `(lam - m) * ∫_S x_a * f = 0` via symmetric Green's identity with `ambientCoordFunction a`:
    intro a
    let xa := ambientCoordFunction a
    have hxa_c := pcont_carrier_coord S a
    have hgr1 := minimalSurface_green_first_identity S xa f
    have hgr2 := minimalSurface_green_first_identity S f xa
    dsimp only at hgr1 hgr2
    have hcg12 := continuous_finsetSum Finset.univ (fun i _ => pcont_mul (hg_cont xa i) (hg_cont f i))
    have hcg21 := continuous_finsetSum Finset.univ (fun i _ => pcont_mul (hg_cont f i) (hg_cont xa i))
    have hgrad_symm :
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => ∑ i : Fin (m + 2), tangentialGradVec S.Phi xa p.1 i * tangentialGradVec S.Phi f p.1 i) hcg12 =
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => ∑ i : Fin (m + 2), tangentialGradVec S.Phi f p.1 i * tangentialGradVec S.Phi xa p.1 i) hcg21 :=
      (minimalSurfaceRiemannianIntegral S).eval_congr hcg12 hcg21
        (fun p => Finset.sum_congr rfl (fun i _ => mul_comm _ _))
    have hclb1 : Continuous (fun p : S.carrier => xa.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1) :=
      pcont_mul (pcont_carrier_val S xa) (continuous_laplaceBeltrami_on_carrier S f)
    have hclb2 : Continuous (fun p : S.carrier => f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi xa p.1) :=
      pcont_mul (pcont_carrier_val S f) (continuous_laplaceBeltrami_on_carrier S xa)
    have hxaf_c := pcont_mul hxa_c hfc
    have hlb1 :
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => xa.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1) hclb1 =
        -lam * (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => p.1 a * f.val p.1) hxaf_c := by
      refine ((minimalSurfaceRiemannianIntegral S).eval_congr hclb1 (pcont_const_mul (-lam) hxaf_c)
        (fun p => by
          have hv : xa.val p.1 = p.1 a := rfl
          change xa.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1 = -lam * (p.1 a * f.val p.1)
          rw [hv, hlb_eq p]; ring)).trans ?_
      exact (minimalSurfaceRiemannianIntegral S).eval_smul (-lam) _ hxaf_c
    have hlb2 :
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi xa p.1) hclb2 =
        -(m : ℝ) * (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => p.1 a * f.val p.1) hxaf_c := by
      refine ((minimalSurfaceRiemannianIntegral S).eval_congr hclb2 (pcont_const_mul (-(m : ℝ)) hxaf_c)
        (fun p => by
          have htak := takahashi_coordinate_eigenvalue_identity S.Phi a p.1
          have hv : (ambientCoordFunction a).val p.1 = p.1 a := rfl
          have hlbx : minimalSurfaceLaplaceBeltrami S.Phi xa p.1 = -(m : ℝ) * p.1 a := by
            dsimp [xa]; rw [hv] at htak; linarith
          change f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi xa p.1 = -(m : ℝ) * (p.1 a * f.val p.1)
          rw [hlbx]; ring)).trans ?_
      exact (minimalSurfaceRiemannianIntegral S).eval_smul (-(m : ℝ)) _ hxaf_c
    rw [hgrad_symm, hlb1] at hgr1
    rw [hlb2] at hgr2
    have hdiff :
        (-lam * (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => p.1 a * f.val p.1) hxaf_c) -
          (-(m : ℝ) * (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => p.1 a * f.val p.1) hxaf_c) = 0 := by
      linarith [hgr1, hgr2]
    linarith
  · -- `∫_S |∇_S f|² = lam * ∫_S f²` via Green's identity with `(f, f)`:
    have hgr := minimalSurface_green_first_identity S f f
    dsimp only at hgr
    have hcg := continuous_finsetSum Finset.univ (fun i _ => pcont_mul (hg_cont f i) (hg_cont f i))
    have hclb : Continuous (fun p : S.carrier => f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1) :=
      pcont_mul (pcont_carrier_val S f) (continuous_laplaceBeltrami_on_carrier S f)
    have h1 :
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => ∑ i : Fin (m + 2), tangentialGradVec S.Phi f p.1 i * tangentialGradVec S.Phi f p.1 i) hcg =
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier =>
            vecNormSq (fun i => ∑ j : Fin (m + 2), tangentialProjectorEntry S.Phi p.1 i j * f.grad p.1 j))
          (continuous_tangentialGradNormSq_on_carrier S hfp) :=
      (minimalSurfaceRiemannianIntegral S).eval_congr hcg
        (continuous_tangentialGradNormSq_on_carrier S hfp)
        (fun p => by unfold vecNormSq tangentialGradVec; exact Finset.sum_congr rfl (fun i _ => (sq _).symm))
    have h2 :
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1) hclb =
        -lam * (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => (f.val p.1) ^ 2) (pcont_sq hfc) := by
      refine ((minimalSurfaceRiemannianIntegral S).eval_congr hclb (pcont_const_mul (-lam) (pcont_sq hfc))
        (fun p => by rw [hlb_eq p]; ring)).trans ?_
      exact (minimalSurfaceRiemannianIntegral S).eval_smul (-lam) _ (pcont_sq hfc)
    rw [h1, h2] at hgr
    linarith

/-- Ambient coordinate orthogonality `∀ a, ∫_{M_{1,k}} x_a u(x) = 0` projects onto the `m = 1`
(`l = 0`) Stiefel Fourier mode conditions `horth_L` and `horth_R` of `fkm_mode_one_lower`. -/
lemma quarticFKM1k_coord_orth_to_mode_one {k : ℕ} (hk : 1 ≤ k)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hA0c : Continuous (fun p : StiefelV2 k => fkmCosModeAmb k u 0 (fkmStiefelEmbed k p)))
    (hB0c : Continuous (fun p : StiefelV2 k => fkmSinModeAmb k u 0 (fkmStiefelEmbed k p)))
    (horth : ∀ a : Fin (2 * k + 4),
      (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
        (fun x : (quarticFKM1k k hk).carrier => x.1 a * u x.1)
        (pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) a)
          (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) huCont)) = 0) :
    (∀ i : Fin (k + 2),
      fkmR1 k * (stiefelV2Integral k).eval
        (fun p => p.1.1 i * fkmCosModeAmb k u 0 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hA0c) -
      fkmR2 k * (stiefelV2Integral k).eval
        (fun p => p.1.2 i * fkmSinModeAmb k u 0 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hB0c) = 0) ∧
    (∀ i : Fin (k + 2),
      fkmR2 k * (stiefelV2Integral k).eval
        (fun p => p.1.2 i * fkmCosModeAmb k u 0 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e2Coord k i) hA0c) +
      fkmR1 k * (stiefelV2Integral k).eval
        (fun p => p.1.1 i * fkmSinModeAmb k u 0 (fkmStiefelEmbed k p))
        (pcont_mul (continuous_stiefel_e1Coord k i) hB0c) = 0) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hVM_pos : 0 < (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
      (fun _ => (1 : ℝ)) (pcont_const 1) :=
    minimalSurfaceRiemannianIntegral_vol_pos (quarticFKM1k k hk)
  have hu_carr : Continuous (fun x : (quarticFKM1k k hk).carrier => u x.1) :=
    continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) huCont
  have hu_param : ∀ p : StiefelV2 k, Continuous (fun φ : ℝ => u (quarticFKMParam k (φ, p))) :=
    fun p => hu_carr.comp ((continuous_quarticFKMCarrierParam k hk).comp
      (continuous_id.prodMk continuous_const))
  constructor
  · intro i
    let a := fkmLeftIdx k i
    have hf_c := pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) a) hu_carr
    have hprop := quarticFKM1k_integral_eq_stiefel hk
      (fun x : (quarticFKM1k k hk).carrier => x.1 a * u x.1) hf_c
    rw [horth a, mul_zero] at hprop
    have hc_cInt : Continuous (fun p : StiefelV2 k =>
        cInt 0 (2 * Real.pi) (fun φ =>
          (quarticFKMCarrierParam k hk (φ, p)).1 a * u (quarticFKMCarrierParam k hk (φ, p)).1)) :=
      cInt_continuous_param h2pi
        (F := fun q : ℝ × StiefelV2 k =>
          (quarticFKMCarrierParam k hk q).1 a * u (quarticFKMCarrierParam k hk q).1)
        (hf_c.comp (continuous_quarticFKMCarrierParam k hk))
    have hcL1 := pcont_const_mul (fkmR1 k) (pcont_mul (continuous_stiefel_e1Coord k i) hA0c)
    have hcL2 := pcont_const_mul (fkmR2 k) (pcont_mul (continuous_stiefel_e2Coord k i) hB0c)
    have hcL := pcont_const_mul Real.pi (pcont_sub hcL1 hcL2)
    have hrhs :
        (stiefelV2Integral k).eval
          (fun p => cInt 0 (2 * Real.pi) (fun φ =>
            (quarticFKMCarrierParam k hk (φ, p)).1 a * u (quarticFKMCarrierParam k hk (φ, p)).1))
          hc_cInt =
        Real.pi * (fkmR1 k * (stiefelV2Integral k).eval
            (fun p => p.1.1 i * fkmCosModeAmb k u 0 (fkmStiefelEmbed k p))
            (pcont_mul (continuous_stiefel_e1Coord k i) hA0c) -
          fkmR2 k * (stiefelV2Integral k).eval
            (fun p => p.1.2 i * fkmSinModeAmb k u 0 (fkmStiefelEmbed k p))
            (pcont_mul (continuous_stiefel_e2Coord k i) hB0c)) := by
      refine ((stiefelV2Integral k).eval_congr hc_cInt hcL (fun p => ?_)).trans ?_
      · have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            (quarticFKMCarrierParam k hk (φ, p)).1 a * u (quarticFKMCarrierParam k hk (φ, p)).1 =
              (fkmR1 k * p.1.1 i) * (u (quarticFKMParam k (φ, p)) * Real.cos (((0 + 1 : ℕ) : ℝ) * φ)) -
              (fkmR2 k * p.1.2 i) * (u (quarticFKMParam k (φ, p)) * Real.sin (((0 + 1 : ℕ) : ℝ) * φ)) := by
          intro φ _
          have hxa : (quarticFKMCarrierParam k hk (φ, p)).1 a =
              Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i := by
            change quarticFKMParam k (φ, p) (fkmLeftIdx k i) = _
            unfold quarticFKMParam
            exact fkmJoin_leftIdx k _ _ i
          change (quarticFKMCarrierParam k hk (φ, p)).1 a * u (quarticFKMParam k (φ, p)) = _
          rw [hxa]
          have h1 : (((0 + 1 : ℕ) : ℝ) * φ) = φ := by norm_num
          rw [h1]; ring
        have huc : Continuous (fun φ : ℝ => u (quarticFKMParam k (φ, p)) * Real.cos (((0 + 1 : ℕ) : ℝ) * φ)) :=
          pcont_mul (hu_param p) (Real.continuous_cos.comp (pcont_const_mul (((0 + 1 : ℕ) : ℝ)) continuous_id))
        have hus : Continuous (fun φ : ℝ => u (quarticFKMParam k (φ, p)) * Real.sin (((0 + 1 : ℕ) : ℝ) * φ)) :=
          pcont_mul (hu_param p) (Real.continuous_sin.comp (pcont_const_mul (((0 + 1 : ℕ) : ℝ)) continuous_id))
        rw [cInt_congr h2pi hpt,
          cInt_sub h2pi (pcont_const_mul _ huc).continuousOn (pcont_const_mul _ hus).continuousOn,
          cInt_const_mul h2pi (fkmR1 k * p.1.1 i) huc.continuousOn,
          cInt_const_mul h2pi (fkmR2 k * p.1.2 i) hus.continuousOn]
        unfold fkmCosModeAmb fkmSinModeAmb
        simp_rw [fkmParamAmbient_embed]
        field_simp [hpi_ne]
      · rw [(stiefelV2Integral k).eval_smul Real.pi _ (pcont_sub hcL1 hcL2),
          (stiefelV2Integral k).eval_sub _ _ hcL1 hcL2,
          (stiefelV2Integral k).eval_smul (fkmR1 k) _ (pcont_mul (continuous_stiefel_e1Coord k i) hA0c),
          (stiefelV2Integral k).eval_smul (fkmR2 k) _ (pcont_mul (continuous_stiefel_e2Coord k i) hB0c)]
    rw [hrhs] at hprop
    have h1 := (mul_eq_zero.mp hprop.symm).resolve_left (ne_of_gt hVM_pos)
    exact (mul_eq_zero.mp h1).resolve_left hpi_ne
  · intro i
    let a := fkmRightIdx k i
    have hf_c := pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) a) hu_carr
    have hprop := quarticFKM1k_integral_eq_stiefel hk
      (fun x : (quarticFKM1k k hk).carrier => x.1 a * u x.1) hf_c
    rw [horth a, mul_zero] at hprop
    have hc_cInt : Continuous (fun p : StiefelV2 k =>
        cInt 0 (2 * Real.pi) (fun φ =>
          (quarticFKMCarrierParam k hk (φ, p)).1 a * u (quarticFKMCarrierParam k hk (φ, p)).1)) :=
      cInt_continuous_param h2pi
        (F := fun q : ℝ × StiefelV2 k =>
          (quarticFKMCarrierParam k hk q).1 a * u (quarticFKMCarrierParam k hk q).1)
        (hf_c.comp (continuous_quarticFKMCarrierParam k hk))
    have hcR1 := pcont_const_mul (fkmR2 k) (pcont_mul (continuous_stiefel_e2Coord k i) hA0c)
    have hcR2 := pcont_const_mul (fkmR1 k) (pcont_mul (continuous_stiefel_e1Coord k i) hB0c)
    have hcR := pcont_const_mul Real.pi (pcont_add hcR1 hcR2)
    have hrhs :
        (stiefelV2Integral k).eval
          (fun p => cInt 0 (2 * Real.pi) (fun φ =>
            (quarticFKMCarrierParam k hk (φ, p)).1 a * u (quarticFKMCarrierParam k hk (φ, p)).1))
          hc_cInt =
        Real.pi * (fkmR2 k * (stiefelV2Integral k).eval
            (fun p => p.1.2 i * fkmCosModeAmb k u 0 (fkmStiefelEmbed k p))
            (pcont_mul (continuous_stiefel_e2Coord k i) hA0c) +
          fkmR1 k * (stiefelV2Integral k).eval
            (fun p => p.1.1 i * fkmSinModeAmb k u 0 (fkmStiefelEmbed k p))
            (pcont_mul (continuous_stiefel_e1Coord k i) hB0c)) := by
      refine ((stiefelV2Integral k).eval_congr hc_cInt hcR (fun p => ?_)).trans ?_
      · have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            (quarticFKMCarrierParam k hk (φ, p)).1 a * u (quarticFKMCarrierParam k hk (φ, p)).1 =
              (fkmR2 k * p.1.2 i) * (u (quarticFKMParam k (φ, p)) * Real.cos (((0 + 1 : ℕ) : ℝ) * φ)) +
              (fkmR1 k * p.1.1 i) * (u (quarticFKMParam k (φ, p)) * Real.sin (((0 + 1 : ℕ) : ℝ) * φ)) := by
          intro φ _
          have hxa : (quarticFKMCarrierParam k hk (φ, p)).1 a =
              Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i := by
            change quarticFKMParam k (φ, p) (fkmRightIdx k i) = _
            unfold quarticFKMParam
            exact fkmJoin_rightIdx k _ _ i
          change (quarticFKMCarrierParam k hk (φ, p)).1 a * u (quarticFKMParam k (φ, p)) = _
          rw [hxa]
          have h1 : (((0 + 1 : ℕ) : ℝ) * φ) = φ := by norm_num
          rw [h1]; ring
        have huc : Continuous (fun φ : ℝ => u (quarticFKMParam k (φ, p)) * Real.cos (((0 + 1 : ℕ) : ℝ) * φ)) :=
          pcont_mul (hu_param p) (Real.continuous_cos.comp (pcont_const_mul (((0 + 1 : ℕ) : ℝ)) continuous_id))
        have hus : Continuous (fun φ : ℝ => u (quarticFKMParam k (φ, p)) * Real.sin (((0 + 1 : ℕ) : ℝ) * φ)) :=
          pcont_mul (hu_param p) (Real.continuous_sin.comp (pcont_const_mul (((0 + 1 : ℕ) : ℝ)) continuous_id))
        rw [cInt_congr h2pi hpt,
          cInt_add h2pi (pcont_const_mul _ huc).continuousOn (pcont_const_mul _ hus).continuousOn,
          cInt_const_mul h2pi (fkmR2 k * p.1.2 i) huc.continuousOn,
          cInt_const_mul h2pi (fkmR1 k * p.1.1 i) hus.continuousOn]
        unfold fkmCosModeAmb fkmSinModeAmb
        simp_rw [fkmParamAmbient_embed]
        field_simp [hpi_ne]
      · rw [(stiefelV2Integral k).eval_smul Real.pi _ (pcont_add hcR1 hcR2),
          (stiefelV2Integral k).eval_add _ _ hcR1 hcR2,
          (stiefelV2Integral k).eval_smul (fkmR2 k) _ (pcont_mul (continuous_stiefel_e2Coord k i) hA0c),
          (stiefelV2Integral k).eval_smul (fkmR1 k) _ (pcont_mul (continuous_stiefel_e1Coord k i) hB0c)]
    rw [hrhs] at hprop
    have h1 := (mul_eq_zero.mp hprop.symm).resolve_left (ne_of_gt hVM_pos)
    exact (mul_eq_zero.mp h1).resolve_left hpi_ne

/-- **Unconditional Coordinate-Complement Rayleigh–Ritz Lower Bound (`4(k + 1) ∫ u² ≤ ∫ |∇ u|²`)**:
For every `k ≥ 1` and every `C¹` trial function `u` on `regularOpenSet (quarticFKMPhi k)` satisfying
`∫_{M_{1,k}} u = 0` and `∀ a, ∫_{M_{1,k}} x_a u(x) = 0`,
`4 * ((k : ℝ) + 1) * ∫_{M_{1,k}} u² ≤ ∫_{M_{1,k}} |∇_{M_{1,k}} u|²`. -/
theorem quarticFKM1k_rayleigh_next_lower {k : ℕ} (hk : 1 ≤ k)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du)
    (hmean : (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
      (fun x : (quarticFKM1k k hk).carrier => u x.1)
      (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) huCont) = 0)
    (horth : ∀ a : Fin (2 * k + 4),
      (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
        (fun x : (quarticFKM1k k hk).carrier => x.1 a * u x.1)
        (pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) a)
          (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) huCont)) = 0) :
    (4 * ((k : ℝ) + 1)) *
      (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
        (fun x : (quarticFKM1k k hk).carrier => (u x.1) ^ 2)
        (pcont_sq (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) huCont)) ≤
    (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
      (fun x : (quarticFKM1k k hk).carrier =>
        vecNormSq (fun a => ∑ b : Fin (2 * k + 4),
          tangentialProjectorEntry (quarticFKM1k k hk).Phi x.1 a b * du x.1 b))
      (continuous_tangentialGradNormSq_on_carrier (quarticFKM1k k hk) hdu) := by
  have hU := isOpen_fkmParamOpenSet k
  have hsub := fkmStiefelEmbed_mem_fkmParamOpenSet hk
  have hA0 := fkmMeanModeAmb_hasContPartialsOn k huCont hdu
  have hA0c : Continuous (fun p : StiefelV2 k => fkmMeanModeAmb k u (fkmStiefelEmbed k p)) :=
    (hA0.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have hA0_mean : (stiefelV2Integral k).eval
      (fun p => fkmMeanModeAmb k u (fkmStiefelEmbed k p)) hA0c = 0 :=
    (quarticFKM1k_mean_zero_iff_mode0 hk huCont hA0c).mp hmean
  exact quarticFKM1k_rayleigh_lower_of_modes hk
    (Λ := 4 * ((k : ℝ) + 1)) (by positivity) huCont hdu
    (by
      have hm0 := fkm_mode_zero_lower hk hU hsub hA0
        (fun p => (fkmModes_rot_pi_parity hk huCont p).1) hA0_mean
      dsimp only at hm0
      exact hm0)
    (fun l => by
      have hAl := fkmCosModeAmb_hasContPartialsOn k huCont hdu l
      have hBl := fkmSinModeAmb_hasContPartialsOn k huCont hdu l
      have hAlc : Continuous (fun p : StiefelV2 k => fkmCosModeAmb k u l (fkmStiefelEmbed k p)) :=
        (hAl.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
      have hBlc : Continuous (fun p : StiefelV2 k => fkmSinModeAmb k u l (fkmStiefelEmbed k p)) :=
        (hBl.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
      rcases l with _ | _ | l'
      · -- `l = 0` (`m = 1`):
        obtain ⟨horth_L, horth_R⟩ := quarticFKM1k_coord_orth_to_mode_one hk huCont hAlc hBlc horth
        have hm1 := fkm_mode_one_lower hk hU hsub hAl hBl
          (fun p => by have h := (fkmModes_rot_pi_parity hk huCont p).2.1 0; norm_num at h; exact h)
          (fun p => by have h := (fkmModes_rot_pi_parity hk huCont p).2.2 0; norm_num at h; exact h)
          horth_L horth_R
        dsimp only at hm1
        have h1_cast : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
        rw [h1_cast]
        exact hm1
      · -- `l = 1` (`m = 2`):
        have hm2 := fkm_mode_two_lower hk hU hsub hAl hBl
          (fun p => by have h := (fkmModes_rot_pi_parity hk huCont p).2.1 1; norm_num at h; exact h)
          (fun p => by have h := (fkmModes_rot_pi_parity hk huCont p).2.2 1; norm_num at h; exact h)
        dsimp only at hm2
        have h2_cast : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2_cast]
        exact hm2
      · -- `l = l' + 2` (`m = l' + 3 ≥ 3`):
        have hm3 := fkm_mode_ge_three_lower hk (m := ((l' + 2 + 1 : ℕ) : ℝ))
          (by
            have : (3 : ℕ) ≤ l' + 2 + 1 := by omega
            exact_mod_cast this)
          hU hsub hAl hBl
        dsimp only at hm3
        exact hm3)

private lemma cInt_cos_sq_two_pi :
    cInt 0 (2 * Real.pi) (fun φ => (Real.cos φ) ^ 2) = Real.pi := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hc := cInt_cos_mul_cos (j := 1) (l := 1) le_rfl le_rfl
  simp only [↓reduceIte, Nat.cast_one, one_mul] at hc
  exact (cInt_congr h2pi (fun φ _ => sq (Real.cos φ))).trans hc

private lemma cInt_sin_sq_two_pi :
    cInt 0 (2 * Real.pi) (fun φ => (Real.sin φ) ^ 2) = Real.pi := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hs := cInt_sin_mul_sin (j := 1) (l := 1) le_rfl le_rfl
  simp only [↓reduceIte, Nat.cast_one, one_mul] at hs
  exact (cInt_congr h2pi (fun φ _ => sq (Real.sin φ))).trans hs

private lemma cInt_sin_cos_two_pi :
    cInt 0 (2 * Real.pi) (fun φ => Real.sin φ * Real.cos φ) = 0 := by
  have hsc := cInt_sin_mul_cos 1 1
  simpa only [Nat.cast_one, one_mul] using hsc

private lemma stiefel_cross_coord_orth (k : ℕ) (hk : 1 ≤ k) (i j : Fin (k + 2)) :
    (stiefelV2Integral k).eval (fun p => p.1.1 i * p.1.2 j)
      (pcont_mul (continuous_stiefel_e1Coord k i) (continuous_stiefel_e2Coord k j)) = 0 :=
  (stiefelV2Integral k).eval_eq_zero_of_invol_odd (continuous_stiefelFlip1 k)
    (stiefelV2Integral_flip1_inv hk) _
    (fun p => by change (-p.1.1 i) * p.1.2 j = -(p.1.1 i * p.1.2 j); ring)

/-- **Ambient Coordinate Gram Matrix on `M_{1,k}^{2k+2}` (`∀ k ≥ 1`)**:
The `2k + 4` ambient coordinate restrictions `x_a` are pairwise orthogonal on `M_{1,k}^{2k+2}`
with equal `L²` norm `Vol(M_{1,k}) / (2k + 4)`. -/
theorem quarticFKM1k_coord_gram (k : ℕ) (hk : 1 ≤ k) (a b : Fin (2 * k + 4)) :
    (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
      (fun x : (quarticFKM1k k hk).carrier => x.1 a * x.1 b)
      (pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) a)
        (pcont_carrier_coord (quarticFKM1k k hk) b)) =
    if a = b then
      (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval (fun _ => (1 : ℝ)) (pcont_const 1) /
        ((2 * k + 4 : ℕ) : ℝ)
    else 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hVV_pos : 0 < (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) :=
    stiefelV2Integral_vol_pos k
  have h2piVV_ne : (2 * Real.pi) * (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) ≠ 0 :=
    ne_of_gt (mul_pos Real.two_pi_pos hVV_pos)
  obtain ⟨_, _, _, _, _, _, _, hr_sum, _, _, _, _⟩ := fkm_radii_identities hk
  have hf_c := pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) a)
    (pcont_carrier_coord (quarticFKM1k k hk) b)
  have hprop := quarticFKM1k_integral_eq_stiefel hk
    (fun x : (quarticFKM1k k hk).carrier => x.1 a * x.1 b) hf_c
  have hc_cInt : Continuous (fun p : StiefelV2 k =>
      cInt 0 (2 * Real.pi) (fun φ =>
        (quarticFKMCarrierParam k hk (φ, p)).1 a * (quarticFKMCarrierParam k hk (φ, p)).1 b)) :=
    cInt_continuous_param h2pi
      (F := fun q : ℝ × StiefelV2 k =>
        (quarticFKMCarrierParam k hk q).1 a * (quarticFKMCarrierParam k hk q).1 b)
      (hf_c.comp (continuous_quarticFKMCarrierParam k hk))
  have hcc : Continuous (fun φ : ℝ => (Real.cos φ) ^ 2) := pcont_sq Real.continuous_cos
  have hss : Continuous (fun φ : ℝ => (Real.sin φ) ^ 2) := pcont_sq Real.continuous_sin
  have hsc : Continuous (fun φ : ℝ => Real.sin φ * Real.cos φ) :=
    pcont_mul Real.continuous_sin Real.continuous_cos
  by_cases ha : a.1 < k + 2
  · let ia : Fin (k + 2) := ⟨a.1, ha⟩
    have ha_eq : a = fkmLeftIdx k ia := by ext; rfl
    by_cases hb : b.1 < k + 2
    · let ib : Fin (k + 2) := ⟨b.1, hb⟩
      have hb_eq : b = fkmLeftIdx k ib := by ext; rfl
      have hij_iff : (a = b) ↔ (ia = ib) :=
        ⟨fun h => by ext; dsimp [ia, ib]; exact congrArg Fin.val h,
         fun h => by rw [ha_eq, hb_eq, h]⟩
      have hc1 := pcont_mul (continuous_stiefel_e1Coord k ia) (continuous_stiefel_e1Coord k ib)
      have hc2 := pcont_mul (continuous_stiefel_e2Coord k ia) (continuous_stiefel_e2Coord k ib)
      have hc_int := pcont_const_mul Real.pi
        (pcont_add (pcont_const_mul ((fkmR1 k) ^ 2) hc1) (pcont_const_mul ((fkmR2 k) ^ 2) hc2))
      have hrhs :
          (stiefelV2Integral k).eval
            (fun p => cInt 0 (2 * Real.pi) (fun φ =>
              (quarticFKMCarrierParam k hk (φ, p)).1 a * (quarticFKMCarrierParam k hk (φ, p)).1 b))
            hc_cInt =
          if ia = ib then
            Real.pi * ((stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) / ((k + 2 : ℕ) : ℝ))
          else 0 := by
        refine ((stiefelV2Integral k).eval_congr hc_cInt hc_int (fun p => ?_)).trans ?_
        · have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              (quarticFKMCarrierParam k hk (φ, p)).1 a * (quarticFKMCarrierParam k hk (φ, p)).1 b =
                ((fkmR1 k) ^ 2 * (p.1.1 ia * p.1.1 ib)) * (Real.cos φ) ^ 2 +
                ((fkmR2 k) ^ 2 * (p.1.2 ia * p.1.2 ib)) * (Real.sin φ) ^ 2 -
                (fkmR1 k * fkmR2 k * (p.1.1 ia * p.1.2 ib + p.1.2 ia * p.1.1 ib)) *
                  (Real.sin φ * Real.cos φ) := by
            intro φ _
            change quarticFKMParam k (φ, p) a * quarticFKMParam k (φ, p) b = _
            unfold quarticFKMParam
            rw [ha_eq, hb_eq, fkmJoin_leftIdx, fkmJoin_leftIdx]; ring
          rw [cInt_congr h2pi hpt,
            cInt_sub h2pi
              (pcont_add (pcont_const_mul _ hcc) (pcont_const_mul _ hss)).continuousOn
              (pcont_const_mul _ hsc).continuousOn,
            cInt_add h2pi (pcont_const_mul _ hcc).continuousOn (pcont_const_mul _ hss).continuousOn,
            cInt_const_mul h2pi _ hcc.continuousOn,
            cInt_const_mul h2pi _ hss.continuousOn,
            cInt_const_mul h2pi _ hsc.continuousOn,
            cInt_cos_sq_two_pi, cInt_sin_sq_two_pi, cInt_sin_cos_two_pi]
          ring
        · obtain ⟨ho1, ho2⟩ := stiefel_coord_orth k hk ia ib
          rw [(stiefelV2Integral k).eval_smul Real.pi _
              (pcont_add (pcont_const_mul ((fkmR1 k) ^ 2) hc1) (pcont_const_mul ((fkmR2 k) ^ 2) hc2)),
            (stiefelV2Integral k).eval_add _ _
              (pcont_const_mul ((fkmR1 k) ^ 2) hc1) (pcont_const_mul ((fkmR2 k) ^ 2) hc2),
            (stiefelV2Integral k).eval_smul ((fkmR1 k) ^ 2) _ hc1,
            (stiefelV2Integral k).eval_smul ((fkmR2 k) ^ 2) _ hc2,
            ho1, ho2]
          by_cases hij : ia = ib
          · simp only [hij, ↓reduceIte]
            calc Real.pi * ((fkmR1 k) ^ 2 * ((stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) / ↑(k + 2)) +
                  (fkmR2 k) ^ 2 * ((stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) / ↑(k + 2)))
                = Real.pi * (((fkmR1 k) ^ 2 + (fkmR2 k) ^ 2) *
                    ((stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) / ↑(k + 2))) := by ring
              _ = _ := by rw [hr_sum, one_mul]
          · simp [hij]
      rw [hrhs] at hprop
      simp only [hij_iff]
      by_cases hij : ia = ib
      · simp only [hij, ↓reduceIte] at hprop ⊢
        have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2k4_cast : ((2 * k + 4 : ℕ) : ℝ) = 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [h2k4_cast]
        apply mul_left_cancel₀ h2piVV_ne
        rw [hprop]
        field_simp [h2piVV_ne, hk2_ne]
      · simp only [hij, ↓reduceIte, mul_zero] at hprop ⊢
        exact (mul_eq_zero.mp hprop).resolve_left h2piVV_ne
    · let ib : Fin (k + 2) := ⟨b.1 - (k + 2), by omega⟩
      have hb_eq : b = fkmRightIdx k ib := by ext; unfold fkmRightIdx; dsimp [ib]; omega
      have hne : a ≠ b := fun h => hb (h ▸ ha)
      simp only [hne, ↓reduceIte]
      have hc12 := pcont_mul (continuous_stiefel_e1Coord k ia) (continuous_stiefel_e2Coord k ib)
      have hc21 := pcont_mul (continuous_stiefel_e2Coord k ia) (continuous_stiefel_e1Coord k ib)
      have hc_int := pcont_const_mul (Real.pi * fkmR1 k * fkmR2 k) (pcont_sub hc12 hc21)
      have hrhs :
          (stiefelV2Integral k).eval
            (fun p => cInt 0 (2 * Real.pi) (fun φ =>
              (quarticFKMCarrierParam k hk (φ, p)).1 a * (quarticFKMCarrierParam k hk (φ, p)).1 b))
            hc_cInt = 0 := by
        refine ((stiefelV2Integral k).eval_congr hc_cInt hc_int (fun p => ?_)).trans ?_
        · have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              (quarticFKMCarrierParam k hk (φ, p)).1 a * (quarticFKMCarrierParam k hk (φ, p)).1 b =
                (fkmR1 k * fkmR2 k * p.1.1 ia * p.1.2 ib) * (Real.cos φ) ^ 2 -
                (fkmR1 k * fkmR2 k * p.1.2 ia * p.1.1 ib) * (Real.sin φ) ^ 2 +
                (((fkmR1 k) ^ 2 * p.1.1 ia * p.1.1 ib) - ((fkmR2 k) ^ 2 * p.1.2 ia * p.1.2 ib)) *
                  (Real.sin φ * Real.cos φ) := by
            intro φ _
            change quarticFKMParam k (φ, p) a * quarticFKMParam k (φ, p) b = _
            unfold quarticFKMParam
            rw [ha_eq, hb_eq, fkmJoin_leftIdx, fkmJoin_rightIdx]; ring
          rw [cInt_congr h2pi hpt,
            cInt_add h2pi
              (pcont_sub (pcont_const_mul _ hcc) (pcont_const_mul _ hss)).continuousOn
              (pcont_const_mul _ hsc).continuousOn,
            cInt_sub h2pi (pcont_const_mul _ hcc).continuousOn (pcont_const_mul _ hss).continuousOn,
            cInt_const_mul h2pi _ hcc.continuousOn,
            cInt_const_mul h2pi _ hss.continuousOn,
            cInt_const_mul h2pi _ hsc.continuousOn,
            cInt_cos_sq_two_pi, cInt_sin_sq_two_pi, cInt_sin_cos_two_pi]
          ring
        · rw [(stiefelV2Integral k).eval_smul (Real.pi * fkmR1 k * fkmR2 k) _ (pcont_sub hc12 hc21),
            (stiefelV2Integral k).eval_sub _ _ hc12 hc21,
            stiefel_cross_coord_orth k hk ia ib,
            ((stiefelV2Integral k).eval_congr hc21
              (pcont_mul (continuous_stiefel_e1Coord k ib) (continuous_stiefel_e2Coord k ia))
              (fun p => mul_comm _ _)).trans (stiefel_cross_coord_orth k hk ib ia)]
          ring
      rw [hrhs, mul_zero] at hprop
      exact (mul_eq_zero.mp hprop).resolve_left h2piVV_ne
  · let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
    have ha_eq : a = fkmRightIdx k ia := by ext; unfold fkmRightIdx; dsimp [ia]; omega
    by_cases hb : b.1 < k + 2
    · let ib : Fin (k + 2) := ⟨b.1, hb⟩
      have hb_eq : b = fkmLeftIdx k ib := by ext; rfl
      have hne : a ≠ b := fun h => ha (h.symm ▸ hb)
      simp only [hne, ↓reduceIte]
      have hc12 := pcont_mul (continuous_stiefel_e1Coord k ia) (continuous_stiefel_e2Coord k ib)
      have hc21 := pcont_mul (continuous_stiefel_e2Coord k ia) (continuous_stiefel_e1Coord k ib)
      have hc_int := pcont_const_mul (Real.pi * fkmR1 k * fkmR2 k) (pcont_sub hc21 hc12)
      have hrhs :
          (stiefelV2Integral k).eval
            (fun p => cInt 0 (2 * Real.pi) (fun φ =>
              (quarticFKMCarrierParam k hk (φ, p)).1 a * (quarticFKMCarrierParam k hk (φ, p)).1 b))
            hc_cInt = 0 := by
        refine ((stiefelV2Integral k).eval_congr hc_cInt hc_int (fun p => ?_)).trans ?_
        · have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              (quarticFKMCarrierParam k hk (φ, p)).1 a * (quarticFKMCarrierParam k hk (φ, p)).1 b =
                (fkmR1 k * fkmR2 k * p.1.2 ia * p.1.1 ib) * (Real.cos φ) ^ 2 -
                (fkmR1 k * fkmR2 k * p.1.1 ia * p.1.2 ib) * (Real.sin φ) ^ 2 +
                (((fkmR1 k) ^ 2 * p.1.1 ia * p.1.1 ib) - ((fkmR2 k) ^ 2 * p.1.2 ia * p.1.2 ib)) *
                  (Real.sin φ * Real.cos φ) := by
            intro φ _
            change quarticFKMParam k (φ, p) a * quarticFKMParam k (φ, p) b = _
            unfold quarticFKMParam
            rw [ha_eq, hb_eq, fkmJoin_rightIdx, fkmJoin_leftIdx]; ring
          rw [cInt_congr h2pi hpt,
            cInt_add h2pi
              (pcont_sub (pcont_const_mul _ hcc) (pcont_const_mul _ hss)).continuousOn
              (pcont_const_mul _ hsc).continuousOn,
            cInt_sub h2pi (pcont_const_mul _ hcc).continuousOn (pcont_const_mul _ hss).continuousOn,
            cInt_const_mul h2pi _ hcc.continuousOn,
            cInt_const_mul h2pi _ hss.continuousOn,
            cInt_const_mul h2pi _ hsc.continuousOn,
            cInt_cos_sq_two_pi, cInt_sin_sq_two_pi, cInt_sin_cos_two_pi]
          ring
        · rw [(stiefelV2Integral k).eval_smul (Real.pi * fkmR1 k * fkmR2 k) _ (pcont_sub hc21 hc12),
            (stiefelV2Integral k).eval_sub _ _ hc21 hc12,
            stiefel_cross_coord_orth k hk ia ib,
            ((stiefelV2Integral k).eval_congr hc21
              (pcont_mul (continuous_stiefel_e1Coord k ib) (continuous_stiefel_e2Coord k ia))
              (fun p => mul_comm _ _)).trans (stiefel_cross_coord_orth k hk ib ia)]
          ring
      rw [hrhs, mul_zero] at hprop
      exact (mul_eq_zero.mp hprop).resolve_left h2piVV_ne
    · let ib : Fin (k + 2) := ⟨b.1 - (k + 2), by omega⟩
      have hb_eq : b = fkmRightIdx k ib := by ext; unfold fkmRightIdx; dsimp [ib]; omega
      have hij_iff : (a = b) ↔ (ia = ib) :=
        ⟨fun h => by ext; dsimp [ia, ib]; rw [h],
         fun h => by rw [ha_eq, hb_eq, h]⟩
      have hc1 := pcont_mul (continuous_stiefel_e1Coord k ia) (continuous_stiefel_e1Coord k ib)
      have hc2 := pcont_mul (continuous_stiefel_e2Coord k ia) (continuous_stiefel_e2Coord k ib)
      have hc_int := pcont_const_mul Real.pi
        (pcont_add (pcont_const_mul ((fkmR1 k) ^ 2) hc1) (pcont_const_mul ((fkmR2 k) ^ 2) hc2))
      have hrhs :
          (stiefelV2Integral k).eval
            (fun p => cInt 0 (2 * Real.pi) (fun φ =>
              (quarticFKMCarrierParam k hk (φ, p)).1 a * (quarticFKMCarrierParam k hk (φ, p)).1 b))
            hc_cInt =
          if ia = ib then
            Real.pi * ((stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) / ((k + 2 : ℕ) : ℝ))
          else 0 := by
        refine ((stiefelV2Integral k).eval_congr hc_cInt hc_int (fun p => ?_)).trans ?_
        · have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              (quarticFKMCarrierParam k hk (φ, p)).1 a * (quarticFKMCarrierParam k hk (φ, p)).1 b =
                ((fkmR1 k) ^ 2 * (p.1.1 ia * p.1.1 ib)) * (Real.sin φ) ^ 2 +
                ((fkmR2 k) ^ 2 * (p.1.2 ia * p.1.2 ib)) * (Real.cos φ) ^ 2 +
                (fkmR1 k * fkmR2 k * (p.1.1 ia * p.1.2 ib + p.1.2 ia * p.1.1 ib)) *
                  (Real.sin φ * Real.cos φ) := by
            intro φ _
            change quarticFKMParam k (φ, p) a * quarticFKMParam k (φ, p) b = _
            unfold quarticFKMParam
            rw [ha_eq, hb_eq, fkmJoin_rightIdx, fkmJoin_rightIdx]; ring
          rw [cInt_congr h2pi hpt,
            cInt_add h2pi
              (pcont_add (pcont_const_mul _ hss) (pcont_const_mul _ hcc)).continuousOn
              (pcont_const_mul _ hsc).continuousOn,
            cInt_add h2pi (pcont_const_mul _ hss).continuousOn (pcont_const_mul _ hcc).continuousOn,
            cInt_const_mul h2pi _ hss.continuousOn,
            cInt_const_mul h2pi _ hcc.continuousOn,
            cInt_const_mul h2pi _ hsc.continuousOn,
            cInt_cos_sq_two_pi, cInt_sin_sq_two_pi, cInt_sin_cos_two_pi]
          ring
        · obtain ⟨ho1, ho2⟩ := stiefel_coord_orth k hk ia ib
          rw [(stiefelV2Integral k).eval_smul Real.pi _
              (pcont_add (pcont_const_mul ((fkmR1 k) ^ 2) hc1) (pcont_const_mul ((fkmR2 k) ^ 2) hc2)),
            (stiefelV2Integral k).eval_add _ _
              (pcont_const_mul ((fkmR1 k) ^ 2) hc1) (pcont_const_mul ((fkmR2 k) ^ 2) hc2),
            (stiefelV2Integral k).eval_smul ((fkmR1 k) ^ 2) _ hc1,
            (stiefelV2Integral k).eval_smul ((fkmR2 k) ^ 2) _ hc2,
            ho1, ho2]
          by_cases hij : ia = ib
          · simp only [hij, ↓reduceIte]
            calc Real.pi * ((fkmR1 k) ^ 2 * ((stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) / ↑(k + 2)) +
                  (fkmR2 k) ^ 2 * ((stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) / ↑(k + 2)))
                = Real.pi * (((fkmR1 k) ^ 2 + (fkmR2 k) ^ 2) *
                    ((stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) / ↑(k + 2))) := by ring
              _ = _ := by rw [hr_sum, one_mul]
          · simp [hij]
      rw [hrhs] at hprop
      simp only [hij_iff]
      by_cases hij : ia = ib
      · simp only [hij, ↓reduceIte] at hprop ⊢
        have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2k4_cast : ((2 * k + 4 : ℕ) : ℝ) = 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [h2k4_cast]
        apply mul_left_cancel₀ h2piVV_ne
        rw [hprop]
        field_simp [h2piVV_ne, hk2_ne]
      · simp only [hij, ↓reduceIte, mul_zero] at hprop ⊢
        exact (mul_eq_zero.mp hprop).resolve_left h2piVV_ne

/-- Linear independence of the `2k + 4` ambient coordinate restrictions on `M_{1,k}^{2k+2}`. -/
lemma quarticFKM1k_coord_linear_int (k : ℕ) (hk : 1 ≤ k)
    (c : Fin (2 * k + 4) → ℝ) (b : Fin (2 * k + 4)) :
    (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
      (fun x : (quarticFKM1k k hk).carrier => x.1 b * (∑ a : Fin (2 * k + 4), c a * x.1 a))
      (pcont_mul
        (pcont_carrier_coord (quarticFKM1k k hk) b)
        (continuous_finsetSum Finset.univ (fun a _ =>
          pcont_const_mul (c a) (pcont_carrier_coord (quarticFKM1k k hk) a)))) =
    c b * ((minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval (fun _ => (1 : ℝ)) (pcont_const 1) /
      ((2 * k + 4 : ℕ) : ℝ)) := by
  have hc_prod : ∀ a : Fin (2 * k + 4),
      Continuous (fun x : (quarticFKM1k k hk).carrier => x.1 b * x.1 a) :=
    fun a => pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) b)
      (pcont_carrier_coord (quarticFKM1k k hk) a)
  have hc_term : ∀ a : Fin (2 * k + 4),
      Continuous (fun x : (quarticFKM1k k hk).carrier => c a * (x.1 b * x.1 a)) :=
    fun a => pcont_const_mul (c a) (hc_prod a)
  refine ((minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval_congr _
    (continuous_finsetSum Finset.univ (fun a _ => hc_term a))
    (fun x => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring))).trans ?_
  rw [(minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval_finset_sum Finset.univ _ hc_term]
  have heach : ∀ a : Fin (2 * k + 4),
      (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
        (fun x : (quarticFKM1k k hk).carrier => c a * (x.1 b * x.1 a)) (hc_term a) =
        if a = b then
          c b * ((minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
            (fun _ => (1 : ℝ)) (pcont_const 1) / ((2 * k + 4 : ℕ) : ℝ))
        else 0 := by
    intro a
    rw [(minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval_smul (c a) _ (hc_prod a),
      quarticFKM1k_coord_gram k hk b a]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  simp_rw [heach]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
  have hoff : ∑ a ∈ Finset.univ.erase b,
      (if a = b then
        c b * ((minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
          (fun _ => (1 : ℝ)) (pcont_const 1) / ((2 * k + 4 : ℕ) : ℝ))
       else 0) = 0 :=
    Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
  rw [hoff, add_zero]; simp

/-- **Ambient-`C²` First Eigenspace Characterization (`ker(Δ_{M_{1,k}} + (2k + 2)) = V_X`, `∀ k ≥ 1`)**:
For every `k ≥ 1`, an ambient-`C²` function `f : TwiceDiffAmbientFunction (2 * k + 4)` satisfies the
first-eigenvalue equation `Δ_{M_{1,k}} f + (2k + 2) f = 0` on `M_{1,k}^{2k+2}` if and only if
its restriction to `M_{1,k}^{2k+2}` is a unique ambient linear coordinate combination
`∑_{a=0}^{2k+3} c_a x_a` (formalizing the known multiplicity `2k + 4 = n + 2` of
Muto–Ohnita–Urakawa 1984 / Tang–Yan 2013 Theorem 1.1 so that orthogonality to `V_X` in
`secondDistinctEigenvalue` coincides with orthogonality to the full `λ₁`-eigenspace). -/
theorem quarticFKM1k_first_eigenspace_eq_coord_span (k : ℕ) (hk : 1 ≤ k) :
    (∀ f : TwiceDiffAmbientFunction (2 * k + 4),
      (∀ p : (quarticFKM1k k hk).carrier,
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi f p.1 +
          ((2 * k + 2 : ℕ) : ℝ) * f.val p.1 = 0) →
      ∃! c : Fin (2 * k + 4) → ℝ,
        ∀ p : (quarticFKM1k k hk).carrier, f.val p.1 = ∑ a : Fin (2 * k + 4), c a * p.1 a) ∧
    (∀ (c : Fin (2 * k + 4) → ℝ) (p : (quarticFKM1k k hk).carrier),
      minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (ambientLinearFunction c) p.1 +
        ((2 * k + 2 : ℕ) : ℝ) * (ambientLinearFunction c).val p.1 = 0) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hVM_pos : 0 < (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
      (fun _ => (1 : ℝ)) (pcont_const 1) :=
    minimalSurfaceRiemannianIntegral_vol_pos (quarticFKM1k k hk)
  let I₀ : ℝ :=
    (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval (fun _ => (1 : ℝ)) (pcont_const 1) /
      ((2 * k + 4 : ℕ) : ℝ)
  have hI₀_pos : 0 < I₀ := div_pos hVM_pos (by positivity)
  have hI₀_ne : I₀ ≠ 0 := ne_of_gt hI₀_pos
  refine ⟨?_, fun c p => takahashi_linear_eigenvalue_identity (quarticFKM1k k hk).Phi c p.1⟩
  intro f heig
  have hfc := pcont_carrier_val (quarticFKM1k k hk) f
  let c : Fin (2 * k + 4) → ℝ := fun a =>
    (1 / I₀) * (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
      (fun p : (quarticFKM1k k hk).carrier => p.1 a * f.val p.1)
      (pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) a) hfc)
  refine ⟨c, ?_, ?_⟩
  · -- Existence: `g = f - ambientLinearFunction c` vanishes identically on `M_{1,k}`:
    let g := TwiceDiffAmbientFunction.sub f (ambientLinearFunction c)
    have hgeig : ∀ p : (quarticFKM1k k hk).carrier,
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi g p.1 +
          ((2 * k + 2 : ℕ) : ℝ) * g.val p.1 = 0 := by
      intro p
      have hlin := takahashi_linear_eigenvalue_identity (quarticFKM1k k hk).Phi c p.1
      have hsub_lb := minimalSurfaceLaplaceBeltrami_sub (quarticFKM1k k hk).Phi f
        (ambientLinearFunction c) p.1
      change minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi
          (TwiceDiffAmbientFunction.sub f (ambientLinearFunction c)) p.1 +
        ((2 * k + 2 : ℕ) : ℝ) * (f.val p.1 - (ambientLinearFunction c).val p.1) = 0
      rw [hsub_lb]
      linarith [heig p, hlin]
    obtain ⟨hmean_mul, _, hdir_eq⟩ :=
      minimalSurface_eigenfunction_green_props (quarticFKM1k k hk) g ((2 * k + 2 : ℕ) : ℝ) hgeig
    have hdim_ne : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hgc : Continuous (fun p : (quarticFKM1k k hk).carrier => g.val p.1) :=
      continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) g.continuous_val.continuousOn
    have hg_mean :
        (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
          (fun p : (quarticFKM1k k hk).carrier => g.val p.1) hgc = 0 :=
      (mul_eq_zero.mp hmean_mul).resolve_left hdim_ne
    have hg_orth : ∀ b : Fin (2 * k + 4),
        (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
          (fun p : (quarticFKM1k k hk).carrier => p.1 b * g.val p.1)
          (pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) b) hgc) = 0 := by
      intro b
      have hcb := pcont_carrier_coord (quarticFKM1k k hk) b
      have hlin_c := continuous_finsetSum Finset.univ (fun a _ =>
        pcont_const_mul (c a) (pcont_carrier_coord (quarticFKM1k k hk) a))
      have hsplit :
          (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
            (fun p : (quarticFKM1k k hk).carrier => p.1 b * g.val p.1)
            (pcont_mul hcb hgc) =
          (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
              (fun p : (quarticFKM1k k hk).carrier => p.1 b * f.val p.1)
              (pcont_mul hcb hfc) -
            (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
              (fun p : (quarticFKM1k k hk).carrier => p.1 b * (∑ a : Fin (2 * k + 4), c a * p.1 a))
              (pcont_mul hcb hlin_c) := by
        refine ((minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval_congr
          (pcont_mul hcb hgc)
          (pcont_sub (pcont_mul hcb hfc) (pcont_mul hcb hlin_c))
          (fun p => by change p.1 b * (f.val p.1 - ∑ a, c a * p.1 a) = _; ring)).trans ?_
        exact (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval_sub _ _
          (pcont_mul hcb hfc) (pcont_mul hcb hlin_c)
      rw [hsplit, quarticFKM1k_coord_linear_int k hk c b]
      dsimp [c, I₀]
      field_simp [hI₀_ne]; ring
    have hnext := quarticFKM1k_rayleigh_next_lower hk
      g.continuous_val.continuousOn
      (twiceDiff_val_hasContPartialsOn g (regularOpenSet (quarticFKM1k k hk).Phi))
      hg_mean hg_orth
    rw [hdir_eq] at hnext
    have hdim_cast : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rw [hdim_cast] at hnext
    have hL2_nn :
        0 ≤ (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
          (fun p : (quarticFKM1k k hk).carrier => (g.val p.1) ^ 2) (pcont_sq hgc) :=
      (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).nonneg_of_pointwise _ _ (fun _ => sq_nonneg _)
    have hL2_zero :
        (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
          (fun p : (quarticFKM1k k hk).carrier => (g.val p.1) ^ 2) (pcont_sq hgc) = 0 := by
      nlinarith [hnext, hL2_nn, hk_real]
    intro p
    have hgp_sq := minimalSurfaceRiemannianIntegral_faithful (quarticFKM1k k hk)
      (fun q : (quarticFKM1k k hk).carrier => (g.val q.1) ^ 2)
      (pcont_sq hgc) (fun _ => sq_nonneg _) hL2_zero p
    have hgp : f.val p.1 - ∑ a : Fin (2 * k + 4), c a * p.1 a = 0 := sq_eq_zero_iff.mp hgp_sq
    linarith
  · -- Uniqueness of `c`:
    intro c' hc'
    funext b
    have hcb := pcont_carrier_coord (quarticFKM1k k hk) b
    have hlin_c' := continuous_finsetSum Finset.univ (fun a _ =>
      pcont_const_mul (c' a) (pcont_carrier_coord (quarticFKM1k k hk) a))
    have hint_eq :
        (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
          (fun p : (quarticFKM1k k hk).carrier => p.1 b * f.val p.1)
          (pcont_mul hcb hfc) =
        (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
          (fun p : (quarticFKM1k k hk).carrier => p.1 b * (∑ a : Fin (2 * k + 4), c' a * p.1 a))
          (pcont_mul hcb hlin_c') :=
      (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval_congr
        (pcont_mul hcb hfc) (pcont_mul hcb hlin_c') (fun p => by rw [hc' p])
    rw [quarticFKM1k_coord_linear_int k hk c' b] at hint_eq
    dsimp [c]
    rw [hint_eq]
    change c' b = (1 / I₀) * (c' b * I₀)
    field_simp [hI₀_ne]

private lemma symmQuad_hess_quad_and_euler {d : ℕ}
    (A : Fin d → Fin d → ℝ) (hAsymm : ∀ a b : Fin d, A a b = A b a)
    (x v : Fin d → ℝ) :
    let Q := symmQuadAmbientFunction A hAsymm
    (∑ a : Fin d, ∑ b : Fin d, v a * Q.hess x a b * v b) = 2 * Q.val v ∧
    (∑ a : Fin d, Q.grad x a * x a) = 2 * Q.val x := by
  intro Q
  constructor
  · dsimp [Q, symmQuadAmbientFunction]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  · dsimp [Q, symmQuadAmbientFunction]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b _ => by ring)

/-- **Clifford Quadratic Eigenfunctions `fkmQ0 k` and `fkmQ1 k` on `M_{1,k}^{2k+2}` (`∀ k ≥ 1`)**:
Both Clifford quadratic forms `q₀(z, w) = |z|² - |w|²` and `q₁(z, w) = 2 ⟨z, w⟩` satisfy the
pointwise Laplace–Beltrami PDE `Δ_{M_{1,k}} Q + 4(k + 1) Q = 0` everywhere on `M_{1,k}^{2k+2}`
and do not vanish identically (confirming Solomon's eigenvalue `2n = 4(k + 1)`). -/
theorem quarticFKM1k_clifford_quadratics_eigenfunctions (k : ℕ) (hk : 1 ≤ k) :
    (∀ x : Fin (2 * k + 4) → ℝ, vecNormSq x = 1 → (quarticFKM1k k hk).Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (fkmQ0 k) x +
        (4 * ((k : ℝ) + 1)) * (fkmQ0 k).val x = 0) ∧
    (∀ x : Fin (2 * k + 4) → ℝ, vecNormSq x = 1 → (quarticFKM1k k hk).Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (fkmQ1 k) x +
        (4 * ((k : ℝ) + 1)) * (fkmQ1 k).val x = 0) ∧
    (∃ p : (quarticFKM1k k hk).carrier, (fkmQ0 k).val p.1 ≠ 0) ∧
    (∃ p : (quarticFKM1k k hk).carrier, (fkmQ1 k).val p.1 ≠ 0) := by
  obtain ⟨hg_pos, _, _, _, _, _, _, _, hr_diff, _, _, _⟩ := fkm_radii_identities hk
  have hdim_cast : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
  have hbilin_norm : ∀ (a₁ a₂ : ℝ) (p : StiefelV2 k),
      vecNormSq (fun i => a₁ * p.1.1 i + a₂ * p.1.2 i) = a₁ ^ 2 + a₂ ^ 2 := by
    intro a₁ a₂ p
    obtain ⟨he1, he2, he12⟩ := p.2
    have hex : vecNormSq (fun i => a₁ * p.1.1 i + a₂ * p.1.2 i) =
        a₁ ^ 2 * vecNormSq p.1.1 + a₂ ^ 2 * vecNormSq p.1.2 + 2 * a₁ * a₂ * vecDot p.1.1 p.1.2 := by
      unfold vecNormSq vecDot
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hex, he1, he2, he12]; ring
  have hbilin_dot : ∀ (a₁ a₂ b₁ b₂ : ℝ) (p : StiefelV2 k),
      vecDot (fun i => a₁ * p.1.1 i + a₂ * p.1.2 i) (fun i => b₁ * p.1.1 i + b₂ * p.1.2 i) =
        a₁ * b₁ + a₂ * b₂ := by
    intro a₁ a₂ b₁ b₂ p
    obtain ⟨he1, he2, he12⟩ := p.2
    have he21 : vecDot p.1.2 p.1.1 = 0 := by
      unfold vecDot at he12 ⊢
      rw [← he12]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have hex : vecDot (fun i => a₁ * p.1.1 i + a₂ * p.1.2 i) (fun i => b₁ * p.1.1 i + b₂ * p.1.2 i) =
        (a₁ * b₁) * vecNormSq p.1.1 + (a₂ * b₂) * vecNormSq p.1.2 +
          (a₁ * b₂) * vecDot p.1.1 p.1.2 + (a₂ * b₁) * vecDot p.1.2 p.1.1 := by
      unfold vecNormSq vecDot
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hex, he1, he2, he12, he21]; ring
  have hQ0_param : ∀ (φ : ℝ) (p : StiefelV2 k),
      (fkmQ0 k).val (quarticFKMParam k (φ, p)) =
        ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * ((fkmR1 k) ^ 2 - (fkmR2 k) ^ 2) ∧
      (fkmQ0 k).val (sphereUnitNormalVec (quarticFKMPhi k) (quarticFKMParam k (φ, p))) =
        -(((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * ((fkmR1 k) ^ 2 - (fkmR2 k) ^ 2)) := by
    intro φ p
    constructor
    · rw [(fkmQ0_val_grad k _).1]
      unfold quarticFKMParam
      rw [fkmLeft_fkmJoin_eq, fkmRight_fkmJoin_eq]
      have hz : (fun i => Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i) =
          (fun i => (Real.cos φ * fkmR1 k) * p.1.1 i + (-Real.sin φ * fkmR2 k) * p.1.2 i) := by
        funext i; ring
      have hw : (fun i => Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i) =
          (fun i => (Real.sin φ * fkmR1 k) * p.1.1 i + (Real.cos φ * fkmR2 k) * p.1.2 i) := by
        funext i; ring
      rw [hz, hw, hbilin_norm, hbilin_norm]; ring
    · rw [quarticFKM1k_unitNormal_param hk φ p, (fkmQ0_val_grad k _).1,
        fkmLeft_fkmJoin_eq, fkmRight_fkmJoin_eq]
      have hz : (fun i => -Real.cos φ * fkmR2 k * p.1.1 i - Real.sin φ * fkmR1 k * p.1.2 i) =
          (fun i => (-Real.cos φ * fkmR2 k) * p.1.1 i + (-Real.sin φ * fkmR1 k) * p.1.2 i) := by
        funext i; ring
      have hw : (fun i => -Real.sin φ * fkmR2 k * p.1.1 i + Real.cos φ * fkmR1 k * p.1.2 i) =
          (fun i => (-Real.sin φ * fkmR2 k) * p.1.1 i + (Real.cos φ * fkmR1 k) * p.1.2 i) := by
        funext i; ring
      rw [hz, hw, hbilin_norm, hbilin_norm]; ring
  have hQ1_param : ∀ (φ : ℝ) (p : StiefelV2 k),
      (fkmQ1 k).val (quarticFKMParam k (φ, p)) =
        2 * Real.cos φ * Real.sin φ * ((fkmR1 k) ^ 2 - (fkmR2 k) ^ 2) ∧
      (fkmQ1 k).val (sphereUnitNormalVec (quarticFKMPhi k) (quarticFKMParam k (φ, p))) =
        -(2 * Real.cos φ * Real.sin φ * ((fkmR1 k) ^ 2 - (fkmR2 k) ^ 2)) := by
    intro φ p
    constructor
    · rw [(fkmQ1_val_grad k _).1]
      unfold quarticFKMParam
      rw [fkmLeft_fkmJoin_eq, fkmRight_fkmJoin_eq]
      have hz : (fun i => Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i) =
          (fun i => (Real.cos φ * fkmR1 k) * p.1.1 i + (-Real.sin φ * fkmR2 k) * p.1.2 i) := by
        funext i; ring
      have hw : (fun i => Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i) =
          (fun i => (Real.sin φ * fkmR1 k) * p.1.1 i + (Real.cos φ * fkmR2 k) * p.1.2 i) := by
        funext i; ring
      rw [hz, hw, hbilin_dot]; ring
    · rw [quarticFKM1k_unitNormal_param hk φ p, (fkmQ1_val_grad k _).1,
        fkmLeft_fkmJoin_eq, fkmRight_fkmJoin_eq]
      have hz : (fun i => -Real.cos φ * fkmR2 k * p.1.1 i - Real.sin φ * fkmR1 k * p.1.2 i) =
          (fun i => (-Real.cos φ * fkmR2 k) * p.1.1 i + (-Real.sin φ * fkmR1 k) * p.1.2 i) := by
        funext i; ring
      have hw : (fun i => -Real.sin φ * fkmR2 k * p.1.1 i + Real.cos φ * fkmR1 k * p.1.2 i) =
          (fun i => (-Real.sin φ * fkmR2 k) * p.1.1 i + (Real.cos φ * fkmR1 k) * p.1.2 i) := by
        funext i; ring
      rw [hz, hw, hbilin_dot]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- PDE for `fkmQ0 k`:
    intro x hx1 hx0
    obtain ⟨⟨φ, p⟩, rfl⟩ := exists_quarticFKMParam_eq hk hx1 hx0
    let xₚ := quarticFKMParam k (φ, p)
    let ν := sphereUnitNormalVec (quarticFKMPhi k) xₚ
    have htr : (∑ a : Fin (2 * k + 4), (fkmQ0 k).hess xₚ a a) = 0 := by
      rw [fkm_sum_split k]
      dsimp [fkmQ0, symmQuadAmbientFunction, fkmLeftIdx, fkmRightIdx]
      have hl : (∑ i : Fin (k + 2),
          (2 : ℝ) * (if (⟨i.1, by omega⟩ : Fin (2 * k + 4)) = ⟨i.1, by omega⟩ then
            (if i.1 < k + 2 then (1 : ℝ) else -1) else 0)) =
          ∑ _i : Fin (k + 2), (2 : ℝ) :=
        Finset.sum_congr rfl (fun i _ => by simp [i.2])
      have hr : (∑ i : Fin (k + 2),
          (2 : ℝ) * (if (⟨k + 2 + i.1, by omega⟩ : Fin (2 * k + 4)) = ⟨k + 2 + i.1, by omega⟩ then
            (if k + 2 + i.1 < k + 2 then (1 : ℝ) else -1) else 0)) =
          -(∑ _i : Fin (k + 2), (2 : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hlt : ¬ (k + 2 + i.1 < k + 2) := by omega
        simp [hlt]
      rw [hl, hr]; ring
    have hqx1 : (∑ a, ∑ b, xₚ a * (fkmQ0 k).hess xₚ a b * xₚ b) = 2 * (fkmQ0 k).val xₚ := by
      unfold fkmQ0; exact (symmQuad_hess_quad_and_euler _ _ xₚ xₚ).1
    have hqν : (∑ a, ∑ b, ν a * (fkmQ0 k).hess xₚ a b * ν b) = 2 * (fkmQ0 k).val ν := by
      unfold fkmQ0; exact (symmQuad_hess_quad_and_euler _ _ xₚ ν).1
    have hqx2 : (∑ a, (fkmQ0 k).grad xₚ a * xₚ a) = 2 * (fkmQ0 k).val xₚ := by
      unfold fkmQ0; exact (symmQuad_hess_quad_and_euler _ _ xₚ xₚ).2
    change minimalSurfaceLaplaceBeltrami (quarticFKMPhi k) (fkmQ0 k) xₚ +
      (4 * ((k : ℝ) + 1)) * (fkmQ0 k).val xₚ = 0
    unfold minimalSurfaceLaplaceBeltrami
    change (((∑ a, (fkmQ0 k).hess xₚ a a) -
        (∑ a, ∑ b, xₚ a * (fkmQ0 k).hess xₚ a b * xₚ b) -
        (∑ a, ∑ b, ν a * (fkmQ0 k).hess xₚ a b * ν b)) -
        ((2 * k + 2 : ℕ) : ℝ) * (∑ a, (fkmQ0 k).grad xₚ a * xₚ a)) +
      (4 * ((k : ℝ) + 1)) * (fkmQ0 k).val xₚ = 0
    rw [htr, hqx1, hqν, hqx2, hdim_cast]
    have hν_val : (fkmQ0 k).val ν = -(fkmQ0 k).val xₚ := by
      dsimp [ν, xₚ]
      rw [(hQ0_param φ p).1, (hQ0_param φ p).2]
    rw [hν_val]; ring
  · -- PDE for `fkmQ1 k`:
    intro x hx1 hx0
    obtain ⟨⟨φ, p⟩, rfl⟩ := exists_quarticFKMParam_eq hk hx1 hx0
    let xₚ := quarticFKMParam k (φ, p)
    let ν := sphereUnitNormalVec (quarticFKMPhi k) xₚ
    have htr : (∑ a : Fin (2 * k + 4), (fkmQ1 k).hess xₚ a a) = 0 := by
      refine Finset.sum_eq_zero (fun a _ => ?_)
      dsimp [fkmQ1, symmQuadAmbientFunction]
      have hne : a ≠ fkmFlipIdx k a := by
        intro h
        have hv := congrArg Fin.val h
        unfold fkmFlipIdx at hv
        by_cases ha : a.1 < k + 2
        · simp [ha] at hv
        · simp [ha] at hv; omega
      simp [hne]
    have hqx1 : (∑ a, ∑ b, xₚ a * (fkmQ1 k).hess xₚ a b * xₚ b) = 2 * (fkmQ1 k).val xₚ := by
      unfold fkmQ1; exact (symmQuad_hess_quad_and_euler _ _ xₚ xₚ).1
    have hqν : (∑ a, ∑ b, ν a * (fkmQ1 k).hess xₚ a b * ν b) = 2 * (fkmQ1 k).val ν := by
      unfold fkmQ1; exact (symmQuad_hess_quad_and_euler _ _ xₚ ν).1
    have hqx2 : (∑ a, (fkmQ1 k).grad xₚ a * xₚ a) = 2 * (fkmQ1 k).val xₚ := by
      unfold fkmQ1; exact (symmQuad_hess_quad_and_euler _ _ xₚ xₚ).2
    change minimalSurfaceLaplaceBeltrami (quarticFKMPhi k) (fkmQ1 k) xₚ +
      (4 * ((k : ℝ) + 1)) * (fkmQ1 k).val xₚ = 0
    unfold minimalSurfaceLaplaceBeltrami
    change (((∑ a, (fkmQ1 k).hess xₚ a a) -
        (∑ a, ∑ b, xₚ a * (fkmQ1 k).hess xₚ a b * xₚ b) -
        (∑ a, ∑ b, ν a * (fkmQ1 k).hess xₚ a b * ν b)) -
        ((2 * k + 2 : ℕ) : ℝ) * (∑ a, (fkmQ1 k).grad xₚ a * xₚ a)) +
      (4 * ((k : ℝ) + 1)) * (fkmQ1 k).val xₚ = 0
    rw [htr, hqx1, hqν, hqx2, hdim_cast]
    have hν_val : (fkmQ1 k).val ν = -(fkmQ1 k).val xₚ := by
      dsimp [ν, xₚ]
      rw [(hQ1_param φ p).1, (hQ1_param φ p).2]
    rw [hν_val]; ring
  · -- Non-vanishing of `fkmQ0 k` at `(0, stiefelBaseFrame k)`:
    refine ⟨quarticFKMCarrierParam k hk (0, stiefelBaseFrame k), ?_⟩
    change (fkmQ0 k).val (quarticFKMParam k (0, stiefelBaseFrame k)) ≠ 0
    rw [(hQ0_param 0 (stiefelBaseFrame k)).1, hr_diff, Real.cos_zero, Real.sin_zero]
    linarith [hg_pos]
  · -- Non-vanishing of `fkmQ1 k` at `(π / 4, stiefelBaseFrame k)`:
    refine ⟨quarticFKMCarrierParam k hk (Real.pi / 4, stiefelBaseFrame k), ?_⟩
    change (fkmQ1 k).val (quarticFKMParam k (Real.pi / 4, stiefelBaseFrame k)) ≠ 0
    rw [(hQ1_param (Real.pi / 4) (stiefelBaseFrame k)).1, hr_diff]
    have h2cs : 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 := by
      have h := Real.sin_two_mul (Real.pi / 4)
      have hpi2 : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
      rw [hpi2, Real.sin_pi_div_two] at h
      linarith
    rw [h2cs, one_mul]
    exact ne_of_gt hg_pos

/-- **Unconditional Second Distinct Positive Eigenvalue `λ_next = 2n` for the Infinite Quartic
`(1, k)` FKM Family (`∀ k ≥ 1`, New for All `k ≥ 2`)**:
Resolves the Solomon second-eigenvalue question (whether B. Solomon's 1992 eigenvalue `2n` is the
second distinct positive eigenvalue `λ_next`, highlighted in J. Ge `arXiv:1910.12229v1`, 2019, p. 3
following Problem 2 and providing partial progress toward Problem 2's full-spectrum question) across
the entire `(1, k)` quartic FKM family:
`λ_next(M_{1,k}^{2k+2}) = 4(k + 1) = 2(2k + 2) = 2n`. -/
theorem quarticFKM1k_secondDistinctEigenvalue (k : ℕ) (hk : 1 ≤ k) :
    secondDistinctEigenvalue (quarticFKM1k k hk) = 4 * ((k : ℝ) + 1) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hQ0_eig, _, hQ0_ne, _⟩ := quarticFKM1k_clifford_quadratics_eigenfunctions k hk
  have hQ0_carrier : ∀ p : (quarticFKM1k k hk).carrier,
      minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (fkmQ0 k) p.1 +
        (4 * ((k : ℝ) + 1)) * (fkmQ0 k).val p.1 = 0 :=
    fun p => hQ0_eig p.1 p.2.1 p.2.2
  obtain ⟨hmean_mul, horth_mul, hdir_eq⟩ :=
    minimalSurface_eigenfunction_green_props (quarticFKM1k k hk) (fkmQ0 k)
      (4 * ((k : ℝ) + 1)) hQ0_carrier
  have h4k1_ne : (4 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have hdiff_ne : (4 * ((k : ℝ) + 1)) - ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by
    have : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rw [this]; linarith only [hk_real]
  have hQ0_cont : ContinuousOn (fkmQ0 k).val (regularOpenSet (quarticFKM1k k hk).Phi) :=
    (fkmQ0 k).continuous_val.continuousOn
  have hQ0_part : HasContPartialsOn (regularOpenSet (quarticFKM1k k hk).Phi)
      (fkmQ0 k).val (fkmQ0 k).grad :=
    twiceDiff_val_hasContPartialsOn (fkmQ0 k) (regularOpenSet (quarticFKM1k k hk).Phi)
  have hQ0_L2_pos :
      0 < (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
        (fun p : (quarticFKM1k k hk).carrier => ((fkmQ0 k).val p.1) ^ 2)
        (pcont_sq (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) hQ0_cont)) :=
    minimalSurface_sq_integral_pos_of_exists_ne_zero (quarticFKM1k k hk)
      (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) hQ0_cont) hQ0_ne
  have hmem : 4 * ((k : ℝ) + 1) ∈ secondDistinctRayleighQuotientSet (quarticFKM1k k hk) := by
    refine ⟨(fkmQ0 k).val, (fkmQ0 k).grad, hQ0_cont, hQ0_part,
      (mul_eq_zero.mp hmean_mul).resolve_left h4k1_ne,
      fun a => (mul_eq_zero.mp (horth_mul a)).resolve_left hdiff_ne,
      hQ0_L2_pos, ?_⟩
    rw [hdir_eq, mul_div_cancel_right₀ (4 * ((k : ℝ) + 1)) (ne_of_gt hQ0_L2_pos)]
  exact secondDistinctEigenvalue_eq_of_lower_and_mem (quarticFKM1k k hk) hmem
    (fun _ _ huCont hdu hmean horth =>
      quarticFKM1k_rayleigh_next_lower hk huCont hdu hmean horth)

/-- **Ambient-`C²` PDE Eigenvalue Spectrum Gap Trichotomy on `M_{1,k}^{2k+2}` (`∀ k ≥ 1`)**:
Every non-zero eigenfunction `Δ_{M_{1,k}} f + λ f = 0` on `M_{1,k}^{2k+2}` represented by a global
`C²` ambient extension `f : TwiceDiffAmbientFunction (2 * k + 4)` on `ℝ^{2k+4}` (note that every
smooth intrinsic eigenfunction on a compact smooth embedded hypersurface admits a smooth ambient
extension) satisfies `λ = 0 ∨ λ = 2k + 2 ∨ 4(k + 1) ≤ λ`, excluding eigenvalues in `(0, 2k + 2)` and
`(2k + 2, 4k + 4)`. -/
theorem quarticFKM1k_eigenvalue_spectrum_gap (k : ℕ) (hk : 1 ≤ k)
    (f : TwiceDiffAmbientFunction (2 * k + 4)) (lam : ℝ)
    (hne : ∃ p : (quarticFKM1k k hk).carrier, f.val p.1 ≠ 0)
    (heig : ∀ p : (quarticFKM1k k hk).carrier,
      minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi f p.1 + lam * f.val p.1 = 0) :
    lam = 0 ∨ lam = ((2 * k + 2 : ℕ) : ℝ) ∨ 4 * ((k : ℝ) + 1) ≤ lam := by
  by_cases h0 : lam = 0
  · exact Or.inl h0
  · by_cases h1 : lam = ((2 * k + 2 : ℕ) : ℝ)
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨hmean_mul, horth_mul, hdir_eq⟩ :=
        minimalSurface_eigenfunction_green_props (quarticFKM1k k hk) f lam heig
      have hf_cont : ContinuousOn f.val (regularOpenSet (quarticFKM1k k hk).Phi) :=
        f.continuous_val.continuousOn
      have hf_part : HasContPartialsOn (regularOpenSet (quarticFKM1k k hk).Phi) f.val f.grad :=
        twiceDiff_val_hasContPartialsOn f (regularOpenSet (quarticFKM1k k hk).Phi)
      have hmean :
          (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
            (fun p : (quarticFKM1k k hk).carrier => f.val p.1)
            (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) hf_cont) = 0 :=
        (mul_eq_zero.mp hmean_mul).resolve_left h0
      have horth : ∀ a : Fin (2 * k + 4),
          (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
            (fun p : (quarticFKM1k k hk).carrier => p.1 a * f.val p.1)
            (pcont_mul (pcont_carrier_coord (quarticFKM1k k hk) a)
              (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) hf_cont)) = 0 :=
        fun a => (mul_eq_zero.mp (horth_mul a)).resolve_left (sub_ne_zero.mpr h1)
      have hL2_pos :
          0 < (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval
            (fun p : (quarticFKM1k k hk).carrier => (f.val p.1) ^ 2)
            (pcont_sq (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) hf_cont)) :=
        minimalSurface_sq_integral_pos_of_exists_ne_zero (quarticFKM1k k hk)
          (continuous_on_carrier_of_regularOpenSet (quarticFKM1k k hk) hf_cont) hne
      have hlow := quarticFKM1k_rayleigh_next_lower hk hf_cont hf_part hmean horth
      rw [hdir_eq] at hlow
      exact le_of_mul_le_mul_right hlow hL2_pos

end TruthMines.YauMinimalHypersurfaceEigenvalue
