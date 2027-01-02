/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.LinearAlgebra.NonnegativeMatrices.Statement
import TruthMines.LinearAlgebra.NonnegativeMatrices.Proof.CollatzWielandt
import TruthMines.LinearAlgebra.NonnegativeMatrices.Proof.IrreducibleSpectral
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Perron–Frobenius Theorem for Primitive Matrices and Ergodic Convergence

This module establishes the spectral dominance and ergodic convergence theorems for primitive
nonnegative matrices, building directly on Mathlib's `Matrix.IsPrimitive` and Gelfand's spectral
radius formula (`spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius`):

* **Strict spectral dominance (`norm_lt_perronRoot_of_isPrimitive`):** Every complex eigenvalue
  `μ ≠ (perronRoot A : ℂ)` of a primitive matrix `A` satisfies `‖μ‖ < perronRoot A` (and in
  particular this holds for every entrywise strictly positive matrix).
* **Spectral-radius contraction (`tendsto_pow_zero_of_eigenvalues_norm_lt_one`):** If every complex
  eigenvalue of a real matrix `M` has modulus `< 1`, then `M ^ k → 0` as `k → ∞`.
* **Rank-1 ergodic convergence (`tendsto_inv_perronRoot_pow_smul_pow`):** For a primitive matrix `A`
  with normalized positive right/left Perron eigenvectors `v, w` (`w ⬝ᵥ v = 1`),
  `(perronRoot A)⁻¹ ^ k • A ^ k → Matrix.vecMulVec v w` as `k → ∞`.
* **Primitive Markov chain convergence (`existsUnique_stationary_of_isIrreducible_rowStochastic`,
  `tendsto_pow_of_isPrimitive_rowStochastic`):** Every irreducible row-stochastic matrix has Perron
  root `1` and a unique stationary probability distribution `π` (strictly positive); if `A` is
  primitive, then `A ^ k → fun _ j => π j` as `k → ∞`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Chapter 8, Theorems 8.2.11 and 8.5.1.
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (2006),
  Chapter 1, Theorem 1.2.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Filter Topology

namespace TruthMines.LinearAlgebra.NonnegativeMatrices

variable {n : Type*} [Fintype n] [DecidableEq n]

section StrictSpectralDominance

omit [DecidableEq n] in
/-- Equality case of the complex triangle inequality: if `‖∑ j, u j‖ = ∑ j, ‖u j‖` and every
summand `u j` is nonzero, then all `u j` share a common unit complex phase `α`. -/
private lemma complex_eq_phase_mul_norm_of_norm_sum_eq_sum_norm [Nonempty n]
    {u : n → ℂ} (hu : ∀ j, u j ≠ 0) (hsum : ‖∑ j, u j‖ = ∑ j, ‖u j‖) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ j, u j = α * (‖u j‖ : ℂ) := by
  let S : ℂ := ∑ j, u j
  have hS_pos : 0 < ‖S‖ := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    rw [hsum]
    exact lt_of_lt_of_le (norm_pos_iff.mpr (hu j₀))
      (Finset.single_le_sum (fun j _ => norm_nonneg (u j)) (Finset.mem_univ j₀))
  have hS_ne : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hS_pos)
  let α : ℂ := S / (‖S‖ : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    simp [α, Complex.norm_real, div_self (ne_of_gt hS_pos)]
  have hstar_mul_S : starRingEnd ℂ α * S = (‖S‖ : ℂ) := by
    have hconj : starRingEnd ℂ S * S = ((‖S‖ : ℂ) ^ 2) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
    simp only [α, map_div₀, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, hconj, sq, mul_div_cancel_right₀ _ hS_ne]
  have hα_mul_star : α * starRingEnd ℂ α = 1 := by
    rw [Complex.mul_conj', hα_norm]
    norm_num
  have hre_le : ∀ j ∈ (Finset.univ : Finset n), (starRingEnd ℂ α * u j).re ≤ ‖u j‖ := by
    intro j _
    calc (starRingEnd ℂ α * u j).re
        ≤ ‖starRingEnd ℂ α * u j‖ := Complex.re_le_norm _
      _ = ‖starRingEnd ℂ α‖ * ‖u j‖ := norm_mul _ _
      _ = ‖u j‖ := by rw [Complex.norm_conj, hα_norm, one_mul]
  have hsum_re : ∑ j : n, (starRingEnd ℂ α * u j).re = ∑ j : n, ‖u j‖ := by
    rw [← Complex.re_sum, ← Finset.mul_sum]
    change (starRingEnd ℂ α * S).re = ∑ j : n, ‖u j‖
    rw [hstar_mul_S, Complex.ofReal_re]
    exact hsum
  have hre_eq : ∀ j : n, (starRingEnd ℂ α * u j).re = ‖u j‖ := by
    intro j
    exact (Finset.sum_eq_sum_iff_of_le hre_le).mp hsum_re j (Finset.mem_univ j)
  refine ⟨α, hα_norm, fun j => ?_⟩
  set w : ℂ := starRingEnd ℂ α * u j
  have hw_norm : ‖w‖ = ‖u j‖ := by
    simp [w, hα_norm]
  have hw_re : w.re = ‖w‖ := by rw [hw_norm]; exact hre_eq j
  have hw_im : w.im = 0 := by
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hw_re] at hsq
    nlinarith
  have hw_eq : w = (‖u j‖ : ℂ) := by
    apply Complex.ext
    · exact hre_eq j
    · simpa using hw_im
  calc u j = 1 * u j := (one_mul _).symm
    _ = (α * starRingEnd ℂ α) * u j := by rw [hα_mul_star]
    _ = α * w := by rw [mul_assoc]
    _ = α * (‖u j‖ : ℂ) := by rw [hw_eq]

private lemma map_pow_mulVec_of_eigenvector {A : Matrix n n ℝ} {μ : ℂ} {z : n → ℂ}
    (heig : (A.map Complex.ofReal) *ᵥ z = μ • z) (k : ℕ) :
    ((A ^ k).map Complex.ofReal) *ᵥ z = μ ^ k • z := by
  induction k with
  | zero =>
    have h1 : ((1 : Matrix n n ℝ).map Complex.ofReal) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp [h1]
  | succ m ih =>
    have hmul : ((A ^ (m + 1)).map Complex.ofReal) =
        (A.map Complex.ofReal) * ((A ^ m).map Complex.ofReal) := by
      rw [pow_succ']
      exact Matrix.map_mul (f := Complex.ofRealHom)
    rw [hmul, ← mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, pow_succ]

private lemma pow_mulVec_of_eigenvector {A : Matrix n n ℝ} {ρ : ℝ} {x : n → ℝ}
    (heig : A *ᵥ x = ρ • x) (k : ℕ) :
    (A ^ k) *ᵥ x = ρ ^ k • x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, pow_succ]

/-- An entrywise strictly positive matrix is primitive (with exponent `1`). -/
lemma isPrimitive_of_pos_entries {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) :
    A.IsPrimitive :=
  ⟨fun i j => le_of_lt (hA i j), 1, Nat.zero_lt_one, by simpa using hA⟩

/-- **Strict spectral dominance for primitive matrices:** Every complex eigenvalue
`μ ≠ (perronRoot A : ℂ)` of `A.map Complex.ofReal` has modulus strictly less than `perronRoot A`. -/
theorem norm_lt_perronRoot_of_isPrimitive [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    {μ : ℂ} {z : n → ℂ} (hz : z ≠ 0) (heig : (A.map Complex.ofReal) *ᵥ z = μ • z)
    (hne : μ ≠ (perronRoot A : ℂ)) :
    ‖μ‖ < perronRoot A := by
  have hirr : A.IsIrreducible := hA.isIrreducible
  have hle : ‖μ‖ ≤ perronRoot A := norm_le_perronRoot_of_eigenvalue hirr hz heig
  rcases lt_or_eq_of_le hle with hlt | hnorm
  · exact hlt
  · exfalso
    obtain ⟨hAx, hx_pos⟩ := norm_eq_perronRoot_imp_abs_eigenvector hirr hz heig hnorm
    obtain ⟨k, _, hk_pos⟩ := hA.exists_pos_pow
    obtain ⟨i₀⟩ := ‹Nonempty n›
    let x : n → ℝ := fun j => ‖z j‖
    have hAkx : (A ^ k) *ᵥ x = perronRoot A ^ k • x := pow_mulVec_of_eigenvector hAx k
    have hAkz : ((A ^ k).map Complex.ofReal) *ᵥ z = μ ^ k • z :=
      map_pow_mulVec_of_eigenvector heig k
    let u : n → ℂ := fun j => (((A ^ k) i₀ j : ℝ) : ℂ) * z j
    have hu_ne : ∀ j, u j ≠ 0 := fun j =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hk_pos i₀ j)))
        (norm_ne_zero_iff.mp (ne_of_gt (hx_pos j)))
    have hnorm_sum : ‖∑ j, u j‖ = ∑ j, ‖u j‖ := by
      have hLHS : ‖∑ j, u j‖ = perronRoot A ^ k * x i₀ := by
        have hi₀ : ∑ j, u j = μ ^ k * z i₀ := by
          simpa [u, mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] using
            congrFun hAkz i₀
        rw [hi₀, norm_mul, norm_pow, hnorm]
      have hRHS : ∑ j, ‖u j‖ = perronRoot A ^ k * x i₀ := by
        have hi₀ : ∑ j, (A ^ k) i₀ j * x j = perronRoot A ^ k * x i₀ := by
          simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hAkx i₀
        rw [← hi₀]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hk_pos i₀ j)), x]
      rw [hLHS, hRHS]
    obtain ⟨α, _, hα⟩ := complex_eq_phase_mul_norm_of_norm_sum_eq_sum_norm hu_ne hnorm_sum
    have hz_eq : z = α • fun j => (x j : ℂ) := by
      funext j
      have hj := hα j
      simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hk_pos i₀ j)),
        Complex.ofReal_mul] at hj
      have hposC : (((A ^ k) i₀ j : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hk_pos i₀ j))
      have hj' : (((A ^ k) i₀ j : ℝ) : ℂ) * z j =
          (((A ^ k) i₀ j : ℝ) : ℂ) * (α * (x j : ℂ)) := by
        simpa [mul_left_comm, mul_comm, mul_assoc, x] using hj
      exact mul_left_cancel₀ hposC hj'
    have hAz_eq : (A.map Complex.ofReal) *ᵥ z = (perronRoot A : ℂ) • z := by
      rw [hz_eq, mulVec_smul]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply]
      have hi : ∑ j, A i j * x j = perronRoot A * x i := by
        simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hAx i
      have hsumC : ∑ j, (A i j : ℂ) * (x j : ℂ) = (perronRoot A : ℂ) * (x i : ℂ) := by
        calc ∑ j, (A i j : ℂ) * (x j : ℂ)
            = ((∑ j, A i j * x j : ℝ) : ℂ) := by push_cast; rfl
          _ = ((perronRoot A * x i : ℝ) : ℂ) := by rw [hi]
          _ = (perronRoot A : ℂ) * (x i : ℂ) := by push_cast; rfl
      rw [hsumC]
      ring
    have hμz : μ • z = (perronRoot A : ℂ) • z := heig.symm.trans hAz_eq
    have hi₀ := congrFun hμz i₀
    simp only [Pi.smul_apply, smul_eq_mul] at hi₀
    exact hne (mul_right_cancel₀ (norm_ne_zero_iff.mp (ne_of_gt (hx_pos i₀))) hi₀)

/-- Spectrum version of strict spectral dominance for primitive matrices. -/
theorem norm_lt_perronRoot_of_mem_spectrum_of_isPrimitive [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsPrimitive) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal))
    (hne : μ ≠ (perronRoot A : ℂ)) :
    ‖μ‖ < perronRoot A := by
  obtain ⟨z, hz0, heig⟩ := (mem_spectrum_iff_exists_eigenvector (A.map Complex.ofReal) μ).mp hμ
  exact norm_lt_perronRoot_of_isPrimitive hA hz0 heig hne

/-- Strict spectral dominance for entrywise strictly positive matrices. -/
theorem norm_lt_perronRoot_of_pos_entries [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 < A i j) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal))
    (hne : μ ≠ (perronRoot A : ℂ)) :
    ‖μ‖ < perronRoot A :=
  norm_lt_perronRoot_of_mem_spectrum_of_isPrimitive (isPrimitive_of_pos_entries hA) hμ hne

end StrictSpectralDominance

section SpectralContraction

private lemma continuousLinearMap_pow_apply (M : Matrix n n ℂ) (k : ℕ) (z : n → ℂ) :
    ((M.toLin'.toContinuousLinearMap ^ k) z) = (M ^ k) *ᵥ z := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', ← mulVec_mulVec]
    change M.toLin'.toContinuousLinearMap ((M.toLin'.toContinuousLinearMap ^ m) z) = _
    rw [ih]
    simp [Matrix.toLin'_apply]

private lemma mem_spectrum_clm_imp_eigenvalue (M : Matrix n n ℂ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M.toLin'.toContinuousLinearMap) :
    ∃ z : n → ℂ, z ≠ 0 ∧ M *ᵥ z = μ • z := by
  let L : (n → ℂ) →ₗ[ℂ] (n → ℂ) := μ • LinearMap.id - M.toLin'
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hbij : Function.Bijective L :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) := LinearEquiv.ofBijective L hbij
    let ec : (n → ℂ) ≃L[ℂ] (n → ℂ) := e.toContinuousLinearEquiv
    have hunit : IsUnit (ec : (n → ℂ) →L[ℂ] (n → ℂ)) := by
      refine ⟨⟨ec, ec.symm, ?_, ?_⟩, rfl⟩
      · ext x; simp
      · ext x; simp
    have heq : (ec : (n → ℂ) →L[ℂ] (n → ℂ)) =
        algebraMap ℂ ((n → ℂ) →L[ℂ] (n → ℂ)) μ - M.toLin'.toContinuousLinearMap := by
      ext x
      simp [ec, e, L]
    rw [heq] at hunit
    exact hμ hunit
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hz_mem
  refine ⟨z, hz0, ?_⟩
  have hsub : μ • z - M *ᵥ z = 0 := by
    simpa [L, Matrix.toLin'_apply] using hz_mem
  exact (sub_eq_zero.mp hsub).symm

/-- **Spectral-radius contraction:** If every complex eigenvalue `μ` of `M.map Complex.ofReal`
satisfies `‖μ‖ < 1`, then `M ^ k → 0` as `k → ∞` (in the standard product topology on
`Matrix n n ℝ`). -/
theorem tendsto_pow_zero_of_eigenvalues_norm_lt_one [Nonempty n] {M : Matrix n n ℝ}
    (hspec : ∀ μ : ℂ, ∀ z : n → ℂ, z ≠ 0 → (M.map Complex.ofReal) *ᵥ z = μ • z → ‖μ‖ < 1) :
    Tendsto (fun k : ℕ => M ^ k) atTop (𝓝 0) := by
  let MC : Matrix n n ℂ := M.map Complex.ofReal
  let T : (n → ℂ) →L[ℂ] (n → ℂ) := MC.toLin'.toContinuousLinearMap
  have hT_nt : Nontrivial ((n → ℂ) →L[ℂ] (n → ℂ)) := by
    refine ⟨0, ContinuousLinearMap.id ℂ (n → ℂ), fun h => ?_⟩
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have := congrFun (congrArg (fun f => f (fun _ => (1 : ℂ))) h) i₀
    norm_num at this
  have hsr_lt : spectralRadius ℂ T < 1 := by
    have hlt : ∀ μ ∈ spectrum ℂ T, ‖μ‖₊ < (1 : NNReal) := by
      intro μ hμ
      obtain ⟨z, hz0, heig⟩ := mem_spectrum_clm_imp_eigenvalue MC hμ
      exact_mod_cast hspec μ z hz0 heig
    simpa using spectrum.spectralRadius_lt_of_forall_lt T (r := 1) hlt
  have hsr_ne_top : spectralRadius ℂ T ≠ ⊤ := ne_top_of_lt hsr_lt
  let s : ℝ := (spectralRadius ℂ T).toReal
  have hs_nonneg : 0 ≤ s := ENNReal.toReal_nonneg
  have hs_lt_one : s < 1 := by
    have := (ENNReal.toReal_lt_toReal hsr_ne_top ENNReal.one_ne_top).mpr hsr_lt
    simpa [s] using this
  let r : ℝ := (s + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hsr_lt_r : spectralRadius ℂ T < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hsr_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp [r]; linarith)
  have hgelf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have hev_lt : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (‖T ^ k‖ ^ (1 / k : ℝ)) < ENNReal.ofReal r :=
    hgelf.eventually (Iio_mem_nhds hsr_lt_r)
  have hev_bound : ∀ᶠ k : ℕ in atTop, ‖T ^ k‖ ≤ r ^ k := by
    filter_upwards [hev_lt, eventually_ge_atTop 1] with k hk hk1
    have hbase : ‖T ^ k‖ ^ (1 / k : ℝ) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hpow : (‖T ^ k‖ ^ (1 / k : ℝ)) ^ (k : ℝ) ≤ r ^ (k : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (le_of_lt hbase) (le_of_lt hk_pos)
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (ne_of_gt hk_pos), Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow
  have hT_tendsto : Tendsto (fun k : ℕ => ‖T ^ k‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) hev_bound
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr_pos) hr_lt_one)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hmap_pow : ∀ k : ℕ, (M ^ k).map Complex.ofReal = MC ^ k := by
    intro k
    induction k with
    | zero =>
      ext a b
      by_cases hab : a = b <;> simp [hab]
    | succ m ih =>
      rw [pow_succ', pow_succ', ← ih]
      exact Matrix.map_mul (f := Complex.ofRealHom)
  have hentry_le : ∀ k : ℕ, ‖(M ^ k) i j‖ ≤ ‖T ^ k‖ * ‖Pi.single (M := fun _ => ℂ) j (1 : ℂ)‖ := by
    intro k
    have heq : ((M ^ k) i j : ℂ) = ((T ^ k) (Pi.single (M := fun _ => ℂ) j (1 : ℂ))) i := by
      rw [continuousLinearMap_pow_apply, ← hmap_pow k]
      simp [mulVec, dotProduct, Matrix.map_apply, Pi.single_apply]
    calc ‖(M ^ k) i j‖ = ‖((M ^ k) i j : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖((T ^ k) (Pi.single (M := fun _ => ℂ) j (1 : ℂ))) i‖ := by rw [heq]
      _ ≤ ‖(T ^ k) (Pi.single (M := fun _ => ℂ) j (1 : ℂ))‖ := norm_le_pi_norm _ i
      _ ≤ ‖T ^ k‖ * ‖Pi.single (M := fun _ => ℂ) j (1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
  have hnorm_zero : Tendsto (fun k : ℕ => ‖(M ^ k) i j‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => norm_nonneg _) hentry_le ?_
    simpa using hT_tendsto.mul_const ‖Pi.single (M := fun _ => ℂ) j (1 : ℂ)‖
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

end SpectralContraction

section ErgodicConvergence

variable [Nonempty n]

/-- Every irreducible nonnegative matrix admits a pair of strictly positive right and left Perron
eigenvectors `v, w > 0` normalized by `w ⬝ᵥ v = 1`. -/
theorem exists_normalized_perron_eigenvectors {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    ∃ v w : n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      A *ᵥ v = perronRoot A • v ∧ w ᵥ* A = perronRoot A • w ∧ w ⬝ᵥ v = 1 := by
  obtain ⟨v, hv_pos, hv_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  obtain ⟨w₀, hw₀_pos, hw₀_eig⟩ := exists_pos_left_eigenvector_of_isIrreducible hA
  have hdot_pos : 0 < w₀ ⬝ᵥ v := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    rw [dotProduct]
    exact lt_of_lt_of_le (mul_pos (hw₀_pos i₀) (hv_pos i₀))
      (Finset.single_le_sum
        (fun i _ => mul_nonneg (le_of_lt (hw₀_pos i)) (le_of_lt (hv_pos i))) (Finset.mem_univ i₀))
  let w : n → ℝ := (w₀ ⬝ᵥ v)⁻¹ • w₀
  refine ⟨v, w, hv_pos, fun i => mul_pos (inv_pos.mpr hdot_pos) (hw₀_pos i), hv_eig, ?_, ?_⟩
  · dsimp only [w]
    rw [smul_vecMul, hw₀_eig, smul_comm]
  · dsimp only [w]
    rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hdot_pos)]

omit [DecidableEq n] [Nonempty n] in
private lemma vecMulVec_mul_vecMulVec {v w : n → ℝ} (hwv : w ⬝ᵥ v = 1) :
    Matrix.vecMulVec v w * Matrix.vecMulVec v w = Matrix.vecMulVec v w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have h : ∑ l, v i * w l * (v l * w j) = v i * (w ⬝ᵥ v) * w j := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h, hwv, mul_one]

omit [DecidableEq n] [Nonempty n] in
private lemma mul_vecMulVec_of_eigenvector {A : Matrix n n ℝ} {v w : n → ℝ} {ρ : ℝ}
    (hv : A *ᵥ v = ρ • v) :
    A * Matrix.vecMulVec v w = ρ • Matrix.vecMulVec v w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  have hi : ∑ l, A i l * v l = ρ * v i := by
    simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hv i
  calc ∑ l, A i l * (v l * w j)
      = (∑ l, A i l * v l) * w j := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ρ * (v i * w j) := by rw [hi]; ring

omit [DecidableEq n] [Nonempty n] in
private lemma vecMulVec_mul_of_left_eigenvector {A : Matrix n n ℝ} {v w : n → ℝ} {ρ : ℝ}
    (hw : w ᵥ* A = ρ • w) :
    Matrix.vecMulVec v w * A = ρ • Matrix.vecMulVec v w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  have hj : ∑ l, w l * A l j = ρ * w j := by
    simpa [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hw j
  calc ∑ l, v i * w l * A l j
      = v i * ∑ l, w l * A l j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ρ * (v i * w j) := by rw [hj]; ring

/-- **Perron–Frobenius Ergodic Convergence Theorem (Horn–Johnson Thm. 8.5.1, Seneta Thm. 1.2):**
For a primitive nonnegative matrix `A` with strictly positive right and left Perron eigenvectors
`v, w` normalized by `w ⬝ᵥ v = 1`, the normalized powers `(perronRoot A)⁻¹ ^ k • A ^ k` converge to
the rank-`1` spectral projection `Matrix.vecMulVec v w` as `k → ∞`. -/
theorem tendsto_inv_perronRoot_pow_smul_pow {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    {v w : n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_eig : A *ᵥ v = perronRoot A • v)
    (hw_eig : w ᵥ* A = perronRoot A • w) (hwv : w ⬝ᵥ v = 1) :
    Tendsto (fun k : ℕ => (perronRoot A)⁻¹ ^ k • A ^ k) atTop (𝓝 (Matrix.vecMulVec v w)) := by
  have hirr : A.IsIrreducible := hA.isIrreducible
  set ρ : ℝ := perronRoot A
  have hρ_pos : 0 < ρ := perronRoot_pos_of_isIrreducible hirr
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  let P : Matrix n n ℝ := Matrix.vecMulVec v w
  let S : Matrix n n ℝ := ρ⁻¹ • A
  let B : Matrix n n ℝ := S - P
  have hP2 : P * P = P := vecMulVec_mul_vecMulVec hwv
  have hSP : S * P = P := by
    simp only [S, smul_mul, mul_vecMulVec_of_eigenvector hv_eig, smul_smul,
      inv_mul_cancel₀ hρ_ne, one_smul, P]
  have hPS : P * S = P := by
    simp only [S, mul_smul_comm, vecMulVec_mul_of_left_eigenvector hw_eig, smul_smul,
      inv_mul_cancel₀ hρ_ne, one_smul, P]
  have hPB : P * B = 0 := by simp [B, mul_sub, hPS, hP2]
  have hBP : B * P = 0 := by simp [B, sub_mul, hSP, hP2]
  have hpow_decomp : ∀ k : ℕ, 1 ≤ k → S ^ k = P + B ^ k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      simp [B]
    | succ m ih =>
      have hS_eq : S = P + B := by simp [B]
      calc S ^ (m + 1 + 1)
          = S * S ^ (m + 1) := pow_succ' S (m + 1)
        _ = (P + B) * (P + B ^ (m + 1)) := by
            rw [ih (Nat.succ_le_succ (Nat.zero_le m)), hS_eq]
        _ = P * P + P * B ^ (m + 1) + B * P + B * B ^ (m + 1) := by
            rw [add_mul, mul_add, mul_add]
            abel
        _ = P + B ^ (m + 1 + 1) := by
            have hPBm : P * B ^ (m + 1) = 0 := by
              rw [pow_succ', ← mul_assoc, hPB, zero_mul]
            rw [hP2, hPBm, hBP, add_zero, add_zero, ← pow_succ']
  have hB_spec : ∀ μ : ℂ, ∀ z : n → ℂ, z ≠ 0 → (B.map Complex.ofReal) *ᵥ z = μ • z → ‖μ‖ < 1 := by
    intro μ z hz0 hBeig
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · let wC : n → ℂ := fun i => (w i : ℂ)
      let vC : n → ℂ := fun i => (v i : ℂ)
      have hwB : w ᵥ* B = 0 := by
        ext j
        have hwA : (w ᵥ* A) j = ρ * w j := by
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun hw_eig j
        have hwP : (w ᵥ* P) j = w j := by
          simp only [vecMul, dotProduct, P, Matrix.vecMulVec_apply]
          have : ∑ i, w i * (v i * w j) = (w ⬝ᵥ v) * w j := by
            simp only [dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hwv, one_mul]
        simp only [B, S, vecMul_sub, vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          hwA, hwP, Pi.zero_apply]
        rw [← mul_assoc, inv_mul_cancel₀ hρ_ne, one_mul, sub_self]
      have hwz : wC ⬝ᵥ z = 0 := by
        have h1 : wC ⬝ᵥ ((B.map Complex.ofReal) *ᵥ z) = 0 := by
          rw [dotProduct_mulVec]
          have hvec : wC ᵥ* (B.map Complex.ofReal) = 0 := by
            ext j
            have hj : ∑ i, w i * B i j = 0 := by
              simpa [vecMul, dotProduct] using congrFun hwB j
            simp only [vecMul, dotProduct, wC, Matrix.map_apply, Pi.zero_apply]
            calc ∑ i, (w i : ℂ) * (B i j : ℂ)
                = ((∑ i, w i * B i j : ℝ) : ℂ) := by push_cast; rfl
              _ = 0 := by rw [hj]; simp
          rw [hvec, zero_dotProduct]
        rw [hBeig, dotProduct_smul, smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left hμ0
      have hPz : (P.map Complex.ofReal) *ᵥ z = 0 := by
        ext i
        simp only [mulVec, dotProduct, P, Matrix.map_apply, Matrix.vecMulVec_apply, Pi.zero_apply]
        have : ∑ j, ((v i * w j : ℝ) : ℂ) * z j = (v i : ℂ) * (wC ⬝ᵥ z) := by
          simp only [dotProduct, wC, Complex.ofReal_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hwz, mul_zero]
      have hAeig : (A.map Complex.ofReal) *ᵥ z = ((ρ : ℂ) * μ) • z := by
        have hA_eq : A.map Complex.ofReal =
            (ρ : ℂ) • (B.map Complex.ofReal + P.map Complex.ofReal) := by
          ext i j
          simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
            B, S, Matrix.sub_apply]
          push_cast
          have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_ne
          field_simp [hρC]
          ring
        rw [hA_eq, smul_mulVec, add_mulVec, hBeig, hPz, add_zero, smul_smul]
      have hne_ρ : (ρ : ℂ) * μ ≠ (ρ : ℂ) := by
        intro heq
        have hμ1 : μ = 1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_ne) (by simpa using heq)
        rw [heq] at hAeig
        obtain ⟨c, hc⟩ := eq_smul_of_map_mulVec_eq_perronRoot hirr hv_pos hv_eig hAeig
        have hc0 : c = 0 := by
          have : wC ⬝ᵥ z = c := by
            rw [hc, dotProduct_smul, smul_eq_mul]
            have hdotC : wC ⬝ᵥ vC = 1 := by
              simp only [dotProduct, wC, vC]
              calc ∑ i, (w i : ℂ) * (v i : ℂ)
                  = ((∑ i, w i * v i : ℝ) : ℂ) := by push_cast; rfl
                _ = ((w ⬝ᵥ v : ℝ) : ℂ) := rfl
                _ = 1 := by rw [hwv]; simp
            change c * (wC ⬝ᵥ vC) = c
            rw [hdotC, mul_one]
          exact this.symm.trans hwz
        exact hz0 (by rw [hc, hc0, zero_smul])
      have hlt := norm_lt_perronRoot_of_isPrimitive hA hz0 hAeig hne_ρ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos)] at hlt
      exact (mul_lt_iff_lt_one_right hρ_pos).mp hlt
  have hB_zero : Tendsto (fun k : ℕ => B ^ k) atTop (𝓝 0) :=
    tendsto_pow_zero_of_eigenvalues_norm_lt_one hB_spec
  have hPB_tendsto : Tendsto (fun k : ℕ => P + B ^ k) atTop (𝓝 P) := by
    simpa using tendsto_const_nhds.add hB_zero
  refine hPB_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [← hpow_decomp k hk, smul_pow]

/-- Entrywise form of ergodic convergence for primitive matrices. -/
theorem tendsto_inv_perronRoot_pow_mul_pow_apply {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    {v w : n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_eig : A *ᵥ v = perronRoot A • v)
    (hw_eig : w ᵥ* A = perronRoot A • w) (hwv : w ⬝ᵥ v = 1) (i j : n) :
    Tendsto (fun k : ℕ => (perronRoot A)⁻¹ ^ k * (A ^ k) i j) atTop (𝓝 (v i * w j)) := by
  have h := tendsto_inv_perronRoot_pow_smul_pow hA hv_pos hv_eig hw_eig hwv
  have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
  simpa [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] using hij

end ErgodicConvergence

section PrimitiveMarkovChains

variable [Nonempty n]

/-- An irreducible row-stochastic matrix (`∀ i, ∑ j, A i j = 1`) has Perron root `1`. -/
theorem perronRoot_eq_one_of_rowStochastic {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    (hrow : ∀ i, ∑ j, A i j = 1) :
    perronRoot A = 1 := by
  obtain ⟨v, hv_pos, hv_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  let ones : n → ℝ := fun _ => 1
  have hones_eig : A *ᵥ ones = (1 : ℝ) • ones := by
    ext i
    simp [ones, mulVec, dotProduct, hrow i]
  have hones0 : ones ≠ 0 := by
    intro h0; obtain ⟨i₀⟩ := ‹Nonempty n›; have := congrFun h0 i₀; norm_num [ones] at this
  have h := eq_perronRoot_and_pos_smul_of_nonneg_eigenvector hA hv_pos hv_eig
    (fun _ => zero_le_one) hones0 hones_eig
  exact h.1.symm

/-- Every irreducible row-stochastic matrix admits a unique stationary probability distribution
`π` (`π ≥ 0`, `∑ i, π i = 1`, `π ᵥ* A = π`), and every coordinate of `π` is strictly positive. -/
theorem existsUnique_stationary_of_isIrreducible_rowStochastic {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) (hrow : ∀ i, ∑ j, A i j = 1) :
    ∃ π : n → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* A = π ∧
      ∀ π' : n → ℝ, (∀ i, 0 ≤ π' i) → ∑ i, π' i = 1 → π' ᵥ* A = π' → π' = π := by
  have hρ1 : perronRoot A = 1 := perronRoot_eq_one_of_rowStochastic hA hrow
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_left_eigenvector_of_isIrreducible hA
  rw [hρ1, one_smul] at hw_eig
  have hsum_pos : 0 < ∑ i, w i := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact lt_of_lt_of_le (hw_pos i₀)
      (Finset.single_le_sum (fun i _ => le_of_lt (hw_pos i)) (Finset.mem_univ i₀))
  let π : n → ℝ := (∑ i, w i)⁻¹ • w
  have hπ_pos : ∀ i, 0 < π i := fun i => mul_pos (inv_pos.mpr hsum_pos) (hw_pos i)
  have hπ_sum : ∑ i, π i = 1 := by
    simp only [π, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (ne_of_gt hsum_pos)
  have hπ_stat : π ᵥ* A = π := by
    dsimp only [π]
    rw [smul_vecMul, hw_eig]
  refine ⟨π, hπ_pos, hπ_sum, hπ_stat, ?_⟩
  intro π' _hπ'_nn hπ'_sum hπ'_stat
  have hπ'_T : Aᵀ *ᵥ π' = perronRoot Aᵀ • π' := by
    rw [mulVec_transpose, perronRoot_transpose hA, hρ1, one_smul]
    exact hπ'_stat
  have hπ_T : Aᵀ *ᵥ π = perronRoot Aᵀ • π := by
    rw [mulVec_transpose, perronRoot_transpose hA, hρ1, one_smul]
    exact hπ_stat
  obtain ⟨c, hc⟩ := eq_smul_of_mulVec_eq_perronRoot hA.transpose hπ_pos hπ_T hπ'_T
  have hc1 : c = 1 := by
    have hsum' : ∑ i, π' i = c * ∑ i, π i := by
      simp [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hπ'_sum, hπ_sum, mul_one] at hsum'
    exact hsum'.symm
  rw [hc, hc1, one_smul]

/-- **Convergence of primitive finite Markov chains:** If `A` is primitive and row-stochastic, and
`π` is its stationary probability distribution (`π ≥ 0`, `∑ i, π i = 1`, `π ᵥ* A = π`), then
`π > 0` strictly and `A ^ k` converges to the rank-`1` matrix `fun _ j => π j` as `k → ∞`. -/
theorem tendsto_pow_of_isPrimitive_rowStochastic {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    (hrow : ∀ i, ∑ j, A i j = 1) {π : n → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) (hπ_stat : π ᵥ* A = π) :
    (∀ i, 0 < π i) ∧ Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 (Matrix.of fun _ j => π j)) := by
  have hirr : A.IsIrreducible := hA.isIrreducible
  have hρ1 : perronRoot A = 1 := perronRoot_eq_one_of_rowStochastic hirr hrow
  have hπ0 : π ≠ 0 := by
    intro h0; simp [h0] at hπ_sum
  have hπ_pos : ∀ i, 0 < π i :=
    pos_of_mulVec_le_smul hirr.transpose hπ_nn hπ0 (μ := 1) fun i => by
      rw [mulVec_transpose, one_mul]
      exact le_of_eq (congrFun hπ_stat i)
  let ones : n → ℝ := fun _ => 1
  have hones_pos : ∀ i, 0 < ones i := fun _ => zero_lt_one
  have hones_eig : A *ᵥ ones = perronRoot A • ones := by
    rw [hρ1, one_smul]
    ext i
    simp [ones, mulVec, dotProduct, hrow i]
  have hπ_eig : π ᵥ* A = perronRoot A • π := by
    rw [hρ1, one_smul]
    exact hπ_stat
  have hdot : π ⬝ᵥ ones = 1 := by
    simpa [dotProduct, ones] using hπ_sum
  have hconv := tendsto_inv_perronRoot_pow_smul_pow hA hones_pos hones_eig hπ_eig hdot
  refine ⟨hπ_pos, ?_⟩
  simpa [hρ1, Matrix.vecMulVec, ones] using hconv

end PrimitiveMarkovChains

end TruthMines.LinearAlgebra.NonnegativeMatrices
