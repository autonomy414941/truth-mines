module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.Convection
public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.CompactEmbedding

/-!
# Galerkin Approximations for 3D Periodic Incompressible Navier–Stokes

This module constructs the finite-dimensional Fourier–Leray Galerkin approximations for the
3D periodic incompressible Navier–Stokes equations on `𝕋³ = (ℝ/ℤ)³` with viscosity `ν > 0`:
`∂_t u_N + ν (-Δ u_N) + P_N B(u_N, u_N) = 0`, `u_N(0) = P_N u₀`,
where `P_N` is the orthogonal projection onto real-valued divergence-free trigonometric
polynomials supported on the frequency cube `[-N, N]³`.

Main results:
* `galerkinProj` and `galerkinLift`: Fourier–Leray truncation operators with idempotence,
  symmetry, contractivity, reality/divergence-free preservation, and strong convergence
  `tendsto_galerkinProj`.
* `GalerkinSpace N`: the closed real Hilbert subspace of real divergence-free fields supported
  on `[-N, N]³`.
* `galerkinStokesCLM`, `galerkinConvCLM`, `galerkinRHS`: `C¹` autonomous Galerkin vector field
  with exact energy cancellation `re_inner_galerkinConvCLM_self` and dissipation
  `re_inner_galerkinStokesCLM_self`.
* `exists_galerkin_solution`, `galerkin_unique`, and `galerkin_unique_Ici`: global existence on
  `[0, ∞)` and uniqueness on `[0, T]` (and as a corollary on `[0, ∞)`) for arbitrary viscosity
  `ν > 0` and real-valued data `u₀ ∈ H⁰(𝕋³)³`.
* `galerkin_energy_eq`, `norm_galerkin_le`, `integral_gradNormSq_galerkin_le`,
  `galerkin_lipschitz_hneg3`, `galerkin_weak_eq_boundary`, and `galerkin_weak_eq`: exact energy
  equality, uniform `N`-independent a priori bounds, and weak formulation preparing the
  Leray–Hopf compactness limit.
-/

@[expose] public section

open Filter Topology Set MeasureTheory intervalIntegral
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace TruthMines.Core.Analysis.FluidKinetic.NavierStokes

/-! ## Fourier–Leray Galerkin Projection and Lift -/

private theorem neg_mem_freqCube_iff {N : ℕ} {k : Fin 3 → ℤ} :
    -k ∈ freqCube 3 N ↔ k ∈ freqCube 3 N := by
  simp only [mem_freqCube_iff, Pi.neg_apply, abs_neg]

private theorem re_inner_sub_left {s : ℝ} (u v w : PeriodicSobolevVec 3 s) :
    (⟪u - v, w⟫_ℂ).re = (⟪u, w⟫_ℂ).re - (⟪v, w⟫_ℂ).re := by
  rw [inner_sub_left, Complex.sub_re]

private theorem re_inner_smul_real_left {s : ℝ} (c : ℝ) (u w : PeriodicSobolevVec 3 s) :
    (⟪c • u, w⟫_ℂ).re = c * (⟪u, w⟫_ℂ).re := by
  change (⟪(c : ℂ) • u, w⟫_ℂ).re = c * (⟪u, w⟫_ℂ).re
  rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]

/-- The Galerkin lift operator `P_N : H^s(𝕋³)³ → H^t(𝕋³)³`, applying the Leray–Helmholtz
projection and truncating to frequencies in `freqCube 3 N`. -/
noncomputable def galerkinLift (N : ℕ) {s t : ℝ} :
    PeriodicSobolevVec 3 s →L[ℂ] PeriodicSobolevVec 3 t :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        (WithLp.linearEquiv 2 ℂ (Fin 3 → PeriodicSobolev 3 t)).symm
          (fun i => freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s u i))
      map_add' := fun u v => PiLp.ext fun i => by
        change freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s (u + v) i) =
          freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s u i) +
            freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s v i)
        rw [map_add]
        exact map_add (freqCutoffCLM (d := 3) s t N) _ _
      map_smul' := fun c u => PiLp.ext fun i => by
        change freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s (c • u) i) =
          c • freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s u i)
        rw [map_smul]
        exact map_smul (freqCutoffCLM (d := 3) s t N) c _ }
    ‖freqCutoffCLM (d := 3) s t N‖
    (fun u => by
      have h1 : ∑ i : Fin 3, ‖freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s u i)‖ ^ 2 ≤
          ‖freqCutoffCLM (d := 3) s t N‖ ^ 2 * ‖lerayProjCLM 3 s u‖ ^ 2 := by
        calc ∑ i : Fin 3, ‖freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s u i)‖ ^ 2
            ≤ ∑ i : Fin 3, (‖freqCutoffCLM (d := 3) s t N‖ * ‖lerayProjCLM 3 s u i‖) ^ 2 :=
              Finset.sum_le_sum fun i _ =>
                pow_le_pow_left₀ (norm_nonneg _)
                  ((freqCutoffCLM (d := 3) s t N).le_opNorm _) 2
          _ = ‖freqCutoffCLM (d := 3) s t N‖ ^ 2 *
                ∑ i : Fin 3, ‖lerayProjCLM 3 s u i‖ ^ 2 := by
              simp_rw [mul_pow]; rw [← Finset.mul_sum]
          _ = ‖freqCutoffCLM (d := 3) s t N‖ ^ 2 * ‖lerayProjCLM 3 s u‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]
      have hsq : ‖(WithLp.linearEquiv 2 ℂ (Fin 3 → PeriodicSobolev 3 t)).symm
            (fun i => freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s u i))‖ ^ 2 ≤
          (‖freqCutoffCLM (d := 3) s t N‖ * ‖u‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact h1.trans (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_lerayProjCLM_le s u) 2) (sq_nonneg _))
      exact le_of_sq_le_sq hsq (by positivity))

/-- The Fourier–Leray Galerkin projection `P_N : H^s(𝕋³)³ → H^s(𝕋³)³`. -/
noncomputable def galerkinProj (N : ℕ) (s : ℝ) :
    PeriodicSobolevVec 3 s →L[ℂ] PeriodicSobolevVec 3 s :=
  galerkinLift N (s := s) (t := s)

theorem galerkinLift_apply (N : ℕ) {s t : ℝ} (u : PeriodicSobolevVec 3 s) (i : Fin 3) :
    galerkinLift N (s := s) (t := t) u i =
      freqCutoffCLM (d := 3) s t N (lerayProjCLM 3 s u i) := rfl

theorem coeff_galerkinLift (N : ℕ) {s t : ℝ} (u : PeriodicSobolevVec 3 s)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    ((galerkinLift N (s := s) (t := t) u) i).coeff k =
      if k ∈ freqCube 3 N then leraySymbol k (fun l => (u l).coeff k) i else 0 := by
  rw [galerkinLift_apply, coeff_freqCutoffCLM, coeff_lerayProjCLM]

theorem coeff_galerkinProj (N : ℕ) (s : ℝ) (u : PeriodicSobolevVec 3 s)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    ((galerkinProj N s u) i).coeff k =
      if k ∈ freqCube 3 N then leraySymbol k (fun l => (u l).coeff k) i else 0 :=
  coeff_galerkinLift N u i k

theorem galerkinLift_idem (N : ℕ) {s t : ℝ} (u : PeriodicSobolevVec 3 s) :
    galerkinLift N (s := t) (t := t) (galerkinLift N (s := s) (t := t) u) =
      galerkinLift N (s := s) (t := t) u := by
  refine PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => ?_
  rw [coeff_galerkinLift, coeff_galerkinLift]
  by_cases hk : k ∈ freqCube 3 N
  · simp only [hk, ↓reduceIte, coeff_galerkinLift]
    have hcoeff := congrArg (fun v : PeriodicSobolevVec 3 s => (v i).coeff k)
      (lerayProjCLM_idem s u)
    simpa only [coeff_lerayProjCLM] using hcoeff
  · simp [hk]

theorem galerkinProj_idem (N : ℕ) (s : ℝ) (u : PeriodicSobolevVec 3 s) :
    galerkinProj N s (galerkinProj N s u) = galerkinProj N s u :=
  galerkinLift_idem N u

theorem inclusionVec_galerkinLift (N : ℕ) {s t : ℝ} (hst : s ≤ t)
    (u : PeriodicSobolevVec 3 s) :
    inclusionVec hst (galerkinLift N (s := s) (t := t) u) = galerkinProj N s u := by
  refine PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => ?_
  rw [coeff_inclusionVec, coeff_galerkinLift, coeff_galerkinProj]

theorem galerkinProj_galerkinLift (N : ℕ) {s t : ℝ} (u : PeriodicSobolevVec 3 s) :
    galerkinProj N t (galerkinLift N (s := s) (t := t) u) =
      galerkinLift N (s := s) (t := t) u :=
  galerkinLift_idem N u

theorem norm_galerkinProj_le (N : ℕ) (s : ℝ) (u : PeriodicSobolevVec 3 s) :
    ‖galerkinProj N s u‖ ≤ ‖u‖ := by
  have hsq : ‖galerkinProj N s u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have h1 : ∑ i : Fin 3, ‖galerkinProj N s u i‖ ^ 2 ≤
        ∑ i : Fin 3, ‖lerayProjCLM 3 s u i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun k => ?_)
        (PeriodicSobolev.summable_norm_sq _) (PeriodicSobolev.summable_norm_sq _)
      rw [coeff_galerkinProj, ← coeff_lerayProjCLM s u i k]
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        positivity
    exact h1.trans (by
      rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_lerayProjCLM_le s u) 2)
  exact le_of_sq_le_sq hsq (norm_nonneg u)

theorem isRealVec_galerkinLift (N : ℕ) {s t : ℝ} {u : PeriodicSobolevVec 3 s}
    (hu : IsRealVec u) : IsRealVec (galerkinLift N (s := s) (t := t) u) := by
  intro i k
  rw [coeff_galerkinLift, coeff_galerkinLift]
  by_cases hk : k ∈ freqCube 3 N
  · have hnk : -k ∈ freqCube 3 N := neg_mem_freqCube_iff.mpr hk
    simp only [hk, hnk, ↓reduceIte]
    have hr := isRealValued_lerayProjCLM s hu i k
    simpa only [coeff_lerayProjCLM] using hr
  · have hnk : -k ∉ freqCube 3 N := fun h => hk (neg_mem_freqCube_iff.mp h)
    simp [hk, hnk]

theorem isRealVec_galerkinProj (N : ℕ) {s : ℝ} {u : PeriodicSobolevVec 3 s}
    (hu : IsRealVec u) : IsRealVec (galerkinProj N s u) :=
  isRealVec_galerkinLift N hu

theorem isDivFree_galerkinLift (N : ℕ) {s t : ℝ} (u : PeriodicSobolevVec 3 s) :
    IsDivFree (galerkinLift N (s := s) (t := t) u) := by
  intro k
  by_cases hk : k ∈ freqCube 3 N
  · simp only [coeff_galerkinLift, hk, ↓reduceIte]
    exact sum_torusFreq_mul_leraySymbol k (fun l => (u l).coeff k)
  · simp [coeff_galerkinLift, hk]

theorem isDivFree_galerkinProj (N : ℕ) (s : ℝ) (u : PeriodicSobolevVec 3 s) :
    IsDivFree (galerkinProj N s u) :=
  isDivFree_galerkinLift N u

theorem exists_subset_freqCube (S : Finset (Fin 3 → ℤ)) :
    ∃ R : ℕ, S ⊆ freqCube 3 R := by
  let R : ℕ := S.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
  refine ⟨R, fun k hk => ?_⟩
  rw [mem_freqCube_iff]
  intro i
  have h1 : (k i).natAbs ≤ R :=
    (Finset.le_sup (f := fun i : Fin 3 => (k i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk)
  rw [← Int.natCast_natAbs]; exact_mod_cast h1

theorem tendsto_sum_freqCube_of_summable {f : (Fin 3 → ℤ) → ℝ} (hf : Summable f) :
    Tendsto (fun R : ℕ => ∑ k ∈ freqCube 3 R, f k) atTop (𝓝 (∑' k, f k)) :=
  hf.hasSum.comp <| tendsto_atTop.mpr fun S => by
    obtain ⟨R, hR⟩ := exists_subset_freqCube S
    refine eventually_atTop.mpr ⟨R, fun r hr k hk => ?_⟩
    rw [mem_freqCube_iff]
    intro i
    exact (mem_freqCube_iff.mp (hR hk) i).trans (by exact_mod_cast hr)

/-- Componentwise Fourier cube truncation `H^s(𝕋³)³ →L[ℂ] H^t(𝕋³)³`. -/
noncomputable def freqCutoffVec (s t : ℝ) (R : ℕ) :
    PeriodicSobolevVec 3 s →L[ℂ] PeriodicSobolevVec 3 t :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 fun i => freqCutoffCLM s t R (u i)
      map_add' := fun u v => PiLp.ext fun i => by simp [map_add]
      map_smul' := fun c u => PiLp.ext fun i => by simp [map_smul] }
    ‖freqCutoffCLM (d := 3) s t R‖
    fun u => by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 => freqCutoffCLM s t R (u i))‖ ^ 2 ≤
          (‖freqCutoffCLM (d := 3) s t R‖ * ‖u‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 t), mul_pow,
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 s), Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h := (freqCutoffCLM (d := 3) s t R).le_opNorm (u i)
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ 2)
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

@[simp]
theorem coeff_freqCutoffVec (s t : ℝ) (R : ℕ) (u : PeriodicSobolevVec 3 s)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    (freqCutoffVec s t R u i).coeff k = if k ∈ freqCube 3 R then (u i).coeff k else 0 :=
  coeff_freqCutoffCLM s t R (u i) k

/-- Strong convergence of componentwise Fourier cube truncations in `H^s(𝕋³)³`. -/
theorem tendsto_freqCutoffVec {s : ℝ} (u : PeriodicSobolevVec 3 s) :
    Tendsto (fun R : ℕ => freqCutoffVec s s R u) atTop (𝓝 u) := by
  have hsq : Tendsto (fun R : ℕ => ‖freqCutoffVec s s R u - u‖ ^ 2) atTop (𝓝 0) := by
    have hcoord : ∀ i : Fin 3,
        Tendsto (fun R : ℕ => ‖freqCutoffCLM s s R (u i) - u i‖ ^ 2) atTop (𝓝 0) := fun i => by
      have hsum := PeriodicSobolev.summable_norm_sq (u i)
      have hnorm : ∀ R : ℕ, ‖freqCutoffCLM s s R (u i) - u i‖ ^ 2 =
          (∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2) -
            ∑ k ∈ freqCube 3 R, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2 := fun R => by
        rw [PeriodicSobolev.norm_sq_eq_tsum]
        have hsplit := (hsum.sum_add_tsum_compl (s := freqCube 3 R)).symm
        have htail : (∑' k : Fin 3 → ℤ,
            (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(freqCutoffCLM s s R (u i) - u i).coeff k‖ ^ 2) =
            ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
              (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2 := by
          rw [show (∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
              (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2) =
            ∑' k : Fin 3 → ℤ, ((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ).indicator
              (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2) k from
            tsum_subtype ((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ)
              (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2)]
          refine tsum_congr fun k => ?_
          rw [PeriodicSobolev.coeff_sub, coeff_freqCutoffCLM]
          by_cases hk : k ∈ freqCube 3 R
          · simp [hk]
          · simp [hk]
        linarith [hsplit, htail]
      simp_rw [hnorm]
      have hc : Tendsto
          (fun _ : ℕ => ∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2)
          atTop (𝓝 (∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2)) :=
        tendsto_const_nhds
      simpa only [sub_self] using hc.sub (tendsto_sum_freqCube_of_summable hsum)
    have heq : ∀ R : ℕ, ‖freqCutoffVec s s R u - u‖ ^ 2 =
        ∑ i : Fin 3, ‖freqCutoffCLM s s R (u i) - u i‖ ^ 2 := fun R =>
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 s) _
    simp_rw [heq]
    simpa using tendsto_finsetSum Finset.univ fun i _ => hcoord i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this

/-- Strong convergence of Galerkin projections `P_N u → u` in `H^s(𝕋³)³` for any
divergence-free field `u`. -/
theorem tendsto_galerkinProj {s : ℝ} {u : PeriodicSobolevVec 3 s} (hdiv : IsDivFree u) :
    Tendsto (fun N : ℕ => galerkinProj N s u) atTop (𝓝 u) := by
  have heq : (fun N : ℕ => galerkinProj N s u) = fun N : ℕ => freqCutoffVec s s N u :=
    funext fun N => PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
      rw [coeff_galerkinProj, coeff_freqCutoffVec, ← coeff_lerayProjCLM s u i k,
        (isDivFree_iff_lerayProjCLM_eq_self u).mp hdiv]
  rw [heq]
  exact tendsto_freqCutoffVec u

/-! ## Closed Real Hilbert Subspace `GalerkinSpace N` -/

/-- The finite-dimensional real subspace of `H⁰(𝕋³)³` consisting of real-valued,
divergence-free trigonometric polynomials supported on `[-N, N]³`. -/
noncomputable def GalerkinSpace (N : ℕ) : Submodule ℝ (PeriodicSobolevVec 3 0) where
  carrier := {u | galerkinProj N 0 u = u ∧ IsRealVec u}
  add_mem' := by
    rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    exact ⟨by rw [map_add, hu1, hv1], isRealVec_add hu2 hv2⟩
  zero_mem' := ⟨map_zero _, isRealVec_zero⟩
  smul_mem' := by
    rintro c u ⟨hu1, hu2⟩
    refine ⟨?_, isRealVec_smul_real c hu2⟩
    change galerkinProj N 0 ((c : ℂ) • u) = (c : ℂ) • u
    rw [map_smul, hu1]

theorem isClosed_galerkinSpace (N : ℕ) :
    IsClosed (GalerkinSpace N : Set (PeriodicSobolevVec 3 0)) := by
  have h1 : IsClosed {u : PeriodicSobolevVec 3 0 | galerkinProj N 0 u = u} :=
    isClosed_eq (galerkinProj N 0).continuous continuous_id
  have h2 : IsClosed {u : PeriodicSobolevVec 3 0 | IsRealVec u} := by
    have heq : {u : PeriodicSobolevVec 3 0 | IsRealVec u} =
        ⋂ (i : Fin 3) (k : Fin 3 → ℤ),
          {u : PeriodicSobolevVec 3 0 | (u i).coeff (-k) = conj ((u i).coeff k)} := by
      ext u; simp [IsRealVec, PeriodicSobolev.IsRealValued]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun k => ?_
    have hcoeff_cont : ∀ m : Fin 3 → ℤ,
        Continuous (fun u : PeriodicSobolevVec 3 0 => (u i).coeff m) := fun m => by
      have hproj : Continuous (fun u : PeriodicSobolevVec 3 0 => (u i).toWeighted) :=
        (PeriodicSobolev.toWeightedEquiv 3 0).continuous.comp
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 0) i)
      have hlp : Continuous (fun x : FreqL2 3 => x m) :=
        (lp.evalCLM ℂ (fun _ : Fin 3 → ℤ => ℂ) 2 m).continuous
      refine (hlp.comp hproj).congr fun u => ?_
      change (u i).toWeighted m = (u i).coeff m
      rw [PeriodicSobolev.toWeighted_eq_weight_mul_coeff, sobolevWeight_zero,
          Complex.ofReal_one, one_mul]
    exact isClosed_eq (hcoeff_cont (-k)) (Complex.continuous_conj.comp (hcoeff_cont k))
  exact h1.inter h2

instance instCompleteSpaceGalerkinSpace (N : ℕ) : CompleteSpace (GalerkinSpace N) :=
  (isClosed_galerkinSpace N).completeSpace_coe

/-! ## Galerkin Stokes Operator, Convection Operator, and RHS -/

/-- The truncated Stokes operator `A_N = -Δ P_N : H⁰(𝕋³)³ → H⁰(𝕋³)³`. -/
noncomputable def galerkinStokesCLM (N : ℕ) :
    PeriodicSobolevVec 3 0 →L[ℂ] PeriodicSobolevVec 3 0 :=
  negLaplacianH2.comp (galerkinLift N (s := 0) (t := 2))

theorem coeff_galerkinStokesCLM (N : ℕ) (u : PeriodicSobolevVec 3 0)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    ((galerkinStokesCLM N u) i).coeff k =
      ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) *
        (if k ∈ freqCube 3 N then leraySymbol k (fun l => (u l).coeff k) i else 0) := by
  change (negLaplacianH2 (galerkinLift N (s := 0) (t := 2) u) i).coeff k = _
  rw [coeff_negLaplacianH2, coeff_galerkinLift]

theorem galerkinStokesCLM_mem (N : ℕ) {u : PeriodicSobolevVec 3 0} (hu : IsRealVec u) :
    galerkinStokesCLM N u ∈ GalerkinSpace N := by
  refine ⟨?_, isRealVec_negLaplacianH2 (isRealVec_galerkinLift N hu)⟩
  refine PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => ?_
  rw [coeff_galerkinProj, coeff_galerkinStokesCLM]
  by_cases hk : k ∈ freqCube 3 N
  · simp only [hk, ↓reduceIte, coeff_galerkinStokesCLM]
    change leraySymbol k (((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) • leraySymbol k (fun m => (u m).coeff k)) i = _
    rw [leraySymbol_smul, leraySymbol_idem]
    rfl
  · simp [hk]

theorem re_inner_galerkinStokesCLM_self (N : ℕ) {u : PeriodicSobolevVec 3 0}
    (hu : u ∈ GalerkinSpace N) :
    (⟪galerkinStokesCLM N u, u⟫_ℂ).re = gradNormSq u := by
  have hu2 : inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (galerkinLift N (s := 0) (t := 2) u) = u := by
    rw [inclusionVec_galerkinLift, hu.1]
  have heq := gradNormSq_eq_re_inner_negLaplacian (galerkinLift N (s := 0) (t := 2) u)
  rw [hu2] at heq
  rw [heq]
  have hsym : conj ⟪negLaplacianH2 (galerkinLift N (s := 0) (t := 2) u), u⟫_ℂ =
      ⟪u, negLaplacianH2 (galerkinLift N (s := 0) (t := 2) u)⟫_ℂ :=
    inner_conj_symm u (negLaplacianH2 (galerkinLift N (s := 0) (t := 2) u))
  rw [← hsym, Complex.conj_re]
  rfl

theorem norm_inclusion_galerkinStokesCLM_le (N : ℕ) (u : PeriodicSobolevVec 3 0) :
    ‖inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (galerkinStokesCLM N u)‖ ≤ ‖u‖ := by
  have hsq : ‖inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (galerkinStokesCLM N u)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have h1 : ∑ i : Fin 3, ‖(inclusionVec (by norm_num : (-3 : ℝ) ≤ 0)
        (galerkinStokesCLM N u)) i‖ ^ 2 ≤
        ∑ i : Fin 3, ‖galerkinProj N 0 u i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun k => ?_)
        (PeriodicSobolev.summable_norm_sq _) (PeriodicSobolev.summable_norm_sq _)
      rw [coeff_inclusionVec, coeff_galerkinStokesCLM, ← coeff_galerkinProj N 0 u i k,
          norm_mul, Complex.norm_of_nonneg (sq_nonneg _), mul_pow, ← mul_assoc,
          Real.rpow_zero, one_mul]
      have hpos : 0 < 1 + ‖torusFreq k‖ ^ 2 := one_add_norm_torusFreq_sq_pos k
      have hw : (1 + ‖torusFreq k‖ ^ 2) ^ (-3 : ℝ) * (‖torusFreq k‖ ^ 2) ^ 2 ≤ 1 := by
        have hle1 : (‖torusFreq k‖ ^ 2) ^ 2 ≤ (1 + ‖torusFreq k‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2
        calc (1 + ‖torusFreq k‖ ^ 2) ^ (-3 : ℝ) * (‖torusFreq k‖ ^ 2) ^ 2
            ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖torusFreq k‖ ^ 2) ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = (1 + ‖torusFreq k‖ ^ 2) ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hpos]; norm_num
          _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖torusFreq k‖]) (by norm_num)
          _ = 1 := Real.rpow_zero _
      exact mul_le_of_le_one_left (sq_nonneg _) hw
    exact h1.trans (by
      rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj_le N 0 u) 2)
  exact le_of_sq_le_sq hsq (norm_nonneg u)

/-- The truncated convective bilinear operator `B_N(u, v) = P_N B(u, v) : H⁰ × H⁰ → H⁰`. -/
noncomputable def galerkinConvCLM (N : ℕ) :
    PeriodicSobolevVec 3 0 →L[ℂ] PeriodicSobolevVec 3 0 →L[ℂ] PeriodicSobolevVec 3 0 :=
  (ContinuousLinearMap.compL ℂ (PeriodicSobolevVec 3 0)
    (PeriodicSobolevVec 3 (-3)) (PeriodicSobolevVec 3 0)
    (galerkinLift N (s := -3) (t := 0))).comp
    (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3))

theorem galerkinConvCLM_apply (N : ℕ) (u v : PeriodicSobolevVec 3 0) :
    galerkinConvCLM N u v =
      galerkinLift N (s := -3) (t := 0)
        (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) := rfl

theorem galerkinConvCLM_mem (N : ℕ) {u v : PeriodicSobolevVec 3 0}
    (hu : IsRealVec u) (hv : IsRealVec v) :
    galerkinConvCLM N u v ∈ GalerkinSpace N := by
  rw [galerkinConvCLM_apply]
  exact ⟨galerkinProj_galerkinLift N _, isRealVec_galerkinLift N
    (isRealVec_lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) hu hv)⟩

theorem re_inner_galerkinConvCLM_eq_trilin (N : ℕ) (u v : PeriodicSobolevVec 3 0)
    (w : PeriodicSobolevVec 3 3) :
    (⟪galerkinConvCLM N u v, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w⟫_ℂ).re =
      convectiveTrilinDiv u v (galerkinProj N 3 w) := by
  have h1 : ⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w, galerkinConvCLM N u v⟫_ℂ =
      sobolevPairing 3 (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v)
        (galerkinProj N 3 w) := by
    rw [PiLp.inner_apply]
    unfold sobolevPairing
    have hL : ∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
        conj ((inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w i).coeff k) *
          ((galerkinConvCLM N u v) i).coeff k := fun i => by
      have h := (PeriodicSobolev.hasSum_inner_eq
        (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w i) ((galerkinConvCLM N u v) i)).summable
      exact h.congr fun k => by simp
    have hR : ∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
        conj ((galerkinProj N 3 w i).coeff k) *
          ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).coeff k := fun i => by
      refine Summable.of_norm ?_
      have hprod : ∀ k : Fin 3 → ℤ, sobolevWeight 3 k * sobolevWeight (-3) k = 1 := fun k => by
        rw [← sobolevWeight_add]; simp
      have hrew : ∀ k : Fin 3 → ℤ,
          ‖conj ((galerkinProj N 3 w i).coeff k) *
            ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).coeff k‖ =
          ‖(galerkinProj N 3 w i).toWeighted k‖ *
            ‖((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).toWeighted k‖ := fun k => by
        rw [norm_mul, Complex.norm_conj, PeriodicSobolev.norm_toWeighted_eq,
            PeriodicSobolev.norm_toWeighted_eq]
        calc ‖(galerkinProj N 3 w i).coeff k‖ *
              ‖((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).coeff k‖
            = (sobolevWeight 3 k * sobolevWeight (-3) k) *
                (‖(galerkinProj N 3 w i).coeff k‖ *
                  ‖((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).coeff k‖) := by
              rw [hprod k, one_mul]
          _ = _ := by ring
      simp_rw [hrew]
      have hw : Summable fun k : Fin 3 → ℤ => ‖(galerkinProj N 3 w i).toWeighted k‖ ^ (2 : ℝ) :=
        (lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (galerkinProj N 3 w i).toWeighted).summable
      have hf : Summable fun k : Fin 3 → ℤ =>
          ‖((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).toWeighted k‖ ^ (2 : ℝ) :=
        (lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).toWeighted).summable
      exact (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hw hf).1
    have hlhs_eq : ∑ i : Fin 3,
          ⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w i, (galerkinConvCLM N u v) i⟫_ℂ =
        ∑ i : Fin 3, ∑' k : Fin 3 → ℤ,
          conj ((inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w i).coeff k) *
            ((galerkinConvCLM N u v) i).coeff k :=
      Finset.sum_congr rfl fun i _ => by
        rw [PeriodicSobolev.inner_eq_tsum]
        refine tsum_congr fun k => by simp
    rw [hlhs_eq, ← Summable.tsum_finsetSum (s := Finset.univ) fun i _ => hL i,
        ← Summable.tsum_finsetSum (s := Finset.univ) fun i _ => hR i]
    refine tsum_congr fun k => ?_
    by_cases hk : k ∈ freqCube 3 N
    · have hsym := leraySymbol_inner_eq k (fun l => (w l).coeff k)
        (fun l => ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) l).coeff k)
      simp only [coeff_inclusionVec, galerkinConvCLM_apply, coeff_galerkinLift,
        coeff_galerkinProj, hk, ↓reduceIte]
      exact hsym.symm
    · simp [galerkinConvCLM_apply, coeff_galerkinLift, coeff_galerkinProj, hk]
  have hswap : conj ⟪galerkinConvCLM N u v, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w⟫_ℂ =
      ⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w, galerkinConvCLM N u v⟫_ℂ :=
    inner_conj_symm (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w) (galerkinConvCLM N u v)
  rw [← Complex.conj_re ⟪galerkinConvCLM N u v, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w⟫_ℂ, hswap, h1,
      convectiveTrilinDiv_eq_pairing u v (isDivFree_galerkinProj N 3 w)]

theorem re_inner_galerkinConvCLM_self (N : ℕ) {u : PeriodicSobolevVec 3 0}
    (hu : u ∈ GalerkinSpace N) :
    (⟪galerkinConvCLM N u u, u⟫_ℂ).re = 0 := by
  let w : PeriodicSobolevVec 3 3 := galerkinLift N (s := 0) (t := 3) u
  have hinc : inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w = u := by
    rw [inclusionVec_galerkinLift, hu.1]
  have hpw : galerkinProj N 3 w = w := galerkinProj_galerkinLift N u
  have hdiv : IsDivFree (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w) :=
    isDivFree_inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (isDivFree_galerkinLift N u)
  rw [← hinc, re_inner_galerkinConvCLM_eq_trilin, hpw]
  exact convectiveTrilinDiv_self_eq_zero hdiv (isRealVec_galerkinLift N hu.2)

theorem norm_inclusion_galerkinConvCLM_le (N : ℕ) (u v : PeriodicSobolevVec 3 0) :
    ‖inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (galerkinConvCLM N u v)‖ ≤
      convectiveBound 3 * ‖u‖ * ‖v‖ := by
  rw [galerkinConvCLM_apply, inclusionVec_galerkinLift]
  refine (norm_galerkinProj_le N (-3) _).trans ?_
  exact norm_lerayConvCLM_le (by norm_num : (5 : ℝ) < 2 * 3) u v

/-- The restricted real-linear Stokes operator on `GalerkinSpace N`. -/
noncomputable def galerkinStokesSubCLM (N : ℕ) :
    GalerkinSpace N →L[ℝ] GalerkinSpace N :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨galerkinStokesCLM N u.1, galerkinStokesCLM_mem N u.2.2⟩
      map_add' := fun u v => Subtype.ext (map_add (galerkinStokesCLM N) u.1 v.1)
      map_smul' := fun c u => Subtype.ext (by
        change galerkinStokesCLM N ((c : ℂ) • u.1) = (c : ℂ) • galerkinStokesCLM N u.1
        exact map_smul (galerkinStokesCLM N) (c : ℂ) u.1) }
    ‖galerkinStokesCLM N‖
    (fun u => (galerkinStokesCLM N).le_opNorm u.1)

/-- The restricted real-bilinear convective operator on `GalerkinSpace N`. -/
noncomputable def galerkinConvSubCLM (N : ℕ) :
    GalerkinSpace N →L[ℝ] GalerkinSpace N →L[ℝ] GalerkinSpace N :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => ⟨galerkinConvCLM N u.1 v.1, galerkinConvCLM_mem N u.2.2 v.2.2⟩
          map_add' := fun v w => Subtype.ext (map_add (galerkinConvCLM N u.1) v.1 w.1)
          map_smul' := fun c v => Subtype.ext (by
            change galerkinConvCLM N u.1 ((c : ℂ) • v.1) = (c : ℂ) • galerkinConvCLM N u.1 v.1
            exact map_smul (galerkinConvCLM N u.1) (c : ℂ) v.1) }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => Subtype.ext
        (congrArg (fun T => T v.1) (map_add (galerkinConvCLM N) u₁.1 u₂.1))
      map_smul' := fun c u => LinearMap.ext fun v => Subtype.ext (by
        change galerkinConvCLM N ((c : ℂ) • u.1) v.1 = (c : ℂ) • galerkinConvCLM N u.1 v.1
        exact congrArg (fun T => T v.1) (map_smul (galerkinConvCLM N) (c : ℂ) u.1)) }
    ‖galerkinConvCLM N‖
    (fun u v => (galerkinConvCLM N).le_opNorm₂ u.1 v.1)

/-- The autonomous Galerkin vector field on `GalerkinSpace N`:
`F_N(u) = -ν A_N u - B_N(u, u)`. -/
noncomputable def galerkinRHS (ν : ℝ) (N : ℕ) (u : GalerkinSpace N) : GalerkinSpace N :=
  -ν • galerkinStokesSubCLM N u - galerkinConvSubCLM N u u

theorem contDiff_galerkinRHS (ν : ℝ) (N : ℕ) :
    ContDiff ℝ 1 (galerkinRHS ν N) :=
  ((-ν • galerkinStokesSubCLM N).contDiff).sub
    ((galerkinConvSubCLM N).contDiff.clm_apply contDiff_id)

private theorem norm_galerkinRHS_sub_le (ν : ℝ) (N : ℕ) {M : ℝ}
    {x y : GalerkinSpace N} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖galerkinRHS ν N x - galerkinRHS ν N y‖ ≤
      (|ν| * ‖galerkinStokesCLM N‖ + 2 * ‖galerkinConvCLM N‖ * M) * ‖x - y‖ := by
  have hdiff : (galerkinRHS ν N x - galerkinRHS ν N y).1 =
      -ν • galerkinStokesCLM N (x.1 - y.1) -
        (galerkinConvCLM N (x.1 - y.1) x.1 + galerkinConvCLM N y.1 (x.1 - y.1)) := by
    change (-ν • galerkinStokesCLM N x.1 - galerkinConvCLM N x.1 x.1) -
        (-ν • galerkinStokesCLM N y.1 - galerkinConvCLM N y.1 y.1) = _
    rw [map_sub (galerkinStokesCLM N), smul_sub, map_sub (galerkinConvCLM N), sub_apply,
        map_sub (galerkinConvCLM N y.1)]
    abel
  change ‖(galerkinRHS ν N x - galerkinRHS ν N y).1‖ ≤ _
  rw [hdiff]
  have h1 : ‖-ν • galerkinStokesCLM N (x.1 - y.1)‖ ≤ |ν| * ‖galerkinStokesCLM N‖ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((galerkinStokesCLM N).le_opNorm _) (abs_nonneg _)
  have h2 : ‖galerkinConvCLM N (x.1 - y.1) x.1‖ ≤ ‖galerkinConvCLM N‖ * M * ‖x - y‖ := by
    calc ‖galerkinConvCLM N (x.1 - y.1) x.1‖
        ≤ ‖galerkinConvCLM N‖ * ‖x.1 - y.1‖ * ‖x.1‖ := (galerkinConvCLM N).le_opNorm₂ _ _
      _ ≤ ‖galerkinConvCLM N‖ * ‖x - y‖ * M := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = ‖galerkinConvCLM N‖ * M * ‖x - y‖ := by ring
  have h3 : ‖galerkinConvCLM N y.1 (x.1 - y.1)‖ ≤ ‖galerkinConvCLM N‖ * M * ‖x - y‖ := by
    calc ‖galerkinConvCLM N y.1 (x.1 - y.1)‖
        ≤ ‖galerkinConvCLM N‖ * ‖y.1‖ * ‖x.1 - y.1‖ := (galerkinConvCLM N).le_opNorm₂ _ _
      _ ≤ ‖galerkinConvCLM N‖ * M * ‖x - y‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (norm_nonneg (galerkinConvCLM N))) (norm_nonneg _)
  calc ‖-ν • galerkinStokesCLM N (x.1 - y.1) -
          (galerkinConvCLM N (x.1 - y.1) x.1 + galerkinConvCLM N y.1 (x.1 - y.1))‖
      ≤ ‖-ν • galerkinStokesCLM N (x.1 - y.1)‖ +
          ‖galerkinConvCLM N (x.1 - y.1) x.1 + galerkinConvCLM N y.1 (x.1 - y.1)‖ :=
        norm_sub_le _ _
    _ ≤ ‖-ν • galerkinStokesCLM N (x.1 - y.1)‖ +
          (‖galerkinConvCLM N (x.1 - y.1) x.1‖ + ‖galerkinConvCLM N y.1 (x.1 - y.1)‖) :=
        add_le_add le_rfl (norm_add_le _ _)
    _ ≤ _ := by linarith

theorem re_inner_galerkinRHS_self (ν : ℝ) (N : ℕ) (u : GalerkinSpace N) :
    (⟪(galerkinRHS ν N u).1, u.1⟫_ℂ).re = -ν * gradNormSq u.1 := by
  change (⟪-ν • galerkinStokesCLM N u.1 - galerkinConvCLM N u.1 u.1, u.1⟫_ℂ).re =
    -ν * gradNormSq u.1
  rw [re_inner_sub_left, re_inner_smul_real_left,
      re_inner_galerkinStokesCLM_self N u.2, re_inner_galerkinConvCLM_self N u.2, sub_zero]

/-! ## Energy Identity, Global Existence, and Uniqueness -/

/-- Exact Galerkin energy equality for any differentiable solution on `[a, b]`. -/
theorem galerkin_energy_eq_on {ν : ℝ} {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → GalerkinSpace N}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (galerkinRHS ν N (u t)) (Icc a b) t) :
    (1 / 2 : ℝ) * ‖(u b).1‖ ^ 2 + ν * ∫ s in a..b, gradNormSq (u s).1 =
      (1 / 2 : ℝ) * ‖(u a).1‖ ^ 2 := by
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ‖(u s).1‖ ^ 2) (-ν * gradNormSq (u t).1)
        (Icc a b) t := by
    intro t ht
    have hv : HasDerivWithinAt (fun s => (u s).1) (galerkinRHS ν N (u t)).1 (Icc a b) t :=
      (GalerkinSpace N).subtypeL.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
    have hnorm := hv.inner ℝ hv
    have hreal : HasDerivWithinAt (fun s => ‖(u s).1‖ ^ 2)
        (2 * (⟪(galerkinRHS ν N (u t)).1, (u t).1⟫_ℂ).re) (Icc a b) t := by
      refine (hnorm.congr_of_mem (fun s _ => by
        change ‖(u s).1‖ ^ 2 = (⟪(u s).1, (u s).1⟫_ℂ).re
        exact (@real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 0) _ _ (u s).1).symm) ht).congr_deriv ?_
      change (⟪(u t).1, (galerkinRHS ν N (u t)).1⟫_ℂ).re +
          (⟪(galerkinRHS ν N (u t)).1, (u t).1⟫_ℂ).re = _
      rw [← inner_conj_symm (u t).1 (galerkinRHS ν N (u t)).1, Complex.conj_re]
      ring
    have hhalf := hreal.const_mul (1 / 2 : ℝ)
    refine hhalf.congr_deriv ?_
    rw [re_inner_galerkinRHS_self]; ring
  have hcont_u : ContinuousOn (fun s => (u s).1) (Icc a b) :=
    (GalerkinSpace N).subtypeL.continuous.comp_continuousOn fun t ht => (hu t ht).continuousWithinAt
  have hcont_grad : ContinuousOn (fun s => gradNormSq (u s).1) (Icc a b) := by
    have heq : EqOn (fun s => gradNormSq (u s).1)
        (fun s => (⟪galerkinStokesCLM N (u s).1, (u s).1⟫_ℂ).re) (Icc a b) :=
      fun s _ => (re_inner_galerkinStokesCLM_self N (u s).2).symm
    refine ContinuousOn.congr ?_ heq
    exact Complex.continuous_re.comp_continuousOn
      (((galerkinStokesCLM N).continuous.comp_continuousOn hcont_u).inner hcont_u)
  have hint : IntervalIntegrable (fun s => -ν * gradNormSq (u s).1) volume a b :=
    (continuousOn_const.mul hcont_grad).intervalIntegrable_of_Icc hab
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    hint
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Uniqueness of Galerkin solutions on any finite interval `[0, T]`. -/
theorem galerkin_unique {ν : ℝ} {N : ℕ} {T : ℝ} {u v : ℝ → GalerkinSpace N}
    (hu0 : u 0 = v 0)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (galerkinRHS ν N (u t)) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (galerkinRHS ν N (v t)) (Icc 0 T) t) :
    EqOn u v (Icc 0 T) := by
  have hu_cont : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  have hv_cont : ContinuousOn v (Icc 0 T) := fun t ht => (hv t ht).continuousWithinAt
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  let M : ℝ := max (max Mu Mv) 0
  let K : NNReal := ⟨|ν| * ‖galerkinStokesCLM N‖ + 2 * ‖galerkinConvCLM N‖ * M, by positivity⟩
  have hnhds : ∀ s ∈ Ico (0 : ℝ) T, Icc (0 : ℝ) T ∈ 𝓝[Ici s] s := fun s hs => by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio T, Iio_mem_nhds hs.2, fun τ hτ => ⟨hs.1.trans hτ.2, hτ.1.le⟩⟩
  exact ODE_solution_unique_of_mem_Icc_right (f := u) (g := v)
    (v := fun _ => galerkinRHS ν N) (s := fun _ => Metric.closedBall 0 M) (K := K)
    (a := 0) (b := T)
    (fun _ _ => LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm]
      have hxM : ‖x‖ ≤ M := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
      have hyM : ‖y‖ ≤ M := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
      exact norm_galerkinRHS_sub_le ν N hxM hyM)
    hu_cont (fun t ht => (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hMu t (Ico_subset_Icc_self ht)).trans ((le_max_left Mu Mv).trans (le_max_left _ 0)))
    hv_cont (fun t ht => (hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hMv t (Ico_subset_Icc_self ht)).trans ((le_max_right Mu Mv).trans (le_max_left _ 0)))
    hu0

/-- Global uniqueness of Galerkin solutions on `[0, ∞)` as a corollary of `galerkin_unique`. -/
theorem galerkin_unique_Ici {ν : ℝ} {N : ℕ} {u v : ℝ → GalerkinSpace N}
    (hu0 : u 0 = v 0)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (galerkinRHS ν N (u t)) (Ici 0) t)
    (hv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (galerkinRHS ν N (v t)) (Ici 0) t) :
    EqOn u v (Ici 0) :=
  fun T hT =>
    galerkin_unique (T := T) hu0
      (fun t ht => (hu t ht.1).mono Icc_subset_Ici_self)
      (fun t ht => (hv t ht.1).mono Icc_subset_Ici_self)
      ⟨hT, le_rfl⟩

/-- A global existence package for the `N`-mode Galerkin solution on `[0, ∞)`. -/
structure GalerkinSolution (ν : ℝ) (N : ℕ) (u₀ : PeriodicSobolevVec 3 0) where
  traj : ℝ → GalerkinSpace N
  init_eq : (traj 0).1 = galerkinProj N 0 u₀
  hasDerivWithinAt : ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt traj (galerkinRHS ν N (traj t)) (Ici 0) t

private theorem exists_galerkin_step {ν : ℝ} {N : ℕ} (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t₀ : ℝ) (x : GalerkinSpace N), ‖x‖ ≤ M →
      ∃ f : ℝ → GalerkinSpace N, f t₀ = x ∧
        ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivWithinAt f (galerkinRHS ν N (f t)) (Icc t₀ (t₀ + δ)) t := by
  let R : ℝ := M + 1
  have hR : 0 ≤ R := by linarith
  let L : ℝ := |ν| * ‖galerkinStokesCLM N‖ * R + ‖galerkinConvCLM N‖ * R ^ 2
  let Kval : ℝ := |ν| * ‖galerkinStokesCLM N‖ + 2 * ‖galerkinConvCLM N‖ * R
  let δ : ℝ := 1 / (L + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun t₀ x hx => ?_⟩
  let K : NNReal := ⟨Kval, by positivity⟩
  let Lnn : NNReal := ⟨L, by positivity⟩
  let tmin : Icc t₀ (t₀ + δ) := ⟨t₀, le_rfl, by linarith⟩
  have hpl : IsPicardLindelof (fun _ : ℝ => galerkinRHS ν N) tmin x 1 0 Lnn K :=
    { lipschitzOnWith := fun _ _ =>
        LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
          rw [dist_eq_norm, dist_eq_norm]
          have hyR : ‖y‖ ≤ R := (norm_le_insert' y x).trans (by
            have hd : ‖y - x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
            linarith)
          have hzR : ‖z‖ ≤ R := (norm_le_insert' z x).trans (by
            have hd : ‖z - x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
            linarith)
          exact norm_galerkinRHS_sub_le ν N hyR hzR
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ y hy => by
        have hyR : ‖y‖ ≤ R := (norm_le_insert' y x).trans (by
          have hd : ‖y - x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
          linarith)
        change ‖-ν • galerkinStokesCLM N y.1 - galerkinConvCLM N y.1 y.1‖ ≤ L
        have h1 : ‖-ν • galerkinStokesCLM N y.1‖ ≤ |ν| * ‖galerkinStokesCLM N‖ * R := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (((galerkinStokesCLM N).le_opNorm y.1).trans
              (mul_le_mul_of_nonneg_left hyR (norm_nonneg (galerkinStokesCLM N)))) (abs_nonneg _)
        have h2 : ‖galerkinConvCLM N y.1 y.1‖ ≤ ‖galerkinConvCLM N‖ * R ^ 2 := by
          calc ‖galerkinConvCLM N y.1 y.1‖
              ≤ ‖galerkinConvCLM N‖ * ‖y.1‖ * ‖y.1‖ := (galerkinConvCLM N).le_opNorm₂ _ _
            _ ≤ ‖galerkinConvCLM N‖ * R * R := mul_le_mul (mul_le_mul_of_nonneg_left hyR (norm_nonneg (galerkinConvCLM N))) hyR (norm_nonneg _) (by positivity)
            _ = ‖galerkinConvCLM N‖ * R ^ 2 := by ring
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      mul_max_le := by
        have hsub : max (t₀ + δ - t₀) (t₀ - t₀) = δ := by simp [max_eq_left hδ.le]
        change L * max (t₀ + δ - t₀) (t₀ - t₀) ≤ 1 - 0
        rw [hsub, sub_zero]
        dsimp only [δ]
        rw [mul_one_div, div_le_one (by positivity)]
        linarith }
  have hxmem : x ∈ Metric.closedBall x 0 := Metric.mem_closedBall_self le_rfl
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hxmem
  let f : ℝ → GalerkinSpace N := β.compProj
  have hf0 : f t₀ = x := by
    change β.compProj t₀ = x
    rw [ODE.FunSpace.compProj_val (t := tmin), ← hβ]
    exact ODE.FunSpace.next_apply₀ hpl hxmem β
  refine ⟨f, hf0, fun t ht => ?_⟩
  have hdw := ODE.hasDerivWithinAt_picard_Icc
    (⟨le_rfl, by linarith⟩ : t₀ ∈ Icc t₀ (t₀ + δ))
    hpl.continuousOn_uncurry
    β.continuous_compProj.continuousOn
    (fun _ _ => β.compProj_mem_closedBall hpl.mul_max_le)
    x ht
  refine hdw.congr_of_mem (fun t' ht' => ?_) ht
  change β.compProj t' = _
  nth_rw 1 [← hβ]
  rw [ODE.FunSpace.compProj_of_mem ht']
  exact ODE.FunSpace.next_apply hpl hxmem β

/-- **Global Existence of Galerkin Solutions**: for every viscosity `ν > 0`, truncation level
`N : ℕ`, and real-valued initial data `u₀ ∈ H⁰(𝕋³)³`, there exists a global `C¹` Galerkin
solution `u_N` on `[0, ∞)` with `u_N(0) = P_N u₀`. -/
theorem exists_galerkin_solution {ν : ℝ} (hν : 0 < ν) (N : ℕ)
    {u₀ : PeriodicSobolevVec 3 0} (hu₀ : IsRealVec u₀) :
    Nonempty (GalerkinSolution ν N u₀) := by
  let x₀ : GalerkinSpace N :=
    ⟨galerkinProj N 0 u₀, galerkinProj_idem N 0 u₀, isRealVec_galerkinProj N hu₀⟩
  obtain ⟨δ, hδ, hstep⟩ := exists_galerkin_step (ν := ν) (N := N) ‖x₀‖ (norm_nonneg x₀)
  have hind : ∀ n : ℕ, ∃ f : ℝ → GalerkinSpace N, f 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) (n * δ), HasDerivWithinAt f (galerkinRHS ν N (f t)) (Icc 0 (n * δ)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) (n * δ), ‖f t‖ ≤ ‖x₀‖) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => x₀, rfl, ?_, fun _ _ => le_rfl⟩
      intro t ht
      have hset : Icc (0 : ℝ) ((0 : ℕ) * δ) = {0} := by simp
      rw [hset] at ht ⊢
      rw [mem_singleton_iff.mp ht]
      rw [hasDerivWithinAt_iff_tendsto_slope]
      simp
    | succ n ih =>
      obtain ⟨f, hf0, hf, hfnorm⟩ := ih
      have hend : (n : ℝ) * δ ∈ Icc (0 : ℝ) ((n : ℝ) * δ) := ⟨by positivity, le_rfl⟩
      obtain ⟨g, hg0, hg⟩ := hstep (n * δ) (f (n * δ)) (hfnorm _ hend)
      let h : ℝ → GalerkinSpace N := fun t => if t ≤ n * δ then f t else g t
      have hne : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by push_cast; ring
      have hh0 : h 0 = x₀ := by simp [h, hf0, show (0 : ℝ) ≤ n * δ by positivity]
      have hderiv : ∀ t ∈ Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * δ),
          HasDerivWithinAt h (galerkinRHS ν N (h t)) (Icc 0 (((n + 1 : ℕ) : ℝ) * δ)) t := by
        intro t ht
        rw [hne] at ht ⊢
        by_cases hlt : t < n * δ
        · have h1 := hf t ⟨ht.1, hlt.le⟩
          have hmem : Icc (0 : ℝ) (n * δ) ∈ 𝓝[Icc (0 : ℝ) (n * δ + δ)] t := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Iio (n * δ), Iio_mem_nhds hlt, fun s hs => ⟨hs.2.1, hs.1.le⟩⟩
          have heq : EqOn h f (Icc 0 (n * δ)) := fun s hs => by simp [h, hs.2]
          have h2 : HasDerivWithinAt h (galerkinRHS ν N (h t)) (Icc 0 (n * δ)) t := by
            simpa only [heq ⟨ht.1, hlt.le⟩] using h1.congr heq (heq ⟨ht.1, hlt.le⟩)
          exact h2.mono_of_mem_nhdsWithin hmem
        · by_cases hgt : n * δ < t
          · have h1 := hg t ⟨hgt.le, ht.2⟩
            have hmem : Icc ((n : ℝ) * δ) (n * δ + δ) ∈ 𝓝[Icc (0 : ℝ) (n * δ + δ)] t := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Ioi (n * δ), Ioi_mem_nhds hgt, fun s hs => ⟨hs.1.le, hs.2.2⟩⟩
            have heq : EqOn h g (Icc (n * δ) (n * δ + δ)) := fun s hs => by
              dsimp only [h]
              split_ifs with hle
              · rw [le_antisymm hle hs.1, hg0]
              · rfl
            have h2 : HasDerivWithinAt h (galerkinRHS ν N (h t)) (Icc (n * δ) (n * δ + δ)) t := by
              simpa only [heq ⟨hgt.le, ht.2⟩] using h1.congr heq (heq ⟨hgt.le, ht.2⟩)
            exact h2.mono_of_mem_nhdsWithin hmem
          · have hteq : t = n * δ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst hteq
            have hleft : HasDerivWithinAt h (galerkinRHS ν N (h (n * δ)))
                (Icc 0 (n * δ)) (n * δ) := by
              have heq : EqOn h f (Icc 0 (n * δ)) := fun s hs => by simp [h, hs.2]
              simpa only [heq hend] using (hf (n * δ) hend).congr heq (heq hend)
            have hright : HasDerivWithinAt h (galerkinRHS ν N (h (n * δ)))
                (Icc (n * δ) (n * δ + δ)) (n * δ) := by
              have heq : EqOn h g (Icc (n * δ) (n * δ + δ)) := fun s hs => by
                dsimp only [h]
                split_ifs with hle
                · rw [le_antisymm hle hs.1, hg0]
                · rfl
              have htend : (n : ℝ) * δ ∈ Icc (n * δ) (n * δ + δ) := ⟨le_rfl, by linarith⟩
              simpa only [heq htend] using (hg (n * δ) htend).congr heq (heq htend)
            have hunion : Icc (0 : ℝ) (n * δ) ∪ Icc (n * δ) (n * δ + δ) = Icc 0 (n * δ + δ) :=
              Icc_union_Icc_eq_Icc (by positivity) (by linarith)
            rw [← hunion]
            exact hleft.union hright
      have hnorm : ∀ t ∈ Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * δ), ‖h t‖ ≤ ‖x₀‖ := by
        intro t ht
        have hen := galerkin_energy_eq_on (hab := ht.1)
          (fun s hs => (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
        have hgnn : 0 ≤ ∫ s in (0 : ℝ)..t, gradNormSq (h s).1 :=
          intervalIntegral.integral_nonneg ht.1 fun s _ => gradNormSq_nonneg _
        have hsq : ‖(h t).1‖ ^ 2 ≤ ‖x₀.1‖ ^ 2 := by
          rw [← hh0]
          nlinarith
        exact le_of_sq_le_sq hsq (norm_nonneg x₀)
      exact ⟨h, hh0, hderiv, hnorm⟩
  choose F hF0 hFderiv _hFnorm using hind
  have hF_agree : ∀ {m n : ℕ} {t : ℝ}, m ≤ n → t ∈ Icc (0 : ℝ) (m * δ) → F m t = F n t := by
    intro m n t hmn ht
    have hmn_δ : (m : ℝ) * δ ≤ (n : ℝ) * δ := by gcongr
    exact galerkin_unique (T := (m : ℝ) * δ) (by rw [hF0 m, hF0 n]) (hFderiv m)
      (fun s hs => (hFderiv n s ⟨hs.1, hs.2.trans hmn_δ⟩).mono (Icc_subset_Icc_right hmn_δ)) ht
  let idx : ℝ → ℕ := fun t => Nat.floor (t / δ) + 1
  let u : ℝ → GalerkinSpace N := fun t => F (idx t) t
  have hu_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) (n * δ) → u t = F n t := by
    intro n t ht
    dsimp only [u]
    have htid : t < (idx t : ℝ) * δ := by
      have h1 : t / δ < (idx t : ℝ) := by
        dsimp only [idx]; push_cast; exact Nat.lt_floor_add_one (t / δ)
      rwa [div_lt_iff₀ hδ] at h1
    rcases le_total (idx t) n with hle | hge
    · exact hF_agree hle ⟨ht.1, htid.le⟩
    · exact (hF_agree hge ht).symm
  refine ⟨⟨u, ?_, ?_⟩⟩
  · rw [hu_eq 0 ⟨le_rfl, by simp⟩, hF0 0]
  · intro t ht
    let n : ℕ := idx t
    have hlt : t < (n : ℝ) * δ := by
      have h1 : t / δ < (n : ℝ) := by
        dsimp only [n, idx]; push_cast; exact Nat.lt_floor_add_one (t / δ)
      rwa [div_lt_iff₀ hδ] at h1
    have hmem : Icc (0 : ℝ) (n * δ) ∈ 𝓝[Ici (0 : ℝ)] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio (n * δ), Iio_mem_nhds hlt, fun s hs => ⟨hs.2, hs.1.le⟩⟩
    have heq : EqOn u (F n) (Icc 0 (n * δ)) := fun s hs => hu_eq n hs
    have hder : HasDerivWithinAt u (galerkinRHS ν N (u t)) (Icc 0 (n * δ)) t := by
      simpa only [heq ⟨ht, hlt.le⟩] using (hFderiv n t ⟨ht, hlt.le⟩).congr heq (heq ⟨ht, hlt.le⟩)
    exact hder.mono_of_mem_nhdsWithin hmem

/-! ## Uniform A Priori Bounds and Weak Formulation -/

theorem galerkin_energy_eq {ν : ℝ} {N : ℕ} {u₀ : PeriodicSobolevVec 3 0}
    (S : GalerkinSolution ν N u₀) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖(S.traj t).1‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, gradNormSq (S.traj s).1 =
      (1 / 2 : ℝ) * ‖galerkinProj N 0 u₀‖ ^ 2 := by
  have h := galerkin_energy_eq_on (hab := ht) fun s hs =>
    (S.hasDerivWithinAt s hs.1).mono Icc_subset_Ici_self
  rwa [S.init_eq] at h

theorem norm_galerkin_le {ν : ℝ} (hν : 0 < ν) {N : ℕ} {u₀ : PeriodicSobolevVec 3 0}
    (S : GalerkinSolution ν N u₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖(S.traj t).1‖ ≤ ‖u₀‖ := by
  have hen := galerkin_energy_eq S ht
  have hgnn : 0 ≤ ∫ s in (0 : ℝ)..t, gradNormSq (S.traj s).1 :=
    intervalIntegral.integral_nonneg ht fun s _ => gradNormSq_nonneg _
  have h1 : ‖(S.traj t).1‖ ≤ ‖galerkinProj N 0 u₀‖ :=
    le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  exact h1.trans (norm_galerkinProj_le N 0 u₀)

/-- Uniform global bound on the time-integrated gradient seminorm `∫₀ᵗ ‖∇ u_N(s)‖² ds`
(the full `H¹` norm is only locally bounded in time when `u₀` has nonzero spatial mean). -/
theorem integral_gradNormSq_galerkin_le {ν : ℝ} (hν : 0 < ν) {N : ℕ}
    {u₀ : PeriodicSobolevVec 3 0} (S : GalerkinSolution ν N u₀) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, gradNormSq (S.traj s).1 ≤ ‖u₀‖ ^ 2 / (2 * ν) := by
  have hen := galerkin_energy_eq S ht
  have hproj : ‖galerkinProj N 0 u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj_le N 0 u₀) 2
  have hmul : ν * ∫ s in (0 : ℝ)..t, gradNormSq (S.traj s).1 ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
    nlinarith [sq_nonneg ‖(S.traj t).1‖]
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem norm_galerkinRHS_hneg3_le {ν : ℝ} (hν : 0 < ν) {N : ℕ}
    {u₀ : PeriodicSobolevVec 3 0} (S : GalerkinSolution ν N u₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (galerkinRHS ν N (S.traj t)).1‖ ≤
      ν * ‖u₀‖ + convectiveBound 3 * ‖u₀‖ ^ 2 := by
  have hbd := norm_galerkin_le hν S ht
  let inc : PeriodicSobolevVec 3 0 →L[ℝ] PeriodicSobolevVec 3 (-3) :=
    (inclusionVec (by norm_num : (-3 : ℝ) ≤ 0)).restrictScalars ℝ
  change ‖inc (-ν • galerkinStokesCLM N (S.traj t).1 -
    galerkinConvCLM N (S.traj t).1 (S.traj t).1)‖ ≤ _
  rw [map_sub, map_smul]
  have h1 : ‖-ν • inc (galerkinStokesCLM N (S.traj t).1)‖ ≤ ν * ‖u₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hν]
    exact mul_le_mul_of_nonneg_left
      ((norm_inclusion_galerkinStokesCLM_le N (S.traj t).1).trans hbd) hν.le
  have h2 : ‖inc (galerkinConvCLM N (S.traj t).1 (S.traj t).1)‖ ≤
      convectiveBound 3 * ‖u₀‖ ^ 2 := by
    calc ‖inclusionVec (by norm_num : (-3 : ℝ) ≤ 0)
            (galerkinConvCLM N (S.traj t).1 (S.traj t).1)‖
        ≤ convectiveBound 3 * ‖(S.traj t).1‖ * ‖(S.traj t).1‖ :=
          norm_inclusion_galerkinConvCLM_le N _ _
      _ ≤ convectiveBound 3 * ‖u₀‖ * ‖u₀‖ := by
          have hc : 0 ≤ convectiveBound 3 := by
            dsimp only [convectiveBound]; positivity
          gcongr
      _ = convectiveBound 3 * ‖u₀‖ ^ 2 := by ring
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Uniform `N`-independent Lipschitz estimate for Galerkin solutions in `H⁻³(𝕋³)³`. -/
theorem galerkin_lipschitz_hneg3 {ν : ℝ} (hν : 0 < ν) {N : ℕ}
    {u₀ : PeriodicSobolevVec 3 0} (S : GalerkinSolution ν N u₀)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (S.traj t).1 -
        inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (S.traj s).1‖ ≤
      (ν * ‖u₀‖ + convectiveBound 3 * ‖u₀‖ ^ 2) * |t - s| := by
  let Linc : GalerkinSpace N →L[ℝ] PeriodicSobolevVec 3 (-3) :=
    ((inclusionVec (by norm_num : (-3 : ℝ) ≤ 0)).restrictScalars ℝ).comp (GalerkinSpace N).subtypeL
  have hder : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun x => Linc (S.traj x)) (Linc (galerkinRHS ν N (S.traj τ)))
        (Ici 0) τ := fun τ hτ =>
    Linc.hasFDerivAt.comp_hasDerivWithinAt τ (S.hasDerivWithinAt τ hτ)
  have hbound : ∀ τ ∈ Ici (0 : ℝ),
      ‖Linc (galerkinRHS ν N (S.traj τ))‖ ≤
        ν * ‖u₀‖ + convectiveBound 3 * ‖u₀‖ ^ 2 :=
    fun τ hτ => norm_galerkinRHS_hneg3_le hν S hτ
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound (convex_Ici 0) hs ht
  simpa only [Real.norm_eq_abs, Linc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', Submodule.coe_subtypeL, Submodule.coe_subtype] using h

/-- Weak formulation (with boundary terms) satisfied by every Galerkin solution `S`. -/
theorem galerkin_weak_eq_boundary {ν : ℝ} {N : ℕ} {u₀ : PeriodicSobolevVec 3 0}
    (S : GalerkinSolution ν N u₀) {T : ℝ} (hT : 0 ≤ T)
    {φ φ' : ℝ → PeriodicSobolevVec 3 3}
    (hφ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_cont : ContinuousOn φ' (Icc 0 T)) :
    (⟪(S.traj T).1, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ T)⟫_ℂ).re -
        (⟪galerkinProj N 0 u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re -
        (∫ t in (0 : ℝ)..T, (⟪(S.traj t).1, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ' t)⟫_ℂ).re) +
        ν * (∫ t in (0 : ℝ)..T,
          (⟪(S.traj t).1, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re) +
        (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (S.traj t).1 (S.traj t).1 (galerkinProj N 3 (φ t))) =
      0 := by
  let inc0 : PeriodicSobolevVec 3 3 →L[ℝ] PeriodicSobolevVec 3 0 :=
    (inclusionVec (by norm_num : (0 : ℝ) ≤ 3)).restrictScalars ℝ
  let ψ : ℝ → ℝ := fun t => (⟪(S.traj t).1, inc0 (φ t)⟫_ℂ).re
  let u' : ℝ → PeriodicSobolevVec 3 0 := fun t => (galerkinRHS ν N (S.traj t)).1
  let f1 : ℝ → ℝ := fun t => (⟪(S.traj t).1, inc0 (φ' t)⟫_ℂ).re
  let f2 : ℝ → ℝ := fun t =>
    (⟪(S.traj t).1, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re
  let f3 : ℝ → ℝ := fun t =>
    convectiveTrilinDiv (S.traj t).1 (S.traj t).1 (galerkinProj N 3 (φ t))
  have hderiv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ψ (f1 t - ν * f2 t - f3 t) (Icc 0 T) t := by
    intro t ht
    let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
    have hu_d : HasDerivWithinAt (fun s => (S.traj s).1) (u' t) (Icc 0 T) t :=
      (GalerkinSpace N).subtypeL.hasFDerivAt.comp_hasDerivWithinAt t
        ((S.hasDerivWithinAt t ht.1).mono Icc_subset_Ici_self)
    have hφ_d : HasDerivWithinAt (fun s => inc0 (φ s)) (inc0 (φ' t)) (Icc 0 T) t :=
      inc0.hasFDerivAt.comp_hasDerivWithinAt t (hφ_deriv t ht)
    have hinn := hu_d.inner ℝ hφ_d
    refine hinn.congr_deriv ?_
    have hstokes : (⟪galerkinStokesCLM N (S.traj t).1, inc0 (φ t)⟫_ℂ).re = f2 t := by
      have h1 : ⟪galerkinStokesCLM N (S.traj t).1, inc0 (φ t)⟫_ℂ =
          ⟪(S.traj t).1, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PeriodicSobolev.inner_eq_tsum, PeriodicSobolev.inner_eq_tsum]
        refine tsum_congr fun k => ?_
        simp only [coeff_galerkinStokesCLM, coeff_negLaplacianH3, coeff_inclusionVec, inc0,
          ContinuousLinearMap.coe_restrictScalars']
        have hproj := congrArg (fun x : PeriodicSobolevVec 3 0 => (x i).coeff k) (S.traj t).2.1
        rw [coeff_galerkinProj] at hproj
        rw [← hproj]
        by_cases hk : k ∈ freqCube 3 N
        · simp only [hk, ↓reduceIte, map_mul, Complex.conj_ofReal]
          ring
        · simp [hk]
      rw [h1]
    have hconv : (⟪galerkinConvCLM N (S.traj t).1 (S.traj t).1, inc0 (φ t)⟫_ℂ).re = f3 t :=
      re_inner_galerkinConvCLM_eq_trilin N (S.traj t).1 (S.traj t).1 (φ t)
    change (⟪(S.traj t).1, inc0 (φ' t)⟫_ℂ).re +
        (⟪-ν • galerkinStokesCLM N (S.traj t).1 -
          galerkinConvCLM N (S.traj t).1 (S.traj t).1, inc0 (φ t)⟫_ℂ).re =
      f1 t - ν * f2 t - f3 t
    rw [re_inner_sub_left, re_inner_smul_real_left, hstokes, hconv]
    change f1 t + (-ν * f2 t - f3 t) = f1 t - ν * f2 t - f3 t
    ring
  have hu_cont : ContinuousOn (fun s => (S.traj s).1) (Icc 0 T) :=
    (GalerkinSpace N).subtypeL.continuous.comp_continuousOn fun t ht =>
      ((S.hasDerivWithinAt t ht.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    fun t ht => (hφ_deriv t ht).continuousWithinAt
  have hf1_cont : ContinuousOn f1 (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn (hu_cont.inner (inc0.continuous.comp_continuousOn hφ'_cont))
  have hf2_cont : ContinuousOn f2 (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn
      (hu_cont.inner (((inclusionVec (by norm_num : (0 : ℝ) ≤ 1)).comp negLaplacianH3).continuous.comp_continuousOn hφ_cont))
  have hf3_cont : ContinuousOn f3 (Icc 0 T) := by
    have heq : EqOn f3 (fun t =>
        (⟪galerkinConvCLM N (S.traj t).1 (S.traj t).1, inc0 (φ t)⟫_ℂ).re) (Icc 0 T) :=
      fun t _ => (re_inner_galerkinConvCLM_eq_trilin N _ _ _).symm
    refine ContinuousOn.congr ?_ heq
    have hcv : ContinuousOn (fun t => galerkinConvCLM N (S.traj t).1 (S.traj t).1) (Icc 0 T) :=
      (((galerkinConvCLM N).continuous.comp_continuousOn hu_cont).clm_apply hu_cont)
    exact Complex.continuous_re.comp_continuousOn (hcv.inner (inc0.continuous.comp_continuousOn hφ_cont))
  have hi1 : IntervalIntegrable f1 volume 0 T := hf1_cont.intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable f2 volume 0 T := hf2_cont.intervalIntegrable_of_Icc hT
  have hi3 : IntervalIntegrable f3 volume 0 T := hf3_cont.intervalIntegrable_of_Icc hT
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((hi1.sub (hi2.const_mul ν)).sub hi3)
  rw [intervalIntegral.integral_sub (hi1.sub (hi2.const_mul ν)) hi3,
      intervalIntegral.integral_sub hi1 (hi2.const_mul ν),
      intervalIntegral.integral_const_mul] at hftc
  have hψ0 : ψ 0 = (⟪galerkinProj N 0 u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re := by
    dsimp only [ψ, inc0]; rw [ContinuousLinearMap.coe_restrictScalars', S.init_eq]
  rw [hψ0] at hftc
  change ψ T - (⟪galerkinProj N 0 u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re -
      (∫ t in (0 : ℝ)..T, f1 t) + ν * (∫ t in (0 : ℝ)..T, f2 t) + (∫ t in (0 : ℝ)..T, f3 t) = 0
  linarith [hftc]

/-- Weak formulation for test functions vanishing at `t = T`. -/
theorem galerkin_weak_eq {ν : ℝ} {N : ℕ} {u₀ : PeriodicSobolevVec 3 0}
    (S : GalerkinSolution ν N u₀) {T : ℝ} (hT : 0 ≤ T)
    {φ φ' : ℝ → PeriodicSobolevVec 3 3}
    (hφ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_cont : ContinuousOn φ' (Icc 0 T))
    (hφT : φ T = 0) :
    -(∫ t in (0 : ℝ)..T, (⟪(S.traj t).1, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ' t)⟫_ℂ).re) +
        ν * (∫ t in (0 : ℝ)..T,
          (⟪(S.traj t).1, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re) +
        (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (S.traj t).1 (S.traj t).1 (galerkinProj N 3 (φ t))) =
      (⟪galerkinProj N 0 u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re := by
  have h := galerkin_weak_eq_boundary S hT hφ_deriv hφ'_cont
  rw [hφT, map_zero, inner_zero_right, Complex.zero_re, zero_sub] at h
  linarith [h]

end TruthMines.Core.Analysis.FluidKinetic.NavierStokes
