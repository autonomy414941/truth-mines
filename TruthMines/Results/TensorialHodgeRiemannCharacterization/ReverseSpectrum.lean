/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TensorialHodgeRiemannCharacterization.ClebschGordan
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Real-Spectrum Cyclic Permanent Test and Symmetric-Matrix Kähler Coupling

This module proves Sections 4.1–4.3 of the reverse direction (`←`) of
`Claim.kahlerPackage_iff_tensorCutHardLefschetz`:

1. **`RealSpectrumCore`**: `HasRealSpectrum` for linear operators on finite-dimensional `ℝ`-modules,
   uniform Hurwitz closure of real-rooted `ℝ`-polynomials (`real_roots_of_tendsto_poly`, covering
   both fixed-degree limits and degree-dropping block-compression limits), and real/imaginary
   eigenvector extraction for operators failing `HasRealSpectrum`.
2. **`CyclicPermanentTest` (§4.1)**: on any positively oriented open-cone member `(X, KX)` of
   `TensorCutClosure A₀ KA₀` of odd formal dimension `2d + 1` carrying a two-degree subspace
   `emb : U →ₗ[ℝ] X.piece d` with `L₀² · emb u = 0`, every directional operator `T : U →ₗ[ℝ] U`
   satisfying `D · emb u = L₀ · emb (T u)` has entirely real spectrum (`HasRealSpectrum T`).
   The proof uses a perturbed cyclic `m × m` matrix `M(ε, w)` whose permanent `A(ε) w + B(ε)` is
   linear in the final diagonal entry `w` with `A(0) = z₀^{m - 1} ≠ 0` (`z₀ = exp(i π / m)`),
   requiring only a single complex division `w(ε) = -B(ε) / A(ε)` and no fixed-point theorem.
3. **`SymMatrixKahlerGPDA` (§4.2)**: explicit formal-dimension-`3` commutative graded Poincaré
   duality `ℝ`-algebra `B_h = ℝ ⊕ V_h ⊕ V_h^* ⊕ ℝ` (`V_h = ℝ × Mat_{h×h}(ℝ) × ℝ^h`) satisfying
   `SatisfiesKahlerPackage` on an explicit Cauchy–Schwarz cone `K_h` and realizing every real
   symmetric `h × h` matrix `Y` as a two-degree directional operator on `ℝ^h`.
4. **`CoupledRealSpectrum` (§4.3)**: coupling `(X, U)` with `B_h` and `k - 1` copies of `ℙ¹` via
   `k` hyperplane cuts proves `HasRealSpectrum (∑ i, T_i ⊗ B_i)` for arbitrary finite families of
   directional operators `T_i` and real symmetric `h × h` matrices `B_i`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TensorialHodgeRiemannCharacterization

open scoped BigOperators DirectSum TensorProduct

section RealSpectrumCore

/-- A linear endomorphism `T : U →ₗ[ℝ] U` of a finite-dimensional real vector space has *entirely
real spectrum* if every complex root of its characteristic polynomial has zero imaginary part. -/
def HasRealSpectrum {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (T : U →ₗ[ℝ] U) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z T.charpoly = 0 → z.im = 0

/-- Uniform real-rootedness limit theorem (covering both fixed degree and degree drop):
if a sequence of real polynomials `p n` of degree `≤ N` with only real complex roots converges
pointwise on `ℝ` and `ℂ` to a nonzero polynomial `p₀` of degree `≤ N`, then every complex root of
`p₀` is real. -/
theorem real_roots_of_tendsto_poly (N : ℕ) (p : ℕ → Polynomial ℝ) (p₀ : Polynomial ℝ)
    (hp₀_ne : p₀ ≠ 0)
    (hdeg₀ : p₀.natDegree ≤ N)
    (hdeg : ∀ n : ℕ, (p n).natDegree ≤ N)
    (hreal : ∀ (n : ℕ) (z : ℂ), Polynomial.aeval z (p n) = 0 → z.im = 0)
    (heval_real : ∀ x : ℝ,
      Filter.Tendsto (fun n => Polynomial.eval x (p n)) Filter.atTop (nhds (Polynomial.eval x p₀)))
    (heval_complex : ∀ z : ℂ,
      Filter.Tendsto (fun n => Polynomial.aeval z (p n)) Filter.atTop
        (nhds (Polynomial.aeval z p₀))) :
    ∀ z₀ : ℂ, Polynomial.aeval z₀ p₀ = 0 → z₀.im = 0 := by
  intro z₀ hz₀
  by_contra him_ne
  have hβ_pos : 0 < |z₀.im| := abs_pos.mpr him_ne
  have hbound_n : ∀ (n : ℕ) (x : ℝ), |x - z₀.re| ≤ |z₀.im| →
      (Polynomial.eval x (p n)) ^ 2 ≤ (2 : ℝ) ^ N * Complex.normSq (Polynomial.aeval z₀ (p n)) := by
    intro n x hx
    by_cases hpn : p n = 0
    · simp [hpn]
    · let q : Polynomial ℂ := Polynomial.map (algebraMap ℝ ℂ) (p n)
      have hq_ne : q ≠ 0 := Polynomial.map_ne_zero hpn
      have hq_deg : q.natDegree ≤ N := le_trans Polynomial.natDegree_map_le (hdeg n)
      have hcard : q.roots.card ≤ N := le_trans (Polynomial.card_roots' q) hq_deg
      have hsplit : q = Polynomial.C q.leadingCoeff *
          (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
        Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits q)
      have heval_eq : ∀ w : ℂ,
          Polynomial.eval w q = q.leadingCoeff * (q.roots.map fun r => w - r).prod := by
        intro w
        conv_lhs => rw [hsplit]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.map_map]
        congr 2
        ext r
        simp
      have haeval_eq : ∀ w : ℂ, Polynomial.eval w q = Polynomial.aeval w (p n) := by
        intro w
        dsimp [q]
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      have hreal_eval : Complex.normSq (Polynomial.eval (x : ℂ) q) =
          (Polynomial.eval x (p n)) ^ 2 := by
        have hcoe : Polynomial.eval (x : ℂ) q = ((Polynomial.eval x (p n) : ℝ) : ℂ) := by
          rw [haeval_eq]
          exact Polynomial.aeval_algebraMap_apply ℂ x (p n)
        rw [hcoe, Complex.normSq_ofReal]
        ring
      have hz_eval : Complex.normSq (Polynomial.eval z₀ q) =
          Complex.normSq (Polynomial.aeval z₀ (p n)) := by
        rw [haeval_eq]
      have hroot_im : ∀ r ∈ q.roots, r.im = 0 := by
        intro r hr
        have h0 : Polynomial.eval r q = 0 := (Polynomial.mem_roots hq_ne).mp hr
        rw [haeval_eq] at h0
        exact hreal n r h0
      have hx_sq : (x - z₀.re) ^ 2 ≤ z₀.im ^ 2 := by
        have h1 : |x - z₀.re| ^ 2 ≤ |z₀.im| ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
        simpa [sq_abs] using h1
      -- Multiset product inequality: ∏ |x - r|² ≤ 2^(card) * ∏ |z₀ - r|²
      have hmult : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im = 0) →
          Complex.normSq (s.map fun r => (x : ℂ) - r).prod ≤
            (2 : ℝ) ^ s.card * Complex.normSq (s.map fun r => z₀ - r).prod := by
        intro s
        refine Multiset.induction_on s ?_ ?_
        · intro _
          simp
        · intro r t ih hrt
          have hr0 : r.im = 0 := hrt r (Multiset.mem_cons_self r t)
          have ht0 : ∀ r' ∈ t, r'.im = 0 := fun r' hr' => hrt r' (Multiset.mem_cons_of_mem hr')
          simp only [Multiset.map_cons, Multiset.prod_cons, Complex.normSq_mul,
            Multiset.card_cons, pow_succ']
          have hfac : Complex.normSq ((x : ℂ) - r) ≤ 2 * Complex.normSq (z₀ - r) := by
            rw [Complex.normSq_apply, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
              hr0, sub_zero, mul_zero, add_zero]
            have hquad : (x - r.re) * (x - r.re) ≤
                2 * (x - z₀.re) ^ 2 + 2 * ((z₀.re - r.re) * (z₀.re - r.re)) := by
              nlinarith [sq_nonneg ((x - z₀.re) - (z₀.re - r.re))]
            nlinarith [hx_sq]
          have h1 := mul_le_mul hfac (ih ht0) (Complex.normSq_nonneg _)
            (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
          calc
            Complex.normSq ((x : ℂ) - r) * Complex.normSq (Multiset.map (fun r' => (x : ℂ) - r') t).prod
              ≤ (2 * Complex.normSq (z₀ - r)) *
                  ((2 : ℝ) ^ t.card * Complex.normSq (Multiset.map (fun r' => z₀ - r') t).prod) := h1
            _ = 2 * (2 : ℝ) ^ t.card *
                  (Complex.normSq (z₀ - r) *
                    Complex.normSq (Multiset.map (fun r' => z₀ - r') t).prod) := by ring
      have hpow_le : (2 : ℝ) ^ q.roots.card ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard
      rw [← hreal_eval, ← hz_eval, heval_eq (x : ℂ), heval_eq z₀,
        Complex.normSq_mul, Complex.normSq_mul]
      have h2 := mul_le_mul_of_nonneg_left (hmult q.roots hroot_im)
        (Complex.normSq_nonneg q.leadingCoeff)
      have h3 : (2 : ℝ) ^ q.roots.card *
          Complex.normSq (Multiset.map (fun r => z₀ - r) q.roots).prod ≤
          (2 : ℝ) ^ N *
          Complex.normSq (Multiset.map (fun r => z₀ - r) q.roots).prod :=
        mul_le_mul_of_nonneg_right hpow_le (Complex.normSq_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left h3 (Complex.normSq_nonneg q.leadingCoeff)
      linarith
  -- Pass to the limit n → ∞ for every real x with |x - z₀.re| ≤ |z₀.im|
  have hzero_on_interval : ∀ x : ℝ, |x - z₀.re| ≤ |z₀.im| → Polynomial.eval x p₀ = 0 := by
    intro x hx
    have hL : Filter.Tendsto (fun n => (Polynomial.eval x (p n)) ^ 2) Filter.atTop
        (nhds ((Polynomial.eval x p₀) ^ 2)) :=
      (heval_real x).pow 2
    have hnorm_cont : Continuous Complex.normSq :=
      (Complex.continuous_re.mul Complex.continuous_re).add
        (Complex.continuous_im.mul Complex.continuous_im)
    have hR : Filter.Tendsto
        (fun n => (2 : ℝ) ^ N * Complex.normSq (Polynomial.aeval z₀ (p n))) Filter.atTop
        (nhds ((2 : ℝ) ^ N * Complex.normSq (Polynomial.aeval z₀ p₀))) :=
      (hnorm_cont.tendsto _).comp (heval_complex z₀) |>.const_mul ((2 : ℝ) ^ N)
    rw [hz₀, map_zero, mul_zero] at hR
    have hle : (Polynomial.eval x p₀) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun n => hbound_n n x hx)
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  -- Construct N + 1 distinct real roots of p₀
  let pt : ℕ → ℝ := fun k => z₀.re + ((k : ℝ) / ((N : ℝ) + 1)) * |z₀.im|
  have hpt_inj : Function.Injective pt := by
    intro k₁ k₂ h12
    dsimp [pt] at h12
    have hmul : ((k₁ : ℝ) / ((N : ℝ) + 1)) * |z₀.im| =
        ((k₂ : ℝ) / ((N : ℝ) + 1)) * |z₀.im| := by linarith
    have hdiv := mul_right_cancel₀ (ne_of_gt hβ_pos) hmul
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by
      have := congrArg (· * ((N : ℝ) + 1)) hdiv
      simpa [div_mul_cancel₀ _ hN1] using this
    exact Nat.cast_injective hcast
  have hsub : (Finset.range (N + 1)).image pt ⊆ p₀.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk_mem, rfl⟩
    have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by
      have hklt : k < N + 1 := Finset.mem_range.mp hk_mem
      exact_mod_cast le_of_lt hklt
    have hfrac_nonneg : 0 ≤ (k : ℝ) / ((N : ℝ) + 1) := by positivity
    have hfrac_le1 : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr hk_le
    have habs : |pt k - z₀.re| ≤ |z₀.im| := by
      dsimp [pt]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hfrac_nonneg, abs_abs]
      nlinarith
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp₀_ne]
    exact hzero_on_interval (pt k) habs
  have hcard1 : N + 1 = ((Finset.range (N + 1)).image pt).card := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  have hcard2 : ((Finset.range (N + 1)).image pt).card ≤ p₀.roots.toFinset.card :=
    Finset.card_le_card hsub
  have hcard3 : p₀.roots.toFinset.card ≤ p₀.roots.card := Multiset.toFinset_card_le _
  have hcard4 : p₀.roots.card ≤ N := le_trans (Polynomial.card_roots' p₀) hdeg₀
  omega

/-- Extraction of a nonzero real/imaginary eigenvector pair `(u_re, u_im)` from failure of
`HasRealSpectrum T`. -/
theorem exists_real_imag_eigenvector_of_not_hasRealSpectrum
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {T : U →ₗ[ℝ] U} (hnot : ¬ HasRealSpectrum T) :
    ∃ (α β : ℝ) (u_re u_im : U),
      β ≠ 0 ∧ (u_re ≠ 0 ∨ u_im ≠ 0) ∧
      T u_re = α • u_re - β • u_im ∧
      T u_im = β • u_re + α • u_im := by
  classical
  unfold HasRealSpectrum at hnot
  push Not at hnot
  rcases hnot with ⟨z, hz_root, hz_im⟩
  let d := Module.finrank ℝ U
  let b : Module.Basis (Fin d) ℝ U := Module.finBasis ℝ U
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b T
  let Mℂ : Matrix (Fin d) (Fin d) ℂ := M.map (algebraMap ℝ ℂ)
  have hdet0 : (Matrix.scalar (Fin d) z - Mℂ).det = 0 := by
    rw [← Matrix.eval_charpoly Mℂ z, Matrix.charpoly_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, LinearMap.charpoly_toMatrix T b]
    exact hz_root
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv_eq⟩
  have hMv : Mℂ.mulVec v = z • v := by
    ext i
    have hi := congrFun hv_eq i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply,
      Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
    have hsc : (Matrix.diagonal fun _ : Fin d => z).mulVec v i = z * v i := by
      simp [Matrix.mulVec_diagonal]
    rw [hsc] at hi
    exact hi.symm
  let u_re : U := b.equivFun.symm (fun i => (v i).re)
  let u_im : U := b.equivFun.symm (fun i => (v i).im)
  have hure_fun : b.equivFun u_re = fun i => (v i).re := b.equivFun.apply_symm_apply _
  have huim_fun : b.equivFun u_im = fun i => (v i).im := b.equivFun.apply_symm_apply _
  have hne_pair : u_re ≠ 0 ∨ u_im ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    ext i
    have hre_i : (v i).re = 0 := by
      have h1 := congrFun (congrArg b.equivFun hboth.1) i
      rw [hure_fun, map_zero, Pi.zero_apply] at h1
      exact h1
    have him_i : (v i).im = 0 := by
      have h2 := congrFun (congrArg b.equivFun hboth.2) i
      rw [huim_fun, map_zero, Pi.zero_apply] at h2
      exact h2
    exact Complex.ext hre_i him_i
  have hT_coord : ∀ i : Fin d,
      b.equivFun (T u_re) i = (z.re * (v i).re - z.im * (v i).im) ∧
      b.equivFun (T u_im) i = (z.im * (v i).re + z.re * (v i).im) := by
    intro i
    have hv_i := congrFun hMv i
    have hM_re : (Mℂ.mulVec v i).re = M.mulVec (fun j => (v j).re) i := by
      simp [Mℂ, Matrix.mulVec, dotProduct]
    have hM_im : (Mℂ.mulVec v i).im = M.mulVec (fun j => (v j).im) i := by
      simp [Mℂ, Matrix.mulVec, dotProduct]
    have hrepr_re : b.equivFun (T u_re) i = M.mulVec (fun j => (v j).re) i := by
      have hlin := LinearMap.toMatrix_mulVec_repr b b T u_re
      have hfun := congrFun hlin i
      change M.mulVec (b.equivFun u_re) i = b.equivFun (T u_re) i at hfun
      rw [hure_fun] at hfun
      exact hfun.symm
    have hrepr_im : b.equivFun (T u_im) i = M.mulVec (fun j => (v j).im) i := by
      have hlin := LinearMap.toMatrix_mulVec_repr b b T u_im
      have hfun := congrFun hlin i
      change M.mulVec (b.equivFun u_im) i = b.equivFun (T u_im) i at hfun
      rw [huim_fun] at hfun
      exact hfun.symm
    refine ⟨?_, ?_⟩
    · rw [hrepr_re, ← hM_re, hv_i]
      simp [Complex.mul_re]
    · rw [hrepr_im, ← hM_im, hv_i]
      simp [Complex.mul_im, add_comm]
  refine ⟨z.re, z.im, u_re, u_im, hz_im, hne_pair, ?_, ?_⟩
  · apply b.equivFun.injective
    ext i
    rw [(hT_coord i).1, map_sub, map_smul, map_smul]
    simp [hure_fun, huim_fun]
  · apply b.equivFun.injective
    ext i
    rw [(hT_coord i).2, map_add, map_smul, map_smul]
    simp [hure_fun, huim_fun]

theorem hasRealSpectrum_smul {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {T : U →ₗ[ℝ] U} (hT : HasRealSpectrum T) {c : ℝ} (hc : c ≠ 0) :
    HasRealSpectrum (c • T) := by
  classical
  intro z hz
  let d := Module.finrank ℝ U
  let b : Module.Basis (Fin d) ℝ U := Module.finBasis ℝ U
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b T
  let Mℂ : Matrix (Fin d) (Fin d) ℂ := M.map (algebraMap ℝ ℂ)
  have hcℂ : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hdet0 : (Matrix.scalar (Fin d) z - (c : ℂ) • Mℂ).det = 0 := by
    have hmap : ((c • M).map (algebraMap ℝ ℂ)) = (c : ℂ) • Mℂ := by
      ext i j; simp [Mℂ]
    have hsmul_mat : LinearMap.toMatrix b b (c • T) = c • M :=
      (LinearMap.toMatrix b b).map_smul c T
    rw [← hmap, ← Matrix.eval_charpoly _ z, Matrix.charpoly_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, ← hsmul_mat,
      LinearMap.charpoly_toMatrix (c • T) b]
    exact hz
  have hscale : Matrix.scalar (Fin d) z - (c : ℂ) • Mℂ =
      (c : ℂ) • (Matrix.scalar (Fin d) (z / (c : ℂ)) - Mℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply, mul_div_cancel₀ z hcℂ, mul_sub]
    · simp [Matrix.scalar_apply, hij]
  rw [hscale, Matrix.det_smul, Fintype.card_fin] at hdet0
  have hdet_zc : (Matrix.scalar (Fin d) (z / (c : ℂ)) - Mℂ).det = 0 :=
    (mul_eq_zero.mp hdet0).resolve_left (pow_ne_zero d hcℂ)
  have hroot_zc : Polynomial.aeval (z / (c : ℂ)) T.charpoly = 0 := by
    rw [← LinearMap.charpoly_toMatrix T b, Polynomial.aeval_def, ← Polynomial.eval_map,
      ← Matrix.charpoly_map, Matrix.eval_charpoly]
    exact hdet_zc
  have him0 : (z / (c : ℂ)).im = 0 := hT (z / (c : ℂ)) hroot_zc
  have hmul : z = (z / (c : ℂ)) * (c : ℂ) := (div_mul_cancel₀ z hcℂ).symm
  rw [hmul, Complex.mul_im, him0, zero_mul, Complex.ofReal_im, mul_zero, add_zero]

/-- Fixed-space operator limit closure of `HasRealSpectrum`: if `Tseq n : U →ₗ[ℝ] U` has real
spectrum for every `n : ℕ` and converges coordinatewise (for any linear functional `φ : U →ₗ[ℝ] ℝ`)
to `T₀ : U →ₗ[ℝ] U`, then `HasRealSpectrum T₀`. -/
theorem hasRealSpectrum_of_tendsto_op
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (Tseq : ℕ → (U →ₗ[ℝ] U)) (T₀ : U →ₗ[ℝ] U)
    (hreal : ∀ n : ℕ, HasRealSpectrum (Tseq n))
    (htend : ∀ (φ : U →ₗ[ℝ] ℝ) (u : U),
      Filter.Tendsto (fun n => φ (Tseq n u)) Filter.atTop (nhds (φ (T₀ u)))) :
    HasRealSpectrum T₀ := by
  classical
  let d := Module.finrank ℝ U
  let b : Module.Basis (Fin d) ℝ U := Module.finBasis ℝ U
  let Mseq : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => LinearMap.toMatrix b b (Tseq n)
  let M₀ : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b T₀
  have hM_tend : ∀ i j : Fin d,
      Filter.Tendsto (fun n => Mseq n i j) Filter.atTop (nhds (M₀ i j)) := by
    intro i j
    let coord_i : U →ₗ[ℝ] ℝ := (LinearMap.proj i).comp b.equivFun.toLinearMap
    have h1 := htend coord_i (b j)
    have heq : (fun n => coord_i (Tseq n (b j))) = fun n => Mseq n i j := by
      ext n
      simp [coord_i, Mseq, LinearMap.toMatrix_apply]
    have heq0 : coord_i (T₀ (b j)) = M₀ i j := by
      simp [coord_i, M₀, LinearMap.toMatrix_apply]
    rwa [heq, heq0] at h1
  have hp₀_monic : T₀.charpoly.Monic := by
    rw [← LinearMap.charpoly_toMatrix T₀ b]
    exact Matrix.charpoly_monic M₀
  have hp₀_deg : T₀.charpoly.natDegree ≤ d := by
    rw [← LinearMap.charpoly_toMatrix T₀ b, Matrix.charpoly_natDegree_eq_dim M₀, Fintype.card_fin]
  have hp_deg : ∀ n : ℕ, (Tseq n).charpoly.natDegree ≤ d := by
    intro n
    rw [← LinearMap.charpoly_toMatrix (Tseq n) b, Matrix.charpoly_natDegree_eq_dim (Mseq n),
      Fintype.card_fin]
  refine real_roots_of_tendsto_poly d (fun n => (Tseq n).charpoly) T₀.charpoly
    hp₀_monic.ne_zero hp₀_deg hp_deg hreal ?_ ?_
  · intro x
    have hval : ∀ (T : U →ₗ[ℝ] U),
        Polynomial.eval x T.charpoly =
          (Matrix.scalar (Fin d) x - LinearMap.toMatrix b b T).det := by
      intro T
      rw [← LinearMap.charpoly_toMatrix T b, Matrix.eval_charpoly]
    simp_rw [hval, Matrix.det_apply]
    refine tendsto_finsetSum _ fun σ _ => ?_
    have hprod : ∀ s : Finset (Fin d),
        Filter.Tendsto (fun n => ∏ i ∈ s, (Matrix.scalar (Fin d) x - Mseq n) (σ i) i)
          Filter.atTop (nhds (∏ i ∈ s, (Matrix.scalar (Fin d) x - M₀) (σ i) i)) := by
      intro s
      refine Finset.induction_on s (by simp) fun i t hit ih => ?_
      simp only [Finset.prod_insert hit]
      exact (tendsto_const_nhds.sub (hM_tend (σ i) i)).mul ih
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp only [hs, one_smul]
      exact hprod Finset.univ
    · simp only [hs, Units.neg_smul, one_smul]
      exact (hprod Finset.univ).neg
  · intro z
    have hval : ∀ (T : U →ₗ[ℝ] U),
        Polynomial.aeval z T.charpoly =
          (Matrix.scalar (Fin d) z - (LinearMap.toMatrix b b T).map (algebraMap ℝ ℂ)).det := by
      intro T
      rw [← LinearMap.charpoly_toMatrix T b, Polynomial.aeval_def, ← Polynomial.eval_map,
        ← Matrix.charpoly_map, Matrix.eval_charpoly]
    simp_rw [hval, Matrix.det_apply]
    refine tendsto_finsetSum _ fun σ _ => ?_
    have hprod : ∀ s : Finset (Fin d),
        Filter.Tendsto
          (fun n => ∏ i ∈ s, (Matrix.scalar (Fin d) z - (Mseq n).map (algebraMap ℝ ℂ)) (σ i) i)
          Filter.atTop
          (nhds (∏ i ∈ s, (Matrix.scalar (Fin d) z - M₀.map (algebraMap ℝ ℂ)) (σ i) i)) := by
      intro s
      refine Finset.induction_on s (by simp) fun i t hit ih => ?_
      simp only [Finset.prod_insert hit, Matrix.sub_apply, Matrix.map_apply]
      have hc : Filter.Tendsto (fun n => ((Mseq n (σ i) i : ℝ) : ℂ)) Filter.atTop
          (nhds ((M₀ (σ i) i : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (hM_tend (σ i) i)
      exact (tendsto_const_nhds.sub hc).mul ih
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp only [hs, one_smul]
      exact hprod Finset.univ
    · simp only [hs, Units.neg_smul, one_smul]
      exact (hprod Finset.univ).neg

end RealSpectrumCore

section CyclicPermanentTest

/-- Iterated addition `iterAdd a k = (k + 1) * a` defined so `iterAdd a (k + 1)` is definitionally
`a + iterAdd a k` (avoiding formal-dimension casts on iterated `tensorGPDA`). -/
def iterAdd (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => a + iterAdd a k

theorem iterAdd_eq_mul (a k : ℕ) : iterAdd a k = (k + 1) * a := by
  induction k with
  | zero => simp [iterAdd]
  | succ k ih =>
    simp only [iterAdd, ih]
    ring

/-- `(k + 1)`-fold tensor power `X^{⊗ (k + 1)}` of a graded Poincaré duality algebra `X`. -/
noncomputable def powGPDA {n : ℕ} (X : GradedPoincareDualityAlgebra n) :
    (k : ℕ) → GradedPoincareDualityAlgebra (iterAdd n k)
  | 0 => X
  | k + 1 => tensorGPDA X (powGPDA X k)

def powCone {n : ℕ} (X : GradedPoincareDualityAlgebra n) (KX : Set (X.piece 1)) :
    (k : ℕ) → Set ((powGPDA X k).piece 1)
  | 0 => KX
  | k + 1 => tensorCone X (powGPDA X k) KX (powCone X KX k)

theorem powGPDA_in_closure {n₀ n : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {X : GradedPoincareDualityAlgebra n} {KX : Set (X.piece 1)}
    (hTC : TensorCutClosure A₀ KA₀ n X KX) :
    ∀ k : ℕ, TensorCutClosure A₀ KA₀ (iterAdd n k) (powGPDA X k) (powCone X KX k)
  | 0 => hTC
  | k + 1 =>
    TensorCutClosure.tensor (powGPDA X (k + 1)) (powCone X KX (k + 1))
      hTC (powGPDA_in_closure hTC k)
      (isTensorProductGPDA_tensorGPDA X (powGPDA X k) KX (powCone X KX k))

theorem powCone_isOpenConvexCone {n : ℕ}
    {X : GradedPoincareDualityAlgebra n} {KX : Set (X.piece 1)}
    (hCone : IsOpenConvexCone KX) :
    ∀ k : ℕ, IsOpenConvexCone (powCone X KX k)
  | 0 => hCone
  | k + 1 => by
    have ih := powCone_isOpenConvexCone hCone k
    have himg : powCone X KX (k + 1) =
        tensorOneSumMap X (powGPDA X k) '' (KX ×ˢ powCone X KX k) := by
      ext z
      constructor
      · rintro ⟨x, hx, y, hy, hzx⟩
        exact ⟨(x, y), ⟨hx, hy⟩, Subtype.ext hzx.symm⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨x, hx, y, hy, tensorOneSumMap_coe X (powGPDA X k) (x, y)⟩
    rw [himg]
    exact isOpenConvexCone_map_surjective
      (tensorOneSumMap X (powGPDA X k))
      (tensorOneSumMap_surjective X (powGPDA X k))
      (isOpenConvexCone_prod hCone ih)

/-- Orientation positivity transfers to `tensorGPDA X Y`:
`deg((L₁ ⊗ 1 + 1 ⊗ L₂)^(m + n)) = (m + n).choose m * deg(L₁^m) * deg(L₂^n) > 0`. -/
theorem deg_pow_pos_tensorGPDA {m n : ℕ}
    (X : GradedPoincareDualityAlgebra m) (Y : GradedPoincareDualityAlgebra n)
    (L₁ : X.piece 1) (L₂ : Y.piece 1)
    (hpos₁ : 0 < X.deg ((L₁ : X.Carrier) ^ m))
    (hpos₂ : 0 < Y.deg ((L₂ : Y.Carrier) ^ n)) :
    0 < (tensorGPDA X Y).deg
      ((tensorOneSumMap X Y (L₁, L₂) : (tensorGPDA X Y).Carrier) ^ (m + n)) := by
  let a : X.Carrier ⊗[ℝ] Y.Carrier := (L₁ : X.Carrier) ⊗ₜ[ℝ] 1
  let b : X.Carrier ⊗[ℝ] Y.Carrier := 1 ⊗ₜ[ℝ] (L₂ : Y.Carrier)
  have hcomm : Commute a b := mul_comm a b
  have hapow : ∀ p : ℕ, a ^ p = ((L₁ : X.Carrier) ^ p) ⊗ₜ[ℝ] (1 : Y.Carrier) := by
    intro p
    induction p with
    | zero => simp [Algebra.TensorProduct.one_def]
    | succ p ih =>
      rw [pow_succ, ih]
      change (((L₁ : X.Carrier) ^ p) ⊗ₜ[ℝ] (1 : Y.Carrier)) *
        ((L₁ : X.Carrier) ⊗ₜ[ℝ] (1 : Y.Carrier)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
  have hbpow : ∀ q : ℕ, b ^ q = (1 : X.Carrier) ⊗ₜ[ℝ] ((L₂ : Y.Carrier) ^ q) := by
    intro q
    induction q with
    | zero => simp [Algebra.TensorProduct.one_def]
    | succ q ih =>
      rw [pow_succ, ih]
      change ((1 : X.Carrier) ⊗ₜ[ℝ] ((L₂ : Y.Carrier) ^ q)) *
        ((1 : X.Carrier) ⊗ₜ[ℝ] (L₂ : Y.Carrier)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ]
  have hcast_deg : ∀ (z : X.Carrier ⊗[ℝ] Y.Carrier) (c : ℕ),
      tensorDeg X Y (z * (c : X.Carrier ⊗[ℝ] Y.Carrier)) = (c : ℝ) * tensorDeg X Y z := by
    intro z c
    have h1 : (c : X.Carrier ⊗[ℝ] Y.Carrier) = (c : ℝ) • (1 : X.Carrier ⊗[ℝ] Y.Carrier) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
    rw [h1, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  change 0 < tensorDeg X Y ((a + b) ^ (m + n))
  rw [hcomm.add_pow, map_sum, Finset.sum_eq_single m]
  · have hsub : m + n - m = n := Nat.add_sub_cancel_left m n
    rw [hsub, hcast_deg, hapow m, hbpow n,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, tensorDeg_tmul]
    have hch_pos : 0 < ((Nat.choose (m + n) m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact mul_pos hch_pos (mul_pos hpos₁ hpos₂)
  · intro p hp_mem hpm
    rw [hcast_deg, hapow p, hbpow (m + n - p),
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, tensorDeg_tmul]
    rw [X.deg_vanish p hpm _ (pow_mem_piece_one X L₁.2 p), zero_mul, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- Factor injection `X.piece 1 →ₗ[ℝ] (powGPDA X k).piece 1` into slot `s : Fin (k + 1)`. -/
noncomputable def slotOneMap {n : ℕ} (X : GradedPoincareDualityAlgebra n) :
    (k : ℕ) → Fin (k + 1) → (X.piece 1 →ₗ[ℝ] (powGPDA X k).piece 1)
  | 0, _ => LinearMap.id
  | k + 1, s =>
    Fin.cases
      ((tensorOneSumMap X (powGPDA X k)).comp (LinearMap.inl ℝ (X.piece 1) ((powGPDA X k).piece 1)))
      (fun s' =>
        (tensorOneSumMap X (powGPDA X k)).comp
          ((LinearMap.inr ℝ (X.piece 1) ((powGPDA X k).piece 1)).comp (slotOneMap X k s')))
      s

/-- Row element `∑_{s : Fin (k + 1)} slotOneMap X k s (f s)` in `(powGPDA X k).piece 1`. -/
noncomputable def rowOneElem {n : ℕ} (X : GradedPoincareDualityAlgebra n) :
    (k : ℕ) → (Fin (k + 1) → X.piece 1) → (powGPDA X k).piece 1
  | 0, f => f 0
  | k + 1, f => tensorOneSumMap X (powGPDA X k) (f 0, rowOneElem X k (fun i => f i.succ))

theorem rowOneElem_eq_sum {n : ℕ} (X : GradedPoincareDualityAlgebra n) :
    ∀ (k : ℕ) (f : Fin (k + 1) → X.piece 1),
      rowOneElem X k f = ∑ s : Fin (k + 1), slotOneMap X k s (f s)
  | 0, f => by
    rw [Fin.sum_univ_one]
    rfl
  | k + 1, f => by
    rw [Fin.sum_univ_succ]
    show tensorOneSumMap X (powGPDA X k) (f 0, rowOneElem X k (fun i => f i.succ)) =
      tensorOneSumMap X (powGPDA X k) (f 0, 0) +
        ∑ i : Fin (k + 1), tensorOneSumMap X (powGPDA X k) (0, slotOneMap X k i (f i.succ))
    rw [rowOneElem_eq_sum X k (fun i => f i.succ)]
    have hsum_r : (∑ i : Fin (k + 1),
        tensorOneSumMap X (powGPDA X k) (0, slotOneMap X k i (f i.succ))) =
        tensorOneSumMap X (powGPDA X k) (0, ∑ i : Fin (k + 1), slotOneMap X k i (f i.succ)) := by
      have hcomp : ∀ i : Fin (k + 1),
          tensorOneSumMap X (powGPDA X k) (0, slotOneMap X k i (f i.succ)) =
            ((tensorOneSumMap X (powGPDA X k)).comp
              (LinearMap.inr ℝ (X.piece 1) ((powGPDA X k).piece 1)))
              (slotOneMap X k i (f i.succ)) := fun _ => rfl
      simp_rw [hcomp]
      rw [← map_sum]
      rfl
    rw [hsum_r, ← map_add]
    congr 1
    ext <;> simp

theorem rowOneElem_mem_powCone {n : ℕ} (X : GradedPoincareDualityAlgebra n)
    (KX : Set (X.piece 1)) :
    ∀ (k : ℕ) (f : Fin (k + 1) → X.piece 1),
      (∀ s : Fin (k + 1), f s ∈ KX) → rowOneElem X k f ∈ powCone X KX k
  | 0, _, hf => hf 0
  | k + 1, f, hf =>
    ⟨f 0, hf 0, rowOneElem X k (fun i => f i.succ),
      rowOneElem_mem_powCone X KX k _ (fun i => hf i.succ),
      tensorOneSumMap_coe X (powGPDA X k) _⟩

theorem powGPDA_pos_orient {n : ℕ} (X : GradedPoincareDualityAlgebra n)
    (L₀ : X.piece 1) (hpos : 0 < X.deg ((L₀ : X.Carrier) ^ n)) :
    ∀ k : ℕ,
      0 < (powGPDA X k).deg
        ((rowOneElem X k (fun _ => L₀) : (powGPDA X k).Carrier) ^ (iterAdd n k))
  | 0 => hpos
  | k + 1 =>
    deg_pow_pos_tensorGPDA X (powGPDA X k) L₀ (rowOneElem X k (fun _ => L₀))
      hpos (powGPDA_pos_orient X L₀ hpos k)

/-- A two-degree subspace `U` inside an odd-formal-dimension `(2d + 1)` positively oriented
open-cone member `(X, KX)` of `TensorCutClosure A₀ KA₀`, satisfying `L₀² · emb u = 0`. -/
structure TwoDegreeSummand {n₀ : ℕ}
    (A₀ : GradedPoincareDualityAlgebra n₀) (KA₀ : Set (A₀.piece 1))
    (U : Type*) [AddCommGroup U] [Module ℝ U] where
  d : ℕ
  X : GradedPoincareDualityAlgebra (2 * d + 1)
  KX : Set (X.piece 1)
  in_closure : TensorCutClosure A₀ KA₀ (2 * d + 1) X KX
  cone_KX : IsOpenConvexCone KX
  L₀ : X.piece 1
  L₀_mem : L₀ ∈ KX
  pos_L₀ : 0 < X.deg ((L₀ : X.Carrier) ^ (2 * d + 1))
  emb : U →ₗ[ℝ] X.piece d
  emb_injective : Function.Injective emb
  ann_two_L₀ : ∀ u : U, (L₀ : X.Carrier) * ((L₀ : X.Carrier) * (emb u : X.Carrier)) = 0

/-- `D ∈ S.X.piece 1` acts on `S.emb` as `T : U →ₗ[ℝ] U` relative to `S.L₀`. -/
def IsTwoDegreeDirection {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U) (D : S.X.piece 1) (T : U →ₗ[ℝ] U) : Prop :=
  ∀ u : U, (D : S.X.Carrier) * (S.emb u : S.X.Carrier) =
    (S.L₀ : S.X.Carrier) * (S.emb (T u) : S.X.Carrier)

theorem isTwoDegreeDirection_L₀ {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U) :
    IsTwoDegreeDirection S S.L₀ LinearMap.id :=
  fun _ => rfl

theorem isTwoDegreeDirection_linear_comb {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U)
    {D₁ D₂ : S.X.piece 1} {T₁ T₂ : U →ₗ[ℝ] U}
    (h₁ : IsTwoDegreeDirection S D₁ T₁) (h₂ : IsTwoDegreeDirection S D₂ T₂)
    (c₁ c₂ : ℝ) :
    IsTwoDegreeDirection S (c₁ • D₁ + c₂ • D₂) (c₁ • T₁ + c₂ • T₂) := by
  intro u
  change (c₁ • (D₁ : S.X.Carrier) + c₂ • (D₂ : S.X.Carrier)) * (S.emb u : S.X.Carrier) = _
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, h₁ u, h₂ u, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul,
    AddMemClass.coe_add, SetLike.val_smul, SetLike.val_smul, mul_add,
    mul_smul_comm, mul_smul_comm]

/-- Commutativity of `S.X` upgrades single-axiom `IsTwoDegreeDirection` to automatic 2-step
annihilation `H₁ * (H₂ * S.emb u) = 0` for any two directions `H₁, H₂`. -/
theorem two_step_ann_of_isTwoDegreeDirection {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U)
    {H₁ H₂ : S.X.piece 1} {T₁ T₂ : U →ₗ[ℝ] U}
    (h₁ : IsTwoDegreeDirection S H₁ T₁) (h₂ : IsTwoDegreeDirection S H₂ T₂)
    (u : U) :
    (H₁ : S.X.Carrier) * ((H₂ : S.X.Carrier) * (S.emb u : S.X.Carrier)) = 0 := by
  rw [h₂ u, ← mul_assoc, mul_comm (H₁ : S.X.Carrier) (S.L₀ : S.X.Carrier), mul_assoc,
    h₁ (T₂ u), S.ann_two_L₀ (T₁ (T₂ u))]

/-- Complex scalar multiplication `(re, im) ↦ (ζ.re • re - ζ.im • im, ζ.im • re + ζ.re • im)`
on `V × V`. -/
def csmulPair {V : Type*} [AddCommGroup V] [Module ℝ V] (ζ : ℂ) (p : V × V) : V × V :=
  (ζ.re • p.1 - ζ.im • p.2, ζ.im • p.1 + ζ.re • p.2)

@[simp]
theorem csmulPair_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (p : V × V) :
    csmulPair 0 p = 0 := by
  ext <;> simp [csmulPair]

@[simp]
theorem csmulPair_one {V : Type*} [AddCommGroup V] [Module ℝ V] (p : V × V) :
    csmulPair 1 p = p := by
  ext <;> simp [csmulPair]

theorem csmulPair_add {V : Type*} [AddCommGroup V] [Module ℝ V] (ζ₁ ζ₂ : ℂ) (p : V × V) :
    csmulPair (ζ₁ + ζ₂) p = csmulPair ζ₁ p + csmulPair ζ₂ p := by
  ext <;> simp [csmulPair, add_smul] <;> abel

@[simp]
theorem csmulPair_zero_right {V : Type*} [AddCommGroup V] [Module ℝ V] (ζ : ℂ) :
    csmulPair ζ (0 : V × V) = 0 := by
  ext <;> simp [csmulPair]

theorem csmulPair_add_right {V : Type*} [AddCommGroup V] [Module ℝ V] (ζ : ℂ) (p q : V × V) :
    csmulPair ζ (p + q) = csmulPair ζ p + csmulPair ζ q := by
  ext <;> simp [csmulPair, smul_add] <;> abel

theorem csmulPair_mul {V : Type*} [AddCommGroup V] [Module ℝ V] (ζ₁ ζ₂ : ℂ) (p : V × V) :
    csmulPair (ζ₁ * ζ₂) p = csmulPair ζ₁ (csmulPair ζ₂ p) := by
  ext
  · simp only [csmulPair, Complex.mul_re, Complex.mul_im, smul_sub, smul_add, smul_smul]
    rw [sub_smul, add_smul]
    abel
  · simp only [csmulPair, Complex.mul_re, Complex.mul_im, smul_sub, smul_add, smul_smul]
    rw [sub_smul, add_smul]
    abel

/-- Complexified tensor product of two real pairs `(v₁ + i v₂) ⊗ (w₁ + i w₂)` in `(V ⊗ W) × (V ⊗ W)`. -/
def ctmulPair {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (p : V × V) (q : W × W) : (V ⊗[ℝ] W) × (V ⊗[ℝ] W) :=
  (p.1 ⊗ₜ[ℝ] q.1 - p.2 ⊗ₜ[ℝ] q.2, p.1 ⊗ₜ[ℝ] q.2 + p.2 ⊗ₜ[ℝ] q.1)

theorem exists_dual_complex_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {x : E × E} (hx : x ≠ 0) :
    ∃ φ : E →ₗ[ℝ] ℝ, (φ x.1 : ℂ) + (φ x.2 : ℂ) * Complex.I ≠ 0 := by
  classical
  let bE := Module.finBasis ℝ E
  have hne : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hx (Prod.ext h0.1 h0.2)
  rcases hne with h1 | h2
  · have hex_i : ∃ i, bE.equivFun x.1 i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h1
      apply bE.equivFun.injective
      ext i; simp [hall i]
    rcases hex_i with ⟨i, hi⟩
    refine ⟨(LinearMap.proj i).comp bE.equivFun.toLinearMap, ?_⟩
    intro h0
    have hre := congrArg Complex.re h0
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_self, add_zero, Complex.zero_re] at hre
    exact hi hre
  · have hex_i : ∃ i, bE.equivFun x.2 i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h2
      apply bE.equivFun.injective
      ext i; simp [hall i]
    rcases hex_i with ⟨i, hi⟩
    refine ⟨(LinearMap.proj i).comp bE.equivFun.toLinearMap, ?_⟩
    intro h0
    have him := congrArg Complex.im h0
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at him
    exact hi him

theorem ctmulPair_ne_zero {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {p : V × V} {q : W × W} (hp : p ≠ 0) (hq : q ≠ 0) :
    ctmulPair p q ≠ 0 := by
  rcases exists_dual_complex_ne_zero hp with ⟨φ, hφ⟩
  rcases exists_dual_complex_ne_zero hq with ⟨ψ, hψ⟩
  let Φ : (V ⊗[ℝ] W) →ₗ[ℝ] ℝ :=
    TensorProduct.lift
      (LinearMap.mk₂ ℝ (fun v w => φ v * ψ w)
        (fun v₁ v₂ w => by rw [map_add, add_mul])
        (fun c v w => by simp only [map_smul, smul_eq_mul]; ring)
        (fun v w₁ w₂ => by rw [map_add, mul_add])
        (fun c v w => by simp only [map_smul, smul_eq_mul]; ring))
  intro hct0
  have hre0 : Φ (ctmulPair p q).1 = 0 := by rw [hct0]; exact map_zero Φ
  have him0 : Φ (ctmulPair p q).2 = 0 := by rw [hct0]; exact map_zero Φ
  dsimp [ctmulPair] at hre0 him0
  rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul] at hre0
  rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul] at him0
  simp only [LinearMap.mk₂_apply] at hre0 him0
  have hprod0 : ((φ p.1 : ℂ) + (φ p.2 : ℂ) * Complex.I) *
      ((ψ q.1 : ℂ) + (ψ q.2 : ℂ) * Complex.I) = 0 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_add, Complex.zero_re]
      linarith
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_add, Complex.zero_im]
      linarith
  exact mul_ne_zero hφ hψ hprod0

theorem ctmulPair_csmul_left {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (ζ : ℂ) (p : V × V) (q : W × W) :
    ctmulPair (csmulPair ζ p) q = csmulPair ζ (ctmulPair p q) := by
  ext
  · simp only [ctmulPair, csmulPair, TensorProduct.sub_tmul, TensorProduct.add_tmul,
      ← TensorProduct.smul_tmul', smul_sub, smul_add]
    abel
  · simp only [ctmulPair, csmulPair, TensorProduct.sub_tmul, TensorProduct.add_tmul,
      ← TensorProduct.smul_tmul', smul_sub, smul_add]
    abel

theorem ctmulPair_csmul_right {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (ζ : ℂ) (p : V × V) (q : W × W) :
    ctmulPair p (csmulPair ζ q) = csmulPair ζ (ctmulPair p q) := by
  ext
  · simp only [ctmulPair, csmulPair, TensorProduct.tmul_sub, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, smul_sub, smul_add]
    abel
  · simp only [ctmulPair, csmulPair, TensorProduct.tmul_sub, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, smul_sub, smul_add]
    abel

@[simp]
theorem ctmulPair_zero_left {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (q : W × W) :
    ctmulPair (0 : V × V) q = 0 := by
  ext <;> simp [ctmulPair]

@[simp]
theorem ctmulPair_zero_right {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (p : V × V) :
    ctmulPair p (0 : W × W) = 0 := by
  ext <;> simp [ctmulPair]

/-- Real algebra multiplication on both components of a complexified pair `(re, im) : R × R`. -/
def mulPair {R : Type*} [CommRing R] (a : R) (w : R × R) : R × R :=
  (a * w.1, a * w.2)

@[simp]
theorem mulPair_zero {R : Type*} [CommRing R] (a : R) :
    mulPair a (0 : R × R) = 0 := by
  ext <;> simp [mulPair]

theorem mulPair_add_left {R : Type*} [CommRing R] (a b : R) (w : R × R) :
    mulPair (a + b) w = mulPair a w + mulPair b w := by
  ext <;> simp [mulPair, add_mul]

theorem mulPair_add_right {R : Type*} [CommRing R] (a : R) (v w : R × R) :
    mulPair a (v + w) = mulPair a v + mulPair a w := by
  ext <;> simp [mulPair, mul_add]

theorem mulPair_mul {R : Type*} [CommRing R] (a b : R) (w : R × R) :
    mulPair (a * b) w = mulPair a (mulPair b w) := by
  ext <;> simp [mulPair, mul_assoc]

theorem mulPair_csmul {R : Type*} [CommRing R] [Algebra ℝ R] (a : R) (ζ : ℂ) (w : R × R) :
    mulPair a (csmulPair ζ w) = csmulPair ζ (mulPair a w) := by
  ext <;> simp [mulPair, csmulPair, mul_sub, mul_add]

theorem csmulPair_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    (s : Finset ι) (f : ι → ℂ) (p : V × V) :
    csmulPair (∑ i ∈ s, f i) p = ∑ i ∈ s, csmulPair (f i) p := by
  classical
  refine Finset.induction_on s (by simp) fun i t hit ih => ?_
  rw [Finset.sum_insert hit, csmulPair_add, ih, Finset.sum_insert hit]

theorem mulPair_finset_sum_left {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (w : R × R) :
    mulPair (∑ i ∈ s, f i) w = ∑ i ∈ s, mulPair (f i) w := by
  classical
  refine Finset.induction_on s (by ext <;> simp [mulPair]) fun i t hit ih => ?_
  rw [Finset.sum_insert hit, mulPair_add_left, ih, Finset.sum_insert hit]

/-- Boolean-indexed mixed tensor state in `(powGPDA X k).Carrier × (powGPDA X k).Carrier`,
placing `q` in slots `f s = true` and `p` in slots `f s = false`. -/
noncomputable def boolStatePair {n : ℕ} (X : GradedPoincareDualityAlgebra n)
    (p q : X.Carrier × X.Carrier) :
    (k : ℕ) → (Fin (k + 1) → Bool) → (powGPDA X k).Carrier × (powGPDA X k).Carrier
  | 0, f => if f 0 then q else p
  | k + 1, f =>
    ctmulPair (if f 0 then q else p) (boolStatePair X p q k (fun i => f i.succ))

theorem boolStatePair_false_mem_piece {n d : ℕ} (X : GradedPoincareDualityAlgebra n)
    {p : X.Carrier × X.Carrier} (q : X.Carrier × X.Carrier)
    (hp1 : p.1 ∈ X.piece d) (hp2 : p.2 ∈ X.piece d) :
    ∀ k : ℕ,
      (boolStatePair X p q k (fun _ => false)).1 ∈ (powGPDA X k).piece (iterAdd d k) ∧
      (boolStatePair X p q k (fun _ => false)).2 ∈ (powGPDA X k).piece (iterAdd d k)
  | 0 => ⟨hp1, hp2⟩
  | k + 1 => by
    rcases boolStatePair_false_mem_piece X q hp1 hp2 k with ⟨ih1, ih2⟩
    dsimp [boolStatePair, ctmulPair, iterAdd]
    refine ⟨?_, ?_⟩
    · exact Submodule.sub_mem _
        (tmul_mem_tensorPiece X (powGPDA X k) hp1 ih1)
        (tmul_mem_tensorPiece X (powGPDA X k) hp2 ih2)
    · exact Submodule.add_mem _
        (tmul_mem_tensorPiece X (powGPDA X k) hp1 ih2)
        (tmul_mem_tensorPiece X (powGPDA X k) hp2 ih1)

theorem boolStatePair_false_ne_zero {n : ℕ} (X : GradedPoincareDualityAlgebra n)
    {p q : X.Carrier × X.Carrier} (hp : p ≠ 0) :
    ∀ k : ℕ, boolStatePair X p q k (fun _ => false) ≠ 0
  | 0 => hp
  | k + 1 => by
    dsimp [boolStatePair]
    exact ctmulPair_ne_zero hp (boolStatePair_false_ne_zero X hp k)

theorem mulPair_slotOneMap_boolStatePair {n : ℕ} (X : GradedPoincareDualityAlgebra n)
    (p q : X.Carrier × X.Carrier) (H : X.piece 1) (ζ : ℂ)
    (hp : mulPair (H : X.Carrier) p = csmulPair ζ q)
    (hq : mulPair (H : X.Carrier) q = 0) :
    ∀ (k : ℕ) (s : Fin (k + 1)) (f : Fin (k + 1) → Bool),
      mulPair (slotOneMap X k s H : (powGPDA X k).Carrier) (boolStatePair X p q k f) =
        if f s then 0 else csmulPair ζ (boolStatePair X p q k (Function.update f s true))
  | 0, s, f => by
    have hs : s = 0 := Fin.ext (by omega)
    subst hs
    show mulPair (H : X.Carrier) (if f 0 then q else p) =
      if f 0 then (0 : X.Carrier × X.Carrier)
      else csmulPair ζ (if Function.update f 0 true 0 then q else p)
    by_cases hf0 : f 0 = true
    · rw [hf0]; simpa using hq
    · have hf0' : f 0 = false := Bool.eq_false_iff.mpr hf0
      rw [hf0']
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
      exact hp
  | k + 1, s, f => by
    let Zk := powGPDA X k
    have hmulL : ∀ (a : X.Carrier) (u : X.Carrier × X.Carrier) (v : Zk.Carrier × Zk.Carrier),
        (mulPair ((a ⊗ₜ[ℝ] (1 : Zk.Carrier) : X.Carrier ⊗[ℝ] Zk.Carrier)) (ctmulPair u v) :
          (X.Carrier ⊗[ℝ] Zk.Carrier) × (X.Carrier ⊗[ℝ] Zk.Carrier)) =
        ctmulPair (mulPair a u) v := by
      intro a u v
      ext <;> simp only [mulPair, ctmulPair, mul_sub, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hmulR : ∀ (b : Zk.Carrier) (u : X.Carrier × X.Carrier) (v : Zk.Carrier × Zk.Carrier),
        (mulPair (((1 : X.Carrier) ⊗ₜ[ℝ] b : X.Carrier ⊗[ℝ] Zk.Carrier)) (ctmulPair u v) :
          (X.Carrier ⊗[ℝ] Zk.Carrier) × (X.Carrier ⊗[ℝ] Zk.Carrier)) =
        ctmulPair u (mulPair b v) := by
      intro b u v
      ext <;> simp only [mulPair, ctmulPair, mul_sub, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    refine Fin.cases ?_ (fun s' => ?_) s
    · have hslot0 : ((slotOneMap X (k + 1) 0 H : (powGPDA X (k + 1)).Carrier) :
          X.Carrier ⊗[ℝ] Zk.Carrier) = (H : X.Carrier) ⊗ₜ[ℝ] (1 : Zk.Carrier) := by
        change ((tensorOneSumMap X Zk (H, 0) : (tensorGPDA X Zk).Carrier) :
          X.Carrier ⊗[ℝ] Zk.Carrier) = _
        rw [tensorOneSumMap_coe]
        change (H : X.Carrier) ⊗ₜ[ℝ] (1 : Zk.Carrier) + (1 : X.Carrier) ⊗ₜ[ℝ] (0 : Zk.Carrier) = _
        rw [TensorProduct.tmul_zero, add_zero]
      let lhs0 : (X.Carrier ⊗[ℝ] Zk.Carrier) × (X.Carrier ⊗[ℝ] Zk.Carrier) :=
        mulPair (slotOneMap X (k + 1) 0 H : (powGPDA X (k + 1)).Carrier)
          (boolStatePair X p q (k + 1) f)
      show lhs0 =
        if f 0 then (0 : (X.Carrier ⊗[ℝ] Zk.Carrier) × (X.Carrier ⊗[ℝ] Zk.Carrier))
        else csmulPair ζ (boolStatePair X p q (k + 1) (Function.update f 0 true))
      have hlhs : lhs0 =
          ctmulPair (mulPair (H : X.Carrier) (if f 0 then q else p))
            (boolStatePair X p q k (fun i => f i.succ)) := by
        dsimp [lhs0, boolStatePair]
        change mulPair (((slotOneMap X (k + 1) 0 H : (powGPDA X (k + 1)).Carrier) :
            X.Carrier ⊗[ℝ] Zk.Carrier))
          (ctmulPair (if f 0 then q else p) (boolStatePair X p q k (fun i => f i.succ))) = _
        rw [hslot0]
        exact hmulL (H : X.Carrier) _ _
      rw [hlhs]
      by_cases hf0 : f 0 = true
      · rw [hf0]
        simp only [↓reduceIte, hq, ctmulPair_zero_left]
      · have hf0' : f 0 = false := Bool.eq_false_iff.mpr hf0
        rw [hf0']
        simp only [Bool.false_eq_true, ↓reduceIte, hp, ctmulPair_csmul_left]
        have hupd_succ : (fun i : Fin (k + 1) => Function.update f 0 true i.succ) =
            fun i => f i.succ := by
          ext i
          exact Function.update_of_ne (Fin.succ_ne_zero i) true f
        dsimp [boolStatePair]
        rw [hupd_succ]
    · have hslots : ((slotOneMap X (k + 1) s'.succ H : (powGPDA X (k + 1)).Carrier) :
          X.Carrier ⊗[ℝ] Zk.Carrier) =
          (1 : X.Carrier) ⊗ₜ[ℝ] (slotOneMap X k s' H : Zk.Carrier) := by
        change ((tensorOneSumMap X Zk (0, slotOneMap X k s' H) : (tensorGPDA X Zk).Carrier) :
          X.Carrier ⊗[ℝ] Zk.Carrier) = _
        rw [tensorOneSumMap_coe]
        change (0 : X.Carrier) ⊗ₜ[ℝ] (1 : Zk.Carrier) +
          (1 : X.Carrier) ⊗ₜ[ℝ] (slotOneMap X k s' H : Zk.Carrier) = _
        rw [TensorProduct.zero_tmul, zero_add]
      let lhsS : (X.Carrier ⊗[ℝ] Zk.Carrier) × (X.Carrier ⊗[ℝ] Zk.Carrier) :=
        mulPair (slotOneMap X (k + 1) s'.succ H : (powGPDA X (k + 1)).Carrier)
          (boolStatePair X p q (k + 1) f)
      show lhsS =
        if f s'.succ then (0 : (X.Carrier ⊗[ℝ] Zk.Carrier) × (X.Carrier ⊗[ℝ] Zk.Carrier))
        else csmulPair ζ (boolStatePair X p q (k + 1) (Function.update f s'.succ true))
      have hlhs : lhsS =
          ctmulPair (if f 0 then q else p)
            (mulPair (slotOneMap X k s' H : Zk.Carrier)
              (boolStatePair X p q k (fun i => f i.succ))) := by
        dsimp [lhsS, boolStatePair]
        change mulPair (((slotOneMap X (k + 1) s'.succ H : (powGPDA X (k + 1)).Carrier) :
            X.Carrier ⊗[ℝ] Zk.Carrier))
          (ctmulPair (if f 0 then q else p) (boolStatePair X p q k (fun i => f i.succ))) = _
        rw [hslots]
        exact hmulR (slotOneMap X k s' H : Zk.Carrier) _ _
      rw [hlhs, mulPair_slotOneMap_boolStatePair X p q H ζ hp hq k s' (fun i => f i.succ)]
      by_cases hfs : f s'.succ = true
      · rw [hfs]
        simp only [↓reduceIte, ctmulPair_zero_right]
      · have hfs' : f s'.succ = false := Bool.eq_false_iff.mpr hfs
        rw [hfs']
        simp only [Bool.false_eq_true, ↓reduceIte, ctmulPair_csmul_right]
        have hupd0 : Function.update f s'.succ true 0 = f 0 :=
          Function.update_of_ne (Fin.succ_ne_zero s').symm true f
        have hupd_tail : (fun i : Fin (k + 1) => Function.update f s'.succ true i.succ) =
            Function.update (fun i : Fin (k + 1) => f i.succ) s' true := by
          ext i
          by_cases his : i = s'
          · subst his; simp
          · have hne : i.succ ≠ s'.succ := fun h => his (Fin.succ_inj.mp h)
            simp [Function.update_of_ne his, Function.update_of_ne hne]
        dsimp [boolStatePair]
        rw [hupd0, hupd_tail]

theorem mulPair_prod_slots_boolStatePair {n : ℕ} (X : GradedPoincareDualityAlgebra n)
    (p q : X.Carrier × X.Carrier) (k : ℕ)
    {ι : Type*} (l : List ι) (g : ι → Fin (k + 1)) (H : ι → X.piece 1) (ζ : ι → ℂ)
    (hp : ∀ i : ι, mulPair (H i : X.Carrier) p = csmulPair (ζ i) q)
    (hq : ∀ i : ι, mulPair (H i : X.Carrier) q = 0) :
    ∀ f : Fin (k + 1) → Bool,
      mulPair ((l.map fun i => (slotOneMap X k (g i) (H i) : (powGPDA X k).Carrier)).prod)
        (boolStatePair X p q k f) =
      if (l.map g).Nodup ∧ (∀ i ∈ l, f (g i) = false) then
        csmulPair ((l.map ζ).prod)
          (boolStatePair X p q k (fun s => f s || decide (s ∈ l.map g)))
      else 0 := by
  induction l with
  | nil =>
    intro f
    simp only [List.map_nil, List.prod_nil, List.nodup_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_self, ↓reduceIte, csmulPair_one, decide_false, Bool.or_false]
    ext <;> simp [mulPair]
  | cons a rest ih =>
    intro f
    simp only [List.map_cons, List.prod_cons]
    rw [mul_comm, mulPair_mul,
      mulPair_slotOneMap_boolStatePair X p q (H a) (ζ a) (hp a) (hq a) k (g a) f]
    by_cases hfa : f (g a) = true
    · rw [hfa]
      simp only [↓reduceIte, mulPair_zero]
      have hnot : ¬ ((g a :: List.map g rest).Nodup ∧ ∀ i ∈ a :: rest, f (g i) = false) := by
        rintro ⟨_, hall⟩
        have ha_false := hall a List.mem_cons_self
        rw [hfa] at ha_false
        exact Bool.noConfusion ha_false
      simp only [hnot, ↓reduceIte]
    · have hfa' : f (g a) = false := Bool.eq_false_iff.mpr hfa
      rw [hfa']
      simp only [Bool.false_eq_true, ↓reduceIte, mulPair_csmul,
        ih (Function.update f (g a) true)]
      by_cases hcond : (g a :: List.map g rest).Nodup ∧ ∀ i ∈ a :: rest, f (g i) = false
      · rcases hcond with ⟨hnodup, hall⟩
        rcases List.nodup_cons.mp hnodup with ⟨hnot_in, hnodup_rest⟩
        have hall_rest : ∀ i ∈ rest, Function.update f (g a) true (g i) = false := by
          intro i hi
          have hne : g i ≠ g a := fun heq => hnot_in (heq ▸ List.mem_map_of_mem hi)
          rw [Function.update_of_ne hne]
          exact hall i (List.mem_cons_of_mem a hi)
        have hcond_rest : (List.map g rest).Nodup ∧
            ∀ i ∈ rest, Function.update f (g a) true (g i) = false :=
          ⟨hnodup_rest, hall_rest⟩
        have hcond_full : (g a :: List.map g rest).Nodup ∧ ∀ i ∈ a :: rest, f (g i) = false :=
          ⟨hnodup, hall⟩
        split_ifs
        rw [← csmulPair_mul, mul_comm (ζ a)]
        have hfun_eq : (fun s => Function.update f (g a) true s || decide (s ∈ List.map g rest)) =
            (fun s => f s || decide (s ∈ g a :: List.map g rest)) := by
          funext s
          by_cases hsa : s = g a
          · subst hsa; simp
          · simp [hsa]
        rw [hfun_eq]
      · simp only [hcond, ↓reduceIte]
        have hnot_rest : ¬ ((List.map g rest).Nodup ∧
            ∀ i ∈ rest, Function.update f (g a) true (g i) = false) := by
          rintro ⟨hnodup_rest, hall_rest⟩
          apply hcond
          have hnot_in : g a ∉ List.map g rest := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨i, hi, hgi⟩
            have h1 := hall_rest i hi
            rw [hgi, Function.update_self] at h1
            exact Bool.noConfusion h1
          refine ⟨List.nodup_cons.mpr ⟨hnot_in, hnodup_rest⟩, ?_⟩
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi_rest
          · exact hfa'
          · have hne : g i ≠ g a := fun heq => hnot_in (heq ▸ List.mem_map_of_mem hi_rest)
            have h1 := hall_rest i hi_rest
            rwa [Function.update_of_ne hne] at h1
        simp only [hnot_rest, ↓reduceIte, csmulPair_zero_right]

/-- **Row-Product Permanent Identity on `powGPDA X k`**:
Multiplying `(emb u)^{⊗ (k + 1)}` by `(k + 1)` row elements `rowOneElem X k (H r)` yields
`Matrix.permanent ζ` times `(L₀ · emb u)^{⊗ (k + 1)}`. -/
theorem mulPair_prod_rows_eq_permanent {n : ℕ} (X : GradedPoincareDualityAlgebra n)
    (p q : X.Carrier × X.Carrier) (k : ℕ)
    (H : Fin (k + 1) → Fin (k + 1) → X.piece 1)
    (ζ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hp : ∀ r s : Fin (k + 1), mulPair (H r s : X.Carrier) p = csmulPair (ζ r s) q)
    (hq : ∀ r s : Fin (k + 1), mulPair (H r s : X.Carrier) q = 0) :
    mulPair (∏ r : Fin (k + 1), (rowOneElem X k (H r) : (powGPDA X k).Carrier))
      (boolStatePair X p q k (fun _ => false)) =
    csmulPair (Matrix.permanent ζ) (boolStatePair X p q k (fun _ => true)) := by
  classical
  let m := k + 1
  let Z := powGPDA X k
  have hrow_coe : ∀ r : Fin m,
      (rowOneElem X k (H r) : Z.Carrier) =
        ∑ s : Fin m, (slotOneMap X k s (H r s) : Z.Carrier) := by
    intro r
    rw [rowOneElem_eq_sum, Submodule.coe_sum]
  simp_rw [hrow_coe]
  rw [Fintype.prod_sum, mulPair_finset_sum_left]
  let univList : List (Fin m) := List.finRange m
  have huniv_nodup : univList.Nodup := List.nodup_finRange m
  have huniv_mem : ∀ r : Fin m, r ∈ univList := List.mem_finRange
  have hprod_eq_list : ∀ g : Fin m → Fin m,
      (∏ r : Fin m, (slotOneMap X k (g r) (H r (g r)) : Z.Carrier)) =
        (univList.map fun r => (slotOneMap X k (g r) (H r (g r)) : Z.Carrier)).prod := by
    intro g
    rw [← List.prod_toFinset _ huniv_nodup]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext r; simp [univList]
  have hterm : ∀ g : Fin m → Fin m,
      mulPair (∏ r : Fin m, (slotOneMap X k (g r) (H r (g r)) : Z.Carrier))
        (boolStatePair X p q k (fun _ => false)) =
      if Function.Injective g then
        csmulPair (∏ r : Fin m, ζ r (g r)) (boolStatePair X p q k (fun _ => true))
      else 0 := by
    intro g
    rw [hprod_eq_list g]
    have heval := mulPair_prod_slots_boolStatePair X p q k univList g
      (fun r => H r (g r)) (fun r => ζ r (g r))
      (fun r => hp r (g r)) (fun r => hq r (g r)) (fun _ => false)
    rw [heval]
    by_cases hinj : Function.Injective g
    · have hnodup_g : (univList.map g).Nodup := huniv_nodup.map hinj
      have hbij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, rfl⟩
      have hall_true : (fun s : Fin m => false || decide (s ∈ univList.map g)) =
          fun _ => true := by
        funext s
        rcases hbij.2 s with ⟨r, rfl⟩
        have hmem_gr : g r ∈ univList.map g := List.mem_map_of_mem (huniv_mem r)
        simp [hmem_gr]
      have hζ_prod : (univList.map fun r => ζ r (g r)).prod = ∏ r : Fin m, ζ r (g r) := by
        rw [← List.prod_toFinset _ huniv_nodup]
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext r; simp [univList]
      have hcond_g : (univList.map g).Nodup ∧ ∀ i ∈ univList, (false : Bool) = false :=
        ⟨hnodup_g, fun _ _ => rfl⟩
      split_ifs with h1
      · rw [hall_true, hζ_prod]
      · exact False.elim (h1 hcond_g)
    · have hnot_nodup : ¬ (univList.map g).Nodup := by
        intro hnd
        apply hinj
        have hcard : ((Finset.univ : Finset (Fin m)).image g).card =
            (Finset.univ : Finset (Fin m)).card := by
          have heq_fs : (univList.map g).toFinset = (Finset.univ : Finset (Fin m)).image g := by
            ext s; simp [univList, huniv_mem]
          rw [← heq_fs, List.toFinset_card_of_nodup hnd, List.length_map,
            List.length_finRange, Finset.card_fin]
        have hinjOn := Finset.injOn_of_card_image_eq hcard
        intro r₁ r₂ h12
        exact hinjOn (Finset.mem_univ r₁) (Finset.mem_univ r₂) h12
      simp [hinj, hnot_nodup]
  rw [Finset.sum_congr rfl fun g _ => hterm g, ← Finset.sum_filter]
  unfold Matrix.permanent
  rw [csmulPair_sum]
  refine Finset.sum_bij
    (fun g hg => (Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨(Finset.mem_filter.mp hg).2, rfl⟩)).symm)
    (fun _ _ => Finset.mem_univ _)
    (fun g₁ hg₁ g₂ hg₂ h12 => by
      funext r
      have hsym := congrArg Equiv.symm h12
      exact Equiv.congr_fun hsym r)
    (fun σ _ => ⟨⇑σ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.symm.injective⟩, by
      ext s; simp⟩)
    (fun g hg => by
      congr 1
      let e := Equiv.ofBijective g
        ((Fintype.bijective_iff_injective_and_card g).mpr ⟨(Finset.mem_filter.mp hg).2, rfl⟩)
      change ∏ r : Fin m, ζ r (e r) = ∏ s : Fin m, ζ (e.symm s) s
      exact (Equiv.prod_comp e.symm (fun r => ζ r (e r))).symm.trans
        (Finset.prod_congr rfl fun s _ => by simp))

/-- **Perturbed Cyclic Permanent Root Lemma (§4.1)**:
For every `δ > 0`, there exist `k : ℕ` (`m = k + 1 ≥ 3`) and an `m × m` complex matrix `ζ` with
`Matrix.permanent ζ = 0` whose entries either lie within `δ` of `1` or are positive reals `ε > 0`.
Because the permanent of the perturbed cyclic matrix is linear in the last diagonal entry `w` with
unperturbed coefficient `z₀^{m - 1} ≠ 0` (`z₀ = exp(i π / m)`), `w` is solved by a single complex
division without any fixed-point theorem. -/
theorem exists_cyclic_permanent_zero {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (ζ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
      Matrix.permanent ζ = 0 ∧
      ∀ r s : Fin (k + 1),
        (∃ ε : ℝ, 0 < ε ∧ ζ r s = (ε : ℂ)) ∨ ‖ζ r s - 1‖ < δ := by
  classical
  -- Step 1: pick k ≥ 2 (m = k + 1 ≥ 3) such that z₀ = exp(i π / m) satisfies ‖z₀ - 1‖ < δ / 2
  have hexp_tend : Filter.Tendsto
      (fun n : ℕ => Complex.exp (((Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun n : ℕ => Real.pi / ((n : ℝ) + 3))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 3 tendsto_natCast_atTop_atTop)
    have harg : Filter.Tendsto
        (fun n : ℕ => (((Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I))
        Filter.atTop (nhds 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp hdiv
      have h2 := h1.mul_const Complex.I
      simpa using h2
    have hexp0 := (Complex.continuous_exp.tendsto 0).comp harg
    rw [Complex.exp_zero] at hexp0
    exact hexp0
  have hev_z0 : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Complex.exp (((Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I) - 1‖ < δ / 2 :=
    (Metric.tendsto_atTop.mp hexp_tend (δ / 2) (half_pos hδ)) |>
      fun ⟨N, hN⟩ => Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        simpa [dist_eq_norm] using hN n hn⟩
  rcases Filter.eventually_atTop.mp hev_z0 with ⟨n₀, hn₀⟩
  let k : ℕ := n₀ + 2
  let m : ℕ := k + 1
  have hm3 : 3 ≤ m := by dsimp [m, k]; omega
  have hm_cast : (m : ℝ) = (n₀ : ℝ) + 3 := by dsimp [m, k]; push_cast; ring
  let z₀ : ℂ := Complex.exp (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hz₀_close : ‖z₀ - 1‖ < δ / 2 := by
    dsimp [z₀]; rw [hm_cast]; exact hn₀ n₀ le_rfl
  have hz₀_pow : z₀ ^ m = -1 := by
    dsimp [z₀]
    rw [← Complex.exp_nat_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg_eq : (m : ℂ) * (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      have hreal : (m : ℝ) * (Real.pi / (m : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hm_ne
      calc
        (m : ℂ) * (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)
          = (((m : ℝ) * (Real.pi / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = (Real.pi : ℂ) * Complex.I := by rw [hreal]
    rw [harg_eq, Complex.exp_pi_mul_I]
  have hz₀_m1 : z₀ ^ (m - 1) * z₀ = -1 := by
    rw [← pow_succ]
    have hexp : m - 1 + 1 = m := by omega
    rwa [hexp]
  have hz₀_m1_ne : z₀ ^ (m - 1) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hz₀_m1
    norm_num at hz₀_m1
  have hz₀_ratio : -(1 : ℂ) / (z₀ ^ (m - 1)) = z₀ := by
    rw [div_eq_iff hz₀_m1_ne]
    linear_combination -hz₀_m1
  -- Step 2: cyclic permutation cycPerm on Fin m
  let cycPerm : Equiv.Perm (Fin m) :=
    { toFun := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun j => ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := fun j => by
        ext; dsimp
        have h1 : (j.1 + 1) % m + (m - 1) ≡ j.1 + 1 + (m - 1) [MOD m] :=
          (Nat.mod_modEq (j.1 + 1) m).add_right (m - 1)
        have h2 : j.1 + 1 + (m - 1) = j.1 + m := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun j => by
        ext; dsimp
        have h1 : (j.1 + (m - 1)) % m + 1 ≡ j.1 + (m - 1) + 1 [MOD m] :=
          (Nat.mod_modEq (j.1 + (m - 1)) m).add_right 1
        have h2 : j.1 + (m - 1) + 1 = j.1 + m := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2] }
  have hcyc_ne : ∀ j : Fin m, cycPerm j ≠ j := by
    intro j hj
    have hv := congrArg Fin.val hj
    dsimp [cycPerm] at hv
    by_cases hlt : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : j.1 + 1 = m := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hcyc_dichot : ∀ σ : Equiv.Perm (Fin m),
      (∀ j : Fin m, σ j = j ∨ σ j = cycPerm j) → σ = Equiv.refl (Fin m) ∨ σ = cycPerm := by
    intro σ hσ
    by_cases hall_cyc : ∀ j : Fin m, σ j = cycPerm j
    · right; ext j; rw [hall_cyc j]
    · left
      push Not at hall_cyc
      rcases hall_cyc with ⟨j₀, hj₀_ne⟩
      have hj₀ : σ j₀ = j₀ := (hσ j₀).resolve_right hj₀_ne
      have hback : ∀ j : Fin m, σ j = j → σ (cycPerm.symm j) = cycPerm.symm j := by
        intro j hj_fix
        rcases hσ (cycPerm.symm j) with hfix | hcyc
        · exact hfix
        · rw [Equiv.apply_symm_apply] at hcyc
          have heq := σ.injective (hcyc.trans hj_fix.symm)
          have hfix' : cycPerm (cycPerm.symm j) = cycPerm.symm j := by
            rw [Equiv.apply_symm_apply]
            exact heq.symm
          exact False.elim (hcyc_ne (cycPerm.symm j) hfix')
      have hiter : ∀ d : ℕ, d ≤ m →
          σ ⟨(j₀.1 + m - d) % m, Nat.mod_lt _ (by omega)⟩ =
            ⟨(j₀.1 + m - d) % m, Nat.mod_lt _ (by omega)⟩ := by
        intro d
        induction d with
        | zero =>
          intro _
          have heq : (⟨(j₀.1 + m - 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j₀ := by
            ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
          rwa [heq]
        | succ d ih =>
          intro hd1
          have hprev := hback _ (ih (by omega))
          have hsym_eq : cycPerm.symm ⟨(j₀.1 + m - d) % m, Nat.mod_lt _ (by omega)⟩ =
              ⟨(j₀.1 + m - (d + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
            apply cycPerm.injective
            rw [Equiv.apply_symm_apply]
            ext; dsimp [cycPerm]
            have h1 : (j₀.1 + m - (d + 1)) % m + 1 ≡ j₀.1 + m - (d + 1) + 1 [MOD m] :=
              (Nat.mod_modEq (j₀.1 + m - (d + 1)) m).add_right 1
            have h2 : j₀.1 + m - (d + 1) + 1 = j₀.1 + m - d := by omega
            rw [h1, h2]
          rwa [hsym_eq] at hprev
      ext j
      let d : ℕ := if j.1 ≤ j₀.1 then j₀.1 - j.1 else m + j₀.1 - j.1
      have hdm : d ≤ m := by dsimp [d]; split_ifs <;> omega
      have hdj : (⟨(j₀.1 + m - d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
        ext; dsimp [d]
        split_ifs with hle
        · have heq : j₀.1 + m - (j₀.1 - j.1) = j.1 + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        · have heq : j₀.1 + m - (m + j₀.1 - j.1) = j.1 := by omega
          rw [heq, Nat.mod_eq_of_lt j.2]
      have hfix := hiter d hdm
      rw [hdj] at hfix
      exact congrArg Fin.val hfix
  -- Step 3: define perturbed cyclic matrix family cycMat ε w
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  let baseMat : ℝ → Matrix (Fin m) (Fin m) ℂ := fun ε i j =>
    if i = j then z₀ else if i = cycPerm j then 1 else (ε : ℂ)
  let cycMat : ℝ → ℂ → Matrix (Fin m) (Fin m) ℂ := fun ε w i j =>
    if i = lastIdx ∧ j = lastIdx then w else baseMat ε i j
  let A : ℝ → ℂ := fun ε =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ lastIdx = lastIdx),
      ∏ j ∈ Finset.univ.erase lastIdx, baseMat ε (σ j) j
  let B : ℝ → ℂ := fun ε =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ lastIdx ≠ lastIdx),
      ∏ j : Fin m, baseMat ε (σ j) j
  have hperm_linear : ∀ (ε : ℝ) (w : ℂ),
      Matrix.permanent (cycMat ε w) = A ε * w + B ε := by
    intro ε w
    unfold Matrix.permanent
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Equiv.Perm (Fin m) => σ lastIdx = lastIdx)]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hfix : σ lastIdx = lastIdx := (Finset.mem_filter.mp hσ).2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx), mul_comm]
      have hlast : cycMat ε w (σ lastIdx) lastIdx = w := by simp [cycMat, hfix]
      rw [hlast]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj_ne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
      simp [cycMat, hj_ne]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      have hne : σ lastIdx ≠ lastIdx := (Finset.mem_filter.mp hσ).2
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = lastIdx
      · subst hj; simp [cycMat, hne]
      · simp [cycMat, hj]
  -- Evaluate A 0 = z₀^(m - 1) and B 0 = 1
  have hA0 : A 0 = z₀ ^ (m - 1) := by
    dsimp [A]
    rw [Finset.sum_eq_single (Equiv.refl (Fin m))]
    · have hcard_erase : (Finset.univ.erase lastIdx).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ lastIdx), Finset.card_fin]
      have hconst : ∀ j ∈ Finset.univ.erase lastIdx,
          baseMat 0 ((Equiv.refl (Fin m)) j) j = z₀ := fun j _ => by simp [baseMat]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard_erase]
    · intro σ hσ hne_refl
      have hfix_last : σ lastIdx = lastIdx := (Finset.mem_filter.mp hσ).2
      by_contra hprod_ne
      have hall : ∀ j : Fin m, σ j = j ∨ σ j = cycPerm j := by
        intro j
        by_cases hj : j = lastIdx
        · subst hj; exact Or.inl hfix_last
        · have hj_mem : j ∈ Finset.univ.erase lastIdx :=
            Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          have hfac_ne : baseMat 0 (σ j) j ≠ 0 := fun h0 =>
            hprod_ne (Finset.prod_eq_zero hj_mem h0)
          dsimp [baseMat] at hfac_ne
          by_cases h1 : σ j = j
          · exact Or.inl h1
          · by_cases h2 : σ j = cycPerm j
            · exact Or.inr h2
            · simp [h1, h2] at hfac_ne
      rcases hcyc_dichot σ hall with rfl | rfl
      · exact hne_refl rfl
      · exact hcyc_ne lastIdx hfix_last
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  have hB0 : B 0 = 1 := by
    dsimp [B]
    rw [Finset.sum_eq_single cycPerm]
    · have hconst : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          baseMat 0 (cycPerm j) j = 1 := fun j _ => by
        have hne := hcyc_ne j
        simp [baseMat, hne]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const_one]
    · intro σ hσ hne_cyc
      have hne_last : σ lastIdx ≠ lastIdx := (Finset.mem_filter.mp hσ).2
      by_contra hprod_ne
      have hall : ∀ j : Fin m, σ j = j ∨ σ j = cycPerm j := by
        intro j
        have hfac_ne : baseMat 0 (σ j) j ≠ 0 := fun h0 =>
          hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        dsimp [baseMat] at hfac_ne
        by_cases h1 : σ j = j
        · exact Or.inl h1
        · by_cases h2 : σ j = cycPerm j
          · exact Or.inr h2
          · simp [h1, h2] at hfac_ne
      rcases hcyc_dichot σ hall with rfl | rfl
      · exact hne_last rfl
      · exact hne_cyc rfl
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc_ne lastIdx⟩))
  -- Step 4: continuity of A and B at ε = 0
  have hbase_cont : ∀ i j : Fin m, Continuous (fun ε : ℝ => baseMat ε i j) := by
    intro i j
    dsimp [baseMat]
    split_ifs
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_ofReal
  have hA_cont : Continuous A :=
    continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun j _ => hbase_cont (σ j) j
  have hB_cont : Continuous B :=
    continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun j _ => hbase_cont (σ j) j
  let εseq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < εseq n := fun n => by dsimp [εseq]; positivity
  have hε_tend : Filter.Tendsto εseq Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have hA_tend : Filter.Tendsto (fun n => A (εseq n)) Filter.atTop (nhds (z₀ ^ (m - 1))) := by
    rw [← hA0]; exact (hA_cont.tendsto 0).comp hε_tend
  have hB_tend : Filter.Tendsto (fun n => B (εseq n)) Filter.atTop (nhds 1) := by
    rw [← hB0]; exact (hB_cont.tendsto 0).comp hε_tend
  have hw_tend : Filter.Tendsto (fun n => -B (εseq n) / A (εseq n)) Filter.atTop (nhds z₀) := by
    rw [← hz₀_ratio]
    exact (hB_tend.neg).div hA_tend hz₀_m1_ne
  have hev_A_ne : ∀ᶠ n : ℕ in Filter.atTop, A (εseq n) ≠ 0 :=
    hA_tend.eventually_ne hz₀_m1_ne
  have hev_w_close : ∀ᶠ n : ℕ in Filter.atTop,
      ‖(-B (εseq n) / A (εseq n)) - z₀‖ < δ / 2 :=
    (Metric.tendsto_atTop.mp hw_tend (δ / 2) (half_pos hδ)) |>
      fun ⟨N, hN⟩ => Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        simpa [dist_eq_norm] using hN n hn⟩
  rcases (hev_A_ne.and hev_w_close).exists with ⟨n₁, hAn₁_ne, hwn₁_close⟩
  let ε₁ := εseq n₁
  let w₁ := -B ε₁ / A ε₁
  refine ⟨k, cycMat ε₁ w₁, ?_, ?_⟩
  · rw [hperm_linear ε₁ w₁]
    dsimp [w₁]
    rw [mul_div_cancel₀ (-B ε₁) hAn₁_ne, neg_add_cancel]
  · intro r s
    dsimp [cycMat]
    split_ifs with hlast
    · right
      calc
        ‖w₁ - 1‖ = ‖(w₁ - z₀) + (z₀ - 1)‖ := by congr 1; ring
        _ ≤ ‖w₁ - z₀‖ + ‖z₀ - 1‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hwn₁_close hz₀_close
        _ = δ := add_halves δ
    · dsimp [baseMat]
      split_ifs
      · right; exact lt_trans hz₀_close (half_lt_self hδ)
      · right; simp [hδ]
      · left; exact ⟨ε₁, hε_pos n₁, rfl⟩

/-- **Real-Spectrum Theorem for Two-Degree Summands (§4.1)**:
Under `TensorCutClosure` Hard Lefschetz, every directional operator `T : U →ₗ[ℝ] U` satisfying
`IsTwoDegreeDirection S D T` on a `TwoDegreeSummand A₀ KA₀ U` has entirely real spectrum. -/
theorem hasRealSpectrum_of_isTwoDegreeDirection {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    (hAllHL : ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
      TensorCutClosure A₀ KA₀ m C KC → SatisfiesHardLefschetz C KC)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U)
    {D : S.X.piece 1} {T : U →ₗ[ℝ] U} (hDir : IsTwoDegreeDirection S D T) :
    HasRealSpectrum T := by
  classical
  by_contra hnot
  rcases exists_real_imag_eigenvector_of_not_hasRealSpectrum hnot with
    ⟨α, β, u_re, u_im, hβ_ne, hu_ne, hT_re, hT_im⟩
  let lam : ℂ := ⟨α, β⟩
  -- Decompose any ζ : ℂ uniquely as cCoeff ζ + dCoeff ζ * lam
  let dCoeff : ℂ → ℝ := fun ζ => ζ.im / β
  let cCoeff : ℂ → ℝ := fun ζ => ζ.re - α * (ζ.im / β)
  have hζ_eq : ∀ ζ : ℂ, ((cCoeff ζ : ℝ) : ℂ) + ((dCoeff ζ : ℝ) : ℂ) * lam = ζ := by
    intro ζ
    apply Complex.ext
    · dsimp [cCoeff, dCoeff, lam]
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im]
      ring
    · dsimp [cCoeff, dCoeff, lam]
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero, zero_add]
      exact div_mul_cancel₀ ζ.im hβ_ne
  let dirElem : ℂ → S.X.piece 1 := fun ζ => cCoeff ζ • S.L₀ + dCoeff ζ • D
  have hdir1 : dirElem 1 = S.L₀ := by
    dsimp [dirElem, cCoeff, dCoeff]
    simp
  -- Continuity of dirElem : ℂ → S.X.piece 1 in moduleTopology ℝ (S.X.piece 1)
  let _ : TopologicalSpace (S.X.piece 1) := moduleTopology ℝ (S.X.piece 1)
  have _ : IsModuleTopology ℝ (S.X.piece 1) := ⟨rfl⟩
  have _ : ContinuousAdd (S.X.piece 1) := ModuleTopology.continuousAdd ℝ (S.X.piece 1)
  have _ : ContinuousSMul ℝ (S.X.piece 1) := ModuleTopology.continuousSMul ℝ (S.X.piece 1)
  have hcont_dir : Continuous dirElem := by
    have hd_cont : Continuous dCoeff := Complex.continuous_im.div_const β
    have hc_cont : Continuous cCoeff :=
      Complex.continuous_re.sub (continuous_const.mul hd_cont)
    exact (hc_cont.smul continuous_const).add (hd_cont.smul continuous_const)
  have hopen_pre : IsOpen (dirElem ⁻¹' S.KX) := S.cone_KX.1.preimage hcont_dir
  have hmem1 : (1 : ℂ) ∈ dirElem ⁻¹' S.KX := by
    change dirElem 1 ∈ S.KX; rw [hdir1]; exact S.L₀_mem
  rcases Metric.isOpen_iff.mp hopen_pre 1 hmem1 with ⟨δ, hδ_pos, hball⟩
  rcases exists_cyclic_permanent_zero hδ_pos with ⟨k, ζ, hperm0, hentries⟩
  let H : Fin (k + 1) → Fin (k + 1) → S.X.piece 1 := fun r s => dirElem (ζ r s)
  have hH_mem : ∀ r s : Fin (k + 1), H r s ∈ S.KX := by
    intro r s
    rcases hentries r s with ⟨ε, hε_pos, hζε⟩ | hclose
    · dsimp [H]
      rw [hζε]
      have hdir_ε : dirElem (ε : ℂ) = ε • S.L₀ := by
        dsimp [dirElem, cCoeff, dCoeff]
        simp
      rw [hdir_ε]
      exact S.cone_KX.2.2.2 ε hε_pos S.L₀ S.L₀_mem
    · apply hball
      simpa [Metric.mem_ball, dist_eq_norm] using hclose
  -- Set up u_pair and Lu_pair on S.X
  let u_pair : S.X.Carrier × S.X.Carrier := ((S.emb u_re : S.X.Carrier), (S.emb u_im : S.X.Carrier))
  let Lu_pair : S.X.Carrier × S.X.Carrier :=
    ((S.L₀ : S.X.Carrier) * (S.emb u_re : S.X.Carrier),
      (S.L₀ : S.X.Carrier) * (S.emb u_im : S.X.Carrier))
  have hu_pair_ne : u_pair ≠ 0 := by
    intro h0
    rcases hu_ne with h1 | h2
    · apply h1
      apply S.emb_injective
      apply Subtype.ext
      have hfst : (S.emb u_re : S.X.Carrier) = 0 := congrArg Prod.fst h0
      rw [map_zero, ZeroMemClass.coe_zero]
      exact hfst
    · apply h2
      apply S.emb_injective
      apply Subtype.ext
      have hsnd : (S.emb u_im : S.X.Carrier) = 0 := congrArg Prod.snd h0
      rw [map_zero, ZeroMemClass.coe_zero]
      exact hsnd
  have hH_dir : ∀ r s : Fin (k + 1),
      IsTwoDegreeDirection S (H r s)
        (cCoeff (ζ r s) • LinearMap.id + dCoeff (ζ r s) • T) := fun r s =>
    isTwoDegreeDirection_linear_comb S (isTwoDegreeDirection_L₀ S) hDir _ _
  have hp_act : ∀ r s : Fin (k + 1),
      mulPair (H r s : S.X.Carrier) u_pair = csmulPair (ζ r s) Lu_pair := by
    intro r s
    let c := cCoeff (ζ r s)
    let d := dCoeff (ζ r s)
    have hact_re := hH_dir r s u_re
    have hact_im := hH_dir r s u_im
    change ((H r s : S.X.Carrier) * (S.emb u_re : S.X.Carrier),
      (H r s : S.X.Carrier) * (S.emb u_im : S.X.Carrier)) = _
    rw [hact_re, hact_im]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hT_re, hT_im,
      map_add, map_sub, map_smul, AddMemClass.coe_add, Submodule.coe_sub, SetLike.val_smul,
      mul_add, mul_sub, mul_smul_comm]
    conv_rhs => rw [← hζ_eq (ζ r s)]
    have hre_cd : (((c : ℝ) : ℂ) + ((d : ℝ) : ℂ) * lam).re = c + d * α := by
      simp [lam]
    have him_cd : (((c : ℝ) : ℂ) + ((d : ℝ) : ℂ) * lam).im = d * β := by
      simp [lam]
    ext
    · dsimp [csmulPair, Lu_pair]
      change c • ((S.L₀ : S.X.Carrier) * (S.emb u_re : S.X.Carrier)) +
          d • (α • ((S.L₀ : S.X.Carrier) * (S.emb u_re : S.X.Carrier)) -
            β • ((S.L₀ : S.X.Carrier) * (S.emb u_im : S.X.Carrier))) =
        (((c : ℝ) : ℂ) + ((d : ℝ) : ℂ) * lam).re •
            ((S.L₀ : S.X.Carrier) * (S.emb u_re : S.X.Carrier)) -
          (((c : ℝ) : ℂ) + ((d : ℝ) : ℂ) * lam).im •
            ((S.L₀ : S.X.Carrier) * (S.emb u_im : S.X.Carrier))
      rw [hre_cd, him_cd, add_smul, smul_sub, smul_smul, smul_smul]
      abel
    · dsimp [csmulPair, Lu_pair]
      change c • ((S.L₀ : S.X.Carrier) * (S.emb u_im : S.X.Carrier)) +
          d • (β • ((S.L₀ : S.X.Carrier) * (S.emb u_re : S.X.Carrier)) +
            α • ((S.L₀ : S.X.Carrier) * (S.emb u_im : S.X.Carrier))) =
        (((c : ℝ) : ℂ) + ((d : ℝ) : ℂ) * lam).im •
            ((S.L₀ : S.X.Carrier) * (S.emb u_re : S.X.Carrier)) +
          (((c : ℝ) : ℂ) + ((d : ℝ) : ℂ) * lam).re •
            ((S.L₀ : S.X.Carrier) * (S.emb u_im : S.X.Carrier))
      rw [hre_cd, him_cd, add_smul, smul_add, smul_smul, smul_smul]
      abel
  have hq_ann : ∀ r s : Fin (k + 1), mulPair (H r s : S.X.Carrier) Lu_pair = 0 := by
    intro r s
    ext
    · exact two_step_ann_of_isTwoDegreeDirection S (hH_dir r s) (isTwoDegreeDirection_L₀ S) u_re
    · exact two_step_ann_of_isTwoDegreeDirection S (hH_dir r s) (isTwoDegreeDirection_L₀ S) u_im
  -- Apply permanent identity on Z = powGPDA S.X k
  let Z := powGPDA S.X k
  let KZ := powCone S.X S.KX k
  let Rrow : Fin (k + 1) → Z.piece 1 := fun r => rowOneElem S.X k (H r)
  have hRrow_mem : ∀ r : Fin (k + 1), Rrow r ∈ KZ :=
    fun r => rowOneElem_mem_powCone S.X S.KX k (H r) (hH_mem r)
  have hperm_apply := mulPair_prod_rows_eq_permanent S.X u_pair Lu_pair k H ζ hp_act hq_ann
  rw [hperm0, csmulPair_zero] at hperm_apply
  -- Apply Mixed Hard Lefschetz on Z at degree deg_k = iterAdd S.d k
  have hTC_Z : TensorCutClosure A₀ KA₀ (iterAdd (2 * S.d + 1) k) Z KZ :=
    powGPDA_in_closure S.in_closure k
  have hCone_Z : IsOpenConvexCone KZ := powCone_isOpenConvexCone S.cone_KX k
  have hOrient_Z : ∃ M₀ ∈ KZ, 0 < Z.deg ((M₀ : Z.Carrier) ^ (iterAdd (2 * S.d + 1) k)) :=
    ⟨rowOneElem S.X k (fun _ => S.L₀),
      rowOneElem_mem_powCone S.X S.KX k _ (fun _ => S.L₀_mem),
      powGPDA_pos_orient S.X S.L₀ S.pos_L₀ k⟩
  have hMHL_Z := satisfiesMixedHardLefschetz_on_closure hAllHL Z KZ hTC_Z hCone_Z hOrient_Z
  let deg_k := iterAdd S.d k
  have h2deg : 2 * deg_k ≤ iterAdd (2 * S.d + 1) k := by
    dsimp [deg_k]
    rw [iterAdd_eq_mul, iterAdd_eq_mul]
    nlinarith
  have hsub_dim : iterAdd (2 * S.d + 1) k - 2 * deg_k = k + 1 := by
    dsimp [deg_k]
    rw [iterAdd_eq_mul, iterAdd_eq_mul]
    have hmul_eq : (k + 1) * (2 * S.d + 1) = 2 * ((k + 1) * S.d) + (k + 1) := by ring
    rw [hmul_eq, Nat.add_sub_cancel_left]
  let Rcast : Fin (iterAdd (2 * S.d + 1) k - 2 * deg_k) → Z.piece 1 :=
    fun i => Rrow (Fin.cast hsub_dim i)
  have hRcast_mem : ∀ i, Rcast i ∈ KZ := fun i => hRrow_mem _
  have hMult := hMHL_Z deg_k h2deg Rcast hRcast_mem
  have hprod_eq : (∏ i, (Rcast i : Z.Carrier)) = ∏ r : Fin (k + 1), (Rrow r : Z.Carrier) := by
    refine Finset.prod_bij (fun i _ => Fin.cast hsub_dim i)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ => ⟨Fin.cast hsub_dim.symm r, Finset.mem_univ _, by ext; simp⟩)
      (fun _ _ => rfl)
  let state0 := boolStatePair S.X u_pair Lu_pair k (fun _ => false)
  have hstate_mem := boolStatePair_false_mem_piece S.X (p := u_pair) Lu_pair
    (S.emb u_re).2 (S.emb u_im).2 k
  have hmul1 : (∏ i, (Rcast i : Z.Carrier)) * state0.1 = 0 := by
    rw [hprod_eq]
    exact congrArg Prod.fst hperm_apply
  have hmul2 : (∏ i, (Rcast i : Z.Carrier)) * state0.2 = 0 := by
    rw [hprod_eq]
    exact congrArg Prod.snd hperm_apply
  have hs1 : state0.1 = 0 := hMult.2.1 state0.1 hstate_mem.1 hmul1
  have hs2 : state0.2 = 0 := hMult.2.1 state0.2 hstate_mem.2 hmul2
  exact boolStatePair_false_ne_zero S.X hu_pair_ne k (Prod.ext hs1 hs2)

end CyclicPermanentTest

/-! ## Section 3: Explicit Kähler Auxiliary GPDAs (`p1GPDA` and `symMatrixGPDA h`) -/

section P1AndSymMatrixKahlerGPDA

/-- Carrier of the formal-dimension-`1` Kähler algebra `H*(ℙ¹, ℝ) = ℝ[y]/(y²)`. -/
@[ext]
structure P1Carrier where
  c0 : ℝ
  c1 : ℝ

instance : Zero P1Carrier := ⟨⟨0, 0⟩⟩
instance : One P1Carrier := ⟨⟨1, 0⟩⟩
instance : Add P1Carrier := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Neg P1Carrier := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
instance : Sub P1Carrier := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
instance : Mul P1Carrier := ⟨fun a b => ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0⟩⟩
instance : SMul ℝ P1Carrier := ⟨fun r a => ⟨r * a.c0, r * a.c1⟩⟩

instance : CommRing P1Carrier where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · change (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0)
      ring
  one_mul a := by
    ext
    · exact one_mul a.c0
    · change 1 * a.c1 + 0 * a.c0 = a.c1; ring
  mul_one a := by
    ext
    · exact mul_one a.c0
    · change a.c0 * 0 + a.c1 * 1 = a.c1; ring
  zero_mul a := by
    ext
    · exact zero_mul a.c0
    · change 0 * a.c1 + 0 * a.c0 = 0; ring
  mul_zero a := by
    ext
    · exact mul_zero a.c0
    · change a.c0 * 0 + a.c1 * 0 = 0; ring
  left_distrib a b c := by
    ext
    · exact mul_add a.c0 b.c0 c.c0
    · change a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0)
      ring
  right_distrib a b c := by
    ext
    · exact add_mul a.c0 b.c0 c.c0
    · change (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0)
      ring
  mul_comm a b := by
    ext
    · exact mul_comm a.c0 b.c0
    · change a.c0 * b.c1 + a.c1 * b.c0 = b.c0 * a.c1 + b.c1 * a.c0; ring

instance : Module ℝ P1Carrier where
  one_smul a := by ext <;> exact one_mul _
  mul_smul r s a := by ext <;> exact mul_assoc r s _
  smul_zero r := by ext <;> exact mul_zero r
  smul_add r a b := by ext <;> exact mul_add r _ _
  add_smul r s a := by ext <;> exact add_mul r s _
  zero_smul a := by ext <;> exact zero_mul _

instance : Algebra ℝ P1Carrier :=
  Algebra.ofModule
    (fun r a b => by
      ext
      · exact mul_assoc r a.c0 b.c0
      · change (r * a.c0) * b.c1 + (r * a.c1) * b.c0 = r * (a.c0 * b.c1 + a.c1 * b.c0); ring)
    (fun r a b => by
      ext
      · change a.c0 * (r * b.c0) = r * (a.c0 * b.c0); ring
      · change a.c0 * (r * b.c1) + a.c1 * (r * b.c0) = r * (a.c0 * b.c1 + a.c1 * b.c0); ring)

@[simp] theorem P1Carrier.zero_c0 : (0 : P1Carrier).c0 = 0 := rfl
@[simp] theorem P1Carrier.zero_c1 : (0 : P1Carrier).c1 = 0 := rfl
@[simp] theorem P1Carrier.one_c0 : (1 : P1Carrier).c0 = 1 := rfl
@[simp] theorem P1Carrier.one_c1 : (1 : P1Carrier).c1 = 0 := rfl
@[simp] theorem P1Carrier.add_c0 (a b : P1Carrier) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem P1Carrier.add_c1 (a b : P1Carrier) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem P1Carrier.neg_c0 (a : P1Carrier) : (-a).c0 = -a.c0 := rfl
@[simp] theorem P1Carrier.neg_c1 (a : P1Carrier) : (-a).c1 = -a.c1 := rfl
@[simp] theorem P1Carrier.sub_c0 (a b : P1Carrier) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem P1Carrier.sub_c1 (a b : P1Carrier) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem P1Carrier.mul_c0 (a b : P1Carrier) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] theorem P1Carrier.mul_c1 (a b : P1Carrier) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] theorem P1Carrier.smul_c0 (r : ℝ) (a : P1Carrier) : (r • a).c0 = r * a.c0 := rfl
@[simp] theorem P1Carrier.smul_c1 (r : ℝ) (a : P1Carrier) : (r • a).c1 = r * a.c1 := rfl

def p1LinearEquiv : P1Carrier ≃ₗ[ℝ] ℝ × ℝ where
  toFun a := (a.c0, a.c1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by ext <;> rfl
  right_inv p := by ext <;> rfl

instance : FiniteDimensional ℝ P1Carrier :=
  Module.Finite.equiv p1LinearEquiv.symm

def p1Piece : ℕ → Submodule ℝ P1Carrier
  | 0 =>
    { carrier := {a | a.c1 = 0}
      add_mem' {a b} ha hb := by change a.c1 + b.c1 = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' r {a} ha := by change r * a.c1 = 0; rw [ha, mul_zero] }
  | 1 =>
    { carrier := {a | a.c0 = 0}
      add_mem' {a b} ha hb := by change a.c0 + b.c0 = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' r {a} ha := by change r * a.c0 = 0; rw [ha, mul_zero] }
  | _ + 2 => ⊥

noncomputable def p1Decomp : P1Carrier →ₗ[ℝ] ⨁ k : ℕ, p1Piece k where
  toFun a :=
    DirectSum.lof ℝ ℕ (fun k => ↥(p1Piece k)) 0 ⟨⟨a.c0, 0⟩, (rfl : (0 : ℝ) = 0)⟩ +
    DirectSum.lof ℝ ℕ (fun k => ↥(p1Piece k)) 1 ⟨⟨0, a.c1⟩, (rfl : (0 : ℝ) = 0)⟩
  map_add' a b := by
    have h0 : (⟨⟨(a + b).c0, 0⟩, (rfl : (0 : ℝ) = 0)⟩ : p1Piece 0) =
        ⟨⟨a.c0, 0⟩, (rfl : (0 : ℝ) = 0)⟩ + ⟨⟨b.c0, 0⟩, (rfl : (0 : ℝ) = 0)⟩ := by
      ext <;> simp
    have h1 : (⟨⟨0, (a + b).c1⟩, (rfl : (0 : ℝ) = 0)⟩ : p1Piece 1) =
        ⟨⟨0, a.c1⟩, (rfl : (0 : ℝ) = 0)⟩ + ⟨⟨0, b.c1⟩, (rfl : (0 : ℝ) = 0)⟩ := by
      ext <;> simp
    rw [h0, h1, map_add, map_add]
    abel
  map_smul' r a := by
    have h0 : (⟨⟨(r • a).c0, 0⟩, (rfl : (0 : ℝ) = 0)⟩ : p1Piece 0) =
        r • ⟨⟨a.c0, 0⟩, (rfl : (0 : ℝ) = 0)⟩ := by
      ext <;> simp
    have h1 : (⟨⟨0, (r • a).c1⟩, (rfl : (0 : ℝ) = 0)⟩ : p1Piece 1) =
        r • ⟨⟨0, a.c1⟩, (rfl : (0 : ℝ) = 0)⟩ := by
      ext <;> simp
    rw [h0, h1, map_smul, map_smul, RingHom.id_apply, smul_add]

instance : SetLike.GradedMonoid p1Piece where
  one_mem := (rfl : (1 : P1Carrier).c1 = 0)
  mul_mem i j a b ha hb := by
    match i, j with
    | 0, 0 =>
      have ha' : a.c1 = 0 := ha
      have hb' : b.c1 = 0 := hb
      change a.c0 * b.c1 + a.c1 * b.c0 = 0
      rw [ha', hb']; ring
    | 0, 1 =>
      have hb' : b.c0 = 0 := hb
      change a.c0 * b.c0 = 0
      rw [hb', mul_zero]
    | 1, 0 =>
      have ha' : a.c0 = 0 := ha
      change a.c0 * b.c0 = 0
      rw [ha', zero_mul]
    | 1, 1 =>
      have ha' : a.c0 = 0 := ha
      have hb' : b.c0 = 0 := hb
      have h0 : a * b = 0 := by ext <;> simp [ha', hb']
      simp [p1Piece, h0]
    | 0, n + 2 =>
      have hb' : b = 0 := hb
      simp [hb']
    | 1, n + 2 =>
      have hb' : b = 0 := hb
      simp [hb']
    | n + 2, j =>
      have ha' : a = 0 := ha
      simp [ha']

noncomputable instance : DirectSum.Decomposition p1Piece where
  decompose' := p1Decomp
  left_inv a := by
    simp only [p1Decomp, LinearMap.coe_mk, AddHom.coe_mk, map_add, DirectSum.lof_eq_of]
    ext <;> simp
  right_inv d := by
    have hcomp : p1Decomp.comp (DirectSum.coeLinearMap p1Piece) = LinearMap.id := by
      refine DirectSum.linearMap_ext ℝ fun k => ?_
      apply LinearMap.ext
      intro u
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      match k with
      | 0 =>
        have hu : u.1.c1 = 0 := u.2
        have hzero : (⟨⟨0, u.1.c1⟩, (rfl : (0 : ℝ) = 0)⟩ : p1Piece 1) = 0 := by ext <;> simp [hu]
        have heq : (⟨⟨u.1.c0, 0⟩, (rfl : (0 : ℝ) = 0)⟩ : p1Piece 0) = u := by ext <;> simp [hu]
        simp [p1Decomp, DirectSum.lof_eq_of, hzero, heq]
      | 1 =>
        have hu : u.1.c0 = 0 := u.2
        have hzero : (⟨⟨u.1.c0, 0⟩, (rfl : (0 : ℝ) = 0)⟩ : p1Piece 0) = 0 := by ext <;> simp [hu]
        have heq : (⟨⟨0, u.1.c1⟩, (rfl : (0 : ℝ) = 0)⟩ : p1Piece 1) = u := by ext <;> simp [hu]
        simp [p1Decomp, DirectSum.lof_eq_of, hzero, heq]
      | n + 2 =>
        have hu : u = 0 := Submodule.mem_bot _ |>.mp u.2 |> Subtype.ext
        subst hu; simp
    exact LinearMap.congr_fun hcomp d

noncomputable instance : GradedAlgebra p1Piece where

def p1Deg : P1Carrier →ₗ[ℝ] ℝ where
  toFun a := a.c1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit formal-dimension-`1` Kähler GPDA `H*(ℙ¹, ℝ) = ℝ[y]/(y²)`. -/
noncomputable def p1GPDA : GradedPoincareDualityAlgebra 1 where
  Carrier := P1Carrier
  piece := p1Piece
  connected := by
    constructor
    · ext a
      simp only [Submodule.mem_span_singleton]
      constructor
      · intro ha
        have ha' : a.c1 = 0 := ha
        refine ⟨a.c0, ?_⟩
        ext <;> simp [ha']
      · rintro ⟨r, rfl⟩
        change (r • (1 : P1Carrier)).c1 = 0
        simp
    · intro h10
      have h := congrArg P1Carrier.c0 h10
      norm_num at h
  vanish_gt k hk := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rfl
  deg := p1Deg
  deg_vanish k hk a ha := by
    match k with
    | 0 => exact ha
    | 1 => exact False.elim (hk rfl)
    | m + 2 =>
      have ha0 : a = 0 := ha
      simp [ha0, p1Deg]
  poincare_duality := by
    constructor
    · intro k hk a ha hpair
      match k with
      | 0 =>
        have ha1 : a.c1 = 0 := ha
        have h0 := hpair ⟨0, 1⟩ (rfl : (0 : ℝ) = 0)
        change a.c0 * 1 + a.c1 * 0 = 0 at h0
        ext
        · change a.c0 = 0; linarith
        · exact ha1
      | 1 =>
        have ha0 : a.c0 = 0 := ha
        have h0 := hpair ⟨1, 0⟩ (rfl : (0 : ℝ) = 0)
        change a.c0 * 0 + a.c1 * 1 = 0 at h0
        ext
        · exact ha0
        · change a.c1 = 0; linarith
    · intro k hk b hb hpair
      match k with
      | 0 =>
        have hb0 : b.c0 = 0 := hb
        have h0 := hpair ⟨1, 0⟩ (rfl : (0 : ℝ) = 0)
        change 1 * b.c1 + 0 * b.c0 = 0 at h0
        ext
        · exact hb0
        · change b.c1 = 0; linarith
      | 1 =>
        have hb1 : b.c1 = 0 := hb
        have h0 := hpair ⟨0, 1⟩ (rfl : (0 : ℝ) = 0)
        change 0 * b.c1 + 1 * b.c0 = 0 at h0
        ext
        · change b.c0 = 0; linarith
        · exact hb1

def p1Gen : p1GPDA.piece 1 := ⟨⟨0, 1⟩, (rfl : (0 : ℝ) = 0)⟩

def p1Cone : Set (p1GPDA.piece 1) :=
  {L : p1GPDA.piece 1 | 0 < L.1.c1}

theorem p1Gen_mem_p1Cone : p1Gen ∈ p1Cone := by
  change (0 : ℝ) < 1
  norm_num

theorem p1Gen_deg_pos : 0 < p1GPDA.deg ((p1Gen : p1GPDA.Carrier) ^ 1) := by
  rw [pow_one]
  change (0 : ℝ) < 1
  norm_num

theorem isOpenConvexCone_p1Cone : IsOpenConvexCone p1Cone := by
  let _ : TopologicalSpace (p1GPDA.piece 1) := moduleTopology ℝ (p1GPDA.piece 1)
  have _ : IsModuleTopology ℝ (p1GPDA.piece 1) := ⟨rfl⟩
  let φ : p1GPDA.piece 1 →ₗ[ℝ] ℝ :=
    { toFun := fun L => L.1.c1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcont : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  refine ⟨isOpen_Ioi.preimage hcont, ?_, ⟨p1Gen, p1Gen_mem_p1Cone⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).1.c1
    have hx' : 0 < x.1.c1 := hx
    have hy' : 0 < y.1.c1 := hy
    change 0 < a * x.1.c1 + b * y.1.c1
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; linarith
    · have h1 : 0 < a * x.1.c1 := mul_pos ha' hx'
      have h2 : 0 ≤ b * y.1.c1 := mul_nonneg hb (le_of_lt hy')
      linarith
  · intro c hc v hv
    exact mul_pos hc hv

theorem satisfiesKahlerPackage_p1GPDA : SatisfiesKahlerPackage p1GPDA p1Cone := by
  constructor
  · intro k hk L hL
    have hk0 : k = 0 := by omega
    subst hk0
    have hL0 : L.1.c0 = 0 := L.2
    have hL1 : 0 < L.1.c1 := hL
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simpa using SetLike.mul_mem_graded L.2 hx
    · intro x hx hmul
      have hx1 : x.c1 = 0 := hx
      have hc1 : (L.1 * x).c1 = 0 := by
        rw [Nat.sub_zero, pow_one] at hmul
        exact congrArg P1Carrier.c1 hmul
      change L.1.c0 * x.c1 + L.1.c1 * x.c0 = 0 at hc1
      rw [hL0, hx1, zero_mul, zero_add] at hc1
      have hx0 : x.c0 = 0 := (mul_eq_zero.mp hc1).resolve_left (ne_of_gt hL1)
      apply P1Carrier.ext
      · exact hx0
      · exact hx1
    · intro y hy
      have hy0 : y.c0 = 0 := hy
      refine ⟨⟨y.c1 / L.1.c1, 0⟩, (rfl : (0 : ℝ) = 0), ?_⟩
      rw [Nat.sub_zero, pow_one]
      apply P1Carrier.ext
      · change L.1.c0 * (y.c1 / L.1.c1) = y.c0
        rw [hL0, hy0, zero_mul]
      · change L.1.c0 * 0 + L.1.c1 * (y.c1 / L.1.c1) = y.c1
        rw [hL0, zero_mul, zero_add]
        exact mul_div_cancel₀ y.c1 (ne_of_gt hL1)
  · intro k hk L hL z hz hzne _
    have hk0 : k = 0 := by omega
    subst hk0
    let Lv : P1Carrier := L.1
    let zv : P1Carrier := z
    have hL0 : Lv.c0 = 0 := L.2
    have hL1 : 0 < Lv.c1 := hL
    have hz1 : zv.c1 = 0 := hz
    have hz0 : zv.c0 ≠ 0 := by
      intro h0
      apply hzne
      apply P1Carrier.ext
      · exact h0
      · exact hz1
    have hval : p1GPDA.deg ((L : p1GPDA.Carrier) ^ (1 - 2 * 0) * z * z) =
        Lv.c1 * (zv.c0 * zv.c0) := by
      rw [Nat.sub_zero, pow_one]
      change ((Lv * zv) * zv).c1 = Lv.c1 * (zv.c0 * zv.c0)
      simp only [P1Carrier.mul_c0, P1Carrier.mul_c1, hL0, hz1]
      ring
    rw [pow_zero, one_mul, hval]
    exact mul_pos hL1 (mul_self_pos.mpr hz0)

/-- Degree-`1` vector space `V_h = ℝ × Mat_{h×h}(ℝ) × ℝ^h` of `symMatrixGPDA h`. -/
abbrev SymV (h : ℕ) : Type :=
  ℝ × Matrix (Fin h) (Fin h) ℝ × (Fin h → ℝ)

def symMatDot {h : ℕ} (X₁ X₂ : Matrix (Fin h) (Fin h) ℝ) : ℝ :=
  ∑ i : Fin h, ∑ j : Fin h, X₁ i j * X₂ i j

def symVecDot {h : ℕ} (u₁ u₂ : Fin h → ℝ) : ℝ :=
  ∑ i : Fin h, u₁ i * u₂ i

def symPerpDot {h : ℕ} (v₁ v₂ : SymV h) : ℝ :=
  symMatDot v₁.2.1 v₂.2.1 + symVecDot v₁.2.2 v₂.2.2

def symPerpNormSq {h : ℕ} (v : SymV h) : ℝ :=
  symPerpDot v v

def symDot {h : ℕ} (v₁ v₂ : SymV h) : ℝ :=
  v₁.1 * v₂.1 + symPerpDot v₁ v₂

theorem symPerpDot_comm {h : ℕ} (v₁ v₂ : SymV h) :
    symPerpDot v₁ v₂ = symPerpDot v₂ v₁ := by
  unfold symPerpDot symMatDot symVecDot
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem symDot_comm {h : ℕ} (v₁ v₂ : SymV h) :
    symDot v₁ v₂ = symDot v₂ v₁ := by
  unfold symDot
  rw [mul_comm v₁.1 v₂.1, symPerpDot_comm]

theorem symDot_add_left {h : ℕ} (v₁ v₂ w : SymV h) :
    symDot (v₁ + v₂) w = symDot v₁ w + symDot v₂ w := by
  unfold symDot symPerpDot symMatDot symVecDot
  have h1 : (∑ i : Fin h, ∑ j : Fin h, (v₁.2.1 i j + v₂.2.1 i j) * w.2.1 i j) =
      (∑ i : Fin h, ∑ j : Fin h, v₁.2.1 i j * w.2.1 i j) +
      (∑ i : Fin h, ∑ j : Fin h, v₂.2.1 i j * w.2.1 i j) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have h2 : (∑ i : Fin h, (v₁.2.2 i + v₂.2.2 i) * w.2.2 i) =
      (∑ i : Fin h, v₁.2.2 i * w.2.2 i) + (∑ i : Fin h, v₂.2.2 i * w.2.2 i) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  change (v₁.1 + v₂.1) * w.1 +
    ((∑ i : Fin h, ∑ j : Fin h, (v₁.2.1 i j + v₂.2.1 i j) * w.2.1 i j) +
     (∑ i : Fin h, (v₁.2.2 i + v₂.2.2 i) * w.2.2 i)) = _
  rw [h1, h2]
  ring

theorem symDot_add_right {h : ℕ} (v w₁ w₂ : SymV h) :
    symDot v (w₁ + w₂) = symDot v w₁ + symDot v w₂ := by
  rw [symDot_comm, symDot_add_left, symDot_comm w₁ v, symDot_comm w₂ v]

theorem symDot_smul_left {h : ℕ} (r : ℝ) (v w : SymV h) :
    symDot (r • v) w = r * symDot v w := by
  unfold symDot symPerpDot symMatDot symVecDot
  have h1 : (∑ i : Fin h, ∑ j : Fin h, (r * v.2.1 i j) * w.2.1 i j) =
      r * ∑ i : Fin h, ∑ j : Fin h, v.2.1 i j * w.2.1 i j := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have h2 : (∑ i : Fin h, (r * v.2.2 i) * w.2.2 i) =
      r * ∑ i : Fin h, v.2.2 i * w.2.2 i := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  change (r * v.1) * w.1 +
    ((∑ i : Fin h, ∑ j : Fin h, (r * v.2.1 i j) * w.2.1 i j) +
     (∑ i : Fin h, (r * v.2.2 i) * w.2.2 i)) = _
  rw [h1, h2]
  ring

theorem symDot_smul_right {h : ℕ} (r : ℝ) (v w : SymV h) :
    symDot v (r • w) = r * symDot v w := by
  rw [symDot_comm, symDot_smul_left, symDot_comm]

theorem symDot_zero_left {h : ℕ} (w : SymV h) : symDot 0 w = 0 := by
  simpa using symDot_smul_left (0 : ℝ) 0 w

theorem symDot_zero_right {h : ℕ} (v : SymV h) : symDot v 0 = 0 := by
  rw [symDot_comm, symDot_zero_left]

theorem symPerpNormSq_nonneg {h : ℕ} (v : SymV h) : 0 ≤ symPerpNormSq v := by
  unfold symPerpNormSq symPerpDot symMatDot symVecDot
  refine add_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

theorem symPerpNormSq_eq_zero_iff {h : ℕ} (v : SymV h) :
    symPerpNormSq v = 0 ↔ v.2.1 = 0 ∧ v.2.2 = 0 := by
  constructor
  · intro h0
    unfold symPerpNormSq symPerpDot symMatDot symVecDot at h0
    have hm_nn : 0 ≤ ∑ i : Fin h, ∑ j : Fin h, v.2.1 i j * v.2.1 i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hv_nn : 0 ≤ ∑ i : Fin h, v.2.2 i * v.2.2 i :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hm0 : (∑ i : Fin h, ∑ j : Fin h, v.2.1 i j * v.2.1 i j) = 0 := by linarith
    have hv0 : (∑ i : Fin h, v.2.2 i * v.2.2 i) = 0 := by linarith
    constructor
    · ext i j
      have hi : (∑ k : Fin h, v.2.1 i k * v.2.1 i k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => mul_self_nonneg _).mp hm0 i (Finset.mem_univ i)
      have hj : v.2.1 i j * v.2.1 i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _).mp hi j (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hj
    · ext i
      have hi : v.2.2 i * v.2.2 i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).mp hv0 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
  · rintro ⟨hX, hu⟩
    unfold symPerpNormSq symPerpDot symMatDot symVecDot
    simp [hX, hu]

theorem symDot_self_eq_zero_iff {h : ℕ} (v : SymV h) :
    symDot v v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    unfold symDot at h0
    have ht_nn : 0 ≤ v.1 * v.1 := mul_self_nonneg v.1
    have hp_nn : 0 ≤ symPerpDot v v := symPerpNormSq_nonneg v
    have ht0 : v.1 = 0 := mul_self_eq_zero.mp (by linarith)
    have hp0 : symPerpNormSq v = 0 := by unfold symPerpNormSq; linarith
    rcases (symPerpNormSq_eq_zero_iff v).mp hp0 with ⟨hX, hu⟩
    rcases v with ⟨t, X, u⟩
    dsimp at ht0 hX hu
    subst ht0 hX hu
    rfl
  · rintro rfl
    exact symDot_zero_left 0

theorem finset_sum_mul_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have hquad : ∀ x : ℝ,
      0 ≤ (∑ i ∈ s, f i ^ 2) - 2 * x * (∑ i ∈ s, f i * g i) + x ^ 2 * (∑ i ∈ s, g i ^ 2) := by
    intro x
    have hsum : (∑ i ∈ s, (f i - x * g i) ^ 2) =
        (∑ i ∈ s, f i ^ 2) - 2 * x * (∑ i ∈ s, f i * g i) + x ^ 2 * (∑ i ∈ s, g i ^ 2) := by
      have hpt : ∀ i : ι, (f i - x * g i) ^ 2 =
          f i ^ 2 - (2 * x) * (f i * g i) + x ^ 2 * g i ^ 2 := fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hsum]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hg_nn : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
  · have hg_zero : ∀ i ∈ s, g i = 0 := by
      intro i hi
      have hgi2 : g i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (g j)).mp hg0.symm i hi
      exact sq_eq_zero_iff.mp hgi2
    have hfg0 : (∑ i ∈ s, f i * g i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hg_zero i hi, mul_zero]
    rw [hfg0, ← hg0]
    norm_num
  · let G := ∑ i ∈ s, g i ^ 2
    let B := ∑ i ∈ s, f i * g i
    let F := ∑ i ∈ s, f i ^ 2
    have hq := hquad (B / G)
    change 0 ≤ F - 2 * (B / G) * B + (B / G) ^ 2 * G at hq
    have hmul : 0 ≤ G * (F - 2 * (B / G) * B + (B / G) ^ 2 * G) :=
      mul_nonneg (le_of_lt hg_pos) hq
    have hGne : G ≠ 0 := ne_of_gt hg_pos
    have hsimp : G * (F - 2 * (B / G) * B + (B / G) ^ 2 * G) = F * G - B ^ 2 := by
      field_simp [hGne]
      ring
    rw [hsimp] at hmul
    linarith

theorem symPerpDot_sq_le {h : ℕ} (v₁ v₂ : SymV h) :
    (symPerpDot v₁ v₂) ^ 2 ≤ symPerpNormSq v₁ * symPerpNormSq v₂ := by
  have hM : (symMatDot v₁.2.1 v₂.2.1) ^ 2 ≤
      symMatDot v₁.2.1 v₁.2.1 * symMatDot v₂.2.1 v₂.2.1 := by
    let s : Finset (Fin h × Fin h) := Finset.univ
    have h1 := finset_sum_mul_sq_le s
      (fun p => v₁.2.1 p.1 p.2) (fun p => v₂.2.1 p.1 p.2)
    have hpair : ∀ (A B : Matrix (Fin h) (Fin h) ℝ),
        (∑ p ∈ s, A p.1 p.2 * B p.1 p.2) = symMatDot A B := by
      intro A B
      exact Fintype.sum_prod_type fun p : Fin h × Fin h => A p.1 p.2 * B p.1 p.2
    have hsq1 : (∑ p ∈ s, (v₁.2.1 p.1 p.2) ^ 2) = symMatDot v₁.2.1 v₁.2.1 := by
      simp_rw [sq]; exact hpair _ _
    have hsq2 : (∑ p ∈ s, (v₂.2.1 p.1 p.2) ^ 2) = symMatDot v₂.2.1 v₂.2.1 := by
      simp_rw [sq]; exact hpair _ _
    rwa [hpair, hsq1, hsq2] at h1
  have hU : (symVecDot v₁.2.2 v₂.2.2) ^ 2 ≤
      symVecDot v₁.2.2 v₁.2.2 * symVecDot v₂.2.2 v₂.2.2 := by
    have h1 := finset_sum_mul_sq_le (Finset.univ : Finset (Fin h)) v₁.2.2 v₂.2.2
    simpa [symVecDot, sq] using h1
  let a₁ := symMatDot v₁.2.1 v₁.2.1
  let b₁ := symVecDot v₁.2.2 v₁.2.2
  let a₂ := symMatDot v₂.2.1 v₂.2.1
  let b₂ := symVecDot v₂.2.2 v₂.2.2
  let m := symMatDot v₁.2.1 v₂.2.1
  let u := symVecDot v₁.2.2 v₂.2.2
  change (m + u) ^ 2 ≤ (a₁ + b₁) * (a₂ + b₂)
  have ha₁ : 0 ≤ a₁ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hb₁ : 0 ≤ b₁ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have ha₂ : 0 ≤ a₂ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hb₂ : 0 ≤ b₂ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hcross : (m * u) ^ 2 ≤ (a₁ * b₂) * (b₁ * a₂) := by
    have hm_nn : 0 ≤ m ^ 2 := sq_nonneg m
    have hu_nn : 0 ≤ u ^ 2 := sq_nonneg u
    calc
      (m * u) ^ 2 = m ^ 2 * u ^ 2 := by ring
      _ ≤ (a₁ * a₂) * (b₁ * b₂) := mul_le_mul hM hU hu_nn (mul_nonneg ha₁ ha₂)
      _ = (a₁ * b₂) * (b₁ * a₂) := by ring
  have h2mu : 2 * (m * u) ≤ a₁ * b₂ + b₁ * a₂ := by
    have hdiff_sq : 0 ≤ (a₁ * b₂ - b₁ * a₂) ^ 2 := sq_nonneg _
    have hsum_sq : (2 * (m * u)) ^ 2 ≤ (a₁ * b₂ + b₁ * a₂) ^ 2 := by nlinarith
    have hrhs_nn : 0 ≤ a₁ * b₂ + b₁ * a₂ := add_nonneg (mul_nonneg ha₁ hb₂) (mul_nonneg hb₁ ha₂)
    nlinarith [sq_nonneg (2 * (m * u) - (a₁ * b₂ + b₁ * a₂)),
      sq_nonneg (2 * (m * u) + (a₁ * b₂ + b₁ * a₂))]
  nlinarith
/-- Trilinear coupling term `Ψ_h(v₁, v₂, v₃)` on `SymV h`. -/
noncomputable def symPsi {h : ℕ} (v₁ v₂ v₃ : SymV h) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin h, ∑ j : Fin h,
    (v₁.2.1 i j * (v₂.2.2 i * v₃.2.2 j + v₃.2.2 i * v₂.2.2 j) +
     v₂.2.1 i j * (v₃.2.2 i * v₁.2.2 j + v₁.2.2 i * v₃.2.2 j) +
     v₃.2.1 i j * (v₁.2.2 i * v₂.2.2 j + v₂.2.2 i * v₁.2.2 j))

/-- `S₃`-symmetric cubic form `Φ_h(v₁, v₂, v₃)` defining `symMatrixGPDA h`. -/
noncomputable def symPhi {h : ℕ} (v₁ v₂ v₃ : SymV h) : ℝ :=
  v₁.1 * v₂.1 * v₃.1 - v₁.1 * symPerpDot v₂ v₃ - v₂.1 * symPerpDot v₃ v₁ -
    v₃.1 * symPerpDot v₁ v₂ + symPsi v₁ v₂ v₃

theorem symPsi_comm_12 {h : ℕ} (v₁ v₂ v₃ : SymV h) :
    symPsi v₁ v₂ v₃ = symPsi v₂ v₁ v₃ := by
  unfold symPsi
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem symPsi_cyclic {h : ℕ} (v₁ v₂ v₃ : SymV h) :
    symPsi v₁ v₂ v₃ = symPsi v₂ v₃ v₁ := by
  unfold symPsi
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem symPhi_comm_12 {h : ℕ} (v₁ v₂ v₃ : SymV h) :
    symPhi v₁ v₂ v₃ = symPhi v₂ v₁ v₃ := by
  unfold symPhi
  rw [symPsi_comm_12 v₁ v₂ v₃, symPerpDot_comm v₂ v₃, symPerpDot_comm v₃ v₁,
    symPerpDot_comm v₁ v₂]
  ring

theorem symPhi_cyclic {h : ℕ} (v₁ v₂ v₃ : SymV h) :
    symPhi v₁ v₂ v₃ = symPhi v₂ v₃ v₁ := by
  unfold symPhi
  rw [symPsi_cyclic v₁ v₂ v₃]
  ring

/-- Degree-`1 × 1 → 2` multiplication `μ_h : SymV h → SymV h → SymV h` characterized by
`symDot (symMu v₁ v₂) v₃ = symPhi v₁ v₂ v₃`. -/
noncomputable def symMu {h : ℕ} (v₁ v₂ : SymV h) : SymV h :=
  (v₁.1 * v₂.1 - symPerpDot v₁ v₂,
   Matrix.of (fun i j =>
     -v₁.1 * v₂.2.1 i j - v₂.1 * v₁.2.1 i j +
     (1 / 2 : ℝ) * (v₁.2.2 i * v₂.2.2 j + v₂.2.2 i * v₁.2.2 j)),
   fun i =>
     -v₁.1 * v₂.2.2 i - v₂.1 * v₁.2.2 i +
     (1 / 2 : ℝ) * ∑ j : Fin h,
       ((v₁.2.1 i j + v₁.2.1 j i) * v₂.2.2 j + (v₂.2.1 i j + v₂.2.1 j i) * v₁.2.2 j))

theorem symMu_comm {h : ℕ} (v₁ v₂ : SymV h) :
    symMu v₁ v₂ = symMu v₂ v₁ := by
  unfold symMu
  rw [symPerpDot_comm v₁ v₂]
  ext
  · ring
  · simp only [Matrix.of_apply]; ring
  · next i =>
    dsimp
    have hsum : (∑ j : Fin h,
        ((v₁.2.1 i j + v₁.2.1 j i) * v₂.2.2 j + (v₂.2.1 i j + v₂.2.1 j i) * v₁.2.2 j)) =
        (∑ j : Fin h,
        ((v₂.2.1 i j + v₂.2.1 j i) * v₁.2.2 j + (v₁.2.1 i j + v₁.2.1 j i) * v₂.2.2 j)) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring

theorem symDot_symMu {h : ℕ} (v₁ v₂ v₃ : SymV h) :
    symDot (symMu v₁ v₂) v₃ = symPhi v₁ v₂ v₃ := by
  unfold symDot symMu symPhi symPsi symPerpDot symMatDot symVecDot
  dsimp
  have hM : (∑ i : Fin h, ∑ j : Fin h,
      (-v₁.1 * v₂.2.1 i j - v₂.1 * v₁.2.1 i j +
        1 / 2 * (v₁.2.2 i * v₂.2.2 j + v₂.2.2 i * v₁.2.2 j)) * v₃.2.1 i j) =
      -v₁.1 * (∑ i : Fin h, ∑ j : Fin h, v₂.2.1 i j * v₃.2.1 i j) -
      v₂.1 * (∑ i : Fin h, ∑ j : Fin h, v₁.2.1 i j * v₃.2.1 i j) +
      (1 / 2 : ℝ) * ∑ i : Fin h, ∑ j : Fin h,
        v₃.2.1 i j * (v₁.2.2 i * v₂.2.2 j + v₂.2.2 i * v₁.2.2 j) := by
    have hpt : ∀ i j : Fin h,
        (-v₁.1 * v₂.2.1 i j - v₂.1 * v₁.2.1 i j +
          1 / 2 * (v₁.2.2 i * v₂.2.2 j + v₂.2.2 i * v₁.2.2 j)) * v₃.2.1 i j =
        ((-v₁.1) * (v₂.2.1 i j * v₃.2.1 i j) + (-v₂.1) * (v₁.2.1 i j * v₃.2.1 i j)) +
        (1 / 2 : ℝ) * (v₃.2.1 i j * (v₁.2.2 i * v₂.2.2 j + v₂.2.2 i * v₁.2.2 j)) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hU : (∑ i : Fin h,
      (-v₁.1 * v₂.2.2 i - v₂.1 * v₁.2.2 i +
        1 / 2 * ∑ j : Fin h,
          ((v₁.2.1 i j + v₁.2.1 j i) * v₂.2.2 j +
           (v₂.2.1 i j + v₂.2.1 j i) * v₁.2.2 j)) * v₃.2.2 i) =
      -v₁.1 * (∑ i : Fin h, v₂.2.2 i * v₃.2.2 i) -
      v₂.1 * (∑ i : Fin h, v₁.2.2 i * v₃.2.2 i) +
      (1 / 2 : ℝ) * ∑ i : Fin h, ∑ j : Fin h,
        (v₁.2.1 i j * (v₂.2.2 i * v₃.2.2 j + v₃.2.2 i * v₂.2.2 j) +
         v₂.2.1 i j * (v₃.2.2 i * v₁.2.2 j + v₁.2.2 i * v₃.2.2 j)) := by
    have hpt : ∀ i : Fin h,
        (-v₁.1 * v₂.2.2 i - v₂.1 * v₁.2.2 i +
          1 / 2 * ∑ j : Fin h,
            ((v₁.2.1 i j + v₁.2.1 j i) * v₂.2.2 j +
             (v₂.2.1 i j + v₂.2.1 j i) * v₁.2.2 j)) * v₃.2.2 i =
        ((-v₁.1) * (v₂.2.2 i * v₃.2.2 i) + (-v₂.1) * (v₁.2.2 i * v₃.2.2 i)) +
        (1 / 2 : ℝ) * ∑ j : Fin h,
          (((v₁.2.1 i j * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 i j * (v₁.2.2 j * v₃.2.2 i))) +
           ((v₁.2.1 j i * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 j i * (v₁.2.2 j * v₃.2.2 i)))) := by
      intro i
      rw [add_mul, mul_assoc, Finset.sum_mul]
      have hinner : (∑ j : Fin h,
          ((v₁.2.1 i j + v₁.2.1 j i) * v₂.2.2 j +
           (v₂.2.1 i j + v₂.2.1 j i) * v₁.2.2 j) * v₃.2.2 i) =
          ∑ j : Fin h,
            ((v₁.2.1 i j * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 i j * (v₁.2.2 j * v₃.2.2 i)) +
             (v₁.2.1 j i * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 j i * (v₁.2.2 j * v₃.2.2 i))) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hinner]
      rw [Finset.sum_add_distrib]
      ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsplit_ij :
        (∑ i : Fin h, ∑ j : Fin h,
          ((v₁.2.1 i j * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 i j * (v₁.2.2 j * v₃.2.2 i)) +
           (v₁.2.1 j i * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 j i * (v₁.2.2 j * v₃.2.2 i)))) =
        (∑ i : Fin h, ∑ j : Fin h,
          (v₁.2.1 i j * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 i j * (v₁.2.2 j * v₃.2.2 i))) +
        (∑ i : Fin h, ∑ j : Fin h,
          (v₁.2.1 j i * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 j i * (v₁.2.2 j * v₃.2.2 i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
    rw [hsplit_ij]
    have hswap : (∑ i : Fin h, ∑ j : Fin h,
        (v₁.2.1 j i * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 j i * (v₁.2.2 j * v₃.2.2 i))) =
        ∑ i : Fin h, ∑ j : Fin h,
        (v₁.2.1 i j * (v₂.2.2 i * v₃.2.2 j) + v₂.2.1 i j * (v₁.2.2 i * v₃.2.2 j)) :=
      Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    have hmerge : (∑ i : Fin h,
        ((∑ j : Fin h, (v₁.2.1 i j * (v₂.2.2 j * v₃.2.2 i) + v₂.2.1 i j * (v₁.2.2 j * v₃.2.2 i))) +
         (∑ j : Fin h, (v₁.2.1 i j * (v₂.2.2 i * v₃.2.2 j) + v₂.2.1 i j * (v₁.2.2 i * v₃.2.2 j))))) =
        ∑ i : Fin h, ∑ j : Fin h,
          (v₁.2.1 i j * (v₂.2.2 i * v₃.2.2 j + v₃.2.2 i * v₂.2.2 j) +
           v₂.2.1 i j * (v₃.2.2 i * v₁.2.2 j + v₁.2.2 i * v₃.2.2 j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmerge]
    ring
  rw [hM, hU]
  have hpsi_split :
      (∑ i : Fin h, ∑ j : Fin h,
        v₃.2.1 i j * (v₁.2.2 i * v₂.2.2 j + v₂.2.2 i * v₁.2.2 j)) +
      (∑ i : Fin h, ∑ j : Fin h,
        (v₁.2.1 i j * (v₂.2.2 i * v₃.2.2 j + v₃.2.2 i * v₂.2.2 j) +
         v₂.2.1 i j * (v₃.2.2 i * v₁.2.2 j + v₁.2.2 i * v₃.2.2 j))) =
      ∑ i : Fin h, ∑ j : Fin h,
        (v₁.2.1 i j * (v₂.2.2 i * v₃.2.2 j + v₃.2.2 i * v₂.2.2 j) +
         v₂.2.1 i j * (v₃.2.2 i * v₁.2.2 j + v₁.2.2 i * v₃.2.2 j) +
         v₃.2.1 i j * (v₁.2.2 i * v₂.2.2 j + v₂.2.2 i * v₁.2.2 j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hperp31 :
      (∑ i : Fin h, ∑ j : Fin h, v₃.2.1 i j * v₁.2.1 i j) +
      (∑ i : Fin h, v₃.2.2 i * v₁.2.2 i) =
      (∑ i : Fin h, ∑ j : Fin h, v₁.2.1 i j * v₃.2.1 i j) +
      (∑ i : Fin h, v₁.2.2 i * v₃.2.2 i) :=
    symPerpDot_comm v₃ v₁
  rw [← hpsi_split, hperp31]
  ring

theorem symPhi_add_left {h : ℕ} (v₁ v₂ w z : SymV h) :
    symPhi (v₁ + v₂) w z = symPhi v₁ w z + symPhi v₂ w z := by
  rw [symPhi_cyclic (v₁ + v₂) w z, symPhi_cyclic v₁ w z, symPhi_cyclic v₂ w z,
    ← symDot_symMu, ← symDot_symMu, ← symDot_symMu, symDot_add_right]

theorem symPhi_smul_left {h : ℕ} (r : ℝ) (v w z : SymV h) :
    symPhi (r • v) w z = r * symPhi v w z := by
  rw [symPhi_cyclic (r • v) w z, symPhi_cyclic v w z,
    ← symDot_symMu, ← symDot_symMu, symDot_smul_right]

theorem symMu_add_left {h : ℕ} (v₁ v₂ w : SymV h) :
    symMu (v₁ + v₂) w = symMu v₁ w + symMu v₂ w := by
  suffices h0 : symDot (symMu (v₁ + v₂) w - (symMu v₁ w + symMu v₂ w))
      (symMu (v₁ + v₂) w - (symMu v₁ w + symMu v₂ w)) = 0 by
    exact sub_eq_zero.mp ((symDot_self_eq_zero_iff _).mp h0)
  have hall : ∀ z : SymV h, symDot (symMu (v₁ + v₂) w - (symMu v₁ w + symMu v₂ w)) z = 0 := by
    intro z
    have hsub : symMu (v₁ + v₂) w - (symMu v₁ w + symMu v₂ w) =
        symMu (v₁ + v₂) w + (-1 : ℝ) • (symMu v₁ w + symMu v₂ w) := by module
    rw [hsub, symDot_add_left, symDot_smul_left, symDot_add_left,
      symDot_symMu, symDot_symMu, symDot_symMu, symPhi_add_left]
    ring
  exact hall _

theorem symMu_add_right {h : ℕ} (v w₁ w₂ : SymV h) :
    symMu v (w₁ + w₂) = symMu v w₁ + symMu v w₂ := by
  rw [symMu_comm, symMu_add_left, symMu_comm w₁ v, symMu_comm w₂ v]

theorem symMu_smul_left {h : ℕ} (r : ℝ) (v w : SymV h) :
    symMu (r • v) w = r • symMu v w := by
  suffices h0 : symDot (symMu (r • v) w - r • symMu v w)
      (symMu (r • v) w - r • symMu v w) = 0 by
    exact sub_eq_zero.mp ((symDot_self_eq_zero_iff _).mp h0)
  have hall : ∀ z : SymV h, symDot (symMu (r • v) w - r • symMu v w) z = 0 := by
    intro z
    have hsub : symMu (r • v) w - r • symMu v w =
        symMu (r • v) w + (-1 : ℝ) • (r • symMu v w) := by module
    rw [hsub, symDot_add_left, symDot_smul_left, symDot_smul_left,
      symDot_symMu, symDot_symMu, symPhi_smul_left]
    ring
  exact hall _

theorem symMu_smul_right {h : ℕ} (r : ℝ) (v w : SymV h) :
    symMu v (r • w) = r • symMu v w := by
  rw [symMu_comm, symMu_smul_left, symMu_comm]

theorem symMu_zero_left {h : ℕ} (w : SymV h) : symMu 0 w = 0 := by
  simpa using symMu_smul_left (0 : ℝ) 0 w

theorem symMu_zero_right {h : ℕ} (v : SymV h) : symMu v 0 = 0 := by
  rw [symMu_comm, symMu_zero_left]
/-- Carrier `ℝ ⊕ V_h ⊕ V_h ⊕ ℝ` of the formal-dimension-`3` cubic GPDA `symMatrixGPDA h`. -/
@[ext]
structure SymCarrier (h : ℕ) where
  c0 : ℝ
  c1 : SymV h
  c2 : SymV h
  c3 : ℝ

instance (h : ℕ) : Zero (SymCarrier h) := ⟨⟨0, 0, 0, 0⟩⟩
instance (h : ℕ) : One (SymCarrier h) := ⟨⟨1, 0, 0, 0⟩⟩
instance (h : ℕ) : Add (SymCarrier h) :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance (h : ℕ) : Neg (SymCarrier h) :=
  ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
instance (h : ℕ) : Sub (SymCarrier h) :=
  ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩
noncomputable instance (h : ℕ) : Mul (SymCarrier h) :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0,
     a.c0 • b.c1 + b.c0 • a.c1,
     a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1,
     a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1⟩⟩
instance (h : ℕ) : SMul ℝ (SymCarrier h) :=
  ⟨fun r a => ⟨r * a.c0, r • a.c1, r • a.c2, r * a.c3⟩⟩

noncomputable instance (h : ℕ) : CommRing (SymCarrier h) where
  add_assoc a b c := by apply SymCarrier.ext <;> exact add_assoc _ _ _
  zero_add a := by apply SymCarrier.ext <;> exact zero_add _
  add_zero a := by apply SymCarrier.ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply SymCarrier.ext <;> exact neg_add_cancel _
  add_comm a b := by apply SymCarrier.ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by apply SymCarrier.ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    apply SymCarrier.ext
    · exact mul_assoc a.c0 b.c0 c.c0
    · change (a.c0 * b.c0) • c.c1 + c.c0 • (a.c0 • b.c1 + b.c0 • a.c1) =
        a.c0 • (b.c0 • c.c1 + c.c0 • b.c1) + (b.c0 * c.c0) • a.c1
      module
    · change (a.c0 * b.c0) • c.c2 + c.c0 • (a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1) +
          symMu (a.c0 • b.c1 + b.c0 • a.c1) c.c1 =
        a.c0 • (b.c0 • c.c2 + c.c0 • b.c2 + symMu b.c1 c.c1) + (b.c0 * c.c0) • a.c2 +
          symMu a.c1 (b.c0 • c.c1 + c.c0 • b.c1)
      rw [symMu_add_left, symMu_add_right, symMu_smul_left, symMu_smul_left,
        symMu_smul_right, symMu_smul_right]
      module
    · change (a.c0 * b.c0) * c.c3 +
          c.c0 * (a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1) +
          symDot (a.c0 • b.c1 + b.c0 • a.c1) c.c2 +
          symDot (a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1) c.c1 =
        a.c0 * (b.c0 * c.c3 + c.c0 * b.c3 + symDot b.c1 c.c2 + symDot b.c2 c.c1) +
          (b.c0 * c.c0) * a.c3 +
          symDot a.c1 (b.c0 • c.c2 + c.c0 • b.c2 + symMu b.c1 c.c1) +
          symDot a.c2 (b.c0 • c.c1 + c.c0 • b.c1)
      simp only [symDot_add_left, symDot_add_right, symDot_smul_left, symDot_smul_right,
        symDot_symMu]
      have hphi : symPhi b.c1 c.c1 a.c1 = symPhi a.c1 b.c1 c.c1 :=
        (symPhi_cyclic a.c1 b.c1 c.c1).symm
      rw [symDot_comm a.c1 (symMu b.c1 c.c1), symDot_symMu, hphi]
      ring
  one_mul a := by
    apply SymCarrier.ext
    · exact one_mul a.c0
    · change (1 : ℝ) • a.c1 + a.c0 • (0 : SymV h) = a.c1; simp
    · change (1 : ℝ) • a.c2 + a.c0 • (0 : SymV h) + symMu 0 a.c1 = a.c2
      simp [symMu_zero_left]
    · change 1 * a.c3 + a.c0 * 0 + symDot 0 a.c2 + symDot 0 a.c1 = a.c3
      simp [symDot_zero_left]
  mul_one a := by
    apply SymCarrier.ext
    · exact mul_one a.c0
    · change a.c0 • (0 : SymV h) + (1 : ℝ) • a.c1 = a.c1; simp
    · change a.c0 • (0 : SymV h) + (1 : ℝ) • a.c2 + symMu a.c1 0 = a.c2
      simp [symMu_zero_right]
    · change a.c0 * 0 + 1 * a.c3 + symDot a.c1 0 + symDot a.c2 0 = a.c3
      simp [symDot_zero_right]
  zero_mul a := by
    apply SymCarrier.ext
    · exact zero_mul a.c0
    · change (0 : ℝ) • a.c1 + a.c0 • (0 : SymV h) = 0; simp
    · change (0 : ℝ) • a.c2 + a.c0 • (0 : SymV h) + symMu 0 a.c1 = 0
      simp [symMu_zero_left]
    · change 0 * a.c3 + a.c0 * 0 + symDot 0 a.c2 + symDot 0 a.c1 = 0
      simp [symDot_zero_left]
  mul_zero a := by
    apply SymCarrier.ext
    · exact mul_zero a.c0
    · change a.c0 • (0 : SymV h) + (0 : ℝ) • a.c1 = 0; simp
    · change a.c0 • (0 : SymV h) + (0 : ℝ) • a.c2 + symMu a.c1 0 = 0
      simp [symMu_zero_right]
    · change a.c0 * 0 + 0 * a.c3 + symDot a.c1 0 + symDot a.c2 0 = 0
      simp [symDot_zero_right]
  left_distrib a b c := by
    apply SymCarrier.ext
    · exact mul_add a.c0 b.c0 c.c0
    · change a.c0 • (b.c1 + c.c1) + (b.c0 + c.c0) • a.c1 =
        (a.c0 • b.c1 + b.c0 • a.c1) + (a.c0 • c.c1 + c.c0 • a.c1)
      module
    · change a.c0 • (b.c2 + c.c2) + (b.c0 + c.c0) • a.c2 + symMu a.c1 (b.c1 + c.c1) =
        (a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1) +
        (a.c0 • c.c2 + c.c0 • a.c2 + symMu a.c1 c.c1)
      rw [symMu_add_right]
      module
    · change a.c0 * (b.c3 + c.c3) + (b.c0 + c.c0) * a.c3 +
          symDot a.c1 (b.c2 + c.c2) + symDot a.c2 (b.c1 + c.c1) =
        (a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1) +
        (a.c0 * c.c3 + c.c0 * a.c3 + symDot a.c1 c.c2 + symDot a.c2 c.c1)
      simp only [symDot_add_right]
      ring
  right_distrib a b c := by
    apply SymCarrier.ext
    · exact add_mul a.c0 b.c0 c.c0
    · change (a.c0 + b.c0) • c.c1 + c.c0 • (a.c1 + b.c1) =
        (a.c0 • c.c1 + c.c0 • a.c1) + (b.c0 • c.c1 + c.c0 • b.c1)
      module
    · change (a.c0 + b.c0) • c.c2 + c.c0 • (a.c2 + b.c2) + symMu (a.c1 + b.c1) c.c1 =
        (a.c0 • c.c2 + c.c0 • a.c2 + symMu a.c1 c.c1) +
        (b.c0 • c.c2 + c.c0 • b.c2 + symMu b.c1 c.c1)
      rw [symMu_add_left]
      module
    · change (a.c0 + b.c0) * c.c3 + c.c0 * (a.c3 + b.c3) +
          symDot (a.c1 + b.c1) c.c2 + symDot (a.c2 + b.c2) c.c1 =
        (a.c0 * c.c3 + c.c0 * a.c3 + symDot a.c1 c.c2 + symDot a.c2 c.c1) +
        (b.c0 * c.c3 + c.c0 * b.c3 + symDot b.c1 c.c2 + symDot b.c2 c.c1)
      simp only [symDot_add_left]
      ring
  mul_comm a b := by
    apply SymCarrier.ext
    · exact mul_comm a.c0 b.c0
    · change a.c0 • b.c1 + b.c0 • a.c1 = b.c0 • a.c1 + a.c0 • b.c1; abel
    · change a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1 =
        b.c0 • a.c2 + a.c0 • b.c2 + symMu b.c1 a.c1
      rw [symMu_comm a.c1 b.c1]; abel
    · change a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1 =
        b.c0 * a.c3 + a.c0 * b.c3 + symDot b.c1 a.c2 + symDot b.c2 a.c1
      rw [symDot_comm a.c1 b.c2, symDot_comm a.c2 b.c1]; ring

instance (h : ℕ) : Module ℝ (SymCarrier h) where
  one_smul a := by apply SymCarrier.ext <;> exact one_smul ℝ _
  mul_smul r s a := by apply SymCarrier.ext <;> exact mul_smul r s _
  smul_zero r := by apply SymCarrier.ext <;> exact smul_zero r
  smul_add r a b := by apply SymCarrier.ext <;> exact smul_add r _ _
  add_smul r s a := by apply SymCarrier.ext <;> exact add_smul r s _
  zero_smul a := by apply SymCarrier.ext <;> exact zero_smul ℝ _

noncomputable instance (h : ℕ) : Algebra ℝ (SymCarrier h) :=
  Algebra.ofModule
    (fun r a b => by
      apply SymCarrier.ext
      · exact mul_assoc r a.c0 b.c0
      · change (r * a.c0) • b.c1 + b.c0 • (r • a.c1) = r • (a.c0 • b.c1 + b.c0 • a.c1)
        module
      · change (r * a.c0) • b.c2 + b.c0 • (r • a.c2) + symMu (r • a.c1) b.c1 =
          r • (a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1)
        rw [symMu_smul_left]; module
      · change (r * a.c0) * b.c3 + b.c0 * (r * a.c3) + symDot (r • a.c1) b.c2 + symDot (r • a.c2) b.c1 =
          r * (a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1)
        simp only [symDot_smul_left]; ring)
    (fun r a b => by
      apply SymCarrier.ext
      · change a.c0 * (r * b.c0) = r * (a.c0 * b.c0); ring
      · change a.c0 • (r • b.c1) + (r * b.c0) • a.c1 = r • (a.c0 • b.c1 + b.c0 • a.c1)
        module
      · change a.c0 • (r • b.c2) + (r * b.c0) • a.c2 + symMu a.c1 (r • b.c1) =
          r • (a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1)
        rw [symMu_smul_right]; module
      · change a.c0 * (r * b.c3) + (r * b.c0) * a.c3 + symDot a.c1 (r • b.c2) + symDot a.c2 (r • b.c1) =
          r * (a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1)
        simp only [symDot_smul_right]; ring)

@[simp] theorem SymCarrier.zero_c0 {h : ℕ} : (0 : SymCarrier h).c0 = 0 := rfl
@[simp] theorem SymCarrier.zero_c1 {h : ℕ} : (0 : SymCarrier h).c1 = 0 := rfl
@[simp] theorem SymCarrier.zero_c2 {h : ℕ} : (0 : SymCarrier h).c2 = 0 := rfl
@[simp] theorem SymCarrier.zero_c3 {h : ℕ} : (0 : SymCarrier h).c3 = 0 := rfl
@[simp] theorem SymCarrier.one_c0 {h : ℕ} : (1 : SymCarrier h).c0 = 1 := rfl
@[simp] theorem SymCarrier.one_c1 {h : ℕ} : (1 : SymCarrier h).c1 = 0 := rfl
@[simp] theorem SymCarrier.one_c2 {h : ℕ} : (1 : SymCarrier h).c2 = 0 := rfl
@[simp] theorem SymCarrier.one_c3 {h : ℕ} : (1 : SymCarrier h).c3 = 0 := rfl
@[simp] theorem SymCarrier.add_c0 {h : ℕ} (a b : SymCarrier h) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem SymCarrier.add_c1 {h : ℕ} (a b : SymCarrier h) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem SymCarrier.add_c2 {h : ℕ} (a b : SymCarrier h) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem SymCarrier.add_c3 {h : ℕ} (a b : SymCarrier h) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] theorem SymCarrier.neg_c0 {h : ℕ} (a : SymCarrier h) : (-a).c0 = -a.c0 := rfl
@[simp] theorem SymCarrier.neg_c1 {h : ℕ} (a : SymCarrier h) : (-a).c1 = -a.c1 := rfl
@[simp] theorem SymCarrier.neg_c2 {h : ℕ} (a : SymCarrier h) : (-a).c2 = -a.c2 := rfl
@[simp] theorem SymCarrier.neg_c3 {h : ℕ} (a : SymCarrier h) : (-a).c3 = -a.c3 := rfl
@[simp] theorem SymCarrier.sub_c0 {h : ℕ} (a b : SymCarrier h) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem SymCarrier.sub_c1 {h : ℕ} (a b : SymCarrier h) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem SymCarrier.sub_c2 {h : ℕ} (a b : SymCarrier h) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem SymCarrier.sub_c3 {h : ℕ} (a b : SymCarrier h) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] theorem SymCarrier.mul_c0 {h : ℕ} (a b : SymCarrier h) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] theorem SymCarrier.mul_c1 {h : ℕ} (a b : SymCarrier h) :
    (a * b).c1 = a.c0 • b.c1 + b.c0 • a.c1 := rfl
@[simp] theorem SymCarrier.mul_c2 {h : ℕ} (a b : SymCarrier h) :
    (a * b).c2 = a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1 := rfl
@[simp] theorem SymCarrier.mul_c3 {h : ℕ} (a b : SymCarrier h) :
    (a * b).c3 = a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1 := rfl
@[simp] theorem SymCarrier.smul_c0 {h : ℕ} (r : ℝ) (a : SymCarrier h) :
    (r • a).c0 = r * a.c0 := rfl
@[simp] theorem SymCarrier.smul_c1 {h : ℕ} (r : ℝ) (a : SymCarrier h) :
    (r • a).c1 = r • a.c1 := rfl
@[simp] theorem SymCarrier.smul_c2 {h : ℕ} (r : ℝ) (a : SymCarrier h) :
    (r • a).c2 = r • a.c2 := rfl
@[simp] theorem SymCarrier.smul_c3 {h : ℕ} (r : ℝ) (a : SymCarrier h) :
    (r • a).c3 = r * a.c3 := rfl

noncomputable def symCarrierEquiv (h : ℕ) : SymCarrier h ≃ₗ[ℝ] ℝ × SymV h × SymV h × ℝ where
  toFun a := (a.c0, a.c1, a.c2, a.c3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv a := by ext <;> rfl
  right_inv p := by rcases p with ⟨p0, p1, p2, p3⟩; rfl

instance (h : ℕ) : FiniteDimensional ℝ (SymCarrier h) :=
  Module.Finite.equiv (symCarrierEquiv h).symm

noncomputable def symPiece (h : ℕ) : ℕ → Submodule ℝ (SymCarrier h)
  | 0 =>
    { carrier := {a | a.c1 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0}
      add_mem' {a b} ha hb :=
        ⟨by change a.c1 + b.c1 = 0; rw [ha.1, hb.1, add_zero],
         by change a.c2 + b.c2 = 0; rw [ha.2.1, hb.2.1, add_zero],
         by change a.c3 + b.c3 = 0; rw [ha.2.2, hb.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' r {a} ha :=
        ⟨by change r • a.c1 = 0; rw [ha.1, smul_zero],
         by change r • a.c2 = 0; rw [ha.2.1, smul_zero],
         by change r * a.c3 = 0; rw [ha.2.2, mul_zero]⟩ }
  | 1 =>
    { carrier := {a | a.c0 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0}
      add_mem' {a b} ha hb :=
        ⟨by change a.c0 + b.c0 = 0; rw [ha.1, hb.1, add_zero],
         by change a.c2 + b.c2 = 0; rw [ha.2.1, hb.2.1, add_zero],
         by change a.c3 + b.c3 = 0; rw [ha.2.2, hb.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' r {a} ha :=
        ⟨by change r * a.c0 = 0; rw [ha.1, mul_zero],
         by change r • a.c2 = 0; rw [ha.2.1, smul_zero],
         by change r * a.c3 = 0; rw [ha.2.2, mul_zero]⟩ }
  | 2 =>
    { carrier := {a | a.c0 = 0 ∧ a.c1 = 0 ∧ a.c3 = 0}
      add_mem' {a b} ha hb :=
        ⟨by change a.c0 + b.c0 = 0; rw [ha.1, hb.1, add_zero],
         by change a.c1 + b.c1 = 0; rw [ha.2.1, hb.2.1, add_zero],
         by change a.c3 + b.c3 = 0; rw [ha.2.2, hb.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' r {a} ha :=
        ⟨by change r * a.c0 = 0; rw [ha.1, mul_zero],
         by change r • a.c1 = 0; rw [ha.2.1, smul_zero],
         by change r * a.c3 = 0; rw [ha.2.2, mul_zero]⟩ }
  | 3 =>
    { carrier := {a | a.c0 = 0 ∧ a.c1 = 0 ∧ a.c2 = 0}
      add_mem' {a b} ha hb :=
        ⟨by change a.c0 + b.c0 = 0; rw [ha.1, hb.1, add_zero],
         by change a.c1 + b.c1 = 0; rw [ha.2.1, hb.2.1, add_zero],
         by change a.c2 + b.c2 = 0; rw [ha.2.2, hb.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' r {a} ha :=
        ⟨by change r * a.c0 = 0; rw [ha.1, mul_zero],
         by change r • a.c1 = 0; rw [ha.2.1, smul_zero],
         by change r • a.c2 = 0; rw [ha.2.2, smul_zero]⟩ }
  | _ + 4 => ⊥

theorem symZeroMem0 (h : ℕ) (x : ℝ) : ({ c0 := x, c1 := 0, c2 := 0, c3 := 0 } : SymCarrier h) ∈ symPiece h 0 :=
  ⟨rfl, rfl, rfl⟩

theorem symZeroMem1 (h : ℕ) (x : SymV h) : ({ c0 := 0, c1 := x, c2 := 0, c3 := 0 } : SymCarrier h) ∈ symPiece h 1 :=
  ⟨rfl, rfl, rfl⟩

theorem symZeroMem2 (h : ℕ) (x : SymV h) : ({ c0 := 0, c1 := 0, c2 := x, c3 := 0 } : SymCarrier h) ∈ symPiece h 2 :=
  ⟨rfl, rfl, rfl⟩

theorem symZeroMem3 (h : ℕ) (x : ℝ) : ({ c0 := 0, c1 := 0, c2 := 0, c3 := x } : SymCarrier h) ∈ symPiece h 3 :=
  ⟨rfl, rfl, rfl⟩

noncomputable def symDecomp (h : ℕ) : SymCarrier h →ₗ[ℝ] ⨁ k : ℕ, symPiece h k where
  toFun a :=
    DirectSum.lof ℝ ℕ (fun k => ↥(symPiece h k)) 0 ⟨⟨a.c0, 0, 0, 0⟩, symZeroMem0 h a.c0⟩ +
    DirectSum.lof ℝ ℕ (fun k => ↥(symPiece h k)) 1 ⟨⟨0, a.c1, 0, 0⟩, symZeroMem1 h a.c1⟩ +
    DirectSum.lof ℝ ℕ (fun k => ↥(symPiece h k)) 2 ⟨⟨0, 0, a.c2, 0⟩, symZeroMem2 h a.c2⟩ +
    DirectSum.lof ℝ ℕ (fun k => ↥(symPiece h k)) 3 ⟨⟨0, 0, 0, a.c3⟩, symZeroMem3 h a.c3⟩
  map_add' a b := by
    have h0 : (⟨⟨(a + b).c0, 0, 0, 0⟩, symZeroMem0 h (a + b).c0⟩ : symPiece h 0) =
        ⟨⟨a.c0, 0, 0, 0⟩, symZeroMem0 h a.c0⟩ + ⟨⟨b.c0, 0, 0, 0⟩, symZeroMem0 h b.c0⟩ := by
      apply Subtype.ext; apply SymCarrier.ext <;> simp
    have h1 : (⟨⟨0, (a + b).c1, 0, 0⟩, symZeroMem1 h (a + b).c1⟩ : symPiece h 1) =
        ⟨⟨0, a.c1, 0, 0⟩, symZeroMem1 h a.c1⟩ + ⟨⟨0, b.c1, 0, 0⟩, symZeroMem1 h b.c1⟩ := by
      apply Subtype.ext; apply SymCarrier.ext <;> simp
    have h2 : (⟨⟨0, 0, (a + b).c2, 0⟩, symZeroMem2 h (a + b).c2⟩ : symPiece h 2) =
        ⟨⟨0, 0, a.c2, 0⟩, symZeroMem2 h a.c2⟩ + ⟨⟨0, 0, b.c2, 0⟩, symZeroMem2 h b.c2⟩ := by
      apply Subtype.ext; apply SymCarrier.ext <;> simp
    have h3 : (⟨⟨0, 0, 0, (a + b).c3⟩, symZeroMem3 h (a + b).c3⟩ : symPiece h 3) =
        ⟨⟨0, 0, 0, a.c3⟩, symZeroMem3 h a.c3⟩ + ⟨⟨0, 0, 0, b.c3⟩, symZeroMem3 h b.c3⟩ := by
      apply Subtype.ext; apply SymCarrier.ext <;> simp
    rw [h0, h1, h2, h3, map_add, map_add, map_add, map_add]
    abel
  map_smul' r a := by
    have h0 : (⟨⟨(r • a).c0, 0, 0, 0⟩, symZeroMem0 h (r • a).c0⟩ : symPiece h 0) =
        r • ⟨⟨a.c0, 0, 0, 0⟩, symZeroMem0 h a.c0⟩ := by
      apply Subtype.ext; apply SymCarrier.ext <;> simp
    have h1 : (⟨⟨0, (r • a).c1, 0, 0⟩, symZeroMem1 h (r • a).c1⟩ : symPiece h 1) =
        r • ⟨⟨0, a.c1, 0, 0⟩, symZeroMem1 h a.c1⟩ := by
      apply Subtype.ext; apply SymCarrier.ext <;> simp
    have h2 : (⟨⟨0, 0, (r • a).c2, 0⟩, symZeroMem2 h (r • a).c2⟩ : symPiece h 2) =
        r • ⟨⟨0, 0, a.c2, 0⟩, symZeroMem2 h a.c2⟩ := by
      apply Subtype.ext; apply SymCarrier.ext <;> simp
    have h3 : (⟨⟨0, 0, 0, (r • a).c3⟩, symZeroMem3 h (r • a).c3⟩ : symPiece h 3) =
        r • ⟨⟨0, 0, 0, a.c3⟩, symZeroMem3 h a.c3⟩ := by
      apply Subtype.ext; apply SymCarrier.ext <;> simp
    rw [h0, h1, h2, h3, map_smul, map_smul, map_smul, map_smul, RingHom.id_apply]
    module

instance (h : ℕ) : SetLike.GradedMonoid (symPiece h) where
  one_mem := ⟨rfl, rfl, rfl⟩
  mul_mem i j a b ha hb := by
    match i, j with
    | 0, 0 =>
      rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb1, hb2, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 • b.c1 + b.c0 • a.c1 = 0; simp [ha1, hb1]
      · change a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1 = 0
        simp [ha1, ha2, hb2, symMu_zero_left]
      · change a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1 = 0
        simp [ha1, ha2, ha3, hb3, symDot_zero_left]
    | 0, 1 =>
      rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb0, hb2, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 * b.c0 = 0; simp [hb0]
      · change a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1 = 0
        simp [ha1, ha2, hb0, hb2, symMu_zero_left]
      · change a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1 = 0
        simp [ha1, ha2, ha3, hb0, hb3, symDot_zero_left]
    | 0, 2 =>
      rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb0, hb1, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 * b.c0 = 0; simp [hb0]
      · change a.c0 • b.c1 + b.c0 • a.c1 = 0; simp [ha1, hb0, hb1]
      · change a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1 = 0
        simp [ha1, ha2, ha3, hb0, hb1, hb3, symDot_zero_left]
    | 0, 3 =>
      rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb0, hb1, hb2⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 * b.c0 = 0; simp [hb0]
      · change a.c0 • b.c1 + b.c0 • a.c1 = 0; simp [ha1, hb0, hb1]
      · change a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1 = 0
        simp [ha1, ha2, hb0, hb2, symMu_zero_left]
    | 1, 0 =>
      rcases ha with ⟨ha0, ha2, ha3⟩; rcases hb with ⟨hb1, hb2, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 * b.c0 = 0; simp [ha0]
      · change a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1 = 0
        simp [ha0, ha2, hb1, hb2, symMu_zero_right]
      · change a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1 = 0
        simp [ha0, ha2, ha3, hb2, hb3, symDot_zero_left, symDot_zero_right]
    | 1, 1 =>
      rcases ha with ⟨ha0, ha2, ha3⟩; rcases hb with ⟨hb0, hb2, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 * b.c0 = 0; simp [ha0]
      · change a.c0 • b.c1 + b.c0 • a.c1 = 0; simp [ha0, hb0]
      · change a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1 = 0
        simp [ha0, ha2, hb0, hb2, symDot_zero_left, symDot_zero_right]
    | 1, 2 =>
      rcases ha with ⟨ha0, ha2, ha3⟩; rcases hb with ⟨hb0, hb1, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 * b.c0 = 0; simp [ha0]
      · change a.c0 • b.c1 + b.c0 • a.c1 = 0; simp [ha0, hb0]
      · change a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1 = 0
        simp [ha0, hb0, hb1, symMu_zero_right]
    | 1, 3 =>
      rcases ha with ⟨ha0, ha2, ha3⟩; rcases hb with ⟨hb0, hb1, hb2⟩
      have h0 : a * b = 0 := by
        ext <;> simp [ha0, ha2, ha3, hb0, hb1, hb2, symMu_zero_right, symDot_zero_right]
      simp [symPiece, h0]
    | 2, 0 =>
      rcases ha with ⟨ha0, ha1, ha3⟩; rcases hb with ⟨hb1, hb2, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 * b.c0 = 0; simp [ha0]
      · change a.c0 • b.c1 + b.c0 • a.c1 = 0; simp [ha0, ha1, hb1]
      · change a.c0 * b.c3 + b.c0 * a.c3 + symDot a.c1 b.c2 + symDot a.c2 b.c1 = 0
        simp [ha0, ha1, ha3, hb1, hb3, symDot_zero_left, symDot_zero_right]
    | 2, 1 =>
      rcases ha with ⟨ha0, ha1, ha3⟩; rcases hb with ⟨hb0, hb2, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 * b.c0 = 0; simp [ha0]
      · change a.c0 • b.c1 + b.c0 • a.c1 = 0; simp [ha0, hb0]
      · change a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1 = 0
        simp [ha0, ha1, hb0, symMu_zero_left]
    | 2, 2 =>
      rcases ha with ⟨ha0, ha1, ha3⟩; rcases hb with ⟨hb0, hb1, hb3⟩
      have h0 : a * b = 0 := by
        ext <;> simp [ha0, ha1, ha3, hb0, hb1, hb3, symMu_zero_left,
          symDot_zero_left, symDot_zero_right]
      simp [symPiece, h0]
    | 2, 3 =>
      rcases ha with ⟨ha0, ha1, ha3⟩; rcases hb with ⟨hb0, hb1, hb2⟩
      have h0 : a * b = 0 := by
        ext <;> simp [ha0, ha1, ha3, hb0, hb1, hb2, symMu_zero_left, symDot_zero_right]
      simp [symPiece, h0]
    | 3, 0 =>
      rcases ha with ⟨ha0, ha1, ha2⟩; rcases hb with ⟨hb1, hb2, hb3⟩
      refine ⟨?_, ?_, ?_⟩
      · change a.c0 * b.c0 = 0; simp [ha0]
      · change a.c0 • b.c1 + b.c0 • a.c1 = 0; simp [ha0, ha1, hb1]
      · change a.c0 • b.c2 + b.c0 • a.c2 + symMu a.c1 b.c1 = 0
        simp [ha0, ha1, ha2, hb2, symMu_zero_left]
    | 3, 1 =>
      rcases ha with ⟨ha0, ha1, ha2⟩; rcases hb with ⟨hb0, hb2, hb3⟩
      have h0 : a * b = 0 := by
        ext <;> simp [ha0, ha1, ha2, hb0, hb2, hb3, symMu_zero_left,
          symDot_zero_left, symDot_zero_right]
      simp [symPiece, h0]
    | 3, 2 =>
      rcases ha with ⟨ha0, ha1, ha2⟩; rcases hb with ⟨hb0, hb1, hb3⟩
      have h0 : a * b = 0 := by
        ext <;> simp [ha0, ha1, ha2, hb0, hb1, hb3, symMu_zero_left,
          symDot_zero_left, symDot_zero_right]
      simp [symPiece, h0]
    | 3, 3 =>
      rcases ha with ⟨ha0, ha1, ha2⟩; rcases hb with ⟨hb0, hb1, hb2⟩
      have h0 : a * b = 0 := by
        ext <;> simp [ha0, ha1, ha2, hb0, hb1, hb2, symMu_zero_left, symDot_zero_right]
      simp [symPiece, h0]
    | 0, m + 4 => have hb' : b = 0 := hb; simp [hb']
    | 1, m + 4 => have hb' : b = 0 := hb; simp [hb']
    | 2, m + 4 => have hb' : b = 0 := hb; simp [hb']
    | 3, m + 4 => have hb' : b = 0 := hb; simp [hb']
    | m + 4, j => have ha' : a = 0 := ha; simp [ha']

noncomputable instance (h : ℕ) : DirectSum.Decomposition (symPiece h) where
  decompose' := symDecomp h
  left_inv a := by
    simp only [symDecomp, LinearMap.coe_mk, AddHom.coe_mk, map_add, DirectSum.lof_eq_of]
    apply SymCarrier.ext <;> simp
  right_inv d := by
    have hcomp : (symDecomp h).comp (DirectSum.coeLinearMap (symPiece h)) = LinearMap.id := by
      refine DirectSum.linearMap_ext ℝ fun k => ?_
      apply LinearMap.ext
      intro u
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      match k with
      | 0 =>
        rcases u.2 with ⟨h1, h2, h3⟩
        have hz1 : (⟨⟨0, u.1.c1, 0, 0⟩, symZeroMem1 h u.1.c1⟩ : symPiece h 1) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h1]
        have hz2 : (⟨⟨0, 0, u.1.c2, 0⟩, symZeroMem2 h u.1.c2⟩ : symPiece h 2) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h2]
        have hz3 : (⟨⟨0, 0, 0, u.1.c3⟩, symZeroMem3 h u.1.c3⟩ : symPiece h 3) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h3]
        have heq : (⟨⟨u.1.c0, 0, 0, 0⟩, symZeroMem0 h u.1.c0⟩ : symPiece h 0) = u := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h1, h2, h3]
        simp [symDecomp, DirectSum.lof_eq_of, hz1, hz2, hz3, heq]
      | 1 =>
        rcases u.2 with ⟨h0, h2, h3⟩
        have hz0 : (⟨⟨u.1.c0, 0, 0, 0⟩, symZeroMem0 h u.1.c0⟩ : symPiece h 0) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h0]
        have hz2 : (⟨⟨0, 0, u.1.c2, 0⟩, symZeroMem2 h u.1.c2⟩ : symPiece h 2) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h2]
        have hz3 : (⟨⟨0, 0, 0, u.1.c3⟩, symZeroMem3 h u.1.c3⟩ : symPiece h 3) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h3]
        have heq : (⟨⟨0, u.1.c1, 0, 0⟩, symZeroMem1 h u.1.c1⟩ : symPiece h 1) = u := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h0, h2, h3]
        simp [symDecomp, DirectSum.lof_eq_of, hz0, hz2, hz3, heq]
      | 2 =>
        rcases u.2 with ⟨h0, h1, h3⟩
        have hz0 : (⟨⟨u.1.c0, 0, 0, 0⟩, symZeroMem0 h u.1.c0⟩ : symPiece h 0) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h0]
        have hz1 : (⟨⟨0, u.1.c1, 0, 0⟩, symZeroMem1 h u.1.c1⟩ : symPiece h 1) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h1]
        have hz3 : (⟨⟨0, 0, 0, u.1.c3⟩, symZeroMem3 h u.1.c3⟩ : symPiece h 3) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h3]
        have heq : (⟨⟨0, 0, u.1.c2, 0⟩, symZeroMem2 h u.1.c2⟩ : symPiece h 2) = u := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h0, h1, h3]
        simp [symDecomp, DirectSum.lof_eq_of, hz0, hz1, hz3, heq]
      | 3 =>
        rcases u.2 with ⟨h0, h1, h2⟩
        have hz0 : (⟨⟨u.1.c0, 0, 0, 0⟩, symZeroMem0 h u.1.c0⟩ : symPiece h 0) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h0]
        have hz1 : (⟨⟨0, u.1.c1, 0, 0⟩, symZeroMem1 h u.1.c1⟩ : symPiece h 1) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h1]
        have hz2 : (⟨⟨0, 0, u.1.c2, 0⟩, symZeroMem2 h u.1.c2⟩ : symPiece h 2) = 0 := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h2]
        have heq : (⟨⟨0, 0, 0, u.1.c3⟩, symZeroMem3 h u.1.c3⟩ : symPiece h 3) = u := by
          apply Subtype.ext; apply SymCarrier.ext <;> simp [h0, h1, h2]
        simp [symDecomp, DirectSum.lof_eq_of, hz0, hz1, hz2, heq]
      | m + 4 =>
        have hu : u = 0 := Submodule.mem_bot _ |>.mp u.2 |> Subtype.ext
        subst hu; simp
    exact LinearMap.congr_fun hcomp d

noncomputable instance (h : ℕ) : GradedAlgebra (symPiece h) where

def symDeg (h : ℕ) : SymCarrier h →ₗ[ℝ] ℝ where
  toFun a := a.c3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit formal-dimension-`3` cubic symmetric-matrix Kähler GPDA `B_h`. -/
noncomputable def symMatrixGPDA (h : ℕ) : GradedPoincareDualityAlgebra 3 where
  Carrier := SymCarrier h
  piece := symPiece h
  connected := by
    constructor
    · ext a
      simp only [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨a.c0, ?_⟩
        ext <;> simp [h1, h2, h3]
      · rintro ⟨r, rfl⟩
        exact ⟨by simp, by simp, by simp⟩
    · intro h10
      have hc0 := congrArg SymCarrier.c0 h10
      norm_num at hc0
  vanish_gt k hk := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    rfl
  deg := symDeg h
  deg_vanish k hk a ha := by
    match k with
    | 0 => exact ha.2.2
    | 1 => exact ha.2.2
    | 2 => exact ha.2.2
    | 3 => exact False.elim (hk rfl)
    | m + 4 =>
      have ha0 : a = 0 := ha
      simp [ha0, symDeg]
  poincare_duality := by
    constructor
    · intro k hk a ha hpair
      match k with
      | 0 =>
        rcases ha with ⟨ha1, ha2, ha3⟩
        have h0 := hpair ⟨0, 0, 0, 1⟩ ⟨rfl, rfl, rfl⟩
        change a.c0 * 1 + 0 * a.c3 + symDot a.c1 0 + symDot a.c2 0 = 0 at h0
        simp [ha1, ha2, ha3, symDot_zero_right] at h0
        ext <;> simp [h0, ha1, ha2, ha3]
      | 1 =>
        rcases ha with ⟨ha0, ha2, ha3⟩
        have h0 := hpair ⟨0, 0, a.c1, 0⟩ ⟨rfl, rfl, rfl⟩
        change a.c0 * 0 + 0 * a.c3 + symDot a.c1 a.c1 + symDot a.c2 0 = 0 at h0
        simp [ha0, ha2, ha3, symDot_zero_right] at h0
        have ha1 : a.c1 = 0 := (symDot_self_eq_zero_iff a.c1).mp h0
        ext <;> simp [ha0, ha1, ha2, ha3]
      | 2 =>
        rcases ha with ⟨ha0, ha1, ha3⟩
        have h0 := hpair ⟨0, a.c2, 0, 0⟩ ⟨rfl, rfl, rfl⟩
        change a.c0 * 0 + 0 * a.c3 + symDot a.c1 0 + symDot a.c2 a.c2 = 0 at h0
        simp [ha0, ha1, ha3, symDot_zero_right] at h0
        have ha2 : a.c2 = 0 := (symDot_self_eq_zero_iff a.c2).mp h0
        ext <;> simp [ha0, ha1, ha2, ha3]
      | 3 =>
        rcases ha with ⟨ha0, ha1, ha2⟩
        have h0 := hpair ⟨1, 0, 0, 0⟩ ⟨rfl, rfl, rfl⟩
        change a.c0 * 0 + 1 * a.c3 + symDot a.c1 0 + symDot a.c2 0 = 0 at h0
        simp [ha0, ha1, ha2, symDot_zero_right] at h0
        ext <;> simp [ha0, ha1, ha2, h0]
    · intro k hk b hb hpair
      match k with
      | 0 =>
        rcases hb with ⟨hb0, hb1, hb2⟩
        have h0 := hpair ⟨1, 0, 0, 0⟩ ⟨rfl, rfl, rfl⟩
        change 1 * b.c3 + b.c0 * 0 + symDot 0 b.c2 + symDot 0 b.c1 = 0 at h0
        simp [hb0, hb1, hb2, symDot_zero_left] at h0
        ext <;> simp [hb0, hb1, hb2, h0]
      | 1 =>
        rcases hb with ⟨hb0, hb1, hb3⟩
        have h0 := hpair ⟨0, b.c2, 0, 0⟩ ⟨rfl, rfl, rfl⟩
        change 0 * b.c3 + b.c0 * 0 + symDot b.c2 b.c2 + symDot 0 b.c1 = 0 at h0
        simp [hb0, hb1, hb3, symDot_zero_left] at h0
        have hb2 : b.c2 = 0 := (symDot_self_eq_zero_iff b.c2).mp h0
        ext <;> simp [hb0, hb1, hb2, hb3]
      | 2 =>
        rcases hb with ⟨hb0, hb2, hb3⟩
        have h0 := hpair ⟨0, 0, b.c1, 0⟩ ⟨rfl, rfl, rfl⟩
        change 0 * b.c3 + b.c0 * 0 + symDot 0 b.c2 + symDot b.c1 b.c1 = 0 at h0
        simp [hb0, hb2, hb3, symDot_zero_left] at h0
        have hb1 : b.c1 = 0 := (symDot_self_eq_zero_iff b.c1).mp h0
        ext <;> simp [hb0, hb1, hb2, hb3]
      | 3 =>
        rcases hb with ⟨hb1, hb2, hb3⟩
        have h0 := hpair ⟨0, 0, 0, 1⟩ ⟨rfl, rfl, rfl⟩
        change 0 * b.c3 + b.c0 * 1 + symDot 0 b.c2 + symDot 0 b.c1 = 0 at h0
        simp [hb1, hb2, hb3, symDot_zero_left] at h0
        ext <;> simp [h0, hb1, hb2, hb3]
/-- Reference polarization `L₀ = (0, (1, 0, 0), 0, 0) ∈ (symMatrixGPDA h).piece 1`. -/
def symMatrixL0 (h : ℕ) : (symMatrixGPDA h).piece 1 :=
  ⟨⟨0, (1, 0, 0), 0, 0⟩, rfl, rfl, rfl⟩

/-- Explicit Cauchy–Schwarz open convex cone `K_h = {L | 0 < t ∧ 256 * perpNormSq < t²}`. -/
def symMatrixCone (h : ℕ) : Set ((symMatrixGPDA h).piece 1) :=
  {L | 0 < L.1.c1.1 ∧ 256 * symPerpNormSq L.1.c1 < L.1.c1.1 ^ 2}

theorem symMatrixL0_mem_cone (h : ℕ) : symMatrixL0 h ∈ symMatrixCone h := by
  refine ⟨by change (0 : ℝ) < 1; norm_num, ?_⟩
  have hp0 : symPerpNormSq (symMatrixL0 h).1.c1 = 0 :=
    (symPerpNormSq_eq_zero_iff _).mpr ⟨rfl, rfl⟩
  rw [hp0]
  change (256 : ℝ) * 0 < 1 ^ 2
  norm_num

theorem isOpenConvexCone_symMatrixCone (h : ℕ) :
    IsOpenConvexCone (symMatrixCone h) := by
  let P1 := (symMatrixGPDA h).piece 1
  let _ : TopologicalSpace P1 := moduleTopology ℝ P1
  have _ : IsModuleTopology ℝ P1 := ⟨rfl⟩
  let φt : P1 →ₗ[ℝ] ℝ :=
    { toFun := fun L => L.1.c1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φM : Fin h → Fin h → (P1 →ₗ[ℝ] ℝ) := fun i j =>
    { toFun := fun L => L.1.c1.2.1 i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φU : Fin h → (P1 →ₗ[ℝ] ℝ) := fun i =>
    { toFun := fun L => L.1.c1.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hct : Continuous φt := IsModuleTopology.continuous_of_linearMap φt
  have hcperp : Continuous (fun L : P1 => symPerpNormSq L.1.c1) := by
    have hM_cont : Continuous (fun L : P1 =>
        ∑ i : Fin h, ∑ j : Fin h, (φM i j L) * (φM i j L)) :=
      continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ =>
          (IsModuleTopology.continuous_of_linearMap (φM i j)).mul
            (IsModuleTopology.continuous_of_linearMap (φM i j))
    have hU_cont : Continuous (fun L : P1 =>
        ∑ i : Fin h, (φU i L) * (φU i L)) :=
      continuous_finsetSum _ fun i _ =>
        (IsModuleTopology.continuous_of_linearMap (φU i)).mul
          (IsModuleTopology.continuous_of_linearMap (φU i))
    exact hM_cont.add hU_cont
  have hopen : IsOpen (symMatrixCone h) := by
    have heq : symMatrixCone h =
        (φt ⁻¹' Set.Ioi 0) ∩ ((fun L : P1 => (φt L) ^ 2 - 256 * symPerpNormSq L.1.c1) ⁻¹' Set.Ioi 0) := by
      ext L
      simp only [symMatrixCone, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, sub_pos]
      rfl
    rw [heq]
    exact (isOpen_Ioi.preimage hct).inter
      (isOpen_Ioi.preimage ((hct.pow 2).sub (continuous_const.mul hcperp)))
  refine ⟨hopen, ?_, ⟨symMatrixL0 h, symMatrixL0_mem_cone h⟩, ?_⟩
  · intro L₁ hL₁ L₂ hL₂ a b ha hb hab
    rcases hL₁ with ⟨ht₁, hr₁⟩
    rcases hL₂ with ⟨ht₂, hr₂⟩
    let v₁ := L₁.1.c1
    let v₂ := L₂.1.c1
    have hval : (a • L₁ + b • L₂).1.c1 = a • v₁ + b • v₂ := rfl
    have ht_comb : 0 < (a • v₁ + b • v₂).1 := by
      change 0 < a * v₁.1 + b * v₂.1
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    refine ⟨by rwa [hval], ?_⟩
    rw [hval]
    have hnorm_expand : symPerpNormSq (a • v₁ + b • v₂) =
        a ^ 2 * symPerpNormSq v₁ + 2 * a * b * symPerpDot v₁ v₂ + b ^ 2 * symPerpNormSq v₂ := by
      have hd1 : symDot (a • v₁ + b • v₂) (a • v₁ + b • v₂) =
          a ^ 2 * symDot v₁ v₁ + 2 * a * b * symDot v₁ v₂ + b ^ 2 * symDot v₂ v₂ := by
        rw [symDot_add_left, symDot_add_right, symDot_add_right,
          symDot_smul_left, symDot_smul_right, symDot_smul_left, symDot_smul_right,
          symDot_smul_left, symDot_smul_right, symDot_smul_left, symDot_smul_right,
          symDot_comm v₂ v₁]
        ring
      unfold symDot at hd1
      change (a * v₁.1 + b * v₂.1) * (a * v₁.1 + b * v₂.1) + symPerpNormSq (a • v₁ + b • v₂) =
        a ^ 2 * (v₁.1 * v₁.1 + symPerpNormSq v₁) +
        2 * a * b * (v₁.1 * v₂.1 + symPerpDot v₁ v₂) +
        b ^ 2 * (v₂.1 * v₂.1 + symPerpNormSq v₂) at hd1
      linarith
    have hcs := symPerpDot_sq_le v₁ v₂
    have hR₁_nn := symPerpNormSq_nonneg v₁
    have hR₂_nn := symPerpNormSq_nonneg v₂
    have hcross_sq : (256 * symPerpDot v₁ v₂) ^ 2 ≤ (v₁.1 * v₂.1) ^ 2 := by
      calc
        (256 * symPerpDot v₁ v₂) ^ 2 = (256 * symPerpNormSq v₁) * (256 * symPerpNormSq v₂) -
            65536 * (symPerpNormSq v₁ * symPerpNormSq v₂ - (symPerpDot v₁ v₂) ^ 2) := by ring
        _ ≤ (256 * symPerpNormSq v₁) * (256 * symPerpNormSq v₂) := by linarith
        _ ≤ v₁.1 ^ 2 * v₂.1 ^ 2 :=
          mul_le_mul (le_of_lt hr₁) (le_of_lt hr₂) (by positivity) (by positivity)
        _ = (v₁.1 * v₂.1) ^ 2 := by ring
    have hcross : 256 * symPerpDot v₁ v₂ ≤ v₁.1 * v₂.1 := by
      have hprod_pos : 0 < v₁.1 * v₂.1 := mul_pos ht₁ ht₂
      nlinarith [sq_nonneg (256 * symPerpDot v₁ v₂ - v₁.1 * v₂.1),
        sq_nonneg (256 * symPerpDot v₁ v₂ + v₁.1 * v₂.1)]
    change 256 * symPerpNormSq (a • v₁ + b • v₂) < (a * v₁.1 + b * v₂.1) ^ 2
    rw [hnorm_expand]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; nlinarith
    · have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      have hab_nn : 0 ≤ a * b := mul_nonneg (le_of_lt ha_pos) hb
      nlinarith
  · intro c hc L hL
    rcases hL with ⟨ht, hr⟩
    refine ⟨mul_pos hc ht, ?_⟩
    have hval : (c • L).1.c1 = c • L.1.c1 := rfl
    rw [hval]
    have hnorm_c : symPerpNormSq (c • L.1.c1) = c ^ 2 * symPerpNormSq L.1.c1 := by
      have hd : symDot (c • L.1.c1) (c • L.1.c1) = c ^ 2 * symDot L.1.c1 L.1.c1 := by
        rw [symDot_smul_left, symDot_smul_right]; ring
      unfold symDot at hd
      change (c * L.1.c1.1) * (c * L.1.c1.1) + symPerpNormSq (c • L.1.c1) =
        c ^ 2 * (L.1.c1.1 * L.1.c1.1 + symPerpNormSq L.1.c1) at hd
      linarith
    change 256 * symPerpNormSq (c • L.1.c1) < (c * L.1.c1.1) ^ 2
    rw [hnorm_c]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    nlinarith

theorem symBilin_sq_le {h : ℕ} (X : Matrix (Fin h) (Fin h) ℝ) (a b : Fin h → ℝ) :
    (∑ i : Fin h, ∑ j : Fin h, X i j * (a i * b j)) ^ 2 ≤
      symMatDot X X * symVecDot a a * symVecDot b b := by
  let s : Finset (Fin h × Fin h) := Finset.univ
  have hcs := finset_sum_mul_sq_le s (fun p => X p.1 p.2) (fun p => a p.1 * b p.2)
  have h1 : (∑ p ∈ s, X p.1 p.2 * (a p.1 * b p.2)) =
      ∑ i : Fin h, ∑ j : Fin h, X i j * (a i * b j) :=
    Fintype.sum_prod_type fun p : Fin h × Fin h => X p.1 p.2 * (a p.1 * b p.2)
  have h2 : (∑ p ∈ s, (X p.1 p.2) ^ 2) = symMatDot X X := by
    unfold symMatDot
    simp_rw [sq]
    exact Fintype.sum_prod_type fun p : Fin h × Fin h => X p.1 p.2 * X p.1 p.2
  have h3 : (∑ p ∈ s, (a p.1 * b p.2) ^ 2) = symVecDot a a * symVecDot b b := by
    unfold symVecDot
    rw [show (∑ p ∈ s, (a p.1 * b p.2) ^ 2) = ∑ i : Fin h, ∑ j : Fin h, (a i * b j) ^ 2 from
      Fintype.sum_prod_type fun p : Fin h × Fin h => (a p.1 * b p.2) ^ 2]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [h1, h2, h3] at hcs
  linarith

theorem symPsi_sq_le {h : ℕ} (v₁ v₂ v₃ : SymV h) :
    (symPsi v₁ v₂ v₃) ^ 2 ≤
      9 * symPerpNormSq v₁ * symPerpNormSq v₂ * symPerpNormSq v₃ := by
  let q := fun (X : Matrix (Fin h) (Fin h) ℝ) (a b : Fin h → ℝ) =>
    ∑ i : Fin h, ∑ j : Fin h, X i j * (a i * b j)
  have hpsi_eq : symPsi v₁ v₂ v₃ =
      (1 / 2 : ℝ) *
        (q v₁.2.1 v₂.2.2 v₃.2.2 + q v₁.2.1 v₃.2.2 v₂.2.2 +
         q v₂.2.1 v₃.2.2 v₁.2.2 + q v₂.2.1 v₁.2.2 v₃.2.2 +
         q v₃.2.1 v₁.2.2 v₂.2.2 + q v₃.2.1 v₂.2.2 v₁.2.2) := by
    unfold symPsi q
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  have hq_le : ∀ (u w z : SymV h),
      (q u.2.1 w.2.2 z.2.2) ^ 2 ≤ symPerpNormSq u * symPerpNormSq w * symPerpNormSq z := by
    intro u w z
    have h0 := symBilin_sq_le u.2.1 w.2.2 z.2.2
    have hu : symMatDot u.2.1 u.2.1 ≤ symPerpNormSq u := by
      unfold symPerpNormSq symPerpDot
      linarith [show 0 ≤ symVecDot u.2.2 u.2.2 from
        Finset.sum_nonneg fun i _ => mul_self_nonneg _]
    have hw : symVecDot w.2.2 w.2.2 ≤ symPerpNormSq w := by
      unfold symPerpNormSq symPerpDot
      linarith [show 0 ≤ symMatDot w.2.1 w.2.1 from
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _]
    have hz : symVecDot z.2.2 z.2.2 ≤ symPerpNormSq z := by
      unfold symPerpNormSq symPerpDot
      linarith [show 0 ≤ symMatDot z.2.1 z.2.1 from
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _]
    have hu0 : 0 ≤ symMatDot u.2.1 u.2.1 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hw0 : 0 ≤ symVecDot w.2.2 w.2.2 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hz0 : 0 ≤ symVecDot z.2.2 z.2.2 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    calc
      (q u.2.1 w.2.2 z.2.2) ^ 2 ≤ symMatDot u.2.1 u.2.1 * symVecDot w.2.2 w.2.2 * symVecDot z.2.2 z.2.2 := h0
      _ ≤ (symPerpNormSq u * symPerpNormSq w) * symPerpNormSq z :=
        mul_le_mul (mul_le_mul hu hw hw0 (symPerpNormSq_nonneg u)) hz hz0
          (mul_nonneg (symPerpNormSq_nonneg u) (symPerpNormSq_nonneg w))
  let B := symPerpNormSq v₁ * symPerpNormSq v₂ * symPerpNormSq v₃
  have h1 : (q v₁.2.1 v₂.2.2 v₃.2.2) ^ 2 ≤ B := hq_le v₁ v₂ v₃
  have h2 : (q v₁.2.1 v₃.2.2 v₂.2.2) ^ 2 ≤ B := by
    have := hq_le v₁ v₃ v₂; dsimp [B]; linarith
  have h3 : (q v₂.2.1 v₃.2.2 v₁.2.2) ^ 2 ≤ B := by
    have := hq_le v₂ v₃ v₁; dsimp [B]; nlinarith
  have h4 : (q v₂.2.1 v₁.2.2 v₃.2.2) ^ 2 ≤ B := by
    have := hq_le v₂ v₁ v₃; dsimp [B]; nlinarith
  have h5 : (q v₃.2.1 v₁.2.2 v₂.2.2) ^ 2 ≤ B := by
    have := hq_le v₃ v₁ v₂; dsimp [B]; nlinarith
  have h6 : (q v₃.2.1 v₂.2.2 v₁.2.2) ^ 2 ≤ B := by
    have := hq_le v₃ v₂ v₁; dsimp [B]; nlinarith
  let x1 := q v₁.2.1 v₂.2.2 v₃.2.2
  let x2 := q v₁.2.1 v₃.2.2 v₂.2.2
  let x3 := q v₂.2.1 v₃.2.2 v₁.2.2
  let x4 := q v₂.2.1 v₁.2.2 v₃.2.2
  let x5 := q v₃.2.1 v₁.2.2 v₂.2.2
  let x6 := q v₃.2.1 v₂.2.2 v₁.2.2
  have h6sq : (x1 + x2 + x3 + x4 + x5 + x6) ^ 2 ≤
      6 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2) := by
    nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4),
      sq_nonneg (x1 - x5), sq_nonneg (x1 - x6), sq_nonneg (x2 - x3),
      sq_nonneg (x2 - x4), sq_nonneg (x2 - x5), sq_nonneg (x2 - x6),
      sq_nonneg (x3 - x4), sq_nonneg (x3 - x5), sq_nonneg (x3 - x6),
      sq_nonneg (x4 - x5), sq_nonneg (x4 - x6), sq_nonneg (x5 - x6)]
  rw [hpsi_eq]
  dsimp [B] at h1 h2 h3 h4 h5 h6
  nlinarith

theorem symPhi_self_pos_of_mem_cone {h : ℕ} {L : (symMatrixGPDA h).piece 1}
    (hL : L ∈ symMatrixCone h) :
    0 < symPhi L.1.c1 L.1.c1 L.1.c1 := by
  rcases hL with ⟨ht, hr⟩
  let v := L.1.c1
  let t := v.1
  let R := symPerpNormSq v
  have hR_nn : 0 ≤ R := symPerpNormSq_nonneg v
  have hpsi_sq : (symPsi v v v) ^ 2 ≤ 9 * R * R * R := symPsi_sq_le v v v
  have hR_lt : R < t ^ 2 / 256 := by linarith
  have hR3 : 9 * R * R * R ≤ (t ^ 3 / 4) ^ 2 := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have h1 : R * R ≤ (t ^ 2 / 256) * (t ^ 2 / 256) :=
      mul_le_mul (le_of_lt hR_lt) (le_of_lt hR_lt) hR_nn (by positivity)
    have h2 : R * R * R ≤ ((t ^ 2 / 256) * (t ^ 2 / 256)) * (t ^ 2 / 256) :=
      mul_le_mul h1 (le_of_lt hR_lt) hR_nn (by positivity)
    nlinarith
  have hpsi_abs : -(t ^ 3 / 4) ≤ symPsi v v v := by
    have ht3 : 0 < t ^ 3 := pow_pos ht 3
    nlinarith [sq_nonneg (symPsi v v v + t ^ 3 / 4), sq_nonneg (symPsi v v v - t ^ 3 / 4)]
  unfold symPhi
  change 0 < t * t * t - t * R - t * R - t * R + symPsi v v v
  have ht3 : 0 < t ^ 3 := pow_pos ht 3
  nlinarith

theorem symHodgeRiemann_deg1_of_mem_cone {h : ℕ} {L : (symMatrixGPDA h).piece 1}
    (hL : L ∈ symMatrixCone h) {w : SymV h} (hw : w ≠ 0)
    (hprim : symPhi L.1.c1 L.1.c1 w = 0) :
    0 < -symPhi L.1.c1 w w := by
  rcases hL with ⟨ht, hr⟩
  let v := L.1.c1
  let t := v.1
  let R := symPerpNormSq v
  let s := w.1
  let ρ₂ := symPerpNormSq w
  have hR_nn : 0 ≤ R := symPerpNormSq_nonneg v
  have hρ_nn : 0 ≤ ρ₂ := symPerpNormSq_nonneg w
  have heq_s : (t ^ 2 - R) * s = 2 * t * symPerpDot v w - symPsi v v w := by
    unfold symPhi at hprim
    have hcomm : symPerpDot w v = symPerpDot v w := symPerpDot_comm w v
    change t * t * s - t * symPerpDot v w - t * symPerpDot w v - s * R + symPsi v v w = 0 at hprim
    rw [hcomm] at hprim
    linarith
  have hcs_vw : (symPerpDot v w) ^ 2 ≤ R * ρ₂ := symPerpDot_sq_le v w
  have hpsi1_sq : (symPsi v v w) ^ 2 ≤ 9 * R * R * ρ₂ := symPsi_sq_le v v w
  have hrhs_sq : ((t ^ 2 - R) * s) ^ 2 ≤ (8 * t ^ 2 * R + 18 * R ^ 2) * ρ₂ := by
    rw [heq_s]
    nlinarith [sq_nonneg (2 * t * symPerpDot v w + symPsi v v w)]
  have hcoef_le : 8 * t ^ 2 * R + 18 * R ^ 2 ≤ (9 / 256 : ℝ) * t ^ 4 := by
    have hR2 : R ^ 2 ≤ (t ^ 2 / 256) ^ 2 := by
      nlinarith [sq_nonneg (R - t ^ 2 / 256)]
    nlinarith
  have hlhs_ge : (225 / 256 : ℝ) * t ^ 4 * s ^ 2 ≤ ((t ^ 2 - R) * s) ^ 2 := by
    have hdiff : (255 / 256 : ℝ) * t ^ 2 ≤ t ^ 2 - R := by linarith
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hsq_diff : ((255 / 256 : ℝ) * t ^ 2) ^ 2 ≤ (t ^ 2 - R) ^ 2 := by
      nlinarith
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    calc
      (225 / 256 : ℝ) * t ^ 4 * s ^ 2 ≤ ((255 / 256 : ℝ) * t ^ 2) ^ 2 * s ^ 2 := by
        have ht4 : 0 ≤ t ^ 4 := by positivity
        nlinarith
      _ ≤ (t ^ 2 - R) ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hsq_diff hs2_nn
      _ = ((t ^ 2 - R) * s) ^ 2 := by ring
  have ht4_pos : 0 < t ^ 4 := pow_pos ht 4
  have hs_bound : 25 * s ^ 2 ≤ ρ₂ := by
    have h1 : (225 / 256 : ℝ) * t ^ 4 * s ^ 2 ≤ (9 / 256 : ℝ) * t ^ 4 * ρ₂ := by
      calc
        (225 / 256 : ℝ) * t ^ 4 * s ^ 2 ≤ ((t ^ 2 - R) * s) ^ 2 := hlhs_ge
        _ ≤ (8 * t ^ 2 * R + 18 * R ^ 2) * ρ₂ := hrhs_sq
        _ ≤ ((9 / 256 : ℝ) * t ^ 4) * ρ₂ := mul_le_mul_of_nonneg_right hcoef_le hρ_nn
        _ = (9 / 256 : ℝ) * t ^ 4 * ρ₂ := by ring
    nlinarith
  have hρ_pos : 0 < ρ₂ := by
    rcases eq_or_lt_of_le hρ_nn with hρ0 | hpos
    · have hs0 : s = 0 := by nlinarith [sq_nonneg s]
      rcases (symPerpNormSq_eq_zero_iff w).mp hρ0.symm with ⟨hY, hy⟩
      apply False.elim (hw ?_)
      rcases w with ⟨ws, wY, wy⟩
      dsimp [s] at hs0 hY hy
      subst hs0 hY hy
      rfl
    · exact hpos
  have hpsi2_sq : (symPsi v w w) ^ 2 ≤ (t * ρ₂ / 4) ^ 2 := by
    have h1 := symPsi_sq_le v w w
    change (symPsi v w w) ^ 2 ≤ 9 * R * ρ₂ * ρ₂ at h1
    have hρ2_nn : 0 ≤ ρ₂ ^ 2 := sq_nonneg ρ₂
    nlinarith
  have hpsi2_ub : symPsi v w w ≤ t * ρ₂ / 4 := by
    have htρ_pos : 0 < t * ρ₂ := mul_pos ht hρ_pos
    nlinarith [sq_nonneg (symPsi v w w - t * ρ₂ / 4), sq_nonneg (symPsi v w w + t * ρ₂ / 4)]
  have hcross_sq : (2 * s * symPerpDot v w) ^ 2 ≤ (t * ρ₂ / 4) ^ 2 := by
    have h1 : (2 * s * symPerpDot v w) ^ 2 = 4 * s ^ 2 * (symPerpDot v w) ^ 2 := by ring
    have h2 : 4 * s ^ 2 * (symPerpDot v w) ^ 2 ≤ 4 * (ρ₂ / 25) * (R * ρ₂) := by
      have hs2_le : s ^ 2 ≤ ρ₂ / 25 := by linarith
      exact mul_le_mul (by linarith) hcs_vw (sq_nonneg _) (by positivity)
    have hρ2_nn : 0 ≤ ρ₂ ^ 2 := sq_nonneg ρ₂
    nlinarith
  have hcross_lb : -(t * ρ₂ / 4) ≤ 2 * s * symPerpDot v w := by
    have htρ_pos : 0 < t * ρ₂ := mul_pos ht hρ_pos
    nlinarith [sq_nonneg (2 * s * symPerpDot v w + t * ρ₂ / 4),
      sq_nonneg (2 * s * symPerpDot v w - t * ρ₂ / 4)]
  unfold symPhi
  have hcomm_wv : symPerpDot w v = symPerpDot v w := symPerpDot_comm w v
  change 0 < -(t * s * s - t * ρ₂ - s * symPerpDot w v - s * symPerpDot v w + symPsi v w w)
  rw [hcomm_wv]
  have htρ_pos : 0 < t * ρ₂ := mul_pos ht hρ_pos
  nlinarith

theorem satisfiesHodgeRiemann_symMatrixGPDA (h : ℕ) :
    SatisfiesHodgeRiemann (symMatrixGPDA h) (symMatrixCone h) := by
  intro k hk L hL z hz hzne hprim
  let Lv : SymCarrier h := L.1
  let zv : SymCarrier h := z
  have hL_mem : Lv.c0 = 0 ∧ Lv.c2 = 0 ∧ Lv.c3 = 0 := L.2
  have hL2 : Lv ^ 2 = ⟨0, 0, symMu Lv.c1 Lv.c1, 0⟩ := by
    rw [sq]
    apply SymCarrier.ext
    · simp [hL_mem.1]
    · simp [hL_mem.1]
    · simp [hL_mem.1, hL_mem.2.1]
    · simp only [SymCarrier.mul_c3, hL_mem.1, hL_mem.2.1, hL_mem.2.2, zero_mul, add_zero,
        symDot_zero_left, symDot_zero_right]
  have hL3 : Lv ^ 3 = ⟨0, 0, 0, symPhi Lv.c1 Lv.c1 Lv.c1⟩ := by
    rw [pow_succ, hL2]
    apply SymCarrier.ext
    · simp [hL_mem.1]
    · simp [hL_mem.1]
    · simp [hL_mem.1, symMu_zero_left]
    · simp only [SymCarrier.mul_c3, hL_mem.1, hL_mem.2.1, zero_mul, mul_zero,
        zero_add, add_zero, symDot_zero_left, symDot_symMu]
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · rcases hz with ⟨hz1, hz2, hz3⟩
    have hz1' : zv.c1 = 0 := hz1
    have hz2' : zv.c2 = 0 := hz2
    have hz3' : zv.c3 = 0 := hz3
    have hz0 : zv.c0 ≠ 0 := by
      intro h0
      apply hzne
      have hzv0 : zv = (0 : SymCarrier h) := by
        apply SymCarrier.ext <;> simp [h0, hz1', hz2', hz3']
      exact hzv0
    have hval : (symMatrixGPDA h).deg ((L : (symMatrixGPDA h).Carrier) ^ (3 - 2 * 0) * z * z) =
        symPhi Lv.c1 Lv.c1 Lv.c1 * (zv.c0 * zv.c0) := by
      rw [Nat.sub_zero]
      have hcast : (symMatrixGPDA h).deg ((L : (symMatrixGPDA h).Carrier) ^ 3 * z * z) =
          (((Lv ^ 3 : SymCarrier h) * zv) * zv).c3 := rfl
      rw [hcast, hL3]
      simp only [SymCarrier.mul_c0, SymCarrier.mul_c1, SymCarrier.mul_c2, SymCarrier.mul_c3,
        hz1', hz2', hz3', zero_mul, mul_zero, smul_zero, add_zero, zero_add,
        symMu_zero_left, symDot_zero_left]
      ring
    rw [pow_zero, one_mul, hval]
    exact mul_pos (symPhi_self_pos_of_mem_cone hL) (mul_self_pos.mpr hz0)
  · rcases hz with ⟨hz0, hz2, hz3⟩
    have hz0' : zv.c0 = 0 := hz0
    have hz2' : zv.c2 = 0 := hz2
    have hz3' : zv.c3 = 0 := hz3
    have hw_ne : zv.c1 ≠ 0 := by
      intro h0
      apply hzne
      have hzv0 : zv = (0 : SymCarrier h) := by
        apply SymCarrier.ext <;> simp [hz0', h0, hz2', hz3']
      exact hzv0
    have hprim_eq : Lv ^ 2 * zv = (0 : SymCarrier h) := by
      have hp : (L : (symMatrixGPDA h).Carrier) ^ 2 * z = 0 := by simpa using hprim
      exact hp
    rw [hL2] at hprim_eq
    have hc3 := congrArg SymCarrier.c3 hprim_eq
    simp only [SymCarrier.mul_c3, SymCarrier.zero_c3, hz0', hz2', zero_mul, add_zero, zero_add,
      symDot_zero_left, symDot_symMu] at hc3
    have hneg_pos := symHodgeRiemann_deg1_of_mem_cone hL hw_ne hc3
    have hval : (symMatrixGPDA h).deg ((L : (symMatrixGPDA h).Carrier) ^ (3 - 2 * 1) * z * z) =
        symPhi Lv.c1 zv.c1 zv.c1 := by
      simp only [(by omega : 3 - 2 * 1 = 1), pow_one]
      have hcast : (symMatrixGPDA h).deg ((L : (symMatrixGPDA h).Carrier) * z * z) =
          ((Lv * zv) * zv).c3 := rfl
      rw [hcast]
      simp only [SymCarrier.mul_c0, SymCarrier.mul_c1, SymCarrier.mul_c2, SymCarrier.mul_c3,
        hL_mem.1, hL_mem.2.1, hL_mem.2.2, hz0', hz2', hz3',
        mul_zero, zero_smul, smul_zero, add_zero, zero_add,
        symDot_zero_left, symDot_zero_right, symDot_symMu]
    rw [hval]
    linarith

theorem satisfiesKahlerPackage_symMatrixGPDA (h : ℕ) :
    SatisfiesKahlerPackage (symMatrixGPDA h) (symMatrixCone h) := by
  have hHR := satisfiesHodgeRiemann_symMatrixGPDA h
  refine ⟨?_, hHR⟩
  intro k hk L hL
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · have hdeg3 : 0 < (symMatrixGPDA h).deg ((L : (symMatrixGPDA h).Carrier) ^ 3) :=
      deg_pow_pos_of_hodgeRiemann (symMatrixGPDA h) hHR hL
    have hL3_mem : (L : (symMatrixGPDA h).Carrier) ^ 3 ∈ (symMatrixGPDA h).piece 3 :=
      pow_mem_piece_one (symMatrixGPDA h) L.2 3
    let L3 : SymCarrier h := (L : (symMatrixGPDA h).Carrier) ^ 3
    have h3_0 : L3.c0 = 0 := hL3_mem.1
    have h3_1 : L3.c1 = 0 := hL3_mem.2.1
    have h3_2 : L3.c2 = 0 := hL3_mem.2.2
    have h3_pos : 0 < L3.c3 := hdeg3
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simpa using SetLike.mul_mem_graded hL3_mem hx
    · intro x hx hmul
      let xv : SymCarrier h := x
      rcases hx with ⟨hx1, hx2, hx3⟩
      have hx1' : xv.c1 = 0 := hx1
      have hx2' : xv.c2 = 0 := hx2
      have hx3' : xv.c3 = 0 := hx3
      rw [Nat.sub_zero] at hmul
      have hmul' : L3 * xv = (0 : SymCarrier h) := hmul
      have hc3 := congrArg SymCarrier.c3 hmul'
      simp only [SymCarrier.mul_c3, SymCarrier.zero_c3, h3_0, h3_1, h3_2, hx1', hx2', hx3',
        mul_zero, add_zero, zero_add, symDot_zero_left] at hc3
      have hx0 : xv.c0 = 0 := (mul_eq_zero.mp hc3).resolve_right (ne_of_gt h3_pos)
      have hxv0 : xv = (0 : SymCarrier h) := by
        apply SymCarrier.ext <;> simp [hx0, hx1', hx2', hx3']
      exact hxv0
    · intro y hy
      let yv : SymCarrier h := y
      rcases hy with ⟨hy0, hy1, hy2⟩
      have hy0' : yv.c0 = 0 := hy0
      have hy1' : yv.c1 = 0 := hy1
      have hy2' : yv.c2 = 0 := hy2
      let c := yv.c3 / L3.c3
      refine ⟨⟨c, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [Nat.sub_zero]
      change L3 * (⟨c, 0, 0, 0⟩ : SymCarrier h) = yv
      apply SymCarrier.ext
      · simp [h3_0, hy0']
      · simp [h3_0, h3_1, hy1']
      · simp [h3_0, h3_1, h3_2, hy2', symMu_zero_right]
      · simp only [SymCarrier.mul_c3, h3_0, h3_1, h3_2, zero_mul, zero_add, add_zero,
          symDot_zero_left]
        exact div_mul_cancel₀ yv.c3 (ne_of_gt h3_pos)
  · have hinj : ∀ x ∈ (symMatrixGPDA h).piece 1,
        (L : (symMatrixGPDA h).Carrier) ^ (3 - 2 * 1) * x = 0 → x = 0 := by
      intro x hx hmul
      simp only [(by omega : 3 - 2 * 1 = 1), pow_one] at hmul
      by_contra hne
      have hprim : (L : (symMatrixGPDA h).Carrier) ^ (3 - 2 * 1 + 1) * x = 0 := by
        have h2 : 3 - 2 * 1 + 1 = 2 := by omega
        rw [h2, sq, mul_assoc, hmul, mul_zero]
      have hpos := hHR 1 (by omega) L hL x hx hne hprim
      simp only [(by omega : 3 - 2 * 1 = 1), pow_one, hmul, zero_mul, map_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    let mulLMap : (symMatrixGPDA h).piece 1 →ₗ[ℝ] (symMatrixGPDA h).piece 2 :=
      { toFun := fun x => ⟨(L : (symMatrixGPDA h).Carrier) * x.1, SetLike.mul_mem_graded L.2 x.2⟩
        map_add' := fun x₁ x₂ => by ext; exact mul_add _ _ _
        map_smul' := fun r x => by ext; exact mul_smul_comm r _ _ }
    have hmulL_inj : Function.Injective mulLMap := by
      intro x₁ x₂ h12
      have hsub : mulLMap (x₁ - x₂) = 0 := by rw [map_sub, h12, sub_self]
      have h0 : (L : (symMatrixGPDA h).Carrier) ^ (3 - 2 * 1) * (x₁ - x₂).1 = 0 := by
        simpa [mulLMap] using congrArg Subtype.val hsub
      have hx0 := hinj (x₁ - x₂).1 (x₁ - x₂).2 h0
      exact sub_eq_zero.mp (Subtype.ext hx0)
    have hfin_eq : Module.finrank ℝ ((symMatrixGPDA h).piece 1) =
        Module.finrank ℝ ((symMatrixGPDA h).piece 2) :=
      finrank_piece_symm (symMatrixGPDA h) (k := 1) (by omega)
    have hmulL_surj : Function.Surjective mulLMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hmulL_inj
    refine ⟨?_, hinj, ?_⟩
    · intro x hx
      simpa using SetLike.mul_mem_graded L.2 hx
    · intro y hy
      rcases hmulL_surj ⟨y, hy⟩ with ⟨x, hx⟩
      refine ⟨x.1, x.2, ?_⟩
      simpa [mulLMap] using congrArg Subtype.val hx

/-- Vector-space embedding `ℝ^h →ₗ[ℝ] (symMatrixGPDA h).piece 1`, `u ↦ (0, (0, 0, u), 0, 0)`. -/
noncomputable def symMatrixEmb (h : ℕ) : (Fin h → ℝ) →ₗ[ℝ] (symMatrixGPDA h).piece 1 where
  toFun u := ⟨⟨0, (0, 0, u), 0, 0⟩, symZeroMem1 h (0, 0, u)⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext
    change (⟨0, (0, 0, u₁ + u₂), 0, 0⟩ : SymCarrier h) =
      (⟨0, (0, 0, u₁), 0, 0⟩ : SymCarrier h) + ⟨0, (0, 0, u₂), 0, 0⟩
    apply SymCarrier.ext <;> simp
  map_smul' r u := by
    apply Subtype.ext
    change (⟨0, (0, 0, r • u), 0, 0⟩ : SymCarrier h) =
      r • (⟨0, (0, 0, u), 0, 0⟩ : SymCarrier h)
    apply SymCarrier.ext <;> simp

theorem symMatrixEmb_injective (h : ℕ) : Function.Injective (symMatrixEmb h) := by
  intro u₁ u₂ h12
  exact congrArg (fun x : (symMatrixGPDA h).piece 1 => x.1.c1.2.2) h12

/-- Direction map `Mat_{h×h}(ℝ) →ₗ[ℝ] (symMatrixGPDA h).piece 1`, `Y ↦ (0, (0, -Y, 0), 0, 0)`. -/
noncomputable def symMatrixDir (h : ℕ) :
    Matrix (Fin h) (Fin h) ℝ →ₗ[ℝ] (symMatrixGPDA h).piece 1 where
  toFun Y := ⟨⟨0, (0, -Y, 0), 0, 0⟩, symZeroMem1 h (0, -Y, 0)⟩
  map_add' Y₁ Y₂ := by
    apply Subtype.ext
    change (⟨0, (0, -(Y₁ + Y₂), 0), 0, 0⟩ : SymCarrier h) =
      (⟨0, (0, -Y₁, 0), 0, 0⟩ : SymCarrier h) + ⟨0, (0, -Y₂, 0), 0, 0⟩
    apply SymCarrier.ext
    · simp
    · ext
      · simp
      · simp [add_comm]
      · simp
    · simp
    · simp
  map_smul' r Y := by
    apply Subtype.ext
    change (⟨0, (0, -(r • Y), 0), 0, 0⟩ : SymCarrier h) =
      r • (⟨0, (0, -Y, 0), 0, 0⟩ : SymCarrier h)
    apply SymCarrier.ext <;> simp

theorem symMatrixL0_ann_two (h : ℕ) (u : Fin h → ℝ) :
    (symMatrixL0 h : (symMatrixGPDA h).Carrier) *
      ((symMatrixL0 h : (symMatrixGPDA h).Carrier) *
        (symMatrixEmb h u : (symMatrixGPDA h).Carrier)) = 0 := by
  let L0v : SymCarrier h := ⟨0, (1, 0, 0), 0, 0⟩
  let uv : SymCarrier h := ⟨0, (0, 0, u), 0, 0⟩
  change L0v * (L0v * uv) = (0 : SymCarrier h)
  have h1 : L0v * uv = ⟨0, 0, (0, 0, -u), 0⟩ := by
    apply SymCarrier.ext
    · simp [L0v, uv]
    · simp [L0v, uv]
    · simp only [SymCarrier.mul_c2, L0v, uv, zero_smul, add_zero, zero_add]
      unfold symMu symPerpDot symMatDot symVecDot
      ext
      · simp
      · simp
      · next i => dsimp; simp
    · simp [L0v, uv, symDot_zero_left, symDot_zero_right]
  rw [h1]
  apply SymCarrier.ext
  · simp [L0v]
  · simp [L0v]
  · simp [L0v, symMu_zero_right]
  · simp only [SymCarrier.mul_c3, SymCarrier.zero_c3, L0v, zero_mul, add_zero, zero_add,
      symDot_zero_right]
    unfold symDot symPerpDot symMatDot symVecDot
    simp

theorem symMatrixDir_mul_emb {h : ℕ} {Y : Matrix (Fin h) (Fin h) ℝ} (hY : Y.IsSymm)
    (u : Fin h → ℝ) :
    (symMatrixDir h Y : (symMatrixGPDA h).Carrier) *
      (symMatrixEmb h u : (symMatrixGPDA h).Carrier) =
    (symMatrixL0 h : (symMatrixGPDA h).Carrier) *
      (symMatrixEmb h (Y.mulVec u) : (symMatrixGPDA h).Carrier) := by
  apply SymCarrier.ext
  · rfl
  · change (0 : ℝ) • _ + (0 : ℝ) • _ = (0 : ℝ) • _ + (0 : ℝ) • _; simp
  · change (0 : ℝ) • _ + (0 : ℝ) • _ + symMu (0, -Y, 0) (0, 0, u) =
      (0 : ℝ) • _ + (0 : ℝ) • _ + symMu (1, 0, 0) (0, 0, Y.mulVec u)
    simp only [zero_smul, add_zero, zero_add]
    unfold symMu symPerpDot symMatDot symVecDot
    ext
    · simp
    · simp
    · next i =>
      dsimp
      have hsymm : ∀ j : Fin h, Y j i = Y i j := fun j => congrFun (congrFun hY i) j
      simp only [zero_mul, neg_zero, add_zero, mul_zero]
      have hsum : (1 / 2 : ℝ) * (∑ j : Fin h, (-Y i j + -Y j i) * u j) =
          -(∑ j : Fin h, Y i j * u j) := by
        have hpt : ∀ j : Fin h, (-Y i j + -Y j i) * u j = (-2 : ℝ) * (Y i j * u j) := by
          intro j
          rw [hsymm j]
          ring
        simp_rw [hpt, ← Finset.mul_sum]
        ring
      rw [hsum]
      simp [Matrix.mulVec, dotProduct]
  · change 0 * 0 + 0 * 0 + symDot _ 0 + symDot 0 _ =
      0 * 0 + 0 * 0 + symDot _ 0 + symDot 0 _
    simp [symDot_zero_left, symDot_zero_right]

end P1AndSymMatrixKahlerGPDA

/-! ## Section 4: Coupled Symmetric-Matrix Real-Spectrum Theorem (`CoupledRealSpectrum`) -/

section CoupledRealSpectrum

theorem isOpenConvexCone_tensorCone {m n : ℕ}
    {X : GradedPoincareDualityAlgebra m} {Y : GradedPoincareDualityAlgebra n}
    {KX : Set (X.piece 1)} {KY : Set (Y.piece 1)}
    (hX : IsOpenConvexCone KX) (hY : IsOpenConvexCone KY) :
    IsOpenConvexCone (tensorCone X Y KX KY) := by
  have himg : tensorCone X Y KX KY =
      tensorOneSumMap X Y '' (KX ×ˢ KY) := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, hzx⟩
      exact ⟨(x, y), ⟨hx, hy⟩, Subtype.ext hzx.symm⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, tensorOneSumMap_coe X Y (x, y)⟩
  rw [himg]
  exact isOpenConvexCone_map_surjective
    (tensorOneSumMap X Y) (tensorOneSumMap_surjective X Y)
    (isOpenConvexCone_prod hX hY)

/-- Iterated hyperplane-cut quotient by `k` cone elements `R₀, …, R_{k-1} ∈ KX`:
produces a positively oriented open-cone member `(C, KC)` of `TensorCutClosure A₀ KA₀` of formal
dimension `n_rem` (`N = n_rem + k`) together with a surjective `ℝ`-algebra homomorphism
`q : X.Carrier →ₐ[ℝ] C.Carrier` whose kernel is `{z | (∏ i, R i) * z = 0}`. -/
theorem exists_iterated_cut_gpda {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    (hAllHL : ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
      TensorCutClosure A₀ KA₀ m C KC → SatisfiesHardLefschetz C KC) :
    ∀ (k n_rem N : ℕ) (_hN : N = n_rem + k)
      (X : GradedPoincareDualityAlgebra N) (KX : Set (X.piece 1))
      (_hTC : TensorCutClosure A₀ KA₀ N X KX)
      (_hCone : IsOpenConvexCone KX)
      (_hOrient : ∃ M₀ ∈ KX, 0 < X.deg ((M₀ : X.Carrier) ^ N))
      (R : Fin k → X.piece 1) (_hR : ∀ i : Fin k, R i ∈ KX),
      ∃ (C : GradedPoincareDualityAlgebra n_rem) (KC : Set (C.piece 1))
        (q : X.Carrier →ₐ[ℝ] C.Carrier),
        TensorCutClosure A₀ KA₀ n_rem C KC ∧
        IsOpenConvexCone KC ∧
        (∃ M₀ ∈ KC, 0 < C.deg ((M₀ : C.Carrier) ^ n_rem)) ∧
        Function.Surjective q ∧
        (∀ d : ℕ, ∀ x ∈ X.piece d, q x ∈ C.piece d) ∧
        (∀ x ∈ KX, ∃ y ∈ KC, (y : C.Carrier) = q (x : X.Carrier)) ∧
        (∀ z : X.Carrier, q z = 0 ↔ (∏ i : Fin k, (R i : X.Carrier)) * z = 0)
  | 0, n_rem, N, hN, X, KX, hTC, hCone, hOrient, R, _ => by
    subst hN
    refine ⟨X, KX, AlgHom.id ℝ X.Carrier, hTC, hCone, hOrient, Function.surjective_id,
      fun _ _ hx => hx, fun x hx => ⟨x, hx, rfl⟩, fun z => ?_⟩
    simp
  | k + 1, n_rem, N, hN, X, KX, hTC, hCone, hOrient, R, hR => by
    have hN' : N = (n_rem + k) + 1 := by omega
    subst hN'
    let RL : X.piece 1 := R (Fin.last k)
    have hRL : RL ∈ KX := hR (Fin.last k)
    have hpos : 0 < X.deg ((RL : X.Carrier) ^ ((n_rem + k) + 1)) :=
      deg_pow_pos_of_hardLefschetz X hCone.2.1 hOrient (hAllHL _ X KX hTC) hRL
    let X' := cutGPDA X RL hpos
    let KX' := cutCone X RL KX hpos
    have hTC' : TensorCutClosure A₀ KA₀ (n_rem + k) X' KX' :=
      TensorCutClosure.cut RL X' KX' hTC hRL (isHyperplaneCutGPDA_cutGPDA X RL KX hpos)
    have hCone' : IsOpenConvexCone KX' := isOpenConvexCone_cutCone X RL hCone hpos
    let M₀' : X'.piece 1 := cutPieceOneMap X RL hpos RL
    have hM₀'_mem : M₀' ∈ KX' := ⟨RL, hRL, rfl⟩
    have hM₀'_pos : 0 < X'.deg ((M₀' : X'.Carrier) ^ (n_rem + k)) := by
      change 0 < cutDeg X RL ((cutMk X RL (RL : X.Carrier)) ^ (n_rem + k))
      rw [← map_pow, cutDeg_mk, ← pow_succ']
      exact hpos
    let R' : Fin k → X'.piece 1 := fun i => cutPieceOneMap X RL hpos (R i.castSucc)
    have hR' : ∀ i : Fin k, R' i ∈ KX' := fun i => ⟨R i.castSucc, hR i.castSucc, rfl⟩
    rcases exists_iterated_cut_gpda hAllHL k n_rem (n_rem + k) rfl X' KX' hTC' hCone'
        ⟨M₀', hM₀'_mem, hM₀'_pos⟩ R' hR' with
      ⟨C, KC, q₀, hTC_C, hCone_C, hOrient_C, hq₀_surj, hq₀_piece, hq₀_cone, hq₀_ker⟩
    let cutHom : X.Carrier →ₐ[ℝ] X'.Carrier := cutMk X RL
    refine ⟨C, KC, q₀.comp cutHom, hTC_C, hCone_C, hOrient_C,
      hq₀_surj.comp Ideal.Quotient.mk_surjective, ?_, ?_, ?_⟩
    · intro d x hx
      exact hq₀_piece d (cutMk X RL x) ⟨x, hx, rfl⟩
    · intro x hx
      exact hq₀_cone (cutPieceOneMap X RL hpos x) ⟨x, hx, rfl⟩
    · intro z
      change q₀ (cutHom z) = 0 ↔ _
      rw [hq₀_ker]
      have hprod' : (∏ i : Fin k, (R' i : X'.Carrier)) * cutHom z =
          cutHom ((∏ i : Fin k, (R i.castSucc : X.Carrier)) * z) := by
        change (∏ i : Fin k, cutHom (R i.castSucc : X.Carrier)) * cutHom z = _
        rw [← map_prod, ← map_mul]
      rw [hprod']
      change cutMk X RL ((∏ i : Fin k, (R i.castSucc : X.Carrier)) * z) = 0 ↔
        (∏ i : Fin (k + 1), (R i : X.Carrier)) * z = 0
      rw [cutMk_eq_zero_iff, Fin.prod_univ_castSucc,
        mul_comm (∏ i : Fin k, (R i.castSucc : X.Carrier)) (RL : X.Carrier), mul_assoc]

/-- Converse to `exists_real_imag_eigenvector_of_not_hasRealSpectrum`: a nonzero real/imaginary
eigenvector pair with nonreal eigenvalue `μ` certifies `¬ HasRealSpectrum F`. -/
theorem not_hasRealSpectrum_of_csmulPair {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (F : W →ₗ[ℝ] W) (w : W × W) (hw_ne : w ≠ 0)
    (μ : ℂ) (hμ_im : μ.im ≠ 0) (heig : (F w.1, F w.2) = csmulPair μ w) :
    ¬ HasRealSpectrum F := by
  classical
  intro hReal
  let d := Module.finrank ℝ W
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b F
  let Mℂ : Matrix (Fin d) (Fin d) ℂ := M.map (algebraMap ℝ ℂ)
  let v : Fin d → ℂ := fun i => ⟨b.equivFun w.1 i, b.equivFun w.2 i⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hw_ne
    have hw1 : w.1 = 0 := by
      apply b.equivFun.injective
      rw [map_zero]
      ext i
      have hvi : (v i).re = 0 := congrArg Complex.re (congrFun hv0 i)
      exact hvi
    have hw2 : w.2 = 0 := by
      apply b.equivFun.injective
      rw [map_zero]
      ext i
      have hvi : (v i).im = 0 := congrArg Complex.im (congrFun hv0 i)
      exact hvi
    exact Prod.ext hw1 hw2
  have hFw1 : F w.1 = μ.re • w.1 - μ.im • w.2 := congrArg Prod.fst heig
  have hFw2 : F w.2 = μ.im • w.1 + μ.re • w.2 := congrArg Prod.snd heig
  have hMv : Mℂ.mulVec v = μ • v := by
    ext i
    have hM_re : (Mℂ.mulVec v i).re = M.mulVec (b.equivFun w.1) i := by
      simp [Mℂ, v, Matrix.mulVec, dotProduct]
    have hM_im : (Mℂ.mulVec v i).im = M.mulVec (b.equivFun w.2) i := by
      simp [Mℂ, v, Matrix.mulVec, dotProduct]
    have h1 : M.mulVec (b.equivFun w.1) i = b.equivFun (F w.1) i :=
      congrFun (LinearMap.toMatrix_mulVec_repr b b F w.1) i
    have h2 : M.mulVec (b.equivFun w.2) i = b.equivFun (F w.2) i :=
      congrFun (LinearMap.toMatrix_mulVec_repr b b F w.2) i
    apply Complex.ext
    · rw [hM_re, h1, hFw1, map_sub, map_smul, map_smul]
      simp [v, Complex.mul_re]
    · rw [hM_im, h2, hFw2, map_add, map_smul, map_smul]
      simp [v, Complex.mul_im, add_comm]
  let A : Matrix (Fin d) (Fin d) ℂ := Matrix.scalar (Fin d) μ - Mℂ
  have hAv : A.mulVec v = 0 := by
    ext i
    have hi := congrFun hMv i
    have hsc : (Matrix.scalar (Fin d) μ).mulVec v i = μ * v i := by
      simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
    change (Matrix.scalar (Fin d) μ - Mℂ).mulVec v i = 0
    rw [Matrix.sub_mulVec, Pi.sub_apply, hsc, hi, Pi.smul_apply, smul_eq_mul, sub_self]
  have hdet0 : A.det = 0 := by
    by_contra hdet_ne
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
    have hv0 : v = 0 := by
      calc
        v = (1 : Matrix (Fin d) (Fin d) ℂ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (A⁻¹ * A).mulVec v := by rw [hinv]
        _ = A⁻¹.mulVec (A.mulVec v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
        _ = A⁻¹.mulVec 0 := by rw [hAv]
        _ = 0 := Matrix.mulVec_zero A⁻¹
    exact hv_ne hv0
  have hroot : Polynomial.aeval μ F.charpoly = 0 := by
    rw [← LinearMap.charpoly_toMatrix F b, Polynomial.aeval_def, ← Polynomial.eval_map,
      ← Matrix.charpoly_map, Matrix.eval_charpoly]
    exact hdet0
  exact hμ_im (hReal μ hroot)

/-- Openness of `K` in `moduleTopology ℝ V` provides a uniform `ε₀ > 0` keeping finitely many
rays `L₀ + ε • D i` inside `K` for `|ε| < ε₀`. -/
theorem exists_pos_eps_mem_open_cone {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : Set V} (hK : IsOpenConvexCone K) {L₀ : V} (hL₀ : L₀ ∈ K)
    {k : ℕ} (D : Fin k → V) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ → ∀ i : Fin k, L₀ + ε • D i ∈ K := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have _ : IsModuleTopology ℝ V := ⟨rfl⟩
  have _ : ContinuousAdd V := ModuleTopology.continuousAdd ℝ V
  have _ : ContinuousSMul ℝ V := ModuleTopology.continuousSMul ℝ V
  let g : Fin k → (ℝ → V) := fun i t => L₀ + t • D i
  have hg_cont : ∀ i : Fin k, Continuous (g i) := fun _ =>
    continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := ⋂ i : Fin k, (g i) ⁻¹' K
  have hS_open : IsOpen S :=
    isOpen_iInter_of_finite fun i => hK.1.preimage (hg_cont i)
  have h0_mem : (0 : ℝ) ∈ S := by
    simp only [S, Set.mem_iInter, Set.mem_preimage, g, zero_smul, add_zero]
    exact fun _ => hL₀
  rcases Metric.isOpen_iff.mp hS_open 0 h0_mem with ⟨ε₀, hε₀_pos, hball⟩
  refine ⟨ε₀, hε₀_pos, fun ε hε i => ?_⟩
  have hmem : ε ∈ S := hball (by simpa [Real.dist_eq] using hε)
  exact (Set.mem_iInter.mp hmem) i

theorem isTwoDegreeDirection_zero {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U) :
    IsTwoDegreeDirection S 0 0 := by
  intro u
  simp

theorem isTwoDegreeDirection_neg {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U) {D : S.X.piece 1} {T : U →ₗ[ℝ] U}
    (h : IsTwoDegreeDirection S D T) :
    IsTwoDegreeDirection S (-D) (-T) := by
  have h1 := isTwoDegreeDirection_linear_comb S h (isTwoDegreeDirection_zero S) (-1) 0
  have hD : (-1 : ℝ) • D + (0 : ℝ) • (0 : S.X.piece 1) = -D := by module
  have hT : (-1 : ℝ) • T + (0 : ℝ) • (0 : U →ₗ[ℝ] U) = -T := by module
  rwa [hD, hT] at h1

theorem isTwoDegreeDirection_finset_sum {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U) {ι : Type*} (s : Finset ι)
    (D : ι → S.X.piece 1) (T : ι → (U →ₗ[ℝ] U))
    (h : ∀ j ∈ s, IsTwoDegreeDirection S (D j) (T j)) :
    IsTwoDegreeDirection S (∑ j ∈ s, D j) (∑ j ∈ s, T j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isTwoDegreeDirection_zero S
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s')
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa using isTwoDegreeDirection_linear_comb S h1 h2 1 1

/-- Under `hAllHL`, multiplication by `S.L₀` composed with `S.emb` is injective on `U`. -/
theorem L₀_mul_emb_injective {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    (hAllHL : ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
      TensorCutClosure A₀ KA₀ m C KC → SatisfiesHardLefschetz C KC)
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U) :
    Function.Injective
      ((LinearMap.mulLeft ℝ (S.L₀ : S.X.Carrier)).comp
        ((S.X.piece S.d).subtype.comp S.emb)) := by
  intro u₁ u₂ h12
  have hsub : (S.L₀ : S.X.Carrier) * (S.emb (u₁ - u₂) : S.X.Carrier) = 0 := by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.mulLeft_apply] at h12
    rw [map_sub, AddSubgroupClass.coe_sub, mul_sub, h12, sub_self]
  have hHL := hAllHL (2 * S.d + 1) S.X S.KX S.in_closure S.d (by omega) S.L₀ S.L₀_mem
  have hpow : (S.L₀ : S.X.Carrier) ^ ((2 * S.d + 1) - 2 * S.d) *
      (S.emb (u₁ - u₂) : S.X.Carrier) = 0 := by
    have h1 : (2 * S.d + 1) - 2 * S.d = 1 := by omega
    rw [h1, pow_one]
    exact hsub
  have hemb0 : (S.emb (u₁ - u₂) : S.X.Carrier) = 0 :=
    hHL.2.1 _ (S.emb (u₁ - u₂)).2 hpow
  have h0 : S.emb (u₁ - u₂) = S.emb 0 := by
    rw [map_zero]
    exact Subtype.ext hemb0
  exact sub_eq_zero.mp (S.emb_injective h0)

/-- 3-factor tensor constructor `(x₁, x₂, x₃) ↦ x₁ ⊗ (x₂ ⊗ x₃)` typed directly in
`(tensorGPDA G₁ (tensorGPDA G₂ G₃)).Carrier`. -/
noncomputable def tmulZ3 {n₁ n₂ n₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    (x₁ : G₁.Carrier) (x₂ : G₂.Carrier) (x₃ : G₃.Carrier) :
    (tensorGPDA G₁ (tensorGPDA G₂ G₃)).Carrier :=
  x₁ ⊗ₜ[ℝ] ((x₂ ⊗ₜ[ℝ] x₃ : (tensorGPDA G₂ G₃).Carrier))

/-- 3-factor tensor embedding `(u₁ ⊗ u₂) ↦ f₁ u₁ ⊗ (f₂ u₂ ⊗ p)` into `G₁ ⊗ (G₂ ⊗ G₃)`. -/
noncomputable def embedZ3 {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    {n₁ n₂ n₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    (f₁ : U₁ →ₗ[ℝ] G₁.Carrier) (f₂ : U₂ →ₗ[ℝ] G₂.Carrier) (p : G₃.Carrier) :
    (U₁ ⊗[ℝ] U₂) →ₗ[ℝ] (tensorGPDA G₁ (tensorGPDA G₂ G₃)).Carrier :=
  TensorProduct.map f₁ (((TensorProduct.mk ℝ G₂.Carrier G₃.Carrier).flip p).comp f₂)

@[simp]
theorem embedZ3_tmul {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    {n₁ n₂ n₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    (f₁ : U₁ →ₗ[ℝ] G₁.Carrier) (f₂ : U₂ →ₗ[ℝ] G₂.Carrier) (p : G₃.Carrier)
    (u₁ : U₁) (u₂ : U₂) :
    embedZ3 G₁ G₂ G₃ f₁ f₂ p (u₁ ⊗ₜ[ℝ] u₂) = tmulZ3 G₁ G₂ G₃ (f₁ u₁) (f₂ u₂) p :=
  rfl

@[simp]
theorem embedZ3_zero_p {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    {n₁ n₂ n₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    (f₁ : U₁ →ₗ[ℝ] G₁.Carrier) (f₂ : U₂ →ₗ[ℝ] G₂.Carrier) (w : U₁ ⊗[ℝ] U₂) :
    embedZ3 G₁ G₂ G₃ f₁ f₂ (0 : G₃.Carrier) w = 0 := by
  have h : embedZ3 G₁ G₂ G₃ f₁ f₂ (0 : G₃.Carrier) = 0 := by
    refine TensorProduct.ext' fun u₁ u₂ => ?_
    change (f₁ u₁) ⊗ₜ[ℝ] ((f₂ u₂) ⊗ₜ[ℝ] (0 : G₃.Carrier)) = 0
    rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  exact LinearMap.congr_fun h w

theorem embedZ3_injective {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    {n₁ n₂ n₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    {f₁ : U₁ →ₗ[ℝ] G₁.Carrier} {f₂ : U₂ →ₗ[ℝ] G₂.Carrier}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {p : G₃.Carrier} (φ₃ : G₃.Carrier →ₗ[ℝ] ℝ) (hp : φ₃ p ≠ 0) :
    Function.Injective (embedZ3 G₁ G₂ G₃ f₁ f₂ p) := by
  rcases f₁.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf₁) with ⟨g₁, hg₁⟩
  rcases f₂.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf₂) with ⟨g₂, hg₂⟩
  let Ψ₂₃ : (tensorGPDA G₂ G₃).Carrier →ₗ[ℝ] U₂ :=
    (TensorProduct.rid ℝ U₂).toLinearMap.comp (TensorProduct.map g₂ ((1 / φ₃ p) • φ₃))
  let Ψ : (tensorGPDA G₁ (tensorGPDA G₂ G₃)).Carrier →ₗ[ℝ] (U₁ ⊗[ℝ] U₂) :=
    TensorProduct.map g₁ Ψ₂₃
  have hleft : Ψ.comp (embedZ3 G₁ G₂ G₃ f₁ f₂ p) = LinearMap.id := by
    refine TensorProduct.ext' fun u₁ u₂ => ?_
    have h1 : g₁ (f₁ u₁) = u₁ := LinearMap.congr_fun hg₁ u₁
    have h2 : g₂ (f₂ u₂) = u₂ := LinearMap.congr_fun hg₂ u₂
    change (g₁ (f₁ u₁)) ⊗ₜ[ℝ] ((TensorProduct.rid ℝ U₂)
      ((g₂ (f₂ u₂)) ⊗ₜ[ℝ] (((1 / φ₃ p) * φ₃ p)))) = u₁ ⊗ₜ[ℝ] u₂
    rw [one_div_mul_cancel hp, h1, h2, TensorProduct.rid_tmul, one_smul]
  intro w₁ w₂ h12
  have h := congrArg Ψ h12
  simpa using (LinearMap.congr_fun hleft w₁).symm.trans (h.trans (LinearMap.congr_fun hleft w₂))

theorem embedZ3_mem_piece {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    {n₁ n₂ n₃ d₁ d₂ d₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    (f₁ : U₁ →ₗ[ℝ] G₁.Carrier) (f₂ : U₂ →ₗ[ℝ] G₂.Carrier) (p : G₃.Carrier)
    (hf₁ : ∀ u₁ : U₁, f₁ u₁ ∈ G₁.piece d₁)
    (hf₂ : ∀ u₂ : U₂, f₂ u₂ ∈ G₂.piece d₂)
    (hp : p ∈ G₃.piece d₃) (w : U₁ ⊗[ℝ] U₂) :
    embedZ3 G₁ G₂ G₃ f₁ f₂ p w ∈
      (tensorGPDA G₁ (tensorGPDA G₂ G₃)).piece (d₁ + (d₂ + d₃)) := by
  have htop : (⊤ : Submodule ℝ (U₁ ⊗[ℝ] U₂)) ≤
      ((tensorGPDA G₁ (tensorGPDA G₂ G₃)).piece (d₁ + (d₂ + d₃))).comap
        (embedZ3 G₁ G₂ G₃ f₁ f₂ p) := by
    rw [← TensorProduct.span_tmul_eq_top, Submodule.span_le]
    rintro _ ⟨u₁, u₂, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, embedZ3_tmul]
    have h23 : ((f₂ u₂) ⊗ₜ[ℝ] p : (tensorGPDA G₂ G₃).Carrier) ∈
        (tensorGPDA G₂ G₃).piece (d₂ + d₃) :=
      tmul_mem_tensorPiece G₂ G₃ (hf₂ u₂) hp
    exact tmul_mem_tensorPiece G₁ (tensorGPDA G₂ G₃) (hf₁ u₁) h23
  exact htop Submodule.mem_top

/-- Degree-`1` sum element `a ⊗ 1 ⊗ 1 + 1 ⊗ b ⊗ 1 + 1 ⊗ 1 ⊗ c` in `G₁ ⊗ (G₂ ⊗ G₃)`. -/
noncomputable def mkZ3 {n₁ n₂ n₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    (a : G₁.piece 1) (b : G₂.piece 1) (c : G₃.piece 1) :
    (tensorGPDA G₁ (tensorGPDA G₂ G₃)).piece 1 :=
  tensorOneSumMap G₁ (tensorGPDA G₂ G₃) (a, tensorOneSumMap G₂ G₃ (b, c))

theorem mkZ3_mem_cone {n₁ n₂ n₃ : ℕ}
    {G₁ : GradedPoincareDualityAlgebra n₁}
    {G₂ : GradedPoincareDualityAlgebra n₂}
    {G₃ : GradedPoincareDualityAlgebra n₃}
    {K₁ : Set (G₁.piece 1)} {K₂ : Set (G₂.piece 1)} {K₃ : Set (G₃.piece 1)}
    {a : G₁.piece 1} {b : G₂.piece 1} {c : G₃.piece 1}
    (ha : a ∈ K₁) (hb : b ∈ K₂) (hc : c ∈ K₃) :
    mkZ3 G₁ G₂ G₃ a b c ∈
      tensorCone G₁ (tensorGPDA G₂ G₃) K₁ (tensorCone G₂ G₃ K₂ K₃) :=
  ⟨a, ha, tensorOneSumMap G₂ G₃ (b, c),
    ⟨b, hb, c, hc, tensorOneSumMap_coe G₂ G₃ (b, c)⟩,
    tensorOneSumMap_coe G₁ (tensorGPDA G₂ G₃) (a, tensorOneSumMap G₂ G₃ (b, c))⟩

private noncomputable def tmulGPDA {m₁ m₂ : ℕ}
    (X₁ : GradedPoincareDualityAlgebra m₁) (X₂ : GradedPoincareDualityAlgebra m₂)
    (y₁ : X₁.Carrier) (y₂ : X₂.Carrier) : (tensorGPDA X₁ X₂).Carrier :=
  y₁ ⊗ₜ[ℝ] y₂

private theorem tmulGPDA_add_right {m₁ m₂ : ℕ}
    (X₁ : GradedPoincareDualityAlgebra m₁) (X₂ : GradedPoincareDualityAlgebra m₂)
    (y₁ : X₁.Carrier) (y₂ y₂' : X₂.Carrier) :
    tmulGPDA X₁ X₂ y₁ (y₂ + y₂') = tmulGPDA X₁ X₂ y₁ y₂ + tmulGPDA X₁ X₂ y₁ y₂' :=
  TensorProduct.tmul_add y₁ y₂ y₂'

private theorem tensorOneSumMap_mul_tmul {m₁ m₂ : ℕ}
    (X₁ : GradedPoincareDualityAlgebra m₁) (X₂ : GradedPoincareDualityAlgebra m₂)
    (u : X₁.piece 1) (v : X₂.piece 1) (y₁ : X₁.Carrier) (y₂ : X₂.Carrier) :
    (tensorOneSumMap X₁ X₂ (u, v) : (tensorGPDA X₁ X₂).Carrier) * tmulGPDA X₁ X₂ y₁ y₂ =
      tmulGPDA X₁ X₂ ((u : X₁.Carrier) * y₁) y₂ +
        tmulGPDA X₁ X₂ y₁ ((v : X₂.Carrier) * y₂) := by
  have h : ∀ w : X₁.Carrier ⊗[ℝ] X₂.Carrier,
      w = (u : X₁.Carrier) ⊗ₜ[ℝ] (1 : X₂.Carrier) + (1 : X₁.Carrier) ⊗ₜ[ℝ] (v : X₂.Carrier) →
      w * (y₁ ⊗ₜ[ℝ] y₂) =
        ((u : X₁.Carrier) * y₁) ⊗ₜ[ℝ] y₂ + y₁ ⊗ₜ[ℝ] ((v : X₂.Carrier) * y₂) := by
    intro w hw
    rw [hw, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, one_mul]
  exact h (@id (X₁.Carrier ⊗[ℝ] X₂.Carrier) (tensorOneSumMap X₁ X₂ (u, v) : (tensorGPDA X₁ X₂).Carrier))
    (tensorOneSumMap_coe X₁ X₂ (u, v))

theorem mkZ3_mul_tmul {n₁ n₂ n₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    (a : G₁.piece 1) (b : G₂.piece 1) (c : G₃.piece 1)
    (x₁ : G₁.Carrier) (x₂ : G₂.Carrier) (x₃ : G₃.Carrier) :
    (mkZ3 G₁ G₂ G₃ a b c : (tensorGPDA G₁ (tensorGPDA G₂ G₃)).Carrier) *
        tmulZ3 G₁ G₂ G₃ x₁ x₂ x₃ =
      tmulZ3 G₁ G₂ G₃ ((a : G₁.Carrier) * x₁) x₂ x₃ +
      tmulZ3 G₁ G₂ G₃ x₁ ((b : G₂.Carrier) * x₂) x₃ +
      tmulZ3 G₁ G₂ G₃ x₁ x₂ ((c : G₃.Carrier) * x₃) := by
  let Y := tensorGPDA G₂ G₃
  change (tensorOneSumMap G₁ Y (a, tensorOneSumMap G₂ G₃ (b, c)) : (tensorGPDA G₁ Y).Carrier) *
      tmulGPDA G₁ Y x₁ (tmulGPDA G₂ G₃ x₂ x₃) =
    (tmulGPDA G₁ Y ((a : G₁.Carrier) * x₁) (tmulGPDA G₂ G₃ x₂ x₃) +
      tmulGPDA G₁ Y x₁ (tmulGPDA G₂ G₃ ((b : G₂.Carrier) * x₂) x₃)) +
      tmulGPDA G₁ Y x₁ (tmulGPDA G₂ G₃ x₂ ((c : G₃.Carrier) * x₃))
  rw [tensorOneSumMap_mul_tmul G₁ Y a (tensorOneSumMap G₂ G₃ (b, c)) x₁ (tmulGPDA G₂ G₃ x₂ x₃),
    tensorOneSumMap_mul_tmul G₂ G₃ b c x₂ x₃, tmulGPDA_add_right]
  abel

noncomputable def embSub {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U) : U →ₗ[ℝ] S.X.Carrier :=
  (S.X.piece S.d).subtype.comp S.emb

noncomputable def L₀EmbSub {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U) : U →ₗ[ℝ] S.X.Carrier :=
  (LinearMap.mulLeft ℝ (S.L₀ : S.X.Carrier)).comp (embSub S)

noncomputable def tMapL {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (A : U₁ →ₗ[ℝ] U₁) : (U₁ ⊗[ℝ] U₂) →ₗ[ℝ] (U₁ ⊗[ℝ] U₂) :=
  TensorProduct.map A LinearMap.id

noncomputable def tMapR {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (B : U₂ →ₗ[ℝ] U₂) : (U₁ ⊗[ℝ] U₂) →ₗ[ℝ] (U₁ ⊗[ℝ] U₂) :=
  TensorProduct.map LinearMap.id B

theorem tMap_zero_left {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (B : U₂ →ₗ[ℝ] U₂) :
    TensorProduct.map (0 : U₁ →ₗ[ℝ] U₁) B = 0 :=
  TensorProduct.ext' fun _ _ => by simp

theorem tMap_zero_right {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (A : U₁ →ₗ[ℝ] U₁) :
    TensorProduct.map A (0 : U₂ →ₗ[ℝ] U₂) = 0 :=
  TensorProduct.ext' fun _ _ => by simp

theorem tMap_add_left {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (A₁ A₂ : U₁ →ₗ[ℝ] U₁) (B : U₂ →ₗ[ℝ] U₂) :
    TensorProduct.map (A₁ + A₂) B = TensorProduct.map A₁ B + TensorProduct.map A₂ B :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.add_tmul]

theorem tMap_add_right {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (A : U₁ →ₗ[ℝ] U₁) (B₁ B₂ : U₂ →ₗ[ℝ] U₂) :
    TensorProduct.map A (B₁ + B₂) = TensorProduct.map A B₁ + TensorProduct.map A B₂ :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_add]

theorem tMap_smul_left {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (c : ℝ) (A : U₁ →ₗ[ℝ] U₁) (B : U₂ →ₗ[ℝ] U₂) :
    TensorProduct.map (c • A) B = c • TensorProduct.map A B :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.smul_tmul']

theorem tMap_smul_right {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (c : ℝ) (A : U₁ →ₗ[ℝ] U₁) (B : U₂ →ₗ[ℝ] U₂) :
    TensorProduct.map A (c • B) = c • TensorProduct.map A B :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_smul]

theorem tMapL_finset_sum {U₁ U₂ ι : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (s : Finset ι) (A : ι → (U₁ →ₗ[ℝ] U₁)) :
    tMapL (U₂ := U₂) (∑ i ∈ s, A i) = ∑ i ∈ s, tMapL (U₂ := U₂) (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tMap_zero_left LinearMap.id
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact tMap_add_left (A a) (∑ i ∈ s', A i) LinearMap.id

theorem tMapR_finset_sum {U₁ U₂ ι : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (s : Finset ι) (B : ι → (U₂ →ₗ[ℝ] U₂)) :
    tMapR (U₁ := U₁) (∑ i ∈ s, B i) = ∑ i ∈ s, tMapR (U₁ := U₁) (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tMap_zero_right LinearMap.id
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact tMap_add_right LinearMap.id (B a) (∑ i ∈ s', B i)

theorem tMapL_comp_tMapR {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (A : U₁ →ₗ[ℝ] U₁) (B : U₂ →ₗ[ℝ] U₂) :
    (tMapL A).comp (tMapR B) = TensorProduct.map A B :=
  TensorProduct.ext' fun _ _ => rfl

theorem tMapR_comp_tMapL {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (A : U₁ →ₗ[ℝ] U₁) (B : U₂ →ₗ[ℝ] U₂) :
    (tMapR B).comp (tMapL A) = TensorProduct.map A B :=
  TensorProduct.ext' fun _ _ => rfl

@[simp]
theorem tmulZ3_zero_left {n₁ n₂ n₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    (x₂ : G₂.Carrier) (x₃ : G₃.Carrier) :
    tmulZ3 G₁ G₂ G₃ 0 x₂ x₃ = 0 := by
  change (0 : G₁.Carrier) ⊗ₜ[ℝ] ((x₂ ⊗ₜ[ℝ] x₃ : (tensorGPDA G₂ G₃).Carrier)) = 0
  rw [TensorProduct.zero_tmul]

@[simp]
theorem tmulZ3_zero_mid {n₁ n₂ n₃ : ℕ}
    (G₁ : GradedPoincareDualityAlgebra n₁)
    (G₂ : GradedPoincareDualityAlgebra n₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    (x₁ : G₁.Carrier) (x₃ : G₃.Carrier) :
    tmulZ3 G₁ G₂ G₃ x₁ 0 x₃ = 0 := by
  change x₁ ⊗ₜ[ℝ] (((0 : G₂.Carrier) ⊗ₜ[ℝ] x₃ : (tensorGPDA G₂ G₃).Carrier)) = 0
  have h0 : ((0 : G₂.Carrier) ⊗ₜ[ℝ] x₃ : (tensorGPDA G₂ G₃).Carrier) = 0 :=
    TensorProduct.zero_tmul _ x₃
  rw [h0, TensorProduct.tmul_zero]

theorem mkZ3_mul_00 {n₀ n₃ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (S₁ : TwoDegreeSummand A₀ KA₀ U₁) (S₂ : TwoDegreeSummand A₀ KA₀ U₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    {H₁ : S₁.X.piece 1} {A : U₁ →ₗ[ℝ] U₁} (hA : IsTwoDegreeDirection S₁ H₁ A)
    {H₂ : S₂.X.piece 1} {B : U₂ →ₗ[ℝ] U₂} (hB : IsTwoDegreeDirection S₂ H₂ B)
    (c : G₃.piece 1) (p : G₃.Carrier) (w : U₁ ⊗[ℝ] U₂) :
    (mkZ3 S₁.X S₂.X G₃ H₁ H₂ c : (tensorGPDA S₁.X (tensorGPDA S₂.X G₃)).Carrier) *
        embedZ3 S₁.X S₂.X G₃ (embSub S₁) (embSub S₂) p w =
      embedZ3 S₁.X S₂.X G₃ (embSub S₁) (embSub S₂) ((c : G₃.Carrier) * p) w +
      embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (embSub S₂) p (tMapL A w) +
      embedZ3 S₁.X S₂.X G₃ (embSub S₁) (L₀EmbSub S₂) p (tMapR B w) := by
  let lhs := (LinearMap.mulLeft ℝ
    (mkZ3 S₁.X S₂.X G₃ H₁ H₂ c : (tensorGPDA S₁.X (tensorGPDA S₂.X G₃)).Carrier)).comp
    (embedZ3 S₁.X S₂.X G₃ (embSub S₁) (embSub S₂) p)
  let rhs := embedZ3 S₁.X S₂.X G₃ (embSub S₁) (embSub S₂) ((c : G₃.Carrier) * p) +
    (embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (embSub S₂) p).comp (tMapL A) +
    (embedZ3 S₁.X S₂.X G₃ (embSub S₁) (L₀EmbSub S₂) p).comp (tMapR B)
  have heq : lhs = rhs := by
    refine TensorProduct.ext' fun u₁ u₂ => ?_
    simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
      tMapL, tMapR, TensorProduct.map_tmul, LinearMap.id_apply, embedZ3_tmul, mkZ3_mul_tmul]
    dsimp [embSub, L₀EmbSub]
    rw [hA u₁, hB u₂]
    abel
  exact LinearMap.congr_fun heq w

theorem mkZ3_mul_10 {n₀ n₃ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (S₁ : TwoDegreeSummand A₀ KA₀ U₁) (S₂ : TwoDegreeSummand A₀ KA₀ U₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    {H₁ : S₁.X.piece 1} {A : U₁ →ₗ[ℝ] U₁} (hA : IsTwoDegreeDirection S₁ H₁ A)
    {H₂ : S₂.X.piece 1} {B : U₂ →ₗ[ℝ] U₂} (hB : IsTwoDegreeDirection S₂ H₂ B)
    (c : G₃.piece 1) (p : G₃.Carrier) (w : U₁ ⊗[ℝ] U₂) :
    (mkZ3 S₁.X S₂.X G₃ H₁ H₂ c : (tensorGPDA S₁.X (tensorGPDA S₂.X G₃)).Carrier) *
        embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (embSub S₂) p w =
      embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (embSub S₂) ((c : G₃.Carrier) * p) w +
      embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) p (tMapR B w) := by
  let lhs := (LinearMap.mulLeft ℝ
    (mkZ3 S₁.X S₂.X G₃ H₁ H₂ c : (tensorGPDA S₁.X (tensorGPDA S₂.X G₃)).Carrier)).comp
    (embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (embSub S₂) p)
  let rhs := embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (embSub S₂) ((c : G₃.Carrier) * p) +
    (embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) p).comp (tMapR B)
  have heq : lhs = rhs := by
    refine TensorProduct.ext' fun u₁ u₂ => ?_
    simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
      tMapR, TensorProduct.map_tmul, LinearMap.id_apply, embedZ3_tmul, mkZ3_mul_tmul]
    dsimp [embSub, L₀EmbSub]
    have hann1 := two_step_ann_of_isTwoDegreeDirection S₁ hA (isTwoDegreeDirection_L₀ S₁) u₁
    rw [hann1, tmulZ3_zero_left, zero_add, hB u₂]
    abel
  exact LinearMap.congr_fun heq w

theorem mkZ3_mul_01 {n₀ n₃ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (S₁ : TwoDegreeSummand A₀ KA₀ U₁) (S₂ : TwoDegreeSummand A₀ KA₀ U₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    {H₁ : S₁.X.piece 1} {A : U₁ →ₗ[ℝ] U₁} (hA : IsTwoDegreeDirection S₁ H₁ A)
    {H₂ : S₂.X.piece 1} {B : U₂ →ₗ[ℝ] U₂} (hB : IsTwoDegreeDirection S₂ H₂ B)
    (c : G₃.piece 1) (p : G₃.Carrier) (w : U₁ ⊗[ℝ] U₂) :
    (mkZ3 S₁.X S₂.X G₃ H₁ H₂ c : (tensorGPDA S₁.X (tensorGPDA S₂.X G₃)).Carrier) *
        embedZ3 S₁.X S₂.X G₃ (embSub S₁) (L₀EmbSub S₂) p w =
      embedZ3 S₁.X S₂.X G₃ (embSub S₁) (L₀EmbSub S₂) ((c : G₃.Carrier) * p) w +
      embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) p (tMapL A w) := by
  let lhs := (LinearMap.mulLeft ℝ
    (mkZ3 S₁.X S₂.X G₃ H₁ H₂ c : (tensorGPDA S₁.X (tensorGPDA S₂.X G₃)).Carrier)).comp
    (embedZ3 S₁.X S₂.X G₃ (embSub S₁) (L₀EmbSub S₂) p)
  let rhs := embedZ3 S₁.X S₂.X G₃ (embSub S₁) (L₀EmbSub S₂) ((c : G₃.Carrier) * p) +
    (embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) p).comp (tMapL A)
  have heq : lhs = rhs := by
    refine TensorProduct.ext' fun u₁ u₂ => ?_
    simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
      tMapL, TensorProduct.map_tmul, LinearMap.id_apply, embedZ3_tmul, mkZ3_mul_tmul]
    dsimp [embSub, L₀EmbSub]
    have hann2 := two_step_ann_of_isTwoDegreeDirection S₂ hB (isTwoDegreeDirection_L₀ S₂) u₂
    rw [hann2, tmulZ3_zero_mid, add_zero, hA u₁]
    abel
  exact LinearMap.congr_fun heq w

theorem mkZ3_mul_11 {n₀ n₃ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (S₁ : TwoDegreeSummand A₀ KA₀ U₁) (S₂ : TwoDegreeSummand A₀ KA₀ U₂)
    (G₃ : GradedPoincareDualityAlgebra n₃)
    {H₁ : S₁.X.piece 1} {A : U₁ →ₗ[ℝ] U₁} (hA : IsTwoDegreeDirection S₁ H₁ A)
    {H₂ : S₂.X.piece 1} {B : U₂ →ₗ[ℝ] U₂} (hB : IsTwoDegreeDirection S₂ H₂ B)
    (c : G₃.piece 1) (p : G₃.Carrier) (w : U₁ ⊗[ℝ] U₂) :
    (mkZ3 S₁.X S₂.X G₃ H₁ H₂ c : (tensorGPDA S₁.X (tensorGPDA S₂.X G₃)).Carrier) *
        embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) p w =
      embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) ((c : G₃.Carrier) * p) w := by
  let lhs := (LinearMap.mulLeft ℝ
    (mkZ3 S₁.X S₂.X G₃ H₁ H₂ c : (tensorGPDA S₁.X (tensorGPDA S₂.X G₃)).Carrier)).comp
    (embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) p)
  let rhs := embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) ((c : G₃.Carrier) * p)
  have heq : lhs = rhs := by
    refine TensorProduct.ext' fun u₁ u₂ => ?_
    simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.mulLeft_apply, embedZ3_tmul, mkZ3_mul_tmul]
    dsimp [embSub, L₀EmbSub]
    have hann1 := two_step_ann_of_isTwoDegreeDirection S₁ hA (isTwoDegreeDirection_L₀ S₁) u₁
    have hann2 := two_step_ann_of_isTwoDegreeDirection S₂ hB (isTwoDegreeDirection_L₀ S₂) u₂
    rw [hann1, hann2, tmulZ3_zero_left, tmulZ3_zero_mid, zero_add, zero_add]
  exact LinearMap.congr_fun heq w

/-- Exact `(s + 2)`-fold product expansion on `S₁.X ⊗ (S₂.X ⊗ G₃)`. -/
theorem prod_mkZ3_mul_00 {n₀ n₃ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (S₁ : TwoDegreeSummand A₀ KA₀ U₁) (S₂ : TwoDegreeSummand A₀ KA₀ U₂)
    (G₃ : GradedPoincareDualityAlgebra n₃) (c : G₃.piece 1) :
    ∀ (s : ℕ)
      (H₁ : Fin (s + 2) → S₁.X.piece 1) (A : Fin (s + 2) → (U₁ →ₗ[ℝ] U₁))
      (H₂ : Fin (s + 2) → S₂.X.piece 1) (B : Fin (s + 2) → (U₂ →ₗ[ℝ] U₂))
      (_hA : ∀ i : Fin (s + 2), IsTwoDegreeDirection S₁ (H₁ i) (A i))
      (_hB : ∀ i : Fin (s + 2), IsTwoDegreeDirection S₂ (H₂ i) (B i))
      (w : U₁ ⊗[ℝ] U₂),
      (∏ i : Fin (s + 2),
          (mkZ3 S₁.X S₂.X G₃ (H₁ i) (H₂ i) c :
            (tensorGPDA S₁.X (tensorGPDA S₂.X G₃)).Carrier)) *
          embedZ3 S₁.X S₂.X G₃ (embSub S₁) (embSub S₂) 1 w =
        embedZ3 S₁.X S₂.X G₃ (embSub S₁) (embSub S₂) ((c : G₃.Carrier) ^ (s + 2)) w +
        embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (embSub S₂) ((c : G₃.Carrier) ^ (s + 1))
          ((∑ i : Fin (s + 2), tMapL (A i)) w) +
        embedZ3 S₁.X S₂.X G₃ (embSub S₁) (L₀EmbSub S₂) ((c : G₃.Carrier) ^ (s + 1))
          ((∑ i : Fin (s + 2), tMapR (B i)) w) +
        embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) ((c : G₃.Carrier) ^ s)
          ((((∑ i : Fin (s + 2), tMapL (A i)).comp (∑ j : Fin (s + 2), tMapR (B j))) -
            ∑ i : Fin (s + 2), TensorProduct.map (A i) (B i)) w)
  | 0, H₁, A, H₂, B, hA, hB, w => by
    let Z := tensorGPDA S₁.X (tensorGPDA S₂.X G₃)
    rw [Fin.prod_univ_two,
      mul_comm (mkZ3 S₁.X S₂.X G₃ (H₁ 0) (H₂ 0) c : Z.Carrier)
        (mkZ3 S₁.X S₂.X G₃ (H₁ 1) (H₂ 1) c : Z.Carrier),
      mul_assoc]
    rw [mkZ3_mul_00 S₁ S₂ G₃ (hA 0) (hB 0), mul_add, mul_add,
      mkZ3_mul_00 S₁ S₂ G₃ (hA 1) (hB 1),
      mkZ3_mul_10 S₁ S₂ G₃ (hA 1) (hB 1),
      mkZ3_mul_01 S₁ S₂ G₃ (hA 1) (hB 1)]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Nat.zero_add, pow_zero, pow_one, sq, mul_one]
    have hop : (((tMapL (A 0) + tMapL (A 1)).comp (tMapR (B 0) + tMapR (B 1))) -
        (TensorProduct.map (A 0) (B 0) + TensorProduct.map (A 1) (B 1))) w =
        tMapR (B 1) (tMapL (A 0) w) + tMapL (A 1) (tMapR (B 0) w) := by
      have h1 : ((tMapL (A 0) + tMapL (A 1)).comp (tMapR (B 0) + tMapR (B 1))) -
          (TensorProduct.map (A 0) (B 0) + TensorProduct.map (A 1) (B 1)) =
          (tMapR (B 1)).comp (tMapL (A 0)) + (tMapL (A 1)).comp (tMapR (B 0)) := by
        rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
          tMapL_comp_tMapR, tMapL_comp_tMapR, tMapL_comp_tMapR, tMapL_comp_tMapR,
          tMapR_comp_tMapL]
        abel
      exact LinearMap.congr_fun h1 w
    rw [hop, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, map_add]
    abel
  | s + 1, H₁, A, H₂, B, hA, hB, w => by
    let Z := tensorGPDA S₁.X (tensorGPDA S₂.X G₃)
    have ih := prod_mkZ3_mul_00 S₁ S₂ G₃ c s
      (fun i => H₁ i.castSucc) (fun i => A i.castSucc)
      (fun i => H₂ i.castSucc) (fun i => B i.castSucc)
      (fun i => hA i.castSucc) (fun i => hB i.castSucc) w
    let Llast := Fin.last (s + 2)
    rw [Fin.prod_univ_castSucc,
      mul_comm (∏ i : Fin (s + 2), (mkZ3 S₁.X S₂.X G₃ (H₁ i.castSucc) (H₂ i.castSucc) c : Z.Carrier))
        (mkZ3 S₁.X S₂.X G₃ (H₁ Llast) (H₂ Llast) c : Z.Carrier),
      mul_assoc, ih, mul_add, mul_add, mul_add,
      mkZ3_mul_00 S₁ S₂ G₃ (hA Llast) (hB Llast),
      mkZ3_mul_10 S₁ S₂ G₃ (hA Llast) (hB Llast),
      mkZ3_mul_01 S₁ S₂ G₃ (hA Llast) (hB Llast),
      mkZ3_mul_11 S₁ S₂ G₃ (hA Llast) (hB Llast)]
    simp only [← pow_succ']
    let SA := ∑ i : Fin (s + 2), tMapL (U₂ := U₂) (A i.castSucc)
    let SB := ∑ i : Fin (s + 2), tMapR (U₁ := U₁) (B i.castSucc)
    let SD := ∑ i : Fin (s + 2), TensorProduct.map (A i.castSucc) (B i.castSucc)
    let AL := tMapL (U₂ := U₂) (A Llast)
    let BL := tMapR (U₁ := U₁) (B Llast)
    let DL := TensorProduct.map (A Llast) (B Llast)
    have hsumA : (∑ i : Fin (s + 3), tMapL (U₂ := U₂) (A i)) = SA + AL :=
      Fin.sum_univ_castSucc _
    have hsumB : (∑ i : Fin (s + 3), tMapR (U₁ := U₁) (B i)) = SB + BL :=
      Fin.sum_univ_castSucc _
    have hsumD : (∑ i : Fin (s + 3), TensorProduct.map (A i) (B i)) = SD + DL :=
      Fin.sum_univ_castSucc _
    have hcomm_BL_SA : BL.comp SA = SA.comp BL := by
      have hA_eq : SA = tMapL (∑ i : Fin (s + 2), A i.castSucc) :=
        (tMapL_finset_sum Finset.univ _).symm
      rw [hA_eq, tMapR_comp_tMapL, ← tMapL_comp_tMapR]
    have hop11 : ((SA + AL).comp (SB + BL) - (SD + DL)) w =
        tMapR (B Llast) (SA w) + tMapL (A Llast) (SB w) + ((SA.comp SB - SD) w) := by
      have h1 : (SA + AL).comp (SB + BL) - (SD + DL) =
          BL.comp SA + AL.comp SB + (SA.comp SB - SD) := by
        have hALBL : AL.comp BL = DL := tMapL_comp_tMapR _ _
        rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, hALBL, hcomm_BL_SA]
        abel
      exact LinearMap.congr_fun h1 w
    rw [hsumA, hsumB, hsumD, hop11]
    change _ =
      embedZ3 S₁.X S₂.X G₃ (embSub S₁) (embSub S₂) ((c : G₃.Carrier) ^ (s + 3)) w +
      embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (embSub S₂) ((c : G₃.Carrier) ^ (s + 2)) ((SA + AL) w) +
      embedZ3 S₁.X S₂.X G₃ (embSub S₁) (L₀EmbSub S₂) ((c : G₃.Carrier) ^ (s + 2)) ((SB + BL) w) +
      embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) ((c : G₃.Carrier) ^ (s + 1))
        (BL (SA w) + AL (SB w) + (SA.comp SB - SD) w)
    rw [LinearMap.add_apply SA AL w, LinearMap.add_apply SB BL w,
      map_add (embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (embSub S₂) _),
      map_add (embedZ3 S₁.X S₂.X G₃ (embSub S₁) (L₀EmbSub S₂) _),
      map_add (embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) _),
      map_add (embedZ3 S₁.X S₂.X G₃ (L₀EmbSub S₁) (L₀EmbSub S₂) _)]
    dsimp [AL, BL]
    abel

/-- General coupled real-spectrum theorem for any two `TwoDegreeSummand`s `S₁` and `S₂`:
every finite sum `∑ j, T₁ j ⊗ T₂ j` of tensor products of two-degree directional operators
has entirely real spectrum. -/
theorem hasRealSpectrum_sum_tensor_twoDegreeSummands {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    (hAllHL : ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
      TensorCutClosure A₀ KA₀ m C KC → SatisfiesHardLefschetz C KC)
    {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [FiniteDimensional ℝ U₁]
    [AddCommGroup U₂] [Module ℝ U₂] [FiniteDimensional ℝ U₂]
    (S₁ : TwoDegreeSummand A₀ KA₀ U₁)
    (S₂ : TwoDegreeSummand A₀ KA₀ U₂)
    (m : ℕ)
    (D₁ : Fin m → S₁.X.piece 1) (T₁ : Fin m → (U₁ →ₗ[ℝ] U₁))
    (D₂ : Fin m → S₂.X.piece 1) (T₂ : Fin m → (U₂ →ₗ[ℝ] U₂))
    (hDir₁ : ∀ j : Fin m, IsTwoDegreeDirection S₁ (D₁ j) (T₁ j))
    (hDir₂ : ∀ j : Fin m, IsTwoDegreeDirection S₂ (D₂ j) (T₂ j)) :
    HasRealSpectrum (∑ j : Fin m, TensorProduct.map (T₁ j) (T₂ j)) := by
  classical
  let W := U₁ ⊗[ℝ] U₂
  let T_sum : W →ₗ[ℝ] W := ∑ j : Fin m, TensorProduct.map (T₁ j) (T₂ j)
  by_contra hNotReal
  rcases exists_real_imag_eigenvector_of_not_hasRealSpectrum hNotReal with
    ⟨α_re, β_im, w_re, w_im, hβ_ne, hw_ne, hTw_re, hTw_im⟩
  -- Pad `(D₁, T₁, D₂, T₂)` from `m` items to `k = m + 3` (`r = m + 1`, `k = r + 2`) with zero sums
  let D₁_a : Fin (m + 1) → S₁.X.piece 1 := Fin.lastCases (-∑ j : Fin m, D₁ j) D₁
  let D₁_b : Fin (m + 2) → S₁.X.piece 1 := Fin.lastCases 0 D₁_a
  let D₁'  : Fin (m + 3) → S₁.X.piece 1 := Fin.lastCases 0 D₁_b
  let T₁_a : Fin (m + 1) → (U₁ →ₗ[ℝ] U₁) := Fin.lastCases (-∑ j : Fin m, T₁ j) T₁
  let T₁_b : Fin (m + 2) → (U₁ →ₗ[ℝ] U₁) := Fin.lastCases 0 T₁_a
  let T₁'  : Fin (m + 3) → (U₁ →ₗ[ℝ] U₁) := Fin.lastCases 0 T₁_b
  let D₂_a : Fin (m + 1) → S₂.X.piece 1 := Fin.lastCases 0 D₂
  let D₂_b : Fin (m + 2) → S₂.X.piece 1 := Fin.lastCases (-∑ j : Fin m, D₂ j) D₂_a
  let D₂'  : Fin (m + 3) → S₂.X.piece 1 := Fin.lastCases 0 D₂_b
  let T₂_a : Fin (m + 1) → (U₂ →ₗ[ℝ] U₂) := Fin.lastCases 0 T₂
  let T₂_b : Fin (m + 2) → (U₂ →ₗ[ℝ] U₂) := Fin.lastCases (-∑ j : Fin m, T₂ j) T₂_a
  let T₂'  : Fin (m + 3) → (U₂ →ₗ[ℝ] U₂) := Fin.lastCases 0 T₂_b
  have hDir₁_a : ∀ i : Fin (m + 1), IsTwoDegreeDirection S₁ (D₁_a i) (T₁_a i) := fun i => by
    refine Fin.lastCases (motive := fun i => IsTwoDegreeDirection S₁ (D₁_a i) (T₁_a i)) ?_
      (fun j => ?_) i
    · dsimp [D₁_a, T₁_a]
      rw [Fin.lastCases_last, Fin.lastCases_last]
      exact isTwoDegreeDirection_neg S₁
        (isTwoDegreeDirection_finset_sum S₁ Finset.univ D₁ T₁ fun j _ => hDir₁ j)
    · dsimp [D₁_a, T₁_a]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact hDir₁ j
  have hDir₁_b : ∀ i : Fin (m + 2), IsTwoDegreeDirection S₁ (D₁_b i) (T₁_b i) := fun i => by
    refine Fin.lastCases (motive := fun i => IsTwoDegreeDirection S₁ (D₁_b i) (T₁_b i)) ?_
      (fun j => ?_) i
    · dsimp [D₁_b, T₁_b]
      rw [Fin.lastCases_last, Fin.lastCases_last]
      exact isTwoDegreeDirection_zero S₁
    · dsimp [D₁_b, T₁_b]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact hDir₁_a j
  have hDir₁' : ∀ i : Fin (m + 3), IsTwoDegreeDirection S₁ (D₁' i) (T₁' i) := fun i => by
    refine Fin.lastCases (motive := fun i => IsTwoDegreeDirection S₁ (D₁' i) (T₁' i)) ?_
      (fun j => ?_) i
    · dsimp [D₁', T₁']
      rw [Fin.lastCases_last, Fin.lastCases_last]
      exact isTwoDegreeDirection_zero S₁
    · dsimp [D₁', T₁']
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact hDir₁_b j
  have hDir₂_a : ∀ i : Fin (m + 1), IsTwoDegreeDirection S₂ (D₂_a i) (T₂_a i) := fun i => by
    refine Fin.lastCases (motive := fun i => IsTwoDegreeDirection S₂ (D₂_a i) (T₂_a i)) ?_
      (fun j => ?_) i
    · dsimp [D₂_a, T₂_a]
      rw [Fin.lastCases_last, Fin.lastCases_last]
      exact isTwoDegreeDirection_zero S₂
    · dsimp [D₂_a, T₂_a]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact hDir₂ j
  have hDir₂_b : ∀ i : Fin (m + 2), IsTwoDegreeDirection S₂ (D₂_b i) (T₂_b i) := fun i => by
    refine Fin.lastCases (motive := fun i => IsTwoDegreeDirection S₂ (D₂_b i) (T₂_b i)) ?_
      (fun j => ?_) i
    · dsimp [D₂_b, T₂_b]
      rw [Fin.lastCases_last, Fin.lastCases_last]
      exact isTwoDegreeDirection_neg S₂
        (isTwoDegreeDirection_finset_sum S₂ Finset.univ D₂ T₂ fun j _ => hDir₂ j)
    · dsimp [D₂_b, T₂_b]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact hDir₂_a j
  have hDir₂' : ∀ i : Fin (m + 3), IsTwoDegreeDirection S₂ (D₂' i) (T₂' i) := fun i => by
    refine Fin.lastCases (motive := fun i => IsTwoDegreeDirection S₂ (D₂' i) (T₂' i)) ?_
      (fun j => ?_) i
    · dsimp [D₂', T₂']
      rw [Fin.lastCases_last, Fin.lastCases_last]
      exact isTwoDegreeDirection_zero S₂
    · dsimp [D₂', T₂']
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact hDir₂_b j
  have hsum_T₁' : (∑ i : Fin (m + 3), T₁' i) = 0 := by
    rw [Fin.sum_univ_castSucc]
    dsimp [T₁', T₁_b, T₁_a]
    simp [Fin.sum_univ_castSucc]
  have hsum_T₂' : (∑ i : Fin (m + 3), T₂' i) = 0 := by
    rw [Fin.sum_univ_castSucc]
    dsimp [T₂', T₂_b, T₂_a]
    simp [Fin.sum_univ_castSucc]
  have hsum_T12' : (∑ i : Fin (m + 3), TensorProduct.map (T₁' i) (T₂' i)) = T_sum := by
    rw [Fin.sum_univ_castSucc]
    dsimp [T₁', T₂']
    rw [Fin.lastCases_last, Fin.lastCases_last, tMap_zero_left, add_zero]
    simp only [Fin.lastCases_castSucc]
    rw [Fin.sum_univ_castSucc]
    dsimp [T₁_b, T₂_b]
    rw [Fin.lastCases_last, Fin.lastCases_last, tMap_zero_left, add_zero]
    simp only [Fin.lastCases_castSucc]
    rw [Fin.sum_univ_castSucc]
    dsimp [T₁_a, T₂_a]
    rw [Fin.lastCases_last, Fin.lastCases_last, tMap_zero_right, add_zero]
    simp only [Fin.lastCases_castSucc]
    rfl
  -- Choose `ε > 0` keeping rays in `S₁.KX`, `S₂.KX` and making `P_ε` invertible on `W`
  let k : ℕ := m + 3
  let c₀ : ℝ := (k : ℝ) * ((k : ℝ) + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hc₀_pos : 0 < c₀ := by positivity
  rcases exists_pos_eps_mem_open_cone S₁.cone_KX S₁.L₀_mem D₁' with ⟨ε₁, hε₁_pos, hε₁_mem⟩
  rcases exists_pos_eps_mem_open_cone S₂.cone_KX S₂.L₀_mem D₂' with ⟨ε₂, hε₂_pos, hε₂_mem⟩
  let d_W := Module.finrank ℝ W
  let b_W : Module.Basis (Fin d_W) ℝ W := Module.finBasis ℝ W
  let M_W : Matrix (Fin d_W) (Fin d_W) ℝ := LinearMap.toMatrix b_W b_W T_sum
  let B_norm : ℝ := 1 + ∑ i : Fin d_W, ∑ j : Fin d_W, |M_W i j|
  have hB_pos : 0 < B_norm := by
    have hnn : 0 ≤ ∑ i : Fin d_W, ∑ j : Fin d_W, |M_W i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let ε₃ : ℝ := min 1 (c₀ / (2 * B_norm))
  have hε₃_pos : 0 < ε₃ := lt_min zero_lt_one (div_pos hc₀_pos (by linarith))
  let ε : ℝ := (min ε₁ (min ε₂ ε₃)) / 2
  have hmin_pos : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos)
  have hε_pos : 0 < ε := half_pos hmin_pos
  have hε_lt₁ : |ε| < ε₁ := by
    rw [abs_of_pos hε_pos]
    have hhalf : ε < min ε₁ (min ε₂ ε₃) := half_lt_self hmin_pos
    exact lt_of_lt_of_le hhalf (min_le_left ε₁ (min ε₂ ε₃))
  have hε_lt₂ : |ε| < ε₂ := by
    rw [abs_of_pos hε_pos]
    have hhalf : ε < min ε₁ (min ε₂ ε₃) := half_lt_self hmin_pos
    exact lt_of_lt_of_le hhalf (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le₃ : ε < ε₃ := by
    have hhalf : ε < min ε₁ (min ε₂ ε₃) := half_lt_self hmin_pos
    exact lt_of_lt_of_le hhalf (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε2_bound : ε ^ 2 * B_norm < c₀ := by
    have hε_le1 : ε < 1 := lt_of_lt_of_le hε_le₃ (min_le_left _ _)
    have hε_lec : ε < c₀ / (2 * B_norm) := lt_of_lt_of_le hε_le₃ (min_le_right _ _)
    have hε2_lt : ε ^ 2 < ε := by nlinarith
    have hmul : ε * B_norm < c₀ / 2 := by
      have h1 := mul_lt_mul_of_pos_right hε_lec hB_pos
      have h2 : c₀ / (2 * B_norm) * B_norm = c₀ / 2 := by
        field_simp [ne_of_gt hB_pos]
      linarith
    have hmul2 : ε ^ 2 * B_norm < ε * B_norm := mul_lt_mul_of_pos_right hε2_lt hB_pos
    linarith
  let P_op : W →ₗ[ℝ] W := c₀ • LinearMap.id - (ε ^ 2) • T_sum
  have hP_inj : Function.Injective P_op := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw_ker
    have hPw : P_op w = 0 := hw_ker
    have heq_w : c₀ • w = (ε ^ 2) • T_sum w := sub_eq_zero.mp hPw
    let v : Fin d_W → ℝ := b_W.equivFun w
    have hv_sum_le : c₀ * (∑ i : Fin d_W, |v i|) ≤ (ε ^ 2 * B_norm) * (∑ i : Fin d_W, |v i|) := by
      have hpt : ∀ i : Fin d_W, c₀ * |v i| ≤ ε ^ 2 * ∑ j : Fin d_W, |M_W i j| * |v j| := by
        intro i
        have hi := congrFun (congrArg b_W.equivFun heq_w) i
        rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
        have hrepr := congrFun (LinearMap.toMatrix_mulVec_repr b_W b_W T_sum w) i
        change (M_W.mulVec v) i = b_W.equivFun (T_sum w) i at hrepr
        rw [← hrepr] at hi
        have habs := congrArg abs hi
        rw [abs_mul, abs_of_pos hc₀_pos, abs_mul, abs_of_pos (sq_pos_of_pos hε_pos)] at habs
        rw [habs]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
        dsimp [Matrix.mulVec, dotProduct]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine Finset.sum_le_sum fun j _ => by rw [abs_mul]
      calc
        c₀ * (∑ i : Fin d_W, |v i|) = ∑ i : Fin d_W, c₀ * |v i| := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin d_W, (ε ^ 2 * ∑ j : Fin d_W, |M_W i j| * |v j|) :=
          Finset.sum_le_sum fun i _ => hpt i
        _ = ε ^ 2 * ∑ i : Fin d_W, ∑ j : Fin d_W, |M_W i j| * |v j| :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ ε ^ 2 * ∑ i : Fin d_W, ∑ j : Fin d_W, |M_W i j| * (∑ l : Fin d_W, |v l|) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun l _ => abs_nonneg (v l)) (Finset.mem_univ j))
                (abs_nonneg _))
            (sq_nonneg ε)
        _ = (ε ^ 2 * ∑ i : Fin d_W, ∑ j : Fin d_W, |M_W i j|) * (∑ l : Fin d_W, |v l|) := by
          simp_rw [← Finset.sum_mul]
          ring
        _ ≤ (ε ^ 2 * B_norm) * (∑ l : Fin d_W, |v l|) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by dsimp [B_norm]; linarith) (sq_nonneg ε))
            (Finset.sum_nonneg fun l _ => abs_nonneg (v l))
    have hv_sum_nn : 0 ≤ ∑ i : Fin d_W, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hv_sum_zero : (∑ i : Fin d_W, |v i|) = 0 := by nlinarith
    apply b_W.equivFun.injective
    rw [map_zero]
    ext i
    have hi0 : |v i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => abs_nonneg (v l)).mp hv_sum_zero i
        (Finset.mem_univ i)
    exact abs_eq_zero.mp hi0
  let e_ε : W ≃ₗ[ℝ] W := LinearEquiv.ofInjectiveEndo P_op hP_inj
  -- Build 3-factor GPDA `Z = S₁.X ⊗ (S₂.X ⊗ powGPDA p1GPDA (m + 1))`
  let r : ℕ := m + 1
  let P := powGPDA p1GPDA r
  let KP := powCone p1GPDA p1Cone r
  let y₀ : P.piece 1 := rowOneElem p1GPDA r (fun _ => p1Gen)
  have hy₀_mem : y₀ ∈ KP := rowOneElem_mem_powCone p1GPDA p1Cone r _ (fun _ => p1Gen_mem_p1Cone)
  have hTC_p1 : TensorCutClosure A₀ KA₀ 1 p1GPDA p1Cone :=
    TensorCutClosure.base_kahler p1GPDA p1Cone isOpenConvexCone_p1Cone satisfiesKahlerPackage_p1GPDA
  have hTC_P : TensorCutClosure A₀ KA₀ (iterAdd 1 r) P KP := powGPDA_in_closure hTC_p1 r
  have hCone_P : IsOpenConvexCone KP := powCone_isOpenConvexCone isOpenConvexCone_p1Cone r
  have hpos_P : 0 < P.deg ((y₀ : P.Carrier) ^ (iterAdd 1 r)) :=
    powGPDA_pos_orient p1GPDA p1Gen p1Gen_deg_pos r
  have hiter_r : iterAdd 1 r = r + 1 := by
    rw [iterAdd_eq_mul]
    ring
  have hy₀_deg_pos : 0 < P.deg ((y₀ : P.Carrier) ^ (r + 1)) := by
    rwa [← hiter_r]
  have hy₀_vanish : (y₀ : P.Carrier) ^ (r + 2) = 0 := by
    have hmem := pow_mem_piece_one P y₀.2 (r + 2)
    rw [P.vanish_gt (r + 2) (by rw [hiter_r]; omega)] at hmem
    exact hmem
  let Y₂₃ := tensorGPDA S₂.X P
  let KY₂₃ := tensorCone S₂.X P S₂.KX KP
  let Z := tensorGPDA S₁.X Y₂₃
  let KZ := tensorCone S₁.X Y₂₃ S₁.KX KY₂₃
  have hTC_Y₂₃ : TensorCutClosure A₀ KA₀ ((2 * S₂.d + 1) + iterAdd 1 r) Y₂₃ KY₂₃ :=
    TensorCutClosure.tensor Y₂₃ KY₂₃ S₂.in_closure hTC_P
      (isTensorProductGPDA_tensorGPDA S₂.X P S₂.KX KP)
  have hTC_Z : TensorCutClosure A₀ KA₀ ((2 * S₁.d + 1) + ((2 * S₂.d + 1) + iterAdd 1 r)) Z KZ :=
    TensorCutClosure.tensor Z KZ S₁.in_closure hTC_Y₂₃
      (isTensorProductGPDA_tensorGPDA S₁.X Y₂₃ S₁.KX KY₂₃)
  have hCone_Z : IsOpenConvexCone KZ :=
    isOpenConvexCone_tensorCone S₁.cone_KX (isOpenConvexCone_tensorCone S₂.cone_KX hCone_P)
  let M₀ : Z.piece 1 := mkZ3 S₁.X S₂.X P S₁.L₀ S₂.L₀ y₀
  have hM₀_mem : M₀ ∈ KZ := mkZ3_mem_cone S₁.L₀_mem S₂.L₀_mem hy₀_mem
  have hM₀_pos : 0 < Z.deg ((M₀ : Z.Carrier) ^ ((2 * S₁.d + 1) + ((2 * S₂.d + 1) + iterAdd 1 r))) :=
    deg_pow_pos_tensorGPDA S₁.X Y₂₃ S₁.L₀ (tensorOneSumMap S₂.X P (S₂.L₀, y₀))
      S₁.pos_L₀ (deg_pow_pos_tensorGPDA S₂.X P S₂.L₀ y₀ S₂.pos_L₀ hpos_P)
  -- Define `k = m + 3` cutting hyperplanes `R_row i ∈ KZ`
  let H₁ : Fin (m + 3) → S₁.X.piece 1 := fun i => S₁.L₀ + ε • D₁' i
  let H₂ : Fin (m + 3) → S₂.X.piece 1 := fun i => S₂.L₀ + ε • D₂' i
  let A_op : Fin (m + 3) → (U₁ →ₗ[ℝ] U₁) := fun i => LinearMap.id + ε • T₁' i
  let B_op : Fin (m + 3) → (U₂ →ₗ[ℝ] U₂) := fun i => LinearMap.id + ε • T₂' i
  have hH₁_dir : ∀ i : Fin (m + 3), IsTwoDegreeDirection S₁ (H₁ i) (A_op i) := fun i => by
    simpa [H₁, A_op] using
      isTwoDegreeDirection_linear_comb S₁ (isTwoDegreeDirection_L₀ S₁) (hDir₁' i) 1 ε
  have hH₂_dir : ∀ i : Fin (m + 3), IsTwoDegreeDirection S₂ (H₂ i) (B_op i) := fun i => by
    simpa [H₂, B_op] using
      isTwoDegreeDirection_linear_comb S₂ (isTwoDegreeDirection_L₀ S₂) (hDir₂' i) 1 ε
  let R_row : Fin (m + 3) → Z.piece 1 := fun i => mkZ3 S₁.X S₂.X P (H₁ i) (H₂ i) y₀
  have hR_mem : ∀ i : Fin (m + 3), R_row i ∈ KZ := fun i =>
    mkZ3_mem_cone (hε₁_mem ε hε_lt₁ i) (hε₂_mem ε hε_lt₂ i) hy₀_mem
  let d_rem : ℕ := S₁.d + S₂.d
  have hdim_Z : (2 * S₁.d + 1) + ((2 * S₂.d + 1) + iterAdd 1 r) = (2 * d_rem + 1) + (m + 3) := by
    rw [hiter_r]
    dsimp [d_rem, r]
    omega
  rcases exists_iterated_cut_gpda hAllHL (m + 3) (2 * d_rem + 1) _ hdim_Z Z KZ hTC_Z hCone_Z
      ⟨M₀, hM₀_mem, hM₀_pos⟩ R_row hR_mem with
    ⟨C, KC, q, hTC_C, hCone_C, hOrient_C, _, hq_piece, hq_cone, hq_ker⟩
  -- Evaluate `(∏ i, R_row i) * embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w`
  have hsum_A : (∑ i : Fin (m + 3), tMapL (U₂ := U₂) (A_op i)) = (k : ℝ) • LinearMap.id := by
    rw [← tMapL_finset_sum]
    have h1 : (∑ i : Fin (m + 3), A_op i) = (k : ℝ) • LinearMap.id := by
      dsimp [A_op, k]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hsum_T₁', smul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact (Nat.cast_smul_eq_nsmul ℝ (m + 3) (LinearMap.id : U₁ →ₗ[ℝ] U₁)).symm
    rw [h1]
    exact TensorProduct.ext' fun u₁ u₂ => by simp [tMapL, TensorProduct.smul_tmul']
  have hsum_B : (∑ i : Fin (m + 3), tMapR (U₁ := U₁) (B_op i)) = (k : ℝ) • LinearMap.id := by
    rw [← tMapR_finset_sum]
    have h1 : (∑ i : Fin (m + 3), B_op i) = (k : ℝ) • LinearMap.id := by
      dsimp [B_op, k]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hsum_T₂', smul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact (Nat.cast_smul_eq_nsmul ℝ (m + 3) (LinearMap.id : U₂ →ₗ[ℝ] U₂)).symm
    rw [h1]
    exact TensorProduct.ext' fun u₁ u₂ => by simp [tMapR, TensorProduct.tmul_smul]
  have hsum_AB : (∑ i : Fin (m + 3), TensorProduct.map (A_op i) (B_op i)) =
      (k : ℝ) • LinearMap.id + (ε ^ 2) • T_sum := by
    have hpt : ∀ i : Fin (m + 3), TensorProduct.map (A_op i) (B_op i) =
        LinearMap.id + ε • tMapL (T₁' i) + ε • tMapR (T₂' i) +
          (ε ^ 2) • TensorProduct.map (T₁' i) (T₂' i) := by
      intro i
      refine TensorProduct.ext' fun u₁ u₂ => ?_
      dsimp [A_op, B_op, tMapL, tMapR]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, sq, mul_smul]
      abel
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum,
      ← tMapL_finset_sum, ← tMapR_finset_sum, hsum_T₁', hsum_T₂', hsum_T12']
    have ht0L : tMapL (U₂ := U₂) (0 : U₁ →ₗ[ℝ] U₁) = 0 := tMap_zero_left _
    have ht0R : tMapR (U₁ := U₁) (0 : U₂ →ₗ[ℝ] U₂) = 0 := tMap_zero_right _
    rw [ht0L, ht0R, smul_zero, add_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ (m + 3)]
  let P_prod : Z.Carrier := ∏ i : Fin (m + 3), (R_row i : Z.Carrier)
  have hP_00 : ∀ w : W,
      P_prod * embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w =
        embedZ3 S₁.X S₂.X P (L₀EmbSub S₁) (embSub S₂) ((y₀ : P.Carrier) ^ (r + 1)) ((k : ℝ) • w) +
        embedZ3 S₁.X S₂.X P (embSub S₁) (L₀EmbSub S₂) ((y₀ : P.Carrier) ^ (r + 1)) ((k : ℝ) • w) +
        embedZ3 S₁.X S₂.X P (L₀EmbSub S₁) (L₀EmbSub S₂) ((y₀ : P.Carrier) ^ r)
          ((((k : ℝ) ^ 2 - (k : ℝ)) • (LinearMap.id : W →ₗ[ℝ] W) - (ε ^ 2) • T_sum) w) := by
    intro w
    have h0 := prod_mkZ3_mul_00 S₁ S₂ P y₀ r H₁ A_op H₂ B_op hH₁_dir hH₂_dir w
    change P_prod * embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w = _ at h0
    rw [h0, hy₀_vanish, embedZ3_zero_p, zero_add, hsum_A, hsum_B, hsum_AB]
    congr 1
    congr 1
    have hop : (((k : ℝ) • (LinearMap.id : W →ₗ[ℝ] W)).comp ((k : ℝ) • LinearMap.id) -
        ((k : ℝ) • LinearMap.id + (ε ^ 2) • T_sum)) =
        ((k : ℝ) ^ 2 - (k : ℝ)) • (LinearMap.id : W →ₗ[ℝ] W) - (ε ^ 2) • T_sum := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_smul, sub_smul, sq]
      abel
    exact LinearMap.congr_fun hop w
  let M_A : Z.piece 1 := mkZ3 S₁.X S₂.X P S₁.L₀ 0 0
  have hM_A_1 : IsTwoDegreeDirection S₁ S₁.L₀ LinearMap.id := isTwoDegreeDirection_L₀ S₁
  have hM_A_2 : IsTwoDegreeDirection S₂ 0 0 := isTwoDegreeDirection_zero S₂
  have hP_MA : ∀ w : W,
      P_prod * ((M_A : Z.Carrier) * embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w) =
        embedZ3 S₁.X S₂.X P (L₀EmbSub S₁) (L₀EmbSub S₂) ((y₀ : P.Carrier) ^ (r + 1)) ((k : ℝ) • w) := by
    intro w
    rw [← mul_assoc, mul_comm P_prod (M_A : Z.Carrier), mul_assoc, hP_00 w,
      mul_add, mul_add,
      mkZ3_mul_10 S₁ S₂ P hM_A_1 hM_A_2 0,
      mkZ3_mul_01 S₁ S₂ P hM_A_1 hM_A_2 0,
      mkZ3_mul_11 S₁ S₂ P hM_A_1 hM_A_2 0]
    have h0mul : ∀ x : P.Carrier, ((0 : P.piece 1) : P.Carrier) * x = 0 := fun x => zero_mul x
    have ht0 : ∀ x : W, tMapR (U₁ := U₁) (0 : U₂ →ₗ[ℝ] U₂) x = 0 := fun x => by
      change (TensorProduct.map LinearMap.id (0 : U₂ →ₗ[ℝ] U₂)) x = 0
      rw [tMap_zero_right]; rfl
    have htL : ∀ x : W, tMapL (U₂ := U₂) (LinearMap.id : U₁ →ₗ[ℝ] U₁) x = x := fun x => by
      have hid : tMapL (U₂ := U₂) (LinearMap.id : U₁ →ₗ[ℝ] U₁) = LinearMap.id :=
        TensorProduct.ext' fun _ _ => rfl
      rw [hid]; rfl
    simp only [h0mul, embedZ3_zero_p, ht0, map_zero, htL, add_zero, zero_add]
  have hM₀_1 : IsTwoDegreeDirection S₁ S₁.L₀ LinearMap.id := isTwoDegreeDirection_L₀ S₁
  have hM₀_2 : IsTwoDegreeDirection S₂ S₂.L₀ LinearMap.id := isTwoDegreeDirection_L₀ S₂
  have hP_M₀ : ∀ w : W,
      P_prod * ((M₀ : Z.Carrier) * embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w) =
        embedZ3 S₁.X S₂.X P (L₀EmbSub S₁) (L₀EmbSub S₂) ((y₀ : P.Carrier) ^ (r + 1)) (P_op w) := by
    intro w
    rw [← mul_assoc, mul_comm P_prod (M₀ : Z.Carrier), mul_assoc, hP_00 w,
      mul_add, mul_add,
      mkZ3_mul_10 S₁ S₂ P hM₀_1 hM₀_2 y₀,
      mkZ3_mul_01 S₁ S₂ P hM₀_1 hM₀_2 y₀,
      mkZ3_mul_11 S₁ S₂ P hM₀_1 hM₀_2 y₀]
    simp only [← pow_succ', hy₀_vanish, embedZ3_zero_p, zero_add]
    have htR : ∀ x : W, tMapR (U₁ := U₁) (LinearMap.id : U₂ →ₗ[ℝ] U₂) x = x := fun x => by
      have hid : tMapR (U₁ := U₁) (LinearMap.id : U₂ →ₗ[ℝ] U₂) = LinearMap.id :=
        TensorProduct.ext' fun _ _ => rfl
      rw [hid]; rfl
    have htL : ∀ x : W, tMapL (U₂ := U₂) (LinearMap.id : U₁ →ₗ[ℝ] U₁) x = x := fun x => by
      have hid : tMapL (U₂ := U₂) (LinearMap.id : U₁ →ₗ[ℝ] U₁) = LinearMap.id :=
        TensorProduct.ext' fun _ _ => rfl
      rw [hid]; rfl
    rw [htR, htL, ← map_add, ← map_add]
    congr 1
    dsimp [P_op, c₀]
    module
  have hP_M₀_sq : ∀ w : W,
      P_prod * ((M₀ : Z.Carrier) * ((M₀ : Z.Carrier) *
        embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w)) = 0 := by
    intro w
    have hassoc : P_prod * ((M₀ : Z.Carrier) * ((M₀ : Z.Carrier) *
        embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w)) =
        (M₀ : Z.Carrier) * (P_prod * ((M₀ : Z.Carrier) *
          embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w)) := by
      ring
    rw [hassoc, hP_M₀ w, mkZ3_mul_11 S₁ S₂ P hM₀_1 hM₀_2 y₀, ← pow_succ', hy₀_vanish,
      embedZ3_zero_p]
  -- Assemble `TwoDegreeSummand` on `(C, KC)` for `W`
  rcases hq_cone M₀ hM₀_mem with ⟨L₀_C, hL₀_C_mem, hL₀_C_eq⟩
  have hpos_L₀_C : 0 < C.deg ((L₀_C : C.Carrier) ^ (2 * d_rem + 1)) :=
    deg_pow_pos_of_hardLefschetz C hCone_C.2.1 hOrient_C (hAllHL _ C KC hTC_C) hL₀_C_mem
  have hembZ_piece : ∀ w : W, embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w ∈ Z.piece d_rem := by
    intro w
    have hmem := embedZ3_mem_piece S₁.X S₂.X P (embSub S₁) (embSub S₂) 1
      (fun u₁ => (S₁.emb u₁).2) (fun u₂ => (S₂.emb u₂).2) (one_mem_piece_zero P) w
    simpa [d_rem] using hmem
  let emb_C : W →ₗ[ℝ] C.piece d_rem :=
    { toFun := fun w => ⟨q (embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w),
        hq_piece d_rem _ (hembZ_piece w)⟩
      map_add' := fun w₁ w₂ => by ext; simp
      map_smul' := fun r_sc w => by ext; simp }
  have hΦ11_inj : Function.Injective
      (embedZ3 S₁.X S₂.X P (L₀EmbSub S₁) (L₀EmbSub S₂) ((y₀ : P.Carrier) ^ (r + 1))) :=
    embedZ3_injective S₁.X S₂.X P (L₀_mul_emb_injective hAllHL S₁) (L₀_mul_emb_injective hAllHL S₂)
      P.deg (ne_of_gt hy₀_deg_pos)
  have hemb_C_inj : Function.Injective emb_C := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw0
    have hqw0 : q (embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w) = 0 := congrArg Subtype.val hw0
    have hqMA0 : q ((M_A : Z.Carrier) * embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w) = 0 := by
      rw [map_mul, hqw0, mul_zero]
    have hP0 : P_prod * ((M_A : Z.Carrier) * embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w) = 0 :=
      (hq_ker _).mp hqMA0
    rw [hP_MA w,
      ← map_zero (embedZ3 S₁.X S₂.X P (L₀EmbSub S₁) (L₀EmbSub S₂) ((y₀ : P.Carrier) ^ (r + 1)))] at hP0
    have hkw0 : (k : ℝ) • w = 0 := hΦ11_inj hP0
    exact (smul_eq_zero.mp hkw0).resolve_left (ne_of_gt hk_pos)
  have hann_C : ∀ w : W,
      (L₀_C : C.Carrier) * ((L₀_C : C.Carrier) * (emb_C w : C.Carrier)) = 0 := by
    intro w
    change (L₀_C : C.Carrier) * ((L₀_C : C.Carrier) *
      q (embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w)) = 0
    rw [hL₀_C_eq, ← map_mul, ← map_mul, hq_ker]
    exact hP_M₀_sq w
  let S_C : TwoDegreeSummand A₀ KA₀ W :=
    { d := d_rem
      X := C
      KX := KC
      in_closure := hTC_C
      cone_KX := hCone_C
      L₀ := L₀_C
      L₀_mem := hL₀_C_mem
      pos_L₀ := hpos_L₀_C
      emb := emb_C
      emb_injective := hemb_C_inj
      ann_two_L₀ := hann_C }
  let D_C : C.piece 1 :=
    ⟨q (((1 / (k : ℝ)) • M_A : Z.piece 1) : Z.Carrier),
      hq_piece 1 _ ((1 / (k : ℝ)) • M_A).2⟩
  have hDir_C : IsTwoDegreeDirection S_C D_C e_ε.symm.toLinearMap := by
    intro w
    change q (((1 / (k : ℝ)) • M_A : Z.piece 1) : Z.Carrier) *
        q (embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w) =
      (L₀_C : C.Carrier) * q (embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 (e_ε.symm w))
    rw [hL₀_C_eq, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, hq_ker, mul_sub]
    have h1 : P_prod * ((((1 / (k : ℝ)) • M_A : Z.piece 1) : Z.Carrier) *
        embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w) =
        embedZ3 S₁.X S₂.X P (L₀EmbSub S₁) (L₀EmbSub S₂) ((y₀ : P.Carrier) ^ (r + 1)) w := by
      change P_prod * (((1 / (k : ℝ)) • (M_A : Z.Carrier)) *
          embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 w) = _
      rw [smul_mul_assoc, mul_smul_comm, hP_MA w, ← map_smul, smul_smul,
        one_div_mul_cancel (ne_of_gt hk_pos), one_smul]
    have h2 : P_prod * ((M₀ : Z.Carrier) *
        embedZ3 S₁.X S₂.X P (embSub S₁) (embSub S₂) 1 (e_ε.symm w)) =
        embedZ3 S₁.X S₂.X P (L₀EmbSub S₁) (L₀EmbSub S₂) ((y₀ : P.Carrier) ^ (r + 1)) w := by
      rw [hP_M₀ (e_ε.symm w)]
      have happ : P_op (e_ε.symm w) = w := by
        change e_ε (e_ε.symm w) = w
        exact e_ε.apply_symm_apply w
      rw [happ]
    rw [h1, h2, sub_self]
  have hReal_inv : HasRealSpectrum e_ε.symm.toLinearMap :=
    hasRealSpectrum_of_isTwoDegreeDirection hAllHL S_C hDir_C
  -- Contradict `HasRealSpectrum e_ε.symm.toLinearMap` via the nonreal eigenvector `(w_re, w_im)`
  let ζ : ℂ := ⟨c₀ - ε ^ 2 * α_re, -(ε ^ 2 * β_im)⟩
  have hζ_im : ζ.im ≠ 0 := by
    dsimp [ζ]
    exact neg_ne_zero.mpr (mul_ne_zero (ne_of_gt (sq_pos_of_pos hε_pos)) hβ_ne)
  have hζ_ne : ζ ≠ 0 := fun h0 => hζ_im (by simp [h0])
  have hpair_ne : (w_re, w_im) ≠ (0 : W × W) := by
    intro h0
    rcases hw_ne with h1 | h2
    · exact h1 (congrArg Prod.fst h0)
    · exact h2 (congrArg Prod.snd h0)
  have hP_eig : (e_ε w_re, e_ε w_im) = csmulPair ζ (w_re, w_im) := by
    change (P_op w_re, P_op w_im) = csmulPair ζ (w_re, w_im)
    ext
    · dsimp [P_op, csmulPair, ζ]
      change c₀ • w_re - (ε ^ 2) • T_sum w_re = _
      rw [hTw_re]
      module
    · dsimp [P_op, csmulPair, ζ]
      change c₀ • w_im - (ε ^ 2) • T_sum w_im = _
      rw [hTw_im]
      module
  have hinv_zeta : (e_ε.symm (csmulPair ζ (w_re, w_im)).1,
      e_ε.symm (csmulPair ζ (w_re, w_im)).2) =
      csmulPair ζ (e_ε.symm w_re, e_ε.symm w_im) := by
    ext <;> simp [csmulPair]
  have hsymm_eq : (w_re, w_im) = csmulPair ζ (e_ε.symm w_re, e_ε.symm w_im) := by
    have h1 := congrArg (fun p : W × W => (e_ε.symm p.1, e_ε.symm p.2)) hP_eig
    simp only [LinearEquiv.symm_apply_apply] at h1
    exact h1.trans hinv_zeta
  have heig_inv : (e_ε.symm.toLinearMap w_re, e_ε.symm.toLinearMap w_im) =
      csmulPair (ζ⁻¹) (w_re, w_im) := by
    have h1 := congrArg (csmulPair (ζ⁻¹)) hsymm_eq
    rw [← csmulPair_mul, inv_mul_cancel₀ hζ_ne, csmulPair_one] at h1
    exact h1.symm
  have hinv_im : (ζ⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hζ_im) (ne_of_gt (Complex.normSq_pos.mpr hζ_ne))
  exact not_hasRealSpectrum_of_csmulPair e_ε.symm.toLinearMap (w_re, w_im) hpair_ne
    (ζ⁻¹) hinv_im heig_inv hReal_inv

/-- `symMatrixGPDA h` packaged as a `TwoDegreeSummand` on `ℝ^h = (Fin h → ℝ)` (`d = 1`). -/
noncomputable def symMatrixSummand {n₀ : ℕ}
    (A₀ : GradedPoincareDualityAlgebra n₀) (KA₀ : Set (A₀.piece 1)) (h : ℕ) :
    TwoDegreeSummand A₀ KA₀ (Fin h → ℝ) where
  d := 1
  X := symMatrixGPDA h
  KX := symMatrixCone h
  in_closure :=
    TensorCutClosure.base_kahler (symMatrixGPDA h) (symMatrixCone h)
      (isOpenConvexCone_symMatrixCone h) (satisfiesKahlerPackage_symMatrixGPDA h)
  cone_KX := isOpenConvexCone_symMatrixCone h
  L₀ := symMatrixL0 h
  L₀_mem := symMatrixL0_mem_cone h
  pos_L₀ :=
    deg_pow_pos_of_hodgeRiemann (symMatrixGPDA h)
      (satisfiesHodgeRiemann_symMatrixGPDA h) (symMatrixL0_mem_cone h)
  emb := symMatrixEmb h
  emb_injective := symMatrixEmb_injective h
  ann_two_L₀ := symMatrixL0_ann_two h

theorem symMatrix_isTwoDegreeDirection {n₀ : ℕ}
    (A₀ : GradedPoincareDualityAlgebra n₀) (KA₀ : Set (A₀.piece 1))
    (h : ℕ) {Y : Matrix (Fin h) (Fin h) ℝ} (hY : Y.IsSymm) :
    IsTwoDegreeDirection (symMatrixSummand A₀ KA₀ h)
      (symMatrixDir h Y) (Matrix.mulVecLin Y) :=
  fun u => symMatrixDir_mul_emb hY u

/-- **Section 4.3 Coupled Real-Spectrum Theorem**:
For every `TwoDegreeSummand S` of `(A₀, KA₀)` satisfying `TensorCutClosure` Hard Lefschetz,
every matrix size `h`, every list of two-degree directional operators `T j : U →ₗ[ℝ] U`, and
every list of real symmetric `h × h` matrices `Y j`, the coupled sum
`∑ j : Fin m, T j ⊗ Matrix.mulVecLin (Y j)` on `U ⊗[ℝ] (Fin h → ℝ)` has entirely real spectrum. -/
theorem hasRealSpectrum_sum_tensor_symm {n₀ : ℕ}
    {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    (hAllHL : ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
      TensorCutClosure A₀ KA₀ m C KC → SatisfiesHardLefschetz C KC)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (S : TwoDegreeSummand A₀ KA₀ U)
    (h m : ℕ)
    (D : Fin m → S.X.piece 1)
    (T : Fin m → (U →ₗ[ℝ] U))
    (Y : Fin m → Matrix (Fin h) (Fin h) ℝ)
    (hDir : ∀ j : Fin m, IsTwoDegreeDirection S (D j) (T j))
    (hSymm : ∀ j : Fin m, (Y j).IsSymm) :
    HasRealSpectrum
      (∑ j : Fin m, TensorProduct.map (T j) (Matrix.mulVecLin (Y j))) :=
  hasRealSpectrum_sum_tensor_twoDegreeSummands hAllHL S (symMatrixSummand A₀ KA₀ h) m
    D T (fun j => symMatrixDir h (Y j)) (fun j => Matrix.mulVecLin (Y j))
    hDir (fun j => symMatrix_isTwoDegreeDirection A₀ KA₀ h (hSymm j))

end CoupledRealSpectrum

end TruthMines.Results.TensorialHodgeRiemannCharacterization
