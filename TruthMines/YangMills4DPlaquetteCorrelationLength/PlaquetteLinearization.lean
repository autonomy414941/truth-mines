module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Matrix.Spectrum
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.YangMills4DPlaquetteCorrelationLength.FreeMaxwellPlaquetteCovariance

/-!
# `𝔰𝔲(N)` Exponential Curves and Non-Asymptotic Four-Link Plaquette Linearization

Establishes the exact Lie-algebraic exponential chart and non-asymptotic plaquette linearization
estimates used on good tiles in the 4D `SU(N)` weak-coupling Gaussian comparison:

1. **Determinant-`1` `𝔰𝔲(N)` Exponential Map** (`trace_hermitianBasis`,
   `det_unitaryExp_eq_one_of_trace_eq_zero`, `sunExp`):
   Every traceless Hermitian `B ∈ M_N(ℂ)` generates a one-parameter curve `sunExp B hB htr t : SUN N`.
2. **Single-Link First- and Second-Order Unitary Exponential Remainder Bounds**
   (`hsNormSq_unitaryExp_sub_one_le`, `hsNormSq_unitaryExp_sub_one_sub_linear_le`):
   For every Hermitian `F ∈ M_N(ℂ)` and `s ∈ ℝ`,
   - `hsNormSq (unitaryExp F s - 1) ≤ s² * hsNormSq F`,
   - `hsNormSq ((unitaryExp F s - 1) - (s : ℂ) • (I • F)) ≤ (5 / 12) * s⁴ * (hsNormSq F)²`.
3. **Non-Asymptotic Four-Exponential Plaquette Product Linearization**
   (`hsNormSq_fourExp_plaquette_sub_linear_le`, `hsNormSq_rescaled_fourExp_plaquette_sub_linear_le`):
   For any four Hermitian link coordinates `X₁, X₂, X₃, X₄ ∈ M_N(ℂ)` and any `β > 0`,
   `U_p = exp(i X₁ / √β) exp(i X₂ / √β) exp(-i X₃ / √β) exp(-i X₄ / √β)` satisfies
   `hsNormSq ((√β : ℂ) • (U_p - 1) - I • (X₁ + X₂ - X₃ - X₄)) ≤ (6 / β) * (∑ j, hsNormSq X_j)²`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Hermitian Basis Trace and Determinant-`1` Exponential Map -/

theorem trace_hermitianBasis (N : ℕ) (α : Fin N × Fin N) :
    (TruthMines.Core.hermitianBasis N α).trace = if α.1 = α.2 then 1 else 0 := by
  have h := TruthMines.Core.hsInner_hermitianBasis_eq N α (1 : Matrix (Fin N) (Fin N) ℂ)
  have hhs : TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) 1 =
      (TruthMines.Core.hermitianBasis N α).trace := by
    unfold TruthMines.Core.hsInner
    rw [(TruthMines.Core.hermitianBasis_isHermitian N α).eq, mul_one]
  rw [hhs] at h
  rcases α with ⟨i, j⟩
  dsimp only at h ⊢
  split_ifs with hdiag
  · subst hdiag; simp [h]
  · by_cases hlt : i < j
    · have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) j i = 0 :=
        Matrix.one_apply_ne (Ne.symm (ne_of_lt hlt))
      have h2 : (1 : Matrix (Fin N) (Fin N) ℂ) i j = 0 :=
        Matrix.one_apply_ne (ne_of_lt hlt)
      simp [h, hdiag, hlt, h1, h2]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hdiag)
      have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) j i = 0 :=
        Matrix.one_apply_ne (ne_of_lt hgt)
      have h2 : (1 : Matrix (Fin N) (Fin N) ℂ) i j = 0 :=
        Matrix.one_apply_ne (Ne.symm (ne_of_lt hgt))
      simp [h, hdiag, hlt, h1, h2]

/-- For every Hermitian matrix `B` with `Tr(B) = 0`, `exp(t i B)` has determinant `1` and thus
lies in `SU(N)`. -/
theorem det_unitaryExp_eq_one_of_trace_eq_zero {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) :
    (TruthMines.Core.unitaryExp B t).det = 1 := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hBH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N) ℂ := hBH.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let lam : Fin N → ℂ := Complex.ofReal ∘ hBH.eigenvalues
  have hB_spec : B = U * Matrix.diagonal lam * Uᴴ := by
    have hs := hBH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hs
  let g : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    U * Matrix.diagonal (fun k => Complex.exp ((s : ℂ) * Complex.I * lam k)) * Uᴴ
  have hg_mul : ∀ s₁ s₂ : ℝ, g s₁ * g s₂ = g (s₁ + s₂) := by
    intro s₁ s₂
    dsimp only [g]
    calc
      (U * Matrix.diagonal (fun k => Complex.exp ((s₁ : ℂ) * Complex.I * lam k)) * Uᴴ) *
          (U * Matrix.diagonal (fun k => Complex.exp ((s₂ : ℂ) * Complex.I * lam k)) * Uᴴ)
          = U * (Matrix.diagonal (fun k => Complex.exp ((s₁ : ℂ) * Complex.I * lam k)) *
              ((Uᴴ * U) *
                Matrix.diagonal (fun k => Complex.exp ((s₂ : ℂ) * Complex.I * lam k)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k =>
            Complex.exp (((s₁ + s₂ : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
            rw [hUhU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            have hdiag : (fun i => Complex.exp ((s₁ : ℂ) * Complex.I * lam i) *
                Complex.exp ((s₂ : ℂ) * Complex.I * lam i)) =
                (fun k => Complex.exp (((s₁ + s₂ : ℝ) : ℂ) * Complex.I * lam k)) := by
              funext k
              rw [← Complex.exp_add]
              push_cast
              ring_nf
            rw [hdiag]
  have hg_zero : g 0 = 1 := by
    dsimp only [g]; simp [hUUh]
  have hg_deriv : ∀ (s : ℝ) (i j : Fin N),
      HasDerivAt (fun r => g (-r) i j) ((-((Complex.I • B) * g (-s))) i j) s := by
    intro s i j
    have hprod : (Complex.I • B) * g (-s) =
        U * Matrix.diagonal (fun k =>
          Complex.I * lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
      dsimp only [g]
      rw [Matrix.smul_mul, hB_spec]
      calc
        Complex.I • ((U * Matrix.diagonal lam * Uᴴ) *
            (U * Matrix.diagonal (fun k =>
              Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ))
            = Complex.I • (U * (Matrix.diagonal lam *
                ((Uᴴ * U) * Matrix.diagonal (fun k =>
                  Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)))) * Uᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k =>
              Complex.I * lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
              rw [hUhU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              have hsm : Complex.I • (U * Matrix.diagonal (fun k =>
                  lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ) =
                  U * (Complex.I • Matrix.diagonal (fun k =>
                    lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k))) * Uᴴ := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
              rw [hsm]
              congr 2
              ext a b
              simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero]
              split_ifs <;> ring
    have hentry : ∀ r : ℝ, g (-r) i j =
        ∑ k : Fin N, U i k * Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k) * (Uᴴ) k j := by
      intro r; dsimp only [g]; simp [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [hentry]
    have hrhs : (-((Complex.I • B) * g (-s))) i j =
        ∑ k : Fin N, U i k *
          ((-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) *
          (Uᴴ) k j := by
      rw [Matrix.neg_apply, hprod, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hrhs]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k))
        ((-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) s := by
      have h1 := hasDerivAt_exp_smul_const (-Complex.I * lam k) s
      have hfn : (fun r : ℝ => NormedSpace.exp (r • (-Complex.I * lam k))) =
          fun r : ℝ => Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k) := by
        funext r
        rw [Complex.exp_eq_exp_ℂ]
        congr 1
        simp only [Complex.real_smul]
        push_cast; ring
      have hval : NormedSpace.exp (s • (-Complex.I * lam k)) * (-Complex.I * lam k) =
          (-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k) := by
        rw [Complex.exp_eq_exp_ℂ, mul_comm]
        congr 2
        simp only [Complex.real_smul]
        push_cast; ring
      rwa [hfn, hval] at h1
    simpa [mul_assoc] using (hexp.const_mul (U i k)).mul_const ((Uᴴ) k j)
  have hf_eq_g : TruthMines.Core.unitaryExp B t = g t := by
    let H : ℝ → Matrix (Fin N) (Fin N) ℂ := fun r => TruthMines.Core.unitaryExp B r * g (-r)
    have hH_const : ∀ i j : Fin N, H t i j = H 0 i j := by
      intro i j
      have hH_deriv : ∀ s : ℝ, HasDerivAt (fun r => H r i j) 0 s := by
        intro s
        have hentry : (fun r => H r i j) =
            fun r => ∑ k : Fin N, TruthMines.Core.unitaryExp B r i k * g (-r) k j := by
          funext r; simp [H, Matrix.mul_apply]
        rw [hentry]
        have hsum : HasDerivAt
            (fun r => ∑ k : Fin N, TruthMines.Core.unitaryExp B r i k * g (-r) k j)
            (∑ k : Fin N,
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j +
                TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j)) s := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          have hd1 : HasDerivAt (fun r => TruthMines.Core.unitaryExp B r i k)
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k) s := by
            have hcurve := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B i k s
            simpa [TruthMines.Core.unitaryExpCurve] using hcurve
          exact hd1.mul (hg_deriv s k j)
        have hzero : (∑ k : Fin N,
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j +
                TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j)) = 0 := by
          rw [Finset.sum_add_distrib]
          have hleft : (∑ k : Fin N,
              (TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j) =
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) * g (-s)) i j := by
            simp only [Matrix.mul_apply]
          have hright : (∑ k : Fin N,
              TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j) =
              -(TruthMines.Core.unitaryExp B s * ((Complex.I • B) * g (-s))) i j := by
            simp [Matrix.mul_apply, ← Finset.sum_neg_distrib]
          rw [hleft, hright, Matrix.mul_assoc, add_neg_cancel]
        rwa [hzero] at hsum
      exact is_const_of_deriv_eq_zero (𝕜 := ℝ) (fun s => (hH_deriv s).differentiableAt)
        (fun s => (hH_deriv s).deriv) t 0
    have hH_eq : H t = 1 := by
      ext i j; rw [hH_const i j]; simp [H, hg_zero, TruthMines.Core.unitaryExp_zero]
    calc
      TruthMines.Core.unitaryExp B t = TruthMines.Core.unitaryExp B t * (g (-t) * g t) := by
        rw [hg_mul, neg_add_cancel, hg_zero, Matrix.mul_one]
      _ = H t * g t := by rw [← Matrix.mul_assoc]
      _ = g t := by rw [hH_eq, Matrix.one_mul]
  rw [hf_eq_g]
  dsimp only [g]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUUh, Matrix.det_one,
    one_mul, Matrix.det_diagonal, ← Complex.exp_sum]
  have hsum_lam : (∑ k : Fin N, lam k) = B.trace := by
    rw [hB_spec, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]
  have hexp_sum : (∑ k : Fin N, (t : ℂ) * Complex.I * lam k) =
      (t : ℂ) * Complex.I * (∑ k : Fin N, lam k) := by
    rw [Finset.mul_sum]
  rw [hexp_sum, hsum_lam, hBtr, mul_zero, Complex.exp_zero]

/-- `exp(t i B)` as an element of `SU(N)` for traceless Hermitian `B`. -/
noncomputable def sunExp {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) : SUN N :=
  ⟨TruthMines.Core.unitaryExp B t, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t,
      det_unitaryExp_eq_one_of_trace_eq_zero hBH hBtr t⟩⟩

/-! ## Section 2: Frobenius Submultiplicativity and Fourth-Order Taylor Estimates -/

theorem hsNormSq_neg {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.hsNormSq (-F) = TruthMines.Core.hsNormSq F := by
  unfold TruthMines.Core.hsNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

theorem re_trace_mul_conjTranspose_eq_hsNormSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (M * Mᴴ).trace.re = TruthMines.Core.hsNormSq M := by
  rw [Matrix.trace_mul_comm]
  have h := congrArg Complex.re (TruthMines.Core.hsInner_self_eq_hsNormSq M)
  simpa [TruthMines.Core.hsInner] using h

theorem re_trace_sq_eq_hsNormSq_of_isHermitian {N : ℕ} {F : Matrix (Fin N) (Fin N) ℂ}
    (hF : F.IsHermitian) :
    (F * F).trace.re = TruthMines.Core.hsNormSq F := by
  have h := re_trace_mul_conjTranspose_eq_hsNormSq F
  rwa [hF.eq] at h

theorem hsNormSq_mul_right_unitary {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    TruthMines.Core.hsNormSq (A * U) = TruthMines.Core.hsNormSq A := by
  rw [← re_trace_mul_conjTranspose_eq_hsNormSq (A * U),
    ← re_trace_mul_conjTranspose_eq_hsNormSq A]
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hprod : (A * U) * (A * U)ᴴ = A * Aᴴ := by
    rw [Matrix.conjTranspose_mul]
    calc (A * U) * (Uᴴ * Aᴴ) = A * (U * Uᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hUU, Matrix.mul_one]
  rw [hprod]

theorem hsNormSq_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.hsNormSq (A * B) ≤
      TruthMines.Core.hsNormSq A * TruthMines.Core.hsNormSq B := by
  have hpt : ∀ i k : Fin N,
      ‖(A * B) i k‖ ^ 2 ≤ (∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ j : Fin N, ‖B j k‖ ^ 2) := by
    intro i k
    have htri : ‖(A * B) i k‖ ≤ ∑ j : Fin N, ‖A i j‖ * ‖B j k‖ := by
      calc ‖∑ j : Fin N, A i j * B j k‖
          ≤ ∑ j : Fin N, ‖A i j * B j k‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, ‖A i j‖ * ‖B j k‖ :=
          Finset.sum_congr rfl fun j _ => norm_mul _ _
    calc ‖(A * B) i k‖ ^ 2
        ≤ (∑ j : Fin N, ‖A i j‖ * ‖B j k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ j : Fin N, ‖B j k‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖B j k‖)
  unfold TruthMines.Core.hsNormSq
  calc (∑ i : Fin N, ∑ k : Fin N, ‖(A * B) i k‖ ^ 2)
      ≤ ∑ i : Fin N, ∑ k : Fin N,
          ((∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ j : Fin N, ‖B j k‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k
    _ = (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) *
          (∑ k : Fin N, ∑ j : Fin N, ‖B j k‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) *
          (∑ j : Fin N, ∑ k : Fin N, ‖B j k‖ ^ 2) := by
        rw [Finset.sum_comm (f := fun k j => ‖B j k‖ ^ 2)]

theorem hsNormSq_add_le_two_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.hsNormSq (A + B) ≤
      2 * (TruthMines.Core.hsNormSq A + TruthMines.Core.hsNormSq B) := by
  unfold TruthMines.Core.hsNormSq
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have htri : ‖(A + B) i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le (A i j) (B i j)
  have hsq : ‖(A + B) i j‖ ^ 2 ≤ (‖A i j‖ + ‖B i j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

theorem hsNormSq_add_three_le {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.hsNormSq (A + B + C) ≤
      3 * (TruthMines.Core.hsNormSq A + TruthMines.Core.hsNormSq B +
        TruthMines.Core.hsNormSq C) := by
  unfold TruthMines.Core.hsNormSq
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have htri : ‖(A + B + C) i j‖ ≤ ‖A i j‖ + ‖B i j‖ + ‖C i j‖ := by
    change ‖(A i j + B i j) + C i j‖ ≤ ‖A i j‖ + ‖B i j‖ + ‖C i j‖
    calc
      ‖(A i j + B i j) + C i j‖ ≤ ‖A i j + B i j‖ + ‖C i j‖ := norm_add_le _ _
      _ ≤ ‖A i j‖ + ‖B i j‖ + ‖C i j‖ := by linarith [norm_add_le (A i j) (B i j)]
  have hsq : ‖(A + B + C) i j‖ ^ 2 ≤ (‖A i j‖ + ‖B i j‖ + ‖C i j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖), sq_nonneg (‖A i j‖ - ‖C i j‖),
    sq_nonneg (‖B i j‖ - ‖C i j‖)]

private theorem abs_re_trace_mul_le_half_add_hsNormSq {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    |(X * Y).trace.re| ≤ (TruthMines.Core.hsNormSq X + TruthMines.Core.hsNormSq Y) / 2 := by
  have h1 : |(X * Y).trace.re| ≤ ‖(X * Y).trace‖ := Complex.abs_re_le_norm _
  have h2 : ‖(X * Y).trace‖ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖ := by
    unfold Matrix.trace Matrix.diag
    calc ‖∑ i : Fin N, ∑ j : Fin N, X i j * Y j i‖
        ≤ ∑ i : Fin N, ‖∑ j : Fin N, X i j * Y j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖X i j * Y j i‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖ :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => norm_mul _ _
  have h3 : (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖) ≤
      (TruthMines.Core.hsNormSq X + TruthMines.Core.hsNormSq Y) / 2 := by
    have hamgm : ∀ i j : Fin N, ‖X i j‖ * ‖Y j i‖ ≤ (‖X i j‖ ^ 2 + ‖Y j i‖ ^ 2) / 2 := by
      intro i j
      nlinarith [sq_nonneg (‖X i j‖ - ‖Y j i‖)]
    calc (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖)
        ≤ ∑ i : Fin N, ∑ j : Fin N, ((‖X i j‖ ^ 2 + ‖Y j i‖ ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hamgm i j
      _ = ((∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2) +
            (∑ i : Fin N, ∑ j : Fin N, ‖Y j i‖ ^ 2)) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = (TruthMines.Core.hsNormSq X + TruthMines.Core.hsNormSq Y) / 2 := by
          unfold TruthMines.Core.hsNormSq
          rw [Finset.sum_comm (f := fun i j => ‖Y j i‖ ^ 2)]
  exact h1.trans (h2.trans h3)

private theorem hasDerivAt_re_trace_mul_unitaryExp {N : ℕ}
    (A F : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (A * TruthMines.Core.unitaryExp F s).trace.re)
      (((Complex.I • (F * A)) * TruthMines.Core.unitaryExp F t).trace.re) t := by
  have hfn :
      (fun s : ℝ => (A * TruthMines.Core.unitaryExp F s).trace.re) =
        fun s => ∑ i : Fin N, (TruthMines.Core.unitaryExpCurve A F s i i).re := by
    funext s
    unfold TruthMines.Core.unitaryExpCurve Matrix.trace Matrix.diag
    exact map_sum Complex.reAddGroupHom _ _
  rw [hfn]
  have hd :
      HasDerivAt (fun s : ℝ => ∑ i : Fin N, (TruthMines.Core.unitaryExpCurve A F s i i).re)
        (∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve A F t * (Complex.I • F)) i i).re) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (TruthMines.Core.hasDerivAt_unitaryExpCurve_entry A F i i t)
  have htr_eq :
      (∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve A F t * (Complex.I • F)) i i).re) =
        (((Complex.I • (F * A)) * TruthMines.Core.unitaryExp F t).trace.re) := by
    have h1 :
        (∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve A F t * (Complex.I • F)) i i).re) =
          (TruthMines.Core.unitaryExpCurve A F t * (Complex.I • F)).trace.re := by
      unfold Matrix.trace Matrix.diag
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h1]
    congr 1
    unfold TruthMines.Core.unitaryExpCurve
    rw [Matrix.trace_mul_comm, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.smul_mul]
  rwa [htr_eq] at hd

private theorem mvt_step_of_deriv_bound {f f' : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hdf : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hbd : ∀ t, 0 ≤ t → |f' t| ≤ C * t ^ k) {t : ℝ} (ht : 0 ≤ t) :
    |f t| ≤ (C / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) := by
  have hdiff_f : Differentiable ℝ f := fun u => (hdf u).differentiableAt
  have hd_poly : ∀ u : ℝ,
      HasDerivAt (fun x : ℝ => (C / ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1)) (C * u ^ k) u := by
    intro u
    have hp := (hasDerivAt_pow (k + 1) u).const_mul (C / ((k + 1 : ℕ) : ℝ))
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    convert hp using 1
    simp only [Nat.add_sub_cancel]
    field_simp [hne]
  have hmono_pos :
      MonotoneOn (fun u => (C / ((k + 1 : ℕ) : ℝ)) * u ^ (k + 1) - f u) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_const.mul (continuous_pow (k + 1))).sub hdiff_f.continuous).continuousOn
      (((differentiable_pow (k + 1)).const_mul _).sub hdiff_f).differentiableOn ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [((hd_poly u).fun_sub (hdf u)).deriv]
    linarith [(abs_le.mp (hbd u (le_of_lt hu))).2]
  have hmono_neg :
      MonotoneOn (fun u => (C / ((k + 1 : ℕ) : ℝ)) * u ^ (k + 1) + f u) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_const.mul (continuous_pow (k + 1))).add hdiff_f.continuous).continuousOn
      (((differentiable_pow (k + 1)).const_mul _).add hdiff_f).differentiableOn ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [((hd_poly u).fun_add (hdf u)).deriv]
    linarith [(abs_le.mp (hbd u (le_of_lt hu))).1]
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have ht_mem : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht
  have h1 := hmono_pos h0_mem ht_mem ht
  have h2 := hmono_neg h0_mem ht_mem ht
  simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, sub_zero, add_zero] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem re_I_mul_trace_eq_zero_of_isHermitian {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    ((Complex.I • H).trace).re = 0 := by
  have hst : star H.trace = H.trace := by
    have h1 : star H.trace = (Hᴴ).trace := by
      unfold Matrix.trace Matrix.diag
      simp only [Complex.star_def, map_sum, Matrix.conjTranspose_apply]
    rw [h1, hH.eq]
  have him : H.trace.im = 0 := Complex.conj_eq_iff_im.mp hst
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
  linarith

private theorem unitaryExp_trace_taylor_nonneg {N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℂ} (hF : F.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    (N : ℝ) - (TruthMines.Core.unitaryExp F s).trace.re ≤
        (TruthMines.Core.hsNormSq F / 2) * s ^ 2 ∧
    |((Complex.I • F) * TruthMines.Core.unitaryExp F s).trace.re +
        TruthMines.Core.hsNormSq F * s| ≤
      ((TruthMines.Core.hsNormSq F) ^ 2 / 6) * s ^ 3 ∧
    |((TruthMines.Core.unitaryExp F s).trace.re) - (N : ℝ) +
        (TruthMines.Core.hsNormSq F / 2) * s ^ 2| ≤
      ((TruthMines.Core.hsNormSq F) ^ 2 / 24) * s ^ 4 := by
  let A₀ : Matrix (Fin N) (Fin N) ℂ := 1
  let A₁ : Matrix (Fin N) (Fin N) ℂ := Complex.I • F
  let A₂ : Matrix (Fin N) (Fin N) ℂ := -(F * F)
  let A₃ : Matrix (Fin N) (Fin N) ℂ := -(Complex.I • (F * (F * F)))
  let A₄ : Matrix (Fin N) (Fin N) ℂ := (F * F) * (F * F)
  let g₀ : ℝ → ℝ := fun t => (A₀ * TruthMines.Core.unitaryExp F t).trace.re
  let g₁ : ℝ → ℝ := fun t => (A₁ * TruthMines.Core.unitaryExp F t).trace.re
  let g₂ : ℝ → ℝ := fun t => (A₂ * TruthMines.Core.unitaryExp F t).trace.re
  let g₃ : ℝ → ℝ := fun t => (A₃ * TruthMines.Core.unitaryExp F t).trace.re
  let g₄ : ℝ → ℝ := fun t => (A₄ * TruthMines.Core.unitaryExp F t).trace.re
  have hA₁ : Complex.I • (F * A₀) = A₁ := by dsimp [A₀, A₁]; rw [Matrix.mul_one]
  have hA₂ : Complex.I • (F * A₁) = A₂ := by
    dsimp [A₁, A₂]; rw [Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hA₃ : Complex.I • (F * A₂) = A₃ := by
    dsimp [A₂, A₃]; rw [Matrix.mul_neg, smul_neg]
  have hA₄ : Complex.I • (F * A₃) = A₄ := by
    dsimp [A₃, A₄]
    rw [Matrix.mul_neg, Matrix.mul_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg, Matrix.mul_assoc]
  have hd₀ : ∀ t, HasDerivAt g₀ (g₁ t) t := fun t => by
    have h := hasDerivAt_re_trace_mul_unitaryExp A₀ F t; rwa [hA₁] at h
  have hd₁ : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t => by
    have h := hasDerivAt_re_trace_mul_unitaryExp A₁ F t; rwa [hA₂] at h
  have hd₂ : ∀ t, HasDerivAt g₂ (g₃ t) t := fun t => by
    have h := hasDerivAt_re_trace_mul_unitaryExp A₂ F t; rwa [hA₃] at h
  have hd₃ : ∀ t, HasDerivAt g₃ (g₄ t) t := fun t => by
    have h := hasDerivAt_re_trace_mul_unitaryExp A₃ F t; rwa [hA₄] at h
  have hg₀_zero : g₀ 0 = (N : ℝ) := by
    dsimp [g₀, A₀]
    rw [TruthMines.Core.unitaryExp_zero, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]; simp
  have hg₁_zero : g₁ 0 = 0 := by
    dsimp [g₁, A₁]; rw [TruthMines.Core.unitaryExp_zero, Matrix.mul_one]
    exact re_I_mul_trace_eq_zero_of_isHermitian hF
  have hg₂_zero : g₂ 0 = -TruthMines.Core.hsNormSq F := by
    dsimp [g₂, A₂]
    rw [TruthMines.Core.unitaryExp_zero, Matrix.mul_one, Matrix.trace_neg, Complex.neg_re,
      re_trace_sq_eq_hsNormSq_of_isHermitian hF]
  have hF3_herm : (F * (F * F)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF.eq,
      Matrix.mul_assoc]
  have hg₃_zero : g₃ 0 = 0 := by
    dsimp [g₃, A₃]
    rw [TruthMines.Core.unitaryExp_zero, Matrix.mul_one, Matrix.trace_neg, Complex.neg_re,
      re_I_mul_trace_eq_zero_of_isHermitian hF3_herm, neg_zero]
  have hM₂ : ∀ t : ℝ, |g₂ t| ≤ TruthMines.Core.hsNormSq F := by
    intro t
    dsimp [g₂, A₂]
    rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, abs_neg, Matrix.mul_assoc]
    have h1 := abs_re_trace_mul_le_half_add_hsNormSq F (F * TruthMines.Core.unitaryExp F t)
    rw [hsNormSq_mul_right_unitary F (TruthMines.Core.unitaryExp_mem_unitaryGroup hF t)] at h1
    linarith
  have hM₄ : ∀ t : ℝ, |g₄ t| ≤ (TruthMines.Core.hsNormSq F) ^ 2 := by
    intro t
    dsimp [g₄, A₄]
    rw [Matrix.mul_assoc]
    refine (abs_re_trace_mul_le_half_add_hsNormSq (F * F)
      ((F * F) * TruthMines.Core.unitaryExp F t)).trans ?_
    rw [hsNormSq_mul_right_unitary (F * F) (TruthMines.Core.unitaryExp_mem_unitaryGroup hF t)]
    have hsq : TruthMines.Core.hsNormSq (F * F) ≤ (TruthMines.Core.hsNormSq F) ^ 2 := by
      rw [sq]; exact hsNormSq_mul_le F F
    linarith
  -- Second-order bound on g₀:
  have h1_coarse : ∀ t, 0 ≤ t → |g₁ t| ≤ (TruthMines.Core.hsNormSq F / ((0 + 1 : ℕ) : ℝ)) * t ^ 1 :=
    fun t ht => mvt_step_of_deriv_bound hd₁ hg₁_zero (fun u _ => by simpa using hM₂ u) ht
  have h0_coarse : |g₀ s - g₀ 0| ≤
      ((TruthMines.Core.hsNormSq F / 1) / ((1 + 1 : ℕ) : ℝ)) * s ^ 2 :=
    mvt_step_of_deriv_bound (fun t => (hd₀ t).sub_const (g₀ 0)) (sub_self _)
      (fun u hu => by simpa using h1_coarse u hu) hs
  -- Fourth-order bounds on g₁ and g₀:
  have h3 : ∀ t, 0 ≤ t → |g₃ t| ≤ ((TruthMines.Core.hsNormSq F) ^ 2 / ((0 + 1 : ℕ) : ℝ)) * t ^ 1 :=
    fun t ht => mvt_step_of_deriv_bound hd₃ hg₃_zero (fun u _ => by simpa using hM₄ u) ht
  have h2 : ∀ t, 0 ≤ t → |g₂ t - g₂ 0| ≤
      (((TruthMines.Core.hsNormSq F) ^ 2 / 1) / ((1 + 1 : ℕ) : ℝ)) * t ^ 2 :=
    fun t ht => mvt_step_of_deriv_bound (fun u => (hd₂ u).sub_const (g₂ 0)) (sub_self _)
      (fun u hu => by simpa using h3 u hu) ht
  have h1_all : ∀ t, 0 ≤ t → |g₁ t - g₂ 0 * t| ≤
      ((((TruthMines.Core.hsNormSq F) ^ 2 / 1) / 2) / ((2 + 1 : ℕ) : ℝ)) * t ^ 3 :=
    fun t ht => mvt_step_of_deriv_bound
      (fun u => (hd₁ u).fun_sub ((hasDerivAt_id u).const_mul (g₂ 0)))
      (by simp [hg₁_zero])
      (fun u hu => by simpa using h2 u hu) ht
  have h1_fine := h1_all s hs
  have hd_quad : ∀ t, HasDerivAt (fun x : ℝ => (g₂ 0 / 2) * x ^ 2) (g₂ 0 * t) t := by
    intro t; convert (hasDerivAt_pow 2 t).const_mul (g₂ 0 / 2) using 1; ring
  have h0_fine : |g₀ s - g₀ 0 - (g₂ 0 / 2) * s ^ 2| ≤
      (((((TruthMines.Core.hsNormSq F) ^ 2 / 1) / 2) / 3) / ((3 + 1 : ℕ) : ℝ)) * s ^ 4 :=
    mvt_step_of_deriv_bound
      (fun u => ((hd₀ u).sub_const (g₀ 0)).fun_sub (hd_quad u))
      (by simp)
      (fun u hu => by
        have h := h1_all u hu
        have hnum : ((((TruthMines.Core.hsNormSq F) ^ 2 / 1) / 2) / ((2 + 1 : ℕ) : ℝ)) =
            (((TruthMines.Core.hsNormSq F) ^ 2 / 1) / 2) / 3 := by push_cast; ring
        rwa [hnum] at h) hs
  have hg₀_s : g₀ s = (TruthMines.Core.unitaryExp F s).trace.re := by
    dsimp [g₀, A₀]; rw [Matrix.one_mul]
  rw [hg₀_s, hg₀_zero] at h0_coarse h0_fine
  rw [hg₂_zero] at h1_fine h0_fine
  have h0c_eq : ((TruthMines.Core.hsNormSq F / 1) / ((1 + 1 : ℕ) : ℝ)) =
      TruthMines.Core.hsNormSq F / 2 := by push_cast; ring
  have h1f_eq : ((((TruthMines.Core.hsNormSq F) ^ 2 / 1) / 2) / ((2 + 1 : ℕ) : ℝ)) =
      (TruthMines.Core.hsNormSq F) ^ 2 / 6 := by push_cast; ring
  have h0f_eq : (((((TruthMines.Core.hsNormSq F) ^ 2 / 1) / 2) / 3) / ((3 + 1 : ℕ) : ℝ)) =
      (TruthMines.Core.hsNormSq F) ^ 2 / 24 := by push_cast; ring
  rw [h0c_eq] at h0_coarse
  rw [h1f_eq] at h1_fine
  rw [h0f_eq] at h0_fine
  refine ⟨by linarith [(abs_le.mp h0_coarse).1], ?_, ?_⟩
  · have hrew1 : g₁ s - -TruthMines.Core.hsNormSq F * s =
        ((Complex.I • F) * TruthMines.Core.unitaryExp F s).trace.re +
          TruthMines.Core.hsNormSq F * s := by dsimp [g₁, A₁]; ring
    rwa [hrew1] at h1_fine
  · have hrew0 :
        (TruthMines.Core.unitaryExp F s).trace.re - (N : ℝ) -
            (-TruthMines.Core.hsNormSq F / 2) * s ^ 2 =
          (TruthMines.Core.unitaryExp F s).trace.re - (N : ℝ) +
            (TruthMines.Core.hsNormSq F / 2) * s ^ 2 := by ring
    rwa [hrew0] at h0_fine

/-! ## Section 3: Single-Link and Four-Link Plaquette Product Linearization -/

/-- **First-Order Unitary Exponential Chord Bound**:
`hsNormSq (unitaryExp F s - 1) ≤ s² * hsNormSq F` for all Hermitian `F` and `s ∈ ℝ`. -/
theorem hsNormSq_unitaryExp_sub_one_le {N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℂ} (hF : F.IsHermitian) (s : ℝ) :
    TruthMines.Core.hsNormSq (TruthMines.Core.unitaryExp F s - 1) ≤
      s ^ 2 * TruthMines.Core.hsNormSq F := by
  have hU := TruthMines.Core.unitaryExp_mem_unitaryGroup hF s
  have hdef : TruthMines.Core.hsNormSq (TruthMines.Core.unitaryExp F s - 1) =
      2 * ((N : ℝ) - (TruthMines.Core.unitaryExp F s).trace.re) := by
    have hneg : TruthMines.Core.unitaryExp F s - 1 = -(1 - TruthMines.Core.unitaryExp F s) := by
      abel
    rw [hneg, hsNormSq_neg]
    have hWW : (TruthMines.Core.unitaryExp F s)ᴴ * TruthMines.Core.unitaryExp F s = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hU
    have hre := congrArg Complex.re
      (TruthMines.Core.hsInner_self_eq_hsNormSq (1 - TruthMines.Core.unitaryExp F s))
    rw [Complex.ofReal_re] at hre
    rw [← hre]
    unfold TruthMines.Core.hsInner
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hWW,
      Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_conjTranspose, Complex.sub_re, Complex.star_def, Complex.conj_re,
      Complex.natCast_re]
    ring
  rw [hdef]
  by_cases hs : 0 ≤ s
  · have h := (unitaryExp_trace_taylor_nonneg hF hs).1
    linarith
  · have hns : 0 ≤ -s := by linarith
    have hnegF : (-F).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hF.eq]
    have hexp_eq : TruthMines.Core.unitaryExp F s = TruthMines.Core.unitaryExp (-F) (-s) := by
      unfold TruthMines.Core.unitaryExp
      have harg : s • (Complex.I • F) = (-s) • (Complex.I • (-F)) := by
        rw [smul_neg, neg_smul, smul_neg, neg_neg]
      rw [harg]
    have h := (unitaryExp_trace_taylor_nonneg hnegF hns).1
    rw [← hexp_eq, hsNormSq_neg] at h
    have hs2 : (-s) ^ 2 = s ^ 2 := by ring
    rw [hs2] at h
    linarith

/-- **Second-Order Unitary Exponential Linearization Remainder Bound**:
`hsNormSq ((unitaryExp F s - 1) - (s : ℂ) • (I • F)) ≤ (5 / 12) * s⁴ * (hsNormSq F)²`
for every Hermitian `F ∈ M_N(ℂ)` and `s ∈ ℝ`. -/
theorem hsNormSq_unitaryExp_sub_one_sub_linear_le {N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℂ} (hF : F.IsHermitian) (s : ℝ) :
    TruthMines.Core.hsNormSq
        ((TruthMines.Core.unitaryExp F s - 1) - (s : ℂ) • (Complex.I • F)) ≤
      (5 / 12 : ℝ) * s ^ 4 * (TruthMines.Core.hsNormSq F) ^ 2 := by
  have nonneg_case : ∀ {G : Matrix (Fin N) (Fin N) ℂ} (_hG : G.IsHermitian) {t : ℝ}, 0 ≤ t →
      TruthMines.Core.hsNormSq
          ((TruthMines.Core.unitaryExp G t - 1) - (t : ℂ) • (Complex.I • G)) ≤
        (5 / 12 : ℝ) * t ^ 4 * (TruthMines.Core.hsNormSq G) ^ 2 := by
    intro G hG t ht
    let W : Matrix (Fin N) (Fin N) ℂ := TruthMines.Core.unitaryExp G t
    let L : Matrix (Fin N) (Fin N) ℂ := (t : ℂ) • (Complex.I • G)
    have hW_U : W ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      TruthMines.Core.unitaryExp_mem_unitaryGroup hG t
    have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_U
    have hL_conj : Lᴴ = -L := by
      dsimp only [L]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hG.eq,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg]
    have hLL : (Lᴴ * L).trace.re = t ^ 2 * TruthMines.Core.hsNormSq G := by
      have hre := congrArg Complex.re (TruthMines.Core.hsInner_self_eq_hsNormSq L)
      rw [Complex.ofReal_re] at hre
      unfold TruthMines.Core.hsInner at hre
      rw [hre]
      dsimp only [L]
      rw [TruthMines.Core.hsNormSq_smul, TruthMines.Core.hsNormSq_smul,
        Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_I, one_pow, one_mul]
    have hcross : ((W - 1)ᴴ * L).trace.re =
        -t * ((Complex.I • G) * W).trace.re := by
      have hst : (((W - 1)ᴴ * L).trace).re = ((Lᴴ * (W - 1)).trace).re := by
        have hc : ((W - 1)ᴴ * L)ᴴ = Lᴴ * (W - 1) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [← hc, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
      rw [hst, hL_conj, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.trace_neg, Matrix.trace_sub, Complex.neg_re, Complex.sub_re]
      have hL_tr0 : L.trace.re = 0 := by
        dsimp only [L]
        rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
          re_I_mul_trace_eq_zero_of_isHermitian hG, mul_zero]
      have hLW : (L * W).trace.re = t * ((Complex.I • G) * W).trace.re := by
        dsimp only [L]
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [hL_tr0, hLW]; ring
    have hexpand : TruthMines.Core.hsNormSq ((W - 1) - L) =
        2 * ((N : ℝ) - W.trace.re) + t ^ 2 * TruthMines.Core.hsNormSq G +
          2 * t * ((Complex.I • G) * W).trace.re := by
      have hre := congrArg Complex.re (TruthMines.Core.hsInner_self_eq_hsNormSq ((W - 1) - L))
      rw [Complex.ofReal_re] at hre
      rw [← hre]
      unfold TruthMines.Core.hsInner
      have hsym : ((Lᴴ * (W - 1)).trace).re = (((W - 1)ᴴ * L).trace).re := by
        have hc : ((W - 1)ᴴ * L)ᴴ = Lᴴ * (W - 1) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [← hc, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
      have hW1 : ((W - 1)ᴴ * (W - 1)).trace.re = 2 * ((N : ℝ) - W.trace.re) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hWW,
          Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
          Matrix.trace_conjTranspose, Complex.sub_re, Complex.star_def,
          Complex.conj_re, Complex.natCast_re]
        ring
      have hsplit : ((W - 1 - L)ᴴ * (W - 1 - L)).trace.re =
          ((W - 1)ᴴ * (W - 1)).trace.re - ((W - 1)ᴴ * L).trace.re -
            ((Lᴴ * (W - 1)).trace.re - (Lᴴ * L).trace.re) := by
        have h1 : (W - 1 - L)ᴴ * (W - 1 - L) =
            ((W - 1)ᴴ * (W - 1) - (W - 1)ᴴ * L) - (Lᴴ * (W - 1) - Lᴴ * L) := by
          rw [Matrix.conjTranspose_sub]
          noncomm_ring
        rw [h1]
        simp only [Matrix.trace_sub, Complex.sub_re]
      rw [hsplit, hsym, hW1, hLL, hcross]
      ring
    rcases unitaryExp_trace_taylor_nonneg hG ht with ⟨_, h1_bd, h0_bd⟩
    have h0_up : 2 * ((N : ℝ) - W.trace.re) ≤
        TruthMines.Core.hsNormSq G * t ^ 2 +
          ((TruthMines.Core.hsNormSq G) ^ 2 / 12) * t ^ 4 := by
      dsimp only [W]
      linarith [(abs_le.mp h0_bd).1]
    have h1_up : 2 * t * ((Complex.I • G) * W).trace.re ≤
        -2 * TruthMines.Core.hsNormSq G * t ^ 2 +
          ((TruthMines.Core.hsNormSq G) ^ 2 / 3) * t ^ 4 := by
      dsimp only [W]
      have hu : ((Complex.I • G) * TruthMines.Core.unitaryExp G t).trace.re ≤
          -TruthMines.Core.hsNormSq G * t +
            ((TruthMines.Core.hsNormSq G) ^ 2 / 6) * t ^ 3 := by
        linarith [(abs_le.mp h1_bd).2]
      have hmul := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 2 * t)
      linarith
    change TruthMines.Core.hsNormSq ((W - 1) - L) ≤ _
    rw [hexpand]
    linarith
  by_cases hs : 0 ≤ s
  · exact nonneg_case hF hs
  · have hns : 0 ≤ -s := by linarith
    have hnegF : (-F).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hF.eq]
    have hexp_eq : TruthMines.Core.unitaryExp F s = TruthMines.Core.unitaryExp (-F) (-s) := by
      unfold TruthMines.Core.unitaryExp
      have harg : s • (Complex.I • F) = (-s) • (Complex.I • (-F)) := by
        rw [smul_neg, neg_smul, smul_neg, neg_neg]
      rw [harg]
    have hlin_eq : (s : ℂ) • (Complex.I • F) = ((-s : ℝ) : ℂ) • (Complex.I • (-F)) := by
      push_cast; rw [smul_neg, neg_smul, smul_neg, neg_neg]
    rw [hexp_eq, hlin_eq]
    have h := nonneg_case hnegF hns
    rw [hsNormSq_neg] at h
    have hs4 : (-s) ^ 4 = s ^ 4 := by ring
    rwa [hs4] at h

/-- Two-factor product linearization identity and Frobenius norm bound:
`(W₁ * W₂ - 1) - (L₁ + L₂) = (W₁ - 1 - L₁) + (W₂ - 1 - L₂) + (W₁ - 1) * (W₂ - 1)`. -/
theorem hsNormSq_mul_sub_one_sub_add_le {N : ℕ}
    (W₁ W₂ L₁ L₂ : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.hsNormSq ((W₁ * W₂ - 1) - (L₁ + L₂)) ≤
      3 * (TruthMines.Core.hsNormSq (W₁ - 1 - L₁) +
        TruthMines.Core.hsNormSq (W₂ - 1 - L₂) +
        TruthMines.Core.hsNormSq (W₁ - 1) * TruthMines.Core.hsNormSq (W₂ - 1)) := by
  have hid : (W₁ * W₂ - 1) - (L₁ + L₂) =
      (W₁ - 1 - L₁) + (W₂ - 1 - L₂) + (W₁ - 1) * (W₂ - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hid]
  refine (hsNormSq_add_three_le _ _ _).trans ?_
  have hmul := hsNormSq_mul_le (W₁ - 1) (W₂ - 1)
  linarith

/-- **Non-Asymptotic Four-Exponential Plaquette Product Linearization Bound**:
For any four Hermitian matrices `X₁, X₂, X₃, X₄ ∈ M_N(ℂ)` and any real scale `s ∈ ℝ`,
`U_p(s) = exp(i s X₁) exp(i s X₂) exp(i s (-X₃)) exp(i s (-X₄))` satisfies
`hsNormSq ((U_p(s) - 1) - (s : ℂ) • (I • (X₁ + X₂ - X₃ - X₄))) ≤
  6 * s⁴ * (hsNormSq X₁ + hsNormSq X₂ + hsNormSq X₃ + hsNormSq X₄)²`. -/
theorem hsNormSq_fourExp_plaquette_sub_linear_le {N : ℕ}
    {X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    (hX₃ : X₃.IsHermitian) (hX₄ : X₄.IsHermitian) (s : ℝ) :
    let W₁ := TruthMines.Core.unitaryExp X₁ s
    let W₂ := TruthMines.Core.unitaryExp X₂ s
    let W₃ := TruthMines.Core.unitaryExp (-X₃) s
    let W₄ := TruthMines.Core.unitaryExp (-X₄) s
    TruthMines.Core.hsNormSq
        ((W₁ * W₂ * W₃ * W₄ - 1) -
          (s : ℂ) • (Complex.I • (X₁ + X₂ - X₃ - X₄))) ≤
      6 * s ^ 4 *
        (TruthMines.Core.hsNormSq X₁ + TruthMines.Core.hsNormSq X₂ +
          TruthMines.Core.hsNormSq X₃ + TruthMines.Core.hsNormSq X₄) ^ 2 := by
  intro W₁ W₂ W₃ W₄
  have hX₃' : (-X₃).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hX₃.eq]
  have hX₄' : (-X₄).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hX₄.eq]
  let E₁ := TruthMines.Core.hsNormSq X₁
  let E₂ := TruthMines.Core.hsNormSq X₂
  let E₃ := TruthMines.Core.hsNormSq X₃
  let E₄ := TruthMines.Core.hsNormSq X₄
  have hE₁ : 0 ≤ E₁ := TruthMines.Core.hsNormSq_nonneg _
  have hE₂ : 0 ≤ E₂ := TruthMines.Core.hsNormSq_nonneg _
  have hE₃ : 0 ≤ E₃ := TruthMines.Core.hsNormSq_nonneg _
  have hE₄ : 0 ≤ E₄ := TruthMines.Core.hsNormSq_nonneg _
  let L₁ : Matrix (Fin N) (Fin N) ℂ := (s : ℂ) • (Complex.I • X₁)
  let L₂ : Matrix (Fin N) (Fin N) ℂ := (s : ℂ) • (Complex.I • X₂)
  let L₃ : Matrix (Fin N) (Fin N) ℂ := (s : ℂ) • (Complex.I • (-X₃))
  let L₄ : Matrix (Fin N) (Fin N) ℂ := (s : ℂ) • (Complex.I • (-X₄))
  have hc1 : TruthMines.Core.hsNormSq (W₁ - 1) ≤ s ^ 2 * E₁ :=
    hsNormSq_unitaryExp_sub_one_le hX₁ s
  have hc2 : TruthMines.Core.hsNormSq (W₂ - 1) ≤ s ^ 2 * E₂ :=
    hsNormSq_unitaryExp_sub_one_le hX₂ s
  have hc3 : TruthMines.Core.hsNormSq (W₃ - 1) ≤ s ^ 2 * E₃ := by
    simpa [E₃, hsNormSq_neg] using hsNormSq_unitaryExp_sub_one_le hX₃' s
  have hc4 : TruthMines.Core.hsNormSq (W₄ - 1) ≤ s ^ 2 * E₄ := by
    simpa [E₄, hsNormSq_neg] using hsNormSq_unitaryExp_sub_one_le hX₄' s
  have hr1 : TruthMines.Core.hsNormSq (W₁ - 1 - L₁) ≤ (5 / 12 : ℝ) * s ^ 4 * E₁ ^ 2 :=
    hsNormSq_unitaryExp_sub_one_sub_linear_le hX₁ s
  have hr2 : TruthMines.Core.hsNormSq (W₂ - 1 - L₂) ≤ (5 / 12 : ℝ) * s ^ 4 * E₂ ^ 2 :=
    hsNormSq_unitaryExp_sub_one_sub_linear_le hX₂ s
  have hr3 : TruthMines.Core.hsNormSq (W₃ - 1 - L₃) ≤ (5 / 12 : ℝ) * s ^ 4 * E₃ ^ 2 := by
    have h := hsNormSq_unitaryExp_sub_one_sub_linear_le hX₃' s
    rwa [hsNormSq_neg] at h
  have hr4 : TruthMines.Core.hsNormSq (W₄ - 1 - L₄) ≤ (5 / 12 : ℝ) * s ^ 4 * E₄ ^ 2 := by
    have h := hsNormSq_unitaryExp_sub_one_sub_linear_le hX₄' s
    rwa [hsNormSq_neg] at h
  have h12_lin : TruthMines.Core.hsNormSq ((W₁ * W₂ - 1) - (L₁ + L₂)) ≤
      (3 / 2 : ℝ) * s ^ 4 * (E₁ + E₂) ^ 2 := by
    have h := hsNormSq_mul_sub_one_sub_add_le W₁ W₂ L₁ L₂
    have hp : TruthMines.Core.hsNormSq (W₁ - 1) * TruthMines.Core.hsNormSq (W₂ - 1) ≤
        s ^ 4 * (E₁ * E₂) := by
      calc
        TruthMines.Core.hsNormSq (W₁ - 1) * TruthMines.Core.hsNormSq (W₂ - 1)
            ≤ (s ^ 2 * E₁) * (s ^ 2 * E₂) :=
              mul_le_mul hc1 hc2 (TruthMines.Core.hsNormSq_nonneg _) (by positivity)
        _ = s ^ 4 * (E₁ * E₂) := by ring
    nlinarith [sq_nonneg (s ^ 2), sq_nonneg E₁, sq_nonneg E₂]
  have h34_lin : TruthMines.Core.hsNormSq ((W₃ * W₄ - 1) - (L₃ + L₄)) ≤
      (3 / 2 : ℝ) * s ^ 4 * (E₃ + E₄) ^ 2 := by
    have h := hsNormSq_mul_sub_one_sub_add_le W₃ W₄ L₃ L₄
    have hp : TruthMines.Core.hsNormSq (W₃ - 1) * TruthMines.Core.hsNormSq (W₄ - 1) ≤
        s ^ 4 * (E₃ * E₄) := by
      calc
        TruthMines.Core.hsNormSq (W₃ - 1) * TruthMines.Core.hsNormSq (W₄ - 1)
            ≤ (s ^ 2 * E₃) * (s ^ 2 * E₄) :=
              mul_le_mul hc3 hc4 (TruthMines.Core.hsNormSq_nonneg _) (by positivity)
        _ = s ^ 4 * (E₃ * E₄) := by ring
    nlinarith [sq_nonneg (s ^ 2), sq_nonneg E₃, sq_nonneg E₄]
  have h12_chord : TruthMines.Core.hsNormSq (W₁ * W₂ - 1) ≤ 2 * s ^ 2 * (E₁ + E₂) := by
    have hid : W₁ * W₂ - 1 = (W₁ - 1) * W₂ + (W₂ - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hid]
    have h := hsNormSq_add_le_two_mul ((W₁ - 1) * W₂) (W₂ - 1)
    rw [hsNormSq_mul_right_unitary (W₁ - 1)
      (TruthMines.Core.unitaryExp_mem_unitaryGroup hX₂ s)] at h
    linarith
  have h34_chord : TruthMines.Core.hsNormSq (W₃ * W₄ - 1) ≤ 2 * s ^ 2 * (E₃ + E₄) := by
    have hid : W₃ * W₄ - 1 = (W₃ - 1) * W₄ + (W₄ - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hid]
    have h := hsNormSq_add_le_two_mul ((W₃ - 1) * W₄) (W₄ - 1)
    rw [hsNormSq_mul_right_unitary (W₃ - 1)
      (TruthMines.Core.unitaryExp_mem_unitaryGroup hX₄' s)] at h
    linarith
  have hL_sum : (s : ℂ) • (Complex.I • (X₁ + X₂ - X₃ - X₄)) = (L₁ + L₂) + (L₃ + L₄) := by
    dsimp only [L₁, L₂, L₃, L₄]
    simp only [sub_eq_add_neg, smul_add, smul_neg]
    abel
  rw [Matrix.mul_assoc (W₁ * W₂) W₃ W₄, hL_sum]
  have htot := hsNormSq_mul_sub_one_sub_add_le (W₁ * W₂) (W₃ * W₄) (L₁ + L₂) (L₃ + L₄)
  have hp_tot : TruthMines.Core.hsNormSq (W₁ * W₂ - 1) *
      TruthMines.Core.hsNormSq (W₃ * W₄ - 1) ≤
      4 * s ^ 4 * ((E₁ + E₂) * (E₃ + E₄)) := by
    calc
      TruthMines.Core.hsNormSq (W₁ * W₂ - 1) * TruthMines.Core.hsNormSq (W₃ * W₄ - 1)
          ≤ (2 * s ^ 2 * (E₁ + E₂)) * (2 * s ^ 2 * (E₃ + E₄)) :=
            mul_le_mul h12_chord h34_chord (TruthMines.Core.hsNormSq_nonneg _) (by positivity)
      _ = 4 * s ^ 4 * ((E₁ + E₂) * (E₃ + E₄)) := by ring
  have hs4_nn : 0 ≤ s ^ 4 := by positivity
  nlinarith [sq_nonneg (E₁ + E₂), sq_nonneg (E₃ + E₄), mul_nonneg hs4_nn (sq_nonneg (E₁ + E₂)),
    mul_nonneg hs4_nn (sq_nonneg (E₃ + E₄))]

/-- **Weak-Coupling Rescaled (`s = 1 / √β`) Four-Exponential Plaquette Linearization**:
At coupling `β > 0`, `hsNormSq ((√β : ℂ) • (U_p(1 / √β) - 1) - I • (X₁ + X₂ - X₃ - X₄)) ≤
(6 / β) * (∑_{j=1}^4 hsNormSq X_j)²`. -/
theorem hsNormSq_rescaled_fourExp_plaquette_sub_linear_le {N : ℕ}
    {X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    (hX₃ : X₃.IsHermitian) (hX₄ : X₄.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    let s := 1 / Real.sqrt β
    let U_p := TruthMines.Core.unitaryExp X₁ s * TruthMines.Core.unitaryExp X₂ s *
      TruthMines.Core.unitaryExp (-X₃) s * TruthMines.Core.unitaryExp (-X₄) s
    TruthMines.Core.hsNormSq
        (((Real.sqrt β : ℝ) : ℂ) • (U_p - 1) -
          Complex.I • (X₁ + X₂ - X₃ - X₄)) ≤
      (6 / β) *
        (TruthMines.Core.hsNormSq X₁ + TruthMines.Core.hsNormSq X₂ +
          TruthMines.Core.hsNormSq X₃ + TruthMines.Core.hsNormSq X₄) ^ 2 := by
  intro s U_p
  have hsb_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsb_ne : (Real.sqrt β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsb_pos)
  have hfactor : (((Real.sqrt β : ℝ) : ℂ) • (U_p - 1) -
      Complex.I • (X₁ + X₂ - X₃ - X₄)) =
      ((Real.sqrt β : ℝ) : ℂ) •
        ((U_p - 1) - (s : ℂ) • (Complex.I • (X₁ + X₂ - X₃ - X₄))) := by
    have hmul : ((Real.sqrt β : ℝ) : ℂ) * (s : ℂ) = 1 := by
      dsimp only [s]; push_cast; field_simp [hsb_ne]
    symm
    calc
      ((Real.sqrt β : ℝ) : ℂ) •
          ((U_p - 1) - (s : ℂ) • (Complex.I • (X₁ + X₂ - X₃ - X₄)))
          = ((Real.sqrt β : ℝ) : ℂ) • (U_p - 1) -
              (((Real.sqrt β : ℝ) : ℂ) * (s : ℂ)) • (Complex.I • (X₁ + X₂ - X₃ - X₄)) := by
            rw [smul_sub, smul_smul]
      _ = ((Real.sqrt β : ℝ) : ℂ) • (U_p - 1) -
            Complex.I • (X₁ + X₂ - X₃ - X₄) := by rw [hmul, one_smul]
  rw [hfactor, TruthMines.Core.hsNormSq_smul, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt hsb_pos), Real.sq_sqrt (le_of_lt hβ)]
  have hbase := hsNormSq_fourExp_plaquette_sub_linear_le hX₁ hX₂ hX₃ hX₄ s
  have hs4 : s ^ 4 = 1 / β ^ 2 := by
    dsimp only [s]
    have hs2 : (1 / Real.sqrt β) ^ 2 = 1 / β := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hβ)]
    calc
      (1 / Real.sqrt β) ^ 4 = ((1 / Real.sqrt β) ^ 2) ^ 2 := by ring
      _ = (1 / β) ^ 2 := by rw [hs2]
      _ = 1 / β ^ 2 := by ring
  calc
    β * TruthMines.Core.hsNormSq ((U_p - 1) - (s : ℂ) • (Complex.I • (X₁ + X₂ - X₃ - X₄)))
        ≤ β * (6 * s ^ 4 *
          (TruthMines.Core.hsNormSq X₁ + TruthMines.Core.hsNormSq X₂ +
            TruthMines.Core.hsNormSq X₃ + TruthMines.Core.hsNormSq X₄) ^ 2) :=
          mul_le_mul_of_nonneg_left hbase (le_of_lt hβ)
    _ = (6 / β) *
          (TruthMines.Core.hsNormSq X₁ + TruthMines.Core.hsNormSq X₂ +
            TruthMines.Core.hsNormSq X₃ + TruthMines.Core.hsNormSq X₄) ^ 2 := by
          rw [hs4]
          field_simp [ne_of_gt hβ]

end TruthMines.YangMills4DPlaquetteCorrelationLength
