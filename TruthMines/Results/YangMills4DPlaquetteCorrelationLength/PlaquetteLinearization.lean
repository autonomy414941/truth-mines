module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.FreeMaxwellPlaquetteCovariance

/-!
# Non-Asymptotic Four-Link Plaquette Linearization

Establishes the non-asymptotic plaquette linearization estimates used on good tiles in the 4D
`SU(N)` weak-coupling Gaussian comparison (building on `trace_hermitianBasis`,
`det_unitaryExp_eq_one_of_trace_eq_zero`, and `sunExp` from
`TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten`):

1. **Single-Link First- and Second-Order Unitary Exponential Remainder Bounds**
   (`hsNormSq_unitaryExp_sub_one_le`, `hsNormSq_unitaryExp_sub_one_sub_linear_le`):
   For every Hermitian `F ∈ M_N(ℂ)` and `s ∈ ℝ`,
   - `hsNormSq (unitaryExp F s - 1) ≤ s² * hsNormSq F`,
   - `hsNormSq ((unitaryExp F s - 1) - (s : ℂ) • (I • F)) ≤ (5 / 12) * s⁴ * (hsNormSq F)²`.
2. **Non-Asymptotic Four-Exponential Plaquette Product Linearization**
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

/-! ## Section 1: Frobenius Submultiplicativity and Fourth-Order Taylor Estimates -/

theorem re_trace_mul_conjTranspose_eq_hsNormSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (M * Mᴴ).trace.re = TruthMines.Core.LinearAlgebra.hsNormSq M := by
  rw [Matrix.trace_mul_comm]
  have h := congrArg Complex.re (TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq M)
  simpa [TruthMines.Core.LinearAlgebra.hsInner] using h

theorem re_trace_sq_eq_hsNormSq_of_isHermitian {N : ℕ} {F : Matrix (Fin N) (Fin N) ℂ}
    (hF : F.IsHermitian) :
    (F * F).trace.re = TruthMines.Core.LinearAlgebra.hsNormSq F := by
  have h := re_trace_mul_conjTranspose_eq_hsNormSq F
  rwa [hF.eq] at h

theorem hsNormSq_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.LinearAlgebra.hsNormSq (A * B) ≤
      TruthMines.Core.LinearAlgebra.hsNormSq A * TruthMines.Core.LinearAlgebra.hsNormSq B := by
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
  unfold TruthMines.Core.LinearAlgebra.hsNormSq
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
    TruthMines.Core.LinearAlgebra.hsNormSq (A + B) ≤
      2 * (TruthMines.Core.LinearAlgebra.hsNormSq A + TruthMines.Core.LinearAlgebra.hsNormSq B) := by
  unfold TruthMines.Core.LinearAlgebra.hsNormSq
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have htri : ‖(A + B) i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le (A i j) (B i j)
  have hsq : ‖(A + B) i j‖ ^ 2 ≤ (‖A i j‖ + ‖B i j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

theorem hsNormSq_add_three_le {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.LinearAlgebra.hsNormSq (A + B + C) ≤
      3 * (TruthMines.Core.LinearAlgebra.hsNormSq A + TruthMines.Core.LinearAlgebra.hsNormSq B +
        TruthMines.Core.LinearAlgebra.hsNormSq C) := by
  unfold TruthMines.Core.LinearAlgebra.hsNormSq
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
    |(X * Y).trace.re| ≤ (TruthMines.Core.LinearAlgebra.hsNormSq X + TruthMines.Core.LinearAlgebra.hsNormSq Y) / 2 := by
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
      (TruthMines.Core.LinearAlgebra.hsNormSq X + TruthMines.Core.LinearAlgebra.hsNormSq Y) / 2 := by
    have hamgm : ∀ i j : Fin N, ‖X i j‖ * ‖Y j i‖ ≤ (‖X i j‖ ^ 2 + ‖Y j i‖ ^ 2) / 2 := by
      intro i j
      nlinarith [sq_nonneg (‖X i j‖ - ‖Y j i‖)]
    calc (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖)
        ≤ ∑ i : Fin N, ∑ j : Fin N, ((‖X i j‖ ^ 2 + ‖Y j i‖ ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hamgm i j
      _ = ((∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2) +
            (∑ i : Fin N, ∑ j : Fin N, ‖Y j i‖ ^ 2)) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = (TruthMines.Core.LinearAlgebra.hsNormSq X + TruthMines.Core.LinearAlgebra.hsNormSq Y) / 2 := by
          unfold TruthMines.Core.LinearAlgebra.hsNormSq
          rw [Finset.sum_comm (f := fun i j => ‖Y j i‖ ^ 2)]
  exact h1.trans (h2.trans h3)

private theorem hasDerivAt_re_trace_mul_unitaryExp {N : ℕ}
    (A F : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (A * TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re)
      (((Complex.I • (F * A)) * TruthMines.Core.LinearAlgebra.unitaryExp F t).trace.re) t := by
  have hfn :
      (fun s : ℝ => (A * TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re) =
        fun s => ∑ i : Fin N, (TruthMines.Core.LinearAlgebra.unitaryExpCurve A F s i i).re := by
    funext s
    unfold TruthMines.Core.LinearAlgebra.unitaryExpCurve Matrix.trace Matrix.diag
    exact map_sum Complex.reAddGroupHom _ _
  rw [hfn]
  have hd :
      HasDerivAt (fun s : ℝ => ∑ i : Fin N, (TruthMines.Core.LinearAlgebra.unitaryExpCurve A F s i i).re)
        (∑ i : Fin N, ((TruthMines.Core.LinearAlgebra.unitaryExpCurve A F t * (Complex.I • F)) i i).re) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (TruthMines.Core.LinearAlgebra.hasDerivAt_unitaryExpCurve_entry A F i i t)
  have htr_eq :
      (∑ i : Fin N, ((TruthMines.Core.LinearAlgebra.unitaryExpCurve A F t * (Complex.I • F)) i i).re) =
        (((Complex.I • (F * A)) * TruthMines.Core.LinearAlgebra.unitaryExp F t).trace.re) := by
    have h1 :
        (∑ i : Fin N, ((TruthMines.Core.LinearAlgebra.unitaryExpCurve A F t * (Complex.I • F)) i i).re) =
          (TruthMines.Core.LinearAlgebra.unitaryExpCurve A F t * (Complex.I • F)).trace.re := by
      unfold Matrix.trace Matrix.diag
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h1]
    congr 1
    unfold TruthMines.Core.LinearAlgebra.unitaryExpCurve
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
    (N : ℝ) - (TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re ≤
        (TruthMines.Core.LinearAlgebra.hsNormSq F / 2) * s ^ 2 ∧
    |((Complex.I • F) * TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re +
        TruthMines.Core.LinearAlgebra.hsNormSq F * s| ≤
      ((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 6) * s ^ 3 ∧
    |((TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re) - (N : ℝ) +
        (TruthMines.Core.LinearAlgebra.hsNormSq F / 2) * s ^ 2| ≤
      ((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 24) * s ^ 4 := by
  let A₀ : Matrix (Fin N) (Fin N) ℂ := 1
  let A₁ : Matrix (Fin N) (Fin N) ℂ := Complex.I • F
  let A₂ : Matrix (Fin N) (Fin N) ℂ := -(F * F)
  let A₃ : Matrix (Fin N) (Fin N) ℂ := -(Complex.I • (F * (F * F)))
  let A₄ : Matrix (Fin N) (Fin N) ℂ := (F * F) * (F * F)
  let g₀ : ℝ → ℝ := fun t => (A₀ * TruthMines.Core.LinearAlgebra.unitaryExp F t).trace.re
  let g₁ : ℝ → ℝ := fun t => (A₁ * TruthMines.Core.LinearAlgebra.unitaryExp F t).trace.re
  let g₂ : ℝ → ℝ := fun t => (A₂ * TruthMines.Core.LinearAlgebra.unitaryExp F t).trace.re
  let g₃ : ℝ → ℝ := fun t => (A₃ * TruthMines.Core.LinearAlgebra.unitaryExp F t).trace.re
  let g₄ : ℝ → ℝ := fun t => (A₄ * TruthMines.Core.LinearAlgebra.unitaryExp F t).trace.re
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
    rw [TruthMines.Core.LinearAlgebra.unitaryExp_zero, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]; simp
  have hg₁_zero : g₁ 0 = 0 := by
    dsimp [g₁, A₁]; rw [TruthMines.Core.LinearAlgebra.unitaryExp_zero, Matrix.mul_one]
    exact re_I_mul_trace_eq_zero_of_isHermitian hF
  have hg₂_zero : g₂ 0 = -TruthMines.Core.LinearAlgebra.hsNormSq F := by
    dsimp [g₂, A₂]
    rw [TruthMines.Core.LinearAlgebra.unitaryExp_zero, Matrix.mul_one, Matrix.trace_neg, Complex.neg_re,
      re_trace_sq_eq_hsNormSq_of_isHermitian hF]
  have hF3_herm : (F * (F * F)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF.eq,
      Matrix.mul_assoc]
  have hg₃_zero : g₃ 0 = 0 := by
    dsimp [g₃, A₃]
    rw [TruthMines.Core.LinearAlgebra.unitaryExp_zero, Matrix.mul_one, Matrix.trace_neg, Complex.neg_re,
      re_I_mul_trace_eq_zero_of_isHermitian hF3_herm, neg_zero]
  have hM₂ : ∀ t : ℝ, |g₂ t| ≤ TruthMines.Core.LinearAlgebra.hsNormSq F := by
    intro t
    dsimp [g₂, A₂]
    rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, abs_neg, Matrix.mul_assoc]
    have h1 := abs_re_trace_mul_le_half_add_hsNormSq F (F * TruthMines.Core.LinearAlgebra.unitaryExp F t)
    rw [TruthMines.Core.LinearAlgebra.hsNormSq_mul_right_unitary F (TruthMines.Core.LinearAlgebra.unitaryExp_mem_unitaryGroup hF t)] at h1
    linarith
  have hM₄ : ∀ t : ℝ, |g₄ t| ≤ (TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 := by
    intro t
    dsimp [g₄, A₄]
    rw [Matrix.mul_assoc]
    refine (abs_re_trace_mul_le_half_add_hsNormSq (F * F)
      ((F * F) * TruthMines.Core.LinearAlgebra.unitaryExp F t)).trans ?_
    rw [TruthMines.Core.LinearAlgebra.hsNormSq_mul_right_unitary (F * F) (TruthMines.Core.LinearAlgebra.unitaryExp_mem_unitaryGroup hF t)]
    have hsq : TruthMines.Core.LinearAlgebra.hsNormSq (F * F) ≤ (TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 := by
      rw [sq]; exact hsNormSq_mul_le F F
    linarith
  -- Second-order bound on g₀:
  have h1_coarse : ∀ t, 0 ≤ t → |g₁ t| ≤ (TruthMines.Core.LinearAlgebra.hsNormSq F / ((0 + 1 : ℕ) : ℝ)) * t ^ 1 :=
    fun t ht => mvt_step_of_deriv_bound hd₁ hg₁_zero (fun u _ => by simpa using hM₂ u) ht
  have h0_coarse : |g₀ s - g₀ 0| ≤
      ((TruthMines.Core.LinearAlgebra.hsNormSq F / 1) / ((1 + 1 : ℕ) : ℝ)) * s ^ 2 :=
    mvt_step_of_deriv_bound (fun t => (hd₀ t).sub_const (g₀ 0)) (sub_self _)
      (fun u hu => by simpa using h1_coarse u hu) hs
  -- Fourth-order bounds on g₁ and g₀:
  have h3 : ∀ t, 0 ≤ t → |g₃ t| ≤ ((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / ((0 + 1 : ℕ) : ℝ)) * t ^ 1 :=
    fun t ht => mvt_step_of_deriv_bound hd₃ hg₃_zero (fun u _ => by simpa using hM₄ u) ht
  have h2 : ∀ t, 0 ≤ t → |g₂ t - g₂ 0| ≤
      (((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 1) / ((1 + 1 : ℕ) : ℝ)) * t ^ 2 :=
    fun t ht => mvt_step_of_deriv_bound (fun u => (hd₂ u).sub_const (g₂ 0)) (sub_self _)
      (fun u hu => by simpa using h3 u hu) ht
  have h1_all : ∀ t, 0 ≤ t → |g₁ t - g₂ 0 * t| ≤
      ((((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 1) / 2) / ((2 + 1 : ℕ) : ℝ)) * t ^ 3 :=
    fun t ht => mvt_step_of_deriv_bound
      (fun u => (hd₁ u).fun_sub ((hasDerivAt_id u).const_mul (g₂ 0)))
      (by simp [hg₁_zero])
      (fun u hu => by simpa using h2 u hu) ht
  have h1_fine := h1_all s hs
  have hd_quad : ∀ t, HasDerivAt (fun x : ℝ => (g₂ 0 / 2) * x ^ 2) (g₂ 0 * t) t := by
    intro t; convert (hasDerivAt_pow 2 t).const_mul (g₂ 0 / 2) using 1; ring
  have h0_fine : |g₀ s - g₀ 0 - (g₂ 0 / 2) * s ^ 2| ≤
      (((((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 1) / 2) / 3) / ((3 + 1 : ℕ) : ℝ)) * s ^ 4 :=
    mvt_step_of_deriv_bound
      (fun u => ((hd₀ u).sub_const (g₀ 0)).fun_sub (hd_quad u))
      (by simp)
      (fun u hu => by
        have h := h1_all u hu
        have hnum : ((((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 1) / 2) / ((2 + 1 : ℕ) : ℝ)) =
            (((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 1) / 2) / 3 := by push_cast; ring
        rwa [hnum] at h) hs
  have hg₀_s : g₀ s = (TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re := by
    dsimp [g₀, A₀]; rw [Matrix.one_mul]
  rw [hg₀_s, hg₀_zero] at h0_coarse h0_fine
  rw [hg₂_zero] at h1_fine h0_fine
  have h0c_eq : ((TruthMines.Core.LinearAlgebra.hsNormSq F / 1) / ((1 + 1 : ℕ) : ℝ)) =
      TruthMines.Core.LinearAlgebra.hsNormSq F / 2 := by push_cast; ring
  have h1f_eq : ((((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 1) / 2) / ((2 + 1 : ℕ) : ℝ)) =
      (TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 6 := by push_cast; ring
  have h0f_eq : (((((TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 1) / 2) / 3) / ((3 + 1 : ℕ) : ℝ)) =
      (TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 / 24 := by push_cast; ring
  rw [h0c_eq] at h0_coarse
  rw [h1f_eq] at h1_fine
  rw [h0f_eq] at h0_fine
  refine ⟨by linarith [(abs_le.mp h0_coarse).1], ?_, ?_⟩
  · have hrew1 : g₁ s - -TruthMines.Core.LinearAlgebra.hsNormSq F * s =
        ((Complex.I • F) * TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re +
          TruthMines.Core.LinearAlgebra.hsNormSq F * s := by dsimp [g₁, A₁]; ring
    rwa [hrew1] at h1_fine
  · have hrew0 :
        (TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re - (N : ℝ) -
            (-TruthMines.Core.LinearAlgebra.hsNormSq F / 2) * s ^ 2 =
          (TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re - (N : ℝ) +
            (TruthMines.Core.LinearAlgebra.hsNormSq F / 2) * s ^ 2 := by ring
    rwa [hrew0] at h0_fine

/-! ## Section 2: Single-Link and Four-Link Plaquette Product Linearization -/

/-- **First-Order Unitary Exponential Chord Bound**:
`hsNormSq (unitaryExp F s - 1) ≤ s² * hsNormSq F` for all Hermitian `F` and `s ∈ ℝ`. -/
theorem hsNormSq_unitaryExp_sub_one_le {N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℂ} (hF : F.IsHermitian) (s : ℝ) :
    TruthMines.Core.LinearAlgebra.hsNormSq (TruthMines.Core.LinearAlgebra.unitaryExp F s - 1) ≤
      s ^ 2 * TruthMines.Core.LinearAlgebra.hsNormSq F := by
  have hU := TruthMines.Core.LinearAlgebra.unitaryExp_mem_unitaryGroup hF s
  have hdef : TruthMines.Core.LinearAlgebra.hsNormSq (TruthMines.Core.LinearAlgebra.unitaryExp F s - 1) =
      2 * ((N : ℝ) - (TruthMines.Core.LinearAlgebra.unitaryExp F s).trace.re) := by
    simpa only [Fintype.card_fin] using
      TruthMines.Core.LinearAlgebra.unitary_hsNormSq_sub_one_eq_two_mul_defect hU
  rw [hdef]
  by_cases hs : 0 ≤ s
  · have h := (unitaryExp_trace_taylor_nonneg hF hs).1
    linarith
  · have hns : 0 ≤ -s := by linarith
    have hnegF : (-F).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hF.eq]
    have hexp_eq : TruthMines.Core.LinearAlgebra.unitaryExp F s = TruthMines.Core.LinearAlgebra.unitaryExp (-F) (-s) := by
      unfold TruthMines.Core.LinearAlgebra.unitaryExp
      have harg : s • (Complex.I • F) = (-s) • (Complex.I • (-F)) := by
        rw [smul_neg, neg_smul, smul_neg, neg_neg]
      rw [harg]
    have h := (unitaryExp_trace_taylor_nonneg hnegF hns).1
    rw [← hexp_eq, TruthMines.Core.LinearAlgebra.hsNormSq_neg] at h
    have hs2 : (-s) ^ 2 = s ^ 2 := by ring
    rw [hs2] at h
    linarith

/-- **Second-Order Unitary Exponential Linearization Remainder Bound**:
`hsNormSq ((unitaryExp F s - 1) - (s : ℂ) • (I • F)) ≤ (5 / 12) * s⁴ * (hsNormSq F)²`
for every Hermitian `F ∈ M_N(ℂ)` and `s ∈ ℝ`. -/
theorem hsNormSq_unitaryExp_sub_one_sub_linear_le {N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℂ} (hF : F.IsHermitian) (s : ℝ) :
    TruthMines.Core.LinearAlgebra.hsNormSq
        ((TruthMines.Core.LinearAlgebra.unitaryExp F s - 1) - (s : ℂ) • (Complex.I • F)) ≤
      (5 / 12 : ℝ) * s ^ 4 * (TruthMines.Core.LinearAlgebra.hsNormSq F) ^ 2 := by
  have nonneg_case : ∀ {G : Matrix (Fin N) (Fin N) ℂ} (_hG : G.IsHermitian) {t : ℝ}, 0 ≤ t →
      TruthMines.Core.LinearAlgebra.hsNormSq
          ((TruthMines.Core.LinearAlgebra.unitaryExp G t - 1) - (t : ℂ) • (Complex.I • G)) ≤
        (5 / 12 : ℝ) * t ^ 4 * (TruthMines.Core.LinearAlgebra.hsNormSq G) ^ 2 := by
    intro G hG t ht
    let W : Matrix (Fin N) (Fin N) ℂ := TruthMines.Core.LinearAlgebra.unitaryExp G t
    let L : Matrix (Fin N) (Fin N) ℂ := (t : ℂ) • (Complex.I • G)
    have hW_U : W ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      TruthMines.Core.LinearAlgebra.unitaryExp_mem_unitaryGroup hG t
    have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_U
    have hL_conj : Lᴴ = -L := by
      dsimp only [L]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hG.eq,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg]
    have hLL : (Lᴴ * L).trace.re = t ^ 2 * TruthMines.Core.LinearAlgebra.hsNormSq G := by
      have hre := congrArg Complex.re (TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq L)
      rw [Complex.ofReal_re] at hre
      unfold TruthMines.Core.LinearAlgebra.hsInner at hre
      rw [hre]
      dsimp only [L]
      rw [TruthMines.Core.LinearAlgebra.hsNormSq_smul, TruthMines.Core.LinearAlgebra.hsNormSq_smul,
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
    have hexpand : TruthMines.Core.LinearAlgebra.hsNormSq ((W - 1) - L) =
        2 * ((N : ℝ) - W.trace.re) + t ^ 2 * TruthMines.Core.LinearAlgebra.hsNormSq G +
          2 * t * ((Complex.I • G) * W).trace.re := by
      have hre := congrArg Complex.re (TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq ((W - 1) - L))
      rw [Complex.ofReal_re] at hre
      rw [← hre]
      unfold TruthMines.Core.LinearAlgebra.hsInner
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
        TruthMines.Core.LinearAlgebra.hsNormSq G * t ^ 2 +
          ((TruthMines.Core.LinearAlgebra.hsNormSq G) ^ 2 / 12) * t ^ 4 := by
      dsimp only [W]
      linarith [(abs_le.mp h0_bd).1]
    have h1_up : 2 * t * ((Complex.I • G) * W).trace.re ≤
        -2 * TruthMines.Core.LinearAlgebra.hsNormSq G * t ^ 2 +
          ((TruthMines.Core.LinearAlgebra.hsNormSq G) ^ 2 / 3) * t ^ 4 := by
      dsimp only [W]
      have hu : ((Complex.I • G) * TruthMines.Core.LinearAlgebra.unitaryExp G t).trace.re ≤
          -TruthMines.Core.LinearAlgebra.hsNormSq G * t +
            ((TruthMines.Core.LinearAlgebra.hsNormSq G) ^ 2 / 6) * t ^ 3 := by
        linarith [(abs_le.mp h1_bd).2]
      have hmul := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 2 * t)
      linarith
    change TruthMines.Core.LinearAlgebra.hsNormSq ((W - 1) - L) ≤ _
    rw [hexpand]
    linarith
  by_cases hs : 0 ≤ s
  · exact nonneg_case hF hs
  · have hns : 0 ≤ -s := by linarith
    have hnegF : (-F).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hF.eq]
    have hexp_eq : TruthMines.Core.LinearAlgebra.unitaryExp F s = TruthMines.Core.LinearAlgebra.unitaryExp (-F) (-s) := by
      unfold TruthMines.Core.LinearAlgebra.unitaryExp
      have harg : s • (Complex.I • F) = (-s) • (Complex.I • (-F)) := by
        rw [smul_neg, neg_smul, smul_neg, neg_neg]
      rw [harg]
    have hlin_eq : (s : ℂ) • (Complex.I • F) = ((-s : ℝ) : ℂ) • (Complex.I • (-F)) := by
      push_cast; rw [smul_neg, neg_smul, smul_neg, neg_neg]
    rw [hexp_eq, hlin_eq]
    have h := nonneg_case hnegF hns
    rw [TruthMines.Core.LinearAlgebra.hsNormSq_neg] at h
    have hs4 : (-s) ^ 4 = s ^ 4 := by ring
    rwa [hs4] at h

/-- Two-factor product linearization identity and Frobenius norm bound:
`(W₁ * W₂ - 1) - (L₁ + L₂) = (W₁ - 1 - L₁) + (W₂ - 1 - L₂) + (W₁ - 1) * (W₂ - 1)`. -/
theorem hsNormSq_mul_sub_one_sub_add_le {N : ℕ}
    (W₁ W₂ L₁ L₂ : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.LinearAlgebra.hsNormSq ((W₁ * W₂ - 1) - (L₁ + L₂)) ≤
      3 * (TruthMines.Core.LinearAlgebra.hsNormSq (W₁ - 1 - L₁) +
        TruthMines.Core.LinearAlgebra.hsNormSq (W₂ - 1 - L₂) +
        TruthMines.Core.LinearAlgebra.hsNormSq (W₁ - 1) * TruthMines.Core.LinearAlgebra.hsNormSq (W₂ - 1)) := by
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
    let W₁ := TruthMines.Core.LinearAlgebra.unitaryExp X₁ s
    let W₂ := TruthMines.Core.LinearAlgebra.unitaryExp X₂ s
    let W₃ := TruthMines.Core.LinearAlgebra.unitaryExp (-X₃) s
    let W₄ := TruthMines.Core.LinearAlgebra.unitaryExp (-X₄) s
    TruthMines.Core.LinearAlgebra.hsNormSq
        ((W₁ * W₂ * W₃ * W₄ - 1) -
          (s : ℂ) • (Complex.I • (X₁ + X₂ - X₃ - X₄))) ≤
      6 * s ^ 4 *
        (TruthMines.Core.LinearAlgebra.hsNormSq X₁ + TruthMines.Core.LinearAlgebra.hsNormSq X₂ +
          TruthMines.Core.LinearAlgebra.hsNormSq X₃ + TruthMines.Core.LinearAlgebra.hsNormSq X₄) ^ 2 := by
  intro W₁ W₂ W₃ W₄
  have hX₃' : (-X₃).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hX₃.eq]
  have hX₄' : (-X₄).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hX₄.eq]
  let E₁ := TruthMines.Core.LinearAlgebra.hsNormSq X₁
  let E₂ := TruthMines.Core.LinearAlgebra.hsNormSq X₂
  let E₃ := TruthMines.Core.LinearAlgebra.hsNormSq X₃
  let E₄ := TruthMines.Core.LinearAlgebra.hsNormSq X₄
  have hE₁ : 0 ≤ E₁ := TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _
  have hE₂ : 0 ≤ E₂ := TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _
  have hE₃ : 0 ≤ E₃ := TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _
  have hE₄ : 0 ≤ E₄ := TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _
  let L₁ : Matrix (Fin N) (Fin N) ℂ := (s : ℂ) • (Complex.I • X₁)
  let L₂ : Matrix (Fin N) (Fin N) ℂ := (s : ℂ) • (Complex.I • X₂)
  let L₃ : Matrix (Fin N) (Fin N) ℂ := (s : ℂ) • (Complex.I • (-X₃))
  let L₄ : Matrix (Fin N) (Fin N) ℂ := (s : ℂ) • (Complex.I • (-X₄))
  have hc1 : TruthMines.Core.LinearAlgebra.hsNormSq (W₁ - 1) ≤ s ^ 2 * E₁ :=
    hsNormSq_unitaryExp_sub_one_le hX₁ s
  have hc2 : TruthMines.Core.LinearAlgebra.hsNormSq (W₂ - 1) ≤ s ^ 2 * E₂ :=
    hsNormSq_unitaryExp_sub_one_le hX₂ s
  have hc3 : TruthMines.Core.LinearAlgebra.hsNormSq (W₃ - 1) ≤ s ^ 2 * E₃ := by
    simpa [E₃, TruthMines.Core.LinearAlgebra.hsNormSq_neg] using hsNormSq_unitaryExp_sub_one_le hX₃' s
  have hc4 : TruthMines.Core.LinearAlgebra.hsNormSq (W₄ - 1) ≤ s ^ 2 * E₄ := by
    simpa [E₄, TruthMines.Core.LinearAlgebra.hsNormSq_neg] using hsNormSq_unitaryExp_sub_one_le hX₄' s
  have hr1 : TruthMines.Core.LinearAlgebra.hsNormSq (W₁ - 1 - L₁) ≤ (5 / 12 : ℝ) * s ^ 4 * E₁ ^ 2 :=
    hsNormSq_unitaryExp_sub_one_sub_linear_le hX₁ s
  have hr2 : TruthMines.Core.LinearAlgebra.hsNormSq (W₂ - 1 - L₂) ≤ (5 / 12 : ℝ) * s ^ 4 * E₂ ^ 2 :=
    hsNormSq_unitaryExp_sub_one_sub_linear_le hX₂ s
  have hr3 : TruthMines.Core.LinearAlgebra.hsNormSq (W₃ - 1 - L₃) ≤ (5 / 12 : ℝ) * s ^ 4 * E₃ ^ 2 := by
    have h := hsNormSq_unitaryExp_sub_one_sub_linear_le hX₃' s
    rwa [TruthMines.Core.LinearAlgebra.hsNormSq_neg] at h
  have hr4 : TruthMines.Core.LinearAlgebra.hsNormSq (W₄ - 1 - L₄) ≤ (5 / 12 : ℝ) * s ^ 4 * E₄ ^ 2 := by
    have h := hsNormSq_unitaryExp_sub_one_sub_linear_le hX₄' s
    rwa [TruthMines.Core.LinearAlgebra.hsNormSq_neg] at h
  have h12_lin : TruthMines.Core.LinearAlgebra.hsNormSq ((W₁ * W₂ - 1) - (L₁ + L₂)) ≤
      (3 / 2 : ℝ) * s ^ 4 * (E₁ + E₂) ^ 2 := by
    have h := hsNormSq_mul_sub_one_sub_add_le W₁ W₂ L₁ L₂
    have hp : TruthMines.Core.LinearAlgebra.hsNormSq (W₁ - 1) * TruthMines.Core.LinearAlgebra.hsNormSq (W₂ - 1) ≤
        s ^ 4 * (E₁ * E₂) := by
      calc
        TruthMines.Core.LinearAlgebra.hsNormSq (W₁ - 1) * TruthMines.Core.LinearAlgebra.hsNormSq (W₂ - 1)
            ≤ (s ^ 2 * E₁) * (s ^ 2 * E₂) :=
              mul_le_mul hc1 hc2 (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _) (by positivity)
        _ = s ^ 4 * (E₁ * E₂) := by ring
    nlinarith [sq_nonneg (s ^ 2), sq_nonneg E₁, sq_nonneg E₂]
  have h34_lin : TruthMines.Core.LinearAlgebra.hsNormSq ((W₃ * W₄ - 1) - (L₃ + L₄)) ≤
      (3 / 2 : ℝ) * s ^ 4 * (E₃ + E₄) ^ 2 := by
    have h := hsNormSq_mul_sub_one_sub_add_le W₃ W₄ L₃ L₄
    have hp : TruthMines.Core.LinearAlgebra.hsNormSq (W₃ - 1) * TruthMines.Core.LinearAlgebra.hsNormSq (W₄ - 1) ≤
        s ^ 4 * (E₃ * E₄) := by
      calc
        TruthMines.Core.LinearAlgebra.hsNormSq (W₃ - 1) * TruthMines.Core.LinearAlgebra.hsNormSq (W₄ - 1)
            ≤ (s ^ 2 * E₃) * (s ^ 2 * E₄) :=
              mul_le_mul hc3 hc4 (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _) (by positivity)
        _ = s ^ 4 * (E₃ * E₄) := by ring
    nlinarith [sq_nonneg (s ^ 2), sq_nonneg E₃, sq_nonneg E₄]
  have h12_chord : TruthMines.Core.LinearAlgebra.hsNormSq (W₁ * W₂ - 1) ≤ 2 * s ^ 2 * (E₁ + E₂) := by
    have hid : W₁ * W₂ - 1 = (W₁ - 1) * W₂ + (W₂ - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hid]
    have h := hsNormSq_add_le_two_mul ((W₁ - 1) * W₂) (W₂ - 1)
    rw [TruthMines.Core.LinearAlgebra.hsNormSq_mul_right_unitary (W₁ - 1)
      (TruthMines.Core.LinearAlgebra.unitaryExp_mem_unitaryGroup hX₂ s)] at h
    linarith
  have h34_chord : TruthMines.Core.LinearAlgebra.hsNormSq (W₃ * W₄ - 1) ≤ 2 * s ^ 2 * (E₃ + E₄) := by
    have hid : W₃ * W₄ - 1 = (W₃ - 1) * W₄ + (W₄ - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hid]
    have h := hsNormSq_add_le_two_mul ((W₃ - 1) * W₄) (W₄ - 1)
    rw [TruthMines.Core.LinearAlgebra.hsNormSq_mul_right_unitary (W₃ - 1)
      (TruthMines.Core.LinearAlgebra.unitaryExp_mem_unitaryGroup hX₄' s)] at h
    linarith
  have hL_sum : (s : ℂ) • (Complex.I • (X₁ + X₂ - X₃ - X₄)) = (L₁ + L₂) + (L₃ + L₄) := by
    dsimp only [L₁, L₂, L₃, L₄]
    simp only [sub_eq_add_neg, smul_add, smul_neg]
    abel
  rw [Matrix.mul_assoc (W₁ * W₂) W₃ W₄, hL_sum]
  have htot := hsNormSq_mul_sub_one_sub_add_le (W₁ * W₂) (W₃ * W₄) (L₁ + L₂) (L₃ + L₄)
  have hp_tot : TruthMines.Core.LinearAlgebra.hsNormSq (W₁ * W₂ - 1) *
      TruthMines.Core.LinearAlgebra.hsNormSq (W₃ * W₄ - 1) ≤
      4 * s ^ 4 * ((E₁ + E₂) * (E₃ + E₄)) := by
    calc
      TruthMines.Core.LinearAlgebra.hsNormSq (W₁ * W₂ - 1) * TruthMines.Core.LinearAlgebra.hsNormSq (W₃ * W₄ - 1)
          ≤ (2 * s ^ 2 * (E₁ + E₂)) * (2 * s ^ 2 * (E₃ + E₄)) :=
            mul_le_mul h12_chord h34_chord (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _) (by positivity)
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
    let U_p := TruthMines.Core.LinearAlgebra.unitaryExp X₁ s * TruthMines.Core.LinearAlgebra.unitaryExp X₂ s *
      TruthMines.Core.LinearAlgebra.unitaryExp (-X₃) s * TruthMines.Core.LinearAlgebra.unitaryExp (-X₄) s
    TruthMines.Core.LinearAlgebra.hsNormSq
        (((Real.sqrt β : ℝ) : ℂ) • (U_p - 1) -
          Complex.I • (X₁ + X₂ - X₃ - X₄)) ≤
      (6 / β) *
        (TruthMines.Core.LinearAlgebra.hsNormSq X₁ + TruthMines.Core.LinearAlgebra.hsNormSq X₂ +
          TruthMines.Core.LinearAlgebra.hsNormSq X₃ + TruthMines.Core.LinearAlgebra.hsNormSq X₄) ^ 2 := by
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
  rw [hfactor, TruthMines.Core.LinearAlgebra.hsNormSq_smul, Complex.norm_real,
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
    β * TruthMines.Core.LinearAlgebra.hsNormSq ((U_p - 1) - (s : ℂ) • (Complex.I • (X₁ + X₂ - X₃ - X₄)))
        ≤ β * (6 * s ^ 4 *
          (TruthMines.Core.LinearAlgebra.hsNormSq X₁ + TruthMines.Core.LinearAlgebra.hsNormSq X₂ +
            TruthMines.Core.LinearAlgebra.hsNormSq X₃ + TruthMines.Core.LinearAlgebra.hsNormSq X₄) ^ 2) :=
          mul_le_mul_of_nonneg_left hbase (le_of_lt hβ)
    _ = (6 / β) *
          (TruthMines.Core.LinearAlgebra.hsNormSq X₁ + TruthMines.Core.LinearAlgebra.hsNormSq X₂ +
            TruthMines.Core.LinearAlgebra.hsNormSq X₃ + TruthMines.Core.LinearAlgebra.hsNormSq X₄) ^ 2 := by
          rw [hs4]
          field_simp [ne_of_gt hβ]

end TruthMines.YangMills4DPlaquetteCorrelationLength
