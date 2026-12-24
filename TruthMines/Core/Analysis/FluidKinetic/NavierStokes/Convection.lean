module

public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.EmbeddingAlgebra
public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.LerayHelmholtz

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D Periodic Navier–Stokes Convective Form and Dual Sobolev Bounds

This module defines the real-valued and divergence-free predicates on
`PeriodicSobolevVec 3 s = H^s(𝕋³)³`, componentwise Sobolev inclusions, spectral partial
derivatives and negative Laplacian wrappers at integer Sobolev orders, the `H¹` gradient seminorm
squared, the spectral bilinear Leray–convective operator
`B(u, v) = ℙ div(u ⊗ v) : L²(𝕋³)³ × L²(𝕋³)³ → H^{-r}(𝕋³)³` (`r > 5/2`), and the trilinear
convective forms `b_div(u, v, w)` and `b(u, v, w)` on `𝕋³`.

Main results:
* `isDivFree_iff_lerayProjCLM_eq_self` and `isDivFree_iff_divCLM_eq_zero`: characterizations of
  spectral incompressibility.
* `inner_eq_re_of_isRealVec`: Hermitian inner products of real-valued periodic vector fields are
  real.
* `lerayConvCLM`: bounded bilinear convective operator `H⁰(𝕋³)³ →L[ℂ] H⁰(𝕋³)³ →L[ℂ] H^{-r}(𝕋³)³`
  for `5 < 2 * r`, preserving reality symmetry (`isRealVec_lerayConvCLM`).
* `convectiveCoeff_eq_divConvectiveCoeff`: equivalence of convective `(u · ∇) v` and divergence
  `div(u ⊗ v)` Fourier coefficients for divergence-free `u ∈ H¹(𝕋³)³`.
* `convectiveTrilinDiv_skew` and `convectiveTrilinDiv_self_eq_zero`: skew-symmetry
  `b_div(u, v, w) = -b_div(u, w, v)` and energy cancellation `b_div(u, v, v) = 0`.
* `convectiveTrilinDiv_eq_pairing`: duality identification with `sobolevPairing 3 (lerayConvCLM ...)`.
* `convectiveTrilinDiv_eq_integral`: exact agreement with the physical-space integral
  `-∫_{𝕋³} ∑_{i,j} u_j(x) v_i(x) ∂_j w_i(x) dx`.

References:
* R. Temam, *Navier–Stokes Equations*, Ch. II §1 & Ch. III §3.
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Ch. 3–4.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.NavierStokes

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace TruthMines.Core.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.Core.Analysis.FluidKinetic

/-! ## Componentwise Sobolev Operators, Reality, and Incompressibility -/

/-- Componentwise Sobolev inclusion `H^s(𝕋³)³ →L[ℂ] H^t(𝕋³)³` for `t ≤ s`. -/
def inclusionVec {s t : ℝ} (hst : t ≤ s) :
    PeriodicSobolevVec 3 s →L[ℂ] PeriodicSobolevVec 3 t :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => PeriodicSobolev 3 t)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      (PeriodicSobolev.inclusionCLM hst).comp
        (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 s) i))

@[simp]
theorem inclusionVec_apply {s t : ℝ} (hst : t ≤ s) (u : PeriodicSobolevVec 3 s) (i : Fin 3) :
    inclusionVec hst u i = PeriodicSobolev.inclusionCLM hst (u i) := rfl

@[simp]
theorem coeff_inclusionVec {s t : ℝ} (hst : t ≤ s) (u : PeriodicSobolevVec 3 s)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    (inclusionVec hst u i).coeff k = (u i).coeff k := by
  simp

theorem norm_inclusionVec_le {s t : ℝ} (hst : t ≤ s) (u : PeriodicSobolevVec 3 s) :
    ‖inclusionVec hst u‖ ≤ ‖u‖ := by
  have hsq : ‖inclusionVec hst u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => ?_
    exact sq_le_sq' (by linarith [norm_nonneg (inclusionVec hst u i), norm_nonneg (u i)])
      (PeriodicSobolev.norm_inclusionCLM_le hst (u i))
  nlinarith [norm_nonneg (inclusionVec hst u), norm_nonneg u]

theorem inclusionVec_injective {s t : ℝ} (hst : t ≤ s) :
    Function.Injective (inclusionVec hst) := by
  intro u v huv
  apply PiLp.ext; intro i
  exact PeriodicSobolev.inclusionCLM_injective hst (congr_fun (congr_arg WithLp.ofLp huv) i)

theorem inclusionVec_comp {s t r : ℝ} (hrt : r ≤ t) (hts : t ≤ s) (u : PeriodicSobolevVec 3 s) :
    inclusionVec hrt (inclusionVec hts u) = inclusionVec (hrt.trans hts) u := by
  apply PiLp.ext; intro i
  exact PeriodicSobolev.inclusionCLM_comp hrt hts (u i)

theorem coeff_smul_real {s : ℝ} (c : ℝ) (f : PeriodicSobolev 3 s) (k : Fin 3 → ℤ) :
    (c • f).coeff k = (c : ℂ) * f.coeff k := by
  change (sobolevWeight (-s) k : ℂ) * (c • f.toWeighted k) =
    (c : ℂ) * ((sobolevWeight (-s) k : ℂ) * f.toWeighted k)
  rw [Complex.real_smul]; ring

theorem toL2CLM_zero_eq (f : PeriodicSobolev 3 0) :
    PeriodicSobolev.toL2CLM le_rfl f = PeriodicSobolev.toL2Equiv 3 f := by
  simp [PeriodicSobolev.toL2CLM, PeriodicSobolev.inclusionCLM_rfl]

/-- Spectral partial derivative `∂_j : H¹(𝕋³) →L[ℂ] H⁰(𝕋³)`. -/
def partialDerivH1 (j : Fin 3) : PeriodicSobolev 3 1 →L[ℂ] PeriodicSobolev 3 0 :=
  (partialDerivCLM j 0).comp (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 1 ≤ 1))

@[simp]
theorem coeff_partialDerivH1 (j : Fin 3) (f : PeriodicSobolev 3 1) (k : Fin 3 → ℤ) :
    (partialDerivH1 j f).coeff k = Complex.I * (torusFreq k j : ℂ) * f.coeff k := by
  simp [partialDerivH1]

/-- Spectral partial derivative `∂_j : H³(𝕋³) →L[ℂ] H²(𝕋³)`. -/
def partialDerivH3 (j : Fin 3) : PeriodicSobolev 3 3 →L[ℂ] PeriodicSobolev 3 2 :=
  (partialDerivCLM j 2).comp (PeriodicSobolev.inclusionCLM (by norm_num : (2 : ℝ) + 1 ≤ 3))

@[simp]
theorem coeff_partialDerivH3 (j : Fin 3) (f : PeriodicSobolev 3 3) (k : Fin 3 → ℤ) :
    (partialDerivH3 j f).coeff k = Complex.I * (torusFreq k j : ℂ) * f.coeff k := by
  simp [partialDerivH3]

theorem norm_partialDerivH3_le (j : Fin 3) (f : PeriodicSobolev 3 3) :
    ‖partialDerivH3 j f‖ ≤ ‖f‖ :=
  (norm_partialDerivCLM_le j 2 _).trans (PeriodicSobolev.norm_inclusionCLM_le _ f)

theorem isRealValued_partialDerivH3 (j : Fin 3) {f : PeriodicSobolev 3 3}
    (hf : PeriodicSobolev.IsRealValued f) :
    PeriodicSobolev.IsRealValued (partialDerivH3 j f) :=
  isRealValued_partialDerivCLM j 2 fun k => by simpa using hf k

/-- Componentwise negative Laplacian `-Δ : H^{s+2}(𝕋³)³ →L[ℂ] H^s(𝕋³)³`. -/
def negLaplacianVec (s : ℝ) :
    PeriodicSobolevVec 3 (s + 2) →L[ℂ] PeriodicSobolevVec 3 s :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => PeriodicSobolev 3 s)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      (negLaplacianCLM s).comp
        (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 (s + 2)) i))

@[simp]
theorem coeff_negLaplacianVec (s : ℝ) (u : PeriodicSobolevVec 3 (s + 2))
    (i : Fin 3) (k : Fin 3 → ℤ) :
    (negLaplacianVec s u i).coeff k = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * (u i).coeff k := by
  simp [negLaplacianVec]

/-- Componentwise negative Laplacian `-Δ : H²(𝕋³)³ →L[ℂ] H⁰(𝕋³)³`. -/
def negLaplacianH2 : PeriodicSobolevVec 3 2 →L[ℂ] PeriodicSobolevVec 3 0 :=
  (negLaplacianVec 0).comp (inclusionVec (by norm_num : (0 : ℝ) + 2 ≤ 2))

@[simp]
theorem coeff_negLaplacianH2 (u : PeriodicSobolevVec 3 2) (i : Fin 3) (k : Fin 3 → ℤ) :
    (negLaplacianH2 u i).coeff k = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * (u i).coeff k := by
  simp [negLaplacianH2]

/-- Componentwise negative Laplacian `-Δ : H³(𝕋³)³ →L[ℂ] H¹(𝕋³)³`. -/
def negLaplacianH3 : PeriodicSobolevVec 3 3 →L[ℂ] PeriodicSobolevVec 3 1 :=
  (negLaplacianVec 1).comp (inclusionVec (by norm_num : (1 : ℝ) + 2 ≤ 3))

@[simp]
theorem coeff_negLaplacianH3 (u : PeriodicSobolevVec 3 3) (i : Fin 3) (k : Fin 3 → ℤ) :
    (negLaplacianH3 u i).coeff k = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * (u i).coeff k := by
  simp [negLaplacianH3]

theorem inner_negLaplacianH2 (u : PeriodicSobolevVec 3 1) (v : PeriodicSobolevVec 3 2) :
    ⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u, negLaplacianH2 v⟫_ℂ =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ⟪partialDerivH1 j (u i),
          partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 2) v i)⟫_ℂ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := inner_negLaplacianCLM_eq (d := 3) 0
    (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 1 ≤ 1) (u i))
    (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 2 ≤ 2) (v i))
  have hl : PeriodicSobolev.inclusionCLM (by linarith : (0 : ℝ) ≤ 0 + 1)
      (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 1 ≤ 1) (u i)) =
      inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u i := by
    apply PeriodicSobolev.ext_coeff; intro k; simp
  have hrv : negLaplacianCLM 0 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 2 ≤ 2) (v i)) =
      negLaplacianH2 v i := by
    apply PeriodicSobolev.ext_coeff; intro k; simp [negLaplacianH2]
  rw [hl, hrv] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply PeriodicSobolev.ext_coeff; intro k; simp [partialDerivH1]

theorem inner_negLaplacianH3 (u : PeriodicSobolevVec 3 1) (v : PeriodicSobolevVec 3 3) :
    ⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u,
        inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 v)⟫_ℂ =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ⟪partialDerivH1 j (u i),
          partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) v i)⟫_ℂ := by
  have h := inner_negLaplacianH2 u (inclusionVec (by norm_num : (2 : ℝ) ≤ 3) v)
  have hlap : negLaplacianH2 (inclusionVec (by norm_num : (2 : ℝ) ≤ 3) v) =
      inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 v) := by
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k; simp
  rw [hlap] at h
  simpa only [inclusionVec_comp] using h

/-- Spectral reality predicate for 3D periodic vector fields: `û_i(-k) = conj (û_i(k))`. -/
def IsRealVec {s : ℝ} (u : PeriodicSobolevVec 3 s) : Prop :=
  ∀ i : Fin 3, PeriodicSobolev.IsRealValued (u i)

/-- Spectral divergence-free predicate: `(2π k) · û(k) = 0` for all `k ∈ ℤ³`. -/
def IsDivFree {s : ℝ} (u : PeriodicSobolevVec 3 s) : Prop :=
  ∀ k : Fin 3 → ℤ, ∑ j : Fin 3, (torusFreq k j : ℂ) * (u j).coeff k = 0

theorem isRealVec_zero {s : ℝ} : IsRealVec (0 : PeriodicSobolevVec 3 s) :=
  fun _ _ => by simp

theorem isRealVec_add {s : ℝ} {u v : PeriodicSobolevVec 3 s} (hu : IsRealVec u) (hv : IsRealVec v) :
    IsRealVec (u + v) :=
  fun i k => by simp [hu i k, hv i k]

theorem isRealVec_neg {s : ℝ} {u : PeriodicSobolevVec 3 s} (hu : IsRealVec u) :
    IsRealVec (-u) :=
  fun i k => by simp [hu i k]

theorem isRealVec_sub {s : ℝ} {u v : PeriodicSobolevVec 3 s} (hu : IsRealVec u) (hv : IsRealVec v) :
    IsRealVec (u - v) :=
  fun i k => by simp [hu i k, hv i k]

theorem isRealVec_smul_real {s : ℝ} (c : ℝ) {u : PeriodicSobolevVec 3 s} (hu : IsRealVec u) :
    IsRealVec (c • u) :=
  fun i k => by
    change (c • u i).coeff (-k) = conj ((c • u i).coeff k)
    simp [coeff_smul_real, hu i k]

theorem isRealVec_inclusionVec {s t : ℝ} (hst : t ≤ s) {u : PeriodicSobolevVec 3 s}
    (hu : IsRealVec u) : IsRealVec (inclusionVec hst u) :=
  fun i k => by simpa using hu i k

theorem isRealVec_negLaplacianH2 {u : PeriodicSobolevVec 3 2} (hu : IsRealVec u) :
    IsRealVec (negLaplacianH2 u) :=
  fun i k => by
    simp only [coeff_negLaplacianH2, torusFreq_neg, norm_neg, map_mul, Complex.conj_ofReal, hu i k]

theorem isDivFree_zero {s : ℝ} : IsDivFree (0 : PeriodicSobolevVec 3 s) :=
  fun _ => by simp

theorem isDivFree_add {s : ℝ} {u v : PeriodicSobolevVec 3 s} (hu : IsDivFree u) (hv : IsDivFree v) :
    IsDivFree (u + v) := fun k => by
  simp only [PiLp.add_apply, PeriodicSobolev.coeff_add, mul_add, Finset.sum_add_distrib,
    hu k, hv k, add_zero]

theorem isDivFree_neg {s : ℝ} {u : PeriodicSobolevVec 3 s} (hu : IsDivFree u) :
    IsDivFree (-u) := fun k => by
  simp only [PiLp.neg_apply, PeriodicSobolev.coeff_neg, mul_neg, Finset.sum_neg_distrib,
    hu k, neg_zero]

theorem isDivFree_sub {s : ℝ} {u v : PeriodicSobolevVec 3 s} (hu : IsDivFree u) (hv : IsDivFree v) :
    IsDivFree (u - v) := fun k => by
  simp only [PiLp.sub_apply, PeriodicSobolev.coeff_sub, mul_sub, Finset.sum_sub_distrib,
    hu k, hv k, sub_zero]

theorem isDivFree_smul_real {s : ℝ} (c : ℝ) {u : PeriodicSobolevVec 3 s} (hu : IsDivFree u) :
    IsDivFree (c • u) := fun k => by
  have h : ∑ j : Fin 3, (torusFreq k j : ℂ) * ((c • u) j).coeff k =
      (c : ℂ) * ∑ j : Fin 3, (torusFreq k j : ℂ) * (u j).coeff k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (torusFreq k j : ℂ) * (c • u j).coeff k = _
    rw [coeff_smul_real]; ring
  rw [h, hu k, mul_zero]

theorem isDivFree_inclusionVec {s t : ℝ} (hst : t ≤ s) {u : PeriodicSobolevVec 3 s}
    (hu : IsDivFree u) : IsDivFree (inclusionVec hst u) :=
  fun k => by simpa using hu k

theorem isDivFree_negLaplacianH2 {u : PeriodicSobolevVec 3 2} (hu : IsDivFree u) :
    IsDivFree (negLaplacianH2 u) := fun k => by
  have h : ∑ j : Fin 3, (torusFreq k j : ℂ) * (negLaplacianH2 u j).coeff k =
      ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * ∑ j : Fin 3, (torusFreq k j : ℂ) * (u j).coeff k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff_negLaplacianH2]; ring
  rw [h, hu k, mul_zero]

theorem isDivFree_iff_lerayProjCLM_eq_self {s : ℝ} (u : PeriodicSobolevVec 3 s) :
    IsDivFree u ↔ lerayProjCLM 3 s u = u := by
  constructor
  · intro hdiv
    apply PiLp.ext; intro i
    apply PeriodicSobolev.ext_coeff; intro k
    rw [coeff_lerayProjCLM]
    unfold leraySymbol
    split_ifs with hk
    · rfl
    · dsimp only; rw [hdiv k, zero_div, zero_mul, sub_zero]
  · intro hfix k
    have hcoeff : ∀ i : Fin 3, leraySymbol k (fun j => (u j).coeff k) i = (u i).coeff k :=
      fun i => by rw [← coeff_lerayProjCLM s u i k, hfix]
    have h := sum_torusFreq_mul_leraySymbol k (fun j => (u j).coeff k)
    simpa [hcoeff] using h

theorem isDivFree_iff_divCLM_eq_zero {s : ℝ} (u : PeriodicSobolevVec 3 (s + 1)) :
    IsDivFree u ↔ divCLM 3 s u = 0 := by
  rw [isDivFree_iff_lerayProjCLM_eq_self, lerayProjCLM_eq_self_iff_divCLM_eq_zero]

theorem isDivFree_lerayProjCLM {s : ℝ} (u : PeriodicSobolevVec 3 s) :
    IsDivFree (lerayProjCLM 3 s u) :=
  (isDivFree_iff_lerayProjCLM_eq_self _).mpr (lerayProjCLM_idem s u)

/-- For real-valued periodic vector fields `u, v ∈ H^s(𝕋³)³`, their Hermitian inner product is
real-valued. -/
theorem inner_eq_re_of_isRealVec {s : ℝ} {u v : PeriodicSobolevVec 3 s}
    (hu : IsRealVec u) (hv : IsRealVec v) :
    ⟪u, v⟫_ℂ = ((⟪u, v⟫_ℂ).re : ℂ) := by
  have hconj : conj ⟪u, v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PeriodicSobolev.inner_eq_tsum (u i) (v i)]
    have hhas := (PeriodicSobolev.hasSum_inner_eq (u i) (v i)).map
      Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
    have hts : conj (∑' k : Fin 3 → ℤ,
          (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) * conj ((u i).coeff k) * (v i).coeff k) =
        ∑' k : Fin 3 → ℤ,
          conj ((((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) * conj ((u i).coeff k) * (v i).coeff k) := by
      rw [(PeriodicSobolev.hasSum_inner_eq (u i) (v i)).tsum_eq]
      exact hhas.tsum_eq.symm
    rw [hts]
    conv_rhs => rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
      torusFreq_neg, norm_neg, hu i k, hv i k]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-! ## `H¹` Gradient Seminorm and Lifting -/

/-- Squared `L²` gradient seminorm `‖∇ u‖_{L²}² = ∑' k, ‖2π k‖² ∑_i |û_i(k)|²`. -/
def gradNormSq (u : PeriodicSobolevVec 3 0) : ℝ :=
  ∑' k : Fin 3 → ℤ, ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2

/-- Predicate stating that `u ∈ L²(𝕋³)³` has finite `H¹` gradient seminorm. -/
def HasFiniteGradNorm (u : PeriodicSobolevVec 3 0) : Prop :=
  Summable fun k : Fin 3 → ℤ => ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2

theorem gradNormSq_nonneg (u : PeriodicSobolevVec 3 0) : 0 ≤ gradNormSq u :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem gradNormSq_eq_sum_partialDeriv (v : PeriodicSobolevVec 3 1) :
    gradNormSq (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) v) =
      ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v i)‖ ^ 2 := by
  have hsum_i : ∀ i : Fin 3,
      HasSum (fun k : Fin 3 → ℤ => ‖torusFreq k‖ ^ 2 * ‖(v i).coeff k‖ ^ 2)
        (∑ j : Fin 3, ‖partialDerivH1 j (v i)‖ ^ 2) := fun i => by
    have h := hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ =>
      PeriodicSobolev.hasSum_norm_sq_eq (partialDerivH1 j (v i))
    refine h.congr_fun fun k => ?_
    simp only [Real.rpow_zero, one_mul, coeff_partialDerivH1, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul]
    rw [norm_torusFreq_sq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [torusFreq_apply]
  have htot : HasSum (fun k : Fin 3 → ℤ =>
      ∑ i : Fin 3, ‖torusFreq k‖ ^ 2 * ‖(v i).coeff k‖ ^ 2)
      (∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v i)‖ ^ 2) :=
    hasSum_sum fun i _ => hsum_i i
  refine (htot.congr_fun fun k => ?_).tsum_eq
  simp only [coeff_inclusionVec, Finset.mul_sum]

theorem hasFiniteGradNorm_of_h1 (v : PeriodicSobolevVec 3 1) :
    HasFiniteGradNorm (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) v) := by
  have hsum_i : ∀ i : Fin 3,
      Summable (fun k : Fin 3 → ℤ => ‖torusFreq k‖ ^ 2 * ‖(v i).coeff k‖ ^ 2) := fun i => by
    have h := summable_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ =>
      PeriodicSobolev.summable_norm_sq (partialDerivH1 j (v i))
    refine h.congr fun k => ?_
    simp only [Real.rpow_zero, one_mul, coeff_partialDerivH1, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul]
    rw [norm_torusFreq_sq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [torusFreq_apply]
  refine (summable_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ => hsum_i i).congr fun k => ?_
  simp only [coeff_inclusionVec, Finset.mul_sum]

theorem norm_sq_h1_eq (v : PeriodicSobolevVec 3 1) :
    ‖v‖ ^ 2 =
      ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 1) v‖ ^ 2 +
        gradNormSq (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) v) := by
  rw [gradNormSq_eq_sum_partialDeriv, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := norm_sq_succ_eq (d := 3) 0
    (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 1 ≤ 1) (v i))
  have hnorm : ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 1 ≤ 1) (v i)‖ = ‖v i‖ := by
    have hsq : ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 1 ≤ 1) (v i)‖ ^ 2 = ‖v i‖ ^ 2 := by
      rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
      refine tsum_congr fun k => by norm_num
    nlinarith [norm_nonneg (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 1 ≤ 1) (v i)),
      norm_nonneg (v i)]
  rw [hnorm] at h
  rw [h]
  congr 1
  · have h0 : PeriodicSobolev.inclusionCLM (by linarith : (0 : ℝ) ≤ 0 + 1)
        (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) + 1 ≤ 1) (v i)) =
        inclusionVec (by norm_num : (0 : ℝ) ≤ 1) v i := by
      apply PeriodicSobolev.ext_coeff; intro k; simp
    rw [h0]

/-- Every `u ∈ L²(𝕋³)³` with finite gradient seminorm lifts uniquely to `H¹(𝕋³)³`. -/
def h1Lift (u : PeriodicSobolevVec 3 0) (hu : HasFiniteGradNorm u) : PeriodicSobolevVec 3 1 :=
  WithLp.toLp 2 fun i : Fin 3 =>
    PeriodicSobolev.ofCoeff 1 (u i).coeff <| by
      rw [PeriodicSobolev.memℓp_weighted_iff]
      have h0 : Summable fun k : Fin 3 → ℤ => ‖(u i).coeff k‖ ^ 2 := by
        simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (u i)
      have h1 : Summable fun k : Fin 3 → ℤ => ‖torusFreq k‖ ^ 2 * ‖(u i).coeff k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ => by positivity) (fun k =>
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ => sq_nonneg ‖(u j).coeff k‖) (Finset.mem_univ i))
            (sq_nonneg _)) hu
      refine (h0.add h1).congr fun k => ?_
      rw [Real.rpow_one]; ring

@[simp]
theorem inclusionVec_h1Lift (u : PeriodicSobolevVec 3 0) (hu : HasFiniteGradNorm u) :
    inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (h1Lift u hu) = u := by
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  simp [h1Lift]

theorem gradNormSq_eq_re_inner_negLaplacian (u : PeriodicSobolevVec 3 2) :
    gradNormSq (inclusionVec (by norm_num : (0 : ℝ) ≤ 2) u) =
      (⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 2) u, negLaplacianH2 u⟫_ℂ).re := by
  have h1 : inclusionVec (by norm_num : (0 : ℝ) ≤ 2) u =
      inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (inclusionVec (by norm_num : (1 : ℝ) ≤ 2) u) :=
    (inclusionVec_comp _ _ u).symm
  rw [h1, gradNormSq_eq_sum_partialDeriv, inner_negLaplacianH2]
  have hr : ∀ i j : Fin 3,
      ⟪partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 2) u i),
        partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 2) u i)⟫_ℂ =
        ((‖partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 2) u i)‖ ^ 2 : ℝ) : ℂ) := by
    intro i j
    rw [inner_self_eq_norm_sq_to_K]; simp
  simp only [hr, Complex.re_sum, Complex.ofReal_re]

/-! ## Bilinear Leray–Convective Operator `B(u, v) = ℙ div(u ⊗ v)` -/

/-- Discrete convolution `∑' m, f.coeff m * g.coeff (k - m)` is absolutely summable for
`f, g ∈ H⁰(𝕋³)` by Cauchy–Schwarz. -/
theorem summable_norm_mul_coeff (f g : PeriodicSobolev 3 0) (k : Fin 3 → ℤ) :
    Summable fun m : Fin 3 → ℤ => ‖f.coeff m * g.coeff (k - m)‖ := by
  have hf : Summable fun m : Fin 3 → ℤ => ‖f.coeff m‖ ^ (2 : ℝ) := by
    simpa only [Real.rpow_zero, one_mul, Real.rpow_two] using PeriodicSobolev.summable_norm_sq f
  have hg : Summable fun m : Fin 3 → ℤ => ‖g.coeff (k - m)‖ ^ (2 : ℝ) := by
    have hg0 : Summable fun n : Fin 3 → ℤ => ‖g.coeff n‖ ^ (2 : ℝ) := by
      simpa only [Real.rpow_zero, one_mul, Real.rpow_two] using PeriodicSobolev.summable_norm_sq g
    exact (Equiv.subLeft k).summable_iff.mpr hg0
  have hcs := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hf hg).1
  exact hcs.congr fun m => (norm_mul _ _).symm

theorem summable_mul_coeff (f g : PeriodicSobolev 3 0) (k : Fin 3 → ℤ) :
    Summable fun m : Fin 3 → ℤ => f.coeff m * g.coeff (k - m) :=
  (summable_norm_mul_coeff f g k).of_norm

theorem norm_tsum_mul_coeff_le (f g : PeriodicSobolev 3 0) (k : Fin 3 → ℤ) :
    ‖∑' m : Fin 3 → ℤ, f.coeff m * g.coeff (k - m)‖ ≤ ‖f‖ * ‖g‖ := by
  have hf : HasSum (fun m : Fin 3 → ℤ => ‖f.coeff m‖ ^ (2 : ℝ)) (‖f‖ ^ 2) := by
    simpa only [Real.rpow_zero, one_mul, Real.rpow_two] using PeriodicSobolev.hasSum_norm_sq_eq f
  have hg : HasSum (fun m : Fin 3 → ℤ => ‖g.coeff (k - m)‖ ^ (2 : ℝ)) (‖g‖ ^ 2) := by
    have hg0 : HasSum (fun n : Fin 3 → ℤ => ‖g.coeff n‖ ^ (2 : ℝ)) (‖g‖ ^ 2) := by
      simpa only [Real.rpow_zero, one_mul, Real.rpow_two] using PeriodicSobolev.hasSum_norm_sq_eq g
    exact (Equiv.subLeft k).hasSum_iff.mpr hg0
  have hcs := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hf.summable hg.summable).2
  have hcs' : ∑' m : Fin 3 → ℤ, ‖f.coeff m‖ * ‖g.coeff (k - m)‖ ≤ ‖f‖ * ‖g‖ := by
    calc ∑' m : Fin 3 → ℤ, ‖f.coeff m‖ * ‖g.coeff (k - m)‖
        ≤ (∑' m : Fin 3 → ℤ, ‖f.coeff m‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑' m : Fin 3 → ℤ, ‖g.coeff (k - m)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
      _ = (‖f‖ ^ 2) ^ (1 / (2 : ℝ)) * (‖g‖ ^ 2) ^ (1 / (2 : ℝ)) := by
            rw [hf.tsum_eq, hg.tsum_eq]
      _ = ‖f‖ * ‖g‖ := by
            rw [← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_mul (norm_nonneg f),
                ← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul (norm_nonneg g)]
            norm_num
  calc ‖∑' m : Fin 3 → ℤ, f.coeff m * g.coeff (k - m)‖
      ≤ ∑' m : Fin 3 → ℤ, ‖f.coeff m * g.coeff (k - m)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_mul_coeff f g k)
    _ = ∑' m : Fin 3 → ℤ, ‖f.coeff m‖ * ‖g.coeff (k - m)‖ := tsum_congr fun m => norm_mul _ _
    _ ≤ ‖f‖ * ‖g‖ := hcs'

/-- Fourier coefficient of `div(u ⊗ v)_i` at frequency `k`:
`∑_j i (2π k_j) (û_j * v̂_i)(k)`. -/
def divConvectiveCoeff (u v : PeriodicSobolevVec 3 0) (i : Fin 3) (k : Fin 3 → ℤ) : ℂ :=
  ∑ j : Fin 3, Complex.I * (torusFreq k j : ℂ) *
    ∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m)

/-- Fourier coefficient of `(u · ∇) v_i` at frequency `k`:
`∑_j ∑'_m û_j(m) (∂_j v_i)ˆ(k - m)`. -/
def convectiveCoeff (u : PeriodicSobolevVec 3 0) (v : PeriodicSobolevVec 3 1)
    (i : Fin 3) (k : Fin 3 → ℤ) : ℂ :=
  ∑ j : Fin 3, ∑' m : Fin 3 → ℤ, (u j).coeff m * (partialDerivH1 j (v i)).coeff (k - m)

/-- For divergence-free `u ∈ H¹(𝕋³)³` and `v ∈ H¹(𝕋³)³`, `(u · ∇) v = div(u ⊗ v)` modewise. -/
theorem convectiveCoeff_eq_divConvectiveCoeff {u : PeriodicSobolevVec 3 1} (hdiv : IsDivFree u)
    (v : PeriodicSobolevVec 3 1) (i : Fin 3) (k : Fin 3 → ℤ) :
    convectiveCoeff (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u) v i k =
      divConvectiveCoeff (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u)
        (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) v) i k := by
  let u0 := inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u
  let v0 := inclusionVec (by norm_num : (0 : ℝ) ≤ 1) v
  have hterm : ∀ j : Fin 3,
      (∑' m : Fin 3 → ℤ, (u0 j).coeff m * (partialDerivH1 j (v i)).coeff (k - m)) =
        Complex.I * (torusFreq k j : ℂ) * (∑' m : Fin 3 → ℤ, (u0 j).coeff m * (v0 i).coeff (k - m)) -
          ∑' m : Fin 3 → ℤ, (partialDerivH1 j (u j)).coeff m * (v0 i).coeff (k - m) := by
    intro j
    have hs1 : Summable fun m : Fin 3 → ℤ =>
        Complex.I * (torusFreq k j : ℂ) * ((u0 j).coeff m * (v0 i).coeff (k - m)) :=
      (summable_mul_coeff (u0 j) (v0 i) k).mul_left _
    have hs2 : Summable fun m : Fin 3 → ℤ =>
        (partialDerivH1 j (u j)).coeff m * (v0 i).coeff (k - m) :=
      summable_mul_coeff (partialDerivH1 j (u j)) (v0 i) k
    rw [← tsum_mul_left, ← hs1.tsum_sub hs2]
    refine tsum_congr fun m => ?_
    simp only [u0, v0, coeff_inclusionVec, coeff_partialDerivH1, sub_eq_add_neg,
      torusFreq_add, torusFreq_neg, PiLp.add_apply, PiLp.neg_apply,
      Complex.ofReal_add, Complex.ofReal_neg]
    ring
  have hzero : ∑ j : Fin 3,
      ∑' m : Fin 3 → ℤ, (partialDerivH1 j (u j)).coeff m * (v0 i).coeff (k - m) = 0 := by
    rw [← Summable.tsum_finsetSum fun j _ =>
      summable_mul_coeff (partialDerivH1 j (u j)) (v0 i) k]
    convert tsum_zero with m
    rw [← Finset.sum_mul]
    have hdm : ∑ j : Fin 3, (partialDerivH1 j (u j)).coeff m = 0 := by
      have : ∑ j : Fin 3, (partialDerivH1 j (u j)).coeff m =
          Complex.I * ∑ j : Fin 3, (torusFreq m j : ℂ) * (u j).coeff m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [coeff_partialDerivH1]; ring
      rw [this, hdiv m, mul_zero]
    rw [hdm, zero_mul]
  unfold convectiveCoeff divConvectiveCoeff
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, hzero, sub_zero]

private theorem sum_norm_sq_divConvectiveCoeff_le (u v : PeriodicSobolevVec 3 0)
    (k : Fin 3 → ℤ) :
    ∑ i : Fin 3, ‖divConvectiveCoeff u v i k‖ ^ 2 ≤
      3 * ‖torusFreq k‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hi : ∀ i : Fin 3, ‖divConvectiveCoeff u v i k‖ ^ 2 ≤
      3 * ‖torusFreq k‖ ^ 2 * ‖u‖ ^ 2 * ‖v i‖ ^ 2 := fun i => by
    have hle1 : ‖divConvectiveCoeff u v i k‖ ≤
        ∑ j : Fin 3, |torusFreq k j| * (‖u j‖ * ‖v i‖) := by
      calc ‖divConvectiveCoeff u v i k‖
          ≤ ∑ j : Fin 3, ‖Complex.I * (torusFreq k j : ℂ) *
              ∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin 3, |torusFreq k j| * (‖u j‖ * ‖v i‖) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_tsum_mul_coeff_le (u j) (v i) k) (abs_nonneg _)
    have hsq1 : (∑ j : Fin 3, |torusFreq k j| * (‖u j‖ * ‖v i‖)) ^ 2 ≤
        (∑ j : Fin 3, (torusFreq k j) ^ 2) * (∑ j : Fin 3, (‖u j‖ * ‖v i‖) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
        (fun j => |torusFreq k j|) (fun j => ‖u j‖ * ‖v i‖)
      simpa only [sq_abs] using h
    have hsum_k : ∑ j : Fin 3, (torusFreq k j) ^ 2 = ‖torusFreq k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    have hsum_u : ∑ j : Fin 3, (‖u j‖ * ‖v i‖) ^ 2 = ‖u‖ ^ 2 * ‖v i‖ ^ 2 := by
      simp_rw [mul_pow, ← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2]
    have hsq2 : ‖divConvectiveCoeff u v i k‖ ^ 2 ≤ ‖torusFreq k‖ ^ 2 * ‖u‖ ^ 2 * ‖v i‖ ^ 2 := by
      have hnn : 0 ≤ ∑ j : Fin 3, |torusFreq k j| * (‖u j‖ * ‖v i‖) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc ‖divConvectiveCoeff u v i k‖ ^ 2
          ≤ (∑ j : Fin 3, |torusFreq k j| * (‖u j‖ * ‖v i‖)) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (divConvectiveCoeff u v i k)]) hle1
        _ ≤ ‖torusFreq k‖ ^ 2 * (‖u‖ ^ 2 * ‖v i‖ ^ 2) := by rwa [hsum_k, hsum_u] at hsq1
        _ = ‖torusFreq k‖ ^ 2 * ‖u‖ ^ 2 * ‖v i‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖torusFreq k‖, sq_nonneg ‖u‖, sq_nonneg ‖v i‖]
  calc ∑ i : Fin 3, ‖divConvectiveCoeff u v i k‖ ^ 2
      ≤ ∑ i : Fin 3, 3 * ‖torusFreq k‖ ^ 2 * ‖u‖ ^ 2 * ‖v i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hi i
    _ = 3 * ‖torusFreq k‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]

/-- Explicit operator-norm constant for `lerayConvCLM : H⁰ × H⁰ → H^{-r}` (`5 < 2 * r`). -/
def convectiveBound (r : ℝ) : ℝ :=
  Real.sqrt (3 * ∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (-(r - 1)))

theorem convectiveBound_nonneg (r : ℝ) : 0 ≤ convectiveBound r :=
  Real.sqrt_nonneg _

theorem lerayConv_memℓp {r : ℝ} (hr : 5 < 2 * r) (u v : PeriodicSobolevVec 3 0)
    (i : Fin 3) :
    Memℓp (fun k : Fin 3 → ℤ =>
      (sobolevWeight (-r) k : ℂ) *
        leraySymbol k (fun l => divConvectiveCoeff u v l k) i) 2 := by
  rw [PeriodicSobolev.memℓp_weighted_iff]
  have hs : Summable fun k : Fin 3 → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ (-(r - 1)) :=
    summable_one_add_norm_torusFreq_sq_rpow_neg (by norm_num; linarith)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (hs.mul_left (3 * ‖u‖ ^ 2 * ‖v‖ ^ 2))
  have h1 : ‖leraySymbol k (fun l => divConvectiveCoeff u v l k) i‖ ^ 2 ≤
      ∑ l : Fin 3, ‖leraySymbol k (fun m => divConvectiveCoeff u v m k) l‖ ^ 2 :=
    Finset.single_le_sum (f := fun l => ‖leraySymbol k (fun m => divConvectiveCoeff u v m k) l‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := h1.trans (sum_norm_sq_leraySymbol_le k (fun m => divConvectiveCoeff u v m k))
  have h3 := h2.trans (sum_norm_sq_divConvectiveCoeff_le u v k)
  have hpos : 0 < 1 + ‖torusFreq k‖ ^ 2 := by positivity
  have hpow : (1 + ‖torusFreq k‖ ^ 2) ^ (-r) * (1 + ‖torusFreq k‖ ^ 2) =
      (1 + ‖torusFreq k‖ ^ 2) ^ (-(r - 1)) := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  calc (1 + ‖torusFreq k‖ ^ 2) ^ (-r) *
        ‖leraySymbol k (fun l => divConvectiveCoeff u v l k) i‖ ^ 2
      ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (-r) * (3 * ‖torusFreq k‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hpos.le _)
    _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (-r) * (3 * (1 + ‖torusFreq k‖ ^ 2) * ‖u‖ ^ 2 * ‖v‖ ^ 2) := by
        gcongr; linarith
    _ = 3 * ‖u‖ ^ 2 * ‖v‖ ^ 2 * ((1 + ‖torusFreq k‖ ^ 2) ^ (-r) * (1 + ‖torusFreq k‖ ^ 2)) := by
        ring
    _ = 3 * ‖u‖ ^ 2 * ‖v‖ ^ 2 * (1 + ‖torusFreq k‖ ^ 2) ^ (-(r - 1)) := by rw [hpow]

def lerayConvFun {r : ℝ} (hr : 5 < 2 * r) (u v : PeriodicSobolevVec 3 0) :
    PeriodicSobolevVec 3 (-r) :=
  WithLp.toLp 2 fun i : Fin 3 =>
    PeriodicSobolev.ofCoeff (-r)
      (fun k => leraySymbol k (fun l => divConvectiveCoeff u v l k) i)
      (lerayConv_memℓp hr u v i)

theorem norm_lerayConvFun_le {r : ℝ} (hr : 5 < 2 * r) (u v : PeriodicSobolevVec 3 0) :
    ‖lerayConvFun hr u v‖ ≤ convectiveBound r * ‖u‖ * ‖v‖ := by
  have hs : Summable fun k : Fin 3 → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ (-(r - 1)) :=
    summable_one_add_norm_torusFreq_sq_rpow_neg (by norm_num; linarith)
  have hsq : ‖lerayConvFun hr u v‖ ^ 2 ≤ (convectiveBound r * ‖u‖ * ‖v‖) ^ 2 := by
    have hl : HasSum (fun k : Fin 3 → ℤ =>
        ∑ i : Fin 3, (1 + ‖torusFreq k‖ ^ 2) ^ (-r) * ‖(lerayConvFun hr u v i).coeff k‖ ^ 2)
        (‖lerayConvFun hr u v‖ ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact hasSum_sum fun i _ => PeriodicSobolev.hasSum_norm_sq_eq (lerayConvFun hr u v i)
    have hhr : HasSum (fun k : Fin 3 → ℤ =>
        (3 * ‖u‖ ^ 2 * ‖v‖ ^ 2) * (1 + ‖torusFreq k‖ ^ 2) ^ (-(r - 1)))
        ((convectiveBound r * ‖u‖ * ‖v‖) ^ 2) := by
      have hts := hs.hasSum.mul_left (3 * ‖u‖ ^ 2 * ‖v‖ ^ 2)
      convert hts using 1
      unfold convectiveBound
      have hnn : 0 ≤ 3 * ∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (-(r - 1)) :=
        mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hnn]; ring
    refine hl.tsum_eq.symm.trans_le <| (hl.summable.tsum_le_tsum ?_ hhr.summable).trans_eq hhr.tsum_eq
    · intro k
      have hpos : 0 < 1 + ‖torusFreq k‖ ^ 2 := by positivity
      have hpow : (1 + ‖torusFreq k‖ ^ 2) ^ (-r) * (1 + ‖torusFreq k‖ ^ 2) =
          (1 + ‖torusFreq k‖ ^ 2) ^ (-(r - 1)) := by
        rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
      calc ∑ i : Fin 3, (1 + ‖torusFreq k‖ ^ 2) ^ (-r) * ‖(lerayConvFun hr u v i).coeff k‖ ^ 2
          = (1 + ‖torusFreq k‖ ^ 2) ^ (-r) *
              ∑ i : Fin 3, ‖leraySymbol k (fun l => divConvectiveCoeff u v l k) i‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            simp only [lerayConvFun, PeriodicSobolev.coeff_ofCoeff]
        _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (-r) * (3 * ‖torusFreq k‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              ((sum_norm_sq_leraySymbol_le k _).trans (sum_norm_sq_divConvectiveCoeff_le u v k))
              (Real.rpow_nonneg hpos.le _)
        _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (-r) * (3 * (1 + ‖torusFreq k‖ ^ 2) * ‖u‖ ^ 2 * ‖v‖ ^ 2) := by
            gcongr; linarith
        _ = (3 * ‖u‖ ^ 2 * ‖v‖ ^ 2) * ((1 + ‖torusFreq k‖ ^ 2) ^ (-r) * (1 + ‖torusFreq k‖ ^ 2)) := by
            ring
        _ = (3 * ‖u‖ ^ 2 * ‖v‖ ^ 2) * (1 + ‖torusFreq k‖ ^ 2) ^ (-(r - 1)) := by rw [hpow]
  have hnn : 0 ≤ convectiveBound r * ‖u‖ * ‖v‖ :=
    mul_nonneg (mul_nonneg (convectiveBound_nonneg r) (norm_nonneg u)) (norm_nonneg v)
  nlinarith [norm_nonneg (lerayConvFun hr u v)]

/-- Continuous bilinear Leray–convective operator
`B(u, v) = ℙ div(u ⊗ v) : H⁰(𝕋³)³ →L[ℂ] H⁰(𝕋³)³ →L[ℂ] H^{-r}(𝕋³)³` for every `r > 5/2`. -/
def lerayConvCLM {r : ℝ} (hr : 5 < 2 * r) :
    PeriodicSobolevVec 3 0 →L[ℂ] PeriodicSobolevVec 3 0 →L[ℂ] PeriodicSobolevVec 3 (-r) :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => lerayConvFun hr u v
          map_add' := fun v₁ v₂ => by
            apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
            rw [PiLp.add_apply, PeriodicSobolev.coeff_add]
            simp only [lerayConvFun, PeriodicSobolev.coeff_ofCoeff]
            have hd : (fun l => divConvectiveCoeff u (v₁ + v₂) l k) =
                (fun l => divConvectiveCoeff u v₁ l k) + (fun l => divConvectiveCoeff u v₂ l k) := by
              funext l
              simp only [divConvectiveCoeff, Pi.add_apply, PiLp.add_apply,
                PeriodicSobolev.coeff_add, mul_add, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_add, ← (summable_mul_coeff (u j) (v₁ l) k).tsum_add
                (summable_mul_coeff (u j) (v₂ l) k)]
            rw [hd, leraySymbol_add]; rfl
          map_smul' := fun c v => by
            apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
            change ((lerayConvFun hr u (c • v)).ofLp i).coeff k =
              ((c • lerayConvFun hr u v).ofLp i).coeff k
            rw [PiLp.smul_apply, PeriodicSobolev.coeff_smul]
            simp only [lerayConvFun, PeriodicSobolev.coeff_ofCoeff]
            have hd : (fun l => divConvectiveCoeff u (c • v) l k) =
                c • (fun l => divConvectiveCoeff u v l k) := by
              funext l
              simp only [divConvectiveCoeff, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply,
                PeriodicSobolev.coeff_smul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [show (fun m : Fin 3 → ℤ => (u j).coeff m * (c * (v l).coeff (k - m))) =
                  fun m => c * ((u j).coeff m * (v l).coeff (k - m)) by funext m; ring,
                tsum_mul_left]
              ring
            rw [hd, leraySymbol_smul]; rfl }
      map_add' := fun u₁ u₂ => by
        ext v : 1
        apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
        change ((lerayConvFun hr (u₁ + u₂) v).ofLp i).coeff k =
          ((lerayConvFun hr u₁ v + lerayConvFun hr u₂ v).ofLp i).coeff k
        rw [PiLp.add_apply, PeriodicSobolev.coeff_add]
        simp only [lerayConvFun, PeriodicSobolev.coeff_ofCoeff]
        have hd : (fun l => divConvectiveCoeff (u₁ + u₂) v l k) =
            (fun l => divConvectiveCoeff u₁ v l k) + (fun l => divConvectiveCoeff u₂ v l k) := by
          funext l
          simp only [divConvectiveCoeff, Pi.add_apply, PiLp.add_apply,
            PeriodicSobolev.coeff_add, add_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_add, ← (summable_mul_coeff (u₁ j) (v l) k).tsum_add
            (summable_mul_coeff (u₂ j) (v l) k)]
        rw [hd, leraySymbol_add]; rfl
      map_smul' := fun c u => by
        refine LinearMap.ext fun v => ?_
        apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
        change ((lerayConvFun hr (c • u) v).ofLp i).coeff k =
          ((c • lerayConvFun hr u v).ofLp i).coeff k
        rw [PiLp.smul_apply, PeriodicSobolev.coeff_smul]
        simp only [lerayConvFun, PeriodicSobolev.coeff_ofCoeff]
        have hd : (fun l => divConvectiveCoeff (c • u) v l k) =
            c • (fun l => divConvectiveCoeff u v l k) := by
          funext l
          simp only [divConvectiveCoeff, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply,
            PeriodicSobolev.coeff_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show (fun m : Fin 3 → ℤ => c * (u j).coeff m * (v l).coeff (k - m)) =
              fun m => c * ((u j).coeff m * (v l).coeff (k - m)) by funext m; ring,
            tsum_mul_left]
          ring
        rw [hd, leraySymbol_smul]; rfl }
    (convectiveBound r)
    (fun u v => norm_lerayConvFun_le hr u v)

@[simp]
theorem lerayConvCLM_apply {r : ℝ} (hr : 5 < 2 * r) (u v : PeriodicSobolevVec 3 0) :
    lerayConvCLM hr u v = lerayConvFun hr u v := by
  simp [lerayConvCLM]

@[simp]
theorem coeff_lerayConvCLM {r : ℝ} (hr : 5 < 2 * r) (u v : PeriodicSobolevVec 3 0)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    (lerayConvCLM hr u v i).coeff k =
      leraySymbol k (fun l => divConvectiveCoeff u v l k) i := by
  rw [lerayConvCLM_apply]
  exact PeriodicSobolev.coeff_ofCoeff _ _ _ k

theorem norm_lerayConvCLM_le {r : ℝ} (hr : 5 < 2 * r) (u v : PeriodicSobolevVec 3 0) :
    ‖lerayConvCLM hr u v‖ ≤ convectiveBound r * ‖u‖ * ‖v‖ := by
  rw [lerayConvCLM_apply]
  exact norm_lerayConvFun_le hr u v

theorem isRealVec_lerayConvCLM {r : ℝ} (hr : 5 < 2 * r) {u v : PeriodicSobolevVec 3 0}
    (hu : IsRealVec u) (hv : IsRealVec v) :
    IsRealVec (lerayConvCLM hr u v) := by
  intro i k
  simp only [coeff_lerayConvCLM]
  have hd : (fun l => divConvectiveCoeff u v l (-k)) =
      fun l => conj (divConvectiveCoeff u v l k) := by
    funext l
    unfold divConvectiveCoeff
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, Complex.conj_I, torusFreq_neg, PiLp.neg_apply,
      Complex.ofReal_neg, Complex.conj_ofReal]
    have hhas := (summable_mul_coeff (u j) (v l) k).hasSum.map
      Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
    have ht : conj (∑' m : Fin 3 → ℤ, (u j).coeff m * (v l).coeff (k - m)) =
        ∑' m : Fin 3 → ℤ, (u j).coeff (-m) * (v l).coeff (-k - -m) := by
      have hc : conj (∑' m : Fin 3 → ℤ, (u j).coeff m * (v l).coeff (k - m)) =
          ∑' m : Fin 3 → ℤ, conj ((u j).coeff m * (v l).coeff (k - m)) := by
        rw [(summable_mul_coeff (u j) (v l) k).hasSum.tsum_eq]
        exact hhas.tsum_eq.symm
      rw [hc]
      refine tsum_congr fun m => ?_
      rw [map_mul, ← hu j m, ← hv l (k - m)]
      congr 2; abel
    rw [ht]
    have hneg : ∑' m : Fin 3 → ℤ, (u j).coeff (-m) * (v l).coeff (-k - -m) =
        ∑' m : Fin 3 → ℤ, (u j).coeff m * (v l).coeff (-k - m) :=
      (Equiv.neg (Fin 3 → ℤ)).tsum_eq (fun m => (u j).coeff m * (v l).coeff (-k - m))
    rw [hneg]; ring
  rw [hd]
  exact leraySymbol_neg_conj k (fun l => divConvectiveCoeff u v l k) i

/-! ## Dual Pairing and Trilinear Convective Forms -/

/-- Dual pairing `⟨w, f⟩_{H^s, H^{-s}} = ∑_i ∑'_k conj(ŵ_i(k)) f̂_i(k)` extending the
`L²(𝕋³)³` Hermitian inner product `⟪w, f⟫_ℂ`. -/
def sobolevPairing (s : ℝ) (f : PeriodicSobolevVec 3 (-s)) (w : PeriodicSobolevVec 3 s) : ℂ :=
  ∑ i : Fin 3, ∑' k : Fin 3 → ℤ, conj ((w i).coeff k) * (f i).coeff k

theorem summable_sobolevPairing_term (s : ℝ) (f : PeriodicSobolev 3 (-s))
    (w : PeriodicSobolev 3 s) :
    Summable fun k : Fin 3 → ℤ => conj (w.coeff k) * f.coeff k := by
  have hw : Summable fun k : Fin 3 → ℤ => ‖w.toWeighted k‖ ^ (2 : ℝ) := by
    have := (lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w.toWeighted).summable
    simpa only [ENNReal.toReal_ofNat] using this
  have hf : Summable fun k : Fin 3 → ℤ => ‖f.toWeighted k‖ ^ (2 : ℝ) := by
    have := (lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f.toWeighted).summable
    simpa only [ENNReal.toReal_ofNat] using this
  have hcs := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hw hf).1
  have hnorm : Summable fun k : Fin 3 → ℤ => ‖conj (w.toWeighted k) * f.toWeighted k‖ :=
    hcs.congr fun k => by simp
  refine hnorm.of_norm.congr fun k => ?_
  have hprod : (sobolevWeight (-s) k : ℂ) * (sobolevWeight s k : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← sobolevWeight_add]; simp
  change (conj (w.toWeighted k) * f.toWeighted k) =
    conj ((sobolevWeight (-s) k : ℂ) * w.toWeighted k) *
      ((sobolevWeight (-(-s)) k : ℂ) * f.toWeighted k)
  rw [neg_neg, map_mul, Complex.conj_ofReal]
  calc conj (w.toWeighted k) * f.toWeighted k
      = ((sobolevWeight (-s) k : ℂ) * (sobolevWeight s k : ℂ)) *
          (conj (w.toWeighted k) * f.toWeighted k) := by rw [hprod, one_mul]
    _ = _ := by ring

theorem norm_sobolevPairing_le (s : ℝ) (f : PeriodicSobolevVec 3 (-s)) (w : PeriodicSobolevVec 3 s) :
    ‖sobolevPairing s f w‖ ≤ ‖f‖ * ‖w‖ := by
  have hi : ∀ i : Fin 3,
      ‖∑' k : Fin 3 → ℤ, conj ((w i).coeff k) * (f i).coeff k‖ ≤ ‖f i‖ * ‖w i‖ := fun i => by
    have hrew : (fun k : Fin 3 → ℤ => conj ((w i).coeff k) * (f i).coeff k) =
        fun k => conj ((w i).toWeighted k) * (f i).toWeighted k := by
      funext k
      have hprod : (sobolevWeight (-s) k : ℂ) * (sobolevWeight s k : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← sobolevWeight_add]; simp
      change conj ((sobolevWeight (-s) k : ℂ) * (w i).toWeighted k) *
          ((sobolevWeight (-(-s)) k : ℂ) * (f i).toWeighted k) = _
      rw [neg_neg, map_mul, Complex.conj_ofReal]
      calc (sobolevWeight (-s) k : ℂ) * conj ((w i).toWeighted k) *
            ((sobolevWeight s k : ℂ) * (f i).toWeighted k)
          = ((sobolevWeight (-s) k : ℂ) * (sobolevWeight s k : ℂ)) *
              (conj ((w i).toWeighted k) * (f i).toWeighted k) := by ring
        _ = _ := by rw [hprod, one_mul]
    rw [hrew]
    have heq : ∑' k : Fin 3 → ℤ, conj ((w i).toWeighted k) * (f i).toWeighted k =
        ⟪(w i).toWeighted, (f i).toWeighted⟫_ℂ := by
      rw [lp.inner_eq_tsum]
      refine tsum_congr fun k => by simp [RCLike.inner_apply, mul_comm]
    rw [heq]
    have hnw : ‖(w i).toWeighted‖ = ‖w i‖ := (PeriodicSobolev.toWeightedEquiv 3 s).norm_map (w i)
    have hnf : ‖(f i).toWeighted‖ = ‖f i‖ := (PeriodicSobolev.toWeightedEquiv 3 (-s)).norm_map (f i)
    calc ‖⟪(w i).toWeighted, (f i).toWeighted⟫_ℂ‖
        ≤ ‖(w i).toWeighted‖ * ‖(f i).toWeighted‖ := norm_inner_le_norm _ _
      _ = ‖f i‖ * ‖w i‖ := by rw [hnw, hnf, mul_comm]
  calc ‖sobolevPairing s f w‖
      ≤ ∑ i : Fin 3, ‖∑' k : Fin 3 → ℤ, conj ((w i).coeff k) * (f i).coeff k‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ‖f i‖ * ‖w i‖ := Finset.sum_le_sum fun i _ => hi i
    _ ≤ Real.sqrt (∑ i : Fin 3, ‖f i‖ ^ 2) * Real.sqrt (∑ i : Fin 3, ‖w i‖ ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun i => ‖f i‖) (fun i => ‖w i‖)
        have hnn : 0 ≤ ∑ i : Fin 3, ‖f i‖ * ‖w i‖ :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt h
    _ = ‖f‖ * ‖w‖ := by
        rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2,
            Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (norm_nonneg w)]

/-- Divergence-form trilinear convective term
`b_div(u, v, w) = Re (∑_{i,j} ∑'_k conj((∂_j w_i)ˆ(k)) (-(û_j * v̂_i)(k)))`,
equal to `-∫_{𝕋³} ∑_{i,j} u_j v_i ∂_j w_i dx` for real-valued fields. -/
def convectiveTrilinDiv (u v : PeriodicSobolevVec 3 0) (w : PeriodicSobolevVec 3 3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3,
    ∑' k : Fin 3 → ℤ,
      conj ((partialDerivH3 j (w i)).coeff k) *
        -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))).re

private theorem summable_convectiveTrilinDiv_term (u v : PeriodicSobolevVec 3 0)
    (w : PeriodicSobolevVec 3 3) (i j : Fin 3) :
    Summable fun k : Fin 3 → ℤ =>
      ‖conj ((partialDerivH3 j (w i)).coeff k) *
        -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))‖ := by
  have hw := summable_norm_coeff (d := 3) (s := 2) (by norm_num) (partialDerivH3 j (w i))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (hw.mul_right (‖u j‖ * ‖v i‖))
  rw [norm_mul, Complex.norm_conj, norm_neg]
  exact mul_le_mul_of_nonneg_left (norm_tsum_mul_coeff_le (u j) (v i) k) (norm_nonneg _)

/-- Exact duality identity: for divergence-free `w ∈ H³(𝕋³)³`,
`b_div(u, v, w) = Re ⟨w, B(u, v)⟩_{H³, H⁻³}`. -/
theorem convectiveTrilinDiv_eq_pairing (u v : PeriodicSobolevVec 3 0)
    {w : PeriodicSobolevVec 3 3} (hdiv : IsDivFree w) :
    convectiveTrilinDiv u v w =
      (sobolevPairing 3 (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) w).re := by
  have hl_sum : ∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
      ∑ j : Fin 3, conj ((partialDerivH3 j (w i)).coeff k) *
        -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m)) := fun i =>
    summable_sum fun j _ => (summable_convectiveTrilinDiv_term u v w i j).of_norm
  have hr_sum : ∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
      conj ((w i).coeff k) * ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).coeff k :=
    fun i => summable_sobolevPairing_term 3 _ (w i)
  unfold convectiveTrilinDiv sobolevPairing
  have hL : ∑ i : Fin 3, ∑ j : Fin 3,
        ∑' k : Fin 3 → ℤ, conj ((partialDerivH3 j (w i)).coeff k) *
          -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m)) =
      ∑' k : Fin 3 → ℤ, ∑ i : Fin 3,
        conj ((w i).coeff k) * divConvectiveCoeff u v i k := by
    calc ∑ i : Fin 3, ∑ j : Fin 3,
          ∑' k : Fin 3 → ℤ, conj ((partialDerivH3 j (w i)).coeff k) *
            -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))
        = ∑ i : Fin 3, ∑' k : Fin 3 → ℤ, ∑ j : Fin 3,
            conj ((partialDerivH3 j (w i)).coeff k) *
              -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m)) :=
          Finset.sum_congr rfl fun i _ =>
            (Summable.tsum_finsetSum fun j _ =>
              (summable_convectiveTrilinDiv_term u v w i j).of_norm).symm
      _ = ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, ∑ j : Fin 3,
            conj ((partialDerivH3 j (w i)).coeff k) *
              -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m)) :=
          (Summable.tsum_finsetSum (s := Finset.univ) (f := fun i k =>
            ∑ j : Fin 3, conj ((partialDerivH3 j (w i)).coeff k) *
              -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))) fun i _ => hl_sum i).symm
      _ = ∑' k : Fin 3 → ℤ, ∑ i : Fin 3,
            conj ((w i).coeff k) * divConvectiveCoeff u v i k := by
          refine tsum_congr fun k => Finset.sum_congr rfl fun i _ => ?_
          unfold divConvectiveCoeff
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [coeff_partialDerivH3, map_mul, Complex.conj_I, Complex.conj_ofReal]
          ring
  have hR : ∑ i : Fin 3, ∑' k : Fin 3 → ℤ,
        conj ((w i).coeff k) * ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).coeff k =
      ∑' k : Fin 3 → ℤ, ∑ i : Fin 3,
        conj ((w i).coeff k) * leraySymbol k (fun l => divConvectiveCoeff u v l k) i := by
    rw [← Summable.tsum_finsetSum (s := Finset.univ) (f := fun i k =>
    conj ((w i).coeff k) * ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) i).coeff k)
    fun i _ => hr_sum i]
    refine tsum_congr fun k => Finset.sum_congr rfl fun i _ => by simp only [coeff_lerayConvCLM]
  rw [hL, hR]
  congr 1
  refine tsum_congr fun k => ?_
  have hsym := leraySymbol_inner_eq k (fun l => (w l).coeff k)
    (fun l => divConvectiveCoeff u v l k)
  have hfix : leraySymbol k (fun l => (w l).coeff k) = fun l => (w l).coeff k := by
    funext l
    rw [← coeff_lerayProjCLM 3 w l k, (isDivFree_iff_lerayProjCLM_eq_self w).mp hdiv]
  rw [hfix] at hsym
  exact hsym

/-- Uniform trilinear bound `|b_div(u, v, w)| ≤ 9 * sobolevEmbedConst 3 2 * ‖u‖ * ‖v‖ * ‖w‖`. -/
theorem abs_convectiveTrilinDiv_le (u v : PeriodicSobolevVec 3 0) (w : PeriodicSobolevVec 3 3) :
    |convectiveTrilinDiv u v w| ≤ 9 * sobolevEmbedConst 3 2 * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hle : |convectiveTrilinDiv u v w| ≤
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∑' k : Fin 3 → ℤ,
          ‖conj ((partialDerivH3 j (w i)).coeff k) *
            -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))‖ := by
    unfold convectiveTrilinDiv
    calc |(∑ i : Fin 3, ∑ j : Fin 3,
            ∑' k : Fin 3 → ℤ, conj ((partialDerivH3 j (w i)).coeff k) *
              -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))).re|
        ≤ ‖∑ i : Fin 3, ∑ j : Fin 3,
            ∑' k : Fin 3 → ℤ, conj ((partialDerivH3 j (w i)).coeff k) *
              -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            ‖∑' k : Fin 3 → ℤ, conj ((partialDerivH3 j (w i)).coeff k) *
              -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            ∑' k : Fin 3 → ℤ, ‖conj ((partialDerivH3 j (w i)).coeff k) *
              -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            norm_tsum_le_tsum_norm (summable_convectiveTrilinDiv_term u v w i j)
  have hterm : ∀ i j : Fin 3,
      ∑' k : Fin 3 → ℤ, ‖conj ((partialDerivH3 j (w i)).coeff k) *
          -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))‖ ≤
        sobolevEmbedConst 3 2 * ‖u‖ * ‖v‖ * ‖w‖ := fun i j => by
    have hw := summable_norm_coeff (d := 3) (s := 2) (by norm_num) (partialDerivH3 j (w i))
    have h1 : ∑' k : Fin 3 → ℤ, ‖conj ((partialDerivH3 j (w i)).coeff k) *
          -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))‖ ≤
        (∑' k : Fin 3 → ℤ, ‖(partialDerivH3 j (w i)).coeff k‖) * (‖u j‖ * ‖v i‖) := by
      rw [← tsum_mul_right]
      refine (summable_convectiveTrilinDiv_term u v w i j).tsum_le_tsum (fun k => ?_)
        (hw.mul_right _)
      rw [norm_mul, Complex.norm_conj, norm_neg]
      exact mul_le_mul_of_nonneg_left (norm_tsum_mul_coeff_le (u j) (v i) k) (norm_nonneg _)
    have h2 : ∑' k : Fin 3 → ℤ, ‖(partialDerivH3 j (w i)).coeff k‖ ≤
        sobolevEmbedConst 3 2 * ‖w‖ := by
      calc ∑' k : Fin 3 → ℤ, ‖(partialDerivH3 j (w i)).coeff k‖
          ≤ sobolevEmbedConst 3 2 * ‖partialDerivH3 j (w i)‖ :=
            tsum_norm_coeff_le (by norm_num : (3 : ℝ) < 2 * 2) _
        _ ≤ sobolevEmbedConst 3 2 * ‖w i‖ :=
            mul_le_mul_of_nonneg_left (norm_partialDerivH3_le j (w i))
              (sobolevEmbedConst_nonneg 3 2)
        _ ≤ sobolevEmbedConst 3 2 * ‖w‖ :=
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w i) (sobolevEmbedConst_nonneg 3 2)
    have h3 : ‖u j‖ * ‖v i‖ ≤ ‖u‖ * ‖v‖ :=
      mul_le_mul (PiLp.norm_apply_le u j) (PiLp.norm_apply_le v i) (norm_nonneg _) (norm_nonneg _)
    exact h1.trans <| (mul_le_mul h2 h3 (by positivity)
      (mul_nonneg (sobolevEmbedConst_nonneg 3 2) (norm_nonneg w))).trans_eq (by ring)
  calc |convectiveTrilinDiv u v w|
      ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (sobolevEmbedConst 3 2 * ‖u‖ * ‖v‖ * ‖w‖) :=
        hle.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j)
    _ = 9 * sobolevEmbedConst 3 2 * ‖u‖ * ‖v‖ * ‖w‖ := by simp; ring

theorem convectiveTrilinDiv_sub_left (u₁ u₂ v : PeriodicSobolevVec 3 0)
    (w : PeriodicSobolevVec 3 3) :
    convectiveTrilinDiv (u₁ - u₂) v w =
      convectiveTrilinDiv u₁ v w - convectiveTrilinDiv u₂ v w := by
  unfold convectiveTrilinDiv
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ((summable_convectiveTrilinDiv_term u₁ v w i j).of_norm).tsum_sub
    ((summable_convectiveTrilinDiv_term u₂ v w i j).of_norm)]
  refine tsum_congr fun k => ?_
  have hconv : (∑' m : Fin 3 → ℤ, ((u₁ - u₂) j).coeff m * (v i).coeff (k - m)) =
      (∑' m : Fin 3 → ℤ, (u₁ j).coeff m * (v i).coeff (k - m)) -
      (∑' m : Fin 3 → ℤ, (u₂ j).coeff m * (v i).coeff (k - m)) := by
    rw [← (summable_mul_coeff (u₁ j) (v i) k).tsum_sub (summable_mul_coeff (u₂ j) (v i) k)]
    refine tsum_congr fun m => by simp [sub_mul]
  rw [hconv]; ring

theorem convectiveTrilinDiv_sub_mid (u v₁ v₂ : PeriodicSobolevVec 3 0)
    (w : PeriodicSobolevVec 3 3) :
    convectiveTrilinDiv u (v₁ - v₂) w =
      convectiveTrilinDiv u v₁ w - convectiveTrilinDiv u v₂ w := by
  unfold convectiveTrilinDiv
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ((summable_convectiveTrilinDiv_term u v₁ w i j).of_norm).tsum_sub
    ((summable_convectiveTrilinDiv_term u v₂ w i j).of_norm)]
  refine tsum_congr fun k => ?_
  have hconv : (∑' m : Fin 3 → ℤ, (u j).coeff m * ((v₁ - v₂) i).coeff (k - m)) =
      (∑' m : Fin 3 → ℤ, (u j).coeff m * (v₁ i).coeff (k - m)) -
      (∑' m : Fin 3 → ℤ, (u j).coeff m * (v₂ i).coeff (k - m)) := by
    rw [← (summable_mul_coeff (u j) (v₁ i) k).tsum_sub (summable_mul_coeff (u j) (v₂ i) k)]
    refine tsum_congr fun m => by simp [mul_sub]
  rw [hconv]; ring

theorem convectiveTrilinDiv_sub_right (u v : PeriodicSobolevVec 3 0)
    (w₁ w₂ : PeriodicSobolevVec 3 3) :
    convectiveTrilinDiv u v (w₁ - w₂) =
      convectiveTrilinDiv u v w₁ - convectiveTrilinDiv u v w₂ := by
  unfold convectiveTrilinDiv
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ((summable_convectiveTrilinDiv_term u v w₁ i j).of_norm).tsum_sub
    ((summable_convectiveTrilinDiv_term u v w₂ i j).of_norm)]
  refine tsum_congr fun k => by simp [map_sub]; ring

/-- **Skew-symmetry of the trilinear convective form**: for divergence-free `u ∈ L²(𝕋³)³` and
real-valued `v, w ∈ H³(𝕋³)³`, `b_div(u, v, w) = -b_div(u, w, v)`. -/
theorem convectiveTrilinDiv_skew {u : PeriodicSobolevVec 3 0}
    (hu_div : IsDivFree u) {v w : PeriodicSobolevVec 3 3}
    (hv_real : IsRealVec v) (hw_real : IsRealVec w) :
    convectiveTrilinDiv u (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) v) w =
      -convectiveTrilinDiv u (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w) v := by
  suffices hsum : convectiveTrilinDiv u (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) v) w +
      convectiveTrilinDiv u (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w) v = 0 by linarith
  have hnorm_u : ∀ j m, ‖(u j).coeff m‖ ≤ ‖u j‖ := fun j m => by
    have hsq : ‖(u j).coeff m‖ ^ 2 ≤ ‖u j‖ ^ 2 := by
      have hs := PeriodicSobolev.hasSum_norm_sq_eq (u j)
      have := le_hasSum hs m fun _ _ => by positivity
      simpa only [Real.rpow_zero, one_mul] using this
    nlinarith [norm_nonneg ((u j).coeff m), norm_nonneg (u j)]
  have hrew : ∀ (a b : PeriodicSobolevVec 3 3), IsRealVec b →
      convectiveTrilinDiv u (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) a) b =
        (∑ i : Fin 3, ∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
          ∑ j : Fin 3, -(Complex.I * (torusFreq p.1 j : ℂ) * (b i).coeff p.1) *
            (u j).coeff (-(p.1 + p.2)) * (a i).coeff p.2).re := by
    intro a b hb
    unfold convectiveTrilinDiv
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprod_sum : ∀ j : Fin 3, Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
        -(Complex.I * (torusFreq p.1 j : ℂ) * (b i).coeff p.1) *
          (u j).coeff (-(p.1 + p.2)) * (a i).coeff p.2 := fun j => by
      have h1 : Summable fun r : Fin 3 → ℤ => ‖(partialDerivH3 j (b i)).coeff r‖ :=
        summable_norm_coeff (d := 3) (s := 2) (by norm_num) (partialDerivH3 j (b i))
      have h2 : Summable fun q : Fin 3 → ℤ => ‖(a i).coeff q‖ :=
        summable_norm_coeff (d := 3) (s := 3) (by norm_num) (a i)
      refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun p => ?_) ((Summable.mul_of_nonneg h1 h2 (fun _ => norm_nonneg _)
          (fun _ => norm_nonneg _)).mul_right ‖u j‖)
      calc ‖-(Complex.I * (torusFreq p.1 j : ℂ) * (b i).coeff p.1) *
              (u j).coeff (-(p.1 + p.2)) * (a i).coeff p.2‖
          = ‖(partialDerivH3 j (b i)).coeff p.1‖ * ‖(a i).coeff p.2‖ *
              ‖(u j).coeff (-(p.1 + p.2))‖ := by
            simp only [coeff_partialDerivH3, norm_mul, norm_neg]; ring
        _ ≤ ‖(partialDerivH3 j (b i)).coeff p.1‖ * ‖(a i).coeff p.2‖ * ‖u j‖ :=
            mul_le_mul_of_nonneg_left (hnorm_u j _) (by positivity)
    rw [Summable.tsum_finsetSum (s := Finset.univ) fun j _ => hprod_sum j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hprod_sum j).tsum_prod]
    rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    have hconj_b : conj ((partialDerivH3 j (b i)).coeff (-k)) =
        Complex.I * (torusFreq k j : ℂ) * (b i).coeff k := by
      have h := isRealValued_partialDerivH3 j (hb i) (-k)
      rw [neg_neg] at h
      rw [← h, coeff_partialDerivH3]
    simp only [Equiv.neg_apply]
    rw [hconj_b]
    rw [show (-(∑' m : Fin 3 → ℤ, (u j).coeff m * (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) a i).coeff (-k - m))) =
        ∑' m : Fin 3 → ℤ, -(u j).coeff m * (a i).coeff (-k - m) by
          rw [← tsum_neg]; exact tsum_congr fun m => by simp]
    rw [← tsum_mul_left, ← (Equiv.subLeft (-k)).tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [Equiv.subLeft_apply]
    have hidx1 : -k - (-k - q) = q := by abel
    have hidx2 : -(k + q) = -k - q := by abel
    rw [hidx1, hidx2]; ring
  have hswap : ∀ (a b : PeriodicSobolevVec 3 3) (i : Fin 3),
      (∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
        ∑ j : Fin 3, -(Complex.I * (torusFreq p.1 j : ℂ) * (b i).coeff p.1) *
          (u j).coeff (-(p.1 + p.2)) * (a i).coeff p.2) =
      (∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
        ∑ j : Fin 3, -(Complex.I * (torusFreq p.2 j : ℂ) * (b i).coeff p.2) *
          (u j).coeff (-(p.1 + p.2)) * (a i).coeff p.1) := by
    intro a b i
    rw [← (Equiv.prodComm (Fin 3 → ℤ) (Fin 3 → ℤ)).tsum_eq]
    refine tsum_congr fun p => Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]
  rw [hrew v w hw_real, hrew w v hv_real, ← Complex.add_re, ← Finset.sum_add_distrib]
  suffices h0 : ∑ i : Fin 3,
      ((∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
          ∑ j : Fin 3, -(Complex.I * (torusFreq p.1 j : ℂ) * (w i).coeff p.1) *
            (u j).coeff (-(p.1 + p.2)) * (v i).coeff p.2) +
       (∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
          ∑ j : Fin 3, -(Complex.I * (torusFreq p.1 j : ℂ) * (v i).coeff p.1) *
            (u j).coeff (-(p.1 + p.2)) * (w i).coeff p.2)) = 0 by
    rw [h0, Complex.zero_re]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hswap v w i]
  have hS1 : Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      ∑ j : Fin 3, -(Complex.I * (torusFreq p.2 j : ℂ) * (w i).coeff p.2) *
        (u j).coeff (-(p.1 + p.2)) * (v i).coeff p.1 := by
    refine summable_sum fun j _ => ?_
    have h1 : Summable fun r : Fin 3 → ℤ => ‖(v i).coeff r‖ :=
      summable_norm_coeff (d := 3) (s := 3) (by norm_num) (v i)
    have h2 : Summable fun q : Fin 3 → ℤ => ‖(partialDerivH3 j (w i)).coeff q‖ :=
      summable_norm_coeff (d := 3) (s := 2) (by norm_num) (partialDerivH3 j (w i))
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => ?_) ((Summable.mul_of_nonneg h1 h2 (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).mul_right ‖u j‖)
    calc ‖-(Complex.I * (torusFreq p.2 j : ℂ) * (w i).coeff p.2) *
            (u j).coeff (-(p.1 + p.2)) * (v i).coeff p.1‖
        = ‖(v i).coeff p.1‖ * ‖(partialDerivH3 j (w i)).coeff p.2‖ *
            ‖(u j).coeff (-(p.1 + p.2))‖ := by
          simp only [coeff_partialDerivH3, norm_mul, norm_neg]; ring
      _ ≤ ‖(v i).coeff p.1‖ * ‖(partialDerivH3 j (w i)).coeff p.2‖ * ‖u j‖ :=
          mul_le_mul_of_nonneg_left (hnorm_u j _) (by positivity)
  have hS2 : Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      ∑ j : Fin 3, -(Complex.I * (torusFreq p.1 j : ℂ) * (v i).coeff p.1) *
        (u j).coeff (-(p.1 + p.2)) * (w i).coeff p.2 := by
    refine summable_sum fun j _ => ?_
    have h1 : Summable fun r : Fin 3 → ℤ => ‖(partialDerivH3 j (v i)).coeff r‖ :=
      summable_norm_coeff (d := 3) (s := 2) (by norm_num) (partialDerivH3 j (v i))
    have h2 : Summable fun q : Fin 3 → ℤ => ‖(w i).coeff q‖ :=
      summable_norm_coeff (d := 3) (s := 3) (by norm_num) (w i)
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => ?_) ((Summable.mul_of_nonneg h1 h2 (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).mul_right ‖u j‖)
    calc ‖-(Complex.I * (torusFreq p.1 j : ℂ) * (v i).coeff p.1) *
            (u j).coeff (-(p.1 + p.2)) * (w i).coeff p.2‖
        = ‖(partialDerivH3 j (v i)).coeff p.1‖ * ‖(w i).coeff p.2‖ *
            ‖(u j).coeff (-(p.1 + p.2))‖ := by
          simp only [coeff_partialDerivH3, norm_mul, norm_neg]; ring
      _ ≤ ‖(partialDerivH3 j (v i)).coeff p.1‖ * ‖(w i).coeff p.2‖ * ‖u j‖ :=
          mul_le_mul_of_nonneg_left (hnorm_u j _) (by positivity)
  rw [← hS1.tsum_add hS2]
  convert tsum_zero with p
  rw [← Finset.sum_add_distrib]
  have hfac : ∑ j : Fin 3,
        (-(Complex.I * (torusFreq p.2 j : ℂ) * (w i).coeff p.2) *
            (u j).coeff (-(p.1 + p.2)) * (v i).coeff p.1 +
          -(Complex.I * (torusFreq p.1 j : ℂ) * (v i).coeff p.1) *
            (u j).coeff (-(p.1 + p.2)) * (w i).coeff p.2) =
      Complex.I * (v i).coeff p.1 * (w i).coeff p.2 *
        ∑ j : Fin 3, (torusFreq (-(p.1 + p.2)) j : ℂ) * (u j).coeff (-(p.1 + p.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [torusFreq_neg, torusFreq_add, PiLp.neg_apply, PiLp.add_apply,
      Complex.ofReal_neg, Complex.ofReal_add]
    ring
  rw [hfac, hu_div (-(p.1 + p.2)), mul_zero]

/-- **Energy cancellation**: `b_div(u, v, v) = 0` for divergence-free `u ∈ L²(𝕋³)³` and
real-valued `v ∈ H³(𝕋³)³`. -/
theorem convectiveTrilinDiv_self_eq_zero {u : PeriodicSobolevVec 3 0}
    (hu_div : IsDivFree u) {v : PeriodicSobolevVec 3 3} (hv_real : IsRealVec v) :
    convectiveTrilinDiv u (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) v) v = 0 := by
  have h := convectiveTrilinDiv_skew hu_div hv_real hv_real
  linarith

/-! ## Physical-Space Integral Bridge -/

private theorem norm_mFourier_eq_one (k : Fin 3 → ℤ) (x : UnitAddTorus (Fin 3)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp [UnitAddTorus.mFourier, fourier_apply, norm_prod]

private theorem integral_mul_mFourier_eq_tsum_mul_coeff
    {f g : PeriodicSobolev 3 0} (hf_real : PeriodicSobolev.IsRealValued f) (k : Fin 3 → ℤ) :
    ∫ x : UnitAddTorus (Fin 3),
        (PeriodicSobolev.toL2Equiv 3 f x) * (PeriodicSobolev.toL2Equiv 3 g x) *
          UnitAddTorus.mFourier (-k) x =
      ∑' m : Fin 3 → ℤ, f.coeff m * g.coeff (k - m) := by
  let fL : TorusL2 3 := PeriodicSobolev.toL2Equiv 3 f
  let gL : TorusL2 3 := PeriodicSobolev.toL2Equiv 3 g
  have hf_ae : ∀ᵐ x : UnitAddTorus (Fin 3) ∂volume, (fL x).im = 0 := by
    have h := (PeriodicSobolev.isRealValued_iff_toL2_ae_real le_rfl f).mp hf_real
    rwa [toL2CLM_zero_eq] at h
  have hmem : MemLp (fun x : UnitAddTorus (Fin 3) => UnitAddTorus.mFourier k x * fL x) 2 volume :=
    (Lp.memLp fL).norm.mono'
      ((UnitAddTorus.mFourier k).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fL))
      (ae_of_all _ fun x => by rw [norm_mul, norm_mFourier_eq_one, one_mul])
  let fshift : TorusL2 3 := hmem.toLp _
  have hinner_eq : ∫ x : UnitAddTorus (Fin 3), fL x * gL x * UnitAddTorus.mFourier (-k) x =
      ⟪fshift, gL⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hmem.coeFn_toLp] with x hx hfs
    rw [hfs, RCLike.inner_apply, map_mul, UnitAddTorus.mFourier_neg,
      Complex.conj_eq_iff_im.mpr hx]
    ring
  rw [hinner_eq]
  have hcoeff_fs : ∀ m : Fin 3 → ℤ,
      ((PeriodicSobolev.toL2Equiv 3).symm fshift).coeff m = f.coeff (m - k) := by
    intro m
    rw [PeriodicSobolev.coeff_toL2Equiv_symm]
    unfold UnitAddTorus.mFourierCoeff
    have h1 : ∫ x : UnitAddTorus (Fin 3), UnitAddTorus.mFourier (-m) x * fshift x =
        ∫ x : UnitAddTorus (Fin 3), UnitAddTorus.mFourier (-(m - k)) x * fL x := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with x hfs
      rw [hfs, ← mul_assoc, ← UnitAddTorus.mFourier_add]
      have hidx : -m + k = -(m - k) := by abel
      rw [hidx]
    simpa only [smul_eq_mul] using
      h1.trans (PeriodicSobolev.mFourierCoeff_toL2Equiv f (m - k))
  have hparseval : ⟪fshift, gL⟫_ℂ =
      ⟪(PeriodicSobolev.toL2Equiv 3).symm fshift, g⟫_ℂ := by
    have := (PeriodicSobolev.toL2Equiv 3).inner_map_map
      ((PeriodicSobolev.toL2Equiv 3).symm fshift) g
    simpa only [LinearIsometryEquiv.apply_symm_apply] using this
  rw [hparseval, PeriodicSobolev.inner_eq_tsum]
  rw [← (Equiv.subLeft k).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Real.rpow_zero, Complex.ofReal_one, one_mul, hcoeff_fs, Equiv.subLeft_apply]
  have hneg : k - m - k = -m := by abel
  rw [hneg, hf_real m, starRingEnd_self_apply]

/-- **Physical-space integral representation**: for real-valued `u, v ∈ L²(𝕋³)³` and real-valued
`w ∈ H³(𝕋³)³`, `b_div(u, v, w)` equals `-∫_{𝕋³} ∑_{i,j} u_j(x) v_i(x) ∂_j w_i(x) dx`. -/
theorem convectiveTrilinDiv_eq_integral {u v : PeriodicSobolevVec 3 0}
    (hu_real : IsRealVec u) (hv_real : IsRealVec v)
    {w : PeriodicSobolevVec 3 3} (hw_real : IsRealVec w) :
    convectiveTrilinDiv u v w =
      -∫ x : UnitAddTorus (Fin 3),
        ∑ i : Fin 3, ∑ j : Fin 3,
          (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 v i x).re *
            (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (w i)) x).re := by
  have hpair : ∀ i j : Fin 3,
      (∑' k : Fin 3 → ℤ,
        conj ((partialDerivH3 j (w i)).coeff k) *
          -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))).re =
      -∫ x : UnitAddTorus (Fin 3),
        (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 v i x).re *
          (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (w i)) x).re := by
    intro i j
    let fL : TorusL2 3 := toL2VecEquiv 3 u j
    let gL : TorusL2 3 := toL2VecEquiv 3 v i
    let dw : PeriodicSobolev 3 2 := partialDerivH3 j (w i)
    let hC : C(UnitAddTorus (Fin 3), ℂ) := toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) dw
    have hfg_int : Integrable (fun x : UnitAddTorus (Fin 3) => fL x * gL x) volume :=
      (Lp.memLp fL).integrable_mul (Lp.memLp gL)
    have hterm_int : ∀ k : Fin 3 → ℤ,
        Integrable (fun x : UnitAddTorus (Fin 3) =>
          conj (dw.coeff k) * (fL x * gL x * UnitAddTorus.mFourier (-k) x)) volume := fun k => by
      have h1 : Integrable (fun x : UnitAddTorus (Fin 3) =>
          fL x * gL x * UnitAddTorus.mFourier (-k) x) volume :=
        hfg_int.norm.mono'
          (hfg_int.aestronglyMeasurable.mul
            (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable)
          (ae_of_all _ fun x => by rw [norm_mul, norm_mFourier_eq_one, mul_one])
      exact h1.const_mul _
    have hsum_int : Summable fun k : Fin 3 → ℤ =>
        ∫ x : UnitAddTorus (Fin 3),
          ‖conj (dw.coeff k) * (fL x * gL x * UnitAddTorus.mFourier (-k) x)‖ := by
      have hdw := summable_norm_coeff (d := 3) (s := 2) (by norm_num) dw
      refine (hdw.mul_right (∫ x : UnitAddTorus (Fin 3), ‖fL x * gL x‖)).congr fun k => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [norm_mFourier_eq_one]
    have hpt : ∀ x : UnitAddTorus (Fin 3),
        fL x * gL x * conj (hC x) =
          ∑' k : Fin 3 → ℤ, conj (dw.coeff k) * (fL x * gL x * UnitAddTorus.mFourier (-k) x) := by
      intro x
      have hhas := hasSum_toContinuousMapCLM_apply (by norm_num : (3 : ℝ) < 2 * 2) dw x
      have hconj := hhas.map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
      have hmul := hconj.mul_left (fL x * gL x)
      refine (hmul.congr_fun fun k => ?_).tsum_eq.symm
      have hc : ((Complex.conjCLE.toAddMonoidHom ∘ fun k => dw.coeff k * UnitAddTorus.mFourier k x) k) =
          conj (dw.coeff k * UnitAddTorus.mFourier k x) := rfl
      rw [hc, map_mul, UnitAddTorus.mFourier_neg]; ring
    have hcomplex : ∫ x : UnitAddTorus (Fin 3), fL x * gL x * conj (hC x) =
        ∑' k : Fin 3 → ℤ,
          conj (dw.coeff k) * (∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m)) := by
      calc ∫ x : UnitAddTorus (Fin 3), fL x * gL x * conj (hC x)
          = ∫ x : UnitAddTorus (Fin 3),
              ∑' k : Fin 3 → ℤ, conj (dw.coeff k) * (fL x * gL x * UnitAddTorus.mFourier (-k) x) :=
            integral_congr_ae (ae_of_all _ hpt)
        _ = ∑' k : Fin 3 → ℤ, ∫ x : UnitAddTorus (Fin 3),
              conj (dw.coeff k) * (fL x * gL x * UnitAddTorus.mFourier (-k) x) :=
            integral_tsum (fun k => (hterm_int k).aestronglyMeasurable) (by
              have hconv : ∀ k : Fin 3 → ℤ,
                  ∫⁻ x : UnitAddTorus (Fin 3),
                    ‖conj (dw.coeff k) * (fL x * gL x * UnitAddTorus.mFourier (-k) x)‖ₑ =
                  ENNReal.ofReal (∫ x : UnitAddTorus (Fin 3),
                    ‖conj (dw.coeff k) * (fL x * gL x * UnitAddTorus.mFourier (-k) x)‖) := fun k => by
                rw [ofReal_integral_eq_lintegral_ofReal (hterm_int k).norm
                  (ae_of_all _ fun _ => norm_nonneg _)]
                refine lintegral_congr fun x => (ofReal_norm _).symm
              simp_rw [hconv]
              rw [← ENNReal.ofReal_tsum_of_nonneg
                (fun k => integral_nonneg fun _ => norm_nonneg _) hsum_int]
              exact ENNReal.ofReal_ne_top)
        _ = ∑' k : Fin 3 → ℤ,
              conj (dw.coeff k) * (∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m)) := by
            refine tsum_congr fun k => ?_
            rw [integral_const_mul]
            congr 1
            exact integral_mul_mFourier_eq_tsum_mul_coeff (hu_real j) k
    have hf_ae : ∀ᵐ x ∂volume, (fL x).im = 0 := by
      have h := (PeriodicSobolev.isRealValued_iff_toL2_ae_real le_rfl (u j)).mp (hu_real j)
      rwa [toL2CLM_zero_eq] at h
    have hg_ae : ∀ᵐ x ∂volume, (gL x).im = 0 := by
      have h := (PeriodicSobolev.isRealValued_iff_toL2_ae_real le_rfl (v i)).mp (hv_real i)
      rwa [toL2CLM_zero_eq] at h
    have hh_ae : ∀ᵐ x ∂volume, (hC x).im = 0 := by
      have h1 := (PeriodicSobolev.isRealValued_iff_toL2_ae_real (by norm_num : (0 : ℝ) ≤ 2) dw).mp
        (isRealValued_partialDerivH3 j (hw_real i))
      have h2 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) hC
      rw [toLp_toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) dw] at h2
      filter_upwards [h1, h2] with x hx1 hx2
      rw [← hx2]; exact hx1
    have hre_eq : (∫ x : UnitAddTorus (Fin 3), fL x * gL x * conj (hC x)).re =
        ∫ x : UnitAddTorus (Fin 3), (fL x).re * (gL x).re * (hC x).re := by
      have hint_c : Integrable (fun x : UnitAddTorus (Fin 3) => fL x * gL x * conj (hC x)) volume :=
        (hfg_int.norm.mul_const ‖hC‖).mono'
          (hfg_int.aestronglyMeasurable.mul hC.continuous.star.aestronglyMeasurable)
          (ae_of_all _ fun x => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (by rw [Complex.norm_conj]; exact hC.norm_coe_le_norm x) (norm_nonneg _))
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
      refine integral_congr_ae ?_
      filter_upwards [hf_ae, hg_ae, hh_ae] with x hfx hgx hhx
      simp only [Complex.reCLM_apply]
      rw [show fL x = ((fL x).re : ℂ) from Complex.ext rfl hfx,
          show gL x = ((gL x).re : ℂ) from Complex.ext rfl hgx,
          show hC x = ((hC x).re : ℂ) from Complex.ext rfl hhx,
          Complex.conj_ofReal]
      norm_cast
    have hneg_tsum : (∑' k : Fin 3 → ℤ,
          conj (dw.coeff k) * -(∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))) =
        -(∑' k : Fin 3 → ℤ,
          conj (dw.coeff k) * (∑' m : Fin 3 → ℤ, (u j).coeff m * (v i).coeff (k - m))) := by
      rw [← tsum_neg]; exact tsum_congr fun k => by ring
    rw [hneg_tsum, Complex.neg_re, ← hcomplex, hre_eq]
  have hint_ij : ∀ i j : Fin 3, Integrable (fun x : UnitAddTorus (Fin 3) =>
      (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 v i x).re *
        (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (w i)) x).re)
      volume := fun i j => by
    let fL := toL2VecEquiv 3 u j
    let gL := toL2VecEquiv 3 v i
    let hC := toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (w i))
    have hfg : Integrable (fun x : UnitAddTorus (Fin 3) => fL x * gL x) volume :=
      (Lp.memLp fL).integrable_mul (Lp.memLp gL)
    have hfg' : Integrable (fun x : UnitAddTorus (Fin 3) => (fL x).re * (gL x).re) volume := by
      refine (Complex.reCLM.integrable_comp hfg).congr ?_
      have hf_ae : ∀ᵐ x ∂volume, (fL x).im = 0 := by
        have h := (PeriodicSobolev.isRealValued_iff_toL2_ae_real le_rfl (u j)).mp (hu_real j)
        rwa [toL2CLM_zero_eq] at h
      have hg_ae : ∀ᵐ x ∂volume, (gL x).im = 0 := by
        have h := (PeriodicSobolev.isRealValued_iff_toL2_ae_real le_rfl (v i)).mp (hv_real i)
        rwa [toL2CLM_zero_eq] at h
      filter_upwards [hf_ae, hg_ae] with x hx hy
      simp [Complex.mul_re, hx, hy]
    exact (hfg'.norm.mul_const ‖hC‖).mono'
      (hfg'.aestronglyMeasurable.mul (Complex.continuous_re.comp hC.continuous).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm (hC x)).trans (hC.norm_coe_le_norm x)) (norm_nonneg _))
  unfold convectiveTrilinDiv
  simp only [Complex.re_sum, hpair, Finset.sum_neg_distrib]
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint_ij i j]

end

end TruthMines.Core.Analysis.FluidKinetic.NavierStokes
