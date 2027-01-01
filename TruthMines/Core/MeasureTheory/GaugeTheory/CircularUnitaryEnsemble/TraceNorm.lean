/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.TensorPower
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.TraceMoments
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Matrix.Order

/-! # All-rank contraction of holomorphic Haar trace polynomials

The genuine Gram range projection, including singular low ranks, compresses
the left-right permutation action. Averaging coefficients over conjugation
makes the action positive in the finite group algebra. Its trace is bounded
by the stable-rank trace, and the stable Diaconis–Shahshahani moment formula
evaluates the latter. Orthogonality separates distinct weighted degrees.

This all-rank estimate is used in the strong Szegő theorem, not asserted
as a new asymptotic result.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix BigOperators ComplexOrder
open Matrix Finset MeasureTheory
open TruthMines.Core
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.NumberTheory.Transcendence.TPower
open TruthMines.Core.LinearAlgebra.TensorPower
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open SUNSchurWeingarten

theorem relabel_factor {r : ℕ} (σ τ : Equiv.Perm (Fin r)) :
    relabelMatrix σ τ = relabelMatrix σ 1 * relabelMatrix 1 τ := by
  classical
  ext γ δ
  rw [Matrix.mul_apply]
  simp only [relabelMatrix_apply,mul_one,inv_one,one_mul]
  simp_rw [ite_mul,one_mul,zero_mul]
  have h (q : Equiv.Perm (Fin r)) : γ=σ*q ↔ q=σ⁻¹*γ := by
    constructor <;> intro he
    · rw [he,← mul_assoc,inv_mul_cancel,one_mul]
    · rw [he,← mul_assoc,mul_inv_cancel,one_mul]
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  have he : σ⁻¹*γ=δ*τ⁻¹ ↔ γ=σ*δ*τ⁻¹ := by
    constructor <;> intro he
    · calc γ = σ*(σ⁻¹*γ) := by simp [← mul_assoc]
           _ = σ*δ*τ⁻¹ := by rw [he,mul_assoc]
    · rw [he,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]
  simp [he]

def leftSum {r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) : Matrix (Equiv.Perm (Fin r)) (Equiv.Perm (Fin r)) ℂ :=
  ∑ σ, c σ • relabelMatrix σ 1

def rightSum {r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) : Matrix (Equiv.Perm (Fin r)) (Equiv.Perm (Fin r)) ℂ :=
  ∑ τ, star (c τ) • relabelMatrix 1 τ

theorem leftSum_apply {r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) (γ δ : Equiv.Perm (Fin r)) :
    leftSum c γ δ = c (γ*δ⁻¹) := by
  classical
  unfold leftSum
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,relabelMatrix_apply,inv_one,mul_one,
    mul_ite,mul_one,mul_zero]
  have h (σ : Equiv.Perm (Fin r)) : γ=σ*δ ↔ σ=γ*δ⁻¹ := by
    constructor <;> intro he
    · rw [he,mul_assoc,mul_inv_cancel,mul_one]
    · rw [he,mul_assoc,inv_mul_cancel,mul_one]
  simp [h]

theorem rightSum_apply {r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) (γ δ : Equiv.Perm (Fin r)) :
    rightSum c γ δ = star (c (γ⁻¹*δ)) := by
  classical
  unfold rightSum
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,relabelMatrix_apply,one_mul,
    mul_ite,mul_one,mul_zero]
  have h (τ : Equiv.Perm (Fin r)) : γ=δ*τ⁻¹ ↔ τ=γ⁻¹*δ := by
    constructor <;> intro he
    · rw [he,_root_.mul_inv_rev]
      simp [mul_assoc]
    · rw [he,_root_.mul_inv_rev]
      simp [← mul_assoc]
  simp [h]

theorem rightSum_adjoint {r : ℕ} (c : Equiv.Perm (Fin r) → ℂ)
    (hc : ∀ σ τ : Equiv.Perm (Fin r), c (σ*τ*σ⁻¹)=c τ) :
    rightSum c = (leftSum c)ᴴ := by
  ext γ δ
  rw [rightSum_apply,Matrix.conjTranspose_apply,leftSum_apply]
  congr 1
  simpa [← mul_assoc] using (hc γ (γ⁻¹*δ)).symm

theorem relabel_sum {r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) :
    (∑ σ, ∑ τ, (c σ*star (c τ)) • relabelMatrix σ τ) =
      leftSum c * rightSum c := by
  unfold leftSum rightSum
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [relabel_factor,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem projection_trace_bound (N r : ℕ) (B : Matrix (Equiv.Perm (Fin r)) (Equiv.Perm (Fin r)) ℂ) :
    ((gramRangeProjection N r * (B*Bᴴ)).trace).re ≤ (B*Bᴴ).trace.re := by
  let P := gramRangeProjection N r
  let Q := 1-P
  have hQh : Qᴴ=Q := by
    unfold Q P
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(gramRangeProjection_herm N r).eq]
  have hQi : Q*Q=Q := by
    unfold Q P
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      gramRangeProjection_idem]
    simp only [Matrix.one_mul]
    abel
  have hPSD := Matrix.posSemidef_conjTranspose_mul_self (Q*B)
  rw [Matrix.conjTranspose_mul,hQh,← Matrix.mul_assoc,Matrix.mul_assoc Bᴴ,hQi] at hPSD
  have htr := hPSD.trace_nonneg
  rw [Matrix.trace_mul_comm] at htr
  have hh := (Complex.nonneg_iff.mp htr).1
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm (B*Bᴴ) Q] at hh
  unfold Q at hh
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re] at hh
  exact sub_nonneg.mp hh


def summedTwist {N r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) (U : UN N) : ℂ :=
  ∑ σ,c σ*twistedTrace U.val σ

theorem continuous_summedTwist {N r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) :
    Continuous (summedTwist (N:=N) c) := by
  unfold summedTwist
  exact continuous_finsetSum _ fun i hi => continuous_const.mul
    ((continuous_twistedTrace i).comp continuous_subtype_val)

theorem summedTwist_moment {N r : ℕ} [NeZero N] (c : Equiv.Perm (Fin r) → ℂ) :
    (∫ U : UN N, summedTwist c U * star (summedTwist c U) ∂unHaar N) =
      (gramRangeProjection N r * (leftSum c * rightSum c)).trace := by
  classical
  unfold summedTwist
  have h (U : UN N) :
      (∑ σ, c σ * twistedTrace U.val σ) * star (∑ σ, c σ * twistedTrace U.val σ) =
        ∑ σ, ∑ τ, ((c σ*star (c τ)) * (twistedTrace U.val σ * star (twistedTrace U.val τ))) := by
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [star_mul]
    ring
  simp_rw [h]
  rw [integral_finsetSum]
  · simp_rw [← relabel_sum,Matrix.mul_sum,Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul,twisted_moment_U_all,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    · intro τ hτ
      exact ((continuous_const.mul (((continuous_twistedTrace σ).comp continuous_subtype_val).mul
        (((continuous_twistedTrace τ).comp continuous_subtype_val).star))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  · intro σ hσ
    apply integrable_finsetSum
    intro τ hτ
    exact ((continuous_const.mul (((continuous_twistedTrace σ).comp continuous_subtype_val).mul
      (((continuous_twistedTrace τ).comp continuous_subtype_val).star))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem summedTwist_norm_sq {N r : ℕ} [NeZero N] (c : Equiv.Perm (Fin r) → ℂ) :
    (∫ U : UN N, ‖summedTwist c U‖^2 ∂unHaar N) =
      ((gramRangeProjection N r * (leftSum c * rightSum c)).trace).re := by
  have h : Integrable (fun U : UN N => summedTwist c U * star (summedTwist c U)) (unHaar N) :=
    ((continuous_summedTwist c).mul (continuous_summedTwist c).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← summedTwist_moment]
  change _ = RCLike.re (∫ U : UN N, summedTwist c U * star (summedTwist c U) ∂unHaar N)
  rw [← integral_re h]
  apply integral_congr_ae
  filter_upwards [] with U
  change _ = (summedTwist c U * star (summedTwist c U)).re
  rw [complex_mul_star_eq_norm_sq,Complex.ofReal_re]

theorem summedTwist_contraction {N M r : ℕ} [NeZero N] [NeZero M]
    (c : Equiv.Perm (Fin r) → ℂ) (hc : ∀ σ τ, c (σ*τ*σ⁻¹)=c τ) (hM : r≤M) :
    (∫ U : UN N, ‖summedTwist c U‖^2 ∂unHaar N) ≤
      ∫ U : UN M, ‖summedTwist c U‖^2 ∂unHaar M := by
  rw [summedTwist_norm_sq,summedTwist_norm_sq,rightSum_adjoint _ hc,gramRangeProjection_eq_one hM,one_mul]
  exact projection_trace_bound N r _


theorem twistedTrace_perm_conj {N r : ℕ} (A : FundamentalMat N) (σ τ : Equiv.Perm (Fin r)) :
    twistedTrace A (σ*τ*σ⁻¹) = twistedTrace A τ := by
  unfold twistedTrace
  rw [map_mul,map_mul]
  have hc := commute_tensorPower_placeMatrix A σ
  calc
    _ = ((tmat (Fin r) A*placeMatrix σ*placeMatrix τ)*placeMatrix σ⁻¹).trace := by
      simp only [Matrix.mul_assoc]
    _ = (placeMatrix σ⁻¹*(tmat (Fin r) A*placeMatrix σ)*placeMatrix τ).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← hc.eq,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

def classAverage {r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) (τ : Equiv.Perm (Fin r)) : ℂ :=
  (Fintype.card (Equiv.Perm (Fin r)):ℂ)⁻¹ * ∑ γ, c (γ*τ*γ⁻¹)

theorem classAverage_central {r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) (σ τ : Equiv.Perm (Fin r)) :
    classAverage c (σ*τ*σ⁻¹) = classAverage c τ := by
  unfold classAverage
  congr 1
  calc
    _ = ∑ γ, c ((γ*σ)*τ*(γ*σ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro γ hγ
      simp [_root_.mul_inv_rev,mul_assoc]
    _ = _ := Equiv.sum_comp (Equiv.mulRight σ) (fun γ => c (γ*τ*γ⁻¹))

theorem summedTwist_classAverage {N r : ℕ} (c : Equiv.Perm (Fin r) → ℂ) (U : UN N) :
    summedTwist (classAverage c) U = summedTwist c U := by
  classical
  unfold summedTwist classAverage
  have he : (∑ τ : Equiv.Perm (Fin r), ((Fintype.card (Equiv.Perm (Fin r)):ℂ)⁻¹ * ∑ γ, c (γ*τ*γ⁻¹)) * twistedTrace U.val τ) =
    (Fintype.card (Equiv.Perm (Fin r)):ℂ)⁻¹ * ∑ τ, ∑ γ, c (γ*τ*γ⁻¹)*twistedTrace U.val τ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ ht
    rw [mul_assoc,Finset.sum_mul]
  rw [he,Finset.sum_comm]
  have hs (γ : Equiv.Perm (Fin r)) :
      (∑ τ, c (γ*τ*γ⁻¹)*twistedTrace U.val τ) =
        ∑ τ, c τ*twistedTrace U.val τ := by
    calc
      _ = ∑ τ, c (γ*τ*γ⁻¹)*twistedTrace U.val (γ*τ*γ⁻¹) := by
        simp_rw [twistedTrace_perm_conj]
      _ = _ := Equiv.sum_comp ((Equiv.mulLeft γ).trans (Equiv.mulRight γ⁻¹))
        (fun τ => c τ*twistedTrace U.val τ)
  simp_rw [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]

theorem summedTwist_contraction_any {N M r : ℕ} [NeZero N] [NeZero M]
    (c : Equiv.Perm (Fin r) → ℂ) (hM : r≤M) :
    (∫ U : UN N, ‖summedTwist c U‖^2 ∂unHaar N) ≤
      ∫ U : UN M, ‖summedTwist c U‖^2 ∂unHaar M := by
  have h := summedTwist_contraction (N:=N) (M:=M) (classAverage c) (classAverage_central c) hM
  simpa only [summedTwist_classAverage] using h


theorem homogeneous_contraction {N M r : ℕ} [NeZero N] [NeZero M] {ι : Type*} [Fintype ι]
    (l : ι → Multiset ℕ) (w : ι → ℂ) (hl : ∀ i j, j ∈ l i → 0<j)
    (hs : ∀ i, (l i).sum=r) (hM : r≤M) :
    (∫ U : UN N, ‖∑ i, w i*traceMonomial U (l i)‖^2 ∂unHaar N) ≤
      ∫ U : UN M, ‖∑ i, w i*traceMonomial U (l i)‖^2 ∂unHaar M := by
  classical
  have he (i : ι) := exists_cycle_traceMonomial (N:=1) (l i) (hl i) (hs i)
  choose σ hσ _ _ using he
  let c : Equiv.Perm (Fin r) → ℂ := fun τ => ∑ i, if τ=σ i then w i else 0
  have hEq {R : ℕ} (U : UN R) :
      summedTwist c U = ∑ i, w i*traceMonomial U (l i) := by
    unfold summedTwist c
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [traceMonomial_of_cycleType U (l i) (hl i) (hs i) _ (hσ i)]
  simpa only [hEq] using summedTwist_contraction_any (N:=N) (M:=M) c hM

def weightedDegree {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  ∑ j, (j.val+1)*a j

def holomorphicMonomial {N k : ℕ} (a : Fin k → ℕ) (U : UN N) : ℂ :=
  ∏ j, tracePower U j ^ a j

theorem continuous_holomorphicMonomial {N k : ℕ} (a : Fin k → ℕ) :
    Continuous (holomorphicMonomial (N:=N) a) := by
  unfold holomorphicMonomial
  apply continuous_finsetProd
  intro j hj
  unfold tracePower Matrix.trace
  fun_prop

def traceCombination {N k : ℕ} (s : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℂ) (U : UN N) : ℂ :=
  ∑ a ∈ s,c a*holomorphicMonomial a U

theorem continuous_traceCombination {N k : ℕ} (s : Finset (Fin k → ℕ))
    (c : (Fin k → ℕ) → ℂ) : Continuous (traceCombination (N:=N) s c) := by
  unfold traceCombination
  exact continuous_finsetSum _ fun a ha => continuous_const.mul (continuous_holomorphicMonomial a)

theorem traceCombination_homogeneous_contraction {N M k r : ℕ} [NeZero N] [NeZero M]
    (s : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℂ)
    (hs : ∀ a ∈ s, weightedDegree a=r) (hM : r≤M) :
    (∫ U : UN N, ‖traceCombination s c U‖^2 ∂unHaar N) ≤
      ∫ U : UN M, ‖traceCombination s c U‖^2 ∂unHaar M := by
  classical
  have h := homogeneous_contraction (N:=N) (M:=M)
    (fun a : s => partsOfExponent a.val) (fun a => c a.val)
    (fun a => partsOfExponent_positive a.val) (fun a => (partsOfExponent_sum a.val).trans (hs a.val a.prop)) hM
  simp_rw [traceMonomial_parts] at h
  change (∫ U : UN N, ‖∑ a : s,c a.val*holomorphicMonomial a.val U‖^2 ∂unHaar N) ≤
    ∫ U : UN M, ‖∑ a : s,c a.val*holomorphicMonomial a.val U‖^2 ∂unHaar M at h
  have he {R : ℕ} (U : UN R) :
      (∑ a : s,c a.val*holomorphicMonomial a.val U)=traceCombination s c U := by
    unfold traceCombination
    exact (Finset.sum_subtype (p:=fun a => a ∈ s) s (fun _ => Iff.rfl)
      (fun a => c a*holomorphicMonomial a U)).symm
  simpa only [he] using h


theorem traceCombination_cross {N k : ℕ} [NeZero N]
    (s t : Finset (Fin k → ℕ)) (c d : (Fin k → ℕ) → ℂ) :
    (∫ U : UN N, traceCombination s c U * star (traceCombination t d U) ∂unHaar N) =
      ∑ a ∈ s, ∑ b ∈ t, c a*star (d b) *
        ∫ U : UN N, holomorphicMonomial a U * star (holomorphicMonomial b U) ∂unHaar N := by
  unfold traceCombination
  have h (U : UN N) :
      (∑ a ∈ s,c a*holomorphicMonomial a U)*star (∑ b ∈ t,d b*holomorphicMonomial b U) =
        ∑ a ∈ s, ∑ b ∈ t,(c a*star (d b))*(holomorphicMonomial a U*star (holomorphicMonomial b U)) := by
    rw [star_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [star_mul]
    ring
  simp_rw [h]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro b hb
      exact ((continuous_const.mul ((continuous_holomorphicMonomial a).mul
        (continuous_holomorphicMonomial b).star)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  · intro a ha
    apply integrable_finsetSum
    intro b hb
    exact ((continuous_const.mul ((continuous_holomorphicMonomial a).mul
      (continuous_holomorphicMonomial b).star)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

theorem traceCombination_orthogonal {N k r s : ℕ} [NeZero N]
    (t u : Finset (Fin k → ℕ)) (c d : (Fin k → ℕ) → ℂ)
    (ht : ∀ a∈t,weightedDegree a=r) (hu : ∀ a∈u,weightedDegree a=s) (hne : r≠s) :
    (∫ U : UN N, traceCombination t c U * star (traceCombination u d U) ∂unHaar N) = 0 := by
  rw [traceCombination_cross]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hd : weightedDegree a≠weightedDegree b := by rw [ht a ha,hu b hb]; exact hne
  rw [show (∫ U : UN N, holomorphicMonomial a U * star (holomorphicMonomial b U) ∂unHaar N)=0 from
    tracePower_mixed_moment_unequal _ _ hd,mul_zero]

theorem traceCombination_norm_sq {N k : ℕ} [NeZero N]
    (s : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℂ) :
    (∫ U : UN N, ‖traceCombination s c U‖^2 ∂unHaar N) =
      (∫ U : UN N, traceCombination s c U*star (traceCombination s c U) ∂unHaar N).re := by
  have h : Integrable (fun U : UN N => traceCombination s c U*star (traceCombination s c U)) (unHaar N) :=
    ((continuous_traceCombination s c).mul (continuous_traceCombination s c).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change _ = RCLike.re (∫ U : UN N, traceCombination s c U*star (traceCombination s c U) ∂unHaar N)
  rw [← integral_re h]
  apply integral_congr_ae
  filter_upwards [] with U
  change _ = (traceCombination s c U*star (traceCombination s c U)).re
  rw [complex_mul_star_eq_norm_sq,Complex.ofReal_re]


theorem traceCombination_decompose {N k : ℕ} (s : Finset (Fin k → ℕ))
    (c : (Fin k → ℕ) → ℂ) (U : UN N) :
    traceCombination s c U = ∑ r ∈ s.image weightedDegree,
      traceCombination (s.filter (fun a => weightedDegree a=r)) c U := by
  classical
  unfold traceCombination
  exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem weightedDegree hi)
    (fun i => c i*holomorphicMonomial i U)).symm

theorem traceCombination_norm_decompose {N k : ℕ} [NeZero N] (s : Finset (Fin k → ℕ))
    (c : (Fin k → ℕ) → ℂ) :
    (∫ U : UN N, ‖traceCombination s c U‖^2 ∂unHaar N) =
      ∑ r ∈ s.image weightedDegree,
        ∫ U : UN N, ‖traceCombination (s.filter (fun a => weightedDegree a=r)) c U‖^2 ∂unHaar N := by
  classical
  rw [traceCombination_norm_sq]
  simp_rw [traceCombination_norm_sq]
  let t := s.image weightedDegree
  let F : ℕ → UN N → ℂ := fun r U => traceCombination (s.filter (fun a => weightedDegree a=r)) c U
  have hdecomp (U : UN N) : traceCombination s c U = ∑ r ∈ t,F r U := traceCombination_decompose s c U
  simp_rw [hdecomp,star_sum,Finset.sum_mul,Finset.mul_sum]
  have hi (r q : ℕ) : Integrable (fun U : UN N => F r U * star (F q U)) (unHaar N) :=
    ((continuous_traceCombination _ _).mul (continuous_traceCombination _ _).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i hi' => integrable_finsetSum _ (fun j hj => hi i j))]
  simp_rw [integral_finsetSum _ (fun j hj => hi _ j)]
  have hsum (r : ℕ) (hr : r∈t) :
      (∑ q∈t, ∫ U : UN N, F r U*star (F q U) ∂unHaar N) =
        ∫ U : UN N, F r U*star (F r U) ∂unHaar N := by
    apply Finset.sum_eq_single r
    · intro q hq hne
      exact traceCombination_orthogonal _ _ _ _ (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a ha => (Finset.mem_filter.mp ha).2) hne.symm
    · exact fun h => (h hr).elim
  rw [show (∑ r∈t, ∑ q∈t, ∫ U : UN N, F r U*star (F q U) ∂unHaar N) =
    ∑ r∈t, ∫ U : UN N, F r U*star (F r U) ∂unHaar N from Finset.sum_congr rfl hsum]
  exact Complex.re_sum _ _

theorem traceCombination_contraction {N M k : ℕ} [NeZero N] [NeZero M]
    (s : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℂ)
    (hM : ∀ a∈s, weightedDegree a≤M) :
    (∫ U : UN N, ‖traceCombination s c U‖^2 ∂unHaar N) ≤
      ∫ U : UN M, ‖traceCombination s c U‖^2 ∂unHaar M := by
  classical
  rw [traceCombination_norm_decompose,traceCombination_norm_decompose]
  apply Finset.sum_le_sum
  intro r hr
  apply traceCombination_homogeneous_contraction _ _ (fun a ha => (Finset.mem_filter.mp ha).2)
  obtain ⟨a,ha,hr'⟩ := Finset.mem_image.mp hr
  rw [← hr']
  exact hM a ha

def holomorphicWeight {k : ℕ} (a : Fin k → ℕ) : ℝ :=
  ∏ j, ((j.val+1:ℕ):ℝ)^a j * ((a j).factorial:ℝ)

theorem holomorphicWeight_nonneg {k : ℕ} (a : Fin k → ℕ) : 0≤holomorphicWeight a := by
  unfold holomorphicWeight
  positivity

theorem traceCombination_norm_stable {N k : ℕ} [NeZero N] (s : Finset (Fin k → ℕ))
    (c : (Fin k → ℕ) → ℂ) (hN : ∀ a∈s,weightedDegree a≤N) :
    (∫ U : UN N, ‖traceCombination s c U‖^2 ∂unHaar N) =
      ∑ a∈s, ‖c a‖^2*holomorphicWeight a := by
  classical
  rw [traceCombination_norm_sq,traceCombination_cross]
  have h (a : Fin k → ℕ) (ha : a∈s) :
      (∑ b∈s, c a * star (c b) *
        (∫ U : UN N, holomorphicMonomial a U*star (holomorphicMonomial b U) ∂unHaar N)) =
        ((‖c a‖^2*holomorphicWeight a:ℝ):ℂ) := by
    rw [Finset.sum_eq_single a]
    · rw [show (∫ U : UN N,holomorphicMonomial a U*star (holomorphicMonomial a U) ∂unHaar N) =
        if a=a then ∏ j, ((j.val+1:ℕ):ℂ)^a j * ((a j).factorial:ℂ) else 0 from
        tracePower_mixed_moment a a (hN a ha) (hN a ha),ite_eq_left rfl,complex_mul_star_eq_norm_sq]
      unfold holomorphicWeight
      push_cast
      rfl
    · intro b hb hne
      rw [show (∫ U : UN N,holomorphicMonomial a U*star (holomorphicMonomial b U) ∂unHaar N) =
        if a=b then ∏ j, ((j.val+1:ℕ):ℂ)^a j * ((a j).factorial:ℂ) else 0 from
        tracePower_mixed_moment a b (hN a ha) (hN b hb),ite_eq_right hne.symm,mul_zero]
    · exact fun h => (h ha).elim
  rw [Finset.sum_congr rfl h,Complex.re_sum]
  simp [-Complex.ofReal_pow]

theorem traceCombination_norm_bound {N k : ℕ} [NeZero N] (s : Finset (Fin k → ℕ))
    (c : (Fin k → ℕ) → ℂ) :
    (∫ U : UN N, ‖traceCombination s c U‖^2 ∂unHaar N) ≤
      ∑ a∈s, ‖c a‖^2*holomorphicWeight a := by
  let M := s.sup weightedDegree + 1
  have : NeZero M := ⟨by unfold M; omega⟩
  have hM (a : Fin k → ℕ) (ha : a∈s) : weightedDegree a≤M :=
    (Finset.le_sup ha).trans (by unfold M; omega)
  exact (traceCombination_contraction (N:=N) (M:=M) s c hM).trans_eq
    (traceCombination_norm_stable s c hM)


end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
