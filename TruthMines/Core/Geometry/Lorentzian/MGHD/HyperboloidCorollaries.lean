module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.HyperboloidUniqueness
import Mathlib.Algebra.Order.Chebyshev

/-!
# Cone and hyperboloid uniqueness corollaries

Specializations of `wave_zero_on_sublevel`:

1. `linear_wave_zero_on_cone`: uniqueness for homogeneous linear scalar wave
   equations on a Euclidean cone `{t ∈ [0, T], ‖x‖ < r₀ - c * t}` when the
   principal matrix is uniformly close to Minkowski `diag(-1, 1, 1, 1)`.
2. `quasilinear_wave_eq_on_sublevel`: uniqueness of differences of two smooth
   solutions to the same quasilinear `WaveEquation A F` on any strictly
   spacelike sublevel slab `{t ∈ [t₀, T], φ ≤ 0}`.
3. `linear_wave_zero_on_sublevel`: uniqueness for linear scalar wave equations
   `∑ A^{ab} ∂_a ∂_b v = ∑ B^a ∂_a v` on any strictly spacelike sublevel slab.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear (chartJet chartJet_comm)
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution (splitChart)

noncomputable section

/-- Minkowski metric matrix `diag(-1, 1, 1, 1)`. -/
def minkowskiMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin 3 => (1 : ℝ)))

theorem minkowskiMat_entry (i j : Fin 4) :
    minkowskiMat i j = if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [minkowskiMat, Matrix.diagonal] <;> rfl

theorem minkowskiMat_symm : minkowskiMat.IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, minkowskiMat, Matrix.diagonal_apply]; split_ifs with h1 h2 <;> simp_all

theorem minkowskiMat_time : minkowskiMat 0 0 < 0 := by
  simp [minkowskiMat]

theorem minkowskiMat_space (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    0 < ∑ i : Fin 3, ∑ j : Fin 3, minkowskiMat i.succ j.succ * v i * v j := by
  have heq : ∑ i : Fin 3, ∑ j : Fin 3, minkowskiMat i.succ j.succ * v i * v j =
      ∑ i : Fin 3, (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [minkowskiMat, pow_two]
    · intro j _ hji; simp [minkowskiMat, Fin.succ_inj, Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [heq]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- For a matrix `A` entrywise within `δ < 1/64` of `minkowskiMat`, any cone
`φ(t, x) = ‖x‖² - (r₀ - 2t)²` has strictly spacelike zero level set for `t < r₀/2`. -/
theorem cone_spacelike_of_close {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ a b : Fin 4, |A a b - minkowskiMat a b| ≤ 1 / 64)
    {r₀ t : ℝ} {x : Vec3} (ht : t < r₀ / 2)
    (hzero : (∑ i : Fin 3, (x i) ^ 2) - (r₀ - 2 * t) ^ 2 = 0) :
    let φ : Vec4 → ℝ := fun y => (∑ i : Fin 3, (y i.succ) ^ 2) - (r₀ - 2 * y 0) ^ 2
    0 < chartJet φ (splitChart.symm (t, x)) 0 ∧
      Matrix.toBilin' A (fun a => chartJet φ (splitChart.symm (t, x)) a)
        (fun a => chartJet φ (splitChart.symm (t, x)) a) < 0 := by
  intro φ
  have hs_pos : 0 < r₀ - 2 * t := by linarith
  have hx_sq : ∑ i : Fin 3, (x i) ^ 2 = (r₀ - 2 * t) ^ 2 := by linarith
  have hd_eq : ∀ a : Fin 4, chartJet φ (splitChart.symm (t, x)) a =
      match a with
      | ⟨0, _⟩ => 4 * (r₀ - 2 * t)
      | ⟨i + 1, hi⟩ => 2 * x ⟨i, by omega⟩ := by
    intro a
    have hsum_d : HasFDerivAt (fun y : Vec4 => ∑ i : Fin 3, (y i.succ) ^ 2)
        (∑ i : Fin 3, (2 * (splitChart.symm (t, x) i.succ)) • (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ))
        (splitChart.symm (t, x)) := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have hp := (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := splitChart.symm (t, x))
      convert hp.mul hp using 1
      · funext y; change (y i.succ) ^ 2 = y i.succ * y i.succ; ring
      · ext v; simp only [smul_apply, add_apply, smul_eq_mul]; change 2 * splitChart.symm (t, x) i.succ * v i.succ = splitChart.symm (t, x) i.succ * v i.succ + splitChart.symm (t, x) i.succ * v i.succ; ring
    have ht_d : HasFDerivAt (fun y : Vec4 => (r₀ - 2 * y 0) ^ 2)
        ((-4 * (r₀ - 2 * splitChart.symm (t, x) 0)) • (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ))
        (splitChart.symm (t, x)) := by
      have hp := (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := splitChart.symm (t, x))
      have hlin := (hp.const_mul (-2 : ℝ)).const_add r₀
      have hsq := hlin.mul hlin
      convert hsq using 1
      · funext y; change (r₀ - 2 * y 0) ^ 2 = (r₀ + -2 * y 0) * (r₀ + -2 * y 0); ring
      · ext v; simp only [smul_apply, add_apply, smul_eq_mul]; change (-4 * (r₀ - 2 * splitChart.symm (t, x) 0)) * v 0 = (r₀ + -2 * splitChart.symm (t, x) 0) * (-2 * v 0) + (r₀ + -2 * splitChart.symm (t, x) 0) * (-2 * v 0); ring
    have htot := (hsum_d.sub ht_d).fderiv
    change fderiv ℝ φ (splitChart.symm (t, x)) (EuclideanSpace.single a 1) = _
    change fderiv ℝ ((fun y : Vec4 => ∑ i : Fin 3, (y i.succ) ^ 2) - fun y : Vec4 => (r₀ - 2 * y 0) ^ 2) (splitChart.symm (t, x)) (EuclideanSpace.single a 1) = _
    rw [htot]
    cases a using Fin.cases with
    | zero =>
      simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, ← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time, splitChart.apply_symm_apply]
      have hs0 (i : Fin 3) : (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 4) 1) = 0 := by
        change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) i.succ = 0
        simp [EuclideanSpace.single, Fin.succ_ne_zero]
      have h00 : (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 4) 1) = 1 := by
        change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 1
        simp [EuclideanSpace.single]
      simp [hs0, h00]
    | succ i =>
      simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, ← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_space, splitChart.apply_symm_apply]
      have h0s : (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ) (EuclideanSpace.single i.succ 1) = 0 := by
        change (EuclideanSpace.single i.succ (1 : ℝ)) 0 = 0
        simp [EuclideanSpace.single, (Fin.succ_ne_zero i).symm]
      have hjs (j : Fin 3) : (EuclideanSpace.proj j.succ : Vec4 →L[ℝ] ℝ) (EuclideanSpace.single i.succ 1) = if j = i then 1 else 0 := by
        change (EuclideanSpace.single i.succ (1 : ℝ)) j.succ = _
        simp [EuclideanSpace.single, PiLp.single_apply, Fin.succ_inj]
      simp only [h0s, mul_zero, sub_zero, hjs]
      rw [Finset.sum_eq_single i]
      · simp; rfl
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hd0 : chartJet φ (splitChart.symm (t, x)) 0 = 4 * (r₀ - 2 * t) := hd_eq 0
  have hd_succ (i : Fin 3) : chartJet φ (splitChart.symm (t, x)) i.succ = 2 * x i := hd_eq i.succ
  refine ⟨by rw [hd0]; positivity, ?_⟩
  let dφ : Fin 4 → ℝ := fun a => chartJet φ (splitChart.symm (t, x)) a
  have hd_sq : ∑ a : Fin 4, (dφ a) ^ 2 = 20 * (r₀ - 2 * t) ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [dφ, hd0, hd_succ]
    have h1 : ∑ i : Fin 3, (2 * x i) ^ 2 = 4 * ∑ i : Fin 3, (x i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hx_sq]; ring
  have hmink : Matrix.toBilin' minkowskiMat dφ dφ = -12 * (r₀ - 2 * t) ^ 2 := by
    have h1 : ∑ i : Fin 3, ∑ j : Fin 3,
        (if i.succ = j.succ then (1 : ℝ) else 0) * (2 * x i) * (2 * x j) =
        4 * ∑ i : Fin 3, (x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [Fin.succ_inj, Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    
    have hmink_eq : Matrix.toBilin' minkowskiMat dφ dφ =
        -(4 * (r₀ - 2 * t)) ^ 2 +
          ∑ i : Fin 3, ∑ j : Fin 3, (if i.succ = j.succ then (1 : ℝ) else 0) * (2 * x i) * (2 * x j) := by
      rw [Matrix.toBilin'_apply, Fin.sum_univ_succ]
      have hrow0 : ∑ b : Fin 4, minkowskiMat 0 b * dφ 0 * dφ b = -(4 * (r₀ - 2 * t)) ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp [minkowskiMat, dφ, hd0, (Fin.succ_ne_zero _).symm]
        ring
      have hrow (i : Fin 3) : ∑ b : Fin 4, minkowskiMat i.succ b * dφ i.succ * dφ b =
          ∑ j : Fin 3, (if i.succ = j.succ then (1 : ℝ) else 0) * (2 * x i) * (2 * x j) := by
        rw [Fin.sum_univ_succ]
        simp only [minkowskiMat, Matrix.diagonal_apply, Fin.succ_ne_zero, ↓reduceIte, zero_mul,
          zero_add, Fin.cons_succ, dφ, hd_succ]
      have hcomm : ∑ j : Fin 4, dφ 0 * minkowskiMat 0 j * dφ j + ∑ i : Fin 3, ∑ j : Fin 4, dφ i.succ * minkowskiMat i.succ j * dφ j =
          ∑ b : Fin 4, minkowskiMat 0 b * dφ 0 * dφ b + ∑ i : Fin 3, ∑ b : Fin 4, minkowskiMat i.succ b * dφ i.succ * dφ b := by
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hcomm, hrow0, Finset.sum_congr rfl fun i _ => hrow i]
    rw [hmink_eq, h1, hx_sq]; ring
  have hdiff : |Matrix.toBilin' A dφ dφ - Matrix.toBilin' minkowskiMat dφ dφ| ≤
      (1 / 64 : ℝ) * (∑ a : Fin 4, |dφ a|) ^ 2 := by
    have heq : Matrix.toBilin' A dφ dφ - Matrix.toBilin' minkowskiMat dφ dφ =
        ∑ a : Fin 4, ∑ b : Fin 4, (A a b - minkowskiMat a b) * dφ a * dφ b := by
      simp only [Matrix.toBilin'_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [heq]
    calc _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(A a b - minkowskiMat a b) * dφ a * dφ b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, (1 / 64 : ℝ) * |dφ a| * |dφ b| :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hclose a b) (abs_nonneg _)) (abs_nonneg _)
      _ = (1 / 64 : ℝ) * (∑ a : Fin 4, |dφ a|) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  have hcs : (∑ a : Fin 4, |dφ a|) ^ 2 ≤ 4 * ∑ a : Fin 4, (dφ a) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun a => |dφ a|)
    simpa [Finset.card_univ, Fintype.card_fin, sq_abs] using h
  have hbd : Matrix.toBilin' A dφ dφ ≤ Matrix.toBilin' minkowskiMat dφ dφ + (1 / 64 : ℝ) * (4 * (20 * (r₀ - 2 * t) ^ 2)) := by
    have h1 := (le_abs_self _).trans hdiff
    have h2 : (1 / 64 : ℝ) * (∑ a : Fin 4, |dφ a|) ^ 2 ≤ (1 / 64 : ℝ) * (4 * ∑ a : Fin 4, (dφ a) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by norm_num)
    rw [hd_sq] at h2
    linarith
  rw [hmink] at hbd
  nlinarith [sq_pos_of_pos hs_pos]

/-- Homogenous linear scalar wave uniqueness on a Euclidean cone around `0`. -/
theorem linear_wave_zero_on_cone
    {U : Set Vec4} (oU : IsOpen U) {r₀ T R : ℝ}
    (hT0 : 0 ≤ T) (hTr : T < r₀ / 2) (hRr : r₀ < R)
    {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {v : Vec4 → ℝ}
    (hbig : ∀ t ∈ Icc 0 T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → splitChart.symm (t, x) ∈ U)
    (hA_sm : ∀ a b, ContDiffOn ℝ 1 (fun y => A y a b) U)
    (hA_sym : ∀ y ∈ U, (A y).IsSymm)
    (hA_close : ∀ y ∈ U, ∀ a b : Fin 4, |A y a b - minkowskiMat a b| ≤ 1 / 64)
    (hv_sm : ContDiffOn ℝ 2 v U)
    (hwave : ∀ y ∈ U, ∑ a : Fin 4, ∑ b : Fin 4, A y a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) y a = 0)
    (hinit : ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) ≤ r₀ ^ 2 →
      v (splitChart.symm (0, x)) = 0 ∧ chartJet v (splitChart.symm (0, x)) 0 = 0) :
    ∀ t ∈ Icc 0 T, ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) < (r₀ - 2 * t) ^ 2 →
      v (splitChart.symm (t, x)) = 0 := by
  have hR : 0 < R := by linarith
  let φ : Vec4 → ℝ := fun y => (∑ i : Fin 3, (y i.succ) ^ 2) - (r₀ - 2 * y 0) ^ 2
  have hφ_sm : ContDiffOn ℝ 1 φ U :=
    ((ContDiff.sum fun i _ => ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff).pow 2).sub
      ((contDiff_const.sub (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff)).pow 2)).contDiffOn
  have hA_time : ∀ y ∈ U, A y 0 0 < 0 := fun y hy => by
    have h := (abs_le.1 (hA_close y hy 0 0)).2
    simp [minkowskiMat] at h; linarith
  have hA_space : ∀ y ∈ U, ∀ u : Fin 3 → ℝ, u ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3, A y i.succ j.succ * u i * u j := by
    intro y hy u hu
    have hsum : |∑ i : Fin 3, ∑ j : Fin 3, (A y i.succ j.succ - minkowskiMat i.succ j.succ) * u i * u j| ≤
        (1 / 64 : ℝ) * (∑ i : Fin 3, |u i|) ^ 2 := by
      calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (1 / 64 : ℝ) * |u i| * |u j| :=
            ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)).trans
              (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hA_close y hy i.succ j.succ) (abs_nonneg _)) (abs_nonneg _))
        _ = (1 / 64 : ℝ) * (∑ i : Fin 3, |u i|) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun i => |u i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
    have hmink : ∑ i : Fin 3, ∑ j : Fin 3, minkowskiMat i.succ j.succ * u i * u j =
        ∑ i : Fin 3, (u i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [minkowskiMat, pow_two]
      · intro j _ hji; simp [minkowskiMat, Fin.succ_inj, Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hsub : ∑ i : Fin 3, ∑ j : Fin 3, A y i.succ j.succ * u i * u j =
        ∑ i : Fin 3, ∑ j : Fin 3, minkowskiMat i.succ j.succ * u i * u j +
        ∑ i : Fin 3, ∑ j : Fin 3, (A y i.succ j.succ - minkowskiMat i.succ j.succ) * u i * u j := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hpos_u : 0 < ∑ i : Fin 3, (u i) ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      exact Finset.sum_pos' (fun j _ => sq_nonneg (u j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    rw [hsub, hmink]
    have hcs' : (1 / 64 : ℝ) * (∑ i : Fin 3, |u i|) ^ 2 ≤ (1 / 64 : ℝ) * (3 * ∑ i : Fin 3, (u i) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by norm_num)
    linarith [neg_le_of_abs_le hsum, hcs']
  let w : Vec4 → EuclideanSpace ℝ (Fin 1) := fun y => WithLp.toLp 2 (fun _ => v y)
  have hw_sm : ContDiffOn ℝ 2 w U :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)).contDiff.comp_contDiffOn hv_sm
  have hres := wave_zero_on_sublevel oU hT0 hR le_rfl hbig
    (fun t ht x _ ⟨j, hj⟩ => by
      have hle : R ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 := by
        have := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
        rwa [← sq_abs, hj] at this
      have h1 : (r₀ - 2 * t) ^ 2 ≤ r₀ ^ 2 := by nlinarith [ht.1, ht.2, hTr, hT0]
      have h2 : r₀ ^ 2 < R ^ 2 := by nlinarith [hT0, hTr, hRr]
      change 0 < (∑ i : Fin 3, (x i) ^ 2) - (r₀ - 2 * t) ^ 2
      linarith)
    hA_sm hA_sym hA_time hA_space hφ_sm
    (fun t ht x hx h0 => (cone_spacelike_of_close (hA_close _ (hbig t ht x hx)) (by rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time, splitChart.apply_symm_apply]; linarith [ht.2, hTr]) h0).1)
    (fun t ht x hx h0 => (cone_spacelike_of_close (hA_close _ (hbig t ht x hx)) (by rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time, splitChart.apply_symm_apply]; linarith [ht.2, hTr]) h0).2)
    hw_sm
    (fun t ht x hx _ k => by
      have h0 : k = 0 := Subsingleton.elim _ _
      subst h0
      have hv := hwave (splitChart.symm (t, x)) (hbig t ht x hx)
      change |∑ a : Fin 4, ∑ b : Fin 4, A (splitChart.symm (t, x)) a b *
        chartJet ((fun _pd_y => chartJet v _pd_y b)) (splitChart.symm (t, x)) a| ≤ _
      rw [hv, abs_zero]; exact mul_nonneg le_rfl (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    (fun x _ hφ => by
      have hsq : ∑ i : Fin 3, (x i) ^ 2 ≤ r₀ ^ 2 := by
        change (∑ i : Fin 3, (x i) ^ 2) - (r₀ - 2 * 0) ^ 2 ≤ 0 at hφ; linarith
      obtain ⟨h0, hd0⟩ := hinit x hsq
      refine ⟨by ext k; exact h0, fun k => by exact hd0⟩)
  intro t ht x hlt
  have hxin : ∀ j : Fin 3, x j ∈ Icc (-R) R := fun j => by
    have h1 : (x j) ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    have h2 : (r₀ - 2 * t) ^ 2 ≤ r₀ ^ 2 := by nlinarith [ht.1, ht.2, hTr, hT0]
    have h3 : (x j) ^ 2 < R ^ 2 := by nlinarith
    exact abs_le.1 (by nlinarith [sq_abs (x j), abs_nonneg (x j), hR])
  have := hres t ht x hxin (by change (∑ i : Fin 3, (x i) ^ 2) - (r₀ - 2 * t) ^ 2 < 0; linarith)
  exact congrFun (congrArg WithLp.ofLp this) 0

/-- Uniqueness for a linear scalar wave equation `∑ A^{ab} ∂_a ∂_b v = ∑ B^a ∂_a v`
on any strictly spacelike sublevel slab `{t ∈ [t₀, T], φ ≤ 0}`. -/
theorem linear_wave_zero_on_sublevel
    {U : Set Vec4} (oU : IsOpen U)
    {t₀ T R : ℝ} (ht₀T : t₀ ≤ T) (hR : 0 < R)
    {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {φ v : Vec4 → ℝ}
    (hbig : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → splitChart.symm (t, x) ∈ U)
    (hlat : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      (∃ j : Fin 3, |x j| = R) → 0 < φ (splitChart.symm (t, x)))
    (hA_sm : ∀ a b, ContDiffOn ℝ 1 (fun y => A y a b) U)
    (hA_sym : ∀ y ∈ U, (A y).IsSymm)
    (hA_time : ∀ y ∈ U, A y 0 0 < 0)
    (hA_space : ∀ y ∈ U, ∀ u : Fin 3 → ℝ, u ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3, A y i.succ j.succ * u i * u j)
    (hB_cont : ∀ a, ContinuousOn (fun y => B y a) U)
    (hφ_sm : ContDiffOn ℝ 1 φ U)
    (hφ_d0 : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (splitChart.symm (t, x)) = 0 → 0 < chartJet φ (splitChart.symm (t, x)) 0)
    (hφ_neg : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (splitChart.symm (t, x)) = 0 →
      Matrix.toBilin' (A (splitChart.symm (t, x))) (fun a => chartJet φ (splitChart.symm (t, x)) a)
        (fun a => chartJet φ (splitChart.symm (t, x)) a) < 0)
    (hv_sm : ContDiffOn ℝ 2 v U)
    (hwave : ∀ y ∈ U, ∑ a : Fin 4, ∑ b : Fin 4, A y a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) y a =
      ∑ a : Fin 4, B y a * chartJet v y a)
    (hinit : ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → φ (splitChart.symm (t₀, x)) ≤ 0 →
      v (splitChart.symm (t₀, x)) = 0 ∧ chartJet v (splitChart.symm (t₀, x)) 0 = 0) :
    ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (splitChart.symm (t, x)) < 0 → v (splitChart.symm (t, x)) = 0 := by
  let box3 : Set Vec3 := {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R}
  let big : Set Vec4 := (fun p : ℝ × Vec3 => splitChart.symm (p.1, p.2)) '' (Icc t₀ T ×ˢ box3)
  have hbox3_cpt : IsCompact box3 := by
    have heq : box3 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ''
        (Set.univ.pi fun _ : Fin 3 => Icc (-R) R) := by
      ext x; constructor
      · intro hx; exact ⟨x.ofLp, fun j _ => hx j, rfl⟩
      · rintro ⟨u, hu, rfl⟩ j; exact hu j (mem_univ j)
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous
  have hbig_cpt : IsCompact big := (isCompact_Icc.prod hbox3_cpt).image splitChart.symm.continuous
  have hbigU : big ⊆ U := by rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩; exact hbig t ht x hx
  have hne : big.Nonempty := ⟨splitChart.symm (t₀, 0), ⟨(t₀, 0), ⟨⟨le_rfl, ht₀T⟩, fun _ => by change -R ≤ 0 ∧ 0 ≤ R; constructor <;> linarith⟩, rfl⟩⟩
  have hbd (a : Fin 4) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ big, |B y a| ≤ M := by
    obtain ⟨y₀, _, hmax⟩ := hbig_cpt.exists_isMaxOn hne ((hB_cont a).mono hbigU).abs
    exact ⟨max 0 |B y₀ a|, le_max_left _ _, fun y hy => (hmax hy).trans (le_max_right _ _)⟩
  choose Ma hMa0 hMa using hbd
  let M : ℝ := ∑ a : Fin 4, Ma a
  let w : Vec4 → EuclideanSpace ℝ (Fin 1) := fun y => WithLp.toLp 2 (fun _ => v y)
  have hw_sm : ContDiffOn ℝ 2 w U :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)).contDiff.comp_contDiffOn hv_sm
  have hres := wave_zero_on_sublevel oU ht₀T hR (Finset.sum_nonneg fun a _ => hMa0 a)
    hbig hlat hA_sm hA_sym hA_time hA_space hφ_sm hφ_d0 hφ_neg hw_sm
    (fun t ht x hx _ k => by
      have hk : k = 0 := Subsingleton.elim _ _; subst hk
      have hybig : splitChart.symm (t, x) ∈ big := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
      change |∑ a : Fin 4, ∑ b : Fin 4, A (splitChart.symm (t, x)) a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) (splitChart.symm (t, x)) a| ≤ _
      rw [hwave (splitChart.symm (t, x)) (hbig t ht x hx)]
      calc |∑ a : Fin 4, B (splitChart.symm (t, x)) a * chartJet v (splitChart.symm (t, x)) a|
          ≤ ∑ a : Fin 4, |B (splitChart.symm (t, x)) a| * |chartJet v (splitChart.symm (t, x)) a| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ => (abs_mul _ _).le)
        _ ≤ ∑ a : Fin 4, M * |chartJet v (splitChart.symm (t, x)) a| :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
              ((hMa a _ hybig).trans (Finset.single_le_sum (fun b _ => hMa0 b) (Finset.mem_univ a)))
              (abs_nonneg _)
        _ = M * ∑ a : Fin 4, |chartJet v (splitChart.symm (t, x)) a| := (Finset.mul_sum _ _ _).symm
        _ ≤ M * ∑ l : Fin 1, (|w (splitChart.symm (t, x)) l| + ∑ a : Fin 4, |chartJet (fun y => w y l) (splitChart.symm (t, x)) a|) := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun a _ => hMa0 a)
            simp [w, abs_nonneg])
    (fun x hx hφ => ⟨by ext k; exact (hinit x hx hφ).1, fun k => (hinit x hx hφ).2⟩)
  intro t ht x hx hlt
  exact congrFun (congrArg WithLp.ofLp (hres t ht x hx hlt)) 0

private theorem norm_l1_le_sum_abs {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ≤ ∑ l : Fin m, |v l| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ l : Fin m, |v l|) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have : ∑ l : Fin m, ‖v l‖ ^ 2 = ∑ l : Fin m, |v l| ^ 2 :=
      Finset.sum_congr rfl fun l _ => by simp [Real.norm_eq_abs]
    rw [this]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun l _ => abs_nonneg (v l))
  nlinarith [norm_nonneg v, Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => abs_nonneg (v l)]

private theorem segment_point_hasDerivAt {m : ℕ} (y : Vec4) (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (y, (1 - r) • u₂ + r • u₁)) (0, u₁ - u₂) s := by
  have h1 : HasDerivAt (fun _ : ℝ => y) (0 : Vec4) s := hasDerivAt_const s y
  have h2 : HasDerivAt (fun r : ℝ => (1 - r) • u₂ + r • u₁) (u₁ - u₂) s := by
    have heq : (fun r : ℝ => (1 - r) • u₂ + r • u₁) = fun r => u₂ + r • (u₁ - u₂) := by
      ext r l; simp; ring
    rw [heq]
    simpa using ((hasDerivAt_id s).smul_const (u₁ - u₂)).const_add u₂
  exact h1.prodMk h2

private theorem segment_jet_hasDerivAt {m : ℕ} (y : Vec4)
    (u₁ u₂ : EuclideanSpace ℝ (Fin m))
    (j₁ j₂ : Fin 4 → EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    HasDerivAt (fun r : ℝ =>
      (y, (1 - r) • u₂ + r • u₁, fun a => (1 - r) • j₂ a + r • j₁ a))
      (0, u₁ - u₂, fun a => j₁ a - j₂ a) s := by
  have h1 : HasDerivAt (fun _ : ℝ => y) (0 : Vec4) s := hasDerivAt_const s y
  have h2 : HasDerivAt (fun r : ℝ => (1 - r) • u₂ + r • u₁) (u₁ - u₂) s := by
    have heq : (fun r : ℝ => (1 - r) • u₂ + r • u₁) = fun r => u₂ + r • (u₁ - u₂) := by
      ext r l; simp; ring
    rw [heq]
    simpa using ((hasDerivAt_id s).smul_const (u₁ - u₂)).const_add u₂
  have h3 : HasDerivAt (fun r : ℝ => fun a : Fin 4 => (1 - r) • j₂ a + r • j₁ a)
      (fun a : Fin 4 => j₁ a - j₂ a) s := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hp := hasFDerivAt_pi.2 fun a : Fin 4 => by
      have ha : HasDerivAt (fun r : ℝ => (1 - r) • j₂ a + r • j₁ a) (j₁ a - j₂ a) s := by
        have heq : (fun r : ℝ => (1 - r) • j₂ a + r • j₁ a) = fun r => j₂ a + r • (j₁ a - j₂ a) := by
          ext r l; simp; ring
        rw [heq]
        simpa using ((hasDerivAt_id s).smul_const (j₁ a - j₂ a)).const_add (j₂ a)
      exact ha.hasFDerivAt
    convert hp using 1
    ext a l; simp
  exact h1.prodMk (h2.prodMk h3)

private theorem second_partial_sub_eq {m : ℕ} {U : Set Vec4} (oU : IsOpen U)
    {u₁ u₂ : Vec4 → EuclideanSpace ℝ (Fin m)} (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    {y : Vec4} (hy : y ∈ U) (k : Fin m) (a b : Fin 4) :
    chartJet ((fun _pd_y => chartJet (fun z => (u₁ z - u₂ z) k) _pd_y b)) y a =
      chartJet ((fun _pd_y => chartJet (fun z => u₁ z k) _pd_y b)) y a -
      chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a := by
  have hd_sub (u : Vec4 → EuclideanSpace ℝ (Fin m)) (hu : ContDiffOn ℝ 2 u U) :
      ContDiffAt ℝ 1 ((fun _pd_y => chartJet (fun z => u z k) _pd_y b)) y :=
    ((chartJet_contDiffOn oU
      (show ContDiffOn ℝ (1 + 1) _ U by
        norm_num; exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu)
      b).contDiffAt (oU.mem_nhds hy))
  have heq_d1 : (fun _pd_y => chartJet (fun z => (u₁ z - u₂ z) k) _pd_y b) =ᶠ[𝓝 y]
      fun z => chartJet (fun s => u₁ s k) z b - chartJet (fun s => u₂ s k) z b := by
    filter_upwards [oU.mem_nhds hy] with z hz
    have d1 : DifferentiableAt ℝ (fun s => u₁ s k) z :=
      (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu₁).contDiffAt
        (oU.mem_nhds hz)).of_le (by norm_num) |>.differentiableAt one_ne_zero
    have d2 : DifferentiableAt ℝ (fun s => u₂ s k) z :=
      (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu₂).contDiffAt
        (oU.mem_nhds hz)).of_le (by norm_num) |>.differentiableAt one_ne_zero
    change fderiv ℝ ((fun s => u₁ s k) - fun s => u₂ s k) z (EuclideanSpace.single b 1) = _
    rw [fderiv_sub d1 d2]; rfl
  have hfe : fderiv ℝ ((fun _pd_y => chartJet (fun z => (u₁ z - u₂ z) k) _pd_y b)) y =
      fderiv ℝ ((fun _pd_y => chartJet (fun s => u₁ s k) _pd_y b)) y - fderiv ℝ ((fun _pd_y => chartJet (fun s => u₂ s k) _pd_y b)) y := by
    rw [heq_d1.fderiv_eq]
    exact fderiv_sub ((hd_sub u₁ hu₁).differentiableAt one_ne_zero)
      ((hd_sub u₂ hu₂).differentiableAt one_ne_zero)
  change fderiv ℝ ((fun _pd_y => chartJet (fun z => (u₁ z - u₂ z) k) _pd_y b)) y (EuclideanSpace.single a 1) = _
  rw [hfe]; rfl

private theorem isCompact_box3 (R : ℝ) :
    IsCompact {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R} := by
  have heq : {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R} =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' (Set.univ.pi fun _ : Fin 3 => Icc (-R) R) := by
    ext x; constructor
    · intro hx; exact ⟨x.ofLp, fun j _ => hx j, rfl⟩
    · rintro ⟨v, hv, rfl⟩ j; exact hv j (mem_univ j)
  rw [heq]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous

private theorem exists_bound_fderiv_A {m : ℕ}
    {W : Set (Vec4 × EuclideanSpace ℝ (Fin m))} (oW : IsOpen W)
    {segSet : Set (Vec4 × EuclideanSpace ℝ (Fin m))} (hcpt : IsCompact segSet) (hsub : segSet ⊆ W)
    {A : Analysis.HyperbolicPDE.Quasilinear.Principal m}
    (hA_reg : ∀ a b, ContDiffOn ℝ 1 (fun z => A z a b) W) :
    ∃ LA : ℝ, 0 ≤ LA ∧ ∀ a b : Fin 4, ∀ z ∈ segSet, ‖fderiv ℝ (fun q => A q a b) z‖ ≤ LA := by
  by_cases hne : segSet.Nonempty
  · have h1 (a b : Fin 4) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ segSet, ‖fderiv ℝ (fun q => A q a b) z‖ ≤ B := by
      have hc := ((hA_reg a b).fderiv_of_isOpen (m := 0) oW (by norm_num)).continuousOn.mono hsub |>.norm
      obtain ⟨z₀, _, hmax⟩ := hcpt.exists_isMaxOn hne hc
      exact ⟨max 0 ‖fderiv ℝ (fun q => A q a b) z₀‖, le_max_left _ _,
        fun z hz => (hmax hz).trans (le_max_right _ _)⟩
    choose B hB0 hB using h1
    exact ⟨∑ p : Fin 4 × Fin 4, B p.1 p.2, Finset.sum_nonneg fun p _ => hB0 p.1 p.2,
      fun a b z hz => (hB a b z hz).trans
        (Finset.single_le_sum (fun p _ => hB0 p.1 p.2) (Finset.mem_univ (a, b)))⟩
  · exact ⟨0, le_rfl, fun _ _ z hz => (hne ⟨z, hz⟩).elim⟩

private theorem exists_bound_fderiv_F {m : ℕ}
    {W : Set (Vec4 × EuclideanSpace ℝ (Fin m))} (oW : IsOpen W)
    {segJet : Set (Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m)))}
    (hcpt : IsCompact segJet) (hsub : segJet ⊆ {q | (q.1, q.2.1) ∈ W})
    {F : Analysis.HyperbolicPDE.Quasilinear.Source m}
    (hF_reg : ContDiffOn ℝ 1 F {q | (q.1, q.2.1) ∈ W}) :
    ∃ LF : ℝ, 0 ≤ LF ∧ ∀ q ∈ segJet, ‖fderiv ℝ F q‖ ≤ LF := by
  by_cases hne : segJet.Nonempty
  · have hoF : IsOpen {q : Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m)) | (q.1, q.2.1) ∈ W} :=
      oW.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hc := (hF_reg.fderiv_of_isOpen (m := 0) hoF (by norm_num)).continuousOn.mono hsub |>.norm
    obtain ⟨q₀, _, hmax⟩ := hcpt.exists_isMaxOn hne hc
    exact ⟨max 0 ‖fderiv ℝ F q₀‖, le_max_left _ _, fun q hq => (hmax hq).trans (le_max_right _ _)⟩
  · exact ⟨0, le_rfl, fun q hq => (hne ⟨q, hq⟩).elim⟩

private theorem exists_bound_d2_u2 {m : ℕ} {U D : Set Vec4} (oU : IsOpen U)
    (hcpt : IsCompact D) (hsub : D ⊆ U)
    {u₂ : Vec4 → EuclideanSpace ℝ (Fin m)} (hu₂ : ContDiffOn ℝ 2 u₂ U) :
    ∃ H2 : ℝ, 0 ≤ H2 ∧ ∀ y ∈ D, ∀ k : Fin m, ∀ a b : Fin 4,
      |chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a| ≤ H2 := by
  by_cases hne : D.Nonempty
  · have h1 (p : Fin m × Fin 4 × Fin 4) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ D,
        |chartJet ((fun _pd_y => chartJet (fun z => u₂ z p.1) _pd_y p.2.2)) y p.2.1| ≤ B := by
      have hcomp : ContDiffOn ℝ 2 (fun z => u₂ z p.1) U :=
        (EuclideanSpace.proj p.1 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu₂
      have hd1 := chartJet_contDiffOn oU (show ContDiffOn ℝ (1 + 1) _ U by norm_num; exact hcomp) p.2.2
      have hd2 := (chartJet_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hd1) p.2.1).continuousOn.mono
        hsub |>.abs
      obtain ⟨y₀, _, hmax⟩ := hcpt.exists_isMaxOn hne hd2
      exact ⟨max 0 |chartJet ((fun _pd_y => chartJet (fun z => u₂ z p.1) _pd_y p.2.2)) y₀ p.2.1|,
        le_max_left _ _, fun y hy => (hmax hy).trans (le_max_right _ _)⟩
    choose B hB0 hB using h1
    exact ⟨∑ p : Fin m × Fin 4 × Fin 4, B p, Finset.sum_nonneg fun p _ => hB0 p,
      fun y hy k a b => (hB (k, a, b) y hy).trans
        (Finset.single_le_sum (fun p _ => hB0 p) (Finset.mem_univ (k, a, b)))⟩
  · exact ⟨0, le_rfl, fun y hy => (hne ⟨y, hy⟩).elim⟩

private theorem lip_A_on_segment {m : ℕ}
    {W : Set (Vec4 × EuclideanSpace ℝ (Fin m))} (oW : IsOpen W)
    {A : Analysis.HyperbolicPDE.Quasilinear.Principal m}
    (hA_reg : ∀ a b, ContDiffOn ℝ 1 (fun z => A z a b) W)
    {y : Vec4} {v₁ v₂ : EuclideanSpace ℝ (Fin m)} {LA : ℝ}
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, (y, (1 - s) • v₂ + s • v₁) ∈ W)
    (hLA : ∀ a b : Fin 4, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun q => A q a b) (y, (1 - s) • v₂ + s • v₁)‖ ≤ LA)
    (a b : Fin 4) :
    |A (y, v₁) a b - A (y, v₂) a b| ≤ LA * ‖v₁ - v₂‖ := by
  let g (s : ℝ) := A (y, (1 - s) • v₂ + s • v₁) a b
  have hg_d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (fderiv ℝ (fun q => A q a b) (y, (1 - s) • v₂ + s • v₁) (0, v₁ - v₂)) s := by
    have hd := ((hA_reg a b).contDiffAt (oW.mem_nhds (hseg s hs))).differentiableAt one_ne_zero
    exact hd.hasFDerivAt.comp_hasDerivAt s (segment_point_hasDerivAt y v₁ v₂ s)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (s := Icc (0 : ℝ) 1) (x := 0) (y := 1) (C := LA * ‖v₁ - v₂‖)
    (fun s hs => (hg_d s hs).hasDerivWithinAt)
    (fun s hs => by
      have h1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fun q => A q a b) (y, (1 - s) • v₂ + s • v₁)) (0, v₁ - v₂)
      have h3 : ‖((0 : Vec4), v₁ - v₂)‖ = ‖v₁ - v₂‖ := by simp [Prod.norm_def]
      exact h1.trans (by rw [h3]; exact mul_le_mul_of_nonneg_right (hLA a b s hs) (norm_nonneg _)))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [g, Real.norm_eq_abs] using hmv

private theorem lip_F_on_segment {m : ℕ}
    {W : Set (Vec4 × EuclideanSpace ℝ (Fin m))} (oW : IsOpen W)
    {F : Analysis.HyperbolicPDE.Quasilinear.Source m}
    (hF_reg : ContDiffOn ℝ 1 F {q | (q.1, q.2.1) ∈ W})
    {y : Vec4} {v₁ v₂ : EuclideanSpace ℝ (Fin m)}
    {j₁ j₂ : Fin 4 → EuclideanSpace ℝ (Fin m)} {LF : ℝ} (hLF0 : 0 ≤ LF)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, (y, (1 - s) • v₂ + s • v₁) ∈ W)
    (hLF : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ F (y, (1 - s) • v₂ + s • v₁, fun a => (1 - s) • j₂ a + s • j₁ a)‖ ≤ LF)
    (k : Fin m) :
    |F (y, v₁, j₁) k - F (y, v₂, j₂) k| ≤
      LF * (‖v₁ - v₂‖ + ∑ a : Fin 4, ‖j₁ a - j₂ a‖) := by
  let dq : Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m)) :=
    (0, v₁ - v₂, fun a => j₁ a - j₂ a)
  let g (s : ℝ) := F (y, (1 - s) • v₂ + s • v₁, fun a => (1 - s) • j₂ a + s • j₁ a)
  have hoF : IsOpen {q : Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m)) | (q.1, q.2.1) ∈ W} :=
    oW.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hg_d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (fderiv ℝ F (y, (1 - s) • v₂ + s • v₁,
        fun a => (1 - s) • j₂ a + s • j₁ a) dq) s := by
    have hd := (hF_reg.contDiffAt (hoF.mem_nhds
      (show (y, (1 - s) • v₂ + s • v₁, fun a => (1 - s) • j₂ a + s • j₁ a) ∈
        {q | (q.1, q.2.1) ∈ W} from hseg s hs))).differentiableAt one_ne_zero
    exact hd.hasFDerivAt.comp_hasDerivAt s (segment_jet_hasDerivAt y v₁ v₂ j₁ j₂ s)
  have hdq_le : ‖dq‖ ≤ ‖v₁ - v₂‖ + ∑ a : Fin 4, ‖j₁ a - j₂ a‖ := by
    have h1 : ‖fun a : Fin 4 => j₁ a - j₂ a‖ ≤ ∑ a : Fin 4, ‖j₁ a - j₂ a‖ :=
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun a =>
        Finset.single_le_sum (f := fun b => ‖j₁ b - j₂ b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    simp only [dq, Prod.norm_def, norm_zero]
    exact max_le (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      (max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        (h1.trans (le_add_of_nonneg_left (norm_nonneg _))))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
    (C := LF * (‖v₁ - v₂‖ + ∑ a : Fin 4, ‖j₁ a - j₂ a‖))
    (fun s hs => (hg_d s hs).hasDerivWithinAt)
    (fun s hs => (ContinuousLinearMap.le_opNorm _ dq).trans
      (mul_le_mul (hLF s hs) hdq_le (norm_nonneg _) hLF0))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hcoord : |F (y, v₁, j₁) k - F (y, v₂, j₂) k| ≤ ‖F (y, v₁, j₁) - F (y, v₂, j₂)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F (y, v₁, j₁) - F (y, v₂, j₂)) k
  have hge : F (y, v₁, j₁) - F (y, v₂, j₂) = g 1 - g 0 := by simp [g]
  exact hcoord.trans (by simpa [hge] using hmv)

private theorem quasilinear_diff_step {m : ℕ}
    {U : Set Vec4} {W : Set (Vec4 × EuclideanSpace ℝ (Fin m))}
    (oU : IsOpen U) (oW : IsOpen W)
    {A : Analysis.HyperbolicPDE.Quasilinear.Principal m}
    {F : Analysis.HyperbolicPDE.Quasilinear.Source m}
    {u₁ u₂ : Vec4 → EuclideanSpace ℝ (Fin m)}
    (hA_reg : ∀ a b, ContDiffOn ℝ 1 (fun z => A z a b) W)
    (hF_reg : ContDiffOn ℝ 1 F {q | (q.1, q.2.1) ∈ W})
    (hu₁_sm : ContDiffOn ℝ 2 u₁ U) (hu₂_sm : ContDiffOn ℝ 2 u₂ U)
    (hu₁_eq : ∀ y ∈ U, Analysis.HyperbolicPDE.Quasilinear.WaveEquation A F u₁ y)
    (hu₂_eq : ∀ y ∈ U, Analysis.HyperbolicPDE.Quasilinear.WaveEquation A F u₂ y)
    {y : Vec4} (hyU : y ∈ U) {LA LF H2 : ℝ} (hLA0 : 0 ≤ LA) (hLF0 : 0 ≤ LF)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, (y, (1 - s) • u₂ y + s • u₁ y) ∈ W)
    (hLA : ∀ a b : Fin 4, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun q => A q a b) (y, (1 - s) • u₂ y + s • u₁ y)‖ ≤ LA)
    (hLF : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ F (y, (1 - s) • u₂ y + s • u₁ y,
        fun a => (1 - s) • Analysis.HyperbolicPDE.Quasilinear.chartJet u₂ y a +
          s • Analysis.HyperbolicPDE.Quasilinear.chartJet u₁ y a)‖ ≤ LF)
    (hH2 : ∀ k : Fin m, ∀ a b : Fin 4,
      |chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a| ≤ H2)
    (k : Fin m) :
    |∑ a : Fin 4, ∑ b : Fin 4, A (y, u₁ y) a b *
        chartJet ((fun _pd_y => chartJet (fun z => (u₁ z - u₂ z) k) _pd_y b)) y a| ≤
      (16 * LA * H2 + LF + 1) *
        ∑ l : Fin m, (|(u₁ y - u₂ y) l| +
          ∑ a : Fin 4, |chartJet (fun z => (u₁ z - u₂ z) l) y a|) := by
  let w : Vec4 → EuclideanSpace ℝ (Fin m) := fun z => u₁ z - u₂ z
  let j1 := Analysis.HyperbolicPDE.Quasilinear.chartJet u₁ y
  let j2 := Analysis.HyperbolicPDE.Quasilinear.chartJet u₂ y
  have hsub_d2 (a b : Fin 4) := second_partial_sub_eq oU hu₁_sm hu₂_sm hyU k a b
  have hdecomp :
      ∑ a : Fin 4, ∑ b : Fin 4, A (y, u₁ y) a b *
          chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y b)) y a =
        (F (y, u₁ y, j1) k - F (y, u₂ y, j2) k) -
        ∑ a : Fin 4, ∑ b : Fin 4, (A (y, u₁ y) a b - A (y, u₂ y) a b) *
          chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a := by
    have h1 := hu₁_eq y hyU k
    have h2 := hu₂_eq y hyU k
    change ∑ a, ∑ b, A (y, u₁ y) a b * chartJet ((fun _pd_y => chartJet (fun z => u₁ z k) _pd_y b)) y a =
      F (y, u₁ y, j1) k at h1
    change ∑ a, ∑ b, A (y, u₂ y) a b * chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a =
      F (y, u₂ y, j2) k at h2
    have hsub_sum : ∑ a : Fin 4, ∑ b : Fin 4, A (y, u₁ y) a b * chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y b)) y a =
        (∑ a : Fin 4, ∑ b : Fin 4, A (y, u₁ y) a b * chartJet ((fun _pd_y => chartJet (fun z => u₁ z k) _pd_y b)) y a) -
        ∑ a : Fin 4, ∑ b : Fin 4, A (y, u₁ y) a b * chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hsub_d2 a b, mul_sub]
    rw [hsub_sum, h1]
    have hdiffA : ∑ a : Fin 4, ∑ b : Fin 4, A (y, u₁ y) a b * chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a -
        ∑ a : Fin 4, ∑ b : Fin 4, A (y, u₂ y) a b * chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a =
        ∑ a : Fin 4, ∑ b : Fin 4, (A (y, u₁ y) a b - A (y, u₂ y) a b) *
          chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    linarith
  have hjet_eq (a : Fin 4) (l : Fin m) : (j1 a - j2 a) l = chartJet (fun z => w z l) y a := by
    have d1 := ((hu₁_sm.contDiffAt (oU.mem_nhds hyU)).of_le (by norm_num)).differentiableAt one_ne_zero
    have d2 := ((hu₂_sm.contDiffAt (oU.mem_nhds hyU)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hproj := (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt (x := w y)
    have hfd := (hproj.comp y (d1.hasFDerivAt.sub d2.hasFDerivAt)).fderiv
    change (fderiv ℝ u₁ y (EuclideanSpace.single a 1) - fderiv ℝ u₂ y (EuclideanSpace.single a 1)) l =
      fderiv ℝ (fun z => (u₁ z - u₂ z) l) y (EuclideanSpace.single a 1)
    rw [show (fun z => (u₁ z - u₂ z) l) =
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∘ (fun z => u₁ z - u₂ z) from rfl, hfd]
    rfl
  let S := ∑ l : Fin m, (|w y l| + ∑ a : Fin 4, |chartJet (fun z => w z l) y a|)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsum_bound : ‖w y‖ + ∑ a : Fin 4, ‖j1 a - j2 a‖ ≤ S := by
    change _ ≤ ∑ l : Fin m, (|w y l| + ∑ a : Fin 4, |chartJet (fun z => w z l) y a|)
    rw [Finset.sum_add_distrib]
    refine add_le_add (norm_l1_le_sum_abs (w y)) ?_
    calc ∑ a : Fin 4, ‖j1 a - j2 a‖
        ≤ ∑ a : Fin 4, ∑ l : Fin m, |(j1 a - j2 a) l| :=
          Finset.sum_le_sum fun a _ => norm_l1_le_sum_abs _
      _ = ∑ l : Fin m, ∑ a : Fin 4, |chartJet (fun z => w z l) y a| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [hjet_eq a l]
  have hw_le_S : ‖w y‖ ≤ S := (norm_l1_le_sum_abs (w y)).trans (Finset.sum_le_sum fun l _ =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hF_lip := lip_F_on_segment oW hF_reg hLF0 hseg hLF k
  have hA_lip (a b : Fin 4) := lip_A_on_segment oW hA_reg hseg hLA a b
  rw [hdecomp]
  calc |(F (y, u₁ y, j1) k - F (y, u₂ y, j2) k) -
          ∑ a : Fin 4, ∑ b : Fin 4, (A (y, u₁ y) a b - A (y, u₂ y) a b) *
            chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a|
      ≤ |F (y, u₁ y, j1) k - F (y, u₂ y, j2) k| +
        ∑ a : Fin 4, ∑ b : Fin 4, |A (y, u₁ y) a b - A (y, u₂ y) a b| *
          |chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a| :=
        (abs_sub _ _).trans (add_le_add le_rfl
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
              (abs_mul _ _).le))))
    _ ≤ LF * S + ∑ _a : Fin 4, ∑ _b : Fin 4, (LA * S) * H2 :=
        add_le_add (hF_lip.trans (mul_le_mul_of_nonneg_left hsum_bound hLF0))
          (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul ((hA_lip a b).trans (mul_le_mul_of_nonneg_left hw_le_S hLA0))
              (hH2 k a b) (abs_nonneg _) (mul_nonneg hLA0 hS_nonneg))
    _ = (16 * LA * H2 + LF) * S := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
    _ ≤ (16 * LA * H2 + LF + 1) * S := mul_le_mul_of_nonneg_right (by linarith) hS_nonneg

/-- Uniqueness for the difference of two smooth solutions of the same quasilinear
wave equation `WaveEquation A F` on any strictly spacelike sublevel slab. -/
theorem quasilinear_wave_eq_on_sublevel {m : ℕ}
    {U : Set Vec4} {W : Set (Vec4 × EuclideanSpace ℝ (Fin m))}
    (oU : IsOpen U) (oW : IsOpen W)
    {t₀ T R : ℝ} (ht₀T : t₀ ≤ T) (hR : 0 < R)
    {A : Analysis.HyperbolicPDE.Quasilinear.Principal m}
    {F : Analysis.HyperbolicPDE.Quasilinear.Source m}
    {φ : Vec4 → ℝ}
    {u₁ u₂ : Vec4 → EuclideanSpace ℝ (Fin m)}
    (hbig : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → splitChart.symm (t, x) ∈ U)
    (hlat : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      (∃ j : Fin 3, |x j| = R) → 0 < φ (splitChart.symm (t, x)))
    (hA_reg : ∀ a b, ContDiffOn ℝ 1 (fun z => A z a b) W)
    (hF_reg : ContDiffOn ℝ 1 F {q | (q.1, q.2.1) ∈ W})
    (hA_sym : ∀ z ∈ W, (A z).IsSymm)
    (hA_time : ∀ z ∈ W, A z 0 0 < 0)
    (hA_space : ∀ z ∈ W, ∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3, A z i.succ j.succ * v i * v j)
    (hu₁_sm : ContDiffOn ℝ 2 u₁ U) (hu₂_sm : ContDiffOn ℝ 2 u₂ U)
    (hu₁_W : ∀ y ∈ U, (y, u₁ y) ∈ W)
    (hu₁_eq : ∀ y ∈ U, Analysis.HyperbolicPDE.Quasilinear.WaveEquation A F u₁ y)
    (hu₂_eq : ∀ y ∈ U, Analysis.HyperbolicPDE.Quasilinear.WaveEquation A F u₂ y)
    (hφ_sm : ContDiffOn ℝ 1 φ U)
    (hφ_d0 : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (splitChart.symm (t, x)) = 0 → 0 < chartJet φ (splitChart.symm (t, x)) 0)
    (hφ_neg : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (splitChart.symm (t, x)) = 0 →
      Matrix.toBilin' (A (splitChart.symm (t, x), u₁ (splitChart.symm (t, x)))) (fun a => chartJet φ (splitChart.symm (t, x)) a)
        (fun a => chartJet φ (splitChart.symm (t, x)) a) < 0)
    (hseg_W : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (splitChart.symm (t, x)) ≤ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
      (splitChart.symm (t, x), (1 - s) • u₂ (splitChart.symm (t, x)) + s • u₁ (splitChart.symm (t, x))) ∈ W)
    (hinit : ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → φ (splitChart.symm (t₀, x)) ≤ 0 →
      u₁ (splitChart.symm (t₀, x)) = u₂ (splitChart.symm (t₀, x)) ∧
        ∀ k : Fin m, chartJet (fun y => u₁ y k - u₂ y k) (splitChart.symm (t₀, x)) 0 = 0) :
    ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (splitChart.symm (t, x)) < 0 → u₁ (splitChart.symm (t, x)) = u₂ (splitChart.symm (t, x)) := by
  let D : Set Vec4 := {y : Vec4 | y 0 ∈ Icc t₀ T ∧ (∀ j : Fin 3, y j.succ ∈ Icc (-R) R) ∧ φ y ≤ 0}
  let big : Set Vec4 := (fun p : ℝ × Vec3 => splitChart.symm (p.1, p.2)) '' (Icc t₀ T ×ˢ {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R})
  have hbig_cpt : IsCompact big := (isCompact_Icc.prod (isCompact_box3 R)).image splitChart.symm.continuous
  have hbigU : big ⊆ U := by rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩; exact hbig t ht x hx
  have hDsub : D ⊆ big := fun y hy => ⟨(y 0, (splitChart y).2), ⟨hy.1, hy.2.1⟩, by dsimp only; rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time y]; exact splitChart.symm_apply_apply y⟩
  have hD_cl : IsClosed D := by
    refine IsSeqClosed.isClosed fun seq y hseq hy => ?_
    obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, htx⟩ := hbig_cpt.isClosed.mem_of_tendsto hy
      (Eventually.of_forall fun n => hDsub (hseq n))
    have hφ_lim : Tendsto (fun n => φ (seq n)) atTop (𝓝 (φ y)) :=
      (hφ_sm.continuousOn.continuousAt (oU.mem_nhds (hbigU ⟨(t, x), ⟨ht, hx⟩, htx⟩))).tendsto.comp hy
    exact ⟨by rwa [← htx], fun j => by have := hx j; rwa [← htx],
      le_of_tendsto hφ_lim (Eventually.of_forall fun n => (hseq n).2.2)⟩
  have hD_cpt : IsCompact D := hbig_cpt.of_isClosed_subset hD_cl hDsub
  let segSet : Set (Vec4 × EuclideanSpace ℝ (Fin m)) :=
    (fun p : Vec4 × ℝ => (p.1, (1 - p.2) • u₂ p.1 + p.2 • u₁ p.1)) '' (D ×ˢ Icc (0 : ℝ) 1)
  have hseg_sub : segSet ⊆ W := by
    rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    have hrec : splitChart.symm (y 0, (splitChart y).2) = y := by
      rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time y]; exact splitChart.symm_apply_apply y
    simpa [hrec] using hseg_W (y 0) hy.1 ((splitChart y).2) hy.2.1 (by rw [hrec]; exact hy.2.2) s hs
  have hseg_cpt : IsCompact segSet :=
    (hD_cpt.prod isCompact_Icc).image_of_continuousOn
      (continuous_fst.continuousOn.prodMk
        ((((continuous_const.sub continuous_snd).continuousOn).smul
          ((hu₂_sm.continuousOn.mono (hDsub.trans hbigU)).comp continuous_fst.continuousOn (fun _ hp => hp.1))).add
          (continuous_snd.continuousOn.smul
            ((hu₁_sm.continuousOn.mono (hDsub.trans hbigU)).comp continuous_fst.continuousOn (fun _ hp => hp.1)))))
  have hj_cont (u : Vec4 → EuclideanSpace ℝ (Fin m)) (hu : ContDiffOn ℝ 2 u U) (a : Fin 4) :
      ContinuousOn (fun y => Analysis.HyperbolicPDE.Quasilinear.chartJet u y a) U :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single a (1 : ℝ))).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen (m := 1) oU (by norm_num))).continuousOn
  let segJet : Set (Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m))) :=
    (fun p : Vec4 × ℝ =>
      (p.1, (1 - p.2) • u₂ p.1 + p.2 • u₁ p.1,
        fun a => (1 - p.2) • Analysis.HyperbolicPDE.Quasilinear.chartJet u₂ p.1 a +
          p.2 • Analysis.HyperbolicPDE.Quasilinear.chartJet u₁ p.1 a)) '' (D ×ˢ Icc (0 : ℝ) 1)
  have hsegJet_cpt : IsCompact segJet :=
    (hD_cpt.prod isCompact_Icc).image_of_continuousOn
      (continuous_fst.continuousOn.prodMk
        (((((continuous_const.sub continuous_snd).continuousOn).smul
            ((hu₂_sm.continuousOn.mono (hDsub.trans hbigU)).comp continuous_fst.continuousOn (fun _ hp => hp.1))).add
            (continuous_snd.continuousOn.smul
              ((hu₁_sm.continuousOn.mono (hDsub.trans hbigU)).comp continuous_fst.continuousOn (fun _ hp => hp.1)))).prodMk
          (continuousOn_pi.2 fun a =>
            (((continuous_const.sub continuous_snd).continuousOn).smul
              (((hj_cont u₂ hu₂_sm a).mono (hDsub.trans hbigU)).comp continuous_fst.continuousOn (fun _ hp => hp.1))).add
              (continuous_snd.continuousOn.smul
                (((hj_cont u₁ hu₁_sm a).mono (hDsub.trans hbigU)).comp continuous_fst.continuousOn (fun _ hp => hp.1))))))
  have hsegJet_dom : segJet ⊆ {q | (q.1, q.2.1) ∈ W} := by
    rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    exact hseg_sub ⟨(y, s), ⟨hy, hs⟩, rfl⟩
  obtain ⟨LA, hLA0, hLA⟩ := exists_bound_fderiv_A oW hseg_cpt hseg_sub hA_reg
  obtain ⟨LF, hLF0, hLF⟩ := exists_bound_fderiv_F oW hsegJet_cpt hsegJet_dom hF_reg
  obtain ⟨H2, hH20, hH2⟩ := exists_bound_d2_u2 oU hD_cpt (hDsub.trans hbigU) hu₂_sm
  have hA1_sm (a b : Fin 4) : ContDiffOn ℝ 1 (fun y => A (y, u₁ y) a b) U :=
    (hA_reg a b).comp (contDiffOn_id.prodMk (hu₁_sm.of_le (by norm_num))) hu₁_W
  have hres := wave_zero_on_sublevel oU ht₀T hR (by positivity : 0 ≤ 16 * LA * H2 + LF + 1)
    hbig hlat hA1_sm
    (fun y hy => hA_sym _ (hu₁_W y hy)) (fun y hy => hA_time _ (hu₁_W y hy))
    (fun y hy => hA_space _ (hu₁_W y hy)) hφ_sm hφ_d0 hφ_neg (hu₁_sm.sub hu₂_sm)
    (fun t ht x hx hφle k =>
      quasilinear_diff_step oU oW hA_reg hF_reg hu₁_sm hu₂_sm hu₁_eq hu₂_eq (hbig t ht x hx)
        hLA0 hLF0 (hseg_W t ht x hx hφle)
        (fun a b s hs => hLA a b _ ⟨(splitChart.symm (t, x), s), ⟨⟨ht, hx, hφle⟩, hs⟩, rfl⟩)
        (fun s hs => hLF _ ⟨(splitChart.symm (t, x), s), ⟨⟨ht, hx, hφle⟩, hs⟩, rfl⟩)
        (hH2 _ ⟨ht, hx, hφle⟩) k)
    (fun x hx hφ => ⟨sub_eq_zero.2 (hinit x hx hφ).1, (hinit x hx hφ).2⟩)
  intro t ht x hx hlt
  exact sub_eq_zero.1 (hres t ht x hx hlt)

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
