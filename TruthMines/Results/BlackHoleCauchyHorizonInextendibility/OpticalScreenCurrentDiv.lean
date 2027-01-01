module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.OpticalScreenCurrentAlgebra

/-!
# Boxed `b_v dv` Screen-Current Divergence, Slice Rademacher IBP & Ray Angular-Momentum Bound

Establishes:
1. Tangential directional-derivative bounds for `mat2Inv (γ_mat2 H i ·)`, `sphDensity4 H i`,
   and `sphEndoQ04 H i`, plus principal boost-endomorphism coercivity;
2. Box-windowed divergence lower bound `sphCurrentU4_boxed_div_lower_bound4` for
   `sphBoxedWeightW4`;
3. Zero-shift (`P = ∂_u`) constant-`v` slice Rademacher integration by parts
   `sph_slice_rademacher_ibp3` against `y`-only Lipschitz test functions; and
4. Euler–Lagrange Koszul ray bound `sph_ray_covW_koszul_bound4` for `sphCovW4` along vertical
   under-graph exit rays (using zero `∂_v Ω_sq` and zero `∂_v b_v` terms).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.StrongCosmicCensorship hiding ContinuousLorentzianMetric4 IsProperC0Extension4

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-- Coordinate unit indicator `e_dir4 μ ν = (1 if ν = μ else 0)` converting `pderiv4 μ` into
`sphDirDeriv4 (e_dir4 μ)`. -/
def e_dir4 (μ : Fin 4) : Fin 4 → ℝ := fun ν => if ν = μ then 1 else 0

lemma pderiv4_eq_sphDirDeriv4 (μ : Fin 4) (f : Vec4 → ℝ) (z : Vec4) :
    pderiv4 μ f z = sphDirDeriv4 (e_dir4 μ) f z := by
  fin_cases μ <;> simp [sphDirDeriv4, e_dir4]

/-- Two-sided density bounds, differentiability, and `v`-tangential (`X 1 = 0`) directional
derivative bounds for `mat2Inv (γ_mat2 H i ·)` and `sphDensity4 H i`. -/
lemma sph_mat2Inv_and_density_dirDeriv4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz_t : z ∈ (collarChart4 H i).target)
    {c_0 c_γ C_H : ℝ}
    (hc0_pos : 0 < c_0) (hc0_le : c_0 ≤ C_H) (hcγ_pos : 0 < c_γ) (hcγ_le : c_γ ≤ C_H)
    (hΩ_lo : c_0 ≤ Ω_chart H i z) (hΩ_hi : Ω_chart H i z ≤ C_H)
    (hγ_b : ∀ v : Fin 2 → ℝ,
      c_γ * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ∧
      ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ≤ C_H * (v 0 ^ 2 + v 1 ^ 2))
    (hdΩ_b : |pderiv4 0 (Ω_chart H i) z| ≤ C_H ∧
      ∀ A : Fin 2, |pderiv4 (angIdx4 A) (Ω_chart H i) z| ≤ C_H)
    (hdγ_b : ∀ A B : Fin 2,
      |pderiv4 0 (fun w => γ_chart H i w A B) z| ≤ C_H ∧
      ∀ E : Fin 2, |pderiv4 (angIdx4 E) (fun w => γ_chart H i w A B) z| ≤ C_H) :
    (2 * c_0 * c_γ ≤ sphDensity4 H i z) ∧
    (sphDensity4 H i z ≤ 4 * C_H ^ 2) ∧
    DifferentiableAt ℝ (sphDensity4 H i) z ∧
    (∀ a b : Fin 2, DifferentiableAt ℝ (fun w => mat2Inv (γ_mat2 H i w) a b) z) ∧
    (∀ (X : Fin 4 → ℝ) {B_X : ℝ}, X 1 = 0 → 0 ≤ B_X → (∀ α : Fin 4, |X α| ≤ B_X) →
      (∀ a b : Fin 2,
        |sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) a b) z| ≤
          (3 * C_H / c_γ ^ 2 + 48 * C_H ^ 3 / c_γ ^ 4) * B_X) ∧
      (|sphDirDeriv4 X (sphDensity4 H i) z| ≤
        (12 * C_H ^ 2 + 24 * C_H ^ 3 / c_γ) * B_X)) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hc0_pos hc0_le
  have hγ_sym : (γ_mat2 H i z).IsSymm := by
    ext A B; simp [γ_mat2, Matrix.transpose_apply, γ_chart_symm H i z B A]
  obtain ⟨_, _, hγ_entry, hdet_lo, hdet_hi, _, _, _, _, _⟩ :=
    mat2Inv_properties hγ_sym hcγ_pos hcγ_le hγ_b
  have hdet_pos : 0 < (γ_mat2 H i z).det := lt_of_lt_of_le (sq_pos_of_pos hcγ_pos) hdet_lo
  have hsq_det_lo : c_γ ≤ Real.sqrt (γ_mat2 H i z).det := by
    rw [← Real.sqrt_sq hcγ_pos.le]; exact Real.sqrt_le_sqrt hdet_lo
  have hsq_det_hi : Real.sqrt (γ_mat2 H i z).det ≤ 2 * C_H := by
    have h4 : (2 * C_H) ^ 2 = 4 * C_H ^ 2 := by ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C_H), h4]
    exact Real.sqrt_le_sqrt hdet_hi
  have hρ_lo : 2 * c_0 * c_γ ≤ sphDensity4 H i z := by
    unfold sphDensity4
    exact mul_le_mul (by linarith only [hΩ_lo]) hsq_det_lo hcγ_pos.le
      (by linarith only [hc0_pos, hΩ_lo])
  have hρ_hi : sphDensity4 H i z ≤ 4 * C_H ^ 2 := by
    unfold sphDensity4
    calc 2 * Ω_chart H i z * Real.sqrt (γ_mat2 H i z).det
        ≤ (2 * C_H) * (2 * C_H) :=
          mul_le_mul (by linarith only [hΩ_hi]) hsq_det_hi (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * C_H ^ 2 := by ring
  have hΩ_d : DifferentiableAt ℝ (Ω_chart H i) z :=
    ((contDiffAt_Ω_chart H i hz_t).of_le hle1).differentiableAt one_ne_zero
  have hγ_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun w => γ_chart H i w a b) z := fun a b =>
    ((contDiffAt_γ_chart H i a b hz_t).of_le hle1).differentiableAt one_ne_zero
  have hdet_fn : (fun w => (γ_mat2 H i w).det) =
      fun w => γ_chart H i w 0 0 * γ_chart H i w 1 1 - γ_chart H i w 0 1 * γ_chart H i w 1 0 := by
    ext w; exact Matrix.det_fin_two (γ_mat2 H i w)
  have hdet_d : DifferentiableAt ℝ (fun w => (γ_mat2 H i w).det) z := by
    rw [hdet_fn]
    exact ((hγ_d 0 0).fun_mul (hγ_d 1 1)).sub ((hγ_d 0 1).fun_mul (hγ_d 1 0))
  have hρ_d : DifferentiableAt ℝ (sphDensity4 H i) z := by
    unfold sphDensity4
    exact (hΩ_d.const_mul 2).fun_mul (hdet_d.sqrt hdet_pos.ne')
  let num_fn : Fin 2 → Fin 2 → Vec4 → ℝ := fun a b w =>
    if a = 0 then (if b = 0 then γ_chart H i w 1 1 else -γ_chart H i w 0 1)
    else (if b = 0 then -γ_chart H i w 1 0 else γ_chart H i w 0 0)
  have hnum_d : ∀ a b : Fin 2, DifferentiableAt ℝ (num_fn a b) z := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp [num_fn]
    · exact hγ_d 1 1
    · exact (hγ_d 0 1).neg
    · exact (hγ_d 1 0).neg
    · exact hγ_d 0 0
  have hmat2Inv_eq : ∀ a b : Fin 2,
      (fun w => mat2Inv (γ_mat2 H i w) a b) = fun w => num_fn a b w / (γ_mat2 H i w).det := by
    intro a b; ext w
    fin_cases a <;> fin_cases b <;> simp [mat2Inv, γ_mat2, num_fn, div_eq_inv_mul]
  have hmat2Inv_d : ∀ a b : Fin 2,
      DifferentiableAt ℝ (fun w => mat2Inv (γ_mat2 H i w) a b) z := by
    intro a b; rw [hmat2Inv_eq a b]; simp only [div_eq_mul_inv]
    exact (hnum_d a b).fun_mul (hdet_d.inv hdet_pos.ne')
  refine ⟨hρ_lo, hρ_hi, hρ_d, hmat2Inv_d, ?_⟩
  intro X B_X hX1 hBX_nn hX_b
  have htang_bound : ∀ {f : Vec4 → ℝ},
      |pderiv4 0 f z| ≤ C_H → |pderiv4 2 f z| ≤ C_H → |pderiv4 3 f z| ≤ C_H →
      |sphDirDeriv4 X f z| ≤ 3 * C_H * B_X := by
    intro f h0 h2 h3
    unfold sphDirDeriv4
    rw [Fin.sum_univ_four, hX1, zero_mul, add_zero]
    have m0 : |X 0 * pderiv4 0 f z| ≤ B_X * C_H := by
      rw [abs_mul]; exact mul_le_mul (hX_b 0) h0 (abs_nonneg _) hBX_nn
    have m2 : |X 2 * pderiv4 2 f z| ≤ B_X * C_H := by
      rw [abs_mul]; exact mul_le_mul (hX_b 2) h2 (abs_nonneg _) hBX_nn
    have m3 : |X 3 * pderiv4 3 f z| ≤ B_X * C_H := by
      rw [abs_mul]; exact mul_le_mul (hX_b 3) h3 (abs_nonneg _) hBX_nn
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [m0, m2, m3]
  have hdΩ_X : |sphDirDeriv4 X (Ω_chart H i) z| ≤ 3 * C_H * B_X :=
    htang_bound hdΩ_b.1 (hdΩ_b.2 0) (hdΩ_b.2 1)
  have hdγ_X : ∀ a b : Fin 2,
      |sphDirDeriv4 X (fun w => γ_chart H i w a b) z| ≤ 3 * C_H * B_X := fun a b =>
    htang_bound (hdγ_b a b).1 ((hdγ_b a b).2 0) ((hdγ_b a b).2 1)
  have hddet_X : |sphDirDeriv4 X (fun w => (γ_mat2 H i w).det) z| ≤ 24 * C_H ^ 2 * B_X := by
    rw [sphDirDeriv4_eq_scc, hdet_fn,
      dirDeriv4_sub X ((hγ_d 0 0).fun_mul (hγ_d 1 1)) ((hγ_d 0 1).fun_mul (hγ_d 1 0)),
      dirDeriv4_mul X (hγ_d 0 0) (hγ_d 1 1),
      dirDeriv4_mul X (hγ_d 0 1) (hγ_d 1 0)]
    simp_rw [← sphDirDeriv4_eq_scc]
    have e00 : |γ_chart H i z 0 0| ≤ 2 * C_H := hγ_entry 0 0
    have e11 : |γ_chart H i z 1 1| ≤ 2 * C_H := hγ_entry 1 1
    have e01 : |γ_chart H i z 0 1| ≤ 2 * C_H := hγ_entry 0 1
    have e10 : |γ_chart H i z 1 0| ≤ 2 * C_H := hγ_entry 1 0
    have t1 : |sphDirDeriv4 X (fun w => γ_chart H i w 0 0) z * γ_chart H i z 1 1| ≤
        6 * C_H ^ 2 * B_X := by
      rw [abs_mul]
      calc _ ≤ (3 * C_H * B_X) * (2 * C_H) :=
            mul_le_mul (hdγ_X 0 0) e11 (abs_nonneg _) (by positivity)
        _ = 6 * C_H ^ 2 * B_X := by ring
    have t2 : |γ_chart H i z 0 0 * sphDirDeriv4 X (fun w => γ_chart H i w 1 1) z| ≤
        6 * C_H ^ 2 * B_X := by
      rw [abs_mul]
      calc _ ≤ (2 * C_H) * (3 * C_H * B_X) :=
            mul_le_mul e00 (hdγ_X 1 1) (abs_nonneg _) (by positivity)
        _ = 6 * C_H ^ 2 * B_X := by ring
    have t3 : |sphDirDeriv4 X (fun w => γ_chart H i w 0 1) z * γ_chart H i z 1 0| ≤
        6 * C_H ^ 2 * B_X := by
      rw [abs_mul]
      calc _ ≤ (3 * C_H * B_X) * (2 * C_H) :=
            mul_le_mul (hdγ_X 0 1) e10 (abs_nonneg _) (by positivity)
        _ = 6 * C_H ^ 2 * B_X := by ring
    have t4 : |γ_chart H i z 0 1 * sphDirDeriv4 X (fun w => γ_chart H i w 1 0) z| ≤
        6 * C_H ^ 2 * B_X := by
      rw [abs_mul]
      calc _ ≤ (2 * C_H) * (3 * C_H * B_X) :=
            mul_le_mul e01 (hdγ_X 1 0) (abs_nonneg _) (by positivity)
        _ = 6 * C_H ^ 2 * B_X := by ring
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    linarith only [t1, t2, t3, t4]
  refine ⟨?_, ?_⟩
  · intro a b
    have hnum_abs : |num_fn a b z| ≤ 2 * C_H := by
      fin_cases a <;> fin_cases b <;> dsimp [num_fn]
      · exact hγ_entry 1 1
      · rw [abs_neg]; exact hγ_entry 0 1
      · rw [abs_neg]; exact hγ_entry 1 0
      · exact hγ_entry 0 0
    have hdnum_X : |sphDirDeriv4 X (num_fn a b) z| ≤ 3 * C_H * B_X := by
      fin_cases a <;> fin_cases b <;> dsimp [num_fn]
      · exact hdγ_X 1 1
      · have hneg : (fun w => -γ_chart H i w 0 1) = fun w => (-1 : ℝ) * γ_chart H i w 0 1 := by
          ext w; ring
        rw [sphDirDeriv4_eq_scc, hneg, dirDeriv4_const_mul X (hγ_d 0 1),
          ← sphDirDeriv4_eq_scc, abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul]
        exact hdγ_X 0 1
      · have hneg : (fun w => -γ_chart H i w 1 0) = fun w => (-1 : ℝ) * γ_chart H i w 1 0 := by
          ext w; ring
        rw [sphDirDeriv4_eq_scc, hneg, dirDeriv4_const_mul X (hγ_d 1 0),
          ← sphDirDeriv4_eq_scc, abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul]
        exact hdγ_X 1 0
      · exact hdγ_X 0 0
    rw [sphDirDeriv4_eq_scc, hmat2Inv_eq a b,
      dirDeriv4_div X (hnum_d a b) hdet_d hdet_pos.ne',
      ← sphDirDeriv4_eq_scc, ← sphDirDeriv4_eq_scc]
    have hsplit : (sphDirDeriv4 X (num_fn a b) z * (γ_mat2 H i z).det -
        num_fn a b z * sphDirDeriv4 X (fun w => (γ_mat2 H i w).det) z) /
          ((γ_mat2 H i z).det) ^ 2 =
        sphDirDeriv4 X (num_fn a b) z / (γ_mat2 H i z).det -
          (num_fn a b z * sphDirDeriv4 X (fun w => (γ_mat2 H i w).det) z) /
            ((γ_mat2 H i z).det) ^ 2 := by
      field_simp [hdet_pos.ne']
    rw [hsplit]
    have p1 : |sphDirDeriv4 X (num_fn a b) z / (γ_mat2 H i z).det| ≤
        (3 * C_H / c_γ ^ 2) * B_X := by
      rw [abs_div, abs_of_pos hdet_pos]
      calc |sphDirDeriv4 X (num_fn a b) z| / (γ_mat2 H i z).det
          ≤ (3 * C_H * B_X) / c_γ ^ 2 :=
            div_le_div₀ (by positivity) hdnum_X (sq_pos_of_pos hcγ_pos) hdet_lo
        _ = (3 * C_H / c_γ ^ 2) * B_X := by ring
    have p2 : |(num_fn a b z * sphDirDeriv4 X (fun w => (γ_mat2 H i w).det) z) /
        ((γ_mat2 H i z).det) ^ 2| ≤ (48 * C_H ^ 3 / c_γ ^ 4) * B_X := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hdet_pos)]
      have hnum_prod : |num_fn a b z| * |sphDirDeriv4 X (fun w => (γ_mat2 H i w).det) z| ≤
          48 * C_H ^ 3 * B_X := by
        calc _ ≤ (2 * C_H) * (24 * C_H ^ 2 * B_X) :=
              mul_le_mul hnum_abs hddet_X (abs_nonneg _) (by positivity)
          _ = 48 * C_H ^ 3 * B_X := by ring
      have hdet_sq_lo : c_γ ^ 4 ≤ ((γ_mat2 H i z).det) ^ 2 := by
        calc c_γ ^ 4 = (c_γ ^ 2) ^ 2 := by ring
          _ ≤ ((γ_mat2 H i z).det) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg c_γ) hdet_lo 2
      calc _ ≤ (48 * C_H ^ 3 * B_X) / c_γ ^ 4 :=
            div_le_div₀ (by positivity) hnum_prod (by positivity) hdet_sq_lo
        _ = (48 * C_H ^ 3 / c_γ ^ 4) * B_X := by ring
    refine (abs_sub _ _).trans ?_
    linarith only [p1, p2]
  · have hρ_fn : sphDensity4 H i =
        fun w => (2 * Ω_chart H i w) * Real.sqrt (γ_mat2 H i w).det := rfl
    rw [sphDirDeriv4_eq_scc, hρ_fn,
      dirDeriv4_mul X (hΩ_d.const_mul 2) (hdet_d.sqrt hdet_pos.ne'),
      dirDeriv4_const_mul X hΩ_d, dirDeriv4_sqrt X hdet_d hdet_pos,
      ← sphDirDeriv4_eq_scc, ← sphDirDeriv4_eq_scc]
    have hΩ_pos : 0 < Ω_chart H i z := lt_of_lt_of_le hc0_pos hΩ_lo
    have p1 : |(2 * sphDirDeriv4 X (Ω_chart H i) z) * Real.sqrt (γ_mat2 H i z).det| ≤
        12 * C_H ^ 2 * B_X := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc 2 * |sphDirDeriv4 X (Ω_chart H i) z| * Real.sqrt (γ_mat2 H i z).det
          ≤ 2 * (3 * C_H * B_X) * (2 * C_H) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdΩ_X zero_le_two) hsq_det_hi
              (Real.sqrt_nonneg _) (by positivity)
        _ = 12 * C_H ^ 2 * B_X := by ring
    have p2 : |(2 * Ω_chart H i z) *
        (sphDirDeriv4 X (fun w => (γ_mat2 H i w).det) z /
          (2 * Real.sqrt (γ_mat2 H i z).det))| ≤ (24 * C_H ^ 3 / c_γ) * B_X := by
      have hsimp : (2 * Ω_chart H i z) *
          (sphDirDeriv4 X (fun w => (γ_mat2 H i w).det) z /
            (2 * Real.sqrt (γ_mat2 H i z).det)) =
          (Ω_chart H i z * sphDirDeriv4 X (fun w => (γ_mat2 H i w).det) z) /
            Real.sqrt (γ_mat2 H i z).det := by
        field_simp [(Real.sqrt_pos.mpr hdet_pos).ne']
      rw [hsimp, abs_div, abs_mul, abs_of_pos hΩ_pos,
        abs_of_pos (Real.sqrt_pos.mpr hdet_pos)]
      have hm : Ω_chart H i z * |sphDirDeriv4 X (fun w => (γ_mat2 H i w).det) z| ≤
          24 * C_H ^ 3 * B_X := by
        calc _ ≤ C_H * (24 * C_H ^ 2 * B_X) :=
              mul_le_mul hΩ_hi hddet_X (abs_nonneg _) hCH_pos.le
          _ = 24 * C_H ^ 3 * B_X := by ring
      calc _ ≤ (24 * C_H ^ 3 * B_X) / c_γ :=
            div_le_div₀ (by positivity) hm hcγ_pos hsq_det_lo
        _ = (24 * C_H ^ 3 / c_γ) * B_X := by ring
    refine (abs_add_le _ _).trans ?_
    linarith only [p1, p2]

/-- Pointwise bounds and `u`/angular partial-derivative bounds for `sphEndoQ04 H i` on a compact
`(u, y)` strip (requiring zero `∂_v Ω_sq` and zero `∂_v b_v` control). -/
lemma sphEndoQ04_bounds_and_pderiv4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {c_0 c_γ C_H : ℝ}
    (hc0_pos : 0 < c_0) (hc0_le : c_0 ≤ C_H) (hcγ_pos : 0 < c_γ) (hcγ_le : c_γ ≤ C_H) :
    ∃ C_Q0 : ℝ, 0 < C_Q0 ∧
      ∀ z ∈ (collarChart4 H i).target, ∀ {M_v : ℝ}, 1 ≤ M_v →
        c_0 ≤ Ω_chart H i z → Ω_chart H i z ≤ C_H →
        (∀ v : Fin 2 → ℝ,
          c_γ * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ∧
          ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * v A * v B ≤ C_H * (v 0 ^ 2 + v 1 ^ 2)) →
        (|pderiv4 0 (Ω_chart H i) z| ≤ C_H ∧
          ∀ A : Fin 2, |pderiv4 (angIdx4 A) (Ω_chart H i) z| ≤ C_H) →
        (∀ A B : Fin 2,
          |pderiv4 0 (fun w => γ_chart H i w A B) z| ≤ C_H ∧
          ∀ E : Fin 2, |pderiv4 (angIdx4 E) (fun w => γ_chart H i w A B) z| ≤ C_H) →
        (∀ A B : Fin 2,
          |χ_chart H i z A B| ≤ M_v ∧
          (∀ E : Fin 2, |pderiv4 (angIdx4 E) (fun w => χ_chart H i w A B) z| ≤ M_v) ∧
          |pderiv4 0 (fun w => χ_chart H i w A B) z| ≤
            C_H * (1 + ∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|)) →
        (sphShearC4 H i z).IsSymm ∧
        0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) ∧
        1 + (∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|) ≤
          C_Q0 * Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) ∧
        (∀ A C : Fin 2,
          DifferentiableAt ℝ (fun w => sphEndoQ04 H i w A C) z ∧
          |sphEndoQ04 H i z A C| ≤ C_Q0 ∧
          |pderiv4 0 (fun w => sphEndoQ04 H i w A C) z| ≤ C_Q0 ∧
          (∀ E : Fin 2,
            |pderiv4 (angIdx4 E) (fun w => sphEndoQ04 H i w A C) z| ≤
              C_Q0 * (1 + M_v / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))))) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hc0_pos hc0_le
  let c_inv : ℝ := 2 * C_H / c_γ ^ 2
  let c_dinv : ℝ := 3 * C_H / c_γ ^ 2 + 48 * C_H ^ 3 / c_γ ^ 4
  let c_C : ℝ := 32 * C_H ^ 2 / c_γ
  let c_sh : ℝ := 1 + 64 * C_H ^ 2 / c_γ
  let K_1 : ℝ := 2 * c_dinv * c_C + 32 * c_dinv * c_inv ^ 2 * c_C ^ 3
  let K_2 : ℝ := 2 * c_inv + 32 * c_inv ^ 3 * c_C ^ 2
  let C_Q0 : ℝ := 1 + c_sh + 2 * c_inv * c_C + (K_1 + K_2 * (C_H * c_sh)) + (K_1 + K_2)
  have hc_inv_nn : 0 ≤ c_inv := by dsimp [c_inv]; positivity
  have hc_dinv_nn : 0 ≤ c_dinv := by dsimp [c_dinv]; positivity
  have hc_C_nn : 0 ≤ c_C := by dsimp [c_C]; positivity
  have hc_sh_nn : 0 ≤ c_sh := by dsimp [c_sh]; positivity
  have hK1_nn : 0 ≤ K_1 := by dsimp [K_1]; positivity
  have hK2_nn : 0 ≤ K_2 := by dsimp [K_2]; positivity
  have hCQ0_pos : 0 < C_Q0 := by dsimp [C_Q0]; positivity
  refine ⟨C_Q0, hCQ0_pos, ?_⟩
  intro z hz_t M_v hMv_ge1 hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b hχ_b
  have hγ_sym : (γ_mat2 H i z).IsSymm := by
    ext A B; simp [γ_mat2, Matrix.transpose_apply, γ_chart_symm H i z B A]
  have hC_sym : (sphShearC4 H i z).IsSymm := by
    ext A B; simp [sphShearC4, Matrix.transpose_apply, χ_chart_symm H i z B A]
  obtain ⟨_, _, _, _, _, _, _, _, hγi_entry, _⟩ :=
    mat2Inv_properties hγ_sym hcγ_pos hcγ_le hγ_b
  obtain ⟨hnormC, _⟩ := mat2NormSq_and_parseval hγ_sym hcγ_pos hcγ_le hγ_b
  obtain ⟨_, _, _, hmat2Inv_d, hmat2Inv_X⟩ :=
    sph_mat2Inv_and_density_dirDeriv4 H i hz_t hc0_pos hc0_le hcγ_pos hcγ_le
      hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b
  let N_fn : Vec4 → ℝ := fun w => mat2NormSq (γ_mat2 H i w) (sphShearC4 H i w)
  let N_z : ℝ := N_fn z
  have hN_nn : 0 ≤ N_z := (sph_mat2Inv_pos_semidef H i hz_t).2.2 (sphShearC4 H i z)
  have h1N_pos : 0 < 1 + N_z := by linarith only [hN_nn]
  have hsq1N_pos : 0 < Real.sqrt (1 + N_z) := Real.sqrt_pos.mpr h1N_pos
  have hsq1N_ge1 : 1 ≤ Real.sqrt (1 + N_z) := Real.one_le_sqrt.mpr (by linarith only [hN_nn])
  let S_χ : ℝ := ∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|
  have hSχ_le : S_χ ≤ (64 * C_H ^ 2 / c_γ) * Real.sqrt (1 + N_z) := by
    have hcs4 : S_χ ^ 2 ≤ 16 * (∑ E : Fin 2, ∑ F : Fin 2, (sphShearC4 H i z E F) ^ 2) := by
      dsimp [S_χ, sphShearC4]
      simp only [Fin.sum_univ_two]
      have s0 := sq_nonneg (|χ_chart H i z 0 0| - |χ_chart H i z 0 1|)
      have s1 := sq_nonneg (|χ_chart H i z 0 0| - |χ_chart H i z 1 0|)
      have s2 := sq_nonneg (|χ_chart H i z 0 0| - |χ_chart H i z 1 1|)
      have s3 := sq_nonneg (|χ_chart H i z 0 1| - |χ_chart H i z 1 0|)
      have s4 := sq_nonneg (|χ_chart H i z 0 1| - |χ_chart H i z 1 1|)
      have s5 := sq_nonneg (|χ_chart H i z 1 0| - |χ_chart H i z 1 1|)
      have q0 := sq_abs (χ_chart H i z 0 0)
      have q1 := sq_abs (χ_chart H i z 0 1)
      have q2 := sq_abs (χ_chart H i z 1 0)
      have q3 := sq_abs (χ_chart H i z 1 1)
      linarith only [s0, s1, s2, s3, s4, s5, q0, q1, q2, q3]
    have hloC := (hnormC (sphShearC4 H i z)).1
    have hC_sum_le : (∑ E : Fin 2, ∑ F : Fin 2, (sphShearC4 H i z E F) ^ 2) ≤
        (16 * C_H ^ 2 / c_γ) ^ 2 * N_z := by
      have hpos_r : 0 < (c_γ / (16 * C_H ^ 2)) ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left hloC (by positivity : 0 ≤ (16 * C_H ^ 2 / c_γ) ^ 2)
      have hcancel : (16 * C_H ^ 2 / c_γ) ^ 2 * ((c_γ / (16 * C_H ^ 2)) ^ 2 *
          (∑ E : Fin 2, ∑ F : Fin 2, (sphShearC4 H i z E F) ^ 2)) =
          ∑ E : Fin 2, ∑ F : Fin 2, (sphShearC4 H i z E F) ^ 2 := by
        field_simp [hcγ_pos.ne', hCH_pos.ne']
      rwa [hcancel] at hm
    have hsq_le : S_χ ^ 2 ≤ ((64 * C_H ^ 2 / c_γ) * Real.sqrt (1 + N_z)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1N_pos.le]
      calc S_χ ^ 2 ≤ 16 * ((16 * C_H ^ 2 / c_γ) ^ 2 * N_z) :=
            hcs4.trans (mul_le_mul_of_nonneg_left hC_sum_le (by norm_num))
        _ = (64 * C_H ^ 2 / c_γ) ^ 2 * N_z := by ring
        _ ≤ (64 * C_H ^ 2 / c_γ) ^ 2 * (1 + N_z) :=
            mul_le_mul_of_nonneg_left (by linarith only []) (by positivity)
    have hS_nn : 0 ≤ S_χ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← Real.sqrt_sq hS_nn, ← Real.sqrt_sq (by positivity : 0 ≤ (64 * C_H ^ 2 / c_γ) * Real.sqrt (1 + N_z))]
    exact Real.sqrt_le_sqrt hsq_le
  have h1Sχ_le : 1 + S_χ ≤ C_Q0 * Real.sqrt (1 + N_z) := by
    have h1 : 1 + S_χ ≤ c_sh * Real.sqrt (1 + N_z) := by
      dsimp [c_sh]; linarith only [hSχ_le, hsq1N_ge1]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hsq1N_pos.le)
    dsimp [C_Q0]; linarith only [hc_inv_nn, hc_C_nn, hK1_nn, hK2_nn,
      show 0 ≤ 2 * c_inv * c_C by positivity,
      show 0 ≤ K_2 * (C_H * c_sh) by positivity]
  have hC_entry_le : ∀ B D : Fin 2, |sphShearC4 H i z B D| ≤ c_C * Real.sqrt (1 + N_z) := by
    intro B D
    have h1 : |χ_chart H i z B D| ≤ S_χ := by
      dsimp [S_χ]
      exact (Finset.single_le_sum (f := fun F : Fin 2 => |χ_chart H i z B F|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ D)).trans
        (Finset.single_le_sum (f := fun E : Fin 2 => ∑ F : Fin 2, |χ_chart H i z E F|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ B))
    dsimp [sphShearC4, c_C]
    rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) * |χ_chart H i z B D| ≤ (1 / 2 : ℝ) * ((64 * C_H ^ 2 / c_γ) * Real.sqrt (1 + N_z)) :=
          mul_le_mul_of_nonneg_left (h1.trans hSχ_le) (by norm_num)
      _ = (32 * C_H ^ 2 / c_γ) * Real.sqrt (1 + N_z) := by ring
  have hC_d : ∀ B D : Fin 2, DifferentiableAt ℝ (fun w => sphShearC4 H i w B D) z := by
    intro B D
    have hχ_d := ((contDiffAt_χ_chart H i hz_t B D).of_le hle1).differentiableAt one_ne_zero
    exact hχ_d.const_mul (1 / 2 : ℝ)
  have hN_d : DifferentiableAt ℝ N_fn z := by
    dsimp [N_fn, mat2NormSq]
    exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
        (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)
  have hden_d : DifferentiableAt ℝ (fun w => Real.sqrt (1 + N_fn w)) z := by
    refine ((differentiableAt_const (1 : ℝ)).fun_add hN_d).sqrt ?_
    change 1 + N_z ≠ 0; exact h1N_pos.ne'
  -- Unified tangential partial-derivative helper for μ ≠ 1
  have hpderiv_Q0_helper : ∀ (μ : Fin 4) {D_C : ℝ},
      μ ≠ 1 → 0 ≤ D_C →
      (∀ B D : Fin 2, |pderiv4 μ (fun w => sphShearC4 H i w B D) z| ≤ D_C) →
      ∀ A C : Fin 2,
        |pderiv4 μ (fun w => sphEndoQ04 H i w A C) z| ≤
          K_1 + K_2 * (D_C / Real.sqrt (1 + N_z)) := by
    intro μ D_C hμ1 hDC_nn hdC_b A C
    let X : Fin 4 → ℝ := e_dir4 μ
    have hX1 : X 1 = 0 := by dsimp [X, e_dir4]; simp [Ne.symm hμ1]
    have hX_b : ∀ α : Fin 4, |X α| ≤ 1 := by
      intro α; dsimp [X, e_dir4]; split_ifs <;> norm_num
    have hdinv_μ : ∀ a b : Fin 2,
        |sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) a b) z| ≤ c_dinv := by
      intro a b
      have h := (hmat2Inv_X X hX1 zero_le_one hX_b).1 a b
      dsimp [c_dinv]; linarith only [h]
    have hdC_X : ∀ B D : Fin 2,
        |sphDirDeriv4 X (fun w => sphShearC4 H i w B D) z| ≤ D_C := by
      intro B D; rw [← pderiv4_eq_sphDirDeriv4]; exact hdC_b B D
    let u_num : Vec4 → ℝ := fun w =>
      -(∑ B : Fin 2, mat2Inv (γ_mat2 H i w) A B * sphShearC4 H i w B C)
    have hu_d : DifferentiableAt ℝ u_num z :=
      (DifferentiableAt.fun_sum fun B _ => (hmat2Inv_d A B).fun_mul (hC_d B C)).neg
    have hu_abs : |u_num z| ≤ 2 * c_inv * c_C * Real.sqrt (1 + N_z) := by
      dsimp [u_num]; rw [abs_neg, Fin.sum_univ_two]
      have m : ∀ B : Fin 2,
          |mat2Inv (γ_mat2 H i z) A B * sphShearC4 H i z B C| ≤
            c_inv * (c_C * Real.sqrt (1 + N_z)) := by
        intro B; rw [abs_mul]
        exact mul_le_mul (hγi_entry A B) (hC_entry_le B C) (abs_nonneg _) hc_inv_nn
      refine (abs_add_le _ _).trans ?_
      have b0 := m 0; have b1 := m 1
      linarith only [b0, b1]
    have hdu_abs : |sphDirDeriv4 X u_num z| ≤
        2 * c_dinv * c_C * Real.sqrt (1 + N_z) + 2 * c_inv * D_C := by
      have hneg_eq : u_num = fun w =>
          (-1 : ℝ) * (∑ B : Fin 2, mat2Inv (γ_mat2 H i w) A B * sphShearC4 H i w B C) := by
        ext w; dsimp [u_num]; ring
      rw [sphDirDeriv4_eq_scc, hneg_eq,
        dirDeriv4_const_mul X (DifferentiableAt.fun_sum fun B _ => (hmat2Inv_d A B).fun_mul (hC_d B C)),
        dirDeriv4_sum X Finset.univ fun B _ => (hmat2Inv_d A B).fun_mul (hC_d B C),
        abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul, Fin.sum_univ_two]
      have m : ∀ B : Fin 2,
          |dirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) A B * sphShearC4 H i w B C) z| ≤
            c_dinv * c_C * Real.sqrt (1 + N_z) + c_inv * D_C := by
        intro B
        rw [dirDeriv4_mul X (hmat2Inv_d A B) (hC_d B C),
          ← sphDirDeriv4_eq_scc, ← sphDirDeriv4_eq_scc]
        have p1 : |sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) A B) z *
            sphShearC4 H i z B C| ≤ c_dinv * c_C * Real.sqrt (1 + N_z) := by
          rw [abs_mul]
          calc _ ≤ c_dinv * (c_C * Real.sqrt (1 + N_z)) :=
                mul_le_mul (hdinv_μ A B) (hC_entry_le B C) (abs_nonneg _) hc_dinv_nn
            _ = c_dinv * c_C * Real.sqrt (1 + N_z) := by ring
        have p2 : |mat2Inv (γ_mat2 H i z) A B *
            sphDirDeriv4 X (fun w => sphShearC4 H i w B C) z| ≤ c_inv * D_C := by
          rw [abs_mul]; exact mul_le_mul (hγi_entry A B) (hdC_X B C) (abs_nonneg _) hc_inv_nn
        refine (abs_add_le _ _).trans ?_
        linarith only [p1, p2]
      refine (abs_add_le _ _).trans ?_
      have b0 := m 0; have b1 := m 1
      linarith only [b0, b1]
    have hdN_abs : |sphDirDeriv4 X N_fn z| ≤
        32 * c_dinv * c_inv * c_C ^ 2 * (1 + N_z) +
          32 * c_inv ^ 2 * c_C * Real.sqrt (1 + N_z) * D_C := by
      have hterm : ∀ a b c d : Fin 2,
          |dirDeriv4 X (fun w =>
              mat2Inv (γ_mat2 H i w) a c * mat2Inv (γ_mat2 H i w) b d *
                sphShearC4 H i w a b * sphShearC4 H i w c d) z| ≤
            2 * c_dinv * c_inv * c_C ^ 2 * (1 + N_z) +
              2 * c_inv ^ 2 * c_C * Real.sqrt (1 + N_z) * D_C := by
        intro a b c d
        rw [dirDeriv4_mul X (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)) (hC_d c d),
          dirDeriv4_mul X ((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)) (hC_d a b),
          dirDeriv4_mul X (hmat2Inv_d a c) (hmat2Inv_d b d)]
        simp_rw [← sphDirDeriv4_eq_scc]
        have hsq_eq : (c_C * Real.sqrt (1 + N_z)) * (c_C * Real.sqrt (1 + N_z)) =
            c_C ^ 2 * (1 + N_z) := by
          calc (c_C * Real.sqrt (1 + N_z)) * (c_C * Real.sqrt (1 + N_z))
              = c_C ^ 2 * (Real.sqrt (1 + N_z) * Real.sqrt (1 + N_z)) := by ring
            _ = c_C ^ 2 * (1 + N_z) := by rw [Real.mul_self_sqrt h1N_pos.le]
        have t1 : |sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) a c) z *
            mat2Inv (γ_mat2 H i z) b d * sphShearC4 H i z a b * sphShearC4 H i z c d| ≤
            c_dinv * c_inv * c_C ^ 2 * (1 + N_z) := by
          rw [abs_mul, abs_mul, abs_mul]
          have m1 := mul_le_mul (hdinv_μ a c) (hγi_entry b d) (abs_nonneg _) hc_dinv_nn
          have m2 := mul_le_mul (hC_entry_le a b) (hC_entry_le c d) (abs_nonneg _) (by positivity)
          rw [hsq_eq] at m2
          calc _ = (|sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) a c) z| *
                  |mat2Inv (γ_mat2 H i z) b d|) *
                (|sphShearC4 H i z a b| * |sphShearC4 H i z c d|) := by ring
            _ ≤ (c_dinv * c_inv) * (c_C ^ 2 * (1 + N_z)) :=
                mul_le_mul m1 m2 (by positivity) (by positivity)
            _ = c_dinv * c_inv * c_C ^ 2 * (1 + N_z) := by ring
        have t2 : |mat2Inv (γ_mat2 H i z) a c *
            sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) b d) z *
            sphShearC4 H i z a b * sphShearC4 H i z c d| ≤
            c_dinv * c_inv * c_C ^ 2 * (1 + N_z) := by
          rw [abs_mul, abs_mul, abs_mul]
          have m1 := mul_le_mul (hγi_entry a c) (hdinv_μ b d) (abs_nonneg _) hc_inv_nn
          have m2 := mul_le_mul (hC_entry_le a b) (hC_entry_le c d) (abs_nonneg _) (by positivity)
          rw [hsq_eq] at m2
          calc _ = (|mat2Inv (γ_mat2 H i z) a c| *
                  |sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) b d) z|) *
                (|sphShearC4 H i z a b| * |sphShearC4 H i z c d|) := by ring
            _ ≤ (c_inv * c_dinv) * (c_C ^ 2 * (1 + N_z)) :=
                mul_le_mul m1 m2 (by positivity) (by positivity)
            _ = c_dinv * c_inv * c_C ^ 2 * (1 + N_z) := by ring
        have t3 : |mat2Inv (γ_mat2 H i z) a c * mat2Inv (γ_mat2 H i z) b d *
            sphDirDeriv4 X (fun w => sphShearC4 H i w a b) z * sphShearC4 H i z c d| ≤
            c_inv ^ 2 * c_C * Real.sqrt (1 + N_z) * D_C := by
          rw [abs_mul, abs_mul, abs_mul]
          have m1 := mul_le_mul (hγi_entry a c) (hγi_entry b d) (abs_nonneg _) hc_inv_nn
          have m2 := mul_le_mul (hdC_X a b) (hC_entry_le c d) (abs_nonneg _) hDC_nn
          calc _ = (|mat2Inv (γ_mat2 H i z) a c| * |mat2Inv (γ_mat2 H i z) b d|) *
                (|sphDirDeriv4 X (fun w => sphShearC4 H i w a b) z| *
                  |sphShearC4 H i z c d|) := by ring
            _ ≤ (c_inv * c_inv) * (D_C * (c_C * Real.sqrt (1 + N_z))) :=
                mul_le_mul m1 m2 (by positivity) (by positivity)
            _ = c_inv ^ 2 * c_C * Real.sqrt (1 + N_z) * D_C := by ring
        have t4 : |mat2Inv (γ_mat2 H i z) a c * mat2Inv (γ_mat2 H i z) b d *
            sphShearC4 H i z a b * sphDirDeriv4 X (fun w => sphShearC4 H i w c d) z| ≤
            c_inv ^ 2 * c_C * Real.sqrt (1 + N_z) * D_C := by
          rw [abs_mul, abs_mul, abs_mul]
          have m1 := mul_le_mul (hγi_entry a c) (hγi_entry b d) (abs_nonneg _) hc_inv_nn
          have m2 := mul_le_mul (hC_entry_le a b) (hdC_X c d) (abs_nonneg _) (by positivity)
          calc _ = (|mat2Inv (γ_mat2 H i z) a c| * |mat2Inv (γ_mat2 H i z) b d|) *
                (|sphShearC4 H i z a b| *
                  |sphDirDeriv4 X (fun w => sphShearC4 H i w c d) z|) := by ring
            _ ≤ (c_inv * c_inv) * ((c_C * Real.sqrt (1 + N_z)) * D_C) :=
                mul_le_mul m1 m2 (by positivity) (by positivity)
            _ = c_inv ^ 2 * c_C * Real.sqrt (1 + N_z) * D_C := by ring
        have hexp : ((sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) a c) z *
              mat2Inv (γ_mat2 H i z) b d +
              mat2Inv (γ_mat2 H i z) a c *
                sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) b d) z) *
            sphShearC4 H i z a b +
            mat2Inv (γ_mat2 H i z) a c * mat2Inv (γ_mat2 H i z) b d *
              sphDirDeriv4 X (fun w => sphShearC4 H i w a b) z) *
          sphShearC4 H i z c d +
          mat2Inv (γ_mat2 H i z) a c * mat2Inv (γ_mat2 H i z) b d *
            sphShearC4 H i z a b *
              sphDirDeriv4 X (fun w => sphShearC4 H i w c d) z =
          (sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) a c) z *
            mat2Inv (γ_mat2 H i z) b d * sphShearC4 H i z a b * sphShearC4 H i z c d +
           mat2Inv (γ_mat2 H i z) a c *
            sphDirDeriv4 X (fun w => mat2Inv (γ_mat2 H i w) b d) z *
            sphShearC4 H i z a b * sphShearC4 H i z c d) +
          (mat2Inv (γ_mat2 H i z) a c * mat2Inv (γ_mat2 H i z) b d *
            sphDirDeriv4 X (fun w => sphShearC4 H i w a b) z * sphShearC4 H i z c d +
           mat2Inv (γ_mat2 H i z) a c * mat2Inv (γ_mat2 H i z) b d *
            sphShearC4 H i z a b * sphDirDeriv4 X (fun w => sphShearC4 H i w c d) z) := by ring
        rw [hexp]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
        linarith only [t1, t2, t3, t4]
      rw [sphDirDeriv4_eq_scc]
      dsimp only [N_fn, mat2NormSq]
      rw [dirDeriv4_sum X Finset.univ fun a _ => DifferentiableAt.fun_sum fun b _ =>
        DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
          (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ a : Fin 2, |dirDeriv4 X (fun w => ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
              mat2Inv (γ_mat2 H i w) a c * mat2Inv (γ_mat2 H i w) b d *
                sphShearC4 H i w a b * sphShearC4 H i w c d) z|)
          ≤ ∑ _a : Fin 2, ∑ _b : Fin 2, ∑ _c : Fin 2, ∑ _d : Fin 2,
              (2 * c_dinv * c_inv * c_C ^ 2 * (1 + N_z) +
                2 * c_inv ^ 2 * c_C * Real.sqrt (1 + N_z) * D_C) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [dirDeriv4_sum X Finset.univ fun b _ =>
              DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
                (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [dirDeriv4_sum X Finset.univ fun c _ =>
              DifferentiableAt.fun_sum fun d _ =>
                (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
            rw [dirDeriv4_sum X Finset.univ fun d _ =>
              (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => hterm a b c d)
        _ = 32 * c_dinv * c_inv * c_C ^ 2 * (1 + N_z) +
              32 * c_inv ^ 2 * c_C * Real.sqrt (1 + N_z) * D_C := by
            simp only [Fin.sum_univ_two]; ring
    rw [pderiv4_eq_sphDirDeriv4]
    change |sphDirDeriv4 X (fun w => u_num w / Real.sqrt (1 + N_fn w)) z| ≤ _
    rw [sphDirDeriv4_eq_scc, dirDeriv4_div X hu_d hden_d hsq1N_pos.ne',
      dirDeriv4_sqrt X ((differentiableAt_const (1 : ℝ)).fun_add hN_d) h1N_pos,
      dirDeriv4_add X (differentiableAt_const (1 : ℝ)) hN_d, dirDeriv4_const, zero_add,
      ← sphDirDeriv4_eq_scc, ← sphDirDeriv4_eq_scc]
    change |(sphDirDeriv4 X u_num z * Real.sqrt (1 + N_z) -
        u_num z * (sphDirDeriv4 X N_fn z / (2 * Real.sqrt (1 + N_z)))) /
        (Real.sqrt (1 + N_z)) ^ 2| ≤ _
    rw [Real.sq_sqrt h1N_pos.le]
    have hq_split : (sphDirDeriv4 X u_num z * Real.sqrt (1 + N_z) -
        u_num z * (sphDirDeriv4 X N_fn z / (2 * Real.sqrt (1 + N_z)))) / (1 + N_z) =
        sphDirDeriv4 X u_num z / Real.sqrt (1 + N_z) -
          (u_num z * sphDirDeriv4 X N_fn z) / (2 * (1 + N_z) * Real.sqrt (1 + N_z)) := by
      have hs2 : Real.sqrt (1 + N_z) * Real.sqrt (1 + N_z) = 1 + N_z :=
        Real.mul_self_sqrt h1N_pos.le
      field_simp [h1N_pos.ne', hsq1N_pos.ne']
      rw [sq (Real.sqrt (1 + N_z)), hs2]
    rw [hq_split]
    have p1 : |sphDirDeriv4 X u_num z / Real.sqrt (1 + N_z)| ≤
        2 * c_dinv * c_C + 2 * c_inv * (D_C / Real.sqrt (1 + N_z)) := by
      rw [abs_div, abs_of_pos hsq1N_pos]
      calc |sphDirDeriv4 X u_num z| / Real.sqrt (1 + N_z)
          ≤ (2 * c_dinv * c_C * Real.sqrt (1 + N_z) + 2 * c_inv * D_C) / Real.sqrt (1 + N_z) :=
            div_le_div_of_nonneg_right hdu_abs hsq1N_pos.le
        _ = 2 * c_dinv * c_C + 2 * c_inv * (D_C / Real.sqrt (1 + N_z)) := by
            field_simp [hsq1N_pos.ne']
    have p2 : |(u_num z * sphDirDeriv4 X N_fn z) / (2 * (1 + N_z) * Real.sqrt (1 + N_z))| ≤
        32 * c_dinv * c_inv ^ 2 * c_C ^ 3 +
          32 * c_inv ^ 3 * c_C ^ 2 * (D_C / Real.sqrt (1 + N_z)) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + N_z) * Real.sqrt (1 + N_z))]
      have hm := mul_le_mul hu_abs hdN_abs (abs_nonneg _) (by positivity)
      calc (|u_num z| * |sphDirDeriv4 X N_fn z|) / (2 * (1 + N_z) * Real.sqrt (1 + N_z))
          ≤ ((2 * c_inv * c_C * Real.sqrt (1 + N_z)) *
              (32 * c_dinv * c_inv * c_C ^ 2 * (1 + N_z) +
                32 * c_inv ^ 2 * c_C * Real.sqrt (1 + N_z) * D_C)) /
              (2 * (1 + N_z) * Real.sqrt (1 + N_z)) :=
            div_le_div_of_nonneg_right hm (by positivity)
        _ = 32 * c_dinv * c_inv ^ 2 * c_C ^ 3 +
              32 * c_inv ^ 3 * c_C ^ 2 * (D_C / Real.sqrt (1 + N_z)) := by
            have hs2 : Real.sqrt (1 + N_z) * Real.sqrt (1 + N_z) = 1 + N_z :=
              Real.mul_self_sqrt h1N_pos.le
            field_simp [h1N_pos.ne', hsq1N_pos.ne']
            linear_combination c_inv ^ 3 * c_C ^ 2 * D_C * hs2
    refine (abs_sub _ _).trans ?_
    dsimp [K_1, K_2]; linarith only [p1, p2]
  refine ⟨hC_sym, hN_nn, h1Sχ_le, fun A C => ?_⟩
  let u_num : Vec4 → ℝ := fun w =>
    -(∑ B : Fin 2, mat2Inv (γ_mat2 H i w) A B * sphShearC4 H i w B C)
  have hu_d : DifferentiableAt ℝ u_num z :=
    (DifferentiableAt.fun_sum fun B _ => (hmat2Inv_d A B).fun_mul (hC_d B C)).neg
  have hQ0_d : DifferentiableAt ℝ (fun w => sphEndoQ04 H i w A C) z := by
    have heq : (fun w => sphEndoQ04 H i w A C) =
        fun w => u_num w * (Real.sqrt (1 + N_fn w))⁻¹ := by
      ext w; unfold sphEndoQ04; dsimp [u_num, N_fn]; rw [div_eq_mul_inv]
    rw [heq]
    exact hu_d.fun_mul (hden_d.inv hsq1N_pos.ne')
  have hQ0_b : |sphEndoQ04 H i z A C| ≤ C_Q0 := by
    unfold sphEndoQ04
    change |u_num z / Real.sqrt (1 + N_z)| ≤ C_Q0
    rw [abs_div, abs_of_pos hsq1N_pos]
    have hu_abs : |u_num z| ≤ 2 * c_inv * c_C * Real.sqrt (1 + N_z) := by
      dsimp [u_num]; rw [abs_neg, Fin.sum_univ_two]
      have m : ∀ B : Fin 2,
          |mat2Inv (γ_mat2 H i z) A B * sphShearC4 H i z B C| ≤
            c_inv * (c_C * Real.sqrt (1 + N_z)) := by
        intro B; rw [abs_mul]
        exact mul_le_mul (hγi_entry A B) (hC_entry_le B C) (abs_nonneg _) hc_inv_nn
      refine (abs_add_le _ _).trans ?_
      have b0 := m 0; have b1 := m 1
      linarith only [b0, b1]
    have h1 : |u_num z| / Real.sqrt (1 + N_z) ≤ 2 * c_inv * c_C := by
      rw [div_le_iff₀ hsq1N_pos]; exact hu_abs
    refine h1.trans ?_
    dsimp [C_Q0]
    linarith only [hc_sh_nn, hK1_nn, hK2_nn, show 0 ≤ K_2 * (C_H * c_sh) by positivity]
  have hd0_Q0 : |pderiv4 0 (fun w => sphEndoQ04 H i w A C) z| ≤ C_Q0 := by
    have hdC0 : ∀ B D : Fin 2,
        |pderiv4 0 (fun w => sphShearC4 H i w B D) z| ≤
          (C_H * c_sh) * Real.sqrt (1 + N_z) := by
      intro B D
      have hfn : (fun w => sphShearC4 H i w B D) = fun w => (1 / 2 : ℝ) * χ_chart H i w B D := rfl
      have hχd : DifferentiableAt ℝ (fun w => χ_chart H i w B D) z :=
        ((contDiffAt_χ_chart H i hz_t B D).of_le hle1).differentiableAt one_ne_zero
      rw [pderiv4_eq_sphDirDeriv4, sphDirDeriv4_eq_scc, hfn,
        dirDeriv4_const_mul (e_dir4 0) hχd, ← sphDirDeriv4_eq_scc, ← pderiv4_eq_sphDirDeriv4,
        abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have h1 : 1 + S_χ ≤ c_sh * Real.sqrt (1 + N_z) := by
        dsimp [c_sh]; linarith only [hSχ_le, hsq1N_ge1]
      have h2 := (hχ_b B D).2.2.trans (mul_le_mul_of_nonneg_left h1 hCH_pos.le)
      have hnn : 0 ≤ C_H * c_sh * Real.sqrt (1 + N_z) := by positivity
      linarith only [h2, hnn]
    have hh := hpderiv_Q0_helper 0 (by decide)
      (by positivity : 0 ≤ (C_H * c_sh) * Real.sqrt (1 + N_z)) hdC0 A C
    rw [mul_div_cancel_right₀ _ hsq1N_pos.ne'] at hh
    refine hh.trans ?_
    dsimp [C_Q0]
    linarith only [hc_sh_nn, hK1_nn, hK2_nn, show 0 ≤ 2 * c_inv * c_C by positivity]
  have hdang_Q0 : ∀ E : Fin 2,
      |pderiv4 (angIdx4 E) (fun w => sphEndoQ04 H i w A C) z| ≤
        C_Q0 * (1 + M_v / Real.sqrt (1 + N_z)) := by
    intro E
    have hμ1 : angIdx4 E ≠ 1 := by fin_cases E <;> decide
    have hdCE : ∀ B D : Fin 2,
        |pderiv4 (angIdx4 E) (fun w => sphShearC4 H i w B D) z| ≤ M_v := by
      intro B D
      have hfn : (fun w => sphShearC4 H i w B D) = fun w => (1 / 2 : ℝ) * χ_chart H i w B D := rfl
      have hχd : DifferentiableAt ℝ (fun w => χ_chart H i w B D) z :=
        ((contDiffAt_χ_chart H i hz_t B D).of_le hle1).differentiableAt one_ne_zero
      rw [pderiv4_eq_sphDirDeriv4, sphDirDeriv4_eq_scc, hfn,
        dirDeriv4_const_mul (e_dir4 (angIdx4 E)) hχd,
        ← sphDirDeriv4_eq_scc, ← pderiv4_eq_sphDirDeriv4,
        abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have h2 := (hχ_b B D).2.1 E
      linarith only [h2, hMv_ge1]
    have hh := hpderiv_Q0_helper (angIdx4 E) hμ1 (by linarith only [hMv_ge1]) hdCE A C
    refine hh.trans ?_
    have hrat_nn : 0 ≤ M_v / Real.sqrt (1 + N_z) := div_nonneg (by linarith only [hMv_ge1]) hsq1N_pos.le
    have hle_K : K_1 + K_2 ≤ C_Q0 := by
      dsimp [C_Q0]
      linarith only [hc_sh_nn, hK1_nn, show 0 ≤ 2 * c_inv * c_C by positivity,
        show 0 ≤ K_2 * (C_H * c_sh) by positivity]
    calc K_1 + K_2 * (M_v / Real.sqrt (1 + N_z))
        ≤ (K_1 + K_2) * (1 + M_v / Real.sqrt (1 + N_z)) := by
          nlinarith only [hK1_nn, hK2_nn, hrat_nn]
      _ ≤ C_Q0 * (1 + M_v / Real.sqrt (1 + N_z)) :=
          mul_le_mul_of_nonneg_right hle_K (by positivity)
  exact ⟨hQ0_d, hQ0_b, hd0_Q0, hdang_Q0⟩

/-- Principal `b_v dv` boost-endomorphism contraction coercivity:
`∑_{A, C} sphEndoQ04 z A C * sphDirDeriv4 (S̃_A z) (sphBoostR4 · C) z` dominates
`(√(1 + |C|_γ²) - 1) / (1 + q)^{3/2}` minus `C_R * (1 + √q + extMetricDerivSum4)`. -/
lemma sphBoostR4_principal_coercivity4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {c_0 c_γ C_H C_Q0 C_vel : ℝ}
    (hc0_pos : 0 < c_0) (hc0_le : c_0 ≤ C_H)
    (hcγ_pos : 0 < c_γ) (hcγ_le : c_γ ≤ C_H)
    (hCQ0_pos : 0 < C_Q0) (hCvel_pos : 0 < C_vel) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ w ∈ collarUnderGraphOpen4 B H i,
        let z := collarTransitionPhi4 B H i w
        c_0 ≤ Ω_chart H i z → Ω_chart H i z ≤ C_H →
        (∀ v : Fin 2 → ℝ,
          c_γ * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i z A D * v A * v D ∧
          ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i z A D * v A * v D ≤ C_H * (v 0 ^ 2 + v 1 ^ 2)) →
        (|pderiv4 0 (Ω_chart H i) z| ≤ C_H ∧
          ∀ A : Fin 2, |pderiv4 (angIdx4 A) (Ω_chart H i) z| ≤ C_H) →
        (∀ A D : Fin 2,
          |pderiv4 0 (fun r => γ_chart H i r A D) z| ≤ C_H ∧
          ∀ E : Fin 2, |pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z| ≤ C_H) →
        (∀ A C : Fin 2, |sphEndoQ04 H i z A C| ≤ C_Q0) →
        0 ≤ sphBoostQ4 B H i z →
        (∀ A : Fin 2, |sphBoostZ4 B H i z A| ≤ C_vel * Real.sqrt (sphBoostQ4 B H i z)) →
        (∀ A D : Fin 2,
          |sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
            sphShearC4 H i z A D| ≤
            C_vel * (1 + sphBoostQ4 B H i z + extMetricDerivSum4 g_ext B.c w)) →
        (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
            ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) -
          C_R * (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) ≤
        ∑ A : Fin 2, ∑ C : Fin 2,
          sphEndoQ04 H i z A C *
            sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostR4 B H i r C) z := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hc0_pos hc0_le
  obtain ⟨_, _, _, hV_sub, _, _, _, _, _, _, _, _⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  let c_inv : ℝ := 2 * C_H / c_γ ^ 2
  let c_dinv : ℝ := 3 * C_H / c_γ ^ 2 + 48 * C_H ^ 3 / c_γ ^ 4
  let B_S : ℝ := 1 + C_vel
  let c_u : ℝ := 2 * c_inv * C_vel
  let c_e1 : ℝ := 2 * c_dinv * B_S * C_vel + 2 * c_u * c_dinv * B_S * C_vel ^ 2
  let c_M : ℝ := c_inv + c_u ^ 2
  let C_R : ℝ := 1 + 4 * C_Q0 * c_e1 + 8 * C_Q0 * c_M * C_vel
  have hc_inv_nn : 0 ≤ c_inv := by dsimp [c_inv]; positivity
  have hc_dinv_nn : 0 ≤ c_dinv := by dsimp [c_dinv]; positivity
  have hB_S_nn : 0 ≤ B_S := by dsimp [B_S]; positivity
  have hc_u_nn : 0 ≤ c_u := by dsimp [c_u]; positivity
  have hc_e1_nn : 0 ≤ c_e1 := by dsimp [c_e1]; positivity
  have hc_M_nn : 0 ≤ c_M := by dsimp [c_M]; positivity
  have hCR_pos : 0 < C_R := by dsimp [C_R]; positivity
  refine ⟨C_R, hCR_pos, ?_⟩
  intro w hw z hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b hQ0_b hq_nn hZ_b hdZ_SA
  have hz_img : z ∈ collarTransitionPhi4 B H i '' collarUnderGraphOpen4 B H i := ⟨w, hw, rfl⟩
  have hz_t : z ∈ (collarChart4 H i).target := hV_sub hz_img
  have hγ_sym : (γ_mat2 H i z).IsSymm := by
    ext A D; simp [γ_mat2, Matrix.transpose_apply, γ_chart_symm H i z D A]
  have hC_sym : (sphShearC4 H i z).IsSymm := by
    ext A D; simp [sphShearC4, Matrix.transpose_apply, χ_chart_symm H i z D A]
  have hN_nn : 0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) :=
    (sph_mat2Inv_pos_semidef H i hz_t).2.2 (sphShearC4 H i z)
  obtain ⟨_, _, _, _, _, hγi_sym, _, _, hγi_entry, _⟩ :=
    mat2Inv_properties hγ_sym hcγ_pos hcγ_le hγ_b
  obtain ⟨_, _, _, hmat2Inv_d, hmat2Inv_X⟩ :=
    sph_mat2Inv_and_density_dirDeriv4 H i hz_t hc0_pos hc0_le hcγ_pos hcγ_le
      hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b
  obtain ⟨_, hparseval⟩ := mat2NormSq_and_parseval hγ_sym hcγ_pos hcγ_le hγ_b
  obtain ⟨_, _, hZ_cd, hq_cd, _, _, _, _, _, _⟩ :=
    contDiffAt_sphCurrent_fields4 hc0 B H i hz_img
  have hZ_d : ∀ D : Fin 2, DifferentiableAt ℝ (fun r => sphBoostZ4 B H i r D) z :=
    fun D => ((hZ_cd D).of_le hle1).differentiableAt one_ne_zero
  have hq_d : DifferentiableAt ℝ (sphBoostQ4 B H i) z :=
    (hq_cd.of_le hle1).differentiableAt one_ne_zero
  let q : ℝ := sphBoostQ4 B H i z
  let N_z : ℝ := mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)
  let Z : Fin 2 → ℝ := sphBoostZ4 B H i z
  let u_fn : Fin 2 → Vec4 → ℝ := fun C r =>
    ∑ D : Fin 2, mat2Inv (γ_mat2 H i r) C D * sphBoostZ4 B H i r D
  let uZ : Fin 2 → ℝ := fun C => u_fn C z
  have h1q_pos : 0 < 1 + q := by linarith only [hq_nn]
  have hsq1q_pos : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr h1q_pos
  have h1N_pos : 0 < 1 + N_z := by linarith only [hN_nn]
  have hsq1N_pos : 0 < Real.sqrt (1 + N_z) := Real.sqrt_pos.mpr h1N_pos
  have hsqq_le : Real.sqrt q ≤ Real.sqrt (1 + q) := Real.sqrt_le_sqrt (by linarith only [hq_nn])
  have hsq1q_le : Real.sqrt (1 + q) ≤ 1 + Real.sqrt q := by
    rw [← Real.sqrt_sq (add_nonneg zero_le_one (Real.sqrt_nonneg q))]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt hq_nn]
    linarith [Real.sqrt_nonneg q]
  have hu_d : ∀ C : Fin 2, DifferentiableAt ℝ (u_fn C) z := fun C =>
    DifferentiableAt.fun_sum fun D _ => (hmat2Inv_d C D).fun_mul (hZ_d D)
  have huZ_b : ∀ C : Fin 2, |uZ C| ≤ c_u * Real.sqrt q := by
    intro C
    dsimp [uZ, u_fn]; rw [Fin.sum_univ_two]
    have b0 : |mat2Inv (γ_mat2 H i z) C 0 * Z 0| ≤ c_inv * (C_vel * Real.sqrt q) := by
      rw [abs_mul]; exact mul_le_mul (hγi_entry C 0) (hZ_b 0) (abs_nonneg _) hc_inv_nn
    have b1 : |mat2Inv (γ_mat2 H i z) C 1 * Z 1| ≤ c_inv * (C_vel * Real.sqrt q) := by
      rw [abs_mul]; exact mul_le_mul (hγi_entry C 1) (hZ_b 1) (abs_nonneg _) hc_inv_nn
    refine (abs_add_le _ _).trans ?_
    dsimp [c_u]; linarith only [b0, b1]
  let M_mat : Fin 2 → Fin 2 → ℝ := fun C D =>
    mat2Inv (γ_mat2 H i z) C D / Real.sqrt (1 + q) -
      (uZ C * uZ D) / ((1 + q) * Real.sqrt (1 + q))
  have hM_b : ∀ C D : Fin 2, |M_mat C D| ≤ c_M / Real.sqrt (1 + q) := by
    intro C D
    dsimp [M_mat]
    have p1 : |mat2Inv (γ_mat2 H i z) C D / Real.sqrt (1 + q)| ≤ c_inv / Real.sqrt (1 + q) := by
      rw [abs_div, abs_of_pos hsq1q_pos]
      exact div_le_div_of_nonneg_right (hγi_entry C D) hsq1q_pos.le
    have p2 : |(uZ C * uZ D) / ((1 + q) * Real.sqrt (1 + q))| ≤ c_u ^ 2 / Real.sqrt (1 + q) := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos h1q_pos hsq1q_pos)]
      have hprod : |uZ C| * |uZ D| ≤ c_u ^ 2 * (1 + q) := by
        calc |uZ C| * |uZ D| ≤ (c_u * Real.sqrt q) * (c_u * Real.sqrt q) :=
              mul_le_mul (huZ_b C) (huZ_b D) (abs_nonneg _)
                (mul_nonneg hc_u_nn (Real.sqrt_nonneg q))
          _ = c_u ^ 2 * (Real.sqrt q) ^ 2 := by ring
          _ = c_u ^ 2 * q := by rw [Real.sq_sqrt (show 0 ≤ q from hq_nn)]
          _ ≤ c_u ^ 2 * (1 + q) := mul_le_mul_of_nonneg_left (by linarith only []) (sq_nonneg c_u)
      calc (|uZ C| * |uZ D|) / ((1 + q) * Real.sqrt (1 + q))
          ≤ (c_u ^ 2 * (1 + q)) / ((1 + q) * Real.sqrt (1 + q)) :=
            div_le_div_of_nonneg_right hprod (mul_pos h1q_pos hsq1q_pos).le
        _ = c_u ^ 2 / Real.sqrt (1 + q) := by field_simp [h1q_pos.ne', hsq1q_pos.ne']
    refine (abs_sub _ _).trans ?_
    calc |mat2Inv (γ_mat2 H i z) C D / Real.sqrt (1 + q)| +
          |(uZ C * uZ D) / ((1 + q) * Real.sqrt (1 + q))|
        ≤ c_inv / Real.sqrt (1 + q) + c_u ^ 2 / Real.sqrt (1 + q) := add_le_add p1 p2
      _ = c_M / Real.sqrt (1 + q) := by dsimp [c_M]; ring
  let err_γ : Fin 2 → Fin 2 → ℝ := fun A C =>
    (∑ D : Fin 2,
      sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => mat2Inv (γ_mat2 H i r) C D) z * Z D) /
        Real.sqrt (1 + q) -
    (uZ C * (∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
      sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => mat2Inv (γ_mat2 H i r) D₁ D₂) z *
        Z D₁ * Z D₂)) / (2 * (1 + q) * Real.sqrt (1 + q))
  have hdR_decomp : ∀ A C : Fin 2,
      sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostR4 B H i r C) z =
        err_γ A C + ∑ D : Fin 2, M_mat C D *
          sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z := by
    intro A C
    let SA := sphScreenLift4 B H i z A
    have hden_d : DifferentiableAt ℝ (fun r => Real.sqrt (1 + sphBoostQ4 B H i r)) z :=
      ((differentiableAt_const (1 : ℝ)).fun_add hq_d).sqrt h1q_pos.ne'
    have hR_eq : (fun r => sphBoostR4 B H i r C) =
        fun r => u_fn C r / Real.sqrt (1 + sphBoostQ4 B H i r) := rfl
    rw [sphDirDeriv4_eq_scc, hR_eq, dirDeriv4_div SA (hu_d C) hden_d hsq1q_pos.ne',
      dirDeriv4_sqrt SA ((differentiableAt_const (1 : ℝ)).fun_add hq_d) h1q_pos,
      dirDeriv4_add SA (differentiableAt_const (1 : ℝ)) hq_d, dirDeriv4_const, zero_add]
    change (dirDeriv4 SA (u_fn C) z * Real.sqrt (1 + q) -
        uZ C * (dirDeriv4 SA (sphBoostQ4 B H i) z / (2 * Real.sqrt (1 + q)))) /
        (Real.sqrt (1 + q)) ^ 2 = _
    rw [Real.sq_sqrt h1q_pos.le]
    have hdu : dirDeriv4 SA (u_fn C) z =
        (∑ D : Fin 2, sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) C D) z * Z D) +
          (∑ D : Fin 2, mat2Inv (γ_mat2 H i z) C D *
            sphDirDeriv4 SA (fun r => sphBoostZ4 B H i r D) z) := by
      dsimp [u_fn]
      rw [dirDeriv4_sum SA Finset.univ fun D _ => (hmat2Inv_d C D).fun_mul (hZ_d D)]
      simp only [Fin.sum_univ_two,
        dirDeriv4_mul SA (hmat2Inv_d C 0) (hZ_d 0),
        dirDeriv4_mul SA (hmat2Inv_d C 1) (hZ_d 1)]
      simp_rw [← sphDirDeriv4_eq_scc]
      dsimp [Z]; ring
    have hdq : dirDeriv4 SA (sphBoostQ4 B H i) z =
        (∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
          sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) D₁ D₂) z * Z D₁ * Z D₂) +
        2 * (∑ D : Fin 2, uZ D * sphDirDeriv4 SA (fun r => sphBoostZ4 B H i r D) z) := by
      unfold sphBoostQ4
      rw [dirDeriv4_sum SA Finset.univ fun D₁ _ =>
        DifferentiableAt.fun_sum fun D₂ _ => ((hmat2Inv_d D₁ D₂).fun_mul (hZ_d D₁)).fun_mul (hZ_d D₂)]
      have hinner : ∀ D₁ : Fin 2,
          dirDeriv4 SA (fun r => ∑ D₂ : Fin 2,
            mat2Inv (γ_mat2 H i r) D₁ D₂ * sphBoostZ4 B H i r D₁ * sphBoostZ4 B H i r D₂) z =
          ∑ D₂ : Fin 2,
            ((sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) D₁ D₂) z * Z D₁ +
                mat2Inv (γ_mat2 H i z) D₁ D₂ * sphDirDeriv4 SA (fun r => sphBoostZ4 B H i r D₁) z) *
              Z D₂ +
              mat2Inv (γ_mat2 H i z) D₁ D₂ * Z D₁ *
                sphDirDeriv4 SA (fun r => sphBoostZ4 B H i r D₂) z) := by
        intro D₁
        rw [dirDeriv4_sum SA Finset.univ fun D₂ _ =>
          ((hmat2Inv_d D₁ D₂).fun_mul (hZ_d D₁)).fun_mul (hZ_d D₂)]
        refine Finset.sum_congr rfl fun D₂ _ => ?_
        rw [dirDeriv4_mul SA ((hmat2Inv_d D₁ D₂).fun_mul (hZ_d D₁)) (hZ_d D₂),
          dirDeriv4_mul SA (hmat2Inv_d D₁ D₂) (hZ_d D₁)]
        simp_rw [← sphDirDeriv4_eq_scc]
        rfl
      conv_lhs => arg 2; ext D₁; rw [hinner D₁]
      have hγi10 : mat2Inv (γ_mat2 H i z) 1 0 = mat2Inv (γ_mat2 H i z) 0 1 := by
        simpa using congrArg (fun M => M 0 1) hγi_sym
      dsimp [uZ, u_fn, Z]
      simp only [Fin.sum_univ_two, hγi10]
      ring
    rw [hdu, hdq]
    dsimp [err_γ, M_mat, SA]
    have hs2 : Real.sqrt (1 + q) * Real.sqrt (1 + q) = 1 + q := Real.mul_self_sqrt h1q_pos.le
    simp only [Fin.sum_univ_two]
    field_simp [h1q_pos.ne', hsq1q_pos.ne']
    try rw [sq (Real.sqrt (1 + q)), hs2]
    ring
  have herr_γ_b : ∀ A C : Fin 2, |err_γ A C| ≤ c_e1 * (1 + Real.sqrt q) := by
    intro A C
    let SA := sphScreenLift4 B H i z A
    have hSA1 : SA 1 = 0 := by simp [SA, sphScreenLift4]
    have hSA_b : ∀ α : Fin 4, |SA α| ≤ B_S * (1 + Real.sqrt q) := by
      intro α
      dsimp [SA, sphScreenLift4, B_S]
      fin_cases α
      · dsimp
        have hz_a := hZ_b A
        have h1 : 0 ≤ 1 + C_vel + Real.sqrt q := by positivity
        linarith only [hz_a, h1]
      · dsimp; rw [abs_zero]; positivity
      · dsimp; have hrt := Real.sqrt_nonneg q; split_ifs <;> norm_num <;> nlinarith only [hCvel_pos, hrt]
      · dsimp; have hrt := Real.sqrt_nonneg q; split_ifs <;> norm_num <;> nlinarith only [hCvel_pos, hrt]
    have hdinv_SA := (hmat2Inv_X SA hSA1
      (mul_nonneg hB_S_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q))) hSA_b).1
    have p1 : |(∑ D : Fin 2, sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) C D) z * Z D) /
        Real.sqrt (1 + q)| ≤ 2 * c_dinv * B_S * C_vel * (1 + Real.sqrt q) := by
      rw [abs_div, abs_of_pos hsq1q_pos, div_le_iff₀ hsq1q_pos, Fin.sum_univ_two]
      have m : ∀ D : Fin 2, |sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) C D) z * Z D| ≤
          (c_dinv * (B_S * (1 + Real.sqrt q))) * (C_vel * Real.sqrt (1 + q)) := by
        intro D; rw [abs_mul]
        exact mul_le_mul (hdinv_SA C D)
          ((hZ_b D).trans (mul_le_mul_of_nonneg_left hsqq_le hCvel_pos.le))
          (abs_nonneg _)
          (mul_nonneg hc_dinv_nn (mul_nonneg hB_S_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q))))
      refine (abs_add_le _ _).trans ?_
      have b0 := m 0; have b1 := m 1
      dsimp [c_dinv] at b0 b1 ⊢
      linarith only [b0, b1]
    have p2 : |(uZ C * (∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
        sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) D₁ D₂) z * Z D₁ * Z D₂)) /
        (2 * (1 + q) * Real.sqrt (1 + q))| ≤
        2 * c_u * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + q) * Real.sqrt (1 + q)),
        div_le_iff₀ (by positivity : 0 < 2 * (1 + q) * Real.sqrt (1 + q))]
      have m : ∀ D₁ D₂ : Fin 2,
          |sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) D₁ D₂) z * Z D₁ * Z D₂| ≤
            c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q := by
        intro D₁ D₂; rw [abs_mul, abs_mul]
        have hZZ : |Z D₁| * |Z D₂| ≤ C_vel ^ 2 * q := by
          calc |Z D₁| * |Z D₂| ≤ (C_vel * Real.sqrt q) * (C_vel * Real.sqrt q) :=
                mul_le_mul (hZ_b D₁) (hZ_b D₂) (abs_nonneg _)
                  (mul_nonneg hCvel_pos.le (Real.sqrt_nonneg q))
            _ = C_vel ^ 2 * (Real.sqrt q) ^ 2 := by ring
            _ = C_vel ^ 2 * q := by rw [Real.sq_sqrt (show 0 ≤ q from hq_nn)]
        rw [mul_assoc]
        calc |sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) D₁ D₂) z| * (|Z D₁| * |Z D₂|)
            ≤ (c_dinv * (B_S * (1 + Real.sqrt q))) * (C_vel ^ 2 * q) :=
              mul_le_mul (hdinv_SA D₁ D₂) hZZ (by positivity)
                (mul_nonneg hc_dinv_nn (mul_nonneg hB_S_nn
                  (add_nonneg zero_le_one (Real.sqrt_nonneg q))))
          _ = c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q := by ring
      have hsum4 : |∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
          sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) D₁ D₂) z * Z D₁ * Z D₂| ≤
          4 * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ D₁ : Fin 2, |∑ D₂ : Fin 2,
                sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) D₁ D₂) z * Z D₁ * Z D₂|)
            ≤ ∑ _D₁ : Fin 2, ∑ _D₂ : Fin 2,
                (c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q) :=
              Finset.sum_le_sum fun D₁ _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D₂ _ => m D₁ D₂)
          _ = 4 * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q := by
              simp only [Fin.sum_univ_two]; ring
      have hq32 : q * Real.sqrt q ≤ (1 + q) * Real.sqrt (1 + q) :=
        mul_le_mul (by linarith only []) hsqq_le (Real.sqrt_nonneg q) h1q_pos.le
      calc |uZ C| * |∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
            sphDirDeriv4 SA (fun r => mat2Inv (γ_mat2 H i r) D₁ D₂) z * Z D₁ * Z D₂|
          ≤ (c_u * Real.sqrt q) * (4 * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q) :=
            mul_le_mul (huZ_b C) hsum4 (abs_nonneg _)
              (mul_nonneg hc_u_nn (Real.sqrt_nonneg q))
        _ = (2 * c_u * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q)) *
              (2 * (q * Real.sqrt q)) := by ring
        _ ≤ (2 * c_u * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q)) *
              (2 * (1 + q) * Real.sqrt (1 + q)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hq32]) (by positivity)
    dsimp [err_γ]
    refine (abs_sub _ _).trans ?_
    dsimp [c_e1]; linarith only [p1, p2]
  let princ : ℝ := ∑ A : Fin 2, ∑ C : Fin 2,
    sphEndoQ04 H i z A C * (∑ D : Fin 2, M_mat C D * (-sphShearC4 H i z A D))
  let rem1 : ℝ := ∑ A : Fin 2, ∑ C : Fin 2, sphEndoQ04 H i z A C * err_γ A C
  let rem2 : ℝ := ∑ A : Fin 2, ∑ C : Fin 2,
    sphEndoQ04 H i z A C * (∑ D : Fin 2, M_mat C D *
      (sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
        sphShearC4 H i z A D))
  have htotal_split : (∑ A : Fin 2, ∑ C : Fin 2,
      sphEndoQ04 H i z A C *
        sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostR4 B H i r C) z) =
      princ + rem1 + rem2 := by
    have hrew : (∑ A : Fin 2, ∑ C : Fin 2,
        sphEndoQ04 H i z A C *
          sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostR4 B H i r C) z) =
      ∑ A : Fin 2, ∑ C : Fin 2,
        sphEndoQ04 H i z A C *
          (err_γ A C + ∑ D : Fin 2, M_mat C D *
            sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z) :=
      Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by rw [hdR_decomp A C]
    rw [hrew]
    dsimp [princ, rem1, rem2]
    simp only [Fin.sum_univ_two]; ring
  have hprinc_lo : (Real.sqrt (1 + N_z) - 1) / ((1 + q) * Real.sqrt (1 + q)) ≤ princ := by
    let Cu : Fin 2 → ℝ := fun A => ∑ D : Fin 2, sphShearC4 H i z A D * uZ D
    have hp_eq : princ =
        ((N_z * (1 + q) - (∑ A : Fin 2, ∑ D : Fin 2, mat2Inv (γ_mat2 H i z) A D * Cu A * Cu D)) /
          ((1 + q) * Real.sqrt (1 + q))) / Real.sqrt (1 + N_z) := by
      have hγi10 : mat2Inv (γ_mat2 H i z) 1 0 = mat2Inv (γ_mat2 H i z) 0 1 := by
        simpa using congrArg (fun M => M 0 1) hγi_sym
      have hC10 : sphShearC4 H i z 1 0 = sphShearC4 H i z 0 1 := by
        simpa using congrArg (fun M => M 0 1) hC_sym
      dsimp [princ, sphEndoQ04, M_mat, N_z, mat2NormSq, Cu, uZ, u_fn]
      simp only [Fin.sum_univ_two, hγi10, hC10]
      field_simp [h1q_pos.ne', hsq1q_pos.ne', hsq1N_pos.ne']
      ring
    rw [hp_eq]
    have hcs : (∑ A : Fin 2, ∑ D : Fin 2, mat2Inv (γ_mat2 H i z) A D * Cu A * Cu D) ≤ q * N_z :=
      hparseval (sphShearC4 H i z) Z hC_sym
    have hnum_ge : N_z ≤
        N_z * (1 + q) - (∑ A : Fin 2, ∑ D : Fin 2, mat2Inv (γ_mat2 H i z) A D * Cu A * Cu D) := by
      linarith only [hcs]
    have hN_ge_sq : Real.sqrt (1 + N_z) - 1 ≤ N_z / Real.sqrt (1 + N_z) := by
      rw [le_div_iff₀ hsq1N_pos, sub_mul, Real.mul_self_sqrt h1N_pos.le, one_mul]
      have hge1 : 1 ≤ Real.sqrt (1 + N_z) :=
        Real.one_le_sqrt.mpr (by linarith only [hN_nn])
      linarith only [hge1]
    calc (Real.sqrt (1 + N_z) - 1) / ((1 + q) * Real.sqrt (1 + q))
        ≤ (N_z / Real.sqrt (1 + N_z)) / ((1 + q) * Real.sqrt (1 + q)) :=
          div_le_div_of_nonneg_right hN_ge_sq (mul_pos h1q_pos hsq1q_pos).le
      _ = (N_z / ((1 + q) * Real.sqrt (1 + q))) / Real.sqrt (1 + N_z) := by ring
      _ ≤ ((N_z * (1 + q) - (∑ A : Fin 2, ∑ D : Fin 2, mat2Inv (γ_mat2 H i z) A D * Cu A * Cu D)) /
            ((1 + q) * Real.sqrt (1 + q))) / Real.sqrt (1 + N_z) :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hnum_ge (mul_pos h1q_pos hsq1q_pos).le)
            hsq1N_pos.le
  have hdg_nn := extMetricDerivSum4_nonneg g_ext B.c w
  have hrem1_b : |rem1| ≤ 4 * C_Q0 * c_e1 * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w) := by
    have hm : ∀ A C : Fin 2, |sphEndoQ04 H i z A C * err_γ A C| ≤ C_Q0 * (c_e1 * (1 + Real.sqrt q)) := by
      intro A C; rw [abs_mul]
      exact mul_le_mul (hQ0_b A C) (herr_γ_b A C) (abs_nonneg _) hCQ0_pos.le
    have hsum : |rem1| ≤ 4 * C_Q0 * c_e1 * (1 + Real.sqrt q) := by
      dsimp [rem1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ A : Fin 2, |∑ C : Fin 2, sphEndoQ04 H i z A C * err_γ A C|)
          ≤ ∑ _A : Fin 2, ∑ _C : Fin 2, (C_Q0 * (c_e1 * (1 + Real.sqrt q))) :=
            Finset.sum_le_sum fun A _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => hm A C)
        _ = 4 * C_Q0 * c_e1 * (1 + Real.sqrt q) := by simp only [Fin.sum_univ_two]; ring
    exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith only [hdg_nn]) (by positivity))
  have hrem2_b : |rem2| ≤
      8 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w) := by
    have hrat_le : (1 + q + extMetricDerivSum4 g_ext B.c w) / Real.sqrt (1 + q) ≤
        1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w := by
      have hge1 : 1 ≤ Real.sqrt (1 + q) := Real.one_le_sqrt.mpr (by linarith only [hq_nn])
      have hdg_div : extMetricDerivSum4 g_ext B.c w / Real.sqrt (1 + q) ≤
          extMetricDerivSum4 g_ext B.c w := div_le_self hdg_nn hge1
      have h1q_div : (1 + q) / Real.sqrt (1 + q) = Real.sqrt (1 + q) := by
        rw [div_eq_iff hsq1q_pos.ne', Real.mul_self_sqrt h1q_pos.le]
      rw [add_div, h1q_div]
      linarith only [hsq1q_le, hdg_div]
    have hm : ∀ A C D : Fin 2,
        |M_mat C D * (sphDirDeriv4 (sphScreenLift4 B H i z A)
          (fun r => sphBoostZ4 B H i r D) z + sphShearC4 H i z A D)| ≤
        c_M * C_vel * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w) := by
      intro A C D; rw [abs_mul]
      calc |M_mat C D| * |sphDirDeriv4 (sphScreenLift4 B H i z A)
              (fun r => sphBoostZ4 B H i r D) z + sphShearC4 H i z A D|
          ≤ (c_M / Real.sqrt (1 + q)) * (C_vel * (1 + q + extMetricDerivSum4 g_ext B.c w)) :=
            mul_le_mul (hM_b C D) (hdZ_SA A D) (abs_nonneg _)
              (div_nonneg hc_M_nn hsq1q_pos.le)
        _ = c_M * C_vel * ((1 + q + extMetricDerivSum4 g_ext B.c w) / Real.sqrt (1 + q)) := by
            ring
        _ ≤ c_M * C_vel * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w) :=
            mul_le_mul_of_nonneg_left hrat_le (mul_nonneg hc_M_nn hCvel_pos.le)
    have hm2 : ∀ A C : Fin 2,
        |sphEndoQ04 H i z A C * (∑ D : Fin 2, M_mat C D *
          (sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
            sphShearC4 H i z A D))| ≤
        2 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w) := by
      intro A C; rw [abs_mul]
      have hd_sum : |∑ D : Fin 2, M_mat C D *
          (sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
            sphShearC4 H i z A D)| ≤
          2 * (c_M * C_vel * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w)) := by
        rw [Fin.sum_univ_two]
        refine (abs_add_le _ _).trans ?_
        have b0 := hm A C 0; have b1 := hm A C 1
        linarith only [b0, b1]
      calc |sphEndoQ04 H i z A C| * _
          ≤ C_Q0 * (2 * (c_M * C_vel * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w))) :=
            mul_le_mul (hQ0_b A C) hd_sum (abs_nonneg _) hCQ0_pos.le
        _ = 2 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w) := by
            ring
    dsimp [rem2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ A : Fin 2, |∑ C : Fin 2, sphEndoQ04 H i z A C * (∑ D : Fin 2, M_mat C D *
            (sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
              sphShearC4 H i z A D))|)
        ≤ ∑ _A : Fin 2, ∑ _C : Fin 2,
            (2 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w)) :=
          Finset.sum_le_sum fun A _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => hm2 A C)
      _ = 8 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w) := by
          simp only [Fin.sum_univ_two]; ring
  rw [htotal_split]
  have hr1 := neg_le_abs rem1
  have hr2 := neg_le_abs rem2
  have h1_extra : 0 ≤ 1 * (1 + Real.sqrt q + extMetricDerivSum4 g_ext B.c w) := by
    linarith [Real.sqrt_nonneg q, hdg_nn]
  dsimp [C_R]
  linarith only [hprinc_lo, hr1, hr2, hrem1_b, hrem2_b, h1_extra]

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `sphBoxedWeightW4` and `sphBoxedWeightW4 * sphCurrentU4 · α`
at every point of `collarTransitionPhi4 B H i '' collarUnderGraphOpen4 B H i`. -/
lemma contDiffAt_sphBoxedWeightW4_mul_sphCurrentU4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {χ_ug : Vec4 → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_ug)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_y bT_lo bT_hi : ℝ}
    (hδ_u : 0 < δ_u) (hδ_y : 0 < δ_y)
    {z : Vec4} (hz_img : z ∈ collarTransitionPhi4 B H i '' collarUnderGraphOpen4 B H i) :
    let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y bT_lo bT_hi
    ContDiffAt ℝ (⊤ : ℕ∞) Wb z ∧
    ∀ α : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Wb r * sphCurrentU4 B H i r α) z := by
  intro Wb
  obtain ⟨_, hV_open, _, _, _, _, _, _, _, hΦ_inv_smooth, _, _⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  obtain ⟨_, hbT_cd, _, _, _, _, _, _, hU_cd, hρ_cd⟩ :=
    contDiffAt_sphCurrent_fields4 hc0 B H i hz_img
  obtain ⟨hbox_cd, _, _, _, _, _, _⟩ :=
    dnBoxCutoffUTheta4_properties (u_0 := u_0) (θ_0 := θ_0) hδ_u hδ_y
  have hΦ_inv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (collarTransitionPhiInv4 B H i) z :=
    hΦ_inv_smooth.contDiffAt (hV_open.mem_nhds hz_img)
  have hf1 : ContDiffAt ℝ (⊤ : ℕ∞) (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_y) z := hbox_cd.contDiffAt
  have hf2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => χ_ug (collarTransitionPhiInv4 B H i r)) z :=
    hχ_cd.contDiffAt.comp z hΦ_inv_cd
  have hf3 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r => boostWindowCutoff4 bT_lo bT_hi (sphLapseBT4 B H i r)) z :=
    (contDiff_boostWindowCutoff4 bT_lo bT_hi).contDiffAt.comp z hbT_cd
  have hWb_cd : ContDiffAt ℝ (⊤ : ℕ∞) Wb z := ((hf1.mul hf2).mul hf3).mul hρ_cd
  exact ⟨hWb_cd, fun α => hWb_cd.mul (hU_cd α)⟩

/-- Helper expanding `(fderiv ℝ f w) (fderiv ℝ g z v)` into `Vec4` coordinate partial derivatives. -/
private lemma pderiv4_comp_vec4_apply
    {f : Vec4 → ℝ} {g : Vec4 → Vec4} {z : Vec4}
    (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℝ g z) (β : Fin 4) :
    pderiv4 β (fun r => f (g r)) z =
      ∑ ν : Fin 4, pderiv4 ν f (g z) * pderiv4 β (fun r => g r ν) z := by
  have hcomp : HasFDerivAt (fun r => f (g r)) ((fderiv ℝ f (g z)).comp (fderiv ℝ g z)) z :=
    hf.hasFDerivAt.comp z hg.hasFDerivAt
  unfold pderiv4
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  let u : Vec4 := fderiv ℝ g z (basisVec4 β)
  have hu_coord : ∀ ν : Fin 4, u ν = fderiv ℝ (fun r => g r ν) z (basisVec4 β) := by
    intro ν
    have hpr : HasFDerivAt (fun q : Vec4 => q ν) (EuclideanSpace.proj (𝕜 := ℝ) ν) (g z) :=
      (EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt
    have hc := hpr.comp z hg.hasFDerivAt
    change (EuclideanSpace.proj (𝕜 := ℝ) ν) (fderiv ℝ g z (basisVec4 β)) = _
    rw [← ContinuousLinearMap.comp_apply, ← hc.fderiv]
    rfl
  have hu_sum : u = ∑ ν : Fin 4, (u ν) • basisVec4 ν := by
    ext μ; simp [Finset.sum_apply, basisVec4_apply]
  change (fderiv ℝ f (g z)) u = _
  rw [hu_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, hu_coord ν]

open scoped Classical in
set_option maxHeartbeats 800000 in
/-- Boxed `b_v dv` screen-current divergence lower bound on `collarUnderGraphOpen4 B H i`. -/
lemma sphCurrentU4_boxed_div_lower_bound4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {v₁ : ℝ} {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_y c_0 c_γ C_H bT_lo bT_hi : ℝ}
    {h_env : ℝ → ℝ}
    (hδ_u : 0 < δ_u) (hδ_y : 0 < δ_y)
    (hc0_pos : 0 < c_0) (hc0_le : c_0 ≤ C_H)
    (hcγ_pos : 0 < c_γ) (hcγ_le : c_γ ≤ C_H)
    (hbT_lo_pos : 0 < bT_lo) (hbT_lh : bT_lo ≤ bT_hi)
    (hh_ge1 : ∀ v ∈ Set.Ico v₁ 0, 1 ≤ h_env v)
    (hstrip : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ico v₁ 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_y) →
        c_0 ≤ Ω_chart H i z ∧ Ω_chart H i z ≤ C_H ∧
        (∀ v : Fin 2 → ℝ,
          c_γ * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i z A D * v A * v D ∧
          ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i z A D * v A * v D ≤ C_H * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (∀ A : Fin 2,
          |bv_chart H i z A| ≤ C_H ∧
          |pderiv4 0 (fun r => bv_chart H i r A) z| ≤ C_H ∧
          ∀ D : Fin 2, |pderiv4 (angIdx4 D) (fun r => bv_chart H i r A) z| ≤ C_H) ∧
        (|pderiv4 0 (Ω_chart H i) z| ≤ C_H ∧
          ∀ A : Fin 2, |pderiv4 (angIdx4 A) (Ω_chart H i) z| ≤ C_H) ∧
        (∀ A D : Fin 2,
          |pderiv4 0 (fun r => γ_chart H i r A D) z| ≤ C_H ∧
          ∀ E : Fin 2, |pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z| ≤ C_H) ∧
        (∀ A D : Fin 2,
          |χ_chart H i z A D| ≤ h_env (z 1) ∧
          (∀ E : Fin 2, |pderiv4 (angIdx4 E) (fun r => χ_chart H i r A D) z| ≤ h_env (z 1)) ∧
          |pderiv4 0 (fun r => χ_chart H i r A D) z| ≤
            C_H * (1 + ∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|))) :
    ∃ C_bdiv : ℝ, 0 < C_bdiv ∧
      ∀ (χ_ug : Vec4 → ℝ) (w : Vec4),
        ContDiff ℝ (⊤ : ℕ∞) χ_ug →
        w ∈ collarUnderGraphOpen4 B H i →
        (collarTransitionPhi4 B H i w) 1 ∈ Set.Ico v₁ 0 →
        0 ≤ χ_ug w → χ_ug w ≤ 1 →
        let Φ := collarTransitionPhi4 B H i
        let z := Φ w
        let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y bT_lo bT_hi
        let inWin : Prop :=
          z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_y) ∧
          sphLapseBT4 B H i z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)
        0 ≤ Wb z ∧
        (Wb z ≠ 0 →
          Wb z ≤ 4 * C_H ^ 2 ∧
          z 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
          (z 2, z 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y) ∧
          0 ≤ sphBoostQ4 B H i z ∧
          0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) ∧
          1 + (∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|) ≤
            C_bdiv * Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) ∧
          (∀ A : Fin 2, |sphCoeffXi4 B H i z A| ≤ C_bdiv)) ∧
        (χ_ug w = 1 →
          z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) →
          (z 2, z 3) ∈ Metric.closedBall θ_0 δ_y →
          sphLapseBT4 B H i z ∈ Set.Icc bT_lo bT_hi →
          2 * c_0 * c_γ ≤ Wb z) ∧
        (inWin →
          Wb z ≤ 4 * C_H ^ 2 ∧
          0 ≤ sphBoostQ4 B H i z ∧
          sphBoostQ4 B H i z ≤ C_bdiv * pderiv4 0 (fun r => Φ r 0) w) ∧
        (Wb z *
            (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
            ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) -
          C_bdiv *
            (if inWin then
              (1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
                (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
              h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))
            else 0) ≤
        pderiv4 0 (fun r => Wb r * sphCurrentU4 B H i r 0) z +
          pderiv4 2 (fun r => Wb r * sphCurrentU4 B H i r 2) z +
          pderiv4 3 (fun r => Wb r * sphCurrentU4 B H i r 3) z) := by
  classical
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hc0_pos hc0_le
  have hbT_hi_pos : 0 < bT_hi := lt_of_lt_of_le hbT_lo_pos hbT_lh
  obtain ⟨hU_open, hV_open, _, hV_sub, _, hleft, _, _, _, hΦ_inv_smooth, _, hpos_time⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  obtain ⟨c_g00, _, _, _, C_obs, hc_g00_pos, _, _, _, hC_obs_pos, hobs_all⟩ :=
    sph_observer_and_jacobian_bounds4 hc0 B H i hc0_pos hc0_le hcγ_pos hcγ_le
  obtain ⟨C_kosz, hCk_pos, hkosz_all⟩ :=
    sph_four_koszul_bounds4 hc0 B H i hc0_pos hc0_le hcγ_pos hcγ_le
  obtain ⟨C_Q0, hCQ0_pos, hQ0_all⟩ :=
    sphEndoQ04_bounds_and_pderiv4 H i hc0_pos hc0_le hcγ_pos hcγ_le
  let C_vel : ℝ := C_kosz * (1 + 4 / bT_lo ^ 2 + 2 / bT_lo)
  have hCvel_pos : 0 < C_vel := by dsimp [C_vel]; positivity
  obtain ⟨C_R, hCR_pos, hR_coerc⟩ :=
    sphBoostR4_principal_coercivity4 hc0 B H i hc0_pos hc0_le hcγ_pos hcγ_le hCQ0_pos hCvel_pos
  obtain ⟨hbox_cd, hbox_Icc, hbox_one, hbox_supp, C_box, hC_box_nn, hbox_pd⟩ :=
    dnBoxCutoffUTheta4_properties (u_0 := u_0) (θ_0 := θ_0) hδ_u hδ_y
  -- Bound derivative of boostWindowCutoff4 on compact interval [bT_lo / 2, 2 * bT_hi]
  have hdχb_cont : Continuous (deriv (boostWindowCutoff4 bT_lo bT_hi)) :=
    (contDiff_boostWindowCutoff4 bT_lo bT_hi).continuous_deriv (by simp)
  obtain ⟨C_χb_raw, hC_χb_raw⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (bT_lo / 2) (2 * bT_hi)) hdχb_cont.continuousOn
  let C_χb : ℝ := max C_χb_raw 0
  have hC_χb_nn : 0 ≤ C_χb := le_max_right _ _
  have hdχb_le : ∀ t ∈ Set.Icc (bT_lo / 2) (2 * bT_hi),
      |deriv (boostWindowCutoff4 bT_lo bT_hi) t| ≤ C_χb := fun t ht =>
    (Real.norm_eq_abs _ ▸ hC_χb_raw t ht).trans (le_max_left _ _)
  let c_inv : ℝ := 2 * C_H / c_γ ^ 2
  let c_dρ : ℝ := 12 * C_H ^ 2 + 24 * C_H ^ 3 / c_γ
  let ρ_hi : ℝ := 4 * C_H ^ 2
  let c_R_hi : ℝ := 2 * c_inv * C_kosz
  let C_Xi : ℝ := 2 * C_Q0 * c_R_hi
  let B_SA0 : ℝ := 1 + C_kosz
  let C_dW : ℝ := ρ_hi * C_box * B_SA0 + ρ_hi * C_obs +
    ρ_hi * C_χb * (2 * bT_hi) * C_kosz + C_box * 0 + c_dρ * B_SA0
  let C_bdiv : ℝ := 1 + C_Q0 + C_Xi + (4 / bT_lo) +
    ρ_hi * C_R + 4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) +
    2 * C_Xi * C_dW + 2 * ρ_hi * C_Xi * C_kosz
  have hc_inv_nn : 0 ≤ c_inv := by dsimp [c_inv]; positivity
  have hc_dρ_nn : 0 ≤ c_dρ := by dsimp [c_dρ]; positivity
  have hρ_hi_nn : 0 ≤ ρ_hi := by dsimp [ρ_hi]; positivity
  have hc_R_hi_nn : 0 ≤ c_R_hi := by dsimp [c_R_hi]; positivity
  have hC_Xi_nn : 0 ≤ C_Xi := by dsimp [C_Xi]; positivity
  have hC_dW_nn : 0 ≤ C_dW := by dsimp [C_dW]; positivity
  have hCbdiv_pos : 0 < C_bdiv := by dsimp [C_bdiv]; positivity
  refine ⟨C_bdiv, hCbdiv_pos, ?_⟩
  intro χ_ug w hχ_cd hw hz1 hχ_nn hχ_le1 Φ z Wb inWin
  let Φ_inv := collarTransitionPhiInv4 B H i
  have hz_img : z ∈ Φ '' collarUnderGraphOpen4 B H i := ⟨w, hw, rfl⟩
  have hz_t : z ∈ (collarChart4 H i).target := hV_sub hz_img
  have hΦ_inv_raw : collarTransitionPhiInv4 B H i z = w := hleft w hw
  have hΦ_inv_z : Φ_inv z = w := hΦ_inv_raw
  have hMv_ge1 : 1 ≤ h_env (z 1) := hh_ge1 (z 1) hz1
  have hΩ_pos_pt : 0 < Ω_chart H i z := Ω_chart_pos H i hz_t
  have hdet_pos_pt : 0 < (γ_mat2 H i z).det := (sph_mat2Inv_pos_semidef H i hz_t).1
  have hρ_nn_pt : 0 ≤ sphDensity4 H i z := by
    unfold sphDensity4; positivity
  have hf1_Icc := hbox_Icc z
  have hf3_Icc := boostWindowCutoff4_mem_Icc bT_lo bT_hi (sphLapseBT4 B H i z)
  have hWb_nn : 0 ≤ Wb z := by
    dsimp [Wb, sphBoxedWeightW4]
    rw [hΦ_inv_raw]
    exact mul_nonneg (mul_nonneg (mul_nonneg hf1_Icc.1 hχ_nn) hf3_Icc.1) hρ_nn_pt
  -- Helper: if Wb z ≠ 0, then inWin holds!
  have hinWin_of_Wb_ne : Wb z ≠ 0 →
      z 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
      (z 2, z 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y) ∧
      inWin := by
    intro hne
    have hf1_ne : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_y z ≠ 0 := by
      intro h0; apply hne; dsimp [Wb, sphBoxedWeightW4]; rw [h0]; ring
    have hf3_ne : boostWindowCutoff4 bT_lo bT_hi (sphLapseBT4 B H i z) ≠ 0 := by
      intro h0; apply hne; dsimp [Wb, sphBoxedWeightW4]; rw [h0]; ring
    obtain ⟨hu2, hy32⟩ := hbox_supp z hf1_ne
    have hbT_in : sphLapseBT4 B H i z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) := by
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        exact hf3_ne (boostWindowCutoff4_eq_zero_of_le hbT_lo_pos hlt.le)
      · by_contra hgt; push Not at hgt
        exact hf3_ne (boostWindowCutoff4_eq_zero_of_ge hbT_hi_pos hgt.le)
    refine ⟨hu2, hy32, ⟨by linarith only [hu2.1, hδ_u], by linarith only [hu2.2, hδ_u]⟩,
      Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hy32, hbT_in⟩
  -- Strip consequences whenever inWin holds
  have hinWin_props : inWin →
      Wb z ≤ 4 * C_H ^ 2 ∧
      0 ≤ sphBoostQ4 B H i z ∧
      0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) ∧
      1 + (∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|) ≤
        C_bdiv * Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) ∧
      (∀ A : Fin 2, |sphCoeffXi4 B H i z A| ≤ C_Xi ∧ |sphCoeffXi4 B H i z A| ≤ C_bdiv) ∧
      sphBoostQ4 B H i z ≤ C_bdiv * pderiv4 0 (fun r => Φ r 0) w := by
    intro ⟨hu3, hy2, hbT_win⟩
    have hu4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
      ⟨by linarith only [hu3.1, hδ_u], by linarith only [hu3.2, hδ_u]⟩
    have hy4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_y) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hy2
    obtain ⟨hΩ_lo, hΩ_hi, hγ_b, hbv_b, hdΩ_b, hdγ_b, hχ_b⟩ := hstrip z hu4 hz1 hy4
    obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ :=
      sph_mat2Inv_and_density_dirDeriv4 H i hz_t hc0_pos hc0_le hcγ_pos hcγ_le
        hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b
    obtain ⟨hbT_pos, hq_nn, hg00_lo, _, _, _, _, _, _, _, _⟩ :=
      hobs_all w hw hΩ_lo hΩ_hi hγ_b
    obtain ⟨_, hZ_b, _, _, _⟩ :=
      hkosz_all w hw hΩ_lo hΩ_hi hγ_b hbv_b hdΩ_b hdγ_b
    obtain ⟨_, hN_nn, h1Sχ_Q0, hQ0_pt⟩ :=
      hQ0_all z hz_t hMv_ge1 hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b hχ_b
    have hγ_sym : (γ_mat2 H i z).IsSymm := by
      ext A D; simp [γ_mat2, Matrix.transpose_apply, γ_chart_symm H i z D A]
    obtain ⟨_, _, _, _, _, _, _, _, hγi_entry, _⟩ :=
      mat2Inv_properties hγ_sym hcγ_pos hcγ_le hγ_b
    have hWb_hi : Wb z ≤ 4 * C_H ^ 2 := by
      dsimp [Wb, sphBoxedWeightW4]; rw [hΦ_inv_raw]
      have hprod1 : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_y z * χ_ug w *
          boostWindowCutoff4 bT_lo bT_hi (sphLapseBT4 B H i z) ≤ 1 := by
        calc _ ≤ 1 * 1 * 1 :=
              mul_le_mul (mul_le_mul hf1_Icc.2 hχ_le1 hχ_nn zero_le_one) hf3_Icc.2
                hf3_Icc.1 (by norm_num)
          _ = 1 := by ring
      calc _ ≤ 1 * (4 * C_H ^ 2) :=
            mul_le_mul hprod1 hρ_hi hρ_nn_pt zero_le_one
        _ = 4 * C_H ^ 2 := one_mul _
    have hCQ0_le : C_Q0 ≤ C_bdiv := by
      dsimp [C_bdiv]; linarith only [hC_Xi_nn, show 0 ≤ 4 / bT_lo by positivity,
        show 0 ≤ ρ_hi * C_R by positivity,
        show 0 ≤ 4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) by positivity,
        show 0 ≤ 2 * C_Xi * C_dW by positivity,
        show 0 ≤ 2 * ρ_hi * C_Xi * C_kosz by positivity]
    have h1Sχ_le : 1 + (∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|) ≤
        C_bdiv * Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) :=
      h1Sχ_Q0.trans (mul_le_mul_of_nonneg_right hCQ0_le (Real.sqrt_nonneg _))
    have hR_abs : ∀ C : Fin 2, |sphBoostR4 B H i z C| ≤ c_R_hi := by
      intro C
      unfold sphBoostR4
      have hsq1q_pos : 0 < Real.sqrt (1 + sphBoostQ4 B H i z) :=
        Real.sqrt_pos.mpr (by linarith only [hq_nn])
      rw [abs_div, abs_of_pos hsq1q_pos, div_le_iff₀ hsq1q_pos, Fin.sum_univ_two]
      have hsq_le : Real.sqrt (sphBoostQ4 B H i z) ≤ Real.sqrt (1 + sphBoostQ4 B H i z) :=
        Real.sqrt_le_sqrt (by linarith only [])
      have m : ∀ D : Fin 2,
          |mat2Inv (γ_mat2 H i z) C D * sphBoostZ4 B H i z D| ≤
            c_inv * (C_kosz * Real.sqrt (1 + sphBoostQ4 B H i z)) := by
        intro D; rw [abs_mul]
        exact mul_le_mul (hγi_entry C D)
          ((hZ_b D).trans (mul_le_mul_of_nonneg_left hsq_le hCk_pos.le))
          (abs_nonneg _) hc_inv_nn
      refine (abs_add_le _ _).trans ?_
      have b0 := m 0; have b1 := m 1
      dsimp [c_R_hi]; linarith only [b0, b1]
    have hXi_abs : ∀ A : Fin 2, |sphCoeffXi4 B H i z A| ≤ C_Xi ∧
        |sphCoeffXi4 B H i z A| ≤ C_bdiv := by
      intro A
      have h1 : |sphCoeffXi4 B H i z A| ≤ C_Xi := by
        unfold sphCoeffXi4; rw [Fin.sum_univ_two]
        have m : ∀ C : Fin 2, |sphEndoQ04 H i z A C * sphBoostR4 B H i z C| ≤ C_Q0 * c_R_hi := by
          intro C; rw [abs_mul]
          exact mul_le_mul (hQ0_pt A C).2.1 (hR_abs C) (abs_nonneg _) hCQ0_pos.le
        refine (abs_add_le _ _).trans ?_
        have b0 := m 0; have b1 := m 1
        dsimp [C_Xi]; linarith only [b0, b1]
      refine ⟨h1, h1.trans ?_⟩
      dsimp [C_bdiv]; linarith only [hCQ0_pos, show 0 ≤ 4 / bT_lo by positivity,
        show 0 ≤ ρ_hi * C_R by positivity,
        show 0 ≤ 4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) by positivity,
        show 0 ≤ 2 * C_Xi * C_dW by positivity,
        show 0 ≤ 2 * ρ_hi * C_Xi * C_kosz by positivity]
    have hq_le_v0 : sphBoostQ4 B H i z ≤ C_bdiv * pderiv4 0 (fun r => Φ r 0) w := by
      have hv0_eq : sphVel4 B H i z 0 = pderiv4 0 (fun r => Φ r 0) w := by
        unfold sphVel4; rw [hΦ_inv_raw]
      have hv0_pos : 0 < pderiv4 0 (fun r => Φ r 0) w := (hpos_time w hw).1
      have h1 : (sphLapseBT4 B H i z) ^ 2 * sphBoostQ4 B H i z ≤
          2 * sphLapseBT4 B H i z * pderiv4 0 (fun r => Φ r 0) w := by
        rw [← hv0_eq]; linarith only [hg00_lo, hc_g00_pos]
      have h2 : sphLapseBT4 B H i z * sphBoostQ4 B H i z ≤
          2 * pderiv4 0 (fun r => Φ r 0) w := by
        have hm := le_of_mul_le_mul_left
          (show sphLapseBT4 B H i z * (sphLapseBT4 B H i z * sphBoostQ4 B H i z) ≤
            sphLapseBT4 B H i z * (2 * pderiv4 0 (fun r => Φ r 0) w) by
            linarith only [h1]) hbT_pos
        exact hm
      have h3 : (bT_lo / 2) * sphBoostQ4 B H i z ≤ 2 * pderiv4 0 (fun r => Φ r 0) w :=
        (mul_le_mul_of_nonneg_right hbT_win.1 hq_nn).trans h2
      have h4 : sphBoostQ4 B H i z ≤ (4 / bT_lo) * pderiv4 0 (fun r => Φ r 0) w := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hbT_lo_pos]
        linarith only [h3]
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ hv0_pos.le)
      dsimp [C_bdiv]; linarith only [hCQ0_pos, hC_Xi_nn,
        show 0 ≤ ρ_hi * C_R by positivity,
        show 0 ≤ 4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) by positivity,
        show 0 ≤ 2 * C_Xi * C_dW by positivity,
        show 0 ≤ 2 * ρ_hi * C_Xi * C_kosz by positivity]
    exact ⟨hWb_hi, hq_nn, hN_nn, h1Sχ_le, hXi_abs, hq_le_v0⟩
  have hWb_lo_on_core : χ_ug w = 1 →
      z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) →
      (z 2, z 3) ∈ Metric.closedBall θ_0 δ_y →
      sphLapseBT4 B H i z ∈ Set.Icc bT_lo bT_hi →
      2 * c_0 * c_γ ≤ Wb z := by
    intro hχ1 hu1 hy1 hbT1
    have hu4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
      ⟨by linarith only [hu1.1, hδ_u], by linarith only [hu1.2, hδ_u]⟩
    have hy4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_y) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hy1
    obtain ⟨hΩ_lo, hΩ_hi, hγ_b, _, hdΩ_b, hdγ_b, _⟩ := hstrip z hu4 hz1 hy4
    obtain ⟨hρ_lo, _, _, _, _⟩ :=
      sph_mat2Inv_and_density_dirDeriv4 H i hz_t hc0_pos hc0_le hcγ_pos hcγ_le
        hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b
    dsimp [Wb, sphBoxedWeightW4]
    rw [hbox_one z hu1 hy1, hΦ_inv_raw, hχ1,
      boostWindowCutoff4_eq_one hbT_lo_pos hbT_lh hbT1]
    linarith only [hρ_lo]
  refine ⟨hWb_nn, ?_, hWb_lo_on_core, ?_, ?_⟩
  · intro hne
    obtain ⟨hu2, hy32, hwin⟩ := hinWin_of_Wb_ne hne
    obtain ⟨hWb_hi, hq_nn, hN_nn, h1Sχ_le, hXi_abs, _⟩ := hinWin_props hwin
    exact ⟨hWb_hi, hu2, hy32, hq_nn, hN_nn, h1Sχ_le, fun A => (hXi_abs A).2⟩
  · intro hwin
    obtain ⟨hWb_hi, hq_nn, _, _, _, hq_le_v0⟩ := hinWin_props hwin
    exact ⟨hWb_hi, hq_nn, hq_le_v0⟩
  · -- Main divergence lower bound: split on inWin
    by_cases hwin : inWin
    · simp only [hwin, ↓reduceIte]
      obtain ⟨hu3, hy2, hbT_win⟩ := hwin
      have hu4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
        ⟨by linarith only [hu3.1, hδ_u], by linarith only [hu3.2, hδ_u]⟩
      have hy4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_y) :=
        Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hy2
      obtain ⟨hΩ_lo, hΩ_hi, hγ_b, hbv_b, hdΩ_b, hdγ_b, hχ_b⟩ := hstrip z hu4 hz1 hy4
      obtain ⟨hWb_hi, hq_nn, _, _, hXi_abs, _⟩ := hinWin_props ⟨hu3, hy2, hbT_win⟩
      obtain ⟨_, hρ_hi, hρ_d, _, hmat_ρ_X⟩ :=
        sph_mat2Inv_and_density_dirDeriv4 H i hz_t hc0_pos hc0_le hcγ_pos hcγ_le
          hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hobs_S⟩ :=
        hobs_all w hw hΩ_lo hΩ_hi hγ_b
      obtain ⟨_, hZ_b, hbT_SA_b, hd0Z_b, hdZ_SA_raw⟩ :=
        hkosz_all w hw hΩ_lo hΩ_hi hγ_b hbv_b hdΩ_b hdγ_b
      obtain ⟨_, _, _, hQ0_pt⟩ :=
        hQ0_all z hz_t hMv_ge1 hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b hχ_b
      obtain ⟨hWb_cd, _⟩ :=
        contDiffAt_sphBoxedWeightW4_mul_sphCurrentU4 hc0 B H i hχ_cd hδ_u hδ_y hz_img
      obtain ⟨_, hbT_cd, hZ_cd, _, hR_cd, _, hQ0_cd, hXi_cd, _, _⟩ :=
        contDiffAt_sphCurrent_fields4 hc0 B H i hz_img
      have hWb_d : DifferentiableAt ℝ Wb z := (hWb_cd.of_le hle1).differentiableAt one_ne_zero
      have hbT_d : DifferentiableAt ℝ (sphLapseBT4 B H i) z :=
        (hbT_cd.of_le hle1).differentiableAt one_ne_zero
      have hZ_d : ∀ A : Fin 2, DifferentiableAt ℝ (fun r => sphBoostZ4 B H i r A) z :=
        fun A => ((hZ_cd A).of_le hle1).differentiableAt one_ne_zero
      have hR_d : ∀ C : Fin 2, DifferentiableAt ℝ (fun r => sphBoostR4 B H i r C) z :=
        fun C => ((hR_cd C).of_le hle1).differentiableAt one_ne_zero
      have hQ0_d : ∀ A C : Fin 2, DifferentiableAt ℝ (fun r => sphEndoQ04 H i r A C) z :=
        fun A C => ((hQ0_cd A C).of_le hle1).differentiableAt one_ne_zero
      have hXi_d : ∀ A : Fin 2, DifferentiableAt ℝ (fun r => sphCoeffXi4 B H i r A) z :=
        fun A => ((hXi_cd A).of_le hle1).differentiableAt one_ne_zero
      -- Boost window simplifies Bound 2 and Bound 5 with C_vel
      have hCk_le_Cvel : C_kosz ≤ C_vel := by
        dsimp [C_vel]
        have h1 : 0 ≤ C_kosz * (4 / bT_lo ^ 2 + 2 / bT_lo) := by positivity
        linarith only [h1]
      have hZ_b_vel : ∀ A : Fin 2,
          |sphBoostZ4 B H i z A| ≤ C_vel * Real.sqrt (sphBoostQ4 B H i z) := fun A =>
        (hZ_b A).trans (mul_le_mul_of_nonneg_right hCk_le_Cvel (Real.sqrt_nonneg _))
      have hdZ_SA_vel : ∀ A D : Fin 2,
          |sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
            sphShearC4 H i z A D| ≤
            C_vel * (1 + sphBoostQ4 B H i z + extMetricDerivSum4 g_ext B.c w) := by
        intro A D
        have hbT_pos : 0 < sphLapseBT4 B H i z :=
          lt_of_lt_of_le (half_pos hbT_lo_pos) hbT_win.1
        have hinv_le : (sphLapseBT4 B H i z)⁻¹ ≤ 2 / bT_lo := by
          have h := inv_anti₀ (half_pos hbT_lo_pos) hbT_win.1
          rwa [inv_div] at h
        have hinv2_le : (sphLapseBT4 B H i z)⁻¹ ^ 2 ≤ 4 / bT_lo ^ 2 := by
          calc (sphLapseBT4 B H i z)⁻¹ ^ 2 ≤ (2 / bT_lo) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hbT_pos.le) hinv_le 2
            _ = 4 / bT_lo ^ 2 := by ring
        have hdg_nn := extMetricDerivSum4_nonneg g_ext B.c w
        have hraw_z : |sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostZ4 B H i r D) z +
            sphShearC4 H i z A D| ≤
            C_kosz * (1 + (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z +
              (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) := hdZ_SA_raw A D
        refine hraw_z.trans ?_
        dsimp [C_vel]
        have hm1 : C_kosz * (sphLapseBT4 B H i z)⁻¹ ^ 2 ≤ C_kosz * (4 / bT_lo ^ 2) :=
          mul_le_mul_of_nonneg_left hinv2_le hCk_pos.le
        have hm2 : C_kosz * ((sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) ≤
            C_kosz * ((2 / bT_lo) * extMetricDerivSum4 g_ext B.c w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_le hdg_nn) hCk_pos.le
        have hex : 0 ≤ C_kosz * extMetricDerivSum4 g_ext B.c w +
            C_kosz * (4 / bT_lo ^ 2) *
              (sphBoostQ4 B H i z + extMetricDerivSum4 g_ext B.c w) +
            C_kosz * (2 / bT_lo) * (1 + sphBoostQ4 B H i z) := by positivity
        have hlin : C_kosz * (1 + (sphLapseBT4 B H i z)⁻¹ ^ 2 + sphBoostQ4 B H i z +
              (sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w) +
            (C_kosz * (4 / bT_lo ^ 2) - C_kosz * (sphLapseBT4 B H i z)⁻¹ ^ 2) +
            (C_kosz * ((2 / bT_lo) * extMetricDerivSum4 g_ext B.c w) -
              C_kosz * ((sphLapseBT4 B H i z)⁻¹ * extMetricDerivSum4 g_ext B.c w)) +
            (C_kosz * extMetricDerivSum4 g_ext B.c w +
              C_kosz * (4 / bT_lo ^ 2) * (sphBoostQ4 B H i z + extMetricDerivSum4 g_ext B.c w) +
              C_kosz * (2 / bT_lo) * (1 + sphBoostQ4 B H i z)) =
            C_kosz * (1 + 4 / bT_lo ^ 2 + 2 / bT_lo) *
              (1 + sphBoostQ4 B H i z + extMetricDerivSum4 g_ext B.c w) := by ring
        linarith only [hm1, hm2, hex, hlin]
      have hprinc_R : (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
            ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) -
          C_R * (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) ≤
        ∑ A : Fin 2, ∑ C : Fin 2,
          sphEndoQ04 H i z A C *
            sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostR4 B H i r C) z :=
        hR_coerc w hw hΩ_lo hΩ_hi hγ_b hdΩ_b hdγ_b
          (fun A C => (hQ0_pt A C).2.1) hq_nn hZ_b_vel hdZ_SA_vel
      -- Exact algebraic decomposition of ∂_0(Wb U⁰) + ∂_2(Wb U²) + ∂_3(Wb U³)
      have hdiv_id :
          pderiv4 0 (fun r => Wb r * sphCurrentU4 B H i r 0) z +
            pderiv4 2 (fun r => Wb r * sphCurrentU4 B H i r 2) z +
            pderiv4 3 (fun r => Wb r * sphCurrentU4 B H i r 3) z =
          Wb z * (∑ A : Fin 2, ∑ C : Fin 2,
            sphEndoQ04 H i z A C *
              sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostR4 B H i r C) z) +
          Wb z * (∑ A : Fin 2, ∑ C : Fin 2,
            sphBoostR4 B H i z C *
              sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphEndoQ04 H i r A C) z) +
          (∑ A : Fin 2, sphCoeffXi4 B H i z A *
            sphDirDeriv4 (sphScreenLift4 B H i z A) Wb z) +
          Wb z * (∑ A : Fin 2, sphCoeffXi4 B H i z A *
            pderiv4 0 (fun r => sphBoostZ4 B H i r A) z) := by
        have hU0_fn : (fun r => Wb r * sphCurrentU4 B H i r 0) =
            fun r => (Wb r * sphCoeffXi4 B H i r 0) * sphBoostZ4 B H i r 0 +
              (Wb r * sphCoeffXi4 B H i r 1) * sphBoostZ4 B H i r 1 := by
          ext r; simp [sphCurrentU4, sphScreenLift4, Fin.sum_univ_two]; ring
        have hU2_fn : (fun r => Wb r * sphCurrentU4 B H i r 2) =
            fun r => Wb r * sphCoeffXi4 B H i r 0 := by
          ext r; simp [sphCurrentU4, sphScreenLift4]
        have hU3_fn : (fun r => Wb r * sphCurrentU4 B H i r 3) =
            fun r => Wb r * sphCoeffXi4 B H i r 1 := by
          ext r; simp [sphCurrentU4, sphScreenLift4]
        rw [hU0_fn, hU2_fn, hU3_fn]
        have hd0_split : pderiv4 0 (fun r =>
            (Wb r * sphCoeffXi4 B H i r 0) * sphBoostZ4 B H i r 0 +
            (Wb r * sphCoeffXi4 B H i r 1) * sphBoostZ4 B H i r 1) z =
            (pderiv4 0 (fun r => Wb r * sphCoeffXi4 B H i r 0) z * sphBoostZ4 B H i z 0 +
              Wb z * sphCoeffXi4 B H i z 0 * pderiv4 0 (fun r => sphBoostZ4 B H i r 0) z) +
            (pderiv4 0 (fun r => Wb r * sphCoeffXi4 B H i r 1) z * sphBoostZ4 B H i z 1 +
              Wb z * sphCoeffXi4 B H i z 1 * pderiv4 0 (fun r => sphBoostZ4 B H i r 1) z) := by
          rw [pderiv4_eq_sphDirDeriv4, sphDirDeriv4_eq_scc,
            dirDeriv4_add (e_dir4 0) ((hWb_d.fun_mul (hXi_d 0)).fun_mul (hZ_d 0))
              ((hWb_d.fun_mul (hXi_d 1)).fun_mul (hZ_d 1)),
            dirDeriv4_mul (e_dir4 0) (hWb_d.fun_mul (hXi_d 0)) (hZ_d 0),
            dirDeriv4_mul (e_dir4 0) (hWb_d.fun_mul (hXi_d 1)) (hZ_d 1)]
          simp_rw [← sphDirDeriv4_eq_scc, ← pderiv4_eq_sphDirDeriv4]
        rw [hd0_split]
        have hSA_WXi : ∀ A : Fin 2,
            pderiv4 0 (fun r => Wb r * sphCoeffXi4 B H i r A) z * sphBoostZ4 B H i z A +
              pderiv4 (angIdx4 A) (fun r => Wb r * sphCoeffXi4 B H i r A) z =
            sphDirDeriv4 (sphScreenLift4 B H i z A) Wb z * sphCoeffXi4 B H i z A +
              Wb z * (∑ C : Fin 2,
                (sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphEndoQ04 H i r A C) z *
                  sphBoostR4 B H i z C +
                sphEndoQ04 H i z A C *
                  sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostR4 B H i r C) z)) := by
          intro A
          let SA := sphScreenLift4 B H i z A
          have h1 : pderiv4 0 (fun r => Wb r * sphCoeffXi4 B H i r A) z * sphBoostZ4 B H i z A +
              pderiv4 (angIdx4 A) (fun r => Wb r * sphCoeffXi4 B H i r A) z =
              sphDirDeriv4 SA (fun r => Wb r * sphCoeffXi4 B H i r A) z := by
            fin_cases A <;> simp [SA, sphDirDeriv4, sphScreenLift4, angIdx4, Fin.sum_univ_four] <;> ring
          rw [h1, sphDirDeriv4_eq_scc, dirDeriv4_mul SA hWb_d (hXi_d A)]
          have hXi_fn : (fun r => sphCoeffXi4 B H i r A) =
              fun r => ∑ C : Fin 2, sphEndoQ04 H i r A C * sphBoostR4 B H i r C := rfl
          rw [hXi_fn, dirDeriv4_sum SA Finset.univ fun C _ => (hQ0_d A C).fun_mul (hR_d C)]
          simp only [Fin.sum_univ_two,
            dirDeriv4_mul SA (hQ0_d A 0) (hR_d 0),
            dirDeriv4_mul SA (hQ0_d A 1) (hR_d 1)]
          simp_rw [← sphDirDeriv4_eq_scc]
          ring
        have h0 := hSA_WXi 0
        have h1 := hSA_WXi 1
        dsimp [angIdx4] at h0 h1
        simp only [Fin.sum_univ_two] at h0 h1 ⊢
        linarith only [h0, h1]
      rw [hdiv_id]
      -- Bound each remainder term
      have hdg_nn := extMetricDerivSum4_nonneg g_ext B.c w
      have hsumχ_nn : 0 ≤ ∑ ν : Fin 4, |pderiv4 ν χ_ug w| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h1qdg_ge1 : 1 ≤ 1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w := by
        linarith [Real.sqrt_nonneg (sphBoostQ4 B H i z), hdg_nn]
      -- Term 1 lower bound: Wb z * (∑ Q0 * S̃_A R)
      have ht1_lo :
          Wb z * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
              ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) -
            ρ_hi * C_R * (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) ≤
          Wb z * (∑ A : Fin 2, ∑ C : Fin 2,
            sphEndoQ04 H i z A C *
              sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphBoostR4 B H i r C) z) := by
        have hm := mul_le_mul_of_nonneg_left hprinc_R hWb_nn
        have hWb_CR : Wb z * (C_R * (1 + Real.sqrt (sphBoostQ4 B H i z) +
            extMetricDerivSum4 g_ext B.c w)) ≤
            ρ_hi * C_R * (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
          have hm2 := mul_le_mul_of_nonneg_right hWb_hi
            (by positivity : 0 ≤ C_R * (1 + Real.sqrt (sphBoostQ4 B H i z) +
              extMetricDerivSum4 g_ext B.c w))
          dsimp [ρ_hi] at hm2 ⊢; linarith only [hm2]
        have hdiv_assoc : Wb z *
            ((Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
              ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z))) =
            Wb z * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
              ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) :=
          (mul_div_assoc _ _ _).symm
        linarith only [hm, hWb_CR, hdiv_assoc]
      -- Term 2 bound: |Wb z * ∑_{A, C} R^C * S̃_A(Q_0^A_C)|
      have hγ_sym : (γ_mat2 H i z).IsSymm := by
        ext A D; simp [γ_mat2, Matrix.transpose_apply, γ_chart_symm H i z D A]
      obtain ⟨_, _, _, _, _, _, _, _, hγi_entry, _⟩ :=
        mat2Inv_properties hγ_sym hcγ_pos hcγ_le hγ_b
      have hR_abs : ∀ C : Fin 2, |sphBoostR4 B H i z C| ≤ c_R_hi := by
        intro C
        unfold sphBoostR4
        have hsq1q_pos : 0 < Real.sqrt (1 + sphBoostQ4 B H i z) :=
          Real.sqrt_pos.mpr (by linarith only [hq_nn])
        rw [abs_div, abs_of_pos hsq1q_pos, div_le_iff₀ hsq1q_pos, Fin.sum_univ_two]
        have hsq_le : Real.sqrt (sphBoostQ4 B H i z) ≤ Real.sqrt (1 + sphBoostQ4 B H i z) :=
          Real.sqrt_le_sqrt (by linarith only [])
        have m : ∀ D : Fin 2,
            |mat2Inv (γ_mat2 H i z) C D * sphBoostZ4 B H i z D| ≤
              c_inv * (C_kosz * Real.sqrt (1 + sphBoostQ4 B H i z)) := by
          intro D; rw [abs_mul]
          exact mul_le_mul (hγi_entry C D)
            ((hZ_b D).trans (mul_le_mul_of_nonneg_left hsq_le hCk_pos.le))
            (abs_nonneg _) hc_inv_nn
        refine (abs_add_le _ _).trans ?_
        have b0 := m 0; have b1 := m 1
        dsimp [c_R_hi]; linarith only [b0, b1]
      have ht2_abs : |Wb z * (∑ A : Fin 2, ∑ C : Fin 2,
          sphBoostR4 B H i z C *
            sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphEndoQ04 H i r A C) z)| ≤
          4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) *
            ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
              h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))) := by
        rw [abs_mul, abs_of_nonneg hWb_nn]
        have hm : ∀ A C : Fin 2,
            |sphBoostR4 B H i z C *
              sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphEndoQ04 H i r A C) z| ≤
            c_R_hi * C_Q0 * (1 + C_kosz) *
              ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
                h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))) := by
          intro A C; rw [abs_mul]
          have hSA_Q0 : sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphEndoQ04 H i r A C) z =
              sphBoostZ4 B H i z A * pderiv4 0 (fun r => sphEndoQ04 H i r A C) z +
                pderiv4 (angIdx4 A) (fun r => sphEndoQ04 H i r A C) z := by
            fin_cases A <;> simp [sphDirDeriv4, sphScreenLift4, angIdx4, Fin.sum_univ_four]
          rw [hSA_Q0]
          have p1 : |sphBoostZ4 B H i z A * pderiv4 0 (fun r => sphEndoQ04 H i r A C) z| ≤
              C_kosz * C_Q0 * Real.sqrt (sphBoostQ4 B H i z) := by
            rw [abs_mul]
            calc _ ≤ (C_kosz * Real.sqrt (sphBoostQ4 B H i z)) * C_Q0 :=
                  mul_le_mul (hZ_b A) (hQ0_pt A C).2.2.1 (abs_nonneg _) (by positivity)
              _ = C_kosz * C_Q0 * Real.sqrt (sphBoostQ4 B H i z) := by ring
          have p2 := (hQ0_pt A C).2.2.2 A
          have hd_le : |sphBoostZ4 B H i z A * pderiv4 0 (fun r => sphEndoQ04 H i r A C) z +
              pderiv4 (angIdx4 A) (fun r => sphEndoQ04 H i r A C) z| ≤
              C_Q0 * (1 + C_kosz) *
                ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
                  h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))) := by
            refine (abs_add_le _ _).trans ?_
            have hrat_nn : 0 ≤ h_env (z 1) /
                Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) := by positivity
            have hex : 0 ≤ C_Q0 * C_kosz * (1 + extMetricDerivSum4 g_ext B.c w +
                h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))) +
                C_Q0 * (Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
              positivity
            linarith only [p1, p2, hex]
          calc |sphBoostR4 B H i z C| * _
              ≤ c_R_hi * (C_Q0 * (1 + C_kosz) *
                  ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
                    h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)))) :=
                mul_le_mul (hR_abs C) hd_le (abs_nonneg _) hc_R_hi_nn
            _ = c_R_hi * C_Q0 * (1 + C_kosz) *
                  ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
                    h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))) := by
                ring
        have hsum4 : |∑ A : Fin 2, ∑ C : Fin 2,
            sphBoostR4 B H i z C *
              sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphEndoQ04 H i r A C) z| ≤
            4 * c_R_hi * C_Q0 * (1 + C_kosz) *
              ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
                h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc (∑ A : Fin 2, |∑ C : Fin 2, sphBoostR4 B H i z C *
                  sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphEndoQ04 H i r A C) z|)
              ≤ ∑ _A : Fin 2, ∑ _C : Fin 2,
                  (c_R_hi * C_Q0 * (1 + C_kosz) *
                    ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
                      h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)))) :=
                Finset.sum_le_sum fun A _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => hm A C)
            _ = 4 * c_R_hi * C_Q0 * (1 + C_kosz) *
                  ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
                    h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))) := by
                simp only [Fin.sum_univ_two]; ring
        calc Wb z * _
            ≤ ρ_hi * (4 * c_R_hi * C_Q0 * (1 + C_kosz) *
                ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
                  h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)))) :=
              mul_le_mul hWb_hi hsum4 (abs_nonneg _) hρ_hi_nn
          _ = 4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) *
                ((1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
                  h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))) := by
              ring
      -- Term 3 bound: |∑_A ξ^A * S̃_A(Wb)|
      have hdW_SA : ∀ A : Fin 2,
          |sphDirDeriv4 (sphScreenLift4 B H i z A) Wb z| ≤
            C_dW * (1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
              (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
        intro A
        let SA := sphScreenLift4 B H i z A
        let f1 : Vec4 → ℝ := dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_y
        let f2 : Vec4 → ℝ := fun r => χ_ug (Φ_inv r)
        let f3 : Vec4 → ℝ := fun r => boostWindowCutoff4 bT_lo bT_hi (sphLapseBT4 B H i r)
        let f4 : Vec4 → ℝ := sphDensity4 H i
        have hf1_d : DifferentiableAt ℝ f1 z := (hbox_cd.differentiable (by simp)) z
        have hΦ_inv_d : DifferentiableAt ℝ Φ_inv z :=
          ((hΦ_inv_smooth.contDiffAt (hV_open.mem_nhds hz_img)).of_le hle1).differentiableAt one_ne_zero
        have hχ_d_w : DifferentiableAt ℝ χ_ug (Φ_inv z) :=
          (hχ_cd.differentiable (by simp)) (Φ_inv z)
        have hf2_d : DifferentiableAt ℝ f2 z := hχ_d_w.comp z hΦ_inv_d
        have hχb_d : DifferentiableAt ℝ (boostWindowCutoff4 bT_lo bT_hi) (sphLapseBT4 B H i z) :=
          ((contDiff_boostWindowCutoff4 bT_lo bT_hi).differentiable (by simp)) _
        have hf3_d : DifferentiableAt ℝ f3 z := hχb_d.comp z hbT_d
        have hSA1 : SA 1 = 0 := by simp [SA, sphScreenLift4]
        have hSA_b : ∀ α : Fin 4, |SA α| ≤ B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z)) := by
          intro α
          dsimp [SA, sphScreenLift4, B_SA0]
          fin_cases α
          · dsimp; have hz_a := hZ_b A
            have h1 : 0 ≤ 1 + C_kosz + Real.sqrt (sphBoostQ4 B H i z) := by positivity
            linarith only [hz_a, h1]
          · dsimp; rw [abs_zero]; positivity
          · dsimp
            have hrt := Real.sqrt_nonneg (sphBoostQ4 B H i z)
            split_ifs <;> norm_num <;> nlinarith only [hCk_pos, hrt]
          · dsimp
            have hrt := Real.sqrt_nonneg (sphBoostQ4 B H i z)
            split_ifs <;> norm_num <;> nlinarith only [hCk_pos, hrt]
        have hdf1 : |sphDirDeriv4 SA f1 z| ≤
            C_box * B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z)) := by
          unfold sphDirDeriv4
          have hm : ∀ α : Fin 4, |SA α * pderiv4 α f1 z| ≤
              (B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z))) * |pderiv4 α f1 z| := by
            intro α; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hSA_b α) (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc (∑ α : Fin 4, |SA α * pderiv4 α f1 z|)
              ≤ ∑ α : Fin 4, (B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z))) * |pderiv4 α f1 z| :=
                Finset.sum_le_sum fun α _ => hm α
            _ = (B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z))) *
                  (∑ α : Fin 4, |pderiv4 α f1 z|) := (Finset.mul_sum _ _ _).symm
            _ ≤ (B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z))) * C_box :=
                mul_le_mul_of_nonneg_left (hbox_pd z).2 (by positivity)
            _ = C_box * B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z)) := by ring
        have hdf2 : |sphDirDeriv4 SA f2 z| ≤ C_obs * (∑ ν : Fin 4, |pderiv4 ν χ_ug w|) := by
          have hexp : sphDirDeriv4 SA f2 z =
              ∑ ν : Fin 4, pderiv4 ν χ_ug w *
                (∑ β : Fin 4, pderiv4 β (fun r => Φ_inv r ν) z * SA β) := by
            unfold sphDirDeriv4
            have h β : pderiv4 β f2 z =
                ∑ ν : Fin 4, pderiv4 ν χ_ug w * pderiv4 β (fun r => Φ_inv r ν) z := by
              have hc := pderiv4_comp_vec4_apply hχ_d_w hΦ_inv_d β
              rwa [hΦ_inv_z] at hc
            simp_rw [h]
            simp only [Fin.sum_univ_four]; ring
          rw [hexp]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc (∑ ν : Fin 4, |pderiv4 ν χ_ug w *
                  (∑ β : Fin 4, pderiv4 β (fun r => Φ_inv r ν) z * SA β)|)
              ≤ ∑ ν : Fin 4, (∑ μ : Fin 4, |pderiv4 μ χ_ug w|) *
                  |∑ β : Fin 4, pderiv4 β (fun r => Φ_inv r ν) z * SA β| := by
                refine Finset.sum_le_sum fun ν _ => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (Finset.single_le_sum (f := fun μ : Fin 4 => |pderiv4 μ χ_ug w|)
                    (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)) (abs_nonneg _)
            _ = (∑ μ : Fin 4, |pderiv4 μ χ_ug w|) *
                  (∑ ν : Fin 4, |∑ β : Fin 4, pderiv4 β (fun r => Φ_inv r ν) z * SA β|) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (∑ μ : Fin 4, |pderiv4 μ χ_ug w|) * C_obs :=
                mul_le_mul_of_nonneg_left (hobs_S A) hsumχ_nn
            _ = C_obs * (∑ ν : Fin 4, |pderiv4 ν χ_ug w|) := mul_comm _ _
        have hdf3 : |sphDirDeriv4 SA f3 z| ≤
            C_χb * (2 * bT_hi) * C_kosz *
              (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
          have hexp : sphDirDeriv4 SA f3 z =
              deriv (boostWindowCutoff4 bT_lo bT_hi) (sphLapseBT4 B H i z) *
                sphDirDeriv4 SA (sphLapseBT4 B H i) z := by
            unfold sphDirDeriv4
            have h β : pderiv4 β f3 z =
                deriv (boostWindowCutoff4 bT_lo bT_hi) (sphLapseBT4 B H i z) *
                  pderiv4 β (sphLapseBT4 B H i) z := by
              unfold pderiv4
              have hc := hχb_d.hasDerivAt.comp_hasFDerivAt z hbT_d.hasFDerivAt
              change (fderiv ℝ (boostWindowCutoff4 bT_lo bT_hi ∘ sphLapseBT4 B H i) z)
                (basisVec4 β) = _
              rw [hc.fderiv, smul_apply, smul_eq_mul]
            simp_rw [h, ← mul_assoc, mul_comm (SA _) (deriv _ _), mul_assoc, ← Finset.mul_sum]
          rw [hexp, abs_mul]
          have hm1 : |sphDirDeriv4 SA (sphLapseBT4 B H i) z| ≤
              (2 * bT_hi) * C_kosz *
                (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
            refine (hbT_SA_b A).trans ?_
            calc C_kosz * sphLapseBT4 B H i z *
                  (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w)
                ≤ C_kosz * (2 * bT_hi) *
                    (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hbT_win.2 hCk_pos.le) (by linarith only [h1qdg_ge1])
              _ = (2 * bT_hi) * C_kosz *
                    (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by ring
          calc |deriv (boostWindowCutoff4 bT_lo bT_hi) (sphLapseBT4 B H i z)| * _
              ≤ C_χb * ((2 * bT_hi) * C_kosz *
                  (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w)) :=
                mul_le_mul (hdχb_le _ hbT_win) hm1 (abs_nonneg _) hC_χb_nn
            _ = C_χb * (2 * bT_hi) * C_kosz *
                  (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by ring
        have hdf4 : |sphDirDeriv4 SA f4 z| ≤
            c_dρ * B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z)) := by
          have h := (hmat_ρ_X SA hSA1 (by dsimp [B_SA0]; positivity) hSA_b).2
          dsimp [c_dρ]; linarith only [h]
        have hWb_prod : Wb = fun r => ((f1 r * f2 r) * f3 r) * f4 r := rfl
        rw [sphDirDeriv4_eq_scc, hWb_prod,
          dirDeriv4_mul SA ((hf1_d.fun_mul hf2_d).fun_mul hf3_d) hρ_d,
          dirDeriv4_mul SA (hf1_d.fun_mul hf2_d) hf3_d,
          dirDeriv4_mul SA hf1_d hf2_d]
        simp_rw [← sphDirDeriv4_eq_scc]
        have hf2_Icc : 0 ≤ f2 z ∧ f2 z ≤ 1 := by dsimp [f2]; rw [hΦ_inv_z]; exact ⟨hχ_nn, hχ_le1⟩
        have p1 : |sphDirDeriv4 SA f1 z * f2 z * f3 z * f4 z| ≤
            ρ_hi * C_box * B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hf2_Icc.1,
            abs_of_nonneg hf3_Icc.1, abs_of_nonneg hρ_nn_pt]
          have h234 : f2 z * f3 z * f4 z ≤ ρ_hi := by
            calc f2 z * f3 z * f4 z ≤ 1 * 1 * ρ_hi :=
                  mul_le_mul (mul_le_mul hf2_Icc.2 hf3_Icc.2 hf3_Icc.1 zero_le_one) hρ_hi
                    hρ_nn_pt (by norm_num)
              _ = ρ_hi := by ring
          calc |sphDirDeriv4 SA f1 z| * f2 z * f3 z * f4 z
              = |sphDirDeriv4 SA f1 z| * (f2 z * f3 z * f4 z) := by ring
            _ ≤ (C_box * B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z))) * ρ_hi :=
                mul_le_mul hdf1 h234
                  (mul_nonneg (mul_nonneg hf2_Icc.1 hf3_Icc.1) hρ_nn_pt)
                  (by dsimp [B_SA0]; positivity)
            _ = ρ_hi * C_box * B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z)) := by ring
        have p2 : |f1 z * sphDirDeriv4 SA f2 z * f3 z * f4 z| ≤
            ρ_hi * C_obs * (∑ ν : Fin 4, |pderiv4 ν χ_ug w|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hf1_Icc.1,
            abs_of_nonneg hf3_Icc.1, abs_of_nonneg hρ_nn_pt]
          have h134 : f1 z * f3 z * f4 z ≤ ρ_hi := by
            calc f1 z * f3 z * f4 z ≤ 1 * 1 * ρ_hi :=
                  mul_le_mul (mul_le_mul hf1_Icc.2 hf3_Icc.2 hf3_Icc.1 zero_le_one) hρ_hi
                    hρ_nn_pt (by norm_num)
              _ = ρ_hi := by ring
          calc f1 z * |sphDirDeriv4 SA f2 z| * f3 z * f4 z
              = |sphDirDeriv4 SA f2 z| * (f1 z * f3 z * f4 z) := by ring
            _ ≤ (C_obs * (∑ ν : Fin 4, |pderiv4 ν χ_ug w|)) * ρ_hi :=
                mul_le_mul hdf2 h134
                  (mul_nonneg (mul_nonneg hf1_Icc.1 hf3_Icc.1) hρ_nn_pt) (by positivity)
            _ = ρ_hi * C_obs * (∑ ν : Fin 4, |pderiv4 ν χ_ug w|) := by ring
        have p3 : |(f1 z * f2 z) * sphDirDeriv4 SA f3 z * f4 z| ≤
            ρ_hi * C_χb * (2 * bT_hi) * C_kosz *
              (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hf1_Icc.1 hf2_Icc.1),
            abs_of_nonneg hρ_nn_pt]
          have h124 : (f1 z * f2 z) * f4 z ≤ ρ_hi := by
            calc (f1 z * f2 z) * f4 z ≤ (1 * 1) * ρ_hi :=
                  mul_le_mul (mul_le_mul hf1_Icc.2 hf2_Icc.2 hf2_Icc.1 zero_le_one) hρ_hi
                    hρ_nn_pt (by norm_num)
              _ = ρ_hi := by ring
          calc (f1 z * f2 z) * |sphDirDeriv4 SA f3 z| * f4 z
              = |sphDirDeriv4 SA f3 z| * ((f1 z * f2 z) * f4 z) := by ring
            _ ≤ (C_χb * (2 * bT_hi) * C_kosz *
                  (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w)) * ρ_hi :=
                mul_le_mul hdf3 h124
                  (mul_nonneg (mul_nonneg hf1_Icc.1 hf2_Icc.1) hρ_nn_pt)
                  (mul_nonneg (mul_nonneg (mul_nonneg hC_χb_nn (by positivity)) hCk_pos.le)
                    (by linarith only [h1qdg_ge1]))
            _ = ρ_hi * C_χb * (2 * bT_hi) * C_kosz *
                  (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by ring
        have p4 : |((f1 z * f2 z) * f3 z) * sphDirDeriv4 SA f4 z| ≤
            c_dρ * B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z)) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hf1_Icc.1 hf2_Icc.1) hf3_Icc.1)]
          have h123 : (f1 z * f2 z) * f3 z ≤ 1 := by
            calc (f1 z * f2 z) * f3 z ≤ (1 * 1) * 1 :=
                  mul_le_mul (mul_le_mul hf1_Icc.2 hf2_Icc.2 hf2_Icc.1 zero_le_one) hf3_Icc.2
                    hf3_Icc.1 (by norm_num)
              _ = 1 := by ring
          calc ((f1 z * f2 z) * f3 z) * |sphDirDeriv4 SA f4 z|
              ≤ 1 * (c_dρ * B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z))) :=
                mul_le_mul h123 hdf4 (abs_nonneg _) zero_le_one
            _ = c_dρ * B_SA0 * (1 + Real.sqrt (sphBoostQ4 B H i z)) := one_mul _
        have hexp4 : ((sphDirDeriv4 SA f1 z * f2 z + f1 z * sphDirDeriv4 SA f2 z) * f3 z +
            f1 z * f2 z * sphDirDeriv4 SA f3 z) * f4 z +
            f1 z * f2 z * f3 z * sphDirDeriv4 SA f4 z =
            (sphDirDeriv4 SA f1 z * f2 z * f3 z * f4 z +
              f1 z * sphDirDeriv4 SA f2 z * f3 z * f4 z) +
            ((f1 z * f2 z) * sphDirDeriv4 SA f3 z * f4 z +
              ((f1 z * f2 z) * f3 z) * sphDirDeriv4 SA f4 z) := by ring
        rw [hexp4]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
        dsimp [C_dW]
        have he1 : 0 ≤ (ρ_hi * C_box * B_SA0 + c_dρ * B_SA0) * extMetricDerivSum4 g_ext B.c w := by
          positivity
        have he2 : 0 ≤ ρ_hi * C_obs * (∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
            (Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by positivity
        have he3 : 0 ≤ (ρ_hi * C_box * B_SA0 + ρ_hi * C_χb * (2 * bT_hi) * C_kosz + c_dρ * B_SA0) *
            (∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
            (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by positivity
        have he4 : 0 ≤ ρ_hi * C_obs *
            (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by positivity
        linarith only [p1, p2, p3, p4, he1, he2, he3, he4]
      have ht3_abs : |∑ A : Fin 2, sphCoeffXi4 B H i z A *
          sphDirDeriv4 (sphScreenLift4 B H i z A) Wb z| ≤
          2 * C_Xi * C_dW * (1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
            (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
        rw [Fin.sum_univ_two]
        have m : ∀ A : Fin 2,
            |sphCoeffXi4 B H i z A * sphDirDeriv4 (sphScreenLift4 B H i z A) Wb z| ≤
            C_Xi * (C_dW * (1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
              (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w)) := by
          intro A; rw [abs_mul]
          exact mul_le_mul (hXi_abs A).1 (hdW_SA A) (abs_nonneg _) hC_Xi_nn
        refine (abs_add_le _ _).trans ?_
        have b0 := m 0; have b1 := m 1
        linarith only [b0, b1]
      -- Term 4 bound: |Wb z * ∑_A ξ^A * ∂_0 Z_A|
      have ht4_abs : |Wb z * (∑ A : Fin 2, sphCoeffXi4 B H i z A *
          pderiv4 0 (fun r => sphBoostZ4 B H i r A) z)| ≤
          2 * ρ_hi * C_Xi * C_kosz *
            (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
        rw [abs_mul, abs_of_nonneg hWb_nn, Fin.sum_univ_two]
        have m : ∀ A : Fin 2,
            |sphCoeffXi4 B H i z A * pderiv4 0 (fun r => sphBoostZ4 B H i r A) z| ≤
            C_Xi * (C_kosz *
              (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w)) := by
          intro A; rw [abs_mul]
          exact mul_le_mul (hXi_abs A).1 (hd0Z_b A) (abs_nonneg _) hC_Xi_nn
        have hsum2 : |sphCoeffXi4 B H i z 0 * pderiv4 0 (fun r => sphBoostZ4 B H i r 0) z +
            sphCoeffXi4 B H i z 1 * pderiv4 0 (fun r => sphBoostZ4 B H i r 1) z| ≤
            2 * C_Xi * C_kosz *
              (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by
          refine (abs_add_le _ _).trans ?_
          have b0 := m 0; have b1 := m 1
          linarith only [b0, b1]
        calc Wb z * _
            ≤ ρ_hi * (2 * C_Xi * C_kosz *
                (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w)) :=
              mul_le_mul hWb_hi hsum2 (abs_nonneg _) hρ_hi_nn
          _ = 2 * ρ_hi * C_Xi * C_kosz *
                (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) := by ring
      -- Combine Term 1 lower bound and Terms 2–4 upper bounds
      have hr2 := neg_le_abs (Wb z * (∑ A : Fin 2, ∑ C : Fin 2,
        sphBoostR4 B H i z C *
          sphDirDeriv4 (sphScreenLift4 B H i z A) (fun r => sphEndoQ04 H i r A C) z))
      have hr3 := neg_le_abs (∑ A : Fin 2, sphCoeffXi4 B H i z A *
        sphDirDeriv4 (sphScreenLift4 B H i z A) Wb z)
      have hr4 := neg_le_abs (Wb z * (∑ A : Fin 2, sphCoeffXi4 B H i z A *
        pderiv4 0 (fun r => sphBoostZ4 B H i r A) z))
      have hrat_nn : 0 ≤ h_env (z 1) /
          Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) := by positivity
      let S_ug : ℝ := ∑ ν : Fin 4, |pderiv4 ν χ_ug w|
      let X_err : ℝ := 1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w
      let Y_err : ℝ := h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))
      have herr_sum :
          ρ_hi * C_R * X_err +
            4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) * (X_err + Y_err) +
            2 * C_Xi * C_dW * (1 + S_ug) * X_err +
            2 * ρ_hi * C_Xi * C_kosz * X_err ≤
          C_bdiv * ((1 + S_ug) * X_err + Y_err) := by
        have hdiff_eq :
            C_bdiv * ((1 + S_ug) * X_err + Y_err) -
              (ρ_hi * C_R * X_err +
                4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) * (X_err + Y_err) +
                2 * C_Xi * C_dW * (1 + S_ug) * X_err +
                2 * ρ_hi * C_Xi * C_kosz * X_err) =
            (1 + C_Q0 + C_Xi + 4 / bT_lo) * X_err +
            (1 + C_Q0 + C_Xi + 4 / bT_lo + ρ_hi * C_R +
              4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) +
              2 * ρ_hi * C_Xi * C_kosz) * (S_ug * X_err) +
            (1 + C_Q0 + C_Xi + 4 / bT_lo + ρ_hi * C_R +
              2 * C_Xi * C_dW + 2 * ρ_hi * C_Xi * C_kosz) * Y_err := by
          dsimp [C_bdiv]; ring
        have hSX_nn : 0 ≤ S_ug * X_err := mul_nonneg hsumχ_nn (by linarith only [h1qdg_ge1])
        have hdiff_nn : 0 ≤
            (1 + C_Q0 + C_Xi + 4 / bT_lo) * X_err +
            (1 + C_Q0 + C_Xi + 4 / bT_lo + ρ_hi * C_R +
              4 * ρ_hi * c_R_hi * C_Q0 * (1 + C_kosz) +
              2 * ρ_hi * C_Xi * C_kosz) * (S_ug * X_err) +
            (1 + C_Q0 + C_Xi + 4 / bT_lo + ρ_hi * C_R +
              2 * C_Xi * C_dW + 2 * ρ_hi * C_Xi * C_kosz) * Y_err := by
          have hX_nn : 0 ≤ X_err := by linarith only [h1qdg_ge1]
          have hY_nn : 0 ≤ Y_err := hrat_nn
          positivity
        linarith only [hdiff_eq, hdiff_nn]
      change Wb z *
            (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
            ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) -
          C_bdiv * ((1 + S_ug) * X_err + Y_err) ≤ _
      dsimp only [S_ug, X_err, Y_err] at herr_sum ⊢
      linarith only [ht1_lo, hr2, ht2_abs, hr3, ht3_abs, hr4, ht4_abs, herr_sum]
    · -- Outside inWin: Wb vanishes on an open neighborhood of z!
      simp only [hwin, ↓reduceIte, mul_zero, sub_zero]
      have hWb_ev0 : Wb =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        by_cases hu3 : z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u)
        · by_cases hy2 : (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_y)
          · have hbT_out : sphLapseBT4 B H i z ∉ Set.Icc (bT_lo / 2) (2 * bT_hi) :=
              fun hb => hwin ⟨hu3, hy2, hb⟩
            obtain ⟨_, hbT_cd, _, _, _, _, _, _, _, _⟩ :=
              contDiffAt_sphCurrent_fields4 hc0 B H i hz_img
            have hev_bT : ∀ᶠ r in 𝓝 z, sphLapseBT4 B H i r ∉ Set.Icc (bT_lo / 2) (2 * bT_hi) :=
              hbT_cd.continuousAt.eventually_mem (isClosed_Icc.isOpen_compl.mem_nhds hbT_out)
            filter_upwards [hev_bT] with r hr
            by_contra hne
            have hmem : sphLapseBT4 B H i r ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) := by
              have hf3_ne : boostWindowCutoff4 bT_lo bT_hi (sphLapseBT4 B H i r) ≠ 0 := by
                intro h0; apply hne; dsimp [Wb, sphBoxedWeightW4]; rw [h0]; ring
              refine ⟨?_, ?_⟩
              · by_contra hlt; push Not at hlt
                exact hf3_ne (boostWindowCutoff4_eq_zero_of_le hbT_lo_pos hlt.le)
              · by_contra hgt; push Not at hgt
                exact hf3_ne (boostWindowCutoff4_eq_zero_of_ge hbT_hi_pos hgt.le)
            exact hr hmem
          · have hopen_y : IsOpen {r : Vec4 | (r 2, r 3) ∉ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y)} :=
              Metric.isClosed_closedBall.isOpen_compl.preimage
                (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).prodMk
                  ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous))
            have hz_out_y : (z 2, z 3) ∉ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y) := fun hm =>
              hy2 (Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hm)
            filter_upwards [hopen_y.mem_nhds hz_out_y] with r hr
            by_contra hne
            have hf1_ne : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_y r ≠ 0 := by
              intro h0; apply hne; dsimp [Wb, sphBoxedWeightW4]; rw [h0]; ring
            exact hr (hbox_supp r hf1_ne).2
        · have hopen_u : IsOpen {r : Vec4 | r 0 ∉ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u)} :=
            isClosed_Icc.isOpen_compl.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          have hz_out_u : z 0 ∉ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) := fun hm =>
            hu3 ⟨by linarith only [hm.1, hδ_u], by linarith only [hm.2, hδ_u]⟩
          filter_upwards [hopen_u.mem_nhds hz_out_u] with r hr
          by_contra hne
          have hf1_ne : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_y r ≠ 0 := by
            intro h0; apply hne; dsimp [Wb, sphBoxedWeightW4]; rw [h0]; ring
          exact hr (hbox_supp r hf1_ne).1
      have hWb_z0 : Wb z = 0 := hWb_ev0.eq_of_nhds
      have hWU_pd0 : ∀ (μ α : Fin 4),
          pderiv4 μ (fun r => Wb r * sphCurrentU4 B H i r α) z = 0 := by
        intro μ α
        have hev_WU : (fun r => Wb r * sphCurrentU4 B H i r α) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hWb_ev0] with r hr
          rw [hr, zero_mul]
        have hfd : HasFDerivAt (fun r => Wb r * sphCurrentU4 B H i r α) (0 : Vec4 →L[ℝ] ℝ) z :=
          (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev_WU
        unfold pderiv4
        rw [hfd.fderiv]; simp
      rw [hWb_z0, zero_mul, zero_div, hWU_pd0 0 0, hWU_pd0 2 2, hWU_pd0 3 3]
      norm_num

/-- Zero-shift (`P = (1, (0, 0))`) constant-`v` slice Rademacher integration by parts:
for any `y`-only Lipschitz test function `Ψ : (ℝ × ℝ) → ℝ` (`LipschitzWith C_Ψ Ψ`), the `∂_u`
flux against `(u, y) ↦ Ψ y` vanishes identically, bounding the slice divergence integral by
`C_Ψ * ∫_{O_v} |W_fn| * (|ξ⁰| + |ξ¹|)`. -/
lemma sph_slice_rademacher_ibp3
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (W_fn : Vec4 → ℝ) (v : ℝ)
    {O_v K_supp : Set (ℝ × (ℝ × ℝ))}
    (hOv_open : IsOpen O_v) (hK_comp : IsCompact K_supp) (hK_sub : K_supp ⊆ O_v)
    {C_Ψ : ℝ≥0} {Ψ : (ℝ × ℝ) → ℝ} (hΨ_lip : LipschitzWith C_Ψ Ψ)
    (hWU_cd : ∀ α : Fin 4, ∀ x ∈ O_v,
      ContDiffAt ℝ 1 (fun w => W_fn w * sphCurrentU4 B H i w α) (mkNullVec4 x.1 v x.2))
    (hW_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => W_fn (mkNullVec4 x.1 v x.2)) O_v)
    (hXi_cont : ∀ A : Fin 2,
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => sphCoeffXi4 B H i (mkNullVec4 x.1 v x.2) A) O_v)
    (hW_zero_out : ∀ x ∈ O_v, x ∉ K_supp → W_fn (mkNullVec4 x.1 v x.2) = 0) :
    let ι_v : (ℝ × (ℝ × ℝ)) → Vec4 := fun x => mkNullVec4 x.1 v x.2
    let div_slice : (ℝ × (ℝ × ℝ)) → ℝ := fun x =>
      pderiv4 0 (fun w => W_fn w * sphCurrentU4 B H i w 0) (ι_v x) +
      pderiv4 2 (fun w => W_fn w * sphCurrentU4 B H i w 2) (ι_v x) +
      pderiv4 3 (fun w => W_fn w * sphCurrentU4 B H i w 3) (ι_v x)
    IntegrableOn (fun x => div_slice x * Ψ x.2) O_v ∧
    |∫ x in O_v, div_slice x * Ψ x.2| ≤
      (C_Ψ : ℝ) * ∫ x in O_v,
        |W_fn (ι_v x)| *
          (|sphCoeffXi4 B H i (ι_v x) 0| + |sphCoeffXi4 B H i (ι_v x) 1|) := by
  classical
  intro ι_v div_slice
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (ℝ × ℝ))) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let f : (ℝ × (ℝ × ℝ)) → ℝ := fun x => Ψ x.2
  have hf_lip : LipschitzWith C_Ψ f := fun x y => by
    calc edist (f x) (f y) = edist (Ψ x.2) (Ψ y.2) := rfl
      _ ≤ C_Ψ * edist x.2 y.2 := hΨ_lip x.2 y.2
      _ ≤ C_Ψ * edist x y :=
          mul_le_mul_of_nonneg_left (le_max_right (edist x.1 y.1) (edist x.2 y.2))
            (zero_le : (0 : ℝ≥0∞) ≤ C_Ψ)
  let L_slice : (ℝ × (ℝ × ℝ)) →L[ℝ] Vec4 :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (basisVec4 0) +
    ContinuousLinearMap.smulRight
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (basisVec4 2) +
    ContinuousLinearMap.smulRight
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (basisVec4 3)
  have hι_eq : ι_v = fun x => mkNullVec4 0 v (0, 0) + L_slice x := by
    ext x μ
    obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply x.1 v x.2
    obtain ⟨z0, z1, z2, z3⟩ := mkNullVec4_apply 0 v (0, 0)
    fin_cases μ <;> simp [ι_v, L_slice, m0, m1, m2, m3, z0, z1, z2, z3, basisVec4_apply]
  have hι_cd : ContDiff ℝ 1 ι_v := by
    rw [hι_eq]; exact contDiff_const.add L_slice.contDiff
  have hι_fd : ∀ x : ℝ × (ℝ × ℝ), HasFDerivAt ι_v L_slice x := by
    intro x; rw [hι_eq]
    simpa using (hasFDerivAt_const (mkNullVec4 0 v (0, 0)) x).fun_add (L_slice.hasFDerivAt (x := x))
  let v0 : ℝ × (ℝ × ℝ) := (1, (0, 0))
  let v2 : ℝ × (ℝ × ℝ) := (0, (1, 0))
  let v3 : ℝ × (ℝ × ℝ) := (0, (0, 1))
  have hLv0 : L_slice v0 = basisVec4 0 := by
    ext μ; fin_cases μ <;> simp [L_slice, v0, basisVec4_apply]
  have hLv2 : L_slice v2 = basisVec4 2 := by
    ext μ; fin_cases μ <;> simp [L_slice, v2, basisVec4_apply]
  have hLv3 : L_slice v3 = basisVec4 3 := by
    ext μ; fin_cases μ <;> simp [L_slice, v3, basisVec4_apply]
  let G : Fin 4 → (ℝ × (ℝ × ℝ)) → ℝ := fun α x =>
    if x ∈ O_v then W_fn (ι_v x) * sphCurrentU4 B H i (ι_v x) α else 0
  have hG_out : ∀ α : Fin 4, ∀ x ∉ K_supp, G α x = 0 := by
    intro α x hxK; dsimp [G]
    by_cases hxO : x ∈ O_v
    · simp only [hxO, ↓reduceIte]; dsimp [ι_v]; rw [hW_zero_out x hxO hxK, zero_mul]
    · simp only [hxO, ↓reduceIte]
  have hG_ev_out : ∀ α : Fin 4, ∀ x ∉ K_supp, G α =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun α x hxK => by
    filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact hG_out α y hy
  have hG_ev_in : ∀ α : Fin 4, ∀ x ∈ O_v,
      G α =ᶠ[𝓝 x] fun y => W_fn (ι_v y) * sphCurrentU4 B H i (ι_v y) α := fun α x hxO => by
    filter_upwards [hOv_open.mem_nhds hxO] with y hy
    dsimp [G]; simp only [hy, ↓reduceIte]
  have hG_cd : ∀ α : Fin 4, ContDiff ℝ 1 (G α) := by
    intro α; rw [contDiff_iff_contDiffAt]; intro x
    by_cases hxO : x ∈ O_v
    · exact ((hWU_cd α x hxO).comp x hι_cd.contDiffAt).congr_of_eventuallyEq
        (show G α =ᶠ[𝓝 x] (fun w => W_fn w * sphCurrentU4 B H i w α) ∘ ι_v from hG_ev_in α x hxO)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hG_ev_out α x fun hk => hxO (hK_sub hk))
  have hG_comp : ∀ α : Fin 4, HasCompactSupport (G α) := fun α =>
    HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx =>
      by_contra fun hxK => hx (hG_out α x hxK)
  have hG_fderiv_in : ∀ x ∈ O_v,
      fderiv ℝ (G 0) x v0 = pderiv4 0 (fun w => W_fn w * sphCurrentU4 B H i w 0) (ι_v x) ∧
      fderiv ℝ (G 2) x v2 = pderiv4 2 (fun w => W_fn w * sphCurrentU4 B H i w 2) (ι_v x) ∧
      fderiv ℝ (G 3) x v3 = pderiv4 3 (fun w => W_fn w * sphCurrentU4 B H i w 3) (ι_v x) := by
    intro x hxO
    have hd : ∀ α : Fin 4,
        HasFDerivAt (G α)
          ((fderiv ℝ (fun w => W_fn w * sphCurrentU4 B H i w α) (ι_v x)).comp L_slice) x :=
      fun α => (((hWU_cd α x hxO).differentiableAt one_ne_zero).hasFDerivAt.comp x
        (hι_fd x)).congr_of_eventuallyEq
          (show G α =ᶠ[𝓝 x] (fun w => W_fn w * sphCurrentU4 B H i w α) ∘ ι_v from hG_ev_in α x hxO)
    refine ⟨?_, ?_, ?_⟩
    · rw [(hd 0).fderiv, ContinuousLinearMap.comp_apply, hLv0]; rfl
    · rw [(hd 2).fderiv, ContinuousLinearMap.comp_apply, hLv2]; rfl
    · rw [(hd 3).fderiv, ContinuousLinearMap.comp_apply, hLv3]; rfl
  have hG_fderiv_outK : ∀ (α : Fin 4) (u : ℝ × (ℝ × ℝ)), ∀ x ∉ K_supp, fderiv ℝ (G α) x u = 0 := by
    intro α u x hxK
    have hd : HasFDerivAt (G α) (0 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (hG_ev_out α x hxK)
    rw [hd.fderiv]; simp
  have hG_fderiv_out : ∀ (α : Fin 4) (u : ℝ × (ℝ × ℝ)), ∀ x ∉ O_v, fderiv ℝ (G α) x u = 0 :=
    fun α u x hxO => hG_fderiv_outK α u x fun hk => hxO (hK_sub hk)
  have hterm_int : ∀ (α : Fin 4) (u : ℝ × (ℝ × ℝ)),
      Integrable (fun x => fderiv ℝ (G α) x u * f x) volume := by
    intro α u
    refine Continuous.integrable_of_hasCompactSupport
      ((((hG_cd α).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hf_lip.continuous)
      (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx =>
        by_contra fun hxK => hx (by dsimp; rw [hG_fderiv_outK α u x hxK, zero_mul]))
  have hind_eq : O_v.indicator (fun x => div_slice x * f x) =
      fun x => (fderiv ℝ (G 0) x v0 + fderiv ℝ (G 2) x v2 + fderiv ℝ (G 3) x v3) * f x := by
    ext x
    by_cases hxO : x ∈ O_v
    · obtain ⟨e0, e2, e3⟩ := hG_fderiv_in x hxO
      rw [Set.indicator_of_mem hxO, e0, e2, e3]
    · rw [Set.indicator_of_notMem hxO, hG_fderiv_out 0 v0 x hxO,
        hG_fderiv_out 2 v2 x hxO, hG_fderiv_out 3 v3 x hxO]; ring
  have hdiv_int_all : Integrable
      (fun x => (fderiv ℝ (G 0) x v0 + fderiv ℝ (G 2) x v2 + fderiv ℝ (G 3) x v3) * f x) volume := by
    have heq : (fun x => (fderiv ℝ (G 0) x v0 + fderiv ℝ (G 2) x v2 + fderiv ℝ (G 3) x v3) * f x) =
        fun x => fderiv ℝ (G 0) x v0 * f x + fderiv ℝ (G 2) x v2 * f x +
          fderiv ℝ (G 3) x v3 * f x := by ext x; ring
    rw [heq]
    exact ((hterm_int 0 v0).add (hterm_int 2 v2)).add (hterm_int 3 v3)
  have hdiv_int_OV : IntegrableOn (fun x => div_slice x * f x) O_v :=
    (integrable_indicator_iff hOv_open.measurableSet).mp (hind_eq ▸ hdiv_int_all)
  refine ⟨hdiv_int_OV, ?_⟩
  have hibp_one : ∀ (α : Fin 4) (u : ℝ × (ℝ × ℝ)),
      ∫ x, fderiv ℝ (G α) x u * f x = -(∫ x, lineDeriv ℝ f x u * G α x) := by
    intro α u
    obtain ⟨_, hG_lip⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport (hG_comp α) (hG_cd α) one_ne_zero
    have heq := hf_lip.integral_lineDeriv_mul_eq
      (μ := (volume : Measure (ℝ × (ℝ × ℝ)))) hG_lip (hG_comp α) u
    have hrhs : (fun x => lineDeriv ℝ (G α) x (-u) * f x) =
        fun x => -(fderiv ℝ (G α) x u * f x) := by
      ext x
      rw [((hG_cd α).differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg, neg_mul]
    rw [hrhs, integral_neg] at heq
    linarith only [heq]
  have hld_v0 : ∀ x : ℝ × (ℝ × ℝ), lineDeriv ℝ f x v0 = 0 := by
    intro x
    unfold lineDeriv
    have hconst : (fun t : ℝ => f (x + t • v0)) = fun _ => Ψ x.2 := by
      ext t; dsimp [f, v0]; congr 1; ext <;> simp
    rw [hconst, deriv_const]
  have hint_lhs : ∫ x in O_v, div_slice x * f x =
      -((∫ x, lineDeriv ℝ f x v2 * G 2 x) + (∫ x, lineDeriv ℝ f x v3 * G 3 x)) := by
    rw [← integral_indicator hOv_open.measurableSet, hind_eq]
    have hsplit : (fun x => (fderiv ℝ (G 0) x v0 + fderiv ℝ (G 2) x v2 + fderiv ℝ (G 3) x v3) * f x) =
        fun x => (fderiv ℝ (G 0) x v0 * f x + fderiv ℝ (G 2) x v2 * f x) +
          fderiv ℝ (G 3) x v3 * f x := by ext x; ring
    have h12 := integral_add (hterm_int 0 v0) (hterm_int 2 v2)
    have h123 := integral_add ((hterm_int 0 v0).add (hterm_int 2 v2)) (hterm_int 3 v3)
    dsimp only [Pi.add_apply] at h12 h123
    rw [hsplit, h123, h12, hibp_one 0 v0, hibp_one 2 v2, hibp_one 3 v3]
    have h0_int : (∫ x, lineDeriv ℝ f x v0 * G 0 x) = 0 := by
      simp [hld_v0]
    rw [h0_int]; ring
  have hld_int : ∀ (α : Fin 4) (u : ℝ × (ℝ × ℝ)),
      Integrable (fun x => lineDeriv ℝ f x u * G α x) volume := by
    intro α u
    have hG_i : Integrable (G α) volume :=
      ((hG_cd α).continuous).integrable_of_hasCompactSupport (hG_comp α)
    have hld_meas : AEStronglyMeasurable (fun x => lineDeriv ℝ f x u)
        (volume : Measure (ℝ × (ℝ × ℝ))) :=
      (hf_lip.locallyIntegrable_lineDeriv
        (μ := (volume : Measure (ℝ × (ℝ × ℝ)))) u).aestronglyMeasurable
    refine ((hG_i.norm).const_mul ((C_Ψ : ℝ) * ‖u‖)).mono'
      (hld_meas.mul ((hG_cd α).continuous.aestronglyMeasurable)) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_lineDeriv_le_of_lipschitz ℝ hf_lip) (norm_nonneg _)
  have hld23 := integral_add (hld_int 2 v2) (hld_int 3 v3)
  change |∫ x in O_v, div_slice x * f x| ≤ _
  rw [hint_lhs, ← hld23, abs_neg]
  let rhs_dom : (ℝ × (ℝ × ℝ)) → ℝ :=
    O_v.indicator fun x =>
      (C_Ψ : ℝ) * (|W_fn (ι_v x)| *
        (|sphCoeffXi4 B H i (ι_v x) 0| + |sphCoeffXi4 B H i (ι_v x) 1|))
  have hv2_norm : ‖v2‖ = 1 := by simp [v2, Prod.norm_def]
  have hv3_norm : ‖v3‖ = 1 := by simp [v3, Prod.norm_def]
  have hpt_bound : ∀ x : ℝ × (ℝ × ℝ),
      ‖lineDeriv ℝ f x v2 * G 2 x + lineDeriv ℝ f x v3 * G 3 x‖ ≤ rhs_dom x := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hxO : x ∈ O_v
    · dsimp [G, rhs_dom]
      rw [Set.indicator_of_mem hxO]
      simp only [hxO, ↓reduceIte]
      have hU2 : sphCurrentU4 B H i (ι_v x) 2 = sphCoeffXi4 B H i (ι_v x) 0 := by
        simp [sphCurrentU4, sphScreenLift4]
      have hU3 : sphCurrentU4 B H i (ι_v x) 3 = sphCoeffXi4 B H i (ι_v x) 1 := by
        simp [sphCurrentU4, sphScreenLift4]
      rw [hU2, hU3]
      have b2 : |lineDeriv ℝ f x v2| ≤ (C_Ψ : ℝ) := by
        simpa [Real.norm_eq_abs, hv2_norm] using
          norm_lineDeriv_le_of_lipschitz ℝ hf_lip (x₀ := x) (v := v2)
      have b3 : |lineDeriv ℝ f x v3| ≤ (C_Ψ : ℝ) := by
        simpa [Real.norm_eq_abs, hv3_norm] using
          norm_lineDeriv_le_of_lipschitz ℝ hf_lip (x₀ := x) (v := v3)
      have m2 : |lineDeriv ℝ f x v2 * (W_fn (ι_v x) * sphCoeffXi4 B H i (ι_v x) 0)| ≤
          (C_Ψ : ℝ) * (|W_fn (ι_v x)| * |sphCoeffXi4 B H i (ι_v x) 0|) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right b2 (by positivity)
      have m3 : |lineDeriv ℝ f x v3 * (W_fn (ι_v x) * sphCoeffXi4 B H i (ι_v x) 1)| ≤
          (C_Ψ : ℝ) * (|W_fn (ι_v x)| * |sphCoeffXi4 B H i (ι_v x) 1|) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right b3 (by positivity)
      refine (abs_add_le _ _).trans ?_
      linarith only [m2, m3]
    · dsimp [G, rhs_dom]
      rw [Set.indicator_of_notMem hxO]
      simp [hxO]
  have _ : _ ∧ _ := ⟨hW_cont, hXi_cont⟩
  have hrhs_eq : rhs_dom = fun x => (C_Ψ : ℝ) * (|G 2 x| + |G 3 x|) := by
    ext x
    by_cases hxO : x ∈ O_v
    · dsimp [rhs_dom, G]
      rw [Set.indicator_of_mem hxO]
      simp only [hxO, ↓reduceIte]
      have hU2 : sphCurrentU4 B H i (ι_v x) 2 = sphCoeffXi4 B H i (ι_v x) 0 := by
        simp [sphCurrentU4, sphScreenLift4]
      have hU3 : sphCurrentU4 B H i (ι_v x) 3 = sphCoeffXi4 B H i (ι_v x) 1 := by
        simp [sphCurrentU4, sphScreenLift4]
      rw [hU2, hU3, abs_mul, abs_mul]; ring
    · dsimp [rhs_dom, G]
      rw [Set.indicator_of_notMem hxO]
      simp [hxO]
  have hrhs_int : Integrable rhs_dom volume := by
    rw [hrhs_eq]
    refine Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (((hG_cd 2).continuous.abs).add ((hG_cd 3).continuous.abs)))
      (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx =>
        by_contra fun hxK => hx (by dsimp; rw [hG_out 2 x hxK, hG_out 3 x hxK, abs_zero]; ring))
  calc |∫ x, lineDeriv ℝ f x v2 * G 2 x + lineDeriv ℝ f x v3 * G 3 x|
      = ‖∫ x, lineDeriv ℝ f x v2 * G 2 x + lineDeriv ℝ f x v3 * G 3 x‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, rhs_dom x :=
          norm_integral_le_of_norm_le hrhs_int (Filter.Eventually.of_forall hpt_bound)
    _ = ∫ x in O_v, (C_Ψ : ℝ) *
          (|W_fn (ι_v x)| *
            (|sphCoeffXi4 B H i (ι_v x) 0| + |sphCoeffXi4 B H i (ι_v x) 1|)) :=
          integral_indicator hOv_open.measurableSet
    _ = (C_Ψ : ℝ) * ∫ x in O_v,
          |W_fn (ι_v x)| *
            (|sphCoeffXi4 B H i (ι_v x) 0| + |sphCoeffXi4 B H i (ι_v x) 1|) :=
          integral_const_mul _ _

set_option maxHeartbeats 800000 in
/-- Euler–Lagrange Koszul ray bound for `pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) w` along
vertical under-graph exit rays (using zero `∂_v Ω_sq`, zero `∂_v b_v`, and zero `h_env` terms). -/
lemma sph_ray_covW_koszul_bound4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {c_0 c_γ C_H : ℝ}
    (hc0_pos : 0 < c_0) (hc0_le : c_0 ≤ C_H) (hcγ_pos : 0 < c_γ) (hcγ_le : c_γ ≤ C_H) :
    ∃ C_covW : ℝ, 0 < C_covW ∧
      ∀ w ∈ collarUnderGraphOpen4 B H i,
        let Φ := collarTransitionPhi4 B H i
        let z := Φ w
        c_0 ≤ Ω_chart H i z → Ω_chart H i z ≤ C_H →
        (∀ v : Fin 2 → ℝ,
          c_γ * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i z A D * v A * v D ∧
          ∑ A : Fin 2, ∑ D : Fin 2, γ_chart H i z A D * v A * v D ≤ C_H * (v 0 ^ 2 + v 1 ^ 2)) →
        (∀ A : Fin 2, ∀ D : Fin 2, |pderiv4 (angIdx4 D) (fun r => bv_chart H i r A) z| ≤ C_H) →
        (∀ A : Fin 2, |pderiv4 (angIdx4 A) (Ω_chart H i) z| ≤ C_H) →
        (∀ A D E : Fin 2, |pderiv4 (angIdx4 E) (fun r => γ_chart H i r A D) z| ≤ C_H) →
        ∀ A : Fin 2,
          |pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) w| ≤
            C_covW * ((1 + (sphLapseBT4 B H i z) ^ 2) *
              (sphVel4 B H i z 0 + sphVel4 B H i z 1) +
              (1 + |sphCovW4 B H i z A|) * extMetricDerivSum4 g_ext B.c w) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hc0_pos hc0_le
  obtain ⟨hU_open, hV_open, _, hV_sub, _, hleft, _, _, hΦ_smooth, _, _, hpos_time⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  obtain ⟨_, _, _, _, C_obs, _, _, _, _, hC_obs_pos, hobs_all⟩ :=
    sph_observer_and_jacobian_bounds4 hc0 B H i hc0_pos hc0_le hcγ_pos hcγ_le
  let C_1 : ℝ := 2 * C_H / c_0 + 4 * C_H * c_γ⁻¹ + 16 * C_H ^ 2 * (1 + c_γ⁻¹ / c_0) + 1
  let C_covW : ℝ := C_1 + 3 * C_obs + 1
  have hC1_pos : 0 < C_1 := by dsimp [C_1]; positivity
  have hCcovW_pos : 0 < C_covW := by dsimp [C_covW]; positivity
  refine ⟨C_covW, hCcovW_pos, ?_⟩
  intro w hw Φ z hΩ_lo hΩ_hi hγ_b hbv_ang hdΩ_ang hdγ_ang A
  let Φ_inv := collarTransitionPhiInv4 B H i
  have hz_img : z ∈ Φ '' collarUnderGraphOpen4 B H i := ⟨w, hw, rfl⟩
  have hz_t : z ∈ (collarChart4 H i).target := hV_sub hz_img
  have hΦ_inv_z : Φ_inv z = w := hleft w hw
  have hΦ_inv_raw : collarTransitionPhiInv4 B H i z = w := hleft w hw
  have hΩ_pos : 0 < Ω_chart H i z := lt_of_lt_of_le hc0_pos hΩ_lo
  obtain ⟨hbT_pos, _, _, _, _, htv_le_v0, _, _, hobs_P, _, hobs_S⟩ :=
    hobs_all w hw hΩ_lo hΩ_hi hγ_b
  obtain ⟨hvel_cd, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_sphCurrent_fields4 hc0 B H i hz_img
  have hγ_sym : (γ_mat2 H i z).IsSymm := by
    ext B D; simp [γ_mat2, Matrix.transpose_apply, γ_chart_symm H i z D B]
  obtain ⟨_, _, hγ_entry, _, _, _, _, _, _, _⟩ :=
    mat2Inv_properties hγ_sym hcγ_pos hcγ_le hγ_b
  have hv0_pos : 0 < sphVel4 B H i z 0 := by
    dsimp [sphVel4, z, Φ]; rw [hΦ_inv_raw]; exact (hpos_time w hw).1
  have hv1_pos : 0 < sphVel4 B H i z 1 := by
    dsimp [sphVel4, z, Φ]; rw [hΦ_inv_raw]; exact (hpos_time w hw).2
  have hv1_le_bT : sphVel4 B H i z 1 ≤ (2 * c_0)⁻¹ * sphLapseBT4 B H i z := by
    have h1 : 2 * c_0 * sphVel4 B H i z 1 ≤ sphLapseBT4 B H i z := by
      unfold sphLapseBT4
      exact mul_le_mul_of_nonneg_right (by linarith only [hΩ_lo]) hv1_pos.le
    have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : 0 ≤ 2 * c_0))
    have hl : (2 * c_0)⁻¹ * (2 * c_0 * sphVel4 B H i z 1) = sphVel4 B H i z 1 := by
      field_simp [hc0_pos.ne']
    rwa [hl] at hm
  let X_ang : Fin 4 → ℝ := ![0, 0, if A = 0 then 1 else 0, if A = 1 then 1 else 0]
  let u0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun z' =>
    sphericalDoubleNullMat4 (Ω_chart H i z') (γ_chart H i z') (bv_chart H i z')
  have hkm :
      |2 * sphDirDeriv4 (fun α => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u0 μ)
            (fun z' => ∑ α : Fin 4, ∑ γ : Fin 4, sphVel4 B H i z' α * G z' α γ * X_ang γ) z -
        2 * (∑ α : Fin 4, ∑ γ : Fin 4,
              sphVel4 B H i z α * G z α γ *
                sphDirDeriv4 (fun α' => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α') w * u0 μ)
                  (fun _ => X_ang γ) z) +
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          (fun α' => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α') w * u0 μ) α *
            sphVel4 B H i z β * X_ang γ *
            (pderiv4 β (fun z' => G z' α γ) z -
              pderiv4 γ (fun z' => G z' α β) z -
              pderiv4 α (fun z' => G z' γ β) z))| ≤
        3 * (∑ μ : Fin 4, |u0 μ|) *
          (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * X_ang γ|) *
          extMetricDerivSum4 g_ext B.c w :=
    koszul_master_dirDeriv4 hc0 B H i hw u0 (fun _ => X_ang) (fun _ => differentiableAt_const _)
  have hu_ch_eq : (fun α : Fin 4 => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u0 μ) =
      sphVel4 B H i z := by
    ext α
    simp only [u0, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero]
    dsimp [sphVel4, z, Φ]; rw [hΦ_inv_raw]
  have hpair_eq : (fun z' : Vec4 =>
      ∑ α : Fin 4, ∑ γ : Fin 4, sphVel4 B H i z' α * G z' α γ * X_ang γ) =ᶠ[𝓝 z]
      fun z' => sphCovW4 B H i z' A := by
    filter_upwards [(collarChart4 H i).open_target.mem_nhds hz_t] with z' hz'
    have hsym' : γ_chart H i z' 1 0 = γ_chart H i z' 0 1 := γ_chart_symm H i z' 1 0
    fin_cases A <;>
      simp only [X_ang, G, sphericalDoubleNullMat4, sphCovW4, sphTildeVel4, angIdx4,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      rw [hsym'] <;> ring
  have hcovW_d : DifferentiableAt ℝ (fun z' => sphCovW4 B H i z' A) z := by
    unfold sphCovW4 sphTildeVel4
    exact DifferentiableAt.fun_sum fun D _ =>
      (((contDiffAt_γ_chart H i A D hz_t).of_le hle1).differentiableAt one_ne_zero).fun_mul
        ((((hvel_cd (angIdx4 D)).of_le hle1).differentiableAt one_ne_zero).sub
          ((((contDiffAt_bv_chart_coord H i D hz_t).of_le hle1).differentiableAt
            one_ne_zero).fun_mul (((hvel_cd 1).of_le hle1).differentiableAt one_ne_zero)))
  have hΦ_d : DifferentiableAt ℝ Φ w :=
    ((hΦ_smooth.contDiffAt (hU_open.mem_nhds hw)).of_le hle1).differentiableAt one_ne_zero
  have hdir_pair : sphDirDeriv4 (fun α => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) w * u0 μ)
      (fun z' => ∑ α : Fin 4, ∑ γ : Fin 4, sphVel4 B H i z' α * G z' α γ * X_ang γ) z =
      pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) w := by
    rw [hu_ch_eq]
    have h1 : ∀ α : Fin 4,
        pderiv4 α (fun z' => ∑ α' : Fin 4, ∑ γ : Fin 4,
          sphVel4 B H i z' α' * G z' α' γ * X_ang γ) z =
        pderiv4 α (fun z' => sphCovW4 B H i z' A) z := by
      intro α; unfold pderiv4; rw [hpair_eq.fderiv_eq]
    unfold sphDirDeriv4
    simp_rw [h1]
    have hc := pderiv4_comp_vec4_apply (f := fun z' => sphCovW4 B H i z' A) (g := Φ) hcovW_d hΦ_d 0
    rw [hc]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp [sphVel4, z, Φ]; rw [hΦ_inv_raw]; ring
  have hW_zero : (∑ α : Fin 4, ∑ γ : Fin 4,
      sphVel4 B H i z α * G z α γ *
        sphDirDeriv4 (fun α' => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α') w * u0 μ)
          (fun _ => X_ang γ) z) = 0 := by
    have h0 : ∀ γ : Fin 4,
        sphDirDeriv4 (fun α' => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α') w * u0 μ)
          (fun _ => X_ang γ) z = 0 := fun γ => by
      rw [sphDirDeriv4_eq_scc, dirDeriv4_const]
    simp_rw [h0, mul_zero, Finset.sum_const_zero]
  rw [hdir_pair, hW_zero, hu_ch_eq] at hkm
  -- Evaluate Koszul polynomial K_W
  let K_W := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
    sphVel4 B H i z α * sphVel4 B H i z β * X_ang γ *
      (pderiv4 β (fun z' => G z' α γ) z -
        pderiv4 γ (fun z' => G z' α β) z -
        pderiv4 α (fun z' => G z' γ β) z)
  have hKW_eq : K_W =
      4 * pderiv4 (angIdx4 A) (Ω_chart H i) z * sphVel4 B H i z 0 * sphVel4 B H i z 1 -
      (∑ E : Fin 2, ∑ D : Fin 2,
        pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z *
          sphTildeVel4 B H i z E * sphTildeVel4 B H i z D) +
      2 * sphVel4 B H i z 1 *
        (∑ E : Fin 2, ∑ D : Fin 2,
          γ_chart H i z E D * pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z *
            sphTildeVel4 B H i z D) := by
    have hG_sym_pd : ∀ σ α β : Fin 4,
        pderiv4 σ (fun z' => G z' α β) z = sphDoubleNullDerivMat4 H i σ z α β :=
      fun σ α β => pderiv4_sphericalDoubleNullMat4 H i hz_t σ α β
    have hv2_eq : sphVel4 B H i z 2 =
        sphTildeVel4 B H i z 0 + bv_chart H i z 0 * sphVel4 B H i z 1 := by
      dsimp [sphTildeVel4, angIdx4]; ring
    have hv3_eq : sphVel4 B H i z 3 =
        sphTildeVel4 B H i z 1 + bv_chart H i z 1 * sphVel4 B H i z 1 := by
      dsimp [sphTildeVel4, angIdx4]; ring
    have hγ10 : γ_chart H i z 1 0 = γ_chart H i z 0 1 := γ_chart_symm H i z 1 0
    have hdγ10 : ∀ σ : Fin 4,
        pderiv4 σ (fun r => γ_chart H i r 1 0) z = pderiv4 σ (fun r => γ_chart H i r 0 1) z := by
      intro σ
      have heq : (fun r => γ_chart H i r 1 0) =ᶠ[𝓝 z] fun r => γ_chart H i r 0 1 := by
        filter_upwards [(collarChart4 H i).open_target.mem_nhds hz_t] with r hr
        exact γ_chart_symm H i r 1 0
      unfold pderiv4; rw [heq.fderiv_eq]
    dsimp [K_W]
    fin_cases A <;>
      simp only [X_ang, angIdx4, hG_sym_pd, sphDoubleNullDerivMat4,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      simp only [hv2_eq, hv3_eq, hγ10, hdγ10] <;> ring
  have hbT_le_1sq : sphLapseBT4 B H i z ≤ 1 + (sphLapseBT4 B H i z) ^ 2 := by
    have hsq : 0 ≤ (sphLapseBT4 B H i z - 1) ^ 2 := sq_nonneg _
    have hb_nn := hbT_pos.le
    nlinarith only [hsq, hb_nn]
  have hKW_abs : |K_W| ≤ C_1 * (1 + (sphLapseBT4 B H i z) ^ 2) *
      (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
    rw [hKW_eq]
    have t1 : |4 * pderiv4 (angIdx4 A) (Ω_chart H i) z * sphVel4 B H i z 0 * sphVel4 B H i z 1| ≤
        (2 * C_H / c_0) * (1 + (sphLapseBT4 B H i z) ^ 2) * sphVel4 B H i z 0 := by
      rw [abs_mul, abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num,
        abs_of_pos hv0_pos, abs_of_pos hv1_pos]
      calc 4 * |pderiv4 (angIdx4 A) (Ω_chart H i) z| * sphVel4 B H i z 0 * sphVel4 B H i z 1
          ≤ 4 * C_H * sphVel4 B H i z 0 * ((2 * c_0)⁻¹ * sphLapseBT4 B H i z) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hdΩ_ang A) (by norm_num)) hv0_pos.le)
              hv1_le_bT hv1_pos.le (by positivity)
        _ = (2 * C_H / c_0) * sphLapseBT4 B H i z * sphVel4 B H i z 0 := by
            rw [mul_inv_rev, div_eq_mul_inv]; ring
        _ ≤ (2 * C_H / c_0) * (1 + (sphLapseBT4 B H i z) ^ 2) * sphVel4 B H i z 0 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbT_le_1sq (by positivity)) hv0_pos.le
    have t2 : |∑ E : Fin 2, ∑ D : Fin 2,
        pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z *
          sphTildeVel4 B H i z E * sphTildeVel4 B H i z D| ≤
        (4 * C_H * c_γ⁻¹) * (1 + (sphLapseBT4 B H i z) ^ 2) * sphVel4 B H i z 0 := by
      have h2ab : 2 * |sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 1| ≤
          (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2 := by
        nlinarith [sq_nonneg (|sphTildeVel4 B H i z 0| - |sphTildeVel4 B H i z 1|),
          sq_abs (sphTildeVel4 B H i z 0), sq_abs (sphTildeVel4 B H i z 1)]
      have hsum_tv : |∑ E : Fin 2, ∑ D : Fin 2,
          pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z *
            sphTildeVel4 B H i z E * sphTildeVel4 B H i z D| ≤
          2 * C_H * ((sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2) := by
        simp only [Fin.sum_univ_two]
        have m : ∀ E D : Fin 2,
            |pderiv4 (angIdx4 A) (fun r => γ_chart H i r E D) z *
              sphTildeVel4 B H i z E * sphTildeVel4 B H i z D| ≤
            C_H * (|sphTildeVel4 B H i z E| * |sphTildeVel4 B H i z D|) := by
          intro E D; rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hdγ_ang E D A) (by positivity)
        have m00 := m 0 0; have m01 := m 0 1; have m10 := m 1 0; have m11 := m 1 1
        rw [← sq_abs (sphTildeVel4 B H i z 0), ← sq_abs (sphTildeVel4 B H i z 1)]
        have hcross : C_H * (|sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 1|) +
            C_H * (|sphTildeVel4 B H i z 1| * |sphTildeVel4 B H i z 0|) ≤
            C_H * (|sphTildeVel4 B H i z 0| ^ 2 + |sphTildeVel4 B H i z 1| ^ 2) := by
          have h2ab' : 2 * |sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 1| ≤
              |sphTildeVel4 B H i z 0| ^ 2 + |sphTildeVel4 B H i z 1| ^ 2 := by
            simpa only [sq_abs] using h2ab
          calc C_H * (|sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 1|) +
                C_H * (|sphTildeVel4 B H i z 1| * |sphTildeVel4 B H i z 0|)
              = C_H * (2 * |sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 1|) := by ring
            _ ≤ C_H * (|sphTildeVel4 B H i z 0| ^ 2 + |sphTildeVel4 B H i z 1| ^ 2) :=
                mul_le_mul_of_nonneg_left h2ab' hCH_pos.le
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
        have hsq0 : |sphTildeVel4 B H i z 0| * |sphTildeVel4 B H i z 0| =
            |sphTildeVel4 B H i z 0| ^ 2 := (sq _).symm
        have hsq1 : |sphTildeVel4 B H i z 1| * |sphTildeVel4 B H i z 1| =
            |sphTildeVel4 B H i z 1| ^ 2 := (sq _).symm
        rw [hsq0] at m00; rw [hsq1] at m11
        linarith only [m00, m01, m10, m11, hcross]
      calc _ ≤ 2 * C_H * (2 * c_γ⁻¹ * sphLapseBT4 B H i z * sphVel4 B H i z 0) :=
            hsum_tv.trans (mul_le_mul_of_nonneg_left htv_le_v0 (by positivity))
        _ = (4 * C_H * c_γ⁻¹) * sphLapseBT4 B H i z * sphVel4 B H i z 0 := by ring
        _ ≤ (4 * C_H * c_γ⁻¹) * (1 + (sphLapseBT4 B H i z) ^ 2) * sphVel4 B H i z 0 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbT_le_1sq (by positivity)) hv0_pos.le
    have t3 : |2 * sphVel4 B H i z 1 *
        (∑ E : Fin 2, ∑ D : Fin 2,
          γ_chart H i z E D * pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z *
            sphTildeVel4 B H i z D)| ≤
        16 * C_H ^ 2 * (1 + c_γ⁻¹ / c_0) *
          (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hv1_pos]
      have h2tv : ∀ D : Fin 2,
          2 * sphVel4 B H i z 1 * |sphTildeVel4 B H i z D| ≤
            sphVel4 B H i z 1 + (c_γ⁻¹ / c_0) * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 0 := by
        intro D
        have h1 : 2 * |sphTildeVel4 B H i z D| ≤ 1 + (sphTildeVel4 B H i z D) ^ 2 := by
          nlinarith only [sq_nonneg (|sphTildeVel4 B H i z D| - 1), sq_abs (sphTildeVel4 B H i z D)]
        have h2 : (sphTildeVel4 B H i z D) ^ 2 ≤
            2 * c_γ⁻¹ * sphLapseBT4 B H i z * sphVel4 B H i z 0 := by
          have hle : (sphTildeVel4 B H i z D) ^ 2 ≤
              (sphTildeVel4 B H i z 0) ^ 2 + (sphTildeVel4 B H i z 1) ^ 2 := by
            fin_cases D <;> simp [sq_nonneg]
          exact hle.trans htv_le_v0
        calc 2 * sphVel4 B H i z 1 * |sphTildeVel4 B H i z D|
            = sphVel4 B H i z 1 * (2 * |sphTildeVel4 B H i z D|) := by ring
          _ ≤ sphVel4 B H i z 1 * (1 + (sphTildeVel4 B H i z D) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hv1_pos.le
          _ = sphVel4 B H i z 1 + sphVel4 B H i z 1 * (sphTildeVel4 B H i z D) ^ 2 := by ring
          _ ≤ sphVel4 B H i z 1 +
                ((2 * c_0)⁻¹ * sphLapseBT4 B H i z) *
                  (2 * c_γ⁻¹ * sphLapseBT4 B H i z * sphVel4 B H i z 0) :=
              add_le_add le_rfl (mul_le_mul hv1_le_bT h2 (sq_nonneg _) (by positivity))
          _ = sphVel4 B H i z 1 + (c_γ⁻¹ / c_0) * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 0 := by
              rw [mul_inv_rev, div_eq_mul_inv]; ring
      have hm : ∀ E D : Fin 2,
          2 * sphVel4 B H i z 1 *
            |γ_chart H i z E D * pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z *
              sphTildeVel4 B H i z D| ≤
          4 * C_H ^ 2 * (1 + c_γ⁻¹ / c_0) *
            (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
        intro E D
        rw [abs_mul, abs_mul]
        have hgb : |γ_chart H i z E D| * |pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z| ≤
            2 * C_H ^ 2 := by
          calc _ ≤ (2 * C_H) * C_H :=
                mul_le_mul (hγ_entry E D) (hbv_ang E A) (abs_nonneg _) (by positivity)
            _ = 2 * C_H ^ 2 := by ring
        calc 2 * sphVel4 B H i z 1 *
              (|γ_chart H i z E D| * |pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z| *
                |sphTildeVel4 B H i z D|)
            = (|γ_chart H i z E D| * |pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z|) *
                (2 * sphVel4 B H i z 1 * |sphTildeVel4 B H i z D|) := by ring
          _ ≤ (2 * C_H ^ 2) *
                (sphVel4 B H i z 1 + (c_γ⁻¹ / c_0) * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 0) :=
              mul_le_mul hgb (h2tv D) (by positivity) (by positivity)
          _ ≤ 4 * C_H ^ 2 * (1 + c_γ⁻¹ / c_0) *
                (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
              have hdiff : 4 * C_H ^ 2 * (1 + c_γ⁻¹ / c_0) *
                    (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) -
                  (2 * C_H ^ 2) *
                    (sphVel4 B H i z 1 + (c_γ⁻¹ / c_0) * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 0) =
                  2 * C_H ^ 2 * (sphVel4 B H i z 1 + 2 * sphVel4 B H i z 0 +
                    2 * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 0 +
                    2 * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 1) +
                  2 * C_H ^ 2 * (c_γ⁻¹ / c_0) * (2 * sphVel4 B H i z 0 + 2 * sphVel4 B H i z 1 +
                    (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 0 +
                    2 * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 1) := by ring
              have hpos_diff : 0 ≤ 2 * C_H ^ 2 * (sphVel4 B H i z 1 + 2 * sphVel4 B H i z 0 +
                    2 * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 0 +
                    2 * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 1) +
                  2 * C_H ^ 2 * (c_γ⁻¹ / c_0) * (2 * sphVel4 B H i z 0 + 2 * sphVel4 B H i z 1 +
                    (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 0 +
                    2 * (sphLapseBT4 B H i z) ^ 2 * sphVel4 B H i z 1) := by positivity
              linarith only [hdiff, hpos_diff]
      have hsum4 : 2 * sphVel4 B H i z 1 *
          |∑ E : Fin 2, ∑ D : Fin 2,
            γ_chart H i z E D * pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z *
              sphTildeVel4 B H i z D| ≤
          16 * C_H ^ 2 * (1 + c_γ⁻¹ / c_0) *
            (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
        have h1 : |∑ E : Fin 2, ∑ D : Fin 2,
            γ_chart H i z E D * pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z *
              sphTildeVel4 B H i z D| ≤
            ∑ E : Fin 2, ∑ D : Fin 2,
              |γ_chart H i z E D * pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z *
                sphTildeVel4 B H i z D| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E _ =>
            Finset.abs_sum_le_sum_abs _ _)
        calc _ ≤ 2 * sphVel4 B H i z 1 * (∑ E : Fin 2, ∑ D : Fin 2,
                |γ_chart H i z E D * pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z *
                  sphTildeVel4 B H i z D|) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ∑ E : Fin 2, ∑ D : Fin 2,
                (2 * sphVel4 B H i z 1 *
                  |γ_chart H i z E D * pderiv4 (angIdx4 A) (fun r => bv_chart H i r E) z *
                    sphTildeVel4 B H i z D|) := by
              simp only [Finset.mul_sum]
          _ ≤ ∑ _E : Fin 2, ∑ _D : Fin 2,
                (4 * C_H ^ 2 * (1 + c_γ⁻¹ / c_0) *
                  (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1)) :=
              Finset.sum_le_sum fun E _ => Finset.sum_le_sum fun D _ => hm E D
          _ = 16 * C_H ^ 2 * (1 + c_γ⁻¹ / c_0) *
                (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
              simp only [Fin.sum_univ_two]; ring
      exact hsum4
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have hC1_exp : C_1 * (1 + (sphLapseBT4 B H i z) ^ 2) *
          (sphVel4 B H i z 0 + sphVel4 B H i z 1) =
        (2 * C_H / c_0) * (1 + (sphLapseBT4 B H i z) ^ 2) * sphVel4 B H i z 0 +
        (4 * C_H * c_γ⁻¹) * (1 + (sphLapseBT4 B H i z) ^ 2) * sphVel4 B H i z 0 +
        16 * C_H ^ 2 * (1 + c_γ⁻¹ / c_0) *
          (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) +
        ((2 * C_H / c_0 + 4 * C_H * c_γ⁻¹) * (1 + (sphLapseBT4 B H i z) ^ 2) *
          sphVel4 B H i z 1 +
          1 * (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1)) := by
      dsimp [C_1]; ring
    have hex : 0 ≤ (2 * C_H / c_0 + 4 * C_H * c_γ⁻¹) * (1 + (sphLapseBT4 B H i z) ^ 2) *
        sphVel4 B H i z 1 +
        1 * (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by
      positivity
    linarith only [t1, t2, t3, hex, hC1_exp]
  -- Extrinsic pullback norm of X_ang = S̃_A - Z_A P
  have hx_ang_norm : (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * X_ang γ|) ≤
      C_obs * (1 + |sphCovW4 B H i z A|) := by
    have hsplit_ν : ∀ ν : Fin 4,
        (∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * X_ang γ) =
          (∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * sphScreenLift4 B H i z A γ) -
            sphBoostZ4 B H i z A * pderiv4 0 (fun z' => Φ_inv z' ν) z := by
      intro ν
      fin_cases A <;>
        simp [X_ang, sphScreenLift4, Fin.sum_univ_four] <;> ring
    simp_rw [hsplit_ν]
    have htri_sum : (∑ ν : Fin 4,
        |(∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * sphScreenLift4 B H i z A γ) -
          sphBoostZ4 B H i z A * pderiv4 0 (fun z' => Φ_inv z' ν) z|) ≤
        (∑ ν : Fin 4, |∑ γ : Fin 4,
          pderiv4 γ (fun z' => Φ_inv z' ν) z * sphScreenLift4 B H i z A γ|) +
        |sphBoostZ4 B H i z A| * (∑ ν : Fin 4, |pderiv4 0 (fun z' => Φ_inv z' ν) z|) := by
      calc _ ≤ ∑ ν : Fin 4,
              (|∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * sphScreenLift4 B H i z A γ| +
                |sphBoostZ4 B H i z A| * |pderiv4 0 (fun z' => Φ_inv z' ν) z|) :=
            Finset.sum_le_sum fun ν _ => by rw [← abs_mul]; exact abs_sub _ _
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hZbT : |sphBoostZ4 B H i z A| * sphLapseBT4 B H i z = |sphCovW4 B H i z A| := by
      unfold sphBoostZ4
      rw [abs_div, abs_of_pos hbT_pos, div_mul_cancel₀ _ hbT_pos.ne']
    calc _ ≤ C_obs + |sphBoostZ4 B H i z A| * (C_obs * sphLapseBT4 B H i z) :=
          htri_sum.trans (add_le_add (hobs_S A)
            (mul_le_mul_of_nonneg_left hobs_P (abs_nonneg _)))
      _ = C_obs * (1 + |sphBoostZ4 B H i z A| * sphLapseBT4 B H i z) := by ring
      _ = C_obs * (1 + |sphCovW4 B H i z A|) := by rw [hZbT]
  have hu0_norm : (∑ μ : Fin 4, |u0 μ|) = 1 := by
    simp [u0, Fin.sum_univ_four]
  rw [hu0_norm, mul_one] at hkm
  have hdg_nn := extMetricDerivSum4_nonneg g_ext B.c w
  have hrhs_km : 3 * (∑ ν : Fin 4, |∑ γ : Fin 4, pderiv4 γ (fun z' => Φ_inv z' ν) z * X_ang γ|) *
      extMetricDerivSum4 g_ext B.c w ≤
      3 * C_obs * (1 + |sphCovW4 B H i z A|) * extMetricDerivSum4 g_ext B.c w := by
    calc _ ≤ 3 * (C_obs * (1 + |sphCovW4 B H i z A|)) * extMetricDerivSum4 g_ext B.c w :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx_ang_norm (by norm_num)) hdg_nn
      _ = 3 * C_obs * (1 + |sphCovW4 B H i z A|) * extMetricDerivSum4 g_ext B.c w := by ring
  have h1 := abs_le.mp (hkm.trans hrhs_km)
  have h2 := abs_le.mp hKW_abs
  have h2_le : 2 * |pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) w| ≤
      2 * (C_covW * ((1 + (sphLapseBT4 B H i z) ^ 2) *
        (sphVel4 B H i z 0 + sphVel4 B H i z 1) +
        (1 + |sphCovW4 B H i z A|) * extMetricDerivSum4 g_ext B.c w)) := by
    have hCcovW_exp : C_covW * ((1 + (sphLapseBT4 B H i z) ^ 2) *
          (sphVel4 B H i z 0 + sphVel4 B H i z 1) +
          (1 + |sphCovW4 B H i z A|) * extMetricDerivSum4 g_ext B.c w) =
        C_1 * (1 + (sphLapseBT4 B H i z) ^ 2) * (sphVel4 B H i z 0 + sphVel4 B H i z 1) +
        3 * C_obs * (1 + |sphCovW4 B H i z A|) * extMetricDerivSum4 g_ext B.c w +
        (3 * C_obs + 1) * (1 + (sphLapseBT4 B H i z) ^ 2) *
          (sphVel4 B H i z 0 + sphVel4 B H i z 1) +
        (C_1 + 1) * (1 + |sphCovW4 B H i z A|) * extMetricDerivSum4 g_ext B.c w := by
      dsimp [C_covW]; ring
    have hex1 : 0 ≤ (3 * C_obs + 1) * (1 + (sphLapseBT4 B H i z) ^ 2) *
        (sphVel4 B H i z 0 + sphVel4 B H i z 1) := by positivity
    have hex2 : 0 ≤ (C_1 + 1) * (1 + |sphCovW4 B H i z A|) *
        extMetricDerivSum4 g_ext B.c w := by positivity
    rcases le_total 0 (pderiv4 0 (fun q => sphCovW4 B H i (Φ q) A) w) with hp | hn
    · rw [abs_of_nonneg hp]; linarith only [h1.1, h1.2, h2.1, h2.2, hex1, hex2, hCcovW_exp]
    · rw [abs_of_nonpos hn]; linarith only [h1.1, h1.2, h2.1, h2.2, hex1, hex2, hCcovW_exp]
  linarith only [h2_le]

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
