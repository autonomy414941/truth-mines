/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.UnadaptedSpatialGeometry5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

-- The transverse Ricci equation on the original, non-affinely
-- parametrized vacuum horizon; the surface gravity term is retained.
theorem ricci5_collarBeltMetric5_horizon_spatial_spatial
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (hz0 : z 0=0) (a b : Fin 3) :
    ricci5 (collarBeltMetric5 S g) z (spatialIdx5 a) (spatialIdx5 b) =
      - pderiv5 0 (pderiv5 1
          (fun w => collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a))) z +
        nativeHorizonTensor S g (projBelt5_3 z) a b +
        (1/2:ℝ)*pderiv5 1 (fun w => collarBeltMetric5 S g w 0 0) z *
          pderiv5 1 (fun w => collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a)) z := by
  let G := collarBeltMetric5 S g
  let A := spatialIdx5 a
  let B := spatialIdx5 b
  let x := projBelt5_3 z
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hG_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G w μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono (fun _ h => h.1)
  have hdG_sm : ∀ α μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv5 α (fun w => G w μ ν)) (collarBeltRegSet5 S g) :=
    fun α μ ν => contDiffOn_pderiv5_of_isOpen hOpenReg (hG_sm μ ν) α
  have hinv_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (G w)⁻¹ μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => Coordinate.smooth_inv hG_sm (fun _ hw => hw.2) μ ν
  have hΓ_sm : ∀ σ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => christoffel5 G w σ μ ν) (collarBeltRegSet5 S g) :=
    fun σ μ ν => Coordinate.smooth_christoffel basisVec5 hOpenReg hG_sm (fun _ hw => hw.2) σ μ ν
  have hG_symm : ∀ w ∈ collarBeltRegSet5 S g, (G w).IsSymm :=
    fun w hw => collarBeltMetric5_isSymm S (fun u hu => (D.vacuum.lorentzian u hu).isSymm) hw.1
  have hΓ_symm : ∀ w ∈ collarBeltRegSet5 S g, ∀ σ μ ν : Fin 5,
      christoffel5 G w σ μ ν = christoffel5 G w σ ν μ :=
    fun w hw σ μ ν => Coordinate.christoffel_symm basisVec5 hOpenReg hG_symm hw σ μ ν
  obtain ⟨hi10, hi11, hi1c, _, _⟩ := collarBeltMetric5_inv_horizon_entries D hz hz1
  obtain ⟨hc100, hc110_raw, hc1c0, hc1c1, hc1cd, hcc00, hccd0, _⟩ :=
    christoffel5_collarBeltMetric5_horizon_eval D hz hz1
  obtain ⟨hd_inv11, hd_inv1e, _⟩ := pderiv5_one_inv_one_row_col_horizon D hz hz1 hz0
  have hc110 : christoffel5 G z 1 1 0 = (1/2:ℝ)*pderiv5 1 (fun w => G w 0 0) z := hc110_raw
  have hc000 : christoffel5 G z 0 0 0 = -(1/2:ℝ)*pderiv5 1 (fun w => G w 0 0) z :=
    christoffel5_collarBeltMetric5_zero D hz 0 0
  -- Tangential derivatives of `∂_1 G_{c+2, 0}` on `{w 1 = 0}`:
  have hp_twist : ∀ c d : Fin 3,
      pderiv5 (spatialIdx5 c) (pderiv5 1 (fun w => G w (spatialIdx5 d) 0)) z =
        - pderiv3 c (fun u => nativeTwist S g u d) x := by
    intro c d
    have h1 := pderiv5_spatial_of_zeroTime_eq_projBelt (hdG_sm 1 (spatialIdx5 d) 0) hOpenReg
      (nativeTwist_smooth D d).neg
      (fun w hw hw1 hw0 => pderiv5_one_collarBeltMetric5_spatial_zero_eq D hw.1 hw1 hw0 d)
      hz hz1 hz0 c
    have hd_tw : DifferentiableAt ℝ (fun u => nativeTwist S g u d) x :=
      ((nativeTwist_smooth D d).contDiffAt
        (isOpen_beltDomain3.mem_nhds (by simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2))).differentiableAt
        (by simp)
    have hneg3 : pderiv3 c (fun u => - nativeTwist S g u d) x =
        - pderiv3 c (fun u => nativeTwist S g u d) x := by
      have hfn : (fun u => - nativeTwist S g u d) = fun u => (-1 : ℝ) * nativeTwist S g u d := by
        ext u; ring
      rw [hfn]
      unfold pderiv3 Coordinate.partialAlong
      rw [(hd_tw.hasFDerivAt.const_mul (-1)).fderiv]; simp
    exact h1.trans hneg3
  -- 1. `σ = 0` derivative terms: `∂_0 Γ^0_{B A}(z) - ∂_B Γ^0_{0 A}(z)`:
  have hd_0_BA : pderiv5 0 (fun w => christoffel5 G w 0 B A) z =
      -(1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun w => G w B A)) z := by
    have hev : (fun w => christoffel5 G w 0 B A) =ᶠ[𝓝 z]
        fun w => (-(1 / 2 : ℝ)) * pderiv5 1 (fun u => G u B A) w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw using
        christoffel5_collarBeltMetric5_zero D hw B A
    rw [pderiv5_congr_nhds hev 0,
        pderiv5_const_mul (-(1 / 2 : ℝ))
          (((hdG_sm 1 B A).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) 0]
  have hd_B_00A : pderiv5 B (fun w => christoffel5 G w 0 0 A) z =
      (1 / 2 : ℝ) * pderiv3 b (fun u => nativeTwist S g u a) x := by
    have hev : (fun w => christoffel5 G w 0 0 A) =ᶠ[𝓝 z]
        fun w => (-(1 / 2 : ℝ)) * pderiv5 1 (fun u => G u A 0) w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      rw [hΓ_symm w hw 0 0 A, christoffel5_collarBeltMetric5_zero D hw A 0]
    rw [pderiv5_congr_nhds hev B,
        pderiv5_const_mul (-(1 / 2 : ℝ))
          (((hdG_sm 1 A 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) B,
        hp_twist b a]
    ring
  -- 2. `σ = 1` derivative terms: `∂_1 Γ^1_{B A}(z) - ∂_B Γ^1_{1 A}(z)`:
  have hd_B_11A : pderiv5 B (fun w => christoffel5 G w 1 1 A) z =
      -(1 / 2 : ℝ) * pderiv3 b (fun u => nativeTwist S g u a) x := by
    have h1 := pderiv5_spatial_of_zeroTime_eq_projBelt (hΓ_sm 1 1 A) hOpenReg
      (contDiffOn_const.mul (nativeTwist_smooth D a).neg)
      (fun w hw hw1 hw0 => by
        rw [hΓ_symm w hw 1 1 A,
            (christoffel5_collarBeltMetric5_horizon_eval D hw hw1).2.2.2.1 a,
            pderiv5_one_collarBeltMetric5_spatial_zero_eq D hw.1 hw1 hw0 a])
      hz hz1 hz0 b
    have hd_tw : DifferentiableAt ℝ (fun u => nativeTwist S g u a) x :=
      ((nativeTwist_smooth D a).contDiffAt
        (isOpen_beltDomain3.mem_nhds (by simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2))).differentiableAt
        (by simp)
    have h3 : pderiv3 b (fun u => (1 / 2 : ℝ) * (- nativeTwist S g u a)) x =
        -(1 / 2 : ℝ) * pderiv3 b (fun u => nativeTwist S g u a) x := by
      have hfn : (fun u => (1 / 2 : ℝ) * (- nativeTwist S g u a)) =
          fun u => (-(1 / 2 : ℝ)) * nativeTwist S g u a := by ext u; ring
      rw [hfn]
      unfold pderiv3 Coordinate.partialAlong
      rw [(hd_tw.hasFDerivAt.const_mul (-(1 / 2 : ℝ))).fderiv]; simp
    exact h1.trans h3
  have hd_1_1BA : pderiv5 1 (fun w => christoffel5 G w 1 B A) z =
      -(1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun w => G w B A)) z -
      (1 / 2 : ℝ) * (pderiv3 b (fun u => nativeTwist S g u a) x +
        pderiv3 a (fun u => nativeTwist S g u b) x) +
      (∑ e : Fin 3, nativeTwist S g x e * christoffel3 (S.sectionChartMetric3 g) x e b a) +
      (1/2:ℝ)*pderiv5 1 (fun w => G w 0 0) z * pderiv5 1 (fun w => G w B A) z := by
    let S3 : Fin 3 → Vec5 → ℝ := fun e w =>
      pderiv5 B (fun u => G u A (spatialIdx5 e)) w +
      pderiv5 A (fun u => G u B (spatialIdx5 e)) w -
      pderiv5 (spatialIdx5 e) (fun u => G u B A) w
    have hS3_sm : ∀ e : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (S3 e) (collarBeltRegSet5 S g) :=
      fun e => ((hdG_sm B A (spatialIdx5 e)).add (hdG_sm A B (spatialIdx5 e))).sub
        (hdG_sm (spatialIdx5 e) B A)
    have hev_Γ : (fun w => christoffel5 G w 1 B A) =ᶠ[𝓝 z]
        fun w =>
          (1 / 2 : ℝ) * (pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w -
            pderiv5 0 (fun u => G u B A) w) -
          (1 / 2 : ℝ) * ((G w)⁻¹ 1 1 * pderiv5 1 (fun u => G u B A) w) +
          (1 / 2 : ℝ) * ∑ e : Fin 3, (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      have hi10_w : (G w)⁻¹ 1 0 = 1 := by rw [collarBeltMetric5_inv_eq D hw]; rfl
      have hp_B1 : pderiv5 B (fun u => G u A 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 B A).2
      have hp_A1 : pderiv5 A (fun u => G u B 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 A B).2
      unfold christoffel5 Coordinate.christoffel
      rw [Fin.sum_univ_five, Fin.sum_univ_three, hi10_w]
      change (1 / 2 : ℝ) * (1 * _ + (G w)⁻¹ 1 1 *
          (pderiv5 B (fun u => G u A 1) w + pderiv5 A (fun u => G u B 1) w -
            pderiv5 1 (fun u => G u B A) w) +
        (G w)⁻¹ 1 2 * _ + (G w)⁻¹ 1 3 * _ + (G w)⁻¹ 1 4 * _) = _
      rw [hp_B1, hp_A1]
      dsimp [S3, spatialIdx5]
      ring
    have hdiff_at : ∀ {F : Vec5 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F (collarBeltRegSet5 S g) →
        DifferentiableAt ℝ F z :=
      fun hF => (hF.contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hterm1 : pderiv5 1
        (fun w => (1 / 2 : ℝ) * (pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w -
          pderiv5 0 (fun u => G u B A) w)) z =
        -(1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun w => G w B A)) z -
        (1 / 2 : ℝ) * (pderiv3 b (fun u => nativeTwist S g u a) x +
          pderiv3 a (fun u => nativeTwist S g u b) x) := by
      rw [pderiv5_const_mul (1 / 2 : ℝ)
            (f := fun w => pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w -
              pderiv5 0 (fun u => G u B A) w)
            (((hdiff_at (hdG_sm B A 0)).add (hdiff_at (hdG_sm A B 0))).sub (hdiff_at (hdG_sm 0 B A))) 1,
          pderiv5_sub
            (f₁ := fun w => pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w)
            (f₂ := fun w => pderiv5 0 (fun u => G u B A) w)
            ((hdiff_at (hdG_sm B A 0)).add (hdiff_at (hdG_sm A B 0)))
            (hdiff_at (hdG_sm 0 B A)) 1,
          pderiv5_add
            (f₁ := fun w => pderiv5 B (fun u => G u A 0) w)
            (f₂ := fun w => pderiv5 A (fun u => G u B 0) w)
            (hdiff_at (hdG_sm B A 0)) (hdiff_at (hdG_sm A B 0)) 1]
      change (1 / 2 : ℝ) * ((pderiv5 1 (pderiv5 B (fun u => G u A 0)) z +
          pderiv5 1 (pderiv5 A (fun u => G u B 0)) z) -
          pderiv5 1 (pderiv5 0 (fun u => G u B A)) z) = _
      have hcomm1 : pderiv5 1 (pderiv5 B (fun u => G u A 0)) z =
          pderiv5 B (pderiv5 1 (fun u => G u A 0)) z :=
        Coordinate.partial_comm basisVec5 hOpenReg (hG_sm A 0) hz 1 B
      have hcomm2 : pderiv5 1 (pderiv5 A (fun u => G u B 0)) z =
          pderiv5 A (pderiv5 1 (fun u => G u B 0)) z :=
        Coordinate.partial_comm basisVec5 hOpenReg (hG_sm B 0) hz 1 A
      have hcomm3 : pderiv5 1 (pderiv5 0 (fun u => G u B A)) z =
          pderiv5 0 (pderiv5 1 (fun u => G u B A)) z :=
        Coordinate.partial_comm basisVec5 hOpenReg (hG_sm B A) hz 1 0
      rw [hcomm1, hcomm2, hcomm3, hp_twist b a, hp_twist a b]
      ring
    have hterm2 : pderiv5 1
        (fun w => (1 / 2 : ℝ) * ((G w)⁻¹ 1 1 * pderiv5 1 (fun u => G u B A) w)) z =
        -(1/2:ℝ)*pderiv5 1 (fun w => G w 0 0) z * pderiv5 1 (fun w => G w B A) z := by
      rw [pderiv5_const_mul (1 / 2 : ℝ)
            (f := fun w => (G w)⁻¹ 1 1 * pderiv5 1 (fun u => G u B A) w)
            ((hdiff_at (hinv_sm 1 1)).mul (hdiff_at (hdG_sm 1 B A))) 1,
          pderiv5_mul
            (f₁ := fun w => (G w)⁻¹ 1 1)
            (f₂ := fun w => pderiv5 1 (fun u => G u B A) w)
            (hdiff_at (hinv_sm 1 1)) (hdiff_at (hdG_sm 1 B A)) 1]
      dsimp only [G] at hd_inv11 hi11 ⊢
      rw [hd_inv11, hi11]
      ring
    have hS3_eval : ∀ e : Fin 3, S3 e z =
        pderiv3 b (fun u => S.sectionChartMetric3 g u a e) x +
        pderiv3 a (fun u => S.sectionChartMetric3 g u b e) x -
        pderiv3 e (fun u => S.sectionChartMetric3 g u b a) x := by
      intro e
      have hp_sp : ∀ p q r : Fin 3,
          pderiv5 (spatialIdx5 p) (fun w => G w (spatialIdx5 q) (spatialIdx5 r)) z =
          pderiv3 p (fun u => S.sectionChartMetric3 g u q r) x := fun p q r =>
        pderiv5_spatial_of_zeroTime_eq_projBelt (hG_sm (spatialIdx5 q) (spatialIdx5 r)) hOpenReg
          (sectionChartMetric3_smooth D q r)
          (fun w hw hw1 hw0 => sectionChartMetric3_matches_zeroTime hw hw1 hw0 q r)
          hz hz1 hz0 p
      dsimp [S3, A, B]
      rw [hp_sp b a e, hp_sp a b e, hp_sp e b a]
    have hterm3 : pderiv5 1
        (fun w => (1 / 2 : ℝ) * ∑ e : Fin 3, (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w) z =
        ∑ f : Fin 3, nativeTwist S g x f * christoffel3 (S.sectionChartMetric3 g) x f b a := by
      have hdc : ∀ e ∈ (Finset.univ : Finset (Fin 3)),
          DifferentiableAt ℝ (fun w => (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w) z :=
        fun e _ => (hdiff_at (hinv_sm 1 (spatialIdx5 e))).mul (hdiff_at (hS3_sm e))
      rw [pderiv5_const_mul (1 / 2 : ℝ) (DifferentiableAt.fun_sum hdc) 1,
          pderiv5_sum Finset.univ hdc 1]
      have heach : ∀ e : Fin 3,
          pderiv5 1 (fun w => (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w) z =
            nativeTwistUpper S g x e * S3 e z := fun e => by
        rw [pderiv5_mul (f₁ := fun w => (G w)⁻¹ 1 (spatialIdx5 e)) (f₂ := S3 e)
            (hdiff_at (hinv_sm 1 (spatialIdx5 e))) (hdiff_at (hS3_sm e)) 1]
        dsimp only [G, x] at hd_inv1e hi1c ⊢
        rw [hd_inv1e e, hi1c e, zero_mul, add_zero]
      simp_rw [heach, nativeTwistUpper, hS3_eval, Finset.sum_mul]
      have hx_mem : x ∈ beltDomain3 := by
        simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2
      have hγ_inv_symm : (S.sectionChartMetric3 g x)⁻¹.IsSymm :=
        (sectionChartMetric3_isSymm D hx_mem).inv
      have hsym_ef : ∀ e f : Fin 3,
          (S.sectionChartMetric3 g x)⁻¹ e f = (S.sectionChartMetric3 g x)⁻¹ f e :=
        fun e f => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hγ_inv_symm f) e
      unfold christoffel3 Coordinate.christoffel
      simp_rw [Fin.sum_univ_three]
      rw [hsym_ef 0 1, hsym_ef 0 2, hsym_ef 1 2,
          hsym_ef 1 0, hsym_ef 2 0, hsym_ef 2 1]
      ring
    let F1 : Vec5 → ℝ := fun w =>
      (1 / 2 : ℝ) * (pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w -
        pderiv5 0 (fun u => G u B A) w)
    let F2 : Vec5 → ℝ := fun w =>
      (1 / 2 : ℝ) * ((G w)⁻¹ 1 1 * pderiv5 1 (fun u => G u B A) w)
    let F3 : Vec5 → ℝ := fun w =>
      (1 / 2 : ℝ) * ∑ e : Fin 3, (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w
    have hdF1 : DifferentiableAt ℝ F1 z :=
      hdiff_at (contDiffOn_const.mul (((hdG_sm B A 0).add (hdG_sm A B 0)).sub (hdG_sm 0 B A)))
    have hdF2 : DifferentiableAt ℝ F2 z :=
      hdiff_at (contDiffOn_const.mul ((hinv_sm 1 1).mul (hdG_sm 1 B A)))
    have hdF3 : DifferentiableAt ℝ F3 z :=
      hdiff_at (contDiffOn_const.mul (ContDiffOn.sum fun e _ =>
        (hinv_sm 1 (spatialIdx5 e)).mul (hS3_sm e)))
    rw [pderiv5_congr_nhds hev_Γ 1]
    change pderiv5 1 (fun w => (F1 w - F2 w) + F3 w) z = _
    rw [pderiv5_add (f₁ := fun w => F1 w - F2 w) (f₂ := F3) (hdF1.sub hdF2) hdF3 1,
        pderiv5_sub (f₁ := F1) (f₂ := F2) hdF1 hdF2 1,
        hterm1, hterm2, hterm3]
    ring
  -- 3. `σ = E ∈ {2, 3, 4}` derivative terms match 3D `∂_e Γ^{(3)e}_{ba} - ∂_b Γ^{(3)e}_{ea}`:
  have hd_sp_Γ : ∀ f e c d : Fin 3,
      pderiv5 (spatialIdx5 f)
        (fun w => christoffel5 G w (spatialIdx5 e) (spatialIdx5 c) (spatialIdx5 d)) z =
      pderiv3 f (fun u => christoffel3 (S.sectionChartMetric3 g) u e c d) x :=
    fun f e c d =>
      pderiv5_spatial_of_zeroTime_eq_projBelt (hΓ_sm (spatialIdx5 e) (spatialIdx5 c) (spatialIdx5 d))
        hOpenReg (contDiffOn_christoffel3_section D e c d)
        (fun w hw hw1 hw0 => christoffel5_horizon_spatial_eq_christoffel3 D hw hw1 hw0 e c d)
        hz hz1 hz0 f
  -- 4. Assemble `ricci5 G z A B`:
  have hc0_01 : christoffel5 G z 0 0 1 = 0 := by
    rw [christoffel5_collarBeltMetric5_zero D hz 0 1,
        (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 1 0).2, mul_zero]
  have hc0_1c : ∀ c : Fin 3, christoffel5 G z 0 1 (spatialIdx5 c) = 0 := fun c => by
    rw [christoffel5_collarBeltMetric5_zero D hz 1 (spatialIdx5 c),
        (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 1 (spatialIdx5 c)).1, mul_zero]
  have hc0_c1 : ∀ c : Fin 3, christoffel5 G z 0 (spatialIdx5 c) 1 = 0 := fun c => by
    rw [hΓ_symm z hz 0 (spatialIdx5 c) 1, hc0_1c c]
  have hc0_0c : ∀ c : Fin 3,
      christoffel5 G z 0 0 (spatialIdx5 c) = (1 / 2 : ℝ) * nativeTwist S g x c := fun c => by
    rw [christoffel5_collarBeltMetric5_zero D hz 0 (spatialIdx5 c),
        pderiv5_one_collarBeltMetric5_zero_spatial_eq D hz.1 hz1 hz0 c]
    ring
  have hc0_c0 : ∀ c : Fin 3,
      christoffel5 G z 0 (spatialIdx5 c) 0 = (1 / 2 : ℝ) * nativeTwist S g x c := fun c => by
    rw [hΓ_symm z hz 0 (spatialIdx5 c) 0, hc0_0c c]
  have hc1_1c : ∀ c : Fin 3,
      christoffel5 G z 1 1 (spatialIdx5 c) = -(1 / 2 : ℝ) * nativeTwist S g x c := fun c => by
    rw [hΓ_symm z hz 1 1 (spatialIdx5 c), hc1c1 c,
        pderiv5_one_collarBeltMetric5_spatial_zero_eq D hz.1 hz1 hz0 c]
    ring
  have hc1_c1 : ∀ c : Fin 3,
      christoffel5 G z 1 (spatialIdx5 c) 1 = -(1 / 2 : ℝ) * nativeTwist S g x c := fun c => by
    rw [hΓ_symm z hz 1 (spatialIdx5 c) 1, hc1_1c c]
  have hc1_0c : ∀ c : Fin 3, christoffel5 G z 1 0 (spatialIdx5 c) = 0 := fun c => by
    rw [hΓ_symm z hz 1 0 (spatialIdx5 c), hc1c0 c]
  have hcc_0d : ∀ c d : Fin 3, christoffel5 G z (spatialIdx5 c) 0 (spatialIdx5 d) = 0 :=
    fun c d => by rw [hΓ_symm z hz (spatialIdx5 c) 0 (spatialIdx5 d), hccd0 c d]
  have hc1_11 : christoffel5 G z 1 1 1 = 0 := christoffel5_collarBeltMetric5_one_one D hz 1
  have hx_mem : x ∈ beltDomain3 := by simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  have hΓ3_symm : ∀ e c d : Fin 3,
      christoffel3 (S.sectionChartMetric3 g) x e c d =
        christoffel3 (S.sectionChartMetric3 g) x e d c :=
    fun e c d => Coordinate.christoffel_symm basisVec3 isOpen_beltDomain3
      (fun u hu => sectionChartMetric3_isSymm D hu) hx_mem e c d
  unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann
  rw [Fin.sum_univ_five]
  simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
    show (3 : Fin 5) = spatialIdx5 1 from rfl,
    show (4 : Fin 5) = spatialIdx5 2 from rfl]
  rw [hd_0_BA, hd_B_00A, hd_1_1BA, hd_B_11A]
  simp_rw [Fin.sum_univ_five]
  simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
    show (3 : Fin 5) = spatialIdx5 1 from rfl,
    show (4 : Fin 5) = spatialIdx5 2 from rfl]
  dsimp only [G, A, B, x] at *
  rw [hd_sp_Γ 0 0 b a, hd_sp_Γ b 0 0 a,
      hd_sp_Γ 1 1 b a, hd_sp_Γ b 1 1 a,
      hd_sp_Γ 2 2 b a, hd_sp_Γ b 2 2 a]
  simp only [hc000, hc0_01, hc0_0c, hc0_c0, hc0_1c, hc0_c1,
    hc110, hc1_11, hc1_1c, hc1_c1, hc1c0, hc1_0c, hc1cd,
    hccd0, hcc_0d, christoffel5_horizon_spatial_eq_christoffel3 D hz hz1 hz0]
  unfold nativeHorizonTensor ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3
  simp_rw [Fin.sum_univ_three]
  rw [hΓ3_symm 0 b a, hΓ3_symm 1 b a, hΓ3_symm 2 b a]
  ring


end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
