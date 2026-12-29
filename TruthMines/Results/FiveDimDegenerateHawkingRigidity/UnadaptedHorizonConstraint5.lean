/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.UnadaptedBeltReslicing5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- The unadapted vacuum horizon constraint. The time derivative of the
twist is retained, so no affine or torus-invariance condition is used. -/
lemma ricci5_collarBeltMetric5_horizon_zero_spatial
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (a : Fin 3) :
    ricci5 (collarBeltMetric5 S g) z 0 (spatialIdx5 a) =
      (1 / 2 : ℝ) *
        pderiv5 (spatialIdx5 a) (fun w => pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) w) z -
      (1/2 : ℝ)*pderiv5 0 (pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0)) z := by
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) :=
    isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hsub : collarBeltRegSet5 S g ⊆ collarBeltBox5 S := fun _ h => h.1
  have hG_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => collarBeltMetric5 S g w μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono hsub
  have hdG_sm : ∀ α μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pderiv5 α (fun u => collarBeltMetric5 S g u μ ν) w)
        (collarBeltRegSet5 S g) :=
    fun α μ ν => ((hG_sm μ ν).fderiv_of_isOpen hOpenReg (by simp)).clm_apply contDiffOn_const
  have hinv_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (collarBeltMetric5 S g w)⁻¹ μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => Coordinate.smooth_inv hG_sm (fun _ hw => hw.2) μ ν
  have hΓ_sm : ∀ σ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => christoffel5 (collarBeltMetric5 S g) w σ μ ν)
        (collarBeltRegSet5 S g) :=
    fun σ μ ν => Coordinate.smooth_christoffel basisVec5 hOpenReg hG_sm (fun _ hw => hw.2) σ μ ν
  have hA_ne1 : spatialIdx5 a ≠ 1 := by fin_cases a <;> decide
  obtain ⟨hc100, hc110, hc1a0, hc1a1, hc1ab, hcb00, hcbA0, htr⟩ :=
    christoffel5_collarBeltMetric5_horizon_eval D hz hz1
  -- 1. Tangential derivative of trace `∑ σ, ∂_A Γ^σ_{σ 0} = 0`:
  have hd_tr : ∑ σ : Fin 5,
      pderiv5 (spatialIdx5 a) (fun w => christoffel5 (collarBeltMetric5 S g) w σ σ 0) z = 0 := by
    have hd_each : ∀ σ ∈ (Finset.univ : Finset (Fin 5)),
        DifferentiableAt ℝ (fun w => christoffel5 (collarBeltMetric5 S g) w σ σ 0) z := fun σ _ =>
      ((hΓ_sm σ σ 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    rw [← pderiv5_sum Finset.univ hd_each (spatialIdx5 a)]
    exact pderiv5_eq_zero_of_horizon_const hOpenReg
      (ContDiffOn.sum fun σ _ => hΓ_sm σ σ 0)
      (fun w hw hw1 => (christoffel5_collarBeltMetric5_horizon_eval D hw hw1).2.2.2.2.2.2.2)
      hz hz1 hA_ne1
  -- The time derivative is retained before the twist is made invariant.
  have hd_0 : pderiv5 0
      (fun w => christoffel5 (collarBeltMetric5 S g) w 0 (spatialIdx5 a) 0) z =
      -(1/2 : ℝ)*pderiv5 0 (pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0)) z := by
    have hev : (fun w => christoffel5 (collarBeltMetric5 S g) w 0 (spatialIdx5 a) 0)=ᶠ[𝓝 z]
        fun w => -(1/2 : ℝ)*pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw using
        christoffel5_collarBeltMetric5_zero D hw (spatialIdx5 a) 0
    rw [pderiv5_congr_nhds hev 0,pderiv5_const_mul _
      (((hdG_sm 1 (spatialIdx5 a) 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) 0]
  have hd_B : ∀ b : Fin 3,
      pderiv5 (spatialIdx5 b)
        (fun w => christoffel5 (collarBeltMetric5 S g) w (spatialIdx5 b) (spatialIdx5 a) 0) z = 0 :=
    fun b => pderiv5_eq_zero_of_horizon_const hOpenReg (hΓ_sm (spatialIdx5 b) (spatialIdx5 a) 0)
      (fun w hw hw1 => (christoffel5_collarBeltMetric5_horizon_eval D hw hw1).2.2.2.2.2.2.1 b a)
      hz hz1 (by fin_cases b <;> decide)
  -- 3. Transverse derivative `∂_1 Γ^1_{A 0}(z)`:
  have hd_1 : pderiv5 1
      (fun w => christoffel5 (collarBeltMetric5 S g) w 1 (spatialIdx5 a) 0) z =
      (1 / 2 : ℝ) *
        pderiv5 (spatialIdx5 a) (fun w => pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) w) z +
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
        pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
    let W : Fin 3 → Vec5 → ℝ := fun c w =>
      pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 (spatialIdx5 c)) w +
      pderiv5 0 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) (spatialIdx5 c)) w -
      pderiv5 (spatialIdx5 c) (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w
    have hW_zero : ∀ c : Fin 3, W c z = 0 := fun c => by
      dsimp [W]
      have hc_ne1 : spatialIdx5 c ≠ 1 := by fin_cases c <;> decide
      rw [(pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hA_ne1 (spatialIdx5 c)).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 (spatialIdx5 a) (spatialIdx5 c),
          (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hc_ne1 (spatialIdx5 a)).2]
      ring
    have hev_Γ1 : (fun w => christoffel5 (collarBeltMetric5 S g) w 1 (spatialIdx5 a) 0) =ᶠ[𝓝 z]
        fun w => (1 / 2 : ℝ) * pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 0) w -
          (1 / 2 : ℝ) * ((collarBeltMetric5 S g w)⁻¹ 1 1 *
            pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w) +
          (1 / 2 : ℝ) * ∑ c : Fin 3, (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 c) * W c w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      have hinv_w := collarBeltMetric5_inv_eq D hw
      have hi10_w : (collarBeltMetric5 S g w)⁻¹ 1 0 = 1 := by rw [hinv_w]; rfl
      have hp_01 : pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 (spatialIdx5 a) 0).2
      have hp_A1 : pderiv5 0 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 0 (spatialIdx5 a)).2
      unfold christoffel5 Coordinate.christoffel
      rw [Fin.sum_univ_five, Fin.sum_univ_three, hi10_w]
      change (1 / 2 : ℝ) * (1 * _ + (collarBeltMetric5 S g w)⁻¹ 1 1 *
          (pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 1) w +
            pderiv5 0 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 1) w -
            pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w) +
        (collarBeltMetric5 S g w)⁻¹ 1 2 * _ +
        (collarBeltMetric5 S g w)⁻¹ 1 3 * _ +
        (collarBeltMetric5 S g w)⁻¹ 1 4 * _) = _
      rw [hp_01, hp_A1]
      dsimp [W, spatialIdx5]
      ring
    have hd_inv11 : pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1) z =
        - pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z := by
      have hev_i11 : (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1) =ᶠ[𝓝 z]
          fun w => - collarBeltMetric5 S g w 0 0 -
            ∑ c : Fin 3, collarBeltMetric5 S g w 0 (spatialIdx5 c) *
              (collarBeltMetric5 S g w)⁻¹ (spatialIdx5 c) 1 := by
        filter_upwards [hOpenReg.mem_nhds hz] with w hw
        have hinv_w := collarBeltMetric5_inv_eq D hw
        rw [hinv_w]
        simp only [Fin.sum_univ_three, gncBlockInvMat5, spatialIdx5, Fin.isValue]
        ring
      have hdiff_c : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
          DifferentiableAt ℝ (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 c) *
            (collarBeltMetric5 S g w)⁻¹ (spatialIdx5 c) 1) z :=
        fun c _ =>
          (((hG_sm 0 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)).mul
          (((hinv_sm (spatialIdx5 c) 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
      have hsum_zero : pderiv5 1
          (fun w => ∑ c : Fin 3, collarBeltMetric5 S g w 0 (spatialIdx5 c) *
            (collarBeltMetric5 S g w)⁻¹ (spatialIdx5 c) 1) z = 0 := by
        rw [pderiv5_sum Finset.univ hdiff_c 1]
        refine Finset.sum_eq_zero fun c _ => ?_
        exact pderiv5_mul_eq_zero_of_both_zero
          (((hG_sm 0 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
          (((hinv_sm (spatialIdx5 c) 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
          ((collarBeltMetric5_horizon_zero_entries D hz.1 hz1).2.1 c)
          ((collarBeltMetric5_inv_horizon_entries D hz hz1).2.2.2.1 c) 1
      have hd_negG : pderiv5 1 (fun w => - collarBeltMetric5 S g w 0 0) z =
          - pderiv5 1 (fun w => collarBeltMetric5 S g w 0 0) z := by
        have hsub0 : (fun w => - collarBeltMetric5 S g w 0 0) =
            fun w => 0 - collarBeltMetric5 S g w 0 0 := by ext w; ring
        rw [hsub0, pderiv5_sub (differentiableAt_const 0)
          (((hG_sm 0 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) 1,
          pderiv5_const, zero_sub]
      rw [pderiv5_congr_nhds hev_i11 1,
          pderiv5_sub
            ((((hG_sm 0 0).neg).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
            (DifferentiableAt.fun_sum hdiff_c) 1,
          hd_negG, hsum_zero, sub_zero]
    have hW_diff : ∀ c : Fin 3, DifferentiableAt ℝ (W c) z := fun c =>
      ((((hdG_sm (spatialIdx5 a) 0 (spatialIdx5 c)).add
        (hdG_sm 0 (spatialIdx5 a) (spatialIdx5 c))).sub
        (hdG_sm (spatialIdx5 c) (spatialIdx5 a) 0)).contDiffAt
        (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hpiece3_diff : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ (fun w => (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 c) * W c w) z :=
      fun c _ =>
        (((hinv_sm 1 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt
          (by simp)).mul (hW_diff c)
    have hpiece3_zero :
        pderiv5 1 (fun w => ∑ c : Fin 3, (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 c) * W c w) z = 0 := by
      rw [pderiv5_sum Finset.univ hpiece3_diff 1]
      refine Finset.sum_eq_zero fun c _ => ?_
      exact pderiv5_mul_eq_zero_of_both_zero
        (((hinv_sm 1 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
        (hW_diff c)
        ((collarBeltMetric5_inv_horizon_entries D hz hz1).2.2.1 c)
        (hW_zero c) 1
    have hpiece2_eq :
        pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1 *
          pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w) z =
          - pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
            pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
      rw [pderiv5_mul
        (((hinv_sm 1 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
        (((hdG_sm 1 (spatialIdx5 a) 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) 1,
        hd_inv11, (collarBeltMetric5_inv_horizon_entries D hz hz1).2.1, zero_mul, add_zero]
    have hcomm : pderiv5 1 (fun w => pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 0) w) z =
        pderiv5 (spatialIdx5 a) (fun w => pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) w) z :=
      Coordinate.partial_comm basisVec5 hOpenReg (hG_sm 0 0) hz 1 (spatialIdx5 a)
    have hf1_d : DifferentiableAt ℝ
        (fun w => pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 0) w) z :=
      ((hdG_sm (spatialIdx5 a) 0 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hf2_d : DifferentiableAt ℝ (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1 *
        pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w) z :=
      (((hinv_sm 1 1).mul (hdG_sm 1 (spatialIdx5 a) 0)).contDiffAt
        (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hf3_d : DifferentiableAt ℝ
        (fun w => ∑ c : Fin 3, (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 c) * W c w) z :=
      DifferentiableAt.fun_sum hpiece3_diff
    have hd_sub12 : DifferentiableAt ℝ
        (fun w => (1 / 2 : ℝ) * pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 0) w -
          (1 / 2 : ℝ) * ((collarBeltMetric5 S g w)⁻¹ 1 1 *
            pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w)) z :=
      (hf1_d.const_mul (1 / 2 : ℝ)).sub (hf2_d.const_mul (1 / 2 : ℝ))
    rw [pderiv5_congr_nhds hev_Γ1 1,
        pderiv5_add hd_sub12 (hf3_d.const_mul (1 / 2 : ℝ)) 1,
        pderiv5_sub (hf1_d.const_mul (1 / 2 : ℝ)) (hf2_d.const_mul (1 / 2 : ℝ)) 1,
        pderiv5_const_mul (1 / 2 : ℝ) hf1_d 1,
        pderiv5_const_mul (1 / 2 : ℝ) hf2_d 1,
        pderiv5_const_mul (1 / 2 : ℝ) hf3_d 1,
        hcomm, hpiece2_eq, hpiece3_zero]
    ring
  -- 4. Quadratic Christoffel contractions:
  have hkA0 : ∀ k : Fin 5, k ≠ 0 →
      christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0 = 0 := by
    intro k hk
    fin_cases k
    · exact False.elim (hk rfl)
    · exact hc1a0 a
    · exact hcbA0 0 a
    · exact hcbA0 1 a
    · exact hcbA0 2 a
  have hq1 : ∑ σ : Fin 5, ∑ k : Fin 5,
      christoffel5 (collarBeltMetric5 S g) z σ σ k *
        christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0 = 0 := by
    trans (∑ σ : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ σ 0 *
        christoffel5 (collarBeltMetric5 S g) z 0 (spatialIdx5 a) 0)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fin.sum_univ_five, hkA0 1 (by decide), hkA0 2 (by decide),
          hkA0 3 (by decide), hkA0 4 (by decide)]
      ring
    · rw [← Finset.sum_mul, htr, zero_mul]
  have hq2 : ∑ σ : Fin 5, ∑ k : Fin 5,
      christoffel5 (collarBeltMetric5 S g) z σ (spatialIdx5 a) k *
        christoffel5 (collarBeltMetric5 S g) z k σ 0 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
        pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
    rw [Fin.sum_univ_five]
    have hcb200 : christoffel5 (collarBeltMetric5 S g) z 2 0 0 = 0 := hcb00 0
    have hcb300 : christoffel5 (collarBeltMetric5 S g) z 3 0 0 = 0 := hcb00 1
    have hcb400 : christoffel5 (collarBeltMetric5 S g) z 4 0 0 = 0 := hcb00 2
    have hs0 : ∑ k : Fin 5,
        christoffel5 (collarBeltMetric5 S g) z 0 (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k 0 0 =
        (1 / 4 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
          pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
      rw [Fin.sum_univ_five, hc100, hcb200, hcb300, hcb400,
          christoffel5_collarBeltMetric5_zero D hz (spatialIdx5 a) 0,
          christoffel5_collarBeltMetric5_zero D hz 0 0]
      ring
    have hc1a2 : christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 2 = 0 := hc1ab a 0
    have hc1a3 : christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 3 = 0 := hc1ab a 1
    have hc1a4 : christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 4 = 0 := hc1ab a 2
    have hs1 : ∑ k : Fin 5,
        christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k 1 0 =
        (1 / 4 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
          pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
      rw [Fin.sum_univ_five, christoffel5_collarBeltMetric5_zero D hz 1 0,
          (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 1 0).1,
          hc110, hc1a1 a, hc1a2, hc1a3, hc1a4]
      ring
    have hsB : ∀ b : Fin 3,
        ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 b) 0 = 0 := fun b => by
      have h2b0 : christoffel5 (collarBeltMetric5 S g) z 2 (spatialIdx5 b) 0 = 0 := hcbA0 0 b
      have h3b0 : christoffel5 (collarBeltMetric5 S g) z 3 (spatialIdx5 b) 0 = 0 := hcbA0 1 b
      have h4b0 : christoffel5 (collarBeltMetric5 S g) z 4 (spatialIdx5 b) 0 = 0 := hcbA0 2 b
      rw [Fin.sum_univ_five, hc1a0 b, h2b0, h3b0, h4b0, hcbA0 b a]
      ring
    have hs2 : ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z 2 (spatialIdx5 a) k *
        christoffel5 (collarBeltMetric5 S g) z k 2 0 = 0 := hsB 0
    have hs3 : ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z 3 (spatialIdx5 a) k *
        christoffel5 (collarBeltMetric5 S g) z k 3 0 = 0 := hsB 1
    have hs4 : ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z 4 (spatialIdx5 a) k *
        christoffel5 (collarBeltMetric5 S g) z k 4 0 = 0 := hsB 2
    rw [hs0, hs1, hs2, hs3, hs4]; ring
  -- 5. Assemble `ricci5 (collarBeltMetric5 S g) z 0 (spatialIdx5 a)`:
  unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann
  change ∑ σ : Fin 5, (pderiv5 σ (fun w => christoffel5 (collarBeltMetric5 S g) w σ (spatialIdx5 a) 0) z -
      pderiv5 (spatialIdx5 a) (fun w => christoffel5 (collarBeltMetric5 S g) w σ σ 0) z +
      ∑ k : Fin 5, (christoffel5 (collarBeltMetric5 S g) z σ σ k *
          christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0 -
        christoffel5 (collarBeltMetric5 S g) z σ (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k σ 0)) = _
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hq_split : ∑ σ : Fin 5, ∑ k : Fin 5,
      (christoffel5 (collarBeltMetric5 S g) z σ σ k *
          christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0 -
        christoffel5 (collarBeltMetric5 S g) z σ (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k σ 0) =
      (∑ σ : Fin 5, ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ σ k *
          christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0) -
      (∑ σ : Fin 5, ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k σ 0) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hq_split, hd_tr, hq1, hq2]
  have hd_sum : ∑ σ : Fin 5,
      pderiv5 σ (fun w => christoffel5 (collarBeltMetric5 S g) w σ (spatialIdx5 a) 0) z =
      pderiv5 1 (fun w => christoffel5 (collarBeltMetric5 S g) w 1 (spatialIdx5 a) 0) z -
        (1/2 : ℝ)*pderiv5 0 (pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0)) z := by
    have hd2 : pderiv5 2 (fun w => christoffel5 (collarBeltMetric5 S g) w 2 (spatialIdx5 a) 0) z = 0 :=
      hd_B 0
    have hd3 : pderiv5 3 (fun w => christoffel5 (collarBeltMetric5 S g) w 3 (spatialIdx5 a) 0) z = 0 :=
      hd_B 1
    have hd4 : pderiv5 4 (fun w => christoffel5 (collarBeltMetric5 S g) w 4 (spatialIdx5 a) 0) z = 0 :=
      hd_B 2
    rw [Fin.sum_univ_five, hd_0, hd2, hd3, hd4]; ring
  rw [hd_sum, hd_1]; ring

end UnadaptedReslicing

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
