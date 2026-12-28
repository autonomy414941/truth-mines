-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticPoissonCosets4
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Uniform three-dimensional Fourier decay from a common box and six jets -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Complex
open scoped Classical BigOperators ENNReal Topology
open TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ

private theorem norm_coordDeriv_jet4 (g : V3→ℂ) (hg : ContDiff ℝ (⊤:ℕ∞) g)
    (j : Fin 3) (i : ℕ) (x : V3) :
    ‖iteratedFDeriv ℝ i (coordDeriv j g) x‖≤‖iteratedFDeriv ℝ (i+1) g x‖ := by
  have hd : ContDiff ℝ (⊤:ℕ∞) (fderiv ℝ g) := contDiff_infty.mpr fun k=>
    hg.fderiv_right (m:=(k:ℕ∞)) (by rw [←WithTop.coe_one,←WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top)
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  change ‖(iteratedFDeriv ℝ i (fun y : V3=>fderiv ℝ g y (Pi.single j 1)) x) v‖≤_
  rw [iteratedFDeriv_clm_apply_const_apply hd (by exact_mod_cast (le_top : (i:ℕ∞)≤⊤))]
  have hsingle : ‖(Pi.single j (1:ℝ) : V3)‖=1 := by rw [Pi.norm_single,norm_one]
  calc
    _ ≤ ‖iteratedFDeriv ℝ i (fderiv ℝ g) x v‖*‖(Pi.single j (1:ℝ) : V3)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by rw [hsingle,mul_one,←norm_iteratedFDeriv_fderiv]; exact ContinuousMultilinearMap.le_opNorm _ _

private theorem norm_coordDiffOp_jet4 (g : V3→ℂ) (hg : ContDiff ℝ (⊤:ℕ∞) g)
    (j : Fin 3) (i : ℕ) (x : V3) :
    ‖iteratedFDeriv ℝ i (coordDiffOp j g) x‖≤
      ‖iteratedFDeriv ℝ i g x‖+((2*Real.pi)^2)⁻¹*‖iteratedFDeriv ℝ (i+2) g x‖ := by
  let c := ((2*Real.pi)^2)⁻¹
  let h := coordDeriv j (coordDeriv j g)
  have hh := contDiff_coordDeriv j (contDiff_coordDeriv j hg)
  have hgi : ContDiffAt ℝ i g x := (hg.of_le (by exact_mod_cast (le_top : (i:ℕ∞)≤⊤))).contDiffAt
  have hhi : ContDiffAt ℝ i h x := (hh.of_le (by exact_mod_cast (le_top : (i:ℕ∞)≤⊤))).contDiffAt
  have he : coordDiffOp j g=g-c • h := by funext y; simp [coordDiffOp,c,h,Complex.real_smul]
  rw [he]
  change ‖iteratedFDeriv ℝ i (g - (fun y=>c • h y)) x‖≤_
  rw [iteratedFDeriv_sub_apply hgi (hhi.const_smul c),iteratedFDeriv_const_smul_apply' hhi]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold c; positivity)]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left ((norm_coordDeriv_jet4 (coordDeriv j g) (contDiff_coordDeriv j hg) j i x).trans
    (norm_coordDeriv_jet4 g hg j (i+1) x)) (by unfold c; positivity)

private theorem coordDiffOp_bound4 (g : V3→ℂ) (hg : ContDiff ℝ (⊤:ℕ∞) g)
    (j : Fin 3) (n : ℕ) (B : ℝ) (hB : 0≤ B) (h : ∀ i≤ n+2,∀ x,‖iteratedFDeriv ℝ i g x‖≤ B) :
    ∀ i≤ n,∀ x,‖iteratedFDeriv ℝ i (coordDiffOp j g) x‖≤(1+((2*Real.pi)^2)⁻¹)*B := by
  intro i hi x
  apply (norm_coordDiffOp_jet4 g hg j i x).trans
  calc
    _ ≤ B+((2*Real.pi)^2)⁻¹*B := add_le_add (h i (by omega) x)
      (mul_le_mul_of_nonneg_left (h (i+2) (by omega) x) (by positivity))
    _ = _ := by ring

/-- The bound is linear in the common derivative bound, and independent
of the particular smooth function in the family. -/
theorem quarticFourier_uniformJetBound4 (R : ℝ) (hR : 0<R) :
    ∃ C : ℝ,0≤C ∧ ∀ (g : V3→ℂ),ContDiff ℝ (⊤:ℕ∞) g→
      (∀ x : V3,(∃ i,R < |x i|)→g x=0)→∀ B : ℝ,0≤ B→
      (∀ (i : ℕ),i≤6→∀ x,‖iteratedFDeriv ℝ i g x‖≤ B)→∀ ξ : V3,
      ‖quarticFourier4 g ξ‖≤C*B*∏ i : Fin 3,(1+(ξ i)^2)⁻¹ := by
  let K := Icc (fun _ : Fin 3=>-R) (fun _ : Fin 3=>R)
  have hK : IsCompact K := isCompact_Icc
  let A := 1+((2*Real.pi)^2)⁻¹
  have hA : 0≤A := by unfold A; positivity
  refine ⟨(volume : Measure V3).real K*A^3,by positivity,?_⟩
  intro g hg hs B hB hb ξ
  let g₀ := coordDiffOp (0:Fin 3) g
  let g₁ := coordDiffOp (1:Fin 3) g₀
  let g₂ := coordDiffOp (2:Fin 3) g₁
  have h₀ := contDiff_coordDiffOp (0:Fin 3) hg
  have h₁ := contDiff_coordDiffOp (1:Fin 3) h₀
  have h₂ := contDiff_coordDiffOp (2:Fin 3) h₁
  have hs₀ (x : V3) (hx : ∃ j,R < |x j|) : g₀ x=0 := coordDiffOp_eq_zero_outside 0 hs hx
  have hs₁ (x : V3) (hx : ∃ j,R < |x j|) : g₁ x=0 := coordDiffOp_eq_zero_outside 1 hs₀ hx
  have hs₂ (x : V3) (hx : ∃ j,R < |x j|) : g₂ x=0 := coordDiffOp_eq_zero_outside 2 hs₁ hx
  have hB₀ : ∀ i≤4,∀ x,‖iteratedFDeriv ℝ i g₀ x‖≤A*B := coordDiffOp_bound4 g hg 0 4 B hB hb
  have hB₁ : ∀ i≤2,∀ x,‖iteratedFDeriv ℝ i g₁ x‖≤A*(A*B) := coordDiffOp_bound4 g₀ h₀ 1 2 _ (mul_nonneg hA hB) hB₀
  have hB₂ := coordDiffOp_bound4 g₁ h₁ 2 0 _ (by positivity) hB₁ 0 le_rfl
  have hG (x : V3) : ‖g₂ x‖≤A^3*B := by
    have h := hB₂ x
    rw [norm_iteratedFDeriv_zero] at h
    change ‖g₂ x‖≤A*(A*(A*B)) at h
    calc
      _ ≤ A*(A*(A*B)) := h
      _ = _ := by ring
  have hzero (x : V3) (hx : x∉K) : g₂ x=0 := by
    apply hs₂
    by_contra! hn
    exact hx ⟨fun i=>(abs_le.mp (hn i)).1,fun i=>(abs_le.mp (hn i)).2⟩
  have hI : ‖invFourierD g₂ (-ξ)‖≤(volume : Measure V3).real K*A^3*B := by
    calc
      _ ≤ ∫ x : V3,‖g₂ x*Complex.exp (2*Real.pi*Complex.I*((∑ i,x i*(-ξ) i:ℝ):ℂ))‖ := norm_integral_le_integral_norm _
      _ = ∫ x : V3,‖g₂ x‖ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [norm_mul,Complex.norm_exp]
        simp [Complex.mul_re,Complex.mul_im]
      _ = ∫ x in K,‖g₂ x‖ := by
        apply (setIntegral_eq_integral_of_ae_compl_eq_zero _).symm
        filter_upwards with x hx
        simp [hzero x hx]
      _ ≤ (volume : Measure V3).real K*(A^3*B) := by
        rw [←show (∫ _ : V3 in K,A^3*B)=(volume : Measure V3).real K*(A^3*B) from by rw [setIntegral_const,smul_eq_mul]]
        apply setIntegral_mono_on
        · exact h₂.continuous.norm.continuousOn.integrableOn_compact hK
        · exact integrableOn_const hK.measure_lt_top.ne
        · exact hK.measurableSet
        · exact fun x _=>hG x
      _ = _ := by ring
  have hF : invFourierD g (-ξ)=quarticFourier4 g ξ := by
    unfold invFourierD quarticFourier4
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,Complex.ofReal_neg]
    ring
  have hP : invFourierD g₂ (-ξ)=
      (∏ i : Fin 3,((1+(ξ i)^2:ℝ):ℂ))*quarticFourier4 g ξ := by
    unfold g₂ g₁ g₀
    rw [invFourierD_coordDiffOp 2 hR h₁ hs₁,invFourierD_coordDiffOp 1 hR h₀ hs₀,invFourierD_coordDiffOp 0 hR hg hs,hF,
      Fin.prod_univ_three]
    simp only [Pi.neg_apply,neg_sq]
    ring
  rw [hP,norm_mul,norm_prod] at hI
  have hp : (0:ℝ)<∏ i : Fin 3,(1+(ξ i)^2) := Finset.prod_pos fun i _=>by positivity
  have hnorm : ∏ i : Fin 3,‖((1+(ξ i)^2:ℝ):ℂ)‖=∏ i : Fin 3,(1+(ξ i)^2) :=
    Finset.prod_congr rfl fun i _=>by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [hnorm] at hI
  rw [Finset.prod_inv_distrib,←div_eq_mul_inv]
  exact (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hI)

end TruthMines.Results.GL4BeyondEndoscopy
