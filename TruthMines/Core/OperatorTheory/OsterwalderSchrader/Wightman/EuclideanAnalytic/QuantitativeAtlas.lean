module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormalizedCutCost

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas

open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- The quantitative inverse of the unnormalized four-direction frame,
independent of the number of spacetime slots. -/
private theorem tilt_coefficients_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (c : Fin 4 → ℝ) (i : Fin 4) :
    ‖c i‖ ≤ (5/δ)*‖∑ j : Fin 4, c j • tilt δ j‖ := by
  classical
  let x : Euclidean4 := ∑ j : Fin 4, c j • tilt δ j
  have hcoord (i : Fin 4) (hi : i ≠ 0) : x i = c i*δ := by
    change (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Euclidean4 →L[ℝ] ℝ) x = _
    simp only [x,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul,tilt_space δ i _ hi,mul_ite,mul_zero]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  have htime : x 0 = ∑ j : Fin 4, c j := by
    change (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : Euclidean4 →L[ℝ] ℝ) x = _
    simp only [x,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul,tilt_time,mul_one]
  have hsp (j : Fin 4) (hj : j ≠ 0) : ‖c j‖ ≤ ‖x‖/δ := by
    apply (le_div_iff₀ hδ).2
    have he := PiLp.norm_apply_le x j
    rw [hcoord j hj,norm_mul,Real.norm_of_nonneg hδ.le] at he
    exact he
  change ‖c i‖ ≤ _
  by_cases hi : i = 0
  · subst i
    let s := (Finset.univ : Finset (Fin 4)).erase 0
    have he : c 0 = x 0 - ∑ j ∈ s, c j := by
      rw [htime, ← Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) c (Finset.mem_univ 0)]
      change _ = (∑ j ∈ s, c j)+c 0-(∑ j ∈ s,c j)
      exact (add_sub_cancel_left _ _).symm
    rw [he]
    have hs : (∑ j ∈ s, ‖c j‖) ≤ 4*(‖x‖/δ) := by
      calc
        _ ≤ ∑ _j ∈ s, ‖x‖/δ := Finset.sum_le_sum (fun j hj => hsp j (Finset.mem_erase.1 hj).1)
        _ = (s.card:ℝ)*(‖x‖/δ) := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (show s.card ≤ 4 by
            simpa only [Fintype.card_fin] using (Finset.card_le_univ s))
    have hfirst : ‖x 0‖ ≤ ‖x‖/δ := (PiLp.norm_apply_le x 0).trans (le_div_iff₀ hδ |>.2
      (mul_le_of_le_one_right (norm_nonneg _) hδ'))
    calc
      _ ≤ ‖x 0‖+‖∑ j ∈ s, c j‖ := norm_sub_le _ _
      _ ≤ ‖x‖/δ+(4*(‖x‖/δ)) := add_le_add hfirst ((norm_sum_le _ _).trans hs)
      _ = _ := by ring
  · refine (hsp i hi).trans ?_
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hδ]
    linarith [norm_nonneg x]

private theorem tilt_norm_le_two {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (j : Fin 4) :
    ‖tilt δ j‖ ≤ 2 := by
  by_cases hj : j = 0
  · simp [tilt,hj,timeVector_norm]
  · simp only [tilt,ite_eq_right hj]
    refine (norm_add_le _ _).trans ?_
    rw [timeVector_norm,norm_smul,Real.norm_of_nonneg hδ]
    have he : ‖EuclideanSpace.single j (1:ℝ)‖ = 1 := by
      simp [EuclideanSpace.single,PiLp.norm_single]
    rw [he,abs_one,mul_one]
    linarith

/-- After normalizing the four tilted axes for proper rotations, the
coordinate coefficients still cost at most 10/delta. This controls the
absolute affine Jacobian and derivative transport uniformly in degree. -/
theorem normalized_tilt_inverse {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (c : Fin 4 → ℝ) (i : Fin 4) :
    ‖c i‖ ≤ (10/δ)*‖∑ j : Fin 4, c j • (‖tilt δ j‖⁻¹ • tilt δ j)‖ := by
  let b := fun j : Fin 4 => c j * ‖tilt δ j‖⁻¹
  have hn (j : Fin 4) : 0 < ‖tilt δ j‖ := by
    have h := PiLp.norm_apply_le (tilt δ j) 0
    rw [tilt_time, norm_one] at h
    linarith
  have hsum : (∑ j : Fin 4, c j • (‖tilt δ j‖⁻¹ • tilt δ j)) =
      ∑ j : Fin 4, b j • tilt δ j := by simp only [b,smul_smul]
  have he : ‖c i‖ = ‖b i‖ * ‖tilt δ i‖ := by
    change ‖c i‖ = ‖c i * ‖tilt δ i‖⁻¹‖ * ‖tilt δ i‖
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_assoc,
      inv_mul_cancel₀ (hn i).ne',mul_one]
  rw [hsum,he]
  calc
    _ ≤ ((5/δ)*‖∑ j : Fin 4, b j • tilt δ j‖)*2 :=
      mul_le_mul (tilt_coefficients_le hδ hδ' b i) (tilt_norm_le_two hδ.le hδ' i)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Taking consecutive differences, rather than inverting a large opaque
matrix, doubles the inverse cost only. This keeps the absolute chart
Jacobian polynomial-per-coordinate in the degree and gap scale. -/
theorem suffix_coefficients_inverse {n : ℕ} (u : Fin 4 → Euclidean4) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ (c : Fin 4 → ℝ) (i : Fin 4), ‖c i‖ ≤ C*‖∑ a : Fin 4, c a • u a‖)
    (c : Fin n × Fin 4 → ℝ) (i : Fin n × Fin 4) :
    ‖c i‖ ≤ (2*C)*‖∑ j : Fin n × Fin 4, c j • suffixColumns u j‖ := by
  classical
  let r := fun j : Fin n => ∑ a : Fin 4, c (j,a) • u a
  let x : Tuples n := ∑ j : Fin n × Fin 4, c j • suffixColumns u j
  have hsum (j : Fin n) : x j = ∑ k ∈ Finset.Iic j, r k := by
    change (LinearMap.proj j : (Fin n → Euclidean4) →ₗ[ℝ] Euclidean4) x = _
    have hF : (Finset.univ.filter (fun k : Fin n => k≤j)) = Finset.Iic j := by ext k; simp
    simp only [x, map_sum,map_smul,LinearMap.proj_apply,Fintype.sum_prod_type,suffixColumns,smul_ite,
      smul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,← Finset.sum_filter,hF,r]
  have hdiff (j : Fin n) : ‖r j‖ ≤ 2*‖x‖ := by
    by_cases hj : j.val = 0
    · have he : Finset.Iic j = {j} := by
        ext i
        rw [Finset.mem_Iic,Finset.mem_singleton]
        refine ⟨fun hi => Fin.ext (by simp only [Fin.le_def] at hi; omega),fun hi => hi.le⟩
      have hh := hsum j
      rw [he,Finset.sum_singleton] at hh
      rw [← hh]
      exact (norm_le_pi_norm x j).trans (by linarith [norm_nonneg x])
    · let p : Fin n := ⟨j.val-1,by omega⟩
      have hne : j ∉ Finset.Iic p := by rw [Finset.mem_Iic,Fin.le_def]; dsimp [p]; omega
      have hI : Finset.Iic j = insert j (Finset.Iic p) := by
        ext i
        rw [Finset.mem_Iic,Finset.mem_insert,Finset.mem_Iic,Fin.le_def,Fin.le_def,Fin.ext_iff]
        dsimp [p]
        omega
      have hJ := hsum j
      rw [hI,Finset.sum_insert hne,← hsum p] at hJ
      have he : r j = x j-x p := by rw [hJ,add_sub_cancel_right]
      rw [he]
      have hh := (norm_sub_le (x j) (x p)).trans
        (add_le_add (norm_le_pi_norm x j) (norm_le_pi_norm x p))
      exact hh.trans_eq (by ring)
  change ‖c i‖ ≤ (2*C)*‖x‖
  calc
    _ ≤ C*‖r i.1‖ := hU (fun a => c (i.1,a)) i.2
    _ ≤ C*(2*‖x‖) := mul_le_mul_of_nonneg_left (hdiff i.1) hC
    _ = _ := by ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ProperRotation

/-- An explicit common tilt and a uniform lower margin for every
projected time gap. The actual inverse frame estimate survives
simultaneous proper rotations and specialization to the suffix basis. -/
theorem quantitative_common_OS_charts {n : ℕ} (X : Tuples n) (τ R : ℝ)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hR : 0 ≤ R)
    (hX : ∀ i : Fin n, ‖X i‖ ≤ R)
    (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0 - X i 0) :
    ∃ Q : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
      (∀ j, LinearMap.det (Q j).toLinearEquiv.toLinearMap = 1) ∧
      (∀ (a : Fin 4) i j, i < j → τ/4 ≤ (Q a (X j)) 0 - (Q a (X i)) 0) ∧
      (∀ (c : Fin 4 → ℝ) (a : Fin 4),
        ‖c a‖ ≤ (80*(1+R)/τ) *
          ‖∑ j : Fin 4, c j • (Q j).symm (timeVector 1)‖) := by
  let δ := τ/(8*(1+R))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := by
    dsimp [δ]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hv (j : Fin 4) : 0 < tilt δ j 0 := by rw [tilt_time]; norm_num
  choose Q hQ hP using fun j => time_rotation_from_positive_direction _ (hv j)
  have hc : δ*(2*R) ≤ τ/4 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hτ.le hR]
  refine ⟨Q,hQ,fun a i j hij => ?_,fun c a => ?_⟩
  · let z := X j-X i
    have hSz : |z a| ≤ 2*R := by
      change ‖z a‖ ≤ _
      exact (PiLp.norm_apply_le z a).trans ((norm_sub_le _ _).trans (by linarith [hX j,hX i]))
    have hθ : τ/2 ≤ inner ℝ (tilt δ a) z := by
      by_cases ha : a = 0
      · rw [tilt,ite_eq_left ha,add_zero,inner_timeVector]
        change τ/2 ≤ X j 0-X i 0
        linarith [hGap i j hij]
      · rw [tilt,ite_eq_right ha,inner_add_left,inner_timeVector,real_inner_smul_left,
          EuclideanSpace.inner_single_left]
        simp only [map_one,one_mul]
        have he := mul_le_mul_of_nonneg_left (abs_le.mp hSz).1 hδ.le
        change τ/2 ≤ X j 0-X i 0+δ*z a
        linarith [hGap i j hij,hc]
    have hn : 0 < ‖tilt δ a‖ := lt_of_lt_of_le (norm_pos_iff.2 (show tilt δ a ≠ 0 by
      intro h; simpa only [tilt_time,PiLp.zero_apply,one_ne_zero] using congrArg (fun x : Euclidean4 => x 0) h)) le_rfl
    rw [hP,hP,← mul_sub,← inner_sub_right,← div_eq_inv_mul]
    apply (le_div_iff₀ hn).2
    calc
      _ ≤ (τ/4)*2 := mul_le_mul_of_nonneg_left (tilt_norm_le_two hδ.le hδ' a) (by positivity)
      _ = τ/2 := by ring
      _ ≤ _ := hθ
  · have he (j : Fin 4) := direction_eq_norm_smul (hP j)
    simp_rw [he]
    have he' : 10/δ = 80*(1+R)/τ := by dsimp only [δ]; field_simp; norm_num
    rw [← he']
    exact normalized_tilt_inverse hδ hδ' c a

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open Set Filter MeasureTheory LineDeriv Module
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff

/-- One explicit physical source cell serves every rotated suffix chart. -/
theorem quantitative_common_source_cell {n : ℕ} (X : Tuples n) {τ R : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hR : 0 ≤ R)
    (hX : ∀ i : Fin n, ‖X i‖ ≤ R)
    (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0-X i 0) :
    let r := (τ/512)/(2*(((n*4:ℕ):ℝ)+1)^2)
    ∃ (Q : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4))
      (E : Eucl (n*4) ≃L[ℝ] Tuples n) (a : Tuples n),
      (∀ i, LinearMap.det (Q i).toLinearEquiv.toLinearMap = 1) ∧
      (∀ (k : Fin 4) i j, i < j → τ/4 ≤ (Q k (X j)) 0-(Q k (X i)) 0) ∧
      (∀ i, E (EuclideanSpace.single i (1:ℝ)) =
        r•suffixColumns (fun j => (Q j).symm (timeVector 1)) (finProdFinEquiv.symm i)) ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ (((n*4:ℕ):ℝ)+1)*(160*(1+R)/τ)*r⁻¹ ∧
      ((fun y => E y+a) '' outerCube (n*4)) ⊆ Metric.closedBall X (τ/1024) ∧
      X ∈ (fun y => E y+a) '' innerCube (n*4) := by
  intro r
  obtain ⟨Q,hQ,hQGap,hcoef⟩ := quantitative_common_OS_charts X τ R hτ hτ₁ hR hX hGap
  let u : Fin 4 → Euclidean4 := fun j => (Q j).symm (timeVector 1)
  have hu : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hl := hcoef g i
    change ‖g i‖ ≤ 80*(1+R)/τ * ‖∑ j, g j • u j‖ at hl
    rw [hg,norm_zero,mul_zero] at hl
    exact norm_le_zero_iff.mp hl
  let b := suffixBasis (n := n) u hu
  let e : Fin n × Fin 4 ≃ Fin (n*4) := finProdFinEquiv
  let B := b.reindex e
  have hB (i : Fin (n*4)) : B i = suffixColumns u (e.symm i) := by simp [B,b]
  have hcol (i : Fin (n*4)) : ‖B i‖ ≤ 1 := by
    rw [hB,pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    dsimp only [suffixColumns,u]
    split_ifs
    · simp [LinearIsometryEquiv.norm_map,timeVector,EuclideanSpace.single,PiLp.norm_single]
    · simp
  have hC (x : Tuples n) (i : Fin (n*4)) : ‖B.repr x i‖ ≤ (160*(1+R)/τ)*‖x‖ := by
    let f (j : Fin n × Fin 4) := b.repr x j
    have hs : (∑ j : Fin n × Fin 4, f j • suffixColumns u j) = x := by
      simpa only [f,b,suffixBasis_apply] using b.sum_repr x
    have hh := suffix_coefficients_inverse u (show 0 ≤ 80*(1+R)/τ by positivity) hcoef f (e.symm i)
    rw [hs] at hh
    rw [show 2*(80*(1+R)/τ) = 160*(1+R)/τ by ring] at hh
    simpa only [B,Module.Basis.repr_reindex_apply,f] using hh
  obtain ⟨E,a,hE,hInv,hCell,hXCell⟩ := calibrated_basis_cell B hcol
    (show 0 ≤ 160*(1+R)/τ by positivity) (show 0 < τ/512 by positivity) hC X
  refine ⟨Q,E,a,hQ,hQGap,fun i => ?_,hInv,?_,hXCell⟩
  · rw [hE,hB]
  · simpa only [outerCube,show (τ/512)/2 = τ/1024 by ring] using hCell

/-- The chosen common cut cell stays in the original strictly ordered
chamber as well as in all the rotated support balls. -/
theorem common_source_cell_chronological {n : ℕ} (X : Tuples n) {τ : ℝ} (hτ : 0 < τ)
    (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0-X i 0) :
    Metric.closedBall X (τ/1024) ⊆ {y | strictChronological y} := by
  intro y hy i j hij
  have hn : ‖y-X‖ ≤ τ/1024 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
  have hδ (i : Fin n) : |y i 0-X i 0| ≤ τ/1024 :=
    ((PiLp.norm_apply_le ((y-X) i) 0).trans (norm_le_pi_norm (y-X) i)).trans hn
  linarith [(abs_le.mp (hδ i)).2,(abs_le.mp (hδ j)).1,hGap i j hij]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open Set Filter MeasureTheory LineDeriv Module
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff

theorem cutNumericalCoefficient_nonneg {m n p : ℕ} {A b R τ : ℝ}
    (hτ : 0 < τ) (hR : 0 ≤ R) : 0 ≤ cutNumericalCoefficient m n p A b R τ := by
  have hg : 0 ≤ ∑' i : ℤ, intWeight i := tsum_nonneg (fun _ => TruthMines.Core.Analysis.integerFourierWeight_nonneg _)
  unfold cutNumericalCoefficient cutNumericalCoefficientWithMass physicalCutModeBudget physicalModeBudget cutMaskJet
  positivity

def degreeCutCeilingWithMass (N p : ℕ) (A b R τ S : ℝ) :=
  ∑ m ∈ Finset.range (N+1), ∑ n ∈ Finset.range (N+1),
    cutNumericalCoefficientWithMass m n p A b R τ S

abbrev degreeCutCeiling (N p : ℕ) (A b R τ : ℝ) :=
  degreeCutCeilingWithMass N p A b R τ (∑' z : ℤ, intWeight z)

private theorem numericalCut_le_degreeCeiling {m n N p : ℕ} {A b R τ : ℝ}
    (hm : m ≤ N) (hn : n ≤ N) (hτ : 0 < τ) (hR : 0 ≤ R) :
    cutNumericalCoefficient m n p A b R τ ≤ degreeCutCeiling N p A b R τ := by
  unfold degreeCutCeiling degreeCutCeilingWithMass
  have h1 : cutNumericalCoefficient m n p A b R τ ≤
      ∑ j ∈ Finset.range (N+1), cutNumericalCoefficient m j p A b R τ :=
    Finset.single_le_sum (f := fun j => cutNumericalCoefficient m j p A b R τ)
      (fun _ _ => cutNumericalCoefficient_nonneg hτ hR) (Finset.mem_range_succ_iff.mpr hn)
  exact h1.trans (Finset.single_le_sum
    (f := fun i => ∑ j ∈ Finset.range (N+1), cutNumericalCoefficient i j p A b R τ)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => cutNumericalCoefficient_nonneg hτ hR))
    (Finset.mem_range_succ_iff.mpr hm))

/-- Uniform-order tested Cauchy control in the common physical source
cell, including translation columns and order zero. The input is the
original OS distribution and output tests are arbitrary Schwartz tests. -/
theorem corrected_OS_common_source_Cauchy {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ (p : ℕ) (A b : ℝ), 0 < A ∧ 0 ≤ b ∧
    ∀ {n : ℕ} (hn : 2 ≤ n) (X : Tuples n) {τ R : ℝ}
      (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hR : 0 ≤ R)
      (hX : ∀ i, ‖X i‖ ≤ R)
      (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0-X i 0),
      let r := (τ/512)/(2*(((n*4:ℕ):ℝ)+1)^2)
      ∃ (E : Eucl (n*4) ≃L[ℝ] Tuples n) (a : Tuples n),
        ‖E.symm.toContinuousLinearMap‖ ≤ (((n*4:ℕ):ℝ)+1)*(160*(1+R)/τ)*r⁻¹ ∧
        ((fun y => E y+a) '' outerCube (n*4)) ⊆ Metric.closedBall X (τ/1024) ∧
        X ∈ (fun y => E y+a) '' innerCube (n*4) ∧
        let T := (F n (fun _ => PUnit.unit)).comp (affinePull E.symm (-E.symm a))
        let L := max 1 ((τ/16)*‖E.symm.toContinuousLinearMap‖)
        let C := degreeCutCeiling n p A b R (τ/4) * packedJetCoefficient n p L
        ∀ (i : Fin (n*4)) (f : 𝓢(Eucl (n*4),ℂ)) (q : ℕ) (M : ℝ),
          tsupport (f : Eucl (n*4) → ℂ) ⊆ outerCube (n*4) → 0 ≤ M →
          (∀ j ≤ n*p+2*(n*4), ∀ y, ‖iteratedFDeriv ℝ j (f : Eucl (n*4) → ℂ) y‖ ≤ M) →
            ‖T (((fun g : 𝓢(Eucl (n*4),ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} g)^[q]) f)‖ ≤
              (q.factorial:ℝ)*C*M := by
  obtain ⟨p,A,b,hA,hb,hCut⟩ := corrected_E0_rotated_affine_cauchy h
  refine ⟨p,A,b,hA,hb,?_⟩
  intro n hn X τ R hτ hτ₁ hR hX hGap r
  obtain ⟨Q,E,a,hQ,hQGap,hE,hInv,hCell,hXCell⟩ := quantitative_common_source_cell X hτ hτ₁ hR hX hGap
  refine ⟨E,a,hInv,hCell,hXCell,?_⟩
  intro T L C i f q M hf hM hD
  let B := affinePull E.symm (-E.symm a)
  have hSupp : tsupport (B f : Tuples n → ℂ) ⊆ Metric.closedBall X (τ/1024) := by
    change tsupport (affinePull E.symm (-E.symm a) f : Tuples n → ℂ) ⊆ _
    rw [affinePull_tsupport]
    intro x hx
    apply hCell
    refine ⟨E.symm x + -E.symm a,hf hx,?_⟩
    simp only [map_add,map_neg,ContinuousLinearEquiv.apply_symm_apply,neg_add_cancel_right]
  have hOrd := hSupp.trans (common_source_cell_chronological X hτ hGap)
  have hr : 0 < r := by dsimp [r]; positivity
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : ((τ/4)/4)*‖E.symm.toContinuousLinearMap‖ ≤ L := by
    rw [show (τ/4)/4 = τ/16 by ring]
    exact le_max_right _ _
  have hC : 0 ≤ C := by
    have hcol : 0 ≤ degreeCutCeiling n p A b R (τ/4) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        cutNumericalCoefficient_nonneg (by positivity) hR))
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    dsimp only [C,packedJetCoefficient]
    positivity
  have hPositive (j : Fin n) (k : Fin 4) (hq : j.val ≠ 0) (l : ℕ) :
      ‖F n (fun _ => PUnit.unit) (((fun g : Test n =>
        ∂_{suffixColumns (fun i => (Q i).symm (timeVector 1)) (j,k)} g)^[l]) (B f))‖ ≤
        (l.factorial:ℝ)*C*M/(τ/32)^l := by
    obtain ⟨m,j',heq,hj⟩ : ∃ m j' : ℕ, n = (m+1)+(j'+1) ∧ j.val = m+1 := by
      refine ⟨j.val-1,n-j.val-1,?_ ,?_⟩ <;> omega
    subst n
    have hSup : tsupport (B f : Tuples ((m+1)+(j'+1)) → ℂ) ⊆ Metric.closedBall X ((τ/4)/256) := by
      rwa [show (τ/4)/256 = τ/1024 by ring]
    have hEpot := hCut X (Q k) (hQ k) (show 0 < τ/4 by positivity) hR hX
      (hQGap k) E a f l M L hM hL hL' hD hSup hOrd
    rw [suffixColumns_eq_actual_shift Q j hj k]
    refine hEpot.trans ?_
    rw [show (τ/4)/8 = τ/32 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc (l.factorial:ℝ) C M]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hco := numericalCut_le_degreeCeiling (m := m+1) (n := j'+1)
      (N := (m+1)+(j'+1)) (p := p) (A := A) (b := b) (R := R)
      (τ := τ/4) (by omega) (by omega) (by positivity) hR
    have hP : 0 ≤ packedJetCoefficient ((m+1)+(j'+1)) p L := by
      have hL₀ : 0 ≤ L := zero_le_one.trans hL
      unfold packedJetCoefficient
      positivity
    simpa only [C,mul_assoc] using (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hco hP) hM)
  let v : Eucl (n*4) := EuclideanSpace.single i 1
  let j : Fin n × Fin 4 := finProdFinEquiv.symm i
  let u := suffixColumns (fun k => (Q k).symm (timeVector 1)) j
  by_cases hq : q = 0
  · subst q
    let k : Fin n := ⟨1,by omega⟩
    simp only [Function.iterate_zero,id_eq,Nat.factorial_zero,Nat.cast_one,one_mul]
    change ‖F n (fun _ => PUnit.unit) (B f)‖ ≤ C*M
    simpa only [Function.iterate_zero,id_eq,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,div_one]
      using hPositive k 0 (by simp [k]) 0
  have he : B (((fun g : 𝓢(Eucl (n*4),ℂ) => ∂_{v} g)^[q]) f) =
      (r:ℂ)^q • (((fun g : Test n => ∂_{u} g)^[q]) (B f)) := by
    have he₀ := direction_affinePull E.symm (-E.symm a) (E v) f q
    rw [ContinuousLinearEquiv.symm_apply_apply] at he₀
    change (((fun g : Test n => ∂_{E v} g)^[q]) (B f)) =
        B (((fun g : 𝓢(Eucl (n*4),ℂ) => ∂_{v} g)^[q]) f) at he₀
    rw [← he₀,hE,direction_scale]
  change ‖F n _ (B (((fun g : 𝓢(Eucl (n*4),ℂ) => ∂_{v} g)^[q]) f))‖ ≤ _
  rw [he,map_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
  by_cases hj : j.1.val = 0
  · have hu : u = fun _ : Fin n => (Q j.2).symm (timeVector 1) := by
      funext k
      change (if j.1 ≤ k then (Q j.2).symm (timeVector 1) else 0) = _
      exact ite_eq_left (by simp [Fin.le_def,hj])
    have hm := collisionFlat_of_chronological_support (B f) hOrd
    rw [hu,TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedDirectionTranslation.corrected_tested_global_direction_zero h (B f)
      hm (fun _ => PUnit.unit) ((Q j.2).symm (timeVector 1)) (Nat.pos_of_ne_zero hq),norm_zero,mul_zero]
    positivity
  · have hu := hPositive j.1 j.2 hj q
    change ‖F n (fun _ => PUnit.unit) (((fun g : Test n => ∂_{u} g)^[q]) (B f))‖ ≤ _ at hu
    have hrsmall : r ≤ τ/32 := by
      dsimp only [r]
      apply (div_le_iff₀ (by positivity)).2
      have hN : 1 ≤ (((n*4:ℕ):ℝ)+1)^2 := one_le_pow₀ (show (1:ℝ) ≤ ((n*4:ℕ):ℝ)+1 by linarith [show 0 ≤ ((n*4:ℕ):ℝ) by positivity])
      nlinarith [mul_le_mul_of_nonneg_left hN hτ.le]
    have hp : r^q ≤ (τ/32)^q := pow_le_pow_left₀ hr.le hrsmall _
    have hJ : 0 ≤ (q.factorial:ℝ)*C*M := by positivity
    have hτp : 0 < (τ/32)^q := by positivity
    calc
      _ ≤ r^q*(((q.factorial:ℝ)*C*M)/(τ/32)^q) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (r^q*((q.factorial:ℝ)*C*M))/(τ/32)^q := (mul_div_assoc _ _ _).symm
      _ ≤ _ := (div_le_iff₀ hτp).2 ((mul_le_mul_of_nonneg_right hp hJ).trans_eq (mul_comm _ _))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
