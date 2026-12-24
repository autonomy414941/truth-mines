module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CalibratedCuts
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

private theorem flat_norm_sq (n : ℕ) (x : Tuples n) :
    ‖flat n x‖^2 = ∑ i, ‖x i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

private theorem joined_norm_sq {m n : ℕ} (x : Tuples (m+n)) :
    ‖joined (m := m) (n := n) x‖^2 = ‖flat (m+n) x‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖flat m (cutL x)‖^2 + ‖flat n (cutR x)‖^2 = ‖flat (m+n) x‖^2
  simp_rw [flat_norm_sq]
  rw [Fin.sum_univ_add]
  congr 1
  change (∑ i : Fin m, ‖timeFlip (x (Fin.castAdd n i.rev))‖ ^ 2) =
    ∑ i : Fin m, ‖x (Fin.castAdd n i)‖ ^ 2
  simp only [LinearIsometryEquiv.norm_map]
  exact Equiv.sum_comp (Fin.revPerm : Fin m ≃ Fin m) (fun i : Fin m => ‖x (Fin.castAdd n i)‖ ^ 2)

def flatGramCut (m n : ℕ) : Flat (m+n) ≃ₗᵢ[ℝ] WithLp 2 (Flat m × Flat n) :=
  { ((flat (m+n)).symm.trans (joined (m := m) (n := n))).toLinearEquiv with
    norm_map' := fun y => by
      change ‖joined (m := m) (n := n) ((flat (m+n)).symm y)‖ = ‖y‖
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [joined_norm_sq,ContinuousLinearEquiv.apply_symm_apply] }

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantifiedCellMeasures

def openCell (d : ℕ) : Set (Eucl d) := {x | ∀ i, x i ∈ Ioo (0:ℝ) 1}

theorem openCell_measurable (d : ℕ) : MeasurableSet (openCell d) := by
  rw [show openCell d = ⋂ i : Fin d, {x | x i ∈ Ioo (0:ℝ) 1} by
    ext x
    simp only [openCell,mem_ofPred_eq,mem_iInter]]
  exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable

theorem volume_openCell (d : ℕ) : volume (openCell d) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage (openCell_measurable d).nullMeasurableSet]
  have he : (WithLp.toLp 2 ⁻¹' openCell d) = Set.pi Set.univ (fun _ : Fin d => Ioo (0:ℝ) 1) := by
    ext x
    simp [openCell,Set.mem_pi]
  rw [he]
  exact (Real.volume_pi_Ioo (a := (0 : Fin d → ℝ)) (b := 1)).trans (by simp)

/-- The calibrated Fourier cell has unit volume; the cost of all
coordinate derivatives is bounded by the genuine supremum of the jets. -/
theorem unitCell_direction_integral_bound {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (v : Eucl d) (j : ℕ)
    (hv : ‖v‖ ≤ 1) (hf : tsupport (f : Eucl d → ℂ) ⊆ openCell d)
    (M : ℝ) (_hM : 0 ≤ M) (hD : ∀ x, ‖iteratedFDeriv ℝ j (f : Eucl d → ℂ) x‖ ≤ M) :
    (∫ x, ‖((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[j]) f x‖) ≤ M := by
  let g := ((fun f : 𝓢(Eucl d,ℂ) => ∂_{v} f)^[j]) f
  have hgs : tsupport (g : Eucl d → ℂ) ⊆ openCell d := by
    dsimp only [g]
    rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
    exact (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans hf
  have hjet (x : Eucl d) : ‖g x‖ ≤ M := by
    change ‖((fun f : 𝓢(Eucl d,ℂ) => ∂_{v} f)^[j]) f x‖ ≤ M
    rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp,SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    refine ((iteratedFDeriv ℝ j (f : Eucl d → ℂ) x).le_opNorm _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans (hD x)
  let U := openCell d
  have hI : Integrable (U.indicator (fun _ => M)) (volume : Measure (Eucl d)) := by
    rw [integrable_indicator_iff (openCell_measurable d)]
    exact integrableOn_const (by simp [volume_openCell])
  have hh (x : Eucl d) : ‖g x‖ ≤ U.indicator (fun _ => M) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact hjet x
    · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (fun he => hx (hgs he)),norm_zero]
  change (∫ x, ‖g x‖) ≤ _
  refine (integral_mono g.integrable.norm hI hh).trans_eq ?_
  rw [integral_indicator_const _ (openCell_measurable d)]
  simp [measureReal_def, volume_openCell]

theorem grid_weight_factorizes (_h : Summable intWeight) (d : ℕ) :
    (∑' j : KVec d, ∏ i, intWeight (j i)) = (∑' k : ℤ, intWeight k)^d := by
  have hs : Summable (fun n : ℤ => ‖intWeight n‖) :=
    TruthMines.Core.Analysis.summable_integerFourierWeight.congr (fun n =>
      (Real.norm_of_nonneg (TruthMines.Core.Analysis.integerFourierWeight_nonneg n)).symm)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (TruthMines.Core.Analysis.summable_norm_prod_and_tsum (fun _ : Fin d => intWeight) (fun _ => hs)).2

theorem determinant_le_factorial_norm {d : ℕ} (S : Eucl d →L[ℝ] Eucl d) :
    |LinearMap.det S.toLinearMap| ≤ (d.factorial:ℝ)*‖S‖^d := by
  let b := PiLp.basisFun 2 ℝ (Fin d)
  let A := LinearMap.toMatrix b b S.toLinearMap
  have hA (i j : Fin d) : ‖A i j‖ ≤ ‖S‖ := by
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    change ‖(S (b j)) i‖ ≤ ‖S‖
    have hb : ‖b j‖ = 1 := by
      change ‖PiLp.basisFun 2 ℝ (Fin d) j‖ = 1
      rw [PiLp.basisFun_apply]
      simp [PiLp.norm_single]
    exact (PiLp.norm_apply_le (S (b j)) i).trans ((S.le_opNorm _).trans_eq (by rw [hb,mul_one]))
  rw [← LinearMap.det_toMatrix b]
  change |A.det| ≤ _
  have he := Matrix.det_le (abv := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ))
    (A := A) (x := ‖S‖) (fun i j => by simpa only [AbsoluteValue.abs_apply,Real.norm_eq_abs] using hA i j)
  simpa only [AbsoluteValue.abs_apply,Fintype.card_fin,nsmul_eq_mul] using he

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantifiedCellMeasures
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget

/-- The inverse of flattening measures the largest Euclidean slot,
so no hidden dimensional cost is introduced at this stage. -/
theorem flat_symm_norm_le (n : ℕ) :
    ‖(flat n).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  change (∑ j : Fin 4, ‖x (i,j)‖^2) ≤ ∑ a : Fin n, ∑ j : Fin 4, ‖x (a,j)‖^2
  have h (a : Fin n) : 0 ≤ ∑ j : Fin 4, ‖x (a,j)‖^2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  exact Finset.single_le_sum (f := fun a : Fin n => ∑ j : Fin 4, ‖x (a,j)‖^2)
    (fun a _ => h a) (Finset.mem_univ i)

theorem euclidean_inverse_from_coordinate_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (L : Eucl d ≃L[ℝ] E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x i, ‖L.symm x i‖ ≤ B*‖x‖) :
    ‖L.symm.toContinuousLinearMap‖ ≤ ((d:ℝ)+1)*B := by
  apply L.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
  intro x
  rw [mul_assoc]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin d, (B*‖x‖)^2 := Finset.sum_le_sum
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h x i) _)
    _ = (d:ℝ)*(B*‖x‖)^2 := by simp [nsmul_eq_mul]
    _ ≤ (((d:ℝ)+1)*(B*‖x‖))^2 := by
      rw [show (((d:ℝ)+1)*(B*‖x‖))^2 = ((d:ℝ)+1)^2*(B*‖x‖)^2 from mul_pow _ _ _]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [show 0 ≤ (d:ℝ) by positivity]

/-- All cutoff jets move through the actual affine pullback with the
explicit power of the affine linear part, including order zero. -/
theorem affine_jet_le {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : 𝓢(G,ℂ)) (L : E →L[ℝ] G) (b : G) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => f (L y+b)) x‖ ≤
      ‖iteratedFDeriv ℝ j (f : G → ℂ) (L x+b)‖ * ‖L‖^j := by
  let g : G → ℂ := fun y => f (y+b)
  have hg : ContDiff ℝ ∞ g := f.smooth'.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ j (g ∘ L.toLinearMap) x‖ ≤ _
  have he : g ∘ L.toLinearMap = g ∘ L := rfl
  rw [he,L.iteratedFDeriv_comp_right hg x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
  simp only [g,iteratedFDeriv_comp_add_right,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- A product of individually bounded columns controls the forward
cell diameter with a single degree-linear factor. -/
theorem opNorm_le_basis_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (L : Eucl d →L[ℝ] E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖L (EuclideanSpace.single i 1)‖ ≤ B) :
    ‖L‖ ≤ (d:ℝ)*B := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hx : (∑ i : Fin d, x i • EuclideanSpace.single i (1:ℝ)) = x := by
    let b := PiLp.basisFun 2 ℝ (Fin d)
    change (∑ i : Fin d, x i • EuclideanSpace.single i (1:ℝ)) = x
    simpa only [b,PiLp.basisFun_apply,PiLp.basisFun_repr] using b.sum_repr x
  calc
    _ = ‖∑ i : Fin d, x i • L (EuclideanSpace.single i (1:ℝ))‖ := by
      conv_lhs => rw [← hx]
      simp only [map_sum,map_smul]
    _ ≤ ∑ i : Fin d, ‖x i • L (EuclideanSpace.single i (1:ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖x‖*B := Finset.sum_le_sum (fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i) (h i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [nsmul_eq_mul]; ring


/-- The real stage uses an explicit affine unit cell in a basis of
physical directions, with both the support radius and inverse norm
controlled by the same chosen scale. -/
theorem calibrated_basis_cell {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {d : ℕ} (b : Module.Basis (Fin d) ℝ G)
    (hcol : ∀ i, ‖b i‖ ≤ 1) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hc : ∀ y i, ‖b.repr y i‖ ≤ B*‖y‖) (X : G) :
    let r := ε/(2*((d:ℝ)+1)^2)
    ∃ (E : Eucl d ≃L[ℝ] G) (a : G),
      (∀ i, E (EuclideanSpace.single i (1:ℝ)) = r • b i) ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ ((d:ℝ)+1)*B*r⁻¹ ∧
      ((fun x => E x+a) '' {x | ∀ i, |10*x i-5| ≤ 4}) ⊆ Metric.closedBall X (ε/2) ∧
      X ∈ (fun x => E x+a) '' {x | ∀ i, |10*x i-5| < 1} := by
  intro r
  have hr : 0 < r := by dsimp only [r]; positivity
  let c := PiLp.basisFun 2 ℝ (Fin d)
  let U : Eucl d ≃L[ℝ] G := (c.equivFun.trans b.equivFun.symm).toContinuousLinearEquiv
  have hU (i : Fin d) : U (EuclideanSpace.single i (1:ℝ)) = b i := by
    change b.equivFun.symm (c.equivFun (EuclideanSpace.single i 1)) = _
    apply b.equivFun.injective
    have he : EuclideanSpace.single i (1:ℝ) = c i := by simp [c,PiLp.basisFun_apply]
    rw [LinearEquiv.apply_symm_apply,he]
    ext j
    simp only [Module.Basis.equivFun_self]
  have hUi (x : G) (i : Fin d) : (U.symm x) i = b.repr x i := by
    change (c.equivFun.symm (b.equivFun x)) i = _
    have he : c.equivFun (c.equivFun.symm (b.equivFun x)) = b.equivFun x := c.equivFun.apply_symm_apply _
    have h := congrFun he i
    simpa only [c,Module.Basis.equivFun_apply,PiLp.basisFun_repr] using h
  have hUop : ‖U.toContinuousLinearMap‖ ≤ (d:ℝ) := by
    simpa only [mul_one] using opNorm_le_basis_columns U.toContinuousLinearMap zero_le_one
      (fun i => (congrArg norm (hU i)).symm ▸ hcol i)
  let L : Eucl d ≃L[ℝ] Eucl d :=
    (LinearEquiv.smulOfNeZero ℝ (Eucl d) r hr.ne').toContinuousLinearEquiv
  let E := L.trans U
  let z : Eucl d := WithLp.toLp 2 (fun _ => (1/2:ℝ))
  let a := X-E z
  have hE (x : Eucl d) : E x = r•U x := by
    change U (r•x) = _
    rw [map_smul]
  refine ⟨E,a,fun i => by rw [hE,hU],?_,?_,?_⟩
  · apply E.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
    intro x
    have he : E.symm x = r⁻¹ • U.symm x := by
      apply E.injective
      rw [E.apply_symm_apply,hE,map_smul,U.apply_symm_apply,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    change ‖E.symm x‖ ≤ ((d:ℝ)+1)*B*r⁻¹*‖x‖
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hInv := euclidean_inverse_from_coordinate_bounds U hB (fun y i => hUi y i ▸ hc y i)
    have hy := (U.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hInv (norm_nonneg x))
    change ‖U.symm x‖ ≤ (((d:ℝ)+1)*B)*‖x‖ at hy
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
    ring
  · rintro y ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall,dist_eq_norm]
    have he : E x+a-X = E (x-z) := by dsimp only [a]; rw [map_sub]; abel
    rw [he,hE,norm_smul,Real.norm_of_nonneg hr.le]
    have hrad : ‖x-z‖ ≤ (d:ℝ)+1 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        _ ≤ ∑ _i : Fin d, (1:ℝ)^2 := Finset.sum_le_sum (fun i _ => by
          apply pow_le_pow_left₀ (norm_nonneg _) _ _
          change ‖x i-(1/2:ℝ)‖ ≤ 1
          rw [Real.norm_eq_abs,abs_le]
          have hi := abs_le.mp (hx i)
          constructor <;> linarith)
        _ ≤ _ := by simp; nlinarith [show 0 ≤ (d:ℝ) by positivity]
    have hOp : ‖U (x-z)‖ ≤ (d:ℝ)*((d:ℝ)+1) :=
      (U.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul hUop hrad (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left hOp hr.le).trans ?_
    have hi : (d:ℝ)*((d:ℝ)+1) ≤ ((d:ℝ)+1)^2 := by nlinarith [show 0 ≤ (d:ℝ) by positivity]
    refine (mul_le_mul_of_nonneg_left hi hr.le).trans_eq ?_
    dsimp only [r]
    field_simp
  · refine ⟨z,fun i => ?_,?_⟩
    · change |10*(1/2:ℝ)-5| < 1
      norm_num
    · dsimp only [a]
      abel


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget
