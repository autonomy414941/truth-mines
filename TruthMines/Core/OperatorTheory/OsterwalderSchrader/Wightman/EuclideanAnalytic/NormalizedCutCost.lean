module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.GrowthNormBudget

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantifiedCellMeasures

private theorem join_adjoint_norm_le_one (m n : ℕ) :
    ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖ ≤ 1 := by
  let J := (flatGramCut m n).symm
  have he : ((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap =
      J.toContinuousLinearEquiv.toContinuousLinearMap := rfl
  rw [he,LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖J x‖ ≤ 1*‖x‖
  rw [J.norm_map,one_mul]

private theorem normalized_cell_adjoint_bound {n : ℕ}
    (L : Eucl (n*4) ≃L[ℝ] Eucl (n*4)) {B : ℝ} (hB : 0 ≤ B)
    (hL : ‖L.symm.toContinuousLinearMap‖ ≤ B) :
    ‖((L.trans (cutCoordEquiv n).symm).symm.toContinuousLinearMap.adjoint)‖ ≤ B := by
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  change ‖L.symm ((cutCoordEquiv n) x)‖ ≤ _
  have he : ‖(cutCoordEquiv n) x‖ = ‖x‖ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv).norm_map x
  exact ((L.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))).trans_eq (congrArg (B*·) he)

/-- The Fourier budget of every calibrated physical cut is determined
by the same E0' data and a linear-degree scale factor. -/
theorem calibrated_budget_le {m n p : ℕ} {A b R τ : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R)
    (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4))
    (hL : ‖L.symm.toContinuousLinearMap‖ ≤ (τ/4)⁻¹) :
    cutFourierBudget m n p A b R τ L ≤
      (physicalModeBudget p m A b (3*R+1) (cutMaskJet m p τ) *
        physicalModeBudget p n A b (3*R+1) (cutMaskJet n p τ)) *
        ((1+(τ/4)⁻¹)^((m+n)*p)*(∑' z : ℤ, intWeight z)^((m+n)*4)) := by
  unfold cutFourierBudget physicalCutModeBudget
  dsimp only
  rw [grid_weight_factorizes]
  have hA := join_adjoint_norm_le_one m n
  have hW := normalized_cell_adjoint_bound L (by positivity) hL
  have hAB :
      ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖ *
      ‖((L.trans (cutCoordEquiv (m+n)).symm).symm.toContinuousLinearMap.adjoint)‖ ≤ (τ/4)⁻¹ := by
    simpa only [one_mul] using mul_le_mul hA hW (by positivity) (by norm_num)
  have hg : 0 ≤ ∑' z : ℤ, intWeight z := tsum_nonneg (fun _ => TruthMines.Core.Analysis.integerFourierWeight_nonneg _)
  let U := ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖
  let V := ‖((L.trans (cutCoordEquiv (m+n)).symm).symm.toContinuousLinearMap.adjoint)‖
  let M₁ := physicalModeBudget p m A b (3*R+1) (cutMaskJet m p τ)
  let M₂ := physicalModeBudget p n A b (3*R+1) (cutMaskJet n p τ)
  let D := 1+(τ/4)⁻¹
  have h₁ : M₁*(1+U*V)^(m*p) ≤ M₁*D^(m*p) := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [U,V]; positivity)
      (by dsimp only [D,U,V]; linarith) _) (by dsimp [M₁,physicalModeBudget,cutMaskJet]; positivity)
  have h₂ : M₂*(1+U*V)^(n*p) ≤ M₂*D^(n*p) := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [U,V]; positivity)
      (by dsimp only [D,U,V]; linarith) _) (by dsimp [M₂,physicalModeBudget,cutMaskJet]; positivity)
  let G := (∑' z : ℤ, intWeight z)^((m+n)*4)
  change (M₁*(1+U*V)^(m*p))*(M₂*(1+U*V)^(n*p))*G ≤ M₁*M₂*(D^((m+n)*p)*G)
  calc
    _ ≤ ((M₁*D^(m*p))*(M₂*D^(n*p)))*G := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hg _)
      exact mul_le_mul h₁ h₂ (by dsimp [M₂,physicalModeBudget,cutMaskJet,U,V]; positivity)
        (by dsimp [M₁,physicalModeBudget,cutMaskJet,D]; positivity)
    _ = _ := by rw [Nat.add_mul,pow_add]; ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantifiedCellMeasures

theorem canonicalAbsoluteCoords_symm_opNorm_le (N : ℕ) :
    ‖(canonicalAbsoluteCoords N).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv : (Fin N × Fin 4) ≃ Fin (N*4))
  change ‖(flat N).symm (E.symm x)‖ ≤ _
  have he := ((flat N).symm.toContinuousLinearMap.le_opNorm (E.symm x)).trans
    (mul_le_mul_of_nonneg_right (flat_symm_norm_le N) (norm_nonneg _))
  change ‖(flat N).symm (E.symm x)‖ ≤ 1 * ‖E.symm x‖ at he
  rwa [E.symm.norm_map] at he

private theorem slotRotation_opNorm_le (N : ℕ) (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) :
    ‖(slotRotation N Q).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact Q.norm_map (x i) ▸ norm_le_pi_norm x i

/-- Closed form for the true affine normalization chain inside a physical
cut, for a source test given on the common suffix cell. -/
theorem actual_cut_normalization_jet {m n : ℕ} (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (E : Eucl ((m+n)*4) ≃L[ℝ] Tuples (m+n)) (b : Tuples (m+n))
    (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4)) (α : Eucl ((m+n)*4))
    (f : 𝓢(Eucl ((m+n)*4),ℂ)) {γ : ℝ} (hγ : 0 ≤ γ) (hL : ∀ x, L x = γ • x) :
    let φ := affinePull E.symm (-E.symm b) f
    let g := affinePull (L.trans (cutCoordEquiv (m+n)).symm) ((cutCoordEquiv (m+n)).symm α)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm (chartTest m n Q a s φ))
    ∃ (A : Eucl ((m+n)*4) →L[ℝ] Eucl ((m+n)*4)) (c : Eucl ((m+n)*4)),
      ‖A‖ ≤ γ*‖E.symm.toContinuousLinearMap‖ ∧
      (g : Eucl ((m+n)*4) → ℂ) = fun x => f (A x+c) := by
  intro φ g
  let T := slotRotation (m+n) Q.symm
  let U := (canonicalAbsoluteCoords (m+n)).symm
  let d : Tuples (m+n) := (fun _ => a) - shiftSecondBlock m n s
  let A := (E.symm.toContinuousLinearMap.comp T.toContinuousLinearMap).comp
    (U.toContinuousLinearMap.comp L.toContinuousLinearMap)
  let c := E.symm (T (U α-d)) - E.symm b
  refine ⟨A,c,?_ ,?_⟩
  · have hOp : ‖L.toContinuousLinearMap‖ ≤ γ := by
      apply ContinuousLinearMap.opNorm_le_bound _ hγ
      intro x
      change ‖L x‖ ≤ _
      rw [hL,norm_smul,Real.norm_of_nonneg hγ]
    have hU : ‖U.toContinuousLinearMap‖ ≤ 1 := canonicalAbsoluteCoords_symm_opNorm_le _
    have hT : ‖T.toContinuousLinearMap‖ ≤ 1 := slotRotation_opNorm_le _ _
    unfold A
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ (‖E.symm.toContinuousLinearMap‖*‖T.toContinuousLinearMap‖)*
           (‖U.toContinuousLinearMap‖*‖L.toContinuousLinearMap‖) :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) (by positivity)
      _ ≤ (‖E.symm.toContinuousLinearMap‖*1)*(1*γ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
          (mul_le_mul hU hOp (norm_nonneg _) (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  · funext x
    have hf : g x = φ (T (U (L x + α)-d)) := by
      simp only [g,affinePull_apply,ContinuousLinearEquiv.trans_apply,map_add,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,chartTest,
        ContinuousLinearMap.comp_apply,SchwartzMap.compSubConstCLM_apply,rotateTest_apply,
        T,U,d]
      rfl
    rw [hf]
    rw [show φ (T (U (L x+α)-d)) = f (E.symm (T (U (L x+α)-d)) + -E.symm b) from affinePull_apply _ _ _ _]
    congr 1
    simp only [map_add,map_sub,A,c,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    abel

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut


noncomputable section
open MeasureTheory Set LineDeriv
open scoped Topology ContDiff BigOperators FourierTransform SchwartzMap RealInnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ExplicitCost

private def multiplier {d : ℕ} (w v : Eucl d) : ℂ :=
  (2*Real.pi*inner ℝ w v : ℝ)*Complex.I

private theorem fourier_direction_eval {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (w v : Eucl d) :
    (𝓕 (∂_{v} f : 𝓢(Eucl d,ℂ))) w = multiplier w v * (𝓕 f) w := by
  have h : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply, SchwartzMap.smulLeftCLM_apply h]
  change ((2:ℂ)*↑Real.pi*Complex.I) * ((inner ℝ w v : ℂ) * _) = _
  dsimp only [multiplier]
  push_cast
  ring

private theorem fourier_direction_power_eval {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (w v : Eucl d)
    (k : ℕ) :
    (𝓕 (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[k]) f)) w =
      (multiplier w v)^k * (𝓕 f) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',fourier_direction_eval,ih,pow_succ',mul_assoc]

private theorem multiplier_norm {d : ℕ} (w v : Eucl d) :
    ‖multiplier w v‖ = 2*Real.pi*|inner ℝ w v| := by
  rw [multiplier,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi)]

private theorem dominant_coordinate {d : ℕ} (hd : 0 < d) (w : Eucl d) :
    ∃ i : Fin d, ‖w‖ ≤ (((d:ℝ)+1)/(2*Real.pi)) * ‖multiplier w (EuclideanSpace.single i 1)‖ := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun i => ‖w i‖) ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  refine ⟨i,?_⟩
  have hI : inner ℝ w (EuclideanSpace.single i 1) = w i := by
    rw [real_inner_comm,EuclideanSpace.inner_single_left]
    simp
  rw [multiplier_norm,hI,← Real.norm_eq_abs]
  have hM : (((d:ℝ)+1)/(2*Real.pi))*(2*Real.pi*‖w i‖) = ((d:ℝ)+1)*‖w i‖ := by
    field_simp
  rw [hM,PiLp.norm_eq_of_L2]
  apply (Real.sqrt_le_left (by positivity)).2
  calc
    _ ≤ ∑ _j : Fin d, ‖w i‖^2 := Finset.sum_le_sum (fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hi j (Finset.mem_univ _)) 2)
    _ = (d:ℝ)*‖w i‖^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Replace the Fourier seminorm in the actual cut proof by a finite,
explicit derivative order and one uniform L¹ envelope. -/
theorem weightedTorusCost_from_coordinate_integrals {d : ℕ} (hd : 0 < d)
    (m : ℕ) (f : 𝓢(Eucl d,ℂ)) (M : ℝ) (hM : 0 ≤ M)
    (h0 : (∫ x, ‖f x‖) ≤ M)
    (h : ∀ i : Fin d, (∫ x, ‖((fun g : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} g)^[m+2*d]) f x‖) ≤ M) :
    weightedTorusCost f m ≤
      (2:ℝ)^(m+2*d)*M*(1+(((d:ℝ)+1)/(2*Real.pi))^(m+2*d)) := by
  let k := m+2*d
  let C := ((d:ℝ)+1)/(2*Real.pi)
  let g : 𝓢(Eucl d,ℂ) := 𝓕 f
  have h0' : SchwartzMap.seminorm ℂ 0 0 g ≤ M := by
    apply SchwartzMap.seminorm_le_bound _ _ _ _ hM
    intro w
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact (Real.norm_fourier_le_integral_norm (f : Eucl d → ℂ) w).trans h0
  have hk' : SchwartzMap.seminorm ℂ k 0 g ≤ M*C^k := by
    apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
    intro w
    rw [norm_iteratedFDeriv_zero]
    obtain ⟨i,hi⟩ := dominant_coordinate hd w
    let v : Eucl d := EuclideanSpace.single i 1
    have he := (Real.norm_fourier_le_integral_norm
      ((((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[k]) f : 𝓢(Eucl d,ℂ)) : Eucl d → ℂ) w).trans (h i)
    change ‖(𝓕 (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[k]) f)) w‖ ≤ M at he
    rw [fourier_direction_power_eval,norm_mul,norm_pow] at he
    calc
      _ ≤ (C*‖multiplier w v‖)^k*‖g w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi _) (norm_nonneg _)
      _ = C^k*(‖multiplier w v‖^k*‖g w‖) := by rw [mul_pow,mul_assoc]
      _ ≤ C^k*M := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := mul_comm _ _
  change (2:ℝ)^k*(SchwartzMap.seminorm ℂ 0 0 g+SchwartzMap.seminorm ℂ k 0 g) ≤ (2:ℝ)^k*M*(1+C^k)
  calc
    _ ≤ (2:ℝ)^k*(M+M*C^k) := mul_le_mul_of_nonneg_left (add_le_add h0' hk') (by positivity)
    _ = _ := by ring


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ExplicitCost

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantifiedCellMeasures TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ExplicitCost

/-- Quantitative Fourier cost of the true normalized cut pullback. This
is the ordinary degree-linear jet bound on the original source test. -/
theorem weightedTorusCost_affine_from_unitJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hd : 0 < d) (m : ℕ) (f : 𝓢(E,ℂ)) (g : 𝓢(Eucl d,ℂ))
    (A : Eucl d →L[ℝ] E) (b : E)
    (hcomp : (g : Eucl d → ℂ) = fun x => f (A x+b))
    (hg : tsupport (g : Eucl d → ℂ) ⊆ openCell d)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 1 ≤ L) (hA : ‖A‖ ≤ L)
    (hf : ∀ j ≤ m+2*d, ∀ x, ‖iteratedFDeriv ℝ j (f : E → ℂ) x‖ ≤ M) :
    weightedTorusCost g m ≤
      (2:ℝ)^(m+2*d)*(M*L^(m+2*d))*(1+(((d:ℝ)+1)/(2*Real.pi))^(m+2*d)) := by
  have he (j : ℕ) (hj : j ≤ m+2*d) (x : Eucl d) :
      ‖iteratedFDeriv ℝ j (g : Eucl d → ℂ) x‖ ≤ M*L^(m+2*d) := by
    rw [hcomp]
    exact (affine_jet_le f A b j x).trans
      (mul_le_mul (hf j hj _) ((pow_le_pow_left₀ (norm_nonneg _) hA _).trans
        (pow_le_pow_right₀ hL hj)) (by positivity) hM)
  have hm : 0 ≤ M*L^(m+2*d) := by positivity
  have h₀ := unitCell_direction_integral_bound g 0 0 (by simp) hg _
    (he 0 (Nat.zero_le _))
  simp only [Function.iterate_zero, id_eq] at h₀
  apply weightedTorusCost_from_coordinate_integrals hd m g _ hm h₀
  intro i
  exact unitCell_direction_integral_bound g (EuclideanSpace.single i (1:ℝ)) _
    (by simp [EuclideanSpace.single,PiLp.norm_single]) hg _ (he _ le_rfl)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantifiedCellMeasures

/-- The calibrated cut budget with its one-dimensional Fourier mass
left variable for the arithmetic estimate. -/
def cutNumericalCoefficientWithMass (m n p : ℕ) (A b R τ S : ℝ) : ℝ :=
  (physicalCutModeBudget m p A b R τ * physicalCutModeBudget n p A b R τ) *
    ((1+(τ/4)⁻¹)^((m+n)*p)*S^((m+n)*4))

abbrev cutNumericalCoefficient (m n p : ℕ) (A b R τ : ℝ) : ℝ :=
  cutNumericalCoefficientWithMass m n p A b R τ (∑' z : ℤ, intWeight z)

def packedJetCoefficient (N p : ℕ) (L : ℝ) : ℝ :=
  (2*L)^(N*p+2*(N*4))*(1+((((N*4:ℕ):ℝ)+1)/(2*Real.pi))^(N*p+2*(N*4)))

/-- A single genuine physical cut with all Fourier costs discharged
against jets in the common source chart. The test remains nonseparated. -/
theorem corrected_E0_rotated_affine_cauchy {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ (p : ℕ) (A b : ℝ), 0 < A ∧ 0 ≤ b ∧
    ∀ {m n : ℕ} (X : Tuples ((m+1)+(n+1))) (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
      (hQ : LinearMap.det Q.toLinearEquiv.toLinearMap = 1) {τ R : ℝ}
      (hτ : 0 < τ) (hR : 0 ≤ R)
      (hX : ∀ i, ‖X i‖ ≤ R)
      (hGap : ∀ i j, i < j → τ ≤ (Q (X j)) 0-(Q (X i)) 0)
      (E : Eucl (((m+1)+(n+1))*4) ≃L[ℝ] Tuples ((m+1)+(n+1))) (c : Tuples ((m+1)+(n+1)))
      (f : 𝓢(Eucl (((m+1)+(n+1))*4),ℂ)) (j : ℕ) (M L : ℝ),
      0 ≤ M → 1 ≤ L → (τ/4)*‖E.symm.toContinuousLinearMap‖ ≤ L →
      (∀ i ≤ ((m+1)+(n+1))*p+2*(((m+1)+(n+1))*4), ∀ y,
        ‖iteratedFDeriv ℝ i (f : Eucl (((m+1)+(n+1))*4) → ℂ) y‖ ≤ M) →
      let φ := affinePull E.symm (-E.symm c) f
      tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ Metric.closedBall X (τ/256) →
      tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ {x | strictChronological x} →
      let v := slotRotation ((m+1)+(n+1)) Q.symm (shiftSecondBlock (m+1) (n+1) 1)
      ‖F ((m+1)+(n+1)) (fun _ => PUnit.unit)
          (((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ)‖ ≤
        j.factorial * (cutNumericalCoefficient (m+1) (n+1) p A b R τ *
          packedJetCoefficient ((m+1)+(n+1)) p L * M) / (τ/8)^j := by
  obtain ⟨p,A,b,hA,hb,hCut⟩ := corrected_E0_rotated_suffix_calibrated h
  refine ⟨p,A,b,hA,hb,?_⟩
  intro m n X Q hQ τ R hτ hR hX hGap E c f j M L hM hL hE hD φ hφ hφord v
  obtain ⟨a,s,D,α,hs,ha,hsR,hScale,hInv,hEst⟩ := hCut X Q hQ hτ hR hX hGap
  obtain ⟨hg,hj⟩ := hEst φ j hφ hφord
  obtain ⟨C,d,hC,he⟩ := actual_cut_normalization_jet Q a s E c D α f
    (show 0 ≤ τ/4 by positivity) hScale
  let N := (m+1)+(n+1)
  let g := affinePull (D.trans (cutCoordEquiv N).symm) ((cutCoordEquiv N).symm α)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat N).symm (chartTest (m+1) (n+1) Q a s φ))
  let k := N*p+2*(N*4)
  let P := packedJetCoefficient N p L
  let B := cutNumericalCoefficient (m+1) (n+1) p A b R τ
  have hD' : ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i (f : Eucl (N*4) → ℂ) y‖ ≤ M := hD
  have hg' : tsupport (g : Eucl (N*4) → ℂ) ⊆ openCell (N*4) := hg
  have hn : 0 < N*4 := by dsimp only [N]; positivity
  have hG := weightedTorusCost_affine_from_unitJet hn (N*p) f g C d he hg' hM hL (hC.trans hE) hD'
  have hG' : weightedTorusCost g ((m+1)*p+(n+1)*p) ≤ P*M := by
    rw [← Nat.add_mul]
    refine hG.trans_eq ?_
    dsimp only [P,packedJetCoefficient]
    rw [mul_pow]
    ring
  have hB := calibrated_budget_le hτ hR D hInv (m := m+1) (n := n+1) (p := p)
    (A := A) (b := b) (R := R)
  have hB' : cutFourierBudget (m+1) (n+1) p A b R τ D ≤ B := hB
  have hBpos : 0 ≤ B := by
    have hSumPos : 0 ≤ ∑' z : ℤ, intWeight z := tsum_nonneg TruthMines.Core.Analysis.integerFourierWeight_nonneg
    have hMode (j : ℕ) : 0 ≤ physicalModeBudget p j A b (3*R+1) (cutMaskJet j p τ) := by
      unfold physicalModeBudget cutMaskJet
      positivity
    have hInv : 0 ≤ 1+(τ/4)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (hMode _) (hMode _))
      (mul_nonneg (pow_nonneg hInv _) (pow_nonneg hSumPos _))
  have hNum : cutFourierBudget (m+1) (n+1) p A b R τ D *
      weightedTorusCost g ((m+1)*p+(n+1)*p) ≤ B*P*M := by
    rw [mul_assoc]
    exact mul_le_mul hB' hG' (by unfold weightedTorusCost; positivity) hBpos
  refine hj.trans ?_
  have hs0 : 0 < s/2 := by linarith
  rw [div_le_div_iff₀ (pow_pos hs0 _) (by positivity)]
  calc
    _ ≤ ((j.factorial:ℝ)*(B*P*M)) * (τ/8)^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNum (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show τ/8 ≤ s/2 by linarith) j)
      (by have hL0 : 0 ≤ L := zero_le_one.trans hL; unfold P packedJetCoefficient; positivity)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
