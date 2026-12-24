module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantitativeAtlas

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NormBudget TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ActualAnalyticSeed
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantifiedCellMeasures

def explicitSeedFactor (d s : ℕ) : ℝ :=
  let b := 10*((d:ℝ)+1)
  let aπ := 1+2*Real.pi
  let J := max 1 (((d:ℝ)+2)/(2*Real.pi))
  let L := J * max 1 (b*Real.exp 1)
  let t := s+2*d
  (((d:ℝ)+1)*(2*b)*aπ)^s * Real.exp ((s:ℝ)+1) *
    ((((t:ℝ)+s+1)^(s+t)*L^t)) * (∑' j : KVec d, ∏ i, intWeight (j i))

def explicitInverseBudget (n : ℕ) (τ R : ℝ) : ℝ :=
  (((n*4:ℕ):ℝ)+1)*(160*(1+R)/τ)*((τ/512)/(2*(((n*4:ℕ):ℝ)+1)^2))⁻¹

def explicitRealDensityBudget (n p : ℕ) (A b R τ : ℝ) : ℝ :=
  let I := explicitInverseBudget n τ R
  let L := max 1 ((τ/16)*I)
  (((n*4).factorial:ℝ)*I^(n*4)) *
    (degreeCutCeiling n p A b R (τ/4) * packedJetCoefficient n p L *
      explicitSeedFactor (n*4) (n*p+2*(n*4)))

/-- The normalized value of the original real OS distribution has an
explicit uniform-degree bound on every genuinely ordered configuration.
The normalization uses the true affine Jacobian, not a point functional. -/
theorem corrected_OS_canonical_quantitative_density {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (hSum : Summable intWeight) :
    ∃ (p : ℕ) (A b : ℝ), 0 < A ∧ 0 ≤ b ∧
    ∀ {n : ℕ} (hn : 2 ≤ n) (X : Tuples n) {τ R : ℝ}
      (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hR : 0 ≤ R)
      (hX : ∀ i, ‖X i‖ ≤ R)
      (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0-X i 0),
      ∃ (U : Set (Eucl (n*4))) (g : Eucl (n*4) → ℂ),
        IsOpen U ∧ canonicalAbsoluteCoords n X ∈ U ∧ Continuous g ∧ AnalyticOnNhd ℝ g U ∧
        ‖g (canonicalAbsoluteCoords n X)‖ ≤ explicitRealDensityBudget n p A b R τ ∧
        ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
          canonicalAbsoluteDistribution F n f = ∫ y, g y*f y := by
  obtain ⟨p,A,b,hA,hb,hSource⟩ := corrected_OS_common_source_Cauchy h hSum
  refine ⟨p,A,b,hA,hb,?_⟩
  intro n hn X τ R hτ hτ₁ hR hX hGap
  obtain ⟨E,a,hI,hCell,hXCell,hE⟩ := hSource hn X hτ hτ₁ hR hX hGap
  let I0 := explicitInverseBudget n τ R
  let L0 := max 1 ((τ/16)*I0)
  let C := degreeCutCeiling n p A b R (τ/4)*packedJetCoefficient n p L0
  let T := (F n (fun _ => PUnit.unit)).comp (affinePull E.symm (-E.symm a))
  let d := n*4
  let s := n*p+2*d
  let B := 10*((d:ℝ)+1)
  have hB : 1 ≤ B := by dsimp [B]; linarith [show (0:ℝ) ≤ d from by positivity]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hc0 : 0 ≤ degreeCutCeiling n p A b R (τ/4) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => cutNumericalCoefficient_nonneg (by positivity) hR))
  have hL0 : 0 ≤ L0 := zero_le_one.trans (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C,packedJetCoefficient]; positivity
  have hcoef : degreeCutCeiling n p A b R (τ/4) *
      packedJetCoefficient n p (max 1 ((τ/16)*‖E.symm.toContinuousLinearMap‖)) ≤ C := by
    have hI' : ‖E.symm.toContinuousLinearMap‖ ≤ I0 := hI
    have he := max_le_max_left (1:ℝ) (mul_le_mul_of_nonneg_left hI' (by positivity : 0 ≤ τ/16))
    dsimp only [C,packedJetCoefficient,L0]
    gcongr
  have hT (i : Fin d) (f : 𝓢(Eucl d,ℂ)) (q : ℕ) (V : ℝ)
      (hS : tsupport (f : Eucl d → ℂ) ⊆ outerCube d) (hV : 0 ≤ V)
      (hW : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ V) :
      ‖T (((fun g : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} g)^[q]) f)‖ ≤
        C*B^q*(q.factorial:ℝ)*V := by
    have hJ (j : ℕ) (hj : j ≤ s) (y : Eucl d) :
        ‖iteratedFDeriv ℝ j (f : Eucl d → ℂ) y‖ ≤ V := by
      have hb : ‖iteratedFDeriv ℝ j (f : Eucl d → ℂ) y‖ ≤ SchwartzMap.seminorm ℂ 0 j f := by
        simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℂ 0 j f y
      exact hb.trans (hW 0 (Nat.zero_le _) j hj)
    refine (hE i f q V hS hV hJ).trans ?_
    calc
      _ ≤ (q.factorial:ℝ)*C*V := by gcongr
      _ ≤ (q.factorial:ℝ)*C*V * B^q := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)
      _ = _ := by ring
  have hT₀ (f : 𝓢(Eucl d,ℂ)) (V : ℝ)
      (hS : tsupport (f : Eucl d → ℂ) ⊆ outerCube d) (hV : 0 ≤ V)
      (hW : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ V) :
      ‖T f‖ ≤ C*V := by
    let i : Fin d := ⟨0,by dsimp only [d]; omega⟩
    simpa only [Function.iterate_zero,id_eq,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using
      hT i f 0 V hS hV hW
  obtain ⟨g,hg,ha,hG,hRep⟩ := quantitative_density_from_directional_bounds T s B C hB0 hC hT hT₀
  let Q := canonicalAbsoluteCoords n
  let L := E.trans Q
  let a' := Q a
  let J := fun y => L y+a'
  let U := J '' innerCube d
  let u := fun y => (|(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| : ℝ) • g (L.symm (y-a'))
  have hJ (y : Eucl d) : J y = Q (E y+a) := (map_add Q _ _).symm
  obtain ⟨hu,huA,hInt⟩ := affine_density_exact L a' g hg ha
  have hOpen : IsOpen U :=
    (L.toHomeomorph.trans (Homeomorph.addRight a')).isOpenMap _ (innerCube_open d)
  obtain ⟨x,hx,hXeq⟩ := hXCell
  change E x+a = X at hXeq
  have hloc : Q X ∈ U := ⟨x,hx,(hJ x).trans (congrArg Q hXeq)⟩
  refine ⟨U,u,hOpen,hloc,hu,huA,?_ ,?_⟩
  · have hP : L.symm (Q X-a') = x := by
      have he : Q X-a' = L x := by
        rw [← hXeq,map_add]
        change Q (E x)+Q a-Q a = Q (E x)
        rw [add_sub_cancel_right]
      rw [he,L.symm_apply_apply]
    have hx' : ‖g x‖ ≤ C * explicitSeedFactor d s := by
      have h := hG x hx
      have hAeq : (10*(((n*4:ℕ):ℝ)+1) * ((s:ℝ)+1))/B = (s:ℝ)+1 := by
        change (B*((s:ℝ)+1))/B = _
        field_simp [hB0.ne']
      dsimp only [explicitSeedFactor]
      have hOne : (10*(((n*4:ℕ):ℝ)+1))/B = 1 := div_self hB0.ne'
      rw [hAeq,hOne] at h
      exact h.trans_eq (by dsimp only [B]; ring)
    have hLinv : ‖L.symm.toContinuousLinearMap‖ ≤ I0 := by
      change ‖E.symm.toContinuousLinearMap.comp Q.symm.toContinuousLinearMap‖ ≤ _
      have hQinv := TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut.canonicalAbsoluteCoords_symm_opNorm_le n
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hI' : ‖E.symm.toContinuousLinearMap‖ ≤ I0 := hI
      have hQ' : ‖Q.symm.toContinuousLinearMap‖ ≤ 1 := hQinv
      have hv : ‖E.symm.toContinuousLinearMap‖*‖Q.symm.toContinuousLinearMap‖ ≤ I0*1 :=
        mul_le_mul hI' hQ' (norm_nonneg _) ((norm_nonneg _).trans hI')
      rwa [mul_one] at hv
    have hJac : |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| ≤ (d.factorial:ℝ)*I0^d := by
      rw [← LinearEquiv.coe_det,← Units.val_inv_eq_inv_val,LinearEquiv.coe_inv_det]
      exact (determinant_le_factorial_norm L.symm.toContinuousLinearMap).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLinv _) (by positivity))
    change ‖u (Q X)‖ ≤ _
    rw [show ‖u (Q X)‖ = |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| * ‖g x‖ from
      by dsimp only [u]; rw [hP,norm_smul,Real.norm_of_nonneg (abs_nonneg _)]]
    exact mul_le_mul hJac hx' (norm_nonneg _) (by have hI0 := (norm_nonneg _).trans hLinv; positivity)
  · intro f hf
    let φ := affinePull L a' f
    have hS : tsupport (φ : Eucl d → ℂ) ⊆ innerCube d := by
      change tsupport (affinePull L a' f : Eucl d → ℂ) ⊆ _
      rw [affinePull_tsupport]
      intro y hy
      obtain ⟨z,hz,hzy⟩ := hf hy
      have hh : z=y := L.injective (add_right_cancel hzy)
      exact hh ▸ hz
    have h := hRep φ hS
    have he : T φ = canonicalAbsoluteDistribution F n f := by
      change F n _ (affinePull E.symm (-E.symm a) φ) = F n _ (affinePull Q 0 f)
      congr 1
      ext y
      simp only [φ,affinePull_apply,L,a',ContinuousLinearEquiv.trans_apply,map_add,map_neg,
        ContinuousLinearEquiv.apply_symm_apply,neg_add_cancel_right,add_zero]
    rw [← he,h]
    simp only [φ,affinePull_apply]
    change (∫ y, g y * f (J y)) = ∫ y, u y * f y
    exact hInt f f.continuous

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
