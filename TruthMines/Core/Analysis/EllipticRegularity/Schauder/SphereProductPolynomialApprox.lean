/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.CompactPolynomialKernel
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductModeLifts
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Bounded polynomial approximation of arbitrary sphere Hölder data

The polynomial peak weights average translations of the compact radial
extension. The existing affine averaging theorem controls the genuine
big Hölder norm. On the fixed sphere the kernel convolution is a member
of an actual finite power space. Values converge pointwise, without
claiming norm density in the big Hölder space.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

open Set Filter Function InnerProductSpace Submodule MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {k : ℝ} {α : ℝ≥0}
local notation "P" => AngularAmbient i j
local notation "X" => ZonalSpace (ZonalRadialSpace i)
local notation "Y" => ZonalSpace (ZonalRadialSpace j)
local notation "S" => sphereProduct (i:=i) (j:=j) k
local notation "PS" => spherePowerSpace (i:=i) (j:=j) (k:=k)

private def fixedDirectionSpace (a : X) (b : Y) (N : ℕ) : Submodule ℝ C(S,ℝ) :=
  span ℝ {u | ∃ p q : ℕ,p+q≤N ∧ u=spherePowerMode a b p q}

private theorem fixedMode_mem (a : X) (b : Y) {p q N : ℕ} (h : p+q≤N) :
    spherePowerMode (k:=k) a b p q∈fixedDirectionSpace a b N :=
  subset_span ⟨p,q,h,rfl⟩

private theorem linearMode_pow_mem (a : X) (b : Y) (c A B : ℝ) (N : ℕ) :
    (ContinuousMap.const S c+A • sphereDotX a+B • sphereDotY b)^N∈PS N := by
  let L : C(S,ℝ) := ContinuousMap.const S c+A • sphereDotX a+B • sphereDotY b
  have hsub (l : ℕ) : fixedDirectionSpace (k:=k) a b l ≤
      (fixedDirectionSpace a b (l+1)).comap (LinearMap.mulLeft ℝ L) := by
    apply span_le.mpr
    rintro u ⟨p,q,h,rfl⟩
    change L*spherePowerMode a b p q∈fixedDirectionSpace a b (l+1)
    have he : L*spherePowerMode a b p q =
        c • spherePowerMode a b p q +
        A • spherePowerMode a b (p+1) q + B • spherePowerMode a b p (q+1) := by
      ext z
      simp only [L,spherePowerMode,ContinuousMap.mul_apply,ContinuousMap.add_apply,
        ContinuousMap.const_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.pow_apply,pow_succ]
      ring
    rw [he]
    exact add_mem (add_mem (smul_mem _ _ (fixedMode_mem a b (by omega)))
      (smul_mem _ _ (fixedMode_mem a b (by omega)))) (smul_mem _ _ (fixedMode_mem a b (by omega)))
  have hL (n : ℕ) : L^n∈fixedDirectionSpace (k:=k) a b n := by
    induction n with
    | zero =>
      simpa [spherePowerMode] using fixedMode_mem (k:=k) a b (p:=0) (q:=0) (N:=0) (by simp)
    | succ n ih =>
      rw [pow_succ']
      exact hsub n ih
  have hinc : fixedDirectionSpace (k:=k) a b N≤PS N := by
    apply span_le.mpr
    rintro u ⟨p,q,h,rfl⟩
    exact spherePowerMode_mem_general a b h
  exact hinc (hL N)

/-- Actual Euclidean probability average of translations. -/
@[no_expose] def compactPolynomialAverage (hα : 0<α) (hα₁ : α≤1) {R : ℝ} (hR : 0<R)
    (n : ℕ) (f : BoundedHolder P ℝ m α) : BoundedHolder P ℝ m α := by
  let μ := compactPolynomialProbability (E:=P) R n
  letI : IsProbabilityMeasure μ := compactPolynomialProbability_isProbability hR n
  exact affineAverageHolder μ (A:=fun _ : P=>(ContinuousLinearMap.id ℝ P))
    (b:=fun t : P=>-t) continuous_const continuous_neg
    (fun _=>ContinuousLinearMap.norm_id_le) hα hα₁ f

theorem compactPolynomialAverage_apply (hα : 0<α) (hα₁ : α≤1) {R : ℝ} (hR : 0<R)
    (n : ℕ) (f : BoundedHolder P ℝ m α) (z : P) :
    compactPolynomialAverage hα hα₁ hR n f z =
      ∫ t,f (z-t) ∂compactPolynomialProbability R n := by
  unfold compactPolynomialAverage
  rw [affineAverageHolder_apply]
  rfl

theorem compactPolynomialAverage_norm (hα : 0<α) (hα₁ : α≤1) {R : ℝ} (hR : 0<R)
    (n : ℕ) (f : BoundedHolder P ℝ m α) :
    ‖compactPolynomialAverage hα hα₁ hR n f‖≤2*‖f‖ := by
  unfold compactPolynomialAverage
  let : IsProbabilityMeasure (compactPolynomialProbability (E:=P) R n) := compactPolynomialProbability_isProbability hR n
  exact norm_affineAverageHolder_le _ _ _ _ _ _ _

theorem compactPolynomialAverage_tendsto (hα : 0<α) (hα₁ : α≤1) {R : ℝ} (hR : 0<R)
    (f : BoundedHolder P ℝ m α) (z : P) :
    Tendsto (fun n=>compactPolynomialAverage hα hα₁ hR n f z) atTop (𝓝 (f z)) := by
  simp only [compactPolynomialAverage_apply]
  simpa only [sub_zero] using compactPolynomialProbability_tendsto hR
    (f:=fun t=>f (z-t)) (f.contDiff.continuous.comp (continuous_const.sub continuous_id))

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

theorem hasCompactSupport_val (u : SphereProductHolder χ m α) :
    HasCompactSupport (u.val:P→ℝ) := by
  apply χ.compact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro z hz
  by_contra! h
  apply hz
  rw [radial_formula u z,χ.zero_off h,zero_mul]

/-- Radializing an arbitrary ambient Hölder function gives an actual
sphere function with the same restriction values. -/
def radializeHolder (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k)
    (f : BoundedHolder P ℝ m α) : SphereProductHolder χ m α := by
  let v := radialCutoffCLM hα k χ.smooth χ.compact χ.nonzero f
  refine ⟨v,?_⟩
  intro z
  dsimp only [v]
  simp only [radialCutoffCLM_apply]
  by_cases hz : z∈nonzeroProduct
  · have hp := sphereRadialProjection_mem hk hz
    rw [sphereRadialProjection_fixed hk hp,χ.one hp,one_mul]
  · rw [χ.zero_off (fun h=>hz (χ.nonzero h)),zero_mul,zero_mul]

theorem radializeHolder_apply (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k)
    (f : BoundedHolder P ℝ m α) (z : P) :
    (radializeHolder hk hα χ f).val z=χ.toFun z*f (sphereRadialProjection k z) :=
  radialCutoffCLM_apply hα k χ.smooth χ.compact χ.nonzero f z

/-- On the sphere the kernel `1-‖z-y‖²/R²` is affine in the two
coordinate functions with direction y. -/
private def kernelLinear (R : ℝ) (y : P) : C(S,ℝ) :=
  ContinuousMap.const S (1-(k⁻¹^2+1+‖y‖^2)/R^2) +
    (2/(k*R^2)) • sphereDotX y.fst + (2/R^2) • sphereDotY y.snd

private theorem kernelLinear_apply (hk : 0<k) {R : ℝ} (hR : 0<R) (y : P) (z : S) :
    kernelLinear R y z=1-‖z.val-y‖^2/R^2 := by
  have hn := sphereProduct_norms hk z.property
  have hz : ‖z.val‖^2=k⁻¹^2+1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,hn.1,hn.2,one_pow]
  have hinner := norm_sub_sq_real z.val y
  rw [hz,WithLp.prod_inner_apply] at hinner
  change ‖z.val-y‖^2=k⁻¹^2+1-2*(⟪z.val.fst,y.fst⟫_ℝ+⟪z.val.snd,y.snd⟫_ℝ)+‖y‖^2 at hinner
  change 1-(k⁻¹^2+1+‖y‖^2)/R^2+
    (2/(k*R^2))*(k*⟪y.fst,z.val.fst⟫_ℝ)+(2/R^2)*⟪y.snd,z.val.snd⟫_ℝ=_
  rw [hinner,real_inner_comm z.val.fst y.fst,real_inner_comm z.val.snd y.snd]
  field_simp [hk.ne',hR.ne']
  ring

private theorem kernelLinear_continuous (R : ℝ) :
    Continuous (kernelLinear (i:=i) (j:=j) (k:=k) R) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun v : P×S=>1-(k⁻¹^2+1+‖v.1‖^2)/R^2+
    (2/(k*R^2))*(k*⟪v.1.fst,v.2.val.fst⟫_ℝ)+(2/R^2)*⟪v.1.snd,v.2.val.snd⟫_ℝ)
  fun_prop

/-- The translated average has a genuine polynomial restriction when
R is larger than the distances between the support of the data and the
sphere. -/
theorem radializedAverage_powerSpace (hk : 0<k) (hα : 0<α) (hα₁ : α≤1)
    {R B : ℝ} (hR : 0<R) (hB : 0<B) (χ : SphereProductCutoff i j k)
    (f : SphereProductHolder χ m α)
    (hs : tsupport (f.val:P→ℝ)⊆Metric.closedBall 0 B)
    (hd : ∀ z : S,∀ y∈Metric.closedBall (0:P) B,‖z.val-y‖≤R) (n : ℕ) :
    restrictLinear χ m α (radializeHolder hk hα₁ χ (compactPolynomialAverage hα hα₁ hR n f.val))∈PS (n+1) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp (sphereProduct_compact hk)
  let G : P→C(S,ℝ) := fun y=>f.val y • (kernelLinear R y)^(n+1)
  have hG : Continuous G := f.val.contDiff.continuous.smul ((kernelLinear_continuous R).pow _)
  have hM (y : P) : G y∈PS (n+1) :=
    smul_mem _ _ (linearMode_pow_mem y.fst y.snd _ _ _ _)
  let C := Metric.closedBall (0:P) B
  have hI : IntegrableOn G C := hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hmem := (PS (n+1)).convex.set_average_mem (PS (n+1)).closed_of_finiteDimensional
    (measure_closedBall_pos (volume:Measure P) 0 hB).ne' measure_closedBall_lt_top.ne
    (Eventually.of_forall hM) hI
  let : IsFiniteMeasure ((volume:Measure P).restrict C) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hmem' := smul_mem (PS (n+1)) (((volume:Measure P).restrict C).real univ) hmem
  rw [measure_smul_average] at hmem'
  let c := (compactPolynomialRawMeasure (E:=P) R n univ).toReal⁻¹
  have hpoly := smul_mem (PS (n+1)) c hmem'
  have he : restrictLinear χ m α (radializeHolder hk hα₁ χ (compactPolynomialAverage hα hα₁ hR n f.val)) =
      c • (∫ y in C,G y) := by
    ext z
    change (radializeHolder hk hα₁ χ (compactPolynomialAverage hα hα₁ hR n f.val)).val z.val =
      c*(∫ y in C,G y) z
    rw [radializeHolder_apply,χ.one z.property,one_mul,sphereRadialProjection_fixed hk z.property,
      compactPolynomialAverage_apply,compactPolynomialProbability_integral]
    change c*(∫ t : P,(compactPolynomialKernel R n t:ℝ)*f.val (z.val-t))=_
    rw [show (∫ y in C,G y) z=∫ y in C,G y z from
      ((ContinuousMap.evalCLM ℝ z).integral_comp_comm hI).symm]
    congr 1
    let : (volume : Measure P).IsNegInvariant := ⟨(LinearIsometryEquiv.neg ℝ : P≃ₗᵢ[ℝ]P).measurePreserving.map_eq⟩
    have hswap := convolution_lsmul_swap (f:=fun t : P=>(compactPolynomialKernel R n t:ℝ))
      (g:=(f.val:P→ℝ)) (μ:=(volume:Measure P)) (x:=z.val)
    change (∫ t : P,(compactPolynomialKernel R n t:ℝ)*f.val (z.val-t)) =
      ∫ y : P,(compactPolynomialKernel R n (z.val-y):ℝ)*f.val y at hswap
    rw [hswap,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=C)
      (fun y hy=>show (compactPolynomialKernel R n (z.val-y):ℝ)*f.val y=0 by
        have hn : y∉tsupport (f.val:P→ℝ) := fun h=>hy (hs h)
        have hf : f.val y=0 := notMem_support.mp (fun h=>hn (subset_closure h))
        rw [hf,mul_zero])]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    change (compactPolynomialKernel R n (z.val-y):ℝ)*f.val y =
      f.val y*(kernelLinear R y z)^(n+1)
    rw [compactPolynomialKernel_of_le hR n (hd z y hy),kernelLinear_apply hk hR]
    ring
  rw [he]
  exact hpoly

/-- Every actual sphere Hölder function has a sequence of polynomial
restrictions with a common big Hölder bound and pointwise convergence. -/
theorem exists_boundedPowerApproximation (hk : 0<k) (hα : 0<α) (hα₁ : α≤1)
    (χ : SphereProductCutoff i j k) (f : SphereProductHolder χ m α) :
    ∃ (v : ℕ→SphereProductHolder χ m α) (D : ℝ),0≤D ∧
      (∀ n,restrictLinear χ m α (v n)∈PS (n+1)) ∧
      (∀ n,‖v n‖≤D) ∧ (∀ z : S,Tendsto (fun n=>(v n).val z.val) atTop (𝓝 (f.val z.val))) := by
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (hasCompactSupport_val f).isBounded
  obtain ⟨A,hA⟩ := isBounded_iff_forall_norm_le.mp (sphereProduct_compact (i:=i) (j:=j) hk).isBounded
  let b := max 1 B
  have hb : 0<b := zero_lt_one.trans_le (le_max_left _ _)
  let R := 1+b+max A 0
  have hR : 0<R := by dsimp [R]; positivity
  have hs : tsupport (f.val:P→ℝ)⊆Metric.closedBall 0 b := by
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    exact (hB y hy).trans (le_max_right _ _)
  have hd : ∀ z : S,∀ y∈Metric.closedBall (0:P) b,‖z.val-y‖≤R := by
    intro z y hy
    rw [mem_closedBall,dist_zero_right] at hy
    have h := hA z.val z.property
    exact (norm_sub_le _ _).trans (by dsimp [R]; linarith [le_max_left A 0])
  let v (n : ℕ) := radializeHolder hk hα₁ χ (compactPolynomialAverage hα hα₁ hR n f.val)
  let T := radialCutoffCLM (m:=m) hα₁ k χ.smooth χ.compact χ.nonzero
  refine ⟨v,2*‖T‖*‖f‖,by positivity,?_,?_,?_⟩
  · exact fun n=>radializedAverage_powerSpace hk hα hα₁ hR hb χ f hs hd n
  · intro n
    change ‖T (compactPolynomialAverage hα hα₁ hR n f.val)‖≤_
    calc
      _ ≤ ‖T‖*‖compactPolynomialAverage hα hα₁ hR n f.val‖ := T.le_opNorm _
      _ ≤ ‖T‖*(2*‖f.val‖) := mul_le_mul_of_nonneg_left (compactPolynomialAverage_norm hα hα₁ hR n f.val) (norm_nonneg _)
      _ = _ := by change ‖T‖*(2*‖f.val‖)=2*‖T‖*‖f.val‖; ring
  · intro z
    have he (n : ℕ) : (v n).val z.val=compactPolynomialAverage hα hα₁ hR n f.val z.val := by
      rw [show (v n).val z.val=_ from radializeHolder_apply hk hα₁ χ _ _,
        χ.one z.property,one_mul,sphereRadialProjection_fixed hk z.property]
    simpa only [he] using compactPolynomialAverage_tendsto hα hα₁ hR f.val z.val

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
