/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.GrossWittenWeights

/-! # The strong-phase equilibrium on a circle arc

Push forward the weighted genuine circle Haar law by the half-angle
map. The product identity for conjugate poles reduces its logarithmic
potential to a one-dimensional semicircular-coordinate potential.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open TruthMines.Core.LinearAlgebra

theorem unitCoord_sq_sum (u : UN 1) :
    (un1Entry u).re^2+(un1Entry u).im^2=1 := by
  have h := Complex.sq_norm (un1Entry u)
  rw [un1Entry_norm,one_pow,Complex.normSq_apply] at h
  nlinarith

theorem finite_realCoordinate_fiber (x : ℝ) :
    {v : UN 1 | (un1Entry v).re=x}.Finite := by
  let a : ℂ := ⟨x,Real.sqrt (1-x^2)⟩
  let b : ℂ := ⟨x,-Real.sqrt (1-x^2)⟩
  have hf : (un1Entry ⁻¹' {a,b}).Finite :=
    Set.Finite.preimage un1Entry_injective.injOn (finite_insert.mpr (finite_singleton b))
  apply hf.subset
  intro v hv
  have hs := unitCoord_sq_sum v
  change (un1Entry v).re=x at hv
  rw [hv] at hs
  have hn : 0≤1-x^2 := by nlinarith [sq_nonneg (un1Entry v).im]
  have hsq := Real.sq_sqrt hn
  have he : (un1Entry v).im=Real.sqrt (1-x^2) ∨
      (un1Entry v).im= -Real.sqrt (1-x^2) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linarith
  rcases he with he|he
  · exact mem_insert_iff.mpr (Or.inl (Complex.ext hv he))
  · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (Complex.ext hv he)))

theorem ae_realCoordinate_ne (μ : Measure (UN 1)) [NullSingletonClass μ] (x : ℝ) :
    ∀ᵐ v ∂μ, (un1Entry v).re≠x := by
  rw [ae_iff]
  simpa only [not_not] using (finite_realCoordinate_fiber x).measure_zero μ

/-- Product of distances to conjugate points on the actual unit circle. -/
theorem norm_sub_mul_norm_sub_star {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ‖z-w‖*‖z-star w‖=2*|z.re-w.re| := by
  have h1 : z*star z=1 := by rw [complex_mul_star_eq_norm_sq,hz]; norm_num
  have h2 : w*star w=1 := by rw [complex_mul_star_eq_norm_sq,hw]; norm_num
  have hre (a : ℂ) : a+star a=(2:ℂ)*(a.re:ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re]; ring
    · simp [Complex.mul_im]
  have he : (z-w)*(z-star w) = (2:ℂ)*((z.re-w.re:ℝ):ℂ)*z := by
    calc _ = z^2-(w+star w)*z+w*star w := by ring
      _ = (z+star z-(w+star w))*z := by
        rw [h2]
        linear_combination -h1
      _ = _ := by rw [hre,hre]; push_cast; ring
  rw [← norm_mul,he,norm_mul,norm_mul,hz,mul_one,Complex.norm_real]
  norm_num

def semicirclePole (x : ℝ) : ℂ :=
  (x:ℂ)+(Real.sqrt (1-x^2):ℂ)*Complex.I

theorem semicirclePole_re (x : ℝ) : (semicirclePole x).re=x := by
  simp [semicirclePole,Complex.mul_re]

theorem semicirclePole_norm {x : ℝ} (hx : |x|≤1) : ‖semicirclePole x‖=1 := by
  have h := abs_le.mp hx
  have hn : 0≤1-x^2 := by nlinarith
  have hs := Real.sq_sqrt hn
  have he := Complex.sq_norm (semicirclePole x)
  simp only [semicirclePole,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero] at he
  unfold semicirclePole
  nlinarith [norm_nonneg ((x:ℂ)+(Real.sqrt (1-x^2):ℂ)*Complex.I)]

def semicircleUnit (x : ℝ) (hx : |x|≤1) : UN 1 := un1Scalar (semicirclePole_norm hx)

theorem semicircleUnit_re (x : ℝ) (hx : |x|≤1) :
    (un1Entry (semicircleUnit x hx)).re=x := by
  rw [semicircleUnit,un1Entry_scalar,semicirclePole_re]

def unitConjugate (u : UN 1) : UN 1 :=
  un1Scalar (show ‖star (un1Entry u)‖=1 by simp [un1Entry_norm])

theorem unitConjugate_entry (u : UN 1) :
    un1Entry (unitConjugate u)=star (un1Entry u) := un1Entry_scalar _

theorem unitConjugate_re (u : UN 1) :
    (un1Entry (unitConjugate u)).re=(un1Entry u).re := by
  rw [unitConjugate_entry,Complex.star_def,Complex.conj_re]

def unitNegative : UN 1 := un1Scalar (show ‖(-1:ℂ)‖=1 by simp)

theorem unitNegative_entry (v : UN 1) :
    un1Entry (unitNegative*v)= -un1Entry v := by
  rw [un1Entry_mul,unitNegative,un1Entry_scalar,neg_one_mul]

theorem semicircleWeight_negative (v : UN 1) :
    semicircleWeight (unitNegative*v)=semicircleWeight v := by
  rw [semicircleWeight_eq,semicircleWeight_eq,unitNegative_entry,Complex.neg_im,neg_sq]

theorem integral_semicircle_negative (f : UN 1 → ℝ) :
    (∫ v, f (unitNegative*v) ∂semicircleHaar)=∫ v, f v ∂semicircleHaar := by
  unfold semicircleHaar
  simp_rw [integral_circleWeightedHaar continuous_semicircleWeight.measurable semicircleWeight_nonneg]
  have h := integral_mul_left_eq_self (μ:=unHaar 1) (fun v => semicircleWeight v*f v) unitNegative
  simp_rw [semicircleWeight_negative] at h
  exact h

def arcComplex (x : ℝ) : ℂ :=
  ((Real.sqrt (1-x^2):ℂ)+(x:ℂ)*Complex.I)^2

private theorem arcRoot_norm {x : ℝ} (hx : |x|≤1) :
    ‖(Real.sqrt (1-x^2):ℂ)+(x:ℂ)*Complex.I‖=1 := by
  have h := abs_le.mp hx
  have hn : 0≤1-x^2 := by nlinarith
  have hs := Real.sq_sqrt hn
  have he := Complex.sq_norm ((Real.sqrt (1-x^2):ℂ)+(x:ℂ)*Complex.I)
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,sub_zero,zero_add,add_zero] at he
  nlinarith [norm_nonneg ((Real.sqrt (1-x^2):ℂ)+(x:ℂ)*Complex.I)]

theorem arcComplex_norm {x : ℝ} (hx : |x|≤1) : ‖arcComplex x‖=1 := by
  rw [arcComplex,norm_pow,arcRoot_norm hx,one_pow]

theorem arcComplex_re {x : ℝ} (hx : |x|≤1) : (arcComplex x).re=1-2*x^2 := by
  have h := abs_le.mp hx
  have hn : 0≤1-x^2 := by nlinarith
  have hs := Real.sq_sqrt hn
  rw [arcComplex,pow_two,Complex.mul_re]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,sub_zero,zero_add,add_zero]
  nlinarith

theorem arcComplex_neg (x : ℝ) : arcComplex (-x)=star (arcComplex x) := by
  rw [arcComplex,arcComplex,star_pow,star_add,star_mul,neg_sq]
  simp [Complex.conj_I,mul_comm]

theorem continuous_arcComplex : Continuous arcComplex := by
  unfold arcComplex
  fun_prop

theorem abs_scaled_real_le {R : ℝ} (hR : 0≤R) (hR1 : R≤1) (v : UN 1) :
    |R*(un1Entry v).re|≤1 := by
  rw [abs_mul,abs_of_nonneg hR]
  have hb := Complex.abs_re_le_norm (un1Entry v)
  rw [un1Entry_norm] at hb
  calc _ ≤ R*1 := mul_le_mul_of_nonneg_left hb hR
    _ ≤ 1 := by simpa

/-- Actual half-angle map of the weighted circle to the support arc. -/
def arcMap (R : ℝ) (hR : 0≤R) (hR1 : R≤1) (v : UN 1) : UN 1 :=
  un1Scalar (arcComplex_norm (abs_scaled_real_le hR hR1 v))

theorem arcMap_entry (R : ℝ) (hR : 0≤R) (hR1 : R≤1) (v : UN 1) :
    un1Entry (arcMap R hR hR1 v)=arcComplex (R*(un1Entry v).re) := un1Entry_scalar _

theorem arcMap_re (R : ℝ) (hR : 0≤R) (hR1 : R≤1) (v : UN 1) :
    (un1Entry (arcMap R hR hR1 v)).re=1-2*(R*(un1Entry v).re)^2 := by
  rw [arcMap_entry,arcComplex_re (abs_scaled_real_le hR hR1 v)]

theorem continuous_arcMap (R : ℝ) (hR : 0≤R) (hR1 : R≤1) :
    Continuous (arcMap R hR hR1) := by
  unfold arcMap un1Scalar
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have he : i=j := Subsingleton.elim _ _
  simp only [he,Matrix.diagonal_apply_eq]
  exact continuous_arcComplex.comp (continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry))

theorem arcMap_negative (R : ℝ) (hR : 0≤R) (hR1 : R≤1) (v : UN 1) :
    arcMap R hR hR1 (unitNegative*v)=unitConjugate (arcMap R hR hR1 v) := by
  apply un1Entry_injective
  rw [arcMap_entry,unitConjugate_entry,arcMap_entry,unitNegative_entry,Complex.neg_re,
    mul_neg,arcComplex_neg]

/-- Strong-phase equilibrium probability: push forward the actual
semicircle weight by the half-angle map. -/
def arcEquilibrium (R : ℝ) (hR : 0≤R) (hR1 : R≤1) : Measure (UN 1) :=
  semicircleHaar.map (arcMap R hR hR1)

instance instArcEquilibriumProbability (R : ℝ) (hR : 0≤R) (hR1 : R≤1) :
    IsProbabilityMeasure (arcEquilibrium R hR hR1) := by
  constructor
  rw [arcEquilibrium,Measure.map_apply (continuous_arcMap R hR hR1).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

theorem arcEquilibrium_nullSingleton {R : ℝ} (hR : 0<R) (hR1 : R≤1) :
    NullSingletonClass (arcEquilibrium R hR.le hR1) := by
  constructor
  intro u
  rw [arcEquilibrium,Measure.map_apply (continuous_arcMap R hR.le hR1).measurable
    (measurableSet_singleton _)]
  let c := Real.sqrt ((1-(un1Entry u).re)/(2*R^2))
  have hf : ({v : UN 1 | (un1Entry v).re=c} ∪ {v : UN 1 | (un1Entry v).re= -c}).Finite :=
    (finite_realCoordinate_fiber c).union (finite_realCoordinate_fiber (-c))
  apply measure_mono_null _ (hf.measure_zero semicircleHaar)
  intro v hv
  have he : arcMap R hR.le hR1 v=u := mem_singleton_iff.mp hv
  have hh := congrArg (Complex.re ∘ un1Entry) he
  change (un1Entry (arcMap R hR.le hR1 v)).re=(un1Entry u).re at hh
  rw [arcMap_re] at hh
  have hn : 0≤(1-(un1Entry u).re)/(2*R^2) := by
    apply div_nonneg _ (by positivity)
    have hq := le_abs_self (un1Entry u).re |>.trans (Complex.abs_re_le_norm _)
    rw [un1Entry_norm] at hq
    linarith
  have hsq : c^2=(1-(un1Entry u).re)/(2*R^2) := Real.sq_sqrt hn
  have hh' : (un1Entry v).re^2=c^2 := by
    rw [hsq,eq_div_iff (by positivity : 2*R^2≠0)]
    nlinarith
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hh'

theorem arcEquilibrium_integral (R : ℝ) (hR : 0≤R) (hR1 : R≤1) {f : UN 1 → ℝ}
    (hf : Measurable f) :
    (∫ u, f u ∂arcEquilibrium R hR hR1)=∫ v, f (arcMap R hR hR1 v) ∂semicircleHaar := by
  exact integral_map (continuous_arcMap R hR hR1).measurable.aemeasurable hf.aestronglyMeasurable

theorem arcEquilibrium_firstMoment (R : ℝ) (hR : 0≤R) (hR1 : R≤1) :
    realCircleMoment (arcEquilibrium R hR hR1) 1=1-R^2/2 := by
  unfold realCircleMoment
  simp only [pow_one]
  rw [arcEquilibrium_integral R hR hR1 (f:=fun v => (un1Entry v).re)
    (Complex.continuous_re.comp continuous_un1Entry).measurable]
  simp_rw [arcMap_re,mul_pow]
  have hi : Integrable (fun v : UN 1 => (un1Entry v).re^2) semicircleHaar :=
    ((Complex.continuous_re.comp continuous_un1Entry).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [← mul_assoc]
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,semicircle_secondMoment]
  simp
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
