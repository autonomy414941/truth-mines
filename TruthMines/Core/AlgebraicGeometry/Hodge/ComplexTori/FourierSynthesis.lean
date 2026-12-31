module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.FourierAnalysis
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.HodgeDecomposition
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-!
# Smooth synthesis on a lattice quotient

A rapidly decreasing family has an absolutely convergent Fourier series
with all derivatives, which is lattice-periodic and descends to the native
smooth form. Both orders of composition with Fourier analysis are proved.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

namespace ExponentialSeries

open scoped ENat ContDiff

noncomputable section
universe u v
variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
variable [IsScalarTower ℝ ℂ F]

/-- A vector-valued exponential term on the covering space. -/
@[expose]
public def term (l : E →L[ℝ] ℂ) (a : F) (x : E) : F :=
  Complex.exp (l x) • a

/-- The coefficient of the real derivative of an exponential mode. -/
@[expose]
public def derivativeCoefficient (l : E →L[ℝ] ℂ) (a : F) : E →L[ℝ] F :=
  l.smulRight a

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem norm_term (l : E →L[ℝ] ℂ) (a : F) (x : E) (hx : (l x).re = 0) :
    ‖term l a x‖ = ‖a‖ := by
  simp only [term, norm_smul, Complex.norm_exp, hx, Real.exp_zero, one_mul]

theorem norm_derivativeCoefficient (l : E →L[ℝ] ℂ) (a : F) :
    ‖derivativeCoefficient l a‖ ≤ ‖l‖ * ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [derivativeCoefficient, ContinuousLinearMap.smulRight_apply, norm_smul]
  calc
    _ ≤ (‖l‖ * ‖v‖) * ‖a‖ := mul_le_mul_of_nonneg_right (l.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

theorem hasFDerivAt_term (l : E →L[ℝ] ℂ) (a : F) (x : E) :
    HasFDerivAt (term l a) (term l (derivativeCoefficient l a) x) x := by
  have h : HasFDerivAt (term l a) (((Complex.exp (l x)) • l).smulRight a) x :=
    (l.hasFDerivAt.cexp.smul_const a)
  convert h using 1
  ext v
  simp only [term, derivativeCoefficient, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_smul, smul_eq_mul]

variable [CompleteSpace F]

/-- An absolutely summable family remains summable after multiplication by unit phases. -/
public theorem summable_modes (l : ι → E →L[ℝ] ℂ) (a : ι → F)
    (hre : ∀ i x, (l i x).re = 0) (h0 : Summable (fun i => ‖a i‖)) (x : E) :
    Summable (fun i => term (l i) (a i) x) := by
  apply Summable.of_norm
  have hEq : (fun i => ‖term (l i) (a i) x‖) = fun i => ‖a i‖ :=
    funext fun i => norm_term _ _ _ (hre i x)
  rwa [hEq]

omit [CompleteSpace F] in
theorem weighted_derivative_summable (l : ι → E →L[ℝ] ℂ) (a : ι → F)
    (n : ℕ) (h : Summable fun i => ‖l i‖ ^ (n+1) * ‖a i‖) :
    Summable fun i => ‖l i‖ ^ n * ‖derivativeCoefficient (l i) (a i)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ h
  intro i
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_derivativeCoefficient (l i) (a i)) (by positivity)

theorem continuous_series (l : ι → E →L[ℝ] ℂ) (a : ι → F)
    (hre : ∀ i x, (l i x).re = 0) (h0 : Summable (fun i => ‖a i‖)) :
    Continuous (fun x => ∑' i, term (l i) (a i) x) := by
  refine continuous_tsum (fun i => ?_) h0 (fun i x => (norm_term _ _ _ (hre i x)).le)
  exact (Complex.continuous_exp.comp (l i).continuous).smul continuous_const

theorem summable_derivative_modes (l : ι → E →L[ℝ] ℂ) (a : ι → F)
    (hre : ∀ i x, (l i x).re = 0)
    (h1 : Summable (fun i => ‖l i‖ * ‖a i‖)) (x : E) :
    Summable (fun i => term (l i) (derivativeCoefficient (l i) (a i)) x) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h1
  intro i
  rw [norm_term _ _ _ (hre i x)]
  exact norm_derivativeCoefficient (l i) (a i)

theorem hasFDerivAt_series (l : ι → E →L[ℝ] ℂ) (a : ι → F)
    (hre : ∀ i x, (l i x).re = 0)
    (h0 : Summable (fun i => ‖a i‖))
    (h1 : Summable (fun i => ‖l i‖ * ‖a i‖)) (x : E) :
    HasFDerivAt (fun y => ∑' i, term (l i) (a i) y)
      (∑' i, term (l i) (derivativeCoefficient (l i) (a i)) x) x := by
  exact hasFDerivAt_tsum (x₀ := (0 : E))
    (f := fun i => term (l i) (a i))
    (f' := fun i => term (l i) (derivativeCoefficient (l i) (a i))) h1
    (fun i y => hasFDerivAt_term (l i) (a i) y) (fun i y => by
      rw [norm_term _ _ _ (hre i y)]
      exact norm_derivativeCoefficient (l i) (a i))
    (summable_modes l a hre h0 0) x

-- Uniformity over the Banach codomain is needed for induction: E →L[ℝ] G stays in Type u.
theorem smooth_series_nat (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
      [IsScalarTower ℝ ℂ G] [CompleteSpace G]
      (l : ι → E →L[ℝ] ℂ) (a : ι → G),
      (∀ i x, (l i x).re = 0) →
      (∀ k : ℕ, k ≤ n → Summable fun i => ‖l i‖ ^ k * ‖a i‖) →
      ContDiff ℝ n (fun x => ∑' i, term (l i) (a i) x) := by
  induction n with
  | zero =>
      intro G _ _ _ _ _ l a hre h
      apply contDiff_zero.2
      exact continuous_series l a hre (by simpa only [pow_zero, one_mul] using h 0 le_rfl)
  | succ n hn =>
      intro G _ _ _ _ _ l a hre h
      have h0 : Summable (fun i => ‖a i‖) := by
        simpa only [pow_zero, one_mul] using h 0 (Nat.zero_le _)
      have h1 : Summable (fun i => ‖l i‖ * ‖a i‖) := by
        simpa only [pow_one] using h 1 (Nat.succ_le_succ (Nat.zero_le n))
      rw [Nat.cast_succ]
      refine contDiff_succ_iff_hasFDerivAt.2 ⟨
        (fun x => ∑' i, term (l i) (derivativeCoefficient (l i) (a i)) x), ?_, ?_⟩
      · apply hn l (fun i => derivativeCoefficient (l i) (a i)) hre
        intro k hk
        exact weighted_derivative_summable l a k (h (k+1) (Nat.succ_le_succ hk))
      · exact hasFDerivAt_series l a hre h0 h1

theorem smooth_series (l : ι → E →L[ℝ] ℂ) (a : ι → F)
    (hre : ∀ i x, (l i x).re = 0)
    (h : ∀ n : ℕ, Summable fun i => ‖l i‖ ^ n * ‖a i‖) :
    ContDiff ℝ ∞ (fun x => ∑' i, term (l i) (a i) x) :=
  contDiff_infty.2 (fun n => smooth_series_nat n l a hre (fun k _ => h k))

-- Both the bounded contraction (r=0) and the differential symbol (r=1)
-- preserve the class of rapidly summable coefficient sequences.
omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem periodic_series (l : ι → E →L[ℝ] ℂ) (a : ι → F) (v : E)
    (hv : ∀ i, Complex.exp (l i v) = 1) :
    ∀ x : E, (∑' i, term (l i) (a i) (x + v)) = ∑' i, term (l i) (a i) x := by
  intro x
  apply tsum_congr
  intro i
  simp only [term, map_add, Complex.exp_add, hv i, mul_one]

-- The factor exp(l_i(x)) is only moved through the specific alternator after evaluating slots.
/-- Apply a bounded linear map to the derivative of the exponential series, term by term. -/
public theorem map_fderiv_series (l : ι → E →L[ℝ] ℂ) (a : ι → F)
    (hre : ∀ i x, (l i x).re = 0)
    (h0 : Summable (fun i => ‖a i‖))
    (h1 : Summable (fun i => ‖l i‖ * ‖a i‖))
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : (E →L[ℝ] F) →L[ℝ] G) (x : E) :
    T (fderiv ℝ (fun y => ∑' i, term (l i) (a i) y) x) =
      ∑' i, T (term (l i) (derivativeCoefficient (l i) (a i)) x) := by
  rw [(hasFDerivAt_series l a hre h0 h1 x).fderiv,
    T.map_tsum (summable_derivative_modes l a hre h1 x)]

end
end ExponentialSeries

namespace TorusFourierSynthesis

open TruthMines.Core.AlgebraicGeometry.Hodge TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TorusDirectional TorusFourierCoordinates TorusFourierCoefficients
open TorusFourierWeights ExponentialSeries UnitAddTorus
open scoped ContDiff BigOperators

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Module.Basis ι ℤ L)

def coordinateCLM (i : ι) : E →L[ℝ] ℝ :=
  ((b.ofZLatticeBasis ℝ L).coord i).toContinuousLinearMap

theorem coordinateCLM_apply (i : ι) (x : E) :
    coordinateCLM L b i x = (b.ofZLatticeBasis ℝ L).equivFun x i := rfl

/-- Real frequency coordinates, including nonintegral characters on the cover. -/
public def realModeReal (r : ι → ℝ) : E →L[ℝ] ℝ :=
  ∑ i, r i • coordinateCLM L b i

public theorem realModeReal_apply (r : ι → ℝ) (x : E) :
    realModeReal L b r x = ∑ i, r i * (b.ofZLatticeBasis ℝ L).coord i x := by
  simp [realModeReal, coordinateCLM, smul_eq_mul]

/-- The real frequency coordinate covector of an integral character. -/
public def modeReal (m : ι → ℤ) : E →L[ℝ] ℝ :=
  realModeReal L b (fun i => (m i : ℝ))

/-- The real frequency coordinate pairing. -/
public theorem modeReal_apply (m : ι → ℤ) (x : E) :
    modeReal L b m x = ∑ i, (m i : ℝ) * (b.ofZLatticeBasis ℝ L).equivFun x i := by
  simpa only [modeReal, Module.Basis.equivFun_apply, Module.Basis.coord_apply] using
    realModeReal_apply L b (fun i => (m i : ℝ)) x

def prefactor : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- The logarithmic derivative of a real-phase unitary character. -/
public def realModeLinear (r : ι → ℝ) : E →L[ℝ] ℂ :=
  prefactor • (Complex.ofRealCLM.comp (realModeReal L b r))

theorem realModeLinear_apply (r : ι → ℝ) (x : E) :
    realModeLinear L b r x = prefactor * ((realModeReal L b r x : ℝ) : ℂ) := by
  simp [realModeLinear, smul_eq_mul]

public theorem realModeLinear_re (r : ι → ℝ) (x : E) : (realModeLinear L b r x).re = 0 := by
  simp [realModeLinear_apply, prefactor, Complex.mul_re, Complex.mul_im]

public theorem realModeLinear_im (r : ι → ℝ) (x : E) :
    (realModeLinear L b r x).im = 2 * Real.pi * realModeReal L b r x := by
  simp [realModeLinear_apply, prefactor, Complex.mul_re, Complex.mul_im, mul_comm]

public theorem realModeLinear_exp (r : ι → ℝ) (x : E) :
    Complex.exp (realModeLinear L b r x) =
      (Circle.exp (2 * Real.pi * realModeReal L b r x) : ℂ) := by
  rw [Circle.coe_exp, realModeLinear_apply]
  congr 1
  push_cast
  unfold prefactor
  ring

/-- The frequency covector of the integral exponential character. -/
public def modeLinear (m : ι → ℤ) : E →L[ℝ] ℂ :=
  realModeLinear L b (fun i => (m i : ℝ))

/-- The real-linear logarithmic derivative of the character. -/
theorem modeLinear_apply (m : ι → ℤ) (x : E) :
    modeLinear L b m x = prefactor * ((modeReal L b m x : ℝ) : ℂ) :=
  realModeLinear_apply L b _ x

theorem modeLinear_eq_weight (m : ι → ℤ) (x : E) :
    modeLinear L b m x = modeWeight L b m x := by
  rw [modeLinear_apply, modeReal_apply, Complex.ofReal_sum, Finset.mul_sum, modeWeight]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.ofReal_mul, prefactor]
  ring

/-- The logarithmic derivative of the character is purely imaginary. -/
public theorem modeLinear_re (m : ι → ℤ) (x : E) : (modeLinear L b m x).re = 0 := by
  simp [modeLinear_apply, prefactor, Complex.mul_re, Complex.mul_im]

/-- Imaginary part of the frequency covector. -/
public theorem modeLinear_im (m : ι → ℤ) (x : E) :
    (modeLinear L b m x).im = 2 * Real.pi * modeReal L b m x := by
  simp [modeLinear_apply, prefactor, Complex.mul_re, Complex.mul_im, mul_comm]

/-- The zero-frequency character is constant. -/
public theorem modeLinear_zero : modeLinear L b (0 : ι → ℤ) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [modeLinear_apply, modeReal_apply, Pi.zero_apply, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, Complex.ofReal_zero, mul_zero, _root_.zero_apply]

def coordNormSum : ℝ := ∑ i : ι, ‖coordinateCLM L b i‖

theorem modeReal_norm_le (m : ι → ℤ) :
    ‖modeReal L b m‖ ≤ coordNormSum L b * freqHeight m := by
  calc
    ‖modeReal L b m‖ ≤ ∑ i, ‖(m i : ℝ) • coordinateCLM L b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖coordinateCLM L b i‖ * freqHeight m := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hi : ((m i).natAbs : ℝ) ≤ (freqSize m : ℝ) :=
        Nat.cast_le.mpr (coordinate_le_size m i)
      rw [Int.cast_natCast]
      unfold freqHeight
      linarith
    _ = coordNormSum L b * freqHeight m := by rw [coordNormSum, Finset.sum_mul]

/-- A frequency-independent operator-norm constant for the phases. -/
public def phaseBound : ℝ :=
  ‖prefactor‖ * ‖Complex.ofRealCLM‖ * coordNormSum L b

/-- The operator-norm bound is nonnegative. -/
public theorem phaseBound_nonneg : 0 ≤ phaseBound L b := by
  unfold phaseBound coordNormSum
  positivity

/-- The frequency covector grows at most linearly in the frequency height. -/
public theorem modeLinear_norm_le (m : ι → ℤ) :
    ‖modeLinear L b m‖ ≤ phaseBound L b * freqHeight m := by
  rw [modeLinear, realModeLinear, norm_smul]
  calc
    _ ≤ ‖prefactor‖ * (‖Complex.ofRealCLM‖ * ‖modeReal L b m‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖prefactor‖ * (‖Complex.ofRealCLM‖ * (coordNormSum L b * freqHeight m)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (modeReal_norm_le L b m) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by unfold phaseBound; ring

/-- The rapidly decreasing amplitudes absorb every polynomial power of the phase. -/
public theorem weighted_phase_summable {F : Type*} [NormedAddCommGroup F] {a : (ι → ℤ) → F}
    (ha : RapidDecay a) (n : ℕ) :
    Summable (fun m => ‖modeLinear L b m‖ ^ n * ‖a m‖) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((rapidDecay_weighted_norm_summable ha n).mul_left ((phaseBound L b)^n))
  intro m
  calc
    _ ≤ (phaseBound L b * freqHeight m)^n * ‖a m‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (modeLinear_norm_le L b m) n)
        (norm_nonneg _)
    _ = _ := by rw [mul_pow, mul_assoc]

theorem character_cover_modeLinear (m : ι → ℤ) (x : E) :
    mFourier m (fourierCoordinateEquiv L b (proj L x)) = Complex.exp (modeLinear L b m x) := by
  simpa only [torusShift, one_smul, modeLinear_eq_weight] using character_shift_exp L b m x 1

theorem exp_modeLinear_lattice (m : ι → ℤ) (v : E) (hv : v ∈ L) :
    Complex.exp (modeLinear L b m v) = 1 := by
  have hz : proj L v = 0 := by
    change (QuotientAddGroup.mk' L.toAddSubgroup) v = 0
    rw [← map_zero (QuotientAddGroup.mk' L.toAddSubgroup)]
    apply QuotientAddGroup.eq_iff_sub_mem.2
    simpa using hv
  rw [← character_cover_modeLinear, hz, map_zero]
  simpa only [shift_zero, zero_smul, Complex.exp_zero] using character_shift_exp L b m v 0

/-- Descend the smooth Fourier synthesis to an actual smooth form on the quotient. -/
public def synthesize {k : ℕ} (a : (ι → ℤ) → Alt k E) (ha : RapidDecay a) : TorusSmoothForm L k :=
  TorusSmoothForm.ofPeriodic (fun x => ∑' m, term (modeLinear L b m) (a m) x)
    (smooth_series (modeLinear L b) a (modeLinear_re L b) (weighted_phase_summable L b ha))
    (fun v hv => periodic_series (modeLinear L b) a v (fun m => exp_modeLinear_lattice L b m v hv))

/-- The pullback of the synthesized form is its exponential series. -/
public theorem lift_synthesize {k : ℕ} (a : (ι → ℤ) → Alt k E) (ha : RapidDecay a) :
    (synthesize L b a ha).lift = fun x => ∑' m, term (modeLinear L b m) (a m) x :=
  TorusSmoothForm.lift_ofPeriodic _ _ _

/-- The alternating-covector-valued coefficient of a native smooth form. -/
@[expose]
public def smoothCoverCoeff {k : ℕ} (a : TorusSmoothForm L k) :
    SmoothFunction L (F := Alt k E) where
  toFun := a.coeff
  smooth := by
    have h : cover L a.coeff = a.lift := by
      funext x
      rw [TorusSmoothForm.lift_apply]
      rfl
    rw [h]
    exact a.lift_contDiff

/-- Synthesis from the Fourier coefficients recovers the original smooth form. -/
public theorem synthesize_fourier_coeff {k : ℕ} (a : TorusSmoothForm L k) :
    synthesize L b (torusCoeff L b (smoothCoverCoeff L a).toFun)
      (rapidDecay_torusCoeff L b (smoothCoverCoeff L a)) = a := by
  apply TorusSmoothForm.ext_of_lift
  rw [lift_synthesize]
  funext x
  have h := torus_fourier_inversion L b (smoothCoverCoeff L a) (proj L x)
  simp_rw [character_cover_modeLinear] at h
  have hproj : proj L x = (QuotientAddGroup.mk (s := L.toAddSubgroup) x) := rfl
  simpa only [term, smoothCoverCoeff, TorusSmoothForm.lift_apply, hproj] using h

end
end TorusFourierSynthesis

namespace TorusFourierSynthesis

open TruthMines.Core.AlgebraicGeometry.Hodge TorusFourierCoordinates TorusDirectional
open TorusFourierCoefficients TorusFourierWeights
open ExponentialSeries UnitAddTorus MeasureTheory
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open scoped ContDiff

noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] {k : ℕ}
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Module.Basis ι ℤ L)

/-- The normalized Fourier coefficient of a genuine smooth torus form. -/
@[expose]
public def formCoeff (a : TorusSmoothForm L k) (m : ι → ℤ) : Alt k E :=
  torusCoeff L b (smoothCoverCoeff L a).toFun m

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Analysis recovers the coefficients of a smooth Fourier synthesis. -/
public theorem coeff_synthesize (a : (ι → ℤ) → Alt k E) (ha : RapidDecay a) (m : ι → ℤ) :
    formCoeff L b (synthesize L b a ha) m = a m := by
  change mFourierCoeff (fun q => (smoothCoverCoeff L (synthesize L b a ha)).toFun
    ((fourierCoordinateEquiv L b).symm q)) m = _
  trans mFourierCoeff (fun q => ∑' n, mFourier n q • a n) m
  · congr 1
    funext q
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective
      (s := L.toAddSubgroup) ((fourierCoordinateEquiv L b).symm q)
    have hx' : proj L x = (fourierCoordinateEquiv L b).symm q := hx
    rw [← hx]
    have hl : (smoothCoverCoeff L (synthesize L b a ha)).toFun
        (QuotientAddGroup.mk x) = (synthesize L b a ha).lift x := by
      rw [TorusSmoothForm.lift_apply]
      rfl
    rw [hl, lift_synthesize]
    have hq : fourierCoordinateEquiv L b (proj L x) = q :=
      (congrArg (fourierCoordinateEquiv L b) hx').trans (AddEquiv.apply_symm_apply _ _)
    simp only [← hq, character_cover_modeLinear, term]
  · exact fourierCoeff_series a (rapidDecay_norm_summable ha) m

/-- Fourier coefficients inherit the pointwise Hodge weight. -/
public theorem coeff_pure (p : ℕ) (a : TorusSmoothForm L k) (h : a ∈ torusPureForms L p) (m : ι → ℤ) :
    K (formCoeff L b a m) = weight k p • formCoeff L b a m := by
  let f (q : UnitAddTorus ι) : Alt k E :=
    (smoothCoverCoeff L a).toFun ((fourierCoordinateEquiv L b).symm q)
  have hf : Continuous f := (original_continuous L (smoothCoverCoeff L a).toFun
    ((smoothCoverCoeff L a).smooth.of_le (by simp))).comp (continuous_equiv_symm L b)
  rw [← KCLM_apply]
  let P : Alt k E →L[ℂ] Alt k E := (weight k p) • ContinuousLinearMap.id ℂ (Alt k E)
  change KCLM (mFourierCoeff f m) = weight k p • mFourierCoeff f m
  have hP (v : Alt k E) : P v = weight k p • v := by
    simp only [P, _root_.smul_apply, ContinuousLinearMap.id_apply]
  rw [← hP, ← fourierCoeff_map f hf m KCLM, ← fourierCoeff_map f hf m P]
  apply congrArg (fun g : UnitAddTorus ι → Alt k E => mFourierCoeff g m)
  funext q
  simp only [KCLM_apply, hP]
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective
      (s := L.toAddSubgroup) ((fourierCoordinateEquiv L b).symm q)
  dsimp only [f]
  rw [← hx]
  simpa only [smoothCoverCoeff, TorusSmoothForm.lift_apply] using ((mem_torusPureForms_iff L p a).1 h) x

end
end TorusFourierSynthesis

end TruthMines.Core.AlgebraicGeometry.Hodge
