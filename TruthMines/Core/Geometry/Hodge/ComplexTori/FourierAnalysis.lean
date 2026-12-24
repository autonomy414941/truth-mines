module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Atlas
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier analysis of a full lattice quotient

The integer basis is used only for Fourier analysis. The functions are on
the existing quotient and no smoothness assumptions are made on a formal
coefficient array. Each real directional derivative multiplies the
Fourier coefficient by the frequency's directional symbol. Iterating this
identity yields rapid decay; Mathlib's trigonometric system gives inversion.
-/

namespace TruthMines.Core.Geometry.Hodge

noncomputable section

namespace TorusDirectional

open TruthMines.Core.Geometry.Hodge
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (L : Submodule ℤ V) [DiscreteTopology L]

/-- The additive covering map to the native quotient. -/
@[expose]
public def proj : V →+ ComplexTorus L := QuotientAddGroup.mk' L.toAddSubgroup

/-- Pull back a function along the additive quotient map. -/
@[expose]
public def cover (f : ComplexTorus L → F) : V → F := f ∘ proj L

omit [NormedSpace ℝ V] [DiscreteTopology L] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem cover_periodic (f : ComplexTorus L → F) (v : V) (hv : v ∈ L) :
    Function.Periodic (cover L f) v := by
  intro x
  have hz : proj L v = 0 := (QuotientAddGroup.eq_zero_iff v).2 hv
  change f (proj L (x + v)) = f (proj L x)
  rw [map_add, hz, add_zero]

omit [DiscreteTopology L] in
theorem deriv_periodic (f : ComplexTorus L → F) (v : V)
    (hf : ContDiff ℝ 1 (cover L f)) (w : V) (hw : w ∈ L) :
    Function.Periodic (fun x => fderiv ℝ (cover L f) x v) w := by
  let g := cover L f
  intro x
  have heq : g ∘ (fun y => y + w) = g := funext (cover_periodic L f w hw)
  have HD : HasFDerivAt (g ∘ (fun y => y + w)) (fderiv ℝ g (x + w)) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using
      (hf.differentiable one_ne_zero (x + w)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const w)
  rw [heq] at HD
  exact congrArg (fun A : V →L[ℝ] F => A v) HD.fderiv.symm

def directional (f : ComplexTorus L → F) (v : V) (hf : ContDiff ℝ 1 (cover L f))
    (q : ComplexTorus L) : F := by
  refine Quotient.liftOn' q (fun x => fderiv ℝ (cover L f) x v) ?_
  intro x y hxy
  have h : QuotientAddGroup.mk (s := L.toAddSubgroup) y = QuotientAddGroup.mk x :=
    (Quotient.sound' hxy).symm
  have hw : y - x ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 h
  exact (by simpa only [add_comm x (y-x), sub_add_cancel]
    using (deriv_periodic L f v hf (y-x) hw x).symm)

omit [DiscreteTopology L] in
theorem directional_mk (f : ComplexTorus L → F) (v : V)
    (hf : ContDiff ℝ 1 (cover L f)) (x : V) :
    directional L f v hf (QuotientAddGroup.mk x) = fderiv ℝ (cover L f) x v := rfl

omit [DiscreteTopology L] in
theorem directional_continuous (f : ComplexTorus L → F) (v : V)
    (hf : ContDiff ℝ 1 (cover L f)) : Continuous (directional L f v hf) := by
  apply (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.2
  rw [show (directional L f v hf ∘ QuotientAddGroup.mk) = fun x => fderiv ℝ (cover L f) x v from
    funext (directional_mk L f v hf)]
  exact (ContinuousLinearMap.apply ℝ F v).continuous.comp (hf.continuous_fderiv one_ne_zero)

omit [DiscreteTopology L] in
/-- Smoothness on the quotient cover implies continuity on the torus. -/
public theorem original_continuous (f : ComplexTorus L → F)
    (hf : ContDiff ℝ 1 (cover L f)) : Continuous f :=
  (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.2 hf.continuous

omit [DiscreteTopology L] in
theorem hasDerivAt_translate (f : ComplexTorus L → F) (v : V)
    (hf : ContDiff ℝ 1 (cover L f)) (q : ComplexTorus L) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (q + proj L (r • v)))
      (directional L f v hf (q + proj L (t • v))) t := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hw (r : ℝ) :
      QuotientAddGroup.mk x + proj L (r • v) = proj L (x + r • v) := (map_add (proj L) x _).symm
  simp only [hw]
  change HasDerivAt (fun r => f (proj L (x + r • v)))
    (directional L f v hf (QuotientAddGroup.mk (x + t • v))) t
  rw [directional_mk]
  have hline : HasDerivAt (fun r : ℝ => x + r • v) v t := by
    have h : HasDerivAt (fun r : ℝ => r • v) v t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
    have H : HasFDerivAt (fun r : ℝ => x + r • v) (ContinuousLinearMap.toSpanSingleton ℝ v) t :=
      h.hasFDerivAt.const_add x
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using H.hasDerivAt
  have hF := (hf.differentiable one_ne_zero (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline
  simpa only [Function.comp_def, cover] using hF

end TorusDirectional

namespace TorusFourierCoordinates

open TruthMines.Core.Geometry.Hodge

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [Fintype ι]
variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Module.Basis ι ℤ L)

private abbrev unitMk : ℝ →+ UnitAddCircle :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

def coordCover : V →+ UnitAddTorus ι where
  toFun x i := unitMk ((b.ofZLatticeBasis ℝ L).equivFun x i)
  map_zero' := by
    funext i
    simp only [map_zero, Pi.zero_apply]
  map_add' x y := by
    funext i
    simp only [map_add, Pi.add_apply]

theorem coordCover_surjective : Function.Surjective (coordCover L b) := by
  intro y
  choose z hz using fun i : ι =>
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))) (y i)
  let bR := b.ofZLatticeBasis ℝ L
  refine ⟨bR.equivFun.symm z, ?_⟩
  funext i
  change unitMk (bR.equivFun (bR.equivFun.symm z) i) = y i
  rw [LinearEquiv.apply_symm_apply]
  exact hz i

theorem coordCover_ker : (coordCover L b).ker = L.toAddSubgroup := by
  classical
  let bR := b.ofZLatticeBasis ℝ L
  apply AddSubgroup.ext
  intro x
  change coordCover L b x = 0 ↔ x ∈ L
  constructor
  · intro hx
    have hz (i : ι) : ∃ n : ℤ, (n : ℝ) = bR.repr x i := by
      have hi : (bR.repr x i : UnitAddCircle) = 0 := congrFun hx i
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 hi
      exact ⟨n, by simpa only [zsmul_one] using hn⟩
    choose z hz using hz
    have hsum : (∑ i, z i • bR i) = x := by
      calc
        _ = ∑ i, bR.repr x i • bR i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← hz i, Int.cast_smul_eq_zsmul]
        _ = x := bR.sum_repr x
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem L (z i) (by simpa only [bR, Module.Basis.ofZLatticeBasis_apply]
      using (b i).property)
  · intro hx
    funext i
    change (bR.repr x i : UnitAddCircle) = 0
    apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2
    let y : L := ⟨x, hx⟩
    exact ⟨b.repr y i, by
      simpa only [zsmul_one] using (b.ofZLatticeBasis_repr_apply ℝ L y i).symm⟩

/-- Lattice coordinates identify the additive quotient with a product of circles. -/
public def fourierCoordinateEquiv : ComplexTorus L ≃+ UnitAddTorus ι :=
  (QuotientAddGroup.quotientAddEquivOfEq (coordCover_ker L b).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (coordCover L b) (coordCover_surjective L b))

theorem fourierCoordinateEquiv_mk (x : V) :
    fourierCoordinateEquiv L b (QuotientAddGroup.mk x) = coordCover L b x := rfl

theorem coordCover_continuous : Continuous (coordCover L b) := by
  let e := (b.ofZLatticeBasis ℝ L).equivFun
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  apply continuous_pi
  intro i
  change Continuous (unitMk ∘ fun x => e x i)
  exact QuotientAddGroup.continuous_mk.comp ((continuous_apply i).comp he)

theorem fourierCoordinateEquiv_continuous : Continuous (fourierCoordinateEquiv L b) := by
  apply (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.2
  rw [show (fourierCoordinateEquiv L b) ∘ QuotientAddGroup.mk = coordCover L b from
    funext (fourierCoordinateEquiv_mk L b)]
  exact coordCover_continuous L b

def fourierCoordinateHomeomorph : ComplexTorus L ≃ₜ UnitAddTorus ι := by
  letI := torus_compact L
  exact (fourierCoordinateEquiv L b).toEquiv.toHomeomorphOfContinuousClosed
    (fourierCoordinateEquiv_continuous L b) (fourierCoordinateEquiv_continuous L b).isClosedMap

end TorusFourierCoordinates

namespace TorusFourierCharacters

open MeasureTheory Filter UnitAddTorus AddCircle

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

theorem character_add_arg (m : d → ℤ) (x y : UnitAddTorus d) :
    mFourier m (x+y) = mFourier m x * mFourier m y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]

theorem character_neg_arg (m : d → ℤ) (x : UnitAddTorus d) :
    mFourier m (-x) = mFourier (-m) x := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, Pi.neg_apply, zsmul_neg, neg_zsmul]

theorem character_norm_pointwise (m : d → ℤ) (x : UnitAddTorus d) : ‖mFourier m x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
variable [IsScalarTower ℝ ℂ F]

/-- The Fourier coefficient with its normalized Haar integral. -/
theorem fourierCoeff_eq (m : d → ℤ) (f : UnitAddTorus d → F) :
    mFourierCoeff f m = ∫ x, mFourier (-m) x • f x := by
  unfold mFourierCoeff
  rw [show (NormedSpace.complexToReal : NormedSpace ℝ F) = (inferInstance : NormedSpace ℝ F) from
    NormedSpace.restrictScalars_eq ℝ ℂ]


theorem coefficient_translate (m : d → ℤ) (f : UnitAddTorus d → F) (y : UnitAddTorus d) :
    mFourierCoeff (fun x => f (x+y)) m = mFourier m y • mFourierCoeff f m := by
  let H (x : UnitAddTorus d) : F := mFourier (-m) (x-y) • f x
  rw [fourierCoeff_eq, fourierCoeff_eq]
  change (∫ x, mFourier (-m) x • f (x+y)) = mFourier m y • (∫ x, mFourier (-m) x • f x)
  calc
    _ = ∫ x, H (x+y) := by simp only [H, add_sub_cancel_right]
    _ = ∫ x, H x := MeasureTheory.integral_add_right_eq_self H y
    _ = ∫ x, mFourier m y • (mFourier (-m) x • f x) := by
      congr 1
      funext x
      simp only [H, sub_eq_add_neg, character_add_arg, character_neg_arg, neg_neg, mul_smul]
      rw [smul_comm (mFourier (-m) x) (mFourier m y)]
    _ = _ := integral_smul _ _

/-- Directional differentiation identity for Fourier coefficients on `UnitAddTorus d` along a
translate curve `γ` with `γ 0 = 0` and character derivative `lam` at `0`. -/
public theorem coefficient_derivative_of_translate (m : d → ℤ) {f f₁ : UnitAddTorus d → F}
    (hf : Continuous f) (hf₁ : Continuous f₁) {γ : ℝ → UnitAddTorus d}
    (hγ₀ : γ 0 = 0) {lam : ℂ}
    (hγ : HasDerivAt (fun t => mFourier m (γ t)) lam 0)
    (hdir : ∀ (x : UnitAddTorus d) (t : ℝ),
      HasDerivAt (fun r => f (x + γ r)) (f₁ (x + γ t)) t) :
    mFourierCoeff f₁ m = lam • mFourierCoeff f m := by
  let S (t : ℝ) (x : UnitAddTorus d) := mFourier (-m) x • f (x + γ t)
  let D (t : ℝ) (x : UnitAddTorus d) := mFourier (-m) x • f₁ (x + γ t)
  have hS (t : ℝ) : Continuous (S t) :=
    (mFourier (-m)).continuous.smul (hf.comp (continuous_id.add continuous_const))
  have hD (t : ℝ) : Continuous (D t) :=
    (mFourier (-m)).continuous.smul (hf₁.comp (continuous_id.add continuous_const))
  have hb : Bornology.IsBounded (Set.range f₁) := (isCompact_range hf₁).isBounded
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  have hbound (t : ℝ) (x : UnitAddTorus d) : ‖D t x‖ ≤ R := by
    simp only [D, norm_smul, character_norm_pointwise, one_mul]
    exact hR _ ⟨x + γ t, rfl⟩
  have hSdiff (t : ℝ) (x : UnitAddTorus d) : HasDerivAt (fun r => S r x) (D t x) t := by
    exact (hdir x t).const_smul (mFourier (-m) x)
  obtain ⟨hnt, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Set.univ) (x₀ := (0 : ℝ)) (F := S) (F' := D) (bound := fun _ => R)
    Filter.univ_mem (Filter.Eventually.of_forall fun t => (hS t).aestronglyMeasurable)
    ((hS 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD 0).aestronglyMeasurable (Filter.Eventually.of_forall fun x t _ => hbound t x)
    (integrable_const R) (Filter.Eventually.of_forall fun x t _ => hSdiff t x)
  have hshift : (fun t => ∫ x, S t x) = fun t => mFourier m (γ t) • mFourierCoeff f m :=
    funext fun t => (fourierCoeff_eq m (fun x => f (x + γ t))).symm.trans
      (coefficient_translate m f (γ t))
  rw [hshift] at hder
  have hh := hγ.smul_const (mFourierCoeff f m)
  have he := hder.unique hh
  simpa only [D, hγ₀, add_zero, fourierCoeff_eq] using he

end TorusFourierCharacters
namespace TorusFourierCoefficients

open TruthMines.Core.Geometry.Hodge TorusFourierCoordinates
open TorusDirectional TorusFourierCharacters UnitAddTorus
open scoped ContDiff

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Module.Basis ι ℤ L)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
variable [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- The normalized Fourier coefficient in a chosen lattice basis. -/
@[expose]
public def torusCoeff (f : ComplexTorus L → F) (m : ι → ℤ) : F :=
  mFourierCoeff (fun y => f ((fourierCoordinateEquiv L b).symm y)) m

/-- The torus-valued one-parameter subgroup in lattice coordinates. -/
@[expose]
public def torusShift (v : V) (t : ℝ) : UnitAddTorus ι :=
  fourierCoordinateEquiv L b (proj L (t • v))

/-- The lattice-coordinate shift starts at the origin. -/
public theorem shift_zero (v : V) : torusShift L b v 0 = 0 := by
  simp only [torusShift, zero_smul, map_zero]

/-- The real directional symbol of a lattice character. -/
@[expose]
public def modeWeight (m : ι → ℤ) (v : V) : ℂ :=
  ∑ i : ι, 2 * ↑Real.pi * Complex.I * (m i : ℂ) * ↑((b.ofZLatticeBasis ℝ L).equivFun v i)

/-- A character along a one-parameter subgroup is its exponential. -/
public theorem character_shift_exp (m : ι → ℤ) (v : V) (t : ℝ) :
    mFourier m (torusShift L b v t) = Complex.exp (t • modeWeight L b m v) := by
  change mFourier m (fourierCoordinateEquiv L b (QuotientAddGroup.mk (t • v))) = _
  rw [fourierCoordinateEquiv_mk, modeWeight, Finset.smul_sum, Complex.exp_sum]
  change (∏ i, fourier (m i) (↑((b.ofZLatticeBasis ℝ L).equivFun (t • v) i) : UnitAddCircle)) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [fourier_coe_apply, Complex.ofReal_one, div_one, map_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.real_smul]
  congr 1
  ring

theorem hasDerivAt_character_shift (m : ι → ℤ) (v : V) :
    HasDerivAt (fun t => mFourier m (torusShift L b v t)) (modeWeight L b m v) 0 := by
  rw [show (fun t => mFourier m (torusShift L b v t)) =
    (fun t : ℝ => Complex.exp (t • modeWeight L b m v)) from
    funext (character_shift_exp L b m v)]
  have h : HasDerivAt (fun t : ℝ => t • modeWeight L b m v) (modeWeight L b m v) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (modeWeight L b m v))
  simpa only [zero_smul, Complex.exp_zero, one_mul] using h.cexp

/-- The inverse lattice-coordinate map is continuous. -/
public theorem continuous_equiv_symm : Continuous (fourierCoordinateEquiv L b).symm :=
  (fourierCoordinateHomeomorph L b).symm.continuous

omit [CompleteSpace F] in
theorem coefficient_directional (m : ι → ℤ) (f : ComplexTorus L → F) (v : V)
    (hf : ContDiff ℝ 1 (cover L f)) :
    torusCoeff L b (directional L f v hf) m = modeWeight L b m v • torusCoeff L b f m := by
  unfold torusCoeff
  apply coefficient_derivative_of_translate m
    ((original_continuous L f hf).comp (continuous_equiv_symm L b))
    ((directional_continuous L f v hf).comp (continuous_equiv_symm L b))
    (shift_zero L b v) (hasDerivAt_character_shift L b m v)
  intro x t
  have hre (r : ℝ) :
      (fourierCoordinateEquiv L b).symm (x + torusShift L b v r) =
        (fourierCoordinateEquiv L b).symm x + proj L (r • v) := by
    rw [map_add, torusShift, AddEquiv.symm_apply_apply]
  simpa only [Function.comp_apply, hre] using hasDerivAt_translate L f v hf ((fourierCoordinateEquiv L b).symm x) t

end TorusFourierCoefficients

namespace TorusFourierCoefficients

open TruthMines.Core.Geometry.Hodge TorusFourierCoordinates TorusDirectional
open TorusFourierCharacters UnitAddTorus MeasureTheory
open scoped ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Module.Basis ι ℤ L)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
variable [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- A vector-valued function with smooth pullback to the cover. -/
public structure SmoothFunction where
  toFun : ComplexTorus L → F
  smooth : ContDiff ℝ ∞ (cover L toFun)

omit [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem directional_cover (f : ComplexTorus L → F) (v : V) (hf : ContDiff ℝ 1 (cover L f)) :
    cover L (directional L f v hf) = fun x => fderiv ℝ (cover L f) x v :=
  funext (directional_mk L f v hf)

def smoothDirectional (v : V) (f : SmoothFunction L (F := F)) : SmoothFunction L (F := F) where
  toFun := directional L f.toFun v (f.smooth.of_le (by simp))
  smooth := by
    rw [directional_cover]
    exact (ContinuousLinearMap.apply ℝ F v).contDiff.comp (f.smooth.fderiv_right (by simp))

def iterDirectional (v : V) (f : SmoothFunction L (F := F)) : ℕ → SmoothFunction L (F := F)
  | 0 => f
  | k + 1 => smoothDirectional L v (iterDirectional v f k)

theorem coefficient_iterDirectional (m : ι → ℤ) (f : SmoothFunction L (F := F)) (v : V) (k : ℕ) :
    torusCoeff L b (iterDirectional L v f k).toFun m =
      (modeWeight L b m v)^k • torusCoeff L b f.toFun m := by
  induction k with
  | zero => simp only [iterDirectional, pow_zero, one_smul]
  | succ k hk =>
    rw [iterDirectional]
    change torusCoeff L b
      (directional L (iterDirectional L v f k).toFun v
        ((iterDirectional L v f k).smooth.of_le (by simp))) m = _
    rw [coefficient_directional, hk, smul_smul, pow_succ']

omit [CompleteSpace F] in
theorem norm_coefficient_le (m : ι → ℤ) (f : ComplexTorus L → F) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) : ‖torusCoeff L b f m‖ ≤ C := by
  rw [torusCoeff, fourierCoeff_eq]
  change ‖∫ x, mFourier (-m) x • f ((fourierCoordinateEquiv L b).symm x)‖ ≤ C
  have H := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus ι)))
    (f := fun x => mFourier (-m) x • f ((fourierCoordinateEquiv L b).symm x))
    (Filter.Eventually.of_forall fun x => by
      simpa only [norm_smul, character_norm_pointwise, one_mul] using
        hC ((fourierCoordinateEquiv L b).symm x))
  simpa using H

def basisVector (i : ι) : V := (b.ofZLatticeBasis ℝ L) i

theorem modeWeight_basis (m : ι → ℤ) (i : ι) :
    modeWeight L b m (basisVector L b i) = 2 * ↑Real.pi * Complex.I * (m i : ℂ) := by
  classical
  have hcoord (j : ι) :
      (b.ofZLatticeBasis ℝ L).equivFun (basisVector L b i) j = if i = j then 1 else 0 := by
    simp [basisVector, Module.Basis.equivFun_apply, Finsupp.single_apply]
  unfold modeWeight
  simp only [hcoord]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

theorem norm_modeWeight_basis (m : ι → ℤ) (i : ι) :
    ‖modeWeight L b m (basisVector L b i)‖ = 2 * Real.pi * (m i).natAbs := by
  rw [modeWeight_basis]
  simp [Real.norm_of_nonneg Real.pi_pos.le]

theorem coefficient_polynomial_bound (f : SmoothFunction L (F := F)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ι → ℤ) (i : ι),
      ((m i).natAbs : ℝ)^k * ‖torusCoeff L b f.toFun m‖ ≤ C := by
  classical
  let _ := torus_compact L
  have bd (i : ι) : ∃ R : ℝ, ∀ q,
      ‖(iterDirectional L (basisVector L b i) f k).toFun q‖ ≤ R := by
    let g := iterDirectional L (basisVector L b i) f k
    have hgc := original_continuous L g.toFun (g.smooth.of_le (by simp))
    obtain ⟨R,hR⟩ := (isCompact_range hgc).isBounded.exists_norm_le
    exact ⟨R, fun q => hR _ ⟨q,rfl⟩⟩
  choose R hR using bd
  refine ⟨∑ i : ι, max 0 (R i), Finset.sum_nonneg (fun i hi => le_max_left _ _), ?_⟩
  intro m i
  have h1 := norm_coefficient_le L b m (iterDirectional L (basisVector L b i) f k).toFun (hR i)
  rw [coefficient_iterDirectional, norm_smul, norm_pow, norm_modeWeight_basis] at h1
  have hs : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have ha : ((m i).natAbs : ℝ) ≤ 2 * Real.pi * (m i).natAbs := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
  calc
    _ ≤ (2 * Real.pi * (m i).natAbs)^k * ‖torusCoeff L b f.toFun m‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ha _) (norm_nonneg _)
    _ ≤ R i := h1
    _ ≤ max 0 (R i) := le_max_right _ _
    _ ≤ _ := Finset.single_le_sum (f := fun j => max 0 (R j)) (fun j hj => le_max_left _ _) (Finset.mem_univ i)

end TorusFourierCoefficients

namespace TorusFourierWeights

def decay1 (n : ℤ) : ℝ := 1 / (1 + (n.natAbs : ℝ))^2

theorem decay1_nonneg (n : ℤ) : 0 ≤ decay1 n := by
  unfold decay1
  positivity

theorem summable_decay1 : Summable decay1 := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  apply summable_int_iff_summable_nat_and_neg.2
  constructor <;> simpa only [decay1, Int.natAbs_natCast, Int.natAbs_neg, add_comm (1 : ℝ)] using (show Summable (fun n : ℕ => 1 / (1 + (n : ℝ))^2) by
    simpa only [add_comm (1 : ℝ)] using h)

def productDecay {ι : Type*} [Fintype ι] (m : ι → ℤ) : ℝ :=
  ∏ i, decay1 (m i)

theorem productDecay_nonneg {ι : Type*} [Fintype ι] (m : ι → ℤ) : 0 ≤ productDecay m :=
  Finset.prod_nonneg (fun i _ => decay1_nonneg (m i))

theorem summable_productDecay_fin (d : ℕ) : Summable (productDecay (ι := Fin d)) := by
  induction d with
  | zero =>
    have : Finite (Fin 0 → ℤ) := Finite.of_subsingleton
    let _ := Fintype.ofFinite (Fin 0 → ℤ)
    exact (hasSum_fintype _).summable
  | succ d hd =>
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d+1) → ℤ) := (Fin.consEquiv (fun _ : Fin (d+1) => ℤ))
    apply (e.summable_iff).1
    change Summable ((fun z : ℤ × (Fin d → ℤ) => productDecay (Fin.cons z.1 z.2)))
    have eq (z : ℤ × (Fin d → ℤ)) :
        productDecay (Fin.cons z.1 z.2) = decay1 z.1 * productDecay z.2 := by
      unfold productDecay
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [eq]
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (decay1_nonneg z.1) (productDecay_nonneg z.2))).2
    constructor
    · intro n
      exact hd.mul_left (decay1 n)
    · simp only [tsum_mul_left]
      exact summable_decay1.mul_right _

theorem summable_productDecay (ι : Type*) [Fintype ι] : Summable (productDecay (ι := ι)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e' : (Fin (Fintype.card ι) → ℤ) ≃ (ι → ℤ) := e.symm.arrowCongr (Equiv.refl ℤ)
  apply (e'.summable_iff).1
  have eq (m : Fin (Fintype.card ι) → ℤ) : productDecay (e' m) = productDecay m := by
    unfold productDecay
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  change Summable (fun m => productDecay (e' m))
  simpa only [eq] using summable_productDecay_fin (Fintype.card ι)


variable {ι : Type*} [Fintype ι]

/-- Maximum absolute integer coordinate of the frequency. -/
public def freqSize (m : ι → ℤ) : ℕ := Finset.univ.sup (fun i => (m i).natAbs)

/-- One plus the maximum absolute integer coordinate. -/
@[expose]
public def freqHeight (m : ι → ℤ) : ℝ := 1 + (freqSize m : ℝ)

theorem one_le_height (m : ι → ℤ) : 1 ≤ freqHeight m := by
  unfold freqHeight
  linarith [Nat.cast_nonneg (α := ℝ) (freqSize m)]

/-- The frequency height is positive. -/
public theorem height_pos (m : ι → ℤ) : 0 < freqHeight m := zero_lt_one.trans_le (one_le_height m)

/-- Every coordinate is bounded by the frequency size. -/
public theorem coordinate_le_size (m : ι → ℤ) (i : ι) : (m i).natAbs ≤ freqSize m :=
  Finset.le_sup (f := fun j => (m j).natAbs) (Finset.mem_univ i)

theorem exists_coordinate_eq_size {m : ι → ℤ} (hm : freqSize m ≠ 0) :
    ∃ i, (m i).natAbs = freqSize m := by
  have he : (Finset.univ : Finset ι).Nonempty := by
    by_contra hn
    exact hm (by simp [freqSize, Finset.not_nonempty_iff_eq_empty.mp hn])
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ he (fun i => (m i).natAbs)
  exact ⟨i, hi.symm⟩

theorem inv_power_le_productDecay (m : ι → ℤ) :
    1 / (freqHeight m)^(2 * Fintype.card ι) ≤ productDecay m := by
  unfold productDecay decay1
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  apply one_div_le_one_div_of_le
  · positivity
  · calc
      (∏ i : ι, (1 + ((m i).natAbs : ℝ))^2) ≤ ∏ _ : ι, (freqHeight m)^2 := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          apply pow_le_pow_left₀ (by positivity)
          unfold freqHeight
          exact add_le_add_right (Nat.cast_le.mpr (coordinate_le_size m i)) 1
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

/-- Every polynomial weight of the sequence is bounded. -/
@[expose]
public def RapidDecay {F : Type*} [NormedAddCommGroup F] (a : (ι → ℤ) → F) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m, (freqHeight m)^k * ‖a m‖ ≤ C

/-- All polynomially weighted norms of a rapid sequence are summable. -/
public theorem rapidDecay_weighted_norm_summable {F : Type*} [NormedAddCommGroup F]
    {a : (ι → ℤ) → F} (ha : RapidDecay a) (k : ℕ) :
    Summable fun m => (freqHeight m)^k * ‖a m‖ := by
  obtain ⟨C,hC,hN⟩ := ha (k + 2 * Fintype.card ι)
  apply Summable.of_nonneg_of_le _
    _ ((summable_productDecay ι).mul_left C)
  · intro m
    have hh := (height_pos m)
    positivity
  · intro m
    have hpos := pow_pos (height_pos m) (2 * Fintype.card ι)
    calc
      _ ≤ C / (freqHeight m)^(2 * Fintype.card ι) := by
        apply (le_div_iff₀ hpos).2
        simpa only [pow_add, mul_assoc, mul_left_comm, mul_comm] using hN m
      _ = C * (1 / (freqHeight m)^(2 * Fintype.card ι)) := by rw [mul_one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_power_le_productDecay m) hC

/-- In particular, rapid sequences are absolutely summable. -/
public theorem rapidDecay_norm_summable {F : Type*} [NormedAddCommGroup F]
    {a : (ι → ℤ) → F} (ha : RapidDecay a) : Summable fun m => ‖a m‖ := by
  simpa only [pow_zero, one_mul] using rapidDecay_weighted_norm_summable ha 0

end TorusFourierWeights
namespace TorusFourierCoefficients

open TruthMines.Core.Geometry.Hodge TorusFourierCoordinates TorusDirectional
open TorusFourierCharacters UnitAddTorus MeasureTheory TorusFourierWeights
open scoped ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Module.Basis ι ℤ L)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
variable [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- The Fourier coefficients of a smooth function are rapidly decreasing. -/
public theorem rapidDecay_torusCoeff (f : SmoothFunction L (F := F)) :
    RapidDecay (torusCoeff L b f.toFun) := by
  intro k
  let _ := torus_compact L
  obtain ⟨R,hR⟩ := (isCompact_range
    (original_continuous L f.toFun (f.smooth.of_le (by simp)))).isBounded.exists_norm_le
  obtain ⟨C,hC,hpol⟩ := coefficient_polynomial_bound L b f k
  refine ⟨max (max 0 R) ((2 : ℝ)^k * C),
    (le_max_left 0 R).trans (le_max_left _ _), fun m => ?_⟩
  by_cases hm : freqSize m = 0
  · have hfreq : freqHeight m = 1 := by simp [freqHeight, hm]
    simp only [hfreq, one_pow, one_mul]
    exact (norm_coefficient_le L b m f.toFun (fun q => hR _ ⟨q,rfl⟩)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · obtain ⟨i, hi⟩ := exists_coordinate_eq_size hm
    have hh : (1 : ℝ) ≤ (freqSize m : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
    have hh' : freqHeight m ≤ 2 * (freqSize m : ℝ) := by
      unfold freqHeight
      linarith
    calc
      _ ≤ (2 * (freqSize m : ℝ))^k * ‖torusCoeff L b f.toFun m‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (height_pos m).le hh' _) (norm_nonneg _)
      _ = 2^k * ((freqSize m : ℝ)^k * ‖torusCoeff L b f.toFun m‖) := by rw [mul_pow, mul_assoc]
      _ ≤ 2^k * C := mul_le_mul_of_nonneg_left (by simpa only [hi] using hpol m i) (by positivity)
      _ ≤ _ := le_max_right _ _

section MapCoefficients

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] [CompleteSpace G]

/-- Bounded complex-linear maps commute with Fourier coefficients. -/
public theorem fourierCoeff_map (f : UnitAddTorus ι → F) (hf : Continuous f) (m : ι → ℤ)
    (A : F →L[ℂ] G) :
    mFourierCoeff (fun x => A (f x)) m = A (mFourierCoeff f m) := by
  rw [fourierCoeff_eq, fourierCoeff_eq]
  have hcont : Continuous (fun x => mFourier (-m) x • f x) :=
    (mFourier (-m)).continuous.smul hf
  have hint : Integrable (fun x => mFourier (-m) x • f x) (volume : Measure (UnitAddTorus ι)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, mFourier (-m) x • A (f x)) = A (∫ x, mFourier (-m) x • f x)
  simp_rw [← map_smul A]
  exact (A.restrictScalars ℝ).integral_comp_comm hint

end MapCoefficients

theorem vector_fourier_inversion (f : UnitAddTorus ι → F) (hf : Continuous f)
    (h : Summable fun m => ‖mFourierCoeff f m‖) (x : UnitAddTorus ι) :
    (∑' m, mFourier m x • mFourierCoeff f m) = f x := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
  intro A
  have hh : Summable (fun m => mFourier m x • mFourierCoeff f m) := by
    refine Summable.of_norm ?_
    simpa only [norm_smul, character_norm_pointwise, one_mul] using h
  let g : C(UnitAddTorus ι, ℂ) := ⟨fun z => A (f z), A.continuous.comp hf⟩
  have hg (m : ι → ℤ) : mFourierCoeff g m = A (mFourierCoeff f m) :=
    fourierCoeff_map f hf m A
  have hgs : Summable (mFourierCoeff g) := by
    refine Summable.of_norm_bounded (h.mul_left ‖A‖) ?_
    intro m
    rw [hg]
    exact A.le_opNorm _
  rw [A.map_tsum hh]
  simp_rw [map_smul, ← hg, smul_eq_mul]
  have hs := (hasSum_mFourier_series_apply_of_summable hgs x).tsum_eq
  change (∑' m, mFourier m x * mFourierCoeff g m) = g x
  simpa only [smul_eq_mul, mul_comm] using hs

/-- Fourier inversion on the native compact quotient. -/
public theorem torus_fourier_inversion (f : SmoothFunction L (F := F)) (q : ComplexTorus L) :
    (∑' m, mFourier m (fourierCoordinateEquiv L b q) • torusCoeff L b f.toFun m) =
      f.toFun q := by
  let e := fourierCoordinateEquiv L b
  let g : UnitAddTorus ι → F := f.toFun ∘ e.symm
  have hg : Continuous g := (original_continuous L f.toFun (f.smooth.of_le (by simp))).comp
    (continuous_equiv_symm L b)
  have H := vector_fourier_inversion g hg (rapidDecay_norm_summable (rapidDecay_torusCoeff L b f)) (e q)
  simpa only [g, e, torusCoeff, Function.comp_def, AddEquiv.symm_apply_apply] using H

end TorusFourierCoefficients

end

namespace TorusFourierCoefficients

open TruthMines.Core.Geometry.Hodge TorusFourierCoordinates
open TorusFourierCharacters UnitAddTorus MeasureTheory

noncomputable section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι F G : Type*} [Fintype ι] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [CompleteSpace G]

theorem monomial_integral (m n : ι → ℤ) :
    (∫ x : UnitAddTorus ι, mFourier (-m) x * mFourier n x) = if m = n then 1 else 0 := by
  classical
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, mul_comm] using
    (orthonormal_iff_ite.mp (orthonormal_mFourier (d := ι))) m n

/-- A summable Fourier series has the original sequence as its coefficients. -/
public theorem fourierCoeff_series (a : (ι → ℤ) → F) (ha : Summable (fun n => ‖a n‖)) (m : ι → ℤ) :
    mFourierCoeff (fun x => ∑' n, mFourier n x • a n) m = a m := by
  classical
  rw [fourierCoeff_eq]
  let g (n : ι → ℤ) (x : UnitAddTorus ι) : F := (mFourier (-m) x * mFourier n x) • a n
  have hg (n : ι → ℤ) : Integrable (g n) (volume : Measure (UnitAddTorus ι)) := by
    have hc : Continuous (g n) :=
      ((mFourier (-m)).continuous.mul (mFourier n).continuous).smul continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm (n : ι → ℤ) : (∫ x, ‖g n x‖) = ‖a n‖ := by
    simp only [g, norm_smul, norm_mul, character_norm_pointwise, one_mul, integral_const,
      probReal_univ, one_smul]
  have hsum : Summable (fun n => ∫ x, ‖g n x‖) := (funext hnorm) ▸ ha
  have hdist (x : UnitAddTorus ι) :
      mFourier (-m) x • (∑' n, mFourier n x • a n) = ∑' n, g n x := by
    have h : Summable (fun n => mFourier n x • a n) := Summable.of_norm
      (by simpa only [norm_smul, character_norm_pointwise, one_mul] using ha)
    rw [← h.tsum_const_smul (mFourier (-m) x)]
    simp only [g, smul_smul]
  have hsingle (n : ι → ℤ) : (∫ x, g n x) = if n = m then a m else 0 := by
    change (∫ x : UnitAddTorus ι, (mFourier (-m) x * mFourier n x) • a n) = _
    rw [integral_smul_const, monomial_integral]
    by_cases h : m = n
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hdist, ← integral_tsum_of_summable_integral_norm hg hsum]
  simp_rw [hsingle]
  exact tsum_ite_eq _ _

/-- The constant coefficient of a constant function is its value. -/
public theorem fourierCoeff_const_zero (c : F) :
    mFourierCoeff (fun _ : UnitAddTorus ι => c) 0 = c := by
  rw [fourierCoeff_eq]
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul, integral_const,
    probReal_univ]

omit [CompleteSpace F] in
/-- The coefficient of the identically zero function is zero. -/
public theorem fourierCoeff_zero (m : ι → ℤ) :
    mFourierCoeff (fun _ : UnitAddTorus ι => (0 : F)) m = 0 := by
  rw [fourierCoeff_eq]
  simp only [smul_zero, integral_zero]

end
end TorusFourierCoefficients

end TruthMines.Core.Geometry.Hodge
