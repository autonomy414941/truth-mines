module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultSymbols
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# A smooth contraction for the Dolbeault complex

The genuine smooth differential, Fourier analysis, and synthesis commute
with the modewise symbol. The contracting identity is assembled in the
original quotient forms and includes the bottom antiholomorphic degree.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

namespace TorusDolbeaultFourier

open TruthMines.Core.AlgebraicGeometry.Hodge TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TorusDolbeaultSymbols TorusDolbeault TorusFourierSynthesis TorusDolbeaultModes
open TorusFourierWeights ExponentialSeries
open TorusFourierCoefficients TorusFourierCharacters
open TorusFourierCoordinates UnitAddTorus MeasureTheory ContinuousAlternatingMap
open scoped ContDiff
open Classical

noncomputable section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] {k : ℕ}
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Module.Basis ι ℤ L)

theorem lift_dbar_synthesize (p : ℕ) (hp : p ≤ k)
    (a : (ι → ℤ) → Alt k E) (ha : RapidDecay a)
    (hweight : ∀ m, K (a m) = weight k p • a m) (x : E) :
    (dTypeMinus p (synthesize L b a ha)).lift x =
      ∑' m, term (modeLinear L b m) (leftWedge (etaMode L b m) (a m)) x := by
  let T : (E →L[ℝ] Alt k E) →L[ℝ] Alt (k+1) E :=
    ((boundedWeight (E := E) (k := k+1) p).restrictScalars ℝ).comp
      (alternatizeUncurryFinCLM (n := k) ℝ E ℂ)
  have h0 : Summable (fun m => ‖a m‖) := rapidDecay_norm_summable ha
  have h1 : Summable (fun m => ‖modeLinear L b m‖ * ‖a m‖) := by
    simpa only [pow_one] using weighted_phase_summable L b ha 1
  have hd := map_fderiv_series (modeLinear L b) a (modeLinear_re L b) h0 h1 T x
  rw [dTypeMinus_eq_projection, lift_formWeightPart, Function.comp_apply, TorusSmoothForm.lift_exteriorD,
    lift_synthesize]
  change T (fderiv ℝ (fun y => ∑' m, term (modeLinear L b m) (a m) y) x) = _
  rw [hd]
  apply tsum_congr
  intro m
  change boundedWeight p (alternatizeUncurryFin
    (Complex.exp (modeLinear L b m x) • (modeLinear L b m).smulRight (a m))) = _
  rw [alternatizeUncurryFin_smul, map_smul]
  change Complex.exp (modeLinear L b m x) •
    boundedWeight p (leftWedge (modeLinear L b m) (a m)) = _
  rw [boundedWeight_wedgeOne p hp _ _ (hweight m)]
  rfl


omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem formCoeff_rapid (a : TorusSmoothForm L k) : RapidDecay (formCoeff L b a) :=
  rapidDecay_torusCoeff L b (smoothCoverCoeff L a)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- The zero Fourier coefficient of a constant form is the original covector. -/
public theorem formCoeff_constant_zero (c : Alt k E) :
    formCoeff L b (TorusSmoothForm.constant L k c) (0 : ι → ℤ) = c := by
  change mFourierCoeff (fun q => (smoothCoverCoeff L (TorusSmoothForm.constant L k c)).toFun
    ((fourierCoordinateEquiv L b).symm q)) 0 = _
  have hc (q : UnitAddTorus ι) : (smoothCoverCoeff L (TorusSmoothForm.constant L k c)).toFun
      ((fourierCoordinateEquiv L b).symm q) = c := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective
      (s := L.toAddSubgroup) ((fourierCoordinateEquiv L b).symm q)
    rw [← hx]
    simpa only [smoothCoverCoeff, TorusSmoothForm.lift_apply] using
      congrFun (TorusSmoothForm.lift_constant L c) x
  rw [funext hc]
  exact fourierCoeff_const_zero c

/-- The actual Dolbeault differential acts on coefficients by left exterior multiplication. -/
public theorem coeff_dbar (p : ℕ) (hp : p ≤ k) (a : TorusSmoothForm L k)
    (ha : a ∈ torusPureForms L p) (m : ι → ℤ) :
    formCoeff L b (dTypeMinus p a) m = leftWedge (etaMode L b m) (formCoeff L b a m) := by
  let A := formCoeff L b a
  have hA : RapidDecay A := formCoeff_rapid L b a
  have hAweight : ∀ n, K (A n) = weight k p • A n := coeff_pure L b p a ha
  let B (n : ι → ℤ) := leftWedge (etaMode L b n) (A n)
  have hB : RapidDecay B := rapidDecay_wedgeMode L b A hA
  have hde : dTypeMinus p (synthesize L b A hA) = synthesize L b B hB := by
    apply TorusSmoothForm.ext_of_lift
    funext x
    rw [lift_dbar_synthesize L b p hp A hA hAweight x, lift_synthesize]
  have hre : synthesize L b A hA = a := synthesize_fourier_coeff L b a
  rw [hre] at hde
  rw [hde, coeff_synthesize]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem term_summable (a : (ι → ℤ) → Alt k E) (ha : RapidDecay a) (x : E) :
    Summable (fun m => term (modeLinear L b m) (a m) x) :=
  summable_modes (modeLinear L b) a (modeLinear_re L b) (rapidDecay_norm_summable ha) x

public theorem synthesize_pure (p : ℕ) (a : (ι → ℤ) → Alt k E) (ha : RapidDecay a)
    (hp : ∀ n, K (a n) = weight k p • a n) : synthesize L b a ha ∈ torusPureForms L p := by
  refine (mem_torusPureForms_iff L p _).2 ?_
  intro x
  rw [lift_synthesize]
  let T : Alt k E →L[ℂ] Alt k E := weight k p • ContinuousLinearMap.id ℂ (Alt k E)
  have hT (v : Alt k E) : T v = weight k p • v := by
    simp only [T, _root_.smul_apply, ContinuousLinearMap.id_apply]
  rw [← KCLM_apply, ← hT, KCLM.map_tsum (term_summable L b a ha x),
    T.map_tsum (term_summable L b a ha x)]
  apply tsum_congr
  intro n
  simp only [term, map_smul, KCLM_apply, hT, hp]
  exact smul_comm _ _ _

/-- The smooth Fourier homotopy obtained by contracting each nonzero mode. -/
public def contractForm (a : TorusSmoothForm L (k+1)) : TorusSmoothForm L k :=
  synthesize L b (fun n => antiInterior (contractionVector L b n) (formCoeff L b a n))
    (rapidDecay_contractMode L b _ (formCoeff_rapid L b a))

/-- The smooth homotopy preserves holomorphic degree. -/
public theorem contractForm_pure (p : ℕ) (a : TorusSmoothForm L (k+1)) (ha : a ∈ torusPureForms L p) :
    contractForm L b a ∈ torusPureForms L p :=
  synthesize_pure L b p _ _ (fun n => antiInterior_weight _ _ (coeff_pure L b p a ha n) _)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- The zero smooth form has zero coefficient at every frequency. -/
public theorem formCoeff_zero (n : ι → ℤ) : formCoeff L b (0 : TorusSmoothForm L k) n = 0 := by
  change mFourierCoeff (fun q => (smoothCoverCoeff L (0 : TorusSmoothForm L k)).toFun
    ((fourierCoordinateEquiv L b).symm q)) n = _
  have hh (q : UnitAddTorus ι) :
      (smoothCoverCoeff L (0 : TorusSmoothForm L k)).toFun
        ((fourierCoordinateEquiv L b).symm q) = 0 := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective
      (s := L.toAddSubgroup) ((fourierCoordinateEquiv L b).symm q)
    rw [← hx]
    simpa only [smoothCoverCoeff, TorusSmoothForm.lift_apply, Pi.zero_apply] using
      congrFun (TorusSmoothForm.lift_zero (L := L) (k := k)) x
  rw [funext hh]
  exact fourierCoeff_zero n

/-- The smooth homotopy sends the zero form to zero. -/
public theorem contractForm_zero : contractForm L b (0 : TorusSmoothForm L (k+1)) = 0 := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  have hi (n : ι → ℤ) :
      antiInterior (contractionVector L b n) (formCoeff L b (0 : TorusSmoothForm L (k+1)) n) = 0 := by
    rw [formCoeff_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [antiInterior, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
    change (1/2 : ℂ) • ((0 : ℂ) + Complex.I • 0) = 0
    simp
  simp only [contractForm, lift_synthesize, TorusSmoothForm.lift_zero, Pi.zero_apply,
    hi, term, _root_.smul_zero, tsum_zero]

theorem add_constant_mode (a : TorusSmoothForm L k) (x : E) :
    (∑' n, term (modeLinear L b n) (if n = 0 then 0 else formCoeff L b a n) x) +
      formCoeff L b a 0 = a.lift x := by
  classical
  let A := formCoeff L b a
  have hre : synthesize L b A (formCoeff_rapid L b a) = a := synthesize_fourier_coeff L b a
  have h := congrArg (fun f : TorusSmoothForm L k => f.lift x) hre
  rw [lift_synthesize] at h
  rw [← h]
  change (∑' n, term (modeLinear L b n) (if n = 0 then 0 else A n) x) + A 0 =
    ∑' n, term (modeLinear L b n) (A n) x
  rw [(term_summable L b A (formCoeff_rapid L b a) x).tsum_eq_add_tsum_ite 0]
  have hzero : term (modeLinear L b (0 : ι → ℤ)) (A 0) x = A 0 := by
    simp only [modeLinear_zero, _root_.zero_apply, term, Complex.exp_zero, one_smul]
  have hcut (n : ι → ℤ) :
      term (modeLinear L b n) (if n = 0 then 0 else A n) x =
        if n = 0 then 0 else term (modeLinear L b n) (A n) x := by
    by_cases hn : n = 0 <;> simp [hn, term, smul_zero]
  simp only [← hcut, hzero, A]
  exact add_comm _ _

/-- The smooth Dolbeault complex contracts onto its zero Fourier mode. -/
public theorem dolbeault_homotopy (p : ℕ) (hp : p ≤ k) (a : TorusSmoothForm L (k+1)) (ha : a ∈ torusPureForms L p) :
    dTypeMinus p (contractForm L b a) + contractForm L b (dTypeMinus p a) +
      TorusSmoothForm.constant L (k+1) (formCoeff L b a 0) = a := by
  let A := formCoeff L b a
  let B (n : ι → ℤ) := antiInterior (contractionVector L b n) (A n)
  have hB : RapidDecay B := rapidDecay_contractMode L b A (formCoeff_rapid L b a)
  have hBw (n : ι → ℤ) : K (B n) = weight k p • B n :=
    antiInterior_weight _ _ (coeff_pure L b p a ha n) _
  have hA (n : ι → ℤ) := coeff_dbar L b p (hp.trans (Nat.le_succ k)) a ha n
  apply TorusSmoothForm.ext_of_lift
  funext x
  simp only [TorusSmoothForm.lift_add, TorusSmoothForm.lift_constant, Pi.add_apply]
  have hleft : (dTypeMinus p (contractForm L b a)).lift x =
      ∑' n, term (modeLinear L b n) (leftWedge (etaMode L b n) (B n)) x :=
    lift_dbar_synthesize L b p hp B hB hBw x
  have hright : (contractForm L b (dTypeMinus p a)).lift x =
      ∑' n, term (modeLinear L b n)
        (antiInterior (contractionVector L b n) (formCoeff L b (dTypeMinus p a) n)) x :=
    congrFun (lift_synthesize L b _ _) x
  rw [hleft, hright]
  have hs1 := term_summable L b _ (rapidDecay_wedgeMode L b B hB) x
  have hs2 := term_summable L b _
    (rapidDecay_contractMode L b _ (formCoeff_rapid L b (dTypeMinus p a))) x
  rw [← hs1.tsum_add hs2]
  have he : (∑' n, (term (modeLinear L b n) (leftWedge (etaMode L b n) (B n)) x +
      term (modeLinear L b n)
        (antiInterior (contractionVector L b n) (formCoeff L b (dTypeMinus p a) n)) x)) =
        ∑' n, term (modeLinear L b n) (if n = 0 then 0 else A n) x := by
    apply tsum_congr
    intro n
    rw [hA]
    change term (modeLinear L b n) (leftWedge (etaMode L b n) (B n)) x +
        term (modeLinear L b n)
          (antiInterior (contractionVector L b n) (leftWedge (etaMode L b n) (A n))) x = _
    rw [term, term, ← smul_add, add_comm (leftWedge _ _)]
    change Complex.exp (modeLinear L b n x) •
      (antiInterior (contractionVector L b n) (leftWedge (etaMode L b n) (A n)) +
        leftWedge (etaMode L b n) (antiInterior (contractionVector L b n) (A n))) = _
    rw [modeKoszul]
    rfl
  rw [he]
  exact add_constant_mode L b a x

theorem modeKoszul_boundary (p : ℕ) (m : ι → ℤ) (a : Alt p E)
    (ha : K a = weight p p • a) :
    antiInterior (contractionVector L b m) (leftWedge (etaMode L b m) a) =
      if m = 0 then 0 else a := by
  classical
  rw [antiInterior_koszul_bottom (etaMode L b m) (etaMode_I L b m) _ p a ha]
  by_cases hm : m = 0
  · simp only [hm, etaMode_zero, _root_.zero_apply, ite_true]
    exact _root_.zero_smul ℂ a
  · simp [hm, etaMode_contractionVector L b m hm]

/-- The contracting identity in antiholomorphic degree zero. -/
public theorem dolbeault_homotopy_boundary (p : ℕ) (a : TorusSmoothForm L p) (ha : a ∈ torusPureForms L p) :
    contractForm L b (dTypeMinus p a) +
      TorusSmoothForm.constant L p (formCoeff L b a 0) = a := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  simp only [TorusSmoothForm.lift_add, TorusSmoothForm.lift_constant, Pi.add_apply]
  have hright : (contractForm L b (dTypeMinus p a)).lift x =
      ∑' n, term (modeLinear L b n)
        (antiInterior (contractionVector L b n) (formCoeff L b (dTypeMinus p a) n)) x :=
    congrFun (lift_synthesize L b _ _) x
  rw [hright]
  have he : (∑' n, term (modeLinear L b n)
      (antiInterior (contractionVector L b n) (formCoeff L b (dTypeMinus p a) n)) x) =
      ∑' n, term (modeLinear L b n) (if n = 0 then 0 else formCoeff L b a n) x := by
    apply tsum_congr
    intro n
    rw [coeff_dbar L b p (le_refl _) a ha n, modeKoszul_boundary L b p n _
      (coeff_pure L b p a ha n)]
  rw [he]
  exact add_constant_mode L b a x

end
end TorusDolbeaultFourier

end TruthMines.Core.AlgebraicGeometry.Hodge
