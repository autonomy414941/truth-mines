module
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Lefschetz
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultHomotopy
public import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Top-form integration on flat compact complex tori

In oriented real coordinates of a complex frame the integral of a top form
is the normalized torus Haar integral of its coefficient times the positive
volume of the lattice cell. The genuine exterior derivative has zero
constant Fourier mode, so this integral passes to the smooth de Rham quotient.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusIntegration

open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TorusLefschetzFrame TorusFourierSynthesis TorusFourierWeights TorusFourierCoefficients
open TorusDolbeaultSymbols ExponentialSeries TorusFourierCoordinates
open Module ContinuousAlternatingMap MeasureTheory UnitAddTorus
open scoped ContDiff

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Basis ι ℤ L)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem full_mode_rapid {k : ℕ} (A : (ι → ℤ) → Alt k E) (hA : RapidDecay A) :
    RapidDecay (fun m => leftWedge (modeLinear L b m) (A m)) := by
  have hnorm (m : ι → ℤ) :
      ‖(modeLinear L b m).smulRight (A m)‖ ≤ ‖modeLinear L b m‖ * ‖A m‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm]
    gcongr
    exact (modeLinear L b m).le_opNorm v
  intro d
  obtain ⟨C,hC,h⟩ := hA (d+1)
  let M := ((k : ℝ)+1) * phaseBound L b
  have hM : 0 ≤ M := mul_nonneg (by positivity) (phaseBound_nonneg L b)
  refine ⟨M*C,mul_nonneg hM hC,fun m => ?_⟩
  have h₁ := norm_alternatizeUncurryFin_le ((modeLinear L b m).smulRight (A m))
  have h₂ := modeLinear_norm_le L b m
  have hnon := pow_nonneg (height_pos m).le d
  change freqHeight m ^ d * ‖alternatizeUncurryFin ((modeLinear L b m).smulRight (A m))‖ ≤ M*C
  calc
    _ ≤ freqHeight m ^ d * (((k : ℝ)+1) * ‖(modeLinear L b m).smulRight (A m)‖) := mul_le_mul_of_nonneg_left h₁ hnon
    _ ≤ freqHeight m ^ d * (((k : ℝ)+1) * ((phaseBound L b * freqHeight m) * ‖A m‖)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          ((hnorm m).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) (by positivity)) hnon
    _ = M * (freqHeight m ^ (d+1) * ‖A m‖) := by rw [pow_succ]; dsimp [M]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h m) hM

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- The frequency symbol of the actual exterior derivative, including its constant mode. -/
theorem exteriorD_formCoeff {k : ℕ} (a : TorusSmoothForm L k) (m : ι → ℤ) :
    formCoeff L b (TorusSmoothForm.exteriorD L k a) m =
      leftWedge (modeLinear L b m) (formCoeff L b a m) := by
  let A := formCoeff L b a
  have hA : RapidDecay A := rapidDecay_torusCoeff L b (smoothCoverCoeff L a)
  let B := fun m => leftWedge (modeLinear L b m) (A m)
  let hB := full_mode_rapid L b A hA
  let T := alternatizeUncurryFinCLM (n := k) ℝ E ℂ
  have h0 := rapidDecay_norm_summable hA
  have h1 : Summable (fun m => ‖modeLinear L b m‖ * ‖A m‖) := by
    simpa only [pow_one] using weighted_phase_summable L b hA 1
  have hs : TorusSmoothForm.exteriorD L k (synthesize L b A hA) = synthesize L b B hB := by
    apply TorusSmoothForm.ext_of_lift
    funext x
    rw [TorusSmoothForm.lift_exteriorD, lift_synthesize, lift_synthesize]
    change T (fderiv ℝ (fun y => ∑' m, term (modeLinear L b m) (A m) y) x) = _
    rw [map_fderiv_series (modeLinear L b) A (modeLinear_re L b) h0 h1 T x]
    apply tsum_congr
    intro m
    exact alternatizeUncurryFin_smul ..
  change _ = B m
  have hre : synthesize L b A hA = a := synthesize_fourier_coeff L b a
  rw [← hre, hs, coeff_synthesize]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem exact_zero_mode {k : ℕ} (a : TorusSmoothForm L k) :
    formCoeff L b (TorusSmoothForm.exteriorD L k a) (0 : ι → ℤ) = 0 := by
  rw [exteriorD_formCoeff, modeLinear_zero]
  ext v
  rw [leftWedge_apply]
  simp

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem formCoeff_mean {k : ℕ} (a : TorusSmoothForm L k) :
    formCoeff L b a (0 : ι → ℤ) =
      ∫ x : UnitAddTorus ι, (smoothCoverCoeff L a).toFun ((fourierCoordinateEquiv L b).symm x) := by
  change mFourierCoeff (fun q => (smoothCoverCoeff L a).toFun ((fourierCoordinateEquiv L b).symm q)) 0 = _
  unfold mFourierCoeff
  rw [show (NormedSpace.complexToReal : NormedSpace ℝ (Alt k E)) =
    (inferInstance : NormedSpace ℝ (Alt k E)) from NormedSpace.restrictScalars_eq ℝ ℂ]
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem formCoeff_mean_sub {k : ℕ} (a c : TorusSmoothForm L k) :
    formCoeff L b (a-c) (0 : ι → ℤ) = formCoeff L b a 0 - formCoeff L b c 0 := by
  let e := fourierCoordinateEquiv L b
  let A := (smoothCoverCoeff L a).toFun
  let C := (smoothCoverCoeff L c).toFun
  have hc (d : TorusSmoothForm L k) :
      Continuous (fun x : UnitAddTorus ι => (smoothCoverCoeff L d).toFun (e.symm x)) := by
    exact (TorusDirectional.original_continuous L _ ((smoothCoverCoeff L d).smooth.of_le (by simp))).comp
      (continuous_equiv_symm L b)
  have hint (d : TorusSmoothForm L k) :
      Integrable (fun x : UnitAddTorus ι => (smoothCoverCoeff L d).toFun (e.symm x)) volume :=
    (hc d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [formCoeff_mean, formCoeff_mean, formCoeff_mean, ← integral_sub (hint a) (hint c)]
  congr 1

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem mean_mkQ_eq_invariant {k : ℕ} (a : torusClosedForms L k) :
    formCoeff L b a.val (0 : ι → ℤ) = (torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a) := by
  let c := (torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a)
  let C : torusClosedForms L k :=
    ⟨TorusSmoothForm.constant L k c, TorusSmoothForm.exteriorD_constant L c⟩
  have h : a-C ∈ torusExactForms L k := by
    apply (Submodule.Quotient.eq (torusExactForms L k)).1
    change (torusExactForms L k).mkQ a = (torusExactForms L k).mkQ C
    rw [show (torusExactForms L k).mkQ C = torusDeRhamClass L k c from
      (torusDeRhamClass_eq_mkQ_constant L c).symm, ← torusDeRhamEquiv_apply]
    exact ((torusDeRhamEquiv L k).apply_symm_apply ((torusExactForms L k).mkQ a)).symm
  suffices he : formCoeff L b (a-C).val (0 : ι → ℤ) = 0 by
    change formCoeff L b (a.val - TorusSmoothForm.constant L k c) (0 : ι → ℤ) = 0 at he
    rw [formCoeff_mean_sub, TorusDolbeaultFourier.formCoeff_constant_zero] at he
    exact sub_eq_zero.mp he
  cases k with
  | zero =>
    rw [torusExactForms_zero, Submodule.mem_bot] at h
    rw [h]
    exact TorusDolbeaultFourier.formCoeff_zero L b _
  | succ k =>
    obtain ⟨η,hη⟩ := (mem_torusExactForms_succ_iff L (a-C)).1 h
    rw [← hη]
    exact exact_zero_mode L b η

variable {n : ℕ} (B : Basis (Fin n) ℂ E) (v : Basis (Fin (n*2)) ℤ L)

/-- The metric volume of the lattice cell in the real frame underlying B. -/
def cellVolume : ℝ := |(realFrame B).det (v.ofZLatticeBasis ℝ L)|

theorem cellVolume_pos : 0 < cellVolume L B v := by
  apply abs_pos.mpr
  have h := (realFrame B).det_mul_det (v.ofZLatticeBasis ℝ L) (realFrame B)
  rw [Basis.det_self] at h
  exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)

/-- Integral of a top form on the oriented fundamental torus, using normalized Haar
and the (positive) volume of the cell. -/
def topIntegral (a : TorusSmoothForm L (n*2)) : ℂ :=
  (cellVolume L B v : ℂ) * (formCoeff L v a 0) (realFrame B)

/-- The integral of a constant top form is its oriented coefficient times the cell volume. -/
theorem topIntegral_constant (a : Alt (n*2) E) :
    topIntegral L B v (TorusSmoothForm.constant L (n*2) a) =
      (cellVolume L B v : ℂ) * a (realFrame B) := by
  rw [topIntegral, TorusDolbeaultFourier.formCoeff_constant_zero]

/-- The torus Stokes identity for actual smooth exact top forms. -/
theorem topIntegral_exact {k : ℕ} (h : k+1=n*2) (a : TorusSmoothForm L k) :
    topIntegral L B v (h ▸ TorusSmoothForm.exteriorD L k a) = 0 := by
  have aux {j : ℕ} (eqn : k+1=j) :
      formCoeff L v (eqn ▸ TorusSmoothForm.exteriorD L k a) (0 : Fin (n*2) → ℤ) = 0 := by
    subst j
    exact exact_zero_mode L v a
  unfold topIntegral
  rw [aux h]
  simp

/-- Oriented integration of a smooth de Rham class in real top degree. -/
def orientedIntegralOnCohom (x : TorusDeRhamCohomology L (n*2)) : ℂ :=
  (cellVolume L B v : ℂ) * ((torusDeRhamEquiv L (n*2)).symm x) (realFrame B)

/-- The class integral is the ordinary top-form integral on every closed representative. -/
theorem orientedIntegralOnCohom_onRep (a : torusClosedForms L (n*2)) :
    orientedIntegralOnCohom L B v ((torusExactForms L (n*2)).mkQ a) =
      topIntegral L B v a.val := by
  unfold orientedIntegralOnCohom topIntegral
  rw [mean_mkQ_eq_invariant L v a]

private def evalAlt {k : ℕ} (w : Fin k → E) : Alt k E →L[ℝ] ℂ :=
  ({toFun := fun a : Alt k E => a w
    map_add' := fun a b => rfl
    map_smul' := fun r a => rfl} : Alt k E →ₗ[ℝ] ℂ).mkContinuous (∏ i, ‖w i‖) (fun a => by
      change ‖a w‖ ≤ _
      exact mul_comm ‖a‖ _ ▸ a.le_opNorm w)

/-- The oriented integral is the scalar Haar integral in lattice coordinates. -/
theorem topIntegral_geometric (a : TorusSmoothForm L (n*2)) :
    topIntegral L B v a =
      (cellVolume L B v : ℂ) * ∫ x : UnitAddTorus (Fin (n*2)),
        (smoothCoverCoeff L a).toFun ((fourierCoordinateEquiv L v).symm x) (realFrame B) := by
  let A := (smoothCoverCoeff L a).toFun
  let e := fourierCoordinateEquiv L v
  have hc : Continuous (fun x : UnitAddTorus (Fin (n*2)) => A (e.symm x)) :=
    (TorusDirectional.original_continuous L A ((smoothCoverCoeff L a).smooth.of_le (by simp))).comp
      (continuous_equiv_symm L v)
  have hh : Integrable (fun x : UnitAddTorus (Fin (n*2)) => A (e.symm x)) volume :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold topIntegral
  rw [formCoeff_mean]
  congr 1
  exact ((evalAlt (realFrame B)).integral_comp_comm hh).symm

section BasisIndependence

variable (C : Basis (Fin n) ℂ E) (w : Basis (Fin (n*2)) ℤ L)

section Measure

variable [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 450000 in
/-- The coordinate cell volume is Mathlib’s lattice covolume in the associated real frame. -/
theorem cellVolume_eq_covolume :
    cellVolume L B v = ZLattice.covolume L (realFrame B).addHaar := by
  let R := realFrame B
  let μ := R.addHaar
  have hμ : μ (ZSpan.fundamentalDomain R) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped R μ)]
    exact R.addHaar_self
  have hr : μ.real (ZSpan.fundamentalDomain R) = 1 := by
    simp [Measure.real,hμ]
  have hc := ZLattice.covolume_eq_det_mul_measureReal L μ v R
  change cellVolume L B v = ZLattice.covolume L μ
  rw [hc, hr, mul_one, cellVolume]
  have hf : (⇑(v.ofZLatticeBasis ℝ L) : Fin (n*2) → E) = ((↑) : L → E) ∘ v :=
    funext (fun i => v.ofZLatticeBasis_apply ℝ L i)
  rw [hf]

end Measure

/-- The oriented top-class integral does not depend on the integral basis used for Haar coordinates. -/
theorem classIntegral_lattice_basis_independent (q : TorusDeRhamCohomology L (n*2)) :
    orientedIntegralOnCohom L B v q = orientedIntegralOnCohom L B w q := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have he : cellVolume L B v = cellVolume L B w :=
    (cellVolume_eq_covolume (L := L) (B := B) (v := v)).trans
      (cellVolume_eq_covolume (L := L) (B := B) (v := w)).symm
  simp only [orientedIntegralOnCohom, he]

omit [FiniteDimensional ℝ E] in
private theorem realFrame_apply_I (i : Fin n) (j : Bool) :
    realFrame B (pairIndex n (i,j)) = Complex.basisOneI (boolToFin j) • B i := by
  have h : finProdFinEquiv.symm (pairIndex n (i,j)) = (i,boolToFin j) :=
    finProdFinEquiv.symm_apply_apply (i,boolToFin j)
  rw [realFrame, Basis.reindex_apply, h, Basis.smulTower'_apply]

omit [FiniteDimensional ℝ E] in
private theorem det_realFrame_pos : 0 < (realFrame B).det (realFrame C) := by
  let f := B.equiv C (Equiv.refl (Fin n))
  have hf : ⇑(realFrame C) = (f.restrictScalars ℝ).toLinearMap ∘ realFrame B := by
    funext j
    obtain ⟨⟨i,b⟩,rfl⟩ := (pairIndex n).surjective j
    rw [realFrame_apply_I C, Function.comp_apply, realFrame_apply_I B]
    change _ = f (Complex.basisOneI (boolToFin b) • B i)
    simp [f]
  rw [hf, Basis.det_comp, Basis.det_self, mul_one]
  change 0 < (f.toLinearMap.restrictScalars ℝ).det
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  rw [← LinearEquiv.coe_det f]
  exact Complex.normSq_pos.mpr (LinearEquiv.det f).ne_zero

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem top_eval_det (R : Basis (Fin (n*2)) ℝ E) (a : Alt (n*2) E)
    (x : Fin (n*2) → E) :
    a x = (R.det x) • a R := by
  let A : E [⋀^Fin (n*2)]→ₗ[ℝ] ℂ :=
    (LinearMap.toSpanSingleton ℝ ℂ (a R)).compAlternatingMap R.det
  have hA : a.toAlternatingMap = A := by
    apply Basis.ext_alternating R
    intro i hi
    let σ : Equiv.Perm (Fin (n*2)) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change a.toAlternatingMap (R ∘ σ) = A (R ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    simp [A, Basis.det_self]
  exact DFunLike.congr_fun hA x

/-- The oriented top-class integral does not depend on the complex frame. -/
theorem classIntegral_frame_independent (q : TorusDeRhamCohomology L (n*2)) :
    orientedIntegralOnCohom L B v q = orientedIntegralOnCohom L C v q := by
  let R := realFrame B
  let S := realFrame C
  let a := (torusDeRhamEquiv L (n*2)).symm q
  have hpos : 0 < R.det S := det_realFrame_pos B C
  have hd := R.det_mul_det S (v.ofZLatticeBasis ℝ L)
  have he : R.det S * cellVolume L C v = cellVolume L B v := by
    simpa only [cellVolume, abs_mul, abs_of_pos hpos] using congrArg abs hd
  change (cellVolume L B v : ℂ) * a R = (cellVolume L C v : ℂ) * a S
  rw [top_eval_det R a S, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  rw [show cellVolume L C v * R.det S = cellVolume L B v by rw [mul_comm, he]]

end BasisIndependence

end

end TruthMines.Core.AlgebraicGeometry.Hodge.TorusIntegration

end
