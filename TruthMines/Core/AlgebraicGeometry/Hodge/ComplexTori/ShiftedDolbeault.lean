module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultHomotopy
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.LefschetzWedge

/-! # Nonresonant translated Fourier differential on a complex torus

The scalar Dolbeault complex with a constant unitary connection has a
translated Fourier symbol. A nonintegral phase excludes all resonances,
including the zero integer frequency. Uniformly bounded Koszul insertion
preserves rapid decay. Both the bottom kernel and all positive-degree
cohomology vanish. -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusShiftedDolbeault

noncomputable section
open scoped BigOperators ContDiff
open Classical

section ShiftedDolbeault

open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TorusDolbeaultSymbols TorusDolbeaultModes TorusDolbeaultFourier
open TorusFourierSynthesis TorusFourierWeights TorusModeVector DerivativeTypes
open ContinuousAlternatingMap

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (b : Module.Basis ι ℤ L)

private theorem shiftEta_dir_im (r : ι → ℝ) :
    (realEtaMode L b r (realModeDirection (b.ofZLatticeBasis ℝ L) r)).im =
      Real.pi * realSquares r :=
  im_eta_realModeDirection (b.ofZLatticeBasis ℝ L) r
    (realEtaMode L b r) (realEtaMode_im L b r)

private def shiftContraction (r : ι → ℝ) : E :=
  normalizedContraction (realEtaMode L b r) (realModeDirection (b.ofZLatticeBasis ℝ L) r)

private theorem shiftContraction_eval (r : ι → ℝ) (hr : 0 < realSquares r) :
    realEtaMode L b r (shiftContraction L b r) = 1 := by
  have hn : realEtaMode L b r (realModeDirection (b.ofZLatticeBasis ℝ L) r) ≠ 0 := by
    intro h
    have hi := shiftEta_dir_im L b r
    rw [h,Complex.zero_im] at hi
    exact (ne_of_gt (mul_pos Real.pi_pos hr)) hi.symm
  exact normalizedContraction_eval (realEtaMode L b r) _
    (realEtaMode_antilinear L b r) hn

/-- A lower bound on the shifted frequency distance controls the whole
contracting family uniformly, including arbitrarily large frequencies. -/
private theorem shiftContraction_bound (r : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hr : ε ≤ realSquares r) :
    ‖shiftContraction L b r‖ ≤ (1+ε⁻¹)*basisNormSum (b.ofZLatticeBasis ℝ L)/Real.pi := by
  have hs : 0 < realSquares r := hε.trans_le hr
  have hp : Real.pi * realSquares r ≤ ‖realEtaMode L b r (realModeDirection (b.ofZLatticeBasis ℝ L) r)‖ := by
    rw [← shiftEta_dir_im L b r]
    exact Complex.im_le_norm _
  let B := b.ofZLatticeBasis ℝ L
  have hB : 0 ≤ basisNormSum B := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hK : 0 ≤ (1+ε⁻¹)*basisNormSum B := by positivity
  have hOne : 1 ≤ realSquares r / ε := (le_div_iff₀ hε).2 (by simpa using hr)
  have habs (j : ι) : |r j| ≤ realSquares r * (1+ε⁻¹) := by
    have hsq : (r j)^2 ≤ realSquares r :=
      Finset.single_le_sum (fun i _=>sq_nonneg (r i)) (Finset.mem_univ j)
    have hn : |r j| ≤ (r j)^2+1 := by nlinarith [sq_nonneg (|r j|-1/2),sq_abs (r j)]
    calc
      _ ≤ realSquares r+1 := by linarith
      _ ≤ realSquares r+realSquares r/ε := add_le_add_right hOne _
      _ = _ := by ring
  have hd : ‖realModeDirection B r‖ ≤ realSquares r*((1+ε⁻¹)*basisNormSum B) := by
    calc
      _ ≤ (realSquares r*(1+ε⁻¹))*basisNormSum B :=
        realModeDirection_norm_le_of B r _ habs
      _ = _ := by ring
  exact norm_normalizedContraction_le (realEtaMode L b r) (realModeDirection B r) hs hK hd hp

/-- A single nonintegral phase coordinate excludes resonance and gives a
strict lower bound for all translated integral frequencies. -/
public theorem shift_gap (α : ι → ℝ) (j : ι) (hn : ∀ m : ℤ, α j ≠ (m : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ι → ℤ, ε ≤ realSquares (fun i => (m i : ℝ)+α i) := by
  let z := ⌊α j⌋
  let a := α j-(z:ℝ)
  have h0 : 0 < a := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hn z)))
  have h1 : a < 1 := by
    change Int.fract (α j)<1
    exact Int.fract_lt_one _
  let δ := min a (1-a)
  have hδ : 0 < δ := lt_min h0 (sub_pos.mpr h1)
  refine ⟨δ^2,sq_pos_of_pos hδ,fun m=>?_⟩
  have he : (m j : ℝ)+α j = ((m j+z : ℤ):ℝ)+a := by push_cast; dsimp [a]; ring
  have hm : δ ≤ |(m j : ℝ)+α j| := by
    rw [he]
    by_cases hz : 0 ≤ m j+z
    · have hzr : (0:ℝ) ≤ ((m j+z : ℤ):ℝ) := by exact_mod_cast hz
      exact (min_le_left _ _).trans (le_trans (by linarith) (le_abs_self _))
    · have hz' : m j+z ≤ -1 := by omega
      have hzr : ((m j+z : ℤ):ℝ) ≤ -1 := by exact_mod_cast hz'
      exact (min_le_right _ _).trans (le_trans (by linarith) (neg_le_abs _))
  have hsq : δ^2 ≤ ((m j : ℝ)+α j)^2 := by
    rw [← sq_abs ((m j : ℝ)+α j)]
    exact pow_le_pow_left₀ hδ.le hm _
  exact hsq.trans (Finset.single_le_sum (fun i _=>sq_nonneg ((m i:ℝ)+α i)) (Finset.mem_univ j))

variable {k : ℕ}

/-- The Koszul contracting identity for a nonresonant translated frequency. -/
private theorem shiftedKoszul (r : ι → ℝ) (hr : 0 < realSquares r) (a : Alt (k+1) E) :
    antiInterior (shiftContraction L b r) (leftWedge (realEtaMode L b r) a) +
      leftWedge (realEtaMode L b r) (antiInterior (shiftContraction L b r) a) = a := by
  rw [antiInterior_koszul (realEtaMode L b r) (realEtaMode_I L b r),
    shiftContraction_eval L b r hr, one_smul]

/-- The translated mode contraction preserves rapid decay, using the uniform
lower bound rather than a bound depending on the individual mode. -/
private theorem shiftedRapid (α : ι → ℝ) {ε : ℝ} (hε : 0<ε)
    (hgap : ∀ m : ι → ℤ, ε ≤ realSquares (fun i=>(m i:ℝ)+α i))
    (a : (ι→ℤ)→Alt (k+1) E) (ha : RapidDecay a) :
    RapidDecay (fun m=>antiInterior (shiftContraction L b (fun i=>(m i:ℝ)+α i)) (a m)) := by
  let R := (1+ε⁻¹)*basisNormSum (b.ofZLatticeBasis ℝ L)/Real.pi
  have hR : 0 ≤ R := (norm_nonneg _).trans (shiftContraction_bound L b _ hε (hgap 0))
  exact rapidDecay_boundedInsertion
    (fun m => shiftContraction L b (fun i => (m i : ℝ)+α i))
    R hR (fun m => shiftContraction_bound L b _ hε (hgap m)) a ha

end ShiftedDolbeault

section ShiftedDolbeaultActual

open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TorusDolbeaultSymbols TorusDolbeaultModes TorusDolbeaultFourier TorusLefschetzWedge TorusDolbeault
open TorusFourierSynthesis TorusFourierWeights TorusModeVector DerivativeTypes ExponentialSeries TorusFourierCoefficients
open ContinuousAlternatingMap TorusFourierCoordinates TorusFourierCharacters UnitAddTorus MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (b : Module.Basis ι ℤ L) {k : ℕ}

private theorem shiftEta_shift (α : ι → ℝ) (m : ι → ℤ) :
    realEtaMode L b (fun i=>(m i:ℝ)+α i) = etaMode L b m+realEtaMode L b α := by
  have hp : realModeLinear L b (fun i=>(m i:ℝ)+α i)=modeLinear L b m+realModeLinear L b α := by
    ext x
    apply Complex.ext
    · simp only [_root_.add_apply,Complex.add_re,realModeLinear_re,modeLinear_re,add_zero]
    · simp only [_root_.add_apply,Complex.add_im,realModeLinear_im,modeLinear_im,realModeReal_apply,modeReal_apply,
        Module.Basis.equivFun_apply,Module.Basis.coord_apply,add_mul,Finset.sum_add_distrib,mul_add]
  rw [realEtaMode,etaMode,hp,realEtaMode]
  ext x
  simp [minusPart,smul_eq_mul]
  ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem leftWedge_covector_add (u v : E →L[ℝ] ℂ) (a : Alt k E) :
    leftWedge (u+v) a = leftWedge u a+leftWedge v a := by
  ext w
  simp only [leftWedge_apply,_root_.add_apply,ContinuousAlternatingMap.add_apply,add_mul,smul_add,
    Finset.sum_add_distrib]

-- Work directly with the existing normalized Haar coefficients rather
-- than synthesizing the constant wedge term a second time.
private theorem formCoeff_coordinate_continuous (a : TorusSmoothForm L k) :
    Continuous (fun y : UnitAddTorus ι =>
      (smoothCoverCoeff L a).toFun ((fourierCoordinateEquiv L b).symm y)) :=
  (TorusDirectional.original_continuous L (smoothCoverCoeff L a).toFun
    ((smoothCoverCoeff L a).smooth.of_le (by simp))).comp (continuous_equiv_symm L b)

private theorem formCoeff_add (a c : TorusSmoothForm L k) (m : ι → ℤ) :
    formCoeff L b (a+c) m = formCoeff L b a m + formCoeff L b c m := by
  let f := fun y : UnitAddTorus ι =>
    (smoothCoverCoeff L a).toFun ((fourierCoordinateEquiv L b).symm y)
  let g := fun y : UnitAddTorus ι =>
    (smoothCoverCoeff L c).toFun ((fourierCoordinateEquiv L b).symm y)
  have h (y : UnitAddTorus ι) :
      (smoothCoverCoeff L (a+c)).toFun ((fourierCoordinateEquiv L b).symm y) = f y + g y := by
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective
      (s := L.toAddSubgroup) ((fourierCoordinateEquiv L b).symm y)
    dsimp [f,g]
    rw [← hx]
    simpa only [smoothCoverCoeff,TorusSmoothForm.lift_apply,Pi.add_apply] using
      congrFun (TorusSmoothForm.lift_add a c) x
  change mFourierCoeff (fun y => (smoothCoverCoeff L (a+c)).toFun
    ((fourierCoordinateEquiv L b).symm y)) m = mFourierCoeff f m + mFourierCoeff g m
  rw [funext h]
  unfold mFourierCoeff
  rw [show (NormedSpace.complexToReal : NormedSpace ℝ (Alt k E)) =
    (inferInstance : NormedSpace ℝ (Alt k E)) from NormedSpace.restrictScalars_eq ℝ ℂ]
  simp_rw [smul_add]
  exact MeasureTheory.integral_add
    (((mFourier (-m)).continuous.smul (formCoeff_coordinate_continuous L b a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((mFourier (-m)).continuous.smul (formCoeff_coordinate_continuous L b c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private theorem formCoeff_wedgeOneForm (ξ : E →L[ℝ] ℂ)
    (a : TorusSmoothForm L k) (m : ι→ℤ) :
    formCoeff L b (wedgeOneForm L ξ a) m = leftWedge ξ (formCoeff L b a m) := by
  let f := fun y : UnitAddTorus ι =>
    (smoothCoverCoeff L a).toFun ((fourierCoordinateEquiv L b).symm y)
  have h (y : UnitAddTorus ι) :
      (smoothCoverCoeff L (wedgeOneForm L ξ a)).toFun ((fourierCoordinateEquiv L b).symm y) =
        leftWedgeCLM ξ (f y) := by
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective
      (s := L.toAddSubgroup) ((fourierCoordinateEquiv L b).symm y)
    dsimp [f]
    rw [← hx]
    rw [leftWedgeCLM_apply]
    simpa only [smoothCoverCoeff,TorusSmoothForm.lift_apply] using
      congrFun (lift_wedgeOneForm L ξ a) x
  change mFourierCoeff (fun y => (smoothCoverCoeff L (wedgeOneForm L ξ a)).toFun
    ((fourierCoordinateEquiv L b).symm y)) m = leftWedge ξ (mFourierCoeff f m)
  rw [funext h,fourierCoeff_map f (formCoeff_coordinate_continuous L b a) m,leftWedgeCLM_apply]

/-- The actual scalar Dolbeault differential after passing from unitary
quasiperiodic functions to periodic forms using the exponential character.
Its Dolbeault interpretation is on input forms of pure holomorphic degree
`p`; on arbitrary smooth forms this is the raw projected-derivative plus
constant-wedge operator. The coefficient, type and exactness theorems
state the pure-weight hypothesis explicitly. -/
public def shiftedDifferential (α : ι→ℝ) (p : ℕ) (a : TorusSmoothForm L k) :=
  dTypeMinus p a+wedgeOneForm L (realEtaMode L b α) a

public theorem shiftedDifferential_coeff (α : ι→ℝ) (p : ℕ) (hp : p≤k)
    (a : TorusSmoothForm L k) (ha : a∈torusPureForms L p) (m : ι→ℤ) :
    formCoeff L b (shiftedDifferential L b α p a) m =
      leftWedge (realEtaMode L b (fun i=>(m i:ℝ)+α i)) (formCoeff L b a m) := by
  rw [shiftedDifferential,formCoeff_add,coeff_dbar L b p hp a ha,
    formCoeff_wedgeOneForm,shiftEta_shift,leftWedge_covector_add]

/-- A genuine closed form for a nonresonant flat character connection is
exact. The primitive is a smooth Fourier synthesis with bounded contraction
at every translated mode. -/
public theorem shifted_exact (α : ι→ℝ) (j : ι) (hn : ∀ m:ℤ,α j≠(m:ℝ))
    (p : ℕ) (hp : p≤k) (a : TorusSmoothForm L (k+1)) (ha : a∈torusPureForms L p)
    (hz : shiftedDifferential L b α p a=0) :
    ∃ c : TorusSmoothForm L k, c∈torusPureForms L p ∧ shiftedDifferential L b α p c=a := by
  obtain ⟨ε,hε,hgap⟩ := shift_gap α j hn
  let A := formCoeff L b a
  let C (m : ι→ℤ) := antiInterior (shiftContraction L b (fun i=>(m i:ℝ)+α i)) (A m)
  have hC : RapidDecay C := shiftedRapid L b α hε hgap A (formCoeff_rapid L b a)
  have hw : ∀ m,K (C m)=weight k p • C m := fun m=>antiInterior_weight _ _ (coeff_pure L b p a ha m) _
  refine ⟨synthesize L b C hC,synthesize_pure L b p C hC hw,?_⟩
  have hZ (m : ι→ℤ) : leftWedge (realEtaMode L b (fun i=>(m i:ℝ)+α i)) (A m)=0 := by
    rw [← shiftedDifferential_coeff L b α p (hp.trans (Nat.le_succ k)) a ha m,hz,formCoeff_zero]
  have hQ (m : ι→ℤ) : leftWedge (realEtaMode L b (fun i=>(m i:ℝ)+α i)) (C m)=A m := by
    have h := shiftedKoszul L b _ (hε.trans_le (hgap m)) (A m)
    rw [hZ] at h
    have hz' : antiInterior (shiftContraction L b (fun i=>(m i:ℝ)+α i)) (0 : Alt (k+2) E)=0 := by
      ext v
      simp [antiInterior]
    rw [hz',zero_add] at h
    exact h
  have hcoeff (m : ι→ℤ) :
      formCoeff L b (shiftedDifferential L b α p (synthesize L b C hC)) m =
        formCoeff L b a m := by
    rw [shiftedDifferential_coeff L b α p hp _ (synthesize_pure L b p C hC hw),
      coeff_synthesize,hQ]
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [← synthesize_fourier_coeff L b (shiftedDifferential L b α p (synthesize L b C hC)),
    lift_synthesize,← synthesize_fourier_coeff L b a,lift_synthesize]
  exact tsum_congr (fun m => by
    change term (modeLinear L b m)
      (formCoeff L b (shiftedDifferential L b α p (synthesize L b C hC)) m) x =
        term (modeLinear L b m) (formCoeff L b a m) x
    rw [hcoeff])

private theorem shiftedKoszul_bottom (r : ι → ℝ) (hr : 0 < realSquares r)
    (p : ℕ) (a : Alt p E) (ha : K a = weight p p • a) :
    antiInterior (shiftContraction L b r) (leftWedge (realEtaMode L b r) a) = a := by
  rw [antiInterior_koszul_bottom (realEtaMode L b r) (realEtaMode_I L b r),
    shiftContraction_eval L b r hr, one_smul]
  exact ha

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem form_eq_zero_of_coeff (a : TorusSmoothForm L k)
    (h : ∀ m, formCoeff L b a m = 0) : a = 0 := by
  apply TorusSmoothForm.ext_of_lift
  rw [← synthesize_fourier_coeff L b a, lift_synthesize, TorusSmoothForm.lift_zero]
  funext x
  change (∑' m, term (modeLinear L b m) (formCoeff L b a m) x) = 0
  simp [h, term]

/-- At nonresonant phase, the bottom antiholomorphic degree has zero kernel. -/
public theorem shifted_bottom_zero (α : ι → ℝ) (j : ι)
    (hn : ∀ m : ℤ, α j ≠ (m : ℝ)) (p : ℕ)
    (a : TorusSmoothForm L p) (ha : a ∈ torusPureForms L p)
    (hz : shiftedDifferential L b α p a = 0) : a = 0 := by
  obtain ⟨ε,hε,hgap⟩ := shift_gap α j hn
  apply form_eq_zero_of_coeff L b a
  intro m
  have hZ : leftWedge (realEtaMode L b (fun i => (m i : ℝ) + α i)) (formCoeff L b a m) = 0 := by
    rw [← shiftedDifferential_coeff L b α p (le_refl _) a ha m, hz, formCoeff_zero]
  have he := shiftedKoszul_bottom L b _ (hε.trans_le (hgap m)) p (formCoeff L b a m)
    (coeff_pure L b p a ha m)
  rw [hZ] at he
  have hzero : antiInterior (shiftContraction L b (fun i => (m i : ℝ) + α i))
      (0 : Alt (p+1) E) = 0 := by
    ext v
    simp [antiInterior]
  rw [hzero] at he
  exact he.symm

/-- The shifted differential preserves holomorphic weight. -/
public theorem shiftedDifferential_pure (α : ι → ℝ) (p : ℕ) (hp : p ≤ k)
    (a : TorusSmoothForm L k) (ha : a ∈ torusPureForms L p) :
    shiftedDifferential L b α p a ∈ torusPureForms L p := by
  have hw := (mem_torusPureForms_iff L p a).1 ha
  have hW : wedgeOneForm L (realEtaMode L b α) a ∈ torusPureForms L p := by
    apply (mem_torusPureForms_iff L p _).2
    intro x
    rw [lift_wedgeOneForm, realEtaMode]
    change K (leftWedge (minusPart (realModeLinear L b α)) (a.lift x)) =
      weight (k+1) p • leftWedge (minusPart (realModeLinear L b α)) (a.lift x)
    rw [← boundedWeight_wedgeOne p hp (realModeLinear L b α) _ (hw x), boundedWeight_eq]
    exact (K_split (leftWedge (realModeLinear L b α) (a.lift x))).2 p
  exact (torusPureForms L p).add_mem
    ((mem_torusPureForms_iff L p _).2 (dTypeMinus_weight p a)) hW

/-- The actual shifted differential squares to zero in every type. -/
public theorem shiftedDifferential_squared (α : ι → ℝ) (p : ℕ) (hp : p ≤ k)
    (a : TorusSmoothForm L k) (ha : a ∈ torusPureForms L p) :
    shiftedDifferential L b α p (shiftedDifferential L b α p a) = 0 := by
  apply form_eq_zero_of_coeff L b _
  intro m
  rw [shiftedDifferential_coeff L b α p (hp.trans (Nat.le_succ k)) _
    (shiftedDifferential_pure L b α p hp a ha) m,
    shiftedDifferential_coeff L b α p hp a ha m, leftWedge_self]

end ShiftedDolbeaultActual

end
end TruthMines.Core.AlgebraicGeometry.Hodge.TorusShiftedDolbeault
