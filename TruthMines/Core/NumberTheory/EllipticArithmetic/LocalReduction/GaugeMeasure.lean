module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.SmoothSpecialization
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Sum

/-!
# The local gauge measure of smooth Weierstrass reduction

The disjoint residue charts give a measure on the actual points that
specialize to the smooth locus of the minimal Weierstrass equation. The
measure transports additive Haar on the chart domains. The invariant
differential has absolute chart density one in every smooth residue disk.
With mass one for the valuation ring, each fiber has mass `1/q`, and
the total equals the existing local Euler polynomial at `1/q`.
See Gaitsgory–Lurie, *Weil's Conjecture for Function Fields I*,
Construction 1.2.3.5 and Example 1.2.3.8, applied to the smooth locus.

For arbitrary measurable chart subsets, the measure of their image is the
integral of the displayed gauge coefficient. The measurable structure
is explicitly transported from the atlas.
There is no assertion that the measure extends to invariant Haar
measure on the full elliptic point group, or that its subgroup index
(the local Tamagawa number) has been computed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve Filter Set Metric
open TruthMines.Core.NumberTheory.Arith.Local
  (integers mem_integers residue_eq_zero_iff_norm isUnit_iff_norm)
open scoped Topology Classical

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section AdditiveNormalization

open MeasureTheory IsLocalRing

/-- The maximal ideal occupies one of the additive residue classes in the
normalized measure on the actual valuation ring. -/
private theorem maximalIdeal_normalized_measure
    {R : Type*} [CommRing R] [IsLocalRing R] [MeasurableSpace R] [MeasurableAdd R]
    [Finite (ResidueField R)] (μ : Measure R) [Measure.IsAddLeftInvariant μ]
    (hμ : μ Set.univ = 1)
    (hm : MeasurableSet ((maximalIdeal R : Ideal R) : Set R)) :
    μ ((maximalIdeal R : Ideal R) : Set R) = (Nat.card (ResidueField R) : ENNReal)⁻¹ := by
  let A := (maximalIdeal R).toAddSubgroup
  have hidx : A.index = Nat.card (ResidueField R) := by rw [AddSubgroup.index_eq_card]; rfl
  have hpos : Nat.card (ResidueField R) ≠ 0 := (Nat.card_pos (α := ResidueField R)).ne'
  have : A.FiniteIndex := ⟨hidx.symm ▸ hpos⟩
  have hm' : MeasurableSet (A : Set R) := hm
  have he := A.index_mul_measure hm' μ
  rw [hidx, hμ] at he
  let q : ENNReal := Nat.card (ResidueField R)
  have hq : q ≠ 0 := by
    change (Nat.card (ResidueField R) : ENNReal) ≠ 0
    exact_mod_cast hpos
  have hqtop : q ≠ ⊤ := ENNReal.natCast_ne_top _
  change μ (A : Set R) = q⁻¹
  calc
    μ (A : Set R) = q⁻¹ * (q * μ (A : Set R)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hq hqtop, one_mul]
    _ = q⁻¹ := by rw [show q * μ (A : Set R) = 1 from he, mul_one]


local notation "O" => integers K

def residueFiber {R : Type*} [CommRing R] [IsLocalRing R] (r : ResidueField R) : Set R :=
  {x | residue R x = r}

private theorem residueFiber_normalized {R : Type*} [CommRing R] [IsLocalRing R]
    [MeasurableSpace R] [MeasurableAdd R] [Finite (ResidueField R)]
    (μ : Measure R) [Measure.IsAddLeftInvariant μ] (hμ : μ Set.univ = 1)
    (hm : MeasurableSet ((maximalIdeal R : Ideal R) : Set R)) (r : ResidueField R) :
    MeasurableSet (residueFiber r) ∧ μ (residueFiber r) = (Nat.card (ResidueField R) : ENNReal)⁻¹ := by
  obtain ⟨z,hz⟩ := IsLocalRing.residue_surjective (R := R) r
  have hpre : residueFiber r = (fun x : R => -z+x) ⁻¹' ((maximalIdeal R : Ideal R) : Set R) := by
    ext x
    change residue R x = r ↔ -z+x ∈ maximalIdeal R
    rw [← IsLocalRing.residue_eq_zero_iff, map_add, map_neg, hz]
    simpa only [sub_eq_add_neg, add_comm] using
      (sub_eq_zero (a := residue R x) (b := r)).symm
  rw [hpre]
  exact ⟨measurable_const_add (-z) hm,
    ((measurePreserving_add_left μ (-z)).measure_preimage hm.nullMeasurableSet).trans
      (maximalIdeal_normalized_measure μ hμ hm)⟩

def affineChosenY (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientY (V.map (residue O)) xbar ybar ≠ 0) (x : O) : O :=
  if hx : residue O x = xbar then (affineSmooth_chartY V he hg x hx).exists.choose else 0

def affineChosenX (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientX (V.map (residue O)) xbar ybar ≠ 0) (y : O) : O :=
  if hy : residue O y = ybar then (affineSmooth_chartX V he hg y hy).exists.choose else 0

theorem affineChosenY_spec (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientY (V.map (residue O)) xbar ybar ≠ 0) (x : O) (hx : residue O x = xbar) :
    residue O (affineChosenY V he hg x) = ybar ∧
      V.toAffine.Equation x (affineChosenY V he hg x) := by
  simp only [affineChosenY, dite_eq_left hx]
  exact (affineSmooth_chartY V he hg x hx).exists.choose_spec

theorem affineChosenX_spec (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientX (V.map (residue O)) xbar ybar ≠ 0) (y : O) (hy : residue O y = ybar) :
    residue O (affineChosenX V he hg y) = xbar ∧
      V.toAffine.Equation (affineChosenX V he hg y) y := by
  simp only [affineChosenX, dite_eq_left hy]
  exact (affineSmooth_chartX V he hg y hy).exists.choose_spec

section OnSmoothReduction

variable [IsDiscreteValuationRing (integers K)]
variable [MeasurableSpace (integers K)]


def NativeSmoothFiber (W : WeierstrassCurve K) [W.IsMinimal O]
    (Q : (W.reduction O).toAffine.Point) :=
  { P : W.toAffine.Point // nativeSmoothSpecializes W P Q }

omit [CompleteSpace K] [MeasurableSpace (integers K)] in
theorem nativeSmoothSpecializes_zero_iff (W : WeierstrassCurve K) [W.IsMinimal O]
    (P : W.toAffine.Point) :
    nativeSmoothSpecializes W P 0 ↔ nativeProjectiveSpecializesInfinity W P := by
  cases P <;> rfl

def nativeInfinityChartEquiv (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    {t : O // t ∈ maximalIdeal O} ≃ NativeSmoothFiber W 0 := by
  let P : ∀ t : {t : O // t ∈ maximalIdeal O},
      ∃! p : W.toAffine.Point, nativeProjectiveSpecializesInfinity W p ∧ nativeZ W p = (t.val : K) :=
    fun t => nativeSpecializationKernel_parameter W t t.prop
  let f : {t : O // t ∈ maximalIdeal O} → NativeSmoothFiber W 0 :=
    fun t =>
      ⟨(P t).exists.choose, (nativeSmoothSpecializes_zero_iff W _).mpr (P t).exists.choose_spec.1⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact ((P a).exists.choose_spec.2).symm.trans <|
      (congrArg (fun p : NativeSmoothFiber W 0 => nativeZ W p.val) h).trans (P b).exists.choose_spec.2
  · intro p
    have hp := (nativeSmoothSpecializes_zero_iff W p.val).mp p.prop
    have hs := (nativeChart_small_fixed W ((nativeProjectiveSpecializesInfinity_iff W p.val).mp hp)).1
    let t : O := ⟨nativeZ W p.val,mem_integers.mpr hs.le⟩
    let u : {t : O // t ∈ maximalIdeal O} := ⟨t,
      (IsLocalRing.residue_eq_zero_iff t).mp ((residue_eq_zero_iff_norm (x := t)).mpr hs)⟩
    exact ⟨u, Subtype.ext ((P u).unique (P u).exists.choose_spec ⟨hp,rfl⟩)⟩

def NativeIntegralAffineFiber (V : WeierstrassCurve O) (xbar ybar : ResidueField O) :=
  { xy : O × O // residue O xy.1 = xbar ∧ residue O xy.2 = ybar ∧ V.toAffine.Equation xy.1 xy.2 }

omit [CompleteSpace K] [MeasurableSpace (integers K)]
    [IsDiscreteValuationRing (integers K)] in
theorem nativeIntegralAffineEquation_iff (W : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral O W] (x y : O) :
    (W.integralModel O).toAffine.Equation x y ↔ W.toAffine.Equation (x : K) (y : K) := by
  rw [← affineError_zero_iff, ← affineError_zero_iff]
  have hW : (W.integralModel O).map (algebraMap O K) = W := baseChange_integralModel_eq O W
  have hmap := affineError_map (algebraMap O K) (W.integralModel O) x y
  rw [hW] at hmap
  change _ ↔ affineError W (algebraMap O K x) (algebraMap O K y) = 0
  rw [← hmap, map_eq_zero_iff _ (IsFractionRing.injective O K)]

def nativeIntegralAffineFiberEquiv (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {xbar ybar : ResidueField O}
    (hq : (W.reduction O).toAffine.Nonsingular xbar ybar) :
    NativeIntegralAffineFiber (W.integralModel O) xbar ybar ≃
      NativeSmoothFiber W (.some xbar ybar hq) := by
  let V := W.integralModel O
  let f : NativeIntegralAffineFiber V xbar ybar → NativeSmoothFiber W (.some _ _ hq) :=
    fun p => ⟨.some p.val.1 p.val.2 (nativePoint_nonsingular_of_integral_equation W p.prop.2.2),
      p.val.1,p.val.2,rfl,rfl,p.prop.1,p.prop.2.1⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q heq
    have h := congrArg Subtype.val heq
    change Affine.Point.some (p.val.1 : K) (p.val.2 : K) _ =
      Affine.Point.some (q.val.1 : K) (q.val.2 : K) _ at h
    injection h with hx hy
    exact Subtype.ext (Prod.ext (Subtype.ext hx) (Subtype.ext hy))
  · rintro ⟨P,hP⟩
    cases P with
    | zero => exact hP.elim
    | some x y h =>
      obtain ⟨X,Y,hX,hY,hx,hy⟩ := hP
      have he : V.toAffine.Equation X Y := (nativeIntegralAffineEquation_iff W X Y).mpr <|
        by rw [hX,hY]; exact h.1
      refine ⟨⟨(X,Y),hx,hy,he⟩, Subtype.ext ?_⟩
      change Affine.Point.some (X : K) (Y : K) _ = Affine.Point.some x y h
      cases hX
      cases hY
      rfl

def affineYChartEquiv (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientY (V.map (residue O)) xbar ybar ≠ 0) :
    {x : O // x ∈ residueFiber xbar} ≃ NativeIntegralAffineFiber V xbar ybar where
  toFun x := ⟨(x.val,affineChosenY V he hg x.val), x.prop,
    affineChosenY_spec V he hg x.val x.prop⟩
  invFun p := ⟨p.val.1,p.prop.1⟩
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (affineSmooth_chartY V he hg p.val.1 p.prop.1).unique
      (affineChosenY_spec V he hg p.val.1 p.prop.1) p.prop.2

def affineXChartEquiv (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientX (V.map (residue O)) xbar ybar ≠ 0) :
    {y : O // y ∈ residueFiber ybar} ≃ NativeIntegralAffineFiber V xbar ybar where
  toFun y := ⟨(affineChosenX V he hg y.val,y.val),
    (affineChosenX_spec V he hg y.val y.prop).1, y.prop, (affineChosenX_spec V he hg y.val y.prop).2⟩
  invFun p := ⟨p.val.2,p.prop.2.1⟩
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact (affineSmooth_chartX V he hg p.val.2 p.prop.2.1).unique
      (affineChosenX_spec V he hg p.val.2 p.prop.2.1) ⟨p.prop.1,p.prop.2.2⟩

omit [MeasurableSpace (integers K)] in
def nativeSmoothFiberChartSet (W : WeierstrassCurve K) [W.IsMinimal O] :
    (W.reduction O).toAffine.Point → Set O
  | .zero => (maximalIdeal O : Ideal O)
  | .some xbar ybar _ =>
    if affineGradientY (W.reduction O) xbar ybar ≠ 0 then residueFiber xbar else residueFiber ybar

omit [MeasurableSpace (integers K)] in
def nativeSmoothFiberAtlas (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (Q : (W.reduction O).toAffine.Point) :
    {t : O // t ∈ nativeSmoothFiberChartSet W Q} ≃ NativeSmoothFiber W Q := by
  cases Q with
  | zero => exact nativeInfinityChartEquiv W
  | some xbar ybar h =>
    let V := W.integralModel O
    let hh := ((V.map (residue O)).toAffine.nonsingular_iff' xbar ybar).mp h
    by_cases hy : affineGradientY (W.reduction O) xbar ybar ≠ 0
    · change {t : O // t ∈ (if affineGradientY (W.reduction O) xbar ybar ≠ 0 then
          residueFiber xbar else residueFiber ybar)} ≃ _
      rw [ite_eq_left hy]
      exact (affineYChartEquiv V hh.1 hy).trans (nativeIntegralAffineFiberEquiv W h)
    · change {t : O // t ∈ (if affineGradientY (W.reduction O) xbar ybar ≠ 0 then
          residueFiber xbar else residueFiber ybar)} ≃ _
      rw [ite_eq_right hy]
      exact (affineXChartEquiv V hh.1 (hh.2.resolve_right hy)).trans (nativeIntegralAffineFiberEquiv W h)


/-- Absolute coefficient of the regular gauge differential in the chosen
parameter of each smooth residue chart. It is one on the chart domain
but is defined by the native Jacobian or affine partial derivative. -/
def nativeSmoothChartDensity (W : WeierstrassCurve K) [W.IsMinimal O] :
    (W.reduction O).toAffine.Point → O → ENNReal
  | .zero, t =>
      ENNReal.ofReal ‖(fwJacobian W (t : K)
        (formalDiscW W (normIntegral_of_isIntegral W) (t : K)))⁻¹‖
  | .some xbar ybar h, t =>
    let V := W.integralModel O
    let h' : (V.map (residue O)).toAffine.Nonsingular xbar ybar := h
    let hh := ((V.map (residue O)).toAffine.nonsingular_iff' xbar ybar).mp h'
    if hg : affineGradientY (V.map (residue O)) xbar ybar ≠ 0 then
      ENNReal.ofReal ‖((affineGradientY V t (affineChosenY V hh.1 hg t) : O) : K)⁻¹‖
    else
      let hg' : affineGradientX (V.map (residue O)) xbar ybar ≠ 0 := hh.2.resolve_right hg
      ENNReal.ofReal ‖((affineGradientX V (affineChosenX V hh.1 hg' t) t : O) : K)⁻¹‖

omit [MeasurableSpace (integers K)] in
private theorem nativeSmoothChartDensity_eq_one (W : WeierstrassCurve K) [W.IsMinimal O]
    (q : (W.reduction O).toAffine.Point) {t : O} (ht : t ∈ nativeSmoothFiberChartSet W q) :
    nativeSmoothChartDensity W q t = 1 := by
  cases q with
  | zero =>
    change t ∈ maximalIdeal O at ht
    have ht' : ‖(t : K)‖ < 1 := (residue_eq_zero_iff_norm (x := t)).mp
      ((IsLocalRing.residue_eq_zero_iff t).mpr ht)
    have hw := (formalDiscW_spec W (normIntegral_of_isIntegral W) ht').1
    change ENNReal.ofReal ‖(fwJacobian W (t : K)
      (formalDiscW W (normIntegral_of_isIntegral W) (t : K)))⁻¹‖ = 1
    rw [norm_inv, formalJacobian_norm W (normIntegral_of_isIntegral W) ht' hw,
      inv_one, ENNReal.ofReal_one]
  | some xbar ybar h =>
    let V := W.integralModel O
    let hh := ((V.map (residue O)).toAffine.nonsingular_iff' xbar ybar).mp h
    change t ∈ (if affineGradientY (V.map (residue O)) xbar ybar ≠ 0 then
      residueFiber xbar else residueFiber ybar) at ht
    unfold nativeSmoothChartDensity
    dsimp only
    by_cases hg : affineGradientY (V.map (residue O)) xbar ybar ≠ 0
    · rw [ite_eq_left hg] at ht
      rw [dite_eq_left hg]
      have hres : residue O (affineGradientY V t (affineChosenY V hh.1 hg t)) ≠ 0 := by
        change residue O t = xbar at ht
        rwa [affineGradientY_map, ht, (affineChosenY_spec V hh.1 hg t ht).1]
      have hn := isUnit_iff_norm.mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres)
      rw [norm_inv, show ‖((affineGradientY V t (affineChosenY V hh.1 hg t) : O) : K)‖ =
        1 from hn, inv_one, ENNReal.ofReal_one]
    · rw [ite_eq_right hg] at ht
      rw [dite_eq_right hg]
      let hg' : affineGradientX (V.map (residue O)) xbar ybar ≠ 0 := hh.2.resolve_right hg
      have hres : residue O (affineGradientX V (affineChosenX V hh.1 hg' t) t) ≠ 0 := by
        change residue O t = ybar at ht
        rwa [affineGradientX_map, ht, (affineChosenX_spec V hh.1 hg' t ht).1]
      have hn := isUnit_iff_norm.mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres)
      rw [norm_inv, show ‖((affineGradientX V (affineChosenX V hh.1 hg' t) t : O) : K)‖ =
        1 from hn, inv_one, ENNReal.ofReal_one]

private theorem nativeSmoothChartDensity_lintegral (W : WeierstrassCurve K) [W.IsMinimal O]
    (μ : Measure O) (q : (W.reduction O).toAffine.Point) {s : Set O}
    (hs : MeasurableSet s) (hsub : s ⊆ nativeSmoothFiberChartSet W q) :
    (∫⁻ t in s, nativeSmoothChartDensity W q t ∂μ) = μ s := by
  have h : EqOn (nativeSmoothChartDensity W q) (fun _ => 1) s :=
    fun _ ht => nativeSmoothChartDensity_eq_one W q (hsub ht)
  rw [setLIntegral_congr_fun hs h, setLIntegral_const, one_mul]

/-- Gauge-differential volume of the actual residue disk over q. -/
def nativeSmoothFiberVolume (W : WeierstrassCurve K) [W.IsMinimal O] (μ : Measure O)
    (q : (W.reduction O).toAffine.Point) : ENNReal :=
  ∫⁻ t in nativeSmoothFiberChartSet W q, nativeSmoothChartDensity W q t ∂μ

variable [MeasurableAdd (integers K)] [Finite (ResidueField (integers K))]

omit [CompleteSpace K] in
private theorem nativeSmoothFiberChartSet_mass (W : WeierstrassCurve K)
    [W.IsMinimal O] (μ : Measure O) [Measure.IsAddLeftInvariant μ] (hμ : μ Set.univ = 1)
    (hm : MeasurableSet ((maximalIdeal O : Ideal O) : Set O)) (q : (W.reduction O).toAffine.Point) :
    MeasurableSet (nativeSmoothFiberChartSet W q) ∧
      μ (nativeSmoothFiberChartSet W q) = (Nat.card (ResidueField O) : ENNReal)⁻¹ := by
  cases q with
  | zero => exact ⟨hm, maximalIdeal_normalized_measure μ hμ hm⟩
  | some xr yr h =>
    change MeasurableSet (if affineGradientY (W.reduction O) xr yr ≠ 0 then
      residueFiber xr else residueFiber yr) ∧ μ (if affineGradientY (W.reduction O) xr yr ≠ 0 then
      residueFiber xr else residueFiber yr) = _
    split_ifs
    · exact residueFiber_normalized μ hμ hm xr
    · exact residueFiber_normalized μ hμ hm yr


/-- Every smooth specialization fiber, whether or not reduction is good,
has normalized gauge volume 1/q. -/
private theorem nativeSmoothFiberVolume_eq_inverse_card (W : WeierstrassCurve K)
    [W.IsMinimal O] (μ : Measure O) [Measure.IsAddLeftInvariant μ] (hμ : μ Set.univ = 1)
    (hm : MeasurableSet ((maximalIdeal O : Ideal O) : Set O)) (q : (W.reduction O).toAffine.Point) :
    nativeSmoothFiberVolume W μ q = (Nat.card (ResidueField O) : ENNReal)⁻¹ := by
  obtain ⟨hc,hv⟩ := nativeSmoothFiberChartSet_mass W μ hμ hm q
  exact (nativeSmoothChartDensity_lintegral W μ q hc Subset.rfl).trans hv

scoped instance nativeAffinePointFinite {A : Type*} [Field A] [Finite A]
    (V : WeierstrassCurve A) : Finite V.toAffine.Point := by
  let : Fintype {xy : A × A // V.toAffine.Nonsingular xy.1 xy.2} := Fintype.ofFinite _
  let : Fintype (WithZero {xy : A × A // V.toAffine.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Fintype (Option {xy : A × A // V.toAffine.Nonsingular xy.1 xy.2}))
  exact Finite.of_injective _ V.toAffine.nonsingularPointEquiv.injective

def nativeSmoothChartVolume (W : WeierstrassCurve K) [W.IsMinimal O] (μ : Measure O) :
    ENNReal :=
  letI := Fintype.ofFinite (W.reduction O).toAffine.Point
  ∑ Q : (W.reduction O).toAffine.Point, nativeSmoothFiberVolume W μ Q

private theorem nativeSmoothChartVolume_eq_card_div (W : WeierstrassCurve K)
    [W.IsMinimal O] (μ : Measure O) [Measure.IsAddLeftInvariant μ] (hμ : μ Set.univ = 1)
    (hm : MeasurableSet ((maximalIdeal O : Ideal O) : Set O)) :
    nativeSmoothChartVolume W μ =
      (Nat.card (W.reduction O).toAffine.Point : ENNReal) /
        (Nat.card (ResidueField O) : ENNReal) := by
  classical
  unfold nativeSmoothChartVolume
  simp_rw [nativeSmoothFiberVolume_eq_inverse_card W μ hμ hm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  exact congrArg (fun n : ℕ => (n : ENNReal) * (Nat.card (ResidueField O) : ENNReal)⁻¹)
    (@Nat.card_eq_fintype_card (W.reduction O).toAffine.Point (Fintype.ofFinite _)).symm

/-- The normalized smooth-reduction gauge volume on a minimal equation
is the already formalized local Euler factor evaluated at 1/#k. -/
private theorem nativeSmoothChartVolume_eq_localEuler (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal O] (μ : Measure O) [Measure.IsAddLeftInvariant μ] (hμ : μ Set.univ = 1)
    (hm : MeasurableSet ((maximalIdeal O : Ideal O) : Set O)) :
    nativeSmoothChartVolume W μ =
      ENNReal.ofReal (((W.localPolynomial O).eval₂ (Int.castRingHom ℚ)
        ((Nat.card (ResidueField O) : ℚ)⁻¹) : ℚ) : ℝ) := by
  rw [nativeSmoothChartVolume_eq_card_div W μ hμ hm]
  have hΔ : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
  rw [TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler.localEulerPolynomial_inverse_card_eq_smooth_mass_of_isMinimal O W hΔ]
  have hq : (0 : ℝ) < Nat.card (ResidueField O) := by
    exact_mod_cast (Nat.card_pos (α := ResidueField O))
  simp only [Rat.cast_div, Rat.cast_natCast, ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_natCast]


abbrev NativeAtlas (W : WeierstrassCurve K) [W.IsMinimal O] :=
  Σ q : (W.reduction O).toAffine.Point, {t : O // t ∈ nativeSmoothFiberChartSet W q}

omit [MeasurableSpace (integers K)] in
def nativeSmoothGlobalAtlas (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] : NativeAtlas W ≃ NativeSmoothDomain W := by
  let f : NativeAtlas W → NativeSmoothDomain W := fun s =>
    let p := nativeSmoothFiberAtlas W s.1 s.2
    ⟨p.val, ⟨s.1,p.prop⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨q₁,t₁⟩ ⟨q₂,t₂⟩ h
    have h' := congrArg Subtype.val h
    let p₁ := nativeSmoothFiberAtlas W q₁ t₁
    let p₂ := nativeSmoothFiberAtlas W q₂ t₂
    have hP : p₁.val = p₂.val := h'
    have hq := nativeSmoothSpecializes_unique W p₁.prop
      (show nativeSmoothSpecializes W p₁.val q₂ from hP.symm ▸ p₂.prop)
    cases hq
    have hp : nativeSmoothFiberAtlas W q₁ t₁ = nativeSmoothFiberAtlas W q₁ t₂ :=
      Subtype.ext hP
    exact congrArg (Sigma.mk q₁) ((nativeSmoothFiberAtlas W q₁).injective hp)
  · rintro ⟨p,hp⟩
    obtain ⟨q,hq⟩ := hp
    refine ⟨⟨q, (nativeSmoothFiberAtlas W q).symm ⟨p,hq⟩⟩, Subtype.ext ?_⟩
    change (nativeSmoothFiberAtlas W q ((nativeSmoothFiberAtlas W q).symm ⟨p,hq⟩)).val = p
    exact congrArg (fun r : NativeSmoothFiber W q => r.val)
      ((nativeSmoothFiberAtlas W q).apply_symm_apply ⟨p,hq⟩)

instance (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal O] :
    MeasurableSpace (NativeSmoothDomain W) :=
  MeasurableSpace.comap (nativeSmoothGlobalAtlas W).symm inferInstance

omit [MeasurableAdd (integers K)] [Finite (ResidueField (integers K))] in
private theorem nativeSmoothGlobalAtlas_measurable (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] : Measurable (nativeSmoothGlobalAtlas W) := by
  apply measurable_iff_comap_le.mpr
  let e := nativeSmoothGlobalAtlas W
  let m := (inferInstance : MeasurableSpace (NativeAtlas W))
  change (m.comap (e.symm : NativeSmoothDomain W → NativeAtlas W)).comap
    (e : NativeAtlas W → NativeSmoothDomain W) ≤ m
  rw [MeasurableSpace.comap_comp, Equiv.symm_comp_self, MeasurableSpace.comap_id]

omit [CompleteSpace K] [MeasurableAdd (integers K)]
    [Finite (ResidueField (integers K))] in
private theorem nativeAtlas_sigmaMk_measurable (W : WeierstrassCurve K)
    [W.IsMinimal O] (q : (W.reduction O).toAffine.Point) :
    Measurable (fun t : {t : O // t ∈ nativeSmoothFiberChartSet W q} => (⟨q,t⟩ : NativeAtlas W)) := by
  apply measurable_iff_le_map.mpr
  exact iInf_le _ q


/-- The canonical injection of a parameter chart into the native smooth
specialization domain. -/
def nativeSmoothResidueChart (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal O]
    (q : (W.reduction O).toAffine.Point) (t : {t : O // t ∈ nativeSmoothFiberChartSet W q}) :
    NativeSmoothDomain W :=
  nativeSmoothGlobalAtlas W ⟨q,t⟩

omit [MeasurableAdd (integers K)] [Finite (ResidueField (integers K))] in
private theorem nativeSmoothGlobalAtlas_measurableEmbedding (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] : MeasurableEmbedding (nativeSmoothGlobalAtlas W) := by
  let e := nativeSmoothGlobalAtlas W
  refine ⟨e.injective, nativeSmoothGlobalAtlas_measurable W, ?_⟩
  intro s hs
  change @MeasurableSet (NativeSmoothDomain W)
    (MeasurableSpace.comap (e.symm : NativeSmoothDomain W → NativeAtlas W)
      (inferInstance : MeasurableSpace (NativeAtlas W))) (e '' s)
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨s, hs, ?_⟩
  ext p
  constructor
  · intro hp
    exact ⟨e.symm p, hp, e.apply_symm_apply p⟩
  · rintro ⟨x,hx,rfl⟩
    change e.symm (e x) ∈ s
    rwa [e.symm_apply_apply]

private theorem sigmaMk_measurableEmbedding {I : Type*} {A : I → Type*}
    [∀ i, MeasurableSpace (A i)] (q : I) :
    MeasurableEmbedding (Sigma.mk q : A q → Sigma A) := by
  refine ⟨sigma_mk_injective, measurable_iff_le_map.mpr (iInf_le _ q), ?_⟩
  intro s hs
  change @MeasurableSet (Sigma A)
    (⨅ r : I, MeasurableSpace.map (Sigma.mk r : A r → Sigma A) inferInstance) _
  rw [MeasurableSpace.measurableSet_iInf]
  intro r
  change MeasurableSet ((Sigma.mk r : A r → Sigma A) ⁻¹' ((Sigma.mk q : A q → Sigma A) '' s))
  by_cases h : r = q
  · subst r
    rwa [sigma_mk_injective.preimage_image]
  · have hem : (Sigma.mk r : A r → Sigma A) ⁻¹' ((Sigma.mk q : A q → Sigma A) '' s) = ∅ := by
      ext t
      constructor
      · rintro ⟨u,_,he⟩
        exact (h (congrArg Sigma.fst he).symm).elim
      · exact False.elim
    rw [hem]
    exact MeasurableSet.empty

omit [MeasurableAdd (integers K)] [Finite (ResidueField (integers K))] in
/-- Chosen chart injections are embeddings for the measure structure
transported by the disjoint atlas. -/
theorem nativeSmoothResidueChart_measurableEmbedding (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (q : (W.reduction O).toAffine.Point) :
    MeasurableEmbedding (nativeSmoothResidueChart W q) :=
  (nativeSmoothGlobalAtlas_measurableEmbedding W).comp (sigmaMk_measurableEmbedding q)


/-- The gauge measure on the actual smooth-specialization domain: transport
the additive chart measures along the disjoint residue charts.
All of their differential weights are identically one. -/
def nativeSmoothGaugeMeasure (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (μ : Measure O) : Measure (NativeSmoothDomain W) :=
  Measure.sum fun q : (W.reduction O).toAffine.Point =>
    let f := (nativeSmoothGlobalAtlas W) ∘
      (fun t : {t : O // t ∈ nativeSmoothFiberChartSet W q} => (⟨q,t⟩ : NativeAtlas W))
    Measure.map f (Measure.comap Subtype.val μ)


omit [MeasurableAdd (integers K)] [Finite (ResidueField (integers K))] in
/-- On every measurable set within a residue chart, the measure of its
image in the native point domain is the integral of the genuine gauge
density in that chart. No comparison with an ambient point-group
Borel structure is assumed. -/
theorem nativeSmoothGaugeMeasure_chart_image (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (μ : Measure O) (q : (W.reduction O).toAffine.Point)
    (hchart : MeasurableSet (nativeSmoothFiberChartSet W q))
    {s : Set {t : O // t ∈ nativeSmoothFiberChartSet W q}} (hs : MeasurableSet s) :
    nativeSmoothGaugeMeasure W μ (nativeSmoothResidueChart W q '' s) =
      ∫⁻ t in Subtype.val '' s, nativeSmoothChartDensity W q t ∂μ := by
  let C := fun r : (W.reduction O).toAffine.Point => {t : O // t ∈ nativeSmoothFiberChartSet W r}
  let f := nativeSmoothResidueChart W
  let N := fun r => Measure.map (f r) (Measure.comap (fun v : C r => (v : O)) μ)
  let S := f q '' s
  have hmeas : MeasurableSet S := (nativeSmoothResidueChart_measurableEmbedding W q).measurableSet_image.mpr hs
  change Measure.sum N S = _
  rw [Measure.sum_apply _ hmeas, tsum_eq_single q]
  · change Measure.map (f q) _ S = _
    have hf := nativeSmoothResidueChart_measurableEmbedding W q
    have hv := MeasurableEmbedding.subtype_coe hchart
    rw [Measure.map_apply hf.measurable hmeas, hf.injective.preimage_image,
      Measure.comap_apply _ hv.injective (fun t ht => hv.measurableSet_image.mpr ht) _ hs]
    exact (nativeSmoothChartDensity_lintegral W μ q (hv.measurableSet_image.mpr hs)
      (fun _ hz ↦ by obtain ⟨t,_,rfl⟩ := hz; exact t.prop)).symm
  · intro r hr
    change Measure.map (f r) _ S = 0
    rw [Measure.map_apply (nativeSmoothResidueChart_measurableEmbedding W r).measurable hmeas]
    have he : f r ⁻¹' S = ∅ := by
      ext t
      constructor
      · rintro ⟨u,_,hu⟩
        have h :=
          (nativeSmoothGlobalAtlas W).injective
            (show nativeSmoothGlobalAtlas W ⟨q,u⟩ = nativeSmoothGlobalAtlas W ⟨r,t⟩ from hu)
        exact (hr (congrArg Sigma.fst h).symm).elim
      · exact False.elim
    rw [he, measure_empty]


/-- The smooth-locus gauge measure is not merely a point count:
the weighted chart sum is the mass of the actual locally measured points. -/
theorem nativeSmoothGaugeMeasure_univ (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (μ : Measure O) [Measure.IsAddLeftInvariant μ]
    (hμ : μ Set.univ = 1) (hm : MeasurableSet ((maximalIdeal O : Ideal O) : Set O)) :
    nativeSmoothGaugeMeasure W μ Set.univ = nativeSmoothChartVolume W μ := by
  classical
  let : Fintype (W.reduction O).toAffine.Point := Fintype.ofFinite _
  unfold nativeSmoothGaugeMeasure nativeSmoothChartVolume
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  apply Finset.sum_congr rfl
  intro q _
  dsimp only
  have hmeas := (nativeSmoothGlobalAtlas_measurable W).comp (nativeAtlas_sigmaMk_measurable W q)
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
  obtain ⟨hqMeas,hqMass⟩ := nativeSmoothFiberChartSet_mass W μ hμ hm q
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe hqMeas).measurableSet_image.mpr hs)
    _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, hqMass]
  exact (nativeSmoothFiberVolume_eq_inverse_card W μ hμ hm q).symm


omit [MeasurableSpace (integers K)] [MeasurableAdd (integers K)]
    [Finite (ResidueField (integers K))] in
private theorem nativeSmoothGlobalAtlas_reduction (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (s : NativeAtlas W) :
    nativeSmoothReduction W (nativeSmoothGlobalAtlas W s) = s.1 := by
  let p := nativeSmoothFiberAtlas W s.1 s.2
  let P : NativeSmoothDomain W := ⟨p.val,⟨s.1,p.prop⟩⟩
  change nativeSmoothReduction W P = s.1
  exact nativeSmoothSpecializes_unique W P.property.choose_spec p.prop

omit [CompleteSpace K] [MeasurableAdd (integers K)]
    [Finite (ResidueField (integers K))] in
private theorem nativeSigmaFiber_measurable (W : WeierstrassCurve K)
    [W.IsMinimal O] (q : (W.reduction O).toAffine.Point) :
    MeasurableSet {s : NativeAtlas W | s.1 = q} := by
  change @MeasurableSet (NativeAtlas W)
    (⨅ r : (W.reduction O).toAffine.Point,
      MeasurableSpace.map
        (fun t : {t : O // t ∈ nativeSmoothFiberChartSet W r} => (⟨r,t⟩ : NativeAtlas W))
        inferInstance) {s : NativeAtlas W | s.1 = q}
  rw [MeasurableSpace.measurableSet_iInf]
  intro r
  change MeasurableSet {t : {t : O // t ∈ nativeSmoothFiberChartSet W r} | r = q}
  by_cases h : r = q
  · simp [h]
  · simp [h]

omit [MeasurableAdd (integers K)] [Finite (ResidueField (integers K))] in
private theorem nativeSmoothReduction_fiber_measurable (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (q : (W.reduction O).toAffine.Point) :
    MeasurableSet {p : NativeSmoothDomain W | nativeSmoothReduction W p = q} := by
  change @MeasurableSet (NativeSmoothDomain W)
    (MeasurableSpace.comap (nativeSmoothGlobalAtlas W).symm
      (inferInstance : MeasurableSpace (NativeAtlas W))) _
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨{s : NativeAtlas W | s.1 = q}, nativeSigmaFiber_measurable W q, ?_⟩
  ext p
  change ((nativeSmoothGlobalAtlas W).symm p).1 = q ↔ nativeSmoothReduction W p = q
  rw [← nativeSmoothGlobalAtlas_reduction W ((nativeSmoothGlobalAtlas W).symm p),
    Equiv.apply_symm_apply]

theorem nativeSmoothGaugeMeasure_fiber (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (μ : Measure O) [Measure.IsAddLeftInvariant μ]
    (hμ : μ Set.univ = 1) (hm : MeasurableSet ((maximalIdeal O : Ideal O) : Set O))
    (q : (W.reduction O).toAffine.Point) :
    nativeSmoothGaugeMeasure W μ {p : NativeSmoothDomain W | nativeSmoothReduction W p = q} =
      (Nat.card (ResidueField O) : ENNReal)⁻¹ := by
  let A := {p : NativeSmoothDomain W | nativeSmoothReduction W p = q}
  have hA : MeasurableSet A := nativeSmoothReduction_fiber_measurable W q
  let C := fun r : (W.reduction O).toAffine.Point => {t : O // t ∈ nativeSmoothFiberChartSet W r}
  let f := fun (r : (W.reduction O).toAffine.Point) (t : C r) =>
    nativeSmoothGlobalAtlas W ⟨r,t⟩
  have hf (r) : Measurable (f r) :=
    (nativeSmoothGlobalAtlas_measurable W).comp (nativeAtlas_sigmaMk_measurable W r)
  have hpre (r) : (f r) ⁻¹' A = {t : C r | r = q} := by
    ext t
    change nativeSmoothReduction W (nativeSmoothGlobalAtlas W ⟨r,t⟩) = q ↔ r = q
    rw [nativeSmoothGlobalAtlas_reduction W]
  let N := fun r : (W.reduction O).toAffine.Point =>
    Measure.map (f r) (Measure.comap (fun t : C r => (t : O)) μ)
  change Measure.sum N A = _
  rw [Measure.sum_apply _ hA, tsum_eq_single q]
  · change Measure.map (f q) _ A = _
    rw [Measure.map_apply (hf q) hA, hpre]
    simp only [eq_self, Set.ofPred_true]
    obtain ⟨hqMeas,hqMass⟩ := nativeSmoothFiberChartSet_mass W μ hμ hm q
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtype_coe hqMeas).measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, hqMass]
  · intro r h
    change Measure.map (f r) _ A = 0
    rw [Measure.map_apply (hf r) hA, hpre]
    simp [h]

open TopologicalSpace

variable [BorelSpace (integers K)] [CompactSpace (integers K)]
variable [IsTopologicalAddGroup (integers K)]

def valuationIntegerHaar : Measure O :=
  Measure.addHaarMeasure (⊤ : PositiveCompacts O)

instance : Measure.IsAddLeftInvariant (valuationIntegerHaar (K := K)) := by
  unfold valuationIntegerHaar
  infer_instance

omit [IsDiscreteValuationRing (integers K)] [CompleteSpace K]
    [MeasurableAdd (integers K)] [Finite (ResidueField (integers K))] in
/-- The canonical additive Haar measure gives the whole valuation-integer ring mass one. -/
theorem valuationIntegerHaar_univ : valuationIntegerHaar (K := K) Set.univ = 1 := by
  unfold valuationIntegerHaar
  rw [← PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

omit [IsDiscreteValuationRing (integers K)]
    [CompactSpace (integers K)] [IsTopologicalAddGroup (integers K)]
    [CompleteSpace K] [MeasurableAdd (integers K)]
    [Finite (ResidueField (integers K))] in
private theorem valuationMaximalIdeal_measurable :
    MeasurableSet ((maximalIdeal O : Ideal O) : Set O) := by
  have hs : ((maximalIdeal O : Ideal O) : Set O) = {z : O | ‖(z : K)‖ < 1} := by
    ext z
    exact (IsLocalRing.residue_eq_zero_iff z).symm.trans (residue_eq_zero_iff_norm (x := z))
  rw [hs]
  exact (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).measurableSet

/-- The actual smooth specialization fiber has mass q⁻¹ with the
canonical normalization of additive Haar on the integer ring. -/
theorem nativeSmoothGaugeMeasure_fiber_haar (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (q : (W.reduction O).toAffine.Point) :
    nativeSmoothGaugeMeasure W valuationIntegerHaar
      {p : NativeSmoothDomain W | nativeSmoothReduction W p = q} =
      (Nat.card (ResidueField O) : ENNReal)⁻¹ :=
  nativeSmoothGaugeMeasure_fiber W valuationIntegerHaar valuationIntegerHaar_univ
    valuationMaximalIdeal_measurable q


/-- In the canonical integer-Haar normalization, a measurable assignment
in any smooth chart has the advertised differential integral. -/
theorem nativeSmoothGaugeMeasure_chart_image_haar (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (q : (W.reduction O).toAffine.Point)
    {s : Set {t : O // t ∈ nativeSmoothFiberChartSet W q}} (hs : MeasurableSet s) :
    nativeSmoothGaugeMeasure W valuationIntegerHaar (nativeSmoothResidueChart W q '' s) =
      ∫⁻ t in Subtype.val '' s, nativeSmoothChartDensity W q t ∂valuationIntegerHaar :=
  nativeSmoothGaugeMeasure_chart_image W valuationIntegerHaar q
    (nativeSmoothFiberChartSet_mass W valuationIntegerHaar valuationIntegerHaar_univ
      valuationMaximalIdeal_measurable q).1 hs

private theorem nativeSmoothChartVolume_eq_localEuler_haar (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    nativeSmoothChartVolume W valuationIntegerHaar =
      ENNReal.ofReal (((W.localPolynomial O).eval₂ (Int.castRingHom ℚ)
        ((Nat.card (ResidueField O) : ℚ)⁻¹) : ℚ) : ℝ) :=
  nativeSmoothChartVolume_eq_localEuler W valuationIntegerHaar valuationIntegerHaar_univ
    valuationMaximalIdeal_measurable


theorem nativeSmoothGaugeMeasure_eq_localEuler_haar (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    nativeSmoothGaugeMeasure W valuationIntegerHaar Set.univ =
      ENNReal.ofReal (((W.localPolynomial O).eval₂ (Int.castRingHom ℚ)
        ((Nat.card (ResidueField O) : ℚ)⁻¹) : ℚ) : ℝ) := by
  rw [nativeSmoothGaugeMeasure_univ W valuationIntegerHaar valuationIntegerHaar_univ
    valuationMaximalIdeal_measurable]
  exact nativeSmoothChartVolume_eq_localEuler_haar W

end OnSmoothReduction

end AdditiveNormalization

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
