module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.PadicGaugeMeasure
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.SmoothReductionGroup
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscFiniteIndex
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Ambient Borel compatibility for p-adic Tamagawa normalization

The target is comparison of the existing residue-atlas gauge measure with
a finite translation-invariant measure on the ambient Weierstrass Borel space.
The normalization uses the actual smooth reduction subgroup and index, and the
existing local Euler polynomial. The ambient Borel comparison and measurability of translations are proved
below. The measure comparison specified here is proved in
`TamagawaMeasureComparison`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open MeasureTheory WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open scoped Classical ENNReal

/-- The usual affine chart, with the one point outside it. This representation
is for the Borel structure, not a topology in which infinity is isolated. -/
def nativePointAffineBorelCoordinates {K : Type*} [Field K]
    (W : WeierstrassCurve K) : W.toAffine.Point → PUnit.{1} ⊕ (K × K)
  | .zero => Sum.inl PUnit.unit
  | .some x y _ => Sum.inr (x, y)

theorem nativePointAffineBorelCoordinates_injective {K : Type*} [Field K]
    (W : WeierstrassCurve K) : Function.Injective (nativePointAffineBorelCoordinates W) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · cases hPQ
  · cases hPQ
  · obtain ⟨hx, hy⟩ : x = x' ∧ y = y' := by
      simpa only [nativePointAffineBorelCoordinates, Sum.inr.injEq, Prod.mk.injEq] using hPQ
    subst x'
    subst y'
    rfl

/-- The product-Borel structure of the ordinary affine chart and the Borel
singleton at infinity, independently of the integral residue atlas. -/
@[instance_reducible]
def nativePointAmbientBorel {K : Type*} [Field K] [TopologicalSpace K]
    (W : WeierstrassCurve K) : MeasurableSpace W.toAffine.Point :=
  letI : MeasurableSpace K := borel K
  .comap (nativePointAffineBorelCoordinates W) inferInstance

/-- The local Tamagawa measure assertion, proved in `TamagawaMeasureComparison` on the native p-adic curve.
All existence, subgroup, invariance and atlas comparison requirements
are included in the assertion rather than taken as assumptions. -/
def PadicTamagawaHaarNormalization (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] [W.IsMinimal (integers ℚ_[p])] : Prop :=
  letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  ∃ (E₀ E₁ : AddSubgroup W.toAffine.Point) (μ : Measure W.toAffine.Point),
    (E₀ : Set W.toAffine.Point) = {P | ∃ Q, nativeSmoothSpecializes W P Q} ∧
    (E₁ : Set W.toAffine.Point) = {P | nativeSmoothSpecializes W P 0} ∧
    0 < E₀.index ∧
    MeasurableSet (E₀ : Set W.toAffine.Point) ∧ MeasurableSet (E₁ : Set W.toAffine.Point) ∧
    μ Set.univ < ∞ ∧
    (∀ P, Measurable (fun Q => P + Q) ∧ Measure.map (fun Q => P + Q) μ = μ) ∧
    μ (E₁ : Set W.toAffine.Point) = ENNReal.ofReal ((p : ℝ)⁻¹) ∧
    MeasurableEmbedding (fun P : NativeSmoothDomain W => P.val) ∧
    μ.restrict (E₀ : Set W.toAffine.Point) =
      Measure.map (fun P : NativeSmoothDomain W => P.val) (nativeSmoothGaugeMeasure W valuationIntegerHaar) ∧
    μ Set.univ = (E₀.index : ℝ≥0∞) * ENNReal.ofReal
      (((W.localPolynomial (integers ℚ_[p])).eval₂ (Int.castRingHom ℚ)
        ((p : ℚ)⁻¹) : ℚ) : ℝ)


open MeasureTheory WeierstrassCurve
open scoped Classical

/-- Translation of the actual affine Weierstrass point group is measurable
in its ambient Borel structure, including the identity and opposite-point
branches of addition. -/
theorem measurable_nativePointAmbientTranslate {K : Type*} [NontriviallyNormedField K] [SecondCountableTopology K]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (fun Q : W.toAffine.Point => P + Q) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let repr := nativePointAffineBorelCoordinates W
  have hrepr : Measurable repr := comap_measurable _
  refine measurable_comap_iff.mpr ?_
  cases P with
  | zero =>
    change Measurable (repr ∘ (fun Q : W.toAffine.Point => 0 + Q))
    simpa only [Function.comp_def, zero_add] using hrepr
  | some x y hP =>
    let V := W.toAffine
    let m : K × K → K := fun q => V.slope x q.1 y q.2
    let a : K × K → K := fun q => V.addX x q.1 (m q)
    let b : K × K → K := fun q => V.addY x q.1 y (m q)
    let F : K × K → PUnit.{1} ⊕ (K × K) := fun q =>
      if x = q.1 ∧ y = V.negY q.1 q.2 then Sum.inl PUnit.unit else Sum.inr (a q, b q)
    have heqX : MeasurableSet {q : K × K | x = q.1} := by
      rw [show {q : K × K | x = q.1} = (Prod.fst : K × K → K) ⁻¹' {x} by
        ext q; simp [eq_comm]]
      exact (measurableSet_singleton x).preimage measurable_fst
    have hNeg : Measurable (fun q : K × K => V.negY q.1 q.2) := by
      unfold Affine.negY
      fun_prop
    have heqY : MeasurableSet {q : K × K | y = V.negY q.1 q.2} := by
      rw [show {q : K × K | y = V.negY q.1 q.2} =
        (fun q : K × K => V.negY q.1 q.2) ⁻¹' {y} by ext q; simp [eq_comm]]
      exact (measurableSet_singleton y).preimage hNeg
    have hm : Measurable m := by
      unfold m Affine.slope
      refine Measurable.ite heqX (Measurable.ite heqY measurable_const ?_) ?_ <;>
        (try unfold Affine.negY) <;> fun_prop
    have ha : Measurable a := by
      unfold a Affine.addX
      exact ((((hm.pow_const 2).add (hm.const_mul V.a₁)).sub_const V.a₂).sub_const x).sub measurable_fst
    have hb : Measurable b := by
      unfold b Affine.addY Affine.negAddY Affine.negY
      change Measurable (fun q => -(m q * (a q - x) + y) - V.a₁ * a q - V.a₃)
      exact ((((hm.mul (ha.sub_const x)).add_const y).neg).sub (ha.const_mul V.a₁)).sub_const V.a₃
    have hF : Measurable F :=
      Measurable.ite (heqX.inter heqY) measurable_const (measurable_inr.comp (ha.prodMk hb))
    let F' : PUnit.{1} ⊕ (K × K) → PUnit.{1} ⊕ (K × K) :=
      Sum.elim (fun _ => Sum.inr (x, y)) F
    have hF' : Measurable F' := measurable_const.sumElim hF
    have hformula : repr ∘ (fun Q : W.toAffine.Point => Affine.Point.some x y hP + Q) =
        F' ∘ repr := by
      funext Q
      cases Q with
      | zero =>
        change repr (Affine.Point.some x y hP + (0 : W.toAffine.Point)) = _
        rw [add_zero]
        rfl
      | some z v hQ =>
        change repr (Affine.Point.some x y hP + Affine.Point.some z v hQ) = F (z, v)
        by_cases h : x = z ∧ y = W.toAffine.negY z v
        · rw [Affine.Point.add_of_Y_eq h.1 h.2]
          exact (ite_eq_left h).symm
        · rw [Affine.Point.add_some h]
          exact (ite_eq_right h).symm
    rw [hformula]
    exact hF'.comp hrepr


open MeasureTheory WeierstrassCurve Set

theorem measurableEmbedding_nativePointAffineBorelCoordinates {K : Type*}
    [NontriviallyNormedField K] [SecondCountableTopology K] (W : WeierstrassCurve K) :
    letI : MeasurableSpace K := borel K
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    MeasurableEmbedding (nativePointAffineBorelCoordinates W) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let repr := nativePointAffineBorelCoordinates W
  let V := W.toAffine
  have hleft : Sum.inl ⁻¹' range repr = univ := by
    ext a
    cases a
    simp only [mem_preimage, mem_univ, iff_true]
    exact ⟨Affine.Point.zero, rfl⟩
  have hright : Sum.inr ⁻¹' range repr = {q : K × K | V.Nonsingular q.1 q.2} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨P, hP⟩
      cases P with
      | zero => cases hP
      | some a b h =>
        obtain ⟨rfl, rfl⟩ : a = x ∧ b = y := by
          simpa only [repr, nativePointAffineBorelCoordinates, Sum.inr.injEq, Prod.mk.injEq] using hP
        exact h
    · intro h
      exact ⟨Affine.Point.some x y h, rfl⟩
  have hzero (g : K × K → K) (hg : Continuous g) : MeasurableSet {q | g q = 0} :=
    (measurableSet_singleton 0).preimage hg.measurable
  have hcurve : MeasurableSet {q : K × K | V.Nonsingular q.1 q.2} := by
    simp_rw [Affine.nonsingular_iff', Affine.equation_iff']
    exact (hzero _ (by fun_prop)).inter
      ((hzero _ (by fun_prop)).compl.union (hzero _ (by fun_prop)).compl)
  have hrange : MeasurableSet (range repr) := by
    rw [measurableSet_sum_iff, hleft, hright]
    exact ⟨MeasurableSet.univ, hcurve⟩
  refine ⟨nativePointAffineBorelCoordinates_injective W, comap_measurable _, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  rw [image_preimage_eq_inter_range]
  exact hT.inter hrange

theorem nativeProjectiveSpecializesInfinity_measurable {K : Type*}
    [NontriviallyNormedField K] [SecondCountableTopology K] [IsUltrametricDist K] (W : WeierstrassCurve K) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    MeasurableSet {P | nativeProjectiveSpecializesInfinity W P} := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let C : Set (PUnit.{1} ⊕ K × K) :=
    {v | Sum.elim (fun _ => True) (fun q => 1 < ‖q.2‖ ∧ ‖q.1‖ < ‖q.2‖) v}
  have hC : MeasurableSet C := by
    rw [measurableSet_sum_iff]
    refine ⟨?_, ?_⟩
    · simp [C, Set.preimage]
    · change MeasurableSet {q : K × K | 1 < ‖q.2‖ ∧ ‖q.1‖ < ‖q.2‖}
      exact (measurableSet_lt measurable_const (measurable_snd.norm)).inter
        (measurableSet_lt measurable_fst.norm measurable_snd.norm)
  have h := (measurableEmbedding_nativePointAffineBorelCoordinates W).measurable hC
  convert h using 1
  ext P
  change nativeProjectiveSpecializesInfinity W P ↔ nativePointAffineBorelCoordinates W P ∈ C
  rw [nativeProjectiveSpecializesInfinity_iff W P]
  cases P with
  | zero => rfl
  | some x y hP => exact reduces_infinity_affine_iff

/-- The ordinary t-parameter is Borel on all native points. -/
theorem nativeZ_ambientMeasurable {K : Type*} [NontriviallyNormedField K] [SecondCountableTopology K]
    (W : WeierstrassCurve K) :
    letI : MeasurableSpace K := borel K
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (nativeZ W) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let f : PUnit.{1} ⊕ K × K → K :=
    Sum.elim (fun _ => 0) (fun q => -(q.1 / q.2))
  have hf : Measurable f := measurable_const.sumElim ((measurable_fst.div measurable_snd).neg)
  have h := hf.comp (measurableEmbedding_nativePointAffineBorelCoordinates W).measurable
  convert h using 1
  funext P
  cases P <;> rfl


section SmoothFibers

open TruthMines.Core.NumberTheory.Arith.Local
  (integers mem_integers norm_coe_le_one residue_eq_iff_norm)
open IsLocalRing

variable {K : Type*} [NontriviallyNormedField K] [SecondCountableTopology K] [IsUltrametricDist K] [IsDiscreteValuationRing (integers K)]

local notation "O" => integers K

omit [SecondCountableTopology K] in
private theorem nativeSmoothSpecializes_affine_iff_ball_pair
    (W : WeierstrassCurve K) [W.IsMinimal O]
    {x y : K} {xbar ybar : ResidueField O}
    (hP : W.toAffine.Nonsingular x y) (hQ : (W.reduction O).toAffine.Nonsingular xbar ybar)
    (X₀ Y₀ : O) (hx₀ : residue O X₀ = xbar) (hy₀ : residue O Y₀ = ybar) :
    nativeSmoothSpecializes W (Affine.Point.some x y hP) (Affine.Point.some xbar ybar hQ) ↔
      ‖x - (X₀ : K)‖ < 1 ∧ ‖y - (Y₀ : K)‖ < 1 := by
  constructor
  · rintro ⟨X, Y, hX, hY, hrX, hrY⟩
    have h₁ := residue_eq_iff_norm.mp (hrX.trans hx₀.symm)
    have h₂ := residue_eq_iff_norm.mp (hrY.trans hy₀.symm)
    change ‖(X : K) - (X₀ : K)‖ < 1 at h₁
    change ‖(Y : K) - (Y₀ : K)‖ < 1 at h₂
    rw [hX] at h₁
    rw [hY] at h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨hx, hy⟩
    have hxint : ‖x‖ ≤ 1 := by
      simpa only [sub_add_cancel] using add_norm_bound hx.le (norm_coe_le_one X₀)
    have hyint : ‖y‖ ≤ 1 := by
      simpa only [sub_add_cancel] using add_norm_bound hy.le (norm_coe_le_one Y₀)
    let X : O := ⟨x, mem_integers.mpr hxint⟩
    let Y : O := ⟨y, mem_integers.mpr hyint⟩
    exact ⟨X, Y, rfl, rfl, (residue_eq_iff_norm.mpr hx).trans hx₀,
      (residue_eq_iff_norm.mpr hy).trans hy₀⟩

theorem measurableSet_nativeSmoothSpecializationFiber (W : WeierstrassCurve K)
    [W.IsMinimal O] (Q : (W.reduction O).toAffine.Point) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    MeasurableSet {P | nativeSmoothSpecializes W P Q} := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  cases Q with
  | zero =>
    convert nativeProjectiveSpecializesInfinity_measurable W using 1
    ext P
    exact nativeSmoothSpecializes_zero_iff W P
  | some xbar ybar hQ =>
    obtain ⟨X₀, hx₀⟩ := IsLocalRing.residue_surjective (R := O) xbar
    obtain ⟨Y₀, hy₀⟩ := IsLocalRing.residue_surjective (R := O) ybar
    let S : Set (K × K) := {q | ‖q.1 - (X₀ : K)‖ < 1 ∧ ‖q.2 - (Y₀ : K)‖ < 1}
    have hS : MeasurableSet S := by
      have hx : Continuous (fun q : K × K => ‖q.1 - (X₀ : K)‖) :=
        (continuous_fst.sub continuous_const).norm
      have hy : Continuous (fun q : K × K => ‖q.2 - (Y₀ : K)‖) :=
        (continuous_snd.sub continuous_const).norm
      exact (isOpen_lt hx continuous_const).measurableSet.inter
        (isOpen_lt hy continuous_const).measurableSet
    let C : Set (PUnit.{1} ⊕ K × K) := Sum.inr '' S
    have hC : MeasurableSet C := hS.inr_image
    have h := (measurableEmbedding_nativePointAffineBorelCoordinates W).measurable hC
    convert h using 1
    ext P
    change nativeSmoothSpecializes W P (Affine.Point.some xbar ybar hQ) ↔
      nativePointAffineBorelCoordinates W P ∈ C
    cases P with
    | zero =>
      simp [nativeSmoothSpecializes, nativePointAffineBorelCoordinates, C]
    | some x y hP =>
      rw [nativeSmoothSpecializes_affine_iff_ball_pair W hP hQ X₀ Y₀ hx₀ hy₀]
      change (‖x - (X₀ : K)‖ < 1 ∧ ‖y - (Y₀ : K)‖ < 1) ↔
        Sum.inr (x, y) ∈ Sum.inr '' S
      constructor
      · intro hxy
        exact ⟨(x, y), hxy, rfl⟩
      · rintro ⟨q, hq, heq⟩
        cases Sum.inr_injective heq
        exact hq

theorem measurableSet_nativeSmoothReduction (W : WeierstrassCurve K)
    [W.IsMinimal O] [Finite (W.reduction O).toAffine.Point] :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    MeasurableSet {P | ∃ Q, nativeSmoothSpecializes W P Q} := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  rw [show {P | ∃ Q, nativeSmoothSpecializes W P Q} =
      ⋃ Q : (W.reduction O).toAffine.Point, {P | nativeSmoothSpecializes W P Q} by ext; simp]
  exact MeasurableSet.iUnion (measurableSet_nativeSmoothSpecializationFiber W)


end SmoothFibers


section AmbientAtlas

open scoped Classical

open TruthMines.Core.NumberTheory.Arith.Local (integers)
open IsLocalRing

variable {K : Type*} [NontriviallyNormedField K] [SecondCountableTopology K]
  [IsUltrametricDist K] [CompleteSpace K] [IsDiscreteValuationRing (integers K)]

local notation "O" => integers K

omit [IsUltrametricDist K] [CompleteSpace K] [IsDiscreteValuationRing (integers K)] in
private theorem nativeAffineParameter_ambientMeasurable (W : WeierstrassCurve K) (takeX : Bool) :
    letI : MeasurableSpace K := borel K
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (nativeAffineParameter W takeX) := by
  let : MeasurableSpace K := borel K
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let f : PUnit.{1} ⊕ K × K → K :=
    Sum.elim (fun _ => 0) (fun z => if takeX then z.1 else z.2)
  have hf : Measurable f := by
    apply measurable_const.sumElim
    cases takeX
    · exact measurable_snd
    · exact measurable_fst
  have he : nativeAffineParameter W takeX = f ∘ nativePointAffineBorelCoordinates W := by
    funext P
    cases P <;> rfl
  rw [he]
  exact hf.comp (measurableEmbedding_nativePointAffineBorelCoordinates W).measurable

def nativeSmoothFiberParameter (W : WeierstrassCurve K) [W.IsMinimal O] :
    (W.reduction O).toAffine.Point → W.toAffine.Point → K
  | .zero => nativeZ W
  | .some x y _ =>
    if affineGradientY (W.reduction O) x y ≠ 0 then nativeAffineParameter W true
      else nativeAffineParameter W false

omit [CompleteSpace K] in
private theorem nativeSmoothFiberParameter_measurable (W : WeierstrassCurve K) [W.IsMinimal O]
    (q : (W.reduction O).toAffine.Point) :
    letI : MeasurableSpace K := borel K
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (nativeSmoothFiberParameter W q) := by
  cases q with
  | zero => exact nativeZ_ambientMeasurable W
  | some x y h =>
    let : MeasurableSpace K := borel K
    let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    change Measurable (if affineGradientY (W.reduction O) x y ≠ 0 then nativeAffineParameter W true
      else nativeAffineParameter W false)
    by_cases hh : affineGradientY (W.reduction O) x y ≠ 0
    · rw [ite_eq_left hh]
      exact nativeAffineParameter_ambientMeasurable W true
    · rw [ite_eq_right hh]
      exact nativeAffineParameter_ambientMeasurable W false

omit [SecondCountableTopology K] [CompleteSpace K] [IsDiscreteValuationRing (integers K)] in
private theorem transportedChart_apply {D : Type*} {S T : Set O} (hST : S = T)
    (e : T ≃ D) (t : S) :
    ((Eq.mpr (congrArg (fun U : Set O => U ≃ D) hST) e : S ≃ D) t) =
      e ⟨t.val, hST ▸ t.prop⟩ := by
  cases hST
  rfl

omit [SecondCountableTopology K] in
private theorem nativeSmoothFiberParameter_atlas_apply (W : WeierstrassCurve K)
    [W.IsMinimal O] [W.IsElliptic] (q : (W.reduction O).toAffine.Point)
    (t : {t : O // t ∈ nativeSmoothFiberChartSet W q}) :
    nativeSmoothFiberParameter W q ((nativeSmoothFiberAtlas W q t).val) = (t.val : K) := by
  cases q with
  | zero =>
    exact (nativeSpecializationKernel_parameter W t.val t.prop).exists.choose_spec.2
  | some x y h =>
    let V := W.integralModel O
    let qq := (Affine.Point.some x y h : (W.reduction O).toAffine.Point)
    have HH := ((V.map (residue O)).toAffine.nonsingular_iff' x y).mp h
    by_cases hu : affineGradientY (W.reduction O) x y ≠ 0
    · have hu' : nativeSmoothFiberChartSet W qq = residueFiber x := by
        change (if affineGradientY (W.reduction O) x y ≠ 0 then residueFiber x else residueFiber y) = _
        exact ite_eq_left hu
      let e := (affineYChartEquiv V HH.1 hu).trans (nativeIntegralAffineFiberEquiv W h)
      rw [show nativeSmoothFiberAtlas W qq = Eq.mpr
          (congrArg (fun U : Set O => U ≃ NativeSmoothFiber W qq) hu') e by
        dsimp only [qq]; unfold nativeSmoothFiberAtlas
        simp only [dite_eq_left hu]
        rfl]
      simp only [nativeSmoothFiberParameter, ite_eq_left hu]
      change nativeAffineParameter W true
          ((Eq.mpr _ e : {t : O // t ∈ nativeSmoothFiberChartSet W qq} ≃ NativeSmoothFiber W qq) t).val =
        (t.val : K)
      rw [transportedChart_apply hu']
      rfl
    · have hu' : nativeSmoothFiberChartSet W qq = residueFiber y := by
        change (if affineGradientY (W.reduction O) x y ≠ 0 then residueFiber x else residueFiber y) = _
        exact ite_eq_right hu
      let e := (affineXChartEquiv V HH.1 (HH.2.resolve_right hu)).trans
        (nativeIntegralAffineFiberEquiv W h)
      rw [show nativeSmoothFiberAtlas W qq = Eq.mpr
          (congrArg (fun U : Set O => U ≃ NativeSmoothFiber W qq) hu') e by
        dsimp only [qq]; unfold nativeSmoothFiberAtlas
        simp only [dite_eq_right hu]
        rfl]
      simp only [nativeSmoothFiberParameter, ite_eq_right hu]
      change nativeAffineParameter W false
          ((Eq.mpr _ e : {t : O // t ∈ nativeSmoothFiberChartSet W qq} ≃ NativeSmoothFiber W qq) t).val =
        (t.val : K)
      rw [transportedChart_apply hu']
      rfl


omit [SecondCountableTopology K] in
theorem nativeSmoothFiberParameter_atlas_inv (W : WeierstrassCurve K)
    [W.IsMinimal O] [W.IsElliptic] (q : (W.reduction O).toAffine.Point)
    (P : NativeSmoothFiber W q) :
    ((nativeSmoothFiberAtlas W q).symm P).val.val = nativeSmoothFiberParameter W q P.val := by
  have h := nativeSmoothFiberParameter_atlas_apply W q ((nativeSmoothFiberAtlas W q).symm P)
  rwa [Equiv.apply_symm_apply, eq_comm] at h


/-- A tagged Euclidean code for the raw sum measurable space. This uses
only the tags 0 and 1 and does not equip infinity with an isolated
neighborhood in the elliptic curve itself. -/
private def taggedRawPoint : PUnit.{1} ⊕ K × K → K × (K × K) :=
  Sum.elim (fun _ => (0, (0, 0))) (fun q => (1, q))

omit [IsUltrametricDist K] [IsDiscreteValuationRing (integers K)] in
private theorem taggedRawPoint_measurableEmbedding :
    letI : MeasurableSpace K := borel K
    MeasurableEmbedding (taggedRawPoint (K := K)) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  constructor
  · rintro (a | q) (b | r) he
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · have h : (0 : K) = 1 := congrArg Prod.fst he
      exact (zero_ne_one h).elim
    · have h : (1 : K) = 0 := congrArg Prod.fst he
      exact (one_ne_zero h).elim
    · exact congrArg Sum.inr (congrArg Prod.snd he)
  · exact measurable_const.sumElim (measurable_const.prodMk measurable_id)
  · intro s hs
    let S := Sum.inr ⁻¹' s
    have hS : MeasurableSet S := measurable_inr hs
    let T : Set (K × (K × K)) := {1} ×ˢ S
    have hT : MeasurableSet T := (measurableSet_singleton _).prod hS
    let U : Set (K × (K × K)) := if Sum.inl PUnit.unit ∈ s then {(0, (0, 0))} else ∅
    have hU : MeasurableSet U := by
      dsimp only [U]
      split
      · exact measurableSet_singleton _
      · exact MeasurableSet.empty
    have he : taggedRawPoint '' s = U ∪ T := by
      ext ⟨a,q⟩
      constructor
      · rintro ⟨b,hb,hbr⟩
        cases b with
        | inl c =>
          cases c
          left
          simp only [U, ite_eq_left hb]
          exact hbr.symm
        | inr r =>
          right
          obtain ⟨h1,hq⟩ : (1 : K) = a ∧ r = q := Prod.mk.inj hbr
          exact ⟨h1.symm, hq ▸ hb⟩
      · intro hm
        rcases hm with hU' | hT'
        · by_cases h0 : Sum.inl PUnit.unit ∈ s
          · exact ⟨Sum.inl PUnit.unit, h0, (show (a,q) = (0,(0,0)) by
              simpa only [U, ite_eq_left h0, mem_singleton_iff] using hU').symm⟩
          · simp only [U, ite_eq_right h0, mem_empty_iff_false] at hU'
        · have h1 : a = 1 := hT'.1
          subst a
          exact ⟨Sum.inr q, hT'.2, rfl⟩
    rw [he]
    exact hU.union hT

omit [IsUltrametricDist K] [IsDiscreteValuationRing (integers K)] in
private theorem measurableFiberEquiv_of_inverse_parameter [MeasurableSpace K] [BorelSpace K]
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (i : A → K × (K × K)) (hi : MeasurableEmbedding i)
    (u : B → K) (hu : Measurable u) (hu' : Function.Injective u)
    (hcomap : (inferInstance : MeasurableSpace B) = MeasurableSpace.comap u inferInstance)
    (e : B ≃ A) (hparam : Measurable (u ∘ e.symm)) :
    MeasurableEmbedding e := by
  let E := hi.equivRange
  let : StandardBorelSpace (range i) := hi.measurableSet_range.standardBorel
  have hf : Measurable ((u ∘ e.symm) ∘ E.symm) := hparam.comp E.symm.measurable
  have hfe : MeasurableEmbedding ((u ∘ e.symm) ∘ E.symm) :=
    hf.measurableEmbedding ((hu'.comp e.symm.injective).comp E.symm.injective)
  have hinv : MeasurableEmbedding (u ∘ e.symm) := by
    convert hfe.comp E.measurableEmbedding using 1
    ext x
    exact congrArg (u ∘ e.symm) (E.symm_apply_apply x).symm
  have hmeas : Measurable e := by
    intro s hs
    have he : e ⁻¹' s = u ⁻¹' ((u ∘ e.symm) '' s) := by
      ext x
      constructor
      · intro hx
        exact ⟨e x, hx, congrArg u (e.symm_apply_apply x)⟩
      · rintro ⟨y,hy,hxy⟩
        have heq := hu' hxy
        change e.symm y = x at heq
        have hey := congrArg e heq
        rw [e.apply_symm_apply] at hey
        change e x ∈ s
        rwa [← hey]
    rw [he]
    exact hu (hinv.measurableSet_image' hs)
  refine ⟨e.injective, hmeas, ?_⟩
  intro s hs
  have he : e '' s = e.symm ⁻¹' s := e.image_eq_preimage_symm s
  rw [he]
  have hm : Measurable e.symm := by
    apply measurable_iff_comap_le.mpr
    calc
      _ = (MeasurableSpace.comap u (‹MeasurableSpace K›)).comap e.symm :=
        congrArg (MeasurableSpace.comap e.symm) hcomap
      _ = (‹MeasurableSpace K›).comap (u ∘ e.symm) := MeasurableSpace.comap_comp
      _ ≤ _ := measurable_iff_comap_le.mp hparam
  exact hm hs

theorem nativeSmoothFiberAtlas_ambient_measurableEmbedding
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal O]
    (q : (W.reduction O).toAffine.Point) :
    letI : MeasurableSpace K := borel K
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    letI : MeasurableSpace O := MeasurableSpace.comap Subtype.val (borel K)
    MeasurableEmbedding (fun t : {t : O // t ∈ nativeSmoothFiberChartSet W q} =>
        (nativeSmoothFiberAtlas W q t).val) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let : MeasurableSpace O := MeasurableSpace.comap Subtype.val (borel K)
  let : MeasurableSpace (NativeSmoothFiber W q) :=
    MeasurableSpace.comap (fun P : NativeSmoothFiber W q => P.val) inferInstance
  have hs := measurableSet_nativeSmoothSpecializationFiber W q
  let hsub : MeasurableEmbedding (fun P : NativeSmoothFiber W q => P.val) :=
    MeasurableEmbedding.subtype_coe hs
  let hι := (taggedRawPoint_measurableEmbedding (K := K)).comp
    ((measurableEmbedding_nativePointAffineBorelCoordinates W).comp hsub)
  let e := nativeSmoothFiberAtlas W q
  let u (t : {t : O // t ∈ nativeSmoothFiberChartSet W q}) := (t.val : K)
  have hu : Measurable u := measurable_subtype_coe.comp measurable_subtype_coe
  have hu' : Function.Injective u := Subtype.val_injective.comp Subtype.val_injective
  have hparam : Measurable (u ∘ e.symm) := by
    convert (nativeSmoothFiberParameter_measurable W q).comp hsub.measurable using 1
    funext P
    exact nativeSmoothFiberParameter_atlas_inv W q P
  exact hsub.comp (measurableFiberEquiv_of_inverse_parameter _ hι u hu hu' MeasurableSpace.comap_comp e hparam)


/-- The atlas measure space agrees with the measurable subspace of the
native ambient elliptic curve on the entire smooth reduction locus. -/
theorem nativeSmoothDomain_ambient_measurableEmbedding (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] [Finite (W.reduction O).toAffine.Point] :
    letI : MeasurableSpace K := borel K
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    letI : MeasurableSpace O := MeasurableSpace.comap Subtype.val (borel K)
    MeasurableEmbedding (fun P : NativeSmoothDomain W => P.val) := by
  let : MeasurableSpace K := borel K
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let : MeasurableSpace O := MeasurableSpace.comap Subtype.val (borel K)
  let e := nativeSmoothGlobalAtlas W
  let Q := (W.reduction O).toAffine.Point
  let A (q : Q) := {t : O // t ∈ nativeSmoothFiberChartSet W q}
  let f (t : Sigma A) : W.toAffine.Point := (e t).val
  let g (q : Q) (t : A q) := f ⟨q,t⟩
  have hchart (q : Q) : MeasurableEmbedding (g q) :=
    nativeSmoothFiberAtlas_ambient_measurableEmbedding W q
  have hsplit (s : Set (Sigma A)) : MeasurableSet s ↔
      ∀ q : Q, MeasurableSet (Sigma.mk q ⁻¹' s : Set (A q)) := by
    change @MeasurableSet (Sigma A)
        (⨅ q : Q, MeasurableSpace.map (Sigma.mk q : A q → Sigma A) inferInstance) s ↔ _
    exact MeasurableSpace.measurableSet_iInf
  have hf : MeasurableEmbedding f := by
    refine ⟨Subtype.val_injective.comp e.injective, ?_, ?_⟩
    · intro s hs
      apply (hsplit _).mpr
      intro q
      exact (hchart q).measurable hs
    · intro s hs
      have hfS : f '' s = ⋃ q : Q, g q '' (Sigma.mk q ⁻¹' s : Set (A q)) := by
        ext P
        constructor
        · rintro ⟨⟨q,t⟩,ht,hP⟩
          exact Set.mem_iUnion.mpr ⟨q,t,ht,hP⟩
        · intro h
          obtain ⟨q,t,ht,he⟩ := Set.mem_iUnion.mp h
          exact ⟨⟨q,t⟩,ht,he⟩
      rw [hfS]
      exact MeasurableSet.iUnion (fun q => (hchart q).measurableSet_image' ((hsplit _).mp hs q))
  have he : MeasurableEmbedding e.symm := by
    refine ⟨e.symm.injective, comap_measurable _, ?_⟩
    rintro _ ⟨s,hs,rfl⟩
    rwa [Set.image_preimage_eq_inter_range, e.symm.range_eq_univ, inter_univ]
  convert hf.comp he using 1
  funext P
  exact congrArg Subtype.val (e.apply_symm_apply P).symm

end AmbientAtlas


end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
