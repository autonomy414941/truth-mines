module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeDecomposition
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Tactic.Module

/-!
# Smooth Dolbeault differential on a complex torus

The differential is the `(p,q+1)` part of the exterior derivative of the
actual smooth `(p,q)` form in the natural parallel tangent frame of the
quotient. These are not coefficient arrays or an abstract replacement
complex. The bidegree identities and square-zero property are proved.
-/

namespace TruthMines.Core.Geometry.Hodge

namespace DerivativeTypes

open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open scoped ContDiff

noncomputable section

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- Holomorphic part of a real-linear map of the complex tangent spaces. -/
public def plusPart (B : E →L[ℝ] F) : E →L[ℝ] F :=
  (1/2 : ℂ) • (B - Complex.I • B.comp (Slots.J E))

/-- Antiholomorphic part of a real-linear map of the complex tangent spaces. -/
@[expose]
public def minusPart (B : E →L[ℝ] F) : E →L[ℝ] F :=
  (1/2 : ℂ) • (B + Complex.I • B.comp (Slots.J E))

theorem plusPart_J (B : E →L[ℝ] F) (v : E) :
    plusPart B (Complex.I • v) = Complex.I • plusPart B v := by
  have hI : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [plusPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, Slots.J_apply, hI, map_neg,
    smul_neg, sub_neg_eq_add, smul_sub, smul_smul]
  module_nf
  rw [Complex.I_sq]
  module

/-- The antiholomorphic part reverses the imaginary unit. -/
public theorem minusPart_J (B : E →L[ℝ] F) (v : E) :
    minusPart B (Complex.I • v) = -Complex.I • minusPart B v := by
  have hI : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [minusPart, smul_apply, add_apply, ContinuousLinearMap.comp_apply, Slots.J_apply, hI,
    map_neg, smul_neg, smul_add, smul_smul]
  module_nf
  rw [Complex.I_sq]
  module

/-- The holomorphic and antiholomorphic parts recover the original map. -/
public theorem sum_parts (B : E →L[ℝ] F) : plusPart B + minusPart B = B := by
  ext v
  simp only [plusPart, minusPart, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    Slots.J_apply]
  module

/-- Decompose complex scalar multiplication into two real components. -/
public theorem complex_smul_components (c : ℂ) (z : E) :
    c • z = c.re • z + c.im • (Complex.I • z) := by
  calc
    _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • z :=
      congrArg (fun d : ℂ => d • z) (Complex.re_add_im c).symm
    _ = _ := by
      rw [add_smul, mul_smul]
      have hr : (c.re : ℂ) • z = c.re • z := algebraMap_smul ℂ c.re z
      have hi : (c.im : ℂ) • (Complex.I • z) = c.im • (Complex.I • z) :=
        algebraMap_smul ℂ c.im (Complex.I • z)
      rw [hr, hi]

theorem plusPart_complex_smul (B : E →L[ℝ] F) (c : ℂ) (v : E) :
    plusPart B (c • v) = c • plusPart B v := by
  rw [complex_smul_components c v, map_add, map_smul, map_smul, plusPart_J]
  exact (complex_smul_components c (plusPart B v)).symm

/-- The antiholomorphic part is complex-antilinear. -/
public theorem minusPart_complex_smul (B : E →L[ℝ] F) (c : ℂ) (v : E) :
    minusPart B (c • v) = (starRingEnd ℂ) c • minusPart B v := by
  rw [complex_smul_components c v, map_add, map_smul, map_smul, minusPart_J]
  simpa only [Complex.conj_re, Complex.conj_im, neg_smul, smul_neg, neg_one_smul] using
    (complex_smul_components ((starRingEnd ℂ) c) (minusPart B v)).symm

variable {k : ℕ}

theorem fderiv_preserves_hodge_weight (a : E → Alt k E) (p : ℕ) (x v : E)
    (ha : DifferentiableAt ℝ a x)
    (hK : ∀ y : E, K (a y) = weight k p • a y) :
    K (fderiv ℝ a x v) = weight k p • fderiv ℝ a x v := by
  let A : Alt k E →L[ℝ] Alt k E := KCLM.restrictScalars ℝ
  let B : Alt k E →L[ℝ] Alt k E :=
    (weight k p • ContinuousLinearMap.id ℂ (Alt k E)).restrictScalars ℝ
  have he : (A ∘ a) = (B ∘ a) := by
    funext y
    simpa only [Function.comp_apply, A, B, ContinuousLinearMap.coe_restrictScalars',
      KCLM_apply, smul_apply, ContinuousLinearMap.id_apply] using hK y
  have hA := (A.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  have hB := (B.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  rw [he, hB] at hA
  have hv := congrArg (fun C : E →L[ℝ] Alt k E => C v) hA.symm
  simpa only [A, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    KCLM_apply, smul_apply, ContinuousLinearMap.id_apply] using hv

omit [IsScalarTower ℝ ℂ E] in
theorem alternatize_rotationCharacter (B : E →L[ℝ] Alt k E) (r s : ℂ)
    (hB : ∀ (z : E) (t : ℝ), B (Complex.exp (t • Complex.I) • z) =
      Complex.exp (t • r) • B z)
    (hvalues : ∀ (z : E) (v : Fin k → E) (t : ℝ), B z (rotateSlots v t) =
      Complex.exp (t • s) * B z v)
    (v : Fin (k+1) → E) (t : ℝ) :
    ContinuousAlternatingMap.alternatizeUncurryFin B (rotateSlots v t) =
      Complex.exp (t • (r+s)) * ContinuousAlternatingMap.alternatizeUncurryFin B v := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, smul_add, Complex.exp_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hv : rotateSlots v t i = Complex.exp (t • Complex.I) • v i := rfl
  have hi : i.removeNth (rotateSlots v t) = rotateSlots (i.removeNth v) t := rfl
  rw [hv, hB, hi, ContinuousAlternatingMap.smul_apply, hvalues]
  simp only [zsmul_eq_mul, smul_eq_mul]
  ring

theorem plusPart_hodge_value (B : E →L[ℝ] Alt k E) (p : ℕ)
    (hB : ∀ v, K (B v) = weight k p • B v) (v : E) :
    K (plusPart B v) = weight k p • plusPart B v := by
  simp only [plusPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_smul, map_sub,
    hB, smul_sub]
  module

theorem minusPart_hodge_value (B : E →L[ℝ] Alt k E) (p : ℕ)
    (hB : ∀ v, K (B v) = weight k p • B v) (v : E) :
    K (minusPart B v) = weight k p • minusPart B v := by
  simp only [minusPart, smul_apply, add_apply, ContinuousLinearMap.comp_apply, map_smul, map_add,
    hB, smul_add]
  module

/-- The holomorphic part raises the holomorphic degree by one. -/
public theorem alternatize_plusPart_weight (B : E →L[ℝ] Alt k E) (p : ℕ)
    (hB : ∀ v, K (B v) = weight k p • B v) :
    let D := ContinuousAlternatingMap.alternatizeUncurryFin (plusPart B)
    K D = weight (k+1) (p+1) • D := by
  dsimp only
  apply (hodgeWeight_iff_rotationCharacter _ (p+1)).2
  intro v t
  have he : Complex.I + weight k p = weight (k+1) (p+1) := by
    simp only [weight, Nat.cast_add, Nat.cast_one]
    ring
  rw [← he]
  exact alternatize_rotationCharacter (plusPart B) Complex.I (weight k p)
    (fun z t => plusPart_complex_smul B (Complex.exp (t • Complex.I)) z)
    (fun z => (hodgeWeight_iff_rotationCharacter _ p).1 (plusPart_hodge_value B p hB z)) v t

/-- The antiholomorphic part preserves the holomorphic degree. -/
public theorem alternatize_minusPart_weight (B : E →L[ℝ] Alt k E) (p : ℕ)
    (hB : ∀ v, K (B v) = weight k p • B v) :
    let D := ContinuousAlternatingMap.alternatizeUncurryFin (minusPart B)
    K D = weight (k+1) p • D := by
  dsimp only
  apply (hodgeWeight_iff_rotationCharacter _ p).2
  intro v t
  have he : -Complex.I + weight k p = weight (k+1) p := by
    simp only [weight, Nat.cast_add, Nat.cast_one]
    ring
  rw [← he]
  exact alternatize_rotationCharacter (minusPart B) (-Complex.I) (weight k p)
    (fun z t => by
      rw [minusPart_complex_smul, ← Complex.exp_conj]
      simp [Complex.real_smul])
    (fun z => (hodgeWeight_iff_rotationCharacter _ p).1 (minusPart_hodge_value B p hB z)) v t

theorem extDeriv_pure_splits (a : E → Alt k E) (p : ℕ) (x : E)
    (ha : DifferentiableAt ℝ a x) (hK : ∀ y, K (a y) = weight k p • a y) :
    ∃ plus minus : Alt (k+1) E, extDeriv a x = plus + minus ∧
      K plus = weight (k+1) (p+1) • plus ∧ K minus = weight (k+1) p • minus := by
  let B := fderiv ℝ a x
  have hB (v : E) : K (B v) = weight k p • B v := fderiv_preserves_hodge_weight a p x v ha hK
  refine ⟨ContinuousAlternatingMap.alternatizeUncurryFin (plusPart B),
    ContinuousAlternatingMap.alternatizeUncurryFin (minusPart B), ?_,
    alternatize_plusPart_weight B p hB, alternatize_minusPart_weight B p hB⟩
  change ContinuousAlternatingMap.alternatizeUncurryFin B = _
  rw [← ContinuousAlternatingMap.alternatizeUncurryFin_add, sum_parts]

end
end DerivativeTypes

namespace TorusDolbeault

open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open DerivativeTypes

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {k : ℕ}
variable {L : Submodule ℤ E} [DiscreteTopology L]

/-- Pointwise spectral projection applied to the genuine smooth torus form. -/
public def formWeightPart (p : ℕ) (a : TorusSmoothForm L k) : TorusSmoothForm L k :=
  TorusSmoothForm.ofPeriodic (boundedWeight p ∘ a.lift)
    (((boundedWeight p).restrictScalars ℝ).contDiff.comp a.lift_contDiff)
    (fun v hv x => congrArg (boundedWeight p) (a.period v hv x))

/-- Lifting commutes with the pointwise projection. -/
public theorem lift_formWeightPart (p : ℕ) (a : TorusSmoothForm L k) :
    (formWeightPart p a).lift = boundedWeight p ∘ a.lift :=
  TorusSmoothForm.lift_ofPeriodic _ _ _

theorem formWeightPart_pure (p : ℕ) (a : TorusSmoothForm L k) (x : E) :
    K ((formWeightPart p a).lift x) =
      weight k p • (formWeightPart p a).lift x := by
  rw [lift_formWeightPart, Function.comp_apply, boundedWeight_eq]
  exact (K_split (a.lift x)).2 p

def OnWeight (p : ℕ) (a : TorusSmoothForm L k) : Prop :=
  ∀ x, K (a.lift x) = weight k p • a.lift x

theorem formWeightPart_add (p : ℕ) (a b : TorusSmoothForm L k) :
    formWeightPart p (a + b) = formWeightPart p a + formWeightPart p b := by
  apply TorusSmoothForm.ext_of_lift
  simp only [TorusSmoothForm.lift_add, lift_formWeightPart]
  funext x
  exact _root_.map_add (boundedWeight p) _ _

theorem formWeightPart_zero (p : ℕ) : formWeightPart p (0 : TorusSmoothForm L k) = 0 := by
  apply TorusSmoothForm.ext_of_lift
  simp only [lift_formWeightPart, TorusSmoothForm.lift_zero]
  funext x
  exact _root_.map_zero (boundedWeight p)

theorem formWeightPart_of_weight (p q : ℕ) (hq : q ≤ k) (a : TorusSmoothForm L k)
    (ha : OnWeight q a) :
    formWeightPart p a = if q = p then a else 0 := by
  have h (x : E) := isolateWeight_eq_of_eigen K k p q hq (ha x)
  by_cases he : q = p
  · rw [ite_eq_left he]
    apply TorusSmoothForm.ext_of_lift
    funext x
    simpa only [lift_formWeightPart, Function.comp_apply, boundedWeight_eq, ite_eq_left he] using h x
  · rw [ite_eq_right he]
    apply TorusSmoothForm.ext_of_lift
    funext x
    simpa only [lift_formWeightPart, Function.comp_apply, boundedWeight_eq, TorusSmoothForm.lift_zero,
      Pi.zero_apply, ite_eq_right he] using h x

/-- The antiholomorphic component of the exterior derivative at fixed holomorphic degree. -/
public def dTypeMinus (p : ℕ) (a : TorusSmoothForm L k) : TorusSmoothForm L (k+1) :=
  formWeightPart p (TorusSmoothForm.exteriorD L k a)

/-- The projected derivative is computed using the ordinary exterior derivative. -/
public theorem dTypeMinus_eq_projection (p : ℕ) (a : TorusSmoothForm L k) :
    dTypeMinus p a = formWeightPart p (TorusSmoothForm.exteriorD L k a) := by
  unfold dTypeMinus
  rfl

/-- The holomorphic component of the exterior derivative. -/
public def dTypePlus (p : ℕ) (a : TorusSmoothForm L k) : TorusSmoothForm L (k+1) :=
  formWeightPart (p+1) (TorusSmoothForm.exteriorD L k a)

theorem exteriorD_type_split (p : ℕ) (hp : p ≤ k) (a : TorusSmoothForm L k)
    (ha : OnWeight p a) :
    TorusSmoothForm.exteriorD L k a = dTypeMinus p a + dTypePlus p a := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  obtain ⟨b,c,h,hb,hc⟩ := extDeriv_pure_splits a.lift p x
    (a.lift_contDiff.differentiable (by simp) x) ha
  have hp1 : p ≤ k+1 := hp.trans (Nat.le_succ k)
  have hplus := (Nat.succ_le_succ hp)
  have hbc : p+1 ≠ p := Nat.succ_ne_self p
  have hcb : p ≠ p+1 := Ne.symm hbc
  simp only [dTypeMinus, dTypePlus, TorusSmoothForm.lift_exteriorD, TorusSmoothForm.lift_add,
    lift_formWeightPart, Pi.add_apply, Function.comp_apply, h, _root_.map_add, boundedWeight_eq]
  rw [isolateWeight_eq_of_eigen K (k+1) p (p+1) hplus hb, ite_eq_right hbc,
    isolateWeight_eq_of_eigen K (k+1) p p hp1 hc, ite_eq_left rfl,
    isolateWeight_eq_of_eigen K (k+1) (p+1) (p+1) hplus hb, ite_eq_left rfl,
    isolateWeight_eq_of_eigen K (k+1) (p+1) p hp1 hc, ite_eq_right hcb]
  simp only [zero_add, add_zero]
  exact add_comm _ _

theorem dTypeMinus_weight (p : ℕ) (a : TorusSmoothForm L k) :
    OnWeight p (dTypeMinus p a) :=
  formWeightPart_pure p _

theorem dTypePlus_weight (p : ℕ) (a : TorusSmoothForm L k) :
    OnWeight (p+1) (dTypePlus p a) :=
  formWeightPart_pure (p+1) _

theorem dTypeMinus_squared (p : ℕ) (hp : p ≤ k) (a : TorusSmoothForm L k)
    (ha : OnWeight p a) :
    dTypeMinus p (dTypeMinus p a) = 0 := by
  let b := dTypeMinus p a
  let c := dTypePlus p a
  have hdc : formWeightPart p (TorusSmoothForm.exteriorD L (k+1) c) = 0 := by
    rw [exteriorD_type_split (p+1) (Nat.succ_le_succ hp) c (dTypePlus_weight p a), formWeightPart_add]
    rw [formWeightPart_of_weight p (p+1) (by omega) _ (dTypeMinus_weight (p+1) c),
      formWeightPart_of_weight p (p+1+1) (by omega) _ (dTypePlus_weight (p+1) c)]
    simp only [ite_eq_right (show p+1 ≠ p by omega), ite_eq_right (show p+1+1 ≠ p by omega), zero_add]
  have hD := TorusSmoothForm.exteriorD_squared L a
  rw [exteriorD_type_split p hp a ha, _root_.map_add] at hD
  have hproj := congrArg (fun η => formWeightPart p η) hD
  change formWeightPart p (TorusSmoothForm.exteriorD L (k+1) b +
    TorusSmoothForm.exteriorD L (k+1) c) = formWeightPart p 0 at hproj
  rw [formWeightPart_add, hdc, add_zero, formWeightPart_zero] at hproj
  exact hproj


theorem formWeightPart_smul (p : ℕ) (z : ℂ) (a : TorusSmoothForm L k) :
    formWeightPart p (z • a) = z • formWeightPart p a := by
  apply TorusSmoothForm.ext_of_lift
  simp only [TorusSmoothForm.lift_smul, lift_formWeightPart]
  funext x
  exact _root_.map_smul (boundedWeight p) z (a.lift x)

/-- The antiholomorphic weight projection of the exterior derivative as a linear map. -/
public def differentialOnForms (p : ℕ) :
    TorusSmoothForm L k →ₗ[ℂ] TorusSmoothForm L (k+1) where
  toFun := dTypeMinus p
  map_add' a b := by simp only [dTypeMinus, map_add, formWeightPart_add]
  map_smul' z a := by simp only [dTypeMinus, map_smul, formWeightPart_smul, RingHom.id_apply]

/-- The linear-map packaging and the projected derivative agree on all smooth forms. -/
public theorem differentialOnForms_apply (p : ℕ) (a : TorusSmoothForm L k) :
    differentialOnForms p a = dTypeMinus p a := by
  unfold differentialOnForms
  rfl

/-- The `(p,q+1)` component of the genuine exterior derivative on `(p,q)` forms. -/
public def differential (p q : ℕ) :
    torusPureForms (k := p+q) L p →ₗ[ℂ] torusPureForms (k := p+(q+1)) L p where
  toFun a := ⟨dTypeMinus p a.val, (mem_torusPureForms_iff L p _).2 (dTypeMinus_weight p a.val)⟩
  map_add' a b := by
    apply Subtype.ext
    change dTypeMinus p (a.val + b.val) = dTypeMinus p a.val + dTypeMinus p b.val
    simp only [dTypeMinus, map_add, formWeightPart_add]
  map_smul' z a := by
    apply Subtype.ext
    change dTypeMinus p (z • a.val) = z • dTypeMinus p a.val
    simp only [dTypeMinus, map_smul, formWeightPart_smul]

/-- The underlying torus form is the antiholomorphic part of the exterior derivative. -/
public theorem differential_val (p q : ℕ) (a : torusPureForms (k := p+q) L p) :
    (differential p q a).val = dTypeMinus p a.val := by
  unfold differential
  rfl

/-- On actual pure smooth forms, the exterior derivative has only the two standard bidegrees. -/
public theorem exteriorD_split (p : ℕ) (hp : p ≤ k) (a : torusPureForms (k := k) L p) :
    TorusSmoothForm.exteriorD L k a.val = dTypeMinus p a.val + dTypePlus p a.val :=
  exteriorD_type_split p hp a.val ((mem_torusPureForms_iff L p a.val).1 a.property)

/-- The genuine Dolbeault differential squares to zero. -/
public theorem differential_squared (p q : ℕ) (a : torusPureForms (k := p+q) L p) :
    differential p (q+1) (differential p q a) = 0 := by
  apply Subtype.ext
  exact dTypeMinus_squared p (Nat.le_add_right p q) a.val
    ((mem_torusPureForms_iff L p a.val).1 a.property)

/-- A translation-invariant form has zero Dolbeault differential. -/
public theorem dTypeMinus_constant (p : ℕ) (c : Alt k E) :
    dTypeMinus p (TorusSmoothForm.constant L k c) = 0 := by
  rw [dTypeMinus, TorusSmoothForm.exteriorD_constant, formWeightPart_zero]

end
end TorusDolbeault

end TruthMines.Core.Geometry.Hodge
