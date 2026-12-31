module
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Atlas
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Smooth complex-valued differential forms on the actual quotient

All tangent spaces are those of the real covering atlas on the genuine quotient.
A form is smooth exactly when its pullback along the covering projection is smooth.
The chart criterion and the native coordinate expression for the exterior derivative
make this identification on the underlying manifold.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The genuine real tangent space of the quotient in its covering atlas. -/
public abbrev TorusTangent (L : Submodule ℤ V) [DiscreteTopology L] (q : ComplexTorus L) :=
  let _ := torusChartedSpace L
  TangentSpace 𝓘(ℝ, V) q

/-- The manifold pullback of a field of alternating forms along a smooth coordinate map. -/
@[expose]
public def torusFormPullback (L : Submodule ℤ V) [DiscreteTopology L] {k : ℕ}
    (a : (q : ComplexTorus L) → (TorusTangent L q) [⋀^Fin k]→L[ℝ] ℂ)
    (p : V → ComplexTorus L) : V → (V [⋀^Fin k]→L[ℝ] ℂ) :=
  let _ := torusChartedSpace L
  fun z => (a (p z)).compContinuousLinearMap (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) p z)

/-- The manifold pullback to the covering vector space. -/
public def torusFormLift (L : Submodule ℤ V) [DiscreteTopology L] {k : ℕ}
    (a : (q : ComplexTorus L) → (TorusTangent L q) [⋀^Fin k]→L[ℝ] ℂ) :
    V → (V [⋀^Fin k]→L[ℝ] ℂ) :=
  torusFormPullback L a QuotientAddGroup.mk

variable {L : Submodule ℤ V} [DiscreteTopology L] {k : ℕ}

/-- The covering pullback reads off the coefficients at the image point. -/
@[simp]
public theorem torusFormLift_apply (a : (q : ComplexTorus L) → (TorusTangent L q) [⋀^Fin k]→L[ℝ] ℂ)
    (x : V) : torusFormLift L a x = a (QuotientAddGroup.mk x) := by
  let _ := torusChartedSpace L
  simp only [torusFormLift, torusFormPullback, torus_mfderiv_projection]
  ext m
  rfl

private theorem torusFormLift_period
    (a : (q : ComplexTorus L) → (TorusTangent L q) [⋀^Fin k]→L[ℝ] ℂ)
    (v : V) (hv : v ∈ L) (x : V) : torusFormLift L a (x + v) = torusFormLift L a x := by
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  have hv' : p v = 0 := (QuotientAddGroup.eq_zero_iff v).2 hv
  simp only [torusFormLift_apply]
  let c (q : ComplexTorus L) : V [⋀^Fin k]→L[ℝ] ℂ := a q
  change c (p (x + v)) = c (p x)
  simp only [map_add, hv', add_zero]

/-- A lattice-periodic function on the cover is smooth as soon as it is smooth on
every chart target of the covering atlas. -/
public theorem torus_contDiff_of_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hper : ∀ v ∈ L, ∀ x, f (x + v) = f x)
    (hloc : ∀ q : ComplexTorus L, let _ := torusChartedSpace L
      ContDiffOn ℝ ∞ f (chartAt V q).target) : ContDiff ℝ ∞ f := by
  let _ := torusChartedSpace L
  apply contDiff_iff_contDiffAt.2
  intro x
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  let e := chartAt V (p x)
  let y := e (p x)
  have hx : p x ∈ e.source := mem_chart_source V (p x)
  have hy : y ∈ e.target := e.map_source hx
  have hy_eq : p y = p x :=
    (congrFun (torus_chartAt_symm L (p x)) y).symm.trans (e.left_inv hx)
  have hd : y - x ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 hy_eq
  have hsm : ContDiffAt ℝ ∞ f y := (hloc (p x)).contDiffAt (e.open_target.mem_nhds hy)
  have hxy : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
  have hsm' : ContDiffAt ℝ ∞ f (x + (y - x)) := by rwa [hxy]
  have ht : ContDiffAt ℝ ∞ (fun z : V => z + (y - x)) x :=
    contDiffAt_id.add contDiffAt_const
  have hc := hsm'.comp x ht
  rwa [show f ∘ (fun z => z + (y - x)) = f from funext (hper (y - x) hd)] at hc

/-- The covering-pullback test is equivalent to the ordinary inverse-chart
criterion for smooth forms. Thus it does not exclude any smooth forms on the
quotient manifold. -/
public theorem torusFormLift_contDiff_iff_chart
    (a : (q : ComplexTorus L) → (TorusTangent L q) [⋀^Fin k]→L[ℝ] ℂ) :
    ContDiff ℝ ∞ (torusFormLift L a) ↔
      ∀ q : ComplexTorus L, let _ := torusChartedSpace L
        let e := chartAt V q
        ContDiffOn ℝ ∞ (torusFormPullback L a e.symm) e.target := by
  let _ := torusChartedSpace L
  constructor
  · intro h q
    dsimp only
    rw [torus_chartAt_symm L q]
    exact h.contDiffOn
  · intro h
    refine torus_contDiff_of_chart (torusFormLift_period a) fun q => ?_
    have hq := h q
    dsimp only at hq
    rwa [torus_chartAt_symm L q] at hq

/-- Smooth complex-valued real differential forms as a submodule of all fields of
alternating forms on the genuine real tangent spaces, with their usual pointwise operations. -/
@[expose]
public def torusSmoothForms (L : Submodule ℤ V) [DiscreteTopology L] (k : ℕ) :
    Submodule ℂ ((q : ComplexTorus L) → (TorusTangent L q) [⋀^Fin k]→L[ℝ] ℂ) where
  carrier := {a | ContDiff ℝ ∞ (torusFormLift L a)}
  zero_mem' := by
    change ContDiff ℝ ∞ (torusFormLift L 0)
    have heq : torusFormLift (k := k) L 0 = fun _ => 0 := by
      funext x
      simp only [torusFormLift_apply, Pi.zero_apply]
      rfl
    rw [heq]
    exact contDiff_const
  add_mem' := by
    intro a b ha hb
    change ContDiff ℝ ∞ (torusFormLift L a) at ha
    change ContDiff ℝ ∞ (torusFormLift L b) at hb
    change ContDiff ℝ ∞ (torusFormLift L (a + b))
    have heq : torusFormLift L (a + b) = fun x => torusFormLift L a x + torusFormLift L b x := by
      funext x
      simp only [torusFormLift_apply, Pi.add_apply]
      rfl
    rw [heq]
    exact ha.add hb
  smul_mem' := by
    intro c a ha
    change ContDiff ℝ ∞ (torusFormLift L a) at ha
    change ContDiff ℝ ∞ (torusFormLift L (c • a))
    have heq : torusFormLift L (c • a) = fun x => c • torusFormLift L a x := by
      funext x
      simp only [torusFormLift_apply, Pi.smul_apply]
      rfl
    rw [heq]
    exact ha.const_smul c

/-- A smooth complex-valued real differential form on the genuine quotient. -/
public abbrev TorusSmoothForm (L : Submodule ℤ V) [DiscreteTopology L] (k : ℕ) :=
  ↥(torusSmoothForms L k)

namespace TorusSmoothForm

/-- The value of a smooth form on the native tangent space at the given point. -/
@[expose]
public def coeff (a : TorusSmoothForm L k) (q : ComplexTorus L) :
    (TorusTangent L q) [⋀^Fin k]→L[ℝ] ℂ := a.val q

/-- The pullback along the covering is smooth. -/
public theorem smooth_lift (a : TorusSmoothForm L k) :
    ContDiff ℝ ∞ (torusFormLift L a.coeff) := a.property

/-- The coefficients of the manifold pullback in the covering coordinates. -/
public def lift (a : TorusSmoothForm L k) : V → (V [⋀^Fin k]→L[ℝ] ℂ) :=
  torusFormLift L a.coeff

@[simp]
public theorem lift_apply (a : TorusSmoothForm L k) (x : V) :
    a.lift x = a.coeff (QuotientAddGroup.mk x) := torusFormLift_apply _ _

/-- The native pullback along the projection is the covering lift. -/
@[simp]
public theorem pullback_mk_eq_lift (a : TorusSmoothForm L k) :
    torusFormPullback L a.coeff QuotientAddGroup.mk = a.lift := by
  unfold lift torusFormLift
  rfl

/-- The coefficients in every inverse covering chart are smooth in the usual chart sense. -/
public theorem smooth_in_chart (a : TorusSmoothForm L k) (q : ComplexTorus L) :
    let _ := torusChartedSpace L
    let e := chartAt V q
    ContDiffOn ℝ ∞ (torusFormPullback L a.coeff e.symm) e.target :=
  (torusFormLift_contDiff_iff_chart a.coeff).1 a.smooth_lift q

/-- Pullbacks of quotient forms are periodic along every lattice translation. -/
public theorem period (a : TorusSmoothForm L k) (v : V) (hv : v ∈ L) (x : V) :
    a.lift (x + v) = a.lift x := torusFormLift_period a.coeff v hv x

/-- The surjective covering projection determines a smooth form from its pullback. -/
public theorem ext_of_lift {a b : TorusSmoothForm L k} (h : a.lift = b.lift) : a = b := by
  apply Subtype.ext
  funext q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  change @Eq (V [⋀^Fin k]→L[ℝ] ℂ) (a.coeff (QuotientAddGroup.mk x))
    (b.coeff (QuotientAddGroup.mk x))
  simpa only [lift_apply] using congrFun h x

private def descendCoeff (f : V → (V [⋀^Fin k]→L[ℝ] ℂ))
    (hf : ∀ v ∈ L, ∀ x, f (x + v) = f x) (q : ComplexTorus L) :
    (TorusTangent L q) [⋀^Fin k]→L[ℝ] ℂ := by
  refine Quotient.liftOn' q f ?_
  intro x y hxy
  have h : QuotientAddGroup.mk (s := L.toAddSubgroup) y = QuotientAddGroup.mk x :=
    (Quotient.sound' hxy).symm
  have hd : y - x ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 h
  change f x = f y
  simpa only [add_comm x (y - x), sub_add_cancel] using (hf (y - x) hd x).symm

/-- An honest smooth periodic differential form on the cover descends to the quotient. -/
public def ofPeriodic (f : V → (V [⋀^Fin k]→L[ℝ] ℂ)) (hsm : ContDiff ℝ ∞ f)
    (hf : ∀ v ∈ L, ∀ x, f (x + v) = f x) : TorusSmoothForm L k :=
  ⟨descendCoeff f hf, by
    change ContDiff ℝ ∞ (torusFormLift L (descendCoeff f hf))
    simp only [funext (torusFormLift_apply (L := L) (descendCoeff f hf))]
    exact hsm⟩

/-- The descended form pulls back to the initial periodic form. -/
@[simp]
public theorem lift_ofPeriodic (f : V → (V [⋀^Fin k]→L[ℝ] ℂ)) (hsm : ContDiff ℝ ∞ f)
    (hf : ∀ v ∈ L, ∀ x, f (x + v) = f x) :
    (ofPeriodic f hsm hf).lift = f := by
  funext x
  rw [lift_apply]
  rfl

/-- Pullback on smooth torus forms is complex-linear. -/
public def liftLinear : TorusSmoothForm L k →ₗ[ℂ] (V → V [⋀^Fin k]→L[ℝ] ℂ) where
  toFun := lift
  map_add' a b := by
    funext x
    change (a + b).lift x = a.lift x + b.lift x
    simp only [lift_apply]
    rfl
  map_smul' c a := by
    funext x
    change (c • a).lift x = c • a.lift x
    simp only [lift_apply]
    rfl

/-- The lift has smooth coefficients on the covering vector space. -/
public theorem lift_contDiff (a : TorusSmoothForm L k) : ContDiff ℝ ∞ a.lift :=
  a.smooth_lift

/-- The zero form lifts to the zero form. -/
@[simp]
public theorem lift_zero : (0 : TorusSmoothForm L k).lift = 0 :=
  (liftLinear (L := L) (k := k)).map_zero

/-- Pullback preserves addition. -/
@[simp]
public theorem lift_add (a b : TorusSmoothForm L k) : (a + b).lift = a.lift + b.lift :=
  (liftLinear (L := L) (k := k)).map_add a b

/-- Pullback preserves subtraction. -/
@[simp]
public theorem lift_sub (a b : TorusSmoothForm L k) : (a - b).lift = a.lift - b.lift :=
  (liftLinear (L := L) (k := k)).map_sub a b

/-- Pullback preserves complex scalar multiplication. -/
@[simp]
public theorem lift_smul (c : ℂ) (a : TorusSmoothForm L k) : (c • a).lift = c • a.lift :=
  (liftLinear (L := L) (k := k)).map_smul c a

/-- Invariance under the manifold pullback by every right translation of the quotient. -/
public def IsTranslationInvariant (a : TorusSmoothForm L k) : Prop :=
  let _ := torusChartedSpace L
  ∀ t q : ComplexTorus L,
    ((a.coeff (q + t)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : ComplexTorus L => y + t) q) :
        (TorusTangent L q) [⋀^Fin k]→L[ℝ] ℂ) = a.coeff q

/-- Genuine translation invariance is exactly constancy in the flat covering
coordinates of the native tangent spaces. -/
public theorem isTranslationInvariant_iff_constant (a : TorusSmoothForm L k) :
    a.IsTranslationInvariant ↔ ∃ c : V [⋀^Fin k]→L[ℝ] ℂ, a.lift = fun _ => c := by
  let _ := torusChartedSpace L
  let C (q : ComplexTorus L) : V [⋀^Fin k]→L[ℝ] ℂ := a.coeff q
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  have hcoord (t q : ComplexTorus L) :
      ((a.coeff (q + t)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : ComplexTorus L => y + t) q) :
          V [⋀^Fin k]→L[ℝ] ℂ) = C (q + t) := by
    rw [torus_mfderiv_rightTranslation L t q]
    ext m
    rfl
  have hcoeff : a.IsTranslationInvariant ↔ ∀ t q, C (q + t) = C q := by
    constructor
    · intro h t q
      exact (hcoord t q).symm.trans (h t q)
    · intro h t q
      exact (hcoord t q).trans (h t q)
  rw [hcoeff]
  constructor
  · intro h
    refine ⟨a.lift 0, funext fun x => ?_⟩
    have he := h (p x) (p 0)
    rw [_root_.map_zero, zero_add] at he
    calc
      a.lift x = C (p x) := lift_apply a x
      _ = C 0 := he
      _ = C (p 0) := congrArg C (_root_.map_zero p).symm
      _ = a.lift 0 := (lift_apply a 0).symm
  · rintro ⟨c, hc⟩ t q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hC (z : V) : C (p z) = c :=
      (lift_apply a z).symm.trans (congrFun hc z)
    change C (p x + p y) = C (p x)
    rw [← _root_.map_add]
    exact (hC (x+y)).trans (hC x).symm

end TorusSmoothForm
end
end TruthMines.Core.AlgebraicGeometry.Hodge
