module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamForms
public import Mathlib.LinearAlgebra.Quotient.Defs
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging
import Mathlib.Data.List.OfFn

/-!
# De Rham cohomology of a compact complex torus

In every degree the inclusion of translation-invariant differential forms induces
a complex-linear isomorphism with the actual closed-modulo-exact de Rham quotient.
The forms are on the real tangent spaces of the existing quotient atlas, and the
operator is Mathlib's exterior derivative in its covering coordinates.

This is the compact abelian case of Meinrenken, *Group Actions on Manifolds*,
Proposition 4.8, with complex coefficients. It does not assert comparison to
singular, holomorphic, or algebraic de Rham cohomology.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped Manifold ContDiff
open ContinuousAlternatingMap
open DeRham

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (L : Submodule ℤ V) [DiscreteTopology L]

namespace TorusSmoothForm

/-- The ordinary exterior derivative on smooth quotient forms. -/
public def exteriorD (k : ℕ) : TorusSmoothForm L k →ₗ[ℂ] TorusSmoothForm L (k + 1) := by
  let D (a : TorusSmoothForm L k) : TorusSmoothForm L (k+1) :=
    ofPeriodic (extDeriv a.lift) (extDeriv_contDiff a.lift_contDiff)
      (fun v hv => period_extDeriv (a.lift_contDiff.differentiable (by simp)) (a.period v hv))
  have hD (a : TorusSmoothForm L k) : (D a).lift = extDeriv a.lift := lift_ofPeriodic _ _ _
  refine ⟨⟨D, ?_⟩, ?_⟩
  · intro a b
    apply ext_of_lift
    simp only [hD, lift_add]
    funext x
    exact extDeriv_add (a.lift_contDiff.differentiable (by simp) x)
      (b.lift_contDiff.differentiable (by simp) x)
  · intro c a
    apply ext_of_lift
    change (D (c • a)).lift = (c • D a).lift
    rw [hD, lift_smul, lift_smul, hD]
    funext x
    unfold extDeriv
    rw [fderiv_const_smul (a.lift_contDiff.differentiable (by simp) x), alternatizeUncurryFin_smul]
    rfl

/-- The differential on the quotient agrees with the differential on its covering pullback. -/
@[simp]
public theorem lift_exteriorD {k : ℕ} (a : TorusSmoothForm L k) :
    (exteriorD L k a).lift = extDeriv a.lift :=
  lift_ofPeriodic _ _ _

/-- In every degree, the exterior derivative squares to zero. -/
public theorem exteriorD_squared {k : ℕ} (a : TorusSmoothForm L k) :
    exteriorD L (k+1) (exteriorD L k a) = 0 := by
  apply ext_of_lift
  rw [lift_exteriorD, lift_exteriorD, lift_zero]
  exact extDeriv_extDeriv a.lift_contDiff (by simp)

/-- In any chart the exterior derivative is the native local exterior derivative. -/
public theorem exteriorD_in_chart {k : ℕ} (a : TorusSmoothForm L k) (q : ComplexTorus L) :
    let _ := torusChartedSpace L
    let e := chartAt V q
    torusFormPullback L (exteriorD L k a).coeff e.symm =
      extDeriv (torusFormPullback L a.coeff e.symm) := by
  dsimp only
  rw [torus_chartAt_symm L q]
  simpa only [pullback_mk_eq_lift] using lift_exteriorD L a

/-- A constant alternating covector determines its translation-invariant form. -/
public def constant (k : ℕ) : (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] TorusSmoothForm L k := by
  let C (c : V [⋀^Fin k]→L[ℝ] ℂ) : TorusSmoothForm L k :=
    ofPeriodic (fun _ => c) contDiff_const (fun _ _ _ => rfl)
  have hC (c : V [⋀^Fin k]→L[ℝ] ℂ) : (C c).lift = fun _ => c := lift_ofPeriodic _ _ _
  refine ⟨⟨C, ?_⟩, ?_⟩
  · intro c d
    apply ext_of_lift
    rw [hC, lift_add, hC, hC]
    rfl
  · intro u c
    apply ext_of_lift
    change (C (u • c)).lift = (u • C c).lift
    rw [hC, lift_smul, hC]
    rfl

/-- The invariant form has the given constant coefficients on the cover. -/
@[simp]
public theorem lift_constant {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    (constant L k c).lift = fun _ => c :=
  lift_ofPeriodic _ _ _

/-- The constant-coefficient forms are closed. -/
public theorem exteriorD_constant {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    exteriorD L k (constant L k c) = 0 := by
  apply ext_of_lift
  rw [lift_exteriorD, lift_constant, lift_zero]
  exact extDeriv_const_form c

end TorusSmoothForm

open TorusSmoothForm (exteriorD)

/-- The closed forms in the actual smooth de Rham complex. -/
@[expose]
public def torusClosedForms (k : ℕ) : Submodule ℂ (TorusSmoothForm L k) :=
  LinearMap.ker (exteriorD L k)

/-- The additive group structure of the native kernel, using the group structure
on the smooth-form submodule. -/
public instance torusClosedFormsAddCommGroup (k : ℕ) : AddCommGroup (torusClosedForms L k) := by
  letI : AddCommGroup (TorusSmoothForm L k) := (torusSmoothForms L k).addCommGroup
  exact Submodule.addCommGroup (torusClosedForms L k)

private def incoming (k : ℕ) : TorusSmoothForm L k →ₗ[ℂ] torusClosedForms L (k+1) :=
  LinearMap.codRestrict _ (exteriorD L k) (fun a => by
    change exteriorD L (k+1) (exteriorD L k a) = 0
    exact TorusSmoothForm.exteriorD_squared L a)

/-- Exact forms as a submodule of closed forms; there are none in degree zero except zero. -/
public def torusExactForms : (k : ℕ) → Submodule ℂ (torusClosedForms L k)
  | 0 => ⊥
  | k+1 => LinearMap.range (incoming L k)

/-- There are no nonzero exact forms in degree zero. -/
@[simp]
public theorem torusExactForms_zero : torusExactForms L 0 = ⊥ := by
  unfold torusExactForms
  rfl

/-- A closed form in positive degree is exact precisely when it has a smooth primitive. -/
public theorem mem_torusExactForms_succ_iff {k : ℕ} (a : torusClosedForms L (k+1)) :
    a ∈ torusExactForms L (k+1) ↔ ∃ b : TorusSmoothForm L k, exteriorD L k b = a.val := by
  change (∃ b, incoming L k b = a) ↔ _
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩

/-- Closed smooth forms modulo exact smooth forms on the genuine compact torus. -/
public abbrev TorusDeRhamCohomology (k : ℕ) :=
  (↥(torusClosedForms L k)) ⧸ (torusExactForms L k)

private def constantClosed (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] torusClosedForms L k :=
  LinearMap.codRestrict _ (TorusSmoothForm.constant L k)
    (fun c => TorusSmoothForm.exteriorD_constant L c)

/-- The map on de Rham cohomology induced by inclusion of constant-coefficient forms. -/
public def torusDeRhamClass (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] TorusDeRhamCohomology L k :=
  (torusExactForms L k).mkQ.comp (constantClosed L k)

/-- The class of a constant covector is the class of its actual constant smooth form. -/
public theorem torusDeRhamClass_eq_mkQ_constant {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    torusDeRhamClass L k c =
      (torusExactForms L k).mkQ ⟨TorusSmoothForm.constant L k c,
        TorusSmoothForm.exteriorD_constant L c⟩ := by
  unfold torusDeRhamClass constantClosed
  rfl

variable [FiniteDimensional ℝ V] [IsZLattice ℝ L]

private theorem lattice_period_list :
    ∃ l : List V, (∀ v ∈ l, v ∈ L) ∧ Submodule.span ℝ {v | v ∈ l} = ⊤ := by
  classical
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.finBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ L
  let l := List.ofFn bR
  have hl : {v | v ∈ l} = Set.range bR := Set.ext fun v => List.mem_ofFn' bR v
  refine ⟨l, ?_, hl ▸ bR.span_eq⟩
  intro v hv
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' bR v).1 hv
  exact (b.ofZLatticeBasis_apply ℝ L i).symm ▸ (b i).property

omit [FiniteDimensional ℝ V] [IsZLattice ℝ L] in
private theorem lift_closed {k : ℕ} (a : torusClosedForms L k) :
    extDeriv a.val.lift = 0 := by
  have h : exteriorD L k a.val = 0 := a.property
  simpa only [TorusSmoothForm.lift_exteriorD, TorusSmoothForm.lift_zero] using
    congrArg (fun b : TorusSmoothForm L (k + 1) => b.lift) h

private theorem constant_no_exact {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ)
    (hc : constantClosed L k c ∈ torusExactForms L k) : c = 0 := by
  cases k with
  | zero =>
      have hz : constantClosed L 0 c = 0 := hc
      have he := congrArg (fun b : torusClosedForms L 0 => b.val.lift 0) hz
      change (TorusSmoothForm.constant L 0 c).lift 0 = (0 : TorusSmoothForm L 0).lift 0 at he
      simpa only [TorusSmoothForm.lift_constant, TorusSmoothForm.lift_zero, Pi.zero_apply] using he
  | succ k =>
      obtain ⟨a, ha⟩ := (mem_torusExactForms_succ_iff L _).1 hc
      obtain ⟨l, hl, hs⟩ := lattice_period_list L
      apply constant_exact_zero l a.lift_contDiff (fun v hv => a.period v (hl v hv)) hs c
      have he := congrArg (fun b : TorusSmoothForm L (k+1) => b.lift) ha
      change (exteriorD L k a).lift = (TorusSmoothForm.constant L (k+1) c).lift at he
      simpa only [TorusSmoothForm.lift_exteriorD, TorusSmoothForm.lift_constant] using he

private theorem invariant_class_injective (k : ℕ) :
    Function.Injective (torusDeRhamClass L k) := by
  intro c d h
  apply sub_eq_zero.1
  apply constant_no_exact L
  apply (Submodule.Quotient.mk_eq_zero _).1
  change torusDeRhamClass L k (c-d) = 0
  rw [map_sub, h, sub_self]

omit [IsZLattice ℝ L] in
private theorem class_average_aux {k : ℕ} (a : torusClosedForms L k) (l : List V)
    (hl : ∀ v ∈ l, v ∈ L) (hs : Submodule.span ℝ {v | v ∈ l} = ⊤) :
    torusDeRhamClass L k (averageList l a.val.lift 0) = (torusExactForms L k).mkQ a := by
  cases k with
  | zero =>
      have hcoeff : a.val.lift = fun _ => a.val.lift 0 :=
        funext (closed_zero_constant a.val.lift (a.val.lift_contDiff.differentiable (by simp))
          (lift_closed L a))
      have hc : averageList l a.val.lift 0 = a.val.lift 0 := by
        rw [hcoeff, averageList_const]
      rw [hc]
      change (torusExactForms L 0).mkQ (constantClosed L 0 (a.val.lift 0)) =
        (torusExactForms L 0).mkQ a
      apply congrArg ((torusExactForms L 0).mkQ)
      apply Subtype.ext
      apply TorusSmoothForm.ext_of_lift
      change (TorusSmoothForm.constant L 0 (a.val.lift 0)).lift = a.val.lift
      rw [TorusSmoothForm.lift_constant]
      exact hcoeff.symm
  | succ k =>
      let c := averageList l a.val.lift 0
      have hav : averageList l a.val.lift = fun _ => c :=
        funext (averageList_isConstant l (fun v hv => a.val.period v (hl v hv)) hs)
      obtain ⟨b, hb, hbper, hbD⟩ := averageList_sub_exact L l a.val.lift a.val.lift_contDiff
        a.val.period (congrFun (lift_closed L a))
      let hbp : ∀ v ∈ L, ∀ x, b (x + v) = b x := fun v hv x => hbper v hv x
      let B : TorusSmoothForm L k := TorusSmoothForm.ofPeriodic b hb hbp
      have hB : B.lift = b := TorusSmoothForm.lift_ofPeriodic b hb hbp
      apply (Submodule.Quotient.eq (torusExactForms L (k+1))).2
      apply (mem_torusExactForms_succ_iff L _).2
      refine ⟨B, ?_⟩
      apply TorusSmoothForm.ext_of_lift
      change (exteriorD L k B).lift = (TorusSmoothForm.constant L (k+1) c - a.val).lift
      rw [TorusSmoothForm.lift_exteriorD, TorusSmoothForm.lift_sub, TorusSmoothForm.lift_constant, hB]
      funext x
      simpa only [hav, Pi.sub_apply] using (hbD x).symm

private theorem invariant_class_surjective (k : ℕ) :
    Function.Surjective (torusDeRhamClass L k) := by
  intro q
  obtain ⟨a, rfl⟩ := (torusExactForms L k).mkQ_surjective q
  obtain ⟨l, hl, hs⟩ := lattice_period_list L
  exact ⟨averageList l a.val.lift 0, class_average_aux L a l hl hs⟩

/-- The de Rham theorem for a full discrete lattice in a finite-dimensional vector space:
in every degree inclusion of translation-invariant forms gives a complex-linear
isomorphism onto the actual cohomology. -/
public def torusDeRhamEquiv (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℂ) ≃ₗ[ℂ] TorusDeRhamCohomology L k :=
  LinearEquiv.ofBijective (torusDeRhamClass L k)
    ⟨invariant_class_injective L k, invariant_class_surjective L k⟩

/-- In the forward direction the equivalence takes an invariant form to its cohomology class. -/
@[simp]
public theorem torusDeRhamEquiv_apply {k : ℕ} (a : V [⋀^Fin k]→L[ℝ] ℂ) :
    torusDeRhamEquiv L k a = torusDeRhamClass L k a := by
  unfold torusDeRhamEquiv
  rfl

/-- A pointwise linear relation on a closed form is inherited by the
constant representative of its class. -/
public theorem torusDeRhamEquiv_symm_linear_relation {k : ℕ} (a : torusClosedForms L k)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A B : (V [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] F)
    (h : ∀ x, A (a.val.lift x) = B (a.val.lift x)) :
    A ((torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a)) =
      B ((torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a)) := by
  obtain ⟨l, hl, hs⟩ := lattice_period_list L
  have hav : (torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a) =
      averageList l a.val.lift 0 := by
    apply (torusDeRhamEquiv L k).injective
    rw [LinearEquiv.apply_symm_apply, torusDeRhamEquiv_apply, class_average_aux L a l hl hs]
  have he : (⇑A ∘ a.val.lift) = (⇑B ∘ a.val.lift) := funext h
  rw [hav, congrFun (map_averageList l a.val.lift a.val.lift_contDiff A) 0,
    congrFun (map_averageList l a.val.lift a.val.lift_contDiff B) 0, he]

/-- Every smooth de Rham class on the compact quotient has exactly one closed
representative invariant under all genuine quotient translations. -/
public theorem torusDeRham_unique_translationInvariant (k : ℕ)
    (q : TorusDeRhamCohomology L k) :
    ∃! a : torusClosedForms L k,
      a.val.IsTranslationInvariant ∧ (torusExactForms L k).mkQ a = q := by
  let c := (torusDeRhamEquiv L k).symm q
  let a := constantClosed L k c
  have hc : torusDeRhamClass L k c = q := by
    rw [← torusDeRhamEquiv_apply]
    exact (torusDeRhamEquiv L k).apply_symm_apply q
  refine ⟨a, ⟨?_, hc⟩, ?_⟩
  · apply (TorusSmoothForm.isTranslationInvariant_iff_constant a.val).2
    exact ⟨c, TorusSmoothForm.lift_constant L c⟩
  · rintro b ⟨hbi, hbq⟩
    obtain ⟨d, hd⟩ := (TorusSmoothForm.isTranslationInvariant_iff_constant b.val).1 hbi
    have hbd : b = constantClosed L k d := by
      apply Subtype.ext
      apply TorusSmoothForm.ext_of_lift
      exact hd.trans (TorusSmoothForm.lift_constant L d).symm
    rw [hbd] at hbq
    have hdc : d = c := invariant_class_injective L k (hbq.trans hc.symm)
    rw [hbd, hdc]


end
end TruthMines.Core.AlgebraicGeometry.Hodge
