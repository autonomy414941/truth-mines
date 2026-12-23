module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.TorusFiltration
import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultHomotopy

/-!
# Successive representatives for the smooth torus filtration

At each holomorphic degree the lowest component of a filtered
primitive is Dolbeault closed if the differential is in the next
filtration step. Fourier contraction removes this component up to
an invariant form and the exterior derivative of a lower form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Torus

open TorusHodge TorusHodge.Spectral Forms TorusDolbeault
open TorusDolbeaultFourier TorusFourierSynthesis TorusDolbeaultModes TorusDolbeaultSymbols
open scoped ContDiff Manifold

attribute [local instance] torusChartedSpace torus_isRealManifold torus_isManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] {k p : ℕ}

local notation "X" => ComplexTorus L

private def layer (p k : ℕ) : SmoothForm E X k →+ TorusSmoothForm L k where
  toFun a := formWeightPart p (smoothEquiv L k a)
  map_zero' := by
    apply TorusSmoothForm.ext_of_lift
    rw [map_zero, lift_formWeightPart, TorusSmoothForm.lift_zero]
    funext x
    exact map_zero (boundedWeight (k := k) (E := E) p)
  map_add' a b := by
    apply TorusSmoothForm.ext_of_lift
    rw [map_add, lift_formWeightPart, TorusSmoothForm.lift_add, TorusSmoothForm.lift_add,
      lift_formWeightPart, lift_formWeightPart]
    funext x
    exact map_add (boundedWeight (k := k) (E := E) p) _ _

omit [FiniteDimensional ℝ E] in
private theorem layer_zero (a : SmoothForm E X k) :
    InFiltration p a ↔ ∀ j < p, layer L j k a = 0 := by
  constructor
  · intro h j hj
    apply TorusSmoothForm.ext_of_lift
    funext x
    change (formWeightPart j (smoothEquiv L k a)).lift x = _
    rw [lift_formWeightPart, Function.comp_apply, boundedWeight_eq, TorusSmoothForm.lift_apply,
      TorusSmoothForm.lift_zero]
    exact h _ j hj
  · intro h x i hi
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    have H := congrFun (congrArg TorusSmoothForm.lift (h i hi)) y
    change (formWeightPart i (smoothEquiv L k a)).lift y = TorusSmoothForm.lift 0 y at H
    rw [lift_formWeightPart, Function.comp_apply, boundedWeight_eq, TorusSmoothForm.lift_apply,
      TorusSmoothForm.lift_zero] at H
    exact H

omit [FiniteDimensional ℝ E] in
private theorem layer_pure (p : ℕ) (a : SmoothForm E X k) :
    layer L p k a ∈ torusPureForms L p := by
  apply (mem_torusPureForms_iff L p _).mpr
  intro x
  change K ((formWeightPart p (smoothEquiv L k a)).lift x) =
    weight k p • (formWeightPart p (smoothEquiv L k a)).lift x
  rw [lift_formWeightPart, Function.comp_apply, boundedWeight_eq]
  exact (K_split _).2 _

omit [FiniteDimensional ℝ E] in
private theorem layer_of_pure (hp : p ≤ k) (b : TorusSmoothForm L k) (hb : b ∈ torusPureForms L p) :
    layer L p k ((smoothEquiv L k).symm b) = b := by
  change formWeightPart p (smoothEquiv L k ((smoothEquiv L k).symm b)) = b
  rw [AddEquiv.apply_symm_apply]
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [lift_formWeightPart, Function.comp_apply, boundedWeight_eq,
    isolateWeight_eq_of_eigen K k p p hp
      ((mem_torusPureForms_iff L p _).mp hb x), ite_eq_left rfl]

omit [FiniteDimensional ℝ E] in
private theorem filtered_of_pure (hp : p ≤ k) (b : TorusSmoothForm L k)
    (hb : b ∈ torusPureForms L p) : InFiltration p ((smoothEquiv L k).symm b) := by
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  have h := (mem_torusPureForms_iff L p _).mp hb y
  rw [TorusSmoothForm.lift_apply] at h
  exact Filtered.of_eigen hp le_rfl h

omit [FiniteDimensional ℝ E] in
private theorem layer_d (p : ℕ) (a : SmoothForm E X k) :
    layer L p (k+1) a.exteriorDerivative = dTypeMinus p (smoothEquiv L k a) := by
  change formWeightPart p (smoothEquiv L _ a.exteriorDerivative) = _
  rw [exteriorD, dTypeMinus_eq_projection]

omit [FiniteDimensional ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem smooth_sub_add (a b : SmoothForm E X k) : a - b + b = a :=
  sub_add_cancel a b

omit [FiniteDimensional ℝ E] in
private theorem filtered_sub {a b : SmoothForm E X k} (ha : InFiltration p a)
    (hb : InFiltration p b) : InFiltration p (a-b) := by
  rw [layer_zero L]
  intro i hi
  have e := congrArg (layer L i k) (smooth_sub_add L a b)
  rw [map_add, (layer_zero L _).mp hb i hi, add_zero, (layer_zero L _).mp ha i hi] at e
  exact e

omit [FiniteDimensional ℝ E] in
private theorem succ_of_layer_zero {a : SmoothForm E X k} (ha : InFiltration p a)
    (he : layer L p k a = 0) : InFiltration (p+1) a := by
  rw [layer_zero L]
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
  · exact (layer_zero L _).mp ha i h
  · exact he

omit [FiniteDimensional ℝ E] in
private theorem layer_closed (hp : p ≤ k) (a : SmoothForm E X k)
    (ha : InFiltration p a) (h : InFiltration (p+1) a.exteriorDerivative) :
    dTypeMinus p (layer L p k a) = 0 := by
  let u := (smoothEquiv L k).symm (layer L p k a)
  have hu : InFiltration (p+1) (a - u) := by
    refine succ_of_layer_zero L (filtered_sub L ha (filtered_of_pure L hp _ (layer_pure L p a))) ?_
    suffices layer L p k (a-u) + layer L p k u = 0 + layer L p k u from add_right_cancel this
    rw [← map_add, smooth_sub_add, zero_add]
    exact (layer_of_pure L hp _ (layer_pure L p a)).symm
  have e := (layer_zero L _).mp hu.derivative p (Nat.lt_succ_self p)
  have e' := (layer_zero L _).mp h p (Nat.lt_succ_self p)
  rw [layer_d] at e e'
  have eu : smoothEquiv L k (a-u) + layer L p k a = smoothEquiv L k a := by
    have he : smoothEquiv L k u = layer L p k a := AddEquiv.apply_symm_apply _ _
    rw [← he, ← map_add, smooth_sub_add]
  have H := congrArg (differentialOnForms p) eu
  rw [map_add, differentialOnForms_apply, differentialOnForms_apply,
    differentialOnForms_apply, e, zero_add, e'] at H
  exact H

variable [IsZLattice ℝ L]

/-- For a form in F^p closed modulo F^(p+1), one can remove the
lowest layer by subtracting a constant form and a boundary in F^p. -/
theorem layer_representative (hp : p ≤ k) (a : SmoothForm E X (k+1))
    (ha : InFiltration p a) (h : InFiltration (p+1) a.exteriorDerivative) :
    ∃ (c : Alt (k+1) E) (b : SmoothForm E X k),
      K c = weight (k+1) p • c ∧ InFiltration (p+1) (a - invariant L c - b.exteriorDerivative) := by
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let _ : AddCommGroup (TorusSmoothForm L (k+1)) := (torusSmoothForms L (k+1)).addCommGroup
  let t := Module.finBasis ℤ L
  let z := layer L p _ a
  let c := formCoeff L t z 0
  have hz := layer_pure L p a
  have hc : K c = weight (k+1) p • c := coeff_pure L t p z hz 0
  let u := contractForm L t z
  refine ⟨c, (smoothEquiv L k).symm u, hc, ?_⟩
  have hc' : TorusSmoothForm.constant L _ c ∈ torusPureForms L p := by
    apply (mem_torusPureForms_iff L p _).mpr
    intro x
    rw [TorusSmoothForm.lift_constant]
    exact hc
  have e := dolbeault_homotopy L t p hp z hz
  rw [show dTypeMinus p z = 0 from layer_closed L (Nat.le.step hp) _ ha h, contractForm_zero, add_zero] at e
  refine succ_of_layer_zero L (filtered_sub L (filtered_sub L ha
    (filtered_of_pure L (Nat.le.step hp) _ hc'))
      (filtered_of_pure L hp u (contractForm_pure L t p z hz)).derivative) ?_
  let y := ((smoothEquiv L k).symm u).exteriorDerivative
  have eq : a - invariant L c - y + (y + invariant L c) = a := by
    rw [← add_assoc, smooth_sub_add, smooth_sub_add]
  have H := congrArg (layer L p _) eq
  rw [map_add, map_add, show layer L p _ y = dTypeMinus p u by
    unfold y; rw [layer_d, AddEquiv.apply_symm_apply],
    invariant, layer_of_pure L (Nat.le.step hp) _ hc'] at H
  exact add_right_cancel (H.trans (by rw [zero_add]; exact e.symm))

/-- The antiholomorphic-degree-zero endpoint has no incoming
Dolbeault boundary. Its closed lowest layer is already constant. -/
theorem boundary_representative (a : SmoothForm E X k)
    (ha : InFiltration k a) (h : InFiltration (k+1) a.exteriorDerivative) :
    ∃ c : Alt k E, InFiltration (k+1) (a - invariant L c) := by
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let t := Module.finBasis ℤ L
  let z := layer L k k a
  let c := formCoeff L t z 0
  have hz := layer_pure L k a
  have hc' : TorusSmoothForm.constant L _ c ∈ torusPureForms L k := by
    apply (mem_torusPureForms_iff L k _).mpr
    intro x
    rw [TorusSmoothForm.lift_constant]
    exact coeff_pure L t k z hz 0
  have e := dolbeault_homotopy_boundary L t k z hz
  rw [show dTypeMinus k z = 0 from layer_closed L le_rfl _ ha h,
    contractForm_zero, zero_add] at e
  refine ⟨c,succ_of_layer_zero L (filtered_sub L ha (filtered_of_pure L le_rfl _ hc')) ?_⟩
  have H := congrArg (layer L k k) (smooth_sub_add L a (invariant L c))
  rw [map_add,invariant,layer_of_pure L le_rfl _ hc'] at H
  exact add_right_cancel (H.trans (by rw [zero_add]; exact e.symm))

/-- A closed form modulo positive holomorphic degree has an invariant
representative modulo that filtration and an ordinary exact form. -/
theorem invariant_representative (a : SmoothForm E X (k+1))
    (h : InFiltration 1 a.exteriorDerivative) :
    ∃ (c : Alt (k+1) E) (b : SmoothForm E X k),
      K c = weight (k+1) 0 • c ∧ InFiltration 1 (a - invariant L c - b.exteriorDerivative) :=
  layer_representative L (Nat.zero_le k) a (fun _ _ hi => (Nat.not_lt_zero _ hi).elim) h

end TruthMines.Core.Geometry.Hodge.Semiregularity.Torus
