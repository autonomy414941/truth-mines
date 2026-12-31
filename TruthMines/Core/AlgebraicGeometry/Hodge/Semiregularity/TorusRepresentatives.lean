module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.TorusFiltration
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultHomotopy

/-!
# Representatives for the torus obstruction space

The degree-two source of the scalar semiregularity map is computed
by the smooth Dolbeault complex in bidegree (0,2). The invariant
representative comes from the torus Fourier contraction.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus

open TorusHodge TorusHodge.Spectral Forms TorusDolbeault
open TorusDolbeaultFourier TorusFourierSynthesis TorusDolbeaultModes TorusDolbeaultSymbols
open scoped ContDiff Manifold

attribute [local instance] torusChartedSpace torus_isRealManifold torus_isManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] {k : ℕ}

local notation "X" => ComplexTorus L

private def anti (k : ℕ) : SmoothForm E X k →+ TorusSmoothForm L k where
  toFun a := formWeightPart 0 (smoothEquiv L k a)
  map_zero' := by
    apply TorusSmoothForm.ext_of_lift
    rw [map_zero, lift_formWeightPart, TorusSmoothForm.lift_zero]
    funext x
    exact map_zero (boundedWeight (k := k) (E := E) 0)
  map_add' a b := by
    apply TorusSmoothForm.ext_of_lift
    rw [map_add, lift_formWeightPart, TorusSmoothForm.lift_add, TorusSmoothForm.lift_add,
      lift_formWeightPart, lift_formWeightPart]
    funext x
    exact map_add (boundedWeight (k := k) (E := E) 0) _ _

omit [FiniteDimensional ℝ E] in
private theorem proj_zero (a : SmoothForm E X k) :
    InFiltration 1 a ↔ anti L k a = 0 := by
  change _ ↔ formWeightPart 0 (smoothEquiv L k a) = 0
  constructor
  · intro h
    apply TorusSmoothForm.ext_of_lift
    rw [lift_formWeightPart, TorusSmoothForm.lift_zero]
    funext x
    rw [Function.comp_apply, boundedWeight_eq, TorusSmoothForm.lift_apply]
    exact h _ 0 (by decide)
  · intro h x i hi
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain rfl : i = 0 := by omega
    have H := congrFun (congrArg TorusSmoothForm.lift h) y
    rw [lift_formWeightPart, Function.comp_apply, boundedWeight_eq, TorusSmoothForm.lift_apply,
      TorusSmoothForm.lift_zero] at H
    exact H

omit [FiniteDimensional ℝ E] in
private theorem anti_pure (a : SmoothForm E X k) :
    anti L k a ∈ torusPureForms L 0 := by
  apply (mem_torusPureForms_iff L 0 _).mpr
  intro x
  change K ((formWeightPart 0 (smoothEquiv L k a)).lift x) =
    weight k 0 • (formWeightPart 0 (smoothEquiv L k a)).lift x
  rw [lift_formWeightPart, Function.comp_apply, boundedWeight_eq]
  exact (K_split _).2 _

omit [FiniteDimensional ℝ E] in
private theorem anti_of_pure (b : TorusSmoothForm L k) (hb : b ∈ torusPureForms L 0) :
    anti L k ((smoothEquiv L k).symm b) = b := by
  change formWeightPart 0 (smoothEquiv L k ((smoothEquiv L k).symm b)) = b
  rw [AddEquiv.apply_symm_apply]
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [lift_formWeightPart, Function.comp_apply, boundedWeight_eq,
    isolateWeight_eq_of_eigen K k 0 0 (Nat.zero_le k)
      ((mem_torusPureForms_iff L 0 _).mp hb x), ite_eq_left rfl]

omit [FiniteDimensional ℝ E] in
private theorem anti_d (a : SmoothForm E X k) :
    anti L (k+1) a.exteriorDerivative = dTypeMinus 0 (smoothEquiv L k a) := by
  change formWeightPart 0 (smoothEquiv L _ a.exteriorDerivative) = _
  rw [exteriorD, dTypeMinus_eq_projection]

omit [FiniteDimensional ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem smooth_sub_add (a b : SmoothForm E X k) : a - b + b = a :=
  sub_add_cancel a b

omit [FiniteDimensional ℝ E] in
private theorem anti_closed (a : SmoothForm E X k) (h : InFiltration 1 a.exteriorDerivative) :
    dTypeMinus 0 (anti L k a) = 0 := by
  let u := (smoothEquiv L k).symm (anti L k a)
  have hu : InFiltration 1 (a - u) := by
    rw [proj_zero]
    suffices anti L k (a-u) + anti L k u = 0 + anti L k u from add_right_cancel this
    rw [← map_add, smooth_sub_add, zero_add]
    exact (anti_of_pure L _ (anti_pure L a)).symm
  have e := (proj_zero L _).mp hu.derivative
  have e' := (proj_zero L _).mp h
  rw [anti_d] at e e'
  have eu : smoothEquiv L k (a-u) + anti L k a = smoothEquiv L k a := by
    have he : smoothEquiv L k u = anti L k a := AddEquiv.apply_symm_apply _ _
    rw [← he, ← map_add, smooth_sub_add]
  have H := congrArg (differentialOnForms 0) eu
  rw [map_add, differentialOnForms_apply, differentialOnForms_apply,
    differentialOnForms_apply, e, zero_add, e'] at H
  exact H

variable [IsZLattice ℝ L]

/-- A closed form modulo positive holomorphic degree has an invariant
representative modulo that filtration and an ordinary exact form. -/
theorem invariant_representative (a : SmoothForm E X (k+1))
    (h : InFiltration 1 a.exteriorDerivative) :
    ∃ (c : Alt (k+1) E) (b : SmoothForm E X k),
      K c = weight (k+1) 0 • c ∧ InFiltration 1 (a - invariant L c - b.exteriorDerivative) := by
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let _ : AddCommGroup (TorusSmoothForm L (k+1)) := (torusSmoothForms L (k+1)).addCommGroup
  let t := Module.finBasis ℤ L
  let z := anti L _ a
  let c := formCoeff L t z 0
  have hz := anti_pure L a
  have hc : K c = weight (k+1) 0 • c := coeff_pure L t 0 z hz 0
  let u := contractForm L t z
  refine ⟨c, (smoothEquiv L k).symm u, hc, ?_⟩
  have hc' : TorusSmoothForm.constant L _ c ∈ torusPureForms L 0 := by
    apply (mem_torusPureForms_iff L 0 _).mpr
    intro x
    rw [TorusSmoothForm.lift_constant]
    exact hc
  have e := dolbeault_homotopy L t 0 (Nat.zero_le k) z hz
  rw [show dTypeMinus 0 z = 0 from anti_closed L _ h, contractForm_zero, add_zero] at e
  rw [proj_zero]
  let y := ((smoothEquiv L k).symm u).exteriorDerivative
  have eq : a - invariant L c - y + (y + invariant L c) = a := by
    rw [← add_assoc, smooth_sub_add, smooth_sub_add]
  have H := congrArg (anti L _) eq
  rw [map_add, map_add, show anti L _ y = dTypeMinus 0 u by
    unfold y; rw [anti_d, AddEquiv.apply_symm_apply],
    invariant, anti_of_pure L _ hc'] at H
  exact add_right_cancel (H.trans (by rw [zero_add]; exact e.symm))

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus
