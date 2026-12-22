module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.IntrinsicRodCorner
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TruthMines.Core.Geometry.Lorentzian.AtlasReference
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A regular boost–axis corner in Minkowski spacetime

This example uses the existing smooth Minkowski metric. It constructs the
existing atlas reference connection, which here is the Fréchet derivative and uses actual rotation and
boost Killing fields on the same spacetime. The time-zero slice passes
through their common fixed point. This checks that the full geometric
corner interface has a realization, including its Weyl and twist equations;
it is not an existence result for curved black-hole corner charts.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Set Bundle FiberBundle
open TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Manifold Matrix BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.MinkowskiCorner

noncomputable section

private abbrev V := ℝ × (Fin 3 → ℝ)
local notation "J" => 𝓘(ℝ,V)
private abbrev Field := (p : V) → TangentSpace J p

private theorem differentiable_section_iff (Y : Field) (p : V) :
    MDifferentiableAt J (𝓘(ℝ,V)).tangent (fun q => (⟨q,Y q⟩ : TangentBundle J V)) p ↔
      DifferentiableAt ℝ Y p := by
  rw [mdifferentiableAt_section]
  simp only [trivializationAt_model_space_apply]
  exact mdifferentiableAt_iff_differentiableAt

private abbrev flatConnection : CovariantDerivative J V (TangentSpace J : V → Type _) :=
  AtlasConnection.chosenFlat

private theorem model_chart_deriv (p : V) :
    mvfderiv J (OpenPartialHomeomorph.refl V) p = (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toContinuousLinearMap := by
  change mvfderiv J (@id V) p = _
  rw [mvfderiv_eq_fderiv (𝕜 := ℝ),fderiv_id]
  rfl

/-- On a vector-space manifold the existing torsion-free reference is the
actual Fréchet derivative. Only the general curved-space reference is
chosen afresh at each point. -/
private theorem flatConnection_eq_fderiv (Y : (p : V) → TangentSpace J p) (p : V) :
    flatConnection Y p = fderiv ℝ Y p := by
  change AtlasConnection.connectionFromCoefficients (chartAt V p) 0 Y p = _
  rw [chartAt_self_eq]
  unfold AtlasConnection.connectionFromCoefficients
  let Y0 : V → V := fun q => Y q
  have hv : AtlasConnection.coordinateVelocity (OpenPartialHomeomorph.refl V) Y = Y0 := by
    funext q
    unfold AtlasConnection.coordinateVelocity
    rw [model_chart_deriv]
    rfl
  rw [hv,model_chart_deriv,ContinuousLinearMap.inverse_equiv]
  apply ContinuousLinearMap.ext
  intro v
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
    ((mvfderiv J Y0 p + (0 : TangentSpace J p →L[ℝ] V)) v) = _
  rw [add_zero]
  have ev := mvfderiv_eq_fderiv (𝕜 := ℝ) (f := Y0) (x := p)
  rw [ev]
  rfl


private theorem bracket_eq (X Y : Field) (p : V) :
    VectorField.mlieBracket J X Y p = fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p) := by
  rw [← VectorField.mlieBracketWithin_univ,VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change fderivWithin ℝ Y univ p (X p) - fderivWithin ℝ X univ p (Y p) = _
  simp only [fderivWithin_univ]

private theorem flatConnection_torsion : flatConnection.torsion = 0 :=
  AtlasConnection.chosenFlat_torsion

private def HasMinkowskiComponents (g : PseudoRiemannianMetric J V) : Prop :=
  ∀ p u w : V, g.form p u w = -u.1*w.1 + ∑ i : Fin 3, u.2 i*w.2 i

private theorem flatConnection_compatible (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) : g.Compatible flatConnection := by
  intro p Y Z hY hZ v
  have eq : g.pairField Y Z = fun x => g.form p (Y x) (Z x) := by
    funext x
    exact (hflat x (Y x) (Z x)).trans (hflat p (Y x) (Z x)).symm
  rw [eq]
  have hd : mfderiv J 𝓘(ℝ,ℝ) (fun x => g.form p (Y x) (Z x)) p =
      fderiv ℝ (fun x => g.form p (Y x) (Z x)) p :=
    (mfderiv_eq_fderiv (𝕜 := ℝ)).trans rfl
  rw [hd]
  let L : V →L[ℝ] V →L[ℝ] ℝ := g.form p
  have dY : HasFDerivAt (fun q => L (Y q)) (L.comp (fderiv ℝ Y p)) p :=
    L.hasFDerivAt.comp p ((differentiable_section_iff Y p).mp hY).hasFDerivAt
  have dZ : HasFDerivAt (fun q => (Z q : V)) (fderiv ℝ Z p) p :=
    ((differentiable_section_iff Z p).mp hZ).hasFDerivAt
  have hD := dY.clm_apply dZ
  change fderiv ℝ (fun q => L (Y q) (Z q)) p (v : V) = _
  rw [hD.fderiv,flatConnection_eq_fderiv Y p,flatConnection_eq_fderiv Z p]
  change g.form p (Y p) (fderiv ℝ Z p v) + g.form p (fderiv ℝ Y p v) (Z p) =
    g.form p (fderiv ℝ Y p v) (Z p) + g.form p (fderiv ℝ Z p v) (Y p)
  rw [g.symmetric p (Y p) (fderiv ℝ Z p v),add_comm]

private def rotate : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (0, ![-x.2 1,x.2 0,0])
      map_add' := by
        intro x y
        apply Prod.ext
        · simp
        · funext i
          fin_cases i <;> simp [add_comm]
      map_smul' := by
        intro r x
        apply Prod.ext
        · simp
        · funext i
          fin_cases i <;> simp }

private def boost : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (x.2 2, ![0,0,x.1])
      map_add' := by
        intro x y
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i <;> simp
      map_smul' := by
        intro r x
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i <;> simp }

private def slice : (ℝ × ℝ) →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (0, ![x.1,0,x.2])
      map_add' := by
        intro x y
        apply Prod.ext
        · simp
        · funext i
          fin_cases i <;> simp
      map_smul' := by
        intro r x
        apply Prod.ext
        · simp
        · funext i
          fin_cases i <;> simp }

private theorem slice_tangent (p d : ℝ × ℝ) : rodSliceTangent (I := J) slice p d = slice d := by
  unfold rodSliceTangent
  rw [slice.hasFDerivAt.hasMFDerivAt.mfderiv]
  rfl

private theorem constant_field_deriv (B : V →L[ℝ] V) (p : V) : flatConnection B p = B :=
  (flatConnection_eq_fderiv (fun q => B q) p).trans B.fderiv

private theorem linear_killing (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (B : V →L[ℝ] V)
    (hskew : ∀ p u v : V, g.form p (B u) v + g.form p (B v) u = 0) :
    g.IsIntrinsicKillingOn B (Set.range slice) := by
  apply (g.isIntrinsicKillingOn_iff_deformation flatConnection (flatConnection_compatible g hflat)
    flatConnection_torsion B _ (fun p _ =>
      (differentiable_section_iff B p).mpr B.differentiableAt)).mpr
  intro p _
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [PseudoRiemannianMetric.deformation,constant_field_deriv]
  exact hskew p u v

private theorem rotate_killing (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) : g.IsIntrinsicKillingOn rotate (Set.range slice) := by
  apply linear_killing g hflat
  intro p u v
  rw [hflat,hflat]
  change -(0:ℝ)*v.1 + ∑ i, ![-u.2 1,u.2 0,0] i*v.2 i +
    (-(0:ℝ)*u.1 + ∑ i, ![-v.2 1,v.2 0,0] i*u.2 i) = 0
  simp [Fin.sum_univ_three]
  ring

private theorem boost_killing (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) : g.IsIntrinsicKillingOn boost (Set.range slice) := by
  apply linear_killing g hflat
  intro p u v
  rw [hflat,hflat]
  change -u.2 2*v.1 + ∑ i, ![(0:ℝ),0,u.1] i*v.2 i +
    (-v.2 2*u.1 + ∑ i, ![(0:ℝ),0,v.1] i*u.2 i) = 0
  simp [Fin.sum_univ_three]
  ring

private theorem rotation_and_boost_commute (p : V) : VectorField.mlieBracket J rotate boost p = 0 := by
  rw [bracket_eq (fun x => rotate x) (fun x => boost x)]
  change fderiv ℝ boost p (rotate p) - fderiv ℝ rotate p (boost p) = 0
  rw [rotate.fderiv,boost.fderiv]
  change ((0, ![(0:ℝ),0,0]) - (0, ![-(0:ℝ),0,0]) : V) = 0
  simp

private def splitCoordinates : (Fin 4 → ℝ) ≃ₗ[ℝ] V where
  toFun v := (v 0, fun i => v i.succ)
  invFun v := Fin.cons v.1 v.2
  left_inv v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def frame (_ : V) : Module.Basis (Fin 4) ℝ V :=
  (Pi.basisFun ℝ (Fin 4)).map splitCoordinates

private theorem frame_head (p : V) (i : Fin 4) :
    (frame p i).1 = if i = 0 then 1 else 0 := by
  classical
  simp [frame,Pi.basisFun_apply,splitCoordinates,Pi.single_apply,eq_comm]

private theorem frame_tail (p : V) (i : Fin 4) (j : Fin 3) :
    (frame p i).2 j = if i = j.succ then 1 else 0 := by
  classical
  simp [frame,Pi.basisFun_apply,splitCoordinates,Pi.single_apply,eq_comm]

private abbrev axialUnit : V := (0, ![0,1,0])
private abbrev boostUnit : V := (1, 0)

private theorem frame_axial (p : V) : frame p 2 = axialUnit := by
  apply Prod.ext
  · simp [frame_head]
  · funext i
    fin_cases i <;> norm_num [frame_tail,axialUnit]

private theorem rotation_factor (p : ℝ × ℝ) : rotate (slice p) = p.1 • axialUnit := by
  apply Prod.ext
  · change (0:ℝ) = p.1*0
    simp
  · funext i
    change ![-(0:ℝ),p.1,0] i = p.1 * ![(0:ℝ),1,0] i
    fin_cases i <;> simp

private theorem boost_factor (p : ℝ × ℝ) : boost (slice p) = p.2 • boostUnit := by
  apply Prod.ext
  · change p.2 = p.2*1
    simp
  · funext i
    change ![(0:ℝ),0,0] i = p.2 * 0
    fin_cases i <;> simp

private def signature (i : Fin 4) : ℝ := if i=0 then -1 else 1

private theorem signed_gram (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (p : V) :
    ChartMetricGram.gram (I := J) g p (frame p) = Matrix.diagonal signature := by
  ext i j
  change g.form p (frame p i) (frame p j) = _
  rw [hflat]
  simp only [frame_head,frame_tail,Fin.sum_univ_three,Matrix.diagonal_apply,signature]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem signed_gram_inverse (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (p : V) :
    (ChartMetricGram.gram g p (frame p))⁻¹ = Matrix.diagonal signature := by
  rw [signed_gram g hflat p]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : i = 0 <;> simp [signature,h]

private theorem exterior_support (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (p : V) (i j : Fin 4) (hi : i ≠ 2) (hj : j ≠ 2) :
    axialDualExteriorAt g flatConnection rotate p (frame p i) (frame p j) = 0 := by
  unfold axialDualExteriorAt
  rw [constant_field_deriv,hflat,hflat]
  change -(0:ℝ)*(frame p j).1 + ∑ k, ![-(frame p i).2 1,(frame p i).2 0,0] k*(frame p j).2 k -
    (-(0:ℝ)*(frame p i).1 + ∑ k, ![-(frame p j).2 1,(frame p j).2 0,0] k*(frame p i).2 k) = 0
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    neg_zero,zero_mul,mul_comm,zero_add]
  have hi' : (frame p i).2 1 = 0 := by simpa [frame_tail] using hi
  have hj' : (frame p j).2 1 = 0 := by simpa [frame_tail] using hj
  simp [hi',hj']

private theorem raised_support (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (p : V) (i j : Fin 4) (hi : i ≠ 2) (hj : j ≠ 2) :
    raisedAxialDualExteriorAt g flatConnection rotate p (frame p) i j = 0 := by
  unfold raisedAxialDualExteriorAt
  simp only [signed_gram_inverse g hflat p]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
  by_cases ha : i = a
  · by_cases hb : j = b
    · subst a; subst b
      exact mul_eq_zero.mpr (Or.inr (exterior_support g hflat p i j hi hj))
    · simp [Matrix.diagonal_apply,hb]
  · simp [Matrix.diagonal_apply,ha]

private theorem twist_kernel_zero (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (p : V) (w : V) :
    axialTwistKernelAt g flatConnection rotate p (frame p) axialUnit w = 0 := by
  unfold axialTwistKernelAt
  apply mul_eq_zero.mpr
  right
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  by_cases hi : i = 2
  · subst i
    have h : tangentVolume4 g p (frame p) ![w,axialUnit,frame p 2,frame p j] = 0 := by
      apply AlternatingMap.map_eq_zero_of_eq (i := (1:Fin 4)) (j := (2:Fin 4))
      · exact (frame_axial p).symm
      · decide
    exact mul_eq_zero.mpr (Or.inr h)
  · by_cases hj : j = 2
    · subst j
      have h : tangentVolume4 g p (frame p) ![w,axialUnit,frame p i,frame p 2] = 0 := by
        apply AlternatingMap.map_eq_zero_of_eq (i := (1:Fin 4)) (j := (3:Fin 4))
        · exact (frame_axial p).symm
        · decide
      exact mul_eq_zero.mpr (Or.inr h)
    · exact mul_eq_zero.mpr (Or.inl (raised_support g hflat p i j hi hj))

private def coefficients : RegularCornerCoefficients :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0⟩

private def height (p : ℝ × ℝ) : ℝ := (p.2^2-p.1^2)/2

private theorem regular : coefficients.RegularAtCorner := by
  constructor <;> simp [coefficients,continuousAt_const]

private theorem height_axis (p : ℝ × ℝ) :
    HasDerivAt (fun u => height (u,p.2)) (-p.1) p.1 := by
  have h := ((hasDerivAt_const p.1 (p.2^2)).sub ((hasDerivAt_id' p.1).pow 2)).div_const 2
  convert h using 1; simp [height]; ring

private theorem height_horizon (p : ℝ × ℝ) :
    HasDerivAt (fun v => height (p.1,v)) p.2 p.2 := by
  have h := (((hasDerivAt_id' p.2).pow 2).sub_const (p.1^2)).div_const 2
  convert h using 1; simp [height]; ring

private theorem conjugacy (R : ℝ) : WeylConjugacyOn coefficients height (closedCornerQuadrant R) := by
  refine WeylConjugacyOn.of_factorDerivatives
    (fun p _ => by simpa [coefficients] using hasDerivAt_const p.1 (1:ℝ))
    (fun p _ => by simpa [coefficients] using hasDerivAt_const p.2 (1:ℝ)) ?_ ?_
  · intro p _
    rw [coefficients.hodge_axis]
    simpa [RegularCornerCoefficients.axisRate,RegularCornerCoefficients.metric,
      coefficients,Matrix.det_fin_two] using height_axis p
  · intro p _
    rw [coefficients.hodge_horizon]
    simpa [RegularCornerCoefficients.horizonRate,RegularCornerCoefficients.metric,
      coefficients,Matrix.det_fin_two] using height_horizon p

private theorem pairing_axis_axis (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (x : V) : g.form x axialUnit axialUnit = 1 := by
  rw [hflat x axialUnit axialUnit]
  norm_num [axialUnit,Fin.sum_univ_three]

private theorem pairing_axis_boost (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (x : V) : g.form x axialUnit boostUnit = 0 := by
  rw [hflat x axialUnit boostUnit]
  norm_num [axialUnit,boostUnit,Fin.sum_univ_three]

private theorem pairing_boost_boost (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (x : V) : g.form x boostUnit boostUnit = -1 := by
  rw [hflat x boostUnit boostUnit]
  norm_num [boostUnit,Fin.sum_univ_three]

private def intrinsicCorner (g : PseudoRiemannianMetric J V) (hflat : HasMinkowskiComponents g) (R : ℝ) :
    IntrinsicRodCorner g flatConnection rotate boost slice R height (fun _ => 0) where
  coefficients := coefficients
  omegaH := 0
  axialFrame := fun _ => axialUnit
  boostFrame := fun _ => boostUnit
  orientedFrame := fun p => frame (slice p)
  regular := regular
  center_height := by norm_num [height]
  compatible_connection := flatConnection_compatible g hflat
  torsion_free_connection := flatConnection_torsion
  axial_killing := rotate_killing g hflat
  stationary_killing := boost_killing g hflat
  commuting_generators := fun p _ => rotation_and_boost_commute p
  conjugacy := conjugacy R
  axial_generator := fun p _ => rotation_factor p
  corotating_generator := by
    intro p _
    simpa only [zero_smul,add_zero] using boost_factor p
  radius_factor := by
    intro p _
    rw [pairing_axis_boost g hflat,pairing_axis_axis g hflat,pairing_boost_boost g hflat]
    norm_num [coefficients]
  quotient_metric := by
    intro p _ i j
    rw [slice_tangent,slice_tangent,hflat]
    fin_cases i <;> fin_cases j <;> norm_num [RegularCornerCoefficients.metric,coefficients,slice,
      Fin.sum_univ_three,LinearMap.coe_toContinuousLinearMap]
  horizontal_slice := by
    intro p _ d
    rw [slice_tangent,hflat,hflat]
    change -(0:ℝ)*(0:ℝ) + ∑ i, ![d.1,0,d.2] i* ![-(0:ℝ),p.1,0] i = 0 ∧
      -(0:ℝ)*p.2 + ∑ i, ![d.1,0,d.2] i* ![(0:ℝ),0,0] i = 0
    simp [Fin.sum_univ_three]
  axial_positive := by rw [pairing_axis_axis g hflat]; exact zero_lt_one
  axial_factor_cont := by simpa only [pairing_axis_axis g hflat] using
    (continuousAt_const (x := (0 : ℝ × ℝ)) (y := (1:ℝ)))
  twist_factor_cont := by simpa only [twist_kernel_zero g hflat] using
    (continuousAt_const (x := (0 : ℝ × ℝ)) (y := (0:ℝ)))
  twist_differential := by
    intro p _
    have hz (w : V) : axialTwistAt g flatConnection rotate (slice p) (frame (slice p)) w = 0 := by
      rw [axialTwistAt_of_axis_factor g flatConnection rotate (slice p) (frame (slice p))
        (rotation_factor p),twist_kernel_zero g hflat,mul_zero]
    simpa only [hz] using ⟨hasDerivAt_const p.1 (0:ℝ),hasDerivAt_const p.2 (0:ℝ)⟩

/-- The full intrinsic corner hypotheses hold in the constant Lorentz-signature
Minkowski metric, for the rotation–boost corner and its genuine (zero) twist.
This asserts a realization of the geometric input, not just guessed values
for the scalar coefficients or the limiting inequalities. -/
theorem exists_regular_corner (R : ℝ) :
    ∃ (g : LorentzianMetric 𝓘(ℝ,ℝ × (Fin 3 → ℝ)) (ℝ × (Fin 3 → ℝ)))
      (D : CovariantDerivative 𝓘(ℝ,ℝ × (Fin 3 → ℝ)) (ℝ × (Fin 3 → ℝ))
        (TangentSpace 𝓘(ℝ,ℝ × (Fin 3 → ℝ)) : (ℝ × (Fin 3 → ℝ)) → Type))
      (η ξ : (p : ℝ × (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ,ℝ × (Fin 3 → ℝ)) p),
      (∀ p u v : ℝ × (Fin 3 → ℝ), g.form p u v = -u.1*v.1 + ∑ i : Fin 3, u.2 i*v.2 i) ∧
      Nonempty (IntrinsicRodCorner g.toPseudoRiemannianMetric D η ξ (fun p => (0,![p.1,0,p.2]))
        R (fun p => (p.2^2-p.1^2)/2) (fun _ => 0)) := by
  obtain ⟨g,hg,_⟩ := MinkowskiWitness.flat_slice_pairing 3
  exact ⟨g,flatConnection,rotate,boost,hg,⟨intrinsicCorner g.toPseudoRiemannianMetric hg R⟩⟩

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.MinkowskiCorner
