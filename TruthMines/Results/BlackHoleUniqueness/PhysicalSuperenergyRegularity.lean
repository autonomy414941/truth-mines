module

public import TruthMines.Results.BlackHoleUniqueness.NormalCurvatureComponentJet
public import TruthMines.Results.BlackHoleUniqueness.SignedNormalFrame
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonFrame
/-! # Regularity of the actual quadratic superenergy on test-field germs -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
open TruthMines.BlackHoleUniqueness.NormalCurvature
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
variable (g : LorentzianMetric I₄ M)
  (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
  (hg : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht) ht

/-- A genuine scalar function, not a pointwise tensor table. -/
def curvatureScalar (X Y Z V : Fld) (q : M) : ℝ := (W q).eval (X q) (Y q) (Z q) (V q)
def physicalScalar (X Y Z V : Fld) (q : M) : ℝ := belRobinson g (W q) (X q) (Y q) (Z q) (V q)
variable {p : M}

/-- An exact identity on an actual neighborhood. The variable raised frame
is not replaced by its signed point value in this identity. -/
theorem physicalScalar_eventually (N : SignedPointFrame g D p) (X Y Z V : Fld) :
    let f := g.toPseudoRiemannianMetric.pairField
    physicalScalar g D hg ht X Y Z V =ᶠ[𝓝 p]
      BelRobinson.FrameAlgebra.polynomial (curvatureScalar g D hg ht) N.field
        (raisedFields g.toPseudoRiemannianMetric N.field) X Y Z V
        (f X Y * Function.const M (1/2 : ℝ)) (f Z V * Function.const M (1/2 : ℝ)) (f X Y * f Z V * Function.const M (1/8 : ℝ)) := by
  let R := raisedFields g.toPseudoRiemannianMetric N.field
  have near := (moving_frame_metric g.toPseudoRiemannianMetric D hg N.basis N.field N.value N.diff N.normal).1
  filter_upwards [near] with q hq
  obtain ⟨B,hB⟩ := hq
  have dr : (fun i => (g.toPseudoRiemannianMetric.musical q).symm (B.coord i)) = fun i => R i q :=
    funext fun i => (raisedFields_in_basis g.toPseudoRiemannianMetric N.field B hB i).symm
  have dp : (⇑B : Fin 4 → TangentSpace I₄ q) = fun i => N.field i q := funext hB
  change belRobinson g (W q) (X q) (Y q) (Z q) (V q) = _
  rw [BelRobinson.eq_inFrame g (W q) B,dr,dp]
  simp only [BelRobinson.inFrame,BelRobinson.FrameAlgebra.polynomial,curvatureScalar,R,Function.const_apply,
    PseudoRiemannianMetric.pairField,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Finset.sum_apply,div_eq_mul_inv,one_mul]

/-- The original five metric contractions have differentiable evaluation
on any four differentiable tangent arguments. -/
theorem physicalScalar_differentiable (X Y Z V : Fld)
    (dX : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p) (dY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p) (dZ : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Z q)) p) (dV : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (V q)) p) :
    MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (physicalScalar g D hg ht X Y Z V) p := by
  obtain ⟨N⟩ := signedPointFrame_nonempty g D hg ht p
  let R := raisedFields g.toPseudoRiemannianMetric N.field
  let w := curvatureScalar g D hg ht
  let m := g.toPseudoRiemannianMetric.pairField
  let A := m X Y * Function.const M (1/2 : ℝ)
  let C := m Z V * Function.const M (1/2 : ℝ)
  let B := m X Y * m Z V * Function.const M (1/8 : ℝ)
  let ds (F : Fld) := MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (F q)) p
  let P (f _ : M → ℝ) := MDifferentiableAt I₄ 𝓘(ℝ,ℝ) f p
  let T (F _ : Fld) := ds F
  have r (i : Fin 4) : ds (R i) :=
    (raised_normal g.toPseudoRiemannianMetric D hg N.basis N.field N.value N.diff N.normal i).1
  have ab := g.toPseudoRiemannianMetric.pairField_mdifferentiableAt X Y p dX dY
  have cd := g.toPseudoRiemannianMetric.pairField_mdifferentiableAt Z V p dZ dV
  have cc (k : ℝ) : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (Function.const M k : M → ℝ) p := mdifferentiableAt_const
  have reg : P (BelRobinson.FrameAlgebra.polynomial w N.field R X Y Z V A C B)
      (BelRobinson.FrameAlgebra.polynomial w N.field R X Y Z V A C B) :=
    BelRobinson.FrameAlgebra.relation (a' := X) (b' := Y) (c' := Z) (d' := V) (gab' := A) (gcd' := C) (both' := B) P T (fun a b => a.add b) (fun a b => a.sub b)
      (fun a b => a.mul b) (fun a => MDifferentiableAt.sum fun i _ => a i) w w
      (fun dx dy dz dv => component_differentiable g.toPseudoRiemannianMetric D hg ht _ _ _ _ dx dy dz dv)
      N.field R N.field R N.diff r dX dY dZ dV (ab.mul (cc _)) (cd.mul (cc _)) ((ab.mul cd).mul (cc _))
  exact reg.congr_of_eventuallyEq (physicalScalar_eventually g D hg ht N X Y Z V)
/-- In the frozen formula the dual columns are signed primal columns, and
only the metric factors are frozen to their values at the reference point.
This formula agrees with the physical superenergy through first order. -/
def frozenFrame {p : M} (N : SignedPointFrame g D p) (a b c d : Fin 4) : M → ℝ :=
  let m := g.toPseudoRiemannianMetric.pairField
  let f := N.field
  let R (i : Fin 4) : Fld := fun q => BelRobinson.weight i • f i q
  let ab := Function.const M (m (f a) (f b) p)
  let cd := Function.const M (m (f c) (f d) p)
  BelRobinson.FrameAlgebra.polynomial (curvatureScalar g D hg ht) f R (f a) (f b) (f c) (f d)
    (ab * Function.const M (1/2 : ℝ)) (cd * Function.const M (1/2 : ℝ)) (ab * cd * Function.const M (1/8 : ℝ))

theorem physicalScalar_same_frozen (N : SignedPointFrame g D p) (a b c d : Fin 4) :
    ScalarFirstJet.Same I₄ p (physicalScalar g D hg ht (N.field a) (N.field b) (N.field c) (N.field d))
      (frozenFrame g D hg ht N a b c d) := by
  let ds (S : Fld) := MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (S q)) p
  let T (X Y : Fld) := ds X ∧ ds Y ∧ D X p = 0 ∧ D Y p = 0 ∧ X p = Y p
  let P := ScalarFirstJet.Same I₄ p
  let R := raisedFields g.toPseudoRiemannianMetric N.field
  let S (i : Fin 4) : Fld := fun q => BelRobinson.weight i • N.field i q
  let w := curvatureScalar g D hg ht
  let m := g.toPseudoRiemannianMetric.pairField
  have id (i : Fin 4) : T (N.field i) (N.field i) := ⟨N.diff i,N.diff i,N.normal i,N.normal i,rfl⟩
  have dual (i : Fin 4) : T (R i) (S i) := by
    have tr := raised_normal g.toPseudoRiemannianMetric D hg N.basis N.field N.value N.diff N.normal i
    let k : M → ℝ := Function.const M (BelRobinson.weight i)
    have hk : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) k p := mdifferentiableAt_const
    have dS : ds (S i) := hk.smul_section (N.diff i)
    have zS : D (S i) p = 0 := by
      change D (k • N.field i) p = 0
      rw [D.isCovariantDerivativeOnUniv.leibniz (N.diff i) hk,N.normal i]
      have dk : mvfderiv I₄ k p = 0 := mvfderiv_const _
      rw [dk]
      simp
    refine ⟨tr.1,dS,tr.2,zS,?_⟩
    change raisedFields _ _ _ _ = BelRobinson.weight i • N.field i p
    rw [raisedFields_in_basis g.toPseudoRiemannianMetric N.field N.basis (fun j => (N.value j).symm),
      BelRobinson.metric_raise_coord g N.basis N.signed,N.value]
  have cp : ∀ {i j k l i' j' k' l' : Fld}, T i i' → T j j' → T k k' → T l l' → P (w i j k l) (w i' j' k' l') := by
    intro i j k l i' j' k' l' hi hj hk hl
    exact component_same g.toPseudoRiemannianMetric D hg ht i j k l i' j' k' l'
      hi.1 hj.1 hk.1 hl.1 hi.2.1 hj.2.1 hk.2.1 hl.2.1
      hi.2.2.1 hj.2.2.1 hk.2.2.1 hl.2.2.1 hi.2.2.2.1 hj.2.2.2.1 hk.2.2.2.1 hl.2.2.2.1
      hi.2.2.2.2 hj.2.2.2.2 hk.2.2.2.2 hl.2.2.2.2
  have pair (i j : Fin 4) : P (m (N.field i) (N.field j)) (Function.const M (m (N.field i) (N.field j) p)) :=
    ScalarFirstJet.Same.const_of_zero (pairField_zero_firstJet g.toPseudoRiemannianMetric D hg (N.field i) (N.field j)
      (N.diff i) (N.diff j) (N.normal i) (N.normal j))
  have cc (r : ℝ) : P (Function.const M r) (Function.const M r) := ScalarFirstJet.Same.self mdifferentiableAt_const
  have fit := BelRobinson.FrameAlgebra.relation P T
    (fun u v => ScalarFirstJet.Same.add u v) (fun u v => ScalarFirstJet.Same.sub u v)
    (fun u v => ScalarFirstJet.Same.mul u v) (fun h => ScalarFirstJet.Same.sum h)
    w w cp N.field R N.field S id dual (id a) (id b) (id c) (id d)
    ((pair a b).mul (cc (1/2))) ((pair c d).mul (cc (1/2))) (((pair a b).mul (pair c d)).mul (cc (1/8)))
  exact (ScalarFirstJet.Same.of_eventually (physicalScalar_eventually g D hg ht N
    (N.field a) (N.field b) (N.field c) (N.field d)) fit.differentiable_left).trans fit

end TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
