module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.ProcaConstraint
import Mathlib.Tactic.Ring

/-! # Intrinsic conservation of the classical Einstein matter sources

The scalar, source-free Maxwell and massive Proca stress-energy tensors
are conserved by their own genuine field equations. The Proca
transversality is derived, not imposed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian

open TruthMines.Core.AlgebraicGeometry.Hodge SpacelikeMarking CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

namespace SpacelikeMarking

variable (D : Conn) (g : PseudoRiemannianMetric I₀ M) (p : M)
variable (K L : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
variable (hK : BilinearDifferentiableAt K p) (hL : BilinearDifferentiableAt L p)

theorem bilinearDifferentiableAt_add (p : M) (K L : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (hK : BilinearDifferentiableAt K p) (hL : BilinearDifferentiableAt L p) : BilinearDifferentiableAt (fun q => K q + L q) p := by
  intro Y Z hY hZ
  have e : (fun q => (K q+L q) (Y q) (Z q)) =
      (fun q => K q (Y q) (Z q)) + (fun q => L q (Y q) (Z q)) := rfl
  rw [e]
  exact (hK Y Z hY hZ).add (hL Y Z hY hZ)

theorem bilinearDifferentiableAt_const_smul (p : M) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (hK : BilinearDifferentiableAt K p) (a : ℝ) : BilinearDifferentiableAt (fun q => a • K q) p := by
  intro Y Z hY hZ
  have e : (fun q => (a • K q) (Y q) (Z q)) = (fun _ : M => a) * (fun q => K q (Y q) (Z q)) := rfl
  rw [e]
  exact mdifferentiableAt_const.mul (hK Y Z hY hZ)

private theorem secondFormRate_add (D : Conn) (p : M) (K L : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (hK : BilinearDifferentiableAt K p) (hL : BilinearDifferentiableAt L p) (t u v : TangentSpace I₀ p) :
    covariantSecondFormAt D (fun q => K q + L q) p t u v =
      covariantSecondFormAt D K p t u v + covariantSecondFormAt D L p t u v := by
  let Y := extend E u
  let Z := extend E v
  have dy : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
  have dz : MDiffAt (T% Z) p := mdifferentiableAt_extend I₀ E v
  unfold covariantSecondFormAt covariantSecondFormAlong
  simp only [extend_apply_self]
  change mvfderiv I₀ (fun q => K q (Y q) (Z q) + L q (Y q) (Z q)) p t - _ - _ = _
  rw [show (fun q => K q (Y q) (Z q) + L q (Y q) (Z q)) =
     (fun q => K q (Y q) (Z q)) + (fun q => L q (Y q) (Z q)) from rfl,
    mvfderiv_add (hK Y Z dy dz) (hL Y Z dy dz)]
  simp only [add_apply]
  ring

private theorem secondFormRate_const_smul (D : Conn) (p : M) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (hK : BilinearDifferentiableAt K p) (a : ℝ) (t u v : TangentSpace I₀ p) :
    covariantSecondFormAt D (fun q => a • K q) p t u v =
      a * covariantSecondFormAt D K p t u v := by
  let Y := extend E u
  let Z := extend E v
  have dy : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
  have dz : MDiffAt (T% Z) p := mdifferentiableAt_extend I₀ E v
  unfold covariantSecondFormAt covariantSecondFormAlong
  simp only [extend_apply_self]
  change mvfderiv I₀ ((fun _ : M => a) * (fun q => K q (Y q) (Z q))) p t - _ - _ = _
  rw [mvfderiv_mul (show MDiffAt (fun _ : M => a) p from mdifferentiableAt_const) (hK Y Z dy dz)]
  simp only [mvfderiv_const,smul_eq_mul,smul_apply,add_apply,zero_apply,mul_zero,zero_add,add_zero]
  ring

/-- Covariant divergence is additive on actual differentiable tensor fields. -/
theorem bilinearDivergence_add (g : PseudoRiemannianMetric I₀ M) (D : Conn) (p : M)
    (K L : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (hK : BilinearDifferentiableAt K p) (hL : BilinearDifferentiableAt L p) (w : TangentSpace I₀ p) :
    bilinearDivergence g D (fun q => K q+L q) p (bilinearDifferentiableAt_add p K L hK hL) w =
      bilinearDivergence g D K p hK w + bilinearDivergence g D L p hL w := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I₀ p)
  rw [bilinearDivergence_in_basis g D _ _ _ b,
    bilinearDivergence_in_basis g D _ _ _ b,bilinearDivergence_in_basis g D _ _ _ b]
  simp only [secondFormRate_add D p K L hK hL,mul_add,Finset.sum_add_distrib]

/-- A constant scalar multiplies the genuine divergence. -/
theorem bilinearDivergence_const_smul (g : PseudoRiemannianMetric I₀ M) (D : Conn) (p : M)
    (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (hK : BilinearDifferentiableAt K p) (a : ℝ) (w : TangentSpace I₀ p) :
    bilinearDivergence g D (fun q => a • K q) p (bilinearDifferentiableAt_const_smul p K hK a) w =
      a * bilinearDivergence g D K p hK w := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I₀ p)
  rw [bilinearDivergence_in_basis g D _ _ _ b,bilinearDivergence_in_basis g D _ _ _ b]
  simp only [secondFormRate_const_smul D p K hK a,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end SpacelikeMarking

variable (D : Conn)
variable (G : LorentzianMetric I₀ M) (hm : G.toPseudoRiemannianMetric.Compatible D)
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
    (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
variable (ht : D.torsion = 0)

/-- The actual scalar equation `□φ = V'(φ)`, for the native scalar field
and its potential. It uses the same geometric wave operator as the
stress-energy identity. For the classical field equation the potential
is smooth, as required by the conservation theorem below. -/
def ScalarEquation (D : Conn) (G : LorentzianMetric I₀ M) (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ φ) (V : ℝ → ℝ) : Prop :=
  ∀ p, scalarWave G.toPseudoRiemannianMetric D φ hφ p = deriv V (φ p)

/-- The covariant divergence of the genuine scalar stress vanishes on
solutions of the actual scalar equation, in arbitrary Lorentzian dimension. -/
theorem scalar_conservation (D : Conn) (G : LorentzianMetric I₀ M)
    (hm : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ φ)
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hEq : ScalarEquation D G φ hφ V) (p : M) :
    let hU : MDiffAt (V ∘ φ) p :=
      ((hV.differentiable (by simp) (φ p)).mdifferentiableAt).comp p (hφ.mdifferentiableAt (by simp))
    bilinearDivergence G.toPseudoRiemannianMetric D (scalarStress G.toPseudoRiemannianMetric φ hφ V) p
      (covectorStress_differentiable G.toPseudoRiemannianMetric D hm _ _ p hU) = 0 := by
  dsimp only
  ext w
  rw [scalarStress_divergence G.toPseudoRiemannianMetric D hm ht φ hφ V hV p w,hEq p,sub_self,zero_mul,zero_apply]

/-- The source-free Maxwell equations in the genuine exterior calculus. -/
def MaxwellEquation (D : Conn) (G : LorentzianMetric I₀ M) (A : CoefficientSmoothForm E M ℝ 2) : Prop :=
  A.exteriorDerivative.field = 0 ∧ ∀ p, maxwellCurrent G.toPseudoRiemannianMetric D A p = 0

/-- The intrinsic Maxwell stress is covariantly conserved, in arbitrary
Lorentzian dimension, on source-free Maxwell fields. -/
theorem maxwell_conservation (D : Conn) (G : LorentzianMetric I₀ M)
    (hm : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (A : CoefficientSmoothForm E M ℝ 2)
    (hA : MaxwellEquation D G A) (p : M) :
    bilinearDivergence G.toPseudoRiemannianMetric D (maxwellStress G.toPseudoRiemannianMetric A) p
      (maxwellStress_differentiable G.toPseudoRiemannianMetric D hm A p) = 0 := by
  ext w
  rw [maxwellStress_divergence D G hm ht A hA.1 p w,hA.2 p]
  unfold PseudoRiemannianMetric.covectorPair
  rw [show (0 : TangentSpace I₀ p →L[ℝ] ℝ).toLinearMap = 0 from rfl,map_zero,map_zero]
  exact (zero_apply _).symm

/-- The true Proca stress, with the kinetic field-strength term and the
massive quadratic potential term. Here μ is the square of the physical mass. -/
def procaStress (G : LorentzianMetric I₀ M) (A : CoefficientSmoothForm E M ℝ 1) (μ : ℝ) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  maxwellStress G.toPseudoRiemannianMetric A.exteriorDerivative p +
    μ • covectorStress G.toPseudoRiemannianMetric A (fun _ => 0) p

theorem procaStress_differentiable (D : Conn) (G : LorentzianMetric I₀ M)
    (hm : G.toPseudoRiemannianMetric.Compatible D) (A : CoefficientSmoothForm E M ℝ 1) (μ : ℝ) (p : M) :
    BilinearDifferentiableAt (procaStress G A μ) p :=
  bilinearDifferentiableAt_add p _ _
    (maxwellStress_differentiable G.toPseudoRiemannianMetric D hm A.exteriorDerivative p)
    (bilinearDifferentiableAt_const_smul p _
      (covectorStress_differentiable G.toPseudoRiemannianMetric D hm A (fun _ => 0) p
        mdifferentiableAt_const) μ)

/-- The intrinsic Proca stress-energy is conserved by its own equation.
This uses the derived Lorenz constraint, not any additional hypothesis. -/
theorem proca_conservation (D : Conn) (G : LorentzianMetric I₀ M)
    (hm : G.toPseudoRiemannianMetric.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (ht : D.torsion = 0) (A : CoefficientSmoothForm E M ℝ 1) (μ : ℝ)
    (hA : ProcaEquation G.toPseudoRiemannianMetric D A μ) (p : M) :
    bilinearDivergence G.toPseudoRiemannianMetric D (procaStress G A μ) p
      (procaStress_differentiable D G hm A μ p) = 0 := by
  let g := G.toPseudoRiemannianMetric
  let H := covariantOneForm D A p
  let α := formOne A p
  let F := formTwo A.exteriorDerivative p
  have htr : μ * g.metricTrace p H = 0 :=
    maxwellCurrent_multiple_trace_zero D hs G hm ht A.exteriorDerivative A μ hA p
  ext w
  have hF : F w = H w - H.flip w := by
    ext v
    change A.exteriorDerivative.field p ![w,v] = _
    rw [exteriorDerivative_one_eq_covariant D ht A p w v]
    rfl
  change bilinearDivergence g D (fun q => maxwellStress g A.exteriorDerivative q +
    μ • covectorStress g A (fun _ => 0) q) p _ w = 0
  have dK := maxwellStress_differentiable g D hm A.exteriorDerivative p
  have dL := covectorStress_differentiable g D hm A (fun _ => 0) p mdifferentiableAt_const
  rw [bilinearDivergence_add g D p _ _ dK (bilinearDifferentiableAt_const_smul p _ dL μ) w,
    bilinearDivergence_const_smul g D p _ dL μ w,
    maxwellStress_divergence D G hm ht A.exteriorDerivative A.exteriorDerivative_exteriorDerivative p w,
    covectorStress_divergence g D hm A (fun _ => 0) p mdifferentiableAt_const w,
    hA p]
  change g.covectorPair p (μ • α) (F w) + μ * (g.metricTrace p H * α w +
    g.covectorPair p (H.flip w) α - g.covectorPair p (H w) α -
    mvfderiv I₀ (fun _ : M => (0:ℝ)) p w) = 0
  have hp : g.covectorPair p (μ • α) (F w) =
      μ * (g.covectorPair p (H w) α - g.covectorPair p (H.flip w) α) := by
    rw [g.covectorPair_symm p,hF]
    unfold PseudoRiemannianMetric.covectorPair
    simp only [map_smul,ContinuousLinearMap.coe_smul',Pi.smul_apply,smul_eq_mul]
    change μ * α ((g.musical p).symm ((H w).toLinearMap - (H.flip w).toLinearMap)) = _
    rw [map_sub,map_sub]
  rw [hp,mvfderiv_const,zero_apply]
  calc
    _ = (μ * g.metricTrace p H) * α w := by ring
    _ = 0 := by rw [htr,zero_mul]

end TruthMines.Core.Geometry.Lorentzian
