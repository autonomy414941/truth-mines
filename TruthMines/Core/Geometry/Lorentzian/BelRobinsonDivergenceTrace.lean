module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonRateTensorial
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
/-! # Intrinsic tangent trace of the differentiated physical superenergy -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace TruthMines.Core.Geometry.Lorentzian.BelRobinson
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
private def directionalForm (g : LorentzianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
    (X Y Z V : Fld) (p : M) : TangentSpace I₀ p →ₗ[ℝ] ℝ :=
  let W := loweredRiemann g.toPseudoRiemannianMetric D hs ht
  let B := asFour g (W p)
  let m := ![X p,Y p,Z p,V p]
  (mvfderiv I₀ (fun q => belRobinson g (W q) (X q) (Y q) (Z q) (V q)) p).toLinearMap -
    (B.toLinearMap m 0).comp (D X p).toLinearMap - (B.toLinearMap m 1).comp (D Y p).toLinearMap -
    (B.toLinearMap m 2).comp (D Z p).toLinearMap - (B.toLinearMap m 3).comp (D V p).toLinearMap
private theorem directionalForm_apply (g : LorentzianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0) (X Y Z V : Fld) (p : M) (t : TangentSpace I₀ p) :
    directionalForm g D hs ht X Y Z V p t = physicalCovariantRate g D hs ht X Y Z V p t := by
  classical
  simp only [directionalForm,physicalCovariantRate,LinearMap.sub_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,CovariantFour.eval_slot0,CovariantFour.eval_slot1,CovariantFour.eval_slot2,
    CovariantFour.eval_slot3,asFour_eval]
/-- True change of basis in the contracted direction and first slot: the
integrand is proved bilinear, not merely an arbitrary real function. -/
theorem physicalDivergence_in_basis (g : LorentzianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0) {p : M} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I₀ p))
    (F : ι → Fld) (hv : ∀ i, F i p = b i) (df : ∀ i, MDiffAt (T% (F i)) p)
    (e : ι → ℝ) (hb : ∀ i, (g.toPseudoRiemannianMetric.musical p).symm (b.coord i) = e i • b i)
    (X Y Z : Fld) (dX : MDiffAt (T% X) p) (dY : MDiffAt (T% Y) p) (dZ : MDiffAt (T% Z) p)
    (hB : ∀ A B C K : Fld, MDiffAt (T% A) p → MDiffAt (T% B) p → MDiffAt (T% C) p → MDiffAt (T% K) p →
      MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => belRobinson g (loweredRiemann g.toPseudoRiemannianMetric D hs ht q) (A q) (B q) (C q) (K q)) p) :
    physicalDivergence g D hs ht X Y Z p =
      ∑ i, e i * physicalCovariantRate g D hs ht (F i) X Y Z p (b i) := by
  let Q (t : TangentSpace I₀ p) (V : Fld) := physicalCovariantRate g D hs ht V X Y Z p t
  have tq (t : TangentSpace I₀ p) : TensorialAt I₀ E (Q t) p :=
    physicalRate_tensorial_first g D hs ht t hB X Y Z dX dY dZ
  let L (t : TangentSpace I₀ p) := TensorialAt.mkHom (Q t) p (tq t)
  let bil : TangentSpace I₀ p →ₗ[ℝ] TangentSpace I₀ p →ₗ[ℝ] ℝ := {
    toFun := fun t => (L t).toLinearMap
    map_add' := by
      intro v w
      ext z
      change Q (v+w) (extend E z) = Q v (extend E z) + Q w (extend E z)
      simpa only [Q,←directionalForm_apply] using map_add (directionalForm g D hs ht (extend E z) X Y Z p) v w
    map_smul' := by
      intro c v
      ext z
      change Q (c • v) (extend E z) = c • Q v (extend E z)
      simpa only [Q,←directionalForm_apply] using map_smul (directionalForm g D hs ht (extend E z) X Y Z p) c v }
  let r := (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap
  have trace := TraceContraction.trace_contraction_in_basis b r bil
  have eq : physicalDivergence g D hs ht X Y Z p =
      ∑ i, bil (b i) ((g.toPseudoRiemannianMetric.musical p).symm (b.coord i)) := trace
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb i,map_smul,smul_eq_mul]
  congr 1
  change L (b i) (b i) = Q (b i) (F i)
  have h := TensorialAt.mkHom_apply (tq (b i)) (df i)
  exact (hv i ▸ h)
end TruthMines.Core.Geometry.Lorentzian.BelRobinson
