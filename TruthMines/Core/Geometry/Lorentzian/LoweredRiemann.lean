module

public import TruthMines.Core.Geometry.Lorentzian.MetricCurvatureSymmetry
public import TruthMines.Core.Geometry.Lorentzian.BelRobinson
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lowering genuine curvature into the algebraic Weyl interface

We use the convention `W(a,b,c,d) = g(R(a,b)c,d)`, so contraction of slots
one and three is the negative of `Ric(v,u) = tr(a ↦ R(a,u)v)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)


private def fourDecEq : DecidableEq (Fin 4) := inferInstance

/-- Lower the actual tangent curvature using the metric, with slot order
`g(R(a,b)c,d)`. No separately supplied four-tensor is involved. -/
def loweredRiemann (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (p : M) : CovariantFour (TangentSpace I₀ p) where
  toFun m := g.form p (curvatureTensor D hs ht p (m 0) (m 1) (m 2)) (m 3)
  map_update_add' m i x y := by
    rename_i dec
    obtain rfl := Subsingleton.elim dec fourDecEq
    fin_cases i <;> simp [Function.update, map_add, add_apply]
  map_update_smul' m i r x := by
    rename_i dec
    obtain rfl := Subsingleton.elim dec fourDecEq
    fin_cases i <;> simp [Function.update, map_smul, smul_apply]

@[simp] theorem loweredRiemann_eval (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (p : M) (a b c d : TangentSpace I₀ p) :
    (loweredRiemann g D hs ht p).eval a b c d = g.form p (curvatureTensor D hs ht p a b c) d := rfl

private theorem exchange_of_cyclic {V : Type*} (F : V → V → V → V → ℝ)
    (first : ∀ a b c d, F a b c d = -F b a c d)
    (last : ∀ a b c d, F a b c d = -F a b d c)
    (cycle : ∀ a b c d, F a b c d + F b c a d + F c a b d = 0)
    (a b c d : V) : F a b c d = F c d a b := by
  have rev (u v w z : V) : F v u z w = F u v w z := by
    rw [first v u z w,last u v z w,neg_neg]
  have e₁ := cycle a b c d
  have e₂ := cycle a c d b
  have e₃ := cycle b c d a
  have e₄ := cycle a d b c
  rw [rev a c d b] at e₁
  rw [rev a d b c] at e₂
  rw [last b c d a,last c d b a,last d b c a] at e₃
  rw [rev a b c d] at e₄
  linarith only [e₁,e₂,e₃,e₄]

private theorem first_skew (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (p : M) (a b c d : TangentSpace I₀ p) :
    (loweredRiemann g D hs ht p).eval a b c d = -(loweredRiemann g D hs ht p).eval b a c d := by
  have h : curvatureTensor D hs ht p a b c = -curvatureTensor D hs ht p b a c :=
    curvature_skew D (extend E a) (extend E b) (extend E c) p
  simp only [loweredRiemann_eval,h,map_neg,neg_apply]

private theorem cyclic_lower (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (p : M) (a b c d : TangentSpace I₀ p) :
    (loweredRiemann g D hs ht p).eval a b c d + (loweredRiemann g D hs ht p).eval b c a d +
      (loweredRiemann g D hs ht p).eval c a b d = 0 := by
  have h := congrArg (fun z => g.form p z d) (curvatureTensor_bianchi D hs ht p a b c)
  simpa only [map_add,add_apply,map_zero,zero_apply,loweredRiemann_eval] using h

/-- The genuine metric curvature has pair symmetry, without a Ricci-flatness
assumption. This is the pair exchange used by the spin curvature contraction. -/
theorem loweredRiemann_exchange_pairs (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.Compatible D) (p : M)
    (a b c d : TangentSpace I₀ p) :
    g.form p (curvatureTensor D hs ht p a b c) d =
      g.form p (curvatureTensor D hs ht p c d a) b :=
  exchange_of_cyclic _ (first_skew g D hs ht p)
    (curvatureTensor_metric_skew g D hc hs ht p) (cyclic_lower g D hs ht p) a b c d

/-- With the repository's exact slot convention, tracing the lowered Riemann
tensor by the inverse metric is the negative of the Ricci form with transposed inputs. -/
theorem trace_loweredRiemann (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (hc : g.Compatible D) (p : M) (u v : TangentSpace I₀ p) :
    traceContraction (g.musical p).symm
      (fun a a' => (loweredRiemann g D hs ht p).eval a u a' v) = -ricciTensor D hs ht p v u := by
  classical
  let T := TangentSpace I₀ p
  let b := Module.finBasis ℝ T
  let F : T →ₗ[ℝ] T := (((curvatureTensor D hs ht p).flip u).flip v).toLinearMap
  change (∑ i, g.form p (curvatureTensor D hs ht p (b i) u ((g.musical p).symm (b.coord i))) v) =
    -(LinearMap.trace ℝ T F)
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change _ = -(∑ i, LinearMap.toMatrix b b F i i)
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let t := (g.musical p).symm (b.coord i)
  rw [curvatureTensor_metric_skew g D hc hs ht p (b i) u t v]
  apply congrArg Neg.neg
  rw [g.symmetric p (curvatureTensor D hs ht p (b i) u v) t,LinearMap.toMatrix_apply]
  have eq := congrArg (fun l : Module.Dual ℝ T => l (F (b i))) ((g.musical p).apply_symm_apply (b.coord i))
  exact eq

/-- When the genuine Ricci tensor vanishes at a point the genuine lowered
curvature satisfies all four clauses required by the existing Weyl interface. -/
theorem loweredRiemann_isWeylAt (g : LorentzianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (hc : g.toPseudoRiemannianMetric.Compatible D)
    (p : M) (hr : ricciTensor D hs ht p = 0) :
    IsWeylAt g (loweredRiemann g.toPseudoRiemannianMetric D hs ht p) where
  alternating_first := first_skew g.toPseudoRiemannianMetric D hs ht p
  cyclic := cyclic_lower g.toPseudoRiemannianMetric D hs ht p
  exchange_pairs := exchange_of_cyclic _ (first_skew _ D hs ht p)
    (curvatureTensor_metric_skew _ D hc hs ht p) (cyclic_lower _ D hs ht p)
  trace_free u v := by rw [trace_loweredRiemann _ D hs ht hc,hr]; simp

/-- Vanishing of its lowered tensor detects the entire original tangent
curvature (not merely the vanishing of its Ricci contraction). -/
theorem loweredRiemann_eq_zero_iff (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (p : M) :
    loweredRiemann g D hs ht p = 0 ↔ curvatureTensor D hs ht p = 0 := by
  constructor
  · intro h
    ext a b c
    apply g.nondegenerate p
    ext d
    have he : (loweredRiemann g D hs ht p).eval a b c d = 0 := by rw [h]; rfl
    simpa only [loweredRiemann_eval,zero_apply,map_zero] using he
  · intro h
    ext m
    change g.form p (curvatureTensor D hs ht p (m 0) (m 1) (m 2)) (m 3) = 0
    rw [h]
    simp

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
