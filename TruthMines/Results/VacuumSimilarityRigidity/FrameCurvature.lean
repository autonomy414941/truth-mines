module

public import TruthMines.Results.VacuumSimilarityRigidity.Current
import Mathlib.Tactic.Linarith

/-! # Component estimates for the full curvature from the physical energy -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
variable {p : M} {g : LorentzianMetric I₄ M}
local notation "E" => TangentSpace I₄ p

private def observerInverse {U : Type*} [AddCommGroup U] [Module ℝ U]
    (a : Module.Dual ℝ U ≃ₗ[ℝ] U) (t : U) : Module.Dual ℝ U →ₗ[ℝ] U where
  toFun f := a f + (2 * f t) • t
  map_add' f k := by
    simp [mul_add, add_smul, add_assoc, add_comm, add_left_comm]
  map_smul' c f := by
    simp [smul_eq_mul, smul_smul, smul_add, mul_left_comm]

private theorem square_formula (W : CovariantFour E) {t : E}
    (b : Module.Basis (Fin 4) ℝ E) (hb : Adapted g t b) :
    observerSquaredNorm g W t =
      ∑ l, ∑ k, ∑ j, ∑ i, (W.eval (b i) (b j) (b k) (b l)) ^ 2 := by
  let A := observerInverse (g.toPseudoRiemannianMetric.musical p).symm t
  have inv (i : Fin 4) : A (b.coord i) = b i := by
    change (g.toPseudoRiemannianMetric.musical p).symm (b.coord i) + (2 * b.coord i t) • t = _
    rw [BelRobinson.metric_raise_coord g b hb.2, ← hb.1]
    by_cases hi : i = 0
    · subst i
      simp [BelRobinson.weight, two_smul, ← add_assoc]
    · simp [BelRobinson.weight, Module.Basis.coord_apply, hi]
  change W.contractedSquare A = _
  rw [TensorEvaluation.square_in_basis b A W]
  simp_rw [inv, sq]

private theorem one_term (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k l : Fin 4) :
    F i j k l ^ 2 ≤ ∑ l', ∑ k', ∑ j', ∑ i', F i' j' k' l' ^ 2 := by
  have le (f : Fin 4 → ℝ) (hn : ∀ a, 0 ≤ f a) (a : Fin 4) : f a ≤ ∑ x, f x :=
    Finset.single_le_sum (fun x _ => hn x) (Finset.mem_univ a)
  have pos (f : Fin 4 → ℝ) (hn : ∀ a, 0 ≤ f a) : 0 ≤ ∑ x, f x :=
    Finset.sum_nonneg fun a _ => hn a
  refine le_trans ?_ (le _ ?_ l)
  · refine le_trans ?_ (le _ ?_ k)
    · refine le_trans ?_ (le _ ?_ j)
      · exact le (fun a => F a j k l ^ 2) (fun _ => sq_nonneg _) i
      · exact fun _ => pos _ (fun _ => sq_nonneg _)
    · exact fun _ => pos _ fun _ => pos _ (fun _ => sq_nonneg _)
  · exact fun _ => pos _ fun _ => pos _ fun _ => pos _ (fun _ => sq_nonneg _)

theorem frame_bound {t : E} (unit : g.form p t t = -1)
    (b : Module.Basis (Fin 4) ℝ E) (hb : Adapted g t b)
    (W : CovariantFour E) (hw : IsWeylAt g W) (i j k l : Fin 4) :
    |W.eval (b i) (b j) (b k) (b l)| ≤ Real.sqrt (8 * belRobinson g W t t t t) := by
  rw [(BelRobinson.observer_energy g dimension_four W t hw unit).1, square_formula W b hb]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (one_term (fun i j k l => W.eval (b i) (b j) (b k) (b l)) i j k l)

theorem frame_coord_abs (b : Module.Basis (Fin 4) ℝ E) {t : E} (hb : Adapted g t b)
    (v : E) (i : Fin 4) : |b.coord i v| = |g.form p v (b i)| := by
  have h := (g.toPseudoRiemannianMetric.musical p).apply_symm_apply (b.coord i)
  rw [BelRobinson.metric_raise_coord g b hb.2] at h
  rw [← h]
  change |g.form p (BelRobinson.weight i • b i) v| = _
  rw [map_smul, smul_apply, smul_eq_mul, g.symmetric p (b i) v]
  by_cases hi : i = 0 <;> simp [BelRobinson.weight, hi]

/-- Apply a covector in coordinates with a uniformly bounded basis change. -/
theorem linear_bound {U : Type*} [AddCommGroup U] [Module ℝ U]
    (b : Module.Basis (Fin 4) ℝ U) (L : U →ₗ[ℝ] ℝ) (x : U) {d c : ℝ}
    (hL : ∀ i, |L (b i)| ≤ d) (hx : ∀ i, |b.coord i x| ≤ c) : |L x| ≤ 4*c*d := by
  conv => lhs; rw [← b.sum_repr x, map_sum]
  calc
    _ ≤ ∑ i, |L (b.repr x i • b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, c*d := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul (hx i) (hL i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
    _ = _ := by simp [mul_assoc]


/-- Three changes of input basis. The output slot stays in the
orthonormal frame until the last step. -/
theorem three_bound {U : Type*} [AddCommGroup U] [Module ℝ U]
    (b : Module.Basis (Fin 4) ℝ U) (W : CovariantFour U) (x y z t : U) {d c : ℝ}
    (hw : ∀ i j k, |W.eval (b i) (b j) (b k) t| ≤ d)
    (hx : ∀ i, |b.coord i x| ≤ c) (hy : ∀ i, |b.coord i y| ≤ c)
    (hz : ∀ i, |b.coord i z| ≤ c) :
    |W.eval x y z t| ≤ 4*c*(4*c*(4*c*d)) := by
  have h1 (i j : Fin 4) : |W.eval (b i) (b j) z t| ≤ 4*c*d := by
    let L := W.toLinearMap ![b i, b j, z, t] 2
    have hL (k : Fin 4) : |L (b k)| ≤ d := by
      simpa only [L, CovariantFour.eval_slot2] using hw i j k
    simpa only [L, CovariantFour.eval_slot2] using linear_bound b L z hL hz
  have h2 (i : Fin 4) : |W.eval (b i) y z t| ≤ 4*c*(4*c*d) := by
    let L := W.toLinearMap ![b i, y, z, t] 1
    have hL (j : Fin 4) : |L (b j)| ≤ 4*c*d := by
      simpa only [L, CovariantFour.eval_slot1] using h1 i j
    simpa only [L, CovariantFour.eval_slot1] using linear_bound b L y hL hy
  let L := W.toLinearMap ![x,y,z,t] 0
  have hL (i : Fin 4) : |L (b i)| ≤ 4*c*(4*c*d) := by
    simpa only [L, CovariantFour.eval_slot0] using h2 i
  simpa only [L, CovariantFour.eval_slot0] using linear_bound b L x hL hx

end TruthMines.Results.VacuumSimilarityRigidity
