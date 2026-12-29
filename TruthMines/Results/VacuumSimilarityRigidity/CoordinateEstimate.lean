module

public import TruthMines.Results.VacuumSimilarityRigidity.Current
public import TruthMines.Results.VacuumSimilarityRigidity.ZoomEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From physical spacetime energy to vanishing coordinate curvature -/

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

/-! ## Component estimates for the full curvature from the physical energy -/

section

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

end

/-! ## Four-dimensional scale cancellation in physical coordinates -/

section

/-- The constant in the square estimate is independent of the pointwise scale. -/
def factor (C : ℝ) : ℝ := 8 * (256*C ^ 4)^2

private theorem scale_bound {x C l d e : ℝ} (hl : 0 < l) (hd : l^4 ≤ d) (he : 0 ≤ e)
    (hx : |x| ≤ 4 * (4*(C*l)*(4*(C*l)*(4*(C*l)*Real.sqrt (8*e)))) * (C/l)) :
    x ^ 2 ≤ factor C * (d * e) := by
  have h : |x| ≤ 256*C ^ 4 * l^2 * Real.sqrt (8*e) := by
    refine hx.trans_eq ?_
    field_simp
    ring
  calc
    _ ≤ (256*C ^ 4 * l^2 * Real.sqrt (8*e))^2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    _ = factor C * (l^4 * e) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      unfold factor
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd he)
      (by unfold factor; positivity)

variable {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)

/-- The component of the Riemann operator acting on three coordinate
fields. The last projection is taken *after* evaluating the operator. -/
def component (e : OpenPartialHomeomorph M V) (a b i j : Fin 4) (y : V) : ℝ :=
  let p := e.symm y
  mvfderiv I₄ e p (curvatureTensor D hs ht p
    (chartFrame e i p) (chartFrame e j p) (chartFrame e b p)) a

variable {g : LorentzianMetric I₄ M}
variable (hc : g.toPseudoRiemannianMetric.Compatible D) (hr : ∀ p, ricciTensor D hs ht p = 0)

include hc hr in
theorem component_bound (T : Fld) (e : OpenPartialHomeomorph M V) {C : ℝ} {y : V}
    (unit : g.form (e.symm y) (T (e.symm y)) (T (e.symm y)) = -1)
    (reg : RegularScale g T e C y) (a b i j : Fin 4) :
    component hs ht e a b i j y ^ 2 ≤ factor C *
      (chartVolumeDensity g.toPseudoRiemannianMetric e y * energy g D hs ht T (e.symm y)) := by
  let p := e.symm y
  let t := T p
  let W := loweredRiemann g.toPseudoRiemannianMetric D hs ht p
  let R := curvatureTensor D hs ht p
  let F (k : Fin 4) := chartFrame e k p
  let A := Real.sqrt (8 * belRobinson g W t t t t)
  obtain ⟨l,hl,hd,B,hB,inward,outward⟩ := reg
  have hw := loweredRiemann_isWeylAt g D hs ht hc p (hr p)
  have hb (k : Fin 4) : |B.coord k (R (F i) (F j) (F b))| ≤
      4*(C*l)*(4*(C*l)*(4*(C*l)*A)) := by
    rw [frame_coord_abs B hB]
    exact three_bound B W (F i) (F j) (F b) (B k)
      (fun u v w => frame_bound unit B hB W hw u v w k)
      (fun u => inward u i) (fun u => inward u j) (fun u => inward u b)
  let L := (axes.coord a).comp (mvfderiv I₄ e p).toLinearMap
  have hL (k : Fin 4) : |L (B k)| ≤ C/l := outward a k
  exact scale_bound hl hd (BelRobinson.observer_energy g dimension_four W t hw unit).2.1
    (linear_bound B L _ hL hb)

include hc hr in
theorem curvature_vanishes [T2Space M] (r : Region g D) (z : Zooms r) (a b i j : Fin 4) :
    Tendsto (fun n => ∫ y in patch, component hs ht (z.e n) a b i j y ^ 2) atTop (𝓝 0) := by
  have bound (n : ℕ) : (∫ y in patch, component hs ht (z.e n) a b i j y ^ 2) ≤
      factor z.C * ∫ y in patch, zoomDensity hs ht r z n y := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((zoomDensity_integrable hs ht r z n).const_mul _)
    filter_upwards [ae_restrict_mem measurable_patch] with y hy
    exact component_bound hs ht hc hr _ _ (r.unit _ (z.location n y hy).1)
      (z.regular n y hy) a b i j
  refine squeeze_zero (fun n => integral_nonneg fun y => sq_nonneg _) bound ?_
  simpa only [mul_zero] using
    (zoomDensity_vanishes hs ht hc hr r z).const_mul (factor z.C)

end

end TruthMines.Results.VacuumSimilarityRigidity
