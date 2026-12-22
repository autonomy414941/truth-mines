module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver

/-! # Components of the physical Bel–Robinson tensor in an arbitrary basis -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Core.Geometry.Lorentzian.BelRobinson

namespace FrameAlgebra
variable {ι A A' R S : Type*} [Fintype ι] [Ring R] [Ring S]
/-- Original five contractions expressed over a ring, so the very same finite
expression also models a germ of genuine scalar functions. The coefficients
are precisely g_ab/2, g_cd/2, and g_ab*g_cd/8. -/
def polynomial (w : A → A → A → A → R) (e r : ι → A)
    (a b c d : A) (hab hcd hboth : R) : R :=
  let mix (a b c d : A) := ∑ j : ι, ∑ i : ι, w a (e i) c (e j) * w b (r i) d (r j)
  mix a b c d + mix a b d c -
    hab * (∑ k : ι, ∑ j : ι, ∑ i : ι, w (e i) (e j) c (e k) * w (r i) (r j) d (r k)) -
    hcd * (∑ k : ι, ∑ j : ι, ∑ i : ι, w a (e i) (e j) (e k) * w b (r i) (r j) (r k)) +
    hboth * (∑ l : ι, ∑ k : ι, ∑ j : ι, ∑ i : ι, w (e i) (e j) (e k) (e l) * w (r i) (r j) (r k) (r l))

theorem relation (P : R → S → Prop) (T : A → A' → Prop)
    (add : ∀ {x y x' y'}, P x x' → P y y' → P (x+y) (x'+y'))
    (sub : ∀ {x y x' y'}, P x x' → P y y' → P (x-y) (x'-y'))
    (mul : ∀ {x y x' y'}, P x x' → P y y' → P (x*y) (x'*y'))
    (sum : ∀ {X : ι → R} {Y : ι → S}, (∀ i, P (X i) (Y i)) → P (∑ i, X i) (∑ i, Y i))
    (w : A → A → A → A → R) (w' : A' → A' → A' → A' → S)
    (ww : ∀ {i j k l i' j' k' l'}, T i i' → T j j' → T k k' → T l l' → P (w i j k l) (w' i' j' k' l'))
    (e r : ι → A) (e' r' : ι → A') (he : ∀ i, T (e i) (e' i)) (hr : ∀ i, T (r i) (r' i))
    {a b c d : A} {a' b' c' d' : A'} (ha : T a a') (hb : T b b') (hc : T c c') (hd : T d d')
    {gab gcd both : R} {gab' gcd' both' : S} (h1 : P gab gab') (h2 : P gcd gcd') (h3 : P both both') :
    P (polynomial w e r a b c d gab gcd both) (polynomial w' e' r' a' b' c' d' gab' gcd' both') := by
  unfold polynomial
  exact add (sub (sub (add
    (sum fun j => sum fun i => mul (ww ha (he i) hc (he j)) (ww hb (hr i) hd (hr j)))
    (sum fun j => sum fun i => mul (ww ha (he i) hd (he j)) (ww hb (hr i) hc (hr j))))
    (mul h1 (sum fun k => sum fun j => sum fun i => mul
      (ww (he i) (he j) hc (he k)) (ww (hr i) (hr j) hd (hr k)))))
    (mul h2 (sum fun k => sum fun j => sum fun i => mul
      (ww ha (he i) (he j) (he k)) (ww hb (hr i) (hr j) (hr k)))))
    (mul h3 (sum fun l => sum fun k => sum fun j => sum fun i => mul
      (ww (he i) (he j) (he k) (he l)) (ww (hr i) (hr j) (hr k) (hr l))))
end FrameAlgebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M} {ι : Type*} [Fintype ι]
local notation "V" => TangentSpace I x

/-- The actual superenergy in a frame and its raised dual. These may be
different; in particular this expression can be differentiated in a moving
frame which is signed orthonormal only at one point. -/
noncomputable def inFrame (g : LorentzianMetric I M) (W : CovariantFour V)
    (e r : ι → V) (a b c d : V) : ℝ :=
  FrameAlgebra.polynomial W.eval e r a b c d (g.form x a b / 2) (g.form x c d / 2)
    (g.form x a b * g.form x c d / 8)

/-- No orientability, orthogonality or smooth frame hypothesis is used in
this pointwise change of basis for the original nested metric contractions. -/
theorem eq_inFrame (g : LorentzianMetric I M) (W : CovariantFour V)
    (e : Module.Basis ι ℝ V) (a b c d : V) :
    belRobinson g W a b c d =
      inFrame g W e (fun i => (g.toPseudoRiemannianMetric.musical x).symm (e.coord i)) a b c d := by
  let r := (g.toPseudoRiemannianMetric.musical x).symm.toLinearMap
  simp only [belRobinson,inFrame,FrameAlgebra.polynomial]
  have coh : (⇑(g.toPseudoRiemannianMetric.musical x).symm : Module.Dual ℝ V → V) =
      (r : Module.Dual ℝ V → V) := rfl
  simp only [coh]
  simp_rw [TensorEvaluation.square_in_basis e r W,TensorEvaluation.slot3 e r W,
    TraceContraction.trace_contraction_sum,TensorEvaluation.slot2 e r W,
    TraceContraction.trace_contraction_sum,TensorEvaluation.slot1 e r W,
    TraceContraction.trace_contraction_sum,TensorEvaluation.slot0 e r W]
end TruthMines.Core.Geometry.Lorentzian.BelRobinson
