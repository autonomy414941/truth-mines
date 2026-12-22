module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The Bel–Robinson observer energy

This module uses full tensor contractions, on the tangent fibre of the ambient smooth Lorentzian
manifold. The superenergy definition uses no choice of orientation or coordinated spacetime model.
See Senovilla, *Super-energy tensors*, and Senovilla, *Gravitational Radiation at Infinity
with Non-Negative Cosmological Constant*, Appendix A (the formula immediately before (A2)).
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace PseudoRiemannianMetric

variable (g : PseudoRiemannianMetric I M) (x : M)

/-- Lower an index by the metric; the codomain is the actual linear dual of the tangent fibre. -/
def flat : TangentSpace I x →ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) where
  toFun v := (g.form x v).toLinearMap
  map_add' u v := by ext z; simp
  map_smul' r v := by ext z; simp

/-- Nondegeneracy in finite dimension gives the musical isomorphism. -/
noncomputable def musical : TangentSpace I x ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
  LinearEquiv.ofBijective (g.flat x) <| by
    have hinj : Function.Injective (g.flat x) := fun _ _ h ↦
      g.eq_of_form_eq (fun z ↦ DFunLike.congr_fun h z)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := g.flat x) (by rw [Subspace.dual_finrank_eq])).mp hinj⟩

end PseudoRiemannianMetric

section Contraction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A covariant `(0, 4)` tensor. The geometric definitions use the ambient tangent fibre
for `V`. -/
abbrev CovariantFour (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  MultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ

/-- Evaluate a four-tensor on successive vectors. -/
def CovariantFour.eval (W : CovariantFour V) (a b c d : V) : ℝ :=
  W ![a, b, c, d]

variable [FiniteDimensional ℝ V]

/-- Contract a pair of slots against a raising map, via a basis and its algebraic dual.
For a linear raising map and bilinear slots this is an intrinsic trace. -/
noncomputable def traceContraction (raise : Module.Dual ℝ V → V) (f : V → V → ℝ) : ℝ :=
  let b := Module.finBasis ℝ V
  ∑ i, f (b i) (raise (b.coord i))

/-- Fully contract two copies of the tensor after raising all indices in the second one. -/
noncomputable def CovariantFour.contractedSquare (W : CovariantFour V)
    (raise : Module.Dual ℝ V → V) : ℝ :=
  traceContraction raise fun a a' ↦ traceContraction raise fun b b' ↦
    traceContraction raise fun c c' ↦ traceContraction raise fun d d' ↦
      W.eval a b c d * W.eval a' b' c' d'

end Contraction

variable {x : M}

/-- Algebraic Weyl symmetries and the vanishing of the metric trace. -/
structure IsWeylAt (g : LorentzianMetric I M) (W : CovariantFour (TangentSpace I x)) : Prop where
  alternating_first : ∀ a b c d, W.eval a b c d = - W.eval b a c d
  exchange_pairs : ∀ a b c d, W.eval a b c d = W.eval c d a b
  cyclic : ∀ a b c d,
    W.eval a b c d + W.eval b c a d + W.eval c a b d = 0
  trace_free : ∀ u v : TangentSpace I x,
    traceContraction (g.toPseudoRiemannianMetric.musical x).symm
      (fun a a' ↦ W.eval a u a' v) = 0

/-- The basic super-energy formula for the Weyl tensor, i.e. the Bel–Robinson tensor in
four dimensions. All repeated indices use the inverse of the ambient metric. -/
noncomputable def belRobinson (g : LorentzianMetric I M) (W : CovariantFour (TangentSpace I x))
    (u v w z : TangentSpace I x) : ℝ :=
  let raise : Module.Dual ℝ (TangentSpace I x) → TangentSpace I x :=
    (g.toPseudoRiemannianMetric.musical x).symm
  let ww := W.eval
  let mixed a b c d :=
    traceContraction raise fun i i' ↦ traceContraction raise fun j j' ↦ ww a i c j * ww b i' d j'
  mixed u v w z + mixed u v z w
    - g.form x u v / 2 *
      (traceContraction raise fun i i' ↦ traceContraction raise fun j j' ↦ traceContraction raise fun k k' ↦
        ww i j w k * ww i' j' z k')
    - g.form x w z / 2 *
      (traceContraction raise fun i i' ↦ traceContraction raise fun j j' ↦ traceContraction raise fun k k' ↦
        ww u i j k * ww v i' j' k')
    + g.form x u v * g.form x w z / 8 * W.contractedSquare raise

/-- For a unit timelike observer `t`, this is the square contraction using the positive
observer metric `g + 2 t♭ ⊗ t♭`. Its inverse is `g⁻¹ + 2 t ⊗ t`. -/
noncomputable def observerSquaredNorm (g : LorentzianMetric I M)
    (W : CovariantFour (TangentSpace I x)) (t : TangentSpace I x) : ℝ :=
  W.contractedSquare (fun f ↦ (g.toPseudoRiemannianMetric.musical x).symm f + (2 * f t) • t)

end TruthMines.Core.Geometry.Lorentzian
