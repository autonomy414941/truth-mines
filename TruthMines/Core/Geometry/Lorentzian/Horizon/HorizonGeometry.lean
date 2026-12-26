module

public import TruthMines.Core.Geometry.Lorentzian.Horizon.HorizonPullback
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # Intrinsic Killing horizon geometry

A Killing horizon here is the regular, nonzero-generator part of a genuine
smooth embedded null hypersurface. The tangent space is exactly the
orthogonal hyperplane of the nonzero null Killing field. No geodesic,
recurrence, derivative of surface gravity, or constancy is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle IsManifold
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Hodge SpacelikeMarking CurvatureOperator
variable {X E H M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [ChartedSpace X H] [IsManifold 𝓘(ℝ,X) ∞ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₕ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField Iₘ M
local notation "Conn" => CovariantDerivative Iₘ E (TangentSpace Iₘ : M → Type _)

/-- Regular portion of a null hypersurface normal to a genuine Killing field. -/
structure KillingHorizon (G : LorentzianMetric Iₘ M) (H : Type*)
    [TopologicalSpace H] [ChartedSpace X H] [IsManifold Iₕ ∞ H] where
  map : H → M
  embedded : Manifold.IsSmoothEmbedding Iₕ Iₘ ∞ map
  generator : Fld
  smooth_generator : ContMDiff Iₘ Iₘ.tangent ∞ (T% generator)
  killing : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn generator Set.univ
  generator_ne_zero : ∀ q : H, generator (map q) ≠ 0
  generator_null : ∀ q : H, G.form (map q) (generator (map q)) (generator (map q)) = 0
  tangent_normal : ∀ q : H, LinearMap.range (mfderiv Iₕ Iₘ map q).toLinearMap =
    LinearMap.ker (G.form (map q) (generator (map q))).toLinearMap

variable {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H)

namespace KillingHorizon

/-- Genuine tangent directions of the embedded horizon in the ambient fibre. -/
def tangent (q : H) : Submodule ℝ (TangentSpace Iₘ (A.map q)) :=
  LinearMap.range (mfderiv Iₕ Iₘ A.map q).toLinearMap

theorem tangent_iff_normal (q : H) (v : TangentSpace Iₘ (A.map q)) :
    v ∈ A.tangent q ↔ G.form (A.map q) (A.generator (A.map q)) v = 0 := by
  rw [tangent,A.tangent_normal]
  rfl

theorem generator_tangent (q : H) : A.generator (A.map q) ∈ A.tangent q :=
  (A.tangent_iff_normal q _).2 (A.generator_null q)

private theorem scalar_multiple_of_annihilator (g : PseudoRiemannianMetric Iₘ M)
    (p : M) (K W : TangentSpace Iₘ p) (hK : K ≠ 0)
    (h : ∀ V, g.form p K V = 0 → g.form p W V = 0) : ∃! a : ℝ, W = a • K := by
  have ex : ∃ V, g.form p K V ≠ 0 := by
    by_contra! no
    apply hK
    apply g.eq_of_form_eq
    intro V
    rw [no V,map_zero,zero_apply]
  obtain ⟨L,hL⟩ := ex
  let L' := (g.form p K L)⁻¹ • L
  have eL : g.form p K L' = 1 := by
    unfold L'
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hL]
  let a := g.form p W L'
  have ea : W = a • K := by
    apply g.eq_of_form_eq
    intro V
    have hz : g.form p K (V - (g.form p K V) • L') = 0 := by
      simp [map_sub,map_smul,smul_eq_mul,eL]
    have eq := h _ hz
    simp only [map_sub,map_smul,smul_eq_mul] at eq
    change g.form p W V - g.form p K V * a = 0 at eq
    rw [map_smul,smul_apply,smul_eq_mul]
    linarith only [eq]
  refine ⟨a,ea,?_⟩
  intro b eb
  have e := congrArg (fun v => g.form p v L') (ea.symm.trans eb)
  simp only [map_smul,smul_apply,smul_eq_mul,eL,mul_one] at e
  exact e.symm

/-- On the actual null horizon, the derivative of the generator in every
tangent direction is a multiple of the generator. The null second form
vanishes, as a consequence of Killing's equation and exterior naturality. -/
theorem covariant_generator_tangent (D : Conn) (hc : G.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (q : H) (v : TangentSpace Iₘ (A.map q)) (hv : v ∈ A.tangent q) :
    ∃! a : ℝ, D A.generator (A.map q) v = a • A.generator (A.map q) := by
  let g := G.toPseudoRiemannianMetric
  let K := A.generator
  let B := metricLowerOneForm g K A.smooth_generator
  have hzero (s : H) : (B.field (A.map s)).compContinuousLinearMap (mfderiv Iₕ Iₘ A.map s) = 0 := by
    apply ContinuousAlternatingMap.ext
    intro z
    have e := metricLowerOneForm_apply g K A.smooth_generator (A.map s)
      (mfderiv Iₕ Iₘ A.map s (z 0))
    rw [formOne_apply] at e
    change B.field (A.map s) (fun i => mfderiv Iₕ Iₘ A.map s (z i)) = 0
    have eq : (fun i => mfderiv Iₕ Iₘ A.map s (z i)) = ![mfderiv Iₕ Iₘ A.map s (z 0)] := by
      funext i
      fin_cases i
      rfl
    rw [eq,e]
    exact (A.tangent_iff_normal s _).1 ⟨z 0,rfl⟩
  have hd := exteriorDerivative_pullback_eq_zero B A.map A.embedded.contMDiff hzero q
  apply scalar_multiple_of_annihilator g _ _ _ (A.generator_ne_zero q)
  intro w hw
  obtain ⟨u,hu⟩ := hv
  obtain ⟨z,hz⟩ := (A.tangent_iff_normal q w).2 hw
  have e := congrArg (fun C : (TangentSpace Iₕ q) [⋀^Fin 2]→L[ℝ] ℝ => C ![u,z]) hd
  change B.exteriorDerivative.field (A.map q)
    (fun i => mfderiv Iₕ Iₘ A.map q (![(u : TangentSpace Iₕ q),z] i)) = 0 at e
  have eq : (fun i => mfderiv Iₕ Iₘ A.map q (![(u : TangentSpace Iₕ q),z] i)) = ![v,w] := by
    funext i
    fin_cases i <;> assumption
  rw [eq,komarBilin_eq_half_exterior g D hc ht K A.smooth_generator A.killing] at e
  change 2 * g.form (A.map q) (D K (A.map q) v) w = 0 at e
  linarith only [e]

/-- Surface gravity, as the unique coefficient in the actual non-affine
geodesic equation of the nonzero null generator. -/
def surfaceGravity (D : Conn) (hc : G.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (q : H) : ℝ :=
  (A.covariant_generator_tangent D hc ht q _ (A.generator_tangent q)).choose

theorem surfaceGravity_spec (D : Conn) (hc : G.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (q : H) :
    D A.generator (A.map q) (A.generator (A.map q)) = A.surfaceGravity D hc ht q • A.generator (A.map q) :=
  (A.covariant_generator_tangent D hc ht q _ (A.generator_tangent q)).choose_spec.1

/-- This uses the actual generator norm, not a scalar ansatz for the surface
gravity. The identity holds in every ambient tangent direction at the horizon. -/
theorem generator_norm_derivative (D : Conn) (hc : G.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (q : H) (v : TangentSpace Iₘ (A.map q)) :
    mvfderiv Iₘ (G.toPseudoRiemannianMetric.pairField A.generator A.generator) (A.map q) v =
      -2 * A.surfaceGravity D hc ht q * G.form (A.map q) (A.generator (A.map q)) v := by
  let g := G.toPseudoRiemannianMetric
  let K := A.generator
  have hm := (A.smooth_generator (A.map q)).mdifferentiableAt (by simp)
  have e := hc (A.map q) K K hm hm v
  have sk := komarBilin_skew g D hc ht K A.smooth_generator A.killing (A.map q) v (K (A.map q))
  change g.form (A.map q) (D K (A.map q) v) (K (A.map q)) =
    -g.form (A.map q) (D K (A.map q) (K (A.map q))) v at sk
  rw [A.surfaceGravity_spec D hc ht q,map_smul,smul_apply,smul_eq_mul] at sk
  change mvfderiv Iₘ (g.pairField K K) (A.map q) v =
    g.form (A.map q) (D K (A.map q) v) (K (A.map q)) +
    g.form (A.map q) (D K (A.map q) v) (K (A.map q)) at e
  rw [e,sk]
  ring

end KillingHorizon
end TruthMines.Core.Geometry.Lorentzian
