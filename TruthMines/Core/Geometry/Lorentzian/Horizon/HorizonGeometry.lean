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
open TruthMines.Core.AlgebraicGeometry.Hodge SpacelikeMarking CurvatureOperator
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
  smooth_generator : ContMDiff Iₘ (Iₘ).tangent ∞ (T% generator)
  killing : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn generator Set.univ
  generator_ne_zero : ∀ q : H, generator (map q) ≠ 0
  generator_null : ∀ q : H, G.form (map q) (generator (map q)) (generator (map q)) = 0
  tangent_normal : ∀ q : H, LinearMap.range (mfderiv Iₕ Iₘ map q).toLinearMap =
    LinearMap.ker (G.form (map q) (generator (map q))).toLinearMap

variable {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H)

namespace KillingHorizon

/-- Genuine tangent directions of the embedded horizon in the ambient fibre. -/
def tangent {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (q : H) : Submodule ℝ (TangentSpace Iₘ ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) :=
  LinearMap.range (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q).toLinearMap

theorem tangent_iff_normal {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (q : H) (v : TangentSpace Iₘ ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) :
    v ∈ A.tangent q ↔ G.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) v = 0 := by
  rw [tangent,(KillingHorizon.tangent_normal (X := X) (E := E) (M := M) (H := H) (G := G) A)]
  rfl

theorem generator_tangent {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (q : H) : (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ∈ A.tangent q :=
  (A.tangent_iff_normal q _).2 ((KillingHorizon.generator_null (X := X) (E := E) (M := M) (H := H) (G := G) A) q)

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
theorem covariant_generator_tangent {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn) (hc : G.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (q : H) (v : TangentSpace Iₘ ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) (hv : v ∈ A.tangent q) :
    ∃! a : ℝ, D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) v = a • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) := by
  let g := G.toPseudoRiemannianMetric
  let K := (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)
  let B := metricLowerOneForm g K (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A)
  have hzero (s : H) : (B.field ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s)).compContinuousLinearMap (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s) = 0 := by
    apply ContinuousAlternatingMap.ext
    intro z
    have e := metricLowerOneForm_apply g K (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s)
      (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s (z 0))
    rw [formOne_apply] at e
    change B.field ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s) (fun i => mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s (z i)) = 0
    have eq : (fun i => mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s (z i)) = ![mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s (z 0)] := by
      funext i
      fin_cases i
      rfl
    rw [eq,e]
    exact (A.tangent_iff_normal s _).1 ⟨z 0,rfl⟩
  have hd := exteriorDerivative_pullback_eq_zero B (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.embedded (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiff hzero q
  apply scalar_multiple_of_annihilator g _ _ _ ((KillingHorizon.generator_ne_zero (X := X) (E := E) (M := M) (H := H) (G := G) A) q)
  intro w hw
  obtain ⟨u,hu⟩ := hv
  obtain ⟨z,hz⟩ := (A.tangent_iff_normal q w).2 hw
  have e := congrArg (fun C : (TangentSpace Iₕ q) [⋀^Fin 2]→L[ℝ] ℝ => C ![u,z]) hd
  change B.exteriorDerivative.field ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)
    (fun i => mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q (![(u : TangentSpace Iₕ q),z] i)) = 0 at e
  have eq : (fun i => mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q (![(u : TangentSpace Iₕ q),z] i)) = ![v,w] := by
    funext i
    fin_cases i <;> assumption
  rw [eq,komarBilin_eq_half_exterior g D hc ht K (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.killing (X := X) (E := E) (M := M) (H := H) (G := G) A)] at e
  change 2 * g.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (D K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) v) w = 0 at e
  linarith only [e]

/-- Surface gravity, as the unique coefficient in the actual non-affine
geodesic equation of the nonzero null generator. -/
def surfaceGravity {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn) (hc : G.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (q : H) : ℝ :=
  (A.covariant_generator_tangent D hc ht q _ (A.generator_tangent q)).choose

theorem surfaceGravity_spec {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn) (hc : G.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (q : H) :
    D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) = A.surfaceGravity D hc ht q • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) :=
  (A.covariant_generator_tangent D hc ht q _ (A.generator_tangent q)).choose_spec.1

/-- This uses the actual generator norm, not a scalar ansatz for the surface
gravity. The identity holds in every ambient tangent direction at the horizon. -/
theorem generator_norm_derivative {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn) (hc : G.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (q : H) (v : TangentSpace Iₘ ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) :
    mvfderiv Iₘ (G.toPseudoRiemannianMetric.pairField (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) v =
      -2 * A.surfaceGravity D hc ht q * G.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) v := by
  let g := G.toPseudoRiemannianMetric
  let K := (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)
  have hm := ((KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)).mdifferentiableAt (by simp)
  have e := hc ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) K K hm hm v
  have sk := komarBilin_skew g D hc ht K (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.killing (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) v (K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))
  change g.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (D K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) v) (K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) =
    -g.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (D K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))) v at sk
  rw [A.surfaceGravity_spec D hc ht q,map_smul,smul_apply,smul_eq_mul] at sk
  change mvfderiv Iₘ (g.pairField K K) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) v =
    g.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (D K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) v) (K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) +
    g.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (D K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) v) (K ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) at e
  rw [e,sk]
  ring

end KillingHorizon
end TruthMines.Core.Geometry.Lorentzian
