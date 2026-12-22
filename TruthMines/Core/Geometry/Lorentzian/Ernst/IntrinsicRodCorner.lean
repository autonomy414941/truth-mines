module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerBounds
public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerTwist
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
import Mathlib.Tactic.Positivity

/-!
# Geometric Ernst estimates at a nondegenerate horizon-axis junction

On a regular adapted spacetime slice, the rotation and corotating
generators have separate linear vanishing factors. The Weyl radius is
the square root of the negative Killing Gram determinant, and the twist differential
uses the real metric and connection. The local Ernst corner estimates
do not require the construction of a global Weyl chart.
-/

@[expose] public section

open Set
open scoped ContDiff Manifold

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Tangent of the actual spacetime slice in a specified regular orbit
coordinate direction. -/
def rodSliceTangent (ι : ℝ × ℝ → M) (p v : ℝ × ℝ) : TangentSpace I (ι p) :=
  mfderiv 𝓘(ℝ,ℝ × ℝ) I ι p v

/-- A regular reflected Weyl corner on an actual Lorentzian spacetime.
The hypotheses specify the geometrically adapted local chart, not the
singular boundary estimates. In particular they do not assert bounded
hyperbolic distance between two Ernst maps. The boost frame corresponds
to the nondegenerate corotating horizon generator. -/
structure IntrinsicRodCorner
    (g : PseudoRiemannianMetric I M)
    (conn : CovariantDerivative I E (TangentSpace I : M → Type _))
    (η ξ : (p : M) → TangentSpace I p) (ι : ℝ × ℝ → M) (R : ℝ)
    (z U : ℝ × ℝ → ℝ) where
  coefficients : RegularCornerCoefficients
  omegaH : ℝ
  axialFrame : ∀ p, TangentSpace I (ι p)
  boostFrame : ∀ p, TangentSpace I (ι p)
  orientedFrame : ∀ p, Module.Basis (Fin 4) ℝ (TangentSpace I (ι p))
  regular : coefficients.RegularAtCorner
  center_height : z 0 = 0
  compatible_connection : g.Compatible conn
  torsion_free_connection : conn.torsion = 0
  axial_killing : g.IsIntrinsicKillingOn η (Set.range ι)
  stationary_killing : g.IsIntrinsicKillingOn ξ (Set.range ι)
  commuting_generators : ∀ p ∈ Set.range ι, VectorField.mlieBracket I η ξ p = 0
  conjugacy : WeylConjugacyOn coefficients z (closedCornerQuadrant R)
  axial_generator : ∀ p ∈ closedCornerQuadrant R, η (ι p)=p.1 • axialFrame p
  corotating_generator : ∀ p ∈ closedCornerQuadrant R,
    ξ (ι p)+omegaH • η (ι p)=p.2 • boostFrame p
  radius_factor : ∀ p ∈ closedCornerQuadrant R,
    coefficients.kappa p =
      √((g.form (ι p) (axialFrame p) (boostFrame p))^2 -
        g.form (ι p) (axialFrame p) (axialFrame p) * g.form (ι p) (boostFrame p) (boostFrame p))
  quotient_metric : ∀ p ∈ closedCornerQuadrant R, ∀ i j : Fin 2,
    coefficients.metric p i j =
      g.form (ι p) (rodSliceTangent ι p (![ (1,0),(0,1) ] i))
        (rodSliceTangent ι p (![ (1,0),(0,1) ] j))
  horizontal_slice : ∀ p ∈ closedCornerQuadrant R, ∀ d : ℝ × ℝ,
    g.form (ι p) (rodSliceTangent ι p d) (η (ι p)) = 0 ∧
    g.form (ι p) (rodSliceTangent ι p d) (ξ (ι p)) = 0
  axial_positive : 0 < g.form (ι 0) (axialFrame 0) (axialFrame 0)
  axial_factor_cont : ContinuousAt (fun p => g.form (ι p) (axialFrame p) (axialFrame p)) 0
  twist_factor_cont : ContinuousAt
    (fun p => axialTwistKernelAt g conn η (ι p) (orientedFrame p) (axialFrame p)
      (rodSliceTangent ι p (1,0))) 0
  twist_differential : ∀ p ∈ closedCornerQuadrant R,
    HasDerivAt (fun s => U (s,p.2))
      (axialTwistAt g conn η (ι p) (orientedFrame p) (rodSliceTangent ι p (1,0))) p.1 ∧
    HasDerivAt (fun s => U (p.1,s))
      (axialTwistAt g conn η (ι p) (orientedFrame p) (rodSliceTangent ι p (0,1))) p.2

namespace IntrinsicRodCorner

variable {g : PseudoRiemannianMetric I M}
  {conn : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {η ξ : (p : M) → TangentSpace I p} {ι : ℝ × ℝ → M} {R : ℝ} {z U : ℝ × ℝ → ℝ}

/-- The product radius in the regular chart is exactly the radius from
the stationary and axial generators. -/
theorem radius_eq (h : IntrinsicRodCorner g conn η ξ ι R z U)
    (p : ℝ × ℝ) (hp : p ∈ closedCornerQuadrant R) :
    killingAreaRadius g (ι p) (η (ι p)) (ξ (ι p)) = h.coefficients.areaRadius p := by
  rw [← killingAreaRadius_corotating g (ι p) (η (ι p)) (ξ (ι p)) h.omegaH,
    h.corotating_generator p hp, h.axial_generator p hp,
    killingAreaRadius_of_regular_frames g (ι p) _ _ hp.1.1 hp.2.1,
    ← h.radius_factor p hp]
  rfl

/-- Chruściel–Costa nondegenerate corner comparison for the actual axial
norm and twist. There is one axis value for the twist, and its deviation
and axial norm are controlled by the same physical Weyl endpoint scale,
uniformly over the small quadrant. The theorem does not construct the
global stationary action or a global Weyl chart. -/
theorem intrinsic_ernst_corner_estimates (h : IntrinsicRodCorner g conn η ξ ι R z U)
    (hR : 0 < R) :
    ∃ r l L C : ℝ, 0 < r ∧ r ≤ R ∧ 0 < l ∧ 0 < L ∧ 0 ≤ C ∧
      (∀ v ∈ Icc 0 r, U (0,v)=U 0) ∧
      ∀ u ∈ Ioo 0 r, ∀ v ∈ Ioo 0 r,
        let p : ℝ × ℝ := (u,v)
        let S := endpointAxialScale (killingAreaRadius g (ι p) (η (ι p)) (ξ (ι p))) (z p)
        let X := g.form (ι p) (η (ι p)) (η (ι p))
        l*S ≤ X ∧ X ≤ L*S ∧ |U p-U 0| ≤ C*S := by
  let F (p : ℝ × ℝ) := g.form (ι p) (h.axialFrame p) (h.axialFrame p)
  let X (p : ℝ × ℝ) := g.form (ι p) (η (ι p)) (η (ι p))
  let K (p : ℝ × ℝ) := axialTwistKernelAt g conn η (ι p) (h.orientedFrame p)
    (h.axialFrame p) (rodSliceTangent ι p (1,0))
  have normField (p : ℝ × ℝ) (hp : p ∈ closedCornerQuadrant R) : X p=(p.1)^2*F p := by
    dsimp only [X,F]
    rw [h.axial_generator p hp, axialNorm_of_regular_frame]
  have twistField (p : ℝ × ℝ) (hp : p ∈ closedCornerQuadrant R) :
      HasDerivAt (fun s => U (s,p.2)) (p.1*K p) p.1 := by
    have H := (h.twist_differential p hp).1
    rwa [axialTwistAt_of_axis_factor g conn η (ι p) (h.orientedFrame p) (h.axial_generator p hp)] at H
  have axisField (v : ℝ) (hv : v ∈ Icc 0 R) : HasDerivAt (fun v => U (0,v)) 0 v := by
    have hp : (0,v) ∈ closedCornerQuadrant R := ⟨⟨le_rfl,hR.le⟩,hv⟩
    have H := (h.twist_differential (0,v) hp).2
    simpa only [axialTwistAt_of_axis_factor g conn η (ι (0,v)) (h.orientedFrame (0,v))
      (h.axial_generator (0,v) hp),zero_mul] using H
  obtain ⟨r,l,L,C,hr,hrR,hl,hL,hC,haxis,hbounds⟩ := h.regular.exists_ernst_corner_bounds hR
    (X := X) (F := F) (K := K) h.center_height h.conjugacy
      h.axial_factor_cont h.axial_positive h.twist_factor_cont normField twistField axisField
  refine ⟨r,l,L,C,hr,hrR,hl,hL,hC,haxis,?_⟩
  intro u hu v hv
  have hp : (u,v) ∈ closedCornerQuadrant R :=
    ⟨⟨hu.1.le,hu.2.le.trans hrR⟩,⟨hv.1.le,hv.2.le.trans hrR⟩⟩
  dsimp only
  rw [h.radius_eq (u,v) hp]
  exact hbounds u hu v hv

end IntrinsicRodCorner

end

end TruthMines.Core.Geometry.Lorentzian.Ernst
