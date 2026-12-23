module

public import TruthMines.BiquadraticDicksonK3.BranchGeometry
public import TruthMines.BiquadraticDicksonK3.Parameters
public import TruthMines.BiquadraticDicksonK3.Responses

/-!
# The simultaneous degree-1280 correspondence

Starting from arbitrary coefficients b ≠ 0 and c in an algebraically
closed field of characteristic zero, we construct both coverings and
a finite inclusion of function fields. The induced pullback has exactly
four displayed character terms. On the target, normalized pull-push
acts on the constant multiples of the volume form through both real
quadratic fields, with four rationally independent responses.

This is a statement about the explicit algebraic correspondence and
rational differential forms. Identifying the Hodge endomorphism field
and treating algebraic cycles on powers require geometric input beyond
the statements here.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K] [CharZero K]

namespace Parameters

variable (p : Parameters K)

structure Covering : Prop where
  scalar : ∀ a : K, p.projection.hom (Plane.ground p.b p.c a) = p.const a
  x : p.projection.hom (Plane.X p.b p.c) = p.generic.X
  r : p.projection.hom (Plane.r p.b p.c) = p.generic.r
  w : p.projection.hom (Plane.w p.b p.c) = p.generic.w
  injective : Function.Injective p.projection.hom
  finite :
    let _ := p.projection.hom.toAlgebra
    FiniteDimensional (Plane p.b p.c) p.Product
  degree : fieldDegree p.projection.hom = 1280
  nonzero : p.pulled ≠ 0
  formula : p.pulled =
    (16 * (p.const p.t - 1) / 5 * (p.generic.z - p.generic.z⁻¹) *
    (p.generic.s ^ 7 - p.generic.s ^ 3) / p.generic.v₁ ^ 10) • p.logs
  components : ∀ j k, p.component j k ≠ 0
  orbit : ∀ g h : Deck K, p.orbit g h =
    ∑ j, ∑ k, p.const (phase j k g / phase j k h) • p.component j k

structure Response {u v : K} (hu : IsPrimitiveRoot u 8) (hv : IsPrimitiveRoot v 10) : Prop where
  distinct : Function.Injective (fun c : Bool × Bool =>
    (phase c.1 c.2 (xDeck hu), phase c.1 c.2 (vDeck hv)))
  radical₂ : alpha u ^ 2 = 2
  radical₅ : (1 - 2*beta v) ^ 2 = 5
  nonzero : Plane.omega p.b p.c ≠ 0
  first : ∀ a : K,
    p.correspondence (xDeck hu) (Plane.ground p.b p.c a • Plane.omega p.b p.c) =
      Plane.ground p.b p.c (a * alpha u) • Plane.omega p.b p.c
  second : ∀ a : K,
    p.correspondence (vDeck hv) (Plane.ground p.b p.c a • Plane.omega p.b p.c) =
      Plane.ground p.b p.c (a * beta v) • Plane.omega p.b p.c
  independent :
    let _ := Module.compHom p.Forms (algebraMap ℚ (Plane p.b p.c))
    let A := p.correspondence (xDeck hu)
    let B := p.complement (vDeck hv)
    let ω := Plane.omega p.b p.c
    LinearIndependent ℚ ![ω, A ω, B ω, A (B ω)]

variable [IsAlgClosed K]

theorem covering : Covering p where
  scalar := p.projection.constants
  x := p.projection.first
  r := p.projection.second
  w := p.projection.root
  injective := p.projection.hom.injective
  finite := p.projection_finite
  degree := p.projection_degree
  nonzero := p.pulled_ne
  formula := p.pulled_formula
  components := p.component_ne
  orbit := p.orbit_sum

theorem response {u v : K} (hu : IsPrimitiveRoot u 8) (hv : IsPrimitiveRoot v 10) :
    p.Response hu hv where
  distinct := distinct_phases hu hv
  radical₂ := alpha_sq hu
  radical₅ := sqrtFive_sq hv
  nonzero := p.omega_ne
  first a := p.correspondence_const a (p.x_action hu)
  second a := p.correspondence_const a (p.v_action hv)
  independent := p.independent_responses hu hv

end Parameters

/-- Full two-parameter family, including the critical lines. All data
for the cyclic covers and the two rotations are produced here. -/
theorem simultaneous [IsAlgClosed K] (b c : K) (hb : b ≠ 0) :
    BranchGeometry b c ∧
    ∃ p : Parameters K, p.b = b ∧ p.c = c ∧
      (Good b c ↔ p.t ≠ p.u ∧ p.t*p.u ≠ 1) ∧ p.Covering ∧
      ∃ (u v : K) (hu : IsPrimitiveRoot u 8) (hv : IsPrimitiveRoot v 10), p.Response hu hv := by
  obtain ⟨p,rfl,rfl⟩ := Parameters.surjective b c hb
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 8
  obtain ⟨v,hv⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 10
  exact ⟨branch_geometry hb _, p, rfl, rfl, p.good_parameters hb, p.covering,
    u, v, hu, hv, p.response hu hv⟩


end TruthMines.BiquadraticDicksonK3
