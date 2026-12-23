module

public import TruthMines.HodgeChernLifting.Semiregularity

/-!
# Degree-zero semiregularity components

A closed trace detects the ordinary trace of an obstruction.
This is precisely the j = 0 component, with a one-column target.
The Hodge condition is then the vanishing of the trace of the
reference curvature.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open Polynomial IsLocalRing TruthMines.Core.Geometry.Hodge.PolynomialCylinder

variable {A R U W ι K : Type*} [CommRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  {C : Frame A U W ι} (P : Ambient C R) (τ : R →ₗ[A] A)
  (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom)

/-- Extend the vertical differential without a horizontal component. -/
def verticalConnection (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom) :
    Connection P τ 0 where
  e := 0
  c := 0
  curved := by
    have he : pencil P.D.toAddMonoidHom (0 : R →ₗ[A] R).toAddMonoidHom =
        coeffMap P.D.toAddMonoidHom := by
      have h (p : R[X]) : coeffMap (0 : R →ₗ[A] R).toAddMonoidHom p = 0 := by
        ext i
        rw [coeff_coeffMap, coeff_zero]
        rfl
      apply AddMonoidHom.ext
      intro p
      rw [pencil_apply, h, mul_zero, add_zero]
    rw [he, total, map_zero, mul_zero, add_zero, mul_zero, add_zero]
    exact P.curved.polynomial
  trace := T
  closed _ := map_zero _

variable [IsLocalRing A]

/-- Specialization of the filtered input to an ordinary trace. -/
def traceComponent (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom) :
    Component P A where
  τ := τ
  b := 0
  L := verticalConnection P τ T
  j := 0
  Q := {
    forms := ⟨0,0,fun _ => rfl,fun _ => rfl,fun _ => zero_add _⟩
    tr := τ.toAddMonoidHom
    eval := AddMonoidHom.id A
    vertical := T.closed
    horizontal := fun _ => map_zero _
    stokes_d := fun _ => rfl
    stokes_e := fun _ => rfl
    scalar := fun _ => rfl }

omit [IsLocalRing A] in
theorem trace_filtered (hf : τ (P.two C.f) = 0) : (traceComponent P τ T).staysFiltered := by
  let q := traceComponent P τ T
  refine ⟨q.Q.powerTrace 0,q.Q.closed 0,?_,rfl⟩
  change X^(0+1) ∣ coeffMap τ.toAddMonoidHom (total (P.two C.f) 0 0 ^ (0+1))
  rw [pow_one, pow_one, total, map_zero, mul_zero, add_zero, mul_zero, add_zero,
    coeffMap_C, LinearMap.toAddMonoidHom_coe, hf, map_zero]
  exact dvd_zero _

variable [Field K] [Algebra K A] [Module K W] [IsScalarTower K A W]

theorem trace_sigma (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hf : C.f ∈ thick W (maximalIdeal A)) (z : W) :
    (traceComponent P τ T).sigma ρ hρ hf (C.boundaries.mkQ z) = ρ (τ (P.two z)) := by
  rw [Component.sigma_apply]
  change ((Nat.factorial 0 : K)⁻¹ * ρ (τ (P.two z * (0:R)^0))) = _
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, mul_one]

end TruthMines.HodgeChernLifting
