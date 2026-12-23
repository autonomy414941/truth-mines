module

public import TruthMines.HodgeChernLifting.Hodge
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Two tangent classes and three residual obstructions

Here a single nonzero quartic pairing suffices. The determinant formula
is forced by cyclicity and does not have to be verified separately.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing Module

variable {A R U W K : Type*} [CommRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  {C : Frame A U W (Fin 2)} {P : Ambient C R}

private theorem comm_square {s : R →+* R} {D : R →+ R} {τ : R →ₗ[A] A}
    (T : IsTrace s D τ.toAddMonoidHom) {x y : R} (hx : s x = -x) (hy : s y = -y) :
    τ ((x*y-y*x)*(x*y-y*x)) = 2 * τ (x*x*(y*y)) := by
  have cyc (u v w z : R) (hu : s u = -u) :
      τ (u*v*(w*z)) = -τ (v*w*(z*u)) := by
    rw [mul_assoc u, show τ (u*(v*(w*z))) = τ (v*(w*z)*s u) from T.cyclic _ _,
      hu, mul_neg, map_neg, mul_assoc, mul_assoc, mul_assoc]
  have h₁ := cyc x y x y hx
  have h₂ := cyc y x x y hy
  have h₃ := cyc x y y x hx
  have h₄ : τ (y*y*(x*x)) = τ (x*x*(y*y)) := by
    rw [show τ (y*y*(x*x)) = τ (x*x*s (y*y)) from T.cyclic _ _, map_mul s, hy, neg_mul_neg]
  rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, h₁, h₂, h₃, h₄, two_mul]
  abel

private theorem comm_det (x y : R) (a b c d : A) :
    (a • x + b • y)*(c • x + d • y) - (c • x + d • y)*(a • x + b • y) =
      (a*d-b*c) • (x*y - y*x) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul, sub_smul, smul_sub, smul_add]
  rw [mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b]
  abel

theorem Ambient.pair_determinant (P : Ambient C R)
    (τ : R →ₗ[A] A) (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom)
    (h₂ : IsUnit (2:A)) (a c : Fin 2 → A) :
    P.pairing τ c (C.square a) =
      τ ((P.one (C.v 0))^2 * (P.one (C.v 1))^2) * (a 0*c 1 - a 1*c 0)^2 := by
  let v (i : Fin 2) := P.one (C.v i)
  let u (a : Fin 2 → A) := P.one (mix a C.v)
  have hu (a : Fin 2 → A) : u a = a 0 • v 0 + a 1 • v 1 := by
    simp [u, v, mix_apply, Fin.sum_univ_two]
  have hc : u a*u c - u c*u a = (a 0*c 1 - a 1*c 0) • (v 0*v 1 - v 1*v 0) := by
    rw [hu, hu, comm_det]
  change τ (P.two (C.prod _ _) * (u c * u c)) = τ (v 0 ^ 2 * v 1 ^ 2) * _
  rw [P.multiply, pow_two (v 0), pow_two (v 1)]
  apply h₂.mul_left_cancel
  rw [← comm_square T (P.odd _) (P.odd _), hc, smul_mul_assoc, mul_smul_comm, map_smul,
    map_smul, comm_square T (P.odd _) (P.odd _), smul_eq_mul, smul_eq_mul]
  ring

variable [IsLocalRing A] [Field K] [CharZero K] [Algebra K A]
  [Module K W] [IsScalarTower K A W] [Algebra ℚ A]

omit [IsLocalRing A] [Algebra ℚ A] [Module K W] [IsScalarTower K A W] in
theorem Ambient.minors_of_pair (P : Ambient C R) (ρ : A →ₐ[K] K)
    (τ : R →ₗ[A] A) (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom)
    (hp : ρ (τ ((P.one (C.v 0))^2 * (P.one (C.v 1))^2)) ≠ 0) :
    P.minorTraces ρ.toRingHom := by
  have h₂ : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
      (show (2:K) ≠ 0 by norm_num)).map (algebraMap K A)
  intro i j hij
  refine ⟨τ,_,T,hp,fun a c => ?_⟩
  simp only [P.pair_determinant τ T h₂, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    map_mul, map_pow, map_sub]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rfl
  · congr 1
    change (ρ (a 0) * ρ (c 1) - ρ (a 1) * ρ (c 0)) ^ 2 =
      (ρ (a 1) * ρ (c 0) - ρ (a 0) * ρ (c 1)) ^ 2
    ring
  · exact (hij rfl).elim

/-- **Three-obstruction criterion.** A single nonzero quartic period
and a bound of three on the semiregularity kernel suffice to lift
the object and the pair and obtain a finite flat chart of degree three. -/
theorem propagate_pair {J S : Type*} [Ring S] (P : Ambient C R)
    [IsPrecomplete (maximalIdeal A) U] [IsHausdorff (maximalIdeal A) W]
    (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hs : SeparatesReduction A R) (hs' : SeparatesReduction A W)
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (F : J → Component P S) (hF : ∀ j, (F j).staysFiltered)
    [FiniteDimensional K (P.kernel ρ hρ hf F)]
    (hd : finrank K (P.kernel ρ hρ hf F) ≤ 3)
    (τ : R →ₗ[A] A) (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom)
    (hp : ρ (τ ((P.one (C.v 0))^2 * (P.one (C.v 1))^2)) ≠ 0) :
    finrank K (P.kernel ρ hρ hf F) = 3 ∧
    (∀ a : Fin 2 → A, (∃ i, ρ (a i) ≠ 0) → C.square a ∉ C.boundaries) ∧
    P.detectsCommutant ρ hρ hf F ∧ Propagates C := by
  have e := propagate P ρ hρ hs hs' hf hv F hF
    (by rw [Fintype.card_fin]; exact hd) (P.minors_of_pair ρ τ T hp)
  rw [Fintype.card_fin] at e
  exact e

end TruthMines.HodgeChernLifting
