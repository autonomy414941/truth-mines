module

public import TruthMines.HodgeChernLifting.Veronese
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Primary obstructions are in the semiregularity kernel

An essential point for using a dimension bound is that the squares
already belong to the residual space being counted. In the central
complex the mixed curvature acts centrally on cohomology. This is a
consequence of the pencil identities, without any strict centrality
assumption on cochain representatives.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open TruthMines.Core.Geometry.Hodge.PolynomialCylinder

open Polynomial IsLocalRing

variable {A R U W ι : Type*} [CommRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  {C : Frame A U W ι} {P : Ambient C R} {τ : R →ₗ[A] A} {b : R}

namespace Connection

variable (L : Connection P τ b)

private theorem left_shift (p : R[X]) : (X*p).coeff 0 = 0 := by
  change constantCoeff (X*p) = 0
  rw [map_mul, origin_X, zero_mul]

include L

theorem mixed_closed : P.D b + L.e (P.two C.f) = 0 := by
  have h := congrArg (fun p : R[X] => p.coeff 1) L.curved.bianchi
  simpa only [pencil_apply, total, coeff_add, coeff_coeffMap, coeff_X_mul, coeff_C,
    one_ne_zero, ↓reduceIte, zero_add, left_shift, add_zero, coeff_zero,
    LinearMap.toAddMonoidHom_coe] using h

theorem mixed_even : P.s b = b := by
  have h := congrArg (fun p : R[X] => p.coeff 1) L.curved.even
  simpa only [coe_mapRingHom, coeff_map, total, coeff_add, coeff_X_mul, coeff_C,
    one_ne_zero, ↓reduceIte, zero_add, left_shift, add_zero] using h

theorem mixed_commutator (v : R) :
    P.D (L.e v) + L.e (P.D v) = b*v - v*b := by
  have h := congrArg (fun p : R[X] => p.coeff 1) (L.curved.square (Polynomial.C v))
  simpa only [pencil_apply, total, coeffMap_C, coeff_add, coeff_coeffMap, coeff_X_mul,
    coeff_C, one_ne_zero, ↓reduceIte, zero_add, left_shift, add_zero, coeff_sub,
    coeff_mul_C, coeff_C_mul, coeff_X, one_mul, zero_mul, LinearMap.toAddMonoidHom_coe] using h

variable [IsLocalRing A]

theorem mixed_small (hf : C.f ∈ thick W (maximalIdeal A)) :
    P.D b ∈ thick R (maximalIdeal A) := by
  rw [eq_neg_of_add_eq_zero_left L.mixed_closed]
  exact Submodule.neg_mem _ (thick_map L.e (thick_map P.two hf))

theorem mixed_power_closed (hf : C.f ∈ thick W (maximalIdeal A)) (j : ℕ) :
    P.D (b^j) ∈ thick R (maximalIdeal A) := by
  have hb := L.mixed_small hf
  induction j with
  | zero =>
    have e := P.curved.leibniz 1 1
    simp only [one_mul, mul_one, map_one] at e
    have ee : P.D 1 = 0 := add_left_cancel (a := P.D 1) (e.symm.trans (add_zero _).symm)
    rw [pow_zero, ee]
    exact Submodule.zero_mem _
  | succ j hi =>
    rw [pow_succ, show P.D (b^j*b) = P.D (b^j)*b + P.s (b^j)*P.D b from
      P.curved.leibniz _ _]
    exact Submodule.add_mem _ (thick_map (LinearMap.mulRight A b) hi)
      (thick_map (LinearMap.mulLeft A _) hb)

private theorem power_commutator (hf : C.f ∈ thick W (maximalIdeal A)) {v : R}
    (hv : P.D v ∈ thick R (maximalIdeal A)) (j : ℕ) :
    ∃ w, b^j*v - v*b^j - P.D w ∈ thick R (maximalIdeal A) := by
  have hb := L.mixed_small hf
  have hc : b*v - v*b - P.D (L.e v) ∈ thick R (maximalIdeal A) := by
    rw [← L.mixed_commutator v, add_sub_cancel_left]
    exact thick_map L.e hv
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨w,hw⟩ := ih
    have hD := L.mixed_power_closed hf j
    refine ⟨b^j * L.e v + w*b,?_⟩
    have e : b^(j+1)*v - v*b^(j+1) - P.D (b^j * L.e v + w*b) =
        b^j * (b*v - v*b - P.D (L.e v)) + (b^j*v - v*b^j - P.D w)*b -
          P.D (b^j)*L.e v - P.s w*P.D b := by
      rw [map_add, show P.D (b^j * L.e v) = P.D (b^j)*L.e v + P.s (b^j)*P.D (L.e v)
        from P.curved.leibniz _ _,
        show P.D (w*b) = P.D w*b + P.s w*P.D b from P.curved.leibniz _ _,
        map_pow P.s, L.mixed_even, pow_succ]
      noncomm_ring
    rw [e]
    exact Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ (thick_map (LinearMap.mulLeft A _) hc)
        (thick_map (LinearMap.mulRight A _) hw)) (thick_map (LinearMap.mulRight A _) hD))
      (thick_map (LinearMap.mulLeft A _) hb)

theorem mixed_square (h₂ : IsUnit (2:A)) (hf : C.f ∈ thick W (maximalIdeal A)) {v : R}
    (ho : P.s v = -v) (hv : P.D v ∈ thick R (maximalIdeal A)) (j : ℕ) :
    τ (v*v*b^j) ∈ maximalIdeal A := by
  obtain ⟨w,hw⟩ := L.power_commutator hf hv j
  have h₁ := thick_coeff τ (thick_map (LinearMap.mulLeft A v) hw)
  change τ (v*(b^j*v - v*b^j - P.D w)) ∈ maximalIdeal A at h₁
  have h₂' : τ (v * P.D w) ∈ maximalIdeal A := by
    have e : τ (P.D v*w - v*P.D w) = 0 := by
      rw [sub_eq_add_neg, ← neg_mul, ← ho]
      exact (congrArg τ (P.curved.leibniz v w)).symm.trans (L.trace.closed _)
    rw [map_sub, sub_eq_zero] at e
    rw [← e]
    exact thick_coeff τ (thick_map (LinearMap.mulRight A w) hv)
  have he : τ (v*(b^j*v)) = -τ (v*v*b^j) := by
    rw [← mul_assoc, mul_assoc v v (b^j), show τ (v*(v*b^j)) = τ (v*b^j*P.s v)
      from L.trace.cyclic _ _, ho, mul_neg, map_neg, neg_neg]
  rw [mul_sub, mul_sub, map_sub, map_sub, he, ← mul_assoc] at h₁
  obtain ⟨r,hr⟩ := h₂.exists_left_inv
  have h := (maximalIdeal A).add_mem h₁ h₂'
  rw [sub_add_cancel, show -τ (v*v*b^j) - τ (v*v*b^j) = -(2*τ (v*v*b^j)) by rw [two_mul]; abel,
    Submodule.neg_mem_iff] at h
  have hh := (maximalIdeal A).mul_mem_left r h
  rwa [← mul_assoc, hr, one_mul] at hh

end Connection

variable [IsLocalRing A] [Fintype ι]

theorem Ambient.residual_square (P : Ambient C R) (h₂ : IsUnit (2:A))
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A)) (a : ι → A) :
    P.residual (C.square a) := by
  let v := P.one (mix a C.v)
  have he : P.two (C.square a) = v*v := P.multiply _ _
  have hd : P.D v ∈ thick R (maximalIdeal A) := by
    unfold v
    rw [← P.differential]
    exact thick_map P.two (C.mixed_cycle hv a)
  unfold Ambient.residual
  rw [he]
  refine ⟨?_,?_,fun τ b L j _ => L.mixed_square h₂ hf (P.odd _) hd j⟩
  · rw [show P.D (v*v) = P.D v * v + P.s v * P.D v from P.curved.leibniz _ _]
    exact Submodule.add_mem _ (thick_map (LinearMap.mulRight A v) hd)
      (thick_map (LinearMap.mulLeft A _) hd)
  · intro τ T _
    rw [show τ (v*v) = 0 from T.trace_square h₂ (P.odd _)]
    exact Submodule.zero_mem _

end TruthMines.HodgeChernLifting
