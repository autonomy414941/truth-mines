module

public import TruthMines.HodgeChernLifting.Frame
public import TruthMines.HodgeChernLifting.Identities
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Compatibility tests in a curved algebra

An ambient algebra supplies Bianchi identities in degree three and
trace identities in degrees two and four. Only the degree-one and
degree-two spaces need adic completeness and separatedness, respectively.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {A R U W ι : Type*} [CommRing A]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]

/-- Take the same combination of the frame vectors and their errors. -/
def mix [Fintype ι] (c : ι → A) : (ι → U) →ₗ[A] U :=
  ∑ i, c i • LinearMap.proj i

theorem mix_apply [Fintype ι] (c : ι → A) (u : ι → U) : mix c u = ∑ i, c i • u i := by
  simp [mix, LinearMap.sum_apply]

theorem mix_map [Fintype ι] (c : ι → A) (u : ι → U) (p : U →ₗ[A] W) :
    mix c (fun i => p (u i)) = p (mix c u) := by
  simp only [mix_apply, map_sum, map_smul]

/-- A realization of the low degree maps in a curved differential algebra.
In the geometric model U and W are the degree-one and degree-two
pieces, and one and two are their inclusions. -/
structure Ambient (C : Frame A U W ι) (R : Type*) [Ring R] [Algebra A R] where
  s : R →+* R
  D : R →ₗ[A] R
  one : U →ₗ[A] R
  two : W →ₗ[A] R
  odd : ∀ u, s (one u) = -one u
  differential : ∀ u, two (C.d u) = D (one u)
  multiply : ∀ u v, two (C.prod u v) = one u * one v
  curved : IsCurved s D.toAddMonoidHom (two C.f)

variable [Ring R] [Algebra A R] {C : Frame A U W ι}

namespace Ambient

variable (P : Ambient C R)

theorem object_eq (x : Option ι → U) :
    P.two (C.error x none) = twist P.D.toAddMonoidHom (P.two C.f) (P.one (x none)) := by
  simp [Frame.error, twist, P.differential, P.multiply]

theorem tangent_eq (x : Option ι → U) (u : U) :
    P.two (C.d u + C.bracket (x none) u) =
      perturbed P.s P.D.toAddMonoidHom (P.one (x none)) (P.one u) := by
  rw [perturbed_odd (P.odd u)]
  simp [Frame.bracket_apply, P.differential, P.multiply, add_assoc]

theorem perturbed_curved (x : Option ι → U) :
    IsCurved P.s (perturbed P.s P.D.toAddMonoidHom (P.one (x none))) (P.two (C.error x none)) := by
  rw [P.object_eq]
  exact P.curved.perturb (P.odd _)

variable [IsLocalRing A]

theorem bianchi_object (l : R →ₗ[A] A) :
    l.comp (P.D.comp P.two) ∈ C.objectTests := by
  intro n x hx he
  change l (P.D (P.two (C.error x none))) ∈ _
  have h : P.D (P.two (C.error x none)) =
      P.two (C.error x none) * P.one (x none) - P.one (x none) * P.two (C.error x none) := by
    rw [P.object_eq]
    exact P.curved.twist_bianchi (P.odd _)
  rw [h, pow_succ]
  apply thick_coeff
  have a := thick_map P.one (thick_apply hx none)
  have b := thick_map P.two (thick_apply he none)
  apply Submodule.sub_mem _ (thick_mul b a)
  rw [mul_comm]
  exact thick_mul a b

theorem bianchi_frame (l : R →ₗ[A] A) (i : ι) :
    l.comp ((P.D.comp P.two).comp (LinearMap.proj i)) ∈ C.frameTests := by
  intro n x hx he hz
  let v := P.one (C.v i + x (some i))
  let z := P.two (C.error x none)
  let w := P.two (C.error x (some i))
  change l (P.D w) ∈ _
  have hw : w = perturbed P.s P.D.toAddMonoidHom (P.one (x none)) v := P.tangent_eq x _
  have h : P.D w + P.one (x none) * w - w * P.one (x none) = z * v - v * z := by
    have h₁ : P.s w = w := by
      have h₂ := (P.perturbed_curved x).odd v
      rw [show P.s v = -v from P.odd _, map_neg, neg_inj, ← hw] at h₂
      exact h₂.symm
    have h₂ := (P.perturbed_curved x).square v
    rw [← hw, perturbed_apply, h₁] at h₂
    exact h₂
  rw [sub_eq_iff_eq_add, ← eq_sub_iff_add_eq] at h
  rw [h]
  apply thick_coeff
  have a := thick_map P.one (thick_apply hx none)
  have b : w ∈ thick R (maximalIdeal A ^ (n+1)) := thick_map P.two (thick_apply he _)
  have c : z ∈ thick R (maximalIdeal A ^ (n+2)) := thick_map P.two hz
  apply Submodule.sub_mem
  · apply Submodule.add_mem
    · exact Submodule.sub_mem _ (thick_map (LinearMap.mulRight A v) c)
        (thick_map (LinearMap.mulLeft A v) c)
    · rw [pow_succ]
      exact thick_mul b a
  · rw [pow_succ']
    exact thick_mul a b

variable {τ : R →ₗ[A] A} (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom)
include T

theorem trace_object (h₂ : IsUnit (2:A)) (h : τ (P.two C.f) = 0) :
    τ.comp P.two ∈ C.objectTests := by
  intro n x _ _
  change τ (P.two (C.error x none)) ∈ _
  rw [P.object_eq, twist, map_add, map_add, h,
    show τ (P.D.toAddMonoidHom (P.one (x none))) = 0 from T.closed _,
    show τ (P.one (x none) * P.one (x none)) = 0 from T.trace_square h₂ (P.odd _)]
  simp

theorem trace_frame (i : ι) : (τ.comp P.two).comp (LinearMap.proj i) ∈ C.frameTests := by
  intro n x _ _ _
  change τ (P.two (C.d _ + C.bracket _ _)) ∈ _
  rw [P.tangent_eq]
  convert (maximalIdeal A ^ (n+2)).zero_mem using 1
  exact (T.perturb P.curved _).closed _

omit T

variable [Fintype ι]

/-- Product functional on the obstruction space from a tangent direction. -/
def pairing (τ : R →ₗ[A] A) (c : ι → A) : W →ₗ[A] A :=
  let v := P.one (mix c C.v)
  τ.comp ((LinearMap.mulRight A (v*v)).comp P.two)

omit [IsLocalRing A] in
theorem mixed_error (x : Option ι → U) (c : ι → A) :
    P.two (mix c (fun i => C.error x (some i))) =
      perturbed P.s P.D.toAddMonoidHom (P.one (x none))
        (P.one (mix c (fun i => C.v i + x (some i)))) := by
  let p := C.d + C.bracket (x none)
  change P.two (mix c (fun i => p (C.v i + x (some i)))) = _
  rw [mix_map]
  exact P.tangent_eq x _

omit [IsLocalRing A] in
theorem mix_small {I : Ideal A} {x : Option ι → W} (h : x ∈ thick _ I) (c : ι → A) :
    mix c (fun i => x (some i)) ∈ thick W I :=
  thick_map (mix c) (thick_pi fun i => thick_apply h (some i))

theorem mixed_change {x : Option ι → U} (hx : x ∈ thick _ (maximalIdeal A)) (c : ι → A) :
    P.one (mix c (fun i => C.v i + x (some i))) - P.one (mix c C.v) ∈
      thick R (maximalIdeal A) := by
  rw [← map_sub, ← map_sub]
  have h : (fun i => C.v i + x (some i)) - C.v = (fun i => x (some i)) := by
    ext i
    simp
  rw [h]
  exact thick_map P.one (mix_small hx c)

private theorem square_congr {z z' : R} (h : z - z' ∈ thick R (maximalIdeal A)) :
    z*z - z'*z' ∈ thick R (maximalIdeal A) := by
  rw [show z*z - z'*z' = (z-z')*z + z'*(z-z') by noncomm_ring]
  exact Submodule.add_mem _ (thick_map (LinearMap.mulRight A z) h)
    (thick_map (LinearMap.mulLeft A z') h)

private theorem replace_frame {n : ℕ} {x : Option ι → U} (hx : x ∈ thick _ (maximalIdeal A))
    (τ : R →ₗ[A] A) (c : ι → A) {z : W} (hz : z ∈ thick W (maximalIdeal A^(n+1)))
    (h : let v := P.one (mix c (fun i => C.v i + x (some i)))
         τ (P.two z * (v*v)) ∈ maximalIdeal A ^ (n+2)) :
    P.pairing τ c z ∈ maximalIdeal A ^ (n+2) := by
  have e := thick_coeff τ (thick_mul (thick_map P.two hz) (square_congr (P.mixed_change hx c)))
  rw [← pow_succ, mul_sub, map_sub] at e
  have ht := Submodule.sub_mem _ h e
  rw [sub_sub_cancel] at ht
  exact ht

include T

/-- The coefficient of order two evaluates the object obstruction against
all squares of the tangent vectors, even if the fibre is not smooth. -/
theorem quadratic_test (h₂ : IsUnit (2:A)) (c : ι → A) :
    P.pairing τ c ∈ C.objectTests := by
  intro n x hx he
  apply P.replace_frame hx τ c (thick_apply he none)
  let u := P.one (mix c (fun i => C.v i + x (some i)))
  let L := P.two (mix c (fun i => C.error x (some i)))
  have e : 2 * τ (P.two (C.error x none) * (u*u)) + τ (L*L) = 0 := by
    unfold L
    rw [P.mixed_error]
    exact (P.perturbed_curved x).quadratic (T.perturb P.curved _) (P.odd _)
  have hL : L ∈ thick _ (maximalIdeal A^(n+1)) := thick_map P.two (mix_small he c)
  have hl : L ∈ thick _ (maximalIdeal A) :=
    thick_mono (Ideal.pow_le_self (Nat.succ_ne_zero n)) hL
  have hm := thick_coeff τ (thick_mul hL hl)
  rw [← pow_succ] at hm
  obtain ⟨r,hr⟩ := h₂.exists_left_inv
  have hh := (maximalIdeal A ^ (n+2)).mul_mem_left r
    ((maximalIdeal A ^ (n+2)).neg_mem hm)
  rw [← eq_neg_of_add_eq_zero_left e, ← mul_assoc, hr, one_mul] at hh
  exact hh

/-- The cubic coefficient constrains the whole variation of the frame,
not merely the differential of each vector in isolation. -/
theorem cubic_test (h₃ : IsUnit (3:A)) (c : ι → A) :
    (P.pairing τ c).comp (mix c) ∈ C.frameTests := by
  intro n x hx he _
  apply P.replace_frame hx τ c (mix_small he c)
  rw [P.mixed_error]
  have h := (P.perturbed_curved x).cubic (T.perturb P.curved _) h₃
    (P.odd (mix c (fun i => C.v i + x (some i))))
  convert (maximalIdeal A ^ (n+2)).zero_mem using 1
  exact h

end Ambient
end TruthMines.HodgeChernLifting
