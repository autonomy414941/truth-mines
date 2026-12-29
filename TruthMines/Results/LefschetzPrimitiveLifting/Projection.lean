module

public import TruthMines.Results.LefschetzPrimitiveLifting.Spectrum
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Trace projection onto a commuting algebra

A functional coming from a commuting operator kills the trace radical.
Its representative is central modulo that radical. On each primary
summand the eigenvalue equals a mean of weights.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (D : Subalgebra K (End K V)) {h z : End K V}

local notation "tr" => trace K V

/-- Trace projection onto an algebra commuting with h. No semisimplicity
of that algebra is needed, and the representative need not be unique. -/
theorem trace_project (hc : ∀ b ∈ D, h*b = b*h) :
    ∃ z ∈ D, ∀ b ∈ D, tr (z*b) = tr (h*b) := by
  let form : D →ₗ[K] D →ₗ[K] K := LinearMap.mk₂ K (fun x y => tr (y.val * x.val))
    (by intros; rw [Subalgebra.coe_add, mul_add, map_add])
    (by intros; rw [Subalgebra.coe_smul, mul_smul_comm, map_smul])
    (by intros; rw [Subalgebra.coe_add, add_mul, map_add])
    (by intros; rw [Subalgebra.coe_smul, smul_mul_assoc, map_smul])
  let phi := tr ∘ₗ (mulLeft K h) ∘ₗ D.val.toLinearMap
  have hp : phi ∈ range form.flip := by
    rw [← dualAnnihilator_ker_eq_range_flip, Submodule.mem_dualAnnihilator]
    intro x hx
    have hn := trace_nilpotent D.val (fun _ _ hv => Subtype.ext hv) x (by
      intro b
      rw [map_mul, trace_mul_comm]
      exact LinearMap.congr_fun (mem_ker.mp hx) b)
    have hm : Commute h x.val := hc x x.property
    exact (isNilpotent_trace_of_isNilpotent (hm.isNilpotent_mul_left (hn.map D.val))).eq_zero
  obtain ⟨z, hz⟩ := hp
  exact ⟨z.val, z.property, fun b hb => LinearMap.congr_fun hz ⟨b, hb⟩⟩

omit [CharZero K] in
theorem nilpotent_mod_jacobson (x : D)
    (hn : IsNilpotent (Ideal.Quotient.mk (Ring.jacobson D) x)) : IsNilpotent x := by
  have art : IsArtinianRing D := isArtinian_of_tower K (inferInstance : IsArtinian K D)
  obtain ⟨m, hm⟩ := hn
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := D)
  have hz := Ideal.pow_mem_pow hm n
  rw [hn] at hz
  exact IsNilpotent.of_pow (m := m) (show IsNilpotent (x ^ m) from ⟨n, hz⟩)

/-- A trace projection is central modulo the radical of D. If the
functional is nonzero, the projection therefore cannot be nilpotent. -/
theorem projection_not_nilpotent (hc : ∀ b ∈ D, h*b = b*h)
    (hz : z ∈ D) (hp : ∀ b ∈ D, tr (z*b) = tr (h*b))
    (ht : ∃ b ∈ D, tr (h*b) ≠ 0) : ¬IsNilpotent z := by
  obtain ⟨b, hb, hne⟩ := ht
  let x : D := ⟨z, hz⟩
  let y : D := ⟨b, hb⟩
  let π := Ideal.Quotient.mk (Ring.jacobson D)
  have hxy : Commute (π x) (π y) := by
    show π x * π y = π y * π x
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    apply mem_jacobson_of_trace D.val (fun _ _ hv => Subtype.ext hv)
    intro a
    change tr ((z*b - b*z)*a.val) = 0
    rw [sub_mul, map_sub, mul_assoc, hp _ (D.mul_mem hb a.property),
      mul_assoc b z, trace_mul_comm K b, mul_assoc z, hp _ (D.mul_mem a.property hb),
      ← mul_assoc h b, hc b hb, mul_assoc, trace_mul_comm K b, mul_assoc, sub_self]
  intro hn
  have hx : IsNilpotent x := by
    obtain ⟨n, hn⟩ := hn
    exact ⟨n, Subtype.ext (by change z ^ n = 0; exact hn)⟩
  have hnil : IsNilpotent (x*y) := nilpotent_mod_jacobson D _ (by
    rw [map_mul]
    exact hxy.isNilpotent_mul_right (hx.map π))
  apply hne
  rw [← hp b hb]
  exact (isNilpotent_trace_of_isNilpotent (hnil.map D.val)).eq_zero

/-- On each primary summand the projected operator has eigenvalue equal
to the mean of the grading there. -/
theorem projection_spectrum (hz : z ∈ D) (hp : ∀ b ∈ D, tr (z*b) = tr (h*b))
    (hr : ∀ p ∈ D, IsIdempotentElem p → ∃ q : ℚ, tr (h*p) = (q : K))
    (c : K) (hc : z.HasEigenvalue c) : ∃ q : ℚ, c = (q : K) := by
  obtain ⟨p, hpd, hi, hne, hn⟩ := eigen_projection D hz hc
  obtain ⟨q, hq⟩ := hr p hpd hi
  have hs := (isNilpotent_trace_of_isNilpotent hn).eq_zero
  have ht : tr p ≠ 0 := fun h0 => hne (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi h0)
  rw [map_sub, map_smul, hp p hpd, hq, smul_eq_mul, sub_eq_zero] at hs
  rw [trace_projection hi] at hs ht
  exact ⟨q / finrank K p.range, by
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff ht]
    exact hs.symm⟩

theorem positive_trace_projection [IsAlgClosed K] (hc : ∀ b ∈ D, h*b = b*h)
    (hr : ∀ p ∈ D, IsIdempotentElem p → ∃ q : ℚ, tr (h*p) = (q : K))
    (ht : ∃ b ∈ D, tr (h*b) ≠ 0) :
    ∃ z ∈ D, (∀ b ∈ D, tr (z*b) = tr (h*b)) ∧ ∃ q : ℚ, 0 < q ∧ tr (h*z) = (q : K) := by
  obtain ⟨z, hz, hp⟩ := trace_project D hc
  obtain ⟨q, hq, he⟩ := positive_trace_square (projection_not_nilpotent D hc hz hp ht)
    (projection_spectrum D hz hp hr)
  exact ⟨z, hz, hp, q, hq, (hp _ hz).symm.trans he⟩

end
end TruthMines.Results.LefschetzPrimitiveLifting
