module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The trace radical of a faithful representation

A stabilized power in the singly generated algebra supplies an idempotent.
In characteristic zero its trace detects whether the power vanished.
-/

@[expose] public section

set_option autoImplicit false

open LinearMap

namespace TruthMines.Results.LefschetzPrimitiveLifting

noncomputable section

variable {K B V : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [FiniteDimensional K B]

/-- Stabilize the images of right multiplication. The factor on the left also
works in a noncommutative algebra. -/
theorem stablePower (K : Type*) [Field K] {C : Type*} [Ring C] [Algebra K C] [FiniteDimensional K C] (x : C) :
    ∃ (n : ℕ) (b : C), 0 < n ∧ b * (x ^ n * x ^ n) = x ^ n := by
  let d : ℕ →o (Submodule K C)ᵒᵈ :=
    ⟨fun i => range (mulRight K (x ^ i)), by
      intro i j h
      change range (mulRight K (x ^ j)) ≤ range (mulRight K (x ^ i))
      rintro _ ⟨y, rfl⟩
      refine ⟨y * x ^ (j-i), ?_⟩
      change y * x ^ (j-i) * x ^ i = y * x ^ j
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes d
  have hs : range (mulRight K (x ^ (n+1))) = range (mulRight K (x ^ ((n+1)+(n+1)))) :=
    (hn _ (Nat.le_succ n)).symm.trans (hn _ (by omega))
  have hx : x ^ (n+1) ∈ range (mulRight K (x ^ (n+1))) := ⟨1, one_mul _⟩
  rw [hs] at hx
  obtain ⟨b, hb⟩ := hx
  refine ⟨n+1, b, Nat.succ_pos n, ?_⟩
  rw [← pow_add]
  exact hb

/-- A non-nilpotent element of an associative algebra would supply a
nonzero idempotent in its principal right ideal. -/
theorem trace_nilpotent (ρ : B →ₐ[K] Module.End K V) (hρ : Function.Injective ρ)
    (x : B) (hx : ∀ b : B, trace K V (ρ (x * b)) = 0) : IsNilpotent x := by
  let C := Algebra.adjoin K {x}
  let y : C := ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
  obtain ⟨n, b, hn, hb⟩ := stablePower K y
  have hc : Commute b (y ^ n) := by exact Commute.all _ _
  have hi : IsIdempotentElem (b * y ^ n) := by
    change b * y ^ n * (b * y ^ n) = b * y ^ n
    rw [← mul_assoc, mul_assoc b (y ^ n), ← hc.eq, mul_assoc, mul_assoc, hb]
  have hh : IsIdempotentElem (ρ (C.val (b * y ^ n))) := (hi.map C.val).map ρ
  have ht : trace K V (ρ (C.val (b * y ^ n))) = 0 := by
    rw [hc.eq, map_mul, map_pow]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ', mul_assoc]
    exact hx _
  have hp := hρ ((LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hh ht).trans
    (map_zero ρ).symm)
  have hp' : b * y ^ n = 0 := Subtype.ext hp
  rw [← mul_assoc, hp', zero_mul] at hb
  exact ⟨n, by simpa using congrArg C.val hb.symm⟩

theorem mem_jacobson_of_trace (ρ : B →ₐ[K] Module.End K V) (hρ : Function.Injective ρ)
    (x : B) (hx : ∀ b : B, trace K V (ρ (x * b)) = 0) : x ∈ Ring.jacobson B := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hn : IsNilpotent (y * x) := by
    apply trace_nilpotent ρ hρ
    intro b
    rw [mul_assoc, map_mul, trace_mul_comm, ← map_mul, mul_assoc]
    exact hx _
  obtain ⟨z, hz⟩ := hn.isUnit_one_add.exists_left_inv
  exact ⟨z, by simpa [mul_add, ← mul_assoc, add_comm, sub_eq_zero] using hz⟩

omit [CharZero K] [FiniteDimensional K V] in
theorem trace_of_mem_jacobson (ρ : B →ₐ[K] Module.End K V)
    {x : B} (hx : x ∈ Ring.jacobson B) (b : B) : trace K V (ρ (x * b)) = 0 := by
  have : IsArtinianRing B := isArtinian_of_tower K (inferInstance : IsArtinian K B)
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := B)
  have hxb := (Ring.jacobson B).mul_mem_right b hx
  have hp : (x * b) ^ n ∈ (Ring.jacobson B) ^ n := Ideal.pow_mem_pow hxb n
  rw [hn] at hp
  have hnil : IsNilpotent (x * b) := ⟨n, hp⟩
  exact (isNilpotent_trace_of_isNilpotent (hnil.map ρ)).eq_zero

end
end TruthMines.Results.LefschetzPrimitiveLifting
