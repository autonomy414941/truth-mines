module

public import TruthMines.OddTrace.Normal
public import TruthMines.OddTrace.Split
public import TruthMines.OddTrace.Roots
public import TruthMines.OddTrace.Primes

/-!
# Exact odd support of the even Clifford algebra

Above each selected prime its two simple factors are matrix algebras
over a division quaternion algebra. At any other odd prime the algebra
is split over the field obtained by adjoining a square root of the
signed determinant, including when that square root is already present.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

open Parameter

namespace Local

variable {S : Finset ℕ} {N p : ℕ} [Fact p.Prime]

theorem unit_other (h : Prepared S N) (hp : p ≠ 2) (he : p ∉ S) :
    ∃ x y : ℚ_[p], x^2 - 5*y^2 = (N : ℚ_[p]) := by
  by_cases ep : p = 5
  · subst p
    apply norm_unit hp h.unit
    exact Or.inr (not_not.mp <| mt h.five.mpr he)
  have hu : (N : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,← h.support p Fact.out hp ep]
    exact he
  apply norm_unit hp hu
  left
  have hn : ¬p ∣ 5 := mt (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
    (show Nat.Prime 5 by decide)).mp ep
  simpa using (show ((5 : ℕ) : ZMod p) ≠ 0 from mt (ZMod.natCast_eq_zero_iff _ _).mp hn)

theorem at_member (h : Prepared S N) (he : p ∈ S) :
    Anisotropic (N : ℚ_[p]) ∧ ∃ t : ℚ_[p], t ≠ 0 ∧ t^2 = -(Δ N : ℚ_[p]) := by
  obtain ⟨hp,hp₂,hh⟩ := h.eligible p he
  rcases hh with rfl | h₅
  · exact ⟨at_five (h.five.mp he),above_five (h.five.mp he)⟩
  have ep : p ≠ 5 := by
    rintro rfl
    exact h₅ (by rw [show (5 : ZMod 5) = 0 by simpa using ZMod.natCast_self 5]; exact ⟨0,by simp⟩)
  obtain ⟨b,hb,hn⟩ := h.simple p he ep
  refine ⟨inert h₅ ?_,at_divisor hp₂ ⟨b,hb⟩⟩
  have h₁ : ‖(b : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hn)
  rw [hb, Nat.cast_mul, norm_mul, h₁, mul_one, Padic.norm_p]

/-- At the selected primes, two matrix algebras over a division algebra. -/
theorem division_factors (h : Prepared S N) (he : p ∈ S) :
    Nonempty (CliffordAlgebra.even (traceForm ℚ_[p] N h.pos) ≃ₐ[ℚ_[p]]
      Spin.Block (N : ℚ_[p]) × Spin.Block (N : ℚ_[p])) ∧
    (∀ x : Spin.D (N : ℚ_[p]), x ≠ 0 → IsUnit x) := by
  obtain ⟨hd,t,ht,heq⟩ := at_member h he
  have hN : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  have e : 5*(N : ℚ_[p])*t^2 = -5*N*Δ N := by rw [heq];ring
  exact ⟨⟨(evenNormal ℚ_[p] N h.pos).trans (Spin.splitCentre e hN ht)⟩,
    quaternion_division hd⟩

/-- At remaining odd primes, the two factors over the discriminant extension. -/
theorem split_factors (h : Prepared S N) (hp : p ≠ 2) (he : p ∉ S)
    (F : Type*) [Field F] [CharZero F] [Algebra ℚ_[p] F] (t : F)
    (ht : t^2 = -(Δ N : F)) :
    Nonempty (CliffordAlgebra.even (traceForm F N h.pos) ≃ₐ[F]
      Spin.Four F × Spin.Four F) := by
  obtain ⟨x,y,heq⟩ := unit_other h hp he
  have hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  have hn : t ≠ 0 := fun e => (neg_ne_zero.mpr (Δ_ne h.pos : (Δ N : F) ≠ 0))
    (by rw [← ht,e]; norm_num)
  have hm := congrArg (algebraMap ℚ_[p] F) heq
  simp only [map_sub,map_mul,map_pow,map_natCast,map_ofNat] at hm
  have e : 5*(N : F)*t^2 = -5*N*Δ N := by rw [ht];ring
  exact ⟨(evenNormal F N h.pos).trans (Spin.matrixCentre hm hN e hn)⟩

end Local

end

end TruthMines.OddTrace
