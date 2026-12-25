module

public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

open WittVector

variable {X : Type*} [Fintype X]

/-- Lift the formal sum multiplicatively on each summand, as in the
Alpöge–Anonymous–Claude Witt lift. A vanishing second moment constrains the next carry. -/
private theorem two_ghosts {R : Type*} [CommRing R] (z : X → R)
    (h₂ : ∑ i, z i ^ 2 = 0) :
    ∃ c : R, 3 * (∑ i, z i)^4 - 2 * (∑ i, z i ^ 4) = 8 * c := by
  let w : WittVector 2 R := ∑ i, teichmuller 2 (z i)
  have he (n : ℕ) : (∑ i ∈ Finset.range (n+1), (2 : R)^i * w.coeff i ^ (2^(n-i))) =
      ∑ i, z i ^ (2^n) := by
    have hg : ghostComponent n w = ∑ i, z i ^ (2^n) := by
      simp only [w, map_sum, ghostComponent_teichmuller]
    rw [ghostComponent_apply, aeval_wittPolynomial] at hg
    simpa using hg
  have e₀ := he 0
  have e₁ := he 1
  have e₂ := he 2
  norm_num [Finset.sum_range_succ, h₂] at e₀ e₁ e₂
  refine ⟨-w.coeff 2, ?_⟩
  rw [← e₀]
  linear_combination 2 * e₂ + (w.coeff 0 ^ 2 - 2 * w.coeff 1) * e₁

variable {K : Type*} [Field K] [CharZero K]

private theorem descend_eight {n : ℕ} {c : K} (hc : IsIntegral ℤ c)
    (he : (n : K) = 8*c) : 8 ∣ n := by
  have hr : IsIntegral ℤ ((n : ℚ)/8) := by
    apply (isIntegral_ratCast_iff (K := K)).mp
    convert hc using 1
    push_cast
    rw [he]
    ring
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  have ht' : (n : ℤ) = 8*t := by
    change (t : ℚ) = (n : ℚ)/8 at ht
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ht]
    ring
  exact_mod_cast (show (8 : ℤ) ∣ (n : ℤ) from ⟨t, ht'⟩)

private theorem obstruction {d m : ℕ} (hm : Odd m) (hd : d % 4 = 2) :
    ¬8 ∣ 3*(m*(d-1))^4*d^2 := by
  intro h
  have he : d % 8 = 2 ∨ d % 8 = 6 := by omega
  have hd' : d^2 ≡ 4 [MOD 8] := by
    rcases he with he | he
    · exact ((show d ≡ 2 [MOD 8] from he).pow 2).trans (by decide)
    · exact ((show d ≡ 6 [MOD 8] from he).pow 2).trans (by decide)
  have ho : 3*(m*(d-1))^4 ≡ 1 [MOD 2] := Nat.odd_iff.mp
    ((show Odd (3 : ℕ) by decide).mul (hm.mul (Nat.odd_iff.mpr (by omega))).pow)
  have hx : 3*(m*(d-1))^4*d^2 ≡ 4 [MOD 8] := (hd'.mul_left _).trans (ho.mul_right' 4)
  exact (by decide : ¬8 ∣ 4) ((hx.dvd_iff (dvd_refl _)).mp h)

/-- The required first moment is incompatible with a zero second moment and
a fourth moment divisible by four in the ring of algebraic integers. -/
theorem incompatible_moments {d m : ℕ} (hd : d % 4 = 2) (hm : Odd m)
    {q : K} (hq : q^2 = d)
    {z : X → K} (hz : ∀ i, IsIntegral ℤ (z i)) (h₁ : ∑ i, z i = (m*(d-1) : ℕ) * q)
    (h₂ : ∑ i, z i ^ 2 = 0)
    (h₄ : ∃ t : K, IsIntegral ℤ t ∧ ∑ i, z i ^ 4 = 4*t) : False := by
  let R := integralClosure ℤ K
  let u : X → R := fun i => ⟨z i, hz i⟩
  have hu : ∑ i, u i ^ 2 = 0 := by
    apply (show Function.Injective R.val from fun _ _ h => Subtype.ext h)
    simpa only [map_sum, map_pow, map_zero, u, Subalgebra.val_apply] using h₂
  obtain ⟨c, hc⟩ := two_ghosts u hu
  obtain ⟨t, ht, he⟩ := h₄
  apply obstruction hm hd
  apply descend_eight (K := K) (c := (c : K) + t) ((show IsIntegral ℤ (c : K) from c.property).add ht)
  have h := congrArg R.val hc
  simp only [map_sub, map_mul, map_pow, map_sum, map_ofNat, u, Subalgebra.val_apply] at h
  rw [h₁, he, mul_pow, show q^4 = (d : K)^2 by rw [← hq, ← pow_mul]] at h
  push_cast at h ⊢
  linear_combination h

end TruthMines.Results.MUBAngles
