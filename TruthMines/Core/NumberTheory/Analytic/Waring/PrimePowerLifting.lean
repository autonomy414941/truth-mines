module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Unit root lifting at sharp Waring moduli

The congruence for a prime-power exponent in the existing cyclic-units
library is used at the precise depth τ+1 for odd primes, τ+2 for the
prime two when τ>0, and depth one for a prime-to-k exponent.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

/-- The local starting depth for the exponent with p-adic valuation τ. -/
def waringLiftDepth (p τ : ℕ) : ℕ :=
  if τ = 0 then 1 else if p = 2 then τ + 2 else τ + 1

private theorem liftDepth_le {p τ h : ℕ} (hp : p.Prime)
    (hh : waringLiftDepth p τ ≤ h) :
    τ < h ∧ (τ = 0 ∨ (h-τ)+2 ≤ p*(h-τ)) := by
  unfold waringLiftDepth at hh
  by_cases ht : τ = 0
  · simp [ht] at hh
    exact ⟨by omega, Or.inl ht⟩
  · simp only [ht, ite_false] at hh
    by_cases hp2 : p = 2
    · subst p
      simp at hh
      omega
    · simp only [hp2, ite_false] at hh
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      refine ⟨by omega, Or.inr ?_⟩
      have hu : 1 ≤ h-τ := by omega
      calc
        h-τ+2 ≤ 3*(h-τ) := by omega
        _ ≤ p*(h-τ) := Nat.mul_le_mul_right _ hp3

private theorem one_add_pow_sq_zero {R : Type*} [CommSemiring R] {w : R}
    (hw : w*w = 0) (x : R) (m : ℕ) : (1+w*x)^m = 1+(m:R)*w*x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = (1 + ((m:R)+1)*w*x) + (m:R)*x*x*(w*w) := by ring
      _ = _ := by simp [hw]

private theorem perturbation_pow {p τ h m : ℕ} (hp : p.Prime)
    (hh : waringLiftDepth p τ ≤ h) (d : ℤ) :
    let Q := p^(h+1)
    (1 + (p : ZMod Q)^(h-τ)*(d : ZMod Q))^(p^τ*m) =
      1+(p : ZMod Q)^h*(m : ZMod Q)*(d : ZMod Q) := by
  dsimp
  let Q := p^(h+1)
  let : NeZero Q := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨hτ,hγ⟩ := liftDepth_le hp hh
  have hpQ : (p : ZMod Q)^(h+1) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self Q
  have hu : h-τ+τ = h := by omega
  have hfirst :
      (1+(p : ZMod Q)^(h-τ)*(d : ZMod Q))^(p^τ) =
        1+(p : ZMod Q)^h*(d : ZMod Q) := by
    rcases hγ with rfl | hγ
    · simp
    · obtain ⟨z,hz⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq
        (R := ZMod Q) (u := (p : ZMod Q)^(h-τ)) (v := (p : ZMod Q))
        hp (dvd_pow_self _ (by omega)) (by
          rw [← pow_succ', ← pow_succ, ← pow_mul]
          exact pow_dvd_pow _ (by rw [mul_comm]; omega))
        (d : ZMod Q) τ
      rw [hz, ← pow_add, add_comm τ, hu, mul_add, ← mul_assoc, ← pow_succ, hpQ, zero_mul, add_zero]
  have hw : (p : ZMod Q)^h * (p : ZMod Q)^h = 0 := by
    rw [← pow_add]
    have he : h+h=(h+1)+(h-1) := by omega
    rw [he, pow_add, hpQ, zero_mul]
  change (1+(p : ZMod Q)^(h-τ)*(d : ZMod Q))^(p^τ*m) =
    1+(p : ZMod Q)^h*(m : ZMod Q)*(d : ZMod Q)
  rw [pow_mul,hfirst,one_add_pow_sq_zero hw]
  ring

private theorem lift_unit_step {p τ m h : ℕ} (hp : p.Prime) (hm : ¬p ∣ m)
    (hh : waringLiftDepth p τ ≤ h) {x t : ℤ}
    (hx : ¬(p : ℤ) ∣ x) (hsol : x^(p^τ*m) ≡ t [ZMOD (p : ℤ)^h]) :
    ∃ y : ℤ, ¬(p : ℤ) ∣ y ∧ y^(p^τ*m) ≡ t [ZMOD (p : ℤ)^(h+1)] := by
  let k := p^τ*m
  have hτ := (liftDepth_le hp hh).1
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,hD⟩ := hsol.dvd
  have hX : (x : ZMod p) ≠ 0 := fun h ↦ hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h)
  have hM : (m : ZMod p) ≠ 0 := fun h ↦ hm ((ZMod.natCast_eq_zero_iff m p).mp h)
  let c : ZMod p := (m : ZMod p) * (x : ZMod p)^k
  have hc : c ≠ 0 := mul_ne_zero hM (pow_ne_zero _ hX)
  let d : ℤ := ((D : ZMod p) / c).val
  have hd : (d : ZMod p) = (D : ZMod p)/c := by
    dsimp [d]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hlin : (((m : ℤ)*x^k*d : ℤ) : ZMod p) = (D : ZMod p) := by
    push_cast
    rw [hd]
    change c*((D : ZMod p)/c) = _
    field_simp
  obtain ⟨a,ha⟩ := ((ZMod.intCast_eq_intCast_iff _ _ p).mp hlin).dvd
  let y : ℤ := x*(1+(p : ℤ)^(h-τ)*d)
  refine ⟨y, ?_, ?_⟩
  · intro hdiv
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hdiv
    dsimp [y] at hzero
    push_cast at hzero
    have hpow : (p : ZMod p)^(h-τ) = 0 := by
      rw [ZMod.natCast_self, zero_pow (by omega)]
    rw [hpow] at hzero
    simp at hzero
    exact hX hzero
  · have hpert : y^k ≡ x^k + (p : ℤ)^h*((m : ℤ)*x^k*d) [ZMOD (p : ℤ)^(h+1)] := by
      rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
      dsimp [y,k]
      push_cast
      rw [mul_pow, perturbation_pow hp hh]
      ring
    have hadd : x^k+(p : ℤ)^h*((m : ℤ)*x^k*d) ≡ t [ZMOD (p : ℤ)^(h+1)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨a,?_⟩
      rw [pow_succ]
      change t - x^k = (p : ℤ)^h*D at hD
      linear_combination hD + (p : ℤ)^h*ha
    exact hpert.trans hadd

/-- A unit solution at the sharp initial modulus lifts to every higher
prime-power modulus, for all primes and every exponent. -/
theorem waring_unit_root_lifting {p τ m h : ℕ} (hp : p.Prime) (hm : ¬p ∣ m)
    (hh : waringLiftDepth p τ ≤ h) {x t : ℤ}
    (hx : ¬(p : ℤ) ∣ x)
    (hsol : x^(p^τ*m) ≡ t [ZMOD (p : ℤ)^(waringLiftDepth p τ)]) :
    ∃ y : ℤ, ¬(p : ℤ) ∣ y ∧ y^(p^τ*m) ≡ t [ZMOD (p : ℤ)^h] := by
  induction h, hh using Nat.le_induction with
  | base => exact ⟨x,hx,hsol⟩
  | succ h hh ih =>
    obtain ⟨y,hy,hs⟩ := ih
    exact lift_unit_step hp hm hh hy hs

end TruthMines.Core.NumberTheory.Analytic
