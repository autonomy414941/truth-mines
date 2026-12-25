module

public import TruthMines.Results.ModularSwitch.Scale
public import TruthMines.Results.ModularSwitch.Shift
public import TruthMines.Results.ModularSwitch.Functional
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Arbitrary accepting sets with a prime-power bottom and two primes at the top
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

/-- A finite exponential lower bound for every nonconstant weight test
modulo q. Here p and r are distinct primes, both coprime to q. The top
modulus is p^a r^b and the bottom modulus is p^c. -/
theorem modular_switch_proof {p r a b c n N s q : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (hq : 2 ≤ q) (hcop : Nat.Coprime q (p*r))
    (hn : copies (p^a) (p^c) * (N+q) ≤ n)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) :
    (p^c)^N ≤ (1+s*p^c)^((r^b-1) * tests (p^a) (p^c)) * (p^c-1)^N := by
  have hp := (Fact.out : Nat.Prime p)
  have hr := (Fact.out : Nat.Prime r)
  have h₁ := (Nat.coprime_primes hp hr).mpr hpr
  obtain ⟨h₂, h₃⟩ := Nat.coprime_mul_iff_right.mp hcop
  let K := AlgebraicClosure (ZMod r)
  have hm : ((p^c:ℕ) : K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K r _).mp
      (hr.coprime_iff_not_dvd.mp (h₁.symm.pow_right c))
  have hk : (q:K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K r _).mp (hr.coprime_iff_not_dvd.mp h₃.symm)
  have : NeZero q := ⟨by omega⟩
  have : NeZero ((p^c:ℕ) : K) := ⟨hm⟩
  have : NeZero (q:K) := ⟨hk⟩
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p^c)
  obtain ⟨ξ, hx⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K q
  obtain ⟨e⟩ := exists_layout hn
  obtain ⟨S, hS, hs⟩ := shifted_list hz hm ((h₁.pow_left a).pow_right b) rfl e h
  have hJ : Nat.Coprime (p^a * p^c) q :=
    Nat.coprime_mul_iff_left.mpr ⟨h₂.symm.pow_left a, h₂.symm.pow_left c⟩
  obtain ⟨η, he, hne, hf⟩ := extract hx hk (profile_varies hJ hR) hs
  exact (frequency_lower hz (h₂.symm.pow_left c) he hne hf).trans
    (Nat.mul_le_mul_right _ hS)

/-- For fixed moduli the needed length for s ≥ 2^k is linear in k. -/
theorem size_exponential_proof {p r a b c n k s q : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (hb : 0 < b) (hc : 0 < c)
    (hq : 2 ≤ q) (hcop : Nat.Coprime q (p*r))
    (hn : copies (p^a) (p^c) *
      ((p^c-1)*((k+p^c)*((r^b-1)*tests (p^a) (p^c))) + q) ≤ n)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) : 2^k ≤ s := by
  have hm : 2 ≤ p^c := (Fact.out : Nat.Prime p).two_le.trans (Nat.le_self_pow hc.ne' p)
  have hr : 2 ≤ r^b := (Fact.out : Nat.Prime r).two_le.trans (Nat.le_self_pow hb.ne' r)
  have hB : 0 < (r^b-1)*tests (p^a) (p^c) :=
    Nat.mul_pos (by omega) (Nat.choose_pos (Nat.le_add_right _ _))
  have he := exponential (k := k+p^c) hm hB (modular_switch_proof hpr hq hcop hn C A R hR h)
  rw [pow_add] at he
  have hlt : 2^k * p^c < 2^k * 2^(p^c) := Nat.mul_lt_mul_of_pos_left
    Nat.lt_two_pow_self (Nat.two_pow_pos _)
  exact Nat.le_of_mul_le_mul_right (by omega : 2^k * p^c ≤ s * p^c) (by omega)

/-- The modulus-six case includes the six cyclic intervals. -/
theorem six_over_three_proof {n N s q : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime q 6)
    (hn : 13*(N+q) ≤ n) (C : Bank n s 3) (A : ZMod 6 → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) :
    3^N ≤ (1+s*3)^715 * 2^N := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have ht : tests 3 3 = 715 := by decide
  rw [← ht]
  exact modular_switch_proof (p := 3) (r := 2) (a := 1) (b := 1) (c := 1) (N := N)
    (by decide) hq hcop hn C A R hR h

/-- An explicit specialization with no asymptotic notation. -/
theorem six_exponential_proof {n k s q : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime q 6)
    (hn : 18590*(k+2) + 13*q ≤ n) (C : Bank n s 3)
    (A : ZMod 6 → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) : 2^k ≤ s := by
  have hh := six_over_three_proof (N := 2*((k+2)*715)) hq hcop (by omega) C A R hR h
  have he := exponential (m := 3) (B := 715) (k := k+2) (by decide) (by decide) hh
  rw [pow_add] at he
  omega

end TruthMines.Results.ModularSwitch
