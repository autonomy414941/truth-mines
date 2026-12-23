import CasselsAuxiliaryFrobeniusOrderScratch
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section

namespace CasselsUnramifiedSimultaneousModulusScratch

open scoped BigOperators

/-- A prime-power cyclotomic factor at the integral base q. We use
an exponent at least the second prime power, including for ℓ = 2. -/
def splitter (q ℓ n : ℕ) : ℕ := ∑ i ∈ Finset.range ℓ, (q^(ℓ^(n+1)))^i

private theorem one_add_pow_sq_zero {R : Type} [CommRing R]
    (u : R) (hu : u*u = 0) (n : ℕ) : (1+u)^n = 1+(n:R)*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (n:R) * hu

private theorem splitter_gt_prime (q ℓ n : ℕ) (hq : 1 < q) (hp : ℓ.Prime) :
    ℓ < splitter q ℓ n := by
  let A := q^(ℓ^(n+1))
  have hA : 1 < A := one_lt_pow₀ hq (pow_ne_zero _ hp.ne_zero)
  have hs : (∑ i ∈ Finset.range ℓ, (1:ℕ)) < ∑ i ∈ Finset.range ℓ, A^i :=
    Finset.sum_lt_sum (fun i _ => one_le_pow₀ hA.le) ⟨1,Finset.mem_range.2 hp.one_lt,by simpa⟩
  simpa [splitter,A] using hs

/-- The auxiliary prime ℓ never accounts for the entire cyclotomic
factor: its square does not divide it. This treats ℓ = 2 as well. -/
private theorem prime_sq_not_dvd_splitter (q ℓ n : ℕ) (hq : 1 < q) (hp : ℓ.Prime) :
    ¬ ℓ^2 ∣ splitter q ℓ n := by
  intro hd₂
  letI : Fact ℓ.Prime := ⟨hp⟩
  have hd : ℓ ∣ splitter q ℓ n := dvd_trans (dvd_pow_self _ (by decide)) hd₂
  let B := q^(ℓ^n)
  let A := B^ℓ
  have hA : A = q^(ℓ^(n+1)) := by dsimp [A,B]; rw [pow_succ ℓ n,pow_mul]
  have hA₀ : (A : ZMod ℓ) = 1 := by
    have hz : ∑ i ∈ Finset.range ℓ, (A : ZMod ℓ)^i = 0 := by
      have h : (splitter q ℓ n : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hd
      simpa only [splitter,Nat.cast_sum,Nat.cast_pow,hA] using h
    have ht := geom_sum_mul (A : ZMod ℓ) ℓ
    rw [hz,zero_mul,ZMod.pow_card] at ht
    exact sub_eq_zero.mp ht.symm
  have hB₀ : (B : ZMod ℓ) = 1 := by simpa only [A,Nat.cast_pow,ZMod.pow_card] using hA₀
  have hB : 1 ≤ B := (one_lt_pow₀ hq (pow_ne_zero _ hp.ne_zero)).le
  have hm : B ≡ 1 [MOD ℓ] := (ZMod.natCast_eq_natCast_iff B 1 ℓ).1 (by simpa using hB₀)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hB).1 hm.symm
  have he : B = 1+ℓ*k := by omega
  let Z := ZMod (ℓ^2)
  have hpz : (ℓ : Z) * (ℓ : Z) = 0 := by
    change (ℓ : ZMod (ℓ^2)) * (ℓ : ZMod (ℓ^2)) = 0
    rw [← pow_two,← Nat.cast_pow,ZMod.natCast_self]
  let u : Z := (ℓ:Z)*(k:Z)
  have hu : u*u = 0 := by
    calc
      _ = ((ℓ:Z)*(ℓ:Z))*((k:Z)*(k:Z)) := by dsimp [u]; ring
      _ = _ := by rw [hpz,zero_mul]
  have hu' : (ℓ:Z)*u = 0 := by change (ℓ:Z)*((ℓ:Z)*(k:Z)) = _; rw [← mul_assoc,hpz,zero_mul]
  have hAz : (A : Z) = 1 := by
    rw [show (A : Z) = (B : Z)^ℓ by simp only [A,Nat.cast_pow]]
    have hBz : (B : Z) = 1+u := by rw [he,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    rw [hBz,one_add_pow_sq_zero u hu,hu',add_zero]
  have hsz : (splitter q ℓ n : Z) = (ℓ:Z) := by
    have hzsum : (splitter q ℓ n : Z) = ∑ i ∈ Finset.range ℓ, (A : Z)^i := by
      change (splitter q ℓ n : ZMod (ℓ^2)) = ∑ i ∈ Finset.range ℓ, (A : ZMod (ℓ^2))^i
      simp only [splitter,Nat.cast_sum,Nat.cast_pow,hA]
    rw [hzsum]
    simp only [hAz,one_pow,Finset.sum_const,Finset.card_range,nsmul_one]
  have hz : (splitter q ℓ n : Z) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hd₂
  have hpd : ℓ^2 ∣ ℓ := (ZMod.natCast_eq_zero_iff ..).1 (hsz.symm.trans hz)
  exact (not_le.mpr (by simpa only [pow_one] using (Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide))))
    (Nat.le_of_dvd hp.pos hpd)

private theorem exists_other_prime (q ℓ n : ℕ) (hq : 1 < q) (hℓ : ℓ.Prime) :
    ∃ r, r.Prime ∧ r ≠ ℓ ∧ r ∣ splitter q ℓ n := by
  let s := splitter q ℓ n
  have hs : ℓ < s := splitter_gt_prime q ℓ n hq hℓ
  by_cases hd : ℓ ∣ s
  · obtain ⟨d,he⟩ := hd
    have hd' : d ≠ 1 := by intro h; rw [h,mul_one] at he; exact hs.ne he.symm
    obtain ⟨r,hr,dvd⟩ := Nat.exists_prime_and_dvd hd'
    refine ⟨r,hr,?_,?_⟩
    · intro h; subst r
      apply prime_sq_not_dvd_splitter q ℓ n hq hℓ
      change ℓ^2 ∣ s
      rw [he,pow_two]
      exact Nat.mul_dvd_mul_left ℓ dvd
    · change r ∣ s
      rw [he]
      exact dvd_trans dvd (dvd_mul_left d ℓ)
  · obtain ⟨r,hr,dvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (hℓ.one_lt.trans hs))
    exact ⟨r,hr,fun he => hd (he ▸ dvd),dvd⟩

/-- A prime conductor outside any prescribed bounded support where
the residue cardinality has exact prescribed high prime-power order.
No assertion on distribution of primes or unproved cyclotomic
primitive divisor theorem is needed. -/
theorem exists_prime_modulus_with_prime_power_order (q ℓ n B : ℕ)
    (hq : 1 < q) (hℓ : ℓ.Prime) (hB : B < ℓ^(n+2)) :
    ∃ r : ℕ, r.Prime ∧ B < r ∧
      ∃ u : (ZMod r)ˣ, (u : ZMod r) = q ∧ orderOf u = ℓ^(n+2) := by
  obtain ⟨r,hr,hrℓ,hd⟩ := exists_other_prime q ℓ n hq hℓ
  letI : Fact r.Prime := ⟨hr⟩
  let x : ZMod r := q
  let A := x^(ℓ^(n+1))
  have hs : ∑ i ∈ Finset.range ℓ, A^i = 0 := by
    have h : (splitter q ℓ n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hd
    simpa only [splitter,A,x,Nat.cast_sum,Nat.cast_pow] using h
  have hA : A ≠ 1 := by
    intro e
    have hz : (ℓ : ZMod r) = 0 := by simpa [e] using hs
    have hh : r ∣ ℓ := (ZMod.natCast_eq_zero_iff ..).1 hz
    exact ((Nat.dvd_prime hℓ).1 hh).elim hr.ne_one hrℓ
  have hpow : x^(ℓ^(n+2)) = 1 := by
    have hh := geom_sum_mul A ℓ
    rw [hs,zero_mul] at hh
    have h₁ : A^ℓ = 1 := sub_eq_zero.mp hh.symm
    rw [show n+2 = (n+1)+1 by omega,pow_succ ℓ (n+1),pow_mul]
    exact h₁
  have hx : x ≠ 0 := by
    intro e
    rw [e,zero_pow (pow_ne_zero _ hℓ.ne_zero)] at hpow
    exact zero_ne_one hpow
  let u := Units.mk0 x hx
  have hu : u^(ℓ^(n+2)) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact hpow
  have hOrd : orderOf u = ℓ^(n+2) := by
    obtain ⟨a,ha,ho⟩ := (Nat.dvd_prime_pow hℓ).1 (orderOf_dvd_of_pow_eq_one hu)
    rw [ho]
    congr 1
    by_contra he
    have hlt : a ≤ n+1 := by omega
    have hDiv : orderOf u ∣ ℓ^(n+1) := ho.symm ▸ pow_dvd_pow ℓ hlt
    have hOne : u^(ℓ^(n+1)) = 1 := (orderOf_dvd_iff_pow_eq_one).mp hDiv
    apply hA
    exact congrArg Units.val hOne
  have hCard : ℓ^(n+2) ≤ r := by
    have hdvd : orderOf u ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
    have huCard := Nat.le_of_dvd Fintype.card_pos hdvd
    have hc := Fintype.card_le_of_injective (show (ZMod r)ˣ → ZMod r from Units.val) Units.val_injective
    rw [ZMod.card] at hc
    exact hOrd ▸ huCard.trans hc
  exact ⟨r,hr,hB.trans_le hCard,u,rfl,hOrd⟩

#print axioms exists_prime_modulus_with_prime_power_order

end CasselsUnramifiedSimultaneousModulusScratch
