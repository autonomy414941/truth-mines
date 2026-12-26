module

public import TruthMines.Results.TwistDisks.Orthogonality

@[expose] public noncomputable section

namespace TruthMines.Results.CriticalTwists

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Primitive characters with prescribed 2-part of conductor

After restricting a polynomial to odd indices the effective denominator
is r for odd r and is half the conductor otherwise. Characters whose
2-part is exact already have total mass φ(r). We only have to account
for imprimitive characters at odd primes.
-/

open TwistDisks

def modulus (r : ℕ) := if 2 ∣ r then 2*r else r

theorem modulus_pos {r : ℕ} (hr : 0 < r) : 0 < modulus r := by
  unfold modulus
  split <;> omega

theorem modulus_bounds (r : ℕ) : r ≤ modulus r ∧ modulus r ≤ 2*r := by
  unfold modulus
  split <;> omega

theorem modulus_inj : Function.Injective modulus := by
  intro m n
  unfold modulus
  split_ifs <;> omega

def oddPrimes (r : ℕ) := r.primeFactors.erase 2

theorem mem_odd {r p : ℕ} (h : p ∈ oddPrimes r) :
    2 < p ∧ p.Prime ∧ p ∣ r ∧ Odd p := by
  obtain ⟨hn,hp⟩ := mem_erase.mp h
  obtain ⟨h₁,h₂,-⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨by have := h₁.two_le; omega,h₁,h₂,h₁.odd_of_ne_two hn⟩

private def basket (r : ℕ) :=
  (modulus r).divisors \ (if 2 ∣ r then r.divisors else ∅)

private theorem basket_sum (r : ℕ) :
    ∑ d ∈ basket r, (level d).card = r.totient := by
  unfold basket modulus
  split
  next h =>
    have hs : r.divisors ⊆ (2*r).divisors := by
      intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨dvd_mul_of_dvd_right hd.1 _,mul_ne_zero (by decide) hd.2⟩
    have he := sum_sdiff (f := fun d => (level d).card) hs
    rw [level_card_sum,level_card_sum,Nat.totient_mul_of_prime_of_dvd Nat.prime_two h] at he
    omega
  simp [level_card_sum]

private theorem in_basket {r : ℕ} (hr : 0 < r) : modulus r ∈ basket r := by
  refine mem_sdiff.mpr ⟨Nat.mem_divisors_self _ (modulus_pos hr).ne',?_⟩
  unfold modulus
  split
  · intro h
    have := Nat.le_of_dvd hr (Nat.mem_divisors.mp h).1
    omega
  simp

private theorem smaller {r d : ℕ} (hd : d ∈ (basket r).erase (modulus r)) :
    ∃ p ∈ oddPrimes r, d ∈ basket (r/p) := by
  obtain ⟨hne,hb⟩ := mem_erase.mp hd
  obtain ⟨hd,hnd⟩ := mem_sdiff.mp hb
  obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp hd
  have hr : r ≠ 0 := fun h => hq (by simp [h,modulus])
  have ht : modulus r / d ≠ 1 := fun h =>
    hne (by simpa [h] using Nat.mul_div_cancel' hd)
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd ht
  have hpd : p*d ∣ modulus r := by rw [mul_comm];exact (Nat.dvd_div_iff_mul_dvd hd).mp hdp
  have hp' : p ≠ 2 := by
    rintro rfl
    unfold modulus at hpd
    split at hpd
    next he =>
      rw [ite_eq_left he] at hnd
      exact hnd (Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hpd,hr⟩)
    next he => exact he (dvd_trans (dvd_mul_right _ _) hpd)
  have ho := hp.odd_of_ne_two hp'
  have hpr : p ∣ r := by
    have h := dvd_trans (dvd_mul_right p d) hpd
    unfold modulus at h
    split at h
    · exact (Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left h
    exact h
  have ht' : 2 ∣ r/p ↔ 2 ∣ r := by
    constructor
    · exact fun h => dvd_trans h (Nat.div_dvd_of_dvd hpr)
    intro h
    rw [← Nat.mul_div_cancel' hpr] at h
    exact (Nat.coprime_two_left.mpr ho).dvd_of_dvd_mul_left h
  refine ⟨p,mem_erase.mpr ⟨hp',Nat.mem_primeFactors.mpr ⟨hp,hpr,hr⟩⟩,mem_sdiff.mpr ⟨?_,?_⟩⟩
  · have hm : modulus (r/p) = modulus r / p := by
      unfold modulus
      simp only [ht']
      split
      · exact (Nat.mul_div_assoc _ hpr).symm
      rfl
    exact Nat.mem_divisors.mpr ⟨hm.symm ▸ Nat.dvd_div_of_mul_dvd hpd,
      (modulus_pos (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hpr) hp.pos)).ne'⟩
  simp only [ht']
  split
  next h =>
    rw [ite_eq_left h] at hnd
    exact fun h' => hnd (Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.mem_divisors.mp h').1 (Nat.div_dvd_of_dvd hpr),hr⟩)
  simp

theorem primitive_loss {r : ℕ} (hr : 0 < r) :
    r.totient ≤ (level (modulus r)).card + ∑ p ∈ oddPrimes r, (r/p).totient := by
  let D := (basket r).erase (modulus r)
  rw [← basket_sum r,← add_sum_erase _ (fun d => (level d).card) (in_basket hr)]
  apply Nat.add_le_add_left
  calc
    ∑ d ∈ D, (level d).card ≤ ∑ d ∈ D, ∑ p ∈ oddPrimes r,
        if d ∈ basket (r/p) then (level d).card else 0 := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨p,hp,hdp⟩ := smaller hd
      refine le_trans ?_ (single_le_sum (f := fun p =>
        if d ∈ basket (r/p) then (level d).card else 0) (fun _ _ => Nat.zero_le _) hp)
      simp [hdp]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [← sum_filter,← basket_sum]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => Nat.zero_le _)

theorem level_le (r : ℕ) : (level (modulus r)).card ≤ r.totient := by
  rcases eq_or_ne r 0 with rfl|hr
  · simp [modulus,level]
  rw [← basket_sum]
  exact single_le_sum (f := fun d => (level d).card) (fun _ _ => Nat.zero_le _)
    (in_basket (Nat.pos_of_ne_zero hr))

end TruthMines.Results.CriticalTwists
