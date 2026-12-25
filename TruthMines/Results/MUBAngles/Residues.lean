module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

open Nat

private def modulus (p : ℕ) := if p = 2 then 8 else p
private def residue (a r p : ℕ) :=
  if p = 2 then r-1 else if p ∣ a+1 then 2 else 1

private theorem moduli_coprime {p t : ℕ} (hp : p.Prime) (ht : t.Prime) (hne : p ≠ t) :
    (modulus p).Coprime (modulus t) := by
  have hc := (coprime_primes hp ht).mpr hne
  unfold modulus
  split <;> split
  · grind
  · subst p
    exact hc.pow_left 3
  · subst t
    exact hc.pow_right 3
  · exact hc

private theorem odd_avoidance {p k a r : ℕ} (hp : p.Prime) (ht : p ≠ 2)
    (ha : a ≡ 1 [MOD 24]) (hk : k ≡ residue a r p [MOD modulus p]) :
    ¬p ∣ k ∧ ¬p ∣ k+1 ∧ ¬p ∣ a*k+1 := by
  have hp2 := hp.two_le
  simp only [modulus, residue, ite_eq_right ht] at hk
  rw [hk.dvd_iff (dvd_refl _), (hk.add_right 1).dvd_iff (dvd_refl _),
    ((hk.mul_left a).add_right 1).dvd_iff (dvd_refl _)]
  split
  next h =>
    have hp3 : p ≠ 3 := by
      intro he
      subst p
      unfold ModEq at ha
      omega
    refine ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega), fun h' => ?_⟩
    have hc : p ∣ (a*2+1)+1 := by
      rw [show a*2+1+1 = (a+1)*2 by omega]
      exact dvd_mul_of_dvd_left h _
    have := (Nat.dvd_add_iff_right h').mpr hc
    exact hp.not_dvd_one this
  next h =>
    rw [mul_one]
    exact ⟨hp.not_dvd_one, Nat.not_dvd_of_pos_of_lt (by decide) (by omega), h⟩

private theorem ratio_inverse {k N r : ℕ} [NeZero N] (hr : r = 2 ∨ r = 4)
    (hk : k ≡ r-1 [MOD 8]) (h : ∀ p ∈ N.primeFactors, p ≠ 2 → ¬p ∣ k+1) :
    ∃ v, Nat.Coprime v N ∧ (k+1)*v ≡ r [MOD N] := by
  let l := (k+1)/r
  have he : k+1 = r*l ∧ ¬2 ∣ l := by
    unfold ModEq at hk
    unfold l
    rcases hr with rfl|rfl <;> omega
  have hc : l.Coprime N := by
    apply Nat.coprime_of_dvd
    intro p hp hpl hpn
    apply h p (mem_primeFactors.mpr ⟨hp, hpn, NeZero.ne _⟩) (by rintro rfl; exact he.2 hpl)
    rw [he.1]
    exact dvd_mul_of_dvd_right hpl _
  let u := (ZMod.unitOfCoprime l hc)⁻¹
  refine ⟨(u : ZMod N).val, ZMod.val_coe_unit_coprime u, ?_⟩
  rw [he.1, mul_assoc]
  have h1 : l * (u : ZMod N).val ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
    exact Units.mul_inv (ZMod.unitOfCoprime l hc)
  simpa only [mul_one] using h1.mul_left r


/-- Both k and ak can serve as ratios between the two summands of r modulo N.
At the odd primes we avoid 0, −1 and −1/a. At 2 we prescribe the exact valuation
of k+1, allowing inversion after removing the factor r. -/
theorem two_ratios {N r a : ℕ} [NeZero N] (hN : 24 ∣ N)
    (hr : r = 2 ∨ r = 4) (ha : a ≡ 1 [MOD 24]) :
    ∃ k v w : ℕ, k.Coprime N ∧ v.Coprime N ∧ w.Coprime N ∧
      (k+1)*v ≡ r [MOD N] ∧ (a*k+1)*w ≡ r [MOD N] ∧ k ≡ r-1 [MOD 8] := by
  obtain ⟨k, hk⟩ := chineseRemainderOfFinset (residue a r) modulus N.primeFactors
    (by
      intro p hp
      have := (prime_of_mem_primeFactors hp).ne_zero
      unfold modulus
      split <;> simp_all)
    (by
      intro p hp t ht hne
      exact moduli_coprime (prime_of_mem_primeFactors hp) (prime_of_mem_primeFactors ht) hne)
  have he : k ≡ r-1 [MOD 8] := by
    simpa [modulus, residue] using hk 2 (mem_primeFactors.mpr
      ⟨prime_two, dvd_trans (by decide : 2 ∣ 24) hN, NeZero.ne _⟩)
  have he' : a*k ≡ r-1 [MOD 8] :=
    ((ha.of_dvd (by decide : 8 ∣ 24)).mul_right _).trans (by rwa [one_mul])
  have ho : ∀ p ∈ N.primeFactors, p ≠ 2 → ¬p ∣ k ∧ ¬p ∣ k+1 ∧ ¬p ∣ a*k+1 :=
    fun p hp ht => odd_avoidance (prime_of_mem_primeFactors hp) ht ha (hk p hp)
  obtain ⟨v, hv, hv'⟩ := ratio_inverse hr he (N := N) (fun p hp ht => (ho p hp ht).2.1)
  obtain ⟨w, hw, hw'⟩ := ratio_inverse hr he' (N := N) (fun p hp ht => (ho p hp ht).2.2)
  refine ⟨k, v, w, ?_, hv, hw, hv', hw', he⟩
  apply Nat.coprime_of_dvd
  intro p hp hpk hpn
  apply (ho p (mem_primeFactors.mpr ⟨hp, hpn, NeZero.ne _⟩) ?_).1 hpk
  rintro rfl
  unfold ModEq at he
  rcases hr with rfl|rfl <;> omega

end TruthMines.Results.MUBAngles
