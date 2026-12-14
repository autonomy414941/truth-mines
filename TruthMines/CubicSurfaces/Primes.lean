import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finite.Basic

/-! # Fresh primes for the successive restrictions -/

open Finset Filter Real
open scoped Classical
noncomputable section
namespace CubicSurfaces

lemma large_divisors {X k : ℕ} (hX : 1 < X) {z : ℤ} (hz : z ≠ 0)
    (hb : z.natAbs ≤ X^k) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ X ≤ p ∧ (p : ℤ) ∣ z) : #s ≤ k := by
  have hn := Int.natAbs_ne_zero.mpr hz
  have hs' : s ⊆ z.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hl,_,hd⟩ := hs p hp
    exact hl.mem_primeFactors (Int.natCast_dvd.mp hd) hn
  apply (Nat.pow_le_pow_iff_right hX).mp
  calc
    _ = ∏ _ ∈ s, X := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun p hp => (hs p hp).2.1)
    _ ≤ z.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((prod_dvd_prod_of_subset _ _ (fun p => p) hs').trans (Nat.prod_primeFactors_dvd _))
    _ ≤ _ := hb

lemma prime_supply (l : ℕ) :
    ∀ᶠ X : ℕ in atTop, 4*X^l ≤ (X^(l+1)).primeCounting := by
  have ho := (isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (show 0 < log 2 / (6*((l:ℝ)+1)) by have := log_pos (by norm_num : (1:ℝ) < 2); positivity)
  filter_upwards [ho,eventually_ge_atTop 2] with X hc hX
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx' : 1 < (X:ℝ) := by linarith
  simp only [Function.comp_apply, id_eq,Real.norm_eq_abs, abs_of_pos (log_pos hx'),
    abs_of_pos (show (0:ℝ) < X by linarith)] at hc
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hc
  have hn : 2 ≤ (X:ℝ)^(l+1) := hx.trans (le_self_pow₀ hx'.le (Nat.succ_ne_zero _))
  have hl : log ((X:ℝ)^(l+1)+1) ≤ 2*log ((X:ℝ)^(l+1)) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← log_pow]
    exact log_le_log (by positivity) (by nlinarith only [hn])
  have he : 4*(X:ℝ)^l ≤ ((X:ℝ)^(l+1)*log 2 - log ((X:ℝ)^(l+1)+1)) /
      log ((X:ℝ)^(l+1)) := by
    rw [le_div_iff₀ (log_pos (by linarith))]
    have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ (X:ℝ)^l by positivity)
    have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := l) hx'.le)
      (show 0 ≤ log ((X:ℝ)^(l+1)) by exact log_nonneg (by linarith))
    rw [log_pow] at hl h2 ⊢
    push_cast at hl h2 ⊢
    rw [pow_succ] at hl ⊢
    linarith only [h1,h2,hl]
  have hp := Chebyshev.pi_ge (X^(l+1))
  rw [Nat.cast_pow] at hp
  exact_mod_cast he.trans hp

lemma fresh_primes {X l : ℕ} (hh : 4*X^l ≤ (X^(l+1)).primeCounting)
    (s : Finset ℕ) (hs : #s ≤ X^l) :
    ∃ t : Finset ℕ, #t = X^l ∧ ∀ p ∈ t, p.Prime ∧ X^l < p ∧ p ≤ X^(l+1) ∧ p ∉ s := by
  let r := (X^(l+1)).primesLE
  let v := range (X^l+1) ∪ s
  have hr : 4*X^l ≤ #r := by rwa [show #r = _ from Nat.primesLE_card_eq_primeCounting _]
  have hv : #v ≤ X^l+1 + X^l := (card_union_le _ _).trans (by rw [card_range]; omega)
  have hc : X^l ≤ #(r \ v) := by
    have := card_le_card_sdiff_add_card (s:=r) (t:=v)
    omega
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq hc
  refine ⟨t,he,fun p hp => ?_⟩
  have e := ht hp
  simp only [r,v,Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_union,mem_range,not_or,not_lt] at e
  exact ⟨e.1.2,e.2.1,e.1.1,e.2.2⟩

end CubicSurfaces
