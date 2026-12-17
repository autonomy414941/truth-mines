module

public import TruthMines.OddFuglede.Converse

/-!
# Large-prime extensions for odd spectral cardinalities
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function

variable {N R S p q r a n : ℕ}

/-- The odd part alone controls the prime comparison, even if the power
of two in the order is arbitrarily large. -/
theorem odd_extension_iff (hp : p.Prime) (ho : 2 < p)
    (hR : Odd R) (hlt : R < p) (a n : ℕ) :
    Shared 2 (2^a * (p^n*R)) ↔ Shared 2 (2^a * R) := by
  have hr : R ≠ 0 := by rintro rfl; simp at hR
  have : NeZero R := ⟨hr⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro h
    rw [show 2^a * (p^n*R) = p^n * (2^a*R) by ring] at h
    exact h.divisor
  exact fun h => h.adjoin Nat.prime_two hp ho (Nat.coprime_two_left.mpr
    (hp.odd_of_ne_two ho.ne')) (Nat.coprime_two_left.mpr hR) (Nat.pos_of_ne_zero hr) hlt n

/-- Starting at R, adjoin any finite sequence of odd prime powers, each
prime larger than the preceding odd order. -/
inductive Extensions (R : ℕ) : ℕ → Prop where
  | start : Extensions R R
  | adjoin {S p : ℕ} (e : Extensions R S) (hp : p.Prime) (ho : 2 < p) (hlt : S < p)
      (n : ℕ) : Extensions R (p^n*S)

lemma Extensions.odd (hR : Odd R) (e : Extensions R S) : Odd S := by
  induction e with
  | start => exact hR
  | adjoin _ hp ho _ n ih => exact ((hp.odd_of_ne_two ho.ne').pow).mul ih

theorem Extensions.iff_shared (hR : Odd R) (e : Extensions R S) (a : ℕ) :
    Shared 2 (2^a*S) ↔ Shared 2 (2^a*R) := by
  induction e with
  | start => rfl
  | adjoin he hp ho hlt n ih => exact (odd_extension_iff hp ho (he.odd hR) hlt a n).trans ih

lemma Tiles.dvd [NeZero N] {A D : Finset (ZMod N)} (h : Tiles A D) : A.card ∣ N := by
  have he := (bijective_iff_existsUnique (fun z : A × D => z.1.val + z.2.val)).mpr h
  have hh := Fintype.card_congr (Equiv.ofBijective _ he)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, ZMod.card] at hh
  exact ⟨D.card, hh.symm⟩

/-- Unconditional cyclic spectral-to-tiling families with an unbounded
number of repeated primes and no comparison with the power of two.
The same complement works for every partner of a fixed spectrum. -/
theorem odd_spectral_to_tile (hq : q.Prime) (hr : r.Prime) (hqo : 2 < q)
    (hro : 2 < r) (hne : q ≠ r) (e : Extensions (r*q^n) S)
    (T : Finset (ZMod (2^a*S))) :
    ∃ D : Finset (ZMod (2^a*S)), ∀ A, IsSpectralPair A T → Odd A.card →
      Tiles A D ∧ A.card ∣ S := by
  have hd : Odd (r*q^n) := (hr.odd_of_ne_two hro.ne').mul (hq.odd_of_ne_two hqo.ne').pow
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero S := ⟨by have hh := e.odd hd; rintro rfl; simp at hh⟩
  have h : Shared 2 (2^a*S) := (e.iff_shared hd _).mpr (Common.shared
    (Common.base Nat.prime_two hq hr hqo ((Nat.coprime_primes hq hr).mpr hne)
      (Nat.coprime_two_left.mpr hd)))
  obtain ⟨D, hD⟩ := h T
  refine ⟨D, ?_⟩
  intro A hA hk
  have hc := Nat.coprime_two_left.mpr hk
  have ht := hD A hA (Nat.prime_two.coprime_iff_not_dvd.mp hc)
  exact ⟨ht, (hc.symm.pow_right a).dvd_of_dvd_mul_left ht.dvd⟩

end TruthMines.OddFuglede
