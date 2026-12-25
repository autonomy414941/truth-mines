module

public import TruthMines.Results.OddFuglede.Rectangle

/-!
# An unused colour in the high digit packet
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

lemma Pair.tracks (h : Pair K (p * m) A B) (hp : p.Prime) (hr : r.Prime)
    (e : p * m = r * p^(n+1)) (ha : ¬Flat p A) (hb : ¬Flat r A)
    (hn : ¬Cycles p m B) : Tracks p r A := by
  intro i j hd
  by_contra he
  obtain ⟨u, v, hu, hv⟩ := mixed ha hb
  exact hn (h.forceCycles hp e (.inr hr) ⟨i, j, he, hd⟩ ⟨u, v, hu, coprime_int hr hv⟩)

lemma Pair.blank (h : Pair K (p * m) A B) (hp : p.Prime) (hr : r.Prime)
    (e : p * m = r * p^(n+1)) (ha : ¬Flat p A) (hb : ¬Flat r A)
    (hc : p.Coprime r) (ht : Tracks p r B) (j k : J) (u : ℤ)
    (hd : ¬(p : ℤ) ∣ B j - B k) (hd' : ¬(p : ℤ) ∣ B j + u*m - B k) :
    Meets (p*m) B (B j + u*m) := by
  have cop : IsCoprime ((p : ℤ)^(n+1)) (r : ℤ) := by
    rw [← Nat.cast_pow, Int.isCoprime_iff_gcd_eq_one]
    exact (hc.pow_left _).gcd_eq_one
  obtain ⟨a, b, hab⟩ := cop
  let v := a * (B k - B j)
  have he : (r : ℤ) ∣ B j + v * p^(n+1) - B k := by
    refine ⟨b * (B j - B k), ?_⟩
    dsimp [v]
    linear_combination (B k - B j) * hab
  have hm : r ∣ m := by
    apply hc.symm.dvd_of_dvd_mul_left
    rw [e]
    exact dvd_mul_right _ _
  have bad (w : ℤ) (hbad : ¬ (p : ℤ) ∣ B j + w*m - B k) :
      ¬ Meets (p*m) B (B j + v*p^(n+1) + w*m) := by
    rintro ⟨i, hi⟩
    push_cast at hi
    have hh := ht i k (by
      have hh := dvd_add (dvd_trans (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hm) _) hi)
        (dvd_add he (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hm) w))
      convert hh using 1
      ring)
    apply hbad
    have hv : (p : ℤ) ∣ v * p^(n+1) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hf := dvd_sub (dvd_sub hh (dvd_trans (dvd_mul_right (p : ℤ) m) hi)) hv
    convert hf using 1
    ring
  by_contra hn
  have H := h.rect hp hr e ha hb (B j) u v
  have e0 := bad 0 (by simpa using hd)
  rw [zero_mul, add_zero] at e0
  rw [mass_hit K h.flip.sep, mass_empty _ hn, mass_empty _ e0,
    mass_empty _ (bad u hd'), sub_zero, sub_zero] at H
  exact h.modulus H

lemma Pair.cycles_of_tracks (h : Pair K (p * (r * p^n)) A B) (hp : p.Prime) (hr : r.Prime)
    (ho : 2 < p) (hc : p.Coprime r)
    (ha : ¬Flat p A) (hb : ¬Flat r A) (hpB : ¬Flat p B) (ht : Tracks p r B) :
    Cycles p (r*p^n) B := by
  have e : p * (r * p^n) = r * p^(n+1) := by ring
  intro j u
  have hk : ∃ k, ¬(p : ℤ) ∣ B j - B k := by
    by_contra! hno
    apply hpB
    intro l k
    convert dvd_sub (hno k) (hno l) using 1
    ring_nf
  obtain ⟨k, hd⟩ := hk
  by_cases d : (p : ℤ) ∣ u * ↑(r*p^n)
  · have h' : (p : ℤ) ∣ B j + u * ↑(r*p^n) - B k → False := by
      intro hx
      apply hd
      convert dvd_sub hx d using 1
      ring
    exact h.blank hp hr e ha hb hc ht j k u hd h'
  by_cases d' : (p : ℤ) ∣ B j + u * ↑(r*p^n) - B k
  · have h' : ¬(p : ℤ) ∣ B j + -u * ↑(r*p^n) - B k := by
      intro h''
      have h2 : (p : ℤ) ∣ 2 * (u * ↑(r*p^n)) := by
        convert dvd_sub d' h'' using 1
        ring
      have hco : IsCoprime (p : ℤ) 2 := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) ho)).gcd_eq_one
      exact d (hco.dvd_of_dvd_mul_left h2)
    obtain ⟨l, hl⟩ := h.blank hp hr e ha hb hc ht j k (-u) hd h'
    have hrl : (r : ℤ) ∣ B l - B j := by
      have hv := dvd_trans (Int.natCast_dvd_natCast.mpr
        (dvd_mul_of_dvd_right (dvd_mul_right r (p^n)) p)) hl
      convert dvd_add hv (dvd_mul_of_dvd_right
        (Int.natCast_dvd_natCast.mpr (dvd_mul_right r (p^n))) (-u)) using 1
      ring
    have hpp := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right p (r*p^n))) hl
    exact (d (by convert dvd_sub hpp (ht l j hrl) using 1; ring)).elim
  exact h.blank hp hr e ha hb hc ht j k u hd d'

end TruthMines.Results.OddFuglede
