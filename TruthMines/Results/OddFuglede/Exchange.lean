module

public import TruthMines.Results.OddFuglede.Shift

/-!
# Restriction to one low row class by exchanging equal labels
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

lemma raise_shift (hp : p.Prime) (hm : m ≠ 0) (hc : p.Coprime R)
    {t : ℕ} (ht : ¬ p ∣ t) :
    ¬ ((p*m : ℕ) : ℤ) ∣ ((m*R : ℕ) : ℤ) * (t : ℤ) := by
  intro hd
  rw [← Nat.cast_mul, Int.natCast_dvd_natCast, mul_comm p m, mul_assoc] at hd
  have he := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hm) hd
  exact ht ((hp.dvd_mul.mp he).resolve_left (hp.coprime_iff_not_dvd.mp hc))

lemma Pair.low_size (h : Pair K (p*m*R) A B) (hp : p.Prime) (hm : m = p^n)
    (hc : p.Coprime R) (hz : IsPrimitiveRoot z (p*m*R)) {j k : J}
    (hd : ¬ ((p*m : ℕ) : ℤ) ∣ B j - B k) (hs : ((m*R : ℕ) : ℤ) ∣ B j - B k)
    (u : ZMod p) : (Fintype.card (Class p A u) : K) ≠ 0 := by
  have hw : IsPrimitiveRoot (z^(m*R)) p := hz.pow h.pos (by ring)
  have hn := h.modulus
  rw [Nat.cast_mul, Nat.cast_mul] at hn
  have hpn := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have ht (t : ℕ) (ht : ¬p ∣ t) : ∑ i, (1 : K) * (z^(m*R)) ^ ((t : ℤ)*A i) = 0 := by
    have hm' := right_ne_zero_of_mul (left_ne_zero_of_mul h.pos.ne')
    have he := h.flip.shift hp hm hz hd (raise_shift hp hm' hc ht)
      (dvd_sub (dvd_mul_right _ (t : ℤ)) hs)
    simp only [one_mul, ← zpow_natCast z (m*R), ← zpow_mul, ← mul_assoc]
    exact he
  have he (v : ZMod p) : (Fintype.card (Class p A v) : K) =
      (Fintype.card (Class p A u) : K) := by
    have hw' : IsPrimitiveRoot (z^(m*R)) (p*1) := by simpa
    have hh : ∀ x y : ZMod (p*1), partSum (p*1) A x (fun _ => (1 : K)) =
        partSum (p*1) A y (fun _ => (1 : K)) := fun x y =>
      weighted_equal hw' (by simpa) A _ ht (by simp [siblings])
    rw [mul_one] at hh
    simpa only [partSum_sub, sum_const, card_univ, nsmul_eq_mul, mul_one] using
      hh v u
  intro h0
  apply h.flip.size
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => (A i : ZMod p))),
    Fintype.card_sigma, Nat.cast_sum]
  exact sum_eq_zero fun v _ => (he v).trans h0

def Repeats (R : ℕ) (B : J → ℤ) (f : ZMod m → ZMod p) : Prop :=
  ∀ j : Pick B f, ∃ l, ¬ ((p*m : ℕ) : ℤ) ∣ B l - takeLabel B f j ∧
    ((m*R : ℕ) : ℤ) ∣ B l - takeLabel B f j

lemma Pair.low_ortho (h : Pair K (p*m*R) A B) (hp : p.Prime) (hm : m = p^n)
    (hc : p.Coprime R) {f : ZMod m → ZMod p} (hr : Repeats R B f)
    (u : ZMod p) :
    Ortho K (p*m*R) (takeLabel B f) (fun i : Class p A u => A i.val) := by
  intro z hz j k ne
  let d := takeLabel B f j - takeLabel B f k
  have ht := h.flip.rows z hz j.2.val k.2.val (fun he => ne (take_inj B f he))
  have hw : IsPrimitiveRoot (z^(m*R)) p := hz.pow h.pos (by ring)
  have hn := h.modulus
  rw [Nat.cast_mul, Nat.cast_mul] at hn
  have hpn := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  apply weighted_zero hw hpn A (fun i => z ^ (d * A i)) u
  intro t
  by_cases hv : p ∣ t
  · have hh := (hw.pow_eq_one_iff_dvd t).mpr hv
    simp only [zpow_mul, zpow_natCast, hh, one_zpow, mul_one]
    simpa only [zpow_mul, d, takeLabel] using ht
  simp only [← zpow_natCast z (m*R), ← zpow_mul, ← zpow_add₀ (hz.ne_zero h.pos.ne')]
  have he (i : I) : d * A i + ((m*R : ℕ) : ℤ) * ((t : ℤ) * A i) =
      (d + ((m*R : ℕ) : ℤ)*t)*A i := by ring
  simp only [he]
  by_cases es : j.1 = k.1
  · have hd : ((p*m : ℕ) : ℤ) ∣ d := by
      rw [same_iff]
      unfold takeLabel
      rw [j.2.property, k.2.property, es]
    obtain ⟨l, hl, hr'⟩ := hr j
    have hd' : ¬ ((p*m : ℕ) : ℤ) ∣ B l - takeLabel B f k := by
      intro hx
      apply hl
      convert dvd_sub hx hd using 1
      unfold d
      ring
    have hm' := right_ne_zero_of_mul (left_ne_zero_of_mul h.pos.ne')
    apply h.flip.shift hp hm hz (i := l) (j := k.2.val) hd'
    · exact mt (dvd_add_right hd).mp (raise_shift hp hm' hc hv)
    · change _ ∣ _ - (B l - takeLabel B f k)
      convert dvd_sub (dvd_mul_right (((m*R : ℕ) : ℤ)) (t : ℤ)) hr' using 1
      unfold d
      ring
  have hd : ¬ (m : ℤ) ∣ d := by
    intro hh
    apply es
    rw [same_iff, take_pre, take_pre] at hh
    exact hh
  have dn := Int.natCast_dvd_natCast.mpr (dvd_mul_left m p)
  apply h.flip.shift hp hm hz (i := j.2.val) (j := k.2.val) (fun hx => hd (dn.trans hx))
  · intro hx
    apply hd
    exact (dvd_add_left (dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right m R)) (t : ℤ))).mp (dn.trans hx)
  · change _ ∣ _ - d
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _

end TruthMines.Results.OddFuglede
