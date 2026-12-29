module

public import TruthMines.Results.PowerMoment.Outside
public import TruthMines.Results.PowerMoment.Triples

/-! # Primitive fractions from a diagonal curve -/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory ABC.Effective AbcCounting
  Vojta.Unbounded.LinearForms
open scoped Classical
noncomputable section
namespace PowerMoment

variable {d a b c B g : ℕ} {x y : Triple} {t : RawTriple}

structure Projection (d a b c : ℕ) (x : Triple) (t : RawTriple) (g : ℕ) : Prop where
  pos : 0 < g
  valid : Admissible t
  fst : g * t.1 = a * x 0 ^ d
  snd : g * t.2.1 = b * x 1 ^ d
  last : g * t.2.2 = c * x 2 ^ d

lemma project (ha : 0 < a) (hb : 0 < b) (hx : Box B x) (h : Curve d a b c x) :
    ∃ t g, Projection d a b c x t g := by
  let A := a * x 0 ^ d
  let B' := b * x 1 ^ d
  let g := Nat.gcd A B'
  have hA : 0 < A := Nat.mul_pos ha (pow_pos (hx 0).1 _)
  have hB : 0 < B' := Nat.mul_pos hb (pow_pos (hx 1).1 _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  have he : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : g * (B' / g) = B' := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨(A / g, B' / g, A / g + B' / g), g, hg, ?_, he, hf, ?_⟩
  · exact ⟨Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left _ _)) hg,
      Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right _ _)) hg, rfl,
      Nat.coprime_div_gcd_div_gcd hg⟩
  · change g * (A / g + B' / g) = _
    rw [mul_add,he,hf]
    exact h

lemma Projection.injective {g' : ℕ} (ht : Projection d a b c x t g)
    (hu : Projection d a b c y t g') (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : Box B x) (px : Primitive x) (py : Primitive y) : x = y := by
  have he {v m u w : ℕ} (hm : 0 < m)
      (h : g * v = m * u ^ d) (h' : g' * v = m * w ^ d) :
      u * y 2 = w * x 2 := by
    apply (Nat.pow_left_inj hd.ne').mp
    rw [mul_pow,mul_pow]
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hc)
    rw [mul_mul_mul_comm m c, mul_mul_mul_comm m c, ← h, ← h', ← ht.last, ← hu.last]
    ring
  apply eq_of_cross hx px py
  intro i
  fin_cases i
  · exact he ha ht.fst hu.fst
  · exact he hb ht.snd hu.snd
  · exact mul_comm _ _

lemma Projection.support (ht : Projection d a b c x t g)
    (px : Primitive x) (hd : 3 ≤ d) (hD : 0 < a*b*c) :
    ∃ R : ℕ, 0 < R ∧ rad t ∣ a*b*c * R ∧ R ≤ t.2.2 := by
  apply outside ht.valid hD
  intro p hp hu
  rw [hp.dvd_mul,hp.dvd_mul,not_or,not_or] at hu
  have hpow {m v u : ℕ} (hm : ¬ p ∣ m) (h : g * v = m * u ^ d)
      (h' : p ∣ g * v) : p ∣ u :=
    hp.dvd_of_dvd_pow ((hp.dvd_mul.mp (h ▸ h' : p ∣ m * u ^ d)).resolve_left hm)
  have hg : ¬ p ∣ g := by
    intro hg
    apply hp.ne_one
    apply px
    intro i
    fin_cases i
    · exact hpow hu.1.1 ht.fst (dvd_mul_of_dvd_left hg _)
    · exact hpow hu.1.2 ht.snd (dvd_mul_of_dvd_left hg _)
    · exact hpow hu.2 ht.last (dvd_mul_of_dvd_left hg _)
  have hv {m v u : ℕ} (hm : ¬ p ∣ m) (h : g * v = m * u ^ d)
      (h' : p ∣ v) : p ^ 3 ∣ v := by
    have hh := hpow hm h (dvd_mul_of_dvd_right h' _)
    apply ((hp.coprime_iff_not_dvd.mpr hg).pow_left 3).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow p hd).trans (pow_dvd_pow_of_dvd hh _)) _
  rw [hp.dvd_mul,hp.dvd_mul]
  rintro ((h|h)|h)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hv hu.1.1 ht.fst h) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hv hu.1.2 ht.snd h) _) _
  · exact dvd_mul_of_dvd_right (hv hu.2 ht.last h) _

end PowerMoment
