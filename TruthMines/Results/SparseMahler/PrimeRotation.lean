module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Splitting a vanishing sum over prime residue classes

This is the prime step of Mann's theorem on rational relations between
roots of unity. Among the rotations by a subgroup of prime order p, at
most one can fail to be a conjugate. If p exceeds the number of terms,
an empty residue class forces that last rotated sum to vanish as well.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset
open scoped Classical

variable {ι : Type*} {s : Finset ι} {e : ι → ℕ} {a : ι → ℤ}
    {n p q : ℕ} {z w : ℂ}

/-- Transfer an integral relation between powers to a conjugate root of unity. -/
theorem sum_transfer (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n)
    (h : ∑ i ∈ s, (a i : ℂ) * z ^ e i = 0) : ∑ i ∈ s, (a i : ℂ) * w ^ e i = 0 := by
  let P : ℚ[X] := ∑ i ∈ s, (a i : ℚ[X]) * X ^ e i
  have he (y : ℂ) : aeval y P = ∑ i ∈ s, (a i : ℂ) * y ^ e i := by
    simp [P]
  have hi := cyclotomic.irreducible_rat hn
  have : NeZero n := ⟨hn.ne'⟩
  have hd := minpoly.dvd ℚ z ((he z).trans h)
  rw [← hz.minpoly_eq_cyclotomic_of_irreducible hi,
    hw.minpoly_eq_cyclotomic_of_irreducible hi] at hd
  obtain ⟨R,hR⟩ := hd
  rw [← he w, hR, map_mul, minpoly.aeval, zero_mul]

private lemma fourier_extract (hp : 0 < p) (hw : IsPrimitiveRoot w p)
    (v : ι → ℂ) (e : ι → ℕ) (s : Finset ι) {r : ℕ} (hr : r < p) :
    ∑ t ∈ range p, (∑ i ∈ s, v i * (w ^ e i) ^ t) / (w ^ r) ^ t =
      (∑ i ∈ s with e i % p = r, v i) * (p : ℂ) := by
  simp only [sum_div, mul_div_assoc, ← div_pow]
  rw [sum_comm, sum_filter, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum]
  have he : w ^ e i = w ^ (e i % p) := by
    simpa [← hw.eq_orderOf] using (pow_mod_orderOf w (e i)).symm
  have hn := hw.ne_zero hp.ne'
  split_ifs with h
  · rw [he, h, div_self (pow_ne_zero _ hn)]
    simp
  · have hne : w ^ e i / w ^ r ≠ 1 := fun hd ↦ h (hw.pow_inj (Nat.mod_lt _ hp) hr
      (he.symm.trans ((div_eq_one_iff_eq (pow_ne_zero _ hn)).mp hd)))
    rw [geom_sum_eq hne, div_pow, pow_right_comm w (e i) p, pow_right_comm w r p, hw.pow_eq_one]
    simp

private lemma bad_unique (hp : p.Prime) {t : ℕ} (hb : p ∣ 1 + q*t)
    {u : ℕ} (hu : p ∣ 1 + q*u) (htp : t < p) (hup : u < p) : t = u := by
  have hqp : ¬ p ∣ q := fun hd ↦ hp.not_dvd_one
    ((Nat.dvd_add_left (dvd_mul_of_dvd_left hd t)).mp hb)
  have he := (Nat.modEq_zero_iff_dvd.mpr hb).trans (Nat.modEq_zero_iff_dvd.mpr hu).symm
  exact (Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hqp).gcd_eq_one)
    (he.add_left_cancel' 1)).eq_of_lt_of_lt htp hup


private lemma rotations_vanish (hp : p.Prime) (hq : 0 < q)
    (hz : IsPrimitiveRoot z (p*q)) (hb : p ∣ q ∨ #s < p)
    (h : ∑ i ∈ s, (a i : ℂ) * z ^ e i = 0) :
    ∀ t ∈ range p, ∑ i ∈ s, (a i : ℂ) * z ^ e i * ((z ^ q) ^ e i) ^ t = 0 := by
  let v (i : ι) := (a i : ℂ) * z ^ e i
  let F (t : ℕ) := ∑ i ∈ s, v i * ((z ^ q) ^ e i) ^ t
  have hn := mul_pos hp.pos hq
  have hw : IsPrimitiveRoot (z ^ q) p := hz.pow hn (mul_comm p q)
  have good (t : ℕ) (ht : ¬ p ∣ 1 + q*t) : F t = 0 := by
    have hc : (1 + q*t).Coprime (p*q) :=
      (hp.coprime_iff_not_dvd.mpr ht).symm.mul_right
        ((Nat.coprime_add_mul_left_left 1 q t).mpr (Nat.coprime_one_left _))
    apply Eq.trans _ (sum_transfer hn hz (hz.pow_of_coprime _ hc) h)
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [v]
    rw [pow_add, pow_one, pow_mul, mul_pow, pow_right_comm (z ^ q) t (e i), mul_assoc]
  intro t ht
  change F t = 0
  by_cases hbad : p ∣ 1 + q*t
  · have hlt : #s < p := hb.resolve_left fun hd ↦ hp.not_dvd_one
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left hd t)).mp hbad)
    have hex : ∃ r ∈ range p, r ∉ s.image (fun i ↦ e i % p) := by
      by_contra! hsub
      have hinc : range p ⊆ s.image (fun i ↦ e i % p) := fun i hi ↦ hsub i hi
      have hh := (card_le_card hinc).trans card_image_le
      rw [card_range] at hh
      exact hlt.not_ge hh
    obtain ⟨r, hr, hmiss⟩ := hex
    have hzero : (s.filter fun i ↦ e i % p = r) = ∅ := by
      ext i
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun he ↦ hmiss (mem_image.mpr ⟨i,he⟩)
    have hF := fourier_extract hp.pos hw v e s (mem_range.mp hr)
    change ∑ u ∈ range p, F u / ((z ^ q) ^ r) ^ u = _ at hF
    rw [hzero, sum_empty, zero_mul, sum_eq_single_of_mem t ht] at hF
    · exact (div_eq_zero_iff.mp hF).resolve_right
        (pow_ne_zero _ (pow_ne_zero _ (hw.ne_zero hp.ne_zero)))
    · intro u hu hne
      rw [good u (fun hb' ↦ hne (bad_unique hp hb' hbad (mem_range.mp hu) (mem_range.mp ht))),
        zero_div]
  · exact good t hbad

theorem prime_split (hp : p.Prime) (hq : 0 < q)
    (hz : IsPrimitiveRoot z (p*q)) (hb : p ∣ q ∨ #s < p)
    (h : ∑ i ∈ s, (a i : ℂ) * z ^ e i = 0) {r : ℕ} (hr : r < p) :
    ∑ i ∈ s with e i % p = r, (a i : ℂ) * z ^ e i = 0 := by
  have hw : IsPrimitiveRoot (z ^ q) p := hz.pow (mul_pos hp.pos hq) (mul_comm p q)
  apply (mul_eq_zero.mp ?_).resolve_right (Nat.cast_ne_zero.mpr hp.ne_zero :
    (p : ℂ) ≠ 0)
  rw [← fourier_extract hp.pos hw (fun i ↦ (a i : ℂ) * z ^ e i) e s hr]
  exact sum_eq_zero fun t ht ↦ by rw [rotations_vanish hp hq hz hb h t ht, zero_div]

end TruthMines.Results.SparseMahler
