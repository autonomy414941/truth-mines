module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Multiplicity
public import TruthMines.Results.OddPerfectCubicGap.Basic

/-!
# Pure geometric sums and roots of unity

If the sum is a power of one odd prime, the length is a prime dividing
one less than the base of the power. The lifting-the-exponent lemma both
rules out the trivial residue and bounds the number of small roots.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open Finset

private theorem series_gt {x l : ℕ} (hx : 1 < x) (hl : 1 < l) : l < series x l := by
  obtain _ | l := l
  · omega
  exact lt_of_le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hx l))
    (series_large _ (by omega))

theorem pow_mod_one {x l z : ℕ} (hx : 1 ≤ x) (hd : z ∣ series x l) :
    x^l ≡ 1 [MOD z] := by
  rw [← series_eq hx]
  simpa only [zero_add] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (x-1))).add_right 1

namespace Frame
variable (F : Frame)

/-- A longer geometric sum based at the trivial residue cannot be pure. -/
theorem not_trivial {x l a : ℕ} (hx : 1 < x) (hl : 1 < l) (hd : series x l ∣ F.r^a) :
    ¬ x ≡ 1 [MOD F.r] := by
  intro h
  obtain ⟨k,-,hk⟩ := (Nat.dvd_prime_pow F.primeR).mp hd
  have hrp : Fact F.r.Prime := ⟨F.primeR⟩
  have hnd : ¬F.r ∣ x := fun hr => F.primeR.not_dvd_one ((h.dvd_iff dvd_rfl).mp hr)
  have he := padicValNat.pow_sub_pow F.oddR hx ((Nat.modEq_iff_dvd' hx.le).mp h.symm) hnd
    (show l ≠ 0 by omega)
  rw [one_pow,← series_eq hx.le,Nat.add_sub_cancel,hk,
    padicValNat.mul (by omega) (pow_ne_zero _ F.primeR.ne_zero),
    padicValNat.pow,padicValNat.self F.r2,mul_one] at he
  have he' : k = padicValNat F.r l := Nat.add_left_cancel he
  have hh : series x l ∣ l := by rw [hk,he']; exact pow_padicValNat_dvd
  exact (not_lt_of_ge (Nat.le_of_dvd (by omega) hh)) (series_gt hx hl)

theorem length_prime {x l a : ℕ} (hx : 1 < x) (hl : 1 < l) (hd : series x l = F.r^a) :
    l.Prime := by
  obtain ⟨d,hp,j,rfl⟩ := Nat.exists_prime_and_dvd hl.ne'
  rw [series_mul hx] at hd
  by_cases hj : j = 1
  · rwa [hj,mul_one]
  have hj' : 1 < j := by
    have hz : j ≠ 0 := by intro h; simp [h] at hl
    omega
  exfalso
  have h₁ : series x d ∣ F.r^a := ⟨_,hd.symm⟩
  have h₂ : series (x^d) j ∣ F.r^a := hd ▸ dvd_mul_left _ _
  obtain ⟨k,-,hk⟩ := (Nat.dvd_prime_pow F.primeR).mp h₁
  have hpos : k ≠ 0 := by
    intro h
    have := series_gt hx hp.one_lt
    rw [hk,h,pow_zero] at this
    have := hp.one_lt
    omega
  have hr : F.r ∣ series x d := by rw [hk]; exact dvd_pow_self _ hpos
  exact F.not_trivial (one_lt_pow₀ hx hp.ne_zero) hj' h₂ (pow_mod_one hx.le hr)

end Frame

namespace Row
variable {F : Frame} (P : Row F)

theorem pure_eq (hk : P.k = 1) : series P.p (P.n+1) = F.r^P.a := by rw [P.eqn,hk,one_mul]

theorem pure_prime (hk : P.k = 1) : (P.n+1).Prime :=
  F.length_prime P.p2 (by have := P.hn; omega) (P.pure_eq hk)

theorem root (hk : P.k = 1) {h : ℕ} (hh : h ≤ P.a) :
    P.p^(P.n+1) ≡ 1 [MOD F.r^h] :=
  pow_mod_one P.p2.le (by rw [P.pure_eq hk]; exact pow_dvd_pow _ hh)

/-- The length occurs as a multiplicative order. -/
theorem pure_dvd (hk : P.k = 1) : P.n+1 ∣ F.r-1 := by
  have hrp : Fact F.r.Prime := ⟨F.primeR⟩
  have hlp : Fact (P.n+1).Prime := ⟨P.pure_prime hk⟩
  have h₀ : (P.p : ZMod F.r)^(P.n+1) = 1 := by
    have h := P.root hk P.ha
    rw [pow_one] at h
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have h₁ : (P.p : ZMod F.r) ≠ 1 := by
    intro h
    apply F.not_trivial P.p2 (by have := P.hn; omega : 1 < P.n+1) (P.pure_eq hk).dvd
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)
  have hn : (P.p : ZMod F.r) ≠ 0 := by intro h; simp [h] at h₀
  rw [← orderOf_eq_prime h₀ h₁]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

end Row

namespace Frame
variable (F : Frame)

private theorem separate {l h x y : ℕ} (hl : 0 < l) (hd : l ∣ F.r-1) (hh : 0 < h)
    (hyx : y < x) (hx : x < F.r^h)
    (hx' : x^l ≡ 1 [MOD F.r^h]) (hy' : y^l ≡ 1 [MOD F.r^h]) :
    ¬ y ≡ x [MOD F.r] := by
  intro he
  have hrp : Fact F.r.Prime := ⟨F.primeR⟩
  have hnd : ¬F.r ∣ x := fun hr => F.primeR.not_dvd_one
    ((hx'.dvd_iff (dvd_pow_self _ hh.ne')).mp (dvd_pow hr hl.ne'))
  have hld : ¬F.r ∣ l := by
    intro hr
    have := Nat.le_of_dvd (show 0 < F.r-1 by have := F.r2; omega) (hr.trans hd)
    have := F.r2
    omega
  have hlt : y^l < x^l := (Nat.pow_lt_pow_iff_left hl.ne').mpr hyx
  have hf := (Nat.modEq_iff_dvd' hlt.le).mp (hy'.trans hx'.symm)
  rw [padicValNat_dvd_iff_le (by omega),padicValNat.pow_sub_pow F.oddR hyx
    ((Nat.modEq_iff_dvd' hyx.le).mp he) hnd hl.ne',
    padicValNat.eq_zero_of_not_dvd hld,add_zero,← padicValNat_dvd_iff_le (by omega)] at hf
  have := Nat.le_of_dvd (by omega) hf
  omega

/-- Distinct small positive integer representatives of roots of unity of
order dividing `l` stay distinct modulo the prime. -/
theorem root_count {α : Type*} {l h : ℕ} (hl : 0 < l) (hd : l ∣ F.r-1) (hh : 0 < h)
    (T : Finset α) (f : α → ℕ) (hin : Set.InjOn f T)
    (hsize : ∀ i ∈ T, f i < F.r^h)
    (hroot : ∀ i ∈ T, (f i)^l ≡ 1 [MOD F.r^h]) : T.card ≤ l := by
  classical
  have hrp : Fact F.r.Prime := ⟨F.primeR⟩
  let g : α → ZMod F.r := fun i => f i
  have hgin : Set.InjOn g T := by
    intro i hi j hj he
    have hm := (ZMod.natCast_eq_natCast_iff (f i) (f j) F.r).mp he
    apply hin hi hj
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact (F.separate hl hd hh h (hsize j hj) (hroot j hj) (hroot i hi) hm).elim
    · exact h
    · exact (F.separate hl hd hh h (hsize i hi) (hroot i hi) (hroot j hj) hm.symm).elim
  have hs : T.image g ⊆ Polynomial.nthRootsFinset l (1 : ZMod F.r) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [Polynomial.mem_nthRootsFinset hl]
    have hm := (hroot i hi).of_dvd (dvd_pow_self _ hh.ne')
    simpa [g] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  rw [← card_image_iff.mpr hgin]
  refine (card_le_card hs).trans ?_
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

end Frame
end TruthMines.Results.OddPerfectCubicGap
