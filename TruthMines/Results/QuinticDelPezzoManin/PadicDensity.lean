module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting
public import TruthMines.Results.QuinticDelPezzoManin.RealDensity

/-!
# `p`-adic Tamagawa Factors, Ordered Euler Product Convergence, and `peyreConstant_pos`

This module evaluates the `p`-adic Tamagawa factors `tauAdic d p` for every non-square integer
`d : ℤ` and every prime `p` (including `p = 2` and `p ∣ d`), proves the convergence and strict
positivity of the ordered Euler product `eulerProductAdic d` (and hence `peyreConstant d > 0`),
and establishes the telescoping local Euler-factor identity connecting the integral descent
congruence densities to `tauAdic d p`.
-/

open Finset Filter
open scoped Topology Classical

@[expose] public section

noncomputable section

namespace QuinticDelPezzoManin

/-! ### Quadratic Root Counts `nuMod d m` Modulo `m` -/

/-- Number of square roots `ν_d(m) = #{r ∈ ℤ / mℤ : r² ≡ d (mod m)}` (with `ν_d(0) = 0`). -/
def nuMod (d : ℤ) (m : ℕ) : ℕ :=
  if hm : m = 0 then 0
  else
    letI : NeZero m := ⟨hm⟩
    #(Finset.univ.filter fun r : ZMod m => r ^ 2 = (d : ZMod m))

lemma nuMod_one (d : ℤ) : nuMod d 1 = 1 := by
  unfold nuMod
  rw [dif_neg one_ne_zero]
  have hfilter : (Finset.univ.filter fun r : ZMod 1 => r ^ 2 = (d : ZMod 1)) = Finset.univ := by
    ext r
    simp [Subsingleton.elim (r ^ 2) (d : ZMod 1)]
  rw [hfilter, Finset.card_univ, ZMod.card]

/-- Chinese Remainder multiplicativity of `ν_d(m)`. -/
lemma nuMod_mul_of_coprime (d : ℤ) {m1 m2 : ℕ} (hcop : Nat.Coprime m1 m2) :
    nuMod d (m1 * m2) = nuMod d m1 * nuMod d m2 := by
  by_cases hm1 : m1 = 0
  · simp [nuMod, hm1]
  by_cases hm2 : m2 = 0
  · simp [nuMod, hm2]
  have hm12 : m1 * m2 ≠ 0 := mul_ne_zero hm1 hm2
  letI : NeZero m1 := ⟨hm1⟩
  letI : NeZero m2 := ⟨hm2⟩
  letI : NeZero (m1 * m2) := ⟨hm12⟩
  unfold nuMod
  rw [dif_neg hm12, dif_neg hm1, dif_neg hm2, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    simp only [mem_product, mem_filter, mem_univ, true_and]
    have hmap : e (r ^ 2) = e (d : ZMod (m1 * m2)) := congr_arg e hr
    rw [map_pow, map_intCast] at hmap
    exact ⟨by simpa using congr_arg Prod.fst hmap, by simpa using congr_arg Prod.snd hmap⟩
  · intro r1 _ r2 _ heq
    exact e.injective heq
  · rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_filter, mem_univ, true_and] at hab
    refine ⟨e.symm (a, b), ?_, e.apply_symm_apply (a, b)⟩
    simp only [mem_filter, mem_univ, true_and]
    apply e.injective
    rw [map_pow, e.apply_symm_apply, map_intCast]
    ext
    · simpa using hab.1
    · simpa using hab.2

/-- Over a prime field `ℤ / pℤ`, `r² = d` has at most `2` roots. -/
lemma nuMod_prime_le_two (d : ℤ) {p : ℕ} (hp : p.Prime) : nuMod d p ≤ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold nuMod
  rw [dif_neg hp.ne_zero]
  set S := Finset.univ.filter fun r : ZMod p => r ^ 2 = (d : ZMod p)
  by_cases hne : S.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have hr0_eq : r0 ^ 2 = (d : ZMod p) := (mem_filter.mp hr0).2
    have hsub : S ⊆ ({r0, -r0} : Finset (ZMod p)) := by
      intro r hr
      have hr_eq : r ^ 2 = (d : ZMod p) := (mem_filter.mp hr).2
      have hmul : (r - r0) * (r + r0) = 0 := by
        calc (r - r0) * (r + r0) = r ^ 2 - r0 ^ 2 := by ring
          _ = 0 := by rw [hr_eq, hr0_eq, sub_self]
      rcases mul_eq_zero.mp hmul with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · have : r = -r0 := eq_neg_of_add_eq_zero_left h2
        simp [this]
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- Uniform prime-power root bound `ν_d(p^k) ≤ 4 |d|` for every `d ≠ 0`, every prime `p`,
and every `k ≥ 0`. -/
lemma nuMod_prime_pow_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nuMod d (p ^ k) ≤ 4 * d.natAbs := by
  have hd_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  letI : NeZero (p ^ k) := ⟨hpk_ne⟩
  unfold nuMod
  rw [dif_neg hpk_ne]
  by_cases hsmall : p ^ k ≤ 4 * d.natAbs
  · calc #(Finset.univ.filter fun r : ZMod (p ^ k) => r ^ 2 = (d : ZMod (p ^ k)))
        ≤ #(Finset.univ : Finset (ZMod (p ^ k))) := Finset.card_filter_le _ _
      _ = p ^ k := by rw [Finset.card_univ, ZMod.card]
      _ ≤ 4 * d.natAbs := hsmall
  push_neg at hsmall
  set S := Finset.univ.filter fun r : ZMod (p ^ k) => r ^ 2 = (d : ZMod (p ^ k))
  by_cases hne : S.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have hr0_eq : r0 ^ 2 = (d : ZMod (p ^ k)) := (mem_filter.mp hr0).2
    have hr0_dvd : ((p ^ k : ℕ) : ℤ) ∣ (r0.val : ℤ) ^ 2 - d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hr0_eq, sub_self]
    set g : ℕ := Nat.gcd (2 * r0.val) (p ^ k)
    have hg_dvd_pk : g ∣ p ^ k := Nat.gcd_dvd_right (2 * r0.val) (p ^ k)
    obtain ⟨a, ha_le, hg_eq⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd_pk
    have h4d_ndvd : ¬ (p ^ k ∣ 4 * d.natAbs) :=
      Nat.not_dvd_of_pos_of_lt (by omega) hsmall
    have h2a_lt : 2 * a < k := by
      by_contra hge
      push_neg at hge
      have hpk_dvd_g2 : p ^ k ∣ g ^ 2 := by
        rw [hg_eq, ← pow_mul, mul_comm a 2]
        exact pow_dvd_pow p hge
      have hg2_dvd_sq : g ^ 2 ∣ (2 * r0.val) ^ 2 :=
        pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2
      have hpk_dvd_4r : ((p ^ k : ℕ) : ℤ) ∣ 4 * (r0.val : ℤ) ^ 2 := by
        have hnat : p ^ k ∣ (2 * r0.val) ^ 2 := dvd_trans hpk_dvd_g2 hg2_dvd_sq
        have hint : ((p ^ k : ℕ) : ℤ) ∣ (((2 * r0.val) ^ 2 : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr hnat
        have hrew : (((2 * r0.val) ^ 2 : ℕ) : ℤ) = 4 * (r0.val : ℤ) ^ 2 := by push_cast; ring
        rwa [hrew] at hint
      have hpk_dvd_4d : ((p ^ k : ℕ) : ℤ) ∣ 4 * d := by
        have hdiff : 4 * d = 4 * (r0.val : ℤ) ^ 2 - 4 * ((r0.val : ℤ) ^ 2 - d) := by ring
        rw [hdiff]
        exact dvd_sub hpk_dvd_4r (dvd_mul_of_dvd_right hr0_dvd 4)
      have hnat_4d : p ^ k ∣ 4 * d.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hpk_dvd_4d
        simpa [Int.natAbs_mul] using this
      exact h4d_ndvd hnat_4d
    have hpa_le : p ^ a ≤ 2 * d.natAbs := by
      have hp2a_dvd_pk : p ^ (2 * a) ∣ p ^ k := pow_dvd_pow p h2a_lt.le
      have hp2a_dvd_4r : ((p ^ (2 * a) : ℕ) : ℤ) ∣ 4 * (r0.val : ℤ) ^ 2 := by
        have hg2 : p ^ (2 * a) = g ^ 2 := by rw [hg_eq, ← pow_mul, mul_comm a 2]
        have hnat : p ^ (2 * a) ∣ (2 * r0.val) ^ 2 :=
          hg2 ▸ pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2
        have hint := Int.natCast_dvd_natCast.mpr hnat
        have hrew : (((2 * r0.val) ^ 2 : ℕ) : ℤ) = 4 * (r0.val : ℤ) ^ 2 := by push_cast; ring
        rwa [hrew] at hint
      have hp2a_dvd_4d_int : ((p ^ (2 * a) : ℕ) : ℤ) ∣ 4 * d := by
        have h1 : ((p ^ (2 * a) : ℕ) : ℤ) ∣ (r0.val : ℤ) ^ 2 - d :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hp2a_dvd_pk) hr0_dvd
        have hdiff : 4 * d = 4 * (r0.val : ℤ) ^ 2 - 4 * ((r0.val : ℤ) ^ 2 - d) := by ring
        rw [hdiff]
        exact dvd_sub hp2a_dvd_4r (dvd_mul_of_dvd_right h1 4)
      have hp2a_dvd_4d : p ^ (2 * a) ∣ 4 * d.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hp2a_dvd_4d_int
        simpa [Int.natAbs_mul] using this
      have hp2a_le : (p ^ a) ^ 2 ≤ 4 * d.natAbs := by
        rw [← pow_mul, mul_comm a 2]
        exact Nat.le_of_dvd (by omega) hp2a_dvd_4d
      by_contra hgt
      push_neg at hgt
      have : (2 * d.natAbs + 1) ^ 2 ≤ (p ^ a) ^ 2 := Nat.pow_le_pow_left hgt 2
      nlinarith
    -- Every root r ∈ S satisfies p^(k - a) ∣ (r - r0).val ∨ p^(k - a) ∣ (r + r0).val!
    let T_minus : Finset (ZMod (p ^ k)) :=
      (Finset.range (p ^ a)).image fun t : ℕ => r0 + ((t * p ^ (k - a) : ℕ) : ZMod (p ^ k))
    let T_plus : Finset (ZMod (p ^ k)) :=
      (Finset.range (p ^ a)).image fun t : ℕ => -r0 + ((t * p ^ (k - a) : ℕ) : ZMod (p ^ k))
    have hsub : S ⊆ T_minus ∪ T_plus := by
      intro r hr
      have hr_eq : r ^ 2 = (d : ZMod (p ^ k)) := (mem_filter.mp hr).2
      have hdiff_zero : (r - r0) * (r + r0) = 0 := by
        calc (r - r0) * (r + r0) = r ^ 2 - r0 ^ 2 := by ring
          _ = 0 := by rw [hr_eq, hr0_eq, sub_self]
      set u : ℕ := (r - r0).val
      set v : ℕ := (r + r0).val
      have huv_dvd : p ^ k ∣ u * v := by
        have hint : ((p ^ k : ℕ) : ℤ) ∣ ((u * v : ℕ) : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          dsimp [u, v]
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          exact hdiff_zero
        exact Int.natCast_dvd_natCast.mp hint
      have hgu_dvd : Nat.gcd u (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right u (p ^ k)
      have hgv_dvd : Nat.gcd v (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right v (p ^ k)
      obtain ⟨b, hb_le, hb_eq⟩ := (Nat.dvd_prime_pow hp).mp hgu_dvd
      obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow hp).mp hgv_dvd
      have hbc_ge : k ≤ b + c := by
        by_contra hlt
        have hbc_lt : b + c < k := lt_of_not_ge hlt
        have hb_lt : b < k := by omega
        have hc_lt : c < k := by omega
        obtain ⟨u', hu'⟩ := hb_eq ▸ Nat.gcd_dvd_left u (p ^ k)
        obtain ⟨v', hv'⟩ := hc_eq ▸ Nat.gcd_dvd_left v (p ^ k)
        have hp_ndvd_u' : ¬ (p ∣ u') := by
          intro hpu'
          obtain ⟨u'', rfl⟩ := hpu'
          have hpb1_u : p ^ (b + 1) ∣ u := ⟨u'', by rw [hu']; ring⟩
          have hpb1_g : p ^ (b + 1) ∣ p ^ b :=
            hb_eq ▸ Nat.dvd_gcd hpb1_u (pow_dvd_pow p (by omega : b + 1 ≤ k))
          have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpb1_g
          omega
        have hp_ndvd_v' : ¬ (p ∣ v') := by
          intro hpv'
          obtain ⟨v'', rfl⟩ := hpv'
          have hpc1_v : p ^ (c + 1) ∣ v := ⟨v'', by rw [hv']; ring⟩
          have hpc1_g : p ^ (c + 1) ∣ p ^ c :=
            hc_eq ▸ Nat.dvd_gcd hpc1_v (pow_dvd_pow p (by omega : c + 1 ≤ k))
          have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpc1_g
          omega
        have hpk_split : p ^ (b + c) * p ∣ p ^ (b + c) * (u' * v') := by
          have h1 : p ^ (b + c + 1) ∣ p ^ k := pow_dvd_pow p (by omega)
          have h2 : u * v = p ^ (b + c) * (u' * v') := by rw [hu', hv', pow_add]; ring
          rw [← pow_succ, ← h2]
          exact dvd_trans h1 huv_dvd
        have hp_uv' : p ∣ u' * v' :=
          Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos (b + c)) hpk_split
        rcases hp.dvd_mul.mp hp_uv' with h1 | h2
        · exact hp_ndvd_u' h1
        · exact hp_ndvd_v' h2
      have hmin_le_a : min b c ≤ a := by
        set m := min b c
        have hm_le_k : m ≤ k := le_trans (min_le_left b c) hb_le
        have hpm_u : p ^ m ∣ u :=
          dvd_trans (pow_dvd_pow p (min_le_left b c)) (hb_eq ▸ Nat.gcd_dvd_left u (p ^ k))
        have hpm_v : p ^ m ∣ v :=
          dvd_trans (pow_dvd_pow p (min_le_right b c)) (hc_eq ▸ Nat.gcd_dvd_left v (p ^ k))
        have h2r0_mod : ((v : ℤ) - (u : ℤ)) ≡ (2 * r0.val : ℕ) [ZMOD (p ^ k : ℕ)] := by
          rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          dsimp [u, v]
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        have hpm_2r0_int : ((p ^ m : ℕ) : ℤ) ∣ ((2 * r0.val : ℕ) : ℤ) := by
          have hdiv_pk : ((p ^ k : ℕ) : ℤ) ∣ ((2 * r0.val : ℕ) : ℤ) - ((v : ℤ) - (u : ℤ)) :=
            Int.modEq_iff_dvd.mp h2r0_mod
          have hpm_diff : ((p ^ m : ℕ) : ℤ) ∣ ((2 * r0.val : ℕ) : ℤ) - ((v : ℤ) - (u : ℤ)) :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hm_le_k)) hdiv_pk
          have hpm_vu : ((p ^ m : ℕ) : ℤ) ∣ (v : ℤ) - (u : ℤ) :=
            dvd_sub (Int.natCast_dvd_natCast.mpr hpm_v) (Int.natCast_dvd_natCast.mpr hpm_u)
          have hsum := dvd_add hpm_diff hpm_vu
          simpa using hsum
        have hpm_2r0 : p ^ m ∣ 2 * r0.val := Int.natCast_dvd_natCast.mp hpm_2r0_int
        have hpm_g : p ^ m ∣ p ^ a := hg_eq ▸ Nat.dvd_gcd hpm_2r0 (pow_dvd_pow p hm_le_k)
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpm_g
      rw [mem_union]
      by_cases hbc : b ≤ c
      · right
        have hb_le_a : b ≤ a := by simpa [min_eq_left hbc] using hmin_le_a
        have hka_le_c : k - a ≤ c := by omega
        have hdvd_v : p ^ (k - a) ∣ v :=
          dvd_trans (pow_dvd_pow p hka_le_c) (hc_eq ▸ Nat.gcd_dvd_left v (p ^ k))
        obtain ⟨t, ht_eq⟩ := hdvd_v
        have ht_lt : t < p ^ a := by
          have hv_lt : v < p ^ k := ZMod.val_lt (r + r0)
          have hpk_split : p ^ k = p ^ a * p ^ (k - a) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : a ≤ k)]
          rw [ht_eq, mul_comm (p ^ (k - a)) t, hpk_split] at hv_lt
          exact Nat.lt_of_mul_lt_mul_right hv_lt
        rw [mem_image]
        refine ⟨t, mem_range.mpr ht_lt, ?_⟩
        have hv_cast : ((t * p ^ (k - a) : ℕ) : ZMod (p ^ k)) = r + r0 := by
          rw [mul_comm, ← ht_eq]; exact ZMod.natCast_zmod_val (r + r0)
        rw [hv_cast]; ring
      · left
        have hc_le_a : c ≤ a := by
          have hcb : c ≤ b := le_of_not_ge hbc
          simpa [min_eq_right hcb] using hmin_le_a
        have hka_le_b : k - a ≤ b := by omega
        have hdvd_u : p ^ (k - a) ∣ u :=
          dvd_trans (pow_dvd_pow p hka_le_b) (hb_eq ▸ Nat.gcd_dvd_left u (p ^ k))
        obtain ⟨t, ht_eq⟩ := hdvd_u
        have ht_lt : t < p ^ a := by
          have hu_lt : u < p ^ k := ZMod.val_lt (r - r0)
          have hpk_split : p ^ k = p ^ a * p ^ (k - a) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : a ≤ k)]
          rw [ht_eq, mul_comm (p ^ (k - a)) t, hpk_split] at hu_lt
          exact Nat.lt_of_mul_lt_mul_right hu_lt
        rw [mem_image]
        refine ⟨t, mem_range.mpr ht_lt, ?_⟩
        have hu_cast : ((t * p ^ (k - a) : ℕ) : ZMod (p ^ k)) = r - r0 := by
          rw [mul_comm, ← ht_eq]; exact ZMod.natCast_zmod_val (r - r0)
        rw [hu_cast]; ring
    calc #S ≤ #(T_minus ∪ T_plus) := Finset.card_le_card hsub
      _ ≤ #T_minus + #T_plus := Finset.card_union_le _ _
      _ ≤ #(Finset.range (p ^ a)) + #(Finset.range (p ^ a)) :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * p ^ a := by rw [Finset.card_range]; ring
      _ ≤ 4 * d.natAbs := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-! ### Exact Mod-`p^k` Point Count on the Blow-Up Center and Surface `𝒮_d(ℤ / p^k ℤ)` -/

private lemma nonunit_zmod_iff_prime_dvd {q p j : ℕ} [NeZero q] (hp : p.Prime) (hj : 1 ≤ j)
    (hq : q = p ^ j) (z : ZMod q) :
    ¬ IsUnit z ↔ p ∣ z.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [ZMod.isUnit_iff_coprime]
  conv_lhs => arg 1; arg 2; rw [hq]
  rw [Nat.coprime_comm, Nat.coprime_pow_left_iff (by omega : 0 < j),
    hp.coprime_iff_not_dvd, not_not]

private lemma isUnit_sub_of_unit_nonunit_zmod {q p j : ℕ} [NeZero q] (hp : p.Prime) (hj : 1 ≤ j)
    (hq : q = p ^ j) {u v : ZMod q} (hu : IsUnit u) (hv : ¬ IsUnit v) :
    IsUnit (u - v) := by
  have hv_dvd : p ∣ v.val := (nonunit_zmod_iff_prime_dvd hp hj hq v).mp hv
  by_contra hnu
  have hnu_dvd : p ∣ (u - v).val := (nonunit_zmod_iff_prime_dvd hp hj hq (u - v)).mp hnu
  have hp_u : p ∣ u.val := by
    have hmod : ((u.val : ℤ) - (v.val : ℤ)) ≡ ((u - v).val : ℤ) [ZMOD (q : ℕ)] := by
      rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hp_q : ((p : ℕ) : ℤ) ∣ ((q : ℕ) : ℤ) := by
      rw [hq]; exact Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))
    have hp_diff : ((p : ℕ) : ℤ) ∣ ((u.val : ℤ) - (v.val : ℤ)) - ((u - v).val : ℤ) :=
      dvd_trans hp_q (Int.modEq_iff_dvd.mp hmod.symm)
    have hp_uv : ((p : ℕ) : ℤ) ∣ ((u - v).val : ℤ) + (v.val : ℤ) :=
      dvd_add (Int.natCast_dvd_natCast.mpr hnu_dvd) (Int.natCast_dvd_natCast.mpr hv_dvd)
    have hsum := dvd_add hp_diff hp_uv
    have hrew : (((u.val : ℤ) - (v.val : ℤ)) - ((u - v).val : ℤ)) +
        (((u - v).val : ℤ) + (v.val : ℤ)) = (u.val : ℤ) := by ring
    rw [hrew] at hsum
    exact Int.natCast_dvd_natCast.mp hsum
  exact ((nonunit_zmod_iff_prime_dvd hp hj hq u).mpr hp_u) hu

private lemma card_units_filter_zmod (q : ℕ) [NeZero q] :
    #(Finset.univ.filter fun u : ZMod q => IsUnit u) = Nat.totient q := by
  have hbij : #(Finset.univ : Finset (ZMod q)ˣ) =
      #(Finset.univ.filter fun u : ZMod q => IsUnit u) := by
    refine Finset.card_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_
    · intro u _; simp [u.isUnit]
    · intro u1 _ u2 _ h; exact Units.ext h
    · intro z hz
      obtain ⟨u, rfl⟩ := (mem_filter.mp hz).2
      exact ⟨u, mem_univ u, rfl⟩
  rw [← hbij, Finset.card_univ, ZMod.card_units_eq_totient]

private lemma card_blowupCenter_unit_aux (d : ℤ) (q : ℕ) [NeZero q] :
    #(Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
        (PrimMod3 q x ∧
          x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2 = 0 ∧
          x.2.2 * (x.1 - x.2.1) = 0) ∧ IsUnit x.2.2) =
      Nat.totient q * nuMod d q := by
  have hq_ne : q ≠ 0 := NeZero.ne q
  set Uset := Finset.univ.filter fun u : ZMod q => IsUnit u
  set Rset := Finset.univ.filter fun r : ZMod q => r ^ 2 = (d : ZMod q)
  have hU_card : #Uset = Nat.totient q := card_units_filter_zmod q
  have hR_card : #Rset = nuMod d q := by unfold nuMod; rw [dif_neg hq_ne]
  rw [← hU_card, ← hR_card, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun (ur : ZMod q × ZMod q) _ =>
      (ur.2 * ur.1, ur.2 * ur.1, ur.1)) ?_ ?_ ?_
  · rintro ⟨u, r⟩ hur
    simp only [mem_product, Uset, Rset, mem_filter, mem_univ, true_and] at hur
    rcases hur with ⟨hu, hr⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨⟨Or.inr (Or.inr hu), ?_, by ring⟩, hu⟩
    calc (r * u) * (r * u) - (d : ZMod q) * u ^ 2
        = (r ^ 2 - (d : ZMod q)) * u ^ 2 := by ring
      _ = 0 := by rw [hr, sub_self, zero_mul]
  · rintro ⟨u1, r1⟩ h1 ⟨u2, r2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨h_ru, _, hu_eq⟩
    subst hu_eq
    have hu1 : IsUnit u1 := (mem_filter.mp (mem_product.mp h1).1).2
    exact Prod.ext rfl (hu1.mul_right_cancel h_ru)
  · rintro ⟨x0, x1, x2⟩ hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rcases hx with ⟨⟨_, hQ0, hQ1⟩, hu2⟩
    have ⟨u, hu_eq⟩ := hu2
    have hsub0 : x0 - x1 = 0 := by
      have hmul : (↑u⁻¹ : ZMod q) * (x2 * (x0 - x1)) = (↑u⁻¹ : ZMod q) * 0 :=
        congr_arg (fun z => (↑u⁻¹ : ZMod q) * z) hQ1
      rw [← hu_eq, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hmul
      exact hmul
    have hx01 : x1 = x0 := (sub_eq_zero.mp hsub0).symm
    set r : ZMod q := x0 * ↑u⁻¹
    have hru : r * x2 = x0 := by
      dsimp [r]; rw [← hu_eq, mul_assoc, Units.inv_mul, mul_one]
    have hr_sq : r ^ 2 = (d : ZMod q) := by
      have h1 : (r ^ 2 - (d : ZMod q)) * x2 ^ 2 = 0 := by
        calc (r ^ 2 - (d : ZMod q)) * x2 ^ 2
            = (r * x2) * (r * x2) - (d : ZMod q) * x2 ^ 2 := by ring
          _ = x0 * x1 - (d : ZMod q) * x2 ^ 2 := by rw [hru, hx01]
          _ = 0 := hQ0
      exact sub_eq_zero.mp ((IsUnit.pow 2 hu2).mul_right_cancel (by rw [h1, zero_mul]))
    refine ⟨(x2, r), ?_, ?_⟩
    · simp only [mem_product, Uset, Rset, mem_filter, mem_univ, true_and]
      exact ⟨hu2, hr_sq⟩
    · simp [hru, hx01]

private lemma card_blowupCenter_nonunit_aux (d : ℤ) {q p j : ℕ} [NeZero q] (hp : p.Prime)
    (hj : 1 ≤ j) (hq : q = p ^ j) :
    #(Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
        (PrimMod3 q x ∧
          x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2 = 0 ∧
          x.2.2 * (x.1 - x.2.1) = 0) ∧ ¬ IsUnit x.2.2) =
      2 * Nat.totient q := by
  set Uset := Finset.univ.filter fun u : ZMod q => IsUnit u
  have hU_card : #Uset = Nat.totient q := card_units_filter_zmod q
  set A0 := Uset.image fun u => (u, (0 : ZMod q), (0 : ZMod q))
  set A1 := Uset.image fun u => ((0 : ZMod q), u, (0 : ZMod q))
  have h0_nu : ¬ IsUnit (0 : ZMod q) := by
    rw [nonunit_zmod_iff_prime_dvd hp hj hq, ZMod.val_zero]; exact dvd_zero p
  have hM_nonunit_eq :
      (Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
        (PrimMod3 q x ∧
          x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2 = 0 ∧
          x.2.2 * (x.1 - x.2.1) = 0) ∧ ¬ IsUnit x.2.2) = A0 ∪ A1 := by
    have hA0_def : A0 = Uset.image fun u => (u, (0 : ZMod q), (0 : ZMod q)) := rfl
    have hA1_def : A1 = Uset.image fun u => ((0 : ZMod q), u, (0 : ZMod q)) := rfl
    have hU_def : Uset = Finset.univ.filter fun u : ZMod q => IsUnit u := rfl
    ext ⟨x0, x1, x2⟩
    rw [Finset.mem_filter, Finset.mem_union, hA0_def, hA1_def, hU_def,
      Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PrimMod3]
    constructor
    · rintro ⟨⟨hprim, hQ0, hQ1⟩, hnu2⟩
      have hnu_dx2 : ¬ IsUnit ((d : ZMod q) * x2 ^ 2) := by
        intro hu
        have hu_x2sq : IsUnit (x2 ^ 2) := isUnit_of_mul_isUnit_right hu
        exact hnu2 (isUnit_of_mul_isUnit_left (by rwa [sq] at hu_x2sq))
      rcases hprim with hu0 | hu1 | hu2
      · left
        have hnu1 : ¬ IsUnit x1 := fun hu1 =>
          hnu_dx2 ((sub_eq_zero.mp hQ0) ▸ (hu0.mul hu1))
        have hu_diff := isUnit_sub_of_unit_nonunit_zmod hp hj hq hu0 hnu1
        have hx2_0 : x2 = 0 := hu_diff.mul_right_cancel (by rw [hQ1, zero_mul])
        have hx1_0 : x1 = 0 := by
          rw [hx2_0] at hQ0
          have h0 : x0 * x1 = 0 := by simpa using hQ0
          exact hu0.mul_left_cancel (by rw [h0, mul_zero])
        exact ⟨x0, hu0, by simp [hx1_0, hx2_0]⟩
      · right
        have hnu0 : ¬ IsUnit x0 := fun hu0 =>
          hnu_dx2 ((sub_eq_zero.mp hQ0) ▸ (hu0.mul hu1))
        have hu_diff' := isUnit_sub_of_unit_nonunit_zmod hp hj hq hu1 hnu0
        have hu_diff : IsUnit (x0 - x1) := (show x0 - x1 = -(x1 - x0) by ring) ▸ hu_diff'.neg
        have hx2_0 : x2 = 0 := hu_diff.mul_right_cancel (by rw [hQ1, zero_mul])
        have hx0_0 : x0 = 0 := by
          rw [hx2_0] at hQ0
          have h0 : x0 * x1 = 0 := by simpa using hQ0
          exact hu1.mul_right_cancel (by rw [h0, zero_mul])
        exact ⟨x1, hu1, by simp [hx0_0, hx2_0]⟩
      · exact (hnu2 hu2).elim
    · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
      · rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, h2⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp h2 with ⟨rfl, rfl⟩
        exact ⟨⟨Or.inl hu, by ring, by ring⟩, h0_nu⟩
      · rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, h2⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp h2 with ⟨rfl, rfl⟩
        exact ⟨⟨Or.inr (Or.inl hu), by ring, by ring⟩, h0_nu⟩
  have hdisj_A : Disjoint A0 A1 := by
    rw [disjoint_left]
    rintro _ h0 h1
    simp only [A0, A1, mem_image, Uset, mem_filter, mem_univ, true_and] at h0 h1
    rcases h0 with ⟨u, hu, rfl⟩
    rcases h1 with ⟨v, _, heq⟩
    have hu0 : u = 0 := (Prod.mk.injEq _ _ _ _ |>.mp heq).1.symm
    subst hu0
    exact h0_nu hu
  have hA0_card : #A0 = Nat.totient q := by
    rw [Finset.card_image_of_injective _ (fun u1 u2 h => (Prod.mk.injEq _ _ _ _ |>.mp h).1),
      hU_card]
  have hA1_card : #A1 = Nat.totient q := by
    rw [Finset.card_image_of_injective _
      (fun u1 u2 h => (Prod.mk.injEq _ _ _ _ |>.mp (Prod.mk.injEq _ _ _ _ |>.mp h).2).1),
      hU_card]
  rw [hM_nonunit_eq, Finset.card_union_of_disjoint hdisj_A, hA0_card, hA1_card]
  ring

private lemma card_blowupCenter_aux (d : ℤ) {q p j : ℕ} [NeZero q] (hp : p.Prime) (hj : 1 ≤ j)
    (hq : q = p ^ j) :
    #(Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
        PrimMod3 q x ∧
          x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2 = 0 ∧
          x.2.2 * (x.1 - x.2.1) = 0) =
      Nat.totient q * (2 + nuMod d q) := by
  set Mset := Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
    PrimMod3 q x ∧
      x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2 = 0 ∧
      x.2.2 * (x.1 - x.2.1) = 0
  have hsplit := (Finset.card_filter_add_card_filter_not (s := Mset) (fun x => IsUnit x.2.2)).symm
  have h1 : #(Mset.filter fun x => IsUnit x.2.2) = Nat.totient q * nuMod d q := by
    rw [← card_blowupCenter_unit_aux d q]
    congr 1; ext x
    change x ∈ (Finset.univ.filter _).filter _ ↔ x ∈ Finset.univ.filter _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : #(Mset.filter fun x => ¬ IsUnit x.2.2) = 2 * Nat.totient q := by
    rw [← card_blowupCenter_nonunit_aux d hp hj hq]
    congr 1; ext x
    change x ∈ (Finset.univ.filter _).filter _ ↔ x ∈ Finset.univ.filter _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsplit, h1, h2]
  ring

private lemma card_multiples_p_zmod {q p k : ℕ} [NeZero q] (hp : p.Prime) (hk : 1 ≤ k)
    (hq : q = p ^ k) :
    #(Finset.univ.filter fun z : ZMod q => p ∣ z.val) = p ^ (k - 1) := by
  rw [← Finset.card_range (p ^ (k - 1))]
  symm
  refine Finset.card_bij (fun t _ => ((p * t : ℕ) : ZMod q)) ?_ ?_ ?_
  · intro t ht
    rw [mem_range] at ht
    have hlt : p * t < q := by
      rw [hq]
      calc p * t < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left ht hp.pos
        _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    simp only [mem_filter, mem_univ, true_and, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact dvd_mul_right p t
  · intro t1 h1 t2 h2 heq
    rw [mem_range] at h1 h2
    have hlt1 : p * t1 < q := by
      rw [hq]
      calc p * t1 < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left h1 hp.pos
        _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have hlt2 : p * t2 < q := by
      rw [hq]
      calc p * t2 < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left h2 hp.pos
        _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have hval := congr_arg ZMod.val heq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    exact Nat.eq_of_mul_eq_mul_left hp.pos hval
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨t, ht_eq⟩ := hz
    have ht_lt : t < p ^ (k - 1) := by
      have hz_lt : z.val < p * p ^ (k - 1) := by
        calc z.val < q := ZMod.val_lt z
          _ = p ^ k := hq
          _ = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
      rw [ht_eq] at hz_lt
      exact Nat.lt_of_mul_lt_mul_left hz_lt
    refine ⟨t, mem_range.mpr ht_lt, ?_⟩
    rw [← ht_eq, ZMod.natCast_zmod_val]

private lemma card_primMod2_all {q p k : ℕ} [NeZero q] (hp : p.Prime) (hk : 1 ≤ k)
    (hq : q = p ^ k) :
    #(Finset.univ.filter fun y : ZMod q × ZMod q => PrimMod2 q y) =
      p ^ (2 * k) - p ^ (2 * (k - 1)) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod q × ZMod q))) (fun y => PrimMod2 q y)
  set Nset := Finset.univ.filter fun z : ZMod q => p ∣ z.val
  have hcompl : (Finset.univ.filter fun y : ZMod q × ZMod q => ¬ PrimMod2 q y) = Nset ×ˢ Nset := by
    ext ⟨y1, y2⟩
    simp only [PrimMod2, not_or, mem_filter, mem_univ, true_and, mem_product, Nset,
      nonunit_zmod_iff_prime_dvd hp hk hq]
  have hcompl_card : #(Finset.univ.filter fun y : ZMod q × ZMod q => ¬ PrimMod2 q y) =
      p ^ (2 * (k - 1)) := by
    rw [hcompl, Finset.card_product, card_multiples_p_zmod hp hk hq, ← pow_add]
    congr 1; omega
  have huniv_card : #(Finset.univ : Finset (ZMod q × ZMod q)) = p ^ (2 * k) := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, hq, ← pow_add]
    congr 1; omega
  rw [hcompl_card, huniv_card] at hsplit
  omega

private lemma card_primMod3_all {q p k : ℕ} [NeZero q] (hp : p.Prime) (hk : 1 ≤ k)
    (hq : q = p ^ k) :
    #(Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q => PrimMod3 q x) =
      p ^ (3 * k) - p ^ (3 * (k - 1)) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod q × ZMod q × ZMod q))) (fun x => PrimMod3 q x)
  set Nset := Finset.univ.filter fun z : ZMod q => p ∣ z.val
  have hcompl : (Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q => ¬ PrimMod3 q x) =
      Nset ×ˢ (Nset ×ˢ Nset) := by
    ext ⟨x0, x1, x2⟩
    simp only [PrimMod3, not_or, mem_filter, mem_univ, true_and, mem_product, Nset,
      nonunit_zmod_iff_prime_dvd hp hk hq]
  have hcompl_card : #(Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q => ¬ PrimMod3 q x) =
      p ^ (3 * (k - 1)) := by
    rw [hcompl, Finset.card_product, Finset.card_product, card_multiples_p_zmod hp hk hq,
      ← pow_add, ← pow_add]
    congr 1; omega
  have huniv_card : #(Finset.univ : Finset (ZMod q × ZMod q × ZMod q)) = p ^ (3 * k) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, hq,
      ← pow_add, ← pow_add]
    congr 1; omega
  rw [hcompl_card, huniv_card] at hsplit
  omega

/-- Fiber cardinality of the canonical reduction `ZMod q →+* ZMod m` when `q = m * s`. -/
private lemma card_zmod_castHom_fiber {q m s : ℕ} [NeZero q] [NeZero m]
    (hm_dvd : m ∣ q) (hq_ms : q = m * s) (z : ZMod m) :
    #(Finset.univ.filter fun x : ZMod q => ZMod.castHom hm_dvd (ZMod m) x = z) = s := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← Finset.card_range s]
  symm
  refine Finset.card_bij (fun t _ => ((z.val + m * t : ℕ) : ZMod q)) ?_ ?_ ?_
  · intro t _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  · intro t1 h1 t2 h2 heq
    rw [mem_range] at h1 h2
    have hlt1 : z.val + m * t1 < q := by
      rw [hq_ms]
      have hz_lt : z.val < m := ZMod.val_lt z
      nlinarith
    have hlt2 : z.val + m * t2 < q := by
      rw [hq_ms]
      have hz_lt : z.val < m := ZMod.val_lt z
      nlinarith
    have hval := congr_arg ZMod.val heq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    exact Nat.eq_of_mul_eq_mul_left hm_pos (Nat.add_left_cancel hval)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have hmod : x.val % m = z.val := by
      have h1 : ((x.val : ℕ) : ZMod m) = z := by
        rw [← hx, ZMod.castHom_apply, ZMod.cast_eq_val]
      have h2 := congr_arg ZMod.val h1
      rwa [ZMod.val_natCast] at h2
    set t : ℕ := x.val / m
    have hx_decomp : z.val + m * t = x.val := by
      rw [← hmod, add_comm]; exact Nat.div_add_mod x.val m
    have ht_lt : t < s := by
      have hx_lt : x.val < m * s := hq_ms ▸ ZMod.val_lt x
      rw [← hx_decomp] at hx_lt
      exact Nat.lt_of_mul_lt_mul_left (by omega : m * t < m * s)
    refine ⟨t, mem_range.mpr ht_lt, ?_⟩
    rw [hx_decomp, ZMod.natCast_zmod_val]

/-- When `(abar, bbar) ∈ (ZMod m)²` is primitive, `z₁ * abar + z₂ * bbar = 0` has `φ(m)` primitive
solutions in `(ZMod m)²`. -/
private lemma card_primMod2_unit_line {m : ℕ} [NeZero m] {abar bbar : ZMod m}
    (hab : IsUnit abar ∨ IsUnit bbar) :
    #(Finset.univ.filter fun z : ZMod m × ZMod m =>
        PrimMod2 m z ∧ z.1 * abar + z.2 * bbar = 0) = Nat.totient m := by
  set Uset := Finset.univ.filter fun u : ZMod m => IsUnit u
  rw [← card_units_filter_zmod m]
  symm
  by_cases ha : IsUnit abar
  · obtain ⟨ua, hua⟩ := ha
    refine Finset.card_bij (fun (u : ZMod m) _ => (-(u * bbar * ↑ua⁻¹), u)) ?_ ?_ ?_
    · intro u hu
      have hu_unit : IsUnit u := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Or.inr hu_unit, ?_⟩
      calc -(u * bbar * ↑ua⁻¹) * abar + u * bbar
          = -(u * bbar * (↑ua⁻¹ * abar)) + u * bbar := by ring
        _ = 0 := by rw [← hua, Units.inv_mul, mul_one, neg_add_cancel]
    · intro u1 _ u2 _ heq
      exact (Prod.mk.injEq _ _ _ _ |>.mp heq).2
    · rintro ⟨z1, z2⟩ hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨hprim, hlin⟩
      have hz1_eq : z1 = -(z2 * bbar * ↑ua⁻¹) := by
        have h1 : z1 * abar = -(z2 * bbar) := eq_neg_of_add_eq_zero_left hlin
        calc z1 = (z1 * abar) * ↑ua⁻¹ := by rw [← hua, mul_assoc, Units.mul_inv, mul_one]
          _ = -(z2 * bbar * ↑ua⁻¹) := by rw [h1]; ring
      have hz2_unit : IsUnit z2 := by
        rcases hprim with hz1_u | hz2_u
        · rw [hz1_eq] at hz1_u
          have hprod_u : IsUnit (z2 * (bbar * ↑ua⁻¹)) := by
            simpa [mul_assoc] using hz1_u.neg
          exact isUnit_of_mul_isUnit_left hprod_u
        · exact hz2_u
      exact ⟨z2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2_unit⟩, by simp [hz1_eq]⟩
  · have hb : IsUnit bbar := hab.resolve_left ha
    obtain ⟨ub, hub⟩ := hb
    refine Finset.card_bij (fun (u : ZMod m) _ => (u, -(u * abar * ↑ub⁻¹))) ?_ ?_ ?_
    · intro u hu
      have hu_unit : IsUnit u := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Or.inl hu_unit, ?_⟩
      calc u * abar + -(u * abar * ↑ub⁻¹) * bbar
          = u * abar - u * abar * (↑ub⁻¹ * bbar) := by ring
        _ = 0 := by rw [← hub, Units.inv_mul, mul_one, sub_self]
    · intro u1 _ u2 _ heq
      exact (Prod.mk.injEq _ _ _ _ |>.mp heq).1
    · rintro ⟨z1, z2⟩ hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨hprim, hlin⟩
      have hz2_eq : z2 = -(z1 * abar * ↑ub⁻¹) := by
        have h1 : z2 * bbar = -(z1 * abar) := eq_neg_of_add_eq_zero_right hlin
        calc z2 = (z2 * bbar) * ↑ub⁻¹ := by rw [← hub, mul_assoc, Units.mul_inv, mul_one]
          _ = -(z1 * abar * ↑ub⁻¹) := by rw [h1]; ring
      have hz1_unit : IsUnit z1 := by
        rcases hprim with hz1_u | hz2_u
        · exact hz1_u
        · rw [hz2_eq] at hz2_u
          have hprod_u : IsUnit (z1 * (abar * ↑ub⁻¹)) := by
            simpa [mul_assoc] using hz2_u.neg
          exact isUnit_of_mul_isUnit_left hprod_u
      exact ⟨z1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_unit⟩, by simp [hz2_eq]⟩

private lemma one_add_sum_totient_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    1 + (∑ j ∈ Finset.Ico 1 (r + 1), Nat.totient (p ^ j)) = p ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1), ← add_assoc, ih,
      Nat.totient_prime_pow hp (by omega : 0 < r + 1)]
    have hle : p ^ r ≤ p ^ r * (p - 1) + p ^ r := Nat.le_add_left _ _
    calc p ^ r + p ^ r * (p - 1)
        = p ^ r * (1 + (p - 1)) := by ring
      _ = p ^ (r + 1) := by
          have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le hp.pos
          rw [hp1, pow_succ]

/-- Telescoping divisor formula for `# {y ∈ PrimMod2(q) : y₁ a + y₂ b = 0}` (`q = p^k`, `k ≥ 1`). -/
private lemma card_primMod2_line_telescoping {q p k : ℕ} [NeZero q] (hp : p.Prime) (hk : 1 ≤ k)
    (hq : q = p ^ k) (a b : ZMod q) :
    #(Finset.univ.filter fun y : ZMod q × ZMod q =>
        PrimMod2 q y ∧ y.1 * a + y.2 * b = 0) =
      Nat.totient q +
        (∑ j ∈ Finset.Ico 1 k,
          if (p ^ j ∣ a.val ∧ p ^ j ∣ b.val) then Nat.totient q * Nat.totient (p ^ j) else 0) +
        (if (a = 0 ∧ b = 0) then Nat.totient q * p ^ k else 0) := by
  by_cases hab0 : a = 0 ∧ b = 0
  · rcases hab0 with ⟨rfl, rfl⟩
    have hlhs : #(Finset.univ.filter fun y : ZMod q × ZMod q =>
        PrimMod2 q y ∧ y.1 * 0 + y.2 * 0 = 0) = p ^ (2 * k) - p ^ (2 * (k - 1)) := by
      have hsimp : (Finset.univ.filter fun y : ZMod q × ZMod q =>
          PrimMod2 q y ∧ y.1 * 0 + y.2 * 0 = 0) =
          Finset.univ.filter fun y : ZMod q × ZMod q => PrimMod2 q y := by
        ext y; simp
      rw [hsimp]
      exact card_primMod2_all hp hk hq
    rw [hlhs]
    have hsum_all : (∑ j ∈ Finset.Ico 1 k,
        if (p ^ j ∣ (0 : ZMod q).val ∧ p ^ j ∣ (0 : ZMod q).val)
        then Nat.totient q * Nat.totient (p ^ j) else 0) =
        Nat.totient q * (∑ j ∈ Finset.Ico 1 k, Nat.totient (p ^ j)) := by
      rw [ZMod.val_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [dvd_zero]
    rw [hsum_all, if_pos ⟨rfl, rfl⟩]
    have htot_sum : 1 + (∑ j ∈ Finset.Ico 1 k, Nat.totient (p ^ j)) = p ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [hk_eq]
      exact one_add_sum_totient_prime_pow hp (k - 1)
    have hrhs_eq : Nat.totient q + Nat.totient q * (∑ j ∈ Finset.Ico 1 k, Nat.totient (p ^ j)) +
        Nat.totient q * p ^ k = Nat.totient (p ^ k) * (p ^ (k - 1) + p ^ k) := by
      calc Nat.totient q + Nat.totient q * (∑ j ∈ Finset.Ico 1 k, Nat.totient (p ^ j)) +
              Nat.totient q * p ^ k
          = Nat.totient q * ((1 + ∑ j ∈ Finset.Ico 1 k, Nat.totient (p ^ j)) + p ^ k) := by ring
        _ = Nat.totient (p ^ k) * (p ^ (k - 1) + p ^ k) := by rw [htot_sum, hq]
    rw [hrhs_eq, Nat.totient_prime_pow hp (by omega : 0 < k)]
    set a_pow : ℕ := p ^ (k - 1)
    have hpk_split : p ^ k = a_pow * p := by
      dsimp [a_pow]; rw [← pow_succ, Nat.sub_add_cancel hk]
    have h2k : p ^ (2 * k) = (a_pow * p) * (a_pow * p) := by
      rw [← hpk_split, ← pow_add]; congr 1; omega
    have h2k1 : p ^ (2 * (k - 1)) = a_pow * a_pow := by
      dsimp [a_pow]; rw [← pow_add]; congr 1; omega
    rw [h2k, h2k1, hpk_split]
    apply Nat.sub_eq_of_eq_add
    symm
    calc a_pow * (p - 1) * (a_pow + a_pow * p) + a_pow * a_pow
        = a_pow * a_pow * ((p - 1) * (1 + p) + 1) := by ring
      _ = a_pow * a_pow * (p * p) := by
          congr 1
          zify [hp.pos]
          ring
      _ = (a_pow * p) * (a_pow * p) := by ring
  · rw [if_neg hab0, add_zero]
    set g : ℕ := Nat.gcd (p ^ k) (Nat.gcd a.val b.val)
    have hg_dvd : g ∣ p ^ k := Nat.gcd_dvd_left _ _
    obtain ⟨r, hr_le, hg_eq⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
    have hr_lt : r < k := by
      by_contra hge
      have hr_eq : r = k := le_antisymm hr_le (le_of_not_gt hge)
      subst hr_eq
      have hpk_ab : p ^ r ∣ Nat.gcd a.val b.val := hg_eq ▸ Nat.gcd_dvd_right _ _
      have ha0 : a.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt (dvd_trans hpk_ab (Nat.gcd_dvd_left _ _)) (hq ▸ ZMod.val_lt a)
      have hb0 : b.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt (dvd_trans hpk_ab (Nat.gcd_dvd_right _ _)) (hq ▸ ZMod.val_lt b)
      exact hab0 ⟨ZMod.val_injective q (by simpa using ha0),
        ZMod.val_injective q (by simpa using hb0)⟩
    -- Evaluate RHS:
    have hrhs_eval : Nat.totient q +
        (∑ j ∈ Finset.Ico 1 k,
          if (p ^ j ∣ a.val ∧ p ^ j ∣ b.val) then Nat.totient q * Nat.totient (p ^ j) else 0) =
        Nat.totient (p ^ k) * p ^ r := by
      have hcond_iff : ∀ j ∈ Finset.Ico 1 k,
          (p ^ j ∣ a.val ∧ p ^ j ∣ b.val) ↔ j ≤ r := by
        intro j hj
        have hj_le : j ≤ k := (Finset.mem_Ico.mp hj).2.le
        constructor
        · rintro ⟨hja, hjb⟩
          have hj_g : p ^ j ∣ p ^ r :=
            hg_eq ▸ Nat.dvd_gcd (pow_dvd_pow p hj_le) (Nat.dvd_gcd hja hjb)
          exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hj_g
        · intro hjr
          have hpr_ab : p ^ r ∣ Nat.gcd a.val b.val := hg_eq ▸ Nat.gcd_dvd_right _ _
          exact ⟨dvd_trans (pow_dvd_pow p hjr) (dvd_trans hpr_ab (Nat.gcd_dvd_left _ _)),
            dvd_trans (pow_dvd_pow p hjr) (dvd_trans hpr_ab (Nat.gcd_dvd_right _ _))⟩
      have hsum_split : (∑ j ∈ Finset.Ico 1 k,
          if (p ^ j ∣ a.val ∧ p ^ j ∣ b.val) then Nat.totient q * Nat.totient (p ^ j) else 0) =
          Nat.totient q * (∑ j ∈ Finset.Ico 1 (r + 1), Nat.totient (p ^ j)) := by
        have hsub_ico : Finset.Ico 1 (r + 1) ⊆ Finset.Ico 1 k :=
          Finset.Ico_subset_Ico_right (by omega)
        rw [Finset.mul_sum, ← Finset.sum_subset hsub_ico]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hj_in : j ∈ Finset.Ico 1 k := hsub_ico hj
          have hj_le : j ≤ r := by have := (Finset.mem_Ico.mp hj).2; omega
          rw [if_pos ((hcond_iff j hj_in).mpr hj_le)]
        · intro j hj_in hj_not
          have hj_gt : ¬ j ≤ r := by
            intro hle
            exact hj_not (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj_in).1, by omega⟩)
          rw [if_neg (fun h => hj_gt ((hcond_iff j hj_in).mp h))]
      rw [hsum_split, hq]
      calc Nat.totient (p ^ k) + Nat.totient (p ^ k) * (∑ j ∈ Finset.Ico 1 (r + 1), Nat.totient (p ^ j))
          = Nat.totient (p ^ k) * (1 + ∑ j ∈ Finset.Ico 1 (r + 1), Nat.totient (p ^ j)) := by ring
        _ = Nat.totient (p ^ k) * p ^ r := by rw [one_add_sum_totient_prime_pow hp r]
    rw [hrhs_eval]
    -- Evaluate LHS by projecting ZMod q →+* ZMod m for m = p ^ (k - r):
    set m : ℕ := p ^ (k - r)
    have hm_ne : m ≠ 0 := pow_ne_zero (k - r) hp.ne_zero
    let _ : NeZero m := ⟨hm_ne⟩
    have hq_split : q = m * p ^ r := by
      dsimp [m]; rw [hq, ← pow_add, Nat.sub_add_cancel hr_lt.le]
    have hm_dvd_q : m ∣ q := ⟨p ^ r, hq_split⟩
    let π := ZMod.castHom hm_dvd_q (ZMod m)
    have hpr_ab : p ^ r ∣ Nat.gcd a.val b.val := hg_eq ▸ Nat.gcd_dvd_right _ _
    obtain ⟨a0, ha0⟩ := dvd_trans hpr_ab (Nat.gcd_dvd_left _ _)
    obtain ⟨b0, hb0⟩ := dvd_trans hpr_ab (Nat.gcd_dvd_right _ _)
    have hnot_both_p : ¬ (p ∣ a0 ∧ p ∣ b0) := by
      rintro ⟨⟨a1, rfl⟩, ⟨b1, rfl⟩⟩
      have hpr1_a : p ^ (r + 1) ∣ a.val := ⟨a1, by rw [ha0, pow_succ]; ring⟩
      have hpr1_b : p ^ (r + 1) ∣ b.val := ⟨b1, by rw [hb0, pow_succ]; ring⟩
      have hpr1_g : p ^ (r + 1) ∣ p ^ r :=
        hg_eq ▸ Nat.dvd_gcd (pow_dvd_pow p (by omega : r + 1 ≤ k)) (Nat.dvd_gcd hpr1_a hpr1_b)
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpr1_g
      omega
    set abar : ZMod m := (a0 : ZMod m)
    set bbar : ZMod m := (b0 : ZMod m)
    have hab_unit : IsUnit abar ∨ IsUnit bbar := by
      by_contra hnot
      rw [not_or] at hnot
      have h1 : p ∣ abar.val :=
        (nonunit_zmod_iff_prime_dvd hp (by omega : 1 ≤ k - r) rfl abar).mp hnot.1
      have h2 : p ∣ bbar.val :=
        (nonunit_zmod_iff_prime_dvd hp (by omega : 1 ≤ k - r) rfl bbar).mp hnot.2
      have hp_m : p ∣ m := dvd_pow_self p (by omega : k - r ≠ 0)
      have hp_a0 : p ∣ a0 := by
        have hmod : abar.val = a0 % m := by dsimp [abar]; rw [ZMod.val_natCast]
        rw [hmod] at h1
        have hdecomp := (Nat.div_add_mod a0 m).symm
        rw [hdecomp]
        exact dvd_add (dvd_mul_of_dvd_left hp_m _) h1
      have hp_b0 : p ∣ b0 := by
        have hmod : bbar.val = b0 % m := by dsimp [bbar]; rw [ZMod.val_natCast]
        rw [hmod] at h2
        have hdecomp := (Nat.div_add_mod b0 m).symm
        rw [hdecomp]
        exact dvd_add (dvd_mul_of_dvd_left hp_m _) h2
      exact hnot_both_p ⟨hp_a0, hp_b0⟩
    have hprim_iff : ∀ y : ZMod q × ZMod q, PrimMod2 q y ↔ PrimMod2 m (π y.1, π y.2) := by
      intro ⟨y1, y2⟩
      have hunit_iff : ∀ z : ZMod q, IsUnit z ↔ IsUnit (π z) := by
        intro z
        rw [← not_iff_not, nonunit_zmod_iff_prime_dvd hp hk hq z,
          nonunit_zmod_iff_prime_dvd hp (by omega : 1 ≤ k - r) rfl (π z)]
        have hπ_val : (π z).val = z.val % m := by
          change (ZMod.cast z : ZMod m).val = z.val % m
          rw [ZMod.cast_eq_val, ZMod.val_natCast]
        rw [hπ_val]
        have hp_m : p ∣ m := dvd_pow_self p (by omega : k - r ≠ 0)
        constructor
        · intro hpz
          have h1 : p ∣ m * (z.val / m) := dvd_mul_of_dvd_left hp_m _
          have h2 : m * (z.val / m) + z.val % m = z.val := Nat.div_add_mod z.val m
          rw [← h2] at hpz
          exact (Nat.dvd_add_right h1).mp hpz
        · intro hpm
          rw [← Nat.div_add_mod z.val m]
          exact dvd_add (dvd_mul_of_dvd_left hp_m _) hpm
      simp only [PrimMod2, hunit_iff]
    have hlin_iff : ∀ y : ZMod q × ZMod q,
        y.1 * a + y.2 * b = 0 ↔ (π y.1) * abar + (π y.2) * bbar = 0 := by
      intro ⟨y1, y2⟩
      have h1 : y1 * a + y2 * b = 0 ↔ q ∣ y1.val * a.val + y2.val * b.val := by
        have hcast : y1 * a + y2 * b =
            (((y1.val * a.val + y2.val * b.val : ℕ) : ℤ) : ZMod q) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
        rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]
      have h2 : (π y1) * abar + (π y2) * bbar = 0 ↔ m ∣ y1.val * a0 + y2.val * b0 := by
        have hcast_eq : (π y1) * abar + (π y2) * bbar =
            (((y1.val * a0 + y2.val * b0 : ℕ) : ℤ) : ZMod m) := by
          dsimp [π, abar, bbar]
          simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
          push_cast; rfl
        rw [hcast_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]
      refine h1.trans (Iff.trans ?_ h2.symm)
      conv_lhs => arg 1; rw [hq_split]
      rw [ha0, hb0]
      have hpull : y1.val * (p ^ r * a0) + y2.val * (p ^ r * b0) =
          (y1.val * a0 + y2.val * b0) * p ^ r := by ring
      rw [hpull]
      exact mul_dvd_mul_iff_right (pow_ne_zero r hp.ne_zero)
    set Bset := Finset.univ.filter fun z : ZMod m × ZMod m =>
      PrimMod2 m z ∧ z.1 * abar + z.2 * bbar = 0
    have hB_card : #Bset = Nat.totient m := card_primMod2_unit_line hab_unit
    have hfiber_sum :
        #(Finset.univ.filter fun y : ZMod q × ZMod q =>
            PrimMod2 q y ∧ y.1 * a + y.2 * b = 0) =
          ∑ z ∈ Bset, #(Finset.univ.filter fun y : ZMod q × ZMod q => (π y.1, π y.2) = z) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, Bset, hprim_iff y, hlin_iff y]
        exact ⟨fun h => ⟨(π y.1, π y.2), h, rfl⟩, fun ⟨z, hz, heq⟩ => by subst heq; exact hz⟩
      · intro z1 _ z2 _ hne
        rw [Function.onFun, disjoint_left]
        intro y hy1 hy2
        simp only [mem_filter, mem_univ, true_and] at hy1 hy2
        exact hne (hy1.symm.trans hy2)
    have hfiber_each : ∀ z : ZMod m × ZMod m,
        #(Finset.univ.filter fun y : ZMod q × ZMod q => (π y.1, π y.2) = z) = p ^ (2 * r) := by
      rintro ⟨z1, z2⟩
      have hprod_eq : (Finset.univ.filter fun y : ZMod q × ZMod q => (π y.1, π y.2) = (z1, z2)) =
          (Finset.univ.filter fun x : ZMod q => π x = z1) ×ˢ
            (Finset.univ.filter fun x : ZMod q => π x = z2) := by
        ext ⟨y1, y2⟩; simp [Prod.mk.injEq]
      rw [hprod_eq, Finset.card_product,
        card_zmod_castHom_fiber hm_dvd_q hq_split z1,
        card_zmod_castHom_fiber hm_dvd_q hq_split z2, ← pow_add]
      congr 1; omega
    rw [hfiber_sum]
    simp_rw [hfiber_each]
    rw [Finset.sum_const, smul_eq_mul, hB_card]
    dsimp [m]
    rw [Nat.totient_prime_pow hp (by omega : 0 < k - r),
      Nat.totient_prime_pow hp (by omega : 0 < k)]
    calc p ^ (k - r - 1) * (p - 1) * p ^ (2 * r)
        = (p ^ (k - r - 1) * p ^ r) * (p - 1) * p ^ r := by
          have : p ^ (2 * r) = p ^ r * p ^ r := by rw [← pow_add]; congr 1; omega
          rw [this]; ring
      _ = p ^ (k - 1) * (p - 1) * p ^ r := by
          rw [← pow_add]
          have hexp : k - r - 1 + r = k - 1 := by omega
          rw [hexp]

/-- Reduction fiber count on `PrimMod3(q)` onto the mod-`p^j` blow-up center (`1 ≤ j ≤ k`). -/
private lemma card_primMod3_blowup_div {q p k j : ℕ} [NeZero q] (d : ℤ) (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hq : q = p ^ k) :
    #(Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
        PrimMod3 q x ∧
          p ^ j ∣ (x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2).val ∧
          p ^ j ∣ (x.2.2 * (x.1 - x.2.1)).val) =
      p ^ (3 * (k - j)) * (Nat.totient (p ^ j) * (2 + nuMod d (p ^ j))) := by
  have hk1 : 1 ≤ k := le_trans hj1 hjk
  set m : ℕ := p ^ j
  have hm_ne : m ≠ 0 := pow_ne_zero j hp.ne_zero
  let _ : NeZero m := ⟨hm_ne⟩
  have hq_split : q = m * p ^ (k - j) := by
    dsimp [m]; rw [hq, ← pow_add, Nat.add_sub_of_le hjk]
  have hm_dvd_q : m ∣ q := ⟨p ^ (k - j), hq_split⟩
  let π := ZMod.castHom hm_dvd_q (ZMod m)
  have hunit_iff : ∀ z : ZMod q, IsUnit z ↔ IsUnit (π z) := by
    intro z
    rw [← not_iff_not, nonunit_zmod_iff_prime_dvd hp hk1 hq z,
      nonunit_zmod_iff_prime_dvd hp hj1 rfl (π z)]
    have hπ_val : (π z).val = z.val % m := by
      change (ZMod.cast z : ZMod m).val = z.val % m
      rw [ZMod.cast_eq_val, ZMod.val_natCast]
    rw [hπ_val]
    have hp_m : p ∣ m := dvd_pow_self p (by omega : j ≠ 0)
    constructor
    · intro hpz
      have h1 : p ∣ m * (z.val / m) := dvd_mul_of_dvd_left hp_m _
      have h2 : m * (z.val / m) + z.val % m = z.val := Nat.div_add_mod z.val m
      rw [← h2] at hpz
      exact (Nat.dvd_add_right h1).mp hpz
    · intro hpm
      rw [← Nat.div_add_mod z.val m]
      exact dvd_add (dvd_mul_of_dvd_left hp_m _) hpm
  have hdvd_iff : ∀ z : ZMod q, m ∣ z.val ↔ π z = 0 := by
    intro z
    have hπ_cast : π z = (((z.val : ℕ) : ℤ) : ZMod m) := by
      dsimp [π]; simp only [ZMod.castHom_apply, ZMod.cast_eq_val]; push_cast; rfl
    rw [hπ_cast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]
  set M_m := Finset.univ.filter fun z : ZMod m × ZMod m × ZMod m =>
    PrimMod3 m z ∧
      z.1 * z.2.1 - (d : ZMod m) * z.2.2 ^ 2 = 0 ∧
      z.2.2 * (z.1 - z.2.1) = 0
  have hMm_card : #M_m = Nat.totient (p ^ j) * (2 + nuMod d (p ^ j)) := by
    simpa [M_m, m] using card_blowupCenter_aux d hp hj1 (rfl : m = p ^ j)
  have hfiber_sum :
      #(Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
          PrimMod3 q x ∧
            m ∣ (x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2).val ∧
            m ∣ (x.2.2 * (x.1 - x.2.1)).val) =
        ∑ z ∈ M_m,
          #(Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
              (π x.1, π x.2.1, π x.2.2) = z) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨x0, x1, x2⟩
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, PrimMod3, hunit_iff, hdvd_iff,
        map_sub, map_mul, map_pow, map_intCast]
      constructor
      · intro h
        exact ⟨(π x0, π x1, π x2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · rintro ⟨z, hz, heq⟩
        have heq' : (π x0, π x1, π x2) = z := (Finset.mem_filter.mp heq).2
        subst heq'
        exact (Finset.mem_filter.mp hz).2
    · intro z1 _ z2 _ hne
      rw [Function.onFun, disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter, mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  have hfiber_each : ∀ z : ZMod m × ZMod m × ZMod m,
      #(Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
          (π x.1, π x.2.1, π x.2.2) = z) = p ^ (3 * (k - j)) := by
    rintro ⟨z0, z1, z2⟩
    have hprod_eq : (Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
        (π x.1, π x.2.1, π x.2.2) = (z0, z1, z2)) =
        (Finset.univ.filter fun x : ZMod q => π x = z0) ×ˢ
          ((Finset.univ.filter fun x : ZMod q => π x = z1) ×ˢ
            (Finset.univ.filter fun x : ZMod q => π x = z2)) := by
      ext ⟨x0, x1, x2⟩; simp [Prod.mk.injEq]
    rw [hprod_eq, Finset.card_product, Finset.card_product,
      card_zmod_castHom_fiber hm_dvd_q hq_split z0,
      card_zmod_castHom_fiber hm_dvd_q hq_split z1,
      card_zmod_castHom_fiber hm_dvd_q hq_split z2, ← pow_add, ← pow_add]
    congr 1; omega
  dsimp [m] at hfiber_sum
  rw [hfiber_sum]
  simp_rw [hfiber_each]
  rw [Finset.sum_const, smul_eq_mul, hMm_card, mul_comm]

private lemma geom_two_sum_prime_pow {p k : ℕ} (hp_ne : (p : ℝ) ≠ 0) (hk : 1 ≤ k) :
    (1 - (p : ℝ)⁻¹) * (∑ j ∈ Finset.Ico 1 k, (2 : ℝ) / (p : ℝ) ^ j) +
      (2 : ℝ) / (p : ℝ) ^ k = 2 / (p : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, mul_add]
    have hstep : (1 - (p : ℝ)⁻¹) * ((2 : ℝ) / (p : ℝ) ^ m) + (2 : ℝ) / (p : ℝ) ^ (m + 1) =
        (2 : ℝ) / (p : ℝ) ^ m := by
      rw [pow_succ]; field_simp [hp_ne]; ring
    linarith

private lemma castHom_eq_zero_of_nonunit {q p k : ℕ} [NeZero q] (hp : p.Prime) (hk : 1 ≤ k)
    (hq : q = p ^ k) (hpq : p ∣ q) {z : ZMod q} (hz : ¬ IsUnit z) :
    ZMod.castHom hpq (ZMod p) z = 0 := by
  obtain ⟨t, ht⟩ := (nonunit_zmod_iff_prime_dvd hp hk hq z).mp hz
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [map_natCast, ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma unimodularMod3_prime_pow_iff_primMod3 {q p k : ℕ} [NeZero q] (hp : p.Prime)
    (hk : 1 ≤ k) (hq : q = p ^ k) (x : ZMod q × ZMod q × ZMod q) :
    UnimodularMod3 q x ↔ PrimMod3 q x := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra hnot
    simp only [PrimMod3, not_or] at hnot
    rcases hnot with ⟨hx0, hx1, hx2⟩
    have hpq : p ∣ q := by rw [hq]; exact dvd_pow_self p (by omega)
    have hmap := congr_arg (ZMod.castHom hpq (ZMod p)) ha
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_one,
      castHom_eq_zero_of_nonunit hp hk hq hpq hx0,
      castHom_eq_zero_of_nonunit hp hk hq hpq hx1,
      castHom_eq_zero_of_nonunit hp hk hq hpq hx2] at hmap
    simp only [mul_zero, add_zero] at hmap
    let _ : Fact (1 < p) := ⟨hp.one_lt⟩
    exact zero_ne_one hmap
  · rintro (h0 | h1 | h2)
    · obtain ⟨u, hu⟩ := h0
      exact ⟨((↑u⁻¹ : ZMod q), 0, 0), by simp [← hu]⟩
    · obtain ⟨u, hu⟩ := h1
      exact ⟨(0, (↑u⁻¹ : ZMod q), 0), by simp [← hu]⟩
    · obtain ⟨u, hu⟩ := h2
      exact ⟨(0, 0, (↑u⁻¹ : ZMod q)), by simp [← hu]⟩

private lemma unimodularMod2_prime_pow_iff_primMod2 {q p k : ℕ} [NeZero q] (hp : p.Prime)
    (hk : 1 ≤ k) (hq : q = p ^ k) (y : ZMod q × ZMod q) :
    UnimodularMod2 q y ↔ PrimMod2 q y := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra hnot
    simp only [PrimMod2, not_or] at hnot
    rcases hnot with ⟨hy0, hy1⟩
    have hpq : p ∣ q := by rw [hq]; exact dvd_pow_self p (by omega)
    have hmap := congr_arg (ZMod.castHom hpq (ZMod p)) ha
    rw [map_add, map_mul, map_mul, map_one,
      castHom_eq_zero_of_nonunit hp hk hq hpq hy0,
      castHom_eq_zero_of_nonunit hp hk hq hpq hy1] at hmap
    simp only [mul_zero, add_zero] at hmap
    let _ : Fact (1 < p) := ⟨hp.one_lt⟩
    exact zero_ne_one hmap
  · rintro (h0 | h1)
    · obtain ⟨u, hu⟩ := h0
      exact ⟨((↑u⁻¹ : ZMod q), 0), by simp [← hu]⟩
    · obtain ⟨u, hu⟩ := h1
      exact ⟨(0, (↑u⁻¹ : ZMod q)), by simp [← hu]⟩

/-- Exact finite-`k` identity for `f_S(p^k) / p^{2k}`, formalizing an explicit specialization of
Heath-Brown and Loughran (`arXiv:2506.02829`, Lemma 2.12, substituting `f_M(p^j) = 2 + ν_d(p^j)`)
uniformly for every prime `p` (including `p = 2` and `p ∣ d`) and every `k ≥ 1`. -/
theorem fS_prime_pow_div_eq (d : ℤ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    fS d (p ^ k) / ((p : ℝ) ^ (2 * k)) =
      1 + 3 / (p : ℝ) + 1 / (p : ℝ) ^ 2 +
        (1 - (p : ℝ)⁻¹) * (∑ j ∈ Finset.Ico 1 k, (nuMod d (p ^ j) : ℝ) / (p : ℝ) ^ j) +
        (nuMod d (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  set q : ℕ := p ^ k
  have hq_ne : q ≠ 0 := pow_ne_zero k hp.ne_zero
  have hcard_pts : #(localSurfacePts d q) =
      letI : NeZero q := ⟨hq_ne⟩
      Nat.totient q * (p ^ (3 * k) - p ^ (3 * (k - 1))) +
        (∑ j ∈ Finset.Ico 1 k,
          Nat.totient q * Nat.totient (p ^ j) *
            (p ^ (3 * (k - j)) * (Nat.totient (p ^ j) * (2 + nuMod d (p ^ j))))) +
        Nat.totient q * p ^ k * (Nat.totient (p ^ k) * (2 + nuMod d (p ^ k))) := by
    unfold localSurfacePts
    rw [dif_neg hq_ne]
    let _ : NeZero q := ⟨hq_ne⟩
    simp_rw [unimodularMod3_prime_pow_iff_primMod3 hp hk (rfl : q = p ^ k),
      unimodularMod2_prime_pow_iff_primMod2 hp hk (rfl : q = p ^ k)]
    set Xset := Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q => PrimMod3 q x
    have hfubini :
        #(Finset.univ.filter fun pair : (ZMod q × ZMod q × ZMod q) × (ZMod q × ZMod q) =>
            PrimMod3 q pair.1 ∧ PrimMod2 q pair.2 ∧
              pair.2.1 * (pair.1.1 * pair.1.2.1 - (d : ZMod q) * pair.1.2.2 ^ 2) +
                pair.2.2 * (pair.1.2.2 * (pair.1.1 - pair.1.2.1)) = 0) =
          ∑ x ∈ Xset,
            #(Finset.univ.filter fun y : ZMod q × ZMod q =>
                PrimMod2 q y ∧
                  y.1 * (x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2) +
                    y.2 * (x.2.2 * (x.1 - x.2.1)) = 0) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun pair _ => ⟨pair.1, pair.2⟩) ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        simp only [mem_filter, mem_univ, true_and] at h
        simp only [mem_sigma, Xset, mem_filter, mem_univ, true_and]
        exact ⟨h.1, h.2.1, h.2.2⟩
      · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨rfl, heq2⟩
        rw [heq_eq_eq] at heq2
        subst heq2; rfl
      · rintro ⟨x, y⟩ h
        simp only [mem_sigma, Xset, mem_filter, mem_univ, true_and] at h
        refine ⟨(x, y), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨h.1, h.2.1, h.2.2⟩
    rw [hfubini]
    simp_rw [card_primMod2_line_telescoping hp hk (rfl : q = p ^ k)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_comm #Xset (Nat.totient q), card_primMod3_all hp hk (rfl : q = p ^ k)]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Ico.mp hj).2.le
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm _ (Nat.totient q * _)]
      congr 1
      have hfilt_eq : (Xset.filter fun x =>
          p ^ j ∣ (x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2).val ∧
            p ^ j ∣ (x.2.2 * (x.1 - x.2.1)).val) =
          Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
            PrimMod3 q x ∧
              p ^ j ∣ (x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2).val ∧
              p ^ j ∣ (x.2.2 * (x.1 - x.2.1)).val := by
        ext x; simp [Xset, and_assoc]
      rw [hfilt_eq]
      exact card_primMod3_blowup_div d hp hj1 hjk rfl
    · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm _ (Nat.totient q * _)]
      congr 1
      have hfilt_k : (Xset.filter fun x =>
          x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2 = 0 ∧
            x.2.2 * (x.1 - x.2.1) = 0) =
          Finset.univ.filter fun x : ZMod q × ZMod q × ZMod q =>
            PrimMod3 q x ∧
              x.1 * x.2.1 - (d : ZMod q) * x.2.2 ^ 2 = 0 ∧
              x.2.2 * (x.1 - x.2.1) = 0 := by
        ext x; simp [Xset, and_assoc]
      rw [hfilt_k]
      simpa [q] using card_blowupCenter_aux d hp hk (rfl : q = p ^ k)
  -- Now divide by φ(p^k)^2 * p^(2k) in ℝ!
  unfold fS
  change (((Nat.totient q : ℝ) ^ 2)⁻¹ * (#(localSurfacePts d q) : ℝ)) / ((p : ℝ) ^ (2 * k)) = _
  rw [hcard_pts]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have htot_q_real : (Nat.totient q : ℝ) = (p : ℝ) ^ k * (1 - (p : ℝ)⁻¹) := by
    dsimp [q]
    rw [Nat.totient_prime_pow hp (by omega : 0 < k), Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.pos, Nat.cast_one]
    have hpk_split : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpk_split]; field_simp [hp_ne]
  have htot_q_ne : (Nat.totient q : ℝ) ≠ 0 := by
    rw [htot_q_real]
    have : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp_ne]
    rw [this]; positivity
  have h3k_le : p ^ (3 * (k - 1)) ≤ p ^ (3 * k) := Nat.pow_le_pow_right hp.pos (by omega)
  push_cast [h3k_le]
  have hterm0 : ((Nat.totient q : ℝ) * ((p : ℝ) ^ (3 * k) - (p : ℝ) ^ (3 * (k - 1)))) /
      ((Nat.totient q : ℝ) ^ 2 * (p : ℝ) ^ (2 * k)) =
      1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
    have hcancel : ((Nat.totient q : ℝ) * ((p : ℝ) ^ (3 * k) - (p : ℝ) ^ (3 * (k - 1)))) /
        ((Nat.totient q : ℝ) ^ 2 * (p : ℝ) ^ (2 * k)) =
        ((p : ℝ) ^ (3 * k) - (p : ℝ) ^ (3 * (k - 1))) /
          ((Nat.totient q : ℝ) * (p : ℝ) ^ (2 * k)) := by
      field_simp [htot_q_ne, hp_ne]
    rw [hcancel, htot_q_real]
    have h3k_eq : (p : ℝ) ^ (3 * k) = (p : ℝ) ^ (3 * (k - 1)) * (p : ℝ) ^ 3 := by
      rw [← pow_add]; congr 1; omega
    have hdenom_eq : (p : ℝ) ^ k * (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (2 * k) =
        (p : ℝ) ^ (3 * (k - 1)) * ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
      have hk2k : (p : ℝ) ^ k * (p : ℝ) ^ (2 * k) = (p : ℝ) ^ (3 * k) := by
        rw [← pow_add]; congr 1; omega
      calc (p : ℝ) ^ k * (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (2 * k)
          = ((p : ℝ) ^ k * (p : ℝ) ^ (2 * k)) * (1 - (p : ℝ)⁻¹) := by ring
        _ = (p : ℝ) ^ (3 * (k - 1)) * ((p : ℝ) ^ 3 * (1 - (p : ℝ)⁻¹)) := by rw [hk2k, h3k_eq]; ring
        _ = (p : ℝ) ^ (3 * (k - 1)) * ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
            congr 1; field_simp [hp_ne]
    rw [h3k_eq, hdenom_eq]
    have hp3k1_ne : (p : ℝ) ^ (3 * (k - 1)) ≠ 0 := pow_ne_zero _ hp_ne
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
    field_simp [hp3k1_ne, hp_ne, hp1_ne]
    ring
  have hterm_j : ∀ j ∈ Finset.Ico 1 k,
      ((Nat.totient q : ℝ) * (Nat.totient (p ^ j) : ℝ) *
        ((p : ℝ) ^ (3 * (k - j)) * ((Nat.totient (p ^ j) : ℝ) * (2 + (nuMod d (p ^ j) : ℝ))))) /
        ((Nat.totient q : ℝ) ^ 2 * (p : ℝ) ^ (2 * k)) =
      (1 - (p : ℝ)⁻¹) * ((2 + (nuMod d (p ^ j) : ℝ)) / (p : ℝ) ^ j) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Ico.mp hj).2.le
    have htot_j : (Nat.totient (p ^ j) : ℝ) = (p : ℝ) ^ j * (1 - (p : ℝ)⁻¹) := by
      rw [Nat.totient_prime_pow hp (by omega : 0 < j), Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hp.pos, Nat.cast_one]
      have hpj_split : (p : ℝ) ^ j = (p : ℝ) ^ (j - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hj1]
      rw [hpj_split]; field_simp [hp_ne]
    have hcancel :
        ((Nat.totient q : ℝ) * (Nat.totient (p ^ j) : ℝ) *
          ((p : ℝ) ^ (3 * (k - j)) * ((Nat.totient (p ^ j) : ℝ) * (2 + (nuMod d (p ^ j) : ℝ))))) /
          ((Nat.totient q : ℝ) ^ 2 * (p : ℝ) ^ (2 * k)) =
        ((Nat.totient (p ^ j) : ℝ) ^ 2 * (p : ℝ) ^ (3 * (k - j)) * (2 + (nuMod d (p ^ j) : ℝ))) /
          ((Nat.totient q : ℝ) * (p : ℝ) ^ (2 * k)) := by
      field_simp [htot_q_ne, hp_ne]
    rw [hcancel, htot_j, htot_q_real]
    have h1mp_ne : 1 - (p : ℝ)⁻¹ ≠ 0 := by
      have : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp_ne]
      rw [this]; exact div_ne_zero hp1_pos.ne' hp_ne
    have hpow_num : ((p : ℝ) ^ j) ^ 2 * (p : ℝ) ^ (3 * (k - j)) * (p : ℝ) ^ j =
        (p : ℝ) ^ k * (p : ℝ) ^ (2 * k) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    apply div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero k hp_ne) h1mp_ne)
      (pow_ne_zero (2 * k) hp_ne)) |>.mpr
    have hrhs_rew : (1 - (p : ℝ)⁻¹) * ((2 + (nuMod d (p ^ j) : ℝ)) / (p : ℝ) ^ j) *
        ((p : ℝ) ^ k * (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (2 * k)) =
        (1 - (p : ℝ)⁻¹) ^ 2 * (2 + (nuMod d (p ^ j) : ℝ)) *
          (((p : ℝ) ^ k * (p : ℝ) ^ (2 * k)) / (p : ℝ) ^ j) := by ring
    rw [hrhs_rew, ← hpow_num, mul_div_cancel_right₀ _ (pow_ne_zero j hp_ne)]
    ring
  have hterm_k :
      ((Nat.totient q : ℝ) * (p : ℝ) ^ k * ((Nat.totient (p ^ k) : ℝ) * (2 + (nuMod d (p ^ k) : ℝ)))) /
        ((Nat.totient q : ℝ) ^ 2 * (p : ℝ) ^ (2 * k)) =
      (2 + (nuMod d (p ^ k) : ℝ)) / (p : ℝ) ^ k := by
    change ((Nat.totient q : ℝ) * (p : ℝ) ^ k * ((Nat.totient q : ℝ) * (2 + (nuMod d (p ^ k) : ℝ)))) /
      ((Nat.totient q : ℝ) ^ 2 * (p : ℝ) ^ (2 * k)) = _
    have h2k_eq : (p : ℝ) ^ (2 * k) = (p : ℝ) ^ k * (p : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [h2k_eq]
    field_simp [htot_q_ne, hp_ne]
  have hgeom2 : (1 - (p : ℝ)⁻¹) * (∑ j ∈ Finset.Ico 1 k, (2 : ℝ) / (p : ℝ) ^ j) +
      (2 : ℝ) / (p : ℝ) ^ k = 2 / (p : ℝ) := geom_two_sum_prime_pow hp_ne hk
  have hdiv_dist : (((Nat.totient q : ℝ) ^ 2)⁻¹ *
      ((Nat.totient q : ℝ) * ((p : ℝ) ^ (3 * k) - (p : ℝ) ^ (3 * (k - 1))) +
        (∑ x ∈ Finset.Ico 1 k,
          (Nat.totient q : ℝ) * (Nat.totient (p ^ x) : ℝ) *
            ((p : ℝ) ^ (3 * (k - x)) * ((Nat.totient (p ^ x) : ℝ) * (2 + (nuMod d (p ^ x) : ℝ))))) +
        (Nat.totient q : ℝ) * (p : ℝ) ^ k * ((Nat.totient (p ^ k) : ℝ) * (2 + (nuMod d (p ^ k) : ℝ))))) /
      (p : ℝ) ^ (2 * k) =
      ((Nat.totient q : ℝ) * ((p : ℝ) ^ (3 * k) - (p : ℝ) ^ (3 * (k - 1)))) /
        ((Nat.totient q : ℝ) ^ 2 * (p : ℝ) ^ (2 * k)) +
      (∑ j ∈ Finset.Ico 1 k,
        ((Nat.totient q : ℝ) * (Nat.totient (p ^ j) : ℝ) *
          ((p : ℝ) ^ (3 * (k - j)) * ((Nat.totient (p ^ j) : ℝ) * (2 + (nuMod d (p ^ j) : ℝ))))) /
          ((Nat.totient q : ℝ) ^ 2 * (p : ℝ) ^ (2 * k))) +
      ((Nat.totient q : ℝ) * (p : ℝ) ^ k * ((Nat.totient (p ^ k) : ℝ) * (2 + (nuMod d (p ^ k) : ℝ)))) /
        ((Nat.totient q : ℝ) ^ 2 * (p : ℝ) ^ (2 * k)) := by
    rw [inv_mul_eq_div, div_div, add_div, add_div, Finset.sum_div]
  rw [hdiv_dist, hterm0, Finset.sum_congr rfl hterm_j, hterm_k]
  have hsplit_sum : (∑ j ∈ Finset.Ico 1 k, (1 - (p : ℝ)⁻¹) * ((2 + (nuMod d (p ^ j) : ℝ)) / (p : ℝ) ^ j)) =
      (1 - (p : ℝ)⁻¹) * (∑ j ∈ Finset.Ico 1 k, (2 : ℝ) / (p : ℝ) ^ j) +
        (1 - (p : ℝ)⁻¹) * (∑ j ∈ Finset.Ico 1 k, (nuMod d (p ^ j) : ℝ) / (p : ℝ) ^ j) := by
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit_sum]
  have hlast_split : (2 + (nuMod d (p ^ k) : ℝ)) / (p : ℝ) ^ k =
      (2 : ℝ) / (p : ℝ) ^ k + (nuMod d (p ^ k) : ℝ) / (p : ℝ) ^ k := add_div _ _ _
  rw [hlast_split]
  dsimp only [q]
  have h123 : 1 / (p : ℝ) + 2 / (p : ℝ) = 3 / (p : ℝ) := by ring
  linarith

/-! ### Convergence, Series Representation, and Strict Positivity of `tauAdic d p` -/

lemma summable_nuMod_div_pow {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) :
    Summable fun j : ℕ => (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1) := by
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hp_inv_nn : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hgeom : Summable fun j : ℕ => (4 * d.natAbs : ℝ) * ((p : ℝ)⁻¹ ^ (j + 1)) :=
    ((summable_geometric_of_lt_one hp_inv_nn hp_inv_lt1).comp_injective
      (fun a b h => Nat.succ.inj h)).mul_left _
  refine hgeom.of_nonneg_of_le (fun j => by positivity) fun j => ?_
  have hle : (nuMod d (p ^ (j + 1)) : ℝ) ≤ (4 * d.natAbs : ℝ) := by
    exact_mod_cast nuMod_prime_pow_le hd hp (j + 1)
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

theorem tendsto_tauAdic {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun k : ℕ => (1 - (p : ℝ)⁻¹) ^ 4 * (fS d (p ^ k) / ((p : ℝ) ^ (2 * k))))
      atTop
      (𝓝 ((1 - (p : ℝ)⁻¹) ^ 4 *
        (1 + 3 / (p : ℝ) + 1 / (p : ℝ) ^ 2 +
          (1 - (p : ℝ)⁻¹) * ∑' j : ℕ, (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1)))) := by
  have hsum := (summable_nuMod_div_pow hd hp).hasSum.tendsto_sum_nat
  have hshift : Tendsto (fun k : ℕ => ∑ j ∈ Finset.Ico 1 k, (nuMod d (p ^ j) : ℝ) / (p : ℝ) ^ j)
      atTop (𝓝 (∑' j : ℕ, (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1))) := by
    have hcomp : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (k - 1),
        (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1)) atTop
        (𝓝 (∑' j : ℕ, (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1))) :=
      hsum.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.sub_le_sub_right h 1)
        fun n => ⟨n + 1, by omega⟩)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hbij : ∑ j ∈ Finset.range (k - 1), (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1) =
        ∑ j ∈ Finset.Ico 1 k, (nuMod d (p ^ j) : ℝ) / (p : ℝ) ^ j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j1 _ j2 _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    exact hbij
  have hrem_zero : Tendsto (fun k : ℕ => (nuMod d (p ^ k) : ℝ) / (p : ℝ) ^ k) atTop (𝓝 0) := by
    have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hgeom0 : Tendsto (fun k : ℕ => (4 * d.natAbs : ℝ) * (p : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_inv_lt1).const_mul
        (4 * d.natAbs : ℝ)
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hgeom0
    have hle : (nuMod d (p ^ k) : ℝ) ≤ (4 * d.natAbs : ℝ) := by
      exact_mod_cast nuMod_prime_pow_le hd hp k
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hinner :=
    (((tendsto_const_nhds (x := 1 + 3 / (p : ℝ) + 1 / (p : ℝ) ^ 2)).add
      (hshift.const_mul (1 - (p : ℝ)⁻¹))).add hrem_zero).const_mul ((1 - (p : ℝ)⁻¹) ^ 4)
  rw [add_zero] at hinner
  refine hinner.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [fS_prime_pow_div_eq d hp hk]

theorem tauAdic_eq_series {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) :
    tauAdic d p =
      (1 - (p : ℝ)⁻¹) ^ 4 *
        (1 + 3 / (p : ℝ) + 1 / (p : ℝ) ^ 2 +
          (1 - (p : ℝ)⁻¹) * ∑' j : ℕ, (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1)) :=
  (tendsto_tauAdic hd hp).limUnder_eq

theorem tauAdic_pos {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) :
    0 < tauAdic d p := by
  rw [tauAdic_eq_series hd hp]
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h1mp_pos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hp_inv_lt1
  have htsum_nn : 0 ≤ ∑' j : ℕ, (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1) :=
    tsum_nonneg fun j => by positivity
  positivity

/-- Exact local torsor Euler-factor telescoping identity for every prime `p`:
`(1 - p⁻¹)³ · ((δ₀₀₀ - δ₀₀₁) + 2 (p - 1)⁻¹ δ₁₀₀ + ∑'_{c ≥ 1} p^c (δ₀₀_c - δ₀₀_{c+1})) = τ_p(S_d)`. -/
theorem torsorEulerFactor_eq_tauAdic {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) :
    let δ000 : ℝ := (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)
    let δ100 : ℝ := (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)
    let δ00 : ℕ → ℝ := fun c => (1 - (p : ℝ)⁻¹) * ((nuMod d (p ^ c) : ℝ) / ((p : ℝ) ^ (2 * c)))
    Summable (fun c : ℕ => (p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2))) ∧
      (1 - (p : ℝ)⁻¹) ^ 3 *
        ((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100 +
          ∑' c : ℕ, (p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2))) =
      tauAdic d p := by
  intro δ000 δ100 δ00
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  -- Finite-K partial sum identity
  have hfin : ∀ K : ℕ,
      (1 - (p : ℝ)⁻¹) ^ 3 *
        ((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100 +
          ∑ c ∈ Finset.range K, (p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2))) =
      (1 - (p : ℝ)⁻¹) ^ 4 *
        (1 + 3 / (p : ℝ) + 1 / (p : ℝ) ^ 2 +
          (1 - (p : ℝ)⁻¹) * ∑ c ∈ Finset.range K, (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ (c + 1)) -
      (1 - (p : ℝ)⁻¹) ^ 3 * ((p : ℝ) ^ K * δ00 (K + 1)) := by
    intro K
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_zero, pow_zero, one_mul]
      dsimp [δ000, δ100]
      field_simp [hp_ne, hp1_ne]
      ring
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hlin :
          (1 - (p : ℝ)⁻¹) ^ 3 *
            ((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100 +
              ((∑ c ∈ Finset.range K, (p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2))) +
                (p : ℝ) ^ (K + 1) * (δ00 (K + 1) - δ00 (K + 2)))) =
          (1 - (p : ℝ)⁻¹) ^ 3 *
            ((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100 +
              ∑ c ∈ Finset.range K, (p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2))) +
            (1 - (p : ℝ)⁻¹) ^ 3 * ((p : ℝ) ^ (K + 1) * (δ00 (K + 1) - δ00 (K + 2))) := by ring
      rw [hlin, ih]
      have hstep :
          -(1 - (p : ℝ)⁻¹) ^ 3 * ((p : ℝ) ^ K * δ00 (K + 1)) +
            (1 - (p : ℝ)⁻¹) ^ 3 * ((p : ℝ) ^ (K + 1) * (δ00 (K + 1) - δ00 (K + 2))) =
          (1 - (p : ℝ)⁻¹) ^ 4 * ((1 - (p : ℝ)⁻¹) *
            ((nuMod d (p ^ (K + 1)) : ℝ) / (p : ℝ) ^ (K + 1))) -
            (1 - (p : ℝ)⁻¹) ^ 3 * ((p : ℝ) ^ (K + 1) * δ00 (K + 2)) := by
        have hδK : δ00 (K + 1) =
            (1 - (p : ℝ)⁻¹) * ((nuMod d (p ^ (K + 1)) : ℝ) / ((p : ℝ) ^ (K + 1)) ^ 2) := by
          dsimp [δ00]; rw [← pow_mul, mul_comm 2 (K + 1)]
        rw [hδK, pow_succ (p : ℝ) K]
        field_simp [hp_ne]
        ring
      linarith
  have hsum_abs : Summable fun c : ℕ => ‖(p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2))‖ := by
    have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hgeom : Summable fun c : ℕ => (8 * d.natAbs : ℝ) * (p : ℝ)⁻¹ ^ (c + 1) :=
      ((summable_geometric_of_lt_one (by positivity) hp_inv_lt1).comp_injective
        (fun a b h => Nat.succ.inj h)).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun c => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hp_pos _)]
    have h1mp_pos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hp_inv_lt1
    have h1mp_abs : |1 - (p : ℝ)⁻¹| ≤ 1 := by
      rw [abs_of_pos h1mp_pos]; linarith [inv_pos.mpr hp_pos]
    have h1 : |δ00 (c + 1)| ≤ (4 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1)) := by
      dsimp [δ00]
      have hdiv_nn : 0 ≤ (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ (2 * (c + 1)) := by positivity
      rw [abs_mul, abs_of_nonneg hdiv_nn]
      calc |1 - (p : ℝ)⁻¹| * ((nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ (2 * (c + 1)))
          ≤ 1 * ((4 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1))) :=
            mul_le_mul h1mp_abs
              (div_le_div_of_nonneg_right (by exact_mod_cast nuMod_prime_pow_le hd hp (c + 1))
                (by positivity))
              (by positivity) zero_le_one
        _ = (4 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1)) := one_mul _
    have h2 : |δ00 (c + 2)| ≤ (4 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1)) := by
      dsimp [δ00]
      have hdiv_nn : 0 ≤ (nuMod d (p ^ (c + 2)) : ℝ) / (p : ℝ) ^ (2 * (c + 2)) := by positivity
      rw [abs_mul, abs_of_nonneg hdiv_nn]
      have hpow_le : (p : ℝ) ^ (2 * (c + 1)) ≤ (p : ℝ) ^ (2 * (c + 2)) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc |1 - (p : ℝ)⁻¹| * ((nuMod d (p ^ (c + 2)) : ℝ) / (p : ℝ) ^ (2 * (c + 2)))
          ≤ 1 * ((4 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 2))) :=
            mul_le_mul h1mp_abs
              (div_le_div_of_nonneg_right (by exact_mod_cast nuMod_prime_pow_le hd hp (c + 2))
                (by positivity))
              (by positivity) zero_le_one
        _ ≤ (4 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1)) := by
            rw [one_mul]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    have hdiff_abs : |δ00 (c + 1) - δ00 (c + 2)| ≤ (8 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1)) := by
      calc |δ00 (c + 1) - δ00 (c + 2)| ≤ |δ00 (c + 1)| + |δ00 (c + 2)| := abs_sub _ _
        _ ≤ (4 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1)) +
              (4 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1)) := add_le_add h1 h2
        _ = (8 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1)) := by ring
    calc (p : ℝ) ^ (c + 1) * |δ00 (c + 1) - δ00 (c + 2)|
        ≤ (p : ℝ) ^ (c + 1) * ((8 * d.natAbs : ℝ) / (p : ℝ) ^ (2 * (c + 1))) :=
          mul_le_mul_of_nonneg_left hdiff_abs (by positivity)
      _ = (8 * d.natAbs : ℝ) * (p : ℝ)⁻¹ ^ (c + 1) := by
          have : (p : ℝ) ^ (2 * (c + 1)) = (p : ℝ) ^ (c + 1) * (p : ℝ) ^ (c + 1) := by
            rw [two_mul, pow_add]
          rw [this, inv_pow]; field_simp [hp_ne]
  have hsummable := hsum_abs.of_norm
  refine ⟨hsummable, ?_⟩
  have hrem_tendsto : Tendsto (fun K : ℕ => (1 - (p : ℝ)⁻¹) ^ 3 * ((p : ℝ) ^ K * δ00 (K + 1)))
      atTop (𝓝 0) := by
    have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hgeom0 : Tendsto (fun K : ℕ => (4 * d.natAbs : ℝ) * (p : ℝ)⁻¹ ^ (K + 1)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_inv_lt1).comp
          (tendsto_add_atTop_nat 1)).const_mul (4 * d.natAbs : ℝ)
    refine squeeze_zero (fun K => by dsimp [δ00]; positivity) (fun K => ?_) hgeom0
    dsimp [δ00]
    have h1mp_le1 : (1 - (p : ℝ)⁻¹) ≤ 1 := by linarith [inv_pos.mpr hp_pos]
    have h1mp4_le1 : (1 - (p : ℝ)⁻¹) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) h1mp_le1
    have hnu_le : (nuMod d (p ^ (K + 1)) : ℝ) ≤ (4 * d.natAbs : ℝ) := by
      exact_mod_cast nuMod_prime_pow_le hd hp (K + 1)
    have hpow_simp : (p : ℝ) ^ K / (p : ℝ) ^ (2 * (K + 1)) ≤ (p : ℝ)⁻¹ ^ (K + 1) := by
      have h2K : (p : ℝ) ^ (2 * (K + 1)) = (p : ℝ) ^ K * (p : ℝ) ^ (K + 1) * (p : ℝ) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [h2K, inv_pow]
      have h1 : (p : ℝ) ^ K / ((p : ℝ) ^ K * (p : ℝ) ^ (K + 1) * (p : ℝ)) =
          ((p : ℝ) ^ (K + 1))⁻¹ * (p : ℝ)⁻¹ := by field_simp [hp_ne]
      rw [h1]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc (1 - (p : ℝ)⁻¹) ^ 3 * ((p : ℝ) ^ K * ((1 - (p : ℝ)⁻¹) *
            ((nuMod d (p ^ (K + 1)) : ℝ) / (p : ℝ) ^ (2 * (K + 1)))))
        = (1 - (p : ℝ)⁻¹) ^ 4 * (nuMod d (p ^ (K + 1)) : ℝ) *
            ((p : ℝ) ^ K / (p : ℝ) ^ (2 * (K + 1))) := by ring
      _ ≤ (1 * (4 * d.natAbs : ℝ)) * (p : ℝ)⁻¹ ^ (K + 1) :=
          mul_le_mul (mul_le_mul h1mp4_le1 hnu_le (by positivity) zero_le_one)
            hpow_simp (by positivity) (by positivity)
      _ = (4 * d.natAbs : ℝ) * (p : ℝ)⁻¹ ^ (K + 1) := by ring
  have hlhs_tendsto :
      Tendsto (fun K : ℕ =>
        (1 - (p : ℝ)⁻¹) ^ 3 *
          ((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100 +
            ∑ c ∈ Finset.range K, (p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2))))
        atTop
        (𝓝 ((1 - (p : ℝ)⁻¹) ^ 3 *
          ((δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100 +
            ∑' c : ℕ, (p : ℝ) ^ (c + 1) * (δ00 (c + 1) - δ00 (c + 2))))) :=
    (((tendsto_const_nhds (x := (δ000 - δ00 1) + 2 * ((p : ℝ) - 1)⁻¹ * δ100)).add
      hsummable.hasSum.tendsto_sum_nat)).const_mul _
  have hrhs_tendsto :
      Tendsto (fun K : ℕ =>
        (1 - (p : ℝ)⁻¹) ^ 4 *
          (1 + 3 / (p : ℝ) + 1 / (p : ℝ) ^ 2 +
            (1 - (p : ℝ)⁻¹) * ∑ c ∈ Finset.range K, (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ (c + 1)) -
        (1 - (p : ℝ)⁻¹) ^ 3 * ((p : ℝ) ^ K * δ00 (K + 1)))
        atTop (𝓝 (tauAdic d p)) := by
    rw [tauAdic_eq_series hd hp]
    simpa only [sub_zero] using
      ((((tendsto_const_nhds (x := 1 + 3 / (p : ℝ) + 1 / (p : ℝ) ^ 2)).add
        ((summable_nuMod_div_pow hd hp).hasSum.tendsto_sum_nat.const_mul
          (1 - (p : ℝ)⁻¹))).const_mul ((1 - (p : ℝ)⁻¹) ^ 4)).sub hrem_tendsto)
  exact tendsto_nhds_unique hlhs_tendsto ((hrhs_tendsto.congr fun K => (hfin K).symm))

/-! ### Part 3A: Unramified Root Counts, Quadratic Dirichlet Character `χ_d`, and `L(1, χ_d) > 0` -/

/-- At any odd prime `p` not dividing `d`, `ν_d(p) = 1 + (d / p)` as real numbers. -/
lemma nuMod_prime_of_not_dvd {d : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬ (p : ℤ) ∣ d) :
    (nuMod d p : ℝ) = 1 + (jacobiSym d p : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hd_ne0 : (d : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hgcd1 : d.gcd p = 1 := by
    by_contra hne
    have hdvd_p : d.gcd p ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right d p)
    rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hp_eq
    · exact hne h1
    · apply hpd
      have hcast : ((d.gcd p : ℕ) : ℤ) ∣ d := Int.gcd_dvd_left d p
      rwa [hp_eq] at hcast
  unfold nuMod
  rw [dif_neg hp.ne_zero]
  by_cases hsq : IsSquare (d : ZMod p)
  · have hjac : jacobiSym d p = 1 := by
      rcases jacobiSym.eq_one_or_neg_one hgcd1 with h1 | hm1
      · exact h1
      · exfalso
        exact (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hm1) hsq
    obtain ⟨r0, hr0⟩ := hsq
    have hr0_sq : r0 ^ 2 = (d : ZMod p) := by rw [sq, ← hr0]
    have hr0_ne : r0 ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hr0_sq; exact hd_ne0 hr0_sq.symm
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd2 with h1 | h2
      · exact hp.ne_one h1
      · exact hp2 h2
    have hneg_ne : r0 ≠ -r0 := by
      intro heq
      have h2r : (2 : ZMod p) * r0 = 0 := by
        calc (2 : ZMod p) * r0 = r0 + r0 := two_mul r0
          _ = r0 + (-r0) := by conv_lhs => arg 2; rw [heq]
          _ = 0 := add_neg_cancel r0
      exact (mul_eq_zero.mp h2r).elim h2_ne hr0_ne
    have hset : (Finset.univ.filter fun r : ZMod p => r ^ 2 = (d : ZMod p)) = {r0, -r0} := by
      ext r
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [← hr0_sq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hneg_ne, hjac]
    norm_num
  · have hjac : jacobiSym d p = -1 := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hsq
    have hset : (Finset.univ.filter fun r : ZMod p => r ^ 2 = (d : ZMod p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hr
      exact hsq ⟨r, by rw [← sq, hr]⟩
    rw [hset, Finset.card_empty, hjac]
    norm_num

/-- Hensel lifting of root counts: at any odd prime `p` not dividing `d`, `ν_d(p^k) = ν_d(p)`
for all `k ≥ 1`. -/
lemma nuMod_prime_pow_of_not_dvd {d : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬ (p : ℤ) ∣ d) {k : ℕ} (hk : 1 ≤ k) :
    nuMod d (p ^ k) = nuMod d p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd2 with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [← ih]
    set q1 : ℕ := p ^ (m + 1)
    set q0 : ℕ := p ^ m
    have hq1_ne : q1 ≠ 0 := pow_ne_zero (m + 1) hp.ne_zero
    have hq0_ne : q0 ≠ 0 := pow_ne_zero m hp.ne_zero
    let _ : NeZero q1 := ⟨hq1_ne⟩
    let _ : NeZero q0 := ⟨hq0_ne⟩
    have hq_dvd : q0 ∣ q1 := ⟨p, by dsimp [q1, q0]; rw [pow_succ]⟩
    let π := ZMod.castHom hq_dvd (ZMod q0)
    unfold nuMod
    rw [dif_neg hq1_ne, dif_neg hq0_ne]
    refine Finset.card_bij (fun R _ => π R) ?_ ?_ ?_
    · intro R hR
      have hR_sq := (Finset.mem_filter.mp hR).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc (π R) ^ 2 = π (R ^ 2) := (map_pow π R 2).symm
        _ = π (d : ZMod q1) := by rw [hR_sq]
        _ = (d : ZMod q0) := map_intCast π d
    · intro R1 hR1 R2 hR2 hπ_eq
      have hR1_sq := (Finset.mem_filter.mp hR1).2
      have hR2_sq := (Finset.mem_filter.mp hR2).2
      -- Both R1.val and R2.val reduce to the same residue mod q0:
      have hmod_q0 : (R1.val : ℤ) ≡ (R2.val : ℤ) [ZMOD (q0 : ℤ)] := by
        rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hcast : (((R2.val : ℤ) - (R1.val : ℤ) : ℤ) : ZMod q0) = π R2 - π R1 := by
          dsimp [π]; simp only [ZMod.cast_eq_val]; push_cast; rfl
        rw [hcast, hπ_eq, sub_self]
      obtain ⟨t, ht_eq⟩ := Int.modEq_iff_dvd.mp hmod_q0
      -- (R2.val - R1.val) * (R2.val + R1.val) = R2.val^2 - R1.val^2 ≡ d - d = 0 (mod p^(m+1))
      have hdvd_diff : (q1 : ℤ) ∣ ((R2.val : ℤ) ^ 2 - (R1.val : ℤ) ^ 2) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hR1_sq, hR2_sq, sub_self]
      have hfac : (R2.val : ℤ) ^ 2 - (R1.val : ℤ) ^ 2 =
          (q0 : ℤ) * t * ((R2.val : ℤ) + (R1.val : ℤ)) := by
        calc (R2.val : ℤ) ^ 2 - (R1.val : ℤ) ^ 2
            = ((R2.val : ℤ) - (R1.val : ℤ)) * ((R2.val : ℤ) + (R1.val : ℤ)) := by ring
          _ = (q0 : ℤ) * t * ((R2.val : ℤ) + (R1.val : ℤ)) := by rw [ht_eq]
      rw [hfac] at hdvd_diff
      have hq1_split : (q1 : ℤ) = (q0 : ℤ) * (p : ℤ) := by
        dsimp [q1, q0]; exact_mod_cast pow_succ p m
      rw [hq1_split, mul_assoc] at hdvd_diff
      have hp_prod : (p : ℤ) ∣ t * ((R2.val : ℤ) + (R1.val : ℤ)) :=
        (mul_dvd_mul_iff_left (by exact_mod_cast hq0_ne)).mp hdvd_diff
      -- Show ¬ (p : ℤ) ∣ (R2.val + R1.val):
      have hnot_p_sum : ¬ ((p : ℤ) ∣ ((R2.val : ℤ) + (R1.val : ℤ))) := by
        intro hp_sum
        have hp_q0 : (p : ℤ) ∣ (q0 : ℤ) := by
          dsimp [q0]; exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)
        have hp_diff : (p : ℤ) ∣ ((R2.val : ℤ) - (R1.val : ℤ)) := by
          rw [ht_eq]; exact dvd_mul_of_dvd_left hp_q0 t
        have hp_2R1 : (p : ℤ) ∣ 2 * (R1.val : ℤ) := by
          have := dvd_sub hp_sum hp_diff
          have hrew : ((R2.val : ℤ) + (R1.val : ℤ)) - ((R2.val : ℤ) - (R1.val : ℤ)) =
              2 * (R1.val : ℤ) := by ring
          rwa [hrew] at this
        have hcast_0 : (2 : ZMod p) * (R1.val : ZMod p) = 0 := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (R1.val : ℤ)) p).mpr hp_2R1
          simpa using h0
        have hR1_0 : (R1.val : ZMod p) = 0 :=
          (mul_eq_zero.mp hcast_0).resolve_left h2_ne
        have hp_R1 : (p : ℤ) ∣ (R1.val : ℤ) :=
          Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff R1.val p).mp hR1_0)
        have hp_q1 : (p : ℤ) ∣ (q1 : ℤ) := by
          dsimp [q1]; exact_mod_cast dvd_pow_self p (by omega : m + 1 ≠ 0)
        have hq1_R1d : (q1 : ℤ) ∣ ((R1.val : ℤ) ^ 2 - d) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, hR1_sq, sub_self]
        have hp_R1d : (p : ℤ) ∣ ((R1.val : ℤ) ^ 2 - d) := dvd_trans hp_q1 hq1_R1d
        have hp_R1sq : (p : ℤ) ∣ (R1.val : ℤ) ^ 2 := by
          rw [sq]; exact dvd_mul_of_dvd_left hp_R1 _
        have hp_d : (p : ℤ) ∣ d := by
          have := dvd_sub hp_R1sq hp_R1d
          simpa using this
        exact hpd hp_d
      have hp_t : (p : ℤ) ∣ t :=
        ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_prod).resolve_right hnot_p_sum
      obtain ⟨s, hs⟩ := hp_t
      have hq1_diff : (q1 : ℤ) ∣ ((R2.val : ℤ) - (R1.val : ℤ)) :=
        ⟨s, by rw [ht_eq, hs, hq1_split]; ring⟩
      have h0_zmod : (R2 : ZMod q1) - R1 = 0 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q1).mpr hq1_diff
        push_cast at hz
        rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
      exact (sub_eq_zero.mp h0_zmod).symm
    · intro r hr
      have hr_sq := (Finset.mem_filter.mp hr).2
      have hq0_rd : (q0 : ℤ) ∣ ((r.val : ℤ) ^ 2 - d) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [ZMod.natCast_zmod_val, hr_sq, sub_self]
      obtain ⟨c, hc_eq⟩ := hq0_rd
      have hr_ne0_modp : (r.val : ZMod p) ≠ 0 := by
        intro hr0
        have hp_r : (p : ℤ) ∣ (r.val : ℤ) :=
          Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff r.val p).mp hr0)
        have hp_q0 : (p : ℤ) ∣ (q0 : ℤ) := by
          dsimp [q0]; exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)
        have hp_rd : (p : ℤ) ∣ ((r.val : ℤ) ^ 2 - d) := by
          rw [hc_eq]; exact dvd_mul_of_dvd_left hp_q0 c
        have hp_rsq : (p : ℤ) ∣ (r.val : ℤ) ^ 2 := by
          rw [sq]; exact dvd_mul_of_dvd_left hp_r _
        have hp_d : (p : ℤ) ∣ d := by
          have := dvd_sub hp_rsq hp_rd
          simpa using this
        exact hpd hp_d
      have h2r_ne : (2 : ZMod p) * (r.val : ZMod p) ≠ 0 :=
        mul_ne_zero h2_ne hr_ne0_modp
      set tbar : ZMod p := -((c : ZMod p)) * ((2 : ZMod p) * (r.val : ZMod p))⁻¹
      set R : ZMod q1 := ((r.val + q0 * tbar.val : ℕ) : ZMod q1)
      have hπR : π R = r := by
        change ZMod.cast ((r.val + q0 * tbar.val : ℕ) : ZMod q1) = r
        rw [ZMod.cast_natCast hq_dvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
      have hR_sq : R ^ 2 = (d : ZMod q1) := by
        apply sub_eq_zero.mp
        have hcast : R ^ 2 - (d : ZMod q1) =
            ((((r.val : ℤ) + (q0 : ℤ) * (tbar.val : ℤ)) ^ 2 - d : ℤ) : ZMod q1) := by
          dsimp [R]; push_cast; rfl
        rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hexpand : ((r.val : ℤ) + (q0 : ℤ) * (tbar.val : ℤ)) ^ 2 - d =
            (q0 : ℤ) * (c + 2 * (r.val : ℤ) * (tbar.val : ℤ) +
              (q0 : ℤ) * (tbar.val : ℤ) ^ 2) := by
          calc ((r.val : ℤ) + (q0 : ℤ) * (tbar.val : ℤ)) ^ 2 - d
              = ((r.val : ℤ) ^ 2 - d) +
                  (q0 : ℤ) * (2 * (r.val : ℤ) * (tbar.val : ℤ) +
                    (q0 : ℤ) * (tbar.val : ℤ) ^ 2) := by ring
            _ = (q0 : ℤ) * (c + 2 * (r.val : ℤ) * (tbar.val : ℤ) +
                  (q0 : ℤ) * (tbar.val : ℤ) ^ 2) := by rw [hc_eq]; ring
        rw [hexpand]
        have hq1_split : (q1 : ℤ) = (q0 : ℤ) * (p : ℤ) := by
          dsimp [q1, q0]; exact_mod_cast pow_succ p m
        rw [hq1_split]
        refine mul_dvd_mul_left (q0 : ℤ) ?_
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hq0_modp : (q0 : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff q0 p).mpr (dvd_pow_self p (by omega : m ≠ 0))
        push_cast
        rw [hq0_modp, zero_mul, add_zero, ZMod.natCast_zmod_val]
        dsimp [tbar]
        calc (c : ZMod p) + 2 * (r.val : ZMod p) *
                (-(c : ZMod p) * (2 * (r.val : ZMod p))⁻¹)
            = (c : ZMod p) - (c : ZMod p) *
                ((2 * (r.val : ZMod p)) * (2 * (r.val : ZMod p))⁻¹) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ h2r_ne, mul_one, sub_self]
      exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_sq⟩, hπR⟩

/-- Auxiliary real-valued quadratic Dirichlet character `χ_d` of modulus `4 |d|` (generally
imprimitive; e.g. for `d ≡ 1 (mod 4)` such as `d = 5`, `χ_d(2) = 0` whereas the primitive Artin
character `χ_{K_d}` of `K_d = ℚ(√d)` has `χ_{ℚ(√5)}(2) = -1`):
`χ_d(n) = J(d | n)` when `gcd(n, 4 |d|) = 1`, and `0` otherwise, agreeing with `χ_{K_d}(p)` at all
primes `p ∤ 4 |d|`. -/
def chiReal (d : ℤ) (n : ℕ) : ℝ :=
  if Nat.Coprime n (4 * d.natAbs) then (jacobiSym d n : ℝ) else 0

lemma chiReal_zero {d : ℤ} (hd : d ≠ 0) : chiReal d 0 = 0 := by
  unfold chiReal
  have hnot : ¬ Nat.Coprime 0 (4 * d.natAbs) := by
    rw [Nat.coprime_zero_left]
    have : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    omega
  rw [if_neg hnot]

lemma chiReal_one (d : ℤ) : chiReal d 1 = 1 := by
  unfold chiReal
  rw [if_pos (Nat.coprime_one_left _), jacobiSym.one_right, Int.cast_one]

private lemma odd_of_coprime_four_mul {d : ℤ} {n : ℕ} (hcop : Nat.Coprime n (4 * d.natAbs))
    (hd : d ≠ 0) : Odd n := by
  have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have h2_dvd : 2 ∣ 4 * d.natAbs := ⟨2 * d.natAbs, by ring⟩
  have hcop2 : Nat.Coprime n 2 := hcop.coprime_dvd_right h2_dvd
  exact Nat.odd_iff.mpr (by
    have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop2.symm
    omega)

private lemma int_gcd_eq_one_of_coprime_four_mul {d : ℤ} {n : ℕ}
    (hcop : Nat.Coprime n (4 * d.natAbs)) : d.gcd n = 1 := by
  have hcop_d : Nat.Coprime n d.natAbs := hcop.coprime_dvd_right (dvd_mul_left d.natAbs 4)
  rw [Int.gcd, Nat.gcd_comm]
  exact hcop_d

lemma chiReal_mul {d : ℤ} (hd : d ≠ 0) (m n : ℕ) :
    chiReal d (m * n) = chiReal d m * chiReal d n := by
  unfold chiReal
  simp only [Nat.coprime_mul_iff_left]
  by_cases hm : Nat.Coprime m (4 * d.natAbs)
  · by_cases hn : Nat.Coprime n (4 * d.natAbs)
    · rw [if_pos ⟨hm, hn⟩, if_pos hm, if_pos hn]
      have hm0 : m ≠ 0 := by
        intro h0; subst h0; rw [Nat.coprime_zero_left] at hm
        have := Int.natAbs_pos.mpr hd; omega
      have hn0 : n ≠ 0 := by
        intro h0; subst h0; rw [Nat.coprime_zero_left] at hn
        have := Int.natAbs_pos.mpr hd; omega
      rw [jacobiSym.mul_right' d hm0 hn0, Int.cast_mul]
    · rw [if_neg (fun h => hn h.2), if_neg hn, mul_zero]
  · rw [if_neg (fun h => hm h.1), if_neg hm, zero_mul]

lemma abs_chiReal_le_one (d : ℤ) (n : ℕ) : |chiReal d n| ≤ 1 := by
  unfold chiReal
  split_ifs with hcop
  · rcases jacobiSym.eq_one_or_neg_one (int_gcd_eq_one_of_coprime_four_mul hcop) with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  · norm_num

lemma chiReal_sq_eq_one {d : ℤ} {n : ℕ} (hcop : Nat.Coprime n (4 * d.natAbs)) :
    chiReal d n ^ 2 = 1 := by
  unfold chiReal
  rw [if_pos hcop]
  rcases jacobiSym.eq_one_or_neg_one (int_gcd_eq_one_of_coprime_four_mul hcop) with h1 | hm1
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

lemma chiReal_periodic {d : ℤ} (hd : d ≠ 0) (n : ℕ) :
    chiReal d (n + 4 * d.natAbs) = chiReal d n := by
  unfold chiReal
  have hcop_iff : Nat.Coprime (n + 4 * d.natAbs) (4 * d.natAbs) ↔
      Nat.Coprime n (4 * d.natAbs) := by
    simp
  simp only [hcop_iff]
  split_ifs with hcop
  · have hodd_n : Odd n := odd_of_coprime_four_mul hcop hd
    have hodd_add : Odd (n + 4 * d.natAbs) :=
      hodd_n.add_even (Even.mul_right (by decide) _)
    rw [jacobiSym.mod_right d hodd_add, jacobiSym.mod_right d hodd_n, Nat.add_mod_right]
  · rfl

lemma nuMod_prime_pow_eq_one_add_chiReal {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp_cop : Nat.Coprime p (4 * d.natAbs)) {k : ℕ} (hk : 1 ≤ k) :
    (nuMod d (p ^ k) : ℝ) = 1 + chiReal d p := by
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have hodd := odd_of_coprime_four_mul hp_cop hd
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  have hpd : ¬ (p : ℤ) ∣ d := by
    intro hdvd
    have hp_abs : p ∣ d.natAbs := Int.natCast_dvd.mp hdvd
    have hp_4 : p ∣ 4 * d.natAbs := dvd_mul_of_dvd_right hp_abs 4
    exact hp.not_dvd_one (hp_cop ▸ Nat.dvd_gcd (dvd_refl p) hp_4)
  rw [nuMod_prime_pow_of_not_dvd hp hp2 hpd hk, nuMod_prime_of_not_dvd hp hp2 hpd]
  unfold chiReal
  rw [if_pos hp_cop]

/-- Auxiliary complex-valued quadratic Dirichlet character `χ_d : DirichletCharacter ℂ (4 |d|)`
(`d ≠ 0`; generally imprimitive of modulus `4 |d|`, vanishing on primes `p ∣ 4 |d|`). -/
def chiDirichlet {d : ℤ} (hd : d ≠ 0) : DirichletCharacter ℂ (4 * d.natAbs) :=
  letI : NeZero (4 * d.natAbs) := ⟨by have := Int.natAbs_pos.mpr hd; omega⟩
  { toFun := fun x => if IsUnit x then (jacobiSym d x.val : ℂ) else 0
    map_one' := by
      have hgt1 : 1 < 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
      haveI : Fact (1 < 4 * d.natAbs) := ⟨hgt1⟩
      rw [if_pos isUnit_one, ZMod.val_one, jacobiSym.one_right, Int.cast_one]
    map_mul' := fun x y => by
      by_cases hx : IsUnit x
      · by_cases hy : IsUnit y
        · rw [if_pos (hx.mul hy), if_pos hx, if_pos hy]
          have hcop_x : Nat.Coprime x.val (4 * d.natAbs) := by
            have hx' : IsUnit ((x.val : ℕ) : ZMod (4 * d.natAbs)) := by
              rwa [ZMod.natCast_zmod_val]
            exact (ZMod.isUnit_iff_coprime x.val (4 * d.natAbs)).mp hx'
          have hcop_y : Nat.Coprime y.val (4 * d.natAbs) := by
            have hy' : IsUnit ((y.val : ℕ) : ZMod (4 * d.natAbs)) := by
              rwa [ZMod.natCast_zmod_val]
            exact (ZMod.isUnit_iff_coprime y.val (4 * d.natAbs)).mp hy'
          have hodd_x : Odd x.val := odd_of_coprime_four_mul hcop_x hd
          have hodd_y : Odd y.val := odd_of_coprime_four_mul hcop_y hd
          have hodd_xy : Odd (x.val * y.val) := hodd_x.mul hodd_y
          have hx0 : x.val ≠ 0 := hodd_x.pos.ne'
          have hy0 : y.val ≠ 0 := hodd_y.pos.ne'
          rw [ZMod.val_mul, ← jacobiSym.mod_right d hodd_xy,
            jacobiSym.mul_right' d hx0 hy0, Int.cast_mul]
        · have hnot_xy : ¬ IsUnit (x * y) := fun hxy => hy (isUnit_of_mul_isUnit_right hxy)
          rw [if_neg hnot_xy, if_neg hy, mul_zero]
      · have hnot_xy : ¬ IsUnit (x * y) := fun hxy => hx (isUnit_of_mul_isUnit_left hxy)
        rw [if_neg hnot_xy, if_neg hx, zero_mul]
    map_nonunit' := fun x hx => if_neg hx }

lemma chiDirichlet_natCast {d : ℤ} (hd : d ≠ 0) (n : ℕ) :
    chiDirichlet hd (n : ZMod (4 * d.natAbs)) = (chiReal d n : ℂ) := by
  let _ : NeZero (4 * d.natAbs) := ⟨by have := Int.natAbs_pos.mpr hd; omega⟩
  change (if IsUnit (n : ZMod (4 * d.natAbs)) then
    (jacobiSym d (n : ZMod (4 * d.natAbs)).val : ℂ) else 0) = _
  simp only [ZMod.isUnit_iff_coprime]
  unfold chiReal
  split_ifs with hcop
  · rw [ZMod.val_natCast, ← jacobiSym.mod_right d (odd_of_coprime_four_mul hcop hd),
      Complex.ofReal_intCast]
  · simp

/-- Any non-zero non-square natural number factors as `p ^ a * m'` with `p` prime, `a` odd,
and `¬ p ∣ m'`. -/
private lemma exists_prime_odd_pow_of_not_isSquare_nat :
    ∀ m : ℕ, m ≠ 0 → ¬ IsSquare m →
      ∃ p a m' : ℕ, p.Prime ∧ Odd a ∧ ¬ (p ∣ m') ∧ m = p ^ a * m' := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm0 hmsq
    have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 1 := by omega
      subst hm1
      exact hmsq ⟨1, by norm_num⟩
    set p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨a, m', hpm', hm_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
    have ha_pos : 0 < a := by
      by_contra ha0
      have ha_z : a = 0 := by omega
      rw [ha_z, pow_zero, one_mul] at hm_eq
      exact hpm' (hm_eq ▸ Nat.minFac_dvd m)
    by_cases ha_odd : Odd a
    · exact ⟨p, a, m', hp, ha_odd, hpm', hm_eq⟩
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ha_odd
      have hm'0 : m' ≠ 0 := fun h0 => hm0 (by rw [hm_eq, h0, mul_zero])
      have hm'_lt : m' < m := by
        have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
        calc m' = 1 * m' := (one_mul m').symm
          _ < p ^ a * m' := Nat.mul_lt_mul_of_pos_right hpa_gt1 (Nat.pos_of_ne_zero hm'0)
          _ = m := hm_eq.symm
      have hm'_nsq : ¬ IsSquare m' := by
        rintro ⟨s, rfl⟩
        apply hmsq
        refine ⟨p ^ k * s, ?_⟩
        rw [hm_eq, hk, pow_add]
        ring
      obtain ⟨q, b, m'', hq, hb_odd, hqm'', hm'_eq⟩ := ih m' hm'_lt hm'0 hm'_nsq
      have hqp : q ≠ p := by
        intro h_eq; subst h_eq
        have hb_pos : 0 < b := hb_odd.pos
        exact hpm' (hm'_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p hb_pos.ne') m'')
      have hq_not_pa : ¬ (q ∣ p ^ a) := fun h =>
        hqp ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one)
      have hq_not_prod : ¬ (q ∣ p ^ a * m'') := fun h =>
        (hq.dvd_mul.mp h).elim hq_not_pa hqm''
      refine ⟨q, b, p ^ a * m'', hq, hb_odd, hq_not_prod, ?_⟩
      rw [hm_eq, hm'_eq]; ring

/-- Quadratic non-triviality via Chinese Remainder Theorem and Quadratic Reciprocity:
for every non-square integer `d`, there exists `n : ℕ` coprime to `4 |d|` with `J(d | n) = -1`. -/
lemma exists_coprime_jacobiSym_neg_one {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ n : ℕ, Nat.Coprime n (4 * d.natAbs) ∧ jacobiSym d n = -1 := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  have hd_abs0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  obtain ⟨e, m, hm_not2, hd_abs⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd_abs0 2 (by decide)
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm0 : m ≠ 0 := hm_odd.pos.ne'
  have hcop_8_m : Nat.Coprime 8 m := by
    have h2m : Nat.Coprime 2 m :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_not2
    exact (show (8 : ℕ) = 2 ^ 3 by norm_num) ▸ h2m.pow_left 3
  by_cases hmsq : IsSquare m
  · obtain ⟨s, rfl⟩ := hmsq
    by_cases he_odd : Odd e
    · -- Subcase 2a: m = s^2, e odd -> choose n ≡ 5 (mod 8), n ≡ 1 (mod m)
      let _ : NeZero 8 := ⟨by decide⟩
      let _ : NeZero (s * s) := ⟨hm0⟩
      let _ : NeZero (8 * (s * s)) := ⟨mul_ne_zero (by decide) hm0⟩
      let e0 := ZMod.chineseRemainder hcop_8_m
      set z : ZMod (8 * (s * s)) := e0.symm ((5 : ZMod 8), (1 : ZMod (s * s)))
      set n : ℕ := z.val + 8 * (s * s)
      have hn_eq_z : ((n : ℕ) : ZMod (8 * (s * s))) = z := by
        dsimp [n]; rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      have hn_pair : (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (s * s))) =
          ((5 : ZMod 8), (1 : ZMod (s * s))) := by
        have hmap : e0 ((n : ℕ) : ZMod (8 * (s * s))) =
            (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (s * s))) := map_natCast e0 n
        rw [← hmap, hn_eq_z, e0.apply_symm_apply]
      have hn_mod8 : n % 8 = 5 := by
        have h2 := congr_arg ZMod.val (Prod.mk.injEq _ _ _ _ |>.mp hn_pair).1
        rw [ZMod.val_natCast] at h2
        exact h2
      have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
      have hn_mod4 : n % 4 = 1 := by omega
      have hcop_n_m : Nat.Coprime n (s * s) := by
        have h1 : ((n : ℕ) : ZMod (s * s)) = 1 := (Prod.mk.injEq _ _ _ _ |>.mp hn_pair).2
        exact (ZMod.isUnit_iff_coprime n (s * s)).mp (h1 ▸ isUnit_one)
      have hcop_n_4d : Nat.Coprime n (4 * d.natAbs) := by
        rw [hd_abs]
        have hcop_n_2 : Nat.Coprime n 2 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
        exact (hcop_n_2.pow_right 2).mul_right ((hcop_n_2.pow_right e).mul_right hcop_n_m)
      refine ⟨n, hcop_n_4d, ?_⟩
      have hJ_neg1 : jacobiSym (-1) n = 1 := by
        rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_mod_four, hn_mod4]; rfl
      have hJ_2 : jacobiSym 2 n = -1 := by
        rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn_mod8]; rfl
      have hJ_s2 : jacobiSym ((s * s : ℕ) : ℤ) n = 1 := by
        have hcop_sn : ((s : ℤ).gcd n) = 1 := by
          have hs_cop : Nat.Coprime n s := hcop_n_m.coprime_dvd_right (dvd_mul_right s s)
          rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
          exact hs_cop
        have hsq : ((s * s : ℕ) : ℤ) = (s : ℤ) ^ 2 := by push_cast; ring
        rw [hsq, jacobiSym.sq_one' hcop_sn]
      have hJ_abs : jacobiSym (d.natAbs : ℤ) n = -1 := by
        rw [hd_abs, Nat.cast_mul, Nat.cast_pow, Nat.cast_two, jacobiSym.mul_left,
          jacobiSym.pow_left, hJ_2, hJ_s2, mul_one, Odd.neg_one_pow he_odd]
      rcases Int.natAbs_eq d with hd_pos | hd_neg
      · rwa [hd_pos]
      · rw [hd_neg, jacobiSym.neg _ hn_odd, ← jacobiSym.at_neg_one hn_odd, hJ_neg1, one_mul,
          hJ_abs]
    · -- Subcase 2b: m = s^2, e even -> d must be -(2^k * s)^2 < 0; choose n ≡ 3 (mod 8), n ≡ 1 (mod m)
      obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp he_odd
      have hd_neg : d = -(d.natAbs : ℤ) := by
        rcases Int.natAbs_eq d with hd_pos | hd_neg
        · exfalso; apply hd_sq
          refine ⟨((2 ^ k * s : ℕ) : ℤ), ?_⟩
          rw [hd_pos, hd_abs, pow_add]; push_cast; ring
        · exact hd_neg
      let _ : NeZero 8 := ⟨by decide⟩
      let _ : NeZero (s * s) := ⟨hm0⟩
      let _ : NeZero (8 * (s * s)) := ⟨mul_ne_zero (by decide) hm0⟩
      let e0 := ZMod.chineseRemainder hcop_8_m
      set z : ZMod (8 * (s * s)) := e0.symm ((3 : ZMod 8), (1 : ZMod (s * s)))
      set n : ℕ := z.val + 8 * (s * s)
      have hn_eq_z : ((n : ℕ) : ZMod (8 * (s * s))) = z := by
        dsimp [n]; rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      have hn_pair : (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (s * s))) =
          ((3 : ZMod 8), (1 : ZMod (s * s))) := by
        have hmap : e0 ((n : ℕ) : ZMod (8 * (s * s))) =
            (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (s * s))) := map_natCast e0 n
        rw [← hmap, hn_eq_z, e0.apply_symm_apply]
      have hn_mod8 : n % 8 = 3 := by
        have h2 := congr_arg ZMod.val (Prod.mk.injEq _ _ _ _ |>.mp hn_pair).1
        rw [ZMod.val_natCast] at h2
        exact h2
      have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
      have hn_mod4 : n % 4 = 3 := by omega
      have hcop_n_m : Nat.Coprime n (s * s) := by
        have h1 : ((n : ℕ) : ZMod (s * s)) = 1 := (Prod.mk.injEq _ _ _ _ |>.mp hn_pair).2
        exact (ZMod.isUnit_iff_coprime n (s * s)).mp (h1 ▸ isUnit_one)
      have hcop_n_2 : Nat.Coprime n 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      have hcop_n_4d : Nat.Coprime n (4 * d.natAbs) := by
        rw [hd_abs]
        exact (hcop_n_2.pow_right 2).mul_right ((hcop_n_2.pow_right (k + k)).mul_right hcop_n_m)
      refine ⟨n, hcop_n_4d, ?_⟩
      have hJ_neg1 : jacobiSym (-1) n = -1 := by
        rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_mod_four, hn_mod4]; rfl
      have hJ_abs : jacobiSym (d.natAbs : ℤ) n = 1 := by
        have hsq_abs : (d.natAbs : ℤ) = ((2 ^ k * s : ℕ) : ℤ) ^ 2 := by
          rw [hd_abs, pow_add]; push_cast; ring
        have hcop_base : (((2 ^ k * s : ℕ) : ℤ).gcd n) = 1 := by
          have hs_cop : Nat.Coprime n s := hcop_n_m.coprime_dvd_right (dvd_mul_right s s)
          rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
          exact (hcop_n_2.pow_right k).mul_right hs_cop
        rw [hsq_abs, jacobiSym.sq_one' hcop_base]
      rw [hd_neg, jacobiSym.neg _ hn_odd, ← jacobiSym.at_neg_one hn_odd, hJ_neg1, hJ_abs]
      norm_num
  · -- Case 1: ¬ IsSquare m -> m = p ^ a * m' with odd prime p, odd a, ¬ p ∣ m'
    obtain ⟨p, a, m', hp, ha_odd, hpm', hm_eq⟩ :=
      exists_prime_odd_pow_of_not_isSquare_nat m hm0 hmsq
    have ha_pos : 0 < a := ha_odd.pos
    have hp_dvd_m : p ∣ m := hm_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p ha_pos.ne') m'
    have hp2 : p ≠ 2 := fun h2 => hm_not2 (h2 ▸ hp_dvd_m)
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hm'_odd : Odd m' := by
      by_contra hnot
      obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot
      exact hm_not2 ⟨p ^ a * r, by rw [hm_eq, hr]; ring⟩
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, hu_nsq⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rwa [ZMod.ringChar_zmod_n p])
    have hu_ne0 : u ≠ 0 := fun h0 => hu_nsq ⟨0, by rw [h0, mul_zero]⟩
    have hcop_8_pa : Nat.Coprime 8 (p ^ a) :=
      hcop_8_m.coprime_dvd_right (hm_eq ▸ dvd_mul_right (p ^ a) m')
    have hcop_pa_m' : Nat.Coprime (p ^ a) m' :=
      ((hp.coprime_iff_not_dvd).mpr hpm').pow_left a
    have hcop_8pa_m' : Nat.Coprime (8 * p ^ a) m' :=
      (hcop_8_m.coprime_dvd_right (hm_eq ▸ dvd_mul_left m' (p ^ a))).mul_left hcop_pa_m'
    let _ : NeZero 8 := ⟨by decide⟩
    let _ : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    let _ : NeZero (8 * p ^ a) := ⟨mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)⟩
    let _ : NeZero m' := ⟨hm'_odd.pos.ne'⟩
    let _ : NeZero (8 * p ^ a * m') :=
      ⟨mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)) hm'_odd.pos.ne'⟩
    let e1 := ZMod.chineseRemainder hcop_8_pa
    let e2 := ZMod.chineseRemainder hcop_8pa_m'
    set z1 : ZMod (8 * p ^ a) := e1.symm ((1 : ZMod 8), ((u.val : ℕ) : ZMod (p ^ a)))
    set z2 : ZMod (8 * p ^ a * m') := e2.symm (z1, (1 : ZMod m'))
    set n : ℕ := z2.val + 8 * p ^ a * m'
    have hn_eq_z2 : ((n : ℕ) : ZMod (8 * p ^ a * m')) = z2 := by
      dsimp [n]; rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
    have hn_pair2 : (((n : ℕ) : ZMod (8 * p ^ a)), ((n : ℕ) : ZMod m')) = (z1, (1 : ZMod m')) := by
      have hmap : e2 ((n : ℕ) : ZMod (8 * p ^ a * m')) =
          (((n : ℕ) : ZMod (8 * p ^ a)), ((n : ℕ) : ZMod m')) := map_natCast e2 n
      rw [← hmap, hn_eq_z2, e2.apply_symm_apply]
    have hn_pair1 : (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (p ^ a))) =
        ((1 : ZMod 8), ((u.val : ℕ) : ZMod (p ^ a))) := by
      have hmap : e1 ((n : ℕ) : ZMod (8 * p ^ a)) =
          (((n : ℕ) : ZMod 8), ((n : ℕ) : ZMod (p ^ a))) := map_natCast e1 n
      rw [← hmap, (Prod.mk.injEq _ _ _ _ |>.mp hn_pair2).1, e1.apply_symm_apply]
    have hn_mod8 : n % 8 = 1 := by
      have h2 := congr_arg ZMod.val (Prod.mk.injEq _ _ _ _ |>.mp hn_pair1).1
      rw [ZMod.val_natCast] at h2
      exact h2
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hn_mod4 : n % 4 = 1 := by omega
    have hn_mod_p : ((n : ℕ) : ZMod p) = u := by
      have hpa_cast : ((n : ℕ) : ZMod (p ^ a)) = ((u.val : ℕ) : ZMod (p ^ a)) :=
        (Prod.mk.injEq _ _ _ _ |>.mp hn_pair1).2
      have hp_dvd_pa : p ∣ p ^ a := dvd_pow_self p ha_pos.ne'
      have hproj_p := congr_arg (ZMod.castHom hp_dvd_pa (ZMod p)) hpa_cast
      rw [map_natCast, map_natCast, ZMod.natCast_zmod_val] at hproj_p
      exact hproj_p
    have hcop_n_p : Nat.Coprime n p :=
      (ZMod.isUnit_iff_coprime n p).mp (hn_mod_p ▸ hu_ne0.isUnit)
    have hn_to_m' : ((n : ℕ) : ZMod m') = 1 := (Prod.mk.injEq _ _ _ _ |>.mp hn_pair2).2
    have hcop_n_m' : Nat.Coprime n m' :=
      (ZMod.isUnit_iff_coprime n m').mp (hn_to_m' ▸ isUnit_one)
    have hcop_n_2 : Nat.Coprime n 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
    have hcop_n_4d : Nat.Coprime n (4 * d.natAbs) := by
      rw [hd_abs, hm_eq]
      exact (hcop_n_2.pow_right 2).mul_right
        ((hcop_n_2.pow_right e).mul_right ((hcop_n_p.pow_right a).mul_right hcop_n_m'))
    refine ⟨n, hcop_n_4d, ?_⟩
    have hJ_neg1 : jacobiSym (-1) n = 1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_mod_four, hn_mod4]; rfl
    have hJ_2 : jacobiSym 2 n = 1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn_mod8]; rfl
    have hJ_p : jacobiSym (p : ℤ) n = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd hn_mod4]
      apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
      simpa [hn_mod_p] using hu_nsq
    have hJ_m' : jacobiSym (m' : ℤ) n = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm'_odd hn_mod4,
        jacobiSym.mod_left]
      by_cases hm'1 : m' = 1
      · subst hm'1; simp
      · have hm'_pos : 0 < m' := hm'_odd.pos
        have hn_mod_m' : (n : ℤ) % (m' : ℤ) = 1 := by
          have hval := congr_arg ZMod.val hn_to_m'
          have : Fact (1 < m') := ⟨by omega⟩
          rw [ZMod.val_natCast, ZMod.val_one] at hval
          exact_mod_cast hval
        rw [hn_mod_m', jacobiSym.one_left]
    have hJ_abs : jacobiSym (d.natAbs : ℤ) n = -1 := by
      rw [hd_abs, hm_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_two,
        jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left,
        hJ_2, hJ_p, hJ_m', one_pow, one_mul, mul_one, Odd.neg_one_pow ha_odd]
    rcases Int.natAbs_eq d with hd_pos | hd_neg
    · rwa [hd_pos]
    · rw [hd_neg, jacobiSym.neg _ hn_odd, ← jacobiSym.at_neg_one hn_odd, hJ_neg1, one_mul,
        hJ_abs]

lemma chiDirichlet_ne_one {d : ℤ} (hd_sq : ¬ IsSquare d)
    (hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩) :
    chiDirichlet hd ≠ 1 := by
  let _ : NeZero (4 * d.natAbs) := ⟨by have := Int.natAbs_pos.mpr hd; omega⟩
  obtain ⟨n, hcop, hJ⟩ := exists_coprime_jacobiSym_neg_one hd_sq
  intro h1
  have heval : chiDirichlet hd (n : ZMod (4 * d.natAbs)) =
      (1 : DirichletCharacter ℂ (4 * d.natAbs)) (n : ZMod (4 * d.natAbs)) := by
    rw [h1]
  have hunit : IsUnit (n : ZMod (4 * d.natAbs)) :=
    (ZMod.isUnit_iff_coprime n (4 * d.natAbs)).mpr hcop
  rw [chiDirichlet_natCast hd n, MulChar.one_apply hunit] at heval
  unfold chiReal at heval
  rw [if_pos hcop, hJ] at heval
  norm_num at heval

lemma sum_chiReal_range_period_eq_zero {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∑ n ∈ Finset.range (4 * d.natAbs), chiReal d n = 0 := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  let _ : NeZero (4 * d.natAbs) := ⟨by have := Int.natAbs_pos.mpr hd; omega⟩
  have hsum_zmod : ∑ x : ZMod (4 * d.natAbs), chiDirichlet hd x = 0 :=
    MulChar.sum_eq_zero_of_ne_one (chiDirichlet_ne_one hd_sq hd)
  have hbij : (∑ n ∈ Finset.range (4 * d.natAbs), (chiReal d n : ℂ)) =
      ∑ x : ZMod (4 * d.natAbs), chiDirichlet hd x := by
    refine Finset.sum_bij (fun n _ => (n : ZMod (4 * d.natAbs))) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_univ _
    · intro n1 h1 n2 h2 heq
      rw [Finset.mem_range] at h1 h2
      have hval := congr_arg ZMod.val heq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hval
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro n _
      exact (chiDirichlet_natCast hd n).symm
  have hcast : ((∑ n ∈ Finset.range (4 * d.natAbs), chiReal d n : ℝ) : ℂ) = 0 := by
    push_cast; rw [hbij, hsum_zmod]
  exact Complex.ofReal_eq_zero.mp hcast

/-- Bounded partial sums of `χ_d`: `|∑_{n = 1}^N χ_d(n)| ≤ 4 |d|` for every `N : ℕ`. -/
lemma abs_sum_chiReal_Icc_le {d : ℤ} (hd_sq : ¬ IsSquare d) (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, chiReal d n| ≤ (4 * d.natAbs : ℝ) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  set Q : ℕ := 4 * d.natAbs
  have hQ_pos : 0 < Q := by have := Int.natAbs_pos.mpr hd; omega
  have hrange_eq : ∑ n ∈ Finset.Icc 1 N, chiReal d n =
      ∑ n ∈ Finset.range (N + 1), chiReal d n := by
    have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp), chiReal_zero hd, zero_add]
  rw [hrange_eq]
  -- Reduce N + 1 modulo Q by induction on (N + 1) / Q:
  suffices hgen : ∀ M : ℕ, |∑ n ∈ Finset.range M, chiReal d n| ≤ (Q : ℝ) by
    simpa [Q] using hgen (N + 1)
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hlt : M < Q
    · calc |∑ n ∈ Finset.range M, chiReal d n|
          ≤ ∑ n ∈ Finset.range M, |chiReal d n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => abs_chiReal_le_one d n
        _ = (M : ℝ) := by simp
        _ ≤ (Q : ℝ) := by exact_mod_cast hlt.le
    · have hge : Q ≤ M := le_of_not_gt hlt
      have hsplit : ∑ n ∈ Finset.range M, chiReal d n =
          (∑ n ∈ Finset.range (M - Q), chiReal d n) +
            ∑ j ∈ Finset.range Q, chiReal d (j + (M - Q)) := by
        have hM_eq : M = (M - Q) + Q := (Nat.sub_add_cancel hge).symm
        conv_lhs => rw [hM_eq]
        rw [Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [add_comm]
      -- Every block of length Q sums to 0 by periodicity!
      have hblock0 : ∀ K : ℕ, ∑ j ∈ Finset.range Q, chiReal d (j + K) = 0 := by
        intro K
        induction K with
        | zero =>
          simpa using sum_chiReal_range_period_eq_zero hd_sq
        | succ K ihK =>
          have hstep : (∑ j ∈ Finset.range Q, chiReal d (j + (K + 1))) -
              (∑ j ∈ Finset.range Q, chiReal d (j + K)) =
              chiReal d (K + Q) - chiReal d K := by
            have h1 : ∑ j ∈ Finset.range Q, chiReal d (j + (K + 1)) =
                ∑ j ∈ Finset.Ico 1 (Q + 1), chiReal d (j + K) := by
              refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range] at hj
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              · intro j1 _ j2 _ h; omega
              · intro j hj; rw [Finset.mem_Ico] at hj
                exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro j _; congr 1; omega
            have h2 : ∑ j ∈ Finset.range Q, chiReal d (j + K) =
                chiReal d K + ∑ j ∈ Finset.Ico 1 Q, chiReal d (j + K) := by
              rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hQ_pos, zero_add]
            have h3 : ∑ j ∈ Finset.Ico 1 (Q + 1), chiReal d (j + K) =
                (∑ j ∈ Finset.Ico 1 Q, chiReal d (j + K)) + chiReal d (Q + K) := by
              rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ Q)]
            rw [h1, h2, h3, add_comm Q K]
            ring
          rw [chiReal_periodic hd K, sub_self] at hstep
          linarith
      rw [hsplit, hblock0 (M - Q), add_zero]
      exact ih (M - Q) (Nat.sub_lt (lt_of_lt_of_le hQ_pos hge) hQ_pos)

/-! ### Special Value `L(1, χ_d) > 0`, Quantitative `O_d(1/N)` Tail, and Hyperbola Bound -/

/-- Partial character sum `S_χ(n) = ∑_{k=1}^n χ_d(k)`. -/
def sumChiReal (d : ℤ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, chiReal d k

lemma sumChiReal_succ (d : ℤ) (n : ℕ) :
    sumChiReal d (n + 1) = sumChiReal d n + chiReal d (n + 1) := by
  unfold sumChiReal
  have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), add_comm]

lemma abs_sumChiReal_le {d : ℤ} (hd_sq : ¬ IsSquare d) (n : ℕ) :
    |sumChiReal d n| ≤ (4 * d.natAbs : ℝ) :=
  abs_sum_chiReal_Icc_le hd_sq n

/-- Summation by parts for `∑_{n=1}^N χ_d(n) w(n)`. -/
lemma sum_chiReal_mul_by_parts (d : ℤ) (w : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, chiReal d n * w n =
      (∑ n ∈ Finset.Ico 1 N, sumChiReal d n * (w n - w (n + 1))) +
        sumChiReal d N * w N := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [sumChiReal]
  | succ m hm ih =>
    have h_icc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_icc, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), add_comm _ (∑ n ∈ Finset.Icc 1 m, _),
      ih, Finset.sum_Ico_succ_top hm]
    have hchi : chiReal d (m + 1) = sumChiReal d (m + 1) - sumChiReal d m := by
      linarith [sumChiReal_succ d m]
    rw [hchi]; ring

/-- Elementary uniform `3 / n²` majorant on `n^(-σ) - (n + 1)^(-σ)` for all `σ ∈ [1, 2]` and `n ≥ 1`
(no calculus needed). -/
private lemma rpow_neg_sub_le_three_div_sq {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ∧
      (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 3 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [sub_nonneg, Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos σ)
      (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast (Nat.le_succ n)) (by linarith))
  refine ⟨hnonneg, ?_⟩
  have hfac : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) =
      (n : ℝ) ^ (-σ) * (1 - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ) := by
    have h1 := (Real.rpow_pos_of_pos hn_pos σ).ne'
    have h2 := (Real.rpow_pos_of_pos hn1_pos σ).ne'
    rw [Real.div_rpow hn_pos.le hn1_pos.le, Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le]
    field_simp [h1, h2]
  rw [hfac]
  have hpow_n : (n : ℝ) ^ (-σ) ≤ (n : ℝ)⁻¹ := by
    calc (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ = (n : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
  have hratio_pos : 0 < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hn_pos hn1_pos
  have hratio_le1 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hn1_pos).mpr (by exact_mod_cast (Nat.le_succ n))
  have hratio_pow : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 (by exact_mod_cast hσ2)
  have h1_sub_nn : 0 ≤ 1 - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ := by
    have : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ ≤ 1 :=
      Real.rpow_le_one hratio_pos.le hratio_le1 (by linarith)
    linarith
  calc (n : ℝ) ^ (-σ) * (1 - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ)
      ≤ (n : ℝ)⁻¹ * (1 - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul hpow_n (by linarith) h1_sub_nn (by positivity)
    _ ≤ 3 / (n : ℝ) ^ 2 := by
        push_cast
        rw [inv_eq_one_div, div_pow, one_div_mul_eq_div]
        have hn1_sq_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
        have hrew : (1 - (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) / (n : ℝ) =
            (2 * (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by
          field_simp [hn_pos.ne', hn1_sq_pos.ne']; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- Special value `L(1, χ_d) = Re(L(χ_d, 1))` of the auxiliary modulus-`4 |d|` Dirichlet character
`χ_d` (with `LOneChi 0 = 0`; related to the primitive Artin `L`-value `L(1, χ_{K_d})` of
`K_d = ℚ(√d)` by the finite Euler factor `∏_{p ∣ 4 |d|} (1 - χ_{K_d}(p) p⁻¹)`). -/
def LOneChi (d : ℤ) : ℝ :=
  if hd : d = 0 then 0
  else
    letI : NeZero (4 * d.natAbs) := ⟨by have := Int.natAbs_pos.mpr hd; omega⟩
    ((chiDirichlet hd).LFunction 1).re

/-- Strict positivity `L(1, χ_d) > 0` of the auxiliary modulus-`4 |d|` Dirichlet `L`-value for every
non-square integer `d`. -/
theorem LOneChi_pos {d : ℤ} (hd_sq : ¬ IsSquare d) : 0 < LOneChi d := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  let _ : NeZero (4 * d.natAbs) := ⟨by have := Int.natAbs_pos.mpr hd; omega⟩
  unfold LOneChi
  rw [dif_neg hd]
  have hχ_ne : chiDirichlet hd ≠ 1 := chiDirichlet_ne_one hd_sq hd
  have hL1_ne : (chiDirichlet hd).LFunction 1 ≠ 0 :=
    DirichletCharacter.LFunction_apply_one_ne_zero hχ_ne
  -- For every real x > 1, L(χ_d, x) is real and strictly positive via its Euler product exp(∑ -log):
  have hreal_pos : ∀ x : ℝ, 1 < x →
      ((chiDirichlet hd).LFunction (x : ℂ)).im = 0 ∧
        0 < ((chiDirichlet hd).LFunction (x : ℂ)).re := by
    intro x hx
    have hx_re : 1 < ((x : ℂ)).re := by simpa using hx
    rw [DirichletCharacter.LFunction_eq_LSeries (chiDirichlet hd) hx_re,
      ← DirichletCharacter.LSeries_eulerProduct_exp_log (chiDirichlet hd) hx_re]
    let termR : Nat.Primes → ℝ := fun p => -Real.log (1 - chiReal d p.1 * (p.1 : ℝ) ^ (-x))
    have hterm_eq : (fun p : Nat.Primes =>
        -Complex.log (1 - chiDirichlet hd p.1 * (p.1 : ℂ) ^ (-(x : ℂ)))) =
        fun p : Nat.Primes => (termR p : ℂ) := by
      ext p
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
      have hp_ge2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
      have hrpow_lt1 : (p.1 : ℝ) ^ (-x) < 1 := by
        rw [Real.rpow_neg hp_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
      have harg_pos : 0 < 1 - chiReal d p.1 * (p.1 : ℝ) ^ (-x) := by
        have habs : |chiReal d p.1 * (p.1 : ℝ) ^ (-x)| ≤ (p.1 : ℝ) ^ (-x) := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
          exact mul_le_of_le_one_left (by positivity) (abs_chiReal_le_one d p.1)
        linarith [le_abs_self (chiReal d p.1 * (p.1 : ℝ) ^ (-x))]
      have hcast_in : (1 - chiDirichlet hd p.1 * (p.1 : ℂ) ^ (-(x : ℂ))) =
          ((1 - chiReal d p.1 * (p.1 : ℝ) ^ (-x) : ℝ) : ℂ) := by
        have hchi_p : chiDirichlet hd (p.1 : ZMod (4 * d.natAbs)) = (chiReal d p.1 : ℂ) :=
          chiDirichlet_natCast hd p.1
        have hcpow : ((p.1 : ℂ) ^ (-(x : ℂ))) = (((p.1 : ℝ) ^ (-x) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            Complex.ofReal_cpow hp_pos.le (-x)]
        rw [hchi_p, hcpow]; push_cast; rfl
      rw [hcast_in, ← Complex.ofReal_log harg_pos.le, ← Complex.ofReal_neg]
    rw [hterm_eq, ← Complex.ofReal_tsum, ← Complex.ofReal_exp]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Real.exp_pos _⟩
  have hcont : Continuous fun x : ℝ => (chiDirichlet hd).LFunction (x : ℂ) :=
    (DirichletCharacter.differentiable_LFunction hχ_ne).continuous.comp Complex.continuous_ofReal
  let xseq : ℕ → ℝ := fun n => (1 : ℝ) + ((n : ℝ) + 1)⁻¹
  have hxseq_gt1 : ∀ n : ℕ, 1 < xseq n := fun n => by
    dsimp [xseq]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hseq_tendsto : Tendsto xseq atTop (𝓝 1) := by
    simpa [xseq] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hL_tendsto : Tendsto (fun n : ℕ => (chiDirichlet hd).LFunction (xseq n : ℂ))
      atTop (𝓝 ((chiDirichlet hd).LFunction 1)) := by
    have hcomp := (hcont.tendsto (1 : ℝ)).comp hseq_tendsto
    simpa [Function.comp_def] using hcomp
  have him_zero : ((chiDirichlet hd).LFunction 1).im = 0 := by
    have him_t : Tendsto (fun n : ℕ => ((chiDirichlet hd).LFunction (xseq n : ℂ)).im)
        atTop (𝓝 (((chiDirichlet hd).LFunction 1).im)) :=
      (Complex.continuous_im.continuousAt.tendsto).comp hL_tendsto
    have him_c : (fun n : ℕ => ((chiDirichlet hd).LFunction (xseq n : ℂ)).im) = fun _ => 0 := by
      ext n; exact (hreal_pos (xseq n) (hxseq_gt1 n)).1
    rw [him_c] at him_t
    exact tendsto_nhds_unique him_t tendsto_const_nhds
  have hre_nonneg : 0 ≤ ((chiDirichlet hd).LFunction 1).re := by
    have hre_t : Tendsto (fun n : ℕ => ((chiDirichlet hd).LFunction (xseq n : ℂ)).re)
        atTop (𝓝 (((chiDirichlet hd).LFunction 1).re)) :=
      (Complex.continuous_re.continuousAt.tendsto).comp hL_tendsto
    exact ge_of_tendsto' hre_t fun n => (hreal_pos (xseq n) (hxseq_gt1 n)).2.le
  have hre_ne : ((chiDirichlet hd).LFunction 1).re ≠ 0 := by
    intro hre0
    apply hL1_ne
    exact Complex.ext hre0 him_zero
  exact lt_of_le_of_ne hre_nonneg hre_ne.symm

/-- Exact Abel-summation series identity for `L(1, χ_d)` and quantitative `O_d(1/N)` convergence of
`∑_{n=1}^N χ_d(n) / n` to `L(1, χ_d)`. -/
theorem abs_sum_chiReal_div_sub_LOneChi_le {d : ℤ} (hd_sq : ¬ IsSquare d) {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, chiReal d n / (n : ℝ)) - LOneChi d| ≤
      (8 * d.natAbs : ℝ) / (N : ℝ) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  let _ : NeZero (4 * d.natAbs) := ⟨by have := Int.natAbs_pos.mpr hd; omega⟩
  set Q : ℝ := (4 * d.natAbs : ℝ)
  -- Step 1: Identify LOneChi d = ∑' m : ℕ, sumChiReal d (m + 1) * (1 / (m + 1) - 1 / (m + 2))
  let F : ℝ → ℕ → ℝ := fun σ m =>
    sumChiReal d (m + 1) * (((m + 1 : ℕ) : ℝ) ^ (-σ) - ((m + 2 : ℕ) : ℝ) ^ (-σ))
  have hbound_S : Summable fun m : ℕ => 3 * Q / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have hsq : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := by
      simpa using Real.summable_one_div_nat_pow.mpr one_lt_two
    have hshift := (hsq.comp_injective (fun a b h => Nat.succ.inj h)).mul_left (3 * Q)
    refine hshift.congr fun m => ?_
    dsimp; ring
  have hF_le : ∀ {σ : ℝ}, 1 ≤ σ → σ ≤ 2 → ∀ m : ℕ, ‖F σ m‖ ≤ 3 * Q / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    intro σ hσ1 hσ2 m
    rw [Real.norm_eq_abs]
    dsimp [F]
    have hdiff := rpow_neg_sub_le_three_div_sq hσ1 hσ2 (by omega : 1 ≤ m + 1)
    rw [abs_mul, abs_of_nonneg hdiff.1]
    calc |sumChiReal d (m + 1)| * (((m + 1 : ℕ) : ℝ) ^ (-σ) - ((m + 2 : ℕ) : ℝ) ^ (-σ))
        ≤ Q * (3 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul (abs_sumChiReal_le hd_sq (m + 1)) hdiff.2 hdiff.1 (by dsimp [Q]; positivity)
      _ = 3 * Q / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hF_summable : ∀ {σ : ℝ}, 1 ≤ σ → σ ≤ 2 → Summable (F σ) := fun hσ1 hσ2 =>
    (hbound_S.of_nonneg_of_le (fun _ => norm_nonneg _) (hF_le hσ1 hσ2)).of_norm
  -- For σ ∈ (1, 2], ∑' m, F σ m = ((chiDirichlet hd).LFunction σ).re:
  have hF_eq_L : ∀ {σ : ℝ}, 1 < σ → σ ≤ 2 →
      (∑' m : ℕ, F σ m) = ((chiDirichlet hd).LFunction (σ : ℂ)).re := by
    intro σ hσ1 hσ2
    have hσ_re : 1 < ((σ : ℂ)).re := by simpa using hσ1
    have hterm_re : ∀ n : ℕ,
        (LSeries.term (fun n => (chiDirichlet hd n : ℂ)) (σ : ℂ) n).re =
          if n = 0 then 0 else chiReal d n * (n : ℝ) ^ (-σ) := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [LSeries.term_of_ne_zero hn0, chiDirichlet_natCast hd n]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le σ]
        rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re, if_neg hn0,
          Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    have hL_tendsto_part :
        Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 (M + 1), chiReal d n * (n : ℝ) ^ (-σ))
          atTop (𝓝 (((chiDirichlet hd).LFunction (σ : ℂ)).re)) := by
      have hc_sum := ((ZMod.LSeriesSummable_of_one_lt_re (chiDirichlet hd) hσ_re).hasSum.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 2)
      rw [← LSeries, ← DirichletCharacter.LFunction_eq_LSeries (chiDirichlet hd) hσ_re] at hc_sum
      have hsum_re : Tendsto
          (fun M : ℕ => (∑ n ∈ Finset.range (M + 2),
            LSeries.term (fun n => (chiDirichlet hd n : ℂ)) (σ : ℂ) n).re)
          atTop (𝓝 (((chiDirichlet hd).LFunction (σ : ℂ)).re)) :=
        (Complex.continuous_re.continuousAt.tendsto).comp hc_sum
      refine hsum_re.congr fun M => ?_
      rw [Complex.re_sum]
      simp_rw [hterm_re]
      have h0 : Finset.range (M + 2) = insert 0 (Finset.Icc 1 (M + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun n hn => if_neg (by have := (Finset.mem_Icc.mp hn).1; omega)
    -- Compare with summation by parts:
    have hF_part := (hF_summable hσ1.le hσ2).hasSum.tendsto_sum_nat
    have hrem0 : Tendsto (fun M : ℕ => sumChiReal d (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (-σ))
        atTop (𝓝 0) := by
      have hr0 : Tendsto (fun M : ℕ => Q * ((M + 1 : ℕ) : ℝ) ^ (-σ)) atTop (𝓝 0) := by
        simpa [mul_zero] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < σ)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).const_mul Q
      refine squeeze_zero_norm (fun M => ?_) hr0
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      exact mul_le_mul_of_nonneg_right (abs_sumChiReal_le hd_sq (M + 1)) (by positivity)
    have hrhs_tendsto := hF_part.add hrem0
    rw [add_zero] at hrhs_tendsto
    have heq_seq : (fun M : ℕ => ∑ m ∈ Finset.range M, F σ m +
        sumChiReal d (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (-σ)) =
        fun M : ℕ => ∑ n ∈ Finset.Icc 1 (M + 1), chiReal d n * (n : ℝ) ^ (-σ) := by
      ext M
      rw [sum_chiReal_mul_by_parts d (fun n => (n : ℝ) ^ (-σ)) (by omega : 1 ≤ M + 1)]
      congr 1
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m1 _ m2 _ h; omega
      · intro n hn; rw [Finset.mem_Ico] at hn
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; rfl
    exact tendsto_nhds_unique (hrhs_tendsto.congr (congr_fun heq_seq)) hL_tendsto_part
  -- Take σ_k = 1 + 1 / (k + 1) → 1⁺ by dominated convergence:
  let σseq : ℕ → ℝ := fun k => (1 : ℝ) + ((k : ℝ) + 1)⁻¹
  have hσ_gt1 : ∀ k : ℕ, 1 < σseq k := fun k => by
    dsimp [σseq]
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hσ_le2 : ∀ k : ℕ, σseq k ≤ 2 := fun k => by
    dsimp [σseq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    linarith
  have hσ_lim : Tendsto σseq atTop (𝓝 1) := by
    simpa [σseq] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hdom : Tendsto (fun k : ℕ => ∑' m : ℕ, F (σseq k) m) atTop (𝓝 (∑' m : ℕ, F 1 m)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_S (fun m => ?_) ?_
    · dsimp [F]
      refine tendsto_const_nhds.mul (Tendsto.sub ?_ ?_)
      · exact (ContinuousAt.tendsto (Real.continuousAt_const_rpow (by positivity))).comp hσ_lim.neg
      · exact (ContinuousAt.tendsto (Real.continuousAt_const_rpow (by positivity))).comp hσ_lim.neg
    · exact Eventually.of_forall fun k m => hF_le (hσ_gt1 k).le (hσ_le2 k) m
  have hL_cont : Tendsto (fun k : ℕ => ((chiDirichlet hd).LFunction (σseq k : ℂ)).re)
      atTop (𝓝 (LOneChi d)) := by
    unfold LOneChi; rw [dif_neg hd]
    have hc : Continuous fun x : ℝ => ((chiDirichlet hd).LFunction (x : ℂ)).re :=
      Complex.continuous_re.comp
        ((DirichletCharacter.differentiable_LFunction (chiDirichlet_ne_one hd_sq hd)).continuous.comp
          Complex.continuous_ofReal)
    have hcomp := (hc.tendsto (1 : ℝ)).comp hσ_lim
    simpa [Function.comp_def] using hcomp
  have hLOne_eq_F1 : LOneChi d = ∑' m : ℕ, F 1 m :=
    tendsto_nhds_unique (hL_cont.congr fun k => (hF_eq_L (hσ_gt1 k) (hσ_le2 k)).symm) hdom
  -- Step 2: Estimate |(∑_{n=1}^N χ_d(n) / n) - ∑' m, F 1 m| ≤ 2 Q / N = 8 |d| / N!
  have hpart_N : ∑ n ∈ Finset.Icc 1 N, chiReal d n / (n : ℝ) =
      (∑ m ∈ Finset.range (N - 1), F 1 m) + sumChiReal d N / (N : ℝ) := by
    have h1 := sum_chiReal_mul_by_parts d (fun n => (n : ℝ)⁻¹) hN
    simp_rw [← div_eq_mul_inv] at h1
    rw [h1]
    congr 1
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ico] at hn; exact Finset.mem_range.mpr (by omega)
    · intro n1 h1 n2 h2 h; rw [Finset.mem_Ico] at h1 h2; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; rw [Finset.mem_Ico] at hn
      have hn1 : n - 1 + 1 = n := by omega
      have hn2 : n - 1 + 2 = n + 1 := by omega
      dsimp [F]
      rw [hn1, hn2, Real.rpow_neg_one, Real.rpow_neg_one]
  rw [hpart_N, hLOne_eq_F1]
  have htsum_split : (∑' m : ℕ, F 1 m) =
      (∑ m ∈ Finset.range (N - 1), F 1 m) + ∑' k : ℕ, F 1 (k + (N - 1)) :=
    ((hF_summable le_rfl (by norm_num)).sum_add_tsum_nat_add (N - 1)).symm
  rw [htsum_split]
  have hdiff_eq : ((∑ m ∈ Finset.range (N - 1), F 1 m) + sumChiReal d N / (N : ℝ)) -
      ((∑ m ∈ Finset.range (N - 1), F 1 m) + ∑' k : ℕ, F 1 (k + (N - 1))) =
      sumChiReal d N / (N : ℝ) - ∑' k : ℕ, F 1 (k + (N - 1)) := by ring
  rw [hdiff_eq]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hterm1 : |sumChiReal d N / (N : ℝ)| ≤ Q / (N : ℝ) := by
    rw [abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (abs_sumChiReal_le hd_sq N) hN_pos.le
  -- Bound |∑' k, F 1 (k + (N - 1))| ≤ Q / N via telescoping series Q * (1/(k+N) - 1/(k+N+1)):
  have htel_hasSum : HasSum (fun k : ℕ => Q * (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹))
      (Q / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have htel_fin : ∀ M : ℕ,
          ∑ k ∈ Finset.range M, Q * (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) =
            Q / (N : ℝ) - Q / ((M + N : ℕ) : ℝ) := by
        intro M
        induction M with
        | zero => simp [div_eq_mul_inv]
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [htel_fin]
      have h0 : Tendsto (fun M : ℕ => Q / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) := by
        simp_rw [div_eq_mul_inv]
        simpa [mul_zero] using
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat N))).const_mul Q
      simpa using (tendsto_const_nhds (x := Q / (N : ℝ))).sub h0
    · intro k
      have hk_le : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
      have hinv_le : ((k + N + 1 : ℕ) : ℝ)⁻¹ ≤ ((k + N : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast (by omega : 0 < k + N)) hk_le
      exact mul_nonneg (by dsimp [Q]; positivity) (sub_nonneg.mpr hinv_le)
  have hF_shift_le : ∀ k : ℕ,
      ‖F 1 (k + (N - 1))‖ ≤ Q * (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) := by
    intro k
    rw [Real.norm_eq_abs]
    dsimp [F]
    have hk1 : k + (N - 1) + 1 = k + N := by omega
    have hk2 : k + (N - 1) + 2 = k + N + 1 := by omega
    rw [hk1, hk2, Real.rpow_neg_one, Real.rpow_neg_one]
    have hinv_nn : 0 ≤ ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹ := by
      rw [sub_nonneg]
      exact inv_anti₀ (by exact_mod_cast (by omega : 0 < k + N))
        (by exact_mod_cast (Nat.le_succ _))
    rw [abs_mul, abs_of_nonneg hinv_nn]
    exact mul_le_mul_of_nonneg_right (abs_sumChiReal_le hd_sq (k + N)) hinv_nn
  have hterm2 : |∑' k : ℕ, F 1 (k + (N - 1))| ≤ Q / (N : ℝ) := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' k : ℕ, F 1 (k + (N - 1))‖
        ≤ ∑' k : ℕ, ‖F 1 (k + (N - 1))‖ :=
          norm_tsum_le_tsum_norm
            (((hF_summable le_rfl (by norm_num)).comp_injective
              (fun a b h => Nat.add_right_cancel h)).norm)
      _ ≤ ∑' k : ℕ, Q * (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) :=
          Summable.tsum_le_tsum hF_shift_le
            (((hF_summable le_rfl (by norm_num)).comp_injective
              (fun a b h => Nat.add_right_cancel h)).norm)
            htel_hasSum.summable
      _ = Q / (N : ℝ) := htel_hasSum.tsum_eq
  calc |sumChiReal d N / (N : ℝ) - ∑' k : ℕ, F 1 (k + (N - 1))|
      ≤ |sumChiReal d N / (N : ℝ)| + |∑' k : ℕ, F 1 (k + (N - 1))| := abs_sub _ _
    _ ≤ Q / (N : ℝ) + Q / (N : ℝ) := add_le_add hterm1 hterm2
    _ = (8 * d.natAbs : ℝ) / (N : ℝ) := by dsimp [Q]; ring

/-! ### Convolution `(1 * χ_d)(m)`, Pointwise Majoration of `ν_d(m)`, and Hyperbola Asymptotic -/

/-- Dirichlet convolution `(1 * χ_d)(m) = ∑_{b ∣ m} χ_d(b)`. -/
def oneConvChi (d : ℤ) (m : ℕ) : ℝ :=
  ∑ b ∈ m.divisors, chiReal d b

lemma oneConvChi_one (d : ℤ) : oneConvChi d 1 = 1 := by
  simp [oneConvChi, chiReal_one]

lemma oneConvChi_mul_of_coprime {d : ℤ} (hd : d ≠ 0) {m1 m2 : ℕ} (hcop : Nat.Coprime m1 m2) :
    oneConvChi d (m1 * m2) = oneConvChi d m1 * oneConvChi d m2 := by
  unfold oneConvChi
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨b1, b2⟩ hb
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hb
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hb.1.1 hb.2.1, mul_ne_zero hb.1.2 hb.2.2⟩
  · rintro ⟨b1, b2⟩ hb ⟨c1, c2⟩ hc heq
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hb hc
    dsimp only at heq
    have hb1_c1 : b1 ∣ c1 :=
      (hcop.of_dvd_left hb.1.1 |>.of_dvd_right hc.2.1).dvd_of_dvd_mul_right
        ⟨b2, heq.symm⟩
    have hc1_b1 : c1 ∣ b1 :=
      (hcop.of_dvd_left hc.1.1 |>.of_dvd_right hb.2.1).dvd_of_dvd_mul_right
        ⟨c2, heq⟩
    have h1 : b1 = c1 := Nat.dvd_antisymm hb1_c1 hc1_b1
    subst h1
    have hb1_pos : 0 < b1 := Nat.pos_of_ne_zero (fun h0 => hb.1.2 (zero_dvd_iff.mp (h0 ▸ hb.1.1)))
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hb1_pos heq)
  · intro b hb
    rw [Nat.mem_divisors] at hb
    set b1 : ℕ := Nat.gcd b m1
    set b2 : ℕ := Nat.gcd b m2
    have hb_eq : b1 * b2 = b := by
      have hcop_b : Nat.Coprime b1 b2 :=
        hcop.of_dvd_left (Nat.gcd_dvd_right b m1) |>.of_dvd_right (Nat.gcd_dvd_right b m2)
      apply Nat.dvd_antisymm
      · exact hcop_b.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left b m1) (Nat.gcd_dvd_left b m2)
      · have h1 : b ∣ b * m2 := dvd_mul_right b m2
        have h2 : b ∣ m1 * b := dvd_mul_left b m1
        -- b ∣ gcd(b*m2, m1*b) = b * gcd(m2, m1) = b, wait:
        -- simpler: for every prime power p^k ∣ b, p^k ∣ m1 * m2 -> p^k ∣ m1 or p^k ∣ m2!
        have hdvd_g : b ∣ Nat.gcd (b * m1) (m1 * m2) :=
          Nat.dvd_gcd (dvd_mul_right b m1) hb.1
        -- gcd(b, m1 * m2) = gcd(b, m1) * gcd(b, m2) for Coprime m1 m2!
        have hgcd_mul := hcop.gcd_mul b
        rw [Nat.gcd_eq_left hb.1] at hgcd_mul
        exact hgcd_mul ▸ dvd_refl _
    refine ⟨(b1, b2), ?_, hb_eq⟩
    have hm1_ne : m1 ≠ 0 := (mul_ne_zero_iff.mp hb.2).1
    have hm2_ne : m2 ≠ 0 := (mul_ne_zero_iff.mp hb.2).2
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right b m1, hm1_ne⟩, ⟨Nat.gcd_dvd_right b m2, hm2_ne⟩⟩
  · rintro ⟨b1, b2⟩ _
    exact (chiReal_mul hd b1 b2).symm

lemma oneConvChi_prime_pow {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    oneConvChi d (p ^ k) = ∑ j ∈ Finset.range (k + 1), (chiReal d p) ^ j := by
  have hpow_chi : ∀ j : ℕ, chiReal d (p ^ j) = (chiReal d p) ^ j := by
    intro j
    induction j with
    | zero => simp [chiReal_one]
    | succ j ih => rw [pow_succ, pow_succ, chiReal_mul hd, ih]
  unfold oneConvChi
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => hpow_chi j

lemma oneConvChi_prime_pow_nonneg_and_nuMod_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ oneConvChi d (p ^ k) ∧
      (nuMod d (p ^ k) : ℝ) ≤
        (if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) * oneConvChi d (p ^ k) := by
  rw [oneConvChi_prime_pow hd hp k]
  by_cases hp_dvd : p ∣ 4 * d.natAbs
  · have hnot_cop : ¬ Nat.Coprime p (4 * d.natAbs) := fun hc =>
      hp.not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl p) hp_dvd)
    have hchi0 : chiReal d p = 0 := by unfold chiReal; rw [if_neg hnot_cop]
    have hsum1 : ∑ j ∈ Finset.range (k + 1), (chiReal d p) ^ j = 1 := by
      rw [Finset.sum_range_succ']
      simp [hchi0]
    rw [hsum1, if_pos hp_dvd, mul_one]
    exact ⟨zero_le_one, by exact_mod_cast nuMod_prime_pow_le hd hp k⟩
  · have hcop : Nat.Coprime p (4 * d.natAbs) := (hp.coprime_iff_not_dvd).mpr hp_dvd
    rw [if_neg hp_dvd, one_mul, nuMod_prime_pow_eq_one_add_chiReal hd hp hcop hk]
    have hchi_cases : chiReal d p = 1 ∨ chiReal d p = -1 := by
      unfold chiReal; rw [if_pos hcop]
      rcases jacobiSym.eq_one_or_neg_one (int_gcd_eq_one_of_coprime_four_mul hcop) with h1 | hm1
      · left; rw [h1]; norm_num
      · right; rw [hm1]; norm_num
    rcases hchi_cases with h1 | hm1
    · rw [h1]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact ⟨by positivity, by
        push_cast
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith⟩
    · rw [hm1]
      have halt : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j =
          if Even m then 1 else 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          by_cases hm_ev : Even m
          · have hm1_not : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm_ev
            rw [if_pos hm_ev, if_neg hm1_not]
            obtain ⟨r, rfl⟩ := hm_ev
            rw [pow_succ, Even.neg_one_pow ⟨r, rfl⟩]
            ring
          · have hm1_ev : Even (m + 1) := by simpa [Nat.even_add_one] using hm_ev
            rw [if_neg hm_ev, if_pos hm1_ev, zero_add]
            obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hm_ev
            rw [pow_succ, Odd.neg_one_pow ⟨r, rfl⟩]
            ring
      rw [halt k]
      split_ifs <;> constructor <;> norm_num

lemma oneConvChi_nonneg {d : ℤ} (hd : d ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ oneConvChi d m := by
  revert hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; rw [oneConvChi_one]; exact zero_le_one
    · set p : ℕ := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨k, m', hpm', hm_eq⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hp.ne_one
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_z : k = 0 := by omega
        rw [hk_z, pow_zero, one_mul] at hm_eq
        exact hpm' (hm_eq ▸ Nat.minFac_dvd m)
      have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; omega
      have hm'_lt : m' < m := by
        calc m' = 1 * m' := (one_mul m').symm
          _ < p ^ k * m' := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by omega)) hm'_pos
          _ = m := hm_eq.symm
      have hcop : Nat.Coprime (p ^ k) m' := ((hp.coprime_iff_not_dvd).mpr hpm').pow_left k
      rw [hm_eq, oneConvChi_mul_of_coprime hd hcop]
      exact mul_nonneg (oneConvChi_prime_pow_nonneg_and_nuMod_le hd hp hk1).1 (ih m' hm'_lt hm'_pos)

/-- Pointwise majoration `ν_d(m) ≤ (4 |d|)^{4 |d|} · (1 * χ_d)(m)` for fixed `d ≠ 0` and all `m ≥ 1`. -/
lemma nuMod_le_const_mul_oneConvChi {d : ℤ} (hd : d ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (nuMod d m : ℝ) ≤ ((4 * d.natAbs : ℝ) ^ (4 * d.natAbs)) * oneConvChi d m := by
  set Sbad : ℕ → Finset ℕ := fun n => n.primeFactors.filter (· ∣ 4 * d.natAbs)
  have hQ_ge1 : (1 : ℝ) ≤ (4 * d.natAbs : ℝ) := by
    have := Int.natAbs_pos.mpr hd; exact_mod_cast (by omega : 1 ≤ 4 * d.natAbs)
  have hind : ∀ n : ℕ, 1 ≤ n →
      (nuMod d n : ℝ) ≤ ((4 * d.natAbs : ℝ) ^ #(Sbad n)) * oneConvChi d n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1; simp [Sbad, nuMod_one, oneConvChi_one]
      · set p : ℕ := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        obtain ⟨k, m', hpm', hn_eq⟩ :=
          Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk_z : k = 0 := by omega
          rw [hk_z, pow_zero, one_mul] at hn_eq
          exact hpm' (hn_eq ▸ Nat.minFac_dvd n)
        have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn_eq; omega
        have hm'_lt : m' < n := by
          calc m' = 1 * m' := (one_mul m').symm
            _ < p ^ k * m' := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by omega)) hm'_pos
            _ = n := hn_eq.symm
        have hcop : Nat.Coprime (p ^ k) m' := ((hp.coprime_iff_not_dvd).mpr hpm').pow_left k
        have hp_not_m' : p ∉ Sbad m' := by
          dsimp [Sbad]; rw [Finset.mem_filter, Nat.mem_primeFactors]; tauto
        have hSbad_eq : Sbad n = if p ∣ 4 * d.natAbs then insert p (Sbad m') else Sbad m' := by
          ext q
          dsimp [Sbad]
          rw [hn_eq, hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp]
          split_ifs with hpd
          · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hqm', hqd⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hqm', hqd⟩
            · rintro (rfl | ⟨hqm', hqd⟩)
              · exact ⟨Or.inl rfl, hpd⟩
              · exact ⟨Or.inr hqm', hqd⟩
          · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hqm', hqd⟩
              · exact (hpd hqd).elim
              · exact ⟨hqm', hqd⟩
            · rintro ⟨hqm', hqd⟩
              exact ⟨Or.inr hqm', hqd⟩
        have hpow_card : ((4 * d.natAbs : ℝ) ^ #(Sbad n)) =
            (if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) *
              ((4 * d.natAbs : ℝ) ^ #(Sbad m')) := by
          rw [hSbad_eq]
          split_ifs with hpd
          · rw [Finset.card_insert_of_notMem hp_not_m', pow_succ']
          · rw [one_mul]
        rw [hpow_card, hn_eq, nuMod_mul_of_coprime d hcop, Nat.cast_mul,
          oneConvChi_mul_of_coprime hd hcop]
        have hpp := (oneConvChi_prime_pow_nonneg_and_nuMod_le hd hp hk1).2
        have hm'_ih := ih m' hm'_lt hm'_pos
        calc (nuMod d (p ^ k) : ℝ) * (nuMod d m' : ℝ)
            ≤ ((if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) * oneConvChi d (p ^ k)) *
                (((4 * d.natAbs : ℝ) ^ #(Sbad m')) * oneConvChi d m') :=
              mul_le_mul hpp hm'_ih (by positivity)
                (mul_nonneg (by split_ifs <;> positivity) (oneConvChi_prime_pow_nonneg_and_nuMod_le hd hp hk1).1)
          _ = (if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) *
                (4 * d.natAbs : ℝ) ^ #(Sbad m') *
                (oneConvChi d (p ^ k) * oneConvChi d m') := by ring
  have hcard_le : #(Sbad m) ≤ 4 * d.natAbs := by
    have hsub : Sbad m ⊆ Finset.Icc 1 (4 * d.natAbs) := by
      intro q hq
      dsimp [Sbad] at hq
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
      have hq_le : q ≤ 4 * d.natAbs :=
        Nat.le_of_dvd (by have := Int.natAbs_pos.mpr hd; omega) hq.2
      exact Finset.mem_Icc.mpr ⟨hq.1.1.pos, hq_le⟩
    calc #(Sbad m) ≤ #(Finset.Icc 1 (4 * d.natAbs)) := Finset.card_le_card hsub
      _ = 4 * d.natAbs := by simp
  calc (nuMod d m : ℝ)
      ≤ ((4 * d.natAbs : ℝ) ^ #(Sbad m)) * oneConvChi d m := hind m hm
    _ ≤ ((4 * d.natAbs : ℝ) ^ (4 * d.natAbs)) * oneConvChi d m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ_ge1 hcard_le) (oneConvChi_nonneg hd hm)

/-- Dirichlet hyperbola asymptotic for `∑_{m=1}^M (1 * χ_d)(m) = L(1, χ_d) M + O_d(√M + 1)`. -/
theorem abs_sum_oneConvChi_sub_le {d : ℤ} (hd_sq : ¬ IsSquare d) (M : ℕ) :
    |(∑ m ∈ Finset.Icc 1 M, oneConvChi d m) - LOneChi d * (M : ℝ)| ≤
      (48 * d.natAbs : ℝ) * (Real.sqrt (M : ℝ) + 1) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
  set K : ℕ := Nat.sqrt M
  have hK1 : 1 ≤ K := by
    dsimp [K]; exact Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ M)
  have hK_sq_le : K * K ≤ M := Nat.sqrt_le M
  have hM_lt_K1 : M < (K + 1) * (K + 1) := Nat.lt_succ_sqrt M
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (by rwa [sq])
  -- Step 1: Rewrite ∑_{m=1}^M ∑_{b ∣ m} χ_d(b) as sum over {(a, b) ∈ [1,M]² : a * b ≤ M}:
  set Pairs := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun ab : ℕ × ℕ => ab.1 * ab.2 ≤ M
  have hdouble : ∑ m ∈ Finset.Icc 1 M, oneConvChi d m =
      ∑ ab ∈ Pairs, chiReal d ab.2 := by
    unfold oneConvChi
    rw [← Finset.sum_sigma (Finset.Icc 1 M) (fun m => m.divisors) (fun mb => chiReal d mb.2)]
    refine Finset.sum_bij (fun (mb : Σ _ : ℕ, ℕ) _ => (mb.1 / mb.2, mb.2)) ?_ ?_ ?_ ?_
    · rintro ⟨m, b⟩ hmb
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hmb
      dsimp only at hmb ⊢
      rcases hmb with ⟨⟨hm1, hmM⟩, ⟨hbm, _⟩⟩
      obtain ⟨a, rfl⟩ := hbm
      have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hm1; omega)
      have ha_eq : b * a / b = a := Nat.mul_div_cancel_left a hb_pos
      have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm1; omega)
      have ha_le : a ≤ M := le_trans (Nat.le_mul_of_pos_left a hb_pos) hmM
      have hb_le : b ≤ M := le_trans (Nat.le_mul_of_pos_right b ha_pos) hmM
      rw [ha_eq]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩,
          Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩, by rw [mul_comm]; exact hmM⟩
    · rintro ⟨m1, b1⟩ h1 ⟨m2, b2⟩ h2 heq
      rw [Finset.mem_sigma, Nat.mem_divisors] at h1 h2
      dsimp only at h1 h2 heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hq_eq, hb_eq⟩
      subst hb_eq
      have hm1_eq : (m1 / b1) * b1 = m1 := Nat.div_mul_cancel h1.2.1
      have hm2_eq : (m2 / b1) * b1 = m2 := Nat.div_mul_cancel h2.2.1
      have hm_eq : m1 = m2 := by rw [← hm1_eq, ← hm2_eq, hq_eq]
      subst hm_eq; rfl
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
      rcases hab with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab_le⟩
      have hab_pos : 1 ≤ a * b := Nat.mul_pos ha1 hb1
      refine ⟨⟨a * b, b⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hab_pos, hab_le⟩, ⟨dvd_mul_left b a, Nat.ne_zero_of_lt hab_pos⟩⟩
      · dsimp; rw [Nat.mul_div_cancel a (by omega : 0 < b)]
    · rintro ⟨m, b⟩ _; rfl
  -- Step 2: Partition Pairs into ab.2 ≤ K and K < ab.2:
  set P1 := Pairs.filter fun ab => ab.2 ≤ K
  set P2 := Pairs.filter fun ab => ¬ ab.2 ≤ K
  have hsplit : ∑ ab ∈ Pairs, chiReal d ab.2 =
      (∑ ab ∈ P1, chiReal d ab.2) + ∑ ab ∈ P2, chiReal d ab.2 :=
    (Finset.sum_filter_add_sum_filter_not Pairs (fun ab => ab.2 ≤ K) _).symm
  -- Evaluate P1 = ∑_{b=1}^K χ_d(b) * ⌊M / b⌋:
  have hP1_eval : ∑ ab ∈ P1, chiReal d ab.2 =
      ∑ b ∈ Finset.Icc 1 K, chiReal d b * ((M / b : ℕ) : ℝ) := by
    have hP1_eq : P1 = (Finset.Icc 1 K).biUnion fun b =>
        (Finset.Icc 1 (M / b)).image fun a => (a, b) := by
      ext ⟨a, b⟩
      simp only [P1, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨ha1, haM⟩, ⟨hb1, _⟩⟩, hab_le⟩, hbK⟩
        refine ⟨b, ⟨hb1, hbK⟩, a, ⟨ha1, (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hab_le⟩, rfl⟩
      · rintro ⟨b', ⟨hb1, hbK⟩, a', ⟨ha1, ha_div⟩, heq⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩
        have hab_le : a' * b' ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < b')).mp ha_div
        have haM : a' ≤ M := le_trans (Nat.le_mul_of_pos_right a' (by omega)) hab_le
        have hbM : b' ≤ M := le_trans hbK (le_trans (Nat.le_mul_self K) hK_sq_le)
        exact ⟨⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hab_le⟩, hbK⟩
    rw [hP1_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_image (fun a1 _ a2 _ h => (Prod.mk.injEq _ _ _ _ |>.mp h).1)]
      simp [mul_comm]
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ab h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨a1, _, rfl⟩
      rcases h2 with ⟨a2, _, heq⟩
      exact hne (Prod.mk.injEq _ _ _ _ |>.mp heq).2.symm
  -- Evaluate P2 = ∑_{a=1}^K ∑_{b = K+1}^{M/a} χ_d(b):
  have hP2_eval : ∑ ab ∈ P2, chiReal d ab.2 =
      ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc (K + 1) (M / a), chiReal d b := by
    have hP2_eq : P2 = (Finset.Icc 1 K).biUnion fun a =>
        (Finset.Icc (K + 1) (M / a)).image fun b => (a, b) := by
      ext ⟨a, b⟩
      simp only [P2, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨_, hbM⟩⟩, hab_le⟩, hnot_bK⟩
        have hb_ge : K + 1 ≤ b := by omega
        have haK : a ≤ K := by
          by_contra hnot_aK
          have ha_ge : K + 1 ≤ a := by omega
          have hprod_ge : (K + 1) * (K + 1) ≤ a * b := Nat.mul_le_mul ha_ge hb_ge
          omega
        refine ⟨a, ⟨ha1, haK⟩, b, ⟨hb_ge, ?_⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le (by omega : 0 < a)]
        rw [mul_comm]; exact hab_le
      · rintro ⟨a', ⟨ha1, haK⟩, b', ⟨hb_ge, hb_div⟩, heq⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩
        have hab_le : a' * b' ≤ M := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < a')).mp hb_div
        have haM : a' ≤ M := le_trans haK (le_trans (Nat.le_mul_self K) hK_sq_le)
        have hbM : b' ≤ M := le_trans (Nat.le_mul_of_pos_left b' (by omega)) hab_le
        exact ⟨⟨⟨⟨ha1, haM⟩, ⟨by omega, hbM⟩⟩, hab_le⟩, by omega⟩
    rw [hP2_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun b1 _ b2 _ h => (Prod.mk.injEq _ _ _ _ |>.mp h).2)]
    · intro a1 _ a2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ab h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨b1, _, rfl⟩
      rcases h2 with ⟨b2, _, heq⟩
      exact hne (Prod.mk.injEq _ _ _ _ |>.mp heq).1.symm
  -- Bound |P2 sum| ≤ (8 * d.natAbs) * K:
  have hP2_bound : |∑ ab ∈ P2, chiReal d ab.2| ≤ (8 * d.natAbs : ℝ) * (K : ℝ) := by
    rw [hP2_eval]
    have hinner_le : ∀ a ∈ Finset.Icc 1 K,
        |∑ b ∈ Finset.Icc (K + 1) (M / a), chiReal d b| ≤ (8 * d.natAbs : ℝ) := by
      intro a _
      by_cases hle : K ≤ M / a
      · have hsplit_icc : Finset.Icc 1 (M / a) =
            Finset.Icc 1 K ∪ Finset.Icc (K + 1) (M / a) := by
          ext b; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj_icc : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (M / a)) := by
          rw [Finset.disjoint_left]
          intro b h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hdiff : ∑ b ∈ Finset.Icc (K + 1) (M / a), chiReal d b =
            sumChiReal d (M / a) - sumChiReal d K := by
          unfold sumChiReal
          rw [hsplit_icc, Finset.sum_union hdisj_icc]
          ring
        rw [hdiff]
        calc |sumChiReal d (M / a) - sumChiReal d K|
            ≤ |sumChiReal d (M / a)| + |sumChiReal d K| := abs_sub _ _
          _ ≤ (4 * d.natAbs : ℝ) + (4 * d.natAbs : ℝ) :=
              add_le_add (abs_sumChiReal_le hd_sq (M / a)) (abs_sumChiReal_le hd_sq K)
          _ = (8 * d.natAbs : ℝ) := by ring
      · have hemp : Finset.Icc (K + 1) (M / a) = ∅ :=
          Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, abs_zero]
        positivity
    calc |∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc (K + 1) (M / a), chiReal d b|
        ≤ ∑ a ∈ Finset.Icc 1 K, |∑ b ∈ Finset.Icc (K + 1) (M / a), chiReal d b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 K, (8 * d.natAbs : ℝ) := Finset.sum_le_sum hinner_le
      _ = (8 * d.natAbs : ℝ) * (K : ℝ) := by simp [mul_comm]
  -- Bound |(P1 sum) - LOneChi d * M| ≤ (33 * d.natAbs) * (K + 1):
  have hP1_bound : |(∑ ab ∈ P1, chiReal d ab.2) - LOneChi d * (M : ℝ)| ≤
      (33 * d.natAbs : ℝ) * ((K : ℝ) + 1) := by
    rw [hP1_eval]
    -- Split (M / b : ℕ) = (M : ℝ) / b - (M % b : ℝ) / b:
    have hdiv_decomp : ∀ b ∈ Finset.Icc 1 K,
        chiReal d b * ((M / b : ℕ) : ℝ) =
          (M : ℝ) * (chiReal d b / (b : ℝ)) - chiReal d b * (((M % b : ℕ) : ℝ) / (b : ℝ)) := by
      intro b hb
      have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
      have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
      have hM_eq : (M : ℝ) = (b : ℝ) * ((M / b : ℕ) : ℝ) + ((M % b : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod M b).symm
      field_simp [hb_ne]
      linarith [congr_arg (fun z => chiReal d b * z) hM_eq]
    rw [Finset.sum_congr rfl hdiv_decomp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hrem_le : |∑ b ∈ Finset.Icc 1 K, chiReal d b * (((M % b : ℕ) : ℝ) / (b : ℝ))| ≤
        (K : ℝ) := by
      calc |∑ b ∈ Finset.Icc 1 K, chiReal d b * (((M % b : ℕ) : ℝ) / (b : ℝ))|
          ≤ ∑ b ∈ Finset.Icc 1 K, |chiReal d b * (((M % b : ℕ) : ℝ) / (b : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ Finset.Icc 1 K, (1 : ℝ) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
            have hdiv_nn : 0 ≤ ((M % b : ℕ) : ℝ) / (b : ℝ) :=
              div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have hmod_le : (((M % b : ℕ) : ℝ) / (b : ℝ)) ≤ 1 :=
              (div_le_one (by exact_mod_cast hb_pos)).mpr
                (by exact_mod_cast (Nat.mod_lt M hb_pos).le)
            rw [abs_mul, abs_of_nonneg hdiv_nn]
            calc |chiReal d b| * (((M % b : ℕ) : ℝ) / (b : ℝ))
                ≤ 1 * 1 := mul_le_mul (abs_chiReal_le_one d b) hmod_le hdiv_nn zero_le_one
              _ = 1 := one_mul 1
        _ = (K : ℝ) := by simp
    have hmain_le : |(M : ℝ) * (∑ b ∈ Finset.Icc 1 K, chiReal d b / (b : ℝ)) -
        LOneChi d * (M : ℝ)| ≤ (32 * d.natAbs : ℝ) * (K : ℝ) := by
      have hrew : (M : ℝ) * (∑ b ∈ Finset.Icc 1 K, chiReal d b / (b : ℝ)) - LOneChi d * (M : ℝ) =
          (M : ℝ) * ((∑ b ∈ Finset.Icc 1 K, chiReal d b / (b : ℝ)) - LOneChi d) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M : ℝ))]
      have hM_le_4K2 : (M : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
        have h1 : (M : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by
          have : M ≤ (K + 1) * (K + 1) := hM_lt_K1.le
          have hc : (M : ℝ) ≤ ((K : ℝ) + 1) * ((K : ℝ) + 1) := by exact_mod_cast this
          linarith
        have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        nlinarith
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      calc (M : ℝ) * |(∑ b ∈ Finset.Icc 1 K, chiReal d b / (b : ℝ)) - LOneChi d|
          ≤ (4 * (K : ℝ) ^ 2) * ((8 * d.natAbs : ℝ) / (K : ℝ)) :=
            mul_le_mul hM_le_4K2 (abs_sum_chiReal_div_sub_LOneChi_le hd_sq hK1)
              (abs_nonneg _) (by positivity)
        _ = (32 * d.natAbs : ℝ) * (K : ℝ) := by field_simp [hK_pos.ne']; ring
    have hsub_tri :
        |((M : ℝ) * (∑ b ∈ Finset.Icc 1 K, chiReal d b / (b : ℝ)) -
          ∑ b ∈ Finset.Icc 1 K, chiReal d b * (((M % b : ℕ) : ℝ) / (b : ℝ))) -
          LOneChi d * (M : ℝ)| ≤
        |(M : ℝ) * (∑ b ∈ Finset.Icc 1 K, chiReal d b / (b : ℝ)) - LOneChi d * (M : ℝ)| +
          |∑ b ∈ Finset.Icc 1 K, chiReal d b * (((M % b : ℕ) : ℝ) / (b : ℝ))| := by
      have : ((M : ℝ) * (∑ b ∈ Finset.Icc 1 K, chiReal d b / (b : ℝ)) -
          ∑ b ∈ Finset.Icc 1 K, chiReal d b * (((M % b : ℕ) : ℝ) / (b : ℝ))) -
          LOneChi d * (M : ℝ) =
          ((M : ℝ) * (∑ b ∈ Finset.Icc 1 K, chiReal d b / (b : ℝ)) - LOneChi d * (M : ℝ)) -
          ∑ b ∈ Finset.Icc 1 K, chiReal d b * (((M % b : ℕ) : ℝ) / (b : ℝ)) := by ring
      rw [this]; exact abs_sub _ _
    have hd_ge1 : (1 : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hd_pos
    calc |((M : ℝ) * (∑ b ∈ Finset.Icc 1 K, chiReal d b / (b : ℝ)) -
            ∑ b ∈ Finset.Icc 1 K, chiReal d b * (((M % b : ℕ) : ℝ) / (b : ℝ))) -
            LOneChi d * (M : ℝ)|
        ≤ (32 * d.natAbs : ℝ) * (K : ℝ) + (K : ℝ) :=
          le_trans hsub_tri (add_le_add hmain_le hrem_le)
      _ ≤ (33 * d.natAbs : ℝ) * ((K : ℝ) + 1) := by nlinarith
  rw [hdouble, hsplit]
  have htri : |((∑ ab ∈ P1, chiReal d ab.2) + ∑ ab ∈ P2, chiReal d ab.2) - LOneChi d * (M : ℝ)| ≤
      |(∑ ab ∈ P1, chiReal d ab.2) - LOneChi d * (M : ℝ)| + |∑ ab ∈ P2, chiReal d ab.2| := by
    have : ((∑ ab ∈ P1, chiReal d ab.2) + ∑ ab ∈ P2, chiReal d ab.2) - LOneChi d * (M : ℝ) =
        ((∑ ab ∈ P1, chiReal d ab.2) - LOneChi d * (M : ℝ)) + ∑ ab ∈ P2, chiReal d ab.2 := by ring
    rw [this]; exact abs_add_le _ _
  calc |((∑ ab ∈ P1, chiReal d ab.2) + ∑ ab ∈ P2, chiReal d ab.2) - LOneChi d * (M : ℝ)|
      ≤ (33 * d.natAbs : ℝ) * ((K : ℝ) + 1) + (8 * d.natAbs : ℝ) * (K : ℝ) :=
        le_trans htri (add_le_add hP1_bound hP2_bound)
    _ ≤ (48 * d.natAbs : ℝ) * (Real.sqrt (M : ℝ) + 1) := by
        have hd_nn : (0 : ℝ) ≤ (d.natAbs : ℝ) := by positivity
        nlinarith

/-- Linear dyadic bound `∑_{m=1}^M ν_d(m) ≤ C_d M` for every non-square integer `d` and all `M : ℕ`. -/
theorem sum_nuMod_le {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_nu : ℝ, 0 < C_nu ∧ ∀ M : ℕ,
      (∑ m ∈ Finset.Icc 1 M, (nuMod d m : ℝ)) ≤ C_nu * (M : ℝ) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  set A : ℝ := ((4 * d.natAbs : ℝ) ^ (4 * d.natAbs))
  have hA_pos : 0 < A := by
    dsimp [A]; exact pow_pos (by have := Int.natAbs_pos.mpr hd; exact_mod_cast (by omega : 0 < 4 * d.natAbs)) _
  refine ⟨A * (LOneChi d + (96 * d.natAbs : ℝ) + 1), ?_, ?_⟩
  · have hL_pos := LOneChi_pos hd_sq
    positivity
  · intro M
    by_cases hM0 : M = 0
    · subst hM0; simp
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hsqrt_le : Real.sqrt (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      have hs : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      linarith
    have hone_le : ∑ m ∈ Finset.Icc 1 M, oneConvChi d m ≤
        (LOneChi d + (96 * d.natAbs : ℝ) + 1) * (M : ℝ) := by
      have habs := abs_sum_oneConvChi_sub_le hd_sq M
      have hup := (abs_le.mp habs).2
      have hd_nn : (0 : ℝ) ≤ (d.natAbs : ℝ) := by positivity
      nlinarith
    calc ∑ m ∈ Finset.Icc 1 M, (nuMod d m : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 M, A * oneConvChi d m :=
          Finset.sum_le_sum fun m hm => nuMod_le_const_mul_oneConvChi hd (Finset.mem_Icc.mp hm).1
      _ = A * ∑ m ∈ Finset.Icc 1 M, oneConvChi d m := (Finset.mul_sum _ _ _).symm
      _ ≤ A * ((LOneChi d + (96 * d.natAbs : ℝ) + 1) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hone_le hA_pos.le
      _ = (A * (LOneChi d + (96 * d.natAbs : ℝ) + 1)) * (M : ℝ) := by ring

/-! ### Part 3B: Prime Series `∑_{p} χ_d(p)/p`, Ordered Euler Product Convergence, and `peyreConstant_pos` -/

private lemma sum_Icc_mul_by_parts (f w : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, f n * w n =
      (∑ k ∈ Finset.Icc 1 N, f k) * w N +
        ∑ n ∈ Finset.Ico 1 N, (∑ k ∈ Finset.Icc 1 n, f k) * (w n - w (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih,
      Finset.sum_Ico_succ_top hm, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    ring

private lemma sum_Ioc_mul_by_parts (f w : ℕ → ℝ) {L U : ℕ} (_hL : 1 ≤ L) (hLU : L ≤ U) :
    ∑ n ∈ Finset.Ioc L U, f n * w n =
      (∑ k ∈ Finset.Icc 1 U, f k) * w U - (∑ k ∈ Finset.Icc 1 L, f k) * w L +
        ∑ n ∈ Finset.Ico L U, (∑ k ∈ Finset.Icc 1 n, f k) * (w n - w (n + 1)) := by
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, ih, Finset.sum_Ico_succ_top hm,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    ring

/-- Twisted Chebyshev sum `ψ_χ(M) = ∑_{n=1}^M χ_d(n) Λ(n)`. -/
private def psiChi (d : ℤ) (M : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M, chiReal d n * ArithmeticFunction.vonMangoldt n

/-- Prime Number Theorem in Arithmetic Progressions cancellation:
`ψ_χ(M) / M → 0` as `M → ∞` for every non-square integer `d`. -/
private lemma tendsto_psiChi_div {d : ℤ} (hd_sq : ¬ IsSquare d) :
    Tendsto (fun M : ℕ => psiChi d M / (M : ℝ)) atTop (𝓝 0) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  set q : ℕ := 4 * d.natAbs
  let _ : NeZero q := ⟨by dsimp [q]; have := Int.natAbs_pos.mpr hd; omega⟩
  set U : Finset (ZMod q) := Finset.univ.filter IsUnit
  have hpsi_decomp : ∀ M : ℕ,
      psiChi d M =
        ∑ a ∈ U, (chiDirichlet hd a).re *
          TruthMines.Core.NumberTheory.Arith.Prime.psiResidueClass a (M : ℝ) := by
    intro M
    unfold psiChi TruthMines.Core.NumberTheory.Arith.Prime.psiResidueClass
    have hIcc : Finset.Icc 1 M = Finset.Ioc 0 M := Finset.Icc_succ_left_eq_Ioc 0 M
    rw [Nat.floor_natCast, hIcc]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hchi_re : chiReal d n = (chiDirichlet hd (n : ZMod q)).re := by
      have hc := congrArg Complex.re (chiDirichlet_natCast hd n)
      simpa using hc.symm
    rw [hchi_re]
    by_cases hu : IsUnit (n : ZMod q)
    · have hmem : (n : ZMod q) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      symm
      rw [Finset.sum_eq_single (n : ZMod q)]
      · simp
      · intro a _ hne
        rw [if_neg hne.symm, mul_zero]
      · intro hnot; exact (hnot hmem).elim
    · rw [MulChar.map_nonunit (chiDirichlet hd) hu, Complex.zero_re, zero_mul]
      symm
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha_u : IsUnit a := (Finset.mem_filter.mp ha).2
      have hne : (n : ZMod q) ≠ a := fun heq => hu (heq ▸ ha_u)
      rw [if_neg hne, mul_zero]
  have hsum_zero : ∑ a ∈ U, (chiDirichlet hd a).re * (q.totient : ℝ)⁻¹ = 0 := by
    rw [← Finset.sum_mul]
    have hfull : ∑ a ∈ U, (chiDirichlet hd a).re = (∑ a : ZMod q, chiDirichlet hd a).re := by
      rw [Complex.re_sum]
      refine Finset.sum_subset (Finset.subset_univ U) fun a _ hnot => ?_
      have hnu : ¬ IsUnit a := fun hu => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      rw [MulChar.map_nonunit (chiDirichlet hd) hnu, Complex.zero_re]
    rw [hfull, MulChar.sum_eq_zero_of_ne_one (chiDirichlet_ne_one hd_sq hd),
      Complex.zero_re, zero_mul]
  rw [← hsum_zero]
  have ht : Tendsto
      (fun M : ℕ => ∑ a ∈ U, (chiDirichlet hd a).re *
        (TruthMines.Core.NumberTheory.Arith.Prime.psiResidueClass a (M : ℝ) / (M : ℝ)))
      atTop (𝓝 (∑ a ∈ U, (chiDirichlet hd a).re * (q.totient : ℝ)⁻¹)) := by
    refine tendsto_finset_sum U fun a ha => ?_
    have ha_u : IsUnit a := (Finset.mem_filter.mp ha).2
    have hrat := (TruthMines.Core.NumberTheory.Arith.Prime.psiResidueClass_ratio ha_u).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact hrat.const_mul _
  refine ht.congr fun M => ?_
  rw [hpsi_decomp M, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma log_div_anti_ge_three {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  rw [div_le_div_iff₀ hn1_pos hn_pos]
  have hdiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    rwa [hsub] at hle
  have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
    calc (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hdiff hn_pos.le
      _ = 1 := by field_simp [hn_pos.ne']
  have h1_le_log : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he3 : Real.exp 1 ≤ (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he3
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hmul ⊢
  linarith

private lemma tendsto_log_div_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
    calc Real.log (n : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
      _ = 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) := by
          rw [Real.rpow_neg_one]; ring
      _ = 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [← Real.rpow_add hn_pos]; norm_num

/-- Convergence of `∑_{n=1}^N χ_d(n) log n / n` as `N → ∞` by Dirichlet summation by parts. -/
private lemma exists_tendsto_sum_chiReal_log_div {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, chiReal d n * Real.log (n : ℝ) / (n : ℝ))
        atTop (𝓝 C_L) := by
  set Q : ℝ := (4 * d.natAbs : ℝ)
  let w : ℕ → ℝ := fun n => if n < 3 then Real.log 3 / 3 else Real.log (n : ℝ) / (n : ℝ)
  have hw_anti : ∀ n : ℕ, 1 ≤ n → w (n + 1) ≤ w n := by
    intro n hn
    dsimp [w]
    by_cases h1 : n + 1 < 3
    · have h0 : n < 3 := by omega
      rw [if_pos h1, if_pos h0]
    · rw [if_neg h1]
      by_cases h0 : n < 3
      · rw [if_pos h0]
        have hn2 : n = 2 := by omega
        subst hn2; norm_num
      · rw [if_neg h0]
        exact log_div_anti_ge_three (by omega)
  have hw_tendsto : Tendsto w atTop (𝓝 0) := by
    refine tendsto_log_div_nat_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    dsimp [w]; rw [if_neg (by omega)]
  have hw_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n := by
    intro n hn
    dsimp [w]
    split_ifs with h
    · exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  have htel_sum : Summable (fun m : ℕ => Q * (w (m + 1) - w (m + 2))) := by
    refine summable_of_sum_range_le (fun m => ?_) (c := Q * w 1) (fun M => ?_)
    · exact mul_nonneg (by dsimp [Q]; positivity) (sub_nonneg.mpr (hw_anti (m + 1) (by omega)))
    · have htel : ∑ m ∈ Finset.range M, Q * (w (m + 1) - w (m + 2)) =
          Q * w 1 - Q * w (M + 1) := by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; ring
      rw [htel]
      have hnn : 0 ≤ Q * w (M + 1) :=
        mul_nonneg (by dsimp [Q]; positivity) (hw_nn (M + 1) (by omega))
      linarith
  have hF_sum : Summable (fun m : ℕ => sumChiReal d (m + 1) * (w (m + 1) - w (m + 2))) := by
    refine Summable.of_norm <| htel_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hw_anti (m + 1) (by omega)))]
    exact mul_le_mul_of_nonneg_right (abs_sumChiReal_le hd_sq (m + 1))
      (sub_nonneg.mpr (hw_anti (m + 1) (by omega)))
  -- Partial sums of chiReal d n * w n converge:
  have hw_conv : ∃ C_w : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, chiReal d n * w n) atTop (𝓝 C_w) := by
    refine ⟨∑' m : ℕ, sumChiReal d (m + 1) * (w (m + 1) - w (m + 2)), ?_⟩
    have hrem0 : Tendsto (fun M : ℕ => sumChiReal d (M + 1) * w (M + 1)) atTop (𝓝 0) := by
      have hr0 : Tendsto (fun M : ℕ => Q * w (M + 1)) atTop (𝓝 0) := by
        simpa [mul_zero] using (hw_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul Q
      refine squeeze_zero_norm (fun M => ?_) hr0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn (M + 1) (by omega))]
      exact mul_le_mul_of_nonneg_right (abs_sumChiReal_le hd_sq (M + 1)) (hw_nn (M + 1) (by omega))
    have hcomb := hF_sum.hasSum.tendsto_sum_nat.add hrem0
    rw [add_zero] at hcomb
    have hshift : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 (N + 1), chiReal d n * w n)
        atTop (𝓝 (∑' m : ℕ, sumChiReal d (m + 1) * (w (m + 1) - w (m + 2)))) := by
      refine hcomb.congr fun M => ?_
      rw [sum_chiReal_mul_by_parts d w (by omega : 1 ≤ M + 1)]
      congr 1
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m1 _ m2 _ h; omega
      · intro n hn; rw [Finset.mem_Ico] at hn
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; rfl
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  obtain ⟨C_w, hCw⟩ := hw_conv
  set Δ : ℝ := (chiReal d 1 * Real.log 1 / 1 + chiReal d 2 * Real.log 2 / 2) -
    (chiReal d 1 * w 1 + chiReal d 2 * w 2)
  refine ⟨C_w + Δ, ?_⟩
  refine (hCw.add_const Δ).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hsplit : ∀ g : ℕ → ℝ,
      ∑ n ∈ Finset.Icc 1 N, g n = (g 1 + g 2) + ∑ n ∈ Finset.Icc 3 N, g n := by
    intro g
    have h12 : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h12, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  rw [hsplit (fun n => chiReal d n * w n),
    hsplit (fun n => chiReal d n * Real.log (n : ℝ) / (n : ℝ))]
  have heq3 : ∑ n ∈ Finset.Icc 3 N, chiReal d n * w n =
      ∑ n ∈ Finset.Icc 3 N, chiReal d n * Real.log (n : ℝ) / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn3 : ¬ n < 3 := by have := (Finset.mem_Icc.mp hn).1; omega
    dsimp [w]; rw [if_neg hn3]; ring
  rw [heq3]; dsimp [Δ]; push_cast; ring

/-- Mertens' convolution step: `∑_{a=1}^N χ_d(a) Λ(a) / a` converges as `N → ∞`
via `χ_d(n) log n = ∑_{a b = n} χ_d(a) Λ(a) χ_d(b)` and `L(1, χ_d) > 0`. -/
private lemma exists_tendsto_sum_chiReal_vonMangoldt_div {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_V : ℝ,
      Tendsto (fun N : ℕ =>
        ∑ a ∈ Finset.Icc 1 N, chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ))
        atTop (𝓝 C_V) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  have hL_pos : 0 < LOneChi d := LOneChi_pos hd_sq
  obtain ⟨C_L, hCL⟩ := exists_tendsto_sum_chiReal_log_div hd_sq
  let R : ℕ → ℝ := fun M => (∑ b ∈ Finset.Icc 1 M, chiReal d b / (b : ℝ)) - LOneChi d
  let V : ℕ → ℝ := fun N =>
    ∑ a ∈ Finset.Icc 1 N, chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)
  let E : ℕ → ℝ := fun N =>
    ∑ a ∈ Finset.Icc 1 N,
      (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)
  -- Step 1: Convolution identity ∑_{n=1}^N χ_d(n) log n / n = LOneChi d * V N + E N
  have hconv_id : ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, chiReal d n * Real.log (n : ℝ) / (n : ℝ) =
        LOneChi d * V N + E N := by
    intro N
    have hdouble :
        ∑ n ∈ Finset.Icc 1 N, chiReal d n * Real.log (n : ℝ) / (n : ℝ) =
          ∑ a ∈ Finset.Icc 1 N,
            (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) *
              (∑ b ∈ Finset.Icc 1 (N / a), chiReal d b / (b : ℝ)) := by
      have hlhs :
          ∑ n ∈ Finset.Icc 1 N, chiReal d n * Real.log (n : ℝ) / (n : ℝ) =
            ∑ na ∈ (Finset.Icc 1 N).sigma (fun n => n.divisors),
              (chiReal d na.2 * ArithmeticFunction.vonMangoldt na.2 / (na.2 : ℝ)) *
                (chiReal d (na.1 / na.2) / ((na.1 / na.2 : ℕ) : ℝ)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_dvd : a ∣ n := (Nat.mem_divisors.mp ha).1
        have hn_eq : n = a * (n / a) := (Nat.mul_div_cancel' ha_dvd).symm
        have hchi_eq : chiReal d n = chiReal d a * chiReal d (n / a) := by
          conv_lhs => rw [hn_eq]
          exact chiReal_mul hd a (n / a)
        have hcast_n : (n : ℝ) = (a : ℝ) * ((n / a : ℕ) : ℝ) := by
          conv_lhs => rw [hn_eq]
          push_cast; ring
        rw [hchi_eq, hcast_n]
        ring
      rw [hlhs]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun na _ => ⟨na.2, na.1 / na.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨n, a⟩ h
        rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
        dsimp only at h
        rcases h with ⟨⟨hn1, hnN⟩, ha_dvd, _⟩
        have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by
          rw [h0, zero_dvd_iff] at ha_dvd; omega)
        have ha_le_n : a ≤ n := Nat.le_of_dvd (by omega) ha_dvd
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨ha_pos, le_trans ha_le_n hnN⟩,
          ⟨Nat.div_pos ha_le_n ha_pos, Nat.div_le_div_right hnN⟩⟩
      · rintro ⟨n1, a1⟩ h1 ⟨n2, a2⟩ h2 heq
        rw [Finset.mem_sigma, Nat.mem_divisors] at h1 h2
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨rfl, hdiv_eq⟩
        have hq : n1 / a1 = n2 / a1 := eq_of_heq hdiv_eq
        have hn1_eq : a1 * (n1 / a1) = n1 := Nat.mul_div_cancel' h1.2.1
        have hn2_eq : a1 * (n2 / a1) = n2 := Nat.mul_div_cancel' h2.2.1
        have hn_eq : n1 = n2 := by rw [← hn1_eq, ← hn2_eq, hq]
        subst hn_eq; rfl
      · rintro ⟨a, b⟩ h
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at h
        dsimp only at h
        rcases h with ⟨⟨ha1, _⟩, ⟨hb1, hb_div⟩⟩
        have hab_pos : 1 ≤ a * b := Nat.mul_pos ha1 hb1
        have hab_le : a * b ≤ N := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).mp hb_div
        refine ⟨⟨a * b, a⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨⟨hab_pos, hab_le⟩, ⟨dvd_mul_right a b, Nat.ne_zero_of_lt hab_pos⟩⟩
        · dsimp; rw [Nat.mul_div_cancel_left b (by omega : 0 < a)]
      · rintro ⟨n, a⟩ _; rfl
    rw [hdouble]
    dsimp [V, E, R]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  -- Step 2: For every fixed m ≥ 1, ∑_{a ∈ Ioc (N / (m + 1)) (N / m)} χ_d(a) Λ(a) / a → 0 as N → ∞
  have hblock_zero : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun N : ℕ =>
        ∑ a ∈ Finset.Ioc (N / (m + 1)) (N / m),
          chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ))
        atTop (𝓝 0) := by
    intro m hm
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpsi0 := Metric.tendsto_atTop.mp (tendsto_psiChi_div hd_sq)
      (ε / ((4 * (m + 1 : ℕ) : ℝ))) (by positivity)
    rcases hpsi0 with ⟨M0, hM0⟩
    refine ⟨max (2 * (m + 1)) ((M0 + 1) * (m + 1)), fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero]
    set L : ℕ := N / (m + 1)
    set U : ℕ := N / m
    have hN_ge1 : 2 * (m + 1) ≤ N := le_trans (le_max_left _ _) hN
    have hN_ge2 : (M0 + 1) * (m + 1) ≤ N := le_trans (le_max_right _ _) hN
    have hL_ge_M0 : M0 + 1 ≤ L :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr hN_ge2
    have hL1 : 1 ≤ L := by omega
    have hLU : L ≤ U := Nat.div_le_div_left (by omega : m ≤ m + 1) (by omega : 0 < m)
    have hpsi_bound : ∀ t : ℕ, L ≤ t → |psiChi d t| ≤ (ε / (4 * (m + 1 : ℕ) : ℝ)) * (t : ℝ) := by
      intro t ht
      have ht_M0 : M0 ≤ t := by omega
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hd_lt := (hM0 t ht_M0).le
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos] at hd_lt
      exact (div_le_iff₀ ht_pos).mp hd_lt
    have hrew : ∑ a ∈ Finset.Ioc L U,
          chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ) =
        ∑ a ∈ Finset.Ioc L U,
          (chiReal d a * ArithmeticFunction.vonMangoldt a) * ((a : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew, sum_Ioc_mul_by_parts
      (fun a => chiReal d a * ArithmeticFunction.vonMangoldt a) (fun a => (a : ℝ)⁻¹) hL1 hLU]
    change |psiChi d U * (U : ℝ)⁻¹ - psiChi d L * (L : ℝ)⁻¹ +
      ∑ n ∈ Finset.Ico L U, psiChi d n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| < ε
    set δ : ℝ := ε / (4 * (m + 1 : ℕ) : ℝ)
    have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h1 : |psiChi d U * (U : ℝ)⁻¹| ≤ δ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hU_pos)]
      calc |psiChi d U| * (U : ℝ)⁻¹ ≤ (δ * (U : ℝ)) * (U : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hpsi_bound U hLU) (by positivity)
        _ = δ := by field_simp [hU_pos.ne']
    have h2 : |psiChi d L * (L : ℝ)⁻¹| ≤ δ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
      calc |psiChi d L| * (L : ℝ)⁻¹ ≤ (δ * (L : ℝ)) * (L : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hpsi_bound L le_rfl) (by positivity)
        _ = δ := by field_simp [hL_pos.ne']
    have h3 : |∑ n ∈ Finset.Ico L U, psiChi d n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
        δ * ((U - L : ℕ) : ℝ) / (L : ℝ) := by
      calc |∑ n ∈ Finset.Ico L U, psiChi d n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)|
          ≤ ∑ n ∈ Finset.Ico L U, |psiChi d n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ico L U, δ / (L : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnL : L ≤ n := (Finset.mem_Ico.mp hn).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
            have hdiff_nn : 0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ :=
              sub_nonneg.mpr (inv_anti₀ hn_pos (by exact_mod_cast (Nat.le_succ n)))
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            calc |psiChi d n| * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
                ≤ (δ * (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) :=
                  mul_le_mul_of_nonneg_right (hpsi_bound n hnL) hdiff_nn
              _ = δ * (((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ * (n : ℝ)) := by
                  have hinv_sub : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ =
                      (((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹) := by
                    push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
                  rw [hinv_sub]; ring
              _ = δ / ((n + 1 : ℕ) : ℝ) := by
                  field_simp [hn_pos.ne', hn1_pos.ne']
              _ ≤ δ / (L : ℝ) :=
                  div_le_div_of_nonneg_left (by dsimp [δ]; positivity) hL_pos
                    (by exact_mod_cast (by omega : L ≤ n + 1))
        _ = δ * ((U - L : ℕ) : ℝ) / (L : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    -- Bound (U - L) / L ≤ 2 * m + 1:
    have hUL_ratio : ((U - L : ℕ) : ℝ) / (L : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hL_pos]
      have hU_le : (U : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.div_le_self N m)
      have hN_lt_L : (N : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ) := by
        have hdiv_lt : N < (L + 1) * (m + 1) := by
          dsimp [L]; rw [mul_comm]; exact Nat.lt_mul_div_succ N (by omega : 0 < m + 1)
        have h2L : L + 1 ≤ 2 * L := by
          have : 2 ≤ L := (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr hN_ge1
          omega
        have hN_nat : N ≤ (2 * L) * (m + 1) :=
          le_trans (le_of_lt hdiv_lt) (Nat.mul_le_mul_right (m + 1) h2L)
        have hcast : (N : ℝ) ≤ ((2 * L * (m + 1) : ℕ) : ℝ) := by exact_mod_cast hN_nat
        push_cast at hcast ⊢
        linarith
      have hsub_le : ((U - L : ℕ) : ℝ) ≤ (N : ℝ) :=
        le_trans (by exact_mod_cast (Nat.sub_le U L)) hU_le
      linarith
    have h3' : |∑ n ∈ Finset.Ico L U, psiChi d n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
        δ * (2 * ((m + 1 : ℕ) : ℝ)) :=
      le_trans h3 (by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hUL_ratio (by dsimp [δ]; positivity))
    have htri : |psiChi d U * (U : ℝ)⁻¹ - psiChi d L * (L : ℝ)⁻¹ +
        ∑ n ∈ Finset.Ico L U, psiChi d n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
        |psiChi d U * (U : ℝ)⁻¹| + |psiChi d L * (L : ℝ)⁻¹| +
          |∑ n ∈ Finset.Ico L U, psiChi d n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_sub _ _) le_rfl)
    have hm1_pos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have hδ_sum : 2 * δ + δ * (2 * ((m + 1 : ℕ) : ℝ)) < ε := by
      dsimp [δ]
      have hm_ne : (4 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hrew2 : 2 * (ε / (4 * ((m + 1 : ℕ) : ℝ))) +
          (ε / (4 * ((m + 1 : ℕ) : ℝ))) * (2 * ((m + 1 : ℕ) : ℝ)) =
          ε * ((1 + ((m + 1 : ℕ) : ℝ)) / (2 * ((m + 1 : ℕ) : ℝ))) := by
        field_simp [hm_ne]; ring
      rw [hrew2]
      have hlt1 : (1 + ((m + 1 : ℕ) : ℝ)) / (2 * ((m + 1 : ℕ) : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
        linarith
      nlinarith
    linarith
  -- Step 3: Deduce Tendsto E atTop (𝓝 0) by splitting at K ≤ N / a vs N / a < K
  have hE_zero : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C1 : ℝ := (16 * d.natAbs : ℝ) * (Real.log 4 + 4)
    have hC1_pos : 0 < C1 := by
      dsimp [C1]
      have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    set K : ℕ := max 2 (⌊2 * C1 / ε⌋₊ + 1)
    have hK_ge2 : 2 ≤ K := le_max_left _ _
    have hK_gt : 2 * C1 / ε < (K : ℝ) := by
      have : ⌊2 * C1 / ε⌋₊ + 1 ≤ K := le_max_right _ _
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast this)
    have hC1_div_K : C1 / (K : ℝ) < ε / 2 := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      rw [div_lt_iff₀ hK_pos]
      have := (div_lt_iff₀ hε).mp hK_gt
      linarith
    -- Finite sum over m ∈ Finset.Ico 1 K of R m * block_m(N) tends to 0 as N → ∞:
    have hpart2_tendsto : Tendsto
        (fun N : ℕ => ∑ m ∈ Finset.Ico 1 K,
          R m * (∑ a ∈ Finset.Ioc (N / (m + 1)) (N / m),
            chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)))
        atTop (𝓝 0) := by
      have hsum0 : (0 : ℝ) = ∑ _m ∈ Finset.Ico 1 K, 0 := by simp
      rw [hsum0]
      refine tendsto_finset_sum (Finset.Ico 1 K) fun m hm => ?_
      simpa [mul_zero] using (hblock_zero m (Finset.mem_Ico.mp hm).1).const_mul (R m)
    rcases (Metric.tendsto_atTop.mp hpart2_tendsto) (ε / 2) (half_pos hε) with ⟨N0, hN0⟩
    refine ⟨max K N0, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hNK : K ≤ N := le_trans (le_max_left _ _) hN
    have hNN0 : N0 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    -- Split E N into K ≤ N / a and ¬ K ≤ N / a:
    have hE_split : E N =
        (∑ a ∈ (Finset.Icc 1 N).filter (fun a => K ≤ N / a),
          (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)) +
        (∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ K ≤ N / a),
          (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)) := by
      dsimp [E]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun a => K ≤ N / a) _).symm
    -- Bound Half 1 (K ≤ N / a) by C1 / K:
    have hhalf1 : |∑ a ∈ (Finset.Icc 1 N).filter (fun a => K ≤ N / a),
        (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)| ≤
        C1 / (K : ℝ) := by
      calc |∑ a ∈ (Finset.Icc 1 N).filter (fun a => K ≤ N / a),
              (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)|
          ≤ ∑ a ∈ (Finset.Icc 1 N).filter (fun a => K ≤ N / a),
              |(chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ (Finset.Icc 1 N).filter (fun a => K ≤ N / a),
              ((16 * d.natAbs : ℝ) / (N : ℝ)) * ArithmeticFunction.vonMangoldt a := by
            refine Finset.sum_le_sum fun a ha => ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at ha
            rcases ha with ⟨⟨ha1, _⟩, haK⟩
            have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
            have hNa1 : 1 ≤ N / a := by omega
            have hR_le : |R (N / a)| ≤ (16 * d.natAbs : ℝ) * (a : ℝ) / (N : ℝ) := by
              have h1 := abs_sum_chiReal_div_sub_LOneChi_le hd_sq hNa1
              have hNa_pos : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / a)
              have hN_lt : (N : ℝ) ≤ 2 * ((N / a : ℕ) : ℝ) * (a : ℝ) := by
                have hlt : N < (N / a + 1) * a := by
                  rw [mul_comm]; exact Nat.lt_mul_div_succ N (by omega : 0 < a)
                have h2 : N / a + 1 ≤ 2 * (N / a) := by omega
                have hnat : N ≤ (2 * (N / a)) * a :=
                  le_trans (le_of_lt hlt) (Nat.mul_le_mul_right a h2)
                have hc : (N : ℝ) ≤ ((2 * (N / a) * a : ℕ) : ℝ) := by exact_mod_cast hnat
                push_cast at hc ⊢; linarith
              calc |R (N / a)| ≤ (8 * d.natAbs : ℝ) / ((N / a : ℕ) : ℝ) := h1
                _ ≤ (16 * d.natAbs : ℝ) * (a : ℝ) / (N : ℝ) := by
                    rw [div_le_div_iff₀ hNa_pos hN_pos]
                    have hd_nn : (0 : ℝ) ≤ (d.natAbs : ℝ) := by positivity
                    nlinarith
            rw [abs_mul, abs_div, abs_mul,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos ha_pos]
            have hchi1 : |chiReal d a| * ArithmeticFunction.vonMangoldt a / (a : ℝ) ≤
                ArithmeticFunction.vonMangoldt a / (a : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (abs_chiReal_le_one d a))
                ha_pos.le
            calc (|chiReal d a| * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * |R (N / a)|
                ≤ (ArithmeticFunction.vonMangoldt a / (a : ℝ)) *
                    ((16 * d.natAbs : ℝ) * (a : ℝ) / (N : ℝ)) :=
                  mul_le_mul hchi1 hR_le (abs_nonneg _)
                    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg ha_pos.le)
              _ = ((16 * d.natAbs : ℝ) / (N : ℝ)) * ArithmeticFunction.vonMangoldt a := by
                  field_simp [ha_pos.ne', hN_pos.ne']
        _ ≤ ∑ a ∈ Finset.Ioc 0 (N / K),
              ((16 * d.natAbs : ℝ) / (N : ℝ)) * ArithmeticFunction.vonMangoldt a := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ =>
              mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
            intro a ha
            rw [Finset.mem_filter, Finset.mem_Icc] at ha
            rw [Finset.mem_Ioc]
            have ha_le : a ≤ N / K := by
              rw [Nat.le_div_iff_mul_le (by omega : 0 < K), mul_comm]
              exact (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp ha.2
            exact ⟨by omega, ha_le⟩
        _ = ((16 * d.natAbs : ℝ) / (N : ℝ)) * Chebyshev.psi ((N / K : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, Chebyshev.psi, Nat.floor_natCast]
        _ ≤ C1 / (K : ℝ) := by
            have hpsi := Chebyshev.psi_le_const_mul_self (by positivity : (0 : ℝ) ≤ ((N / K : ℕ) : ℝ))
            have hNK_le : ((N / K : ℕ) : ℝ) ≤ (N : ℝ) / (K : ℝ) :=
              Nat.cast_div_le
            have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
            calc ((16 * d.natAbs : ℝ) / (N : ℝ)) * Chebyshev.psi ((N / K : ℕ) : ℝ)
                ≤ ((16 * d.natAbs : ℝ) / (N : ℝ)) *
                    ((Real.log 4 + 4) * ((N : ℝ) / (K : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left (le_trans hpsi ?_) (by positivity)
                  exact mul_le_mul_of_nonneg_left hNK_le
                    (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity)
              _ = C1 / (K : ℝ) := by
                  dsimp [C1]; field_simp [hN_pos.ne', hK_pos.ne']
    -- Identify Half 2 (N / a < K) with ∑_{m ∈ Ico 1 K} R m * block_m(N):
    have hhalf2_eq :
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ K ≤ N / a),
          (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a) =
        ∑ m ∈ Finset.Ico 1 K,
          R m * (∑ a ∈ Finset.Ioc (N / (m + 1)) (N / m),
            chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) := by
      have hpart : (Finset.Icc 1 N).filter (fun a => ¬ K ≤ N / a) =
          (Finset.Ico 1 K).biUnion (fun m => Finset.Ioc (N / (m + 1)) (N / m)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ico,
          Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨ha1, haN⟩, hlt⟩
          have hm1 : 1 ≤ N / a := Nat.div_pos haN (by omega : 0 < a)
          have hmK : N / a < K := Nat.lt_of_not_le hlt
          refine ⟨N / a, ⟨hm1, hmK⟩, ?_, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < N / a + 1)]
            exact Nat.lt_mul_div_succ N (by omega : 0 < a)
          · rw [Nat.le_div_iff_mul_le hm1]
            exact Nat.mul_div_le N a
        · rintro ⟨m, ⟨hm1, hmK⟩, ha_gt, ha_le⟩
          have ha1 : 1 ≤ a := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) ha_gt)
          have ham_le : a * m ≤ N := (Nat.le_div_iff_mul_le hm1).mp ha_le
          have haN : a ≤ N := le_trans (Nat.le_mul_of_pos_right a hm1) ham_le
          have hN_lt : N < a * (m + 1) :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).mp ha_gt
          have hdiv_eq : N / a = m := by
            apply le_antisymm
            · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha1).mpr (by rwa [mul_comm]))
            · exact (Nat.le_div_iff_mul_le ha1).mpr (by rwa [mul_comm])
          exact ⟨⟨ha1, haN⟩, by omega⟩
      have hdisj : (Finset.Ico 1 K : Set ℕ).PairwiseDisjoint
          (fun m => Finset.Ioc (N / (m + 1)) (N / m)) := by
        intro m1 hm1 m2 hm2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha1 ha2
        rw [Finset.mem_Ioc] at ha1 ha2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : N / m2 ≤ N / (m1 + 1) :=
            Nat.div_le_div_left (by omega : m1 + 1 ≤ m2) (by omega : 0 < m1 + 1)
          omega
        · have hle : N / m1 ≤ N / (m2 + 1) :=
            Nat.div_le_div_left (by omega : m2 + 1 ≤ m1) (by omega : 0 < m2 + 1)
          omega
      rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_Ioc] at ha
      have ha1 : 1 ≤ a := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) ha.1)
      have ham_le : m * a ≤ N := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm.1).mp ha.2
      have hN_lt : N < (m + 1) * a := by
        rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).mp ha.1
      have hdiv_eq : N / a = m := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha1).mpr hN_lt)
        · exact (Nat.le_div_iff_mul_le ha1).mpr ham_le
      rw [hdiv_eq]; ring
    have hhalf2 : |∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ K ≤ N / a),
        (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)| < ε / 2 := by
      rw [hhalf2_eq]
      simpa [Real.dist_eq, sub_zero] using hN0 N hNN0
    rw [hE_split]
    calc |(∑ a ∈ (Finset.Icc 1 N).filter (fun a => K ≤ N / a),
            (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)) +
          (∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ K ≤ N / a),
            (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a))|
        ≤ |∑ a ∈ (Finset.Icc 1 N).filter (fun a => K ≤ N / a),
            (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)| +
          |∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ K ≤ N / a),
            (chiReal d a * ArithmeticFunction.vonMangoldt a / (a : ℝ)) * R (N / a)| :=
          abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hhalf1 hC1_div_K) hhalf2
      _ = ε := add_halves ε
  -- Conclude V N = (LHS N - E N) / LOneChi d → C_L / LOneChi d:
  refine ⟨C_L / LOneChi d, ?_⟩
  have hsub := (hCL.sub hE_zero).div_const (LOneChi d)
  rw [sub_zero] at hsub
  refine hsub.congr fun N => ?_
  rw [hconv_id N, add_sub_cancel_right, mul_div_cancel_left₀ _ hL_pos.ne']
private def primeLog (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

private lemma vonMangoldt_sub_primeLog_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n - primeLog n := by
  unfold primeLog
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
  · rw [sub_zero]; exact ArithmeticFunction.vonMangoldt_nonneg

private lemma summable_vonMangoldt_sub_primeLog_div :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n - primeLog n) / (n : ℝ)) := by
  have hrpow_sum : Summable (fun n : ℕ => ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set C_sum : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹
  have hC_nn : 0 ≤ C_sum := tsum_nonneg fun n => by positivity
  have hD_bound : ∀ m : ℕ, 1 ≤ m →
      (∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt k - primeLog k)) ≤
        8 * (m : ℝ) ^ (3 / 4 : ℝ) := by
    intro m hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hD_eq : ∑ k ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt k - primeLog k) =
        Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ) := by
      have hIcc : Finset.Icc 1 m = Finset.Ioc 0 m := Finset.Icc_succ_left_eq_Ioc 0 m
      rw [Finset.sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, hIcc]
      congr 1
      unfold primeLog
      rw [Finset.sum_filter]
    rw [hD_eq]
    have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hm_ge1
    have hlog := Real.log_le_rpow_div hm_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    calc Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)
        ≤ |Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)| := le_abs_self _
      _ ≤ 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := habs
      _ ≤ 2 * Real.sqrt (m : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 8 * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ = 8 * (m : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hm_pos]; norm_num
  refine summable_of_sum_range_le
    (fun n => div_nonneg (vonMangoldt_sub_primeLog_nonneg n) (by positivity))
    (c := 8 + 8 * C_sum) (fun M => ?_)
  rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | hM_pos
  · simp; positivity
  rcases eq_or_lt_of_le (show 1 ≤ M from hM_pos) with rfl | hM_gt1
  · simp; positivity
  have hN1 : 1 ≤ M - 1 := by omega
  have hrange : ∑ n ∈ Finset.range M, (ArithmeticFunction.vonMangoldt n - primeLog n) / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 (M - 1),
        (ArithmeticFunction.vonMangoldt n - primeLog n) * ((n : ℝ)⁻¹) := by
    have hr0 : Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr0, Finset.sum_insert (by simp), Nat.cast_zero, div_zero, zero_add]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrange, sum_Icc_mul_by_parts _ _ hN1]
  set N : ℕ := M - 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have h1 : (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt k - primeLog k)) * (N : ℝ)⁻¹ ≤ 8 := by
    calc (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt k - primeLog k)) * (N : ℝ)⁻¹
        ≤ (8 * (N : ℝ) ^ (3 / 4 : ℝ)) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (hD_bound N hN1) (by positivity)
      _ = 8 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hN_pos]; norm_num
      _ ≤ 8 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
      _ = 8 := mul_one 8
  have h2 : ∑ n ∈ Finset.Ico 1 N,
        (∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k - primeLog k)) *
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤
      8 * C_sum := by
    calc ∑ n ∈ Finset.Ico 1 N,
          (∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k - primeLog k)) *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
        ≤ ∑ n ∈ Finset.Ico 1 N, 8 * (((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
          have hdiff_nn : 0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ :=
            sub_nonneg.mpr (inv_anti₀ hn_pos (by exact_mod_cast (Nat.le_succ n)))
          have hdiff_le : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := by
            have heq : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ := by
              push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
            rw [heq]
            exact inv_anti₀ (by positivity) (by
              have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
              nlinarith)
          have hD_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k - primeLog k) :=
            Finset.sum_nonneg fun k _ => vonMangoldt_sub_primeLog_nonneg k
          calc (∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k - primeLog k)) *
                ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
              ≤ (8 * (n : ℝ) ^ (3 / 4 : ℝ)) * (((n : ℝ) ^ 2)⁻¹) :=
                mul_le_mul (hD_bound n hn1) hdiff_le hdiff_nn (by positivity)
            _ = 8 * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) := by
                rw [← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le]; push_cast; ring
            _ = 8 * (((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; norm_num
      _ = 8 * ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * C_sum :=
          mul_le_mul_of_nonneg_left
            (hrpow_sum.sum_le_tsum (Finset.Ico 1 N) fun _ _ => by positivity) (by norm_num)
  linarith

private lemma exists_bound_of_tendsto_nat {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, |u n| ≤ B := by
  rcases (Metric.tendsto_atTop.mp hu) 1 zero_lt_one with ⟨N0, hN0⟩
  set B : ℝ := (|L| + 1) + ∑ k ∈ Finset.range (N0 + 1), |u k|
  refine ⟨B, ?_, fun n => ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N0 + 1), |u k| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  · by_cases hn : N0 ≤ n
    · have hd := (hN0 n hn).le
      rw [Real.dist_eq] at hd
      have h1 : |u n| ≤ |L| + 1 := by
        have := abs_sub_abs_le_abs_sub (u n) L
        linarith
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N0 + 1), |u k| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp [B]; linarith
    · have hmem : n ∈ Finset.range (N0 + 1) := Finset.mem_range.mpr (by omega)
      have hle : |u n| ≤ ∑ k ∈ Finset.range (N0 + 1), |u k| :=
        Finset.single_le_sum (f := fun k => |u k|) (fun _ _ => abs_nonneg _) hmem
      have hL_nn : 0 ≤ |L| + 1 := by positivity
      dsimp [B]; linarith

/-- Convergence of the twisted prime harmonic series `∑_{p ≤ N, p prime} χ_d(p) / p` as `N → ∞`. -/
private lemma exists_tendsto_sum_chiReal_prime_div {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ P_inf : ℝ,
      Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.Icc 1 N, (if n.Prime then chiReal d n / (n : ℝ) else 0))
        atTop (𝓝 P_inf) := by
  -- Step 1: Deduce convergence of M_χ(N) = ∑_{n=1}^N χ_d(n) * primeLog n / n
  obtain ⟨C_V, hCV⟩ := exists_tendsto_sum_chiReal_vonMangoldt_div hd_sq
  have hdiff_sum : Summable (fun n : ℕ =>
      chiReal d n * (ArithmeticFunction.vonMangoldt n - primeLog n) / (n : ℝ)) := by
    refine Summable.of_norm <| summable_vonMangoldt_sub_primeLog_div.of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (vonMangoldt_sub_primeLog_nonneg n), Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (vonMangoldt_sub_primeLog_nonneg n) (abs_chiReal_le_one d n))
      (by positivity)
  have hdiff_tendsto : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        chiReal d n * (ArithmeticFunction.vonMangoldt n - primeLog n) / (n : ℝ))
      atTop (𝓝 (∑' n : ℕ, chiReal d n * (ArithmeticFunction.vonMangoldt n - primeLog n) / (n : ℝ))) := by
    have ht := hdiff_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine ht.congr fun N => ?_
    dsimp only [Function.comp_apply]
    have hr0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr0, Finset.sum_insert (by simp), Nat.cast_zero, div_zero, zero_add]
  let M_chi : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, chiReal d n * primeLog n / (n : ℝ)
  have hM_tendsto : Tendsto M_chi atTop
      (𝓝 (C_V - ∑' n : ℕ, chiReal d n * (ArithmeticFunction.vonMangoldt n - primeLog n) / (n : ℝ))) := by
    refine (hCV.sub hdiff_tendsto).congr fun N => ?_
    dsimp [M_chi]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  -- Step 2: Partial summation with w(n) = (Real.log (max (n : ℝ) 2))⁻¹
  obtain ⟨B_M, hBM_pos, hBM⟩ := exists_bound_of_tendsto_nat hM_tendsto
  let w : ℕ → ℝ := fun n => (Real.log (max (n : ℝ) 2))⁻¹
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n =>
    inv_pos.mpr (Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _)))
  have hw_anti : ∀ n : ℕ, w (n + 1) ≤ w n := fun n => by
    dsimp [w]
    refine inv_anti₀ (Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _))) ?_
    exact Real.log_le_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _))
      (max_le_max_right 2 (by exact_mod_cast (Nat.le_succ n)))
  have hw_zero : Tendsto w atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n : ℕ => Real.log (max (n : ℝ) 2)) atTop atTop := by
      refine (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      dsimp only [Function.comp_apply]
      rw [max_eq_left (by exact_mod_cast hn)]
    exact tendsto_inv_atTop_zero.comp hlog_top
  have htel_w : Summable (fun m : ℕ => B_M * (w (m + 1) - w (m + 2))) := by
    refine summable_of_sum_range_le
      (fun m => mul_nonneg hBM_pos.le (sub_nonneg.mpr (hw_anti (m + 1))))
      (c := B_M * w 1) (fun M => ?_)
    have htel : ∑ m ∈ Finset.range M, B_M * (w (m + 1) - w (m + 2)) =
        B_M * w 1 - B_M * w (M + 1) := by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htel]
    have : 0 ≤ B_M * w (M + 1) := mul_nonneg hBM_pos.le (hw_pos (M + 1)).le
    linarith
  have hMw_sum : Summable (fun m : ℕ => M_chi (m + 1) * (w (m + 1) - w (m + 2))) := by
    refine Summable.of_norm <| htel_w.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw_anti (m + 1)))]
    exact mul_le_mul_of_nonneg_right (hBM (m + 1)) (sub_nonneg.mpr (hw_anti (m + 1)))
  refine ⟨∑' m : ℕ, M_chi (m + 1) * (w (m + 1) - w (m + 2)), ?_⟩
  have hrem0 : Tendsto (fun M : ℕ => M_chi (M + 1) * w (M + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using (hM_tendsto.comp (tendsto_add_atTop_nat 1)).mul
      (hw_zero.comp (tendsto_add_atTop_nat 1))
  have hcomb := hMw_sum.hasSum.tendsto_sum_nat.add hrem0
  rw [add_zero] at hcomb
  have hshift : Tendsto
      (fun M : ℕ => ∑ n ∈ Finset.Icc 1 (M + 1), (if n.Prime then chiReal d n / (n : ℝ) else 0))
      atTop (𝓝 (∑' m : ℕ, M_chi (m + 1) * (w (m + 1) - w (m + 2)))) := by
    refine hcomb.congr fun M => ?_
    have hterm_eq : ∑ n ∈ Finset.Icc 1 (M + 1), (if n.Prime then chiReal d n / (n : ℝ) else 0) =
        ∑ n ∈ Finset.Icc 1 (M + 1), (chiReal d n * primeLog n / (n : ℝ)) * w n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold primeLog
      split_ifs with hp
      · dsimp [w]
        rw [max_eq_left (by exact_mod_cast hp.two_le)]
        have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
        field_simp [hlog_ne]
      · simp
    rw [hterm_eq, sum_Icc_mul_by_parts _ _ (by omega : 1 ≤ M + 1)]
    change (∑ m ∈ Finset.range M, M_chi (m + 1) * (w (m + 1) - w (m + 2))) +
        M_chi (M + 1) * w (M + 1) =
      M_chi (M + 1) * w (M + 1) +
        ∑ n ∈ Finset.Ico 1 (M + 1), M_chi n * (w n - w (n + 1))
    rw [add_comm]
    congr 1
    refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro m1 _ m2 _ h; omega
    · intro n hn; rw [Finset.mem_Ico] at hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _; rfl
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Ordered prime-product evaluation for the Dirichlet `L`-series at `s = 1`:
`∏_{p ≤ N, p prime} (1 - χ_d(p) / p)⁻¹ → L(1, χ_d)` as `N → ∞`. -/
lemma tendsto_inv_one_sub_chi_prod {d : ℤ} (hd_sq : ¬ IsSquare d) :
    Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (1 - chiReal d p / (p : ℝ))⁻¹)
      atTop (𝓝 (LOneChi d)) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  let _ : NeZero (4 * d.natAbs) := ⟨by have := Int.natAbs_pos.mpr hd; omega⟩
  obtain ⟨P_inf, hP_tendsto⟩ := exists_tendsto_sum_chiReal_prime_div hd_sq
  obtain ⟨B_P, hBP_pos, hBP⟩ := exists_bound_of_tendsto_nat hP_tendsto
  let a_p : ℕ → ℝ := fun n => if n.Prime then chiReal d n / (n : ℝ) else 0
  let P_chi : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, a_p n
  -- Step 1: Uniform O(1 / p^2) remainder r_d(σ, p) = -log(1 - χ_d(p) p^{-σ}) - χ_d(p) p^{-σ}
  let r_d : ℝ → ℕ → ℝ := fun σ p =>
    if p.Prime then
      -Real.log (1 - chiReal d p * (p : ℝ) ^ (-σ)) - chiReal d p * (p : ℝ) ^ (-σ)
    else 0
  have hr_bound : ∀ {σ : ℝ}, 1 ≤ σ → ∀ n : ℕ, ‖r_d σ n‖ ≤ 2 / (n : ℝ) ^ 2 := by
    intro σ hσ n
    rw [Real.norm_eq_abs]
    dsimp [r_d]
    split_ifs with hp
    · have hp_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < (n : ℝ) := by linarith
      set x : ℝ := chiReal d n * (n : ℝ) ^ (-σ)
      have hx_le_inv : |x| ≤ (n : ℝ)⁻¹ := by
        dsimp [x]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
        calc |chiReal d n| * (n : ℝ) ^ (-σ)
            ≤ 1 * (n : ℝ) ^ (-(1 : ℝ)) :=
              mul_le_mul (abs_chiReal_le_one d n)
                (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
                (by positivity) zero_le_one
          _ = (n : ℝ)⁻¹ := by rw [one_mul, Real.rpow_neg_one]
      have hx_half : |x| ≤ 1 / 2 :=
        le_trans hx_le_inv (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp_ge2)
      have hx_lt1 : |x| < 1 := by linarith
      have hlog_rem := Real.abs_log_sub_add_sum_range_le hx_lt1 1
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
        div_one] at hlog_rem
      have hrew : |-Real.log (1 - x) - x| = |x + Real.log (1 - x)| := by
        rw [← abs_neg]; ring_nf
      rw [hrew]
      have h1_sub : 1 / 2 ≤ 1 - |x| := by linarith
      calc |x + Real.log (1 - x)| ≤ |x| ^ 2 / (1 - |x|) := hlog_rem
        _ ≤ |x| ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h1_sub
        _ = 2 * |x| ^ 2 := by ring
        _ ≤ 2 * ((n : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg x]) hx_le_inv) (by norm_num)
        _ = 2 / (n : ℝ) ^ 2 := by rw [inv_pow]; ring
    · simp; positivity
  have h2_div_sq_sum : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2
  have hr_summable : ∀ {σ : ℝ}, 1 ≤ σ → Summable (r_d σ) := fun hσ =>
    (h2_div_sq_sum.of_nonneg_of_le (fun _ => norm_nonneg _) (hr_bound hσ)).of_norm
  -- Step 2: Abel's theorem for ∑' p : Nat.Primes, χ_d(p) p^{-σ} as σ_k = 1 + 1/(k+1) → 1⁺
  let σseq : ℕ → ℝ := fun k => (1 : ℝ) + ((k : ℝ) + 1)⁻¹
  have hσ_gt1 : ∀ k : ℕ, 1 < σseq k := fun k => by
    dsimp [σseq]
    have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hσ_lim : Tendsto σseq atTop (𝓝 1) := by
    simpa [σseq] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have habel_id : ∀ {σ : ℝ}, 1 < σ →
      (∑' p : Nat.Primes, chiReal d p.1 * (p.1 : ℝ) ^ (-σ)) =
        ∑' m : ℕ, P_chi (m + 1) *
          (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1))) := by
    intro σ hσ1
    have hap_sum : Summable (fun n : ℕ => a_p n * (n : ℝ) ^ (-(σ - 1))) := by
      have hdom_σ : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      refine Summable.of_norm <| hdom_σ.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [Real.norm_eq_abs]
      dsimp [a_p]
      split_ifs with hp
      · have hp_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.pos
        rw [abs_mul, abs_div, abs_of_pos hp_pos,
          abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
        calc (|chiReal d n| / (n : ℝ)) * (n : ℝ) ^ (-(σ - 1))
            ≤ (1 / (n : ℝ)) * (n : ℝ) ^ (-(σ - 1)) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (abs_chiReal_le_one d n) hp_pos.le) (by positivity)
          _ = (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(σ - 1)) := by
              rw [Real.rpow_neg_one, one_div]
          _ = (n : ℝ) ^ (-σ) := by rw [← Real.rpow_add hp_pos]; ring_nf
      · simp; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hsubtype : (∑' p : Nat.Primes, chiReal d p.1 * (p.1 : ℝ) ^ (-σ)) =
        ∑' n : ℕ, a_p n * (n : ℝ) ^ (-(σ - 1)) := by
      refine (tsum_subtype {n : ℕ | n.Prime}
        (fun n : ℕ => chiReal d n * (n : ℝ) ^ (-σ))).trans (tsum_congr fun n => ?_)
      rw [Set.indicator_apply]
      dsimp [a_p]
      split_ifs with hp
      · have hp_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.pos
        calc chiReal d n * (n : ℝ) ^ (-σ)
            = chiReal d n * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(σ - 1))) := by
                rw [← Real.rpow_add hp_pos]; ring_nf
          _ = (chiReal d n / (n : ℝ)) * (n : ℝ) ^ (-(σ - 1)) := by
                rw [Real.rpow_neg_one]; ring
      · simp
    rw [hsubtype]
    have htel_σ : HasSum
        (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1))) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hfin : ∀ M : ℕ,
            ∑ m ∈ Finset.range M,
              (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1))) =
              1 - ((M + 1 : ℕ) : ℝ) ^ (-(σ - 1)) := by
          intro M
          induction M with
          | zero => simp
          | succ M ih => rw [Finset.sum_range_succ, ih]; ring
        simp_rw [hfin]
        have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-(σ - 1))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      · intro m
        rw [sub_nonneg]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (Nat.le_succ (m + 1))) (by linarith)
    have hP_sum : Summable (fun m : ℕ => P_chi (m + 1) *
        (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)))) := by
      refine Summable.of_norm <| (htel_σ.summable.mul_left B_P).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun m => ?_
      have hdiff_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)) := by
        rw [sub_nonneg]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (Nat.le_succ (m + 1))) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_right (hBP (m + 1)) hdiff_nn
    have hlhs_lim : Tendsto
        (fun M : ℕ => ∑ n ∈ Finset.Icc 1 (M + 1), a_p n * (n : ℝ) ^ (-(σ - 1)))
        atTop (𝓝 (∑' n : ℕ, a_p n * (n : ℝ) ^ (-(σ - 1)))) := by
      have ht := hap_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
      refine ht.congr fun M => ?_
      dsimp only [Function.comp_apply]
      have hr0 : Finset.range (M + 2) = insert 0 (Finset.Icc 1 (M + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr0, Finset.sum_insert (by simp)]
      have ha0 : a_p 0 = 0 := by simp [a_p]
      rw [ha0, zero_mul, zero_add]
    have hrem0 : Tendsto (fun M : ℕ => P_chi (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (-(σ - 1)))
        atTop (𝓝 0) := by
      have hr0 : Tendsto (fun M : ℕ => B_P * ((M + 1 : ℕ) : ℝ) ^ (-(σ - 1))) atTop (𝓝 0) := by
        simpa [mul_zero] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).const_mul B_P
      refine squeeze_zero_norm (fun M => ?_) hr0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      exact mul_le_mul_of_nonneg_right (hBP (M + 1)) (by positivity)
    have hrhs_lim := hP_sum.hasSum.tendsto_sum_nat.add hrem0
    rw [add_zero] at hrhs_lim
    have heq_M : (fun M : ℕ =>
          (∑ m ∈ Finset.range M, P_chi (m + 1) *
            (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)))) +
            P_chi (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (-(σ - 1))) =
        (fun M : ℕ => ∑ n ∈ Finset.Icc 1 (M + 1), a_p n * (n : ℝ) ^ (-(σ - 1))) := by
      ext M
      rw [sum_Icc_mul_by_parts a_p (fun n => (n : ℝ) ^ (-(σ - 1))) (by omega : 1 ≤ M + 1)]
      change (∑ m ∈ Finset.range M, P_chi (m + 1) *
          (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)))) +
          P_chi (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (-(σ - 1)) =
        P_chi (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (-(σ - 1)) +
          ∑ n ∈ Finset.Ico 1 (M + 1), P_chi n *
            ((n : ℝ) ^ (-(σ - 1)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ - 1)))
      rw [add_comm]; congr 1
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m1 _ m2 _ h; omega
      · intro n hn; rw [Finset.mem_Ico] at hn
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; rfl
    exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr (congr_fun heq_M))
  -- Deduce Tendsto (fun k => ∑' p : Nat.Primes, χ_d(p) p^{-σseq k}) atTop (𝓝 P_inf):
  have habel_lim : Tendsto
      (fun k : ℕ => ∑' p : Nat.Primes, chiReal d p.1 * (p.1 : ℝ) ^ (-σseq k))
      atTop (𝓝 P_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp hP_tendsto) (ε / 2) (half_pos hε) with ⟨M0, hM0⟩
    -- Finite head m ∈ Finset.range M0 tends to 0 as k → ∞:
    have hhead_lim : Tendsto
        (fun k : ℕ => ∑ m ∈ Finset.range M0, (P_chi (m + 1) - P_inf) *
          (((m + 1 : ℕ) : ℝ) ^ (-(σseq k - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σseq k - 1))))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _m ∈ Finset.range M0, 0 := by simp
      rw [h0]
      refine tendsto_finset_sum (Finset.range M0) fun m _ => ?_
      have hexp0 : Tendsto (fun k : ℕ => -(σseq k - 1)) atTop (𝓝 0) := by
        simpa using (hσ_lim.sub_const (1 : ℝ)).neg
      have ht1 : Tendsto (fun k : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(σseq k - 1))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          (ContinuousAt.tendsto (Real.continuousAt_const_rpow (by positivity))).comp hexp0
      have ht2 : Tendsto (fun k : ℕ => ((m + 2 : ℕ) : ℝ) ^ (-(σseq k - 1))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          (ContinuousAt.tendsto (Real.continuousAt_const_rpow (by positivity))).comp hexp0
      simpa using ((ht1.sub ht2).const_mul (P_chi (m + 1) - P_inf))
    rcases (Metric.tendsto_atTop.mp hhead_lim) (ε / 2) (half_pos hε) with ⟨K0, hK0⟩
    refine ⟨K0, fun k hk => ?_⟩
    rw [Real.dist_eq, habel_id (hσ_gt1 k)]
    set σ := σseq k
    have hσ1 : 1 < σ := hσ_gt1 k
    have htel_σ : HasSum
        (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1))) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hfin : ∀ M : ℕ,
            ∑ m ∈ Finset.range M,
              (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1))) =
              1 - ((M + 1 : ℕ) : ℝ) ^ (-(σ - 1)) := by
          intro M
          induction M with
          | zero => simp
          | succ M ih => rw [Finset.sum_range_succ, ih]; ring
        simp_rw [hfin]
        have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-(σ - 1))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      · intro m
        rw [sub_nonneg]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (Nat.le_succ (m + 1))) (by linarith)
    have hP_sum : Summable (fun m : ℕ => P_chi (m + 1) *
        (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)))) := by
      refine Summable.of_norm <| (htel_σ.summable.mul_left B_P).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun m => ?_
      have hdiff_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)) := by
        rw [sub_nonneg]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (Nat.le_succ (m + 1))) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_right (hBP (m + 1)) hdiff_nn
    have hdiff_tsum :
        (∑' m : ℕ, P_chi (m + 1) *
          (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)))) - P_inf =
        ∑' m : ℕ, (P_chi (m + 1) - P_inf) *
          (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1))) := by
      have h1 : P_inf = ∑' m : ℕ, P_inf *
          (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1))) := by
        rw [tsum_mul_left, htel_σ.tsum_eq, mul_one]
      conv_lhs => rw [h1]
      rw [← Summable.tsum_sub hP_sum (htel_σ.summable.mul_left P_inf)]
      refine tsum_congr fun m => by ring
    rw [hdiff_tsum]
    have hdiff_sum : Summable (fun m : ℕ => (P_chi (m + 1) - P_inf) *
        (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)))) := by
      refine (hP_sum.sub (htel_σ.summable.mul_left P_inf)).congr fun m => by ring
    rw [← hdiff_sum.sum_add_tsum_nat_add M0]
    have hhead_lt : |∑ m ∈ Finset.range M0, (P_chi (m + 1) - P_inf) *
        (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)))| < ε / 2 := by
      simpa [Real.dist_eq, sub_zero, σ] using hK0 k hk
    have htail_le : |∑' j : ℕ, (P_chi (j + M0 + 1) - P_inf) *
        (((j + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1)))| ≤
        ε / 2 := by
      have htel_tail : HasSum
          (fun j : ℕ => (ε / 2) *
            (((j + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1))))
          ((ε / 2) * ((M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1))) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have hfin : ∀ M : ℕ,
              ∑ j ∈ Finset.range M, (ε / 2) *
                (((j + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1))) =
              (ε / 2) * ((M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) -
                (ε / 2) * ((M + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) := by
            intro M
            induction M with
            | zero => simp
            | succ M ih =>
              have hEq : M + 1 + M0 + 1 = M + M0 + 2 := by omega
              rw [Finset.sum_range_succ, ih, hEq]; ring
          simp_rw [hfin]
          have h0 : Tendsto
              (fun M : ℕ => (ε / 2) * ((M + (M0 + 1) : ℕ) : ℝ) ^ (-(σ - 1))) atTop (𝓝 0) := by
            simpa [mul_zero] using
              ((tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp
                ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
                  (tendsto_add_atTop_nat (M0 + 1)))).const_mul (ε / 2)
          have h0' : Tendsto
              (fun M : ℕ => (ε / 2) * ((M + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1))) atTop (𝓝 0) :=
            h0.congr fun M => by
              have hEq : M + (M0 + 1) = M + M0 + 1 := by omega
              rw [hEq]
          simpa using
            (tendsto_const_nhds (x := (ε / 2) * ((M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)))).sub h0'
        · intro j
          refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast (Nat.le_succ (j + M0 + 1))) (by linarith)
      have hshift_sum : Summable (fun j : ℕ => (P_chi (j + M0 + 1) - P_inf) *
          (((j + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1)))) :=
        hdiff_sum.comp_injective (fun a b h => Nat.add_right_cancel h)
      rw [← Real.norm_eq_abs]
      calc ‖∑' j : ℕ, (P_chi (j + M0 + 1) - P_inf) *
              (((j + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1)))‖
          ≤ ∑' j : ℕ, ‖(P_chi (j + M0 + 1) - P_inf) *
              (((j + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1)))‖ :=
            norm_tsum_le_tsum_norm hshift_sum.norm
        _ ≤ ∑' j : ℕ, (ε / 2) *
              (((j + M0 + 1 : ℕ) ^ (-(σ - 1)) : ℝ) - ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1))) := by
            refine Summable.tsum_le_tsum (fun j => ?_) hshift_sum.norm htel_tail.summable
            have hdiff_nn : 0 ≤ ((j + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) -
                ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1)) := by
              rw [sub_nonneg]
              exact Real.rpow_le_rpow_of_nonpos (by positivity)
                (by exact_mod_cast (Nat.le_succ (j + M0 + 1))) (by linarith)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nn]
            have hP_le : |P_chi (j + M0 + 1) - P_inf| ≤ ε / 2 := by
              simpa [Real.dist_eq, P_chi, a_p] using (hM0 (j + M0 + 1) (by omega)).le
            exact mul_le_mul_of_nonneg_right hP_le hdiff_nn
        _ = (ε / 2) * ((M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) := htel_tail.tsum_eq
        _ ≤ (ε / 2) * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ M0 + 1))
                (by linarith))
              (by positivity)
        _ = ε / 2 := mul_one _
    calc |(∑ m ∈ Finset.range M0, (P_chi (m + 1) - P_inf) *
            (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)))) +
          (∑' j : ℕ, (P_chi (j + M0 + 1) - P_inf) *
            (((j + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1))))|
        ≤ |∑ m ∈ Finset.range M0, (P_chi (m + 1) - P_inf) *
            (((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((m + 2 : ℕ) : ℝ) ^ (-(σ - 1)))| +
          |∑' j : ℕ, (P_chi (j + M0 + 1) - P_inf) *
            (((j + M0 + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((j + M0 + 2 : ℕ) : ℝ) ^ (-(σ - 1)))| :=
          abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_lt htail_le
      _ = ε := add_halves ε
  -- Step 3: Dominated convergence for ∑' n, r_d (σseq k) n → ∑' n, r_d 1 n, and Euler product at s = 1
  have hr_lim : Tendsto (fun k : ℕ => ∑' n : ℕ, r_d (σseq k) n) atTop (𝓝 (∑' n : ℕ, r_d 1 n)) := by
    refine tendsto_tsum_of_dominated_convergence h2_div_sq_sum (fun n => ?_) ?_
    · dsimp [r_d]
      split_ifs with hp
      · have hp_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.pos
        have hp_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
        have hrpow_t : Tendsto (fun k : ℕ => (n : ℝ) ^ (-σseq k)) atTop (𝓝 ((n : ℝ) ^ (-(1 : ℝ)))) :=
          (ContinuousAt.tendsto (Real.continuousAt_const_rpow hp_pos.ne')).comp hσ_lim.neg
        have harg_ne : 1 - chiReal d n * (n : ℝ) ^ (-(1 : ℝ)) ≠ 0 := by
          rw [Real.rpow_neg_one]
          have habs : |chiReal d n * (n : ℝ)⁻¹| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
            calc |chiReal d n| * (n : ℝ)⁻¹ ≤ 1 * (n : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right (abs_chiReal_le_one d n) (by positivity)
              _ ≤ 1 / 2 := by
                  rw [one_mul, inv_eq_one_div]
                  exact one_div_le_one_div_of_le (by norm_num) hp_ge2
          have := le_abs_self (chiReal d n * (n : ℝ)⁻¹)
          linarith
        have hinner := (tendsto_const_nhds (x := (1 : ℝ))).sub (hrpow_t.const_mul (chiReal d n))
        exact ((ContinuousAt.tendsto (Real.continuousAt_log harg_ne)).comp hinner).neg.sub
          (hrpow_t.const_mul (chiReal d n))
      · exact tendsto_const_nhds
    · exact Eventually.of_forall fun k n => hr_bound (hσ_gt1 k).le n
  have hexp_eq_L : Real.exp (P_inf + ∑' n : ℕ, r_d 1 n) = LOneChi d := by
    have hexp_seq : ∀ k : ℕ,
        Real.exp ((∑' p : Nat.Primes, chiReal d p.1 * (p.1 : ℝ) ^ (-σseq k)) +
          ∑' n : ℕ, r_d (σseq k) n) =
        ((chiDirichlet hd).LFunction (σseq k : ℂ)).re := by
      intro k
      set x := σseq k
      have hx : 1 < x := hσ_gt1 k
      have hx_re : 1 < ((x : ℂ)).re := by simpa using hx
      rw [DirichletCharacter.LFunction_eq_LSeries (chiDirichlet hd) hx_re,
        ← DirichletCharacter.LSeries_eulerProduct_exp_log (chiDirichlet hd) hx_re]
      let termR : Nat.Primes → ℝ := fun p => -Real.log (1 - chiReal d p.1 * (p.1 : ℝ) ^ (-x))
      have hterm_eq : (fun p : Nat.Primes =>
          -Complex.log (1 - chiDirichlet hd p.1 * (p.1 : ℂ) ^ (-(x : ℂ)))) =
          fun p : Nat.Primes => (termR p : ℂ) := by
        ext p
        have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
        have hp_ge2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
        have hrpow_lt1 : (p.1 : ℝ) ^ (-x) < 1 := by
          rw [Real.rpow_neg hp_pos.le]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
        have harg_pos : 0 < 1 - chiReal d p.1 * (p.1 : ℝ) ^ (-x) := by
          have habs : |chiReal d p.1 * (p.1 : ℝ) ^ (-x)| ≤ (p.1 : ℝ) ^ (-x) := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
            exact mul_le_of_le_one_left (by positivity) (abs_chiReal_le_one d p.1)
          linarith [le_abs_self (chiReal d p.1 * (p.1 : ℝ) ^ (-x))]
        have hcast_in : (1 - chiDirichlet hd p.1 * (p.1 : ℂ) ^ (-(x : ℂ))) =
            ((1 - chiReal d p.1 * (p.1 : ℝ) ^ (-x) : ℝ) : ℂ) := by
          have hchi_p : chiDirichlet hd (p.1 : ZMod (4 * d.natAbs)) = (chiReal d p.1 : ℂ) :=
            chiDirichlet_natCast hd p.1
          have hcpow : ((p.1 : ℂ) ^ (-(x : ℂ))) = (((p.1 : ℝ) ^ (-x) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
              Complex.ofReal_cpow hp_pos.le (-x)]
          rw [hchi_p, hcpow]; push_cast; rfl
        rw [hcast_in, ← Complex.ofReal_log harg_pos.le, ← Complex.ofReal_neg]
      rw [hterm_eq, ← Complex.ofReal_tsum, ← Complex.ofReal_exp, Complex.ofReal_re]
      congr 1
      have hr_sub : (∑' n : ℕ, r_d x n) = ∑' p : Nat.Primes, r_d x p.1 := by
        symm
        refine (tsum_subtype {n : ℕ | n.Prime} (r_d x)).trans (tsum_congr fun n => ?_)
        rw [Set.indicator_apply]; dsimp [r_d]
        split_ifs with hp <;> rfl
      rw [hr_sub]
      have hpr_sum : Summable (fun p : Nat.Primes => r_d x p.1) := by
        refine (@summable_subtype_iff_indicator ℝ ℕ _ _ (r_d x) {n : ℕ | n.Prime}).mpr ?_
        refine (hr_summable hx.le).congr fun n => ?_
        rw [Set.indicator_apply]; dsimp [r_d]; split_ifs <;> rfl
      have hpc_sum : Summable (fun p : Nat.Primes => chiReal d p.1 * (p.1 : ℝ) ^ (-x)) := by
        have hdom : Summable (fun n : ℕ => (n : ℝ) ^ (-x)) :=
          Real.summable_nat_rpow.mpr (by linarith)
        refine (@summable_subtype_iff_indicator ℝ ℕ _ _
          (fun n : ℕ => chiReal d n * (n : ℝ) ^ (-x)) {n : ℕ | n.Prime}).mpr ?_
        refine Summable.of_norm <| hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs, Set.indicator_apply]
        split_ifs with hp
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)]
          exact mul_le_of_le_one_left (by positivity) (abs_chiReal_le_one d n)
        · simp; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
      rw [← Summable.tsum_add hpc_sum hpr_sum]
      refine tsum_congr fun p => ?_
      dsimp [r_d, termR]; rw [if_pos p.2]; ring
    have hlhs_t : Tendsto
        (fun k : ℕ => Real.exp ((∑' p : Nat.Primes, chiReal d p.1 * (p.1 : ℝ) ^ (-σseq k)) +
          ∑' n : ℕ, r_d (σseq k) n))
        atTop (𝓝 (Real.exp (P_inf + ∑' n : ℕ, r_d 1 n))) :=
      (Real.continuous_exp.tendsto _).comp (habel_lim.add hr_lim)
    have hχ_ne : chiDirichlet hd ≠ 1 := chiDirichlet_ne_one hd_sq hd
    have hcont : Continuous fun x : ℝ => ((chiDirichlet hd).LFunction (x : ℂ)).re :=
      Complex.continuous_re.comp
        ((DirichletCharacter.differentiable_LFunction hχ_ne).continuous.comp
          Complex.continuous_ofReal)
    have hrhs_t : Tendsto (fun k : ℕ => ((chiDirichlet hd).LFunction (σseq k : ℂ)).re)
        atTop (𝓝 (LOneChi d)) := by
      unfold LOneChi; rw [dif_neg hd]
      simpa [Function.comp_def] using (hcont.tendsto 1).comp hσ_lim
    exact tendsto_nhds_unique hlhs_t (hrhs_t.congr fun k => (hexp_seq k).symm)
  -- Step 4: Finite prime partial sums of -log(1 - χ_d(p)/p) converge to P_inf + ∑' n, r_d 1 n
  rw [← hexp_eq_L]
  have hr1_part : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), r_d 1 n)
      atTop (𝓝 (∑' n : ℕ, r_d 1 n)) :=
    (hr_summable le_rfl).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsum_log : Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, a_p n) + ∑ n ∈ Finset.range (N + 1), r_d 1 n)
      atTop (𝓝 (P_inf + ∑' n : ℕ, r_d 1 n)) :=
    hP_tendsto.add hr1_part
  have hexp_N := (Real.continuous_exp.tendsto _).comp hsum_log
  refine hexp_N.congr fun N => ?_
  dsimp only [Function.comp_apply]
  have ha_filter : ∑ n ∈ Finset.Icc 1 N, a_p n =
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, chiReal d p / (p : ℝ) := by
    have hr0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Finset.sum_filter, hr0, Finset.sum_insert (by simp), if_neg Nat.not_prime_zero, zero_add]
  have hr_filter : ∑ n ∈ Finset.range (N + 1), r_d 1 n =
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (-Real.log (1 - chiReal d p / (p : ℝ)) - chiReal d p / (p : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [r_d]
    split_ifs with hp
    · rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    · rfl
  rw [ha_filter, hr_filter, ← Finset.sum_add_distrib]
  have hcancel : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (chiReal d p / (p : ℝ) + (-Real.log (1 - chiReal d p / (p : ℝ)) - chiReal d p / (p : ℝ))) =
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        Real.log ((1 - chiReal d p / (p : ℝ))⁻¹) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_inv]; ring
  rw [hcancel, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have habs : |chiReal d p / (p : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hp_pos]
    calc |chiReal d p| / (p : ℝ) ≤ 1 / (p : ℝ) :=
          div_le_div_of_nonneg_right (abs_chiReal_le_one d p) hp_pos.le
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp_ge2
  have h1_pos : 0 < 1 - chiReal d p / (p : ℝ) := by
    have := le_abs_self (chiReal d p / (p : ℝ)); linarith
  exact Real.exp_log (inv_pos.mpr h1_pos)

/-- Closed-form evaluation of `τ_p(S_d)` at all primes `p` coprime to `4 |d|`:
`τ_p(S_d) = (1 - p⁻¹)^4 * (1 + (4 + χ_d(p)) / p + 1 / p^2)`. -/
theorem tauAdic_of_coprime {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp_cop : Nat.Coprime p (4 * d.natAbs)) :
    tauAdic d p =
      (1 - (p : ℝ)⁻¹) ^ 4 * (1 + (4 + chiReal d p) / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
  rw [tauAdic_eq_series hd hp]
  congr 1
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1mp_ne : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
  have htsum_eq : (∑' j : ℕ, (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1)) =
      ((1 + chiReal d p) / (p : ℝ)) * (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hcongr : (fun j : ℕ => (nuMod d (p ^ (j + 1)) : ℝ) / (p : ℝ) ^ (j + 1)) =
        fun j : ℕ => ((1 + chiReal d p) / (p : ℝ)) * ((p : ℝ)⁻¹) ^ j := by
      ext j
      rw [nuMod_prime_pow_eq_one_add_chiReal hd hp hp_cop (by omega : 1 ≤ j + 1),
        pow_succ, inv_pow]
      field_simp [hp_pos.ne']
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hp_inv_lt1]
  rw [htsum_eq, mul_comm ((1 + chiReal d p) / (p : ℝ)), ← mul_assoc,
    mul_inv_cancel₀ h1mp_ne, one_mul]
  ring

/-- Convergence and strict positivity of the ordered `p`-adic Euler product `eulerProductAdic d`
for every non-square integer `d`. Each prime factor `tauAdic d p` is multiplied and divided by the
auxiliary factor `(1 - χ_d(p) p⁻¹)` (`χ_d = chiReal d` modulo `4 |d|`), so the auxiliary factors
cancel identically at every prime `p` and the limit `E = eulerProductAdic d` is independent of the
auxiliary modulus `4 |d|`. -/
theorem tendsto_eulerProductAdic {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ E : ℝ, 0 < E ∧
      Tendsto (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, tauAdic d p)
        atTop (𝓝 E) := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  let g : ℕ → ℝ := fun p =>
    if p.Prime then tauAdic d p * (1 - chiReal d p / (p : ℝ)) else 1
  have hg_pos : ∀ n : ℕ, 0 < g n := by
    intro n; dsimp [g]
    split_ifs with hp
    · have hp_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have habs : |chiReal d n / (n : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hp_pos]
        exact le_trans (div_le_div_of_nonneg_right (abs_chiReal_le_one d n) hp_pos.le)
          (one_div_le_one_div_of_le (by norm_num) hp_ge2)
      have h1_pos : 0 < 1 - chiReal d n / (n : ℝ) := by
        have := le_abs_self (chiReal d n / (n : ℝ)); linarith
      exact mul_pos (tauAdic_pos hd hp) h1_pos
    · exact zero_lt_one
  have hg_cop_bound : ∀ {p : ℕ}, p.Prime → Nat.Coprime p (4 * d.natAbs) →
      |g p - 1| ≤ 46 / (p : ℝ) ^ 2 := by
    intro p hp hcop
    dsimp [g]; rw [if_pos hp, tauAdic_of_coprime hd hp hcop]
    set x : ℝ := (p : ℝ)⁻¹
    set c : ℝ := chiReal d p
    have hc_sq : c ^ 2 = 1 := chiReal_sq_eq_one hcop
    have hc_abs : |c| ≤ 1 := abs_chiReal_le_one d p
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hx_nn : 0 ≤ x := by dsimp [x]; positivity
    have hx_le : x ≤ 1 / 2 := by
      dsimp [x]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp_ge2
    have hpoly : (1 - x) ^ 4 * (1 + (4 + c) / (p : ℝ) + 1 / (p : ℝ) ^ 2) *
          (1 - c / (p : ℝ)) - 1 =
        (c ^ 2 - 1) * (-x ^ 2 * (1 - x) ^ 4) +
          x ^ 2 * (-(10 + 4 * c) + (20 + 15 * c) * x - (15 + 20 * c) * x ^ 2 +
            (4 + 10 * c) * x ^ 3 - c * x ^ 5) := by
      dsimp [x]; simp only [div_eq_mul_inv, one_mul, inv_pow]; ring
    rw [hpoly, hc_sq, sub_self, zero_mul, zero_add, abs_mul, abs_of_nonneg (sq_nonneg x)]
    have hinner_le : |-(10 + 4 * c) + (20 + 15 * c) * x - (15 + 20 * c) * x ^ 2 +
        (4 + 10 * c) * x ^ 3 - c * x ^ 5| ≤ 46 := by
      have hc1 : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc_abs
      have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 / 4 := ⟨sq_nonneg x, by nlinarith⟩
      have hx3 : 0 ≤ x ^ 3 ∧ x ^ 3 ≤ 1 / 8 := ⟨by positivity, by nlinarith⟩
      have hx5 : 0 ≤ x ^ 5 ∧ x ^ 5 ≤ 1 / 32 := ⟨by positivity, by nlinarith⟩
      rw [abs_le]
      constructor <;> nlinarith
    calc x ^ 2 * |-(10 + 4 * c) + (20 + 15 * c) * x - (15 + 20 * c) * x ^ 2 +
            (4 + 10 * c) * x ^ 3 - c * x ^ 5|
        ≤ x ^ 2 * 46 := mul_le_mul_of_nonneg_left hinner_le (sq_nonneg x)
      _ = 46 / (p : ℝ) ^ 2 := by dsimp [x]; rw [inv_pow]; ring
  -- Summability of Real.log (g n): for n > max 9 (4 * d.natAbs), n.Prime → Coprime n (4 * d.natAbs) ∧ |g n - 1| ≤ 1/2
  have hlog_g_sum : Summable (fun n : ℕ => Real.log (g n)) := by
    have hdom : Summable (fun n : ℕ => 92 / (n : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 92
    set N_bad : ℕ := max 10 (4 * d.natAbs + 1)
    rw [← summable_nat_add_iff N_bad]
    rw [← summable_nat_add_iff N_bad] at hdom
    refine Summable.of_norm <| hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    set n : ℕ := k + N_bad
    rw [Real.norm_eq_abs]
    by_cases hp : n.Prime
    · have hn_gt_4d : 4 * d.natAbs < n := by
        have : 4 * d.natAbs + 1 ≤ N_bad := le_max_right _ _
        dsimp [n]; omega
      have hn_ge10 : 10 ≤ n := by
        have : 10 ≤ N_bad := le_max_left _ _
        dsimp [n]; omega
      have hcop : Nat.Coprime n (4 * d.natAbs) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have hpos : 0 < 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
        have := Nat.le_of_dvd hpos hdvd
        omega
      have hg_diff := hg_cop_bound hp hcop
      set u : ℝ := 1 - g n
      have hu_abs : |u| ≤ 46 / (n : ℝ) ^ 2 := by
        dsimp [u]; rwa [abs_sub_comm]
      have hn_sq_ge100 : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge10
        nlinarith
      have hu_half : |u| ≤ 1 / 2 :=
        le_trans hu_abs (by
          calc (46 : ℝ) / (n : ℝ) ^ 2 ≤ 46 / 100 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_sq_ge100
            _ ≤ 1 / 2 := by norm_num)
      have hlog_rem := Real.abs_log_sub_add_sum_range_le (by linarith : |u| < 1) 0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one] at hlog_rem
      have h1mu : 1 - u = g n := by dsimp [u]; ring
      rw [h1mu] at hlog_rem
      have h1_sub_u : 1 / 2 ≤ 1 - |u| := by linarith
      calc |Real.log (g n)| ≤ |u| / (1 - |u|) := hlog_rem
        _ ≤ |u| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg u) (by norm_num) h1_sub_u
        _ = 2 * |u| := by ring
        _ ≤ 2 * (46 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hu_abs (by norm_num)
        _ = 92 / (n : ℝ) ^ 2 := by ring
    · have hg1 : g n = 1 := by dsimp [g]; rw [if_neg hp]
      rw [hg1, Real.log_one, abs_zero]
      positivity
  have hg_prod_lim : Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, g p)
      atTop (𝓝 (Real.exp (∑' n : ℕ, Real.log (g n)))) := by
    have hpart := hlog_g_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hexp := (Real.continuous_exp.tendsto _).comp hpart
    refine hexp.congr fun N => ?_
    dsimp only [Function.comp_apply]
    have hfilter : ∑ n ∈ Finset.range (N + 1), Real.log (g n) =
        ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (g p) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hp : n.Prime
      · rw [if_pos hp]
      · rw [if_neg hp]; dsimp [g]; rw [if_neg hp, Real.log_one]
    rw [hfilter, Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => Real.exp_log (hg_pos p)
  refine ⟨Real.exp (∑' n : ℕ, Real.log (g n)) * LOneChi d,
    mul_pos (Real.exp_pos _) (LOneChi_pos hd_sq), ?_⟩
  refine (hg_prod_lim.mul (tendsto_inv_one_sub_chi_prod hd_sq)).congr fun N => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have habs : |chiReal d p / (p : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hp_pos]
    exact le_trans (div_le_div_of_nonneg_right (abs_chiReal_le_one d p) hp_pos.le)
      (one_div_le_one_div_of_le (by norm_num) hp_ge2)
  have h1_ne : 1 - chiReal d p / (p : ℝ) ≠ 0 := by
    have := le_abs_self (chiReal d p / (p : ℝ)); linarith
  dsimp [g]; rw [if_pos hp_pr, mul_assoc, mul_inv_cancel₀ h1_ne, mul_one]

/-- Strict positivity of the ordered `p`-adic Euler product `eulerProductAdic d > 0`
for every non-square integer `d`. -/
theorem eulerProductAdic_pos {d : ℤ} (hd_sq : ¬ IsSquare d) :
    0 < eulerProductAdic d := by
  obtain ⟨E, hE_pos, hE_lim⟩ := tendsto_eulerProductAdic hd_sq
  unfold eulerProductAdic
  rwa [hE_lim.limUnder_eq]

/-- Strict positivity of Peyre's Tamagawa leading constant `c(S_d) > 0`
for every non-square integer `d`. -/
theorem peyreConstant_pos_of_not_isSquare {d : ℤ} (hd_sq : ¬ IsSquare d) :
    0 < peyreConstant d := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  unfold peyreConstant alphaPeyre
  exact mul_pos (mul_pos (by norm_num) (tauInfty_pos hd)) (eulerProductAdic_pos hd_sq)

end QuinticDelPezzoManin
