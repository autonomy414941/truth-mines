module

public import Mathlib.Data.Rat.Cast.Order
public import TruthMines.Results.OddPerfectPrimeMultiplicity.LinkingAndCollisions

/-!
# Linear Multiplicity Lower Bounds on `Ω(N)` in Terms of `ω(N)` for Odd Perfect Numbers

This module combines Euler's odd perfect number theorem, exact prime-exponent conservation,
the Eisenstein–cyclotomic Diophantine exclusions, and the universal `(S₂,₂, S₃,₁)` collision
identity to prove new linear lower bounds on `Ω(N) = ArithmeticFunction.cardFactors N` in terms of
`ω(N) = ArithmeticFunction.cardDistinctFactors N` for any odd perfect number `N`:

* **General unconditional bound (`odd_perfect_multiplicity_bound`)**:
  `51 * ω(N) ≤ 19 * Ω(N) + 96` (equivalently `(51 / 19 : ℚ) * ω(N) - 96 / 19 ≤ Ω(N)`).
* **`3 ∤ N` bound (`odd_perfect_not_dvd_three_multiplicity_bound`)**:
  `78 * ω(N) ≤ 29 * Ω(N) + 69` (equivalently `(78 / 29 : ℚ) * ω(N) - 69 / 29 ≤ Ω(N)`).
* **Non-unit Euler-exponent bounds (`odd_perfect_nonunit_euler_bound`,
  `odd_perfect_not_dvd_three_nonunit_euler_bound`)**:
  `51 * ω(N) ≤ 19 * Ω(N) + 37` in general and `78 * ω(N) + 21 ≤ 29 * Ω(N)` when `3 ∤ N`.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectPrimeMultiplicity

open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega ArithmeticFunction.omega

/-! ## Finite-set fiber, partition, and canonical `minFac` helpers -/

private lemma odd_of_prime_ge_three {q : ℕ} (hq : Nat.Prime q) (h3 : 3 ≤ q) : Odd q := by
  rcases hq.eq_two_or_odd with h2 | ho
  · omega
  · exact Nat.odd_iff.mpr ho

private lemma seven_le_of_odd_ge_five_mod_one {p : ℕ} (h5 : 5 ≤ p) (hodd : Odd p)
    (hm1 : p % 3 = 1) : 7 ≤ p := by
  rcases hodd with ⟨k, hk⟩
  omega

private lemma finset_card_le_one {α : Type*} {s : Finset α}
    (h : ∀ x ∈ s, ∀ y ∈ s, x = y) : s.card ≤ 1 :=
  Finset.card_le_one.mpr h

private lemma finset_card_le_two_of_no_three {α : Type*} [DecidableEq α] {s : Finset α}
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y = z) :
    s.card ≤ 2 := by
  by_contra hgt
  have h1 : 0 < s.card := by omega
  rcases Finset.card_pos.mp h1 with ⟨x, hx⟩
  have h2 : 0 < (s.erase x).card := by
    have hc1 := Finset.card_erase_of_mem hx
    omega
  rcases Finset.card_pos.mp h2 with ⟨y, hy⟩
  have h3 : 0 < ((s.erase x).erase y).card := by
    have hc1 := Finset.card_erase_of_mem hx
    have hc2 := Finset.card_erase_of_mem hy
    omega
  rcases Finset.card_pos.mp h3 with ⟨z, hz⟩
  have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy).1
  have hy_s : y ∈ s := (Finset.mem_erase.mp hy).2
  have hz_ne_y : z ≠ y := (Finset.mem_erase.mp hz).1
  have hz_ex : z ∈ s.erase x := (Finset.mem_erase.mp hz).2
  have hz_ne_x : z ≠ x := (Finset.mem_erase.mp hz_ex).1
  have hz_s : z ∈ s := (Finset.mem_erase.mp hz_ex).2
  exact hz_ne_y (h x hx y hy_s z hz_s hy_ne_x.symm hz_ne_x.symm).symm

private lemma card_eq_sum_fiber_card {U L : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ p ∈ U, f p ∈ L) :
    U.card = ∑ c ∈ L, (U.filter (fun p => f p = c)).card := by
  have h1 : U.card = ∑ _p ∈ U, 1 := by simp
  rw [h1]
  have h2 : ∀ p ∈ U, (1 : ℕ) = ∑ c ∈ L, if f p = c then 1 else 0 := by
    intro p hp
    have hmem : f p ∈ L := hf p hp
    rw [← Finset.add_sum_erase L _ hmem]
    simp only [↓reduceIte]
    have h0 : ∑ x ∈ L.erase (f p), (if f p = x then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : x ≠ f p := (Finset.mem_erase.mp hx).1
      have hne' : f p ≠ x := hne.symm
      simp only [hne', ↓reduceIte]
    omega
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.card_filter]

private lemma sum_sdiff_add_inter (s a b : Finset ℕ) (f : ℕ → ℕ) (hdisj : Disjoint a b) :
    (∑ x ∈ s \ (a ∪ b), f x) + (∑ x ∈ s ∩ a, f x) + (∑ x ∈ s ∩ b, f x) = ∑ x ∈ s, f x := by
  have h1 : Disjoint (s \ (a ∪ b)) (s ∩ (a ∪ b)) := Finset.disjoint_sdiff_inter s (a ∪ b)
  have h2 : s \ (a ∪ b) ∪ (s ∩ (a ∪ b)) = s := Finset.sdiff_union_inter s (a ∪ b)
  have h3 : s ∩ (a ∪ b) = (s ∩ a) ∪ (s ∩ b) := Finset.inter_union_distrib_left s a b
  have h4 : Disjoint (s ∩ a) (s ∩ b) :=
    Finset.disjoint_left.mpr fun x hxa hxb =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hxa).2 (Finset.mem_inter.mp hxb).2
  have hs1 := Finset.sum_union h1 (f := f)
  rw [h2, h3, Finset.sum_union h4] at hs1
  omega

private lemma card_sdiff_add_inter (s a b : Finset ℕ) (hdisj : Disjoint a b) :
    (s \ (a ∪ b)).card + (s ∩ a).card + (s ∩ b).card = s.card := by
  have h := sum_sdiff_add_inter s a b (fun _ => 1) hdisj
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h

private lemma filter_filter_swap {s : Finset ℕ} (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (s.filter P).filter Q = (s.filter Q).filter P := by
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Canonical smaller and larger prime factors of `Φ₃(p)` for `p ∈ S₂,₂`. -/
def sTwoTwoMin (p : ℕ) : ℕ :=
  (cyclotomicThreeNat p).minFac

def sTwoTwoMax (p : ℕ) : ℕ :=
  cyclotomicThreeNat p / sTwoTwoMin p

/-- Canonical linked prime and companion prime for `p ∈ S₂,₂` relative to `B = ℓ(S₂,₁)`. -/
def sTwoTwoLinked (B : Finset ℕ) (p : ℕ) : ℕ :=
  if sTwoTwoMax p ∈ B then sTwoTwoMin p else sTwoTwoMax p

def sTwoTwoOther (B : Finset ℕ) (p : ℕ) : ℕ :=
  if sTwoTwoMax p ∈ B then sTwoTwoMax p else sTwoTwoMin p

/-- Canonical smaller-or-equal and larger-or-equal prime factors of `Φ₃(p') / 3` for `p' ∈ S₃,₁`. -/
def sThreeOneSmall (p' : ℕ) : ℕ :=
  (cyclotomicThreeNat p' / 3).minFac

def sThreeOneLarge (p' : ℕ) : ℕ :=
  (cyclotomicThreeNat p' / 3) / sThreeOneSmall p'

theorem sTwoTwo_canonical_spec {p : ℕ} (hp_ge : 5 ≤ p) (hp_mod : p % 3 = 2)
    (hΩ : ArithmeticFunction.cardFactors (cyclotomicThreeNat p) = 2) :
    Nat.Prime (sTwoTwoMin p) ∧ Nat.Prime (sTwoTwoMax p) ∧
      sTwoTwoMin p < sTwoTwoMax p ∧
      (sTwoTwoMin p) % 3 = 1 ∧ (sTwoTwoMax p) % 3 = 1 ∧
      7 ≤ sTwoTwoMin p ∧ 7 ≤ sTwoTwoMax p ∧
      cyclotomicThreeNat p = sTwoTwoMin p * sTwoTwoMax p := by
  rcases sTwoTwo_factorization hp_ge hp_mod hΩ with
    ⟨q₁, q₂, hq₁, hq₂, hlt, hm₁, hm₂, h7₁, h7₂, hprod⟩
  have hne1 : cyclotomicThreeNat p ≠ 1 := by
    dsimp [cyclotomicThreeNat]; omega
  have hmf_prime : Nat.Prime (sTwoTwoMin p) := Nat.minFac_prime hne1
  have hmf_dvd : sTwoTwoMin p ∣ q₁ * q₂ := by
    rw [← hprod]; exact Nat.minFac_dvd _
  have hmf_le : sTwoTwoMin p ≤ q₁ :=
    Nat.minFac_le_of_dvd hq₁.two_le ⟨q₂, hprod⟩
  have hmf_eq : sTwoTwoMin p = q₁ := by
    rcases hmf_prime.dvd_mul.mp hmf_dvd with hd1 | hd2
    · exact ((hq₁.dvd_iff_eq hmf_prime.ne_one).mp hd1).symm
    · have heq2 := ((hq₂.dvd_iff_eq hmf_prime.ne_one).mp hd2).symm
      omega
  have hmax_eq : sTwoTwoMax p = q₂ := by
    dsimp [sTwoTwoMax]
    rw [hprod, hmf_eq]
    exact Nat.mul_div_right q₂ hq₁.pos
  rw [hmf_eq, hmax_eq]
  exact ⟨hq₁, hq₂, hlt, hm₁, hm₂, h7₁, h7₂, hprod⟩

theorem sThreeOne_canonical_spec {p' : ℕ} (hp_mod : p' % 3 = 1)
    (hΩ : ArithmeticFunction.cardFactors (cyclotomicThreeNat p') = 3) :
    Nat.Prime (sThreeOneSmall p') ∧ Nat.Prime (sThreeOneLarge p') ∧
      sThreeOneSmall p' ≤ sThreeOneLarge p' ∧
      (sThreeOneSmall p') % 3 = 1 ∧ (sThreeOneLarge p') % 3 = 1 ∧
      7 ≤ sThreeOneSmall p' ∧ 7 ≤ sThreeOneLarge p' ∧
      cyclotomicThreeNat p' = 3 * sThreeOneSmall p' * sThreeOneLarge p' := by
  rcases sThreeOne_factorization hp_mod hΩ with
    ⟨e, d, he, hd, hle, hme, hmd, h7e, h7d, hprod⟩
  have hm_eq : cyclotomicThreeNat p' / 3 = e * d := by
    have h1 : cyclotomicThreeNat p' = 3 * (e * d) := by rw [hprod, mul_assoc]
    rw [h1]
    exact Nat.mul_div_right (e * d) (by decide)
  have hm_ne1 : cyclotomicThreeNat p' / 3 ≠ 1 := by
    rw [hm_eq]; nlinarith
  have hmf_prime : Nat.Prime (sThreeOneSmall p') := Nat.minFac_prime hm_ne1
  have hmf_dvd : sThreeOneSmall p' ∣ e * d := by
    rw [← hm_eq]; exact Nat.minFac_dvd _
  have hmf_le : sThreeOneSmall p' ≤ e :=
    Nat.minFac_le_of_dvd he.two_le (by rw [hm_eq]; exact ⟨d, rfl⟩)
  have hmf_eq : sThreeOneSmall p' = e := by
    rcases hmf_prime.dvd_mul.mp hmf_dvd with hd1 | hd2
    · exact ((he.dvd_iff_eq hmf_prime.ne_one).mp hd1).symm
    · have heqd := ((hd.dvd_iff_eq hmf_prime.ne_one).mp hd2).symm
      omega
  have hlarge_eq : sThreeOneLarge p' = d := by
    dsimp [sThreeOneLarge]
    rw [hm_eq, hmf_eq]
    exact Nat.mul_div_right d he.pos
  rw [hmf_eq, hlarge_eq]
  exact ⟨he, hd, hle, hme, hmd, h7e, h7d, hprod⟩

private lemma sigma_one_sq_eq_cyclotomic {p : ℕ} (hp : Nat.Prime p) :
    ArithmeticFunction.sigma 1 (p ^ 2) = cyclotomicThreeNat p := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  dsimp [cyclotomicThreeNat]
  ring

private lemma prime_ge_five_of_odd_ne_three {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hne3 : p ≠ 3) : 5 ≤ p ∧ (p % 3 = 1 ∨ p % 3 = 2) := by
  have h2 := hp.two_le
  have hnot_dvd : ¬ (3 ∣ p) := by
    intro hd
    have heq := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hd
    exact hne3 heq
  rcases hodd with ⟨k, rfl⟩
  exact ⟨by omega, by omega⟩

private lemma omega_cyclotomic_ge_two_of_mod_one {p : ℕ} (hp_ge : 5 ≤ p) (hp_mod : p % 3 = 1) :
    2 ≤ ArithmeticFunction.cardFactors (cyclotomicThreeNat p) := by
  rcases cyclotomicThreeNat_three_val_of_mod_one hp_mod with ⟨_, hdecomp⟩
  have hk : 1 ≤ p / 3 := by omega
  let m : ℕ := 3 * (p / 3) ^ 2 + 3 * (p / 3) + 1
  have hm_gt1 : 1 < m := by dsimp [m]; nlinarith
  have hm_ne0 : m ≠ 0 := by omega
  have hΩ_pos : 0 < ArithmeticFunction.cardFactors m :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm_gt1
  have heq : cyclotomicThreeNat p = 3 * m := hdecomp
  rw [heq, ArithmeticFunction.cardFactors_mul (by decide) hm_ne0,
    ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3)]
  omega

private lemma omega_cyclotomic_ge_one {p : ℕ} (hp_ge : 5 ≤ p) :
    1 ≤ ArithmeticFunction.cardFactors (cyclotomicThreeNat p) := by
  have hgt1 : 1 < cyclotomicThreeNat p := by dsimp [cyclotomicThreeNat]; nlinarith
  have hpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hgt1
  omega

/-! ## Pure integer Farkas dual linear combinations -/

private lemma wadd {a b c d : ℕ} (w : ℕ) (h1 : a ≤ b) (h2 : c ≤ d) :
    w * a + c ≤ w * b + d :=
  Nat.add_le_add (Nat.mul_le_mul_left w h1) h2

private lemma cancel_slack {X Y lhs rhs : ℕ} (slack : ℕ) (hcomb : lhs ≤ rhs)
    (hid : X + rhs + slack = Y + lhs) : X ≤ Y := by
  have h1 : X + lhs ≤ X + rhs + slack :=
    le_trans (Nat.add_le_add_left hcomb X) (Nat.le_add_right _ slack)
  rw [hid] at h1
  exact Nat.le_of_add_le_add_right h1

private lemma farkas_not_dvd_three
    {Om om gA gTr eA er T S1T S10 S22 S32 S42 : ℕ}
    (hom : om = 1 + (S1T + S10 + S22 + S32 + S42) + T)
    (hOm : Om = (eA + er) + 2 * (S1T + S10 + S22 + S32 + S42) + (gA + gTr))
    (hc1 : 4 * S1T ≤ gA)
    (hc2 : 4 * T ≤ gTr + 4 * S1T)
    (hc5 : S10 ≤ 1)
    (hc6 : (S1T + S10) + 2 * S22 + 3 * S32 + 4 * S42 ≤ gA + gTr + eA + er)
    (hc7 : (S1T + S10) + S22 ≤ T + 1)
    (hc8 : S22 + S32 ≤ gTr + er) :
    (S10 ≤ eA → 1 ≤ er + S10 → 78 * om ≤ 29 * Om + 69) ∧
    (5 * S10 ≤ eA → 5 ≤ er + 5 * S10 → 78 * om + 21 ≤ 29 * Om) := by
  constructor
  · intro hc3 hc4
    have hcomb :=
      wadd 23 hc1 (wadd 21 hc2 (wadd 23 hc3 (wadd 21 hc4
        (wadd 6 hc5 (wadd 6 hc6 (wadd 6 hc7 (wadd 2 hc8 (le_refl 0))))))))
    exact cancel_slack (4 * S42) hcomb (by rw [hom, hOm]; ring)
  · intro hc3 hc4
    have hcomb :=
      wadd 23 hc1 (wadd 21 hc2 (wadd 23 hc3 (wadd 21 hc4
        (wadd 6 hc6 (wadd 6 hc7 (wadd 2 hc8 (le_refl 0)))))))
    exact cancel_slack (2 * S10 + 4 * S42) hcomb (by rw [hom, hOm]; ring)

private lemma farkas_dvd_three
    {Om om f3 gA gB gTr eA eB er T S1S S1T S10 S21S S21T S210
      S22W S22N S31W S31N S32out S32BBA S41 S42 : ℕ}
    (hom : om = 2 + ((S21S + S21T + S210 + S31W + S31N + S41) +
      (S1S + S1T + S10) + (S22W + S22N) + (S32out + S32BBA) + S42) + T)
    (hOm : Om = (eA + eB + er) + f3 +
      2 * ((S21S + S21T + S210 + S31W + S31N + S41) +
        (S1S + S1T + S10) + (S22W + S22N) + (S32out + S32BBA) + S42) +
      (gA + gB + gTr))
    (hd1 : 4 * S1T ≤ gA)
    (hd2 : 4 * S21T ≤ gB)
    (hd3 : 4 * T ≤ gTr + 4 * S1T + 4 * S21T)
    (hd6_0 : S10 + S210 ≤ 1)
    (hd7 : S21S + S21T + S210 + S31W + S31N + S41 ≤ f3)
    (hd8 : (S1S + S1T + S10) + 2 * (S22W + S22N) + 3 * (S32out + S32BBA) + 4 * S42 + S41 ≤
      (gA + gB + gTr) + (eA + eB + er) + (S21S + S21T + S210))
    (hd9 : (S1S + S1T + S10) + (S21S + S21T + S210) + (S22W + S22N) ≤
      T + (S21S + S21T + S210 + S31W + S31N + S41) + 1)
    (hd10 : 2 * (S1S + S1T + S10) + 2 * (S21S + S21T + S210) + 2 * S22W + S22N + S31W ≤
      2 * T + 2 * (S21S + S21T + S210 + S31W + S31N + S41) + 2)
    (hd11 : 2 * (S1S + S1T + S10) + 2 * (S21S + S21T + S210) + (S22W + S22N) + (S31W + S31N) ≤
      2 * T + 2 * (S21S + S21T + S210 + S31W + S31N + S41) + 2)
    (hd_out : S22W + 2 * S22N + S31W + 2 * S31N + S32out + 4 * S1S + 4 * S21S ≤
      4 * (S21S + S21T + S210 + S31W + S31N + S41) + gTr + er)
    (hd_B : 2 * S32BBA + S21T + S210 ≤ 4 * S21S + gB + eB) :
    (S10 ≤ eA → S210 ≤ eB → 1 ≤ er + S10 + S210 → 51 * om ≤ 19 * Om + 96) ∧
    (5 * S10 ≤ eA → 5 * S210 ≤ eB → 5 ≤ er + 5 * S10 + 5 * S210 → 51 * om ≤ 19 * Om + 37) := by
  have hbase :=
    wadd 30 hd1 (wadd 29 hd2 (wadd 28 hd3 (wadd 38 hd7 (wadd 8 hd8
      (wadd 2 hd9 (wadd 2 hd10 (wadd 2 hd11 (wadd 2 hd_out (wadd 1 hd_B (le_refl 0))))))))))
  constructor
  · intro hd4 hd5 hd6
    have hcomb := wadd 30 hd4 (wadd 29 hd5 (wadd 28 hd6 (wadd 6 hd6_0 hbase)))
    have h2 : 2 * (51 * om) ≤ 2 * (19 * Om + 96) :=
      cancel_slack (4 * S210 + S21T + 2 * S41 + 6 * S42) hcomb (by rw [hom, hOm]; ring)
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
  · intro hd4 hd5 hd6
    have hcomb := wadd 30 hd4 (wadd 29 hd5 (wadd 28 hd6 hbase))
    have h2 : 2 * (51 * om) ≤ 2 * (19 * Om + 37) :=
      cancel_slack (2 * S10 + 2 * S210 + S21T + 2 * S41 + 6 * S42) hcomb (by rw [hom, hOm]; ring)
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)

/-! ## Opaque prime-partition sets for an odd perfect number `(N, p₀)` -/

private def opnS (N p₀ : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p => p ≠ p₀ ∧ p ≠ 3 ∧ N.factorization p = 2)

private def opnT (N p₀ : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p => p ≠ p₀ ∧ p ≠ 3 ∧ 4 ≤ N.factorization p)

private def opnSOneModThree (N p₀ : ℕ) : Finset ℕ :=
  (opnS N p₀).filter (fun p => p % 3 = 1)

private def opnSTwoModThree (N p₀ : ℕ) : Finset ℕ :=
  (opnS N p₀).filter (fun p => p % 3 = 2)

private def opnSTwoOne (N p₀ : ℕ) : Finset ℕ :=
  (opnSOneModThree N p₀).filter (fun p => Ω (cyclotomicThreeNat p) = 2)

private def opnSThreeOne (N p₀ : ℕ) : Finset ℕ :=
  (opnSOneModThree N p₀).filter (fun p => Ω (cyclotomicThreeNat p) = 3)

private def opnSFourOne (N p₀ : ℕ) : Finset ℕ :=
  (opnSOneModThree N p₀).filter (fun p => 4 ≤ Ω (cyclotomicThreeNat p))

private def opnSOne (N p₀ : ℕ) : Finset ℕ :=
  (opnSTwoModThree N p₀).filter (fun p => Ω (cyclotomicThreeNat p) = 1)

private def opnSTwoTwo (N p₀ : ℕ) : Finset ℕ :=
  (opnSTwoModThree N p₀).filter (fun p => Ω (cyclotomicThreeNat p) = 2)

private def opnSThreeTwo (N p₀ : ℕ) : Finset ℕ :=
  (opnSTwoModThree N p₀).filter (fun p => Ω (cyclotomicThreeNat p) = 3)

private def opnSFourTwo (N p₀ : ℕ) : Finset ℕ :=
  (opnSTwoModThree N p₀).filter (fun p => 4 ≤ Ω (cyclotomicThreeNat p))

private def opnL (N p₀ : ℕ) : Finset ℕ :=
  insert p₀ (opnT N p₀) ∪ opnSOneModThree N p₀

private def opnA (N p₀ : ℕ) : Finset ℕ :=
  (opnSOne N p₀).image cyclotomicThreeNat

private def opnB (N p₀ : ℕ) : Finset ℕ :=
  (opnSTwoOne N p₀).image (fun p => cyclotomicThreeNat p / 3)

private def opnWOne (N p₀ : ℕ) : Finset ℕ :=
  opnA N p₀ ∪ opnB N p₀

private def opnSTwoTwoW (N p₀ : ℕ) : Finset ℕ :=
  (opnSTwoTwo N p₀).filter (fun p => sTwoTwoOther (opnB N p₀) p ∈ opnWOne N p₀)

private def opnSTwoTwoN (N p₀ : ℕ) : Finset ℕ :=
  (opnSTwoTwo N p₀).filter (fun p => sTwoTwoOther (opnB N p₀) p ∉ opnWOne N p₀)

private def opnSThreeOneW (N p₀ : ℕ) : Finset ℕ :=
  (opnSThreeOne N p₀).filter (fun p' => sThreeOneSmall p' ∈ opnWOne N p₀)

private def opnSThreeOneN (N p₀ : ℕ) : Finset ℕ :=
  (opnSThreeOne N p₀).filter (fun p' => sThreeOneSmall p' ∉ opnWOne N p₀)

private def opnVOut (N p₀ p : ℕ) : ℕ :=
  ∑ q ∈ opnL N p₀ \ opnWOne N p₀, (cyclotomicThreeNat p).factorization q

private def opnSThreeTwoOut (N p₀ : ℕ) : Finset ℕ :=
  (opnSThreeTwo N p₀).filter (fun p => 1 ≤ opnVOut N p₀ p)

private def opnSThreeTwoBBA (N p₀ : ℕ) : Finset ℕ :=
  (opnSThreeTwo N p₀).filter (fun p => ¬ (1 ≤ opnVOut N p₀ p))

private lemma opnS_props {N p₀ p : ℕ} (hN : IsOddPerfect N) (hp : p ∈ opnS N p₀) :
    Nat.Prime p ∧ Odd p ∧ 5 ≤ p ∧ (p % 3 = 1 ∨ p % 3 = 2) ∧ N.factorization p = 2 := by
  rcases Finset.mem_filter.mp hp with ⟨hpm, _, hne3, hv2⟩
  rcases odd_prime_of_mem_primeFactors hN.1 hpm with ⟨hpp, hpo, _⟩
  rcases prime_ge_five_of_odd_ne_three hpp hpo hne3 with ⟨h5, hmod⟩
  exact ⟨hpp, hpo, h5, hmod, hv2⟩

private lemma opn_reserve_le {N p₀ : ℕ} (hN : IsOddPerfect N)
    {U Q : Finset ℕ} (hUS : U ⊆ opnS N p₀) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ q ≠ 2) :
    ∑ p ∈ U, ∑ q ∈ Q, (cyclotomicThreeNat p).factorization q ≤
      ∑ q ∈ Q, N.factorization q := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq => ?_
  rcases hQ q hq with ⟨hqp, hq2⟩
  rw [oddPerfect_factorization_eq_sum hN hqp hq2]
  have hrew : ∑ p ∈ U, (cyclotomicThreeNat p).factorization q =
      ∑ p ∈ U, (ArithmeticFunction.sigma 1 (p ^ (N.factorization p))).factorization q := by
    refine Finset.sum_congr rfl fun p hpU => ?_
    rcases opnS_props hN (hUS hpU) with ⟨hpp, _, _, _, hv2⟩
    rw [hv2, sigma_one_sq_eq_cyclotomic hpp]
  rw [hrew]
  exact Finset.sum_le_sum_of_subset (Finset.Subset.trans hUS (Finset.filter_subset _ _))

private lemma opn_disjoint_and_cards {N p₀ : ℕ} (hN : IsOddPerfect N) :
    Disjoint (opnS N p₀) (opnT N p₀) ∧
    p₀ ∉ opnS N p₀ ∧ p₀ ∉ opnT N p₀ ∧
    3 ∉ opnS N p₀ ∧ 3 ∉ opnT N p₀ ∧
    Disjoint (insert p₀ (opnT N p₀)) (opnSOneModThree N p₀) ∧
    (opnL N p₀).card = 1 + (opnT N p₀).card + (opnSOneModThree N p₀).card ∧
    Disjoint (opnSOneModThree N p₀) (opnSTwoModThree N p₀) ∧
    opnSOneModThree N p₀ ∪ opnSTwoModThree N p₀ = opnS N p₀ ∧
    (opnSOneModThree N p₀).card =
      (opnSTwoOne N p₀).card + (opnSThreeOne N p₀).card + (opnSFourOne N p₀).card ∧
    (opnSTwoModThree N p₀).card =
      (opnSOne N p₀).card + (opnSTwoTwo N p₀).card + (opnSThreeTwo N p₀).card +
        (opnSFourTwo N p₀).card := by
  have hST : Disjoint (opnS N p₀) (opnT N p₀) := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2.2.2; have b := (Finset.mem_filter.mp h2).2.2.2; omega
  have hp0S : p₀ ∉ opnS N p₀ := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hp0T : p₀ ∉ opnT N p₀ := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have h3S : 3 ∉ opnS N p₀ := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
  have h3T : 3 ∉ opnT N p₀ := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
  have hdL : Disjoint (insert p₀ (opnT N p₀)) (opnSOneModThree N p₀) :=
    Finset.disjoint_left.mpr fun q h1 h2 => by
      have hqS : q ∈ opnS N p₀ := (Finset.mem_filter.mp h2).1
      rcases Finset.mem_insert.mp h1 with rfl | hqT
      · exact hp0S hqS
      · exact Finset.disjoint_left.mp hST hqS hqT
  have hLc : (opnL N p₀).card = 1 + (opnT N p₀).card + (opnSOneModThree N p₀).card := by
    dsimp [opnL]
    rw [Finset.card_union_of_disjoint hdL, Finset.card_insert_of_notMem hp0T]
    omega
  have hd12 : Disjoint (opnSOneModThree N p₀) (opnSTwoModThree N p₀) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hu12 : opnSOneModThree N p₀ ∪ opnSTwoModThree N p₀ = opnS N p₀ := by
    ext p; constructor
    · intro hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    · intro hp
      rcases (opnS_props hN hp).2.2.2.1 with hm1 | hm2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hm1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hm2⟩)
  have hc1 : (opnSOneModThree N p₀).card =
      (opnSTwoOne N p₀).card + (opnSThreeOne N p₀).card + (opnSFourOne N p₀).card := by
    have d1 : Disjoint (opnSTwoOne N p₀) (opnSThreeOne N p₀) :=
      Finset.disjoint_left.mpr fun p h2 h3 => by
        have a := (Finset.mem_filter.mp h2).2; have b := (Finset.mem_filter.mp h3).2; omega
    have d2 : Disjoint (opnSTwoOne N p₀ ∪ opnSThreeOne N p₀) (opnSFourOne N p₀) :=
      Finset.disjoint_left.mpr fun p h23 h4 => by
        have c := (Finset.mem_filter.mp h4).2
        rcases Finset.mem_union.mp h23 with h2 | h3
        · have a := (Finset.mem_filter.mp h2).2; omega
        · have b := (Finset.mem_filter.mp h3).2; omega
    have hu : (opnSTwoOne N p₀ ∪ opnSThreeOne N p₀) ∪ opnSFourOne N p₀ = opnSOneModThree N p₀ := by
      ext p; constructor
      · intro hp
        rcases Finset.mem_union.mp hp with h23 | h4
        · rcases Finset.mem_union.mp h23 with h2 | h3
          · exact (Finset.mem_filter.mp h2).1
          · exact (Finset.mem_filter.mp h3).1
        · exact (Finset.mem_filter.mp h4).1
      · intro hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hm1⟩
        have hge2 := omega_cyclotomic_ge_two_of_mod_one (opnS_props hN hpS).2.2.1 hm1
        by_cases h2 : Ω (cyclotomicThreeNat p) = 2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
        · by_cases h3 : Ω (cyclotomicThreeNat p) = 3
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h3⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    rw [← hu, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
  have hc2 : (opnSTwoModThree N p₀).card =
      (opnSOne N p₀).card + (opnSTwoTwo N p₀).card + (opnSThreeTwo N p₀).card +
        (opnSFourTwo N p₀).card := by
    have d1 : Disjoint (opnSOne N p₀) (opnSTwoTwo N p₀) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have d2 : Disjoint (opnSOne N p₀ ∪ opnSTwoTwo N p₀) (opnSThreeTwo N p₀) :=
      Finset.disjoint_left.mpr fun p h12 h3 => by
        have c := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have a := (Finset.mem_filter.mp h1).2; omega
        · have b := (Finset.mem_filter.mp h2).2; omega
    have d3 : Disjoint ((opnSOne N p₀ ∪ opnSTwoTwo N p₀) ∪ opnSThreeTwo N p₀) (opnSFourTwo N p₀) :=
      Finset.disjoint_left.mpr fun p h123 h4 => by
        have d := (Finset.mem_filter.mp h4).2
        rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have a := (Finset.mem_filter.mp h1).2; omega
          · have b := (Finset.mem_filter.mp h2).2; omega
        · have c := (Finset.mem_filter.mp h3).2; omega
    have hu : ((opnSOne N p₀ ∪ opnSTwoTwo N p₀) ∪ opnSThreeTwo N p₀) ∪ opnSFourTwo N p₀ =
        opnSTwoModThree N p₀ := by
      ext p; constructor
      · intro hp
        rcases Finset.mem_union.mp hp with h123 | h4
        · rcases Finset.mem_union.mp h123 with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact (Finset.mem_filter.mp h1).1
            · exact (Finset.mem_filter.mp h2).1
          · exact (Finset.mem_filter.mp h3).1
        · exact (Finset.mem_filter.mp h4).1
      · intro hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, _⟩
        have hge1 := omega_cyclotomic_ge_one (opnS_props hN hpS).2.2.1
        by_cases h1 : Ω (cyclotomicThreeNat p) = 1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)))
        · by_cases h2 : Ω (cyclotomicThreeNat p) = 2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)))
          · by_cases h3 : Ω (cyclotomicThreeNat p) = 3
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hp, h3⟩))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    rw [← hu, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d1]
  exact ⟨hST, hp0S, hp0T, h3S, h3T, hdL, hLc, hd12, hu12, hc1, hc2⟩

private lemma opnL_prime_props {N p₀ : ℕ} (hN : IsOddPerfect N)
    (hp₀_mem : p₀ ∈ N.primeFactors) (hp₀_ne3 : p₀ ≠ 3)
    (hother : ∀ p ∈ N.primeFactors, p ≠ p₀ → Even (N.factorization p) ∧ 2 ≤ N.factorization p) :
    (∀ q ∈ opnL N p₀, Nat.Prime q ∧ q ≠ 2) ∧
    3 ∉ opnL N p₀ ∧
    (∀ p ∈ opnS N p₀, ∀ q : ℕ, Nat.Prime q → q ≠ 3 → q ∣ cyclotomicThreeNat p →
      q ∈ opnL N p₀ ∧ q % 3 = 1) ∧
    (∀ p ∈ opnS N p₀,
      Ω (cyclotomicThreeNat p) =
        (cyclotomicThreeNat p).factorization 3 +
          ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q) := by
  rcases opn_disjoint_and_cards (p₀ := p₀) hN with ⟨_, _, _, h3S, h3T, _, _, _, _, _, _⟩
  have hL_sub : opnL N p₀ ⊆ N.primeFactors := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | hT
      · exact hp₀_mem
      · exact (Finset.mem_filter.mp hT).1
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
  have hL_odd : ∀ q ∈ opnL N p₀, Nat.Prime q ∧ q ≠ 2 := by
    intro q hq
    rcases odd_prime_of_mem_primeFactors hN.1 (hL_sub hq) with ⟨hqp, _, hq3⟩
    exact ⟨hqp, by omega⟩
  have h3_not_L : 3 ∉ opnL N p₀ := by
    intro h3L
    rcases Finset.mem_union.mp h3L with h1 | h2
    · rcases Finset.mem_insert.mp h1 with h30 | hT
      · exact hp₀_ne3 h30.symm
      · exact h3T hT
    · exact h3S (Finset.mem_filter.mp h2).1
  have hdvd_L : ∀ p ∈ opnS N p₀, ∀ q : ℕ, Nat.Prime q → q ≠ 3 → q ∣ cyclotomicThreeNat p →
      q ∈ opnL N p₀ ∧ q % 3 = 1 := by
    intro p hpS q hqp hqne3 hdvd
    have hq_mod : q % 3 = 1 := by
      rcases prime_dvd_cyclotomicThreeNat_mod_three hqp hdvd with h3 | h1
      · exact False.elim (hqne3 h3)
      · exact h1
    have hq_ne2 : q ≠ 2 := by omega
    rcases opnS_props hN hpS with ⟨hpp, _, _, _, hv2⟩
    have hv_pos : 1 ≤ (ArithmeticFunction.sigma 1 (p ^ (N.factorization p))).factorization q := by
      rw [hv2, sigma_one_sq_eq_cyclotomic hpp]
      rcases hdvd with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro h0; subst h0
        have hpos := cyclotomicThreeNat_pos p
        simp [hc] at hpos
      rw [hc, Nat.factorization_mul hqp.ne_zero hc0, Finsupp.add_apply, hqp.factorization_self]
      omega
    have hNv_pos : 1 ≤ N.factorization q := by
      rw [oddPerfect_factorization_eq_sum hN hqp hq_ne2]
      have hle := Finset.single_le_sum
        (f := fun r => (ArithmeticFunction.sigma 1 (r ^ (N.factorization r))).factorization q)
        (fun _ _ => Nat.zero_le _) ((Finset.mem_filter.mp hpS).1)
      exact le_trans hv_pos hle
    have hq_mem : q ∈ N.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    by_cases hqp₀ : q = p₀
    · subst hqp₀
      exact ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), hq_mod⟩
    · rcases hother q hq_mem hqp₀ with ⟨hq_ev, _⟩
      by_cases hq2' : N.factorization q = 2
      · have hqS : q ∈ opnS N p₀ := Finset.mem_filter.mpr ⟨hq_mem, hqp₀, hqne3, hq2'⟩
        exact ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, hq_mod⟩), hq_mod⟩
      · rcases hq_ev with ⟨kq, hkq⟩
        have hqT : q ∈ opnT N p₀ := Finset.mem_filter.mpr ⟨hq_mem, hqp₀, hqne3, by omega⟩
        exact ⟨Finset.mem_union_left _ (Finset.mem_insert_of_mem hqT), hq_mod⟩
  refine ⟨hL_odd, h3_not_L, hdvd_L, ?_⟩
  intro p hpS
  let m := cyclotomicThreeNat p
  rw [cardFactors_eq_sum_primeFactors m]
  have hsub : m.primeFactors \ {3} ⊆ opnL N p₀ := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqm, hqne⟩
    exact (hdvd_L p hpS q (Nat.prime_of_mem_primeFactors hqm)
      (fun h => hqne (Finset.mem_singleton.mpr h)) (Nat.dvd_of_mem_primeFactors hqm)).1
  have hsum_L : ∑ q ∈ opnL N p₀, m.factorization q =
      ∑ q ∈ m.primeFactors \ {3}, m.factorization q := by
    symm
    refine Finset.sum_subset hsub fun q hqL hnot => ?_
    by_cases hq3 : q = 3
    · subst hq3; exact False.elim (h3_not_L hqL)
    · by_contra hne0
      have hqm : q ∈ m.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne0
      exact hnot (Finset.mem_sdiff.mpr ⟨hqm, fun h => hq3 (Finset.mem_singleton.mp h)⟩)
  rw [hsum_L]
  by_cases h3m : 3 ∈ m.primeFactors
  · rw [Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ h3m]
  · have hv3 : m.factorization 3 = 0 := by
      by_contra hne0
      exact h3m (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne0)
    have hsdiff : m.primeFactors \ {3} = m.primeFactors :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr h3m)
    change ∑ q ∈ m.primeFactors, m.factorization q = m.factorization 3 + _
    rw [hv3, hsdiff, zero_add]

private lemma opnSTwoOne_spec {N p₀ p : ℕ} (hN : IsOddPerfect N) (hp : p ∈ opnSTwoOne N p₀) :
    p ∈ opnS N p₀ ∧ 7 ≤ p ∧ Odd p ∧ p % 3 = 1 ∧
      Nat.Prime (cyclotomicThreeNat p / 3) ∧
      cyclotomicThreeNat p = 3 * (cyclotomicThreeNat p / 3) ∧
      7 ≤ cyclotomicThreeNat p / 3 ∧
      IsScaledLinkForm (cyclotomicThreeNat p / 3) := by
  rcases Finset.mem_filter.mp hp with ⟨hp1, hΩ2⟩
  rcases Finset.mem_filter.mp hp1 with ⟨hpS, hm1⟩
  rcases opnS_props hN hpS with ⟨_, hpo, h5, _, _⟩
  have h7p : 7 ≤ p := seven_le_of_odd_ge_five_mod_one h5 hpo hm1
  have hspec := sTwoOne_factorization h5 hm1 hΩ2
  dsimp only at hspec
  rcases hspec with ⟨hpr, hdec, _, h7q, hform⟩
  let k : ℕ := p / 3
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hk_ev : Even k := by
    rcases hpo with ⟨m, hm⟩
    rw [Nat.even_iff]; dsimp [k]; omega
  refine ⟨hpS, h7p, hpo, hm1, hpr, hdec, h7q, ⟨k, hk2, hk_ev, ?_, hform⟩⟩
  rwa [← hform]

private lemma opnAB_props {N p₀ : ℕ} (hN : IsOddPerfect N)
    (hp₀_mem : p₀ ∈ N.primeFactors) (hp₀_ne3 : p₀ ≠ 3)
    (hother : ∀ p ∈ N.primeFactors, p ≠ p₀ → Even (N.factorization p) ∧ 2 ≤ N.factorization p) :
    (opnA N p₀).card = (opnSOne N p₀).card ∧
    Set.InjOn (fun p => cyclotomicThreeNat p / 3) (opnSTwoOne N p₀ : Set ℕ) ∧
    (opnB N p₀).card = (opnSTwoOne N p₀).card ∧
    opnA N p₀ ⊆ opnL N p₀ ∧ opnB N p₀ ⊆ opnL N p₀ ∧
    (∀ q ∈ opnA N p₀, IsDirectLinkForm q) ∧
    (∀ q ∈ opnB N p₀, IsScaledLinkForm q) ∧
    Disjoint (opnA N p₀) (opnB N p₀) := by
  rcases opnL_prime_props hN hp₀_mem hp₀_ne3 hother with ⟨_, _, hdvd_L, _⟩
  have hAc : (opnA N p₀).card = (opnSOne N p₀).card :=
    Finset.card_image_of_injective _ fun _ _ h => cyclotomicThreeNat_inj h
  have hBinj : Set.InjOn (fun p => cyclotomicThreeNat p / 3) (opnSTwoOne N p₀ : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hd₁ := (opnSTwoOne_spec hN hp₁).2.2.2.2.2.1
    have hd₂ := (opnSTwoOne_spec hN hp₂).2.2.2.2.2.1
    dsimp only at heq
    exact cyclotomicThreeNat_inj (by omega)
  have hBc : (opnB N p₀).card = (opnSTwoOne N p₀).card := Finset.card_image_of_injOn hBinj
  have hAL : opnA N p₀ ⊆ opnL N p₀ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp1, rfl⟩
    have hp2 := (Finset.mem_filter.mp hp1).1
    have hpS := (Finset.mem_filter.mp hp2).1
    rcases sOne_factorization (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2 with
      ⟨hpr, _, h7⟩
    exact (hdvd_L p hpS _ hpr (by omega) (dvd_refl _)).1
  have hBL : opnB N p₀ ⊆ opnL N p₀ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp21, rfl⟩
    rcases opnSTwoOne_spec hN hp21 with ⟨hpS, _, _, _, hpr, hdec, h7, _⟩
    exact (hdvd_L p hpS _ hpr (by omega) ⟨3, by linarith [hdec]⟩).1
  have hAf : ∀ q ∈ opnA N p₀, IsDirectLinkForm q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp1, rfl⟩
    have hp2 := (Finset.mem_filter.mp hp1).1
    have hpS := (Finset.mem_filter.mp hp2).1
    rcases opnS_props hN hpS with ⟨hpp, hpo, h5, _, _⟩
    rcases sOne_factorization (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2 with
      ⟨hpr, _, _⟩
    exact ⟨p, h5, hpo, hpp, hpr, rfl⟩
  have hBf : ∀ q ∈ opnB N p₀, IsScaledLinkForm q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp21, rfl⟩
    exact (opnSTwoOne_spec hN hp21).2.2.2.2.2.2.2
  have hAB : Disjoint (opnA N p₀) (opnB N p₀) := by
    refine Finset.disjoint_left.mpr fun q hqA hqB => ?_
    rcases hAf q hqA with ⟨a, ha5, _, _, hpa, hqa⟩
    rcases Finset.mem_image.mp hqB with ⟨b, hb21, hqb⟩
    have hb_dec := (opnSTwoOne_spec hN hb21).2.2.2.2.2.1
    rw [hqb] at hb_dec
    exact disjoint_direct_and_scaled (by omega) hpa hqa hb_dec
  exact ⟨hAc, hBinj, hBc, hAL, hBL, hAf, hBf, hAB⟩

private lemma opn_fiber_linking_bounds {N p₀ : ℕ} (hN : IsOddPerfect N)
    (hp₀_mem : p₀ ∈ N.primeFactors) (hp₀_ne3 : p₀ ≠ 3)
    (hother : ∀ p ∈ N.primeFactors, p ≠ p₀ → Even (N.factorization p) ∧ 2 ≤ N.factorization p) :
    (opnSTwoTwoW N p₀).card + (opnSTwoTwoN N p₀).card = (opnSTwoTwo N p₀).card ∧
    (opnSThreeOneW N p₀).card + (opnSThreeOneN N p₀).card = (opnSThreeOne N p₀).card ∧
    (∀ p ∈ opnSTwoTwo N p₀,
      sTwoTwoLinked (opnB N p₀) p ∈ opnL N p₀ ∧
      sTwoTwoLinked (opnB N p₀) p ∉ opnWOne N p₀ ∧
      Nat.Prime (sTwoTwoLinked (opnB N p₀) p) ∧ Nat.Prime (sTwoTwoOther (opnB N p₀) p) ∧
      sTwoTwoLinked (opnB N p₀) p ≠ sTwoTwoOther (opnB N p₀) p ∧
      sTwoTwoOther (opnB N p₀) p ∈ opnL N p₀ ∧
      cyclotomicThreeNat p = sTwoTwoLinked (opnB N p₀) p * sTwoTwoOther (opnB N p₀) p) ∧
    (∀ p' ∈ opnSThreeOne N p₀,
      sThreeOneLarge p' ∈ opnL N p₀ ∧ sThreeOneLarge p' ∉ opnWOne N p₀ ∧
      sThreeOneSmall p' ∈ opnL N p₀ ∧
      Nat.Prime (sThreeOneSmall p') ∧ Nat.Prime (sThreeOneLarge p') ∧
      sThreeOneSmall p' ≤ sThreeOneLarge p' ∧
      cyclotomicThreeNat p' = 3 * sThreeOneSmall p' * sThreeOneLarge p') ∧
    (opnSOne N p₀).card + (opnSTwoOne N p₀).card + (opnSTwoTwo N p₀).card ≤
      (opnT N p₀).card + (opnSOneModThree N p₀).card + 1 ∧
    2 * (opnSOne N p₀).card + 2 * (opnSTwoOne N p₀).card +
        2 * (opnSTwoTwoW N p₀).card + (opnSTwoTwoN N p₀).card + (opnSThreeOneW N p₀).card ≤
      2 * (opnT N p₀).card + 2 * (opnSOneModThree N p₀).card + 2 ∧
    2 * (opnSOne N p₀).card + 2 * (opnSTwoOne N p₀).card + (opnSTwoTwo N p₀).card +
        (opnSThreeOne N p₀).card ≤
      2 * (opnT N p₀).card + 2 * (opnSOneModThree N p₀).card + 2 := by
  dsimp only [opnSTwoTwoW, opnSTwoTwoN, opnSThreeOneW, opnSThreeOneN]
  rcases opn_disjoint_and_cards (p₀ := p₀) hN with ⟨_, _, _, _, _, _, hLc, _, _, _, _⟩
  rcases opnL_prime_props hN hp₀_mem hp₀_ne3 hother with ⟨_, _, hdvd_L, _⟩
  rcases opnAB_props hN hp₀_mem hp₀_ne3 hother with ⟨_, hBinj, _, hAL, hBL, hAf, hBf, hAB⟩
  let A := opnA N p₀
  let B := opnB N p₀
  let W1 := opnWOne N p₀
  let L := opnL N p₀
  let S22 := opnSTwoTwo N p₀
  let S31 := opnSThreeOne N p₀
  let S22W := S22.filter (fun p => sTwoTwoOther B p ∈ W1)
  let S22N := S22.filter (fun p => sTwoTwoOther B p ∉ W1)
  let S31W := S31.filter (fun p' => sThreeOneSmall p' ∈ W1)
  let S31N := S31.filter (fun p' => sThreeOneSmall p' ∉ W1)
  have h22_part : S22W.card + S22N.card = S22.card := Finset.card_filter_add_card_filter_not _
  have h31_part : S31W.card + S31N.card = S31.card := Finset.card_filter_add_card_filter_not _
  have h22_props : ∀ p ∈ S22,
      sTwoTwoLinked B p ∈ L ∧ sTwoTwoLinked B p ∉ W1 ∧
      Nat.Prime (sTwoTwoLinked B p) ∧ Nat.Prime (sTwoTwoOther B p) ∧
      sTwoTwoLinked B p ≠ sTwoTwoOther B p ∧ sTwoTwoOther B p ∈ L ∧
      cyclotomicThreeNat p = sTwoTwoLinked B p * sTwoTwoOther B p := by
    intro p hp22
    rcases Finset.mem_filter.mp hp22 with ⟨hp2, hΩ2⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hpS, hm2⟩
    rcases opnS_props hN hpS with ⟨hpp, hpo, h5, _, _⟩
    rcases sTwoTwo_canonical_spec h5 hm2 hΩ2 with ⟨hq1p, hq2p, hlt, _, _, h71, h72, hprod⟩
    have hq1L : sTwoTwoMin p ∈ L := (hdvd_L p hpS _ hq1p (by omega) ⟨sTwoTwoMax p, hprod⟩).1
    have hq2L : sTwoTwoMax p ∈ L :=
      (hdvd_L p hpS _ hq2p (by omega) ⟨sTwoTwoMin p, by rw [hprod, mul_comm]⟩).1
    by_cases hmaxB : sTwoTwoMax p ∈ B
    · have hlink : sTwoTwoLinked B p = sTwoTwoMin p := by dsimp [sTwoTwoLinked]; simp [hmaxB]
      have hoth : sTwoTwoOther B p = sTwoTwoMax p := by dsimp [sTwoTwoOther]; simp [hmaxB]
      rcases Finset.mem_image.mp hmaxB with ⟨a, ha21, ha_div⟩
      rcases opnSTwoOne_spec hN ha21 with ⟨_, ha7, hao, ham1, _, ha_dec, _, _⟩
      rw [ha_div] at ha_dec
      rcases sTwoTwo_exceptional_identity hm2 ham1 ha7 hpo hao hq2p h72
        (odd_of_prime_ge_three hq2p (by omega)) hlt hprod ha_dec with ⟨_, hexc⟩
      have hnotW : sTwoTwoMin p ∉ W1 := by
        intro hw
        rcases Finset.mem_union.mp hw with hA | hB
        · rcases hAf _ hA with ⟨b, hb5, _, _, hpb, hqb⟩
          exact sTwoTwo_exceptional_disjoint_direct (by omega) hpb hexc hqb
        · rcases Finset.mem_image.mp hB with ⟨b, hb21, hqb⟩
          rcases opnSTwoOne_spec hN hb21 with ⟨_, _, hbo, _, _, hb_dec, _, _⟩
          rw [hqb] at hb_dec
          exact sTwoTwo_exceptional_disjoint_scaled ha7 hao hbo hexc hb_dec
      rw [hlink, hoth]
      exact ⟨hq1L, hnotW, hq1p, hq2p, ne_of_lt hlt, hq2L, hprod⟩
    · have hlink : sTwoTwoLinked B p = sTwoTwoMax p := by dsimp [sTwoTwoLinked]; simp [hmaxB]
      have hoth : sTwoTwoOther B p = sTwoTwoMin p := by dsimp [sTwoTwoOther]; simp [hmaxB]
      have hnotA : sTwoTwoMax p ∉ A := by
        intro hA
        rcases hAf _ hA with ⟨a, _, hao, _, _, hqa⟩
        exact sTwoTwo_max_not_direct hpp hpo hao (by omega) hq2p hlt hprod hqa
      have hnotW : sTwoTwoMax p ∉ W1 := fun hw => (Finset.mem_union.mp hw).elim hnotA hmaxB
      rw [hlink, hoth]
      exact ⟨hq2L, hnotW, hq2p, hq1p, ne_of_gt hlt, hq1L, by rw [hprod, mul_comm]⟩
  have h22_inj : ∀ p₁ ∈ S22, ∀ p₂ ∈ S22,
      sTwoTwoLinked B p₁ = sTwoTwoLinked B p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁2, hΩ₁⟩
    rcases Finset.mem_filter.mp hp₁2 with ⟨hp₁S, hm₁⟩
    rcases opnS_props hN hp₁S with ⟨_, hpo₁, h5₁, _, _⟩
    rcases sTwoTwo_canonical_spec h5₁ hm₁ hΩ₁ with
      ⟨hq1p₁, hq2p₁, hlt₁, _, hqm2₁, h71₁, h72₁, hprod₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂2, hΩ₂⟩
    rcases Finset.mem_filter.mp hp₂2 with ⟨hp₂S, hm₂⟩
    rcases opnS_props hN hp₂S with ⟨_, hpo₂, h5₂, _, _⟩
    rcases sTwoTwo_canonical_spec h5₂ hm₂ hΩ₂ with
      ⟨hq1p₂, hq2p₂, hlt₂, _, hqm2₂, h71₂, h72₂, hprod₂⟩
    by_cases hB₁ : sTwoTwoMax p₁ ∈ B <;> by_cases hB₂ : sTwoTwoMax p₂ ∈ B
    · have hl₁ : sTwoTwoLinked B p₁ = sTwoTwoMin p₁ := by dsimp [sTwoTwoLinked]; simp [hB₁]
      have hl₂ : sTwoTwoLinked B p₂ = sTwoTwoMin p₂ := by dsimp [sTwoTwoLinked]; simp [hB₂]
      rw [hl₁, hl₂] at heq
      rcases Finset.mem_image.mp hB₁ with ⟨a₁, ha₁21, ha₁d⟩
      rcases Finset.mem_image.mp hB₂ with ⟨a₂, ha₂21, ha₂d⟩
      rcases opnSTwoOne_spec hN ha₁21 with ⟨_, ha7₁, hao₁, ham₁, _, hadec₁, _, _⟩
      rcases opnSTwoOne_spec hN ha₂21 with ⟨_, ha7₂, hao₂, ham₂, _, hadec₂, _, _⟩
      rw [ha₁d] at hadec₁; rw [ha₂d] at hadec₂
      rcases sTwoTwo_exceptional_identity hm₁ ham₁ ha7₁ hpo₁ hao₁ hq2p₁ h72₁
        (odd_of_prime_ge_three hq2p₁ (by omega)) hlt₁ hprod₁ hadec₁ with ⟨hpa₁, hexc₁⟩
      rcases sTwoTwo_exceptional_identity hm₂ ham₂ ha7₂ hpo₂ hao₂ hq2p₂ h72₂
        (odd_of_prime_ge_three hq2p₂ (by omega)) hlt₂ hprod₂ hadec₂ with ⟨hpa₂, hexc₂⟩
      rw [← heq] at hexc₂
      exact sTwoTwo_exceptional_inj ha7₁ ha7₂ hpa₁ hpa₂ hadec₁ hadec₂ hexc₁ hexc₂
    · have hl₁ : sTwoTwoLinked B p₁ = sTwoTwoMin p₁ := by dsimp [sTwoTwoLinked]; simp [hB₁]
      have hl₂ : sTwoTwoLinked B p₂ = sTwoTwoMax p₂ := by dsimp [sTwoTwoLinked]; simp [hB₂]
      rw [hl₁, hl₂] at heq
      rcases Finset.mem_image.mp hB₁ with ⟨a₁, ha₁21, ha₁d⟩
      rcases opnSTwoOne_spec hN ha₁21 with ⟨_, ha7₁, hao₁, ham₁, _, hadec₁, _, _⟩
      rw [ha₁d] at hadec₁
      rcases sTwoTwo_exceptional_identity hm₁ ham₁ ha7₁ hpo₁ hao₁ hq2p₁ h72₁
        (odd_of_prime_ge_three hq2p₁ (by omega)) hlt₁ hprod₁ hadec₁ with ⟨_, hexc₁⟩
      rw [← heq] at hlt₂ hprod₂
      exact False.elim (sTwoTwo_exceptional_ne_sTwoTwo_max ha7₁ ham₁ hao₁ hm₂ hpo₂
        hq1p₁ h71₁ (odd_of_prime_ge_three hq1p₁ (by omega)) hlt₂ hexc₁ hprod₂)
    · have hl₁ : sTwoTwoLinked B p₁ = sTwoTwoMax p₁ := by dsimp [sTwoTwoLinked]; simp [hB₁]
      have hl₂ : sTwoTwoLinked B p₂ = sTwoTwoMin p₂ := by dsimp [sTwoTwoLinked]; simp [hB₂]
      rw [hl₁, hl₂] at heq
      rcases Finset.mem_image.mp hB₂ with ⟨a₂, ha₂21, ha₂d⟩
      rcases opnSTwoOne_spec hN ha₂21 with ⟨_, ha7₂, hao₂, ham₂, _, hadec₂, _, _⟩
      rw [ha₂d] at hadec₂
      rcases sTwoTwo_exceptional_identity hm₂ ham₂ ha7₂ hpo₂ hao₂ hq2p₂ h72₂
        (odd_of_prime_ge_three hq2p₂ (by omega)) hlt₂ hprod₂ hadec₂ with ⟨_, hexc₂⟩
      rw [heq] at hlt₁ hprod₁
      exact False.elim (sTwoTwo_exceptional_ne_sTwoTwo_max ha7₂ ham₂ hao₂ hm₁ hpo₁
        hq1p₂ h71₂ (odd_of_prime_ge_three hq1p₂ (by omega)) hlt₁ hexc₂ hprod₁)
    · have hl₁ : sTwoTwoLinked B p₁ = sTwoTwoMax p₁ := by dsimp [sTwoTwoLinked]; simp [hB₁]
      have hl₂ : sTwoTwoLinked B p₂ = sTwoTwoMax p₂ := by dsimp [sTwoTwoLinked]; simp [hB₂]
      rw [hl₁, hl₂] at heq
      rw [heq] at hlt₁ hprod₁
      exact sTwoTwo_max_inj hm₁ hm₂ hpo₁ hpo₂ hq2p₂ hqm2₂
        (odd_of_prime_ge_three hq2p₂ (by omega)) hlt₁ hlt₂ hprod₁ hprod₂
  have h31_props : ∀ p' ∈ S31,
      sThreeOneLarge p' ∈ L ∧ sThreeOneLarge p' ∉ W1 ∧
      sThreeOneSmall p' ∈ L ∧
      Nat.Prime (sThreeOneSmall p') ∧ Nat.Prime (sThreeOneLarge p') ∧
      sThreeOneSmall p' ≤ sThreeOneLarge p' ∧
      cyclotomicThreeNat p' = 3 * sThreeOneSmall p' * sThreeOneLarge p' := by
    intro p' hp31
    rcases Finset.mem_filter.mp hp31 with ⟨hp1, hΩ3⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hpS, hm1⟩
    rcases opnS_props hN hpS with ⟨hpp', hpo', _, _, _⟩
    rcases sThreeOne_canonical_spec hm1 hΩ3 with ⟨hep, hdp, hle, _, hdm, h7e, h7d, hprod⟩
    have hd_odd := odd_of_prime_ge_three hdp (by omega)
    have hdL : sThreeOneLarge p' ∈ L :=
      (hdvd_L p' hpS _ hdp (by omega) ⟨3 * sThreeOneSmall p', by rw [hprod]; ring⟩).1
    have heL : sThreeOneSmall p' ∈ L :=
      (hdvd_L p' hpS _ hep (by omega) ⟨3 * sThreeOneLarge p', by rw [hprod]; ring⟩).1
    have hnotA : sThreeOneLarge p' ∉ A := by
      intro hA
      rcases Finset.mem_image.mp hA with ⟨a, ha1, hqa⟩
      have ha2 := (Finset.mem_filter.mp ha1).1
      have haS := (Finset.mem_filter.mp ha2).1
      exact sThreeOne_large_not_direct hpp' hm1 hpo' (Finset.mem_filter.mp ha2).2
        (opnS_props hN haS).2.1 hdp hd_odd hle hprod hqa.symm
    have hnotB : sThreeOneLarge p' ∉ B := by
      intro hB
      rcases Finset.mem_image.mp hB with ⟨a, ha21, hqa⟩
      rcases opnSTwoOne_spec hN ha21 with ⟨_, _, hao, ham1, _, hadec, _, _⟩
      rw [hqa] at hadec
      exact sThreeOne_large_not_scaled hm1 hpo' ham1 hao h7e hle hdp h7d hdm hd_odd hprod hadec
    exact ⟨hdL, fun hw => (Finset.mem_union.mp hw).elim hnotA hnotB, heL, hep, hdp, hle, hprod⟩
  have hcol_props : ∀ p ∈ S22, ∀ p' ∈ S31,
      sTwoTwoLinked B p = sThreeOneLarge p' →
        p' + p + 1 = sThreeOneLarge p' ∧ ¬ (p ∈ S22W ∧ p' ∈ S31W) := by
    intro p hp22 p' hp31 hcol
    rcases Finset.mem_filter.mp hp22 with ⟨hp2, hΩ2⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hpS, hm2⟩
    rcases opnS_props hN hpS with ⟨_, hpo, h5, _, _⟩
    rcases sTwoTwo_canonical_spec h5 hm2 hΩ2 with ⟨_, hq2p, hlt, _, _, _, h72, hprod⟩
    rcases Finset.mem_filter.mp hp31 with ⟨hp'1, hΩ3⟩
    rcases Finset.mem_filter.mp hp'1 with ⟨hp'S, hm'1⟩
    rcases opnS_props hN hp'S with ⟨_, hpo', h5', _, _⟩
    have h7' : 7 ≤ p' := seven_le_of_odd_ge_five_mod_one h5' hpo' hm'1
    rcases sThreeOne_canonical_spec hm'1 hΩ3 with ⟨_, hdp, hle, _, hdm, h7e, h7d, hprod'⟩
    have hd_odd := odd_of_prime_ge_three hdp (by omega)
    by_cases hmaxB : sTwoTwoMax p ∈ B
    · have hl : sTwoTwoLinked B p = sTwoTwoMin p := by dsimp [sTwoTwoLinked]; simp [hmaxB]
      rw [hl] at hcol
      rcases Finset.mem_image.mp hmaxB with ⟨a, ha21, had⟩
      rcases opnSTwoOne_spec hN ha21 with ⟨_, ha7, hao, ham1, _, hadec, _, _⟩
      rw [had] at hadec
      rcases sTwoTwo_exceptional_identity hm2 ham1 ha7 hpo hao hq2p h72
        (odd_of_prime_ge_three hq2p (by omega)) hlt hprod hadec with ⟨_, hexc⟩
      rw [hcol] at hexc
      exact False.elim (sTwoTwo_exceptional_ne_sThreeOne ha7 ham1 hao hpo' h7e hle
        hdp h7d hdm hd_odd hexc hprod')
    · have hl : sTwoTwoLinked B p = sTwoTwoMax p := by dsimp [sTwoTwoLinked]; simp [hmaxB]
      have ho_eq : sTwoTwoOther B p = sTwoTwoMin p := by dsimp [sTwoTwoOther]; simp [hmaxB]
      rw [hl] at hcol
      rw [hcol] at hlt hprod
      rcases sTwoTwo_sThreeOne_collision_identity h5 hm2 hpo h7' hm'1 hpo' hlt hle hdp hd_odd
        hprod hprod' with ⟨hsum, _, hphi⟩
      refine ⟨hsum, ?_⟩
      rintro ⟨hpW, hp'W⟩
      have hq1W : sTwoTwoMin p ∈ W1 := by
        have h := (Finset.mem_filter.mp hpW).2
        rwa [ho_eq] at h
      have hq2W : sThreeOneSmall p' ∈ W1 := (Finset.mem_filter.mp hp'W).2
      have hformW : ∀ q ∈ W1, IsDirectLinkForm q ∨ IsScaledLinkForm q := fun q hq =>
        (Finset.mem_union.mp hq).elim (fun hA => Or.inl (hAf q hA))
          (fun hB => Or.inr (hBf q hB))
      exact no_three_mul_wOne_pair (hformW _ hq1W) (hformW _ hq2W) hphi
  let f1 : ℕ → ℕ := fun c => ((opnSOne N p₀).filter (fun p => cyclotomicThreeNat p = c)).card
  let f21 : ℕ → ℕ := fun c => ((opnSTwoOne N p₀).filter (fun p => cyclotomicThreeNat p / 3 = c)).card
  let f22W : ℕ → ℕ := fun c => (S22W.filter (fun p => sTwoTwoLinked B p = c)).card
  let f22N : ℕ → ℕ := fun c => (S22N.filter (fun p => sTwoTwoLinked B p = c)).card
  let f31W : ℕ → ℕ := fun c => (S31W.filter (fun p' => sThreeOneLarge p' = c)).card
  let f31N : ℕ → ℕ := fun c => (S31N.filter (fun p' => sThreeOneLarge p' = c)).card
  have hS1_sum : (opnSOne N p₀).card = ∑ c ∈ L, f1 c :=
    card_eq_sum_fiber_card fun p hp => hAL (Finset.mem_image_of_mem _ hp)
  have hS21_sum : (opnSTwoOne N p₀).card = ∑ c ∈ L, f21 c :=
    card_eq_sum_fiber_card fun p hp => hBL (Finset.mem_image_of_mem _ hp)
  have hS22W_sum : S22W.card = ∑ c ∈ L, f22W c :=
    card_eq_sum_fiber_card fun p hp => (h22_props p (Finset.mem_filter.mp hp).1).1
  have hS22N_sum : S22N.card = ∑ c ∈ L, f22N c :=
    card_eq_sum_fiber_card fun p hp => (h22_props p (Finset.mem_filter.mp hp).1).1
  have hS31W_sum : S31W.card = ∑ c ∈ L, f31W c :=
    card_eq_sum_fiber_card fun p' hp' => (h31_props p' (Finset.mem_filter.mp hp').1).1
  have hS31N_sum : S31N.card = ∑ c ∈ L, f31N c :=
    card_eq_sum_fiber_card fun p' hp' => (h31_props p' (Finset.mem_filter.mp hp').1).1
  have hfiber : ∀ c ∈ L,
      f1 c + f21 c + f22W c + f22N c ≤ 1 ∧
      2 * f1 c + 2 * f21 c + 2 * f22W c + f22N c + f31W c ≤ 2 ∧
      2 * f1 c + 2 * f21 c + f22W c + f22N c + f31W c + f31N c ≤ 2 := by
    intro c _
    have hf1_le : f1 c ≤ 1 := finset_card_le_one fun x hx y hy =>
      cyclotomicThreeNat_inj (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
    have hf21_le : f21 c ≤ 1 := finset_card_le_one fun x hx y hy => by
      apply hBinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      dsimp only
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
    have hf22_sum : f22W c + f22N c = (S22.filter (fun p => sTwoTwoLinked B p = c)).card := by
      dsimp [f22W, f22N, S22W, S22N]
      rw [filter_filter_swap (fun p => sTwoTwoOther B p ∈ W1) (fun p => sTwoTwoLinked B p = c),
        filter_filter_swap (fun p => sTwoTwoOther B p ∉ W1) (fun p => sTwoTwoLinked B p = c)]
      exact Finset.card_filter_add_card_filter_not _
    have hf22_le : f22W c + f22N c ≤ 1 := by
      rw [hf22_sum]
      exact finset_card_le_one fun x hx y hy =>
        h22_inj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
          (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
    have hf31_sum : f31W c + f31N c = (S31.filter (fun p' => sThreeOneLarge p' = c)).card := by
      dsimp [f31W, f31N, S31W, S31N]
      rw [filter_filter_swap (fun p' => sThreeOneSmall p' ∈ W1) (fun p' => sThreeOneLarge p' = c),
        filter_filter_swap (fun p' => sThreeOneSmall p' ∉ W1) (fun p' => sThreeOneLarge p' = c)]
      exact Finset.card_filter_add_card_filter_not _
    have hf31_le : f31W c + f31N c ≤ 2 := by
      rw [hf31_sum]
      refine finset_card_le_two_of_no_three fun x hx y hy z hz hxy hxz => ?_
      have hx31 := (Finset.mem_filter.mp hx).1; have hxc := (Finset.mem_filter.mp hx).2
      have hy31 := (Finset.mem_filter.mp hy).1; have hyc := (Finset.mem_filter.mp hy).2
      have hz31 := (Finset.mem_filter.mp hz).1; have hzc := (Finset.mem_filter.mp hz).2
      have get_s31 : ∀ p' ∈ S31, p' % 3 = 1 ∧ Odd p' := fun p' hp' => by
        rcases Finset.mem_filter.mp hp' with ⟨hp1, _⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hpS, hm1⟩
        exact ⟨hm1, (opnS_props hN hpS).2.1⟩
      rcases sThreeOne_canonical_spec (get_s31 x hx31).1 (Finset.mem_filter.mp hx31).2 with
        ⟨_, hdp, hle_x, _, hdm, _, _, hprod_x⟩
      rcases sThreeOne_canonical_spec (get_s31 y hy31).1 (Finset.mem_filter.mp hy31).2 with
        ⟨_, _, hle_y, _, _, _, _, hprod_y⟩
      rcases sThreeOne_canonical_spec (get_s31 z hz31).1 (Finset.mem_filter.mp hz31).2 with
        ⟨_, _, hle_z, _, _, _, _, hprod_z⟩
      have hd_odd := odd_of_prime_ge_three hdp (by omega)
      rw [hxc] at hle_x hprod_x hdp hdm hd_odd
      rw [hyc] at hle_y hprod_y
      rw [hzc] at hle_z hprod_z
      have hxy_sum := sThreeOne_large_pair_sum (get_s31 x hx31).1 (get_s31 y hy31).1
        (get_s31 x hx31).2 (get_s31 y hy31).2 hxy hle_x hle_y hdp hdm hd_odd hprod_x hprod_y
      have hxz_sum := sThreeOne_large_pair_sum (get_s31 x hx31).1 (get_s31 z hz31).1
        (get_s31 x hx31).2 (get_s31 z hz31).2 hxz hle_x hle_z hdp hdm hd_odd hprod_x hprod_z
      omega
    by_cases hcA : c ∈ A
    · have hf21_0 : f21 c = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun p hp heq => Finset.disjoint_left.mp hAB hcA
          (heq ▸ Finset.mem_image_of_mem (fun r => cyclotomicThreeNat r / 3) hp))
      have hf22_0 : f22W c + f22N c = 0 := by
        rw [hf22_sum]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun p hp heq => (h22_props p hp).2.1 (heq ▸ Finset.mem_union_left B hcA))
      have hf31_0 : f31W c + f31N c = 0 := by
        rw [hf31_sum]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun p' hp' heq => (h31_props p' hp').2.1 (heq ▸ Finset.mem_union_left B hcA))
      omega
    · have hf1_0 : f1 c = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun p hp heq => hcA (heq ▸ Finset.mem_image_of_mem cyclotomicThreeNat hp))
      by_cases hcB : c ∈ B
      · have hf22_0 : f22W c + f22N c = 0 := by
          rw [hf22_sum]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
            fun p hp heq => (h22_props p hp).2.1 (heq ▸ Finset.mem_union_right A hcB))
        have hf31_0 : f31W c + f31N c = 0 := by
          rw [hf31_sum]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
            fun p' hp' heq => (h31_props p' hp').2.1 (heq ▸ Finset.mem_union_right A hcB))
        omega
      · have hf21_0 : f21 c = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun p hp heq => hcB (heq ▸ Finset.mem_image_of_mem (fun r => cyclotomicThreeNat r / 3) hp))
        by_cases h22_pos : 1 ≤ f22W c + f22N c
        · have hex22 : 0 < (S22.filter (fun p => sTwoTwoLinked B p = c)).card := by omega
          rcases Finset.card_pos.mp hex22 with ⟨p, hp_filt⟩
          have hp22 := (Finset.mem_filter.mp hp_filt).1
          have hpc := (Finset.mem_filter.mp hp_filt).2
          have hf31_le1 : f31W c + f31N c ≤ 1 := by
            rw [hf31_sum]
            refine finset_card_le_one fun x hx y hy => ?_
            have hx1 := (hcol_props p hp22 x (Finset.mem_filter.mp hx).1
              (by rw [hpc, (Finset.mem_filter.mp hx).2])).1
            have hy1 := (hcol_props p hp22 y (Finset.mem_filter.mp hy).1
              (by rw [hpc, (Finset.mem_filter.mp hy).2])).1
            rw [(Finset.mem_filter.mp hx).2] at hx1
            rw [(Finset.mem_filter.mp hy).2] at hy1
            omega
          by_cases h22W_pos : 1 ≤ f22W c
          · rcases Finset.card_pos.mp (by omega : 0 < f22W c) with ⟨pw, hpw⟩
            have hpwW := (Finset.mem_filter.mp hpw).1
            have hpwc := (Finset.mem_filter.mp hpw).2
            have hf31W_0 : f31W c = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
              fun p' hp'W hp'c => (hcol_props pw (Finset.mem_filter.mp hpwW).1 p'
                (Finset.mem_filter.mp hp'W).1 (by rw [hpwc, hp'c])).2 ⟨hpwW, hp'W⟩)
            omega
          · omega
        · omega
  have hd9 : (opnSOne N p₀).card + (opnSTwoOne N p₀).card + S22.card ≤
      (opnT N p₀).card + (opnSOneModThree N p₀).card + 1 := by
    have hsum : ∑ c ∈ L, (f1 c + f21 c + f22W c + f22N c) ≤ ∑ _c ∈ L, 1 :=
      Finset.sum_le_sum fun c hc => (hfiber c hc).1
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    change L.card = 1 + (opnT N p₀).card + (opnSOneModThree N p₀).card at hLc
    omega
  have hd10 : 2 * (opnSOne N p₀).card + 2 * (opnSTwoOne N p₀).card + 2 * S22W.card +
      S22N.card + S31W.card ≤
      2 * (opnT N p₀).card + 2 * (opnSOneModThree N p₀).card + 2 := by
    have hsum : ∑ c ∈ L, (2 * f1 c + 2 * f21 c + 2 * f22W c + f22N c + f31W c) ≤ ∑ _c ∈ L, 2 :=
      Finset.sum_le_sum fun c hc => (hfiber c hc).2.1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum
    change L.card = 1 + (opnT N p₀).card + (opnSOneModThree N p₀).card at hLc
    omega
  have hd11 : 2 * (opnSOne N p₀).card + 2 * (opnSTwoOne N p₀).card + S22.card + S31.card ≤
      2 * (opnT N p₀).card + 2 * (opnSOneModThree N p₀).card + 2 := by
    have hsum : ∑ c ∈ L, (2 * f1 c + 2 * f21 c + f22W c + f22N c + f31W c + f31N c) ≤
        ∑ _c ∈ L, 2 :=
      Finset.sum_le_sum fun c hc => (hfiber c hc).2.2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum
    change L.card = 1 + (opnT N p₀).card + (opnSOneModThree N p₀).card at hLc
    omega
  exact ⟨h22_part, h31_part, h22_props, h31_props, hd9, hd10, hd11⟩

/-! ## Master structural lemmas assembling the Farkas inputs -/

private lemma eq_zero_of_sum_three_zero {a b c : ℕ} (h : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  omega

private lemma opn_global_multiplicity_le {N p₀ : ℕ} (hN : IsOddPerfect N)
    (hp₀_mem : p₀ ∈ N.primeFactors) (hp₀_ne3 : p₀ ≠ 3)
    (hother : ∀ p ∈ N.primeFactors, p ≠ p₀ → Even (N.factorization p) ∧ 2 ≤ N.factorization p) :
    (opnSOne N p₀).card + 2 * (opnSTwoTwo N p₀).card + 3 * (opnSThreeTwo N p₀).card +
      4 * (opnSFourTwo N p₀).card + (opnSFourOne N p₀).card ≤
    (∑ q ∈ opnT N p₀, N.factorization q) + N.factorization p₀ + (opnSTwoOne N p₀).card := by
  rcases opn_disjoint_and_cards (p₀ := p₀) hN with
    ⟨_, _, hp₀_not_T, _, _, hdL_ins, _, hd12, hu12, hc1_eq, _⟩
  rcases opnL_prime_props hN hp₀_mem hp₀_ne3 hother with ⟨hL_odd, _, _, hΩ_eq_L⟩
  have hres_L := opn_reserve_le (p₀ := p₀) hN (Finset.Subset.refl (opnS N p₀)) hL_odd
  have hRHS : ∑ q ∈ opnL N p₀, N.factorization q =
      N.factorization p₀ + (∑ q ∈ opnT N p₀, N.factorization q) +
        2 * (opnSOneModThree N p₀).card := by
    dsimp only [opnL]
    rw [Finset.sum_union hdL_ins, Finset.sum_insert hp₀_not_T]
    have hS1_sum : ∑ q ∈ opnSOneModThree N p₀, N.factorization q =
        2 * (opnSOneModThree N p₀).card := by
      have h2' : ∀ q ∈ opnSOneModThree N p₀, N.factorization q = 2 := fun q hq =>
        (opnS_props hN (Finset.mem_filter.mp hq).1).2.2.2.2
      rw [Finset.sum_congr rfl h2']
      simp [mul_comm]
    rw [hS1_sum]
  have hb1mod3 : (opnSTwoOne N p₀).card + 2 * (opnSThreeOne N p₀).card +
      3 * (opnSFourOne N p₀).card ≤
      ∑ p ∈ opnSOneModThree N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
    have hd23 : Disjoint (opnSTwoOne N p₀) (opnSThreeOne N p₀) :=
      Finset.disjoint_left.mpr fun p h2 h3 => by
        have a := (Finset.mem_filter.mp h2).2; have b := (Finset.mem_filter.mp h3).2; omega
    have hd23_4 : Disjoint (opnSTwoOne N p₀ ∪ opnSThreeOne N p₀) (opnSFourOne N p₀) :=
      Finset.disjoint_left.mpr fun p h23 h4 => by
        have c := (Finset.mem_filter.mp h4).2
        rcases Finset.mem_union.mp h23 with h2 | h3
        · have a := (Finset.mem_filter.mp h2).2; omega
        · have b := (Finset.mem_filter.mp h3).2; omega
    have hsub1 : (opnSTwoOne N p₀ ∪ opnSThreeOne N p₀) ∪ opnSFourOne N p₀ ⊆
        opnSOneModThree N p₀ := by
      intro p hp
      rcases Finset.mem_union.mp hp with h23 | h4
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · exact (Finset.mem_filter.mp h2).1
        · exact (Finset.mem_filter.mp h3).1
      · exact (Finset.mem_filter.mp h4).1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub1)
    rw [Finset.sum_union hd23_4, Finset.sum_union hd23]
    have b21 : (opnSTwoOne N p₀).card ≤
        ∑ p ∈ opnSTwoOne N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
      have hc : (opnSTwoOne N p₀).card = ∑ _p ∈ opnSTwoOne N p₀, 1 := by simp
      rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp1, hΩ2⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hpS, hm1⟩
      have heq := hΩ_eq_L p hpS; have hv3 := (cyclotomicThreeNat_three_val_of_mod_one hm1).1
      omega
    have b31 : 2 * (opnSThreeOne N p₀).card ≤
        ∑ p ∈ opnSThreeOne N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
      have hc : 2 * (opnSThreeOne N p₀).card = ∑ _p ∈ opnSThreeOne N p₀, 2 := by simp [mul_comm]
      rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp1, hΩ3⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hpS, hm1⟩
      have heq := hΩ_eq_L p hpS; have hv3 := (cyclotomicThreeNat_three_val_of_mod_one hm1).1
      omega
    have b41 : 3 * (opnSFourOne N p₀).card ≤
        ∑ p ∈ opnSFourOne N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
      have hc : 3 * (opnSFourOne N p₀).card = ∑ _p ∈ opnSFourOne N p₀, 3 := by simp [mul_comm]
      rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp1, hΩ4⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hpS, hm1⟩
      have heq := hΩ_eq_L p hpS; have hv3 := (cyclotomicThreeNat_three_val_of_mod_one hm1).1
      omega
    linarith only [b21, b31, b41]
  have hb2mod3 : (opnSOne N p₀).card + 2 * (opnSTwoTwo N p₀).card +
      3 * (opnSThreeTwo N p₀).card + 4 * (opnSFourTwo N p₀).card ≤
      ∑ p ∈ opnSTwoModThree N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
    have hd_12 : Disjoint (opnSOne N p₀) (opnSTwoTwo N p₀) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hd_123 : Disjoint (opnSOne N p₀ ∪ opnSTwoTwo N p₀) (opnSThreeTwo N p₀) :=
      Finset.disjoint_left.mpr fun p h12 h3 => by
        have c := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have a := (Finset.mem_filter.mp h1).2; omega
        · have b := (Finset.mem_filter.mp h2).2; omega
    have hd_1234 : Disjoint ((opnSOne N p₀ ∪ opnSTwoTwo N p₀) ∪ opnSThreeTwo N p₀)
        (opnSFourTwo N p₀) :=
      Finset.disjoint_left.mpr fun p h123 h4 => by
        have d := (Finset.mem_filter.mp h4).2
        rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have a := (Finset.mem_filter.mp h1).2; omega
          · have b := (Finset.mem_filter.mp h2).2; omega
        · have c := (Finset.mem_filter.mp h3).2; omega
    have hsub2 : ((opnSOne N p₀ ∪ opnSTwoTwo N p₀) ∪ opnSThreeTwo N p₀) ∪ opnSFourTwo N p₀ ⊆
        opnSTwoModThree N p₀ := by
      intro p hp
      rcases Finset.mem_union.mp hp with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        · exact (Finset.mem_filter.mp h3).1
      · exact (Finset.mem_filter.mp h4).1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub2)
    rw [Finset.sum_union hd_1234, Finset.sum_union hd_123, Finset.sum_union hd_12]
    have b1 : (opnSOne N p₀).card ≤
        ∑ p ∈ opnSOne N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
      have hc : (opnSOne N p₀).card = ∑ _p ∈ opnSOne N p₀, 1 := by simp
      rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp2, hΩ⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hpS, hm2⟩
      have heq := hΩ_eq_L p hpS; have hv3 := cyclotomicThreeNat_three_val_of_mod_two hm2; omega
    have b2 : 2 * (opnSTwoTwo N p₀).card ≤
        ∑ p ∈ opnSTwoTwo N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
      have hc : 2 * (opnSTwoTwo N p₀).card = ∑ _p ∈ opnSTwoTwo N p₀, 2 := by simp [mul_comm]
      rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp2, hΩ⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hpS, hm2⟩
      have heq := hΩ_eq_L p hpS; have hv3 := cyclotomicThreeNat_three_val_of_mod_two hm2; omega
    have b3 : 3 * (opnSThreeTwo N p₀).card ≤
        ∑ p ∈ opnSThreeTwo N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
      have hc : 3 * (opnSThreeTwo N p₀).card = ∑ _p ∈ opnSThreeTwo N p₀, 3 := by simp [mul_comm]
      rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp2, hΩ⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hpS, hm2⟩
      have heq := hΩ_eq_L p hpS; have hv3 := cyclotomicThreeNat_three_val_of_mod_two hm2; omega
    have b4 : 4 * (opnSFourTwo N p₀).card ≤
        ∑ p ∈ opnSFourTwo N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
      have hc : 4 * (opnSFourTwo N p₀).card = ∑ _p ∈ opnSFourTwo N p₀, 4 := by simp [mul_comm]
      rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp2, hΩ⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hpS, hm2⟩
      have heq := hΩ_eq_L p hpS; have hv3 := cyclotomicThreeNat_three_val_of_mod_two hm2; omega
    linarith only [b1, b2, b3, b4]
  have hLHS_ge : (opnSOne N p₀).card + 2 * (opnSTwoTwo N p₀).card +
      3 * (opnSThreeTwo N p₀).card + 4 * (opnSFourTwo N p₀).card +
      (opnSTwoOne N p₀).card + 2 * (opnSThreeOne N p₀).card + 3 * (opnSFourOne N p₀).card ≤
      ∑ p ∈ opnS N p₀, ∑ q ∈ opnL N p₀, (cyclotomicThreeNat p).factorization q := by
    rw [← hu12, Finset.sum_union hd12]
    linarith only [hb1mod3, hb2mod3]
  linarith only [hLHS_ge, hres_L, hRHS, hc1_eq]

private lemma opn_outside_reserve_le {N p₀ : ℕ} (hN : IsOddPerfect N)
    (hp₀_mem : p₀ ∈ N.primeFactors) (hp₀_ne3 : p₀ ≠ 3)
    (hother : ∀ p ∈ N.primeFactors, p ≠ p₀ → Even (N.factorization p) ∧ 2 ≤ N.factorization p) :
    (opnSTwoTwoW N p₀).card + 2 * (opnSTwoTwoN N p₀).card +
      (opnSThreeOneW N p₀).card + 2 * (opnSThreeOneN N p₀).card +
      (opnSThreeTwoOut N p₀).card +
      4 * (opnSOneModThree N p₀ ∩ opnA N p₀).card +
      4 * (opnSOneModThree N p₀ ∩ opnB N p₀).card ≤
    4 * (opnSOneModThree N p₀).card +
      (∑ q ∈ opnT N p₀ \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) +
      (∑ q ∈ ({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) := by
  rcases opn_disjoint_and_cards (p₀ := p₀) hN with
    ⟨_, _, hp₀_not_T, _, _, hdL_ins, _, hd12, _, _, _⟩
  rcases opnL_prime_props hN hp₀_mem hp₀_ne3 hother with ⟨hL_odd, _, _, _⟩
  rcases opnAB_props hN hp₀_mem hp₀_ne3 hother with ⟨_, _, _, _, _, _, _, hAB_disj⟩
  rcases opn_fiber_linking_bounds hN hp₀_mem hp₀_ne3 hother with
    ⟨_, _, h22_props, h31_props, _, _, _⟩
  let Sprime : Finset ℕ := opnSOneModThree N p₀ \ opnWOne N p₀
  let Tprime : Finset ℕ := insert p₀ (opnT N p₀) \ opnWOne N p₀
  have hSprime_card : Sprime.card + (opnSOneModThree N p₀ ∩ opnA N p₀).card +
      (opnSOneModThree N p₀ ∩ opnB N p₀).card = (opnSOneModThree N p₀).card := by
    dsimp only [Sprime, opnWOne]
    exact card_sdiff_add_inter (opnSOneModThree N p₀) (opnA N p₀) (opnB N p₀) hAB_disj
  have hp0_ins_eq : insert p₀ (opnT N p₀) = ({p₀} : Finset ℕ) ∪ opnT N p₀ := by
    ext x; simp
  have hp0T_disj : Disjoint ({p₀} : Finset ℕ) (opnT N p₀) :=
    Finset.disjoint_singleton_left.mpr hp₀_not_T
  have hTprime_sum : ∑ q ∈ Tprime, N.factorization q =
      (∑ q ∈ opnT N p₀ \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) +
      (∑ q ∈ ({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) := by
    dsimp only [Tprime, opnWOne]
    rw [hp0_ins_eq, Finset.union_sdiff_distrib]
    have hdisj : Disjoint (({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀))
        (opnT N p₀ \ (opnA N p₀ ∪ opnB N p₀)) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hp0T_disj)
    rw [Finset.sum_union hdisj, add_comm]
  have hSTprime_disj : Disjoint Sprime Tprime :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hdL_ins.symm)
  have hL_sdiff_eq : opnL N p₀ \ opnWOne N p₀ = Sprime ∪ Tprime := by
    dsimp only [opnL, Sprime, Tprime]
    rw [Finset.union_sdiff_distrib, Finset.union_comm]
  let vS : ℕ → ℕ := fun p => ∑ q ∈ Sprime, (cyclotomicThreeNat p).factorization q
  let vTp : ℕ → ℕ := fun p => ∑ q ∈ Tprime, (cyclotomicThreeNat p).factorization q
  have hvOut_eq : ∀ p : ℕ, opnVOut N p₀ p = vS p + vTp p := by
    intro p; dsimp only [opnVOut, vS, vTp]; rw [hL_sdiff_eq, Finset.sum_union hSTprime_disj]
  have hvOut_S22W : ∀ p ∈ opnSTwoTwoW N p₀, 1 ≤ opnVOut N p₀ p := by
    intro p hpW
    dsimp only [opnSTwoTwoW] at hpW
    rcases h22_props p (Finset.mem_filter.mp hpW).1 with ⟨hL1, hnotW, hpr1, hpr2, _, _, hprod⟩
    have hmem : sTwoTwoLinked (opnB N p₀) p ∈ opnL N p₀ \ opnWOne N p₀ :=
      Finset.mem_sdiff.mpr ⟨hL1, hnotW⟩
    have hv1 : 1 ≤ (cyclotomicThreeNat p).factorization (sTwoTwoLinked (opnB N p₀) p) := by
      rw [hprod, Nat.factorization_mul hpr1.ne_zero hpr2.ne_zero, Finsupp.add_apply,
        hpr1.factorization_self]; omega
    dsimp only [opnVOut]
    exact le_trans hv1 (Finset.single_le_sum (f := fun q => (cyclotomicThreeNat p).factorization q)
      (fun _ _ => Nat.zero_le _) hmem)
  have hvOut_S22N : ∀ p ∈ opnSTwoTwoN N p₀, 2 ≤ opnVOut N p₀ p := by
    intro p hpN
    dsimp only [opnSTwoTwoN] at hpN
    rcases Finset.mem_filter.mp hpN with ⟨hp22, hoth_notW⟩
    rcases h22_props p hp22 with ⟨hL1, hnotW1, hpr1, hpr2, hne12, hL2, hprod⟩
    have hm1 : sTwoTwoLinked (opnB N p₀) p ∈ opnL N p₀ \ opnWOne N p₀ :=
      Finset.mem_sdiff.mpr ⟨hL1, hnotW1⟩
    have hm2 : sTwoTwoOther (opnB N p₀) p ∈ opnL N p₀ \ opnWOne N p₀ :=
      Finset.mem_sdiff.mpr ⟨hL2, hoth_notW⟩
    have hpair_sub : ({sTwoTwoLinked (opnB N p₀) p, sTwoTwoOther (opnB N p₀) p} : Finset ℕ) ⊆
        opnL N p₀ \ opnWOne N p₀ := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq2
      · exact hm1
      · rw [Finset.mem_singleton.mp hq2]; exact hm2
    have hv1 : 1 ≤ (cyclotomicThreeNat p).factorization (sTwoTwoLinked (opnB N p₀) p) := by
      rw [hprod, Nat.factorization_mul hpr1.ne_zero hpr2.ne_zero, Finsupp.add_apply,
        hpr1.factorization_self]; omega
    have hv2 : 1 ≤ (cyclotomicThreeNat p).factorization (sTwoTwoOther (opnB N p₀) p) := by
      rw [hprod, Nat.factorization_mul hpr1.ne_zero hpr2.ne_zero, Finsupp.add_apply,
        hpr2.factorization_self]; omega
    have hsum2 : 2 ≤ ∑ q ∈ ({sTwoTwoLinked (opnB N p₀) p, sTwoTwoOther (opnB N p₀) p} : Finset ℕ),
        (cyclotomicThreeNat p).factorization q := by
      rw [Finset.sum_pair hne12]; omega
    dsimp only [opnVOut]
    exact le_trans hsum2 (Finset.sum_le_sum_of_subset hpair_sub)
  have hvOut_S31W : ∀ p' ∈ opnSThreeOneW N p₀, 1 ≤ opnVOut N p₀ p' := by
    intro p' hp'W
    dsimp only [opnSThreeOneW] at hp'W
    rcases h31_props p' (Finset.mem_filter.mp hp'W).1 with ⟨hdL, hd_notW, _, hep, hdp, _, hprod⟩
    have hmem : sThreeOneLarge p' ∈ opnL N p₀ \ opnWOne N p₀ :=
      Finset.mem_sdiff.mpr ⟨hdL, hd_notW⟩
    have hv1 : 1 ≤ (cyclotomicThreeNat p').factorization (sThreeOneLarge p') := by
      rw [hprod, Nat.factorization_mul (Nat.mul_ne_zero (by decide) hep.ne_zero) hdp.ne_zero,
        Finsupp.add_apply, hdp.factorization_self]; omega
    dsimp only [opnVOut]
    exact le_trans hv1 (Finset.single_le_sum (f := fun q => (cyclotomicThreeNat p').factorization q)
      (fun _ _ => Nat.zero_le _) hmem)
  have hvOut_S31N : ∀ p' ∈ opnSThreeOneN N p₀, 2 ≤ opnVOut N p₀ p' := by
    intro p' hp'N
    dsimp only [opnSThreeOneN] at hp'N
    rcases Finset.mem_filter.mp hp'N with ⟨hp31, he_notW⟩
    rcases h31_props p' hp31 with ⟨hdL, hd_notW, heL, hep, hdp, _, hprod⟩
    have hmd : sThreeOneLarge p' ∈ opnL N p₀ \ opnWOne N p₀ :=
      Finset.mem_sdiff.mpr ⟨hdL, hd_notW⟩
    have hme : sThreeOneSmall p' ∈ opnL N p₀ \ opnWOne N p₀ :=
      Finset.mem_sdiff.mpr ⟨heL, he_notW⟩
    dsimp only [opnVOut]
    by_cases hed_eq : sThreeOneSmall p' = sThreeOneLarge p'
    · have hv2 : 2 ≤ (cyclotomicThreeNat p').factorization (sThreeOneLarge p') := by
        rw [hprod, hed_eq,
          Nat.factorization_mul (Nat.mul_ne_zero (by decide) hdp.ne_zero) hdp.ne_zero,
          Nat.factorization_mul (by decide) hdp.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
          hdp.factorization_self]; omega
      exact le_trans hv2 (Finset.single_le_sum (f := fun q => (cyclotomicThreeNat p').factorization q)
        (fun _ _ => Nat.zero_le _) hmd)
    · have hpair_sub : ({sThreeOneSmall p', sThreeOneLarge p'} : Finset ℕ) ⊆
          opnL N p₀ \ opnWOne N p₀ := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq2
        · exact hme
        · rw [Finset.mem_singleton.mp hq2]; exact hmd
      have hv1 : 1 ≤ (cyclotomicThreeNat p').factorization (sThreeOneSmall p') := by
        rw [hprod, Nat.factorization_mul (Nat.mul_ne_zero (by decide) hep.ne_zero) hdp.ne_zero,
          Nat.factorization_mul (by decide) hep.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
          hep.factorization_self]; omega
      have hv2 : 1 ≤ (cyclotomicThreeNat p').factorization (sThreeOneLarge p') := by
        rw [hprod, Nat.factorization_mul (Nat.mul_ne_zero (by decide) hep.ne_zero) hdp.ne_zero,
          Finsupp.add_apply, hdp.factorization_self]; omega
      have hsum2 : 2 ≤ ∑ q ∈ ({sThreeOneSmall p', sThreeOneLarge p'} : Finset ℕ),
          (cyclotomicThreeNat p').factorization q := by
        rw [Finset.sum_pair hed_eq]; omega
      exact le_trans hsum2 (Finset.sum_le_sum_of_subset hpair_sub)
  let Uout : Finset ℕ := (opnSTwoTwo N p₀ ∪ opnSThreeOne N p₀) ∪ opnSThreeTwoOut N p₀
  have hUout_sub : Uout ⊆ opnS N p₀ := by
    intro p hp
    rcases Finset.mem_union.mp hp with h12 | h32
    · rcases Finset.mem_union.mp h12 with h22 | h31
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h22).1).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h31).1).1
    · dsimp only [opnSThreeTwoOut] at h32
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h32).1).1).1
  have hUout_vOut_ge : (opnSTwoTwoW N p₀).card + 2 * (opnSTwoTwoN N p₀).card +
      (opnSThreeOneW N p₀).card + 2 * (opnSThreeOneN N p₀).card +
      (opnSThreeTwoOut N p₀).card ≤ ∑ p ∈ Uout, opnVOut N p₀ p := by
    have hd_22_31 : Disjoint (opnSTwoTwo N p₀) (opnSThreeOne N p₀) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1
    have hd_all : Disjoint (opnSTwoTwo N p₀ ∪ opnSThreeOne N p₀) (opnSThreeTwoOut N p₀) :=
      Finset.disjoint_left.mpr fun p h12 h32 => by
        dsimp only [opnSThreeTwoOut] at h32
        have hp32 := (Finset.mem_filter.mp h32).1
        rcases Finset.mem_union.mp h12 with h22 | h31
        · have a := (Finset.mem_filter.mp h22).2; have b := (Finset.mem_filter.mp hp32).2; omega
        · exact Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp h31).1
            (Finset.mem_filter.mp hp32).1
    dsimp only [Uout]
    rw [Finset.sum_union hd_all, Finset.sum_union hd_22_31]
    have h22_split : ∑ p ∈ opnSTwoTwo N p₀, opnVOut N p₀ p =
        (∑ p ∈ opnSTwoTwoW N p₀, opnVOut N p₀ p) + (∑ p ∈ opnSTwoTwoN N p₀, opnVOut N p₀ p) := by
      dsimp only [opnSTwoTwoW, opnSTwoTwoN]
      exact (Finset.sum_filter_add_sum_filter_not (opnSTwoTwo N p₀)
        (fun p => sTwoTwoOther (opnB N p₀) p ∈ opnWOne N p₀) (opnVOut N p₀)).symm
    have h31_split : ∑ p' ∈ opnSThreeOne N p₀, opnVOut N p₀ p' =
        (∑ p' ∈ opnSThreeOneW N p₀, opnVOut N p₀ p') +
        (∑ p' ∈ opnSThreeOneN N p₀, opnVOut N p₀ p') := by
      dsimp only [opnSThreeOneW, opnSThreeOneN]
      exact (Finset.sum_filter_add_sum_filter_not (opnSThreeOne N p₀)
        (fun p' => sThreeOneSmall p' ∈ opnWOne N p₀) (opnVOut N p₀)).symm
    rw [h22_split, h31_split]
    have b1 : (opnSTwoTwoW N p₀).card ≤ ∑ p ∈ opnSTwoTwoW N p₀, opnVOut N p₀ p := by
      have hc : (opnSTwoTwoW N p₀).card = ∑ _p ∈ opnSTwoTwoW N p₀, 1 := by simp
      rw [hc]; exact Finset.sum_le_sum fun p hp => hvOut_S22W p hp
    have b2 : 2 * (opnSTwoTwoN N p₀).card ≤ ∑ p ∈ opnSTwoTwoN N p₀, opnVOut N p₀ p := by
      have hc : 2 * (opnSTwoTwoN N p₀).card = ∑ _p ∈ opnSTwoTwoN N p₀, 2 := by simp [mul_comm]
      rw [hc]; exact Finset.sum_le_sum fun p hp => hvOut_S22N p hp
    have b3 : (opnSThreeOneW N p₀).card ≤ ∑ p' ∈ opnSThreeOneW N p₀, opnVOut N p₀ p' := by
      have hc : (opnSThreeOneW N p₀).card = ∑ _p ∈ opnSThreeOneW N p₀, 1 := by simp
      rw [hc]; exact Finset.sum_le_sum fun p' hp' => hvOut_S31W p' hp'
    have b4 : 2 * (opnSThreeOneN N p₀).card ≤ ∑ p' ∈ opnSThreeOneN N p₀, opnVOut N p₀ p' := by
      have hc : 2 * (opnSThreeOneN N p₀).card = ∑ _p ∈ opnSThreeOneN N p₀, 2 := by simp [mul_comm]
      rw [hc]; exact Finset.sum_le_sum fun p' hp' => hvOut_S31N p' hp'
    have b5 : (opnSThreeTwoOut N p₀).card ≤ ∑ p ∈ opnSThreeTwoOut N p₀, opnVOut N p₀ p := by
      have hc : (opnSThreeTwoOut N p₀).card = ∑ _p ∈ opnSThreeTwoOut N p₀, 1 := by simp
      rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
      dsimp only [opnSThreeTwoOut] at hp
      exact (Finset.mem_filter.mp hp).2
    linarith only [b1, b2, b3, b4, b5]
  have h1 : ∑ p ∈ Uout, opnVOut N p₀ p ≤
      2 * (∑ p ∈ Uout, vS p) + (∑ p ∈ Uout, vTp p) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have hv := hvOut_eq p; omega
  have h2 : ∑ p ∈ Uout, vS p ≤ 2 * Sprime.card := by
    refine le_trans (opn_reserve_le hN hUout_sub
      (fun q hq => hL_odd q (Finset.mem_union_right _ (Finset.mem_sdiff.mp hq).1))) ?_
    have h2' : ∀ q ∈ Sprime, N.factorization q = 2 := fun q hq =>
      (opnS_props hN (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1).2.2.2.2
    rw [Finset.sum_congr rfl h2']
    simp [mul_comm]
  have h3 : ∑ p ∈ Uout, vTp p ≤
      (∑ q ∈ opnT N p₀ \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) +
      (∑ q ∈ ({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) := by
    rw [← hTprime_sum]
    exact opn_reserve_le hN hUout_sub
      (fun q hq => hL_odd q (Finset.mem_union_left _ (Finset.mem_sdiff.mp hq).1))
  linarith only [hUout_vOut_ge, h1, h2, h3, hSprime_card]

private lemma opn_scaled_reserve_le {N p₀ : ℕ} (hN : IsOddPerfect N)
    (hp₀_mem : p₀ ∈ N.primeFactors) (hp₀_ne3 : p₀ ≠ 3)
    (hother : ∀ p ∈ N.primeFactors, p ≠ p₀ → Even (N.factorization p) ∧ 2 ≤ N.factorization p) :
    2 * (opnSThreeTwoBBA N p₀).card +
      (opnT N p₀ ∩ opnB N p₀).card +
      (({p₀} : Finset ℕ) ∩ opnB N p₀).card ≤
    4 * (opnSOneModThree N p₀ ∩ opnB N p₀).card +
      (∑ q ∈ opnT N p₀ ∩ opnB N p₀, N.factorization q) +
      (∑ q ∈ ({p₀} : Finset ℕ) ∩ opnB N p₀, N.factorization q) := by
  rcases opn_disjoint_and_cards (p₀ := p₀) hN with
    ⟨_, _, hp₀_not_T, _, _, hdL_ins, _, hd12, _, _, _⟩
  rcases opnL_prime_props hN hp₀_mem hp₀_ne3 hother with ⟨hL_odd, _, hdvd_L, _⟩
  rcases opnAB_props hN hp₀_mem hp₀_ne3 hother with
    ⟨_, _, _, _, hB_sub_L, hA_form, hB_form, hAB_disj⟩
  have hBBA_val : ∀ p ∈ opnSThreeTwoBBA N p₀,
      ∑ q ∈ opnB N p₀, (cyclotomicThreeNat p).factorization q = 2 := by
    intro p hpBBA
    dsimp only [opnSThreeTwoBBA] at hpBBA
    rcases Finset.mem_filter.mp hpBBA with ⟨hp32, hv0⟩
    rcases Finset.mem_filter.mp hp32 with ⟨hp2, hΩ3⟩
    have hpS := (Finset.mem_filter.mp hp2).1
    have hm2 := (Finset.mem_filter.mp hp2).2
    refine sThreeTwo_all_wOne_classification (opnS_props hN hpS).2.1 hΩ3 hA_form hB_form hAB_disj ?_
    intro q hqp hqd
    have hne3 : q ≠ 3 := by
      intro h3; subst h3
      rcases prime_dvd_cyclotomicThreeNat_of_mod_two hm2 hqp hqd with ⟨_, h7⟩
      omega
    have hqL : q ∈ opnL N p₀ := (hdvd_L p hpS q hqp hne3 hqd).1
    by_contra hnotW
    have hmem : q ∈ opnL N p₀ \ opnWOne N p₀ := Finset.mem_sdiff.mpr ⟨hqL, hnotW⟩
    have hv1 : 1 ≤ (cyclotomicThreeNat p).factorization q := by
      rcases hqd with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro h0; subst h0
        have hpos := cyclotomicThreeNat_pos p
        simp [hc] at hpos
      rw [hc, Nat.factorization_mul hqp.ne_zero hc0, Finsupp.add_apply, hqp.factorization_self]
      omega
    have hvOut1 : 1 ≤ opnVOut N p₀ p :=
      le_trans hv1 (Finset.single_le_sum (f := fun r => (cyclotomicThreeNat p).factorization r)
        (fun _ _ => Nat.zero_le _) hmem)
    exact hv0 hvOut1
  let BS : Finset ℕ := opnSOneModThree N p₀ ∩ opnB N p₀
  let BTp : Finset ℕ := insert p₀ (opnT N p₀) ∩ opnB N p₀
  have hBS_BTp_disj : Disjoint BS BTp :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hdL_ins.symm)
  have hB_union : BS ∪ BTp = opnB N p₀ := by
    ext q; constructor
    · intro hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact (Finset.mem_inter.mp h1).2
      · exact (Finset.mem_inter.mp h2).2
    · intro hq
      rcases Finset.mem_union.mp (hB_sub_L hq) with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, hq⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, hq⟩)
  have hS21_BBA_disj : Disjoint (opnSTwoOne N p₀) (opnSThreeTwoBBA N p₀) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      dsimp only [opnSThreeTwoBBA] at h2
      exact Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp h1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
  have hS21_BBA_sub : opnSTwoOne N p₀ ∪ opnSThreeTwoBBA N p₀ ⊆ opnS N p₀ := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    · dsimp only [opnSThreeTwoBBA] at h2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
  have hS21_hit : ∀ Q : Finset ℕ, Q ⊆ opnB N p₀ →
      Q.card ≤ ∑ p ∈ opnSTwoOne N p₀, ∑ q ∈ Q, (cyclotomicThreeNat p).factorization q := by
    intro Q hQB
    rw [Finset.sum_comm]
    have hc : Q.card = ∑ _q ∈ Q, 1 := by simp
    rw [hc]
    refine Finset.sum_le_sum fun q hq => ?_
    rcases Finset.mem_image.mp (hQB hq) with ⟨p, hp21, hqp⟩
    rcases opnSTwoOne_spec hN hp21 with ⟨_, _, _, _, hpr, hdec, _, _⟩
    rw [hqp] at hpr hdec
    have hv1 : 1 ≤ (cyclotomicThreeNat p).factorization q := by
      rw [hdec, Nat.factorization_mul (by decide) hpr.ne_zero, Finsupp.add_apply,
        hpr.factorization_self]; omega
    exact le_trans hv1 (Finset.single_le_sum
      (f := fun r => (cyclotomicThreeNat r).factorization q)
      (fun _ _ => Nat.zero_le _) hp21)
  have hBS_res : (opnSOneModThree N p₀ ∩ opnB N p₀).card +
      ∑ p ∈ opnSThreeTwoBBA N p₀, ∑ q ∈ BS, (cyclotomicThreeNat p).factorization q ≤
      2 * (opnSOneModThree N p₀ ∩ opnB N p₀).card := by
    have h1 := hS21_hit BS Finset.inter_subset_right
    have h2 := opn_reserve_le hN (Q := BS) hS21_BBA_sub
      (fun q hq => hL_odd q (hB_sub_L (Finset.mem_inter.mp hq).2))
    rw [Finset.sum_union hS21_BBA_disj] at h2
    have hRHS : ∑ q ∈ BS, N.factorization q = 2 * BS.card := by
      have h2' : ∀ q ∈ BS, N.factorization q = 2 := fun q hq =>
        (opnS_props hN (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).1).2.2.2.2
      rw [Finset.sum_congr rfl h2']
      simp [mul_comm]
    rw [hRHS] at h2
    have hres : BS.card +
        ∑ p ∈ opnSThreeTwoBBA N p₀, ∑ q ∈ BS, (cyclotomicThreeNat p).factorization q ≤
        2 * BS.card := by
      linarith only [h1, h2]
    exact hres
  have hp0T_disj : Disjoint ({p₀} : Finset ℕ) (opnT N p₀) :=
    Finset.disjoint_singleton_left.mpr hp₀_not_T
  have hBTp_eq : BTp = (({p₀} : Finset ℕ) ∩ opnB N p₀) ∪ (opnT N p₀ ∩ opnB N p₀) := by
    ext q
    simp only [BTp, Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => Or.inl ⟨h, h2⟩) (fun h => Or.inr ⟨h, h2⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
  have hBTp_disj : Disjoint (({p₀} : Finset ℕ) ∩ opnB N p₀) (opnT N p₀ ∩ opnB N p₀) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hp0T_disj)
  have hBTp_card : BTp.card =
      (opnT N p₀ ∩ opnB N p₀).card + (({p₀} : Finset ℕ) ∩ opnB N p₀).card := by
    rw [hBTp_eq, Finset.card_union_of_disjoint hBTp_disj, add_comm]
  have hBTp_sum : ∑ q ∈ BTp, N.factorization q =
      (∑ q ∈ opnT N p₀ ∩ opnB N p₀, N.factorization q) +
      (∑ q ∈ ({p₀} : Finset ℕ) ∩ opnB N p₀, N.factorization q) := by
    rw [hBTp_eq, Finset.sum_union hBTp_disj, add_comm]
  have hBTp_res : (opnT N p₀ ∩ opnB N p₀).card + (({p₀} : Finset ℕ) ∩ opnB N p₀).card +
      ∑ p ∈ opnSThreeTwoBBA N p₀, ∑ q ∈ BTp, (cyclotomicThreeNat p).factorization q ≤
      (∑ q ∈ opnT N p₀ ∩ opnB N p₀, N.factorization q) +
      (∑ q ∈ ({p₀} : Finset ℕ) ∩ opnB N p₀, N.factorization q) := by
    have h1 := hS21_hit BTp Finset.inter_subset_right
    rw [hBTp_card] at h1
    have h2 := opn_reserve_le hN (Q := BTp) hS21_BBA_sub
      (fun q hq => hL_odd q (hB_sub_L (Finset.mem_inter.mp hq).2))
    rw [Finset.sum_union hS21_BBA_disj, hBTp_sum] at h2
    linarith only [h1, h2]
  have hBBA_2 : 2 * (opnSThreeTwoBBA N p₀).card ≤
      4 * (∑ p ∈ opnSThreeTwoBBA N p₀, ∑ q ∈ BS, (cyclotomicThreeNat p).factorization q) +
        (∑ p ∈ opnSThreeTwoBBA N p₀, ∑ q ∈ BTp, (cyclotomicThreeNat p).factorization q) := by
    have hc : 2 * (opnSThreeTwoBBA N p₀).card = ∑ _p ∈ opnSThreeTwoBBA N p₀, 2 := by
      simp [mul_comm]
    rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hv := hBBA_val p hp
    rw [← hB_union, Finset.sum_union hBS_BTp_disj] at hv
    omega
  linarith only [hBS_res, hBTp_res, hBBA_2]

private theorem oddPerfect_master_bounds {N : ℕ} (hN : IsOddPerfect N)
    {p₀ : ℕ} (hp₀_mem : p₀ ∈ N.primeFactors) (hp₀_ne3 : p₀ ≠ 3)
    (hother : ∀ p ∈ N.primeFactors, p ≠ p₀ → Even (N.factorization p) ∧ 2 ≤ N.factorization p) :
    (¬ (3 ∣ N) →
      (1 ≤ N.factorization p₀ →
        78 * ArithmeticFunction.cardDistinctFactors N ≤
          29 * ArithmeticFunction.cardFactors N + 69) ∧
      (5 ≤ N.factorization p₀ →
        78 * ArithmeticFunction.cardDistinctFactors N + 21 ≤
          29 * ArithmeticFunction.cardFactors N)) ∧
    (3 ∣ N →
      (1 ≤ N.factorization p₀ →
        51 * ArithmeticFunction.cardDistinctFactors N ≤
          19 * ArithmeticFunction.cardFactors N + 96) ∧
      (5 ≤ N.factorization p₀ →
        51 * ArithmeticFunction.cardDistinctFactors N ≤
          19 * ArithmeticFunction.cardFactors N + 37)) := by
  have hN0 : N ≠ 0 := oddPerfect_ne_zero hN
  rcases opn_disjoint_and_cards (p₀ := p₀) hN with
    ⟨hST_disj, hp₀_not_S, hp₀_not_T, h3_not_S, h3_not_T, _, _, hd12, hu12, hc1_eq, hc2_eq⟩
  rcases opnAB_props hN hp₀_mem hp₀_ne3 hother with
    ⟨hA_card, _, hB_card, hA_sub_L, hB_sub_L, _, _, hAB_disj⟩
  rcases opn_fiber_linking_bounds hN hp₀_mem hp₀_ne3 hother with
    ⟨h22_part, h31_part, _, _, hd9, hd10, hd11⟩
  have hd8 := opn_global_multiplicity_le hN hp₀_mem hp₀_ne3 hother
  have hd_out := opn_outside_reserve_le hN hp₀_mem hp₀_ne3 hother
  have hd_B := opn_scaled_reserve_le hN hp₀_mem hp₀_ne3 hother
  have hS32_part : (opnSThreeTwoOut N p₀).card + (opnSThreeTwoBBA N p₀).card =
      (opnSThreeTwo N p₀).card :=
    Finset.card_filter_add_card_filter_not _
  have hS_card : (opnS N p₀).card =
      (opnSOneModThree N p₀).card + (opnSOne N p₀).card + (opnSTwoTwo N p₀).card +
        (opnSThreeTwo N p₀).card + (opnSFourTwo N p₀).card := by
    have hc : (opnS N p₀).card = (opnSOneModThree N p₀).card + (opnSTwoModThree N p₀).card := by
      rw [← hu12, Finset.card_union_of_disjoint hd12]
    linarith only [hc, hc2_eq]
  have hg4_split :
      (∑ q ∈ opnT N p₀ \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) +
      (∑ q ∈ opnT N p₀ ∩ opnA N p₀, N.factorization q) +
      (∑ q ∈ opnT N p₀ ∩ opnB N p₀, N.factorization q) =
      ∑ q ∈ opnT N p₀, N.factorization q :=
    sum_sdiff_add_inter (opnT N p₀) (opnA N p₀) (opnB N p₀) N.factorization hAB_disj
  have hT_ge4 : ∀ U : Finset ℕ, U ⊆ opnT N p₀ → 4 * U.card ≤ ∑ q ∈ U, N.factorization q := by
    intro U hUT
    have h4 : 4 * U.card = ∑ _q ∈ U, 4 := by simp [mul_comm]
    rw [h4]; exact Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp (hUT hq)).2.2.2
  have hd1 : 4 * (opnT N p₀ ∩ opnA N p₀).card ≤
      ∑ q ∈ opnT N p₀ ∩ opnA N p₀, N.factorization q :=
    hT_ge4 (opnT N p₀ ∩ opnA N p₀) Finset.inter_subset_left
  have hd2 : 4 * (opnT N p₀ ∩ opnB N p₀).card ≤
      ∑ q ∈ opnT N p₀ ∩ opnB N p₀, N.factorization q :=
    hT_ge4 (opnT N p₀ ∩ opnB N p₀) Finset.inter_subset_left
  have hd3 : 4 * (opnT N p₀).card ≤
      (∑ q ∈ opnT N p₀ \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) +
      4 * (opnT N p₀ ∩ opnA N p₀).card + 4 * (opnT N p₀ ∩ opnB N p₀).card := by
    have hc := card_sdiff_add_inter (opnT N p₀) (opnA N p₀) (opnB N p₀) hAB_disj
    have hg := hT_ge4 (opnT N p₀ \ (opnA N p₀ ∪ opnB N p₀)) Finset.sdiff_subset
    linarith only [hc, hg]
  have he0_split :
      (∑ q ∈ ({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) +
      (∑ q ∈ ({p₀} : Finset ℕ) ∩ opnA N p₀, N.factorization q) +
      (∑ q ∈ ({p₀} : Finset ℕ) ∩ opnB N p₀, N.factorization q) =
      N.factorization p₀ := by
    have h := sum_sdiff_add_inter ({p₀} : Finset ℕ) (opnA N p₀) (opnB N p₀)
      N.factorization hAB_disj
    simp only [Finset.sum_singleton] at h; exact h
  have hp₀_card_split :
      (({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀)).card +
      (({p₀} : Finset ℕ) ∩ opnA N p₀).card +
      (({p₀} : Finset ℕ) ∩ opnB N p₀).card = 1 := by
    have h := card_sdiff_add_inter ({p₀} : Finset ℕ) (opnA N p₀) (opnB N p₀) hAB_disj
    simp only [Finset.card_singleton] at h; exact h
  have hd6_0 :
      (({p₀} : Finset ℕ) ∩ opnA N p₀).card + (({p₀} : Finset ℕ) ∩ opnB N p₀).card ≤ 1 := by
    have hnn := Nat.zero_le (({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀)).card
    linarith only [hp₀_card_split, hnn]
  have he_bound : ∀ (c : ℕ), c ≤ N.factorization p₀ →
      c * (({p₀} : Finset ℕ) ∩ opnA N p₀).card ≤
        (∑ q ∈ ({p₀} : Finset ℕ) ∩ opnA N p₀, N.factorization q) ∧
      c * (({p₀} : Finset ℕ) ∩ opnB N p₀).card ≤
        (∑ q ∈ ({p₀} : Finset ℕ) ∩ opnB N p₀, N.factorization q) ∧
      c ≤ (∑ q ∈ ({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) +
        c * (({p₀} : Finset ℕ) ∩ opnA N p₀).card +
        c * (({p₀} : Finset ℕ) ∩ opnB N p₀).card := by
    intro c hc
    have hsub : ∀ U : Finset ℕ, U ⊆ ({p₀} : Finset ℕ) →
        c * U.card ≤ ∑ q ∈ U, N.factorization q := by
      intro U hU
      have hc' : c * U.card = ∑ _q ∈ U, c := by simp [mul_comm]
      rw [hc']; refine Finset.sum_le_sum fun q hq => ?_
      rw [Finset.mem_singleton.mp (hU hq)]; exact hc
    have h1 := hsub (({p₀} : Finset ℕ) ∩ opnA N p₀) Finset.inter_subset_left
    have h2 := hsub (({p₀} : Finset ℕ) ∩ opnB N p₀) Finset.inter_subset_left
    have h3 := hsub (({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀)) Finset.sdiff_subset
    have h3' : c ≤ (∑ q ∈ ({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀), N.factorization q) +
        c * (({p₀} : Finset ℕ) ∩ opnA N p₀).card +
        c * (({p₀} : Finset ℕ) ∩ opnB N p₀).card := by
      calc c = c * 1 := (mul_one c).symm
        _ = c * ((({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀)).card +
              (({p₀} : Finset ℕ) ∩ opnA N p₀).card +
              (({p₀} : Finset ℕ) ∩ opnB N p₀).card) := by rw [← hp₀_card_split]
        _ = c * (({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀)).card +
              c * (({p₀} : Finset ℕ) ∩ opnA N p₀).card +
              c * (({p₀} : Finset ℕ) ∩ opnB N p₀).card := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right h3 _) _
    exact ⟨h1, h2, h3'⟩
  have hpart_in_L : ∀ X : Finset ℕ, X ⊆ opnL N p₀ →
      X.card = (opnSOneModThree N p₀ ∩ X).card + (opnT N p₀ ∩ X).card +
        (({p₀} : Finset ℕ) ∩ X).card := by
    intro X hXL
    have hu : X = (opnSOneModThree N p₀ ∩ X) ∪ (opnT N p₀ ∩ X) ∪ (({p₀} : Finset ℕ) ∩ X) := by
      ext q; constructor
      · intro hq
        rcases Finset.mem_union.mp (hXL hq) with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hT
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hq⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hT, hq⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, hq⟩))
      · intro hq
        rcases Finset.mem_union.mp hq with h1 | h2
        · rcases Finset.mem_union.mp h1 with ha | hb
          · exact (Finset.mem_inter.mp ha).2
          · exact (Finset.mem_inter.mp hb).2
        · exact (Finset.mem_inter.mp h2).2
    have hda : Disjoint (opnSOneModThree N p₀ ∩ X) (opnT N p₀ ∩ X) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hST_disj (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).1
          (Finset.mem_inter.mp h2).1
    have hdb : Disjoint ((opnSOneModThree N p₀ ∩ X) ∪ (opnT N p₀ ∩ X))
        (({p₀} : Finset ℕ) ∩ X) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rw [Finset.mem_singleton.mp (Finset.mem_inter.mp h2).1] at h1
        rcases Finset.mem_union.mp h1 with ha | hb
        · exact hp₀_not_S (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).1
        · exact hp₀_not_T (Finset.mem_inter.mp hb).1
    conv_lhs => rw [hu]
    rw [Finset.card_union_of_disjoint hdb, Finset.card_union_of_disjoint hda]
  have hA_part : (opnSOne N p₀).card =
      (opnSOneModThree N p₀ ∩ opnA N p₀).card + (opnT N p₀ ∩ opnA N p₀).card +
        (({p₀} : Finset ℕ) ∩ opnA N p₀).card := by
    rw [← hA_card]; exact hpart_in_L (opnA N p₀) hA_sub_L
  have hB_part : (opnSTwoOne N p₀).card =
      (opnSOneModThree N p₀ ∩ opnB N p₀).card + (opnT N p₀ ∩ opnB N p₀).card +
        (({p₀} : Finset ℕ) ∩ opnB N p₀).card := by
    rw [← hB_card]; exact hpart_in_L (opnB N p₀) hB_sub_L
  constructor
  · intro hnot3
    have h3_not_pf : 3 ∉ N.primeFactors := fun h => hnot3 (Nat.dvd_of_mem_primeFactors h)
    have hpf_union : (insert p₀ (opnS N p₀)) ∪ opnT N p₀ = N.primeFactors := by
      ext p; constructor
      · intro hp
        rcases Finset.mem_union.mp hp with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hS
          · exact hp₀_mem
          · exact (Finset.mem_filter.mp hS).1
        · exact (Finset.mem_filter.mp h2).1
      · intro hp
        have hne3 : p ≠ 3 := fun h => h3_not_pf (h ▸ hp)
        by_cases hp0 : p = p₀
        · subst hp0; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · rcases hother p hp hp0 with ⟨hev, _⟩
          by_cases hv2 : N.factorization p = 2
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hp, hp0, hne3, hv2⟩))
          · rcases hev with ⟨k, hk⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hp0, hne3, by omega⟩)
    have hd_p0ST : Disjoint (insert p₀ (opnS N p₀)) (opnT N p₀) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_insert.mp h1 with rfl | hS
        · exact hp₀_not_T h2
        · exact Finset.disjoint_left.mp hST_disj hS h2
    have hom_eq : ω N = 1 + (opnS N p₀).card + (opnT N p₀).card := by
      rw [cardDistinctFactors_eq_card_primeFactors, ← hpf_union,
        Finset.card_union_of_disjoint hd_p0ST, Finset.card_insert_of_notMem hp₀_not_S, add_comm 1]
    have hOm_eq : Ω N = N.factorization p₀ + 2 * (opnS N p₀).card +
        ∑ q ∈ opnT N p₀, N.factorization q := by
      rw [cardFactors_eq_sum_primeFactors, ← hpf_union,
        Finset.sum_union hd_p0ST, Finset.sum_insert hp₀_not_S]
      have hS_sum : ∑ p ∈ opnS N p₀, N.factorization p = 2 * (opnS N p₀).card := by
        rw [Finset.sum_congr rfl fun p hp => (opnS_props hN hp).2.2.2.2]
        simp [mul_comm]
      rw [hS_sum]
    have hS1mod3_0 : (opnSOneModThree N p₀).card = 0 := by
      have hres3 := opn_reserve_le hN (U := opnSOneModThree N p₀) (Q := {3})
        (Finset.filter_subset _ _)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact ⟨by decide, by decide⟩)
      rw [Finset.sum_singleton, Nat.factorization_eq_zero_of_not_dvd hnot3] at hres3
      have hge : (opnSOneModThree N p₀).card ≤ ∑ p ∈ opnSOneModThree N p₀,
          ∑ q ∈ ({3} : Finset ℕ), (cyclotomicThreeNat p).factorization q := by
        have hc : (opnSOneModThree N p₀).card = ∑ _p ∈ opnSOneModThree N p₀, 1 := by simp
        rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.sum_singleton,
          (cyclotomicThreeNat_three_val_of_mod_one (Finset.mem_filter.mp hp).2).1]
      exact Nat.eq_zero_of_le_zero (le_trans hge hres3)
    have hS1S_0 : (opnSOneModThree N p₀ ∩ opnA N p₀).card = 0 := by
      have hle := Finset.card_le_card
        (Finset.inter_subset_left (s₁ := opnSOneModThree N p₀) (s₂ := opnA N p₀))
      rw [hS1mod3_0] at hle
      exact Nat.eq_zero_of_le_zero hle
    rcases eq_zero_of_sum_three_zero (hc1_eq.symm.trans hS1mod3_0) with
      ⟨hS21_0, hS31_0, hS41_0⟩
    rcases eq_zero_of_sum_three_zero (hB_part.symm.trans hS21_0) with
      ⟨hS21S_0, hS21T_0, hS210_0⟩
    rcases Nat.add_eq_zero_iff.mp (h31_part.trans hS31_0) with ⟨hS31W_0, hS31N_0⟩
    have hgB_0 : ∑ q ∈ opnT N p₀ ∩ opnB N p₀, N.factorization q = 0 := by
      have h0 : opnT N p₀ ∩ opnB N p₀ = ∅ := Finset.card_eq_zero.mp hS21T_0
      rw [h0]; simp
    have heB_0 : ∑ q ∈ ({p₀} : Finset ℕ) ∩ opnB N p₀, N.factorization q = 0 := by
      have h0 : ({p₀} : Finset ℕ) ∩ opnB N p₀ = ∅ := Finset.card_eq_zero.mp hS210_0
      rw [h0]; simp
    have hBBA_0 : (opnSThreeTwoBBA N p₀).card = 0 := by
      have hle : 2 * (opnSThreeTwoBBA N p₀).card ≤ 0 := by
        linarith only [hd_B, hS21T_0, hS210_0, hS21S_0, hgB_0, heB_0]
      omega
    have h22N_nn := Nat.zero_le (opnSTwoTwoN N p₀).card
    have hfarkas := farkas_not_dvd_three
      (Om := Ω N) (om := ω N)
      (gA := ∑ q ∈ opnT N p₀ ∩ opnA N p₀, N.factorization q)
      (gTr := ∑ q ∈ opnT N p₀ \ (opnA N p₀ ∪ opnB N p₀), N.factorization q)
      (eA := ∑ q ∈ ({p₀} : Finset ℕ) ∩ opnA N p₀, N.factorization q)
      (er := ∑ q ∈ ({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀), N.factorization q)
      (T := (opnT N p₀).card)
      (S1T := (opnT N p₀ ∩ opnA N p₀).card)
      (S10 := (({p₀} : Finset ℕ) ∩ opnA N p₀).card)
      (S22 := (opnSTwoTwo N p₀).card)
      (S32 := (opnSThreeTwo N p₀).card)
      (S42 := (opnSFourTwo N p₀).card)
      (by linarith only [hom_eq, hS_card, hS1mod3_0, hA_part, hS1S_0])
      (by linarith only [hOm_eq, he0_split, heB_0, hS_card, hS1mod3_0, hA_part, hS1S_0,
        hg4_split, hgB_0])
      hd1
      (by linarith only [hd3, hS21T_0])
      (by linarith only [hd6_0, hS210_0])
      (by linarith only [hd8, hA_part, hS1S_0, hS21_0, hS41_0, hg4_split, hgB_0,
        he0_split, heB_0])
      (by linarith only [hd9, hA_part, hS1S_0, hS21_0, hS1mod3_0])
      (by linarith only [hd_out, h22_part, h22N_nn, hS31W_0, hS31N_0, hS1S_0, hS21S_0,
        hS1mod3_0, hS32_part, hBBA_0])
    constructor
    · intro h1
      rcases he_bound 1 h1 with ⟨hc3, _, hc4⟩
      simp only [one_mul] at hc3 hc4
      exact hfarkas.1 hc3 (by linarith only [hc4, hS210_0])
    · intro h5
      rcases he_bound 5 h5 with ⟨hc3, _, hc4⟩
      exact hfarkas.2 hc3 (by linarith only [hc4, hS210_0])
  · intro hdvd3
    have h3_mem : 3 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, hdvd3, hN0⟩
    have hpf_union : (insert p₀ (insert 3 (opnS N p₀))) ∪ opnT N p₀ = N.primeFactors := by
      ext p; constructor
      · intro hp
        rcases Finset.mem_union.mp hp with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h3S'
          · exact hp₀_mem
          · rcases Finset.mem_insert.mp h3S' with rfl | hS
            · exact h3_mem
            · exact (Finset.mem_filter.mp hS).1
        · exact (Finset.mem_filter.mp h2).1
      · intro hp
        by_cases hp0 : p = p₀
        · subst hp0; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · by_cases hp3 : p = 3
          · subst hp3
            exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rcases hother p hp hp0 with ⟨hev, _⟩
            by_cases hv2 : N.factorization p = 2
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, hp0, hp3, hv2⟩)))
            · rcases hev with ⟨k, hk⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hp0, hp3, by omega⟩)
    have hp₀_not_3S : p₀ ∉ insert 3 (opnS N p₀) := by
      intro h
      rcases Finset.mem_insert.mp h with h03 | hS
      · exact hp₀_ne3 h03
      · exact hp₀_not_S hS
    have hd_03ST : Disjoint (insert p₀ (insert 3 (opnS N p₀))) (opnT N p₀) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_insert.mp h1 with rfl | h3S'
        · exact hp₀_not_T h2
        · rcases Finset.mem_insert.mp h3S' with rfl | hS
          · exact h3_not_T h2
          · exact Finset.disjoint_left.mp hST_disj hS h2
    have hom_eq : ω N = 2 + (opnS N p₀).card + (opnT N p₀).card := by
      rw [cardDistinctFactors_eq_card_primeFactors, ← hpf_union,
        Finset.card_union_of_disjoint hd_03ST, Finset.card_insert_of_notMem hp₀_not_3S,
        Finset.card_insert_of_notMem h3_not_S]
      ring
    have hOm_eq : Ω N = N.factorization p₀ + N.factorization 3 +
        2 * (opnS N p₀).card + ∑ q ∈ opnT N p₀, N.factorization q := by
      rw [cardFactors_eq_sum_primeFactors, ← hpf_union,
        Finset.sum_union hd_03ST, Finset.sum_insert hp₀_not_3S, Finset.sum_insert h3_not_S]
      have hS_sum : ∑ p ∈ opnS N p₀, N.factorization p = 2 * (opnS N p₀).card := by
        rw [Finset.sum_congr rfl fun p hp => (opnS_props hN hp).2.2.2.2]
        simp [mul_comm]
      rw [hS_sum]
      ring
    have hd7 : (opnSOneModThree N p₀).card ≤ N.factorization 3 := by
      have hres3 := opn_reserve_le hN (U := opnSOneModThree N p₀) (Q := {3})
        (Finset.filter_subset _ _)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact ⟨by decide, by decide⟩)
      rw [Finset.sum_singleton] at hres3
      have hge : (opnSOneModThree N p₀).card ≤ ∑ p ∈ opnSOneModThree N p₀,
          ∑ q ∈ ({3} : Finset ℕ), (cyclotomicThreeNat p).factorization q := by
        have hc : (opnSOneModThree N p₀).card = ∑ _p ∈ opnSOneModThree N p₀, 1 := by simp
        rw [hc]; refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.sum_singleton,
          (cyclotomicThreeNat_three_val_of_mod_one (Finset.mem_filter.mp hp).2).1]
      exact le_trans hge hres3
    have hS1m_eq : (opnSOneModThree N p₀).card =
        (opnSOneModThree N p₀ ∩ opnB N p₀).card + (opnT N p₀ ∩ opnB N p₀).card +
        (({p₀} : Finset ℕ) ∩ opnB N p₀).card + (opnSThreeOneW N p₀).card +
        (opnSThreeOneN N p₀).card + (opnSFourOne N p₀).card := by
      linarith only [hc1_eq, hB_part, h31_part]
    have hfarkas := farkas_dvd_three
      (Om := Ω N) (om := ω N) (f3 := N.factorization 3)
      (gA := ∑ q ∈ opnT N p₀ ∩ opnA N p₀, N.factorization q)
      (gB := ∑ q ∈ opnT N p₀ ∩ opnB N p₀, N.factorization q)
      (gTr := ∑ q ∈ opnT N p₀ \ (opnA N p₀ ∪ opnB N p₀), N.factorization q)
      (eA := ∑ q ∈ ({p₀} : Finset ℕ) ∩ opnA N p₀, N.factorization q)
      (eB := ∑ q ∈ ({p₀} : Finset ℕ) ∩ opnB N p₀, N.factorization q)
      (er := ∑ q ∈ ({p₀} : Finset ℕ) \ (opnA N p₀ ∪ opnB N p₀), N.factorization q)
      (T := (opnT N p₀).card)
      (S1S := (opnSOneModThree N p₀ ∩ opnA N p₀).card)
      (S1T := (opnT N p₀ ∩ opnA N p₀).card)
      (S10 := (({p₀} : Finset ℕ) ∩ opnA N p₀).card)
      (S21S := (opnSOneModThree N p₀ ∩ opnB N p₀).card)
      (S21T := (opnT N p₀ ∩ opnB N p₀).card)
      (S210 := (({p₀} : Finset ℕ) ∩ opnB N p₀).card)
      (S22W := (opnSTwoTwoW N p₀).card) (S22N := (opnSTwoTwoN N p₀).card)
      (S31W := (opnSThreeOneW N p₀).card) (S31N := (opnSThreeOneN N p₀).card)
      (S32out := (opnSThreeTwoOut N p₀).card) (S32BBA := (opnSThreeTwoBBA N p₀).card)
      (S41 := (opnSFourOne N p₀).card) (S42 := (opnSFourTwo N p₀).card)
      (by linarith only [hom_eq, hS_card, hS1m_eq, hA_part, h22_part, hS32_part])
      (by linarith only [hOm_eq, he0_split, hS_card, hS1m_eq, hA_part, h22_part,
        hS32_part, hg4_split])
      hd1 hd2 hd3 hd6_0
      (by linarith only [hd7, hS1m_eq])
      (by linarith only [hd8, hA_part, h22_part, hS32_part, hg4_split, he0_split, hB_part])
      (by linarith only [hd9, hA_part, hB_part, h22_part, hS1m_eq])
      (by linarith only [hd10, hA_part, hB_part, hS1m_eq])
      (by linarith only [hd11, hA_part, hB_part, h22_part, h31_part, hS1m_eq])
      (by linarith only [hd_out, hS1m_eq])
      hd_B
    constructor
    · intro h1
      rcases he_bound 1 h1 with ⟨hd4, hd5, hd6⟩
      simp only [one_mul] at hd4 hd5 hd6
      exact hfarkas.1 hd4 hd5 hd6
    · intro h5
      rcases he_bound 5 h5 with ⟨hd4, hd5, hd6⟩
      exact hfarkas.2 hd4 hd5 hd6

/-! ## Public world-record linear multiplicity theorems -/

/-- **`3 ∤ N` Linear Multiplicity Bound**: every odd perfect number `N` not divisible by `3`
satisfies `78 * ω(N) ≤ 29 * Ω(N) + 69`, improving Clayton and Hansen's `(51 / 19) ω(N) - 46 / 19`
both in slope (`78 / 29 > 51 / 19`) and constant term (`69 / 29 < 46 / 19`). -/
theorem odd_perfect_not_dvd_three_multiplicity_bound_proof {N : ℕ}
    (hN : IsOddPerfect N) (hnot_three : ¬ (3 ∣ N)) :
    78 * ArithmeticFunction.cardDistinctFactors N ≤
      29 * ArithmeticFunction.cardFactors N + 69 := by
  rcases euler_odd_perfect_form hN with ⟨p₀, hp₀_mem, _, _, hexp_mod, hp₀_ne3, hother⟩
  have he₀_pos : 1 ≤ N.factorization p₀ := by omega
  exact ((oddPerfect_master_bounds hN hp₀_mem hp₀_ne3 hother).1 hnot_three).1 he₀_pos

/-- **`3 ∤ N` Non-Unit Euler-Exponent Bound**: if `N` is an odd perfect number with `3 ∤ N` and its
Euler prime `p₀` has exponent `> 1` (hence `≥ 5`), then `78 * ω(N) + 21 ≤ 29 * Ω(N)`. -/
theorem odd_perfect_not_dvd_three_nonunit_euler_bound_proof {N : ℕ}
    (hN : IsOddPerfect N) (hnot_three : ¬ (3 ∣ N))
    (hnonunit : ∀ p₀ ∈ N.primeFactors, Odd (N.factorization p₀) → 1 < N.factorization p₀) :
    78 * ArithmeticFunction.cardDistinctFactors N + 21 ≤
      29 * ArithmeticFunction.cardFactors N := by
  rcases euler_odd_perfect_form hN with ⟨p₀, hp₀_mem, _, _, hexp_mod, hp₀_ne3, hother⟩
  have hodd_e : Odd (N.factorization p₀) := by rw [Nat.odd_iff]; omega
  have hgt1 : 1 < N.factorization p₀ := hnonunit p₀ hp₀_mem hodd_e
  have he₀_ge5 : 5 ≤ N.factorization p₀ := by omega
  exact ((oddPerfect_master_bounds hN hp₀_mem hp₀_ne3 hother).1 hnot_three).2 he₀_ge5

/-- **Unconditional General Linear Multiplicity Bound**: every odd perfect number `N` satisfies
`51 * ω(N) ≤ 19 * Ω(N) + 96`, improving Clayton and Hansen's `(99 / 37) ω(N) - 187 / 37` both in
slope (`51 / 19 > 99 / 37`) and constant term (`96 / 19 < 187 / 37`). -/
theorem odd_perfect_multiplicity_bound_proof {N : ℕ} (hN : IsOddPerfect N) :
    51 * ArithmeticFunction.cardDistinctFactors N ≤
      19 * ArithmeticFunction.cardFactors N + 96 := by
  rcases euler_odd_perfect_form hN with ⟨p₀, hp₀_mem, _, _, hexp_mod, hp₀_ne3, hother⟩
  have he₀_pos : 1 ≤ N.factorization p₀ := by omega
  have hmaster := oddPerfect_master_bounds hN hp₀_mem hp₀_ne3 hother
  by_cases hdvd3 : 3 ∣ N
  · exact (hmaster.2 hdvd3).1 he₀_pos
  · have hno3 := (hmaster.1 hdvd3).1 he₀_pos
    omega

/-- **General Non-Unit Euler-Exponent Bound**: if `N` is an odd perfect number whose Euler prime
`p₀` has exponent `> 1` (hence `≥ 5`), then `51 * ω(N) ≤ 19 * Ω(N) + 37`. -/
theorem odd_perfect_nonunit_euler_bound_proof {N : ℕ} (hN : IsOddPerfect N)
    (hnonunit : ∀ p₀ ∈ N.primeFactors, Odd (N.factorization p₀) → 1 < N.factorization p₀) :
    51 * ArithmeticFunction.cardDistinctFactors N ≤
      19 * ArithmeticFunction.cardFactors N + 37 := by
  rcases euler_odd_perfect_form hN with ⟨p₀, hp₀_mem, _, _, hexp_mod, hp₀_ne3, hother⟩
  have hodd_e : Odd (N.factorization p₀) := by rw [Nat.odd_iff]; omega
  have hgt1 : 1 < N.factorization p₀ := hnonunit p₀ hp₀_mem hodd_e
  have he₀_ge5 : 5 ≤ N.factorization p₀ := by omega
  have hmaster := oddPerfect_master_bounds hN hp₀_mem hp₀_ne3 hother
  by_cases hdvd3 : 3 ∣ N
  · exact (hmaster.2 hdvd3).2 he₀_ge5
  · have hno3 := (hmaster.1 hdvd3).2 he₀_ge5
    omega

/-- Rational-slope formulation of `odd_perfect_multiplicity_bound`:
`(51 / 19 : ℚ) * ω(N) - 96 / 19 ≤ Ω(N)`. -/
theorem odd_perfect_multiplicity_rat_bound_proof {N : ℕ} (hN : IsOddPerfect N) :
    (51 : ℚ) / 19 * (ArithmeticFunction.cardDistinctFactors N : ℚ) - 96 / 19 ≤
      (ArithmeticFunction.cardFactors N : ℚ) := by
  have hnat := odd_perfect_multiplicity_bound_proof hN
  have hrat : ((51 * ArithmeticFunction.cardDistinctFactors N : ℕ) : ℚ) ≤
      ((19 * ArithmeticFunction.cardFactors N + 96 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hrat
  linarith

/-- Rational-slope formulation of `odd_perfect_not_dvd_three_multiplicity_bound`:
`(78 / 29 : ℚ) * ω(N) - 69 / 29 ≤ Ω(N)`. -/
theorem odd_perfect_not_dvd_three_rat_bound_proof {N : ℕ}
    (hN : IsOddPerfect N) (hnot_three : ¬ (3 ∣ N)) :
    (78 : ℚ) / 29 * (ArithmeticFunction.cardDistinctFactors N : ℚ) - 69 / 29 ≤
      (ArithmeticFunction.cardFactors N : ℚ) := by
  have hnat := odd_perfect_not_dvd_three_multiplicity_bound_proof hN hnot_three
  have hrat : ((78 * ArithmeticFunction.cardDistinctFactors N : ℕ) : ℚ) ≤
      ((29 * ArithmeticFunction.cardFactors N + 69 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hrat
  linarith

/-- Strict pointwise dominance over Clayton–Hansen (2023) Theorem 1.1 (`99/37 · w - 187/37`) for
every `w ≥ 0`. -/
theorem odd_perfect_strictly_improves_clayton_hansen_proof (w : ℚ) (hw : 0 ≤ w) :
    (99 : ℚ) / 37 * w - 187 / 37 < (51 : ℚ) / 19 * w - 96 / 19 := by
  linarith

/-- Strict pointwise dominance over Clayton–Hansen (2023) Theorem 1.2 (`51/19 · w - 46/19`) for
every `w ≥ 0`. -/
theorem odd_perfect_not_dvd_three_strictly_improves_clayton_hansen_proof (w : ℚ) (hw : 0 ≤ w) :
    (51 : ℚ) / 19 * w - 46 / 19 < (78 : ℚ) / 29 * w - 69 / 29 := by
  linarith

end TruthMines.Results.OddPerfectPrimeMultiplicity
