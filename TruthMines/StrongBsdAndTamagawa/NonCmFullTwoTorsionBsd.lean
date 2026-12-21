module

public import TruthMines.StrongBsdAndTamagawa.ArchimedeanBsdAssembly
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Full-Rational-`2`-Torsion Semistable Strong BSD at `2`, All-Places Decomposition, Split-Conductor Halving Obstruction, and the `X₀(21)` (`21a1`) Quadratic Twist Family

Establishes the local-at-`p` Strong Birch–Swinnerton-Dyer decomposition
(`BSD(W) ↔ BSD(W/ℚ, ∞) ∧ ∀ p, BSD(W/ℚ, p)`), proves the universal split-conductor `2`-torsion
halving obstruction explaining why split-conductor `2`-part twist criteria fail in the full rational
`2`-torsion setting (`E(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ`, Banwait & Huang, *Res. Number Theory* 2026,
`arXiv:2601.16044v3`, Theorem 2.14, Remark 2.15, and §2.7), and builds the archimedean, minimal-model
isomorphism, and finite-field `2`-Sylow engine for the semistable modular curve `X₀(21)`
(`Cremona 21a1 : y² + x y = x³ - 4 x - 1`, conductor `N = 21 < 46`) and its infinite non-CM
semistable full-rational-`2`-torsion quadratic twist family `x021TwistMin q`
(`y² + x y = x³ + ((q - 1) / 4) x² - 4 q² x - q³`, every prime `q ≡ 5, 17, 41 (mod 84)`) (`0 sorry`):

* **Section 1 (`primaryTorsionSubgroup`, `shaPrimary`, `StrongBsdAtPrime`, & Theorem A)**:
  Proves primary Bezout decomposition of arbitrary torsion abelian groups
  (`finite_and_card_eq_finprod_primary_of_forall_isOfFinAddOrder`) and the unconditional all-places
  Strong BSD equivalence (`strongBsdFor_iff_analyticBsdData_and_forall_strongBsdAtPrime`,
  formalizing Proposition 2.4 of `arXiv:2601.16044v3` without pre-assuming
  `Finite (ellipticTateShafarevich W)`).
* **Section 2 (`splitCubicCurve`, `exists_two_nsmul_eq_splitCubicRootPt₁_iff`, & Theorem B)**:
  Proves the exact characteristic-`≠ 2` `2`-torsion halving criterion on `y² = (x - e₁)(x - e₂)(x - e₃)`
  and the universal split-conductor halving theorem
  (`eight_dvd_card_splitCubicCurve_of_split_odd_primes`).
* **Section 3 (`x021MinCurve`, `x021TwistMin`, `x021TwistCubic`, Non-CM `j = 7189057 / 3969`,
  `infinite_primes_x021_admissible`, `padicValNat_two_card_x021MinCurve_zmod_eq_three`, &
  `realPeriod_x021TwistMin_eq`)**:
  Establishes the isomorphism `x021CubicToMinChange • x021TwistCubic q = x021TwistMin q`,
  non-integrality of `j(x021TwistMin q) = 7189057 / 3969 ∉ ℤ` (certifying non-CM across all `q ≥ 1`),
  infinitude of primes `q ≡ 5, 17, 41 (mod 84)`, exact `2`-Sylow order
  `padicValNat 2 #(21a1)(𝔽_q) = 3` whenever `q ≡ 5, 17, 41 (mod 84)`, and exact archimedean period
  scaling `realPeriod (x021TwistMin q) = realPeriod x021MinCurve / √q`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex UpperHalfPlane MeasureTheory
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Real
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Torsion Primary Decomposition, `StrongBsdAtPrime`, and All-Places Equivalence -/

section AllPlacesStrongBsdEquivalence

/-- The `p`-primary torsion subgroup `A[p^∞] = {a ∈ A | ∃ k : ℕ, (p ^ k) • a = 0}` of an additive
abelian group `A`. -/
def primaryTorsionSubgroup (A : Type*) [AddCommGroup A] (p : ℕ) : AddSubgroup A where
  carrier := {a : A | ∃ k : ℕ, (p ^ k) • a = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro a b ⟨ka, ha⟩ ⟨kb, hb⟩
    refine ⟨ka + kb, ?_⟩
    have ha0 : (p ^ (ka + kb)) • a = 0 := by
      rw [pow_add, mul_comm (p ^ ka) (p ^ kb), mul_smul, ha, smul_zero]
    have hb0 : (p ^ (ka + kb)) • b = 0 := by
      rw [pow_add, mul_smul, hb, smul_zero]
    rw [smul_add, ha0, hb0, add_zero]
  neg_mem' := by
    rintro a ⟨k, ha⟩
    exact ⟨k, by rw [smul_neg, ha, neg_zero]⟩

/-- Every element of a finite `p`-primary torsion subgroup (`p` prime) has order dividing a power
of `p`, so `Nat.card (primaryTorsionSubgroup A p) = p ^ padicValNat p (Nat.card (primaryTorsionSubgroup A p))`. -/
theorem card_primaryTorsionSubgroup_eq_pow_padicValNat (A : Type*) [AddCommGroup A]
    (p : ℕ) [hp : Fact p.Prime] [Finite (primaryTorsionSubgroup A p)] :
    Nat.card (primaryTorsionSubgroup A p) =
      p ^ padicValNat p (Nat.card (primaryTorsionSubgroup A p)) := by
  let _ : Fintype (primaryTorsionSubgroup A p) := Fintype.ofFinite _
  set N := Nat.card (primaryTorsionSubgroup A p)
  have hN_pos : 0 < N := Nat.card_pos
  have honly_p : ∀ q : ℕ, q.Prime → q ∣ N → q = p := by
    intro q hq hqN
    let _ : Fact q.Prime := ⟨hq⟩
    have hqN' : q ∣ Fintype.card (primaryTorsionSubgroup A p) := by
      have hcard_eq : N = Fintype.card (primaryTorsionSubgroup A p) := Nat.card_eq_fintype_card
      rwa [← hcard_eq]
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := primaryTorsionSubgroup A p) q hqN'
    obtain ⟨k, hk⟩ := x.2
    have hxk : (p ^ k) • x = 0 := Subtype.ext hk
    have hdvd : q ∣ p ^ k := by
      rw [← hx]
      exact addOrderOf_dvd_of_nsmul_eq_zero hxk
    exact (hp.1.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one
  have hcop : N / p ^ padicValNat p N = 1 := by
    by_contra hne1
    have hpos_div : 0 < N / p ^ padicValNat p N :=
      Nat.div_pos (Nat.le_of_dvd hN_pos pow_padicValNat_dvd) (pow_pos hp.1.pos _)
    let q := (N / p ^ padicValNat p N).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hne1
    have hq_dvd_div : q ∣ N / p ^ padicValNat p N := Nat.minFac_dvd _
    have hq_dvd_N : q ∣ N :=
      dvd_trans hq_dvd_div ⟨p ^ padicValNat p N, (Nat.div_mul_cancel pow_padicValNat_dvd).symm⟩
    have hqp : q = p := honly_p q hq_prime hq_dvd_N
    rw [hqp] at hq_dvd_div
    obtain ⟨t, ht⟩ := hq_dvd_div
    have hmul : p ^ (padicValNat p N + 1) ∣ N := by
      refine ⟨t, ?_⟩
      have h1 := (Nat.div_mul_cancel (pow_padicValNat_dvd (p := p) (n := N))).symm
      rw [ht] at h1
      linarith [show p * t * p ^ padicValNat p N = p ^ (padicValNat p N + 1) * t by ring]
    exact absurd (padicValNat_dvd_iff_le hN_pos.ne' |>.mp hmul) (by omega)
  have hmul := Nat.div_mul_cancel (pow_padicValNat_dvd (p := p) (n := N))
  rw [hcop, one_mul] at hmul
  exact hmul.symm

/-- If `Finite (primaryTorsionSubgroup A p)` (`p` prime), then `primaryTorsionSubgroup A p = ⊥`
if and only if `padicValNat p (Nat.card (primaryTorsionSubgroup A p)) = 0`. -/
theorem primaryTorsionSubgroup_eq_bot_iff_padicValNat_eq_zero (A : Type*) [AddCommGroup A]
    (p : ℕ) [hp : Fact p.Prime] [Finite (primaryTorsionSubgroup A p)] :
    primaryTorsionSubgroup A p = ⊥ ↔
      padicValNat p (Nat.card (primaryTorsionSubgroup A p)) = 0 := by
  constructor
  · intro hbot
    have hcard1 : Nat.card (primaryTorsionSubgroup A p) = 1 := by
      rw [hbot]
      exact Nat.card_unique
    rw [hcard1, padicValNat_one_right]
  · intro hv0
    have hcard1 : Nat.card (primaryTorsionSubgroup A p) = 1 := by
      rw [card_primaryTorsionSubgroup_eq_pow_padicValNat A p, hv0, pow_zero]
    have hsub : Subsingleton (primaryTorsionSubgroup A p) :=
      (Nat.card_eq_one_iff_unique.mp hcard1).1
    ext a
    rw [AddSubgroup.mem_bot]
    constructor
    · intro ha
      have hEq : (⟨a, ha⟩ : primaryTorsionSubgroup A p) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val hEq
    · rintro rfl
      exact (primaryTorsionSubgroup A p).zero_mem

/-- **Unconditional Finiteness and Primary Cardinality Formula for Torsion Abelian Groups**:
If every element of an additive abelian group `A` has finite order (`∀ a : A, IsOfFinAddOrder a`),
every `p`-primary subgroup `A[p^∞]` is finite, and `padicValNat p #(A[p^∞]) = 0` outside a finite
set of primes `p`, then `A` itself is finite, `#A = ∏ᶠ p : Nat.Primes, #(A[p^∞])`, and
`padicValNat p (#A) = padicValNat p #(A[p^∞])` for every prime `p`. -/
theorem finite_and_card_eq_finprod_primary_of_forall_isOfFinAddOrder
    (A : Type*) [AddCommGroup A]
    (htors : ∀ a : A, IsOfFinAddOrder a)
    (hfin : ∀ (p : ℕ), p.Prime → Finite (primaryTorsionSubgroup A p))
    (hsupp : {p : Nat.Primes |
      @padicValNat p.1 (Nat.card (primaryTorsionSubgroup A p.1)) ≠ 0}.Finite) :
    Finite A ∧
      Nat.card A = (∏ᶠ p : Nat.Primes, Nat.card (primaryTorsionSubgroup A p.1)) ∧
      ∀ (p : ℕ) [Fact p.Prime],
        padicValNat p (Nat.card A) = padicValNat p (Nat.card (primaryTorsionSubgroup A p)) := by
  classical
  let S : Finset Nat.Primes := hsupp.toFinset
  have hbot_outside : ∀ q : Nat.Primes, q ∉ S → primaryTorsionSubgroup A q.1 = ⊥ := by
    intro q hqS
    let _ : Fact q.1.Prime := ⟨q.2⟩
    have _ : Finite (primaryTorsionSubgroup A q.1) := hfin q.1 q.2
    have hv0 : padicValNat q.1 (Nat.card (primaryTorsionSubgroup A q.1)) = 0 := by
      by_contra hne
      exact hqS (hsupp.mem_toFinset.mpr hne)
    exact (primaryTorsionSubgroup_eq_bot_iff_padicValNat_eq_zero A q.1).mpr hv0
  let sumHom : (∀ q : S, primaryTorsionSubgroup A q.1.1) →+ A :=
    { toFun := fun b ↦ ∑ q : S, (b q).1
      map_zero' := by simp
      map_add' := fun b₁ b₂ ↦ by simp [Finset.sum_add_distrib] }
  -- Injectivity via prime-power coprimality Bezout annihilation.
  have hinj : Function.Injective sumHom := by
    intro b₁ b₂ hEq
    rw [← sub_eq_zero, ← map_sub] at hEq
    suffices h0 : ∀ b : (∀ q : S, primaryTorsionSubgroup A q.1.1), sumHom b = 0 → b = 0 by
      exact sub_eq_zero.mp (h0 (b₁ - b₂) hEq)
    intro b hb0
    funext q₀
    obtain ⟨k₀, hk₀⟩ := (b q₀).2
    choose k_fn hk_fn using fun q : S ↦ (b q).2
    let M : ℕ := ∏ q ∈ Finset.univ.erase q₀, q.1.1 ^ k_fn q
    have hM_kill_other : ∀ q ∈ Finset.univ.erase q₀, M • (b q).1 = 0 := by
      intro q hq
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r : S ↦ r.1.1 ^ k_fn r) hq
      change (∏ r ∈ Finset.univ.erase q₀, r.1.1 ^ k_fn r) • (b q).1 = 0
      rw [hc, mul_comm, mul_smul, hk_fn q, smul_zero]
    have hM_sum : M • sumHom b = M • (b q₀).1 := by
      change M • (∑ q : S, (b q).1) = M • (b q₀).1
      rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
      have hrest : (∑ q ∈ Finset.univ.erase q₀, M • (b q).1) = 0 :=
        Finset.sum_eq_zero hM_kill_other
      rw [hrest, add_zero]
    have hM_b₀ : M • (b q₀).1 = 0 := by
      rw [← hM_sum, hb0, smul_zero]
    have hcop : Nat.Coprime (q₀.1.1 ^ k₀) M := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne_sub : q ≠ q₀ := Finset.ne_of_mem_erase hq
      have hne_nat : q.1.1 ≠ q₀.1.1 := fun h ↦ hne_sub (Subtype.ext (Subtype.ext h))
      exact ((q₀.1.2.coprime_iff_not_dvd.mpr fun hdvd ↦
        hne_nat ((q.1.2.eq_one_or_self_of_dvd q₀.1.1 hdvd).resolve_left q₀.1.2.ne_one).symm).pow_left
        k₀).pow_right (k_fn q)
    have hbez := Nat.gcd_eq_gcd_ab (q₀.1.1 ^ k₀) M
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    apply Subtype.ext
    change (b q₀).1 = 0
    calc (b q₀).1 = (1 : ℤ) • (b q₀).1 := (one_zsmul _).symm
      _ = ((q₀.1.1 ^ k₀ : ℕ) * Nat.gcdA (q₀.1.1 ^ k₀) M +
            (M : ℕ) * Nat.gcdB (q₀.1.1 ^ k₀) M) • (b q₀).1 := by rw [← hbez]
      _ = Nat.gcdA (q₀.1.1 ^ k₀) M • ((q₀.1.1 ^ k₀) • (b q₀).1) +
            Nat.gcdB (q₀.1.1 ^ k₀) M • (M • (b q₀).1) := by
            rw [add_zsmul, mul_comm ((q₀.1.1 ^ k₀ : ℕ) : ℤ), mul_zsmul, natCast_zsmul,
              mul_comm ((M : ℕ) : ℤ), mul_zsmul, natCast_zsmul]
      _ = 0 := by rw [hk₀, hM_b₀, smul_zero, smul_zero, add_zero]
  -- Surjectivity by strong induction on an annihilating positive integer `n` (`n • a = 0`).
  have hsurj : Function.Surjective sumHom := by
    have hind : ∀ n : ℕ, 0 < n → ∀ a : A, n • a = 0 → ∃ b, sumHom b = a := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn_pos a hna
        by_cases hn1 : n = 1
        · subst hn1
          rw [one_nsmul] at hna
          exact ⟨0, by rw [map_zero, hna]⟩
        · let p := n.minFac
          have hp : p.Prime := Nat.minFac_prime hn1
          let _ : Fact p.Prime := ⟨hp⟩
          let k := padicValNat p n
          have hp_dvd : p ∣ n := Nat.minFac_dvd n
          have hk_pos : 0 < k := by
            have hne0 : k ≠ 0 :=
              (padicValNat.eq_zero_iff.not.mpr (by push Not; exact ⟨hp.ne_one, hn_pos.ne', hp_dvd⟩))
            omega
          have hpk_dvd : p ^ k ∣ n := pow_padicValNat_dvd
          let m := n / p ^ k
          have hnm : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
          have hm_pos : 0 < m := by
            refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
            have h0 : p ^ k * 0 = n := hm0 ▸ hnm
            rw [mul_zero] at h0
            exact hn_pos.ne' h0.symm
          have hm_lt : m < n := by
            have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
            nlinarith
          have hp_not_dvd_m : ¬ p ∣ m := by
            rintro ⟨t, ht⟩
            have hmul : p ^ (k + 1) ∣ n := ⟨t, by rw [← hnm, ht]; ring⟩
            exact absurd ((padicValNat_dvd_iff_le hn_pos.ne').mp hmul) (by omega)
          have hcop : Nat.Coprime (p ^ k) m :=
            (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left k
          let u := Nat.gcdA (p ^ k) m
          let v := Nat.gcdB (p ^ k) m
          have hbez : (1 : ℤ) = (p ^ k : ℕ) * u + (m : ℕ) * v := by
            have h := Nat.gcd_eq_gcd_ab (p ^ k) m
            rwa [hcop.gcd_eq_one, Nat.cast_one] at h
          let a_p : A := (((m : ℕ) : ℤ) * v) • a
          let a_m : A := (((p ^ k : ℕ) : ℤ) * u) • a
          have ha_decomp : a = a_p + a_m := by
            calc a = (1 : ℤ) • a := (one_zsmul a).symm
              _ = (((p ^ k : ℕ) : ℤ) * u + ((m : ℕ) : ℤ) * v) • a := by rw [← hbez]
              _ = a_p + a_m := by rw [add_zsmul, add_comm]
          have hap_mem : a_p ∈ primaryTorsionSubgroup A p := by
            refine ⟨k, ?_⟩
            dsimp [a_p]
            rw [← natCast_zsmul, ← mul_zsmul]
            have hmul_z : (p : ℤ) ^ k * ((m : ℤ) * v) = v * (n : ℤ) := by
              rw [← hnm]; push_cast; ring
            push_cast
            rw [hmul_z, mul_zsmul, natCast_zsmul, hna, smul_zero]
          have ham_zero : m • a_m = 0 := by
            dsimp [a_m]
            rw [← natCast_zsmul, ← mul_zsmul]
            have hmul_z : (m : ℤ) * ((p : ℤ) ^ k * u) = u * (n : ℤ) := by
              rw [← hnm]; push_cast; ring
            rw [hmul_z, mul_zsmul, natCast_zsmul, hna, smul_zero]
          obtain ⟨b_m, hbm⟩ := ih m hm_lt hm_pos a_m ham_zero
          let q_p : Nat.Primes := ⟨p, hp⟩
          by_cases hqS : q_p ∈ S
          · let b_p : ∀ q : S, primaryTorsionSubgroup A q.1.1 :=
              fun q ↦ if h : q = ⟨q_p, hqS⟩ then h ▸ ⟨a_p, hap_mem⟩ else 0
            have hbp_sum : sumHom b_p = a_p := by
              change (∑ q : S, (b_p q).1) = a_p
              rw [Finset.sum_eq_single ⟨q_p, hqS⟩]
              · simp [b_p]
              · intro q _ hne
                simp [b_p, hne]
              · intro hnot
                exact (hnot (Finset.mem_univ _)).elim
            exact ⟨b_p + b_m, by rw [map_add, hbp_sum, hbm, ha_decomp]⟩
          · have hap0 : a_p = 0 := by
              have hbot := hbot_outside q_p hqS
              rw [hbot, AddSubgroup.mem_bot] at hap_mem
              exact hap_mem
            rw [hap0, zero_add] at ha_decomp
            exact ⟨b_m, by rw [hbm, ← ha_decomp]⟩
    intro a
    obtain ⟨n, hn_pos, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htors a)
    exact hind n hn_pos a hna
  let equivA : (∀ q : S, primaryTorsionSubgroup A q.1.1) ≃+ A :=
    AddEquiv.ofBijective sumHom ⟨hinj, hsurj⟩
  have hfin_pi : Finite (∀ q : S, primaryTorsionSubgroup A q.1.1) := by
    have : ∀ q : S, Finite (primaryTorsionSubgroup A q.1.1) := fun q ↦ hfin q.1.1 q.1.2
    infer_instance
  have hfinA : Finite A := Finite.of_equiv _ equivA.toEquiv
  have hcard_S : Nat.card A = ∏ q : S, Nat.card (primaryTorsionSubgroup A q.1.1) := by
    let _ : ∀ q : S, Fintype (primaryTorsionSubgroup A q.1.1) :=
      fun q ↦ Fintype.ofFinite _
    rw [← Nat.card_congr equivA.toEquiv, Nat.card_pi]
  have hmulSupp_sub :
      (Function.mulSupport fun q : Nat.Primes ↦ Nat.card (primaryTorsionSubgroup A q.1)) ⊆
        (S : Set Nat.Primes) := by
    intro q hq_ne1
    rw [Function.mem_mulSupport] at hq_ne1
    by_contra hq_notS
    have hbot := hbot_outside q hq_notS
    have h1 : Nat.card (primaryTorsionSubgroup A q.1) = 1 := by
      rw [hbot]; exact Nat.card_unique
    exact hq_ne1 h1
  have hcard_finprod :
      Nat.card A = ∏ᶠ q : Nat.Primes, Nat.card (primaryTorsionSubgroup A q.1) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hmulSupp_sub, hcard_S]
    exact Finset.prod_coe_sort S
      (fun q : Nat.Primes ↦ Nat.card (primaryTorsionSubgroup A q.1))
  refine ⟨hfinA, hcard_finprod, fun p hp_fact ↦ ?_⟩
  let q₀ : Nat.Primes := ⟨p, hp_fact.1⟩
  have _ : Finite (primaryTorsionSubgroup A p) := hfin p hp_fact.1
  have hcard_S' : Nat.card A = ∏ q ∈ S, Nat.card (primaryTorsionSubgroup A q.1) :=
    hcard_S.trans (Finset.prod_coe_sort S
      (fun q : Nat.Primes ↦ Nat.card (primaryTorsionSubgroup A q.1)))
  rw [hcard_S']
  have hpadic_prod :
      ∀ (T : Finset Nat.Primes),
        padicValNat p (∏ q ∈ T, Nat.card (primaryTorsionSubgroup A q.1)) =
          ∑ q ∈ T, padicValNat p (Nat.card (primaryTorsionSubgroup A q.1)) := by
    intro T
    induction T using Finset.cons_induction with
    | empty => simp
    | cons r T hr ih =>
      have hr_ne : Nat.card (primaryTorsionSubgroup A r.1) ≠ 0 := by
        have _ : Finite (primaryTorsionSubgroup A r.1) := hfin r.1 r.2
        exact Nat.card_pos.ne'
      have hT_ne : (∏ q ∈ T, Nat.card (primaryTorsionSubgroup A q.1)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_
        have _ : Finite (primaryTorsionSubgroup A q.1) := hfin q.1 q.2
        exact Nat.card_pos.ne'
      rw [Finset.prod_cons, padicValNat.mul hr_ne hT_ne, Finset.sum_cons, ih]
  rw [hpadic_prod S]
  by_cases hq₀S : q₀ ∈ S
  · rw [Finset.sum_eq_single q₀]
    · intro q hqS hne
      let _ : Fact q.1.Prime := ⟨q.2⟩
      have _ : Finite (primaryTorsionSubgroup A q.1) := hfin q.1 q.2
      rw [card_primaryTorsionSubgroup_eq_pow_padicValNat A q.1, padicValNat.pow]
      have hne_nat : p ≠ q.1 := fun h ↦ hne (Subtype.ext h.symm)
      rw [padicValNat_primes hne_nat, mul_zero]
    · intro hnot
      exact (hnot hq₀S).elim
  · rw [Finset.sum_eq_zero]
    · have hbot := hbot_outside q₀ hq₀S
      have h1 : Nat.card (primaryTorsionSubgroup A p) = 1 := by
        change Nat.card (primaryTorsionSubgroup A q₀.1) = 1
        rw [hbot]; exact Nat.card_unique
      rw [h1, padicValNat_one_right]
    · intro q hqS
      have hne : q ≠ q₀ := fun h ↦ hq₀S (h ▸ hqS)
      let _ : Fact q.1.Prime := ⟨q.2⟩
      have _ : Finite (primaryTorsionSubgroup A q.1) := hfin q.1 q.2
      rw [card_primaryTorsionSubgroup_eq_pow_padicValNat A q.1, padicValNat.pow]
      have hne_nat : p ≠ q.1 := fun h ↦ hne (Subtype.ext h.symm)
      rw [padicValNat_primes hne_nat, mul_zero]

/-- The `p`-primary subgroup `Ш(W/ℚ)[p^∞]` of the Tate–Shafarevich group `ellipticTateShafarevich W`. -/
def shaPrimary (W : WeierstrassCurve ℚ) (p : ℕ) : AddSubgroup (ellipticTateShafarevich W) :=
  primaryTorsionSubgroup (ellipticTateShafarevich W) p

/-- Cardinality `#Ш(W/ℚ)[p^∞]` of the `p`-primary Tate–Shafarevich subgroup. -/
def shaPrimaryCard (W : WeierstrassCurve ℚ) (p : ℕ) : ℕ :=
  Nat.card (shaPrimary W p)

/-- **`p`-Part of the Strong Birch–Swinnerton-Dyer Formula (`BSD(W / ℚ, p)`)**
(Banwait & Huang `arXiv:2601.16044v3`, Definition 2.3):
Asserts unconditionally for `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) at a prime `p` that:
1. `W` admits a global minimal model `W_min`, a Mordell–Weil `ℤ`-basis `P : Fin r → W.toAffine.Point`
   modulo torsion, finite torsion subgroup, finite Tamagawa support, and entire analytic
   continuation `L_an` of `W.LSeries`;
2. **Weak BSD**: `analyticOrderAt L_an 1 = (r : ENat)`;
3. **`p`-primary Shafarevich–Tate finiteness**: `Finite (shaPrimary W p)`;
4. **Period–regulator rationality**: there exists a nonzero rational `q_an ∈ ℚˣ` such that
   `lim_{s → 1} L_an(s) / (s - 1)^r = realPeriod W_min * bsdRegulator W P * q_an`; and
5. **Exact `p`-part valuation identity**:
   `padicValRat p q_an = padicValNat p (shaPrimaryCard W p) + padicValNat p (globalTamagawaProduct W) - 2 * padicValNat p (torsionCard W)`. -/
def StrongBsdAtPrime (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (W_min : WeierstrassCurve ℚ) (_ : W_min.IsElliptic) (r : ℕ)
    (P : Fin r → W.toAffine.Point) (L_an : ℂ → ℂ) (q_an : ℚ),
    IsGlobalMinimalModelFor W W_min ∧
    IsMordellWeilBasisModTorsion W P ∧
    Finite {Q : W.toAffine.Point // IsOfFinAddOrder Q} ∧
    Finite (shaPrimary W p) ∧
    (Function.mulSupport fun q : Nat.Primes ↦ @localTamagawaNumber W q.1 ⟨q.2⟩).Finite ∧
    HasEntireHasseWeilL W L_an ∧
    analyticOrderAt L_an 1 = (r : ENat) ∧
    q_an ≠ 0 ∧
    Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] (1 : ℂ))
      (𝓝 (((realPeriod W_min * bsdRegulator W P * (q_an : ℝ)) : ℝ) : ℂ)) ∧
    padicValRat p q_an =
      (padicValNat p (shaPrimaryCard W p) : ℤ) +
        (padicValNat p (globalTamagawaProduct W) : ℤ) -
        2 * (padicValNat p (torsionCard W) : ℤ)

/-- **Archimedean Place of Strong BSD (`BSD(W / ℚ, ∞)`)**:
Existence of `AnalyticBsdData W` (positivity and rationality `0 < q_an` of the leading Taylor
period–regulator ratio). -/
def StrongBsdAtInfty (W : WeierstrassCurve ℚ) [W.IsElliptic] : Prop :=
  Nonempty (AnalyticBsdData W)

private theorem padicValRat_num_sub_den (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    padicValRat p q = (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) := by
  conv_lhs => rw [← Rat.num_div_den q]
  have hnum_ne : (q.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_int, padicValRat.of_nat, padicValInt]

/-- Any two positive natural numbers with equal `padicValNat` at all primes are equal. -/
private theorem nat_eq_of_pos_of_forall_padicValNat_eq :
    ∀ {a b : ℕ}, 0 < a → 0 < b →
      (∀ p : ℕ, p.Prime → padicValNat p a = padicValNat p b) → a = b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b ha hb hval
    by_cases ha1 : a = 1
    · subst ha1
      by_contra hb_ne1
      let p := b.minFac
      have hp : p.Prime := Nat.minFac_prime (Ne.symm hb_ne1)
      let _ : Fact p.Prime := ⟨hp⟩
      have hv := hval p hp
      rw [padicValNat_one_right] at hv
      have hp_dvd : p ∣ b := Nat.minFac_dvd b
      have hne0 : padicValNat p b ≠ 0 := by
        intro h0
        exact (padicValNat.eq_zero_iff.mp h0).elim (fun h ↦ hp.ne_one h)
          (fun h ↦ h.elim hb.ne' (fun hnot ↦ hnot hp_dvd))
      exact hne0 hv.symm
    · let p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      let _ : Fact p.Prime := ⟨hp⟩
      have hp_dvd_a : p ∣ a := Nat.minFac_dvd a
      have hva_pos : 0 < padicValNat p a := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        exact (padicValNat.eq_zero_iff.mp h0).elim (fun h ↦ hp.ne_one h)
          (fun h ↦ h.elim ha.ne' (fun hnot ↦ hnot hp_dvd_a))
      have hvb_pos : 0 < padicValNat p b := hval p hp ▸ hva_pos
      have hp_dvd_b : p ∣ b := dvd_trans (dvd_pow_self p hvb_pos.ne') pow_padicValNat_dvd
      obtain ⟨a', ha'⟩ := hp_dvd_a
      obtain ⟨b', hb'⟩ := hp_dvd_b
      have ha'_pos : 0 < a' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ha'; omega
      have hb'_pos : 0 < b' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb'; omega
      have ha'_lt : a' < a := by nlinarith [hp.one_lt]
      have hEq' : a' = b' := ih a' ha'_lt ha'_pos hb'_pos fun q hq ↦ by
        let _ : Fact q.Prime := ⟨hq⟩
        have hq_eq := hval q hq
        rw [ha', hb', padicValNat.mul hp.ne_zero ha'_pos.ne',
          padicValNat.mul hp.ne_zero hb'_pos.ne'] at hq_eq
        omega
      rw [ha', hb', hEq']

/-- Any two positive rational numbers with equal `p`-adic valuations at all primes `p` are equal. -/
private theorem rat_eq_of_pos_of_forall_padicValRat_eq {q₁ q₂ : ℚ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hval : ∀ (p : ℕ) [Fact p.Prime], padicValRat p q₁ = padicValRat p q₂) :
    q₁ = q₂ := by
  have hnum1_pos : 0 < q₁.num := Rat.num_pos.mpr hq₁
  have hnum2_pos : 0 < q₂.num := Rat.num_pos.mpr hq₂
  have hcross_nat :
      ∀ (p : ℕ), p.Prime →
        padicValNat p (q₁.num.natAbs * q₂.den) =
          padicValNat p (q₂.num.natAbs * q₁.den) := by
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    have hv := hval p
    rw [padicValRat_num_sub_den p hq₁.ne', padicValRat_num_sub_den p hq₂.ne'] at hv
    have h1_ne : q₁.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum1_pos.ne'
    have h2_ne : q₂.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum2_pos.ne'
    have hmul1 := padicValNat.mul (p := p) h1_ne q₂.den_nz
    have hmul2 := padicValNat.mul (p := p) h2_ne q₁.den_nz
    omega
  have hprod_eq : q₁.num.natAbs * q₂.den = q₂.num.natAbs * q₁.den :=
    nat_eq_of_pos_of_forall_padicValNat_eq
      (mul_pos (Int.natAbs_pos.mpr hnum1_pos.ne') q₂.den_pos)
      (mul_pos (Int.natAbs_pos.mpr hnum2_pos.ne') q₁.den_pos)
      hcross_nat
  have hprod_int : q₁.num * (q₂.den : ℤ) = q₂.num * (q₁.den : ℤ) := by
    have h1 : (q₁.num.natAbs : ℤ) = q₁.num := Int.natAbs_of_nonneg hnum1_pos.le
    have h2 : (q₂.num.natAbs : ℤ) = q₂.num := Int.natAbs_of_nonneg hnum2_pos.le
    calc q₁.num * (q₂.den : ℤ)
        = (q₁.num.natAbs : ℤ) * (q₂.den : ℤ) := by rw [h1]
      _ = ((q₁.num.natAbs * q₂.den : ℕ) : ℤ) := (Nat.cast_mul _ _).symm
      _ = ((q₂.num.natAbs * q₁.den : ℕ) : ℤ) := congrArg Nat.cast hprod_eq
      _ = (q₂.num.natAbs : ℤ) * (q₁.den : ℤ) := Nat.cast_mul _ _
      _ = q₂.num * (q₁.den : ℤ) := by rw [h2]
  exact (Rat.eq_iff_mul_eq_mul).mpr hprod_int

/-- **Theorem A — Unconditional All-Places Strong BSD Equivalence**
(formalizing Proposition 2.4 of Banwait & Huang `arXiv:2601.16044v3`):
For any elliptic curve `W : WeierstrassCurve ℚ` whose Tate–Shafarevich group is a torsion group
(`∀ x : ellipticTateShafarevich W, IsOfFinAddOrder x`, established unconditionally for every
`W / ℚ` by `isOfFinAddOrder_ellipticTateShafarevich W`) and whose global Tamagawa product is
positive (`0 < globalTamagawaProduct W`, established unconditionally by `globalTamagawaProduct_pos`),
`StrongBsdFor W` holds **if and only if** `StrongBsdAtInfty W` and `∀ p, StrongBsdAtPrime W p` hold
(deducing `Finite (ellipticTateShafarevich W)` automatically without pre-assuming `#Ш(W/ℚ) < ∞`). -/
theorem strongBsdFor_iff_analyticBsdData_and_forall_strongBsdAtPrime
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hsha_tors : ∀ x : ellipticTateShafarevich W, IsOfFinAddOrder x)
    (htam_pos : 0 < globalTamagawaProduct W) :
    StrongBsdFor W ↔
      (StrongBsdAtInfty W ∧ ∀ (p : ℕ) [Fact p.Prime], StrongBsdAtPrime W p) := by
  constructor
  · intro hbsd
    have hbsd_copy := hbsd
    rcases hbsd_copy with
      ⟨W_min, hW_min, r, P, L_an, hmin, hP, hfin_tors, hfin_sha, hfin_tam, hL, hord, htend⟩
    have hsha_pos : 0 < shaCard W := by
      unfold shaCard
      exact @Nat.card_pos _ _ hfin_sha
    have htors_pos : 0 < torsionCard W := by
      unfold torsionCard
      let _ : Inhabited {Q : W.toAffine.Point // IsOfFinAddOrder Q} :=
        ⟨⟨0, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨1, Nat.one_pos, smul_zero (A := W.toAffine.Point) 1⟩⟩⟩
      exact @Nat.card_pos _ _ hfin_tors
    let D := hbsd.toAnalyticBsdData hsha_pos htam_pos htors_pos
    refine ⟨⟨D⟩, fun p hp_fact ↦ ?_⟩
    have hfin_prim : ∀ (q : ℕ), q.Prime → Finite (shaPrimary W q) := fun q _ ↦ by
      unfold shaPrimary
      exact @Subtype.finite _ hfin_sha _
    have hsupp_prim :
        {q : Nat.Primes | @padicValNat q.1 (Nat.card (shaPrimary W q.1)) ≠ 0}.Finite := by
      refine Set.Finite.subset
        (s := {q : Nat.Primes | q.1 ∈ (shaCard W).primeFactors}) ?_ ?_
      · have hfin_pf : ((shaCard W).primeFactors : Set ℕ).Finite := Finset.finite_toSet _
        exact hfin_pf.preimage (fun a _ b _ h ↦ Subtype.ext h)
      · intro q hq_ne
        change q.1 ∈ (shaCard W).primeFactors
        rw [Nat.mem_primeFactors]
        refine ⟨q.2, ?_, hsha_pos.ne'⟩
        have hsub_dvd : Nat.card (shaPrimary W q.1) ∣ shaCard W := by
          unfold shaCard shaPrimary
          exact AddSubgroup.card_addSubgroup_dvd_card (primaryTorsionSubgroup _ q.1)
        let _ : Fact q.1.Prime := ⟨q.2⟩
        have _ : Finite (primaryTorsionSubgroup (ellipticTateShafarevich W) q.1) :=
          hfin_prim q.1 q.2
        have hpow := card_primaryTorsionSubgroup_eq_pow_padicValNat
          (ellipticTateShafarevich W) q.1
        change Nat.card (shaPrimary W q.1) =
          q.1 ^ padicValNat q.1 (Nat.card (shaPrimary W q.1)) at hpow
        have hk_pos : 0 < padicValNat q.1 (Nat.card (shaPrimary W q.1)) :=
          Nat.pos_of_ne_zero hq_ne
        have hq_dvd_prim : q.1 ∣ Nat.card (shaPrimary W q.1) := by
          rw [hpow]
          exact dvd_pow_self q.1 hk_pos.ne'
        exact dvd_trans hq_dvd_prim hsub_dvd
    obtain ⟨_, _, hpadic_sha⟩ :=
      finite_and_card_eq_finprod_primary_of_forall_isOfFinAddOrder
        (ellipticTateShafarevich W) hsha_tors hfin_prim hsupp_prim
    refine ⟨D.W_min, D.isElliptic_W_min, D.r, D.P, D.L_an, D.q_an,
      D.isGlobalMinimalModelFor, D.isMordellWeilBasisModTorsion, hfin_tors,
      hfin_prim p hp_fact.1, hfin_tam, D.hasEntireHasseWeilL, D.analyticOrderAt_one,
      D.q_an_pos.ne', D.tendsto_leadingCoeff, ?_⟩
    have hq_def :
        D.q_an = ((shaCard W : ℚ) * (globalTamagawaProduct W : ℚ)) / ((torsionCard W : ℚ) ^ 2) :=
      rfl
    rw [hq_def,
      padicValRat.div
        (mul_ne_zero (Nat.cast_ne_zero.mpr hsha_pos.ne') (Nat.cast_ne_zero.mpr htam_pos.ne'))
        (pow_ne_zero 2 (Nat.cast_ne_zero.mpr htors_pos.ne')),
      padicValRat.mul (Nat.cast_ne_zero.mpr hsha_pos.ne') (Nat.cast_ne_zero.mpr htam_pos.ne'),
      sq, padicValRat.mul (Nat.cast_ne_zero.mpr htors_pos.ne') (Nat.cast_ne_zero.mpr htors_pos.ne'),
      padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat]
    have hsha_eq : padicValNat p (shaCard W) = padicValNat p (shaPrimaryCard W p) :=
      hpadic_sha p
    rw [hsha_eq]
    ring
  · rintro ⟨⟨D⟩, hloc⟩
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨_, _, _, _, _, _, _, _, hfin_tors, _, hfin_tam, _, _, _, _, _⟩ := hloc 2
    have htors_pos : 0 < torsionCard W := by
      unfold torsionCard
      let _ : Inhabited {Q : W.toAffine.Point // IsOfFinAddOrder Q} :=
        ⟨⟨0, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨1, Nat.one_pos, smul_zero (A := W.toAffine.Point) 1⟩⟩⟩
      exact @Nat.card_pos _ _ hfin_tors
    -- Extract at every prime `p`: `Finite (shaPrimary W p)` and exact valuation matching `D.q_an`.
    have hprim_fin_and_val :
        ∀ (p : ℕ) [Fact p.Prime],
          Finite (shaPrimary W p) ∧
            padicValRat p D.q_an =
              (padicValNat p (shaPrimaryCard W p) : ℤ) +
                (padicValNat p (globalTamagawaProduct W) : ℤ) -
                2 * (padicValNat p (torsionCard W) : ℤ) := by
      intro p hp_fact
      obtain ⟨W_p, hWp, r_p, P_p, L_p, q_p, hmin_p, hP_p, _, hfin_sp, _, hL_p, _, hqp_ne,
        htend_p, hval_p⟩ := hloc p
      have hL_eq : L_p = D.L_an := hL_p.unique D.hasEntireHasseWeilL
      have hr_eq : r_p = D.r :=
        (rank_and_bsdRegulator_eq_of_isMordellWeilBasisModTorsion W
          hP_p D.isMordellWeilBasisModTorsion).1
      have hper_eq : realPeriod W_p = realPeriod D.W_min :=
        realPeriod_eq_of_isGlobalMinimalModelFor hmin_p D.isGlobalMinimalModelFor
      have hreg_eq : bsdRegulator W P_p = bsdRegulator W D.P :=
        (rank_and_bsdRegulator_eq_of_isMordellWeilBasisModTorsion W
          hP_p D.isMordellWeilBasisModTorsion).2
      have hfn_eq : (fun s : ℂ ↦ L_p s / (s - 1) ^ r_p) =
          (fun s : ℂ ↦ D.L_an s / (s - 1) ^ D.r) := by
        rw [hL_eq, hr_eq]
      rw [hfn_eq] at htend_p
      have hlim_r :
          realPeriod W_p * bsdRegulator W P_p * (q_p : ℝ) =
            realPeriod D.W_min * bsdRegulator W D.P * (D.q_an : ℝ) :=
        Complex.ofReal_injective (tendsto_nhds_unique htend_p D.tendsto_leadingCoeff)
      rw [hper_eq, hreg_eq] at hlim_r
      let _ : D.W_min.IsElliptic := D.isElliptic_W_min
      have hprod_ne : realPeriod D.W_min * bsdRegulator W D.P ≠ 0 :=
        (mul_pos (realPeriod_pos D.W_min)
          (bsdRegulator_pos_of_isMordellWeilBasisModTorsion W
            D.isMordellWeilBasisModTorsion)).ne'
      have hqp_eq : q_p = D.q_an := Rat.cast_injective (mul_left_cancel₀ hprod_ne hlim_r)
      rw [hqp_eq] at hval_p
      exact ⟨hfin_sp, hval_p⟩
    -- Prove finite prime support of `shaPrimaryCard W p`: outside prime divisors of
    -- `D.q_an.num.natAbs * D.q_an.den * globalTamagawaProduct W * torsionCard W`, all three other
    -- valuations vanish, forcing `padicValNat p (shaPrimaryCard W p) = 0`.
    let B : ℕ := D.q_an.num.natAbs * D.q_an.den * globalTamagawaProduct W * torsionCard W
    have hB_pos : 0 < B := by
      dsimp [B]
      have hnum_pos : 0 < D.q_an.num.natAbs :=
        Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr D.q_an_pos.ne')
      have hden_pos : 0 < D.q_an.den := D.q_an.den_pos
      positivity
    have hsupp_sha :
        {q : Nat.Primes |
          @padicValNat q.1 (Nat.card (primaryTorsionSubgroup (ellipticTateShafarevich W) q.1)) ≠
            0}.Finite := by
      refine Set.Finite.subset (s := {q : Nat.Primes | q.1 ∈ B.primeFactors}) ?_ ?_
      · have hfin_pf : (B.primeFactors : Set ℕ).Finite := Finset.finite_toSet _
        exact hfin_pf.preimage (fun a _ b _ h ↦ Subtype.ext h)
      · intro q hq_ne
        let _ : Fact q.1.Prime := ⟨q.2⟩
        change q.1 ∈ B.primeFactors
        rw [Nat.mem_primeFactors]
        refine ⟨q.2, ?_, hB_pos.ne'⟩
        by_contra hnot_dvd
        have hnot_num : ¬ q.1 ∣ D.q_an.num.natAbs := fun h ↦
          hnot_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
        have hnot_den : ¬ q.1 ∣ D.q_an.den := fun h ↦
          hnot_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
        have hnot_tam : ¬ q.1 ∣ globalTamagawaProduct W := fun h ↦
          hnot_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
        have hnot_tors : ¬ q.1 ∣ torsionCard W := fun h ↦
          hnot_dvd (dvd_mul_of_dvd_right h _)
        have hv_q_an : padicValRat q.1 D.q_an = 0 := by
          rw [padicValRat_num_sub_den q.1 D.q_an_pos.ne',
            padicValNat.eq_zero_of_not_dvd hnot_num,
            padicValNat.eq_zero_of_not_dvd hnot_den, sub_self]
        have hv_tam : padicValNat q.1 (globalTamagawaProduct W) = 0 :=
          padicValNat.eq_zero_of_not_dvd hnot_tam
        have hv_tors : padicValNat q.1 (torsionCard W) = 0 :=
          padicValNat.eq_zero_of_not_dvd hnot_tors
        have hval := (hprim_fin_and_val q.1).2
        rw [hv_q_an, hv_tam, hv_tors] at hval
        have hv_sha0 : padicValNat q.1 (shaPrimaryCard W q.1) = 0 := by omega
        exact hq_ne hv_sha0
    obtain ⟨hfin_sha_global, _, hpadic_sha_global⟩ :=
      finite_and_card_eq_finprod_primary_of_forall_isOfFinAddOrder
        (ellipticTateShafarevich W) hsha_tors
        (fun p hp ↦ by let _ : Fact p.Prime := ⟨hp⟩; exact (hprim_fin_and_val p).1)
        hsupp_sha
    have hsha_pos : 0 < shaCard W := by
      unfold shaCard
      exact @Nat.card_pos _ _ hfin_sha_global
    let q_arith : ℚ :=
      ((shaCard W : ℚ) * (globalTamagawaProduct W : ℚ)) / ((torsionCard W : ℚ) ^ 2)
    have hq_arith_pos : 0 < q_arith := by dsimp [q_arith]; positivity
    have hq_eq : D.q_an = q_arith := by
      refine rat_eq_of_pos_of_forall_padicValRat_eq D.q_an_pos hq_arith_pos fun p hp_fact ↦ ?_
      rw [(hprim_fin_and_val p).2]
      dsimp [q_arith]
      rw [padicValRat.div
          (mul_ne_zero (Nat.cast_ne_zero.mpr hsha_pos.ne') (Nat.cast_ne_zero.mpr htam_pos.ne'))
          (pow_ne_zero 2 (Nat.cast_ne_zero.mpr htors_pos.ne')),
        padicValRat.mul (Nat.cast_ne_zero.mpr hsha_pos.ne') (Nat.cast_ne_zero.mpr htam_pos.ne'),
        sq, padicValRat.mul (Nat.cast_ne_zero.mpr htors_pos.ne') (Nat.cast_ne_zero.mpr htors_pos.ne'),
        padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat]
      have hsha_eq : padicValNat p (shaCard W) = padicValNat p (shaPrimaryCard W p) :=
        hpadic_sha_global p
      rw [hsha_eq]
      ring
    refine ⟨D.W_min, D.isElliptic_W_min, D.r, D.P, D.L_an,
      D.isGlobalMinimalModelFor, D.isMordellWeilBasisModTorsion, hfin_tors, hfin_sha_global,
      hfin_tam, D.hasEntireHasseWeilL, D.analyticOrderAt_one, ?_⟩
    have htarget :
        ((realPeriod D.W_min * bsdRegulator W D.P * (D.q_an : ℝ) : ℝ) : ℂ) =
          (((realPeriod D.W_min * bsdRegulator W D.P * (shaCard W : ℝ) *
            (globalTamagawaProduct W : ℝ)) / ((torsionCard W : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [hq_eq]
      dsimp [q_arith]
      push_cast
      ring
    rw [← htarget]
    exact D.tendsto_leadingCoeff

end AllPlacesStrongBsdEquivalence

/-! ## Section 2: Split Cubic Curves, Exact `2`-Torsion Halving Criterion, & Split-Conductor Halving Obstruction -/

section SplitCubicHalvingObstruction

/-- Monic split-cubic Weierstrass curve `y² = (x - e₁)(x - e₂)(x - e₃)` over any commutative ring `R`,
matching the Weierstrass coefficients `(0, -(e₁ + e₂ + e₃), 0, e₁ e₂ + e₂ e₃ + e₃ e₁, -(e₁ e₂ e₃))`. -/
def splitCubicCurve {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(e₁ + e₂ + e₃)
  a₃ := 0
  a₄ := e₁ * e₂ + e₂ * e₃ + e₃ * e₁
  a₆ := -(e₁ * e₂ * e₃)

@[simp]
theorem splitCubicCurve_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e₁ e₂ e₃ : R) :
    (splitCubicCurve e₁ e₂ e₃).map f = splitCubicCurve (f e₁) (f e₂) (f e₃) := by
  ext <;> simp [splitCubicCurve]

theorem splitCubicCurve_baseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (e₁ e₂ e₃ : R) :
    (splitCubicCurve e₁ e₂ e₃).baseChange S =
      splitCubicCurve (algebraMap R S e₁) (algebraMap R S e₂) (algebraMap R S e₃) :=
  splitCubicCurve_map (algebraMap R S) e₁ e₂ e₃

theorem splitCubicCurve_Δ {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    (splitCubicCurve e₁ e₂ e₃).Δ =
      16 * (e₂ - e₁) ^ 2 * (e₃ - e₂) ^ 2 * (e₃ - e₁) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, splitCubicCurve]
  ring

theorem splitCubicCurve_c₄ {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    (splitCubicCurve e₁ e₂ e₃).c₄ =
      16 * ((e₂ - e₁) ^ 2 + (e₃ - e₂) * (e₃ - e₁)) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, splitCubicCurve]
  ring

theorem splitCubicCurve_isElliptic {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (splitCubicCurve e₁ e₂ e₃).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [splitCubicCurve_Δ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 hchar
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 (sub_ne_zero.mpr h₁₂.symm)))
    (pow_ne_zero 2 (sub_ne_zero.mpr h₂₃.symm))) (pow_ne_zero 2 (sub_ne_zero.mpr h₃₁))

theorem splitCubicCurve_equation_iff {F : Type*} [Field F] (e₁ e₂ e₃ x y : F) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Equation x y ↔
      y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [splitCubicCurve]
  constructor <;> intro h <;> linear_combination h

theorem splitCubicCurve_nonsingular_iff {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) (x y : F) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Nonsingular x y ↔
      y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  have : (splitCubicCurve e₁ e₂ e₃).IsElliptic :=
    splitCubicCurve_isElliptic hchar h₁₂ h₂₃ h₃₁
  rw [← splitCubicCurve_equation_iff, equation_iff_nonsingular]

/-- First rational `2`-torsion point `(e₁, 0)` on `splitCubicCurve e₁ e₂ e₃`. -/
def splitCubicRootPt₁ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Point :=
  Point.some e₁ 0 ((splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ e₁ 0).mpr (by ring))

/-- Second rational `2`-torsion point `(e₂, 0)` on `splitCubicCurve e₁ e₂ e₃`. -/
def splitCubicRootPt₂ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Point :=
  Point.some e₂ 0 ((splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ e₂ 0).mpr (by ring))

/-- Third rational `2`-torsion point `(e₃, 0)` on `splitCubicCurve e₁ e₂ e₃`. -/
def splitCubicRootPt₃ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Point :=
  Point.some e₃ 0 ((splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ e₃ 0).mpr (by ring))

theorem two_nsmul_splitCubicRootPt₁ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (2 : ℕ) • splitCubicRootPt₁ hchar h₁₂ h₂₃ h₃₁ = 0 := by
  rw [two_nsmul]
  dsimp [splitCubicRootPt₁]
  exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, splitCubicCurve])

theorem two_nsmul_splitCubicRootPt₂ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (2 : ℕ) • splitCubicRootPt₂ hchar h₁₂ h₂₃ h₃₁ = 0 := by
  rw [two_nsmul]
  dsimp [splitCubicRootPt₂]
  exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, splitCubicCurve])

theorem two_nsmul_splitCubicRootPt₃ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (2 : ℕ) • splitCubicRootPt₃ hchar h₁₂ h₂₃ h₃₁ = 0 := by
  rw [two_nsmul]
  dsimp [splitCubicRootPt₃]
  exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, splitCubicCurve])

/-- Duplication `x`-coordinate formula on `splitCubicCurve e₁ e₂ e₃` at any point `(x, y)` with `y ≠ 0`. -/
theorem splitCubicCurve_double_addX {F : Type*} [Field F] [DecidableEq F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (_h₁₂ : e₁ ≠ e₂) (_h₂₃ : e₂ ≠ e₃) (_h₃₁ : e₃ ≠ e₁)
    {x y : F} (_hns : (splitCubicCurve e₁ e₂ e₃).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.addX x x
        ((splitCubicCurve e₁ e₂ e₃).toAffine.slope x x y y) =
      ((3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
        4 * y ^ 2 * (e₁ + e₂ + e₃ - 2 * x)) / (4 * y ^ 2) := by
  have hnegY : y ≠ (splitCubicCurve e₁ e₂ e₃).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY, splitCubicCurve, zero_mul, sub_zero]
    intro h
    apply hy
    have h2y : (2 : F) * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2y).resolve_left hchar
  have h2y_ne : (2 : F) * y ≠ 0 := mul_ne_zero hchar hy
  have h4y2_ne : (4 : F) * y ^ 2 ≠ 0 := mul_ne_zero (by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero hchar hchar) (pow_ne_zero 2 hy)
  have hslope :
      (splitCubicCurve e₁ e₂ e₃).toAffine.slope x x y y =
        (3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hnegY]
    simp only [WeierstrassCurve.Affine.negY, splitCubicCurve]
    have hden : y - (-y - 0 * x - 0) = 2 * y := by ring
    rw [hden, div_eq_div_iff h2y_ne h2y_ne]
    ring
  rw [hslope]
  simp only [WeierstrassCurve.Affine.addX, splitCubicCurve]
  rw [div_pow, eq_div_iff h4y2_ne]
  have hsq2y : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
  rw [hsq2y]
  have hmul := div_mul_cancel₀
    ((3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2) h4y2_ne
  linear_combination hmul

/-- **Exact `2`-Torsion Halving Criterion on `y² = (x - e₁)(x - e₂)(x - e₃)`**:
Over any field `F` of characteristic `≠ 2`, `(e₁, 0) ∈ 2 · E(F)` if and only if both `e₁ - e₂` and
`e₁ - e₃` are squares in `F`. -/
theorem exists_two_nsmul_eq_splitCubicRootPt₁_iff {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (∃ Q : (splitCubicCurve e₁ e₂ e₃).toAffine.Point,
        (2 : ℕ) • Q = splitCubicRootPt₁ hchar h₁₂ h₂₃ h₃₁) ↔
      (IsSquare (e₁ - e₂) ∧ IsSquare (e₁ - e₃)) := by
  let W := (splitCubicCurve e₁ e₂ e₃).toAffine
  have h4_ne : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero hchar hchar
  constructor
  · rintro ⟨Q, hQ⟩
    rcases Q with _ | ⟨x, y, hns⟩
    · change (2 : ℕ) • (0 : W.Point) = _ at hQ
      rw [smul_zero] at hQ
      dsimp [splitCubicRootPt₁] at hQ
      exact absurd hQ.symm (by simp)
    · have hy_ne : y ≠ 0 := by
        intro hy0
        subst hy0
        have hzero : (2 : ℕ) • (Point.some x 0 hns : W.Point) = 0 := by
          rw [two_nsmul]
          exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, W, splitCubicCurve])
        rw [hzero] at hQ
        dsimp [splitCubicRootPt₁] at hQ
        exact absurd hQ.symm (by simp)
      have hnegY : y ≠ W.negY x y := by
        simp only [WeierstrassCurve.Affine.negY, W, splitCubicCurve, zero_mul, sub_zero]
        intro h
        exact hy_ne ((mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination h)).resolve_left hchar)
      rw [two_nsmul, Point.add_self_of_Y_ne hnegY] at hQ
      dsimp [splitCubicRootPt₁] at hQ
      injection hQ with hx_eq _
      change W.addX x x (W.slope x x y y) = e₁ at hx_eq
      have heq := (splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ x y).mp hns
      have haddX := splitCubicCurve_double_addX hchar h₁₂ h₂₃ h₃₁ hns hy_ne
      change W.addX x x (W.slope x x y y) = _ at haddX
      rw [hx_eq] at haddX
      have h4y2_ne : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hy_ne)
      have hnum0 :
          (3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
            4 * y ^ 2 * (e₁ + e₂ + e₃ - 2 * x) - e₁ * (4 * y ^ 2) = 0 := by
        have h1 :
            ((3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
              4 * y ^ 2 * (e₁ + e₂ + e₃ - 2 * x)) = e₁ * (4 * y ^ 2) := by
          exact (div_eq_iff h4y2_ne).mp haddX.symm
        linear_combination h1
      have hpoly_sq :
          ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) ^ 2 = 0 := by
        calc ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) ^ 2
            = (3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
                4 * ((x - e₁) * (x - e₂) * (x - e₃)) * (e₁ + e₂ + e₃ - 2 * x) -
                e₁ * (4 * ((x - e₁) * (x - e₂) * (x - e₃))) := by ring
          _ = 0 := by rw [← heq]; exact hnum0
      have hxe1_sq : (x - e₁) ^ 2 = (e₁ - e₂) * (e₁ - e₃) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hpoly_sq)
      have hx_ne_e₂ : x - e₂ ≠ 0 := by
        intro h0
        have hx2 : x = e₂ := sub_eq_zero.mp h0
        rw [hx2, sub_self, mul_zero, zero_mul] at heq
        exact hy_ne (sq_eq_zero_iff.mp heq)
      have hx_ne_e₃ : x - e₃ ≠ 0 := by
        intro h0
        have hx3 : x = e₃ := sub_eq_zero.mp h0
        rw [hx3, sub_self, mul_zero] at heq
        exact hy_ne (sq_eq_zero_iff.mp heq)
      have hy_sq₁ : y ^ 2 = (e₁ - e₂) * (x - e₃) ^ 2 := by
        calc y ^ 2 = ((x - e₁) ^ 2 + (e₁ - e₂) * (x - e₁)) * (x - e₃) := by
              linear_combination heq
          _ = ((e₁ - e₂) * (e₁ - e₃) + (e₁ - e₂) * (x - e₁)) * (x - e₃) := by rw [hxe1_sq]
          _ = (e₁ - e₂) * (x - e₃) ^ 2 := by ring
      have hy_sq₂ : y ^ 2 = (e₁ - e₃) * (x - e₂) ^ 2 := by
        calc y ^ 2 = ((x - e₁) ^ 2 + (e₁ - e₃) * (x - e₁)) * (x - e₂) := by
              linear_combination heq
          _ = ((e₁ - e₂) * (e₁ - e₃) + (e₁ - e₃) * (x - e₁)) * (x - e₂) := by rw [hxe1_sq]
          _ = (e₁ - e₃) * (x - e₂) ^ 2 := by ring
      refine ⟨⟨y / (x - e₃), ?_⟩, ⟨y / (x - e₂), ?_⟩⟩
      · rw [← sq]; field_simp [hx_ne_e₃]; linear_combination -hy_sq₁
      · rw [← sq]; field_simp [hx_ne_e₂]; linear_combination -hy_sq₂
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    have hu₁_ne : u₁ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu₁; exact sub_ne_zero.mpr h₁₂ hu₁
    have hu₂_ne : u₂ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu₂; exact sub_ne_zero.mpr h₃₁.symm hu₂
    have hu_sum_or_diff : u₁ + u₂ ≠ 0 ∨ u₁ - u₂ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h2u₁ : (2 : F) * u₁ = 0 := by linear_combination hall.1 + hall.2
      exact hu₁_ne ((mul_eq_zero.mp h2u₁).resolve_left hchar)
    -- Choose sign `v₂ ∈ {u₂, -u₂}` so that `u₁ + v₂ ≠ 0`.
    obtain ⟨v₂, hv₂_sq, hv₂_ne, hsum_ne⟩ :
        ∃ v₂ : F, e₁ - e₃ = v₂ * v₂ ∧ v₂ ≠ 0 ∧ u₁ + v₂ ≠ 0 := by
      rcases hu_sum_or_diff with hsum | hdiff
      · exact ⟨u₂, hu₂, hu₂_ne, hsum⟩
      · exact ⟨-u₂, by rw [neg_mul_neg]; exact hu₂, neg_ne_zero.mpr hu₂_ne,
          by simpa [sub_eq_add_neg] using hdiff⟩
    let x₀ : F := e₁ + u₁ * v₂
    let y₀ : F := u₁ * v₂ * (u₁ + v₂)
    have hy₀_ne : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero hu₁_ne hv₂_ne) hsum_ne
    have heq₀ : y₀ ^ 2 = (x₀ - e₁) * (x₀ - e₂) * (x₀ - e₃) := by
      dsimp [x₀, y₀]
      have hx2 : e₁ + u₁ * v₂ - e₂ = u₁ * (u₁ + v₂) := by linear_combination hu₁
      have hx3 : e₁ + u₁ * v₂ - e₃ = v₂ * (u₁ + v₂) := by linear_combination hv₂_sq
      rw [show e₁ + u₁ * v₂ - e₁ = u₁ * v₂ by ring, hx2, hx3]
      ring
    have hns₀ : W.Nonsingular x₀ y₀ :=
      (splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ x₀ y₀).mpr heq₀
    have hnegY₀ : y₀ ≠ W.negY x₀ y₀ := by
      simp only [WeierstrassCurve.Affine.negY, W, splitCubicCurve, zero_mul, sub_zero]
      intro h
      exact hy₀_ne ((mul_eq_zero.mp (show (2 : F) * y₀ = 0 by linear_combination h)).resolve_left hchar)
    have haddX₀ : W.addX x₀ x₀ (W.slope x₀ x₀ y₀ y₀) = e₁ := by
      have h1 := splitCubicCurve_double_addX hchar h₁₂ h₂₃ h₃₁ hns₀ hy₀_ne
      change W.addX x₀ x₀ (W.slope x₀ x₀ y₀ y₀) = _ at h1
      rw [h1]
      have h4y2_ne : 4 * y₀ ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hy₀_ne)
      rw [div_eq_iff h4y2_ne]
      have hsub : ((x₀ - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) ^ 2 = 0 := by
        dsimp [x₀]
        rw [hu₁, hv₂_sq]
        ring
      calc (3 * x₀ ^ 2 - 2 * (e₁ + e₂ + e₃) * x₀ + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
            4 * y₀ ^ 2 * (e₁ + e₂ + e₃ - 2 * x₀)
          = e₁ * (4 * y₀ ^ 2) +
              ((x₀ - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) ^ 2 +
              4 * (y₀ ^ 2 - (x₀ - e₁) * (x₀ - e₂) * (x₀ - e₃)) *
                (e₁ + e₂ + e₃ - 2 * x₀ - e₁) := by ring
        _ = e₁ * (4 * y₀ ^ 2) := by rw [hsub, heq₀, sub_self, mul_zero, zero_mul, add_zero, add_zero]
    -- Since `[2](x₀, y₀)` has `x`-coordinate `e₁`, its `y`-coordinate satisfies `y² = 0`, so `y = 0`.
    let Q₀ : W.Point := Point.some x₀ y₀ hns₀
    have h2Q : (2 : ℕ) • Q₀ =
        Point.some _ _ (W.nonsingular_add hns₀ hns₀ fun hxy ↦ hnegY₀ hxy.2) := by
      rw [two_nsmul]
      exact Point.add_self_of_Y_ne hnegY₀
    refine ⟨Q₀, ?_⟩
    rw [h2Q]
    dsimp [splitCubicRootPt₁]
    have hns_dbl := W.nonsingular_add hns₀ hns₀ fun hxy ↦ hnegY₀ hxy.2
    have heq_dbl := (splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ _ _).mp hns_dbl
    rw [haddX₀, sub_self, zero_mul, zero_mul] at heq_dbl
    have hy_dbl0 : W.addY x₀ x₀ y₀ (W.slope x₀ x₀ y₀ y₀) = 0 := sq_eq_zero_iff.mp heq_dbl
    congr 1

/-- If `(e₁, 0) ∈ 2 · E(F)` on a finite split-cubic curve `splitCubicCurve e₁ e₂ e₃` (`char F ≠ 2`),
then `E(F)` contains an explicit subgroup isomorphic to `ℤ/4ℤ × ℤ/2ℤ` of cardinality `8`, so
`8 ∣ Nat.card E(F)`. -/
theorem eight_dvd_card_splitCubicCurve_of_halved_root₁ {F : Type*} [Field F] [Fintype F]
    (hchar : (2 : F) ≠ 0) {e₁ e₂ e₃ : F}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (hhalv : IsSquare (e₁ - e₂) ∧ IsSquare (e₁ - e₃)) :
    8 ∣ Nat.card (splitCubicCurve e₁ e₂ e₃).toAffine.Point := by
  let G := (splitCubicCurve e₁ e₂ e₃).toAffine.Point
  have : Finite G := by
    let f_inj : G → Option (F × F)
      | 0 => none
      | Point.some x y _ => some (x, y)
    refine Finite.of_injective f_inj ?_
    rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h
    · rfl
    · simp [f_inj] at h
    · simp [f_inj] at h
    · simp [f_inj] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  obtain ⟨Q, hQ⟩ :=
    (exists_two_nsmul_eq_splitCubicRootPt₁_iff hchar h₁₂ h₂₃ h₃₁).mpr hhalv
  let T₁ := splitCubicRootPt₁ hchar h₁₂ h₂₃ h₃₁
  let T₂ := splitCubicRootPt₂ hchar h₁₂ h₂₃ h₃₁
  have hT₁_ne0 : T₁ ≠ 0 := by dsimp [T₁, splitCubicRootPt₁]; simp
  have hT₂_ne0 : T₂ ≠ 0 := by dsimp [T₂, splitCubicRootPt₂]; simp
  have hT₁_ne_T₂ : T₁ ≠ T₂ := by
    dsimp [T₁, T₂, splitCubicRootPt₁, splitCubicRootPt₂]
    intro h
    injection h with hx _
    exact h₁₂ hx
  have h2T₁ : (2 : ℕ) • T₁ = 0 := two_nsmul_splitCubicRootPt₁ hchar h₁₂ h₂₃ h₃₁
  have h2T₂ : (2 : ℕ) • T₂ = 0 := two_nsmul_splitCubicRootPt₂ hchar h₁₂ h₂₃ h₃₁
  have h4Q : (4 : ℕ) • Q = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_comm, mul_smul, hQ, h2T₁]
  -- Map `ZMod 4 × ZMod 2 →+ G` via `(a, b) ↦ a.val • Q + b.val • T₂`.
  let φ : ZMod 4 × ZMod 2 →+ G :=
    { toFun := fun p ↦ p.1.val • Q + p.2.val • T₂
      map_zero' := by simp
      map_add' := fun p₁ p₂ ↦ by
        have hQ_mod : ∀ n : ℕ, (n % 4) • Q = n • Q := fun n ↦ by
          conv_rhs => rw [← Nat.div_add_mod n 4]
          rw [add_nsmul, mul_comm 4 (n / 4), mul_smul, h4Q, smul_zero, zero_add]
        have hT₂_mod : ∀ n : ℕ, (n % 2) • T₂ = n • T₂ := fun n ↦ by
          conv_rhs => rw [← Nat.div_add_mod n 2]
          rw [add_nsmul, mul_comm 2 (n / 2), mul_smul, h2T₂, smul_zero, zero_add]
        dsimp
        rw [ZMod.val_add, ZMod.val_add, hQ_mod, hT₂_mod, add_nsmul, add_nsmul]
        abel }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    dsimp [φ] at hab
    -- Multiply by `2`: `2 • (a.val • Q + b.val • T₂) = a.val • T₁ = 0`.
    have h2ab : (2 : ℕ) • (a.val • Q + b.val • T₂) = 0 := by rw [hab, smul_zero]
    rw [smul_add, ← mul_smul, mul_comm 2 a.val, mul_smul, hQ,
      ← mul_smul, mul_comm 2 b.val, mul_smul, h2T₂, smul_zero, add_zero] at h2ab
    have ha_lt : a.val < 4 := a.val_lt
    have hb_lt : b.val < 2 := b.val_lt
    interval_cases hva : a.val <;> interval_cases hvb : b.val
    · exact Prod.ext (ZMod.val_injective 4 hva) (ZMod.val_injective 2 hvb)
    · exfalso
      rw [zero_nsmul, zero_add, one_nsmul] at hab
      exact hT₂_ne0 hab
    · exfalso
      rw [one_nsmul] at h2ab
      exact hT₁_ne0 h2ab
    · exfalso
      rw [one_nsmul] at h2ab
      exact hT₁_ne0 h2ab
    · exfalso
      rw [zero_nsmul, add_zero, hQ] at hab
      exact hT₁_ne0 hab
    · exfalso
      rw [one_nsmul, hQ] at hab
      have hT₁_eq : T₁ = T₂ := by
        have hneg : T₂ = -T₂ := eq_neg_iff_add_eq_zero.mpr (by rw [← two_nsmul]; exact h2T₂)
        calc T₁ = -T₂ := eq_neg_of_add_eq_zero_left hab
          _ = T₂ := hneg.symm
      exact hT₁_ne_T₂ hT₁_eq
    · exfalso
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, h2T₁, zero_add, one_nsmul] at h2ab
      exact hT₁_ne0 h2ab
    · exfalso
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, h2T₁, zero_add, one_nsmul] at h2ab
      exact hT₁_ne0 h2ab
  have hcard_range : Nat.card φ.range = 8 := by
    have heq := Equiv.ofBijective (φ.rangeRestrict) ⟨fun x y h ↦ hφ_inj (congrArg Subtype.val h),
      φ.rangeRestrict_surjective⟩
    rw [← Nat.card_congr heq, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  rw [← hcard_range]
  exact AddSubgroup.card_addSubgroup_dvd_card φ.range

/-- Permuting the roots `(e₁, e₂, e₃) ↦ (e₂, e₁, e₃)` preserves `splitCubicCurve` identically. -/
theorem splitCubicCurve_swap₁₂ {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    splitCubicCurve e₂ e₁ e₃ = splitCubicCurve e₁ e₂ e₃ := by
  ext <;> simp [splitCubicCurve] <;> ring

/-- Permuting the roots `(e₁, e₂, e₃) ↦ (e₃, e₁, e₂)` preserves `splitCubicCurve` identically. -/
theorem splitCubicCurve_rotate {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    splitCubicCurve e₃ e₁ e₂ = splitCubicCurve e₁ e₂ e₃ := by
  ext <;> simp [splitCubicCurve] <;> ring

/-- Any nonzero odd integer `d : ℤ` whose odd prime divisors are all squares in `ZMod q` (with
`q` prime, `q % 4 = 1`, and `(d : ZMod q) ≠ 0`) reduces to a square in `ZMod q`. -/
private theorem isSquare_intCast_zmod_of_odd_of_prime_factors_sq {q : ℕ} [hq : Fact q.Prime]
    (hq4 : q % 4 = 1) {d : ℤ} (hd_odd : Odd d.natAbs)
    (hprimes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → IsSquare (p : ZMod q)) :
    IsSquare (d : ZMod q) := by
  have hneg1_sq : IsSquare (-1 : ZMod q) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
  have hnat_sq : ∀ n : ℕ, Odd n → (∀ p : ℕ, p.Prime → p ∣ n → IsSquare (p : ZMod q)) →
      IsSquare (n : ZMod q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn_odd hnp
      by_cases hn1 : n = 1
      · subst hn1; rw [Nat.cast_one]; exact IsSquare.one
      · have hn_ne0 : n ≠ 0 := by rintro rfl; simp at hn_odd
        let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        obtain ⟨m, hm_eq⟩ := Nat.minFac_dvd n
        have hm_lt : m < n := by
          have hp_gt1 : 1 < p := hp.one_lt
          have hm_pos : 0 < m := by
            by_contra hm0
            have hm_eq0 : m = 0 := by omega
            rw [hm_eq0, mul_zero] at hm_eq
            exact hn_ne0 hm_eq
          nlinarith
        have hm_odd : Odd m := by
          rw [hm_eq, Nat.odd_mul] at hn_odd
          exact hn_odd.2
        have hmp : ∀ r : ℕ, r.Prime → r ∣ m → IsSquare (r : ZMod q) := fun r hr hrm ↦
          hnp r hr (hm_eq ▸ dvd_mul_of_dvd_right hrm p)
        have hsq_p : IsSquare (p : ZMod q) := hnp p hp hp_dvd
        have hsq_m : IsSquare (m : ZMod q) := ih m hm_lt hm_odd hmp
        rw [hm_eq, Nat.cast_mul]
        exact hsq_p.mul hsq_m
  have habs_sq : IsSquare ((d.natAbs : ℕ) : ZMod q) :=
    hnat_sq d.natAbs hd_odd fun p hp hpd ↦
      hprimes p hp (Int.natCast_dvd.mpr hpd)
  rcases Int.natAbs_eq d with hd_pos | hd_neg
  · rw [hd_pos, Int.cast_natCast]
    exact habs_sq
  · rw [hd_neg, Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul]
    exact hneg1_sq.mul habs_sq

/-- **Theorem B — Universal Split-Conductor Full-Rational-`2`-Torsion Halving Obstruction**
(explaining the missing full rational `2`-torsion case of Banwait & Huang `arXiv:2601.16044v3`,
Theorem 2.14 & Remark 2.15):
Let `e₁, e₂, e₃ ∈ ℤ` have coprime differences `IsCoprime (e₂ - e₁) (e₃ - e₂)`, and let `q` be any
prime with `q % 4 = 1` of good reduction for `splitCubicCurve e₁ e₂ e₃`
(`¬ (q : ℤ) ∣ 2 * (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁)`) such that every odd prime divisor `p` of
`(e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁)` splits in `ℚ(√q)` (`IsSquare (p : ZMod q)`).
Then the unique `2`-torsion root at odd distance from both other roots halves in `E(𝔽_q)`, forcing
`8 ∣ Nat.card E(𝔽_q)` (even when `q ≡ 5 (mod 8)` so `2` does not split in `ℚ(√q)`). -/
theorem eight_dvd_card_splitCubicCurve_of_split_odd_primes
    {e₁ e₂ e₃ : ℤ} (hcop : IsCoprime (e₂ - e₁) (e₃ - e₂))
    {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hgood : ¬ (q : ℤ) ∣ 2 * (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁))
    (hsplit : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (p : ℤ) ∣ (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁) → IsSquare (p : ZMod q)) :
    8 ∣ Nat.card (splitCubicCurve (e₁ : ZMod q) (e₂ : ZMod q) (e₃ : ZMod q)).toAffine.Point := by
  have hchar : (2 : ZMod q) ≠ 0 := by
    intro h20
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
    have hq2 : q = 2 := (Nat.prime_two.eq_one_or_self_of_dvd q hdvd).resolve_left hq.1.ne_one
    omega
  have h₁₂ : (e₁ : ZMod q) ≠ (e₂ : ZMod q) := by
    intro h
    have hdvd : (q : ℤ) ∣ (e₂ - e₁) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (e₂ - e₁) q).mp (by simp [h])
    exact hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd 2) _) _)
  have h₂₃ : (e₂ : ZMod q) ≠ (e₃ : ZMod q) := by
    intro h
    have hdvd : (q : ℤ) ∣ (e₃ - e₂) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (e₃ - e₂) q).mp (by simp [h])
    exact hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _)
  have h₃₁ : (e₃ : ZMod q) ≠ (e₁ : ZMod q) := by
    intro h
    have hdvd : (q : ℤ) ∣ (e₃ - e₁) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (e₃ - e₁) q).mp (by simp [h])
    exact hgood (dvd_mul_of_dvd_right hdvd _)
  -- Helper: any odd integer dividing `(e₂ - e₁)(e₃ - e₂)(e₃ - e₁)` up to sign is a square mod `q`.
  have hsq_of_odd_div :
      ∀ d : ℤ, Odd d.natAbs →
        (∀ p : ℕ, p.Prime → (p : ℤ) ∣ d →
          (p : ℤ) ∣ (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁)) →
        IsSquare (d : ZMod q) := by
    intro d hd_odd hdiv
    refine isSquare_intCast_zmod_of_odd_of_prime_factors_sq hq4 hd_odd fun p hp hpd ↦ ?_
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2_dvd : 2 ∣ d.natAbs := Int.natCast_dvd.mp hpd
      exact Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr h2_dvd)
    exact hsplit p hp hp_ne2 (hdiv p hp hpd)
  -- Since `IsCoprime (e₂ - e₁) (e₃ - e₂)`, they cannot both be even, giving 3 parity cases:
  have hnot_both_even : ¬ (Even (e₂ - e₁).natAbs ∧ Even (e₃ - e₂).natAbs) := by
    rintro ⟨he1, he2⟩
    obtain ⟨u, v, huv⟩ := hcop
    have h2_1 : (2 : ℤ) ∣ (e₂ - e₁) := Int.natCast_dvd.mpr (even_iff_two_dvd.mp he1)
    have h2_2 : (2 : ℤ) ∣ (e₃ - e₂) := Int.natCast_dvd.mpr (even_iff_two_dvd.mp he2)
    have h2_one : (2 : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right h2_1 u)
      (dvd_mul_of_dvd_right h2_2 v)
    norm_num at h2_one
  by_cases he12 : Odd (e₂ - e₁).natAbs
  · by_cases he23 : Odd (e₃ - e₂).natAbs
    · -- Both `e₂ - e₁` and `e₂ - e₃ = -(e₃ - e₂)` are odd, so root `e₂` halves!
      rw [← splitCubicCurve_swap₁₂ (e₁ : ZMod q) (e₂ : ZMod q) (e₃ : ZMod q)]
      refine eight_dvd_card_splitCubicCurve_of_halved_root₁ hchar h₁₂.symm h₃₁.symm h₂₃.symm ⟨?_, ?_⟩
      · simpa using hsq_of_odd_div (e₂ - e₁) he12 fun p _ hpd ↦
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpd _) _
      · have hodd_neg : Odd (e₂ - e₃).natAbs := by
          rw [show e₂ - e₃ = -(e₃ - e₂) by ring, Int.natAbs_neg]; exact he23
        simpa using hsq_of_odd_div (e₂ - e₃) hodd_neg fun p _ hpd ↦
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (by rw [show e₃ - e₂ = -(e₂ - e₃) by ring]; exact dvd_neg.mpr hpd) _) _
    · -- `e₂ - e₁` is odd and `e₃ - e₂` is even, so `e₃ - e₁ = (e₂ - e₁) + (e₃ - e₂)` is odd: root `e₁` halves!
      have he23_ev : Even (e₃ - e₂).natAbs := Nat.not_odd_iff_even.mp he23
      have he31_odd : Odd (e₃ - e₁).natAbs := by
        rw [Int.natAbs_odd] at he12 ⊢
        have he23_z : Even (e₃ - e₂) := Int.natAbs_even.mp he23_ev
        rw [show e₃ - e₁ = (e₂ - e₁) + (e₃ - e₂) by ring]
        exact he12.add_even he23_z
      refine eight_dvd_card_splitCubicCurve_of_halved_root₁ hchar h₁₂ h₂₃ h₃₁ ⟨?_, ?_⟩
      · have hodd_neg : Odd (e₁ - e₂).natAbs := by
          rw [show e₁ - e₂ = -(e₂ - e₁) by ring, Int.natAbs_neg]; exact he12
        simpa using hsq_of_odd_div (e₁ - e₂) hodd_neg fun p _ hpd ↦
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (by rw [show e₂ - e₁ = -(e₁ - e₂) by ring]; exact dvd_neg.mpr hpd) _) _
      · have hodd_neg : Odd (e₁ - e₃).natAbs := by
          rw [show e₁ - e₃ = -(e₃ - e₁) by ring, Int.natAbs_neg]; exact he31_odd
        simpa using hsq_of_odd_div (e₁ - e₃) hodd_neg fun p _ hpd ↦
          dvd_mul_of_dvd_right
            (by rw [show e₃ - e₁ = -(e₁ - e₃) by ring]; exact dvd_neg.mpr hpd) _
  · -- `e₂ - e₁` is even, so `e₃ - e₂` is odd and `e₃ - e₁` is odd: root `e₃` halves!
    have he12_ev : Even (e₂ - e₁).natAbs := Nat.not_odd_iff_even.mp he12
    have he23_odd : Odd (e₃ - e₂).natAbs :=
      Nat.not_even_iff_odd.mp fun he23_ev ↦ hnot_both_even ⟨he12_ev, he23_ev⟩
    have he31_odd : Odd (e₃ - e₁).natAbs := by
      rw [Int.natAbs_odd] at he23_odd ⊢
      have he12_z : Even (e₂ - e₁) := Int.natAbs_even.mp he12_ev
      rw [show e₃ - e₁ = (e₂ - e₁) + (e₃ - e₂) by ring]
      exact he12_z.add_odd he23_odd
    rw [← splitCubicCurve_rotate (e₁ : ZMod q) (e₂ : ZMod q) (e₃ : ZMod q)]
    refine eight_dvd_card_splitCubicCurve_of_halved_root₁ hchar h₃₁ h₁₂ h₂₃ ⟨?_, ?_⟩
    · simpa using hsq_of_odd_div (e₃ - e₁) he31_odd fun p _ hpd ↦
        dvd_mul_of_dvd_right hpd _
    · simpa using hsq_of_odd_div (e₃ - e₂) he23_odd fun p _ hpd ↦
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpd _) _

end SplitCubicHalvingObstruction


/-! ## Section 3: Semistable `X₀(21)` (`Cremona 21a1`), the Infinite Full-`2`-Torsion Twist Family `x021TwistMin q` (`q ≡ 5, 17, 41 mod 84`), Exact `2`-Sylow `padicValNat 2 #(21a1)(𝔽_q) = 3`, and Real-Period Scaling -/

section X021TwistFamilyInvariants

/-- **Exact Real-Period Scaling Across Positive Quadratic Twists of Split Cubic Curves**:
For any `e₁, e₂, e₃ : ℚ` and positive rational `d > 0`,
`realPeriod (splitCubicCurve (d * e₁) (d * e₂) (d * e₃)) = realPeriod (splitCubicCurve e₁ e₂ e₃) / √d`. -/
theorem realPeriod_splitCubicCurve_pos_twist (e₁ e₂ e₃ : ℚ) {d : ℚ} (hd : 0 < d) :
    realPeriod (splitCubicCurve (d * e₁) (d * e₂) (d * e₃)) =
      realPeriod (splitCubicCurve e₁ e₂ e₃) / Real.sqrt (d : ℝ) := by
  let W := splitCubicCurve e₁ e₂ e₃
  let W_d := splitCubicCurve (d * e₁) (d * e₂) (d * e₃)
  set dr : ℝ := (d : ℝ)
  have hdr_pos : 0 < dr := Rat.cast_pos.mpr hd
  have hdr3_pos : 0 < dr ^ 3 := pow_pos hdr_pos 3
  have hsq_pos : 0 < Real.sqrt dr := Real.sqrt_pos.mpr hdr_pos
  have hcubic_scale : ∀ t : ℝ, realCubic W_d (dr * t) = dr ^ 3 * realCubic W t := by
    intro t
    dsimp [W_d, W, dr]
    simp only [realCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      splitCubicCurve]
    push_cast
    ring
  let f : ℝ → ℝ := fun t ↦ dr * t
  have hf_inj : Set.InjOn f (realPosLocus W) := by
    intro t₁ _ t₂ _ h
    exact mul_left_cancel₀ hdr_pos.ne' h
  have hf_deriv : ∀ t ∈ realPosLocus W, HasDerivWithinAt f dr (realPosLocus W) t := by
    intro t _
    have hd1 : HasDerivAt f (dr * 1) t := (hasDerivAt_id t).const_mul dr
    rw [mul_one] at hd1
    exact hd1.hasDerivWithinAt
  have himg : f '' realPosLocus W = realPosLocus W_d := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 0 < realCubic W_d (dr * t)
      rw [hcubic_scale t]
      exact mul_pos hdr3_pos ht
    · intro hx
      refine ⟨x / dr, ?_, mul_div_cancel₀ x hdr_pos.ne'⟩
      change 0 < realCubic W (x / dr)
      have h1 : realCubic W_d (dr * (x / dr)) = dr ^ 3 * realCubic W (x / dr) :=
        hcubic_scale (x / dr)
      rw [mul_div_cancel₀ x hdr_pos.ne'] at h1
      exact pos_of_mul_pos_right (h1 ▸ hx) hdr3_pos.le
  unfold realPeriod
  rw [← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_realPosLocus W) hf_deriv hf_inj
      (fun x ↦ 2 / Real.sqrt (realCubic W_d x))]
  have hsqrt_dr3 : Real.sqrt (dr ^ 3) = dr * Real.sqrt dr := by
    calc Real.sqrt (dr ^ 3) = Real.sqrt (dr ^ 2 * dr) := by ring_nf
      _ = Real.sqrt (dr ^ 2) * Real.sqrt dr := Real.sqrt_mul (sq_nonneg dr) dr
      _ = dr * Real.sqrt dr := by rw [Real.sqrt_sq hdr_pos.le]
  rw [div_eq_mul_inv, ← MeasureTheory.integral_mul_const]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_realPosLocus W) fun t ht ↦ ?_
  dsimp [f]
  rw [abs_of_pos hdr_pos, hcubic_scale t, Real.sqrt_mul hdr3_pos.le, hsqrt_dr3]
  have hrt_pos : 0 < Real.sqrt (realCubic W t) := Real.sqrt_pos.mpr ht
  have hrt_ne : Real.sqrt (realCubic (splitCubicCurve e₁ e₂ e₃) t) ≠ 0 := hrt_pos.ne'
  dsimp [W]
  field_simp [hdr_pos.ne', hsq_pos.ne', hrt_ne]

/-- Global minimal Weierstrass model `y² + x y = x³ - 4 x - 1` of the semistable modular curve
`X₀(21)` (`Cremona 21a1`, minimal discriminant `Δ = 3969 = 3^4 · 7^2`, conductor `N = 21 = 3 · 7`,
`#(21a1)(ℚ)_tors = 8`). -/
def x021MinCurve : WeierstrassCurve ℚ where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := -4
  a₆ := -1

/-- Global minimal Weierstrass model `y² + x y = x³ + ((q - 1) / 4) x² - 4 q² x - q³` of the
quadratic twist `(21a1)^{(q)}` (integral and globally minimal over `ℤ` whenever `q` is a prime with
`q % 4 = 1`, having minimal discriminant `Δ = 3969 · q^6`, odd and hence good reduction at `2`). -/
def x021TwistMin (q : ℕ) : WeierstrassCurve ℚ where
  a₁ := 1
  a₂ := ((q : ℚ) - 1) / 4
  a₃ := 0
  a₄ := -4 * (q : ℚ) ^ 2
  a₆ := -(q : ℚ) ^ 3

/-- Split-cubic full-`2`-torsion model `Y² = (X + 8)(X + 1)(X - 8)` of `X₀(21)` (`21a1`). -/
def x021CubicCurve : WeierstrassCurve ℚ :=
  splitCubicCurve (-8 : ℚ) (-1) 8

/-- Split-cubic full-`2`-torsion model `Y² = (X + 8 q)(X + q)(X - 8 q)` of `(21a1)^{(q)}`. -/
def x021TwistCubic (q : ℕ) : WeierstrassCurve ℚ :=
  splitCubicCurve (-8 * (q : ℚ)) (-(q : ℚ)) (8 * (q : ℚ))

/-- Explicit rational Weierstrass isomorphism `(u, r, s, t) = (2, 0, 1, 0)` (`X = 4 x, Y = 8 y + 4 x`)
transforming `x021TwistCubic q` onto the global minimal model `x021TwistMin q`. -/
def x021CubicToMinChange : VariableChange ℚ where
  u := Units.mk0 2 (by norm_num)
  r := 0
  s := 1
  t := 0

@[simp]
theorem x021TwistMin_one : x021TwistMin 1 = x021MinCurve := by
  ext <;> simp [x021TwistMin, x021MinCurve]

@[simp]
theorem x021TwistCubic_one : x021TwistCubic 1 = x021CubicCurve := by
  ext <;> simp [x021TwistCubic, x021CubicCurve, splitCubicCurve]

theorem x021CubicToMinChange_smul (q : ℕ) :
    x021CubicToMinChange • x021TwistCubic q = x021TwistMin q := by
  ext <;>
    simp [x021CubicToMinChange, x021TwistCubic, x021TwistMin, splitCubicCurve,
      WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val] <;>
    ring

theorem x021CubicToMinChange_smul_base :
    x021CubicToMinChange • x021CubicCurve = x021MinCurve := by
  simpa using x021CubicToMinChange_smul 1

theorem x021MinCurve_Δ : x021MinCurve.Δ = 3969 := by
  simp [x021MinCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

theorem x021MinCurve_c₄ : x021MinCurve.c₄ = 193 := by
  simp [x021MinCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem x021TwistMin_Δ (q : ℕ) : (x021TwistMin q).Δ = 3969 * (q : ℚ) ^ 6 := by
  rw [← x021CubicToMinChange_smul q, WeierstrassCurve.variableChange_Δ]
  dsimp [x021CubicToMinChange, x021TwistCubic]
  rw [splitCubicCurve_Δ]
  norm_num
  ring

theorem x021TwistMin_c₄ (q : ℕ) : (x021TwistMin q).c₄ = 193 * (q : ℚ) ^ 2 := by
  rw [← x021CubicToMinChange_smul q, WeierstrassCurve.variableChange_c₄]
  dsimp [x021CubicToMinChange, x021TwistCubic]
  rw [splitCubicCurve_c₄]
  norm_num
  ring

theorem x021TwistCubic_isElliptic {q : ℕ} (hq : q ≠ 0) : (x021TwistCubic q).IsElliptic := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  refine splitCubicCurve_isElliptic (by norm_num) ?_ ?_ ?_
  · intro h; apply hqQ; linarith
  · intro h; apply hqQ; linarith
  · intro h; apply hqQ; linarith

theorem x021TwistMin_isElliptic {q : ℕ} (hq : q ≠ 0) : (x021TwistMin q).IsElliptic := by
  let _ : (x021TwistCubic q).IsElliptic := x021TwistCubic_isElliptic hq
  rw [← x021CubicToMinChange_smul q]
  infer_instance

instance instIsEllipticX021MinCurve : x021MinCurve.IsElliptic := by
  simpa using x021TwistMin_isElliptic (q := 1) one_ne_zero

instance instIsEllipticX021CubicCurve : x021CubicCurve.IsElliptic := by
  simpa using x021TwistCubic_isElliptic (q := 1) one_ne_zero

/-- **Exact Non-Integral `j`-Invariant (`j = 7189057 / 3969 ∉ ℤ`) Across All `x021TwistMin q` (`q ≠ 0`)**:
Every elliptic curve over `ℚ` with Complex Multiplication has an integral `j`-invariant (`j ∈ ℤ`),
so `j(x021TwistMin q) = 193³ / 3969 = 7189057 / 3969 ∉ ℤ` certifies unconditionally that
`x021MinCurve` (`21a1`) and every quadratic twist `x021TwistMin q` (`q ≠ 0`) are **non-CM**
elliptic curves over `ℚ`. -/
theorem x021TwistMin_j_eq_and_not_int {q : ℕ} (hq : q ≠ 0) :
    have : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hq
    (x021TwistMin q).j = (7189057 : ℚ) / 3969 ∧ ¬ ∃ n : ℤ, (n : ℚ) = (x021TwistMin q).j := by
  have : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hq
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hj : (x021TwistMin q).j = (7189057 : ℚ) / 3969 := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
      x021TwistMin_c₄, x021TwistMin_Δ]
    have hq6 : (q : ℚ) ^ 6 ≠ 0 := pow_ne_zero 6 hqQ
    field_simp [hq6]
    norm_num
  refine ⟨hj, ?_⟩
  rintro ⟨n, hn⟩
  rw [hj] at hn
  have h3969 : (3969 : ℤ) * n = 7189057 := by
    have hq_eq : ((3969 * n : ℤ) : ℚ) = (7189057 : ℚ) := by push_cast; linarith
    exact Int.cast_injective hq_eq
  omega

/-- Admissible inert-conductor twist primes for `X₀(21)` (`21a1`): primes `q` satisfying
`q ≡ 1 (mod 4)`, `(q / 3) = -1` (`q % 3 = 2`), and `(q / 7) = -1` (`q % 7 ∈ {3, 5, 6}`),
which are precisely the primes `q ≡ 5, 17, 41 (mod 84)`. -/
def IsX021AdmissiblePrime (q : ℕ) : Prop :=
  q.Prime ∧ (q % 84 = 5 ∨ q % 84 = 17 ∨ q % 84 = 41)

theorem isX021AdmissiblePrime_iff_mod {q : ℕ} :
    IsX021AdmissiblePrime q ↔
      q.Prime ∧ q % 4 = 1 ∧ q % 3 = 2 ∧ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) := by
  unfold IsX021AdmissiblePrime
  constructor
  · rintro ⟨hp, h84⟩
    refine ⟨hp, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨hp, h4, h3, h7⟩
    refine ⟨hp, ?_⟩
    omega

/-- **Infinitude of the Admissible Semistable Twist Primes `q ≡ 5, 17, 41 (mod 84)`**:
Each of the three coprime residue classes `5, 17, 41 (mod 84)` contains infinitely many primes by
Dirichlet's theorem (`Nat.infinite_setOfPred_prime_and_modEq`). -/
theorem infinite_primes_x021_admissible :
    Set.Infinite {q : ℕ | IsX021AdmissiblePrime q} := by
  have h5 : Set.Infinite {q : ℕ | q.Prime ∧ q % 84 = 5} := by
    have hinf := Nat.infinite_setOfPred_prime_and_modEq (q := 84) (a := 5)
      (by decide) (by decide)
    convert hinf using 1
    ext q
    simp [Nat.ModEq]
  refine h5.mono ?_
  intro q hq
  exact ⟨hq.1, Or.inl hq.2⟩

/-- Quadratic non-residue conditions in `ZMod q` for any admissible prime `IsX021AdmissiblePrime q`:
`3`, `-3`, `7`, and `-7` are all non-squares in `ZMod q` (while `-1` is a square since `q % 4 = 1`). -/
theorem not_isSquare_three_negThree_seven_negSeven_of_x021Admissible {q : ℕ}
    (hadm : IsX021AdmissiblePrime q) :
    ¬ IsSquare (3 : ZMod q) ∧ ¬ IsSquare (-3 : ZMod q) ∧
    ¬ IsSquare (7 : ZMod q) ∧ ¬ IsSquare (-7 : ZMod q) := by
  obtain ⟨hq_prime, hq4, hq3, hq7⟩ := isX021AdmissiblePrime_iff_mod.mp hadm
  let _ : Fact q.Prime := ⟨hq_prime⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hneg1_sq : IsSquare (-1 : ZMod q) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
  have hnot3 : ¬ IsSquare (3 : ZMod q) := by
    change ¬ IsSquare ((3 : ℕ) : ZMod q)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := 3) hq4 (by decide)]
    have hq_mod3 : (q : ZMod 3) = (2 : ZMod 3) := by
      have hdiv := (Nat.div_add_mod q 3).symm
      rw [hq3] at hdiv
      have hc := congrArg (Nat.cast : ℕ → ZMod 3) hdiv
      have h30 : (3 : ZMod 3) = 0 := rfl
      push_cast at hc
      simpa [h30] using hc
    rw [hq_mod3]
    rintro ⟨u, hu⟩
    fin_cases u <;> revert hu <;> decide
  have hnot_neg3 : ¬ IsSquare (-3 : ZMod q) := by
    intro hneg3
    apply hnot3
    have hprod : IsSquare ((-1 : ZMod q) * (-3 : ZMod q)) := hneg1_sq.mul hneg3
    simpa using hprod
  have hnot7 : ¬ IsSquare (7 : ZMod q) := by
    change ¬ IsSquare ((7 : ℕ) : ZMod q)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := 7) hq4 (by decide)]
    have hdiv := (Nat.div_add_mod q 7).symm
    rcases hq7 with h7_3 | h7_5 | h7_6
    · rw [h7_3] at hdiv
      have hc := congrArg (Nat.cast : ℕ → ZMod 7) hdiv
      have h70 : (7 : ZMod 7) = 0 := rfl
      push_cast at hc
      have hqm : (q : ZMod 7) = 3 := by simpa [h70] using hc
      rw [hqm]
      rintro ⟨u, hu⟩
      fin_cases u <;> revert hu <;> decide
    · rw [h7_5] at hdiv
      have hc := congrArg (Nat.cast : ℕ → ZMod 7) hdiv
      have h70 : (7 : ZMod 7) = 0 := rfl
      push_cast at hc
      have hqm : (q : ZMod 7) = 5 := by simpa [h70] using hc
      rw [hqm]
      rintro ⟨u, hu⟩
      fin_cases u <;> revert hu <;> decide
    · rw [h7_6] at hdiv
      have hc := congrArg (Nat.cast : ℕ → ZMod 7) hdiv
      have h70 : (7 : ZMod 7) = 0 := rfl
      push_cast at hc
      have hqm : (q : ZMod 7) = 6 := by simpa [h70] using hc
      rw [hqm]
      rintro ⟨u, hu⟩
      fin_cases u <;> revert hu <;> decide
  have hnot_neg7 : ¬ IsSquare (-7 : ZMod q) := by
    intro hneg7
    apply hnot7
    have hprod : IsSquare ((-1 : ZMod q) * (-7 : ZMod q)) := hneg1_sq.mul hneg7
    simpa using hprod
  exact ⟨hnot3, hnot_neg3, hnot7, hnot_neg7⟩

/-- Integral minimal Weierstrass model `y² + x y = x³ - 4 x - 1` of `X₀(21)` (`21a1`) over `ℤ`. -/
def x021MinCurveInt : WeierstrassCurve ℤ where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := -4
  a₆ := -1

@[simp]
theorem x021MinCurveInt_baseChange_rat : x021MinCurveInt.baseChange ℚ = x021MinCurve := by
  ext <;> simp [x021MinCurveInt, x021MinCurve]

/-- **Exact `2`-Sylow Valuation `padicValNat 2 #(21a1)(𝔽_q) = 3` for Every Prime `q ≡ 5, 17, 41 (mod 84)`**:
Unlike split-conductor primes (`q % 3 = 1` and `(q / 7) = 1`) where additional `2`-power torsion
splits over `𝔽_q`, at every prime `q` with `IsX021AdmissiblePrime q` the `2`-primary subgroup of
`(x021MinCurveInt.baseChange (ZMod q)).toAffine.Point` has exact order `8` (`ℤ/4ℤ × ℤ/2ℤ`), so
`padicValNat 2 (Nat.card (x021MinCurveInt.baseChange (ZMod q)).toAffine.Point) = 3`. -/
theorem padicValNat_two_card_x021MinCurve_zmod_eq_three {q : ℕ}
    (hadm : IsX021AdmissiblePrime q) :
    padicValNat 2 (Nat.card (x021MinCurveInt.baseChange (ZMod q)).toAffine.Point) = 3 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hq_prime, hq4, hq3, hq7⟩ := isX021AdmissiblePrime_iff_mod.mp hadm
  let _ : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨hnot_sq3, hnot_sq_neg3, hnot_sq7, hnot_sq_neg7⟩ :=
    not_isSquare_three_negThree_seven_negSeven_of_x021Admissible hadm
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3_ne : (3 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h0
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide) q hdvd) with rfl | rfl <;> omega
  have h7_ne : (7 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 7 := (ZMod.natCast_eq_zero_iff 7 q).mp h0
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide) q hdvd) with rfl | rfl <;> omega
  have h4_ne : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
  -- Transport `x021MinCurveInt.baseChange (ZMod q)` across `C_q = ⟨2, 0, 1, 0⟩` to `splitCubicCurve (-8) (-1) 8`:
  let W_q := splitCubicCurve (-8 : ZMod q) (-1) 8
  let C_q : VariableChange (ZMod q) := ⟨Units.mk0 (2 : ZMod q) h2_ne, 0, 1, 0⟩
  have hCq_smul : C_q • W_q = x021MinCurveInt.baseChange (ZMod q) := by
    have h16 : (16 : ZMod q) ≠ 0 := by
      rw [show (16 : ZMod q) = 4 * 4 by norm_num]; exact mul_ne_zero h4_ne h4_ne
    have h64 : (64 : ZMod q) ≠ 0 := by
      rw [show (64 : ZMod q) = 4 * 16 by norm_num]; exact mul_ne_zero h4_ne h16
    ext
    · simp only [WeierstrassCurve.variableChange_a₁, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_q, W_q, splitCubicCurve, x021MinCurveInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_one]
      simpa using inv_mul_cancel₀ h2_ne
    · simp only [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_q, W_q, splitCubicCurve, x021MinCurveInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_zero]
      ring
    · simp only [WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_q, W_q, splitCubicCurve, x021MinCurveInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_zero]
      ring
    · simp only [WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_q, W_q, splitCubicCurve, x021MinCurveInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_neg, map_ofNat]
      rw [inv_pow, show (2 : ZMod q) ^ 4 = 16 by norm_num]
      apply mul_left_cancel₀ h16
      linear_combination -64 * mul_inv_cancel₀ h16
    · simp only [WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_q, W_q, splitCubicCurve, x021MinCurveInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_neg, map_one]
      rw [inv_pow, show (2 : ZMod q) ^ 6 = 64 by norm_num]
      apply mul_left_cancel₀ h64
      linear_combination -64 * mul_inv_cancel₀ h64
  have hcard_eq :
      Nat.card (x021MinCurveInt.baseChange (ZMod q)).toAffine.Point =
        Nat.card W_q.toAffine.Point := by
    rw [← hCq_smul]
    exact Nat.card_congr (variableChangePointEquiv C_q W_q).toEquiv
  rw [hcard_eq]
  let G := W_q.toAffine.Point
  have : Finite G := by
    let f_inj : G → Option (ZMod q × ZMod q)
      | 0 => none
      | Point.some x y _ => some (x, y)
    refine Finite.of_injective f_inj ?_
    rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h
    · rfl
    · simp [f_inj] at h
    · simp [f_inj] at h
    · simp [f_inj] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  have h237_ne : ∀ (a b c : ℕ), ((2 : ZMod q) ^ a * (3 : ZMod q) ^ b * (7 : ZMod q) ^ c) ≠ 0 :=
    fun a b c ↦ mul_ne_zero (mul_ne_zero (pow_ne_zero a h2_ne) (pow_ne_zero b h3_ne))
      (pow_ne_zero c h7_ne)
  have h12 : (-8 : ZMod q) ≠ -1 := by
    intro h
    exact h7_ne (by simpa [show (7 : ZMod q) = (-1 : ZMod q) - (-8 : ZMod q) by norm_num] using sub_eq_zero.mpr h.symm)
  have h23 : (-1 : ZMod q) ≠ 8 := by
    intro h
    have h9 : (9 : ZMod q) = 0 := by linear_combination -h
    exact h237_ne 0 2 0 (by simpa [show (3 : ZMod q) ^ 2 = 9 by norm_num] using h9)
  have h31 : (8 : ZMod q) ≠ -8 := by
    intro h
    have h16 : (16 : ZMod q) = 0 := by linear_combination h
    exact h237_ne 4 0 0 (by simpa [show (2 : ZMod q) ^ 4 = 16 by norm_num] using h16)
  -- Root `(8, 0)` halves in `G` (`8 - (-8) = 4²` and `8 - (-1) = 3²`), so `8 ∣ Nat.card G`.
  have h8_dvd : 8 ∣ Nat.card G := by
    dsimp [G, W_q]
    rw [← splitCubicCurve_rotate (-8 : ZMod q) (-1) 8]
    refine eight_dvd_card_splitCubicCurve_of_halved_root₁ h2_ne h31 h12 h23 ⟨?_, ?_⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  have hge3 : 3 ≤ padicValNat 2 (Nat.card G) :=
    (padicValNat_dvd_iff_le hcard_pos.ne').mp (show 2 ^ 3 ∣ Nat.card G from h8_dvd)
  have hdouble_x_iff :
      ∀ {u v : ZMod q} (hns : W_q.toAffine.Nonsingular u v) (hv : v ≠ 0),
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) =
          (u ^ 4 + 128 * u ^ 2 + 512 * u + 4352) / (4 * v ^ 2) := by
    intro u v hns hv
    have h1 := splitCubicCurve_double_addX h2_ne h12 h23 h31 hns hv
    change W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) = _ at h1
    have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 u v).mp hns
    have h4v2_ne : 4 * v ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hv)
    rw [h1, div_eq_div_iff h4v2_ne h4v2_ne]
    calc ((3 * u ^ 2 - 2 * (-8 + -1 + 8) * u + (-8 * -1 + -1 * 8 + 8 * -8)) ^ 2 +
            4 * v ^ 2 * (-8 + -1 + 8 - 2 * u)) * (4 * v ^ 2)
        = ((3 * u ^ 2 + 2 * u - 64) ^ 2 + 4 * ((u - -8) * (u - -1) * (u - 8)) * (-1 - 2 * u)) *
            (4 * v ^ 2) := by
            congr 1
            rw [heq]; ring
      _ = (u ^ 4 + 128 * u ^ 2 + 512 * u + 4352) * (4 * v ^ 2) := by ring
  have hno_double_x :
      ∀ {u v : ZMod q} (hns : W_q.toAffine.Nonsingular u v) (hv : v ≠ 0),
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) ≠ -8 ∧
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) ≠ -1 ∧
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) ≠ -4 ∧
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) ≠ 20 ∧
        (W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) = 8 → u = -4 ∨ u = 20) := by
    intro u v hns hv
    set x2 := W_q.toAffine.addX u u (W_q.toAffine.slope u u v v)
    have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 u v).mp hns
    have h4v2_ne : 4 * v ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hv)
    have hx2_eq : x2 * (4 * v ^ 2) = u ^ 4 + 128 * u ^ 2 + 512 * u + 4352 := by
      change W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) * (4 * v ^ 2) = _
      rw [hdouble_x_iff hns hv, div_mul_cancel₀ _ h4v2_ne]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `x2 ≠ -8`: `((u + 8)² - 112)² = 0 ⟹ ((u + 8)/4)² = 7`.
      intro hx
      have h0 : ((u + 8) ^ 2 - 112) ^ 2 = 0 := by
        calc ((u + 8) ^ 2 - 112) ^ 2
            = (u ^ 4 + 128 * u ^ 2 + 512 * u + 4352) - (-8) * (4 * ((u - -8) * (u - -1) * (u - 8))) := by
              ring
          _ = x2 * (4 * v ^ 2) - (-8) * (4 * v ^ 2) := by rw [← hx2_eq, ← heq]
          _ = 0 := by rw [hx]; ring
      have h112 : (u + 8) ^ 2 = 112 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      refine hnot_sq7 ⟨(u + 8) / 4, ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h4_ne)]
      linear_combination -h112
    · -- `x2 ≠ -1`: `((u + 1)² + 63)² = 0 ⟹ ((u + 1)/3)² = -7`.
      intro hx
      have h0 : ((u + 1) ^ 2 + 63) ^ 2 = 0 := by
        calc ((u + 1) ^ 2 + 63) ^ 2
            = (u ^ 4 + 128 * u ^ 2 + 512 * u + 4352) - (-1) * (4 * ((u - -8) * (u - -1) * (u - 8))) := by
              ring
          _ = x2 * (4 * v ^ 2) - (-1) * (4 * v ^ 2) := by rw [← hx2_eq, ← heq]
          _ = 0 := by rw [hx]; ring
      have h63 : (u + 1) ^ 2 + 63 = 0 := sq_eq_zero_iff.mp h0
      refine hnot_sq_neg7 ⟨(u + 1) / 3, ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h3_ne)]
      linear_combination -h63
    · -- `x2 ≠ -4`: `((u - 2)² + 12)((u + 10)² + 108) = 0 ⟹ IsSquare (-3)`.
      intro hx
      have h0 : ((u - 2) ^ 2 + 12) * ((u + 10) ^ 2 + 108) = 0 := by
        calc ((u - 2) ^ 2 + 12) * ((u + 10) ^ 2 + 108)
            = (u ^ 4 + 128 * u ^ 2 + 512 * u + 4352) - (-4) * (4 * ((u - -8) * (u - -1) * (u - 8))) := by
              ring
          _ = x2 * (4 * v ^ 2) - (-4) * (4 * v ^ 2) := by rw [← hx2_eq, ← heq]
          _ = 0 := by rw [hx]; ring
      rcases mul_eq_zero.mp h0 with h12_0 | h108_0
      · refine hnot_sq_neg3 ⟨(u - 2) / 2, ?_⟩
        rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h2_ne)]
        linear_combination -h12_0
      · have h6_ne : (6 : ZMod q) ≠ 0 := by
          rw [show (6 : ZMod q) = 2 ^ 1 * 3 ^ 1 * 7 ^ 0 by norm_num]
          exact h237_ne 1 1 0
        refine hnot_sq_neg3 ⟨(u + 10) / 6, ?_⟩
        rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h6_ne)]
        linear_combination -h108_0
    · -- `x2 ≠ 20`: `((u - 20)²)² - 3 (28 (u - 8))² = 0 ⟹ IsSquare 3`.
      intro hx
      have h0 : ((u - 20) ^ 2) ^ 2 - 3 * (28 * (u - 8)) ^ 2 = 0 := by
        calc ((u - 20) ^ 2) ^ 2 - 3 * (28 * (u - 8)) ^ 2
            = (u ^ 4 + 128 * u ^ 2 + 512 * u + 4352) - 20 * (4 * ((u - -8) * (u - -1) * (u - 8))) := by
              ring
          _ = x2 * (4 * v ^ 2) - 20 * (4 * v ^ 2) := by rw [← hx2_eq, ← heq]
          _ = 0 := by rw [hx]; ring
      have h28_ne : (28 : ZMod q) ≠ 0 := by
        rw [show (28 : ZMod q) = 2 ^ 2 * 3 ^ 0 * 7 ^ 1 by norm_num]
        exact h237_ne 2 0 1
      have hden_ne : 28 * (u - 8) ≠ 0 := by
        refine mul_ne_zero h28_ne fun hu8 ↦ ?_
        rw [sub_eq_zero.mp hu8, sub_self, mul_zero] at heq
        exact hv (sq_eq_zero_iff.mp heq)
      refine hnot_sq3 ⟨(u - 20) ^ 2 / (28 * (u - 8)), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hden_ne)]
      linear_combination -h0
    · -- `x2 = 8 ⟹ (u + 4)² (u - 20)² = 0 ⟹ u = -4 ∨ u = 20`.
      intro hx
      have h0 : (u + 4) ^ 2 * (u - 20) ^ 2 = 0 := by
        calc (u + 4) ^ 2 * (u - 20) ^ 2
            = (u ^ 4 + 128 * u ^ 2 + 512 * u + 4352) - 8 * (4 * ((u - -8) * (u - -1) * (u - 8))) := by
              ring
          _ = x2 * (4 * v ^ 2) - 8 * (4 * v ^ 2) := by rw [← hx2_eq, ← heq]
          _ = 0 := by rw [hx]; ring
      rcases mul_eq_zero.mp h0 with hm4 | h20
      · exact Or.inl (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hm4))
      · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h20))
  have hx_mem_five :
      ∀ (k : ℕ) (Q : G), (2 ^ k) • Q = 0 →
        match Q with
        | 0 => True
        | Point.some u _ _ => u = -8 ∨ u = -1 ∨ u = 8 ∨ u = -4 ∨ u = 20 := by
    intro k
    induction k with
    | zero =>
      intro Q hQ
      rw [pow_zero, one_nsmul] at hQ
      subst hQ; trivial
    | succ k ih =>
      intro Q hQ
      have h2Q : (2 ^ k) • ((2 : ℕ) • Q) = 0 := by
        rw [← mul_smul, ← pow_succ]
        exact hQ
      have hih := ih ((2 : ℕ) • Q) h2Q
      rcases Q with _ | ⟨u, v, hns⟩
      · trivial
      · by_cases hv0 : v = 0
        · have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 u v).mp hns
          rw [hv0, zero_pow two_ne_zero] at heq
          rcases mul_eq_zero.mp heq.symm with h12_0 | h3_0
          · rcases mul_eq_zero.mp h12_0 with h1_0 | h2_0
            · exact Or.inl (sub_eq_zero.mp h1_0)
            · exact Or.inr (Or.inl (sub_eq_zero.mp h2_0))
          · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3_0)))
        · have hnegY : v ≠ W_q.toAffine.negY u v := by
            simp only [WeierstrassCurve.Affine.negY, W_q, splitCubicCurve, zero_mul, sub_zero]
            intro h
            exact hv0 ((mul_eq_zero.mp (show (2 : ZMod q) * v = 0 by linear_combination h)).resolve_left
              h2_ne)
          have h2Q_eq : (2 : ℕ) • (Point.some u v hns : G) =
              Point.some _ _ (W_q.toAffine.nonsingular_add hns hns fun hxy ↦ hnegY hxy.2) := by
            rw [two_nsmul]; exact Point.add_self_of_Y_ne hnegY
          rw [h2Q_eq] at hih
          dsimp only at hih
          obtain ⟨hn_m8, hn_m1, hn_m4, hn_20, himp_8⟩ := hno_double_x hns hv0
          rcases hih with hm8 | hm1 | h8 | hm4 | h20
          · exact (hn_m8 hm8).elim
          · exact (hn_m1 hm1).elim
          · rcases himp_8 h8 with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact (hn_m4 hm4).elim
          · exact (hn_20 h20).elim
  have hcard_prim_le8 : Nat.card (primaryTorsionSubgroup G 2) ≤ 8 := by
    let encode : primaryTorsionSubgroup G 2 → Fin 8 := fun ⟨Q, hQ⟩ ↦
      match Q with
      | 0 => 0
      | Point.some u v _ =>
          if u = -8 then 1
          else if u = -1 then 2
          else if u = 8 then 3
          else if u = -4 then (if v = 12 then 4 else 5)
          else (if v = 84 then 6 else 7)
    have henc_inj : Function.Injective encode := by
      rintro ⟨Q₁, k₁, hQ₁⟩ ⟨Q₂, k₂, hQ₂⟩ henc
      apply Subtype.ext
      have hm₁ := hx_mem_five k₁ Q₁ hQ₁
      have hm₂ := hx_mem_five k₂ Q₂ hQ₂
      have hv_of_root : ∀ {u v : ZMod q}, W_q.toAffine.Nonsingular u v →
          (u = -8 ∨ u = -1 ∨ u = 8) → v = 0 := by
        intro u v hns hroot
        have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 u v).mp hns
        rcases hroot with rfl | rfl | rfl
        · rw [sub_self, zero_mul, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
        · rw [sub_self, mul_zero, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
        · rw [sub_self, mul_zero] at heq; exact sq_eq_zero_iff.mp heq
      have hv_of_m4 : ∀ {v : ZMod q}, W_q.toAffine.Nonsingular (-4) v → v = 12 ∨ v = -12 := by
        intro v hns
        have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 (-4) v).mp hns
        have hv2 : v ^ 2 = 12 ^ 2 := by linear_combination heq
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hv2
      have hv_of_20 : ∀ {v : ZMod q}, W_q.toAffine.Nonsingular 20 v → v = 84 ∨ v = -84 := by
        intro v hns
        have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 20 v).mp hns
        have hv2 : v ^ 2 = 84 ^ 2 := by linear_combination heq
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hv2
      have hdist :
          (-4 : ZMod q) ≠ -8 ∧ (-4 : ZMod q) ≠ -1 ∧ (-4 : ZMod q) ≠ 8 ∧
          (20 : ZMod q) ≠ -8 ∧ (20 : ZMod q) ≠ -1 ∧ (20 : ZMod q) ≠ 8 ∧ (20 : ZMod q) ≠ -4 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact h4_ne (by linear_combination h)
        · intro h; exact h3_ne (by linear_combination -h)
        · intro h
          refine h237_ne 2 1 0 ?_
          rw [show (2 : ZMod q) ^ 2 * 3 ^ 1 * 7 ^ 0 = 12 by norm_num]
          linear_combination -h
        · intro h
          refine h237_ne 2 0 1 ?_
          rw [show (2 : ZMod q) ^ 2 * 3 ^ 0 * 7 ^ 1 = 28 by norm_num]
          linear_combination h
        · intro h
          refine h237_ne 0 1 1 ?_
          rw [show (2 : ZMod q) ^ 0 * 3 ^ 1 * 7 ^ 1 = 21 by norm_num]
          linear_combination h
        · intro h
          refine h237_ne 2 1 0 ?_
          rw [show (2 : ZMod q) ^ 2 * 3 ^ 1 * 7 ^ 0 = 12 by norm_num]
          linear_combination h
        · intro h
          refine h237_ne 3 1 0 ?_
          rw [show (2 : ZMod q) ^ 3 * 3 ^ 1 * 7 ^ 0 = 24 by norm_num]
          linear_combination h
      rcases Q₁ with _ | ⟨u₁, v₁, hns₁⟩ <;> rcases Q₂ with _ | ⟨u₂, v₂, hns₂⟩
      · rfl
      · exfalso
        dsimp [encode] at henc
        split_ifs at henc <;> revert henc <;> decide
      · exfalso
        dsimp [encode] at henc
        split_ifs at henc <;> revert henc <;> decide
      · have hpt_ext :
            ∀ {x₁ y₁ x₂ y₂ : ZMod q} {h₁ : W_q.toAffine.Nonsingular x₁ y₁}
              {h₂ : W_q.toAffine.Nonsingular x₂ y₂},
              x₁ = x₂ → y₁ = y₂ →
                (Point.some x₁ y₁ h₁ : G) = Point.some x₂ y₂ h₂ := by
          rintro x₁ y₁ x₂ y₂ h₁ h₂ rfl rfl
          rfl
        have henc_val :
            ∀ {u v : ZMod q} (_ : W_q.toAffine.Nonsingular u v)
              (h5 : u = -8 ∨ u = -1 ∨ u = 8 ∨ u = -4 ∨ u = 20)
              (hk : ∃ k : ℕ, (2 ^ k) • (Point.some u v ‹_› : G) = 0),
              (u = -8 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 1) ∨
              (u = -1 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 2) ∨
              (u = 8 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 3) ∨
              (u = -4 ∧ ((v = 12 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 4) ∨
                         (v = -12 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 5))) ∨
              (u = 20 ∧ ((v = 84 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 6) ∨
                         (v = -84 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 7))) := by
          intro u v hns h5 hk
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨rfl, by simp [encode]⟩
          · exact Or.inr (Or.inl ⟨rfl, by simp [encode, h12.symm]⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [encode, h31, h23.symm]⟩))
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
            have hneg12_ne12 : (-12 : ZMod q) ≠ 12 := by
              intro h
              refine h237_ne 3 1 0 ?_
              rw [show (2 : ZMod q) ^ 3 * 3 ^ 1 * 7 ^ 0 = 24 by norm_num]
              linear_combination -h
            rcases hv_of_m4 hns with rfl | rfl
            · exact Or.inl ⟨rfl, by simp [encode, hdist.1, hdist.2.1, hdist.2.2.1]⟩
            · exact Or.inr ⟨rfl, by simp [encode, hdist.1, hdist.2.1, hdist.2.2.1, hneg12_ne12]⟩
          · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))
            have hneg84_ne84 : (-84 : ZMod q) ≠ 84 := by
              intro h
              refine h237_ne 3 1 1 ?_
              rw [show (2 : ZMod q) ^ 3 * 3 ^ 1 * 7 ^ 1 = 168 by norm_num]
              linear_combination -h
            rcases hv_of_20 hns with rfl | rfl
            · exact Or.inl ⟨rfl, by simp [encode, hdist.2.2.2.1, hdist.2.2.2.2.1,
                hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2]⟩
            · exact Or.inr ⟨rfl, by simp [encode, hdist.2.2.2.1, hdist.2.2.2.2.1,
                hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2, hneg84_ne84]⟩
        have hc₁ := henc_val hns₁ hm₁ ⟨k₁, hQ₁⟩
        have hc₂ := henc_val hns₂ hm₂ ⟨k₂, hQ₂⟩
        rcases hc₁ with ⟨hu₁, he₁⟩ | ⟨hu₁, he₁⟩ | ⟨hu₁, he₁⟩ |
            ⟨hu₁, ⟨hv₁, he₁⟩ | ⟨hv₁, he₁⟩⟩ | ⟨hu₁, ⟨hv₁, he₁⟩ | ⟨hv₁, he₁⟩⟩ <;>
          rcases hc₂ with ⟨hu₂, he₂⟩ | ⟨hu₂, he₂⟩ | ⟨hu₂, he₂⟩ |
            ⟨hu₂, ⟨hv₂, he₂⟩ | ⟨hv₂, he₂⟩⟩ | ⟨hu₂, ⟨hv₂, he₂⟩ | ⟨hv₂, he₂⟩⟩
        all_goals
          try (exfalso; exact absurd (he₁.symm.trans (henc.trans he₂)) (by decide))
        · exact hpt_ext (hu₁.trans hu₂.symm)
            ((hv_of_root hns₁ (Or.inl hu₁)).trans (hv_of_root hns₂ (Or.inl hu₂)).symm)
        · exact hpt_ext (hu₁.trans hu₂.symm)
            ((hv_of_root hns₁ (Or.inr (Or.inl hu₁))).trans
              (hv_of_root hns₂ (Or.inr (Or.inl hu₂))).symm)
        · exact hpt_ext (hu₁.trans hu₂.symm)
            ((hv_of_root hns₁ (Or.inr (Or.inr hu₁))).trans
              (hv_of_root hns₂ (Or.inr (Or.inr hu₂))).symm)
        · exact hpt_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm)
        · exact hpt_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm)
        · exact hpt_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm)
        · exact hpt_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm)
    let _ : Fintype (primaryTorsionSubgroup G 2) := Fintype.ofFinite _
    calc Nat.card (primaryTorsionSubgroup G 2)
        = Fintype.card (primaryTorsionSubgroup G 2) := Nat.card_eq_fintype_card
      _ ≤ Fintype.card (Fin 8) := Fintype.card_le_of_injective encode henc_inj
      _ = 8 := Fintype.card_fin 8
  have hG_tors : ∀ a : G, IsOfFinAddOrder a := fun a ↦ isOfFinAddOrder_of_finite a
  have hG_fin : ∀ p : ℕ, p.Prime → Finite (primaryTorsionSubgroup G p) := fun _ _ ↦ inferInstance
  have hG_supp :
      {p : Nat.Primes | @padicValNat p.1 (Nat.card (primaryTorsionSubgroup G p.1)) ≠ 0}.Finite := by
    refine Set.Finite.subset (s := {p : Nat.Primes | p.1 ∈ (Nat.card G).primeFactors}) ?_ ?_
    · have hpf : ((Nat.card G).primeFactors : Set ℕ).Finite := Finset.finite_toSet _
      exact hpf.preimage (fun a _ b _ h ↦ Subtype.ext h)
    · intro p hp_ne
      change p.1 ∈ (Nat.card G).primeFactors
      rw [Nat.mem_primeFactors]
      refine ⟨p.2, ?_, hcard_pos.ne'⟩
      let _ : Fact p.1.Prime := ⟨p.2⟩
      have hpow := card_primaryTorsionSubgroup_eq_pow_padicValNat G p.1
      have hp_dvd : p.1 ∣ Nat.card (primaryTorsionSubgroup G p.1) := by
        rw [hpow]; exact dvd_pow_self p.1 hp_ne
      exact dvd_trans hp_dvd (AddSubgroup.card_addSubgroup_dvd_card _)
  obtain ⟨_, _, hpadic_G⟩ :=
    finite_and_card_eq_finprod_primary_of_forall_isOfFinAddOrder G hG_tors hG_fin hG_supp
  have hv_eq := hpadic_G 2
  have hpow2 := card_primaryTorsionSubgroup_eq_pow_padicValNat G 2
  have hpow_le8 : 2 ^ padicValNat 2 (Nat.card G) ≤ 8 := by
    rw [hv_eq]
    exact hpow2 ▸ hcard_prim_le8
  have hle3 : padicValNat 2 (Nat.card G) ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ padicValNat 2 (Nat.card G) := by omega
    have h16 : 16 ≤ 2 ^ padicValNat 2 (Nat.card G) :=
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ padicValNat 2 (Nat.card G) := Nat.pow_le_pow_right two_pos hge4
    omega
  exact le_antisymm hle3 hge3

/-- **Exact Archimedean Real-Period Scaling for the Global Minimal Twist `x021TwistMin q` (`q > 0`)**:
`realPeriod (x021TwistMin q) = realPeriod x021MinCurve / √q`. -/
theorem realPeriod_x021TwistMin_eq {q : ℕ} (hq : 0 < q) :
    realPeriod (x021TwistMin q) = realPeriod x021MinCurve / Real.sqrt (q : ℝ) := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  rw [← x021CubicToMinChange_smul q, ← x021CubicToMinChange_smul_base,
    realPeriod_variableChange, realPeriod_variableChange]
  have heq : x021TwistCubic q =
      splitCubicCurve ((q : ℚ) * (-8)) ((q : ℚ) * (-1)) ((q : ℚ) * 8) := by
    dsimp [x021TwistCubic]
    congr 1 <;> ring
  rw [heq, realPeriod_splitCubicCurve_pos_twist (-8) (-1) 8 hqQ]
  dsimp [x021CubicCurve]
  push_cast
  ring

end X021TwistFamilyInvariants

end TruthMines.StrongBsdAndTamagawa

end
