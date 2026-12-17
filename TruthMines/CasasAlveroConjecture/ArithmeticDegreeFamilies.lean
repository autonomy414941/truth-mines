import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TruthMines.CasasAlveroConjecture.HasseDerivativesAndAffineReductions

/-!
# Arithmetic Degree Families for the Casas-Alvero Conjecture

Pure-kernel proofs of the Casas-Alvero Conjecture over **every** field `K` of characteristic zero
across all four classical infinite arithmetic degree families:
- `casasAlvero_prime_power_degree`: all prime-power degrees `d = p ^ e` (`p` prime, `e ≥ 1`),
  Graf von Bothmer, Labs, Schicho, and van de Woestijne (*J. Algebra* 316 (2007), Theorem 2.1);
- `casasAlvero_twice_prime_power_degree`: all twice-prime-power degrees `d = 2 * p ^ e` (`p`
  prime, `e ≥ 1`), Graf von Bothmer, Labs, Schicho, and van de Woestijne (2007, Proposition 2.3);
- `casasAlvero_thrice_prime_power_degree`: all thrice-prime-power degrees `d = 3 * p ^ e` with
  `p ≠ 2` (`p` odd prime, `e ≥ 1`), Draisma and de Jong (*EMS Newsl.* 80 (2011), Proposition 2);
- `casasAlvero_quadruple_prime_power_degree`: all quadruple-prime-power degrees `d = 4 * p ^ e`
  with `p ∉ {3, 5, 7}` (`p` prime, `e ≥ 1`), Draisma and de Jong (2011, Proposition 3);
- `casasAlvero_degrees_1_to_11`: unconditional corollary settling every degree
  `1 ≤ d ≤ 11`.
-/

set_option autoImplicit false

namespace TruthMines.CasasAlveroConjecture

open Polynomial

universe u

/-- By Lucas's theorem, `p` divides `(m * p ^ e).choose k` whenever `p ^ e` does not divide `k`. -/
theorem prime_dvd_choose_mul_pow_of_not_dvd {p : ℕ} (hp : Nat.Prime p)
    (m e : ℕ) : ∀ {k : ℕ}, ¬ (p ^ e ∣ k) → p ∣ (m * p ^ e).choose k := by
  induction e with
  | zero =>
    intro k hnot
    exfalso
    exact hnot (by simp)
  | succ e ih =>
    intro k hnot
    have hmul : m * p ^ (e + 1) = (m * p ^ e) * p := by ring
    have hluc := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (m * p ^ (e + 1)) k p ⟨hp⟩
    have hmod_n : (m * p ^ (e + 1)) % p = 0 := by
      rw [hmul]
      exact Nat.mul_mod_left _ _
    have hdiv_n : (m * p ^ (e + 1)) / p = m * p ^ e := by
      rw [hmul]
      exact Nat.mul_div_cancel _ hp.pos
    rw [hmod_n, hdiv_n] at hluc
    by_cases hrem : k % p = 0
    · have hk_dvd : p ∣ k := Nat.dvd_of_mod_eq_zero hrem
      have hnot_div : ¬ (p ^ e ∣ k / p) := by
        rintro ⟨t, ht⟩
        apply hnot
        refine ⟨t, ?_⟩
        calc
          k = p * (k / p) := (Nat.mul_div_cancel' hk_dvd).symm
          _ = p * (p ^ e * t) := by rw [ht]
          _ = p ^ (e + 1) * t := by ring
      have hdvd_sub : p ∣ (m * p ^ e).choose (k / p) := ih hnot_div
      rw [hrem, Nat.choose_zero_right, one_mul] at hluc
      exact (Nat.ModEq.dvd_iff hluc.symm dvd_rfl).mp hdvd_sub
    · have hpos : 0 < k % p := Nat.pos_of_ne_zero hrem
      rw [Nat.choose_eq_zero_of_lt hpos, zero_mul] at hluc
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hluc)

/-- By Lucas's theorem, `(m * p ^ e).choose (r * p ^ e) ≡ m.choose r [MOD p]`. -/
theorem choose_mul_pow_modEq {p : ℕ} (hp : Nat.Prime p)
    (m r e : ℕ) : (m * p ^ e).choose (r * p ^ e) ≡ m.choose r [MOD p] := by
  induction e with
  | zero =>
    simp [Nat.ModEq]
  | succ e ih =>
    have hm : m * p ^ (e + 1) = (m * p ^ e) * p := by ring
    have hr : r * p ^ (e + 1) = (r * p ^ e) * p := by ring
    have hluc := @Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (m * p ^ (e + 1)) (r * p ^ (e + 1)) p ⟨hp⟩
    have hmod_m : (m * p ^ (e + 1)) % p = 0 := by rw [hm]; exact Nat.mul_mod_left _ _
    have hmod_r : (r * p ^ (e + 1)) % p = 0 := by rw [hr]; exact Nat.mul_mod_left _ _
    have hdiv_m : (m * p ^ (e + 1)) / p = m * p ^ e := by
      rw [hm]; exact Nat.mul_div_cancel _ hp.pos
    have hdiv_r : (r * p ^ (e + 1)) / p = r * p ^ e := by
      rw [hr]; exact Nat.mul_div_cancel _ hp.pos
    rw [hmod_m, hmod_r, Nat.choose_zero_right, one_mul, hdiv_m, hdiv_r] at hluc
    exact hluc.trans ih

/-- Casting a natural number congruent to `b` modulo `p` into a ring where `(p : R) = 0` agrees
with `(b : R)`. -/
private theorem natCast_eq_of_modEq_of_prime_cast_zero {R : Type*} [CommRing R] {p a b : ℕ}
    (hp0 : ((p : ℕ) : R) = 0) (hmod : a ≡ b [MOD p]) : ((a : ℕ) : R) = ((b : ℕ) : R) := by
  have ha : ((a % p : ℕ) : R) = ((a : ℕ) : R) := by
    have hdiv := (Nat.div_add_mod a p).symm
    have hcast : ((a : ℕ) : R) = ((p : ℕ) : R) * ((a / p : ℕ) : R) + ((a % p : ℕ) : R) := by
      conv_lhs => rw [hdiv]
      push_cast
      ring
    rw [hcast, hp0, zero_mul, zero_add]
  have hb : ((b % p : ℕ) : R) = ((b : ℕ) : R) := by
    have hdiv := (Nat.div_add_mod b p).symm
    have hcast : ((b : ℕ) : R) = ((p : ℕ) : R) * ((b / p : ℕ) : R) + ((b % p : ℕ) : R) := by
      conv_lhs => rw [hdiv]
      push_cast
      ring
    rw [hcast, hp0, zero_mul, zero_add]
  rw [← ha, ← hb, hmod]

/-- Any prime `q ≠ p` casts to a nonzero element in a nontrivial ring where `(p : R) = 0`. -/
private theorem prime_cast_ne_zero_of_ne {R : Type*} [CommRing R] [Nontrivial R] {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : q ≠ p) (hp0 : ((p : ℕ) : R) = 0) :
    ((q : ℕ) : R) ≠ 0 := by
  intro hq0
  have hcop : Nat.Coprime q p := (hq.coprime_iff_not_dvd).mpr fun hdvd =>
    hne ((hp.dvd_iff_eq hq.ne_one).mp hdvd).symm
  have hbez : ((q.gcd p : ℕ) : ℤ) = (q : ℤ) * Nat.gcdA q p + (p : ℤ) * Nat.gcdB q p :=
    Nat.gcd_eq_gcd_ab q p
  rw [hcop.gcd_eq_one] at hbez
  have hR := congrArg (Int.cast : ℤ → R) hbez
  push_cast at hR
  rw [hq0, hp0, zero_mul, zero_mul, add_zero] at hR
  exact one_ne_zero hR

/-- Coefficient of `X ^ m` after monomial dilation `X ↦ u * X`. -/
theorem coeff_comp_C_mul_X {R : Type*} [CommRing R] (f : R[X]) (u : R) (m : ℕ) :
    (f.comp (C u * X)).coeff m = f.coeff m * u ^ m := by
  refine Polynomial.induction_on' f ?_ ?_
  · intro p q hp hq
    simp [add_comp, hp, hq, add_mul]
  · intro n a
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    split_ifs with hnm
    · subst hnm; rfl
    · simp

/-- Residue-field reduction package for a putative characteristic-zero Casas-Alvero counterexample
reduced modulo a valuation ideal dominating `(p)`. -/
structure ResidueFieldWitness : Type (u + 1) where
  Carrier : Type u
  [fieldInst : Field Carrier]
  poly : Polynomial Carrier

attribute [instance] ResidueFieldWitness.fieldInst

/-- Valuation-subring reduction from an arbitrary characteristic-zero field `K` to a residue
field `F` in which `(p : F) = 0`. -/
theorem exists_residueFieldWitness_of_nontrivial_casasAlvero
    {K : Type u} [Field K] [CharZero K] {p d : ℕ} (hp : Nat.Prime p) (hd : 2 ≤ d)
    {g : K[X]} (hmon : g.Monic) (hdeg : g.natDegree = d) (hc0 : g.coeff 0 = 0)
    (hca : IsCasasAlveroPolynomial g) (hne : g ≠ X ^ d) :
    ∃ W : ResidueFieldWitness.{u},
      ((p : ℕ) : W.Carrier) = 0 ∧
      W.poly.Monic ∧
      W.poly.natDegree = d ∧
      W.poly.coeff 0 = 0 ∧
      (∃ j : ℕ, 1 ≤ j ∧ j < d ∧ W.poly.coeff (d - j) ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ k → k < d →
        W.poly.resultant (hasseDeriv k W.poly) d (d - k) = 0) := by
  classical
  let L : Type u := AlgebraicClosure K
  have hcharL : CharZero L :=
    ⟨fun a b hab => Nat.cast_injective (R := K) ((algebraMap K L).injective (by simpa using hab))⟩
  let ZSub : Subring L := (Int.castRingHom L).range
  have hp_mem : ((p : ℕ) : L) ∈ ZSub := ⟨(p : ℤ), by simp⟩
  let pZ : ZSub := ⟨((p : ℕ) : L), hp_mem⟩
  have hI_ne_top : Ideal.span ({pZ} : Set ZSub) ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZSub) ∈ Ideal.span ({pZ} : Set ZSub) := by rw [htop]; trivial
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨⟨_, ⟨z, rfl⟩⟩, hy⟩
    have hyZ : (p : ℤ) * z = 1 := by
      have hval : ((p : ℕ) : L) * ((z : ℤ) : L) = 1 := congrArg Subtype.val hy.symm
      have hK : ((p : ℕ) : K) * ((z : ℤ) : K) = 1 :=
        (algebraMap K L).injective (by simpa using hval)
      exact_mod_cast hK
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hz_pos : 0 < z := by
      by_contra hle
      have : (p : ℤ) * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have : (2 : ℤ) ≤ (p : ℤ) * z := by nlinarith
    omega
  let V := Classical.choose
    (Ideal.image_subset_nonunits_valuationSubring (Ideal.span ({pZ} : Set ZSub)) hI_ne_top)
  have hV_spec := Classical.choose_spec
    (Ideal.image_subset_nonunits_valuationSubring (Ideal.span ({pZ} : Set ZSub)) hI_ne_top)
  have hp_nonunit : ((p : ℕ) : L) ∈ V.nonunits :=
    hV_spec.2 ⟨pZ, Ideal.subset_span rfl, rfl⟩
  let F : Type u := IsLocalRing.ResidueField V
  let res : V →+* F := IsLocalRing.residue V
  have hp_zero_F : ((p : ℕ) : F) = 0 := by
    have hmap : ((p : ℕ) : F) = res (p : V) := by simp
    rw [hmap, IsLocalRing.residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp (by simpa using hp_nonunit)
  let gL : L[X] := g.map (algebraMap K L)
  have hgL_mon : gL.Monic := hmon.map (algebraMap K L)
  have hgL_deg : gL.natDegree = d := by simpa [gL, natDegree_map] using hdeg
  have hgL_c0 : gL.coeff 0 = 0 := by simp [gL, hc0]
  have hgL_ca : IsCasasAlveroPolynomial gL :=
    (isCasasAlveroPolynomial_map_iff (algebraMap K L) g).mpr hca
  let S : Finset ℕ := (Finset.Ico 1 d).filter (fun j => gL.coeff (d - j) ≠ 0)
  have hS_nonempty : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext n
    by_cases hnd : n = d
    · subst hnd
      have hlead : g.coeff g.natDegree = 1 := hmon.coeff_natDegree
      rw [hdeg] at hlead
      simp [hlead]
    · by_cases hlt : n < d
      · by_cases hn0 : n = 0
        · subst hn0
          rw [hc0, coeff_X_pow]
          simp [hnd]
        · have hj_mem : d - n ∈ Finset.Ico 1 d := by
            rw [Finset.mem_Ico]; omega
          have hnot_S : d - n ∉ S := by simp [hempty]
          have hczL : gL.coeff (d - (d - n)) = 0 := by
            by_contra hnz
            exact hnot_S (Finset.mem_filter.mpr ⟨hj_mem, hnz⟩)
          have hsub : d - (d - n) = n := by omega
          rw [hsub] at hczL
          have hcz : g.coeff n = 0 := by
            apply (algebraMap K L).injective
            simpa [gL] using hczL
          simp [hcz, hnd]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_X_pow]
        simp [hnd]
  let β : ℕ → L := fun j =>
    if hj : 0 < j then
      Classical.choose (IsAlgClosed.exists_pow_nat_eq (gL.coeff (d - j)) hj)
    else 0
  have hβ_pow : ∀ j : ℕ, 0 < j → (β j) ^ j = gL.coeff (d - j) := by
    intro j hj
    dsimp [β]
    split_ifs
    exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (gL.coeff (d - j)) hj)
  let jStar := Classical.choose
    (Finset.exists_max_image S (fun j => V.valuation (β j)) hS_nonempty)
  have hjStar_spec := Classical.choose_spec
    (Finset.exists_max_image S (fun j => V.valuation (β j)) hS_nonempty)
  have hjStar_S : jStar ∈ S := hjStar_spec.1
  have hjStar_max : ∀ j ∈ S, V.valuation (β j) ≤ V.valuation (β jStar) := hjStar_spec.2
  have hjStar_Ico : 1 ≤ jStar ∧ jStar < d := Finset.mem_Ico.mp (Finset.mem_filter.mp hjStar_S).1
  have hjStar_nz : gL.coeff (d - jStar) ≠ 0 := (Finset.mem_filter.mp hjStar_S).2
  set γ : L := β jStar
  have hγ_pow : γ ^ jStar = gL.coeff (d - jStar) := hβ_pow jStar (by omega)
  have hγ_ne : γ ≠ 0 := by
    intro h0
    apply hjStar_nz
    rw [← hγ_pow, h0, zero_pow (by omega)]
  let hL : L[X] := C ((γ ^ d)⁻¹) * gL.comp (C γ * X)
  have hhL_coeff : ∀ m : ℕ, hL.coeff m = (γ ^ d)⁻¹ * (gL.coeff m * γ ^ m) := by
    intro m
    rw [coeff_C_mul, coeff_comp_C_mul_X]
  have hhL_deg : hL.natDegree = d := by
    have hcomp_deg : (gL.comp (C γ * X)).natDegree = d := by
      have h1 : (gL.comp (C γ * X)).natDegree ≤ gL.natDegree :=
        (natDegree_comp_le (p := gL) (q := C γ * X)).trans_eq
          (by rw [natDegree_C_mul_X _ hγ_ne, mul_one])
      have h2 : gL.natDegree ≤ (gL.comp (C γ * X)).natDegree := by
        have hrestore : (gL.comp (C γ * X)).comp (C γ⁻¹ * X) = gL := by
          rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
            mul_inv_cancel₀ hγ_ne, C_1, one_mul, comp_X]
        have key := (natDegree_comp_le (p := gL.comp (C γ * X)) (q := C γ⁻¹ * X)).trans_eq
          (by rw [natDegree_C_mul_X _ (inv_ne_zero hγ_ne), mul_one])
        rwa [hrestore] at key
      omega
    rw [natDegree_C_mul (inv_ne_zero (pow_ne_zero d hγ_ne)), hcomp_deg]
  have hhL_cd : hL.coeff d = 1 := by
    rw [hhL_coeff d]
    have hlead : gL.coeff d = 1 := by
      rw [← hgL_deg]
      exact hgL_mon.coeff_natDegree
    rw [hlead, one_mul, inv_mul_cancel₀ (pow_ne_zero d hγ_ne)]
  have hhL_mon : hL.Monic := by
    rw [Monic, leadingCoeff, hhL_deg, hhL_cd]
  have hhL_c0 : hL.coeff 0 = 0 := by
    rw [hhL_coeff 0, hgL_c0, zero_mul, mul_zero]
  have hhL_jStar : hL.coeff (d - jStar) = 1 := by
    rw [hhL_coeff (d - jStar), ← hγ_pow, ← pow_add,
      show jStar + (d - jStar) = d by omega, inv_mul_cancel₀ (pow_ne_zero d hγ_ne)]
  have hhL_memV : ∀ m : ℕ, hL.coeff m ∈ V := by
    intro m
    by_cases hmd : m = d
    · subst hmd; rw [hhL_cd]; exact V.one_mem
    · by_cases hlt : m < d
      · by_cases hm0 : m = 0
        · subst hm0; rw [hhL_c0]; exact V.zero_mem
        · set j := d - m
          have hj_Ico : j ∈ Finset.Ico 1 d := by
            rw [Finset.mem_Ico]; dsimp [j]; omega
          have hm_eq : m = d - j := by dsimp [j]; omega
          rw [hm_eq]
          by_cases hcz : gL.coeff (d - j) = 0
          · rw [hhL_coeff (d - j), hcz, zero_mul, mul_zero]; exact V.zero_mem
          · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hj_Ico, hcz⟩
            have hval_le : V.valuation (β j) ≤ V.valuation γ := hjStar_max j hjS
            have hγ_val_ne : V.valuation γ ≠ 0 :=
              (Valuation.ne_zero_iff V.valuation).mpr hγ_ne
            have hquot_mem : β j * γ⁻¹ ∈ V := by
              rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
              calc
                V.valuation (β j) * (V.valuation γ)⁻¹
                    ≤ V.valuation γ * (V.valuation γ)⁻¹ :=
                      mul_le_mul_of_nonneg_right hval_le zero_le
                _ = 1 := mul_inv_cancel₀ hγ_val_ne
            have hcoeff_eq : hL.coeff (d - j) = (β j * γ⁻¹) ^ j := by
              rw [hhL_coeff (d - j), ← hβ_pow j (by dsimp [j]; omega)]
              have hsplit : γ ^ d = γ ^ j * γ ^ (d - j) := by
                rw [← pow_add, Nat.add_sub_of_le (by dsimp [j]; omega)]
              rw [hsplit, mul_inv_rev, mul_pow, inv_pow]
              have hcancel : γ ^ (d - j) * (γ ^ (d - j))⁻¹ = 1 :=
                mul_inv_cancel₀ (pow_ne_zero (d - j) hγ_ne)
              calc
                ((γ ^ (d - j))⁻¹ * (γ ^ j)⁻¹) * ((β j) ^ j * γ ^ (d - j))
                    = ((β j) ^ j * (γ ^ j)⁻¹) * (γ ^ (d - j) * (γ ^ (d - j))⁻¹) := by ring
                _ = (β j) ^ j * (γ ^ j)⁻¹ := by rw [hcancel, mul_one]
            rw [hcoeff_eq]
            exact V.pow_mem hquot_mem j
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        exact V.zero_mem
  have hhL_ca : IsCasasAlveroPolynomial hL := by
    dsimp [hL]
    rw [isCasasAlveroPolynomial_C_mul_iff _ (inv_ne_zero (pow_ne_zero d hγ_ne)),
      isCasasAlveroPolynomial_comp_C_mul_X_iff _ hγ_ne]
    exact hgL_ca
  let hV : V[X] := ∑ m ∈ Finset.range (d + 1), monomial m ⟨hL.coeff m, hhL_memV m⟩
  have hhV_coeff : ∀ m : ℕ, (hV.coeff m : L) = hL.coeff m := by
    intro m
    dsimp [hV]
    rw [Polynomial.finsetSum_coeff]
    by_cases hle : m ≤ d
    · have hmem_r : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm
        simp [coeff_monomial, hbm]
      · intro hnot
        exact False.elim (hnot hmem_r)
    · rw [Finset.sum_eq_zero]
      · push_cast
        symm
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro b hb
        have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hbm : b ≠ m := by omega
        simp [coeff_monomial, hbm]
  have hhV_map : hV.map V.subtype = hL := by
    ext m
    rw [coeff_map]
    exact hhV_coeff m
  let hbar : F[X] := hV.map res
  have hbar_cd : hbar.coeff d = 1 := by
    rw [coeff_map]
    have hVcd : hV.coeff d = 1 := by
      apply V.subtype_injective
      simpa using (hhV_coeff d).trans hhL_cd
    rw [hVcd, map_one]
  have hbar_gt : ∀ m : ℕ, d < m → hbar.coeff m = 0 := by
    intro m hgt
    rw [coeff_map]
    have hVz : hV.coeff m = 0 := by
      apply V.subtype_injective
      simpa using (hhV_coeff m).trans (coeff_eq_zero_of_natDegree_lt (by omega))
    rw [hVz, map_zero]
  have hbar_deg : hbar.natDegree = d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hbar_cd]; exact one_ne_zero)
    rw [natDegree_le_iff_coeff_eq_zero]
    exact hbar_gt
  have hbar_mon : hbar.Monic := by
    rw [Monic, leadingCoeff, hbar_deg, hbar_cd]
  have hbar_c0 : hbar.coeff 0 = 0 := by
    rw [coeff_map]
    have hVz : hV.coeff 0 = 0 := by
      apply V.subtype_injective
      simpa using (hhV_coeff 0).trans hhL_c0
    rw [hVz, map_zero]
  have hbar_jStar : hbar.coeff (d - jStar) ≠ 0 := by
    rw [coeff_map]
    have hV1 : hV.coeff (d - jStar) = 1 := by
      apply V.subtype_injective
      simpa using (hhV_coeff (d - jStar)).trans hhL_jStar
    rw [hV1, map_one]
    exact one_ne_zero
  refine ⟨{ Carrier := F, fieldInst := inferInstance, poly := hbar },
    hp_zero_F, hbar_mon, hbar_deg, hbar_c0,
    ⟨jStar, hjStar_Ico.1, hjStar_Ico.2, hbar_jStar⟩, ?_⟩
  intro k hk1 hkd
  have hderiv_deg_L : (hasseDeriv k hL).natDegree = d - k := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (by simpa [hhL_deg] using natDegree_hasseDeriv_le hL k) ?_
    rw [hasseDeriv_coeff, Nat.sub_add_cancel (by omega), hhL_cd, mul_one]
    exact (@Nat.cast_ne_zero L _ hcharL _).mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hhL_ne : hL ≠ 0 := hhL_mon.ne_zero
  have hres_def : hL.resultant (hasseDeriv k hL) = 0 :=
    Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hhL_ne, hhL_ca k hk1 (by omega)⟩
  have hres_L : hL.resultant (hasseDeriv k hL) d (d - k) = 0 := by
    rwa [hhL_deg, hderiv_deg_L] at hres_def
  have hres_V : hV.resultant (hasseDeriv k hV) d (d - k) = 0 := by
    apply V.subtype_injective
    rw [map_zero, ← Polynomial.resultant_map_map hV (hasseDeriv k hV) d (d - k) V.subtype,
      ← hasseDeriv_map, hhV_map]
    exact hres_L
  dsimp [hbar]
  rw [hasseDeriv_map, Polynomial.resultant_map_map hV (hasseDeriv k hV) d (d - k) res,
    hres_V, map_zero]

/-- **Valuation reduction with the reduction relation retained**: strengthening of
`exists_residueFieldWitness_of_nontrivial_casasAlvero` that returns the valuation subring
`V` of `AlgebraicClosure K`, the scaling element `γ`, and the integral model `hV ∈ V[X]` with
`hV.map V.subtype = C ((γ ^ d)⁻¹) * (g.map (algebraMap K (AlgebraicClosure K))).comp (C γ * X)`,
so that the reduced polynomial `hV.map (IsLocalRing.residue V)` is tied to `g` by an explicit
affine change of variable, extension of scalars, scaling, and coefficientwise residue map.
In particular the conclusion is not satisfiable by an unrelated positive-characteristic
polynomial: the affine normalization and residue map are part of the statement. -/
theorem exists_valuationReduction_of_nontrivial_casasAlvero
    {K : Type u} [Field K] [CharZero K] {p d : ℕ} (hp : Nat.Prime p) (hd : 2 ≤ d)
    {g : K[X]} (hmon : g.Monic) (hdeg : g.natDegree = d) (hc0 : g.coeff 0 = 0)
    (hca : IsCasasAlveroPolynomial g) (hne : g ≠ X ^ d) :
    ∃ (V : ValuationSubring (AlgebraicClosure K)) (γ : AlgebraicClosure K) (hV : V[X]),
      γ ≠ 0 ∧
      ((p : ℕ) : IsLocalRing.ResidueField V) = 0 ∧
      hV.map V.subtype =
        C ((γ ^ d)⁻¹) * (g.map (algebraMap K (AlgebraicClosure K))).comp (C γ * X) ∧
      (hV.map (IsLocalRing.residue V)).Monic ∧
      (hV.map (IsLocalRing.residue V)).natDegree = d ∧
      (hV.map (IsLocalRing.residue V)).coeff 0 = 0 ∧
      (∃ j : ℕ, 1 ≤ j ∧ j < d ∧ (hV.map (IsLocalRing.residue V)).coeff (d - j) ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ k → k < d →
        (hV.map (IsLocalRing.residue V)).resultant
          (hasseDeriv k (hV.map (IsLocalRing.residue V))) d (d - k) = 0) := by
  classical
  let L : Type u := AlgebraicClosure K
  have hcharL : CharZero L :=
    ⟨fun a b hab => Nat.cast_injective (R := K) ((algebraMap K L).injective (by simpa using hab))⟩
  let ZSub : Subring L := (Int.castRingHom L).range
  have hp_mem : ((p : ℕ) : L) ∈ ZSub := ⟨(p : ℤ), by simp⟩
  let pZ : ZSub := ⟨((p : ℕ) : L), hp_mem⟩
  have hI_ne_top : Ideal.span ({pZ} : Set ZSub) ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZSub) ∈ Ideal.span ({pZ} : Set ZSub) := by rw [htop]; trivial
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨⟨_, ⟨z, rfl⟩⟩, hy⟩
    have hyZ : (p : ℤ) * z = 1 := by
      have hval : ((p : ℕ) : L) * ((z : ℤ) : L) = 1 := congrArg Subtype.val hy.symm
      have hK : ((p : ℕ) : K) * ((z : ℤ) : K) = 1 :=
        (algebraMap K L).injective (by simpa using hval)
      exact_mod_cast hK
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hz_pos : 0 < z := by
      by_contra hle
      have : (p : ℤ) * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have : (2 : ℤ) ≤ (p : ℤ) * z := by nlinarith
    omega
  let V := Classical.choose
    (Ideal.image_subset_nonunits_valuationSubring (Ideal.span ({pZ} : Set ZSub)) hI_ne_top)
  have hV_spec := Classical.choose_spec
    (Ideal.image_subset_nonunits_valuationSubring (Ideal.span ({pZ} : Set ZSub)) hI_ne_top)
  have hp_nonunit : ((p : ℕ) : L) ∈ V.nonunits :=
    hV_spec.2 ⟨pZ, Ideal.subset_span rfl, rfl⟩
  let F : Type u := IsLocalRing.ResidueField V
  let res : V →+* F := IsLocalRing.residue V
  have hp_zero_F : ((p : ℕ) : F) = 0 := by
    have hmap : ((p : ℕ) : F) = res (p : V) := by simp
    rw [hmap, IsLocalRing.residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp (by simpa using hp_nonunit)
  let gL : L[X] := g.map (algebraMap K L)
  have hgL_mon : gL.Monic := hmon.map (algebraMap K L)
  have hgL_deg : gL.natDegree = d := by simpa [gL, natDegree_map] using hdeg
  have hgL_c0 : gL.coeff 0 = 0 := by simp [gL, hc0]
  have hgL_ca : IsCasasAlveroPolynomial gL :=
    (isCasasAlveroPolynomial_map_iff (algebraMap K L) g).mpr hca
  let S : Finset ℕ := (Finset.Ico 1 d).filter (fun j => gL.coeff (d - j) ≠ 0)
  have hS_nonempty : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext n
    by_cases hnd : n = d
    · subst hnd
      have hlead : g.coeff g.natDegree = 1 := hmon.coeff_natDegree
      rw [hdeg] at hlead
      simp [hlead]
    · by_cases hlt : n < d
      · by_cases hn0 : n = 0
        · subst hn0
          rw [hc0, coeff_X_pow]
          simp [hnd]
        · have hj_mem : d - n ∈ Finset.Ico 1 d := by
            rw [Finset.mem_Ico]; omega
          have hnot_S : d - n ∉ S := by simp [hempty]
          have hczL : gL.coeff (d - (d - n)) = 0 := by
            by_contra hnz
            exact hnot_S (Finset.mem_filter.mpr ⟨hj_mem, hnz⟩)
          have hsub : d - (d - n) = n := by omega
          rw [hsub] at hczL
          have hcz : g.coeff n = 0 := by
            apply (algebraMap K L).injective
            simpa [gL] using hczL
          simp [hcz, hnd]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_X_pow]
        simp [hnd]
  let β : ℕ → L := fun j =>
    if hj : 0 < j then
      Classical.choose (IsAlgClosed.exists_pow_nat_eq (gL.coeff (d - j)) hj)
    else 0
  have hβ_pow : ∀ j : ℕ, 0 < j → (β j) ^ j = gL.coeff (d - j) := by
    intro j hj
    dsimp [β]
    split_ifs
    exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (gL.coeff (d - j)) hj)
  let jStar := Classical.choose
    (Finset.exists_max_image S (fun j => V.valuation (β j)) hS_nonempty)
  have hjStar_spec := Classical.choose_spec
    (Finset.exists_max_image S (fun j => V.valuation (β j)) hS_nonempty)
  have hjStar_S : jStar ∈ S := hjStar_spec.1
  have hjStar_max : ∀ j ∈ S, V.valuation (β j) ≤ V.valuation (β jStar) := hjStar_spec.2
  have hjStar_Ico : 1 ≤ jStar ∧ jStar < d := Finset.mem_Ico.mp (Finset.mem_filter.mp hjStar_S).1
  have hjStar_nz : gL.coeff (d - jStar) ≠ 0 := (Finset.mem_filter.mp hjStar_S).2
  set γ : L := β jStar
  have hγ_pow : γ ^ jStar = gL.coeff (d - jStar) := hβ_pow jStar (by omega)
  have hγ_ne : γ ≠ 0 := by
    intro h0
    apply hjStar_nz
    rw [← hγ_pow, h0, zero_pow (by omega)]
  let hL : L[X] := C ((γ ^ d)⁻¹) * gL.comp (C γ * X)
  have hhL_coeff : ∀ m : ℕ, hL.coeff m = (γ ^ d)⁻¹ * (gL.coeff m * γ ^ m) := by
    intro m
    rw [coeff_C_mul, coeff_comp_C_mul_X]
  have hhL_deg : hL.natDegree = d := by
    have hcomp_deg : (gL.comp (C γ * X)).natDegree = d := by
      have h1 : (gL.comp (C γ * X)).natDegree ≤ gL.natDegree :=
        (natDegree_comp_le (p := gL) (q := C γ * X)).trans_eq
          (by rw [natDegree_C_mul_X _ hγ_ne, mul_one])
      have h2 : gL.natDegree ≤ (gL.comp (C γ * X)).natDegree := by
        have hrestore : (gL.comp (C γ * X)).comp (C γ⁻¹ * X) = gL := by
          rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
            mul_inv_cancel₀ hγ_ne, C_1, one_mul, comp_X]
        have key := (natDegree_comp_le (p := gL.comp (C γ * X)) (q := C γ⁻¹ * X)).trans_eq
          (by rw [natDegree_C_mul_X _ (inv_ne_zero hγ_ne), mul_one])
        rwa [hrestore] at key
      omega
    rw [natDegree_C_mul (inv_ne_zero (pow_ne_zero d hγ_ne)), hcomp_deg]
  have hhL_cd : hL.coeff d = 1 := by
    rw [hhL_coeff d]
    have hlead : gL.coeff d = 1 := by
      rw [← hgL_deg]
      exact hgL_mon.coeff_natDegree
    rw [hlead, one_mul, inv_mul_cancel₀ (pow_ne_zero d hγ_ne)]
  have hhL_mon : hL.Monic := by
    rw [Monic, leadingCoeff, hhL_deg, hhL_cd]
  have hhL_c0 : hL.coeff 0 = 0 := by
    rw [hhL_coeff 0, hgL_c0, zero_mul, mul_zero]
  have hhL_jStar : hL.coeff (d - jStar) = 1 := by
    rw [hhL_coeff (d - jStar), ← hγ_pow, ← pow_add,
      show jStar + (d - jStar) = d by omega, inv_mul_cancel₀ (pow_ne_zero d hγ_ne)]
  have hhL_memV : ∀ m : ℕ, hL.coeff m ∈ V := by
    intro m
    by_cases hmd : m = d
    · subst hmd; rw [hhL_cd]; exact V.one_mem
    · by_cases hlt : m < d
      · by_cases hm0 : m = 0
        · subst hm0; rw [hhL_c0]; exact V.zero_mem
        · set j := d - m
          have hj_Ico : j ∈ Finset.Ico 1 d := by
            rw [Finset.mem_Ico]; dsimp [j]; omega
          have hm_eq : m = d - j := by dsimp [j]; omega
          rw [hm_eq]
          by_cases hcz : gL.coeff (d - j) = 0
          · rw [hhL_coeff (d - j), hcz, zero_mul, mul_zero]; exact V.zero_mem
          · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hj_Ico, hcz⟩
            have hval_le : V.valuation (β j) ≤ V.valuation γ := hjStar_max j hjS
            have hγ_val_ne : V.valuation γ ≠ 0 :=
              (Valuation.ne_zero_iff V.valuation).mpr hγ_ne
            have hquot_mem : β j * γ⁻¹ ∈ V := by
              rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
              calc
                V.valuation (β j) * (V.valuation γ)⁻¹
                    ≤ V.valuation γ * (V.valuation γ)⁻¹ :=
                      mul_le_mul_of_nonneg_right hval_le zero_le
                _ = 1 := mul_inv_cancel₀ hγ_val_ne
            have hcoeff_eq : hL.coeff (d - j) = (β j * γ⁻¹) ^ j := by
              rw [hhL_coeff (d - j), ← hβ_pow j (by dsimp [j]; omega)]
              have hsplit : γ ^ d = γ ^ j * γ ^ (d - j) := by
                rw [← pow_add, Nat.add_sub_of_le (by dsimp [j]; omega)]
              rw [hsplit, mul_inv_rev, mul_pow, inv_pow]
              have hcancel : γ ^ (d - j) * (γ ^ (d - j))⁻¹ = 1 :=
                mul_inv_cancel₀ (pow_ne_zero (d - j) hγ_ne)
              calc
                ((γ ^ (d - j))⁻¹ * (γ ^ j)⁻¹) * ((β j) ^ j * γ ^ (d - j))
                    = ((β j) ^ j * (γ ^ j)⁻¹) * (γ ^ (d - j) * (γ ^ (d - j))⁻¹) := by ring
                _ = (β j) ^ j * (γ ^ j)⁻¹ := by rw [hcancel, mul_one]
            rw [hcoeff_eq]
            exact V.pow_mem hquot_mem j
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        exact V.zero_mem
  have hhL_ca : IsCasasAlveroPolynomial hL := by
    dsimp [hL]
    rw [isCasasAlveroPolynomial_C_mul_iff _ (inv_ne_zero (pow_ne_zero d hγ_ne)),
      isCasasAlveroPolynomial_comp_C_mul_X_iff _ hγ_ne]
    exact hgL_ca
  let hV : V[X] := ∑ m ∈ Finset.range (d + 1), monomial m ⟨hL.coeff m, hhL_memV m⟩
  have hhV_coeff : ∀ m : ℕ, (hV.coeff m : L) = hL.coeff m := by
    intro m
    dsimp [hV]
    rw [Polynomial.finsetSum_coeff]
    by_cases hle : m ≤ d
    · have hmem_r : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm
        simp [coeff_monomial, hbm]
      · intro hnot
        exact False.elim (hnot hmem_r)
    · rw [Finset.sum_eq_zero]
      · push_cast
        symm
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro b hb
        have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hbm : b ≠ m := by omega
        simp [coeff_monomial, hbm]
  have hhV_map : hV.map V.subtype = hL := by
    ext m
    rw [coeff_map]
    exact hhV_coeff m
  let hbar : F[X] := hV.map res
  have hbar_cd : hbar.coeff d = 1 := by
    rw [coeff_map]
    have hVcd : hV.coeff d = 1 := by
      apply V.subtype_injective
      simpa using (hhV_coeff d).trans hhL_cd
    rw [hVcd, map_one]
  have hbar_gt : ∀ m : ℕ, d < m → hbar.coeff m = 0 := by
    intro m hgt
    rw [coeff_map]
    have hVz : hV.coeff m = 0 := by
      apply V.subtype_injective
      simpa using (hhV_coeff m).trans (coeff_eq_zero_of_natDegree_lt (by omega))
    rw [hVz, map_zero]
  have hbar_deg : hbar.natDegree = d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hbar_cd]; exact one_ne_zero)
    rw [natDegree_le_iff_coeff_eq_zero]
    exact hbar_gt
  have hbar_mon : hbar.Monic := by
    rw [Monic, leadingCoeff, hbar_deg, hbar_cd]
  have hbar_c0 : hbar.coeff 0 = 0 := by
    rw [coeff_map]
    have hVz : hV.coeff 0 = 0 := by
      apply V.subtype_injective
      simpa using (hhV_coeff 0).trans hhL_c0
    rw [hVz, map_zero]
  have hbar_jStar : hbar.coeff (d - jStar) ≠ 0 := by
    rw [coeff_map]
    have hV1 : hV.coeff (d - jStar) = 1 := by
      apply V.subtype_injective
      simpa using (hhV_coeff (d - jStar)).trans hhL_jStar
    rw [hV1, map_one]
    exact one_ne_zero
  refine ⟨V, γ, hV, hγ_ne, hp_zero_F, hhV_map, hbar_mon, hbar_deg, hbar_c0,
    ⟨jStar, hjStar_Ico.1, hjStar_Ico.2, hbar_jStar⟩, ?_⟩
  intro k hk1 hkd
  have hderiv_deg_L : (hasseDeriv k hL).natDegree = d - k := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (by simpa [hhL_deg] using natDegree_hasseDeriv_le hL k) ?_
    rw [hasseDeriv_coeff, Nat.sub_add_cancel (by omega), hhL_cd, mul_one]
    exact (@Nat.cast_ne_zero L _ hcharL _).mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hhL_ne : hL ≠ 0 := hhL_mon.ne_zero
  have hres_def : hL.resultant (hasseDeriv k hL) = 0 :=
    Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hhL_ne, hhL_ca k hk1 (by omega)⟩
  have hres_L : hL.resultant (hasseDeriv k hL) d (d - k) = 0 := by
    rwa [hhL_deg, hderiv_deg_L] at hres_def
  have hres_V : hV.resultant (hasseDeriv k hV) d (d - k) = 0 := by
    apply V.subtype_injective
    rw [map_zero, ← Polynomial.resultant_map_map hV (hasseDeriv k hV) d (d - k) V.subtype,
      ← hasseDeriv_map, hhV_map]
    exact hres_L
  rw [hasseDeriv_map, Polynomial.resultant_map_map hV (hasseDeriv k hV) d (d - k) res,
    hres_V, map_zero]

/-- Universal characteristic-`p` resultant vanishing ladder: for `d = m * p ^ e` over any field
`F` with `((p : ℕ) : F) = 0`, vanishing of all formal Hasse-Schmidt resultants forces
`h.coeff (d - j) = 0` for **every** `1 ≤ j < d` not divisible by `p ^ e`. -/
theorem coeff_sub_eq_zero_of_not_prime_pow_dvd {F : Type*} [Field F] {p m e : ℕ}
    (hp : Nat.Prime p) (hpF : ((p : ℕ) : F) = 0) (_hm : 1 ≤ m) (he : 1 ≤ e)
    {h : F[X]} (hmon : h.Monic) (hdeg : h.natDegree = m * p ^ e)
    (hres : ∀ k : ℕ, 1 ≤ k → k < m * p ^ e →
      h.resultant (hasseDeriv k h) (m * p ^ e) (m * p ^ e - k) = 0) :
    ∀ j : ℕ, 1 ≤ j → j < m * p ^ e → ¬ (p ^ e ∣ j) → h.coeff (m * p ^ e - j) = 0 := by
  set q := p ^ e with hq_def
  set d := m * q with hd_def
  have hq_ge : 2 ≤ q := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hcd : h.coeff d = 1 := by
    rw [← hdeg]
    exact hmon.coeff_natDegree
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj1 hjd hnot_dvd
    have hk1 : 1 ≤ d - j := by omega
    have hkd : d - j < d := by omega
    have hnot_dvd_k : ¬ (q ∣ d - j) := by
      rintro ⟨s, hs⟩
      apply hnot_dvd
      have hsm : s ≤ m := by
        by_contra hgt
        have : m * q < q * s := by nlinarith
        omega
      refine ⟨m - s, ?_⟩
      have hmul_sub : q * (m - s) = m * q - q * s := by
        rw [Nat.mul_sub, mul_comm q m]
      rw [hmul_sub, ← hs, ← hd_def]
      omega
    have hderiv_const : hasseDeriv (d - j) h = C (h.coeff (d - j)) := by
      ext n
      rw [hasseDeriv_coeff]
      rcases n with _ | n
      · simp
      · rw [coeff_C]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        by_cases hgt : j < n + 1
        · have hdeg_lt : h.natDegree < n + 1 + (d - j) := by omega
          rw [coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
        · set i := j - (n + 1)
          have hi_lt : i < j := by dsimp [i]; omega
          have hidx : (n + 1) + (d - j) = d - i := by dsimp [i]; omega
          rw [hidx]
          by_cases hdvd_i : q ∣ i
          · rcases hdvd_i with ⟨t, ht⟩
            have htm : t ≤ m := by
              by_contra hgt_t
              have : m * q < q * t := by nlinarith
              omega
            have hdi : d - i = (m - t) * q := by
              rw [hd_def, ht, mul_comm q t, ← Nat.sub_mul]
            rw [hdi]
            have hdvd_ch : p ∣ ((m - t) * q).choose (d - j) :=
              prime_dvd_choose_mul_pow_of_not_dvd hp (m - t) e (by rwa [← hq_def])
            rcases hdvd_ch with ⟨w, hw⟩
            rw [hw]
            push_cast
            rw [hpF, zero_mul, zero_mul]
          · have hi1 : 1 ≤ i := by
              by_contra h0
              have hi0 : i = 0 := by omega
              exact hdvd_i (hi0 ▸ dvd_zero q)
            have hcz : h.coeff (d - i) = 0 := ih i hi_lt hi1 (by omega) hdvd_i
            rw [hcz, mul_zero]
    have hrz : h.resultant (hasseDeriv (d - j) h) d (d - (d - j)) = 0 :=
      hres (d - j) hk1 hkd
    have hsub_dj : d - (d - j) = j := by omega
    rw [hsub_dj, hderiv_const, Polynomial.resultant_C_right, hcd, one_pow, one_mul] at hrz
    exact eq_zero_of_pow_eq_zero hrz

/-- Decomposition of a monic degree-`(m * q)` polynomial `h` with `h.coeff 0 = 0` whose non-`q`-multiple
interior coefficients all vanish (`h.coeff (m * q - j) = 0` for `¬ q ∣ j`). -/
private theorem poly_eq_sum_prime_pow_multiples {F : Type*} [Field F] {q : ℕ} (hq : 1 ≤ q)
    (m : ℕ) {h : F[X]} (_hmon : h.Monic) (hdeg : h.natDegree = m * q) (hc0 : h.coeff 0 = 0)
    (hkill : ∀ j : ℕ, 1 ≤ j → j < m * q → ¬ (q ∣ j) → h.coeff (m * q - j) = 0) :
    h = ∑ s ∈ Finset.Icc 1 m, C (h.coeff (s * q)) * X ^ (s * q) := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hgt : m * q < n
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
    intro s hs
    have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
    have hsq_le : s * q ≤ m * q := Nat.mul_le_mul_right q hsm
    have hne : n ≠ s * q := by omega
    simp [hne]
  · by_cases hn0 : n = 0
    · subst hn0
      rw [hc0, Finset.sum_eq_zero]
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsq_pos : 0 < s * q := Nat.mul_pos (by omega) (by omega)
      have hne : (0 : ℕ) ≠ s * q := by omega
      simp [hne]
    · by_cases hdvd : q ∣ n
      · rcases hdvd with ⟨s, rfl⟩
        have hs1 : 1 ≤ s := by
          by_contra h0
          have hs0 : s = 0 := by omega
          subst hs0; simp at hn0
        have hsm : s ≤ m := by
          by_contra hgt_s
          have : m * q < q * s := by nlinarith
          omega
        rw [Finset.sum_eq_single s]
        · simp [mul_comm q s]
        · intro t _ hts
          have hne : q * s ≠ t * q := by
            intro heq
            rw [mul_comm q s] at heq
            exact hts (Nat.eq_of_mul_eq_mul_right (by omega) heq).symm
          simp [hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hs1, hsm⟩))
      · have hlt : n < m * q := by
          by_contra heq
          have hnm : n = m * q := by omega
          exact hdvd ⟨m, by rw [hnm, mul_comm]⟩
        have hnot_j : ¬ (q ∣ m * q - n) := by
          rintro ⟨t, ht⟩
          apply hdvd
          have htm : t ≤ m := by
            by_contra hgt_t
            have hsub_lt : m * q - n < m * q := Nat.sub_lt (by omega) (by omega)
            have : m * q < q * t := by nlinarith
            omega
          refine ⟨m - t, ?_⟩
          have hmul_sub : q * (m - t) = m * q - q * t := by
            rw [Nat.mul_sub, mul_comm q m]
          rw [hmul_sub, ← ht]
          omega
        have hcz := hkill (m * q - n) (by omega) (by omega) hnot_j
        rw [show m * q - (m * q - n) = n by omega] at hcz
        rw [hcz, Finset.sum_eq_zero]
        intro s _
        have hne : n ≠ s * q := by
          intro heq
          exact hdvd ⟨s, by rw [heq, mul_comm]⟩
        simp [hne]

/-- If `h, g ∈ F[X]` have exact degrees `d, n ≥ 1` and `h.resultant g d n = 0`, then `h` and `g`
share a root in `AlgebraicClosure F`. -/
private theorem exists_algClosure_common_root_of_formal_resultant_zero
    {F : Type*} [Field F] {h g : F[X]} (d n : ℕ)
    (hd : 1 ≤ d) (hh_deg : h.natDegree = d) (hg_le : g.natDegree ≤ n) (hg_lead : g.coeff n ≠ 0)
    (hres : h.resultant g d n = 0) :
    ∃ α : AlgebraicClosure F,
      (h.map (algebraMap F (AlgebraicClosure F))).eval α = 0 ∧
      (g.map (algebraMap F (AlgebraicClosure F))).eval α = 0 := by
  have hg_deg : g.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero hg_le hg_lead
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hh_deg
    omega
  have hres_def : h.resultant g = 0 := by
    rwa [hh_deg, hg_deg]
  have hnotcop : ¬ IsCoprime h g := (Polynomial.resultant_eq_zero_iff.mp hres_def).2
  have hnotcop_bar : ¬ IsCoprime (h.map (algebraMap F (AlgebraicClosure F)))
      (g.map (algebraMap F (AlgebraicClosure F))) := by
    rwa [isCoprime_map]
  exact not_isCoprime_iff_exists_common_root_of_isAlgClosed.mp hnotcop_bar

/-- **Graf von Bothmer, Labs, Schicho, and van de Woestijne (2007), Theorem 2.1**:
the Casas-Alvero Conjecture holds over every characteristic-zero field `K` in every prime-power
degree `d = p ^ e` (`p` prime, `e ≥ 1`). -/
theorem casasAlvero_prime_power_degree {K : Type u} [Field K] [CharZero K]
    {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) {f : K[X]}
    (hmon : f.Monic) (hd : f.natDegree = p ^ e) (hca : IsCasasAlveroPolynomial f) :
    ∃ r : K, f = (X - C r) ^ f.natDegree := by
  set d := p ^ e with hd_def
  have hd_ge : 2 ≤ d := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  obtain ⟨r, _, hmon_t, hdeg_t, hc0, hca_t⟩ :=
    monic_shift_to_zero_root_of_casasAlvero hmon (by omega) hca
  set g := taylor r f
  have hgd : g.natDegree = d := by omega
  have hg_eq : g = X ^ d := by
    by_contra hne
    obtain ⟨W, hpF, hh_mon, hh_deg, _, ⟨j, hj1, hjd, hj_nz⟩, hh_res⟩ :=
      exists_residueFieldWitness_of_nontrivial_casasAlvero hp hd_ge hmon_t hgd hc0 hca_t hne
    have hkill := coeff_sub_eq_zero_of_not_prime_pow_dvd (F := W.Carrier) (p := p) (m := 1) (e := e)
      hp hpF (by decide) he hh_mon (by simpa [← hd_def] using hh_deg)
      (by simpa [← hd_def] using hh_res)
    have hnot_dvd : ¬ (p ^ e ∣ j) := by
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hzero := hkill j hj1 (by simpa [← hd_def] using hjd) hnot_dvd
    simp only [one_mul, ← hd_def] at hzero
    exact hj_nz hzero
  refine ⟨r, ?_⟩
  rw [hd]
  have hf_rec : f = taylor (-r) g := by simp [g, taylor_taylor]
  rw [hf_rec, hg_eq, taylor_X_pow]
  simp [sub_eq_add_neg]

/-- **Graf von Bothmer, Labs, Schicho, and van de Woestijne (2007), Proposition 2.3**:
the Casas-Alvero Conjecture holds over every characteristic-zero field `K` in every
twice-prime-power degree `d = 2 * p ^ e` (`p` prime, `e ≥ 1`). -/
theorem casasAlvero_twice_prime_power_degree {K : Type u} [Field K] [CharZero K]
    {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) {f : K[X]}
    (hmon : f.Monic) (hd : f.natDegree = 2 * p ^ e) (hca : IsCasasAlveroPolynomial f) :
    ∃ r : K, f = (X - C r) ^ f.natDegree := by
  by_cases hp2 : p = 2
  · subst hp2
    have hpow : 2 * 2 ^ e = 2 ^ (e + 1) := by ring
    exact casasAlvero_prime_power_degree Nat.prime_two (by omega) hmon (hd.trans hpow) hca
  · set q := p ^ e with hq_def
    have hq_ge : 2 ≤ q := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    set d := 2 * q with hd_def
    obtain ⟨r, _, hmon_t, hdeg_t, hc0, hca_t⟩ :=
      monic_shift_to_zero_root_of_casasAlvero hmon (by omega) hca
    set g := taylor r f
    have hgd : g.natDegree = d := by omega
    have hg_eq : g = X ^ d := by
      by_contra hne
      obtain ⟨W, hpF, hh_mon, hh_deg, hh_c0, ⟨j, _, hjd, hj_nz⟩, hh_res⟩ :=
        exists_residueFieldWitness_of_nontrivial_casasAlvero hp (by omega) hmon_t hgd hc0 hca_t hne
      let F := W.Carrier
      let h : F[X] := W.poly
      have hkill := coeff_sub_eq_zero_of_not_prime_pow_dvd (F := F) (p := p) (m := 2) (e := e)
        hp hpF (by decide) he hh_mon hh_deg hh_res
      have hsum := poly_eq_sum_prime_pow_multiples (q := q) (by omega) 2 hh_mon hh_deg
        hh_c0 (by simpa [← hq_def] using hkill)
      set u : F := h.coeff q
      have hcd : h.coeff (2 * q) = 1 := by
        change W.poly.coeff (2 * q) = 1
        rw [← hd_def, ← hh_deg]
        exact hh_mon.coeff_natDegree
      have hh_form : h = X ^ (2 * q) + C u * X ^ q := by
        have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
        rw [hIcc, Finset.sum_pair (by decide)] at hsum
        change h = C (h.coeff (1 * q)) * X ^ (1 * q) + C (h.coeff (2 * q)) * X ^ (2 * q) at hsum
        rw [one_mul, hcd, C_1, one_mul] at hsum
        rw [hsum]; ring
      have h2_ne : (2 : F) ≠ 0 := by
        simpa using prime_cast_ne_zero_of_ne hp Nat.prime_two (Ne.symm hp2) hpF
      have hch_2_1 : (((2 * q).choose q : ℕ) : F) = 2 := by
        have hmod := choose_mul_pow_modEq hp 2 1 e
        simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hHq : hasseDeriv q h = C (2 : F) * X ^ q + C u := by
        rw [hh_form, map_add, ← smul_eq_C_mul u, LinearMap.map_smul, smul_eq_C_mul,
          hasseDeriv_X_pow, hasseDeriv_X_pow, show 2 * q - q = q by omega, Nat.sub_self,
          pow_zero, mul_one, Nat.choose_self, Nat.cast_one, C_1, mul_one, hch_2_1]
      have hHq_le : (hasseDeriv q h).natDegree ≤ q :=
        (natDegree_hasseDeriv_le h q).trans (by change W.poly.natDegree - q ≤ q; rw [hh_deg]; omega)
      have hHq_lead : (hasseDeriv q h).coeff q ≠ 0 := by
        rw [hHq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
        simpa [show q ≠ 0 by omega] using h2_ne
      have hres_q : h.resultant (hasseDeriv q h) d q = 0 := by
        have hr := hh_res q (by omega) (by omega)
        rwa [show d - q = q by omega] at hr
      obtain ⟨α, hα_h, hα_Hq⟩ := exists_algClosure_common_root_of_formal_resultant_zero
        d q (by omega) hh_deg hHq_le hHq_lead hres_q
      let φ : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
      set y := α ^ q
      have heq1 : y ^ 2 + φ u * y = 0 := by
        have hev : (h.map φ).eval α = α ^ (2 * q) + φ u * α ^ q := by
          rw [hh_form]; simp
        rw [hα_h] at hev
        have hpow2 : α ^ (2 * q) = y ^ 2 := by dsimp [y]; rw [← pow_mul, mul_comm]
        rw [hpow2] at hev
        exact hev.symm
      have heq2 : 2 * y + φ u = 0 := by
        have hev : ((hasseDeriv q h).map φ).eval α = 2 * y + φ u := by
          rw [hHq]; simp [y, map_ofNat]
        rw [hα_Hq] at hev
        exact hev.symm
      have hu2 : (φ u) ^ 2 = 0 := by
        linear_combination -4 * heq1 + (2 * y + φ u) * heq2
      have hu_zero : u = 0 := φ.injective (by simpa using eq_zero_of_pow_eq_zero hu2)
      have hh_pure : h = X ^ d := by
        rw [hh_form, hu_zero, C_0, zero_mul, add_zero, hd_def]
      change h.coeff (d - j) ≠ 0 at hj_nz
      rw [hh_pure, coeff_X_pow] at hj_nz
      simp [show d - j ≠ d by omega] at hj_nz
    refine ⟨r, ?_⟩
    rw [hd]
    have hf_rec : f = taylor (-r) g := by simp [g, taylor_taylor]
    rw [hf_rec, hg_eq, taylor_X_pow]
    simp [sub_eq_add_neg]

/-- **Draisma and de Jong (2011), Proposition 2**:
the Casas-Alvero Conjecture holds over every characteristic-zero field `K` in every
thrice-prime-power degree `d = 3 * p ^ e` with `p ≠ 2` (`p` odd prime, `e ≥ 1`). -/
theorem casasAlvero_thrice_prime_power_degree {K : Type u} [Field K] [CharZero K]
    {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e) {f : K[X]}
    (hmon : f.Monic) (hd : f.natDegree = 3 * p ^ e) (hca : IsCasasAlveroPolynomial f) :
    ∃ r : K, f = (X - C r) ^ f.natDegree := by
  by_cases hp3 : p = 3
  · subst hp3
    have hpow : 3 * 3 ^ e = 3 ^ (e + 1) := by ring
    exact casasAlvero_prime_power_degree Nat.prime_three (by omega) hmon (hd.trans hpow) hca
  · set q := p ^ e with hq_def
    have hq_ge : 2 ≤ q := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    set d := 3 * q with hd_def
    obtain ⟨r, _, hmon_t, hdeg_t, hc0, hca_t⟩ :=
      monic_shift_to_zero_root_of_casasAlvero hmon (by omega) hca
    set g := taylor r f
    have hgd : g.natDegree = d := by omega
    have hg_eq : g = X ^ d := by
      by_contra hne
      obtain ⟨W, hpF, hh_mon, hh_deg, hh_c0, ⟨j, _, hjd, hj_nz⟩, hh_res⟩ :=
        exists_residueFieldWitness_of_nontrivial_casasAlvero hp (by omega) hmon_t hgd hc0 hca_t hne
      let F := W.Carrier
      let h : F[X] := W.poly
      have hkill := coeff_sub_eq_zero_of_not_prime_pow_dvd (F := F) (p := p) (m := 3) (e := e)
        hp hpF (by decide) he hh_mon hh_deg hh_res
      have hsum := poly_eq_sum_prime_pow_multiples (q := q) (by omega) 3 hh_mon hh_deg
        hh_c0 (by simpa [← hq_def] using hkill)
      set u : F := h.coeff (2 * q)
      set v : F := h.coeff q
      have hcd : h.coeff (3 * q) = 1 := by
        change W.poly.coeff (3 * q) = 1
        rw [← hd_def, ← hh_deg]
        exact hh_mon.coeff_natDegree
      have hh_form : h = X ^ (3 * q) + C u * X ^ (2 * q) + C v * X ^ q := by
        have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
        rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hsum
        change h = C (h.coeff (1 * q)) * X ^ (1 * q) +
          (C (h.coeff (2 * q)) * X ^ (2 * q) + C (h.coeff (3 * q)) * X ^ (3 * q)) at hsum
        rw [one_mul, hcd, C_1, one_mul] at hsum
        rw [hsum]; ring
      let φ : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
      have hpFbar : ((p : ℕ) : AlgebraicClosure F) = 0 := by
        simpa using congrArg φ hpF
      have h2_alg_ne : (2 : AlgebraicClosure F) ≠ 0 := by
        simpa using prime_cast_ne_zero_of_ne hp Nat.prime_two (Ne.symm hp2) hpFbar
      have h3_ne_F : (3 : F) ≠ 0 := by
        simpa using prime_cast_ne_zero_of_ne hp Nat.prime_three (Ne.symm hp3) hpF
      have hch_3_2 : (((3 * q).choose (2 * q) : ℕ) : F) = 3 := by
        have hmod := choose_mul_pow_modEq hp 3 2 e
        rw [← hq_def, show Nat.choose 3 2 = 3 by decide] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hch_3_1 : (((3 * q).choose q : ℕ) : F) = 3 := by
        have hmod := choose_mul_pow_modEq hp 3 1 e
        simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hch_2_1 : (((2 * q).choose q : ℕ) : F) = 2 := by
        have hmod := choose_mul_pow_modEq hp 2 1 e
        simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hH2q : hasseDeriv (2 * q) h = C (3 : F) * X ^ q + C u := by
        rw [hh_form, map_add, map_add, ← smul_eq_C_mul u, ← smul_eq_C_mul v,
          LinearMap.map_smul, LinearMap.map_smul, smul_eq_C_mul, smul_eq_C_mul,
          hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
          show 3 * q - 2 * q = q by omega, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_self, Nat.cast_one, C_1, mul_one,
          Nat.choose_eq_zero_of_lt (by omega : q < 2 * q), Nat.cast_zero, C_0, zero_mul, mul_zero,
          add_zero, hch_3_2]
      have hHq : hasseDeriv q h = C (3 : F) * X ^ (2 * q) + C (2 * u) * X ^ q + C v := by
        rw [hh_form, map_add, map_add, ← smul_eq_C_mul u, ← smul_eq_C_mul v,
          LinearMap.map_smul, LinearMap.map_smul, smul_eq_C_mul, smul_eq_C_mul,
          hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
          show 3 * q - q = 2 * q by omega, show 2 * q - q = q by omega, Nat.sub_self, pow_zero,
          mul_one, Nat.choose_self, Nat.cast_one, C_1, mul_one, hch_3_1, hch_2_1]
        simp only [C_mul]
        ring
      obtain ⟨α2, hα2_h, hα2_H⟩ := exists_algClosure_common_root_of_formal_resultant_zero
        d q (by omega) hh_deg
        ((natDegree_hasseDeriv_le h (2 * q)).trans
          (by change W.poly.natDegree - 2 * q ≤ q; rw [hh_deg]; omega))
        (by rw [hH2q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
            simpa [show q ≠ 0 by omega] using h3_ne_F)
        (by have hr := hh_res (2 * q) (by omega) (by omega)
            rwa [show d - 2 * q = q by omega] at hr)
      obtain ⟨α1, hα1_h, hα1_H⟩ := exists_algClosure_common_root_of_formal_resultant_zero
        d (2 * q) (by omega) hh_deg
        ((natDegree_hasseDeriv_le h q).trans
          (by change W.poly.natDegree - q ≤ 2 * q; rw [hh_deg]; omega))
        (by rw [hHq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_C]
            simpa [show 2 * q ≠ 0 by omega, show 2 * q ≠ q by omega] using h3_ne_F)
        (by have hr := hh_res q (by omega) (by omega)
            rwa [show d - q = 2 * q by omega] at hr)
      set y2 := α2 ^ q
      set y1 := α1 ^ q
      set U := φ u
      set Vv := φ v
      have hg2 : y2 * (y2 ^ 2 + U * y2 + Vv) = 0 := by
        have hev : (h.map φ).eval α2 = α2 ^ (3 * q) + U * α2 ^ (2 * q) + Vv * α2 ^ q := by
          rw [hh_form]; simp [U, Vv]
        rw [hα2_h] at hev
        have hp3' : α2 ^ (3 * q) = y2 ^ 3 := by dsimp [y2]; rw [← pow_mul, mul_comm]
        have hp2' : α2 ^ (2 * q) = y2 ^ 2 := by dsimp [y2]; rw [← pow_mul, mul_comm]
        rw [hp3', hp2'] at hev
        linear_combination -hev
      have hh2 : 3 * y2 + U = 0 := by
        have hev : ((hasseDeriv (2 * q) h).map φ).eval α2 = 3 * y2 + U := by
          rw [hH2q]; simp [y2, U, map_ofNat]
        rw [hα2_H] at hev
        exact hev.symm
      have hg1 : y1 * (y1 ^ 2 + U * y1 + Vv) = 0 := by
        have hev : (h.map φ).eval α1 = α1 ^ (3 * q) + U * α1 ^ (2 * q) + Vv * α1 ^ q := by
          rw [hh_form]; simp [U, Vv]
        rw [hα1_h] at hev
        have hp3' : α1 ^ (3 * q) = y1 ^ 3 := by dsimp [y1]; rw [← pow_mul, mul_comm]
        have hp2' : α1 ^ (2 * q) = y1 ^ 2 := by dsimp [y1]; rw [← pow_mul, mul_comm]
        rw [hp3', hp2'] at hev
        linear_combination -hev
      have hh1 : 3 * y1 ^ 2 + 2 * U * y1 + Vv = 0 := by
        have hev : ((hasseDeriv q h).map φ).eval α1 = 3 * α1 ^ (2 * q) + 2 * U * y1 + Vv := by
          rw [hHq]; simp [y1, U, Vv, map_ofNat]
        rw [hα1_H] at hev
        have hp2' : α1 ^ (2 * q) = y1 ^ 2 := by dsimp [y1]; rw [← pow_mul, mul_comm]
        rw [hp2'] at hev
        exact hev.symm
      have hrel2 : U * (2 * U ^ 2 - 9 * Vv) = 0 := by
        rcases mul_eq_zero.mp hg2 with hy2 | hquad2
        · have hU : U = 0 := by rw [hy2] at hh2; simpa using hh2
          simp [hU]
        · linear_combination U * ((3 * y2 + 2 * U) * hh2 - 9 * hquad2)
      have hrel1 : Vv * (U ^ 2 - 4 * Vv) = 0 := by
        rcases mul_eq_zero.mp hg1 with hy1 | hquad1
        · have hV : Vv = 0 := by rw [hy1] at hh1; simpa using hh1
          simp [hV]
        · have hlin0 : U * y1 + 2 * Vv = 0 := by
            linear_combination 3 * hquad1 - hh1
          linear_combination -U ^ 2 * hquad1 + (U * y1 + U ^ 2 - 2 * Vv) * hlin0
      have hUV_zero : U = 0 ∧ Vv = 0 := by
        rcases mul_eq_zero.mp hrel1 with hV0 | hU2
        · rw [hV0] at hrel2
          have hU3 : 2 * U ^ 3 = 0 := by linear_combination hrel2
          have hU0 : U = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hU3).resolve_left h2_alg_ne)
          exact ⟨hU0, hV0⟩
        · rcases mul_eq_zero.mp hrel2 with hU0 | h9V
          · rw [hU0] at hU2
            have h4V : 2 * (2 * Vv) = 0 := by linear_combination -hU2
            have hV0 : Vv = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp h4V).resolve_left h2_alg_ne)).resolve_left h2_alg_ne
            exact ⟨hU0, hV0⟩
          · have hV0 : Vv = 0 := by linear_combination 2 * hU2 - h9V
            rw [hV0] at hU2
            have hU0 : U = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination hU2)
            exact ⟨hU0, hV0⟩
      have hu0 : u = 0 := φ.injective (by simpa [U] using hUV_zero.1)
      have hv0 : v = 0 := φ.injective (by simpa [Vv] using hUV_zero.2)
      have hh_pure : h = X ^ d := by
        rw [hh_form, hu0, hv0]
        simp [hd_def]
      change h.coeff (d - j) ≠ 0 at hj_nz
      rw [hh_pure, coeff_X_pow] at hj_nz
      simp [show d - j ≠ d by omega] at hj_nz
    refine ⟨r, ?_⟩
    rw [hd]
    have hf_rec : f = taylor (-r) g := by simp [g, taylor_taylor]
    rw [hf_rec, hg_eq, taylor_X_pow]
    simp [sub_eq_add_neg]

/-- **Draisma and de Jong (2011), Proposition 3**:
the Casas-Alvero Conjecture holds over every characteristic-zero field `K` in every
quadruple-prime-power degree `d = 4 * p ^ e` with `p ∉ {3, 5, 7}` (`p` prime, `e ≥ 1`). -/
theorem casasAlvero_quadruple_prime_power_degree {K : Type u} [Field K] [CharZero K]
    {p e : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp7 : p ≠ 7) (he : 1 ≤ e)
    {f : K[X]} (hmon : f.Monic) (hd : f.natDegree = 4 * p ^ e)
    (hca : IsCasasAlveroPolynomial f) :
    ∃ r : K, f = (X - C r) ^ f.natDegree := by
  by_cases hp2 : p = 2
  · subst hp2
    have hpow : 4 * 2 ^ e = 2 ^ (e + 2) := by ring
    exact casasAlvero_prime_power_degree Nat.prime_two (by omega) hmon (hd.trans hpow) hca
  · set q := p ^ e with hq_def
    have hq_ge : 2 ≤ q := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    set d := 4 * q with hd_def
    obtain ⟨r, _, hmon_t, hdeg_t, hc0, hca_t⟩ :=
      monic_shift_to_zero_root_of_casasAlvero hmon (by omega) hca
    set g := taylor r f
    have hgd : g.natDegree = d := by omega
    have hg_eq : g = X ^ d := by
      by_contra hne
      obtain ⟨W, hpF, hh_mon, hh_deg, hh_c0, ⟨j, _, hjd, hj_nz⟩, hh_res⟩ :=
        exists_residueFieldWitness_of_nontrivial_casasAlvero hp (by omega) hmon_t hgd hc0 hca_t hne
      let F := W.Carrier
      let h : F[X] := W.poly
      have hkill := coeff_sub_eq_zero_of_not_prime_pow_dvd (F := F) (p := p) (m := 4) (e := e)
        hp hpF (by decide) he hh_mon hh_deg hh_res
      have hsum := poly_eq_sum_prime_pow_multiples (q := q) (by omega) 4 hh_mon hh_deg
        hh_c0 (by simpa [← hq_def] using hkill)
      set u : F := h.coeff (3 * q)
      set v : F := h.coeff (2 * q)
      set w : F := h.coeff q
      have hcd : h.coeff (4 * q) = 1 := by
        change W.poly.coeff (4 * q) = 1
        rw [← hd_def, ← hh_deg]
        exact hh_mon.coeff_natDegree
      have hh_form :
          h = X ^ (4 * q) + C u * X ^ (3 * q) + C v * X ^ (2 * q) + C w * X ^ q := by
        have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
        rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_pair (by decide)] at hsum
        change h = C (h.coeff (1 * q)) * X ^ (1 * q) +
          (C (h.coeff (2 * q)) * X ^ (2 * q) +
            (C (h.coeff (3 * q)) * X ^ (3 * q) + C (h.coeff (4 * q)) * X ^ (4 * q))) at hsum
        rw [one_mul, hcd, C_1, one_mul] at hsum
        rw [hsum]; ring
      let φ : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
      have hpFbar : ((p : ℕ) : AlgebraicClosure F) = 0 := by
        simpa using congrArg φ hpF
      have h2_F : (2 : F) ≠ 0 := by
        simpa using prime_cast_ne_zero_of_ne hp Nat.prime_two (Ne.symm hp2) hpF
      have h3_F : (3 : F) ≠ 0 := by
        simpa using prime_cast_ne_zero_of_ne hp Nat.prime_three (Ne.symm hp3) hpF
      have h4_F : (4 : F) ≠ 0 := by
        have : (4 : F) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2_F h2_F
      have h6_F : (6 : F) ≠ 0 := by
        have : (6 : F) = 2 * 3 := by norm_num
        rw [this]; exact mul_ne_zero h2_F h3_F
      have h2_ne : (2 : AlgebraicClosure F) ≠ 0 := by
        simpa using prime_cast_ne_zero_of_ne hp Nat.prime_two (Ne.symm hp2) hpFbar
      have h3_ne : (3 : AlgebraicClosure F) ≠ 0 := by
        simpa using prime_cast_ne_zero_of_ne hp Nat.prime_three (Ne.symm hp3) hpFbar
      have h5_ne : (5 : AlgebraicClosure F) ≠ 0 := by
        simpa using prime_cast_ne_zero_of_ne hp (by decide : Nat.Prime 5) (Ne.symm hp5) hpFbar
      have h7_ne : (7 : AlgebraicClosure F) ≠ 0 := by
        simpa using prime_cast_ne_zero_of_ne hp (by decide : Nat.Prime 7) (Ne.symm hp7) hpFbar
      have hch_4_3 : (((4 * q).choose (3 * q) : ℕ) : F) = 4 := by
        have hmod := choose_mul_pow_modEq hp 4 3 e
        rw [← hq_def, show Nat.choose 4 3 = 4 by decide] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hch_4_2 : (((4 * q).choose (2 * q) : ℕ) : F) = 6 := by
        have hmod := choose_mul_pow_modEq hp 4 2 e
        rw [← hq_def, show Nat.choose 4 2 = 6 by decide] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hch_4_1 : (((4 * q).choose q : ℕ) : F) = 4 := by
        have hmod := choose_mul_pow_modEq hp 4 1 e
        simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hch_3_2 : (((3 * q).choose (2 * q) : ℕ) : F) = 3 := by
        have hmod := choose_mul_pow_modEq hp 3 2 e
        rw [← hq_def, show Nat.choose 3 2 = 3 by decide] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hch_3_1 : (((3 * q).choose q : ℕ) : F) = 3 := by
        have hmod := choose_mul_pow_modEq hp 3 1 e
        simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hch_2_1 : (((2 * q).choose q : ℕ) : F) = 2 := by
        have hmod := choose_mul_pow_modEq hp 2 1 e
        simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
        exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
      have hH3q : hasseDeriv (3 * q) h = C (4 : F) * X ^ q + C u := by
        rw [hh_form, map_add, map_add, map_add,
          ← smul_eq_C_mul u, ← smul_eq_C_mul v, ← smul_eq_C_mul w,
          LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
          smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
          hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
          show 4 * q - 3 * q = q by omega, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_self, Nat.cast_one, C_1, mul_one,
          Nat.choose_eq_zero_of_lt (by omega : 2 * q < 3 * q),
          Nat.choose_eq_zero_of_lt (by omega : q < 3 * q), hch_4_3]
        simp
      have hH2q : hasseDeriv (2 * q) h = C (6 : F) * X ^ (2 * q) + C (3 * u) * X ^ q + C v := by
        rw [hh_form, map_add, map_add, map_add,
          ← smul_eq_C_mul u, ← smul_eq_C_mul v, ← smul_eq_C_mul w,
          LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
          smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
          hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
          show 4 * q - 2 * q = 2 * q by omega, show 3 * q - 2 * q = q by omega,
          Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, C_1, mul_one,
          Nat.choose_eq_zero_of_lt (by omega : q < 2 * q), hch_4_2, hch_3_2]
        simp only [Nat.cast_zero, C_0, zero_mul, mul_zero, add_zero, C_mul]
        ring
      have hHq : hasseDeriv q h =
          C (4 : F) * X ^ (3 * q) + C (3 * u) * X ^ (2 * q) + C (2 * v) * X ^ q + C w := by
        rw [hh_form, map_add, map_add, map_add,
          ← smul_eq_C_mul u, ← smul_eq_C_mul v, ← smul_eq_C_mul w,
          LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
          smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
          hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
          show 4 * q - q = 3 * q by omega, show 3 * q - q = 2 * q by omega,
          show 2 * q - q = q by omega, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_self, Nat.cast_one, C_1, mul_one, hch_4_1, hch_3_1, hch_2_1]
        simp only [C_mul]
        ring
      obtain ⟨α3, hα3_h, hα3_H⟩ := exists_algClosure_common_root_of_formal_resultant_zero
        d q (by omega) hh_deg
        ((natDegree_hasseDeriv_le h (3 * q)).trans
          (by change W.poly.natDegree - 3 * q ≤ q; rw [hh_deg]; omega))
        (by rw [hH3q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
            simpa [show q ≠ 0 by omega] using h4_F)
        (by have hr := hh_res (3 * q) (by omega) (by omega)
            rwa [show d - 3 * q = q by omega] at hr)
      obtain ⟨α2, hα2_h, hα2_H⟩ := exists_algClosure_common_root_of_formal_resultant_zero
        d (2 * q) (by omega) hh_deg
        ((natDegree_hasseDeriv_le h (2 * q)).trans
          (by change W.poly.natDegree - 2 * q ≤ 2 * q; rw [hh_deg]; omega))
        (by rw [hH2q, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_C]
            simpa [show 2 * q ≠ 0 by omega, show 2 * q ≠ q by omega] using h6_F)
        (by have hr := hh_res (2 * q) (by omega) (by omega)
            rwa [show d - 2 * q = 2 * q by omega] at hr)
      obtain ⟨α1, hα1_h, hα1_H⟩ := exists_algClosure_common_root_of_formal_resultant_zero
        d (3 * q) (by omega) hh_deg
        ((natDegree_hasseDeriv_le h q).trans
          (by change W.poly.natDegree - q ≤ 3 * q; rw [hh_deg]; omega))
        (by rw [hHq, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
              coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_C]
            simpa [show 3 * q ≠ 0 by omega, show 3 * q ≠ 2 * q by omega,
              show 3 * q ≠ q by omega] using h4_F)
        (by have hr := hh_res q (by omega) (by omega)
            rwa [show d - q = 3 * q by omega] at hr)
      set y3 := α3 ^ q
      set y2 := α2 ^ q
      set y1 := α1 ^ q
      set U := φ u
      set Vv := φ v
      set Ww := φ w
      have eval_h : ∀ α : AlgebraicClosure F, (h.map φ).eval α = 0 →
          (α ^ q) * ((α ^ q) ^ 3 + U * (α ^ q) ^ 2 + Vv * (α ^ q) + Ww) = 0 := by
        intro α hα
        have hev : (h.map φ).eval α =
            α ^ (4 * q) + U * α ^ (3 * q) + Vv * α ^ (2 * q) + Ww * α ^ q := by
          rw [hh_form]; simp [U, Vv, Ww]
        rw [hα] at hev
        have hp4 : α ^ (4 * q) = (α ^ q) ^ 4 := by rw [← pow_mul, mul_comm]
        have hp3' : α ^ (3 * q) = (α ^ q) ^ 3 := by rw [← pow_mul, mul_comm]
        have hp2' : α ^ (2 * q) = (α ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [hp4, hp3', hp2'] at hev
        linear_combination -hev
      have hg3 : y3 * (y3 ^ 3 + U * y3 ^ 2 + Vv * y3 + Ww) = 0 := eval_h α3 hα3_h
      have hg2 : y2 * (y2 ^ 3 + U * y2 ^ 2 + Vv * y2 + Ww) = 0 := eval_h α2 hα2_h
      have hg1 : y1 * (y1 ^ 3 + U * y1 ^ 2 + Vv * y1 + Ww) = 0 := eval_h α1 hα1_h
      have hh3 : 4 * y3 + U = 0 := by
        have hev : ((hasseDeriv (3 * q) h).map φ).eval α3 = 4 * y3 + U := by
          rw [hH3q]; simp [y3, U, map_ofNat]
        rw [hα3_H] at hev; exact hev.symm
      have hh2 : 6 * y2 ^ 2 + 3 * U * y2 + Vv = 0 := by
        have hev : ((hasseDeriv (2 * q) h).map φ).eval α2 = 6 * α2 ^ (2 * q) + 3 * U * y2 + Vv := by
          rw [hH2q]; simp [y2, U, Vv, map_ofNat]
        rw [hα2_H] at hev
        have hp2' : α2 ^ (2 * q) = y2 ^ 2 := by dsimp [y2]; rw [← pow_mul, mul_comm]
        rw [hp2'] at hev; exact hev.symm
      have hh1 : 4 * y1 ^ 3 + 3 * U * y1 ^ 2 + 2 * Vv * y1 + Ww = 0 := by
        have hev : ((hasseDeriv q h).map φ).eval α1 =
            4 * α1 ^ (3 * q) + 3 * U * α1 ^ (2 * q) + 2 * Vv * y1 + Ww := by
          rw [hHq]; simp [y1, U, Vv, Ww, map_ofNat]
        rw [hα1_H] at hev
        have hp3' : α1 ^ (3 * q) = y1 ^ 3 := by dsimp [y1]; rw [← pow_mul, mul_comm]
        have hp2' : α1 ^ (2 * q) = y1 ^ 2 := by dsimp [y1]; rw [← pow_mul, mul_comm]
        rw [hp3', hp2'] at hev; exact hev.symm
      have hrel3 : U * (3 * U ^ 3 - 16 * U * Vv + 64 * Ww) = 0 := by
        rcases mul_eq_zero.mp hg3 with hy3 | hcub3
        · have hU0 : U = 0 := by rw [hy3] at hh3; simpa using hh3
          simp [hU0]
        · linear_combination U * (64 * hcub3 -
            (16 * y3 ^ 2 + 12 * U * y3 + 16 * Vv - 3 * U ^ 2) * hh3)
      have hrel2 : Vv * (27 * U ^ 3 * Ww - 6 * U ^ 2 * Vv ^ 2 - 126 * U * Vv * Ww +
          25 * Vv ^ 3 + 216 * Ww ^ 2) = 0 := by
        rcases mul_eq_zero.mp hg2 with hy2 | hcub2
        · have hV0 : Vv = 0 := by rw [hy2] at hh2; simpa using hh2
          simp [hV0]
        · have hr2 : (-3 * U ^ 2 + 10 * Vv) * y2 + (-U * Vv + 12 * Ww) = 0 := by
            linear_combination 12 * hcub2 - (2 * y2 + U) * hh2
          have h4eq2 : 4 * (27 * U ^ 3 * Ww - 6 * U ^ 2 * Vv ^ 2 - 126 * U * Vv * Ww +
              25 * Vv ^ 3 + 216 * Ww ^ 2) = 0 := by
            linear_combination (-3 * U ^ 2 + 10 * Vv) ^ 2 * hh2 -
              (6 * (-3 * U ^ 2 + 10 * Vv) * y2 + 3 * U * (-3 * U ^ 2 + 10 * Vv) -
                6 * (-U * Vv + 12 * Ww)) * hr2
          have h4_alg : (4 : AlgebraicClosure F) ≠ 0 := by
            have : (4 : AlgebraicClosure F) = 2 * 2 := by norm_num
            rw [this]; exact mul_ne_zero h2_ne h2_ne
          have heq2 := (mul_eq_zero.mp h4eq2).resolve_left h4_alg
          simp [heq2]
      have hrel1 : Ww * (4 * U ^ 3 * Ww - U ^ 2 * Vv ^ 2 - 18 * U * Vv * Ww +
          4 * Vv ^ 3 + 27 * Ww ^ 2) = 0 := by
        rcases mul_eq_zero.mp hg1 with hy1 | hcub1
        · have hW0 : Ww = 0 := by rw [hy1] at hh1; simpa using hh1
          simp [hW0]
        · have hq1 : U * y1 ^ 2 + 2 * Vv * y1 + 3 * Ww = 0 := by
            linear_combination 4 * hcub1 - hh1
          by_cases hU0 : U = 0
          · rw [hU0] at hcub1 hq1 ⊢
            linear_combination -8 * Vv ^ 3 * hcub1 +
              (4 * Vv ^ 2 * y1 ^ 2 - 6 * Vv * Ww * y1 + 9 * Ww ^ 2 + 4 * Vv ^ 3) * hq1
          · have hr1 : (-U ^ 2 * Vv - 3 * U * Ww + 4 * Vv ^ 2) * y1 +
                (-2 * U ^ 2 * Ww + 6 * Vv * Ww) = 0 := by
              linear_combination U ^ 2 * hcub1 - (U * y1 + U ^ 2 - 2 * Vv) * hq1
            have hid1 : U ^ 2 * (Ww * (4 * U ^ 3 * Ww - U ^ 2 * Vv ^ 2 - 18 * U * Vv * Ww +
                4 * Vv ^ 3 + 27 * Ww ^ 2)) = 0 := by
              linear_combination (-U ^ 2 * Vv - 3 * U * Ww + 4 * Vv ^ 2) ^ 2 * hq1 -
                (U * (-U ^ 2 * Vv - 3 * U * Ww + 4 * Vv ^ 2) * y1 +
                  2 * Vv * (-U ^ 2 * Vv - 3 * U * Ww + 4 * Vv ^ 2) -
                  U * (-2 * U ^ 2 * Ww + 6 * Vv * Ww)) * hr1
            exact (mul_eq_zero.mp hid1).resolve_left (pow_ne_zero 2 hU0)
      have hUVW : U = 0 ∧ Vv = 0 ∧ Ww = 0 := by
        by_cases hU0 : U = 0
        · rw [hU0] at hrel2 hrel1
          rcases mul_eq_zero.mp hrel1 with hW0 | h1_0
          · rw [hW0] at hrel2
            have h25 : (5 * 5 : AlgebraicClosure F) * Vv ^ 4 = 0 := by linear_combination hrel2
            have hV0 : Vv = 0 :=
              eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h25).resolve_left (mul_ne_zero h5_ne h5_ne))
            exact ⟨hU0, hV0, hW0⟩
          · rcases mul_eq_zero.mp hrel2 with hV0 | h2_0
            · rw [hV0] at h1_0
              have h27 : (3 * (3 * 3) : AlgebraicClosure F) * Ww ^ 2 = 0 := by
                linear_combination h1_0
              have hW0 : Ww = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h27).resolve_left
                (mul_ne_zero h3_ne (mul_ne_zero h3_ne h3_ne)))
              exact ⟨hU0, hV0, hW0⟩
            · have h7V : 7 * Vv ^ 3 = 0 := by linear_combination 8 * h1_0 - h2_0
              have hV0 : Vv = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h7V).resolve_left h7_ne)
              rw [hV0] at h1_0
              have h27 : (3 * (3 * 3) : AlgebraicClosure F) * Ww ^ 2 = 0 := by
                linear_combination h1_0
              have hW0 : Ww = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h27).resolve_left
                (mul_ne_zero h3_ne (mul_ne_zero h3_ne h3_ne)))
              exact ⟨hU0, hV0, hW0⟩
        · have hw_lin : 64 * Ww = 16 * U * Vv - 3 * U ^ 3 := by
            have h3_0 := (mul_eq_zero.mp hrel3).resolve_left hU0
            linear_combination h3_0
          have h1_scaled : (64 * Ww) * (256 * U ^ 3 * (64 * Ww) - 4096 * U ^ 2 * Vv ^ 2 -
              1152 * U * Vv * (64 * Ww) + 16384 * Vv ^ 3 + 27 * (64 * Ww) ^ 2) = 0 := by
            linear_combination 64 ^ 3 * hrel1
          rw [hw_lin] at h1_scaled
          have hfac1 : U * (3 * U ^ 2 - 16 * Vv) * (5 * U ^ 2 - 16 * Vv) ^ 2 *
              (21 * U ^ 2 - 64 * Vv) = 0 := by
            linear_combination h1_scaled
          have h2_scaled : -13271040 * U ^ 6 * (64 * Vv) + 1990656 * U ^ 4 * (64 * Vv) ^ 2 -
              98304 * U ^ 2 * (64 * Vv) ^ 3 + 1600 * (64 * Vv) ^ 4 = 0 := by
            have h2_mid : Vv * (1728 * U ^ 3 * (64 * Ww) - 24576 * U ^ 2 * Vv ^ 2 -
                8064 * U * Vv * (64 * Ww) + 102400 * Vv ^ 3 + 216 * (64 * Ww) ^ 2) = 0 := by
              linear_combination 64 ^ 2 * hrel2
            rw [hw_lin] at h2_mid
            linear_combination 64 ^ 3 * h2_mid
          have h_3_cases : 3 * U ^ 2 - 16 * Vv = 0 ∨ 5 * U ^ 2 - 16 * Vv = 0 ∨
              21 * U ^ 2 - 64 * Vv = 0 := by
            rcases mul_eq_zero.mp hfac1 with h123 | h4
            · rcases mul_eq_zero.mp h123 with h12 | h3_sq
              · rcases mul_eq_zero.mp h12 with hU_bad | h_first
                · exact False.elim (hU0 hU_bad)
                · exact Or.inl h_first
              · exact Or.inr (Or.inl (eq_zero_of_pow_eq_zero h3_sq))
            · exact Or.inr (Or.inr h4)
          exfalso
          rcases h_3_cases with hc12 | hc20 | hc21
          · have hV64 : 64 * Vv = 12 * U ^ 2 := by linear_combination -4 * hc12
            rw [hV64] at h2_scaled
            have hU8 : (2 ^ 14 * 3 ^ 4 * 7 : AlgebraicClosure F) * U ^ 8 = 0 := by
              linear_combination -h2_scaled
            have hcoeff_ne : (2 ^ 14 * 3 ^ 4 * 7 : AlgebraicClosure F) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (pow_ne_zero 14 h2_ne) (pow_ne_zero 4 h3_ne)) h7_ne
            exact hU0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hU8).resolve_left hcoeff_ne))
          · have hV64 : 64 * Vv = 20 * U ^ 2 := by linear_combination -4 * hc20
            rw [hV64] at h2_scaled
            have hU8 : (2 ^ 14 * 5 ^ 2 : AlgebraicClosure F) * U ^ 8 = 0 := by
              linear_combination h2_scaled
            have hcoeff_ne : (2 ^ 14 * 5 ^ 2 : AlgebraicClosure F) ≠ 0 :=
              mul_ne_zero (pow_ne_zero 14 h2_ne) (pow_ne_zero 2 h5_ne)
            exact hU0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hU8).resolve_left hcoeff_ne))
          · have hV64 : 64 * Vv = 21 * U ^ 2 := by linear_combination -hc21
            rw [hV64] at h2_scaled
            have hU8 : (2 ^ 6 * 3 ^ 4 * 7 : AlgebraicClosure F) * U ^ 8 = 0 := by
              linear_combination -h2_scaled
            have hcoeff_ne : (2 ^ 6 * 3 ^ 4 * 7 : AlgebraicClosure F) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h2_ne) (pow_ne_zero 4 h3_ne)) h7_ne
            exact hU0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hU8).resolve_left hcoeff_ne))
      have hu0 : u = 0 := φ.injective (by simpa [U] using hUVW.1)
      have hv0 : v = 0 := φ.injective (by simpa [Vv] using hUVW.2.1)
      have hw0 : w = 0 := φ.injective (by simpa [Ww] using hUVW.2.2)
      have hh_pure : h = X ^ d := by
        rw [hh_form, hu0, hv0, hw0]
        simp [hd_def]
      change h.coeff (d - j) ≠ 0 at hj_nz
      rw [hh_pure, coeff_X_pow] at hj_nz
      simp [show d - j ≠ d by omega] at hj_nz
    refine ⟨r, ?_⟩
    rw [hd]
    have hf_rec : f = taylor (-r) g := by simp [g, taylor_taylor]
    rw [hf_rec, hg_eq, taylor_X_pow]
    simp [sub_eq_add_neg]

/-- Unconditional verification of the Casas-Alvero Conjecture across every degree `1 ≤ d ≤ 11`
over any characteristic-zero field `K` (combining degree `1`, prime powers `2, 3, 4, 5, 7, 8, 9, 11`,
and twice-prime-powers `6 = 2 * 3`, `10 = 2 * 5`). -/
theorem casasAlvero_degrees_1_to_11 {K : Type u} [Field K] [CharZero K]
    {f : K[X]} (hmon : f.Monic) (hd_lo : 1 ≤ f.natDegree) (hd_hi : f.natDegree ≤ 11)
    (hca : IsCasasAlveroPolynomial f) :
    ∃ r : K, f = (X - C r) ^ f.natDegree := by
  have hcases : f.natDegree = 1 ∨ f.natDegree = 2 ∨ f.natDegree = 3 ∨ f.natDegree = 4 ∨
      f.natDegree = 5 ∨ f.natDegree = 6 ∨ f.natDegree = 7 ∨ f.natDegree = 8 ∨
      f.natDegree = 9 ∨ f.natDegree = 10 ∨ f.natDegree = 11 := by omega
  rcases hcases with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exact casasAlvero_degree_1 hmon hd
  · exact casasAlvero_prime_power_degree (p := 2) (e := 1) Nat.prime_two (by decide) hmon (by simpa using hd) hca
  · exact casasAlvero_prime_power_degree (p := 3) (e := 1) Nat.prime_three (by decide) hmon (by simpa using hd) hca
  · exact casasAlvero_prime_power_degree (p := 2) (e := 2) Nat.prime_two (by decide) hmon (by simpa using hd) hca
  · exact casasAlvero_prime_power_degree (p := 5) (e := 1) (by decide) (by decide) hmon (by simpa using hd) hca
  · exact casasAlvero_twice_prime_power_degree (p := 3) (e := 1) Nat.prime_three (by decide) hmon (by simpa using hd) hca
  · exact casasAlvero_prime_power_degree (p := 7) (e := 1) (by decide) (by decide) hmon (by simpa using hd) hca
  · exact casasAlvero_prime_power_degree (p := 2) (e := 3) Nat.prime_two (by decide) hmon (by simpa using hd) hca
  · exact casasAlvero_prime_power_degree (p := 3) (e := 2) Nat.prime_three (by decide) hmon (by simpa using hd) hca
  · exact casasAlvero_twice_prime_power_degree (p := 5) (e := 1) (by decide) (by decide) hmon (by simpa using hd) hca
  · exact casasAlvero_prime_power_degree (p := 11) (e := 1) (by decide) (by decide) hmon (by simpa using hd) hca

/-- **Characteristic-five profile classification (the exact obstruction at the prime `5`)**:
let `F` be a field with `((5 : ℕ) : F) = 0`, let `q = 5 ^ e` (`e ≥ 1`), and let `h ∈ F[X]` be
monic of degree `4q` with `h.coeff 0 = 0` whose formal Hasse-Schmidt resultants against `h`
vanish at every level `1 ≤ k < 4q`. Write `u = h.coeff (3q)`, `v = h.coeff (2q)`,
`w = h.coeff q` (all other non-leading coefficients vanish by
`coeff_sub_eq_zero_of_not_prime_pow_dvd`). Then `(u, v, w)` lies in one of two explicit
one-parameter families: `u = w = 0` (profile `Y ^ 4 + v * Y ^ 2`), or `v = 0` and `w = 3 * u ^ 3`
(profile `Y ^ 4 + u * Y ^ 3 + 3 * u ^ 3 * Y = Y * (Y - u) ^ 2 * (Y - 2 * u)` in characteristic
five). This is the precise point at which the Draisma--de Jong argument for
`casasAlvero_quadruple_prime_power_degree` (which assumes `p ∉ {3, 5, 7}`) breaks at `p = 5`:
its proof uses `(5 : F) ≠ 0` in exactly the two branches corresponding to these families.
Both families consist of genuine characteristic-five Casas-Alvero polynomials
(`isCasasAlvero_charFive_familyA`, `isCasasAlvero_charFive_familyB` below), so the bare
resultant-vanishing conditions at `5` do not by themselves exclude these profiles; compare
Chellali (arXiv:1211.2059), who analyze the quartic cases with a double root moved
to zero, including this characteristic-five family. Via
`exists_valuationReduction_of_nontrivial_casasAlvero`, any putative counterexample in degree
`20` admits a retained valuation reduction of one of these two profile types
(`casasAlvero_four_fivePow_profile_reduction`). -/
theorem casasAlvero_charFive_profile_classification {F : Type*} [Field F]
    (hpF : ((5 : ℕ) : F) = 0) {e : ℕ} (he : 1 ≤ e) {h : F[X]}
    (hh_mon : h.Monic) (hh_deg : h.natDegree = 4 * 5 ^ e) (hh_c0 : h.coeff 0 = 0)
    (hh_res : ∀ k : ℕ, 1 ≤ k → k < 4 * 5 ^ e →
      h.resultant (hasseDeriv k h) (4 * 5 ^ e) (4 * 5 ^ e - k) = 0) :
    (h.coeff (3 * 5 ^ e) = 0 ∧ h.coeff (5 ^ e) = 0) ∨
      (h.coeff (2 * 5 ^ e) = 0 ∧ h.coeff (5 ^ e) = 3 * h.coeff (3 * 5 ^ e) ^ 3) := by
  have hp : Nat.Prime 5 := by decide
  set q := 5 ^ e with hq_def
  have hq_ge : 2 ≤ q := by
    rw [hq_def]
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 5 ^ 1 := Nat.pow_le_pow_left (by decide) 1
      _ ≤ 5 ^ e := Nat.pow_le_pow_right (by decide) he
  set d := 4 * q with hd_def
  have hkill := coeff_sub_eq_zero_of_not_prime_pow_dvd (F := F) (p := 5) (m := 4) (e := e)
    hp hpF (by decide) he hh_mon hh_deg hh_res
  have hsum := poly_eq_sum_prime_pow_multiples (q := q) (by omega) 4 hh_mon hh_deg
    hh_c0 (by simpa [← hq_def] using hkill)
  set u : F := h.coeff (3 * q)
  set v : F := h.coeff (2 * q)
  set w : F := h.coeff q
  have hcd : h.coeff (4 * q) = 1 := by
    rw [← hd_def, ← hh_deg]
    exact hh_mon.coeff_natDegree
  have hh_form :
      h = X ^ (4 * q) + C u * X ^ (3 * q) + C v * X ^ (2 * q) + C w * X ^ q := by
    have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hsum
    change h = C (h.coeff (1 * q)) * X ^ (1 * q) +
      (C (h.coeff (2 * q)) * X ^ (2 * q) +
        (C (h.coeff (3 * q)) * X ^ (3 * q) + C (h.coeff (4 * q)) * X ^ (4 * q))) at hsum
    rw [one_mul, hcd, C_1, one_mul] at hsum
    rw [hsum]; ring
  let φ : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  have hpFbar : ((5 : ℕ) : AlgebraicClosure F) = 0 := by
    have h := congrArg φ hpF
    rwa [map_natCast, map_zero] at h
  have h2_F : (2 : F) ≠ 0 := by
    simpa using prime_cast_ne_zero_of_ne hp Nat.prime_two (by decide) hpF
  have h3_F : (3 : F) ≠ 0 := by
    simpa using prime_cast_ne_zero_of_ne hp Nat.prime_three (by decide) hpF
  have h4_F : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2_F h2_F
  have h6_F : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2_F h3_F
  have h2_ne : (2 : AlgebraicClosure F) ≠ 0 := by
    simpa using prime_cast_ne_zero_of_ne hp Nat.prime_two (by decide) hpFbar
  have h3_ne : (3 : AlgebraicClosure F) ≠ 0 := by
    simpa using prime_cast_ne_zero_of_ne hp Nat.prime_three (by decide) hpFbar
  have h7_ne : (7 : AlgebraicClosure F) ≠ 0 := by
    simpa using prime_cast_ne_zero_of_ne hp (by decide : Nat.Prime 7) (by decide) hpFbar
  have hch_4_3 : (((4 * q).choose (3 * q) : ℕ) : F) = 4 := by
    have hmod := choose_mul_pow_modEq hp 4 3 e
    rw [← hq_def, show Nat.choose 4 3 = 4 by decide] at hmod
    exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
  have hch_4_2 : (((4 * q).choose (2 * q) : ℕ) : F) = 6 := by
    have hmod := choose_mul_pow_modEq hp 4 2 e
    rw [← hq_def, show Nat.choose 4 2 = 6 by decide] at hmod
    exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
  have hch_4_1 : (((4 * q).choose q : ℕ) : F) = 4 := by
    have hmod := choose_mul_pow_modEq hp 4 1 e
    simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
    exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
  have hch_3_2 : (((3 * q).choose (2 * q) : ℕ) : F) = 3 := by
    have hmod := choose_mul_pow_modEq hp 3 2 e
    rw [← hq_def, show Nat.choose 3 2 = 3 by decide] at hmod
    exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
  have hch_3_1 : (((3 * q).choose q : ℕ) : F) = 3 := by
    have hmod := choose_mul_pow_modEq hp 3 1 e
    simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
    exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
  have hch_2_1 : (((2 * q).choose q : ℕ) : F) = 2 := by
    have hmod := choose_mul_pow_modEq hp 2 1 e
    simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
    exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
  have hH3q : hasseDeriv (3 * q) h = C (4 : F) * X ^ q + C u := by
    rw [hh_form, map_add, map_add, map_add,
      ← smul_eq_C_mul u, ← smul_eq_C_mul v, ← smul_eq_C_mul w,
      LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
      hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
      show 4 * q - 3 * q = q by omega, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, C_1, mul_one,
      Nat.choose_eq_zero_of_lt (by omega : 2 * q < 3 * q),
      Nat.choose_eq_zero_of_lt (by omega : q < 3 * q), hch_4_3]
    simp
  have hH2q : hasseDeriv (2 * q) h = C (6 : F) * X ^ (2 * q) + C (3 * u) * X ^ q + C v := by
    rw [hh_form, map_add, map_add, map_add,
      ← smul_eq_C_mul u, ← smul_eq_C_mul v, ← smul_eq_C_mul w,
      LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
      hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
      show 4 * q - 2 * q = 2 * q by omega, show 3 * q - 2 * q = q by omega,
      Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, C_1, mul_one,
      Nat.choose_eq_zero_of_lt (by omega : q < 2 * q), hch_4_2, hch_3_2]
    simp only [Nat.cast_zero, C_0, zero_mul, mul_zero, add_zero, C_mul]
    ring
  have hHq : hasseDeriv q h =
      C (4 : F) * X ^ (3 * q) + C (3 * u) * X ^ (2 * q) + C (2 * v) * X ^ q + C w := by
    rw [hh_form, map_add, map_add, map_add,
      ← smul_eq_C_mul u, ← smul_eq_C_mul v, ← smul_eq_C_mul w,
      LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
      hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
      show 4 * q - q = 3 * q by omega, show 3 * q - q = 2 * q by omega,
      show 2 * q - q = q by omega, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, C_1, mul_one, hch_4_1, hch_3_1, hch_2_1]
    simp only [C_mul]
    ring
  obtain ⟨α3, hα3_h, hα3_H⟩ := exists_algClosure_common_root_of_formal_resultant_zero
    d q (by omega) hh_deg
    ((natDegree_hasseDeriv_le h (3 * q)).trans
      (by change h.natDegree - 3 * q ≤ q; rw [hh_deg]; omega))
    (by rw [hH3q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
        simpa [show q ≠ 0 by omega] using h4_F)
    (by have hr := hh_res (3 * q) (by omega) (by omega)
        rwa [show d - 3 * q = q by omega] at hr)
  obtain ⟨α2, hα2_h, hα2_H⟩ := exists_algClosure_common_root_of_formal_resultant_zero
    d (2 * q) (by omega) hh_deg
    ((natDegree_hasseDeriv_le h (2 * q)).trans
      (by change h.natDegree - 2 * q ≤ 2 * q; rw [hh_deg]; omega))
    (by rw [hH2q, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_C]
        simpa [show 2 * q ≠ 0 by omega, show 2 * q ≠ q by omega] using h6_F)
    (by have hr := hh_res (2 * q) (by omega) (by omega)
        rwa [show d - 2 * q = 2 * q by omega] at hr)
  obtain ⟨α1, hα1_h, hα1_H⟩ := exists_algClosure_common_root_of_formal_resultant_zero
    d (3 * q) (by omega) hh_deg
    ((natDegree_hasseDeriv_le h q).trans
      (by change h.natDegree - q ≤ 3 * q; rw [hh_deg]; omega))
    (by rw [hHq, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
          coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_C]
        simpa [show 3 * q ≠ 0 by omega, show 3 * q ≠ 2 * q by omega,
          show 3 * q ≠ q by omega] using h4_F)
    (by have hr := hh_res q (by omega) (by omega)
        rwa [show d - q = 3 * q by omega] at hr)
  set y3 := α3 ^ q
  set y2 := α2 ^ q
  set y1 := α1 ^ q
  set U := φ u
  set Vv := φ v
  set Ww := φ w
  have eval_h : ∀ α : AlgebraicClosure F, (h.map φ).eval α = 0 →
      (α ^ q) * ((α ^ q) ^ 3 + U * (α ^ q) ^ 2 + Vv * (α ^ q) + Ww) = 0 := by
    intro α hα
    have hev : (h.map φ).eval α =
        α ^ (4 * q) + U * α ^ (3 * q) + Vv * α ^ (2 * q) + Ww * α ^ q := by
      rw [hh_form]; simp [U, Vv, Ww]
    rw [hα] at hev
    have hp4 : α ^ (4 * q) = (α ^ q) ^ 4 := by rw [← pow_mul, mul_comm]
    have hp3' : α ^ (3 * q) = (α ^ q) ^ 3 := by rw [← pow_mul, mul_comm]
    have hp2' : α ^ (2 * q) = (α ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hp4, hp3', hp2'] at hev
    linear_combination -hev
  have hg3 : y3 * (y3 ^ 3 + U * y3 ^ 2 + Vv * y3 + Ww) = 0 := eval_h α3 hα3_h
  have hg2 : y2 * (y2 ^ 3 + U * y2 ^ 2 + Vv * y2 + Ww) = 0 := eval_h α2 hα2_h
  have hg1 : y1 * (y1 ^ 3 + U * y1 ^ 2 + Vv * y1 + Ww) = 0 := eval_h α1 hα1_h
  have hh3 : 4 * y3 + U = 0 := by
    have hev : ((hasseDeriv (3 * q) h).map φ).eval α3 = 4 * y3 + U := by
      rw [hH3q]; simp [y3, U, map_ofNat]
    rw [hα3_H] at hev; exact hev.symm
  have hh2 : 6 * y2 ^ 2 + 3 * U * y2 + Vv = 0 := by
    have hev : ((hasseDeriv (2 * q) h).map φ).eval α2 = 6 * α2 ^ (2 * q) + 3 * U * y2 + Vv := by
      rw [hH2q]; simp [y2, U, Vv, map_ofNat]
    rw [hα2_H] at hev
    have hp2' : α2 ^ (2 * q) = y2 ^ 2 := by dsimp [y2]; rw [← pow_mul, mul_comm]
    rw [hp2'] at hev; exact hev.symm
  have hh1 : 4 * y1 ^ 3 + 3 * U * y1 ^ 2 + 2 * Vv * y1 + Ww = 0 := by
    have hev : ((hasseDeriv q h).map φ).eval α1 =
        4 * α1 ^ (3 * q) + 3 * U * α1 ^ (2 * q) + 2 * Vv * y1 + Ww := by
      rw [hHq]; simp [y1, U, Vv, Ww, map_ofNat]
    rw [hα1_H] at hev
    have hp3' : α1 ^ (3 * q) = y1 ^ 3 := by dsimp [y1]; rw [← pow_mul, mul_comm]
    have hp2' : α1 ^ (2 * q) = y1 ^ 2 := by dsimp [y1]; rw [← pow_mul, mul_comm]
    rw [hp3', hp2'] at hev; exact hev.symm
  have hrel3 : U * (3 * U ^ 3 - 16 * U * Vv + 64 * Ww) = 0 := by
    rcases mul_eq_zero.mp hg3 with hy3 | hcub3
    · have hU0 : U = 0 := by rw [hy3] at hh3; simpa using hh3
      simp [hU0]
    · linear_combination U * (64 * hcub3 -
        (16 * y3 ^ 2 + 12 * U * y3 + 16 * Vv - 3 * U ^ 2) * hh3)
  have hrel2 : Vv * (27 * U ^ 3 * Ww - 6 * U ^ 2 * Vv ^ 2 - 126 * U * Vv * Ww +
      25 * Vv ^ 3 + 216 * Ww ^ 2) = 0 := by
    rcases mul_eq_zero.mp hg2 with hy2 | hcub2
    · have hV0 : Vv = 0 := by rw [hy2] at hh2; simpa using hh2
      simp [hV0]
    · have hr2 : (-3 * U ^ 2 + 10 * Vv) * y2 + (-U * Vv + 12 * Ww) = 0 := by
        linear_combination 12 * hcub2 - (2 * y2 + U) * hh2
      have h4eq2 : 4 * (27 * U ^ 3 * Ww - 6 * U ^ 2 * Vv ^ 2 - 126 * U * Vv * Ww +
          25 * Vv ^ 3 + 216 * Ww ^ 2) = 0 := by
        linear_combination (-3 * U ^ 2 + 10 * Vv) ^ 2 * hh2 -
          (6 * (-3 * U ^ 2 + 10 * Vv) * y2 + 3 * U * (-3 * U ^ 2 + 10 * Vv) -
            6 * (-U * Vv + 12 * Ww)) * hr2
      have h4_alg : (4 : AlgebraicClosure F) ≠ 0 := by
        have : (4 : AlgebraicClosure F) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2_ne h2_ne
      have heq2 := (mul_eq_zero.mp h4eq2).resolve_left h4_alg
      simp [heq2]
  have hrel1 : Ww * (4 * U ^ 3 * Ww - U ^ 2 * Vv ^ 2 - 18 * U * Vv * Ww +
      4 * Vv ^ 3 + 27 * Ww ^ 2) = 0 := by
    rcases mul_eq_zero.mp hg1 with hy1 | hcub1
    · have hW0 : Ww = 0 := by rw [hy1] at hh1; simpa using hh1
      simp [hW0]
    · have hq1 : U * y1 ^ 2 + 2 * Vv * y1 + 3 * Ww = 0 := by
        linear_combination 4 * hcub1 - hh1
      by_cases hU0 : U = 0
      · rw [hU0] at hcub1 hq1 ⊢
        linear_combination -8 * Vv ^ 3 * hcub1 +
          (4 * Vv ^ 2 * y1 ^ 2 - 6 * Vv * Ww * y1 + 9 * Ww ^ 2 + 4 * Vv ^ 3) * hq1
      · have hr1 : (-U ^ 2 * Vv - 3 * U * Ww + 4 * Vv ^ 2) * y1 +
            (-2 * U ^ 2 * Ww + 6 * Vv * Ww) = 0 := by
          linear_combination U ^ 2 * hcub1 - (U * y1 + U ^ 2 - 2 * Vv) * hq1
        have hid1 : U ^ 2 * (Ww * (4 * U ^ 3 * Ww - U ^ 2 * Vv ^ 2 - 18 * U * Vv * Ww +
            4 * Vv ^ 3 + 27 * Ww ^ 2)) = 0 := by
          linear_combination (-U ^ 2 * Vv - 3 * U * Ww + 4 * Vv ^ 2) ^ 2 * hq1 -
            (U * (-U ^ 2 * Vv - 3 * U * Ww + 4 * Vv ^ 2) * y1 +
              2 * Vv * (-U ^ 2 * Vv - 3 * U * Ww + 4 * Vv ^ 2) -
              U * (-2 * U ^ 2 * Ww + 6 * Vv * Ww)) * hr1
        exact (mul_eq_zero.mp hid1).resolve_left (pow_ne_zero 2 hU0)
  have h5_alg : (5 : AlgebraicClosure F) = 0 := by exact_mod_cast hpFbar
  have hUVW : (U = 0 ∧ Ww = 0) ∨ (Vv = 0 ∧ Ww = 3 * U ^ 3) := by
    by_cases hU0 : U = 0
    · left
      refine ⟨hU0, ?_⟩
      rw [hU0] at hrel2 hrel1
      have hVW : Vv * Ww ^ 2 = 0 := by
        have h216 : (2 ^ 3 * 3 ^ 3 : AlgebraicClosure F) * (Vv * Ww ^ 2) = 0 := by
          linear_combination hrel2 - (5 * Vv ^ 4) * h5_alg
        exact (mul_eq_zero.mp h216).resolve_left
          (mul_ne_zero (pow_ne_zero 3 h2_ne) (pow_ne_zero 3 h3_ne))
      rcases mul_eq_zero.mp hVW with hV0 | hW2
      · rw [hV0] at hrel1
        have h27 : (3 ^ 3 : AlgebraicClosure F) * Ww ^ 3 = 0 := by
          linear_combination hrel1
        exact eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp h27).resolve_left (pow_ne_zero 3 h3_ne))
      · exact eq_zero_of_pow_eq_zero hW2
    ·
      have hw_lin : 64 * Ww = 16 * U * Vv - 3 * U ^ 3 := by
        have h3_0 := (mul_eq_zero.mp hrel3).resolve_left hU0
        linear_combination h3_0
      have h1_scaled : (64 * Ww) * (256 * U ^ 3 * (64 * Ww) - 4096 * U ^ 2 * Vv ^ 2 -
          1152 * U * Vv * (64 * Ww) + 16384 * Vv ^ 3 + 27 * (64 * Ww) ^ 2) = 0 := by
        linear_combination 64 ^ 3 * hrel1
      rw [hw_lin] at h1_scaled
      have hfac1 : U * (3 * U ^ 2 - 16 * Vv) * (5 * U ^ 2 - 16 * Vv) ^ 2 *
          (21 * U ^ 2 - 64 * Vv) = 0 := by
        linear_combination h1_scaled
      have h2_scaled : -13271040 * U ^ 6 * (64 * Vv) + 1990656 * U ^ 4 * (64 * Vv) ^ 2 -
          98304 * U ^ 2 * (64 * Vv) ^ 3 + 1600 * (64 * Vv) ^ 4 = 0 := by
        have h2_mid : Vv * (1728 * U ^ 3 * (64 * Ww) - 24576 * U ^ 2 * Vv ^ 2 -
            8064 * U * Vv * (64 * Ww) + 102400 * Vv ^ 3 + 216 * (64 * Ww) ^ 2) = 0 := by
          linear_combination 64 ^ 2 * hrel2
        rw [hw_lin] at h2_mid
        linear_combination 64 ^ 3 * h2_mid
      have h_3_cases : 3 * U ^ 2 - 16 * Vv = 0 ∨ 5 * U ^ 2 - 16 * Vv = 0 ∨
          21 * U ^ 2 - 64 * Vv = 0 := by
        rcases mul_eq_zero.mp hfac1 with h123 | h4
        · rcases mul_eq_zero.mp h123 with h12 | h3_sq
          · rcases mul_eq_zero.mp h12 with hU_bad | h_first
            · exact False.elim (hU0 hU_bad)
            · exact Or.inl h_first
          · exact Or.inr (Or.inl (eq_zero_of_pow_eq_zero h3_sq))
        · exact Or.inr (Or.inr h4)
      rcases h_3_cases with hc12 | hc20 | hc21
      · have hV64 : 64 * Vv = 12 * U ^ 2 := by linear_combination -4 * hc12
        rw [hV64] at h2_scaled
        have hU8 : (2 ^ 14 * 3 ^ 4 * 7 : AlgebraicClosure F) * U ^ 8 = 0 := by
          linear_combination -h2_scaled
        have hcoeff_ne : (2 ^ 14 * 3 ^ 4 * 7 : AlgebraicClosure F) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 14 h2_ne) (pow_ne_zero 4 h3_ne)) h7_ne
        exact absurd (eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp hU8).resolve_left hcoeff_ne)) hU0
      · right
        have hV0 : Vv = 0 := by
          have h16 : (2 ^ 4 : AlgebraicClosure F) * Vv = 0 := by
            linear_combination -hc20 + U ^ 2 * h5_alg
          exact (mul_eq_zero.mp h16).resolve_left (pow_ne_zero 4 h2_ne)
        refine ⟨hV0, ?_⟩
        rw [hV0] at hw_lin
        have h64 : (2 ^ 6 : AlgebraicClosure F) * (Ww - 3 * U ^ 3) = 0 := by
          linear_combination hw_lin - (39 * U ^ 3) * h5_alg
        have hsub : Ww - 3 * U ^ 3 = 0 :=
          (mul_eq_zero.mp h64).resolve_left (pow_ne_zero 6 h2_ne)
        exact sub_eq_zero.mp hsub
      · have hV64 : 64 * Vv = 21 * U ^ 2 := by linear_combination -hc21
        rw [hV64] at h2_scaled
        have hU8 : (2 ^ 6 * 3 ^ 4 * 7 : AlgebraicClosure F) * U ^ 8 = 0 := by
          linear_combination -h2_scaled
        have hcoeff_ne : (2 ^ 6 * 3 ^ 4 * 7 : AlgebraicClosure F) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h2_ne) (pow_ne_zero 4 h3_ne)) h7_ne
        exact absurd (eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp hU8).resolve_left hcoeff_ne)) hU0
  rcases hUVW with ⟨hU0, hW0⟩ | ⟨hV0, hW3⟩
  · left
    exact ⟨φ.injective (by simpa [U] using hU0), φ.injective (by simpa [Ww] using hW0)⟩
  · right
    refine ⟨φ.injective (by simpa [Vv] using hV0), ?_⟩
    have hmap : φ w = φ (3 * u ^ 3) := by
      have e1 : φ (3 * u ^ 3) = φ 3 * (φ u) ^ 3 := by rw [map_mul, map_pow]
      have e2 : φ (3 : F) = (3 : AlgebraicClosure F) := by
        rw [show (3 : F) = ((3 : ℕ) : F) by norm_num, map_natCast]; norm_num
      rw [e1, e2]; exact hW3
    exact φ.injective hmap

/-- If `g` divides both `a` and `b` and `g` is not a unit, then `a` and `b` are not coprime. -/
private theorem not_isCoprime_of_dvd_dvd {F : Type*} [Field F] {a b g : F[X]}
    (hg : ¬ IsUnit g) (ha : g ∣ a) (hb : g ∣ b) : ¬ IsCoprime a b := by
  rintro ⟨s, t, hst⟩
  apply hg
  apply isUnit_of_dvd_one
  rw [← hst]
  exact dvd_add (dvd_mul_of_dvd_right ha s) (dvd_mul_of_dvd_right hb t)

/-- A polynomial of positive `natDegree` over a field is not a unit. -/
private theorem not_isUnit_of_natDegree_pos {F : Type*} [Field F] {p : F[X]}
    (hpos : 0 < p.natDegree) : ¬ IsUnit p := by
  intro hu
  rw [natDegree_eq_zero_of_isUnit hu] at hpos
  exact lt_irrefl 0 hpos

/-- **Sharpness of the characteristic-five profile classification, family A**:
for every field `F` with `((5 : ℕ) : F) = 0`, every `e ≥ 1` and every `v : F`, the polynomial
`X ^ (4 * 5 ^ e) + v * X ^ (2 * 5 ^ e)` is a Casas-Alvero polynomial. At level `k = 2 * 5 ^ e`
it shares the factor `X ^ (2 * 5 ^ e) + v` with its Hasse derivative (using
`((4 * 5 ^ e).choose (2 * 5 ^ e) : F) = 6 = 1`); at every other level it shares the factor `X`.
Hence the first family in `casasAlvero_charFive_profile_classification` really occurs, and no
argument using only the residue-field profile at `5` can exclude it. -/
theorem isCasasAlvero_charFive_familyA {F : Type*} [Field F]
    (hpF : ((5 : ℕ) : F) = 0) {e : ℕ} (he : 1 ≤ e) (v : F) :
    IsCasasAlveroPolynomial (X ^ (4 * 5 ^ e) + C v * X ^ (2 * 5 ^ e)) := by
  have hp : Nat.Prime 5 := by decide
  set q := 5 ^ e with hq_def
  have hq_ge : 2 ≤ q := by
    rw [hq_def]
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 5 ^ 1 := Nat.pow_le_pow_left (by decide) 1
      _ ≤ 5 ^ e := Nat.pow_le_pow_right (by decide) he
  have hdeg : (X ^ (4 * q) + C v * X ^ (2 * q) : F[X]).natDegree = 4 * q := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · calc (X ^ (4 * q) + C v * X ^ (2 * q) : F[X]).natDegree
          ≤ max (X ^ (4 * q) : F[X]).natDegree (C v * X ^ (2 * q)).natDegree :=
            natDegree_add_le _ _
        _ ≤ 4 * q := by
            rw [natDegree_pow, natDegree_X, mul_one]
            exact max_le le_rfl (le_trans (natDegree_C_mul_X_pow_le v (2 * q)) (by omega))
    · rw [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow]
      simp [show (4 * q) ≠ 2 * q by omega]
  intro k hk1 hkd
  rw [hdeg] at hkd
  by_cases hk2 : k = 2 * q
  · subst hk2
    have hch : (((4 * q).choose (2 * q) : ℕ) : F) = 1 := by
      have hmod := choose_mul_pow_modEq hp 4 2 e
      rw [← hq_def, show Nat.choose 4 2 = 6 by decide] at hmod
      have h6 := natCast_eq_of_modEq_of_prime_cast_zero hpF hmod
      rw [h6]
      have h61 : ((6 : ℕ) : F) = ((5 : ℕ) : F) + ((1 : ℕ) : F) := by norm_num
      rw [h61, hpF]; simp
    have hderiv : hasseDeriv (2 * q) (X ^ (4 * q) + C v * X ^ (2 * q) : F[X]) =
        X ^ (2 * q) + C v := by
      rw [map_add, hasseDeriv_X_pow, ← smul_eq_C_mul v, LinearMap.map_smul, hasseDeriv_X_pow,
        smul_eq_C_mul, show 4 * q - 2 * q = 2 * q by omega, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, C_1, mul_one, hch, C_1, one_mul]
    have hpow : (X : F[X]) ^ (4 * q) = X ^ (2 * q) * X ^ (2 * q) := by
      conv_lhs => rw [show 4 * q = 2 * q + 2 * q by omega]
      rw [pow_add]
    refine not_isCoprime_of_dvd_dvd (g := X ^ (2 * q) + C v) ?_ ?_ ?_
    · apply not_isUnit_of_natDegree_pos
      rw [natDegree_X_pow_add_C]; omega
    · exact ⟨X ^ (2 * q), by rw [hpow]; ring⟩
    · rw [hderiv]
  · refine not_isCoprime_of_dvd_dvd (g := X) ?_ ?_ ?_
    · apply not_isUnit_of_natDegree_pos
      rw [natDegree_X]; exact one_pos
    · rw [X_dvd_iff, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow]
      simp [show (0 : ℕ) ≠ 4 * q by omega, show (0 : ℕ) ≠ 2 * q by omega]
    · rw [X_dvd_iff, hasseDeriv_coeff]
      have hck : (X ^ (4 * q) + C v * X ^ (2 * q) : F[X]).coeff k = 0 := by
        rw [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow]
        simp [hk2, show k ≠ 4 * q by omega]
      simp [hck]

/-- **Sharpness of the characteristic-five profile classification, family B**:
for every field `F` with `((5 : ℕ) : F) = 0`, every `e ≥ 1` and every `u : F`, the polynomial
`X ^ (4 * 5 ^ e) + u * X ^ (3 * 5 ^ e) + 3 * u ^ 3 * X ^ (5 ^ e)` is a Casas-Alvero polynomial.
At levels `k = 5 ^ e` and `k = 3 * 5 ^ e` it shares the factor `X ^ (5 ^ e) - u` with its Hasse
derivative (the profile factorisation `Y ^ 4 + u * Y ^ 3 + 3 * u ^ 3 * Y =
(Y - u) * (Y ^ 3 + 2 * u * Y ^ 2 + 2 * u ^ 2 * Y)` in characteristic five); at every other level
it shares the factor `X`. Hence the second family in
`casasAlvero_charFive_profile_classification` really occurs. -/
theorem isCasasAlvero_charFive_familyB {F : Type*} [Field F]
    (hpF : ((5 : ℕ) : F) = 0) {e : ℕ} (he : 1 ≤ e) (u : F) :
    IsCasasAlveroPolynomial
      (X ^ (4 * 5 ^ e) + C u * X ^ (3 * 5 ^ e) + C (3 * u ^ 3) * X ^ (5 ^ e)) := by
  have hp : Nat.Prime 5 := by decide
  have h5F : (5 : F) = 0 := by exact_mod_cast hpF
  set q := 5 ^ e with hq_def
  have hq_ge : 2 ≤ q := by
    rw [hq_def]
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 5 ^ 1 := Nat.pow_le_pow_left (by decide) 1
      _ ≤ 5 ^ e := Nat.pow_le_pow_right (by decide) he
  have hY2 : (X : F[X]) ^ (2 * q) = (X ^ q) ^ 2 := by
    conv_lhs => rw [show 2 * q = q * 2 by omega]
    rw [pow_mul]
  have hY3 : (X : F[X]) ^ (3 * q) = (X ^ q) ^ 3 := by
    conv_lhs => rw [show 3 * q = q * 3 by omega]
    rw [pow_mul]
  have hY4 : (X : F[X]) ^ (4 * q) = (X ^ q) ^ 4 := by
    conv_lhs => rw [show 4 * q = q * 4 by omega]
    rw [pow_mul]
  have hdeg : (X ^ (4 * q) + C u * X ^ (3 * q) + C (3 * u ^ 3) * X ^ q : F[X]).natDegree =
      4 * q := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · calc (X ^ (4 * q) + C u * X ^ (3 * q) + C (3 * u ^ 3) * X ^ q : F[X]).natDegree
          ≤ max (X ^ (4 * q) + C u * X ^ (3 * q) : F[X]).natDegree
              (C (3 * u ^ 3) * X ^ q).natDegree := natDegree_add_le _ _
        _ ≤ 4 * q := by
            refine max_le ?_ (le_trans (natDegree_C_mul_X_pow_le _ _) (by omega))
            refine le_trans (natDegree_add_le _ _) ?_
            rw [natDegree_pow, natDegree_X, mul_one]
            exact max_le le_rfl (le_trans (natDegree_C_mul_X_pow_le _ _) (by omega))
    · rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
      simp [show (4 * q) ≠ 3 * q by omega, show (4 * q) ≠ q by omega]
  have hfacB : (X : F[X]) ^ (4 * q) + C u * X ^ (3 * q) + C (3 * u ^ 3) * X ^ q =
      (X ^ q - C u) * (X ^ (3 * q) + C (2 * u) * X ^ (2 * q) + C (2 * u ^ 2) * X ^ q) := by
    have hu5 : C (5 * u ^ 3) * X ^ q = (0 : F[X]) := by
      have h0 : (5 : F) * u ^ 3 = 0 := by rw [h5F, zero_mul]
      rw [h0, map_zero, zero_mul]
    have key : (X : F[X]) ^ (4 * q) + C u * X ^ (3 * q) + C (3 * u ^ 3) * X ^ q =
        (X ^ q - C u) * (X ^ (3 * q) + C (2 * u) * X ^ (2 * q) + C (2 * u ^ 2) * X ^ q) +
          C (5 * u ^ 3) * X ^ q := by
      rw [hY4, hY3, hY2]
      simp only [C_mul, C_pow, map_ofNat]
      ring
    rw [key, hu5, add_zero]
  have hgdeg : (X ^ q - C u : F[X]).natDegree = q := by
    rw [sub_eq_add_neg, ← map_neg, natDegree_X_pow_add_C]
  have hgunit : ¬ IsUnit (X ^ q - C u : F[X]) :=
    not_isUnit_of_natDegree_pos (by rw [hgdeg]; omega)
  have hg_dvd : (X ^ q - C u : F[X]) ∣
      X ^ (4 * q) + C u * X ^ (3 * q) + C (3 * u ^ 3) * X ^ q :=
    ⟨X ^ (3 * q) + C (2 * u) * X ^ (2 * q) + C (2 * u ^ 2) * X ^ q, hfacB⟩
  have hderiv3 : hasseDeriv (3 * q)
      (X ^ (4 * q) + C u * X ^ (3 * q) + C (3 * u ^ 3) * X ^ q : F[X]) =
      C 4 * X ^ q + C u := by
    have hch43 : (((4 * q).choose (3 * q) : ℕ) : F) = 4 := by
      have hmod := choose_mul_pow_modEq hp 4 3 e
      rw [← hq_def, show Nat.choose 4 3 = 4 by decide] at hmod
      exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
    rw [map_add, map_add, ← smul_eq_C_mul u, ← smul_eq_C_mul (3 * u ^ 3),
      LinearMap.map_smul, LinearMap.map_smul, smul_eq_C_mul, smul_eq_C_mul,
      hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
      show 4 * q - 3 * q = q by omega, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, C_1, mul_one,
      Nat.choose_eq_zero_of_lt (by omega : q < 3 * q), Nat.cast_zero, C_0, zero_mul, mul_zero,
      add_zero, hch43]
  have hfac3 : C (4 : F) * X ^ q + C u = (X ^ q - C u) * C 4 := by
    have hu5 : C u + C (4 : F) * C u = 0 := by
      rw [← C_mul, ← C_add]
      have h0 : u + (4 : F) * u = 0 := by linear_combination u * h5F
      rw [h0, map_zero]
    linear_combination hu5
  have hderiv1 : hasseDeriv q
      (X ^ (4 * q) + C u * X ^ (3 * q) + C (3 * u ^ 3) * X ^ q : F[X]) =
      C 4 * X ^ (3 * q) + C (3 * u) * X ^ (2 * q) + C (3 * u ^ 3) := by
    have hch41 : (((4 * q).choose q : ℕ) : F) = 4 := by
      have hmod := choose_mul_pow_modEq hp 4 1 e
      simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
      exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
    have hch31 : (((3 * q).choose q : ℕ) : F) = 3 := by
      have hmod := choose_mul_pow_modEq hp 3 1 e
      simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
      exact (natCast_eq_of_modEq_of_prime_cast_zero hpF hmod).trans (by norm_num)
    rw [map_add, map_add, ← smul_eq_C_mul u, ← smul_eq_C_mul (3 * u ^ 3),
      LinearMap.map_smul, LinearMap.map_smul, smul_eq_C_mul, smul_eq_C_mul,
      hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
      show 4 * q - q = 3 * q by omega, show 3 * q - q = 2 * q by omega,
      Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, C_1, mul_one,
      hch41, hch31]
    simp only [C_mul]
    ring
  have hfac1 : C (4 : F) * X ^ (3 * q) + C (3 * u) * X ^ (2 * q) + C (3 * u ^ 3) =
      (X ^ q - C u) * (C 4 * X ^ (2 * q) + C (2 * u) * X ^ q + C (2 * u ^ 2)) := by
    have hu5 : C (5 * u) * X ^ (2 * q) + C (5 * u ^ 3) = 0 := by
      have h0a : (5 : F) * u = 0 := by rw [h5F, zero_mul]
      have h0b : (5 : F) * u ^ 3 = 0 := by rw [h5F, zero_mul]
      rw [h0a, h0b, map_zero, zero_mul, add_zero]
    have key : C (4 : F) * X ^ (3 * q) + C (3 * u) * X ^ (2 * q) + C (3 * u ^ 3) =
        (X ^ q - C u) * (C 4 * X ^ (2 * q) + C (2 * u) * X ^ q + C (2 * u ^ 2)) +
          (C (5 * u) * X ^ (2 * q) + C (5 * u ^ 3)) := by
      rw [hY3, hY2]
      simp only [C_mul, C_pow, map_ofNat]
      ring
    rw [key, hu5, add_zero]
  intro k hk1 hkd
  rw [hdeg] at hkd
  by_cases hkq : k = q
  · subst hkq
    refine not_isCoprime_of_dvd_dvd hgunit hg_dvd ?_
    rw [hderiv1]
    exact ⟨C 4 * X ^ (2 * q) + C (2 * u) * X ^ q + C (2 * u ^ 2), hfac1⟩
  · by_cases hk3 : k = 3 * q
    · subst hk3
      refine not_isCoprime_of_dvd_dvd hgunit hg_dvd ?_
      rw [hderiv3]
      exact ⟨C 4, hfac3⟩
    · refine not_isCoprime_of_dvd_dvd (g := X) ?_ ?_ ?_
      · apply not_isUnit_of_natDegree_pos
        rw [natDegree_X]; exact one_pos
      · rw [X_dvd_iff, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow,
          coeff_C_mul, coeff_X_pow]
        simp [show (0 : ℕ) ≠ 4 * q by omega, show (0 : ℕ) ≠ 3 * q by omega,
          show (0 : ℕ) ≠ q by omega]
      · rw [X_dvd_iff, hasseDeriv_coeff]
        have hck : (X ^ (4 * q) + C u * X ^ (3 * q) + C (3 * u ^ 3) * X ^ q : F[X]).coeff k =
            0 := by
          rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_C_mul,
            coeff_X_pow]
          simp [hkq, hk3, show k ≠ 4 * q by omega]
        rw [zero_add, Nat.choose_self, Nat.cast_one, one_mul, hck]

/-- **Reduction in degree `4 * 5 ^ e` with the valuation reduction retained**: every monic
Casas-Alvero polynomial `f` of degree `4 * 5 ^ e` (`e ≥ 1`) over a characteristic-zero field is
either a pure power `(X - r) ^ (4 * 5 ^ e)`, or there are a root `r` of `f`, a valuation
subring `V` of `AlgebraicClosure K` with residue characteristic `5`, a scaling element `γ`,
and an integral model `hV ∈ V[X]` of the affine normalization
`C ((γ ^ (4 * 5 ^ e))⁻¹) * ((taylor r f).map (algebraMap K (AlgebraicClosure K))).comp (C γ * X)`
whose coefficientwise reduction has a nontrivial profile in one of the two branches of
`casasAlvero_charFive_profile_classification`. The two branches are translates of each other
in the profile variable (`charFive_familyB_eq_translate_familyA`), hence a single geometric
family over an algebraic closure (compare Chellali, arXiv:1211.2059, for the quartic
analysis); they are distinct as coefficient conditions over an arbitrary field. The sharpness
examples show the bare resultant-vanishing conditions at `5` do not by themselves exclude
these reductions; excluding lifts of this affine class requires additional (e.g. second-order
valuation) input. -/
theorem casasAlvero_four_fivePow_profile_reduction {K : Type u} [Field K] [CharZero K]
    {e : ℕ} (he : 1 ≤ e) {f : K[X]} (hmon : f.Monic) (hd : f.natDegree = 4 * 5 ^ e)
    (hca : IsCasasAlveroPolynomial f) :
    (∃ r : K, f = (X - C r) ^ f.natDegree) ∨
    (∃ (r : K) (V : ValuationSubring (AlgebraicClosure K)) (γ : AlgebraicClosure K)
       (hV : V[X]),
      f.eval r = 0 ∧ γ ≠ 0 ∧ ((5 : ℕ) : IsLocalRing.ResidueField V) = 0 ∧
      hV.map V.subtype =
        C ((γ ^ (4 * 5 ^ e))⁻¹) *
          ((taylor r f).map (algebraMap K (AlgebraicClosure K))).comp (C γ * X) ∧
      (((hV.map (IsLocalRing.residue V)).coeff (3 * 5 ^ e) = 0 ∧
        (hV.map (IsLocalRing.residue V)).coeff (5 ^ e) = 0 ∧
        (hV.map (IsLocalRing.residue V)).coeff (2 * 5 ^ e) ≠ 0) ∨
       ((hV.map (IsLocalRing.residue V)).coeff (2 * 5 ^ e) = 0 ∧
        (hV.map (IsLocalRing.residue V)).coeff (5 ^ e) =
          3 * (hV.map (IsLocalRing.residue V)).coeff (3 * 5 ^ e) ^ 3 ∧
        (hV.map (IsLocalRing.residue V)).coeff (3 * 5 ^ e) ≠ 0))) := by
  have hp : Nat.Prime 5 := by decide
  set q := 5 ^ e with hq_def
  have hq_ge : 2 ≤ q := by
    rw [hq_def]
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 5 ^ 1 := Nat.pow_le_pow_left (by decide) 1
      _ ≤ 5 ^ e := Nat.pow_le_pow_right (by decide) he
  set d := 4 * q with hd_def
  obtain ⟨r, hr0, hmon_t, hdeg_t, hc0, hca_t⟩ :=
    monic_shift_to_zero_root_of_casasAlvero hmon (by omega) hca
  set g := taylor r f
  have hgd : g.natDegree = d := by omega
  by_cases hg_eq : g = X ^ d
  · left
    refine ⟨r, ?_⟩
    rw [hd]
    have hf_rec : f = taylor (-r) g := by simp [g, taylor_taylor]
    rw [hf_rec, hg_eq, taylor_X_pow]
    simp [sub_eq_add_neg]
  · right
    obtain ⟨V, γ, hV, hγ_ne, hpF, hlink, hh_mon, hh_deg, hh_c0, ⟨j, hj1, hjd, hj_nz⟩,
      hh_res⟩ := exists_valuationReduction_of_nontrivial_casasAlvero hp (by omega) hmon_t hgd
        hc0 hca_t hg_eq
    set hbar : (IsLocalRing.ResidueField V)[X] := hV.map (IsLocalRing.residue V) with hbar_def
    have hh_deg' : hbar.natDegree = 4 * 5 ^ e := by omega
    have hh_res' : ∀ k : ℕ, 1 ≤ k → k < 4 * 5 ^ e →
        hbar.resultant (hasseDeriv k hbar) (4 * 5 ^ e) (4 * 5 ^ e - k) = 0 := by
      intro k hk1 hkd
      have hr := hh_res k hk1 (by omega)
      rwa [hd_def, hq_def] at hr
    have hclass := casasAlvero_charFive_profile_classification hpF he hh_mon hh_deg' hh_c0 hh_res'
    have hkill := coeff_sub_eq_zero_of_not_prime_pow_dvd (F := IsLocalRing.ResidueField V) (p := 5) (m := 4)
      (e := e) hp hpF (by decide) he hh_mon hh_deg hh_res
    have hsum := poly_eq_sum_prime_pow_multiples (q := q) (by omega) 4 hh_mon hh_deg
      hh_c0 (by simpa [← hq_def] using hkill)
    set u : IsLocalRing.ResidueField V := hbar.coeff (3 * q)
    set v : IsLocalRing.ResidueField V := hbar.coeff (2 * q)
    set w : IsLocalRing.ResidueField V := hbar.coeff q
    have hcd : hbar.coeff (4 * q) = 1 := by
      rw [← hd_def, ← hh_deg]
      exact hh_mon.coeff_natDegree
    have hh_form : hbar = X ^ (4 * q) + C u * X ^ (3 * q) +
        C v * X ^ (2 * q) + C w * X ^ q := by
      have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)] at hsum
      change hbar = C (hbar.coeff (1 * q)) * X ^ (1 * q) +
        (C (hbar.coeff (2 * q)) * X ^ (2 * q) +
          (C (hbar.coeff (3 * q)) * X ^ (3 * q) + C (hbar.coeff (4 * q)) * X ^ (4 * q)))
        at hsum
      rw [one_mul, hcd, C_1, one_mul] at hsum
      rw [hsum]; ring
    have hnot : ¬ (u = 0 ∧ v = 0 ∧ w = 0) := by
      rintro ⟨h3, h2, h1⟩
      have hpure : hbar = X ^ (4 * q) := by
        rw [hh_form, h3, h2, h1]; simp
      rw [hpure, coeff_X_pow] at hj_nz
      simp [show d - j ≠ 4 * q by omega] at hj_nz
    refine ⟨r, V, γ, hV, hr0, hγ_ne, hpF, hlink, ?_⟩
    rcases hclass with ⟨h3, h1⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨h3, h1, fun h2 => hnot ⟨h3, h2, h1⟩⟩
    · refine Or.inr ⟨h2, h1, ?_⟩
      intro h3
      apply hnot
      have hu0 : u = 0 := h3
      refine ⟨hu0, h2, ?_⟩
      rw [h1, hu0]; simp

/-- **Characteristic-two profile classification (the exact obstruction at the prime `2` for
`m = 5`)**: let `F` be a field with `((2 : ℕ) : F) = 0`, let `q = 2 ^ e` (`e ≥ 1`), and let
`h ∈ F[X]` be monic of degree `5q` with `h.coeff 0 = 0` whose formal Hasse-Schmidt resultants
against `h` vanish at every level `1 ≤ k < 5q`. Write `a = h.coeff (4q)`, `b = h.coeff (3q)`,
`c = h.coeff (2q)`, `d = h.coeff q`. Then `b = c = 0` and `a * d = 0`: the only quintic
profiles over characteristic two are `Y ^ 5 + a * Y ^ 4` and `Y ^ 5 + d * Y`. This is the
`m = 5` analogue of `casasAlvero_charFive_profile_classification`, at the bad prime `2 ∈ B(5)`
of Draisma--de Jong and Castryck--Laterveer--Ounaïes; both families are genuine
characteristic-two Casas-Alvero polynomials (`isCasasAlvero_charTwo_familyA`,
`isCasasAlvero_charTwo_familyB`). -/
theorem casasAlvero_charTwo_profile_classification {F : Type*} [Field F]
    (hpF : ((2 : ℕ) : F) = 0) {e : ℕ} (he : 1 ≤ e) {h : F[X]}
    (hh_mon : h.Monic) (hh_deg : h.natDegree = 5 * 2 ^ e) (hh_c0 : h.coeff 0 = 0)
    (hh_res : ∀ k : ℕ, 1 ≤ k → k < 5 * 2 ^ e →
      h.resultant (hasseDeriv k h) (5 * 2 ^ e) (5 * 2 ^ e - k) = 0) :
    h.coeff (3 * 2 ^ e) = 0 ∧ h.coeff (2 * 2 ^ e) = 0 ∧
      h.coeff (4 * 2 ^ e) * h.coeff (2 ^ e) = 0 := by
  set q := 2 ^ e with hq_def
  have hq_ge : 2 ≤ q := by
    rw [hq_def]
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  set d := 5 * q with hd_def
  have hkill := coeff_sub_eq_zero_of_not_prime_pow_dvd (F := F) (p := 2) (m := 5) (e := e)
    Nat.prime_two hpF (by decide) he hh_mon hh_deg hh_res
  have hsum := poly_eq_sum_prime_pow_multiples (q := q) (by omega) 5 hh_mon hh_deg
    hh_c0 (by simpa [← hq_def] using hkill)
  set a : F := h.coeff (4 * q)
  set b : F := h.coeff (3 * q)
  set c : F := h.coeff (2 * q)
  set dd : F := h.coeff q
  have hcd : h.coeff (5 * q) = 1 := by
    rw [← hd_def, ← hh_deg]
    exact hh_mon.coeff_natDegree
  have hh_form :
      h = X ^ (5 * q) + C a * X ^ (4 * q) + C b * X ^ (3 * q) + C c * X ^ (2 * q) +
        C dd * X ^ q := by
    have hIcc : (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hsum
    change h = C (h.coeff (1 * q)) * X ^ (1 * q) +
      (C (h.coeff (2 * q)) * X ^ (2 * q) +
        (C (h.coeff (3 * q)) * X ^ (3 * q) +
          (C (h.coeff (4 * q)) * X ^ (4 * q) + C (h.coeff (5 * q)) * X ^ (5 * q)))) at hsum
    rw [one_mul, hcd, C_1, one_mul] at hsum
    rw [hsum]; ring
  have hch_5_3 : (((5 * q).choose (3 * q) : ℕ) : F) = 0 := by
    have hmod := choose_mul_pow_modEq Nat.prime_two 5 3 e
    rw [← hq_def, show Nat.choose 5 3 = 10 by decide] at hmod
    rw [natCast_eq_of_modEq_of_prime_cast_zero hpF hmod]
    have h10 : ((10 : ℕ) : F) = ((2 : ℕ) : F) * ((5 : ℕ) : F) := by norm_num
    rw [h10, hpF, zero_mul]
  have hch_4_3 : (((4 * q).choose (3 * q) : ℕ) : F) = 0 := by
    have hmod := choose_mul_pow_modEq Nat.prime_two 4 3 e
    rw [← hq_def, show Nat.choose 4 3 = 4 by decide] at hmod
    rw [natCast_eq_of_modEq_of_prime_cast_zero hpF hmod]
    have h4 : ((4 : ℕ) : F) = ((2 : ℕ) : F) * ((2 : ℕ) : F) := by norm_num
    rw [h4, hpF, zero_mul]
  have hch_5_2 : (((5 * q).choose (2 * q) : ℕ) : F) = 0 := by
    have hmod := choose_mul_pow_modEq Nat.prime_two 5 2 e
    rw [← hq_def, show Nat.choose 5 2 = 10 by decide] at hmod
    rw [natCast_eq_of_modEq_of_prime_cast_zero hpF hmod]
    have h10 : ((10 : ℕ) : F) = ((2 : ℕ) : F) * ((5 : ℕ) : F) := by norm_num
    rw [h10, hpF, zero_mul]
  have hch_4_2 : (((4 * q).choose (2 * q) : ℕ) : F) = 0 := by
    have hmod := choose_mul_pow_modEq Nat.prime_two 4 2 e
    rw [← hq_def, show Nat.choose 4 2 = 6 by decide] at hmod
    rw [natCast_eq_of_modEq_of_prime_cast_zero hpF hmod]
    have h6 : ((6 : ℕ) : F) = ((2 : ℕ) : F) * ((3 : ℕ) : F) := by norm_num
    rw [h6, hpF, zero_mul]
  have hch_3_2 : (((3 * q).choose (2 * q) : ℕ) : F) = 1 := by
    have hmod := choose_mul_pow_modEq Nat.prime_two 3 2 e
    rw [← hq_def, show Nat.choose 3 2 = 3 by decide] at hmod
    rw [natCast_eq_of_modEq_of_prime_cast_zero hpF hmod]
    have h3 : ((3 : ℕ) : F) = ((2 : ℕ) : F) + 1 := by norm_num
    rw [h3, hpF, zero_add]
  have hch_5_4 : (((5 * q).choose (4 * q) : ℕ) : F) = 1 := by
    have hmod := choose_mul_pow_modEq Nat.prime_two 5 4 e
    rw [← hq_def, show Nat.choose 5 4 = 5 by decide] at hmod
    rw [natCast_eq_of_modEq_of_prime_cast_zero hpF hmod]
    have h5 : ((5 : ℕ) : F) = ((2 : ℕ) : F) * ((2 : ℕ) : F) + 1 := by norm_num
    rw [h5, hpF]; simp
  have hderiv3 : hasseDeriv (3 * q) h = C b := by
    rw [hh_form, map_add, map_add, map_add, map_add,
      ← smul_eq_C_mul a, ← smul_eq_C_mul b, ← smul_eq_C_mul c, ← smul_eq_C_mul dd,
      LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
      hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
      show 5 * q - 3 * q = 2 * q by omega, show 4 * q - 3 * q = q by omega,
      Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, C_1, mul_one,
      Nat.choose_eq_zero_of_lt (by omega : 2 * q < 3 * q),
      Nat.choose_eq_zero_of_lt (by omega : q < 3 * q), hch_5_3, hch_4_3]
    simp
  have hb0 : b = 0 := by
    have hr := hh_res (3 * q) (by omega) (by omega)
    rw [show d - 3 * q = 2 * q by omega, hderiv3, Polynomial.resultant_C_right, hcd, one_pow,
      one_mul] at hr
    exact eq_zero_of_pow_eq_zero hr
  have hderiv2 : hasseDeriv (2 * q) h = C b * X ^ q + C c := by
    rw [hh_form, map_add, map_add, map_add, map_add,
      ← smul_eq_C_mul a, ← smul_eq_C_mul b, ← smul_eq_C_mul c, ← smul_eq_C_mul dd,
      LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
      hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
      show 5 * q - 2 * q = 3 * q by omega, show 4 * q - 2 * q = 2 * q by omega,
      show 3 * q - 2 * q = q by omega,
      Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, C_1, mul_one,
      Nat.choose_eq_zero_of_lt (by omega : q < 2 * q), hch_5_2, hch_4_2, hch_3_2]
    simp
  have hc0z : c = 0 := by
    have hr := hh_res (2 * q) (by omega) (by omega)
    rw [hb0, C_0, zero_mul, zero_add] at hderiv2
    rw [show d - 2 * q = 3 * q by omega, hderiv2, Polynomial.resultant_C_right, hcd, one_pow,
      one_mul] at hr
    exact eq_zero_of_pow_eq_zero hr
  have hderiv4 : hasseDeriv (4 * q) h = X ^ q + C a := by
    rw [hh_form, map_add, map_add, map_add, map_add,
      ← smul_eq_C_mul a, ← smul_eq_C_mul b, ← smul_eq_C_mul c, ← smul_eq_C_mul dd,
      LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
      hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow, hasseDeriv_X_pow,
      show 5 * q - 4 * q = q by omega,
      Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, C_1, mul_one,
      Nat.choose_eq_zero_of_lt (by omega : 3 * q < 4 * q),
      Nat.choose_eq_zero_of_lt (by omega : 2 * q < 4 * q),
      Nat.choose_eq_zero_of_lt (by omega : q < 4 * q), hch_5_4]
    simp
  obtain ⟨α, hα_h, hα_H⟩ := exists_algClosure_common_root_of_formal_resultant_zero
    d q (by omega) hh_deg
    ((natDegree_hasseDeriv_le h (4 * q)).trans (by rw [hh_deg]; omega))
    (by rw [hderiv4]; simp [coeff_add, coeff_X_pow, coeff_C, show q ≠ 0 by omega])
    (by have hr := hh_res (4 * q) (by omega) (by omega)
        rwa [show d - 4 * q = q by omega] at hr)
  let φ : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  have hpFbar : ((2 : ℕ) : AlgebraicClosure F) = 0 := by
    have h := congrArg φ hpF
    rwa [map_natCast, map_zero] at h
  have h2_alg : (2 : AlgebraicClosure F) = 0 := by exact_mod_cast hpFbar
  set A : AlgebraicClosure F := φ a
  set B : AlgebraicClosure F := φ b
  set Cc : AlgebraicClosure F := φ c
  set D : AlgebraicClosure F := φ dd
  set y : AlgebraicClosure F := α ^ q
  have eval_h : ∀ α : AlgebraicClosure F, (h.map φ).eval α = 0 →
      (α ^ q) * ((α ^ q) ^ 4 + A * (α ^ q) ^ 3 + B * (α ^ q) ^ 2 + Cc * (α ^ q) + D) = 0 := by
    intro α hα
    have hev : (h.map φ).eval α =
        α ^ (5 * q) + A * α ^ (4 * q) + B * α ^ (3 * q) + Cc * α ^ (2 * q) + D * α ^ q := by
      rw [hh_form]; simp [A, B, Cc, D]
    rw [hα] at hev
    have hp5 : α ^ (5 * q) = (α ^ q) ^ 5 := by rw [← pow_mul, mul_comm]
    have hp4 : α ^ (4 * q) = (α ^ q) ^ 4 := by rw [← pow_mul, mul_comm]
    have hp3 : α ^ (3 * q) = (α ^ q) ^ 3 := by rw [← pow_mul, mul_comm]
    have hp2 : α ^ (2 * q) = (α ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hp5, hp4, hp3, hp2] at hev
    linear_combination -hev
  have hg : y * (y ^ 4 + A * y ^ 3 + B * y ^ 2 + Cc * y + D) = 0 := eval_h α hα_h
  have hh4 : y + A = 0 := by
    have hev : ((hasseDeriv (4 * q) h).map φ).eval α = y + A := by
      rw [hderiv4]; simp [y, A]
    rw [hα_H] at hev; exact hev.symm
  have hB0 : B = 0 := by simp [B, hb0]
  have hC0 : Cc = 0 := by simp [Cc, hc0z]
  rw [hB0, hC0] at hg
  have hyA : y = A := by
    have hsub : y - A = 0 := by linear_combination hh4 - A * h2_alg
    exact sub_eq_zero.mp hsub
  have hAD : A * D = 0 := by
    rcases mul_eq_zero.mp hg with hy | hf
    · rw [hy] at hh4
      have hA0 : A = 0 := by simpa using hh4
      rw [hA0, zero_mul]
    · rw [hyA] at hf
      have hD0 : D = 0 := by linear_combination hf - (A ^ 4) * h2_alg
      rw [hD0, mul_zero]
  have hadd : a * dd = 0 := by
    apply φ.injective
    rw [map_mul, map_zero]
    exact hAD
  exact ⟨hb0, hc0z, hadd⟩

/-- **Reduction in degree `5 * 2 ^ e` with the valuation reduction retained**: the `m = 5`,
`p = 2` analogue of `casasAlvero_four_fivePow_profile_reduction`. Every monic Casas-Alvero
polynomial of degree `5 * 2 ^ e` in characteristic zero is a pure power or admits a retained
valuation reduction (root `r`, valuation subring `V` of residue characteristic `2`, scaling
`γ`, integral model `hV` of the displayed affine normalization of `taylor r f`) whose
reduction has profile `b = c = 0`, `a * d = 0`, `(a, d) ≠ (0, 0)` in the notation of
`casasAlvero_charTwo_profile_classification`. The two nontrivial families are translates
(`charTwo_familyB_eq_translate_familyA`). -/
theorem casasAlvero_five_twoPow_profile_reduction {K : Type u} [Field K] [CharZero K]
    {e : ℕ} (he : 1 ≤ e) {f : K[X]} (hmon : f.Monic) (hd : f.natDegree = 5 * 2 ^ e)
    (hca : IsCasasAlveroPolynomial f) :
    (∃ r : K, f = (X - C r) ^ f.natDegree) ∨
    (∃ (r : K) (V : ValuationSubring (AlgebraicClosure K)) (γ : AlgebraicClosure K)
       (hV : V[X]),
      f.eval r = 0 ∧ γ ≠ 0 ∧ ((2 : ℕ) : IsLocalRing.ResidueField V) = 0 ∧
      hV.map V.subtype =
        C ((γ ^ (5 * 2 ^ e))⁻¹) *
          ((taylor r f).map (algebraMap K (AlgebraicClosure K))).comp (C γ * X) ∧
      (hV.map (IsLocalRing.residue V)).coeff (3 * 2 ^ e) = 0 ∧
      (hV.map (IsLocalRing.residue V)).coeff (2 * 2 ^ e) = 0 ∧
      (hV.map (IsLocalRing.residue V)).coeff (4 * 2 ^ e) *
          (hV.map (IsLocalRing.residue V)).coeff (2 ^ e) = 0 ∧
      ((hV.map (IsLocalRing.residue V)).coeff (4 * 2 ^ e) ≠ 0 ∨
        (hV.map (IsLocalRing.residue V)).coeff (2 ^ e) ≠ 0)) := by
  set q := 2 ^ e with hq_def
  have hq_ge : 2 ≤ q := by
    rw [hq_def]
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  set d := 5 * q with hd_def
  obtain ⟨r, hr0, hmon_t, hdeg_t, hc0, hca_t⟩ :=
    monic_shift_to_zero_root_of_casasAlvero hmon (by omega) hca
  set g := taylor r f
  have hgd : g.natDegree = d := by omega
  by_cases hg_eq : g = X ^ d
  · left
    refine ⟨r, ?_⟩
    rw [hd]
    have hf_rec : f = taylor (-r) g := by simp [g, taylor_taylor]
    rw [hf_rec, hg_eq, taylor_X_pow]
    simp [sub_eq_add_neg]
  · right
    obtain ⟨V, γ, hV, hγ_ne, hpF, hlink, hh_mon, hh_deg, hh_c0, ⟨j, hj1, hjd, hj_nz⟩,
      hh_res⟩ := exists_valuationReduction_of_nontrivial_casasAlvero Nat.prime_two (by omega)
        hmon_t hgd hc0 hca_t hg_eq
    set hbar : (IsLocalRing.ResidueField V)[X] := hV.map (IsLocalRing.residue V) with hbar_def
    have hh_deg' : hbar.natDegree = 5 * 2 ^ e := by omega
    have hh_res' : ∀ k : ℕ, 1 ≤ k → k < 5 * 2 ^ e →
        hbar.resultant (hasseDeriv k hbar) (5 * 2 ^ e) (5 * 2 ^ e - k) = 0 := by
      intro k hk1 hkd
      have hr := hh_res k hk1 (by omega)
      rwa [hd_def, hq_def] at hr
    have hclass := casasAlvero_charTwo_profile_classification hpF he hh_mon hh_deg' hh_c0 hh_res'
    have hkill := coeff_sub_eq_zero_of_not_prime_pow_dvd (F := IsLocalRing.ResidueField V) (p := 2) (m := 5)
      (e := e) Nat.prime_two hpF (by decide) he hh_mon hh_deg hh_res
    have hsum := poly_eq_sum_prime_pow_multiples (q := q) (by omega) 5 hh_mon hh_deg
      hh_c0 (by simpa [← hq_def] using hkill)
    set a : IsLocalRing.ResidueField V := hbar.coeff (4 * q)
    set b : IsLocalRing.ResidueField V := hbar.coeff (3 * q)
    set c : IsLocalRing.ResidueField V := hbar.coeff (2 * q)
    set dd : IsLocalRing.ResidueField V := hbar.coeff q
    have hcd : hbar.coeff (5 * q) = 1 := by
      rw [← hd_def, ← hh_deg]
      exact hh_mon.coeff_natDegree
    have hh_form : hbar = X ^ (5 * q) + C a * X ^ (4 * q) + C b * X ^ (3 * q) +
        C c * X ^ (2 * q) + C dd * X ^ q := by
      have hIcc : (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hsum
      change hbar = C (hbar.coeff (1 * q)) * X ^ (1 * q) +
        (C (hbar.coeff (2 * q)) * X ^ (2 * q) +
          (C (hbar.coeff (3 * q)) * X ^ (3 * q) +
            (C (hbar.coeff (4 * q)) * X ^ (4 * q) + C (hbar.coeff (5 * q)) * X ^ (5 * q))))
        at hsum
      rw [one_mul, hcd, C_1, one_mul] at hsum
      rw [hsum]; ring
    have hnot : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ dd = 0) := by
      rintro ⟨h4, h3, h2, h1⟩
      have hpure : hbar = X ^ (5 * q) := by
        rw [hh_form, h4, h3, h2, h1]; simp
      rw [hpure, coeff_X_pow] at hj_nz
      simp [show d - j ≠ 5 * q by omega] at hj_nz
    refine ⟨r, V, γ, hV, hr0, hγ_ne, hpF, hlink, hclass.1, hclass.2.1, hclass.2.2, ?_⟩
    by_contra hcon
    push_neg at hcon
    exact hnot ⟨hcon.1, hclass.1, hclass.2.1, hcon.2⟩

/-- **Sharpness of the characteristic-two profile classification, family A (`d = 0`)**:
for every field `F` with `((2 : ℕ) : F) = 0`, every `e ≥ 1` and every `a : F`, the polynomial
`X ^ (5 * 2 ^ e) + a * X ^ (4 * 2 ^ e)` is a Casas-Alvero polynomial. At level `k = 4 * 2 ^ e`
it shares the factor `X ^ (2 ^ e) + a` with its Hasse derivative (using
`((5 * 2 ^ e).choose (4 * 2 ^ e) : F) = 5 = 1`); at every other level it shares the factor `X`. -/
theorem isCasasAlvero_charTwo_familyA {F : Type*} [Field F]
    (hpF : ((2 : ℕ) : F) = 0) {e : ℕ} (he : 1 ≤ e) (a : F) :
    IsCasasAlveroPolynomial (X ^ (5 * 2 ^ e) + C a * X ^ (4 * 2 ^ e)) := by
  set q := 2 ^ e with hq_def
  have hq_ge : 2 ≤ q := by
    rw [hq_def]
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hdeg : (X ^ (5 * q) + C a * X ^ (4 * q) : F[X]).natDegree = 5 * q := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · calc (X ^ (5 * q) + C a * X ^ (4 * q) : F[X]).natDegree
          ≤ max (X ^ (5 * q) : F[X]).natDegree (C a * X ^ (4 * q)).natDegree :=
            natDegree_add_le _ _
        _ ≤ 5 * q := by
            rw [natDegree_pow, natDegree_X, mul_one]
            exact max_le le_rfl (le_trans (natDegree_C_mul_X_pow_le a (4 * q)) (by omega))
    · rw [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow]
      simp [show (5 * q) ≠ 4 * q by omega]
  intro k hk1 hkd
  rw [hdeg] at hkd
  by_cases hk4 : k = 4 * q
  · subst hk4
    have hch : (((5 * q).choose (4 * q) : ℕ) : F) = 1 := by
      have hmod := choose_mul_pow_modEq Nat.prime_two 5 4 e
      rw [← hq_def, show Nat.choose 5 4 = 5 by decide] at hmod
      rw [natCast_eq_of_modEq_of_prime_cast_zero hpF hmod]
      have h5 : ((5 : ℕ) : F) = ((2 : ℕ) : F) * ((2 : ℕ) : F) + 1 := by norm_num
      rw [h5, hpF]; simp
    have hderiv : hasseDeriv (4 * q) (X ^ (5 * q) + C a * X ^ (4 * q) : F[X]) =
        X ^ q + C a := by
      rw [map_add, hasseDeriv_X_pow, ← smul_eq_C_mul a, LinearMap.map_smul, hasseDeriv_X_pow,
        smul_eq_C_mul, show 5 * q - 4 * q = q by omega, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, C_1, mul_one, hch, C_1, one_mul]
    have hpow : (X : F[X]) ^ (5 * q) = X ^ (4 * q) * X ^ q := by
      conv_lhs => rw [show 5 * q = 4 * q + q by omega]
      rw [pow_add]
    refine not_isCoprime_of_dvd_dvd (g := X ^ q + C a) ?_ ?_ ?_
    · apply not_isUnit_of_natDegree_pos
      rw [natDegree_X_pow_add_C]; omega
    · exact ⟨X ^ (4 * q), by rw [hpow]; ring⟩
    · rw [hderiv]
  · refine not_isCoprime_of_dvd_dvd (g := X) ?_ ?_ ?_
    · apply not_isUnit_of_natDegree_pos
      rw [natDegree_X]; exact one_pos
    · rw [X_dvd_iff, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow]
      simp [show (0 : ℕ) ≠ 5 * q by omega, show (0 : ℕ) ≠ 4 * q by omega]
    · rw [X_dvd_iff, hasseDeriv_coeff]
      have hck : (X ^ (5 * q) + C a * X ^ (4 * q) : F[X]).coeff k = 0 := by
        rw [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow]
        simp [hk4, show k ≠ 5 * q by omega]
      rw [zero_add, Nat.choose_self, Nat.cast_one, one_mul, hck]

/-- **Sharpness of the characteristic-two profile classification, family B (`a = 0`)**:
for every field `F` with `((2 : ℕ) : F) = 0`, every `e ≥ 1` and every `d : F`, the polynomial
`X ^ (5 * 2 ^ e) + d * X ^ (2 ^ e)` is a Casas-Alvero polynomial. At level `k = 2 ^ e`
it shares the factor `X ^ (4 * 2 ^ e) + d` with its Hasse derivative; at every other level
it shares the factor `X`. -/
theorem isCasasAlvero_charTwo_familyB {F : Type*} [Field F]
    (hpF : ((2 : ℕ) : F) = 0) {e : ℕ} (he : 1 ≤ e) (d : F) :
    IsCasasAlveroPolynomial (X ^ (5 * 2 ^ e) + C d * X ^ (2 ^ e)) := by
  set q := 2 ^ e with hq_def
  have hq_ge : 2 ≤ q := by
    rw [hq_def]
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hdeg : (X ^ (5 * q) + C d * X ^ q : F[X]).natDegree = 5 * q := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · calc (X ^ (5 * q) + C d * X ^ q : F[X]).natDegree
          ≤ max (X ^ (5 * q) : F[X]).natDegree (C d * X ^ q).natDegree :=
            natDegree_add_le _ _
        _ ≤ 5 * q := by
            rw [natDegree_pow, natDegree_X, mul_one]
            exact max_le le_rfl (le_trans (natDegree_C_mul_X_pow_le d q) (by omega))
    · rw [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow]
      simp [show (5 * q) ≠ q by omega]
  intro k hk1 hkd
  rw [hdeg] at hkd
  by_cases hkq : k = q
  · subst hkq
    have hch : (((5 * q).choose q : ℕ) : F) = 1 := by
      have hmod := choose_mul_pow_modEq Nat.prime_two 5 1 e
      simp only [one_mul, ← hq_def, Nat.choose_one_right] at hmod
      rw [natCast_eq_of_modEq_of_prime_cast_zero hpF hmod]
      have h5 : ((5 : ℕ) : F) = ((2 : ℕ) : F) * ((2 : ℕ) : F) + 1 := by norm_num
      rw [h5, hpF]; simp
    have hderiv : hasseDeriv q (X ^ (5 * q) + C d * X ^ q : F[X]) =
        X ^ (4 * q) + C d := by
      rw [map_add, hasseDeriv_X_pow, ← smul_eq_C_mul d, LinearMap.map_smul, hasseDeriv_X_pow,
        smul_eq_C_mul, show 5 * q - q = 4 * q by omega, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, C_1, mul_one, hch, C_1, one_mul]
    have hpow : (X : F[X]) ^ (5 * q) = X ^ q * X ^ (4 * q) := by
      conv_lhs => rw [show 5 * q = q + 4 * q by omega]
      rw [pow_add]
    refine not_isCoprime_of_dvd_dvd (g := X ^ (4 * q) + C d) ?_ ?_ ?_
    · apply not_isUnit_of_natDegree_pos
      rw [natDegree_X_pow_add_C]; omega
    · exact ⟨X ^ q, by rw [hpow]; ring⟩
    · rw [hderiv]
  · refine not_isCoprime_of_dvd_dvd (g := X) ?_ ?_ ?_
    · apply not_isUnit_of_natDegree_pos
      rw [natDegree_X]; exact one_pos
    · rw [X_dvd_iff, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow]
      simp [show (0 : ℕ) ≠ 5 * q by omega, show (0 : ℕ) ≠ q by omega]
    · rw [X_dvd_iff, hasseDeriv_coeff]
      have hck : (X ^ (5 * q) + C d * X ^ q : F[X]).coeff k = 0 := by
        rw [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow]
        simp [hkq, show k ≠ 5 * q by omega]
      rw [zero_add, Nat.choose_self, Nat.cast_one, one_mul, hck]

/-- The two characteristic-five families are translates of each other in the profile variable:
with `Y = X ^ (5 ^ e)`, family B `(Y^4 + uY^3 + 3u^3 Y)` equals `(Y - u)^4 - u^2 (Y - u)^2`,
i.e. family A with `v = -u^2` translated by `u` (compare Chellali,
arXiv:1211.2059, who list the single example `X^2 (X - 1) (X + 1)` in characteristic five).
The two branches of `casasAlvero_charFive_profile_classification` are thus the same geometric
family seen from two different choices of the distinguished root at `0`; they are nevertheless
distinct as coefficient conditions over an arbitrary field, where the translating root need
not exist. -/
theorem charFive_familyB_eq_translate_familyA {F : Type*} [Field F]
    (hpF : ((5 : ℕ) : F) = 0) {e : ℕ} (u : F) :
    (X ^ (4 * 5 ^ e) + C u * X ^ (3 * 5 ^ e) + C (3 * u ^ 3) * X ^ (5 ^ e) : F[X]) =
      (X ^ (5 ^ e) - C u) ^ 4 - (C u) ^ 2 * (X ^ (5 ^ e) - C u) ^ 2 := by
  have h5F : (5 : F) = 0 := by exact_mod_cast hpF
  have h5X : (5 : F[X]) = 0 := by
    rw [← C_ofNat, h5F, map_zero]
  set q := 5 ^ e with hq_def
  have hY3 : (X : F[X]) ^ (3 * q) = (X ^ q) ^ 3 := by
    conv_lhs => rw [show 3 * q = q * 3 by omega]
    rw [pow_mul]
  have hY4 : (X : F[X]) ^ (4 * q) = (X ^ q) ^ 4 := by
    conv_lhs => rw [show 4 * q = q * 4 by omega]
    rw [pow_mul]
  rw [hY4, hY3]
  simp only [C_mul, C_pow, map_ofNat]
  linear_combination (C u * (X ^ q) ^ 3 - (C u) ^ 2 * (X ^ q) ^ 2 + (C u) ^ 3 * X ^ q) * h5X

/-- The two characteristic-two families are likewise translates: with `Y = X ^ (2 ^ e)`,
`(Y + t)^5 + t (Y + t)^4 = Y^5 + t^4 Y` in characteristic two, so family A translated by its
nonzero root `t` is family B. -/
theorem charTwo_familyB_eq_translate_familyA {F : Type*} [Field F]
    (hpF : ((2 : ℕ) : F) = 0) {e : ℕ} (t : F) :
    (X ^ (5 * 2 ^ e) + C (t ^ 4) * X ^ (2 ^ e) : F[X]) =
      (X ^ (2 ^ e) + C t) ^ 5 + C t * (X ^ (2 ^ e) + C t) ^ 4 := by
  have h2F : (2 : F) = 0 := by exact_mod_cast hpF
  have h2X : (2 : F[X]) = 0 := by
    rw [← C_ofNat, h2F, map_zero]
  set q := 2 ^ e with hq_def
  have hY5 : (X : F[X]) ^ (5 * q) = (X ^ q) ^ 5 := by
    conv_lhs => rw [show 5 * q = q * 5 by omega]
    rw [pow_mul]
  rw [hY5]
  simp only [C_mul, C_pow, map_ofNat]
  linear_combination
    (-(3 * C t * (X ^ q) ^ 4 + 7 * (C t) ^ 2 * (X ^ q) ^ 3 + 8 * (C t) ^ 3 * (X ^ q) ^ 2 +
      4 * (C t) ^ 4 * X ^ q + (C t) ^ 5)) * h2X

end TruthMines.CasasAlveroConjecture
