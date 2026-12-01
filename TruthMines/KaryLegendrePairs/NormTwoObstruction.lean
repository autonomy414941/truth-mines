import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.FieldSimp
import TruthMines.KaryLegendrePairs.CyclotomicBalance

/-!
# Elementary Frobenius Norm-2 Obstruction, Prime-Power Reductions, and Boundary Witnesses

This module formalizes:

- **Odd and twice-odd norm-2 obstruction**: For odd `m > 0` satisfying
  `-1 ∈ ⟨2⟩ ⊆ (ℤ / mℤ)ˣ` (`NegOneInTwoSubgroup m`), any `β ∈ ℤ[ζ_m]` with `2 ∣ β * star β`
  in `ℤ[ζ_m]` satisfies `2 ∣ β` in `ℤ[ζ_m]` (`two_dvd_of_two_dvd_normSq_odd`). Consequently,
  no element of `ℤ[ζ_m]` or `ℤ[ζ_{2m}] = ℤ[ζ_m]` has squared modulus `2`
  (`no_norm_two_of_odd_negOneInTwoSubgroup`, `cycloRing_two_mul_odd_eq`,
  `no_norm_two_of_two_mul_odd_negOneInTwoSubgroup`).
- **Divisible-by-4 classification**: For `k = 2^a * m` with `a ≥ 2`, `m > 0` odd, and
  `NegOneInTwoSubgroup m`, every `β ∈ ℤ[ζ_k]` with `β * star β = 2` has the standard form
  `β = (1 + I) * w` with `w ^ k = 1` (`norm_two_eq_one_add_I_mul_root_of_dvd_four`).
- **Prime-power reductions**: For any `p^e`-ary Legendre pair `(A, B)` of length `ℓ ≥ 2`
  with `p` an odd prime and `e ≥ 1`, `p ∣ ℓ + 1` (`odd_prime_pow_length_congr`) and both sequence
  sums are negatives of `p^e`-th roots of unity (`odd_prime_pow_seqSum_neg_root`). For any
  `2^a`-ary Legendre pair (`a ≥ 1`), odd `ℓ` forces both sequence sums to be `2^a`-th roots of
  unity, while even `ℓ` forces `a ≥ 2` and `{α, β} = {0, (1 + I) * w}` (`two_pow_seqSum_cases`).
- **Nonstandard norm-2 witnesses**: Whenever `7 ∣ k` or `15 ∣ k`, `ℤ[ζ_k]` contains an element
  of squared modulus `2` that is not of the form `(1 + I) * w` for any root of unity `w` of any
  positive order (`exists_nonstandard_norm_two_of_seven_dvd`,
  `exists_nonstandard_norm_two_of_fifteen_dvd`).
-/

set_option autoImplicit false

namespace TruthMines.KaryLegendrePairs

open scoped BigOperators IntermediateField
open Polynomial

/-- Arithmetic condition `-1 ∈ ⟨2⟩ ⊆ (ℤ / mℤ)ˣ` (equivalently `∃ r, (2 : ZMod m) ^ r = -1`).
Note that for `m = 1`, `r = 0` witnesses this because `1 = -1` in `ZMod 1`. -/
def NegOneInTwoSubgroup (m : ℕ) : Prop :=
  ∃ r : ℕ, (2 : ZMod m) ^ r = -1

/-! ## Shared elementary root-of-unity, cyclotomic, and integrality helpers -/

private lemma pow_eq_pow_of_zmod_eq {b : ℕ} {z : ℂ} (hz : z ^ b = 1) {n m : ℕ}
    (h : (n : ZMod b) = (m : ZMod b)) : z ^ n = z ^ m := by
  have hmod : n % b = m % b := (ZMod.natCast_eq_natCast_iff' n m b).mp h
  calc
    z ^ n = z ^ (b * (n / b) + n % b) := by rw [Nat.div_add_mod]
    _ = (z ^ b) ^ (n / b) * z ^ (n % b) := by rw [pow_add, pow_mul]
    _ = z ^ (n % b) := by rw [hz, one_pow, one_mul]
    _ = z ^ (m % b) := by rw [hmod]
    _ = (z ^ b) ^ (m / b) * z ^ (m % b) := by rw [hz, one_pow, one_mul]
    _ = z ^ (b * (m / b) + m % b) := by rw [pow_add, pow_mul]
    _ = z ^ m := by rw [Nat.div_add_mod]

private lemma primRoot_mul_pow_left {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    primRoot (a * b) ^ a = primRoot b := by
  unfold primRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast
  field_simp [ha', hb']

private lemma primRoot_mul_pow_right {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    primRoot (a * b) ^ b = primRoot a := by
  rw [mul_comm]
  exact primRoot_mul_pow_left hb ha

private lemma cycloRing_le_of_dvd {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hdvd : m ∣ k) :
    cycloRing m ≤ cycloRing k := by
  rcases hdvd with ⟨c, rfl⟩
  have hc : 0 < c := Nat.pos_of_mul_pos_left hk
  refine Algebra.adjoin_le ?_
  rintro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rw [← primRoot_mul_pow_right hm hc]
  exact pow_mem (primRoot_mem_cycloRing (m * c)) c

private lemma cycloField_le_of_dvd {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hdvd : m ∣ k) :
    cycloField m ≤ cycloField k := by
  rcases hdvd with ⟨c, rfl⟩
  have hc : 0 < c := Nat.pos_of_mul_pos_left hk
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rw [← primRoot_mul_pow_right hm hc]
  exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) c

private lemma aeval_star_eq_star_aeval (P : Polynomial ℤ) (z : ℂ) :
    Polynomial.aeval (star z) P = star (Polynomial.aeval z P) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, star_add, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, star_mul, star_pow, mul_comm]
    simp

private lemma exists_poly_aeval_of_mem_cycloRing {k : ℕ} {z : ℂ} (hz : z ∈ cycloRing k) :
    ∃ P : Polynomial ℤ, Polynomial.aeval (primRoot k) P = z := by
  rw [cycloRing, Algebra.adjoin_singleton_eq_range_aeval] at hz
  exact hz

private lemma aeval_mem_cycloRing {k : ℕ} (P : Polynomial ℤ) :
    Polynomial.aeval (primRoot k) P ∈ cycloRing k := by
  rw [cycloRing, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨P, rfl⟩

private lemma minpoly_int_primRoot {m : ℕ} (hm : 0 < m) :
    minpoly ℤ (primRoot m) = Polynomial.cyclotomic m ℤ := by
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have hprim : IsPrimitiveRoot (primRoot m) m := primRoot_isPrimitiveRoot hm.ne'
  have hminQ : minpoly ℚ (primRoot m) = Polynomial.cyclotomic m ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm)).symm
  have hfrac : minpoly ℚ (primRoot m) = (minpoly ℤ (primRoot m)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (isIntegral_primRoot hm)
  have hmap : (minpoly ℤ (primRoot m)).map (algebraMap ℤ ℚ) =
      (Polynomial.cyclotomic m ℤ).map (algebraMap ℤ ℚ) := by
    rw [← hfrac, hminQ, Polynomial.map_cyclotomic]
  exact Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hmap

private lemma cyclotomic_dvd_of_aeval_primRoot_eq_zero {m : ℕ} (hm : 0 < m)
    {P : Polynomial ℤ} (hP : Polynomial.aeval (primRoot m) P = 0) :
    Polynomial.cyclotomic m ℤ ∣ P := by
  rw [← minpoly_int_primRoot hm]
  exact minpoly.isIntegrallyClosed_dvd (isIntegral_primRoot hm) hP

private lemma not_isIntegral_int_rat (q : ℚ) (hq : ¬ ∃ n : ℤ, (n : ℚ) = q) :
    ¬ IsIntegral ℤ (q : ℂ) := by
  intro hint
  rcases hint with ⟨P, hPmonic, hP0⟩
  have hPq : Polynomial.aeval q P = 0 := by
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hP0
  have hintQ : IsIntegral ℤ q := ⟨P, hPmonic, hPq⟩
  exact hq ((IsIntegrallyClosed.isIntegral_iff (K := ℚ)).mp hintQ)

private lemma exists_nat_mul_eq_one_zmod {a b : ℕ} (hcop : Nat.Coprime a b) :
    ∃ r : ℕ, ((a * r : ℕ) : ZMod b) = 1 := by
  cases b with
  | zero =>
    have ha1 : a = 1 := by simpa using hcop
    refine ⟨1, ?_⟩
    simp [ha1]
  | succ b' =>
    have hu : IsUnit (a : ZMod (b' + 1)) := (ZMod.isUnit_iff_coprime a (b' + 1)).mpr hcop
    rcases hu with ⟨u, hu⟩
    let r : ℕ := ((u⁻¹ : (ZMod (b' + 1))ˣ) : ZMod (b' + 1)).val
    refine ⟨r, ?_⟩
    rw [Nat.cast_mul, ← hu, show (r : ZMod (b' + 1)) = ((u⁻¹ : (ZMod (b' + 1))ˣ) : ZMod (b' + 1))
      from ZMod.natCast_zmod_val _]
    exact Units.mul_inv u

/-! ## Elementary Frobenius mod-`2` theorem for odd `m` and `2m` -/

private lemma poly_sq_zmod2 (f : Polynomial (ZMod 2)) :
    f ^ 2 = f.comp (X ^ 2) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← map_ofNat Polynomial.C, show (2 : ZMod 2) = 0 from rfl, map_zero]
    have hsq : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
      calc
        (p + q) ^ 2 = p ^ 2 + 2 * (p * q) + q ^ 2 := by ring
        _ = p ^ 2 + 0 * (p * q) + q ^ 2 := by rw [htwo]
        _ = p ^ 2 + q ^ 2 := by ring
    rw [hsq, Polynomial.add_comp, ihp, ihq]
  | monomial n a =>
    have ha2 : a ^ 2 = a := by
      have hall : ∀ x : ZMod 2, x ^ 2 = x := by decide
      exact hall a
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, ha2,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← pow_mul, ← pow_mul, mul_comm n 2]

private lemma poly_pow_two_pow_zmod2 (f : Polynomial (ZMod 2)) (r : ℕ) :
    f ^ (2 ^ r) = f.comp (X ^ (2 ^ r)) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    calc
      f ^ (2 ^ (r + 1)) = (f ^ (2 ^ r)) ^ 2 := by rw [pow_succ, pow_mul]
      _ = (f.comp (X ^ (2 ^ r))) ^ 2 := by rw [ih]
      _ = (f.comp (X ^ (2 ^ r))).comp (X ^ 2) := poly_sq_zmod2 _
      _ = f.comp ((X ^ (2 ^ r)).comp (X ^ 2)) := Polynomial.comp_assoc f (X ^ (2 ^ r)) (X ^ 2)
      _ = f.comp (X ^ (2 ^ (r + 1))) := by
            rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm 2 (2 ^ r), ← pow_succ]

private lemma dvd_of_squarefree_of_dvd_pow {F : Type*} [Field F] {f g : Polynomial F}
    (hf : Squarefree f) {n : ℕ} (h : f ∣ g ^ n) : f ∣ g := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    exact absurd hf not_squarefree_zero
  | h₂ u hu =>
    exact hu.dvd
  | h₃ a p ha0 hp ih =>
    have hp_dvd_g : p ∣ g := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p a) h)
    have ha_sq : Squarefree a := hf.squarefree_of_dvd (dvd_mul_left a p)
    have ha_dvd_g : a ∣ g := ih ha_sq (dvd_trans (dvd_mul_left a p) h)
    have hp_not_dvd_a : ¬ p ∣ a := by
      intro hpa
      rcases hpa with ⟨b, rfl⟩
      have hsq : p * p ∣ p * (p * b) := ⟨b, by ring⟩
      exact hp.not_isUnit (hf p hsq)
    have hcop : IsCoprime p a := hp.irreducible.coprime_iff_not_dvd.mpr hp_not_dvd_a
    exact hcop.mul_dvd hp_dvd_g ha_dvd_g

private lemma squarefree_cyclotomic_zmod2_of_odd {m : ℕ} (hodd : Odd m) :
    Squarefree (Polynomial.cyclotomic m (ZMod 2)) := by
  have hm_pos : 0 < m := hodd.pos
  have hm2 : (m : ZMod 2) ≠ 0 := by
    rcases hodd with ⟨t, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  have hsep : Polynomial.Separable (X ^ m - C (1 : ZMod 2)) :=
    Polynomial.separable_X_pow_sub_C (1 : ZMod 2) hm2 one_ne_zero
  have hsq : Squarefree (X ^ m - (1 : Polynomial (ZMod 2))) := by
    simpa [map_one] using hsep.squarefree
  have hdvd : Polynomial.cyclotomic m (ZMod 2) ∣ X ^ m - (1 : Polynomial (ZMod 2)) := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos (ZMod 2)]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self m hm_pos.ne')
  exact hsq.squarefree_of_dvd hdvd

private lemma exists_lift_poly_zmod2 (H₂ : Polynomial (ZMod 2)) :
    ∃ H : Polynomial ℤ, H.map (Int.castRingHom (ZMod 2)) = H₂ := by
  refine ⟨∑ i ∈ H₂.support, Polynomial.monomial i ((H₂.coeff i).val : ℤ), ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hi
  · simp
  · rw [not_not.mp hi]
    simp

private lemma exists_two_mul_of_map_zmod2_eq_zero {R : Polynomial ℤ}
    (hR : R.map (Int.castRingHom (ZMod 2)) = 0) :
    ∃ S : Polynomial ℤ, R = 2 * S := by
  have h2dvd : ∀ i : ℕ, (2 : ℤ) ∣ R.coeff i := by
    intro i
    have hi : ((R.coeff i : ℤ) : ZMod 2) = 0 := by
      simpa [Polynomial.coeff_map] using congrArg (fun f => f.coeff i) hR
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (R.coeff i) 2).mp hi
  refine ⟨∑ i ∈ R.support, Polynomial.monomial i (R.coeff i / 2), ?_⟩
  ext i
  have hcoeff : (2 * ∑ j ∈ R.support, Polynomial.monomial j (R.coeff j / 2)).coeff i =
      2 * (∑ j ∈ R.support, Polynomial.monomial j (R.coeff j / 2)).coeff i := by
    change (C (2 : ℤ) * _).coeff i = _
    rw [Polynomial.coeff_C_mul]
  rw [hcoeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hi
  · exact (Int.mul_ediv_cancel' (h2dvd i)).symm
  · rw [not_not.mp hi]
    simp

/-- Elementary Frobenius mod-`2` descent in `ℤ[ζ_m]` for odd `m > 0` with `-1 ∈ ⟨2⟩ (mod m)`:
if `2 ∣ β * star β` in `ℤ[ζ_m]`, then `2 ∣ β` in `ℤ[ζ_m]`. -/
theorem two_dvd_of_two_dvd_normSq_odd {m : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hneg : NegOneInTwoSubgroup m) {β : ℂ} (hβ : β ∈ cycloRing m)
    (h2 : ∃ η ∈ cycloRing m, β * star β = 2 * η) :
    ∃ δ ∈ cycloRing m, β = 2 * δ := by
  rcases h2 with ⟨η, hη, hβη⟩
  rcases exists_poly_aeval_of_mem_cycloRing hβ with ⟨P, hP⟩
  rcases exists_poly_aeval_of_mem_cycloRing hη with ⟨E, hE⟩
  rcases hneg with ⟨r, hr⟩
  have hpow_one : primRoot m ^ (2 ^ r + 1) = 1 := by
    have hzmod : ((2 ^ r + 1 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
      push_cast
      rw [hr]
      ring
    simpa using pow_eq_pow_of_zmod_eq (primRoot_pow hm.ne') hzmod
  have hprim_pow : primRoot m ^ (2 ^ r) = star (primRoot m) := by
    have hne : primRoot m ≠ 0 := by
      intro h0
      have h1 := primRoot_pow hm.ne'
      rw [h0, zero_pow hm.ne'] at h1
      exact zero_ne_one h1
    apply mul_left_cancel₀ hne
    rw [primRoot_mul_star hm, mul_comm, ← pow_succ, hpow_one]
  let Q : Polynomial ℤ := P.comp (X ^ (2 ^ r))
  have hQ : Polynomial.aeval (primRoot m) Q = star β := by
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hprim_pow,
        aeval_star_eq_star_aeval, hP]
  have hzero : Polynomial.aeval (primRoot m) (P * Q - 2 * E) = 0 := by
    simp only [map_sub, map_mul, map_ofNat, hP, hQ, hE, hβη, sub_self]
  have hdvdℤ : Polynomial.cyclotomic m ℤ ∣ P * Q - 2 * E :=
    cyclotomic_dvd_of_aeval_primRoot_eq_zero hm hzero
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let P₂ : Polynomial (ZMod 2) := P.map φ
  have hQ₂ : Q.map φ = P₂ ^ (2 ^ r) := by
    dsimp [Q, P₂]
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, poly_pow_two_pow_zmod2 (P.map φ) r]
  have hmap_dvd : Polynomial.cyclotomic m (ZMod 2) ∣ P₂ ^ (2 ^ r + 1) := by
    rcases hdvdℤ with ⟨T, hT⟩
    have hT2 := congrArg (Polynomial.map φ) hT
    have h2zero : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← map_ofNat Polynomial.C, show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_ofNat, h2zero, zero_mul, sub_zero, Polynomial.map_cyclotomic, hQ₂,
        ← pow_succ'] at hT2
    exact ⟨T.map φ, hT2⟩
  have hdvdP₂ : Polynomial.cyclotomic m (ZMod 2) ∣ P₂ :=
    dvd_of_squarefree_of_dvd_pow (squarefree_cyclotomic_zmod2_of_odd hodd) hmap_dvd
  rcases hdvdP₂ with ⟨H₂, hH₂⟩
  rcases exists_lift_poly_zmod2 H₂ with ⟨H, hH⟩
  let R : Polynomial ℤ := P - Polynomial.cyclotomic m ℤ * H
  have hR_map : R.map φ = 0 := by
    dsimp [R]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_cyclotomic, hH, ← hH₂, sub_self]
  rcases exists_two_mul_of_map_zmod2_eq_zero hR_map with ⟨S, hS⟩
  have hcyc_zero : Polynomial.aeval (primRoot m) (Polynomial.cyclotomic m ℤ) = 0 := by
    rw [← minpoly_int_primRoot hm]
    exact minpoly.aeval ℤ (primRoot m)
  refine ⟨Polynomial.aeval (primRoot m) S, aeval_mem_cycloRing S, ?_⟩
  calc
    β = Polynomial.aeval (primRoot m) P := hP.symm
    _ = Polynomial.aeval (primRoot m) R := by
          dsimp [R]
          rw [map_sub, map_mul, hcyc_zero, zero_mul, sub_zero]
    _ = Polynomial.aeval (primRoot m) (2 * S) := by rw [hS]
    _ = 2 * Polynomial.aeval (primRoot m) S := by rw [map_mul, map_ofNat]

/-- For odd `m > 0` with `-1 ∈ ⟨2⟩ (mod m)`, no element of `ℤ[ζ_m]` has squared modulus `2`. -/
theorem no_norm_two_of_odd_negOneInTwoSubgroup {m : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hneg : NegOneInTwoSubgroup m) {β : ℂ} (hβ : β ∈ cycloRing m) :
    β * star β ≠ 2 := by
  intro hnorm
  have h2 : ∃ η ∈ cycloRing m, β * star β = 2 * η := ⟨1, one_mem _, by rw [mul_one]; exact hnorm⟩
  rcases two_dvd_of_two_dvd_normSq_odd hm hodd hneg hβ h2 with ⟨δ, hδ, rfl⟩
  have hhalf : δ * star δ = ((1 / 2 : ℚ) : ℂ) := by
    have h4 : 4 * (δ * star δ) = 2 := by
      have h' : (2 * δ) * star (2 * δ) = 2 := hnorm
      rw [star_mul, star_ofNat] at h'
      linear_combination h'
    push_cast
    linear_combination h4 / 4
  have hint : IsIntegral ℤ ((1 / 2 : ℚ) : ℂ) := by
    rw [← hhalf]
    exact isIntegral_of_mem_cycloRing hm (mul_mem hδ (star_mem_cycloRing hm hδ))
  refine not_isIntegral_int_rat (1 / 2 : ℚ) ?_ hint
  rintro ⟨n, hn⟩
  have h2n : (2 * n : ℤ) = 1 := by
    have hq : ((2 * n : ℤ) : ℚ) = 1 := by
      push_cast
      linarith
    exact_mod_cast hq
  omega

/-- For odd `m > 0`, `ℤ[ζ_{2m}] = ℤ[ζ_m]`. -/
theorem cycloRing_two_mul_odd_eq {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    cycloRing (2 * m) = cycloRing m := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have h2half : 2 * ((m + 1) / 2) = m + 1 := by
      rcases hodd with ⟨t, rfl⟩
      omega
    have heq : primRoot (2 * m) = -(primRoot m ^ ((m + 1) / 2)) := by
      unfold primRoot
      rw [← Complex.exp_nat_mul]
      have harg :
          (((m + 1) / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
            Real.pi * Complex.I + 2 * Real.pi * Complex.I / ((2 * m : ℕ) : ℂ) := by
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have h2h : (2 : ℂ) * (((m + 1) / 2 : ℕ) : ℂ) = (m : ℂ) + 1 := by
          exact_mod_cast h2half
        push_cast
        field_simp [hm0]
        rw [mul_comm]
        exact h2h
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [heq]
    exact neg_mem (pow_mem (primRoot_mem_cycloRing m) ((m + 1) / 2))
  · exact cycloRing_le_of_dvd hm (by omega) ⟨2, by ring⟩

/-- For odd `m > 0` with `-1 ∈ ⟨2⟩ (mod m)`, no element of `ℤ[ζ_{2m}]` has squared modulus `2`. -/
theorem no_norm_two_of_two_mul_odd_negOneInTwoSubgroup {m : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hneg : NegOneInTwoSubgroup m) {β : ℂ} (hβ : β ∈ cycloRing (2 * m)) :
    β * star β ≠ 2 := by
  rw [cycloRing_two_mul_odd_eq hm hodd] at hβ
  exact no_norm_two_of_odd_negOneInTwoSubgroup hm hodd hneg hβ

/-! ## Elementary Frobenius mod-`(1 - ζ_{2^a})` theorem for `4 ∣ k` -/

private lemma geom_sum_one_sub (z : ℂ) (n : ℕ) :
    (1 - z) * (∑ t ∈ Finset.range n, z ^ t) = 1 - z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma prod_X_sub_C_dvd_of_isRoot {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    (Q : Polynomial ℂ) (hinj : Set.InjOn f (S : Set ι)) (hroot : ∀ s ∈ S, Q.IsRoot (f s)) :
    (∏ s ∈ S, (X - C (f s))) ∣ Q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s has ih =>
    have hinj_s : Set.InjOn f (s : Set ι) :=
      hinj.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have hroot_s : ∀ x ∈ s, Q.IsRoot (f x) :=
      fun x hx => hroot x (Finset.mem_insert_of_mem hx)
    rcases ih hinj_s hroot_s with ⟨R, hR⟩
    have hQa : Q.eval (f a) = 0 := hroot a (Finset.mem_insert_self a s)
    rw [hR, Polynomial.eval_mul, Polynomial.eval_prod] at hQa
    have hprod_ne : (∏ x ∈ s, (X - C (f x)).eval (f a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro x hx
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      intro heq
      have hax : a = x := hinj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)) heq
      exact has (hax ▸ hx)
    have hRa : R.eval (f a) = 0 := (mul_eq_zero.mp hQa).resolve_left hprod_ne
    rcases Polynomial.dvd_iff_isRoot.mpr hRa with ⟨T, hT⟩
    rw [Finset.prod_insert has]
    refine ⟨T, ?_⟩
    rw [hR, hT]
    ring

private lemma monic_eq_of_dvd_of_natDegree_eq {P Q : Polynomial ℂ}
    (hP : P.Monic) (hQ : Q.Monic) (hdvd : P ∣ Q) (hdeg : P.natDegree = Q.natDegree) :
    P = Q := by
  rcases hdvd with ⟨R, hR⟩
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    exact hQ.ne_zero hR
  have hR_deg : R.natDegree = 0 := by
    have hsum : Q.natDegree = P.natDegree + R.natDegree := by
      rw [hR, Polynomial.natDegree_mul hP.ne_zero hR_ne]
    omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hlc : Q.leadingCoeff = P.leadingCoeff * R.leadingCoeff := by
      rw [hR, Polynomial.leadingCoeff_mul]
    rw [hQ.leadingCoeff, hP.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR_one : R = 1 := by
    have hcoeff0 : R.coeff 0 = 1 := by
      rw [← hR_deg]
      exact hR_lc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, hcoeff0, map_one]
  rw [hR, hR_one, mul_one]

/-- Invertibility witness inside `cycloRing k`. -/
private def IsCycloUnit (k : ℕ) (u : ℂ) : Prop :=
  u ∈ cycloRing k ∧ ∃ v ∈ cycloRing k, u * v = 1

private lemma isCycloUnit_one (k : ℕ) : IsCycloUnit k 1 :=
  ⟨one_mem _, 1, one_mem _, one_mul 1⟩

private lemma isCycloUnit_mul {k : ℕ} {u₁ u₂ : ℂ} (h₁ : IsCycloUnit k u₁) (h₂ : IsCycloUnit k u₂) :
    IsCycloUnit k (u₁ * u₂) := by
  rcases h₁ with ⟨hu₁, v₁, hv₁, hmul₁⟩
  rcases h₂ with ⟨hu₂, v₂, hv₂, hmul₂⟩
  refine ⟨mul_mem hu₁ hu₂, v₁ * v₂, mul_mem hv₁ hv₂, ?_⟩
  calc
    u₁ * u₂ * (v₁ * v₂) = (u₁ * v₁) * (u₂ * v₂) := by ring
    _ = 1 := by rw [hmul₁, hmul₂, mul_one]

private lemma isCycloUnit_prod {ι : Type*} {k : ℕ} (S : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ S, IsCycloUnit k (f i)) :
    IsCycloUnit k (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using isCycloUnit_one k
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact isCycloUnit_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma primRoot_two_pow_half {a : ℕ} (ha : 1 ≤ a) :
    primRoot (2 ^ a) ^ (2 ^ (a - 1)) = -1 := by
  unfold primRoot
  rw [← Complex.exp_nat_mul]
  have h2a : (2 ^ (a - 1) : ℕ) * 2 = 2 ^ a := by
    calc
      2 ^ (a - 1) * 2 = 2 ^ (a - 1 + 1) := (pow_succ 2 (a - 1)).symm
      _ = 2 ^ a := by rw [Nat.sub_add_cancel ha]
  have harg :
      ((2 ^ (a - 1) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 ^ a : ℕ) : ℂ)) =
        Real.pi * Complex.I := by
    have hne : ((2 ^ a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero a (by norm_num))
    have h2aC : ((2 ^ (a - 1) : ℕ) : ℂ) * 2 = ((2 ^ a : ℕ) : ℂ) := by exact_mod_cast h2a
    field_simp [hne]
    exact h2aC
  rw [harg, Complex.exp_pi_mul_I]

private lemma primRoot_two_pow_quarter {a : ℕ} (ha : 2 ≤ a) :
    primRoot (2 ^ a) ^ (2 ^ (a - 2)) = Complex.I := by
  unfold primRoot
  rw [← Complex.exp_nat_mul]
  have harg :
      ((2 ^ (a - 2) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 ^ a : ℕ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hne : ((2 ^ a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero a (by norm_num))
    push_cast
    field_simp [hne]
    rw [← pow_add, Nat.sub_add_cancel ha]
  rw [harg, Complex.exp_mul_I]
  simp

private lemma one_sub_primRoot_two_pow_odd_factor {a m j : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hj : Odd j) :
    ∃ u : ℂ, IsCycloUnit (2 ^ a * m) u ∧
      1 - primRoot (2 ^ a) ^ j = (1 - primRoot (2 ^ a)) * u := by
  let k := 2 ^ a * m
  have hk : 0 < k := Nat.mul_pos (pow_pos (by norm_num) a) hm
  have h2a_pos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have hζ2_mem : primRoot (2 ^ a) ∈ cycloRing k :=
    cycloRing_le_of_dvd h2a_pos hk (dvd_mul_right (2 ^ a) m) (primRoot_mem_cycloRing (2 ^ a))
  have hcop : Nat.Coprime j (2 ^ a) :=
    (Nat.Coprime.pow_right a (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])).symm)
  rcases exists_nat_mul_eq_one_zmod hcop with ⟨j', hj'⟩
  let u : ℂ := ∑ t ∈ Finset.range j, primRoot (2 ^ a) ^ t
  let v : ℂ := ∑ t ∈ Finset.range j', (primRoot (2 ^ a) ^ j) ^ t
  have hu_mem : u ∈ cycloRing k := sum_mem fun t _ => pow_mem hζ2_mem t
  have hv_mem : v ∈ cycloRing k := sum_mem fun t _ => pow_mem (pow_mem hζ2_mem j) t
  have h1 : 1 - primRoot (2 ^ a) ^ j = (1 - primRoot (2 ^ a)) * u :=
    (geom_sum_one_sub (primRoot (2 ^ a)) j).symm
  have hpow_jj' : (primRoot (2 ^ a) ^ j) ^ j' = primRoot (2 ^ a) := by
    rw [← pow_mul]
    have hj'_cast : ((j * j' : ℕ) : ZMod (2 ^ a)) = ((1 : ℕ) : ZMod (2 ^ a)) := by
      simpa using hj'
    simpa using pow_eq_pow_of_zmod_eq (primRoot_pow h2a_pos.ne') hj'_cast
  have h2 : 1 - primRoot (2 ^ a) = (1 - primRoot (2 ^ a) ^ j) * v := by
    conv_lhs => rw [← hpow_jj']
    exact (geom_sum_one_sub (primRoot (2 ^ a) ^ j) j').symm
  have hπ_ne : 1 - primRoot (2 ^ a) ≠ 0 := by
    intro h0
    have h1eq : primRoot (2 ^ a) = 1 := (sub_eq_zero.mp h0).symm
    have hhalf := primRoot_two_pow_half (by omega : 1 ≤ a)
    rw [h1eq, one_pow] at hhalf
    norm_num at hhalf
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ hπ_ne
    calc
      (1 - primRoot (2 ^ a)) * (u * v) = ((1 - primRoot (2 ^ a)) * u) * v := by ring
      _ = (1 - primRoot (2 ^ a) ^ j) * v := by rw [← h1]
      _ = 1 - primRoot (2 ^ a) := h2.symm
      _ = (1 - primRoot (2 ^ a)) * 1 := (mul_one _).symm
  exact ⟨u, ⟨hu_mem, v, hv_mem, huv⟩, h1⟩

private lemma two_eq_pi_pow_mul_unit {a m : ℕ} (ha : 2 ≤ a) (hm : 0 < m) :
    ∃ u : ℂ, IsCycloUnit (2 ^ a * m) u ∧
      (2 : ℂ) = (1 - primRoot (2 ^ a)) ^ (2 ^ (a - 1)) * u := by
  let d := 2 ^ (a - 1)
  let ζ2 := primRoot (2 ^ a)
  have h2a_pos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have h2d : 2 * d = 2 ^ a := by
    dsimp [d]
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hprim : IsPrimitiveRoot ζ2 (2 ^ a) := primRoot_isPrimitiveRoot h2a_pos.ne'
  let f : ℕ → ℂ := fun s => ζ2 ^ (2 * s + 1)
  let P : Polynomial ℂ := ∏ s ∈ Finset.range d, (X - C (f s))
  let Q : Polynomial ℂ := X ^ d + 1
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (f s)
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_add_C 1 (pow_ne_zero (a - 1) (by norm_num))
  have hP_deg : P.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C (f s))]
    simp
  have hQ_deg : Q.natDegree = d := by
    simpa [Q] using Polynomial.natDegree_X_pow_add_C (n := d) (r := (1 : ℂ))
  have hinj : Set.InjOn f ((Finset.range d : Finset ℕ) : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
    have hlt₁ : 2 * s₁ + 1 < 2 ^ a := by omega
    have hlt₂ : 2 * s₂ + 1 < 2 ^ a := by omega
    have heq := hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt₁))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt₂)) hfeq
    omega
  have hroot : ∀ s ∈ Finset.range d, Q.IsRoot (f s) := by
    intro s _
    simp only [Polynomial.IsRoot.def, Q, f, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    have hpow : (ζ2 ^ (2 * s + 1)) ^ d = -1 := by
      calc
        (ζ2 ^ (2 * s + 1)) ^ d = ζ2 ^ ((2 * d) * s + d) := by
              rw [← pow_mul]
              congr 1
              ring
        _ = (ζ2 ^ (2 ^ a)) ^ s * ζ2 ^ d := by rw [pow_add, pow_mul, h2d]
        _ = 1 ^ s * (-1) := by rw [hprim.pow_eq_one, primRoot_two_pow_half (by omega : 1 ≤ a)]
        _ = -1 := by ring
    rw [hpow]
    ring
  have hPQ : P = Q := monic_eq_of_dvd_of_natDegree_eq hP_monic hQ_monic
    (prod_X_sub_C_dvd_of_isRoot (Finset.range d) f Q hinj hroot) (by rw [hP_deg, hQ_deg])
  have heval : (2 : ℂ) = ∏ s ∈ Finset.range d, (1 - ζ2 ^ (2 * s + 1)) := by
    have h := congrArg (fun R : Polynomial ℂ => R.eval 1) hPQ.symm
    simp only [Q, P, f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C,
      one_pow] at h
    simpa [one_add_one_eq_two] using h
  choose u hu_unit hu_eq using fun s : ℕ =>
    one_sub_primRoot_two_pow_odd_factor ha hm (⟨s, rfl⟩ : Odd (2 * s + 1))
  refine ⟨∏ s ∈ Finset.range d, u s, isCycloUnit_prod _ _ fun s _ => hu_unit s, ?_⟩
  rw [heval]
  calc
    ∏ s ∈ Finset.range d, (1 - ζ2 ^ (2 * s + 1))
        = ∏ s ∈ Finset.range d, ((1 - ζ2) * u s) :=
            Finset.prod_congr rfl fun s _ => hu_eq s
    _ = (∏ _s ∈ Finset.range d, (1 - ζ2)) * (∏ s ∈ Finset.range d, u s) := Finset.prod_mul_distrib
    _ = (1 - ζ2) ^ d * (∏ s ∈ Finset.range d, u s) := by simp

private lemma one_add_I_eq_pi_pow_mul_unit {a m : ℕ} (ha : 2 ≤ a) (hm : 0 < m) :
    ∃ u : ℂ, IsCycloUnit (2 ^ a * m) u ∧
      (1 + Complex.I) = (1 - primRoot (2 ^ a)) ^ (2 ^ (a - 2)) * u := by
  let d' := 2 ^ (a - 2)
  let ζ2 := primRoot (2 ^ a)
  let k := 2 ^ a * m
  have hk : 0 < k := Nat.mul_pos (pow_pos (by norm_num) a) hm
  have h2a_pos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have h4d' : 4 * d' = 2 ^ a := by
    dsimp [d']
    calc
      4 * 2 ^ (a - 2) = 2 ^ (a - 2) * 2 ^ 2 := by ring
      _ = 2 ^ (a - 2 + 2) := (pow_add 2 (a - 2) 2).symm
      _ = 2 ^ a := by rw [Nat.sub_add_cancel ha]
  have hprim : IsPrimitiveRoot ζ2 (2 ^ a) := primRoot_isPrimitiveRoot h2a_pos.ne'
  let f : ℕ → ℂ := fun s => ζ2 ^ (4 * s + 1)
  let P : Polynomial ℂ := ∏ s ∈ Finset.range d', (X - C (f s))
  let Q : Polynomial ℂ := X ^ d' - C Complex.I
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (f s)
  have hQ_monic : Q.Monic :=
    Polynomial.monic_X_pow_sub_C Complex.I (pow_ne_zero (a - 2) (by norm_num))
  have hP_deg : P.natDegree = d' := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C (f s))]
    simp
  have hQ_deg : Q.natDegree = d' := by
    simp [Q]
  have hinj : Set.InjOn f ((Finset.range d' : Finset ℕ) : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
    have hlt₁ : 4 * s₁ + 1 < 2 ^ a := by omega
    have hlt₂ : 4 * s₂ + 1 < 2 ^ a := by omega
    have heq := hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt₁))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt₂)) hfeq
    omega
  have hroot : ∀ s ∈ Finset.range d', Q.IsRoot (f s) := by
    intro s _
    simp only [Polynomial.IsRoot.def, Q, f, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    have hpow : (ζ2 ^ (4 * s + 1)) ^ d' = Complex.I := by
      calc
        (ζ2 ^ (4 * s + 1)) ^ d' = ζ2 ^ ((4 * d') * s + d') := by
              rw [← pow_mul]
              congr 1
              ring
        _ = (ζ2 ^ (2 ^ a)) ^ s * ζ2 ^ d' := by rw [pow_add, pow_mul, h4d']
        _ = 1 ^ s * Complex.I := by rw [hprim.pow_eq_one, primRoot_two_pow_quarter ha]
        _ = Complex.I := by ring
    rw [hpow, sub_self]
  have hPQ : P = Q := monic_eq_of_dvd_of_natDegree_eq hP_monic hQ_monic
    (prod_X_sub_C_dvd_of_isRoot (Finset.range d') f Q hinj hroot) (by rw [hP_deg, hQ_deg])
  have heval : 1 - Complex.I = ∏ s ∈ Finset.range d', (1 - ζ2 ^ (4 * s + 1)) := by
    have h := congrArg (fun R : Polynomial ℂ => R.eval 1) hPQ.symm
    simp only [Q, P, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod, one_pow] at h
    exact h
  choose u hu_unit hu_eq using fun s : ℕ =>
    one_sub_primRoot_two_pow_odd_factor ha hm (⟨2 * s, by ring⟩ : Odd (4 * s + 1))
  have hI_mem : Complex.I ∈ cycloRing k := by
    rw [← primRoot_two_pow_quarter ha]
    exact pow_mem (cycloRing_le_of_dvd h2a_pos hk (dvd_mul_right (2 ^ a) m)
      (primRoot_mem_cycloRing (2 ^ a))) d'
  have hI_unit : IsCycloUnit k Complex.I :=
    ⟨hI_mem, -Complex.I, neg_mem hI_mem, by simp⟩
  refine ⟨Complex.I * ∏ s ∈ Finset.range d', u s,
    isCycloUnit_mul hI_unit (isCycloUnit_prod _ _ fun s _ => hu_unit s), ?_⟩
  have hprod : 1 - Complex.I = (1 - ζ2) ^ d' * ∏ s ∈ Finset.range d', u s := by
    rw [heval]
    calc
      ∏ s ∈ Finset.range d', (1 - ζ2 ^ (4 * s + 1))
          = ∏ s ∈ Finset.range d', ((1 - ζ2) * u s) :=
              Finset.prod_congr rfl fun s _ => hu_eq s
      _ = (∏ _s ∈ Finset.range d', (1 - ζ2)) * (∏ s ∈ Finset.range d', u s) :=
            Finset.prod_mul_distrib
      _ = (1 - ζ2) ^ d' * (∏ s ∈ Finset.range d', u s) := by simp
  calc
    1 + Complex.I = Complex.I * (1 - Complex.I) := by simp [mul_sub]; ring
    _ = Complex.I * ((1 - ζ2) ^ d' * ∏ s ∈ Finset.range d', u s) := by rw [hprod]
    _ = (1 - ζ2) ^ d' * (Complex.I * ∏ s ∈ Finset.range d', u s) := by ring

private lemma primRoot_prod_eq_mul_pows {a m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    ∃ r₁ r₂ : ℕ, primRoot (2 ^ a * m) = primRoot (2 ^ a) ^ r₁ * primRoot m ^ r₂ := by
  have h2a_pos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have hk_pos : 0 < 2 ^ a * m := Nat.mul_pos h2a_pos hm
  have hcop : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]))
  rcases exists_nat_mul_eq_one_zmod hcop.symm with ⟨r₁, hr₁⟩
  rcases exists_nat_mul_eq_one_zmod hcop with ⟨r₂, hr₂⟩
  refine ⟨r₁, r₂, ?_⟩
  have hmod2a : m * r₁ + 2 ^ a * r₂ ≡ 1 [MOD 2 ^ a] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hmr : ((m * r₁ : ℕ) : ZMod (2 ^ a)) = 1 := hr₁
    have h2a0 : ((2 ^ a : ℕ) : ZMod (2 ^ a)) = 0 := ZMod.natCast_self (2 ^ a)
    push_cast at hmr h2a0
    rw [hmr, h2a0, zero_mul, add_zero]
  have hmodm : m * r₁ + 2 ^ a * r₂ ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have h2r : ((2 ^ a * r₂ : ℕ) : ZMod m) = 1 := hr₂
    have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
    push_cast at h2r
    rw [h2r, hm0, zero_mul, zero_add]
  have hmodk : m * r₁ + 2 ^ a * r₂ ≡ 1 [MOD 2 ^ a * m] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod2a, hmodm⟩
  have hzmod : ((m * r₁ + 2 ^ a * r₂ : ℕ) : ZMod (2 ^ a * m)) = ((1 : ℕ) : ZMod (2 ^ a * m)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodk
  have hpow : primRoot (2 ^ a * m) ^ (m * r₁ + 2 ^ a * r₂) = primRoot (2 ^ a * m) := by
    simpa using pow_eq_pow_of_zmod_eq (primRoot_pow hk_pos.ne') hzmod
  rw [← hpow, pow_add, pow_mul, pow_mul,
      primRoot_mul_pow_right h2a_pos hm, primRoot_mul_pow_left h2a_pos hm]

private lemma exists_cycloRing_basis_expansion {a m : ℕ} (ha : 1 ≤ a) (hm : 0 < m)
    (hodd : Odd m) {y : ℂ} (hy : y ∈ cycloRing (2 ^ a * m)) :
    ∃ c : Fin (2 ^ (a - 1)) → ℂ, (∀ j, c j ∈ cycloRing m) ∧
      y = ∑ j : Fin (2 ^ (a - 1)), c j * primRoot (2 ^ a) ^ (j : ℕ) := by
  let d := 2 ^ (a - 1)
  let ζ2 := primRoot (2 ^ a)
  have hd_pos : 0 < d := pow_pos (by norm_num) (a - 1)
  let S : Set ℂ := {z : ℂ | ∃ c : Fin d → ℂ, (∀ j, c j ∈ cycloRing m) ∧
    z = ∑ j : Fin d, c j * ζ2 ^ (j : ℕ)}
  have hzero : (0 : ℂ) ∈ S := ⟨fun _ => 0, fun _ => zero_mem _, by simp⟩
  have hadd : ∀ {x z : ℂ}, x ∈ S → z ∈ S → x + z ∈ S := by
    rintro x z ⟨cx, hcx, rfl⟩ ⟨cz, hcz, rfl⟩
    refine ⟨fun j => cx j + cz j, fun j => add_mem (hcx j) (hcz j), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → ℂ), (∀ i ∈ s, g i ∈ S) →
      (∑ i ∈ s, g i) ∈ S := by
    intro ι s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs]
      exact hadd (hg x (Finset.mem_insert_self x s))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  have hterm : ∀ {c : ℂ}, c ∈ cycloRing m → ∀ n : ℕ, c * ζ2 ^ n ∈ S := by
    intro c hc n
    let idx : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
    refine ⟨fun j => if j = idx then c * (-1 : ℂ) ^ (n / d) else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact mul_mem hc (pow_mem (neg_mem (one_mem _)) _)
      · exact zero_mem _
    · have hpow : ζ2 ^ n = (-1 : ℂ) ^ (n / d) * ζ2 ^ (n % d) := by
        calc
          ζ2 ^ n = ζ2 ^ (d * (n / d) + n % d) := by rw [Nat.div_add_mod]
          _ = (ζ2 ^ d) ^ (n / d) * ζ2 ^ (n % d) := by rw [pow_add, pow_mul]
          _ = (-1 : ℂ) ^ (n / d) * ζ2 ^ (n % d) := by rw [primRoot_two_pow_half ha]
      rw [hpow]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, idx]
      ring
  have hmem : ∀ y ∈ cycloRing (2 ^ a * m), y ∈ S := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rcases primRoot_prod_eq_mul_pows hm hodd with ⟨r₁, r₂, hζ⟩
      rw [hζ, mul_comm]
      exact hterm (pow_mem (primRoot_mem_cycloRing m) r₂) r₁
    | algebraMap r =>
      have hr : (algebraMap ℤ ℂ r) = (algebraMap ℤ ℂ r) * ζ2 ^ 0 := by simp
      rw [hr]
      exact hterm (Subalgebra.algebraMap_mem (cycloRing m) r) 0
    | add x z _ _ ihx ihz =>
      exact hadd ihx ihz
    | mul x z _ _ ihx ihz =>
      rcases ihx with ⟨cx, hcx, rfl⟩
      rcases ihz with ⟨cz, hcz, rfl⟩
      have hexp :
          (∑ i : Fin d, cx i * ζ2 ^ (i : ℕ)) * (∑ j : Fin d, cz j * ζ2 ^ (j : ℕ)) =
            ∑ i : Fin d, ∑ j : Fin d, (cx i * cz j) * ζ2 ^ ((i : ℕ) + (j : ℕ)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]
        ring
      rw [hexp]
      refine hsum (Finset.univ : Finset (Fin d))
        (fun i => ∑ j : Fin d, (cx i * cz j) * ζ2 ^ ((i : ℕ) + (j : ℕ))) fun i _ => ?_
      exact hsum (Finset.univ : Finset (Fin d))
        (fun j => (cx i * cz j) * ζ2 ^ ((i : ℕ) + (j : ℕ))) fun j _ =>
        hterm (mul_mem (hcx i) (hcz j)) ((i : ℕ) + (j : ℕ))
  exact hmem y hy

private lemma linearIndependent_primRoot_two_pow_over_cycloField {a m : ℕ} (ha : 1 ≤ a)
    (hm : 0 < m) (hodd : Odd m) {c : Fin (2 ^ (a - 1)) → ℂ}
    (hc : ∀ j, c j ∈ cycloField m)
    (hsum : ∑ j : Fin (2 ^ (a - 1)), c j * primRoot (2 ^ a) ^ (j : ℕ) = 0) :
    ∀ j, c j = 0 := by
  let d := 2 ^ (a - 1)
  let k := 2 ^ a * m
  let ζ2 := primRoot (2 ^ a)
  have h2a_pos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have hk_pos : 0 < k := Nat.mul_pos h2a_pos hm
  have hd_pos : 0 < d := pow_pos (by norm_num) (a - 1)
  have hle : cycloField m ≤ cycloField k := cycloField_le_of_dvd hm hk_pos (dvd_mul_left m (2 ^ a))
  let _ : Algebra (cycloField m) (cycloField k) := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ (cycloField m) (cycloField k) :=
    IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : NeZero k := ⟨hk_pos.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have : IsCyclotomicExtension {k} ℚ (cycloField k) := isCyclotomicExtension_cycloField hk_pos
  have : IsCyclotomicExtension {m} ℚ (cycloField m) := isCyclotomicExtension_cycloField hm
  have : FiniteDimensional ℚ (cycloField k) :=
    IsCyclotomicExtension.finiteDimensional {k} ℚ (cycloField k)
  have : FiniteDimensional ℚ (cycloField m) :=
    IsCyclotomicExtension.finiteDimensional {m} ℚ (cycloField m)
  have : FiniteDimensional (cycloField m) (cycloField k) :=
    FiniteDimensional.right ℚ (cycloField m) (cycloField k)
  have hfin_k : Module.finrank ℚ (cycloField k) = k.totient :=
    IsCyclotomicExtension.finrank (cycloField k) (Polynomial.cyclotomic.irreducible_rat hk_pos)
  have hfin_m : Module.finrank ℚ (cycloField m) = m.totient :=
    IsCyclotomicExtension.finrank (cycloField m) (Polynomial.cyclotomic.irreducible_rat hm)
  have hcop : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]))
  have htot : k.totient = d * m.totient := by
    dsimp [k, d]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega : 0 < a)]
    simp
  have hfin_rel : Module.finrank (cycloField m) (cycloField k) = d := by
    have hmul := Module.finrank_mul_finrank ℚ (cycloField m) (cycloField k)
    rw [hfin_m, hfin_k, htot] at hmul
    have hpos : 0 < m.totient := Nat.totient_pos.mpr hm
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hmul, mul_comm])
  have hζ2_mem : ζ2 ∈ cycloField k :=
    cycloField_le_of_dvd h2a_pos hk_pos (dvd_mul_right (2 ^ a) m)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  let v : Fin d → cycloField k := fun j => ⟨ζ2 ^ (j : ℕ), pow_mem hζ2_mem (j : ℕ)⟩
  have hspan_top : (⊤ : Submodule (cycloField m) (cycloField k)) ≤
      Submodule.span (cycloField m) (Set.range v) := by
    rintro ⟨y, hy⟩ _
    let M : Submodule (cycloField m) (cycloField k) := Submodule.span (cycloField m) (Set.range v)
    let T : Set ℂ := {z : ℂ | ∃ hz : z ∈ cycloField k, (⟨z, hz⟩ : cycloField k) ∈ M}
    have hzeroT : (0 : ℂ) ∈ T := ⟨zero_mem _, by
      change (0 : cycloField k) ∈ M
      exact M.zero_mem⟩
    have haddT : ∀ {x z : ℂ}, x ∈ T → z ∈ T → x + z ∈ T := by
      rintro x z ⟨hx, hxm⟩ ⟨hz, hzm⟩
      exact ⟨add_mem hx hz, M.add_mem hxm hzm⟩
    have htermT : ∀ {c : ℂ}, c ∈ cycloField m → ∀ n : ℕ, c * ζ2 ^ n ∈ T := by
      intro c hc n
      let idx : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      have hpow : ζ2 ^ n = (-1 : ℂ) ^ (n / d) * ζ2 ^ (n % d) := by
        calc
          ζ2 ^ n = ζ2 ^ (d * (n / d) + n % d) := by rw [Nat.div_add_mod]
          _ = (ζ2 ^ d) ^ (n / d) * ζ2 ^ (n % d) := by rw [pow_add, pow_mul]
          _ = (-1 : ℂ) ^ (n / d) * ζ2 ^ (n % d) := by rw [primRoot_two_pow_half ha]
      have hcoeff_mem : c * (-1 : ℂ) ^ (n / d) ∈ cycloField m :=
        mul_mem hc (pow_mem (neg_mem (one_mem _)) _)
      have hmemk : c * ζ2 ^ n ∈ cycloField k := mul_mem (hle hc) (pow_mem hζ2_mem n)
      refine ⟨hmemk, ?_⟩
      have hsmul : (⟨c * ζ2 ^ n, hmemk⟩ : cycloField k) =
          (⟨c * (-1 : ℂ) ^ (n / d), hcoeff_mem⟩ : cycloField m) • v idx := by
        apply Subtype.ext
        change c * ζ2 ^ n = (c * (-1 : ℂ) ^ (n / d)) * ζ2 ^ (n % d)
        rw [hpow]
        ring
      rw [hsmul]
      exact M.smul_mem _ (Submodule.subset_span ⟨idx, rfl⟩)
    have hmul_v : ∀ i j : Fin d, v i * v j ∈ M := by
      intro i j
      have h := htermT (one_mem (cycloField m)) ((i : ℕ) + (j : ℕ))
      rcases h with ⟨hmem, hM⟩
      have heq : v i * v j = ⟨1 * ζ2 ^ ((i : ℕ) + (j : ℕ)), hmem⟩ := by
        apply Subtype.ext
        change ζ2 ^ (i : ℕ) * ζ2 ^ (j : ℕ) = 1 * ζ2 ^ ((i : ℕ) + (j : ℕ))
        rw [one_mul, pow_add]
      rwa [heq]
    have hmulM : ∀ a b : cycloField k, a ∈ M → b ∈ M → a * b ∈ M := by
      intro a b haM hbM
      refine Submodule.span_induction ?_ ?_ ?_ ?_ haM
      · rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hbM
        · rintro _ ⟨j, rfl⟩
          exact hmul_v i j
        · simp [M.zero_mem]
        · intro x₁ x₂ _ _ hx₁ hx₂
          rw [mul_add]
          exact M.add_mem hx₁ hx₂
        · intro r x _ hx
          rw [mul_smul_comm]
          exact M.smul_mem r hx
      · simp [M.zero_mem]
      · intro x₁ x₂ _ _ hx₁ hx₂
        rw [add_mul]
        exact M.add_mem hx₁ hx₂
      · intro r x _ hx
        rw [smul_mul_assoc]
        exact M.smul_mem r hx
    have htoSub : (cycloField k).toSubalgebra = Algebra.adjoin ℚ ({primRoot k} : Set ℂ) :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        ((isIntegral_primRoot hk_pos).tower_top (A := ℚ)).isAlgebraic
    have hmemT_all : ∀ w ∈ Algebra.adjoin ℚ ({primRoot k} : Set ℂ), w ∈ T := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        subst hx
        rcases primRoot_prod_eq_mul_pows hm hodd with ⟨r₁, r₂, hζ⟩
        rw [hζ, mul_comm]
        exact htermT (pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) r₂) r₁
      | algebraMap q =>
        have hq : algebraMap ℚ ℂ q = (algebraMap ℚ ℂ q) * ζ2 ^ 0 := by simp
        rw [hq]
        exact htermT ((cycloField m).algebraMap_mem q) 0
      | add x z _ _ ihx ihz =>
        exact haddT ihx ihz
      | mul x z _ _ ihx ihz =>
        rcases ihx with ⟨hx, hxm⟩
        rcases ihz with ⟨hz, hzm⟩
        exact ⟨mul_mem hx hz, hmulM ⟨x, hx⟩ ⟨z, hz⟩ hxm hzm⟩
    have hy_adj : y ∈ Algebra.adjoin ℚ ({primRoot k} : Set ℂ) := by
      rw [← htoSub]
      exact hy
    rcases hmemT_all y hy_adj with ⟨_, hyM⟩
    exact hyM
  have hli : LinearIndependent (cycloField m) v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top
      (by rw [Fintype.card_fin, hfin_rel])
  let cF : Fin d → cycloField m := fun j => ⟨c j, hc j⟩
  have hsumK : ∑ j : Fin d, cF j • v j = 0 := by
    apply Subtype.ext
    change ((∑ j : Fin d, cF j • v j : cycloField k) : ℂ) = 0
    have hval : ((∑ j : Fin d, cF j • v j : cycloField k) : ℂ) =
        ∑ j : Fin d, c j * ζ2 ^ (j : ℕ) := by
      simp only [AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_mul, Algebra.smul_def]
      refine Finset.sum_congr rfl fun j _ => rfl
    rw [hval, hsum]
  intro j
  have hj0 : cF j = 0 := Fintype.linearIndependent_iff.mp hli cF hsumK j
  exact congrArg Subtype.val hj0

private lemma two_dvd_of_pi_dvd_cycloRing_odd {a m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hodd : Odd m) {x : ℂ} (hx : x ∈ cycloRing m)
    (hpi : ∃ y ∈ cycloRing (2 ^ a * m), x = (1 - primRoot (2 ^ a)) * y) :
    ∃ c ∈ cycloRing m, x = 2 * c := by
  let d := 2 ^ (a - 1)
  let ζ2 := primRoot (2 ^ a)
  have hd_ge2 : 2 ≤ d := by
    dsimp [d]
    have : 1 ≤ a - 1 := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) this
  have hd_pos : 0 < d := by omega
  rcases hpi with ⟨y, hy, hxy⟩
  rcases exists_cycloRing_basis_expansion (by omega : 1 ≤ a) hm hodd hy with ⟨c, hc, rfl⟩
  let idx0 : Fin d := ⟨0, hd_pos⟩
  let idxLast : Fin d := ⟨d - 1, by omega⟩
  let coeff : Fin d → ℂ := fun j =>
    if h : j.1 = 0 then c idx0 + c idxLast - x
    else c j - c ⟨j.1 - 1, by omega⟩
  have hcoeff_mem : ∀ j : Fin d, coeff j ∈ cycloField m := by
    intro j
    dsimp [coeff]
    split_ifs
    · exact mem_cycloField_of_mem_cycloRing (sub_mem (add_mem (hc idx0) (hc idxLast)) hx)
    · exact mem_cycloField_of_mem_cycloRing (sub_mem (hc j) (hc ⟨j.1 - 1, by omega⟩))
  have hsum_zero : ∑ j : Fin d, coeff j * ζ2 ^ (j : ℕ) = 0 := by
    have hsplit : ∀ f : Fin d → ℂ,
        ∑ j : Fin d, f j = f idx0 + ∑ j ∈ Finset.univ.erase idx0, f j := fun f =>
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ idx0)).symm
    have hshift :
        ∑ j ∈ Finset.univ.erase idx0, c ⟨j.1 - 1, by omega⟩ * ζ2 ^ (j : ℕ) =
          ∑ j ∈ Finset.univ.erase idxLast, c j * ζ2 ^ (j.1 + 1) := by
      refine Finset.sum_bij
        (fun (j : Fin d) (_ : j ∈ Finset.univ.erase idx0) => (⟨j.1 - 1, by omega⟩ : Fin d))
        ?_ ?_ ?_ ?_
      · intro j hj
        have hj0 : j.1 ≠ 0 := by
          intro h0
          exact (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have : j.1 - 1 = d - 1 := congrArg Fin.val heq
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        have hj₁0 : j₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj₁).1 (Fin.ext h0)
        have hj₂0 : j₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj₂).1 (Fin.ext h0)
        have hval : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro b hb
        have hblast : b.1 ≠ d - 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        refine ⟨⟨b.1 + 1, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h0
          have : b.1 + 1 = 0 := congrArg Fin.val h0
          omega
        · exact Fin.ext (by simp)
      · intro j hj
        have hj0 : j.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        have hsub : j.1 - 1 + 1 = j.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
        simp [hsub]
    have hmul_sum :
        ζ2 * ∑ j : Fin d, c j * ζ2 ^ (j : ℕ) =
          (∑ j ∈ Finset.univ.erase idxLast, c j * ζ2 ^ (j.1 + 1)) - c idxLast := by
      rw [Finset.mul_sum]
      have hterm_eq : ∀ j : Fin d, ζ2 * (c j * ζ2 ^ (j : ℕ)) = c j * ζ2 ^ (j.1 + 1) := by
        intro j
        rw [pow_succ]
        ring
      rw [Finset.sum_congr rfl fun j _ => hterm_eq j,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ idxLast)]
      have hlast : c idxLast * ζ2 ^ (idxLast.1 + 1) = -c idxLast := by
        have hidx : idxLast.1 + 1 = d := Nat.sub_add_cancel hd_pos
        rw [hidx, primRoot_two_pow_half (by omega : 1 ≤ a)]
        ring
      rw [hlast]
      ring
    rw [hsplit]
    have h0_term : coeff idx0 * ζ2 ^ (idx0 : ℕ) = c idx0 + c idxLast - x := by
      simp [coeff, idx0]
    have hrest :
        ∑ j ∈ Finset.univ.erase idx0, coeff j * ζ2 ^ (j : ℕ) =
          (∑ j ∈ Finset.univ.erase idx0, c j * ζ2 ^ (j : ℕ)) -
            ∑ j ∈ Finset.univ.erase idx0, c ⟨j.1 - 1, by omega⟩ * ζ2 ^ (j : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      dsimp only [coeff]
      rw [dif_neg hj0, sub_mul]
    rw [h0_term, hrest, hshift]
    have hsum_c : (c idx0) + ∑ j ∈ Finset.univ.erase idx0, c j * ζ2 ^ (j : ℕ) =
        ∑ j : Fin d, c j * ζ2 ^ (j : ℕ) := by
      have := hsplit (fun j : Fin d => c j * ζ2 ^ (j : ℕ))
      simp only [idx0, pow_zero, mul_one] at this
      exact this.symm
    have h1 : (1 - ζ2) * (∑ j : Fin d, c j * ζ2 ^ (j : ℕ)) =
        (∑ j : Fin d, c j * ζ2 ^ (j : ℕ)) - ζ2 * (∑ j : Fin d, c j * ζ2 ^ (j : ℕ)) := by ring
    linear_combination hsum_c + hmul_sum - h1 - hxy
  have hcoeff_zero : ∀ j : Fin d, coeff j = 0 :=
    linearIndependent_primRoot_two_pow_over_cycloField (by omega : 1 ≤ a) hm hodd
      hcoeff_mem hsum_zero
  have hconst : ∀ n (hn : n < d), c ⟨n, hn⟩ = c idx0 := by
    intro n
    induction n with
    | zero =>
      intro _
      rfl
    | succ n ih =>
      intro hn
      have hstep : coeff ⟨n + 1, hn⟩ = 0 := hcoeff_zero ⟨n + 1, hn⟩
      simp only [coeff, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hstep
      rw [sub_eq_zero.mp hstep, ih (by omega)]
  have hlast_eq : c idxLast = c idx0 := hconst (d - 1) (by omega)
  have h0_eq : c idx0 + c idxLast - x = 0 := by
    simpa [coeff, idx0] using hcoeff_zero idx0
  refine ⟨c idx0, hc idx0, ?_⟩
  linear_combination -h0_eq + hlast_eq

private lemma pi_dvd_of_pi_dvd_normSq {a m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hodd : Odd m) (hneg : NegOneInTwoSubgroup m) {γ : ℂ} (hγ : γ ∈ cycloRing (2 ^ a * m))
    (hpi : ∃ η ∈ cycloRing (2 ^ a * m), γ * star γ = (1 - primRoot (2 ^ a)) * η) :
    ∃ γ' ∈ cycloRing (2 ^ a * m), γ = (1 - primRoot (2 ^ a)) * γ' := by
  let k := 2 ^ a * m
  let d := 2 ^ (a - 1)
  let ζ2 := primRoot (2 ^ a)
  let π := 1 - ζ2
  have h2a_pos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have hk_pos : 0 < k := Nat.mul_pos h2a_pos hm
  have hζ2_mem : ζ2 ∈ cycloRing k :=
    cycloRing_le_of_dvd h2a_pos hk_pos (dvd_mul_right (2 ^ a) m) (primRoot_mem_cycloRing (2 ^ a))
  have hπ_mem : π ∈ cycloRing k := sub_mem (one_mem _) hζ2_mem
  have hle : cycloRing m ≤ cycloRing k := cycloRing_le_of_dvd hm hk_pos (dvd_mul_left m (2 ^ a))
  rcases hpi with ⟨η, hη, hγη⟩
  -- Split `γ = γ₀ + π * γ₁` with `γ₀ ∈ cycloRing m`, `γ₁ ∈ cycloRing k`.
  rcases exists_cycloRing_basis_expansion (by omega : 1 ≤ a) hm hodd hγ with ⟨c, hc, hγ_eq⟩
  let γ₀ : ℂ := ∑ j : Fin d, c j
  let γ₁ : ℂ := -(∑ j : Fin d, c j * ∑ t ∈ Finset.range (j : ℕ), ζ2 ^ t)
  have hγ₀_mem : γ₀ ∈ cycloRing m := sum_mem fun j _ => hc j
  have hγ₁_mem : γ₁ ∈ cycloRing k :=
    neg_mem (sum_mem fun j _ => mul_mem (hle (hc j)) (sum_mem fun t _ => pow_mem hζ2_mem t))
  have hγ_split : γ = γ₀ + π * γ₁ := by
    rw [hγ_eq]
    dsimp [γ₀, γ₁]
    rw [mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hg := geom_sum_one_sub ζ2 (j : ℕ)
    calc
      c j * ζ2 ^ (j : ℕ) = c j - c j * (1 - ζ2 ^ (j : ℕ)) := by ring
      _ = c j - c j * (π * ∑ t ∈ Finset.range (j : ℕ), ζ2 ^ t) := by rw [← hg]
      _ = c j - π * (c j * ∑ t ∈ Finset.range (j : ℕ), ζ2 ^ t) := by ring
  have hstar_π : star π = (-star ζ2) * π := by
    change star (1 - ζ2) = (-star ζ2) * (1 - ζ2)
    rw [star_sub, star_one]
    have hmul : star ζ2 * ζ2 = 1 := star_mul_eq_one_of_pow_eq_one h2a_pos (primRoot_pow h2a_pos.ne')
    linear_combination hmul.symm
  have hnegStar_mem : -star ζ2 ∈ cycloRing k := neg_mem (star_mem_cycloRing hk_pos hζ2_mem)
  let rest : ℂ := γ₁ * star γ₀ + γ₀ * (-star ζ2) * star γ₁ + π * γ₁ * (-star ζ2) * star γ₁
  have hrest_mem : rest ∈ cycloRing k := by
    have hγ₀_k : γ₀ ∈ cycloRing k := hle hγ₀_mem
    have hsγ₀_k : star γ₀ ∈ cycloRing k := star_mem_cycloRing hk_pos hγ₀_k
    have hsγ₁_k : star γ₁ ∈ cycloRing k := star_mem_cycloRing hk_pos hγ₁_mem
    exact add_mem (add_mem (mul_mem hγ₁_mem hsγ₀_k)
      (mul_mem (mul_mem hγ₀_k hnegStar_mem) hsγ₁_k))
      (mul_mem (mul_mem (mul_mem hπ_mem hγ₁_mem) hnegStar_mem) hsγ₁_k)
  have hnorm_expand : γ * star γ = γ₀ * star γ₀ + π * rest := by
    rw [hγ_split, star_add, star_mul, hstar_π]
    dsimp [rest]
    ring
  have hpi_γ₀ : ∃ y ∈ cycloRing k, γ₀ * star γ₀ = π * y := by
    refine ⟨η - rest, sub_mem hη hrest_mem, ?_⟩
    linear_combination hγη - hnorm_expand
  have h2_γ₀ : ∃ μ ∈ cycloRing m, γ₀ * star γ₀ = 2 * μ :=
    two_dvd_of_pi_dvd_cycloRing_odd ha hm hodd
      (mul_mem hγ₀_mem (star_mem_cycloRing hm hγ₀_mem)) hpi_γ₀
  rcases two_dvd_of_two_dvd_normSq_odd hm hodd hneg hγ₀_mem h2_γ₀ with ⟨δ, hδ, hγ₀_eq⟩
  rcases two_eq_pi_pow_mul_unit ha hm with ⟨u2, hu2_unit, h2_eq⟩
  have hd_pos : 1 ≤ d := Nat.one_le_pow _ _ (by norm_num)
  have h2_pi : (2 : ℂ) = π * (π ^ (d - 1) * u2) := by
    rw [h2_eq]
    have hpow : π ^ d = π * π ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    rw [hpow]
    ring
  refine ⟨π ^ (d - 1) * u2 * δ + γ₁,
    add_mem (mul_mem (mul_mem (pow_mem hπ_mem _) hu2_unit.1) (hle hδ)) hγ₁_mem, ?_⟩
  rw [hγ_split, hγ₀_eq, h2_pi]
  ring

/-- For `k = 2^a * m` with `a ≥ 2`, `m > 0` odd, and `-1 ∈ ⟨2⟩ (mod m)`, every element
`β ∈ ℤ[ζ_k]` with `β * star β = 2` has the standard form `β = (1 + I) * w` with `w ^ k = 1`. -/
theorem norm_two_eq_one_add_I_mul_root_of_dvd_four {a m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hodd : Odd m) (hneg : NegOneInTwoSubgroup m) {β : ℂ} (hβ : β ∈ cycloRing (2 ^ a * m))
    (hnorm : β * star β = 2) :
    ∃ w : ℂ, w ^ (2 ^ a * m) = 1 ∧ β = (1 + Complex.I) * w := by
  let k := 2 ^ a * m
  let d := 2 ^ (a - 1)
  let d' := 2 ^ (a - 2)
  let ζ2 := primRoot (2 ^ a)
  let π := 1 - ζ2
  have h2a_pos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have hk_pos : 0 < k := Nat.mul_pos h2a_pos hm
  have h2d' : 2 * d' = d := by
    dsimp [d, d']
    rw [mul_comm, ← pow_succ]
    congr 1
    omega
  have hζ2_mem : ζ2 ∈ cycloRing k :=
    cycloRing_le_of_dvd h2a_pos hk_pos (dvd_mul_right (2 ^ a) m) (primRoot_mem_cycloRing (2 ^ a))
  have hπ_mem : π ∈ cycloRing k := sub_mem (one_mem _) hζ2_mem
  have hπ_ne : π ≠ 0 := by
    intro h0
    have h1 : ζ2 = 1 := (sub_eq_zero.mp h0).symm
    have hhalf : ζ2 ^ d = -1 := primRoot_two_pow_half (by omega : 1 ≤ a)
    rw [h1, one_pow] at hhalf
    norm_num at hhalf
  have hstar_π : star π = (-star ζ2) * π := by
    change star (1 - ζ2) = (-star ζ2) * (1 - ζ2)
    rw [star_sub, star_one]
    have hmul : star ζ2 * ζ2 = 1 := star_mul_eq_one_of_pow_eq_one h2a_pos (primRoot_pow h2a_pos.ne')
    linear_combination hmul.symm
  rcases two_eq_pi_pow_mul_unit ha hm with ⟨u2, hu2_unit, h2_eq⟩
  have hstep : ∀ t : ℕ, t ≤ d' → ∃ γ ∈ cycloRing k, β = π ^ t * γ := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨β, hβ, by simp⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨γ, hγ, hβγ⟩
      have hmul_cancel : (-star ζ2) ^ t * (γ * star γ) = π ^ (d - 2 * t) * u2 := by
        apply mul_left_cancel₀ (pow_ne_zero (2 * t) hπ_ne)
        have hLHS : π ^ (2 * t) * ((-star ζ2) ^ t * (γ * star γ)) = β * star β := by
          rw [hβγ, star_mul, star_pow, hstar_π, mul_pow]
          have hpow2 : π ^ (2 * t) = π ^ t * π ^ t := by rw [← pow_add, two_mul]
          rw [hpow2]
          ring
        have hRHS : π ^ (2 * t) * (π ^ (d - 2 * t) * u2) = 2 := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : 2 * t ≤ d), ← h2_eq]
        rw [hLHS, hRHS, hnorm]
      have hγ_norm : γ * star γ = (-ζ2) ^ t * π ^ (d - 2 * t) * u2 := by
        have hinv : (-ζ2) ^ t * (-star ζ2) ^ t = 1 := by
          rw [← mul_pow]
          have h1 : (-ζ2) * (-star ζ2) = 1 := by
            rw [neg_mul_neg]
            exact mul_star_eq_one_of_pow_eq_one h2a_pos (primRoot_pow h2a_pos.ne')
          rw [h1, one_pow]
        calc
          γ * star γ = ((-ζ2) ^ t * (-star ζ2) ^ t) * (γ * star γ) := by rw [hinv, one_mul]
          _ = (-ζ2) ^ t * ((-star ζ2) ^ t * (γ * star γ)) := by ring
          _ = (-ζ2) ^ t * (π ^ (d - 2 * t) * u2) := by rw [hmul_cancel]
          _ = (-ζ2) ^ t * π ^ (d - 2 * t) * u2 := by ring
      have hrem_pos : 1 ≤ d - 2 * t := by omega
      have hpi_dvd : ∃ η ∈ cycloRing k, γ * star γ = π * η := by
        refine ⟨(-ζ2) ^ t * π ^ (d - 2 * t - 1) * u2,
          mul_mem (mul_mem (pow_mem (neg_mem hζ2_mem) t) (pow_mem hπ_mem _)) hu2_unit.1, ?_⟩
        rw [hγ_norm]
        have hpow : π ^ (d - 2 * t) = π * π ^ (d - 2 * t - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hrem_pos]
        rw [hpow]
        ring
      rcases pi_dvd_of_pi_dvd_normSq ha hm hodd hneg hγ hpi_dvd with ⟨γ', hγ', hγγ'⟩
      refine ⟨γ', hγ', ?_⟩
      rw [hβγ, hγγ', pow_succ]
      ring
  rcases hstep d' le_rfl with ⟨γ, hγ, hβγ⟩
  rcases one_add_I_eq_pi_pow_mul_unit ha hm with ⟨u1, ⟨_, u1_inv, hu1_inv_mem, hu1_mul⟩, h1I_eq⟩
  let w : ℂ := u1_inv * γ
  have hw_mem : w ∈ cycloRing k := mul_mem hu1_inv_mem hγ
  have hβw : β = (1 + Complex.I) * w := by
    rw [h1I_eq, hβγ]
    dsimp [w]
    calc
      π ^ d' * γ = π ^ d' * ((u1 * u1_inv) * γ) := by rw [hu1_mul, one_mul]
      _ = π ^ d' * u1 * (u1_inv * γ) := by ring
  have hw_norm : w * star w = 1 := by
    have h2w : 2 * (w * star w) = 2 := by
      have h1I_norm : (1 + Complex.I) * star (1 + Complex.I) = 2 := by
        rw [star_add, star_one, Complex.star_def, Complex.conj_I]
        linear_combination -Complex.I_sq
      calc
        2 * (w * star w) = ((1 + Complex.I) * star (1 + Complex.I)) * (w * star w) := by
              rw [h1I_norm]
        _ = ((1 + Complex.I) * w) * star ((1 + Complex.I) * w) := by
              rw [star_mul (1 + Complex.I) w]
              ring
        _ = β * star β := by rw [← hβw]
        _ = 2 := hnorm
    linear_combination h2w / 2
  have hk_even : Even k := by
    refine ⟨2 ^ (a - 1) * m, ?_⟩
    dsimp [k]
    have h2 : 2 ^ a = 2 ^ (a - 1) + 2 ^ (a - 1) := by
      rw [← two_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    rw [h2, add_mul]
  have hw_pow : w ^ k = 1 := (kronecker_cycloRing hk_pos hw_mem hw_norm).1 hk_even
  exact ⟨w, hw_pow, hβw⟩

/-! ## Prime-power reduction theorems -/

private lemma eval_one_cyclotomic_prime_pow_zmod {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    (((Polynomial.cyclotomic (p ^ e) ℤ).eval 1 : ℤ) : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have heval : (Polynomial.cyclotomic (p ^ (k + 1)) ℤ).eval 1 = (p : ℤ) := by
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
    simp [Polynomial.eval_finsetSum]
  rw [heval]
  exact_mod_cast ZMod.natCast_self p

private noncomputable def evalOneModPrimePow (p e : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e) :
    cycloRing (p ^ e) →+* ZMod p := by
  have hn : 0 < p ^ e := pow_pos hp.pos e
  have hwd : ∀ {P Q : Polynomial ℤ},
      Polynomial.aeval (primRoot (p ^ e)) P = Polynomial.aeval (primRoot (p ^ e)) Q →
        ((P.eval 1 : ℤ) : ZMod p) = ((Q.eval 1 : ℤ) : ZMod p) := by
    intro P Q hPQ
    have h0 : Polynomial.aeval (primRoot (p ^ e)) (P - Q) = 0 := by
      rw [map_sub, hPQ, sub_self]
    rcases cyclotomic_dvd_of_aeval_primRoot_eq_zero hn h0 with ⟨T, hT⟩
    have hsub : (((P - Q).eval 1 : ℤ) : ZMod p) = 0 := by
      rw [hT, Polynomial.eval_mul, Int.cast_mul, eval_one_cyclotomic_prime_pow_zmod hp he, zero_mul]
    rw [Polynomial.eval_sub, Int.cast_sub, sub_eq_zero] at hsub
    exact hsub
  let polyOf : cycloRing (p ^ e) → Polynomial ℤ :=
    fun z => Classical.choose (exists_poly_aeval_of_mem_cycloRing z.2)
  have hpolyOf : ∀ z : cycloRing (p ^ e), Polynomial.aeval (primRoot (p ^ e)) (polyOf z) = z :=
    fun z => Classical.choose_spec (exists_poly_aeval_of_mem_cycloRing z.2)
  refine
    { toFun := fun z => (((polyOf z).eval 1 : ℤ) : ZMod p)
      map_one' := by
        have h : Polynomial.aeval (primRoot (p ^ e)) (polyOf 1) =
            Polynomial.aeval (primRoot (p ^ e)) (1 : Polynomial ℤ) := by
          rw [hpolyOf 1, map_one]; rfl
        simpa using hwd h
      map_zero' := by
        have h : Polynomial.aeval (primRoot (p ^ e)) (polyOf 0) =
            Polynomial.aeval (primRoot (p ^ e)) (0 : Polynomial ℤ) := by
          rw [hpolyOf 0, map_zero]; rfl
        simpa using hwd h
      map_add' := fun x y => by
        have h : Polynomial.aeval (primRoot (p ^ e)) (polyOf (x + y)) =
            Polynomial.aeval (primRoot (p ^ e)) (polyOf x + polyOf y) := by
          rw [hpolyOf (x + y), map_add, hpolyOf x, hpolyOf y]; rfl
        simpa using hwd h
      map_mul' := fun x y => by
        have h : Polynomial.aeval (primRoot (p ^ e)) (polyOf (x * y)) =
            Polynomial.aeval (primRoot (p ^ e)) (polyOf x * polyOf y) := by
          rw [hpolyOf (x * y), map_mul, hpolyOf x, hpolyOf y]; rfl
        simpa using hwd h }

private lemma evalOneModPrimePow_primRoot {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    evalOneModPrimePow p e hp he ⟨primRoot (p ^ e), primRoot_mem_cycloRing (p ^ e)⟩ = 1 := by
  have hn : 0 < p ^ e := pow_pos hp.pos e
  unfold evalOneModPrimePow
  dsimp
  have hspec := Classical.choose_spec
    (exists_poly_aeval_of_mem_cycloRing (primRoot_mem_cycloRing (p ^ e)))
  have h0 : Polynomial.aeval (primRoot (p ^ e))
      (Classical.choose (exists_poly_aeval_of_mem_cycloRing (primRoot_mem_cycloRing (p ^ e))) - X) = 0 := by
    rw [map_sub, hspec, Polynomial.aeval_X, sub_self]
  rcases cyclotomic_dvd_of_aeval_primRoot_eq_zero hn h0 with ⟨T, hT⟩
  have hsub : (((Classical.choose (exists_poly_aeval_of_mem_cycloRing
      (primRoot_mem_cycloRing (p ^ e))) - X).eval 1 : ℤ) : ZMod p) = 0 := by
    rw [hT, Polynomial.eval_mul, Int.cast_mul, eval_one_cyclotomic_prime_pow_zmod hp he, zero_mul]
  rw [Polynomial.eval_sub, Polynomial.eval_X, Int.cast_sub, Int.cast_one, sub_eq_zero] at hsub
  exact hsub

private lemma evalOneModPrimePow_of_pow_eq_one {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    {z : ℂ} (hz : z ^ (p ^ e) = 1) :
    evalOneModPrimePow p e hp he ⟨z, pow_eq_one_mem_cycloRing (pow_pos hp.pos e) hz⟩ = 1 := by
  have hn : 0 < p ^ e := pow_pos hp.pos e
  rcases (pow_eq_one_iff_exists_primRoot_pow hn z).mp hz with ⟨r, _, rfl⟩
  have heq : (⟨primRoot (p ^ e) ^ r, pow_eq_one_mem_cycloRing hn hz⟩ : cycloRing (p ^ e)) =
      (⟨primRoot (p ^ e), primRoot_mem_cycloRing (p ^ e)⟩ : cycloRing (p ^ e)) ^ r := by
    apply Subtype.ext
    rfl
  rw [heq, map_pow, evalOneModPrimePow_primRoot hp he, one_pow]

private lemma paf_mem_cycloRing {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) {A : ZMod ℓ → ℂ}
    (hA : IsKary k A) (s : ZMod ℓ) : paf A s ∈ cycloRing k := by
  unfold paf
  exact sum_mem fun j _ =>
    mul_mem (pow_eq_one_mem_cycloRing hk (hA j))
      (pow_eq_one_mem_cycloRing hk (star_pow_eq_one (hA (j + s))))

private lemma evalOneModPrimePow_seqSum {p e ℓ : ℕ} [NeZero ℓ] (hp : Nat.Prime p) (he : 1 ≤ e)
    {A : ZMod ℓ → ℂ} (hA : IsKary (p ^ e) A) :
    evalOneModPrimePow p e hp he
      ⟨seqSum A, seqSum_mem_cycloRing (pow_pos hp.pos e) hA⟩ = (ℓ : ZMod p) := by
  have hn : 0 < p ^ e := pow_pos hp.pos e
  have hsum : (⟨seqSum A, seqSum_mem_cycloRing hn hA⟩ : cycloRing (p ^ e)) =
      ∑ j : ZMod ℓ, (⟨A j, pow_eq_one_mem_cycloRing hn (hA j)⟩ : cycloRing (p ^ e)) := by
    apply Subtype.ext
    simp [seqSum]
  rw [hsum, map_sum]
  have hterm : ∀ j : ZMod ℓ,
      evalOneModPrimePow p e hp he ⟨A j, pow_eq_one_mem_cycloRing hn (hA j)⟩ = 1 :=
    fun j => evalOneModPrimePow_of_pow_eq_one hp he (hA j)
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp [ZMod.card]

private lemma evalOneModPrimePow_paf {p e ℓ : ℕ} [NeZero ℓ] (hp : Nat.Prime p) (he : 1 ≤ e)
    {A : ZMod ℓ → ℂ} (hA : IsKary (p ^ e) A) (s : ZMod ℓ) :
    evalOneModPrimePow p e hp he
      ⟨paf A s, paf_mem_cycloRing (pow_pos hp.pos e) hA s⟩ = (ℓ : ZMod p) := by
  have hn : 0 < p ^ e := pow_pos hp.pos e
  have hsum : (⟨paf A s, paf_mem_cycloRing hn hA s⟩ : cycloRing (p ^ e)) =
      ∑ j : ZMod ℓ, (⟨A j, pow_eq_one_mem_cycloRing hn (hA j)⟩ : cycloRing (p ^ e)) *
        (⟨star (A (j + s)), pow_eq_one_mem_cycloRing hn (star_pow_eq_one (hA (j + s)))⟩ :
          cycloRing (p ^ e)) := by
    apply Subtype.ext
    simp [paf]
  rw [hsum, map_sum]
  have hterm : ∀ j : ZMod ℓ,
      evalOneModPrimePow p e hp he
        ((⟨A j, pow_eq_one_mem_cycloRing hn (hA j)⟩ : cycloRing (p ^ e)) *
          ⟨star (A (j + s)), pow_eq_one_mem_cycloRing hn (star_pow_eq_one (hA (j + s)))⟩) = 1 := by
    intro j
    rw [map_mul, evalOneModPrimePow_of_pow_eq_one hp he (hA j),
        evalOneModPrimePow_of_pow_eq_one hp he (star_pow_eq_one (hA (j + s))), mul_one]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp [ZMod.card]

/-- For an odd prime power `p ^ e` (`e ≥ 1`), any `(p ^ e)`-ary Legendre pair of length `ℓ ≥ 2`
satisfies `p ∣ ℓ + 1`. -/
theorem odd_prime_pow_length_congr {p e ℓ : ℕ} [NeZero ℓ] (hp : Nat.Prime p) (hpOdd : Odd p)
    (he : 1 ≤ e) {A B : ZMod ℓ → ℂ} (hLP : IsKaryLegendrePair (p ^ e) A B) (hℓ : 2 ≤ ℓ) :
    p ∣ (ℓ + 1) := by
  have hn : 0 < p ^ e := pow_pos hp.pos e
  have h1ne0 : (1 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 1 := (ZMod.natCast_eq_zero_iff 1 ℓ).mp (by simpa using h0)
    have : ℓ ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hpaf_eq :
      (⟨paf A 1, paf_mem_cycloRing hn hLP.1 1⟩ : cycloRing (p ^ e)) +
        ⟨paf B 1, paf_mem_cycloRing hn hLP.2.1 1⟩ = (-2 : cycloRing (p ^ e)) := by
    apply Subtype.ext
    change paf A 1 + paf B 1 = -2
    exact hLP.2.2 1 h1ne0
  have hψ := congrArg (evalOneModPrimePow p e hp he) hpaf_eq
  rw [map_add, map_neg, map_ofNat, evalOneModPrimePow_paf hp he hLP.1 1,
      evalOneModPrimePow_paf hp he hLP.2.1 1] at hψ
  have h2l : ((2 * (ℓ + 1) : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination hψ
  have hdvd : p ∣ 2 * (ℓ + 1) := (ZMod.natCast_eq_zero_iff (2 * (ℓ + 1)) p).mp h2l
  rcases hp.dvd_mul.mp hdvd with hp2 | hpℓ
  · exfalso
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with rfl | rfl
    · exact hp.ne_one rfl
    · exact (Nat.not_even_iff_odd.mpr hpOdd) even_two
  · exact hpℓ

/-- For an odd prime power `p ^ e` (`e ≥ 1`), both sequence sums of any `(p ^ e)`-ary Legendre pair
of length `ℓ ≥ 2` are negatives of `(p ^ e)`-th roots of unity. -/
theorem odd_prime_pow_seqSum_neg_root {p e ℓ : ℕ} [NeZero ℓ] (hp : Nat.Prime p) (hpOdd : Odd p)
    (he : 1 ≤ e) {A B : ZMod ℓ → ℂ} (hLP : IsKaryLegendrePair (p ^ e) A B) (hℓ : 2 ≤ ℓ) :
    (∃ u : ℂ, u ^ (p ^ e) = 1 ∧ seqSum A = -u) ∧
    (∃ v : ℂ, v ^ (p ^ e) = 1 ∧ seqSum B = -v) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 0 < p ^ e := pow_pos hp.pos e
  have hdvd : p ∣ (ℓ + 1) := odd_prime_pow_length_congr hp hpOdd he hLP hℓ
  have hℓmod : (ℓ : ZMod p) = -1 := by
    have h0 : ((ℓ + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (ℓ + 1) p).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hψA : evalOneModPrimePow p e hp he ⟨seqSum A, seqSum_mem_cycloRing hn hLP.1⟩ = -1 := by
    rw [evalOneModPrimePow_seqSum hp he hLP.1, hℓmod]
  have hψB : evalOneModPrimePow p e hp he ⟨seqSum B, seqSum_mem_cycloRing hn hLP.2.1⟩ = -1 := by
    rw [evalOneModPrimePow_seqSum hp he hLP.2.1, hℓmod]
  have hneg1_ne0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hA_ne0 : seqSum A ≠ 0 := by
    intro h0
    have hsub : (⟨seqSum A, seqSum_mem_cycloRing hn hLP.1⟩ : cycloRing (p ^ e)) = 0 :=
      Subtype.ext h0
    rw [hsub, map_zero] at hψA
    exact hneg1_ne0 hψA.symm
  have hB_ne0 : seqSum B ≠ 0 := by
    intro h0
    have hsub : (⟨seqSum B, seqSum_mem_cycloRing hn hLP.2.1⟩ : cycloRing (p ^ e)) = 0 :=
      Subtype.ext h0
    rw [hsub, map_zero] at hψB
    exact hneg1_ne0 hψB.symm
  have hnormAB : seqSum A * star (seqSum A) = 1 ∧ seqSum B * star (seqSum B) = 1 := by
    rcases normSq_seqSum_cases hn hLP with ⟨h0, _⟩ | h11 | ⟨_, h0⟩
    · exact absurd h0 hA_ne0
    · exact h11
    · exact absurd h0 hB_ne0
  have hsingle : ∀ (C : ZMod ℓ → ℂ) (hC : IsKary (p ^ e) C),
      seqSum C * star (seqSum C) = 1 →
      evalOneModPrimePow p e hp he ⟨seqSum C, seqSum_mem_cycloRing hn hC⟩ = -1 →
      ∃ u : ℂ, u ^ (p ^ e) = 1 ∧ seqSum C = -u := by
    intro C hC hnormC hψC
    have hodd_n : Odd (p ^ e) := hpOdd.pow
    have h2n : seqSum C ^ (2 * p ^ e) = 1 :=
      (kronecker_cycloRing hn (seqSum_mem_cycloRing hn hC) hnormC).2 hodd_n
    have hsq : (seqSum C ^ (p ^ e)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2n]
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · exfalso
      have h1 : evalOneModPrimePow p e hp he ⟨seqSum C, seqSum_mem_cycloRing hn hC⟩ = 1 :=
        evalOneModPrimePow_of_pow_eq_one hp he hpos
      rw [h1] at hψC
      have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination hψC
      have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with rfl | rfl
      · exact hp.ne_one rfl
      · exact (Nat.not_even_iff_odd.mpr hpOdd) even_two
    · refine ⟨-seqSum C, ?_, by ring⟩
      calc
        (-seqSum C) ^ (p ^ e) = (-1 : ℂ) ^ (p ^ e) * seqSum C ^ (p ^ e) := by
              rw [← mul_pow, neg_one_mul]
        _ = (-1 : ℂ) * (-1 : ℂ) := by rw [hodd_n.neg_one_pow, hneg]
        _ = 1 := by ring
  exact ⟨hsingle A hLP.1 hnormAB.1 hψA, hsingle B hLP.2.1 hnormAB.2 hψB⟩

/-- Dichotomy for `(2 ^ a)`-ary Legendre pairs (`a ≥ 1`): odd length forces both sequence sums to
be `(2 ^ a)`-th roots of unity, while even length forces `a ≥ 2` and one sum to be `0` and the
other to be `(1 + I) * w` with `w ^ (2 ^ a) = 1`. -/
theorem two_pow_seqSum_cases {a ℓ : ℕ} [NeZero ℓ] (ha : 1 ≤ a) {A B : ZMod ℓ → ℂ}
    (hLP : IsKaryLegendrePair (2 ^ a) A B) :
    (Odd ℓ → seqSum A ^ (2 ^ a) = 1 ∧ seqSum B ^ (2 ^ a) = 1) ∧
    (Even ℓ → 2 ≤ a ∧
      ((seqSum A = 0 ∧ ∃ w : ℂ, w ^ (2 ^ a) = 1 ∧ seqSum B = (1 + Complex.I) * w) ∨
       (seqSum B = 0 ∧ ∃ w : ℂ, w ^ (2 ^ a) = 1 ∧ seqSum A = (1 + Complex.I) * w))) := by
  have hn : 0 < 2 ^ a := pow_pos (by norm_num) a
  have heven_n : Even (2 ^ a) := by
    refine ⟨2 ^ (a - 1), ?_⟩
    rw [← two_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel ha]
  let ψ := evalOneModPrimePow 2 a Nat.prime_two ha
  have hψA : ψ ⟨seqSum A, seqSum_mem_cycloRing hn hLP.1⟩ = (ℓ : ZMod 2) :=
    evalOneModPrimePow_seqSum Nat.prime_two ha hLP.1
  have hψB : ψ ⟨seqSum B, seqSum_mem_cycloRing hn hLP.2.1⟩ = (ℓ : ZMod 2) :=
    evalOneModPrimePow_seqSum Nat.prime_two ha hLP.2.1
  constructor
  · intro hoddℓ
    have hℓ1 : (ℓ : ZMod 2) = 1 := by
      rcases hoddℓ with ⟨t, rfl⟩
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [h2]
    have hA_ne0 : seqSum A ≠ 0 := by
      intro h0
      have hsub : (⟨seqSum A, seqSum_mem_cycloRing hn hLP.1⟩ : cycloRing (2 ^ a)) = 0 :=
        Subtype.ext h0
      rw [hsub, map_zero, hℓ1] at hψA
      exact zero_ne_one hψA
    have hB_ne0 : seqSum B ≠ 0 := by
      intro h0
      have hsub : (⟨seqSum B, seqSum_mem_cycloRing hn hLP.2.1⟩ : cycloRing (2 ^ a)) = 0 :=
        Subtype.ext h0
      rw [hsub, map_zero, hℓ1] at hψB
      exact zero_ne_one hψB
    rcases normSq_seqSum_cases hn hLP with ⟨h0, _⟩ | ⟨hA1, hB1⟩ | ⟨_, h0⟩
    · exact absurd h0 hA_ne0
    · exact ⟨(kronecker_cycloRing hn (seqSum_mem_cycloRing hn hLP.1) hA1).1 heven_n,
             (kronecker_cycloRing hn (seqSum_mem_cycloRing hn hLP.2.1) hB1).1 heven_n⟩
    · exact absurd h0 hB_ne0
  · intro hevenℓ
    have hℓ0 : (ℓ : ZMod 2) = 0 := by
      rcases hevenℓ with ⟨t, rfl⟩
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [← two_mul, h2]
    have hA_not1 : seqSum A * star (seqSum A) ≠ 1 := by
      intro h1
      have hsub :
          (⟨seqSum A, seqSum_mem_cycloRing hn hLP.1⟩ : cycloRing (2 ^ a)) *
            ⟨star (seqSum A), star_mem_cycloRing hn (seqSum_mem_cycloRing hn hLP.1)⟩ = 1 :=
        Subtype.ext h1
      have hmap := congrArg ψ hsub
      rw [map_mul, map_one, hψA, hℓ0, zero_mul] at hmap
      exact zero_ne_one hmap
    have hcases : (seqSum A = 0 ∧ seqSum B * star (seqSum B) = 2) ∨
        (seqSum B = 0 ∧ seqSum A * star (seqSum A) = 2) := by
      rcases normSq_seqSum_cases hn hLP with h02 | ⟨hA1, _⟩ | ⟨hA2, hB0⟩
      · exact Or.inl h02
      · exact absurd hA1 hA_not1
      · exact Or.inr ⟨hB0, hA2⟩
    have hneg1 : NegOneInTwoSubgroup 1 := ⟨0, Subsingleton.elim _ _⟩
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      subst ha1
      rcases hcases with ⟨_, hB2⟩ | ⟨_, hA2⟩
      · exact no_norm_two_of_two_mul_odd_negOneInTwoSubgroup (by norm_num : 0 < 1) odd_one hneg1
          (by simpa using seqSum_mem_cycloRing hn hLP.2.1) hB2
      · exact no_norm_two_of_two_mul_odd_negOneInTwoSubgroup (by norm_num : 0 < 1) odd_one hneg1
          (by simpa using seqSum_mem_cycloRing hn hLP.1) hA2
    refine ⟨ha2, ?_⟩
    rcases hcases with ⟨hA0, hB2⟩ | ⟨hB0, hA2⟩
    · left
      have hB_mem : seqSum B ∈ cycloRing (2 ^ a * 1) := by
        simpa using seqSum_mem_cycloRing hn hLP.2.1
      rcases norm_two_eq_one_add_I_mul_root_of_dvd_four ha2 (by norm_num : 0 < 1) odd_one hneg1
        hB_mem hB2 with ⟨w, hw, hBw⟩
      exact ⟨hA0, w, by simpa using hw, hBw⟩
    · right
      have hA_mem : seqSum A ∈ cycloRing (2 ^ a * 1) := by
        simpa using seqSum_mem_cycloRing hn hLP.1
      rcases norm_two_eq_one_add_I_mul_root_of_dvd_four ha2 (by norm_num : 0 < 1) odd_one hneg1
        hA_mem hA2 with ⟨w, hw, hAw⟩
      exact ⟨hB0, w, by simpa using hw, hAw⟩

/-! ## Nonstandard norm-`2` witnesses at `7 ∣ k` and `15 ∣ k` -/

private lemma not_eq_one_add_I_mul_root_of_fourth_pow_sum {β : ℂ}
    {q : ℚ} (hq_not_int : ¬ ∃ n : ℤ, (n : ℚ) = q)
    (hfourth : β ^ 4 + star β ^ 4 = ((-4 : ℚ) * q : ℂ)) :
    ∀ (n : ℕ) (w : ℂ), 0 < n → w ^ n = 1 → β ≠ (1 + Complex.I) * w := by
  intro n w hn hw hβw
  have h1I4 : (1 + Complex.I) ^ 4 = (-4 : ℂ) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
      _ = (1 + 2 * Complex.I + Complex.I ^ 2) ^ 2 := by ring
      _ = (2 * Complex.I) ^ 2 := by rw [hI2]; ring
      _ = 4 * Complex.I ^ 2 := by ring
      _ = -4 := by rw [hI2]; ring
  have h1mI4 : star (1 + Complex.I) ^ 4 = (-4 : ℂ) := by
    rw [← star_pow, h1I4]
    simp
  have hsum4 : w ^ 4 + star w ^ 4 = (q : ℂ) := by
    have h : (-4 : ℂ) * (w ^ 4 + star w ^ 4) = (-4 : ℂ) * (q : ℂ) := by
      calc
        (-4 : ℂ) * (w ^ 4 + star w ^ 4)
            = (1 + Complex.I) ^ 4 * w ^ 4 + star (1 + Complex.I) ^ 4 * star w ^ 4 := by
                rw [h1I4, h1mI4]; ring
        _ = ((1 + Complex.I) * w) ^ 4 + star ((1 + Complex.I) * w) ^ 4 := by
                rw [mul_pow, star_mul, mul_pow]
                ring
        _ = β ^ 4 + star β ^ 4 := by rw [← hβw]
        _ = (-4 : ℂ) * (q : ℂ) := by simpa using hfourth
    exact mul_left_cancel₀ (by norm_num : (-4 : ℂ) ≠ 0) h
  have hw4_mem : w ^ 4 ∈ cycloRing n :=
    pow_mem (pow_eq_one_mem_cycloRing hn hw) 4
  have hsw4_mem : star w ^ 4 ∈ cycloRing n :=
    pow_mem (star_mem_cycloRing hn (pow_eq_one_mem_cycloRing hn hw)) 4
  have hint : IsIntegral ℤ (q : ℂ) := by
    rw [← hsum4]
    exact isIntegral_of_mem_cycloRing hn (add_mem hw4_mem hsw4_mem)
  exact not_isIntegral_int_rat q hq_not_int hint

/-- Nonstandard norm-`2` witness for `7 ∣ k`: `β = ζ_7 + ζ_7^2 + ζ_7^4 ∈ ℤ[ζ_k]` has
`β * star β = 2` and is not of the form `(1 + I) * w` for any root of unity `w` of any positive
order `n`. -/
theorem exists_nonstandard_norm_two_of_seven_dvd {k : ℕ} (hk : 0 < k) (h7 : 7 ∣ k) :
    ∃ β ∈ cycloRing k, β * star β = 2 ∧
      ∀ (n : ℕ) (w : ℂ), 0 < n → w ^ n = 1 → β ≠ (1 + Complex.I) * w := by
  let ζ := primRoot 7
  have hζ_mem : ζ ∈ cycloRing k :=
    cycloRing_le_of_dvd (by norm_num : 0 < 7) hk h7 (primRoot_mem_cycloRing 7)
  have hζ7 : ζ ^ 7 = 1 := primRoot_pow (by norm_num)
  have hζ_ne1 : ζ ≠ 1 := (primRoot_isPrimitiveRoot (by norm_num : (7 : ℕ) ≠ 0)).ne_one (by norm_num)
  have hζ_ne0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hζ7
    exact zero_ne_one hζ7
  have hsum7 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hζ_ne1)
    calc
      (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = ζ ^ 7 - 1 := by ring
      _ = 0 := by rw [hζ7, sub_self]
      _ = (ζ - 1) * 0 := (mul_zero _).symm
  have hstar_ζ : star ζ = ζ ^ 6 := by
    apply mul_left_cancel₀ hζ_ne0
    rw [primRoot_mul_star (by norm_num : 0 < 7)]
    calc
      (1 : ℂ) = ζ ^ 7 := hζ7.symm
      _ = ζ * ζ ^ 6 := by ring
  let β : ℂ := ζ + ζ ^ 2 + ζ ^ 4
  have hβ_mem : β ∈ cycloRing k :=
    add_mem (add_mem hζ_mem (pow_mem hζ_mem 2)) (pow_mem hζ_mem 4)
  have hstar_β : star β = ζ ^ 6 + ζ ^ 5 + ζ ^ 3 := by
    change star (ζ + ζ ^ 2 + ζ ^ 4) = ζ ^ 6 + ζ ^ 5 + ζ ^ 3
    rw [star_add, star_add, star_pow, star_pow, hstar_ζ]
    linear_combination (ζ ^ 17 + ζ ^ 10 + ζ ^ 5 + ζ ^ 3) * hζ7
  have hadd : β + star β = -1 := by
    rw [hstar_β]
    dsimp [β]
    linear_combination hsum7
  have hnorm : β * star β = 2 := by
    rw [hstar_β]
    dsimp [β]
    linear_combination (ζ ^ 3 + ζ ^ 2 + ζ + 3) * hζ7 + hsum7
  have hfourth : β ^ 4 + star β ^ 4 = ((-4 : ℚ) * (-1 / 4 : ℚ) : ℂ) := by
    have hsq : β ^ 2 + star β ^ 2 = -3 := by
      linear_combination (β + star β - 1) * hadd - 2 * hnorm
    have h4 : β ^ 4 + star β ^ 4 = 1 := by
      linear_combination (β ^ 2 + star β ^ 2 - 3) * hsq - 2 * (β * star β + 2) * hnorm
    rw [h4]
    norm_num
  refine ⟨β, hβ_mem, hnorm, not_eq_one_add_I_mul_root_of_fourth_pow_sum ?_ hfourth⟩
  rintro ⟨n, hn⟩
  have h4n : (4 * n : ℤ) = -1 := by
    have hq : ((4 * n : ℤ) : ℚ) = -1 := by
      push_cast
      linarith
    exact_mod_cast hq
  omega

/-- Nonstandard norm-`2` witness for `15 ∣ k`: `β = 1 + ζ_3^2 + ζ_5^2 + ζ_5^3 ∈ ℤ[ζ_k]` has
`β * star β = 2` and is not of the form `(1 + I) * w` for any root of unity `w` of any positive
order `n`. -/
theorem exists_nonstandard_norm_two_of_fifteen_dvd {k : ℕ} (hk : 0 < k) (h15 : 15 ∣ k) :
    ∃ β ∈ cycloRing k, β * star β = 2 ∧
      ∀ (n : ℕ) (w : ℂ), 0 < n → w ^ n = 1 → β ≠ (1 + Complex.I) * w := by
  let ζ3 := primRoot 3
  let ζ5 := primRoot 5
  have h3k : 3 ∣ k := dvd_trans ⟨5, by norm_num⟩ h15
  have h5k : 5 ∣ k := dvd_trans ⟨3, by norm_num⟩ h15
  have hζ3_mem : ζ3 ∈ cycloRing k :=
    cycloRing_le_of_dvd (by norm_num : 0 < 3) hk h3k (primRoot_mem_cycloRing 3)
  have hζ5_mem : ζ5 ∈ cycloRing k :=
    cycloRing_le_of_dvd (by norm_num : 0 < 5) hk h5k (primRoot_mem_cycloRing 5)
  have hζ3_pow : ζ3 ^ 3 = 1 := primRoot_pow (by norm_num)
  have hζ5_pow : ζ5 ^ 5 = 1 := primRoot_pow (by norm_num)
  have hζ3_ne1 : ζ3 ≠ 1 := (primRoot_isPrimitiveRoot (by norm_num : (3 : ℕ) ≠ 0)).ne_one (by norm_num)
  have hζ5_ne1 : ζ5 ≠ 1 := (primRoot_isPrimitiveRoot (by norm_num : (5 : ℕ) ≠ 0)).ne_one (by norm_num)
  have hζ3_ne0 : ζ3 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hζ3_pow
    exact zero_ne_one hζ3_pow
  have hζ5_ne0 : ζ5 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hζ5_pow
    exact zero_ne_one hζ5_pow
  have hsum3 : 1 + ζ3 + ζ3 ^ 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hζ3_ne1)
    calc
      (ζ3 - 1) * (1 + ζ3 + ζ3 ^ 2) = ζ3 ^ 3 - 1 := by ring
      _ = 0 := by rw [hζ3_pow, sub_self]
      _ = (ζ3 - 1) * 0 := (mul_zero _).symm
  have hsum5 : 1 + ζ5 + ζ5 ^ 2 + ζ5 ^ 3 + ζ5 ^ 4 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hζ5_ne1)
    calc
      (ζ5 - 1) * (1 + ζ5 + ζ5 ^ 2 + ζ5 ^ 3 + ζ5 ^ 4) = ζ5 ^ 5 - 1 := by ring
      _ = 0 := by rw [hζ5_pow, sub_self]
      _ = (ζ5 - 1) * 0 := (mul_zero _).symm
  have hstar3 : star ζ3 = ζ3 ^ 2 := by
    apply mul_left_cancel₀ hζ3_ne0
    rw [primRoot_mul_star (by norm_num : 0 < 3)]
    calc
      (1 : ℂ) = ζ3 ^ 3 := hζ3_pow.symm
      _ = ζ3 * ζ3 ^ 2 := by ring
  have hstar5 : star ζ5 = ζ5 ^ 4 := by
    apply mul_left_cancel₀ hζ5_ne0
    rw [primRoot_mul_star (by norm_num : 0 < 5)]
    calc
      (1 : ℂ) = ζ5 ^ 5 := hζ5_pow.symm
      _ = ζ5 * ζ5 ^ 4 := by ring
  let s : ℂ := ζ5 ^ 2 + ζ5 ^ 3
  have hs : s ^ 2 + s - 1 = 0 := by
    dsimp [s]
    linear_combination (ζ5 + 2) * hζ5_pow + hsum5
  let β : ℂ := 1 + ζ3 ^ 2 + ζ5 ^ 2 + ζ5 ^ 3
  have hβ_mem : β ∈ cycloRing k :=
    add_mem (add_mem (add_mem (one_mem _) (pow_mem hζ3_mem 2)) (pow_mem hζ5_mem 2))
      (pow_mem hζ5_mem 3)
  have hβ_eq : β = -ζ3 + s := by
    dsimp [β, s]
    linear_combination hsum3
  have hstar_β : star β = -ζ3 ^ 2 + s := by
    have hstar_raw : star β = 1 + ζ3 + s := by
      change star (1 + ζ3 ^ 2 + ζ5 ^ 2 + ζ5 ^ 3) = 1 + ζ3 + (ζ5 ^ 2 + ζ5 ^ 3)
      rw [star_add, star_add, star_add, star_one, star_pow, star_pow, star_pow, hstar3, hstar5]
      linear_combination ζ3 * hζ3_pow + (ζ5 ^ 7 + ζ5 ^ 3 + ζ5 ^ 2) * hζ5_pow
    rw [hstar_raw]
    linear_combination hsum3
  have hnorm : β * star β = 2 := by
    rw [hstar_β, hβ_eq]
    linear_combination hζ3_pow - s * hsum3 + hs
  have hsq : β ^ 2 + star β ^ 2 = 1 := by
    rw [hstar_β, hβ_eq]
    linear_combination ζ3 * hζ3_pow + hsum3 - 2 * s * hsum3 + 2 * hs
  have hfourth : β ^ 4 + star β ^ 4 = ((-4 : ℚ) * (7 / 4 : ℚ) : ℂ) := by
    have h4 : β ^ 4 + star β ^ 4 = -7 := by
      linear_combination (β ^ 2 + star β ^ 2 + 1) * hsq - 2 * (β * star β + 2) * hnorm
    rw [h4]
    norm_num
  refine ⟨β, hβ_mem, hnorm, not_eq_one_add_I_mul_root_of_fourth_pow_sum ?_ hfourth⟩
  rintro ⟨n, hn⟩
  have h4n : (4 * n : ℤ) = 7 := by
    have hq : ((4 * n : ℤ) : ℚ) = 7 := by
      push_cast
      linarith
    exact_mod_cast hq
  omega

end TruthMines.KaryLegendrePairs
