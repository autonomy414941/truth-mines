import TruthMines.BunyakovskyConjecture.GcdCriterionAndObstructions
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Linear Dirichlet Slice, Shift Invariance, and Quadratic Slices

This module establishes:
1. **Unconditional Degree-1 Bunyakovsky (Dirichlet's Theorem)**: Every admissible linear
   polynomial `a * X + b` (`a > 0`, `gcd(a, b) = 1`) takes infinitely many prime values.
2. **Shift Invariance**: Admissibility is preserved under integer translation `f ↦ f(X + k)`.
3. **Quadratic Slices (Landau's Fourth Problem & Euler's Polynomial)**:
   - `X^2 + 1` is `BunyakovskyAdmissible`, and every odd prime dividing `n^2 + 1` satisfies
     `p ≡ 1 [MOD 4]`.
   - Euler's polynomial `X^2 + X + 41` is `BunyakovskyAdmissible` and takes prime values for all
     `0 ≤ n < 40`.
-/

set_option autoImplicit false

namespace TruthMines.BunyakovskyConjecture

open Polynomial

private lemma irreducible_of_natDegree_two_no_root {p : Polynomial ℚ}
    (hdeg : p.natDegree = 2) (hno : ∀ x : ℚ, p.eval x ≠ 0) : Irreducible p := by
  have hp_ne : p ≠ 0 := by
    intro h0
    simp [h0] at hdeg
  refine (_root_.irreducible_iff).mpr ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hp_ne (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => hp_ne (by simp [hab, h])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha_deg : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree ha0, ha_deg]; rfl)
    · by_cases hb_deg : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hb0, hb_deg]; rfl)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have h_eq : a = C (a.coeff 1) * X + C (a.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
        have hc1 : a.coeff 1 ≠ 0 := by
          intro h0
          have h_deg := congrArg Polynomial.natDegree h_eq
          rw [h0] at h_deg
          simp at h_deg
          omega
        let x : ℚ := -a.coeff 0 / a.coeff 1
        have hax : a.eval x = 0 := by
          rw [h_eq]
          simp [x, mul_div_cancel₀ _ hc1]
        have hpx : p.eval x = 0 := by
          rw [hab, eval_mul, hax, zero_mul]
        exact hno x hpx

/-! ## Linear Bunyakovsky via Dirichlet's Theorem -/

/-- Linear polynomial `a * X + b` over `ℤ`. -/
noncomputable def linearPoly (a b : ℤ) : Polynomial ℤ := C a * X + C b

theorem linearPoly_natDegree {a b : ℤ} (ha : a ≠ 0) : (linearPoly a b).natDegree = 1 := by
  simp only [linearPoly]
  compute_degree!

theorem linearPoly_leadingCoeff {a b : ℤ} (ha : a ≠ 0) : (linearPoly a b).leadingCoeff = a := by
  simp only [linearPoly]
  rw [Polynomial.leadingCoeff_add_of_degree_lt']
  · rw [Polynomial.leadingCoeff_mul_X, Polynomial.leadingCoeff_C]
  · have hdeg1 : (C a * X).degree = 1 := Polynomial.degree_C_mul_X ha
    have hdeg0 : (C b).degree ≤ 0 := Polynomial.degree_C_le
    rw [hdeg1]
    exact lt_of_le_of_lt hdeg0 (by norm_num)

theorem linearPoly_admissible {a b : ℤ} (ha : 0 < a) (hcop : Nat.Coprime a.natAbs b.natAbs) :
    BunyakovskyAdmissible (linearPoly a b) := by
  have hne : a ≠ 0 := ha.ne'
  have hdeg : (linearPoly a b).natDegree = 1 := linearPoly_natDegree hne
  have hlead : (linearPoly a b).leadingCoeff = a := linearPoly_leadingCoeff hne
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hprim : (linearPoly a b).IsPrimitive := by
      intro r hr
      rcases hr with ⟨q, hq⟩
      have hca : r ∣ a := by
        have := congrArg (fun p : Polynomial ℤ => p.coeff 1) hq
        simp only [linearPoly, coeff_add, coeff_C_mul, coeff_X_one, mul_one] at this
        rw [Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), add_zero] at this
        exact ⟨q.coeff 1, by linarith⟩
      have hcb : r ∣ b := by
        have := congrArg (fun p : Polynomial ℤ => p.coeff 0) hq
        simp [linearPoly] at this
        exact ⟨q.coeff 0, by linarith⟩
      have h_nat : r.natAbs ∣ Nat.gcd a.natAbs b.natAbs :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hca) (Int.natAbs_dvd_natAbs.mpr hcb)
      rw [hcop.gcd_eq_one, Nat.dvd_one] at h_nat
      exact Int.isUnit_iff_natAbs_eq.mpr h_nat
    have hirrQ : Irreducible ((linearPoly a b).map (algebraMap ℤ ℚ)) := by
      apply Polynomial.irreducible_of_degree_eq_one
      rw [Polynomial.degree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hdeg)]
      simp [hdeg]
    exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim).mpr
      hirrQ
  · intro p hp
    by_contra h_all
    push Not at h_all
    have h0 : (p : ℤ) ∣ b := by simpa [linearPoly] using h_all 0
    have h1 : (p : ℤ) ∣ a + b := by simpa [linearPoly] using h_all 1
    have ha_dvd : (p : ℤ) ∣ a := by
      have := dvd_sub h1 h0
      simpa using this
    have hp_dvd : p ∣ Nat.gcd a.natAbs b.natAbs :=
      Nat.dvd_gcd (Int.natCast_dvd.mp ha_dvd) (Int.natCast_dvd.mp h0)
    rw [hcop.gcd_eq_one] at hp_dvd
    exact hp.not_dvd_one hp_dvd

/-- Unconditional Bunyakovsky theorem for all admissible linear polynomials `a * X + b`. -/
theorem dirichlet_linear_bunyakovsky {a b : ℤ} (ha : 0 < a)
    (hcop : Nat.Coprime a.natAbs b.natAbs) :
    InfinitelyManyPrimeValues (linearPoly a b) := by
  intro N
  let q : ℕ := a.natAbs
  have hq_pos : 0 < q := Int.natAbs_pos.mpr ha.ne'
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have ha_eq : (q : ℤ) = a := Int.natAbs_of_nonneg ha.le
  let r : ℕ := (b % a).toNat
  have hr_eq : (r : ℤ) = b % a := Int.toNat_of_nonneg (Int.emod_nonneg b ha.ne')
  have hcop_r : r.Coprime q := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    by_contra h1
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd h1
    have hpq : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_left q r)
    have hpr : p ∣ r := hp_dvd.trans (Nat.gcd_dvd_right q r)
    have hpa : (p : ℤ) ∣ a := ha_eq ▸ Int.natCast_dvd.mpr hpq
    have hp_rem : (p : ℤ) ∣ b % a := hr_eq ▸ Int.natCast_dvd.mpr hpr
    have hpb : (p : ℤ) ∣ b := by
      have h_eq : b = a * (b / a) + b % a := (Int.mul_ediv_add_emod b a).symm
      rw [h_eq]
      exact dvd_add (dvd_mul_of_dvd_left hpa _) hp_rem
    have hp_gcd : p ∣ Nat.gcd a.natAbs b.natAbs :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd.mp hpb)
    rw [hcop.gcd_eq_one] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  let M : ℕ := (a * (N : ℤ) + b).natAbs + 1
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq M hq_ne hcop_r
  have hp_sub_b : a ∣ ((p : ℤ) - b) := by
    have h1 : (p : ℤ) ≡ (r : ℤ) [ZMOD a] := by
      rw [← ha_eq]
      exact Int.natCast_modEq_iff.mpr hp_mod
    have h2 : (r : ℤ) ≡ b [ZMOD a] := by
      rw [hr_eq, Int.ModEq, Int.emod_emod]
    exact Int.ModEq.dvd (h1.trans h2).symm
  rcases hp_sub_b with ⟨n_int, hn_eq⟩
  have hn_ge_N : (N : ℤ) ≤ n_int := by
    have hp_gt_Z : (a * (N : ℤ) + b) < (p : ℤ) := by omega
    have h_mul : a * (N : ℤ) < a * n_int := by linarith
    exact le_of_lt (lt_of_mul_lt_mul_left h_mul ha.le)
  let n : ℕ := n_int.toNat
  have hn_nat : (n : ℤ) = n_int := Int.toNat_of_nonneg (by omega)
  refine ⟨n, by omega, ?_, ?_⟩
  · have heval : (linearPoly a b).eval (n : ℤ) = (p : ℤ) := by
      simp only [linearPoly, eval_add, eval_mul, eval_C, eval_X, hn_nat]
      linarith
    rw [heval]
    exact_mod_cast hp_prime.pos
  · have heval : (linearPoly a b).eval (n : ℤ) = (p : ℤ) := by
      simp only [linearPoly, eval_add, eval_mul, eval_C, eval_X, hn_nat]
      linarith
    rw [heval]
    simpa using hp_prime

/-! ## Shift Invariance -/

/-- Shifted polynomial `f(X + k)`. -/
noncomputable def shiftPoly (f : Polynomial ℤ) (k : ℤ) : Polynomial ℤ := f.comp (X + C k)

theorem shiftPoly_eval (f : Polynomial ℤ) (k x : ℤ) :
    (shiftPoly f k).eval x = f.eval (x + k) := by
  simp [shiftPoly, Polynomial.eval_comp]

theorem shiftPoly_natDegree (f : Polynomial ℤ) (k : ℤ) :
    (shiftPoly f k).natDegree = f.natDegree := by
  rw [shiftPoly, Polynomial.natDegree_comp]
  have hdeg : (X + C k).natDegree = 1 := by compute_degree!
  rw [hdeg, mul_one]

theorem shiftPoly_leadingCoeff (f : Polynomial ℤ) (k : ℤ) :
    (shiftPoly f k).leadingCoeff = f.leadingCoeff := by
  rw [shiftPoly, Polynomial.leadingCoeff_comp]
  · have hlead : (X + C k).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_add_of_degree_lt']
      · simp
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
    rw [hlead, one_pow, mul_one]
  · have hdeg : (X + C k).natDegree = 1 := by compute_degree!
    omega

theorem shiftPoly_noFixedPrimeDivisor {f : Polynomial ℤ} (k : ℤ) :
    NoFixedPrimeDivisor (shiftPoly f k) ↔ NoFixedPrimeDivisor f := by
  constructor <;> intro h p hp
  · obtain ⟨n, hn⟩ := h p hp
    exact ⟨n + k, by simpa [shiftPoly_eval] using hn⟩
  · obtain ⟨n, hn⟩ := h p hp
    exact ⟨n - k, by simpa [shiftPoly_eval, sub_add_cancel] using hn⟩

theorem shiftPoly_irreducible {f : Polynomial ℤ} (k : ℤ) :
    Irreducible (shiftPoly f k) ↔ Irreducible f := by
  let e : Polynomial ℤ ≃+* Polynomial ℤ :=
    { toFun := fun g => g.comp (X + C k)
      invFun := fun g => g.comp (X - C k)
      left_inv := fun g => by
        dsimp
        rw [Polynomial.comp_assoc]
        simp
      right_inv := fun g => by
        dsimp
        rw [Polynomial.comp_assoc]
        simp
      map_mul' := fun g h => by simp [Polynomial.mul_comp]
      map_add' := fun g h => by simp [Polynomial.add_comp] }
  change Irreducible (e f) ↔ Irreducible f
  exact MulEquiv.irreducible_iff e.toMulEquiv

theorem shiftPoly_admissible {f : Polynomial ℤ} (k : ℤ) :
    BunyakovskyAdmissible (shiftPoly f k) ↔ BunyakovskyAdmissible f := by
  constructor <;> intro hf
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [shiftPoly_natDegree] using hf.deg_pos
    · simpa [shiftPoly_leadingCoeff] using hf.leadingCoeff_pos
    · exact (shiftPoly_irreducible k).mp hf.irreducible
    · exact (shiftPoly_noFixedPrimeDivisor k).mp hf.no_fixed_prime
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [shiftPoly_natDegree] using hf.deg_pos
    · simpa [shiftPoly_leadingCoeff] using hf.leadingCoeff_pos
    · exact (shiftPoly_irreducible k).mpr hf.irreducible
    · exact (shiftPoly_noFixedPrimeDivisor k).mpr hf.no_fixed_prime

/-! ## Quadratic Slices: Landau's `X^2 + 1` and Euler's `X^2 + X + 41` -/

/-- Landau's fourth problem polynomial `X^2 + 1`. -/
noncomputable def xSqPlusOnePoly : Polynomial ℤ := X ^ 2 + C 1

theorem xSqPlusOnePoly_admissible : BunyakovskyAdmissible xSqPlusOnePoly := by
  have hdeg : xSqPlusOnePoly.natDegree = 2 := by
    simp only [xSqPlusOnePoly]; compute_degree!
  have hlead : xSqPlusOnePoly.leadingCoeff = 1 := by
    simp only [xSqPlusOnePoly]
    rw [Polynomial.leadingCoeff_add_of_degree_lt']
    · simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  have hprim : xSqPlusOnePoly.IsPrimitive := by
    intro r hr
    rcases hr with ⟨q, hq⟩
    have hc : r ∣ 1 := by
      have := congrArg (fun p : Polynomial ℤ => p.coeff 0) hq
      simp [xSqPlusOnePoly] at this
      exact ⟨q.coeff 0, by linarith⟩
    exact isUnit_of_dvd_one hc
  have hirrQ : Irreducible (xSqPlusOnePoly.map (algebraMap ℤ ℚ)) := by
    have hdegQ : (xSqPlusOnePoly.map (algebraMap ℤ ℚ)).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hdeg]
    refine irreducible_of_natDegree_two_no_root hdegQ ?_
    intro x
    rw [Polynomial.eval_map]
    have hpos : (0 : ℚ) < x ^ 2 + 1 := by positivity
    intro h0
    have h0' : x ^ 2 + 1 = 0 := by simpa [xSqPlusOnePoly] using h0
    linarith
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim).mpr
      hirrQ
  · intro p hp
    refine ⟨0, ?_⟩
    simp only [xSqPlusOnePoly, eval_add, eval_pow, eval_X, eval_C, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    exact_mod_cast hp.not_dvd_one

/-- Every odd prime dividing `n^2 + 1` satisfies `p ≡ 1 [MOD 4]`. -/
theorem odd_prime_dvd_sq_add_one_modEq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℤ)
    (hdvd : (p : ℤ) ∣ n ^ 2 + 1) : p ≡ 1 [MOD 4] := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : ((n : ZMod p)) ^ 2 = -1 := by
    have hz : ((n ^ 2 + 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hsq : IsSquare (-1 : ZMod p) := ⟨(n : ZMod p), by rw [← sq]; exact hmod.symm⟩
  rw [ZMod.exists_sq_eq_neg_one_iff] at hsq
  have hodd := hp.eq_two_or_odd
  rcases hodd with rfl | hodd
  · exact absurd rfl hp2
  · change p % 4 = 1 % 4
    omega

/-- Euler's prime-generating polynomial `X^2 + X + 41`. -/
noncomputable def eulerPrimePoly : Polynomial ℤ := X ^ 2 + X + C 41

theorem eulerPrimePoly_admissible : BunyakovskyAdmissible eulerPrimePoly := by
  have hdeg : eulerPrimePoly.natDegree = 2 := by
    simp only [eulerPrimePoly]; compute_degree!
  have hlead : eulerPrimePoly.leadingCoeff = 1 := by
    simp only [eulerPrimePoly]
    rw [Polynomial.leadingCoeff_add_of_degree_lt']
    · rw [Polynomial.leadingCoeff_add_of_degree_lt']
      · simp
      · simp
    · have h2 : (X ^ 2 + X : Polynomial ℤ).degree = 2 := by compute_degree!
      exact lt_of_le_of_lt Polynomial.degree_C_le (by rw [h2]; norm_num)
  have hprim : eulerPrimePoly.IsPrimitive := by
    intro r hr
    rcases hr with ⟨q, hq⟩
    have hc : r ∣ 41 := by
      have := congrArg (fun p : Polynomial ℤ => p.coeff 0) hq
      simp [eulerPrimePoly] at this
      exact ⟨q.coeff 0, by linarith⟩
    have hc1 : r ∣ 43 := by
      have := congrArg (fun p : Polynomial ℤ => p.eval 1) hq
      simp only [eulerPrimePoly, eval_add, eval_pow, eval_X, eval_C, eval_mul,
        one_pow] at this
      norm_num at this
      exact ⟨q.eval 1, by linarith⟩
    have hd1 : r ∣ 2 := by
      have := dvd_sub hc1 hc
      norm_num at this
      exact this
    have hd2 : r ∣ 1 := by
      have h40 : r ∣ 40 := by simpa using dvd_mul_of_dvd_left hd1 20
      simpa using dvd_sub hc h40
    exact isUnit_of_dvd_one hd2
  have hirrQ : Irreducible (eulerPrimePoly.map (algebraMap ℤ ℚ)) := by
    have hdegQ : (eulerPrimePoly.map (algebraMap ℤ ℚ)).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hdeg]
    refine irreducible_of_natDegree_two_no_root hdegQ ?_
    intro x
    rw [Polynomial.eval_map]
    have hpos : (0 : ℚ) < (2 * x + 1) ^ 2 + 163 := by positivity
    intro h0
    have h0' : x ^ 2 + x + 41 = 0 := by simpa [eulerPrimePoly] using h0
    linarith
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim).mpr
      hirrQ
  · intro p hp
    by_contra h_all
    push Not at h_all
    have h0 : (p : ℤ) ∣ 41 := by simpa [eulerPrimePoly] using h_all 0
    have h1 : (p : ℤ) ∣ 43 := by
      have := h_all 1
      simp only [eulerPrimePoly, eval_add, eval_pow, eval_X, eval_C] at this
      norm_num at this
      exact this
    have h2 : (p : ℤ) ∣ 2 := by
      have := dvd_sub h1 h0
      norm_num at this
      exact this
    have h_one : (p : ℤ) ∣ 1 := by
      have h40 : (p : ℤ) ∣ 40 := by simpa using dvd_mul_of_dvd_left h2 20
      simpa using dvd_sub h0 h40
    exact hp.not_dvd_one (Int.natCast_dvd.mp h_one)

/-- Euler's polynomial `n^2 + n + 41` is prime for all `0 ≤ n < 40`. -/
theorem eulerPrimePoly_prime_lt_forty :
    ∀ n : ℕ, n < 40 → Nat.Prime (eulerPrimePoly.eval (n : ℤ)).natAbs := by
  have h_eq : ∀ n : ℕ, (eulerPrimePoly.eval (n : ℤ)).natAbs = n ^ 2 + n + 41 := by
    intro n
    simp only [eulerPrimePoly, eval_add, eval_pow, eval_X, eval_C]
    zify
    rw [abs_of_nonneg (by positivity)]
  intro n hn
  rw [h_eq n]
  interval_cases n <;> norm_num

end TruthMines.BunyakovskyConjecture
