import TruthMines.BunyakovskyConjecture.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-!
# `(d + 1)`-Point GCD Criterion and Classical Bunyakovsky Obstructions

This module proves that the global condition `NoFixedPrimeDivisor f` for `f : Polynomial ℤ` of
degree `d` is equivalent to the finite `(d + 1)`-point GCD condition
`gcd_{0 ≤ k ≤ d} |f(k)| = 1` (`noFixedPrimeDivisor_iff_gcd_range_eq_one`), and formalizes
classical obstruction families:
1. Fixed-divisor obstructions (`X^2 + X + 2` and Fermat's Little Theorem family `X^p - X + p`),
2. Reducibility obstructions despite `gcd = 1` (Sophie Germain's identity `X^4 + 4a^4`).
-/

set_option autoImplicit false

namespace TruthMines.BunyakovskyConjecture

open Polynomial

private lemma zmod_eval_eq_zero_iff_dvd {f : Polynomial ℤ} {p : ℕ} (_hp : p.Prime) (n : ℤ) :
    (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = 0 ↔ (p : ℤ) ∣ f.eval n := by
  have h : (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = ((f.eval n : ℤ) : ZMod p) := by
    rw [Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom (ZMod p)) n).symm
  rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem fixedPrimeDivisor_iff_forall_range {f : Polynomial ℤ} {p : ℕ} (hp : p.Prime) :
    (∀ n : ℤ, (p : ℤ) ∣ f.eval n) ↔
      ∀ k ∈ Finset.range (f.natDegree + 1), (p : ℤ) ∣ f.eval (k : ℤ) := by
  constructor
  · intro h k _
    exact h (k : ℤ)
  · intro h n
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpd : p ≤ f.natDegree
    · let r : ℕ := (n % (p : ℤ)).toNat
      have hr_lt : r < p := by
        have h1 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (by exact_mod_cast hp.ne_zero)
        have h2 : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hp.pos)
        omega
      have hr_mem : r ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (by omega)
      have h_dvd_r : (p : ℤ) ∣ f.eval (r : ℤ) := h r hr_mem
      have hr_zmod : ((r : ℤ) : ZMod p) = (n : ZMod p) := by
        have h1 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (by exact_mod_cast hp.ne_zero)
        have hr_eq : (r : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg h1
        rw [hr_eq, ZMod.intCast_eq_intCast_iff]
        exact Int.emod_emod n (p : ℤ)
      rw [← zmod_eval_eq_zero_iff_dvd hp n]
      have h_r_zero : (f.map (Int.castRingHom (ZMod p))).eval ((r : ℤ) : ZMod p) = 0 :=
        (zmod_eval_eq_zero_iff_dvd hp (r : ℤ)).mpr h_dvd_r
      rwa [hr_zmod] at h_r_zero
    · push Not at hpd
      let fp : Polynomial (ZMod p) := f.map (Int.castRingHom (ZMod p))
      by_cases hfp : fp = 0
      · rw [← zmod_eval_eq_zero_iff_dvd hp n]
        simp [fp, hfp]
      · exfalso
        have hroots_card : fp.roots.card ≤ fp.natDegree := Polynomial.card_roots' fp
        have hfp_deg : fp.natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
        let S : Finset (ZMod p) :=
          (Finset.range (f.natDegree + 1)).image (fun k : ℕ => (k : ZMod p))
        have hS_card : S.card = f.natDegree + 1 := by
          rw [Finset.card_image_of_injOn]
          · exact Finset.card_range _
          · intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_range] at ha hb
            have ha' : a < p := by omega
            have hb' : b < p := by omega
            rw [ZMod.natCast_eq_natCast_iff] at hab
            exact Nat.ModEq.eq_of_lt_of_lt hab ha' hb'
        have hS_sub : S ⊆ fp.roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          rw [Multiset.mem_toFinset]
          exact (Polynomial.mem_roots hfp).mpr
            (by simpa [fp] using (zmod_eval_eq_zero_iff_dvd hp (k : ℤ)).mpr (h k hk))
        have h_card_le : S.card ≤ fp.roots.card :=
          (Finset.card_le_card hS_sub).trans (Multiset.toFinset_card_le _)
        omega

/-- Finite `(d + 1)`-point GCD characterization of `NoFixedPrimeDivisor` for any non-zero
polynomial `f : Polynomial ℤ` of degree `d`. -/
theorem noFixedPrimeDivisor_iff_gcd_range_eq_one {f : Polynomial ℤ} (hf : f ≠ 0) :
    NoFixedPrimeDivisor f ↔
      (Finset.range (f.natDegree + 1)).gcd (fun k : ℕ => (f.eval (k : ℤ)).natAbs) = 1 := by
  let g : ℕ := (Finset.range (f.natDegree + 1)).gcd (fun k : ℕ => (f.eval (k : ℤ)).natAbs)
  have hg_dvd : ∀ k ∈ Finset.range (f.natDegree + 1), g ∣ (f.eval (k : ℤ)).natAbs :=
    fun k hk => Finset.gcd_dvd hk
  have hdvd_g : ∀ d : ℕ,
      (∀ k ∈ Finset.range (f.natDegree + 1), d ∣ (f.eval (k : ℤ)).natAbs) → d ∣ g :=
    fun d hd => Finset.dvd_gcd hd
  have hg_ne_zero : g ≠ 0 := by
    intro hg0
    have h_all_zero : ∀ k ∈ Finset.range (f.natDegree + 1), f.eval (k : ℤ) = 0 := by
      intro k hk
      have hd := hg_dvd k hk
      rw [hg0, zero_dvd_iff] at hd
      exact Int.natAbs_eq_zero.mp hd
    have hroots :
        (Finset.range (f.natDegree + 1)).image (fun k : ℕ => (k : ℤ)) ⊆ f.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hf).mpr (h_all_zero k hk)
    have hcard : f.natDegree + 1 ≤ f.roots.toFinset.card := by
      calc
        f.natDegree + 1 =
            ((Finset.range (f.natDegree + 1)).image (fun k : ℕ => (k : ℤ))).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
        _ ≤ f.roots.toFinset.card := Finset.card_le_card hroots
    have hle : f.roots.toFinset.card ≤ f.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)
    omega
  constructor
  · intro hno
    by_contra hg1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hg1
    obtain ⟨n, hn⟩ := hno p hp
    apply hn
    exact (fixedPrimeDivisor_iff_forall_range hp).mpr
      (fun k hk => Int.natCast_dvd.mpr (hpdvd.trans (hg_dvd k hk))) n
  · intro hg1 p hp
    by_contra h_all
    push Not at h_all
    have h_all' : ∀ k ∈ Finset.range (f.natDegree + 1), p ∣ (f.eval (k : ℤ)).natAbs :=
      fun k hk => Int.natCast_dvd.mp (h_all (k : ℤ))
    have hpdvd : p ∣ g := hdvd_g p h_all'
    dsimp only [g] at hpdvd
    rw [hg1] at hpdvd
    exact hp.not_dvd_one hpdvd

/-! ## Classical Obstruction Families -/

/-- Euler/Bunyakovsky fixed-divisor example `X^2 + X + 2`, always divisible by `2`. -/
noncomputable def fixedEvenPoly : Polynomial ℤ := X ^ 2 + X + C 2

theorem fixedEvenPoly_even (n : ℤ) : (2 : ℤ) ∣ fixedEvenPoly.eval n := by
  simp only [fixedEvenPoly, eval_add, eval_pow, eval_X, eval_C]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨2 * k ^ 2 + k + 1, ?_⟩; ring
  · refine ⟨2 * k ^ 2 + 3 * k + 2, ?_⟩; ring

theorem fixedEvenPoly_not_noFixedPrimeDivisor : ¬ NoFixedPrimeDivisor fixedEvenPoly := by
  intro h
  obtain ⟨n, hn⟩ := h 2 Nat.prime_two
  exact hn (fixedEvenPoly_even n)

theorem fixedEvenPoly_not_admissible : ¬ BunyakovskyAdmissible fixedEvenPoly :=
  fun h => fixedEvenPoly_not_noFixedPrimeDivisor h.no_fixed_prime

/-- Fermat's Little Theorem fixed-divisor family `X^p - X + p` for prime `p`. -/
noncomputable def fermatFixedPoly (p : ℕ) : Polynomial ℤ := X ^ p - X + C (p : ℤ)

theorem fermatFixedPoly_dvd {p : ℕ} (hp : p.Prime) (n : ℤ) :
    (p : ℤ) ∣ (fermatFixedPoly p).eval n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← zmod_eval_eq_zero_iff_dvd hp n]
  simp [fermatFixedPoly, ZMod.pow_card]

theorem fermatFixedPoly_not_admissible {p : ℕ} (hp : p.Prime) :
    ¬ BunyakovskyAdmissible (fermatFixedPoly p) := by
  intro h
  obtain ⟨n, hn⟩ := h.no_fixed_prime p hp
  exact hn (fermatFixedPoly_dvd hp n)

/-- Sophie Germain family `X^4 + 4a^4`, reducible despite `gcd(f(0), f(1)) = 1` at `a = 1`. -/
noncomputable def sophieGermainPoly (a : ℤ) : Polynomial ℤ := X ^ 4 + C (4 * a ^ 4)

theorem sophieGermainPoly_factor (a : ℤ) :
    sophieGermainPoly a =
      (X ^ 2 - C (2 * a) * X + C (2 * a ^ 2)) * (X ^ 2 + C (2 * a) * X + C (2 * a ^ 2)) := by
  simp only [sophieGermainPoly, map_mul, map_pow, map_ofNat]
  ring

theorem sophieGermainOne_noFixedPrimeDivisor : NoFixedPrimeDivisor (sophieGermainPoly 1) := by
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨1, ?_⟩
    simp only [sophieGermainPoly, eval_add, eval_pow, eval_X, eval_C]
    decide
  · have h_odd : p ≠ 2 := hp2
    refine ⟨0, ?_⟩
    simp only [sophieGermainPoly, eval_add, eval_pow, eval_X, eval_C]
    intro hdvd
    have h4 : (p : ℤ) ∣ 4 := by simpa using hdvd
    have hp_dvd_four : p ∣ 4 := Int.natCast_dvd.mp h4
    have hp_dvd_two : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from by simpa using hp_dvd_four)
    have h_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_two
    exact h_odd h_eq

theorem sophieGermainOne_not_irreducible : ¬ Irreducible (sophieGermainPoly 1) := by
  rw [sophieGermainPoly_factor 1]
  intro h
  rcases h.isUnit_or_isUnit rfl with hu | hu
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg2 : (X ^ 2 - C (2 * (1 : ℤ)) * X + C (2 * (1 : ℤ) ^ 2)).natDegree = 2 := by
      compute_degree!
    omega
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg2 : (X ^ 2 + C (2 * (1 : ℤ)) * X + C (2 * (1 : ℤ) ^ 2)).natDegree = 2 := by
      compute_degree!
    omega

theorem sophieGermainOne_composite_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nat.Prime ((sophieGermainPoly 1).eval (n : ℤ)).natAbs := by
  have hfac : (sophieGermainPoly 1).eval (n : ℤ) =
      ((n : ℤ) ^ 2 - 2 * (n : ℤ) + 2) * ((n : ℤ) ^ 2 + 2 * (n : ℤ) + 2) := by
    rw [sophieGermainPoly_factor 1]
    simp [eval_mul, eval_add, eval_sub, eval_pow, eval_X]
  have h1 : 2 ≤ ((n : ℤ) ^ 2 - 2 * (n : ℤ) + 2).natAbs := by
    have hpos : 2 ≤ (n : ℤ) ^ 2 - 2 * (n : ℤ) + 2 := by nlinarith
    omega
  have h2 : 2 ≤ ((n : ℤ) ^ 2 + 2 * (n : ℤ) + 2).natAbs := by
    have hpos : 2 ≤ (n : ℤ) ^ 2 + 2 * (n : ℤ) + 2 := by nlinarith
    omega
  rw [hfac, Int.natAbs_mul]
  exact Nat.not_prime_mul (by omega) (by omega)

theorem sophieGermainOne_not_infinitelyManyPrimeValues :
    ¬ InfinitelyManyPrimeValues (sophieGermainPoly 1) := by
  intro h
  obtain ⟨n, hn2, _, hprime⟩ := h 2
  exact sophieGermainOne_composite_of_ge_two hn2 hprime

end TruthMines.BunyakovskyConjecture
