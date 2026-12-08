import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace TruthMines.WeakTilingSmallIntegerSets

open scoped BigOperators Classical
open Polynomial

/-! ## 1. Core Definitions on `ZMod N` -/

/-- A function `y : ZMod N → ℝ` is a weak tiling of `ZMod N` by `A` if `y ≥ 0`, `y 0 = 1`,
and `1_A * y = 1` everywhere on `ZMod N`. -/
def IsWeakTiling {N : ℕ} (A : Finset (ZMod N)) (y : ZMod N → ℝ) : Prop :=
  (∀ x : ZMod N, 0 ≤ y x) ∧
  y 0 = 1 ∧
  ∀ x : ZMod N, ∑ a ∈ A, y (x - a) = 1

/-- `A ⊆ ZMod N` weakly tiles `ZMod N`. -/
def WeaklyTiles (N : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ y : ZMod N → ℝ, IsWeakTiling A y

/-- `A` and `C` form a proper tiling `A ⊕ C = ZMod N` if every element of `ZMod N` has a unique
representation `a + c` with `(a, c) ∈ A ×ˢ C`. -/
def IsTiling {N : ℕ} (A C : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, ∃! p : ZMod N × ZMod N, p ∈ A ×ˢ C ∧ p.1 + p.2 = x

/-- `A ⊆ ZMod N` properly tiles `ZMod N`. -/
def Tiles (N : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ C : Finset (ZMod N), IsTiling A C

/-- Mask polynomial `A(X) = ∑_{a ∈ A} X^{a.val} ∈ ℤ[X]` using canonical representatives in `[0, N)`. -/
noncomputable def maskPoly {N : ℕ} (A : Finset (ZMod N)) : ℤ[X] :=
  ∑ a ∈ A, X ^ a.val

/-- Cyclotomic divisor set `S_N(A) = {s ∣ N : s > 1, Φ_s(X) ∣ A(X)}`. -/
noncomputable def cyclotomicDivisors (N : ℕ) (A : Finset (ZMod N)) : Finset ℕ :=
  (Nat.divisors N).filter (fun s => 1 < s ∧ Polynomial.cyclotomic s ℤ ∣ maskPoly A)

/-- Prime-power cyclotomic divisor subset `S_pp(A) = {s ∈ S_N(A) : IsPrimePow s}`. -/
noncomputable def primePowerDivisors (N : ℕ) (A : Finset (ZMod N)) : Finset ℕ :=
  (cyclotomicDivisors N A).filter IsPrimePow

/-- Coven–Meyerowitz condition `(T1)`: `|A| = ∏_{p^e ∈ S_pp} p`. -/
def SatisfiesT1 (N : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = ∏ s ∈ primePowerDivisors N A, s.minFac

/-- Coven–Meyerowitz condition `(T2)`: if `s₁, ..., s_r ∈ S_pp` (`r ≥ 2`) are powers of distinct
primes, then `s₁ ⋯ s_r ∈ S_N(A)`. -/
def SatisfiesT2 (N : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∀ T ⊆ primePowerDivisors N A, 2 ≤ T.card →
    (T : Set ℕ).Pairwise (fun s₁ s₂ => s₁.minFac ≠ s₂.minFac) →
    (∏ s ∈ T, s) ∈ cyclotomicDivisors N A

/-! ## 2. Basic Properties of Weak Tiling, Tiling, and Monic Divisibility -/

lemma weaklyTiles_nonempty {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hw : WeaklyTiles N A) :
    A.Nonempty := by
  rcases hw with ⟨y, -, -, hconv⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  have h0 := hconv 0
  simp at h0

lemma isTiling_iff_filter_card {N : ℕ} (A C : Finset (ZMod N)) :
    IsTiling A C ↔ ∀ x : ZMod N, (A.filter (fun a => x - a ∈ C)).card = 1 := by
  constructor
  · intro h x
    rcases h x with ⟨⟨a₀, c₀⟩, ⟨hmem₀, hsum₀⟩, huniq⟩
    rw [Finset.mem_product] at hmem₀
    rw [Finset.card_eq_one]
    refine ⟨a₀, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hc⟩
      have heq := huniq (a, x - a) ⟨Finset.mem_product.mpr ⟨ha, hc⟩, add_sub_cancel a x⟩
      exact congrArg Prod.fst heq
    · intro ha_eq
      rw [ha_eq]
      refine ⟨hmem₀.1, ?_⟩
      have hc : x - a₀ = c₀ := by rw [← hsum₀]; ring
      rw [hc]
      exact hmem₀.2
  · intro h x
    rcases Finset.card_eq_one.mp (h x) with ⟨a₀, ha₀⟩
    have hmem_a₀ : a₀ ∈ A.filter (fun a => x - a ∈ C) := by
      rw [ha₀]; exact Finset.mem_singleton_self a₀
    rw [Finset.mem_filter] at hmem_a₀
    refine ⟨(a₀, x - a₀), ⟨Finset.mem_product.mpr hmem_a₀, add_sub_cancel a₀ x⟩, ?_⟩
    rintro ⟨a, c⟩ ⟨hm, hs⟩
    rw [Finset.mem_product] at hm
    have hc : c = x - a := eq_sub_iff_add_eq'.mpr hs
    have haf : a ∈ A.filter (fun a' => x - a' ∈ C) :=
      Finset.mem_filter.mpr ⟨hm.1, hc ▸ hm.2⟩
    rw [ha₀, Finset.mem_singleton] at haf
    cases haf
    cases hc
    rfl

lemma tiles_of_card_eq_one {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (h1 : A.card = 1) :
    Tiles N A := by
  rcases Finset.card_eq_one.mp h1 with ⟨a₀, rfl⟩
  refine ⟨Finset.univ, (isTiling_iff_filter_card _ _).mpr ?_⟩
  intro x
  simp

lemma monic_dvd_iff_map_dvd {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Injective f) {p q : R[X]} (hq : q.Monic) :
    q ∣ p ↔ q.map f ∣ p.map f := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq,
      ← Polynomial.modByMonic_eq_zero_iff_dvd (hq.map f),
      ← Polynomial.map_modByMonic f hq]
  constructor
  · intro h; rw [h, Polynomial.map_zero]
  · intro h
    exact Polynomial.map_injective f hf (by simpa using h)

lemma cyclotomic_int_dvd_iff_rat {s : ℕ} {P : ℤ[X]} :
    cyclotomic s ℤ ∣ P ↔ cyclotomic s ℚ ∣ P.map (Int.castRingHom ℚ) := by
  have h := monic_dvd_iff_map_dvd (Int.castRingHom ℚ) Int.cast_injective (cyclotomic.monic s ℤ) (p := P)
  simpa [Polynomial.map_cyclotomic] using h

lemma cyclotomic_rat_dvd_iff_real {s : ℕ} {P : ℚ[X]} :
    cyclotomic s ℚ ∣ P ↔ cyclotomic s ℝ ∣ P.map (Rat.castHom ℝ) := by
  have h := monic_dvd_iff_map_dvd (Rat.castHom ℝ) Rat.cast_injective (cyclotomic.monic s ℚ) (p := P)
  simpa [Polynomial.map_cyclotomic] using h

/-! ## 3. Distinct Cyclotomic Polynomials Are Coprime in `ℚ[X]` -/

lemma not_sq_dvd_X_pow_sub_one_rat {M : ℕ} (hM : 0 < M) {F : ℚ[X]}
    (hdeg : 1 ≤ F.natDegree) : ¬ (F ^ 2 ∣ (X : ℚ[X]) ^ M - 1) := by
  intro hdvd
  rcases hdvd with ⟨Q, hQ⟩
  have hderiv : derivative ((X : ℚ[X]) ^ M - 1) = C (M : ℚ) * X ^ (M - 1) := by
    simp [derivative_sub, derivative_X_pow]
  have hFd : F ∣ derivative ((X : ℚ[X]) ^ M - 1) := by
    rw [hQ, sq, derivative_mul, derivative_mul]
    refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left (dvd_mul_right F F) _)
    exact dvd_add (dvd_mul_left F _) (dvd_mul_right F _)
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbez : (-1 : ℚ[X]) * (X ^ M - 1) + (C (M : ℚ)⁻¹ * X) * (C (M : ℚ) * X ^ (M - 1)) = 1 := by
    have hpow : (X : ℚ[X]) * X ^ (M - 1) = X ^ M := by
      rw [← pow_succ', Nat.sub_add_cancel hM]
    have hC : C (M : ℚ)⁻¹ * C (M : ℚ) = (1 : ℚ[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hM0, C_1]
    calc (-1 : ℚ[X]) * (X ^ M - 1) + (C (M : ℚ)⁻¹ * X) * (C (M : ℚ) * X ^ (M - 1))
        = -X ^ M + 1 + (C (M : ℚ)⁻¹ * C (M : ℚ)) * (X * X ^ (M - 1)) := by ring
      _ = -X ^ M + 1 + 1 * X ^ M := by rw [hC, hpow]
      _ = 1 := by ring
  rw [← hderiv] at hbez
  have hF1 : F ∣ (1 : ℚ[X]) := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right (hQ ▸ dvd_mul_of_dvd_left (dvd_pow_self F (by decide)) Q) _)
      (dvd_mul_of_dvd_right hFd _)
  have h0 := Polynomial.natDegree_le_of_dvd hF1 one_ne_zero
  simp at h0
  omega

lemma cyclotomic_ne_rat_of_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    cyclotomic a ℚ ≠ cyclotomic b ℚ := by
  intro heq
  let M := a * b
  have hM : 0 < M := Nat.mul_pos ha hb
  have haM : a ∈ M.divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right a b, by omega⟩
  have hbM : b ∈ M.divisors := Nat.mem_divisors.mpr ⟨dvd_mul_left b a, by omega⟩
  have hprod := prod_cyclotomic_eq_X_pow_sub_one hM ℚ
  have hsub : ({a, b} : Finset ℕ) ⊆ M.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdvd : (∏ i ∈ ({a, b} : Finset ℕ), cyclotomic i ℚ) ∣ (X : ℚ[X]) ^ M - 1 := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset {a, b} M.divisors (fun i => cyclotomic i ℚ) hsub
  rw [Finset.prod_pair hab, ← heq, ← sq] at hdvd
  have hdeg : 1 ≤ (cyclotomic a ℚ).natDegree := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_pos.mpr ha
  exact not_sq_dvd_X_pow_sub_one_rat hM hdeg hdvd

lemma isCoprime_cyclotomic_rat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    IsCoprime (cyclotomic a ℚ) (cyclotomic b ℚ) := by
  have hirr_a := cyclotomic.irreducible_rat ha
  have hirr_b := cyclotomic.irreducible_rat hb
  rw [Irreducible.coprime_iff_not_dvd hirr_a]
  intro hdvd
  rcases hdvd with ⟨q, hq⟩
  have hmon_a := cyclotomic.monic a ℚ
  have hmon_b := cyclotomic.monic b ℚ
  have hirr_b_iff := hirr_b.isUnit_or_isUnit hq
  rcases hirr_b_iff with hua | huq
  · exact hirr_a.not_isUnit hua
  · rcases Polynomial.isUnit_iff.mp huq with ⟨c, -, hcq⟩
    rw [← hcq] at hq
    have hlc : c = 1 := by
      have h1 := congrArg leadingCoeff hq
      rw [hmon_b.leadingCoeff, leadingCoeff_mul, hmon_a.leadingCoeff, leadingCoeff_C, one_mul] at h1
      exact h1.symm
    rw [hlc, C_1, mul_one] at hq
    exact cyclotomic_ne_rat_of_ne ha hb hab hq.symm

lemma prod_cyclotomic_rat_dvd {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s) {P : ℚ[X]}
    (hdvd : ∀ s ∈ S, cyclotomic s ℚ ∣ P) :
    (∏ s ∈ S, cyclotomic s ℚ) ∣ P := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pos : 0 < a := hpos a (Finset.mem_insert_self a S)
    have hS_pos : ∀ s ∈ S, 0 < s := fun s hs => hpos s (Finset.mem_insert_of_mem hs)
    have hcop : IsCoprime (cyclotomic a ℚ) (∏ s ∈ S, cyclotomic s ℚ) :=
      IsCoprime.prod_right fun s hs =>
        isCoprime_cyclotomic_rat ha_pos (hS_pos s hs) (fun h => ha (h ▸ hs))
    exact hcop.mul_dvd (hdvd a (Finset.mem_insert_self a S))
      (ih hS_pos (fun s hs => hdvd s (Finset.mem_insert_of_mem hs)))

lemma prod_cyclotomic_int_dvd {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s) {P : ℤ[X]}
    (hdvd : ∀ s ∈ S, cyclotomic s ℤ ∣ P) :
    (∏ s ∈ S, cyclotomic s ℤ) ∣ P := by
  have hmon : (∏ s ∈ S, cyclotomic s ℤ).Monic :=
    monic_prod_of_monic _ _ (fun s _ => cyclotomic.monic s ℤ)
  rw [monic_dvd_iff_map_dvd (Int.castRingHom ℚ) Int.cast_injective hmon]
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_cyclotomic]
  exact prod_cyclotomic_rat_dvd hpos (fun s hs => cyclotomic_int_dvd_iff_rat.mp (hdvd s hs))

/-! ## 4. Fact (F1): Prime-Power Divisibility -/

lemma minFac_prime_of_isPrimePow {s : ℕ} (hs : IsPrimePow s) : s.minFac.Prime :=
  Nat.minFac_prime hs.ne_one

lemma eval_one_cyclotomic_of_isPrimePow {s : ℕ} (hs : IsPrimePow s) :
    eval 1 (cyclotomic s ℤ) = (s.minFac : ℤ) := by
  have hp : s.minFac.Prime := minFac_prime_of_isPrimePow hs
  have hpow := hs.minFac_pow_factorization_eq
  have he : 1 ≤ s.factorization s.minFac := by
    have hne : s.factorization s.minFac ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hpow
      exact hs.ne_one hpow.symm
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' he
  have hfact : Fact s.minFac.Prime := ⟨hp⟩
  have hcyc : cyclotomic s ℤ = cyclotomic (s.minFac ^ (k + 1)) ℤ := by
    rw [← hk, hpow]
  rw [hcyc, eval_one_cyclotomic_prime_pow (R := ℤ) k]

/-- **(F1) Divisibility**: `∏_{p^e ∈ S_pp} p` divides `|A|`. -/
theorem primePowerDivisors_prod_dvd_card {N : ℕ} (A : Finset (ZMod N)) :
    (∏ s ∈ primePowerDivisors N A, s.minFac) ∣ A.card := by
  have hpos : ∀ s ∈ primePowerDivisors N A, 0 < s := by
    intro s hs
    simp only [primePowerDivisors, cyclotomicDivisors, Finset.mem_filter] at hs
    have h1 : 1 < s := hs.1.2.1
    omega
  have hdvd : (∏ s ∈ primePowerDivisors N A, cyclotomic s ℤ) ∣ maskPoly A := by
    refine prod_cyclotomic_int_dvd hpos (fun s hs => ?_)
    simp only [primePowerDivisors, cyclotomicDivisors, Finset.mem_filter] at hs
    exact hs.1.2.2
  have heval : eval 1 (∏ s ∈ primePowerDivisors N A, cyclotomic s ℤ) ∣ eval 1 (maskPoly A) :=
    eval_dvd hdvd
  rw [eval_prod] at heval
  have hlhs : (∏ s ∈ primePowerDivisors N A, eval 1 (cyclotomic s ℤ)) =
      ((∏ s ∈ primePowerDivisors N A, s.minFac : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl (fun s hs => ?_)
    simp only [primePowerDivisors, Finset.mem_filter] at hs
    exact eval_one_cyclotomic_of_isPrimePow hs.2
  have hrhs : eval 1 (maskPoly A) = (A.card : ℤ) := by
    simp [maskPoly, eval_finsetSum]
  rw [hlhs, hrhs] at heval
  exact Int.ofNat_dvd.mp heval

end TruthMines.WeakTilingSmallIntegerSets
