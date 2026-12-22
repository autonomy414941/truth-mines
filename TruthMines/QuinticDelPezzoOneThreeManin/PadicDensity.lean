module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeIdeal
public import TruthMines.NormFormCampanaManin.SphericalGrossenchar
public import TruthMines.QuinticDelPezzoOneThreeManin.RealDensity

/-!
# Local `p`-Adic Tamagawa Densities, Hensel Stabilization, and Good-Prime Formulas

This module establishes the local non-archimedean Tamagawa density theory at every prime `p`
(good or bad) for every non-split `(1, 3)` smooth quintic del Pezzo surface `S_c` (`NoRatRoot c`):

1. **Cubic congruence root counts and Hensel stabilization (`nuCubic`, `nuCubic_mul_of_coprime`,
   `nuCubic_prime_pow_of_coprime_disc`, `nuCubic_prime_pow_le`)**:
   Using the integer Bézout-resultant identity `P_c(t) f_c(t, 1) + Q_c(t) f'_c(t, 1) = discCubic c`,
   `ν_c(p^k) = ν_c(p) ≤ 3` for every prime `p ∤ discCubic c` and `k ≥ 1`, while at bad primes
   `p ∣ discCubic c` (`discCubic c ≠ 0` under `NoRatRoot c`), `ν_c(p^k) ≤ p^{2 v_p(discCubic c) + 1}`
   uniformly in `k ≥ 1`, and `ν_c(p^{k + 1}) ≤ p · ν_c(p^k)` for all primes `p` and `k ≥ 1`.
2. **Exact mod-`p^k` blow-up formula and local `p`-adic density convergence
   (`fS_prime_pow_div_eq`, `tendsto_padicDensitySeq`, `tauAdic_eq_series`, `tauAdic_pos`)**:
   For every prime `p` (including `p = 2, 3` and `p ∣ discCubic c`) and every `k ≥ 1`,
   `f_M(p^j) = 1 + ν_c(p^j)` and Heath-Brown–Loughran Lemma 2.12 holds verbatim:
   `f_S(p^k) / p^{2k} = 1 + 2 p⁻¹ + p⁻² + ν_c(p^k) p^{-k-1} + (1 - p⁻¹) ∑_{j=1}^k ν_c(p^j) p^{-j}`,
   proving `Tendsto` of `(1 - p⁻¹)³ f_S(p^k) / p^{2k}` to `tauAdic c p > 0`.
3. **Good-prime specialization (`tauAdic_of_coprime`)**:
   At every prime `p` coprime to `|discCubic c|`, Hensel stabilization `ν_c(p^j) = ν_c(p)` sums
   the geometric series in `tauAdic_eq_series` in closed form to
   `tauAdic c p = (1 - p⁻¹)³ (1 + (2 + nuCubic c p) / p + p⁻²)` (supplying the local inputs to
   `tendsto_eulerProductAdic` and `eulerProductAdic_pos` in `EulerProduct.lean` and the sieve-weight
   asymptotics `abs_sum_sieveWeight_sub_le` and `abs_sum_sieveWeight_div_interval_approx` in
   `SieveWeight.lean`).
-/

open Finset Filter MeasureTheory Set Polynomial
open scoped Topology Classical BigOperators

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-! ### Section 1: Cubic Congruence Root Counts `nuCubic` and Hensel Bounds -/

/-- Number of roots `ν_c(m) = #{t ∈ ℤ / mℤ : t³ + a₁ t² + a₂ t + a₃ = 0}` modulo `m`. -/
def nuCubic (c : CubicCoeffs) (m : ℕ) : ℕ :=
  if hm : m = 0 then 0
  else
    have : NeZero m := ⟨hm⟩
    #(Finset.univ.filter fun t : ZMod m =>
      t ^ 3 + (c.a1 : ZMod m) * t ^ 2 + (c.a2 : ZMod m) * t + (c.a3 : ZMod m) = 0)

/-- Modulo-`m` cubic polynomial evaluation `t³ + a₁ t² + a₂ t + a₃` on any ring `R`. -/
def evalCubicRing (R : Type*) [CommRing R] (c : CubicCoeffs) (t : R) : R :=
  t ^ 3 + (c.a1 : R) * t ^ 2 + (c.a2 : R) * t + (c.a3 : R)

/-- Integer derivative `3 t² + 2 a₁ t + a₂` of `f_c(t, 1)`. -/
def derivCubicInt (c : CubicCoeffs) (t : ℤ) : ℤ :=
  3 * t ^ 2 + 2 * c.a1 * t + c.a2

lemma evalCubicRing_int (c : CubicCoeffs) (t : ℤ) :
    evalCubicRing ℤ c t = evalCubic c t 1 := by
  unfold evalCubicRing evalCubic
  simp

lemma intCast_evalCubicRing (R : Type*) [CommRing R] (c : CubicCoeffs) (t : ℤ) :
    ((evalCubicRing ℤ c t : ℤ) : R) = evalCubicRing R c (t : R) := by
  unfold evalCubicRing
  push_cast
  rfl

lemma map_evalCubicRing {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : CubicCoeffs) (t : R) :
    φ (evalCubicRing R c t) = evalCubicRing S c (φ t) := by
  unfold evalCubicRing
  simp

lemma nuCubic_eq_card (c : CubicCoeffs) {m : ℕ} [NeZero m] :
    nuCubic c m = #(Finset.univ.filter fun t : ZMod m => evalCubicRing (ZMod m) c t = 0) := by
  simp only [nuCubic, evalCubicRing, NeZero.ne m, ↓reduceDIte]
  congr 1

@[simp]
lemma nuCubic_one (c : CubicCoeffs) : nuCubic c 1 = 1 := by
  rw [nuCubic_eq_card]
  have hsub : (Finset.univ.filter fun t : ZMod 1 => evalCubicRing (ZMod 1) c t = 0) = Finset.univ := by
    ext t; simp [Subsingleton.elim _ (0 : ZMod 1)]
  rw [hsub, Finset.card_univ, ZMod.card]

/-- Multiplicativity of `nuCubic c` via the Chinese Remainder Theorem. -/
lemma nuCubic_mul_of_coprime (c : CubicCoeffs) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    nuCubic c (m * n) = nuCubic c m * nuCubic c n := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [nuCubic_eq_card, nuCubic_eq_card, nuCubic_eq_card, ← Finset.card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun t _ => e t) (fun t ht => ?_)
    (fun t₁ _ t₂ _ heq => e.injective heq) (fun p hp => ?_)
  · rw [Finset.mem_filter] at ht
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have hmap := map_evalCubicRing e.toRingHom c t
    change e (evalCubicRing (ZMod (m * n)) c t) = evalCubicRing (ZMod m × ZMod n) c (e t) at hmap
    rw [ht.2, map_zero] at hmap
    have hfst : (evalCubicRing (ZMod m × ZMod n) c (e t)).1 = evalCubicRing (ZMod m) c (e t).1 := by
      unfold evalCubicRing; rfl
    have hsnd : (evalCubicRing (ZMod m × ZMod n) c (e t)).2 = evalCubicRing (ZMod n) c (e t).2 := by
      unfold evalCubicRing; rfl
    exact ⟨⟨Finset.mem_univ _, by rw [← hfst, ← hmap]; rfl⟩,
      ⟨Finset.mem_univ _, by rw [← hsnd, ← hmap]; rfl⟩⟩
  · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
    apply e.injective
    rw [map_zero]
    have hmap := map_evalCubicRing e.toRingHom c (e.symm p)
    change e (evalCubicRing (ZMod (m * n)) c (e.symm p)) =
      evalCubicRing (ZMod m × ZMod n) c (e (e.symm p)) at hmap
    rw [hmap, e.apply_symm_apply]
    ext
    · exact hp.1.2
    · exact hp.2.2

/-- At any prime `p`, `f_c(t, 1)` is a monic degree-`3` polynomial over the field `ZMod p`, so
`nuCubic c p ≤ 3`. -/
lemma nuCubic_prime_le_three (c : CubicCoeffs) {p : ℕ} (hp : p.Prime) :
    nuCubic c p ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [nuCubic_eq_card]
  let P : Polynomial (ZMod p) :=
    X ^ 3 + C (c.a1 : ZMod p) * X ^ 2 + C (c.a2 : ZMod p) * X + C (c.a3 : ZMod p)
  have hdeg_lt1 : (C (c.a1 : ZMod p) * X ^ 2 + C (c.a2 : ZMod p) * X + C (c.a3 : ZMod p)).degree <
      (X ^ 3 : Polynomial (ZMod p)).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 2 _) (by decide)
      · simpa using lt_of_le_of_lt (degree_C_mul_X_pow_le 1 (c.a2 : ZMod p)) (by decide)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have hP_eq : P = (C (c.a1 : ZMod p) * X ^ 2 + C (c.a2 : ZMod p) * X + C (c.a3 : ZMod p)) + X ^ 3 := by
    dsimp [P]; ring
  have hmonic : P.Monic := by
    have hlead : P.leadingCoeff = (X ^ 3 : Polynomial (ZMod p)).leadingCoeff := by
      rw [hP_eq, leadingCoeff_add_of_degree_lt hdeg_lt1]
    rw [Monic, hlead, monic_X_pow 3]
  have hP_ne : P ≠ 0 := hmonic.ne_zero
  have hnatDeg : P.natDegree = 3 := by
    rw [hP_eq, natDegree_add_eq_right_of_degree_lt hdeg_lt1, natDegree_X_pow]
  have hsub : (Finset.univ.filter fun t : ZMod p => evalCubicRing (ZMod p) c t = 0) ⊆
      P.roots.toFinset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    dsimp [P]; unfold evalCubicRing at ht; simpa using ht.2
  calc #(Finset.univ.filter fun t : ZMod p => evalCubicRing (ZMod p) c t = 0)
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 3 := hnatDeg

/-- Integer Bézout resultant identity:
`P_c(t) f_c(t, 1) + Q_c(t) f'_c(t, 1) = discCubic c` in `ℤ`. -/
lemma cubic_bezout_int (c : CubicCoeffs) (t : ℤ) :
    ((-6 * c.a1 ^ 2 + 18 * c.a2) * t + (-4 * c.a1 ^ 3 + 15 * c.a1 * c.a2 - 27 * c.a3)) *
      evalCubic c t 1 +
    ((2 * c.a1 ^ 2 - 6 * c.a2) * t ^ 2 + (2 * c.a1 ^ 3 - 7 * c.a1 * c.a2 + 9 * c.a3) * t +
      (c.a1 ^ 2 * c.a2 + 3 * c.a1 * c.a3 - 4 * c.a2 ^ 2)) *
      derivCubicInt c t = discCubic c := by
  unfold evalCubic derivCubicInt discCubic
  ring

/-- Taylor expansion of `evalCubic c (t + h) 1` around `t ∈ ℤ`. -/
lemma evalCubic_add_int (c : CubicCoeffs) (t h : ℤ) :
    evalCubic c (t + h) 1 =
      evalCubic c t 1 + (derivCubicInt c t * h + h ^ 2 * (3 * t + c.a1 + h)) := by
  unfold evalCubic derivCubicInt
  ring

/-- Exact fiber equivalence `(ZMod (p ^ k)) × Fin p ≃ ZMod (p ^ (k + 1))` lifting `t₀` to
`t₀.val + p ^ k * s.1`. -/
private def liftPrimePowEquiv (p k : ℕ) (hp : p.Prime) :
    ZMod (p ^ k) × Fin p ≃ ZMod (p ^ (k + 1)) := by
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have : NeZero (p ^ (k + 1)) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  let toFun : ZMod (p ^ k) × Fin p → ZMod (p ^ (k + 1)) :=
    fun ⟨t₀, s⟩ => ((t₀.val + p ^ k * s.1 : ℕ) : ZMod (p ^ (k + 1)))
  let invFun : ZMod (p ^ (k + 1)) → ZMod (p ^ k) × Fin p :=
    fun u =>
      ((u.val % (p ^ k) : ℕ),
        ⟨u.val / (p ^ k),
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.val_lt (pow_succ p k))⟩)
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨t₀, s⟩
    have hlt_t : t₀.val < p ^ k := t₀.val_lt
    have hlt_all : t₀.val + p ^ k * s.1 < p ^ (k + 1) := by
      have hs : s.1 + 1 ≤ p := s.2
      calc t₀.val + p ^ k * s.1 < p ^ k + p ^ k * s.1 := Nat.add_lt_add_right hlt_t _
        _ = p ^ k * (s.1 + 1) := by ring
        _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hs
        _ = p ^ (k + 1) := (pow_succ p k).symm
    have hval : (((t₀.val + p ^ k * s.1 : ℕ) : ZMod (p ^ (k + 1)))).val =
        t₀.val + p ^ k * s.1 := ZMod.val_natCast_of_lt hlt_all
    have hmod : (t₀.val + p ^ k * s.1) % (p ^ k) = t₀.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_t]
    have hdiv : (t₀.val + p ^ k * s.1) / (p ^ k) = s.1 := by
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hp.pos), Nat.div_eq_of_lt hlt_t, zero_add]
    ext
    · dsimp only [toFun, invFun]
      rw [hval, hmod, ZMod.natCast_zmod_val]
    · dsimp only [toFun, invFun]
      rw [hval, hdiv]
  · intro u
    dsimp only [toFun, invFun]
    have hval_t : (((u.val % p ^ k : ℕ) : ZMod (p ^ k))).val = u.val % p ^ k :=
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pow_pos hp.pos))
    rw [hval_t, Nat.mod_add_div, ZMod.natCast_zmod_val]

private lemma castHom_liftPrimePowEquiv {p k : ℕ} (hp : p.Prime)
    (t₀ : ZMod (p ^ k)) (s : Fin p) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
      (liftPrimePowEquiv p k hp (t₀, s)) = t₀ := by
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  let φ := ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
  change φ (liftPrimePowEquiv p k hp (t₀, s)) = t₀
  dsimp [liftPrimePowEquiv]
  rw [map_natCast φ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
    show ((p ^ k : ℕ) : ZMod (p ^ k)) = 0 from ZMod.natCast_self (p ^ k),
    zero_mul, add_zero]

/-- Coarse fiber bound `nuCubic c (p ^ (k + 1)) ≤ p * nuCubic c (p ^ k)` valid for all primes `p`
and all `k : ℕ`. -/
lemma nuCubic_prime_pow_succ_le (c : CubicCoeffs) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nuCubic c (p ^ (k + 1)) ≤ p * nuCubic c (p ^ k) := by
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have : NeZero (p ^ (k + 1)) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  rw [nuCubic_eq_card, nuCubic_eq_card]
  let e := liftPrimePowEquiv p k hp
  let R₀ := Finset.univ.filter fun t₀ : ZMod (p ^ k) => evalCubicRing (ZMod (p ^ k)) c t₀ = 0
  let R₁ := Finset.univ.filter fun t₁ : ZMod (p ^ (k + 1)) => evalCubicRing (ZMod (p ^ (k + 1))) c t₁ = 0
  have hsub : R₁ ⊆ (R₀ ×ˢ (Finset.univ : Finset (Fin p))).image e := by
    intro t₁ ht₁
    rw [Finset.mem_filter] at ht₁
    obtain ⟨⟨t₀, s⟩, rfl⟩ := e.surjective t₁
    refine Finset.mem_image.mpr ⟨(t₀, s), Finset.mem_product.mpr ⟨?_, Finset.mem_univ s⟩, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ t₀, ?_⟩
    let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
    have hmap := map_evalCubicRing π c (e (t₀, s))
    rw [ht₁.2, map_zero, castHom_liftPrimePowEquiv hp t₀ s] at hmap
    exact hmap.symm
  calc #R₁ ≤ #((R₀ ×ˢ (Finset.univ : Finset (Fin p))).image e) := Finset.card_le_card hsub
    _ ≤ #(R₀ ×ˢ (Finset.univ : Finset (Fin p))) := Finset.card_image_le
    _ = #R₀ * p := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = p * #R₀ := mul_comm _ _

/-- Hensel lifting at good primes: for every prime `p ∤ discCubic c` and `k ≥ 1`,
`nuCubic c (p ^ k) = nuCubic c p`. -/
lemma nuCubic_prime_pow_of_coprime_disc (c : CubicCoeffs) {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (discCubic c).natAbs) {k : ℕ} (hk : 1 ≤ k) :
    nuCubic c (p ^ k) = nuCubic c p := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [← ih]
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
    have : NeZero (p ^ (k + 1)) := ⟨(Nat.pow_pos hp.pos).ne'⟩
    rw [nuCubic_eq_card, nuCubic_eq_card]
    let e := liftPrimePowEquiv p k hp
    let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
    let R₀ := Finset.univ.filter fun t₀ : ZMod (p ^ k) => evalCubicRing (ZMod (p ^ k)) c t₀ = 0
    let R₁ := Finset.univ.filter fun t₁ : ZMod (p ^ (k + 1)) => evalCubicRing (ZMod (p ^ (k + 1))) c t₁ = 0
    -- Projection π : R₁ → R₀ is a bijection!
    refine Finset.card_bij (fun t₁ _ => π t₁) (fun t₁ ht₁ => ?_) (fun u₁ hu₁ u₂ hu₂ hπ => ?_)
      (fun t₀ ht₀ => ?_)
    · rw [Finset.mem_filter] at ht₁ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmap := map_evalCubicRing π c t₁
      rw [ht₁.2, map_zero] at hmap
      exact hmap.symm
    · -- Uniqueness of lift above t₀ = π u₁ = π u₂
      obtain ⟨⟨t₁, s₁⟩, rfl⟩ := e.surjective u₁
      obtain ⟨⟨t₂, s₂⟩, rfl⟩ := e.surjective u₂
      rw [castHom_liftPrimePowEquiv hp, castHom_liftPrimePowEquiv hp] at hπ
      subst hπ
      congr 1; ext1; swap
      · rw [Finset.mem_filter] at hu₁ hu₂
        set t : ℤ := (t₁.val : ℤ)
        have hzero_int : ∀ s : Fin p,
            evalCubicRing (ZMod (p ^ (k + 1))) c (e (t₁, s)) = 0 ↔
              ((p ^ (k + 1) : ℕ) : ℤ) ∣ evalCubic c (t + (p ^ k : ℤ) * (s.1 : ℤ)) 1 := by
          intro s
          have hcast_eq : (e (t₁, s) : ZMod (p ^ (k + 1))) =
              ((t + (p ^ k : ℤ) * (s.1 : ℤ) : ℤ) : ZMod (p ^ (k + 1))) := by
            dsimp [e, liftPrimePowEquiv, t]; push_cast; rfl
          rw [hcast_eq, ← intCast_evalCubicRing (ZMod (p ^ (k + 1))), evalCubicRing_int,
            ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hd1 := (hzero_int s₁).mp hu₁.2
        have hd2 := (hzero_int s₂).mp hu₂.2
        have hdiff_dvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣
            (evalCubic c (t + (p ^ k : ℤ) * (s₁.1 : ℤ)) 1 -
              evalCubic c (t + (p ^ k : ℤ) * (s₂.1 : ℤ)) 1) := dvd_sub hd1 hd2
        rw [evalCubic_add_int c t ((p ^ k : ℤ) * (s₁.1 : ℤ)),
          evalCubic_add_int c t ((p ^ k : ℤ) * (s₂.1 : ℤ))] at hdiff_dvd
        have h2k : k + 1 ≤ k * 2 := by omega
        have hp2k_dvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((p ^ k : ℤ) ^ 2) := by
          have : p ^ (k + 1) ∣ (p ^ k) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p h2k
          exact_mod_cast this
        have hlin_dvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣
            (p ^ k : ℤ) * (derivCubicInt c t * ((s₁.1 : ℤ) - (s₂.1 : ℤ))) := by
          have heq : (evalCubic c t 1 + (derivCubicInt c t * ((p ^ k : ℤ) * ↑s₁.1) +
                ((p ^ k : ℤ) * ↑s₁.1) ^ 2 * (3 * t + c.a1 + (p ^ k : ℤ) * ↑s₁.1))) -
              (evalCubic c t 1 + (derivCubicInt c t * ((p ^ k : ℤ) * ↑s₂.1) +
                ((p ^ k : ℤ) * ↑s₂.1) ^ 2 * (3 * t + c.a1 + (p ^ k : ℤ) * ↑s₂.1))) =
              (p ^ k : ℤ) * (derivCubicInt c t * (↑s₁.1 - ↑s₂.1)) +
              (p ^ k : ℤ) ^ 2 * ((↑s₁.1 ^ 2 - ↑s₂.1 ^ 2) * (3 * t + c.a1) +
                (p ^ k : ℤ) * (↑s₁.1 ^ 3 - ↑s₂.1 ^ 3)) := by ring
          rw [heq] at hdiff_dvd
          exact (dvd_add_left (dvd_mul_of_dvd_left hp2k_dvd _)).mp hdiff_dvd
        have hp_dvd : (p : ℤ) ∣ derivCubicInt c t * ((s₁.1 : ℤ) - (s₂.1 : ℤ)) := by
          rw [pow_succ, Nat.cast_mul] at hlin_dvd
          exact (mul_dvd_mul_iff_left (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))).mp
            (by simpa [Nat.cast_pow] using hlin_dvd)
        -- Show ¬ (p : ℤ) ∣ derivCubicInt c t from cubic_bezout_int!
        have hp_ndvd_deriv : ¬ ((p : ℤ) ∣ derivCubicInt c t) := by
          intro hpd
          have ht_mod : evalCubicRing (ZMod (p ^ k)) c t₁ = 0 := by
            have hmap := map_evalCubicRing π c (e (t₁, s₁))
            rw [hu₁.2, map_zero, castHom_liftPrimePowEquiv hp] at hmap
            exact hmap.symm
          have hpk_ft : ((p ^ k : ℕ) : ℤ) ∣ evalCubic c t 1 := by
            rw [← evalCubicRing_int, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
              intCast_evalCubicRing (ZMod (p ^ k))]
            simpa [t] using ht_mod
          have hp_ft : (p : ℤ) ∣ evalCubic c t 1 :=
            dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)) hpk_ft
          have hp_disc : (p : ℤ) ∣ discCubic c := by
            rw [← cubic_bezout_int c t]
            exact dvd_add (dvd_mul_of_dvd_right hp_ft _) (dvd_mul_of_dvd_right hpd _)
          have hp_nat : p ∣ (discCubic c).natAbs := Int.natCast_dvd.mp hp_disc
          have : p ∣ Nat.gcd p (discCubic c).natAbs := Nat.dvd_gcd dvd_rfl hp_nat
          rw [hcop.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hp_s : (p : ℤ) ∣ ((s₁.1 : ℤ) - (s₂.1 : ℤ)) :=
          (hp_prime_int.dvd_or_dvd hp_dvd).resolve_left hp_ndvd_deriv
        have hlt_abs : ((s₁.1 : ℤ) - (s₂.1 : ℤ)).natAbs < p := by
          have := s₁.2; have := s₂.2; omega
        have hzero_sub : ((s₁.1 : ℤ) - (s₂.1 : ℤ)).natAbs = 0 :=
          Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hp_s) hlt_abs
        have : (s₁.1 : ℤ) - (s₂.1 : ℤ) = 0 := Int.natAbs_eq_zero.mp hzero_sub
        dsimp; exact Fin.ext (by omega)
      · rfl
    · -- Existence of lift above t₀ ∈ R₀
      rw [Finset.mem_filter] at ht₀
      set t : ℤ := (t₀.val : ℤ)
      have hpk_ft : ((p ^ k : ℕ) : ℤ) ∣ evalCubic c t 1 := by
        rw [← evalCubicRing_int, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
          intCast_evalCubicRing (ZMod (p ^ k))]
        simpa [t] using ht₀.2
      obtain ⟨q, hq⟩ := hpk_ft
      have hp_ndvd_deriv : ¬ ((p : ℤ) ∣ derivCubicInt c t) := by
        intro hpd
        have hp_ft : (p : ℤ) ∣ evalCubic c t 1 :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)) ⟨q, hq⟩
        have hp_disc : (p : ℤ) ∣ discCubic c := by
          rw [← cubic_bezout_int c t]
          exact dvd_add (dvd_mul_of_dvd_right hp_ft _) (dvd_mul_of_dvd_right hpd _)
        have : p ∣ Nat.gcd p (discCubic c).natAbs :=
          Nat.dvd_gcd dvd_rfl (Int.natCast_dvd.mp hp_disc)
        rw [hcop.gcd_eq_one] at this
        exact hp.not_dvd_one this
      have hd_nz : (derivCubicInt c t : ZMod p) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      let s_mod : ZMod p := -(q : ZMod p) * (derivCubicInt c t : ZMod p)⁻¹
      let s : Fin p := ⟨s_mod.val, s_mod.val_lt⟩
      refine ⟨e (t₀, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        castHom_liftPrimePowEquiv hp t₀ s⟩
      have hcast_eq : (e (t₀, s) : ZMod (p ^ (k + 1))) =
          ((t + (p ^ k : ℤ) * (s.1 : ℤ) : ℤ) : ZMod (p ^ (k + 1))) := by
        dsimp [e, liftPrimePowEquiv, t]; push_cast; rfl
      rw [hcast_eq, ← intCast_evalCubicRing (ZMod (p ^ (k + 1))), evalCubicRing_int,
        ZMod.intCast_zmod_eq_zero_iff_dvd, evalCubic_add_int c t ((p ^ k : ℤ) * (s.1 : ℤ)), hq]
      have h2k : k + 1 ≤ k * 2 := by omega
      have hp2k_dvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((p ^ k : ℤ) ^ 2) := by
        have : p ^ (k + 1) ∣ (p ^ k) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p h2k
        exact_mod_cast this
      have hp_lin : (p : ℤ) ∣ (q + derivCubicInt c t * (s.1 : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hs_eq : ((s.1 : ℕ) : ZMod p) = s_mod := ZMod.natCast_zmod_val s_mod
        change (q : ZMod p) + (derivCubicInt c t : ZMod p) * ((s.1 : ℕ) : ZMod p) = 0
        rw [hs_eq]
        dsimp [s_mod]
        rw [mul_comm (-(q : ZMod p)), ← mul_assoc, mul_inv_cancel₀ hd_nz, one_mul, add_neg_cancel]
      have hpk1_lin : ((p ^ (k + 1) : ℕ) : ℤ) ∣
          ((p ^ k : ℕ) : ℤ) * (q + derivCubicInt c t * (s.1 : ℤ)) := by
        rw [pow_succ, Nat.cast_mul]
        exact mul_dvd_mul_left _ hp_lin
      have heq_tot : ((p ^ k : ℕ) : ℤ) * q + (derivCubicInt c t * ((p ^ k : ℤ) * ↑s.1) +
          ((p ^ k : ℤ) * ↑s.1) ^ 2 * (3 * t + c.a1 + (p ^ k : ℤ) * ↑s.1)) =
          ((p ^ k : ℕ) : ℤ) * (q + derivCubicInt c t * ↑s.1) +
          (p ^ k : ℤ) ^ 2 * (↑s.1 ^ 2 * (3 * t + c.a1 + (p ^ k : ℤ) * ↑s.1)) := by
        push_cast; ring
      rw [heq_tot]
      exact dvd_add hpk1_lin (dvd_mul_of_dvd_left hp2k_dvd _)

/-- Uniform bad-prime Hensel bound: for every `NoRatRoot c`, prime `p`, and `k : ℕ`,
`nuCubic c (p ^ k) ≤ p ^ (2 * padicValNat p (discCubic c).natAbs + 1)`. -/
theorem nuCubic_prime_pow_le {c : CubicCoeffs} (hc : NoRatRoot c) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    nuCubic c (p ^ k) ≤ p ^ (2 * padicValNat p (discCubic c).natAbs + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdisc_ne : discCubic c ≠ 0 := discCubic_ne_zero hc
  have hdisc_nat_ne : (discCubic c).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdisc_ne
  set r : ℕ := padicValNat p (discCubic c).natAbs
  have hnot_dvd_disc : ¬ (p ^ (r + 1) ∣ (discCubic c).natAbs) := by
    dsimp [r]; exact pow_succ_padicValNat_not_dvd hdisc_nat_ne
  by_cases hk_small : k ≤ 2 * r + 1
  · have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
    rw [nuCubic_eq_card]
    calc #(Finset.univ.filter fun t : ZMod (p ^ k) => evalCubicRing (ZMod (p ^ k)) c t = 0)
        ≤ #(Finset.univ : Finset (ZMod (p ^ k))) := Finset.card_filter_le _ _
      _ = p ^ k := by rw [Finset.card_univ, ZMod.card]
      _ ≤ p ^ (2 * r + 1) := Nat.pow_le_pow_right hp.pos hk_small
  · push Not at hk_small
    -- Define the stabilized Hensel stem at level m ≥ r + 1
    let stem (m : ℕ) : Finset (ZMod (p ^ m)) :=
      have : NeZero (p ^ m) := ⟨(Nat.pow_pos hp.pos).ne'⟩
      Finset.univ.filter fun t₀ : ZMod (p ^ m) =>
        ((p ^ (r + 1) : ℕ) : ℤ) ∣ evalCubic c (t₀.val : ℤ) 1 ∧
        ((p ^ (m + padicValNat p (derivCubicInt c (t₀.val : ℤ)).natAbs) : ℕ) : ℤ) ∣
          evalCubic c (t₀.val : ℤ) 1
    have hderiv_val : ∀ {t : ℤ}, ((p ^ (r + 1) : ℕ) : ℤ) ∣ evalCubic c t 1 →
        derivCubicInt c t ≠ 0 ∧ padicValNat p (derivCubicInt c t).natAbs ≤ r := by
      intro t hft
      have hnot_pr1_deriv : ¬ (((p ^ (r + 1) : ℕ) : ℤ) ∣ derivCubicInt c t) := by
        intro hpd
        have hpr1_disc : ((p ^ (r + 1) : ℕ) : ℤ) ∣ discCubic c := by
          rw [← cubic_bezout_int c t]
          exact dvd_add (dvd_mul_of_dvd_right hft _) (dvd_mul_of_dvd_right hpd _)
        exact hnot_dvd_disc (Int.natCast_dvd.mp hpr1_disc)
      have hd_ne : derivCubicInt c t ≠ 0 := fun h0 => hnot_pr1_deriv (by simp [h0])
      refine ⟨hd_ne, ?_⟩
      by_contra hgt
      push Not at hgt
      have hdvd_nat : p ^ (r + 1) ∣ (derivCubicInt c t).natAbs :=
        dvd_trans (pow_dvd_pow p hgt) pow_padicValNat_dvd
      exact hnot_pr1_deriv (Int.natCast_dvd.mpr hdvd_nat)
    -- Direct stem card bound: ∀ m ≥ r + 1, #(stem m) ≤ p ^ (r + 1)
    have hstem_step : ∀ m : ℕ, r + 1 ≤ m → #(stem (m + 1)) ≤ #(stem m) := by
      intro m hm
      have : NeZero (p ^ m) := ⟨(Nat.pow_pos hp.pos).ne'⟩
      have : NeZero (p ^ (m + 1)) := ⟨(Nat.pow_pos hp.pos).ne'⟩
      let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
      let e := liftPrimePowEquiv p m hp
      refine Finset.card_le_card_of_injOn (fun u => π u) (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ hπ => ?_)
      · obtain ⟨⟨t₀, s⟩, rfl⟩ := e.surjective u
        dsimp only [π, e]
        rw [castHom_liftPrimePowEquiv hp]
        dsimp [stem] at hu ⊢
        rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
        rcases hu with ⟨_, hpr1_1, hmv_1⟩
        have hlt_all : t₀.val + p ^ m * s.1 < p ^ (m + 1) := by
          have hs : s.1 + 1 ≤ p := s.2
          calc t₀.val + p ^ m * s.1 < p ^ m + p ^ m * s.1 := Nat.add_lt_add_right t₀.val_lt _
            _ = p ^ m * (s.1 + 1) := by ring
            _ ≤ p ^ m * p := Nat.mul_le_mul_left _ hs
            _ = p ^ (m + 1) := (pow_succ p m).symm
        have hval_e : (e (t₀, s)).val = t₀.val + p ^ m * s.1 :=
          ZMod.val_natCast_of_lt hlt_all
        rw [hval_e, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hpr1_1 hmv_1
        set t : ℤ := (t₀.val : ℤ)
        have hpm_pr1 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ m := by
          exact_mod_cast pow_dvd_pow p hm
        have hpr1_0 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ evalCubic c t 1 := by
          rw [evalCubic_add_int c t ((p : ℤ) ^ m * (s.1 : ℤ))] at hpr1_1
          have hrem : ((p ^ (r + 1) : ℕ) : ℤ) ∣
              (derivCubicInt c t * ((p : ℤ) ^ m * ↑s.1) +
                ((p : ℤ) ^ m * ↑s.1) ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s.1)) := by
            have heq : derivCubicInt c t * ((p : ℤ) ^ m * ↑s.1) +
                ((p : ℤ) ^ m * ↑s.1) ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s.1) =
                (p : ℤ) ^ m * (derivCubicInt c t * ↑s.1 +
                  (p : ℤ) ^ m * ↑s.1 ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s.1)) := by ring
            rw [heq]; exact dvd_mul_of_dvd_left hpm_pr1 _
          exact (dvd_add_left hrem).mp hpr1_1
        rcases hderiv_val hpr1_0 with ⟨hd0_ne, hv0_le⟩
        rcases hderiv_val hpr1_1 with ⟨hd1_ne, hv1_le⟩
        set v0 : ℕ := padicValNat p (derivCubicInt c t).natAbs
        set v1 : ℕ := padicValNat p (derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1)).natAbs
        -- Show v1 = v0 because derivCubicInt differs by a multiple of p^m (and m ≥ r + 1 ≥ v0 + 1)
        have hderiv_diff : derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1) - derivCubicInt c t =
            (p : ℤ) ^ m * (↑s.1 * (6 * t + 2 * c.a1 + 3 * (p : ℤ) ^ m * ↑s.1)) := by
          unfold derivCubicInt; ring
        have hv_eq : v1 = v0 := by
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            have hpv0_1 : ((p ^ (v0 + 1) : ℕ) : ℤ) ∣ derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1) :=
              Int.natCast_dvd.mpr (dvd_trans (pow_dvd_pow p hgt) pow_padicValNat_dvd)
            have hpv0_diff : ((p ^ (v0 + 1) : ℕ) : ℤ) ∣
                (derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1) - derivCubicInt c t) := by
              rw [hderiv_diff]
              have : ((p ^ (v0 + 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ m := by
                exact_mod_cast pow_dvd_pow p (by omega : v0 + 1 ≤ m)
              exact dvd_mul_of_dvd_left this _
            have hpv0_0 : p ^ (v0 + 1) ∣ (derivCubicInt c t).natAbs :=
              Int.natCast_dvd.mp (by
                have := dvd_sub hpv0_1 hpv0_diff
                simpa using this)
            exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hd0_ne) hpv0_0
          · by_contra hgt; push Not at hgt
            have hpv1_0 : ((p ^ (v1 + 1) : ℕ) : ℤ) ∣ derivCubicInt c t :=
              Int.natCast_dvd.mpr (dvd_trans (pow_dvd_pow p hgt) pow_padicValNat_dvd)
            have hpv1_diff : ((p ^ (v1 + 1) : ℕ) : ℤ) ∣
                (derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1) - derivCubicInt c t) := by
              rw [hderiv_diff]
              have : ((p ^ (v1 + 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ m := by
                exact_mod_cast pow_dvd_pow p (by omega : v1 + 1 ≤ m)
              exact dvd_mul_of_dvd_left this _
            have hpv1_1 : p ^ (v1 + 1) ∣ (derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1)).natAbs :=
              Int.natCast_dvd.mp (by
                have := dvd_add hpv1_diff hpv1_0
                simpa using this)
            exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hd1_ne) hpv1_1
        change v1 = v0 at hv_eq
        rw [hv_eq] at hmv_1
        refine ⟨Finset.mem_univ _, hpr1_0, ?_⟩
        change ((p ^ (m + v0) : ℕ) : ℤ) ∣ evalCubic c t 1
        have hmv_le : m + v0 ≤ m + 1 + v0 := by omega
        have h2m_ge : m + v0 ≤ 2 * m := by omega
        have hdvd_1 : ((p ^ (m + v0) : ℕ) : ℤ) ∣ evalCubic c (t + (p : ℤ) ^ m * ↑s.1) 1 :=
          dvd_trans (by exact_mod_cast pow_dvd_pow p hmv_le) hmv_1
        rw [evalCubic_add_int c t ((p : ℤ) ^ m * ↑s.1)] at hdvd_1
        have hdvd_pv0 : ((p ^ v0 : ℕ) : ℤ) ∣ derivCubicInt c t :=
          Int.natCast_dvd.mpr pow_padicValNat_dvd
        have hdvd_mid : ((p ^ (m + v0) : ℕ) : ℤ) ∣ derivCubicInt c t * ((p : ℤ) ^ m * ↑s.1) := by
          rw [pow_add, Nat.cast_mul, Nat.cast_pow]
          have : derivCubicInt c t * ((p : ℤ) ^ m * ↑s.1) = ((p : ℤ) ^ m * derivCubicInt c t) * ↑s.1 := by ring
          rw [this]
          exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hdvd_pv0) _
        have hdvd_hi : ((p ^ (m + v0) : ℕ) : ℤ) ∣
            ((p : ℤ) ^ m * ↑s.1) ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s.1) := by
          have : ((p : ℤ) ^ m * ↑s.1) ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s.1) =
              (p : ℤ) ^ (2 * m) * (↑s.1 ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s.1)) := by
            rw [pow_mul']; ring
          rw [this]
          exact dvd_mul_of_dvd_left (by exact_mod_cast pow_dvd_pow p h2m_ge) _
        exact (dvd_add_left (dvd_add hdvd_mid hdvd_hi)).mp hdvd_1
      · -- Injectivity of π on stem (m + 1)
        obtain ⟨⟨t₁, s₁⟩, rfl⟩ := e.surjective u₁
        obtain ⟨⟨t₂, s₂⟩, rfl⟩ := e.surjective u₂
        dsimp only [π, e] at hπ
        rw [castHom_liftPrimePowEquiv hp, castHom_liftPrimePowEquiv hp] at hπ
        subst hπ
        congr 1; ext1; swap
        · dsimp [stem] at hu₁ hu₂
          rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
          have hval1 : (e (t₁, s₁)).val = t₁.val + p ^ m * s₁.1 := by
            have hs : s₁.1 + 1 ≤ p := s₁.2
            exact ZMod.val_natCast_of_lt (by
              calc t₁.val + p ^ m * s₁.1 < p ^ m + p ^ m * s₁.1 := Nat.add_lt_add_right t₁.val_lt _
                _ = p ^ m * (s₁.1 + 1) := by ring
                _ ≤ p ^ m * p := Nat.mul_le_mul_left _ hs
                _ = p ^ (m + 1) := (pow_succ p m).symm)
          have hval2 : (e (t₁, s₂)).val = t₁.val + p ^ m * s₂.1 := by
            have hs : s₂.1 + 1 ≤ p := s₂.2
            exact ZMod.val_natCast_of_lt (by
              calc t₁.val + p ^ m * s₂.1 < p ^ m + p ^ m * s₂.1 := Nat.add_lt_add_right t₁.val_lt _
                _ = p ^ m * (s₂.1 + 1) := by ring
                _ ≤ p ^ m * p := Nat.mul_le_mul_left _ hs
                _ = p ^ (m + 1) := (pow_succ p m).symm)
          set t : ℤ := (t₁.val : ℤ)
          set v0 : ℕ := padicValNat p (derivCubicInt c t).natAbs
          have hpm_pr1 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ m := by
            exact_mod_cast pow_dvd_pow p hm
          have hpr1_0 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ evalCubic c t 1 := by
            have hp1 := hu₁.2.1
            rw [hval1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
              evalCubic_add_int c t ((p : ℤ) ^ m * ↑s₁.1)] at hp1
            have hrem : ((p ^ (r + 1) : ℕ) : ℤ) ∣
                (derivCubicInt c t * ((p : ℤ) ^ m * ↑s₁.1) +
                  ((p : ℤ) ^ m * ↑s₁.1) ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s₁.1)) := by
              have heq : derivCubicInt c t * ((p : ℤ) ^ m * ↑s₁.1) +
                  ((p : ℤ) ^ m * ↑s₁.1) ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s₁.1) =
                  (p : ℤ) ^ m * (derivCubicInt c t * ↑s₁.1 +
                    (p : ℤ) ^ m * ↑s₁.1 ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s₁.1)) := by ring
              rw [heq]; exact dvd_mul_of_dvd_left hpm_pr1 _
            exact (dvd_add_left hrem).mp hp1
          rcases hderiv_val hpr1_0 with ⟨hd0_ne, hv0_le⟩
          -- For both s = s₁, s₂, padicValNat equals v0
          have hv_eq_of : ∀ s : Fin p,
              ((p ^ (r + 1) : ℕ) : ℤ) ∣ evalCubic c (t + (p : ℤ) ^ m * ↑s.1) 1 →
              padicValNat p (derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1)).natAbs = v0 := by
            intro s hps
            rcases hderiv_val hps with ⟨hd1_ne, hv1_le⟩
            set v1 := padicValNat p (derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1)).natAbs
            have hderiv_diff : derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1) - derivCubicInt c t =
                (p : ℤ) ^ m * (↑s.1 * (6 * t + 2 * c.a1 + 3 * (p : ℤ) ^ m * ↑s.1)) := by
              unfold derivCubicInt; ring
            apply le_antisymm
            · by_contra hgt; push Not at hgt
              have hpv0_1 : ((p ^ (v0 + 1) : ℕ) : ℤ) ∣ derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1) :=
                Int.natCast_dvd.mpr (dvd_trans (pow_dvd_pow p hgt) pow_padicValNat_dvd)
              have hpv0_diff : ((p ^ (v0 + 1) : ℕ) : ℤ) ∣
                  (derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1) - derivCubicInt c t) := by
                rw [hderiv_diff]
                exact dvd_mul_of_dvd_left (by exact_mod_cast pow_dvd_pow p (by omega : v0 + 1 ≤ m)) _
              exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hd0_ne)
                (Int.natCast_dvd.mp (by simpa using dvd_sub hpv0_1 hpv0_diff))
            · by_contra hgt; push Not at hgt
              have hpv1_0 : ((p ^ (v1 + 1) : ℕ) : ℤ) ∣ derivCubicInt c t :=
                Int.natCast_dvd.mpr (dvd_trans (pow_dvd_pow p hgt) pow_padicValNat_dvd)
              have hpv1_diff : ((p ^ (v1 + 1) : ℕ) : ℤ) ∣
                  (derivCubicInt c (t + (p : ℤ) ^ m * ↑s.1) - derivCubicInt c t) := by
                rw [hderiv_diff]
                exact dvd_mul_of_dvd_left (by exact_mod_cast pow_dvd_pow p (by omega : v1 + 1 ≤ m)) _
              exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hd1_ne)
                (Int.natCast_dvd.mp (by simpa using dvd_add hpv1_diff hpv1_0))
          have hm1 : ((p ^ (m + 1 + v0) : ℕ) : ℤ) ∣ evalCubic c (t + (p : ℤ) ^ m * ↑s₁.1) 1 := by
            have h1 := hu₁.2.1; have h2 := hu₁.2.2
            rw [hval1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h1 h2
            rwa [hv_eq_of s₁ h1] at h2
          have hm2 : ((p ^ (m + 1 + v0) : ℕ) : ℤ) ∣ evalCubic c (t + (p : ℤ) ^ m * ↑s₂.1) 1 := by
            have h1 := hu₂.2.1; have h2 := hu₂.2.2
            rw [hval2, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h1 h2
            rwa [hv_eq_of s₂ h1] at h2
          have hdiff := dvd_sub hm1 hm2
          rw [evalCubic_add_int c t ((p : ℤ) ^ m * ↑s₁.1),
            evalCubic_add_int c t ((p : ℤ) ^ m * ↑s₂.1)] at hdiff
          have h2m_ge : m + 1 + v0 ≤ 2 * m := by omega
          have hp2m_dvd : ((p ^ (m + 1 + v0) : ℕ) : ℤ) ∣ (p : ℤ) ^ (2 * m) := by
            exact_mod_cast pow_dvd_pow p h2m_ge
          have hlin_dvd : ((p ^ (m + 1 + v0) : ℕ) : ℤ) ∣
              (p : ℤ) ^ m * (derivCubicInt c t * (↑s₁.1 - ↑s₂.1)) := by
            have heq : (evalCubic c t 1 + (derivCubicInt c t * ((p : ℤ) ^ m * ↑s₁.1) +
                  ((p : ℤ) ^ m * ↑s₁.1) ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s₁.1))) -
                (evalCubic c t 1 + (derivCubicInt c t * ((p : ℤ) ^ m * ↑s₂.1) +
                  ((p : ℤ) ^ m * ↑s₂.1) ^ 2 * (3 * t + c.a1 + (p : ℤ) ^ m * ↑s₂.1))) =
                (p : ℤ) ^ m * (derivCubicInt c t * (↑s₁.1 - ↑s₂.1)) +
                (p : ℤ) ^ (2 * m) * ((↑s₁.1 ^ 2 - ↑s₂.1 ^ 2) * (3 * t + c.a1) +
                  (p : ℤ) ^ m * (↑s₁.1 ^ 3 - ↑s₂.1 ^ 3)) := by
              rw [pow_mul']; ring
            rw [heq] at hdiff
            exact (dvd_add_left (dvd_mul_of_dvd_left hp2m_dvd _)).mp hdiff
          -- Cancel p^m and p^v0!
          obtain ⟨u_d, hu_d⟩ : ((p ^ v0 : ℕ) : ℤ) ∣ derivCubicInt c t :=
            Int.natCast_dvd.mpr pow_padicValNat_dvd
          have hp_ndvd_ud : ¬ ((p : ℤ) ∣ u_d) := by
            intro hpu
            have : p ^ (v0 + 1) ∣ (derivCubicInt c t).natAbs :=
              Int.natCast_dvd.mp (by
                rw [hu_d, pow_succ, Nat.cast_mul]
                exact mul_dvd_mul_left _ hpu)
            exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hd0_ne) this
          have hp_dvd_prod : (p : ℤ) ∣ u_d * (↑s₁.1 - ↑s₂.1) := by
            have heq_p : ((p ^ (m + 1 + v0) : ℕ) : ℤ) = ((p : ℤ) ^ m * ((p ^ v0 : ℕ) : ℤ)) * (p : ℤ) := by
              push_cast; rw [show m + 1 + v0 = m + v0 + 1 by omega, pow_succ, pow_add]
            have heq_rhs : (p : ℤ) ^ m * (derivCubicInt c t * (↑s₁.1 - ↑s₂.1)) =
                ((p : ℤ) ^ m * ((p ^ v0 : ℕ) : ℤ)) * (u_d * (↑s₁.1 - ↑s₂.1)) := by
              rw [hu_d]; ring
            rw [heq_p, heq_rhs] at hlin_dvd
            exact (mul_dvd_mul_iff_left (mul_ne_zero (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr (pow_ne_zero v0 hp.ne_zero)))).mp hlin_dvd
          have hp_s : (p : ℤ) ∣ (↑s₁.1 - ↑s₂.1) :=
            ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_dvd_prod).resolve_left hp_ndvd_ud
          have hlt_abs : ((s₁.1 : ℤ) - (s₂.1 : ℤ)).natAbs < p := by
            have := s₁.2; have := s₂.2; omega
          have hzero_sub : ((s₁.1 : ℤ) - (s₂.1 : ℤ)).natAbs = 0 :=
            Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hp_s) hlt_abs
          have : (s₁.1 : ℤ) - (s₂.1 : ℤ) = 0 := Int.natAbs_eq_zero.mp hzero_sub
          dsimp; exact Fin.ext (by omega)
        · rfl
    have hstem_le : ∀ m : ℕ, r + 1 ≤ m → #(stem m) ≤ p ^ (r + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have : NeZero (p ^ (r + 1)) := ⟨(Nat.pow_pos hp.pos).ne'⟩
        calc #(stem (r + 1)) ≤ #(Finset.univ : Finset (ZMod (p ^ (r + 1)))) :=
              Finset.card_filter_le _ _
          _ = p ^ (r + 1) := by rw [Finset.card_univ, ZMod.card]
      | succ m hm ih => exact (hstem_step m hm).trans ih
    -- Map roots mod p^k (k = (k - r) + r, with m := k - r ≥ r + 1) into stem m × Fin (p^r)
    set m : ℕ := k - r
    have hm_ge : r + 1 ≤ m := by omega
    have hkm : k = m + r := by omega
    have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
    have : NeZero (p ^ m) := ⟨(Nat.pow_pos hp.pos).ne'⟩
    rw [nuCubic_eq_card]
    let split_mr : ZMod (p ^ k) → ZMod (p ^ m) × Fin (p ^ r) := fun u =>
      ((u.val % (p ^ m) : ℕ),
        ⟨u.val / (p ^ m),
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.val_lt (by rw [hkm, pow_add]))⟩)
    have hinj_mr : Set.InjOn split_mr ↑(Finset.univ.filter fun u : ZMod (p ^ k) =>
        evalCubicRing (ZMod (p ^ k)) c u = 0) := by
      intro u₁ _ u₂ _ heq
      have h1 : u₁.val % (p ^ m) = u₂.val % (p ^ m) := by
        have := congrArg Prod.fst heq
        dsimp [split_mr] at this
        have hv1 : (((u₁.val % p ^ m : ℕ) : ZMod (p ^ m))).val = u₁.val % p ^ m :=
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pow_pos hp.pos))
        have hv2 : (((u₂.val % p ^ m : ℕ) : ZMod (p ^ m))).val = u₂.val % p ^ m :=
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pow_pos hp.pos))
        rw [← hv1, ← hv2, this]
      have h2 : u₁.val / (p ^ m) = u₂.val / (p ^ m) :=
        congrArg (fun q => q.2.1) heq
      apply ZMod.val_injective
      rw [← Nat.mod_add_div u₁.val (p ^ m), ← Nat.mod_add_div u₂.val (p ^ m), h1, h2]
    have hmaps_mr : ∀ u ∈ Finset.univ.filter (fun u : ZMod (p ^ k) =>
        evalCubicRing (ZMod (p ^ k)) c u = 0),
        split_mr u ∈ stem m ×ˢ (Finset.univ : Finset (Fin (p ^ r))) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      dsimp [stem, split_mr]
      rw [Finset.mem_filter]
      have hv0 : (((u.val % p ^ m : ℕ) : ZMod (p ^ m))).val = u.val % p ^ m :=
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pow_pos hp.pos))
      rw [hv0]
      set t₀_nat : ℕ := u.val % p ^ m
      set y_nat : ℕ := u.val / p ^ m
      have hu_decomp : (u.val : ℤ) = (t₀_nat : ℤ) + (p : ℤ) ^ m * (y_nat : ℤ) := by
        have := (Nat.mod_add_div u.val (p ^ m)).symm
        exact_mod_cast this
      have hpk_fu : ((p ^ k : ℕ) : ℤ) ∣ evalCubic c (u.val : ℤ) 1 := by
        rw [← evalCubicRing_int, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
          intCast_evalCubicRing (ZMod (p ^ k))]
        simpa using hu.2
      rw [hu_decomp, evalCubic_add_int c (t₀_nat : ℤ) ((p : ℤ) ^ m * (y_nat : ℤ))] at hpk_fu
      have hpr1_ft0 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ evalCubic c (t₀_nat : ℤ) 1 := by
        have h1 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
          exact_mod_cast pow_dvd_pow p (by omega : r + 1 ≤ k)
        have h2 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ m := by
          exact_mod_cast pow_dvd_pow p hm_ge
        have hrem : ((p ^ (r + 1) : ℕ) : ℤ) ∣
            (derivCubicInt c ↑t₀_nat * ((p : ℤ) ^ m * ↑y_nat) +
              ((p : ℤ) ^ m * ↑y_nat) ^ 2 * (3 * ↑t₀_nat + c.a1 + (p : ℤ) ^ m * ↑y_nat)) := by
          have heq : derivCubicInt c ↑t₀_nat * ((p : ℤ) ^ m * ↑y_nat) +
              ((p : ℤ) ^ m * ↑y_nat) ^ 2 * (3 * ↑t₀_nat + c.a1 + (p : ℤ) ^ m * ↑y_nat) =
              (p : ℤ) ^ m * (derivCubicInt c ↑t₀_nat * ↑y_nat +
                (p : ℤ) ^ m * ↑y_nat ^ 2 * (3 * ↑t₀_nat + c.a1 + (p : ℤ) ^ m * ↑y_nat)) := by ring
          rw [heq]; exact dvd_mul_of_dvd_left h2 _
        exact (dvd_add_left hrem).mp (dvd_trans h1 hpk_fu)
      rcases hderiv_val hpr1_ft0 with ⟨_, hv0_le⟩
      set v0 : ℕ := padicValNat p (derivCubicInt c ↑t₀_nat).natAbs
      refine ⟨Finset.mem_univ _, hpr1_ft0, ?_⟩
      change ((p ^ (m + v0) : ℕ) : ℤ) ∣ evalCubic c ↑t₀_nat 1
      have hmv_le_k : m + v0 ≤ k := by omega
      have hmv_le_2m : m + v0 ≤ 2 * m := by omega
      have hdvd_tot : ((p ^ (m + v0) : ℕ) : ℤ) ∣
          (evalCubic c ↑t₀_nat 1 + (derivCubicInt c ↑t₀_nat * ((p : ℤ) ^ m * ↑y_nat) +
            ((p : ℤ) ^ m * ↑y_nat) ^ 2 * (3 * ↑t₀_nat + c.a1 + (p : ℤ) ^ m * ↑y_nat))) :=
        dvd_trans (by exact_mod_cast pow_dvd_pow p hmv_le_k) hpk_fu
      have hdvd_pv0 : ((p ^ v0 : ℕ) : ℤ) ∣ derivCubicInt c ↑t₀_nat :=
        Int.natCast_dvd.mpr pow_padicValNat_dvd
      have hdvd_mid : ((p ^ (m + v0) : ℕ) : ℤ) ∣ derivCubicInt c ↑t₀_nat * ((p : ℤ) ^ m * ↑y_nat) := by
        rw [pow_add, Nat.cast_mul, Nat.cast_pow]
        have : derivCubicInt c ↑t₀_nat * ((p : ℤ) ^ m * ↑y_nat) =
            ((p : ℤ) ^ m * derivCubicInt c ↑t₀_nat) * ↑y_nat := by ring
        rw [this]
        exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hdvd_pv0) _
      have hdvd_hi : ((p ^ (m + v0) : ℕ) : ℤ) ∣
          ((p : ℤ) ^ m * ↑y_nat) ^ 2 * (3 * ↑t₀_nat + c.a1 + (p : ℤ) ^ m * ↑y_nat) := by
        have : ((p : ℤ) ^ m * ↑y_nat) ^ 2 * (3 * ↑t₀_nat + c.a1 + (p : ℤ) ^ m * ↑y_nat) =
            (p : ℤ) ^ (2 * m) * (↑y_nat ^ 2 * (3 * ↑t₀_nat + c.a1 + (p : ℤ) ^ m * ↑y_nat)) := by
          rw [pow_mul']; ring
        rw [this]
        exact dvd_mul_of_dvd_left (by exact_mod_cast pow_dvd_pow p hmv_le_2m) _
      exact (dvd_add_left (dvd_add hdvd_mid hdvd_hi)).mp hdvd_tot
    calc #(Finset.univ.filter fun u : ZMod (p ^ k) => evalCubicRing (ZMod (p ^ k)) c u = 0)
        ≤ #(stem m ×ˢ (Finset.univ : Finset (Fin (p ^ r)))) :=
          Finset.card_le_card_of_injOn split_mr hmaps_mr hinj_mr
      _ = #(stem m) * p ^ r := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ p ^ (r + 1) * p ^ r := Nat.mul_le_mul_right _ (hstem_le m hm_ge)
      _ = p ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega


/-! ### Section 2: Mod-`p^k` Blow-Up Point Count, Local `p`-Adic Density `Tendsto`, and Positivity -/

/-- Modulo-`m` first quadratic form `x₁ x₂ - x₀²` on `(ZMod m)³`. -/
def q0Mod {m : ℕ} (x : ZMod m × ZMod m × ZMod m) : ZMod m :=
  x.2.1 * x.2.2 - x.1 ^ 2

/-- Modulo-`m` second quadratic form `x₀ x₂ + a₁ x₀² + a₂ x₀ x₁ + a₃ x₁²` on `(ZMod m)³`. -/
def q1Mod (c : CubicCoeffs) {m : ℕ} (x : ZMod m × ZMod m × ZMod m) : ZMod m :=
  x.1 * x.2.2 + (c.a1 : ZMod m) * x.1 ^ 2 +
    (c.a2 : ZMod m) * x.1 * x.2.1 + (c.a3 : ZMod m) * x.2.1 ^ 2

private lemma map_q0Mod {m n : ℕ} (φ : ZMod m →+* ZMod n) (x : ZMod m × ZMod m × ZMod m) :
    φ (q0Mod x) = q0Mod (φ x.1, φ x.2.1, φ x.2.2) := by
  unfold q0Mod; simp

private lemma map_q1Mod (c : CubicCoeffs) {m n : ℕ} (φ : ZMod m →+* ZMod n)
    (x : ZMod m × ZMod m × ZMod m) :
    φ (q1Mod c x) = q1Mod c (φ x.1, φ x.2.1, φ x.2.2) := by
  unfold q1Mod; simp

/-- In `ZMod (p ^ j)` (`p` prime, `j ≥ 1`), an element is a unit iff its reduction mod `p` is
non-zero. -/
private lemma isUnit_zmod_prime_pow_iff {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (u : ZMod (p ^ j)) :
    IsUnit u ↔ ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p) u ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ j) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  let φ := ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
  have hcast : φ u = ((u.val : ℕ) : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u, map_natCast]
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  rw [ZMod.isUnit_iff_coprime, hcast, Ne, ZMod.natCast_eq_zero_iff]
  have hcop_iff : Nat.Coprime u.val (p ^ j) ↔ Nat.Coprime p u.val := by
    rw [Nat.coprime_comm]
    exact ⟨fun h => h.coprime_dvd_left (dvd_pow_self p (by omega)), fun h => h.pow_left j⟩
  rw [hcop_iff, hp.coprime_iff_not_dvd]

/-- In `(ZMod (p ^ j))²` (`p` prime, `j ≥ 1`), `UnimodularMod2 (p ^ j) y` holds iff `IsUnit y.1`
or `IsUnit y.2`. -/
private lemma unimodularMod2_prime_pow_iff {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (y : ZMod (p ^ j) × ZMod (p ^ j)) :
    UnimodularMod2 (p ^ j) y ↔ (IsUnit y.1 ∨ IsUnit y.2) := by
  have : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
  constructor
  · rintro ⟨⟨a₁, a₂⟩, heq⟩
    rw [isUnit_zmod_prime_pow_iff hp hj, isUnit_zmod_prime_pow_iff hp hj]
    by_contra hboth
    push Not at hboth
    have hmap := congrArg φ heq
    dsimp only [φ] at hmap
    rw [map_add, map_mul, map_mul, map_one, hboth.1, hboth.2, mul_zero, mul_zero, add_zero] at hmap
    exact zero_ne_one hmap
  · rintro (hu1 | hu2)
    · obtain ⟨u, hu⟩ := hu1
      exact ⟨(↑u⁻¹, 0), by simp [← hu]⟩
    · obtain ⟨u, hu⟩ := hu2
      exact ⟨(0, ↑u⁻¹), by simp [← hu]⟩

/-- In `(ZMod (p ^ j))³` (`p` prime, `j ≥ 1`), `UnimodularMod3 (p ^ j) x` holds iff at least one
coordinate of `x` is a unit, i.e., iff the reduction of `x` mod `p` is non-zero. -/
private lemma unimodularMod3_prime_pow_iff {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (x : ZMod (p ^ j) × ZMod (p ^ j) × ZMod (p ^ j)) :
    UnimodularMod3 (p ^ j) x ↔ (IsUnit x.1 ∨ IsUnit x.2.1 ∨ IsUnit x.2.2) := by
  have : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
  constructor
  · rintro ⟨⟨a₁, a₂, a₃⟩, heq⟩
    rw [isUnit_zmod_prime_pow_iff hp hj, isUnit_zmod_prime_pow_iff hp hj,
      isUnit_zmod_prime_pow_iff hp hj]
    by_contra hall
    push Not at hall
    have hmap := congrArg φ heq
    dsimp only [φ] at hmap
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_one,
      hall.1, hall.2.1, hall.2.2] at hmap
    simp only [mul_zero, add_zero] at hmap
    exact zero_ne_one hmap
  · rintro (hu1 | hu2 | hu3)
    · obtain ⟨u, hu⟩ := hu1
      exact ⟨(↑u⁻¹, 0, 0), by simp [← hu]⟩
    · obtain ⟨u, hu⟩ := hu2
      exact ⟨(0, ↑u⁻¹, 0), by simp [← hu]⟩
    · obtain ⟨u, hu⟩ := hu3
      exact ⟨(0, 0, ↑u⁻¹), by simp [← hu]⟩

/-- Cardinality of `(ZMod (p ^ k))ˣ` is `Nat.totient (p ^ k)`. -/
private lemma card_isUnit_zmod (m : ℕ) [NeZero m] :
    #(Finset.univ.filter fun u : ZMod m => IsUnit u) = Nat.totient m := by
  rw [← ZMod.card_units_eq_totient m, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun u _ => (u : ZMod m))
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
    (fun _ _ _ _ h => Units.ext h)
    (fun u hu => ?_)
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hu).2
  exact ⟨v, Finset.mem_univ _, hv⟩

/-- Number of non-units in `ZMod (p ^ k)` (`p` prime, `k ≥ 1`) is `p ^ (k - 1)`. -/
private lemma card_not_isUnit_zmod_prime_pow {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 1 ≤ k) :
    #(Finset.univ.filter fun u : ZMod (p ^ k) => ¬ IsUnit u) = p ^ (k - 1) := by
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (p ^ k))))
    (p := fun u : ZMod (p ^ k) => IsUnit u)
  rw [card_isUnit_zmod (p ^ k), Finset.card_univ, ZMod.card,
    Nat.totient_prime_pow hp (by omega : 0 < k)] at hsum
  have hpk : p ^ k = p ^ (k - 1) * (p - 1) + p ^ (k - 1) := by
    have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
    calc p ^ k = p ^ ((k - 1) + 1) := by congr 1; omega
      _ = p ^ (k - 1) * p := pow_succ p (k - 1)
      _ = p ^ (k - 1) * ((p - 1) + 1) := by rw [hp1]
      _ = p ^ (k - 1) * (p - 1) + p ^ (k - 1) := by ring
  linarith

/-- Number of unimodular pairs in `(ZMod (p ^ k))²` (`k ≥ 1`) is `p ^ (2 * k) - p ^ (2 * (k - 1))`. -/
private lemma card_unimodularMod2_prime_pow {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 1 ≤ k) :
    #(Finset.univ.filter fun y : ZMod (p ^ k) × ZMod (p ^ k) => UnimodularMod2 (p ^ k) y) =
      p ^ (k - 1) * (p + 1) * Nat.totient (p ^ k) := by
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have htot_split := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))))
    (p := fun y => UnimodularMod2 (p ^ k) y)
  have hcompl : (Finset.univ.filter fun y : ZMod (p ^ k) × ZMod (p ^ k) =>
      ¬ UnimodularMod2 (p ^ k) y) =
      (Finset.univ.filter fun u : ZMod (p ^ k) => ¬ IsUnit u) ×ˢ
        (Finset.univ.filter fun u : ZMod (p ^ k) => ¬ IsUnit u) := by
    ext ⟨y₁, y₂⟩
    simp [unimodularMod2_prime_pow_iff hp hk]
  rw [hcompl, Finset.card_product, card_not_isUnit_zmod_prime_pow hp hk,
    Finset.card_univ, Fintype.card_prod, ZMod.card] at htot_split
  rw [Nat.totient_prime_pow hp (by omega : 0 < k)]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have halg : p ^ (k - 1) * (p + 1) * (p ^ (k - 1) * (p - 1)) + p ^ (k - 1) * p ^ (k - 1) =
      p ^ k * p ^ k := by
    have hdiff : (p + 1) * (p - 1) + 1 = p * p := by
      zify [hp.pos]; ring
    calc p ^ (k - 1) * (p + 1) * (p ^ (k - 1) * (p - 1)) + p ^ (k - 1) * p ^ (k - 1)
        = (p ^ (k - 1) * p ^ (k - 1)) * ((p + 1) * (p - 1) + 1) := by ring
      _ = (p ^ (k - 1) * p ^ (k - 1)) * (p * p) := by rw [hdiff]
      _ = (p ^ (k - 1) * p) * (p ^ (k - 1) * p) := by ring
      _ = p ^ k * p ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
  linarith

/-- Number of unimodular triples in `(ZMod (p ^ k))³` (`k ≥ 1`) is `p ^ (3 * k) - p ^ (3 * (k - 1))`. -/
private lemma card_unimodularMod3_prime_pow {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 1 ≤ k) :
    #(Finset.univ.filter fun x : ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) =>
        UnimodularMod3 (p ^ k) x) =
      p ^ (2 * (k - 1)) * (p ^ 2 + p + 1) * Nat.totient (p ^ k) := by
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have htot_split := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))))
    (p := fun x => UnimodularMod3 (p ^ k) x)
  let N := Finset.univ.filter fun u : ZMod (p ^ k) => ¬ IsUnit u
  have hcompl : (Finset.univ.filter fun x : ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) =>
      ¬ UnimodularMod3 (p ^ k) x) = N ×ˢ (N ×ˢ N) := by
    ext ⟨x₁, x₂, x₃⟩
    simp [N, unimodularMod3_prime_pow_iff hp hk]
  have hN : #N = p ^ (k - 1) := card_not_isUnit_zmod_prime_pow hp hk
  rw [hcompl, Finset.card_product, Finset.card_product, hN,
    Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card] at htot_split
  rw [Nat.totient_prime_pow hp (by omega : 0 < k)]
  have halg : p ^ (2 * (k - 1)) * (p ^ 2 + p + 1) * (p ^ (k - 1) * (p - 1)) +
      p ^ (k - 1) * (p ^ (k - 1) * p ^ (k - 1)) = p ^ k * (p ^ k * p ^ k) := by
    have hdiff : (p ^ 2 + p + 1) * (p - 1) + 1 = p * (p * p) := by
      zify [hp.pos]; ring
    have h2 : p ^ (2 * (k - 1)) = p ^ (k - 1) * p ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    calc p ^ (2 * (k - 1)) * (p ^ 2 + p + 1) * (p ^ (k - 1) * (p - 1)) +
          p ^ (k - 1) * (p ^ (k - 1) * p ^ (k - 1))
        = (p ^ (k - 1) * p ^ (k - 1) * p ^ (k - 1)) * ((p ^ 2 + p + 1) * (p - 1) + 1) := by
          rw [h2]; ring
      _ = (p ^ (k - 1) * p ^ (k - 1) * p ^ (k - 1)) * (p * (p * p)) := by rw [hdiff]
      _ = (p ^ (k - 1) * p) * ((p ^ (k - 1) * p) * (p ^ (k - 1) * p)) := by ring
      _ = p ^ k * (p ^ k * p ^ k) := by rw [← pow_succ, show k - 1 + 1 = k by omega]
  linarith

/-- Exact count of unimodular solutions to the blow-up base locus `Q₀(x) = Q₁(c; x) = 0` modulo
`p ^ j` (`p` prime, `j ≥ 1`): `φ(p ^ j) * (1 + nuCubic c (p ^ j))` at **every** prime `p`. -/
lemma card_localBaseLocus_prime_pow (c : CubicCoeffs) {p j : ℕ} [NeZero (p ^ j)] (hp : p.Prime) (hj : 1 ≤ j) :
    #(Finset.univ.filter fun x : ZMod (p ^ j) × ZMod (p ^ j) × ZMod (p ^ j) =>
        UnimodularMod3 (p ^ j) x ∧ q0Mod x = 0 ∧ q1Mod c x = 0) =
      Nat.totient (p ^ j) * (1 + nuCubic c (p ^ j)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ j) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  let S := Finset.univ.filter fun x : ZMod (p ^ j) × ZMod (p ^ j) × ZMod (p ^ j) =>
    UnimodularMod3 (p ^ j) x ∧ q0Mod x = 0 ∧ q1Mod c x = 0
  have hsplit := (Finset.card_filter_add_card_filter_not (s := S)
    (p := fun x => IsUnit x.2.1)).symm
  change #S = _
  rw [hsplit]
  let U := Finset.univ.filter fun u : ZMod (p ^ j) => IsUnit u
  let R := Finset.univ.filter fun t : ZMod (p ^ j) => evalCubicRing (ZMod (p ^ j)) c t = 0
  -- Part 1: IsUnit x.2.1 ↔ x = (t * x₁, x₁, t^2 * x₁) with x₁ ∈ U and t ∈ R
  have hcard1 : #(S.filter fun x => IsUnit x.2.1) = Nat.totient (p ^ j) * nuCubic c (p ^ j) := by
    rw [← card_isUnit_zmod (p ^ j), nuCubic_eq_card, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ => (p.2 * p.1, p.1, p.2 ^ 2 * p.1))
      (fun ⟨x₁, t⟩ hmem => ?_)
      (fun ⟨x₁, t₁⟩ h1 ⟨y₁, t₂⟩ h2 heq => ?_)
      (fun ⟨x₀, x₁, x₂⟩ hx => ?_)
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hmem
      rcases hmem with ⟨⟨_, hx₁_u⟩, ⟨_, ht_r⟩⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hx₁_u⟩
      · exact (unimodularMod3_prime_pow_iff hp hj _).mpr (Or.inr (Or.inl hx₁_u))
      · unfold q0Mod; ring
      · unfold q1Mod
        calc (t * x₁) * (t ^ 2 * x₁) + (c.a1 : ZMod (p ^ j)) * (t * x₁) ^ 2 +
              (c.a2 : ZMod (p ^ j)) * (t * x₁) * x₁ + (c.a3 : ZMod (p ^ j)) * x₁ ^ 2
            = x₁ ^ 2 * evalCubicRing (ZMod (p ^ j)) c t := by unfold evalCubicRing; ring
          _ = 0 := by rw [ht_r, mul_zero]
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at h1
      have hx_eq : x₁ = y₁ := congrArg (fun q => q.2.1) heq
      subst hx_eq
      obtain ⟨u, hu⟩ := h1.1.2
      dsimp only at hu
      have ht_eq : t₁ = t₂ := by
        have hmul : t₁ * x₁ = t₂ * x₁ := congrArg Prod.fst heq
        rw [← hu] at hmul
        have := congrArg (fun z => z * (↑u⁻¹ : ZMod (p ^ j))) hmul
        simpa [mul_assoc] using this
      subst ht_eq; rfl
    · rw [Finset.mem_filter, Finset.mem_filter] at hx
      rcases hx with ⟨⟨_, _, hq0, hq1⟩, hx₁_u⟩
      obtain ⟨u, hu⟩ := hx₁_u
      dsimp only at hu
      let t : ZMod (p ^ j) := x₀ * ↑u⁻¹
      have hx₀_eq : t * x₁ = x₀ := by
        dsimp [t]; rw [← hu, mul_assoc, Units.inv_mul, mul_one]
      have hx₂_eq : t ^ 2 * x₁ = x₂ := by
        have h0 : x₁ * x₂ = x₀ ^ 2 := sub_eq_zero.mp hq0
        rw [← hx₀_eq] at h0
        have h1 : (↑u : ZMod (p ^ j)) * x₂ = (↑u : ZMod (p ^ j)) * (t ^ 2 * x₁) := by
          rw [hu]; linear_combination h0
        have := congrArg (fun z => (↑u⁻¹ : ZMod (p ^ j)) * z) h1
        simpa [← mul_assoc] using this.symm
      have ht_root : evalCubicRing (ZMod (p ^ j)) c t = 0 := by
        unfold q1Mod at hq1
        rw [← hx₀_eq, ← hx₂_eq] at hq1
        have hfac : (t * x₁) * (t ^ 2 * x₁) + (c.a1 : ZMod (p ^ j)) * (t * x₁) ^ 2 +
            (c.a2 : ZMod (p ^ j)) * (t * x₁) * x₁ + (c.a3 : ZMod (p ^ j)) * x₁ ^ 2 =
            (↑u : ZMod (p ^ j)) ^ 2 * evalCubicRing (ZMod (p ^ j)) c t := by
          rw [hu]; unfold evalCubicRing; ring
        rw [hfac] at hq1
        have := congrArg (fun z => ((↑u⁻¹ : ZMod (p ^ j)) ^ 2) * z) hq1
        simpa [← mul_assoc, ← mul_pow] using this
      refine ⟨(x₁, t), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_root⟩⟩, ?_⟩
      dsimp only
      rw [hx₀_eq, hx₂_eq]
  -- Part 2: ¬ IsUnit x.2.1 ↔ x = (0, 0, x₂) with x₂ ∈ U
  have hcard2 : #(S.filter fun x => ¬ IsUnit x.2.1) = Nat.totient (p ^ j) := by
    rw [← card_isUnit_zmod (p ^ j)]
    symm
    refine Finset.card_bij (fun x₂ _ => ((0 : ZMod (p ^ j)), (0 : ZMod (p ^ j)), x₂))
      (fun x₂ hx₂ => ?_)
      (fun _ _ _ _ heq => congrArg (fun q => q.2.2) heq)
      (fun ⟨x₀, x₁, x₂⟩ hx => ?_)
    · rw [Finset.mem_filter] at hx₂
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · exact (unimodularMod3_prime_pow_iff hp hj _).mpr (Or.inr (Or.inr hx₂.2))
      · unfold q0Mod; simp
      · unfold q1Mod; simp
      · rw [isUnit_zmod_prime_pow_iff hp hj]; simp
    · rw [Finset.mem_filter, Finset.mem_filter] at hx
      rcases hx with ⟨⟨_, huni, hq0, hq1⟩, hnot_u1⟩
      let φ := ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
      have hφ1 : φ x₁ = 0 := not_ne_iff.mp ((isUnit_zmod_prime_pow_iff hp hj x₁).not.mp hnot_u1)
      have hφ0 : φ x₀ = 0 := by
        have hm0 := congrArg φ hq0
        rw [map_q0Mod, map_zero] at hm0
        unfold q0Mod at hm0
        dsimp only at hm0
        rw [hφ1, zero_mul, zero_sub, neg_eq_zero] at hm0
        exact sq_eq_zero_iff.mp hm0
      have hnot_u0 : ¬ IsUnit x₀ := by
        rw [isUnit_zmod_prime_pow_iff hp hj]; exact not_ne_iff.mpr hφ0
      have hx₂_u : IsUnit x₂ := by
        rcases (unimodularMod3_prime_pow_iff hp hj (x₀, x₁, x₂)).mp huni with h0 | h1 | h2
        · exact (hnot_u0 h0).elim
        · exact (hnot_u1 h1).elim
        · exact h2
      obtain ⟨u₂, hu₂⟩ := hx₂_u
      have hx₁_eq : x₁ = x₀ ^ 2 * ↑u₂⁻¹ := by
        have h0 : x₁ * (↑u₂ : ZMod (p ^ j)) = x₀ ^ 2 := by
          rw [hu₂]; exact sub_eq_zero.mp hq0
        have := congrArg (fun z => z * (↑u₂⁻¹ : ZMod (p ^ j))) h0
        simpa [mul_assoc] using this
      let w : ZMod (p ^ j) := x₀ * ↑u₂⁻¹
      let g : ZMod (p ^ j) := 1 + w * ((c.a1 : ZMod (p ^ j)) +
        (c.a2 : ZMod (p ^ j)) * w + (c.a3 : ZMod (p ^ j)) * w ^ 2)
      have hg_u : IsUnit g := by
        rw [isUnit_zmod_prime_pow_iff hp hj]
        change φ g ≠ 0
        have hφw : φ w = 0 := by dsimp [w]; rw [map_mul, hφ0, zero_mul]
        have hφg : φ g = 1 := by
          dsimp only [g]
          rw [map_add, map_one, map_mul, hφw, zero_mul, add_zero]
        rw [hφg]
        exact one_ne_zero
      obtain ⟨ug, hug⟩ := hg_u
      have hprod0 : x₀ * ((↑u₂ : ZMod (p ^ j)) * (↑ug : ZMod (p ^ j))) = 0 := by
        rw [hu₂, hug]
        unfold q1Mod at hq1
        dsimp only at hq1
        rw [hx₁_eq] at hq1
        have hrew : x₀ * x₂ + (c.a1 : ZMod (p ^ j)) * x₀ ^ 2 +
            (c.a2 : ZMod (p ^ j)) * x₀ * (x₀ ^ 2 * ↑u₂⁻¹) +
            (c.a3 : ZMod (p ^ j)) * (x₀ ^ 2 * ↑u₂⁻¹) ^ 2 =
            x₀ * (x₂ * g) := by
          have hx2_inv : x₂ * (↑u₂⁻¹ : ZMod (p ^ j)) = 1 := by rw [← hu₂, Units.mul_inv]
          dsimp [g, w]
          calc x₀ * x₂ + (c.a1 : ZMod (p ^ j)) * x₀ ^ 2 +
                (c.a2 : ZMod (p ^ j)) * x₀ * (x₀ ^ 2 * ↑u₂⁻¹) +
                (c.a3 : ZMod (p ^ j)) * (x₀ ^ 2 * ↑u₂⁻¹) ^ 2
              = x₀ * x₂ + (x₂ * ↑u₂⁻¹) * ((c.a1 : ZMod (p ^ j)) * x₀ ^ 2 +
                  (c.a2 : ZMod (p ^ j)) * x₀ ^ 3 * ↑u₂⁻¹ +
                  (c.a3 : ZMod (p ^ j)) * x₀ ^ 4 * (↑u₂⁻¹) ^ 2) := by
                rw [hx2_inv, one_mul]; ring
            _ = x₀ * (x₂ * (1 + x₀ * ↑u₂⁻¹ * ((c.a1 : ZMod (p ^ j)) +
                  (c.a2 : ZMod (p ^ j)) * (x₀ * ↑u₂⁻¹) +
                  (c.a3 : ZMod (p ^ j)) * (x₀ * ↑u₂⁻¹) ^ 2))) := by ring
        rwa [← hrew]
      have hx₀_0 : x₀ = 0 := by
        have := congrArg (fun z => z * ((↑ug⁻¹ : ZMod (p ^ j)) * (↑u₂⁻¹ : ZMod (p ^ j)))) hprod0
        simpa [mul_assoc] using this
      have hx₁_0 : x₁ = 0 := by rw [hx₁_eq, hx₀_0]; simp
      exact ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u₂, hu₂⟩⟩, by simp [hx₀_0, hx₁_0]⟩
  rw [hcard1, hcard2]
  ring

/-- Heath-Brown and Loughran Lemma 2.11 (`arXiv:2506.02829`): when `p` is prime, `0 ≤ j < k`, and
`gcd(A₀.val, gcd(A₁.val, p ^ k)) = p ^ j`, the homogeneous congruence `A₀ y₀ + A₁ y₁ = 0` in
`ZMod (p ^ k)` has exactly `p ^ j * φ(p ^ k)` unimodular solutions `y`. -/
private lemma card_unimod2_linear_congr {p k j : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hjk : j < k)
    {A₀ A₁ : ZMod (p ^ k)}
    (hgcd : Nat.gcd A₀.val (Nat.gcd A₁.val (p ^ k)) = p ^ j) :
    #(Finset.univ.filter fun y : ZMod (p ^ k) × ZMod (p ^ k) =>
        UnimodularMod2 (p ^ k) y ∧ y.1 * A₀ + y.2 * A₁ = 0) =
      p ^ j * Nat.totient (p ^ k) := by
  have hk1 : 1 ≤ k := by omega
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have : NeZero (p ^ (k - j)) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have : NeZero (p ^ j) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have hpj_dvd0 : p ^ j ∣ A₀.val := hgcd ▸ Nat.gcd_dvd_left _ _
  have hpj_dvd12 : p ^ j ∣ Nat.gcd A₁.val (p ^ k) := hgcd ▸ Nat.gcd_dvd_right _ _
  have hpj_dvd1 : p ^ j ∣ A₁.val := hpj_dvd12.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨u₀, hu₀⟩ := hpj_dvd0
  obtain ⟨u₁, hu₁⟩ := hpj_dvd1
  have hnot_both_p : ¬ (p ∣ u₀ ∧ p ∣ u₁) := by
    rintro ⟨⟨v₀, rfl⟩, ⟨v₁, rfl⟩⟩
    have hd0 : p ^ (j + 1) ∣ A₀.val := ⟨v₀, by rw [hu₀, pow_succ]; ring⟩
    have hd1 : p ^ (j + 1) ∣ A₁.val := ⟨v₁, by rw [hu₁, pow_succ]; ring⟩
    have hdk : p ^ (j + 1) ∣ p ^ k := pow_dvd_pow p (by omega : j + 1 ≤ k)
    have hdg : p ^ (j + 1) ∣ p ^ j := hgcd ▸ Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 hdk)
    have hle := Nat.le_of_dvd (Nat.pow_pos hp.pos) hdg
    have hlt : p ^ j < p ^ (j + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j)
    omega
  -- Helper for the case ¬ (p ∣ u₀), then apply symmetrically when ¬ (p ∣ u₁)
  have hcase_left : ∀ {B₀ B₁ : ZMod (p ^ k)} {w₀ w₁ : ℕ},
      B₀.val = p ^ j * w₀ → B₁.val = p ^ j * w₁ → ¬ (p ∣ w₀) →
      #(Finset.univ.filter fun y : ZMod (p ^ k) × ZMod (p ^ k) =>
          UnimodularMod2 (p ^ k) y ∧ y.1 * B₀ + y.2 * B₁ = 0) =
        p ^ j * Nat.totient (p ^ k) := by
    intro B₀ B₁ w₀ w₁ hw₀ hw₁ hndvd0
    have hkj : 1 ≤ k - j := by omega
    have hcop_w0 : Nat.Coprime w₀ (p ^ (k - j)) :=
      (hp.coprime_iff_not_dvd.mpr hndvd0).symm.pow_right (k - j)
    let w₀_unit : (ZMod (p ^ (k - j)))ˣ := ZMod.unitOfCoprime w₀ hcop_w0
    let U_k := Finset.univ.filter fun y₂ : ZMod (p ^ k) => IsUnit y₂
    rw [← card_isUnit_zmod (p ^ k)]
    have hcard_fin : p ^ j * #U_k = #((Finset.univ : Finset (Fin (p ^ j))) ×ˢ U_k) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hcard_fin]
    -- Bijection from Fin (p^j) × U_k to the solution set:
    -- For (s, y₂), let r₀ ∈ ZMod (p^(k-j)) be - (w₀_unit⁻¹) * (w₁ : ZMod (p^(k-j))) * (y₂.val : ZMod (p^(k-j))),
    -- and set y₁ = ((r₀.val + p^(k-j) * s.1 : ℕ) : ZMod (p^k))!
    let r₀_of (y₂ : ZMod (p ^ k)) : ZMod (p ^ (k - j)) :=
      -(↑w₀_unit⁻¹ : ZMod (p ^ (k - j))) * (w₁ : ZMod (p ^ (k - j))) *
        (y₂.val : ZMod (p ^ (k - j)))
    let y₁_of (s : Fin (p ^ j)) (y₂ : ZMod (p ^ k)) : ZMod (p ^ k) :=
      (((r₀_of y₂).val + p ^ (k - j) * s.1 : ℕ) : ZMod (p ^ k))
    have hy₁_lt : ∀ (s : Fin (p ^ j)) (y₂ : ZMod (p ^ k)),
        (r₀_of y₂).val + p ^ (k - j) * s.1 < p ^ k := by
      intro s y₂
      have hr : (r₀_of y₂).val < p ^ (k - j) := (r₀_of y₂).val_lt
      have hs : s.1 + 1 ≤ p ^ j := s.2
      calc (r₀_of y₂).val + p ^ (k - j) * s.1
          < p ^ (k - j) + p ^ (k - j) * s.1 := Nat.add_lt_add_right hr _
        _ = p ^ (k - j) * (s.1 + 1) := by ring
        _ ≤ p ^ (k - j) * p ^ j := Nat.mul_le_mul_left _ hs
        _ = p ^ k := by rw [← pow_add]; congr 1; omega
    -- Equivalence of the congruence y₁ * B₀ + y₂ * B₁ = 0 with (y₁.val : ZMod (p^(k-j))) = r₀_of y₂
    have hcongr_iff : ∀ (y₁ y₂ : ZMod (p ^ k)),
        y₁ * B₀ + y₂ * B₁ = 0 ↔ ((y₁.val : ℕ) : ZMod (p ^ (k - j))) = r₀_of y₂ := by
      intro y₁ y₂
      have hB : y₁ * B₀ + y₂ * B₁ =
          (((p ^ j * (y₁.val * w₀ + y₂.val * w₁) : ℕ) : ZMod (p ^ k))) := by
        conv_lhs =>
          rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val B₀,
            ← ZMod.natCast_zmod_val y₂, ← ZMod.natCast_zmod_val B₁, hw₀, hw₁]
        push_cast; ring
      rw [hB, ZMod.natCast_eq_zero_iff]
      have hdvd_iff : p ^ k ∣ p ^ j * (y₁.val * w₀ + y₂.val * w₁) ↔
          p ^ (k - j) ∣ (y₁.val * w₀ + y₂.val * w₁) := by
        set N := y₁.val * w₀ + y₂.val * w₁
        have hpk : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add]; congr 1; omega
        rw [hpk]
        exact Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)
      rw [hdvd_iff, ← ZMod.natCast_eq_zero_iff]
      push_cast
      constructor
      · intro h0
        have h1 : ((y₁.val : ℕ) : ZMod (p ^ (k - j))) * (↑w₀_unit : ZMod (p ^ (k - j))) =
            -((y₂.val : ℕ) : ZMod (p ^ (k - j))) * (w₁ : ZMod (p ^ (k - j))) := by
          change ((y₁.val : ℕ) : ZMod (p ^ (k - j))) * (w₀ : ZMod (p ^ (k - j))) = _
          linear_combination h0
        have := congrArg (fun z => z * (↑w₀_unit⁻¹ : ZMod (p ^ (k - j)))) h1
        rw [mul_assoc, Units.mul_inv, mul_one] at this
        rw [this]; dsimp [r₀_of]; ring
      · intro hy1
        rw [hy1]
        dsimp [r₀_of]
        have hinv : (w₀ : ZMod (p ^ (k - j))) * (↑w₀_unit⁻¹ : ZMod (p ^ (k - j))) = 1 :=
          Units.mul_inv w₀_unit
        calc -(↑w₀_unit⁻¹ : ZMod (p ^ (k - j))) * (w₁ : ZMod (p ^ (k - j))) *
              ((y₂.val : ℕ) : ZMod (p ^ (k - j))) * (w₀ : ZMod (p ^ (k - j))) +
              ((y₂.val : ℕ) : ZMod (p ^ (k - j))) * (w₁ : ZMod (p ^ (k - j)))
            = (-((w₀ : ZMod (p ^ (k - j))) * ↑w₀_unit⁻¹) + 1) *
                ((y₂.val : ℕ) : ZMod (p ^ (k - j))) * (w₁ : ZMod (p ^ (k - j))) := by ring
          _ = 0 := by rw [hinv]; simp
    symm
    refine Finset.card_bij (fun q _ => (y₁_of q.1 q.2, q.2))
      (fun ⟨s, y₂⟩ hq => ?_)
      (fun ⟨s₁, y₂⟩ h1 ⟨s₂, y₂'⟩ h2 heq => ?_)
      (fun ⟨y₁, y₂⟩ hy => ?_)
    · rw [Finset.mem_product, Finset.mem_filter] at hq
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (unimodularMod2_prime_pow_iff hp hk1 _).mpr (Or.inr hq.2.2), ?_⟩
      rw [hcongr_iff]
      have hval : (y₁_of s y₂).val = (r₀_of y₂).val + p ^ (k - j) * s.1 :=
        ZMod.val_natCast_of_lt (hy₁_lt s y₂)
      rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero]
    · have hy₂_eq : y₂ = y₂' := congrArg Prod.snd heq
      subst hy₂_eq
      have hval1 : (y₁_of s₁ y₂).val = (r₀_of y₂).val + p ^ (k - j) * s₁.1 :=
        ZMod.val_natCast_of_lt (hy₁_lt s₁ y₂)
      have hval2 : (y₁_of s₂ y₂).val = (r₀_of y₂).val + p ^ (k - j) * s₂.1 :=
        ZMod.val_natCast_of_lt (hy₁_lt s₂ y₂)
      have heq1 : (y₁_of s₁ y₂).val = (y₁_of s₂ y₂).val :=
        congrArg ZMod.val (congrArg Prod.fst heq)
      rw [hval1, hval2] at heq1
      have hs_eq : s₁.1 = s₂.1 :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) (Nat.add_left_cancel heq1)
      ext <;> [exact hs_eq; rfl]
    · rw [Finset.mem_filter] at hy
      rcases hy with ⟨_, huni, hlin⟩
      have hr_mod : ((y₁.val : ℕ) : ZMod (p ^ (k - j))) = r₀_of y₂ := (hcongr_iff y₁ y₂).mp hlin
      -- Show IsUnit y₂ (if ¬ IsUnit y₂, then p ∣ y₂.val, so p ∣ (r₀_of y₂).val, so p ∣ y₁.val, contradiction!)
      have hy₂_u : IsUnit y₂ := by
        rcases (unimodularMod2_prime_pow_iff hp hk1 (y₁, y₂)).mp huni with hu₁ | hu₂
        · by_contra hnot_u₂
          let φ_k := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
          let φ_kj := ZMod.castHom (dvd_pow_self p (by omega : k - j ≠ 0)) (ZMod p)
          have hφ2 : φ_k y₂ = 0 :=
            not_ne_iff.mp ((isUnit_zmod_prime_pow_iff hp hk1 y₂).not.mp hnot_u₂)
          have hy2_mod_p : ((y₂.val : ℕ) : ZMod p) = 0 := by
            have : φ_k y₂ = ((y₂.val : ℕ) : ZMod p) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val y₂, map_natCast]
            rwa [← this]
          have hy1_mod_p : ((y₁.val : ℕ) : ZMod p) = 0 := by
            have hmap := congrArg φ_kj hr_mod
            rw [map_natCast] at hmap
            rw [hmap]
            dsimp [r₀_of]
            rw [map_mul, map_mul, map_natCast φ_kj y₂.val, hy2_mod_p, mul_zero]
          have hφ1 : φ_k y₁ = 0 := by
            conv_lhs => rw [← ZMod.natCast_zmod_val y₁, map_natCast]
            exact hy1_mod_p
          exact ((isUnit_zmod_prime_pow_iff hp hk1 y₁).mp hu₁) hφ1
        · exact hu₂
      have hmod_eq : y₁.val % (p ^ (k - j)) = (r₀_of y₂).val := by
        have h1 : (((y₁.val % p ^ (k - j) : ℕ) : ZMod (p ^ (k - j)))).val =
            y₁.val % p ^ (k - j) :=
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pow_pos hp.pos))
        have h2 : (((y₁.val % p ^ (k - j) : ℕ) : ZMod (p ^ (k - j)))) =
            ((y₁.val : ℕ) : ZMod (p ^ (k - j))) := by
          rw [ZMod.natCast_eq_natCast_iff]
          exact Nat.mod_modEq y₁.val (p ^ (k - j))
        rw [← h1, h2, hr_mod]
      let s : Fin (p ^ j) := ⟨y₁.val / (p ^ (k - j)),
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq y₁.val_lt
          (by rw [← pow_add]; congr 1; omega))⟩
      refine ⟨(s, y₂), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₂_u⟩⟩, ?_⟩
      ext1
      · dsimp [y₁_of, s]
        rw [← hmod_eq, Nat.mod_add_div, ZMod.natCast_zmod_val]
      · rfl
  by_cases hp0 : ¬ (p ∣ u₀)
  · exact hcase_left hu₀ hu₁ hp0
  · push Not at hp0
    have hp1 : ¬ (p ∣ u₁) := fun h => hnot_both_p ⟨hp0, h⟩
    rw [← hcase_left hu₁ hu₀ hp1]
    refine Finset.card_bij (fun y _ => (y.2, y.1))
      (fun ⟨y₁, y₂⟩ hy => ?_)
      (fun ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ heq => by
        cases heq; rfl)
      (fun ⟨y₁, y₂⟩ hy => ⟨(y₂, y₁), ?_, rfl⟩)
    · rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_, by linear_combination hy.2.2⟩
      rw [unimodularMod2_prime_pow_iff hp hk1] at hy ⊢
      exact hy.2.1.symm
    · rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_, by linear_combination hy.2.2⟩
      rw [unimodularMod2_prime_pow_iff hp hk1] at hy ⊢
      exact hy.2.1.symm

/-- Number of unimodular `x ∈ (ZMod (p ^ k))³` whose quadratic forms `(Q₀(x), Q₁(c; x))` vanish
modulo `p ^ j` (`1 ≤ j ≤ k`) is `p ^ (3 * (k - j)) * φ(p ^ j) * (1 + nuCubic c (p ^ j))`. -/
private lemma card_unimod3_q_dvd_prime_pow (c : CubicCoeffs) {p k j : ℕ} [NeZero (p ^ k)] (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    #(Finset.univ.filter fun x : ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) =>
        UnimodularMod3 (p ^ k) x ∧ p ^ j ∣ (q0Mod x).val ∧ p ^ j ∣ (q1Mod c x).val) =
      p ^ (3 * (k - j)) * (Nat.totient (p ^ j) * (1 + nuCubic c (p ^ j))) := by
  have hk1 : 1 ≤ k := le_trans hj1 hjk
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have : NeZero (p ^ j) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  rw [← card_localBaseLocus_prime_pow c hp hj1]
  let B_j := Finset.univ.filter fun x₀ : ZMod (p ^ j) × ZMod (p ^ j) × ZMod (p ^ j) =>
    UnimodularMod3 (p ^ j) x₀ ∧ q0Mod x₀ = 0 ∧ q1Mod c x₀ = 0
  let F := Fin (p ^ (k - j))
  have hcard_prod : p ^ (3 * (k - j)) * #B_j = #(((Finset.univ : Finset F) ×ˢ
      ((Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F))) ×ˢ B_j) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_univ, Fintype.card_fin]
    have : p ^ (k - j) * (p ^ (k - j) * p ^ (k - j)) = p ^ (3 * (k - j)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]
  rw [hcard_prod]
  let π_jk := ZMod.castHom (pow_dvd_pow p hjk) (ZMod (p ^ j))
  let π_k := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  let π_j := ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
  have hcomp_p : ∀ u : ZMod (p ^ k), π_j (π_jk u) = π_k u := by
    intro u
    conv_lhs => rw [← ZMod.natCast_zmod_val u, map_natCast, map_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val u, map_natCast]
  have huni_iff : ∀ x : ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k),
      UnimodularMod3 (p ^ k) x ↔ UnimodularMod3 (p ^ j) (π_jk x.1, π_jk x.2.1, π_jk x.2.2) := by
    intro x
    rw [unimodularMod3_prime_pow_iff hp hk1, unimodularMod3_prime_pow_iff hp hj1,
      isUnit_zmod_prime_pow_iff hp hk1, isUnit_zmod_prime_pow_iff hp hk1,
      isUnit_zmod_prime_pow_iff hp hk1, isUnit_zmod_prime_pow_iff hp hj1,
      isUnit_zmod_prime_pow_iff hp hj1, isUnit_zmod_prime_pow_iff hp hj1,
      hcomp_p, hcomp_p, hcomp_p]
  have hdvd_iff : ∀ u : ZMod (p ^ k), p ^ j ∣ u.val ↔ π_jk u = 0 := by
    intro u
    have hcast : π_jk u = ((u.val : ℕ) : ZMod (p ^ j)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val u, map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff]
  let lift1 (u₀ : ZMod (p ^ j)) (s : F) : ZMod (p ^ k) :=
    ((u₀.val + p ^ j * s.1 : ℕ) : ZMod (p ^ k))
  have hlift_lt : ∀ (u₀ : ZMod (p ^ j)) (s : F), u₀.val + p ^ j * s.1 < p ^ k := by
    intro u₀ s
    have hs : s.1 + 1 ≤ p ^ (k - j) := s.2
    calc u₀.val + p ^ j * s.1 < p ^ j + p ^ j * s.1 := Nat.add_lt_add_right u₀.val_lt _
      _ = p ^ j * (s.1 + 1) := by ring
      _ ≤ p ^ j * p ^ (k - j) := Nat.mul_le_mul_left _ hs
      _ = p ^ k := by rw [← pow_add]; congr 1; omega
  have hπ_lift1 : ∀ (u₀ : ZMod (p ^ j)) (s : F), π_jk (lift1 u₀ s) = u₀ := by
    intro u₀ s
    dsimp [lift1]
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero]
  symm
  refine Finset.card_bij
    (fun q _ => (lift1 q.2.1 q.1.1, lift1 q.2.2.1 q.1.2.1, lift1 q.2.2.2 q.1.2.2))
    (fun ⟨⟨s₁, s₂, s₃⟩, x₀⟩ hq => ?_)
    (fun ⟨⟨s₁, s₂, s₃⟩, x₀⟩ _ ⟨⟨t₁, t₂, t₃⟩, y₀⟩ _ heq => ?_)
    (fun ⟨x₁, x₂, x₃⟩ hx => ?_)
  · rw [Finset.mem_product] at hq
    have hx₀ : x₀ ∈ B_j := hq.2
    rw [Finset.mem_filter] at hx₀ ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [huni_iff, hπ_lift1, hπ_lift1, hπ_lift1]; exact hx₀.2.1
    · rw [hdvd_iff, map_q0Mod, hπ_lift1, hπ_lift1, hπ_lift1]; exact hx₀.2.2.1
    · rw [hdvd_iff, map_q1Mod, hπ_lift1, hπ_lift1, hπ_lift1]; exact hx₀.2.2.2
  · have hproj : ∀ (u₀ v₀ : ZMod (p ^ j)) (s t : F),
        lift1 u₀ s = lift1 v₀ t → u₀ = v₀ ∧ s = t := by
      intro u₀ v₀ s t h
      have hu : u₀ = v₀ := by
        have := congrArg π_jk h
        rwa [hπ_lift1, hπ_lift1] at this
      subst hu
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (hlift_lt u₀ s), ZMod.val_natCast_of_lt (hlift_lt u₀ t)] at hv
      have hs : s.1 = t.1 :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) (Nat.add_left_cancel hv)
      exact ⟨rfl, Fin.ext hs⟩
    rcases hproj _ _ _ _ (congrArg Prod.fst heq) with ⟨hx1, hs1⟩
    rcases hproj _ _ _ _ (congrArg (fun q => q.2.1) heq) with ⟨hx2, hs2⟩
    rcases hproj _ _ _ _ (congrArg (fun q => q.2.2) heq) with ⟨hx3, hs3⟩
    cases x₀ with | mk a r => cases r with | mk b cc =>
    cases y₀ with | mk a' r' => cases r' with | mk b' cc' =>
    dsimp at hx1 hx2 hx3
    subst hx1 hx2 hx3 hs1 hs2 hs3
    rfl
  · rw [Finset.mem_filter] at hx
    rcases hx with ⟨_, huni, hd0, hd1⟩
    let split1 (u : ZMod (p ^ k)) : F × ZMod (p ^ j) :=
      (⟨u.val / p ^ j, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.val_lt
          (by rw [← pow_add]; congr 1; omega))⟩,
        ((u.val % p ^ j : ℕ) : ZMod (p ^ j)))
    have hsplit_eq : ∀ u : ZMod (p ^ k),
        lift1 (split1 u).2 (split1 u).1 = u ∧ (split1 u).2 = π_jk u := by
      intro u
      have hv : (((u.val % p ^ j : ℕ) : ZMod (p ^ j))).val = u.val % p ^ j :=
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pow_pos hp.pos))
      refine ⟨?_, ?_⟩
      · dsimp [lift1, split1]; rw [hv, Nat.mod_add_div, ZMod.natCast_zmod_val]
      · dsimp [split1]
        have hcast : π_jk u = ((u.val : ℕ) : ZMod (p ^ j)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val u, map_natCast]
        rw [hcast, ZMod.natCast_eq_natCast_iff]
        exact Nat.mod_modEq u.val (p ^ j)
    refine ⟨(((split1 x₁).1, (split1 x₂).1, (split1 x₃).1),
      ((split1 x₁).2, (split1 x₂).2, (split1 x₃).2)), ?_, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
      · dsimp only
        rw [(hsplit_eq x₁).2, (hsplit_eq x₂).2, (hsplit_eq x₃).2]
        exact (huni_iff (x₁, x₂, x₃)).mp huni
      · dsimp only
        rw [(hsplit_eq x₁).2, (hsplit_eq x₂).2, (hsplit_eq x₃).2]
        have hm := map_q0Mod π_jk (x₁, x₂, x₃)
        dsimp only at hm
        rw [← hm]
        exact (hdvd_iff _).mp hd0
      · dsimp only
        rw [(hsplit_eq x₁).2, (hsplit_eq x₂).2, (hsplit_eq x₃).2]
        have hm := map_q1Mod c π_jk (x₁, x₂, x₃)
        dsimp only at hm
        rw [← hm]
        exact (hdvd_iff _).mp hd1
    · dsimp only
      rw [(hsplit_eq x₁).1, (hsplit_eq x₂).1, (hsplit_eq x₃).1]

/-- Exact Heath-Brown and Loughran Lemma 2.12 (`arXiv:2506.02829`) specialized to non-split `(1, 3)`
quintic del Pezzo surfaces `S_c`: for **every** prime `p` (good or bad) and every `k ≥ 1`,
`fS c (p ^ k) / p ^ (2 * k) = (1 + p⁻¹) ^ 2 + nuCubic c (p ^ k) / p ^ (k + 1) +
  (1 - p⁻¹) * ∑_{j=1}^k nuCubic c (p ^ j) / p ^ j`. -/
theorem fS_prime_pow_div_eq (c : CubicCoeffs) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    fS c (p ^ k) / ((p : ℝ) ^ (2 * k)) =
      (1 + (p : ℝ)⁻¹) ^ 2 + (nuCubic c (p ^ k) : ℝ) / ((p : ℝ) ^ (k + 1)) +
        (1 - (p : ℝ)⁻¹) * ∑ j ∈ Finset.Icc 1 k, (nuCubic c (p ^ j) : ℝ) / ((p : ℝ) ^ j) := by
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp.pos
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  -- Define filtering sets D j for 0 ≤ j ≤ k on unimodular x ∈ (ZMod (p^k))³
  let D (j : ℕ) : Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k)) :=
    Finset.univ.filter fun x =>
      UnimodularMod3 (p ^ k) x ∧ p ^ j ∣ (q0Mod x).val ∧ p ^ j ∣ (q1Mod c x).val
  have hD_sub : ∀ {j : ℕ}, j < k → D (j + 1) ⊆ D j := by
    intro j _ x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2.1,
      (pow_dvd_pow p (Nat.le_succ j)).trans hx.2.2.1,
      (pow_dvd_pow p (Nat.le_succ j)).trans hx.2.2.2⟩
  -- Classify every x ∈ D 0 uniquely by padic-gcd exponent j ∈ {0, ..., k}
  let E (j : ℕ) : Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k)) :=
    if j < k then D j \ D (j + 1) else D k
  have hgcd_mem_E : ∀ x ∈ D 0, ∃! j ∈ Finset.range (k + 1), x ∈ E j := by
    intro x hx0
    have huni : UnimodularMod3 (p ^ k) x := (Finset.mem_filter.mp hx0).2.1
    set g : ℕ := Nat.gcd (q0Mod x).val (Nat.gcd (q1Mod c x).val (p ^ k))
    have hg_dvd_pk : g ∣ p ^ k := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    obtain ⟨j, hj_le, hg_eq⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd_pk
    have hx_Dj : ∀ i ≤ k, (x ∈ D i ↔ i ≤ j) := by
      intro i hik
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, huni, true_and]
      rw [← Nat.pow_dvd_pow_iff_le_right hp.one_lt, ← hg_eq]
      exact ⟨fun ⟨h0, h1⟩ => Nat.dvd_gcd h0 (Nat.dvd_gcd h1 (pow_dvd_pow p hik)),
        fun h => ⟨h.trans (Nat.gcd_dvd_left _ _),
          h.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))⟩⟩
    refine ⟨j, ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · dsimp [E]
      split_ifs with hjk
      · rw [Finset.mem_sdiff, hx_Dj j hjk.le, hx_Dj (j + 1) hjk]; omega
      · have hjk_eq : j = k := by omega
        rw [hjk_eq] at hx_Dj
        exact (hx_Dj k le_rfl).mpr le_rfl
    · rintro i ⟨hi_r, hi_E⟩
      have hik : i ≤ k := by rw [Finset.mem_range] at hi_r; omega
      dsimp [E] at hi_E
      split_ifs at hi_E with hik_lt
      · rw [Finset.mem_sdiff, hx_Dj i hik, hx_Dj (i + 1) hik_lt] at hi_E; omega
      · have hik_eq : i = k := by omega
        have hk_le_j : k ≤ j := (hx_Dj k le_rfl).mp hi_E
        omega
  -- Fiber size over each x ∈ E j
  let Y_of (x : ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k)) :
      Finset (ZMod (p ^ k) × ZMod (p ^ k)) :=
    Finset.univ.filter fun y => UnimodularMod2 (p ^ k) y ∧ y.1 * q0Mod x + y.2 * q1Mod c x = 0
  have hlocal_eq : #(localSurfacePts c (p ^ k)) = ∑ x ∈ D 0, #(Y_of x) := by
    unfold localSurfacePts
    simp only [hpk_pos.ne', ↓reduceDIte]
    have hbij : #(Finset.univ.filter fun q : (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k)) ×
        (ZMod (p ^ k) × ZMod (p ^ k)) =>
        UnimodularMod3 (p ^ k) q.1 ∧ UnimodularMod2 (p ^ k) q.2 ∧
          q.2.1 * (q.1.2.1 * q.1.2.2 - q.1.1 ^ 2) +
            q.2.2 * (q.1.1 * q.1.2.2 + (c.a1 : ZMod (p ^ k)) * q.1.1 ^ 2 +
              (c.a2 : ZMod (p ^ k)) * q.1.1 * q.1.2.1 +
              (c.a3 : ZMod (p ^ k)) * q.1.2.1 ^ 2) = 0) =
        #(D 0 |>.sigma Y_of) := by
      refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩)
        (fun ⟨x, y⟩ hq => ?_)
        (fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq => by
          cases Sigma.mk.inj_iff.mp heq with | intro h1 h2 =>
            subst h1; cases eq_of_heq h2; rfl)
        (fun ⟨x, y⟩ hq => ⟨(x, y), ?_, rfl⟩)
      · rw [Finset.mem_filter] at hq
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hq.2.1, by simp, by simp⟩,
          ⟨Finset.mem_univ _, hq.2.2.1, hq.2.2.2⟩⟩
      · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hq
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hq.1.2.1, hq.2.2.1, hq.2.2.2⟩
    rw [hbij, Finset.card_sigma]
  have hY_card : ∀ j ∈ Finset.range (k + 1), ∀ x ∈ E j,
      #(Y_of x) = if j < k then p ^ j * Nat.totient (p ^ k)
        else p ^ (k - 1) * (p + 1) * Nat.totient (p ^ k) := by
    intro j hj_r x hxE
    dsimp [E] at hxE
    split_ifs at hxE ⊢ with hjk
    · rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hxE
      have hd0 : p ^ j ∣ (q0Mod x).val := hxE.1.2.2.1
      have hd1 : p ^ j ∣ (q1Mod c x).val := hxE.1.2.2.2
      have hnot1 : ¬ (p ^ (j + 1) ∣ (q0Mod x).val ∧ p ^ (j + 1) ∣ (q1Mod c x).val) :=
        fun hb => hxE.2 ⟨Finset.mem_univ _, hxE.1.2.1, hb⟩
      have hgcd_eq : Nat.gcd (q0Mod x).val (Nat.gcd (q1Mod c x).val (p ^ k)) = p ^ j := by
        set g := Nat.gcd (q0Mod x).val (Nat.gcd (q1Mod c x).val (p ^ k))
        obtain ⟨i, hik, hgi⟩ := (Nat.dvd_prime_pow hp).mp
          ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _) : g ∣ p ^ k)
        have hji : j ≤ i := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
          (hgi ▸ Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 (pow_dvd_pow p hjk.le)))
        have hij : ¬ (j + 1 ≤ i) := fun hge => hnot1
          ⟨(pow_dvd_pow p hge).trans (hgi ▸ Nat.gcd_dvd_left _ _),
            (pow_dvd_pow p hge).trans (hgi ▸ (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))⟩
        have : i = j := by omega
        rwa [this] at hgi
      exact card_unimod2_linear_congr hp hjk hgcd_eq
    · rw [Finset.mem_filter] at hxE
      have hq0_0 : q0Mod x = 0 := by
        apply ZMod.val_injective
        rw [ZMod.val_zero]
        exact Nat.eq_zero_of_dvd_of_lt hxE.2.2.1 (q0Mod x).val_lt
      have hq1_0 : q1Mod c x = 0 := by
        apply ZMod.val_injective
        rw [ZMod.val_zero]
        exact Nat.eq_zero_of_dvd_of_lt hxE.2.2.2 (q1Mod c x).val_lt
      have hY_eq : Y_of x = Finset.univ.filter fun y => UnimodularMod2 (p ^ k) y := by
        ext y; simp [Y_of, hq0_0, hq1_0]
      rw [hY_eq, card_unimodularMod2_prime_pow hp hk]
  -- Partition D 0 into ⊔_{j=0}^k E j
  have hD0_disj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint E := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (E j₁) (E j₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hxD0 : x ∈ D 0 := by
      dsimp [E] at hx₁
      split_ifs at hx₁ with h1
      · have hxDj := (Finset.mem_sdiff.mp hx₁).1
        rw [Finset.mem_filter] at hxDj ⊢
        exact ⟨Finset.mem_univ _, hxDj.2.1, by simp, by simp⟩
      · rw [Finset.mem_filter] at hx₁ ⊢
        exact ⟨Finset.mem_univ _, hx₁.2.1, by simp, by simp⟩
    obtain ⟨j, _, hj_uniq⟩ := hgcd_mem_E x hxD0
    have h1 := hj_uniq j₁ ⟨Finset.mem_coe.mp hj₁, hx₁⟩
    have h2 := hj_uniq j₂ ⟨Finset.mem_coe.mp hj₂, hx₂⟩
    exact hne (h1.trans h2.symm)
  have hD0_bUnion : (Finset.range (k + 1)).biUnion E = D 0 := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨j, _, hxE⟩
      dsimp [E] at hxE
      split_ifs at hxE with h1
      · have hxDj := (Finset.mem_sdiff.mp hxE).1
        rw [Finset.mem_filter] at hxDj ⊢
        exact ⟨Finset.mem_univ _, hxDj.2.1, by simp, by simp⟩
      · rw [Finset.mem_filter] at hxE ⊢
        exact ⟨Finset.mem_univ _, hxE.2.1, by simp, by simp⟩
    · intro hx0
      obtain ⟨j, ⟨hjr, hxE⟩, _⟩ := hgcd_mem_E x hx0
      exact ⟨j, hjr, hxE⟩
  rw [← hD0_bUnion, Finset.sum_biUnion hD0_disj] at hlocal_eq
  -- Evaluate each sum_{x ∈ E j} #(Y_of x) in ℝ!
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos_r.ne'
  have htot_k_pos : 0 < Nat.totient (p ^ k) := Nat.totient_pos.mpr hpk_pos
  have htot_k_ne : (Nat.totient (p ^ k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htot_k_pos.ne'
  have htot_ratio : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (Nat.totient (p ^ j) : ℝ) / (Nat.totient (p ^ k) : ℝ) = ((p : ℝ) ^ (j - k : ℤ)) := by
    intro j hj1 hjk
    rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
    push_cast
    have hp1_ne : (p - 1 : ℕ) ≠ 0 := by have := hp.two_le; omega
    have hp1_ne_r : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp1_ne
    rw [mul_div_mul_right _ _ hp1_ne_r, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hp_ne]
    congr 1; omega
  let fM (j : ℕ) : ℝ := 1 + (nuCubic c (p ^ j) : ℝ)
  have hD_real : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (#(D j) : ℝ) = (p : ℝ) ^ (2 * k - 2 * j : ℤ) * (Nat.totient (p ^ k) : ℝ) * fM j := by
    intro j hj1 hjk
    rw [card_unimod3_q_dvd_prime_pow c hp hj1 hjk]
    push_cast
    have htr := (div_eq_iff htot_k_ne).mp (htot_ratio j hj1 hjk)
    dsimp [fM]
    calc (p : ℝ) ^ (3 * (k - j)) * ((Nat.totient (p ^ j) : ℝ) * (1 + (nuCubic c (p ^ j) : ℝ)))
        = ((p : ℝ) ^ ((3 * (k - j) : ℕ) : ℤ) * (p : ℝ) ^ (j - k : ℤ)) *
            (Nat.totient (p ^ k) : ℝ) * (1 + (nuCubic c (p ^ j) : ℝ)) := by
          rw [zpow_natCast, htr]; ring
      _ = (p : ℝ) ^ (2 * k - 2 * j : ℤ) * (Nat.totient (p ^ k) : ℝ) *
            (1 + (nuCubic c (p ^ j) : ℝ)) := by
          rw [← zpow_add₀ hp_ne]
          have hexp_eq : ((3 * (k - j) : ℕ) : ℤ) + ((j : ℤ) - (k : ℤ)) = 2 * (k : ℤ) - 2 * (j : ℤ) := by
            omega
          rw [hexp_eq]
  have hD0_real : (#(D 0) : ℝ) =
      (p : ℝ) ^ (2 * k) * (1 + (p : ℝ)⁻¹ + (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) := by
    have hD0_eq : D 0 = Finset.univ.filter fun x => UnimodularMod3 (p ^ k) x := by
      ext x; simp [D]
    rw [hD0_eq, card_unimodularMod3_prime_pow hp hk]
    push_cast
    have hp2k : (p : ℝ) ^ (2 * k) = (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hp2k]
    field_simp [hp_ne]
  -- Convert hlocal_eq to ℝ and divide by φ(p^k)^2 * p^(2k)
  unfold fS
  rw [hlocal_eq]
  push_cast
  rw [Finset.sum_range_succ]
  -- Split off j = k term and j < k terms
  have hterm_k : (∑ x ∈ E k, (#(Y_of x) : ℝ)) /
      (((Nat.totient (p ^ k) : ℝ) ^ 2) * ((p : ℝ) ^ (2 * k))) =
      (1 + (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℤ)) * fM k := by
    have hEk : ∀ x ∈ E k, (#(Y_of x) : ℝ) =
        ((p ^ (k - 1) * (p + 1) * Nat.totient (p ^ k) : ℕ) : ℝ) := by
      intro x hx
      rw [hY_card k (Finset.mem_range.mpr (Nat.lt_succ_self k)) x hx, ite_eq_right (lt_irrefl k)]
    rw [Finset.sum_congr rfl hEk, Finset.sum_const, nsmul_eq_mul]
    have hEk_def : E k = D k := by dsimp [E]; rw [ite_eq_right (lt_irrefl k)]
    rw [hEk_def, hD_real k hk le_rfl]
    push_cast
    have hpk1 : (p : ℝ) ^ (k - 1) = (p : ℝ) ^ (k - 1 : ℤ) := by
      rw [← zpow_natCast]; congr 1; omega
    have hp2k_z : (p : ℝ) ^ (2 * k) = (p : ℝ) ^ ((2 * k : ℕ) : ℤ) := (zpow_natCast _ _).symm
    rw [show (2 * (k : ℤ) - 2 * (k : ℤ) : ℤ) = 0 by ring, zpow_zero, one_mul, hpk1, hp2k_z]
    have hexp : (p : ℝ) ^ (k - 1 : ℤ) * ((p : ℝ) + 1) / (p : ℝ) ^ ((2 * k : ℕ) : ℤ) =
        (1 + (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℤ)) := by
      rw [zpow_sub₀ hp_ne, zpow_one, zpow_neg, zpow_natCast, zpow_natCast, pow_mul']
      field_simp [hp_ne]
    calc ((Nat.totient (p ^ k) : ℝ) * fM k *
          ((p : ℝ) ^ (k - 1 : ℤ) * ((p : ℝ) + 1) * (Nat.totient (p ^ k) : ℝ))) /
          ((Nat.totient (p ^ k) : ℝ) ^ 2 * (p : ℝ) ^ ((2 * k : ℕ) : ℤ))
        = fM k * ((p : ℝ) ^ (k - 1 : ℤ) * ((p : ℝ) + 1) / (p : ℝ) ^ ((2 * k : ℕ) : ℤ)) := by
          field_simp [htot_k_ne, hp_ne]
      _ = (1 + (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℤ)) * fM k := by rw [hexp]; ring
  have hterm_lt : ∀ j ∈ Finset.range k,
      (∑ x ∈ E j, (#(Y_of x) : ℝ)) /
        (((Nat.totient (p ^ k) : ℝ) ^ 2) * ((p : ℝ) ^ (2 * k))) =
        if j = 0 then (1 + (p : ℝ)⁻¹ + (p : ℝ)⁻¹ ^ 2) - (p : ℝ) ^ (-2 : ℤ) * fM 1
        else (p : ℝ) ^ (-(j : ℤ)) * fM j - (p : ℝ) ^ (-(j : ℤ) - 2) * fM (j + 1) := by
    intro j hj_r
    have hjk : j < k := Finset.mem_range.mp hj_r
    have hEj : ∀ x ∈ E j, (#(Y_of x) : ℝ) = ((p ^ j * Nat.totient (p ^ k) : ℕ) : ℝ) := by
      intro x hx
      rw [hY_card j (Finset.mem_range.mpr (by omega)) x hx, ite_eq_left hjk]
    rw [Finset.sum_congr rfl hEj, Finset.sum_const, nsmul_eq_mul]
    have hEj_card : (#(E j) : ℝ) = (#(D j) : ℝ) - (#(D (j + 1)) : ℝ) := by
      dsimp [E]; rw [ite_eq_left hjk, Finset.card_sdiff_of_subset (hD_sub hjk),
        Nat.cast_sub (Finset.card_le_card (hD_sub hjk))]
    rw [hEj_card]
    push_cast
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl, hD0_real, hD_real 1 (by omega) hk]
      simp only [pow_zero, one_mul, Nat.cast_one]
      have hp2k_sub : (p : ℝ) ^ (2 * (k : ℤ) - 2 * 1) = (p : ℝ) ^ (2 * k) * (p : ℝ) ^ (-2 : ℤ) := by
        have hexp0 : (2 * (k : ℤ) - 2 * 1 : ℤ) = ((2 * k : ℕ) : ℤ) + (-2 : ℤ) := by omega
        rw [hexp0, zpow_add₀ hp_ne, zpow_natCast]
      rw [hp2k_sub]
      field_simp [htot_k_ne, hp_ne]
    · rw [ite_eq_right hj0, hD_real j (by omega) hjk.le, hD_real (j + 1) (by omega) hjk]
      have hz1 : (p : ℝ) ^ (2 * (k : ℤ) - 2 * (j : ℤ)) * (p : ℝ) ^ j / (p : ℝ) ^ (2 * k) =
          (p : ℝ) ^ (-(j : ℤ)) := by
        rw [← zpow_natCast (p : ℝ) j, ← zpow_natCast (p : ℝ) (2 * k),
          ← zpow_add₀ hp_ne, ← zpow_sub₀ hp_ne]
        congr 1; omega
      have hz2 : (p : ℝ) ^ (2 * (k : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) * (p : ℝ) ^ j / (p : ℝ) ^ (2 * k) =
          (p : ℝ) ^ (-(j : ℤ) - 2) := by
        rw [← zpow_natCast (p : ℝ) j, ← zpow_natCast (p : ℝ) (2 * k),
          ← zpow_add₀ hp_ne, ← zpow_sub₀ hp_ne]
        congr 1; omega
      calc (((p : ℝ) ^ (2 * (k : ℤ) - 2 * (j : ℤ)) * (Nat.totient (p ^ k) : ℝ) * fM j -
              (p : ℝ) ^ (2 * (k : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) * (Nat.totient (p ^ k) : ℝ) * fM (j + 1)) *
            ((p : ℝ) ^ j * (Nat.totient (p ^ k) : ℝ))) /
            ((Nat.totient (p ^ k) : ℝ) ^ 2 * (p : ℝ) ^ (2 * k))
          = ((p : ℝ) ^ (2 * (k : ℤ) - 2 * (j : ℤ)) * (p : ℝ) ^ j / (p : ℝ) ^ (2 * k)) * fM j -
              ((p : ℝ) ^ (2 * (k : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) * (p : ℝ) ^ j / (p : ℝ) ^ (2 * k)) *
                fM (j + 1) := by
            field_simp [htot_k_ne, hp_ne]
        _ = (p : ℝ) ^ (-(j : ℤ)) * fM j - (p : ℝ) ^ (-(j : ℤ) - 2) * fM (j + 1) := by
            rw [hz1, hz2]
  have hdiv_lhs : (((Nat.totient (p ^ k) : ℝ) ^ 2)⁻¹ *
      ((∑ x ∈ Finset.range k, ∑ y ∈ E x, (#(Y_of y) : ℝ)) + ∑ y ∈ E k, (#(Y_of y) : ℝ))) /
      ((p : ℝ) ^ (2 * k)) =
      (∑ j ∈ Finset.range k,
        (∑ x ∈ E j, (#(Y_of x) : ℝ)) / (((Nat.totient (p ^ k) : ℝ) ^ 2) * ((p : ℝ) ^ (2 * k)))) +
      (∑ x ∈ E k, (#(Y_of x) : ℝ)) / (((Nat.totient (p ^ k) : ℝ) ^ 2) * ((p : ℝ) ^ (2 * k))) := by
    rw [inv_mul_eq_div, div_div, add_div, Finset.sum_div]
  rw [hdiv_lhs, Finset.sum_congr rfl hterm_lt, hterm_k]
  -- Telescope by induction on k ≥ 1!
  have htele : ∀ m : ℕ, 1 ≤ m →
      (∑ j ∈ Finset.range m,
        (if j = 0 then (1 + (p : ℝ)⁻¹ + (p : ℝ)⁻¹ ^ 2) - (p : ℝ) ^ (-2 : ℤ) * fM 1
          else (p : ℝ) ^ (-(j : ℤ)) * fM j - (p : ℝ) ^ (-(j : ℤ) - 2) * fM (j + 1))) +
        (1 + (p : ℝ)⁻¹) * (p : ℝ) ^ (-(m : ℤ)) * fM m =
      (1 + (p : ℝ)⁻¹) ^ 2 + (nuCubic c (p ^ m) : ℝ) / ((p : ℝ) ^ (m + 1)) +
        (1 - (p : ℝ)⁻¹) * ∑ j ∈ Finset.Icc 1 m, (nuCubic c (p ^ j) : ℝ) / ((p : ℝ) ^ j) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte,
        Finset.Icc_self, pow_one, Nat.cast_one, zpow_neg_one]
      dsimp [fM]
      have hz2 : (p : ℝ) ^ (-2 : ℤ) = ((p : ℝ) ^ 2)⁻¹ := by norm_num [zpow_neg]
      rw [hz2, pow_one]
      field_simp [hp_ne]
      ring
    | succ m hm ih =>
      rw [Finset.sum_range_succ, ite_eq_right (by omega : m ≠ 0)]
      have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_succ, Finset.sum_insert (by simp)]
      have hdiff_step :
          ((p : ℝ) ^ (-(m : ℤ)) * fM m - (p : ℝ) ^ (-(m : ℤ) - 2) * fM (m + 1)) +
            (1 + (p : ℝ)⁻¹) * (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * fM (m + 1) -
            (1 + (p : ℝ)⁻¹) * (p : ℝ) ^ (-(m : ℤ)) * fM m =
          (nuCubic c (p ^ (m + 1)) : ℝ) / ((p : ℝ) ^ (m + 2)) -
            (nuCubic c (p ^ m) : ℝ) / ((p : ℝ) ^ (m + 1)) +
            (1 - (p : ℝ)⁻¹) * ((nuCubic c (p ^ (m + 1)) : ℝ) / ((p : ℝ) ^ (m + 1))) := by
        have hz_m : (p : ℝ) ^ (-(m : ℤ)) = ((p : ℝ) ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
        have hz_m1 : (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = ((p : ℝ) ^ (m + 1))⁻¹ := by
          rw [zpow_neg, zpow_natCast]
        have hz_m2 : (p : ℝ) ^ (-(m : ℤ) - 2) = ((p : ℝ) ^ (m + 2))⁻¹ := by
          have : (-(m : ℤ) - 2 : ℤ) = -((m + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [this, zpow_neg, zpow_natCast]
        rw [hz_m, hz_m1, hz_m2]
        dsimp [fM]
        rw [pow_succ (p : ℝ) (m + 1), pow_succ (p : ℝ) m]
        field_simp [hp_ne]
        ring
      linear_combination ih + hdiff_step
  exact htele k hk

/-- Summability of `j ↦ nuCubic c (p ^ (j + 1)) / p ^ (j + 1)` at every prime `p` (good or bad)
under `NoRatRoot c`. -/
lemma summable_nuCubic_div_prime_pow {c : CubicCoeffs} (hc : NoRatRoot c) {p : ℕ}
    (hp : p.Prime) :
    Summable (fun j : ℕ => (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1))) := by
  set M : ℝ := ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hp_inv_nn : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hgeom : Summable (fun j : ℕ => (M * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ j) :=
    (summable_geometric_of_lt_one hp_inv_nn hp_inv_lt1).mul_left _
  refine hgeom.of_nonneg_of_le (fun j => by positivity) fun j => ?_
  have hnu_le : (nuCubic c (p ^ (j + 1)) : ℝ) ≤ M := by
    exact Nat.cast_le.mpr (nuCubic_prime_pow_le hc hp (j + 1))
  calc (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1))
      ≤ M / ((p : ℝ) ^ (j + 1)) := div_le_div_of_nonneg_right hnu_le (by positivity)
    _ = (M * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ j := by
        rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]; ring

/-- Explicit `Tendsto` theorem for the local `p`-adic Tamagawa sequence at **every** prime `p`
(including `p = 2, 3` and primes dividing `discCubic c`). -/
theorem tendsto_padicDensitySeq {c : CubicCoeffs} (hc : NoRatRoot c) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun k : ℕ => (1 - (p : ℝ)⁻¹) ^ 3 * (fS c (p ^ k) / ((p : ℝ) ^ (2 * k))))
      atTop
      (𝓝 ((1 - (p : ℝ)⁻¹) ^ 3 *
        ((1 + (p : ℝ)⁻¹) ^ 2 +
          (1 - (p : ℝ)⁻¹) *
            ∑' j : ℕ, (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1))))) := by
  set M : ℝ := ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hp_inv_nn : 0 ≤ (p : ℝ)⁻¹ := by positivity
  -- Tail nuCubic c (p^k) / p^(k+1) → 0
  have htail : Tendsto (fun k : ℕ => (nuCubic c (p ^ k) : ℝ) / ((p : ℝ) ^ (k + 1)))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ => (M * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp_inv_nn hp_inv_lt1).const_mul
        (M * (p : ℝ)⁻¹)
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hupper
    have hnu_le : (nuCubic c (p ^ k) : ℝ) ≤ M := by
      exact Nat.cast_le.mpr (nuCubic_prime_pow_le hc hp k)
    calc (nuCubic c (p ^ k) : ℝ) / ((p : ℝ) ^ (k + 1))
        ≤ M / ((p : ℝ) ^ (k + 1)) := div_le_div_of_nonneg_right hnu_le (by positivity)
      _ = (M * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ k := by
          rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]; ring
  -- Partial sum ∑_{j ∈ range k} nuCubic c (p^(j+1)) / p^(j+1) → tsum
  have hsum := (summable_nuCubic_div_prime_pow hc hp).hasSum.tendsto_sum_nat
  have hcomb := (((tendsto_const_nhds (x := (1 + (p : ℝ)⁻¹) ^ 2)).add htail).add
    (hsum.const_mul (1 - (p : ℝ)⁻¹))).const_mul ((1 - (p : ℝ)⁻¹) ^ 3)
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [fS_prime_pow_div_eq c hp hk]
  have hsum_eq : (∑ j ∈ Finset.range k, (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1))) =
      ∑ j ∈ Finset.Icc 1 k, (nuCubic c (p ^ j) : ℝ) / ((p : ℝ) ^ j) := by
    refine Finset.sum_bij (fun j _ => j + 1)
      (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun j hj => by
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ => rfl)
  rw [hsum_eq]

/-- Exact series formula for `tauAdic c p` at **every** prime `p` (good or bad). -/
theorem tauAdic_eq_series {c : CubicCoeffs} (hc : NoRatRoot c) {p : ℕ} (hp : p.Prime) :
    tauAdic c p =
      (1 - (p : ℝ)⁻¹) ^ 3 *
        ((1 + (p : ℝ)⁻¹) ^ 2 +
          (1 - (p : ℝ)⁻¹) *
            ∑' j : ℕ, (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1))) := by
  unfold tauAdic
  exact (tendsto_padicDensitySeq hc hp).limUnder_eq

/-- Strict positivity `0 < tauAdic c p` at **every** prime `p` (good or bad). -/
theorem tauAdic_pos {c : CubicCoeffs} (hc : NoRatRoot c) {p : ℕ} (hp : p.Prime) :
    0 < tauAdic c p := by
  rw [tauAdic_eq_series hc hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1mp : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have htsum_nn : 0 ≤ ∑' j : ℕ, (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1)) :=
    tsum_nonneg fun j => by positivity
  have hinner_pos : 0 < (1 + (p : ℝ)⁻¹) ^ 2 +
      (1 - (p : ℝ)⁻¹) * ∑' j : ℕ, (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1)) :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg h1mp.le htsum_nn)
  exact mul_pos (pow_pos h1mp 3) hinner_pos

/-- Closed-form formula for `tauAdic c p` at every good prime `p ∤ discCubic c`:
`tauAdic c p = (1 - p⁻¹)³ * (1 + (2 + nuCubic c p) / p + p⁻²)`. -/
theorem tauAdic_of_coprime {c : CubicCoeffs} (hc : NoRatRoot c) {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (discCubic c).natAbs) :
    tauAdic c p =
      (1 - (p : ℝ)⁻¹) ^ 3 * (1 + (2 + (nuCubic c p : ℝ)) / (p : ℝ) + (p : ℝ)⁻¹ ^ 2) := by
  rw [tauAdic_eq_series hc hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hp_inv_nn : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have h1mp_ne : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
  have hconst_nu : (fun j : ℕ => (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1))) =
      fun j : ℕ => ((nuCubic c p : ℝ) * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ j := by
    ext j
    rw [nuCubic_prime_pow_of_coprime_disc c hp hcop (Nat.le_add_left 1 j),
      pow_succ', div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [hconst_nu, tsum_mul_left, tsum_geometric_of_lt_one hp_inv_nn hp_inv_lt1]
  congr 1
  calc (1 + (p : ℝ)⁻¹) ^ 2 +
        (1 - (p : ℝ)⁻¹) * ((nuCubic c p : ℝ) * (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹)
      = (1 + (p : ℝ)⁻¹) ^ 2 +
          ((nuCubic c p : ℝ) * (p : ℝ)⁻¹) * ((1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹)⁻¹) := by ring
    _ = (1 + (p : ℝ)⁻¹) ^ 2 + (nuCubic c p : ℝ) * (p : ℝ)⁻¹ := by
        rw [mul_inv_cancel₀ h1mp_ne, mul_one]
    _ = 1 + (2 + (nuCubic c p : ℝ)) / (p : ℝ) + (p : ℝ)⁻¹ ^ 2 := by
        field_simp [hp_ne]; ring

end QuinticDelPezzoOneThreeManin
