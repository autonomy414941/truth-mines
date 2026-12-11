import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Wilson

/-!
# Algebraic CM Derivations, Cartier–Hasse Periodicity, Lemniscate Inert-Prime Divisibility, and Splitting Moduli

Develops the arithmetic foundation of the complex-multiplication (CM) divisibility mechanism
underlying the analytic-arithmetic approach to `ExtendedRiemannHypothesis.lean` (Statement 1 of
Alpöge's 7 December 2026 Lean 4 archive; cf. Rubinstein's `rh-outline.tex` §§3, 7, 16):

1. **Algebraic Lemniscate CM Derivation and Four-Fold Parity Vanishing
   (`lemDeriv_lemMul`, `lemniscateCoeff_eq_zero_of_mod_four_ne_one`, `lemniscateCoeff_small_values`)**:
   Models the coordinate ring `R[x, y] / (y^2 - (1 - x^4))` of the lemniscate CM curve (`End ≅ ℤ[i]`)
   on `R[X] × R[X]` with exact ring derivation `D(x) = y`, `D(y) = -2 x^3`, proves the Leibniz rule,
   functoriality under arbitrary ring homomorphisms, four-fold CM grading (`A_a = 0` unless
   `a % 4 = 1`), and certified values `A_1 = 1`, `A_5 = -12`, `A_9 = 3024`.
2. **Cartier `p`-Curvature Periodicity and Finite-Polynomial Hasse Invariant Extraction
   (`lemniscateCoeff_periodicity_mod_prime`, `lemniscateCoeff_prime_mod_eq_hasse`,
   `lemniscate_inert_prime_dvd_all_ge`, `lemniscate_split_prime_not_dvd_orbit`)**:
   Proves purely in `(ZMod p)[X]` (without formal power series, via the finite truncating lift
   `Y_p(X) = (1 - X^4)^((p + 1) / 2)` and Wilson's theorem) that for every odd prime `p`:
   - `A_{a + p - 1} ≡ A_p * A_a (mod p)` for all `a ≥ 1`;
   - at every **inert** prime `p % 4 = 3` of `ℚ(i)` (supersingular reduction), `p ∣ A_p` and hence
     `p ∣ A_n` for **every** derivative order `n ≥ p`;
   - at every **split** prime `p % 4 = 1` of `ℚ(i)` (ordinary reduction),
     `A_p ≡ (-1)^((p - 1) / 4) * ((p - 1) / 2).choose ((p - 1) / 4) ≢ 0 (mod p)`, so
     `¬ (p : ℤ) ∣ A_{1 + k * (p - 1)}` for all `k ≥ 0`.
3. **Universal Dirichlet Splitting-Modulus Reciprocity and Minimal Modulus `1680`
   (`cm_splitting_modulus_jacobi_eq_one`, `cm_minimal_base_modulus_1680_iff`)**:
   Proves via quadratic reciprocity that for **any** modulus `Q'` divisible by `16` (including
   `1680`, `18480 = 1680 * 11`, and `1680 * q_χ` for every Dirichlet modulus `q_χ ≥ 1`) and any odd
   `d` with `d % Q' = Q' / 2 - 1`, `d % 8 = 7` and `jacobiSym ℓ d = 1` for `ℓ = 2` and every odd
   prime `ℓ ∣ Q'` (with `-d` a nonzero quadratic residue modulo `ℓ`), and characterizes `1680` as
   the unique divisibility-minimal modulus satisfying `(16 ∣ Q' ∧ 3 ∣ Q' ∧ 5040 ∣ 3 * Q')`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ErhCmTwoScaleAndNonCmBarriers

open Polynomial

private lemma poly_eval_zero {R : Type*} [CommRing R] (P : R[X]) :
    P.eval 0 = P.coeff 0 :=
  (coeff_zero_eq_eval_zero P).symm

private lemma deriv_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    derivative ((X : R[X]) ^ n) = (n : R[X]) * X ^ (n - 1) := by
  rw [derivative_X_pow, C_eq_natCast]

/-! ## Algebraic lemniscate CM coordinate ring `R[X] ⊕ R[X] · Y` (`Y^2 = 1 - X^4`) -/

/-- Multiplication on `R[X] × R[X]` modeling `(f₁ + g₁ Y)(f₂ + g₂ Y)` with `Y^2 = 1 - X^4`. -/
noncomputable def lemMul {R : Type*} [CommRing R]
    (u v : R[X] × R[X]) : R[X] × R[X] :=
  (u.1 * v.1 + (1 - X ^ 4) * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)

/-- The invariant CM derivation `D(f + g Y) = ((1 - X^4) g' - 2 X^3 g) + f' Y` satisfying
`D(X) = Y` and `D(Y) = -2 X^3`. -/
noncomputable def lemDeriv {R : Type*} [CommRing R]
    (u : R[X] × R[X]) : R[X] × R[X] :=
  ((1 - X ^ 4) * derivative u.2 - 2 * X ^ 3 * u.2, derivative u.1)

/-- Evaluation at the origin `(x, y) = (0, 1)` on the lemniscate curve `y^2 = 1 - x^4`. -/
noncomputable def lemEvalOrigin {R : Type*} [CommRing R] (u : R[X] × R[X]) : R :=
  u.1.eval 0 + u.2.eval 0

/-- The `a`-th derivative `A_a = sl^(a)(0) ∈ ℤ` of the lemniscate sine at `0`. -/
noncomputable def lemniscateCoeff (a : ℕ) : ℤ :=
  lemEvalOrigin (lemDeriv^[a] (X, (0 : ℤ[X])))

theorem lemDeriv_zero {R : Type*} [CommRing R] :
    lemDeriv ((0 : R[X] × R[X])) = 0 := by
  apply Prod.ext <;> simp [lemDeriv]

theorem lemDeriv_add {R : Type*} [CommRing R] (u v : R[X] × R[X]) :
    lemDeriv (u + v) = lemDeriv u + lemDeriv v := by
  apply Prod.ext
  · simp only [lemDeriv, Prod.fst_add, Prod.snd_add, derivative_add]; ring
  · simp only [lemDeriv, Prod.fst_add, Prod.snd_add, derivative_add]

theorem lemDeriv_sub {R : Type*} [CommRing R] (u v : R[X] × R[X]) :
    lemDeriv (u - v) = lemDeriv u - lemDeriv v := by
  apply Prod.ext
  · simp only [lemDeriv, Prod.fst_sub, Prod.snd_sub, derivative_sub]; ring
  · simp only [lemDeriv, Prod.fst_sub, Prod.snd_sub, derivative_sub]

theorem lemDeriv_smul {R : Type*} [CommRing R] (c : R) (u : R[X] × R[X]) :
    lemDeriv (c • u) = c • lemDeriv u := by
  apply Prod.ext
  · simp only [lemDeriv, Prod.smul_fst, Prod.smul_snd, Polynomial.smul_eq_C_mul, derivative_C_mul]
    ring
  · simp only [lemDeriv, Prod.smul_fst, Prod.smul_snd, Polynomial.smul_eq_C_mul, derivative_C_mul]

theorem lemDeriv_iterate_add {R : Type*} [CommRing R] (n : ℕ) (u v : R[X] × R[X]) :
    lemDeriv^[n] (u + v) = lemDeriv^[n] u + lemDeriv^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, lemDeriv_add, ih]

theorem lemDeriv_iterate_smul {R : Type*} [CommRing R] (n : ℕ) (c : R) (u : R[X] × R[X]) :
    lemDeriv^[n] (c • u) = c • lemDeriv^[n] u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, lemDeriv_smul, ih]

theorem lemDeriv_iterate_zero {R : Type*} [CommRing R] (n : ℕ) :
    lemDeriv^[n] ((0 : R[X] × R[X])) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, lemDeriv_zero]

private lemma lemDeriv_iterate_one {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    lemDeriv^[n] ((1 : R[X]), (0 : R[X])) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hd0 : lemDeriv ((1 : R[X]), (0 : R[X])) = 0 := by
    apply Prod.ext <;> simp [lemDeriv]
  rw [hd0, lemDeriv_iterate_zero]

theorem lemMul_add_right {R : Type*} [CommRing R] (u v w : R[X] × R[X]) :
    lemMul u (v + w) = lemMul u v + lemMul u w := by
  apply Prod.ext <;> simp only [lemMul, Prod.fst_add, Prod.snd_add] <;> ring

theorem lemMul_add_left {R : Type*} [CommRing R] (u v w : R[X] × R[X]) :
    lemMul (u + v) w = lemMul u w + lemMul v w := by
  apply Prod.ext <;> simp only [lemMul, Prod.fst_add, Prod.snd_add] <;> ring

theorem lemMul_smul_left {R : Type*} [CommRing R] (c : R) (u v : R[X] × R[X]) :
    lemMul (c • u) v = c • lemMul u v := by
  apply Prod.ext <;>
    simp only [lemMul, Prod.smul_fst, Prod.smul_snd, Polynomial.smul_eq_C_mul] <;>
    ring

theorem lemMul_smul_right {R : Type*} [CommRing R] (c : R) (u v : R[X] × R[X]) :
    lemMul u (c • v) = c • lemMul u v := by
  apply Prod.ext <;>
    simp only [lemMul, Prod.smul_fst, Prod.smul_snd, Polynomial.smul_eq_C_mul] <;>
    ring

/-- **Exact Leibniz Rule for the Lemniscate CM Derivation**: `D` is a derivation with respect to
`lemMul` (`Y^2 = 1 - X^4`). -/
theorem lemDeriv_lemMul {R : Type*} [CommRing R] (u v : R[X] × R[X]) :
    lemDeriv (lemMul u v) = lemMul (lemDeriv u) v + lemMul u (lemDeriv v) := by
  have hd1x4 : derivative (1 - (X : R[X]) ^ 4) = -4 * X ^ 3 := by
    rw [derivative_sub, derivative_one, deriv_X_pow]
    push_cast
    ring
  apply Prod.ext
  · simp only [lemDeriv, lemMul, Prod.fst_add, derivative_add, derivative_mul]
    ring
  · simp only [lemDeriv, lemMul, Prod.snd_add, derivative_add, derivative_mul, hd1x4]
    ring

/-- Functoriality of `lemDeriv` under any ring homomorphism `φ : R →+* S`. -/
noncomputable def mapLem {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : R[X] × R[X]) : S[X] × S[X] :=
  (u.1.map φ, u.2.map φ)

theorem mapLem_lemDeriv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : R[X] × R[X]) :
    mapLem φ (lemDeriv u) = lemDeriv (mapLem φ u) := by
  apply Prod.ext <;> simp [mapLem, lemDeriv, Polynomial.derivative_map]

theorem mapLem_lemDeriv_iterate {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (u : R[X] × R[X]) :
    mapLem φ (lemDeriv^[n] u) = lemDeriv^[n] (mapLem φ u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, mapLem_lemDeriv, ih]

theorem ringHom_lemniscateCoeff {R : Type*} [CommRing R] (a : ℕ) :
    (lemniscateCoeff a : R) = lemEvalOrigin (lemDeriv^[a] (X, (0 : R[X]))) := by
  let φ : ℤ →+* R := Int.castRingHom R
  change φ (lemEvalOrigin (lemDeriv^[a] (X, (0 : ℤ[X])))) = _
  unfold lemEvalOrigin
  rw [map_add, poly_eval_zero, poly_eval_zero, poly_eval_zero, poly_eval_zero]
  have hmap := mapLem_lemDeriv_iterate φ a (X, (0 : ℤ[X]))
  have hx : mapLem φ (X, (0 : ℤ[X])) = (X, (0 : R[X])) := by
    apply Prod.ext <;> simp [mapLem]
  rw [hx] at hmap
  have h1 : ((lemDeriv^[a] (X, (0 : ℤ[X]))).1).map φ = (lemDeriv^[a] (X, (0 : R[X]))).1 :=
    congrArg Prod.fst hmap
  have h2 : ((lemDeriv^[a] (X, (0 : ℤ[X]))).2).map φ = (lemDeriv^[a] (X, (0 : R[X]))).2 :=
    congrArg Prod.snd hmap
  rw [← coeff_map, ← coeff_map, h1, h2]

/-! ## Four-fold CM grading (`A_a = 0` unless `a ≡ 1 (mod 4)`) and certified small values -/

private lemma lemDeriv_fourfold_grading :
    ∀ a : ℕ,
      (∀ d : ℕ, (lemDeriv^[a] (X, (0 : ℤ[X]))).1.coeff d ≠ 0 → (d + a) % 4 = 1) ∧
      (∀ d : ℕ, (lemDeriv^[a] (X, (0 : ℤ[X]))).2.coeff d ≠ 0 → (d + a) % 4 = 1)
  | 0 => by
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · simp only [Function.iterate_zero_apply, coeff_X] at hd
      split_ifs at hd with h1
      · subst h1; rfl
      · exact False.elim (hd rfl)
    · simp at hd
  | a + 1 => by
    obtain ⟨ih1, ih2⟩ := lemDeriv_fourfold_grading a
    rw [Function.iterate_succ_apply']
    set u := lemDeriv^[a] (X, (0 : ℤ[X]))
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · dsimp [lemDeriv] at hd
      have hrewrite :
          (1 - (X : ℤ[X]) ^ 4) * derivative u.2 - 2 * X ^ 3 * u.2 =
            derivative u.2 - derivative u.2 * X ^ 4 - C 2 * (u.2 * X ^ 3) := by
        have h2 : (2 : ℤ[X]) = C 2 := by simp
        rw [h2]
        ring
      rw [hrewrite, coeff_sub, coeff_sub, coeff_C_mul] at hd
      by_cases h_d1 : (derivative u.2).coeff d ≠ 0
      · rw [coeff_derivative] at h_d1
        have hne : u.2.coeff (d + 1) ≠ 0 := fun h0 => by simp [h0] at h_d1
        have hm := ih2 (d + 1) hne
        omega
      · push Not at h_d1
        rw [h_d1] at hd
        by_cases h_d2 : (derivative u.2 * (X : ℤ[X]) ^ 4).coeff d ≠ 0
        · rw [coeff_mul_X_pow'] at h_d2
          split_ifs at h_d2 with hge
          · rw [coeff_derivative] at h_d2
            have hne : u.2.coeff (d - 4 + 1) ≠ 0 := fun h0 => by simp [h0] at h_d2
            have hm := ih2 (d - 4 + 1) hne
            omega
          · exact False.elim (h_d2 rfl)
        · push Not at h_d2
          rw [h_d2] at hd
          have hne3 : (u.2 * (X : ℤ[X]) ^ 3).coeff d ≠ 0 := fun h0 => by simp [h0] at hd
          rw [coeff_mul_X_pow'] at hne3
          split_ifs at hne3 with hge
          · have hm := ih2 (d - 3) hne3
            omega
          · exact False.elim (hne3 rfl)
    · dsimp [lemDeriv] at hd
      rw [coeff_derivative] at hd
      have hne : u.1.coeff (d + 1) ≠ 0 := fun h0 => by simp [h0] at hd
      have hm := ih1 (d + 1) hne
      omega

/-- **Four-Fold CM Parity Vanishing**: `A_a = 0` unless `a % 4 = 1`. -/
theorem lemniscateCoeff_eq_zero_of_mod_four_ne_one {a : ℕ} (ha : a % 4 ≠ 1) :
    lemniscateCoeff a = 0 := by
  obtain ⟨h1, h2⟩ := lemDeriv_fourfold_grading a
  unfold lemniscateCoeff lemEvalOrigin
  rw [poly_eval_zero, poly_eval_zero]
  have hc1 : (lemDeriv^[a] (X, (0 : ℤ[X]))).1.coeff 0 = 0 := by
    by_contra hne
    have := h1 0 hne
    omega
  have hc2 : (lemDeriv^[a] (X, (0 : ℤ[X]))).2.coeff 0 = 0 := by
    by_contra hne
    have := h2 0 hne
    omega
  omega

/-- Certified values `A_1 = 1`, `A_5 = -12`, `A_9 = 3024` matching Hurwitz's lemniscate expansion. -/
theorem lemniscateCoeff_small_values :
    lemniscateCoeff 1 = 1 ∧ lemniscateCoeff 5 = -12 ∧ lemniscateCoeff 9 = 3024 := by
  have stepPoly : ∀ P : ℤ[X],
      lemDeriv (lemDeriv (0, P)) =
        (0, derivative ((1 - X ^ 4) * derivative P - 2 * X ^ 3 * P)) := by
    intro P
    apply Prod.ext <;> simp [lemDeriv]
  have h1 : lemDeriv^[1] (X, (0 : ℤ[X])) = (0, 1) := by
    apply Prod.ext <;> simp [lemDeriv]
  have h3 : lemDeriv^[3] (X, (0 : ℤ[X])) = (0, -6 * X ^ 2) := by
    change lemDeriv (lemDeriv (lemDeriv^[1] (X, (0 : ℤ[X])))) = _
    rw [h1, stepPoly]
    apply Prod.ext
    · rfl
    · rw [derivative_one, mul_zero, zero_sub, mul_one, derivative_neg, derivative_mul,
        show derivative (2 : ℤ[X]) = 0 from derivative_ofNat 2, zero_mul, zero_add,
        deriv_X_pow]
      push_cast
      ring
  have h5 : lemDeriv^[5] (X, (0 : ℤ[X])) = (0, -12 + 120 * X ^ 4) := by
    change lemDeriv (lemDeriv (lemDeriv^[3] (X, (0 : ℤ[X])))) = _
    rw [h3, stepPoly]
    apply Prod.ext
    · rfl
    · have hd1 : derivative (-6 * (X : ℤ[X]) ^ 2) = -12 * X := by
        rw [derivative_mul, show derivative (-6 : ℤ[X]) = 0 by
            rw [derivative_neg, derivative_ofNat, neg_zero],
          zero_mul, zero_add, deriv_X_pow]
        push_cast
        ring
      have halg : (1 - (X : ℤ[X]) ^ 4) * (-12 * X) - 2 * X ^ 3 * (-6 * X ^ 2) =
          -12 * X + 24 * X ^ 5 := by ring
      rw [hd1, halg, derivative_add, derivative_mul, derivative_mul,
        show derivative (-12 : ℤ[X]) = 0 by rw [derivative_neg, derivative_ofNat, neg_zero],
        show derivative (24 : ℤ[X]) = 0 from derivative_ofNat 24,
        zero_mul, zero_mul, zero_add, zero_add, derivative_X, deriv_X_pow]
      push_cast
      ring
  have h7 : lemDeriv^[7] (X, (0 : ℤ[X])) = (0, 1512 * X ^ 2 - 5040 * X ^ 6) := by
    change lemDeriv (lemDeriv (lemDeriv^[5] (X, (0 : ℤ[X])))) = _
    rw [h5, stepPoly]
    apply Prod.ext
    · rfl
    · have hd1 : derivative (-12 + 120 * (X : ℤ[X]) ^ 4) = 480 * X ^ 3 := by
        rw [derivative_add, show derivative (-12 : ℤ[X]) = 0 by
            rw [derivative_neg, derivative_ofNat, neg_zero],
          zero_add, derivative_mul, show derivative (120 : ℤ[X]) = 0 from derivative_ofNat 120,
          zero_mul, zero_add, deriv_X_pow]
        push_cast
        ring
      have halg : (1 - (X : ℤ[X]) ^ 4) * (480 * X ^ 3) - 2 * X ^ 3 * (-12 + 120 * X ^ 4) =
          504 * X ^ 3 - 720 * X ^ 7 := by ring
      rw [hd1, halg, derivative_sub, derivative_mul, derivative_mul,
        show derivative (504 : ℤ[X]) = 0 from derivative_ofNat 504,
        show derivative (720 : ℤ[X]) = 0 from derivative_ofNat 720,
        zero_mul, zero_mul, zero_add, zero_add, deriv_X_pow, deriv_X_pow]
      push_cast
      ring
  have h9 : lemDeriv^[9] (X, (0 : ℤ[X])) =
      (0, 3024 - 181440 * X ^ 4 + 362880 * X ^ 8) := by
    change lemDeriv (lemDeriv (lemDeriv^[7] (X, (0 : ℤ[X])))) = _
    rw [h7, stepPoly]
    apply Prod.ext
    · rfl
    · have hd1 : derivative (1512 * (X : ℤ[X]) ^ 2 - 5040 * X ^ 6) =
          3024 * X - 30240 * X ^ 5 := by
        rw [derivative_sub, derivative_mul, derivative_mul,
          show derivative (1512 : ℤ[X]) = 0 from derivative_ofNat 1512,
          show derivative (5040 : ℤ[X]) = 0 from derivative_ofNat 5040,
          zero_mul, zero_mul, zero_add, zero_add, deriv_X_pow, deriv_X_pow]
        push_cast
        ring
      have halg :
          (1 - (X : ℤ[X]) ^ 4) * (3024 * X - 30240 * X ^ 5) -
              2 * X ^ 3 * (1512 * X ^ 2 - 5040 * X ^ 6) =
            3024 * X - 36288 * X ^ 5 + 40320 * X ^ 9 := by ring
      rw [hd1, halg, derivative_add, derivative_sub, derivative_mul, derivative_mul,
        derivative_mul,
        show derivative (3024 : ℤ[X]) = 0 from derivative_ofNat 3024,
        show derivative (36288 : ℤ[X]) = 0 from derivative_ofNat 36288,
        show derivative (40320 : ℤ[X]) = 0 from derivative_ofNat 40320,
        zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add,
        derivative_X, deriv_X_pow, deriv_X_pow]
      push_cast
      ring
  refine ⟨?_, ?_, ?_⟩
  · unfold lemniscateCoeff lemEvalOrigin; rw [h1]; simp
  · unfold lemniscateCoeff lemEvalOrigin; rw [h5]; simp
  · unfold lemniscateCoeff lemEvalOrigin; rw [h9]; simp

/-! ## Cartier `p`-curvature identity `D^p = A_p D` and Hasse invariant in `(ZMod p)[X]` -/

/-- Iterated Leibniz formula for `lemDeriv^[n] (lemMul u v)`. -/
theorem lemDeriv_iterate_lemMul {R : Type*} [CommRing R] (n : ℕ) (u v : R[X] × R[X]) :
    lemDeriv^[n] (lemMul u v) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) • lemMul (lemDeriv^[k] u) (lemDeriv^[n - k] v) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hsum_deriv :
        ∀ s : Finset ℕ, ∀ f : ℕ → R[X] × R[X],
          lemDeriv (∑ k ∈ s, f k) = ∑ k ∈ s, lemDeriv (f k) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, lemDeriv_zero]
      | cons a t hat iht =>
        rw [Finset.sum_cons, Finset.sum_cons, lemDeriv_add, iht]
    rw [hsum_deriv]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
            lemDeriv ((n.choose k : R) • lemMul (lemDeriv^[k] u) (lemDeriv^[n - k] v)) =
          (∑ k ∈ Finset.range (n + 1),
              (n.choose k : R) • lemMul (lemDeriv^[k + 1] u) (lemDeriv^[n - k] v)) +
            (∑ k ∈ Finset.range (n + 1),
              (n.choose k : R) • lemMul (lemDeriv^[k] u) (lemDeriv^[n - k + 1] v)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lemDeriv_smul, lemDeriv_lemMul, smul_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    rw [hstep]
    symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_zero,
      Nat.sub_self, Function.iterate_zero_apply]
    have hsplit_second :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) • lemMul (lemDeriv^[k] u) (lemDeriv^[n - k + 1] v) =
          (∑ k ∈ Finset.range n,
              (n.choose (k + 1) : R) • lemMul (lemDeriv^[k + 1] u) (lemDeriv^[n - k] v)) +
            lemMul u (lemDeriv^[n + 1] v) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero,
        Function.iterate_zero_apply]
      refine congrArg (· + lemMul u (lemDeriv^[n + 1] v)) (Finset.sum_congr rfl fun k hk => ?_)
      have hlt : k < n := Finset.mem_range.mp hk
      rw [show n - (k + 1) + 1 = n - k by omega]
    have hsplit_first :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) • lemMul (lemDeriv^[k + 1] u) (lemDeriv^[n - k] v) =
          (∑ k ∈ Finset.range n,
              (n.choose k : R) • lemMul (lemDeriv^[k + 1] u) (lemDeriv^[n - k] v)) +
            lemMul (lemDeriv^[n + 1] u) v := by
      rw [Finset.sum_range_succ]
      simp [Nat.choose_self]
    rw [hsplit_first, hsplit_second]
    have hcombine :
        (∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1) : R) •
              lemMul (lemDeriv^[k + 1] u) (lemDeriv^[n + 1 - (k + 1)] v)) =
          (∑ k ∈ Finset.range n,
              (n.choose k : R) • lemMul (lemDeriv^[k + 1] u) (lemDeriv^[n - k] v)) +
            (∑ k ∈ Finset.range n,
              (n.choose (k + 1) : R) • lemMul (lemDeriv^[k + 1] u) (lemDeriv^[n - k] v)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add, add_smul]
    rw [hcombine]
    abel

/-- In prime characteristic `p`, `lemDeriv^[p]` is itself a derivation with respect to `lemMul`. -/
theorem lemDeriv_prime_lemMul {p : ℕ} (hp : Nat.Prime p)
    (u v : (ZMod p)[X] × (ZMod p)[X]) :
    lemDeriv^[p] (lemMul u v) = lemMul (lemDeriv^[p] u) v + lemMul u (lemDeriv^[p] v) := by
  have hp_ge2 : 2 ≤ p := hp.two_le
  rw [lemDeriv_iterate_lemMul]
  have hrange : p + 1 = (p - 1) + 1 + 1 := by omega
  rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ']
  have hp_idx : (p - 1) + 1 = p := by omega
  rw [hp_idx]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_self,
    Nat.sub_zero, Function.iterate_zero_apply]
  have hmid :
      ∑ k ∈ Finset.range (p - 1),
          ((p.choose (k + 1) : ℕ) : ZMod p) •
            lemMul (lemDeriv^[k + 1] u) (lemDeriv^[p - (k + 1)] v) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < p - 1 := Finset.mem_range.mp hk
    have hdvd : p ∣ p.choose (k + 1) :=
      Nat.Prime.dvd_choose_self hp (by omega) (by omega)
    have hzero : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hzero, zero_smul]
  rw [hmid, zero_add]
  exact add_comm _ _

private noncomputable def lemOddPoly {R : Type*} [CommRing R] : ℕ → R[X]
  | 0 => 1
  | r + 1 => derivative ((1 - X ^ 4) * derivative (lemOddPoly r) - 2 * X ^ 3 * lemOddPoly r)

private lemma lemDeriv_odd_iterate_eq {R : Type*} [CommRing R] :
    ∀ r : ℕ,
      lemDeriv^[2 * r + 1] (X, (0 : R[X])) = (0, lemOddPoly (R := R) r) ∧
      (lemOddPoly (R := R) r).natDegree ≤ 2 * r
  | 0 => by
    refine ⟨?_, ?_⟩
    · apply Prod.ext <;> simp [lemDeriv, lemOddPoly]
    · simp [lemOddPoly]
  | r + 1 => by
    obtain ⟨ih_eq, ih_deg⟩ := lemDeriv_odd_iterate_eq (R := R) r
    have hstep : lemDeriv^[2 * (r + 1) + 1] (X, (0 : R[X])) =
        lemDeriv (lemDeriv (lemDeriv^[2 * r + 1] (X, (0 : R[X])))) := by
      rw [show 2 * (r + 1) + 1 = 2 + (2 * r + 1) by omega, Function.iterate_add_apply]
      rfl
    rw [hstep, ih_eq]
    refine ⟨?_, ?_⟩
    · apply Prod.ext <;> simp [lemDeriv, lemOddPoly]
    · unfold lemOddPoly
      refine le_trans (natDegree_derivative_le _) ?_
      have hsub_deg :
          ((1 - (X : R[X]) ^ 4) * derivative (lemOddPoly (R := R) r) -
              2 * X ^ 3 * lemOddPoly (R := R) r).natDegree ≤ 2 * r + 3 := by
        refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
        · rcases eq_or_ne (derivative (lemOddPoly (R := R) r)) 0 with h0 | hne
          · rw [h0, mul_zero, natDegree_zero]; exact Nat.zero_le _
          · refine le_trans natDegree_mul_le ?_
            have h1x4 : ((1 - (X : R[X]) ^ 4)).natDegree ≤ 4 :=
              le_trans (natDegree_sub_le _ _)
                (max_le (by rw [natDegree_one]; exact Nat.zero_le 4) (natDegree_X_pow_le 4))
            have hder_lt : (derivative (lemOddPoly (R := R) r)).natDegree + 1 ≤ 2 * r := by
              have hpos : 0 < (lemOddPoly (R := R) r).natDegree := by
                by_contra hle0
                have hd0 : (lemOddPoly (R := R) r).natDegree = 0 := by omega
                rw [eq_C_of_natDegree_eq_zero hd0, derivative_C] at hne
                exact hne rfl
              have hdl := natDegree_derivative_lt hpos.ne'
              omega
            omega
        · have h2 : (2 : R[X]) = C 2 := (map_ofNat C 2).symm
          rw [h2, mul_assoc]
          refine le_trans (natDegree_C_mul_le _ _) ?_
          refine le_trans natDegree_mul_le ?_
          have hx3 : ((X : R[X]) ^ 3).natDegree ≤ 3 := by
            exact natDegree_X_pow_le 3
          omega
      omega

private lemma polynomial_eq_C_of_derivative_eq_zero_mod_prime {p : ℕ} [Fact p.Prime]
    {P : (ZMod p)[X]} (hdeg : P.natDegree ≤ p - 1) (hder : derivative P = 0) :
    P = C (P.coeff 0) := by
  have hp : Nat.Prime p := Fact.out
  ext k
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [coeff_C]
    simp only [hk0, ↓reduceIte]
    rcases le_or_gt k (p - 1) with hle | hgt
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hc : (derivative P).coeff j = 0 := by rw [hder]; simp
      rw [coeff_derivative] at hc
      have hj1_ne : ((j : ZMod p) + 1) ≠ 0 := by
        have hcast : ((j + 1 : ℕ) : ZMod p) = (j : ZMod p) + 1 := by push_cast; rfl
        rw [← hcast]
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (mul_eq_zero.mp hc).resolve_right hj1_ne
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)

/-- **Cartier `p`-Curvature Identity on the Lemniscate Curve**: for every odd prime `p`,
`D^p(X) = A_p D(X)` in `(ZMod p)[X] × (ZMod p)[X]`. -/
theorem lemDeriv_prime_X_eq_smul {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    lemDeriv^[p] (X, (0 : (ZMod p)[X])) =
      (lemniscateCoeff p : ZMod p) • lemDeriv (X, (0 : (ZMod p)[X])) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨k, hk⟩
    have := hp.two_le
    omega
  set m := (p - 1) / 2
  have hm_eq : p = 2 * m + 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  obtain ⟨hodd_eq, hdeg_m⟩ := lemDeriv_odd_iterate_eq (R := ZMod p) m
  rw [← hm_eq] at hodd_eq
  set Pm := lemOddPoly (R := ZMod p) m
  have hY : lemDeriv^[p] ((0 : (ZMod p)[X]), 1) =
      ((1 - X ^ 4) * derivative Pm - 2 * X ^ 3 * Pm, 0) := by
    have h1 : ((0 : (ZMod p)[X]), (1 : (ZMod p)[X])) = lemDeriv (X, 0) := by
      apply Prod.ext <;> simp [lemDeriv]
    rw [h1, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hodd_eq]
    apply Prod.ext <;> simp [lemDeriv]
  have hlhs : lemDeriv^[p] (lemMul ((0 : (ZMod p)[X]), 1) (0, 1)) =
      (0, 2 * ((1 - X ^ 4) * derivative Pm - 2 * X ^ 3 * Pm)) := by
    rw [lemDeriv_prime_lemMul hp, hY]
    apply Prod.ext <;> simp only [lemMul, Prod.fst_add, Prod.snd_add] <;> ring
  have hX2 : lemDeriv^[p] (X ^ 2, (0 : (ZMod p)[X])) = (0, 2 * X * Pm) := by
    have hmulX : ((X : (ZMod p)[X]) ^ 2, (0 : (ZMod p)[X])) = lemMul (X, 0) (X, 0) := by
      apply Prod.ext <;> simp [lemMul, sq]
    rw [hmulX, lemDeriv_prime_lemMul hp, hodd_eq]
    apply Prod.ext <;> simp only [lemMul, Prod.fst_add, Prod.snd_add] <;> ring
  have hX4 : lemDeriv^[p] (X ^ 4, (0 : (ZMod p)[X])) = (0, 4 * X ^ 3 * Pm) := by
    have hmulX2 : ((X : (ZMod p)[X]) ^ 4, (0 : (ZMod p)[X])) =
        lemMul (X ^ 2, 0) (X ^ 2, 0) := by
      apply Prod.ext <;> simp only [lemMul] <;> ring
    rw [hmulX2, lemDeriv_prime_lemMul hp, hX2]
    apply Prod.ext <;> simp only [lemMul, Prod.fst_add, Prod.snd_add] <;> ring
  have h1_const : lemDeriv^[p] ((1 : (ZMod p)[X]), (0 : (ZMod p)[X])) = (0, 0) :=
    lemDeriv_iterate_one hp.one_le
  have hrhs : lemDeriv^[p] (lemMul ((0 : (ZMod p)[X]), 1) (0, 1)) =
      (0, -4 * X ^ 3 * Pm) := by
    have hsplit : lemMul ((0 : (ZMod p)[X]), 1) (0, 1) = (1, 0) + (-1 : ZMod p) • (X ^ 4, 0) := by
      apply Prod.ext <;>
        simp only [lemMul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Polynomial.smul_eq_C_mul, map_neg, map_one] <;>
        ring
    rw [hsplit, lemDeriv_iterate_add, lemDeriv_iterate_smul, h1_const, hX4]
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Polynomial.smul_eq_C_mul, map_neg, map_one] <;>
      ring
  have heq_snd : 2 * ((1 - X ^ 4) * derivative Pm - 2 * X ^ 3 * Pm) = -4 * X ^ 3 * Pm :=
    congrArg Prod.snd (hlhs.symm.trans hrhs)
  have hmul_zero : (2 : (ZMod p)[X]) * (1 - X ^ 4) * derivative Pm = 0 := by
    have hcalc : (2 : (ZMod p)[X]) * (1 - X ^ 4) * derivative Pm =
        2 * ((1 - X ^ 4) * derivative Pm - 2 * X ^ 3 * Pm) - (-4 * X ^ 3 * Pm) := by ring
    rw [hcalc, heq_snd, sub_self]
  have h2_ne : (2 : (ZMod p)[X]) ≠ 0 := by
    intro h0
    have hc : (2 : ZMod p) = 0 := by
      simpa using congrArg (fun P : (ZMod p)[X] => P.coeff 0) h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hc)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h1x4_ne : (1 - (X : (ZMod p)[X]) ^ 4) ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : (ZMod p)[X] => P.coeff 0) h0
    simp at hc
  have hder_zero : derivative Pm = 0 := by
    rcases mul_eq_zero.mp hmul_zero with h21 | hd
    · exact False.elim ((mul_ne_zero h2_ne h1x4_ne) h21)
    · exact hd
  have hPm_const : Pm = C (Pm.coeff 0) :=
    polynomial_eq_C_of_derivative_eq_zero_mod_prime (by omega) hder_zero
  have hAp : (lemniscateCoeff p : ZMod p) = Pm.coeff 0 := by
    rw [ringHom_lemniscateCoeff p, hodd_eq, hPm_const]
    simp [lemEvalOrigin]
  rw [hodd_eq, hPm_const, ← hAp]
  apply Prod.ext <;> simp [lemDeriv, Polynomial.smul_eq_C_mul]

/-- **Hurwitz–Cartier Periodicity Congruence (`rh-outline.tex` Proposition 7.3a)**:
for every odd prime `p` and `a ≥ 1`, `A_{a + p - 1} ≡ A_p * A_a (mod p)`. -/
theorem lemniscateCoeff_periodicity_mod_prime {p a : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (ha : 1 ≤ a) :
    (lemniscateCoeff (a + p - 1) : ZMod p) =
      (lemniscateCoeff p : ZMod p) * (lemniscateCoeff a : ZMod p) := by
  rw [ringHom_lemniscateCoeff (a + p - 1), ringHom_lemniscateCoeff a]
  have hexp : a + p - 1 = (a - 1) + p := by omega
  have ha_eq : (a - 1).succ = a := by omega
  rw [hexp, Function.iterate_add_apply, lemDeriv_prime_X_eq_smul hp hodd,
    lemDeriv_iterate_smul, ← Function.iterate_succ_apply lemDeriv (a - 1), ha_eq]
  unfold lemEvalOrigin
  simp [Polynomial.smul_eq_C_mul, mul_add]

private lemma lemDeriv_prime_monomial {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    ∀ k : ℕ,
      lemDeriv^[p] (X ^ k, (0 : (ZMod p)[X])) =
        (lemniscateCoeff p : ZMod p) • lemDeriv (X ^ k, (0 : (ZMod p)[X]))
  | 0 => by
    have hd : lemDeriv ((1 : (ZMod p)[X]), (0 : (ZMod p)[X])) = 0 := by
      apply Prod.ext <;> simp [lemDeriv]
    rw [pow_zero, lemDeriv_iterate_one hp.one_le, hd, smul_zero]
  | k + 1 => by
    have hmul : ((X : (ZMod p)[X]) ^ (k + 1), (0 : (ZMod p)[X])) =
        lemMul (X ^ k, 0) (X, 0) := by
      apply Prod.ext <;> simp [lemMul, pow_succ]
    rw [hmul, lemDeriv_prime_lemMul hp, lemDeriv_lemMul, lemDeriv_prime_monomial hp hodd k,
      lemDeriv_prime_X_eq_smul hp hodd, lemMul_smul_left, lemMul_smul_right, ← smul_add]

private lemma sub_pow_prime_char_p {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (a b : (ZMod p)[X]) :
    (a - b) ^ p = a ^ p - b ^ p := by
  have hp_ge2 : 2 ≤ p := hp.two_le
  rw [sub_eq_add_neg, add_pow]
  have hrange : p + 1 = (p - 1) + 1 + 1 := by omega
  have hp_idx : (p - 1) + 1 = p := by omega
  rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ', hp_idx]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_self,
    Nat.sub_zero, pow_zero, one_mul]
  have hmid : ∑ k ∈ Finset.range (p - 1),
      a ^ (k + 1) * (-b) ^ (p - (k + 1)) * ((p.choose (k + 1) : ℕ) : (ZMod p)[X]) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < p - 1 := Finset.mem_range.mp hk
    have hdvd : p ∣ p.choose (k + 1) :=
      Nat.Prime.dvd_choose_self hp (by omega) (by omega)
    have h0 : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have h0p : ((p.choose (k + 1) : ℕ) : (ZMod p)[X]) = 0 := by
      rw [← C_eq_natCast, h0, C_0]
    rw [h0p, mul_zero]
  rw [hmid, zero_add, Odd.neg_pow hodd, add_comm, ← sub_eq_add_neg]

private def VanishesBelow {R : Type*} [Semiring R] (k : ℕ) (Q : R[X]) : Prop :=
  ∀ i < k, Q.coeff i = 0

private lemma vanishesBelow_add {R : Type*} [Semiring R] {k : ℕ} {P Q : R[X]}
    (hP : VanishesBelow k P) (hQ : VanishesBelow k Q) :
    VanishesBelow k (P + Q) := by
  intro i hi
  rw [coeff_add, hP i hi, hQ i hi, add_zero]

private lemma vanishesBelow_mul_right {R : Type*} [Semiring R] {k : ℕ} (U : R[X]) {P : R[X]}
    (hP : VanishesBelow k P) :
    VanishesBelow k (U * P) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hb_le : ab.2 ≤ i := by
    have := Finset.mem_antidiagonal.mp hab
    omega
  rw [hP ab.2 (lt_of_le_of_lt hb_le hi), mul_zero]

private lemma vanishesBelow_derivative {R : Type*} [Semiring R] {k : ℕ} {P : R[X]}
    (hP : VanishesBelow (k + 1) P) :
    VanishesBelow k (derivative P) := by
  intro i hi
  rw [coeff_derivative, hP (i + 1) (by omega), zero_mul]

private lemma vanishesBelow_X_pow {R : Type*} [Semiring R] {k n : ℕ} (hkn : k ≤ n) :
    VanishesBelow k ((X : R[X]) ^ n) := by
  intro i hi
  rw [coeff_X_pow]
  have hne : i ≠ n := by omega
  simp [hne]

private lemma derivative_one_sub_X_four_pow {R : Type*} [CommRing R] :
    ∀ k : ℕ,
      derivative ((1 - (X : R[X]) ^ 4) ^ (k + 1)) =
        ((k + 1 : ℕ) : R) • ((1 - X ^ 4) ^ k * (-4 * X ^ 3))
  | 0 => by
    rw [zero_add, pow_one, pow_zero, Nat.cast_one, one_smul, one_mul, derivative_sub,
      derivative_one, deriv_X_pow]
    push_cast
    ring
  | k + 1 => by
    rw [pow_succ ((1 - (X : R[X]) ^ 4)) (k + 1), derivative_mul,
      derivative_one_sub_X_four_pow k]
    have hd1 : derivative (1 - (X : R[X]) ^ 4) = -4 * X ^ 3 := by
      rw [derivative_sub, derivative_one, deriv_X_pow]
      push_cast
      ring
    rw [hd1]
    simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- **Exact Hasse Invariant Formula for `A_p mod p` (`rh-outline.tex` Proposition 7.3b)**:
for every odd prime `p`, `(A_p : ZMod p)` equals the `(p - 1)`-st coefficient of
`(1 - X^4)^((p - 1) / 2)` in `(ZMod p)[X]`. -/
theorem lemniscateCoeff_prime_eq_binomial_coeff {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    (lemniscateCoeff p : ZMod p) =
      ((1 - (X : (ZMod p)[X]) ^ 4) ^ ((p - 1) / 2)).coeff (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨k, hk⟩
    have := hp.two_le
    omega
  set m := (p - 1) / 2
  have hm_eq : p = 2 * m + 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  set B : (ZMod p)[X] := (1 - X ^ 4) ^ m
  set Yp : (ZMod p)[X] := (1 - X ^ 4) ^ (m + 1)
  have hYp_B : Yp * B = 1 - X ^ (4 * p) := by
    have hexp : (m + 1) + m = p := by omega
    calc Yp * B = (1 - X ^ 4) ^ ((m + 1) + m) := (pow_add _ _ _).symm
      _ = (1 - X ^ 4) ^ p := by rw [hexp]
      _ = 1 ^ p - (X ^ 4) ^ p := sub_pow_prime_char_p hp hodd 1 (X ^ 4)
      _ = 1 - X ^ (4 * p) := by rw [one_pow, ← pow_mul]
  have hYp_sq : VanishesBelow (2 * p) (Yp ^ 2 - (1 - X ^ 4)) := by
    have hcalc : Yp ^ 2 - (1 - X ^ 4) = (1 - X ^ 4) * (-1) * X ^ (4 * p) := by
      have hexp : 2 * (m + 1) = p + 1 := by omega
      have h1p : (1 - (X : (ZMod p)[X]) ^ 4) ^ p = 1 - X ^ (4 * p) := by
        rw [← hYp_B, ← pow_add, show (m + 1) + m = p by omega]
      calc Yp ^ 2 - (1 - X ^ 4)
          = (1 - X ^ 4) ^ (2 * (m + 1)) - (1 - X ^ 4) := by rw [← pow_mul, mul_comm]
        _ = (1 - X ^ 4) ^ p * (1 - X ^ 4) - (1 - X ^ 4) := by rw [hexp, pow_succ]
        _ = (1 - X ^ 4) * (-1) * X ^ (4 * p) := by rw [h1p]; ring
    rw [hcalc]
    exact vanishesBelow_mul_right _ (vanishesBelow_X_pow (by omega))
  have hder_Yp : derivative Yp = -2 * X ^ 3 * B := by
    dsimp [Yp, B]
    rw [derivative_one_sub_X_four_pow m, Polynomial.smul_eq_C_mul]
    have hscalar : C (((m + 1 : ℕ) : ZMod p)) * (-4 : (ZMod p)[X]) = -2 := by
      have hval : ((m + 1 : ℕ) : ZMod p) * (-4) = -2 := by
        have hnat : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by
          rw [← hm_eq, ZMod.natCast_self]
        push_cast at hnat ⊢
        linear_combination -2 * hnat
      have h4 : (-4 : (ZMod p)[X]) = C (-4 : ZMod p) := by
        rw [map_neg, map_ofNat]
      have h2 : (-2 : (ZMod p)[X]) = C (-2 : ZMod p) := by
        rw [map_neg, map_ofNat]
      rw [h4, h2, ← map_mul, hval]
    calc C (((m + 1 : ℕ) : ZMod p)) * ((1 - X ^ 4) ^ m * (-4 * X ^ 3))
        = (C (((m + 1 : ℕ) : ZMod p)) * (-4 : (ZMod p)[X])) * X ^ 3 * (1 - X ^ 4) ^ m := by ring
      _ = -2 * X ^ 3 * (1 - X ^ 4) ^ m := by rw [hscalar]
  have hYp_der : VanishesBelow (2 * p) (Yp * derivative Yp - (-2 * X ^ 3)) := by
    have hcalc : Yp * derivative Yp - (-2 * X ^ 3) = (2 * X ^ 3) * X ^ (4 * p) := by
      calc Yp * derivative Yp - (-2 * X ^ 3)
          = -2 * X ^ 3 * (Yp * B) + 2 * X ^ 3 := by rw [hder_Yp]; ring
        _ = (2 * X ^ 3) * X ^ (4 * p) := by rw [hYp_B]; ring
    rw [hcalc]
    exact vanishesBelow_mul_right _ (vanishesBelow_X_pow (by omega))
  let Dp : (ZMod p)[X] → (ZMod p)[X] := fun h => Yp * derivative h
  let piLem : (ZMod p)[X] × (ZMod p)[X] → (ZMod p)[X] := fun u => u.1 + u.2 * Yp
  have hDp_sub : ∀ P Q, Dp (P - Q) = Dp P - Dp Q := fun P Q => by
    dsimp [Dp]; rw [derivative_sub, mul_sub]
  have hDp_van : ∀ {k : ℕ} {Q : (ZMod p)[X]}, VanishesBelow (k + 1) Q → VanishesBelow k (Dp Q) :=
    fun hQ => vanishesBelow_mul_right Yp (vanishesBelow_derivative hQ)
  have hintertwine_one : ∀ u : (ZMod p)[X] × (ZMod p)[X],
      VanishesBelow (2 * p) (Dp (piLem u) - piLem (lemDeriv u)) := by
    intro u
    have hdiff : Dp (piLem u) - piLem (lemDeriv u) =
        derivative u.2 * (Yp ^ 2 - (1 - X ^ 4)) + u.2 * (Yp * derivative Yp - (-2 * X ^ 3)) := by
      dsimp [Dp, piLem, lemDeriv]
      rw [derivative_add, derivative_mul]
      ring
    rw [hdiff]
    exact vanishesBelow_add (vanishesBelow_mul_right _ hYp_sq) (vanishesBelow_mul_right _ hYp_der)
  have hintertwine_iter : ∀ n : ℕ, n ≤ 2 * p → ∀ u : (ZMod p)[X] × (ZMod p)[X],
      VanishesBelow (2 * p - n) (Dp^[n] (piLem u) - piLem (lemDeriv^[n] u)) := by
    intro n
    induction n with
    | zero =>
      intro _ u
      simp [VanishesBelow]
    | succ n ih =>
      intro hn u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hsplit : Dp (Dp^[n] (piLem u)) - piLem (lemDeriv (lemDeriv^[n] u)) =
          Dp (Dp^[n] (piLem u) - piLem (lemDeriv^[n] u)) +
            (Dp (piLem (lemDeriv^[n] u)) - piLem (lemDeriv (lemDeriv^[n] u))) := by
        rw [hDp_sub]
        ring
      rw [hsplit]
      have h1 : VanishesBelow (2 * p - (n + 1))
          (Dp (Dp^[n] (piLem u) - piLem (lemDeriv^[n] u))) := by
        apply hDp_van
        rw [show 2 * p - (n + 1) + 1 = 2 * p - n by omega]
        exact ih (by omega) u
      have h2 : VanishesBelow (2 * p - (n + 1))
          (Dp (piLem (lemDeriv^[n] u)) - piLem (lemDeriv (lemDeriv^[n] u))) := by
        intro i hi
        exact hintertwine_one _ i (by omega)
      exact vanishesBelow_add h1 h2
  set F : (ZMod p)[X] :=
    ∑ j ∈ Finset.range (p - 1), C (B.coeff j * ((j + 1 : ℕ) : ZMod p)⁻¹) * X ^ (j + 1)
  have hlem_F : lemDeriv^[p] (F, (0 : (ZMod p)[X])) =
      (lemniscateCoeff p : ZMod p) • lemDeriv (F, (0 : (ZMod p)[X])) := by
    dsimp [F]
    have hsum_pair :
        ∀ s : Finset ℕ, ∀ c : ℕ → ZMod p,
          lemDeriv^[p] (∑ j ∈ s, C (c j) * X ^ (j + 1), (0 : (ZMod p)[X])) =
            (lemniscateCoeff p : ZMod p) •
              lemDeriv (∑ j ∈ s, C (c j) * X ^ (j + 1), (0 : (ZMod p)[X])) := by
      intro s c
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty]
        change lemDeriv^[p] (0 : (ZMod p)[X] × (ZMod p)[X]) =
          (lemniscateCoeff p : ZMod p) • lemDeriv (0 : (ZMod p)[X] × (ZMod p)[X])
        rw [lemDeriv_zero, lemDeriv_iterate_zero, smul_zero]
      | cons j t hjt iht =>
        have hpair_add :
            (∑ i ∈ Finset.cons j t hjt, C (c i) * X ^ (i + 1), (0 : (ZMod p)[X])) =
              (c j) • (X ^ (j + 1), (0 : (ZMod p)[X])) +
                (∑ i ∈ t, C (c i) * X ^ (i + 1), (0 : (ZMod p)[X])) := by
          rw [Finset.sum_cons]
          apply Prod.ext <;> simp [Polynomial.smul_eq_C_mul]
        rw [hpair_add, lemDeriv_iterate_add, lemDeriv_iterate_smul, lemDeriv_add, lemDeriv_smul,
          lemDeriv_prime_monomial hp hodd (j + 1), iht, smul_add, smul_comm]
    exact hsum_pair _ _
  have hder_term : ∀ i : ℕ,
      derivative (C (B.coeff i * ((i + 1 : ℕ) : ZMod p)⁻¹) * X ^ (i + 1)) =
        C (B.coeff i * ((i + 1 : ℕ) : ZMod p)⁻¹ * ((i + 1 : ℕ) : ZMod p)) * X ^ i := by
    intro i
    rw [derivative_C_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
  have hder_F : ∀ j < p - 1, (derivative F).coeff j = B.coeff j := by
    intro j hj
    dsimp [F]
    rw [derivative_sum, finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · rw [hder_term j, coeff_C_mul, coeff_X_pow]
      simp only [↓reduceIte, mul_one, mul_assoc]
      have hj1_ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      rw [inv_mul_cancel₀ hj1_ne, mul_one]
    · intro i _ hij
      rw [hder_term i, coeff_C_mul, coeff_X_pow]
      simp [hij.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hj))
  have hder_F_ge : ∀ j ≥ p - 1, (derivative F).coeff j = 0 := by
    intro j hj
    dsimp [F]
    rw [derivative_sum, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < p - 1 := Finset.mem_range.mp hi
    rw [hder_term i, coeff_C_mul, coeff_X_pow]
    have hne : j ≠ i := by omega
    simp [hne]
  have hYp_zero : Yp.coeff 0 = 1 := by
    rw [← poly_eval_zero]
    simp [Yp]
  have hB_zero : B.coeff 0 = 1 := by
    rw [← poly_eval_zero]
    simp [B]
  have hpi_rhs : (piLem (lemDeriv^[p] (F, 0))).eval 0 = (lemniscateCoeff p : ZMod p) := by
    rw [hlem_F]
    dsimp [piLem, lemDeriv]
    simp only [Polynomial.smul_eq_C_mul, derivative_zero, mul_zero,
      sub_zero, zero_add, eval_mul, eval_C]
    rw [poly_eval_zero, poly_eval_zero, hder_F 0 (by omega), hB_zero, hYp_zero, mul_one, mul_one]
  have hinter_F : (Dp^[p] F).eval 0 = (lemniscateCoeff p : ZMod p) := by
    have hF_pi : F = piLem (F, 0) := by simp [piLem]
    have hv := hintertwine_iter p (by omega) (F, 0)
    rw [show 2 * p - p = p by omega] at hv
    have hc0 := hv 0 hp.pos
    rw [← hF_pi, coeff_sub, sub_eq_zero] at hc0
    rw [poly_eval_zero, hc0, ← poly_eval_zero, hpi_rhs]
  have hDpF_lt : ∀ i < p - 1, (Dp F).coeff i = if i = 0 then 1 else 0 := by
    intro i hi
    have hsplit : Dp F = Yp * B + Yp * (derivative F - B) := by
      dsimp [Dp]; ring
    rw [hsplit, coeff_add, hYp_B, coeff_sub, coeff_one, coeff_X_pow]
    have hne4p : i ≠ 4 * p := by omega
    simp only [hne4p, ↓reduceIte, sub_zero]
    have hrem0 : (Yp * (derivative F - B)).coeff i = 0 := by
      have hvb : VanishesBelow (p - 1) (derivative F - B) := by
        intro j hj
        rw [coeff_sub, hder_F j hj, sub_self]
      exact vanishesBelow_mul_right Yp hvb i hi
    rw [hrem0, add_zero]
  have hDpF_top : (Dp F).coeff (p - 1) = -B.coeff (p - 1) := by
    have hsplit : Dp F = Yp * B + Yp * (derivative F - B) := by
      dsimp [Dp]; ring
    rw [hsplit, coeff_add, hYp_B, coeff_sub, coeff_one, coeff_X_pow]
    have hne0 : p - 1 ≠ 0 := by omega
    have hne4p : p - 1 ≠ 4 * p := by omega
    simp only [hne0, hne4p, ↓reduceIte, sub_zero, zero_add]
    rw [coeff_mul, Finset.sum_eq_single (0, p - 1)]
    · dsimp only
      rw [hYp_zero, one_mul, coeff_sub, hder_F_ge (p - 1) (le_refl _), zero_sub]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have hb_lt : ab.2 < p - 1 := by
        rcases eq_or_ne ab.1 0 with h0 | h1
        · exact False.elim (hne (Prod.ext h0 (by omega)))
        · omega
      rw [coeff_sub, hder_F ab.2 hb_lt, sub_self, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
  have hDp_shift : ∀ {k : ℕ} {Q : (ZMod p)[X]} {c : ZMod p}, 1 ≤ k →
      VanishesBelow k Q → Q.coeff k = c →
      VanishesBelow (k - 1) (Dp Q) ∧ (Dp Q).coeff (k - 1) = c * (k : ZMod p) := by
    intro k Q c hk hvan hck
    refine ⟨hDp_van (show VanishesBelow ((k - 1) + 1) Q by rwa [Nat.sub_add_cancel hk]), ?_⟩
    dsimp [Dp]
    rw [coeff_mul, Finset.sum_eq_single (0, k - 1)]
    · dsimp only
      rw [hYp_zero, one_mul, coeff_derivative, Nat.sub_add_cancel hk, hck]
      have hcast : ((k - 1 : ℕ) : ZMod p) + 1 = (k : ZMod p) := by
        have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
        calc ((k - 1 : ℕ) : ZMod p) + 1 = (((k - 1) + 1 : ℕ) : ZMod p) := by push_cast; rfl
          _ = (k : ZMod p) := by rw [hk_eq]
      rw [hcast]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have hb_lt : ab.2 < k - 1 := by
        rcases eq_or_ne ab.1 0 with h0 | h1
        · exact False.elim (hne (Prod.ext h0 (by omega)))
        · omega
      rw [coeff_derivative, hvan (ab.2 + 1) (by omega), zero_mul, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
  have hDp_iter_lead : ∀ j : ℕ, ∀ {k : ℕ} {Q : (ZMod p)[X]} {c : ZMod p}, j ≤ k →
      VanishesBelow k Q → Q.coeff k = c →
      VanishesBelow (k - j) (Dp^[j] Q) ∧
        (Dp^[j] Q).coeff (k - j) =
          c * (((k.factorial / (k - j).factorial : ℕ) : ZMod p)) := by
    intro j
    induction j with
    | zero =>
      intro k Q c _ hvan hck
      simp [hvan, hck, Nat.div_self (Nat.factorial_pos k)]
    | succ j ih =>
      intro k Q c hjk hvan hck
      obtain ⟨hvan_j, hlead_j⟩ := ih (by omega : j ≤ k) hvan hck
      have hkj_pos : 1 ≤ k - j := by omega
      obtain ⟨hvan_next, hlead_next⟩ := hDp_shift hkj_pos hvan_j hlead_j
      rw [← Function.iterate_succ_apply' Dp j Q, show k - j - 1 = k - (j + 1) by omega]
        at hvan_next hlead_next
      refine ⟨hvan_next, ?_⟩
      rw [hlead_next, mul_assoc]
      refine congrArg (c * ·) ?_
      have hfact_dvd : (k - j).factorial ∣ k.factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hstep_fact : (k - (j + 1)).factorial * (k - j) = (k - j).factorial := by
        have heq : k - j = (k - (j + 1)) + 1 := by omega
        rw [heq, Nat.factorial_succ, mul_comm]
      have hdiv_mul : (k.factorial / (k - j).factorial) * (k - j) =
          k.factorial / (k - (j + 1)).factorial := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k - (j + 1)))
        calc (k - (j + 1)).factorial * ((k.factorial / (k - j).factorial) * (k - j))
            = ((k - (j + 1)).factorial * (k - j)) * (k.factorial / (k - j).factorial) := by ring
          _ = (k - j).factorial * (k.factorial / (k - j).factorial) := by rw [hstep_fact]
          _ = k.factorial := Nat.mul_div_cancel' hfact_dvd
          _ = (k - (j + 1)).factorial * (k.factorial / (k - (j + 1)).factorial) :=
              (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega))).symm
      rw [← Nat.cast_mul, hdiv_mul]
  set Q : (ZMod p)[X] := Dp F - 1
  have hQ_van : VanishesBelow (p - 1) Q := by
    intro i hi
    dsimp [Q]
    rw [coeff_sub, hDpF_lt i hi, coeff_one, sub_self]
  have hQ_top : Q.coeff (p - 1) = -B.coeff (p - 1) := by
    dsimp [Q]
    rw [coeff_sub, hDpF_top, coeff_one]
    have hne0 : p - 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, sub_zero]
  have hDp_iter_sub_one : ∀ n : ℕ, 1 ≤ n → Dp^[n] (Dp F) = Dp^[n] Q := by
    intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : Dp Q = Dp (Dp F) := by
      dsimp [Q]
      rw [hDp_sub]
      simp [Dp]
    rw [h1]
  have hp_pred_pos : 1 ≤ p - 1 := by omega
  have hDp_p : Dp^[p] F = Dp^[p - 1] Q := by
    calc Dp^[p] F = Dp^[(p - 1) + 1] F := by rw [Nat.sub_add_cancel hp.one_le]
      _ = Dp^[p - 1] (Dp F) := Function.iterate_succ_apply Dp (p - 1) F
      _ = Dp^[p - 1] Q := hDp_iter_sub_one (p - 1) hp_pred_pos
  obtain ⟨_, hcoeff_zero⟩ := hDp_iter_lead (p - 1) (le_refl (p - 1)) hQ_van hQ_top
  rw [Nat.sub_self, Nat.factorial_zero, Nat.div_one] at hcoeff_zero
  have hwilson : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  rw [hwilson] at hcoeff_zero
  have heval_Dp : (Dp^[p] F).eval 0 = B.coeff (p - 1) := by
    rw [hDp_p, poly_eval_zero, hcoeff_zero]
    ring
  rw [← hinter_F, heval_Dp]

/-- **Explicit Mod-`p` Hasse Dichotomy (`rh-outline.tex` Proposition 7.3)**:
1. If `p % 4 = 3` (inert in `ℚ(i)`), `(A_p : ZMod p) = 0` (`(p : ℤ) ∣ A_p`).
2. If `p % 4 = 1` (split in `ℚ(i)`),
   `(A_p : ZMod p) = (-1)^((p - 1) / 4) * (((p - 1) / 2).choose ((p - 1) / 4) : ZMod p) ≠ 0`. -/
theorem lemniscateCoeff_prime_mod_eq_hasse {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    (p % 4 = 3 → (lemniscateCoeff p : ZMod p) = 0) ∧
    (p % 4 = 1 →
      (lemniscateCoeff p : ZMod p) =
        (-1 : ZMod p) ^ ((p - 1) / 4) * (((p - 1) / 2).choose ((p - 1) / 4) : ZMod p) ∧
      (lemniscateCoeff p : ZMod p) ≠ 0) := by
  have : Fact p.Prime := ⟨hp⟩
  set m := (p - 1) / 2
  have hexp_binom :
      (1 - (X : (ZMod p)[X]) ^ 4) ^ m =
        ∑ j ∈ Finset.range (m + 1),
          C ((-1 : ZMod p) ^ j * (m.choose j : ZMod p)) * X ^ (4 * j) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg1 : (-1 : (ZMod p)[X]) = C (-1 : ZMod p) := by rw [map_neg, map_one]
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, hneg1, ← map_pow,
      ← C_eq_natCast, map_mul]
    ring
  constructor
  · intro hp3
    rw [lemniscateCoeff_prime_eq_binomial_coeff hp hodd, hexp_binom, finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    have hne : p - 1 ≠ 4 * j := by omega
    simp [hne]
  · intro hp1
    have hr_eq : p - 1 = 4 * ((p - 1) / 4) := by omega
    have hr_le : (p - 1) / 4 < m + 1 := by omega
    have hval : (lemniscateCoeff p : ZMod p) =
        (-1 : ZMod p) ^ ((p - 1) / 4) * (m.choose ((p - 1) / 4) : ZMod p) := by
      rw [lemniscateCoeff_prime_eq_binomial_coeff hp hodd, hexp_binom, finsetSum_coeff]
      rw [Finset.sum_eq_single ((p - 1) / 4)]
      · rw [coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr (fun h => False.elim (h hr_eq)), mul_one]
      · intro j _ hj
        rw [coeff_C_mul, coeff_X_pow]
        have hne : p - 1 ≠ 4 * j := by omega
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hr_le))
    refine ⟨hval, ?_⟩
    rw [hval]
    have hsign_ne : (-1 : ZMod p) ^ ((p - 1) / 4) ≠ 0 :=
      pow_ne_zero _ (by
        intro h0
        have h10 : (1 : ZMod p) = 0 := neg_eq_zero.mp h0
        exact one_ne_zero h10)
    refine mul_ne_zero hsign_ne ?_
    intro hch0
    have hdvd_ch : p ∣ m.choose ((p - 1) / 4) :=
      (ZMod.natCast_eq_zero_iff _ _).mp hch0
    have hch_dvd_fact : m.choose ((p - 1) / 4) ∣ m.factorial := by
      have hle_mr : (p - 1) / 4 ≤ m := by omega
      refine ⟨((p - 1) / 4).factorial * (m - (p - 1) / 4).factorial, ?_⟩
      rw [← mul_assoc]
      exact (Nat.choose_mul_factorial_mul_factorial hle_mr).symm
    have hp_dvd_fact : p ∣ m.factorial := dvd_trans hdvd_ch hch_dvd_fact
    have hm_lt_p : m < p := by omega
    have hnot_dvd_fact : ∀ k < p, ¬ p ∣ k.factorial := by
      intro k
      induction k with
      | zero =>
        intro _
        exact hp.not_dvd_one
      | succ k ih =>
        intro hk_lt hdvd
        rw [Nat.factorial_succ] at hdvd
        rcases hp.dvd_mul.mp hdvd with hpk1 | hpkf
        · have := Nat.le_of_dvd (by omega) hpk1
          omega
        · exact ih (by omega) hpkf
    exact hnot_dvd_fact m hm_lt_p hp_dvd_fact

/-- **Universal Inert-Prime Divisibility Above Threshold `p`**: for every prime `p % 4 = 3` inert in
`ℚ(i)` and every derivative order `n ≥ p`, `(p : ℤ) ∣ lemniscateCoeff n`. -/
theorem lemniscate_inert_prime_dvd_all_ge {p n : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (hn : p ≤ n) :
    (p : ℤ) ∣ lemniscateCoeff n := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hAp0 : (lemniscateCoeff p : ZMod p) = 0 :=
    (lemniscateCoeff_prime_mod_eq_hasse hp hodd).1 hp3
  suffices hmod : (lemniscateCoeff n : ZMod p) = 0 by
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact hAp0
  · have ha_ge1 : 1 ≤ n - (p - 1) := by omega
    have hn_eq : n = (n - (p - 1)) + p - 1 := by omega
    rw [hn_eq, lemniscateCoeff_periodicity_mod_prime hp hodd ha_ge1, hAp0, zero_mul]

/-- **Split-Prime Non-Vanishing Along the Cartier Orbit `1 + k(p - 1)`**: for every prime
`p % 4 = 1` split in `ℚ(i)` and every `k : ℕ`, `¬ (p : ℤ) ∣ lemniscateCoeff (1 + k * (p - 1))`. -/
theorem lemniscate_split_prime_not_dvd_orbit {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (k : ℕ) :
    ¬ (p : ℤ) ∣ lemniscateCoeff (1 + k * (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hAp_ne : (lemniscateCoeff p : ZMod p) ≠ 0 :=
    (lemniscateCoeff_prime_mod_eq_hasse hp hodd).2 hp1 |>.2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have horbit : ∀ j : ℕ,
      (lemniscateCoeff (1 + j * (p - 1)) : ZMod p) = (lemniscateCoeff p : ZMod p) ^ j := by
    intro j
    induction j with
    | zero =>
      simp [lemniscateCoeff_small_values.1]
    | succ j ih =>
      have hstep : 1 + (j + 1) * (p - 1) = (1 + j * (p - 1)) + p - 1 := by
        have := hp.two_le
        calc 1 + (j + 1) * (p - 1) = (1 + j * (p - 1)) + (p - 1) := by ring
          _ = (1 + j * (p - 1)) + p - 1 := by omega
      rw [hstep, lemniscateCoeff_periodicity_mod_prime hp hodd (by omega), ih, pow_succ']
  rw [horbit k]
  exact pow_ne_zero k hAp_ne

/-! ## Universal CM splitting-modulus quadratic reciprocity and minimal modulus `1680` -/

/-- **Universal CM Splitting-Modulus Quadratic Reciprocity (`rh-outline.tex` §§3, 7, 16)**:
for any modulus `Q' ≥ 1` divisible by `16` (such as `1680`, `18480 = 1680 * 11`, or
`Q' = 1680 * q_χ` for any Dirichlet character modulus `q_χ ≥ 1`) and any `d : ℕ` satisfying
`d % Q' = Q' / 2 - 1`:
1. `d % 8 = 7`, `d % 4 = 3`, and `jacobiSym 2 d = 1` (the prime `2` splits in `ℚ(√(-d))`).
2. For every odd prime `ℓ ∣ Q'`, `d % ℓ = ℓ - 1`, `jacobiSym ℓ d = 1`, and `jacobiSym (-d) ℓ = 1`
   (so when `d` is prime, every prime factor of `Q'` splits in `ℚ(√(-d))` and `-d` is a quadratic
   residue modulo every odd prime `ℓ ∣ Q'`). -/
theorem cm_splitting_modulus_jacobi_eq_one {Q' d : ℕ} (hQ16 : 16 ∣ Q') (hQ_pos : 1 ≤ Q')
    (hd_mod : d % Q' = Q' / 2 - 1) :
    d % 8 = 7 ∧ d % 4 = 3 ∧ jacobiSym 2 d = 1 ∧
      ∀ ℓ : ℕ, Nat.Prime ℓ → Odd ℓ → ℓ ∣ Q' →
        d % ℓ = ℓ - 1 ∧ jacobiSym (ℓ : ℤ) d = 1 ∧ jacobiSym (-(d : ℤ)) ℓ = 1 := by
  rcases hQ16 with ⟨k, rfl⟩
  have hk_pos : 1 ≤ k := by omega
  have hdiv : d = 16 * k * (d / (16 * k)) + (8 * k - 1) := by
    have h1 := (Nat.div_add_mod d (16 * k)).symm
    have h2 : (16 * k) / 2 - 1 = 8 * k - 1 := by omega
    rw [hd_mod, h2] at h1
    exact h1
  have hd8 : d % 8 = 7 := by
    have hdiv8 : d = 8 * (2 * k * (d / (16 * k)) + (k - 1)) + 7 := by
      zify [hk_pos, (by omega : 1 ≤ 8 * k)] at hdiv ⊢
      linarith
    rw [hdiv8, Nat.mul_add_mod]
  have hd4 : d % 4 = 3 := by
    rw [← Nat.mod_mod_of_dvd d (by norm_num : 4 ∣ 8), hd8]
  have hodd_d : Odd d := Nat.odd_iff.mpr (by omega)
  have hj2 : jacobiSym 2 d = 1 := by
    rw [jacobiSym.at_two hodd_d, ZMod.χ₈_nat_mod_eight, hd8]
    decide
  refine ⟨hd8, hd4, hj2, fun ℓ hℓ hodd_ℓ hℓ_dvd => ?_⟩
  have hℓ3 : 3 ≤ ℓ := by
    rcases hodd_ℓ with ⟨u, hu⟩
    have := hℓ.two_le
    omega
  have hcop_16 : Nat.Coprime 16 ℓ := by
    have hcop2 : Nat.Coprime 2 ℓ :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hodd_ℓ with ⟨u, hu⟩; omega)
    simpa using hcop2.pow_left 4
  have hℓ_k : ℓ ∣ k := hcop_16.symm.dvd_of_dvd_mul_left hℓ_dvd
  rcases hℓ_k with ⟨s, rfl⟩
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this
    omega
  have hd_mod_ℓ : d % ℓ = ℓ - 1 := by
    have hwrite : d = ℓ * (16 * s * (d / (16 * (ℓ * s))) + (8 * s - 1)) + (ℓ - 1) := by
      have h8s : 1 ≤ 8 * s := by omega
      have h8ls : 1 ≤ 8 * (ℓ * s) := by nlinarith
      zify [h8s, h8ls, (by omega : 1 ≤ ℓ)] at hdiv ⊢
      linarith
    rw [hwrite, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
  have hint_mod : (d : ℤ) % (ℓ : ℤ) = (-1 : ℤ) % (ℓ : ℤ) := by
    have h1 : (d : ℤ) % (ℓ : ℤ) = (ℓ : ℤ) - 1 := by
      rw [← Int.natCast_emod, hd_mod_ℓ, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    have h2 : (-1 : ℤ) % (ℓ : ℤ) = (ℓ : ℤ) - 1 := by
      have hsum : (-1 : ℤ) + (ℓ : ℤ) = (ℓ : ℤ) - 1 := by ring
      rw [← Int.add_emod_right (-1 : ℤ) (ℓ : ℤ), hsum,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1, h2]
  have hjdℓ : jacobiSym (d : ℤ) ℓ = ZMod.χ₄ ℓ := by
    rw [jacobiSym.mod_left' hint_mod, jacobiSym.at_neg_one hodd_ℓ]
  have hjℓd : jacobiSym (ℓ : ℤ) d = 1 := by
    have hℓ_odd_mod : ℓ % 2 = 1 := Nat.odd_iff.mp hodd_ℓ
    rcases Nat.odd_mod_four_iff.mp hℓ_odd_mod with hℓ1 | hℓ3_mod
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hℓ1 hodd_d, hjdℓ,
        ZMod.χ₄_nat_mod_four, hℓ1]
      decide
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hℓ3_mod hd4, hjdℓ,
        ZMod.χ₄_nat_mod_four, hℓ3_mod]
      decide
  have hj_neg_d : jacobiSym (-(d : ℤ)) ℓ = 1 := by
    rw [jacobiSym.neg (d : ℤ) hodd_ℓ, hjdℓ]
    have hℓ_odd_mod : ℓ % 2 = 1 := Nat.odd_iff.mp hodd_ℓ
    rcases Nat.odd_mod_four_iff.mp hℓ_odd_mod with hℓ1 | hℓ3_mod
    · rw [ZMod.χ₄_nat_mod_four, hℓ1]; decide
    · rw [ZMod.χ₄_nat_mod_four, hℓ3_mod]; decide
  exact ⟨hd_mod_ℓ, hjℓd, hj_neg_d⟩

/-- **Exact Divisibility Characterization of the Minimal Base Modulus `1680` (`rh-outline.tex` §7)**:
a base modulus `Q` satisfies `16 ∣ Q`, `3 ∣ Q`, and `5040 ∣ 3 * Q` (`7! = 5040` cyclotomic root
condition with auxiliary `2, 3`-power multiple `q`) **if and only if** `1680 ∣ Q` (showing that the
factor `11` in `18480 = 1680 * 11` is arithmetically redundant). -/
theorem cm_minimal_base_modulus_1680_iff (Q : ℕ) :
    (16 ∣ Q ∧ 3 ∣ Q ∧ 5040 ∣ 3 * Q) ↔ 1680 ∣ Q := by
  constructor
  · rintro ⟨_, _, k, hk⟩
    have hmul : 3 * (1680 * k) = 3 * Q := by omega
    exact ⟨k, Nat.eq_of_mul_eq_mul_left (by norm_num) hmul.symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨105 * k, by ring⟩, ⟨560 * k, by ring⟩, ⟨k, by ring⟩⟩

end TruthMines.ErhCmTwoScaleAndNonCmBarriers
