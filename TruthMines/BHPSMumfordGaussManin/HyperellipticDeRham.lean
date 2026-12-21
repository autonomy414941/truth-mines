module

public import TruthMines.BHPSMumfordGaussManin.KaehlerGaussManin
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Genuine Algebraic de Rham Cohomology & Katz–Oda Connection of Odd-Degree Hyperelliptic Curves

For any field `K` of characteristic zero and any separable polynomial `h ∈ K[u]` of odd degree
`2g + 1` (witnessed by a Bezout identity `a * h + b * h' = 1`), we construct the affine coordinate
ring `HyperellipticRing K h = K[u][Y] ⧸ (Y² - h(u))` of `C \ {∞}` and prove:

1. `hyperellipticKaehlerEquiv`: `Ω[HyperellipticRing K h ⁄ K] ≃ₗ[S_h] S_h` generated globally by
   `ω₀ = a(u) Y du + 2 b(u) dY` (`= du / Y`).
2. `hyperellipticDeRhamBasisEquiv`: `AlgebraicDeRhamH1 K (HyperellipticRing K h) ≃ₗ[K] (Fin (2*g) → K)`
   sending `[u^k ω₀] ↦ e_k` for `0 ≤ k < 2g`, identifying the holomorphic Hodge filtration
   `F¹ = span_{0 ≤ k < g} [u^k ω₀]` with `firstHalfSubmodule`.
3. `hyperellipticDerivLift` & `hyperellipticFilteredGMIso8`: explicit derivation lift and filtered
   Katz–Oda Gauss–Manin isomorphism with `matrixConnection dK M`.
-/

@[expose] public noncomputable section

namespace TruthMines.BHPSMumfordGaussManin

open Polynomial KaehlerDifferential

/-! ## 1. Coordinate Ring `K[u][Y] / (Y² - h(u))` and Canonical `K[u] × K[u]` Decomposition -/

/-- The ideal `(Y² - h(u))` inside `K[u][Y] = (K[X])[X]`. -/
abbrev hyperellipticIdeal {K : Type*} [CommRing K] (h : K[X]) : Ideal (K[X])[X] :=
  Ideal.span ({(X : (K[X])[X]) ^ 2 - C h} : Set (K[X])[X])

/-- The affine coordinate ring `K[u][Y] / (Y² - h(u))` of `Y² = h(u)`. -/
def HyperellipticRing (K : Type*) [CommRing K] (h : K[X]) : Type _ :=
  (K[X])[X] ⧸ hyperellipticIdeal h

instance instCommRingHyperelliptic (K : Type*) [CommRing K] (h : K[X]) :
    CommRing (HyperellipticRing K h) :=
  Ideal.Quotient.commRing (hyperellipticIdeal h)

instance instAlgebraHyperelliptic (K : Type*) [CommRing K] (h : K[X]) :
    Algebra K (HyperellipticRing K h) :=
  RingHom.toAlgebra (((Ideal.Quotient.mk (hyperellipticIdeal h)).comp Polynomial.C).comp Polynomial.C)

/-- Canonical quotient ring homomorphism `(K[X])[X] →+* HyperellipticRing K h`. -/
def mkHyperelliptic {K : Type*} [CommRing K] (h : K[X]) : (K[X])[X] →+* HyperellipticRing K h :=
  Ideal.Quotient.mk (hyperellipticIdeal h)

theorem mkHyperelliptic_surjective {K : Type*} [CommRing K] (h : K[X]) :
    Function.Surjective (mkHyperelliptic h) :=
  Ideal.Quotient.mk_surjective

/-- The base coordinate `u ∈ HyperellipticRing K h`. -/
def uCoord {K : Type*} [CommRing K] (h : K[X]) : HyperellipticRing K h :=
  Ideal.Quotient.mk (hyperellipticIdeal h) (C Polynomial.X)

/-- The fiber coordinate `Y ∈ HyperellipticRing K h`. -/
def yCoord {K : Type*} [CommRing K] (h : K[X]) : HyperellipticRing K h :=
  Ideal.Quotient.mk (hyperellipticIdeal h) Polynomial.X

/-- Embedding `p(u) ∈ K[X]` into `HyperellipticRing K h`. -/
def ofBasePoly {K : Type*} [CommRing K] (h : K[X]) : K[X] →+* HyperellipticRing K h :=
  (Ideal.Quotient.mk (hyperellipticIdeal h)).comp Polynomial.C

@[simp]
theorem ofBasePoly_X {K : Type*} [CommRing K] (h : K[X]) :
    ofBasePoly h Polynomial.X = uCoord h := rfl

@[simp]
theorem ofBasePoly_C {K : Type*} [CommRing K] (h : K[X]) (c : K) :
    ofBasePoly h (Polynomial.C c) = algebraMap K (HyperellipticRing K h) c := rfl

theorem algebraMap_hyperelliptic_eq {K : Type*} [CommRing K] (h : K[X]) (c : K) :
    algebraMap K (HyperellipticRing K h) c =
      Ideal.Quotient.mk (hyperellipticIdeal h) (C (C c)) := rfl

theorem yCoord_sq {K : Type*} [CommRing K] (h : K[X]) :
    (yCoord h) ^ 2 = ofBasePoly h h := by
  have hz : Ideal.Quotient.mk (hyperellipticIdeal h) ((X : (K[X])[X]) ^ 2 - C h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_pow] at hz
  exact sub_eq_zero.mp hz

theorem hyperelliptic_monic {K : Type*} [CommRing K] [Nontrivial K] (h : K[X]) :
    ((X : (K[X])[X]) ^ 2 - C h).Monic :=
  Polynomial.monic_X_pow_sub_C h (by decide)

theorem hyperelliptic_natDegree {K : Type*} [CommRing K] [Nontrivial K] (h : K[X]) :
    ((X : (K[X])[X]) ^ 2 - C h).natDegree = 2 :=
  Polynomial.natDegree_X_pow_sub_C

/-- Canonical `K`-linear map `K[u] × K[u] → HyperellipticRing K h` sending `(p₀, p₁) ↦ p₀(u) + p₁(u) Y`. -/
def toHyperelliptic {K : Type*} [CommRing K] (h : K[X]) : (K[X] × K[X]) →ₗ[K] HyperellipticRing K h where
  toFun p := ofBasePoly h p.1 + ofBasePoly h p.2 * yCoord h
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_smul' c p := by
    change ofBasePoly h (c • p.1) + ofBasePoly h (c • p.2) * yCoord h =
      c • (ofBasePoly h p.1 + ofBasePoly h p.2 * yCoord h)
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    have hc : algebraMap K K[X] c = C c := rfl
    rw [hc, map_mul, map_mul, ofBasePoly_C]
    ring

/-- Remainder pair `(r₀, r₁) ∈ K[u] × K[u]` modulo the monic quadratic `Y² - h(u)`. -/
def hyperellipticRemPair {K : Type*} [CommRing K] (h : K[X]) (P : (K[X])[X]) : K[X] × K[X] :=
  let r := P %ₘ ((X : (K[X])[X]) ^ 2 - C h)
  (r.coeff 0, r.coeff 1)

theorem hyperellipticDecompEquiv_aux {K : Type*} [Field K] (h : K[X]) :
    ∃ e : HyperellipticRing K h ≃ₗ[K] (K[X] × K[X]),
      ∀ p : K[X] × K[X], e.symm p = toHyperelliptic h p := by
  let f : (K[X])[X] := X ^ 2 - C h
  have hf : f.Monic := hyperelliptic_monic h
  have hdeg_f : f.natDegree = 2 := hyperelliptic_natDegree h
  have hf_deg : f.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hf.ne_zero, hdeg_f]
    rfl
  let remAdd : (K[X])[X] →+ (K[X] × K[X]) :=
    { toFun := hyperellipticRemPair h
      map_zero' := by simp [hyperellipticRemPair]
      map_add' := fun P Q => by
        simp [hyperellipticRemPair, Polynomial.add_modByMonic] }
  let descAdd : HyperellipticRing K h →+ (K[X] × K[X]) :=
    QuotientAddGroup.lift (hyperellipticIdeal h).toAddSubgroup remAdd
      (by
        intro P hP
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hP
        have hm0 : P %ₘ f = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hf).mpr hP
        change ((P %ₘ f).coeff 0, (P %ₘ f).coeff 1) = (0, 0)
        simp [hm0])
  let descLin : HyperellipticRing K h →ₗ[K] (K[X] × K[X]) :=
    { toAddHom := descAdd
      map_smul' := fun c x => by
        rcases mkHyperelliptic_surjective h x with ⟨P, rfl⟩
        have hsmul : c • mkHyperelliptic h P =
            mkHyperelliptic h (C (C c) * P) := by
          rw [Algebra.smul_def]
          change mkHyperelliptic h (C (C c)) * mkHyperelliptic h P = mkHyperelliptic h (C (C c) * P)
          rw [← map_mul]
        rw [hsmul]
        change (((C (C c) * P) %ₘ f).coeff 0, ((C (C c) * P) %ₘ f).coeff 1) =
          (c • (P %ₘ f).coeff 0, c • (P %ₘ f).coeff 1)
        have hmod : (C (C c) * P) %ₘ f = C (C c) * (P %ₘ f) := by
          have hdiv := Polynomial.modByMonic_add_div P f
          have hlt : (C (C c) * (P %ₘ f)).degree < f.degree := by
            by_cases hc : c = 0
            · subst hc
              rw [hf_deg]
              simp only [map_zero, zero_mul, Polynomial.degree_zero]
              decide
            · apply lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
              have hC0 : Polynomial.degree (C (C c) : (K[X])[X]) ≤ 0 := Polynomial.degree_C_le
              have hPlt : (P %ₘ f).degree < f.degree :=
                Polynomial.degree_modByMonic_lt P hf
              calc Polynomial.degree (C (C c) : (K[X])[X]) + (P %ₘ f).degree
                  ≤ 0 + (P %ₘ f).degree := add_le_add hC0 (le_refl _)
                _ = (P %ₘ f).degree := zero_add _
                _ < f.degree := hPlt
          have heq : C (C c) * P = C (C c) * (P %ₘ f) + f * (C (C c) * (P /ₘ f)) := by
            conv_lhs => rw [← hdiv]
            ring
          have hself : (C (C c) * (P %ₘ f)) %ₘ f = C (C c) * (P %ₘ f) :=
            (Polynomial.modByMonic_eq_self_iff hf).mpr hlt
          rw [heq, Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_zero_iff_dvd hf).mpr ⟨C (C c) * (P /ₘ f), rfl⟩,
            add_zero, hself]
        rw [hmod]
        apply Prod.ext
        · simp [Algebra.smul_def]
        · simp [Algebra.smul_def] }
  have hleft : ∀ p : K[X] × K[X], descLin (toHyperelliptic h p) = p := by
    intro ⟨p₀, p₁⟩
    have hmk : toHyperelliptic h (p₀, p₁) =
        Ideal.Quotient.mk (hyperellipticIdeal h) (C p₀ + C p₁ * X) := rfl
    rw [hmk]
    change (((C p₀ + C p₁ * X) %ₘ f).coeff 0, ((C p₀ + C p₁ * X) %ₘ f).coeff 1) = (p₀, p₁)
    have hdeg_lt : (C p₀ + C p₁ * X : (K[X])[X]).degree < f.degree := by
      rw [hf_deg]
      apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      rw [max_lt_iff]
      constructor
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      · apply lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
        apply lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
        decide
    rw [(Polynomial.modByMonic_eq_self_iff hf).mpr hdeg_lt]
    ext <;> simp
  have hright : ∀ x : HyperellipticRing K h, toHyperelliptic h (descLin x) = x := by
    intro x
    rcases Ideal.Quotient.mk_surjective x with ⟨P, rfl⟩
    let r := P %ₘ f
    have hr_lt : r.degree < f.degree := Polynomial.degree_modByMonic_lt P hf
    have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
      apply Polynomial.ext
      intro n
      rcases n with _ | _ | n
      · simp
      · simp
      · have hCrhs : (C (r.coeff 0) + C (r.coeff 1) * (X : (K[X])[X])).coeff (n + 2) = 0 := by
          rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by omega),
            Polynomial.coeff_mul_X, Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
        rw [hCrhs]
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hnd : r.natDegree < 2 := by
            rw [hf_deg, Polynomial.degree_eq_natDegree hr0] at hr_lt
            exact WithBot.coe_lt_coe.mp hr_lt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    change Ideal.Quotient.mk (hyperellipticIdeal h) (C (r.coeff 0) + C (r.coeff 1) * X) =
      Ideal.Quotient.mk (hyperellipticIdeal h) P
    rw [← hr_eq]
    symm
    rw [Ideal.Quotient.eq]
    have hdiv := Polynomial.modByMonic_add_div P f
    refine Ideal.mem_span_singleton.mpr ⟨P /ₘ f, ?_⟩
    dsimp [r, f] at hdiv ⊢
    linear_combination -hdiv
  refine ⟨{ toLinearMap := descLin
            invFun := toHyperelliptic h
            left_inv := hright
            right_inv := hleft }, fun _ => rfl⟩

/-- Canonical `K`-linear decomposition `HyperellipticRing K h ≃ₗ[K] K[u] × K[u]`. -/
def hyperellipticDecompEquiv {K : Type*} [Field K] (h : K[X]) :
    HyperellipticRing K h ≃ₗ[K] (K[X] × K[X]) :=
  (hyperellipticDecompEquiv_aux h).choose

@[simp]
theorem hyperellipticDecompEquiv_symm {K : Type*} [Field K] (h : K[X]) (p : K[X] × K[X]) :
    (hyperellipticDecompEquiv h).symm p = toHyperelliptic h p :=
  (hyperellipticDecompEquiv_aux h).choose_spec p

@[simp]
theorem hyperellipticDecompEquiv_toHyperelliptic {K : Type*} [Field K] (h : K[X])
    (p : K[X] × K[X]) :
    hyperellipticDecompEquiv h (toHyperelliptic h p) = p := by
  rw [← hyperellipticDecompEquiv_symm h p, LinearEquiv.apply_symm_apply]

/-! ## 2. Global Generating 1-Form `ω₀ = du / Y` and `Ω[S_h ⁄ K] ≃ₗ[S_h] S_h` -/

/-- The global nowhere-vanishing Kähler 1-form `ω₀ = a(u) Y du + 2 b(u) dY` (`= du / Y`) on
`HyperellipticRing K h` associated to `a * h + b * h' = 1`. -/
def omegaZero {K : Type*} [Field K] (h a b : K[X]) :
    Ω[HyperellipticRing K h ⁄ K] :=
  (ofBasePoly h a * yCoord h) • KaehlerDifferential.D K (HyperellipticRing K h) (uCoord h) +
    (algebraMap K (HyperellipticRing K h) 2 * ofBasePoly h b) •
      KaehlerDifferential.D K (HyperellipticRing K h) (yCoord h)

theorem Kaehler_D_ofBasePoly {K : Type*} [CommRing K] (h : K[X]) (p : K[X]) :
    KaehlerDifferential.D K (HyperellipticRing K h) (ofBasePoly h p) =
      (ofBasePoly h (Polynomial.derivative p)) •
        KaehlerDifferential.D K (HyperellipticRing K h) (uCoord h) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add, ← add_smul]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, ofBasePoly_C, map_pow, ofBasePoly_X,
      Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    induction n with
    | zero =>
      simp
    | succ k ih =>
      have hk : ((uCoord h) ^ (k + 1)) = (uCoord h) ^ k * uCoord h := pow_succ (uCoord h) k
      rw [hk, Derivation.leibniz]
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · rw [Polynomial.derivative_X_pow]
        have hpow_pred : uCoord h * uCoord h ^ (k - 1) = uCoord h ^ k := by
          cases k with
          | zero => contradiction
          | succ m => simp [pow_succ, mul_comm]
        have h1 : (algebraMap K (HyperellipticRing K h) c) •
            ((uCoord h ^ k) • KaehlerDifferential.D K (HyperellipticRing K h) (uCoord h) +
             (uCoord h) • KaehlerDifferential.D K (HyperellipticRing K h) (uCoord h ^ k)) =
            (ofBasePoly h (C c * (C ((k : K) + 1) * X ^ k))) •
              KaehlerDifferential.D K (HyperellipticRing K h) (uCoord h) := by
          rw [smul_add, smul_comm (algebraMap K _ c) (uCoord h), ih,
            Polynomial.derivative_X_pow]
          simp only [smul_smul, map_mul, map_add, map_pow, map_natCast, map_one,
            ofBasePoly_C, ofBasePoly_X, ← add_smul]
          congr 1
          calc algebraMap K (HyperellipticRing K h) c * uCoord h ^ k +
                uCoord h * (algebraMap K (HyperellipticRing K h) c *
                  (algebraMap K (HyperellipticRing K h) (k : K) * uCoord h ^ (k - 1)))
              = algebraMap K (HyperellipticRing K h) c * uCoord h ^ k +
                algebraMap K (HyperellipticRing K h) c *
                  algebraMap K (HyperellipticRing K h) (k : K) * (uCoord h * uCoord h ^ (k - 1)) := by ring
            _ = algebraMap K (HyperellipticRing K h) c *
                  ((algebraMap K (HyperellipticRing K h) (k : K) + 1) * uCoord h ^ k) := by
                rw [hpow_pred]
                ring
        simpa [Nat.cast_add, Nat.cast_one] using h1

theorem two_yCoord_smul_D_yCoord {K : Type*} [CommRing K] (h : K[X]) :
    (algebraMap K (HyperellipticRing K h) 2 * yCoord h) •
      KaehlerDifferential.D K (HyperellipticRing K h) (yCoord h) =
    (ofBasePoly h (Polynomial.derivative h)) •
      KaehlerDifferential.D K (HyperellipticRing K h) (uCoord h) := by
  have hsq := congrArg (KaehlerDifferential.D K (HyperellipticRing K h)) (yCoord_sq h)
  rw [Kaehler_D_ofBasePoly] at hsq
  have hlhs : KaehlerDifferential.D K (HyperellipticRing K h) ((yCoord h) ^ 2) =
      (algebraMap K (HyperellipticRing K h) 2 * yCoord h) •
        KaehlerDifferential.D K (HyperellipticRing K h) (yCoord h) := by
    rw [sq, Derivation.leibniz, ← two_smul (HyperellipticRing K h), smul_smul, map_ofNat]
  rw [← hlhs, hsq]

theorem yCoord_smul_omegaZero {K : Type*} [Field K] {h a b : K[X]}
    (hbez : a * h + b * Polynomial.derivative h = 1) :
    (yCoord h) • omegaZero h a b = KaehlerDifferential.D K (HyperellipticRing K h) (uCoord h) := by
  unfold omegaZero
  rw [smul_add, smul_smul, smul_smul]
  have h1 : yCoord h * (ofBasePoly h a * yCoord h) = ofBasePoly h (a * h) := by
    calc yCoord h * (ofBasePoly h a * yCoord h)
        = ofBasePoly h a * (yCoord h) ^ 2 := by ring
      _ = ofBasePoly h (a * h) := by rw [yCoord_sq, map_mul]
  have h2 : (yCoord h * (algebraMap K (HyperellipticRing K h) 2 * ofBasePoly h b)) •
      KaehlerDifferential.D K (HyperellipticRing K h) (yCoord h) =
      (ofBasePoly h (b * Polynomial.derivative h)) •
        KaehlerDifferential.D K (HyperellipticRing K h) (uCoord h) := by
    have hmul : yCoord h * (algebraMap K (HyperellipticRing K h) 2 * ofBasePoly h b) =
        ofBasePoly h b * (algebraMap K (HyperellipticRing K h) 2 * yCoord h) := by ring
    rw [hmul, ← smul_smul, two_yCoord_smul_D_yCoord, smul_smul, ← map_mul]
  rw [h1, h2, ← add_smul, ← map_add, hbez, map_one, one_smul]

theorem half_dh_smul_omegaZero {K : Type*} [Field K] [CharZero K] {h a b : K[X]}
    (hbez : a * h + b * Polynomial.derivative h = 1) :
    (ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h)) • omegaZero h a b =
      KaehlerDifferential.D K (HyperellipticRing K h) (yCoord h) := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  unfold omegaZero
  rw [smul_add, smul_smul, smul_smul]
  have h1 : (ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h) * (ofBasePoly h a * yCoord h)) •
      KaehlerDifferential.D K (HyperellipticRing K h) (uCoord h) =
      (ofBasePoly h (a * h)) • KaehlerDifferential.D K (HyperellipticRing K h) (yCoord h) := by
    have hmul : ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h) * (ofBasePoly h a * yCoord h) =
        (ofBasePoly h a * ofBasePoly h (C (2⁻¹ : K)) * yCoord h) *
          ofBasePoly h (Polynomial.derivative h) := by
      simp only [map_mul]
      ring
    rw [hmul, ← smul_smul, ← two_yCoord_smul_D_yCoord, smul_smul]
    congr 1
    calc ofBasePoly h a * ofBasePoly h (C (2⁻¹ : K)) * yCoord h *
          (algebraMap K (HyperellipticRing K h) 2 * yCoord h)
        = ofBasePoly h a * (yCoord h) ^ 2 *
          (ofBasePoly h (C (2⁻¹ : K)) * algebraMap K (HyperellipticRing K h) 2) := by ring
      _ = ofBasePoly h (a * h) * algebraMap K (HyperellipticRing K h) (2⁻¹ * 2) := by
        rw [yCoord_sq, ← map_mul, ofBasePoly_C, ← map_mul]
      _ = ofBasePoly h (a * h) := by rw [inv_mul_cancel₀ h2ne, map_one, mul_one]
  have h2 : ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h) *
      (algebraMap K (HyperellipticRing K h) 2 * ofBasePoly h b) =
      ofBasePoly h (b * Polynomial.derivative h) := by
    calc ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h) *
          (algebraMap K (HyperellipticRing K h) 2 * ofBasePoly h b)
        = ofBasePoly h (b * Polynomial.derivative h) *
          (ofBasePoly h (C (2⁻¹ : K)) * algebraMap K (HyperellipticRing K h) 2) := by
          simp only [map_mul]; ring
      _ = ofBasePoly h (b * Polynomial.derivative h) *
          algebraMap K (HyperellipticRing K h) (2⁻¹ * 2) := by
          rw [ofBasePoly_C, ← map_mul]
      _ = ofBasePoly h (b * Polynomial.derivative h) := by
          rw [inv_mul_cancel₀ h2ne, map_one, mul_one]
  rw [h1, h2, ← add_smul, ← map_add, hbez, map_one, one_smul]

/-- Formal `u`-derivation `d/du` on `K[X]` packaged as a `RingDeriv K[X]`. -/
def polyUDeriv (K : Type*) [CommRing K] : RingDeriv K[X] where
  toAddHom := Polynomial.derivative.toAddMonoidHom
  leibniz p q := by
    change Polynomial.derivative (p * q) = p * Polynomial.derivative q + q * Polynomial.derivative p
    rw [Polynomial.derivative_mul]
    ring

/-- The `K`-derivation `∂_{ω₀}` on `HyperellipticRing K h` dual to `ω₀ = du / Y`, sending
`u ↦ Y` and `Y ↦ (1/2) h'(u)`. -/
def hyperellipticDualDeriv {K : Type*} [Field K] [CharZero K] (h : K[X]) :
    Derivation K (HyperellipticRing K h) (HyperellipticRing K h) := by
  let h2ne : (2 : K) ≠ 0 := two_ne_zero
  let du : RingDeriv K[X] := polyUDeriv K
  let dA : RingDeriv (K[X])[X] :=
    { toAddHom :=
        { toFun := fun P =>
            (X : (K[X])[X]) * polyCoeffDeriv du P +
              Polynomial.derivative P * C (C (2⁻¹ : K) * Polynomial.derivative h)
          map_zero' := by simp
          map_add' := fun P Q => by
            simp only [map_add, mul_add, add_mul]
            abel }
      leibniz := fun P Q => by
        change (X : (K[X])[X]) * polyCoeffDeriv du (P * Q) +
            Polynomial.derivative (P * Q) * C (C (2⁻¹ : K) * Polynomial.derivative h) =
          P * ((X : (K[X])[X]) * polyCoeffDeriv du Q +
            Polynomial.derivative Q * C (C (2⁻¹ : K) * Polynomial.derivative h)) +
          Q * ((X : (K[X])[X]) * polyCoeffDeriv du P +
            Polynomial.derivative P * C (C (2⁻¹ : K) * Polynomial.derivative h))
        rw [polyCoeffDeriv_mul, Polynomial.derivative_mul]
        ring }
  have hdA_f : dA ((X : (K[X])[X]) ^ 2 - C h) = 0 := by
    change (X : (K[X])[X]) * polyCoeffDeriv du ((X : (K[X])[X]) ^ 2 - C h) +
        Polynomial.derivative ((X : (K[X])[X]) ^ 2 - C h) *
          C (C (2⁻¹ : K) * Polynomial.derivative h) = 0
    rw [map_sub, polyCoeffDeriv_X_pow, polyCoeffDeriv_C, zero_sub,
      map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    have hdu_h : du h = Polynomial.derivative h := rfl
    rw [hdu_h]
    have h2 : C ((2 : ℕ) : K[X]) * (X : (K[X])[X]) ^ (2 - 1) *
        C (C (2⁻¹ : K) * Polynomial.derivative h) =
        (X : (K[X])[X]) * C (Polynomial.derivative h) := by
      have hC2 : (C ((2 : ℕ) : K[X]) : (K[X])[X]) * C (C (2⁻¹ : K) * Polynomial.derivative h) =
          C (Polynomial.derivative h) := by
        rw [← map_mul]
        congr 1
        have hcast2 : ((2 : ℕ) : K[X]) = C (2 : K) := by
          ext k; rcases k with _ | k <;> simp
        rw [hcast2, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h2ne, map_one, one_mul]
      calc C ((2 : ℕ) : K[X]) * (X : (K[X])[X]) ^ (2 - 1) *
            C (C (2⁻¹ : K) * Polynomial.derivative h)
          = (X : (K[X])[X]) * (C ((2 : ℕ) : K[X]) *
            C (C (2⁻¹ : K) * Polynomial.derivative h)) := by simp [pow_one]; ring
        _ = (X : (K[X])[X]) * C (Polynomial.derivative h) := by rw [hC2]
    rw [h2]
    ring
  let qAdd : HyperellipticRing K h →+ HyperellipticRing K h :=
    QuotientAddGroup.lift (hyperellipticIdeal h).toAddSubgroup
      ((Ideal.Quotient.mk (hyperellipticIdeal h)).toAddMonoidHom.comp dA.toAddHom)
      (by
        intro P hP
        change Ideal.Quotient.mk (hyperellipticIdeal h) (dA P) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hP
        rcases hP with ⟨Q, rfl⟩
        rw [dA.map_mul, hdA_f, mul_zero, add_zero]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let qLin : HyperellipticRing K h →ₗ[K] HyperellipticRing K h :=
    { toAddHom := qAdd
      map_smul' := fun c x => by
        rcases mkHyperelliptic_surjective h x with ⟨P, rfl⟩
        have hsmul : c • mkHyperelliptic h P =
            mkHyperelliptic h (C (C c) * P) := by
          rw [Algebra.smul_def]
          change mkHyperelliptic h (C (C c)) * mkHyperelliptic h P = mkHyperelliptic h (C (C c) * P)
          rw [← map_mul]
        have hdA_c : dA (C (C c)) = 0 := by
          change (X : (K[X])[X]) * polyCoeffDeriv du (C (C c)) +
            Polynomial.derivative (C (C c)) * _ = 0
          have hduc : du (C c) = 0 := Polynomial.derivative_C
          simp [hduc]
        rw [hsmul]
        change mkHyperelliptic h (dA (C (C c) * P)) =
          (RingHom.id K c) • mkHyperelliptic h (dA P)
        rw [RingHom.id_apply, dA.map_mul, hdA_c, mul_zero, add_zero, map_mul, Algebra.smul_def]
        rfl }
  exact
    { toLinearMap := qLin
      map_one_eq_zero' := by
        change Ideal.Quotient.mk (hyperellipticIdeal h) (dA 1) = 0
        simp
      leibniz' := fun x y => by
        rcases mkHyperelliptic_surjective h x with ⟨P, rfl⟩
        rcases mkHyperelliptic_surjective h y with ⟨Q, rfl⟩
        rw [smul_eq_mul, smul_eq_mul]
        change mkHyperelliptic h (dA (P * Q)) =
          mkHyperelliptic h P * mkHyperelliptic h (dA Q) +
          mkHyperelliptic h Q * mkHyperelliptic h (dA P)
        rw [dA.map_mul, map_add, map_mul, map_mul] }

theorem hyperellipticDualDeriv_uCoord {K : Type*} [Field K] [CharZero K] (h : K[X]) :
    hyperellipticDualDeriv h (uCoord h) = yCoord h := by
  change Ideal.Quotient.mk (hyperellipticIdeal h)
      ((X : (K[X])[X]) * polyCoeffDeriv (polyUDeriv K) (C Polynomial.X) +
       Polynomial.derivative (C Polynomial.X) * _) = yCoord h
  simp only [polyCoeffDeriv_C, Polynomial.derivative_C, zero_mul, add_zero]
  change Ideal.Quotient.mk (hyperellipticIdeal h)
      ((X : (K[X])[X]) * C (Polynomial.derivative Polynomial.X)) = yCoord h
  simp [yCoord]

theorem hyperellipticDualDeriv_yCoord {K : Type*} [Field K] [CharZero K] (h : K[X]) :
    hyperellipticDualDeriv h (yCoord h) =
      ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h) := by
  change Ideal.Quotient.mk (hyperellipticIdeal h)
      ((X : (K[X])[X]) * polyCoeffDeriv (polyUDeriv K) (X : (K[X])[X]) +
       Polynomial.derivative (X : (K[X])[X]) * C (C (2⁻¹ : K) * Polynomial.derivative h)) = _
  have hX0 : polyCoeffDeriv (polyUDeriv K) (X : (K[X])[X]) = 0 := by
    simpa using polyCoeffDeriv_X_pow (polyUDeriv K) 1
  rw [hX0, mul_zero, zero_add, Polynomial.derivative_X, one_mul]
  rfl

theorem hyperellipticDualDeriv_ofBasePoly {K : Type*} [Field K] [CharZero K] (h p : K[X]) :
    hyperellipticDualDeriv h (ofBasePoly h p) =
      ofBasePoly h (Polynomial.derivative p) * yCoord h := by
  change Ideal.Quotient.mk (hyperellipticIdeal h)
      ((X : (K[X])[X]) * polyCoeffDeriv (polyUDeriv K) (C p) + Polynomial.derivative (C p) * _) = _
  simp only [polyCoeffDeriv_C, Polynomial.derivative_C, zero_mul, add_zero]
  change Ideal.Quotient.mk (hyperellipticIdeal h)
      ((X : (K[X])[X]) * C (Polynomial.derivative p)) =
    ofBasePoly h (Polynomial.derivative p) * yCoord h
  rw [mul_comm]
  rfl

/-- Universal lift of a derivation `D' : Derivation R S S` to an `S`-linear map `Ω[S⁄R] →ₗ[S] S`. -/
def liftKaehlerSelf {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D' : Derivation R S S) : Ω[S ⁄ R] →ₗ[S] S :=
  Derivation.liftKaehlerDifferential D'

theorem liftKaehlerSelf_comp_D {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D' : Derivation R S S) (s : S) :
    liftKaehlerSelf D' (KaehlerDifferential.D R S s) = D' s :=
  Derivation.liftKaehlerDifferential_comp_D D' s

/-- Global `S_h`-linear trivialization `Ω[HyperellipticRing K h ⁄ K] ≃ₗ[S_h] S_h` sending
`ω₀ = du / Y ↦ 1` and `s • ω₀ ← s`. -/
def hyperellipticKaehlerEquiv {K : Type*} [Field K] [CharZero K] {h a b : K[X]}
    (hbez : a * h + b * Polynomial.derivative h = 1) :
    Ω[HyperellipticRing K h ⁄ K] ≃ₗ[HyperellipticRing K h] HyperellipticRing K h := by
  let ι : Ω[HyperellipticRing K h ⁄ K] →ₗ[HyperellipticRing K h] HyperellipticRing K h :=
    liftKaehlerSelf (hyperellipticDualDeriv h)
  let φ : HyperellipticRing K h →ₗ[HyperellipticRing K h] Ω[HyperellipticRing K h ⁄ K] :=
    { toFun := fun s => s • omegaZero h a b
      map_add' := fun x y => add_smul x y _
      map_smul' := fun r s => by simp [smul_smul] }
  have hι_D : ∀ s : HyperellipticRing K h,
      ι (KaehlerDifferential.D K (HyperellipticRing K h) s) = hyperellipticDualDeriv h s :=
    liftKaehlerSelf_comp_D (hyperellipticDualDeriv h)
  have hι_omega : ι (omegaZero h a b) = 1 := by
    unfold omegaZero
    rw [map_add, map_smul, map_smul, hι_D, hι_D,
      hyperellipticDualDeriv_uCoord, hyperellipticDualDeriv_yCoord]
    simp only [smul_eq_mul]
    have h1 : ofBasePoly h a * yCoord h * yCoord h = ofBasePoly h (a * h) := by
      calc ofBasePoly h a * yCoord h * yCoord h
          = ofBasePoly h a * (yCoord h) ^ 2 := by ring
        _ = ofBasePoly h (a * h) := by rw [yCoord_sq, map_mul]
    have h2 : algebraMap K (HyperellipticRing K h) 2 * ofBasePoly h b *
        ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h) =
        ofBasePoly h (b * Polynomial.derivative h) := by
      calc algebraMap K (HyperellipticRing K h) 2 * ofBasePoly h b *
            ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h)
          = (algebraMap K (HyperellipticRing K h) (2 * 2⁻¹)) *
            ofBasePoly h (b * Polynomial.derivative h) := by
            simp only [map_mul, ofBasePoly_C]
            ring
        _ = ofBasePoly h (b * Polynomial.derivative h) := by
            rw [mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one, one_mul]
    rw [h1, h2, ← map_add, hbez, map_one]
  have hleft : ∀ s : HyperellipticRing K h, ι (φ s) = s := by
    intro s
    change ι (s • omegaZero h a b) = s
    rw [map_smul, hι_omega, smul_eq_mul, mul_one]
  have hright_D : ∀ s : HyperellipticRing K h,
      φ (ι (KaehlerDifferential.D K (HyperellipticRing K h) s)) =
        KaehlerDifferential.D K (HyperellipticRing K h) s := by
    intro s
    rw [← (hyperellipticDecompEquiv h).symm_apply_apply s, hyperellipticDecompEquiv_symm]
    rcases hyperellipticDecompEquiv h s with ⟨p₀, p₁⟩
    unfold toHyperelliptic
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hι_D, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hyperellipticDualDeriv_ofBasePoly, hyperellipticDualDeriv_ofBasePoly,
      hyperellipticDualDeriv_yCoord]
    change (ofBasePoly h (Polynomial.derivative p₀) * yCoord h +
        (ofBasePoly h p₁ * ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h) +
         yCoord h * (ofBasePoly h (Polynomial.derivative p₁) * yCoord h))) • omegaZero h a b =
      KaehlerDifferential.D K (HyperellipticRing K h) (ofBasePoly h p₀ + ofBasePoly h p₁ * yCoord h)
    rw [map_add, Kaehler_D_ofBasePoly, Derivation.leibniz, Kaehler_D_ofBasePoly]
    rw [add_smul, add_smul]
    congr 1
    · rw [← smul_smul, yCoord_smul_omegaZero hbez]
    · congr 1
      · rw [← smul_smul, half_dh_smul_omegaZero hbez]
      · rw [show yCoord h * (ofBasePoly h (Polynomial.derivative p₁) * yCoord h) =
          (yCoord h * ofBasePoly h (Polynomial.derivative p₁)) * yCoord h by ring,
          ← smul_smul, yCoord_smul_omegaZero hbez, smul_smul]
  have hright : ∀ ω : Ω[HyperellipticRing K h ⁄ K], φ (ι ω) = ω := by
    intro ω
    have htop : ω ∈ Submodule.span (HyperellipticRing K h)
        (Set.range (KaehlerDifferential.D K (HyperellipticRing K h))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ htop
    · rintro _ ⟨s, rfl⟩
      exact hright_D s
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro s x _ hx
      rw [map_smul, map_smul, hx]
  exact { toLinearMap := ι
          invFun := φ
          left_inv := hright
          right_inv := hleft }

@[simp]
theorem hyperellipticKaehlerEquiv_symm_one {K : Type*} [Field K] [CharZero K] {h a b : K[X]}
    (hbez : a * h + b * Polynomial.derivative h = 1) :
    (hyperellipticKaehlerEquiv hbez).symm 1 = omegaZero h a b := by
  change (1 : HyperellipticRing K h) • omegaZero h a b = omegaZero h a b
  exact one_smul _ _

@[simp]
theorem hyperellipticKaehlerEquiv_omegaZero {K : Type*} [Field K] [CharZero K] {h a b : K[X]}
    (hbez : a * h + b * Polynomial.derivative h = 1) :
    hyperellipticKaehlerEquiv hbez (omegaZero h a b) = 1 := by
  rw [← hyperellipticKaehlerEquiv_symm_one hbez, LinearEquiv.apply_symm_apply]

/-! ## 3. Exact Rank-`2g` Algebraic de Rham Basis `[u^k ω₀]_{k=0}^{2g-1}` -/

/-- The even-part exact differential operator `T_h(f₁) = f₁' h + (1/2) f₁ h'` on `K[u]`. -/
def hyperellipticExactOp {K : Type*} [Field K] (h : K[X]) : K[X] →ₗ[K] K[X] where
  toFun f₁ := Polynomial.derivative f₁ * h + C (2⁻¹ : K) * (f₁ * Polynomial.derivative h)
  map_add' f₁ f₂ := by
    simp only [map_add, add_mul, mul_add]
    abel
  map_smul' c f₁ := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    have hc : algebraMap K K[X] c = C c := rfl
    rw [hc, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    ring

theorem poly_derivative_surjective {K : Type*} [Field K] [CharZero K] (p : K[X]) :
    ∃ f₀ : K[X], Polynomial.derivative f₀ = p := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial (i + 1) (p.coeff i / ((i : K) + 1)), ?_⟩
  ext k
  rw [map_sum, Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.derivative_monomial]
      have hk1 : ((k : K) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      simp [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hk1]
    · intro i _ hik
      rw [Polynomial.derivative_monomial, Polynomial.coeff_monomial]
      simp [hik]
    · intro hk'; exact absurd hk hk'
  · rw [Finset.sum_eq_zero]
    · have hlt : p.natDegree < k := by
        rw [Finset.mem_range] at hk; omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm
    · intro i hi
      rw [Polynomial.derivative_monomial, Polynomial.coeff_monomial]
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [hik]

theorem hyperellipticExactOp_deg_and_lc {K : Type*} [Field K] [CharZero K]
    {g : ℕ} {h : K[X]} (hh_ne : h ≠ 0) (hdeg : h.natDegree = 2 * g + 1)
    {f₁ : K[X]} (hf₁ : f₁ ≠ 0) :
    (hyperellipticExactOp h f₁).natDegree = f₁.natDegree + 2 * g ∧
      (hyperellipticExactOp h f₁).coeff (f₁.natDegree + 2 * g) =
        ((f₁.natDegree : K) + ((2 * g + 1 : ℕ) : K) * 2⁻¹) * f₁.leadingCoeff * h.leadingCoeff ∧
      (hyperellipticExactOp h f₁).coeff (f₁.natDegree + 2 * g) ≠ 0 := by
  let m := f₁.natDegree
  have hhalf_ne : ((m : K) + ((2 * g + 1 : ℕ) : K) * 2⁻¹) ≠ 0 := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    intro h0
    have hmul := congrArg (2 * ·) h0
    simp only [mul_add, mul_zero] at hmul
    rw [← mul_assoc, mul_comm (2 : K) ((2 * g + 1 : ℕ) : K), mul_assoc,
      mul_inv_cancel₀ h2, mul_one] at hmul
    have hnat : ((2 * m + (2 * g + 1) : ℕ) : K) = 0 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hmul ⊢
      exact hmul
    have hpos : 2 * m + (2 * g + 1) ≠ 0 := by omega
    exact hpos (Nat.cast_eq_zero.mp hnat)
  have hcoeff_ne :
      ((m : K) + ((2 * g + 1 : ℕ) : K) * 2⁻¹) * f₁.leadingCoeff * h.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero hhalf_ne (Polynomial.leadingCoeff_ne_zero.mpr hf₁))
      (Polynomial.leadingCoeff_ne_zero.mpr hh_ne)
  have hle : ∀ k : ℕ, m + 2 * g < k → (hyperellipticExactOp h f₁).coeff k = 0 := by
    intro k hk
    unfold hyperellipticExactOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 : (Polynomial.derivative f₁ * h).coeff k = 0 := by
      by_cases hdf : Polynomial.derivative f₁ = 0
      · simp [hdf]
      · have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : f₁.natDegree = 0 := by dsimp [m] at hm0; omega
          rcases Polynomial.natDegree_eq_zero.mp hm0' with ⟨c, hc⟩
          apply hdf
          rw [← hc, Polynomial.derivative_C]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hd1 : (Polynomial.derivative f₁).natDegree ≤ m - 1 :=
          Polynomial.natDegree_derivative_le f₁
        calc (Polynomial.derivative f₁ * h).natDegree
            ≤ (Polynomial.derivative f₁).natDegree + h.natDegree := Polynomial.natDegree_mul_le
          _ ≤ (m - 1) + (2 * g + 1) := add_le_add hd1 (le_of_eq hdeg)
          _ < k := by omega
    have h2 : (f₁ * Polynomial.derivative h).coeff k = 0 := by
      by_cases hdh : Polynomial.derivative h = 0
      · simp [hdh]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hd2 : (Polynomial.derivative h).natDegree ≤ (2 * g + 1) - 1 := by
          rw [← hdeg]; exact Polynomial.natDegree_derivative_le h
        calc (f₁ * Polynomial.derivative h).natDegree
            ≤ f₁.natDegree + (Polynomial.derivative h).natDegree := Polynomial.natDegree_mul_le
          _ ≤ m + ((2 * g + 1) - 1) := add_le_add (le_refl _) hd2
          _ < k := by omega
    simp [h1, h2]
  have htop : (hyperellipticExactOp h f₁).coeff (m + 2 * g) =
      ((m : K) + ((2 * g + 1 : ℕ) : K) * 2⁻¹) * f₁.leadingCoeff * h.leadingCoeff := by
    unfold hyperellipticExactOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 : (Polynomial.derivative f₁ * h).coeff (m + 2 * g) =
        (m : K) * f₁.leadingCoeff * h.leadingCoeff := by
      cases hm_eq : m with
      | zero =>
        have hdf : Polynomial.derivative f₁ = 0 := by
          rcases Polynomial.natDegree_eq_zero.mp hm_eq with ⟨c, hc⟩
          rw [← hc, Polynomial.derivative_C]
        simp [hdf]
      | succ m' =>
        have hsum : m' + (2 * g + 1) = (m' + 1) + 2 * g := by omega
        rw [← hsum, ← hdeg]
        have hd_hi : ∀ i > m', (Polynomial.derivative f₁).coeff i = 0 := by
          intro i hi
          rw [Polynomial.coeff_derivative]
          have hgt : f₁.natDegree < i + 1 := by dsimp [m] at hm_eq; omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (m', h.natDegree)]
        · rw [Polynomial.coeff_derivative]
          have hfd : m' + 1 = f₁.natDegree := by dsimp [m] at hm_eq; omega
          rw [hfd, ← Polynomial.leadingCoeff, ← Polynomial.leadingCoeff, ← hfd]
          push_cast
          ring
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : m' < a
          · rw [hd_hi a ha, zero_mul]
          · have hb : h.natDegree < b := by
              by_contra hnb
              apply hne
              ext <;> omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, mul_zero]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_antidiagonal.mpr rfl)
    have h2 : (f₁ * Polynomial.derivative h).coeff (m + 2 * g) =
        ((2 * g + 1 : ℕ) : K) * f₁.leadingCoeff * h.leadingCoeff := by
      have hd_hi : ∀ j > 2 * g, (Polynomial.derivative h).coeff j = 0 := by
        intro j hj
        rw [Polynomial.coeff_derivative]
        have hgt : h.natDegree < j + 1 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, 2 * g)]
      · dsimp only []
        rw [Polynomial.coeff_derivative, show 2 * g + 1 = h.natDegree from hdeg.symm,
          show f₁.coeff m = f₁.leadingCoeff from rfl, ← Polynomial.leadingCoeff, hdeg]
        push_cast
        ring
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : m < a
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
        · have hb : 2 * g < b := by
            by_contra hnb
            apply hne
            ext <;> omega
          rw [hd_hi b hb, mul_zero]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_antidiagonal.mpr rfl)
    rw [h1, h2]
    ring
  have hnd : (hyperellipticExactOp h f₁).natDegree = m + 2 * g := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hle
    · exact Polynomial.le_natDegree_of_ne_zero (htop ▸ hcoeff_ne)
  exact ⟨hnd, htop, htop ▸ hcoeff_ne⟩

theorem hyperellipticExactOp_reduction {K : Type*} [Field K] [CharZero K]
    {g : ℕ} {h : K[X]} (hh_ne : h ≠ 0) (hdeg : h.natDegree = 2 * g + 1) (p : K[X]) :
    ∃ (v : Fin (2 * g) → K) (f₁ : K[X]),
      p = (∑ k : Fin (2 * g), C (v k) * X ^ k.val) + hyperellipticExactOp h f₁ := by
  suffices hrec : ∀ d : ℕ, ∀ p : K[X], p.natDegree ≤ d →
      ∃ (v : Fin (2 * g) → K) (f₁ : K[X]),
        p = (∑ k : Fin (2 * g), C (v k) * X ^ k.val) + hyperellipticExactOp h f₁ by
    exact hrec p.natDegree p (le_refl _)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp_le
    by_cases hp0 : p = 0
    · refine ⟨0, 0, ?_⟩
      simp [hp0]
    · by_cases hlt : p.natDegree < 2 * g
      · refine ⟨fun k => p.coeff k.val, 0, ?_⟩
        rw [map_zero, add_zero]
        ext n
        rw [Polynomial.finsetSum_coeff]
        by_cases hn : n < 2 * g
        · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin (2 * g))]
          · simp
          · intro k _ hk
            have hkn : n ≠ k.val := fun heq => hk (Fin.ext heq.symm)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkn]
          · intro hmem; exact absurd (Finset.mem_univ (⟨n, hn⟩ : Fin (2 * g))) hmem
        · rw [Finset.sum_eq_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · intro k _
            have hkn : n ≠ k.val := by have := k.isLt; omega
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkn]
      · have hge : 2 * g ≤ p.natDegree := Nat.le_of_not_lt hlt
        let m := p.natDegree - 2 * g
        have hm_add : m + 2 * g = p.natDegree := by omega
        have hXm_ne : (X ^ m : K[X]) ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
        have hXm_deg : (X ^ m : K[X]).natDegree = m := Polynomial.natDegree_X_pow m
        rcases hyperellipticExactOp_deg_and_lc hh_ne hdeg hXm_ne with ⟨ht_deg, _, ht_ne⟩
        rw [hXm_deg, hm_add] at ht_deg ht_ne
        let c := p.coeff p.natDegree / (hyperellipticExactOp h (X ^ m)).coeff p.natDegree
        let p' := p - C c * hyperellipticExactOp h (X ^ m)
        have hp'_top : p'.coeff p.natDegree = 0 := by
          dsimp [p', c]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, div_mul_cancel₀ _ ht_ne]
          exact sub_self _
        by_cases hp'0 : p' = 0
        · refine ⟨0, C c * X ^ m, ?_⟩
          have h0sum : (∑ k : Fin (2 * g), C ((0 : Fin (2 * g) → K) k) * (X : K[X]) ^ k.val) = 0 := by
            simp
          rw [h0sum, zero_add]
          have hlin : hyperellipticExactOp h (C c * X ^ m) =
              C c * hyperellipticExactOp h (X ^ m) := by
            have hsmul : C c * (X ^ m : K[X]) = c • (X ^ m : K[X]) := by
              rw [Algebra.smul_def]; rfl
            have hsmul2 : C c * hyperellipticExactOp h (X ^ m) =
                c • hyperellipticExactOp h (X ^ m) := by
              rw [Algebra.smul_def]; rfl
            rw [hsmul, map_smul, hsmul2]
          rw [hlin]
          exact sub_eq_zero.mp hp'0
        · have hp'_lt : p'.natDegree < d := by
            have hle' : p'.natDegree ≤ p.natDegree := by
              apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
              intro k hk
              dsimp [p']
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                Polynomial.coeff_eq_zero_of_natDegree_lt hk,
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
            have hne_deg : p'.natDegree ≠ p.natDegree := by
              intro heq
              apply Polynomial.leadingCoeff_ne_zero.mpr hp'0
              rw [Polynomial.leadingCoeff, heq, hp'_top]
            omega
          rcases ih p'.natDegree hp'_lt p' (le_refl _) with ⟨v, f₁, hf₁_eq⟩
          refine ⟨v, f₁ + C c * X ^ m, ?_⟩
          have hlin : hyperellipticExactOp h (C c * X ^ m) =
              C c * hyperellipticExactOp h (X ^ m) := by
            have hsmul : C c * (X ^ m : K[X]) = c • (X ^ m : K[X]) := by
              rw [Algebra.smul_def]; rfl
            have hsmul2 : C c * hyperellipticExactOp h (X ^ m) =
                c • hyperellipticExactOp h (X ^ m) := by
              rw [Algebra.smul_def]; rfl
            rw [hsmul, map_smul, hsmul2]
          rw [map_add, hlin, ← add_assoc, ← hf₁_eq]
          dsimp [p']
          ring

theorem hyperellipticExactOp_unique {K : Type*} [Field K] [CharZero K]
    {g : ℕ} {h : K[X]} (hh_ne : h ≠ 0) (hdeg : h.natDegree = 2 * g + 1)
    (v : Fin (2 * g) → K) (f₁ : K[X])
    (hzero : (∑ k : Fin (2 * g), C (v k) * X ^ k.val) + hyperellipticExactOp h f₁ = 0) :
    v = 0 ∧ f₁ = 0 := by
  have hf₁0 : f₁ = 0 := by
    by_contra hf₁_ne
    rcases hyperellipticExactOp_deg_and_lc hh_ne hdeg hf₁_ne with ⟨_, _, htop_ne⟩
    have hsum_zero : (∑ k : Fin (2 * g), C (v k) * (X : K[X]) ^ k.val).coeff
        (f₁.natDegree + 2 * g) = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hkn : f₁.natDegree + 2 * g ≠ k.val := by have := k.isLt; omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkn]
    have hc := congrArg (fun q => q.coeff (f₁.natDegree + 2 * g)) hzero
    rw [Polynomial.coeff_add, hsum_zero, zero_add, Polynomial.coeff_zero] at hc
    exact htop_ne hc
  subst hf₁0
  rw [map_zero, add_zero] at hzero
  refine ⟨?_, rfl⟩
  ext k
  have hc := congrArg (fun q => q.coeff k.val) hzero
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single k] at hc
  · simpa using hc
  · intro j _ hjk
    have hjne : k.val ≠ j.val := fun heq => hjk (Fin.ext heq.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjne]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-- Exact `K`-linear equivalence `AlgebraicDeRhamH1 K (HyperellipticRing K h) ≃ₗ[K] (Fin (2*g) → K)`
sending `deRhamClass ((uCoord h ^ k) • omegaZero h a b) ← Pi.single k 1`. -/
theorem hyperellipticKaehlerEquiv_D {K : Type*} [Field K] [CharZero K] {h a b : K[X]}
    (hbez : a * h + b * Polynomial.derivative h = 1) (s : HyperellipticRing K h) :
    hyperellipticKaehlerEquiv hbez (KaehlerDifferential.D K (HyperellipticRing K h) s) =
      hyperellipticDualDeriv h s :=
  liftKaehlerSelf_comp_D (hyperellipticDualDeriv h) s

theorem hyperellipticDeRhamBasisEquiv_aux {K : Type*} [Field K] [CharZero K]
    {g : ℕ} {h a b : K[X]}
    (hdeg : h.natDegree = 2 * g + 1)
    (hbez : a * h + b * Polynomial.derivative h = 1) :
    ∃ e : AlgebraicDeRhamH1 K (HyperellipticRing K h) ≃ₗ[K] (Fin (2 * g) → K),
      ∀ v : Fin (2 * g) → K,
        e.symm v = deRhamClass
          ((ofBasePoly h (∑ k : Fin (2 * g), C (v k) * X ^ k.val)) • omegaZero h a b) := by
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  let eK := hyperellipticKaehlerEquiv hbez
  let eD := hyperellipticDecompEquiv h
  have hexact_iff : ∀ ω : Ω[HyperellipticRing K h ⁄ K],
      ω ∈ ExactKaehlerSubmodule K (HyperellipticRing K h) ↔
        ∃ f₁ : K[X], (eD (eK ω)).1 = hyperellipticExactOp h f₁ := by
    intro ω
    constructor
    · rintro ⟨s, rfl⟩
      rw [← eD.symm_apply_apply s, hyperellipticDecompEquiv_symm]
      rcases eD s with ⟨f₀, f₁⟩
      refine ⟨f₁, ?_⟩
      change (eD (eK (KaehlerDifferential.D K (HyperellipticRing K h)
        (toHyperelliptic h (f₀, f₁))))).1 = hyperellipticExactOp h f₁
      rw [hyperellipticKaehlerEquiv_D hbez]
      unfold toHyperelliptic
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        hyperellipticDualDeriv_ofBasePoly,
        hyperellipticDualDeriv_ofBasePoly, hyperellipticDualDeriv_yCoord]
      have hrew : ofBasePoly h (Polynomial.derivative f₀) * yCoord h +
          (ofBasePoly h f₁ * ofBasePoly h (C (2⁻¹ : K) * Polynomial.derivative h) +
           yCoord h * (ofBasePoly h (Polynomial.derivative f₁) * yCoord h)) =
          toHyperelliptic h (hyperellipticExactOp h f₁, Polynomial.derivative f₀) := by
        unfold toHyperelliptic hyperellipticExactOp
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul]
        calc ofBasePoly h (Polynomial.derivative f₀) * yCoord h +
              (ofBasePoly h f₁ * (ofBasePoly h (C (2⁻¹ : K)) * ofBasePoly h (Polynomial.derivative h)) +
               yCoord h * (ofBasePoly h (Polynomial.derivative f₁) * yCoord h))
            = ofBasePoly h (Polynomial.derivative f₁) * (yCoord h) ^ 2 +
              ofBasePoly h (C (2⁻¹ : K)) *
                (ofBasePoly h f₁ * ofBasePoly h (Polynomial.derivative h)) +
              ofBasePoly h (Polynomial.derivative f₀) * yCoord h := by ring
          _ = _ := by rw [yCoord_sq]
      rw [hrew, hyperellipticDecompEquiv_toHyperelliptic]
    · rintro ⟨f₁, hf₁⟩
      rcases poly_derivative_surjective (eD (eK ω)).2 with ⟨f₀, hf₀⟩
      refine ⟨toHyperelliptic h (f₀, f₁), ?_⟩
      apply eK.injective
      apply eD.injective
      change eD (eK (KaehlerDifferential.D K (HyperellipticRing K h)
        (toHyperelliptic h (f₀, f₁)))) = eD (eK ω)
      have heK : eK (KaehlerDifferential.D K (HyperellipticRing K h) (toHyperelliptic h (f₀, f₁))) =
          toHyperelliptic h (hyperellipticExactOp h f₁, Polynomial.derivative f₀) := by
        rw [hyperellipticKaehlerEquiv_D hbez]
        unfold toHyperelliptic hyperellipticExactOp
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          hyperellipticDualDeriv_ofBasePoly,
          hyperellipticDualDeriv_ofBasePoly, hyperellipticDualDeriv_yCoord]
        simp only [map_add, map_mul]
        calc ofBasePoly h (Polynomial.derivative f₀) * yCoord h +
              (ofBasePoly h f₁ * (ofBasePoly h (C (2⁻¹ : K)) * ofBasePoly h (Polynomial.derivative h)) +
               yCoord h * (ofBasePoly h (Polynomial.derivative f₁) * yCoord h))
            = ofBasePoly h (Polynomial.derivative f₁) * (yCoord h) ^ 2 +
              ofBasePoly h (C (2⁻¹ : K)) *
                (ofBasePoly h f₁ * ofBasePoly h (Polynomial.derivative h)) +
              ofBasePoly h (Polynomial.derivative f₀) * yCoord h := by ring
          _ = _ := by rw [yCoord_sq]
      rw [heK, hyperellipticDecompEquiv_toHyperelliptic]
      exact Prod.ext hf₁.symm hf₀
  let basisMap : (Fin (2 * g) → K) →ₗ[K] AlgebraicDeRhamH1 K (HyperellipticRing K h) :=
    { toFun := fun v => deRhamClass
        ((ofBasePoly h (∑ k : Fin (2 * g), C (v k) * X ^ k.val)) • omegaZero h a b)
      map_add' := fun v w => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1
        rw [← add_smul, ← map_add, ← Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [add_mul]
      map_smul' := fun c v => by
        rw [RingHom.id_apply]
        change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        have hcs : c • ((ofBasePoly h (∑ k : Fin (2 * g), C (v k) * X ^ k.val)) • omegaZero h a b) =
            (algebraMap K (HyperellipticRing K h) c *
              ofBasePoly h (∑ k : Fin (2 * g), C (v k) * X ^ k.val)) • omegaZero h a b := by
          rw [← IsScalarTower.algebraMap_smul (HyperellipticRing K h) c, smul_smul]
        rw [hcs, ← ofBasePoly_C h c, ← map_mul, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [mul_assoc, C_mul] }
  have hinj : Function.Injective basisMap := by
    intro v w hvw
    have hsub : basisMap (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    change Submodule.Quotient.mk _ = 0 at hsub
    rw [Submodule.Quotient.mk_eq_zero, hexact_iff] at hsub
    rcases hsub with ⟨f₁, hf₁⟩
    have hev : (eD (eK ((ofBasePoly h (∑ k : Fin (2 * g), C ((v - w) k) * X ^ k.val)) •
        omegaZero h a b))).1 = ∑ k : Fin (2 * g), C ((v - w) k) * X ^ k.val := by
      have h1 : eK ((ofBasePoly h (∑ k : Fin (2 * g), C ((v - w) k) * X ^ k.val)) • omegaZero h a b) =
          toHyperelliptic h (∑ k : Fin (2 * g), C ((v - w) k) * X ^ k.val, 0) := by
        rw [eK.map_smul, hyperellipticKaehlerEquiv_omegaZero, smul_eq_mul, mul_one]
        unfold toHyperelliptic
        simp
      rw [h1, hyperellipticDecompEquiv_toHyperelliptic]
    rw [hev] at hf₁
    have hz : (∑ k : Fin (2 * g), C ((v - w) k) * X ^ k.val) + hyperellipticExactOp h (-f₁) = 0 := by
      rw [map_neg, hf₁, add_neg_cancel]
    have hvw0 := (hyperellipticExactOp_unique hh_ne hdeg (v - w) (-f₁) hz).1
    exact sub_eq_zero.mp hvw0
  have hsurj : Function.Surjective basisMap := by
    intro η
    rcases Submodule.Quotient.mk_surjective _ η with ⟨ω, rfl⟩
    rcases hyperellipticExactOp_reduction hh_ne hdeg (eD (eK ω)).1 with ⟨v, f₁, hv_eq⟩
    refine ⟨v, ?_⟩
    symm
    change deRhamClass ω = deRhamClass _
    rw [deRhamClass_eq_iff]
    have hmem : ω - (ofBasePoly h (∑ k : Fin (2 * g), C (v k) * X ^ k.val)) • omegaZero h a b ∈
        ExactKaehlerSubmodule K (HyperellipticRing K h) := by
      rw [hexact_iff]
      refine ⟨f₁, ?_⟩
      rw [map_sub, map_sub]
      have h1 : (eD (eK ((ofBasePoly h (∑ k : Fin (2 * g), C (v k) * X ^ k.val)) •
          omegaZero h a b))).1 = ∑ k : Fin (2 * g), C (v k) * X ^ k.val := by
        rw [eK.map_smul, hyperellipticKaehlerEquiv_omegaZero, smul_eq_mul, mul_one]
        have ht : ofBasePoly h (∑ k : Fin (2 * g), C (v k) * X ^ k.val) =
            toHyperelliptic h (∑ k : Fin (2 * g), C (v k) * X ^ k.val, 0) := by
          unfold toHyperelliptic; simp
        rw [ht, hyperellipticDecompEquiv_toHyperelliptic]
      change (eD (eK ω)).1 - (eD (eK _)).1 = hyperellipticExactOp h f₁
      rw [h1, hv_eq]
      ring
    rcases hmem with ⟨s, hs⟩
    exact ⟨s, hs.symm⟩
  exact ⟨(LinearEquiv.ofBijective basisMap ⟨hinj, hsurj⟩).symm, fun _ => rfl⟩

/-- Canonical `K`-linear basis isomorphism `H¹_dR(S_h / K) ≃ₗ[K] (Fin (2*g) → K)`
sending `deRhamClass ((uCoord h ^ k) • omegaZero h a b) ← Pi.single k 1`. -/
def hyperellipticDeRhamBasisEquiv {K : Type*} [Field K] [CharZero K]
    {g : ℕ} {h a b : K[X]}
    (hdeg : h.natDegree = 2 * g + 1)
    (hbez : a * h + b * Polynomial.derivative h = 1) :
    AlgebraicDeRhamH1 K (HyperellipticRing K h) ≃ₗ[K] (Fin (2 * g) → K) :=
  (hyperellipticDeRhamBasisEquiv_aux hdeg hbez).choose

theorem hyperellipticDeRhamBasisEquiv_symm {K : Type*} [Field K] [CharZero K]
    {g : ℕ} {h a b : K[X]}
    (hdeg : h.natDegree = 2 * g + 1)
    (hbez : a * h + b * Polynomial.derivative h = 1)
    (v : Fin (2 * g) → K) :
    (hyperellipticDeRhamBasisEquiv hdeg hbez).symm v =
      deRhamClass ((ofBasePoly h (∑ k : Fin (2 * g), C (v k) * X ^ k.val)) • omegaZero h a b) :=
  (hyperellipticDeRhamBasisEquiv_aux hdeg hbez).choose_spec v

@[simp]
theorem hyperellipticDeRhamBasisEquiv_symm_single {K : Type*} [Field K] [CharZero K]
    {g : ℕ} {h a b : K[X]}
    (hdeg : h.natDegree = 2 * g + 1)
    (hbez : a * h + b * Polynomial.derivative h = 1)
    (k : Fin (2 * g)) :
    (hyperellipticDeRhamBasisEquiv hdeg hbez).symm (Pi.single k 1) =
      deRhamClass (((uCoord h) ^ k.val) • omegaZero h a b) := by
  rw [hyperellipticDeRhamBasisEquiv_symm, Finset.sum_eq_single k]
  · simp [map_pow, ofBasePoly_X]
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

theorem hyperellipticDeRham_even_reduction {K : Type*} [Field K] [CharZero K]
    {g : ℕ} {h a b : K[X]}
    (hdeg : h.natDegree = 2 * g + 1)
    (hbez : a * h + b * Polynomial.derivative h = 1)
    (p : K[X]) (v : Fin (2 * g) → K) (q : K[X])
    (hred : p = (∑ r : Fin (2 * g), C (v r) * X ^ r.val) + hyperellipticExactOp h q) :
    hyperellipticDeRhamBasisEquiv hdeg hbez (deRhamClass ((ofBasePoly h p) • omegaZero h a b)) = v := by
  apply (hyperellipticDeRhamBasisEquiv hdeg hbez).symm.injective
  rw [LinearEquiv.symm_apply_apply, hyperellipticDeRhamBasisEquiv_symm, deRhamClass_eq_iff]
  refine ⟨ofBasePoly h q * yCoord h, ?_⟩
  rw [hred, map_add, add_smul, add_sub_cancel_left]
  have hcoeff_eq : ofBasePoly h (hyperellipticExactOp h q) =
      yCoord h * (ofBasePoly h (Polynomial.derivative q) * yCoord h) +
      ofBasePoly h q * (ofBasePoly h (C (2⁻¹ : K)) * ofBasePoly h (Polynomial.derivative h)) := by
    unfold hyperellipticExactOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul]
    rw [← yCoord_sq]
    ring
  rw [hcoeff_eq, add_smul, Derivation.leibniz, Kaehler_D_ofBasePoly,
    ← yCoord_smul_omegaZero hbez, ← half_dh_smul_omegaZero hbez, smul_smul, smul_smul,
    smul_smul, add_comm]
  congr 1
  · congr 1
    simp only [map_mul]
  · congr 1
    ring

/-! ## 4. Intrinsic Katz–Oda Gauss–Manin Connection & Filtered Module Isomorphism -/

/-- The rank-`g` Hodge subspace `F¹ H¹_dR = span_{0 ≤ k < g} [u^k ω₀]` of globally holomorphic 1-forms. -/
def hyperellipticHodgeFil {K : Type*} [Field K] (g : ℕ) (h a b : K[X]) :
    Submodule K (AlgebraicDeRhamH1 K (HyperellipticRing K h)) :=
  Submodule.span K (Set.range fun k : Fin g => deRhamClass (((uCoord h) ^ k.val) • omegaZero h a b))

/-- Given `P, Q ∈ K[u]` solving `Q * h - P * h' = ∂_{dK} h`, construct the lifted ring derivation
`δ` on `HyperellipticRing K h` sending `u ↦ P(u)` and `Y ↦ (1/2) Q(u) Y`. -/
def hyperellipticDerivLift {K : Type*} [Field K] [CharZero K]
    (dK : RingDeriv K) {h P Q : K[X]}
    (hlift_eq : Q * h - P * Polynomial.derivative h = polyCoeffDeriv dK h) :
    { δ : RingDeriv (HyperellipticRing K h) //
      IsDerivationLift dK δ ∧
      δ (uCoord h) = ofBasePoly h P ∧
      δ (yCoord h) = ofBasePoly h (C (2⁻¹ : K) * Q) * yCoord h } := by
  let h2ne : (2 : K) ≠ 0 := two_ne_zero
  let du : RingDeriv K[X] := polyTotalDeriv dK P
  let dA : RingDeriv (K[X])[X] :=
    polyTotalDeriv du (C (C (2⁻¹ : K) * Q) * X)
  have hdA_f : dA ((X : (K[X])[X]) ^ 2 - C h) =
      C Q * ((X : (K[X])[X]) ^ 2 - C h) := by
    have h2 : ((2 : ℕ) : K[X]) * (C (2⁻¹ : K) * Q) = Q := by
      have hcast2 : ((2 : ℕ) : K[X]) = C (2 : K) := by
        ext k; rcases k with _ | k <;> simp
      rw [hcast2, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h2ne, map_one, one_mul]
    change polyCoeffDeriv du ((X : (K[X])[X]) ^ 2 - C h) +
        Polynomial.derivative ((X : (K[X])[X]) ^ 2 - C h) * (C (C (2⁻¹ : K) * Q) * X) =
      C Q * ((X : (K[X])[X]) ^ 2 - C h)
    rw [map_sub, polyCoeffDeriv_X_pow, polyCoeffDeriv_C, zero_sub,
      map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    have hdu_h : du h = polyCoeffDeriv dK h + Polynomial.derivative h * P := rfl
    rw [hdu_h, ← hlift_eq]
    have hY : C ((2 : ℕ) : K[X]) * (X : (K[X])[X]) ^ (2 - 1) * (C (C (2⁻¹ : K) * Q) * X) =
        C Q * (X : (K[X])[X]) ^ 2 := by
      calc C ((2 : ℕ) : K[X]) * (X : (K[X])[X]) ^ (2 - 1) * (C (C (2⁻¹ : K) * Q) * X)
          = (C ((2 : ℕ) : K[X]) * C (C (2⁻¹ : K) * Q)) * (X : (K[X])[X]) ^ 2 := by
            rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]; ring
        _ = C (((2 : ℕ) : K[X]) * (C (2⁻¹ : K) * Q)) * (X : (K[X])[X]) ^ 2 := by rw [← map_mul]
        _ = C Q * (X : (K[X])[X]) ^ 2 := by rw [h2]
    have hsimp : Q * h - P * Polynomial.derivative h + Polynomial.derivative h * P = Q * h := by
      ring
    rw [hY, hsimp, C_mul]
    ring
  let qAdd : HyperellipticRing K h →+ HyperellipticRing K h :=
    QuotientAddGroup.lift (hyperellipticIdeal h).toAddSubgroup
      ((Ideal.Quotient.mk (hyperellipticIdeal h)).toAddMonoidHom.comp dA.toAddHom)
      (by
        intro R hR
        change Ideal.Quotient.mk (hyperellipticIdeal h) (dA R) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hR
        rcases hR with ⟨G, rfl⟩
        rw [dA.map_mul, hdA_f]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)) ?_
        have hmul : G * (C Q * ((X : (K[X])[X]) ^ 2 - C h)) =
            ((X : (K[X])[X]) ^ 2 - C h) * (C Q * G) := by ring
        rw [hmul]
        exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
  let δ : RingDeriv (HyperellipticRing K h) :=
    { toAddHom := qAdd
      leibniz := fun x y => by
        rcases mkHyperelliptic_surjective h x with ⟨R₁, rfl⟩
        rcases mkHyperelliptic_surjective h y with ⟨R₂, rfl⟩
        change mkHyperelliptic h (dA (R₁ * R₂)) =
          mkHyperelliptic h R₁ * mkHyperelliptic h (dA R₂) +
          mkHyperelliptic h R₂ * mkHyperelliptic h (dA R₁)
        rw [dA.map_mul, map_add, map_mul, map_mul] }
  refine ⟨δ, ⟨?_⟩, ?_, ?_⟩
  · intro c
    rw [algebraMap_hyperelliptic_eq, algebraMap_hyperelliptic_eq]
    change Ideal.Quotient.mk _ (polyCoeffDeriv du (C (C c)) + Polynomial.derivative (C (C c)) * _) = _
    have hdu_c : du (C c) = C (dK c) := by
      change polyCoeffDeriv dK (C c) + Polynomial.derivative (C c) * P = C (dK c)
      simp
    simp [hdu_c]
  · change Ideal.Quotient.mk _ (polyCoeffDeriv du (C Polynomial.X) +
      Polynomial.derivative (C Polynomial.X) * _) = ofBasePoly h P
    have hdu_X : du Polynomial.X = P := by
      change polyCoeffDeriv dK Polynomial.X + Polynomial.derivative Polynomial.X * P = P
      have hX0 : polyCoeffDeriv dK (Polynomial.X : K[X]) = 0 := by
        simpa using polyCoeffDeriv_X_pow dK 1
      simp [hX0]
    simp [hdu_X]
    rfl
  · change Ideal.Quotient.mk _ (polyCoeffDeriv du (X : (K[X])[X]) +
      Polynomial.derivative (X : (K[X])[X]) * (C (C (2⁻¹ : K) * Q) * X)) = _
    have hX0 : polyCoeffDeriv du (X : (K[X])[X]) = 0 := by
      simpa using polyCoeffDeriv_X_pow du 1
    rw [hX0, zero_add, Polynomial.derivative_X, one_mul, map_mul]
    rfl

/-- The intrinsic filtered algebraic de Rham / Katz–Oda Gauss–Manin module of an odd-degree
hyperelliptic curve `Y² = h(u)` (independent of `(P, Q)` by `katzOdaConnection_independent_of_lift`). -/
def hyperellipticFilteredGMModule {K : Type*} [Field K] [CharZero K]
    (dK : RingDeriv K) {g : ℕ} {h a b P Q : K[X]}
    (_hdeg : h.natDegree = 2 * g + 1)
    (hbez : a * h + b * Polynomial.derivative h = 1)
    (hlift_eq : Q * h - P * Polynomial.derivative h = polyCoeffDeriv dK h) :
    FilteredConnectionModule K dK :=
  let liftPkg := hyperellipticDerivLift dK hlift_eq
  let liePkg := mkCurveLieDerivative (hyperellipticKaehlerEquiv hbez) dK liftPkg.1 liftPkg.2.1
  { Carrier := AlgebraicDeRhamH1 K (HyperellipticRing K h)
    conn := katzOdaConnectionOfLieDeriv dK liftPkg.1 liftPkg.2.1 liePkg.1 liePkg.2
    hodgeFil := hyperellipticHodgeFil g h a b }

/-- For `g = 4` (`deg h = 9`), explicit cohomology reduction witnesses `q_k ∈ K[u]` identify the
genuine filtered algebraic de Rham / Katz–Oda Gauss–Manin module of `Y² = h(u)` with
`(Fin 8 → K, matrixConnection dK M, firstHalfSubmodule8 K)`. -/
def hyperellipticFilteredGMIso8 {K : Type*} [Field K] [CharZero K]
    (dK : RingDeriv K) {h a b P Q : K[X]}
    (hdeg : h.natDegree = 2 * 4 + 1)
    (hbez : a * h + b * Polynomial.derivative h = 1)
    (hlift_eq : Q * h - P * Polynomial.derivative h = polyCoeffDeriv dK h)
    (M : Matrix (Fin 8) (Fin 8) K)
    (hred : ∀ k : Fin 8, ∃ q_k : K[X],
      (if k.val = 0 then 0 else C (k.val : K) * X ^ (k.val - 1) * P) +
        X ^ k.val * Polynomial.derivative P - C (2⁻¹ : K) * (X ^ k.val * Q) =
      (∑ r : Fin 8, C (M r k) * X ^ r.val) + hyperellipticExactOp h q_k) :
    FilteredConnectionIso
      (hyperellipticFilteredGMModule dK hdeg hbez hlift_eq)
      ⟨Fin 8 → K, matrixConnection dK M, firstHalfSubmodule8 K⟩ := by
  let eBasis : AlgebraicDeRhamH1 K (HyperellipticRing K h) ≃ₗ[K] (Fin 8 → K) :=
    hyperellipticDeRhamBasisEquiv hdeg hbez
  let liftPkg := hyperellipticDerivLift dK hlift_eq
  let δ := liftPkg.1
  have hδ_lift : IsDerivationLift dK δ := liftPkg.2.1
  have hδ_u : δ (uCoord h) = ofBasePoly h P := liftPkg.2.2.1
  have hδ_y : δ (yCoord h) = ofBasePoly h (C (2⁻¹ : K) * Q) * yCoord h := liftPkg.2.2.2
  let eK := hyperellipticKaehlerEquiv hbez
  let liePkg := mkCurveLieDerivative eK dK δ hδ_lift
  let L := liePkg.1
  have hL : IsKaehlerLieDerivative (K := K) δ L := liePkg.2
  let connSrc := katzOdaConnectionOfLieDeriv dK δ hδ_lift L hL
  let connDst := matrixConnection dK M
  have hL_omega : L (omegaZero h a b) =
      (ofBasePoly h (Polynomial.derivative P - C (2⁻¹ : K) * Q)) • omegaZero h a b := by
    apply eK.injective
    have hDu := yCoord_smul_omegaZero hbez
    have hLDu := congrArg L hDu
    rw [hL.leibniz_smul, hL.map_D, hδ_u, hδ_y, Kaehler_D_ofBasePoly, ← hDu] at hLDu
    have heK_eq := congrArg eK hLDu
    have heK1 : eK (omegaZero h a b) = 1 := hyperellipticKaehlerEquiv_omegaZero hbez
    simp only [map_add, eK.map_smul, heK1, smul_eq_mul, mul_one] at heK_eq
    let diff := eK (L (omegaZero h a b)) -
      eK ((ofBasePoly h (Polynomial.derivative P - C (2⁻¹ : K) * Q)) • omegaZero h a b)
    suffices hdiff0 : diff = 0 by
      exact sub_eq_zero.mp hdiff0
    have hsub' : yCoord h * diff = 0 := by
      dsimp [diff]
      rw [eK.map_smul, heK1, smul_eq_mul, mul_one, map_sub]
      linear_combination heK_eq
    apply (hyperellipticDecompEquiv h).injective
    rw [map_zero]
    have h_decomp := (hyperellipticDecompEquiv h).symm_apply_apply diff
    rw [hyperellipticDecompEquiv_symm] at h_decomp
    rcases hd_eq : hyperellipticDecompEquiv h diff with ⟨r₀, r₁⟩
    rw [hd_eq] at h_decomp
    rw [← h_decomp] at hsub'
    have hy_mul : yCoord h * toHyperelliptic h (r₀, r₁) = toHyperelliptic h (r₁ * h, r₀) := by
      unfold toHyperelliptic
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      calc yCoord h * (ofBasePoly h r₀ + ofBasePoly h r₁ * yCoord h)
          = ofBasePoly h r₁ * (yCoord h) ^ 2 + ofBasePoly h r₀ * yCoord h := by ring
        _ = ofBasePoly h r₁ * ofBasePoly h h + ofBasePoly h r₀ * yCoord h := by rw [yCoord_sq]
    rw [hy_mul] at hsub'
    have hpair0 := congrArg (hyperellipticDecompEquiv h) hsub'
    rw [hyperellipticDecompEquiv_toHyperelliptic, map_zero] at hpair0
    have hr₀ : r₀ = 0 := congrArg Prod.snd hpair0
    have hr₁h : r₁ * h = 0 := congrArg Prod.fst hpair0
    have hh_ne : h ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    have hr₁ : r₁ = 0 := (mul_eq_zero.mp hr₁h).resolve_right hh_ne
    rw [hr₀, hr₁]
    rfl
  have hnabla_basis : ∀ k : Fin 8,
      eBasis (connSrc.nabla (eBasis.symm (Pi.single k 1))) = fun r => M r k := by
    intro k
    have hsymm : eBasis.symm (Pi.single k 1) =
        deRhamClass (((uCoord h) ^ k.val) • omegaZero h a b) :=
      hyperellipticDeRhamBasisEquiv_symm_single hdeg hbez k
    rw [hsymm]
    change eBasis (deRhamClass (L (((uCoord h) ^ k.val) • omegaZero h a b))) = fun r => M r k
    rw [hL.leibniz_smul, hL_omega]
    have hδ_uk : δ ((uCoord h) ^ k.val) =
        ofBasePoly h (if k.val = 0 then 0 else C (k.val : K) * X ^ (k.val - 1) * P) := by
      cases hk0 : k.val with
      | zero => simp
      | succ m =>
        rw [RingDeriv.map_pow, hδ_u]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_mul, map_pow,
          ofBasePoly_C, ofBasePoly_X]
        have hcast : ((m + 1 : ℕ) : HyperellipticRing K h) =
            algebraMap K (HyperellipticRing K h) ((m + 1 : ℕ) : K) := by simp
        rw [hcast]
    rw [hδ_uk, smul_smul, ← add_smul]
    have hpoly_eq :
        ofBasePoly h (if k.val = 0 then 0 else C (k.val : K) * X ^ (k.val - 1) * P) +
          (uCoord h) ^ k.val * ofBasePoly h (Polynomial.derivative P - C (2⁻¹ : K) * Q) =
        ofBasePoly h ((if k.val = 0 then 0 else C (k.val : K) * X ^ (k.val - 1) * P) +
          X ^ k.val * Polynomial.derivative P - C (2⁻¹ : K) * (X ^ k.val * Q)) := by
      rw [← ofBasePoly_X h, ← map_pow]
      simp only [map_add, map_sub, map_mul]
      ring
    rw [hpoly_eq]
    rcases hred k with ⟨q_k, hq_k⟩
    exact hyperellipticDeRham_even_reduction hdeg hbez _ (fun r => M r k) q_k hq_k
  have hcomm : ∀ η : AlgebraicDeRhamH1 K (HyperellipticRing K h),
      connDst.nabla (eBasis η) = eBasis (connSrc.nabla η) := by
    intro η
    have hη : η = eBasis.symm (eBasis η) := (eBasis.symm_apply_apply η).symm
    conv_lhs => rw [hη]
    conv_rhs => rw [hη]
    let v : Fin 8 → K := eBasis η
    change connDst.nabla (eBasis (eBasis.symm v)) = eBasis (connSrc.nabla (eBasis.symm v))
    have hv : v = ∑ k : Fin 8, (v k) • (Pi.single k (1 : K)) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eBasis.apply_symm_apply, LinearEquiv.map_smul,
      connDst.leibniz, connSrc.leibniz,
      map_add, LinearEquiv.map_smul, LinearEquiv.map_smul, eBasis.apply_symm_apply,
      hnabla_basis k]
    congr 1
    congr 1
    ext r
    change dK ((Pi.single k (1 : K) : Fin 8 → K) r) +
        ∑ s : Fin 8, M r s * (Pi.single k (1 : K) : Fin 8 → K) s = M r k
    have hd0 : dK ((Pi.single k (1 : K) : Fin 8 → K) r) = 0 := by
      by_cases hrk : r = k
      · subst hrk; simp
      · simp [Pi.single_eq_of_ne hrk]
    rw [hd0, zero_add, Finset.sum_eq_single k]
    · simp
    · intro s _ hsk; simp [Pi.single_eq_of_ne hsk]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hfil : Submodule.map eBasis.toLinearMap (hyperellipticHodgeFil 4 h a b) =
      firstHalfSubmodule8 K := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      unfold hyperellipticHodgeFil
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change eBasis (deRhamClass (((uCoord h) ^ k.val) • omegaZero h a b)) ∈ firstHalfSubmodule8 K
      have hk8 : deRhamClass (((uCoord h) ^ k.val) • omegaZero h a b) =
          eBasis.symm (Pi.single (⟨k.val, by omega⟩ : Fin 8) 1) :=
        (hyperellipticDeRhamBasisEquiv_symm_single hdeg hbez (⟨k.val, by omega⟩ : Fin 8)).symm
      rw [hk8, eBasis.apply_symm_apply]
      intro i hi
      have hne : i ≠ (⟨k.val, by omega⟩ : Fin 8) := by
        intro heq; rw [heq] at hi; exact absurd hi (not_le.mpr k.isLt)
      exact Pi.single_eq_of_ne hne 1
    · intro v hv
      have hv_sum : v = ∑ k : Fin 4, (v ⟨k.val, by omega⟩) •
          (Pi.single (⟨k.val, by omega⟩ : Fin 8) (1 : K)) := by
        ext i
        rw [Finset.sum_apply]
        by_cases hi : i.val < 4
        · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin 4)]
          · simp
          · intro k _ hk
            have hne : i ≠ (⟨k.val, by omega⟩ : Fin 8) := by
              intro heq; apply hk; ext; exact (congrArg Fin.val heq).symm
            simp [Pi.single_eq_of_ne hne]
          · intro hmem; exact absurd (Finset.mem_univ (⟨i.val, hi⟩ : Fin 4)) hmem
        · rw [hv i (Nat.le_of_not_lt hi), Finset.sum_eq_zero]
          intro k _
          have hne : i ≠ (⟨k.val, by omega⟩ : Fin 8) := by
            intro heq; rw [heq] at hi; exact hi k.isLt
          simp [Pi.single_eq_of_ne hne]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      refine ⟨deRhamClass (((uCoord h) ^ k.val) • omegaZero h a b), ?_, ?_⟩
      · exact Submodule.subset_span ⟨k, rfl⟩
      · change eBasis (deRhamClass (((uCoord h) ^ k.val) • omegaZero h a b)) =
          Pi.single (⟨k.val, by omega⟩ : Fin 8) 1
        rw [← hyperellipticDeRhamBasisEquiv_symm_single hdeg hbez (⟨k.val, by omega⟩ : Fin 8),
          eBasis.apply_symm_apply]
  exact
    { equiv := eBasis
      comm_nabla := hcomm
      map_hodgeFil := hfil }

end TruthMines.BHPSMumfordGaussManin
