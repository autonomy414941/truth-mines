module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import TruthMines.Results.IntrinsicQCurveStrongBsd.Statement

/-!
# Verified Algebraic, `j`-Invariant, Non-Isomorphism, and Conjugate `2`-Isogeny Cohomology Foundations for `W_{56} / ℚ(√2)`

Unconditionally proves in Lean 4 (standard kernel axioms only):
1. `finrank_realQuadTwoField`: `[ℚ(√2) : ℚ] = 2` and the `{1, √2}` `ℚ`-basis decomposition;
2. `level56QCurve_j_eq`, `level56QCurveTwist_j_not_rat`, and `level56QCurveTwist_j_not_integral`:
   `49 · j(W_{56}) = 302912 + 210688√2`, `j(W_{56}^{(d)}) = j(W_{56}) ∉ ℚ`, and
   `j(W_{56}^{(d)}) ∉ 𝓞_{ℚ(√2)}` for every `d ≠ 0` (establishing geometric non-CM over `ℂ` and
   non-descent to `ℚ`);
3. `level56QCurveTwist_not_isomorphic`: pairwise `ℚ(√2)`-non-isomorphism of `W_{56}^{(d_q)}` across
   all distinct odd primes `q₁ ≠ q₂`;
4. `admissibleLevel56Primes_infinite` and `mem_admissibleLevel56Primes_explicit`: infinitude of the
   mod-`56` admissible prime set `S_{56}` via Dirichlet's theorem and verification of the explicit
   realizations `q ∈ {3, 5, 13, 19, 59, 61, 83, 101}`;
5. `conjIsogenyChange_twoIsogenyCodomain_twist`, `finite_pointSha_level56Twist_iff_conj`,
   and `exists_two_pow_card_pointSha_level56Twist_conj`: exact Galois-conjugate Vélu `2`-isogeny
   isomorphism `C_{√2} • Cod(W_{56}^{(d)}) = σ(W_{56}^{(d)})` and all-place Galois-cohomological
   `pointSha` comparisons between `W_{56}^{(d)}` and `σ(W_{56}^{(d)})`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.IntrinsicQCurveStrongBsd

open Polynomial WeierstrassCurve IntermediateField NumberField
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-! ## Section 1: Degree `[ℚ(√2) : ℚ] = 2` and `{1, √2}` Coordinate Representation -/

theorem minpoly_sqrtTwoC :
    minpoly ℚ sqrtTwoC = Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) := by
  have hmon : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C (2 : ℚ) (by omega)
  have haeval : Polynomial.aeval sqrtTwoC (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0 := by
    simp [sqrtTwoC_sq]
  have hdvd : minpoly ℚ sqrtTwoC ∣ Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) :=
    minpoly.dvd ℚ sqrtTwoC haeval
  have hdeg_P : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C
  have hdeg_le : (minpoly ℚ sqrtTwoC).natDegree ≤ 2 := by
    rw [← hdeg_P]
    exact Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero
  have hdeg_ge : 2 ≤ (minpoly ℚ sqrtTwoC).natDegree := by
    by_contra hlt
    have hpos : 0 < (minpoly ℚ sqrtTwoC).natDegree :=
      minpoly.natDegree_pos isIntegral_sqrtTwoC
    have hdeg1 : (minpoly ℚ sqrtTwoC).natDegree = 1 := by omega
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
    have hc1 : (minpoly ℚ sqrtTwoC).coeff 1 = 1 := by
      rw [← hdeg1]; exact minpoly.monic isIntegral_sqrtTwoC
    have hroot := minpoly.aeval ℚ sqrtTwoC
    rw [hlin, hc1] at hroot
    simp only [map_add, map_one, Polynomial.aeval_X, Polynomial.aeval_C, one_mul] at hroot
    have hrat : ((-(minpoly ℚ sqrtTwoC).coeff 0 : ℚ) : realQuadTwoField) = sqrtTwo := by
      apply Subtype.ext
      change (algebraMap ℚ ℂ (-(minpoly ℚ sqrtTwoC).coeff 0)) = sqrtTwoC
      rw [map_neg]
      linear_combination -hroot
    exact sqrtTwo_irrational _ hrat
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic isIntegral_sqrtTwoC) hmon hdvd (by omega)).symm

/-- `[ℚ(√2) : ℚ] = 2`. -/
theorem finrank_realQuadTwoField : Module.finrank ℚ realQuadTwoField = 2 := by
  rw [realQuadTwoField, IntermediateField.adjoin.finrank isIntegral_sqrtTwoC,
    minpoly_sqrtTwoC, Polynomial.natDegree_X_pow_sub_C]

/-- Every element `x ∈ ℚ(√2)` decomposes as `a + b · √2` with `a, b ∈ ℚ`. -/
theorem exists_rat_add_mul_sqrtTwo (x : realQuadTwoField) :
    ∃ a b : ℚ, x = (a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo := by
  let pb : PowerBasis ℚ realQuadTwoField := IntermediateField.adjoin.powerBasis isIntegral_sqrtTwoC
  have hdim : pb.dim = 2 := by
    change (minpoly ℚ sqrtTwoC).natDegree = 2
    rw [minpoly_sqrtTwoC, Polynomial.natDegree_X_pow_sub_C]
  have hrepr := pb.basis.sum_repr x
  let f0 : Fin pb.dim := ⟨0, by omega⟩
  let f1 : Fin pb.dim := ⟨1, by omega⟩
  refine ⟨pb.basis.repr x f0, pb.basis.repr x f1, ?_⟩
  conv_lhs => rw [← hrepr]
  have huniv : (Finset.univ : Finset (Fin pb.dim)) = {f0, f1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases i with ⟨val, hlt⟩
    have : val = 0 ∨ val = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [huniv, Finset.sum_pair (by intro h; injection h with h0; omega)]
  have hb0 : pb.basis f0 = 1 := by
    change (IntermediateField.adjoin.powerBasis isIntegral_sqrtTwoC).basis f0 = 1
    rw [PowerBasis.coe_basis]; simp [f0]
  have hb1 : pb.basis f1 = sqrtTwo := by
    change (IntermediateField.adjoin.powerBasis isIntegral_sqrtTwoC).basis f1 = sqrtTwo
    rw [PowerBasis.coe_basis]; simp [f1, sqrtTwo]
  have hsmul : ∀ (q : ℚ) (y : realQuadTwoField), q • y = (q : realQuadTwoField) * y :=
    fun q y ↦ by rw [Algebra.smul_def]; rfl
  rw [hb0, hb1, hsmul, hsmul, mul_one]

lemma rat_linear_independent_sqrtTwo {a b : ℚ}
    (h : (a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    apply sqrtTwo_irrational (-a / b)
    have hbK : (b : realQuadTwoField) ≠ 0 := Rat.cast_ne_zero.mpr hb
    apply mul_left_cancel₀ hbK
    have hcast : (b : realQuadTwoField) * ((-a / b : ℚ) : realQuadTwoField) = -(a : realQuadTwoField) := by
      push_cast; field_simp [hbK]
    rw [hcast]
    linear_combination -h

/-! ## Section 2: `c₄, c₆, Δ, j` Invariants, Non-Rationality, and Non-Integrality (Non-CM) -/

theorem level56QCurve_c₄_eq :
    level56QCurve.c₄ = (320 : realQuadTwoField) + 384 * sqrtTwo := by
  have h : level56QCurve.c₄ = 256 * sqrtTwo ^ 2 - 192 + 384 * sqrtTwo := by
    unfold level56QCurve twoIsogenyCurve WeierstrassCurve.c₄ WeierstrassCurve.b₂
      WeierstrassCurve.b₄
    dsimp; ring
  rw [h, sqrtTwo_sq]; ring

theorem level56QCurve_c₆_eq :
    level56QCurve.c₆ = (-18432 : realQuadTwoField) - 3584 * sqrtTwo := by
  have h : level56QCurve.c₆ =
      (-4096 * sqrtTwo - 9216) * sqrtTwo ^ 2 + 4608 * sqrtTwo := by
    unfold level56QCurve twoIsogenyCurve WeierstrassCurve.c₆ WeierstrassCurve.b₂
      WeierstrassCurve.b₄ WeierstrassCurve.b₆
    dsimp; ring
  rw [h, sqrtTwo_sq]; ring

theorem level56QCurve_Δ_eq :
    level56QCurve.Δ = (-28672 : realQuadTwoField) + 57344 * sqrtTwo := by
  rw [level56QCurve, twoIsogenyCurve_delta, level56QCurve_disc_factor_eq]
  have h : (16 : realQuadTwoField) * (4 - 8 * sqrtTwo) ^ 2 * (16 + 32 * sqrtTwo) =
      4096 - 8192 * sqrtTwo - 16384 * sqrtTwo ^ 2 + 32768 * sqrtTwo ^ 2 * sqrtTwo := by
    ring
  rw [h, sqrtTwo_sq]; ring

theorem level56QCurve_c₄_ne_zero : level56QCurve.c₄ ≠ 0 := by
  rw [level56QCurve_c₄_eq]
  intro h
  have h0 := rat_linear_independent_sqrtTwo (a := 320) (b := 384) (by exact_mod_cast h)
  norm_num at h0

theorem level56QCurve_c₆_ne_zero : level56QCurve.c₆ ≠ 0 := by
  rw [level56QCurve_c₆_eq]
  intro h
  have h0 := rat_linear_independent_sqrtTwo (a := -18432) (b := -3584) (by
    push_cast; linear_combination h)
  norm_num at h0

theorem level56QCurve_Δ_ne_zero : level56QCurve.Δ ≠ 0 :=
  instIsEllipticLevel56QCurve.isUnit.ne_zero

/-- Exact `j`-invariant evaluation `49 · j(W_{56}) = 302912 + 210688√2`. -/
theorem level56QCurve_j_eq :
    (49 : realQuadTwoField) * level56QCurve.j = 302912 + 210688 * sqrtTwo := by
  unfold WeierstrassCurve.j
  rw [Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', ← div_eq_inv_mul,
    mul_div_assoc', div_eq_iff level56QCurve_Δ_ne_zero, level56QCurve_c₄_eq, level56QCurve_Δ_eq]
  have h1 : (49 : realQuadTwoField) * (320 + 384 * sqrtTwo) ^ 3 =
      49 * (32768000 + 117964800 * sqrtTwo +
        141557760 * sqrtTwo ^ 2 + 56623104 * sqrtTwo ^ 2 * sqrtTwo) := by ring
  have h2 : (302912 + 210688 * sqrtTwo) * (-28672 + 57344 * sqrtTwo) =
      -8685092864 + 11329339392 * sqrtTwo + 12081692672 * sqrtTwo ^ 2 := by ring
  rw [h1, h2, sqrtTwo_sq]; ring

theorem level56QCurveTwist_c₄_eq (d : ℤ) :
    (level56QCurveTwist d).c₄ = (d : realQuadTwoField) ^ 2 * level56QCurve.c₄ := by
  unfold level56QCurveTwist level56QCurve twoIsogenyCurve WeierstrassCurve.c₄
    WeierstrassCurve.b₂ WeierstrassCurve.b₄
  dsimp; ring

theorem level56QCurveTwist_c₆_eq (d : ℤ) :
    (level56QCurveTwist d).c₆ = (d : realQuadTwoField) ^ 3 * level56QCurve.c₆ := by
  unfold level56QCurveTwist level56QCurve twoIsogenyCurve WeierstrassCurve.c₆
    WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  dsimp; ring

theorem level56QCurveTwist_Δ_eq (d : ℤ) :
    (level56QCurveTwist d).Δ = (d : realQuadTwoField) ^ 6 * level56QCurve.Δ := by
  unfold level56QCurveTwist level56QCurve
  rw [twoIsogenyCurve_delta, twoIsogenyCurve_delta]
  ring

theorem level56QCurveTwist_j_eq {d : ℤ} (hd : d ≠ 0) :
    letI : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
    (level56QCurveTwist d).j = level56QCurve.j := by
  let _ : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  unfold WeierstrassCurve.j
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.coe_Δ', level56QCurveTwist_c₄_eq, level56QCurveTwist_Δ_eq]
  have hΔ : level56QCurve.Δ ≠ 0 := level56QCurve_Δ_ne_zero
  field_simp [hdK, hΔ]

/-- `j(W_{56}) ∉ ℚ` (proving `W_{56}` cannot descend to `ℚ` over `ℂ`). -/
theorem level56QCurve_j_not_rat : ¬ ∃ q : ℚ, (q : realQuadTwoField) = level56QCurve.j := by
  rintro ⟨q, hq⟩
  have h49 := level56QCurve_j_eq
  rw [← hq] at h49
  have hlin : ((49 * q - 302912 : ℚ) : realQuadTwoField) +
      ((-210688 : ℚ) : realQuadTwoField) * sqrtTwo = 0 := by
    push_cast; linear_combination h49
  have h0 := rat_linear_independent_sqrtTwo hlin
  norm_num at h0

theorem level56QCurveTwist_j_not_rat {d : ℤ} (hd : d ≠ 0) :
    letI : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
    ¬ ∃ q : ℚ, (q : realQuadTwoField) = (level56QCurveTwist d).j := by
  let _ : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
  rw [level56QCurveTwist_j_eq hd]
  exact level56QCurve_j_not_rat

/-- `j(W_{56}) ∉ 𝓞_{ℚ(√2)}` (proving `W_{56}` has non-integral `j`-invariant and hence no
complex multiplication over `ℂ`). -/
theorem level56QCurve_j_not_integral :
    ¬ ∃ r : 𝓞 realQuadTwoField,
      algebraMap (𝓞 realQuadTwoField) realQuadTwoField r = level56QCurve.j := by
  rintro ⟨r, hr⟩
  have hj_int : IsIntegral ℤ level56QCurve.j := hr ▸ r.2
  have hj_rat : IsIntegral ℚ level56QCurve.j := IsIntegral.tower_top hj_int
  let P : Polynomial ℚ :=
    Polynomial.X ^ 2 - Polynomial.C (605824 / 49 : ℚ) * Polynomial.X +
      Polynomial.C (2976813056 / 2401 : ℚ)
  have hP_deg : P.natDegree = 2 := by
    unfold P; compute_degree!
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    unfold P
    simp [Polynomial.coeff_X_pow]
  have hP_eval : Polynomial.aeval level56QCurve.j P = 0 := by
    have hj : level56QCurve.j =
        ((302912 / 49 : ℚ) : realQuadTwoField) + ((210688 / 49 : ℚ) : realQuadTwoField) * sqrtTwo := by
      apply mul_left_cancel₀ (show (49 : realQuadTwoField) ≠ 0 by norm_num)
      rw [level56QCurve_j_eq]
      push_cast; ring
    unfold P
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
    change level56QCurve.j ^ 2 - ((605824 / 49 : ℚ) : realQuadTwoField) * level56QCurve.j +
      ((2976813056 / 2401 : ℚ) : realQuadTwoField) = 0
    rw [hj]
    have hstep :
        (((302912 / 49 : ℚ) : realQuadTwoField) +
            ((210688 / 49 : ℚ) : realQuadTwoField) * sqrtTwo) ^ 2 -
          ((605824 / 49 : ℚ) : realQuadTwoField) *
            (((302912 / 49 : ℚ) : realQuadTwoField) +
              ((210688 / 49 : ℚ) : realQuadTwoField) * sqrtTwo) +
          ((2976813056 / 2401 : ℚ) : realQuadTwoField) =
        (-88778866688 / 2401 : realQuadTwoField) +
          (44389433344 / 2401 : realQuadTwoField) * sqrtTwo ^ 2 := by
      push_cast; ring
    rw [hstep, sqrtTwo_sq]; norm_num
  have hdvd : minpoly ℚ level56QCurve.j ∣ P := minpoly.dvd ℚ level56QCurve.j hP_eval
  have hdeg_le : (minpoly ℚ level56QCurve.j).natDegree ≤ 2 := by
    rw [← hP_deg]
    exact Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
  have hdeg_ge : 2 ≤ (minpoly ℚ level56QCurve.j).natDegree := by
    by_contra hlt
    have hpos : 0 < (minpoly ℚ level56QCurve.j).natDegree := minpoly.natDegree_pos hj_rat
    have hdeg1 : (minpoly ℚ level56QCurve.j).natDegree = 1 := by omega
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
    have hc1 : (minpoly ℚ level56QCurve.j).coeff 1 = 1 := by
      rw [← hdeg1]; exact minpoly.monic hj_rat
    have hroot := minpoly.aeval ℚ level56QCurve.j
    rw [hlin, hc1] at hroot
    simp only [map_add, map_one, aeval_X, aeval_C, one_mul] at hroot
    have hcast : ((minpoly ℚ level56QCurve.j).coeff 0 : realQuadTwoField) + level56QCurve.j = 0 := by
      change level56QCurve.j + ((minpoly ℚ level56QCurve.j).coeff 0 : realQuadTwoField) = 0 at hroot
      linear_combination hroot
    exact level56QCurve_j_not_rat ⟨-(minpoly ℚ level56QCurve.j).coeff 0, by
      push_cast; linear_combination -hcast⟩
  have hmin_eq : minpoly ℚ level56QCurve.j = P :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hj_rat) hP_monic hdvd (by omega)).symm
  have hgauss : minpoly ℚ level56QCurve.j = (minpoly ℤ level56QCurve.j).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hj_int
  have hcoeff1 : P.coeff 1 = ((minpoly ℤ level56QCurve.j).coeff 1 : ℚ) := by
    have := congrArg (fun q : Polynomial ℚ ↦ q.coeff 1) (hmin_eq.symm.trans hgauss)
    simpa [Polynomial.coeff_map] using this
  have hP1 : P.coeff 1 = (-605824 / 49 : ℚ) := by
    unfold P
    simp [Polynomial.coeff_X_pow]
    ring
  rw [hP1] at hcoeff1
  have hint : (49 : ℤ) * (minpoly ℤ level56QCurve.j).coeff 1 = -605824 := by
    have hq : (49 : ℚ) * ((minpoly ℤ level56QCurve.j).coeff 1 : ℚ) = -605824 := by
      rw [← hcoeff1]; norm_num
    exact_mod_cast hq
  omega

theorem level56QCurveTwist_j_not_integral {d : ℤ} (hd : d ≠ 0) :
    letI : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
    ¬ ∃ r : 𝓞 realQuadTwoField,
      algebraMap (𝓞 realQuadTwoField) realQuadTwoField r = (level56QCurveTwist d).j := by
  let _ : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
  rw [level56QCurveTwist_j_eq hd]
  exact level56QCurve_j_not_integral

/-! ## Section 3: Pairwise `ℚ(√2)`-Non-Isomorphism and Mod-`56` Prime Infinitude -/

private lemma natAbs_signedPrimeDisc (q : ℕ) : (signedPrimeDisc q).natAbs = q := by
  unfold signedPrimeDisc
  split_ifs <;> simp

private lemma not_rat_sq_mul_eq_prime_prod {c : ℕ} (hc : c = 1 ∨ c = 2)
    {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (ho₁ : q₁ ≠ 2) (hne : q₁ ≠ q₂) (r : ℚ)
    (hr : (c : ℚ) * r ^ 2 = ((signedPrimeDisc q₁ * signedPrimeDisc q₂ : ℤ) : ℚ)) :
    False := by
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hdiv : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hdiv, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hden0)] at hr
  have hint : (c : ℤ) * r.num ^ 2 =
      (signedPrimeDisc q₁ * signedPrimeDisc q₂) * (r.den : ℤ) ^ 2 := by
    exact_mod_cast hr
  have hnat : c * r.num.natAbs ^ 2 = q₁ * q₂ * r.den ^ 2 := by
    have habs := congrArg Int.natAbs hint
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      natAbs_signedPrimeDisc] at habs
    exact habs
  have hnot_c : ¬ q₁ ∣ c := by
    rcases hc with rfl | rfl
    · exact hq₁.not_dvd_one
    · intro hd; exact ho₁ ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq₁.ne_one)
  have hdvd_lhs : q₁ ∣ c * r.num.natAbs ^ 2 := by
    rw [hnat]; exact ⟨q₂ * r.den ^ 2, by ring⟩
  have hdvd_num : q₁ ∣ r.num.natAbs :=
    hq₁.dvd_of_dvd_pow ((hq₁.dvd_mul.mp hdvd_lhs).resolve_left hnot_c)
  rcases hdvd_num with ⟨k, hk⟩
  have hcancel : q₁ * (c * k ^ 2) = q₂ * r.den ^ 2 := by
    apply Nat.mul_left_cancel hq₁.pos
    calc
      q₁ * (q₁ * (c * k ^ 2)) = c * (q₁ * k) ^ 2 := by ring
      _ = q₁ * q₂ * r.den ^ 2 := by rw [← hk, hnat]
      _ = q₁ * (q₂ * r.den ^ 2) := by ring
  have hnot_q₂ : ¬ q₁ ∣ q₂ := by
    intro hd; exact hne ((Nat.dvd_prime hq₂).mp hd |>.resolve_left hq₁.ne_one)
  have hdvd_rhs : q₁ ∣ q₂ * r.den ^ 2 := ⟨c * k ^ 2, hcancel.symm⟩
  have hdvd_den : q₁ ∣ r.den :=
    hq₁.dvd_of_dvd_pow ((hq₁.dvd_mul.mp hdvd_rhs).resolve_left hnot_q₂)
  have hdvd_gcd : q₁ ∣ r.num.natAbs.gcd r.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  rw [r.reduced] at hdvd_gcd
  exact hq₁.not_dvd_one hdvd_gcd

/-- For distinct odd primes `q₁ ≠ q₂`, `W_{56}^{(d_{q₁})}` and `W_{56}^{(d_{q₂})}` are not
isomorphic over `K = ℚ(√2)`. -/
theorem level56QCurveTwist_not_isomorphic {q₁ q₂ : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (ho₁ : q₁ ≠ 2) (hne : q₁ ≠ q₂) :
    ¬ ∃ C : VariableChange realQuadTwoField,
      C • level56QCurveTwist (signedPrimeDisc q₁) =
        level56QCurveTwist (signedPrimeDisc q₂) := by
  rintro ⟨C, hC⟩
  let d₁ := signedPrimeDisc q₁
  let d₂ := signedPrimeDisc q₂
  have hd₂ : d₂ ≠ 0 := signedPrimeDisc_ne_zero hq₂.ne_zero
  have hd₂K : (d₂ : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd₂
  have hc₄ := congrArg WeierstrassCurve.c₄ hC
  have hc₆ := congrArg WeierstrassCurve.c₆ hC
  rw [WeierstrassCurve.variableChange_c₄, level56QCurveTwist_c₄_eq, level56QCurveTwist_c₄_eq] at hc₄
  rw [WeierstrassCurve.variableChange_c₆, level56QCurveTwist_c₆_eq, level56QCurveTwist_c₆_eq] at hc₆
  let uinv : realQuadTwoField := ↑C.u⁻¹
  have hu4 : uinv ^ 4 * (d₁ : realQuadTwoField) ^ 2 = (d₂ : realQuadTwoField) ^ 2 :=
    mul_right_cancel₀ level56QCurve_c₄_ne_zero (by linear_combination hc₄)
  have hu6 : uinv ^ 6 * (d₁ : realQuadTwoField) ^ 3 = (d₂ : realQuadTwoField) ^ 3 :=
    mul_right_cancel₀ level56QCurve_c₆_ne_zero (by linear_combination hc₆)
  have hsqK : (uinv * (d₁ : realQuadTwoField)) ^ 2 = ((d₁ * d₂ : ℤ) : realQuadTwoField) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd₂K)
    have hstep : (uinv * (d₁ : realQuadTwoField)) ^ 2 * (d₂ : realQuadTwoField) ^ 2 =
        (uinv ^ 6 * (d₁ : realQuadTwoField) ^ 3) * (d₁ : realQuadTwoField) := by
      rw [← hu4]; ring
    rw [hstep, hu6]
    push_cast; ring
  obtain ⟨a, b, hab⟩ := exists_rat_add_mul_sqrtTwo (uinv * (d₁ : realQuadTwoField))
  rw [hab] at hsqK
  have hlin : ((a ^ 2 + 2 * b ^ 2 - ((d₁ * d₂ : ℤ) : ℚ) : ℚ) : realQuadTwoField) +
      ((2 * a * b : ℚ) : realQuadTwoField) * sqrtTwo = 0 := by
    have hexp : ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) ^ 2 =
        (a : realQuadTwoField) ^ 2 + (b : realQuadTwoField) ^ 2 * sqrtTwo ^ 2 +
          2 * (a : realQuadTwoField) * (b : realQuadTwoField) * sqrtTwo := by ring
    rw [hexp, sqrtTwo_sq] at hsqK
    push_cast at hsqK ⊢
    linear_combination hsqK
  obtain ⟨hre, him⟩ := rat_linear_independent_sqrtTwo hlin
  have hab0 : a = 0 ∨ b = 0 := mul_eq_zero.mp (by linarith)
  rcases hab0 with rfl | rfl
  · exact not_rat_sq_mul_eq_prime_prod (c := 2) (Or.inr rfl) hq₁ hq₂ ho₁ hne b (by
      push_cast at hre ⊢; linarith)
  · exact not_rat_sq_mul_eq_prime_prod (c := 1) (Or.inl rfl) hq₁ hq₂ ho₁ hne a (by
      push_cast at hre ⊢; linarith)

/-- Infinitude of `admissibleLevel56Primes` (`S_{56}`) via Dirichlet's theorem on primes
`q ≡ 3 (mod 56)`. -/
theorem admissibleLevel56Primes_infinite : admissibleLevel56Primes.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨q, hgt, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (n := n) (q := 56) (a := 3) (by norm_num) (by decide)
  have h56 : q % 56 = 3 := hmod
  refine ⟨q, ⟨hprime, Or.inl (by omega), Or.inl (by omega)⟩, hgt⟩

theorem mem_admissibleLevel56Primes_explicit :
    ∀ q ∈ ({3, 5, 13, 19, 59, 61, 83, 101} : Set ℕ), q ∈ admissibleLevel56Primes := by
  intro q hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide⟩

/-! ## Section 4: Galois-Conjugate Vélu `2`-Isogeny and Cohomological `pointSha` Transport -/

/-- The `Gal(K/ℚ)`-conjugate quadratic twist `σ(W_{56}^{(d)})` over `K = ℚ(√2)`. -/
def level56QCurveConjTwist (d : ℤ) : WeierstrassCurve realQuadTwoField :=
  twoIsogenyCurve realQuadTwoField
    (-((d : realQuadTwoField) * (4 * sqrtTwo)))
    ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo))

theorem isElliptic_level56QCurveConjTwist {d : ℤ} (hd : d ≠ 0) :
    (level56QCurveConjTwist d).IsElliptic := by
  unfold level56QCurveConjTwist
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  apply twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
  · exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_b_ne_zero
  · have hEq : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_disc_factor_ne_zero

/-- For every `d ∈ ℤ`, the coordinate scaling `C_{√2} = ⟨√2, 0, 0, 0⟩` maps the Vélu `2`-isogeny
codomain of `W_{56}^{(d)}` identically onto its `Gal(K/ℚ)`-conjugate `σ(W_{56}^{(d)})`. -/
theorem conjIsogenyChange_twoIsogenyCodomain_twist (d : ℤ) :
    conjIsogenyChange •
      twoIsogenyCodomain realQuadTwoField
        ((d : realQuadTwoField) * (4 * sqrtTwo))
        ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
      level56QCurveConjTwist d := by
  have hu : (↑conjIsogenyChange.u⁻¹ : realQuadTwoField) = sqrtTwo⁻¹ := by
    simp [conjIsogenyChange, Units.val_inv_eq_inv_val]
  have hs2 : (sqrtTwo⁻¹ : realQuadTwoField) ^ 2 = (2⁻¹ : realQuadTwoField) := by
    rw [inv_pow, sqrtTwo_sq]
  have hs4 : (sqrtTwo⁻¹ : realQuadTwoField) ^ 4 = (4⁻¹ : realQuadTwoField) := by
    have : (sqrtTwo⁻¹ : realQuadTwoField) ^ 4 = ((sqrtTwo⁻¹ : realQuadTwoField) ^ 2) ^ 2 := by ring
    rw [this, hs2]; norm_num
  ext
  · simp [WeierstrassCurve.variableChange_a₁, conjIsogenyChange, twoIsogenyCodomain,
      twoIsogenyCurve, level56QCurveConjTwist]
  · rw [WeierstrassCurve.variableChange_a₂, hu]
    simp only [conjIsogenyChange, twoIsogenyCodomain, twoIsogenyCurve, level56QCurveConjTwist]
    rw [hs2]; ring_nf
  · simp [WeierstrassCurve.variableChange_a₃, conjIsogenyChange, twoIsogenyCodomain,
      twoIsogenyCurve, level56QCurveConjTwist]
  · rw [WeierstrassCurve.variableChange_a₄, hu]
    simp only [conjIsogenyChange, twoIsogenyCodomain, twoIsogenyCurve, level56QCurveConjTwist]
    have hnum : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) := by
      calc
        ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
            4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
          = (d : realQuadTwoField) ^ 2 * (16 * sqrtTwo ^ 2 - 16 + 32 * sqrtTwo) := by ring
        _ = 4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) := by rw [sqrtTwo_sq]; ring
    rw [hnum, hs4]; field_simp; ring_nf
  · simp [WeierstrassCurve.variableChange_a₆, conjIsogenyChange, twoIsogenyCodomain,
      twoIsogenyCurve, level56QCurveConjTwist]

/-- Untwisted `d = 1` specialization: `C_{√2} • twoIsogenyCodomain(W_{56}) = σ(W_{56})`. -/
theorem conjIsogenyChange_twoIsogenyCodomain_level56 :
    conjIsogenyChange •
      twoIsogenyCodomain realQuadTwoField (4 * sqrtTwo) (4 - 8 * sqrtTwo) =
      level56QCurveConj := by
  simpa [level56QCurveConjTwist, level56QCurveConj] using
    conjIsogenyChange_twoIsogenyCodomain_twist 1

/-- All-place `pointSha` finiteness equivalence between `W_{56}^{(d)}` and `σ(W_{56}^{(d)})`. -/
theorem finite_pointSha_level56Twist_iff_conj {d : ℤ} (hd : d ≠ 0) :
    Finite (pointSha realQuadTwoField (level56QCurveTwist d)) ↔
      Finite (pointSha realQuadTwoField (level56QCurveConjTwist d)) := by
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 := by
    have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_disc_factor_ne_zero
  let Cod := twoIsogenyCodomain realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  have h1 : Finite (pointSha realQuadTwoField (level56QCurveTwist d)) ↔
      Finite (pointSha realQuadTwoField Cod) :=
    finite_pointSha_twoIsogeny_iff realQuadTwoField hb hdisc
  have h2 : Finite (pointSha realQuadTwoField (conjIsogenyChange • Cod)) ↔
      Finite (pointSha realQuadTwoField Cod) :=
    Equiv.finite_iff (pointShaEquiv_variableChange realQuadTwoField Cod conjIsogenyChange).toEquiv
  rw [conjIsogenyChange_twoIsogenyCodomain_twist d] at h2
  exact h1.trans h2.symm

/-- `2`-power Tate–Shafarevich cardinality comparison between `W_{56}^{(d)}` and `σ(W_{56}^{(d)})`. -/
theorem exists_two_pow_card_pointSha_level56Twist_conj {d : ℤ} (hd : d ≠ 0)
    (hfin : Finite (pointSha realQuadTwoField (level56QCurveTwist d))) :
    ∃ u v : ℕ,
      2 ^ u * Nat.card (pointSha realQuadTwoField (level56QCurveConjTwist d)) =
        2 ^ v * Nat.card (pointSha realQuadTwoField (level56QCurveTwist d)) := by
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 := by
    have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_disc_factor_ne_zero
  let Cod := twoIsogenyCodomain realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  obtain ⟨u, v, huv⟩ := exists_two_pow_card_pointSha_twoIsogeny realQuadTwoField hb hdisc hfin
  have hcard : Nat.card (pointSha realQuadTwoField (level56QCurveConjTwist d)) =
      Nat.card (pointSha realQuadTwoField Cod) := by
    rw [← conjIsogenyChange_twoIsogenyCodomain_twist d]
    exact Nat.card_congr
      (pointShaEquiv_variableChange realQuadTwoField Cod conjIsogenyChange).toEquiv
  refine ⟨u, v, ?_⟩
  rw [hcard]
  exact huv

/-- Mordell–Weil rank equality between `W_{56}^{(d)}` and `σ(W_{56}^{(d)})` over `ℚ(√2)`. -/
theorem finrank_level56Twist_eq_conj {d : ℤ} (hd : d ≠ 0) :
    Module.finrank ℤ (level56QCurveConjTwist d).toAffine.Point =
      Module.finrank ℤ (level56QCurveTwist d).toAffine.Point := by
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 := by
    have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_disc_factor_ne_zero
  let Cod := twoIsogenyCodomain realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  rw [← conjIsogenyChange_twoIsogenyCodomain_twist d,
    finrank_point_variableChange Cod conjIsogenyChange]
  exact finrank_twoIsogenyCodomain_eq hb hdisc

/-- Odd-primary Tate–Shafarevich isomorphism `Ш(W_{56}^{(d)}/K)[p^∞] ≃+ Ш(σ(W_{56}^{(d)})/K)[p^∞]`
for every odd `p` (in particular every odd prime `p`). -/
def pointPrimarySha_level56Twist_odd_equiv_conj {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : Odd p) :
    pointPrimarySha realQuadTwoField (level56QCurveTwist d) p ≃+
      pointPrimarySha realQuadTwoField (level56QCurveConjTwist d) p := by
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 := by
    have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_disc_factor_ne_zero
  let Cod := twoIsogenyCodomain realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  let e1 := pointShaPrimary_twoIsogeny_odd_equiv realQuadTwoField hb hdisc hp
  let evc : pointSha realQuadTwoField Cod ≃+ pointSha realQuadTwoField (level56QCurveConjTwist d) :=
    (pointShaEquiv_variableChange realQuadTwoField Cod conjIsogenyChange).symm.trans
      (by rw [conjIsogenyChange_twoIsogenyCodomain_twist d])
  let e2 : pointPrimarySha realQuadTwoField Cod p ≃+
      pointPrimarySha realQuadTwoField (level56QCurveConjTwist d) p :=
    { toFun := fun x ↦ ⟨evc x.1, by
        rcases (AddCommGroup.mem_primaryComponent.mp x.2) with ⟨k, hk⟩
        exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      invFun := fun y ↦ ⟨evc.symm y.1, by
        rcases (AddCommGroup.mem_primaryComponent.mp y.2) with ⟨k, hk⟩
        exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      left_inv := fun x ↦ Subtype.ext (evc.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (evc.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (evc.map_add x.1 y.1) }
  exact e1.trans e2

end TruthMines.Results.IntrinsicQCurveStrongBsd
end
